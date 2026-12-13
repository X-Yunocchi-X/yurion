#include "codegen.hpp"

#include <llvm/IR/InstIterator.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/FileUtilities.h>
#include <llvm/Support/Program.h>
#include <llvm/Support/raw_ostream.h>
#ifdef _WIN32
#include <llvm/Support/Windows/WindowsSupport.h>
#endif

#include <iostream>
#include <stdexcept>

namespace {
using namespace yurion;

#define CHECK(condition) do { if (!(condition)) throw std::runtime_error( \
    "line " + std::to_string(__LINE__) + ": " #condition); } while (false)

struct ProgramIR {
    llvm::LLVMContext context;
    std::string source;
    ParseResult parsed;
    SemaResult sema;
    FactAnalysisResult facts;

    explicit ProgramIR(std::string text)
        : source(std::move(text)), parsed(parse(lex(source))), sema(analyze(parsed)),
          facts(analyzeFacts(parsed, sema)) {}

    std::unique_ptr<llvm::Module> generate(bool trust = false) {
        auto result = generateIR(parsed, sema, facts, context, {trust});
        if (!result.ok()) {
            const auto& error = result.diagnostics.front();
            throw std::runtime_error(error.message + " at " + std::to_string(error.offset) +
                                     " in " + source);
        }
        CHECK(!llvm::verifyModule(*result.module, &llvm::errs()));
        return std::move(result.module);
    }
};

int calls(llvm::Function& fn, llvm::StringRef name) {
    int count = 0;
    for (auto& i : llvm::instructions(fn)) {
        auto* call = llvm::dyn_cast<llvm::CallInst>(&i);
        if (call && call->getCalledFunction()->getName() == name) ++count;
    }
    return count;
}

void testFunctionsAndControl() {
    ProgramIR p(R"(
        export func run(x: i32, yes: bool) i32 {
            notify();
            var v = x;
            let snapshot = v;
            if yes { v = 2; } else if x < 0 { return 0; } else { v++; }
            for v < 6 { v += 2; }
            for i in id(0)..id(4) { if i == 1 { return snapshot -> rec(); } }
            for { return v; }
            return 0;
        }
        func notify() void { return; }
        func id(x: i32) i32 { return x; }
        func rec(x: i32) i32 { if x <= 0 { return 1; } return rec(x - 1); }
        func cmp(x: i32) bool { return 0 < id(x) < id(9); }
        func nested(x: bool) bool { return x && (2147483647 + 1 == 0); }
        func stop() void { for { } }
    )");
    auto m = p.generate();
    auto& run = *m->getFunction("run");
    CHECK(run.hasExternalLinkage() && run.arg_size() == 2);
    CHECK(run.getArg(0)->getType()->isIntegerTy(32));
    CHECK(run.getArg(1)->getType()->isIntegerTy(1));
    CHECK(run.getReturnType()->isIntegerTy(32));
    CHECK(m->getFunction("notify")->getReturnType()->isVoidTy());
    CHECK(m->getFunction("rec")->hasInternalLinkage());
    CHECK(calls(*m->getFunction("rec"), "rec") == 1);
    CHECK(calls(run, "rec") == 1 && calls(run, "id") == 2);
    CHECK(calls(*m->getFunction("cmp"), "id") == 2);
    CHECK(m->getFunction("cmp")->getReturnType()->isIntegerTy(1));
    int slots = 0;
    for (auto& i : llvm::instructions(run)) {
        if (llvm::isa<llvm::AllocaInst>(i)) {
            CHECK(i.getParent() == &run.getEntryBlock());
            ++slots;
        }
    }
    CHECK(slots == 1);
}

void testSafety() {
    ProgramIR p(R"(
        func constant() i32 { return 1 + 2; }
        func identity(x: i32) i32 { return x + 0; }
        func small(x: i32) i32 requires x in 0..10 ensures result >= 0 {
            prove x >= 0; assert x < 10; return x * x;
        }
        func branch(x: i32) i32 { if x < 100 { return x + 1; } return 0; }
        func unknown(x: i32) i32 { return x + 1; }
        func failure() i32 { return 2147483647 + 1; }
        func before(x: i32) i32 { return clamp(unknown(x), 1..=1) + 2147483647; }
        func neg(x: i32) i32 { return -x; }
        func update(x: i32) i32 { var v = x; v++; v--; v *= x; return v; }
        func decrement(x: i32) i32 { var v = x; v--; return v; }
        func knownFail() i32 { assert false; return 4; }
        func runtime(x: i32) i32 { assert x > 0; return x; }
        func trusted(x: i32) i32 { trustme x > 0; return x; }
        func ordered(x: i32) i32 { trustme x > 0; trustme x < 10; return x + 2; }
    )");
    auto m = p.generate();
    for (const char* name : {"constant", "identity", "small", "branch"}) {
        auto& fn = *m->getFunction(name);
        CHECK(calls(fn, "llvm.trap") == 0);
        bool found = false;
        for (auto& i : llvm::instructions(fn)) {
            if (auto* op = llvm::dyn_cast<llvm::BinaryOperator>(&i))
                found |= op->hasNoSignedWrap();
        }
        CHECK(found);
    }
    CHECK(calls(*m->getFunction("unknown"), "llvm.sadd.with.overflow.i32") == 1);
    CHECK(calls(*m->getFunction("neg"), "llvm.ssub.with.overflow.i32") == 1);
    auto& update = *m->getFunction("update");
    CHECK(calls(update, "llvm.sadd.with.overflow.i32") == 1);
    CHECK(calls(update, "llvm.ssub.with.overflow.i32") == 0);
    CHECK(calls(*m->getFunction("decrement"), "llvm.ssub.with.overflow.i32") == 1);
    CHECK(calls(update, "llvm.smul.with.overflow.i32") == 1);
    CHECK(calls(*m->getFunction("failure"), "llvm.sadd.with.overflow.i32") == 0);
    CHECK(calls(*m->getFunction("before"), "unknown") == 1);
    CHECK(calls(*m->getFunction("before"), "llvm.trap") == 1);
    for (const char* name : {"failure", "knownFail", "runtime"})
        CHECK(calls(*m->getFunction(name), "llvm.trap") == 1);
    CHECK(calls(*m->getFunction("trusted"), "llvm.trap") == 0);
    auto checked = p.generate(true);
    CHECK(calls(*checked->getFunction("trusted"), "llvm.trap") == 1);
    auto& ordered = *checked->getFunction("ordered");
    auto* first = llvm::cast<llvm::BranchInst>(ordered.getEntryBlock().getTerminator());
    CHECK(first->isConditional());
    CHECK(llvm::cast<llvm::ICmpInst>(first->getCondition())->getPredicate() ==
          llvm::CmpInst::ICMP_SGT);
    auto* second = llvm::cast<llvm::BranchInst>(first->getSuccessor(0)->getTerminator());
    CHECK(second->isConditional() && second->getSuccessor(1) == first->getSuccessor(1));
    CHECK(llvm::cast<llvm::ICmpInst>(second->getCondition())->getPredicate() ==
          llvm::CmpInst::ICMP_SLT);
    p.facts.exprSafety.clear();
    auto missing = p.generate();
    CHECK(calls(*missing->getFunction("identity"), "llvm.sadd.with.overflow.i32") == 1);
}

void reject(std::string text, std::string expected = {}) {
    ProgramIR p(std::move(text));
    auto r = generateIR(p.parsed, p.sema, p.facts, p.context, {true});
    CHECK(!r.module && !r.diagnostics.empty());
    CHECK(r.diagnostics.front().message.find(expected) != std::string::npos);
}

void testDiagnostics() {
    reject("func invalid(");
    reject("func invalid() bool { return 1; }");
    reject("func invalid() void { prove false; }");
    reject("func invalid(x: i32) void { assert x / 2 == 1; }");
    reject("func invalid(x: i32) void { assert x % 2 == 1; }");
    reject("func f() i32 { return code { var x = 0; for i in 0..4 { "
           "if x > i { x = i; } else { x++; } } return x; }; }", "Code loop");
    reject("code func f(flag: bool) i32 { var x = 0; for { x++; } "
           "if flag { return x; } return 3; } func host() i32 { return f(true); }", "Code loop");
    reject("func f() i32 { return code { var i = 0; var x = 0; "
           "for i < 4 { i++; x = i; } return x; }; }", "Code loop");
    reject("code func f(flag: bool) i32 { var x = 0; for i in 0..4 { "
           "if flag { x++; } } return x; } func host() i32 { return f(true); }", "Code loop");
    reject("code func f() i32 { prove false; return 0; }");
    std::string product = "x";
    for (int i = 1; i < 17; ++i) product += " * x";
    reject("func f(x: i32) void { trustme " + product + " > 0; }", "512-bit");
}

void testLoops(bool dump) {
    ProgramIR p(R"(
        code func sum(x: i32) i32 {
            var a = 0;
            var product = 1;
            for i in 0..100 { a += x; product *= x; }
            return a;
        }
        export func accumulate(x: i32) i32 { return sum(x); }
        export func previous(n: i32) i32 {
            return code { var x = 1; var result = 0;
                for i in 0..n { result = x; x = 100 / (n - i - 1); }
                return result; };
        }
    )");
    auto m = p.generate();
    if (dump) m->print(llvm::outs(), nullptr);
    auto& fn = *m->getFunction("accumulate");
    CHECK(calls(fn, "llvm.sadd.with.overflow.i32") == 1);
    CHECK(calls(fn, "llvm.smul.with.overflow.i32") == 0);
    int phis = 0;
    for (auto& i : llvm::instructions(fn)) {
        CHECK(!i.mayReadOrWriteMemory() || llvm::isa<llvm::CallInst>(i));
        CHECK(!llvm::isa<llvm::AllocaInst>(i));
        if (llvm::isa<llvm::PHINode>(i)) ++phis;
    }
    CHECK(phis == 2);
}

void testCode() {
    ProgramIR p(R"(
        code func twice(x: i32) i32 { return x + x; }
        code func first(x: i32, y: i32) i32 { return x; }
        code func dead() i32 { var a = 1; for { a++; } return a; }
        func noWork(x: i32) i32 {
            code let task = { var a = x + 1; a = 10; return first(a, 1 / 0); };
            return task;
        }
        func use(x: i32) i32 { code let task = twice(x * x); return task + task; }
        func ordinary(x: i32) i32 { return x; }
        func once(x: i32) i32 { return twice(ordinary(x)); }
        func check(x: i32) i32 { code let v = { assert x > 0; return x; }; return v + v; }
        code func middle(x: i32) bool { return 0 < x * x < 10; }
        func chain(x: i32) bool { return middle(x); }
        code func guards(x: i32) i32 { trustme x > 0; assert x < 8; return 1; }
        func ordered(x: i32) i32 { return guards(x); }
        func paths(x: i32, flag: bool) i32 {
            code let v = { assert x > 0; return x; };
            if flag { assert v > 0; } else { assert v < 10; }
            return v;
        }
    )");
    auto m = p.generate();
    CHECK(!m->getFunction("twice") && !m->getFunction("first") && !m->getFunction("dead"));
    CHECK(!calls(*m->getFunction("noWork"), "llvm.trap"));
    CHECK(calls(*m->getFunction("use"), "llvm.smul.with.overflow.i32") == 1);
    CHECK(calls(*m->getFunction("once"), "ordinary") == 1);
    CHECK(calls(*m->getFunction("chain"), "llvm.smul.with.overflow.i32") == 1);
    auto checked = p.generate(true);
    auto* branch = llvm::cast<llvm::BranchInst>(checked->getFunction("ordered")->getEntryBlock().getTerminator());
    CHECK(llvm::cast<llvm::ICmpInst>(branch->getCondition())->getPredicate() == llvm::CmpInst::ICMP_SGT);
    auto* next = llvm::cast<llvm::BranchInst>(branch->getSuccessor(0)->getTerminator());
    CHECK(llvm::cast<llvm::ICmpInst>(next->getCondition())->getPredicate() == llvm::CmpInst::ICMP_SLT);
    for (auto& fn : *m) {
        CHECK(!fn.hasFnAttribute(llvm::Attribute::MustProgress));
        for (auto& i : llvm::instructions(fn)) CHECK(!llvm::isa<llvm::AllocaInst>(i));
    }
    p.facts.obligations.clear();
    auto missing = generateIR(p.parsed, p.sema, p.facts, p.context);
    CHECK(!missing.module && missing.diagnostics.front().message.find("incomplete") != std::string::npos);

    ProgramIR mixed("code func id(x: i32) i32 { return x; } "
                    "func f(x: i32) i32 { var y = id(x); y++; return y + 1; }");
    for (auto& [expr, safety] : mixed.facts.exprSafety) safety = SafetyResult::ProvenSafe;
    for (auto& [stmt, safety] : mixed.facts.stmtSafety) safety = SafetyResult::ProvenFailure;
    auto guarded = mixed.generate();
    CHECK(calls(*guarded->getFunction("f"), "llvm.sadd.with.overflow.i32") == 2);

    std::string deep = "code func c0() i32 { return 1; } ";
    for (int i = 1; i <= 128; ++i)
        deep += "code func c" + std::to_string(i) + "() i32 { return c" +
                std::to_string(i - 1) + "(); } ";
    reject(deep + "func f() i32 { return c128(); }", "128 levels");
    std::string wide = "code func w0() i32 { return 0; } ";
    for (int i = 1; i <= 16; ++i) {
        auto child = "w" + std::to_string(i - 1) + "()";
        wide += "code func w" + std::to_string(i) + "() i32 { return " + child + " + " + child + "; } ";
    }
    reject(wide + "func f() i32 { return w16(); }", "100000 nodes");
}

// A timeout is distinct from a crash, even on hosts where ExecuteAndWait
// reports both as -2. Only the child launched for this case is terminated.
std::optional<int> runLli(llvm::StringRef lli, llvm::StringRef file, unsigned seconds) {
    std::string message;
    bool failed = false;
    auto child = llvm::sys::ExecuteNoWait(lli, {lli, file}, std::nullopt, {}, 0, &message, &failed);
    if (failed || !child.Pid) throw std::runtime_error("cannot start lli: " + message);
#ifdef _WIN32
    auto state = WaitForSingleObject(child.Process, seconds * 1000);
    if (state == WAIT_TIMEOUT) {
        bool stopped = TerminateProcess(child.Process, 1) &&
                       WaitForSingleObject(child.Process, 5000) == WAIT_OBJECT_0;
        CloseHandle(child.Process);
        CHECK(stopped);
        return std::nullopt;
    }
    DWORD status;
    bool done = state == WAIT_OBJECT_0 && GetExitCodeProcess(child.Process, &status);
    CloseHandle(child.Process);
    CHECK(done);
    return static_cast<int>(status);
#else
    auto result = llvm::sys::Wait(child, seconds, &message, nullptr, true);
    if (!result.Pid && message.empty()) {
        llvm::sys::Wait(child, 1);
        return std::nullopt;
    }
    if (result.ReturnCode < 0 && !llvm::StringRef(message).contains_insensitive("illegal instruction"))
        throw std::runtime_error("lli failed: " + message);
    return result.ReturnCode;
#endif
}

void execute(llvm::StringRef lli, llvm::StringRef opt) {
    llvm::SmallString<128> raw, optimized;
    CHECK(!llvm::sys::fs::createTemporaryFile("yurion-input", "ll", raw));
    llvm::FileRemover cleanRaw(raw);
    CHECK(!llvm::sys::fs::createTemporaryFile("yurion-optimized", "ll", optimized));
    llvm::FileRemover cleanOptimized(optimized);
    constexpr int timeout = -100;
    unsigned returned = 0, panicked = 0, timedOut = 0;
#ifdef _WIN32
    constexpr int trap = static_cast<int>(0xc000001du);
#else
    constexpr int trap = -2;
#endif
    auto run = [&](std::string source, int expected, bool trust = false) {
        ProgramIR p(source);
        auto m = p.generate(trust);
        std::error_code error;
        {
            llvm::raw_fd_ostream out(raw, error);
            CHECK(!error);
            m->print(out, nullptr);
        }
        for (llvm::StringRef pass : {"raw", "-passes=default<O2>", "-passes=default<O3>"}) {
            if (pass != "raw")
                CHECK(llvm::sys::ExecuteAndWait(opt, {opt, pass, "-verify-each", "-S", raw,
                                                     "-o", optimized}, std::nullopt, {}, 30) == 0);
            auto file = pass == "raw" ? raw.str() : optimized.str();
            auto status = runLli(lli, file, expected == timeout ? 2 : 15);
            if (expected == timeout ? status.has_value() : status != expected)
                throw std::runtime_error(pass.str() + " lli " +
                    (status ? std::to_string(*status) : "timeout") + " for " + source);
            if (!status) ++timedOut;
            else if (*status == trap) ++panicked;
            else ++returned;
        }
    };
    run(R"(
        export func main() i32 {
            const limit = 4;
            var acc = 0;
            for i in 0..limit { acc += i; }
            let snapshot = acc;
            for acc < 9 { acc++; }
            if acc == 9 { let acc = 12; assert acc == 12; } else { return 1; }
            for i in 2147483647..=2147483647 { acc++; }
            return snapshot + acc + (4 -> factorial());
        }
        func factorial(n: i32) i32 {
            if n <= 1 { return 1; }
            return n * factorial(n - 1);
        }
    )", 40);
    run(R"(
        func bump(x: i32) i32 requires x in 0..10 ensures result in 1..11 {
            prove x >= 0; return x + 1;
        }
        export func main() i32 {
            var v = 2;
            v *= 6; v -= 2; v /= 2; v %= 4; v |= 8; v &= 9; v ^= 1;
            v <<= 2; v >>= 1; v--;
            for { if v == 15 { return bump(9); } else { return 1; } }
            return 2;
        }
    )", 10);
    run(R"(
        export func main() i32 {
            if -2147483648 % -1 != 0 || -7 / 3 != -2 || -7 % 3 != -1 { return 1; }
            if (1 << 31) != -2147483648 || (-8 >> 2) != -2 { return 2; }
            if (3 & 1 | 8) != 9 || (7 ^ 3) != 4 || ~0 != -1 { return 3; }
            if !(2 in 1..3) || 3 in 1..3 { return 4; }
            return clamp(99, 0..10) + (99 -> clamp(0..=10));
        }
    )", 19);
    run(R"(
        func boom() i32 { return 1 / 0; }
        export func main() i32 {
            if false && boom() == 0 { return 1; }
            if 2 < 1 < boom() { return 2; }
            if true || boom() == 0 { return 37; }
            return 3;
        }
    )", 37);
    run(R"(
        func wide(x: i32) i32 {
            assert x * x * x * x * x > 340282366920938463463374607431768211456;
            return 43;
        }
        export func main() i32 { return wide(2147483647); }
    )", 43);
    const std::string trusted =
        "func f(x: i32) i32 { trustme x > 0; assert x > 0; return 42; } "
        "export func main() i32 { return f(1); }";
    run(trusted, 42, true);
    for (const char* expr : {"2147483647 + 1", "-2147483648 - 1", "50000 * 50000",
                             "-(-2147483648)", "1 / 0", "1 % 0", "-2147483648 / -1",
                             "1 << -1", "1 >> 32", "clamp(2147483647 + 1, 0..10)"}) {
        run(std::string("export func main() i32 { let unused = ") + expr + "; return 7; }", trap);
    }
    run("func f(x: i32) i32 { trustme x > 0; trustme x < 10; return 42; } "
        "export func main() i32 { return f(0); }", trap, true);
    run("func f(x: i32) i32 { trustme x > 0; trustme x < 10; return 42; } "
        "export func main() i32 { return f(10); }", trap, true);
    run("func f(x: i32) i32 { var v = x; v++; return 42; } "
        "export func main() i32 { return f(2147483647); }", trap);
    run("func f(x: i32) i32 { assert x * x < 2147483648; return 42; } "
        "export func main() i32 { return f(2147483647); }", trap);

    const std::string first = "code func first(a: i32, b: i32) i32 { return a; } ";
    const std::string main = "export func main() i32 { ";
    auto loop = [&](std::string body, int expected, bool trust = false) {
        run(main + "return code { " + body + " }; }", expected, trust);
    };
    loop("var sum = 0; var product = 1; for i in 0..100 { sum += 2; product *= 2; } return sum;", 200);
    loop("var x = 2147483647; for i in 0..1 { x++; } return x;", trap);
    const std::string overwrite = "code func f(n: i32) i32 { var x = 2147483647 + 1; "
                                  "for i in 0..n { x = 10; } return x; } ";
    run(overwrite + main + "return f(0); }", trap);
    run(overwrite + main + "return f(-1); }", trap);
    run(overwrite + main + "return f(1) + f(5); }", 20);
    const std::string previous = "code func f(n: i32) i32 { var x = 1; var result = 0; "
                                 "for i in 0..n { result = x; x = 100 / (n - i - 1); } return result; } ";
    run(previous + main + "return f(0) + f(1) + f(3); }", 101);
    loop("var x = 1; var y = 0; for i in 0..4 { y = x; x = 24 / i; } return y;", 12);
    loop("var x = 0; var y = 1; var z = 2; for i in 0..5 { x = y; y = z; z++; } return x;", 5);
    loop("var x = 1 / 0; for i in 0..6 { if i == 2 { x = 10; } else { x++; } } return x;", 13);
    loop("var x = 2147483647; for i in 0..4 { if i == 1 { x = 10; } else { x++; } } return x;", 12);
    loop("var x = 1 / 0; for i in 0..2 { if i == 2 { x = 10; } } return x;", trap);
    loop("var x = 0; for i in 0..6 { if i < 3 { x += i; } } return x;", 3);
    loop("var x = 1; for i in 0..3 { for j in 0..2 { x += i + j; } } return x;", 10);
    run("code func twice(x: i32) i32 { return x + x; } " + main +
        "return code { var x = 0; for i in 0..4 { x += twice(i) + twice(i + 1); } return x; }; }", 32);
    loop("for 1 / 0 > 1 {} for i in 1 / 0..2 {} for {} return 10;", 10);
    loop("var x = 0; for i in 2147483646..=2147483647 { x++; } return x;", 2);
    loop("var x = 0; for x < 5 { x++; } return x;", 5);
    loop("var x = 0; for x < 8 { x++; if x == 4 { return x; } assert x < 4; } return x;", 4);
    loop("var x = 3; for false { x = 1 / 0; } return x;", 3);
    loop("for i in 0..4 { let t = code { assert i < 3; return i; }; assert t == i; } return 9;", trap);
    loop("var x = 0; for i in 0..4 { let t = code { assert i < 4; return i; }; x += t + t; } return x;", 12);
    run("code func add(n: i32, y: i32) i32 { var s = 0; for i in 0..n { s += y; } return s; } " +
        main + "return code { return add(0, 1 / 0) + add(3, 2 + 3); }; }", 15);
    loop("for i in 0..0 { assert false; } return 9;", 9);
    const std::string check = "code func f(x: i32) i32 { for i in 0..100 { assert x > i; } return 10; } ";
    run(check + main + "return f(100); }", 10);
    run(check + main + "return f(99); }", trap);
    run(main + "var sum = 0; for n in 0..4 { code let t = { var x = 0; "
        "for i in 0..n { x += n; } return x; }; sum += t + t; } return sum; }", 28);
    loop("for i in 0..5 { if i == 3 { return i; } assert i < 3; } return 9;", 3);
    loop("for i in 0..5 { if i > 2 { assert i < 4; } } return 1;", trap);
    loop("for i in 0..3 { trustme i < 2; } return 8;", 8);
    loop("for i in 0..3 { trustme i < 2; } return 8;", trap, true);
    loop("for i in 0..3 { for j in 0..2 { assert i + j < 4; } } return 4;", 4);
    loop("for { return 7; }", 7);
    loop("var x = 0; for { x = 1; } return 1 / 0 + x;", timeout);
    loop("var x = 0; for true { x++; } assert false; return x;", timeout);
    loop("for { assert false; } return 1;", trap);
    const std::string stop = "code func stop() i32 { var x = 0; for { x = 1; } return x; } ";
    run(stop + main + "return code { for i in stop()..(1 / 0) { assert false; } return 2; }; }", timeout);
    run(stop + main + "return code { for i in (1 / 0)..stop() { assert false; } return 2; }; }", trap);
    run(stop + main + "return code { if false && stop() > 0 { return 1; } return 5; }; }", 5);
    run(first + main + "code let t = first(10, 2147483647 + 1); return t; }", 10);
    run(first + main + "return first(10, 2147483647 + 1); }", trap);
    run(first + main + "return first(10, first(1, 1 / 0)); }", trap);
    run(first + main + "code let t = 1 / 0; return first(10, t); }", 10);
    run(main + "return code { var a = 2147483647 + 1; a = 1 / 0; a = 8; "
               "let saved = a; a++; a *= 3; a--; return saved + a; }; }", 34);
    run(main + "return code { var a = 2147483647 + 1; let old = a; a = 10; return old; }; }", trap);
    run(main + "return code { let a = 2147483647 + 1; return a * 0; }; }", trap);
    run(main + "return code { if 1 / 0 > 0 { let skip = 3; } for {} "
               "for i in 0..(1 / 0) { let skipped = i; } return 11; }; }", 11);
    const std::string branch = "code func f(x: i32, b: bool) i32 { var a = x + 1; "
                               "if b { a = 10; } return a; } ";
    run(branch + main + "return f(2147483647, true); }", 10);
    run(branch + main + "return f(2147483647, false); }", trap);
    const std::string nested = R"(
        code func mix(x: i32, p: bool, q: bool) i32 {
            var a = x + 1;
            if p {
                assert x > 0;
                if q { a = 7; } else { a = 9; }
            } else if q { a = 5; }
            assert a > 0;
            return a;
        }
    )";
    run(nested + main + "return mix(2147483647, true, false) + mix(2147483647, false, true); }", 14);
    run(nested + main + "return mix(0, true, true); }", trap);
    const std::string shared = R"(
        code func shared(x: i32, b: bool) i32 {
            let a = code { assert x > 0; return x + 1; };
            if b { assert a < 8; }
            return a + a;
        }
    )";
    run(shared + main + "return shared(2, true) + shared(8, false); }", 24);
    run(shared + main + "return shared(8, true); }", trap);
    run(shared + main + "return shared(0, false); }", trap);
    const std::string choose = R"(
        code func choose(b: bool, x: i32, y: i32) i32 {
            if b { assert x > 0; return x; } return y;
        }
        code func wrap(b: bool, x: i32) i32 { return choose(b, x + 1, 10); }
    )";
    run(choose + main + "return wrap(false, 2147483647) + wrap(true, 3); }", 14);
    run(choose + main + "return wrap(true, 2147483647); }", trap);
    run(choose + main + "return wrap(true, 1) + wrap(true, -2); }", trap);
    run(choose + main + "return choose(false, code { assert false; return 2; }, 4); }", 4);
    run("code func g(x: i32) i32 requires x > 0 ensures result > 0 { prove x > 0; return x; } " +
        main + "return 7 -> g(); }", 7);
    run("code func yes(x: i32) bool { return true; } " +
        main + "if false && yes(1 / 0) { return 1; } return 13; }", 13);
    run(main + "return code { if false && 1 / 0 > 0 { return 1; } "
               "else if 2 < 1 < 1 / 0 { return 2; } "
               "if true || 1 / 0 > 0 { return 17; } return 0; }; }", 17);
    run(main + "return code { code let unused = { assert false; return 2; }; return 9; }; }", 9);
    run(main + "return code { assert false; return 9; }; }", trap);
    run("code func f(x: i32) i32 { let y = x + 1; assert y <= 2147483647; return 10; } " +
        main + "return f(2147483647); }", trap);
    run("code func f(x: i32) i32 { assert x * x * x * x * x > 340282366920938463463374607431768211456; "
        "return 11; } " + main + "return f(2147483647); }", 11);
    const std::string trustCode = "code func f(x: i32) i32 { trustme x > 0; assert x > 0; "
                                  "trustme x < 10; return 5; } ";
    run(trustCode + main + "return f(5); }", 5, true);
    run(trustCode + main + "return f(10); }", trap, true);
    run(main + "return code { let a = 1 / 0; trustme a > 0; return 7; }; }", 7);
    run(main + "return code { let a = 1 / 0; trustme a > 0; return 7; }; }", trap, true);
    run(main + "var sum = 0; code let base = 5; for i in 0..4 { "
               "code let t = { assert i >= 0; return i + base; }; "
               "if i > 1 { sum += t; } sum += t; } return sum + base; }", 46);
    run(main + "var sum = 0; for i in 0..3 { code let t = i + 1; "
               "for j in 0..2 { if j == 1 { sum += t; } } sum += t; } return sum; }", 12);
    run(main + "var i = 0; code let b = true; for b && i < 3 { i++; } return i + 10; }", 13);
    run(main + "for i in 0..3 { code let t = { assert i < 2; return i; }; "
               "assert t >= 0; } return 8; }", trap);
    run(main + "return code { if -8 >> 2 == -2 && 3 in 1..=3 { return 23; } return 0; }; }", 23);
    run(main + "return code { return clamp(2147483647 + 1, 0..8); }; }", trap);
    run(main + "return code { const c = 2; let x = -2147483648 % -1; "
               "return clamp(99, 0..10) + ((x + c) << 1); }; }", 13);
    const std::string spin = "func spin() i32 { for {} } ";
    run(spin + first + main + "return spin() + first(10, 1 / 0); }", timeout);
    run(spin + first + main + "return first(spin(), first(10, 1 / 0)); }", timeout);
    run(spin + first + main + "return first(10, 1 / 0) + spin(); }", trap);
    const std::string pair = "func pair(x: i32, y: i32) i32 { return y; } ";
    run(spin + pair + first + main + "return pair(spin(), first(10, 1 / 0)); }", timeout);
    run(spin + pair + first + main + "return pair(first(10, 1 / 0), spin()); }", trap);
    std::cout << "lli (raw, O2, O3): " << returned << " returned, " << panicked
              << " trapped, " << timedOut << " expected timeouts\n";
}

}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc == 3) {
            execute(argv[1], argv[2]);
        } else {
            testFunctionsAndControl();
            testSafety();
            testDiagnostics();
            testCode();
            testLoops(argc == 2 && llvm::StringRef(argv[1]) == "--dump-loops");
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
    return 0;
}
