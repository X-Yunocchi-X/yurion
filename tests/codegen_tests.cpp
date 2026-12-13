#include "codegen.hpp"

#include <llvm/IR/InstIterator.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/FileUtilities.h>
#include <llvm/Support/Program.h>
#include <llvm/Support/raw_ostream.h>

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
    reject("code func deferred() i32 { return 1; }", "Code function");
    reject("func f() i32 { return code { return 1; }; }", "Code block");
    reject("func f() i32 { code let task = 1; return task; }", "code let");
    std::string product = "x";
    for (int i = 1; i < 17; ++i) product += " * x";
    reject("func f(x: i32) void { trustme " + product + " > 0; }", "512-bit");
}

void execute(llvm::StringRef lli, llvm::StringRef opt) {
    llvm::SmallString<128> raw, optimized;
    CHECK(!llvm::sys::fs::createTemporaryFile("yurion-input", "ll", raw));
    llvm::FileRemover cleanRaw(raw);
    CHECK(!llvm::sys::fs::createTemporaryFile("yurion-optimized", "ll", optimized));
    llvm::FileRemover cleanOptimized(optimized);
    auto run = [&](std::string source, int expected, bool trust = false) {
        ProgramIR p(source);
        auto m = p.generate(trust);
        std::error_code error;
        {
            llvm::raw_fd_ostream out(raw, error);
            CHECK(!error);
            m->print(out, nullptr);
        }
        CHECK(llvm::sys::ExecuteAndWait(opt, {opt, "-passes=default<O2>", "-verify-each",
                                             "-S", raw, "-o", optimized}) == 0);
        for (llvm::StringRef file : {raw.str(), optimized.str()}) {
            int status = llvm::sys::ExecuteAndWait(lli, {lli, file}, std::nullopt, {}, 15);
            if (status != expected)
                throw std::runtime_error(file.str() + " exited " + std::to_string(status) +
                                         " for " + source);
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
    // A native trap terminates lli with an illegal instruction on Windows.
#ifdef _WIN32
    constexpr int trap = static_cast<int>(0xc000001du);
#else
    constexpr int trap = -2;
#endif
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
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
    return 0;
}
