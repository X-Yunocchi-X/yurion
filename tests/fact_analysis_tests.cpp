#include "fact_analysis.hpp"

#include <iostream>
#include <string>

namespace {

using namespace yurion;

int gFailures = 0;

void fail(int line, const std::string& message) {
    std::cerr << "FAIL (line " << line << "): " << message << '\n';
    ++gFailures;
}

#define CHECK(cond)                                                 \
    do {                                                            \
        if (!(cond)) {                                              \
            fail(__LINE__, "condition failed: " #cond);             \
        }                                                           \
    } while (false)

struct Pipeline {
    std::string source;
    LexResult lexed;
    ParseResult parsed;
    SemaResult sema;
    FactAnalysisResult facts;

    explicit Pipeline(std::string src, LoopAnalysisBudget budget = {}) : source(std::move(src)) {
        lexed = lex(source);
        parsed = parse(lexed);
        sema = analyze(parsed);
        facts = analyzeFacts(parsed, sema, budget);
    }
};

void testDeferredFacts() {
    Pipeline versions(R"(
        code func f() i32 ensures result == 12 {
            var x = 2147483647 + 1;
            x = 2147483647 + 1;
            x = 12;
            prove x == 12;
            return x;
        }
        code func first(a: i32, b: i32) i32 requires a == 3 ensures result == 3 {
            return a;
        }
        code func g() i32 ensures result == 3 { return first(3, 2147483647 + 1); }
    )");
    CHECK(versions.parsed.ok() && versions.sema.ok() && !versions.facts.hasErrors());
    int failures = 0;
    for (auto [expr, safety] : versions.facts.exprSafety)
        if (safety == SafetyResult::ProvenFailure) ++failures;
    CHECK(failures == 3);
    CHECK(versions.facts.obligations.size() == 5);
    for (const auto& ob : versions.facts.obligations)
        CHECK(ob.status == ObligationStatus::Proven);

    for (const char* source : {
        "code func f() i32 { var a = 2147483647 + 1; a = 1; prove false; return a; }",
        "code func f() i32 { let a = 2147483647 + 1; prove a * 0 == 0; return 0; }",
        "code func f() i32 ensures result == 1 { return 2147483647 + 1; }",
        "code func f(x: i32) i32 requires x > 0 { return 0; } "
        "code func g() i32 { let unused = f(2147483647 + 1); return 3; }",
        "code func f() i32 { if (2147483647 + 1) > 0 { let a = 2; } prove false; return 3; }",
        "code func f() i32 { var a = 1; if (2147483647 + 1) > 0 { a = 2; } "
        "else { a = 2; } prove a == 2; return 3; }",
        "code func f() i32 { for true {} prove false; return 1; }",
        "code func f(x: i32, b: bool) i32 { if b { trustme x > 0; } "
        "else { trustme x > 0; } prove x > 0; return 1; }",
        "code func f() i32 { var x = 1; for (1 / 0) > 0 { x = 1; } "
        "prove x == 1; return x; }",
        "code func f() i32 { for i in 0..(2147483647 + 1) { prove false; } return 1; }",
        "code func f() i32 ensures result == 5 { for {} return 1; }",
        "code func f(n: i32) i32 ensures result == 1 { var a = 0; for i in 0..n { a = 1; } return a; }",
        "code func f() i32 { code let unused = { prove false; return 0; }; return 1; }",
        "code func f(x: i32) i32 ensures result > 0 { assert x > 0; return x; } "
        "func g(x: i32) i32 { code let v = f(x); prove v > 0; return 0; }",
        "code func f(x: i32) i32 { let v = x + 1; prove v <= 2147483647; return 1; }"
    }) {
        Pipeline bad(source);
        if (!bad.parsed.ok() || !bad.sema.ok() || !bad.facts.hasErrors())
            fail(__LINE__, source);
        bool rejected = false;
        for (const auto& ob : bad.facts.obligations)
            rejected |= ob.status == ObligationStatus::Failed;
        CHECK(rejected);
    }

    Pipeline paths(R"(
        code func branch(b: bool) i32 {
            var a = 2147483647 + 1;
            if b { a = 5; prove a == 5; return a; }
            assert a <= 2147483647;
            return 1;
        }
        code func unused() i32 ensures result == 3 { for {} prove true; return 3; }
        code func stuck() i32 { var x = 0; for { x = 1; } return x; }
        code func zero() i32 ensures result == 0 { var x = 0; for i in 1..1 { x = 3; } return x; }
        code func one() i32 ensures result == 1 {
            var x = 0; for i in 2147483647..=2147483647 { x++; } return x;
        }
        func spin() i32 { for {} }
    )");
    CHECK(paths.parsed.ok() && paths.sema.ok() && !paths.facts.hasErrors());
    const auto& functions = paths.parsed.program.functions;
    CHECK(paths.facts.obligations.at(1).status == ObligationStatus::RuntimeRequired);
    CHECK(paths.facts.obligations.at(1).dependencyOrigins & FactOrigin::Conditional);
    CHECK(paths.facts.stmtReachable.at(functions[1].body->statements.back().get()));
    CHECK(!paths.facts.stmtReachable.at(functions[2].body->statements.back().get()));
    CHECK(!paths.facts.functionReturnValues.contains(&functions[2]));
    CHECK(!paths.facts.functionReturnValues.contains(&functions[5]));
}

void testMissingBindingsAndFallback() {
    auto a = AbstractState::reachable();
    auto b = AbstractState::reachable();
    a.set(0, AbstractValue::fromInt(IntInterval::constant(7)), FactOrigin::Trusted);
    b.set(1, AbstractValue::fromBool(BoolDomain::True), FactOrigin::Assert);
    const auto joined = AbstractState::join(a, b);
    CHECK(joined == AbstractState::join(b, a));
    CHECK(joined.subsumes(a) && joined.subsumes(b));
    CHECK(joined.get(0, Type::I32).asInt() == IntInterval::i32Full());
    CHECK(joined.get(1, Type::Bool).asBool() == BoolDomain::Unknown);
    CHECK(joined.getOrigins(0, Type::I32) == (FactOrigin::Trusted | FactOrigin::Type));
    CHECK(joined.getOrigins(1, Type::Bool) == (FactOrigin::Assert | FactOrigin::Type));
    CHECK(AbstractState::join(a, AbstractState::unreachable()) == a);

    Pipeline loops("func f(x: i32) i32 { var n = 0; for n < x { "
                   "for n < 10 { n++; } n++; } return n; }", {0, 0, 0});
    CHECK(loops.sema.ok() && !loops.facts.hasErrors());
    CHECK(loops.facts.stmtSafety.size() == 2);

    // Provenance travels one binding per transfer, beyond the eight fallback retries.
    const std::string prefix =
        "func slow(x: i32, run: bool) i32 { trustme x > 0; "
        "var a = 0; var b = 0; var c = 0; var d = 0; var e = 0; "
        "var f = 0; var g = 0; var h = 0; var i = 0; "
        "for run { i = h; h = g; g = f; f = e; e = d; d = c; c = b; b = a; a = x; ";
    Pipeline saturated(prefix + "} return i; }", {0, 0, 0});
    CHECK(saturated.sema.ok() && !saturated.facts.hasErrors());

    // Saturation adds origins to i that the unmodified local has not seen yet.
    Pipeline failed(prefix + "let local = i; } return i; }", {0, 0, 0});
    CHECK(failed.sema.ok() && failed.facts.hasErrors());
    CHECK(failed.facts.diagnostics.size() == 1);
    CHECK(failed.facts.obligations.empty() && failed.facts.exprValues.empty());
}

void testConstantsAndCheckedParam() {
    Pipeline p(
        "func f(x: i32) i32 {\n"
        "    const A: i32 = 10;\n"
        "    let b = A * 5;\n"
        "    let c = x + 1;\n"
        "    return b;\n"
        "}\n");

    CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
    const auto& fn = p.parsed.program.functions[0];
    const auto& stmts = fn.body->statements;

    // `A * 5` is ProvenSafe with constant value [50, 50].
    const auto* bDecl = dynamic_cast<const VarDeclStmt*>(stmts[1].get());
    CHECK(bDecl != nullptr);
    if (bDecl) {
        CHECK(p.facts.exprSafety.at(bDecl->initializer.get()) == SafetyResult::ProvenSafe);
        CHECK(p.facts.exprValues.at(bDecl->initializer.get()) ==
              AbstractValue::fromInt(IntInterval::constant(50)));
    }

    // `x + 1` on unknown i32 param: Unknown safety, exact [-2147483647, 2147483648], normal [-2147483647, 2147483647].
    const auto* cDecl = dynamic_cast<const VarDeclStmt*>(stmts[2].get());
    CHECK(cDecl != nullptr);
    if (cDecl) {
        CHECK(p.facts.exprSafety.at(cDecl->initializer.get()) == SafetyResult::Unknown);
        const CheckedIntResult& chk = p.facts.checkedExprResults.at(cDecl->initializer.get());
        CHECK(chk.safety == SafetyResult::Unknown);
        CHECK(chk.exactMathRange == IntInterval::closed(-2147483647LL, 2147483648LL));
        CHECK(chk.normalResultRange == IntInterval::closed(-2147483647LL, 2147483647LL));
    }

    CHECK(p.facts.functionReturnValues.at(&fn) ==
          AbstractValue::fromInt(IntInterval::constant(50)));
}

void testAssignmentInvalidationSnapshotAndShadowing() {
    Pipeline p(
        "func f(unknown: i32) i32 {\n"
        "    var a = 5;\n"
        "    let snap = a;\n"
        "    a = unknown;\n"
        "    let unsafeSum = a + 1;\n"
        "    {\n"
        "        let snap = 1000;\n"
        "        let innerSum = snap + 1;\n"
        "    }\n"
        "    return snap + 1;\n"
        "}\n");

    CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
    const auto& fn = p.parsed.program.functions[0];
    const auto& stmts = fn.body->statements;

    // After `a = unknown;`, old fact `5` is invalidated -> `a + 1` is Unknown.
    const auto* unsafeDecl = dynamic_cast<const VarDeclStmt*>(stmts[3].get());
    CHECK(unsafeDecl != nullptr);
    if (unsafeDecl) {
        CHECK(p.facts.exprSafety.at(unsafeDecl->initializer.get()) == SafetyResult::Unknown);
    }

    // Inner shadowed `snap` is 1000 -> `innerSum` is 1001.
    const auto* innerBlock = dynamic_cast<const BlockStmt*>(stmts[4].get());
    CHECK(innerBlock != nullptr);
    if (innerBlock) {
        const auto* innerSumDecl = dynamic_cast<const VarDeclStmt*>(innerBlock->statements[1].get());
        CHECK(innerSumDecl != nullptr);
        if (innerSumDecl) {
            CHECK(p.facts.exprValues.at(innerSumDecl->initializer.get()) ==
                  AbstractValue::fromInt(IntInterval::constant(1001)));
        }
    }

    // Outer immutable `snap` preserved its pre-mutation snapshot value 5 -> `snap + 1` is ProvenSafe [6, 6].
    const auto* retStmt = dynamic_cast<const ReturnStmt*>(stmts[5].get());
    CHECK(retStmt != nullptr && retStmt->value != nullptr);
    if (retStmt && retStmt->value) {
        CHECK(p.facts.exprSafety.at(retStmt->value.get()) == SafetyResult::ProvenSafe);
        CHECK(p.facts.functionReturnValues.at(&fn) ==
              AbstractValue::fromInt(IntInterval::constant(6)));
    }
}

void testIfRefinementBranchJoinAndEarlyReturn() {
    // User's exact example: `if x in 0..100 { a = x * 2; } else { a = 200; } return a + 1;`
    {
        Pipeline p(
            "func calculate(x: i32) i32 {\n"
            "    var a = 0;\n"
            "    if x in 0..100 {\n"
            "        a = x * 2;\n"
            "    } else {\n"
            "        a = 200;\n"
            "    }\n"
            "    return a + 1;\n"
            "}\n");

        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        const auto& fn = p.parsed.program.functions[0];
        const auto* ifStmt = dynamic_cast<const IfStmt*>(fn.body->statements[1].get());
        CHECK(ifStmt != nullptr);
        if (ifStmt) {
            const auto* assignMul =
                dynamic_cast<const AssignStmt*>(ifStmt->thenBranch->statements[0].get());
            CHECK(assignMul != nullptr);
            if (assignMul) {
                CHECK(p.facts.exprSafety.at(assignMul->value.get()) == SafetyResult::ProvenSafe);
                CHECK(p.facts.exprValues.at(assignMul->value.get()) ==
                      AbstractValue::fromInt(IntInterval::closed(0, 198)));
            }
        }

        const auto* retStmt = dynamic_cast<const ReturnStmt*>(fn.body->statements[2].get());
        CHECK(retStmt != nullptr && retStmt->value != nullptr);
        if (retStmt && retStmt->value) {
            CHECK(p.facts.exprSafety.at(retStmt->value.get()) == SafetyResult::ProvenSafe);
            CHECK(p.facts.functionReturnValues.at(&fn) ==
                  AbstractValue::fromInt(IntInterval::closed(1, 201)));
        }
    }

    // Early return must not merge into subsequent fallthrough path.
    {
        Pipeline p(
            "func clampNonNeg(x: i32) i32 {\n"
            "    if x < 0 {\n"
            "        return 0;\n"
            "    }\n"
            "    if x > 100 {\n"
            "        return 100;\n"
            "    }\n"
            "    return x * 2;\n"
            "}\n");

        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        const auto& fn = p.parsed.program.functions[0];
        const auto* retStmt = dynamic_cast<const ReturnStmt*>(fn.body->statements[2].get());
        CHECK(retStmt != nullptr && retStmt->value != nullptr);
        if (retStmt && retStmt->value) {
            // Here x is guaranteed in [0, 100], so `x * 2` is ProvenSafe [0, 200].
            CHECK(p.facts.exprSafety.at(retStmt->value.get()) == SafetyResult::ProvenSafe);
            CHECK(p.facts.exprValues.at(retStmt->value.get()) ==
                  AbstractValue::fromInt(IntInterval::closed(0, 200)));
        }
    }
}

void testUnreachableBranchesOverflowAndCodeSafety() {
    // 1) Dead branch and statements after return / ProvenFailure in normal context.
    {
        Pipeline p(
            "func f() i32 {\n"
            "    let a = 10;\n"
            "    if a < 5 {\n"
            "        let dead = 2147483647 + 1;\n"
            "    }\n"
            "    return a;\n"
            "    let afterRet = 1;\n"
            "}\n");

        CHECK(p.parsed.ok() && p.sema.ok());
        const auto& stmts = p.parsed.program.functions[0].body->statements;
        const auto* ifStmt = dynamic_cast<const IfStmt*>(stmts[1].get());
        CHECK(ifStmt != nullptr);
        if (ifStmt) {
            CHECK(p.facts.stmtReachable.at(ifStmt->thenBranch.get()) == false);
            const auto* deadDecl =
                dynamic_cast<const VarDeclStmt*>(ifStmt->thenBranch->statements[0].get());
            CHECK(deadDecl != nullptr);
            if (deadDecl) {
                CHECK(p.facts.stmtReachable.at(deadDecl) == false);
                CHECK(p.facts.exprSafety.count(deadDecl->initializer.get()) == 0);
            }
        }
        CHECK(p.facts.stmtReachable.at(stmts[3].get()) == false);
    }

    // 2) Guaranteed overflow in normal context vs. undemanded Code context.
    {
        Pipeline p(
            "func normalTrap() i32 {\n"
            "    let boom = 2147483647 + 1;\n"
            "    return 0;\n"
            "}\n"
            "func undemandedCode() i32 {\n"
            "    code let lazyBoom = 2147483647 + 1;\n"
            "    let ok = 42;\n"
            "    return ok;\n"
            "}\n");

        CHECK(p.parsed.ok() && p.sema.ok());

        // In normalTrap, `2147483647 + 1` is ProvenFailure and makes `return 0;` unreachable.
        const auto& normStmts = p.parsed.program.functions[0].body->statements;
        const auto* boomDecl = dynamic_cast<const VarDeclStmt*>(normStmts[0].get());
        CHECK(boomDecl != nullptr);
        if (boomDecl) {
            CHECK(p.facts.exprSafety.at(boomDecl->initializer.get()) == SafetyResult::ProvenFailure);
        }
        CHECK(p.facts.stmtReachable.at(normStmts[1].get()) == false);

        // In undemandedCode, `code let lazyBoom` must NOT make `let ok = 42;` unreachable!
        const auto& codeStmts = p.parsed.program.functions[1].body->statements;
        const auto* lazyDecl = dynamic_cast<const VarDeclStmt*>(codeStmts[0].get());
        CHECK(lazyDecl != nullptr);
        if (lazyDecl) {
            CHECK(p.facts.exprSafety.at(lazyDecl->initializer.get()) == SafetyResult::ProvenFailure);
        }
        CHECK(p.facts.stmtReachable.at(codeStmts[1].get()) == true);
        CHECK(p.facts.stmtReachable.at(codeStmts[2].get()) == true);
        CHECK(p.facts.functionReturnValues.at(&p.parsed.program.functions[1]) ==
              AbstractValue::fromInt(IntInterval::constant(42)));
    }
}

void testShortCircuitAndChainedComparisons() {
    Pipeline p(
        "func sc(x: i32) i32 {\n"
        "    let a = false && (2147483647 + 1 > 0);\n"
        "    let b = true || (2147483647 + 1 > 0);\n"
        "    let c = 10 <= 5 < (2147483647 + 1);\n"
        "    if 0 <= x < 100 {\n"
        "        return x * x;\n"
        "    }\n"
        "    return 0;\n"
        "}\n");

    CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
    const auto& stmts = p.parsed.program.functions[0].body->statements;

    // `false && (...)`: evaluates to False, RHS never evaluated.
    const auto* aDecl = dynamic_cast<const VarDeclStmt*>(stmts[0].get());
    const auto* aAnd = aDecl ? dynamic_cast<const BinaryExpr*>(aDecl->initializer.get()) : nullptr;
    CHECK(aAnd != nullptr);
    if (aAnd) {
        CHECK(p.facts.exprValues.at(aAnd) == AbstractValue::fromBool(BoolDomain::False));
        CHECK(p.facts.exprValues.count(aAnd->right.get()) == 0);
    }

    // `true || (...)`: evaluates to True, RHS never evaluated.
    const auto* bDecl = dynamic_cast<const VarDeclStmt*>(stmts[1].get());
    const auto* bOr = bDecl ? dynamic_cast<const BinaryExpr*>(bDecl->initializer.get()) : nullptr;
    CHECK(bOr != nullptr);
    if (bOr) {
        CHECK(p.facts.exprValues.at(bOr) == AbstractValue::fromBool(BoolDomain::True));
        CHECK(p.facts.exprValues.count(bOr->right.get()) == 0);
    }

    // `10 <= 5 < (2147483647 + 1)`: short-circuits at step 0, operand 2 never evaluated.
    const auto* cDecl = dynamic_cast<const VarDeclStmt*>(stmts[2].get());
    const auto* cChain =
        cDecl ? dynamic_cast<const ChainedComparisonExpr*>(cDecl->initializer.get()) : nullptr;
    CHECK(cChain != nullptr);
    if (cChain) {
        CHECK(p.facts.exprValues.at(cChain) == AbstractValue::fromBool(BoolDomain::False));
        CHECK(p.facts.exprSafety.count(cChain->operands[2].get()) == 0);
    }

    // `if 0 <= x < 100 { return x * x; }`: refines x to [0, 99], so `x * x` is ProvenSafe [0, 9801].
    const auto* ifStmt = dynamic_cast<const IfStmt*>(stmts[3].get());
    CHECK(ifStmt != nullptr);
    if (ifStmt) {
        const auto* retSq = dynamic_cast<const ReturnStmt*>(ifStmt->thenBranch->statements[0].get());
        CHECK(retSq != nullptr && retSq->value != nullptr);
        if (retSq && retSq->value) {
            CHECK(p.facts.exprSafety.at(retSq->value.get()) == SafetyResult::ProvenSafe);
            CHECK(p.facts.exprValues.at(retSq->value.get()) ==
                  AbstractValue::fromInt(IntInterval::closed(0, 9801)));
        }
    }
}

void testConservativeLoopsUnsupportedOpsAndContracts() {
    Pipeline p(
        "func g(x: i32, y: i32) i32\n"
        "    requires x in 0..10\n"
        "{\n"
        "    let d = x / y;\n"
        "    let s = x << y;\n"
        "    var acc = 0;\n"
        "    for i in 0..10 {\n"
        "        acc += 1;\n"
        "    }\n"
        "    prove x >= 0;\n"
        "    return acc;\n"
        "}\n");

    CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
    const auto& fn = p.parsed.program.functions[0];
    const auto& stmts = fn.body->statements;

    // Unsupported `/` and `<<` conservatively report Unknown safety and i32Full range.
    const auto* dDecl = dynamic_cast<const VarDeclStmt*>(stmts[0].get());
    const auto* sDecl = dynamic_cast<const VarDeclStmt*>(stmts[1].get());
    CHECK(dDecl && p.facts.exprSafety.at(dDecl->initializer.get()) == SafetyResult::Unknown);
    CHECK(sDecl && p.facts.exprSafety.at(sDecl->initializer.get()) == SafetyResult::Unknown);

    // Loop modified variable `acc` must be havoced (NOT assumed 0 on every iteration),
    // so `acc += 1;` inside the loop MUST be Unknown, NOT ProvenSafe!
    const auto* loop = dynamic_cast<const ForInStmt*>(stmts[3].get());
    CHECK(loop != nullptr);
    if (loop) {
        const auto* accInc = dynamic_cast<const AssignStmt*>(loop->body->statements[0].get());
        CHECK(accInc != nullptr);
        if (accInc) {
            CHECK(p.facts.stmtSafety.at(accInc) == SafetyResult::Unknown);
        }
    }

    // `requires x in 0..10` established x in [0, 9], so `prove x >= 0;` is statically Proven.
    bool sawProven = false;
    for (const auto& ob : p.facts.obligations) {
        if (ob.kind == ObligationKind::ProveCheck && ob.status == ObligationStatus::Proven) {
            sawProven = true;
        }
    }
    CHECK(sawProven);
}

void testCodeLetReachabilityAndRefinementPurity() {
    // 1) Ordinary `let` inside `code func` and `CodeBlockExpr` with ProvenFailure
    //    must NOT mark subsequent statements or obligations unreachable.
    {
        Pipeline p(
            "code func codeFuncUnusedOverflow() i32 {\n"
            "    let unused = 2147483647 + 1;\n"
            "    let ok = 42;\n"
            "    return ok;\n"
            "}\n"
            "func codeBlockUnusedOverflow() i32 {\n"
            "    code let task = {\n"
            "        let unused = 2147483647 + 1;\n"
            "        assert true;\n"
            "        return 99;\n"
            "    };\n"
            "    return task;\n"
            "}\n");

        CHECK(p.parsed.ok() && p.sema.ok());

        const auto& cf = p.parsed.program.functions[0];
        const auto* cfUnused = dynamic_cast<const VarDeclStmt*>(cf.body->statements[0].get());
        CHECK(cfUnused && p.facts.exprSafety.at(cfUnused->initializer.get()) == SafetyResult::ProvenFailure);
        CHECK(p.facts.stmtReachable.at(cf.body->statements[1].get()) == true);
        CHECK(p.facts.stmtReachable.at(cf.body->statements[2].get()) == true);
        CHECK(p.facts.functionReturnValues.at(&cf) ==
              AbstractValue::fromInt(IntInterval::constant(42)));

        const auto& cbFn = p.parsed.program.functions[1];
        const auto* taskDecl = dynamic_cast<const VarDeclStmt*>(cbFn.body->statements[0].get());
        const auto* codeBlk =
            taskDecl ? dynamic_cast<const CodeBlockExpr*>(taskDecl->initializer.get()) : nullptr;
        CHECK(codeBlk != nullptr);
        if (codeBlk) {
            CHECK(p.facts.stmtReachable.at(codeBlk->body->statements[1].get()) == true);
            CHECK(p.facts.stmtReachable.at(codeBlk->body->statements[2].get()) == true);
        }
        CHECK(p.facts.stmtReachable.at(cbFn.body->statements[1].get()) == true);
        CHECK(p.facts.functionReturnValues.at(&cbFn) ==
              AbstractValue::fromInt(IntInterval::constant(99)));
    }

    // 2) Repeated evaluation in `for cond` must monotonically join `checkedExprResults`
    //    and keep `checkedExprResults.safety == exprSafety` (never overwritten by narrower state).
    {
        Pipeline p(
            "func loopCondChecked() i32 {\n"
            "    var i = 0;\n"
            "    for i + 1 < 10 {\n"
            "        i++;\n"
            "    }\n"
            "    return i;\n"
            "}\n");

        CHECK(p.parsed.ok() && p.sema.ok());
        const auto* loop =
            dynamic_cast<const ForCondStmt*>(p.parsed.program.functions[0].body->statements[1].get());
        const auto* ltExpr = loop ? dynamic_cast<const BinaryExpr*>(loop->condition.get()) : nullptr;
        const auto* addExpr = ltExpr ? ltExpr->left.get() : nullptr;
        CHECK(addExpr != nullptr);
        if (addExpr) {
            CHECK(p.facts.exprSafety.at(addExpr) == SafetyResult::Unknown);
            const CheckedIntResult& chk = p.facts.checkedExprResults.at(addExpr);
            CHECK(chk.safety == SafetyResult::Unknown);
            CHECK(chk.safety == p.facts.exprSafety.at(addExpr));
            // With Y011-D fixpoint + widening, `i` converges to [0, INT_MAX], so `i + 1`
            // has exactMathRange [1, INT_MAX + 1] (still Unknown due to upper bound overflow).
            CHECK(chk.exactMathRange == IntInterval::closed(1, 2147483648LL));
        }
    }

    // 3) Condition refinement must NOT record facts for unexecuted short-circuit RHS.
    {
        Pipeline p(
            "func shortCircuitRefine(x: i32) i32 {\n"
            "    if false && (x + 1 > 0) {\n"
            "        return 1;\n"
            "    }\n"
            "    return 0;\n"
            "}\n");

        CHECK(p.parsed.ok() && p.sema.ok());
        const auto* ifStmt =
            dynamic_cast<const IfStmt*>(p.parsed.program.functions[0].body->statements[0].get());
        const auto* land = ifStmt ? dynamic_cast<const BinaryExpr*>(ifStmt->condition.get()) : nullptr;
        const auto* rhsGt = land ? dynamic_cast<const BinaryExpr*>(land->right.get()) : nullptr;
        const auto* rhsAdd = rhsGt ? rhsGt->left.get() : nullptr;
        CHECK(rhsAdd != nullptr);
        if (rhsAdd) {
            CHECK(p.facts.exprValues.count(rhsAdd) == 0);
            CHECK(p.facts.exprSafety.count(rhsAdd) == 0);
            CHECK(p.facts.checkedExprResults.count(rhsAdd) == 0);
        }
    }
}

void testInterproceduralRequiresEnsuresAndForwardCalls() {
    // Forward call + multi-level propagation: `entry` -> `mid` -> `square`, with multiple contracts.
    {
        Pipeline p(
            "export func entry(raw: i32) i32\n"
            "    ensures result in 1..=9802\n"
            "{\n"
            "    let x = raw -> clamp(0..100);\n"
            "    let r = mid(x);\n"
            "    prove r in 1..=9802;\n"
            "    return r;\n"
            "}\n"
            "code func mid(v: i32) i32\n"
            "    requires v >= 0\n"
            "    requires v < 100\n"
            "    ensures result >= 1\n"
            "    ensures result <= 9802\n"
            "{\n"
            "    let s = square(v);\n"
            "    return s + 1;\n"
            "}\n"
            "code func square(x: i32) i32\n"
            "    requires x in 0..100\n"
            "    ensures result in 0..=9801\n"
            "{\n"
            "    let y = x * x;\n"
            "    prove y >= 0;\n"
            "    return y;\n"
            "}\n");

        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        CHECK(p.facts.ensuresVerified.at(&p.parsed.program.functions[0]) == true);
        CHECK(p.facts.ensuresVerified.at(&p.parsed.program.functions[1]) == true);
        CHECK(p.facts.ensuresVerified.at(&p.parsed.program.functions[2]) == true);
    }

    // Call site `requires` failure: Unknown and Disproven both produce compile errors.
    {
        Pipeline pUnknown(
            "code func sq(x: i32) i32 requires x in 0..100 { return x * x; }\n"
            "func bad(x: i32) i32 { return sq(x); }\n");
        CHECK(pUnknown.parsed.ok() && pUnknown.sema.ok() && pUnknown.facts.hasErrors());

        Pipeline pDisproven(
            "code func sq(x: i32) i32 requires x in 0..100 { return x * x; }\n"
            "func bad() i32 { return sq(-5); }\n");
        CHECK(pDisproven.parsed.ok() && pDisproven.sema.ok() && pDisproven.facts.hasErrors());
    }

    // Multiple return paths: if ONE return path violates `ensures`, verification must fail.
    {
        Pipeline p(
            "func multiRet(c: bool) i32\n"
            "    ensures result >= 0\n"
            "{\n"
            "    if c {\n"
            "        return 10;\n"
            "    }\n"
            "    return -1;\n"
            "}\n");
        CHECK(p.parsed.ok() && p.sema.ok() && p.facts.hasErrors());
        CHECK(p.facts.ensuresVerified.at(&p.parsed.program.functions[0]) == false);
    }
}

void testAssertTrustmeProvenanceAndExactMath() {
    // 1) `assert` and `trustme` establish facts enabling ProvenSafe checked arithmetic,
    //    while preserving FactOrigin::Trusted across derivations & calls.
    {
        Pipeline p(
            "code func doubleSmall(v: i32) i32\n"
            "    requires v in 0..100\n"
            "    ensures result in 0..=198\n"
            "{\n"
            "    return v * 2;\n"
            "}\n"
            "export func useAssertAndTrust(a: i32, b: i32) i32 {\n"
            "    assert a in 0..100;\n"
            "    let a2 = a * 2;\n"
            "    trustme b in 0..100;\n"
            "    let b2 = doubleSmall(b);\n"
            "    let sum = a2 + b2;\n"
            "    return sum;\n"
            "}\n");

        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        const auto& fn = p.parsed.program.functions[1];
        const auto* a2Decl = dynamic_cast<const VarDeclStmt*>(fn.body->statements[1].get());
        const auto* b2Decl = dynamic_cast<const VarDeclStmt*>(fn.body->statements[3].get());
        const auto* sumDecl = dynamic_cast<const VarDeclStmt*>(fn.body->statements[4].get());
        CHECK(a2Decl && p.facts.exprSafety.at(a2Decl->initializer.get()) == SafetyResult::ProvenSafe);
        CHECK(sumDecl && p.facts.exprSafety.at(sumDecl->initializer.get()) == SafetyResult::ProvenSafe);

        // `b2` and `sum` must retain `FactOrigin::Trusted`!
        CHECK(b2Decl && (p.facts.exprOrigins.at(b2Decl->initializer.get()) & FactOrigin::Trusted) != 0);
        CHECK(sumDecl && (p.facts.exprOrigins.at(sumDecl->initializer.get()) & FactOrigin::Trusted) != 0);

        // Verify AssertCheck is RuntimeRequired and TrustmeCheck is TrustUnchecked.
        bool sawRuntimeAssert = false;
        bool sawTrustUnchecked = false;
        for (const auto& ob : p.facts.obligations) {
            if (ob.kind == ObligationKind::AssertCheck && ob.status == ObligationStatus::RuntimeRequired) {
                sawRuntimeAssert = true;
            }
            if (ob.kind == ObligationKind::TrustmeCheck && ob.status == ObligationStatus::TrustUnchecked) {
                sawTrustUnchecked = true;
            }
        }
        CHECK(sawRuntimeAssert);
        CHECK(sawTrustUnchecked);
    }

    // 2) Statically contradicted `trustme` is a compile error; `assert` Proven is eliminable.
    {
        Pipeline pBadTrust(
            "func f() i32 {\n"
            "    let x = 10;\n"
            "    trustme x < 0;\n"
            "    return x;\n"
            "}\n");
        CHECK(pBadTrust.parsed.ok() && pBadTrust.sema.ok() && pBadTrust.facts.hasErrors());

        Pipeline pProvenAssert(
            "func f() i32 {\n"
            "    let x = 10;\n"
            "    assert x == 10;\n"
            "    return x;\n"
            "}\n");
        CHECK(pProvenAssert.parsed.ok() && pProvenAssert.sema.ok() && !pProvenAssert.facts.hasErrors());
        bool sawProvenAssert = false;
        for (const auto& ob : pProvenAssert.facts.obligations) {
            if (ob.kind == ObligationKind::AssertCheck && ob.status == ObligationStatus::Proven) {
                sawProvenAssert = true;
            }
        }
        CHECK(sawProvenAssert);
    }

    // 3) ExactMath vs. Machine Checked arithmetic difference + math short-circuiting.
    {
        Pipeline p(
            "func mathVsMachine(x: i32) i32\n"
            "    requires x >= 0 && x <= 2147483647\n"
            "{\n"
            "    prove x + 1 <= 2147483648;\n"
            "    prove x < 0 || x + 1 >= 1;\n"
            "    let y = x + 1;\n"
            "    return y;\n"
            "}\n");
        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        const auto* yDecl =
            dynamic_cast<const VarDeclStmt*>(p.parsed.program.functions[0].body->statements[2].get());
        // In ExactMath `x + 1 <= 2147483648` is Proven, but machine `let y = x + 1` is STILL Unknown!
        CHECK(yDecl && p.facts.exprSafety.at(yDecl->initializer.get()) == SafetyResult::Unknown);
    }
}

void testClampBoundsCyclicContractsAndCodeObligations() {
    // 1) Clamp half-open, closed, input overflow NOT masked, invalid/dynamic ranges rejected.
    {
        Pipeline pValid(
            "func f(x: i32) i32 {\n"
            "    let a = clamp(x, 0..100);\n"
            "    let b = x -> clamp(0..=100);\n"
            "    let c = clamp(x + 1, 0..10);\n"
            "    prove a in 0..=99;\n"
            "    prove b in 0..=100;\n"
            "    return a + b + c;\n"
            "}\n");
        CHECK(pValid.parsed.ok() && pValid.sema.ok() && !pValid.facts.hasErrors());
        const auto* cDecl =
            dynamic_cast<const VarDeclStmt*>(pValid.parsed.program.functions[0].body->statements[2].get());
        const auto* cCall = cDecl ? dynamic_cast<const CallExpr*>(cDecl->initializer.get()) : nullptr;
        // `clamp(x + 1, 0..10)` must NOT mask `x + 1`'s Unknown overflow safety!
        CHECK(cCall && pValid.facts.exprSafety.at(cCall->args[0].get()) == SafetyResult::Unknown);

        Pipeline pEmptyRange("func f(x: i32) i32 { return clamp(x, 10..10); }");
        CHECK(pEmptyRange.parsed.ok() && pEmptyRange.sema.ok() && pEmptyRange.facts.hasErrors());

        Pipeline pDynamicRange("func f(x: i32, hi: i32) i32 { return clamp(x, 0..hi); }");
        CHECK(pDynamicRange.parsed.ok() && pDynamicRange.sema.ok() && pDynamicRange.facts.hasErrors());
    }

    // 2) Cyclic recursive function's `ensures` must NOT be blindly trusted.
    {
        Pipeline pCycle(
            "func rec(n: i32) i32\n"
            "    ensures result >= 0\n"
            "{\n"
            "    if n <= 0 {\n"
            "        return 0;\n"
            "    }\n"
            "    return rec(n - 1);\n"
            "}\n");
        CHECK(pCycle.parsed.ok() && pCycle.sema.ok() && pCycle.facts.hasErrors());
        CHECK(pCycle.facts.ensuresVerified.at(&pCycle.parsed.program.functions[0]) == false);
    }

    // 3) Unsupported operator inside contract (`x / y`) cannot be proven.
    {
        Pipeline pUnsup(
            "func f(x: i32, y: i32) i32 {\n"
            "    prove x / y >= 0;\n"
            "    return x;\n"
            "}\n");
        CHECK(pUnsup.parsed.ok() && pUnsup.sema.ok() && pUnsup.facts.hasErrors());
    }

    // 4) Code block `assert` obligation recorded without leaking internal facts to outer statements.
    {
        Pipeline pCodeOb(
            "func f(x: i32) i32 {\n"
            "    code let task = {\n"
            "        assert x in 0..100;\n"
            "        return x * 2;\n"
            "    };\n"
            "    let outer = x * 2;\n"
            "    return outer;\n"
            "}\n");
        CHECK(pCodeOb.parsed.ok() && pCodeOb.sema.ok() && !pCodeOb.facts.hasErrors());
        // `outer = x * 2` must NOT use the undemanded Code block's `assert x in 0..100;`!
        const auto* outerDecl =
            dynamic_cast<const VarDeclStmt*>(pCodeOb.parsed.program.functions[0].body->statements[1].get());
        CHECK(outerDecl && pCodeOb.facts.exprSafety.at(outerDecl->initializer.get()) == SafetyResult::Unknown);
        bool sawAssertInCode = false;
        for (const auto& ob : pCodeOb.facts.obligations) {
            if (ob.kind == ObligationKind::AssertCheck && ob.status == ObligationStatus::RuntimeRequired) {
                sawAssertInCode = true;
            }
        }
        CHECK(sawAssertInCode);
    }
}

void testContractSoundnessFixes() {
    // 1) ExactMath literal exceeding MathInt budget (>512 bits) must NOT degrade to i32Full.
    {
        const std::string huge(200, '9');  // 10^200 - 1 >> 2^512
        Pipeline p("func f() i32 { prove " + huge + " <= 2147483647; return 0; }");
        CHECK(p.parsed.ok() && p.sema.ok() && p.facts.hasErrors());
    }

    // 2) Undefined/unsupported contract ops must NOT be absorbed by `* 0` into a false proof.
    {
        Pipeline pDivZero("func f() i32 { prove (1 / 0) * 0 == 0; return 0; }");
        CHECK(pDivZero.parsed.ok() && pDivZero.sema.ok() && pDivZero.facts.hasErrors());

        Pipeline pNormalCall(
            "func sideEffect(x: i32) i32 { return x; }\n"
            "func f(x: i32) i32 { prove sideEffect(x) * 0 == 0; return 0; }\n");
        CHECK(pNormalCall.parsed.ok() && pNormalCall.sema.ok() && pNormalCall.facts.hasErrors());
    }

    // 3) Callee's internal `trustme` dependency must propagate through `ensures` to callers.
    {
        Pipeline p(
            "code func trustedHelper(x: i32) i32\n"
            "    ensures result in 0..=100\n"
            "{\n"
            "    trustme x in 0..=100;\n"
            "    return x;\n"
            "}\n"
            "export func caller(a: i32) i32 {\n"
            "    let v = trustedHelper(a);\n"
            "    let w = v + 1;\n"
            "    return w;\n"
            "}\n");
        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        const auto& helperFn = p.parsed.program.functions[0];
        const auto& callerFn = p.parsed.program.functions[1];
        CHECK((p.facts.functionEnsuresOrigins.at(&helperFn) & FactOrigin::Trusted) != 0);

        const auto* vDecl = dynamic_cast<const VarDeclStmt*>(callerFn.body->statements[0].get());
        const auto* wDecl = dynamic_cast<const VarDeclStmt*>(callerFn.body->statements[1].get());
        CHECK(vDecl && (p.facts.exprOrigins.at(vDecl->initializer.get()) & FactOrigin::Trusted) != 0);
        CHECK(wDecl && (p.facts.exprOrigins.at(wDecl->initializer.get()) & FactOrigin::Trusted) != 0);
        CHECK(wDecl && p.facts.exprSafety.at(wDecl->initializer.get()) == SafetyResult::ProvenSafe);
    }

    // 4) Facts depending on an unexecuted runtime `assert` inside an undemanded Code block
    //    must NOT be treated as unconditional facts outside the block.
    {
        Pipeline p(
            "func f(x: i32) i32 {\n"
            "    code let task = {\n"
            "        assert x in 0..100;\n"
            "        return x * 2;\n"
            "    };\n"
            "    prove task in 0..=198;\n"
            "    return 0;\n"
            "}\n");
        CHECK(p.parsed.ok() && p.sema.ok() && p.facts.hasErrors());
    }
}

void testLoopFixpointWideningNarrowingAndContracts() {
    // 1) Constant-bound condition loop: widening + narrowing + exit refinement proves `i == 10`
    //    and `i++` ProvenSafe, while preserving unmodified outer variable `k == 7`.
    {
        Pipeline p(
            "func countTo10() i32\n"
            "    ensures result == 17\n"
            "{\n"
            "    let k = 7;\n"
            "    var i = 0;\n"
            "    for i < 10 {\n"
            "        prove i in 0..10;\n"
            "        i++;\n"
            "    }\n"
            "    prove i == 10;\n"
            "    prove k == 7;\n"
            "    return i + k;\n"
            "}\n");
        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        const auto& fn = p.parsed.program.functions[0];
        const auto* loop = dynamic_cast<const ForCondStmt*>(fn.body->statements[2].get());
        CHECK(loop != nullptr);
        if (loop) {
            const auto* inc = dynamic_cast<const IncDecStmt*>(loop->body->statements[1].get());
            CHECK(inc && p.facts.stmtSafety.at(inc) == SafetyResult::ProvenSafe);
        }
        // Verify prove inside loop was recorded ONCE (not duplicated by fixpoint iterations).
        int proveCount = 0;
        for (const auto& ob : p.facts.obligations) {
            if (ob.kind == ObligationKind::ProveCheck) ++proveCount;
        }
        CHECK(proveCount == 3);
    }

    // 2) Runtime parameter loop bound + safe increment + unmodified fact.
    {
        Pipeline p(
            "func countToN(n: i32) i32\n"
            "    requires n in 0..=100\n"
            "    ensures result >= 0\n"
            "{\n"
            "    var i = 0;\n"
            "    for i < n {\n"
            "        prove i >= 0;\n"
            "        i++;\n"
            "    }\n"
            "    prove i >= 0;\n"
            "    return i;\n"
            "}\n");
        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        const auto* loop =
            dynamic_cast<const ForCondStmt*>(p.parsed.program.functions[0].body->statements[1].get());
        const auto* inc = loop ? dynamic_cast<const IncDecStmt*>(loop->body->statements[1].get()) : nullptr;
        CHECK(inc && p.facts.stmtSafety.at(inc) == SafetyResult::ProvenSafe);
    }

    // 3) Zero-iteration loops (condition & range) keep body unreachable and preserve pre-loop facts.
    {
        Pipeline p(
            "func zeroIter() i32 {\n"
            "    var x = 10;\n"
            "    for x < 5 {\n"
            "        x = 999;\n"
            "    }\n"
            "    for j in 10..5 {\n"
            "        x = 888;\n"
            "    }\n"
            "    prove x == 10;\n"
            "    return x;\n"
            "}\n");
        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        const auto& stmts = p.parsed.program.functions[0].body->statements;
        const auto* condLoop = dynamic_cast<const ForCondStmt*>(stmts[1].get());
        const auto* rangeLoop = dynamic_cast<const ForInStmt*>(stmts[2].get());
        CHECK(condLoop && p.facts.stmtReachable.at(condLoop->body.get()) == false);
        CHECK(rangeLoop && p.facts.stmtReachable.at(rangeLoop->body.get()) == false);
    }

    // 4) Early return inside loop does NOT form a back-edge.
    {
        Pipeline p(
            "func earlyRetLoop(c: bool) i32 {\n"
            "    var x = 5;\n"
            "    for c {\n"
            "        x = 100;\n"
            "        return x;\n"
            "    }\n"
            "    prove x == 5;\n"
            "    return x;\n"
            "}\n");
        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
    }

    // 5) Infinite loop has no normal exit; nested loops emit obligations once; INT_MAX closed range.
    {
        Pipeline p(
            "func infLoop() i32 {\n"
            "    var i = 0;\n"
            "    for {\n"
            "        if i < 10 {\n"
            "            i++;\n"
            "        }\n"
            "    }\n"
            "    let dead = 1;\n"
            "    return dead;\n"
            "}\n"
            "func nestedAndIntMax() i32 {\n"
            "    var s = 0;\n"
            "    for i in 0..=2147483647 {\n"
            "        prove i in 0..=2147483647;\n"
            "        for j in 0..5 {\n"
            "            prove j in 0..5;\n"
            "            let cb = code {\n"
            "                return j + 1;\n"
            "            };\n"
            "            prove cb in 1..=5;\n"
            "        }\n"
            "        s += 1;\n"
            "    }\n"
            "    prove s >= 0;\n"
            "    return s;\n"
            "}\n");
        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        const auto& infStmts = p.parsed.program.functions[0].body->statements;
        CHECK(p.facts.stmtReachable.at(infStmts[2].get()) == false);

        // In nestedAndIntMax, `s += 1` is Unknown (widened to [0, INT_MAX]), while `prove s >= 0` succeeds.
        const auto* outerLoop =
            dynamic_cast<const ForInStmt*>(p.parsed.program.functions[1].body->statements[1].get());
        CHECK(outerLoop != nullptr);
        if (outerLoop) {
            const auto* sInc = dynamic_cast<const AssignStmt*>(outerLoop->body->statements[2].get());
            CHECK(sInc && p.facts.stmtSafety.at(sInc) == SafetyResult::Unknown);
        }
        int proveCount = 0;
        for (const auto& ob : p.facts.obligations) {
            if (ob.kind == ObligationKind::ProveCheck) ++proveCount;
        }
        CHECK(proveCount == 4);
    }

    // 6) Budget exhaustion fallback: sound verified Havoc preserves Trusted provenance.
    {
        LoopAnalysisBudget zeroBudget{0, 0, 0};
        Pipeline p(
            "func budgetFallback(x: i32) i32 {\n"
            "    var i = 0;\n"
            "    for i < 10 {\n"
            "        trustme x in 0..10;\n"
            "        i = x;\n"
            "    }\n"
            "    return i;\n"
            "}\n",
            zeroBudget);
        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        const auto* retStmt =
            dynamic_cast<const ReturnStmt*>(p.parsed.program.functions[0].body->statements[2].get());
        CHECK(retStmt && retStmt->value &&
              (p.facts.exprOrigins.at(retStmt->value.get()) & FactOrigin::Trusted) != 0);
    }

    // 7) All 5 contract obligations in a loop (requires, ensures, prove, assert, trustme).
    {
        Pipeline p(
            "code func doubleSmall(v: i32) i32\n"
            "    requires v in 0..10\n"
            "    ensures result in 0..=18\n"
            "{\n"
            "    return v * 2;\n"
            "}\n"
            "func allContractsInLoop(x: i32) i32\n"
            "    ensures result >= 0\n"
            "{\n"
            "    var acc = 0;\n"
            "    for i in 0..10 {\n"
            "        let d = doubleSmall(i);\n"
            "        prove d in 0..=18;\n"
            "        assert x >= 0;\n"
            "        trustme acc >= 0;\n"
            "    }\n"
            "    return acc;\n"
            "}\n");
        CHECK(p.parsed.ok() && p.sema.ok() && !p.facts.hasErrors());
        int reqCnt = 0, ensCnt = 0, prvCnt = 0, asrtCnt = 0, trstCnt = 0;
        for (const auto& ob : p.facts.obligations) {
            if (ob.kind == ObligationKind::RequiresCheck) ++reqCnt;
            if (ob.kind == ObligationKind::EnsuresCheck) ++ensCnt;
            if (ob.kind == ObligationKind::ProveCheck) ++prvCnt;
            if (ob.kind == ObligationKind::AssertCheck) ++asrtCnt;
            if (ob.kind == ObligationKind::TrustmeCheck) ++trstCnt;
        }
        CHECK(reqCnt == 1 && ensCnt == 2 && prvCnt == 1 && asrtCnt == 1 && trstCnt == 1);
    }

    // 8) Y011-C tightened boundaries: clamp contractExprValid propagation & no user fn calls in contracts.
    {
        Pipeline pBadClamp("func f() i32 { prove clamp(1 / 0, 0..10) >= 0; return 0; }");
        CHECK(pBadClamp.parsed.ok() && pBadClamp.sema.ok() && pBadClamp.facts.hasErrors());

        Pipeline pCodeFnInContract(
            "code func id(x: i32) i32 ensures result >= 0 { trustme x >= 0; return x; }\n"
            "func f(x: i32) i32 { prove id(x) >= 0; return 0; }\n");
        CHECK(pCodeFnInContract.parsed.ok() && pCodeFnInContract.sema.ok() &&
              pCodeFnInContract.facts.hasErrors());
    }
}

}  // namespace

int main() {
    testDeferredFacts();
    testMissingBindingsAndFallback();
    testConstantsAndCheckedParam();
    testAssignmentInvalidationSnapshotAndShadowing();
    testIfRefinementBranchJoinAndEarlyReturn();
    testUnreachableBranchesOverflowAndCodeSafety();
    testShortCircuitAndChainedComparisons();
    testConservativeLoopsUnsupportedOpsAndContracts();
    testCodeLetReachabilityAndRefinementPurity();
    testInterproceduralRequiresEnsuresAndForwardCalls();
    testAssertTrustmeProvenanceAndExactMath();
    testClampBoundsCyclicContractsAndCodeObligations();
    testContractSoundnessFixes();
    testLoopFixpointWideningNarrowingAndContracts();

    if (gFailures != 0) {
        std::cerr << "fact_analysis_tests failed with " << gFailures << " failure(s).\n";
        return 1;
    }

    std::cout << "All fact analysis tests passed.\n";
    return 0;
}
