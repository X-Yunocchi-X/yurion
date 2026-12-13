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

    explicit Pipeline(std::string src) : source(std::move(src)) {
        lexed = lex(source);
        parsed = parse(lexed);
        sema = analyze(parsed);
        facts = analyzeFacts(parsed, sema);
    }
};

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

    CHECK(p.parsed.ok() && p.sema.ok());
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

    // Unverified contracts must emit explicit notes and must NOT be silently treated as verified.
    CHECK(p.facts.diagnostics.size() >= 2);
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
            CHECK(chk.exactMathRange == IntInterval::closed(-2147483647LL, 2147483648LL));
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

}  // namespace

int main() {
    testConstantsAndCheckedParam();
    testAssignmentInvalidationSnapshotAndShadowing();
    testIfRefinementBranchJoinAndEarlyReturn();
    testUnreachableBranchesOverflowAndCodeSafety();
    testShortCircuitAndChainedComparisons();
    testConservativeLoopsUnsupportedOpsAndContracts();
    testCodeLetReachabilityAndRefinementPurity();

    if (gFailures != 0) {
        std::cerr << "fact_analysis_tests failed with " << gFailures << " failure(s).\n";
        return 1;
    }

    std::cout << "All fact analysis tests passed.\n";
    return 0;
}
