#include "parser.hpp"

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

ParseResult parseSource(const std::string& source) {
    return parse(lex(source));
}

void testFunctionsAndCalls() {
    const std::string source =
        "func helper() void {\n"
        "    return;\n"
        "}\n"
        "export func add(a: i32, b: i32) i32 {\n"
        "    helper();\n"
        "    return a + b;\n"
        "}\n";

    const ParseResult res = parseSource(source);
    CHECK(res.ok());
    CHECK(res.program.functions.size() == 2);
    if (res.program.functions.size() == 2) {
        const auto& f0 = res.program.functions[0];
        CHECK(!f0.isExported);
        CHECK(f0.name == "helper");
        CHECK(f0.params.empty());
        CHECK(f0.returnTypeName == "void");
        CHECK(f0.body != nullptr && f0.body->statements.size() == 1);
        const auto* ret0 = dynamic_cast<const ReturnStmt*>(f0.body->statements[0].get());
        CHECK(ret0 != nullptr && ret0->value == nullptr);

        const auto& f1 = res.program.functions[1];
        CHECK(f1.isExported);
        CHECK(f1.name == "add");
        CHECK(f1.params.size() == 2);
        CHECK(f1.returnTypeName == "i32");
        CHECK(f1.body != nullptr && f1.body->statements.size() == 2);
        CHECK(dynamic_cast<const CallStmt*>(f1.body->statements[0].get()) != nullptr);
        const auto* ret1 = dynamic_cast<const ReturnStmt*>(f1.body->statements[1].get());
        CHECK(ret1 != nullptr && ret1->value != nullptr);
    }
}

void testOperatorPrecedenceAndAssociativity() {
    // 1) Bitwise AND binds tighter than equality: `x & mask == 0` -> `(x & mask) == 0`
    {
        const std::string source =
            "func f(x: i32, mask: i32) bool {\n"
            "    return x & mask == 0;\n"
            "}\n";
        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        if (res.ok()) {
            const auto* ret =
                dynamic_cast<const ReturnStmt*>(res.program.functions[0].body->statements[0].get());
            CHECK(ret != nullptr);
            const auto* eq = dynamic_cast<const BinaryExpr*>(ret->value.get());
            CHECK(eq != nullptr && eq->op == BinaryOp::Eq);
            if (eq) {
                const auto* bitAnd = dynamic_cast<const BinaryExpr*>(eq->left.get());
                CHECK(bitAnd != nullptr && bitAnd->op == BinaryOp::BitAnd);
                const auto* zero = dynamic_cast<const IntegerExpr*>(eq->right.get());
                CHECK(zero != nullptr && zero->rawText == "0");
            }
        }
    }

    // 2) Left-associativity: `1 - 2 - 3` -> `(1 - 2) - 3`
    {
        const std::string source = "func f() i32 { return 1 - 2 - 3; }";
        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        if (res.ok()) {
            const auto* ret =
                dynamic_cast<const ReturnStmt*>(res.program.functions[0].body->statements[0].get());
            const auto* outer = dynamic_cast<const BinaryExpr*>(ret->value.get());
            CHECK(outer != nullptr && outer->op == BinaryOp::Sub);
            if (outer) {
                const auto* inner = dynamic_cast<const BinaryExpr*>(outer->left.get());
                CHECK(inner != nullptr && inner->op == BinaryOp::Sub);
                const auto* three = dynamic_cast<const IntegerExpr*>(outer->right.get());
                CHECK(three != nullptr && three->rawText == "3");
            }
        }
    }

    // 3) Unary right-associativity and precedence over binary: `~ -x + y * z`
    {
        const std::string source = "func f(x: i32, y: i32, z: i32) i32 { return ~ -x + y * z; }";
        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        if (res.ok()) {
            const auto* ret =
                dynamic_cast<const ReturnStmt*>(res.program.functions[0].body->statements[0].get());
            const auto* add = dynamic_cast<const BinaryExpr*>(ret->value.get());
            CHECK(add != nullptr && add->op == BinaryOp::Add);
            if (add) {
                const auto* bitNot = dynamic_cast<const UnaryExpr*>(add->left.get());
                CHECK(bitNot != nullptr && bitNot->op == UnaryOp::BitNot);
                if (bitNot) {
                    const auto* neg = dynamic_cast<const UnaryExpr*>(bitNot->operand.get());
                    CHECK(neg != nullptr && neg->op == UnaryOp::Minus);
                }
                const auto* mul = dynamic_cast<const BinaryExpr*>(add->right.get());
                CHECK(mul != nullptr && mul->op == BinaryOp::Mul);
            }
        }
    }

    // 4) Full chain: `a || b && c == d < e | f ^ g & h << i + j * k`
    {
        const std::string source =
            "func f(a: bool, b: bool, c: i32, d: i32, e: i32, f: i32, g: i32, h: i32, i: i32, j: i32, k: i32) bool {\n"
            "    return a || b && c == d < e | f ^ g & h << i + j * k;\n"
            "}\n";
        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        if (res.ok()) {
            const auto* ret =
                dynamic_cast<const ReturnStmt*>(res.program.functions[0].body->statements[0].get());
            const auto* lor = dynamic_cast<const BinaryExpr*>(ret->value.get());
            CHECK(lor != nullptr && lor->op == BinaryOp::LogicalOr);
            const auto* land = lor ? dynamic_cast<const BinaryExpr*>(lor->right.get()) : nullptr;
            CHECK(land != nullptr && land->op == BinaryOp::LogicalAnd);
            const auto* eq = land ? dynamic_cast<const BinaryExpr*>(land->right.get()) : nullptr;
            CHECK(eq != nullptr && eq->op == BinaryOp::Eq);
        }
    }
}

void testDeclarationsAssignmentsAndControlFlow() {
    const std::string source =
        "func demo(n: i32, nums: i32) i32 {\n"
        "    let a: i32 = 10;\n"
        "    let b = 20;\n"
        "    var c: i32 = 30;\n"
        "    const N: i32 = 64;\n"
        "    c = 40;\n"
        "    c += 1; c -= 1; c *= 2; c /= 2; c %= 3;\n"
        "    c &= 7; c |= 8; c ^= 1; c <<= 1; c >>= 1;\n"
        "    c++;\n"
        "    c--;\n"
        "    if a > b {\n"
        "        return a;\n"
        "    } else if a == b {\n"
        "        return 0;\n"
        "    } else {\n"
        "        return b;\n"
        "    }\n"
        "}\n";

    const ParseResult res = parseSource(source);
    CHECK(res.ok());
    if (res.ok()) {
        const auto& stmts = res.program.functions[0].body->statements;
        CHECK(stmts.size() == 18);
        const auto* ifStmt = dynamic_cast<const IfStmt*>(stmts.back().get());
        CHECK(ifStmt != nullptr);
        if (ifStmt) {
            const auto* elseIf = dynamic_cast<const IfStmt*>(ifStmt->elseBranch.get());
            CHECK(elseIf != nullptr);
            if (elseIf) {
                CHECK(dynamic_cast<const BlockStmt*>(elseIf->elseBranch.get()) != nullptr);
            }
        }
    }
}

void testUnifiedForLoops() {
    const std::string source =
        "func loops(n: i32, nums: i32) void {\n"
        "    var i = 0;\n"
        "    for i < 10 {\n"
        "        i++;\n"
        "    }\n"
        "    for j in 0..n {\n"
        "        i += j;\n"
        "    }\n"
        "    for num in nums {\n"
        "        i += num;\n"
        "    }\n"
        "    for {\n"
        "        return;\n"
        "    }\n"
        "}\n";

    const ParseResult res = parseSource(source);
    CHECK(res.ok());
    if (res.ok()) {
        const auto& stmts = res.program.functions[0].body->statements;
        CHECK(stmts.size() == 5);
        CHECK(dynamic_cast<const ForCondStmt*>(stmts[1].get()) != nullptr);

        const auto* rangeLoop = dynamic_cast<const ForInStmt*>(stmts[2].get());
        CHECK(rangeLoop != nullptr);
        if (rangeLoop) {
            CHECK(rangeLoop->varName == "j");
            CHECK(dynamic_cast<const RangeExpr*>(rangeLoop->iterable.get()) != nullptr);
        }

        const auto* containerLoop = dynamic_cast<const ForInStmt*>(stmts[3].get());
        CHECK(containerLoop != nullptr);
        if (containerLoop) {
            CHECK(containerLoop->varName == "num");
            const auto* iterName = dynamic_cast<const NameExpr*>(containerLoop->iterable.get());
            CHECK(iterName != nullptr && iterName->name == "nums");
        }

        CHECK(dynamic_cast<const ForInfiniteStmt*>(stmts[4].get()) != nullptr);
    }
}

void testSyntaxErrors() {
    const std::vector<std::string> invalidPrograms = {
        "func f() i32 { var a = 0; ++a; return a; }",
        "func f() i32 { var a = 0; --a; return a; }",
        "func f() i32 { var a = 0; let x = a++; return x; }",
        "func f() i32 { var a = 0; let y = (a = 10); return y; }",
        "func f() i32 { var a = 0; var b = 0; a = b = 10; return a; }",
        "func f() { return; }",                 // missing explicit return type
        "func f() void { let x: i32; }",        // missing initializer
        "func f() void { let x = 1 }",          // missing semicolon
        "func f(a: i32 { return; }",            // missing ')'
        "func f() void { if true return; }",    // missing '{'
        "func f(a: i32",                        // unexpected EOF
        "func f() void { let x = @; }",         // lexical error must stop parser
        "code export func f() i32 { return 1; }",
        "func f() void { code var x = 1; }",
        "func f() void { code const X = 1; }",
        "func f(x: i32) i32 { return x -> add; }",
        "func f(x: i32) i32 { return x -> 123; }",
        "func f(x: i32) i32 { return x -> (add)(); }",
        "func f(x: i32) i32 requires { return x; }",
        "func f(x: i32) i32 { prove x > 0 }",
        "func f(x: i32) i32 { assert ; return x; }",
        "func f(x: i32) i32 { trustme x > 0 }",
    };

    for (const auto& src : invalidPrograms) {
        const ParseResult res = parseSource(src);
        CHECK(!res.ok());
    }
}

void testCodeAndArrowCallParsing() {
    // 1) code func, code let shorthand block, standalone code block, arrow call chaining
    {
        const std::string source =
            "code func add(x: i32, y: i32) i32 { return x + y; }\n"
            "code func square(x: i32) i32 { return x * x; }\n"
            "code func transform(x: i32) i32 {\n"
            "    return x -> add(10) -> square();\n"
            "}\n"
            "export func calculate(x: i32) i32 {\n"
            "    code let task = {\n"
            "        let a = transform(x);\n"
            "        return a + 1;\n"
            "    };\n"
            "    return code { return task + 2; };\n"
            "}\n";

        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        CHECK(res.program.functions.size() == 4);
        if (res.ok() && res.program.functions.size() == 4) {
            CHECK(res.program.functions[0].isCode);
            CHECK(!res.program.functions[3].isCode);
            CHECK(res.program.functions[3].isExported);

            // Verify `x -> add(10) -> square()` parses as `square(add(x, 10))`.
            const auto* retTransform = dynamic_cast<const ReturnStmt*>(
                res.program.functions[2].body->statements[0].get());
            const auto* outerCall =
                retTransform ? dynamic_cast<const CallExpr*>(retTransform->value.get()) : nullptr;
            CHECK(outerCall != nullptr && outerCall->callee == "square" &&
                  outerCall->isArrowCall && outerCall->args.size() == 1);
            const auto* innerCall =
                (outerCall && outerCall->args.size() == 1)
                    ? dynamic_cast<const CallExpr*>(outerCall->args[0].get())
                    : nullptr;
            CHECK(innerCall != nullptr && innerCall->callee == "add" &&
                  innerCall->isArrowCall && innerCall->args.size() == 2);

            // Verify `code let task = { ... };` has CodeBlockExpr initializer.
            const auto* taskDecl = dynamic_cast<const VarDeclStmt*>(
                res.program.functions[3].body->statements[0].get());
            CHECK(taskDecl != nullptr && taskDecl->isCode);
            CHECK(taskDecl && dynamic_cast<const CodeBlockExpr*>(taskDecl->initializer.get()) != nullptr);

            // Verify standalone `code { ... }`.
            const auto* retCalc = dynamic_cast<const ReturnStmt*>(
                res.program.functions[3].body->statements[1].get());
            CHECK(retCalc && dynamic_cast<const CodeBlockExpr*>(retCalc->value.get()) != nullptr);
        }
    }

    // 2) Arrow precedence: `a + b -> square()` parses as `a + square(b)`.
    {
        const std::string source = "func f(a: i32, b: i32) i32 { return a + b -> square(); }";
        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        if (res.ok()) {
            const auto* ret =
                dynamic_cast<const ReturnStmt*>(res.program.functions[0].body->statements[0].get());
            const auto* add = ret ? dynamic_cast<const BinaryExpr*>(ret->value.get()) : nullptr;
            CHECK(add != nullptr && add->op == BinaryOp::Add);
            const auto* rhsCall =
                add ? dynamic_cast<const CallExpr*>(add->right.get()) : nullptr;
            CHECK(rhsCall != nullptr && rhsCall->callee == "square" && rhsCall->args.size() == 1);
        }
    }

    // 3) Parenthesized arrow: `(a + b) -> square()` parses as `square(a + b)`.
    {
        const std::string source = "func f(a: i32, b: i32) i32 { return (a + b) -> square(); }";
        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        if (res.ok()) {
            const auto* ret =
                dynamic_cast<const ReturnStmt*>(res.program.functions[0].body->statements[0].get());
            const auto* call = ret ? dynamic_cast<const CallExpr*>(ret->value.get()) : nullptr;
            CHECK(call != nullptr && call->callee == "square" && call->args.size() == 1);
            const auto* argAdd =
                (call && call->args.size() == 1)
                    ? dynamic_cast<const BinaryExpr*>(call->args[0].get())
                    : nullptr;
            CHECK(argAdd != nullptr && argAdd->op == BinaryOp::Add);
        }
    }

    // 4) Standalone arrow call statement: `x -> notify();`.
    {
        const std::string source = "func f(x: i32) void { x -> notify(); }";
        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        if (res.ok()) {
            const auto* callStmt =
                dynamic_cast<const CallStmt*>(res.program.functions[0].body->statements[0].get());
            CHECK(callStmt != nullptr && callStmt->call->callee == "notify" &&
                  callStmt->call->args.size() == 1 && callStmt->call->isArrowCall);
        }
    }
}

void testContractsRangesAndChainedComparisons() {
    // 1) Function contracts, inclusive/exclusive ranges, and local contract statements
    {
        const std::string source =
            "code func square(x: i32) i32\n"
            "    requires x in 0..100\n"
            "    ensures result in 0..=9801\n"
            "{\n"
            "    let y = x * x;\n"
            "    prove y >= 0;\n"
            "    assert y in 0..=9801;\n"
            "    trustme 0 <= y <= 9801;\n"
            "    return y;\n"
            "}\n";

        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        if (res.ok()) {
            const auto& fn = res.program.functions[0];
            CHECK(fn.isCode && fn.contracts.size() == 2);
            if (fn.contracts.size() == 2) {
                CHECK(fn.contracts[0].kind == ContractClauseKind::Requires);
                const auto* inOpen = dynamic_cast<const InExpr*>(fn.contracts[0].predicate.get());
                CHECK(inOpen != nullptr);
                const auto* openRange =
                    inOpen ? dynamic_cast<const RangeExpr*>(inOpen->domain.get()) : nullptr;
                CHECK(openRange != nullptr && !openRange->isInclusive);

                CHECK(fn.contracts[1].kind == ContractClauseKind::Ensures);
                const auto* inClosed = dynamic_cast<const InExpr*>(fn.contracts[1].predicate.get());
                CHECK(inClosed != nullptr);
                const auto* closedRange =
                    inClosed ? dynamic_cast<const RangeExpr*>(inClosed->domain.get()) : nullptr;
                CHECK(closedRange != nullptr && closedRange->isInclusive);
            }

            const auto& stmts = fn.body->statements;
            CHECK(stmts.size() == 5);
            const auto* proveStmt = dynamic_cast<const ContractStmt*>(stmts[1].get());
            const auto* assertStmt = dynamic_cast<const ContractStmt*>(stmts[2].get());
            const auto* trustmeStmt = dynamic_cast<const ContractStmt*>(stmts[3].get());
            CHECK(proveStmt != nullptr && proveStmt->kind == ContractStmtKind::Prove);
            CHECK(assertStmt != nullptr && assertStmt->kind == ContractStmtKind::Assert);
            CHECK(trustmeStmt != nullptr && trustmeStmt->kind == ContractStmtKind::Trustme);
        }
    }

    // 2) Chained comparisons preserve single operand occurrence and work with && / ||
    {
        const std::string source =
            "func check(a: i32, b: i32, c: i32) bool {\n"
            "    return 0 <= f(a) < b <= c && a in 0..=10;\n"
            "}\n";
        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        if (res.ok()) {
            const auto* ret =
                dynamic_cast<const ReturnStmt*>(res.program.functions[0].body->statements[0].get());
            const auto* land = ret ? dynamic_cast<const BinaryExpr*>(ret->value.get()) : nullptr;
            CHECK(land != nullptr && land->op == BinaryOp::LogicalAnd);
            const auto* chain =
                land ? dynamic_cast<const ChainedComparisonExpr*>(land->left.get()) : nullptr;
            CHECK(chain != nullptr);
            if (chain) {
                CHECK(chain->operands.size() == 4);
                CHECK(chain->ops.size() == 3);
                CHECK(chain->ops[0] == BinaryOp::Le);
                CHECK(chain->ops[1] == BinaryOp::Lt);
                CHECK(chain->ops[2] == BinaryOp::Le);
                CHECK(dynamic_cast<const CallExpr*>(chain->operands[1].get()) != nullptr);
            }
            CHECK(land && dynamic_cast<const InExpr*>(land->right.get()) != nullptr);
        }
    }

    // 3) Inclusive range in for-in loop and built-in clamp calls (direct & arrow form)
    {
        const std::string source =
            "func sum(x: i32) i32 {\n"
            "    var s = clamp(x, 0..100);\n"
            "    let t = x -> clamp(0..=100);\n"
            "    for i in 0..=10 { s += i; }\n"
            "    return s + t;\n"
            "}\n";
        const ParseResult res = parseSource(source);
        CHECK(res.ok());
        if (res.ok()) {
            const auto& stmts = res.program.functions[0].body->statements;
            const auto* sDecl = dynamic_cast<const VarDeclStmt*>(stmts[0].get());
            const auto* c1 = sDecl ? dynamic_cast<const CallExpr*>(sDecl->initializer.get()) : nullptr;
            CHECK(c1 != nullptr && c1->callee == "clamp" && c1->args.size() == 2);
            const auto* r1 =
                (c1 && c1->args.size() == 2) ? dynamic_cast<const RangeExpr*>(c1->args[1].get()) : nullptr;
            CHECK(r1 != nullptr && !r1->isInclusive);

            const auto* tDecl = dynamic_cast<const VarDeclStmt*>(stmts[1].get());
            const auto* c2 = tDecl ? dynamic_cast<const CallExpr*>(tDecl->initializer.get()) : nullptr;
            CHECK(c2 != nullptr && c2->callee == "clamp" && c2->isArrowCall && c2->args.size() == 2);
            const auto* r2 =
                (c2 && c2->args.size() == 2) ? dynamic_cast<const RangeExpr*>(c2->args[1].get()) : nullptr;
            CHECK(r2 != nullptr && r2->isInclusive);

            const auto* loop = dynamic_cast<const ForInStmt*>(stmts[2].get());
            const auto* range =
                loop ? dynamic_cast<const RangeExpr*>(loop->iterable.get()) : nullptr;
            CHECK(range != nullptr && range->isInclusive);
        }
    }
}

}  // namespace

int main() {
    testFunctionsAndCalls();
    testOperatorPrecedenceAndAssociativity();
    testDeclarationsAssignmentsAndControlFlow();
    testUnifiedForLoops();
    testSyntaxErrors();
    testCodeAndArrowCallParsing();
    testContractsRangesAndChainedComparisons();

    if (gFailures != 0) {
        std::cerr << "parser_tests failed with " << gFailures << " failure(s).\n";
        return 1;
    }

    std::cout << "All parser tests passed.\n";
    return 0;
}
