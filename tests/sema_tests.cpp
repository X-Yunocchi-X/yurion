#include "sema.hpp"

#include <iostream>
#include <string>
#include <string_view>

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

SemaResult analyzeSource(const std::string& source) {
    const LexResult lexed = lex(source);
    const ParseResult parsed = parse(lexed);
    return analyze(parsed);
}

bool hasErrorContaining(const SemaResult& res, std::string_view needle) {
    for (const auto& err : res.errors) {
        if (err.message.find(needle) != std::string::npos) {
            return true;
        }
    }
    return false;
}

void testRequiredFullProgram() {
    const std::string source =
        "func square(x: i32) i32 {\n"
        "    return x * x;\n"
        "}\n"
        "\n"
        "export func calculate(n: i32) i32 {\n"
        "    var result: i32 = 0;\n"
        "\n"
        "    for i in 0..n {\n"
        "        let value = square(i);\n"
        "\n"
        "        if value > 100 {\n"
        "            result += 100;\n"
        "        } else {\n"
        "            result += value;\n"
        "        }\n"
        "    }\n"
        "\n"
        "    var count = 0;\n"
        "\n"
        "    for count < 10 {\n"
        "        result += count;\n"
        "        count++;\n"
        "    }\n"
        "\n"
        "    return result;\n"
        "}\n";

    const SemaResult res = analyzeSource(source);
    CHECK(res.ok());
}

void testForwardCallVoidAndNestedScopes() {
    const std::string source =
        "func entry() i32 {\n"
        "    notify();\n"
        "    let x = 10;\n"
        "    {\n"
        "        let x = x + 5;\n"
        "        var y = x;\n"
        "        y += helper(y);\n"
        "    }\n"
        "    return helper(x);\n"
        "}\n"
        "func helper(v: i32) i32 {\n"
        "    return v << 1;\n"
        "}\n"
        "func notify() void {\n"
        "    if true {\n"
        "        return;\n"
        "    }\n"
        "}\n";

    const SemaResult res = analyzeSource(source);
    CHECK(res.ok());
}

void testConstAndIntegerBoundaries() {
    {
        const std::string valid =
            "func f() i32 {\n"
            "    const A: i32 = 10;\n"
            "    const B = A;\n"
            "    const ENABLED = true;\n"
            "    const MAX_VAL: i32 = 2147483647;\n"
            "    const MIN_VAL: i32 = -2147483648;\n"
            "    if ENABLED {\n"
            "        return B + MAX_VAL;\n"
            "    } else {\n"
            "        return MIN_VAL;\n"
            "    }\n"
            "}\n";
        CHECK(analyzeSource(valid).ok());
    }

    // 2147483648 without unary minus is out of i32 range.
    {
        const std::string src = "func f() i32 { return 2147483648; }";
        const SemaResult res = analyzeSource(src);
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "out of i32 range"));
    }

    // -2147483649 is out of i32 range.
    {
        const std::string src = "func f() i32 { return -2147483649; }";
        const SemaResult res = analyzeSource(src);
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "out of i32 range"));
    }

    // const initialized from runtime `let` must fail.
    {
        const std::string src = "func f() i32 { let x = 1; const C = x; return C; }";
        const SemaResult res = analyzeSource(src);
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "non-const"));
    }

    // const expression evaluation is not supported yet.
    {
        const std::string src = "func f() i32 { const C = 1 + 2; return C; }";
        const SemaResult res = analyzeSource(src);
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "not supported yet"));
    }
}

void testImmutabilityScopesAndRedeclaration() {
    // Cannot assign to let.
    CHECK(!analyzeSource("func f() void { let x = 1; x = 2; }").ok());
    // Cannot assign to const.
    CHECK(!analyzeSource("func f() void { const X = 1; X = 2; }").ok());
    // Cannot assign to parameter.
    CHECK(!analyzeSource("func f(p: i32) void { p = 2; }").ok());
    // Cannot assign to loop variable.
    CHECK(!analyzeSource("func f() void { for i in 0..10 { i = 5; } }").ok());
    // Cannot ++ immutable binding.
    CHECK(!analyzeSource("func f() void { let x = 1; x++; }").ok());
    // Duplicate declaration in same scope.
    CHECK(!analyzeSource("func f() void { let x = 1; let x = 2; }").ok());
    // Parameter and outermost function body share the same scope.
    CHECK(!analyzeSource("func f(x: i32) void { let x = 1; }").ok());
    // Self-referential initializer with no outer binding must fail.
    CHECK(!analyzeSource("func f() void { let x = x; }").ok());
    // Undeclared variable.
    CHECK(!analyzeSource("func f() i32 { return missing; }").ok());
}

void testTypeChecksAndUnsupportedFeatures() {
    // Planned but unsupported types report clearly.
    {
        const SemaResult res = analyzeSource("func f(x: i64) void {}");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "not supported yet"));
    }
    // Container for-in parses cleanly, but sema reports unsupported iterable.
    {
        const SemaResult res =
            analyzeSource("func f(nums: i32) void { for num in nums { let a = num; } }");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "not supported yet"));
    }
    // Range bounds must be i32.
    CHECK(!analyzeSource("func f() void { for i in true..10 {} }").ok());
    // Condition must be bool.
    CHECK(!analyzeSource("func f() void { if 1 {} }").ok());
    CHECK(!analyzeSource("func f() void { for 1 {} }").ok());
    // No implicit conversion between bool and i32.
    CHECK(!analyzeSource("func f() i32 { return true + 1; }").ok());
    CHECK(!analyzeSource("func f() bool { return 1 == true; }").ok());
    CHECK(!analyzeSource("func f() void { var b = true; b++; }").ok());
    CHECK(!analyzeSource("func f() void { var b = true; b += 1; }").ok());
    // void misuse.
    CHECK(!analyzeSource("func v() void {} func f() void { let x = v(); }").ok());
    CHECK(!analyzeSource("func f(x: void) void {}").ok());
    CHECK(!analyzeSource("func f() void { return 1; }").ok());
    CHECK(!analyzeSource("func f() i32 { return; }").ok());
}

void testFunctionChecksAndReturnPaths() {
    // Duplicate function name.
    CHECK(!analyzeSource("func f() void {} func f() void {}").ok());
    // Duplicate parameter name.
    CHECK(!analyzeSource("func f(a: i32, a: i32) void {}").ok());
    // Wrong argument count / type.
    CHECK(!analyzeSource("func g(a: i32) i32 { return a; } func f() i32 { return g(); }").ok());
    CHECK(!analyzeSource("func g(a: i32) i32 { return a; } func f() i32 { return g(true); }").ok());
    // Missing return in non-void function.
    CHECK(!analyzeSource("func f(a: i32) i32 { if a > 0 { return 1; } }").ok());
    // Condition/range loop might execute 0 times, so not guaranteed to return.
    CHECK(!analyzeSource("func f(n: i32) i32 { for i in 0..n { return i; } }").ok());
    // Infinite loop without break cannot fall through to end of function (ordinary context only).
    CHECK(analyzeSource("func f() i32 { for { let x = 1; } }").ok());
    CHECK(analyzeSource("func f(b: bool) i32 { for b { let x = 1; } return 0; }").ok());
    CHECK(analyzeSource("func f(b: bool) i32 { assert b; return 0; }").ok());

    // Code contexts forbid unbounded condition loops, infinite loops, and assert.
    CHECK(!analyzeSource("code func f() i32 { for {} }").ok());
    CHECK(!analyzeSource("code func f() i32 { for { code let t = { return 1; }; } }").ok());
    CHECK(!analyzeSource("code func f(b: bool) i32 { if b { return 1; } else { for {} } }").ok());
    CHECK(!analyzeSource("code func f() i32 { for {} return 10; }").ok());
    CHECK(!analyzeSource("code func f(b: bool) i32 { for { if b { return 1; } } }").ok());
    CHECK(!analyzeSource("code func f(b: bool) i32 { for b { return 1; } return 0; }").ok());
    CHECK(!analyzeSource("code func f(b: bool) i32 { assert b; return 0; }").ok());
    CHECK(!analyzeSource("func f(b: bool) i32 { code let t = { for {} return 1; }; return t; }").ok());
    CHECK(!analyzeSource("func f(b: bool) i32 { code let t = { for b { return 1; } return 0; }; return t; }").ok());
    CHECK(!analyzeSource("func f(b: bool) i32 { code let t = { assert b; return 1; }; return t; }").ok());
    // Exported functions must not conflict with reserved C runtime symbols.
    CHECK(!analyzeSource("export func fputs(x: i32) i32 { return x; }").ok());
    CHECK(!analyzeSource("export func fflush() void { return; }").ok());
    CHECK(!analyzeSource("export func _exit(x: i32) void { return; }").ok());
    CHECK(analyzeSource("func fputs(x: i32) i32 { return x; }").ok());
    // Syntax error must stop semantic analysis.
    {
        const SemaResult res = analyzeSource("func f() i32 { let x = ; }");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "syntax errors"));
    }
}

void testCodeCoreProgramAndMetadata() {
    const std::string source =
        "code func add(x: i32, y: i32) i32 {\n"
        "    return x + y;\n"
        "}\n"
        "\n"
        "code func square(x: i32) i32 {\n"
        "    return x * x;\n"
        "}\n"
        "\n"
        "code func transform(x: i32) i32 {\n"
        "    return x\n"
        "        -> add(10)\n"
        "        -> square();\n"
        "}\n"
        "\n"
        "export func calculate(x: i32) i32 {\n"
        "    code let task = {\n"
        "        let a = transform(x);\n"
        "        let b = a + 10;\n"
        "        return b * 2;\n"
        "    };\n"
        "\n"
        "    return task;\n"
        "}\n";

    const LexResult lexed = lex(source);
    const ParseResult parsed = parse(lexed);
    CHECK(parsed.ok());
    const SemaResult sema = analyze(parsed);
    CHECK(sema.ok());

    if (parsed.ok() && sema.ok()) {
        // Verify function metadata.
        CHECK(sema.functions.size() == 4);
        CHECK(sema.functions[0].isCode && !sema.functions[0].isExported);
        CHECK(!sema.functions[3].isCode && sema.functions[3].isExported);

        // Verify `task` is a Code<i32> binding, and `return task;` materializes it.
        const auto& calcStmts = parsed.program.functions[3].body->statements;
        const auto* taskDecl = dynamic_cast<const VarDeclStmt*>(calcStmts[0].get());
        CHECK(taskDecl != nullptr);
        if (taskDecl) {
            const auto symIt = sema.varDeclSymbols.find(taskDecl);
            CHECK(symIt != sema.varDeclSymbols.end());
            if (symIt != sema.varDeclSymbols.end()) {
                const SymbolInfo& sym = sema.symbols[symIt->second];
                CHECK(sym.baseType == Type::I32);
                CHECK(sym.valueKind == ValueKind::Code);
            }
            const auto* codeBlk = dynamic_cast<const CodeBlockExpr*>(taskDecl->initializer.get());
            CHECK(codeBlk != nullptr);
            if (codeBlk) {
                const auto blkRetIt = sema.codeBlockReturnTypes.find(codeBlk);
                CHECK(blkRetIt != sema.codeBlockReturnTypes.end() && blkRetIt->second == Type::I32);
            }
        }

        const auto* retTask = dynamic_cast<const ReturnStmt*>(calcStmts[1].get());
        CHECK(retTask != nullptr && retTask->value != nullptr);
        if (retTask && retTask->value) {
            CHECK(sema.materializedExprs.count(retTask->value.get()) == 1);
        }
    }
}

void testCodeContextPropagationAndMaterialization() {
    const std::string source =
        "code func square(x: i32) i32 { return x * x; }\n"
        "func calculate(x: i32) i32 {\n"
        "    code let a = square(x);\n"
        "    code let b = a + 20;\n"
        "    let c = b;\n"
        "    let d = a + 10;\n"
        "    code let flag = {\n"
        "        if x > 0 {\n"
        "            return true;\n"
        "        }\n"
        "        return false;\n"
        "    };\n"
        "    if flag {\n"
        "        return c + d;\n"
        "    }\n"
        "    return code { return c * 2; };\n"
        "}\n";

    const LexResult lexed = lex(source);
    const ParseResult parsed = parse(lexed);
    CHECK(parsed.ok());
    const SemaResult sema = analyze(parsed);
    CHECK(sema.ok());

    if (parsed.ok() && sema.ok()) {
        const auto& stmts = parsed.program.functions[1].body->statements;
        // `let d = a + 10;` -> `a` is materialized, while `a + 10` stays Normal/Value.
        const auto* dDecl = dynamic_cast<const VarDeclStmt*>(stmts[3].get());
        const auto* addExpr =
            dDecl ? dynamic_cast<const BinaryExpr*>(dDecl->initializer.get()) : nullptr;
        CHECK(addExpr != nullptr);
        if (addExpr) {
            CHECK(sema.exprContexts.at(addExpr) == EvalContext::Normal);
            CHECK(sema.exprTypes.at(addExpr) == (ExprType{Type::I32, ValueKind::Value}));
            CHECK(sema.materializedExprs.count(addExpr->left.get()) == 1);
            CHECK(sema.materializedExprs.count(addExpr->right.get()) == 0);
        }

        // `code let flag = { ... }` infers Code<bool>.
        const auto* flagDecl = dynamic_cast<const VarDeclStmt*>(stmts[4].get());
        CHECK(flagDecl != nullptr);
        if (flagDecl) {
            const SymbolInfo& sym = sema.symbols[sema.varDeclSymbols.at(flagDecl)];
            CHECK(sym.baseType == Type::Bool && sym.valueKind == ValueKind::Code);
        }
    }
}

void testCodeErrorsAndTemporaryLimits() {
    // 1) Direct export of code function is forbidden.
    {
        const SemaResult res = analyzeSource("export code func f(x: i32) i32 { return x; }");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "cannot directly export"));
    }

    // 2) Code<void> is not supported (both code func and code block).
    {
        const SemaResult res = analyzeSource("code func f() void { return; }");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "Code<void>"));
    }
    {
        const SemaResult res = analyzeSource("func f() i32 { code let x = { return; }; return 0; }");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "Code<void>"));
    }

    // 3) Code calling normal function is forbidden in all Code contexts.
    {
        const SemaResult res = analyzeSource(
            "func normal(x: i32) i32 { return x; }\n"
            "code func bad(x: i32) i32 { return normal(x); }\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "cannot call normal function"));
    }
    {
        const SemaResult res = analyzeSource(
            "func normal(x: i32) i32 { return x; }\n"
            "func f(x: i32) i32 { code let a = normal(x); return a; }\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "cannot call normal function"));
    }
    {
        const SemaResult res = analyzeSource(
            "func normal(x: i32) i32 { return x; }\n"
            "func f(x: i32) i32 { return code { return normal(x); }; }\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "cannot call normal function"));
    }

    // 4) Inconsistent return types or missing return path in Code Block.
    {
        const SemaResult res = analyzeSource(
            "func f(c: bool) i32 {\n"
            "    code let t = {\n"
            "        if c { return 1; } else { return true; }\n"
            "    };\n"
            "    return t;\n"
            "}\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "inconsistent return type"));
    }
    {
        const SemaResult res = analyzeSource(
            "func f(c: bool) i32 {\n"
            "    code let t = { if c { return 1; } };\n"
            "    return t;\n"
            "}\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "does not return a value on all control paths"));
    }

    // 5) Arrow call argument count and type checking.
    {
        const SemaResult res = analyzeSource(
            "code func add(a: i32, b: i32) i32 { return a + b; }\n"
            "func f(x: i32) i32 { return x -> add(); }\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "expects 2 argument(s), got 1"));
    }
    {
        const SemaResult res = analyzeSource(
            "code func add(a: i32, b: i32) i32 { return a + b; }\n"
            "func f() i32 { return true -> add(1); }\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "expects 'i32', got 'bool'"));
    }

    // 6) Temporary capture restriction: outer mutable `var` cannot be captured in Code.
    {
        const SemaResult res = analyzeSource(
            "func f() i32 {\n"
            "    var m = 1;\n"
            "    code let t = m + 2;\n"
            "    return t;\n"
            "}\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "capturing outer mutable variable"));
    }
    {
        const SemaResult res = analyzeSource(
            "func f() i32 {\n"
            "    var m = 1;\n"
            "    return code { m = 2; return 0; };\n"
            "}\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "modifying outer variable"));
    }

    // 7) Code recursion (direct and mutual) is rejected in this phase.
    {
        const SemaResult res = analyzeSource(
            "code func rec(n: i32) i32 {\n"
            "    if n <= 0 { return 0; }\n"
            "    return rec(n - 1);\n"
            "}\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "recursion in 'code' function"));
    }
    {
        const SemaResult res = analyzeSource(
            "code func ping(n: i32) i32 { return pong(n); }\n"
            "code func pong(n: i32) i32 { return ping(n); }\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "recursion in 'code' function"));
    }
}

void testDeepNestedCodeBlockReturnBoundaries() {
    // Deeply nested `return code { ... }` forces `returnFrames_` vector reallocation
    // during recursive `analyzeExpr()`, verifying return type inference and boundaries.
    const std::string valid =
        "func deep(x: i32, flag: bool) i32 {\n"
        "    code let outer = {\n"
        "        if flag {\n"
        "            return code {\n"
        "                return code {\n"
        "                    return code {\n"
        "                        return code {\n"
        "                            return code {\n"
        "                                return x + 1;\n"
        "                            };\n"
        "                        };\n"
        "                    };\n"
        "                };\n"
        "            };\n"
        "        }\n"
        "        return code {\n"
        "            let innerBool = code {\n"
        "                return x > 0;\n"
        "            };\n"
        "            if innerBool {\n"
        "                return x * 2;\n"
        "            }\n"
        "            return 0;\n"
        "        };\n"
        "    };\n"
        "    return outer;\n"
        "}\n";

    const LexResult lexed = lex(valid);
    const ParseResult parsed = parse(lexed);
    CHECK(parsed.ok());
    const SemaResult sema = analyze(parsed);
    CHECK(sema.ok());

    if (parsed.ok() && sema.ok()) {
        const auto* outerDecl = dynamic_cast<const VarDeclStmt*>(
            parsed.program.functions[0].body->statements[0].get());
        CHECK(outerDecl != nullptr);
        if (outerDecl) {
            const auto* outerBlock =
                dynamic_cast<const CodeBlockExpr*>(outerDecl->initializer.get());
            CHECK(outerBlock != nullptr);
            if (outerBlock) {
                CHECK(sema.codeBlockReturnTypes.at(outerBlock) == Type::I32);
            }
        }
    }

    // Mismatched return type across deeply nested Code Block branches must be caught.
    const std::string mismatch =
        "func badDeep(x: i32, flag: bool) i32 {\n"
        "    code let outer = {\n"
        "        if flag {\n"
        "            return code {\n"
        "                return code {\n"
        "                    return code {\n"
        "                        return code {\n"
        "                            return x + 1;\n"
        "                        };\n"
        "                    };\n"
        "                };\n"
        "            };\n"
        "        }\n"
        "        return code {\n"
        "            return true;\n"
        "        };\n"
        "    };\n"
        "    return outer;\n"
        "}\n";

    const SemaResult badRes = analyzeSource(mismatch);
    CHECK(!badRes.ok());
    CHECK(hasErrorContaining(badRes, "inconsistent return type"));
}

void testContractsValidCasesAndMetadata() {
    const std::string source =
        "code func square(x: i32) i32\n"
        "    requires x in 0..100\n"
        "    requires 0 <= x < 100\n"
        "    ensures result in 0..=9801\n"
        "    ensures result >= 0\n"
        "{\n"
        "    let y = x * x;\n"
        "    prove y >= 0;\n"
        "    return y;\n"
        "}\n"
        "\n"
        "export func runSquare(x: i32) i32\n"
        "    ensures result in 0..=9801\n"
        "{\n"
        "    var result = 0;\n"
        "    code let cond = x in 0..100;\n"
        "    assert cond;\n"
        "    {\n"
        "        let clamped = x -> clamp(0..100);\n"
        "        let v = square(clamped);\n"
        "        trustme 0 <= v <= 9801;\n"
        "        result = v;\n"
        "    }\n"
        "    return result;\n"
        "}\n";

    const LexResult lexed = lex(source);
    const ParseResult parsed = parse(lexed);
    CHECK(parsed.ok());
    const SemaResult sema = analyze(parsed);
    CHECK(sema.ok());

    if (parsed.ok() && sema.ok()) {
        // Verify both functions recorded ensuresResultSymbols.
        const auto& sqFn = parsed.program.functions[0];
        const auto& runFn = parsed.program.functions[1];
        CHECK(sema.ensuresResultSymbols.count(&sqFn) == 1);
        CHECK(sema.ensuresResultSymbols.count(&runFn) == 1);
        if (sema.ensuresResultSymbols.count(&sqFn) == 1) {
            const SymbolInfo& sym = sema.symbols[sema.ensuresResultSymbols.at(&sqFn)];
            CHECK(sym.name == "result" && sym.baseType == Type::I32 &&
                  sym.bindingKind == BindingKind::ReturnResult &&
                  sym.valueKind == ValueKind::Code);
        }

        // Verify `assert cond;` in normal function marks `cond` as materialized.
        const auto* assertStmt =
            dynamic_cast<const ContractStmt*>(runFn.body->statements[2].get());
        CHECK(assertStmt != nullptr);
        if (assertStmt) {
            CHECK(sema.materializedExprs.count(assertStmt->predicate.get()) == 1);
        }
    }

    // Verify static `prove` on a `code let` binding does NOT mark it as materialized.
    {
        const std::string proveCodeSrc =
            "code func sq(x: i32) i32 { return x * x; }\n"
            "func f(x: i32) i32 {\n"
            "    code let a = sq(x);\n"
            "    prove a >= 0;\n"
            "    return 0;\n"
            "}\n";
        const LexResult lexed2 = lex(proveCodeSrc);
        const ParseResult parsed2 = parse(lexed2);
        CHECK(parsed2.ok());
        const SemaResult sema2 = analyze(parsed2);
        CHECK(sema2.ok());
        if (parsed2.ok() && sema2.ok()) {
            const auto* proveStmt = dynamic_cast<const ContractStmt*>(
                parsed2.program.functions[1].body->statements[1].get());
            const auto* ge =
                proveStmt ? dynamic_cast<const BinaryExpr*>(proveStmt->predicate.get()) : nullptr;
            CHECK(proveStmt != nullptr && ge != nullptr);
            if (proveStmt && ge) {
                CHECK(sema2.materializedExprs.count(proveStmt->predicate.get()) == 0);
                CHECK(sema2.materializedExprs.count(ge->left.get()) == 0);
            }
        }
    }
}

void testContractsNegativeCases() {
    // 1) Non-bool predicates in requires / ensures / prove / assert / trustme.
    CHECK(!analyzeSource("func f(x: i32) i32 requires x { return x; }").ok());
    CHECK(!analyzeSource("func f(x: i32) i32 ensures result { return x; }").ok());
    CHECK(!analyzeSource("func f(x: i32) i32 { prove x; return x; }").ok());
    CHECK(!analyzeSource("func f(x: i32) i32 { assert x + 1; return x; }").ok());
    CHECK(!analyzeSource("func f(x: i32) i32 { trustme 1; return x; }").ok());

    // 2) `result` is not visible in `requires`.
    {
        const SemaResult res =
            analyzeSource("func f(x: i32) i32 requires result > 0 { return x; }");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "undeclared identifier 'result'"));
    }

    // 3) `result` is not available in `ensures` of a `void` function.
    {
        const SemaResult res = analyzeSource("func f(x: i32) void ensures result > 0 {}");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "undeclared identifier 'result'"));
    }

    // 4) Parameter named `result` conflicts with `ensures`.
    {
        const SemaResult res =
            analyzeSource("func f(result: i32) i32 ensures result > 0 { return result; }");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "conflicts with return value 'result'"));
    }

    // 5) Function contracts cannot reference local variables declared inside body.
    CHECK(!analyzeSource("func f(x: i32) i32 requires y > 0 { let y = x; return y; }").ok());

    // 6) `code func` contract cannot call a normal function.
    {
        const SemaResult res = analyzeSource(
            "func helper(x: i32) bool { return x > 0; }\n"
            "code func f(x: i32) i32 requires helper(x) { return x; }\n");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "cannot call normal function"));
    }

    // 7) `in` range check type errors and unsupported non-range domain.
    CHECK(!analyzeSource("func f(b: bool) bool { return b in 0..10; }").ok());
    CHECK(!analyzeSource("func f(x: i32) bool { return x in true..10; }").ok());
    {
        const SemaResult res = analyzeSource("func f(x: i32, s: i32) bool { return x in s; }");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "not supported yet"));
    }

    // 8) Chained comparison requires i32 operands.
    CHECK(!analyzeSource("func f(x: i32) bool { return 0 <= true < x; }").ok());

    // 9) `export` function cannot declare `requires`.
    {
        const SemaResult res =
            analyzeSource("export func bad(x: i32) i32 requires x > 0 { return x; }");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "cannot declare 'requires'"));
    }

    // 10) Built-in `clamp` type checking and redefinition rejection.
    CHECK(!analyzeSource("func clamp(x: i32) i32 { return x; }").ok());
    CHECK(!analyzeSource("func f(x: i32) i32 { return clamp(x, 10); }").ok());
    CHECK(!analyzeSource("func f(b: bool) i32 { return clamp(b, 0..10); }").ok());
}

}  // namespace

int main() {
    testRequiredFullProgram();
    testForwardCallVoidAndNestedScopes();
    testConstAndIntegerBoundaries();
    testImmutabilityScopesAndRedeclaration();
    testTypeChecksAndUnsupportedFeatures();
    testFunctionChecksAndReturnPaths();
    testCodeCoreProgramAndMetadata();
    testCodeContextPropagationAndMaterialization();
    testCodeErrorsAndTemporaryLimits();
    testDeepNestedCodeBlockReturnBoundaries();
    testContractsValidCasesAndMetadata();
    testContractsNegativeCases();

    if (gFailures != 0) {
        std::cerr << "sema_tests failed with " << gFailures << " failure(s).\n";
        return 1;
    }

    std::cout << "All sema tests passed.\n";
    return 0;
}
