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
    // Infinite loop without break cannot fall through to end of function.
    CHECK(analyzeSource("func f() i32 { for { let x = 1; } }").ok());
    // Syntax error must stop semantic analysis.
    {
        const SemaResult res = analyzeSource("func f() i32 { let x = ; }");
        CHECK(!res.ok());
        CHECK(hasErrorContaining(res, "syntax errors"));
    }
}

}  // namespace

int main() {
    testRequiredFullProgram();
    testForwardCallVoidAndNestedScopes();
    testConstAndIntegerBoundaries();
    testImmutabilityScopesAndRedeclaration();
    testTypeChecksAndUnsupportedFeatures();
    testFunctionChecksAndReturnPaths();

    if (gFailures != 0) {
        std::cerr << "sema_tests failed with " << gFailures << " failure(s).\n";
        return 1;
    }

    std::cout << "All sema tests passed.\n";
    return 0;
}
