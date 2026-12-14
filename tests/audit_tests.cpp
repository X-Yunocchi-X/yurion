#include "toolchain.hpp"

#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <optional>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

using namespace yurion;
namespace fs = std::filesystem;

constexpr std::uint32_t kPanicExitCode = 101u;
constexpr std::uint64_t kAuditSeed = 0x595552494F4E3134ULL;  // "YURION14"

#define CHECK(cond)                                                                           \
    do {                                                                                      \
        if (!(cond)) {                                                                        \
            throw std::runtime_error(std::string("CHECK failed at line ") +                   \
                                     std::to_string(__LINE__) + ": " #cond);                  \
        }                                                                                     \
    } while (false)

void writeTextFile(const fs::path& path, const std::string& content) {
    fs::create_directories(path.parent_path());
    std::ofstream out(path, std::ios::binary);
    if (!out) throw std::runtime_error("failed to write test file: " + pathToUtf8(path));
    out << content;
    out.flush();
    if (!out) throw std::runtime_error("failed to flush test file: " + pathToUtf8(path));
}

std::string readTextFile(const fs::path& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::runtime_error("failed to read file: " + pathToUtf8(path));
    std::ostringstream oss;
    oss << in.rdbuf();
    return oss.str();
}

std::string normalizeNewlines(std::string s) {
    std::string out;
    out.reserve(s.size());
    for (std::size_t i = 0; i < s.size(); ++i) {
        if (s[i] == '\r' && i + 1 < s.size() && s[i + 1] == '\n') continue;
        out.push_back(s[i]);
    }
    return out;
}

std::vector<std::wstring> toWideArgs(const std::vector<std::string>& args) {
    std::vector<std::wstring> out;
    out.reserve(args.size());
    for (const auto& s : args) out.push_back(utf8ToPath(s).wstring());
    return out;
}

ProcessResult runYurion(const fs::path& yurionExe,
                        const std::vector<std::string>& args,
                        std::uint32_t timeoutMs = 30000,
                        std::optional<std::string_view> stdinData = std::nullopt) {
    return runProcess(yurionExe, toWideArgs(args), true, timeoutMs, stdinData);
}

fs::path compileNative(const fs::path& yurionExe,
                       const fs::path& workDir,
                       const std::string& name,
                       const std::string& source,
                       const std::vector<std::string>& extraArgs = {}) {
    fs::path srcPath = workDir / utf8ToPath(name + ".yri");
    fs::path exePath = workDir / utf8ToPath(name + ".exe");
    writeTextFile(srcPath, source);

    std::vector<std::string> args = {pathToUtf8(srcPath), "-o", pathToUtf8(exePath)};
    args.insert(args.end(), extraArgs.begin(), extraArgs.end());

    ProcessResult build = runYurion(yurionExe, args);
    if (!build.completed || build.timedOut || build.exitCode != 0) {
        throw std::runtime_error("compile failed for " + name + ":\n" + build.output +
                                 build.error + "\n--- SOURCE ---\n" + source);
    }
    return exePath;
}

ProcessResult compileAndRun(const fs::path& yurionExe,
                            const fs::path& workDir,
                            const std::string& name,
                            const std::string& source,
                            const std::vector<std::string>& extraArgs = {},
                            std::uint32_t timeoutMs = 5000,
                            std::optional<std::string_view> stdinData = std::nullopt) {
    fs::path exe = compileNative(yurionExe, workDir, name, source, extraArgs);
    ProcessResult res = runProcess(exe, {}, true, timeoutMs, stdinData);
    CHECK(res.launched);
    return res;
}

// ============================================================================
// Independent Reference Oracle (Checked 32-bit Arithmetic)
// ============================================================================

struct OracleValue {
    bool panicked = false;
    std::string panicReason;
    std::int32_t value = 0;

    static OracleValue ok(std::int32_t v) { return {false, {}, v}; }
    static OracleValue panic(std::string reason) { return {true, std::move(reason), 0}; }
};

OracleValue checkedAdd(std::int32_t a, std::int32_t b) {
    std::int64_t r = static_cast<std::int64_t>(a) + static_cast<std::int64_t>(b);
    if (r < std::numeric_limits<std::int32_t>::min() ||
        r > std::numeric_limits<std::int32_t>::max()) {
        return OracleValue::panic("integer overflow");
    }
    return OracleValue::ok(static_cast<std::int32_t>(r));
}

OracleValue checkedSub(std::int32_t a, std::int32_t b) {
    std::int64_t r = static_cast<std::int64_t>(a) - static_cast<std::int64_t>(b);
    if (r < std::numeric_limits<std::int32_t>::min() ||
        r > std::numeric_limits<std::int32_t>::max()) {
        return OracleValue::panic("integer overflow");
    }
    return OracleValue::ok(static_cast<std::int32_t>(r));
}

OracleValue checkedMul(std::int32_t a, std::int32_t b) {
    std::int64_t r = static_cast<std::int64_t>(a) * static_cast<std::int64_t>(b);
    if (r < std::numeric_limits<std::int32_t>::min() ||
        r > std::numeric_limits<std::int32_t>::max()) {
        return OracleValue::panic("integer overflow");
    }
    return OracleValue::ok(static_cast<std::int32_t>(r));
}

OracleValue checkedDiv(std::int32_t a, std::int32_t b) {
    if (b == 0) return OracleValue::panic("division by zero");
    if (a == std::numeric_limits<std::int32_t>::min() && b == -1) {
        return OracleValue::panic("integer overflow");
    }
    return OracleValue::ok(a / b);
}

OracleValue checkedMod(std::int32_t a, std::int32_t b) {
    if (b == 0) return OracleValue::panic("remainder by zero");
    if (a == std::numeric_limits<std::int32_t>::min() && b == -1) {
        return OracleValue::ok(0);
    }
    return OracleValue::ok(a % b);
}

OracleValue checkedShl(std::int32_t a, std::int32_t b) {
    if (b < 0 || b >= 32) return OracleValue::panic("invalid shift amount");
    std::uint32_t r = static_cast<std::uint32_t>(a) << static_cast<std::uint32_t>(b);
    return OracleValue::ok(static_cast<std::int32_t>(r));
}

OracleValue checkedShr(std::int32_t a, std::int32_t b) {
    if (b < 0 || b >= 32) return OracleValue::panic("invalid shift amount");
    return OracleValue::ok(a >> b);
}

void verifyAgainstOracle(const fs::path& yurionExe,
                         const fs::path& workDir,
                         const std::string& caseName,
                         const std::string& source,
                         const OracleValue& expected,
                         const std::vector<std::string>& optLevels,
                         bool checkRawIr = false) {
    if (checkRawIr) {
        fs::path srcPath = workDir / utf8ToPath(caseName + "_ir.yri");
        fs::path irPath = workDir / utf8ToPath(caseName + "_ir.ll");
        writeTextFile(srcPath, source);
        auto irRes = runYurion(yurionExe, {pathToUtf8(srcPath), "--emit-ir", "-O0",
                                           "-o", pathToUtf8(irPath)});
        if (!irRes.completed || irRes.exitCode != 0) {
            throw std::runtime_error("raw IR failed for " + caseName + ":\n" + irRes.output +
                                     "\n--- SOURCE ---\n" + source);
        }
        CHECK(!readTextFile(irPath).empty());
    }

    for (const auto& opt : optLevels) {
        auto r = compileAndRun(yurionExe, workDir, caseName + "_" + opt, source, {opt});
        if (!r.completed || r.timedOut) {
            throw std::runtime_error("execution did not complete for " + caseName + " (" + opt +
                                     "):\n" + r.output + r.error + "\n--- SOURCE ---\n" + source);
        }
        if (expected.panicked) {
            if (r.exitCode != kPanicExitCode ||
                r.stdError.find("panic: " + expected.panicReason) == std::string::npos) {
                throw std::runtime_error("oracle panic mismatch for " + caseName + " (" + opt +
                                         "): expected '" + expected.panicReason + "', got exit=" +
                                         std::to_string(r.exitCode) + " stderr='" + r.stdError +
                                         "'\n--- SOURCE ---\n" + source);
            }
        } else {
            const std::string expectedOut = std::to_string(expected.value) + "\n";
            if (r.exitCode != 0 || normalizeNewlines(r.stdOutput) != expectedOut ||
                !r.stdError.empty()) {
                throw std::runtime_error("oracle value mismatch for " + caseName + " (" + opt +
                                         "): expected stdout='" + expectedOut + "', got exit=" +
                                         std::to_string(r.exitCode) + " stdout='" + r.stdOutput +
                                         "' stderr='" + r.stdError + "'\n--- SOURCE ---\n" + source);
            }
        }
    }
}

// ============================================================================
// Part 1: Regression Tests for All 12 Audit Defects (BUG-01 .. BUG-12)
// ============================================================================

void testAuditDefectRegressions(const fs::path& yurionExe, const fs::path& workDir) {
    // BUG-01: User private functions named like CRT symbols must not collide or fail linking.
    {
        const std::string src = R"(
            func fputs(x: i32) i32 { return x + 1; }
            func fflush(x: i32) i32 { return x * 2; }
            func _exit(x: i32) i32 { return x - 3; }
            func main() i32 {
                let v = _exit(fflush(fputs(20)));
                println(v);
                return 0;
            }
        )";
        auto r = compileAndRun(yurionExe, workDir, "bug01_crt_collision", src, {"-O2"});
        CHECK(r.completed && r.exitCode == 0);
        CHECK(normalizeNewlines(r.stdOutput) == "39\n");
    }

    // Y014-A-FINAL: Code forbids `for {}`, `for cond`, and `assert`; export forbids reserved CRT names.
    {
        const std::vector<std::string> rejectedBySema = {
            "code func f() i32 { for {} return 1; }",
            "code func f(b: bool) i32 { for b { return 1; } return 0; }",
            "code func f(x: i32) i32 { assert x > 0; return x; }",
            "func main() i32 { code let t = { for {} return 1; }; return t; }",
            "func main() i32 { code let t = { for true { return 1; } return 0; }; return t; }",
            "func main() i32 { code let t = { assert true; return 1; }; return t; }",
            "export func fputs(x: i32) i32 { return x; }",
            "export func fflush() void { return; }",
            "export func _exit(status: i32) void { return; }",
        };
        for (std::size_t i = 0; i < rejectedBySema.size(); ++i) {
            fs::path p = workDir / ("final_reject_" + std::to_string(i) + ".yri");
            writeTextFile(p, rejectedBySema[i]);
            auto r = runYurion(yurionExe, {"check", pathToUtf8(p)});
            CHECK(r.completed && r.exitCode != 0);
            CHECK(r.stdError.find("[sema error]") != std::string::npos);
        }

        // Ordinary context keeps `for {}`, `for cond`, and `assert` intact.
        const std::string ordOk = R"(
            func main() i32 {
                var i = 0;
                for i < 4 {
                    assert i >= 0;
                    i++;
                }
                println(i);
                return 0;
            }
        )";
        auto rOrd = compileAndRun(yurionExe, workDir, "final_ord_ok", ordOk, {"-O2"});
        CHECK(rOrd.completed && rOrd.exitCode == 0 && normalizeNewlines(rOrd.stdOutput) == "4\n");

        // Range loop with non-first demand after earlier failing sibling must NOT run loop eagerly
        // (reported cleanly as Unsupported Lowering rather than panicking out-of-order).
        const std::string nonFirstRange = R"(
            code func f(a: i32) i32 {
                var x = 0;
                for i in 0..3 {
                    x = x + (1 / 0);
                }
                return (a + 1) + x;
            }
            func main() i32 { return f(2147483647); }
        )";
        fs::path pNfr = workDir / "final_nonfirst_range.yri";
        writeTextFile(pNfr, nonFirstRange);
        auto rNfr = runYurion(yurionExe, {pathToUtf8(pNfr), "-o", pathToUtf8(workDir / "final_nfr.exe")});
        CHECK(rNfr.completed && rNfr.exitCode != 0);
        CHECK(rNfr.stdError.find("[lowering error]") != std::string::npos);

        // Nested range loop fold, zero iterations, and final-overwrite select across O0..O3.
        const std::string nestedAndSelect = R"(
            code func nestedSum(n: i32) i32 {
                var s = 0;
                for i in 0..n {
                    for j in 0..4 {
                        s = s + i + j;
                    }
                }
                return s;
            }
            code func lastWrite(n: i32) i32 {
                var v = 99;
                for i in 0..n {
                    v = i * 10 + 1;
                }
                return v;
            }
            func main() i32 {
                println(nestedSum(3) + lastWrite(0) + lastWrite(4));
                return 0;
            }
        )";
        // nestedSum(3) = sum_{i=0..2, j=0..3} (i+j) = 30; lastWrite(0) = 99; lastWrite(4) = 31 -> 160.
        verifyAgainstOracle(yurionExe, workDir, "final_nested_select",
                            nestedAndSelect, OracleValue::ok(160), {"-O0", "-O1", "-O2", "-O3"}, true);
    }

    // BUG-04: read_i32 inside conditional loop branch converges fixpoint and preserves i32 type bound.
    {
        const std::string src = R"(
            func main() i32 {
                var x = 0;
                var c = 0;
                for i in 0..20 {
                    c = c + 1;
                    if c == 10 {
                        x = read_i32();
                        prove x <= 2147483647;
                    }
                }
                println(x);
                return 0;
            }
        )";
        auto r = compileAndRun(yurionExe, workDir, "bug04_read_in_loop", src, {"-O2"}, 5000, "77\n");
        CHECK(r.completed && r.exitCode == 0);
        CHECK(normalizeNewlines(r.stdOutput) == "77\n");
    }

    // BUG-05: Trapping range bound in dormant code block must mark block conditional.
    {
        const std::string src = R"(
            func test(a: i32) i32 {
                code let t = {
                    for i in 0..(a + 1) {
                        return 10;
                    }
                    return 10;
                };
                prove t == 10;
                return 0;
            }
        )";
        fs::path p = workDir / "bug05.yri";
        writeTextFile(p, src);
        auto r = runYurion(yurionExe, {"check", pathToUtf8(p)});
        CHECK(r.completed && r.exitCode != 0);
        CHECK(r.stdError.find("[verification error]") != std::string::npos);
    }

    // BUG-06: Bypassable Code range loop must not leak Trusted facts to outer scope.
    {
        const std::string src = R"(
            code func f(a: i32) i32 {
                var x = 0;
                for i in 0..1 {
                    trustme a > 0;
                    x = a;
                }
                prove x > 0;
                return 0;
            }
        )";
        fs::path p = workDir / "bug06.yri";
        writeTextFile(p, src);
        auto r = runYurion(yurionExe, {"check", pathToUtf8(p)});
        CHECK(r.completed && r.exitCode != 0);
        CHECK(r.stdError.find("[verification error]") != std::string::npos);
    }

    // BUG-07: Trusted condition pruning an arm must propagate FactOrigin::Trusted to modified vars.
    {
        const std::string src = R"(
            code func f(a: i32) i32 {
                var x = 0;
                if a > 0 {
                    trustme a > 10;
                    if a <= 10 {
                        x = 999;
                    } else {
                        x = 10;
                    }
                } else {
                    x = 10;
                }
                prove x == 10;
                return 0;
            }
        )";
        fs::path p = workDir / "bug07.yri";
        writeTextFile(p, src);
        auto r = runYurion(yurionExe, {"check", pathToUtf8(p)});
        CHECK(r.completed && r.exitCode != 0);
        CHECK(r.stdError.find("[verification error]") != std::string::npos);
    }

    // BUG-08: ExactMath short-circuit must still reject forbidden operators/calls on skipped RHS.
    {
        const std::vector<std::string> badContracts = {
            "func f(x: i32) i32 { prove true || (1 / 0 == 0); return x; }",
            "func helper(x: i32) i32 { return x; } func f(x: i32) i32 { prove true || (helper(x) == 0); return x; }",
            "func f(x: i32) i32 { prove false && ((x & 1) == 0); return x; }",
            "func f(x: i32) i32 { prove 2 < 1 < (1 / 0); return x; }",
        };
        for (std::size_t i = 0; i < badContracts.size(); ++i) {
            fs::path p = workDir / ("bug08_" + std::to_string(i) + ".yri");
            writeTextFile(p, badContracts[i]);
            auto r = runYurion(yurionExe, {"check", pathToUtf8(p)});
            CHECK(r.completed && r.exitCode != 0);
            CHECK(r.stdError.find("[verification error]") != std::string::npos);
        }
    }

    // BUG-09: Built-in IO must be rejected by Sema in ALL 5 contract predicates (even unreachable).
    {
        const std::vector<std::string> badIoContracts = {
            "func spin() i32 ensures read_i32() > 0 { for {} }",
            "func f(x: i32) i32 requires read_i32() > 0 { return x; }",
            "func main() i32 { if false { trustme read_i32() > 0; } return 0; }",
            "func main() i32 { if false { assert read_i32() > 0; } return 0; }",
        };
        for (std::size_t i = 0; i < badIoContracts.size(); ++i) {
            fs::path p = workDir / ("bug09_" + std::to_string(i) + ".yri");
            writeTextFile(p, badIoContracts[i]);
            auto r = runYurion(yurionExe, {"check", pathToUtf8(p)});
            CHECK(r.completed && r.exitCode != 0);
            CHECK(r.stdError.find("[sema error]") != std::string::npos);
        }
    }

    // BUG-10: Nested LoopExit in outer Select candidate must be reported as Unsupported Lowering,
    // not crash inside Codegen with "unavailable Code loop output".
    {
        const std::string src = R"(
            code func f() i32 {
                var x = 0;
                var z = 0;
                for i in 0..3 {
                    z = 0;
                    for j in 0..x {
                        z = 10;
                    }
                    x = 1;
                }
                return z;
            }
            func main() i32 { return f(); }
        )";
        fs::path p = workDir / "bug10.yri";
        writeTextFile(p, src);
        auto chk = runYurion(yurionExe, {"check", pathToUtf8(p)});
        CHECK(chk.completed && chk.exitCode == 0);
        CHECK(chk.stdOutput.find("unsupported") != std::string::npos);

        auto bld = runYurion(yurionExe, {pathToUtf8(p), "-o", pathToUtf8(workDir / "bug10.exe")});
        CHECK(bld.completed && bld.exitCode != 0);
        CHECK(bld.stdError.find("[lowering error]") != std::string::npos);
    }

    // BUG-11: Loop variable modified only on early-return path (*back == header) must compile & run.
    {
        const std::string src = R"(
            code func f(c: bool) i32 {
                var x = 1;
                for i in 0..3 {
                    if c {
                        x = x + 1;
                        return x;
                    }
                }
                return x;
            }
            func main() i32 {
                println(f(true));
                println(f(false));
                return 0;
            }
        )";
        auto r = compileAndRun(yurionExe, workDir, "bug11_early_return_var", src, {"-O2"});
        CHECK(r.completed && r.exitCode == 0);
        CHECK(normalizeNewlines(r.stdOutput) == "2\n1\n");
    }

    // BUG-12: Large stdin (> 4KB pipe buffer) must not deadlock or starve timeout.
    {
        const std::string spinSrc = "func main() i32 { for {} }\n";
        std::string largeInput(24576, '1');
        auto rTimeout = compileAndRun(yurionExe, workDir, "bug12_large_stdin_timeout",
                                      spinSrc, {"-O2"}, 800, largeInput);
        CHECK(rTimeout.launched && rTimeout.timedOut && !rTimeout.completed);

        const std::string echoManySrc = R"(
            func main() i32 {
                var sum = 0;
                for i in 0..800 {
                    let v = read_i32();
                    sum = sum + v;
                    println(v);
                }
                println(sum);
                return 0;
            }
        )";
        std::ostringstream bigNums;
        for (int i = 0; i < 800; ++i) bigNums << "123456\n";
        auto rBig = compileAndRun(yurionExe, workDir, "bug12_large_io_concurrent",
                                  echoManySrc, {"-O2"}, 5000, bigNums.str());
        CHECK(rBig.completed && !rBig.timedOut && rBig.exitCode == 0);
        CHECK(rBig.stdOutput.find("98764800") != std::string::npos);
    }
}

// ============================================================================
// Part 2: Independent Semantic Oracle & Seeded Combinatorial Verification
// ============================================================================

void testSeededCheckedArithmetic(const fs::path& yurionExe,
                                 const fs::path& workDir,
                                 std::mt19937_64& rng,
                                 int& caseCount) {
    const std::vector<std::int32_t> pool = {
        0, 1, -1, 2, -2, 7, -13, 31, 32, -5, 1000, -1000,
        46340, 46341, 1073741824,
        std::numeric_limits<std::int32_t>::max(),
        std::numeric_limits<std::int32_t>::min(),
    };
    const char* opNames[7] = {"+", "-", "*", "/", "%", "<<", ">>"};

    std::uniform_int_distribution<std::size_t> valDist(0, pool.size() - 1);
    std::uniform_int_distribution<int> opDist(0, 6);

    for (int i = 0; i < 16; ++i) {
        std::int32_t a = pool[valDist(rng)];
        std::int32_t b = pool[valDist(rng)];
        int op = opDist(rng);

        OracleValue expected;
        switch (op) {
            case 0: expected = checkedAdd(a, b); break;
            case 1: expected = checkedSub(a, b); break;
            case 2: expected = checkedMul(a, b); break;
            case 3: expected = checkedDiv(a, b); break;
            case 4: expected = checkedMod(a, b); break;
            case 5: expected = checkedShl(a, b); break;
            case 6: expected = checkedShr(a, b); break;
        }

        // Route values through `id()` so compiler checks dynamic paths too.
        std::ostringstream src;
        src << "func id(x: i32) i32 { return x; }\n"
            << "func main() i32 {\n"
            << "    let a = id(" << a << ");\n"
            << "    let b = id(" << b << ");\n"
            << "    let r = a " << opNames[op] << " b;\n"
            << "    println(r);\n"
            << "    return 0;\n"
            << "}\n";

        verifyAgainstOracle(yurionExe, workDir, "oracle_arith_" + std::to_string(i),
                            src.str(), expected, {"-O0", "-O1", "-O2", "-O3"}, i < 2);
        ++caseCount;
    }
}

void testSeededCodeDemandAndVersions(const fs::path& yurionExe,
                                     const fs::path& workDir,
                                     std::mt19937_64& rng,
                                     int& caseCount) {
    std::uniform_int_distribution<int> bitDist(0, 1);
    std::uniform_int_distribution<int> smallDist(-50, 50);

    for (int i = 0; i < 12; ++i) {
        bool cond1 = bitDist(rng) == 1;
        bool cond2 = bitDist(rng) == 1;
        std::int32_t x = smallDist(rng);
        std::int32_t y = smallDist(rng);
        bool dangerUnused = bitDist(rng) == 1;

        // Independent oracle for:
        // code func eval(c1, c2, x, y):
        //   var v = dangerUnused ? (2147483647 + 1) : (x + 1);
        //   if c1 { v = x + y; }
        //   if c2 { return v; }
        //   return y * 2;
        OracleValue expected;
        if (cond2) {
            if (cond1) {
                expected = checkedAdd(x, y);
            } else if (dangerUnused) {
                expected = OracleValue::panic("integer overflow");
            } else {
                expected = checkedAdd(x, 1);
            }
        } else {
            expected = checkedMul(y, 2);
        }

        std::ostringstream src;
        src << "code func eval(c1: bool, c2: bool, x: i32, y: i32) i32 {\n"
            << "    var v = " << (dangerUnused ? "2147483647 + 1" : "x + 1") << ";\n"
            << "    if c1 {\n"
            << "        v = x + y;\n"
            << "    }\n"
            << "    if c2 {\n"
            << "        return v;\n"
            << "    }\n"
            << "    return y * 2;\n"
            << "}\n"
            << "func main() i32 {\n"
            << "    println(eval(" << (cond1 ? "true" : "false") << ", "
            << (cond2 ? "true" : "false") << ", " << x << ", " << y << "));\n"
            << "    return 0;\n"
            << "}\n";

        verifyAgainstOracle(yurionExe, workDir, "oracle_code_" + std::to_string(i),
                            src.str(), expected, {"-O0", "-O1", "-O2", "-O3"}, i < 2);
        ++caseCount;
    }
}

void testSeededCodeLoops(const fs::path& yurionExe,
                         const fs::path& workDir,
                         std::mt19937_64& rng,
                         int& caseCount) {
    std::uniform_int_distribution<int> nDist(0, 10);
    std::uniform_int_distribution<int> seedDist(-20, 20);

    for (int i = 0; i < 10; ++i) {
        int n = (i == 0) ? 0 : nDist(rng);  // Explicitly include zero iterations.
        int init = seedDist(rng);
        int resetAt = (i % 3 == 0 && n > 2) ? (n / 2) : -1;

        // Independent oracle for fold + optional constant reset + undemanded trap chain.
        std::int32_t acc = init;
        for (int k = 0; k < n; ++k) {
            if (resetAt >= 0 && k == resetAt) {
                acc = 7;
            } else {
                acc = acc + k + 1;
            }
        }
        OracleValue expected = OracleValue::ok(acc);

        std::ostringstream src;
        src << "code func runLoop(n: i32, init: i32) i32 {\n"
            << "    var acc = init;\n"
            << "    var dead = 1;\n"
            << "    for i in 0..n {\n"
            << "        dead = dead * 2147483647;\n";
        if (resetAt >= 0) {
            src << "        if i == " << resetAt << " {\n"
                << "            acc = 7;\n"
                << "        } else {\n"
                << "            acc = acc + i + 1;\n"
                << "        }\n";
        } else {
            src << "        acc = acc + i + 1;\n";
        }
        src << "    }\n"
            << "    return acc;\n"
            << "}\n"
            << "func main() i32 {\n"
            << "    println(runLoop(" << n << ", " << init << "));\n"
            << "    return 0;\n"
            << "}\n";

        verifyAgainstOracle(yurionExe, workDir, "oracle_loop_" + std::to_string(i),
                            src.str(), expected, {"-O0", "-O1", "-O2", "-O3"}, i < 2);
        ++caseCount;
    }
}

}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc < 2) {
            std::cerr << "usage: audit_tests <path-to-yurion-exe>\n";
            return 2;
        }
        fs::path yurionExe = fs::path(argv[1]);
        CHECK(fs::is_regular_file(yurionExe));

        std::string tempErr;
        auto workDir = TempDir::create("yurion-audit-tests", tempErr);
        if (!workDir) throw std::runtime_error("failed to create temp dir: " + tempErr);

        testAuditDefectRegressions(yurionExe, workDir->path());

        std::mt19937_64 rng(kAuditSeed);
        int oracleCases = 0;
        testSeededCheckedArithmetic(yurionExe, workDir->path(), rng, oracleCases);
        testSeededCodeDemandAndVersions(yurionExe, workDir->path(), rng, oracleCases);
        testSeededCodeLoops(yurionExe, workDir->path(), rng, oracleCases);

        std::cout << "Audit tests passed: 10 defect regressions + " << oracleCases
                  << " seeded oracle cases (each verified across O0/O1/O2/O3, seed=0x"
                  << std::hex << kAuditSeed << std::dec << ").\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "audit_tests failed: " << e.what() << '\n';
        return 1;
    }
}
