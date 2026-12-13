#include "toolchain.hpp"

#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

using namespace yurion;
namespace fs = std::filesystem;

constexpr std::uint32_t kPanicExitCode = 101u;

#define CHECK(cond)                                                                           \
    do {                                                                                      \
        if (!(cond)) {                                                                        \
            throw std::runtime_error(std::string("CHECK failed at line ") +                   \
                                     std::to_string(__LINE__) + ": " #cond);                  \
        }                                                                                     \
    } while (false)

struct ScopedCurrentPath {
    fs::path original;
    explicit ScopedCurrentPath(const fs::path& next) : original(fs::current_path()) {
        fs::current_path(next);
    }
    ~ScopedCurrentPath() {
        std::error_code ec;
        fs::current_path(original, ec);
    }
};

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
    for (const auto& s : args) {
        out.push_back(utf8ToPath(s).wstring());
    }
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
        throw std::runtime_error("compile failed for " + name + ": " + build.output + build.error);
    }
    CHECK(fs::is_regular_file(exePath));
    return exePath;
}

ProcessResult compileAndRunNative(const fs::path& yurionExe,
                                  const fs::path& workDir,
                                  const std::string& name,
                                  const std::string& source,
                                  const std::vector<std::string>& extraArgs = {},
                                  std::uint32_t runTimeoutMs = 5000,
                                  std::optional<std::string_view> stdinData = std::nullopt) {
    fs::path exePath = compileNative(yurionExe, workDir, name, source, extraArgs);
    ProcessResult run = runProcess(exePath, {}, true, runTimeoutMs, stdinData);
    CHECK(run.launched);
    return run;
}

void testHelpAndVersion(const fs::path& yurionExe) {
    for (const char* flag : {"--help", "-h"}) {
        auto r = runYurion(yurionExe, {flag});
        CHECK(r.completed && !r.timedOut && r.exitCode == 0);
        CHECK(r.stdOutput.find("Usage:") != std::string::npos);
        CHECK(r.stdOutput.find("--emit-ir") != std::string::npos);
    }
    for (const char* flag : {"--version", "-V"}) {
        auto r = runYurion(yurionExe, {flag});
        CHECK(r.completed && !r.timedOut && r.exitCode == 0);
        CHECK(r.stdOutput.find("yurion") != std::string::npos);
    }
}

void testOrdinaryAndExportMain(const fs::path& yurionExe, const fs::path& workDir) {
    const std::string plainMain = R"(
        func add(a: i32, b: i32) i32 {
            return a + b;
        }
        func main() i32 {
            return add(20, 22);
        }
    )";
    auto r1 = compileAndRunNative(yurionExe, workDir, "plain_main", plainMain);
    CHECK(r1.completed && !r1.timedOut && r1.exitCode == 42);

    fs::path srcPath = workDir / "plain_main.yri";
    auto runRes = runYurion(yurionExe, {"run", pathToUtf8(srcPath)});
    CHECK(runRes.completed && !runRes.timedOut && runRes.exitCode == 42);

    const std::string exportMain = R"(
        export func main() i32 {
            return 19;
        }
    )";
    auto r2 = compileAndRunNative(yurionExe, workDir, "export_main", exportMain, {"-O2"});
    CHECK(r2.completed && !r2.timedOut && r2.exitCode == 19);

    // Default output into current working directory, including multi-dot filename.
    fs::path cwdDir = workDir / "default_cwd";
    fs::create_directories(cwdDir);
    fs::path multiDotSrc = workDir / "test.demo.yri";
    writeTextFile(multiDotSrc, plainMain);
    {
        ScopedCurrentPath guard(cwdDir);
        CHECK(runYurion(yurionExe, {pathToUtf8(multiDotSrc)}).exitCode == 0);
        CHECK(runYurion(yurionExe, {pathToUtf8(multiDotSrc), "--emit-ir"}).exitCode == 0);
        CHECK(runYurion(yurionExe, {pathToUtf8(multiDotSrc), "--emit-asm"}).exitCode == 0);
        CHECK(runYurion(yurionExe, {pathToUtf8(multiDotSrc), "-c"}).exitCode == 0);

        fs::path defaultExe = cwdDir / "test.demo.exe";
        CHECK(fs::is_regular_file(defaultExe));
        CHECK(fs::is_regular_file(cwdDir / "test.demo.ll"));
        CHECK(fs::is_regular_file(cwdDir / "test.demo.s"));
        CHECK(fs::is_regular_file(cwdDir / "test.demo.obj"));

        auto execDefault = runProcess(defaultExe, {}, true, 5000);
        CHECK(execDefault.completed && !execDefault.timedOut && execDefault.exitCode == 42);
    }
}

void testBasicIoAndEvaluationOrder(const fs::path& yurionExe, const fs::path& workDir) {
    // 1. print vs println, i32 boundaries, bool true/false, postfix -> call, across O0..O3.
    const std::string ioPrintSrc = R"(
        func main() i32 {
            print(0);
            print(42);
            println(-2147483648);
            println(2147483647);
            print(true);
            println(false);
            let ok = true;
            ok -> println();
            return 0;
        }
    )";
    const std::string expectedOut = "042-2147483648\n2147483647\ntruefalse\ntrue\n";
    for (const char* opt : {"-O0", "-O1", "-O2", "-O3"}) {
        auto r = compileAndRunNative(yurionExe, workDir, std::string("io_print_") + opt,
                                     ioPrintSrc, {opt});
        CHECK(r.completed && !r.timedOut && r.exitCode == 0);
        CHECK(normalizeNewlines(r.stdOutput) == expectedOut);
        CHECK(r.stdError.empty());
    }

    // 2. Outputting materialized Code value in ordinary context.
    const std::string codeOutSrc = R"(
        code func sumRange(n: i32) i32 {
            var acc = 0;
            for i in 0..n {
                acc = acc + i;
            }
            return acc;
        }
        func main() i32 {
            code let v = sumRange(6);
            println(v);
            return 0;
        }
    )";
    auto rCodeOut = compileAndRunNative(yurionExe, workDir, "io_code_out", codeOutSrc, {"-O3"});
    CHECK(rCodeOut.completed && rCodeOut.exitCode == 0);
    CHECK(normalizeNewlines(rCodeOut.stdOutput) == "15\n");

    // 3. Strict ordinary evaluation: even when a code func ignores its second parameter,
    //    an ordinary IO argument in ordinary context MUST execute exactly once.
    const std::string eagerIoSrc = R"(
        code func first(a: i32, b: i32) i32 {
            return a;
        }
        func main() i32 {
            let x = first(10, read_i32());
            let y = read_i32();
            println(x);
            println(y);
            return 0;
        }
    )";
    for (const char* opt : {"-O0", "-O3"}) {
        auto rEager = compileAndRunNative(yurionExe, workDir, std::string("io_eager_") + opt,
                                          eagerIoSrc, {opt}, 5000, "99 77\n");
        CHECK(rEager.completed && rEager.exitCode == 0);
        // First read_i32() must consume 99 (exactly once), second must read 77.
        CHECK(normalizeNewlines(rEager.stdOutput) == "10\n77\n");
    }

    // 4. Interactive prompt visibility (flush before read) & multiple whitespace-separated reads,
    //    leading zeros, +sign, and i32 boundaries.
    const std::string multiReadSrc = R"(
        func main() i32 {
            print(1);
            let a = read_i32();
            let b = read_i32();
            let c = read_i32();
            let d = read_i32();
            let e = read_i32();
            println(a);
            println(b);
            println(c);
            println(d);
            println(e);
            return 0;
        }
    )";
    const std::string validStream =
        "  000000000000000000000042\t-00000000000000000002147483648\r\n"
        "+2147483647   0  -00007  ";
    for (const char* opt : {"-O0", "-O3"}) {
        auto rMulti = compileAndRunNative(yurionExe, workDir, std::string("io_multi_") + opt,
                                          multiReadSrc, {opt}, 5000, validStream);
        CHECK(rMulti.completed && rMulti.exitCode == 0);
        CHECK(normalizeNewlines(rMulti.stdOutput) ==
              "142\n-2147483648\n2147483647\n0\n-7\n");
        CHECK(rMulti.stdError.empty());
    }

    // 5. Invalid read_i32 inputs: trailing garbage, sign-only EOF, double sign, overflow,
    //    very long digits, empty/whitespace EOF. Also verify prior stdout is flushed before panic!
    const std::string readOneSrc =
        "func main() i32 {\n"
        "    print(999);\n"
        "    let v = read_i32();\n"
        "    println(v);\n"
        "    return 0;\n"
        "}\n";
    fs::path readExe = compileNative(yurionExe, workDir, "io_read_bad", readOneSrc, {"-O2"});

    const std::vector<std::string> badInputs = {
        "",
        "   \t\r\n  ",
        "-",
        "+",
        "--1",
        "+-1",
        "++5",
        "abc",
        "123abc",
        "2147483648",
        "-2147483649",
        "9999999999999999999999999999999999",
        "-9999999999999999999999999999999999",
    };
    for (const auto& input : badInputs) {
        auto r = runProcess(readExe, {}, true, 5000, input);
        CHECK(r.completed && !r.timedOut);
        CHECK(r.exitCode == kPanicExitCode);
        // Prior print(999) MUST be flushed to stdout even though _exit(101) terminates.
        CHECK(normalizeNewlines(r.stdOutput) == "999");
        CHECK(r.stdError.find("panic: invalid i32 input") != std::string::npos);
        CHECK(r.stdError.find(":3:13") != std::string::npos);
    }
}

void testCodeStraightLineConditionalLoopsAndHistory(const fs::path& yurionExe,
                                                    const fs::path& workDir) {
    const std::string straight = R"(
        code func doubleVal(x: i32) i32 { return x * 2; }
        func main() i32 {
            code let v = {
                let a = doubleVal(10);
                return a + 7;
            };
            return v;
        }
    )";
    CHECK(compileAndRunNative(yurionExe, workDir, "code_straight", straight, {"-O2"}).exitCode == 27);

    const std::string conditional = R"(
        code func choose(b: bool, x: i32, y: i32) i32 {
            if b { assert x > 0; return x; }
            return y;
        }
        code func wrap(b: bool, x: i32) i32 {
            return choose(b, x + 1, 10);
        }
        func main() i32 {
            return wrap(false, 2147483647) + wrap(true, 3);
        }
    )";
    CHECK(compileAndRunNative(yurionExe, workDir, "code_cond", conditional, {"-O3"}).exitCode == 14);

    const std::string loopRecurrence = R"(
        code func sumRange(n: i32) i32 {
            var acc = 0;
            var unused = 1;
            for i in 0..n {
                acc = acc + i;
                unused = unused * 2147483647;
            }
            return acc;
        }
        func main() i32 {
            return sumRange(6);
        }
    )";
    CHECK(compileAndRunNative(yurionExe, workDir, "code_loop", loopRecurrence, {"-O2"}).exitCode == 15);

    const std::string history = R"(
        code func prevTwo(n: i32) i32 {
            var a = 1;
            var b = 2;
            for i in 0..n {
                b = a;
                a = i + 10;
            }
            return b;
        }
        func main() i32 {
            return prevTwo(5);
        }
    )";
    CHECK(compileAndRunNative(yurionExe, workDir, "code_history", history, {"-O2"}).exitCode == 13);

    const std::string undemanded = R"(
        code func first(a: i32, b: i32) i32 { return a; }
        func main() i32 {
            code let task = first(33, 2147483647 + 1);
            return task;
        }
    )";
    auto u0 = compileAndRunNative(yurionExe, workDir, "undemanded_o0", undemanded, {"-O0"});
    auto u3 = compileAndRunNative(yurionExe, workDir, "undemanded_o3", undemanded, {"-O3"});
    CHECK(u0.completed && u0.exitCode == 33 && u0.stdError.empty());
    CHECK(u3.completed && u3.exitCode == 33 && u3.stdError.empty());
}

void testAllPanicReasonsAndLocations(const fs::path& yurionExe, const fs::path& workDir) {
    // Ordinary non-zero exit must remain distinct from panic exit code 101.
    auto normalRes = compileAndRunNative(yurionExe, workDir, "nonzero_normal",
                                         "func main() i32 { return 7; }");
    CHECK(normalRes.completed && normalRes.exitCode == 7 && normalRes.stdError.empty());

    // 1. Integer overflow (with prior stdout flushed and exact failure line inside helper, NOT caller).
    const std::string overflowSrc =
        "func boom(x: i32) i32 {\n"
        "    return x + 1;\n"
        "}\n"
        "func main() i32 {\n"
        "    println(123);\n"
        "    return boom(2147483647);\n"
        "}\n";
    for (const char* opt : {"-O0", "-O2", "-O3"}) {
        auto r = compileAndRunNative(yurionExe, workDir, std::string("panic_ovf_") + opt,
                                     overflowSrc, {opt});
        CHECK(r.completed && r.exitCode == kPanicExitCode);
        CHECK(normalizeNewlines(r.stdOutput) == "123\n");
        CHECK(r.stdError.find("panic: integer overflow") != std::string::npos);
        CHECK(r.stdError.find(":2:") != std::string::npos);
    }

    // 2. Division by zero.
    const std::string divZeroSrc =
        "func id(x: i32) i32 { return x; }\n"
        "func main() i32 {\n"
        "    return 10 / id(0);\n"
        "}\n";
    auto rDiv = compileAndRunNative(yurionExe, workDir, "panic_div0", divZeroSrc, {"-O2"});
    CHECK(rDiv.completed && rDiv.exitCode == kPanicExitCode);
    CHECK(rDiv.stdError.find("panic: division by zero") != std::string::npos);
    CHECK(rDiv.stdError.find(":3:") != std::string::npos);

    // 3. Remainder by zero.
    const std::string modZeroSrc =
        "func id(x: i32) i32 { return x; }\n"
        "func main() i32 {\n"
        "    return 10 % id(0);\n"
        "}\n";
    auto rMod = compileAndRunNative(yurionExe, workDir, "panic_mod0", modZeroSrc, {"-O2"});
    CHECK(rMod.completed && rMod.exitCode == kPanicExitCode);
    CHECK(rMod.stdError.find("panic: remainder by zero") != std::string::npos);
    CHECK(rMod.stdError.find(":3:") != std::string::npos);

    // 4. Invalid shift amount.
    const std::string shiftSrc =
        "func id(x: i32) i32 { return x; }\n"
        "func main() i32 {\n"
        "    return 1 << id(32);\n"
        "}\n";
    auto rShift = compileAndRunNative(yurionExe, workDir, "panic_shift", shiftSrc, {"-O2"});
    CHECK(rShift.completed && rShift.exitCode == kPanicExitCode);
    CHECK(rShift.stdError.find("panic: invalid shift amount") != std::string::npos);
    CHECK(rShift.stdError.find(":3:") != std::string::npos);

    // 5. Assert failure (inside Code function, must point to line 2 inside `f`, not caller line 6).
    const std::string assertSrc =
        "code func f(x: i32) i32 {\n"
        "    assert x > 0;\n"
        "    return x;\n"
        "}\n"
        "func main() i32 {\n"
        "    return f(-5);\n"
        "}\n";
    auto rAssert = compileAndRunNative(yurionExe, workDir, "panic_assert", assertSrc, {"-O2"});
    CHECK(rAssert.completed && rAssert.exitCode == kPanicExitCode);
    CHECK(rAssert.stdError.find("panic: assertion failed") != std::string::npos);
    CHECK(rAssert.stdError.find(":2:5") != std::string::npos);

    // 6. checkTrust failure.
    const std::string trustSrc =
        "code func f(x: i32) i32 {\n"
        "    trustme x < 10;\n"
        "    return 5;\n"
        "}\n"
        "func main() i32 {\n"
        "    return f(20);\n"
        "}\n";
    auto noTrust = compileAndRunNative(yurionExe, workDir, "trust_off", trustSrc, {"-O2"});
    CHECK(noTrust.completed && noTrust.exitCode == 5 && noTrust.stdError.empty());

    auto withTrust = compileAndRunNative(yurionExe, workDir, "trust_on", trustSrc,
                                         {"-O2", "--check-trust"});
    CHECK(withTrust.completed && withTrust.exitCode == kPanicExitCode);
    CHECK(withTrust.stdError.find("panic: trustme check failed") != std::string::npos);
    CHECK(withTrust.stdError.find(":2:5") != std::string::npos);
}

void testNonTerminationAndContinuousOutputTimeout(const fs::path& yurionExe,
                                                  const fs::path& workDir) {
    // 1. Non-termination before panic must time out rather than panic.
    const std::string spinBeforePanic = R"(
        func spin() i32 {
            for {}
        }
        func main() i32 {
            println(7);
            let a = spin();
            return a + (2147483647 + 1);
        }
    )";
    for (const char* opt : {"-O0", "-O3"}) {
        auto r = compileAndRunNative(yurionExe, workDir, std::string("nonterm_") + opt,
                                     spinBeforePanic, {opt}, 1200);
        CHECK(r.launched && r.timedOut && !r.completed);
    }

    // 2. Continuous stdout spam loop MUST still time out promptly (regression test for Y013-A).
    const std::string spamLoop = R"(
        func main() i32 {
            for {
                println(123456789);
            }
        }
    )";
    auto rSpam = compileAndRunNative(yurionExe, workDir, "spam_timeout", spamLoop, {"-O2"}, 1000);
    CHECK(rSpam.launched && rSpam.timedOut && !rSpam.completed);
    CHECK(!rSpam.stdOutput.empty());
}

void testPureComputeNoRuntimeHelpers(const fs::path& yurionExe, const fs::path& workDir) {
    // Statically proven safe pure computation must emit zero CRT/IO/panic helpers.
    const std::string pureSrc = R"(
        func safeSquare(x: i32) i32
            requires x in 0..100
        {
            return x * x;
        }
        func main() i32 {
            return safeSquare(9);
        }
    )";
    fs::path srcPath = workDir / "pure_compute.yri";
    fs::path llPath = workDir / "pure_compute.ll";
    fs::path asmPath = workDir / "pure_compute.s";
    writeTextFile(srcPath, pureSrc);

    CHECK(runYurion(yurionExe, {pathToUtf8(srcPath), "--emit-ir", "-O2", "-o", pathToUtf8(llPath)}).exitCode == 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(srcPath), "--emit-asm", "-O2", "-o", pathToUtf8(asmPath)}).exitCode == 0);

    const std::string irText = readTextFile(llPath);
    const std::string asmText = readTextFile(asmPath);
    for (const char* forbidden : {"__yurion.panic", "__yurion.print", "__yurion.read",
                                  "__acrt_iob_func", "fputs", "fputc", "fgetc", "fflush", "_exit"}) {
        CHECK(irText.find(forbidden) == std::string::npos);
        CHECK(asmText.find(forbidden) == std::string::npos);
    }
}

void testOptLevelsAndCpuProfiles(const fs::path& yurionExe, const fs::path& workDir) {
    const std::string src = R"(
        func compute(n: i32) i32 {
            var s = 0;
            for i in 0..n {
                s = s + i;
            }
            return s;
        }
        func main() i32 {
            return compute(10);
        }
    )";
    fs::path srcPath = workDir / "opt_cpu.yri";
    writeTextFile(srcPath, src);

    for (const std::vector<std::string>& flags : std::vector<std::vector<std::string>>{
             {"-O0"}, {"-O1"}, {"-O2"}, {"-O3"}, {"-O3", "-O0"}, {"-O0", "-O3"}}) {
        auto r = compileAndRunNative(yurionExe, workDir, "opt_run", src, flags);
        CHECK(r.completed && !r.timedOut && r.exitCode == 45);
    }

    fs::path irGeneric = workDir / "generic.ll";
    fs::path irNative = workDir / "native.ll";
    CHECK(runYurion(yurionExe, {pathToUtf8(srcPath), "--emit-ir", "-O2", "--cpu=generic",
                                "-o", pathToUtf8(irGeneric)}).exitCode == 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(srcPath), "--emit-ir", "-O2", "--cpu=native",
                                "-o", pathToUtf8(irNative)}).exitCode == 0);

    std::string gText = readTextFile(irGeneric);
    std::string nText = readTextFile(irNative);
    CHECK(gText.find("define ") != std::string::npos && gText.find("@main()") != std::string::npos);
    CHECK(nText.find("define ") != std::string::npos && nText.find("@main()") != std::string::npos);
    CHECK(gText.find("\"target-cpu\"=\"x86-64\"") != std::string::npos);
    CHECK(gText.find("\"target-features\"=") == std::string::npos);
    CHECK(nText.find("\"target-features\"=") != std::string::npos);
    CHECK(gText != nText);

    CHECK(compileAndRunNative(yurionExe, workDir, "cpu_generic", src,
                              {"-O2", "--cpu=generic"}).exitCode == 45);
    CHECK(compileAndRunNative(yurionExe, workDir, "cpu_native", src,
                              {"-O2", "--cpu=native"}).exitCode == 45);
}

void testEmitModesAndNoMain(const fs::path& yurionExe, const fs::path& workDir) {
    const std::string withMain = "func main() i32 { return 12; }\n";
    fs::path withMainPath = workDir / "emit_with_main.yri";
    writeTextFile(withMainPath, withMain);

    fs::path llOut = workDir / "emit_with_main.ll";
    fs::path asmOut = workDir / "emit_with_main.s";
    fs::path objOut = workDir / "emit_with_main.obj";

    CHECK(runYurion(yurionExe, {pathToUtf8(withMainPath), "--emit-ir", "-O3", "-o", pathToUtf8(llOut)}).exitCode == 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(withMainPath), "--emit-asm", "-O3", "-o", pathToUtf8(asmOut)}).exitCode == 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(withMainPath), "-c", "-O3", "-o", pathToUtf8(objOut)}).exitCode == 0);

    const std::string llText = readTextFile(llOut);
    CHECK(llText.find("define ") != std::string::npos && llText.find("@main()") != std::string::npos);
    CHECK(readTextFile(asmOut).find("main:") != std::string::npos);
    CHECK(fs::file_size(objOut) > 0);

    const std::string validLibOnly = "export func addOne(x: i32) i32 { return x + 1; }\n";
    fs::path libPath = workDir / "no_main_lib.yri";
    writeTextFile(libPath, validLibOnly);

    fs::path libLl = workDir / "no_main_lib.ll";
    fs::path libAsm = workDir / "no_main_lib.s";
    fs::path libObj = workDir / "no_main_lib.obj";

    CHECK(runYurion(yurionExe, {"check", pathToUtf8(libPath)}).exitCode == 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(libPath), "--emit-ir", "-O3", "-o", pathToUtf8(libLl)}).exitCode == 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(libPath), "--emit-asm", "-O3", "-o", pathToUtf8(libAsm)}).exitCode == 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(libPath), "-c", "-O3", "-o", pathToUtf8(libObj)}).exitCode == 0);

    const std::string libLlText = readTextFile(libLl);
    CHECK(libLlText.find("define ") != std::string::npos && libLlText.find("@addOne(") != std::string::npos);
    CHECK(readTextFile(libAsm).find("addOne:") != std::string::npos);
    CHECK(fs::file_size(libObj) > 0);
}

void testDiagnosticsIoRejectionAndEdgeCases(const fs::path& yurionExe, const fs::path& workDir) {
    // 1. Unified compile diagnostic format with CRLF and Tab indentation.
    const std::string crlfTabSrc =
        "func main() i32 {\r\n"
        "\tlet x = 10;\r\n"
        "\tx = 20;\r\n"
        "\treturn x;\r\n"
        "}\r\n";
    fs::path diagPath = workDir / "diag_crlf.yri";
    writeTextFile(diagPath, crlfTabSrc);
    auto diagRes = runYurion(yurionExe, {"check", pathToUtf8(diagPath)});
    CHECK(diagRes.exitCode != 0);
    CHECK(diagRes.stdError.find("error: cannot assign to immutable 'let' binding 'x'") != std::string::npos);
    CHECK(diagRes.stdError.find("--> ") != std::string::npos);
    CHECK(diagRes.stdError.find(":3:2") != std::string::npos);
    CHECK(diagRes.stdError.find("3 | \tx = 20;") != std::string::npos);
    CHECK(diagRes.stdError.find(" | \t^") != std::string::npos);

    // 2. IO rejected in Code contexts, contract predicates, name conflicts, and wrong types.
    const std::vector<std::pair<std::string, std::string>> badIoCases = {
        {"io_in_code_func", "code func f() i32 { println(1); return 0; } func main() i32 { return f(); }"},
        {"io_in_code_block", "func main() i32 { code let x = { print(1); return 2; }; return x; }"},
        {"read_in_code_func", "code func f() i32 { return read_i32(); } func main() i32 { return f(); }"},
        {"io_in_prove", "func main() i32 { prove read_i32() > 0; return 0; }"},
        {"io_redefine_print", "func print(x: i32) void { return; } func main() i32 { return 0; }"},
        {"io_redefine_println", "func println(x: i32) void { return; } func main() i32 { return 0; }"},
        {"io_redefine_read", "func read_i32() i32 { return 0; } func main() i32 { return 0; }"},
        {"io_print_void", "func v() void { return; } func main() i32 { print(v()); return 0; }"},
        {"io_print_arity", "func main() i32 { print(); return 0; }"},
        {"io_read_arity", "func main() i32 { return read_i32(1); }"},
    };
    for (const auto& [name, code] : badIoCases) {
        fs::path p = workDir / (name + ".yri");
        writeTextFile(p, code);
        auto r = runYurion(yurionExe, {"check", pathToUtf8(p)});
        CHECK(r.completed && r.exitCode != 0);
        CHECK(r.stdError.find("error: ") != std::string::npos);
    }

    // 3. Missing or invalid `main` for executable linking.
    const std::vector<std::pair<std::string, std::string>> badMains = {
        {"missing_main", "func helper() i32 { return 1; }"},
        {"code_main", "code func main() i32 { return 0; }"},
        {"param_main", "func main(x: i32) i32 { return x; }"},
        {"void_main", "func main() void { return; }"},
        {"bool_main", "func main() bool { return true; }"},
        {"requires_main", "func main() i32 requires true { return 0; }"},
    };
    for (const auto& [name, code] : badMains) {
        fs::path p = workDir / (name + ".yri");
        fs::path out = workDir / (name + ".exe");
        writeTextFile(p, code);
        auto r = runYurion(yurionExe, {pathToUtf8(p), "-o", pathToUtf8(out)});
        CHECK(r.completed && !r.timedOut && r.exitCode != 0);
        CHECK(!fs::exists(out));
    }

    // 4. Static verification failure.
    const std::string badProve = "func main() i32 {\n    let x = 5;\n    prove x > 10;\n    return x;\n}\n";
    fs::path badProvePath = workDir / "bad_prove.yri";
    writeTextFile(badProvePath, badProve);
    auto checkFail = runYurion(yurionExe, {"check", pathToUtf8(badProvePath)});
    CHECK(checkFail.exitCode != 0);
    CHECK(checkFail.stdError.find("[verification error]") != std::string::npos);
    CHECK(checkFail.stdError.find(":3:") != std::string::npos);

    // 5. Unsupported Code loop lowering: check passes (exit 0), build fails with [lowering error].
    const std::string unsupportedLoop = R"(
        code func multiOut(n: i32) i32 {
            var a = 0;
            var b = 1;
            for i in 0..n {
                a = a + b;
                b = b + a;
            }
            return a + b;
        }
        func main() i32 {
            return multiOut(4);
        }
    )";
    fs::path unsupPath = workDir / "unsupported_loop.yri";
    writeTextFile(unsupPath, unsupportedLoop);

    auto checkUnsup = runYurion(yurionExe, {"check", pathToUtf8(unsupPath)});
    CHECK(checkUnsup.exitCode == 0);
    CHECK(checkUnsup.stdOutput.find("unsupported") != std::string::npos);

    auto buildUnsup = runYurion(yurionExe, {pathToUtf8(unsupPath), "-o",
                                            pathToUtf8(workDir / "unsupported_loop.exe")});
    CHECK(buildUnsup.exitCode != 0);
    CHECK(buildUnsup.stdError.find("[lowering error]") != std::string::npos);

    // 6. Invalid / conflicting CLI arguments & overwrite protection.
    fs::path okSrc = workDir / "cli_ok.yri";
    writeTextFile(okSrc, "func main() i32 { return 0; }");

    CHECK(runYurion(yurionExe, {}).exitCode != 0);
    CHECK(runYurion(yurionExe, {"--unknown-flag", pathToUtf8(okSrc)}).exitCode != 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(okSrc), "-O4"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(okSrc), "--cpu=mars"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(okSrc), "--emit-ir", "-c"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {"check", pathToUtf8(okSrc), "-o", "out.exe"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {"run", pathToUtf8(okSrc), "--emit-ir"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(okSrc), pathToUtf8(okSrc)}).exitCode != 0);
    CHECK(runYurion(yurionExe, {pathToUtf8(okSrc), "-o"}).exitCode != 0);

    auto overwriteExact = runYurion(yurionExe, {pathToUtf8(okSrc), "--emit-ir", "-o", pathToUtf8(okSrc)});
    CHECK(overwriteExact.exitCode != 0);
    CHECK(overwriteExact.stdError.find("[cli error]") != std::string::npos);

    fs::path aliasPath = okSrc.parent_path() / "." / okSrc.filename();
    auto overwriteAlias = runYurion(yurionExe, {pathToUtf8(okSrc), "-o", pathToUtf8(aliasPath)});
    CHECK(overwriteAlias.exitCode != 0);
    CHECK(readTextFile(okSrc).find("func main()") != std::string::npos);

    // 7. Linker failure.
    fs::path badOut = workDir / "nonexistent_dir_xyz" / "app.exe";
    auto linkFail = runYurion(yurionExe, {pathToUtf8(okSrc), "-o", pathToUtf8(badOut)});
    CHECK(linkFail.exitCode != 0);
    CHECK(linkFail.stdError.find("[linker error]") != std::string::npos);
}

void testPathsWithSpacesAndChineseUnicode(const fs::path& yurionExe, const fs::path& workDir) {
    // 1. Paths with spaces.
    fs::path spacedDir = workDir / "dir with spaces" / "sub folder";
    fs::path spacedSrc = spacedDir / "my main file.yri";
    fs::path spacedExe = spacedDir / "my output app.exe";
    fs::path spacedIr = spacedDir / "my output ir.ll";

    writeTextFile(spacedSrc, R"(
        code func calc(x: i32) i32 { return x * 3 + 1; }
        func main() i32 { println(calc(10)); return 31; }
    )");

    CHECK(runYurion(yurionExe, {pathToUtf8(spacedSrc), "--emit-ir", "-o", pathToUtf8(spacedIr)}).exitCode == 0);
    CHECK(fs::is_regular_file(spacedIr));
    CHECK(runYurion(yurionExe, {pathToUtf8(spacedSrc), "-O2", "-o", pathToUtf8(spacedExe)}).exitCode == 0);
    auto execSpaced = runProcess(spacedExe, {}, true, 5000);
    CHECK(execSpaced.completed && execSpaced.exitCode == 31);
    CHECK(normalizeNewlines(execSpaced.stdOutput) == "31\n");

    // 2. Windows Unicode (Chinese) directory, input file, output IR, output exe, and `run`.
    fs::path cnDir = workDir / utf8ToPath("\xE4\xB8\xAD\xE6\x96\x87\xE7\x9B\xAE\xE5\xBD\x95 \xE6\xB5\x8B\xE8\xAF\x95");
    fs::path cnSrc = cnDir / utf8ToPath("\xE7\xA8\x8B\xE5\xBA\x8F.yri");
    fs::path cnIr = cnDir / utf8ToPath("\xE4\xB8\xAD\xE9\x97\xB4\xE7\xA0\x81.ll");
    fs::path cnExe = cnDir / utf8ToPath("\xE5\x8F\xAF\xE6\x89\xA7\xE8\xA1\x8C\xE6\x96\x87\xE4\xBB\xB6.exe");

    writeTextFile(cnSrc, R"(
        func main() i32 {
            let v = read_i32();
            println(v + 1);
            return 0;
        }
    )");

    CHECK(runYurion(yurionExe, {pathToUtf8(cnSrc), "--emit-ir", "-o", pathToUtf8(cnIr)}).exitCode == 0);
    CHECK(fs::is_regular_file(cnIr));

    CHECK(runYurion(yurionExe, {pathToUtf8(cnSrc), "-O2", "-o", pathToUtf8(cnExe)}).exitCode == 0);
    CHECK(fs::is_regular_file(cnExe));

    auto execCn = runProcess(cnExe, {}, true, 5000, "41\n");
    CHECK(execCn.completed && execCn.exitCode == 0);
    CHECK(normalizeNewlines(execCn.stdOutput) == "42\n");

    auto runCn = runYurion(yurionExe, {"run", pathToUtf8(cnSrc), "-O2"}, 30000, "99\n");
    CHECK(runCn.completed && runCn.exitCode == 0);
    CHECK(normalizeNewlines(runCn.stdOutput) == "100\n");
}

}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc < 2) {
            std::cerr << "usage: cli_tests <path-to-yurion-exe>\n";
            return 2;
        }
        fs::path yurionExe = fs::path(argv[1]);
        CHECK(fs::is_regular_file(yurionExe));

        std::string tempErr;
        auto workDir = TempDir::create("yurion-cli-tests", tempErr);
        if (!workDir) {
            throw std::runtime_error("failed to create test temp dir: " + tempErr);
        }

        testHelpAndVersion(yurionExe);
        testOrdinaryAndExportMain(yurionExe, workDir->path());
        testBasicIoAndEvaluationOrder(yurionExe, workDir->path());
        testCodeStraightLineConditionalLoopsAndHistory(yurionExe, workDir->path());
        testAllPanicReasonsAndLocations(yurionExe, workDir->path());
        testNonTerminationAndContinuousOutputTimeout(yurionExe, workDir->path());
        testPureComputeNoRuntimeHelpers(yurionExe, workDir->path());
        testOptLevelsAndCpuProfiles(yurionExe, workDir->path());
        testEmitModesAndNoMain(yurionExe, workDir->path());
        testDiagnosticsIoRejectionAndEdgeCases(yurionExe, workDir->path());
        testPathsWithSpacesAndChineseUnicode(yurionExe, workDir->path());

        std::cout << "All CLI end-to-end tests passed.\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "cli_tests failed: " << e.what() << '\n';
        return 1;
    }
}
