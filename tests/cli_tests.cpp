#include "toolchain.hpp"

#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

using namespace yurion;
namespace fs = std::filesystem;

constexpr std::uint32_t kStatusIllegalInstruction = 0xC000001Du;
constexpr std::uint32_t kStatusAccessViolation = 0xC0000005u;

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
    if (!out) throw std::runtime_error("failed to write test file: " + path.string());
    out << content;
    out.flush();
    if (!out) throw std::runtime_error("failed to flush test file: " + path.string());
}

std::string readTextFile(const fs::path& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::runtime_error("failed to read file: " + path.string());
    std::ostringstream oss;
    oss << in.rdbuf();
    return oss.str();
}

std::vector<std::wstring> toWideArgs(const std::vector<std::string>& args) {
    std::vector<std::wstring> out;
    out.reserve(args.size());
    for (const auto& s : args) {
        out.emplace_back(s.begin(), s.end());
    }
    return out;
}

ProcessResult runYurion(const fs::path& yurionExe,
                        const std::vector<std::string>& args,
                        std::uint32_t timeoutMs = 30000) {
    return runProcess(yurionExe, toWideArgs(args), true, timeoutMs);
}

ProcessResult compileAndRunNative(const fs::path& yurionExe,
                                  const fs::path& workDir,
                                  const std::string& name,
                                  const std::string& source,
                                  const std::vector<std::string>& extraArgs = {},
                                  std::uint32_t runTimeoutMs = 5000) {
    fs::path srcPath = workDir / (name + ".yri");
    fs::path exePath = workDir / (name + ".exe");
    writeTextFile(srcPath, source);

    std::vector<std::string> args = {srcPath.string(), "-o", exePath.string()};
    args.insert(args.end(), extraArgs.begin(), extraArgs.end());

    ProcessResult build = runYurion(yurionExe, args);
    if (!build.launched || build.timedOut || build.exitCode != 0) {
        throw std::runtime_error("compile failed for " + name + ": " + build.output + build.error);
    }
    CHECK(fs::is_regular_file(exePath));

    ProcessResult run = runProcess(exePath, {}, true, runTimeoutMs);
    CHECK(run.launched);
    return run;
}

void testHelpAndVersion(const fs::path& yurionExe) {
    for (const char* flag : {"--help", "-h"}) {
        auto r = runYurion(yurionExe, {flag});
        CHECK(r.launched && !r.timedOut && r.exitCode == 0);
        CHECK(r.output.find("Usage:") != std::string::npos);
        CHECK(r.output.find("--emit-ir") != std::string::npos);
    }
    for (const char* flag : {"--version", "-V"}) {
        auto r = runYurion(yurionExe, {flag});
        CHECK(r.launched && !r.timedOut && r.exitCode == 0);
        CHECK(r.output.find("yurion") != std::string::npos);
    }
}

void testOrdinaryAndExportMain(const fs::path& yurionExe, const fs::path& workDir) {
    // Plain `func main() i32` without `export`.
    const std::string plainMain = R"(
        func add(a: i32, b: i32) i32 {
            return a + b;
        }
        func main() i32 {
            return add(20, 22);
        }
    )";
    auto r1 = compileAndRunNative(yurionExe, workDir, "plain_main", plainMain);
    CHECK(!r1.timedOut && r1.exitCode == 42);

    // `yurion run` with plain main.
    fs::path srcPath = workDir / "plain_main.yri";
    auto runRes = runYurion(yurionExe, {"run", srcPath.string()});
    CHECK(runRes.launched && !runRes.timedOut && runRes.exitCode == 42);

    // Compatibility with `export func main() i32`.
    const std::string exportMain = R"(
        export func main() i32 {
            return 19;
        }
    )";
    auto r2 = compileAndRunNative(yurionExe, workDir, "export_main", exportMain, {"-O2"});
    CHECK(!r2.timedOut && r2.exitCode == 19);

    // Default output into current working directory.
    fs::path cwdDir = workDir / "default_cwd";
    fs::create_directories(cwdDir);
    {
        ScopedCurrentPath guard(cwdDir);
        auto buildDefault = runYurion(yurionExe, {srcPath.string()});
        CHECK(buildDefault.launched && !buildDefault.timedOut && buildDefault.exitCode == 0);
        fs::path defaultExe = cwdDir / "plain_main.exe";
        CHECK(fs::is_regular_file(defaultExe));
        auto execDefault = runProcess(defaultExe, {}, true, 5000);
        CHECK(execDefault.launched && !execDefault.timedOut && execDefault.exitCode == 42);
    }
}

void testCodeStraightLineConditionalLoopsAndHistory(const fs::path& yurionExe,
                                                    const fs::path& workDir) {
    // 1. Code straight-line computation.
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

    // 2. Conditional demand and function composition.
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

    // 3. Code loop recurrence (fold).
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

    // 4. Fixed-distance history versions.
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
    // Iteration i=0..4: final a = 14, b = previous a = 13.
    CHECK(compileAndRunNative(yurionExe, workDir, "code_history", history, {"-O2"}).exitCode == 13);

    // 5. Undemanded dangerous computation is omitted without panic.
    const std::string undemanded = R"(
        code func first(a: i32, b: i32) i32 { return a; }
        func main() i32 {
            code let task = first(33, 2147483647 + 1);
            return task;
        }
    )";
    CHECK(compileAndRunNative(yurionExe, workDir, "undemanded_danger", undemanded, {"-O0"}).exitCode == 33);
    CHECK(compileAndRunNative(yurionExe, workDir, "undemanded_danger_o3", undemanded, {"-O3"}).exitCode == 33);
}

void testCheckedPanicAndCheckTrust(const fs::path& yurionExe, const fs::path& workDir) {
    // Ordinary non-zero exit must NOT be confused with illegal-instruction trap.
    const std::string nonZeroNormal = R"(
        func main() i32 {
            return 7;
        }
    )";
    auto normalRes = compileAndRunNative(yurionExe, workDir, "nonzero_normal", nonZeroNormal);
    CHECK(!normalRes.timedOut && normalRes.exitCode == 7);
    CHECK(normalRes.exitCode != kStatusIllegalInstruction);
    CHECK(normalRes.exitCode != kStatusAccessViolation);

    // Checked arithmetic overflow panic -> STATUS_ILLEGAL_INSTRUCTION (ud2 from llvm.trap).
    const std::string overflowSrc = R"(
        func id(x: i32) i32 { return x; }
        func main() i32 {
            let x = id(2147483647);
            return x + 1;
        }
    )";
    for (const char* opt : {"-O0", "-O2", "-O3"}) {
        auto r = compileAndRunNative(yurionExe, workDir, std::string("overflow_") + opt,
                                     overflowSrc, {opt});
        CHECK(!r.timedOut);
        CHECK(r.exitCode == kStatusIllegalInstruction);
        CHECK(r.exitCode != kStatusAccessViolation);
    }

    // Also verify `yurion run` propagates STATUS_ILLEGAL_INSTRUCTION directly.
    fs::path overflowPath = workDir / "overflow_run.yri";
    writeTextFile(overflowPath, overflowSrc);
    auto runOverflow = runYurion(yurionExe, {"run", overflowPath.string(), "-O2"});
    CHECK(runOverflow.launched && !runOverflow.timedOut);
    CHECK(runOverflow.exitCode == kStatusIllegalInstruction);

    // `--check-trust`: default mode skips trustme; `--check-trust` traps on violation.
    const std::string trustSrc = R"(
        code func f(x: i32) i32 {
            trustme x < 10;
            return 5;
        }
        func main() i32 {
            return f(20);
        }
    )";
    auto noTrust = compileAndRunNative(yurionExe, workDir, "trust_off", trustSrc, {"-O2"});
    CHECK(!noTrust.timedOut && noTrust.exitCode == 5);

    auto withTrust = compileAndRunNative(yurionExe, workDir, "trust_on", trustSrc,
                                         {"-O2", "--check-trust"});
    CHECK(!withTrust.timedOut && withTrust.exitCode == kStatusIllegalInstruction);
}

void testNonTermination(const fs::path& yurionExe, const fs::path& workDir) {
    const std::string spinSrc = R"(
        func spin() i32 {
            for {}
        }
        func main() i32 {
            return spin();
        }
    )";
    for (const char* opt : {"-O0", "-O3"}) {
        auto r = compileAndRunNative(yurionExe, workDir, std::string("nonterm_") + opt,
                                     spinSrc, {opt}, 1500);
        CHECK(r.launched && r.timedOut);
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

    // Test all optimization levels and last-wins override (`-O3 -O0`, `-O0 -O3`).
    for (const std::vector<std::string>& flags : std::vector<std::vector<std::string>>{
             {"-O0"}, {"-O1"}, {"-O2"}, {"-O3"}, {"-O3", "-O0"}, {"-O0", "-O3"}}) {
        auto r = compileAndRunNative(yurionExe, workDir, "opt_run", src, flags);
        CHECK(!r.timedOut && r.exitCode == 45);
    }

    // Verify generic vs native actually affect LLVM IR attributes and native execution.
    fs::path irGeneric = workDir / "generic.ll";
    fs::path irNative = workDir / "native.ll";
    auto gIr = runYurion(yurionExe, {srcPath.string(), "--emit-ir", "-O2", "--cpu=generic",
                                     "-o", irGeneric.string()});
    auto nIr = runYurion(yurionExe, {srcPath.string(), "--emit-ir", "-O2", "--cpu=native",
                                     "-o", irNative.string()});
    CHECK(gIr.exitCode == 0 && nIr.exitCode == 0);

    std::string gText = readTextFile(irGeneric);
    std::string nText = readTextFile(irNative);
    CHECK(gText.find("define ") != std::string::npos &&
          gText.find("@main()") != std::string::npos);
    CHECK(nText.find("define ") != std::string::npos &&
          nText.find("@main()") != std::string::npos);
    CHECK(gText.find("\"target-cpu\"=\"x86-64\"") != std::string::npos);
    CHECK(gText.find("\"target-features\"=") == std::string::npos);
    // Native mode must record host target features (and/or host CPU) in IR attributes.
    CHECK(nText.find("\"target-features\"=") != std::string::npos);
    CHECK(gText != nText);

    // Verify generic vs native assembly emission and native execution both succeed.
    fs::path asmGeneric = workDir / "generic.s";
    fs::path asmNative = workDir / "native.s";
    CHECK(runYurion(yurionExe, {srcPath.string(), "--emit-asm", "-O2", "--cpu=generic",
                                "-o", asmGeneric.string()}).exitCode == 0);
    CHECK(runYurion(yurionExe, {srcPath.string(), "--emit-asm", "-O2", "--cpu=native",
                                "-o", asmNative.string()}).exitCode == 0);
    CHECK(!readTextFile(asmGeneric).empty());
    CHECK(!readTextFile(asmNative).empty());

    CHECK(compileAndRunNative(yurionExe, workDir, "cpu_generic", src,
                              {"-O2", "--cpu=generic"}).exitCode == 45);
    CHECK(compileAndRunNative(yurionExe, workDir, "cpu_native", src,
                              {"-O2", "--cpu=native"}).exitCode == 45);
}

void testEmitModesAndNoMain(const fs::path& yurionExe, const fs::path& workDir) {
    // 1. Valid ordinary `main` preserved across --emit-ir, --emit-asm, -c even at -O3.
    const std::string withMain = R"(
        func main() i32 { return 12; }
    )";
    fs::path withMainPath = workDir / "emit_with_main.yri";
    writeTextFile(withMainPath, withMain);

    fs::path llOut = workDir / "emit_with_main.ll";
    fs::path asmOut = workDir / "emit_with_main.s";
    fs::path objOut = workDir / "emit_with_main.obj";

    CHECK(runYurion(yurionExe, {withMainPath.string(), "--emit-ir", "-O3", "-o", llOut.string()}).exitCode == 0);
    CHECK(runYurion(yurionExe, {withMainPath.string(), "--emit-asm", "-O3", "-o", asmOut.string()}).exitCode == 0);
    CHECK(runYurion(yurionExe, {withMainPath.string(), "-c", "-O3", "-o", objOut.string()}).exitCode == 0);

    const std::string llText = readTextFile(llOut);
    CHECK(llText.find("define ") != std::string::npos &&
          llText.find("@main()") != std::string::npos);
    CHECK(readTextFile(asmOut).find("main:") != std::string::npos);
    CHECK(fs::file_size(objOut) > 0);

    // 2. Non-linking modes without `main` are legal, and `export` functions are preserved at -O3.
    const std::string validLibOnly = R"(
        export func addOne(x: i32) i32 {
            return x + 1;
        }
    )";
    fs::path libPath = workDir / "no_main_lib.yri";
    writeTextFile(libPath, validLibOnly);

    fs::path libLl = workDir / "no_main_lib.ll";
    fs::path libAsm = workDir / "no_main_lib.s";
    fs::path libObj = workDir / "no_main_lib.obj";

    CHECK(runYurion(yurionExe, {"check", libPath.string()}).exitCode == 0);
    CHECK(runYurion(yurionExe, {libPath.string(), "--emit-ir", "-O3", "-o", libLl.string()}).exitCode == 0);
    CHECK(runYurion(yurionExe, {libPath.string(), "--emit-asm", "-O3", "-o", libAsm.string()}).exitCode == 0);
    CHECK(runYurion(yurionExe, {libPath.string(), "-c", "-O3", "-o", libObj.string()}).exitCode == 0);

    const std::string libLlText = readTextFile(libLl);
    CHECK(libLlText.find("define ") != std::string::npos &&
          libLlText.find("@addOne(") != std::string::npos);
    CHECK(readTextFile(libAsm).find("addOne:") != std::string::npos);
    CHECK(fs::file_size(libObj) > 0);
}

void testDiagnosticsAndEdgeCases(const fs::path& yurionExe, const fs::path& workDir) {
    // 1. Missing or invalid `main` for executable linking.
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
        auto r = runYurion(yurionExe, {p.string(), "-o", out.string()});
        CHECK(r.launched && !r.timedOut && r.exitCode != 0);
        CHECK(!fs::exists(out));
    }

    // 2. Static verification failure (both check and build must fail).
    const std::string badProve = R"(
        func main() i32 {
            let x = 5;
            prove x > 10;
            return x;
        }
    )";
    fs::path badProvePath = workDir / "bad_prove.yri";
    writeTextFile(badProvePath, badProve);
    auto checkFail = runYurion(yurionExe, {"check", badProvePath.string()});
    CHECK(checkFail.exitCode != 0);
    CHECK(checkFail.output.find("[verification error]") != std::string::npos);

    auto buildFail = runYurion(yurionExe, {badProvePath.string(), "-o",
                                           (workDir / "bad_prove.exe").string()});
    CHECK(buildFail.exitCode != 0);
    CHECK(buildFail.output.find("[verification error]") != std::string::npos);

    // 3. Unsupported Code loop lowering:
    //    `check` succeeds (exit 0) and reports backend limitation; build fails with [lowering error].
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

    auto checkUnsup = runYurion(yurionExe, {"check", unsupPath.string()});
    CHECK(checkUnsup.exitCode == 0);
    CHECK(checkUnsup.output.find("unsupported") != std::string::npos);

    auto buildUnsup = runYurion(yurionExe, {unsupPath.string(), "-o",
                                            (workDir / "unsupported_loop.exe").string()});
    CHECK(buildUnsup.exitCode != 0);
    CHECK(buildUnsup.output.find("[lowering error]") != std::string::npos);

    // 4. Invalid / conflicting CLI arguments.
    fs::path okSrc = workDir / "cli_ok.yri";
    writeTextFile(okSrc, "func main() i32 { return 0; }");

    CHECK(runYurion(yurionExe, {}).exitCode != 0);
    CHECK(runYurion(yurionExe, {"--unknown-flag", okSrc.string()}).exitCode != 0);
    CHECK(runYurion(yurionExe, {okSrc.string(), "-O4"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {okSrc.string(), "--cpu=mars"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {okSrc.string(), "--emit-ir", "-c"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {okSrc.string(), "--emit-ir", "--emit-asm"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {"check", okSrc.string(), "-o", "out.exe"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {"run", okSrc.string(), "--emit-ir"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {okSrc.string(), okSrc.string()}).exitCode != 0);
    CHECK(runYurion(yurionExe, {okSrc.string(), "-o"}).exitCode != 0);
    CHECK(runYurion(yurionExe, {"--help", okSrc.string()}).exitCode != 0);
    CHECK(runYurion(yurionExe, {(workDir / "does_not_exist.yri").string()}).exitCode != 0);

    // 5. Output must not overwrite input source file (exact and alias paths).
    auto overwriteExact = runYurion(yurionExe, {okSrc.string(), "--emit-ir", "-o", okSrc.string()});
    CHECK(overwriteExact.exitCode != 0);
    CHECK(overwriteExact.output.find("[cli error]") != std::string::npos);

    fs::path aliasPath = okSrc.parent_path() / "." / okSrc.filename();
    auto overwriteAlias = runYurion(yurionExe, {okSrc.string(), "-o", aliasPath.string()});
    CHECK(overwriteAlias.exitCode != 0);
    CHECK(overwriteAlias.output.find("[cli error]") != std::string::npos);
    // Verify input file remained intact.
    CHECK(readTextFile(okSrc).find("func main()") != std::string::npos);

    // 6. Linker failure (output directory does not exist -> real link.exe failure).
    fs::path badOut = workDir / "nonexistent_dir_xyz" / "app.exe";
    auto linkFail = runYurion(yurionExe, {okSrc.string(), "-o", badOut.string()});
    CHECK(linkFail.exitCode != 0);
    CHECK(linkFail.output.find("[linker error]") != std::string::npos);
}

void testPathsWithSpaces(const fs::path& yurionExe, const fs::path& workDir) {
    fs::path spacedDir = workDir / "dir with spaces" / "sub folder";
    fs::path spacedSrc = spacedDir / "my main file.yri";
    fs::path spacedExe = spacedDir / "my output app.exe";
    fs::path spacedIr = spacedDir / "my output ir.ll";

    writeTextFile(spacedSrc, R"(
        code func calc(x: i32) i32 { return x * 3 + 1; }
        func main() i32 { return calc(10); }
    )");

    auto emitIr = runYurion(yurionExe, {spacedSrc.string(), "--emit-ir", "-o", spacedIr.string()});
    CHECK(emitIr.exitCode == 0 && fs::is_regular_file(spacedIr));

    auto build = runYurion(yurionExe, {spacedSrc.string(), "-O2", "-o", spacedExe.string()});
    CHECK(build.exitCode == 0 && fs::is_regular_file(spacedExe));

    auto exec = runProcess(spacedExe, {}, true, 5000);
    CHECK(exec.launched && !exec.timedOut && exec.exitCode == 31);

    auto runSub = runYurion(yurionExe, {"run", spacedSrc.string(), "-O2"});
    CHECK(runSub.launched && !runSub.timedOut && runSub.exitCode == 31);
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
        testCodeStraightLineConditionalLoopsAndHistory(yurionExe, workDir->path());
        testCheckedPanicAndCheckTrust(yurionExe, workDir->path());
        testNonTermination(yurionExe, workDir->path());
        testOptLevelsAndCpuProfiles(yurionExe, workDir->path());
        testEmitModesAndNoMain(yurionExe, workDir->path());
        testDiagnosticsAndEdgeCases(yurionExe, workDir->path());
        testPathsWithSpaces(yurionExe, workDir->path());

        std::cout << "All CLI end-to-end tests passed.\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "cli_tests failed: " << e.what() << '\n';
        return 1;
    }
}
