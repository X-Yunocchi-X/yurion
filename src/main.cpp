#include "compiler.hpp"
#include "toolchain.hpp"

#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#include <shellapi.h>
#endif

#include <iostream>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace {

using namespace yurion;

constexpr std::string_view kYurionVersion = "yurion 0.1.0 (x86_64-pc-windows-msvc)";

void printHelp(std::ostream& os) {
    os << "Usage:\n"
       << "  yurion <input.yri> [options]\n"
       << "  yurion run <input.yri> [options]\n"
       << "  yurion check <input.yri> [options]\n"
       << "  yurion --version | -V\n"
       << "  yurion --help | -h\n\n"
       << "Options:\n"
       << "  -O0, -O1, -O2, -O3       Optimization level (default: -O0)\n"
       << "  --cpu=generic|native     Target CPU profile (default: generic)\n"
       << "  --check-trust            Enable runtime checks for trustme obligations\n"
       << "  --emit-ir                Emit LLVM IR (.ll) instead of linking\n"
       << "  --emit-asm               Emit native assembly (.s) instead of linking\n"
       << "  -c                       Emit native object file (.obj) instead of linking\n"
       << "  -o <path>                Write output to <path>\n"
       << "  --version, -V            Print compiler version\n"
       << "  --help, -h               Print this help message\n";
}

enum class ParseAction {
    Compile,
    ShowHelp,
    ShowVersion,
    Error,
};

struct CliParseResult {
    ParseAction action = ParseAction::Error;
    CompilerOptions options;
    std::string error;
};

std::vector<std::string> collectUtf8Args(int argc, char** argv) {
    std::vector<std::string> out;
#ifdef _WIN32
    int wargc = 0;
    LPWSTR* wargv = CommandLineToArgvW(GetCommandLineW(), &wargc);
    if (wargv != nullptr && wargc > 0) {
        out.reserve(static_cast<std::size_t>(wargc - 1));
        for (int i = 1; i < wargc; ++i) {
            out.push_back(pathToUtf8(std::filesystem::path(wargv[i])));
        }
        LocalFree(wargv);
        return out;
    }
#endif
    out.reserve(argc > 1 ? static_cast<std::size_t>(argc - 1) : 0);
    for (int i = 1; i < argc; ++i) {
        out.emplace_back(argv[i]);
    }
    return out;
}

CliParseResult parseCli(const std::vector<std::string>& args) {
    CliParseResult res;
    if (args.empty()) {
        res.error = "missing input file (use --help for usage)";
        return res;
    }

    if (args.size() == 1) {
        if (args[0] == "--help" || args[0] == "-h") {
            res.action = ParseAction::ShowHelp;
            return res;
        }
        if (args[0] == "--version" || args[0] == "-V") {
            res.action = ParseAction::ShowVersion;
            return res;
        }
    }

    std::size_t startIndex = 0;
    bool isSubcommandRun = false;
    bool isSubcommandCheck = false;
    if (args[0] == "run") {
        res.options.mode = CommandMode::Run;
        isSubcommandRun = true;
        startIndex = 1;
    } else if (args[0] == "check") {
        res.options.mode = CommandMode::Check;
        isSubcommandCheck = true;
        startIndex = 1;
    }

    std::optional<CommandMode> emitMode;
    std::vector<std::string_view> inputs;

    for (std::size_t i = startIndex; i < args.size(); ++i) {
        std::string_view arg = args[i];
        if (arg == "--help" || arg == "-h" || arg == "--version" || arg == "-V") {
            res.error = "option '" + std::string(arg) + "' cannot be combined with other arguments";
            return res;
        }
        if (arg == "-O0") {
            res.options.optLevel = OptLevel::O0;
        } else if (arg == "-O1") {
            res.options.optLevel = OptLevel::O1;
        } else if (arg == "-O2") {
            res.options.optLevel = OptLevel::O2;
        } else if (arg == "-O3") {
            res.options.optLevel = OptLevel::O3;
        } else if (arg == "--cpu=generic") {
            res.options.cpuMode = CpuMode::Generic;
        } else if (arg == "--cpu=native") {
            res.options.cpuMode = CpuMode::Native;
        } else if (arg.starts_with("--cpu=")) {
            res.error = "unsupported CPU mode '" + std::string(arg.substr(6)) +
                        "' (expected 'generic' or 'native')";
            return res;
        } else if (arg == "--check-trust") {
            res.options.checkTrust = true;
        } else if (arg == "--emit-ir" || arg == "--emit-asm" || arg == "-c") {
            if (isSubcommandRun || isSubcommandCheck) {
                res.error = "option '" + std::string(arg) + "' cannot be used with '" +
                            std::string(isSubcommandRun ? "run" : "check") + "'";
                return res;
            }
            CommandMode requested = (arg == "--emit-ir")
                                        ? CommandMode::EmitIR
                                        : (arg == "--emit-asm" ? CommandMode::EmitAsm
                                                               : CommandMode::EmitObject);
            if (emitMode.has_value() && *emitMode != requested) {
                res.error = "conflicting output mode options (--emit-ir, --emit-asm, -c are mutually exclusive)";
                return res;
            }
            emitMode = requested;
        } else if (arg == "-o") {
            if (isSubcommandRun || isSubcommandCheck) {
                res.error = "option '-o' cannot be used with '" +
                            std::string(isSubcommandRun ? "run" : "check") + "'";
                return res;
            }
            if (i + 1 >= args.size()) {
                res.error = "missing output path after '-o'";
                return res;
            }
            if (res.options.outputPath.has_value()) {
                res.error = "output path '-o' specified multiple times";
                return res;
            }
            std::string_view outArg = args[++i];
            if (outArg.empty()) {
                res.error = "output path after '-o' must not be empty";
                return res;
            }
            res.options.outputPath = utf8ToPath(outArg);
        } else if (arg.starts_with("-")) {
            res.error = "unknown option '" + std::string(arg) + "'";
            return res;
        } else {
            inputs.push_back(arg);
        }
    }

    if (inputs.empty()) {
        res.error = "missing input source file";
        return res;
    }
    if (inputs.size() > 1) {
        res.error = "multiple input source files are not supported in this release";
        return res;
    }

    if (emitMode.has_value()) {
        res.options.mode = *emitMode;
    }
    res.options.inputPath = utf8ToPath(inputs[0]);
    res.action = ParseAction::Compile;
    return res;
}

}  // namespace

int main(int argc, char** argv) {
    const auto utf8Args = collectUtf8Args(argc, argv);
    CliParseResult parsed = parseCli(utf8Args);
    if (parsed.action == ParseAction::ShowHelp) {
        printHelp(std::cout);
        return 0;
    }
    if (parsed.action == ParseAction::ShowVersion) {
        std::cout << kYurionVersion << '\n';
        return 0;
    }
    if (parsed.action == ParseAction::Error) {
        std::cerr << "[" << errorCategoryName(ErrorCategory::CliArgument) << "] "
                  << parsed.error << '\n';
        return 1;
    }

    CompilerResult result = executeCompiler(parsed.options);
    if (!result.ok) {
        const bool alreadyFormatted = result.message.starts_with("error: ");
        if (alreadyFormatted) {
            std::cerr << "[" << errorCategoryName(result.errorCategory) << "]\n"
                      << result.message << '\n';
        } else {
            std::cerr << "[" << errorCategoryName(result.errorCategory) << "] "
                      << result.message << '\n';
        }
        if (!result.detail.empty()) {
            std::cerr << result.detail;
            if (result.detail.back() != '\n') std::cerr << '\n';
        }
        return result.exitCode != 0 ? static_cast<int>(result.exitCode) : 1;
    }

    if (parsed.options.mode == CommandMode::Check) {
        std::cout << result.message << '\n';
        if (!result.detail.empty()) {
            std::cout << "note: " << result.detail << '\n';
        }
        return 0;
    }

    if (parsed.options.mode == CommandMode::Run) {
        return static_cast<int>(result.exitCode);
    }

    return 0;
}
