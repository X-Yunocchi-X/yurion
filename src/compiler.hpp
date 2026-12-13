#pragma once

#include <cstdint>
#include <filesystem>
#include <optional>
#include <string>
#include <vector>

namespace yurion {

enum class CommandMode {
    BuildExecutable,
    EmitIR,
    EmitAsm,
    EmitObject,
    Run,
    Check,
};

enum class OptLevel {
    O0,
    O1,
    O2,
    O3,
};

enum class CpuMode {
    Generic,
    Native,
};

enum class ErrorCategory {
    None,
    CliArgument,
    FileRead,
    Lex,
    Parse,
    Sema,
    Verification,
    UnsupportedLowering,
    LlvmVerifier,
    CodeEmit,
    Linker,
    Execution,
};

struct CompilerOptions {
    CommandMode mode = CommandMode::BuildExecutable;
    std::filesystem::path inputPath;
    std::optional<std::filesystem::path> outputPath;
    OptLevel optLevel = OptLevel::O0;
    CpuMode cpuMode = CpuMode::Generic;
    bool checkTrust = false;
};

struct CompilerResult {
    bool ok = false;
    ErrorCategory errorCategory = ErrorCategory::None;
    std::string message;
    std::string detail;
    std::uint32_t exitCode = 0;
    bool checkLoweringUnsupported = false;
};

const char* errorCategoryName(ErrorCategory category);

// Computes the default output path in the current working directory when `-o`
// is not explicitly provided.
std::filesystem::path defaultOutputPath(const std::filesystem::path& inputPath,
                                        CommandMode mode);

// Executes the full Yurion compilation, check, or native run pipeline.
CompilerResult executeCompiler(const CompilerOptions& options);

}  // namespace yurion
