#pragma once

#include <cstdint>
#include <filesystem>
#include <optional>
#include <string>
#include <vector>

namespace yurion {

struct ToolchainPaths {
    std::filesystem::path linker;
    std::vector<std::filesystem::path> libDirs;
};

struct ToolchainDiscoveryResult {
    std::optional<ToolchainPaths> toolchain;
    std::string error;

    bool ok() const { return toolchain.has_value(); }
};

struct ProcessResult {
    bool launched = false;
    bool timedOut = false;
    std::uint32_t exitCode = 0;
    std::string output;
    std::string error;
};

class TempDir {
public:
    TempDir() = default;
    ~TempDir();

    TempDir(const TempDir&) = delete;
    TempDir& operator=(const TempDir&) = delete;
    TempDir(TempDir&& other) noexcept;
    TempDir& operator=(TempDir&& other) noexcept;

    static std::optional<TempDir> create(const std::string& prefix, std::string& errorOut);

    const std::filesystem::path& path() const { return path_; }
    bool valid() const { return !path_.empty(); }

private:
    explicit TempDir(std::filesystem::path path) : path_(std::move(path)) {}
    void cleanup() noexcept;

    std::filesystem::path path_;
};

// Discovers MSVC link.exe and required CRT / Windows SDK library directories
// without hardcoded machine-specific paths.
ToolchainDiscoveryResult discoverWindowsToolchain();

// Invokes the MSVC linker to produce a standalone native x64 console executable.
ProcessResult linkNativeExecutable(const ToolchainPaths& toolchain,
                                   const std::filesystem::path& objectFile,
                                   const std::filesystem::path& outputExe);

// Executes a child process directly via OS APIs (no shell), optionally capturing
// stdout/stderr and optionally enforcing a timeout in milliseconds (0 = no timeout).
ProcessResult runProcess(const std::filesystem::path& executable,
                         const std::vector<std::wstring>& args,
                         bool captureOutput,
                         std::uint32_t timeoutMs = 0);

// Checks whether two filesystem paths refer to the same file (handling aliases
// and case-insensitivity on Windows).
bool pathsReferToSameFile(const std::filesystem::path& a,
                          const std::filesystem::path& b,
                          std::string& errorOut);

}  // namespace yurion
