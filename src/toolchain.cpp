#include "toolchain.hpp"

#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#endif

#include <algorithm>
#include <atomic>
#include <chrono>
#include <random>
#include <sstream>
#include <system_error>
#include <thread>

namespace yurion {
namespace {

namespace fs = std::filesystem;

#ifdef _WIN32

std::wstring utf8ToWide(std::string_view text) {
    if (text.empty()) return {};
    int needed = MultiByteToWideChar(CP_UTF8, 0, text.data(), static_cast<int>(text.size()),
                                     nullptr, 0);
    if (needed <= 0) return {};
    std::wstring wide(static_cast<std::size_t>(needed), L'\0');
    MultiByteToWideChar(CP_UTF8, 0, text.data(), static_cast<int>(text.size()),
                        wide.data(), needed);
    return wide;
}

std::string wideToUtf8(std::wstring_view wide) {
    if (wide.empty()) return {};
    int needed = WideCharToMultiByte(CP_UTF8, 0, wide.data(), static_cast<int>(wide.size()),
                                     nullptr, 0, nullptr, nullptr);
    if (needed <= 0) return {};
    std::string text(static_cast<std::size_t>(needed), '\0');
    WideCharToMultiByte(CP_UTF8, 0, wide.data(), static_cast<int>(wide.size()),
                        text.data(), needed, nullptr, nullptr);
    return text;
}

std::string formatWin32Error(DWORD code) {
    LPWSTR buffer = nullptr;
    DWORD length = FormatMessageW(
        FORMAT_MESSAGE_ALLOCATE_BUFFER | FORMAT_MESSAGE_FROM_SYSTEM | FORMAT_MESSAGE_IGNORE_INSERTS,
        nullptr, code, MAKELANGID(LANG_NEUTRAL, SUBLANG_DEFAULT),
        reinterpret_cast<LPWSTR>(&buffer), 0, nullptr);
    std::string message;
    if (length > 0 && buffer != nullptr) {
        message = wideToUtf8(std::wstring_view(buffer, length));
        while (!message.empty() && (message.back() == '\r' || message.back() == '\n')) {
            message.pop_back();
        }
        LocalFree(buffer);
    } else {
        message = "Win32 error " + std::to_string(code);
    }
    return message;
}

std::optional<std::wstring> getEnvWide(const wchar_t* name) {
    DWORD size = GetEnvironmentVariableW(name, nullptr, 0);
    if (size == 0) return std::nullopt;
    std::wstring value(size - 1, L'\0');
    DWORD written = GetEnvironmentVariableW(name, value.data(), size);
    if (written == 0) return std::nullopt;
    value.resize(written);
    return value;
}

// Standard Windows CreateProcessW argument quoting (CommandLineToArgvW rules).
std::wstring quoteWindowsArg(const std::wstring& arg) {
    if (!arg.empty() && arg.find_first_of(L" \t\n\v\"") == std::wstring::npos) {
        return arg;
    }
    std::wstring out;
    out.push_back(L'"');
    for (auto it = arg.begin();; ++it) {
        std::size_t backslashes = 0;
        while (it != arg.end() && *it == L'\\') {
            ++it;
            ++backslashes;
        }
        if (it == arg.end()) {
            out.append(backslashes * 2, L'\\');
            break;
        }
        if (*it == L'"') {
            out.append(backslashes * 2 + 1, L'\\');
            out.push_back(L'"');
        } else {
            out.append(backslashes, L'\\');
            out.push_back(*it);
        }
    }
    out.push_back(L'"');
    return out;
}

std::wstring buildCommandLine(const fs::path& executable, const std::vector<std::wstring>& args) {
    std::wstring cmd = quoteWindowsArg(executable.wstring());
    for (const auto& arg : args) {
        cmd.push_back(L' ');
        cmd += quoteWindowsArg(arg);
    }
    return cmd;
}

// Parses dotted numeric version strings (e.g. "14.44.35207" or "10.0.26100.0")
// into numeric components for accurate version comparison.
std::optional<std::vector<std::uint64_t>> parseNumericVersion(const std::wstring& text) {
    if (text.empty()) return std::nullopt;
    std::vector<std::uint64_t> parts;
    std::size_t pos = 0;
    while (pos < text.size()) {
        std::size_t dot = text.find(L'.', pos);
        std::wstring segment = (dot == std::wstring::npos) ? text.substr(pos)
                                                           : text.substr(pos, dot - pos);
        if (segment.empty()) return std::nullopt;
        std::uint64_t value = 0;
        for (wchar_t ch : segment) {
            if (ch < L'0' || ch > L'9') return std::nullopt;
            std::uint64_t digit = static_cast<std::uint64_t>(ch - L'0');
            if (value > (UINT64_MAX - digit) / 10) return std::nullopt;
            value = value * 10 + digit;
        }
        parts.push_back(value);
        if (dot == std::wstring::npos) break;
        pos = dot + 1;
    }
    return parts;
}

bool versionLess(const std::vector<std::uint64_t>& a, const std::vector<std::uint64_t>& b) {
    const std::size_t n = std::max(a.size(), b.size());
    for (std::size_t i = 0; i < n; ++i) {
        std::uint64_t av = i < a.size() ? a[i] : 0;
        std::uint64_t bv = i < b.size() ? b[i] : 0;
        if (av != bv) return av < bv;
    }
    return false;
}

bool fileExists(const fs::path& p) {
    std::error_code ec;
    return fs::is_regular_file(p, ec);
}

bool hasFileInDirs(const std::vector<fs::path>& dirs, const wchar_t* filename) {
    for (const auto& dir : dirs) {
        if (fileExists(dir / filename)) return true;
    }
    return false;
}

std::vector<fs::path> splitPathList(const std::wstring& list) {
    std::vector<fs::path> dirs;
    std::size_t pos = 0;
    while (pos < list.size()) {
        std::size_t sep = list.find(L';', pos);
        std::wstring item = (sep == std::wstring::npos) ? list.substr(pos)
                                                        : list.substr(pos, sep - pos);
        if (!item.empty()) {
            dirs.emplace_back(item);
        }
        if (sep == std::wstring::npos) break;
        pos = sep + 1;
    }
    return dirs;
}

std::optional<std::wstring> queryRegistryString(HKEY root,
                                                const wchar_t* subkey,
                                                const wchar_t* valueName,
                                                REGSAM extraFlags = 0) {
    HKEY key = nullptr;
    if (RegOpenKeyExW(root, subkey, 0, KEY_READ | extraFlags, &key) != ERROR_SUCCESS) {
        return std::nullopt;
    }
    DWORD type = 0;
    DWORD byteSize = 0;
    LONG status = RegQueryValueExW(key, valueName, nullptr, &type, nullptr, &byteSize);
    if (status != ERROR_SUCCESS || (type != REG_SZ && type != REG_EXPAND_SZ) || byteSize == 0) {
        RegCloseKey(key);
        return std::nullopt;
    }
    std::wstring value(byteSize / sizeof(wchar_t), L'\0');
    status = RegQueryValueExW(key, valueName, nullptr, &type,
                              reinterpret_cast<LPBYTE>(value.data()), &byteSize);
    RegCloseKey(key);
    if (status != ERROR_SUCCESS) return std::nullopt;
    while (!value.empty() && value.back() == L'\0') value.pop_back();
    return value;
}

struct MsvcInstallation {
    fs::path linker;
    fs::path libDir;
};

std::optional<MsvcInstallation> findMsvcFromRoot(const fs::path& vsRoot) {
    fs::path toolsRoot = vsRoot / L"VC" / L"Tools" / L"MSVC";
    std::error_code ec;
    if (!fs::is_directory(toolsRoot, ec)) return std::nullopt;

    std::vector<std::pair<std::vector<std::uint64_t>, fs::path>> candidates;
    for (const auto& entry : fs::directory_iterator(toolsRoot, ec)) {
        if (!entry.is_directory(ec)) continue;
        auto ver = parseNumericVersion(entry.path().filename().wstring());
        if (!ver) continue;
        candidates.emplace_back(std::move(*ver), entry.path());
    }
    std::sort(candidates.begin(), candidates.end(),
              [](const auto& lhs, const auto& rhs) { return versionLess(rhs.first, lhs.first); });

    for (const auto& [ver, toolDir] : candidates) {
        fs::path linker = toolDir / L"bin" / L"Hostx64" / L"x64" / L"link.exe";
        fs::path libDir = toolDir / L"lib" / L"x64";
        if (fileExists(linker) &&
            fileExists(libDir / L"libcmt.lib") &&
            fileExists(libDir / L"libvcruntime.lib")) {
            return MsvcInstallation{linker, libDir};
        }
    }
    return std::nullopt;
}

std::optional<MsvcInstallation> findMsvcViaVswhere() {
    auto pf86 = getEnvWide(L"ProgramFiles(x86)");
    if (!pf86) return std::nullopt;
    fs::path vswhere = fs::path(*pf86) / L"Microsoft Visual Studio" / L"Installer" / L"vswhere.exe";
    if (!fileExists(vswhere)) return std::nullopt;

    std::vector<std::wstring> args = {
        L"-latest",
        L"-products", L"*",
        L"-requires", L"Microsoft.VisualStudio.Component.VC.Tools.x86.x64",
        L"-property", L"installationPath",
    };
    ProcessResult res = runProcess(vswhere, args, true, 10000);
    if (!res.completed || res.timedOut || res.exitCode != 0) return std::nullopt;

    std::istringstream iss(res.stdOutput);
    std::string line;
    while (std::getline(iss, line)) {
        while (!line.empty() && (line.back() == '\r' || line.back() == '\n' || line.back() == ' ')) {
            line.pop_back();
        }
        if (line.empty()) continue;
        if (auto found = findMsvcFromRoot(fs::path(utf8ToWide(line)))) {
            return found;
        }
    }
    return std::nullopt;
}

struct WindowsSdkLibs {
    fs::path ucrtDir;
    fs::path umDir;
};

std::optional<WindowsSdkLibs> findSdkFromRoot(const fs::path& sdkRoot,
                                              const std::optional<std::wstring>& preferredVersion) {
    fs::path libRoot = sdkRoot / L"Lib";
    std::error_code ec;
    if (!fs::is_directory(libRoot, ec)) return std::nullopt;

    if (preferredVersion && !preferredVersion->empty()) {
        std::wstring verName = *preferredVersion;
        while (!verName.empty() && (verName.back() == L'\\' || verName.back() == L'/')) {
            verName.pop_back();
        }
        fs::path ucrt = libRoot / verName / L"ucrt" / L"x64";
        fs::path um = libRoot / verName / L"um" / L"x64";
        if (fileExists(ucrt / L"libucrt.lib") && fileExists(um / L"kernel32.lib")) {
            return WindowsSdkLibs{ucrt, um};
        }
    }

    std::vector<std::pair<std::vector<std::uint64_t>, fs::path>> candidates;
    for (const auto& entry : fs::directory_iterator(libRoot, ec)) {
        if (!entry.is_directory(ec)) continue;
        auto ver = parseNumericVersion(entry.path().filename().wstring());
        if (!ver) continue;
        candidates.emplace_back(std::move(*ver), entry.path());
    }
    std::sort(candidates.begin(), candidates.end(),
              [](const auto& lhs, const auto& rhs) { return versionLess(rhs.first, lhs.first); });

    for (const auto& [ver, verDir] : candidates) {
        fs::path ucrt = verDir / L"ucrt" / L"x64";
        fs::path um = verDir / L"um" / L"x64";
        if (fileExists(ucrt / L"libucrt.lib") && fileExists(um / L"kernel32.lib")) {
            return WindowsSdkLibs{ucrt, um};
        }
    }
    return std::nullopt;
}

std::optional<WindowsSdkLibs> discoverWindowsSdk() {
    auto envDir = getEnvWide(L"WindowsSdkDir");
    auto envVer = getEnvWide(L"WindowsSDKVersion");
    if (envDir) {
        if (auto found = findSdkFromRoot(fs::path(*envDir), envVer)) {
            return found;
        }
    }

    const wchar_t* rootsSubkey = L"SOFTWARE\\Microsoft\\Windows Kits\\Installed Roots";
    for (REGSAM view : {KEY_WOW64_32KEY, KEY_WOW64_64KEY}) {
        if (auto root = queryRegistryString(HKEY_LOCAL_MACHINE, rootsSubkey, L"KitsRoot10", view)) {
            if (auto found = findSdkFromRoot(fs::path(*root), std::nullopt)) {
                return found;
            }
        }
    }

    const wchar_t* sdkSubkey = L"SOFTWARE\\Microsoft\\Microsoft SDKs\\Windows\\v10.0";
    for (REGSAM view : {KEY_WOW64_32KEY, KEY_WOW64_64KEY}) {
        if (auto root = queryRegistryString(HKEY_LOCAL_MACHINE, sdkSubkey, L"InstallationFolder", view)) {
            if (auto found = findSdkFromRoot(fs::path(*root), std::nullopt)) {
                return found;
            }
        }
    }

    return std::nullopt;
}

// Non-blocking drain of currently buffered bytes on a Windows anonymous pipe.
// Never blocks if a grandchild process kept the write end open.
bool drainPipeNonBlocking(HANDLE pipe, std::string& dest, std::size_t maxChunkBytes = 16384) {
    if (pipe == nullptr) return false;
    DWORD avail = 0;
    if (!PeekNamedPipe(pipe, nullptr, 0, nullptr, &avail, nullptr) || avail == 0) {
        return false;
    }
    char buffer[4096];
    std::size_t drained = 0;
    while (avail > 0 && drained < maxChunkBytes) {
        DWORD toRead = static_cast<DWORD>(
            std::min<std::size_t>({avail, sizeof(buffer), maxChunkBytes - drained}));
        DWORD readBytes = 0;
        if (!ReadFile(pipe, buffer, toRead, &readBytes, nullptr) || readBytes == 0) {
            break;
        }
        dest.append(buffer, readBytes);
        drained += readBytes;
        avail = 0;
        if (!PeekNamedPipe(pipe, nullptr, 0, nullptr, &avail, nullptr)) {
            break;
        }
    }
    return drained > 0;
}

void terminateChildTree(HANDLE job, HANDLE process) {
    if (job != nullptr) {
        TerminateJobObject(job, 1);
    } else if (process != nullptr) {
        TerminateProcess(process, 1);
    }
    if (process != nullptr) {
        WaitForSingleObject(process, INFINITE);
    }
}

std::optional<std::wstring> normalizeWindowsPathForComparison(const fs::path& p,
                                                              std::string& errorOut) {
    std::error_code ec;
    fs::path norm = fs::weakly_canonical(p, ec);
    if (ec) {
        ec.clear();
        norm = fs::absolute(p, ec);
        if (ec) {
            errorOut = "failed to resolve path '" + wideToUtf8(p.wstring()) + "': " + ec.message();
            return std::nullopt;
        }
        norm = norm.lexically_normal();
    }
    std::wstring s = norm.wstring();
    std::transform(s.begin(), s.end(), s.begin(),
                   [](wchar_t c) { return static_cast<wchar_t>(towlower(c)); });
    return s;
}

#endif  // _WIN32

}  // namespace

std::string pathToUtf8(const fs::path& path) {
#ifdef _WIN32
    return wideToUtf8(path.wstring());
#else
    return path.string();
#endif
}

fs::path utf8ToPath(std::string_view utf8) {
#ifdef _WIN32
    return fs::path(utf8ToWide(utf8));
#else
    return fs::path(std::string(utf8));
#endif
}

TempDir::~TempDir() {
    cleanup();
}

TempDir::TempDir(TempDir&& other) noexcept : path_(std::move(other.path_)) {
    other.path_.clear();
}

TempDir& TempDir::operator=(TempDir&& other) noexcept {
    if (this != &other) {
        cleanup();
        path_ = std::move(other.path_);
        other.path_.clear();
    }
    return *this;
}

void TempDir::cleanup() noexcept {
    if (path_.empty()) return;
    std::error_code ec;
    fs::remove_all(path_, ec);
    path_.clear();
}

std::optional<TempDir> TempDir::create(const std::string& prefix, std::string& errorOut) {
    std::error_code ec;
    fs::path base = fs::temp_directory_path(ec);
    if (ec) {
        errorOut = "failed to query system temporary directory: " + ec.message();
        return std::nullopt;
    }

    static std::atomic<std::uint64_t> counter{0};
    std::random_device rd;
    std::mt19937_64 rng(rd());

#ifdef _WIN32
    const auto pid = static_cast<std::uint64_t>(GetCurrentProcessId());
#else
    const auto pid = 0ULL;
#endif

    for (int attempt = 0; attempt < 64; ++attempt) {
        const auto seq = counter.fetch_add(1, std::memory_order_relaxed);
        const auto randVal = rng();
        std::ostringstream name;
        name << prefix << "-" << pid << "-" << seq << "-" << std::hex << randVal;
        fs::path candidate = base / utf8ToPath(name.str());
        ec.clear();
        if (fs::create_directory(candidate, ec)) {
            return TempDir(std::move(candidate));
        }
        if (ec && ec != std::errc::file_exists) {
            errorOut = "failed to create temporary directory: " + ec.message();
            return std::nullopt;
        }
    }

    errorOut = "failed to allocate a unique temporary directory after multiple attempts";
    return std::nullopt;
}

ToolchainDiscoveryResult discoverWindowsToolchain() {
    ToolchainDiscoveryResult result;
#ifndef _WIN32
    result.error = "native Windows toolchain discovery is only supported on Windows";
    return result;
#else
    // 1. Reuse an already-configured MSVC developer environment if complete.
    if (auto vcTools = getEnvWide(L"VCToolsInstallDir")) {
        fs::path linker = fs::path(*vcTools) / L"bin" / L"Hostx64" / L"x64" / L"link.exe";
        if (fileExists(linker)) {
            if (auto libEnv = getEnvWide(L"LIB")) {
                auto libDirs = splitPathList(*libEnv);
                if (hasFileInDirs(libDirs, L"libcmt.lib") &&
                    hasFileInDirs(libDirs, L"libvcruntime.lib") &&
                    hasFileInDirs(libDirs, L"libucrt.lib") &&
                    hasFileInDirs(libDirs, L"kernel32.lib")) {
                    result.toolchain = ToolchainPaths{linker, std::move(libDirs)};
                    return result;
                }
            }
        }
    }

    // 2. Discover MSVC toolchain via VCToolsInstallDir / VCINSTALLDIR / vswhere.
    std::optional<MsvcInstallation> msvc;
    if (auto vcTools = getEnvWide(L"VCToolsInstallDir")) {
        fs::path linker = fs::path(*vcTools) / L"bin" / L"Hostx64" / L"x64" / L"link.exe";
        fs::path libDir = fs::path(*vcTools) / L"lib" / L"x64";
        if (fileExists(linker) &&
            fileExists(libDir / L"libcmt.lib") &&
            fileExists(libDir / L"libvcruntime.lib")) {
            msvc = MsvcInstallation{linker, libDir};
        }
    }
    if (!msvc) {
        if (auto vcInstall = getEnvWide(L"VCINSTALLDIR")) {
            fs::path vsRoot = fs::path(*vcInstall).parent_path();
            msvc = findMsvcFromRoot(vsRoot);
        }
    }
    if (!msvc) {
        msvc = findMsvcViaVswhere();
    }
    if (!msvc) {
        result.error =
            "could not locate MSVC x64 toolchain (link.exe, libcmt.lib, libvcruntime.lib); "
            "ensure Visual Studio Build Tools with C++ x64 workload are installed";
        return result;
    }

    // 3. Discover Windows SDK libraries (libucrt.lib, kernel32.lib).
    auto sdk = discoverWindowsSdk();
    if (!sdk) {
        result.error =
            "could not locate Windows 10/11 SDK x64 libraries (libucrt.lib, kernel32.lib); "
            "ensure Windows SDK is installed";
        return result;
    }

    result.toolchain = ToolchainPaths{
        msvc->linker,
        {msvc->libDir, sdk->ucrtDir, sdk->umDir},
    };
    return result;
#endif
}

ProcessResult runProcess(const fs::path& executable,
                         const std::vector<std::wstring>& args,
                         bool captureOutput,
                         std::uint32_t timeoutMs,
                         std::optional<std::string_view> stdinData) {
    ProcessResult result;
#ifndef _WIN32
    result.error = "process execution is only implemented for Windows in this release";
    return result;
#else
    HANDLE stdoutRead = nullptr;
    HANDLE stdoutWrite = nullptr;
    HANDLE stderrRead = nullptr;
    HANDLE stderrWrite = nullptr;
    HANDLE stdinRead = nullptr;
    HANDLE stdinWrite = nullptr;

    auto closeHandleSafe = [](HANDLE& h) {
        if (h != nullptr) {
            CloseHandle(h);
            h = nullptr;
        }
    };

    SECURITY_ATTRIBUTES sa{};
    sa.nLength = sizeof(sa);
    sa.bInheritHandle = TRUE;

    const bool redirectHandles = captureOutput || stdinData.has_value();

    if (captureOutput) {
        if (!CreatePipe(&stdoutRead, &stdoutWrite, &sa, 0)) {
            result.error = "CreatePipe(stdout) failed: " + formatWin32Error(GetLastError());
            return result;
        }
        SetHandleInformation(stdoutRead, HANDLE_FLAG_INHERIT, 0);

        if (!CreatePipe(&stderrRead, &stderrWrite, &sa, 0)) {
            result.error = "CreatePipe(stderr) failed: " + formatWin32Error(GetLastError());
            closeHandleSafe(stdoutRead);
            closeHandleSafe(stdoutWrite);
            return result;
        }
        SetHandleInformation(stderrRead, HANDLE_FLAG_INHERIT, 0);
    }

    if (stdinData.has_value()) {
        if (!CreatePipe(&stdinRead, &stdinWrite, &sa, 0)) {
            result.error = "CreatePipe(stdin) failed: " + formatWin32Error(GetLastError());
            closeHandleSafe(stdoutRead);
            closeHandleSafe(stdoutWrite);
            closeHandleSafe(stderrRead);
            closeHandleSafe(stderrWrite);
            return result;
        }
        SetHandleInformation(stdinWrite, HANDLE_FLAG_INHERIT, 0);
    }

    // Use a Job Object so any child tree is reliably killed on timeout or close.
    HANDLE job = CreateJobObjectW(nullptr, nullptr);
    if (job != nullptr) {
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION info{};
        info.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
        if (!SetInformationJobObject(job, JobObjectExtendedLimitInformation, &info, sizeof(info))) {
            closeHandleSafe(job);
        }
    }

    STARTUPINFOW si{};
    si.cb = sizeof(si);
    if (redirectHandles) {
        si.dwFlags = STARTF_USESTDHANDLES;
        si.hStdInput = stdinData.has_value() ? stdinRead : GetStdHandle(STD_INPUT_HANDLE);
        si.hStdOutput = captureOutput ? stdoutWrite : GetStdHandle(STD_OUTPUT_HANDLE);
        si.hStdError = captureOutput ? stderrWrite : GetStdHandle(STD_ERROR_HANDLE);
    }

    PROCESS_INFORMATION pi{};
    std::wstring cmdLine = buildCommandLine(executable, args);
    std::vector<wchar_t> mutableCmd(cmdLine.begin(), cmdLine.end());
    mutableCmd.push_back(L'\0');

    DWORD creationFlags = (job != nullptr) ? CREATE_SUSPENDED : 0;
    BOOL ok = CreateProcessW(
        executable.c_str(),
        mutableCmd.data(),
        nullptr,
        nullptr,
        redirectHandles ? TRUE : FALSE,
        creationFlags,
        nullptr,
        nullptr,
        &si,
        &pi);

    // Close child-side pipe ends in parent immediately.
    closeHandleSafe(stdoutWrite);
    closeHandleSafe(stderrWrite);
    closeHandleSafe(stdinRead);

    if (!ok) {
        result.error = "failed to launch process '" + pathToUtf8(executable) +
                       "': " + formatWin32Error(GetLastError());
        closeHandleSafe(stdoutRead);
        closeHandleSafe(stderrRead);
        closeHandleSafe(stdinWrite);
        closeHandleSafe(job);
        return result;
    }

    if (job != nullptr) {
        if (!AssignProcessToJobObject(job, pi.hProcess)) {
            // Fall back cleanly to direct process handle management without leaking the job.
            closeHandleSafe(job);
        }
        if (ResumeThread(pi.hThread) == static_cast<DWORD>(-1)) {
            result.error = "ResumeThread failed: " + formatWin32Error(GetLastError());
            terminateChildTree(job, pi.hProcess);
            closeHandleSafe(pi.hThread);
            closeHandleSafe(pi.hProcess);
            closeHandleSafe(stdoutRead);
            closeHandleSafe(stderrRead);
            closeHandleSafe(stdinWrite);
            closeHandleSafe(job);
            return result;
        }
    }

    result.launched = true;

    // Feed stdin data asynchronously on a dedicated thread so large inputs (> OS pipe buffer)
    // never deadlock against stdout/stderr or starve timeout enforcement.
    std::atomic<bool> stdinDone{false};
    std::thread stdinWriter;
    if (stdinWrite != nullptr) {
        std::string payload(stdinData->data(), stdinData->size());
        HANDLE pipeHandle = stdinWrite;
        stdinWrite = nullptr;
        stdinWriter = std::thread([pipeHandle, data = std::move(payload), &stdinDone]() {
            std::size_t writtenTotal = 0;
            const std::size_t totalSize = data.size();
            while (writtenTotal < totalSize) {
                DWORD chunk = static_cast<DWORD>(std::min<std::size_t>(totalSize - writtenTotal, 4096));
                DWORD writtenNow = 0;
                if (!WriteFile(pipeHandle, data.data() + writtenTotal, chunk, &writtenNow, nullptr) ||
                    writtenNow == 0) {
                    break;
                }
                writtenTotal += writtenNow;
            }
            CloseHandle(pipeHandle);
            stdinDone.store(true, std::memory_order_release);
        });
    }

    bool waitFailed = false;
    if (captureOutput) {
        const auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(timeoutMs);
        for (;;) {
            // Always check timeout BEFORE draining pipes so continuous output
            // can never starve timeout enforcement.
            if (timeoutMs > 0 && std::chrono::steady_clock::now() >= deadline) {
                result.timedOut = true;
                terminateChildTree(job, pi.hProcess);
                break;
            }

            (void)drainPipeNonBlocking(stdoutRead, result.stdOutput);
            (void)drainPipeNonBlocking(stderrRead, result.stdError);

            DWORD waitRes = WaitForSingleObject(pi.hProcess, 10);
            if (waitRes == WAIT_OBJECT_0) {
                // Non-blocking final drain: never hangs if a detached child held pipe handles.
                while (drainPipeNonBlocking(stdoutRead, result.stdOutput) ||
                       drainPipeNonBlocking(stderrRead, result.stdError)) {
                }
                break;
            }
            if (waitRes == WAIT_FAILED) {
                waitFailed = true;
                result.error = "WaitForSingleObject failed: " + formatWin32Error(GetLastError());
                terminateChildTree(job, pi.hProcess);
                break;
            }
        }
    } else {
        DWORD waitTime = (timeoutMs > 0) ? timeoutMs : INFINITE;
        DWORD waitRes = WaitForSingleObject(pi.hProcess, waitTime);
        if (waitRes == WAIT_TIMEOUT) {
            result.timedOut = true;
            terminateChildTree(job, pi.hProcess);
        } else if (waitRes == WAIT_FAILED) {
            waitFailed = true;
            result.error = "WaitForSingleObject failed: " + formatWin32Error(GetLastError());
            terminateChildTree(job, pi.hProcess);
        }
    }

    closeHandleSafe(stdoutRead);
    closeHandleSafe(stderrRead);

    if (stdinWriter.joinable()) {
        if (!stdinDone.load(std::memory_order_acquire)) {
            // Cancel any blocked WriteFile if a grandchild inherited stdinRead
            // (for example when Job Object assignment was unavailable).
            CancelSynchronousIo(static_cast<HANDLE>(stdinWriter.native_handle()));
        }
        stdinWriter.join();
    }

    result.output = result.stdOutput;
    if (!result.stdError.empty()) {
        result.output += result.stdError;
    }

    if (!waitFailed && !result.timedOut) {
        DWORD exitCode = 0;
        if (!GetExitCodeProcess(pi.hProcess, &exitCode)) {
            result.error = "GetExitCodeProcess failed: " + formatWin32Error(GetLastError());
        } else {
            result.exitCode = static_cast<std::uint32_t>(exitCode);
            result.completed = true;
        }
    }

    closeHandleSafe(pi.hThread);
    closeHandleSafe(pi.hProcess);
    closeHandleSafe(job);
    return result;
#endif
}

ProcessResult linkNativeExecutable(const ToolchainPaths& toolchain,
                                   const fs::path& objectFile,
                                   const fs::path& outputExe) {
    std::vector<std::wstring> args;
    args.push_back(L"/NOLOGO");
    args.push_back(L"/SUBSYSTEM:CONSOLE");
    args.push_back(L"/MACHINE:X64");
    args.push_back(L"/OUT:" + outputExe.wstring());
    for (const auto& dir : toolchain.libDirs) {
        args.push_back(L"/LIBPATH:" + dir.wstring());
    }
    args.push_back(objectFile.wstring());
    args.push_back(L"libcmt.lib");
    args.push_back(L"libvcruntime.lib");
    args.push_back(L"libucrt.lib");
    args.push_back(L"kernel32.lib");

    return runProcess(toolchain.linker, args, true, 60000);
}

bool pathsReferToSameFile(const fs::path& a, const fs::path& b, std::string& errorOut) {
    errorOut.clear();
    std::error_code ecA;
    std::error_code ecB;
    const bool existsA = fs::exists(a, ecA);
    if (ecA) {
        errorOut = "failed to inspect path '" + pathToUtf8(a) + "': " + ecA.message();
        return false;
    }
    const bool existsB = fs::exists(b, ecB);
    if (ecB) {
        errorOut = "failed to inspect path '" + pathToUtf8(b) + "': " + ecB.message();
        return false;
    }
    if (existsA && existsB) {
        std::error_code eqEc;
        bool eq = fs::equivalent(a, b, eqEc);
        if (eqEc) {
            errorOut = "failed to compare paths '" + pathToUtf8(a) + "' and '" +
                       pathToUtf8(b) + "': " + eqEc.message();
            return false;
        }
        return eq;
    }
#ifdef _WIN32
    auto na = normalizeWindowsPathForComparison(a, errorOut);
    if (!na) return false;
    auto nb = normalizeWindowsPathForComparison(b, errorOut);
    if (!nb) return false;
    return *na == *nb;
#else
    std::error_code ec;
    fs::path na = fs::weakly_canonical(a, ec);
    if (ec) na = a.lexically_normal();
    ec.clear();
    fs::path nb = fs::weakly_canonical(b, ec);
    if (ec) nb = b.lexically_normal();
    return na == nb;
#endif
}

}  // namespace yurion
