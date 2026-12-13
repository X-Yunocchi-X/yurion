#include "compiler.hpp"

#include "code_demand.hpp"
#include "codegen.hpp"
#include "diagnostics.hpp"
#include "fact_analysis.hpp"
#include "lexer.hpp"
#include "parser.hpp"
#include "sema.hpp"
#include "toolchain.hpp"

#include <llvm/Analysis/CGSCCPassManager.h>
#include <llvm/Analysis/LoopAnalysisManager.h>
#include <llvm/IR/LegacyPassManager.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/PassManager.h>
#include <llvm/IR/Verifier.h>
#include <llvm/MC/TargetRegistry.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Support/CodeGen.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/TargetSelect.h>
#include <llvm/Support/raw_ostream.h>
#include <llvm/Target/TargetMachine.h>
#include <llvm/Target/TargetOptions.h>
#include <llvm/TargetParser/Host.h>
#include <llvm/TargetParser/Triple.h>

#include <algorithm>
#include <fstream>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <system_error>
#include <vector>

namespace yurion {
namespace {

namespace fs = std::filesystem;

CompilerResult makeError(ErrorCategory category,
                         std::string message,
                         std::string detail = {},
                         std::uint32_t exitCode = 1) {
    CompilerResult result;
    result.ok = false;
    result.errorCategory = category;
    result.message = std::move(message);
    result.detail = std::move(detail);
    result.exitCode = exitCode;
    return result;
}

bool readSourceFile(const fs::path& path, std::string& contentOut, std::string& errorOut) {
    std::error_code ec;
    if (!fs::exists(path, ec)) {
        errorOut = "input file does not exist: " + pathToUtf8(path);
        return false;
    }
    if (fs::is_directory(path, ec)) {
        errorOut = "input path is a directory, not a source file: " + pathToUtf8(path);
        return false;
    }
    std::ifstream file(path, std::ios::binary);
    if (!file) {
        errorOut = "failed to open input file: " + pathToUtf8(path);
        return false;
    }
    std::ostringstream buffer;
    buffer << file.rdbuf();
    if (!file && !file.eof()) {
        errorOut = "failed to read input file: " + pathToUtf8(path);
        return false;
    }
    contentOut = buffer.str();
    return true;
}

enum class MainEntryState {
    Missing,
    Valid,
    Invalid,
};

struct MainEntryCheck {
    MainEntryState state = MainEntryState::Missing;
    std::string reason;
    std::optional<std::size_t> offset;
};

MainEntryCheck inspectMainEntry(const ParseResult& parsed, const SemaResult& sema) {
    for (const auto& fn : parsed.program.functions) {
        if (fn.name != "main") continue;
        const auto idxIt = sema.functionIndices.find(&fn);
        if (idxIt == sema.functionIndices.end()) {
            return {MainEntryState::Invalid,
                    "internal error: missing semantic record for 'main'", fn.offset};
        }
        const auto& info = sema.functions[idxIt->second];
        if (info.isCode) {
            return {MainEntryState::Invalid,
                    "'main' must be an ordinary function, not a 'code func'", fn.offset};
        }
        if (!info.paramTypes.empty()) {
            return {MainEntryState::Invalid, "'main' must not take any parameters", fn.offset};
        }
        if (info.returnType != Type::I32) {
            return {MainEntryState::Invalid,
                    "'main' must return 'i32', found '" + std::string(typeName(info.returnType)) + "'",
                    fn.returnTypeOffset};
        }
        for (const auto& clause : fn.contracts) {
            if (clause.kind == ContractClauseKind::Requires) {
                return {MainEntryState::Invalid,
                        "'main' must not declare 'requires' clauses", clause.offset};
            }
        }
        return {MainEntryState::Valid, {}, fn.offset};
    }
    return {MainEntryState::Missing, "executable requires a 'main() i32' entry function", std::nullopt};
}

void initializeX86BackendOnce() {
    static std::once_flag flag;
    std::call_once(flag, []() {
        LLVMInitializeX86TargetInfo();
        LLVMInitializeX86Target();
        LLVMInitializeX86TargetMC();
        LLVMInitializeX86AsmPrinter();
        LLVMInitializeX86AsmParser();
    });
}

struct TargetConfig {
    llvm::Triple triple;
    std::string cpu;
    std::string features;
    std::unique_ptr<llvm::TargetMachine> targetMachine;
};

llvm::CodeGenOptLevel toCodeGenOptLevel(OptLevel level) {
    switch (level) {
        case OptLevel::O0: return llvm::CodeGenOptLevel::None;
        case OptLevel::O1: return llvm::CodeGenOptLevel::Less;
        case OptLevel::O2: return llvm::CodeGenOptLevel::Default;
        case OptLevel::O3: return llvm::CodeGenOptLevel::Aggressive;
    }
    return llvm::CodeGenOptLevel::None;
}

llvm::OptimizationLevel toPassOptLevel(OptLevel level) {
    switch (level) {
        case OptLevel::O0: return llvm::OptimizationLevel::O0;
        case OptLevel::O1: return llvm::OptimizationLevel::O1;
        case OptLevel::O2: return llvm::OptimizationLevel::O2;
        case OptLevel::O3: return llvm::OptimizationLevel::O3;
    }
    return llvm::OptimizationLevel::O0;
}

std::string buildHostFeatureString() {
    const auto featureMap = llvm::sys::getHostCPUFeatures();
    if (featureMap.empty()) return {};

    std::vector<std::pair<std::string, bool>> entries;
    entries.reserve(featureMap.size());
    for (const auto& kv : featureMap) {
        entries.emplace_back(kv.first().str(), kv.second);
    }
    std::sort(entries.begin(), entries.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });

    std::string result;
    for (std::size_t i = 0; i < entries.size(); ++i) {
        if (i > 0) result.push_back(',');
        result.push_back(entries[i].second ? '+' : '-');
        result += entries[i].first;
    }
    return result;
}

bool createTargetConfig(const CompilerOptions& options,
                        TargetConfig& configOut,
                        std::string& errorOut) {
    initializeX86BackendOnce();

    llvm::Triple triple(llvm::sys::getDefaultTargetTriple());
    if (triple.getArch() != llvm::Triple::x86_64 || !triple.isOSWindows()) {
        errorOut = "unsupported host target '" + triple.str() +
                   "'; this release supports Windows x86-64 only";
        return false;
    }

    std::string lookupError;
    const llvm::Target* target = llvm::TargetRegistry::lookupTarget(triple, lookupError);
    if (!target) {
        errorOut = "LLVM target lookup failed for '" + triple.str() + "': " + lookupError;
        return false;
    }

    std::string cpu;
    std::string features;
    if (options.cpuMode == CpuMode::Generic) {
        cpu = "x86-64";
        features = "";
    } else {
        llvm::StringRef hostCpu = llvm::sys::getHostCPUName();
        cpu = (!hostCpu.empty() && hostCpu != "generic") ? hostCpu.str() : "x86-64";
        features = buildHostFeatureString();
    }

    llvm::TargetOptions targetOptions;
    std::unique_ptr<llvm::TargetMachine> tm(target->createTargetMachine(
        triple,
        cpu,
        features,
        targetOptions,
        std::nullopt,
        std::nullopt,
        toCodeGenOptLevel(options.optLevel)));
    if (!tm) {
        errorOut = "failed to create LLVM TargetMachine for '" + triple.str() +
                   "' (cpu='" + cpu + "')";
        return false;
    }

    configOut.triple = std::move(triple);
    configOut.cpu = std::move(cpu);
    configOut.features = std::move(features);
    configOut.targetMachine = std::move(tm);
    return true;
}

void applyTargetAttributes(llvm::Module& module, const TargetConfig& target) {
    module.setTargetTriple(target.triple);
    module.setDataLayout(target.targetMachine->createDataLayout());

    for (auto& fn : module) {
        if (fn.isDeclaration()) continue;
        fn.addFnAttr("target-cpu", target.cpu);
        if (!target.features.empty()) {
            fn.addFnAttr("target-features", target.features);
        }
    }
}

bool verifyLlvmModule(llvm::Module& module, std::string& errorOut) {
    std::string buffer;
    llvm::raw_string_ostream os(buffer);
    if (llvm::verifyModule(module, &os)) {
        os.flush();
        errorOut = buffer.empty() ? "LLVM module verification failed" : buffer;
        return false;
    }
    return true;
}

bool optimizeModule(llvm::Module& module,
                    const TargetConfig& target,
                    OptLevel optLevel,
                    std::string& errorOut) {
    if (!verifyLlvmModule(module, errorOut)) {
        errorOut = "pre-optimization verification failed: " + errorOut;
        return false;
    }

    if (optLevel != OptLevel::O0) {
        llvm::LoopAnalysisManager lam;
        llvm::FunctionAnalysisManager fam;
        llvm::CGSCCAnalysisManager cgam;
        llvm::ModuleAnalysisManager mam;

        llvm::PassBuilder pb(target.targetMachine.get());
        pb.registerModuleAnalyses(mam);
        pb.registerCGSCCAnalyses(cgam);
        pb.registerFunctionAnalyses(fam);
        pb.registerLoopAnalyses(lam);
        pb.crossRegisterProxies(lam, fam, cgam, mam);

        llvm::ModulePassManager mpm = pb.buildPerModuleDefaultPipeline(toPassOptLevel(optLevel));
        mpm.run(module, mam);
    }

    if (!verifyLlvmModule(module, errorOut)) {
        errorOut = "post-optimization verification failed: " + errorOut;
        return false;
    }
    return true;
}

bool emitLlvmIrFile(const llvm::Module& module, const fs::path& outputPath, std::string& errorOut) {
    std::error_code ec;
    const std::string utf8Path = pathToUtf8(outputPath);
    llvm::raw_fd_ostream out(utf8Path, ec, llvm::sys::fs::OF_Text);
    if (ec) {
        errorOut = "failed to open output IR file '" + utf8Path + "': " + ec.message();
        return false;
    }
    module.print(out, nullptr);
    out.flush();
    if (out.has_error()) {
        errorOut = "failed while writing output IR file '" + utf8Path + "'";
        out.clear_error();
        return false;
    }
    return true;
}

bool emitMachineFile(llvm::Module& module,
                     llvm::TargetMachine& targetMachine,
                     const fs::path& outputPath,
                     llvm::CodeGenFileType fileType,
                     std::string& errorOut) {
    std::error_code ec;
    const std::string utf8Path = pathToUtf8(outputPath);
    llvm::sys::fs::OpenFlags flags = (fileType == llvm::CodeGenFileType::AssemblyFile)
                                         ? llvm::sys::fs::OF_Text
                                         : llvm::sys::fs::OF_None;
    llvm::raw_fd_ostream out(utf8Path, ec, flags);
    if (ec) {
        errorOut = "failed to open output file '" + utf8Path + "': " + ec.message();
        return false;
    }

    llvm::legacy::PassManager pm;
    if (targetMachine.addPassesToEmitFile(pm, out, nullptr, fileType)) {
        errorOut = "LLVM TargetMachine cannot emit requested file type for this target";
        return false;
    }

    pm.run(module);
    out.flush();
    if (out.has_error()) {
        errorOut = "failed while writing output file '" + utf8Path + "'";
        out.clear_error();
        return false;
    }
    return true;
}

}  // namespace

const char* errorCategoryName(ErrorCategory category) {
    switch (category) {
        case ErrorCategory::None: return "none";
        case ErrorCategory::CliArgument: return "cli error";
        case ErrorCategory::FileRead: return "file error";
        case ErrorCategory::Lex: return "lex error";
        case ErrorCategory::Parse: return "parse error";
        case ErrorCategory::Sema: return "sema error";
        case ErrorCategory::Verification: return "verification error";
        case ErrorCategory::UnsupportedLowering: return "lowering error";
        case ErrorCategory::LlvmVerifier: return "llvm verifier error";
        case ErrorCategory::CodeEmit: return "codegen error";
        case ErrorCategory::Linker: return "linker error";
        case ErrorCategory::Execution: return "execution error";
    }
    return "error";
}

fs::path defaultOutputPath(const fs::path& inputPath, CommandMode mode) {
    fs::path stem = inputPath.stem();
    if (stem.empty()) stem = "a";
    std::wstring base = stem.wstring();
    switch (mode) {
        case CommandMode::BuildExecutable: return fs::path(base + L".exe");
        case CommandMode::EmitIR: return fs::path(base + L".ll");
        case CommandMode::EmitAsm: return fs::path(base + L".s");
        case CommandMode::EmitObject: return fs::path(base + L".obj");
        case CommandMode::Run:
        case CommandMode::Check: return {};
    }
    return {};
}

CompilerResult executeCompiler(const CompilerOptions& options) {
    const std::string displayInputPath = pathToUtf8(options.inputPath);

    // 1. Read source file.
    std::string source;
    std::string ioError;
    if (!readSourceFile(options.inputPath, source, ioError)) {
        return makeError(ErrorCategory::FileRead, ioError);
    }

    // Check output path does not overwrite input source file for file-producing modes.
    fs::path resolvedOutput;
    const bool writesUserOutput = (options.mode == CommandMode::BuildExecutable ||
                                   options.mode == CommandMode::EmitIR ||
                                   options.mode == CommandMode::EmitAsm ||
                                   options.mode == CommandMode::EmitObject);
    if (writesUserOutput) {
        resolvedOutput = options.outputPath.has_value()
                             ? *options.outputPath
                             : defaultOutputPath(options.inputPath, options.mode);
        std::string aliasError;
        const bool same = pathsReferToSameFile(options.inputPath, resolvedOutput, aliasError);
        if (!aliasError.empty()) {
            return makeError(ErrorCategory::CliArgument,
                             "cannot verify that output path differs from input file: " + aliasError);
        }
        if (same) {
            return makeError(ErrorCategory::CliArgument,
                             "output path must not overwrite the input source file: '" +
                                 pathToUtf8(resolvedOutput) + "'");
        }
    }

    // 2. Lexer.
    LexResult lexed = lex(source);
    if (!lexed.errors.empty()) {
        std::ostringstream oss;
        for (std::size_t i = 0; i < lexed.errors.size(); ++i) {
            if (i > 0) oss << "\n\n";
            oss << formatSourceDiagnostic(displayInputPath, source,
                                          lexed.errors[i].offset, lexed.errors[i].message);
        }
        return makeError(ErrorCategory::Lex, oss.str());
    }

    // 3. Parser.
    ParseResult parsed = parse(lexed);
    if (!parsed.ok()) {
        return makeError(ErrorCategory::Parse,
                         formatSourceDiagnostic(displayInputPath, source,
                                                parsed.error->offset, parsed.error->message));
    }

    // 4. Semantic analysis.
    SemaResult sema = analyze(parsed);
    if (!sema.ok()) {
        std::ostringstream oss;
        for (std::size_t i = 0; i < sema.errors.size(); ++i) {
            if (i > 0) oss << "\n\n";
            oss << formatSourceDiagnostic(displayInputPath, source,
                                          sema.errors[i].offset, sema.errors[i].message);
        }
        return makeError(ErrorCategory::Sema, oss.str());
    }

    // 5. Fact analysis & static verification.
    FactAnalysisResult facts = analyzeFacts(parsed, sema);
    {
        std::ostringstream errs;
        bool hasFactError = false;
        for (const auto& diag : facts.diagnostics) {
            if (diag.kind == FactDiagnosticKind::Error) {
                if (hasFactError) errs << "\n\n";
                errs << formatSourceDiagnostic(displayInputPath, source,
                                               diag.offset, diag.message);
                hasFactError = true;
            }
        }
        if (!hasFactError) {
            for (const auto& ob : facts.obligations) {
                if (ob.status == ObligationStatus::Failed) {
                    errs << formatSourceDiagnostic(displayInputPath, source,
                                                   ob.offset, "failed verification obligation");
                    hasFactError = true;
                    break;
                }
            }
        }
        if (hasFactError) {
            return makeError(ErrorCategory::Verification, errs.str());
        }
    }

    // 6. CodeDemand analysis, verification status, and lowering support check.
    CodeDemandResult demand = analyzeCodeDemand(parsed, sema, facts, {options.checkTrust});
    if (demand.status == CodeDemandStatus::Error) {
        std::string msg = demand.diagnostic.empty() ? "code demand analysis failed" : demand.diagnostic;
        return makeError(ErrorCategory::Verification,
                         formatSourceDiagnostic(displayInputPath, source, demand.offset, msg));
    }
    if (demand.status == CodeDemandStatus::Incomplete || !demand.graph) {
        std::string msg = demand.diagnostic.empty()
                              ? "incomplete code demand structure; static verification did not complete"
                              : demand.diagnostic;
        return makeError(ErrorCategory::Verification,
                         formatSourceDiagnostic(displayInputPath, source, demand.offset, msg));
    }
    const bool hasCodeDemandRegions = !demand.graph->functions.empty();
    if (demand.verification == CodeVerification::Failed ||
        demand.verification == CodeVerification::Pending ||
        (hasCodeDemandRegions && demand.verification != CodeVerification::Verified)) {
        std::string msg = demand.diagnostic.empty()
                              ? "static verification of Code failed or remained pending"
                              : demand.diagnostic;
        return makeError(ErrorCategory::Verification,
                         formatSourceDiagnostic(displayInputPath, source, demand.offset, msg));
    }

    if (options.mode == CommandMode::Check) {
        CompilerResult result;
        result.ok = true;
        result.exitCode = 0;
        if (demand.lowering != CodeLowering::Supported) {
            result.checkLoweringUnsupported = true;
            result.message = "check passed: frontend and static verification succeeded, "
                             "but backend lowering is currently unsupported";
            result.detail = demand.diagnostic;
        } else {
            result.message = "check passed: frontend, static verification, and lowering checks succeeded";
        }
        return result;
    }

    if (demand.lowering != CodeLowering::Supported) {
        std::string msg = demand.diagnostic.empty()
                              ? "program uses constructs not supported by current backend lowering"
                              : demand.diagnostic;
        return makeError(ErrorCategory::UnsupportedLowering,
                         formatSourceDiagnostic(displayInputPath, source, demand.offset, msg));
    }

    // 7. Entry point validation.
    MainEntryCheck mainCheck = inspectMainEntry(parsed, sema);
    const bool needsExecutable =
        (options.mode == CommandMode::BuildExecutable || options.mode == CommandMode::Run);
    if (needsExecutable && mainCheck.state != MainEntryState::Valid) {
        if (mainCheck.offset.has_value()) {
            return makeError(ErrorCategory::Sema,
                             formatSourceDiagnostic(displayInputPath, source,
                                                    *mainCheck.offset, mainCheck.reason));
        }
        return makeError(ErrorCategory::Sema, mainCheck.reason);
    }

    // 8. LLVM IR generation (all CLI codegen modes uniformly use PanicMode::Report
    //    and safely reuse the verified CodeDemandResult).
    llvm::LLVMContext llvmContext;
    CodegenOptions codegenOpts;
    codegenOpts.checkTrust = options.checkTrust;
    codegenOpts.panicMode = PanicMode::Report;
    codegenOpts.sourceName = displayInputPath;
    codegenOpts.sourceText = source;

    CodegenResult codegen = generateIR(parsed, sema, facts, llvmContext, codegenOpts, &demand);
    if (!codegen.ok()) {
        std::ostringstream oss;
        for (std::size_t i = 0; i < codegen.diagnostics.size(); ++i) {
            if (i > 0) oss << "\n\n";
            oss << formatSourceDiagnostic(displayInputPath, source,
                                          codegen.diagnostics[i].offset,
                                          codegen.diagnostics[i].message);
        }
        return makeError(ErrorCategory::CodeEmit, oss.str());
    }

    // Preserve a valid ordinary `main` as external entry in all codegen modes
    // so GlobalDCE under -O2/-O3 never eliminates the program entry point.
    if (mainCheck.state == MainEntryState::Valid) {
        if (llvm::Function* mainFn = codegen.module->getFunction("main")) {
            mainFn->setLinkage(llvm::GlobalValue::ExternalLinkage);
        }
    }

    // 9. TargetMachine configuration and LLVM optimization pipeline.
    TargetConfig targetConfig;
    std::string targetError;
    if (!createTargetConfig(options, targetConfig, targetError)) {
        return makeError(ErrorCategory::CodeEmit, targetError);
    }

    applyTargetAttributes(*codegen.module, targetConfig);

    std::string verifyOrOptError;
    if (!optimizeModule(*codegen.module, targetConfig, options.optLevel, verifyOrOptError)) {
        return makeError(ErrorCategory::LlvmVerifier, verifyOrOptError);
    }

    // 10. Non-linking emissions: IR, assembly, or object file.
    if (options.mode == CommandMode::EmitIR) {
        std::string emitError;
        if (!emitLlvmIrFile(*codegen.module, resolvedOutput, emitError)) {
            return makeError(ErrorCategory::CodeEmit, emitError);
        }
        CompilerResult ok;
        ok.ok = true;
        return ok;
    }

    if (options.mode == CommandMode::EmitAsm) {
        std::string emitError;
        if (!emitMachineFile(*codegen.module, *targetConfig.targetMachine, resolvedOutput,
                             llvm::CodeGenFileType::AssemblyFile, emitError)) {
            return makeError(ErrorCategory::CodeEmit, emitError);
        }
        CompilerResult ok;
        ok.ok = true;
        return ok;
    }

    if (options.mode == CommandMode::EmitObject) {
        std::string emitError;
        if (!emitMachineFile(*codegen.module, *targetConfig.targetMachine, resolvedOutput,
                             llvm::CodeGenFileType::ObjectFile, emitError)) {
            return makeError(ErrorCategory::CodeEmit, emitError);
        }
        CompilerResult ok;
        ok.ok = true;
        return ok;
    }

    // 11. Linking and optional execution (BuildExecutable / Run).
    std::string tempError;
    auto tempDir = TempDir::create("yurion-build", tempError);
    if (!tempDir) {
        return makeError(ErrorCategory::CodeEmit, tempError);
    }

    fs::path objPath = tempDir->path() / "module.obj";
    std::string emitError;
    if (!emitMachineFile(*codegen.module, *targetConfig.targetMachine, objPath,
                         llvm::CodeGenFileType::ObjectFile, emitError)) {
        return makeError(ErrorCategory::CodeEmit, emitError);
    }

    ToolchainDiscoveryResult toolchain = discoverWindowsToolchain();
    if (!toolchain.ok()) {
        return makeError(ErrorCategory::Linker, toolchain.error);
    }

    fs::path exePath = (options.mode == CommandMode::Run)
                           ? (tempDir->path() / "program.exe")
                           : resolvedOutput;

    ProcessResult linkRes = linkNativeExecutable(*toolchain.toolchain, objPath, exePath);
    if (!linkRes.launched) {
        return makeError(ErrorCategory::Linker, linkRes.error);
    }
    if (linkRes.timedOut) {
        return makeError(ErrorCategory::Linker, "linker process timed out");
    }
    if (!linkRes.completed) {
        return makeError(ErrorCategory::Linker,
                         linkRes.error.empty() ? "failed to wait for linker process" : linkRes.error);
    }
    if (linkRes.exitCode != 0) {
        return makeError(ErrorCategory::Linker,
                         "linker exited with code " + std::to_string(linkRes.exitCode),
                         linkRes.output);
    }

    if (options.mode == CommandMode::BuildExecutable) {
        CompilerResult ok;
        ok.ok = true;
        return ok;
    }

    // 12. Run mode: execute the freshly linked native executable directly.
    ProcessResult runRes = runProcess(exePath, {}, false, 0);
    if (!runRes.launched || !runRes.completed) {
        return makeError(ErrorCategory::Execution,
                         runRes.error.empty() ? "failed to execute compiled program" : runRes.error);
    }

    CompilerResult runResult;
    runResult.ok = true;
    runResult.exitCode = runRes.exitCode;
    return runResult;
}

}  // namespace yurion
