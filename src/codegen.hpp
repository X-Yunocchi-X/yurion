#pragma once

#include "fact_analysis.hpp"

#include <llvm/IR/Module.h>

#include <memory>
#include <string>
#include <string_view>
#include <vector>

namespace yurion {

struct CodeDemandResult;

enum class PanicMode {
    Trap,
    Report,
};

struct CodegenOptions {
    bool checkTrust = false;
    PanicMode panicMode = PanicMode::Trap;
    std::string_view sourceName;
    std::string_view sourceText;
};

struct CodegenDiagnostic {
    std::string message;
    std::size_t offset = 0;
};

struct CodegenResult {
    std::unique_ptr<llvm::Module> module;
    std::vector<CodegenDiagnostic> diagnostics;

    bool ok() const { return module && diagnostics.empty(); }
};

// All inputs must describe the same program. The context must outlive the module.
// When `precomputedDemand` is provided, it must originate from the same AST,
// Sema, FactAnalysis, and checkTrust configuration.
CodegenResult generateIR(const ParseResult& parsed,
                         const SemaResult& sema,
                         const FactAnalysisResult& facts,
                         llvm::LLVMContext& context,
                         CodegenOptions options = {},
                         const CodeDemandResult* precomputedDemand = nullptr);

}  // namespace yurion
