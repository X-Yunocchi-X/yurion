#pragma once

#include "fact_analysis.hpp"

#include <llvm/IR/Module.h>

#include <memory>
#include <string>
#include <vector>

namespace yurion {

struct CodegenOptions {
    bool checkTrust = false;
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
CodegenResult generateIR(const ParseResult& parsed,
                         const SemaResult& sema,
                         const FactAnalysisResult& facts,
                         llvm::LLVMContext& context,
                         CodegenOptions options = {});

}  // namespace yurion
