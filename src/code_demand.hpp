#pragma once

#include "fact_analysis.hpp"

#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

namespace yurion {

using ComputationId = std::size_t;
using RegionId = std::size_t;
using ObligationId = std::size_t;

enum class ComputationKind {
    Parameter, Constant, OrdinaryInput, Unary, Binary, Binding, Call, CodeBlock, In, Clamp
};

struct ComputationNode {
    ComputationKind kind;
    Type type;
    RegionId region;
    std::vector<ComputationId> inputs;
    const Expr* expr = nullptr;
    const Stmt* stmt = nullptr;
    std::optional<SymbolId> symbol;
    std::optional<RegionId> nestedRegion;
    // Direct runtime obligations of the region entered by a call or block.
    // Not a proof that this calculation is safe.
    std::vector<ObligationId> requiredObligations;
};

struct CodeCall {
    std::size_t calleeIndex;
    // Positional mapping only. Arguments are not unconditional data edges.
    std::vector<ComputationId> arguments;
};

struct CodeObligation {
    ObligationKind kind;
    RegionId region;
    const Expr* predicate;
    const Stmt* statement = nullptr;
    const CallExpr* call = nullptr;
    std::optional<ComputationId> predicateNode;
    // Imported for inspection only. Missing evidence must never authorize elision.
    std::optional<ObligationStatus> reportedStatus;
};

enum class RegionKind { Ordinary, CodeFunction, CodeBlock, DeferredInitializer };

struct ComputationRegion {
    RegionKind kind;
    const FunctionDecl* function;
    std::optional<RegionId> parent;
    std::optional<ComputationId> result;
    std::vector<ComputationId> eagerRoots;
    std::vector<ObligationId> obligations;
};

struct CodeFunctionDemand {
    RegionId region;
    std::vector<ComputationId> parameters;
    // Potential demand if the result is requested, never a call-by-value instruction.
    std::vector<bool> mayDemandParameter;
};

// Membership denotes a possible requirement, not an execution order or a proof of reachability.
struct DemandSet {
    std::vector<bool> nodes;
    std::vector<bool> regions;
    std::vector<bool> runtimeObligations;
};

struct CodeDemandGraph {
    std::vector<ComputationNode> nodes;
    std::vector<ComputationRegion> regions;
    std::vector<CodeObligation> obligations;
    std::unordered_map<ComputationId, CodeCall> calls;
    std::unordered_map<std::size_t, CodeFunctionDemand> functions;
    std::unordered_map<const Expr*, ComputationId> expressions;
    std::unordered_map<SymbolId, std::vector<ComputationId>> versions;

    DemandSet ifRequested;
    // Rooted at ordinary execution boundaries, not whole-program entry analysis.
    DemandSet demanded;
};

struct CodeDemandOptions {
    bool checkTrust = false;
};

enum class CodeDemandStatus { Complete, Incomplete, Error };

struct CodeDemandResult {
    CodeDemandStatus status;
    std::optional<CodeDemandGraph> graph;
    std::string diagnostic;
    std::size_t offset = 0;
};

// Borrows AST pointers from parsed. Complete describes demand only, not proof validity.
CodeDemandResult analyzeCodeDemand(const ParseResult& parsed, const SemaResult& sema,
                                   const FactAnalysisResult& facts,
                                   CodeDemandOptions options = {});

}  // namespace yurion
