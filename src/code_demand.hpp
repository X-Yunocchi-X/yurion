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

using ControlId = std::size_t;
using LoopId = std::size_t;

enum class ControlKind { Entry, TrueArm, FalseArm, Join, LoopTest, LoopBody, Unreachable };
enum class StepKind { Eager, Check, Branch, Loop, Return };

// Ordered within a control block. Index refers to a node, obligation, true arm,
// loop or return path respectively. Only Branch has an alternative arm.
struct ControlStep {
    StepKind kind;
    std::size_t index;
    std::optional<ControlId> alternative;
    // Required on reaching this position, independently of subsequent data uses.
    bool requiredOnReach = false;
    const IfStmt* branch = nullptr; // Null for expression-level short circuit.
};

struct ControlRecord {
    ControlKind kind;
    RegionId region;
    std::optional<ControlId> parent;
    std::optional<ComputationId> condition;
    std::optional<LoopId> loop;
    std::vector<ControlStep> steps;
    // Structural order does not itself demand the preceding branch or loop.
    std::optional<ControlId> next;
    std::vector<ControlId> predecessors;
};

enum class IterationRelation { Same, InitialEntry, PreviousIteration, ZeroIterations, FinalIteration };

struct ConditionalInput {
    ComputationId value;
    ControlId control;
    IterationRelation relation = IterationRelation::Same;
};

struct ReturnPath {
    ControlId control;
    std::optional<ComputationId> value;
    const ReturnStmt* statement;
};

// Never form end + 1 in the source integer type.
enum class LoopKind { Condition, HalfOpen, Inclusive, Infinite };

struct LoopCarriedValue {
    SymbolId symbol;
    ComputationId entry;
    ComputationId header;
    std::optional<ComputationId> backedge;
    ComputationId output;
};

enum class LoopSchedule { Skip, Control, Fold, Select };

struct LoopPlan {
    LoopSchedule schedule = LoopSchedule::Skip;
    // Indices into carried, starting at the demanded output. Each link
    // crosses exactly one PreviousIteration edge.
    std::vector<std::size_t> history;
    std::optional<ComputationId> testHeader;
    std::optional<ComputationId> update;
    std::optional<ComputationId> resetIndex;
    std::optional<ComputationId> resetValue;
};

struct LoopRecord {
    LoopKind kind;
    const Stmt* statement;
    ControlId entry;
    ControlId test;
    ControlId body;
    std::optional<ControlId> backedge;
    std::optional<ControlId> normalExit;
    std::optional<ControlId> bypass; // Only if this instance has no output demand.
    std::optional<ComputationId> condition;
    std::optional<ComputationId> start;
    std::optional<ComputationId> end;
    std::optional<ComputationId> index;
    std::vector<LoopCarriedValue> carried;
    LoopPlan plan;
};

enum class ComputationKind {
    Parameter, Constant, OrdinaryInput, Unary, Binary, Binding, Call, CodeBlock, In, Clamp,
    Merge, LogicalAnd, LogicalOr, Comparison, LoopHeader, LoopExit, LoopIndex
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
    // Potential checks only. The entered region's steps govern order and guards.
    std::vector<ObligationId> requiredObligations;
    ControlId control = 0;
    std::vector<ConditionalInput> alternatives;
    std::optional<LoopId> loop;
    std::optional<BinaryOp> comparison;
    std::optional<ComputationId> selector;
    // Facts apply at this prefix of control.steps, in this region/iteration only.
    std::size_t position = 0;
    std::optional<SafetyResult> localSafety;
};

struct CodeCall {
    std::size_t calleeIndex;
    // Positional mapping only. Arguments are not unconditional data edges.
    std::vector<ComputationId> arguments;
    // Interpret the shared body in this call's context, including its guarded uses.
    std::unordered_map<ComputationId, ComputationId> actualForParameter;
    // Ordered at construction of this expression, before any parameter demand.
    std::vector<ComputationId> eagerInputs;
    // Instantiate these guarded proofs through this call's actualForParameter map.
    std::vector<ObligationId> postconditions;
};

struct CodeProofSite {
    ControlId control;
    std::size_t offset;
    // Return version, call instance or predicate (including its guarded inputs).
    std::optional<ComputationId> computation;
    FactOriginMask origins;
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
    ControlId control = 0;
    std::size_t position = 0;
    std::vector<CodeProofSite> sites;
};

enum class RegionKind { Ordinary, CodeFunction, CodeBlock, DeferredInitializer };

struct ComputationRegion {
    RegionKind kind;
    const FunctionDecl* function;
    std::optional<RegionId> parent;
    std::optional<ComputationId> result; // Straight-line convenience, not a root list.
    std::vector<ObligationId> obligations;
    ControlId entry = 0;
    std::vector<ReturnPath> returns;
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
    std::vector<bool> controls;
    std::vector<bool> loops;
};

struct CodeDemandGraph {
    std::vector<ComputationNode> nodes;
    std::vector<ControlRecord> controls;
    std::vector<LoopRecord> loops;
    bool checkTrust = false;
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

enum class CodeVerification { NotChecked, Pending, Failed, Verified };
enum class CodeLowering { Unsupported, Supported };

struct CodeDemandResult {
    CodeDemandStatus status;
    std::optional<CodeDemandGraph> graph;
    std::string diagnostic;
    std::size_t offset = 0;
    CodeVerification verification = CodeVerification::NotChecked;
    CodeLowering lowering = CodeLowering::Unsupported;
};

// Structural inspection only. No Fact Analysis or proof approval is implied.
CodeDemandResult buildCodeDemandStructure(const ParseResult& parsed, const SemaResult& sema,
                                          CodeDemandOptions options = {});

// Borrows AST pointers from parsed. Complete describes demand only, not proof validity.
CodeDemandResult analyzeCodeDemand(const ParseResult& parsed, const SemaResult& sema,
                                   const FactAnalysisResult& facts,
                                   CodeDemandOptions options = {});

}  // namespace yurion
