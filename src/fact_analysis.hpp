#pragma once

#include "abstract_value.hpp"
#include "parser.hpp"
#include "sema.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace yurion {

enum class ArithmeticMode {
    CheckedFixedWidth,
    ExactMath,
};

// Lightweight conservative bitmask tracking where a fact originated.
// Once `Trusted` (from `trustme`) enters a derivation, it is preserved across
// assignments, arithmetic, joins, and interprocedural propagation.
using FactOriginMask = std::uint32_t;

namespace FactOrigin {
constexpr FactOriginMask None     = 0;
constexpr FactOriginMask Type     = 1U << 0;
constexpr FactOriginMask Constant = 1U << 1;
constexpr FactOriginMask Derived  = 1U << 2;
constexpr FactOriginMask Branch   = 1U << 3;
constexpr FactOriginMask Requires = 1U << 4;
constexpr FactOriginMask Ensures  = 1U << 5;
constexpr FactOriginMask Assert   = 1U << 6;
constexpr FactOriginMask Trusted  = 1U << 7;
// A delayed computation must complete before its result can be used.
constexpr FactOriginMask Conditional = 1U << 8;
}  // namespace FactOrigin

struct TrackedValue {
    AbstractValue value;
    FactOriginMask origins = FactOrigin::None;

    bool operator==(const TrackedValue& other) const = default;
};

enum class FactDiagnosticKind {
    Error,
    Warning,
    Note,
};

struct FactDiagnostic {
    FactDiagnosticKind kind = FactDiagnosticKind::Note;
    std::string message;
    std::size_t offset = 0;
};

enum class ObligationKind {
    RequiresCheck,
    EnsuresCheck,
    ProveCheck,
    AssertCheck,
    TrustmeCheck,
};

enum class ObligationStatus {
    Proven,           // Predicate only. Does not discharge computation dependencies.
    RuntimeRequired,  // Unknown for `assert`; runtime check must be preserved.
    AlwaysFails,      // Disproven for `assert`; guaranteed runtime panic.
    TrustUnchecked,   // Non-contradicted `trustme`; omitted normally, checked in --check-trust.
    Failed,           // Compile-time verification failure.
};

struct VerificationObligation {
    ObligationKind kind = ObligationKind::ProveCheck;
    ObligationStatus status = ObligationStatus::Failed;
    const Expr* predicate = nullptr;
    const Stmt* stmt = nullptr;
    const CallExpr* call = nullptr;
    const FunctionDecl* fn = nullptr;
    FactOriginMask dependencyOrigins = FactOrigin::None;
    std::size_t offset = 0;
};

// Flow-sensitive abstract state mapping Sema SymbolIds to TrackedValues.
class AbstractState {
public:
    static AbstractState reachable();
    static AbstractState unreachable();

    bool isReachable() const { return reachable_; }
    void setUnreachable();

    // Returns Bottom if unreachable, stored fact if present, or conservative Top for `type`.
    AbstractValue get(SymbolId id, Type type) const;
    TrackedValue getTracked(SymbolId id, Type type) const;
    FactOriginMask getOrigins(SymbolId id, Type type) const;

    // Replaces any previous fact for `id`. Setting a Bottom value marks the state unreachable.
    void set(SymbolId id, AbstractValue value, FactOriginMask origins = FactOrigin::Derived);
    void setTracked(SymbolId id, TrackedValue tracked);

    // Intersects `value` with the existing fact for `id`, merging `addedOrigins`.
    void refine(SymbolId id,
                Type type,
                const AbstractValue& constraint,
                FactOriginMask addedOrigins = FactOrigin::Branch);

    // Removes a binding (reverts it to conservative Top).
    void clear(SymbolId id);

    bool hasBinding(SymbolId id) const;

    static AbstractValue topForType(Type type);
    static AbstractValue bottomForType(Type type);

    static AbstractState join(const AbstractState& a, const AbstractState& b);
    static AbstractState meet(const AbstractState& a, const AbstractState& b);
    static AbstractState widen(const AbstractState& prev, const AbstractState& next);
    static AbstractState narrow(const AbstractState& prev, const AbstractState& next);

    // Partial order: returns true iff `b` is subsumed by `a` (b <= a in both value and origins).
    static bool subsumes(const AbstractState& a, const AbstractState& b);
    static bool equals(const AbstractState& a, const AbstractState& b);

    bool subsumes(const AbstractState& other) const { return subsumes(*this, other); }
    bool operator==(const AbstractState& other) const { return equals(*this, other); }

private:
    explicit AbstractState(bool isReachable) : reachable_(isReachable) {}

    bool reachable_ = true;
    std::unordered_map<SymbolId, TrackedValue> bindings_;
};

// Independent output of flow-sensitive Fact Analysis and Contract Verification.
// Borrows non-owning AST node pointers from ParseResult; callers must keep
// ParseResult and SemaResult alive while reading these side tables.
struct FactAnalysisResult {
    // Set only after the demand-aware pass finishes. AST storage must remain alive.
    const FunctionDecl* analyzedFunctions = nullptr;
    std::size_t analyzedFunctionCount = 0;
    std::size_t recordedObligations = 0;
    std::unordered_map<const FunctionDecl*, bool> normalFallthrough;
    std::vector<FactDiagnostic> diagnostics;
    std::vector<VerificationObligation> obligations;

    std::unordered_map<const Expr*, AbstractValue> exprValues;
    std::unordered_map<const Expr*, FactOriginMask> exprOrigins;
    std::unordered_map<const Expr*, SafetyResult> exprSafety;
    std::unordered_map<const Expr*, CheckedIntResult> checkedExprResults;

    std::unordered_map<const Stmt*, SafetyResult> stmtSafety;
    std::unordered_map<const Stmt*, bool> stmtReachable;
    std::unordered_set<const CallExpr*> unreachableCalls;

    std::unordered_map<const FunctionDecl*, AbstractValue> functionReturnValues;
    std::unordered_map<const FunctionDecl*, bool> ensuresVerified;
    std::unordered_map<const FunctionDecl*, FactOriginMask> functionEnsuresOrigins;

    bool hasErrors() const;
};

struct LoopAnalysisBudget {
    std::size_t plainIterations = 4;
    std::size_t maxWidenIterations = 16;
    std::size_t maxNarrowIterations = 2;
};

// Runs flow-sensitive fact analysis and modular contract verification on a
// successfully parsed and type-checked program.
FactAnalysisResult analyzeFacts(const ParseResult& parseResult,
                                const SemaResult& semaResult,
                                LoopAnalysisBudget budget = {});

}  // namespace yurion
