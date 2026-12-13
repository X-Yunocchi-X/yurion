#pragma once

#include "abstract_value.hpp"
#include "parser.hpp"
#include "sema.hpp"

#include <cstddef>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

namespace yurion {

enum class ArithmeticMode {
    CheckedFixedWidth,
    ExactMath,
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

// Flow-sensitive abstract state mapping Sema SymbolIds to AbstractValues.
class AbstractState {
public:
    static AbstractState reachable();
    static AbstractState unreachable();

    bool isReachable() const { return reachable_; }
    void setUnreachable();

    // Returns Bottom if unreachable, stored fact if present, or conservative Top for `type`.
    AbstractValue get(SymbolId id, Type type) const;

    // Replaces any previous fact for `id`. Setting a Bottom value marks the state unreachable.
    void set(SymbolId id, AbstractValue value);

    // Intersects `value` with the existing fact for `id`. If empty, marks the state unreachable.
    void refine(SymbolId id, Type type, const AbstractValue& constraint);

    // Removes a binding (reverts it to conservative Top).
    void clear(SymbolId id);

    bool hasBinding(SymbolId id) const;

    static AbstractValue topForType(Type type);
    static AbstractValue bottomForType(Type type);

    static AbstractState join(const AbstractState& a, const AbstractState& b);
    static AbstractState meet(const AbstractState& a, const AbstractState& b);

private:
    explicit AbstractState(bool isReachable) : reachable_(isReachable) {}

    bool reachable_ = true;
    std::unordered_map<SymbolId, AbstractValue> bindings_;
};

// Independent output of flow-sensitive Fact Analysis.
// Borrows non-owning AST node pointers from ParseResult; callers must keep
// ParseResult and SemaResult alive while reading these side tables.
struct FactAnalysisResult {
    std::vector<FactDiagnostic> diagnostics;

    std::unordered_map<const Expr*, AbstractValue> exprValues;
    std::unordered_map<const Expr*, SafetyResult> exprSafety;
    std::unordered_map<const Expr*, CheckedIntResult> checkedExprResults;

    std::unordered_map<const Stmt*, SafetyResult> stmtSafety;
    std::unordered_map<const Stmt*, bool> stmtReachable;

    std::unordered_map<const FunctionDecl*, AbstractValue> functionReturnValues;

    bool hasErrors() const;
};

// Runs flow-sensitive fact analysis on a successfully parsed and type-checked program.
FactAnalysisResult analyzeFacts(const ParseResult& parseResult, const SemaResult& semaResult);

}  // namespace yurion
