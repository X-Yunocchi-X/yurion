#include "fact_analysis.hpp"

#include <optional>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

namespace yurion {

// ============================================================================
// AbstractState
// ============================================================================

AbstractState AbstractState::reachable() {
    return AbstractState(true);
}

AbstractState AbstractState::unreachable() {
    return AbstractState(false);
}

void AbstractState::setUnreachable() {
    reachable_ = false;
    bindings_.clear();
}

AbstractValue AbstractState::topForType(Type type) {
    if (type == Type::Bool) {
        return AbstractValue::fromBool(BoolDomain::Unknown);
    }
    return AbstractValue::fromInt(IntInterval::i32Full());
}

AbstractValue AbstractState::bottomForType(Type type) {
    if (type == Type::Bool) {
        return AbstractValue::fromBool(BoolDomain::Bottom);
    }
    return AbstractValue::fromInt(IntInterval::bottom());
}

AbstractValue AbstractState::get(SymbolId id, Type type) const {
    if (!reachable_) {
        return bottomForType(type);
    }
    const auto it = bindings_.find(id);
    if (it != bindings_.end()) {
        return it->second;
    }
    return topForType(type);
}

void AbstractState::set(SymbolId id, AbstractValue value) {
    if (!reachable_) {
        return;
    }
    if (value.isBottom()) {
        setUnreachable();
        return;
    }
    bindings_.insert_or_assign(id, std::move(value));
}

void AbstractState::refine(SymbolId id, Type type, const AbstractValue& constraint) {
    if (!reachable_) {
        return;
    }
    const AbstractValue current = get(id, type);
    const auto narrowed = AbstractValue::meet(current, constraint);
    if (!narrowed.has_value()) {
        return;
    }
    if (narrowed->isBottom()) {
        setUnreachable();
        return;
    }
    bindings_.insert_or_assign(id, *narrowed);
}

void AbstractState::clear(SymbolId id) {
    bindings_.erase(id);
}

bool AbstractState::hasBinding(SymbolId id) const {
    return bindings_.find(id) != bindings_.end();
}

AbstractState AbstractState::join(const AbstractState& a, const AbstractState& b) {
    if (!a.reachable_) return b;
    if (!b.reachable_) return a;

    AbstractState out = AbstractState::reachable();
    // Only symbols explicitly constrained in BOTH branches retain joined bounds;
    // a symbol missing from one branch implicitly had Top on that branch, so join = Top.
    for (const auto& [id, valA] : a.bindings_) {
        const auto itB = b.bindings_.find(id);
        if (itB == b.bindings_.end()) {
            continue;
        }
        const auto joined = AbstractValue::join(valA, itB->second);
        if (joined.has_value()) {
            out.bindings_.emplace(id, *joined);
        }
    }
    return out;
}

AbstractState AbstractState::meet(const AbstractState& a, const AbstractState& b) {
    if (!a.reachable_ || !b.reachable_) {
        return AbstractState::unreachable();
    }

    AbstractState out = AbstractState::reachable();
    for (const auto& [id, valA] : a.bindings_) {
        const auto itB = b.bindings_.find(id);
        if (itB == b.bindings_.end()) {
            out.bindings_.emplace(id, valA);
            continue;
        }
        const auto met = AbstractValue::meet(valA, itB->second);
        if (!met.has_value()) {
            continue;
        }
        if (met->isBottom()) {
            return AbstractState::unreachable();
        }
        out.bindings_.emplace(id, *met);
    }
    for (const auto& [id, valB] : b.bindings_) {
        if (out.bindings_.find(id) == out.bindings_.end()) {
            out.bindings_.emplace(id, valB);
        }
    }
    return out;
}

bool FactAnalysisResult::hasErrors() const {
    for (const auto& diag : diagnostics) {
        if (diag.kind == FactDiagnosticKind::Error) {
            return true;
        }
    }
    return false;
}

// ============================================================================
// FactAnalyzer
// ============================================================================

namespace {

struct ExprEval {
    AbstractValue value;
    AbstractState state;
};

BinaryOp flipComparison(BinaryOp op) {
    switch (op) {
        case BinaryOp::Lt: return BinaryOp::Gt;
        case BinaryOp::Le: return BinaryOp::Ge;
        case BinaryOp::Gt: return BinaryOp::Lt;
        case BinaryOp::Ge: return BinaryOp::Le;
        case BinaryOp::Eq: return BinaryOp::Eq;
        case BinaryOp::Ne: return BinaryOp::Ne;
        default: return op;
    }
}

BinaryOp negateComparison(BinaryOp op) {
    switch (op) {
        case BinaryOp::Lt: return BinaryOp::Ge;
        case BinaryOp::Le: return BinaryOp::Gt;
        case BinaryOp::Gt: return BinaryOp::Le;
        case BinaryOp::Ge: return BinaryOp::Lt;
        case BinaryOp::Eq: return BinaryOp::Ne;
        case BinaryOp::Ne: return BinaryOp::Eq;
        default: return op;
    }
}

ProofResult evaluateRelationalProof(BinaryOp op, const IntInterval& lhs, const IntInterval& rhs) {
    switch (op) {
        case BinaryOp::Lt: return proveLess(lhs, rhs);
        case BinaryOp::Le: return proveLessEqual(lhs, rhs);
        case BinaryOp::Gt: return proveGreater(lhs, rhs);
        case BinaryOp::Ge: return proveGreaterEqual(lhs, rhs);
        case BinaryOp::Eq: return proveEqual(lhs, rhs);
        case BinaryOp::Ne: return proveNotEqual(lhs, rhs);
        default: return ProofResult::Unknown;
    }
}

// Computes the implied interval constraint on `x` given `x <op> rhs`.
std::optional<IntInterval> impliedConstraintForLhs(BinaryOp op,
                                                   const IntInterval& currentX,
                                                   const IntInterval& rhs) {
    if (rhs.isBottom()) {
        return IntInterval::bottom();
    }
    switch (op) {
        case BinaryOp::Lt: {
            if (!rhs.upper().has_value()) return std::nullopt;
            const auto hi = MathInt::trySub(*rhs.upper(), MathInt(1));
            return IntInterval::range(std::nullopt, hi);
        }
        case BinaryOp::Le:
            return IntInterval::range(std::nullopt, rhs.upper());
        case BinaryOp::Gt: {
            if (!rhs.lower().has_value()) return std::nullopt;
            const auto lo = MathInt::tryAdd(*rhs.lower(), MathInt(1));
            return IntInterval::range(lo, std::nullopt);
        }
        case BinaryOp::Ge:
            return IntInterval::range(rhs.lower(), std::nullopt);
        case BinaryOp::Eq:
            return rhs;
        case BinaryOp::Ne: {
            // Only narrow `x != c` when `c` is a constant matching an endpoint of `x`.
            if (!rhs.isConstant()) return std::nullopt;
            const MathInt& c = *rhs.lower();
            if (currentX.isConstant() && *currentX.lower() == c) {
                return IntInterval::bottom();
            }
            if (currentX.lower().has_value() && *currentX.lower() == c) {
                const auto lo = MathInt::tryAdd(c, MathInt(1));
                return IntInterval::range(lo, currentX.upper());
            }
            if (currentX.upper().has_value() && *currentX.upper() == c) {
                const auto hi = MathInt::trySub(c, MathInt(1));
                return IntInterval::range(currentX.lower(), hi);
            }
            return std::nullopt;
        }
        default:
            return std::nullopt;
    }
}

class FactAnalyzer {
public:
    FactAnalyzer(const Program& program, const SemaResult& sema)
        : program_(program), sema_(sema) {}

    FactAnalysisResult run() {
        for (const FunctionDecl& fn : program_.functions) {
            analyzeFunction(fn);
        }
        return std::move(result_);
    }

private:
    void addDiagnostic(FactDiagnosticKind kind, std::string message, std::size_t offset) {
        result_.diagnostics.push_back(FactDiagnostic{kind, std::move(message), offset});
    }

    Type exprBaseType(const Expr& expr) const {
        const auto it = sema_.exprTypes.find(&expr);
        return it != sema_.exprTypes.end() ? it->second.base : Type::Error;
    }

    bool exprInCodeContext(const Expr& expr) const {
        const auto it = sema_.exprContexts.find(&expr);
        return it != sema_.exprContexts.end() && it->second == EvalContext::Code;
    }

    void recordExprValue(const Expr& expr, const AbstractValue& val) {
        const auto it = result_.exprValues.find(&expr);
        if (it == result_.exprValues.end()) {
            result_.exprValues.emplace(&expr, val);
        } else {
            const auto joined = AbstractValue::join(it->second, val);
            if (joined.has_value()) {
                it->second = *joined;
            }
        }
    }

    void recordExprSafety(const Expr& expr, SafetyResult safety) {
        const auto it = result_.exprSafety.find(&expr);
        if (it == result_.exprSafety.end()) {
            result_.exprSafety.emplace(&expr, safety);
        } else if (it->second != safety) {
            it->second = SafetyResult::Unknown;
        }
    }

    void recordCheckedResult(const Expr& expr, const CheckedIntResult& checked) {
        const auto it = result_.checkedExprResults.find(&expr);
        if (it == result_.checkedExprResults.end()) {
            result_.checkedExprResults.emplace(&expr, checked);
            recordExprSafety(expr, checked.safety);
            return;
        }
        it->second.exactMathRange =
            IntInterval::join(it->second.exactMathRange, checked.exactMathRange);
        it->second.normalResultRange =
            IntInterval::join(it->second.normalResultRange, checked.normalResultRange);
        if (it->second.safety != checked.safety) {
            it->second.safety = SafetyResult::Unknown;
        }
        result_.exprSafety[&expr] = it->second.safety;
    }

    void recordStmtSafety(const Stmt& stmt, SafetyResult safety) {
        const auto it = result_.stmtSafety.find(&stmt);
        if (it == result_.stmtSafety.end()) {
            result_.stmtSafety.emplace(&stmt, safety);
        } else if (it->second != safety) {
            it->second = SafetyResult::Unknown;
        }
    }

    void markStmtReachable(const Stmt& stmt, bool isReachable) {
        const auto it = result_.stmtReachable.find(&stmt);
        if (it == result_.stmtReachable.end()) {
            result_.stmtReachable.emplace(&stmt, isReachable);
        } else if (isReachable) {
            it->second = true;
        }
    }

    void markSubtreeUnreachable(const Stmt& stmt) {
        markStmtReachable(stmt, false);
        if (const auto* block = dynamic_cast<const BlockStmt*>(&stmt)) {
            for (const auto& s : block->statements) {
                markSubtreeUnreachable(*s);
            }
        } else if (const auto* ifStmt = dynamic_cast<const IfStmt*>(&stmt)) {
            markSubtreeUnreachable(*ifStmt->thenBranch);
            if (ifStmt->elseBranch) {
                markSubtreeUnreachable(*ifStmt->elseBranch);
            }
        } else if (const auto* forCond = dynamic_cast<const ForCondStmt*>(&stmt)) {
            markSubtreeUnreachable(*forCond->body);
        } else if (const auto* forIn = dynamic_cast<const ForInStmt*>(&stmt)) {
            markSubtreeUnreachable(*forIn->body);
        } else if (const auto* forInf = dynamic_cast<const ForInfiniteStmt*>(&stmt)) {
            markSubtreeUnreachable(*forInf->body);
        }
    }

    void collectModifiedSymbols(const Stmt& stmt, std::unordered_set<SymbolId>& out) const {
        if (const auto* block = dynamic_cast<const BlockStmt*>(&stmt)) {
            for (const auto& s : block->statements) {
                collectModifiedSymbols(*s, out);
            }
        } else if (const auto* assign = dynamic_cast<const AssignStmt*>(&stmt)) {
            const auto it = sema_.assignTargets.find(assign);
            if (it != sema_.assignTargets.end()) {
                out.insert(it->second);
            }
        } else if (const auto* incDec = dynamic_cast<const IncDecStmt*>(&stmt)) {
            const auto it = sema_.incDecTargets.find(incDec);
            if (it != sema_.incDecTargets.end()) {
                out.insert(it->second);
            }
        } else if (const auto* ifStmt = dynamic_cast<const IfStmt*>(&stmt)) {
            collectModifiedSymbols(*ifStmt->thenBranch, out);
            if (ifStmt->elseBranch) {
                collectModifiedSymbols(*ifStmt->elseBranch, out);
            }
        } else if (const auto* forCond = dynamic_cast<const ForCondStmt*>(&stmt)) {
            collectModifiedSymbols(*forCond->body, out);
        } else if (const auto* forIn = dynamic_cast<const ForInStmt*>(&stmt)) {
            collectModifiedSymbols(*forIn->body, out);
        } else if (const auto* forInf = dynamic_cast<const ForInfiniteStmt*>(&stmt)) {
            collectModifiedSymbols(*forInf->body, out);
        }
    }

    void analyzeFunction(const FunctionDecl& fn) {
        const auto idxIt = sema_.functionIndices.find(&fn);
        if (idxIt == sema_.functionIndices.end()) {
            return;
        }
        const FunctionInfo& fnInfo = sema_.functions[idxIt->second];

        // Function contracts are not verified in Y011-B; record explicit note instead of
        // silently treating them as verified or assuming them without verification.
        if (!fn.contracts.empty()) {
            addDiagnostic(FactDiagnosticKind::Note,
                          "function contracts on '" + std::string(fn.name) +
                              "' are not verified in this stage",
                          fn.contracts.front().offset);
        }

        AbstractState state = AbstractState::reachable();
        for (const SymbolId paramId : fnInfo.paramSymbols) {
            const SymbolInfo& sym = sema_.symbols[paramId];
            state.set(paramId, AbstractState::topForType(sym.baseType));
        }

        currentReturnAccumulator_.reset();
        inCodeBlockDepth_ = fn.isCode ? 1 : 0;

        if (fn.body) {
            state = analyzeBlock(*fn.body, std::move(state));
        }

        if (currentReturnAccumulator_.has_value()) {
            result_.functionReturnValues.emplace(&fn, *currentReturnAccumulator_);
        }
        inCodeBlockDepth_ = 0;
    }

    AbstractState analyzeBlock(const BlockStmt& block, AbstractState state) {
        markStmtReachable(block, state.isReachable());
        if (!state.isReachable()) {
            markSubtreeUnreachable(block);
            return state;
        }

        for (const auto& stmt : block.statements) {
            if (!state.isReachable()) {
                markSubtreeUnreachable(*stmt);
                continue;
            }
            state = analyzeStmt(*stmt, std::move(state));
        }
        return state;
    }

    AbstractState analyzeStmt(const Stmt& stmt, AbstractState state) {
        markStmtReachable(stmt, state.isReachable());
        if (!state.isReachable()) {
            return state;
        }

        if (const auto* block = dynamic_cast<const BlockStmt*>(&stmt)) {
            return analyzeBlock(*block, std::move(state));
        }
        if (const auto* varDecl = dynamic_cast<const VarDeclStmt*>(&stmt)) {
            return analyzeVarDecl(*varDecl, std::move(state));
        }
        if (const auto* assign = dynamic_cast<const AssignStmt*>(&stmt)) {
            return analyzeAssign(*assign, std::move(state));
        }
        if (const auto* incDec = dynamic_cast<const IncDecStmt*>(&stmt)) {
            return analyzeIncDec(*incDec, std::move(state));
        }
        if (const auto* ret = dynamic_cast<const ReturnStmt*>(&stmt)) {
            return analyzeReturn(*ret, std::move(state));
        }
        if (const auto* ifStmt = dynamic_cast<const IfStmt*>(&stmt)) {
            return analyzeIf(*ifStmt, std::move(state));
        }
        if (const auto* forCond = dynamic_cast<const ForCondStmt*>(&stmt)) {
            return analyzeForCond(*forCond, std::move(state));
        }
        if (const auto* forIn = dynamic_cast<const ForInStmt*>(&stmt)) {
            return analyzeForIn(*forIn, std::move(state));
        }
        if (const auto* forInf = dynamic_cast<const ForInfiniteStmt*>(&stmt)) {
            return analyzeForInfinite(*forInf, std::move(state));
        }
        if (const auto* callStmt = dynamic_cast<const CallStmt*>(&stmt)) {
            ExprEval eval = analyzeExpr(*callStmt->call, std::move(state), ArithmeticMode::CheckedFixedWidth);
            return std::move(eval.state);
        }
        if (const auto* contractStmt = dynamic_cast<const ContractStmt*>(&stmt)) {
            // Contract verification is deferred to a later stage; do not assume unverified predicates.
            addDiagnostic(FactDiagnosticKind::Note,
                          "contract statement is not verified in this stage",
                          contractStmt->offset);
            return state;
        }
        return state;
    }

    AbstractState analyzeVarDecl(const VarDeclStmt& decl, AbstractState state) {
        const auto symIt = sema_.varDeclSymbols.find(&decl);
        if (symIt == sema_.varDeclSymbols.end()) {
            return state;
        }
        const SymbolId symId = symIt->second;
        const SymbolInfo& sym = sema_.symbols[symId];

        if (decl.kind == VarDeclKind::Const) {
            if (sym.constIntValue.has_value()) {
                const AbstractValue val =
                    AbstractValue::fromInt(IntInterval::constant(*sym.constIntValue));
                recordExprValue(*decl.initializer, val);
                state.set(symId, val);
            } else if (sym.constBoolValue.has_value()) {
                const AbstractValue val =
                    AbstractValue::fromBool(boolFromConstant(*sym.constBoolValue));
                recordExprValue(*decl.initializer, val);
                state.set(symId, val);
            } else {
                state.set(symId, AbstractState::topForType(sym.baseType));
            }
            return state;
        }

        const bool entersCodeRegion = decl.isCode;
        const bool isCodeContextLet =
            decl.isCode || (decl.kind == VarDeclKind::Let && inCodeBlockDepth_ > 0);
        if (entersCodeRegion) {
            ++inCodeBlockDepth_;
        }

        // Preserve pre-binding state for any Code-context `let` (`code let`, or ordinary `let`
        // inside a `code func` / `CodeBlockExpr`) so an undemanded computation whose checked
        // arithmetic produces Bottom cannot prematurely mark subsequent statements unreachable.
        const AbstractState preCodeState = state;
        ExprEval initEval = analyzeExpr(*decl.initializer, std::move(state), ArithmeticMode::CheckedFixedWidth);

        if (entersCodeRegion) {
            --inCodeBlockDepth_;
        }

        if (isCodeContextLet) {
            AbstractState nextState = preCodeState;
            if (!initEval.value.isBottom()) {
                nextState.set(symId, std::move(initEval.value));
            } else {
                nextState.set(symId, AbstractState::topForType(sym.baseType));
            }
            return nextState;
        }

        if (!initEval.state.isReachable()) {
            return initEval.state;
        }
        initEval.state.set(symId, std::move(initEval.value));
        return std::move(initEval.state);
    }

    AbstractState analyzeAssign(const AssignStmt& stmt, AbstractState state) {
        const auto symIt = sema_.assignTargets.find(&stmt);
        if (symIt == sema_.assignTargets.end()) {
            return state;
        }
        const SymbolId symId = symIt->second;
        const SymbolInfo& sym = sema_.symbols[symId];

        ExprEval rhsEval = analyzeExpr(*stmt.value, std::move(state), ArithmeticMode::CheckedFixedWidth);
        if (!rhsEval.state.isReachable()) {
            return rhsEval.state;
        }

        if (stmt.op == AssignOp::Assign) {
            // Assignment completely replaces any previous fact for `symId`.
            rhsEval.state.set(symId, std::move(rhsEval.value));
            return std::move(rhsEval.state);
        }

        const AbstractValue curVal = rhsEval.state.get(symId, sym.baseType);
        if (!curVal.isInt() || !rhsEval.value.isInt()) {
            recordStmtSafety(stmt, SafetyResult::Unknown);
            rhsEval.state.set(symId, AbstractState::topForType(sym.baseType));
            return std::move(rhsEval.state);
        }

        const IntInterval& lhsIv = curVal.asInt();
        const IntInterval& rhsIv = rhsEval.value.asInt();

        std::optional<CheckedIntResult> checked;
        switch (stmt.op) {
            case AssignOp::AddAssign:
                checked = checkedAdd(lhsIv, rhsIv);
                break;
            case AssignOp::SubAssign:
                checked = checkedSub(lhsIv, rhsIv);
                break;
            case AssignOp::MulAssign:
                checked = checkedMul(lhsIv, rhsIv);
                break;
            case AssignOp::DivAssign:
            case AssignOp::ModAssign:
            case AssignOp::ShlAssign:
            case AssignOp::ShrAssign:
                recordStmtSafety(stmt, SafetyResult::Unknown);
                rhsEval.state.set(symId, AbstractValue::fromInt(IntInterval::i32Full()));
                return std::move(rhsEval.state);
            case AssignOp::BitAndAssign:
            case AssignOp::BitOrAssign:
            case AssignOp::BitXorAssign:
                rhsEval.state.set(symId, AbstractValue::fromInt(IntInterval::i32Full()));
                return std::move(rhsEval.state);
            case AssignOp::Assign:
                break;
        }

        if (checked.has_value()) {
            recordStmtSafety(stmt, checked->safety);
            if (checked->safety == SafetyResult::ProvenFailure) {
                if (inCodeBlockDepth_ == 0) {
                    rhsEval.state.setUnreachable();
                } else {
                    rhsEval.state.set(symId, AbstractValue::fromInt(IntInterval::i32Full()));
                }
                return std::move(rhsEval.state);
            }
            rhsEval.state.set(symId, AbstractValue::fromInt(checked->normalResultRange));
        }
        return std::move(rhsEval.state);
    }

    AbstractState analyzeIncDec(const IncDecStmt& stmt, AbstractState state) {
        const auto symIt = sema_.incDecTargets.find(&stmt);
        if (symIt == sema_.incDecTargets.end()) {
            return state;
        }
        const SymbolId symId = symIt->second;
        const IntInterval curIv = state.get(symId, Type::I32).asInt();

        const CheckedIntResult checked = (stmt.op == IncDecOp::PostInc)
                                             ? checkedAdd(curIv, IntInterval::constant(1))
                                             : checkedSub(curIv, IntInterval::constant(1));
        recordStmtSafety(stmt, checked.safety);
        if (checked.safety == SafetyResult::ProvenFailure) {
            if (inCodeBlockDepth_ == 0) {
                state.setUnreachable();
            } else {
                state.set(symId, AbstractValue::fromInt(IntInterval::i32Full()));
            }
            return state;
        }
        state.set(symId, AbstractValue::fromInt(checked.normalResultRange));
        return state;
    }

    AbstractState analyzeReturn(const ReturnStmt& stmt, AbstractState state) {
        if (stmt.value) {
            ExprEval valEval =
                analyzeExpr(*stmt.value, std::move(state), ArithmeticMode::CheckedFixedWidth);
            if (valEval.state.isReachable() && !valEval.value.isBottom()) {
                if (!codeBlockReturnAccumulators_.empty()) {
                    auto& acc = codeBlockReturnAccumulators_.back();
                    if (!acc.has_value()) {
                        acc = valEval.value;
                    } else {
                        const auto joined = AbstractValue::join(*acc, valEval.value);
                        if (joined.has_value()) {
                            acc = *joined;
                        }
                    }
                } else {
                    if (!currentReturnAccumulator_.has_value()) {
                        currentReturnAccumulator_ = valEval.value;
                    } else {
                        const auto joined =
                            AbstractValue::join(*currentReturnAccumulator_, valEval.value);
                        if (joined.has_value()) {
                            currentReturnAccumulator_ = *joined;
                        }
                    }
                }
            }
        }
        // Control does not fall through past `return`.
        return AbstractState::unreachable();
    }

    AbstractState analyzeIf(const IfStmt& stmt, AbstractState state) {
        ExprEval condEval =
            analyzeExpr(*stmt.condition, std::move(state), ArithmeticMode::CheckedFixedWidth);
        if (!condEval.state.isReachable()) {
            markSubtreeUnreachable(*stmt.thenBranch);
            if (stmt.elseBranch) {
                markSubtreeUnreachable(*stmt.elseBranch);
            }
            return condEval.state;
        }

        AbstractState thenState = refineCondition(condEval.state, *stmt.condition, true);
        AbstractState elseState = refineCondition(condEval.state, *stmt.condition, false);

        if (condEval.value.isBool()) {
            if (condEval.value.asBool() == BoolDomain::False) {
                thenState.setUnreachable();
            } else if (condEval.value.asBool() == BoolDomain::True) {
                elseState.setUnreachable();
            }
        }

        AbstractState thenOut = AbstractState::unreachable();
        if (thenState.isReachable()) {
            thenOut = analyzeBlock(*stmt.thenBranch, std::move(thenState));
        } else {
            markSubtreeUnreachable(*stmt.thenBranch);
        }

        AbstractState elseOut = elseState;
        if (stmt.elseBranch) {
            if (elseState.isReachable()) {
                elseOut = analyzeStmt(*stmt.elseBranch, std::move(elseState));
            } else {
                markSubtreeUnreachable(*stmt.elseBranch);
                elseOut = AbstractState::unreachable();
            }
        }

        return AbstractState::join(thenOut, elseOut);
    }

    AbstractState havocModifiedInBody(const Stmt& body, AbstractState state) const {
        std::unordered_set<SymbolId> modified;
        collectModifiedSymbols(body, modified);
        for (const SymbolId id : modified) {
            state.clear(id);
        }
        return state;
    }

    AbstractState analyzeForCond(const ForCondStmt& stmt, AbstractState state) {
        // Check if condition is already proven false on entry (0 iterations).
        ExprEval entryCond =
            analyzeExpr(*stmt.condition, state, ArithmeticMode::CheckedFixedWidth);
        if (!entryCond.state.isReachable()) {
            markSubtreeUnreachable(*stmt.body);
            return entryCond.state;
        }
        if (entryCond.value.isBool() && entryCond.value.asBool() == BoolDomain::False) {
            markSubtreeUnreachable(*stmt.body);
            return refineCondition(entryCond.state, *stmt.condition, false);
        }

        // Conservative loop handling: havoc all modified variables before analyzing body
        // so pre-loop facts are never mistaken for loop invariants.
        AbstractState loopState = havocModifiedInBody(*stmt.body, state);
        ExprEval loopCond =
            analyzeExpr(*stmt.condition, loopState, ArithmeticMode::CheckedFixedWidth);
        AbstractState bodyState = refineCondition(loopCond.state, *stmt.condition, true);
        if (bodyState.isReachable()) {
            (void)analyzeBlock(*stmt.body, std::move(bodyState));
        } else {
            markSubtreeUnreachable(*stmt.body);
        }

        return refineCondition(loopCond.state, *stmt.condition, false);
    }

    AbstractState analyzeForIn(const ForInStmt& stmt, AbstractState state) {
        const auto* range = dynamic_cast<const RangeExpr*>(stmt.iterable.get());
        if (!range) {
            markSubtreeUnreachable(*stmt.body);
            return havocModifiedInBody(*stmt.body, std::move(state));
        }

        ExprEval startEval =
            analyzeExpr(*range->start, std::move(state), ArithmeticMode::CheckedFixedWidth);
        if (!startEval.state.isReachable()) {
            markSubtreeUnreachable(*stmt.body);
            return startEval.state;
        }

        ExprEval endEval =
            analyzeExpr(*range->end, std::move(startEval.state), ArithmeticMode::CheckedFixedWidth);
        if (!endEval.state.isReachable()) {
            markSubtreeUnreachable(*stmt.body);
            return endEval.state;
        }

        const IntInterval& startIv = startEval.value.asInt();
        const IntInterval& endIv = endEval.value.asInt();

        const ProofResult emptyProof = range->isInclusive
                                           ? proveGreater(startIv, endIv)
                                           : proveGreaterEqual(startIv, endIv);
        if (emptyProof == ProofResult::Proven) {
            markSubtreeUnreachable(*stmt.body);
            return std::move(endEval.state);
        }

        AbstractState loopState = havocModifiedInBody(*stmt.body, endEval.state);

        // Compute conservative range for the loop variable inside the body.
        const auto loopSymIt = sema_.loopVarSymbols.find(&stmt);
        if (loopSymIt != sema_.loopVarSymbols.end()) {
            std::optional<MathInt> upperBound = endIv.upper();
            if (!range->isInclusive && upperBound.has_value()) {
                upperBound = MathInt::trySub(*upperBound, MathInt(1));
            }
            const IntInterval iterRange =
                IntInterval::meet(IntInterval::range(startIv.lower(), upperBound),
                                  IntInterval::i32Full());
            if (!iterRange.isBottom()) {
                loopState.set(loopSymIt->second, AbstractValue::fromInt(iterRange));
            } else {
                loopState.set(loopSymIt->second, AbstractValue::fromInt(IntInterval::i32Full()));
            }
        }

        (void)analyzeBlock(*stmt.body, loopState);

        // After loop exit, modified variables remain conservatively havoced.
        return havocModifiedInBody(*stmt.body, std::move(endEval.state));
    }

    AbstractState analyzeForInfinite(const ForInfiniteStmt& stmt, AbstractState state) {
        AbstractState loopState = havocModifiedInBody(*stmt.body, std::move(state));
        (void)analyzeBlock(*stmt.body, std::move(loopState));
        // Without `break`, control cannot fall through past an infinite loop.
        return AbstractState::unreachable();
    }

    // ------------------------------------------------------------------------
    // Expressions
    // ------------------------------------------------------------------------

    ExprEval analyzeExpr(const Expr& expr,
                         AbstractState state,
                         ArithmeticMode mode,
                         bool recordFacts = true) {
        const Type baseType = exprBaseType(expr);
        if (!state.isReachable()) {
            return ExprEval{AbstractState::bottomForType(baseType), std::move(state)};
        }

        if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(&expr)) {
            const auto parsed = MathInt::fromDecimalString(intExpr->rawText);
            const AbstractValue val =
                parsed.has_value() ? AbstractValue::fromInt(IntInterval::constant(*parsed))
                                   : AbstractValue::fromInt(IntInterval::i32Full());
            if (recordFacts) recordExprValue(expr, val);
            return ExprEval{val, std::move(state)};
        }

        if (const auto* boolExpr = dynamic_cast<const BoolExpr*>(&expr)) {
            const AbstractValue val = AbstractValue::fromBool(boolFromConstant(boolExpr->value));
            if (recordFacts) recordExprValue(expr, val);
            return ExprEval{val, std::move(state)};
        }

        if (const auto* nameExpr = dynamic_cast<const NameExpr*>(&expr)) {
            const auto it = sema_.nameBindings.find(nameExpr);
            if (it == sema_.nameBindings.end()) {
                const AbstractValue top = AbstractState::topForType(baseType);
                if (recordFacts) recordExprValue(expr, top);
                return ExprEval{top, std::move(state)};
            }
            const AbstractValue val = state.get(it->second, baseType);
            if (recordFacts) recordExprValue(expr, val);
            return ExprEval{val, std::move(state)};
        }

        if (const auto* unary = dynamic_cast<const UnaryExpr*>(&expr)) {
            return analyzeUnaryExpr(*unary, std::move(state), mode, recordFacts);
        }

        if (const auto* binary = dynamic_cast<const BinaryExpr*>(&expr)) {
            return analyzeBinaryExpr(*binary, std::move(state), mode, recordFacts);
        }

        if (const auto* call = dynamic_cast<const CallExpr*>(&expr)) {
            return analyzeCallExpr(*call, std::move(state), mode, recordFacts);
        }

        if (const auto* codeBlock = dynamic_cast<const CodeBlockExpr*>(&expr)) {
            if (!recordFacts) {
                return ExprEval{AbstractState::topForType(baseType), std::move(state)};
            }
            return analyzeCodeBlockExpr(*codeBlock, std::move(state));
        }

        if (const auto* inExpr = dynamic_cast<const InExpr*>(&expr)) {
            return analyzeInExpr(*inExpr, std::move(state), mode, recordFacts);
        }

        if (const auto* chainExpr = dynamic_cast<const ChainedComparisonExpr*>(&expr)) {
            return analyzeChainedComparisonExpr(*chainExpr, std::move(state), mode, recordFacts);
        }

        const AbstractValue top = AbstractState::topForType(baseType);
        if (recordFacts) recordExprValue(expr, top);
        return ExprEval{top, std::move(state)};
    }

    ExprEval analyzeUnaryExpr(const UnaryExpr& expr,
                              AbstractState state,
                              ArithmeticMode mode,
                              bool recordFacts) {
        // Handle `-2147483648` directly as an exact constant without triggering checkedNeg overflow.
        if (expr.op == UnaryOp::Minus) {
            if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(expr.operand.get())) {
                const auto mag = MathInt::fromDecimalString(intExpr->rawText);
                const auto neg = mag.has_value() ? MathInt::tryNeg(*mag) : std::nullopt;
                if (neg.has_value()) {
                    const AbstractValue val = AbstractValue::fromInt(IntInterval::constant(*neg));
                    if (recordFacts) recordExprValue(expr, val);
                    return ExprEval{val, std::move(state)};
                }
            }
        }

        ExprEval opEval = analyzeExpr(*expr.operand, std::move(state), mode, recordFacts);
        if (!opEval.state.isReachable()) {
            return ExprEval{AbstractState::bottomForType(exprBaseType(expr)), std::move(opEval.state)};
        }

        switch (expr.op) {
            case UnaryOp::Plus:
                if (recordFacts) recordExprValue(expr, opEval.value);
                return opEval;

            case UnaryOp::Minus: {
                const IntInterval& iv = opEval.value.asInt();
                if (mode == ArithmeticMode::ExactMath) {
                    const AbstractValue val = AbstractValue::fromInt(IntInterval::neg(iv));
                    if (recordFacts) recordExprValue(expr, val);
                    return ExprEval{val, std::move(opEval.state)};
                }
                const CheckedIntResult checked = checkedNeg(iv);
                if (recordFacts) recordCheckedResult(expr, checked);
                const AbstractValue val = AbstractValue::fromInt(checked.normalResultRange);
                if (recordFacts) recordExprValue(expr, val);
                if (checked.safety == SafetyResult::ProvenFailure &&
                    inCodeBlockDepth_ == 0 && !exprInCodeContext(expr)) {
                    opEval.state.setUnreachable();
                }
                return ExprEval{val, std::move(opEval.state)};
            }

            case UnaryOp::LogicalNot: {
                const AbstractValue val = AbstractValue::fromBool(boolNot(opEval.value.asBool()));
                if (recordFacts) recordExprValue(expr, val);
                return ExprEval{val, std::move(opEval.state)};
            }

            case UnaryOp::BitNot: {
                const AbstractValue val = AbstractValue::fromInt(IntInterval::i32Full());
                if (recordFacts) recordExprValue(expr, val);
                return ExprEval{val, std::move(opEval.state)};
            }
        }
        return ExprEval{AbstractState::topForType(exprBaseType(expr)), std::move(opEval.state)};
    }

    ExprEval analyzeBinaryExpr(const BinaryExpr& expr,
                               AbstractState state,
                               ArithmeticMode mode,
                               bool recordFacts) {
        // Short-circuit logical operators follow control flow strictly.
        if (expr.op == BinaryOp::LogicalAnd) {
            ExprEval lhsEval = analyzeExpr(*expr.left, std::move(state), mode, recordFacts);
            if (!lhsEval.state.isReachable()) {
                return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom), std::move(lhsEval.state)};
            }
            const BoolDomain lhsBool = lhsEval.value.asBool();
            if (lhsBool == BoolDomain::False) {
                const AbstractValue res = AbstractValue::fromBool(BoolDomain::False);
                if (recordFacts) recordExprValue(expr, res);
                return ExprEval{res, refineCondition(lhsEval.state, *expr.left, false)};
            }

            AbstractState falseState = refineCondition(lhsEval.state, *expr.left, false);
            AbstractState trueState = refineCondition(lhsEval.state, *expr.left, true);
            if (lhsBool == BoolDomain::True) {
                falseState.setUnreachable();
            }

            BoolDomain combined = falseState.isReachable() ? BoolDomain::False : BoolDomain::Bottom;
            AbstractState outState = falseState;

            if (trueState.isReachable()) {
                ExprEval rhsEval = analyzeExpr(*expr.right, std::move(trueState), mode, recordFacts);
                if (rhsEval.state.isReachable()) {
                    combined = boolJoin(combined, rhsEval.value.asBool());
                    outState = AbstractState::join(outState, rhsEval.state);
                }
            }

            const AbstractValue res = AbstractValue::fromBool(combined);
            if (recordFacts) recordExprValue(expr, res);
            return ExprEval{res, std::move(outState)};
        }

        if (expr.op == BinaryOp::LogicalOr) {
            ExprEval lhsEval = analyzeExpr(*expr.left, std::move(state), mode, recordFacts);
            if (!lhsEval.state.isReachable()) {
                return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom), std::move(lhsEval.state)};
            }
            const BoolDomain lhsBool = lhsEval.value.asBool();
            if (lhsBool == BoolDomain::True) {
                const AbstractValue res = AbstractValue::fromBool(BoolDomain::True);
                if (recordFacts) recordExprValue(expr, res);
                return ExprEval{res, refineCondition(lhsEval.state, *expr.left, true)};
            }

            AbstractState trueState = refineCondition(lhsEval.state, *expr.left, true);
            AbstractState falseState = refineCondition(lhsEval.state, *expr.left, false);
            if (lhsBool == BoolDomain::False) {
                trueState.setUnreachable();
            }

            BoolDomain combined = trueState.isReachable() ? BoolDomain::True : BoolDomain::Bottom;
            AbstractState outState = trueState;

            if (falseState.isReachable()) {
                ExprEval rhsEval = analyzeExpr(*expr.right, std::move(falseState), mode, recordFacts);
                if (rhsEval.state.isReachable()) {
                    combined = boolJoin(combined, rhsEval.value.asBool());
                    outState = AbstractState::join(outState, rhsEval.state);
                }
            }

            const AbstractValue res = AbstractValue::fromBool(combined);
            if (recordFacts) recordExprValue(expr, res);
            return ExprEval{res, std::move(outState)};
        }

        // Standard left-to-right binary evaluation.
        ExprEval lhsEval = analyzeExpr(*expr.left, std::move(state), mode, recordFacts);
        if (!lhsEval.state.isReachable()) {
            return ExprEval{AbstractState::bottomForType(exprBaseType(expr)),
                            std::move(lhsEval.state)};
        }
        ExprEval rhsEval = analyzeExpr(*expr.right, std::move(lhsEval.state), mode, recordFacts);
        if (!rhsEval.state.isReachable()) {
            return ExprEval{AbstractState::bottomForType(exprBaseType(expr)),
                            std::move(rhsEval.state)};
        }

        switch (expr.op) {
            case BinaryOp::Add:
            case BinaryOp::Sub:
            case BinaryOp::Mul: {
                const IntInterval& l = lhsEval.value.asInt();
                const IntInterval& r = rhsEval.value.asInt();
                if (mode == ArithmeticMode::ExactMath) {
                    const IntInterval exact = (expr.op == BinaryOp::Add)   ? IntInterval::add(l, r)
                                              : (expr.op == BinaryOp::Sub) ? IntInterval::sub(l, r)
                                                                           : IntInterval::mul(l, r);
                    const AbstractValue val = AbstractValue::fromInt(exact);
                    if (recordFacts) recordExprValue(expr, val);
                    return ExprEval{val, std::move(rhsEval.state)};
                }

                const CheckedIntResult checked = (expr.op == BinaryOp::Add)   ? checkedAdd(l, r)
                                                 : (expr.op == BinaryOp::Sub) ? checkedSub(l, r)
                                                                              : checkedMul(l, r);
                if (recordFacts) recordCheckedResult(expr, checked);
                const AbstractValue val = AbstractValue::fromInt(checked.normalResultRange);
                if (recordFacts) recordExprValue(expr, val);
                if (checked.safety == SafetyResult::ProvenFailure &&
                    inCodeBlockDepth_ == 0 && !exprInCodeContext(expr)) {
                    rhsEval.state.setUnreachable();
                }
                return ExprEval{val, std::move(rhsEval.state)};
            }

            case BinaryOp::Div:
            case BinaryOp::Mod:
            case BinaryOp::Shl:
            case BinaryOp::Shr: {
                // Unsupported in Y011-B: conservatively Unknown safety and full i32 range.
                if (recordFacts) recordExprSafety(expr, SafetyResult::Unknown);
                const AbstractValue val = AbstractValue::fromInt(IntInterval::i32Full());
                if (recordFacts) recordExprValue(expr, val);
                return ExprEval{val, std::move(rhsEval.state)};
            }

            case BinaryOp::BitAnd:
            case BinaryOp::BitXor:
            case BinaryOp::BitOr: {
                const AbstractValue val = AbstractValue::fromInt(IntInterval::i32Full());
                if (recordFacts) recordExprValue(expr, val);
                return ExprEval{val, std::move(rhsEval.state)};
            }

            case BinaryOp::Lt:
            case BinaryOp::Le:
            case BinaryOp::Gt:
            case BinaryOp::Ge: {
                const ProofResult p =
                    evaluateRelationalProof(expr.op, lhsEval.value.asInt(), rhsEval.value.asInt());
                const AbstractValue val = AbstractValue::fromBool(boolDomainFromProof(p));
                if (recordFacts) recordExprValue(expr, val);
                return ExprEval{val, std::move(rhsEval.state)};
            }

            case BinaryOp::Eq:
            case BinaryOp::Ne: {
                BoolDomain resultBool = BoolDomain::Unknown;
                if (lhsEval.value.isInt() && rhsEval.value.isInt()) {
                    const ProofResult p = evaluateRelationalProof(
                        expr.op, lhsEval.value.asInt(), rhsEval.value.asInt());
                    resultBool = boolDomainFromProof(p);
                } else if (lhsEval.value.isBool() && rhsEval.value.isBool()) {
                    resultBool = (expr.op == BinaryOp::Eq)
                                     ? boolEqual(lhsEval.value.asBool(), rhsEval.value.asBool())
                                     : boolNotEqual(lhsEval.value.asBool(), rhsEval.value.asBool());
                }
                const AbstractValue val = AbstractValue::fromBool(resultBool);
                if (recordFacts) recordExprValue(expr, val);
                return ExprEval{val, std::move(rhsEval.state)};
            }

            case BinaryOp::LogicalAnd:
            case BinaryOp::LogicalOr:
                break;
        }
        return ExprEval{AbstractState::topForType(exprBaseType(expr)), std::move(rhsEval.state)};
    }

    ExprEval analyzeCallExpr(const CallExpr& call,
                             AbstractState state,
                             ArithmeticMode mode,
                             bool recordFacts) {
        for (const auto& arg : call.args) {
            ExprEval argEval = analyzeExpr(*arg, std::move(state), mode, recordFacts);
            state = std::move(argEval.state);
            if (!state.isReachable()) {
                return ExprEval{AbstractState::bottomForType(exprBaseType(call)), std::move(state)};
            }
        }
        // Interprocedural contract propagation is not implemented yet: conservatively return Top.
        const Type retType = exprBaseType(call);
        const AbstractValue val =
            (retType == Type::Void) ? AbstractValue::fromInt(IntInterval::top())
                                    : AbstractState::topForType(retType);
        if (recordFacts && retType != Type::Void) {
            recordExprValue(call, val);
        }
        return ExprEval{val, std::move(state)};
    }

    ExprEval analyzeCodeBlockExpr(const CodeBlockExpr& expr, AbstractState outerState) {
        const Type retType = exprBaseType(expr);

        // Snapshot outer state; do not allow inner CodeBlock failures to kill outer reachability
        // until demand analysis is implemented.
        ++inCodeBlockDepth_;
        codeBlockReturnAccumulators_.emplace_back();

        (void)analyzeBlock(*expr.body, outerState);

        std::optional<AbstractValue> retVal = codeBlockReturnAccumulators_.back();
        codeBlockReturnAccumulators_.pop_back();
        --inCodeBlockDepth_;

        const AbstractValue resultVal =
            retVal.has_value() ? *retVal : AbstractState::topForType(retType);
        recordExprValue(expr, resultVal);
        return ExprEval{resultVal, std::move(outerState)};
    }

    ExprEval analyzeInExpr(const InExpr& expr,
                           AbstractState state,
                           ArithmeticMode mode,
                           bool recordFacts) {
        ExprEval valEval = analyzeExpr(*expr.value, std::move(state), mode, recordFacts);
        if (!valEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom), std::move(valEval.state)};
        }

        const auto* range = dynamic_cast<const RangeExpr*>(expr.domain.get());
        if (!range) {
            const AbstractValue unknown = AbstractValue::fromBool(BoolDomain::Unknown);
            if (recordFacts) recordExprValue(expr, unknown);
            return ExprEval{unknown, std::move(valEval.state)};
        }

        ExprEval startEval = analyzeExpr(*range->start, std::move(valEval.state), mode, recordFacts);
        if (!startEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom), std::move(startEval.state)};
        }

        ExprEval endEval = analyzeExpr(*range->end, std::move(startEval.state), mode, recordFacts);
        if (!endEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom), std::move(endEval.state)};
        }

        const ProofResult p = proveInRange(valEval.value.asInt(),
                                           startEval.value.asInt(),
                                           endEval.value.asInt(),
                                           range->isInclusive);
        const AbstractValue res = AbstractValue::fromBool(boolDomainFromProof(p));
        if (recordFacts) recordExprValue(expr, res);
        return ExprEval{res, std::move(endEval.state)};
    }

    ExprEval analyzeChainedComparisonExpr(const ChainedComparisonExpr& expr,
                                          AbstractState state,
                                          ArithmeticMode mode,
                                          bool recordFacts) {
        if (expr.operands.size() < 2 || expr.ops.size() + 1 != expr.operands.size()) {
            const AbstractValue unknown = AbstractValue::fromBool(BoolDomain::Unknown);
            if (recordFacts) recordExprValue(expr, unknown);
            return ExprEval{unknown, std::move(state)};
        }

        // Evaluate each operand at most once, left-to-right, short-circuiting on proven false.
        ExprEval prevEval = analyzeExpr(*expr.operands[0], std::move(state), mode, recordFacts);
        if (!prevEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom), std::move(prevEval.state)};
        }

        AbstractState activeState = std::move(prevEval.state);
        AbstractValue prevVal = std::move(prevEval.value);
        AbstractState falseStates = AbstractState::unreachable();
        BoolDomain resultBool = BoolDomain::Bottom;

        for (std::size_t i = 0; i < expr.ops.size(); ++i) {
            ExprEval nextEval =
                analyzeExpr(*expr.operands[i + 1], std::move(activeState), mode, recordFacts);
            if (!nextEval.state.isReachable()) {
                activeState = AbstractState::unreachable();
                break;
            }

            const ProofResult stepProof =
                evaluateRelationalProof(expr.ops[i], prevVal.asInt(), nextEval.value.asInt());

            if (stepProof == ProofResult::Disproven) {
                falseStates = AbstractState::join(falseStates, nextEval.state);
                resultBool = boolJoin(resultBool, BoolDomain::False);
                activeState = AbstractState::unreachable();
                break;
            }

            if (stepProof == ProofResult::Unknown) {
                AbstractState stepFalse = refineComparisonPair(
                    nextEval.state, *expr.operands[i], expr.ops[i], *expr.operands[i + 1], false);
                if (stepFalse.isReachable()) {
                    falseStates = AbstractState::join(falseStates, stepFalse);
                    resultBool = boolJoin(resultBool, BoolDomain::False);
                }
            }

            activeState = refineComparisonPair(
                nextEval.state, *expr.operands[i], expr.ops[i], *expr.operands[i + 1], true);
            prevVal = std::move(nextEval.value);
            if (!activeState.isReachable()) {
                break;
            }
        }

        if (activeState.isReachable()) {
            resultBool = boolJoin(resultBool, BoolDomain::True);
        }

        AbstractState finalState = AbstractState::join(falseStates, activeState);
        const AbstractValue res = AbstractValue::fromBool(resultBool);
        if (recordFacts) recordExprValue(expr, res);
        return ExprEval{res, std::move(finalState)};
    }

    // ------------------------------------------------------------------------
    // Condition Refinement (pure read-only queries: recordFacts = false)
    // ------------------------------------------------------------------------

    AbstractState refineComparisonPair(const AbstractState& state,
                                       const Expr& lhsExpr,
                                       BinaryOp op,
                                       const Expr& rhsExpr,
                                       bool assumeTrue) {
        if (!state.isReachable()) {
            return state;
        }
        const BinaryOp effectiveOp = assumeTrue ? op : negateComparison(op);

        const ExprEval lhsEval =
            analyzeExpr(lhsExpr, state, ArithmeticMode::CheckedFixedWidth, /*recordFacts=*/false);
        const ExprEval rhsEval =
            analyzeExpr(rhsExpr, state, ArithmeticMode::CheckedFixedWidth, /*recordFacts=*/false);
        if (!lhsEval.value.isInt() || !rhsEval.value.isInt()) {
            return state;
        }

        const ProofResult check =
            evaluateRelationalProof(effectiveOp, lhsEval.value.asInt(), rhsEval.value.asInt());
        if (check == ProofResult::Disproven) {
            return AbstractState::unreachable();
        }

        AbstractState refined = state;
        if (const auto* lhsName = dynamic_cast<const NameExpr*>(&lhsExpr)) {
            const auto it = sema_.nameBindings.find(lhsName);
            if (it != sema_.nameBindings.end()) {
                const auto constraint =
                    impliedConstraintForLhs(effectiveOp, lhsEval.value.asInt(), rhsEval.value.asInt());
                if (constraint.has_value()) {
                    refined.refine(it->second, Type::I32, AbstractValue::fromInt(*constraint));
                }
            }
        }

        if (refined.isReachable()) {
            if (const auto* rhsName = dynamic_cast<const NameExpr*>(&rhsExpr)) {
                const auto it = sema_.nameBindings.find(rhsName);
                if (it != sema_.nameBindings.end()) {
                    const BinaryOp flipped = flipComparison(effectiveOp);
                    const auto constraint =
                        impliedConstraintForLhs(flipped, rhsEval.value.asInt(), lhsEval.value.asInt());
                    if (constraint.has_value()) {
                        refined.refine(it->second, Type::I32, AbstractValue::fromInt(*constraint));
                    }
                }
            }
        }

        return refined;
    }

    AbstractState refineCondition(const AbstractState& state, const Expr& cond, bool assumeTrue) {
        if (!state.isReachable()) {
            return state;
        }

        if (const auto* boolExpr = dynamic_cast<const BoolExpr*>(&cond)) {
            return (boolExpr->value == assumeTrue) ? state : AbstractState::unreachable();
        }

        if (const auto* nameExpr = dynamic_cast<const NameExpr*>(&cond)) {
            const auto it = sema_.nameBindings.find(nameExpr);
            if (it == sema_.nameBindings.end()) {
                return state;
            }
            AbstractState refined = state;
            refined.refine(it->second, Type::Bool, AbstractValue::fromBool(boolFromConstant(assumeTrue)));
            return refined;
        }

        if (const auto* unary = dynamic_cast<const UnaryExpr*>(&cond)) {
            if (unary->op == UnaryOp::LogicalNot) {
                return refineCondition(state, *unary->operand, !assumeTrue);
            }
            return state;
        }

        if (const auto* binary = dynamic_cast<const BinaryExpr*>(&cond)) {
            if (binary->op == BinaryOp::LogicalAnd) {
                if (assumeTrue) {
                    AbstractState s = refineCondition(state, *binary->left, true);
                    return refineCondition(s, *binary->right, true);
                }
                AbstractState leftFalse = refineCondition(state, *binary->left, false);
                AbstractState leftTrueRightFalse =
                    refineCondition(refineCondition(state, *binary->left, true), *binary->right, false);
                return AbstractState::join(leftFalse, leftTrueRightFalse);
            }

            if (binary->op == BinaryOp::LogicalOr) {
                if (!assumeTrue) {
                    AbstractState s = refineCondition(state, *binary->left, false);
                    return refineCondition(s, *binary->right, false);
                }
                AbstractState leftTrue = refineCondition(state, *binary->left, true);
                AbstractState leftFalseRightTrue =
                    refineCondition(refineCondition(state, *binary->left, false), *binary->right, true);
                return AbstractState::join(leftTrue, leftFalseRightTrue);
            }

            switch (binary->op) {
                case BinaryOp::Lt:
                case BinaryOp::Le:
                case BinaryOp::Gt:
                case BinaryOp::Ge:
                case BinaryOp::Eq:
                case BinaryOp::Ne:
                    return refineComparisonPair(state, *binary->left, binary->op, *binary->right, assumeTrue);
                default:
                    return state;
            }
        }

        if (const auto* inExpr = dynamic_cast<const InExpr*>(&cond)) {
            const auto* range = dynamic_cast<const RangeExpr*>(inExpr->domain.get());
            if (!range) {
                return state;
            }

            const ExprEval valEval = analyzeExpr(
                *inExpr->value, state, ArithmeticMode::CheckedFixedWidth, /*recordFacts=*/false);
            const ExprEval startEval = analyzeExpr(
                *range->start, state, ArithmeticMode::CheckedFixedWidth, /*recordFacts=*/false);
            const ExprEval endEval = analyzeExpr(
                *range->end, state, ArithmeticMode::CheckedFixedWidth, /*recordFacts=*/false);

            if (!valEval.value.isInt() || !startEval.value.isInt() || !endEval.value.isInt()) {
                return state;
            }

            const ProofResult p = proveInRange(valEval.value.asInt(),
                                               startEval.value.asInt(),
                                               endEval.value.asInt(),
                                               range->isInclusive);
            if (assumeTrue && p == ProofResult::Disproven) {
                return AbstractState::unreachable();
            }
            if (!assumeTrue && p == ProofResult::Proven) {
                return AbstractState::unreachable();
            }

            if (assumeTrue) {
                if (const auto* nameExpr = dynamic_cast<const NameExpr*>(inExpr->value.get())) {
                    const auto it = sema_.nameBindings.find(nameExpr);
                    if (it != sema_.nameBindings.end()) {
                        std::optional<MathInt> upper = endEval.value.asInt().upper();
                        if (!range->isInclusive && upper.has_value()) {
                            upper = MathInt::trySub(*upper, MathInt(1));
                        }
                        const IntInterval constraint =
                            IntInterval::range(startEval.value.asInt().lower(), upper);
                        AbstractState refined = state;
                        refined.refine(it->second, Type::I32, AbstractValue::fromInt(constraint));
                        return refined;
                    }
                }
            }
            return state;
        }

        if (const auto* chain = dynamic_cast<const ChainedComparisonExpr*>(&cond)) {
            if (assumeTrue) {
                AbstractState refined = state;
                for (std::size_t i = 0; i < chain->ops.size() && refined.isReachable(); ++i) {
                    refined = refineComparisonPair(
                        refined, *chain->operands[i], chain->ops[i], *chain->operands[i + 1], true);
                }
                return refined;
            }

            // When assuming a chain is false, only mark unreachable if every link is proven true.
            bool allProven = true;
            for (std::size_t i = 0; i < chain->ops.size(); ++i) {
                const ExprEval l = analyzeExpr(
                    *chain->operands[i], state, ArithmeticMode::CheckedFixedWidth, /*recordFacts=*/false);
                const ExprEval r = analyzeExpr(
                    *chain->operands[i + 1], state, ArithmeticMode::CheckedFixedWidth, /*recordFacts=*/false);
                if (!l.value.isInt() || !r.value.isInt() ||
                    evaluateRelationalProof(chain->ops[i], l.value.asInt(), r.value.asInt()) !=
                        ProofResult::Proven) {
                    allProven = false;
                    break;
                }
            }
            return allProven ? AbstractState::unreachable() : state;
        }

        return state;
    }

    const Program& program_;
    const SemaResult& sema_;
    FactAnalysisResult result_;
    std::optional<AbstractValue> currentReturnAccumulator_;
    std::vector<std::optional<AbstractValue>> codeBlockReturnAccumulators_;
    int inCodeBlockDepth_ = 0;
};

}  // namespace

FactAnalysisResult analyzeFacts(const ParseResult& parseResult, const SemaResult& semaResult) {
    FactAnalysisResult result;
    if (!parseResult.ok()) {
        result.diagnostics.push_back(FactDiagnostic{
            FactDiagnosticKind::Error,
            "cannot run fact analysis: input contains syntax errors",
            parseResult.error->offset,
        });
        return result;
    }
    if (!semaResult.ok()) {
        result.diagnostics.push_back(FactDiagnostic{
            FactDiagnosticKind::Error,
            "cannot run fact analysis: input contains semantic errors",
            semaResult.errors.front().offset,
        });
        return result;
    }

    FactAnalyzer analyzer(parseResult.program, semaResult);
    return analyzer.run();
}

}  // namespace yurion
