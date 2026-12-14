#include "fact_analysis.hpp"
#include "code_demand.hpp"

#include <algorithm>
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

TrackedValue AbstractState::getTracked(SymbolId id, Type type) const {
    if (!reachable_) {
        return TrackedValue{bottomForType(type), FactOrigin::None};
    }
    const auto it = bindings_.find(id);
    if (it != bindings_.end()) {
        return it->second;
    }
    return TrackedValue{topForType(type), FactOrigin::Type};
}

AbstractValue AbstractState::get(SymbolId id, Type type) const {
    return getTracked(id, type).value;
}

FactOriginMask AbstractState::getOrigins(SymbolId id, Type type) const {
    return getTracked(id, type).origins;
}

void AbstractState::set(SymbolId id, AbstractValue value, FactOriginMask origins) {
    setTracked(id, TrackedValue{std::move(value), origins});
}

void AbstractState::setTracked(SymbolId id, TrackedValue tracked) {
    if (!reachable_) {
        return;
    }
    if (tracked.value.isBottom()) {
        setUnreachable();
        return;
    }
    bindings_.insert_or_assign(id, std::move(tracked));
}

void AbstractState::refine(SymbolId id,
                           Type type,
                           const AbstractValue& constraint,
                           FactOriginMask addedOrigins) {
    if (!reachable_) {
        return;
    }
    const TrackedValue current = getTracked(id, type);
    const auto narrowed = AbstractValue::meet(current.value, constraint);
    if (!narrowed.has_value()) {
        return;
    }
    if (narrowed->isBottom()) {
        setUnreachable();
        return;
    }
    bindings_.insert_or_assign(id, TrackedValue{*narrowed, current.origins | addedOrigins});
}

void AbstractState::clear(SymbolId id) {
    bindings_.erase(id);
}

bool AbstractState::hasBinding(SymbolId id) const {
    return bindings_.find(id) != bindings_.end();
}

namespace {
TrackedValue implicitTopLike(const AbstractValue& sample);
}

AbstractState AbstractState::join(const AbstractState& a, const AbstractState& b) {
    if (!a.reachable_) return b;
    if (!b.reachable_) return a;

    AbstractState out = AbstractState::reachable();
    auto joinMissing = [&](SymbolId id, const TrackedValue& present) {
        TrackedValue top = implicitTopLike(present.value);
        top.origins |= present.origins;
        out.bindings_.emplace(id, top);
    };
    for (const auto& [id, trackedA] : a.bindings_) {
        const auto itB = b.bindings_.find(id);
        if (itB == b.bindings_.end()) {
            joinMissing(id, trackedA);
            continue;
        }
        const auto joined = AbstractValue::join(trackedA.value, itB->second.value);
        if (joined.has_value()) {
            out.bindings_.emplace(id, TrackedValue{*joined, trackedA.origins | itB->second.origins});
        }
    }
    for (const auto& [id, trackedB] : b.bindings_) {
        if (!a.hasBinding(id)) joinMissing(id, trackedB);
    }
    return out;
}

AbstractState AbstractState::meet(const AbstractState& a, const AbstractState& b) {
    if (!a.reachable_ || !b.reachable_) {
        return AbstractState::unreachable();
    }

    AbstractState out = AbstractState::reachable();
    for (const auto& [id, trackedA] : a.bindings_) {
        const auto itB = b.bindings_.find(id);
        if (itB == b.bindings_.end()) {
            out.bindings_.emplace(id, trackedA);
            continue;
        }
        const auto met = AbstractValue::meet(trackedA.value, itB->second.value);
        if (!met.has_value()) {
            continue;
        }
        if (met->isBottom()) {
            return AbstractState::unreachable();
        }
        out.bindings_.emplace(id, TrackedValue{*met, trackedA.origins | itB->second.origins});
    }
    for (const auto& [id, trackedB] : b.bindings_) {
        if (out.bindings_.find(id) == out.bindings_.end()) {
            out.bindings_.emplace(id, trackedB);
        }
    }
    return out;
}

namespace {

TrackedValue implicitTopLike(const AbstractValue& sample) {
    if (sample.isBool()) {
        return TrackedValue{AbstractValue::fromBool(BoolDomain::Unknown), FactOrigin::Type};
    }
    return TrackedValue{AbstractValue::fromInt(IntInterval::i32Full()), FactOrigin::Type};
}

bool valueSubsumes(const AbstractValue& a, const AbstractValue& b) {
    if (a.isInt() && b.isInt()) {
        return a.asInt().contains(b.asInt());
    }
    if (a.isBool() && b.isBool()) {
        return a.asBool() == BoolDomain::Unknown || b.asBool() == BoolDomain::Bottom ||
               a.asBool() == b.asBool();
    }
    return false;
}

bool trackedSubsumes(const TrackedValue& a, const TrackedValue& b) {
    return valueSubsumes(a.value, b.value) && ((a.origins & b.origins) == b.origins);
}

}  // namespace

AbstractState AbstractState::widen(const AbstractState& prev, const AbstractState& next) {
    if (!prev.reachable_) return next;
    if (!next.reachable_) return prev;

    AbstractState out = AbstractState::reachable();
    std::unordered_set<SymbolId> allIds;
    allIds.reserve(prev.bindings_.size() + next.bindings_.size());
    for (const auto& [id, _] : prev.bindings_) allIds.insert(id);
    for (const auto& [id, _] : next.bindings_) allIds.insert(id);

    const IntInterval i32Limit = IntInterval::i32Full();
    for (const SymbolId id : allIds) {
        const auto itP = prev.bindings_.find(id);
        const auto itN = next.bindings_.find(id);
        const AbstractValue& sample =
            (itP != prev.bindings_.end()) ? itP->second.value : itN->second.value;
        const TrackedValue tP =
            (itP != prev.bindings_.end()) ? itP->second : implicitTopLike(sample);
        const TrackedValue tN =
            (itN != next.bindings_.end()) ? itN->second : implicitTopLike(sample);

        const FactOriginMask origins = tP.origins | tN.origins;
        if (tP.value.isInt() && tN.value.isInt()) {
            const IntInterval widened =
                IntInterval::widen(tP.value.asInt(), tN.value.asInt(), i32Limit);
            out.bindings_.emplace(id, TrackedValue{AbstractValue::fromInt(widened), origins});
        } else if (tP.value.isBool() && tN.value.isBool()) {
            const BoolDomain joined = boolJoin(tP.value.asBool(), tN.value.asBool());
            out.bindings_.emplace(id, TrackedValue{AbstractValue::fromBool(joined), origins});
        }
    }
    return out;
}

AbstractState AbstractState::narrow(const AbstractState& prev, const AbstractState& next) {
    if (!prev.reachable_ || !next.reachable_) {
        return AbstractState::unreachable();
    }

    AbstractState out = AbstractState::reachable();
    std::unordered_set<SymbolId> allIds;
    allIds.reserve(prev.bindings_.size() + next.bindings_.size());
    for (const auto& [id, _] : prev.bindings_) allIds.insert(id);
    for (const auto& [id, _] : next.bindings_) allIds.insert(id);

    const IntInterval i32Limit = IntInterval::i32Full();
    for (const SymbolId id : allIds) {
        const auto itP = prev.bindings_.find(id);
        const auto itN = next.bindings_.find(id);
        const AbstractValue& sample =
            (itP != prev.bindings_.end()) ? itP->second.value : itN->second.value;
        const TrackedValue tP =
            (itP != prev.bindings_.end()) ? itP->second : implicitTopLike(sample);
        const TrackedValue tN =
            (itN != next.bindings_.end()) ? itN->second : implicitTopLike(sample);

        const FactOriginMask origins = tP.origins | tN.origins;
        if (tP.value.isInt() && tN.value.isInt()) {
            const IntInterval narrowed =
                IntInterval::narrow(tP.value.asInt(), tN.value.asInt(), i32Limit);
            if (narrowed.isBottom()) {
                return AbstractState::unreachable();
            }
            out.bindings_.emplace(id, TrackedValue{AbstractValue::fromInt(narrowed), origins});
        } else if (tP.value.isBool() && tN.value.isBool()) {
            const BoolDomain met = boolMeet(tP.value.asBool(), tN.value.asBool());
            if (met == BoolDomain::Bottom) {
                return AbstractState::unreachable();
            }
            out.bindings_.emplace(id, TrackedValue{AbstractValue::fromBool(met), origins});
        }
    }
    return out;
}

bool AbstractState::subsumes(const AbstractState& a, const AbstractState& b) {
    if (!b.reachable_) return true;
    if (!a.reachable_) return false;

    for (const auto& [id, trackedA] : a.bindings_) {
        const auto itB = b.bindings_.find(id);
        const TrackedValue trackedB =
            (itB != b.bindings_.end()) ? itB->second : implicitTopLike(trackedA.value);
        if (!trackedSubsumes(trackedA, trackedB)) {
            return false;
        }
    }
    for (const auto& [id, trackedB] : b.bindings_) {
        if (a.bindings_.find(id) != a.bindings_.end()) {
            continue;
        }
        const TrackedValue trackedA = implicitTopLike(trackedB.value);
        if (!trackedSubsumes(trackedA, trackedB)) {
            return false;
        }
    }
    return true;
}

bool AbstractState::equals(const AbstractState& a, const AbstractState& b) {
    return subsumes(a, b) && subsumes(b, a);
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
    FactOriginMask origins = FactOrigin::None;
    AbstractState state;
    // False if an unsupported, undefined, or budget-exceeded subexpression was
    // encountered in ExactMath mode; prevents false proofs such as `(1 / 0) * 0 == 0`.
    bool contractExprValid = true;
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

MathInt clampMathInt(const MathInt& val, const MathInt& lo, const MathInt& hi) {
    if (val < lo) return lo;
    if (val > hi) return hi;
    return val;
}

class FactAnalyzer {
public:
    FactAnalyzer(const Program& program, const SemaResult& sema, LoopAnalysisBudget budget,
                 const CodeDemandGraph& demand)
        : program_(program), sema_(sema), budget_(budget), demand_(demand) {
        for (LoopId i = 0; i < demand.loops.size(); ++i)
            loops_.emplace(demand.loops[i].statement, i);
        for (const auto& control : demand.controls)
            for (const auto& step : control.steps)
                if (step.branch && !step.requiredOnReach) optionalBranches_.insert(step.branch);
    }

    FactAnalysisResult run() {
        const std::size_t n = sema_.functions.size();
        fnDecls_.assign(n, nullptr);
        ensuresVerified_.assign(n, false);
        ensuresDependencyOrigins_.assign(n, FactOrigin::None);
        inCyclicScc_.assign(n, false);

        for (const FunctionDecl& fn : program_.functions) {
            const auto it = sema_.functionIndices.find(&fn);
            if (it != sema_.functionIndices.end()) {
                fnDecls_[it->second] = &fn;
            }
        }

        // Build call graph and compute SCCs via Tarjan's algorithm (reverse topological order:
        // callees are emitted before callers).
        std::vector<std::vector<std::size_t>> callGraph(n);
        for (std::size_t i = 0; i < n; ++i) {
            if (fnDecls_[i]) {
                collectCallsInFunction(*fnDecls_[i], callGraph[i]);
            }
        }

        std::vector<std::vector<std::size_t>> sccs = computeTarjanSccs(callGraph);

        for (const auto& scc : sccs) {
            bool cyclic = (scc.size() > 1);
            if (scc.size() == 1) {
                const std::size_t u = scc[0];
                for (const std::size_t v : callGraph[u]) {
                    if (v == u) {
                        cyclic = true;
                        break;
                    }
                }
            }

            if (cyclic) {
                for (const std::size_t u : scc) {
                    inCyclicScc_[u] = true;
                    ensuresVerified_[u] = false;
                }
                for (const std::size_t u : scc) {
                    if (fnDecls_[u]) {
                        analyzeFunction(*fnDecls_[u], u);
                        result_.ensuresVerified[fnDecls_[u]] = false;
                    }
                }
            } else {
                const std::size_t u = scc[0];
                if (fnDecls_[u]) {
                    const bool verified = analyzeFunction(*fnDecls_[u], u);
                    ensuresVerified_[u] = verified;
                    result_.ensuresVerified[fnDecls_[u]] = verified;
                }
            }
        }

        result_.analyzedFunctions = program_.functions.data();
        result_.analyzedFunctionCount = program_.functions.size();
        result_.recordedObligations = result_.obligations.size();
        return std::move(result_);
    }

private:
    // One traversal also reaches Code blocks nested in skipped expressions.
    struct Calls {
        std::vector<std::size_t>* targets;
        FactAnalysisResult* unreachable;
    };

    void collectCallsInExpr(const Expr& expr, Calls& out) const {
        if (const auto* call = dynamic_cast<const CallExpr*>(&expr)) {
            const auto it = sema_.callTargets.find(call);
            if (it != sema_.callTargets.end()) {
                if (out.targets) out.targets->push_back(it->second);
                if (out.unreachable) out.unreachable->unreachableCalls.insert(call);
            }
            for (const auto& arg : call->args) {
                collectCallsInExpr(*arg, out);
            }
            return;
        }
        if (const auto* unary = dynamic_cast<const UnaryExpr*>(&expr)) {
            collectCallsInExpr(*unary->operand, out);
        } else if (const auto* binary = dynamic_cast<const BinaryExpr*>(&expr)) {
            collectCallsInExpr(*binary->left, out);
            collectCallsInExpr(*binary->right, out);
        } else if (const auto* range = dynamic_cast<const RangeExpr*>(&expr)) {
            collectCallsInExpr(*range->start, out);
            collectCallsInExpr(*range->end, out);
        } else if (const auto* inExpr = dynamic_cast<const InExpr*>(&expr)) {
            collectCallsInExpr(*inExpr->value, out);
            collectCallsInExpr(*inExpr->domain, out);
        } else if (const auto* chain = dynamic_cast<const ChainedComparisonExpr*>(&expr)) {
            for (const auto& op : chain->operands) {
                collectCallsInExpr(*op, out);
            }
        } else if (const auto* codeBlk = dynamic_cast<const CodeBlockExpr*>(&expr)) {
            collectCallsInStmt(*codeBlk->body, out);
        }
    }

    void collectCallsInStmt(const Stmt& stmt, Calls& out) const {
        if (out.unreachable) out.unreachable->stmtReachable.try_emplace(&stmt, false);
        if (const auto* block = dynamic_cast<const BlockStmt*>(&stmt)) {
            for (const auto& s : block->statements) {
                collectCallsInStmt(*s, out);
            }
        } else if (const auto* decl = dynamic_cast<const VarDeclStmt*>(&stmt)) {
            collectCallsInExpr(*decl->initializer, out);
        } else if (const auto* assign = dynamic_cast<const AssignStmt*>(&stmt)) {
            collectCallsInExpr(*assign->value, out);
        } else if (const auto* ret = dynamic_cast<const ReturnStmt*>(&stmt)) {
            if (ret->value) collectCallsInExpr(*ret->value, out);
        } else if (const auto* ifStmt = dynamic_cast<const IfStmt*>(&stmt)) {
            collectCallsInExpr(*ifStmt->condition, out);
            collectCallsInStmt(*ifStmt->thenBranch, out);
            if (ifStmt->elseBranch) collectCallsInStmt(*ifStmt->elseBranch, out);
        } else if (const auto* forCond = dynamic_cast<const ForCondStmt*>(&stmt)) {
            collectCallsInExpr(*forCond->condition, out);
            collectCallsInStmt(*forCond->body, out);
        } else if (const auto* forIn = dynamic_cast<const ForInStmt*>(&stmt)) {
            collectCallsInExpr(*forIn->iterable, out);
            collectCallsInStmt(*forIn->body, out);
        } else if (const auto* forInf = dynamic_cast<const ForInfiniteStmt*>(&stmt)) {
            collectCallsInStmt(*forInf->body, out);
        } else if (const auto* callStmt = dynamic_cast<const CallStmt*>(&stmt)) {
            collectCallsInExpr(*callStmt->call, out);
        } else if (const auto* contractStmt = dynamic_cast<const ContractStmt*>(&stmt)) {
            collectCallsInExpr(*contractStmt->predicate, out);
        }
    }

    void collectCallsInFunction(const FunctionDecl& fn, std::vector<std::size_t>& indices) const {
        Calls out{&indices, nullptr};
        for (const auto& clause : fn.contracts) {
            collectCallsInExpr(*clause.predicate, out);
        }
        if (fn.body) {
            collectCallsInStmt(*fn.body, out);
        }
    }

    static std::vector<std::vector<std::size_t>> computeTarjanSccs(
        const std::vector<std::vector<std::size_t>>& graph) {
        const std::size_t n = graph.size();
        std::vector<int> index(n, -1);
        std::vector<int> lowlink(n, 0);
        std::vector<bool> onStack(n, false);
        std::vector<std::size_t> stack;
        std::vector<std::vector<std::size_t>> sccs;
        int nextIndex = 0;

        auto strongConnect = [&](auto& self, std::size_t v) -> void {
            index[v] = lowlink[v] = nextIndex++;
            stack.push_back(v);
            onStack[v] = true;

            for (const std::size_t w : graph[v]) {
                if (index[w] == -1) {
                    self(self, w);
                    lowlink[v] = std::min(lowlink[v], lowlink[w]);
                } else if (onStack[w]) {
                    lowlink[v] = std::min(lowlink[v], index[w]);
                }
            }

            if (lowlink[v] == index[v]) {
                std::vector<std::size_t> comp;
                while (true) {
                    const std::size_t w = stack.back();
                    stack.pop_back();
                    onStack[w] = false;
                    comp.push_back(w);
                    if (w == v) break;
                }
                sccs.push_back(std::move(comp));
            }
        };

        for (std::size_t i = 0; i < n; ++i) {
            if (index[i] == -1) {
                strongConnect(strongConnect, i);
            }
        }
        return sccs;
    }

    struct DryRunGuard {
        bool& flag;
        bool previous;
        explicit DryRunGuard(bool& f) : flag(f), previous(f) { flag = false; }
        ~DryRunGuard() { flag = previous; }
    };

    void addDiagnostic(FactDiagnosticKind kind, std::string message, std::size_t offset) {
        if (!commitResults_) return;
        result_.diagnostics.push_back(FactDiagnostic{kind, std::move(message), offset});
    }

    void addObligation(VerificationObligation ob) {
        if (!commitResults_) return;
        result_.obligations.push_back(std::move(ob));
    }

    Type exprBaseType(const Expr& expr) const {
        const auto it = sema_.exprTypes.find(&expr);
        return it != sema_.exprTypes.end() ? it->second.base : Type::Error;
    }

    bool exprInCodeContext(const Expr& expr) const {
        const auto it = sema_.exprContexts.find(&expr);
        return it != sema_.exprContexts.end() && it->second == EvalContext::Code;
    }

    void recordExprValue(const Expr& expr, const AbstractValue& val, FactOriginMask origins) {
        if (!commitResults_) return;
        const auto it = result_.exprValues.find(&expr);
        if (it == result_.exprValues.end()) {
            result_.exprValues.emplace(&expr, val);
        } else {
            const auto joined = AbstractValue::join(it->second, val);
            if (joined.has_value()) {
                it->second = *joined;
            }
        }
        result_.exprOrigins[&expr] |= origins;
    }

    void recordExprSafety(const Expr& expr, SafetyResult safety) {
        if (!commitResults_) return;
        const auto it = result_.exprSafety.find(&expr);
        if (it == result_.exprSafety.end()) {
            result_.exprSafety.emplace(&expr, safety);
        } else if (it->second != safety) {
            it->second = SafetyResult::Unknown;
        }
    }

    void recordCheckedResult(const Expr& expr, const CheckedIntResult& checked) {
        if (!commitResults_) return;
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
        if (!commitResults_) return;
        const auto it = result_.stmtSafety.find(&stmt);
        if (it == result_.stmtSafety.end()) {
            result_.stmtSafety.emplace(&stmt, safety);
        } else if (it->second != safety) {
            it->second = SafetyResult::Unknown;
        }
    }

    void markStmtReachable(const Stmt& stmt, bool isReachable) {
        if (!commitResults_) return;
        const auto it = result_.stmtReachable.find(&stmt);
        if (it == result_.stmtReachable.end()) {
            result_.stmtReachable.emplace(&stmt, isReachable);
        } else if (isReachable) {
            it->second = true;
        }
    }

    void markSkippedOperand(const Expr& expr) {
        if (!commitResults_) return;
        Calls skipped{nullptr, &result_};
        collectCallsInExpr(expr, skipped);
    }

    void markSubtreeUnreachable(const Stmt& stmt) {
        if (!commitResults_) return;
        Calls skipped{nullptr, &result_};
        collectCallsInStmt(stmt, skipped);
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

    // Evaluates a contract predicate in exact mathematical integer semantics.
    // Returns ProofResult and dependency origins.
    std::pair<ProofResult, FactOriginMask> evaluateContractPredicate(
        const Expr& predicate,
        const AbstractState& state,
        bool recordFacts) {
        if (!state.isReachable()) {
            return {ProofResult::Unknown, FactOrigin::None};
        }
        const ExprEval eval =
            analyzeExpr(predicate, state, ArithmeticMode::ExactMath, recordFacts);
        if (!eval.contractExprValid || (eval.origins & FactOrigin::Conditional)) {
            return {ProofResult::Unknown, eval.origins};
        }
        if (!eval.value.isBool()) {
            return {ProofResult::Unknown, eval.origins};
        }
        const BoolDomain b = eval.value.asBool();
        if (b == BoolDomain::Bottom) {
            // Do not propagate Bottom as ordinary True unless the state itself was unreachable.
            return {ProofResult::Unknown, eval.origins};
        }
        return {proofFromBoolDomain(b), eval.origins};
    }

    bool analyzeFunction(const FunctionDecl& fn, std::size_t fnIndex) {
        const FunctionInfo& fnInfo = sema_.functions[fnIndex];

        currentFn_ = &fn;
        const auto diagnosticsBefore = result_.diagnostics.size();
        currentFnIndex_ = fnIndex;
        currentFnEnsuresOk_ = true;
        conditionalFunction_ = false;
        currentFnEnsuresOrigins_ = FactOrigin::None;
        currentReturnAccumulator_.reset();
        inCodeBlockDepth_ = fn.isCode ? 1 : 0;

        AbstractState state = AbstractState::reachable();
        for (const SymbolId paramId : fnInfo.paramSymbols) {
            const SymbolInfo& sym = sema_.symbols[paramId];
            state.set(paramId, AbstractState::topForType(sym.baseType), FactOrigin::Type);
        }

        // Establish entry facts from `requires` clauses in exact math context.
        for (const ContractClause& clause : fn.contracts) {
            if (clause.kind != ContractClauseKind::Requires) {
                continue;
            }
            const auto [proof, depOrigins] =
                evaluateContractPredicate(*clause.predicate, state, /*recordFacts=*/true);
            if (proof == ProofResult::Disproven) {
                addDiagnostic(FactDiagnosticKind::Warning,
                              "'requires' clause on '" + std::string(fn.name) +
                                  "' is unsatisfiable",
                              clause.offset);
            }
            state = refineCondition(state,
                                    *clause.predicate,
                                    /*assumeTrue=*/true,
                                    ArithmeticMode::ExactMath,
                                    FactOrigin::Requires | depOrigins);
        }

        if (fn.body) {
            state = analyzeBlock(*fn.body, std::move(state));
            result_.normalFallthrough[&fn] = state.isReachable();

            // For void functions with `ensures` that fall through normally at end of body.
            if (fnInfo.returnType == Type::Void && state.isReachable()) {
                verifyEnsuresOnReturn(fn, state, std::nullopt, fn.offset);
            }
        }

        if (currentReturnAccumulator_.has_value()) {
            result_.functionReturnValues.emplace(&fn, *currentReturnAccumulator_);
        }

        if (conditionalFunction_ || !currentReturnAccumulator_)
            conditionalFunctions_.insert(&fn);
        const bool verified = currentFnEnsuresOk_ && !inCyclicScc_[fnIndex] &&
            std::none_of(result_.diagnostics.begin() + diagnosticsBefore, result_.diagnostics.end(),
                         [](const auto& d) { return d.kind == FactDiagnosticKind::Error; });
        ensuresDependencyOrigins_[fnIndex] = currentFnEnsuresOrigins_;
        result_.functionEnsuresOrigins[&fn] = currentFnEnsuresOrigins_;
        inCodeBlockDepth_ = 0;
        currentFn_ = nullptr;
        return verified;
    }

    void verifyEnsuresOnReturn(const FunctionDecl& fn,
                               const AbstractState& stateAtReturn,
                               std::optional<TrackedValue> returnVal,
                               std::size_t returnOffset) {
        if (!commitResults_) {
            return;
        }
        bool hasEnsures = false;
        for (const auto& c : fn.contracts) {
            if (c.kind == ContractClauseKind::Ensures) {
                hasEnsures = true;
                break;
            }
        }
        if (!hasEnsures) {
            return;
        }

        AbstractState checkState = stateAtReturn;
        if (returnVal.has_value()) {
            const auto resSymIt = sema_.ensuresResultSymbols.find(&fn);
            if (resSymIt != sema_.ensuresResultSymbols.end()) {
                checkState.setTracked(resSymIt->second, *returnVal);
            }
        }

        for (const ContractClause& clause : fn.contracts) {
            if (clause.kind != ContractClauseKind::Ensures) {
                continue;
            }
            const auto [proof, depOrigins] =
                evaluateContractPredicate(*clause.predicate, checkState, /*recordFacts=*/true);

            if (proof == ProofResult::Proven) {
                currentFnEnsuresOrigins_ |= depOrigins;
                addObligation(VerificationObligation{
                    ObligationKind::EnsuresCheck,
                    ObligationStatus::Proven,
                    clause.predicate.get(),
                    nullptr,
                    nullptr,
                    &fn,
                    depOrigins,
                    returnOffset,
                });
            } else {
                currentFnEnsuresOk_ = false;
                addObligation(VerificationObligation{
                    ObligationKind::EnsuresCheck,
                    ObligationStatus::Failed,
                    clause.predicate.get(),
                    nullptr,
                    nullptr,
                    &fn,
                    depOrigins,
                    returnOffset,
                });
                addDiagnostic(FactDiagnosticKind::Error,
                              "failed to prove 'ensures' postcondition of '" +
                                  std::string(fn.name) + "' on return path",
                              returnOffset);
            }
        }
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
            ExprEval eval =
                analyzeExpr(*callStmt->call, std::move(state), ArithmeticMode::CheckedFixedWidth);
            return std::move(eval.state);
        }
        if (const auto* contractStmt = dynamic_cast<const ContractStmt*>(&stmt)) {
            return analyzeContractStmt(*contractStmt, std::move(state));
        }
        return state;
    }

    AbstractState analyzeContractStmt(const ContractStmt& stmt, AbstractState state) {
        if (stmt.kind != ContractStmtKind::Prove && commitResults_)
            conditionalFunction_ = true;
        if (stmt.kind == ContractStmtKind::Trustme && !conditionalBlocks_.empty())
            conditionalBlocks_.back() = true;
        const auto [proof, depOrigins] =
            evaluateContractPredicate(*stmt.predicate, state, /*recordFacts=*/true);

        switch (stmt.kind) {
            case ContractStmtKind::Prove: {
                if (proof == ProofResult::Proven) {
                    addObligation(VerificationObligation{
                        ObligationKind::ProveCheck,
                        ObligationStatus::Proven,
                        stmt.predicate.get(),
                        &stmt,
                        nullptr,
                        currentFn_,
                        depOrigins,
                        stmt.offset,
                    });
                } else {
                    addObligation(VerificationObligation{
                        ObligationKind::ProveCheck,
                        ObligationStatus::Failed,
                        stmt.predicate.get(),
                        &stmt,
                        nullptr,
                        currentFn_,
                        depOrigins,
                        stmt.offset,
                    });
                    addDiagnostic(FactDiagnosticKind::Error,
                                  "failed to statically prove 'prove' predicate",
                                  stmt.offset);
                }
                return state;
            }

            case ContractStmtKind::Assert: {
                if (proof == ProofResult::Proven) {
                    addObligation(VerificationObligation{
                        ObligationKind::AssertCheck,
                        ObligationStatus::Proven,
                        stmt.predicate.get(),
                        &stmt,
                        nullptr,
                        currentFn_,
                        depOrigins,
                        stmt.offset,
                    });
                    return state;
                }
                if (proof == ProofResult::Disproven) {
                    if (!conditionalBlocks_.empty()) {
                        conditionalBlocks_.back() = true;
                    }
                    addObligation(VerificationObligation{
                        ObligationKind::AssertCheck,
                        ObligationStatus::AlwaysFails,
                        stmt.predicate.get(),
                        &stmt,
                        nullptr,
                        currentFn_,
                        depOrigins,
                        stmt.offset,
                    });
                    return AbstractState::unreachable();
                }

                // Unknown: runtime check required; establish facts only on successful continuation.
                if (!conditionalBlocks_.empty()) {
                    conditionalBlocks_.back() = true;
                }
                addObligation(VerificationObligation{
                    ObligationKind::AssertCheck,
                    ObligationStatus::RuntimeRequired,
                    stmt.predicate.get(),
                    &stmt,
                    nullptr,
                    currentFn_,
                    depOrigins,
                    stmt.offset,
                });
                if (depOrigins & FactOrigin::Conditional) return state;
                return refineCondition(state,
                                       *stmt.predicate,
                                       /*assumeTrue=*/true,
                                       ArithmeticMode::ExactMath,
                                       FactOrigin::Assert | depOrigins);
            }

            case ContractStmtKind::Trustme: {
                // Evaluate strictly in pre-trustme state; never use trustme's own refinement
                // to prove itself.
                if (proof == ProofResult::Disproven) {
                    addObligation(VerificationObligation{
                        ObligationKind::TrustmeCheck,
                        ObligationStatus::Failed,
                        stmt.predicate.get(),
                        &stmt,
                        nullptr,
                        currentFn_,
                        depOrigins,
                        stmt.offset,
                    });
                    addDiagnostic(FactDiagnosticKind::Error,
                                  "'trustme' predicate is statically contradicted",
                                  stmt.offset);
                    return state;
                }

                addObligation(VerificationObligation{
                    ObligationKind::TrustmeCheck,
                    ObligationStatus::TrustUnchecked,
                    stmt.predicate.get(),
                    &stmt,
                    nullptr,
                    currentFn_,
                    depOrigins,
                    stmt.offset,
                });
                if (depOrigins & FactOrigin::Conditional) return state;
                return refineCondition(state,
                                       *stmt.predicate,
                                       /*assumeTrue=*/true,
                                       ArithmeticMode::ExactMath,
                                       FactOrigin::Trusted | depOrigins);
            }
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
                recordExprValue(*decl.initializer, val, FactOrigin::Constant);
                state.set(symId, val, FactOrigin::Constant);
            } else if (sym.constBoolValue.has_value()) {
                const AbstractValue val =
                    AbstractValue::fromBool(boolFromConstant(*sym.constBoolValue));
                recordExprValue(*decl.initializer, val, FactOrigin::Constant);
                state.set(symId, val, FactOrigin::Constant);
            } else {
                state.set(symId, AbstractState::topForType(sym.baseType), FactOrigin::Type);
            }
            return state;
        }

        const bool entersCodeRegion = decl.isCode;
        const bool deferred = decl.isCode || inCodeBlockDepth_ > 0;
        if (entersCodeRegion) {
            ++inCodeBlockDepth_;
        }

        const AbstractState preCodeState = state;
        ExprEval initEval =
            analyzeExpr(*decl.initializer, std::move(state), ArithmeticMode::CheckedFixedWidth);

        if (entersCodeRegion) {
            --inCodeBlockDepth_;
        }

        if (deferred) {
            // Preserve pre-binding state so undemanded Code bindings cannot leak
            // unreachability or internal assert/trustme facts to outer statements.
            AbstractState nextState = preCodeState;
            if (!initEval.value.isBottom()) {
                nextState.set(symId, std::move(initEval.value), initEval.origins);
            } else {
                nextState.set(symId, AbstractState::topForType(sym.baseType),
                              initEval.origins | FactOrigin::Conditional);
            }
            return nextState;
        }

        if (!initEval.state.isReachable()) {
            return initEval.state;
        }
        initEval.state.set(symId, std::move(initEval.value), initEval.origins);
        return std::move(initEval.state);
    }

    AbstractState analyzeAssign(const AssignStmt& stmt, AbstractState state) {
        const auto symIt = sema_.assignTargets.find(&stmt);
        if (symIt == sema_.assignTargets.end()) {
            return state;
        }
        const SymbolId symId = symIt->second;
        const SymbolInfo& sym = sema_.symbols[symId];

        ExprEval rhsEval =
            analyzeExpr(*stmt.value, std::move(state), ArithmeticMode::CheckedFixedWidth);
        if (!rhsEval.state.isReachable()) {
            return rhsEval.state;
        }

        if (stmt.op == AssignOp::Assign) {
            rhsEval.state.set(symId, std::move(rhsEval.value), rhsEval.origins);
            return std::move(rhsEval.state);
        }

        const TrackedValue curTracked = rhsEval.state.getTracked(symId, sym.baseType);
        FactOriginMask mergedOrigins = curTracked.origins | rhsEval.origins | FactOrigin::Derived;
        if (!curTracked.value.isInt() || !rhsEval.value.isInt()) {
            recordStmtSafety(stmt, SafetyResult::Unknown);
            rhsEval.state.set(symId, AbstractState::topForType(sym.baseType), mergedOrigins);
            return std::move(rhsEval.state);
        }

        const IntInterval& lhsIv = curTracked.value.asInt();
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
                if (inCodeBlockDepth_) mergedOrigins |= FactOrigin::Conditional;
                rhsEval.state.set(symId, AbstractValue::fromInt(IntInterval::i32Full()), mergedOrigins);
                return std::move(rhsEval.state);
            case AssignOp::BitAndAssign:
            case AssignOp::BitOrAssign:
            case AssignOp::BitXorAssign:
                rhsEval.state.set(symId, AbstractValue::fromInt(IntInterval::i32Full()), mergedOrigins);
                return std::move(rhsEval.state);
            case AssignOp::Assign:
                break;
        }

        if (checked.has_value()) {
            recordStmtSafety(stmt, checked->safety);
            if (inCodeBlockDepth_ && checked->safety != SafetyResult::ProvenSafe) {
                rhsEval.state.set(symId, AbstractState::topForType(sym.baseType),
                                  mergedOrigins | FactOrigin::Conditional);
                return std::move(rhsEval.state);
            }
            if (checked->safety == SafetyResult::ProvenFailure) {
                rhsEval.state.setUnreachable();
                return std::move(rhsEval.state);
            }
            rhsEval.state.set(
                symId, AbstractValue::fromInt(checked->normalResultRange), mergedOrigins);
        }
        return std::move(rhsEval.state);
    }

    AbstractState analyzeIncDec(const IncDecStmt& stmt, AbstractState state) {
        const auto symIt = sema_.incDecTargets.find(&stmt);
        if (symIt == sema_.incDecTargets.end()) {
            return state;
        }
        const SymbolId symId = symIt->second;
        const TrackedValue curTracked = state.getTracked(symId, Type::I32);
        const FactOriginMask mergedOrigins = curTracked.origins | FactOrigin::Derived;

        const CheckedIntResult checked = (stmt.op == IncDecOp::PostInc)
                                             ? checkedAdd(curTracked.value.asInt(), IntInterval::constant(1))
                                             : checkedSub(curTracked.value.asInt(), IntInterval::constant(1));
        recordStmtSafety(stmt, checked.safety);
        if (inCodeBlockDepth_ && checked.safety != SafetyResult::ProvenSafe) {
            state.set(symId, AbstractState::topForType(Type::I32),
                      mergedOrigins | FactOrigin::Conditional);
            return state;
        }
        if (checked.safety == SafetyResult::ProvenFailure) {
            state.setUnreachable();
            return state;
        }
        state.set(symId, AbstractValue::fromInt(checked.normalResultRange), mergedOrigins);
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
                        acc = TrackedValue{valEval.value, valEval.origins};
                    } else {
                        const auto joined = AbstractValue::join(acc->value, valEval.value);
                        if (joined.has_value()) {
                            acc = TrackedValue{*joined, acc->origins | valEval.origins};
                        }
                    }
                } else if (commitResults_) {
                    if (currentFn_) {
                        verifyEnsuresOnReturn(*currentFn_,
                                              valEval.state,
                                              TrackedValue{valEval.value, valEval.origins},
                                              stmt.offset);
                    }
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
        } else if (commitResults_ && codeBlockReturnAccumulators_.empty() && currentFn_ &&
                   state.isReachable()) {
            verifyEnsuresOnReturn(*currentFn_, state, std::nullopt, stmt.offset);
        }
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

        const FactOriginMask branchOrigins = FactOrigin::Branch | condEval.origins;
        AbstractState thenState = refineCondition(
            condEval.state, *stmt.condition, true, ArithmeticMode::CheckedFixedWidth, branchOrigins);
        AbstractState elseState = refineCondition(
            condEval.state, *stmt.condition, false, ArithmeticMode::CheckedFixedWidth, branchOrigins);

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

        auto merged = AbstractState::join(thenOut, elseOut);
        if ((branchOrigins & FactOrigin::Trusted) &&
            (!thenState.isReachable() || !elseState.isReachable()) && merged.isReachable()) {
            std::unordered_set<SymbolId> prunedWrites;
            collectModifiedSymbols(stmt, prunedWrites);
            for (auto id : prunedWrites) {
                auto type = sema_.symbols[id].baseType;
                auto tracked = merged.getTracked(id, type);
                tracked.origins |= FactOrigin::Trusted;
                merged.setTracked(id, std::move(tracked));
            }
        }
        const bool optional = inCodeBlockDepth_ && optionalBranches_.contains(&stmt);
        if (optional || (branchOrigins & FactOrigin::Conditional)) {
            if ((branchOrigins & FactOrigin::Conditional) && !conditionalBlocks_.empty())
                conditionalBlocks_.back() = true;
            // An optional branch can define new versions but cannot establish
            // assumptions about unrelated entry versions on the bypass path.
            auto out = optional ? condEval.state : merged;
            std::unordered_set<SymbolId> writes;
            collectModifiedSymbols(stmt, writes);
            for (auto id : writes) {
                auto type = sema_.symbols[id].baseType;
                auto value = merged.getTracked(id, type);
                // Even identical constants require successful arm selection.
                if (!merged.isReachable() || (branchOrigins & FactOrigin::Conditional) ||
                    (optional && (value.origins & FactOrigin::Trusted))) {
                    value = {AbstractState::topForType(type),
                             value.origins | branchOrigins | FactOrigin::Conditional};
                }
                out.setTracked(id, std::move(value));
            }
            return out;
        }
        return merged;
    }

    AbstractState havocModifiedInBody(const Stmt& body, AbstractState state) const {
        std::unordered_set<SymbolId> modified;
        collectModifiedSymbols(body, modified);
        for (const SymbolId id : modified) {
            state.clear(id);
        }
        return state;
    }

    // Builds a verified conservative post-fixpoint fallback when loop iteration budget
    // is exhausted, preserving unmodified outer facts and propagating all FactOriginMask bits
    // (including Trusted) until `fallback.subsumes(transferFn(fallback))` is explicitly proven.
    template <typename TransferFn>
    AbstractState buildVerifiedHavocFallback(const Stmt& body,
                                             const AbstractState& entryState,
                                             const AbstractState& lastH,
                                             TransferFn&& transferFn) {
        std::unordered_set<SymbolId> modified;
        collectModifiedSymbols(body, modified);

        AbstractState fallback = AbstractState::join(entryState, lastH);
        for (const SymbolId id : modified) {
            const SymbolInfo& sym = sema_.symbols[id];
            const FactOriginMask curOrigins =
                fallback.getOrigins(id, sym.baseType) | FactOrigin::Type;
            fallback.set(id, AbstractState::topForType(sym.baseType), curOrigins);
        }

        // Explicitly verify post-fixpoint and converge any newly discovered provenance bits.
        for (int verifyStep = 0; verifyStep < 8; ++verifyStep) {
            const AbstractState nextF = transferFn(fallback);
            if (fallback.subsumes(nextF)) {
                return fallback;
            }
            fallback = AbstractState::widen(fallback, nextF);
            for (const SymbolId id : modified) {
                const SymbolInfo& sym = sema_.symbols[id];
                const FactOriginMask merged = fallback.getOrigins(id, sym.baseType) |
                                              nextF.getOrigins(id, sym.baseType) |
                                              FactOrigin::Type;
                fallback.set(id, AbstractState::topForType(sym.baseType), merged);
            }
        }

        // Even saturating provenance is only a candidate until the transfer is checked.
        const FactOriginMask allOrigins = FactOrigin::Type | FactOrigin::Constant |
                                          FactOrigin::Derived | FactOrigin::Branch |
                                          FactOrigin::Requires | FactOrigin::Ensures |
                                          FactOrigin::Assert | FactOrigin::Trusted |
                                          FactOrigin::Conditional;
        for (const SymbolId id : modified) {
            const SymbolInfo& sym = sema_.symbols[id];
            fallback.set(id, AbstractState::topForType(sym.baseType), allOrigins);
        }
        if (!fallback.subsumes(transferFn(fallback))) {
            // Abort even nested dry runs; no partial results may escape.
            throw FactDiagnostic{FactDiagnosticKind::Error,
                                 "could not verify loop post-fixpoint", body.offset};
        }
        return fallback;
    }

    // Generic loop head fixpoint solver:
    //   1. Plain Join iterations (`budget_.plainIterations`)
    //   2. Widening iterations (`budget_.maxWidenIterations`)
    //   3. Verified Havoc fallback if budget exhausted
    //   4. Verified Narrowing iterations (`budget_.maxNarrowIterations`)
    // Runs strictly inside DryRunGuard so intermediate iterations never pollute results.
    template <typename TransferFn>
    AbstractState solveLoopHeadFixpoint(const Stmt& body,
                                        const AbstractState& entryState,
                                        TransferFn&& transferFn) {
        DryRunGuard dryRun(commitResults_);

        AbstractState head = entryState;
        bool converged = false;
        const std::size_t totalAscending = budget_.plainIterations + budget_.maxWidenIterations;

        for (std::size_t iter = 0; iter < totalAscending; ++iter) {
            const AbstractState nextHead = transferFn(head);
            if (head.subsumes(nextHead)) {
                converged = true;
                break;
            }
            if (iter < budget_.plainIterations) {
                head = nextHead;
            } else {
                head = AbstractState::widen(head, nextHead);
            }
        }

        if (!converged) {
            // Check once more in case the final widening step itself is already a post-fixpoint.
            if (!head.subsumes(transferFn(head))) {
                head = buildVerifiedHavocFallback(body, entryState, head, transferFn);
            }
        }

        // Descending narrowing phase: only accept candidates explicitly verified as post-fixpoints.
        for (std::size_t n = 0; n < budget_.maxNarrowIterations; ++n) {
            const AbstractState stepped = transferFn(head);
            const AbstractState candidate = AbstractState::narrow(head, stepped);
            if (!candidate.isReachable() || AbstractState::equals(head, candidate)) {
                break;
            }
            if (candidate.subsumes(transferFn(candidate))) {
                head = candidate;
            } else {
                break;
            }
        }

        return head;
    }

    // Only strict data edges on a guaranteed continuation can rule out bypass.
    // A merge, a guarded use or a possible parameter demand is insufficient.
    bool mustRun(const LoopRecord& loop) const {
        if (!loop.bypass) return true;
        std::vector<ComputationId> work;
        for (auto next = loop.bypass; next; next = demand_.controls[*next].next) {
            const auto& block = demand_.controls[*next];
            for (const auto& step : block.steps) {
                if (!step.requiredOnReach) continue;
                if (step.kind == StepKind::Return) {
                    auto value = demand_.regions[block.region].returns[step.index].value;
                    if (value) work.push_back(*value);
                } else if (step.kind == StepKind::Check) {
                    work.push_back(*demand_.obligations[step.index].predicateNode);
                } else {
                    return false;
                }
                std::unordered_set<ComputationId> seen;
                while (!work.empty()) {
                    auto id = work.back();
                    work.pop_back();
                    if (!seen.insert(id).second) continue;
                    const auto& node = demand_.nodes[id];
                    if (node.kind == ComputationKind::LoopExit &&
                        node.loop == loops_.at(loop.statement)) return true;
                    work.insert(work.end(), node.inputs.begin(), node.inputs.end());
                }
                if (step.kind == StepKind::Return) return false;
            }
        }
        return false;
    }

    AbstractState conditionalExit(const Stmt& stmt, const AbstractState& entry,
                                  AbstractState exit) {
        if (!inCodeBlockDepth_) return exit;
        const auto& loop = demand_.loops.at(loops_.at(&stmt));
        if (commitResults_ && demand_.ifRequested.loops[loops_.at(&stmt)]) {
            conditionalFunction_ = true;
            if (!conditionalBlocks_.empty()) conditionalBlocks_.back() = true;
        }
        if (mustRun(loop)) return exit;
        // No guaranteed condition evaluation. In particular a false test cannot
        // narrow an unrelated outer binding on a bypass path.
        auto out = entry;
        for (const auto& carried : loop.carried) {
            auto type = sema_.symbols[carried.symbol].baseType;
            out.set(carried.symbol, AbstractState::topForType(type),
                    entry.getOrigins(carried.symbol, type) | FactOrigin::Conditional);
        }
        return out;
    }

    AbstractState analyzeForCond(const ForCondStmt& stmt, AbstractState entryState) {
        auto evalCondAndBody = [&](const AbstractState& h) -> AbstractState {
            // Full condition evaluation (Checked arithmetic + short-circuit semantics).
            ExprEval condEval = analyzeExpr(
                *stmt.condition, h, ArithmeticMode::CheckedFixedWidth, /*recordFacts=*/false);
            if (!condEval.state.isReachable()) {
                return entryState;
            }
            if (condEval.value.isBool() && condEval.value.asBool() == BoolDomain::False) {
                return entryState;
            }
            const FactOriginMask branchOrigins = FactOrigin::Branch | condEval.origins;
            AbstractState bodyEntry = refineCondition(
                condEval.state, *stmt.condition, true, ArithmeticMode::CheckedFixedWidth, branchOrigins);
            if (!bodyEntry.isReachable()) {
                return entryState;
            }
            AbstractState bodyExit = analyzeBlock(*stmt.body, std::move(bodyEntry));
            return AbstractState::join(entryState, bodyExit);
        };

        // 1) Solve verified post-fixpoint head state in DryRun mode.
        const AbstractState headState = solveLoopHeadFixpoint(*stmt.body, entryState, evalCondAndBody);

        // 2) Final verification pass under stable head state (commits diagnostics/safety/obligations).
        ExprEval finalCond =
            analyzeExpr(*stmt.condition, headState, ArithmeticMode::CheckedFixedWidth);
        if (!finalCond.state.isReachable()) {
            markSubtreeUnreachable(*stmt.body);
            return finalCond.state;
        }

        const FactOriginMask branchOrigins = FactOrigin::Branch | finalCond.origins;
        AbstractState bodyEntry = refineCondition(
            finalCond.state, *stmt.condition, true, ArithmeticMode::CheckedFixedWidth, branchOrigins);
        AbstractState exitState = refineCondition(
            finalCond.state, *stmt.condition, false, ArithmeticMode::CheckedFixedWidth, branchOrigins);

        if (finalCond.value.isBool()) {
            if (finalCond.value.asBool() == BoolDomain::False) {
                bodyEntry.setUnreachable();
            } else if (finalCond.value.asBool() == BoolDomain::True) {
                exitState.setUnreachable();
            }
        }

        if (bodyEntry.isReachable()) {
            (void)analyzeBlock(*stmt.body, std::move(bodyEntry));
        } else {
            markSubtreeUnreachable(*stmt.body);
        }

        if (inCodeBlockDepth_ && (finalCond.origins & FactOrigin::Conditional)) {
            for (const auto& carried : demand_.loops.at(loops_.at(&stmt)).carried) {
                auto type = sema_.symbols[carried.symbol].baseType;
                exitState.set(carried.symbol, AbstractState::topForType(type), finalCond.origins);
            }
        }
        return conditionalExit(stmt, entryState, std::move(exitState));
    }

    AbstractState analyzeForIn(const ForInStmt& stmt, AbstractState state) {
        const auto* range = dynamic_cast<const RangeExpr*>(stmt.iterable.get());
        if (!range) {
            markSubtreeUnreachable(*stmt.body);
            return havocModifiedInBody(*stmt.body, std::move(state));
        }

        // Evaluate range bounds ONCE on loop entry.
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
        if (emptyProof == ProofResult::Proven &&
            !((startEval.origins | endEval.origins) & FactOrigin::Conditional)) {
            markSubtreeUnreachable(*stmt.body);
            return std::move(endEval.state);
        }

        // Compute exact loop variable interval using MathInt (safe even when inclusive end == INT_MAX).
        std::optional<MathInt> upperBound = endIv.upper();
        if (!range->isInclusive && upperBound.has_value()) {
            upperBound = MathInt::trySub(*upperBound, MathInt(1));
        }
        const IntInterval rawIterRange =
            IntInterval::meet(IntInterval::range(startIv.lower(), upperBound), IntInterval::i32Full());
        const IntInterval iterRange = rawIterRange.isBottom() ? IntInterval::i32Full() : rawIterRange;
        const FactOriginMask iterOrigins =
            startEval.origins | endEval.origins | FactOrigin::Derived;
        const auto loopSymIt = sema_.loopVarSymbols.find(&stmt);
        const AbstractState entryState = std::move(endEval.state);

        auto transferBody = [&](const AbstractState& h) -> AbstractState {
            AbstractState bodyEntry = h;
            if (loopSymIt != sema_.loopVarSymbols.end()) {
                bodyEntry.set(loopSymIt->second, AbstractValue::fromInt(iterRange), iterOrigins);
            }
            AbstractState bodyExit = analyzeBlock(*stmt.body, std::move(bodyEntry));
            if (loopSymIt != sema_.loopVarSymbols.end()) {
                bodyExit.clear(loopSymIt->second);
            }
            return AbstractState::join(entryState, bodyExit);
        };

        // 1) Solve verified post-fixpoint head state in DryRun mode.
        const bool single = inCodeBlockDepth_ && startIv.isConstant() && endIv.isConstant() &&
                            upperBound && startIv.lower() == upperBound;
        AbstractState headState = single ? entryState :
            solveLoopHeadFixpoint(*stmt.body, entryState, transferBody);

        // 2) Final verification pass under stable head state.
        AbstractState finalBodyEntry = headState;
        if (loopSymIt != sema_.loopVarSymbols.end()) {
            finalBodyEntry.set(loopSymIt->second, AbstractValue::fromInt(iterRange), iterOrigins);
        }
        auto bodyExit = analyzeBlock(*stmt.body, std::move(finalBodyEntry));
        if (inCodeBlockDepth_) {
            if (loopSymIt != sema_.loopVarSymbols.end()) bodyExit.clear(loopSymIt->second);
            auto exit = emptyProof == ProofResult::Disproven
                            ? bodyExit : AbstractState::join(entryState, bodyExit);
            const auto& loop = demand_.loops.at(loops_.at(&stmt));
            if (iterOrigins & FactOrigin::Conditional) {
                if (commitResults_ && !conditionalBlocks_.empty()) {
                    conditionalBlocks_.back() = true;
                }
                for (const auto& carried : loop.carried) {
                    auto type = sema_.symbols[carried.symbol].baseType;
                    exit.set(carried.symbol, AbstractState::topForType(type), iterOrigins);
                }
            }
            if (!loop.bypass) return exit;
            // Only the computed versions can depend on this optional loop.
            auto out = entryState;
            for (const auto& carried : loop.carried) {
                auto type = sema_.symbols[carried.symbol].baseType;
                if (exit.isReachable()) {
                    auto tracked = exit.getTracked(carried.symbol, type);
                    if (tracked.origins & FactOrigin::Trusted) {
                        tracked = {AbstractState::topForType(type),
                                   tracked.origins | FactOrigin::Conditional};
                    }
                    out.setTracked(carried.symbol, std::move(tracked));
                } else {
                    out.set(carried.symbol, AbstractState::topForType(type), FactOrigin::Conditional);
                }
            }
            return out;
        }

        if (loopSymIt != sema_.loopVarSymbols.end()) {
            headState.clear(loopSymIt->second);
        }
        return headState;
    }

    AbstractState analyzeForInfinite(const ForInfiniteStmt& stmt, AbstractState entryState) {
        auto transferBody = [&](const AbstractState& h) -> AbstractState {
            AbstractState bodyExit = analyzeBlock(*stmt.body, h);
            return AbstractState::join(entryState, bodyExit);
        };

        const AbstractState headState = solveLoopHeadFixpoint(*stmt.body, entryState, transferBody);
        (void)analyzeBlock(*stmt.body, headState);
        return conditionalExit(stmt, entryState, AbstractState::unreachable());
    }

    // ------------------------------------------------------------------------
    // Expressions
    // ------------------------------------------------------------------------

    ExprEval analyzeExpr(const Expr& expr,
                         AbstractState state,
                         ArithmeticMode mode,
                         bool recordFacts = true) {
        if (mode != ArithmeticMode::CheckedFixedWidth || (!inCodeBlockDepth_ && !exprInCodeContext(expr)))
            return evaluateExpr(expr, std::move(state), mode, recordFacts);

        // A deferred value has no effect on the reachability of its creator.
        // Keep local safety and normal ranges in the checked result table only.
        auto eval = evaluateExpr(expr, state, mode, recordFacts);
        eval.state = std::move(state);
        if (eval.value.isBottom() || (eval.origins & FactOrigin::Conditional)) {
            eval.value = AbstractState::topForType(exprBaseType(expr));
            eval.origins |= FactOrigin::Conditional;
            if (recordFacts && commitResults_) {
                conditionalFunction_ = true;
                recordExprValue(expr, eval.value, eval.origins);
            }
        }
        return eval;
    }

    ExprEval evaluateExpr(const Expr& expr, AbstractState state,
                          ArithmeticMode mode, bool recordFacts) {
        const Type baseType = exprBaseType(expr);
        if (!state.isReachable()) {
            return ExprEval{AbstractState::bottomForType(baseType), FactOrigin::None, std::move(state)};
        }

        if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(&expr)) {
            const auto parsed = MathInt::fromDecimalString(intExpr->rawText);
            if (!parsed.has_value()) {
                if (mode == ArithmeticMode::ExactMath) {
                    if (recordFacts) {
                        addDiagnostic(FactDiagnosticKind::Error,
                                      "integer literal exceeds mathematical analysis bit-width budget",
                                      expr.offset);
                    }
                    const AbstractValue top = AbstractValue::fromInt(IntInterval::top());
                    if (recordFacts) recordExprValue(expr, top, FactOrigin::Type);
                    return ExprEval{top, FactOrigin::Type, std::move(state), false};
                }
                const AbstractValue fallback = AbstractValue::fromInt(IntInterval::i32Full());
                if (recordFacts) recordExprValue(expr, fallback, FactOrigin::Type);
                return ExprEval{fallback, FactOrigin::Type, std::move(state), true};
            }
            const AbstractValue val = AbstractValue::fromInt(IntInterval::constant(*parsed));
            if (recordFacts) recordExprValue(expr, val, FactOrigin::Constant);
            return ExprEval{val, FactOrigin::Constant, std::move(state), true};
        }

        if (const auto* boolExpr = dynamic_cast<const BoolExpr*>(&expr)) {
            const AbstractValue val = AbstractValue::fromBool(boolFromConstant(boolExpr->value));
            if (recordFacts) recordExprValue(expr, val, FactOrigin::Constant);
            return ExprEval{val, FactOrigin::Constant, std::move(state)};
        }

        if (const auto* nameExpr = dynamic_cast<const NameExpr*>(&expr)) {
            const auto it = sema_.nameBindings.find(nameExpr);
            if (it == sema_.nameBindings.end()) {
                const AbstractValue top = AbstractState::topForType(baseType);
                if (recordFacts) recordExprValue(expr, top, FactOrigin::Type);
                return ExprEval{top, FactOrigin::Type, std::move(state)};
            }
            const TrackedValue tracked = state.getTracked(it->second, baseType);
            if (recordFacts) recordExprValue(expr, tracked.value, tracked.origins);
            return ExprEval{tracked.value, tracked.origins, std::move(state)};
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
            if (mode == ArithmeticMode::ExactMath) {
                if (recordFacts) {
                    addDiagnostic(FactDiagnosticKind::Error,
                                  "code block expression is not supported in contract predicate",
                                  expr.offset);
                }
                const AbstractValue top = AbstractState::topForType(baseType);
                if (recordFacts) recordExprValue(expr, top, FactOrigin::Type);
                return ExprEval{top, FactOrigin::Type, std::move(state), false};
            }
            if (!recordFacts) {
                return ExprEval{AbstractState::topForType(baseType), FactOrigin::Type, std::move(state)};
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
        if (recordFacts) recordExprValue(expr, top, FactOrigin::Type);
        return ExprEval{top, FactOrigin::Type, std::move(state)};
    }

    ExprEval analyzeUnaryExpr(const UnaryExpr& expr,
                              AbstractState state,
                              ArithmeticMode mode,
                              bool recordFacts) {
        if (expr.op == UnaryOp::Minus) {
            if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(expr.operand.get())) {
                const auto mag = MathInt::fromDecimalString(intExpr->rawText);
                const auto neg = mag.has_value() ? MathInt::tryNeg(*mag) : std::nullopt;
                if (neg.has_value()) {
                    const AbstractValue val = AbstractValue::fromInt(IntInterval::constant(*neg));
                    if (recordFacts) recordExprValue(expr, val, FactOrigin::Constant);
                    return ExprEval{val, FactOrigin::Constant, std::move(state), true};
                }
                if (mode == ArithmeticMode::ExactMath) {
                    if (recordFacts) {
                        addDiagnostic(FactDiagnosticKind::Error,
                                      "negated integer literal exceeds mathematical analysis bit-width budget",
                                      expr.offset);
                    }
                    const AbstractValue top = AbstractValue::fromInt(IntInterval::top());
                    if (recordFacts) recordExprValue(expr, top, FactOrigin::Type);
                    return ExprEval{top, FactOrigin::Type, std::move(state), false};
                }
            }
        }

        ExprEval opEval = analyzeExpr(*expr.operand, std::move(state), mode, recordFacts);
        if (!opEval.state.isReachable()) {
            return ExprEval{AbstractState::bottomForType(exprBaseType(expr)),
                            opEval.origins,
                            std::move(opEval.state),
                            opEval.contractExprValid};
        }

        FactOriginMask orig = opEval.origins | FactOrigin::Derived;
        switch (expr.op) {
            case UnaryOp::Plus:
                if (recordFacts) recordExprValue(expr, opEval.value, opEval.origins);
                return opEval;

            case UnaryOp::Minus: {
                const IntInterval& iv = opEval.value.asInt();
                if (mode == ArithmeticMode::ExactMath) {
                    const AbstractValue val = AbstractValue::fromInt(IntInterval::neg(iv));
                    if (recordFacts) recordExprValue(expr, val, orig);
                    return ExprEval{val, orig, std::move(opEval.state), opEval.contractExprValid};
                }
                const CheckedIntResult checked = checkedNeg(iv);
                if (inCodeBlockDepth_ && checked.safety != SafetyResult::ProvenSafe)
                    orig |= FactOrigin::Conditional;
                if (recordFacts) recordCheckedResult(expr, checked);
                const AbstractValue val = AbstractValue::fromInt(checked.normalResultRange);
                if (recordFacts) recordExprValue(expr, val, orig);
                if (checked.safety == SafetyResult::ProvenFailure &&
                    inCodeBlockDepth_ == 0 && !exprInCodeContext(expr)) {
                    opEval.state.setUnreachable();
                }
                return ExprEval{val, orig, std::move(opEval.state), opEval.contractExprValid};
            }

            case UnaryOp::LogicalNot: {
                const AbstractValue val = AbstractValue::fromBool(boolNot(opEval.value.asBool()));
                if (recordFacts) recordExprValue(expr, val, orig);
                return ExprEval{val, orig, std::move(opEval.state), opEval.contractExprValid};
            }

            case UnaryOp::BitNot: {
                if (mode == ArithmeticMode::ExactMath) {
                    if (recordFacts) {
                        addDiagnostic(FactDiagnosticKind::Error,
                                      "bitwise '~' is not supported in contract mathematical context",
                                      expr.offset);
                    }
                    const AbstractValue val = AbstractValue::fromInt(IntInterval::top());
                    if (recordFacts) recordExprValue(expr, val, orig);
                    return ExprEval{val, orig, std::move(opEval.state), false};
                }
                const AbstractValue val = AbstractValue::fromInt(IntInterval::i32Full());
                if (recordFacts) recordExprValue(expr, val, orig);
                return ExprEval{val, orig, std::move(opEval.state), opEval.contractExprValid};
            }
        }
        return ExprEval{AbstractState::topForType(exprBaseType(expr)),
                        orig,
                        std::move(opEval.state),
                        opEval.contractExprValid};
    }

    ExprEval analyzeBinaryExpr(const BinaryExpr& expr,
                               AbstractState state,
                               ArithmeticMode mode,
                               bool recordFacts) {
        if (expr.op == BinaryOp::LogicalAnd) {
            ExprEval lhsEval = analyzeExpr(*expr.left, std::move(state), mode, recordFacts);
            if (!lhsEval.state.isReachable()) {
                return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom),
                                lhsEval.origins,
                                std::move(lhsEval.state),
                                lhsEval.contractExprValid};
            }
            const BoolDomain lhsBool = lhsEval.value.asBool();
            if (lhsBool == BoolDomain::False) {
                bool valid = lhsEval.contractExprValid;
                if (mode == ArithmeticMode::ExactMath) {
                    ExprEval rhsCheck = analyzeExpr(*expr.right, lhsEval.state, mode, recordFacts);
                    valid = valid && rhsCheck.contractExprValid;
                } else if (recordFacts) {
                    markSkippedOperand(*expr.right);
                }
                const AbstractValue res = AbstractValue::fromBool(BoolDomain::False);
                if (recordFacts) recordExprValue(expr, res, lhsEval.origins);
                return ExprEval{res,
                                lhsEval.origins,
                                refineCondition(lhsEval.state,
                                                *expr.left,
                                                false,
                                                mode,
                                                FactOrigin::Branch | lhsEval.origins),
                                valid};
            }

            AbstractState falseState = refineCondition(
                lhsEval.state, *expr.left, false, mode, FactOrigin::Branch | lhsEval.origins);
            AbstractState trueState = refineCondition(
                lhsEval.state, *expr.left, true, mode, FactOrigin::Branch | lhsEval.origins);
            if (lhsBool == BoolDomain::True) {
                falseState.setUnreachable();
            }

            BoolDomain combined = falseState.isReachable() ? BoolDomain::False : BoolDomain::Bottom;
            FactOriginMask combinedOrigins = lhsEval.origins;
            AbstractState outState = falseState;
            bool valid = lhsEval.contractExprValid;

            if (trueState.isReachable()) {
                ExprEval rhsEval = analyzeExpr(*expr.right, std::move(trueState), mode, recordFacts);
                combinedOrigins |= rhsEval.origins;
                valid = valid && rhsEval.contractExprValid;
                if (rhsEval.state.isReachable()) {
                    combined = boolJoin(combined, rhsEval.value.asBool());
                    outState = AbstractState::join(outState, rhsEval.state);
                }
            }

            const AbstractValue res = AbstractValue::fromBool(combined);
            if (recordFacts) recordExprValue(expr, res, combinedOrigins | FactOrigin::Derived);
            return ExprEval{res, combinedOrigins | FactOrigin::Derived, std::move(outState), valid};
        }

        if (expr.op == BinaryOp::LogicalOr) {
            ExprEval lhsEval = analyzeExpr(*expr.left, std::move(state), mode, recordFacts);
            if (!lhsEval.state.isReachable()) {
                return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom),
                                lhsEval.origins,
                                std::move(lhsEval.state),
                                lhsEval.contractExprValid};
            }
            const BoolDomain lhsBool = lhsEval.value.asBool();
            if (lhsBool == BoolDomain::True) {
                bool valid = lhsEval.contractExprValid;
                if (mode == ArithmeticMode::ExactMath) {
                    ExprEval rhsCheck = analyzeExpr(*expr.right, lhsEval.state, mode, recordFacts);
                    valid = valid && rhsCheck.contractExprValid;
                } else if (recordFacts) {
                    markSkippedOperand(*expr.right);
                }
                const AbstractValue res = AbstractValue::fromBool(BoolDomain::True);
                if (recordFacts) recordExprValue(expr, res, lhsEval.origins);
                return ExprEval{res,
                                lhsEval.origins,
                                refineCondition(lhsEval.state,
                                                *expr.left,
                                                true,
                                                mode,
                                                FactOrigin::Branch | lhsEval.origins),
                                valid};
            }

            AbstractState trueState = refineCondition(
                lhsEval.state, *expr.left, true, mode, FactOrigin::Branch | lhsEval.origins);
            AbstractState falseState = refineCondition(
                lhsEval.state, *expr.left, false, mode, FactOrigin::Branch | lhsEval.origins);
            if (lhsBool == BoolDomain::False) {
                trueState.setUnreachable();
            }

            BoolDomain combined = trueState.isReachable() ? BoolDomain::True : BoolDomain::Bottom;
            FactOriginMask combinedOrigins = lhsEval.origins;
            AbstractState outState = trueState;
            bool valid = lhsEval.contractExprValid;

            if (falseState.isReachable()) {
                ExprEval rhsEval = analyzeExpr(*expr.right, std::move(falseState), mode, recordFacts);
                combinedOrigins |= rhsEval.origins;
                valid = valid && rhsEval.contractExprValid;
                if (rhsEval.state.isReachable()) {
                    combined = boolJoin(combined, rhsEval.value.asBool());
                    outState = AbstractState::join(outState, rhsEval.state);
                }
            }

            const AbstractValue res = AbstractValue::fromBool(combined);
            if (recordFacts) recordExprValue(expr, res, combinedOrigins | FactOrigin::Derived);
            return ExprEval{res, combinedOrigins | FactOrigin::Derived, std::move(outState), valid};
        }

        ExprEval lhsEval = analyzeExpr(*expr.left, std::move(state), mode, recordFacts);
        if (!lhsEval.state.isReachable()) {
            return ExprEval{AbstractState::bottomForType(exprBaseType(expr)),
                            lhsEval.origins,
                            std::move(lhsEval.state),
                            lhsEval.contractExprValid};
        }
        ExprEval rhsEval = analyzeExpr(*expr.right, std::move(lhsEval.state), mode, recordFacts);
        if (!rhsEval.state.isReachable()) {
            return ExprEval{AbstractState::bottomForType(exprBaseType(expr)),
                            lhsEval.origins | rhsEval.origins,
                            std::move(rhsEval.state),
                            lhsEval.contractExprValid && rhsEval.contractExprValid};
        }

        FactOriginMask orig = lhsEval.origins | rhsEval.origins | FactOrigin::Derived;
        const bool bothValid = lhsEval.contractExprValid && rhsEval.contractExprValid;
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
                    if (recordFacts) recordExprValue(expr, val, orig);
                    return ExprEval{val, orig, std::move(rhsEval.state), bothValid};
                }

                const CheckedIntResult checked = (expr.op == BinaryOp::Add)   ? checkedAdd(l, r)
                                                 : (expr.op == BinaryOp::Sub) ? checkedSub(l, r)
                                                                              : checkedMul(l, r);
                if (inCodeBlockDepth_ && checked.safety != SafetyResult::ProvenSafe)
                    orig |= FactOrigin::Conditional;
                if (recordFacts) recordCheckedResult(expr, checked);
                const AbstractValue val = AbstractValue::fromInt(checked.normalResultRange);
                if (recordFacts) recordExprValue(expr, val, orig);
                if (checked.safety == SafetyResult::ProvenFailure &&
                    inCodeBlockDepth_ == 0 && !exprInCodeContext(expr)) {
                    rhsEval.state.setUnreachable();
                }
                return ExprEval{val, orig, std::move(rhsEval.state), bothValid};
            }

            case BinaryOp::Div:
            case BinaryOp::Mod:
            case BinaryOp::Shl:
            case BinaryOp::Shr: {
                if (mode == ArithmeticMode::ExactMath) {
                    if (recordFacts) {
                        addDiagnostic(FactDiagnosticKind::Error,
                                      "operator is not supported in contract mathematical context",
                                      expr.offset);
                    }
                    const AbstractValue val = AbstractValue::fromInt(IntInterval::top());
                    if (recordFacts) recordExprValue(expr, val, orig);
                    return ExprEval{val, orig, std::move(rhsEval.state), false};
                }
                if (recordFacts) recordExprSafety(expr, SafetyResult::Unknown);
                if (inCodeBlockDepth_) orig |= FactOrigin::Conditional;
                const AbstractValue val = AbstractValue::fromInt(IntInterval::i32Full());
                if (recordFacts) recordExprValue(expr, val, orig);
                return ExprEval{val, orig, std::move(rhsEval.state), bothValid};
            }

            case BinaryOp::BitAnd:
            case BinaryOp::BitXor:
            case BinaryOp::BitOr: {
                if (mode == ArithmeticMode::ExactMath) {
                    if (recordFacts) {
                        addDiagnostic(FactDiagnosticKind::Error,
                                      "bitwise operator is not supported in contract mathematical context",
                                      expr.offset);
                    }
                    const AbstractValue val = AbstractValue::fromInt(IntInterval::top());
                    if (recordFacts) recordExprValue(expr, val, orig);
                    return ExprEval{val, orig, std::move(rhsEval.state), false};
                }
                const AbstractValue val = AbstractValue::fromInt(IntInterval::i32Full());
                if (recordFacts) recordExprValue(expr, val, orig);
                return ExprEval{val, orig, std::move(rhsEval.state), bothValid};
            }

            case BinaryOp::Lt:
            case BinaryOp::Le:
            case BinaryOp::Gt:
            case BinaryOp::Ge: {
                const ProofResult p =
                    evaluateRelationalProof(expr.op, lhsEval.value.asInt(), rhsEval.value.asInt());
                const AbstractValue val = AbstractValue::fromBool(boolDomainFromProof(p));
                if (recordFacts) recordExprValue(expr, val, orig);
                return ExprEval{val, orig, std::move(rhsEval.state), bothValid};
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
                if (recordFacts) recordExprValue(expr, val, orig);
                return ExprEval{val, orig, std::move(rhsEval.state), bothValid};
            }

            case BinaryOp::LogicalAnd:
            case BinaryOp::LogicalOr:
                break;
        }
        return ExprEval{AbstractState::topForType(exprBaseType(expr)),
                        orig,
                        std::move(rhsEval.state),
                        bothValid};
    }

    ExprEval analyzeBuiltinClamp(const CallExpr& call,
                                 AbstractState state,
                                 ArithmeticMode mode,
                                 bool recordFacts) {
        // Always evaluate input expression first in `mode` so clamp NEVER masks
        // Checked arithmetic overflow in the input expression.
        ExprEval inputEval = analyzeExpr(*call.args[0], std::move(state), mode, recordFacts);
        if (!inputEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromInt(IntInterval::bottom()),
                            inputEval.origins,
                            std::move(inputEval.state),
                            inputEval.contractExprValid};
        }

        const auto* range = dynamic_cast<const RangeExpr*>(call.args[1].get());
        if (!range) {
            const AbstractValue top = AbstractValue::fromInt(IntInterval::i32Full());
            if (recordFacts) recordExprValue(call, top, inputEval.origins);
            return ExprEval{top, inputEval.origins, std::move(inputEval.state), false};
        }

        ExprEval startEval =
            analyzeExpr(*range->start, std::move(inputEval.state), mode, recordFacts);
        if (!startEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromInt(IntInterval::bottom()),
                            inputEval.origins | startEval.origins,
                            std::move(startEval.state),
                            inputEval.contractExprValid && startEval.contractExprValid};
        }

        ExprEval endEval =
            analyzeExpr(*range->end, std::move(startEval.state), mode, recordFacts);
        const bool allValid =
            inputEval.contractExprValid && startEval.contractExprValid && endEval.contractExprValid;
        if (!endEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromInt(IntInterval::bottom()),
                            inputEval.origins | startEval.origins | endEval.origins,
                            std::move(endEval.state),
                            allValid};
        }

        const IntInterval& startIv = startEval.value.asInt();
        const IntInterval& endIv = endEval.value.asInt();
        const FactOriginMask orig =
            inputEval.origins | startEval.origins | endEval.origins | FactOrigin::Derived;

        if (!startIv.isConstant() || !endIv.isConstant()) {
            if (recordFacts) {
                addDiagnostic(FactDiagnosticKind::Error,
                              "clamp range bounds must be statically constant in this stage",
                              range->offset);
            }
            const AbstractValue top = AbstractValue::fromInt(IntInterval::i32Full());
            if (recordFacts) recordExprValue(call, top, orig);
            return ExprEval{top, orig, std::move(endEval.state), false};
        }

        const MathInt lo = *startIv.lower();
        std::optional<MathInt> hiOpt = endIv.upper();
        if (!range->isInclusive && hiOpt.has_value()) {
            hiOpt = MathInt::trySub(*hiOpt, MathInt(1));
        }

        if (!hiOpt.has_value() || lo > *hiOpt) {
            if (recordFacts) {
                addDiagnostic(FactDiagnosticKind::Error,
                              "clamp range must be a valid non-empty interval",
                              range->offset);
            }
            const AbstractValue top = AbstractValue::fromInt(IntInterval::i32Full());
            if (recordFacts) recordExprValue(call, top, orig);
            return ExprEval{top, orig, std::move(endEval.state), false};
        }

        const MathInt hi = *hiOpt;
        const IntInterval& xIv = inputEval.value.asInt();
        const MathInt outLo = xIv.lower().has_value() ? clampMathInt(*xIv.lower(), lo, hi) : lo;
        const MathInt outHi = xIv.upper().has_value() ? clampMathInt(*xIv.upper(), lo, hi) : hi;
        const AbstractValue clampedVal =
            AbstractValue::fromInt(IntInterval::range(outLo, outHi));
        if (recordFacts) recordExprValue(call, clampedVal, orig);
        return ExprEval{clampedVal, orig, std::move(endEval.state), allValid};
    }

    ExprEval analyzeCallExpr(const CallExpr& call,
                             AbstractState state,
                             ArithmeticMode mode,
                             bool recordFacts) {
        if (sema_.builtinClamps.count(&call) > 0) {
            return analyzeBuiltinClamp(call, std::move(state), mode, recordFacts);
        }

        if (const auto ioIt = sema_.builtinIos.find(&call); ioIt != sema_.builtinIos.end()) {
            if (mode == ArithmeticMode::ExactMath) {
                if (recordFacts) {
                    addDiagnostic(FactDiagnosticKind::Error,
                                  "calling built-in IO function '" + std::string(call.callee) +
                                      "' is not supported in contract predicates",
                                  call.offset);
                }
                const Type retType = exprBaseType(call);
                const AbstractValue top = (retType == Type::Void)
                                              ? AbstractValue::fromInt(IntInterval::top())
                                              : AbstractState::topForType(retType);
                return ExprEval{top, FactOrigin::Type, std::move(state), false};
            }

            FactOriginMask allArgOrigins = FactOrigin::None;
            for (const auto& arg : call.args) {
                ExprEval argEval = analyzeExpr(*arg, std::move(state), mode, recordFacts);
                state = std::move(argEval.state);
                allArgOrigins |= argEval.origins;
                if (!state.isReachable()) {
                    return ExprEval{AbstractState::bottomForType(exprBaseType(call)),
                                    allArgOrigins,
                                    std::move(state),
                                    true};
                }
            }

            if (ioIt->second == BuiltinIoKind::ReadI32) {
                const AbstractValue val = AbstractState::topForType(Type::I32);
                if (recordFacts) recordExprValue(call, val, FactOrigin::Type);
                return ExprEval{val, FactOrigin::Type, std::move(state), true};
            }
            return ExprEval{AbstractValue::fromInt(IntInterval::top()),
                            allArgOrigins,
                            std::move(state),
                            true};
        }

        // Evaluate arguments ONCE, left-to-right.
        std::vector<TrackedValue> argValues;
        argValues.reserve(call.args.size());
        FactOriginMask allArgOrigins = FactOrigin::None;
        bool argsValid = true;

        for (const auto& arg : call.args) {
            ExprEval argEval = analyzeExpr(*arg, std::move(state), mode, recordFacts);
            state = std::move(argEval.state);
            allArgOrigins |= argEval.origins;
            argsValid = argsValid && argEval.contractExprValid;
            argValues.push_back(TrackedValue{std::move(argEval.value), argEval.origins});
            if (!state.isReachable()) {
                return ExprEval{AbstractState::bottomForType(exprBaseType(call)),
                                allArgOrigins,
                                std::move(state),
                                argsValid};
            }
        }

        const Type retType = exprBaseType(call);
        const auto targetIt = sema_.callTargets.find(&call);
        if (targetIt == sema_.callTargets.end()) {
            const AbstractValue top = (retType == Type::Void)
                                          ? AbstractValue::fromInt(IntInterval::top())
                                          : AbstractState::topForType(retType);
            if (recordFacts && retType != Type::Void) {
                recordExprValue(call, top, allArgOrigins | FactOrigin::Type);
            }
            return ExprEval{top, allArgOrigins | FactOrigin::Type, std::move(state), false};
        }

        const std::size_t calleeIdx = targetIt->second;
        const FunctionInfo& calleeInfo = sema_.functions[calleeIdx];
        const FunctionDecl* calleeDecl = fnDecls_[calleeIdx];

        // In v1, forbid direct calls to any user-defined function inside contract predicates
        // (avoids conflating verified `ensures` with purity and guaranteed termination).
        if (mode == ArithmeticMode::ExactMath) {
            if (recordFacts) {
                addDiagnostic(FactDiagnosticKind::Error,
                              "calling user-defined function '" +
                                  std::string(calleeInfo.name) +
                                  "' is not supported in contract predicates in this stage",
                              call.offset);
            }
            const AbstractValue top = (retType == Type::Void)
                                          ? AbstractValue::fromInt(IntInterval::top())
                                          : AbstractState::topForType(retType);
            if (recordFacts && retType != Type::Void) {
                recordExprValue(call, top, allArgOrigins | FactOrigin::Type);
            }
            return ExprEval{top, allArgOrigins | FactOrigin::Type, std::move(state), false};
        }

        // Build temporary callee parameter state from already-evaluated argument values.
        AbstractState calleeState = AbstractState::reachable();
        const std::size_t paramCount =
            std::min(calleeInfo.paramSymbols.size(), argValues.size());
        for (std::size_t i = 0; i < paramCount; ++i) {
            calleeState.setTracked(calleeInfo.paramSymbols[i], argValues[i]);
        }

        // Verify all callee `requires` preconditions at the call site.
        bool preconditionsHold = true;
        if (calleeDecl) {
            for (const ContractClause& clause : calleeDecl->contracts) {
                if (clause.kind != ContractClauseKind::Requires) {
                    continue;
                }
                const auto [proof, depOrigins] = evaluateContractPredicate(
                    *clause.predicate, calleeState, /*recordFacts=*/false);
                preconditionsHold &= proof == ProofResult::Proven;
                if (!recordFacts) continue;
                if (proof == ProofResult::Proven) {
                    addObligation(VerificationObligation{
                        ObligationKind::RequiresCheck,
                        ObligationStatus::Proven,
                        clause.predicate.get(),
                        nullptr,
                        &call,
                        currentFn_,
                        depOrigins,
                        call.offset,
                    });
                } else {
                    addObligation(VerificationObligation{
                        ObligationKind::RequiresCheck,
                        ObligationStatus::Failed,
                        clause.predicate.get(),
                        nullptr,
                        &call,
                        currentFn_,
                        depOrigins,
                        call.offset,
                    });
                    addDiagnostic(FactDiagnosticKind::Error,
                                  "failed to prove 'requires' precondition for call to '" +
                                      std::string(calleeInfo.name) + "'",
                                  call.offset);
                }
            }
        }

        // Propagate callee `ensures` ONLY if verified and not part of an unverified cycle.
        if (calleeInfo.isCode) {
            const auto& summary = demand_.functions.at(calleeIdx);
            allArgOrigins = FactOrigin::None;
            for (std::size_t i = 0; i < paramCount; ++i)
                if (summary.mayDemandParameter[i]) allArgOrigins |= argValues[i].origins;
            if (!sema_.materializedExprs.contains(&call) && conditionalFunctions_.contains(calleeDecl))
                allArgOrigins |= FactOrigin::Conditional;
        }
        if (!preconditionsHold) allArgOrigins |= FactOrigin::Conditional;
        TrackedValue retTracked{
            (retType == Type::Void) ? AbstractValue::fromInt(IntInterval::top())
                                    : AbstractState::topForType(retType),
            FactOrigin::Type | allArgOrigins,
        };

        if (retType != Type::Void && calleeDecl && ensuresVerified_[calleeIdx] &&
            !inCyclicScc_[calleeIdx] && !(allArgOrigins & FactOrigin::Conditional)) {
            const auto resSymIt = sema_.ensuresResultSymbols.find(calleeDecl);
            if (resSymIt != sema_.ensuresResultSymbols.end()) {
                const FactOriginMask propagatedOrigins =
                    FactOrigin::Ensures | allArgOrigins | ensuresDependencyOrigins_[calleeIdx];
                calleeState.set(resSymIt->second, AbstractState::topForType(retType), FactOrigin::Type);
                for (const ContractClause& clause : calleeDecl->contracts) {
                    if (clause.kind != ContractClauseKind::Ensures) {
                        continue;
                    }
                    calleeState = refineCondition(calleeState,
                                                  *clause.predicate,
                                                  /*assumeTrue=*/true,
                                                  ArithmeticMode::ExactMath,
                                                  propagatedOrigins);
                }
                if (calleeState.isReachable()) {
                    retTracked = calleeState.getTracked(resSymIt->second, retType);
                    retTracked.origins |= propagatedOrigins;
                }
            }
        }

        if (recordFacts && retType != Type::Void) {
            recordExprValue(call, retTracked.value, retTracked.origins);
        }
        return ExprEval{retTracked.value, retTracked.origins, std::move(state), argsValid};
    }

    ExprEval analyzeCodeBlockExpr(const CodeBlockExpr& expr, AbstractState outerState) {
        const Type retType = exprBaseType(expr);

        ++inCodeBlockDepth_;
        codeBlockReturnAccumulators_.emplace_back();
        conditionalBlocks_.push_back(false);

        (void)analyzeBlock(*expr.body, outerState);

        std::optional<TrackedValue> retVal = codeBlockReturnAccumulators_.back();
        const bool conditional = conditionalBlocks_.back();
        codeBlockReturnAccumulators_.pop_back();
        conditionalBlocks_.pop_back();
        --inCodeBlockDepth_;

        // A dormant region cannot establish its internal checks or completion.
        const TrackedValue resultVal =
            (!conditional && retVal.has_value())
                ? *retVal
                : TrackedValue{AbstractState::topForType(retType),
                               FactOrigin::Type | FactOrigin::Conditional};
        recordExprValue(expr, resultVal.value, resultVal.origins);
        return ExprEval{resultVal.value, resultVal.origins, std::move(outerState), true};
    }

    ExprEval analyzeInExpr(const InExpr& expr,
                           AbstractState state,
                           ArithmeticMode mode,
                           bool recordFacts) {
        ExprEval valEval = analyzeExpr(*expr.value, std::move(state), mode, recordFacts);
        if (!valEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom),
                            valEval.origins,
                            std::move(valEval.state)};
        }

        const auto* range = dynamic_cast<const RangeExpr*>(expr.domain.get());
        if (!range) {
            const AbstractValue unknown = AbstractValue::fromBool(BoolDomain::Unknown);
            if (recordFacts) recordExprValue(expr, unknown, valEval.origins);
            return ExprEval{unknown, valEval.origins, std::move(valEval.state)};
        }

        ExprEval startEval =
            analyzeExpr(*range->start, std::move(valEval.state), mode, recordFacts);
        if (!startEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom),
                            valEval.origins | startEval.origins,
                            std::move(startEval.state)};
        }

        ExprEval endEval =
            analyzeExpr(*range->end, std::move(startEval.state), mode, recordFacts);
        if (!endEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom),
                            valEval.origins | startEval.origins | endEval.origins,
                            std::move(endEval.state)};
        }

        const FactOriginMask orig =
            valEval.origins | startEval.origins | endEval.origins | FactOrigin::Derived;
        const bool allValid =
            valEval.contractExprValid && startEval.contractExprValid && endEval.contractExprValid;
        const ProofResult p = proveInRange(valEval.value.asInt(),
                                           startEval.value.asInt(),
                                           endEval.value.asInt(),
                                           range->isInclusive);
        const AbstractValue res = AbstractValue::fromBool(boolDomainFromProof(p));
        if (recordFacts) recordExprValue(expr, res, orig);
        return ExprEval{res, orig, std::move(endEval.state), allValid};
    }

    ExprEval analyzeChainedComparisonExpr(const ChainedComparisonExpr& expr,
                                          AbstractState state,
                                          ArithmeticMode mode,
                                          bool recordFacts) {
        if (expr.operands.size() < 2 || expr.ops.size() + 1 != expr.operands.size()) {
            const AbstractValue unknown = AbstractValue::fromBool(BoolDomain::Unknown);
            if (recordFacts) recordExprValue(expr, unknown, FactOrigin::Type);
            return ExprEval{unknown, FactOrigin::Type, std::move(state), false};
        }

        ExprEval prevEval = analyzeExpr(*expr.operands[0], std::move(state), mode, recordFacts);
        if (!prevEval.state.isReachable()) {
            return ExprEval{AbstractValue::fromBool(BoolDomain::Bottom),
                            prevEval.origins,
                            std::move(prevEval.state),
                            prevEval.contractExprValid};
        }

        AbstractState activeState = std::move(prevEval.state);
        AbstractValue prevVal = std::move(prevEval.value);
        FactOriginMask allOrigins = prevEval.origins;
        bool allValid = prevEval.contractExprValid;
        AbstractState falseStates = AbstractState::unreachable();
        BoolDomain resultBool = BoolDomain::Bottom;

        for (std::size_t i = 0; i < expr.ops.size(); ++i) {
            ExprEval nextEval =
                analyzeExpr(*expr.operands[i + 1], std::move(activeState), mode, recordFacts);
            allOrigins |= nextEval.origins;
            allValid = allValid && nextEval.contractExprValid;
            if (!nextEval.state.isReachable()) {
                activeState = AbstractState::unreachable();
                break;
            }

            const ProofResult stepProof =
                evaluateRelationalProof(expr.ops[i], prevVal.asInt(), nextEval.value.asInt());

            if (stepProof == ProofResult::Disproven) {
                if (mode == ArithmeticMode::ExactMath) {
                    for (auto j = i + 2; j < expr.operands.size(); ++j) {
                        ExprEval tailCheck = analyzeExpr(*expr.operands[j], nextEval.state, mode, recordFacts);
                        allValid = allValid && tailCheck.contractExprValid;
                    }
                } else if (recordFacts) {
                    for (auto j = i + 2; j < expr.operands.size(); ++j)
                        markSkippedOperand(*expr.operands[j]);
                }
                falseStates = AbstractState::join(falseStates, nextEval.state);
                resultBool = boolJoin(resultBool, BoolDomain::False);
                activeState = AbstractState::unreachable();
                break;
            }

            if (stepProof == ProofResult::Unknown) {
                AbstractState stepFalse = refineComparisonPair(nextEval.state,
                                                               *expr.operands[i],
                                                               expr.ops[i],
                                                               *expr.operands[i + 1],
                                                               false,
                                                               mode,
                                                               FactOrigin::Branch | allOrigins);
                if (stepFalse.isReachable()) {
                    falseStates = AbstractState::join(falseStates, stepFalse);
                    resultBool = boolJoin(resultBool, BoolDomain::False);
                }
            }

            activeState = refineComparisonPair(nextEval.state,
                                               *expr.operands[i],
                                               expr.ops[i],
                                               *expr.operands[i + 1],
                                               true,
                                               mode,
                                               FactOrigin::Branch | allOrigins);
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
        if (recordFacts) recordExprValue(expr, res, allOrigins | FactOrigin::Derived);
        return ExprEval{res, allOrigins | FactOrigin::Derived, std::move(finalState), allValid};
    }

    // ------------------------------------------------------------------------
    // Condition Refinement (pure read-only queries: recordFacts = false)
    // ------------------------------------------------------------------------

    AbstractState refineComparisonPair(const AbstractState& state,
                                       const Expr& lhsExpr,
                                       BinaryOp op,
                                       const Expr& rhsExpr,
                                       bool assumeTrue,
                                       ArithmeticMode mode,
                                       FactOriginMask addedOrigins) {
        if (!state.isReachable()) {
            return state;
        }
        const BinaryOp effectiveOp = assumeTrue ? op : negateComparison(op);

        const ExprEval lhsEval = analyzeExpr(lhsExpr, state, mode, /*recordFacts=*/false);
        const ExprEval rhsEval = analyzeExpr(rhsExpr, state, mode, /*recordFacts=*/false);
        if (!lhsEval.value.isInt() || !rhsEval.value.isInt()) {
            return state;
        }

        const ProofResult check =
            evaluateRelationalProof(effectiveOp, lhsEval.value.asInt(), rhsEval.value.asInt());
        if (check == ProofResult::Disproven) {
            return AbstractState::unreachable();
        }

        const FactOriginMask mergedOrigins = addedOrigins | lhsEval.origins | rhsEval.origins;
        AbstractState refined = state;

        if (const auto* lhsName = dynamic_cast<const NameExpr*>(&lhsExpr)) {
            const auto it = sema_.nameBindings.find(lhsName);
            if (it != sema_.nameBindings.end()) {
                const auto constraint =
                    impliedConstraintForLhs(effectiveOp, lhsEval.value.asInt(), rhsEval.value.asInt());
                if (constraint.has_value()) {
                    refined.refine(
                        it->second, Type::I32, AbstractValue::fromInt(*constraint), mergedOrigins);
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
                        refined.refine(it->second,
                                       Type::I32,
                                       AbstractValue::fromInt(*constraint),
                                       mergedOrigins);
                    }
                }
            }
        }

        return refined;
    }

    AbstractState refineCondition(const AbstractState& state,
                                  const Expr& cond,
                                  bool assumeTrue,
                                  ArithmeticMode mode,
                                  FactOriginMask addedOrigins) {
        if (!state.isReachable() || (addedOrigins & FactOrigin::Conditional)) {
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
            refined.refine(it->second,
                           Type::Bool,
                           AbstractValue::fromBool(boolFromConstant(assumeTrue)),
                           addedOrigins);
            return refined;
        }

        if (const auto* unary = dynamic_cast<const UnaryExpr*>(&cond)) {
            if (unary->op == UnaryOp::LogicalNot) {
                return refineCondition(state, *unary->operand, !assumeTrue, mode, addedOrigins);
            }
            return state;
        }

        if (const auto* binary = dynamic_cast<const BinaryExpr*>(&cond)) {
            if (binary->op == BinaryOp::LogicalAnd) {
                if (assumeTrue) {
                    AbstractState s = refineCondition(state, *binary->left, true, mode, addedOrigins);
                    return refineCondition(s, *binary->right, true, mode, addedOrigins);
                }
                AbstractState leftFalse =
                    refineCondition(state, *binary->left, false, mode, addedOrigins);
                AbstractState leftTrueRightFalse = refineCondition(
                    refineCondition(state, *binary->left, true, mode, addedOrigins),
                    *binary->right,
                    false,
                    mode,
                    addedOrigins);
                return AbstractState::join(leftFalse, leftTrueRightFalse);
            }

            if (binary->op == BinaryOp::LogicalOr) {
                if (!assumeTrue) {
                    AbstractState s = refineCondition(state, *binary->left, false, mode, addedOrigins);
                    return refineCondition(s, *binary->right, false, mode, addedOrigins);
                }
                AbstractState leftTrue =
                    refineCondition(state, *binary->left, true, mode, addedOrigins);
                AbstractState leftFalseRightTrue = refineCondition(
                    refineCondition(state, *binary->left, false, mode, addedOrigins),
                    *binary->right,
                    true,
                    mode,
                    addedOrigins);
                return AbstractState::join(leftTrue, leftFalseRightTrue);
            }

            switch (binary->op) {
                case BinaryOp::Lt:
                case BinaryOp::Le:
                case BinaryOp::Gt:
                case BinaryOp::Ge:
                case BinaryOp::Eq:
                case BinaryOp::Ne:
                    return refineComparisonPair(
                        state, *binary->left, binary->op, *binary->right, assumeTrue, mode, addedOrigins);
                default:
                    return state;
            }
        }

        if (const auto* inExpr = dynamic_cast<const InExpr*>(&cond)) {
            const auto* range = dynamic_cast<const RangeExpr*>(inExpr->domain.get());
            if (!range) {
                return state;
            }

            const ExprEval valEval = analyzeExpr(*inExpr->value, state, mode, /*recordFacts=*/false);
            const ExprEval startEval = analyzeExpr(*range->start, state, mode, /*recordFacts=*/false);
            const ExprEval endEval = analyzeExpr(*range->end, state, mode, /*recordFacts=*/false);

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
                        const FactOriginMask mergedOrigins =
                            addedOrigins | startEval.origins | endEval.origins;
                        AbstractState refined = state;
                        refined.refine(it->second,
                                       Type::I32,
                                       AbstractValue::fromInt(constraint),
                                       mergedOrigins);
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
                    refined = refineComparisonPair(refined,
                                                   *chain->operands[i],
                                                   chain->ops[i],
                                                   *chain->operands[i + 1],
                                                   true,
                                                   mode,
                                                   addedOrigins);
                }
                return refined;
            }

            bool allProven = true;
            for (std::size_t i = 0; i < chain->ops.size(); ++i) {
                const ExprEval l =
                    analyzeExpr(*chain->operands[i], state, mode, /*recordFacts=*/false);
                const ExprEval r =
                    analyzeExpr(*chain->operands[i + 1], state, mode, /*recordFacts=*/false);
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
    LoopAnalysisBudget budget_;
    const CodeDemandGraph& demand_;
    std::unordered_map<const Stmt*, LoopId> loops_;
    std::unordered_set<const IfStmt*> optionalBranches_;
    bool conditionalFunction_ = false;
    std::unordered_set<const FunctionDecl*> conditionalFunctions_;
    FactAnalysisResult result_;
    bool commitResults_ = true;

    std::vector<const FunctionDecl*> fnDecls_;
    std::vector<bool> ensuresVerified_;
    std::vector<FactOriginMask> ensuresDependencyOrigins_;
    std::vector<bool> inCyclicScc_;

    const FunctionDecl* currentFn_ = nullptr;
    std::size_t currentFnIndex_ = 0;
    bool currentFnEnsuresOk_ = true;
    FactOriginMask currentFnEnsuresOrigins_ = FactOrigin::None;
    std::optional<AbstractValue> currentReturnAccumulator_;
    std::vector<std::optional<TrackedValue>> codeBlockReturnAccumulators_;
    std::vector<bool> conditionalBlocks_;
    int inCodeBlockDepth_ = 0;
};

}  // namespace

FactAnalysisResult analyzeFacts(const ParseResult& parseResult,
                                const SemaResult& semaResult,
                                LoopAnalysisBudget budget) {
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

    auto structure = buildCodeDemandStructure(parseResult, semaResult);
    if (!structure.graph) {
        result.diagnostics.push_back({FactDiagnosticKind::Error, structure.diagnostic,
                                      structure.offset});
        return result;
    }
    FactAnalyzer analyzer(parseResult.program, semaResult, budget, *structure.graph);
    try {
        return analyzer.run();
    } catch (const FactDiagnostic& failure) {
        result.diagnostics.push_back(failure);
        return result;
    }
}

}  // namespace yurion
