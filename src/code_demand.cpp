#include "code_demand.hpp"

#include <algorithm>
#include <utility>

namespace yurion {
namespace {

struct Incomplete {
    const char* reason;
    std::size_t offset;
};

class Builder {
    const Program& program;
    const SemaResult& sema;
    CodeDemandGraph& graph;
    std::unordered_multimap<const Expr*, const VerificationObligation*> evidence;

public:
    Builder(const Program& p, const SemaResult& s, const FactAnalysisResult& facts,
            CodeDemandGraph& g) : program(p), sema(s), graph(g) {
        for (const auto& ob : facts.obligations) evidence.emplace(ob.predicate, &ob);
    }

    void build() {
        // Function declarations are in source order. Leave pure ordinary bodies to Y012-A.
        std::vector<std::size_t> codeOffsets;
        for (const auto& [expr, type] : sema.exprTypes) {
            if (type.kind == ValueKind::Code && sema.exprContexts.at(expr) == EvalContext::Normal)
                codeOffsets.push_back(expr->offset);
        }
        for (const auto& [decl, id] : sema.varDeclSymbols) {
            if (decl->isCode) codeOffsets.push_back(decl->offset);
        }
        std::sort(codeOffsets.begin(), codeOffsets.end());
        for (std::size_t i = 0; i < program.functions.size(); ++i) {
            const auto& fn = program.functions[i];
            auto first = std::lower_bound(codeOffsets.begin(), codeOffsets.end(), fn.offset);
            const bool mixed = first != codeOffsets.end() &&
                (i + 1 == program.functions.size() || *first < program.functions[i + 1].offset);
            if (!fn.isCode && !mixed) continue;

            const auto index = sema.functionIndices.at(&fn);
            const auto region = graph.regions.size();
            graph.regions.push_back({fn.isCode ? RegionKind::CodeFunction : RegionKind::Ordinary,
                                     &fn, std::nullopt});
            CodeFunctionDemand summary{region};
            for (SymbolId id : sema.functions[index].paramSymbols) {
                auto kind = fn.isCode ? ComputationKind::Parameter : ComputationKind::OrdinaryInput;
                auto param = node(region, kind, sema.symbols[id].baseType);
                bind(id, param);
                summary.parameters.push_back(param);
            }
            graph.functions.emplace(index, std::move(summary));
            for (const auto& clause : fn.contracts) {
                auto kind = clause.kind == ContractClauseKind::Requires
                                ? ObligationKind::RequiresCheck : ObligationKind::EnsuresCheck;
                obligation({kind, region, clause.predicate.get()});
            }
            statement(*fn.body, region);
        }
    }

private:
    ComputationId node(RegionId region, ComputationKind kind, Type type,
                       std::vector<ComputationId> inputs = {}, const Expr* expr = nullptr,
                       const Stmt* stmt = nullptr) {
        auto id = graph.nodes.size();
        graph.nodes.push_back({kind, type, region, std::move(inputs), expr, stmt});
        return id;
    }

    void bind(SymbolId symbol, ComputationId id) {
        graph.nodes[id].symbol = symbol;
        graph.versions[symbol].push_back(id);
    }

    ComputationId current(SymbolId symbol) const {
        return graph.versions.at(symbol).back();
    }

    void write(SymbolId symbol, ComputationId value, RegionId region, const Stmt& stmt,
               bool deferred = false) {
        auto id = node(region, ComputationKind::Binding, sema.symbols[symbol].baseType,
                       {value}, nullptr, &stmt);
        bind(symbol, id);
        if (!deferred && graph.regions[region].kind == RegionKind::Ordinary)
            graph.regions[region].eagerRoots.push_back(id);
    }

    void obligation(CodeObligation ob) {
        const auto [begin, end] = evidence.equal_range(ob.predicate);
        for (auto it = begin; it != end; ++it) {
            const auto& fact = *it->second;
            if (fact.kind == ob.kind && fact.stmt == ob.statement && fact.call == ob.call &&
                fact.fn == graph.regions[ob.region].function) {
                ob.reportedStatus = fact.status;
                break;
            }
        }
        graph.regions[ob.region].obligations.push_back(graph.obligations.size());
        graph.obligations.push_back(ob);
    }

    ComputationId nested(RegionId parent, const Expr& expr, const BlockStmt* body) {
        auto child = graph.regions.size();
        graph.regions.push_back({body ? RegionKind::CodeBlock : RegionKind::DeferredInitializer,
                                 graph.regions[parent].function, parent});
        if (body) {
            statement(*body, child);
        } else {
            auto result = expression(expr, child);
            graph.regions[child].result = result;
        }
        auto id = node(parent, ComputationKind::CodeBlock, sema.exprTypes.at(&expr).base,
                       {}, &expr);
        graph.nodes[id].nestedRegion = child;
        return id;
    }

    bool statement(const Stmt& stmt, RegionId region) {
        const bool ordinary = graph.regions[region].kind == RegionKind::Ordinary;
        if (auto* block = dynamic_cast<const BlockStmt*>(&stmt)) {
            bool returned = false;
            for (const auto& s : block->statements) {
                if (returned)
                    throw Incomplete{"early return requires control dependencies", s->offset};
                returned = statement(*s, region);
            }
            return returned;
        } else if (auto* decl = dynamic_cast<const VarDeclStmt*>(&stmt)) {
            auto id = sema.varDeclSymbols.at(decl);
            const Expr& init = *decl->initializer;
            if (decl->kind == VarDeclKind::Const) {
                auto value = node(region, ComputationKind::Constant, sema.symbols[id].baseType,
                                  {}, &init, decl);
                graph.expressions.emplace(&init, value);
                bind(id, value);
                return false;
            }
            auto value = decl->isCode && !dynamic_cast<const CodeBlockExpr*>(&init)
                             ? nested(region, init, nullptr) : expression(init, region);
            write(id, value, region, stmt, decl->isCode);
        } else if (auto* assign = dynamic_cast<const AssignStmt*>(&stmt)) {
            auto id = sema.assignTargets.at(assign);
            auto rhs = expression(*assign->value, region);
            if (assign->op != AssignOp::Assign)
                rhs = node(region, ComputationKind::Binary, Type::I32,
                           {current(id), rhs}, nullptr, assign);
            write(id, rhs, region, stmt);
        } else if (auto* step = dynamic_cast<const IncDecStmt*>(&stmt)) {
            auto id = sema.incDecTargets.at(step);
            auto value = node(region, ComputationKind::Unary, Type::I32,
                              {current(id)}, nullptr, step);
            write(id, value, region, stmt);
        } else if (auto* ret = dynamic_cast<const ReturnStmt*>(&stmt)) {
            if (ret->value) {
                auto value = expression(*ret->value, region);
                graph.regions[region].result = value;
            }
            return true;
        } else if (auto* call = dynamic_cast<const CallStmt*>(&stmt)) {
            auto value = expression(*call->call, region);
            if (ordinary) graph.regions[region].eagerRoots.push_back(value);
        } else if (auto* contract = dynamic_cast<const ContractStmt*>(&stmt)) {
            auto kind = contract->kind == ContractStmtKind::Prove ? ObligationKind::ProveCheck
                      : contract->kind == ContractStmtKind::Assert ? ObligationKind::AssertCheck
                                                                  : ObligationKind::TrustmeCheck;
            auto predicate = expression(*contract->predicate, region);
            obligation({kind, region, contract->predicate.get(), contract, nullptr, predicate});
        } else {
            throw Incomplete{"branch or loop requires control dependencies", stmt.offset};
        }
        return false;
    }

    ComputationId expression(const Expr& expr, RegionId region) {
        auto id = buildExpression(expr, region);
        graph.expressions.emplace(&expr, id);
        return id;
    }

    ComputationId buildExpression(const Expr& expr, RegionId region) {
        if (auto* name = dynamic_cast<const NameExpr*>(&expr))
            return current(sema.nameBindings.at(name));
        if (auto* block = dynamic_cast<const CodeBlockExpr*>(&expr))
            return nested(region, expr, block->body.get());
        if (dynamic_cast<const ChainedComparisonExpr*>(&expr))
            throw Incomplete{"chained comparison requires conditional demand", expr.offset};
        auto type = sema.exprTypes.at(&expr).base;
        if (dynamic_cast<const IntegerExpr*>(&expr) || dynamic_cast<const BoolExpr*>(&expr))
            return node(region, ComputationKind::Constant, type, {}, &expr);
        if (auto* unary = dynamic_cast<const UnaryExpr*>(&expr))
            return node(region, ComputationKind::Unary, type,
                        {expression(*unary->operand, region)}, &expr);
        if (auto* binary = dynamic_cast<const BinaryExpr*>(&expr)) {
            if (binary->op == BinaryOp::LogicalAnd || binary->op == BinaryOp::LogicalOr)
                throw Incomplete{"short circuit requires conditional demand", expr.offset};
            return node(region, ComputationKind::Binary, type,
                        {expression(*binary->left, region), expression(*binary->right, region)},
                        &expr);
        }
        if (auto* in = dynamic_cast<const InExpr*>(&expr)) {
            const auto& range = static_cast<const RangeExpr&>(*in->domain);
            return node(region, ComputationKind::In, type, {expression(*in->value, region),
                        expression(*range.start, region), expression(*range.end, region)}, &expr);
        }
        if (auto* call = dynamic_cast<const CallExpr*>(&expr)) {
            if (sema.builtinClamps.contains(call)) {
                const auto& range = static_cast<const RangeExpr&>(*call->args[1]);
                return node(region, ComputationKind::Clamp, type,
                            {expression(*call->args[0], region), expression(*range.start, region),
                             expression(*range.end, region)}, &expr);
            }
            auto target = sema.callTargets.at(call);
            bool code = sema.functions[target].isCode;
            std::vector<ComputationId> args;
            for (const auto& arg : call->args) {
                auto input = expression(*arg, region);
                args.push_back(input);
                // Ordinary value expressions run even if the Code callee ignores this slot.
                if (code && sema.exprContexts.at(arg.get()) == EvalContext::Normal &&
                    sema.exprTypes.at(arg.get()).kind == ValueKind::Value)
                    graph.regions[region].eagerRoots.push_back(input);
            }
            for (const auto& clause : program.functions[target].contracts) {
                if (clause.kind == ContractClauseKind::Requires)
                    obligation({ObligationKind::RequiresCheck, region, clause.predicate.get(),
                                nullptr, call});
            }
            if (!code)
                return node(region, ComputationKind::OrdinaryInput, type, std::move(args), &expr);
            auto id = node(region, ComputationKind::Call, type, {}, &expr);
            graph.calls.emplace(id, CodeCall{target, std::move(args)});
            return id;
        }
        throw Incomplete{"unsupported computation", expr.offset};
    }
};

class Propagation {
    CodeDemandGraph& graph;
    CodeDemandOptions options;

    bool needsCheck(ObligationKind kind) const {
        return kind == ObligationKind::AssertCheck ||
               (kind == ObligationKind::TrustmeCheck && options.checkTrust);
    }

    DemandSet emptySet() const {
        return {std::vector<bool>(graph.nodes.size()), std::vector<bool>(graph.regions.size()),
                std::vector<bool>(graph.obligations.size())};
    }

    void activate(RegionId id, DemandSet& set, std::vector<ComputationId>& work) {
        if (set.regions[id]) return;
        set.regions[id] = true;
        const auto& region = graph.regions[id];
        if (region.result) work.push_back(*region.result);
        work.insert(work.end(), region.eagerRoots.begin(), region.eagerRoots.end());
        for (auto ob : region.obligations) {
            const auto& check = graph.obligations[ob];
            if (needsCheck(check.kind)) {
                set.runtimeObligations[ob] = true;
                work.push_back(*check.predicateNode);
            }
        }
    }

    void summarize(CodeFunctionDemand& fn) {
        if (graph.ifRequested.regions[fn.region]) return;
        trace(fn.region, graph.ifRequested, true);
        for (auto p : fn.parameters)
            fn.mayDemandParameter.push_back(graph.ifRequested.nodes[p]);
    }

    void trace(RegionId root, DemandSet& set, bool local) {
        std::vector<ComputationId> work;
        activate(root, set, work);
        while (!work.empty()) {
            auto id = work.back();
            work.pop_back();
            if (set.nodes[id]) continue;
            set.nodes[id] = true;
            const auto& node = graph.nodes[id];
            work.insert(work.end(), node.inputs.begin(), node.inputs.end());
            if (node.nestedRegion) activate(*node.nestedRegion, set, work);
            if (node.kind != ComputationKind::Call) continue;

            const auto& call = graph.calls.at(id);
            auto& callee = graph.functions.at(call.calleeIndex);
            // Sema rejects recursive Code calls. Summaries are shared, actuals are local.
            if (local) summarize(callee);
            else activate(callee.region, set, work);
            for (std::size_t i = 0; i < call.arguments.size(); ++i) {
                if (callee.mayDemandParameter.at(i)) work.push_back(call.arguments[i]);
            }
        }
    }

public:
    Propagation(CodeDemandGraph& g, CodeDemandOptions opts) : graph(g), options(opts) {}

    void run() {
        for (ComputationId id = 0; id < graph.nodes.size(); ++id) {
            auto& node = graph.nodes[id];
            auto region = node.nestedRegion;
            if (node.kind == ComputationKind::Call)
                region = graph.functions.at(graph.calls.at(id).calleeIndex).region;
            if (!region) continue;
            for (auto ob : graph.regions[*region].obligations) {
                if (needsCheck(graph.obligations[ob].kind))
                    node.requiredObligations.push_back(ob);
            }
        }
        graph.ifRequested = emptySet();
        graph.demanded = emptySet();
        for (auto& [index, fn] : graph.functions) summarize(fn);
        for (const auto& [index, fn] : graph.functions) {
            if (graph.regions[fn.region].kind == RegionKind::Ordinary)
                trace(fn.region, graph.demanded, false);
        }
    }
};

}  // namespace

CodeDemandResult analyzeCodeDemand(const ParseResult& parsed, const SemaResult& sema,
                                   const FactAnalysisResult& facts, CodeDemandOptions options) {
    if (!parsed.ok())
        return {CodeDemandStatus::Error, {}, parsed.error->message, parsed.error->offset};
    if (!sema.ok())
        return {CodeDemandStatus::Error, {}, sema.errors.front().message, sema.errors.front().offset};
    for (const auto& diag : facts.diagnostics) {
        if (diag.kind == FactDiagnosticKind::Error)
            return {CodeDemandStatus::Error, {}, diag.message, diag.offset};
    }
    for (const auto& ob : facts.obligations) {
        if (ob.status == ObligationStatus::Failed)
            return {CodeDemandStatus::Error, {}, "failed verification obligation", ob.offset};
    }
    try {
        CodeDemandGraph graph;
        Builder(parsed.program, sema, facts, graph).build();
        Propagation(graph, options).run();
        return {CodeDemandStatus::Complete, std::move(graph), {}};
    } catch (const Incomplete& issue) {
        return {CodeDemandStatus::Incomplete, {}, issue.reason, issue.offset};
    }
}

}  // namespace yurion
