#include "code_demand.hpp"

#include <algorithm>
#include <utility>

namespace yurion {
namespace {

struct Incomplete {
    const char* reason;
    std::size_t offset;
};

bool needsCheck(ObligationKind kind, bool checkTrust) {
    return kind == ObligationKind::AssertCheck ||
           (kind == ObligationKind::TrustmeCheck && checkTrust);
}

class Builder {
    const Program& program;
    const SemaResult& sema;
    CodeDemandGraph& graph;

    using Environment = std::unordered_map<SymbolId, ComputationId>;
    Environment env;
    ControlId here = 0;

    ControlId control(ControlKind kind, RegionId region, std::optional<ControlId> parent = {},
                      std::optional<ComputationId> condition = {}, std::optional<LoopId> loop = {}) {
        graph.controls.push_back({kind, region, parent, condition, loop});
        return graph.controls.size() - 1;
    }

    void step(StepKind kind, std::size_t index, std::optional<ControlId> other = {}) {
        graph.controls[here].steps.push_back({kind, index, other});
    }

    void enter(RegionId region) {
        here = control(ControlKind::Entry, region);
        graph.regions[region].entry = here;
    }

    std::pair<ControlId, ControlId> arms(RegionId region, ComputationId condition) {
        auto yes = control(ControlKind::TrueArm, region, here, condition);
        auto no = control(ControlKind::FalseArm, region, here, condition);
        step(StepKind::Branch, yes, no);
        return {yes, no};
    }

public:
    Builder(const Program& p, const SemaResult& s, CodeDemandGraph& g)
        : program(p), sema(s), graph(g) {}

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
            env.clear();
            enter(region);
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
        graph.nodes[id].control = here;
        graph.nodes[id].position = graph.controls[here].steps.size();
        return id;
    }

    void bind(SymbolId symbol, ComputationId id) {
        graph.nodes[id].symbol = symbol;
        graph.versions[symbol].push_back(id);
        env[symbol] = id;
    }

    ComputationId current(SymbolId symbol) const {
        return env.at(symbol);
    }

    void write(SymbolId symbol, ComputationId value, RegionId region, const Stmt& stmt,
               bool deferred = false) {
        auto id = node(region, ComputationKind::Binding, sema.symbols[symbol].baseType,
                       {value}, nullptr, &stmt);
        bind(symbol, id);
        if (!deferred && graph.regions[region].kind == RegionKind::Ordinary)
            step(StepKind::Eager, id);
    }

    void obligation(CodeObligation ob) {
        ob.control = here;
        ob.position = graph.controls[here].steps.size();
        if (ob.kind == ObligationKind::AssertCheck || ob.kind == ObligationKind::TrustmeCheck)
            step(StepKind::Check, graph.obligations.size());
        graph.regions[ob.region].obligations.push_back(graph.obligations.size());
        graph.obligations.push_back(ob);
    }

    ComputationId nested(RegionId parent, const Expr& expr, const BlockStmt* body) {
        auto child = graph.regions.size();
        graph.regions.push_back({body ? RegionKind::CodeBlock : RegionKind::DeferredInitializer,
                                 graph.regions[parent].function, parent});
        auto saved = here;
        auto outer = env;
        enter(child);
        if (body) {
            statement(*body, child);
        } else {
            auto result = expression(expr, child);
            graph.regions[child].result = result;
        }
        here = saved;
        env = std::move(outer);
        auto id = node(parent, ComputationKind::CodeBlock, sema.exprTypes.at(&expr).base,
                       {}, &expr);
        graph.nodes[id].nestedRegion = child;
        return id;
    }

    bool conditional(const IfStmt& stmt, RegionId region, bool ordinary) {
        auto test = expression(*stmt.condition, region);
        if (ordinary) step(StepKind::Eager, test);
        auto entry = here;
        auto initial = env;
        auto [yes, no] = arms(region, test);
        graph.controls[entry].steps.back().branch = &stmt;

        here = yes;
        bool yesReturns = statement(*stmt.thenBranch, region);
        auto yesEnd = here;
        auto yesEnv = std::move(env);

        env = initial;
        here = no;
        bool noReturns = stmt.elseBranch && statement(*stmt.elseBranch, region);
        auto noEnd = here;
        auto noEnv = std::move(env);
        env = std::move(initial);
        if (yesReturns && noReturns) return true;

        here = control(ControlKind::Join, region, entry);
        graph.controls[entry].next = here;
        auto& incoming = graph.controls[here].predecessors;
        if (!yesReturns) incoming.push_back(yesEnd);
        if (!noReturns) incoming.push_back(noEnd);
        for (auto& [symbol, value] : env) {
            auto a = yesEnv.at(symbol);
            auto b = noEnv.at(symbol);
            if (yesReturns || noReturns || a == b) {
                value = yesReturns ? b : a;
                continue;
            }
            auto merged = node(region, ComputationKind::Merge, sema.symbols[symbol].baseType,
                               {}, nullptr, &stmt);
            graph.nodes[merged].alternatives = {{a, yesEnd}, {b, noEnd}};
            graph.nodes[merged].selector = test;
            bind(symbol, merged);
        }
        return false;
    }

    void modified(const Stmt& stmt, std::vector<SymbolId>& symbols) const {
        if (auto* block = dynamic_cast<const BlockStmt*>(&stmt)) {
            for (const auto& child : block->statements) modified(*child, symbols);
        } else if (auto* assign = dynamic_cast<const AssignStmt*>(&stmt)) {
            symbols.push_back(sema.assignTargets.at(assign));
        } else if (auto* inc = dynamic_cast<const IncDecStmt*>(&stmt)) {
            symbols.push_back(sema.incDecTargets.at(inc));
        } else if (auto* branch = dynamic_cast<const IfStmt*>(&stmt)) {
            modified(*branch->thenBranch, symbols);
            if (branch->elseBranch) modified(*branch->elseBranch, symbols);
        } else if (auto* loop = dynamic_cast<const ForCondStmt*>(&stmt)) {
            modified(*loop->body, symbols);
        } else if (auto* loop = dynamic_cast<const ForInStmt*>(&stmt)) {
            modified(*loop->body, symbols);
        } else if (auto* loop = dynamic_cast<const ForInfiniteStmt*>(&stmt)) {
            modified(*loop->body, symbols);
        }
    }

    bool iteration(const Stmt& stmt, const BlockStmt& body, RegionId region, bool ordinary,
                   const Expr* condition, const ForInStmt* range) {
        auto id = graph.loops.size();
        auto entry = here;
        auto test = control(ControlKind::LoopTest, region, entry, {}, id);
        auto inside = control(ControlKind::LoopBody, region, entry, {}, id);
        LoopRecord loop{condition ? LoopKind::Condition : LoopKind::Infinite,
                        &stmt, entry, test, inside};
        graph.loops.push_back(loop);
        if (range) {
            const auto& bounds = static_cast<const RangeExpr&>(*range->iterable);
            loop.kind = bounds.isInclusive ? LoopKind::Inclusive : LoopKind::HalfOpen;
            loop.start = expression(*bounds.start, region);
            loop.end = expression(*bounds.end, region);
        }
        step(StepKind::Loop, id);
        auto initial = env;
        std::vector<SymbolId> writes;
        modified(body, writes);
        std::sort(writes.begin(), writes.end());
        writes.erase(std::unique(writes.begin(), writes.end()), writes.end());

        here = test;
        for (auto symbol : writes) {
            if (!initial.contains(symbol)) continue;
            auto header = node(region, ComputationKind::LoopHeader, sema.symbols[symbol].baseType);
            bind(symbol, header);
            graph.nodes[header].loop = id;
            graph.nodes[header].alternatives.push_back(
                {initial.at(symbol), entry, IterationRelation::InitialEntry});
        }
        if (condition) loop.condition = expression(*condition, region);
        auto headers = env;
        here = inside;
        if (range) {
            loop.index = node(region, ComputationKind::LoopIndex, Type::I32, {}, nullptr, range);
            graph.nodes[*loop.index].loop = id;
            bind(sema.loopVarSymbols.at(range), *loop.index);
        }
        auto returnsBefore = graph.regions[region].returns.size();
        auto checksBefore = graph.regions[region].obligations.size();
        bool terminated = statement(body, region);
        const auto& r = graph.regions[region];
        bool required = ordinary || r.returns.size() != returnsBefore;
        for (auto i = checksBefore; i < r.obligations.size(); ++i)
            required |= needsCheck(graph.obligations[r.obligations[i]].kind, graph.checkTrust);
        if (!terminated) loop.backedge = here;
        auto after = std::move(env);
        env = std::move(initial);
        here = control(ControlKind::Join, region, entry);
        bool infinite = loop.kind == LoopKind::Infinite;
        if (!required) loop.bypass = here;
        if (!infinite) {
            loop.normalExit = here;
            graph.controls[here].predecessors.push_back(test);
        }
        if (loop.bypass || loop.normalExit) graph.controls[entry].next = here;

        for (auto symbol : writes) {
            if (!env.contains(symbol)) continue;
            auto header = headers.at(symbol);
            auto input = current(symbol);
            std::optional<ComputationId> back;
            if (loop.backedge) {
                back = after.at(symbol);
                graph.nodes[header].alternatives.push_back(
                    {*back, *loop.backedge, IterationRelation::PreviousIteration});
            }
            if (!back || *back == header) continue;
            // An infinite loop can be demanded for its output but cannot supply a value.
            auto output = node(region, ComputationKind::LoopExit, sema.symbols[symbol].baseType);
            graph.nodes[output].loop = id;
            if (!infinite) {
                graph.nodes[output].alternatives = {
                    {input, entry, IterationRelation::ZeroIterations},
                    {*back, *loop.backedge, IterationRelation::FinalIteration}};
            }
            bind(symbol, output);
            loop.carried.push_back({symbol, input, header, back, output});
        }
        graph.loops[id] = std::move(loop);
        return infinite && required;
    }

    template <typename Right>
    ComputationId logical(RegionId region, const Expr& expr, ComputationId left,
                          bool isOr, Right right) {
        auto saved = here;
        auto [yes, no] = arms(region, left);
        here = isOr ? no : yes;
        auto rhs = right();
        here = saved;
        auto kind = isOr ? ComputationKind::LogicalOr : ComputationKind::LogicalAnd;
        auto result = node(region, kind, Type::Bool, {left}, &expr);
        graph.nodes[result].alternatives.push_back({rhs, isOr ? no : yes});
        return result;
    }

    ComputationId comparison(const ChainedComparisonExpr& chain, RegionId region,
                             std::size_t i, ComputationId left) {
        auto right = expression(*chain.operands[i + 1], region);
        auto pair = node(region, ComputationKind::Comparison, Type::Bool, {left, right}, &chain);
        graph.nodes[pair].comparison = chain.ops[i];
        if (i + 1 == chain.ops.size()) return pair;
        return logical(region, chain, pair, false,
                       [&] { return comparison(chain, region, i + 1, right); });
    }

    bool statement(const Stmt& stmt, RegionId region) {
        const bool ordinary = graph.regions[region].kind == RegionKind::Ordinary;
        if (auto* block = dynamic_cast<const BlockStmt*>(&stmt)) {
            bool returned = false;
            for (const auto& s : block->statements) {
                if (returned) {
                    // Preserve static contracts without linking dead steps to the live tree.
                    here = control(ControlKind::Unreachable, region);
                    statement(*s, region);
                } else {
                    returned = statement(*s, region);
                }
            }
            return returned;
        } else if (auto* branch = dynamic_cast<const IfStmt*>(&stmt)) {
            return conditional(*branch, region, ordinary);
        } else if (auto* loop = dynamic_cast<const ForCondStmt*>(&stmt)) {
            return iteration(stmt, *loop->body, region, ordinary, loop->condition.get(), nullptr);
        } else if (auto* loop = dynamic_cast<const ForInStmt*>(&stmt)) {
            return iteration(stmt, *loop->body, region, ordinary, nullptr, loop);
        } else if (auto* loop = dynamic_cast<const ForInfiniteStmt*>(&stmt)) {
            return iteration(stmt, *loop->body, region, ordinary, nullptr, nullptr);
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
        } else if (auto* inc = dynamic_cast<const IncDecStmt*>(&stmt)) {
            auto id = sema.incDecTargets.at(inc);
            auto value = node(region, ComputationKind::Unary, Type::I32,
                              {current(id)}, nullptr, inc);
            write(id, value, region, stmt);
        } else if (auto* ret = dynamic_cast<const ReturnStmt*>(&stmt)) {
            std::optional<ComputationId> value;
            if (ret->value) value = expression(*ret->value, region);
            auto& r = graph.regions[region];
            step(StepKind::Return, r.returns.size());
            r.returns.push_back({here, value, ret});
            if (here == r.entry && r.returns.size() == 1) r.result = value;
            else r.result.reset();
            return true;
        } else if (auto* call = dynamic_cast<const CallStmt*>(&stmt)) {
            auto value = expression(*call->call, region);
            if (ordinary) step(StepKind::Eager, value);
        } else if (auto* contract = dynamic_cast<const ContractStmt*>(&stmt)) {
            auto kind = contract->kind == ContractStmtKind::Prove ? ObligationKind::ProveCheck
                      : contract->kind == ContractStmtKind::Assert ? ObligationKind::AssertCheck
                                                                  : ObligationKind::TrustmeCheck;
            auto predicate = expression(*contract->predicate, region);
            obligation({kind, region, contract->predicate.get(), contract, nullptr, predicate});
        } else {
            throw Incomplete{"unsupported statement in demand analysis", stmt.offset};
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
        if (auto* chain = dynamic_cast<const ChainedComparisonExpr*>(&expr)) {
            auto left = expression(*chain->operands.front(), region);
            return comparison(*chain, region, 0, left);
        }
        auto type = sema.exprTypes.at(&expr).base;
        if (dynamic_cast<const IntegerExpr*>(&expr) || dynamic_cast<const BoolExpr*>(&expr))
            return node(region, ComputationKind::Constant, type, {}, &expr);
        if (auto* unary = dynamic_cast<const UnaryExpr*>(&expr))
            return node(region, ComputationKind::Unary, type,
                        {expression(*unary->operand, region)}, &expr);
        if (auto* binary = dynamic_cast<const BinaryExpr*>(&expr)) {
            if (binary->op == BinaryOp::LogicalAnd || binary->op == BinaryOp::LogicalOr) {
                auto left = expression(*binary->left, region);
                return logical(region, expr, left, binary->op == BinaryOp::LogicalOr,
                               [&] { return expression(*binary->right, region); });
            }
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
            std::vector<ComputationId> eager;
            for (const auto& arg : call->args) {
                auto input = expression(*arg, region);
                args.push_back(input);
                if (!code || sema.exprContexts.at(arg.get()) != EvalContext::Normal) continue;
                if (sema.exprTypes.at(arg.get()).kind == ValueKind::Value) {
                    eager.push_back(input);
                } else if (graph.calls.contains(input)) {
                    // Constructing a nested call evaluates its ordinary inputs even
                    // when the enclosing callee never requests the nested result.
                    const auto& prefix = graph.calls.at(input).eagerInputs;
                    eager.insert(eager.end(), prefix.begin(), prefix.end());
                }
            }
            for (const auto& clause : program.functions[target].contracts) {
                if (clause.kind == ContractClauseKind::Requires)
                    obligation({ObligationKind::RequiresCheck, region, clause.predicate.get(),
                                nullptr, call});
            }
            if (!code)
                return node(region, ComputationKind::OrdinaryInput, type, std::move(args), &expr);
            auto id = node(region, ComputationKind::Call, type, {}, &expr);
            graph.calls.emplace(id, CodeCall{target, std::move(args), {}, std::move(eager)});
            return id;
        }
        throw Incomplete{"unsupported computation", expr.offset};
    }
};

class Propagation {
    CodeDemandGraph& graph;

    DemandSet emptySet() const {
        return {std::vector<bool>(graph.nodes.size()), std::vector<bool>(graph.regions.size()),
                std::vector<bool>(graph.obligations.size()), std::vector<bool>(graph.controls.size()),
                std::vector<bool>(graph.loops.size())};
    }

    void classifySteps() {
        // Children and continuations are allocated after their parent. A data-only
        // choice stays dormant until a consumer requests one of its outputs.
        std::vector<bool> effects(graph.controls.size());
        for (auto i = graph.controls.size(); i-- > 0;) {
            auto& block = graph.controls[i];
            for (auto& step : block.steps) {
                switch (step.kind) {
                    case StepKind::Branch:
                        step.requiredOnReach = effects[step.index] || effects[*step.alternative];
                        break;
                    case StepKind::Loop:
                        step.requiredOnReach = !graph.loops[step.index].bypass;
                        break;
                    case StepKind::Check:
                        step.requiredOnReach = needsCheck(graph.obligations[step.index].kind,
                                                          graph.checkTrust);
                        break;
                    default: step.requiredOnReach = true;
                }
                if (step.requiredOnReach) effects[i] = true;
            }
            if (block.next && effects[*block.next]) effects[i] = true;
        }
    }

    using Work = std::vector<ComputationId>;

    void requireLoop(LoopId id, DemandSet& set, Work& work) {
        if (set.loops[id]) return;
        set.loops[id] = true;
        const auto& loop = graph.loops[id];
        if (loop.start) work.push_back(*loop.start);
        if (loop.end) work.push_back(*loop.end);
        if (loop.condition) work.push_back(*loop.condition);
        requireControl(loop.entry, set, work);
    }

    void requireControl(ControlId id, DemandSet& set, Work& work) {
        if (set.controls[id]) return;
        set.controls[id] = true;
        const auto& control = graph.controls[id];
        if (control.condition) work.push_back(*control.condition);
        if (control.loop) requireLoop(*control.loop, set, work);
        if (control.parent) requireControl(*control.parent, set, work);
    }

    void roots(ControlId id, DemandSet& set, Work& work) {
        const auto& block = graph.controls[id];
        for (const auto& step : block.steps) {
            if (!step.requiredOnReach) continue;
            requireControl(id, set, work);
            switch (step.kind) {
                case StepKind::Eager: work.push_back(step.index); break;
                case StepKind::Return: {
                    const auto& path = graph.regions[block.region].returns[step.index];
                    if (path.value) work.push_back(*path.value);
                    break;
                }
                case StepKind::Check:
                    set.runtimeObligations[step.index] = true;
                    work.push_back(*graph.obligations[step.index].predicateNode);
                    break;
                case StepKind::Branch:
                    requireControl(step.index, set, work);
                    requireControl(*step.alternative, set, work);
                    roots(step.index, set, work);
                    roots(*step.alternative, set, work);
                    break;
                case StepKind::Loop: {
                    requireLoop(step.index, set, work);
                    const auto& loop = graph.loops[step.index];
                    roots(loop.test, set, work);
                    roots(loop.body, set, work);
                    break;
                }
            }
        }
        if (block.next) roots(*block.next, set, work);
    }

    void activate(RegionId id, DemandSet& set, Work& work) {
        if (set.regions[id]) return;
        set.regions[id] = true;
        const auto& region = graph.regions[id];
        if (region.kind == RegionKind::DeferredInitializer) work.push_back(*region.result);
        roots(region.entry, set, work);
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
            requireControl(node.control, set, work);
            if (node.loop) requireLoop(*node.loop, set, work);
            for (const auto& edge : node.alternatives) {
                requireControl(edge.control, set, work);
                work.push_back(edge.value);
            }
            work.insert(work.end(), node.inputs.begin(), node.inputs.end());
            if (node.nestedRegion) activate(*node.nestedRegion, set, work);
            if (node.kind != ComputationKind::Call) continue;

            const auto& call = graph.calls.at(id);
            work.insert(work.end(), call.eagerInputs.begin(), call.eagerInputs.end());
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
    explicit Propagation(CodeDemandGraph& g) : graph(g) {}

    void run() {
        classifySteps();
        for (auto& [id, call] : graph.calls) {
            const auto& fn = graph.functions.at(call.calleeIndex);
            for (auto ob : graph.regions[fn.region].obligations)
                if (graph.obligations[ob].kind == ObligationKind::EnsuresCheck)
                    call.postconditions.push_back(ob);
            for (std::size_t i = 0; i < fn.parameters.size(); ++i)
                call.actualForParameter.emplace(fn.parameters[i], call.arguments.at(i));
        }
        graph.ifRequested = emptySet();
        graph.demanded = emptySet();
        for (auto& [index, fn] : graph.functions) summarize(fn);
        for (ComputationId id = 0; id < graph.nodes.size(); ++id) {
            auto& node = graph.nodes[id];
            auto region = node.nestedRegion;
            if (node.kind == ComputationKind::Call)
                region = graph.functions.at(graph.calls.at(id).calleeIndex).region;
            if (!region) continue;
            for (auto ob : graph.regions[*region].obligations) {
                if (graph.ifRequested.runtimeObligations[ob])
                    node.requiredObligations.push_back(ob);
            }
        }
        for (const auto& [index, fn] : graph.functions) {
            if (graph.regions[fn.region].kind == RegionKind::Ordinary)
                trace(fn.region, graph.demanded, false);
        }
    }
};

}  // namespace

static CodeDemandResult analyze(const ParseResult& parsed, const SemaResult& sema,
                                   const FactAnalysisResult& facts, CodeDemandOptions options) {
    if (!parsed.ok())
        return {CodeDemandStatus::Error, {}, parsed.error->message, parsed.error->offset};
    if (!sema.ok())
        return {CodeDemandStatus::Error, {}, sema.errors.front().message, sema.errors.front().offset};
    for (const auto& diag : facts.diagnostics) {
        if (diag.kind == FactDiagnosticKind::Error)
            return {CodeDemandStatus::Error, {}, diag.message, diag.offset, CodeVerification::Failed};
    }
    for (const auto& ob : facts.obligations) {
        if (ob.status == ObligationStatus::Failed)
            return {CodeDemandStatus::Error, {}, "failed verification obligation", ob.offset, CodeVerification::Failed};
    }
    try {
        CodeDemandGraph graph;
        graph.checkTrust = options.checkTrust;
        Builder(parsed.program, sema, graph).build();
        Propagation(graph).run();
        return {CodeDemandStatus::Complete, std::move(graph), {}};
    } catch (const Incomplete& issue) {
        return {CodeDemandStatus::Incomplete, {}, issue.reason, issue.offset};
    }
}

CodeDemandResult buildCodeDemandStructure(const ParseResult& parsed, const SemaResult& sema,
                                          CodeDemandOptions options) {
    return analyze(parsed, sema, {}, options);
}

static bool attachEvidence(CodeDemandGraph& graph, const Program& program,
                           const FactAnalysisResult& facts) {
    if (!facts.analyzedFunctions || facts.analyzedFunctions != program.functions.data() ||
        facts.analyzedFunctionCount != program.functions.size()) return false;

    for (auto& node : graph.nodes) {
        if (auto it = facts.exprSafety.find(node.expr); it != facts.exprSafety.end())
            node.localSafety = it->second;
        else if (auto it = facts.stmtSafety.find(node.stmt);
                 node.kind != ComputationKind::Binding && it != facts.stmtSafety.end())
            node.localSafety = it->second;
    }
    std::unordered_multimap<const Expr*, const VerificationObligation*> evidence;
    for (const auto& ob : facts.obligations) evidence.emplace(ob.predicate, &ob);
    bool complete = facts.recordedObligations == facts.obligations.size();
    for (auto& ob : graph.obligations) {
        const auto& region = graph.regions[ob.region];
        const auto* fn = region.function;
        // A requires declaration is an entry assumption. Each call has its own check.
        if (ob.kind == ObligationKind::RequiresCheck && !ob.call) continue;
        auto match = [&](ControlId control, std::size_t offset,
                         std::optional<ComputationId> computation) {
            auto [first, end] = evidence.equal_range(ob.predicate);
            for (; first != end; ++first) {
                const auto& fact = *first->second;
                if (fact.kind != ob.kind || fact.stmt != ob.statement || fact.call != ob.call ||
                    fact.fn != fn || fact.offset != offset) continue;
                const bool valid = ob.kind == ObligationKind::TrustmeCheck
                    ? fact.status == ObligationStatus::TrustUnchecked
                    : ob.kind == ObligationKind::AssertCheck
                        ? fact.status == ObligationStatus::RuntimeRequired ||
                          fact.status == ObligationStatus::AlwaysFails ||
                          fact.status == ObligationStatus::Proven
                        : fact.status == ObligationStatus::Proven;
                if (!valid || (fact.status == ObligationStatus::Proven &&
                               (fact.dependencyOrigins & FactOrigin::Conditional))) break;
                ob.sites.push_back({control, offset, computation, fact.dependencyOrigins});
                ob.reportedStatus = fact.status;
                return true;
            }
            return false;
        };
        if (ob.kind == ObligationKind::EnsuresCheck) {
            bool covered = facts.normalFallthrough.contains(fn) &&
                           facts.ensuresVerified.contains(fn) && facts.ensuresVerified.at(fn);
            for (const auto& path : region.returns) {
                auto it = facts.stmtReachable.find(path.statement);
                if (it == facts.stmtReachable.end()) covered = false;
                else if (it->second)
                    covered &= match(path.control, path.statement->offset, path.value);
            }
            if (facts.normalFallthrough.contains(fn) && facts.normalFallthrough.at(fn)) {
                auto exit = region.entry;
                while (graph.controls[exit].next) exit = *graph.controls[exit].next;
                covered &= match(exit, fn->offset, {});
            }
            if (!covered) ob.reportedStatus.reset();
            complete &= covered;
        } else if (ob.call) {
            if (facts.unreachableCalls.contains(ob.call)) continue;
            complete &= match(ob.control, ob.call->offset, graph.expressions.at(ob.call));
        } else {
            auto it = facts.stmtReachable.find(ob.statement);
            if (it == facts.stmtReachable.end()) complete = false;
            else if (it->second)
                complete &= match(ob.control, ob.statement->offset, ob.predicateNode);
        }
    }
    return complete;
}

CodeDemandResult analyzeCodeDemand(const ParseResult& parsed, const SemaResult& sema,
                                   const FactAnalysisResult& facts, CodeDemandOptions options) {
    auto result = analyze(parsed, sema, facts, options);
    if (result.graph) {
        result.verification = attachEvidence(*result.graph, parsed.program, facts)
                                  ? CodeVerification::Verified : CodeVerification::Pending;
        const auto& g = *result.graph;
        result.lowering = CodeLowering::Supported;
        for (LoopId i = 0; i < g.loops.size(); ++i) {
            const auto& loop = g.loops[i];
            if (g.demanded.loops[i] &&
                g.regions[g.controls[loop.entry].region].kind != RegionKind::Ordinary) {
                result.lowering = CodeLowering::Unsupported;
                result.diagnostic = "lowering a demanded Code loop is not supported yet";
                result.offset = loop.statement->offset;
                break;
            }
        }
    }
    return result;
}

}  // namespace yurion
