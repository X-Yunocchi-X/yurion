#include "code_demand.hpp"

namespace yurion {
namespace {

using K = ComputationKind;

// A plan is a sufficient scheduling proof for a small family of graphs.
// Potential demand alone never authorizes evaluating an update.
struct Planner {
    CodeDemandGraph& g;

    ComputationId source(ComputationId v) const {
        while (g.nodes[v].kind == K::Binding) v = g.nodes[v].inputs.front();
        return v;
    }

    bool first(ComputationId v, ComputationId target) const {
        for (;;) {
            if (v == target) return true;
            const auto& n = g.nodes[v];
            if (n.inputs.empty()) return false;
            v = n.inputs.front();
        }
    }

    bool depends(ComputationId root, ComputationId target, bool potential = false) const {
        std::vector<ComputationId> work{root};
        std::vector<bool> seen(g.nodes.size());
        while (!work.empty()) {
            auto v = work.back();
            work.pop_back();
            if (v == target) return true;
            if (seen[v]) continue;
            seen[v] = true;
            const auto& n = g.nodes[v];
            if (n.kind == K::LoopHeader) continue;
            if (potential) {
                if (n.nestedRegion) return true;
                if (n.selector) work.push_back(*n.selector);
                for (const auto& edge : n.alternatives) work.push_back(edge.value);
                if (auto it = g.calls.find(v); it != g.calls.end())
                    for (auto arg : it->second.arguments) work.push_back(arg);
            }
            const auto& inputs = g.nodes[v].inputs;
            work.insert(work.end(), inputs.begin(), inputs.end());
        }
        return false;
    }

    bool simple(ComputationId id, const LoopRecord& l) const {
        auto v = source(id);
        return v == l.index || g.nodes[v].kind == K::Constant;
    }

    bool fold(ComputationId id, ComputationId header, const LoopRecord& l) const {
        if (first(id, header)) return true;
        const auto& n = g.nodes[source(id)];
        if (n.kind == K::LoopExit) {
            const auto& child = g.loops[*n.loop];
            const auto& p = child.plan;
            return p.schedule == LoopSchedule::Fold && p.history.size() == 1 &&
                   !p.resetIndex && child.carried[p.history.front()].entry == header &&
                   simple(*child.start, l) && simple(*child.end, l);
        }
        if (n.kind != K::Merge) return false;
        const auto& test = g.nodes[*n.selector];
        auto* bin = dynamic_cast<const BinaryExpr*>(test.expr);
        // Only total comparisons can move ahead of earlier iterations.
        return bin && bin->op >= BinaryOp::Lt && bin->op <= BinaryOp::Ne &&
               simple(test.inputs[0], l) && simple(test.inputs[1], l) &&
               first(n.alternatives[0].value, header) && first(n.alternatives[1].value, header);
    }

    bool reset(LoopRecord& l, ComputationId v, ComputationId header) const {
        const auto& n = g.nodes[v];
        if (n.kind != K::Merge) return false;
        const auto& test = g.nodes[*n.selector];
        auto* bin = dynamic_cast<const BinaryExpr*>(test.expr);
        if (!bin || bin->op != BinaryOp::Eq || test.inputs[0] != l.index ||
            g.nodes[test.inputs[1]].kind != K::Constant) return false;
        auto replacement = n.alternatives[0].value;
        auto update = n.alternatives[1].value;
        if (!simple(replacement, l) || !first(update, header)) return false;
        l.plan.resetIndex = test.inputs[1];
        l.plan.resetValue = replacement;
        l.plan.update = update;
        return true;
    }

    bool range(LoopRecord& l) const {
        auto& p = l.plan;
        for (;;) {
            const auto& c = l.carried[p.history.back()];
            const auto& edge = g.nodes[c.header].alternatives.at(1);
            if (edge.relation != IterationRelation::PreviousIteration) return false;
            auto v = source(edge.value);
            if (v != c.header && g.nodes[v].kind == K::LoopHeader &&
                g.nodes[v].loop == g.nodes[c.header].loop) {
                std::size_t i = 0;
                while (i < l.carried.size() && l.carried[i].header != v) ++i;
                if (i == l.carried.size() || p.history.size() >= 128) return false;
                for (auto prior : p.history) if (prior == i) return false;
                p.history.push_back(i);
                continue;
            }
            // Every earlier link is a plain copy. The terminal value may
            // depend on itself, but no other carried chain.
            for (const auto& other : l.carried)
                if (other.header != c.header && depends(v, other.header, true)) return false;
            p.update = edge.value;
            if (!depends(v, c.header, true)) {
                p.schedule = LoopSchedule::Select;
                return true;
            }
            p.schedule = LoopSchedule::Fold;
            return fold(v, c.header, l) || reset(l, v, c.header);
        }
    }

    bool plan(LoopRecord& l) const {
        auto& p = l.plan;
        p.schedule = LoopSchedule::Control;
        for (std::size_t i = 0; i < l.carried.size(); ++i)
            if (g.demanded.nodes[l.carried[i].output]) p.history.push_back(i);
        if (p.history.size() > 1) return false;
        if (!p.history.empty()) {
            auto output = l.carried[p.history.front()].output;
            // A nested fold must feed the enclosing fold directly.
            const auto& entry = g.controls[l.entry];
            if (entry.kind == ControlKind::LoopBody) {
                const auto& outer = g.loops[*entry.loop];
                bool feeds = false;
                for (const auto& c : outer.carried)
                    feeds |= g.demanded.nodes[c.output] && *c.backedge == output;
                if (!feeds || !l.index || !outer.index || !outer.bypass) return false;
            } else {
                if (!entry.next) return false;
                const auto& next = g.controls[*entry.next];
                bool required = false;
                for (const auto& s : next.steps) {
                    if (!s.requiredOnReach) continue;
                    if (s.kind == StepKind::Return) {
                        auto root = *g.regions[next.region].returns[s.index].value;
                        required = l.index ? first(root, output) : depends(root, output);
                    }
                    if (l.index || s.kind != StepKind::Check) break;
                }
                if (!required) return false;
            }
            if (l.index) return l.bypass && range(l);
            if (l.bypass && l.condition && (g.nodes[*l.condition].kind == K::Constant ||
                                            g.nodes[*l.condition].kind == K::Parameter))
                return true;
        }

        // The only forward data update in a control loop is the first
        // operand of the next test. No latch runs after an early return.
        for (const auto& c : l.carried) {
            if (!g.demanded.nodes[c.header]) continue;
            if (!l.condition || !first(*l.condition, c.header)) return false;
            if (!p.history.empty() && l.carried[p.history.front()].header != c.header)
                return false;
            p.testHeader = c.header;
        }
        return true;
    }
};

}  // namespace

void planCodeLoops(CodeDemandResult& result) {
    auto& g = *result.graph;
    Planner planner{g};
    for (auto i = g.loops.size(); i-- > 0;) {
        auto& l = g.loops[i];
        if (!g.demanded.loops[i] ||
            g.regions[g.controls[l.entry].region].kind == RegionKind::Ordinary) continue;
        if (!planner.plan(l)) {
            result.diagnostic = "unsupported Code loop demand or iteration dependencies";
            result.offset = l.statement->offset;
            return;
        }
    }
    result.lowering = CodeLowering::Supported;
}

}  // namespace yurion
