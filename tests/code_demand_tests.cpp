#include "code_demand.hpp"

#include <algorithm>
#include <compare>
#include <functional>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>

namespace {

using namespace yurion;

#define CHECK(condition) do { if (!(condition)) throw std::runtime_error( \
    "line " + std::to_string(__LINE__) + ": " #condition); } while (false)

struct Pipeline {
    std::string source;
    ParseResult parsed;
    SemaResult sema;
    FactAnalysisResult facts;

    explicit Pipeline(std::string text)
        : source(std::move(text)), parsed(parse(lex(source))), sema(analyze(parsed)),
          facts(analyzeFacts(parsed, sema)) {}

    CodeDemandGraph complete(bool checkTrust = false) const {
        auto result = analyzeCodeDemand(parsed, sema, facts, {checkTrust});
        if (result.status != CodeDemandStatus::Complete || !result.graph)
            throw std::runtime_error(result.diagnostic + " in " + source);
        return std::move(*result.graph);
    }

    SymbolId symbol(std::string_view name) const {
        for (const auto& sym : sema.symbols) {
            if (sym.name == name) return sym.id;
        }
        throw std::runtime_error("missing symbol");
    }
};

void testVersions() {
    Pipeline p(R"(
        code func f(x: i32) i32 {
            let unused = 2147483647 + 1;
            let div = 1 / 0;
            var v = 2147483647 + 1;
            v = x;
            let snapshot = v;
            v = 1 / 0;
            v = x + 2;
            v += 3;
            v++;
            v--;
            let next = -snapshot;
            return (next + v) * 0;
        }
        func entry() i32 { return f(1); }
    )");
    auto g = p.complete();
    const auto& d = g.demanded.nodes;
    for (auto name : {"unused", "div"}) {
        auto id = g.versions.at(p.symbol(name)).front();
        CHECK(!d[id] && !d[g.nodes[id].inputs.at(0)]);
    }
    const auto& v = g.versions.at(p.symbol("v"));
    CHECK(v.size() == 7);
    CHECK(!d[v[0]] && d[v[1]] && !d[v[2]]);
    CHECK(!d[g.nodes[v[0]].inputs.at(0)] && !d[g.nodes[v[2]].inputs.at(0)]);
    auto snap = g.versions.at(p.symbol("snapshot")).front();
    CHECK(g.nodes[snap].inputs.at(0) == v[1]);
    CHECK(d[snap] && d[g.versions.at(p.symbol("next")).front()]);
    for (std::size_t i = 4; i < v.size(); ++i) {
        auto op = g.nodes[v[i]].inputs.at(0);
        CHECK(d[v[i]] && d[op] && d[v[i - 1]]);
        CHECK(g.nodes[op].inputs.at(0) == v[i - 1]);
    }
    CHECK(g.functions.at(0).mayDemandParameter.at(0));
}

void testEvaluationBoundaries() {
    const std::string first = "code func first(a: i32, b: i32) i32 { return a; } ";
    auto check = [&](const std::string& body, bool eager) {
        Pipeline p(first + body + " export func entry() i32 { return f(2147483647); }");
        auto g = p.complete();
        CHECK(g.functions.at(0).mayDemandParameter == std::vector<bool>({true, false}));
        int adds = 0;
        for (auto [expr, id] : g.expressions) {
            if (auto* b = dynamic_cast<const BinaryExpr*>(expr); b && b->op == BinaryOp::Add) {
                ++adds;
                CHECK(g.demanded.nodes[id] == eager);
                CHECK((p.sema.exprContexts.at(expr) == EvalContext::Normal) == eager);
            }
        }
        CHECK(adds == 1);
    };
    check("func f(x: i32) i32 { return first(10, x + 1); }", true);
    check("func f(x: i32) i32 { let value = x + 1; return first(10, value); }", true);
    check("func f(x: i32) i32 { code let task = first(10, x + 1); return task; }", false);
    check("code func f(x: i32) i32 { return first(10, x + 1); }", false);

    Pipeline existing(first + R"(
        func f(x: i32) i32 {
            code let lazy = x + 1;
            let saved = x + 2;
            code let other = first(10, saved);
            return first(other, lazy);
        }
    )");
    auto g = existing.complete();
    CHECK(!g.demanded.nodes[g.versions.at(existing.symbol("lazy")).front()]);
    CHECK(g.demanded.nodes[g.versions.at(existing.symbol("saved")).front()]);
    CHECK(g.demanded.nodes[g.versions.at(existing.symbol("other")).front()]);

    Pipeline ordinary(first + R"(
        func eager(x: i32) i32 { return x + 1; }
        func host(x: i32) void {
            let ignored = first(10, eager(x));
            code let delayed = 1 / 0;
            return;
        }
    )");
    auto inputs = ordinary.complete();
    CHECK(!inputs.functions.contains(1));
    auto call = inputs.calls.begin()->second;
    CHECK(inputs.nodes[call.arguments[1]].kind == ComputationKind::OrdinaryInput);
    CHECK(inputs.demanded.nodes[call.arguments[1]]);
    CHECK(!inputs.demanded.nodes[inputs.versions.at(ordinary.symbol("delayed")).front()]);
}

void testCalls() {
    Pipeline p(R"(
        code func outer(x: i32, y: i32) i32 {
            let dead = first(y, x);
            return x -> first(y) -> twice();
        }
        code func twice(n: i32) i32 { return n + n; }
        code func first(a: i32, b: i32) i32 { return a; }
        code func dormant(z: i32) i32 { return twice(z); }
        func entry() i32 { return outer(3, code { assert false; return 0; }); }
    )");
    auto g = p.complete();
    CHECK(g.functions.at(0).mayDemandParameter == std::vector<bool>({true, false}));
    CHECK(!g.demanded.nodes[g.versions.at(p.symbol("dead")).front()]);
    CHECK(!g.demanded.nodes[g.functions.at(0).parameters[1]]);
    CHECK(g.ifRequested.regions[g.functions.at(3).region]);
    CHECK(!g.demanded.regions[g.functions.at(3).region]);
    CHECK(g.demanded.regions[g.functions.at(1).region]);
    CHECK(g.obligations.size() == 1 && !g.demanded.runtimeObligations[0]);
    int used = 0, ignored = 0;
    for (const auto& [id, call] : g.calls) {
        if (call.calleeIndex != 2) continue;
        CHECK(g.nodes[id].inputs.empty());
        if (g.demanded.nodes[id]) ++used;
        else ++ignored;
    }
    CHECK(used == 1 && ignored == 1);

    Pipeline shared(R"(
        code func first(a: i32, b: i32) i32 { return a; }
        code func pair(x: i32, y: i32, z: i32) i32 {
            const zero = 0;
            var t = x;
            t = t + 1;
            return first(t, y) * zero + first(z, t);
        }
        func entry() i32 { return pair(1, 2, 3); }
    )");
    auto pairs = shared.complete();
    CHECK(pairs.functions.at(1).mayDemandParameter == std::vector<bool>({true, false, true}));
    const auto& t = pairs.versions.at(shared.symbol("t"));
    auto add = pairs.nodes[t.at(1)].inputs.at(0);
    CHECK(pairs.nodes[add].inputs.at(0) == t.at(0));
    CHECK(pairs.demanded.nodes[add]);
    CHECK(pairs.demanded.nodes[pairs.versions.at(shared.symbol("zero")).front()]);
}

void testRegionsAndChecks() {
    Pipeline p(R"(
        code func checked(x: i32, y: i32, z: i32) i32 {
            code let unused = { assert z > 0; return z; };
            code let outer = {
                let nested = code { assert x > 0; return 9; };
                trustme y > 0;
                return nested;
            };
            return outer;
        }
        func entry() i32 { code let arg = 1 + 1; return checked(1, arg, 3); }
    )");
    for (bool trust : {false, true}) {
        auto g = p.complete(trust);
        CHECK(g.functions.at(0).mayDemandParameter == std::vector<bool>({true, trust, false}));
        CHECK(g.obligations.size() == 3);
        CHECK(!g.demanded.regions[g.obligations[0].region]);
        CHECK(!g.demanded.runtimeObligations[0] && g.demanded.runtimeObligations[1]);
        CHECK(g.demanded.runtimeObligations[2] == trust);
        CHECK(g.demanded.nodes[g.versions.at(p.symbol("arg")).front()] == trust);
        CHECK(g.regions[g.obligations[1].region].parent == g.obligations[2].region);
        for (const auto& node : g.nodes) {
            if (node.nestedRegion == g.obligations[1].region)
                CHECK(node.requiredObligations == std::vector<ObligationId>{1});
        }
    }
    Pipeline snapshot(R"(
        code func f(x: i32) i32 {
            var v = x;
            assert v > 0;
            v = 0;
            return 10;
        }
        func entry() i32 { return f(1); }
    )");
    auto g = snapshot.complete();
    const auto& versions = g.versions.at(snapshot.symbol("v"));
    CHECK(g.demanded.nodes[versions[0]] && !g.demanded.nodes[versions[1]]);
    auto predicate = *g.obligations.front().predicateNode;
    CHECK(g.nodes[predicate].inputs.front() == versions[0]);
    CHECK(g.nodes[*g.regions[g.functions.at(1).region].result].requiredObligations.size() == 1);
}

void testStaticAndMissingEvidence() {
    Pipeline p(R"(
        code func f(x: i32) i32 requires x >= 0 ensures result == 10 {
            let a = x;
            prove a >= 0;
            return 10;
        }
        func entry() i32 { code let arg = 2 + 1; return f(arg); }
    )");
    auto g = p.complete();
    CHECK(!g.functions.at(0).mayDemandParameter.front());
    CHECK(!g.demanded.nodes[g.versions.at(p.symbol("arg")).front()]);
    CHECK(g.obligations.size() == 4);
    for (ObligationId i = 0; i < g.obligations.size(); ++i) {
        const auto& ob = g.obligations[i];
        CHECK(!g.demanded.runtimeObligations[i]);
        if (ob.predicateNode) CHECK(!g.demanded.nodes[*ob.predicateNode]);
        if (ob.kind != ObligationKind::RequiresCheck || ob.call)
            CHECK(ob.reportedStatus == ObligationStatus::Proven);
    }
    p.facts.obligations.clear();
    auto unknown = p.complete();
    for (const auto& ob : unknown.obligations) CHECK(!ob.reportedStatus);

    Pipeline q("code func f(x: i32) i32 { assert x > 0; return x + 1; } "
               "func entry() i32 { return f(1); }");
    q.facts.exprSafety.clear();
    q.facts.obligations.clear();
    auto conservative = q.complete();
    CHECK(conservative.demanded.runtimeObligations.at(0));
    CHECK(conservative.demanded.nodes[*conservative.regions[0].result]);

    Pipeline staticOnly("func host() i32 { code let value = 3; prove value > 0; return 7; }");
    auto stat = staticOnly.complete();
    CHECK(!stat.demanded.nodes[stat.versions.at(staticOnly.symbol("value")).front()]);
    CHECK(!stat.demanded.runtimeObligations.at(0));

    Pipeline proven("code func f() i32 { assert true; return 1; } func g() i32 { return f(); }");
    auto retained = proven.complete();
    CHECK(retained.obligations.front().reportedStatus == ObligationStatus::Proven);
    CHECK(retained.demanded.runtimeObligations.front());
    proven.facts.obligations.front().status = ObligationStatus::Failed;
    CHECK(analyzeCodeDemand(proven.parsed, proven.sema, proven.facts).status ==
          CodeDemandStatus::Error);
}

// Finite path oracle. Fixtures supply branch outcomes and trip counts only.
// All node, call, loop and obligation identities come from the demand graph.
struct Frame {
    std::optional<ComputationId> call;
    std::optional<LoopId> loop;
    std::size_t iteration = 0;
    auto operator<=>(const Frame&) const = default;
};

using Path = std::vector<Frame>;

struct Selection {
    const CodeDemandGraph& g;
    std::function<bool(ComputationId, const Path&)> outcome;
    std::function<std::size_t(LoopId, const Path&)> trips;
    std::set<std::pair<ComputationId, Path>> visited;
    std::set<std::pair<LoopId, Path>> entered;
    std::set<std::pair<LoopId, Path>> selectedLoops;
    std::vector<std::pair<ObligationId, Path>> checks;
    std::vector<const ReturnStmt*> returned;
    bool noExit = false;
    std::optional<ComputationId> fails;
    bool failed = false;

    int count(ComputationId id) const {
        return static_cast<int>(std::count_if(visited.begin(), visited.end(),
            [id](const auto& item) { return item.first == id; }));
    }

    RegionId target(ComputationId id) const {
        if (g.nodes[id].nestedRegion) return *g.nodes[id].nestedRegion;
        return g.functions.at(g.calls.at(id).calleeIndex).region;
    }

    // Outside definitions keep their original instance even when consumed in a child.
    Path definition(const ComputationNode& node, Path path) const {
        auto control = node.control;
        while (!g.controls[control].loop && g.controls[control].parent)
            control = *g.controls[control].parent;
        auto owner = g.controls[control].loop;
        while (!path.empty()) {
            const auto& top = path.back();
            if (top.loop && top.loop == owner) break;
            if (top.call && !owner && target(*top.call) == node.region) break;
            path.pop_back();
        }
        if (owner) CHECK(!path.empty() && path.back().loop == owner);
        return path;
    }

    bool selected(ControlId id, const Path& path) {
        while (!g.controls[id].condition) {
            CHECK(g.controls[id].parent);
            id = *g.controls[id].parent;
        }
        const auto& c = g.controls[id];
        visit(*c.condition, path);
        return !noExit && !failed &&
               outcome(*c.condition, path) == (c.kind == ControlKind::TrueArm);
    }

    bool flow(ControlId id, const Path& path) {
        const auto& block = g.controls[id];
        for (const auto& step : block.steps) {
            if (!step.requiredOnReach &&
                !(step.kind == StepKind::Loop && selectedLoops.contains({step.index, path})))
                continue;
            switch (step.kind) {
                case StepKind::Eager: visit(step.index, path); break;
                case StepKind::Check:
                    visit(*g.obligations[step.index].predicateNode, path);
                    if (!noExit && !failed) checks.emplace_back(step.index, path);
                    break;
                case StepKind::Return: {
                    auto v = g.regions[block.region].returns[step.index].value;
                    if (v) visit(*v, path);
                    if (!noExit && !failed)
                        returned.push_back(g.regions[block.region].returns[step.index].statement);
                    return true;
                }
                case StepKind::Branch: {
                    auto arm = selected(step.index, path) ? step.index : *step.alternative;
                    if (noExit || failed || flow(arm, path)) return true;
                    break;
                }
                case StepKind::Loop:
                    if (iterate(step.index, path)) return true;
                    break;
            }
            if (noExit || failed) return true;
        }
        return block.next && flow(*block.next, path);
    }

    bool iterate(LoopId id, const Path& outer) {
        if (!entered.emplace(id, outer).second) return false;
        const auto& loop = g.loops[id];
        if (loop.start) visit(*loop.start, outer);
        if (loop.end) visit(*loop.end, outer);
        auto n = trips(id, outer);
        for (std::size_t k = 0; k <= n && !noExit && !failed; ++k) {
            Path path = outer;
            path.push_back({{}, id, k});
            if (loop.condition) {
                flow(loop.test, path);
                visit(*loop.condition, path);
            }
            if (k == n || failed || noExit) break;
            if (flow(loop.body, path)) return true;
            CHECK(loop.backedge);
        }
        if (!loop.normalExit && !failed) noExit = true;
        return noExit || failed;
    }

    void visit(ComputationId id, Path path) {
        const auto& n = g.nodes.at(id);
        path = definition(n, std::move(path));
        if (noExit || failed || !visited.emplace(id, path).second) return;
        if (n.kind == ComputationKind::Parameter && !path.empty()) {
            const auto& call = g.calls.at(*path.back().call);
            path.pop_back();
            visit(call.actualForParameter.at(id), path);
            return;
        }
        if (n.kind == ComputationKind::Call || n.nestedRegion) {
            path.push_back({id, {}});
            const auto& region = g.regions[target(id)];
            if (region.kind == RegionKind::DeferredInitializer) visit(*region.result, path);
            else flow(region.entry, path);
            return;
        }
        for (auto input : n.inputs) visit(input, path);
        if (failed || noExit) return;
        if (id == fails) {
            failed = true;
            return;
        }
        if (n.kind == ComputationKind::LoopExit && iterate(*n.loop, path)) return;
        for (const auto& edge : n.alternatives) {
            Path source = path;
            switch (edge.relation) {
                case IterationRelation::Same:
                    if (!selected(edge.control, path)) continue;
                    break;
                case IterationRelation::InitialEntry:
                    if (source.back().iteration != 0) continue;
                    source.pop_back();
                    break;
                case IterationRelation::PreviousIteration:
                    if (source.back().iteration == 0) continue;
                    --source.back().iteration;
                    break;
                case IterationRelation::ZeroIterations:
                    if (trips(*n.loop, path) != 0) continue;
                    break;
                case IterationRelation::FinalIteration: {
                    auto count = trips(*n.loop, path);
                    if (!count) continue;
                    source.push_back({{}, n.loop, count - 1});
                    break;
                }
            }
            visit(edge.value, source);
            break;
        }
    }

    void run(std::size_t function = 0) {
        auto start = g.regions[g.functions.at(function).region].entry;
        flow(start, {});
        // Replay selected loops at their original positions, including a demanded
        // non-returning loop whose output is first referenced by a later return.
        selectedLoops = std::move(entered);
        entered.clear();
        visited.clear();
        checks.clear();
        returned.clear();
        noExit = failed = false;
        flow(start, {});
    }
};

ComputationId op(const CodeDemandGraph& g, BinaryOp kind) {
    for (auto [expr, id] : g.expressions) {
        if (auto* b = dynamic_cast<const BinaryExpr*>(expr); b && b->op == kind) return id;
    }
    throw std::runtime_error("missing operation");
}

void testConditionalVersions() {
    Pipeline p(R"(
        code func f(x: i32, flag: bool) i32 {
            var a = x + 1;
            if flag { a = 10; }
            if 1 / x > 0 { let unused = x; }
            return a;
        }
    )");
    auto g = p.complete();
    const auto& versions = g.versions.at(p.symbol("a"));
    CHECK(versions.size() == 3);
    const auto& merge = g.nodes[versions.back()];
    CHECK(merge.kind == ComputationKind::Merge && merge.alternatives.size() == 2);
    CHECK(merge.alternatives[0].value == versions[1] && merge.alternatives[1].value == versions[0]);
    CHECK(!g.ifRequested.nodes[op(g, BinaryOp::Div)]);
    CHECK(g.ifRequested.nodes[op(g, BinaryOp::Add)]);
    for (bool flag : {false, true}) {
        Selection s{g, [flag](auto, const Path&) { return flag; }};
        s.fails = op(g, BinaryOp::Add);
        s.run();
        CHECK(s.failed == !flag && !s.noExit);
        CHECK(s.count(op(g, BinaryOp::Add)) == !flag);
        CHECK(s.count(versions[1]) == int(flag) && !s.count(op(g, BinaryOp::Div)));
    }

    Pipeline multi(R"(
        code func f(x: i32, p: bool, q: bool) i32 {
            var v = 100 / x;
            if p { v = 1; if q { return v; } }
            else if q { return 2; } else { v = 3; }
            return v;
        }
    )");
    auto m = multi.complete();
    CHECK(m.regions[0].returns.size() == 3);
    CHECK(!m.ifRequested.nodes[op(m, BinaryOp::Div)]);
    for (bool p : {false, true}) for (bool q : {false, true}) {
        Selection s{m, [&](auto id, const Path&) {
            return id == m.functions.at(0).parameters[1] ? p : q;
        }};
        s.run();
        CHECK(s.returned.size() == 1);
        auto chosen = q ? (p ? 0 : 1) : 2;
        CHECK(s.returned.front() == m.regions[0].returns[chosen].statement);
    }
}

void testShortCircuit() {
    for (bool isOr : {false, true}) {
        Pipeline p(std::string("code func f(b: bool, x: i32) bool { return b ") +
                   (isOr ? "||" : "&&") + " 1 / x > 0; }");
        auto g = p.complete();
        for (bool b : {false, true}) {
            Selection s{g, [b](auto, const Path&) { return b; }};
            s.run();
            CHECK(s.count(op(g, BinaryOp::Div)) == (b != isOr));
        }
    }
    Pipeline chain("code func id(x: i32) i32 { return x; } "
                   "code func f(x: i32) bool { return 0 < id(x) < 1 / x; }");
    auto g = chain.complete();
    CHECK(g.calls.size() == 1);
    auto middle = g.calls.begin()->first;
    int uses = 0;
    for (const auto& n : g.nodes) {
        if (n.kind == ComputationKind::Comparison)
            uses += static_cast<int>(std::count(n.inputs.begin(), n.inputs.end(), middle));
    }
    CHECK(uses == 2);
    for (bool first : {false, true}) {
        Selection s{g, [first](auto, const Path&) { return first; }};
        s.run(1);
        CHECK(s.count(middle) == 1 && s.count(op(g, BinaryOp::Div)) == int(first));
    }

    Pipeline mixed("code func yes(x: i32) bool { return true; } "
                   "func f(b: bool, x: i32) bool { return b && yes(1 / x); }");
    auto ordinary = mixed.complete();
    for (bool flag : {false, true}) {
        Selection s{ordinary, [flag](auto, const Path&) { return flag; }};
        s.run(1);
        CHECK(s.count(op(ordinary, BinaryOp::Div)) == int(flag));
    }
}

void testCallContexts() {
    Pipeline p(R"(
        code func choose(flag: bool, a: i32, b: i32) i32 {
            if flag { assert a > 0; return a; }
            return b;
        }
        code func wrap(p: bool, v: i32) i32 { return choose(p, v, 10); }
        code func f(x: i32, p: bool, q: bool) i32 {
            return wrap(p, x + 1) - wrap(q, x * 2);
        }
    )");
    auto g = p.complete();
    CHECK(g.functions.at(0).mayDemandParameter == std::vector<bool>({true, true, true}));
    auto root = *g.regions[2].result;
    auto left = g.nodes[root].inputs[0];
    for (bool l : {false, true}) for (bool r : {false, true}) {
        Selection s{g, [&](auto, const Path& path) {
            CHECK(path.size() == 2);
            return path.front().call == left ? l : r;
        }};
        s.run(2);
        CHECK(s.count(op(g, BinaryOp::Add)) == int(l) && s.count(op(g, BinaryOp::Mul)) == int(r));
        CHECK(s.checks.size() == static_cast<std::size_t>(l + r));
        if (l && r) {
            CHECK(s.checks[0].first == s.checks[1].first);
            CHECK(s.checks[0].second != s.checks[1].second);
        }
    }
}

void testLoopVersions() {
    Pipeline p(R"(
        code func f(x: i32) i32 {
            var sum = 0;
            var product = 1;
            for i in 0..100 { sum += x; product *= x; }
            return sum;
        }
    )");
    auto g = p.complete();
    const auto& loop = g.loops.at(0);
    CHECK(loop.carried.size() == 2 && loop.normalExit);
    for (auto v : loop.carried) {
        CHECK(g.ifRequested.nodes[v.output] == (v.symbol == p.symbol("sum")));
        CHECK(g.ifRequested.nodes[*v.backedge] == (v.symbol == p.symbol("sum")));
    }
    Pipeline cross(R"(
        code func f(n: i32) i32 {
            var a = 0; var b = 1; var c = 2;
            for i in 0..n { a = b; b = c; c += 1; }
            return a;
        }
    )");
    auto x = cross.complete();
    for (auto v : x.loops[0].carried) CHECK(x.ifRequested.nodes[*v.backedge]);
    Selection chain{x, {}, [](auto, const Path&) { return 5; }};
    chain.run();
    const auto& c = x.loops[0].carried.at(2);
    CHECK(chain.count(*c.backedge) == 3);

    Pipeline history(R"(
        code func f(n: i32) i32 {
            var x = 2147483647 + 1;
            var result = 0;
            for i in 0..n { result = x; x = 100 / (n - i - 1); }
            return result;
        }
    )");
    auto h = history.complete();
    for (std::size_t n : {0, 1, 3}) {
        Selection s{h, {}, [n](auto, const Path&) { return n; }};
        s.run();
        CHECK(s.count(op(h, BinaryOp::Add)) == (n == 1));
        auto div = op(h, BinaryOp::Div);
        CHECK(s.count(div) == (n == 3));
        if (n == 3) CHECK(s.visited.contains({div, Path{{{}, 0, 1}}}));
    }
    Pipeline overwrite(R"(
        code func f(n: i32) i32 {
            var x = 1 / 0;
            for i in 0..n { if i == 1 { x = 10; } else { x = x + 1; } }
            return x;
        }
    )");
    auto o = overwrite.complete();
    for (std::size_t n : {0, 1, 4}) {
        Selection s{o, [](auto, const Path& path) { return path.back().iteration == 1; },
                    [n](auto, const Path&) { return n; }};
        s.run();
        CHECK(s.count(op(o, BinaryOp::Div)) == (n < 2));
        CHECK(s.count(op(o, BinaryOp::Add)) == (n == 4 ? 2 : n == 1));
    }
    Pipeline firstWrite("code func f(n: i32) i32 { var x = 1 / 0; "
                        "for i in 0..n { x = 10; } return x; }");
    auto b = firstWrite.complete();
    for (std::size_t n : {0, 1, 4}) {
        Selection s{b, {}, [n](auto, const Path&) { return n; }};
        s.fails = op(b, BinaryOp::Div);
        s.run();
        CHECK(s.failed == (n == 0));
        CHECK(s.count(*b.loops[0].carried[0].backedge) == (n ? 1 : 0));
    }
}

void testLoopControl() {
    Pipeline p(R"(
        code func unused() i32 {
            for i in 0..(1 / 0) { let v = i; }
            for {} return 10;
        }
        code func needed() i32 { var x = 0; for { x = 1; } assert true; return x; }
        code func early(flag: bool) i32 {
            for { if flag { return 5; } } return 6;
        }
    )");
    auto g = p.complete();
    CHECK(!g.ifRequested.nodes[op(g, BinaryOp::Div)]);
    CHECK(!g.ifRequested.loops[0] && !g.ifRequested.loops[1]);
    CHECK(g.loops[1].bypass && !g.loops[1].normalExit);
    Selection unused{g};
    unused.run();
    CHECK(unused.entered.empty() && unused.count(*g.regions[0].returns[0].value));
    CHECK(g.ifRequested.loops[2] && !g.loops[2].normalExit);
    Selection needed{g, {}, [](auto, const Path&) { return 2; }};
    needed.run(1);
    CHECK(needed.noExit && needed.checks.empty() && needed.returned.empty());
    for (bool flag : {false, true}) {
        Selection early{g, [flag](auto, const Path&) { return flag; },
                        [](auto, const Path&) { return 2; }};
        early.run(2);
        CHECK(early.noExit != flag);
        CHECK(early.count(*g.regions[2].returns[0].value) == int(flag));
        CHECK(!early.count(*g.regions[2].returns[1].value));
    }

    Pipeline nested(R"(
        code func f(n: i32) i32 {
            var a = 0;
            for i in 0..n {
                for j in 0..i { a = a + j; }
            }
            return a;
        }
    )");
    auto m = nested.complete();
    Selection s{m, {}, [](auto id, const Path& path) -> std::size_t {
        return id == 0 ? 3 : path.back().iteration;
    }};
    s.run();
    auto add = op(m, BinaryOp::Add);
    CHECK(s.count(add) == 3);
    CHECK(s.visited.contains({add, Path{{{}, 0, 2}, {{}, 1, 0}}}));
    CHECK(s.visited.contains({add, Path{{{}, 0, 2}, {{}, 1, 1}}}));
    CHECK(s.visited.contains({add, Path{{{}, 0, 1}, {{}, 1, 0}}}));

    Pipeline cond(R"(
        code func f(n: i32) i32 {
            var i = 0;
            for i < n { i++; }
            for k in 2147483647..=2147483647 { i += 1; }
            return i;
        }
    )");
    auto c = cond.complete();
    CHECK(c.loops[0].kind == LoopKind::Condition && c.loops[1].kind == LoopKind::Inclusive);
    Selection t{c, {}, [](auto id, const Path&) { return id == 0 ? 3 : 1; }};
    t.run();
    CHECK(t.count(*c.loops[0].condition) == 4);
    CHECK(t.count(*c.loops[1].start) == 1 && t.count(*c.loops[1].end) == 1);
    CHECK(t.count(*c.loops[1].carried[0].backedge) == 1);
}

void testControlledObligations() {
    Pipeline p(R"(
        code func f(x: i32, flag: bool) i32 {
            code let unused = { if flag { assert false; } return 4; };
            assert x >= 0;
            for i in 0..3 {
                if i == 1 { assert x >= i; } else { trustme x >= 0; }
            }
            if flag { return 1; }
            assert x < 100;
            return 2;
        }
        code func only(x: i32) i32 {
            for i in 0..2 { trustme x > i; }
            return 3;
        }
    )");
    for (bool trust : {false, true}) {
        auto g = p.complete(trust);
        CHECK(g.ifRequested.loops[0] && g.ifRequested.loops[1] == trust);
        CHECK(!g.ifRequested.runtimeObligations[0]);
        for (bool flag : {false, true}) {
            Selection s{g, [flag](auto, const Path& path) {
                return path.empty() ? flag : path.back().iteration == 1;
            }, [](auto, const Path&) { return 3; }};
            s.run();
            std::vector<ObligationId> ids;
            for (const auto& [id, path] : s.checks) ids.push_back(id);
            std::vector<ObligationId> expected = trust ? std::vector<ObligationId>{1, 3, 2, 3}
                                                       : std::vector<ObligationId>{1, 2};
            if (!flag) expected.push_back(4);
            CHECK(ids == expected);
            if (trust) CHECK(s.checks[1].second != s.checks[3].second);
        }
    }
    Pipeline assumed("code func f(x: i32) i32 { let v = x + 1; "
                     "assert v <= 2147483647; return 0; }");
    auto a = assumed.complete();
    CHECK(a.ifRequested.runtimeObligations[0] && a.ifRequested.nodes[op(a, BinaryOp::Add)]);
    Selection fails{a};
    fails.fails = op(a, BinaryOp::Add);
    fails.run();
    CHECK(fails.failed && fails.checks.empty() && fails.returned.empty());

    Pipeline block(R"(
        code func f(flag: bool, x: i32) i32 {
            code let task = {
                if x > 0 { assert x < 20; return x; }
                return 1;
            };
            if flag { return task; }
            return 0;
        }
    )");
    auto nested = block.complete();
    for (bool use : {false, true}) for (bool positive : {false, true}) {
        Selection path{nested, [&](auto, const Path& p) { return p.empty() ? use : positive; }};
        path.run();
        CHECK(path.checks.size() == (use && positive ? 1u : 0u));
        CHECK(path.count(nested.functions.at(0).parameters[1]) == int(use));
    }

    Pipeline nonreturn(R"(
        code func f() i32 {
            let v = code { var x = 0; for { x = 1; } return x; };
            assert v <= 2147483647;
            return 1;
        }
    )");
    auto stuck = nonreturn.complete();
    Selection noResult{stuck, {}, [](auto, const Path&) { return 1; }};
    noResult.run();
    CHECK(noResult.noExit && noResult.checks.empty() && noResult.returned.empty());
}

void testVerificationBoundary() {
    Pipeline bad("code func f() i32 { prove false; return 1; }");
    auto strict = analyzeCodeDemand(bad.parsed, bad.sema, bad.facts);
    CHECK(strict.verification == CodeVerification::Failed && !strict.graph);
    auto inspect = buildCodeDemandStructure(bad.parsed, bad.sema);
    CHECK(inspect.graph && inspect.verification == CodeVerification::NotChecked);
    CHECK(!inspect.graph->obligations[0].reportedStatus);
    CHECK(inspect.lowering == CodeLowering::Unsupported);
    Pipeline skipped("code func f() i32 { for {} prove false; return 10; }");
    auto missing = buildCodeDemandStructure(skipped.parsed, skipped.sema);
    CHECK(missing.graph && missing.graph->obligations.size() == 1);
    CHECK(!missing.graph->ifRequested.runtimeObligations[0]);
    auto pending = analyzeCodeDemand(skipped.parsed, skipped.sema, skipped.facts);
    CHECK(pending.verification == CodeVerification::Pending && pending.graph);
    CHECK(!pending.graph->obligations.front().reportedStatus);
    Pipeline imprecise("code func f() i32 ensures result == 10 { var x = 0; "
                       "for i in 0..1 { x = 10; } return x; }");
    auto structure = buildCodeDemandStructure(imprecise.parsed, imprecise.sema);
    CHECK(structure.graph && structure.graph->loops.size() == 1);
    CHECK(structure.verification == CodeVerification::NotChecked);
    auto checked = analyzeCodeDemand(imprecise.parsed, imprecise.sema, imprecise.facts);
    CHECK(checked.verification == CodeVerification::Failed && !checked.graph);
}

void testBoundaries() {
    for (const char* text : {
        "code func f() i32 { for {} return 10; }",
        "code func f(x: bool) i32 { if x { return 1; } return 2; }",
        "code func f(x: bool) bool { return x && true; }",
        "code func f(x: i32) bool { return 0 < x < 10; }",
        "code func f() i32 { return 1; return 2; }"
    }) {
        Pipeline p(text);
        auto result = analyzeCodeDemand(p.parsed, p.sema, p.facts);
        CHECK(result.status == CodeDemandStatus::Complete && result.graph);
        CHECK(result.verification == CodeVerification::Pending);
        CHECK(result.lowering == CodeLowering::Unsupported);
    }
    for (const char* text : {"func f(", "code func f() i32 { return true; }",
                             "code func f() i32 { prove false; return 1; }"}) {
        Pipeline p(text);
        auto result = analyzeCodeDemand(p.parsed, p.sema, p.facts);
        CHECK(result.status == CodeDemandStatus::Error && !result.graph);
    }
    Pipeline ordinary("func f() void { for {} }");
    CHECK(ordinary.complete().nodes.empty());
}

}  // namespace

int main() {
    try {
        testVersions();
        testEvaluationBoundaries();
        testCalls();
        testRegionsAndChecks();
        testStaticAndMissingEvidence();
        testBoundaries();
        testConditionalVersions();
        testShortCircuit();
        testCallContexts();
        testLoopVersions();
        testLoopControl();
        testControlledObligations();
        testVerificationBoundary();
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
    return 0;
}
