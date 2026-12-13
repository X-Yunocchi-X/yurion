#include "code_demand.hpp"

#include <iostream>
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
        CHECK(result.status == CodeDemandStatus::Incomplete);
        CHECK(!result.graph && !result.diagnostic.empty());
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
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
    return 0;
}
