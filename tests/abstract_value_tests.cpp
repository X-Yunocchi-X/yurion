#include "abstract_value.hpp"

#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

namespace {

using namespace yurion;

int gFailures = 0;

void fail(int line, const std::string& message) {
    std::cerr << "FAIL (line " << line << "): " << message << '\n';
    ++gFailures;
}

#define CHECK(cond)                                                 \
    do {                                                            \
        if (!(cond)) {                                              \
            fail(__LINE__, "condition failed: " #cond);             \
        }                                                           \
    } while (false)

void testMathIntBasicsAndBoundaries() {
    const MathInt i32Min = MathInt::fromInt32(std::numeric_limits<std::int32_t>::min());
    const MathInt i32Max = MathInt::fromInt32(std::numeric_limits<std::int32_t>::max());
    const MathInt i64Min = MathInt::fromInt64(std::numeric_limits<std::int64_t>::min());
    const MathInt i64Max = MathInt::fromInt64(std::numeric_limits<std::int64_t>::max());

    // Negating INT32_MIN produces +2147483648 exactly.
    const auto negI32Min = MathInt::tryNeg(i32Min);
    CHECK(negI32Min.has_value());
    CHECK(negI32Min->toString() == "2147483648");

    // INT32_MAX + 1 == 2147483648, INT32_MIN - 1 == -2147483649.
    const auto maxPlus1 = MathInt::tryAdd(i32Max, MathInt(1));
    const auto minMinus1 = MathInt::trySub(i32Min, MathInt(1));
    CHECK(maxPlus1.has_value() && maxPlus1->toString() == "2147483648");
    CHECK(minMinus1.has_value() && minMinus1->toString() == "-2147483649");

    // Negating INT64_MIN and adding INT64_MAX + INT64_MAX widen cleanly beyond 64 bits.
    const auto negI64Min = MathInt::tryNeg(i64Min);
    CHECK(negI64Min.has_value() && negI64Min->toString() == "9223372036854775808");
    const auto bigSum = MathInt::tryAdd(i64Max, i64Max);
    CHECK(bigSum.has_value() && bigSum->toString() == "18446744073709551614");

    // Values beyond i128 (> 2^128).
    const auto hugeA = MathInt::fromDecimalString("1000000000000000000000000000000000000000");  // 10^39 > 2^128
    const auto hugeB = MathInt::fromDecimalString("-250000000000000000000000000000000000000");
    CHECK(hugeA.has_value() && hugeB.has_value());
    const auto hugeProd = MathInt::tryMul(*hugeA, *hugeB);
    CHECK(hugeProd.has_value());
    CHECK(hugeProd->toString() ==
          "-250000000000000000000000000000000000000000000000000000000000000000000000000000");

    // Signed comparisons across different APInt bit-widths.
    const MathInt narrowNeg(llvm::APInt(8, static_cast<std::uint64_t>(-5), /*isSigned=*/true));
    const MathInt wideNeg(llvm::APInt(128, static_cast<std::uint64_t>(-5), /*isSigned=*/true));
    const MathInt wideSmallNeg = *hugeB;  // bitWidth > 128
    CHECK(narrowNeg == wideNeg);
    CHECK(wideSmallNeg < narrowNeg);
    CHECK(narrowNeg < *hugeA);
    CHECK(MathInt(-1) < MathInt(0));
    CHECK(MathInt(0) < *negI64Min);

    // Exceeding kMaxBitWidth must degrade conservatively (std::nullopt), never wrap.
    MathInt power(1);
    bool hitLimit = false;
    for (int i = 0; i < 600; ++i) {
        const auto next = MathInt::tryMul(power, MathInt(2));
        if (!next.has_value()) {
            hitLimit = true;
            break;
        }
        power = *next;
    }
    CHECK(hitLimit);
}

void testIntervalsUnboundedEmptyAndMultiplication() {
    // Empty interval normalization when lower > upper.
    CHECK(IntInterval::closed(10, 5).isBottom());
    CHECK(IntInterval::halfOpen(5, 5).isBottom());
    CHECK(IntInterval::halfOpen(6, 5).isBottom());
    CHECK(IntInterval::halfOpen(0, 100) == IntInterval::closed(0, 99));

    // Bottom propagation.
    const IntInterval bot = IntInterval::bottom();
    const IntInterval top = IntInterval::top();
    const IntInterval r = IntInterval::closed(1, 5);
    CHECK(IntInterval::add(bot, r).isBottom());
    CHECK(IntInterval::sub(r, bot).isBottom());
    CHECK(IntInterval::mul(bot, top).isBottom());
    CHECK(IntInterval::neg(bot).isBottom());

    // Positive, negative, and cross-zero multiplication.
    CHECK(IntInterval::mul(IntInterval::closed(2, 4), IntInterval::closed(3, 5)) ==
          IntInterval::closed(6, 20));
    CHECK(IntInterval::mul(IntInterval::closed(-4, -2), IntInterval::closed(-5, -3)) ==
          IntInterval::closed(6, 20));
    CHECK(IntInterval::mul(IntInterval::closed(-4, -2), IntInterval::closed(3, 5)) ==
          IntInterval::closed(-20, -6));
    CHECK(IntInterval::mul(IntInterval::closed(-3, 4), IntInterval::closed(-2, 5)) ==
          IntInterval::closed(-15, 20));
    CHECK(IntInterval::mul(IntInterval::constant(0), top) == IntInterval::constant(0));

    // Unbounded intervals.
    const IntInterval ge0 = IntInterval::range(MathInt(0), std::nullopt);
    const IntInterval le0 = IntInterval::range(std::nullopt, MathInt(0));
    const IntInterval ge2 = IntInterval::range(MathInt(2), std::nullopt);
    CHECK(IntInterval::add(ge0, ge2) == IntInterval::range(MathInt(2), std::nullopt));
    CHECK(IntInterval::neg(ge0) == le0);
    CHECK(IntInterval::mul(ge0, IntInterval::closed(0, 5)) == ge0);
    CHECK(IntInterval::mul(ge0, IntInterval::closed(-5, 0)) == le0);
    CHECK(IntInterval::mul(ge2, IntInterval::closed(-1, 1)) == top);

    // Conservative degradation to unbounded when MathInt exceeds kMaxBitWidth.
    MathInt big = *MathInt::fromDecimalString("100000000000000000000000000000000000000000000000000");
    // Square until near limit, then multiply once more so tryMul returns nullopt.
    const auto sq1 = MathInt::tryMul(big, big);
    CHECK(sq1.has_value());
    const auto sq2 = MathInt::tryMul(*sq1, *sq1);  // ~10^200 (> 512 bits!) -> nullopt
    CHECK(!sq2.has_value());
    const IntInterval hugeIv = IntInterval::closed(0, 1);
    const IntInterval bigIv = IntInterval::range(MathInt(1), *sq1);
    const IntInterval prodIv = IntInterval::mul(bigIv, bigIv);
    CHECK(!prodIv.isBottom());
    CHECK(prodIv.lower().has_value() && *prodIv.lower() == MathInt(1));
    CHECK(!prodIv.upper().has_value());  // conservatively degraded to +inf
    (void)hugeIv;
}

void testLatticeAlgebraicProperties() {
    const std::vector<IntInterval> samples = {
        IntInterval::bottom(),
        IntInterval::top(),
        IntInterval::constant(0),
        IntInterval::closed(-10, -2),
        IntInterval::closed(-5, 5),
        IntInterval::closed(3, 12),
        IntInterval::range(MathInt(0), std::nullopt),
        IntInterval::range(std::nullopt, MathInt(4)),
    };

    for (const auto& a : samples) {
        // Idempotence & identity
        CHECK(IntInterval::join(a, a) == a);
        CHECK(IntInterval::meet(a, a) == a);
        CHECK(IntInterval::join(a, IntInterval::bottom()) == a);
        CHECK(IntInterval::meet(a, IntInterval::top()) == a);
        CHECK(IntInterval::join(a, IntInterval::top()) == IntInterval::top());
        CHECK(IntInterval::meet(a, IntInterval::bottom()) == IntInterval::bottom());

        for (const auto& b : samples) {
            // Commutativity
            CHECK(IntInterval::join(a, b) == IntInterval::join(b, a));
            CHECK(IntInterval::meet(a, b) == IntInterval::meet(b, a));
            // Absorption
            CHECK(IntInterval::join(a, IntInterval::meet(a, b)) == a);
            CHECK(IntInterval::meet(a, IntInterval::join(a, b)) == a);
            // Order consistency
            CHECK(IntInterval::join(a, b).contains(a));
            CHECK(IntInterval::join(a, b).contains(b));
            CHECK(a.contains(IntInterval::meet(a, b)));
            CHECK(b.contains(IntInterval::meet(a, b)));

            for (const auto& c : samples) {
                // Associativity
                CHECK(IntInterval::join(IntInterval::join(a, b), c) ==
                      IntInterval::join(a, IntInterval::join(b, c)));
                CHECK(IntInterval::meet(IntInterval::meet(a, b), c) ==
                      IntInterval::meet(a, IntInterval::meet(b, c)));
            }
        }
    }

    // BoolDomain lattice & logical operations
    const std::vector<BoolDomain> bools = {
        BoolDomain::Bottom, BoolDomain::False, BoolDomain::True, BoolDomain::Unknown
    };
    for (const auto a : bools) {
        CHECK(boolJoin(a, a) == a);
        CHECK(boolMeet(a, a) == a);
        CHECK(boolJoin(a, BoolDomain::Bottom) == a);
        CHECK(boolMeet(a, BoolDomain::Unknown) == a);
        for (const auto b : bools) {
            CHECK(boolJoin(a, b) == boolJoin(b, a));
            CHECK(boolMeet(a, b) == boolMeet(b, a));
        }
    }
    CHECK(boolNot(BoolDomain::True) == BoolDomain::False);
    CHECK(boolNot(BoolDomain::False) == BoolDomain::True);
    CHECK(boolNot(BoolDomain::Unknown) == BoolDomain::Unknown);
    CHECK(boolNot(BoolDomain::Bottom) == BoolDomain::Bottom);
    CHECK(boolAnd(BoolDomain::False, BoolDomain::Unknown) == BoolDomain::False);
    CHECK(boolOr(BoolDomain::True, BoolDomain::Unknown) == BoolDomain::True);
    CHECK(boolAnd(BoolDomain::True, BoolDomain::Unknown) == BoolDomain::Unknown);
    CHECK(boolOr(BoolDomain::False, BoolDomain::Unknown) == BoolDomain::Unknown);

    // Unified AbstractValue
    const AbstractValue v1 = AbstractValue::fromInt(IntInterval::closed(0, 5));
    const AbstractValue v2 = AbstractValue::fromInt(IntInterval::closed(3, 10));
    const AbstractValue vb = AbstractValue::fromBool(BoolDomain::True);
    const auto joinedInt = AbstractValue::join(v1, v2);
    CHECK(joinedInt.has_value() && joinedInt->asInt() == IntInterval::closed(0, 10));
    CHECK(!AbstractValue::join(v1, vb).has_value());
    CHECK(!AbstractValue::meet(v1, vb).has_value());

    // IntInterval widening and narrowing (both unbounded and i32Full-clamped).
    const IntInterval i32Lim = IntInterval::i32Full();
    CHECK(IntInterval::widen(IntInterval::closed(0, 5), IntInterval::closed(0, 6), i32Lim) ==
          IntInterval::closed(0, std::numeric_limits<std::int32_t>::max()));
    CHECK(IntInterval::widen(IntInterval::closed(0, 5), IntInterval::closed(-1, 5), i32Lim) ==
          IntInterval::closed(std::numeric_limits<std::int32_t>::min(), 5));
    CHECK(IntInterval::widen(IntInterval::closed(0, 5), IntInterval::closed(0, 6)) ==
          IntInterval::range(MathInt(0), std::nullopt));
    CHECK(IntInterval::narrow(IntInterval::closed(0, std::numeric_limits<std::int32_t>::max()),
                              IntInterval::closed(0, 10),
                              i32Lim) == IntInterval::closed(0, 10));
    CHECK(IntInterval::narrow(IntInterval::range(MathInt(0), std::nullopt),
                              IntInterval::closed(0, 10)) == IntInterval::closed(0, 10));
}

void testProofAndCheckedSafety() {
    // Three-valued relation proofs: Proven, Disproven, Unknown
    CHECK(proveLess(IntInterval::closed(0, 5), IntInterval::closed(6, 10)) == ProofResult::Proven);
    CHECK(proveLess(IntInterval::closed(6, 10), IntInterval::closed(0, 6)) == ProofResult::Disproven);
    CHECK(proveLess(IntInterval::closed(0, 6), IntInterval::closed(5, 10)) == ProofResult::Unknown);

    CHECK(proveLessEqual(IntInterval::closed(0, 5), IntInterval::closed(5, 10)) == ProofResult::Proven);
    CHECK(proveLessEqual(IntInterval::closed(6, 10), IntInterval::closed(0, 5)) == ProofResult::Disproven);
    CHECK(proveLessEqual(IntInterval::closed(0, 6), IntInterval::closed(5, 10)) == ProofResult::Unknown);

    CHECK(proveEqual(IntInterval::constant(7), IntInterval::constant(7)) == ProofResult::Proven);
    CHECK(proveEqual(IntInterval::closed(0, 5), IntInterval::closed(6, 10)) == ProofResult::Disproven);
    CHECK(proveEqual(IntInterval::closed(0, 5), IntInterval::closed(5, 10)) == ProofResult::Unknown);
    CHECK(proveNotEqual(IntInterval::closed(0, 5), IntInterval::closed(6, 10)) == ProofResult::Proven);

    // Range membership proof: `x in 0..100` -> `x * x in 0..=9801`
    const IntInterval x = IntInterval::halfOpen(0, 100);
    const IntInterval xSq = IntInterval::mul(x, x);
    CHECK(xSq == IntInterval::closed(0, 9801));
    CHECK(proveInRange(xSq, IntInterval::constant(0), IntInterval::constant(9801), /*inclusive=*/true) ==
          ProofResult::Proven);
    CHECK(proveInRange(xSq, IntInterval::constant(0), IntInterval::constant(9801), /*inclusive=*/false) ==
          ProofResult::Unknown);
    CHECK(proveInRange(IntInterval::closed(-10, -1),
                       IntInterval::constant(0),
                       IntInterval::constant(100),
                       /*inclusive=*/false) == ProofResult::Disproven);

    // Checked i32 safety: ProvenSafe, Unknown (possible overflow), ProvenFailure (guaranteed overflow)
    const std::int64_t i32Min = std::numeric_limits<std::int32_t>::min();
    const std::int64_t i32Max = std::numeric_limits<std::int32_t>::max();

    // 1) ProvenSafe: [0, 99] * [0, 99] == [0, 9801] <= i32Max
    const CheckedIntResult safeMul = checkedMul(x, x);
    CHECK(safeMul.safety == SafetyResult::ProvenSafe);
    CHECK(safeMul.exactMathRange == IntInterval::closed(0, 9801));
    CHECK(safeMul.normalResultRange == IntInterval::closed(0, 9801));

    // 2) Unknown (possible overflow): [0, INT_MAX] + [1, 1] -> exact [1, INT_MAX+1], normal [1, INT_MAX]
    // Even though normalResultRange is within i32, safety MUST remain Unknown!
    const CheckedIntResult maybeOverflow =
        checkedAdd(IntInterval::closed(0, i32Max), IntInterval::constant(1));
    CHECK(maybeOverflow.safety == SafetyResult::Unknown);
    CHECK(maybeOverflow.exactMathRange == IntInterval::closed(1, i32Max + 1));
    CHECK(maybeOverflow.normalResultRange == IntInterval::closed(1, i32Max));

    // 3) ProvenFailure (guaranteed overflow): [INT_MAX, INT_MAX] + [1, 1]
    const CheckedIntResult alwaysOverflow =
        checkedAdd(IntInterval::constant(i32Max), IntInterval::constant(1));
    CHECK(alwaysOverflow.safety == SafetyResult::ProvenFailure);
    CHECK(alwaysOverflow.exactMathRange == IntInterval::constant(i32Max + 1));
    CHECK(alwaysOverflow.normalResultRange.isBottom());

    // 4) Checked negation of INT_MIN is ProvenFailure; negating [INT_MIN, 0] is Unknown.
    const CheckedIntResult negMin = checkedNeg(IntInterval::constant(i32Min));
    CHECK(negMin.safety == SafetyResult::ProvenFailure);
    CHECK(negMin.exactMathRange == IntInterval::constant(2147483648LL));
    CHECK(negMin.normalResultRange.isBottom());

    const CheckedIntResult negMinToZero = checkedNeg(IntInterval::closed(i32Min, 0));
    CHECK(negMinToZero.safety == SafetyResult::Unknown);
    CHECK(negMinToZero.normalResultRange == IntInterval::closed(0, i32Max));
}

void testExhaustiveSmallIntervalsSoundness() {
    // Exhaustively test soundness of add, sub, mul, neg, and relational proofs
    // over all small intervals within [-4, 4].
    std::vector<IntInterval> smallIntervals;
    for (int lo = -4; lo <= 4; ++lo) {
        for (int hi = lo; hi <= 4; ++hi) {
            smallIntervals.push_back(IntInterval::closed(lo, hi));
        }
    }

    for (const auto& a : smallIntervals) {
        const int aLo = static_cast<int>(a.lower()->rawAPInt().getSExtValue());
        const int aHi = static_cast<int>(a.upper()->rawAPInt().getSExtValue());

        const IntInterval negA = IntInterval::neg(a);
        for (int x = aLo; x <= aHi; ++x) {
            CHECK(negA.contains(-x));
        }

        for (const auto& b : smallIntervals) {
            const int bLo = static_cast<int>(b.lower()->rawAPInt().getSExtValue());
            const int bHi = static_cast<int>(b.upper()->rawAPInt().getSExtValue());

            const IntInterval sum = IntInterval::add(a, b);
            const IntInterval diff = IntInterval::sub(a, b);
            const IntInterval prod = IntInterval::mul(a, b);
            const ProofResult ltProof = proveLess(a, b);
            const ProofResult eqProof = proveEqual(a, b);

            bool allLt = true;
            bool anyLt = false;
            bool allEq = true;
            bool anyEq = false;

            for (int x = aLo; x <= aHi; ++x) {
                for (int y = bLo; y <= bHi; ++y) {
                    CHECK(sum.contains(x + y));
                    CHECK(diff.contains(x - y));
                    CHECK(prod.contains(x * y));

                    if (x < y) {
                        anyLt = true;
                    } else {
                        allLt = false;
                    }
                    if (x == y) {
                        anyEq = true;
                    } else {
                        allEq = false;
                    }
                }
            }

            if (ltProof == ProofResult::Proven) CHECK(allLt);
            if (ltProof == ProofResult::Disproven) CHECK(!anyLt);
            if (eqProof == ProofResult::Proven) CHECK(allEq);
            if (eqProof == ProofResult::Disproven) CHECK(!anyEq);
        }
    }
}

}  // namespace

int main() {
    testMathIntBasicsAndBoundaries();
    testIntervalsUnboundedEmptyAndMultiplication();
    testLatticeAlgebraicProperties();
    testProofAndCheckedSafety();
    testExhaustiveSmallIntervalsSoundness();

    if (gFailures != 0) {
        std::cerr << "abstract_value_tests failed with " << gFailures << " failure(s).\n";
        return 1;
    }

    std::cout << "All abstract value tests passed.\n";
    return 0;
}
