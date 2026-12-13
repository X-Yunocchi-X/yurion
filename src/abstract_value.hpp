#pragma once

#include <llvm/ADT/APInt.h>

#include <compare>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <variant>

namespace yurion {

// Signed arbitrary-precision mathematical integer backed by llvm::APInt.
// Every arithmetic operation widens to the exact signed bit-width required and
// conservatively returns std::nullopt if the required width exceeds kMaxBitWidth.
class MathInt {
public:
    static constexpr unsigned kMinBitWidth = 64;
    static constexpr unsigned kMaxBitWidth = 512;

    MathInt();
    explicit MathInt(std::int64_t value);
    explicit MathInt(const llvm::APInt& signedValue);

    static MathInt fromInt32(std::int32_t value);
    static MathInt fromInt64(std::int64_t value);
    static std::optional<MathInt> fromDecimalString(std::string_view text);

    unsigned bitWidth() const { return value_.getBitWidth(); }
    unsigned significantBits() const { return value_.getSignificantBits(); }
    bool isZero() const { return value_.isZero(); }
    bool isNegative() const { return value_.isNegative(); }
    bool isPositive() const { return value_.isStrictlyPositive(); }
    const llvm::APInt& rawAPInt() const { return value_; }

    std::string toString() const;

    static std::optional<MathInt> tryNeg(const MathInt& a);
    static std::optional<MathInt> tryAdd(const MathInt& a, const MathInt& b);
    static std::optional<MathInt> trySub(const MathInt& a, const MathInt& b);
    static std::optional<MathInt> tryMul(const MathInt& a, const MathInt& b);

    bool operator==(const MathInt& other) const;
    std::strong_ordering operator<=>(const MathInt& other) const;

private:
    static llvm::APInt normalizeSigned(const llvm::APInt& v);

    llvm::APInt value_;
};

// Closed integer interval [lower, upper] over exact mathematical integers,
// with optional unbounded endpoints (-inf / +inf) and an explicit empty Bottom state.
class IntInterval {
public:
    static IntInterval bottom();
    static IntInterval top();
    static IntInterval constant(const MathInt& value);
    static IntInterval constant(std::int64_t value);
    static IntInterval range(std::optional<MathInt> lower, std::optional<MathInt> upper);
    static IntInterval closed(std::int64_t lower, std::int64_t upper);
    static IntInterval halfOpen(const MathInt& lower, const MathInt& upperExclusive);
    static IntInterval halfOpen(std::int64_t lower, std::int64_t upperExclusive);
    static IntInterval i32Full();

    bool isBottom() const { return isBottom_; }
    bool isTop() const { return !isBottom_ && !lower_.has_value() && !upper_.has_value(); }
    bool isBounded() const { return !isBottom_ && lower_.has_value() && upper_.has_value(); }
    bool isConstant() const;

    const std::optional<MathInt>& lower() const { return lower_; }
    const std::optional<MathInt>& upper() const { return upper_; }

    bool contains(const MathInt& value) const;
    bool contains(std::int64_t value) const;
    // Returns true iff every integer in `other` is also in `*this` (subset relation).
    bool contains(const IntInterval& other) const;

    bool operator==(const IntInterval& other) const;

    static IntInterval join(const IntInterval& a, const IntInterval& b);
    static IntInterval meet(const IntInterval& a, const IntInterval& b);
    static IntInterval intersect(const IntInterval& a, const IntInterval& b);
    static IntInterval widen(const IntInterval& prev,
                             const IntInterval& next,
                             const IntInterval& limit = IntInterval::top());
    static IntInterval narrow(const IntInterval& prev,
                              const IntInterval& next,
                              const IntInterval& limit = IntInterval::top());

    static IntInterval neg(const IntInterval& a);
    static IntInterval add(const IntInterval& a, const IntInterval& b);
    static IntInterval sub(const IntInterval& a, const IntInterval& b);
    static IntInterval mul(const IntInterval& a, const IntInterval& b);

    std::string toString() const;

private:
    IntInterval(bool isBottom, std::optional<MathInt> lower, std::optional<MathInt> upper);

    bool isBottom_ = false;
    std::optional<MathInt> lower_;
    std::optional<MathInt> upper_;
};

// Four-element boolean abstract lattice: Bottom < {False, True} < Unknown (Top).
enum class BoolDomain {
    Bottom,
    False,
    True,
    Unknown,
};

BoolDomain boolFromConstant(bool value);
BoolDomain boolNot(BoolDomain a);
BoolDomain boolAnd(BoolDomain a, BoolDomain b);
BoolDomain boolOr(BoolDomain a, BoolDomain b);
BoolDomain boolEqual(BoolDomain a, BoolDomain b);
BoolDomain boolNotEqual(BoolDomain a, BoolDomain b);
BoolDomain boolJoin(BoolDomain a, BoolDomain b);
BoolDomain boolMeet(BoolDomain a, BoolDomain b);

// Unified abstract value for currently supported scalar domains (int and bool).
struct AbstractValue {
    std::variant<IntInterval, BoolDomain> storage;

    static AbstractValue fromInt(IntInterval interval);
    static AbstractValue fromBool(BoolDomain value);

    bool isInt() const;
    bool isBool() const;
    bool isBottom() const;

    const IntInterval& asInt() const;
    BoolDomain asBool() const;

    bool operator==(const AbstractValue& other) const = default;

    // Returns std::nullopt if `a` and `b` do not have the same domain kind.
    static std::optional<AbstractValue> join(const AbstractValue& a, const AbstractValue& b);
    static std::optional<AbstractValue> meet(const AbstractValue& a, const AbstractValue& b);
};

// Three-valued static proof outcome.
enum class ProofResult {
    Proven,
    Disproven,
    Unknown,
};

ProofResult proofFromBoolDomain(BoolDomain b);
BoolDomain boolDomainFromProof(ProofResult p);

ProofResult proveLess(const IntInterval& a, const IntInterval& b);
ProofResult proveLessEqual(const IntInterval& a, const IntInterval& b);
ProofResult proveGreater(const IntInterval& a, const IntInterval& b);
ProofResult proveGreaterEqual(const IntInterval& a, const IntInterval& b);
ProofResult proveEqual(const IntInterval& a, const IntInterval& b);
ProofResult proveNotEqual(const IntInterval& a, const IntInterval& b);
ProofResult proveInRange(const IntInterval& value,
                         const IntInterval& lowerBound,
                         const IntInterval& upperBound,
                         bool inclusive);

// Safety outcome for fixed-width checked arithmetic.
enum class SafetyResult {
    ProvenSafe,
    ProvenFailure,
    Unknown,
};

// Separates the exact mathematical result range from fixed-width checked safety
// and the post-condition range assuming normal completion (no trap).
struct CheckedIntResult {
    IntInterval exactMathRange;
    SafetyResult safety = SafetyResult::Unknown;
    IntInterval normalResultRange;
};

CheckedIntResult classifyCheckedResult(const IntInterval& exactMathRange,
                                       const IntInterval& targetRange = IntInterval::i32Full());

CheckedIntResult checkedNeg(const IntInterval& a,
                            const IntInterval& targetRange = IntInterval::i32Full());
CheckedIntResult checkedAdd(const IntInterval& a,
                            const IntInterval& b,
                            const IntInterval& targetRange = IntInterval::i32Full());
CheckedIntResult checkedSub(const IntInterval& a,
                            const IntInterval& b,
                            const IntInterval& targetRange = IntInterval::i32Full());
CheckedIntResult checkedMul(const IntInterval& a,
                            const IntInterval& b,
                            const IntInterval& targetRange = IntInterval::i32Full());

}  // namespace yurion
