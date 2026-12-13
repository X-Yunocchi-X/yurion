#include "abstract_value.hpp"

#include <llvm/ADT/SmallString.h>

#include <algorithm>
#include <array>
#include <limits>
#include <utility>

namespace yurion {

namespace {

enum class BoundKind {
    NegInf,
    Finite,
    PosInf,
};

struct ExtendedBound {
    BoundKind kind = BoundKind::Finite;
    MathInt value;

    static ExtendedBound negInf() { return ExtendedBound{BoundKind::NegInf, MathInt(0)}; }
    static ExtendedBound posInf() { return ExtendedBound{BoundKind::PosInf, MathInt(0)}; }
    static ExtendedBound finite(MathInt v) { return ExtendedBound{BoundKind::Finite, std::move(v)}; }

    static ExtendedBound fromLower(const std::optional<MathInt>& lo) {
        return lo.has_value() ? finite(*lo) : negInf();
    }

    static ExtendedBound fromUpper(const std::optional<MathInt>& hi) {
        return hi.has_value() ? finite(*hi) : posInf();
    }

    bool operator<(const ExtendedBound& other) const {
        if (kind != other.kind) {
            return static_cast<int>(kind) < static_cast<int>(other.kind);
        }
        if (kind == BoundKind::Finite) {
            return value < other.value;
        }
        return false;
    }

    bool operator>(const ExtendedBound& other) const { return other < *this; }
};

int signOf(const ExtendedBound& b) {
    if (b.kind == BoundKind::NegInf) return -1;
    if (b.kind == BoundKind::PosInf) return 1;
    if (b.value.isNegative()) return -1;
    if (b.value.isPositive()) return 1;
    return 0;
}

// Multiplies two extended bounds for non-[0,0] interval corner calculation.
// When finite multiplication exceeds kMaxBitWidth, degrades conservatively to
// -inf (when computing a lower bound) or +inf (when computing an upper bound).
ExtendedBound mulCorner(const ExtendedBound& a, const ExtendedBound& b, bool forLowerBound) {
    const int sa = signOf(a);
    const int sb = signOf(b);
    if (sa == 0 || sb == 0) {
        return ExtendedBound::finite(MathInt(0));
    }
    if (a.kind != BoundKind::Finite || b.kind != BoundKind::Finite) {
        return (sa * sb < 0) ? ExtendedBound::negInf() : ExtendedBound::posInf();
    }
    const auto prod = MathInt::tryMul(a.value, b.value);
    if (!prod.has_value()) {
        if (forLowerBound) {
            return (sa * sb < 0) ? ExtendedBound::negInf() : ExtendedBound::finite(MathInt(1));
        }
        return (sa * sb > 0) ? ExtendedBound::posInf() : ExtendedBound::finite(MathInt(-1));
    }
    return ExtendedBound::finite(*prod);
}

std::optional<MathInt> toLowerOptional(const ExtendedBound& b) {
    if (b.kind == BoundKind::NegInf) return std::nullopt;
    if (b.kind == BoundKind::Finite) return b.value;
    return std::nullopt;
}

std::optional<MathInt> toUpperOptional(const ExtendedBound& b) {
    if (b.kind == BoundKind::PosInf) return std::nullopt;
    if (b.kind == BoundKind::Finite) return b.value;
    return std::nullopt;
}

}  // namespace

// ============================================================================
// MathInt
// ============================================================================

MathInt::MathInt() : value_(kMinBitWidth, 0, /*isSigned=*/true) {}

MathInt::MathInt(std::int64_t value)
    : value_(kMinBitWidth, static_cast<std::uint64_t>(value), /*isSigned=*/true) {}

MathInt::MathInt(const llvm::APInt& signedValue)
    : value_(normalizeSigned(signedValue)) {}

llvm::APInt MathInt::normalizeSigned(const llvm::APInt& v) {
    const unsigned sigBits = v.getSignificantBits();
    const unsigned targetWidth = std::max(kMinBitWidth, sigBits);
    if (v.getBitWidth() == targetWidth) {
        return v;
    }
    if (v.getBitWidth() < targetWidth) {
        return v.sext(targetWidth);
    }
    return v.trunc(targetWidth);
}

MathInt MathInt::fromInt32(std::int32_t value) {
    return MathInt(static_cast<std::int64_t>(value));
}

MathInt MathInt::fromInt64(std::int64_t value) {
    return MathInt(value);
}

std::optional<MathInt> MathInt::fromDecimalString(std::string_view text) {
    if (text.empty()) {
        return std::nullopt;
    }

    bool negative = false;
    std::size_t idx = 0;
    if (text[0] == '-') {
        negative = true;
        idx = 1;
    } else if (text[0] == '+') {
        idx = 1;
    }

    if (idx >= text.size()) {
        return std::nullopt;
    }

    MathInt acc(0);
    const MathInt ten(10);
    for (; idx < text.size(); ++idx) {
        const char ch = text[idx];
        if (ch < '0' || ch > '9') {
            return std::nullopt;
        }
        const auto scaled = tryMul(acc, ten);
        if (!scaled.has_value()) {
            return std::nullopt;
        }
        const auto next = tryAdd(*scaled, MathInt(static_cast<std::int64_t>(ch - '0')));
        if (!next.has_value()) {
            return std::nullopt;
        }
        acc = *next;
    }

    if (negative) {
        return tryNeg(acc);
    }
    return acc;
}

std::string MathInt::toString() const {
    llvm::SmallString<64> buffer;
    value_.toStringSigned(buffer, 10);
    return std::string(buffer.str());
}

std::optional<MathInt> MathInt::tryNeg(const MathInt& a) {
    const unsigned reqBits = a.significantBits() + 1;
    if (reqBits > kMaxBitWidth) {
        return std::nullopt;
    }
    const unsigned width = std::max(kMinBitWidth, reqBits);
    const llvm::APInt ext = a.value_.sextOrTrunc(width);
    return MathInt(-ext);
}

std::optional<MathInt> MathInt::tryAdd(const MathInt& a, const MathInt& b) {
    const unsigned reqBits = std::max(a.significantBits(), b.significantBits()) + 1;
    if (reqBits > kMaxBitWidth) {
        return std::nullopt;
    }
    const unsigned width = std::max(kMinBitWidth, reqBits);
    const llvm::APInt lhs = a.value_.sextOrTrunc(width);
    const llvm::APInt rhs = b.value_.sextOrTrunc(width);
    return MathInt(lhs + rhs);
}

std::optional<MathInt> MathInt::trySub(const MathInt& a, const MathInt& b) {
    const unsigned reqBits = std::max(a.significantBits(), b.significantBits()) + 1;
    if (reqBits > kMaxBitWidth) {
        return std::nullopt;
    }
    const unsigned width = std::max(kMinBitWidth, reqBits);
    const llvm::APInt lhs = a.value_.sextOrTrunc(width);
    const llvm::APInt rhs = b.value_.sextOrTrunc(width);
    return MathInt(lhs - rhs);
}

std::optional<MathInt> MathInt::tryMul(const MathInt& a, const MathInt& b) {
    if (a.isZero() || b.isZero()) {
        return MathInt(0);
    }
    const unsigned reqBits = a.significantBits() + b.significantBits();
    if (reqBits > kMaxBitWidth) {
        return std::nullopt;
    }
    const unsigned width = std::max(kMinBitWidth, reqBits);
    const llvm::APInt lhs = a.value_.sextOrTrunc(width);
    const llvm::APInt rhs = b.value_.sextOrTrunc(width);
    return MathInt(lhs * rhs);
}

bool MathInt::operator==(const MathInt& other) const {
    const unsigned width = std::max(value_.getBitWidth(), other.value_.getBitWidth());
    const llvm::APInt lhs = (value_.getBitWidth() == width) ? value_ : value_.sext(width);
    const llvm::APInt rhs = (other.value_.getBitWidth() == width) ? other.value_ : other.value_.sext(width);
    return lhs == rhs;
}

std::strong_ordering MathInt::operator<=>(const MathInt& other) const {
    const unsigned width = std::max(value_.getBitWidth(), other.value_.getBitWidth());
    const llvm::APInt lhs = (value_.getBitWidth() == width) ? value_ : value_.sext(width);
    const llvm::APInt rhs = (other.value_.getBitWidth() == width) ? other.value_ : other.value_.sext(width);
    if (lhs.slt(rhs)) return std::strong_ordering::less;
    if (lhs.sgt(rhs)) return std::strong_ordering::greater;
    return std::strong_ordering::equal;
}

// ============================================================================
// IntInterval
// ============================================================================

IntInterval::IntInterval(bool isBottom,
                         std::optional<MathInt> lower,
                         std::optional<MathInt> upper)
    : isBottom_(isBottom), lower_(std::move(lower)), upper_(std::move(upper)) {
    if (isBottom_) {
        lower_.reset();
        upper_.reset();
        return;
    }
    if (lower_.has_value() && upper_.has_value() && *lower_ > *upper_) {
        isBottom_ = true;
        lower_.reset();
        upper_.reset();
    }
}

IntInterval IntInterval::bottom() {
    return IntInterval(true, std::nullopt, std::nullopt);
}

IntInterval IntInterval::top() {
    return IntInterval(false, std::nullopt, std::nullopt);
}

IntInterval IntInterval::constant(const MathInt& value) {
    return IntInterval(false, value, value);
}

IntInterval IntInterval::constant(std::int64_t value) {
    return constant(MathInt(value));
}

IntInterval IntInterval::range(std::optional<MathInt> lower, std::optional<MathInt> upper) {
    return IntInterval(false, std::move(lower), std::move(upper));
}

IntInterval IntInterval::closed(std::int64_t lower, std::int64_t upper) {
    return range(MathInt(lower), MathInt(upper));
}

IntInterval IntInterval::halfOpen(const MathInt& lower, const MathInt& upperExclusive) {
    const auto hi = MathInt::trySub(upperExclusive, MathInt(1));
    if (!hi.has_value()) {
        // Conservatively drop the upper bound if subtracting 1 exceeds resource cap.
        return range(lower, std::nullopt);
    }
    return range(lower, *hi);
}

IntInterval IntInterval::halfOpen(std::int64_t lower, std::int64_t upperExclusive) {
    return halfOpen(MathInt(lower), MathInt(upperExclusive));
}

IntInterval IntInterval::i32Full() {
    return closed(std::numeric_limits<std::int32_t>::min(),
                  std::numeric_limits<std::int32_t>::max());
}

bool IntInterval::isConstant() const {
    return !isBottom_ && lower_.has_value() && upper_.has_value() && (*lower_ == *upper_);
}

bool IntInterval::contains(const MathInt& value) const {
    if (isBottom_) return false;
    if (lower_.has_value() && value < *lower_) return false;
    if (upper_.has_value() && value > *upper_) return false;
    return true;
}

bool IntInterval::contains(std::int64_t value) const {
    return contains(MathInt(value));
}

bool IntInterval::contains(const IntInterval& other) const {
    if (other.isBottom_) return true;
    if (isBottom_) return false;

    if (lower_.has_value()) {
        if (!other.lower_.has_value() || *other.lower_ < *lower_) {
            return false;
        }
    }
    if (upper_.has_value()) {
        if (!other.upper_.has_value() || *other.upper_ > *upper_) {
            return false;
        }
    }
    return true;
}

bool IntInterval::operator==(const IntInterval& other) const {
    return isBottom_ == other.isBottom_ && lower_ == other.lower_ && upper_ == other.upper_;
}

IntInterval IntInterval::join(const IntInterval& a, const IntInterval& b) {
    if (a.isBottom_) return b;
    if (b.isBottom_) return a;

    std::optional<MathInt> lo;
    if (a.lower_.has_value() && b.lower_.has_value()) {
        lo = (*a.lower_ < *b.lower_) ? *a.lower_ : *b.lower_;
    }

    std::optional<MathInt> hi;
    if (a.upper_.has_value() && b.upper_.has_value()) {
        hi = (*a.upper_ > *b.upper_) ? *a.upper_ : *b.upper_;
    }

    return range(std::move(lo), std::move(hi));
}

IntInterval IntInterval::meet(const IntInterval& a, const IntInterval& b) {
    if (a.isBottom_ || b.isBottom_) return bottom();

    std::optional<MathInt> lo;
    if (a.lower_.has_value() && b.lower_.has_value()) {
        lo = (*a.lower_ > *b.lower_) ? *a.lower_ : *b.lower_;
    } else if (a.lower_.has_value()) {
        lo = *a.lower_;
    } else if (b.lower_.has_value()) {
        lo = *b.lower_;
    }

    std::optional<MathInt> hi;
    if (a.upper_.has_value() && b.upper_.has_value()) {
        hi = (*a.upper_ < *b.upper_) ? *a.upper_ : *b.upper_;
    } else if (a.upper_.has_value()) {
        hi = *a.upper_;
    } else if (b.upper_.has_value()) {
        hi = *b.upper_;
    }

    return range(std::move(lo), std::move(hi));
}

IntInterval IntInterval::intersect(const IntInterval& a, const IntInterval& b) {
    return meet(a, b);
}

IntInterval IntInterval::widen(const IntInterval& prev,
                               const IntInterval& next,
                               const IntInterval& limit) {
    if (prev.isBottom_) return next;
    if (next.isBottom_) return prev;

    std::optional<MathInt> lo = prev.lower_;
    if (!next.lower_.has_value()) {
        lo = limit.lower_;
    } else if (prev.lower_.has_value() && *next.lower_ < *prev.lower_) {
        lo = limit.lower_;
        if (lo.has_value() && *next.lower_ < *lo) {
            lo = std::nullopt;
        }
    }

    std::optional<MathInt> hi = prev.upper_;
    if (!next.upper_.has_value()) {
        hi = limit.upper_;
    } else if (prev.upper_.has_value() && *next.upper_ > *prev.upper_) {
        hi = limit.upper_;
        if (hi.has_value() && *next.upper_ > *hi) {
            hi = std::nullopt;
        }
    }

    return range(std::move(lo), std::move(hi));
}

IntInterval IntInterval::narrow(const IntInterval& prev,
                                const IntInterval& next,
                                const IntInterval& limit) {
    if (prev.isBottom_ || next.isBottom_) return bottom();

    std::optional<MathInt> lo = prev.lower_;
    const bool prevLoAtLimit = !prev.lower_.has_value() ||
                               (limit.lower_.has_value() && *prev.lower_ == *limit.lower_);
    if (prevLoAtLimit && next.lower_.has_value()) {
        lo = *next.lower_;
    }

    std::optional<MathInt> hi = prev.upper_;
    const bool prevHiAtLimit = !prev.upper_.has_value() ||
                               (limit.upper_.has_value() && *prev.upper_ == *limit.upper_);
    if (prevHiAtLimit && next.upper_.has_value()) {
        hi = *next.upper_;
    }

    return range(std::move(lo), std::move(hi));
}

IntInterval IntInterval::neg(const IntInterval& a) {
    if (a.isBottom_) return bottom();

    std::optional<MathInt> lo;
    if (a.upper_.has_value()) {
        lo = MathInt::tryNeg(*a.upper_);
    }

    std::optional<MathInt> hi;
    if (a.lower_.has_value()) {
        hi = MathInt::tryNeg(*a.lower_);
    }

    return range(std::move(lo), std::move(hi));
}

IntInterval IntInterval::add(const IntInterval& a, const IntInterval& b) {
    if (a.isBottom_ || b.isBottom_) return bottom();

    std::optional<MathInt> lo;
    if (a.lower_.has_value() && b.lower_.has_value()) {
        lo = MathInt::tryAdd(*a.lower_, *b.lower_);
    }

    std::optional<MathInt> hi;
    if (a.upper_.has_value() && b.upper_.has_value()) {
        hi = MathInt::tryAdd(*a.upper_, *b.upper_);
    }

    return range(std::move(lo), std::move(hi));
}

IntInterval IntInterval::sub(const IntInterval& a, const IntInterval& b) {
    if (a.isBottom_ || b.isBottom_) return bottom();

    std::optional<MathInt> lo;
    if (a.lower_.has_value() && b.upper_.has_value()) {
        lo = MathInt::trySub(*a.lower_, *b.upper_);
    }

    std::optional<MathInt> hi;
    if (a.upper_.has_value() && b.lower_.has_value()) {
        hi = MathInt::trySub(*a.upper_, *b.lower_);
    }

    return range(std::move(lo), std::move(hi));
}

IntInterval IntInterval::mul(const IntInterval& a, const IntInterval& b) {
    if (a.isBottom_ || b.isBottom_) return bottom();

    if ((a.isConstant() && a.lower_->isZero()) || (b.isConstant() && b.lower_->isZero())) {
        return constant(0);
    }

    const ExtendedBound aLo = ExtendedBound::fromLower(a.lower_);
    const ExtendedBound aHi = ExtendedBound::fromUpper(a.upper_);
    const ExtendedBound bLo = ExtendedBound::fromLower(b.lower_);
    const ExtendedBound bHi = ExtendedBound::fromUpper(b.upper_);

    const std::array<ExtendedBound, 4> lowCandidates = {
        mulCorner(aLo, bLo, true),
        mulCorner(aLo, bHi, true),
        mulCorner(aHi, bLo, true),
        mulCorner(aHi, bHi, true),
    };
    const std::array<ExtendedBound, 4> highCandidates = {
        mulCorner(aLo, bLo, false),
        mulCorner(aLo, bHi, false),
        mulCorner(aHi, bLo, false),
        mulCorner(aHi, bHi, false),
    };

    const ExtendedBound minBound = *std::min_element(lowCandidates.begin(), lowCandidates.end());
    const ExtendedBound maxBound = *std::max_element(highCandidates.begin(), highCandidates.end());

    return range(toLowerOptional(minBound), toUpperOptional(maxBound));
}

std::string IntInterval::toString() const {
    if (isBottom_) return "Bottom";
    std::string out = "[";
    out += lower_.has_value() ? lower_->toString() : "-inf";
    out += ", ";
    out += upper_.has_value() ? upper_->toString() : "+inf";
    out += "]";
    return out;
}

// ============================================================================
// BoolDomain
// ============================================================================

BoolDomain boolFromConstant(bool value) {
    return value ? BoolDomain::True : BoolDomain::False;
}

BoolDomain boolNot(BoolDomain a) {
    switch (a) {
        case BoolDomain::Bottom: return BoolDomain::Bottom;
        case BoolDomain::False: return BoolDomain::True;
        case BoolDomain::True: return BoolDomain::False;
        case BoolDomain::Unknown: return BoolDomain::Unknown;
    }
    return BoolDomain::Unknown;
}

BoolDomain boolAnd(BoolDomain a, BoolDomain b) {
    if (a == BoolDomain::Bottom || b == BoolDomain::Bottom) return BoolDomain::Bottom;
    if (a == BoolDomain::False || b == BoolDomain::False) return BoolDomain::False;
    if (a == BoolDomain::True && b == BoolDomain::True) return BoolDomain::True;
    return BoolDomain::Unknown;
}

BoolDomain boolOr(BoolDomain a, BoolDomain b) {
    if (a == BoolDomain::Bottom || b == BoolDomain::Bottom) return BoolDomain::Bottom;
    if (a == BoolDomain::True || b == BoolDomain::True) return BoolDomain::True;
    if (a == BoolDomain::False && b == BoolDomain::False) return BoolDomain::False;
    return BoolDomain::Unknown;
}

BoolDomain boolEqual(BoolDomain a, BoolDomain b) {
    if (a == BoolDomain::Bottom || b == BoolDomain::Bottom) return BoolDomain::Bottom;
    if (a == BoolDomain::Unknown || b == BoolDomain::Unknown) return BoolDomain::Unknown;
    return (a == b) ? BoolDomain::True : BoolDomain::False;
}

BoolDomain boolNotEqual(BoolDomain a, BoolDomain b) {
    return boolNot(boolEqual(a, b));
}

BoolDomain boolJoin(BoolDomain a, BoolDomain b) {
    if (a == BoolDomain::Bottom) return b;
    if (b == BoolDomain::Bottom) return a;
    if (a == b) return a;
    return BoolDomain::Unknown;
}

BoolDomain boolMeet(BoolDomain a, BoolDomain b) {
    if (a == BoolDomain::Unknown) return b;
    if (b == BoolDomain::Unknown) return a;
    if (a == b) return a;
    return BoolDomain::Bottom;
}

// ============================================================================
// AbstractValue
// ============================================================================

AbstractValue AbstractValue::fromInt(IntInterval interval) {
    return AbstractValue{std::move(interval)};
}

AbstractValue AbstractValue::fromBool(BoolDomain value) {
    return AbstractValue{value};
}

bool AbstractValue::isInt() const {
    return std::holds_alternative<IntInterval>(storage);
}

bool AbstractValue::isBool() const {
    return std::holds_alternative<BoolDomain>(storage);
}

bool AbstractValue::isBottom() const {
    if (isInt()) return std::get<IntInterval>(storage).isBottom();
    return std::get<BoolDomain>(storage) == BoolDomain::Bottom;
}

const IntInterval& AbstractValue::asInt() const {
    return std::get<IntInterval>(storage);
}

BoolDomain AbstractValue::asBool() const {
    return std::get<BoolDomain>(storage);
}

std::optional<AbstractValue> AbstractValue::join(const AbstractValue& a, const AbstractValue& b) {
    if (a.isInt() && b.isInt()) {
        return AbstractValue::fromInt(IntInterval::join(a.asInt(), b.asInt()));
    }
    if (a.isBool() && b.isBool()) {
        return AbstractValue::fromBool(boolJoin(a.asBool(), b.asBool()));
    }
    return std::nullopt;
}

std::optional<AbstractValue> AbstractValue::meet(const AbstractValue& a, const AbstractValue& b) {
    if (a.isInt() && b.isInt()) {
        return AbstractValue::fromInt(IntInterval::meet(a.asInt(), b.asInt()));
    }
    if (a.isBool() && b.isBool()) {
        return AbstractValue::fromBool(boolMeet(a.asBool(), b.asBool()));
    }
    return std::nullopt;
}

// ============================================================================
// Proof & Checked Safety Interfaces
// ============================================================================

ProofResult proofFromBoolDomain(BoolDomain b) {
    switch (b) {
        case BoolDomain::Bottom: return ProofResult::Proven;
        case BoolDomain::True: return ProofResult::Proven;
        case BoolDomain::False: return ProofResult::Disproven;
        case BoolDomain::Unknown: return ProofResult::Unknown;
    }
    return ProofResult::Unknown;
}

BoolDomain boolDomainFromProof(ProofResult p) {
    switch (p) {
        case ProofResult::Proven: return BoolDomain::True;
        case ProofResult::Disproven: return BoolDomain::False;
        case ProofResult::Unknown: return BoolDomain::Unknown;
    }
    return BoolDomain::Unknown;
}

ProofResult proveLess(const IntInterval& a, const IntInterval& b) {
    if (a.isBottom() || b.isBottom()) return ProofResult::Proven;
    if (a.upper().has_value() && b.lower().has_value() && *a.upper() < *b.lower()) {
        return ProofResult::Proven;
    }
    if (a.lower().has_value() && b.upper().has_value() && *a.lower() >= *b.upper()) {
        return ProofResult::Disproven;
    }
    return ProofResult::Unknown;
}

ProofResult proveLessEqual(const IntInterval& a, const IntInterval& b) {
    if (a.isBottom() || b.isBottom()) return ProofResult::Proven;
    if (a.upper().has_value() && b.lower().has_value() && *a.upper() <= *b.lower()) {
        return ProofResult::Proven;
    }
    if (a.lower().has_value() && b.upper().has_value() && *a.lower() > *b.upper()) {
        return ProofResult::Disproven;
    }
    return ProofResult::Unknown;
}

ProofResult proveGreater(const IntInterval& a, const IntInterval& b) {
    return proveLess(b, a);
}

ProofResult proveGreaterEqual(const IntInterval& a, const IntInterval& b) {
    return proveLessEqual(b, a);
}

ProofResult proveEqual(const IntInterval& a, const IntInterval& b) {
    if (a.isBottom() || b.isBottom()) return ProofResult::Proven;
    if (a.isConstant() && b.isConstant()) {
        return (*a.lower() == *b.lower()) ? ProofResult::Proven : ProofResult::Disproven;
    }
    if (IntInterval::meet(a, b).isBottom()) {
        return ProofResult::Disproven;
    }
    return ProofResult::Unknown;
}

ProofResult proveNotEqual(const IntInterval& a, const IntInterval& b) {
    const ProofResult eq = proveEqual(a, b);
    if (a.isBottom() || b.isBottom()) return ProofResult::Proven;
    if (eq == ProofResult::Proven) return ProofResult::Disproven;
    if (eq == ProofResult::Disproven) return ProofResult::Proven;
    return ProofResult::Unknown;
}

ProofResult proveInRange(const IntInterval& value,
                         const IntInterval& lowerBound,
                         const IntInterval& upperBound,
                         bool inclusive) {
    if (value.isBottom() || lowerBound.isBottom() || upperBound.isBottom()) {
        return ProofResult::Proven;
    }
    const ProofResult lowerOk = proveGreaterEqual(value, lowerBound);
    const ProofResult upperOk =
        inclusive ? proveLessEqual(value, upperBound) : proveLess(value, upperBound);
    return proofFromBoolDomain(boolAnd(boolDomainFromProof(lowerOk), boolDomainFromProof(upperOk)));
}

CheckedIntResult classifyCheckedResult(const IntInterval& exactMathRange,
                                       const IntInterval& targetRange) {
    if (exactMathRange.isBottom()) {
        return CheckedIntResult{IntInterval::bottom(), SafetyResult::ProvenSafe, IntInterval::bottom()};
    }

    const IntInterval normalRange = IntInterval::meet(exactMathRange, targetRange);
    SafetyResult safety = SafetyResult::Unknown;
    if (targetRange.contains(exactMathRange)) {
        safety = SafetyResult::ProvenSafe;
    } else if (normalRange.isBottom()) {
        safety = SafetyResult::ProvenFailure;
    } else {
        safety = SafetyResult::Unknown;
    }

    return CheckedIntResult{exactMathRange, safety, normalRange};
}

CheckedIntResult checkedNeg(const IntInterval& a, const IntInterval& targetRange) {
    return classifyCheckedResult(IntInterval::neg(a), targetRange);
}

CheckedIntResult checkedAdd(const IntInterval& a,
                            const IntInterval& b,
                            const IntInterval& targetRange) {
    return classifyCheckedResult(IntInterval::add(a, b), targetRange);
}

CheckedIntResult checkedSub(const IntInterval& a,
                            const IntInterval& b,
                            const IntInterval& targetRange) {
    return classifyCheckedResult(IntInterval::sub(a, b), targetRange);
}

CheckedIntResult checkedMul(const IntInterval& a,
                            const IntInterval& b,
                            const IntInterval& targetRange) {
    return classifyCheckedResult(IntInterval::mul(a, b), targetRange);
}

}  // namespace yurion
