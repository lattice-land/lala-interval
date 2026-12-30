// Copyright 2026 Pierre Talbot

#ifndef LALA_INTERVAL_ZARITH_HPP
#define LALA_INTERVAL_ZARITH_HPP

#include <limits>
#include <type_traits>
#include "battery/utility.hpp"

namespace lala {

template <class VT>
struct BoundedArithmetic
{
  constexpr static const bool has_infinities = false;

  CUDA INLINE static constexpr VT inf() { return battery::limits<VT>::inf(); }
  CUDA INLINE static constexpr VT neg_inf() { return battery::limits<VT>::neg_inf(); }

  // Largest finite element representable: `inf() - 1` for the integer types, 2^24 - 1 for `float` and 2^53 - 1 for `double`.
  CUDA INLINE static constexpr VT largest() {
    if constexpr(std::is_floating_point_v<VT>) { return VT{2} / std::numeric_limits<VT>::epsilon() - VT{1}; }
    else { return inf() - VT{1}; }
  }

  // Smallest finite element representable, symmetric with `largest()`.
  CUDA INLINE static constexpr VT smallest() { return -largest(); }

  // The integer `floor((l + u) / 2)` without intermediate overflow.
  // Precondition: `l <= u`.
  CUDA INLINE static constexpr VT midpoint(VT l, VT u) {
    if constexpr(std::is_floating_point_v<VT>) { return l + battery::fdiv<VT>(u - l, VT{2}); }
    else { return battery::midpoint(l, u); }
  }

  CUDA INLINE static constexpr VT clamp_lb(VT r) { return r; }
  CUDA INLINE static constexpr VT clamp_ub(VT r) { return r; }
  CUDA INLINE static constexpr VT neg(VT a) { return -a; }
  CUDA INLINE static constexpr VT inc(VT a) { return a + VT{1}; }
  CUDA INLINE static constexpr VT dec(VT a) { return a - VT{1}; }
  CUDA INLINE static constexpr VT add(VT a, VT b) { return a + b; }
  CUDA INLINE static constexpr VT sub(VT a, VT b) { return a - b; }
  CUDA INLINE static constexpr VT mul(VT a, VT b) { return a * b; }
  CUDA INLINE static constexpr VT fdiv(VT a, VT b) { return battery::fdiv<VT>(a, b); }
  CUDA INLINE static constexpr VT cdiv(VT a, VT b) { return battery::cdiv<VT>(a, b); }
  CUDA INLINE static constexpr VT tdiv(VT a, VT b) { return battery::tdiv<VT>(a, b); }
};

template <class VT>
struct InfinityArithmetic
{
  static_assert(std::is_integral_v<VT>, "InfinityArithmetic requires VT to be an integer type.");
  constexpr static const bool has_infinities = true;

  CUDA INLINE static constexpr VT inf() { return battery::limits<VT>::inf(); }
  CUDA INLINE static constexpr VT neg_inf() { return battery::limits<VT>::neg_inf(); }

  // Largest finite element representable (`inf()` is reserved for positive infinity).
  CUDA INLINE static constexpr VT largest() { return inf() - VT{1}; }

  // Smallest finite element representable (`neg_inf()` is reserved for negative infinity).
  // Note that it is symmetric with `largest()`, hence `neg_inf() + 1` is always normalized to `neg_inf()` in the operations below (with `saturate`).
  CUDA INLINE static constexpr VT smallest() { return -largest(); }

  // The integer `floor((l + u) / 2)` without intermediate overflow.
  // Precondition: `l <= u`, and both are finite.
  CUDA INLINE static constexpr VT midpoint(VT l, VT u) { return battery::midpoint(l, u); }

  CUDA INLINE static constexpr VT saturate(VT r) { return r == smallest() - 1 ? neg_inf() : r; }

  // Lower bound computed from non-empty inputs: inf() can only come from an overflow, so it is converted to largest().
  // E.g., with `int`, [2^30, 2^30] + [2^30, 2^30] = [2^31, 2^31] saturates to [inf(), inf()], which is the empty interval.
  // For soundness, we want [2^31-2, inf()] instead.
  CUDA INLINE static constexpr VT clamp_lb(VT r) { return battery::min(r, largest()); }

  // Upper bound computed from non-empty inputs: neg_inf() can only come from an overflow, so it is converted to smallest().
  CUDA INLINE static constexpr VT clamp_ub(VT r) { return battery::max(r, smallest()); }

  // Precondition: a == inf() || a == neg_inf()
  CUDA INLINE static constexpr VT negate_inf(VT a) {
    return ~a;
  }

  // There are three cases depending on the nature of `a`:
  // * Bounded: `-a`.
  // * Infinity: `inf()` if `a == neg_inf()`, `neg_inf()` if `a == inf()`.
  CUDA INLINE static constexpr VT neg(VT a) {
    return a == inf() || a == neg_inf() ? negate_inf(a) : static_cast<VT>(-a);
  }

  // Same semantics as `add(a, VT{1})` but faster.
  CUDA INLINE static constexpr VT inc(VT a) {
    return (a == inf() || a == neg_inf()) ? a : a + VT{1};
  }

  // Same semantics as `add(a, VT{-1})` but faster.
  CUDA INLINE static constexpr VT dec(VT a) {
    return (a == inf() || a == neg_inf()) ? a : saturate(a - VT{1});
  }

  // Saturating addition with infinity-aware semantics.
  // There are two cases depending on the nature of `a` and `b`:
  // * Bounded: saturating addition `a + b`.
  // * Infinity: `a` if `a == inf() || a == neg_inf()`, `b` otherwise.
  // Note: this operator is not commutative for opposite infinite values (however, this can only happen in the addition propagator if an input interval is empty).
  CUDA INLINE static constexpr VT add(VT a, VT b) {
    if(a != inf() && a != neg_inf() && b != inf() && b != neg_inf()) {
      return saturate(battery::saturating_add(a, b));
    }
    return (a == inf() || a == neg_inf()) ? a : b;
  }

  // Saturating subtraction with infinity-aware semantics.
  // There are three cases depending on the nature of `a` and `b`:
  // * Bounded: saturating subtraction `a - b`
  // * Infinity: `a` if `a == inf() || a == neg_inf()`, `-b` otherwise.
  CUDA INLINE static constexpr VT sub(VT a, VT b) {
    if(a != inf() && a != neg_inf() && b != inf() && b != neg_inf()) {
      return saturate(battery::saturating_sub(a, b));
    }
    return (a == inf() || a == neg_inf()) ? a : negate_inf(b);
  }

  // Saturating multiplication with infinity-aware semantics.
  // There are three cases depending on the nature of `a` and `b`:
  // * Bounded: saturating multiplication `a * b`
  // * Infinity: `0` if `a == 0 || b == 0`, `inf()` if `a` and `b` are of the same sign, `neg_inf()` otherwise.
  CUDA INLINE static constexpr VT mul(VT a, VT b) {
    if(a != inf() && a != neg_inf() && b != inf() && b != neg_inf()) {
      return saturate(battery::saturating_mul(a, b));
    }
    if(a == VT{0} || b == VT{0}) { return VT{0}; }
    return battery::same_sign(a, b) ? inf() : neg_inf();
  }

  // Floor division floor(a/b) with infinity-aware semantics.
  // Precondition: b != 0.
  // There are two cases depending on the nature of `a` and `b`:
  // * Bounded: `battery::fdiv(a, b)`.
  // * Infinity:
  //     * If `b == inf()`, then `a < 0 ? -1 : 0`.
  //     * If `b == neg_inf()`, then `a > 0 ? -1 : 0`.
  //     * Otherwise `b > 0 ? a : -a`.
  CUDA INLINE static constexpr VT fdiv(VT a, VT b) {
    assert(b != VT{0});
    if(a != inf() && a != neg_inf() && b != inf() && b != neg_inf()) {
      return battery::fdiv<VT>(a, b);
    }
    if(b == inf()) { return a < VT{0} ? VT{-1} : VT{0}; }
    if(b == neg_inf()) { return a > VT{0} ? VT{-1} : VT{0}; }
    return b > VT{0} ? a : negate_inf(a);
  }

  // Ceiling division ceil(a/b) with infinity-aware semantics.
  // Precondition: b != 0.
  // There are two cases depending on the nature of `a` and `b`:
  // * Bounded: `battery::cdiv(a, b)`.
  // * Infinity:
  //     * If `b == inf()`, then `a > 0 ? 1 : 0`.
  //     * If `b == neg_inf()`, then `a < 0 ? 1 : 0`.
  //     * Otherwise `b > 0 ? a : -a`.
  CUDA INLINE static constexpr VT cdiv(VT a, VT b) {
    assert(b != VT{0});
    if(a != inf() && a != neg_inf() && b != inf() && b != neg_inf()) {
      return battery::cdiv<VT>(a, b);
    }
    if(b == inf()) { return a > VT{0} ? VT{1} : VT{0}; }
    if(b == neg_inf()) { return a < VT{0} ? VT{1} : VT{0}; }
    return b > VT{0} ? a : negate_inf(a);
  }

  // Truncating division trunc(a/b) with infinity-aware semantics.
  // Precondition: b != 0.
  // There are two cases depending on the nature of `a` and `b`:
  // * Bounded: `battery::tdiv(a, b)`.
  // * Infinity:
  //     * If `b == inf() || b == neg_inf()`, then `0`.
  //     * Otherwise `b > 0 ? a : -a`.
  CUDA INLINE static constexpr VT tdiv(VT a, VT b) {
    assert(b != VT{0});
    if(a != inf() && a != neg_inf() && b != inf() && b != neg_inf()) {
      return battery::tdiv<VT>(a, b);
    }
    if(b == inf() || b == neg_inf()) { return VT{0}; }
    return b > VT{0} ? a : negate_inf(a);
  }
};

// Floating-point numbers used as integers.
// Why? Some architectures have more floating-point cores than integer cores, hence it might be computationally interesting to use them, even if the problem is discrete.
// Limitation: only integers in the open interval (-2^24, 2^24) (for `float`) and (-2^53, 2^53) (for `double`) can be exactly represented.
// Anything falling outside of those intervals will be mapped to -inf or inf.
// Note: Edge values such as 2^24 are mapped to infinity, because with round-to-nearest, 2^24 + 1 is rounded to 2^24, so they cannot be distinguished.
template <class VT>
  requires std::is_floating_point_v<VT>
struct InfinityArithmetic<VT>
{
  constexpr static const bool has_infinities = true;

  CUDA INLINE static constexpr VT inf() { return battery::limits<VT>::inf(); }
  CUDA INLINE static constexpr VT neg_inf() { return battery::limits<VT>::neg_inf(); }

  // Smallest finite element representable: -(2^24 - 1) for `float` and -(2^53 - 1) for `double`.
  CUDA INLINE static constexpr VT smallest() { return -largest(); }

  // Largest finite element representable: 2^24 - 1 for `float` and 2^53 - 1 for `double`.
  CUDA INLINE static constexpr VT largest() { return VT{2} / std::numeric_limits<VT>::epsilon() - VT{1}; }

  // The integer `floor((l + u) / 2)` without intermediate overflow.
  // `u - l` might be rounded if it is greater than 2^53, but the result is an integer in `[l, u)` if `l < u`.
  // Precondition: `l <= u`, and both are finite.
  CUDA INLINE static constexpr VT midpoint(VT l, VT u) { return l + battery::fdiv<VT>(u - l, VT{2}); }

  // Maps `r` to the closest infinity if `|r| >= M` with `M` the number of integers representable in the underlying type.
  // Sound because rounding is monotone and M is representable: if the exact result `e` is such that `|e| < M` then `r == e`, otherwise `|r| >= M`.
  CUDA INLINE static constexpr VT saturate(VT r) {
    constexpr VT M = VT{2} / std::numeric_limits<VT>::epsilon();
    return r >= M ? inf() : (r <= -M ? neg_inf() : r);
  }

  // Lower bound computed from non-empty inputs: inf() can only come from an overflow, so it is converted to largest().
  CUDA INLINE static constexpr VT clamp_lb(VT r) { return battery::min(r, largest()); }

  // Upper bound computed from non-empty inputs: neg_inf() can only come from an overflow, so it is converted to smallest().
  CUDA INLINE static constexpr VT clamp_ub(VT r) { return battery::max(r, smallest()); }

  CUDA INLINE static constexpr VT neg(VT a) {
    return -a;
  }

  // Same semantics as `add(a, VT{1})` but faster.
  CUDA INLINE static constexpr VT inc(VT a) {
    return saturate(a + VT{1});
  }

  // Same semantics as `add(a, VT{-1})` but faster.
  CUDA INLINE static constexpr VT dec(VT a) {
    return saturate(a + VT{-1});
  }

  // Addition with infinity-aware semantics.
  CUDA INLINE static constexpr VT add(VT a, VT b) {
    return (a == inf() || a == neg_inf()) ? a : saturate(a + b);
  }

  // Subtraction with infinity-aware semantics.
  CUDA INLINE static constexpr VT sub(VT a, VT b) {
    return (a == inf() || a == neg_inf()) ? a : saturate(a - b);
  }

  // Multiplication with infinity-aware semantics.
  CUDA INLINE static constexpr VT mul(VT a, VT b) {
    if(a == VT{0} || b == VT{0}) { return VT{0}; }
    return saturate(a * b);
  }

  // Floor division floor(a/b) with infinity-aware semantics.
  // Precondition: b != 0.
  CUDA INLINE static constexpr VT fdiv(VT a, VT b) {
    assert(b != VT{0});
    if(b == inf()) { return a < VT{0} ? VT{-1} : VT{0}; }
    if(b == neg_inf()) { return a > VT{0} ? VT{-1} : VT{0}; }
    return battery::fdiv<VT>(a, b);
  }

  // Ceiling division ceil(a/b) with infinity-aware semantics.
  // Precondition: b != 0.
  CUDA INLINE static constexpr VT cdiv(VT a, VT b) {
    assert(b != VT{0});
    if(b == inf()) { return a > VT{0} ? VT{1} : VT{0}; }
    if(b == neg_inf()) { return a < VT{0} ? VT{1} : VT{0}; }
    return battery::cdiv<VT>(a, b);
  }

  // Truncating division trunc(a/b) with infinity-aware semantics.
  // Precondition: b != 0.
  CUDA INLINE static constexpr VT tdiv(VT a, VT b) {
    assert(b != VT{0});
    if(b == inf() || b == neg_inf()) { return VT{0}; }
    return battery::tdiv<VT>(a, b);
  }
};

} // namespace lala
#endif
