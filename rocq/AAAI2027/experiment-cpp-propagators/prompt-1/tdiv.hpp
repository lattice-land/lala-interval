// tdiv.hpp -- Propagator for the constraint x = y / z where `/` is the
// integer division truncated toward zero (C/C++ semantics), with z != 0.
//
// tdiv(x, y, z) contracts the three intervals in one pass:
//   * z is split into its positive slice ([1, zu]) and negative slice
//     ([zl, -1]). Within each slice, the feasible values of z form a
//     contiguous range that is computed exactly from x and y.
//   * y and x are then narrowed to the hull of their feasible values over
//     the two (already narrowed) slices.
// If the constraint is unsatisfiable (e.g. z = [0,0]), the three intervals
// are all set empty.
//
// The negative slice is handled through the identity
//   trunc(y/z) = -trunc(y/(-z))
// which reduces it to the positive-slice solver applied to (-x, y, -z).
//
// Interval bounds are `int`; all internal arithmetic is performed on 64-bit
// integers, so no intermediate computation can overflow.

#pragma once

#include <algorithm>

// Closed integer interval [lb, ub]; empty iff lb > ub.
struct Itv {
  int lb;
  int ub;
  bool empty() const { return lb > ub; }
};

namespace tdiv_detail {

using ll = long long;

// floor(a/b) and ceil(a/b) for b != 0 (built-in `/` truncates toward zero).
inline ll fdiv(ll a, ll b) {
  ll q = a / b;
  return (a % b != 0 && ((a < 0) != (b < 0))) ? q - 1 : q;
}
inline ll cdiv(ll a, ll b) {
  ll q = a / b;
  return (a % b != 0 && ((a < 0) == (b < 0))) ? q + 1 : q;
}

// For z >= 1, trunc(y/z) = x  <=>  y in [ymin(x,z), ymax(x,z)] with
//   x > 0: y in [x*z, x*z + (z-1)]      x < 0: y in [x*z - (z-1), x*z]
//   x = 0: y in [-(z-1), z-1]
// These intervals are adjacent for consecutive x, hence
//   trunc(y/z) in [xl, xu]  <=>  ymin(xl, z) <= y <= ymax(xu, z).
inline ll ymin(ll x, ll z) { return x > 0 ? x * z : (x - 1) * z + 1; }
inline ll ymax(ll x, ll z) { return x >= 0 ? (x + 1) * z - 1 : x * z; }

// Result of propagating on one sign-slice of z.
struct Slice {
  ll zl, zu, yl, yu, xl, xu;
  bool feasible;
};

// Propagates x = trunc(y/z) with x in [xl,xu], y in [yl,yu], z in [zl,zu],
// under the assumption 1 <= zl <= zu.
inline Slice solve_pos(ll xl, ll xu, ll yl, ll yu, ll zl, ll zu) {
  Slice s;
  // z is feasible iff [ymin(xl,z), ymax(xu,z)] meets [yl,yu]. Each of the
  // two inequalities is linear in z with a coefficient of known sign, so the
  // feasible z form a single contiguous range, computed exactly.
  if (xl > 0) {  // ymin(xl,z) <= yu  <=>  xl*z <= yu
    zu = std::min(zu, fdiv(yu, xl));
  } else {       // ymin(xl,z) <= yu  <=>  (xl-1)*z <= yu - 1, with xl-1 < 0
    zl = std::max(zl, cdiv(yu - 1, xl - 1));
  }
  if (xu >= 0) { // ymax(xu,z) >= yl  <=>  (xu+1)*z >= yl + 1
    zl = std::max(zl, cdiv(yl + 1, xu + 1));
  } else {       // ymax(xu,z) >= yl  <=>  xu*z >= yl, with xu < 0
    zu = std::min(zu, fdiv(yl, xu));
  }
  s.feasible = zl <= zu;
  if (!s.feasible) { return s; }
  s.zl = zl;
  s.zu = zu;
  // ymin and ymax are monotone in z, so their extrema over [zl,zu] are
  // reached at the endpoints.
  s.yl = std::max(yl, std::min(ymin(xl, zl), ymin(xl, zu)));
  s.yu = std::min(yu, std::max(ymax(xu, zl), ymax(xu, zu)));
  // trunc(y/z) is monotone in y and in z on this box, so its extrema are
  // reached at the four corners.
  ll c1 = s.yl / zl, c2 = s.yl / zu, c3 = s.yu / zl, c4 = s.yu / zu;
  s.xl = std::max(xl, std::min(std::min(c1, c2), std::min(c3, c4)));
  s.xu = std::min(xu, std::max(std::max(c1, c2), std::max(c3, c4)));
  return s;
}

} // namespace tdiv_detail

// Contracts x, y, z for the constraint x = y / z (truncated integer
// division, z != 0). Sets all three intervals empty when unsatisfiable.
inline void tdiv(Itv& x, Itv& y, Itv& z) {
  using namespace tdiv_detail;
  if (x.empty() || y.empty() || z.empty()) {
    x = {1, 0}; y = {1, 0}; z = {1, 0};
    return;
  }
  // Positive slice z >= 1.
  Slice pos;
  pos.feasible = false;
  if (z.ub >= 1) {
    pos = solve_pos(x.lb, x.ub, y.lb, y.ub, std::max(z.lb, 1), z.ub);
  }
  // Negative slice z <= -1, through trunc(y/z) = -trunc(y/(-z)): solve the
  // positive-slice problem on (-x, y, -z) and mirror the result back.
  Slice neg;
  neg.feasible = false;
  if (z.lb <= -1) {
    neg = solve_pos(-ll(x.ub), -ll(x.lb), y.lb, y.ub,
                    -ll(std::min(z.ub, -1)), -ll(z.lb));
    if (neg.feasible) {
      ll t;
      t = neg.zl; neg.zl = -neg.zu; neg.zu = -t;
      t = neg.xl; neg.xl = -neg.xu; neg.xu = -t;
    }
  }
  if (!pos.feasible && !neg.feasible) {
    x = {1, 0}; y = {1, 0}; z = {1, 0};
    return;
  }
  // Hull of the two slices; every bound below lies inside its input
  // interval, so the casts back to int are safe.
  const Slice& lo = neg.feasible ? neg : pos;
  const Slice& hi = pos.feasible ? pos : neg;
  x = { int(std::min(lo.xl, hi.xl)), int(std::max(lo.xu, hi.xu)) };
  y = { int(std::min(lo.yl, hi.yl)), int(std::max(lo.yu, hi.yu)) };
  z = { int(lo.zl), int(hi.zu) };
}
