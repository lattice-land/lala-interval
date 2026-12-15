// ediv.hpp -- Propagator for the constraint x = y / z where `/` is the
// Euclidean integer division, with z != 0. Euclidean division is defined by
//   y = x*z + r  with  0 <= r < |z|   (the remainder is never negative),
// which gives x = floor(y/z) when z > 0 and x = ceil(y/z) when z < 0.
//
// ediv(x, y, z) contracts the three intervals in one pass:
//   * z is split into its positive slice ([1, zu]) and negative slice
//     ([zl, -1]). Within each slice, the feasible values of z form a
//     contiguous range that is computed exactly from x and y.
//   * y and x are then narrowed to the hull of their feasible values over
//     the two (already narrowed) slices.
// If the constraint is unsatisfiable (e.g. z = [0,0]), the three intervals
// are all set empty.
//
// The negative slice is handled through the identity
//   ediv(y, z) = -ediv(y, -z)        (since ceil(y/z) = -floor(y/(-z)))
// which reduces it to the positive-slice solver applied to (-x, y, -z).
//
// Interval bounds are `int`; all internal arithmetic is performed on 64-bit
// integers, so no intermediate computation can overflow.

#pragma once

#include <algorithm>

// Closed integer interval [lb, ub]; empty iff lb > ub.
// (Guarded so that the propagator headers can be included together.)
#ifndef LLM_CP_ITV
#define LLM_CP_ITV
struct Itv {
  int lb;
  int ub;
  bool empty() const { return lb > ub; }
};
#endif

namespace ediv_detail {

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

// For z >= 1, Euclidean division is the floor division and, uniformly in
// the sign of x,
//   ediv(y, z) = x  <=>  y in [x*z, x*z + (z-1)] = [ymin(x,z), ymax(x,z)].
// These intervals are adjacent for consecutive x, hence
//   ediv(y, z) in [xl, xu]  <=>  ymin(xl, z) <= y <= ymax(xu, z).
inline ll ymin(ll x, ll z) { return x * z; }
inline ll ymax(ll x, ll z) { return (x + 1) * z - 1; }

// Result of propagating on one sign-slice of z.
struct Slice {
  ll zl, zu, yl, yu, xl, xu;
  bool feasible;
};

// Propagates x = floor(y/z) with x in [xl,xu], y in [yl,yu], z in [zl,zu],
// under the assumption 1 <= zl <= zu.
inline Slice solve_pos(ll xl, ll xu, ll yl, ll yu, ll zl, ll zu) {
  Slice s;
  s.feasible = false;
  // z is feasible iff [ymin(xl,z), ymax(xu,z)] meets [yl,yu]. Each of the
  // two inequalities is linear in z, so the feasible z form a single
  // contiguous range, computed exactly. Unlike the truncated division, the
  // coefficients xl and xu+1 can be 0, in which case the inequality holds
  // for either every z or no z.
  if (xl > 0) {         // ymin(xl,z) <= yu  <=>  xl*z <= yu
    zu = std::min(zu, fdiv(yu, xl));
  } else if (xl < 0) {
    zl = std::max(zl, cdiv(yu, xl));
  } else if (yu < 0) {  // xl = 0: need 0 <= yu
    return s;
  }
  if (xu >= 0) {        // ymax(xu,z) >= yl  <=>  (xu+1)*z >= yl + 1
    zl = std::max(zl, cdiv(yl + 1, xu + 1));
  } else if (xu < -1) {
    zu = std::min(zu, fdiv(yl + 1, xu + 1));
  } else if (yl >= 0) { // xu = -1: need -1 >= yl
    return s;
  }
  s.feasible = zl <= zu;
  if (!s.feasible) { return s; }
  s.zl = zl;
  s.zu = zu;
  // ymin and ymax are monotone in z, so their extrema over [zl,zu] are
  // reached at the endpoints.
  s.yl = std::max(yl, std::min(ymin(xl, zl), ymin(xl, zu)));
  s.yu = std::min(yu, std::max(ymax(xu, zl), ymax(xu, zu)));
  // floor(y/z) is monotone in y and in z on this box, so its extrema are
  // reached at the four corners.
  ll c1 = fdiv(s.yl, zl), c2 = fdiv(s.yl, zu);
  ll c3 = fdiv(s.yu, zl), c4 = fdiv(s.yu, zu);
  s.xl = std::max(xl, std::min(std::min(c1, c2), std::min(c3, c4)));
  s.xu = std::min(xu, std::max(std::max(c1, c2), std::max(c3, c4)));
  return s;
}

} // namespace ediv_detail

// Contracts x, y, z for the constraint x = y / z (Euclidean integer
// division, z != 0). Sets all three intervals empty when unsatisfiable.
inline void ediv(Itv& x, Itv& y, Itv& z) {
  using namespace ediv_detail;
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
  // Negative slice z <= -1, through ediv(y,z) = -ediv(y,-z): solve the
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
