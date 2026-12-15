// div.hpp -- Propagators for the constraint x = y / z, for the four integer
// division roundings, with z != 0:
//   tdiv: truncated division  (rounds toward zero, C/C++ `/`)
//   fdiv: floor division      (rounds toward -infinity)
//   cdiv: ceiling division    (rounds toward +infinity)
//   ediv: Euclidean division  (y = x*z + r with 0 <= r < |z|, i.e. the
//                              remainder is never negative; equals floor
//                              division for z > 0 and ceiling for z < 0)
//
// Each propagator contracts the three intervals in one pass:
//   * z is split into its positive slice ([1, zu]) and negative slice
//     ([zl, -1]). Within each slice, the feasible values of z form a
//     contiguous range that is computed exactly from x and y; y and x are
//     then narrowed to the hull of their feasible values over the narrowed
//     slice.
//   * The results of the two slices are hulled together. If the constraint
//     is unsatisfiable (e.g. z = [0,0]), the three intervals are set empty.
//
// Only two positive-slice solvers are needed (truncated and floor); every
// other case reduces to them through the mirror identities
//   trunc(y/z) = -trunc(y/(-z))        floor(y/z) = floor((-y)/(-z))
//   ceil(y/z)  = -floor((-y)/z)        ceil(y/z)  = -floor(y/(-z))
// applied by negating the intervals of x, y and/or z.
//
// Interval bounds are `int`; all internal arithmetic is performed on 64-bit
// integers, so no intermediate computation can overflow.

#pragma once

#include <algorithm>

// Closed integer interval [lb, ub]; empty iff lb > ub.
#ifndef LLM_CP_ITV
#define LLM_CP_ITV
struct Itv {
  int lb;
  int ub;
  bool empty() const { return lb > ub; }
};
#endif

namespace div_detail {

using ll = long long;

// floor(a/b) and ceil(a/b) for b != 0 (built-in `/` truncates toward zero).
inline ll floor_div(ll a, ll b) {
  ll q = a / b;
  return (a % b != 0 && ((a < 0) != (b < 0))) ? q - 1 : q;
}
inline ll ceil_div(ll a, ll b) {
  ll q = a / b;
  return (a % b != 0 && ((a < 0) == (b < 0))) ? q + 1 : q;
}

// [lo, hi] := -[lo, hi]
inline void mirror(ll& lo, ll& hi) {
  ll t = lo;
  lo = -hi;
  hi = -t;
}

// Result of propagating on one sign-slice of z.
struct Slice {
  ll zl, zu, yl, yu, xl, xu;
  bool feasible;
};

// ---------------------------------------------------------------- truncated
// For z >= 1, trunc(y/z) = x  <=>  y in [tymin(x,z), tymax(x,z)] with
//   x > 0: y in [x*z, x*z + (z-1)]      x < 0: y in [x*z - (z-1), x*z]
//   x = 0: y in [-(z-1), z-1]
// These intervals are adjacent for consecutive x, hence
//   trunc(y/z) in [xl, xu]  <=>  tymin(xl, z) <= y <= tymax(xu, z).
inline ll tymin(ll x, ll z) { return x > 0 ? x * z : (x - 1) * z + 1; }
inline ll tymax(ll x, ll z) { return x >= 0 ? (x + 1) * z - 1 : x * z; }

// Propagates x = trunc(y/z) with x in [xl,xu], y in [yl,yu], z in [zl,zu],
// under the assumption 1 <= zl <= zu.
inline Slice solve_trunc_pos(ll xl, ll xu, ll yl, ll yu, ll zl, ll zu) {
  Slice s;
  // z is feasible iff [tymin(xl,z), tymax(xu,z)] meets [yl,yu]. Each of the
  // two inequalities is linear in z with a coefficient of known nonzero
  // sign, so the feasible z form a single contiguous range, computed exactly.
  if (xl > 0) {  // tymin(xl,z) <= yu  <=>  xl*z <= yu
    zu = std::min(zu, floor_div(yu, xl));
  } else {       // tymin(xl,z) <= yu  <=>  (xl-1)*z <= yu - 1, with xl-1 < 0
    zl = std::max(zl, ceil_div(yu - 1, xl - 1));
  }
  if (xu >= 0) { // tymax(xu,z) >= yl  <=>  (xu+1)*z >= yl + 1
    zl = std::max(zl, ceil_div(yl + 1, xu + 1));
  } else {       // tymax(xu,z) >= yl  <=>  xu*z >= yl, with xu < 0
    zu = std::min(zu, floor_div(yl, xu));
  }
  s.feasible = zl <= zu;
  if (!s.feasible) { return s; }
  s.zl = zl;
  s.zu = zu;
  // tymin and tymax are monotone in z, so their extrema over [zl,zu] are
  // reached at the endpoints.
  s.yl = std::max(yl, std::min(tymin(xl, zl), tymin(xl, zu)));
  s.yu = std::min(yu, std::max(tymax(xu, zl), tymax(xu, zu)));
  // trunc(y/z) is monotone in y and in z on this box, so its extrema are
  // reached at the four corners.
  ll c1 = s.yl / zl, c2 = s.yl / zu, c3 = s.yu / zl, c4 = s.yu / zu;
  s.xl = std::max(xl, std::min(std::min(c1, c2), std::min(c3, c4)));
  s.xu = std::min(xu, std::max(std::max(c1, c2), std::max(c3, c4)));
  return s;
}

// -------------------------------------------------------------------- floor
// For z >= 1 and uniformly in the sign of x,
//   floor(y/z) = x  <=>  y in [x*z, x*z + (z-1)] = [fymin(x,z), fymax(x,z)].
// These intervals are adjacent for consecutive x, hence
//   floor(y/z) in [xl, xu]  <=>  fymin(xl, z) <= y <= fymax(xu, z).
inline ll fymin(ll x, ll z) { return x * z; }
inline ll fymax(ll x, ll z) { return (x + 1) * z - 1; }

// Propagates x = floor(y/z) with x in [xl,xu], y in [yl,yu], z in [zl,zu],
// under the assumption 1 <= zl <= zu.
inline Slice solve_floor_pos(ll xl, ll xu, ll yl, ll yu, ll zl, ll zu) {
  Slice s;
  s.feasible = false;
  // z is feasible iff [fymin(xl,z), fymax(xu,z)] meets [yl,yu]. Each of the
  // two inequalities is linear in z, so the feasible z form a single
  // contiguous range, computed exactly. Unlike the truncated division, the
  // coefficients xl and xu+1 can be 0, in which case the inequality holds
  // for either every z or no z.
  if (xl > 0) {         // fymin(xl,z) <= yu  <=>  xl*z <= yu
    zu = std::min(zu, floor_div(yu, xl));
  } else if (xl < 0) {
    zl = std::max(zl, ceil_div(yu, xl));
  } else if (yu < 0) {  // xl = 0: need 0 <= yu
    return s;
  }
  if (xu >= 0) {        // fymax(xu,z) >= yl  <=>  (xu+1)*z >= yl + 1
    zl = std::max(zl, ceil_div(yl + 1, xu + 1));
  } else if (xu < -1) {
    zu = std::min(zu, floor_div(yl + 1, xu + 1));
  } else if (yl >= 0) { // xu = -1: need -1 >= yl
    return s;
  }
  s.feasible = zl <= zu;
  if (!s.feasible) { return s; }
  s.zl = zl;
  s.zu = zu;
  // fymin and fymax are monotone in z, so their extrema over [zl,zu] are
  // reached at the endpoints.
  s.yl = std::max(yl, std::min(fymin(xl, zl), fymin(xl, zu)));
  s.yu = std::min(yu, std::max(fymax(xu, zl), fymax(xu, zu)));
  // floor(y/z) is monotone in y and in z on this box, so its extrema are
  // reached at the four corners.
  ll c1 = floor_div(s.yl, zl), c2 = floor_div(s.yl, zu);
  ll c3 = floor_div(s.yu, zl), c4 = floor_div(s.yu, zu);
  s.xl = std::max(xl, std::min(std::min(c1, c2), std::min(c3, c4)));
  s.xu = std::min(xu, std::max(std::max(c1, c2), std::max(c3, c4)));
  return s;
}

// ------------------------------------------------------------------ drivers
inline void set_empty(Itv& x, Itv& y, Itv& z) {
  x = {1, 0};
  y = {1, 0};
  z = {1, 0};
}

// Hulls the two slices back into x, y, z; all empty if none is feasible.
// Every bound of a feasible slice lies inside its input interval, so the
// casts back to int are safe.
inline void commit(const Slice& pos, const Slice& neg,
                   Itv& x, Itv& y, Itv& z) {
  if (!pos.feasible && !neg.feasible) {
    set_empty(x, y, z);
    return;
  }
  const Slice& lo = neg.feasible ? neg : pos;
  const Slice& hi = pos.feasible ? pos : neg;
  x = { int(std::min(lo.xl, hi.xl)), int(std::max(lo.xu, hi.xu)) };
  y = { int(std::min(lo.yl, hi.yl)), int(std::max(lo.yu, hi.yu)) };
  z = { int(lo.zl), int(hi.zu) }; // the neg slice lies below the pos slice
}

} // namespace div_detail

// Contracts x, y, z for the constraint x = trunc(y/z), z != 0.
inline void tdiv(Itv& x, Itv& y, Itv& z) {
  using namespace div_detail;
  if (x.empty() || y.empty() || z.empty()) { set_empty(x, y, z); return; }
  Slice pos, neg;
  pos.feasible = neg.feasible = false;
  if (z.ub >= 1) {
    pos = solve_trunc_pos(x.lb, x.ub, y.lb, y.ub, std::max(z.lb, 1), z.ub);
  }
  if (z.lb <= -1) { // trunc(y/z) = -trunc(y/(-z))
    neg = solve_trunc_pos(-ll(x.ub), -ll(x.lb), y.lb, y.ub,
                          -ll(std::min(z.ub, -1)), -ll(z.lb));
    if (neg.feasible) { mirror(neg.xl, neg.xu); mirror(neg.zl, neg.zu); }
  }
  commit(pos, neg, x, y, z);
}

// Contracts x, y, z for the constraint x = floor(y/z), z != 0.
inline void fdiv(Itv& x, Itv& y, Itv& z) {
  using namespace div_detail;
  if (x.empty() || y.empty() || z.empty()) { set_empty(x, y, z); return; }
  Slice pos, neg;
  pos.feasible = neg.feasible = false;
  if (z.ub >= 1) {
    pos = solve_floor_pos(x.lb, x.ub, y.lb, y.ub, std::max(z.lb, 1), z.ub);
  }
  if (z.lb <= -1) { // floor(y/z) = floor((-y)/(-z))
    neg = solve_floor_pos(x.lb, x.ub, -ll(y.ub), -ll(y.lb),
                          -ll(std::min(z.ub, -1)), -ll(z.lb));
    if (neg.feasible) { mirror(neg.yl, neg.yu); mirror(neg.zl, neg.zu); }
  }
  commit(pos, neg, x, y, z);
}

// Contracts x, y, z for the constraint x = ceil(y/z), z != 0.
inline void cdiv(Itv& x, Itv& y, Itv& z) {
  using namespace div_detail;
  if (x.empty() || y.empty() || z.empty()) { set_empty(x, y, z); return; }
  Slice pos, neg;
  pos.feasible = neg.feasible = false;
  if (z.ub >= 1) { // ceil(y/z) = -floor((-y)/z)
    pos = solve_floor_pos(-ll(x.ub), -ll(x.lb), -ll(y.ub), -ll(y.lb),
                          std::max(z.lb, 1), z.ub);
    if (pos.feasible) { mirror(pos.xl, pos.xu); mirror(pos.yl, pos.yu); }
  }
  if (z.lb <= -1) { // ceil(y/z) = -floor(y/(-z))
    neg = solve_floor_pos(-ll(x.ub), -ll(x.lb), y.lb, y.ub,
                          -ll(std::min(z.ub, -1)), -ll(z.lb));
    if (neg.feasible) { mirror(neg.xl, neg.xu); mirror(neg.zl, neg.zu); }
  }
  commit(pos, neg, x, y, z);
}

// Contracts x, y, z for the constraint x = y / z in Euclidean division
// (y = x*z + r with 0 <= r < |z|), z != 0.
inline void ediv(Itv& x, Itv& y, Itv& z) {
  using namespace div_detail;
  if (x.empty() || y.empty() || z.empty()) { set_empty(x, y, z); return; }
  Slice pos, neg;
  pos.feasible = neg.feasible = false;
  if (z.ub >= 1) { // Euclidean division is the floor division for z > 0
    pos = solve_floor_pos(x.lb, x.ub, y.lb, y.ub, std::max(z.lb, 1), z.ub);
  }
  if (z.lb <= -1) { // ... and the ceiling division for z < 0 (see cdiv)
    neg = solve_floor_pos(-ll(x.ub), -ll(x.lb), y.lb, y.ub,
                          -ll(std::min(z.ub, -1)), -ll(z.lb));
    if (neg.feasible) { mirror(neg.xl, neg.xu); mirror(neg.zl, neg.zu); }
  }
  commit(pos, neg, x, y, z);
}
