// div.hpp -- Propagators for the constraint x = y / z, for the four integer
// division roundings, with z != 0:
//   tdiv: truncated division  (rounds toward zero, C/C++ `/`)
//   fdiv: floor division      (rounds toward -infinity)
//   cdiv: ceiling division    (rounds toward +infinity)
//   ediv: Euclidean division  (y = x*z + r with 0 <= r < |z|, i.e. the
//                              remainder is never negative)
//
// The four propagators are instances of a single scheme: on a sub-box of
// the domain where z has a constant sign, every rounding coincides with
// either the floor or the ceiling of the rational quotient, and both reduce
// to one exact solver -- solve_floor_pos, for x = floor(y/z) with z >= 1 --
// through the mirror identities
//   floor(y/z) = floor((-y)/(-z))        ceil(y/z) = -floor((-y)/z).
//
// Building blocks:
//   * floor_div, ceil_div: rounded divisions on scalars;
//   * solve_floor_pos: exact propagation of x = floor(y/z) on z >= 1;
//   * slice:  propagation of x = floor-or-ceil(y/z) on one sign-slice of z,
//             negating some of x, y, z around solve_floor_pos;
//   * commit: hull of the feasible slices, written back into x, y, z
//             (all set empty when the constraint is unsatisfiable).
// The four operations are then defined by their rounding on each slice:
//   fdiv = [z > 0: floor, z < 0: floor]
//   cdiv = [z > 0: ceil,  z < 0: ceil ]
//   ediv = [z > 0: floor, z < 0: ceil ]
//   tdiv = floor where sign(y) = sign(z), ceil where the signs differ
//          (four slices: the y interval is additionally split at 0).
//
// Each propagator contracts the three intervals in one pass. Interval
// bounds are `int`; all internal arithmetic is performed on 64-bit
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

// Result of propagating on one slice of the domain.
struct Slice {
  ll zl, zu, yl, yu, xl, xu;
  bool feasible;
};

// Propagates x = floor(y/z) with x in [xl,xu], y in [yl,yu], z in [zl,zu],
// under the assumption 1 <= zl <= zu.
// For z >= 1 and uniformly in the sign of x,
//   floor(y/z) = x  <=>  y in [x*z, x*z + (z-1)] = [ymin(x,z), ymax(x,z)],
// and these intervals are adjacent for consecutive x, hence
//   floor(y/z) in [xl, xu]  <=>  ymin(xl, z) <= y <= ymax(xu, z).
inline Slice solve_floor_pos(ll xl, ll xu, ll yl, ll yu, ll zl, ll zu) {
  Slice s;
  s.feasible = false;
  // z is feasible iff [ymin(xl,z), ymax(xu,z)] meets [yl,yu]. Each of the
  // two inequalities is linear in z, so the feasible z form a single
  // contiguous range, computed exactly. The coefficients xl and xu+1 can be
  // 0, in which case the inequality holds for either every z or no z.
  if (xl > 0) {         // ymin(xl,z) <= yu  <=>  xl*z <= yu
    zu = std::min(zu, floor_div(yu, xl));
  } else if (xl < 0) {
    zl = std::max(zl, ceil_div(yu, xl));
  } else if (yu < 0) {  // xl = 0: need 0 <= yu
    return s;
  }
  if (xu >= 0) {        // ymax(xu,z) >= yl  <=>  (xu+1)*z >= yl + 1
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
  // ymin and ymax are monotone in z, so their extrema over [zl,zu] are
  // reached at the endpoints.
  s.yl = std::max(yl, std::min(xl * zl, xl * zu));
  s.yu = std::min(yu, std::max((xu + 1) * zl - 1, (xu + 1) * zu - 1));
  // floor(y/z) is monotone in y and in z on this box, so its extrema are
  // reached at the four corners.
  ll c1 = floor_div(s.yl, zl), c2 = floor_div(s.yl, zu);
  ll c3 = floor_div(s.yu, zl), c4 = floor_div(s.yu, zu);
  s.xl = std::max(xl, std::min(std::min(c1, c2), std::min(c3, c4)));
  s.xu = std::min(xu, std::max(std::max(c1, c2), std::max(c3, c4)));
  return s;
}

enum Rnd { FLOOR, CEIL };

// Propagates x = rnd(y/z) on the sub-box where sign(z) = zs (+1 or -1).
// Both roundings on both signs of z reduce to solve_floor_pos through
//   ceil(y/z) = -floor((-y)/z)   and   floor(y/z) = floor((-y)/(-z)):
// x is negated for a ceiling, z is negated when zs < 0, and y is negated
// when exactly one of the two happens (a double negation of y cancels).
inline Slice slice(Rnd rnd, int zs, ll xl, ll xu, ll yl, ll yu, ll zl, ll zu) {
  bool nx = rnd == CEIL, nz = zs < 0, ny = nx != nz;
  if (zs > 0) { zl = std::max(zl, ll(1)); }
  else        { zu = std::min(zu, ll(-1)); }
  if (xl > xu || yl > yu || zl > zu) {
    Slice s;
    s.feasible = false;
    return s;
  }
  if (nx) { mirror(xl, xu); }
  if (ny) { mirror(yl, yu); }
  if (nz) { mirror(zl, zu); }
  Slice s = solve_floor_pos(xl, xu, yl, yu, zl, zu);
  if (s.feasible) {
    if (nx) { mirror(s.xl, s.xu); }
    if (ny) { mirror(s.yl, s.yu); }
    if (nz) { mirror(s.zl, s.zu); }
  }
  return s;
}

// Hulls the feasible slices back into x, y, z; all empty if there is none.
// Every bound of a feasible slice lies inside its input interval, so the
// casts back to int are safe.
inline void commit(const Slice* s, int n, Itv& x, Itv& y, Itv& z) {
  Slice h{}; // value-initialized: not feasible until a feasible slice is met
  for (int i = 0; i < n; ++i) {
    if (!s[i].feasible) { continue; }
    if (!h.feasible) {
      h = s[i];
    } else {
      h.xl = std::min(h.xl, s[i].xl); h.xu = std::max(h.xu, s[i].xu);
      h.yl = std::min(h.yl, s[i].yl); h.yu = std::max(h.yu, s[i].yu);
      h.zl = std::min(h.zl, s[i].zl); h.zu = std::max(h.zu, s[i].zu);
    }
  }
  if (!h.feasible) {
    x = {1, 0}; y = {1, 0}; z = {1, 0};
  } else {
    x = { int(h.xl), int(h.xu) };
    y = { int(h.yl), int(h.yu) };
    z = { int(h.zl), int(h.zu) };
  }
}

} // namespace div_detail

// Contracts x, y, z for the constraint x = floor(y/z), z != 0.
inline void fdiv(Itv& x, Itv& y, Itv& z) {
  using namespace div_detail;
  Slice s[2] = { slice(FLOOR, +1, x.lb, x.ub, y.lb, y.ub, z.lb, z.ub),
                 slice(FLOOR, -1, x.lb, x.ub, y.lb, y.ub, z.lb, z.ub) };
  commit(s, 2, x, y, z);
}

// Contracts x, y, z for the constraint x = ceil(y/z), z != 0.
inline void cdiv(Itv& x, Itv& y, Itv& z) {
  using namespace div_detail;
  Slice s[2] = { slice(CEIL, +1, x.lb, x.ub, y.lb, y.ub, z.lb, z.ub),
                 slice(CEIL, -1, x.lb, x.ub, y.lb, y.ub, z.lb, z.ub) };
  commit(s, 2, x, y, z);
}

// Contracts x, y, z for the constraint x = y / z in Euclidean division
// (y = x*z + r with 0 <= r < |z|), z != 0: the floor division for z > 0
// and the ceiling division for z < 0.
inline void ediv(Itv& x, Itv& y, Itv& z) {
  using namespace div_detail;
  Slice s[2] = { slice(FLOOR, +1, x.lb, x.ub, y.lb, y.ub, z.lb, z.ub),
                 slice(CEIL,  -1, x.lb, x.ub, y.lb, y.ub, z.lb, z.ub) };
  commit(s, 2, x, y, z);
}

// Contracts x, y, z for the constraint x = trunc(y/z), z != 0. Truncation
// rounds toward zero: it is the floor division where y and z have the same
// sign (the quotient is >= 0) and the ceiling division where they differ,
// so y is split at 0 and each half is paired with each sign-slice of z.
inline void tdiv(Itv& x, Itv& y, Itv& z) {
  using namespace div_detail;
  ll yp = std::max<ll>(y.lb, 0); // lower bound of the y >= 0 half
  ll yn = std::min<ll>(y.ub, 0); // upper bound of the y <= 0 half
  Slice s[4] = { slice(FLOOR, +1, x.lb, x.ub, yp, y.ub, z.lb, z.ub),
                 slice(CEIL,  +1, x.lb, x.ub, y.lb, yn, z.lb, z.ub),
                 slice(FLOOR, -1, x.lb, x.ub, y.lb, yn, z.lb, z.ub),
                 slice(CEIL,  -1, x.lb, x.ub, yp, y.ub, z.lb, z.ub) };
  commit(s, 4, x, y, z);
}
