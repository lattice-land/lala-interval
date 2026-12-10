// div.hpp -- Propagators for the constraints x = y / z, for the four
// integer division roundings (with z != 0), and x = y * z:
//   tdiv: truncated division  (rounds toward zero, C/C++ `/`)
//   fdiv: floor division      (rounds toward -infinity)
//   cdiv: ceiling division    (rounds toward +infinity)
//   ediv: Euclidean division  (y = x*z + r with 0 <= r < |z|, i.e. the
//                              remainder is never negative)
//   mul:  multiplication
//
// The five propagators are instances of a single scheme: on a sub-box of
// the domain where z has a constant sign, every operation is characterized
// by the preimage of x in y,
//   y in [x*z, (x+B)*z - B]      (for z >= 1)
// with B = 1 for the floor division and B = 0 for the *exact* division
// y = x*z -- that is, multiplication read from the product side, with the
// roles of x and y swapped. All other cases reduce to the one solver of
// this preimage (solve_pos) through the mirror identities
//   floor(y/z) = floor((-y)/(-z))        ceil(y/z) = -floor((-y)/z)
//   y = x*z  <=>  (-y) = x*(-z).
//
// Building blocks:
//   * floor_div, ceil_div: rounded divisions on scalars;
//   * solve_pos: exact propagation of the preimage relation on z >= 1;
//   * slice:  propagation of x = floor/ceil(y/z) or y = x*z on one
//             sign-slice of z, negating some of x, y, z around solve_pos;
//   * commit: hull of the feasible slices, written back into x, y, z
//             (all set empty when the constraint is unsatisfiable).
// The operations are then defined by their rounding on each slice:
//   fdiv = [z > 0: floor, z < 0: floor]
//   cdiv = [z > 0: ceil,  z < 0: ceil ]
//   ediv = [z > 0: floor, z < 0: ceil ]
//   tdiv = floor where sign(y) = sign(z), ceil where the signs differ
//          (four slices: the y interval is additionally split at 0)
//   mul  = [z > 0: exact, z < 0: exact] with x and y swapped, plus the
//          z = 0 slice where x = 0 and y is unconstrained.
//
// Each propagator contracts the three intervals in one pass. The divisions
// contract to the exact hulls of the feasible values. Rational hull
// reasoning alone cannot do the same for multiplication (for B = 0 the
// preimages of consecutive x are not adjacent: divisibility matters), so
// the exact division additionally
//   * shaves z to bounds supported by an actual multiple in the dividend
//     range (a budgeted divisor search with quotient jumps), and
//   * when either factor spans at most ENUM_WIDTH values -- possibly
//     thanks to the shaving -- enumerates it, which yields the exact hulls.
// mul therefore finds the tightest hulls whenever one factor interval is
// small; with two wide factors its x and y bounds remain rational
// approximations and it is not always idempotent (finding, e.g., the exact
// upper bound of x would amount to searching a divisor in a range).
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

// Result of propagating on one slice of the domain.
struct Slice {
  ll zl, zu, yl, yu, xl, xu;
  bool feasible;
};

// Divisibility refinements of the exact division: a factor spanning at most
// ENUM_WIDTH values is enumerated (exact hulls), and the supported-bound
// search on z retries at most SHAVE_STEPS candidates per endpoint.
constexpr ll ENUM_WIDTH = 32;
constexpr int SHAVE_STEPS = 32;

// Propagates the relation  y in [x*z, (x+B)*z - B]  with x in [xl,xu],
// y in [yl,yu], z in [zl,zu], under the assumption 1 <= zl <= zu, where
//   B = 1 (exact = false): the preimage of x = floor(y/z), and the
//     preimages of consecutive x are adjacent, so the relation is exactly
//     floor(y/z) in [xl, xu];
//   B = 0 (exact = true): the preimage of the exact division y = x*z, and
//     the relation xl*z <= y <= xu*z ignores the gaps between consecutive
//     multiples of z (the only source of looseness of mul).
inline Slice solve_pos(bool exact, ll xl, ll xu, ll yl, ll yu, ll zl, ll zu) {
  const ll B = exact ? 0 : 1;
  Slice s;
  s.feasible = false;
  // z is feasible only if [xl*z, (xu+B)*z - B] meets [yl,yu]. Each of the
  // two inequalities is linear in z, so they cut z to a single contiguous
  // range. The coefficients xl and xu+B can be 0, in which case the
  // inequality holds for either every z or no z.
  if (xl > 0) {            // xl*z <= yu
    zu = std::min(zu, floor_div(yu, xl));
  } else if (xl < 0) {
    zl = std::max(zl, ceil_div(yu, xl));
  } else if (yu < 0) {     // xl = 0: need 0 <= yu
    return s;
  }
  if (xu + B > 0) {        // (xu+B)*z >= yl + B
    zl = std::max(zl, ceil_div(yl + B, xu + B));
  } else if (xu + B < 0) {
    zu = std::min(zu, floor_div(yl + B, xu + B));
  } else if (yl + B > 0) { // xu + B = 0: need yl + B <= 0
    return s;
  }
  if (zl > zu) { return s; }
  if (exact) {
    // Divisibility refinements; the rounded preimages (B = 1) tile all of
    // y, so none of this concerns the divisions.
    // 1) Shave z to supported bounds: after the cuts above, z is feasible
    //    iff some multiple of z lies in [yl, yu], which can only fail when
    //    the dividend range misses 0 (normalize it to positive). Each
    //    retry jumps to the next z whose closest multiple can differ.
    ll dl = yl, du = yu;
    if (du < 0) { ll t = dl; dl = -du; du = -t; }
    if (dl > 0) {
      for (int i = 0; i < SHAVE_STEPS; ++i) {
        ll q = du / zu;
        if (q * zu >= dl) { break; }            // multiple q*zu in [dl,du]
        zu = std::min(zu - 1, du / (q + 1));    // needs a larger quotient
        if (zu < zl) { return s; }
      }
      for (int i = 0; i < SHAVE_STEPS; ++i) {
        ll q = du / zl;
        if (q == 0) { return s; }               // du < zl: no multiple ever
        if (q * zl >= dl) { break; }
        zl = std::max(zl + 1, ceil_div(dl, q)); // needs a smaller quotient
        if (zl > zu) { return s; }
      }
    }
    // 2) When a factor spans few values, enumerate it: exact hulls,
    //    including the divisibility gaps that the rational reasoning after
    //    this block cannot see.
    if (zu - zl < ENUM_WIDTH) {
      for (ll z = zl; z <= zu; ++z) {
        ll qlo = std::max(xl, ceil_div(yl, z));
        ll qhi = std::min(xu, floor_div(yu, z));
        if (qlo > qhi) { continue; }            // no multiple of this z
        if (!s.feasible) {
          s = {z, z, qlo * z, qhi * z, qlo, qhi, true};
        } else {
          s.zu = z;
          s.yl = std::min(s.yl, qlo * z); s.yu = std::max(s.yu, qhi * z);
          s.xl = std::min(s.xl, qlo);     s.xu = std::max(s.xu, qhi);
        }
      }
      return s;
    }
    if (xu - xl < ENUM_WIDTH) {
      for (ll q = xl; q <= xu; ++q) {
        ll wlo, whi; // the z supporting this q
        if (q > 0) {
          wlo = std::max(zl, ceil_div(yl, q));
          whi = std::min(zu, floor_div(yu, q));
        } else if (q < 0) {
          wlo = std::max(zl, ceil_div(yu, q));
          whi = std::min(zu, floor_div(yl, q));
        } else if (yl <= 0 && 0 <= yu) {
          wlo = zl; whi = zu;                   // 0*z = 0, any z
        } else { continue; }
        if (wlo > whi) { continue; }
        ll d1 = q * wlo, d2 = q * whi;
        if (d1 > d2) { ll t = d1; d1 = d2; d2 = t; }
        if (!s.feasible) {
          s = {wlo, whi, d1, d2, q, q, true};
        } else {
          s.zl = std::min(s.zl, wlo); s.zu = std::max(s.zu, whi);
          s.yl = std::min(s.yl, d1);  s.yu = std::max(s.yu, d2);
          s.xu = q;
        }
      }
      return s;
    }
  }
  s.zl = zl;
  s.zu = zu;
  // x*z and (x+B)*z - B are monotone in z, so their extrema over [zl,zu]
  // are reached at the endpoints.
  s.yl = std::max(yl, std::min(xl * zl, xl * zu));
  s.yu = std::min(yu, std::max((xu + B) * zl - B, (xu + B) * zu - B));
  if (s.yl > s.yu) { return s; }
  // Largest and smallest x whose preimage meets [s.yl, s.yu], at fixed z:
  //   x*z <= s.yu          <=>  x <= floor(s.yu / z)
  //   (x+B)*z - B >= s.yl  <=>  x >= ceil((s.yl + B) / z) - B
  // Both are monotone in z, so their extrema are reached at the endpoints.
  ll lo1 = ceil_div(s.yl + B, zl) - B, lo2 = ceil_div(s.yl + B, zu) - B;
  ll hi1 = floor_div(s.yu, zl), hi2 = floor_div(s.yu, zu);
  s.xl = std::max(xl, std::min(lo1, lo2));
  s.xu = std::min(xu, std::max(hi1, hi2));
  s.feasible = s.xl <= s.xu;
  return s;
}

enum Rnd { FLOOR, CEIL, EXACT };

// Propagates x = rnd(y/z) -- or the exact division y = x*z for EXACT -- on
// the sub-box where sign(z) = zs (+1 or -1). Everything reduces to
// solve_pos through
//   ceil(y/z) = -floor((-y)/z)   and   floor(y/z) = floor((-y)/(-z)):
// x is negated for a ceiling, z is negated when zs < 0, and y is negated
// when exactly one of the two happens (a double negation of y cancels).
// EXACT follows the floor case: y = x*z <=> (-y) = x*(-z), no rounding
// direction to mirror.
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
  Slice s = solve_pos(rnd == EXACT, xl, xu, yl, yu, zl, zu);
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

// Contracts x, y, z for the constraint x = y * z. Multiplication is the
// exact division y = x / z on the z != 0 slices -- the solver is called
// with the roles of x (dividend, the product) and y (quotient, the factor)
// swapped -- plus the z = 0 slice, on which x must be 0 and y is
// unconstrained. Sound, but not exact and not idempotent (see header).
inline void mul(Itv& x, Itv& y, Itv& z) {
  using namespace div_detail;
  Slice zero;
  zero.zl = zero.zu = 0;
  zero.yl = zero.yu = 0;             // dividend slot: the product x is 0
  zero.xl = y.lb; zero.xu = y.ub;    // quotient slot: the factor y is free
  zero.feasible = z.lb <= 0 && 0 <= z.ub && x.lb <= 0 && 0 <= x.ub &&
                  y.lb <= y.ub;
  Slice s[3] = { slice(EXACT, +1, y.lb, y.ub, x.lb, x.ub, z.lb, z.ub),
                 slice(EXACT, -1, y.lb, y.ub, x.lb, x.ub, z.lb, z.ub),
                 zero };
  commit(s, 3, y, x, z); // x and y swapped: y is the quotient of x / z
}
