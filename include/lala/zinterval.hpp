// Copyright 2026 Pierre Talbot

#ifndef LALA_INTERVAL_ZINTERVAL_HPP
#define LALA_INTERVAL_ZINTERVAL_HPP

#include <utility>
#include <type_traits>
#include "lala/lb.hpp"
#include "lala/ub.hpp"
#include "lala/zarith.hpp"

namespace lala {

template <class VT, class Arith, class Mem>
class ZInterval;

template <class VT, class Arith, class Mem>
CUDA INLINE constexpr ZInterval<VT, Arith, Mem> join(ZInterval<VT, Arith, Mem> a, ZInterval<VT, Arith, Mem> b);
template <class VT, class Mem, class Arith>
CUDA INLINE constexpr ZInterval<VT, Arith, Mem> join_nobot(ZInterval<VT, Arith, Mem> a, ZInterval<VT, Arith, Mem> b);

namespace tell {

template<class VT, class Arith>
CUDA constexpr void zfdiv(ZInterval<VT, Arith, battery::local_memory>& x, ZInterval<VT, Arith, battery::local_memory>& y, ZInterval<VT, Arith, battery::local_memory>& z);

template<class VT, class Arith>
CUDA constexpr void zcdiv(ZInterval<VT, Arith, battery::local_memory>& x, ZInterval<VT, Arith, battery::local_memory>& y, ZInterval<VT, Arith, battery::local_memory>& z);

template<class VT, class Arith>
CUDA constexpr void zediv(ZInterval<VT, Arith, battery::local_memory>& x, ZInterval<VT, Arith, battery::local_memory>& y, ZInterval<VT, Arith, battery::local_memory>& z);

template<class VT, class Arith>
CUDA constexpr void ztdiv(ZInterval<VT, Arith, battery::local_memory>& x, ZInterval<VT, Arith, battery::local_memory>& y, ZInterval<VT, Arith, battery::local_memory>& z);

}

template <class VT, class Arith = InfinityArithmetic<VT>, class Mem = battery::local_memory>
class ZInterval {
public:
  using value_type = VT;
  using memory_type = Mem;
  using arithmetic_type = Arith;
  using lb_type = LB<value_type, memory_type>;
  using ub_type = UB<value_type, memory_type>;
  using this_type = ZInterval<value_type, arithmetic_type, memory_type>;
  using basic_type = ZInterval<value_type, Arith, battery::local_memory>;

  template <class VT2, class Arith2, class Mem2>
  friend class ZInterval;

  constexpr static const bool is_bounded = !arithmetic_type::has_infinities;
  constexpr static const bool is_totally_ordered = false;
  constexpr static const char* name = "ZInterval";

private:
  using LB2 = typename lb_type::basic_type;
  using UB2 = typename ub_type::basic_type;
  lb_type l;
  ub_type u;

public:
  CUDA INLINE static constexpr this_type bot() { return this_type(lb_type::bot(), ub_type::bot()); }
  CUDA INLINE static constexpr this_type top() { return this_type(lb_type::top(), ub_type::top()); }

  constexpr ZInterval() = default;
  constexpr ZInterval(const this_type&) = default;
  CUDA constexpr ZInterval(value_type x): l(x), u(x) {}
  CUDA constexpr ZInterval(value_type l, value_type u): l(l), u(u) {}

  template <class Mem2>
  CUDA constexpr ZInterval(const ZInterval<value_type, Arith, Mem2>& other)
   : l(other.l)
   , u(other.u)
  {}

  /** Convert an interval over another type of values or another arithmetic (integer and floating-point types, the latter representing integers).
   * The infinities and the smallest and largest finite values are given by the arithmetics.
   * The empty interval is mapped to `bot()` and the infinite bounds are mapped to infinite bounds.
   * If the arithmetic has infinities, a finite bound that is not representable is relaxed: the resulting interval contains `other`.
   * \precondition If the arithmetic is bounded, the bounds of `other` must be finite and representable in `value_type`. */
  template <class VT2, class Arith2, class Mem2>
    requires (!(std::is_same_v<VT, VT2> && std::is_same_v<Arith, Arith2>))
  CUDA constexpr explicit ZInterval(const ZInterval<VT2, Arith2, Mem2>& other)
   : l(lb_type::bot()), u(ub_type::bot())
  {
    if(other.is_bot()) { return; }
    // All the finite values, of both arithmetics, are integers representable in `wide`.
    using wide = long long int;
    static_assert(sizeof(VT) <= sizeof(wide) && sizeof(VT2) <= sizeof(wide));
    constexpr wide min = static_cast<wide>(Arith::smallest());
    constexpr wide max = static_cast<wide>(Arith::largest());
    VT2 l2 = other.l.load();
    VT2 u2 = other.u.load();
    l = Arith::neg_inf();
    u = Arith::inf();
    if(l2 >= Arith2::smallest()) {
      wide k = static_cast<wide>(battery::min(l2, Arith2::largest()));
      if(k >= min) { l = static_cast<VT>(battery::min(k, max)); }
    }
    if(u2 <= Arith2::largest()) {
      wide k = static_cast<wide>(battery::max(u2, Arith2::smallest()));
      if(k <= max) { u = static_cast<VT>(battery::max(k, min)); }
    }
    if constexpr(is_bounded) {
      assert(!l.is_top() && !u.is_top());
      assert(static_cast<wide>(l.load()) == static_cast<wide>(l2) && static_cast<wide>(u.load()) == static_cast<wide>(u2));
    }
  }

  constexpr this_type& operator=(const this_type&) = default;
  template <class Mem2>
  CUDA INLINE constexpr this_type& operator=(const ZInterval<value_type, Arith, Mem2>& other) {
    l = other.l;
    u = other.u;
    return *this;
  }

  CUDA INLINE constexpr lb_type& lb() { return l; }
  CUDA INLINE constexpr ub_type& ub() { return u; }
  CUDA INLINE constexpr const lb_type& lb() const { return l; }
  CUDA INLINE constexpr const ub_type& ub() const { return u; }

  CUDA INLINE constexpr bool is_singleton() const {
    return l == u && !l.is_bot() && !u.is_bot();
  }

  CUDA INLINE constexpr bool is_singleton(value_type v) const {
    return l == v && u == v;
  }

  CUDA INLINE constexpr bool is_bot() const {
    return l > u || l.is_bot() || u.is_bot();
  }

  CUDA INLINE constexpr bool join(basic_type other) {
    if(other.is_bot()) { return false; }
    if(is_bot()) {
      l = other.l;
      u = other.u;
      return true;
    }
    return join_nobot(other);
  }

  CUDA INLINE constexpr bool eq(basic_type other) const {
    return (is_bot() && other.is_bot()) || eq_nobot(other);
  }

  CUDA INLINE constexpr bool leq(basic_type other) const {
    return is_bot() || leq_nobot(other);
  }

  CUDA INLINE constexpr bool lt(basic_type other) const {
    return leq(other) && !eq(other);
  }

  CUDA INLINE constexpr bool is_top() const {
    return l.is_top() && u.is_top();
  }

  CUDA INLINE constexpr this_type& join_top() {
    l.join_top();
    u.join_top();
    return *this;
  }

  CUDA INLINE constexpr this_type& meet_bot() {
    l.meet_bot();
    u.meet_bot();
    return *this;
  }

  CUDA INLINE constexpr bool meet(basic_type other) {
    if(is_bot()) { return false; }
    return meet_nobot(other);
  }

  /** The _nobot versions suppose `this` and `other` are not bot, hence providing more optimized operations.
      It coincides with the join operation in the lattice of intervals without considering all empty intervals in the same equivalence class. */

  CUDA INLINE constexpr bool join_nobot(basic_type other) {
    bool r = l.join(other.l);
    r |= u.join(other.u);
    return r;
  }

  CUDA INLINE constexpr bool meet_nobot(basic_type other) {
    bool r = l.meet(other.l);
    r |= u.meet(other.u);
    return r;
  }

  CUDA INLINE constexpr bool eq_nobot(basic_type other) const {
    return l == other.l && u == other.u;
  }

  CUDA INLINE constexpr bool leq_nobot(basic_type other) const {
    return l >= other.l && u <= other.u;
  }

  CUDA INLINE constexpr bool lt_nobot(basic_type other) const {
    return leq_nobot(other) && (l != other.l || u != other.u);
  }

  CUDA NI void print() const {
    printf("[");
    lb().print();
    printf(",");
    ub().print();
    printf("]");
  }

  /** precondition: `!is_bot()` */
  CUDA constexpr value_type midpoint() const {
    if constexpr(!is_bounded) {
      if(l.is_top() && u.is_top()) return l.is_top() == VT{0} ? VT{1} : VT{0};
      if(l.is_top()) return Arith::smallest();
      if(u.is_top()) return Arith::largest();
    }
    return Arith::midpoint(l, u);
  }

  CUDA INLINE constexpr this_type& neg() {
    if(is_bot()) { return *this; }
    auto tmp = l;
    l = Arith::neg(u);
    u = Arith::neg(tmp);
    return *this;
  }

  /** Abstract functions. */

  CUDA INLINE UB<size_t> count() const {
    if(is_bot()) { return 0; }
    if(!is_bounded && (l.is_top() || u.is_top())) { return UB<size_t>::top(); }
    // The bounds are integers representable in 64 bits.
    // The subtraction is modulo 2^64: it does not overflow, although `u - l` might not be representable in `VT`.
    return static_cast<size_t>(static_cast<long long int>(u.load())) - static_cast<size_t>(static_cast<long long int>(l.load())) + size_t{1};
  }

  CUDA INLINE constexpr bool contains(value_type v) {
    return l <= v && v <= u;
  }

  CUDA INLINE constexpr bool contains(basic_type a) {
    return a.leq(*this);
  }

  // Remove 0 from the interval when possible.
  CUDA INLINE constexpr this_type& neq_zero() {
    if(l == 0) { l.meet(VT{1}); }
    if(u == 0) { u.meet(VT{-1}); }
    return *this;
  }

  // Given the current interval [l,u], it computes `meet([l,u], -a)`.
  CUDA INLINE constexpr this_type& neg(basic_type a) {
    if(a.is_bot()) { return meet_bot(); }
    l.meet(Arith::neg(a.u));
    u.meet(Arith::neg(a.l));
    return *this;
  }

  CUDA INLINE constexpr this_type& add_nobot(basic_type a, basic_type b) {
    l.meet(Arith::clamp_lb(Arith::add(a.l, b.l)));
    u.meet(Arith::clamp_ub(Arith::add(a.u, b.u)));
    return *this;
  }

  // Given the current interval [l,u], it computes `meet([l,u], a + b)`.
  CUDA INLINE constexpr this_type& add(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return add_nobot(a, b);
  }

  CUDA INLINE constexpr this_type& sub_nobot(basic_type a, basic_type b) {
    l.meet(Arith::clamp_lb(Arith::sub(a.l, b.u)));
    u.meet(Arith::clamp_ub(Arith::sub(a.u, b.l)));
    return *this;
  }

  // Given the current interval [l,u], it computes `meet([l,u], a - b)`.
  CUDA INLINE constexpr this_type& sub(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return sub_nobot(a, b);
  }

  CUDA INLINE constexpr this_type& mul_nobot(basic_type a, basic_type b) {
    using battery::min;
    using battery::max;
    l.meet(Arith::clamp_lb(
            min(min(Arith::mul(a.l, b.l), Arith::mul(a.l, b.u)),
                min(Arith::mul(a.u, b.l), Arith::mul(a.u, b.u)))));
    u.meet(Arith::clamp_ub(
            max(max(Arith::mul(a.l, b.l), Arith::mul(a.l, b.u)),
                max(Arith::mul(a.u, b.l), Arith::mul(a.u, b.u)))));
    return *this;
  }

  // Given the current interval [l,u], it computes `meet([l,u], a * b)`.
  CUDA INLINE constexpr this_type& mul(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return mul_nobot(a, b);
  }

  // Let a = b * x, `mul_back` computes the interval of `x` given a and b.
  CUDA INLINE constexpr this_type& mul_back(basic_type a, basic_type b) {
    using battery::min;
    using battery::max;
    if(a.is_bot()) { return meet_bot(); }
    // a != 0 implies b != 0 (and x != 0 which is taken care of in the if-else branches).
    if(a.l > 0 || a.u < 0) { b.neq_zero(); }
    if(b.is_bot()) { return meet_bot(); }
    if(b.l > 0 || b.u < 0) {
      l.meet(min(min(Arith::cdiv(a.l, b.l), Arith::cdiv(a.l, b.u)), min(Arith::cdiv(a.u, b.l), Arith::cdiv(a.u, b.u))));
      u.meet(max(max(Arith::fdiv(a.l, b.l), Arith::fdiv(a.l, b.u)), max(Arith::fdiv(a.u, b.l), Arith::fdiv(a.u, b.u))));
    }
    else if(a.l > 0 || a.u < 0) {
      l.meet(min<VT>(a.l, Arith::neg(a.u)));
      u.meet(max<VT>(Arith::neg(a.l), a.u));
    }
    return *this;
  }

  CUDA INLINE constexpr this_type& min_nobot(basic_type a, basic_type b) {
    using battery::min;
    l.meet(min(a.l, b.l));
    u.meet(min(a.u, b.u));
    return *this;
  }

  CUDA INLINE constexpr this_type& min(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return min_nobot(a, b);
  }

  CUDA INLINE constexpr this_type& min_back_nobot(basic_type a, basic_type b) {
    l.meet(a.l);
    if(a.u < b.l) { u.meet(a.u); }
    return *this;
  }

  // Let a = min(b, x), we update x according to a and b.
  CUDA INLINE constexpr this_type& min_back(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return min_back_nobot(a, b);
  }

  CUDA INLINE constexpr this_type& max_nobot(basic_type a, basic_type b) {
    using battery::max;
    l.meet(max(a.l, b.l));
    u.meet(max(a.u, b.u));
    return *this;
  }

  CUDA INLINE constexpr this_type& max(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return max_nobot(a, b);
  }

  CUDA INLINE constexpr this_type& max_back_nobot(basic_type a, basic_type b) {
    if(a.l > b.u) { l.meet(a.l); }
    u.meet(a.u);
    return *this;
  }

  CUDA INLINE constexpr this_type& max_back(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return max_back_nobot(a, b);
  }

  CUDA INLINE constexpr this_type& req_nobot(basic_type a, basic_type b) {
    if(a.l == b.u && a.u == b.l) {
      l.meet(VT{1});
    }
    else if(a.lb() > b.ub() || a.ub() < b.lb()) {
      u.meet(VT{0});
    }
    return *this;
  }

  // Let x = (a = b), we update x according to a and b.
  // precondition: x <= [0,1]
  CUDA INLINE constexpr this_type& req(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return req_nobot(a, b);
  }

  // Let a = (b = x), we update x according to a and b.
  // precondition: a <= [0,1]
  CUDA INLINE constexpr this_type& req_back_nobot(basic_type a, basic_type b) {
    if(a.l == VT{1}) {
      l.meet(b.l);
      u.meet(b.u);
    }
    else if(a.u == VT{0} && b.l == b.u) {
      if(l == b.l) { l.meet(Arith::clamp_lb(Arith::inc(l))); }
      if(u == b.u) { u.meet(Arith::clamp_ub(Arith::dec(u))); }
    }
    return *this;
  }

  // Let a = (b = x), we update x according to a and b.
  // precondition: a <= [0,1]
  CUDA INLINE constexpr this_type& req_back(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return req_back_nobot(a, b);
  }

  CUDA INLINE constexpr this_type& rleq_nobot(basic_type a, basic_type b) {
    if(a.u <= b.l) {
      l.meet(VT{1});
    }
    else if(a.l > b.u) {
      u.meet(VT{0});
    }
    return *this;
  }

  // Let x = (a <= b), we update x according to a and b.
  // precondition: x <= [0,1]
  CUDA INLINE constexpr this_type& rleq(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return rleq_nobot(a, b);
  }

  CUDA INLINE constexpr this_type& rleq_lback_nobot(basic_type a, basic_type b) {
    if(a.l == VT{1}) {
      u.meet(b.u);
    }
    else if(a.u == VT{0}) {
      l.meet(Arith::clamp_lb(Arith::inc(b.l)));
    }
    return *this;
  }

  // Let a = (x <= b), we update x according to a and b.
  // precondition: a <= [0,1]
  CUDA INLINE constexpr this_type& rleq_lback(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return rleq_lback_nobot(a, b);
  }

  CUDA INLINE constexpr this_type& rleq_rback_nobot(basic_type a, basic_type b) {
    if(a.l == VT{1}) {
      l.meet(b.l);
    }
    else if(a.u == VT{0}) {
      u.meet(Arith::clamp_ub(Arith::dec(b.u)));
    }
    return *this;
  }

  // Let a = (b <= x), we update x according to a and b.
  // precondition: a <= [0,1]
  CUDA INLINE constexpr this_type& rleq_rback(basic_type a, basic_type b) {
    if(a.is_bot() || b.is_bot()) { return meet_bot(); }
    return rleq_rback_nobot(a, b);
  }

  // precondition: b.lb() != 0 && b.ub() != 0.
  CUDA INLINE constexpr this_type& fdiv(basic_type a, basic_type b) {
    tell::zfdiv(*this, a, b);
    return *this;
  }

  // precondition: b.lb() != 0 && b.ub() != 0.
  CUDA INLINE constexpr this_type& cdiv(basic_type a, basic_type b) {
    tell::zcdiv(*this, a, b);
    return *this;
  }

  // precondition: b.lb() != 0 && b.ub() != 0.
  CUDA INLINE constexpr this_type& tdiv(basic_type a, basic_type b) {
    tell::ztdiv(*this, a, b);
    return *this;
  }

  // precondition: b.lb() != 0 && b.ub() != 0.
  CUDA INLINE constexpr this_type& ediv(basic_type a, basic_type b) {
    tell::zediv(*this, a, b);
    return *this;
  }

  // Let a = fdiv(x, b), this function updates the numerator x according to a and b.
  // precondition: b.lb() != 0 && b.ub() != 0.
  CUDA INLINE constexpr this_type& fdiv_num(basic_type a, basic_type b) {
    tell::zfdiv(a, *this, b);
    return *this;
  }

  // Let a = cdiv(x, b), this function updates the numerator x according to a and b.
  // precondition: b.lb() != 0 && b.ub() != 0.
  CUDA INLINE constexpr this_type& cdiv_num(basic_type a, basic_type b) {
    tell::zcdiv(a, *this, b);
    return *this;
  }

  // Let a = tdiv(x, b), this function updates the numerator x according to a and b.
  // precondition: b.lb() != 0 && b.ub() != 0.
  CUDA INLINE constexpr this_type& tdiv_num(basic_type a, basic_type b) {
    tell::ztdiv(a, *this, b);
    return *this;
  }

  // Let a = ediv(x, b), this function updates the numerator x according to a and b.
  // precondition: b.lb() != 0 && b.ub() != 0.
  CUDA INLINE constexpr this_type& ediv_num(basic_type a, basic_type b) {
    tell::zediv(a, *this, b);
    return *this;
  }

  // Let a = fdiv(b, x), this function updates the denominator x according to a and b.
  CUDA INLINE constexpr this_type& fdiv_den(basic_type a, basic_type b) {
    tell::zfdiv(a, b, *this);
    return *this;
  }

  // Let a = cdiv(b, x), this function updates the denominator x according to a and b.
  CUDA INLINE constexpr this_type& cdiv_den(basic_type a, basic_type b) {
    tell::zcdiv(a, b, *this);
    return *this;
  }

  // Let a = tdiv(b, x), this function updates the denominator x according to a and b.
  // precondition: lb() != 0 && ub() != 0
  CUDA INLINE constexpr this_type& tdiv_den(basic_type a, basic_type b) {
    tell::ztdiv(a, b, *this);
    return *this;
  }

  // Let a = ediv(b, x), this function updates the denominator x according to a and b.
  // precondition: lb() != 0 && ub() != 0
  CUDA INLINE constexpr this_type& ediv_den(basic_type a, basic_type b) {
    tell::zediv(a, b, *this);
    return *this;
  }
};

// Lattice operations

template <class VT, class Arith, class Mem>
CUDA INLINE constexpr ZInterval<VT, Arith, Mem> join(ZInterval<VT, Arith, Mem> a, ZInterval<VT, Arith, Mem> b) {
  a.join(b);
  return a;
}

template <class VT, class Arith, class Mem>
CUDA INLINE constexpr ZInterval<VT, Arith, Mem> meet(ZInterval<VT, Arith, Mem> a, ZInterval<VT, Arith, Mem> b) {
  a.meet(b);
  return a;
}

template <class VT, class Arith, class Mem>
CUDA INLINE constexpr ZInterval<VT, Arith, Mem> join_nobot(ZInterval<VT, Arith, Mem> a, ZInterval<VT, Arith, Mem> b) {
  a.join_nobot(b);
  return a;
}

template<class VT, class Arith, class Mem1, class Mem2>
CUDA INLINE constexpr bool operator==(const ZInterval<VT, Arith, Mem1>& a, const ZInterval<VT, Arith, Mem2>& b)
{
  return a.eq(b);
}

template<class VT, class Arith, class Mem1, class Mem2>
CUDA INLINE constexpr bool operator!=(const ZInterval<VT, Arith, Mem1>& a, const ZInterval<VT, Arith, Mem2>& b)
{
  return !(a == b);
}

template<class VT, class Arith, class Mem>
std::ostream& operator<<(std::ostream &s, const ZInterval<VT, Arith, Mem> &itv) {
  return s << "[" << itv.lb() << "," << itv.ub() << "]";
}

namespace tell {

template <class VT, class Arith, class Prop>
CUDA void splitjoin(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z, ZInterval<VT, Arith>& r, VT a, Prop prop) {
  using battery::min;
  using battery::max;
  if(!r.contains(a) || r.is_singleton()) {
    prop(x, y, z);
  }
  else {
    ZInterval<VT, Arith> r2(r);
    r.ub() = min<VT>(r.ub(), Arith::dec(a));
    ZInterval<VT, Arith> x2(x), y2(y), z2(z); // note: must be declared after modifying `r` since `r` is either x, y, or z.
    prop(x2, y2, z2);
    r = r2;
    r.lb() = max<VT>(r.lb(), a);
    prop(x, y, z);
    if(x2.is_bot() || y2.is_bot() || z2.is_bot()) { return; }
    if(x.is_bot() || y.is_bot() || z.is_bot()) { x = x2; y = y2; z = z2; return; }
    x.join(x2);
    y.join(y2);
    z.join(z2);
    // prop(x,y,z);
  }
}

// Propagator of the subtraction `x = y + z`.
// It is the strongest/best propagator for addition.
// Presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 1.III).
template<class VT, class Arith>
CUDA INLINE constexpr void zadd(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  // x <- x meet (y + z)
  x.add_nobot(y, z);
  if(x.is_bot()) { return; }
  // y <- y meet (x - z)
  y.sub_nobot(x, z);
  if(y.is_bot()) { return; }
  // z <- z meet (x - y)
  z.sub_nobot(x, y);
}

// Propagator of the subtraction `x = y - z`.
// It is the strongest/best propagator for subtraction.
// Presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 1.III).
template<class VT, class Arith>
constexpr void zsub(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  zadd(y, x, z);
}

// Standard multiplication propagator adapted from "Apt, K. R.; and Zoeteweij, P. An Analysis of Arithmetic Constraints on Integer Intervals. Constraints 2007."
// It reaches its fixpoint faster than the propagator of Apt et al., but do not offer additional pruning.
// Presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 2).
template<class VT, class Arith>
CUDA INLINE constexpr void zmul(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  x.mul_nobot(y, z);
  if(x.is_bot()) { return; }
  y.mul_back(x, z);
  if(y.is_bot()) { return; }
  z.mul_back(x, y);
  if(z.is_bot()) { return; }
  x.mul_nobot(y, z);
}

// This propagator for multiplication `x = y * z` is more precise than `zmul` but more costly as it relies on floor and ceil divisions.
// Presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 1.VI).
template<class VT, class Arith>
CUDA constexpr void zmul_precise(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  x.mul(y,z);
  if(x.is_bot()) { return; }
  if(!x.contains(0) || !z.contains(0)) {
    tell::zfdiv(y, x, z);
    tell::zcdiv(y, x, z);
  }
  if(!x.contains(0) || !y.contains(0)) {
    tell::zfdiv(z, x, y);
    tell::zcdiv(z, x, y);
  }
}

// Propagator of the floor division `x = y fdiv z` with `z >= 0`.
// It is the strongest/best propagator for floor division with positive denominator.
// Presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 1.V).
template<class VT, class Arith>
CUDA INLINE constexpr void zfdiv_zpos(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  using battery::min;
  using battery::max;
  z.lb().meet(VT{1});
  if(z.is_bot()) { return; }

  // Z: x.lb * z <= y.ub
  if(x.lb() > VT{0}) { z.ub().meet(Arith::fdiv(y.ub(), x.lb())); }
  else if(x.lb() != VT{0}) { z.lb().meet(Arith::cdiv(y.ub(), x.lb())); }
  else if(y.ub() < VT{0}) { z.meet_bot(); }
  // Z: (x.ub + 1) * z >= y.lb + 1
  // To avoid intermediate overflow of y.lb() + 1
  //  Arith::cdiv(Arith::inc(y.lb()), Arith::inc(x.ub()))
  // is rewritten into
  //  Arith::inc(Arith::fdiv(y.lb(), Arith::inc(x.ub())))
  if(x.ub() > VT{-1}) { z.lb().meet(Arith::clamp_lb(Arith::inc(Arith::fdiv(y.lb(), Arith::inc(x.ub()))))); }
  else if(x.ub() != VT{-1}) { z.ub().meet(Arith::dec(Arith::cdiv(y.lb(), Arith::inc(x.ub())))); }
  else if(y.lb() >= VT{0}) { z.meet_bot(); }
  if(z.is_bot()) { return; }

  // Y: hull of [x.lb*z, (x.ub+1)*z - 1] over the narrowed z.
  y.lb().meet(Arith::clamp_lb(min(Arith::mul(x.lb(), z.lb()), Arith::mul(x.lb(), z.ub()))));
  // Rewritting `(x.ub+1)*z - 1` to avoid overflow in edge cases.
  // y.ub <= (x.ub + 1) * z - 1, which is maximal at z.ub if x.ub >= 0 and at z.lb otherwise.
  // When x.ub >= 0, it is computed as x.ub * z + (z - 1): both terms are non-negative, so an overflow
  // of an intermediate value means the exact bound is not representable (whereas inc(largest) is +oo).
  // When x.ub < 0, the form (x.ub + 1) * z - 1 is kept: x.ub * z could underflow to -oo although
  // x.ub * z + (z - 1) is representable.
  if(x.ub() >= VT{0}) {
    y.ub().meet(Arith::add(Arith::mul(x.ub(), z.ub()), Arith::dec(z.ub())));
  }
  else {
    y.ub().meet(Arith::clamp_ub(Arith::dec(Arith::mul(Arith::inc(x.ub()), z.lb()))));
  }
  if(y.is_bot()) { return; }

  // X: 4-corner hull of fdiv(y, z).
  x.lb().meet(min(min(Arith::fdiv(y.lb(), z.lb()), Arith::fdiv(y.lb(), z.ub())),
                  min(Arith::fdiv(y.ub(), z.lb()), Arith::fdiv(y.ub(), z.ub()))));
  x.ub().meet(max(max(Arith::fdiv(y.lb(), z.lb()), Arith::fdiv(y.lb(), z.ub())),
                  max(Arith::fdiv(y.ub(), z.lb()), Arith::fdiv(y.ub(), z.ub()))));
}

// Propagator of the floor division `x = y fdiv z`.
// It is the strongest/best propagator for floor division.
// Presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 1.V).
template<class VT, class Arith>
CUDA constexpr void zfdiv(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  ZInterval<VT, Arith> x2(x), y2(y), z2(z);
  // CASE 1: z is positive.
  zfdiv_zpos(x, y, z);
  // CASE 2: z is negative: floor(y/z) = floor((-y)/(-z)).
  y2.neg();
  z2.neg();
  zfdiv_zpos(x2, y2, z2);
  y2.neg();
  z2.neg();
  if(x.is_bot() || y.is_bot() || z.is_bot()) {
    x = x2;
    y = y2;
    z = z2;
  }
  else if(!x2.is_bot() && !y2.is_bot() && !z2.is_bot()) {
    x.join(x2);
    y.join(y2);
    z.join(z2);
  }
}

// Propagator of the ceiling division `x = y cdiv z`.
// It is the strongest/best propagator for ceiling division.
// Presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 1.V).
template<class VT, class Arith>
CUDA constexpr void zcdiv(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  ZInterval<VT, Arith> x2(x), y2(y), z2(z);
  // CASE 1: z is positive: ceil(y/z) = -floor((-y)/z).
  x.neg();
  y.neg();
  zfdiv_zpos(x, y, z);
  x.neg();
  y.neg();
  // CASE 2: z is negative: ceil(y/z) = -floor(y/(-z)).
  x2.neg();
  z2.neg();
  zfdiv_zpos(x2, y2, z2);
  x2.neg();
  z2.neg();
  if(x.is_bot() || y.is_bot() || z.is_bot()) {
    x = x2;
    y = y2;
    z = z2;
  }
  else if(!x2.is_bot() && !y2.is_bot() && !z2.is_bot()) {
    x.join(x2);
    y.join(y2);
    z.join(z2);
  }
}

// Propagator of the Euclidean division `x = y ediv z`.
// It is the strongest/best propagator for Euclidean division.
// Presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 1.V).
template<class VT, class Arith>
CUDA constexpr void zediv(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  ZInterval<VT, Arith> x2(x), y2(y), z2(z);
  // CASE 1: z is positive: Euclidean division is the floor division.
  zfdiv_zpos(x, y, z);
  // CASE 2: z is negative: Euclidean division is the ceiling division, ceil(y/z) = -floor(y/(-z)).
  x2.neg();
  z2.neg();
  zfdiv_zpos(x2, y2, z2);
  x2.neg();
  z2.neg();
  if(x.is_bot() || y.is_bot() || z.is_bot()) {
    x = x2;
    y = y2;
    z = z2;
  }
  else if(!x2.is_bot() && !y2.is_bot() && !z2.is_bot()) {
    x.join(x2);
    y.join(y2);
    z.join(z2);
  }
}

// Propagator of the truncated division `x = y tdiv z` with `z >= 0`.
// It is the strongest/best propagator for truncated division with positive denominator.
// Presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 3 in extended version).
template<class VT, class Arith>
CUDA INLINE constexpr void ztdiv_zpos(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  using battery::min;
  using battery::max;
  z.lb().meet(VT{1});
  if(z.is_bot()) { return; }

  if(x.lb() > VT{0}) { z.ub().meet(Arith::fdiv(y.ub(), x.lb())); } // x.lb * z <= y.ub
  else { z.lb().meet(Arith::clamp_lb(Arith::inc(Arith::fdiv(y.ub(), Arith::dec(x.lb()))))); } // (x.lb - 1) * z <= y.ub - 1
  if(x.ub() >= VT{0}) { z.lb().meet(Arith::clamp_lb(Arith::inc(Arith::fdiv(y.lb(), Arith::inc(x.ub()))))); } // (x.ub + 1) * z >= y.lb + 1
  else { z.ub().meet(Arith::fdiv(y.lb(), x.ub())); } // x.ub * z >= y.lb
  if(z.is_bot()) { return; }

  // Y: hull of [tymin(x.lb, z), tymax(x.ub, z)] over the narrowed z.
  if(x.lb() > VT{0}) {
    y.lb().meet(Arith::clamp_lb(min(Arith::mul(x.lb(), z.lb()), Arith::mul(x.lb(), z.ub()))));
  }
  else { // x.lb <= 0: (x.lb - 1) * z + 1 computed as x.lb * z - (z - 1)
    y.lb().meet(min(Arith::sub(Arith::mul(x.lb(), z.lb()), Arith::dec(z.lb())),
                    Arith::sub(Arith::mul(x.lb(), z.ub()), Arith::dec(z.ub()))));
  }

  if(x.ub() < VT{0}) {
    y.ub().meet(Arith::clamp_ub(max(Arith::mul(x.ub(), z.lb()), Arith::mul(x.ub(), z.ub()))));
  }
  else {  // (x.ub + 1) * z - 1 computed as x.ub * z + (z - 1)
    y.ub().meet(max(Arith::add(Arith::mul(x.ub(), z.lb()), Arith::dec(z.lb())),
                    Arith::add(Arith::mul(x.ub(), z.ub()), Arith::dec(z.ub()))));
  }
  if(y.is_bot()) { return; }

  // X: 4-corner hull of tdiv(y, z).
  x.lb().meet(min(min(Arith::tdiv(y.lb(), z.lb()), Arith::tdiv(y.lb(), z.ub())),
                  min(Arith::tdiv(y.ub(), z.lb()), Arith::tdiv(y.ub(), z.ub()))));
  x.ub().meet(max(max(Arith::tdiv(y.lb(), z.lb()), Arith::tdiv(y.lb(), z.ub())),
                  max(Arith::tdiv(y.ub(), z.lb()), Arith::tdiv(y.ub(), z.ub()))));
}

// Propagator of the truncated division `x = y tdiv z`.
// It is the strongest/best propagator for truncated division.
// Presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 3 in extended version).
template<class VT, class Arith>
CUDA constexpr void ztdiv(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  ZInterval<VT, Arith> x2(x), y2(y), z2(z);
  // CASE 1: z is positive.
  ztdiv_zpos(x, y, z);
  // CASE 2: z is negative: trunc(y/z) = -trunc(y/(-z)).
  x2.neg();
  z2.neg();
  ztdiv_zpos(x2, y2, z2);
  x2.neg();
  z2.neg();
  if(x.is_bot() || y.is_bot() || z.is_bot()) {
    x = x2;
    y = y2;
    z = z2;
  }
  else if(!x2.is_bot() && !y2.is_bot() && !z2.is_bot()) {
    x.join(x2);
    y.join(y2);
    z.join(z2);
  }
}

namespace research {

template<class VT, class Arith>
CUDA constexpr void ztdiv_pos_f(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  // y >= 0 slice: trunc(y, z) = floor(y, z).
  ZInterval<VT, Arith> xp(x), yp(y), zp(z);
  yp.lb().meet(VT{0});
  if(!yp.is_bot()) { zfdiv_zpos(xp, yp, zp); }
  // y < 0 slice: trunc(y, z) = ceil(y, z) = -floor(-y, z).
  ZInterval<VT, Arith> xn(x), yn(y), zn(z);
  yn.ub().meet(VT{-1});
  if(!yn.is_bot()) {
    xn.neg();
    yn.neg();
    zfdiv_zpos(xn, yn, zn);
    xn.neg();
    yn.neg();
  }
  // Join the two y-slices (a bot slice contributes nothing).
  bool botp = xp.is_bot() || yp.is_bot() || zp.is_bot();
  bool botn = xn.is_bot() || yn.is_bot() || zn.is_bot();
  if(botp && botn) { x.meet_bot(); y.meet_bot(); z.meet_bot(); }
  else if(botp) { x = xn; y = yn; z = zn; }
  else if(botn) { x = xp; y = yp; z = zp; }
  else {
    x = xp; y = yp; z = zp;
    x.join(xn);
    y.join(yn);
    z.join(zn);
  }
}

// For research-purpose only, use the more efficient `ztdiv` instead.
// This function implements truncated division using fdiv_pos, and it needs 3 joins, instead of 1 join for `ztdiv`.
// This propagator is presented in the paper "Autoformalization of Interval Bound Propagation over Integers", AAAI 2027 (Fig 1.V).
template<class VT, class Arith>
CUDA constexpr void ztdiv_with_fdiv(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  ZInterval<VT, Arith> x2(x), y2(y), z2(z);
  // CASE 1: `z` is positive, `z` is made positive by the semantics of the propagator `zfdiv_zpos`.
  // Quadrant 1 y=[0,oo], z=[1,oo]
  // Quadrant 3 y=[-oo, 0], z=[1,oo]
  ztdiv_pos_f(x, y, z);
  // CASE 2: z is negative: trunc(y/z) = -trunc(y/(-z)).
  // Quadrant 2 y=[0,oo], z=[-oo, -1]
  // Quadrant 4 y=[-oo, 0], z=[-oo, -1]
  x2.neg();
  z2.neg();
  ztdiv_pos_f(x2, y2, z2);
  x2.neg();
  z2.neg();
  if(x.is_bot() || y.is_bot() || z.is_bot()) {
    x = x2;
    y = y2;
    z = z2;
  }
  else if(!x2.is_bot() && !y2.is_bot() && !z2.is_bot()) {
    x.join(x2);
    y.join(y2);
    z.join(z2);
  }
}
}

template<class VT, class Arith>
CUDA INLINE constexpr void zmin(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  x.min_nobot(y, z);
  if(x.is_bot()) { return; }
  y.min_back_nobot(x, z);
  if(y.is_bot()) { return; }
  z.min_back_nobot(x, y);
}

template<class VT, class Arith>
CUDA INLINE constexpr void zmax(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  x.max_nobot(y, z);
  if(x.is_bot()) { return; }
  y.max_back_nobot(x, z);
  if(y.is_bot()) { return; }
  z.max_back_nobot(x, y);
}

template<class VT, class Arith>
CUDA INLINE constexpr void zreq(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  x.lb().meet(VT{0});
  x.ub().meet(VT{1});
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  x.req_nobot(y, z);
  if(x.is_bot()) { return; }
  y.req_back_nobot(x, z);
  if(y.is_bot()) { return; }
  z.req_back_nobot(x, y);
}

template<class VT, class Arith>
CUDA INLINE constexpr void zrleq(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  x.lb().meet(VT{0});
  x.ub().meet(VT{1});
  if(x.is_bot() || y.is_bot() || z.is_bot()) { return; }
  x.rleq_nobot(y, z);
  if(x.is_bot()) { return; }
  y.rleq_lback_nobot(x, z);
  if(y.is_bot()) { return; }
  z.rleq_rback_nobot(x, y);
}

} // namespace tell

namespace ask {

template<class VT, class Arith>
CUDA INLINE constexpr bool zadd(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return x.is_bot() || y.is_bot() || z.is_bot() ||
    (x.is_singleton() && y.is_singleton() && z.is_singleton() && x.lb() == Arith::add(y.lb(), z.lb()));
}

template<class VT, class Arith>
CUDA INLINE constexpr bool zsub(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return zadd(y, x, z);
}

template<class VT, class Arith>
CUDA INLINE constexpr bool zmul(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return x.is_bot() || y.is_bot() || z.is_bot() ||
    (x.is_singleton() &&
      ((y.is_singleton() && z.is_singleton() && x.lb() == Arith::mul(y.lb(), z.lb())) ||
      (x.lb() == VT{0} && (y.is_singleton(0) || z.is_singleton(0)))));
}

template<class VT, class Arith>
CUDA INLINE constexpr bool zfdiv(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return x.is_bot() || y.is_bot() || z.is_bot() ||
         (x.is_singleton() && y.is_singleton() && !z.contains(0) &&
            ((z.is_singleton() && x.lb() == battery::fdiv<VT>(y.lb(), z.lb())) ||
             (x.lb() ==  VT{0} && y.lb() ==  VT{0}))); // 0 = 0 / z (for any z != 0).
}

template<class VT, class Arith>
CUDA INLINE constexpr bool zcdiv(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return x.is_bot() || y.is_bot() || z.is_bot() ||
         (x.is_singleton() && y.is_singleton() && !z.contains(0) &&
            ((z.is_singleton() && x.lb() == battery::cdiv<VT>(y.lb(), z.lb())) ||
             (x.lb() ==  VT{0} && y.lb() ==  VT{0}))); // 0 = 0 / z (for any z != 0).
}

template<class VT, class Arith>
CUDA INLINE constexpr bool ztdiv(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return x.is_bot() || y.is_bot() || z.is_bot() ||
         (x.is_singleton() && y.is_singleton() && !z.contains(0) &&
            ((z.is_singleton() && x.lb() == battery::tdiv<VT>(y.lb(), z.lb())) ||
             (x.lb() ==  VT{0} && y.lb() ==  VT{0}))); // 0 = 0 / z (for any z != 0).
}

template<class VT, class Arith>
CUDA INLINE constexpr bool zediv(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return x.is_bot() || y.is_bot() || z.is_bot() ||
         (x.is_singleton() && y.is_singleton() && !z.contains(0) &&
            ((z.is_singleton() && x.lb() == battery::ediv<VT>(y.lb(), z.lb())) ||
             (x.lb() ==  VT{0} && y.lb() ==  VT{0}))); // 0 = 0 / z (for any z != 0).
}

template<class VT, class Arith>
CUDA INLINE constexpr bool zmin(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return x.is_bot() || y.is_bot() || z.is_bot() ||
    (x.lb() == y.ub() && x.ub() == y.lb() && y.ub() <= z.lb()) ||
    (x.lb() == z.ub() && x.ub() == z.lb() && z.ub() <= y.lb());
}

template<class VT, class Arith>
CUDA INLINE constexpr bool zmax(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return x.is_bot() || y.is_bot() || z.is_bot() ||
    (x.lb() == y.ub() && x.ub() == y.lb() && y.lb() >= z.ub()) ||
    (x.lb() == z.ub() && x.ub() == z.lb() && z.lb() >= y.ub());
}

// precondition: x <= [0,1]
template<class VT, class Arith>
CUDA INLINE constexpr bool zreq(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return x.is_bot() || y.is_bot() || z.is_bot() ||
    (x.lb() == VT{1} && y.ub() == z.lb() && y.lb() == z.ub()) ||
    (x.ub() == VT{0} && (y.ub() < z.lb() || y.lb() > z.ub()));
}

// precondition: x <= [0,1]
template<class VT, class Arith>
CUDA INLINE constexpr bool zrleq(ZInterval<VT, Arith>& x, ZInterval<VT, Arith>& y, ZInterval<VT, Arith>& z) {
  return x.is_bot() || y.is_bot() || z.is_bot() ||
    (x.lb() == VT{1} && y.ub() <= z.lb()) ||
    (x.ub() == VT{0} && y.lb() > z.ub());
}

} // namespace ask

} // namespace lala

#endif
