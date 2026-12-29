// Copyright 2026 Pierre Talbot

#include <gtest/gtest.h>
#include "lala/zinterval.hpp"
#include "generic_lattice_test.hpp"

using zitv = lala::ZInterval<int, battery::local_memory>;
using azitv = lala::ZInterval<int, battery::atomic_memory<>>;
using zitv_f = lala::ZInterval<float, battery::local_memory>;
using azitv_f = lala::ZInterval<float, battery::atomic_memory<>>;
using zitv_d = lala::ZInterval<double, battery::local_memory>;
using azitv_d = lala::ZInterval<double, battery::atomic_memory<>>;

template <class ITV>
void generic_ZITV_test() {
  bot_top_test(ITV(5));
  EXPECT_TRUE(ITV(10).lt(ITV::top()));
  EXPECT_FALSE(ITV(0).lt(ITV(10)));
  EXPECT_FALSE(ITV(0).leq(ITV(10)));
  EXPECT_TRUE(ITV::bot().lt(ITV(10)));
  join_meet_generic_test(ITV::bot(), ITV::top());
  join_meet_generic_test(ITV(0), ITV(0));
  join_meet_generic_test(ITV(0), ITV(0, 5));
  join_meet_generic_test(ITV(0), ITV(-5, 5));
  join_meet_generic_test(ITV(-1, 1), ITV(-5, 5));
  join_meet_generic_test(ITV(-1, 1), ITV::top());
  join_meet_generic_test(ITV::bot(), ITV(-5, 5));
  join_meet_generic_test(ITV(1,0), ITV(-5, 5));
  join_meet_generic_test(ITV(10,-10), ITV(-5, 5));
}

TEST(ZITVTest, LatticeOperation) {
  generic_ZITV_test<zitv>();
  generic_ZITV_test<azitv>();
  generic_ZITV_test<zitv_f>();
  generic_ZITV_test<azitv_f>();
  generic_ZITV_test<zitv_d>();
  generic_ZITV_test<azitv_d>();
}



using ztv = lala::ZInterval<int>;

template <class Prop>
void expect_mod(Prop prop, ztv x, ztv y, ztv z, ztv ex, ztv ey, ztv ez) {
  prop(x, y, z);
  EXPECT_EQ(x, ex);
  EXPECT_EQ(y, ey);
  EXPECT_EQ(z, ez);
}

TEST(ZITVTest, Modulus) {
  using namespace lala::tell;
  const ztv top = ztv::top();
  // Constant modulus: the remainder is in [0, z-1], and `y` is moved to the closest values with a supported remainder.
  expect_mod(zfmod<int, lala::InfinityArithmetic<int>>, top, ztv(0, 10), ztv(3), ztv(0, 2), ztv(0, 10), ztv(3));
  expect_mod(zfmod<int, lala::InfinityArithmetic<int>>, ztv(2), ztv(0, 10), ztv(3), ztv(2), ztv(2, 8), ztv(3));
  {
    ztv x(2), y(3, 4), z(3); // 3 mod 3 = 0 and 4 mod 3 = 1.
    zfmod(x, y, z);
    EXPECT_TRUE(x.is_bot() || y.is_bot() || z.is_bot());
  }
  expect_mod(zfmod<int, lala::InfinityArithmetic<int>>, top, top, ztv(5), ztv(0, 4), top, ztv(5));
  expect_mod(zfmod<int, lala::InfinityArithmetic<int>>, top, ztv(0, 10), ztv(-3), ztv(-2, 0), ztv(0, 10), ztv(-3));
  // Constant quotient: 0 <= y < z implies x = y.
  expect_mod(zfmod<int, lala::InfinityArithmetic<int>>, ztv(2, 100), ztv(0, 4), ztv(5, 10), ztv(2, 4), ztv(2, 4), ztv(5, 10));
  // The other moduli on singletons.
  expect_mod(zcmod<int, lala::InfinityArithmetic<int>>, top, ztv(7), ztv(3), ztv(-2), ztv(7), ztv(3));
  expect_mod(zemod<int, lala::InfinityArithmetic<int>>, top, ztv(-7), ztv(-3), ztv(2), ztv(-7), ztv(-3));
  expect_mod(ztmod<int, lala::InfinityArithmetic<int>>, top, ztv(-7), ztv(3), ztv(-1), ztv(-7), ztv(3));
  expect_mod(ztmod<int, lala::InfinityArithmetic<int>>, top, ztv(-10, 10), ztv(-4, 4), ztv(-3, 3), ztv(-10, 10), ztv(-4, 4));
  // Finding the divisors of 91 is out of reach of a constant-time propagator, but the result is sound.
  ztv x(0), y(91), z(2, 9);
  zfmod(x, y, z);
  EXPECT_TRUE(z.contains(7));
}
