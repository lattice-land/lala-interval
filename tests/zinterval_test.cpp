// Copyright 2026 Pierre Talbot

#include <climits>
#include <sstream>
#include <string>
#include <gtest/gtest.h>
#include "lala/zinterval.hpp"
#include "generic_lattice_test.hpp"

using zitv = lala::ZInterval<int, lala::InfinityArithmetic<int>, battery::local_memory>;
using azitv = lala::ZInterval<int, lala::InfinityArithmetic<int>, battery::atomic_memory<>>;
using zitv_f = lala::ZInterval<float, lala::InfinityArithmetic<float>, battery::local_memory>;
using azitv_f = lala::ZInterval<float, lala::InfinityArithmetic<float>, battery::atomic_memory<>>;
using zitv_d = lala::ZInterval<double, lala::InfinityArithmetic<double>, battery::local_memory>;
using azitv_d = lala::ZInterval<double, lala::InfinityArithmetic<double>, battery::atomic_memory<>>;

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

TEST(ZITVTest, Conversion) {
  using inf64 = lala::ZInterval<long long>;
  using inf32 = lala::ZInterval<int>;
  using bounded32 = lala::ZInterval<int, lala::BoundedArithmetic<int>>;
  const long long big = 1LL << 40;
  EXPECT_EQ(inf32(inf64(-3, 7)), inf32(-3, 7));
  EXPECT_EQ(bounded32(inf64(-3, 7)), bounded32(-3, 7));
  EXPECT_TRUE(inf32(inf64::top()).is_top());
  EXPECT_TRUE(inf32(inf64::bot()).is_bot());
  EXPECT_TRUE(bounded32(inf64(4, 3)).is_bot());
  EXPECT_TRUE(inf64(inf32::top()).is_top());
  // The bounds that are not representable are relaxed.
  EXPECT_TRUE(inf32(inf64(-big, big)).is_top());
  EXPECT_EQ(inf32(inf64(big, big)), inf32(INT_MAX - 1, INT_MAX));
  EXPECT_EQ(inf32(inf64(-big, -big)), inf32(INT_MIN, -(INT_MAX - 1)));
  EXPECT_EQ(inf32(inf64(5, big)), inf32(5, INT_MAX));
}

TEST(ZITVTest, Count) {
  using inf32 = lala::ZInterval<int>;
  using inf64 = lala::ZInterval<long long>;
  EXPECT_EQ(inf32(-2, 3).count().load(), 6u);
  EXPECT_EQ(inf32(-2000000000, 2000000000).count().load(), 4000000001u);
  EXPECT_EQ(inf64(-(1LL << 62), 1LL << 62).count().load(), (1ULL << 63) + 1);
  EXPECT_TRUE(inf32::top().count().is_top());
}

/** The floating-point types represent integers, exactly up to 2^24 (`float`) and 2^53 (`double`). */
TEST(ZITVTest, FloatingPointConversion) {
  using inf64 = lala::ZInterval<long long>;
  using inf32 = lala::ZInterval<int>;
  using bounded_f = lala::ZInterval<float, lala::BoundedArithmetic<float>>;
  const long long max_f = (1LL << 24) - 1;
  const long long max_d = (1LL << 53) - 1;
  EXPECT_EQ(zitv_d(inf64(-3, 7)), zitv_d(-3, 7));
  EXPECT_EQ(inf64(zitv_d(-3, 7)), inf64(-3, 7));
  EXPECT_EQ(bounded_f(inf64(-3, 7)), bounded_f(-3, 7));
  EXPECT_EQ(inf32(bounded_f(-3, 7)), inf32(-3, 7));
  EXPECT_EQ(zitv_f(zitv_d(-3, 7)), zitv_f(-3, 7));
  EXPECT_TRUE(zitv_f(inf64::top()).is_top());
  EXPECT_TRUE(inf64(zitv_f::top()).is_top());
  EXPECT_TRUE(zitv_f(inf64::bot()).is_bot());
  EXPECT_TRUE(inf64(zitv_d::bot()).is_bot());
  // The limits are preserved, the values above are relaxed.
  EXPECT_EQ(inf64(zitv_f(inf64(-max_f, max_f))), inf64(-max_f, max_f));
  EXPECT_EQ(inf64(zitv_d(inf64(-max_d, max_d))), inf64(-max_d, max_d));
  EXPECT_TRUE(zitv_f(inf64(-max_f - 1, max_f + 1)).is_top());
  EXPECT_TRUE(zitv_d(inf64(-max_d - 1, max_d + 1)).is_top());
  EXPECT_EQ(zitv_f(inf64(max_d, max_d)), zitv_f(max_f, zitv_f::ub_type::top()));
  EXPECT_EQ(zitv_f(inf64(-max_d, -max_d)), zitv_f(zitv_f::lb_type::top(), -max_f));
  EXPECT_TRUE(inf32(zitv_d(-(double)max_d, (double)max_d)).is_top());
  EXPECT_EQ(inf32(zitv_d(5, (double)max_d)), inf32(5, INT_MAX));
  // Values that are finite, but too large to be exact in the source.
  EXPECT_EQ(inf32(zitv_d(-1e300, 1e300)), inf32::top());
  EXPECT_EQ(inf64(zitv_d(1e300, 1e300)), inf64(max_d, inf64::ub_type::top()));
}

template <class Itv>
void midpoint_count_test() {
  using VT = typename Itv::value_type;
  for(int l = -5; l <= 5; ++l) {
    for(int u = l; u <= 5; ++u) {
      Itv i{static_cast<VT>(l), static_cast<VT>(u)};
      EXPECT_EQ(i.midpoint(), static_cast<VT>(battery::fdiv(l + u, 2))) << i;
      EXPECT_EQ(i.count().load(), static_cast<size_t>(u - l + 1)) << i;
    }
  }
  // The two halves `[l, m]` and `[m+1, u]` are not empty, up to the limits.
  const VT max = Itv::arithmetic_type::largest();
  for(int k = 1; k < 20; ++k) {
    for(const Itv& i : {Itv(max - k - 1, max - k), Itv(max - k, max), Itv(-max, -max + k), Itv(-max, max - k), Itv(-max + k, max)}) {
      EXPECT_LE(i.lb().load(), i.midpoint()) << i;
      EXPECT_LT(i.midpoint(), i.ub().load()) << i;
    }
  }
  EXPECT_EQ(Itv(-max, max).count().load(), 2 * static_cast<size_t>(max) + 1);
}

TEST(ZITVTest, MidpointAndCount) {
  midpoint_count_test<zitv>();
  midpoint_count_test<zitv_f>();
  midpoint_count_test<zitv_d>();
  midpoint_count_test<lala::ZInterval<long long>>();
  midpoint_count_test<lala::ZInterval<int, lala::BoundedArithmetic<int>>>();
  midpoint_count_test<lala::ZInterval<double, lala::BoundedArithmetic<double>>>();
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

/** The text is the same with `print()` and `operator<<`. */
template <class Itv>
void print_test(const Itv& itv, const std::string& lb, const std::string& ub) {
  ::testing::internal::CaptureStdout();
  itv.print();
  EXPECT_EQ(::testing::internal::GetCapturedStdout(), "[" + lb + "," + ub + "]");
  ::testing::internal::CaptureStdout();
  itv.print_lb();
  EXPECT_EQ(::testing::internal::GetCapturedStdout(), lb);
  ::testing::internal::CaptureStdout();
  itv.print_ub();
  EXPECT_EQ(::testing::internal::GetCapturedStdout(), ub);
  std::ostringstream s;
  s << itv;
  EXPECT_EQ(s.str(), "[" + lb + "," + ub + "]");
}

/** The bounds are printed as integers, whatever the type used to represent them. */
template <class VT>
void print_integers_test() {
  using Itv = lala::ZInterval<VT>;
  using LB = typename Itv::lb_type;
  using UB = typename Itv::ub_type;
  const VT max = Itv::arithmetic_type::largest();
  const std::string max_str = std::to_string(static_cast<long long>(max));
  print_test(Itv(-2, 7), "-2", "7");
  print_test(Itv(0, 0), "0", "0");
  print_test(Itv(-max, max), "-" + max_str, max_str);
  print_test(Itv::top(), "-inf", "inf");
  print_test(Itv(LB(-5), UB::top()), "-5", "inf");
  print_test(Itv(LB::top(), UB(5)), "-inf", "5");
  print_test(Itv::bot(), "inf", "-inf");
  print_test(lala::ZInterval<VT, lala::BoundedArithmetic<VT>>(-2, 7), "-2", "7");
}

TEST(ZITVTest, Print) {
  print_integers_test<short>();
  print_integers_test<int>();
  print_integers_test<long long>();
  print_integers_test<float>();
  print_integers_test<double>();
  print_test(zitv_f(-0.0f, 0.0f), "0", "0");
}
