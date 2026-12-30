// Copyright 2026 Pierre Talbot

#include <climits>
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
  EXPECT_EQ(inf32(inf64(-big, -big)), inf32(INT_MIN, INT_MIN + 1));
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
