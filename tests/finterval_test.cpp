// Copyright 2026 Yi-Nung Tsao

#include "../include/lala/finterval.hpp"

#include <sstream>
#include <string>
#include <gtest/gtest.h>
#include "generic_lattice_test.hpp"
#include "lala/finterval.hpp"

using fitv_f = lala::FInterval<float, battery::local_memory>;
using afitv_f = lala::FInterval<float, battery::atomic_memory<>>;
using fitv_d = lala::FInterval<double, battery::local_memory>;
using afitv_d = lala::FInterval<double, battery::atomic_memory<>>;
//using fitv_ld = lala::FInterval<long double, battery::local_memory>;
//using afitv_ld = lala::FInterval<long double, battery::atomic_memory<>>;

template <class ITV>
void generic_FITV_test() {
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
}

TEST(FITVTest, LatticeOperation) {
  generic_FITV_test<fitv_f>();
  generic_FITV_test<afitv_f>();
  generic_FITV_test<fitv_d>();
  generic_FITV_test<afitv_d>();
  // generic_FITV_test<fitv_ld>();
  // generic_FITV_test<afitv_ld>();
}



template <class T>
std::string printed(const T& x) {
  ::testing::internal::CaptureStdout();
  x.print();
  return ::testing::internal::GetCapturedStdout();
}

template <class T>
std::string streamed(const T& x) {
  std::ostringstream s;
  s << x << " " << 1.23456789;
  return s.str();
}

/** The exact value of the bounds is printed, otherwise a solution might be outside of the interval printed. */
TEST(FITVTest, Print) {
  const std::string tenth = "0.1000000000000000055511151231257827021181583404541015625";
  EXPECT_EQ(printed(fitv_d(-2.5, 0.1)), "[-2.5, " + tenth + "]\n");
  EXPECT_EQ(printed(fitv_d::top()), "[-inf, inf]\n");
  EXPECT_EQ(printed(fitv_f(0.1f, 1)), "[0.100000001490116119384765625, 1]\n");
  // The precision of the stream is restored.
  EXPECT_EQ(streamed(fitv_d(-2.5, 0.1)), "[-2.5," + tenth + "] 1.23457");
  EXPECT_EQ(streamed(fitv_d::top()), "[-inf,inf] 1.23457");
  EXPECT_EQ(std::stod(printed(fitv_d(1e-60, 1).lb())), 1e-60);
}
