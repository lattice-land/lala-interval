/**  g++ -std=c++17 -march=native -fopenmp \
     -I"$HOME/repositories/resources/apron/" \
     -I"$HOME/repositories/resources/apron/apron/" \
     -I"$HOME/repositories/resources/apron/box/" \
     -L"$HOME/repositories/resources/apron/apron/" \
     -L"$HOME/repositories/resources/apron/box/" \
      apron_div.cpp \
      -lapron \
      -lboxD

*/


#include <cstdio>
#include <cassert>
#include <limits>
#include <climits>
#include <algorithm>
#include <cstring>
#include <cmath>
#include <cfenv>
#include <bit>
#include <vector>
#include <iostream>
#include <unordered_map>
#include <chrono>
#include <omp.h>

#define INF std::numeric_limits<int>::max()
#define MINF std::numeric_limits<int>::min()

template<class T> constexpr T min(T a, T b) {
  return std::min(a, b);
}

template<class T> constexpr T max(T a, T b) {
  return std::max(a, b);
}

using value_t = int;

struct Itv {
  value_t l;
  value_t u;
  Itv(): l(MINF), u(INF) {}
  Itv(const Itv&) = default;
  Itv(value_t l, value_t u): l(l), u(u){}
  value_t lb() const { return l; }
  value_t& lb() { return l; }
  value_t ub() const { return u; }
  value_t& ub() { return u; }
  bool is_bot() const { return l > u || l == INF || u == MINF; }
  void join(const Itv& other) { l = min(l, other.l); u = max(u, other.u); }
  void joinbot(const Itv& other) {
    int mask = (is_bot() ? 0 : 1) | (other.is_bot() ? 0 : 2);
    switch(mask) {
      case 0: l = INF; u = MINF; break;
      case 1: break;
      case 2: l = other.l; u = other.u; break;
      case 3: join(other); break;
      default: assert(false);
    }
  }
  void meet(const Itv& other) { l = max(l, other.l); u = min(u, other.u); }
  void meet_bot() { l = INF; u = MINF; }
  Itv neg() const { return Itv(-u, -l); }
  static Itv top() { return Itv(MINF, INF); }
  static Itv bot() { return Itv(INF, MINF); }
};

static Itv fjoin(const Itv& a, const Itv& b) {
  return Itv(min(a.l, b.l), max(a.u, b.u));
}

static Itv fjoinbot(const Itv& a, const Itv& b) {
  int mask = (a.is_bot() ? 0 : 1) | (b.is_bot() ? 0 : 2);
  switch(mask) {
    case 0: return Itv::bot();
    case 1: return a;
    case 2: return b;
    case 3: return fjoin(a, b);
    default: assert(false); return Itv::bot();
  }
}

bool operator<=(const Itv& a, const Itv& b)
{
  return a.lb() >= b.lb() && a.ub() <= b.ub();
}

bool operator==(const Itv& a, const Itv& b) {
  return a.lb() == b.lb() && a.ub() == b.ub();
}

bool operator!=(const Itv& a, const Itv& b)
{
  return !(a == b);
}

enum Sig { MUL, TDIV, FDIV, CDIV, EDIV };

/** Signum function, https://stackoverflow.com/a/4609795/2231159 */
template <class T>
constexpr int signum(T val) {
  return (T(0) < val) - (val < T(0));
}

// Truncated division and modulus, by default in C++.
template <class T>
constexpr T tdiv(T x, T y) {
  static_assert(std::is_integral_v<T>, "tdiv only works on integer values.");
  return x / y;
}

// Floor division and modulus, see (Leijen D. (2003). Division and Modulus for Computer Scientists).
template <class T>
constexpr T fdiv(T x, T y) {
  static_assert(std::is_integral_v<T>, "fdiv only works on integer values.");
  return x / y - (signum(x % y) == -signum(y));
}

// Ceil division and modulus.
template <class T>
constexpr T cdiv(T x, T y) {
  static_assert(std::is_integral_v<T>, "cdiv only works on integer values.");
  return x / y + (signum(x % y) == signum(y));
}

// Euclidean division and modulus, see (Leijen D. (2003). Division and Modulus for Computer Scientists).
template <class T>
constexpr T ediv(T x, T y) {
  static_assert(std::is_integral_v<T>, "ediv only works on integer values.");
  return x / y - ((x % y >= 0) ? 0 : signum(y));
}

value_t div(value_t a, Sig op, value_t b) {
  switch(op) {
    case TDIV: return tdiv(a, b);
    case CDIV: return cdiv(a, b);
    case FDIV: return fdiv(a, b);
    case EDIV: return ediv(a, b);
    default: assert(false); return a;
  }
}

value_t op(value_t a, Sig op, value_t b) {
  switch(op) {
    case TDIV:
    case CDIV:
    case FDIV:
    case EDIV: return div(a, op, b);
    case MUL: return a * b;
    default: assert(false); return a;
  }
}

// Some defines to make the code more readable, and closer from the paper, without introducing local variables.
#define xl r1.lb()
#define xu r1.ub()
#define yl r2.lb()
#define yu r2.ub()
#define zl r3.lb()
#define zu r3.ub()

/* Greatest Fixpoint */
template <class Prop>
size_t gfp(Sig sig, Itv& x2, Itv& y2, Itv& z2, Prop p) {
  Itv x3, y3, z3;
  size_t iter = 0;
  do {
    x3 = x2;
    y3 = y2;
    z3 = z2;
    p(sig, x2, y2, z2);
    iter++;
    // printf("  Abstract x=[%d,%d] y=[%d,%d] z=[%d,%d]\n", x2.lb(), x2.ub(), y2.lb(), y2.ub(), z2.lb(), z2.ub());
  } while(!(x2.is_bot() || y2.is_bot() || z2.is_bot()) && (x2 != x3 || y2 != y3 || z2 != z3));
  return iter;
}

/* CONCRETE PROPAGATION. */

bool is_div(Sig sig) {
  return sig == TDIV || sig == CDIV || sig == FDIV || sig == EDIV;
}

void concrete_propagation(Sig sig, Itv& r1, Itv& r2, Itv& r3) {
  Itv x2 = Itv::bot();
  Itv y2 = Itv::bot();
  Itv z2 = Itv::bot();
  for(int a = xl; a <= xu; ++a) {
    for(int b = yl; b <= yu; ++b) {
      for(int c = zl; c <= zu; ++c) {
        if((!is_div(sig) || c != 0) && a == op(b, sig, c)) {
          x2.join(Itv(a,a));
          y2.join(Itv(b,b));
          z2.join(Itv(c,c));
        }
      }
    }
  }
  r1.meet(x2);
  r2.meet(y2);
  r3.meet(z2);
}

#undef xl
#undef xu
#undef yl
#undef yu
#undef zl
#undef zu
#undef INF
#undef MINF

#include <apron/ap_abstract1.h>
#include <apron/ap_interval.h>
#include <box/box.h>

void propagate_div_apron(Sig sig, Itv& r1, Itv& r2, Itv& r3) {
    // Create intervals
    ap_interval_t *ix = ap_interval_alloc();
    ap_interval_t *iy = ap_interval_alloc();
    ap_interval_t *iz = ap_interval_alloc();

    ap_interval_set_int(ix, r1.lb(), r1.ub());
    ap_interval_set_int(iy, r2.lb(), r2.ub());
    ap_interval_set_int(iz, r3.lb(), r3.ub());

    // Create division rounding mode.
    auto divrounding = AP_RDIR_ZERO;
    switch(sig) {
      case TDIV: divrounding = AP_RDIR_ZERO; break;
      case FDIV: divrounding = AP_RDIR_DOWN; break;
      case CDIV: divrounding = AP_RDIR_UP; break;
      default: printf("unsupported division in Apron\n"); exit(1);
    }

    /* 1) Manager for the box/interval domain */
    ap_manager_t *man = box_manager_alloc();

    /* 2) Environment: integer variables X,Y,Z */
    ap_var_t intvars[3];
    intvars[0] = (ap_var_t)"X";
    intvars[1] = (ap_var_t)"Y";
    intvars[2] = (ap_var_t)"Z";

    ap_environment_t *env = ap_environment_alloc(intvars, 3, NULL, 0);

    ap_interval_t* itvs[3];
    itvs[0] = ix;
    itvs[1] = iy;
    itvs[2] = iz;

    ap_abstract1_t a = ap_abstract1_of_box(
      man, env, intvars, itvs, 3
    );

    /* Build rounded division expression */
    ap_texpr1_t *eX = ap_texpr1_var(env, (ap_var_t)"X");
    ap_texpr1_t *eY = ap_texpr1_var(env, (ap_var_t)"Y");
    ap_texpr1_t *eZ = ap_texpr1_var(env, (ap_var_t)"Z");

    ap_texpr1_t *eDiv =
        ap_texpr1_binop(AP_TEXPR_DIV,
                        eY,
                        eZ,
                        AP_RTYPE_INT,
                        divrounding);

    /* 6) Build expression X - trunc(Y/Z) */

    ap_texpr1_t *eEq =
        ap_texpr1_binop(AP_TEXPR_SUB,
                        eX,
                        eDiv,
                        AP_RTYPE_INT,
                        divrounding);

    /* 7) Turn it into the test: X - trunc(Y/Z) == 0 */
    ap_tcons1_t c = ap_tcons1_make(AP_CONS_EQ, eEq, NULL);

    ap_tcons1_array_t arr = ap_tcons1_array_make(env, 1);
    ap_tcons1_array_set(&arr, 0, &c);

    /* 8) Meet the abstract value with the test */
    ap_abstract1_meet_tcons_array(man, true, &a, &arr);

    ap_box1_t box = ap_abstract1_to_box(man, &a);
    // ap_box1_fprint(stdout, &box);
    r1.meet(Itv((int)(box.p[0]->inf->val.dbl), (int)(box.p[0]->sup->val.dbl)));
    r2.meet(Itv((int)(box.p[1]->inf->val.dbl), (int)(box.p[1]->sup->val.dbl)));
    r3.meet(Itv((int)(box.p[2]->inf->val.dbl), (int)(box.p[2]->sup->val.dbl)));

    /* 10) Cleanup */
    ap_box1_clear(&box);
    ap_tcons1_array_clear(&arr);
    ap_interval_free(ix);
    ap_interval_free(iy);
    ap_interval_free(iz);
    ap_abstract1_clear(man, &a);
    ap_environment_free(env);
    ap_manager_free(man);
}

struct Statistics {
  size_t incomplete;
  size_t bottom_propagations;
  size_t idempotent_propagations;
  size_t bottom_concrete;
  int64_t abstract_propag_ns;
  int64_t concrete_propag_ns;
  std::unordered_map<size_t, size_t> fp_iterations;
  Statistics() : abstract_propag_ns(0), concrete_propag_ns(0), idempotent_propagations(0), bottom_propagations(0), bottom_concrete(0), incomplete(0) {}
  void merge(const Statistics& other) {
    incomplete += other.incomplete;
    abstract_propag_ns += other.abstract_propag_ns;
    concrete_propag_ns += other.concrete_propag_ns;
    idempotent_propagations += other.idempotent_propagations;
    bottom_propagations += other.bottom_propagations;
    bottom_concrete += other.bottom_concrete;
    for(const auto& [iter, count] : other.fp_iterations) {
      fp_iterations[iter] += count;
    }
  }

  void print(size_t total) {
    std::cout << "  Total concrete propagation time (ms): " << concrete_propag_ns / 1000000 << std::endl;
    std::cout << "  Total abstract propagation time (ms): " << abstract_propag_ns / 1000000 << std::endl;
    for(const auto& [iter, count] : fp_iterations) {
      printf("  Iterations to fixpoint: %zu, Count: %zu\n", iter, count);
    }
    printf("Bottom propagations: %zu (%.2f%%)\n", bottom_propagations, 100.0 * (double)bottom_propagations / (double)total);
    printf("Bottom concrete propagations: %zu (%.2f%%)\n", bottom_concrete, 100.0 * (double)bottom_concrete / (double)total);
    printf("Idempotent propagations: %zu (%.2f%%)\n", idempotent_propagations, 100.0 * (double)idempotent_propagations / (double)total);
    printf("Double propagations: %zu (%.2f%%)\n", fp_iterations[1] + fp_iterations[2], 100.0 * (double)( fp_iterations[1]+fp_iterations[2]) / (double)total);
    printf("Triple propagations: %zu (%.2f%%)\n", fp_iterations[1] + fp_iterations[2] + fp_iterations[3], 100.0 * (double)( fp_iterations[1]+fp_iterations[2]+fp_iterations[3]) / (double)total);
  }

  void print_csv(size_t total) {
    std::string iters = "\"{";
    for(const auto& [iter, count] : fp_iterations) {
      iters += std::to_string(iter) + ":" + std::to_string(count) + ",";
    }
    iters.pop_back();
    iters += "}\"";
    std::cout << (concrete_propag_ns / 1000000) << "," << (abstract_propag_ns / 1000000) << ",";
    std::cout << bottom_propagations << "," << (100.0 * (double)bottom_propagations / (double)total) << ",";
    std::cout << bottom_concrete << "," << (100.0 * (double)bottom_concrete / (double)total) << ",";
    std::cout << idempotent_propagations << "," << (100.0 * (double)idempotent_propagations / (double)total) << ",";
    std::cout << iters << ",";
    std::cout << incomplete;
  }
};

template <class Prop>
int propagate(Sig sig, int xl, int xu, int yl, int yu, int zl, int zu,
              Statistics& stats, Prop p)
{
  int not_best = 0;
  Itv x2(xl, xu);
  Itv y2(yl, yu);
  Itv z2(zl, zu);

  // Compute the concrete intervals.
  Itv cx(x2);
  Itv cy(y2);
  Itv cz(z2);

  auto start = std::chrono::steady_clock::now();
  concrete_propagation(sig, cx, cy, cz);
  auto end = std::chrono::steady_clock::now();
  stats.concrete_propag_ns += std::chrono::duration_cast<std::chrono::nanoseconds>(end - start).count();

  // Compute the abstract intervals.
  start = std::chrono::steady_clock::now();
  size_t iter = gfp(sig, x2, y2, z2, p);
  end = std::chrono::steady_clock::now();
  stats.abstract_propag_ns += std::chrono::duration_cast<std::chrono::nanoseconds>(end - start).count();
  stats.fp_iterations[iter]++;
  if(iter == 1 || (iter == 2 && !(x2.is_bot() || y2.is_bot() || z2.is_bot()))) {
    stats.idempotent_propagations++;
  }
  bool abstract_bot = x2.is_bot() || y2.is_bot() || z2.is_bot();
  stats.bottom_propagations += abstract_bot ? 1 : 0;
  bool concrete_bot = cx.is_bot() || cy.is_bot() || cz.is_bot();
  stats.bottom_concrete += concrete_bot ? 1 : 0;

  // If they are both at bottom, the propagator is sound and complete on the tested values.
  if(!(abstract_bot && concrete_bot)) {
    // Check soundness.
    if(abstract_bot || !(cx <= x2 && cy <= y2 && cz <= z2)) {
      printf("Unsound propagator for x=[%d,%d] y=[%d,%d] z=[%d,%d]\n", xl, xu, yl, yu, zl, zu);
      printf("  Concrete x=[%d,%d] y=[%d,%d] z=[%d,%d]\n", cx.lb(), cx.ub(), cy.lb(), cy.ub(), cz.lb(), cz.ub());
      printf("  Abstract x=[%d,%d] y=[%d,%d] z=[%d,%d]\n", x2.lb(), x2.ub(), y2.lb(), y2.ub(), z2.lb(), z2.ub());
      exit(1);
    }
    // Check best propagator.
    else if(cx != x2 || cy != y2 || cz != z2) {
      // Check completeness on singleton
      if(x2.lb() == x2.ub() && y2.lb() == y2.ub() && z2.lb() == z2.ub()) {
        // printf("Incomplete propagator on singleton for x=[%d,%d] y=[%d,%d] z=[%d,%d]\n", xl, xu, yl, yu, zl, zu);
        // printf("  Concrete x=[%d,%d] y=[%d,%d] z=[%d,%d]\n", cx.lb(), cx.ub(), cy.lb(), cy.ub(), cz.lb(), cz.ub());
        // printf("  Abstract x=[%d,%d] y=[%d,%d] z=[%d,%d]\n", x2.lb(), x2.ub(), y2.lb(), y2.ub(), z2.lb(), z2.ub());
        // exit(1);
        ++stats.incomplete;
        ++not_best;
      }
      else {
        // if(not_best < 100) {
        // if(concrete_bot) {
          // printf("Sound but not the best propagator for x=[%d,%d] y=[%d,%d] z=[%d,%d]\n", xl, xu, yl, yu, zl, zu);
          // printf("  Concrete x=[%d,%d] y=[%d,%d] z=[%d,%d]\n", cx.lb(), cx.ub(), cy.lb(), cy.ub(), cz.lb(), cz.ub());
          // printf("  Abstract x=[%d,%d] y=[%d,%d] z=[%d,%d]\n", x2.lb(), x2.ub(), y2.lb(), y2.ub(), z2.lb(), z2.ub());
        // }
        // exit(1);
        ++not_best;
      }
    }
  }
  return not_best;
}

enum PropKind {
  BASIC_DIV
};

const char* sig_to_string(Sig sig) {
  switch(sig) {
    case FDIV: return "FDIV";
    case CDIV: return "CDIV";
    case TDIV: return "TDIV";
    case EDIV: return "EDIV";
    default: return "UNKNOWN_SIG";
  }
}

const char* prop_kind_to_string(PropKind prop_kind) {
  switch(prop_kind) {
    case BASIC_DIV: return "BASIC_DIV";
    default: return "UNKNOWN_PROP_KIND";
  }
}

int main(int argc, char** argv) {
  bool csv = true;
  if(csv) {
    printf("operation,propagator,width,total,not_best,not_best_percentage,best,best_percentage,concrete_time_ms,abstract_time_ms,bottom_propagations,bottom_propagations_percent,bottom_concrete_propagations,bottom_concrete_propagations_percent,idempotent_propagations,idempotent_propagations_percent,fixpoint_iterations_dict,num_incomplete\n");
  }

  std::vector<Sig> ops = {FDIV, CDIV, TDIV};
  PropKind prop_kind = BASIC_DIV;
  for(Sig sig : ops) {
    std::vector<Statistics> stats_list(omp_get_max_threads());
    size_t not_best = 0;
    size_t total = 0;
    std::unordered_map<size_t, size_t> fp_iterations;
    int64_t abstract_propag_ns = 0;
    int64_t concrete_propag_ns = 0;
    int max = 20;
    for(int bound = 0; bound <= max; ++bound) {
    // if(true) { int bound = 2;
      Itv x = Itv(-bound, bound);
      Itv y = Itv(-bound, bound);
      Itv z = Itv(-bound, bound);

      #pragma omp parallel for collapse(4) schedule(dynamic)
      for(int xl = x.lb(); xl <= x.ub(); ++xl) {
      for(int xu = x.lb(); xu <= x.ub(); ++xu) {
      for(int yl = y.lb(); yl <= y.ub(); ++yl) {
      for(int yu = y.lb(); yu <= y.ub(); ++yu) {
      if(xu < xl || yu < yl) { continue; } // For easy parallelisation with OpenMP (and use collapse(4)).
      for(int zl = z.lb(); zl <= z.ub(); ++zl) {
      for(int zu = zl; zu <= z.ub(); ++zu) {
        // Skip values that were already tested with smaller bounds.
        Itv prev(-(bound - 1), bound - 1);
        if(Itv(xl, xu) <= prev && Itv(yl, yu) <= prev && Itv(zl, zu) <= prev) {
          continue;
        }
        int r = propagate(sig, xl, xu, yl, yu, zl, zu, stats_list[omp_get_thread_num()], propagate_div_apron);
        #pragma omp atomic
        not_best += r;
        #pragma omp atomic
        total++;
      }}}}}}

      Statistics stats;

      for(size_t i = 0; i < stats_list.size(); ++i) {
        stats.merge(stats_list[i]);
      }

      if(csv) {
        printf("%s,%s,%d,%zu,%zu,%.2f,%zu,%.2f,", sig_to_string(sig), prop_kind_to_string(prop_kind), 2*bound+1, total, not_best, 100.0 * (double(not_best) / double(total)), total-not_best, 100.0 * (double(total-not_best) / double(total)));
        stats.print_csv(total);
        printf("\n");
        std::cout << std::flush;
      }
      else {
        printf("%s (%s): ", sig_to_string(sig), prop_kind_to_string(prop_kind));
        printf("Sound and complete on singleton.\n");
        printf("Not the best on %zu examples for %zu tested (%.2f%%).\n", not_best, total, 100.0 * (double(not_best) / double(total)));
        printf("The best on %zu examples for %zu tested (%.2f%%).\n", total-not_best, total, 100.0 * (double(total-not_best) / double(total)));
        stats.print(total);
        std::cout << std::flush;
      }
    }
  }
  return 0;
}
