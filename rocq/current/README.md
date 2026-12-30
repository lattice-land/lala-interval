# `current.v`: extensions of the AAAI 2027 Rocq development

`current.v` starts from the Rocq development of the AAAI 2027 paper (claims 1 to 22, Parts 1 to 3 and Appendix A). It then adds two new parts:

- **Appendix B:** the soundness of the modulus propagators.
- **The last section:** when the multiplication propagators are best, and when they are not.

This README documents only these two additions. Every item below lives inside `Section Domains`. The variables `x y z : X` are pairwise distinct, and the constraint is `x = y * z` (or `x = y mod z`).

## Build

```sh
PATH=$HOME/.opam/default/bin:$PATH coqc current.v
```

It takes about 30 s. The file contains no `Admitted`, `admit` or `Abort`. The `Print Assumptions` commands at the end of the file show that every theorem depends only on `classic` and `constructive_indefinite_description`, the same two axioms as the paper's development.

## Vocabulary from the paper

| Name | Meaning |
|---|---|
| `dom` | `X -> itv`: one interval of `Z^oo` per variable. |
| `leI`, `eqvI` | The order and the equivalence on `dom`. A bottom domain is equivalent to every other bottom domain. |
| `best_I c d` | The best interval domain for the constraint `c` on `d`: the interval hull of the solutions of `c` in `d`. |
| `prop_fdiv`, `prop_cdiv` | The best propagators of `x = y fdiv z` and `x = y cdiv z` (claim 17). |
| `prop_mul26` | `I^2026` from the paper: projection on `x`, then `cdiv` then `fdiv` for `y`, then for `z`. |
| `prop_mul07` | `I^2007` (Apt and Zoeteweij): projection on `x`, then `mulback` for `y`, then for `z`. |
| `rfd d w I k` | Meet `d w` with `I`, return bottom if empty, otherwise continue with `k`. |

## Appendix B: the modulus propagators (committed in 0a16d8d)

These definitions model the C++ propagators of `include/lala/zinterval.hpp`.

| Rocq | C++ | Definition |
|---|---|---|
| `prop_fmodp` | `zfmod_zpos` | The kernel for `x = y fmod z` with `z > 0`. Its steps, in order: (1) range of the remainder (`kstep1`); (2) jump of the bounds of `y` when the modulus is constant (`kstep2`); (3) either the linear case when the quotient is constant (`klinear`), or the relaxation with the quotient interval and `mulback` (`krelax`). |
| `prop_fmod` | `zfmod` | `fmod(y, z) = -fmod(-y, -z)`: join of the kernel and its negated version. |
| `prop_cmod` | `zcmod` | `cmod(y, z) = fmod(y, -z)`. |
| `prop_emod` | `zemod` | `emod(y, z) = fmod(y, abs z)`. |
| `prop_tmodp` | `ztmod_zpos` | `tmod(y, z)` for `z > 0`: split on the sign of `y`. |
| `prop_tmod` | `ztmod` | `tmod(y, z) = tmod(y, -z)`. |

The proofs rely on the following infrastructure:
- `psound`, `pseq`, `refine` and `restrict` for propagators built from refinement steps.
- `conj1` for conjugating a propagator by negating one variable.
- `pjoin` for joining two propagators.

The main results are:
- **`prop_fmodp_sound`:** `psound Rk prop_fmodp`, i.e. the kernel is sound.
- **`mod_sound`:** the four propagators `prop_fmod`, `prop_cmod`, `prop_emod` and `prop_tmod` are sound (`p_sound`) for the constraints `OFmod`, `OCmod`, `OEmod` and `OTmod`.

This appendix proves soundness only. Best-ness does not hold in general.

## Multiplication with a pseudo-Boolean or constant factor (uncommitted)

### New propagators

| Rocq | C++ | Definition |
|---|---|---|
| `prop_mul26f` | `zmul_precise` | Same as `prop_mul26`, but each step uses `fdiv` **before** `cdiv`, in the order of the C++ code. |
| `prop_mulcpp` | `zmul` | `prop_mul07` followed by the projection `x <- x meet y * z`. |
| `prop_mul26fp` | `zmul_precise` + projection | `prop_mul26f` followed by the projection `x <- x meet y * z`. |

In the theorems below, "y is constant" is written `forall t, mem t (d y) -> t = c`. This covers the case where `d y` is the singleton `{c}` and the case where `d y` is empty. "y is pseudo-Boolean" is written `forall t, mem t (d y) -> 0 <= t <= 1`.

### Positive results: the propagator is best

| Theorem | Line | Statement |
|---|---|---|
| `mul_const_best` | [5520](current.v#L5520) | `prop_mulcpp` (C++ `zmul`) is best (`eqvI (prop_mulcpp x y z d) (best_I (mkC x OMul y z) d)`) when `y` or `z` is constant. |
| `mul26f_bool_best` | [5936](current.v#L5936) | `prop_mul26f` (C++ `zmul_precise`) is best when `y` or `z` is in `[0, 1]`. No extra projection is needed. |
| `mul26fp_const_best` | [6141](current.v#L6141) | `prop_mul26fp` (C++ `zmul_precise` followed by `x <- x meet y * z`) is best when `y` or `z` is constant. |

All three proofs go through `is_best_iff`: they show soundness and then completeness (`hull_sol`) for each variable.

- **`mul_const_best`.** With a constant `c <> 0`, `mulback` computes the exact range of the other factor (`mb_exact`, `vstep`). The final projection then computes the exact range of `x` (`x_hull`). The case `c = 0` is immediate.
- **`mul26f_bool_best`.** The proof splits on which division steps run (`run_best`, `zero_best`, `hard_best`).
  - When a step divides by the pseudo-Boolean factor, that factor is necessarily 1. Every solution of the division is then a solution of the product (`fdiv_eq1`).
  - When the steps divide by the other factor, the `cdiv` step that follows `fdiv` removes the remaining values of `x` (`cdiv_ge1_pos`, `cdiv_ge1_neg`, `one_sign`). This is why the order `fdiv` then `cdiv` matters here.
- **`mul26fp_const_best`.** With a constant `c <> 0`, `fdiv` then `cdiv` computes the exact range of the other factor (`two_step`). The projection then makes `x` best (`finish_const`). The case `c = 0` is handled by `zero_const`.

### Negative results: the propagator is not best

The counterexamples are concrete domains built with `dom3 ix iy iz`, which sets `x`, `y` and `z` to the given intervals. Each theorem also states the domain's value on the special factor, and covers both factor orders `x = y * z` and `x = z * y`.

| Theorem | Line | Domain | Propagators that are not best | Why |
|---|---|---|---|---|
| `mul_bool_not_best` | [5077](current.v#L5077) | `db`: x ∈ [0,1], y = 2, z ∈ [0,1] | `prop_mul26`, `prop_mul07` | The only solution has x = 0, but both keep x = 1. |
| `mul_const_not_best` | [5167](current.v#L5167) | `dc`: x ∈ [0,3], y ∈ [0,3], z = 2 | `prop_mul26` | Solutions have x ≤ 2, but it keeps x = 3. |
| | | `df`: x ∈ [-6,0], y ∈ [-6,0], z = 4 | `prop_mul26f` | Solutions have x ≥ -4, but it keeps x = -6. |
| | | `dk`: x ∈ [5,6], y ∈ [2,6], z = 2 | `prop_mul07` | The only solution has x = 6, but it keeps x = 5. |

So, without the final projection on `x`:
- none of `prop_mul26`, `prop_mul26f` and `prop_mul07` is best with a constant factor;
- `prop_mul26` and `prop_mul07` are not best with a pseudo-Boolean factor.

### The two orders of division are incomparable

**`mul26_orders_incomparable`** ([5405](current.v#L5405)):

```coq
~ (forall d, leI (prop_mul26f x y z d) (prop_mul26 x y z d)) /\
~ (forall d, leI (prop_mul26 x y z d) (prop_mul26f x y z d))
```

Neither "`fdiv` then `cdiv`" nor "`cdiv` then `fdiv`" is always at least as precise as the other. This disproves the conjecture that `fdiv` then `cdiv` is strictly stronger.

| Witness | Propagator that prunes | Propagator that keeps | Lemmas |
|---|---|---|---|
| `df` | `prop_mul26` removes x = -6 | `prop_mul26f` keeps x = -6 | `mul26_prunes_df`, `df_keep` |
| `dc` | `prop_mul26f` removes x = 3 | `prop_mul26` keeps x = 3 | `mul26f_prunes_dc`, `dc_keep` |

### Summary

| Propagator | Constant factor | Factor in [0,1] |
|---|---|---|
| `prop_mul07` (`I^2007`) | not best | not best |
| `prop_mulcpp` (C++ `zmul`) | **best** | not best (brute force only) |
| `prop_mul26` (`I^2026`, `cdiv` first) | not best | not best |
| `prop_mul26f` (C++ `zmul_precise`, `fdiv` first) | not best | **best** |
| `prop_mul26fp` (`zmul_precise` + projection) | **best** | best, since `prop_mul26f` already is (no separate theorem) |

The "not best" entry for `prop_mulcpp` with a factor in [0,1] comes from a brute-force search over boxes in [-6,6], which found 1,092 failing boxes. It has no Rocq proof.

### Helper lemmas

- **Shared:**
  - `fdiv_red` and `cdiv_red`: the division propagators are reductive.
  - `fdiv_comp` and `cdiv_comp`: the division propagators are complete, with an explicit solution relation.
  - `not_leI`: a witness value that one domain keeps and the other removes refutes `leI`.
- **Counterexamples (`Section MulCex`):** `dom3`, `a3`, `in_dom3`, `not_best`, `cex_K`, `div2_keep`, `cdiv_fdiv_keep`, `fdiv_cdiv_keep`, `mul07_x`, `notin_d1`, `notin_a`, `isbot_d1`, `rel_mul`, and the `*_sol` lemmas that bound the solutions of `db`, `dc`, `df` and `dk`.
- **Constant factor:** `cdiv_mul_pos`, `fdiv_mul_pos`, `div_neg_ge`, `cdiv_mul_neg`, `fdiv_mul_neg`, `mb_exact`, `vstep`, `x_hull`, `mem_meet_l`, `mem_meet_r`, `isbot_meet_l`.
- **`Section MulMore`:** `Rm`, `mul26f_sound_at`, `hs_of`, `hull_other`, `sol_bo`, `fdiv_eq1`, `cdiv_ge1_pos`, `cdiv_ge1_neg`, `one_sign`, `run_best`, `zero_best`, `hard_best`, `two_step`, `finish_const`, `zero_const`.
