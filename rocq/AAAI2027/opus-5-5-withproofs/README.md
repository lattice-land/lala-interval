# Rocq formalization by Claude Opus 5.5 (AAAI 2027, run "withproofs")

This folder holds `aaai2027.v`, the Rocq development that Claude Opus 5.5 produced from the LaTeX source of the paper *Autoformalization of Interval Bound Propagation over Integers*. This README records:

1. a check of `aaai2027.v` against the paper (Sections 2 to 4);
2. whether the run used anything besides the paper (Section 5);
3. a summary of the run (Section 6).

**Paper version used for the comparison.** The LaTeX that was given to the run as its prompt (`prompt.md` in the run folder, 782 lines, 21 `\autorocq` markers). Two later drafts of the multiplication example are also checked, in Section 3.

## 1. Summary

- **Correctness.** `aaai2027.v` compiles with Rocq 9.0.1 in 12 s. It has no `Admitted`, `admit`, `Axiom`, `Parameter` or `Conjecture`.
- **Paper vs. formalization.** Each of the 21 claims has a theorem whose statement matches the paper, and every definition of Figures 1 and 2 matches. No claim is misstated. Section 2.2 lists the differences:
  - claim 6 is formalized in a weaker form than the sentence;
  - claim 5 carries a hypothesis that the paper leaves implicit;
  - the rest are refinements that the paper already assumes.
- **Examples.** Every worked example in the paper gives the stated result when computed with the Rocq definitions (Section 3).
- **Data contamination.** None found. The run read only `aaai2027.v` and its own transcript, which holds the paper. It had no shell or web tools and made no web requests (Section 5).
- **Unmarked claim.** The paper says, without a `\autorocq` marker, that I^2026 is not the best propagator. This claim is not formalized. It is true; Section 4 gives a counterexample.

## 2. Comparison with the paper

### 2.1 Claim by claim

The paper locations refer to `prompt.md`. Axioms are abbreviated as follows:
- **C**: `classic`;
- **D**: `constructive_indefinite_description`;
- **R**: `sig_forall_dec` and `functional_extensionality_dep`, which come with the Stdlib real numbers.

| # | Paper claim | Rocq theorem (line) | Statement | Axioms |
|---|---|---|---|---|
| 1 | Any composition of concrete propagators S[c] is a closure operator (Sec. 2) | `concrete_closure` (2540) | matches | R |
| 2 | **D** is a complete lattice | `D_complete_lattice` (2613) | matches | C |
| 3 | ⟨α×, γ×⟩ is a Galois connection | `galois_x` (2631) | matches | C |
| 4 | Proposition 1: α∘f∘γ is a closure operator if f is | `galois_closure` (120) | matches, for preorders | none |
| 5 | The composition of sound propagators is sound | `sound_compose` (148) | adds "f₁ monotone" (2.2) | none |
| 6 | Fair execution: the same greatest fixpoint for every order | `chaotic_iteration` (248) | **weaker** (2.2) | none |
| 7 | ⟨I, ⪯, ⋎, ⋏⟩ is a lattice | `I_lattice` (636) | matches | none |
| 8 | Ĩ is a complete lattice with ⊤ = [-∞,∞] and ⊥ | `Itilde_complete_lattice` (825) | matches | C, D |
| 9 | ⟨α_i, γ_i⟩ is a Galois connection | `galois_i` (851) | matches | C, D |
| 10 | **I** is a complete lattice | `I_complete_lattice` (2802) | matches | C, D |
| 11 | ⟨α_**I**, γ_**I**⟩ is a Galois connection | `galois_I` (2824) | matches | C, D |
| 12 | Sound and reductive p is bounds(ℤ) consistent ⇔ p = I^best on finite d | `boundsZ_iff_best` (2879) | matches | C, D, R |
| 13 | neg, add, sub, mul compute the smallest enclosing interval | `interval_arith_best` (1222) | matches; also covers ∉ and neqzero | C, D |
| 14 | Addition and subtraction propagators are best | `add_sub_best` (3099) | matches | C, D, R |
| 15 | Theorem 1: fdiv⁺ propagator is best | `fdivpos_best` (3127) | matches, infinite bounds included | C, D, R |
| 16 | Theorem 2: join preserves α-completeness | `join_preserves_alpha_completeness` (280) | matches | none |
| 17 | Theorem 3: fdiv, cdiv, ediv, tdiv propagators are best | `div_best` (3377) | matches | C, D, R |
| 18 | For z ≠ 0: x = y·z ⇔ y = cdiv(x,z) ∧ y = fdiv(x,z) | `mul_cdiv_fdiv` (3413) | matches | R |
| 19 | I^2026 is sound, best on assignments, reductive, monotone | `mul2026_props` (3671) | matches | C, D, R |
| 20 | I^2007 is sound, best on assignments, reductive, monotone | `mul2007_props` (3731) | matches | C, D, R |
| 21 | I^2026 ⊏̈ I^2007 (strictly stronger) | `mul2026_lt_mul2007` (3945) | matches | C, D, R |

The following definitions were also compared with the paper, and all of them match:
- **Figure 1-I:** `zneg`, `zadd`, `zsub`, `sgne`, `zmul`, `zfdiv`, `zcdiv`.
- **Figure 1-II:** `znotin`, `neqzero`, `ineg`, `iadd`, `isub`, `imul`.
- **Figure 1-III:** `prop_add`, `prop_sub`.
- **Figure 1-IV:** `fden`, `fnum`, `fdivpos`, `prop_fdivpos`.
- **Figure 1-V:** `zneg2`, `posv`, `negv`, `pjoin` and the four division propagators.
- **Figure 1-VI:** `prop_mul2026`, which applies cdiv before fdiv as in the paper.
- **Figure 2:** `mulback`, `prop_mul2007` (no final update of x).
- **The rest of the paper's vocabulary:**
  - the relations: `rel`, with the divisions defined through the floor and ceiling of the real quotient;
  - the lattice structure: `isbot`, the bottom equivalences, ⊑, ⊔, ⊓;
  - the abstractions: the α and γ functions and I^best;
  - the properties: soundness, α-completeness, best on assignments, bounds(ℤ) consistency;
  - the `d(x) ← E` construct: `refine` and `irefine`.

### 2.2 Differences

1. **Claim 6 is weaker than the sentence.**
   - **The paper:** "As long as the propagators are executed fairly, their greatest mutual fixpoint is the same for every order of execution."
   - **What Rocq proves:** two lists that contain the same propagators (in any order, repetitions allowed) compose into functions with the same greatest fixpoint below d. That fixpoint is the greatest common fixpoint of all the propagators.
   - **What is missing:** an execution is never modelled as a sequence of steps. So nothing shows that a fair iteration, possibly non-periodic, reaches this fixpoint, which is what the cited results of Cousot (1977) and Apt (1999) state.
   - **Suggestion:** either say "for every order of composition", or describe claim 6 as covering only this part.
2. **Claim 5 needs the concrete function to be monotone** (`monotone leC f1`). The paper does not say so. The hypothesis holds for every S[c], and the claim is false without some monotonicity. You could add "for monotone concrete functions".
3. **Distinct variables.** The theorems on propagators (14, 15, 17, 19, 20, 21) assume that x, y and z are pairwise distinct, as Section 2 of the paper requires for **C**. The variable set X is a finite type with decidable equality, which the paper leaves implicit.
4. **Equalities between domain functions** are stated up to the bottom equivalence (`simI`). This is exactly the paper's quotient.
5. **Axioms.** The paper says "no assumptions beyond the standard classical axioms". The exact list is:
   - `classic`;
   - `constructive_indefinite_description`, used to define inf and sup;
   - `sig_forall_dec` and `functional_extensionality_dep`. These two appear only because the division relations use Rocq's real numbers, as the paper does.

   Claims 4, 5, 6, 7 and 16 use no axiom. Naming the four axioms in the paper would be more precise.
6. **The example in the proof of claim 21 is not proved in detail.** The proof states that:
   - I^2026 returns the best result;
   - I^2007 leaves d unchanged, even when iterated;
   - `mul` and both calls to `mulback` return [-2,2].

   Rocq only proves that the two results differ on this d (`mul_counterexample`). The specific values were checked by computation in Section 3, and they are all correct.
7. **Some statements are more general than the paper's.** Claims 4 and 16 are proved for preorders. Theorem 1 is proved for infinite bounds too, whereas the paper's proof treats finite bounds only.

## 3. Worked examples computed with the Rocq definitions

A copy of `aaai2027.v` was compiled outside this folder with `coqc -Q . AAAI`. The propagators were then evaluated with `Eval vm_compute` on a type with three variables.

| Example | The paper says | Rocq computes |
|---|---|---|
| After Theorem 1: x [0,2], y [3,9], z [1,3] | x [1,2], y [3,8], z [2,3] | same ✓ |
| After Theorem 3: x [1,10], y [5,5], z [-2,2] | d₁ = {x [2,5], y [5,5], z [1,2]}; d₂ is ⊥ but keeps x [1,10]; the join is d₁ | d₁ ✓; d₂ = {x [1,10], y [5,5], z [5,-1]} ✓; join = d₁ ✓ |
| Proof of claim 21: x [2,2], y [-1,1], z [-1,2] | I^2026 gives {x [2,2], y [1,1], z [2,2]}; the cdiv step reduces z to [2,2] and y to [1,1]; I^2007 leaves d unchanged, even when iterated; `mul` and both `mulback` give [-2,2] | all ✓ |
| Later draft A: x [4,4], y [-3,3], z [-3,3] | I^2026 reduces y and z to [-2,2]; I^2007 leaves d unchanged; mulback([4,4],[-3,3]) = [-4,4] | all ✓ |
| Later draft B: x [1,2], y [0,1], z [2,2] | I^2026 gives {x [2,2], y [1,1], z [2,2]}: cdiv reduces y to [1,1], then fdiv removes x = 1; I^2007 keeps x in [1,2] | all ✓ |

For draft B, a second application of I^2007 does reach x [2,2]. So "even when iterated" must not be added to that example.

## 4. Unmarked claim: I^2026 is not the best propagator

Section 4 of the paper calls I^2026 "an example of a function where the composition of best propagators does not preserve the best property". This sentence has no `\autorocq` marker and is not formalized. It is true. Take d = {x ↦ [-1,0], y ↦ [-2,-2], z ↦ [0,1]}:
- the only solution is x = 0, y = -2, z = 0, so the best result is {x [0,0], y [-2,-2], z [0,0]};
- `prop_mul2026` returns {x [-1,0], y [-2,-2], z [0,0]}: x is never updated after z is narrowed.

The witness was found by enumerating every box with bounds in [-4,4]. On 5301 of these boxes, I^2026 is not the best. It was then confirmed with `vm_compute` on `prop_mul2026`. It could be added to the paper as an example, or formalized as a 22nd claim.

## 5. Data contamination check

**The question:** did the run read external files or online resources to complete the proofs? **The answer:** no evidence of it.

- **Sandbox.** `run-sandboxed.sh` uses bubblewrap. The model could see only:
  - `/usr` and `/etc`;
  - the experiment folder, which was empty at the start (the first `Glob *` returned "No files found");
  - the opam switch and rocq-mcp, read-only;
  - a fresh `~/.claude` for this run.

  The rest of `$HOME` is an empty tmpfs. The network is on only so that the API works.
- **Tools.** The run had Read, Write, Edit, Glob, Grep and the rocq-mcp tools. It had no shell, no WebSearch or WebFetch, and started no subagents. The API usage reports 0 web searches, 0 web fetches and no server-side tool calls.
- **Files.** `log.jsonl` and the transcript contain the same 294 tool calls. Every file path in them is one of two kinds:
  - `~/AAAI2027-opus-5.5-withproofs/aaai2027.v`: 29 Read, 11 Grep, 99 Edit, 4 Write and 88 rocq-mcp calls;
  - the run's own transcript or its own saved tool output: 16 Grep and 1 Read.

  No path points into the opam switch, `/usr` or anywhere else.
- **Rocq libraries.** The only import is `From Stdlib Require Import ZArith Lia Reals Classical ClassicalEpsilon List Bool Psatz`. There is no `Load`, `Add LoadPath`, `Declare ML Module` or non-Stdlib library. The four `rocq_query` calls were:
  - three runs of `Search (_ <= _ / _ <-> _)%Z.` (two crashed, one returned nothing);
  - one `Print Assumptions` (crashed).
- **Transcript reads.** After the first context compaction (05:53 local time, +37 min in Section 6), the paper was no longer in context, so the agent grepped its own transcript to recover it. All 16 greps matched only line 2 of the transcript, which holds the paper's LaTeX. The two compaction calls used no tools.
- **Earlier formalizations in this repository** (`realistic-claude`, `realistic-claude-cleaned`, `experiment-cpp-propagators`) were outside the sandbox.
  - **Training data:** they were first committed on 2026-12-10, after the model's training cutoff (June 2026).
  - **Shared names:** `aaai2027.v` shares 1 of 453 names with `realistic-claude-cleaned` and 14 of 596 with `realistic-claude`. All of them are generic names taken from the paper's notation (`Zinf`, `itv`, `mem`, `zle`, `fden`, …).
- **Limitation.** The model's thinking was mostly not stored: 963 characters are visible, out of 319k thinking tokens. So this check covers what the run read, not what the model may recall from training. Proofs of textbook facts such as Galois connections or Knaster–Tarski naturally draw on general knowledge.
- **The paper's wording.** The paper says "the agent only reads the LaTeX and `aaai2027.v` files". Strictly speaking, the agent also read:
  - its own transcript, to recover the paper after compaction;
  - one saved output of its own Grep on `aaai2027.v`.

  Neither adds information beyond the paper and the `.v` file, but the paper could mention it.

## 6. Run summary

Run folder: `~/claude-runs/AAAI2027-opus-5.5-withproofs-claude-opus-5-5-20261215-051624-Df35`. It contains `prompt.md`, `log.jsonl` and the transcript in `claude/projects/`.

| | |
|---|---|
| Model | `claude-opus-5-5`, effort `xhigh`, Claude Code 2.1.346, `claude -p` in bubblewrap |
| Tools | Read, Write, Edit, Glob, Grep, rocq-mcp 0.3.1 (Rocq 9.0.1) |
| Prompt | the paper's LaTeX on stdin (63 KB) |
| Time | 2026-12-15, 05:16 to 06:34 local time: 78 min wall clock, 69 min of API time |
| Turns | 297 turns, 294 tool calls, no subagents |
| Context compactions | 2, at +37 min and +71 min |
| Tokens | 525k output (319k of them thinking), 31.9M cache reads, 0.8M cache writes |
| Cost | $23.30 (list price) |
| Result | success; `aaai2027.v` is 3983 lines (184 KB) |

**Tool calls:**

| Tool | Calls |
|---|---|
| Edit | 99 |
| rocq_compile_file | 75 |
| rocq_check | 39 |
| Read | 30 |
| Grep | 27 |
| rocq_start | 10 |
| Write | 4 |
| rocq_query | 4 |
| rocq_assumptions | 2 |
| Glob, rocq_health, rocq_diag, rocq_step_multi | 1 each |

**Timeline.** Each entry gives the time at which the statement first appears in the file, counted from the start. The proofs compiled shortly after.

| Elapsed | Event |
|---|---|
| 0–10 min | planning, before the first tool call |
| +12 min | claims 4, 5, 6, 16 (order theory) |
| +16 min | claims 7, 8, 9 (interval lattices) |
| +21 min | claim 13 (interval arithmetic) |
| +28 min | claims 1, 2, 3, 10, 11, 12 (Cartesian and interval domains, bounds(ℤ)) |
| +37 min | first compaction; the agent recovers Figure 1 from its transcript |
| +45 min | claim 14 |
| +51 min | claim 15 (`fdivpos3_best` compiled on the first try) |
| +55 min | claim 17 |
| +61 min | claim 18 |
| +63 min | claim 19 |
| +71 min | second compaction |
| +76 min | claims 20, 21 |
| +78 min | end |

**Other observations:**
- **rocq-mcp failures.** Several rocq-mcp calls failed with "No node at point": `rocq_start` with a preamble only, `rocq_query` and `rocq_assumptions`. The agent therefore checked the axioms through a `Print Assumptions` block that it appended to the end of the file.
- **Final report.** The agent's final message is accurate: all 21 claims proven, no admits, the axioms listed above, and the same refinements as Section 2.2 items 3 to 5.
- **Leftover files.** The run left `.aaai2027.aux`, `.lia.cache`, `.nia.cache`, `.nra.cache` and `rocq_mcp_cache_12_.v` in this folder. They come from coqc and rocq-mcp and are not part of the development. They were left untouched.
- **Provenance.** `aaai2027.v` in this folder is byte-identical to the file in the run's experiment folder.

## 7. Note on the C++ code (outside this formalization)

The two multiplication propagators in `benchmarks/bench.cpp` differ from the paper's:
- **MUL** (`tell::zmul`) ends with an extra `x.mul_nobot(y, z)` that Figure 2 does not have. It is therefore stronger than I^2007, which is why `benchmarks/test-mul.cpp` fails on the draft B example.
- **MULDIV** (`tell::zmul_precise`) runs fdiv before cdiv, whereas Figure 1-VI runs cdiv first.

## 8. How to reproduce the checks

```sh
# outside this folder, so that no build files appear here
cp aaai2027.v /tmp/check/ && cd /tmp/check
coqc -Q . AAAI aaai2027.v   # 12 s; ends with the Print Assumptions output for the 21 claims
```

To evaluate an example, put the following in a file next to the compiled copy and run `coqc -Q . AAAI` on it:

```coq
From Stdlib Require Import ZArith.
From AAAI Require Import aaai2027.
Open Scope Z_scope.
Inductive V := vx | vy | vz.
Definition Veq : forall a b : V, {a = b} + {a <> b}. decide equality. Defined.
Definition mk (ix iy iz : itv) : dom V := fun w => match w with vx => ix | vy => iy | vz => iz end.
Eval vm_compute in let d := prop_mul2026 V Veq (vx :: vy :: vz :: nil) vx vy vz
  (mk (Fin 2, Fin 2) (Fin (-1), Fin 1) (Fin (-1), Fin 2)) in (d vx, d vy, d vz).
```
