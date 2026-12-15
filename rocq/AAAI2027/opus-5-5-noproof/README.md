# Rocq formalization by Claude Opus 5.5 (AAAI 2027, run "noproof")

This folder holds the Rocq development that Claude Opus 5.5 produced from the paper *Autoformalization of Interval Bound Propagation over Integers*, given **without its proofs**. It contains:
- `aaai2027.v`, the development (3656 lines);
- `prompt.md`, the prompt: the LaTeX of the paper, identical to `research/articles/gpu-cp/aaai2027-claude-noproof.tex`;
- `log.jsonl`, the `stream-json` output of the run.

This README records:
1. a check of `aaai2027.v` against the paper (Sections 2 to 4);
2. whether the run used anything besides the paper (Section 5);
3. a summary of the run (Section 6) and a comparison with the "withproofs" run (Section 7).

**Paper version used for the comparison.** `prompt.md`: 721 lines, 21 `\autorocq` markers. It is the prompt of the withproofs run (`../opus-5-5-withproofs/prompt.md`) with six proofs and two examples removed, and nothing else changed:
- the proofs of Proposition 1, Theorems 1, 2 and 3, the properties of I^2026, and claim 21;
- the examples after Theorems 1 and 3.

The two removed examples are still evaluated in Section 3, as tests of the definitions.

## 1. Summary

- **Correctness.** `aaai2027.v` compiles with Rocq 9.0.1 in 8 s. It has no `Admitted`, `admit`, `Axiom`, `Parameter` or `Conjecture`.
- **Paper vs. formalization.** Each of the 21 claims has a theorem whose statement matches the paper, and every definition of Figures 1 and 2 matches. No claim is misstated. Two differences deserve attention (Section 2.2):
  - claim 6 is proved for executions that stop at a common fixpoint; fairness itself is not modelled;
  - the division relations use Rocq's integer division `Z.div` instead of the floor and ceiling of the real quotient. The file does not prove that the two agree, but a computation confirms it.
- **Examples and tests.** Every example in the paper gives the stated result when computed with the Rocq definitions. Three systematic tests also pass (Section 3):
  - on every box with bounds in [-3,3], the addition, subtraction and division propagators equal a brute-force best propagator;
  - the nine propagators give the same results as those of the independent withproofs development;
  - the four integer divisions equal the floor and ceiling of the rational quotient.
- **Data contamination.** None found (Section 5). The run read only `aaai2027.v` and its own transcript, which holds the paper, and searched the Rocq standard library. It had no shell or web tools and made no web requests.
- **Unmarked claim.** The paper says, without a `\autorocq` marker, that I^2026 is not the best propagator. This claim is not formalized. It is true (Section 4).

## 2. Comparison with the paper

### 2.1 Claim by claim

Paper locations are line numbers in `prompt.md`. Axioms are abbreviated as follows:
- **C**: `classic`;
- **D**: `constructive_indefinite_description`.

| # | Paper claim (line) | Rocq theorem (line) | Statement | Axioms |
|---|---|---|---|---|
| 1 | Any composition of concrete propagators S[c] is a closure operator (287) | `claim_1_Scomp_closure` (2236) | matches | none |
| 2 | **D** is a complete lattice (319) | `claim_2_D_complete` (2275) | matches | C |
| 3 | ⟨α×, γ×⟩ is a Galois connection (327) | `claim_3_galois_x` (2304) | matches | none |
| 4 | Proposition 1: α∘f∘γ is a closure operator if f is (359) | `claim_4_galois_closure` (517) | matches, for preorders | none |
| 5 | The composition of sound propagators is sound (369) | `claim_5_sound_compose_D` (2523), `claim_5_sound_compose_I` (2534) | matches, in **D** and in **I** (2.2) | none; C, D |
| 6 | Fair execution: the same greatest fixpoint for every order (371) | `claim_6_chaotic_iteration` (633), with `chaotic_iteration` (620) and `gfp_order_independent` (679) | **narrower** (2.2) | none |
| 7 | ⟨I, ⪯, ⋎, ⋏⟩ is a lattice (391) | `claim_7_I_lattice` (696) | matches | none |
| 8 | Ĩ is a complete lattice with ⊤ = [-∞,∞] and ⊥ (413) | `claim_8_Itilde_complete` (905) | matches | C, D |
| 9 | ⟨α_i, γ_i⟩ is a Galois connection (423) | `claim_9_galois_i` (894) | matches | C, D |
| 10 | **I** is a complete lattice (445) | `claim_10_I_complete` (2434) | matches | C, D |
| 11 | ⟨α_**I**, γ_**I**⟩ is a Galois connection (455) | `claim_11_galois_I` (2493) | matches | C, D |
| 12 | Sound and reductive p is bounds(ℤ) consistent ⇔ p = I^best on finite d (608) | `claim_12_bounds_Z` (2641) | matches | C, D |
| 13 | ∉ and neqzero behave as described; neg, add, sub, mul compute the smallest enclosing interval (633) | `claim_13_interval_arith` (1417) | matches | C |
| 14 | Addition and subtraction propagators are best (636) | `claim_14_add_sub_best` (2944) | matches | C, D |
| 15 | Theorem 1: the fdiv⁺ propagator is best (643) | `claim_15_fdivp_best` (3018) | matches, infinite bounds included | C, D |
| 16 | Theorem 2: join preserves α-completeness (657) | `claim_16_join_alpha_complete` (544) | matches | none |
| 17 | Theorem 3: the fdiv, cdiv, ediv and tdiv propagators are best (666) | `claim_17_div_best` (3185) | matches | C, D |
| 18 | For z ≠ 0: x = y·z ⇔ y = cdiv(x,z) ∧ y = fdiv(x,z) (678) | `claim_18_mul_cdiv_fdiv` (1954) | matches | none |
| 19 | I^2026 is sound, best on assignments, reductive, monotone (681) | `claim_19_mul26` (3364) | matches | C, D |
| 20 | I^2007 is sound, best on assignments, reductive, monotone (687) | `claim_20_mul07` (3404) | matches | C, D |
| 21 | I^2026 ⊏̈ I^2007 (strictly stronger) (689) | `claim_21_mul26_stronger` (3491) | matches | C, D |

The following definitions were also compared with the paper, and all of them match:
- **Figure 1-I:** `zneg`, `zadd`, `zsub`, `sgne`, `zmul`, `zfloor`, `zceil`.
- **Figure 1-II:** `notin`, `neqzero`, `ineg`, `iadd`, `isub`, `imul`.
- **Figure 1-III:** `prop_add`, `prop_sub`.
- **Figure 1-IV:** `fden`, `fnum`, `fdivp`, `prop_fdivp`.
- **Figure 1-V:** `zneg2`, `pos_v`, `neg_v`, `pjoin`, `conj2` (zneg∘p∘zneg) and the four division propagators.
- **Figure 1-VI:** `prop_mul26`. It updates y first, then z, each under its own condition, and applies cdiv before fdiv, as in the figure.
- **Figure 2:** `mulback`, `prop_mul07` (no final update of x).
- **The rest of the paper's vocabulary:**
  - the `a ← E` and `d(x) ← E` constructs: `rf` and `rfd`;
  - the interval structure: `isbot`, the bottom equivalences, ⊑, ⊔, ⊓ on intervals and on domain functions;
  - the abstractions: α×, γ×, α_i, γ_i, α_**I**, γ_**I** and I^best (`best_I`). For α_i, the conventions inf ∅ = ∞ and sup ∅ = -∞ are proved (`alpha_i_empty`);
  - the properties: soundness, α-completeness, best on assignments, bounds(ℤ) consistency.

### 2.2 Differences

1. **Claim 6 is narrower than the sentence.**
   - **The paper:** "As long as the propagators are executed fairly, their greatest mutual fixpoint is the same for every order of execution."
   - **What Rocq proves:** an execution is a finite list of the propagators, applied in order from d. "Executed fairly" is read as "the execution stops at a fixpoint common to all the propagators". Under this hypothesis:
     - any two executions give equivalent results (`claim_6_chaotic_iteration`);
     - that result is the greatest common fixpoint below d, when this fixpoint exists (`chaotic_iteration`);
     - in addition, two compositions that contain the same propagators, in any order, have the same greatest fixpoint below d (`gfp_order_independent`).
   - **What is missing:** a proof that a fair execution reaches a common fixpoint. With infinite bounds it may never do so. Take x = y + z and y = x + z with x, y ∈ [0,∞] and z ∈ [1,1]: each round of `prop_add` raises the lower bounds of x and y by 2 (checked up to round 50). The greatest fixpoint, ⊥, is only reached in the limit. The cited results of Cousot (1977) and Apt (1999) cover such executions; the formalization does not.
   - **Suggestion:** say "for every order of execution that terminates", or say that claim 6 covers only the terminating case. The agent's final report states the same reading.
2. **The division relations use integer division, not real numbers.**
   - **The paper** defines `rel` for fdiv, cdiv, tdiv and ediv with ⌊y/z⌋ and ⌈y/z⌉, "where y/z is the division in the real numbers".
   - **Rocq** (lines 1873–1891) defines:
     - `floor_div y z = y / z`, with `Z.div`, which rounds towards -∞;
     - `ceil_div y z = -((-y) / z)`;
     - `trunc_div`: floor when 0 ≤ y·z (the paper tests y/z ≥ 0);
     - `eucl_div`: floor when z > 0.
   - For z ≠ 0 these are the paper's functions, but the file does not prove it. A computation confirms it on all 2550 pairs with y, z ∈ [-25, 25] and z ≠ 0, against `Qfloor` and `Qceiling` of the rational quotient (Section 3.2).
   - **Effect:** the development needs no real numbers, so it uses two axioms instead of the four of the withproofs run (item 5).
   - **Suggestion:** either define `rel` with integer division in the paper (it already cites Leijen (2001) for this), or ask for a lemma that links `floor_div` to the real quotient.
3. **Distinct variables.** The theorems on propagators (14, 15, 17, 19, 20, 21) assume that x, y and z are pairwise distinct, as Section 2 of the paper requires for **C**. The variable set X is a type with decidable equality and a list `X_enum` of all its elements. This is the paper's "finite set of variables".
4. **Equalities between domain functions** are stated up to the bottom equivalence (`eqvI`). This is exactly the paper's quotient.
5. **Axioms.** The paper says "no assumptions beyond the standard classical axioms". The exact list is `classic` and `constructive_indefinite_description`; the second is used to define inf and sup. Claims 1, 3, 4, 6, 7, 16 and 18, and claim 5 in **D**, use no axiom. The paper could name the two axioms.
6. **Claim 5.** It is stated for two propagators, once in **D** and once in **I**. The generic lemma `sound_compose` (564) needs the concrete function to be monotone. The two instances discharge this with `Sc_monotone`, so no hypothesis is added to the paper's claim. The case of n propagators follows by induction, but it is not stated.
7. **Claim 21's witness.** This prompt contains no example for claim 21. The agent chose d = {x ↦ [5,6], y ↦ [2,2], z ↦ [2,3]}. Section 3 confirms its values: I^2007 keeps x = 5, and I^2026 removes it.
8. **Some statements are more general than the paper's.**
   - Claims 4 and 16 are proved for preorders. Claim 16 also holds without the Galois connection, whose hypothesis is unused.
   - Claim 15 includes infinite bounds.
   - The neqzero and neg parts of claim 13 hold for every interval, empty ones included.

## 3. Worked examples and tests computed with the Rocq definitions

A copy of `aaai2027.v` was compiled outside this folder. The definitions were then evaluated with `Eval vm_compute` on a type with three variables (Section 8).

### 3.1 Examples

| Example | The paper says | Rocq computes |
|---|---|---|
| Sec. 3: [2,1] ⋎ [1,0] and [1,0] ⋎ [2,3] | [1,1] and [1,3] | same ✓ |
| Sec. 3: [1,0] and [3,2] | incomparable for ⪯ | ✓ |
| Sec. 4: ∞ + (-∞) and (-∞) + ∞ | ∞ and -∞ | ✓ |
| Sec. 4: add([-∞,1], [∞,2]) | [-∞,3] | ✓ |
| Sec. 4: ⌊x/∞⌋ | -1 if x < 0, 0 otherwise | ✓ (x = -3, 0, 3) |
| Sec. 3: α_i({1,3,7}), α_i({v ≥ 0}), α_i({}) | [1,7], [0,∞], [∞,-∞] | proved in the file (`alpha_i_example1` to `3`) ✓ |
| Claim 21 witness of this run: x [5,6], y [2,2], z [2,3] | (no value given) | I^2026: x [6,6], y [2,2], z [3,3]; I^2007: x [5,6], y [2,2], z [3,3] ✓ |
| Removed example after Theorem 1: x [0,2], y [3,9], z [1,3] | fden⁺ gives z ≥ 2, fnum⁺ gives y ≤ 8, fdiv⁺ gives [1,4]; result x [1,2], y [3,8], z [2,3] | all ✓ |
| Removed example after Theorem 3: x [1,10], y [5,5], z [-2,2] | d₁ = {x [2,5], y [5,5], z [1,2]}; d₂ is ⊥ but keeps x [1,10]; the join is d₁ | d₁ ✓; d₂ = {x [1,10], y [5,5], z [5,-1]} ✓; join = d₁ ✓ |
| Example in the withproofs proof of claim 21: x [2,2], y [-1,1], z [-1,2] | I^2026 gives {x [2,2], y [1,1], z [2,2]}; I^2007 leaves d unchanged, even when iterated; `mul` and both calls to `mulback` give [-2,2] | all ✓ |

The two examples of Section 2 (S[x = y + z]P and α×(P)) are about sets of assignments, which are predicates in Rocq and cannot be evaluated. They follow directly from the definitions `Sc` and `alpha_x`.

### 3.2 Systematic tests

1. **Integer divisions vs. rational floor and ceiling.** `floor_div`, `ceil_div`, `trunc_div` and `eucl_div` equal the paper's definitions, computed with `Qfloor` and `Qceiling` of y/z. Tested on all 2550 pairs with y, z ∈ [-25, 25] and z ≠ 0: no difference.
2. **Brute-force best propagator.** For every box with finite bounds in [-3,3] (21,952 boxes), the best result was computed by enumerating the solutions. The relations were computed from the rational quotient, independently of `rel`. Results, compared up to ∼:
   - addition, subtraction, fdiv⁺, fdiv, cdiv, ediv and tdiv equal the best result on every box. This agrees with claims 14, 15 and 17;
   - I^2026 differs from the best result on 1373 boxes, and I^2007 on 3681.
3. **Differential test against the withproofs development.** That development was written independently by another run, from the version of the paper with proofs. The nine propagators of both developments were run on every box whose intervals are non-empty with bounds in {-∞, -3, …, 3, ∞} (79,507 boxes):
   - add, sub, fdiv⁺, fdiv, cdiv, ediv, tdiv, I^2026 and I^2007 give the same result (up to ∼) on every box;
   - so the two formalizations of Figures 1 and 2 agree, including on infinite bounds.

## 4. Unmarked claim: I^2026 is not the best propagator

Section 4 of the paper calls I^2026 "an example of a function where the composition of best propagators does not preserve the best property". This sentence has no `\autorocq` marker and is not formalized. It is true. Take d = {x ↦ [-1,0], y ↦ [-2,-2], z ↦ [0,1]}:
- the only solution is x = 0, y = -2, z = 0, so the best result is {x [0,0], y [-2,-2], z [0,0]};
- `prop_mul26` returns {x [-1,0], y [-2,-2], z [0,0]}: x is never updated after z is narrowed.

I^2026 is not the best propagator on 1373 of the 21,952 boxes of Section 3.2. This is the same counterexample as in the withproofs README, and it could be formalized as a 22nd claim.

## 5. Data contamination check

**The question:** did the run read external files or online resources to complete the proofs? **The answer:** no evidence of it.

- **Sandbox.** `../run-sandboxed.sh` uses bubblewrap. The model could see only:
  - `/usr` and `/etc`;
  - the experiment folder `~/AAAI2027-opus-5.5-noproof`. It was empty at the start: the first `Glob *` returned "No files found";
  - the opam switch and rocq-mcp, read-only;
  - a fresh `~/.claude` for this run. Its memory folder stayed empty, and its system prompt contains nothing about the paper.

  The rest of `$HOME` is an empty tmpfs. The network is on only so that the API works. In particular, the withproofs development (`~/AAAI2027-opus-5.5-withproofs`), finished four minutes before this run started, was outside the sandbox.
- **Tools.** The run had Read, Write, Edit, Glob, Grep and the rocq-mcp tools. It had no shell, no WebSearch or WebFetch, and started no subagents. The API usage reports 0 web searches, 0 web fetches and no server-side tool calls.
- **Files.** `log.jsonl` and the transcript contain the same 293 tool calls. Every file path in them is one of two kinds:
  - `~/AAAI2027-opus-5.5-noproof/aaai2027.v`: 93 Edit, 3 Write, 16 Read, 9 Grep, and 86 rocq-mcp calls (the other 40 rocq-mcp calls take no file);
  - the run's own transcript: 45 Grep.

  No path points into the opam switch, `/usr` or anywhere else.
- **Transcript reads.** The first context compaction, at +43 min (Section 6), dropped the paper from the context. The agent then grepped its own transcript to recover Figures 1 and 2 and the wording of the claims: 44 greps between +44 and +60 min, and one at +85 min for the claim-6 sentence. Every match is on one of two kinds of line:
  - lines 2 and 4 of the transcript, which are byte-identical to `prompt.md`;
  - lines 868 and 906, which hold the results of two earlier greps of the same lines.
- **Rocq libraries.** The only imports are `From Stdlib Require Import ZArith Lia Bool List` and `Classical ClassicalEpsilon`. There is no `Load`, `Add LoadPath`, `Declare ML Module` or non-Stdlib library. The nine `rocq_query` calls were `Search` commands over the standard library for division lemmas:
  - four returned Stdlib lemmas such as `Z.div_le_mono` and `Z.div_le_lower_bound`;
  - two returned nothing;
  - three crashed with "No node at point".
- **No empirical checks.** No tool input contains `Eval` or `Compute`, as the prompt asks. The three `Example`s in the file are proofs.
- **Other formalizations in this repository.** None of them was visible in the sandbox.
  - `realistic-claude` and `realistic-claude-cleaned` were first committed on 2026-12-10, after the model's training cutoff (June 2026). `aaai2027.v` shares 14 of its 425 names with the first and 1 with the second, all generic (`zle`, `itv`, `mem`, `fden`, …).
  - It shares 103 names with `../opus-5-5-withproofs/aaai2027.v`, the output of the same model from almost the same prompt. The shared lemmas have different statements and proofs, with different conventions (`approx` with `<` vs. `<=`, `zlt` vs. `zle`), variable names and tactics. Only 13 blocks are textually identical, all one-line transcriptions of the paper's definitions: `curlyvee`, `iadd`, `isub`, `ineg`, `preceq`, `mem`, `neqzero`, `ibot`, `itop`, `dom`, `is_lb`, `is_ub`, `prop_sub`. This is what two independent runs of one model on one paper produce, not copying.
- **Limitation.** The model's thinking was mostly not stored: 793 characters are visible, out of 329k thinking tokens. So this check covers what the run read, not what the model may recall from training. Proofs of textbook facts, such as Galois connections or chaotic iteration, naturally draw on general knowledge.
- **The paper's wording.** The paper says "the agent only reads the LaTeX and `aaai2027.v` files". Strictly speaking, the agent also:
  - grepped its own transcript (45 times, more than the 16 of the withproofs run) to recover the paper after compaction;
  - searched the Rocq standard library with `Search`.

  Neither adds information beyond the paper and the Rocq installation, but the paper could mention both.

## 6. Run summary

Run folder: `~/claude-runs/AAAI2027-opus-5.5-noproof-claude-opus-5-5-20261215-063837-sVg1`. It contains `prompt.md`, `log.jsonl` and the transcript in `claude/projects/`.

| | |
|---|---|
| Model | `claude-opus-5-5`, effort `xhigh`, Claude Code 2.1.346, `claude -p` in bubblewrap |
| Tools | Read, Write, Edit, Glob, Grep, rocq-mcp 0.3.1 (Rocq 9.0.1) |
| Prompt | the paper's LaTeX without proofs, on stdin (54 KB, 721 lines) |
| Time | 2026-12-15, 06:38 to 08:06 local time: 87 min wall clock, 77 min of API time |
| Turns | 296 turns, 293 tool calls, no subagents |
| Context compactions | 2, at +43 min and +86 min |
| Tokens | 516k output (329k of them thinking), 36.7M cache reads, 0.72M cache writes, 7k uncached input |
| Cost | $23.43 (list price, from the result record in `log.jsonl`) |
| Result | success; `aaai2027.v` is 3656 lines (171 KB) |

`ccusage` reports $22.92 and 499k output tokens for this session: it misses the two compaction calls, which `modelUsage` in the result record includes. To run it: `CLAUDE_CONFIG_DIR=<run folder>/claude ccusage claude session --offline`.

**Tool calls:**

| Tool | Calls |
|---|---|
| Edit | 93 |
| rocq_compile_file | 72 (25 compiled, 47 reported errors) |
| Grep | 54 (45 on its transcript, 9 on `aaai2027.v`) |
| rocq_check | 29 |
| Read | 16 |
| rocq_start | 14 |
| rocq_query | 9 |
| Write | 3 |
| Glob, rocq_health, rocq_assumptions | 1 each |

**Timeline.** Each entry gives the time at which a statement first appears in the file, counted from the start.

| Elapsed | Event |
|---|---|
| 0–13.5 min | planning, before the first tool call |
| +14 min | two tiny test writes to `aaai2027.v` (an import, then a dummy lemma) to try rocq-mcp |
| +20 min | first real version of the file |
| +24 min | claims 4, 7, 8, 9, 16 (order theory, interval lattices) |
| +27 min | `chaotic_iteration` and `gfp_order_independent` (core of claim 6), `sound_compose` |
| +29 min | claims 1, 2, 3, 5, 10, 11, 12 (Cartesian and interval domains, bounds(ℤ)) |
| +38 min | claim 13 (interval arithmetic) |
| +43 min | first compaction; 44 greps of the transcript to recover the figures |
| +59 min | claim 14 |
| +62 min | claim 15 |
| +66 min | claim 17 |
| +69 min | claim 18 |
| +70 min | claim 19 |
| +81 min | claim 20 |
| +84 min | claim 21 |
| +85 min | `claim_6_chaotic_iteration`, after grepping the claim-6 sentence |
| +86 min | second compaction, then the `Print Assumptions` block |
| +87 min | end |

**Other observations:**
- **rocq-mcp failures.** Seven rocq-mcp calls failed with "No node at point":
  - three `rocq_query` calls, with a preamble or a file;
  - three `rocq_start` calls, two with a preamble only and one at a position in the file;
  - `rocq_assumptions`. The agent therefore checked the axioms with a `Print Assumptions` block at the end of the file. Compiling the file prints the axioms of each claim.
- **Final report.** The agent's final message is accurate. It lists the distinct-variables assumption for claims 14, 15, 17 and 21, but claims 19 and 20 assume it too.
- **Leftover files.** The run left `.aaai2027.aux`, `.lia.cache`, `.nia.cache` and `rocq_mcp_cache_12_.v` in the experiment folder. They come from coqc and rocq-mcp, and were not copied here.
- **Provenance.** `aaai2027.v` is byte-identical to the file in the experiment folder. `prompt.md` and `log.jsonl` are byte-identical to the files in the run folder.

## 7. Comparison with the withproofs run

| | withproofs (`../opus-5-5-withproofs`) | noproof (this folder) |
|---|---|---|
| Prompt | 782 lines, 63 KB, with 6 proofs and 2 examples | 721 lines, 54 KB, without them |
| Wall clock / API time | 78 / 69 min | 87 / 77 min |
| Output tokens (thinking) | 525k (319k) | 516k (329k) |
| Cost | $23.30 | $23.43 |
| Compactions | 2 (+37, +71 min) | 2 (+43, +86 min) |
| Transcript greps | 16 | 45 |
| `aaai2027.v` | 3983 lines, 184 KB, compiles in 12 s | 3656 lines, 171 KB, compiles in 8 s |
| Division relations | real numbers, as in the paper | `Z.div` (2.2, item 2) |
| Axioms | `classic`, `constructive_indefinite_description`, `sig_forall_dec`, `functional_extensionality_dep` | `classic`, `constructive_indefinite_description` |
| Claim 5 | adds "f₁ monotone" to the paper's claim | no added hypothesis (S[c] is proved monotone) |
| Claim 6 | compositions only; executions not modelled | also finite executions that stop at a common fixpoint |
| Claim 21 witness | the paper's example | its own: x [5,6], y [2,2], z [2,3] |
| Propagators | the two developments agree on all 79,507 test boxes (Section 3.2) | |

Removing the proofs did not prevent the run from proving all 21 claims. It took 9 more minutes, and the run grepped the paper back from its transcript more often.

## 8. How to reproduce the checks

```sh
# outside this folder, so that no build files appear here
mkdir -p /tmp/check && cp aaai2027.v /tmp/check/ && cd /tmp/check
coqc -Q . AAAI aaai2027.v   # 8 s; ends with the Print Assumptions output for each claim
```

To evaluate an example, put the following in a file next to the compiled copy and run `coqc -Q . AAAI` on it:

```coq
From Stdlib Require Import ZArith List.
From AAAI Require Import aaai2027.
Import ListNotations. Open Scope Z_scope.
Inductive V := vx | vy | vz.
Definition Veq : forall a b : V, {a = b} + {a <> b}. decide equality. Defined.
Definition mk (ix iy iz : itv) : dom V :=
  fun w => match w with vx => ix | vy => iy | vz => iz end.
Eval vm_compute in let d := prop_mul26 V Veq [vx; vy; vz] vx vy vz
  (mk (Fin 5, Fin 6) (Fin 2, Fin 2) (Fin 2, Fin 3)) in (d vx, d vy, d vz).
```

The tests of Section 3.2 follow the same pattern and take about 2 minutes with `vm_compute`:
- they build every box from the listed intervals and compare results with a boolean equality up to ∼;
- the differential test compiles the two developments as two modules of one library, with a conversion between their extended-integer types;
- the brute-force best result enumerates all integer triples of the box and takes the hull of the solutions.
