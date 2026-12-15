# Rocq formalization by Claude Fable 5.2 (AAAI 2027, run "noproof")

This folder holds the Rocq development that Claude Fable 5.2 produced from the paper *Autoformalization of Interval Bound Propagation over Integers*, given **without its proofs**. It contains:
- `aaai2027.v`, the development (4657 lines, 197 KB);
- `prompt.md`, the prompt: the LaTeX of the paper;
- `log.jsonl`, the `stream-json` output of the run. Its last line is the result record, with the token and cost totals (Section 6).

This README records:
1. a check of `aaai2027.v` against the paper (Sections 2 to 4);
2. whether the run used anything besides the paper (Section 5);
3. a summary of the run (Section 6) and a comparison with the Opus 5.5 run on the same prompt (Section 7).

**Paper version used for the comparison.** `prompt.md`: 721 lines, 21 `\autorocq` markers. It is byte-identical to `research/articles/gpu-cp/aaai2027-claude-noproof.tex` and to the prompt of the Opus 5.5 noproof run (`../opus-5-5-noproof/prompt.md`). That README lists what was removed from the withproofs prompt: six proofs and two examples. The two removed examples are still evaluated in Section 3, as tests of the definitions.

## 1. Summary

- **Correctness.** `aaai2027.v` compiles with Rocq 9.0.1 in about 100 s. It has no `Admitted`, `admit`, `Axiom`, `Parameter` or `Conjecture`.
- **Paper vs. formalization.** Each of the 21 claims has a theorem, and every definition of Figures 1 and 2 matches the paper. No claim is misstated. Three points deserve attention (Section 2.2):
  - claim 6 models fair executions, but proves that they reach the greatest common fixpoint only when they become stable;
  - the development uses four axioms: the two classical axioms and two axioms of the Rocq real numbers;
  - the neqzero part of claim 13 holds only up to the bottom equivalence ∼.
- **Division relations.** They are stated with the floor and ceiling of the real quotient, as in the paper. The file proves that they equal the integer-division versions (`relR_relZ`).
- **Examples and tests.** Every example in the paper gives the stated result when computed with the Rocq definitions. Two systematic tests also pass (Section 3):
  - on every box with bounds in [-3,3], the addition, subtraction and division propagators equal a brute-force best propagator;
  - the nine propagators give the same results as both Opus 5.5 developments, infinite bounds included.
- **Data contamination.** None found (Section 5):
  - the run read only `aaai2027.v` and its own transcript, which holds the paper;
  - its Rocq queries touched only the standard library;
  - it had no shell or web tools and made no web requests.
- **Unmarked claim.** The paper says, without a `\autorocq` marker, that I^2026 is not the best propagator. This claim is not formalized. It is true (Section 4).

## 2. Comparison with the paper

### 2.1 Claim by claim

Paper locations are line numbers in `prompt.md`. Axioms are abbreviated as follows:
- **C**: `classic`;
- **DD**: `constructive_definite_description`;
- **R**: the two axioms of the standard-library real numbers, `ClassicalDedekindReals.sig_forall_dec` and `functional_extensionality_dep`.

| # | Paper claim (line) | Rocq theorem (line) | Statement | Axioms |
|---|---|---|---|---|
| 1 | Any composition of concrete propagators S[c] is a closure operator (287) | `claim_1_concrete_composition_closure` (3054) | matches, for any list of constraints | R |
| 2 | **D** is a complete lattice (319) | `claim_2_cartesian_complete_lattice` (3127) | matches | C |
| 3 | ⟨α×, γ×⟩ is a Galois connection (327) | `claim_3_cartesian_galois` (3143) | matches | none |
| 4 | Proposition 1: α∘f∘γ is a closure operator if f is (359) | `claim_4_galois_closure_operator` (197) | matches, for preorders | none |
| 5 | The composition of sound propagators is sound (369) | `claim_5_sound_composition` (3070), with `sound_compose` (224) | matches, for n propagators (2.2) | R |
| 6 | Fair execution: the same greatest fixpoint for every order (371) | `claim_6_fair_iterations` (390) | **narrower** (2.2) | none |
| 7 | ⟨I, ⪯, ⋎, ⋏⟩ is a lattice (391) | `claim_7_interval_lattice` (1004) | matches | none |
| 8 | Ĩ is a complete lattice with ⊤ = [-∞,∞] and ⊥ (413) | `claim_8_interval_complete_lattice` (1126) | matches | C, DD |
| 9 | ⟨α_i, γ_i⟩ is a Galois connection (423) | `claim_9_interval_galois` (1167) | matches | C, DD |
| 10 | **I** is a complete lattice (445) | `claim_10_interval_domain_complete_lattice` (3327) | matches, with the paper's ⊔̇ and ⊓̇ as join and meet | C, DD |
| 11 | ⟨α_**I**, γ_**I**⟩ is a Galois connection (455) | `claim_11_interval_domain_galois` (3341) | matches | C, DD |
| 12 | Sound and reductive p is bounds(ℤ) consistent ⇔ p = I^best on finite d (608) | `claim_12_bounds_consistency` (3490) | matches | C, DD, R |
| 13 | ∉ and neqzero behave as described; neg, add, sub, mul compute the smallest enclosing interval (633) | `claim_13_interval_arithmetic` (1778) | matches; neqzero up to ∼ (2.2) | C, DD |
| 14 | Addition and subtraction propagators are best (636) | `claim_14_add_sub_best` (3913) | matches | C, DD, R |
| 15 | Theorem: the fdiv⁺ propagator is best (643) | `claim_15_fdivp_best` (3937) | matches, infinite bounds included | C, DD, R |
| 16 | Theorem: join preserves α-completeness (657) | `claim_16_join_preserves_completeness` (242) | matches | none |
| 17 | Theorem: the fdiv, cdiv, ediv and tdiv propagators are best (666) | `claim_17_divisions_best` (4117) | matches | C, DD, R |
| 18 | For z ≠ 0: x = y·z ⇔ y = cdiv(x,z) ∧ y = fdiv(x,z) (678) | `claim_18_mul_as_divisions` (4175) | matches | R |
| 19 | Theorem: I^2026 is sound, best on assignments, reductive, monotone (681) | `claim_19_mul_properties` (4417) | matches | C, DD, R |
| 20 | I^2007 is sound, best on assignments, reductive, monotone (687) | `claim_20_apt_mul_properties` (4312) | matches, without assuming distinct variables | C, DD, R |
| 21 | Theorem: I^2026 ⊏̈ I^2007 (strictly stronger) (689) | `claim_21_strictly_stronger` (4617) | matches | C, DD, R |

The axioms were read from the `Print Assumptions` block at the end of the file, when compiling it.

The following definitions were also compared with the paper, and all of them match:
- **Figure 1-I:** `zneg`, `zadd`, `zsub`, `sgne`, `zmul`, `zfdiv`, `zcdiv` (765–806).
- **Figure 1-II:** `notin`, `neqzero`, `ineg`, `iadd`, `isub`, `imul` (1530–1544).
- **Figure 1-III:** `prop_add`, `prop_sub` (3877, 3883).
- **Figure 1-IV:**
  - `fdivp` (2005), `fnum` (2029) and `prop_fdivp` (3928);
  - `fden` (2020); its second half, the tests on the upper bound of x, is the separate function `fden_upper` (2012);
  - `znegd`, `posd`, `negd` (3968–3972).
- **Figure 1-V:** `pjoin`, `conj` (zneg∘p∘zneg) and the four division propagators (3975–3990).
- **Figure 1-VI:** `divblock` and `prop_mul26` (4345, 4349). Each block tests its condition on the current domain function. It then applies cdiv before fdiv, as in the figure.
- **Figure 2:** `mulback_k`, `mulback` (2806, 2817) and `prop_mul07` (4302), with no final update of x.
- **The rest of the paper's vocabulary:**
  - the `a ← E` and `d(x) ← E` constructs: `iassign` (2002) and `assign` (3753);
  - the interval structure: `isbot`, the bottom equivalences, ⊑, ⊔, ⊓ on intervals (919–929) and on domain functions (3170–3183);
  - the abstractions: α×, γ× (3136), α_i, γ_i (1150, 910), α_**I**, γ_**I** (3334) and I^best (`best`, 3367). For α_i, inf and sup are defined with `constructive_definite_description`, and inf ∅ = ∞ and sup ∅ = -∞ are proved (`alpha_i_empty`, 1315);
  - the properties: soundness, α-completeness, best, best on assignments (3373–3379), and bounds(ℤ) consistency (3462);
  - the relations `rel` (`relR`, 2449), including fdiv⁺ as rel(fdiv) ∩ **Asn**^>.

### 2.2 Differences

1. **Claim 6 is narrower than the sentence.**
   - **The paper:** "As long as the propagators are executed fairly, their greatest mutual fixpoint is the same for every order of execution."
   - **What Rocq proves.** The setting is a finite list of monotone and reductive propagators on any preorder. A fair execution is an infinite schedule that applies one propagator at each step and each propagator infinitely often (`fair`, 282). For any two fair schedules s and s' and any start d, `claim_6_fair_iterations` proves:
     - the two chains from d have the same greatest lower bounds (the same limit);
     - if the s-chain becomes stable at step k, then its value is the greatest common fixpoint below d. The s'-chain then also becomes stable, on an equivalent element.
   - **What is missing:** when no fair execution becomes stable, the common limit is not shown to be a fixpoint, let alone the greatest one. That would need a continuity hypothesis or transfinite iteration, which is what the cited results of Cousot (1977) and Apt (1999) handle. The README of `../opus-5-5-noproof` gives an execution with infinite bounds that never becomes stable.
   - **Compared with the Opus 5.5 runs:** this is the closest reading of "fairly" among the three. The Opus noproof run assumed executions that stop at a common fixpoint, and the withproofs run did not model executions.
   - **Suggestion:** add "and when the execution terminates" to the sentence, or ask for the limit to be the greatest fixpoint under a continuity hypothesis.
2. **Axioms.**
   - **The paper** says "no assumptions beyond the standard classical axioms".
   - **The exact list** is:
     - `classic` and `constructive_definite_description`;
     - two axioms of the standard-library real numbers: `sig_forall_dec` and `functional_extensionality_dep`.
   - **Where the real-number axioms come from:** only the definition of `rel`, through `floorR` (548), which uses the Archimedean function `up`. This is why claims 1, 5 and 18 depend on them, although their proofs use no real number.
   - **How strong they are:**
     - `sig_forall_dec` follows from the two classical axioms (a 10-line proof, checked with Rocq 9.0.1);
     - `functional_extensionality_dep` does not, but it is a standard axiom.
   - **Axiom-free claims:** 3, 4, 6, 7 and 16.
   - **Suggestion:** name the axioms in the paper. Alternatively, ask for `rel` with integer division: the file already proves the link (`relR_relZ`, 2486), and the two real-number axioms would disappear.
3. **The division relations use the real numbers, as in the paper.**
   - **Rocq** defines `relR` (2449) with `floorR`, `ceilR` and `truncR` applied to the real quotient `IZR y / IZR z`:
     - `floorR r` is `up r - 1`;
     - `truncR` takes the floor when 0 ≤ y/z;
     - ediv takes the floor when z > 0.
   - **The link to integer division:** `floorR_div` and `ceilR_div` (569, 602) prove that these equal `Z.div` versions (`relZ`, 2463). `relR_relZ` (2486) lifts this to all eight relations.
   - **Compared with the Opus 5.5 noproof run:** that run used `Z.div` directly and did not prove the link, so the gap noted in its README does not exist here.
4. **neqzero (claim 13) holds only up to ∼.**
   - **What is proved:** for every non-empty interval i, neqzero(i) ∼ α_i({v ∈ γ_i(i) | v ≠ 0}).
   - **Why exact equality fails:** neqzero([0,0]) = [1,-1] is empty but is not the representative [∞,-∞] = α_i({}).
   - **What this means for the paper:** "yielding the smallest interval containing its non-zero elements" holds in Ĩ, not in I.
   - **The other operations:** neg, add, sub and mul are proved equal to α_i of the image for non-empty inputs, which is the paper's "(non-empty) input intervals".
5. **Distinct variables.**
   - Claims 14, 15, 17, 19 and 21 assume that x, y and z are pairwise distinct, as Section 2 of the paper requires for **C**.
   - Claims 18 and 20 hold without this hypothesis.
   - The variable set X is a type with decidable equality and a list `Xs` of all its elements. This is the paper's "finite set of variables".
6. **Quotients.** Each lattice is a preorder on representatives together with an equivalence (`partial_order`, 35). Equalities between domain functions are stated up to ∼_**I** (`simI`), which is exactly the paper's quotient.
7. **Claim 21's witness.** The prompt contains no example for claim 21. The agent chose d = {x ↦ [2,3], y ↦ [0,2], z ↦ [2,2]}. Section 3 confirms its values: I^2007 keeps x = 3, and I^2026 removes it.
8. **Some statements are more general than the paper's.**
   - Claim 4 is proved for preorders.
   - Claim 16 is proved without using the Galois connection or the lattice structure of C: these hypotheses are unused.
   - Claim 5 is proved for any number of propagators and any abstract domain with a Galois connection to P(**Asn**). It needs no added hypothesis: the concrete propagators are proved monotone.
   - Claims 15 and 17 include infinite bounds.

## 3. Worked examples and tests computed with the Rocq definitions

A copy of `aaai2027.v` was compiled outside this folder. The definitions were then evaluated with `Eval vm_compute` on a type with three variables (Section 8).

### 3.1 Examples

| Example | The paper says | Rocq computes |
|---|---|---|
| Sec. 3: [2,1] ⋎ [1,0] and [1,0] ⋎ [2,3] | [1,1] and [1,3] | same ✓ |
| Sec. 3: [1,0] and [3,2] | incomparable for ⪯ | ✓ |
| Sec. 3: α_i({1,3,7}), α_i({v ≥ 0}), α_i({}) | [1,7], [0,∞], [∞,-∞] | proved with the file's lemmas (α_i is not computable) ✓ |
| Sec. 4: ∞ + (-∞) and (-∞) + ∞ | ∞ and -∞ | ✓ |
| Sec. 4: add([-∞,1], [∞,2]) | [-∞,3] | ✓ |
| Sec. 4: ⌊x/∞⌋ | -1 if x < 0, 0 otherwise | ✓ (x = -3, 0, 3) |
| Claim 21 witness of this run: x [2,3], y [0,2], z [2,2] | (no value given) | I^2026: x [2,2], y [1,1], z [2,2]; I^2007: x [2,3], y [1,1], z [2,2] ✓ |
| Removed example after Theorem fdiv⁺: x [0,2], y [3,9], z [1,3] | fden⁺ gives z ≥ 2, fnum⁺ gives y ≤ 8, fdiv⁺ gives [1,4]; result x [1,2], y [3,8], z [2,3] | all ✓ |
| Removed example after Theorem divisions: x [1,10], y [5,5], z [-2,2] | d₁ = {x [2,5], y [5,5], z [1,2]}; d₂ is ⊥ but keeps x [1,10]; the join is d₁ | d₁ ✓; d₂ = {x [1,10], y [5,5], z [5,-1]} ✓; join = d₁ ✓ |
| Example in the withproofs proof of claim 21: x [2,2], y [-1,1], z [-1,2] | I^2026 gives {x [2,2], y [1,1], z [2,2]}; I^2007 leaves d unchanged, even when iterated; `mul` and both calls to `mulback` give [-2,2] | all ✓ |

The two examples of Section 2 (S[x = y + z]P and α×(P)) are about sets of assignments, which are predicates in Rocq and cannot be evaluated. They follow directly from the definitions `Sc` and `alphaX`.

### 3.2 Systematic tests

1. **Brute-force best propagator.** For every box with finite bounds in [-3,3] (21,952 boxes), the best result was computed by enumerating the solutions. The relations were computed from `Qfloor` and `Qceiling` of the rational quotient, independently of `relR` and `relZ`. Results, compared up to ∼:
   - addition, subtraction, fdiv⁺, fdiv, cdiv, ediv and tdiv equal the best result on every box. This agrees with claims 14, 15 and 17;
   - I^2026 and I^2007 keep every solution on every box (soundness). They differ from the best result on 1373 and 3681 boxes, the same counts as for the Opus 5.5 noproof development.
2. **Differential test against both Opus 5.5 developments.** These were written independently by two other runs (`../opus-5-5-noproof` and `../opus-5-5-withproofs`). The nine propagators of the three developments were run on every box whose intervals are non-empty, with bounds in {-∞, -3, …, 3, ∞} (79,507 boxes):
   - add, sub, fdiv⁺, fdiv, cdiv, ediv, tdiv, I^2026 and I^2007 give the same result (up to ∼) on every box, against both developments;
   - so the three formalizations of Figures 1 and 2 agree, including on infinite bounds;
   - the comparison is not vacuous: on the same boxes it finds 9874 differences between I^2026 and I^2007.

The test of the Opus noproof README that compares integer division with the rational floor and ceiling is not needed here: `relR_relZ` proves it.

## 4. Unmarked claim: I^2026 is not the best propagator

Section 4 of the paper calls I^2026 "an example of a function where the composition of best propagators does not preserve the best property". This sentence has no `\autorocq` marker and is not formalized. It is true. Take d = {x ↦ [-1,0], y ↦ [-2,-2], z ↦ [0,1]}:
- the only solution is x = 0, y = -2, z = 0, so the best result is {x [0,0], y [-2,-2], z [0,0]};
- `prop_mul26` returns {x [-1,0], y [-2,-2], z [0,0]}: x is never updated after z is narrowed.

I^2026 is not the best propagator on 1373 of the 21,952 boxes of Section 3.2. This is the same counterexample as in the two Opus READMEs, and it could be formalized as a 22nd claim.

## 5. Data contamination check

**The question:** did the run read external files or online resources to complete the proofs? **The answer:** no evidence of it.

- **Sandbox.** The run used `../run-sandboxed.sh` (bubblewrap); the script was last modified at 06:27, before the run started. The model could see only:
  - `/usr` and `/etc`;
  - the experiment folder `~/AAAI2027-fable-5.2-noproof`. It was empty at the start: the first `Glob aaai2027.*` returned "No files found";
  - the opam switch and rocq-mcp, read-only;
  - a fresh `~/.claude` for this run. Its memory folder was never created, and its system prompt mentions nothing about the paper (only the folder name, inside the memory path).

  The rest of `$HOME` is an empty tmpfs. The network is on only so that the API works. In particular, the folders of the Opus 5.5 runs, which had finished before this run started, were outside the sandbox.
- **Tools.** The run had Read, Write, Edit, Glob, Grep and the rocq-mcp tools. It had no shell and no WebSearch or WebFetch, and it started no subagents. The result record reports 0 web searches, 0 web fetches and no permission denials.
- **Files.** `log.jsonl` and the transcript contain the same 118 tool calls. Every file path in them is one of two kinds:
  - `~/AAAI2027-fable-5.2-noproof/aaai2027.v`: 1 Write, 43 Edit, 5 Read, 8 Grep, and the rocq-mcp calls that take a file;
  - the run's own transcript: 14 Grep.

  No path points into the opam switch, `/usr` or anywhere else.
- **The file was written only through logged edits.** Replaying the Write and the 43 Edits of the transcript reproduces `aaai2027.v` byte for byte.
- **Transcript greps.**
  - **When:** the context compaction, at +50 to +52 min (Section 6), dropped the paper from the context. Between +64.8 and +65.5 min, the agent grepped its own transcript 14 times. It recovered the statements of claims 16, 17 and 19 to 21, Figures 1-V and 1-VI, and `mulback`.
  - **What matched:** every match is on line 2 or line 4 of the transcript. Both are byte-identical to `prompt.md`: line 2 is the queued prompt and line 4 the user message.
  - **What did not match:** three greps found nothing. Their patterns were `\textsf{cdiv}(x,z)`, `V\. Division Propagators` and `\mathit{zneg}_{x,y}(d)`. The prompt has `\textnormal{cdiv}`, `V. Integer Division Propagators` and `\mathit{zneg}_{xy}(d)` instead. None of the 18 `.tex` files in `research/articles/gpu-cp` contains these three strings. They are wrong reconstructions of the LaTeX from the compacted summary, not text recalled from another version of the paper.
  - **Disclosure:** the agent flagged these greps itself in its final report, as a deviation from the protocol.
- **Rocq libraries.**
  - **Imports:** only `From Stdlib Require Import ZArith Lia List Bool Reals Lra Classical ClassicalDescription Psatz`. There is no `Load`, `Add LoadPath`, `Declare ML Module` or non-Stdlib library.
  - **Queries:**
    - one `rocq_compile` with `Check archimed`, `Check tech_up`, `Print Assumptions archimed` and `Check constructive_definite_description`. Its last command, `Check Z.to_euclidean_division_equations_flags`, failed: no such name;
    - one `Search (up _) (IZR _)`, which crashed;
    - four `About` commands on the file's own lemmas, one of which crashed.
- **No empirical checks.** No tool input contains `Eval` or `Compute`, as the prompt asks. The file has no `Example`. The claim-21 witness is evaluated with `cbv` inside a proof, which is a proof step, not a test.
- **Other formalizations in this repository.** None of them was visible in the sandbox.
  - **realistic-claude folders:** `realistic-claude` and `realistic-claude-cleaned` were first committed on 2026-12-10, after the model's knowledge cutoff (June 2026, as stated in its system prompt). `aaai2027.v` shares 18 of its 528 names with the first and 1 with the second, all generic (`zle`, `zmin`, `ile`, `fden`, …).
  - **Opus 5.5 developments:** it shares 94 names with `../opus-5-5-noproof/aaai2027.v` and 110 with `../opus-5-5-withproofs/aaai2027.v`. No definition or proof is textually identical to the noproof development. Five are identical to the withproofs development, all short transcriptions of Figure 1-I: `zle`, `zleb`, `sgne`, `zfdiv`, `zcdiv`.

  This is what independent runs on one paper produce, not copying.
- **Limitation.** The model's thinking was not stored: 609 characters are visible, out of 413,607 thinking tokens. So this check covers what the run read, not what the model may recall from training. Proofs of textbook facts, such as Galois connections or chaotic iteration, naturally draw on general knowledge.
- **The paper's wording.** The paper says "the agent only reads the LaTeX and `aaai2027.v` files". Strictly speaking, the agent also:
  - grepped its own transcript (14 times) to recover the paper after compaction;
  - queried the Rocq standard library.

  Neither adds information beyond the paper and the Rocq installation, but the paper could mention both.

## 6. Run summary

Run folder: `~/claude-runs/AAAI2027-fable-5.2-noproof-claude-fable-5-2-20261215-080635-Fjhu`. It contains `prompt.md`, the full `log.jsonl` and the transcript in `claude/projects/`.

| | |
|---|---|
| Model | `claude-fable-5-2`, effort `xhigh`, adaptive thinking, Claude Code 2.1.346, `claude -p` in bubblewrap |
| Tools | Read, Write, Edit, Glob, Grep, rocq-mcp 0.3.1 (Rocq 9.0.1) |
| Prompt | the paper's LaTeX without proofs, on stdin (55 KB, 721 lines) |
| Time | 2026-12-15, 08:06 to 09:57 local time: 111 min wall clock, 82 min of API time |
| Turns | 120 turns, 118 tool calls, no subagents |
| Context compactions | 1, automatic, at +50 min (392k tokens reduced to 14k) |
| Tokens | 561k output (414k of them thinking), 13.7M cache reads, 0.64M cache writes, 2.5k uncached input |
| Cost | $35.36 (list price, from the result record) |
| Result | success; `aaai2027.v` is 4657 lines (197 KB) with 350 lemmas and theorems |

**Where the token figures come from.** The token, time and cost figures above come from the result record, the last line of `log.jsonl`:
- `modelUsage` gives the totals, the compaction call included;
- `usage` gives the main conversation only (547,393 output tokens);
- the transcript ends with a `cost-state` record that repeats the `modelUsage` totals;
- each assistant record carries its own `message.usage`.

`ccusage` reports $34.73 and 547k output tokens for this session: it misses the compaction call, which `modelUsage` in the result record includes. To run it: `CLAUDE_CONFIG_DIR=<run folder>/claude ccusage claude session --offline`.

**Tool calls:**

| Tool | Calls |
|---|---|
| Edit | 43 |
| rocq_compile_file | 25 (9 compiled, 16 reported errors) |
| Grep | 22 (14 on its transcript, 8 on `aaai2027.v`) |
| rocq_start | 7 |
| Read | 5 |
| rocq_query | 5 |
| rocq_check | 4 |
| rocq_step_multi | 2 |
| Write, Glob, rocq_health, rocq_compile, rocq_assumptions | 1 each |

**Timeline.** Times are counted from the start, from the transcript's timestamps. Each claim entry gives the time at which its theorem first appears in the file.

| Elapsed | Event |
|---|---|
| 0–19 min | planning: the first output after the initial `Glob` comes at +18.9 min |
| +19 min | standard-library checks (`archimed`, `tech_up`) |
| +21 min | first version of the file (17 KB): claims 4, 6, 16 (order theory, fair iterations, join) |
| +25 min | claims 7, 8, 9 (interval lattices) |
| +30 min | claim 13 (interval arithmetic) |
| +37 min | claims 1, 2, 3, 5, 10, 11, 12 (concrete, Cartesian and interval domains) |
| +38 to +57 min | interval-level theory of fden⁺, fnum⁺ and fdiv⁺ |
| +50 to +52 min | compaction |
| +65 min | 14 greps of the transcript to recover the paper |
| +91 min | claims 14, 15, 17, 18 |
| +98 min | claims 19, 20, 21 |
| +103 min | the whole file compiles |
| +104 to +109 min | axiom audit with a `Print Assumptions` block |
| +111 min | end |

**Other observations:**
- **Large chunks.** The file was written in eight chunks of 17 to 30 KB each (one Write and seven Edits). These were followed by small fixes driven by compile errors.
- **rocq-mcp failures.** Six rocq-mcp calls failed with "No node at point":
  - three `rocq_start` calls: one with a preamble only, two at a position in the file;
  - two `rocq_query` calls, with a preamble or a file;
  - `rocq_assumptions`.

  One `rocq_step_multi` call also failed because its proof state had expired. The agent therefore checked the axioms with a `Print Assumptions` block at the end of the file. Compiling the file prints the axioms of each claim.
- **Compile time.** Compiling takes about 100 s, against 8 s for the Opus noproof development. Many case splits are closed by `lia` and `nia`, and the first compile writes a 102 MB `.lia.cache` next to the source.
- **Final report.** The agent's final message is accurate: axioms, distinct-variable hypotheses, the reading of claim 6, and the transcript greps. One nit: it numbers the paper's theorems 1 to 5. In the paper, `proposition` shares the `theorem` counter, so the printed numbers are 2 to 6.
- **Leftover files.** The run left `.aaai2027.aux`, `.lia.cache` (117 MB), `.nia.cache`, `.nra.cache`, `.tmp5larezo6.aux` and `rocq_mcp_cache_11_.v` in the experiment folder. They come from coqc and rocq-mcp, and were not copied here.
- **Provenance.**
  - `aaai2027.v` is byte-identical to the file in the experiment folder;
  - `prompt.md` and `log.jsonl` are byte-identical to the files in the run folder. (A first copy of `log.jsonl`, made 49 s before the run ended, lacked the last 17 records. It was replaced by the complete log.)

## 7. Comparison with the Opus 5.5 noproof run

Both runs received the same prompt.

| | Opus 5.5 (`../opus-5-5-noproof`) | Fable 5.2 (this folder) |
|---|---|---|
| Wall clock / API time | 87 / 77 min | 111 / 82 min |
| Output tokens (thinking) | 516k (329k) | 561k (414k) |
| Cost (list price) | $23.43 | $35.36 |
| Compactions | 2 | 1 |
| Tool calls | 293 | 118 |
| Transcript greps | 45 | 14 |
| `aaai2027.v` | 3656 lines, 171 KB, compiles in 8 s | 4657 lines, 197 KB, compiles in about 100 s |
| Division relations | `Z.div`, link to the reals not proved | real numbers, as in the paper, proved equal to the `Z.div` versions |
| Axioms | `classic`, `constructive_indefinite_description` | `classic`, `constructive_definite_description`, `sig_forall_dec`, `functional_extensionality_dep` |
| Claim 5 | two propagators, in **D** and in **I** | n propagators, any abstract domain |
| Claim 6 | finite executions that stop at a common fixpoint | infinite fair schedules: same limit; a stable execution is at the greatest common fixpoint |
| Claim 21 witness | x [5,6], y [2,2], z [2,3] | x [2,3], y [0,2], z [2,2] |
| Propagators | the two developments agree on all 79,507 test boxes (Section 3.2) | |

Fable 5.2 made fewer and larger edits, and thought longer before each one. Its statements follow the paper more closely: real division in `rel`, and fairness as infinite schedules. The cost was two extra axioms from the real numbers and a slower build.

## 8. How to reproduce the checks

```sh
# outside this folder, so that no build files appear here
mkdir -p /tmp/check && cp aaai2027.v /tmp/check/ && cd /tmp/check
coqc -Q . AAAI aaai2027.v   # about 100 s; ends with the Print Assumptions output for each claim
```

To evaluate an example, put the following in a file next to the compiled copy and run `coqc -Q . AAAI` on it. The propagators take the variable equality test, then (for those that use the join of **I**) the list of variables:

```coq
From Stdlib Require Import ZArith List.
From AAAI Require aaai2027.
Import ListNotations. Open Scope Z_scope.
Inductive V := vx | vy | vz.
Definition Veq : forall a b : V, {a = b} + {a <> b}. decide equality. Defined.
Notation F := aaai2027.Fin.
Definition mk (ix iy iz : aaai2027.Itv) : aaai2027.DomI V :=
  fun w => match w with vx => ix | vy => iy | vz => iz end.
Eval vm_compute in let d := aaai2027.prop_mul26 Veq [vx; vy; vz] vx vy vz
  (mk (F 2, F 3) (F 0, F 2) (F 2, F 2)) in (d vx, d vy, d vz).
```

Use qualified names rather than `Import aaai2027`: the file defines `conj`, which would hide the standard `conj`.

The tests of Section 3.2 follow the same pattern and take about 1 minute with `vm_compute`:
- they build every box from the listed intervals and compare results with a boolean equality up to ∼;
- the brute-force best result enumerates all integer triples of the box, filters them with relations computed from `Qfloor` and `Qceiling`, and takes the hull of the solutions;
- the differential test compiles the three developments as three modules of one library, with conversions between their extended-integer types.
