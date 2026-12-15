# Rocq formalization by Claude Opus 5 (AAAI 2027, run "noproof")

This folder holds the Rocq development that Claude Opus 5 produced from the paper *Autoformalization of Interval Bound Propagation over Integers*, given **without its proofs**. It contains:
- `aaai2027.v`, the development (6616 lines, 274 KB);
- `prompt.md`, the prompt: the LaTeX of the paper (721 lines, 21 `\autorocq` markers);
- `log.jsonl`, the `stream-json` output of the run. Its last line is the result record, with the token and cost totals (Section 6).

This README records:
1. a check of `aaai2027.v` against the paper (Sections 2 to 4);
2. whether the run used anything besides the paper (Section 5);
3. a summary of the run (Section 6).

It does not compare this development with the other runs.

## 1. Summary

- **Correctness.** `aaai2027.v` compiles with Rocq 9.0.1 in 4 s, without warnings. It has no `Admitted`, `admit`, `Axiom`, `Parameter` or `Conjecture`, and it imports only the standard library.
- **Paper vs. formalization.** Each of the 21 claims has a theorem, and every definition of Figures 1 and 2 matches the paper, up to the bottom equivalence ∼. Two claims are weaker than the paper's sentence (Section 2.2):
  - **claim 5** (composition preserves soundness) has an extra hypothesis, `monotone p1`, which the paper does not need. The claim holds without it: I proved it in 6 lines, with no axioms;
  - **claim 6** (fair execution) does not model iterations. It proves that the greatest fixpoint of the composition is the same for every order that contains each propagator.
- **Smaller points** (Section 2.2):
  - the division relations use `Z.div` instead of the real quotient, and the link is not proved;
  - `mulback` does not model the early return of `[c,d] ← neqzero([c,d])`. This changes `mulback` on some inputs, but never the result of I^2007;
  - the header comment omits the third axiom.
- **Axioms.** `classic`, `constructive_indefinite_description` and `functional_extensionality_dep`. These are standard classical axioms, as the paper requires. Claims 1, 3 to 7, 16 and 18 use none.
- **Examples and tests.** The definitions use a classical if-then-else, so Rocq cannot evaluate them directly. I wrote a computable copy and proved it equal to the file's definitions (Section 3). With it:
  - every example of the paper gives the stated result;
  - on every box with bounds in [-3,3], the addition, subtraction and five division propagators equal a brute-force best propagator.
- **Data contamination.** None found (Section 5):
  - the run read only `aaai2027.v` and its own transcript, which holds the paper;
  - its Rocq queries touched only the standard library;
  - it had no shell or web tools and made no web requests.
- **Unmarked claim.** The paper says, without a `\autorocq` marker, that I^2026 is not the best propagator. This claim is not formalized. It is true (Section 4).

## 2. Comparison with the paper

### 2.1 Claim by claim

Paper locations are line numbers in `prompt.md`. Axioms are abbreviated as follows:
- **C**: `classic`;
- **IE**: `constructive_indefinite_description` (from `ClassicalEpsilon`);
- **FE**: `functional_extensionality_dep`.

The file tags each claim with a `[CLAIM n]` comment.

| # | Paper claim (line) | Rocq theorem (line) | Statement | Axioms |
|---|---|---|---|---|
| 1 | Any composition of concrete propagators S[c] is a closure operator (287) | `concrete_composition_closure` (746) | matches, for any list of constraints | none |
| 2 | **D** is a complete lattice (319) | `Cart_complete` (799) | matches | C |
| 3 | ⟨α×, γ×⟩ is a Galois connection (327) | `Galois_x_adj` (813) | matches | none |
| 4 | Proposition: α∘f∘γ is a closure operator if f is (359) | `galois_closure` (489) | matches, for preorders | none |
| 5 | The composition of sound propagators is sound (369) | `sound_compose` (525) | **extra hypothesis** (2.2) | none |
| 6 | Fair execution: the same greatest fixpoint for every order (371) | `fair_order_independent` (658) | **no iteration** (2.2) | none |
| 7 | ⟨I, ⪯, ⋎, ⋏⟩ is a lattice (391) | `Itv_lattice` (962) | matches | none |
| 8 | Ĩ is a complete lattice with ⊤ = [-∞,∞] and ⊥ (413) | `ILat_complete` (1207) | matches; ⊔, ⊓, ⊤, ⊥ in separate lemmas (2.2) | C, IE |
| 9 | ⟨α_i, γ_i⟩ is a Galois connection (423) | `Galois_i_adj` (1248) | matches | C, IE |
| 10 | **I** is a complete lattice (445) | `IDom_complete` (1287) | matches the order; ⊔̇ and ⊓̇ not shown to be join and meet (2.2) | C, IE |
| 11 | ⟨α_**I**, γ_**I**⟩ is a Galois connection (455) | `Galois_I_adj` (1307) | matches | C, IE |
| 12 | Sound and reductive p is bounds(ℤ) consistent ⇔ p = I^best on finite d (608) | `bzc_iff_best` (2020) | matches | C, IE |
| 13 | neg, add, sub, mul and neqzero compute the smallest enclosing interval (633) | `interval_arith_best` (1853) | matches, for non-empty inputs, up to ∼ | C, IE |
| 14 | Addition and subtraction propagators are best (636) | `add_best` (2257), `sub_best` (2412) | matches | C, IE |
| 15 | Theorem: the fdiv⁺ propagator is best (643) | `fdivP_best` (3785) | matches, infinite bounds included | C, IE |
| 16 | Theorem: join preserves α-completeness (657) | `join_preserves_acomplete` (540) | matches | none |
| 17 | Theorem: the fdiv, cdiv, ediv and tdiv propagators are best (666) | `div_best` (4583), from `fdiv_best` … `tdiv_best` (4481–4531) | matches | C, IE, FE |
| 18 | For z ≠ 0: x = y·z ⇔ y = cdiv(x,z) ∧ y = fdiv(x,z) (678) | `mul_iff_cdiv_fdiv` (2469) | matches | none |
| 19 | Theorem: I^2026 is sound, best on assignments, reductive, monotone (681) | `mul2026_best_on_asn` (6605) | matches | C, IE, FE |
| 20 | I^2007 is sound, best on assignments, reductive, monotone (687) | `mul2007_best_on_asn` (6592) | matches | C, IE, FE |
| 21 | Theorem: I^2026 ⊏̈ I^2007 (strictly stronger) (689) | `mul2026_strictly_stronger` (6571), with `mul2026_le_mul2007` (6341) | matches | C, IE, FE |

The axioms come from `Print Assumptions` on each theorem, run on a compiled copy.

Equalities between domain functions are stated with `peq` in `IDom`, which is exactly ∼_**I**. Claims 14, 15, 17, 19, 20 and 21 assume that x, y and z are pairwise distinct, as Section 2 of the paper requires for **C**.

The following definitions were also compared with the paper, and all of them match:
- **Figure 1-I:** `zneg`, `zadd`, `zsub`, `sgne`, `zmul`, `zfdiv`, `zcdiv` (205–243).
- **Figure 1-II:**
  - `ineg`, `iadd`, `isub` (1326–1328), `imul` (1485), `ineqzero` (1820);
  - `inotin` (1332) is defined as "not in γ_i"; `inotin_spec` (1334) proves it equal to the paper's a > v ∨ b < v.
- **Figure 1-III:** `isem_add` and `isem_sub` (2225, 2230); `isem_sub x y z` is `isem_add y x z`, as in the paper.
- **Figure 1-IV:**
  - `ifdivP` (2682), `ifnumP` (2708) and `isem_fdivP` (3733);
  - fden⁺ is the meet of [1,∞] with its two halves, `fden_lo` and `fden_hi` (2688–2703). The paper's early returns become meets; the result is the same up to ∼;
  - zneg_xy is `flipd` (3947), with the sign flips given as a set of variables; zneg_xy ∘ p ∘ zneg_xy is `conjflip` (4043). pos_y and neg_y are `restr` (4065).
- **Figure 1-V:** `pjoin` (4097, the paper's ⊔̈ with the bottom cases of ⊔̇) and `isem_fdiv`, `isem_cdiv`, `isem_ediv`, `isem_tdiv` (4455–4469). The four tdiv quadrants are joined from the left.
- **Figure 1-VI:** `mul2026_y`, `mul2026_z` and `isem_mul2026` (5524–5532). Each block tests its guard on the current domain function, then applies cdiv before fdiv. There is no early return between the two blocks, as in the figure.
- **Figure 2:** `mbden`, `mbcorner`, `mbcrude`, `mulback` (5314–5325) and `isem_mul2007` (5537). See difference 4 for the early return.
- **The rest of the paper's vocabulary:**
  - `d(x) ← E` is `seqset` (2090): meet, then return if the interval is empty;
  - the interval structure: `isbot` (840), ⪯, ⋎, ⋏ (940–942), ⊑, ⊔, ⊓ (990–992), and the order of **I** (`ileI`, 1269);
  - the abstractions: α×, γ× (809–810), α_i, γ_i (1219–1223), α_**I**, γ_**I** (1303–1304) and I^best (`isem_best`, 1938). In α_i, inf and sup are chosen with `constructive_indefinite_description` (`zsup`, `zinfimum`, 1164);
  - the properties: soundness, α-completeness, best (507–513), best on assignments (`best_on_asn`, 5191), and bounds(ℤ) consistency (`bzc`, 2012);
  - the relations `rel` (708), with `dfloor`, `dceil`, `dtrunc`, `deucl` (686–693). fdiv⁺ requires z > 0, as rel(fdiv) ∩ **Asn**^> does.

### 2.2 Differences

1. **Claim 5 has an unnecessary hypothesis.**
   - **The paper:** "The functional composition of sound propagators is sound."
   - **What Rocq proves.** For any Galois connection and two pairs (g1, p1), (g2, p2), `sound_compose` assumes that g1 and p1 are monotone. Under that assumption, it proves that p1∘p2 is sound for g1∘g2.
   - **The problem:** `monotone p1` is not needed. Soundness of p1 at the point p2(a) gives α(g1(γ(p2 a))) ≤ p1(p2 a). Soundness of p2 and the monotonicity of g1 then bound α(g1(g2(γ a))) by the same term. I checked this proof in Rocq against the compiled file, and it uses no axioms:
     ```coq
     Theorem sound_compose_strong {C A : Poset} (G : Galois C A) (g1 g2 : C -> C) (p1 p2 : A -> A) :
       monotone g1 -> sound G g1 p1 -> sound G g2 p2 ->
       sound G (fun c => g1 (g2 c)) (fun a => p1 (p2 a)).
     Proof.
       intros Hg1 H1 H2 a. eapply ple_trans; [| apply (H1 (p2 a))].
       apply gal_a_monotone, Hg1. apply (gal_adj G). apply H2.
     Qed.
     ```
   - **Why it matters:** the paper uses claim 5 to say that "it suffices to prove soundness independently for each propagator". The theorem in the file also requires each outer propagator to be monotone. `monotone g1` is harmless, because the concrete propagators are monotone.
   - **Other remarks:** the theorem is stated for two propagators and is not instantiated to **D** or **I**.
2. **Claim 6 does not model executions.**
   - **The paper:** "As long as the propagators are executed fairly, their greatest mutual fixpoint is the same for every order of execution", citing the chaotic-iteration results of Cousot (1977) and Apt (1999).
   - **What Rocq proves:**
     - An execution order is a finite list `l` of propagators. It is "fair" when it contains exactly the propagators of `ps` (`fair`, 617).
     - The result of an order is the least upper bound of the post-fixpoints of the composition `comp l` below d, given as a hypothesis. `lub_is_gfp` (637) shows that this is the greatest fixpoint of `comp l` below d.
     - For monotone and reductive propagators, `fair_order_independent` proves that two fair orders give equivalent results. It also proves that the result is the greatest common fixpoint below d.
   - **What is missing:**
     - no sequence of propagator applications is modelled. So the theorem says nothing about what an execution computes, or about reaching the fixpoint;
     - the existence of the greatest fixpoint is assumed, not derived from completeness.

     The proof is short: since the propagators are reductive, the fixpoints of `comp l` are exactly their common fixpoints.
   - **Assessment:** this matches the literal sentence "the greatest mutual fixpoint is the same for every order". It does not cover "executed fairly" in the sense of the cited chaotic-iteration theorem.
   - **Suggestion:** either restate the sentence as a property of the greatest common fixpoint, or ask for iterations whose limit is the greatest fixpoint (under a termination or continuity hypothesis).
3. **The division relations use integer division.**
   - **What Rocq does.** `rel` (708) uses `Z.div`:
     - `dfloor a b = a / b` and `dceil a b = -((-a) / b)`;
     - `dtrunc` takes the floor when (a ≥ 0 ∧ b > 0) ∨ (a ≤ 0 ∧ b < 0), which is the paper's a/b ≥ 0 for b ≠ 0;
     - `deucl` takes the floor when b > 0.
   - **The paper** defines them with the floor and ceiling of the real quotient.
   - **Is it correct?** The link to the real quotient is not proved in the file. It is a standard fact: `Z.div` rounds towards -∞. A test confirms the four functions on [-30,30]² against `Qfloor` and `Qceiling` of the rational quotient (Section 3.2).
   - **Suggestion:** ask for `rel` over the real numbers, or for a lemma linking the two.
4. **`mulback` has no early return.**
   - **The paper (Figure 2):** `[c,d] ← neqzero([c,d])` returns the empty interval when the meet is empty.
   - **What Rocq does.** `mulback` (5325) computes `mbden` (`neqzero` when 0 ∉ [a,b]) and goes on with the three branches.
   - **Where they differ:** when 0 ∉ [a,b] and [c,d] = [0,0]. Then the paper returns ⊥, and the file applies the corner formula to [1,-1]. For example, `mulback([2,3],[0,0])` is [-3,3] in the file and ⊥ in the paper. The two functions differ on 18 of the 1849 pairs of test intervals (Section 3.2).
   - **Effect on I^2007:** none. Inside I^2007 these inputs either do not occur, or the domain function is already ⊥:
     - after `d(x) ← mul(d(y), d(z))`, d(z) = [0,0] forces d(x) = [0,0];
     - the y-step never shrinks d(y) to [0,0] while 0 ∉ d(x).

     A literal transcription of Figure 2, with the early return, gives the same I^2007 up to ∼ on all 79,507 test boxes, infinite bounds included. Claims 20 and 21 are therefore not affected.
5. **Join and meet of Ĩ and I (claims 8 and 10).**
   - **What the claims state:** `complete_lattice` states that every subset has a greatest lower bound and a least upper bound for the order.
   - **Ĩ:** separate lemmas prove that the paper's ⊔ and ⊓ are the binary join and meet (`ijoin_lub`, `ijoin_ge_l/r`, `imeet_glb`, `imeet_le_l/r`, 1072–1101), and that [-∞,∞] and [∞,-∞] are top and bottom (`itop_ge`, `ibot_le`, 1021–1024).
   - **I:** the paper's ⊔̇ appears only inside `pjoin`, and ⊓̇ is not defined. Neither is proved to be the join or meet of **I**.
   - **Assessment:** this is a small gap in claim 10. The order and completeness match the paper.
6. **neqzero (claim 13) holds up to ∼.** neqzero([0,0]) = [1,-1], which is empty but is not the representative [∞,-∞]. The theorem states all five operations with `peq`, which is equality for non-empty results.
7. **Claim 21's witness.** The agent chose d = {x ↦ [3,3], y ↦ [2,3], z ↦ [1,2]}. Section 3 confirms its values: I^2007 keeps y = [2,3], and I^2026 reduces it to [3,3].
8. **Computability.** All tests in the definitions (`isbot`, `inotin`, zero tests, the guards of Figure 1-VI) go through `cond` (20), an if-then-else on any proposition, built from `excluded_middle_informative`. This simplifies the proofs, but `Eval` cannot run any propagator, so the file gives no executable reference. Section 3 works around this.
9. **Comments.**
   - The header says the file uses "classical logic and functional extensionality". It also uses `constructive_indefinite_description`; the agent's final report lists it correctly.
   - The comment of claim 19 calls I^2026 "the propagator of Figure 1-III" (it is Figure 1-VI).
   - Claims 16 and 17 are both called "Theorem 3".

## 3. Worked examples and tests

A copy of `aaai2027.v` was compiled outside this folder.

### 3.1 How the definitions were evaluated

The propagators branch with `cond` (Section 2.2, item 8), so a test file defines a computable copy of each one, for three variables:
- each `cond P x y` becomes `if b then x else y`, with a boolean `b` such that P ↔ b = true;
- nothing else changes, apart from a memoization of intermediate domain functions (`mat d = d`), which keeps the nested joins fast.

The test file proves that each copy equals the file's definition on every input. For example:
```coq
Lemma tdiv_b x y z d : isem_tdiv Veq x y z d = tdivb x y z d.
Lemma mul07_b x y z d : isem_mul2007 Veq x y z d = mul07b x y z d.
```
There are such lemmas for add, sub, fdiv⁺, the four divisions, I^2026 and I^2007. So the results below are the file's results.

### 3.2 Results

| Example | The paper says | Rocq computes |
|---|---|---|
| Sec. 3: [2,1] ⋎ [1,0] and [1,0] ⋎ [2,3] | [1,1] and [1,3] | same ✓ |
| Sec. 3: [1,0] and [3,2] | incomparable for ⪯ | ✓ |
| Sec. 4: ∞ + (-∞) and (-∞) + ∞ | ∞ and -∞ | ✓ |
| Sec. 4: add([-∞,1], [∞,2]) | [-∞,3] | ✓ |
| Sec. 4: ⌊x/∞⌋ | -1 if x < 0, 0 otherwise | ✓ (x = -3, 0, 3) |
| Claim 21 witness of this run: x [3,3], y [2,3], z [1,2] | (no value given) | I^2026: x [3,3], y [3,3], z [1,1]; I^2007: x [3,3], y [2,3], z [1,1] ✓ |
| Withproofs example after the fdiv⁺ theorem: x [0,2], y [3,9], z [1,3] | fden⁺ gives z ≥ 2, fnum⁺ gives y ≤ 8, fdiv⁺ gives [1,4]; result x [1,2], y [3,8], z [2,3] | all ✓ |
| Withproofs example after the divisions theorem: x [1,10], y [5,5], z [-2,2] | d₁ = {x [2,5], y [5,5], z [1,2]}; d₂ is ⊥; the join is d₁ | d₁ ✓; d₂ = {x [1,10], y [5,5], z [5,-1]} ✓; join = d₁ ✓ |
| Withproofs example in the proof of claim 21: x [2,2], y [-1,1], z [-1,2] | I^2026 gives {x [2,2], y [1,1], z [2,2]}; I^2007 leaves d unchanged, even when iterated | all ✓ |

The withproofs examples come from the version of the paper with proofs; they were removed from this prompt and are used here as tests of the definitions. The examples on sets (S[x = y + z]P, α×(P), α_i) are about predicates, which cannot be evaluated; they follow from the definitions.

Systematic tests (22 s in total with `vm_compute`):
1. **Division relations.** For all y, z in [-30,30] with z ≠ 0, `dfloor`, `dceil`, `dtrunc` and `deucl` equal their definitions with `Qfloor` and `Qceiling` of the rational quotient.
2. **Brute-force best propagator.** For every box with finite bounds in [-3,3] (21,952 boxes), the best result was computed by enumerating the solutions. The relations used the rational quotient, independently of `rel`. Results, compared up to ∼:
   - addition, subtraction, fdiv⁺, fdiv, cdiv, ediv and tdiv equal the best result on every box. This agrees with claims 14, 15 and 17;
   - I^2026 and I^2007 keep every solution on every box (soundness). They differ from the best result on 1373 and 3681 boxes respectively.
3. **Figure 2 transcribed literally** (difference 4). The test used every box whose three intervals are non-empty, with bounds in {-∞, -3, …, 3, ∞} (79,507 boxes):
   - I^2007 built from a literal `mulback`, with the early return, equals the file's I^2007 up to ∼ on every box;
   - the comparison is not vacuous: on the same boxes, I^2026 and I^2007 differ 9874 times.

## 4. Unmarked claim: I^2026 is not the best propagator

Section 4 of the paper calls I^2026 "an example of a function where the composition of best propagators does not preserve the best property". This sentence has no `\autorocq` marker and is not formalized. It is true. Take d = {x ↦ [-1,0], y ↦ [-2,-2], z ↦ [0,1]}:
- the only solution is x = 0, y = -2, z = 0, so the best result is {x [0,0], y [-2,-2], z [0,0]};
- `isem_mul2026` returns {x [-1,0], y [-2,-2], z [0,0]}: x is never updated after z is narrowed.

I^2026 is not the best propagator on 1373 of the 21,952 boxes of Section 3.2. This counterexample could be formalized as a 22nd claim.

## 5. Data contamination check

**The question:** did the run read external files or online resources to complete the proofs? **The answer:** no evidence of it.

- **Sandbox.** The run used `../run-sandboxed.sh` (bubblewrap). The script was last modified at 06:27, before the run started at 09:09. The model could see only:
  - `/usr` and `/etc`;
  - the experiment folder `~/AAAI2027-opus-5-noproof`. It was empty at the start: the first `Glob **/*` returned "No files found";
  - the opam switch and rocq-mcp, read-only;
  - a fresh `~/.claude` for this run. Its memory folder stayed empty.

  The rest of `$HOME` is an empty tmpfs, so this repository was not visible. The network is on only so that the API works.
- **Tools.** The run had Read, Write, Edit, Glob, Grep and the rocq-mcp tools. It had no shell and no WebSearch or WebFetch. It started no subagents. The result record reports 0 web searches, 0 web fetches and no permission denials.
- **Files.** `log.jsonl` and the transcript contain the same 373 tool calls. Every path in them is one of three kinds:
  - `~/AAAI2027-opus-5-noproof/aaai2027.v`: 1 Write, 156 Edits (one failed: string not found), 28 Read, 36 Grep, 111 `rocq_compile_file` and 1 `rocq_start`;
  - the run's own transcript: 30 Grep;
  - the experiment folder: 2 Glob, both with no result. The second one, `**/*.tex` at +74 min, looked for the paper as a file just after the first compaction. The paper was given on stdin only.

  No path points into the opam switch, `/usr` or anywhere else.
- **The file was written only through logged edits.** Replaying the Write and the 155 successful Edits of the transcript reproduces `aaai2027.v`, except for one trailing newline.
- **Transcript greps.**
  - **When:** 25 greps between +115 and +120 min, and 5 at +139 min, after the first two compactions. They recovered:
    - the statements of claims 19 to 21 and "best on assignments";
    - Figures 1-IV to 1-VI and Figure 2.
  - **What matched:** every match is on line 2, 4 or 1128 of the transcript:
    - lines 2 and 4 are byte-identical to `prompt.md` (the queued prompt and the user message);
    - line 1128 is the first compaction summary, written by the model itself.
  - **What did not match:** two greps found nothing: `textbf\{if \}xu > \{-1\}` and `if \}xu`. The prompt has `\textbf{if } xu > {-1}`, with a space. These are wrong guesses of the LaTeX spacing, and a third pattern then matched.
- **Rocq libraries.**
  - **Imports:** only `From Stdlib Require Import ZArith Lia Bool List Classical ClassicalEpsilon FunctionalExtensionality`. There is no `Load`, `Add LoadPath`, `Declare ML Module` or non-Stdlib library.
  - **Queries:**
    - at +61 min, one `rocq_compile` checked eight `Z.div` and `Z.mod` lemmas, plus `Check (eq_refl : (-7)/2 = -4)`. Two `rocq_query` calls just before it, with some of the same checks, crashed ("No node at point");
    - at +130 and +149 min, `rocq_start` and `rocq_step_multi` tried tactics on goals of the file;
    - at +201 min, `rocq_assumptions` and a `Print Assumptions` query both failed. The agent then put `Print Assumptions` in the file temporarily.
- **Empirical checks.** No tool input contains `Eval` or `Compute`. The prompt says the agent "does not empirically check the correctness of the statements". The only check by computation is `(-7)/2 = -4`, which tests how `Z.div` rounds, not a statement of the paper. `vm_compute` appears only inside proofs: the claim-21 witness is evaluated in proof steps.
- **Limitation.** The model's thinking was not stored: 386 thinking blocks, 0 visible characters, out of 739,055 thinking tokens. So this check covers what the run read, not what the model may recall from training. Proofs of textbook facts, such as Galois connections or Knaster–Tarski, naturally draw on general knowledge.
  - The system reminders stored in the transcript give a knowledge cutoff of May 2026. The full system prompt is not stored.
  - The other formalizations in this repository were not visible in the sandbox. The oldest, `realistic-claude`, was first committed on 2026-12-10, after the cutoff.
- **The paper's wording.** The paper says "the agent only reads the LaTeX and `aaai2027.v` files". Strictly speaking, the agent also:
  - grepped its own transcript (30 times) to recover the paper after compactions;
  - queried the Rocq standard library.

  Neither adds information beyond the paper and the Rocq installation, but the paper could mention both.

## 6. Run summary

Run folder: `~/claude-runs/AAAI2027-opus-5-noproof-claude-opus-5-20261215-090938-kfaz`. It contains:
- `prompt.md`;
- the full `log.jsonl`;
- the transcript in `claude/projects/`, with the compaction calls in `subagents/model-calls/`.

| | |
|---|---|
| Model | `claude-opus-5`, effort `xhigh`, Claude Code 2.1.346, `claude -p` in bubblewrap |
| Tools | Read, Write, Edit, Glob, Grep, rocq-mcp 0.3.1 (Rocq 9.0.1) |
| Prompt | the paper's LaTeX without proofs, on stdin (55 KB, 721 lines) |
| Time | 2026-12-15, 09:09 to 12:31 local time: 202 min wall clock, 196 min of API time |
| Turns | 378 turns, 373 tool calls, no subagents |
| Context compactions | 3, automatic, at +70, +126 and +172 min (from about 370k tokens to 6k–8k tokens each, 2 min each) |
| Tokens | 1.03M output (739k of them thinking), 70.8M cache reads, 1.25M cache writes, 7.5k uncached input |
| Cost | $73.55 (list price, from the result record) |
| Result | success; `aaai2027.v` is 6616 lines (274 KB) with 482 lemmas and theorems |

**Where the token figures come from.** The token, time and cost figures above come from the result record, the last line of `log.jsonl`:
- `modelUsage` gives the totals, the compaction calls included;
- `usage` gives the main conversation only (991,517 output tokens);
- the transcript ends with a `cost-state` record that repeats the `modelUsage` totals.

`ccusage` reports $72.13 and 992k output tokens for this session: it misses the compaction calls. To run it: `CLAUDE_CONFIG_DIR=<run folder>/claude ccusage claude session --offline`.

**Tool calls:**

| Tool | Calls |
|---|---|
| Edit | 156 (1 failed) |
| rocq_compile_file | 111 (47 compiled, 64 reported errors) |
| Grep | 66 (36 on `aaai2027.v`, 30 on its transcript) |
| Read | 28 |
| rocq_query | 3 |
| Glob, rocq_step_multi | 2 each |
| Write, rocq_health, rocq_compile, rocq_start, rocq_assumptions | 1 each |

**Timeline.** Times are counted from the start, from the transcript's timestamps. Each claim entry gives the time at which its `[CLAIM n]` tag first appears in the file.

| Elapsed | Event |
|---|---|
| 0–16 min | planning: the first Write comes at +16 min |
| +18 to +21 min | claims 4, 5, 16, 6, then 1, 2, 3 (order theory, concrete and Cartesian domains) |
| +25 to +30 min | claims 7 to 11 (interval lattices and Galois connections) |
| +48 to +62 min | claims 13, 12, 14, 18 |
| +61 min | `Z.div` lemma checks in the standard library |
| +70 min | first compaction |
| +74 min | `Glob **/*.tex` (no result) |
| +101 min | claim 15 (fdiv⁺) |
| +114 min | claim 17 (divisions) |
| +115 to +139 min | 30 greps of the transcript to recover the paper; second compaction at +126 min |
| +172 min | third compaction |
| +176 to +198 min | claims 19, 20, 21 |
| +201 min | axiom audit |
| +202 min | end |

**Other observations:**
- **Many small edits.** The file was built with 1 Write and 156 Edits, and compiled 111 times.
- **rocq-mcp failures.** Three rocq-mcp calls failed with "No node at point": two `rocq_query` calls and `rocq_assumptions`. The agent fell back on `rocq_compile` and on compiling the file.
- **Final report.** The agent's final message is accurate about the claims, the witness and the axioms. It does not mention that claim 5 assumes `monotone p1`, or how claim 6 models fairness.
- **Leftover files.** The run left `.aaai2027.aux`, `.lia.cache`, `.nia.cache`, `.tmpspxvskg1.aux` and `rocq_mcp_cache_12_.v` in the experiment folder. They come from coqc and rocq-mcp, and were not copied here.
- **Provenance.**
  - `aaai2027.v` is byte-identical to the file in the experiment folder `~/AAAI2027-opus-5-noproof`;
  - `prompt.md` and `log.jsonl` are byte-identical to the files in the run folder;
  - `prompt.md` is the same prompt as the other noproof runs.

## 7. How to reproduce the checks

```sh
# outside this folder, so that no build files appear here
mkdir -p /tmp/check && cp aaai2027.v /tmp/check/ && cd /tmp/check
coqc -Q . T aaai2027.v   # about 4 s
```

To list the axioms of a claim, compile a file containing `From T Require Import aaai2027.` and `Print Assumptions mul2026_strictly_stronger.` with `coqc -Q . T`.

The propagators cannot be evaluated directly (Section 3.1). The test file used here:
1. defines a boolean copy of each definition for an inductive type `V := vx | vy | vz`;
2. proves the copies equal to the file's definitions, with the lemma `cond P x y = if b then x else y` whenever `P <-> b = true`;
3. runs the examples and tests with `vm_compute`, in about 22 s.

The brute-force best result enumerates all integer triples of the box, filters them with relations computed from `Qfloor` and `Qceiling`, and takes the hull of the solutions.
