(** * Claim 12

    Paper claim:

      alpha_I(P) = x in X |-> alpha_i(P(x))
      gamma_I(Pbar) = x in X |-> gamma_i(Pbar(x))

    "The pair <alpha_I, gamma_I> is a Galois connection [12]."

    This is a Galois connection between the Cartesian abstraction [D]
    (claim 2) and the interval abstraction [I] (claim 11). *)

From Stdlib Require Import ZArith List Lia Classical Description.
From Paper Require Import claim1 claim2 claim3 claim8 claim9 claim10 claim11.

Open Scope Z_scope.

(** The abstraction of an empty set is a bottom interval, and conversely. *)
Lemma alphai_empty_ibot : forall S, (forall v, ~ S v) -> ibot (alphai S).
Proof.
  intros S H. right; left. unfold alphai; simpl.
  apply zglb_empty. intros t [v [Hv _]]. exact (H v Hv).
Qed.

Lemma alphai_ibot_empty : forall S v, ibot (alphai S) -> ~ S v.
Proof.
  intros S v Hb Hv.
  assert (Hlo := alphai_lo S v Hv).
  assert (Hhi := alphai_hi S v Hv).
  destruct Hb as [Hb | [Hb | Hb]].
  - apply Hb. eapply zle_trans; eassumption.
  - rewrite Hb in Hlo; simpl in Hlo; exact Hlo.
  - rewrite Hb in Hhi; simpl in Hhi; exact Hhi.
Qed.

Section CartesianToIntervals.

  Variable V : Type.

  Definition alphaI (d : CartD V) : IDom V := fun x => alphai (d x).
  Definition gammaI (e : IDom V) : CartD V := fun x => gammai (e x).

  (** *** Claim 12 *)
  Theorem claim12 : galois (@dle V) (@idle V) alphaI gammaI.
  Proof.
    intros d e; split.
    - (* alpha_I(d) [=. e  ->  d <= gamma_I(e) *)
      intros [Hb | Hle].
      + (* the abstraction of [d] is bottom, hence [d] itself is *)
        left. destruct Hb as [x0 Hx0]. exists x0. intros v Hv.
        exact (alphai_ibot_empty (d x0) v Hx0 Hv).
      + right. intros x v Hv.
        apply (proj1 (claim10 (d x) (e x)) (Hle x) v Hv).
    - (* d <= gamma_I(e)  ->  alpha_I(d) [=. e *)
      intros [Hb | Hle].
      + left. destruct Hb as [x0 Hx0]. exists x0.
        apply alphai_empty_ibot. exact Hx0.
      + right. intros x.
        apply (proj2 (claim10 (d x) (e x))).
        intros v Hv. apply (Hle x v Hv).
  Qed.

  Lemma alphaI_mono : hmonotone (@dle V) (@idle V) alphaI.
  Proof.
    apply (galois_mono_alpha (@dle V) (@idle V) alphaI gammaI
             (dle_preorder V) (@idle_preorder V) claim12).
  Qed.

  Lemma gammaI_mono : hmonotone (@idle V) (@dle V) gammaI.
  Proof.
    apply (galois_mono_gamma (@dle V) (@idle V) alphaI gammaI
             (dle_preorder V) (@idle_preorder V) claim12).
  Qed.

  (** The composite Galois connection between the concrete domain and the
      interval abstraction; it is the one used to define the best interval
      propagators. *)
  Definition alphaIc (P : PAsn V) : IDom V := alphaI (alphax P).
  Definition gammaIc (e : IDom V) : PAsn V := gammax (gammaI e).

  Lemma galois_compose {A B C} (leA : A -> A -> Prop) (leB : B -> B -> Prop)
        (leC : C -> C -> Prop) (a1 : A -> B) (g1 : B -> A) (a2 : B -> C) (g2 : C -> B) :
    galois leA leB a1 g1 -> galois leB leC a2 g2 ->
    galois leA leC (fun x => a2 (a1 x)) (fun z => g1 (g2 z)).
  Proof.
    intros G1 G2 x z; split.
    - intros H. apply G1. apply G2. exact H.
    - intros H. apply G2. apply G1. exact H.
  Qed.

  Theorem galois_concrete_interval :
    galois (@Incl V) (@idle V) alphaIc gammaIc.
  Proof.
    apply (galois_compose (@Incl V) (@dle V) (@idle V) alphax gammax alphaI gammaI).
    - apply claim3.
    - apply claim12.
  Qed.

End CartesianToIntervals.

Arguments alphaI {V} d.
Arguments gammaI {V} e.
Arguments alphaIc {V} P.
Arguments gammaIc {V} e.
Arguments claim12 {V}.
Arguments galois_concrete_interval {V}.
