(** * Claim 7

    Paper claim:

    "As long as the propagators are executed fairly, their greatest mutual
     fixpoint is the same for every order of execution [7]."

    Formalisation.  Given a complete lattice, a finite set [ps] of monotone and
    reductive propagators and a starting element [d]:

    - [reach x] holds when [x] is obtained from [d] by applying propagators of
      [ps] in an arbitrary order (an execution);
    - [stable x] holds when no propagator of [ps] can remove anything from [x],
      i.e. the execution has converged.  A *fair* execution is precisely one
      that is run until this holds.

    We prove:
    - the greatest common fixpoint [g] of all the propagators below [d] exists
      ([gcfp_exists]);
    - every converged execution ends on [g] ([claim7]), hence any two converged
      executions give the same result ([claim7_order_independent]);
    - [g] is exactly [gfp_d ([[c_1]] o ... o [[c_n]])], the definition of
      [prop(d, C)] used in the paper ([claim7_gfp]). *)

From Stdlib Require Import ZArith List.
Import ListNotations.
From Paper Require Import claim1 claim2 claim3 claim6.

(** Transporting the induced equivalence through a monotone function. *)
Lemma eqv_mono {A} (le : A -> A -> Prop) (f : A -> A) :
  monotone le f -> forall x y, eqv le x y -> eqv le (f x) (f y).
Proof. intros Hf x y [H1 H2]; split; apply Hf; assumption. Qed.

(** If the whole composition is a fixpoint then each individual propagator is,
    because they are all reductive. *)
Lemma comp_list_stable {A} (le : A -> A -> Prop) (qs : list (A -> A)) :
  preorder le ->
  (forall p, In p qs -> monotone le p) ->
  (forall p, In p qs -> reductive le p) ->
  forall x, eqv le (comp_list qs x) x -> forall p, In p qs -> eqv le (p x) x.
Proof.
  intros Pre. destruct Pre as [Hrefl Htrans].
  induction qs as [ | p qs IH ]; simpl; intros Hmono Hred x Hfix q Hq.
  - destruct Hq.
  - (* [w] is the value computed by the tail of the list *)
    set (w := comp_list qs x) in *.
    assert (Hwx : le w x).
    { apply (comp_list_reductive le qs (conj Hrefl Htrans)).
      intros r Hr; apply Hred; right; exact Hr. }
    assert (Hpw : le (p w) w) by (apply Hred; left; reflexivity).
    destruct Hfix as [Hf1 Hf2].
    (* x <= p w <= w <= x, hence all three are equivalent *)
    assert (Hxw : le x w) by (eapply Htrans; [ exact Hf2 | exact Hpw ]).
    assert (Hwe : eqv le w x) by (split; assumption).
    destruct Hq as [Heq | Hq].
    + subst q. split.
      * eapply Htrans; [ | exact Hf1 ].
        apply (Hmono p (or_introl eq_refl)). exact Hxw.
      * eapply Htrans; [ exact Hf2 | ].
        apply (Hmono p (or_introl eq_refl)). exact Hwx.
    + apply IH.
      * intros r Hr; apply Hmono; right; exact Hr.
      * intros r Hr; apply Hred; right; exact Hr.
      * exact Hwe.
      * exact Hq.
Qed.

(** Conversely, if each propagator is a fixpoint then so is the composition. *)
Lemma comp_list_fix {A} (le : A -> A -> Prop) (qs : list (A -> A)) :
  preorder le ->
  (forall p, In p qs -> monotone le p) ->
  forall x, (forall p, In p qs -> eqv le (p x) x) -> eqv le (comp_list qs x) x.
Proof.
  intros [Hrefl Htrans] Hmono x Hst.
  induction qs as [ | p qs IH ]; simpl.
  - split; apply Hrefl.
  - eapply eqv_trans; [ exact Htrans | | apply Hst; left; reflexivity ].
    apply (eqv_mono le p).
    + apply Hmono; left; reflexivity.
    + apply IH.
      * intros r Hr; apply Hmono; right; exact Hr.
      * intros r Hr; apply Hst; right; exact Hr.
Qed.

Section ChaoticIteration.

  Context {A : Type}.
  Variable le : A -> A -> Prop.
  Hypothesis CL : complete_lattice le.

  Variable ps : list (A -> A).
  Hypothesis Hmono : forall p, In p ps -> monotone le p.
  Hypothesis Hred  : forall p, In p ps -> reductive le p.

  Variable d : A.

  Let Hrefl : forall x, le x x := proj1 (proj1 CL).
  Let Htrans : forall x y z, le x y -> le y z -> le x z := proj2 (proj1 CL).

  (** An execution: [x] is reachable from [d] by applying the propagators in
      any order whatsoever. *)
  Inductive reach : A -> Prop :=
  | reach_init : reach d
  | reach_step : forall x p, reach x -> In p ps -> reach (p x).

  (** The execution has converged. *)
  Definition stable (x : A) : Prop := forall p, In p ps -> eqv le (p x) x.

  (** [g] is the greatest common fixpoint of all propagators below [d]. *)
  Definition gcfp (g : A) : Prop :=
    le g d /\ stable g /\ (forall y, le y d -> stable y -> le y g).

  (** *** Existence, by Tarski's argument. *)
  Lemma gcfp_exists : exists g, gcfp g.
  Proof.
    destruct (proj2 CL (fun y => le y d /\ forall p, In p ps -> le y (p y)))
      as [g [Hub Hlub]].
    exists g.
    assert (Hgd : le g d).
    { apply Hlub. intros y [Hy _]; exact Hy. }
    assert (Hst : stable g).
    { intros p Hp. split.
      - apply Hred; exact Hp.
      - (* g <= p g, because p g is an upper bound of the post-fixpoints *)
        apply Hlub. intros y [Hyd Hyp].
        eapply Htrans; [ apply Hyp; exact Hp | ].
        apply Hmono; [ exact Hp | ]. apply Hub. split; assumption. }
    split; [ exact Hgd | ]. split; [ exact Hst | ].
    intros y Hyd Hyst. apply Hub. split; [ exact Hyd | ].
    intros p Hp. apply (proj2 (Hyst p Hp)).
  Qed.

  Lemma reach_below : forall x, reach x -> le x d.
  Proof.
    intros x H; induction H as [ | x p H IH Hp ].
    - apply Hrefl.
    - eapply Htrans; [ apply Hred; exact Hp | exact IH ].
  Qed.

  Lemma reach_above_gcfp : forall g, gcfp g -> forall x, reach x -> le g x.
  Proof.
    intros g [Hgd [Hgst _]] x H; induction H as [ | x p H IH Hp ].
    - exact Hgd.
    - eapply Htrans; [ apply (proj2 (Hgst p Hp)) | ].
      apply Hmono; [ exact Hp | exact IH ].
  Qed.

  (** *** Claim 7: every converged execution computes the same value. *)
  Theorem claim7 : forall g, gcfp g -> forall x, reach x -> stable x -> eqv le x g.
  Proof.
    intros g Hg x Hreach Hstable. split.
    - destruct Hg as [_ [_ Hgreatest]].
      apply Hgreatest; [ apply reach_below; exact Hreach | exact Hstable ].
    - apply reach_above_gcfp; assumption.
  Qed.

  Corollary claim7_order_independent : forall x1 x2,
    reach x1 -> stable x1 -> reach x2 -> stable x2 -> eqv le x1 x2.
  Proof.
    intros x1 x2 H1 S1 H2 S2.
    destruct gcfp_exists as [g Hg].
    eapply eqv_trans; [ exact Htrans | apply (claim7 g Hg x1 H1 S1) | ].
    apply eqv_sym. apply (claim7 g Hg x2 H2 S2).
  Qed.

  (** *** The common value is [prop(d,C) = gfp_d ([[c_1]] o ... o [[c_n]])]. *)
  Definition gfp_below (f : A -> A) (m : A) : Prop :=
    le m d /\ eqv le (f m) m /\ (forall y, le y d -> eqv le (f y) y -> le y m).

  Theorem claim7_gfp : forall g, gcfp g -> gfp_below (comp_list ps) g.
  Proof.
    intros g [Hgd [Hgst Hgreatest]].
    split; [ exact Hgd | ]. split.
    - apply comp_list_fix; [ apply (proj1 CL) | exact Hmono | exact Hgst ].
    - intros y Hyd Hyfix. apply Hgreatest; [ exact Hyd | ].
      intros p Hp.
      apply (comp_list_stable le ps (proj1 CL) Hmono Hred y Hyfix p Hp).
  Qed.

  Corollary claim7_gfp_unique : forall m1 m2,
    gfp_below (comp_list ps) m1 -> gfp_below (comp_list ps) m2 -> eqv le m1 m2.
  Proof.
    intros m1 m2 [H1 [H2 H2']] [H3 [H4 H4']]. split.
    - apply H4'; assumption.
    - apply H2'; assumption.
  Qed.

End ChaoticIteration.
