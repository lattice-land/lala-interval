(** * Claim 1

    Paper claim:

    "Note that because each constraint removes all unsatisfiable assignments, we
     reach the fixpoint after one iteration, that is, the composition
     [[c1]] o ... o [[cn]] is itself a closure operator [1]."

    This file also sets up the vocabulary that is shared by all the later
    claims: generic order-theoretic notions (monotone / reductive / extensive /
    idempotent / closure operator), the syntax of constraints, their relational
    semantics [rel], the concrete domain [P(Asn)] and the concrete propagators
    [csem].
*)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(** ** Generic order-theoretic notions

    Everything below is stated for a bare relation [le].  We never need
    antisymmetry for these notions, so we systematically work up to the
    equivalence [eqv] induced by [le].  This is what lets us model the
    quotients used in the paper ([D] and [I] are quotients of function spaces)
    without any extensionality or quotient axiom. *)

Section OrderDefs.
  Context {A : Type}.
  Variable le : A -> A -> Prop.

  Definition eqv (x y : A) : Prop := le x y /\ le y x.

  Definition monotone (f : A -> A) : Prop :=
    forall x y, le x y -> le (f x) (f y).

  Definition reductive (f : A -> A) : Prop :=
    forall x, le (f x) x.

  Definition extensive (f : A -> A) : Prop :=
    forall x, le x (f x).

  Definition idempotent (f : A -> A) : Prop :=
    forall x, eqv (f (f x)) (f x).

  (** A closure operator, in the sense used in the paper (constraint
      propagation is *reductive*: it removes assignments). *)
  Definition closure_op (f : A -> A) : Prop :=
    monotone f /\ reductive f /\ idempotent f.

  (** Pointwise order on functions, written [p <= p'] in the paper. *)
  Definition ple (f g : A -> A) : Prop := forall x, le (f x) (g x).

End OrderDefs.

Arguments eqv {A} le x y.
Arguments monotone {A} le f.
Arguments reductive {A} le f.
Arguments extensive {A} le f.
Arguments idempotent {A} le f.
Arguments closure_op {A} le f.
Arguments ple {A} le f g.

Lemma eqv_refl {A} (le : A -> A -> Prop) :
  (forall x, le x x) -> forall x, eqv le x x.
Proof. intros H x; split; apply H. Qed.

Lemma eqv_sym {A} (le : A -> A -> Prop) x y : eqv le x y -> eqv le y x.
Proof. intros [H1 H2]; split; assumption. Qed.

Lemma eqv_trans {A} (le : A -> A -> Prop) :
  (forall x y z, le x y -> le y z -> le x z) ->
  forall x y z, eqv le x y -> eqv le y z -> eqv le x z.
Proof.
  intros Ht x y z [H1 H2] [H3 H4]; split; eapply Ht; eassumption.
Qed.

(** ** Syntax of constraints *)

(** The seven operators of [OP]. *)
Inductive Op : Set :=
  | OAdd | OSub | OMul | OFdiv | OCdiv | OTdiv | OEdiv.

(** Ceiling division: [ceil(y/z) = -floor(-y/z)]. *)
Definition cdivZ (y z : Z) : Z := - ((- y) / z).

(** Euclidean division: floor when [z > 0], ceiling when [z < 0]. *)
Definition edivZ (y z : Z) : Z := if Z.ltb 0 z then y / z else cdivZ y z.

(** Coq's [Z.div] is the floor division and [Z.quot] the truncated one. *)
Definition opdenot (o : Op) (b c : Z) : Z :=
  match o with
  | OAdd  => b + c
  | OSub  => b - c
  | OMul  => b * c
  | OFdiv => b / c
  | OCdiv => cdivZ b c
  | OTdiv => Z.quot b c
  | OEdiv => edivZ b c
  end.

(** The three total operators; the four divisions require [z <> 0]. *)
Definition op_total (o : Op) : bool :=
  match o with OAdd | OSub | OMul => true | _ => false end.

(** A constraint [x = y (op) z] over a set of variables [V]. *)
Record Constr (V : Type) : Type := mkConstr {
  cx : V ;
  cy : V ;
  cz : V ;
  cop : Op
}.

Arguments mkConstr {V} cx cy cz cop.
Arguments cx {V} c.
Arguments cy {V} c.
Arguments cz {V} c.
Arguments cop {V} c.

(** ** The concrete domain *)

Section Concrete.

  (** [V] plays the role of the finite set of variables [X]. *)
  Variable V : Type.

  Definition Asn : Type := V -> Z.

  (** Sets of assignments, i.e. the carrier of the concrete domain. *)
  Definition PAsn : Type := Asn -> Prop.

  Definition Incl (P Q : PAsn) : Prop := forall a, P a -> Q a.

  (** Set equality, i.e. the equivalence induced by [Incl]. *)
  Definition SEq (P Q : PAsn) : Prop := eqv Incl P Q.

  Lemma Incl_refl : forall P, Incl P P.
  Proof. intros P a H; exact H. Qed.

  Lemma Incl_trans : forall P Q R, Incl P Q -> Incl Q R -> Incl P R.
  Proof. intros P Q R H1 H2 a Ha; apply H2, H1, Ha. Qed.

  (** [rel c] is the set of solutions of the constraint [c]. *)
  Definition rel (c : Constr V) (a : Asn) : Prop :=
    (op_total (cop c) = true \/ a (cz c) <> 0)
    /\ a (cx c) = opdenot (cop c) (a (cy c)) (a (cz c)).

  (** The concrete propagator of [c]. *)
  Definition csem (c : Constr V) (P : PAsn) : PAsn :=
    fun a => P a /\ rel c a.

  (** [csem_list [c1;...;cn]] is [ [[c1]] o ... o [[cn]] ]. *)
  Fixpoint csem_list (cs : list (Constr V)) (P : PAsn) : PAsn :=
    match cs with
    | []       => P
    | c :: cs' => csem c (csem_list cs' P)
    end.

  (** *** Each individual concrete propagator is a closure operator. *)

  Lemma csem_monotone : forall c, monotone Incl (csem c).
  Proof. intros c P Q H a [HP Hr]; split; [ apply H | ]; assumption. Qed.

  Lemma csem_reductive : forall c, reductive Incl (csem c).
  Proof. intros c P a [HP _]; exact HP. Qed.

  Lemma csem_idempotent : forall c, idempotent Incl (csem c).
  Proof.
    intros c P; split.
    - intros a [[HP Hr] _]; split; assumption.
    - intros a [HP Hr]; split; [ split | ]; assumption.
  Qed.

  Lemma csem_closure : forall c, closure_op Incl (csem c).
  Proof.
    intros c; split; [ apply csem_monotone | ].
    split; [ apply csem_reductive | apply csem_idempotent ].
  Qed.

  (** *** Claim 1: the composition is again a closure operator. *)

  Lemma csem_list_monotone : forall cs, monotone Incl (csem_list cs).
  Proof.
    induction cs as [ | c cs IH ]; simpl.
    - intros P Q H; exact H.
    - intros P Q H. apply csem_monotone. apply IH. exact H.
  Qed.

  Lemma csem_list_reductive : forall cs, reductive Incl (csem_list cs).
  Proof.
    induction cs as [ | c cs IH ]; simpl.
    - intros P; apply Incl_refl.
    - intros P. eapply Incl_trans.
      + apply csem_reductive.
      + apply IH.
  Qed.

  (** The key observation of the claim: since each propagator removes *all* the
      assignments violating its constraint, the whole composition is simply the
      intersection with the solutions of every constraint.  [allrel cs] is the
      set of assignments satisfying every constraint of [cs]. *)
  Definition allrel (cs : list (Constr V)) (a : Asn) : Prop :=
    forall c, In c cs -> rel c a.

  Lemma csem_list_charac : forall cs P a,
    csem_list cs P a <-> (P a /\ allrel cs a).
  Proof.
    induction cs as [ | c cs IH ]; simpl; intros P a; split.
    - intros H; split; [ exact H | intros c []].
    - intros [H _]; exact H.
    - intros [H1 H2]. apply IH in H1. destruct H1 as [HP Hall].
      split; [ exact HP | ].
      intros c' [Heq | Hin]; [ subst c'; exact H2 | apply Hall; exact Hin ].
    - intros [HP Hall]. split.
      + apply IH. split; [ exact HP | ].
        intros c' Hin; apply Hall; right; exact Hin.
      + apply Hall; left; reflexivity.
  Qed.

  Theorem claim1 : forall cs, closure_op Incl (csem_list cs).
  Proof.
    intros cs. split; [ apply csem_list_monotone | ].
    split; [ apply csem_list_reductive | ]. intros P. split.
    - (* idempotent, first inclusion *)
      intros a Ha. apply csem_list_charac in Ha. destruct Ha as [Ha _].
      exact Ha.
    - (* idempotent, second inclusion *)
      intros a Ha. apply csem_list_charac in Ha. destruct Ha as [HP Hall].
      apply csem_list_charac. split; [ | exact Hall ].
      apply csem_list_charac. split; [ exact HP | exact Hall ].
  Qed.

End Concrete.

Arguments Asn V.
Arguments PAsn V.
Arguments Incl {V} P Q.
Arguments SEq {V} P Q.
Arguments rel {V} c a.
Arguments csem {V} c P.
Arguments csem_list {V} cs P.
Arguments allrel {V} cs a.
Arguments csem_list_charac {V} cs P a.
Arguments Incl_refl {V} P.
Arguments Incl_trans {V} P Q R.
Arguments csem_monotone {V} c.
Arguments csem_reductive {V} c.
Arguments csem_idempotent {V} c.
Arguments csem_closure {V} c.
