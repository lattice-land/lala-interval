(** * Claim 2

    Paper claim:

    "The structure D = (X -> P(Z))/~x , <=  is a complete lattice where the
     order is defined pointwise with care for the bottom equivalence class
     (d <= d' = isbot_x(d) \/ forall x in X, d(x) subseteq d'(x)) [2]."

    We model the quotient by the equivalence [~x] by working with the
    equivalence [eqv dle] induced by the order, and we *prove* that it is
    exactly [~x] ([eqv_dle_dsim] below).  This is the standard way of handling a
    quotient without a quotient type: [D] is a complete lattice in the ordinary
    (antisymmetric) sense as soon as [dle] is a preorder whose induced
    equivalence is [~x] and which admits all least upper bounds. *)

From Stdlib Require Import ZArith List Classical.
From Paper Require Import claim1.

Open Scope Z_scope.

(** ** Generic lattice-theoretic notions *)

Section LatticeDefs.
  Context {A : Type}.
  Variable le : A -> A -> Prop.

  Definition is_ub (S : A -> Prop) (u : A) : Prop := forall x, S x -> le x u.
  Definition is_lb (S : A -> Prop) (l : A) : Prop := forall x, S x -> le l x.

  Definition is_lub (S : A -> Prop) (u : A) : Prop :=
    is_ub S u /\ forall y, is_ub S y -> le u y.
  Definition is_glb (S : A -> Prop) (l : A) : Prop :=
    is_lb S l /\ forall y, is_lb S y -> le y l.

  Definition preorder : Prop :=
    (forall x, le x x) /\ (forall x y z, le x y -> le y z -> le x z).

  (** A complete lattice, up to the equivalence [eqv le].  Least upper bounds
      are unique up to [eqv le], hence this is literally a complete lattice on
      the quotient by [eqv le]. *)
  Definition complete_lattice : Prop :=
    preorder /\ forall S, exists u, is_lub S u.

  (** Binary joins and meets, used for the (non complete) lattices. *)
  Definition is_join (x y j : A) : Prop :=
    is_lub (fun z => z = x \/ z = y) j.
  Definition is_meet (x y m : A) : Prop :=
    is_glb (fun z => z = x \/ z = y) m.

  Definition lattice (join meet : A -> A -> A) : Prop :=
    preorder /\ (forall x y, is_join x y (join x y))
             /\ (forall x y, is_meet x y (meet x y)).

End LatticeDefs.

Arguments is_ub {A} le S u.
Arguments is_lb {A} le S l.
Arguments is_lub {A} le S u.
Arguments is_glb {A} le S l.
Arguments preorder {A} le.
Arguments complete_lattice {A} le.
Arguments is_join {A} le x y j.
Arguments is_meet {A} le x y m.
Arguments lattice {A} le join meet.

(** Least upper bounds are unique up to the induced equivalence. *)
Lemma is_lub_unique {A} (le : A -> A -> Prop) (S : A -> Prop) u u' :
  is_lub le S u -> is_lub le S u' -> eqv le u u'.
Proof.
  intros [H1 H2] [H3 H4]; split; [ apply H2 | apply H4 ]; assumption.
Qed.

(** In a complete lattice all greatest lower bounds exist as well; we prove it
    once and for all since the paper's lattices are used through both. *)
Lemma complete_lattice_glb {A} (le : A -> A -> Prop) :
  complete_lattice le -> forall S, exists l, is_glb le S l.
Proof.
  intros [[Hrefl Htrans] Hsup] S.
  destruct (Hsup (fun x => is_lb le S x)) as [u [Hub Hlub]].
  exists u. split.
  - intros x Hx. apply Hlub. intros y Hy. apply Hy, Hx.
  - intros y Hy. apply Hub. exact Hy.
Qed.

(** ** The Cartesian abstraction [D] *)

Section CartesianDomain.

  Variable V : Type.

  (** [CartD] is [X -> P(Z)]: a domain function. *)
  Definition CartD : Type := V -> Z -> Prop.

  Definition isbotx (d : CartD) : Prop := exists x, forall v, ~ d x v.

  Definition dle (d d' : CartD) : Prop :=
    isbotx d \/ (forall x v, d x v -> d' x v).

  (** The equivalence [~x] of the paper. *)
  Definition dsim (d d' : CartD) : Prop :=
    (isbotx d /\ isbotx d') \/ (forall x v, d x v <-> d' x v).

  Lemma dle_refl : forall d, dle d d.
  Proof. intros d; right; intros x v H; exact H. Qed.

  Lemma dle_trans : forall d1 d2 d3, dle d1 d2 -> dle d2 d3 -> dle d1 d3.
  Proof.
    intros d1 d2 d3 [H1 | H1] [H2 | H2].
    - left; exact H1.
    - left; exact H1.
    - (* d2 is bottom, and d1 is included in d2, hence d1 is bottom too *)
      left. destruct H2 as [x0 Hx0]. exists x0. intros v Hv. apply (Hx0 v). apply H1, Hv.
    - right; intros x v Hv; apply H2, H1, Hv.
  Qed.

  Lemma dle_preorder : preorder dle.
  Proof. split; [ apply dle_refl | apply dle_trans ]. Qed.

  (** The equivalence induced by the order is exactly [~x], which justifies
      taking the quotient. *)
  Lemma eqv_dle_dsim : forall d d', eqv dle d d' <-> dsim d d'.
  Proof.
    intros d d'; split.
    - intros [[H1 | H1] [H2 | H2]].
      + left; split; assumption.
      + left; split; [ exact H1 | ].
        destruct H1 as [x0 Hx0]. exists x0. intros v Hv. apply (Hx0 v). apply H2, Hv.
      + left; split; [ | exact H2 ].
        destruct H2 as [x0 Hx0]. exists x0. intros v Hv. apply (Hx0 v). apply H1, Hv.
      + right; intros x v; split; [ apply H1 | apply H2 ].
    - intros [[H1 H2] | H]; split.
      + left; exact H1.
      + left; exact H2.
      + right; intros x v Hv; apply H, Hv.
      + right; intros x v Hv; apply H, Hv.
  Qed.

  (** The least upper bound of an arbitrary family: the pointwise union of the
      non-bottom elements. *)
  Definition dsup (S : CartD -> Prop) : CartD :=
    fun x v => exists d, S d /\ ~ isbotx d /\ d x v.

  Lemma dsup_is_lub : forall S, is_lub dle S (dsup S).
  Proof.
    intros S; split.
    - intros d Hd.
      destruct (classic (isbotx d)) as [Hbot | Hnbot].
      + left; exact Hbot.
      + right; intros x v Hv. exists d; repeat split; assumption.
    - intros y Hy. right. intros x v [d [HSd [Hnbot Hdv]]].
      destruct (Hy d HSd) as [Hbot | Hincl].
      + exfalso; apply Hnbot; exact Hbot.
      + apply Hincl, Hdv.
  Qed.

  (** *** Claim 2 *)
  Theorem claim2 : complete_lattice dle.
  Proof.
    split; [ apply dle_preorder | ].
    intros S; exists (dsup S); apply dsup_is_lub.
  Qed.

  (** For later use: the bottom and top elements of [D]. *)
  Definition dbot : CartD := fun _ _ => False.
  Definition dtop : CartD := fun _ _ => True.

  Lemma dbot_isbot : forall (x : V), isbotx dbot.
  Proof. intros x; exists x; intros v H; exact H. Qed.

  Lemma dbot_least : forall d, dle dbot d.
  Proof. intros d; right; intros x v []. Qed.

  Lemma dtop_greatest : forall d, dle d dtop.
  Proof. intros d; right; intros x v _; exact I. Qed.

End CartesianDomain.

Arguments CartD V.
Arguments isbotx {V} d.
Arguments dle {V} d d'.
Arguments dsim {V} d d'.
Arguments dsup {V} S.
Arguments dbot {V} _ _.
Arguments dtop {V} _ _.
Arguments dle_refl {V} d.
Arguments dle_trans {V} d1 d2 d3.
Arguments eqv_dle_dsim {V} d d'.
