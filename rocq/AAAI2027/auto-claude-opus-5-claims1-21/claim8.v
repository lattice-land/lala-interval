(** * Claim 8

    Paper claim (Section "Interval Abstract Domain"):

      Zinf = Z u {-oo, +oo},  I = Zinf x Zinf,
      [a,b] <= [c,d]  =  a >= c /\ b <= d
      [a,b] \/ [c,d]  =  [min{a,c}, max{b,d}]
      [a,b] /\ [c,d]  =  [max{a,c}, min{b,d}]

    "The structure <I, <=, \/, /\> is a lattice [8]."

    Note that [I] contains *all* pairs, including the "empty" intervals
    [ [a,b] ] with [a > b]; the quotient identifying them is the subject of
    claim 9. *)

From Stdlib Require Import ZArith List Lia.
From Paper Require Import claim1 claim2.

Open Scope Z_scope.

(** ** The complete order [Zinf] *)

Inductive Zinf : Set := NegInf | Fin (n : Z) | PosInf.

Definition zle (x y : Zinf) : Prop :=
  match x with
  | NegInf => True
  | PosInf => match y with PosInf => True | _ => False end
  | Fin a  => match y with NegInf => False | PosInf => True | Fin b => a <= b end
  end.

Definition zlt (x y : Zinf) : Prop := ~ zle y x.

Lemma zle_dec : forall x y, {zle x y} + {~ zle x y}.
Proof.
  intros [ | a | ] [ | b | ]; simpl;
    solve [ left; exact I | right; exact (fun H => H) | apply Z_le_dec ].
Qed.

Lemma zle_refl : forall x, zle x x.
Proof. intros [ | a | ]; simpl; auto with zarith. Qed.

Lemma zle_trans : forall x y z, zle x y -> zle y z -> zle x z.
Proof.
  intros [ | a | ] [ | b | ] [ | c | ]; simpl; intros; try tauto; lia.
Qed.

Lemma zle_antisym : forall x y, zle x y -> zle y x -> x = y.
Proof.
  intros [ | a | ] [ | b | ]; simpl; intros H1 H2; try tauto.
  f_equal; lia.
Qed.

Lemma zle_total : forall x y, zle x y \/ zle y x.
Proof. intros [ | a | ] [ | b | ]; simpl; try tauto; lia. Qed.

Lemma zle_preorder : preorder zle.
Proof. split; [ apply zle_refl | apply zle_trans ]. Qed.

Lemma zle_NegInf : forall x, zle NegInf x.
Proof. intros [ | a | ]; simpl; auto. Qed.

Lemma zle_PosInf : forall x, zle x PosInf.
Proof. intros [ | a | ]; simpl; auto. Qed.

Lemma zle_NegInf_inv : forall x, zle x NegInf -> x = NegInf.
Proof. intros [ | a | ]; simpl; intros H; try reflexivity; tauto. Qed.

Lemma zle_PosInf_inv : forall x, zle PosInf x -> x = PosInf.
Proof. intros [ | a | ]; simpl; intros H; try reflexivity; tauto. Qed.

(** Binary minimum and maximum on [Zinf]. *)

Definition zmin (x y : Zinf) : Zinf :=
  match x with
  | NegInf => NegInf
  | PosInf => y
  | Fin a  => match y with
              | NegInf => NegInf
              | PosInf => Fin a
              | Fin b  => Fin (Z.min a b)
              end
  end.

Definition zmax (x y : Zinf) : Zinf :=
  match x with
  | PosInf => PosInf
  | NegInf => y
  | Fin a  => match y with
              | PosInf => PosInf
              | NegInf => Fin a
              | Fin b  => Fin (Z.max a b)
              end
  end.

Lemma zmin_l : forall x y, zle (zmin x y) x.
Proof. intros [ | a | ] [ | b | ]; simpl; auto; lia. Qed.

Lemma zmin_r : forall x y, zle (zmin x y) y.
Proof. intros [ | a | ] [ | b | ]; simpl; auto; lia. Qed.

Lemma zmin_glb : forall x y w, zle w x -> zle w y -> zle w (zmin x y).
Proof.
  intros [ | a | ] [ | b | ] [ | c | ]; simpl; intros; try tauto; lia.
Qed.

Lemma zmax_l : forall x y, zle x (zmax x y).
Proof. intros [ | a | ] [ | b | ]; simpl; auto; lia. Qed.

Lemma zmax_r : forall x y, zle y (zmax x y).
Proof. intros [ | a | ] [ | b | ]; simpl; auto; lia. Qed.

Lemma zmax_lub : forall x y w, zle x w -> zle y w -> zle (zmax x y) w.
Proof.
  intros [ | a | ] [ | b | ] [ | c | ]; simpl; intros; try tauto; lia.
Qed.

(** ** Intervals *)

Record Itv : Set := mkI { ilo : Zinf ; ihi : Zinf }.

Definition ile (i j : Itv) : Prop := zle (ilo j) (ilo i) /\ zle (ihi i) (ihi j).

Definition ijoin (i j : Itv) : Itv :=
  mkI (zmin (ilo i) (ilo j)) (zmax (ihi i) (ihi j)).

Definition imeet (i j : Itv) : Itv :=
  mkI (zmax (ilo i) (ilo j)) (zmin (ihi i) (ihi j)).

Lemma ile_refl : forall i, ile i i.
Proof. intros i; split; apply zle_refl. Qed.

Lemma ile_trans : forall i j k, ile i j -> ile j k -> ile i k.
Proof.
  intros i j k [H1 H2] [H3 H4]; split; eapply zle_trans; eassumption.
Qed.

Lemma ile_preorder : preorder ile.
Proof. split; [ apply ile_refl | apply ile_trans ]. Qed.

Lemma ile_antisym : forall i j, ile i j -> ile j i -> i = j.
Proof.
  intros [a b] [c d] [H1 H2] [H3 H4]; simpl in *.
  f_equal; apply zle_antisym; assumption.
Qed.

(** *** Claim 8 *)
Theorem claim8 : lattice ile ijoin imeet.
Proof.
  split; [ apply ile_preorder | ]. split.
  - (* join *)
    intros i j. split.
    + intros k [Hk | Hk]; subst k; split; simpl.
      * apply zmin_l.
      * apply zmax_l.
      * apply zmin_r.
      * apply zmax_r.
    + intros u Hu.
      destruct (Hu i (or_introl eq_refl)) as [Hu1 Hu2].
      destruct (Hu j (or_intror eq_refl)) as [Hu3 Hu4].
      split; simpl.
      * apply zmin_glb; assumption.
      * apply zmax_lub; assumption.
  - (* meet *)
    intros i j. split.
    + intros k [Hk | Hk]; subst k; split; simpl.
      * apply zmax_l.
      * apply zmin_l.
      * apply zmax_r.
      * apply zmin_r.
    + intros u Hu.
      destruct (Hu i (or_introl eq_refl)) as [Hu1 Hu2].
      destruct (Hu j (or_intror eq_refl)) as [Hu3 Hu4].
      split; simpl.
      * apply zmax_lub; assumption.
      * apply zmin_glb; assumption.
Qed.
