(** * Claim 4

    Paper claim (Example):

      [[x = y . z]]_x' d = d[x |-> X, y |-> Y, z |-> Z]
        X = { a in d(x) | exists b in d(y), exists c in d(z), a = b . c }
        Y = { b in d(y) | exists a in d(x), exists c in d(z), a = b . c }
        Z = { c in d(z) | exists a in d(x), exists b in d(y), a = b . c }

    "Autoformalization is a powerful tool to show both are equivalent [4]."

    i.e. [[x = y.z]]_x' = [[x = y.z]]_x = alpha_x o [[x = y.z]] o gamma_x.

    From this claim on we work with the set of variables X = {x, y, z}, which
    is the scope of the ternary constraints of the paper.  The three variables
    are pairwise distinct, as required for [d[x |-> X, y |-> Y, z |-> Z]] to be
    well defined. *)

From Stdlib Require Import ZArith List.
From Paper Require Import claim1 claim2 claim3.

Open Scope Z_scope.

(** ** The set of variables X = {x, y, z} *)

Inductive Var3 : Set := Vx | Vy | Vz.

Lemma Var3_eq_dec : forall a b : Var3, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition asn3 (vx vy vz : Z) : Asn Var3 :=
  fun w => match w with Vx => vx | Vy => vy | Vz => vz end.

(** [mk3 X Y Z] is [d[x |-> X, y |-> Y, z |-> Z]]. *)
Definition mk3 (X Y Z : Z -> Prop) : CartD Var3 :=
  fun w => match w with Vx => X | Vy => Y | Vz => Z end.

Lemma gammax3_charac : forall (d : CartD Var3) (a : Asn Var3),
  gammax d a <-> (d Vx (a Vx) /\ d Vy (a Vy) /\ d Vz (a Vz)).
Proof.
  intros d a; split.
  - intros H; split; [ | split ]; apply H.
  - intros [H1 [H2 H3]] w; destruct w; assumption.
Qed.

(** ** The multiplication constraint and the two propagators *)

Definition cmul : Constr Var3 := mkConstr Vx Vy Vz OMul.

Definition dsem_mul' (d : CartD Var3) : CartD Var3 :=
  mk3 (fun a => d Vx a /\ exists b c, d Vy b /\ d Vz c /\ a = b * c)
      (fun b => d Vy b /\ exists a c, d Vx a /\ d Vz c /\ a = b * c)
      (fun c => d Vz c /\ exists a b, d Vx a /\ d Vy b /\ a = b * c).

(** The two propagators agree pointwise, hence a fortiori in [D]. *)
Lemma claim4_pointwise : forall d w v, dsem_mul' d w v <-> dsem cmul d w v.
Proof.
  intros d w v; split.
  - (* [[.]]_x'  is included in  [[.]]_x *)
    intros H. apply dsem_charac.
    destruct w; simpl in H.
    + destruct H as [Hv [b [c [Hb [Hc Heq]]]]].
      exists (asn3 v b c). split; [ apply gammax3_charac; simpl; auto | ].
      split; [ split; [ left; reflexivity | simpl; exact Heq ] | reflexivity ].
    + destruct H as [Hv [a [c [Ha [Hc Heq]]]]].
      exists (asn3 a v c). split; [ apply gammax3_charac; simpl; auto | ].
      split; [ split; [ left; reflexivity | simpl; exact Heq ] | reflexivity ].
    + destruct H as [Hv [a [b [Ha [Hb Heq]]]]].
      exists (asn3 a b v). split; [ apply gammax3_charac; simpl; auto | ].
      split; [ split; [ left; reflexivity | simpl; exact Heq ] | reflexivity ].
  - (* [[.]]_x  is included in  [[.]]_x' *)
    intros H. apply dsem_charac in H.
    destruct H as [a [Hg [[_ Hr] Heq]]]. simpl in Hr.
    apply gammax3_charac in Hg. destruct Hg as [Hx [Hy Hz]].
    destruct w; simpl; subst v.
    + split; [ exact Hx | ]. exists (a Vy), (a Vz). auto.
    + split; [ exact Hy | ]. exists (a Vx), (a Vz). auto.
    + split; [ exact Hz | ]. exists (a Vx), (a Vy). auto.
Qed.

(** *** Claim 4 *)
Theorem claim4 : forall d, eqv dle (dsem_mul' d) (dsem cmul d).
Proof.
  intros d. apply eqv_dle_dsim. right. intros w v. apply claim4_pointwise.
Qed.

(** In particular the two propagators are equal as functions of [D], i.e. they
    are the same element of the function space of the quotient. *)
Corollary claim4_eq : forall d d', dsim d d' ->
  dsim (dsem_mul' d) (dsem cmul d').
Proof.
  intros d d' Hdd'.
  apply eqv_dle_dsim.
  assert (Hsame : eqv dle (dsem cmul d) (dsem cmul d')).
  { apply eqv_dle_dsim in Hdd'. destruct Hdd' as [H1 H2].
    split; unfold dsem; apply alphax_mono; apply csem_monotone; apply gammax_mono; assumption. }
  eapply eqv_trans; [ apply dle_trans | apply claim4 | exact Hsame ].
Qed.
