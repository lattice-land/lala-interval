(** * Claim 10

    Paper claim:

      alpha_i(S) = [inf S, sup S]      gamma_i([l,u]) = { v in Z | l <= v <= u }

    "The pair <alpha_i, gamma_i> is a Galois connection [10]."

    [inf] and [sup] are taken in [Zinf], with [inf {} = +oo] and [sup {} = -oo]
    as recalled in the paper.  They exist by claim 9 and are unique because
    [zle] is antisymmetric; we turn them into functions with the (standard)
    definite description principle of the standard library. *)

From Stdlib Require Import ZArith List Lia Classical Description.
From Paper Require Import claim1 claim2 claim3 claim8 claim9.

Open Scope Z_scope.

(** ** [inf] and [sup] as functions *)

Lemma zinf_glb_uex : forall T : Zinf -> Prop, exists ! g, is_glb zle T g.
Proof.
  intros T. destruct (zinf_glb_exists T) as [g Hg].
  exists g; split; [ exact Hg | ].
  intros g' Hg'. apply zle_antisym.
  - apply (proj2 Hg'). apply (proj1 Hg).
  - apply (proj2 Hg). apply (proj1 Hg').
Qed.

Lemma zinf_lub_uex : forall T : Zinf -> Prop, exists ! u, is_lub zle T u.
Proof.
  intros T. destruct (zinf_lub_exists T) as [u Hu].
  exists u; split; [ exact Hu | ].
  intros u' Hu'. apply zle_antisym.
  - apply (proj2 Hu). apply (proj1 Hu').
  - apply (proj2 Hu'). apply (proj1 Hu).
Qed.

Definition zglb (T : Zinf -> Prop) : Zinf :=
  proj1_sig (constructive_definite_description _ (zinf_glb_uex T)).

Definition zlub (T : Zinf -> Prop) : Zinf :=
  proj1_sig (constructive_definite_description _ (zinf_lub_uex T)).

Lemma zglb_spec : forall T, is_glb zle T (zglb T).
Proof. intros T. apply (proj2_sig (constructive_definite_description _ (zinf_glb_uex T))). Qed.

Lemma zlub_spec : forall T, is_lub zle T (zlub T).
Proof. intros T. apply (proj2_sig (constructive_definite_description _ (zinf_lub_uex T))). Qed.

Lemma zglb_lb : forall T t, T t -> zle (zglb T) t.
Proof. intros T t Ht. apply (proj1 (zglb_spec T) t Ht). Qed.

Lemma zglb_greatest : forall T w, (forall t, T t -> zle w t) -> zle w (zglb T).
Proof. intros T w H. apply (proj2 (zglb_spec T) w H). Qed.

Lemma zlub_ub : forall T t, T t -> zle t (zlub T).
Proof. intros T t Ht. apply (proj1 (zlub_spec T) t Ht). Qed.

Lemma zlub_least : forall T w, (forall t, T t -> zle t w) -> zle (zlub T) w.
Proof. intros T w H. apply (proj2 (zlub_spec T) w H). Qed.

(** The paper's conventions [inf {} = +oo] and [sup {} = -oo]. *)
Lemma zglb_empty : forall T, (forall t, ~ T t) -> zglb T = PosInf.
Proof.
  intros T H. apply zle_PosInf_inv. apply zglb_greatest.
  intros t Ht. destruct (H t Ht).
Qed.

Lemma zlub_empty : forall T, (forall t, ~ T t) -> zlub T = NegInf.
Proof.
  intros T H. apply zle_NegInf_inv. apply zlub_least.
  intros t Ht. destruct (H t Ht).
Qed.

(** ** The interval abstraction of a set of integers *)

Definition Zincl (S S' : Z -> Prop) : Prop := forall v, S v -> S' v.

Lemma Zincl_refl : forall S, Zincl S S.
Proof. intros S v H; exact H. Qed.

Lemma Zincl_trans : forall S1 S2 S3, Zincl S1 S2 -> Zincl S2 S3 -> Zincl S1 S3.
Proof. intros S1 S2 S3 H1 H2 v H; apply H2, H1, H. Qed.

Lemma Zincl_preorder : preorder Zincl.
Proof. split; [ apply Zincl_refl | apply Zincl_trans ]. Qed.

(** The image of [S] inside [Zinf]. *)
Definition zembed (S : Z -> Prop) : Zinf -> Prop :=
  fun x => exists v, S v /\ x = Fin v.

Definition alphai (S : Z -> Prop) : Itv :=
  mkI (zglb (zembed S)) (zlub (zembed S)).

Definition gammai (i : Itv) : Z -> Prop :=
  fun v => zle (ilo i) (Fin v) /\ zle (Fin v) (ihi i).

Lemma zembed_mem : forall S v, S v -> zembed S (Fin v).
Proof. intros S v H. exists v; split; [ exact H | reflexivity ]. Qed.

Lemma alphai_lo : forall S v, S v -> zle (ilo (alphai S)) (Fin v).
Proof. intros S v H. apply zglb_lb. apply zembed_mem; exact H. Qed.

Lemma alphai_hi : forall S v, S v -> zle (Fin v) (ihi (alphai S)).
Proof. intros S v H. apply zlub_ub. apply zembed_mem; exact H. Qed.

(** *** Claim 10 *)
Theorem claim10 : galois Zincl iqle alphai gammai.
Proof.
  intros S i; split.
  - (* alpha_i(S) [= i   ->   S subseteq gamma_i(i) *)
    intros [Hb | [H1 H2]] v Hv.
    + (* the abstraction cannot be bottom when S is inhabited *)
      exfalso.
      assert (Hlo : zle (ilo (alphai S)) (Fin v)) by (apply alphai_lo; exact Hv).
      assert (Hhi : zle (Fin v) (ihi (alphai S))) by (apply alphai_hi; exact Hv).
      destruct Hb as [Hb | [Hb | Hb]].
      * apply Hb. eapply zle_trans; eassumption.
      * rewrite Hb in Hlo. simpl in Hlo. exact Hlo.
      * rewrite Hb in Hhi. simpl in Hhi. exact Hhi.
    + split.
      * eapply zle_trans; [ exact H1 | apply alphai_lo; exact Hv ].
      * eapply zle_trans; [ apply alphai_hi; exact Hv | exact H2 ].
  - (* S subseteq gamma_i(i)   ->   alpha_i(S) [= i *)
    intros H. right. split.
    + apply zglb_greatest. intros t [v [Hv Heq]]. subst t. apply (H v Hv).
    + apply zlub_least. intros t [v [Hv Heq]]. subst t. apply (H v Hv).
Qed.

Lemma alphai_mono : hmonotone Zincl iqle alphai.
Proof.
  apply (galois_mono_alpha Zincl iqle alphai gammai
           Zincl_preorder iqle_preorder claim10).
Qed.

Lemma gammai_mono : hmonotone iqle Zincl gammai.
Proof.
  apply (galois_mono_gamma Zincl iqle alphai gammai
           Zincl_preorder iqle_preorder claim10).
Qed.

(** [gamma_i] of a bottom interval is empty, and conversely. *)
Lemma gammai_ibot : forall i, ibot i -> forall v, ~ gammai i v.
Proof.
  intros i Hb v [H1 H2].
  destruct Hb as [Hb | [Hb | Hb]].
  - apply Hb. eapply zle_trans; eassumption.
  - rewrite Hb in H1; simpl in H1; exact H1.
  - rewrite Hb in H2; simpl in H2; exact H2.
Qed.

Lemma gammai_nonempty : forall i, ~ ibot i -> exists v, gammai i v.
Proof.
  intros [l u] Hb. unfold ibot in Hb; simpl in Hb.
  destruct (zle_dec l u) as [Hlu | Hlu]; [ | exfalso; apply Hb; left; exact Hlu ].
  destruct l as [ | a | ].
  - destruct u as [ | b | ].
    + exfalso; apply Hb; right; right; reflexivity.
    + exists b. split; simpl; [ exact I | lia ].
    + exists 0. split; simpl; [ exact I | exact I ].
  - exists a. split; simpl; [ lia | exact Hlu ].
  - exfalso; apply Hb; right; left; reflexivity.
Qed.
