(** * Claim 11

    Paper claim:

      isbot_I(d) = exists x in X, isbot(d(x))
      d ~_I d'   = (isbot_I(d) /\ isbot_I(d')) \/ d = d'
      I = <(X -> Itilde)/~_I, [=., |_|., |^|.>

    "I is a complete lattice [11]."

    The set of variables [X] is finite, which we model by an exhaustive list
    [Vlist]; this makes [isbot_I] decidable, as needed to define the join
    [ |_|. ] of the paper. *)

From Stdlib Require Import ZArith List Lia Classical Description.
From Paper Require Import claim1 claim2 claim3 claim8 claim9 claim10.

Open Scope Z_scope.

(** ** An explicit least upper bound on [Itilde]

    Claim 9 only states that least upper bounds *exist*.  To lift the interval
    lattice pointwise to domain functions we need it as an actual function,
    which the [inf]/[sup] of claim 10 provide. *)

Definition isup (S : Itv -> Prop) : Itv :=
  mkI (zglb (fun x => exists i, S i /\ ~ ibot i /\ ilo i = x))
      (zlub (fun x => exists i, S i /\ ~ ibot i /\ ihi i = x)).

Lemma isup_is_lub : forall S, is_lub iqle S (isup S).
Proof.
  intros S; split.
  - intros i Hi. destruct (ibot_dec i) as [Hb | Hb]; [ left; exact Hb | ].
    right. split; simpl.
    + apply zglb_lb. exists i; split; [ exact Hi | split; [ exact Hb | reflexivity ]].
    + apply zlub_ub. exists i; split; [ exact Hi | split; [ exact Hb | reflexivity ]].
  - intros y Hy. destruct (ibot_dec (isup S)) as [Hb | Hb]; [ left; exact Hb | ].
    right. split; simpl.
    + apply zglb_greatest. intros t [i [Hi [Hnb Heq]]]. subst t.
      destruct (Hy i Hi) as [Hb' | [H1 H2]]; [ contradiction | exact H1 ].
    + apply zlub_least. intros t [i [Hi [Hnb Heq]]]. subst t.
      destruct (Hy i Hi) as [Hb' | [H1 H2]]; [ contradiction | exact H2 ].
Qed.

(** ** Domain functions *)

Section IntervalDomain.

  Variable V : Type.

  Definition IDom : Type := V -> Itv.

  Definition isbotI (d : IDom) : Prop := exists x, ibot (d x).

  Definition idle (d d' : IDom) : Prop :=
    isbotI d \/ (forall x, iqle (d x) (d' x)).

  (** The equivalence [~_I] of the paper. *)
  Definition idsim (d d' : IDom) : Prop :=
    (isbotI d /\ isbotI d') \/ (forall x, d x = d' x).

  Lemma idle_refl : forall d, idle d d.
  Proof. intros d; right; intros x; apply iqle_refl. Qed.

  Lemma idle_trans : forall d1 d2 d3, idle d1 d2 -> idle d2 d3 -> idle d1 d3.
  Proof.
    intros d1 d2 d3 [H1 | H1] [H2 | H2].
    - left; exact H1.
    - left; exact H1.
    - (* d2 is bottom and d1 is below it, hence d1 is bottom *)
      left. destruct H2 as [x0 Hx0]. exists x0.
      destruct (H1 x0) as [Hb | Hle]; [ exact Hb | apply (ibot_down _ _ Hle Hx0) ].
    - right. intros x. eapply iqle_trans; [ apply H1 | apply H2 ].
  Qed.

  Lemma idle_preorder : preorder idle.
  Proof. split; [ apply idle_refl | apply idle_trans ]. Qed.

  (** The induced equivalence is exactly [~_I]. *)
  Lemma eqv_idle_idsim : forall d d', eqv idle d d' <-> idsim d d'.
  Proof.
    intros d d'; split.
    - intros [[H1 | H1] [H2 | H2]].
      + left; split; assumption.
      + left; split; [ exact H1 | ].
        destruct H1 as [x0 Hx0]. exists x0.
        destruct (H2 x0) as [Hb | Hle]; [ exact Hb | apply (ibot_down _ _ Hle Hx0) ].
      + left; split; [ | exact H2 ].
        destruct H2 as [x0 Hx0]. exists x0.
        destruct (H1 x0) as [Hb | Hle]; [ exact Hb | apply (ibot_down _ _ Hle Hx0) ].
      + destruct (classic (isbotI d)) as [Hb | Hb].
        * left. split; [ exact Hb | ].
          destruct Hb as [x0 Hx0]. exists x0.
          destruct (H2 x0) as [Hb' | Hle]; [ exact Hb' | apply (ibot_down _ _ Hle Hx0) ].
        * right. intros x.
          assert (Heqv : eqv iqle (d x) (d' x)) by (split; [ apply H1 | apply H2 ]).
          destruct (proj1 (eqv_iqle_isim (d x) (d' x)) Heqv) as [[Hb1 _] | Heq];
            [ | exact Heq ].
          exfalso. apply Hb. exists x. exact Hb1.
    - intros [[H1 H2] | H]; split.
      + left; exact H1.
      + left; exact H2.
      + right; intros x; rewrite (H x); apply iqle_refl.
      + right; intros x; rewrite (H x); apply iqle_refl.
  Qed.

  (** The pointwise least upper bound. *)
  Definition idsup (S : IDom -> Prop) : IDom :=
    fun x => isup (fun i => exists d, S d /\ ~ isbotI d /\ d x = i).

  Lemma idsup_is_lub : forall S, is_lub idle S (idsup S).
  Proof.
    intros S; split.
    - intros d Hd. destruct (classic (isbotI d)) as [Hb | Hb]; [ left; exact Hb | ].
      right. intros x.
      apply (proj1 (isup_is_lub (fun i => exists d0, S d0 /\ ~ isbotI d0 /\ d0 x = i))).
      exists d; split; [ exact Hd | split; [ exact Hb | reflexivity ]].
    - intros y Hy. right. intros x.
      apply (proj2 (isup_is_lub (fun i => exists d0, S d0 /\ ~ isbotI d0 /\ d0 x = i))).
      intros i [d [Hd [Hnb Heq]]]. subst i.
      destruct (Hy d Hd) as [Hb | Hle]; [ contradiction | apply Hle ].
  Qed.

  (** *** Claim 11 *)
  Theorem claim11 : complete_lattice idle.
  Proof.
    split; [ apply idle_preorder | ].
    intros S; exists (idsup S); apply idsup_is_lub.
  Qed.

  (** The pointwise meet. *)
  Definition idmeet (d d' : IDom) : IDom := fun x => iqmeet (d x) (d' x).

  Lemma idmeet_is_meet : forall d d', is_meet idle d d' (idmeet d d').
  Proof.
    intros d d'. split.
    - intros e [He | He]; subst e; right; intros x;
        apply (proj1 (iqmeet_is_meet (d x) (d' x))); [ left | right ]; reflexivity.
    - intros u Hu.
      destruct (Hu d (or_introl eq_refl)) as [Hb | H1]; [ left; exact Hb | ].
      destruct (Hu d' (or_intror eq_refl)) as [Hb | H2]; [ left; exact Hb | ].
      right. intros x. apply (proj2 (iqmeet_is_meet (d x) (d' x))).
      intros k [Hk | Hk]; subst k; [ apply H1 | apply H2 ].
  Qed.

  Definition idtop : IDom := fun _ => itop.
  Definition idbot : IDom := fun _ => ibotv.

  Lemma idtop_greatest : forall d, idle d idtop.
  Proof. intros d; right; intros x; apply itop_greatest. Qed.

  Lemma idbot_least : forall (x0 : V) d, idle idbot d.
  Proof. intros x0 d; left; exists x0; apply ibotv_isbot. Qed.

End IntervalDomain.

Arguments isbotI {V} d.
Arguments idle {V} d d'.
Arguments idsim {V} d d'.
Arguments idsup {V} S.
Arguments idmeet {V} d d'.
Arguments idtop {V} _.
Arguments idbot {V} _.
Arguments idle_refl {V} d.
Arguments idle_trans {V} d1 d2 d3.
Arguments idle_preorder {V}.
Arguments eqv_idle_idsim {V} d d'.
Arguments claim11 {V}.

(** ** The join, which requires the finiteness of [X] *)

Lemma ibot_in_list_dec {V : Type} (d : V -> Itv) (l : list V) :
  {exists x, In x l /\ ibot (d x)} + {~ exists x, In x l /\ ibot (d x)}.
Proof.
  induction l as [ | x0 l IH ].
  - right. intros [x [[] _]].
  - destruct (ibot_dec (d x0)) as [Hb | Hb].
    + left. exists x0; split; [ left; reflexivity | exact Hb ].
    + destruct IH as [IH | IH].
      * left. destruct IH as [x [Hx Hbx]].
        exists x; split; [ right; exact Hx | exact Hbx ].
      * right. intros [x [[Heq | Hin] Hbx]].
        -- subst x. contradiction.
        -- apply IH. exists x; split; assumption.
Qed.

Section FiniteVariables.

  Variable V : Type.
  Variable Vlist : list V.
  Hypothesis Vall : forall x : V, In x Vlist.

  Lemma isbotI_dec : forall d : IDom V, {isbotI d} + {~ isbotI d}.
  Proof.
    intros d.
    destruct (ibot_in_list_dec d Vlist) as [H | H].
    - left. destruct H as [x [_ Hb]]. exists x; exact Hb.
    - right. intros [x Hb]. apply H. exists x; split; [ apply Vall | exact Hb ].
  Qed.

  Definition idjoin (d d' : IDom V) : IDom V :=
    if isbotI_dec d then d'
    else if isbotI_dec d' then d
    else fun x => iqjoin (d x) (d' x).

  Lemma idjoin_is_join : forall d d', is_join idle d d' (idjoin d d').
  Proof.
    intros d d'. split.
    - intros e [He | He]; subst e; unfold idjoin;
        destruct (isbotI_dec d) as [Hd | Hd];
        destruct (isbotI_dec d') as [Hd' | Hd'];
        try (left; assumption); try (right; intros x; apply iqle_refl).
      + right; intros x. apply (proj1 (iqjoin_is_join (d x) (d' x))); left; reflexivity.
      + right; intros x. apply (proj1 (iqjoin_is_join (d x) (d' x))); right; reflexivity.
    - intros u Hu. unfold idjoin.
      destruct (isbotI_dec d) as [Hd | Hd]; [ apply (Hu d' (or_intror eq_refl)) | ].
      destruct (isbotI_dec d') as [Hd' | Hd']; [ apply (Hu d (or_introl eq_refl)) | ].
      destruct (Hu d (or_introl eq_refl)) as [Hb | H1]; [ contradiction | ].
      destruct (Hu d' (or_intror eq_refl)) as [Hb | H2]; [ contradiction | ].
      right. intros x. apply (proj2 (iqjoin_is_join (d x) (d' x))).
      intros k [Hk | Hk]; subst k; [ apply H1 | apply H2 ].
  Qed.

End FiniteVariables.

Arguments isbotI_dec {V} Vlist Vall d.
Arguments idjoin {V} Vlist Vall d d'.
