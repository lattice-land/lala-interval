(** * Claim 9

    Paper claim:

      isbot([l,u]) = (l > u \/ l = +oo \/ u = -oo)
      [a,b] ~ [c,d] = (isbot([a,b]) /\ isbot([c,d])) \/ [a,b] = [c,d]
      Itilde = <I/~, [=, |_|, |^|>

    "Further, it is a complete lattice [9] with a top element T = [-oo, +oo]
     representing the largest interval, and a bottom element _|_ which can be
     represented by any empty interval."

    As in claim 2, the quotient by [~] is modelled by working up to the
    equivalence [eqv iqle] induced by the order, and we prove that this
    equivalence is exactly [~] ([eqv_iqle_isim]).

    Completeness of [Itilde] requires the completeness of [Zinf], which is a
    genuinely classical fact (deciding whether a set of integers is bounded);
    this file therefore uses the excluded middle from the standard library. *)

From Stdlib Require Import ZArith List Lia Classical.
From Paper Require Import claim1 claim2 claim8.

Open Scope Z_scope.

(** ** [Zinf] is a complete lattice *)

(** A non-empty set of integers bounded from above has a maximum. *)
Lemma Zmax_of_bounded (P : Z -> Prop) (n : Z) :
  (forall a, P a -> a <= n) -> (exists a0, P a0) ->
  exists m, P m /\ forall a, P a -> a <= m.
Proof.
  intros Hb [a0 Ha0].
  assert (H : forall k : nat, forall n',
            (forall a, P a -> a <= n') -> a0 <= n' -> n' - a0 <= Z.of_nat k ->
            exists m, P m /\ forall a, P a -> a <= m).
  { induction k as [ | k IH ]; intros n' Hb' Hle Hk.
    - exists a0. split; [ exact Ha0 | ]. intros a Ha.
      specialize (Hb' a Ha). simpl in Hk. lia.
    - destruct (classic (P n')) as [Hp | Hnp].
      + exists n'. split; [ exact Hp | exact Hb' ].
      + apply (IH (n' - 1)).
        * intros a Ha. assert (Hle1 : a <= n') by (apply Hb'; exact Ha).
          assert (Hne : a <> n') by (intros Heq; subst a; contradiction). lia.
        * assert (Hne : a0 <> n') by (intros Heq; subst a0; contradiction). lia.
        * rewrite Nat2Z.inj_succ in Hk. lia. }
  apply (H (Z.to_nat (n - a0)) n Hb (Hb a0 Ha0)).
  rewrite Z2Nat.id; [ lia | ]. specialize (Hb a0 Ha0). lia.
Qed.

Lemma zinf_lub_exists : forall T : Zinf -> Prop, exists u, is_lub zle T u.
Proof.
  intros T.
  destruct (classic (T PosInf)) as [Hp | Hp].
  { exists PosInf. split.
    - intros x _. apply zle_PosInf.
    - intros y Hy. apply (Hy PosInf Hp). }
  destruct (classic (exists n : Z, forall x, T x -> zle x (Fin n))) as [[n Hn] | Hunb].
  - destruct (classic (exists a : Z, T (Fin a))) as [Hex | Hnex].
    + destruct (Zmax_of_bounded (fun a => T (Fin a)) n) as [m [Hm Hmax]].
      * intros a Ha. exact (Hn (Fin a) Ha).
      * exact Hex.
      * exists (Fin m). split.
        -- intros x Hx. destruct x as [ | a | ].
           ++ apply zle_NegInf.
           ++ apply (Hmax a Hx).
           ++ exfalso; apply Hp; exact Hx.
        -- intros y Hy. apply (Hy (Fin m) Hm).
    + (* every element of T is -oo *)
      exists NegInf. split.
      * intros x Hx. destruct x as [ | a | ].
        -- apply zle_refl.
        -- exfalso; apply Hnex; exists a; exact Hx.
        -- exfalso; apply Hp; exact Hx.
      * intros y Hy. apply zle_NegInf.
  - (* T is not bounded by any finite value *)
    exists PosInf. split.
    + intros x _; apply zle_PosInf.
    + intros y Hy. destruct y as [ | n | ].
      * exfalso. apply Hunb. exists 0. intros x Hx.
        specialize (Hy x Hx). apply zle_NegInf_inv in Hy. subst x. apply zle_NegInf.
      * exfalso. apply Hunb. exists n. exact Hy.
      * apply zle_refl.
Qed.

(** The order-reversing involution of [Zinf], used to dualise the previous
    result. *)
Definition zneg (x : Zinf) : Zinf :=
  match x with NegInf => PosInf | Fin a => Fin (- a) | PosInf => NegInf end.

Lemma zneg_invol : forall x, zneg (zneg x) = x.
Proof. intros [ | a | ]; simpl; try reflexivity. f_equal; lia. Qed.

Lemma zneg_zle1 : forall x y, zle (zneg x) (zneg y) -> zle y x.
Proof. intros [ | a | ] [ | b | ]; simpl; try tauto; lia. Qed.

Lemma zneg_zle2 : forall x y, zle y x -> zle (zneg x) (zneg y).
Proof. intros [ | a | ] [ | b | ]; simpl; try tauto; lia. Qed.

Lemma zinf_glb_exists : forall T : Zinf -> Prop, exists g, is_glb zle T g.
Proof.
  intros T.
  destruct (zinf_lub_exists (fun y => T (zneg y))) as [u [Hub Hlub]].
  exists (zneg u). split.
  - intros x Hx. apply (zneg_zle1 x (zneg u)).
    rewrite zneg_invol. apply Hub. rewrite zneg_invol. exact Hx.
  - intros y Hy. apply (zneg_zle1 (zneg u) y).
    rewrite zneg_invol. apply Hlub. intros w Hw.
    assert (H := zneg_zle2 (zneg w) y (Hy (zneg w) Hw)).
    rewrite zneg_invol in H. exact H.
Qed.

Theorem zinf_complete : complete_lattice zle.
Proof. split; [ apply zle_preorder | apply zinf_lub_exists ]. Qed.

(** ** The quotient interval lattice [Itilde] *)

Definition ibot (i : Itv) : Prop :=
  ~ zle (ilo i) (ihi i) \/ ilo i = PosInf \/ ihi i = NegInf.

Lemma ibot_dec : forall i, {ibot i} + {~ ibot i}.
Proof.
  intros [l u]; unfold ibot; simpl.
  destruct (zle_dec l u) as [H | H].
  - destruct l as [ | a | ]; destruct u as [ | b | ];
      solve [ left; auto | right; intros [H1 | [H1 | H1]]; try congruence; tauto ].
  - left; left; exact H.
Qed.

(** The order of the paper, [ [a,b] [= [c,d] ]. *)
Definition iqle (i j : Itv) : Prop := ibot i \/ ile i j.

(** The equivalence [~] of the paper. *)
Definition isim (i j : Itv) : Prop := (ibot i /\ ibot j) \/ i = j.

(** Any interval below a bottom interval is itself bottom. *)
Lemma ibot_down : forall i j, ile i j -> ibot j -> ibot i.
Proof.
  intros [a b] [c d] [H1 H2] Hb; unfold ibot in *; simpl in *.
  destruct Hb as [Hb | [Hb | Hb]].
  - left. intros Hab. apply Hb. eapply zle_trans; [ exact H1 | ].
    eapply zle_trans; [ exact Hab | exact H2 ].
  - subst c. right; left. apply zle_PosInf_inv. exact H1.
  - subst d. right; right. apply zle_NegInf_inv. exact H2.
Qed.

Lemma iqle_refl : forall i, iqle i i.
Proof. intros i. right. apply ile_refl. Qed.

Lemma iqle_trans : forall i j k, iqle i j -> iqle j k -> iqle i k.
Proof.
  intros i j k [Hi | Hij] [Hj | Hjk].
  - left; exact Hi.
  - left; exact Hi.
  - left. apply (ibot_down i j Hij Hj).
  - right. eapply ile_trans; eassumption.
Qed.

Lemma iqle_preorder : preorder iqle.
Proof. split; [ apply iqle_refl | apply iqle_trans ]. Qed.

(** The equivalence induced by [ [= ] is exactly the equivalence [~]. *)
Lemma eqv_iqle_isim : forall i j, eqv iqle i j <-> isim i j.
Proof.
  intros i j; split.
  - intros [[H1 | H1] [H2 | H2]].
    + left; split; assumption.
    + left; split; [ exact H1 | apply (ibot_down j i H2 H1) ].
    + left; split; [ apply (ibot_down i j H1 H2) | exact H2 ].
    + right. apply ile_antisym; assumption.
  - intros [[H1 H2] | H].
    + split; [ left; exact H1 | left; exact H2 ].
    + subst j. apply eqv_refl. apply iqle_refl.
Qed.

(** The join of the paper, which ignores the bottom operands. *)
Definition iqjoin (i j : Itv) : Itv :=
  if ibot_dec i then j else if ibot_dec j then i else ijoin i j.

Definition iqmeet (i j : Itv) : Itv := imeet i j.

Lemma iqjoin_is_join : forall i j, is_join iqle i j (iqjoin i j).
Proof.
  intros i j. split.
  - intros k [Hk | Hk]; subst k; unfold iqjoin;
      destruct (ibot_dec i) as [Hi | Hi]; destruct (ibot_dec j) as [Hj | Hj];
      try (left; assumption); right; try apply ile_refl.
    + apply (proj1 (proj1 (proj2 claim8) i j) i (or_introl eq_refl)).
    + apply (proj1 (proj1 (proj2 claim8) i j) j (or_intror eq_refl)).
  - intros u Hu.
    destruct (Hu i (or_introl eq_refl)) as [Hbi | Hiu].
    { unfold iqjoin. destruct (ibot_dec i) as [Hi | Hi];
        [ apply (Hu j (or_intror eq_refl)) | contradiction ]. }
    destruct (Hu j (or_intror eq_refl)) as [Hbj | Hju].
    { unfold iqjoin. destruct (ibot_dec i) as [Hi | Hi].
      - apply (Hu j (or_intror eq_refl)).
      - destruct (ibot_dec j) as [Hj | Hj]; [ right; exact Hiu | contradiction ]. }
    unfold iqjoin. destruct (ibot_dec i) as [Hi | Hi].
    { apply (Hu j (or_intror eq_refl)). }
    destruct (ibot_dec j) as [Hj | Hj].
    { right; exact Hiu. }
    right. apply (proj2 (proj1 (proj2 claim8) i j)).
    intros k [Hk | Hk]; subst k; assumption.
Qed.

Lemma iqmeet_is_meet : forall i j, is_meet iqle i j (iqmeet i j).
Proof.
  intros i j. split.
  - intros k [Hk | Hk]; subst k; right;
      apply (proj1 (proj2 (proj2 claim8) i j)); [ left | right ]; reflexivity.
  - intros u Hu.
    destruct (Hu i (or_introl eq_refl)) as [Hbu | Hui]; [ left; exact Hbu | ].
    destruct (Hu j (or_intror eq_refl)) as [Hbu | Huj]; [ left; exact Hbu | ].
    right. apply (proj2 (proj2 (proj2 claim8) i j)).
    intros k [Hk | Hk]; subst k; assumption.
Qed.

(** *** Claim 9 *)
Theorem claim9 : complete_lattice iqle.
Proof.
  split; [ apply iqle_preorder | ].
  intros S.
  destruct (zinf_glb_exists (fun x => exists i, S i /\ ~ ibot i /\ ilo i = x))
    as [g Hg].
  destruct (zinf_lub_exists (fun x => exists i, S i /\ ~ ibot i /\ ihi i = x))
    as [l Hl].
  exists (mkI g l). split.
  - intros i Hi. destruct (ibot_dec i) as [Hb | Hb]; [ left; exact Hb | ].
    right. split; simpl.
    + apply (proj1 Hg). exists i; split; [ exact Hi | split; [ exact Hb | reflexivity ]].
    + apply (proj1 Hl). exists i; split; [ exact Hi | split; [ exact Hb | reflexivity ]].
  - intros y Hy.
    destruct (ibot_dec (mkI g l)) as [Hb | Hb]; [ left; exact Hb | ].
    right. split; simpl.
    + apply (proj2 Hg). intros x [i [Hi [Hnb Heq]]]. subst x.
      destruct (Hy i Hi) as [Hb' | [H1 H2]]; [ contradiction | exact H1 ].
    + apply (proj2 Hl). intros x [i [Hi [Hnb Heq]]]. subst x.
      destruct (Hy i Hi) as [Hb' | [H1 H2]]; [ contradiction | exact H2 ].
Qed.

(** *** Top and bottom *)

Definition itop : Itv := mkI NegInf PosInf.
Definition ibotv : Itv := mkI PosInf NegInf.

Lemma itop_greatest : forall i, iqle i itop.
Proof.
  intros i. right. split; [ apply zle_NegInf | apply zle_PosInf ].
Qed.

Lemma ibotv_isbot : ibot ibotv.
Proof. right; left; reflexivity. Qed.

Lemma ibotv_least : forall i, iqle ibotv i.
Proof. intros i. left. apply ibotv_isbot. Qed.
