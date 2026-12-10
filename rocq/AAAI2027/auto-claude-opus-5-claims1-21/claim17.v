(** * Claim 17

    Paper claim (Figure 1, IV):

      [[x = y . z]]* d =
        d(x) <- mul(d(y), d(z))
        if 0 notin d(x) \/ 0 notin d(z) then
           d = [[y = cdiv(x,z)]] d ; d = [[y = fdiv(x,z)]] d
        if 0 notin d(x) \/ 0 notin d(y) then
           d = [[z = cdiv(x,y)]] d ; d = [[z = fdiv(x,y)]] d
        return d

    "We prove its soundness, best on assignment, reductivity and monotonicity
     properties [17]."

    The propagators [ [[y = cdiv(x,z)]] ] and [ [[z = cdiv(x,y)]] ] are the
    propagators of claim 20 with the variables permuted; the permutations are
    [swapxy] (exchange x and y) and [rot] (x <- z, y <- x, z <- y). *)

From Stdlib Require Import ZArith List Lia Classical Description.
Import ListNotations.
From Paper Require Import claim1 claim2 claim3 claim4 claim6 claim8 claim9
                          claim10 claim11 claim12 claim15 claim16 claim19 claim20.

Open Scope Z_scope.

(** ** Renaming the three variables *)

Definition swapxy (d : IDom3) : IDom3 :=
  fun w => match w with Vx => d Vy | Vy => d Vx | Vz => d Vz end.
Definition aswapxy (a : Asn Var3) : Asn Var3 :=
  fun w => match w with Vx => a Vy | Vy => a Vx | Vz => a Vz end.

(** [rot] sends the template variables to the actual ones for the constraint
    [z = x (op) y]: template [x] is the actual [z], template [y] the actual [x],
    template [z] the actual [y]. *)
Definition rot (d : IDom3) : IDom3 :=
  fun w => match w with Vx => d Vz | Vy => d Vx | Vz => d Vy end.
Definition unrot (d : IDom3) : IDom3 :=
  fun w => match w with Vx => d Vy | Vy => d Vz | Vz => d Vx end.
Definition arot (a : Asn Var3) : Asn Var3 :=
  fun w => match w with Vx => a Vz | Vy => a Vx | Vz => a Vy end.

Lemma gammaIc_swapxy_iff : forall d a, gammaIc (swapxy d) a <-> gammaIc d (aswapxy a).
Proof.
  intros d a; split; intros H w; destruct w;
    solve [ exact (H Vx) | exact (H Vy) | exact (H Vz) ].
Qed.

Lemma gammaIc_swapxy_fwd : forall d a, gammaIc d a -> gammaIc (swapxy d) (aswapxy a).
Proof.
  intros d a H w; destruct w; solve [ exact (H Vx) | exact (H Vy) | exact (H Vz) ].
Qed.

Lemma gammaIc_unrot_iff : forall e a, gammaIc (unrot e) a <-> gammaIc e (arot a).
Proof.
  intros e a; split; intros H w; destruct w;
    solve [ exact (H Vx) | exact (H Vy) | exact (H Vz) ].
Qed.

Lemma gammaIc_rot_fwd : forall d a, gammaIc d a -> gammaIc (rot d) (arot a).
Proof.
  intros d a H w; destruct w; solve [ exact (H Vx) | exact (H Vy) | exact (H Vz) ].
Qed.

(** ** Monotonicity of [zmul] in each argument *)

Lemma zmul_comm : forall x y, zmul x y = zmul y x.
Proof.
  intros [ | a | ] [ | b | ]; simpl; unfold sgne; simpl;
    repeat (match goal with
            | |- context [ Z.eqb ?t 0 ] => destruct (Z.eqb_spec t 0)
            | |- context [ Z.ltb ?t 0 ] => destruct (Z.ltb_spec t 0)
            end); simpl; try reflexivity; try (f_equal; lia); try lia.
Qed.

Lemma zmul_mono_r : forall x b b', zisneg x = false -> zle b b' -> zle (zmul x b) (zmul x b').
Proof.
  intros [ | u | ] [ | p | ] [ | q | ] Hs Hle; simpl in Hs, Hle |- *;
    try discriminate; try tauto;
    repeat (match goal with
            | |- context [ Z.eqb ?t 0 ] => destruct (Z.eqb_spec t 0)
            end);
    unfold sgne in *; simpl in *;
    repeat (match goal with
            | |- context [ Z.ltb ?t 0 ] => destruct (Z.ltb_spec t 0)
            | H : context [ Z.ltb ?t 0 ] |- _ => destruct (Z.ltb_spec t 0)
            end);
    simpl; try exact I; try nia; try discriminate.
Qed.

Lemma zmul_anti_r : forall x b b', zisneg x = true -> zle b b' -> zle (zmul x b') (zmul x b).
Proof.
  intros [ | u | ] [ | p | ] [ | q | ] Hs Hle; simpl in Hs, Hle |- *;
    try discriminate; try tauto;
    repeat (match goal with
            | |- context [ Z.eqb ?t 0 ] => destruct (Z.eqb_spec t 0)
            end);
    unfold sgne in *; simpl in *;
    repeat (match goal with
            | |- context [ Z.ltb ?t 0 ] => destruct (Z.ltb_spec t 0)
            | H : context [ Z.ltb ?t 0 ] |- _ => destruct (Z.ltb_spec t 0)
            end);
    simpl; try exact I; try nia; try discriminate.
Qed.

Lemma zmul_between_r : forall x jl ju b,
  zle jl b -> zle b ju -> zle (zmin (zmul x jl) (zmul x ju)) (zmul x b).
Proof.
  intros x jl ju b H1 H2. destruct (zisneg x) eqn:Hs.
  - eapply zle_trans; [ apply zmin_r | apply zmul_anti_r; assumption ].
  - eapply zle_trans; [ apply zmin_l | apply zmul_mono_r; assumption ].
Qed.

Lemma zmul_between_r' : forall x jl ju b,
  zle jl b -> zle b ju -> zle (zmul x b) (zmax (zmul x jl) (zmul x ju)).
Proof.
  intros x jl ju b H1 H2. destruct (zisneg x) eqn:Hs.
  - eapply zle_trans; [ apply zmul_anti_r; [ exact Hs | exact H1 ] | apply zmax_l ].
  - eapply zle_trans; [ apply zmul_mono_r; [ exact Hs | exact H2 ] | apply zmax_r ].
Qed.

Lemma zmul_between_l : forall y il iu a,
  zle il a -> zle a iu -> zle (zmin (zmul il y) (zmul iu y)) (zmul a y).
Proof.
  intros y il iu a H1 H2. rewrite (zmul_comm il y), (zmul_comm iu y), (zmul_comm a y).
  apply zmul_between_r; assumption.
Qed.

Lemma zmul_between_l' : forall y il iu a,
  zle il a -> zle a iu -> zle (zmul a y) (zmax (zmul il y) (zmul iu y)).
Proof.
  intros y il iu a H1 H2. rewrite (zmul_comm il y), (zmul_comm iu y), (zmul_comm a y).
  apply zmul_between_r'; assumption.
Qed.

Lemma gammai_imul : forall i j a b, gammai i a -> gammai j b -> gammai (imul i j) (a * b).
Proof.
  intros i j a b [Hi1 Hi2] [Hj1 Hj2].
  assert (Heq : zmul (Fin a) (Fin b) = Fin (a * b)) by reflexivity.
  split; rewrite <- Heq.
  - apply (zle_trans _ (zmin (zmul (ilo i) (Fin b)) (zmul (ihi i) (Fin b)))).
    + apply zmin_glb.
      * eapply zle_trans; [ apply zmin_l | apply zmul_between_r; assumption ].
      * eapply zle_trans; [ apply zmin_r | apply zmul_between_r; assumption ].
    + apply zmul_between_l; assumption.
  - apply (zle_trans _ (zmax (zmul (ilo i) (Fin b)) (zmul (ihi i) (Fin b)))).
    + apply zmul_between_l'; assumption.
    + apply zmax_lub.
      * eapply zle_trans; [ apply zmul_between_r'; eassumption | apply zmax_l ].
      * eapply zle_trans; [ apply zmul_between_r'; eassumption | apply zmax_r ].
Qed.

(** ** The multiplication propagator *)

Definition zleb (x y : Zinf) : bool := if zle_dec x y then true else false.

Definition isnotin0 (i : Itv) : bool :=
  negb (zleb (ilo i) (Fin 0)) || negb (zleb (Fin 0) (ihi i)).

Lemma isnotin0_spec : forall i, isnotin0 i = true -> forall v, gammai i v -> v <> 0.
Proof.
  intros i H v [H1 H2] Hv. subst v. unfold isnotin0 in H.
  apply Bool.orb_true_iff in H. destruct H as [H | H];
    apply Bool.negb_true_iff in H; unfold zleb in H;
    [ destruct (zle_dec (ilo i) (Fin 0)) | destruct (zle_dec (Fin 0) (ihi i)) ];
    solve [ discriminate | contradiction ].
Qed.

Definition pcdiv_y (d : IDom3) : IDom3 := swapxy (pcdiv (swapxy d)).
Definition pfdiv_y (d : IDom3) : IDom3 := swapxy (pfdiv (swapxy d)).
Definition pcdiv_z (d : IDom3) : IDom3 := unrot (pcdiv (rot d)).
Definition pfdiv_z (d : IDom3) : IDom3 := unrot (pfdiv (rot d)).

Definition pmul (d : IDom3) : IDom3 :=
  upd d Vx (imul (d Vy) (d Vz)) (fun d1 =>
    let d2 := if orb (isnotin0 (d1 Vx)) (isnotin0 (d1 Vz))
              then pfdiv_y (pcdiv_y d1) else d1 in
    let d3 := if orb (isnotin0 (d2 Vx)) (isnotin0 (d2 Vy))
              then pfdiv_z (pcdiv_z d2) else d2 in
    d3).

(** ** Soundness *)

Lemma Zcdiv_mul : forall a b, b <> 0 -> cdivZ (a * b) b = a.
Proof.
  intros a b Hb. unfold cdivZ.
  replace (- (a * b)) with ((- a) * b) by ring.
  rewrite Z.div_mul by exact Hb. lia.
Qed.

Lemma Zfdiv_mul : forall a b, b <> 0 -> (a * b) / b = a.
Proof. intros a b Hb. apply Z.div_mul; exact Hb. Qed.

Lemma rel_cmul_charac : forall asn, rel cmul asn <-> asn Vx = asn Vy * asn Vz.
Proof.
  intros asn; split.
  - intros [_ H]; exact H.
  - intros H; split; [ left; reflexivity | exact H ].
Qed.

(** [ [[y = cdiv(x,z)]] ] and [ [[y = fdiv(x,z)]] ] are sound for the
    multiplication constraint as soon as [z <> 0]. *)
Lemma pdiv_y_sound : forall d asn,
  gammaIc d asn -> asn Vx = asn Vy * asn Vz -> asn Vz <> 0 ->
  gammaIc (pfdiv_y (pcdiv_y d)) asn.
Proof.
  intros d asn Hd Hmul Hz.
  assert (Hc : gammaIc (pcdiv_y d) asn).
  { unfold pcdiv_y. apply (proj2 (gammaIc_swapxy_iff _ _)).
    apply pcdiv_sound_at.
    - apply gammaIc_swapxy_fwd. exact Hd.
    - apply rel_ccdiv. simpl. split; [ exact Hz | ].
      rewrite Hmul. symmetry. apply Zcdiv_mul. exact Hz. }
  unfold pfdiv_y. apply (proj2 (gammaIc_swapxy_iff _ _)).
  apply pfdiv_sound_at.
  - apply gammaIc_swapxy_fwd. exact Hc.
  - apply rel_cfdiv. simpl. split; [ exact Hz | ].
    rewrite Hmul. symmetry. apply Zfdiv_mul. exact Hz.
Qed.

Lemma pdiv_z_sound : forall d asn,
  gammaIc d asn -> asn Vx = asn Vy * asn Vz -> asn Vy <> 0 ->
  gammaIc (pfdiv_z (pcdiv_z d)) asn.
Proof.
  intros d asn Hd Hmul Hy.
  assert (Hc : gammaIc (pcdiv_z d) asn).
  { unfold pcdiv_z. apply (proj2 (gammaIc_unrot_iff _ _)).
    apply pcdiv_sound_at.
    - apply gammaIc_rot_fwd. exact Hd.
    - apply rel_ccdiv. simpl. split; [ exact Hy | ].
      rewrite Hmul. rewrite Z.mul_comm. symmetry. apply Zcdiv_mul. exact Hy. }
  unfold pfdiv_z. apply (proj2 (gammaIc_unrot_iff _ _)).
  apply pfdiv_sound_at.
  - apply gammaIc_rot_fwd. exact Hc.
  - apply rel_cfdiv. simpl. split; [ exact Hy | ].
    rewrite Hmul. rewrite Z.mul_comm. symmetry. apply Zfdiv_mul. exact Hy.
Qed.

Theorem pmul_sound_at : forall d asn,
  gammaIc d asn -> rel cmul asn -> gammaIc (pmul d) asn.
Proof.
  intros d asn Hd Hr. apply rel_cmul_charac in Hr.
  unfold pmul. apply upd_sound'.
  - exact Hd.
  - rewrite Hr. apply gammai_imul; apply Hd.
  - set (d1 := setv d Vx (imeet (d Vx) (imul (d Vy) (d Vz)))).
    assert (Hd1 : gammaIc d1 asn).
    { apply gammaIc_setv; [ exact Hd | ].
      apply imeet_charac. split; [ apply Hd | ].
      rewrite Hr. apply gammai_imul; apply Hd. }
    cbn beta zeta.
    assert (Hstep : forall e, gammaIc e asn ->
      gammaIc (if orb (isnotin0 (e Vx)) (isnotin0 (e Vz))
               then pfdiv_y (pcdiv_y e) else e) asn).
    { intros e He.
      destruct (orb (isnotin0 (e Vx)) (isnotin0 (e Vz))) eqn:Ht; [ | exact He ].
      apply pdiv_y_sound; [ exact He | exact Hr | ].
      apply Bool.orb_true_iff in Ht. destruct Ht as [Ht | Ht].
      - intros H0. apply (isnotin0_spec (e Vx) Ht (asn Vx) (He Vx)).
        rewrite Hr, H0. ring.
      - apply (isnotin0_spec (e Vz) Ht (asn Vz) (He Vz)). }
    assert (Hstep2 : forall e, gammaIc e asn ->
      gammaIc (if orb (isnotin0 (e Vx)) (isnotin0 (e Vy))
               then pfdiv_z (pcdiv_z e) else e) asn).
    { intros e He.
      destruct (orb (isnotin0 (e Vx)) (isnotin0 (e Vy))) eqn:Ht; [ | exact He ].
      apply pdiv_z_sound; [ exact He | exact Hr | ].
      apply Bool.orb_true_iff in Ht. destruct Ht as [Ht | Ht].
      - intros H0. apply (isnotin0_spec (e Vx) Ht (asn Vx) (He Vx)).
        rewrite Hr, H0. ring.
      - apply (isnotin0_spec (e Vy) Ht (asn Vy) (He Vy)). }
    apply Hstep2. apply Hstep. exact Hd1.
Qed.

Theorem claim17_sound : sound (@idle Var3) alphaIc gammaIc (csem cmul) pmul.
Proof. apply sound_iff. intros d asn Hg Hr. apply pmul_sound_at; assumption. Qed.

(** ** Reductivity *)

Lemma iqle_imeet_l : forall i j, iqle (imeet i j) i.
Proof. intros i j. apply (proj1 (iqmeet_is_meet i j)). left; reflexivity. Qed.

Lemma setv_meet_red : forall d x e, idle (setv d x (imeet (d x) e)) d.
Proof.
  intros d x e. right. intros w. destruct (Var3_eq_dec x w) as [E | E].
  - subst w. rewrite setv_eq. apply iqle_imeet_l.
  - rewrite setv_neq by exact E. apply iqle_refl.
Qed.

Lemma upd_red : forall base d x e k, idle d base ->
  (forall d', idle d' base -> idle (k d') base) -> idle (upd d x e k) base.
Proof.
  intros base d x e k Hd Hk. unfold upd.
  assert (Hs : idle (setv d x (imeet (d x) e)) base)
    by (eapply idle_trans; [ apply setv_meet_red | exact Hd ]).
  destruct (ibot_dec (imeet (d x) e)); [ exact Hs | apply Hk; exact Hs ].
Qed.

Lemma idle_pointwise_r : forall (a e e' : IDom3),
  (forall w, e w = e' w) -> idle a e -> idle a e'.
Proof.
  intros a e e' Heq [H | H]; [ left; exact H | right; intros w; rewrite <- Heq; apply H ].
Qed.

Lemma pfdivp_red : forall d, idle (pfdivp d) d.
Proof.
  intros d. unfold pfdivp.
  apply upd_red; [ apply idle_refl | ]. intros d1 H1.
  apply upd_red; [ exact H1 | ]. intros d2 H2.
  apply upd_red; [ exact H2 | ]. intros d3 H3. exact H3.
Qed.

Lemma ineg_iqle_mono : forall i j, iqle i j -> iqle (ineg i) (ineg j).
Proof.
  intros i j [H | [H1 H2]].
  - left. apply (proj2 (ineg_ibot_iff i)). exact H.
  - right. split; apply zneg_zle2; assumption.
Qed.

Lemma ineg_invol : forall j, ineg (ineg j) = j.
Proof. intros [a b]. unfold ineg; simpl. rewrite !zneg_invol. reflexivity. Qed.

Lemma idle_znegyz_mono : forall e d, idle e d -> idle (znegyz e) (znegyz d).
Proof.
  intros e d [H | H].
  - left. destruct H as [w Hw]. exists w. destruct w;
      solve [ exact Hw | apply (proj2 (ineg_ibot_iff _)); exact Hw ].
  - right. intros w. destruct w;
      solve [ apply H | apply ineg_iqle_mono; apply H ].
Qed.

Lemma idle_znegxy_mono : forall e d, idle e d -> idle (znegxy e) (znegxy d).
Proof.
  intros e d [H | H].
  - left. destruct H as [w Hw]. exists w. destruct w;
      solve [ exact Hw | apply (proj2 (ineg_ibot_iff _)); exact Hw ].
  - right. intros w. destruct w;
      solve [ apply H | apply ineg_iqle_mono; apply H ].
Qed.

Lemma idle_znegxz_mono : forall e d, idle e d -> idle (znegxz e) (znegxz d).
Proof.
  intros e d [H | H].
  - left. destruct H as [w Hw]. exists w. destruct w;
      solve [ exact Hw | apply (proj2 (ineg_ibot_iff _)); exact Hw ].
  - right. intros w. destruct w;
      solve [ apply H | apply ineg_iqle_mono; apply H ].
Qed.

Lemma znegyz_invol : forall d w, znegyz (znegyz d) w = d w.
Proof. intros d w. destruct w; simpl; try reflexivity; apply ineg_invol. Qed.
Lemma znegxy_invol : forall d w, znegxy (znegxy d) w = d w.
Proof. intros d w. destruct w; simpl; try reflexivity; apply ineg_invol. Qed.
Lemma znegxz_invol : forall d w, znegxz (znegxz d) w = d w.
Proof. intros d w. destruct w; simpl; try reflexivity; apply ineg_invol. Qed.

Lemma idjoin_red : forall A B d, idle A d -> idle B d -> idle (idjoin Vlist3 Vall3 A B) d.
Proof.
  intros A B d HA HB. apply (proj2 (idjoin_is_join Var3 Vlist3 Vall3 A B)).
  intros k [E | E]; subst k; assumption.
Qed.

Lemma posy_red : forall d, idle (posy d) d.
Proof. intros d. apply setv_meet_red. Qed.
Lemma negy_red : forall d, idle (negy d) d.
Proof. intros d. apply setv_meet_red. Qed.

Lemma pfdiv_red : forall d, idle (pfdiv d) d.
Proof.
  intros d. unfold pfdiv, pjoin2. apply idjoin_red.
  - apply pfdivp_red.
  - apply (idle_pointwise_r _ (znegyz (znegyz d)) d (znegyz_invol d)).
    apply idle_znegyz_mono. apply pfdivp_red.
Qed.

Lemma pcdiv_red : forall d, idle (pcdiv d) d.
Proof.
  intros d. unfold pcdiv, pjoin2. apply idjoin_red.
  - apply (idle_pointwise_r _ (znegxy (znegxy d)) d (znegxy_invol d)).
    apply idle_znegxy_mono. apply pfdivp_red.
  - apply (idle_pointwise_r _ (znegxz (znegxz d)) d (znegxz_invol d)).
    apply idle_znegxz_mono. apply pfdivp_red.
Qed.

Lemma pediv_red : forall d, idle (pediv d) d.
Proof.
  intros d. unfold pediv, pjoin2. apply idjoin_red.
  - apply pfdivp_red.
  - apply (idle_pointwise_r _ (znegxz (znegxz d)) d (znegxz_invol d)).
    apply idle_znegxz_mono. apply pfdivp_red.
Qed.

Lemma ptdiv_red : forall d, idle (ptdiv d) d.
Proof.
  intros d. unfold ptdiv, pjoin2. apply idjoin_red; apply idjoin_red.
  - eapply idle_trans; [ apply pfdivp_red | apply posy_red ].
  - eapply idle_trans; [ | apply posy_red ].
    apply (idle_pointwise_r _ (znegxz (znegxz (posy d))) (posy d) (znegxz_invol _)).
    apply idle_znegxz_mono. apply pfdivp_red.
  - eapply idle_trans; [ | apply negy_red ].
    apply (idle_pointwise_r _ (znegxy (znegxy (negy d))) (negy d) (znegxy_invol _)).
    apply idle_znegxy_mono. apply pfdivp_red.
  - eapply idle_trans; [ | apply negy_red ].
    apply (idle_pointwise_r _ (znegyz (znegyz (negy d))) (negy d) (znegyz_invol _)).
    apply idle_znegyz_mono. apply pfdivp_red.
Qed.

(** Reductivity of the renamed propagators. *)

Lemma idle_swapxy_mono : forall e d, idle e d -> idle (swapxy e) (swapxy d).
Proof.
  intros e d [H | H].
  - left. destruct H as [w Hw]. destruct w;
      [ exists Vy | exists Vx | exists Vz ]; exact Hw.
  - right. intros w. destruct w; apply H.
Qed.

Lemma swapxy_invol : forall d w, swapxy (swapxy d) w = d w.
Proof. intros d w. destruct w; reflexivity. Qed.

Lemma idle_unrot_mono : forall e d, idle e d -> idle (unrot e) (unrot d).
Proof.
  intros e d [H | H].
  - left. destruct H as [w Hw]. destruct w;
      [ exists Vz | exists Vx | exists Vy ]; exact Hw.
  - right. intros w. destruct w; apply H.
Qed.

Lemma unrot_rot : forall d w, unrot (rot d) w = d w.
Proof. intros d w. destruct w; reflexivity. Qed.

Lemma pcdiv_y_red : forall d, idle (pcdiv_y d) d.
Proof.
  intros d. unfold pcdiv_y.
  apply (idle_pointwise_r _ (swapxy (swapxy d)) d (swapxy_invol d)).
  apply idle_swapxy_mono. apply pcdiv_red.
Qed.
Lemma pfdiv_y_red : forall d, idle (pfdiv_y d) d.
Proof.
  intros d. unfold pfdiv_y.
  apply (idle_pointwise_r _ (swapxy (swapxy d)) d (swapxy_invol d)).
  apply idle_swapxy_mono. apply pfdiv_red.
Qed.
Lemma pcdiv_z_red : forall d, idle (pcdiv_z d) d.
Proof.
  intros d. unfold pcdiv_z.
  apply (idle_pointwise_r _ (unrot (rot d)) d (unrot_rot d)).
  apply idle_unrot_mono. apply pcdiv_red.
Qed.
Lemma pfdiv_z_red : forall d, idle (pfdiv_z d) d.
Proof.
  intros d. unfold pfdiv_z.
  apply (idle_pointwise_r _ (unrot (rot d)) d (unrot_rot d)).
  apply idle_unrot_mono. apply pfdiv_red.
Qed.

Theorem claim17_reductive : reductive (@idle Var3) pmul.
Proof.
  intros d. unfold pmul. apply upd_red; [ apply idle_refl | ].
  intros d1 H1. cbn beta zeta.
  assert (Hy : forall e, idle e d ->
    idle (if orb (isnotin0 (e Vx)) (isnotin0 (e Vz))
          then pfdiv_y (pcdiv_y e) else e) d).
  { intros e He. destruct (orb (isnotin0 (e Vx)) (isnotin0 (e Vz))); [ | exact He ].
    eapply idle_trans; [ apply pfdiv_y_red | ].
    eapply idle_trans; [ apply pcdiv_y_red | exact He ]. }
  assert (Hz : forall e, idle e d ->
    idle (if orb (isnotin0 (e Vx)) (isnotin0 (e Vy))
          then pfdiv_z (pcdiv_z e) else e) d).
  { intros e He. destruct (orb (isnotin0 (e Vx)) (isnotin0 (e Vy))); [ | exact He ].
    eapply idle_trans; [ apply pfdiv_z_red | ].
    eapply idle_trans; [ apply pcdiv_z_red | exact He ]. }
  apply Hz. apply Hy. exact H1.
Qed.

(** ** Best on assignment

    An abstract element whose concretisation is a single assignment is exactly
    a domain in which every variable has a one-point interval. *)

Definition sing3 (d : IDom3) (asn : Asn Var3) : Prop :=
  forall w, d w = mkI (Fin (asn w)) (Fin (asn w)).

Lemma sing3_gamma : forall d asn, sing3 d asn ->
  gammaIc d asn /\ (forall a, gammaIc d a -> forall w, a w = asn w).
Proof.
  intros d asn Hs. split.
  - intros w. change (gammai (d w) (asn w)). rewrite (Hs w). split; simpl; lia.
  - intros a Ha w. assert (H := Ha w). change (gammai (d w) (a w)) in H.
    rewrite (Hs w) in H. destruct H as [H1 H2]; simpl in H1, H2. lia.
Qed.

Lemma imul_sing : forall b c,
  imul (mkI (Fin b) (Fin b)) (mkI (Fin c) (Fin c)) = mkI (Fin (b * c)) (Fin (b * c)).
Proof.
  intros b c. unfold imul, zmin4, zmax4; simpl.
  rewrite !Z.min_id, !Z.max_id. reflexivity.
Qed.

Theorem claim17_best_on_asn : forall d asn, sing3 d asn ->
  eqv (@idle Var3) (isem cmul d) (pmul d).
Proof.
  intros d asn Hs.
  destruct (sing3_gamma d asn Hs) as [Hg Huniq].
  destruct (Z.eq_dec (asn Vx) (asn Vy * asn Vz)) as [Heq | Hne].
  - (* [asn] is a solution: nothing may be removed *)
    assert (Hr : rel cmul asn) by (apply rel_cmul_charac; exact Heq).
    split.
    + apply sound_at. intros a Ha Hra. apply pmul_sound_at; assumption.
    + eapply idle_trans; [ apply claim17_reductive | ].
      right. intros w. right. split.
      * apply isem_lo_crit. intros m Hm. exists asn.
        split; [ exact Hg | split; [ exact Hr | ]].
        rewrite (Hs w) in Hm. simpl in Hm. exact Hm.
      * apply isem_hi_crit. intros m Hm. exists asn.
        split; [ exact Hg | split; [ exact Hr | ]].
        rewrite (Hs w) in Hm. simpl in Hm. exact Hm.
  - (* [asn] is not a solution: both sides are bottom *)
    assert (Hempty : forall w v, ~ solset cmul d w v).
    { intros w v [a [Ha [Hra Hav]]]. apply Hne.
      apply rel_cmul_charac in Hra.
      rewrite <- (Huniq a Ha Vx), <- (Huniq a Ha Vy), <- (Huniq a Ha Vz). exact Hra. }
    assert (Hbot : isbotI (pmul d)).
    { unfold pmul, upd.
      assert (Hb : ibot (imeet (d Vx) (imul (d Vy) (d Vz)))).
      { rewrite (Hs Vx), (Hs Vy), (Hs Vz), imul_sing.
        left. simpl. lia. }
      destruct (ibot_dec (imeet (d Vx) (imul (d Vy) (d Vz)))) as [H | H];
        [ | contradiction ].
      apply setv_isbotI. exact Hb. }
    split.
    + left. exists Vx. rewrite isem_charac. apply alphai_empty_ibot. apply Hempty.
    + left. exact Hbot.
Qed.

(** ** Monotonicity

    First, an interval is exactly recovered from its concretisation, so an
    inclusion of concretisations is an inequality of intervals. *)

Lemma alphai_gammai_ge : forall A, ~ ibot A -> iqle A (alphai (gammai A)).
Proof.
  intros A HA. right. split.
  - apply zglb_le_crit. intros m Hm.
    destruct (clamp_lo A m HA Hm) as [v [Hv Hvm]].
    exists (Fin v). split; [ apply zembed_mem; exact Hv | simpl; exact Hvm ].
  - apply zlub_ge_crit. intros m Hm.
    destruct (clamp_hi A m HA Hm) as [v [Hv Hvm]].
    exists (Fin v). split; [ apply zembed_mem; exact Hv | simpl; exact Hvm ].
Qed.

Lemma gammai_iqle : forall A B, (forall v, gammai A v -> gammai B v) -> iqle A B.
Proof.
  intros A B H. destruct (ibot_dec A) as [Hb | Hb]; [ left; exact Hb | ].
  eapply iqle_trans; [ apply alphai_gammai_ge; exact Hb | ].
  apply (proj2 (claim10 (gammai A) B)). exact H.
Qed.

Lemma iqle_gammai : forall A B v, iqle A B -> gammai A v -> gammai B v.
Proof.
  intros A B v H Hv. apply (gammai_mono A B H v Hv).
Qed.

Lemma iqle_imeet_r : forall i j, iqle (imeet i j) j.
Proof. intros i j. apply (proj1 (iqmeet_is_meet i j)). right; reflexivity. Qed.

Lemma imeet_mono : forall i i' j j', iqle i i' -> iqle j j' -> iqle (imeet i j) (imeet i' j').
Proof.
  intros i i' j j' Hi Hj. apply (proj2 (iqmeet_is_meet i' j')).
  intros k [E | E]; subst k.
  - eapply iqle_trans; [ apply iqle_imeet_l | exact Hi ].
  - eapply iqle_trans; [ apply iqle_imeet_r | exact Hj ].
Qed.

(** Turning [iqle] on a non-empty interval into a pair of bound inequalities. *)
Lemma iqle_ile : forall A B, ~ ibot A -> iqle A B -> ile A B /\ ~ ibot B.
Proof.
  intros A B HA [Hb | Hle]; [ contradiction | ].
  split; [ exact Hle | ]. intros Hb. apply HA. apply (ibot_down A B Hle Hb).
Qed.

(** *** Corner lemmas *)

Lemma zmul_mono_l : forall a b y, zle a b -> zisneg y = false -> zle (zmul a y) (zmul b y).
Proof.
  intros a b y H Hy. rewrite (zmul_comm a y), (zmul_comm b y).
  apply zmul_mono_r; assumption.
Qed.

Lemma zmul_corner_lo : forall il iu jl ju a b,
  zle il a -> zle a iu -> zle jl b -> zle b ju ->
  zle (zmin4 (zmul il jl) (zmul il ju) (zmul iu jl) (zmul iu ju)) (zmul a b).
Proof.
  intros il iu jl ju a b H1 H2 H3 H4.
  apply (zle_trans _ (zmin (zmul il b) (zmul iu b))).
  - apply zmin_glb.
    + eapply zle_trans; [ apply zmin_l | apply zmul_between_r; assumption ].
    + eapply zle_trans; [ apply zmin_r | apply zmul_between_r; assumption ].
  - apply zmul_between_l; assumption.
Qed.

Lemma zmul_corner_hi : forall il iu jl ju a b,
  zle il a -> zle a iu -> zle jl b -> zle b ju ->
  zle (zmul a b) (zmax4 (zmul il jl) (zmul il ju) (zmul iu jl) (zmul iu ju)).
Proof.
  intros il iu jl ju a b H1 H2 H3 H4.
  apply (zle_trans _ (zmax (zmul il b) (zmul iu b))).
  - apply zmul_between_l'; assumption.
  - apply zmax_lub.
    + eapply zle_trans; [ apply zmul_between_r'; eassumption | apply zmax_l ].
    + eapply zle_trans; [ apply zmul_between_r'; eassumption | apply zmax_r ].
Qed.

Lemma imul_mono : forall i i' j j', ~ ibot i -> ~ ibot j ->
  ile i i' -> ile j j' -> ile (imul i j) (imul i' j').
Proof.
  intros i i' j j' Hbi Hbj [Hi1 Hi2] [Hj1 Hj2].
  destruct (proj1 (nibot_iff i) Hbi) as [Hii _].
  destruct (proj1 (nibot_iff j) Hbj) as [Hjj _].
  assert (Ha1 : zle (ilo i) (ihi i')) by (eapply zle_trans; [ exact Hii | exact Hi2 ]).
  assert (Ha2 : zle (ilo i') (ihi i)) by (eapply zle_trans; [ exact Hi1 | exact Hii ]).
  assert (Hb1 : zle (ilo j) (ihi j')) by (eapply zle_trans; [ exact Hjj | exact Hj2 ]).
  assert (Hb2 : zle (ilo j') (ihi j)) by (eapply zle_trans; [ exact Hj1 | exact Hjj ]).
  split.
  - apply zmin_glb; apply zmin_glb; apply zmul_corner_lo; assumption.
  - apply zmax_lub; apply zmax_lub; apply zmul_corner_hi; assumption.
Qed.

(** Generalised denominator lemmas, with a possibly infinite middle value. *)
Lemma zfdiv_den_lo' : forall x zl zu w,
  zle (Fin 1) zl -> zle zl w -> zle w zu ->
  zle (zmin (zfdiv x zl) (zfdiv x zu)) (zfdiv x w).
Proof.
  intros x zl zu w H1 H2 H3. destruct w as [ | c | ].
  - exfalso. apply zle_NegInf_inv in H2. rewrite H2 in H1. exact H1.
  - apply (zfdiv_den_lo x zl zu c H1 H2 H3).
  - apply zle_PosInf_inv in H3. rewrite H3. apply zmin_r.
Qed.

Lemma zfdiv_den_hi' : forall x zl zu w,
  zle (Fin 1) zl -> zle zl w -> zle w zu ->
  zle (zfdiv x w) (zmax (zfdiv x zl) (zfdiv x zu)).
Proof.
  intros x zl zu w H1 H2 H3. destruct w as [ | c | ].
  - exfalso. apply zle_NegInf_inv in H2. rewrite H2 in H1. exact H1.
  - apply (zfdiv_den_hi x zl zu c H1 H2 H3).
  - apply zle_PosInf_inv in H3. rewrite H3. apply zmax_r.
Qed.

Lemma zfdiv_corner_lo : forall yl yu zl zu y z,
  zle (Fin 1) zl -> zle yl y -> zle y yu -> zle zl z -> zle z zu ->
  zle (zmin4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu)) (zfdiv y z).
Proof.
  intros yl yu zl zu y z H1 H2 H3 H4 H5.
  apply (zle_trans _ (zfdiv yl z)).
  - eapply zle_trans; [ apply zmin_l | apply zfdiv_den_lo'; assumption ].
  - apply zfdiv_mono_num; [ exact H2 | eapply zle_trans; [ exact H1 | exact H4 ]].
Qed.

Lemma zfdiv_corner_hi : forall yl yu zl zu y z,
  zle (Fin 1) zl -> zle yl y -> zle y yu -> zle zl z -> zle z zu ->
  zle (zfdiv y z) (zmax4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu)).
Proof.
  intros yl yu zl zu y z H1 H2 H3 H4 H5.
  apply (zle_trans _ (zfdiv yu z)).
  - apply zfdiv_mono_num; [ exact H3 | eapply zle_trans; [ exact H1 | exact H4 ]].
  - eapply zle_trans; [ apply zfdiv_den_hi'; eassumption | apply zmax_r ].
Qed.

Lemma fdivp_mono : forall Y Y' Zi Zi', ~ ibot Y -> ~ ibot Zi ->
  zle (Fin 1) (ilo Zi') -> ile Y Y' -> ile Zi Zi' -> ile (fdivp Y Zi) (fdivp Y' Zi').
Proof.
  intros Y Y' Zi Zi' HbY HbZ H1 [Hy1 Hy2] [Hz1 Hz2].
  destruct (proj1 (nibot_iff Y) HbY) as [Hyy _].
  destruct (proj1 (nibot_iff Zi) HbZ) as [Hzz _].
  assert (Ha1 : zle (ilo Y) (ihi Y')) by (eapply zle_trans; [ exact Hyy | exact Hy2 ]).
  assert (Ha2 : zle (ilo Y') (ihi Y)) by (eapply zle_trans; [ exact Hy1 | exact Hyy ]).
  assert (Hb1 : zle (ilo Zi) (ihi Zi')) by (eapply zle_trans; [ exact Hzz | exact Hz2 ]).
  assert (Hb2 : zle (ilo Zi') (ihi Zi)) by (eapply zle_trans; [ exact Hz1 | exact Hzz ]).
  split.
  - apply zmin_glb; apply zmin_glb; apply zfdiv_corner_lo; assumption.
  - apply zmax_lub; apply zmax_lub; apply zfdiv_corner_hi; assumption.
Qed.

Lemma zisneg_false_of_ge1 : forall x, zle (Fin 1) x -> zisneg x = false.
Proof.
  intros [ | p | ] H; simpl in H |- *; try tauto.
  apply Z.ltb_ge. lia.
Qed.

Lemma zadd_mono_l : forall a b, zle a b -> zle (zadd a (Fin 1)) (zadd b (Fin 1)).
Proof. intros [ | p | ] [ | q | ]; simpl; intros; try tauto; lia. Qed.

Lemma fnump_mono : forall X X' Zi Zi', ~ ibot Zi ->
  zle (Fin 1) (ilo Zi) -> zle (Fin 1) (ilo Zi') ->
  ile X X' -> ile Zi Zi' -> ile (fnump X Zi) (fnump X' Zi').
Proof.
  intros X X' Zi Zi' HbZ H1 H1' [Hx1 Hx2] [Hz1 Hz2].
  destruct (proj1 (nibot_iff Zi) HbZ) as [Hzz _].
  assert (Hzu1 : zle (Fin 1) (ihi Zi)) by (eapply zle_trans; [ exact H1 | exact Hzz ]).
  assert (Hnl : zisneg (ilo Zi) = false) by (apply zisneg_false_of_ge1; exact H1).
  assert (Hnu : zisneg (ihi Zi) = false) by (apply zisneg_false_of_ge1; exact Hzu1).
  assert (Hb1 : zle (ilo Zi) (ihi Zi')) by (eapply zle_trans; [ exact Hzz | exact Hz2 ]).
  assert (Hb2 : zle (ilo Zi') (ihi Zi)) by (eapply zle_trans; [ exact Hz1 | exact Hzz ]).
  split.
  - apply zmin_glb.
    + apply (zle_trans _ (zmul (ilo X') (ilo Zi))).
      * apply zmul_between_r; assumption.
      * apply zmul_mono_l; assumption.
    + apply (zle_trans _ (zmul (ilo X') (ihi Zi))).
      * apply zmul_between_r; assumption.
      * apply zmul_mono_l; assumption.
  - apply zmax_lub.
    + apply (zle_trans _ (zsub (zmax (zmul (zadd (ihi X') (Fin 1)) (ilo Zi'))
                                     (zmul (zadd (ihi X') (Fin 1)) (ihi Zi'))) (Fin 1))).
      * apply zsub_mono_l.
        apply (zle_trans _ (zmul (zadd (ihi X') (Fin 1)) (ilo Zi))).
        -- apply zmul_mono_l; [ apply zadd_mono_l; exact Hx2 | exact Hnl ].
        -- apply zmul_between_r'; assumption.
      * apply zsub_zmax_le.
    + apply (zle_trans _ (zsub (zmax (zmul (zadd (ihi X') (Fin 1)) (ilo Zi'))
                                     (zmul (zadd (ihi X') (Fin 1)) (ihi Zi'))) (Fin 1))).
      * apply zsub_mono_l.
        apply (zle_trans _ (zmul (zadd (ihi X') (Fin 1)) (ihi Zi))).
        -- apply zmul_mono_l; [ apply zadd_mono_l; exact Hx2 | exact Hnu ].
        -- apply zmul_between_r'; assumption.
      * apply zsub_zmax_le.
Qed.

Lemma fdenp_mono : forall X X' Y Y', ~ ibot X -> ~ ibot Y ->
  iqle X X' -> iqle Y Y' -> iqle (fdenp X Y) (fdenp X' Y').
Proof.
  intros X X' Y Y' HX HY HXX HYY.
  destruct (iqle_ile X X' HX HXX) as [[Hx1 Hx2] HX'].
  destruct (iqle_ile Y Y' HY HYY) as [[Hy1 Hy2] HY'].
  apply gammai_iqle. intros c Hc.
  destruct (proj1 (fdenp_iff X Y c HX HY) Hc) as [Hc1 [Hf1 Hf2]].
  apply (proj2 (fdenp_iff X' Y' c HX' HY')). split; [ exact Hc1 | split ].
  - apply (zle_trans _ (zmul (ilo X) (Fin c))).
    + apply zmul_mono_l; [ exact Hx1 | simpl; apply Z.ltb_ge; lia ].
    + eapply zle_trans; [ exact Hf1 | exact Hy2 ].
  - eapply zle_trans; [ exact Hy1 | ]. eapply zle_trans; [ exact Hf2 | ].
    apply zsub_mono_l. apply zmul_mono_l.
    + apply zadd_mono_l; exact Hx2.
    + simpl; apply Z.ltb_ge; lia.
Qed.

Lemma pfdivp_spec2 : forall d, ~ ibot (pfX d) -> ~ ibot (pfY d) -> ~ ibot (pfZ d) ->
  pfdivp d Vx = pfX d /\ pfdivp d Vy = pfY d /\ pfdivp d Vz = pfZ d.
Proof.
  intros d HX HY HZ. unfold pfX, pfY, pfZ in HX, HY, HZ.
  unfold pfdivp, upd, pfX, pfY, pfZ.
  destruct (ibot_dec (imeet (d Vz) (fdenp (d Vx) (d Vy)))) as [H | H]; [ contradiction | ].
  cbn beta. autorewrite with setvdb.
  destruct (ibot_dec (imeet (d Vy)
      (fnump (d Vx) (imeet (d Vz) (fdenp (d Vx) (d Vy)))))) as [H2 | H2]; [ contradiction | ].
  cbn beta. autorewrite with setvdb.
  destruct (ibot_dec (imeet (d Vx)
      (fdivp (imeet (d Vy) (fnump (d Vx) (imeet (d Vz) (fdenp (d Vx) (d Vy)))))
             (imeet (d Vz) (fdenp (d Vx) (d Vy)))))) as [H3 | H3]; [ contradiction | ].
  cbn beta. autorewrite with setvdb.
  split; [ reflexivity | split; reflexivity ].
Qed.

Theorem pfdivp_mono : monotone (@idle Var3) pfdivp.
Proof.
  intros d d' Hdd.
  destruct (classic (isbotI (pfdivp d))) as [Hb | Hnb]; [ left; exact Hb | ].
  destruct (pfdivp_spec d) as [Hb | [HX [HY [HZ [Ex [Ey Ez]]]]]]; [ contradiction | ].
  destruct (pf_nibot0 d HX HY HZ) as [HX0 [HY0 HZ0]].
  assert (Hpt : forall w, iqle (d w) (d' w)).
  { destruct Hdd as [Hb' | H]; [ | exact H ].
    exfalso. destruct Hb' as [w Hw]. destruct w; contradiction. }
  destruct (iqle_ile (d Vx) (d' Vx) HX0 (Hpt Vx)) as [HxL HX0'].
  destruct (iqle_ile (d Vy) (d' Vy) HY0 (Hpt Vy)) as [HyL HY0'].
  destruct (iqle_ile (d Vz) (d' Vz) HZ0 (Hpt Vz)) as [HzL HZ0'].
  assert (HZle : iqle (pfZ d) (pfZ d')).
  { apply imeet_mono; [ exact (Hpt Vz) | ].
    apply fdenp_mono; [ exact HX0 | exact HY0 | exact (Hpt Vx) | exact (Hpt Vy) ]. }
  destruct (iqle_ile (pfZ d) (pfZ d') HZ HZle) as [HZl HZ'].
  assert (HYle : iqle (pfY d) (pfY d')).
  { apply imeet_mono; [ exact (Hpt Vy) | ].
    right. apply fnump_mono;
      [ exact HZ | apply pfZ_ge1 | apply pfZ_ge1 | exact HxL | exact HZl ]. }
  destruct (iqle_ile (pfY d) (pfY d') HY HYle) as [HYl HY'].
  assert (HXle : iqle (pfX d) (pfX d')).
  { apply imeet_mono; [ exact (Hpt Vx) | ].
    right. apply fdivp_mono;
      [ exact HY | exact HZ | apply pfZ_ge1 | exact HYl | exact HZl ]. }
  destruct (iqle_ile (pfX d) (pfX d') HX HXle) as [HXl HX'].
  destruct (pfdivp_spec2 d' HX' HY' HZ') as [Ex' [Ey' Ez']].
  right. intros w. destruct w.
  - rewrite Ex, Ex'. exact HXle.
  - rewrite Ey, Ey'. exact HYle.
  - rewrite Ez, Ez'. exact HZle.
Qed.

(** *** Monotonicity of the composed propagators *)

Lemma idle_bot_inv : forall (A e : IDom3), idle A e -> isbotI e -> isbotI A.
Proof.
  intros A e [H | H] Hb; [ exact H | ].
  destruct Hb as [w Hw]. exists w.
  destruct (H w) as [Hb2 | Hile]; [ exact Hb2 | apply (ibot_down _ _ Hile Hw) ].
Qed.

Lemma idjoin_mono : forall A A' B B', idle A A' -> idle B B' ->
  idle (idjoin Vlist3 Vall3 A B) (idjoin Vlist3 Vall3 A' B').
Proof.
  intros A A' B B' HA HB.
  apply (proj2 (idjoin_is_join Var3 Vlist3 Vall3 A B)).
  intros k [E | E]; subst k; eapply idle_trans;
    [ exact HA | | exact HB | ];
    apply (proj1 (idjoin_is_join Var3 Vlist3 Vall3 A' B'));
    [ left | right ]; reflexivity.
Qed.

Lemma setv_meet_mono2 : forall d d' x K K', idle d d' -> iqle K K' ->
  idle (setv d x (imeet (d x) K)) (setv d' x (imeet (d' x) K')).
Proof.
  intros d d' x K K' [Hb | H] HK.
  - left. destruct Hb as [w Hw]. exists w. destruct (Var3_eq_dec x w) as [E | E].
    + subst w. rewrite setv_eq. apply imeet_ibot_l. exact Hw.
    + rewrite setv_neq by exact E. exact Hw.
  - right. intros w. destruct (Var3_eq_dec x w) as [E | E].
    + subst w. rewrite !setv_eq. apply imeet_mono; [ apply H | exact HK ].
    + rewrite !setv_neq by exact E. apply H.
Qed.

Lemma upd_mono : forall d d' x e e' k k',
  idle d d' -> (~ isbotI d -> iqle e e') ->
  (forall a, idle (k a) a) ->
  (forall a a', idle a a' -> idle (k a) (k' a')) ->
  idle (upd d x e k) (upd d' x e' k').
Proof.
  intros d d' x e e' k k' Hdd Hee Hkred Hk.
  destruct (classic (isbotI d)) as [Hbd | Hbd].
  - left.
    assert (Hs : isbotI (setv d x (imeet (d x) e))).
    { destruct Hbd as [w Hw]. destruct (Var3_eq_dec x w) as [E | E].
      - subst w. exists x. rewrite setv_eq. apply imeet_ibot_l. exact Hw.
      - exists w. rewrite setv_neq by exact E. exact Hw. }
    unfold upd. destruct (ibot_dec (imeet (d x) e)) as [Hb | Hb]; [ exact Hs | ].
    apply (idle_bot_inv _ _ (Hkred (setv d x (imeet (d x) e))) Hs).
  - assert (Hpt : forall w, iqle (d w) (d' w))
      by (destruct Hdd as [Hb | H]; [ contradiction | exact H ]).
    assert (Hle : iqle (imeet (d x) e) (imeet (d' x) e'))
      by (apply imeet_mono; [ apply Hpt | apply Hee; exact Hbd ]).
    unfold upd. destruct (ibot_dec (imeet (d x) e)) as [Hb | Hb].
    + left. apply setv_isbotI. exact Hb.
    + assert (Hb' : ~ ibot (imeet (d' x) e')).
      { intros Hb2. apply Hb.
        destruct Hle as [H | Hile]; [ exact H | apply (ibot_down _ _ Hile Hb2) ]. }
      destruct (ibot_dec (imeet (d' x) e')) as [H2 | H2]; [ contradiction | ].
      apply Hk. apply setv_meet_mono2; [ exact Hdd | apply Hee; exact Hbd ].
Qed.

Lemma pfdiv_mono : monotone (@idle Var3) pfdiv.
Proof.
  intros d d' H. unfold pfdiv, pjoin2. apply idjoin_mono.
  - apply pfdivp_mono; exact H.
  - apply idle_znegyz_mono, pfdivp_mono, idle_znegyz_mono; exact H.
Qed.

Lemma pcdiv_mono : monotone (@idle Var3) pcdiv.
Proof.
  intros d d' H. unfold pcdiv, pjoin2. apply idjoin_mono.
  - apply idle_znegxy_mono, pfdivp_mono, idle_znegxy_mono; exact H.
  - apply idle_znegxz_mono, pfdivp_mono, idle_znegxz_mono; exact H.
Qed.

Lemma idle_rot_mono : forall e d, idle e d -> idle (rot e) (rot d).
Proof.
  intros e d [H | H].
  - left. destruct H as [w Hw]. destruct w;
      [ exists Vy | exists Vz | exists Vx ]; exact Hw.
  - right. intros w. destruct w; apply H.
Qed.

Lemma pcdiv_y_mono : monotone (@idle Var3) pcdiv_y.
Proof. intros d d' H. unfold pcdiv_y. apply idle_swapxy_mono, pcdiv_mono, idle_swapxy_mono; exact H. Qed.
Lemma pfdiv_y_mono : monotone (@idle Var3) pfdiv_y.
Proof. intros d d' H. unfold pfdiv_y. apply idle_swapxy_mono, pfdiv_mono, idle_swapxy_mono; exact H. Qed.
Lemma pcdiv_z_mono : monotone (@idle Var3) pcdiv_z.
Proof. intros d d' H. unfold pcdiv_z. apply idle_unrot_mono, pcdiv_mono, idle_rot_mono; exact H. Qed.
Lemma pfdiv_z_mono : monotone (@idle Var3) pfdiv_z.
Proof. intros d d' H. unfold pfdiv_z. apply idle_unrot_mono, pfdiv_mono, idle_rot_mono; exact H. Qed.

(** The sign test is anti-monotone. *)
Lemma isnotin0_iff : forall i, isnotin0 i = true <-> ~ gammai i 0.
Proof.
  intros i. unfold isnotin0, zleb; split.
  - intros H [G1 G2]. apply Bool.orb_true_iff in H. destruct H as [H | H];
      apply Bool.negb_true_iff in H;
      [ destruct (zle_dec (ilo i) (Fin 0)) | destruct (zle_dec (Fin 0) (ihi i)) ];
      solve [ discriminate | contradiction ].
  - intros H. apply Bool.orb_true_iff.
    destruct (zle_dec (ilo i) (Fin 0)) as [H1 | H1].
    + right. apply Bool.negb_true_iff.
      destruct (zle_dec (Fin 0) (ihi i)) as [H2 | H2]; [ | reflexivity ].
      exfalso. apply H. split; assumption.
    + left. apply Bool.negb_true_iff. reflexivity.
Qed.

Lemma isnotin0_anti : forall i i', iqle i i' -> isnotin0 i' = true -> isnotin0 i = true.
Proof.
  intros i i' Hle H. apply isnotin0_iff. intros G.
  apply (proj1 (isnotin0_iff i') H). apply (iqle_gammai i i' 0 Hle G).
Qed.

(** *** The two conditional steps of the multiplication propagator *)

Lemma step1_red : forall a,
  idle (if orb (isnotin0 (a Vx)) (isnotin0 (a Vz)) then pfdiv_y (pcdiv_y a) else a) a.
Proof.
  intros a. destruct (orb (isnotin0 (a Vx)) (isnotin0 (a Vz))); [ | apply idle_refl ].
  eapply idle_trans; [ apply pfdiv_y_red | apply pcdiv_y_red ].
Qed.

Lemma step2_red : forall a,
  idle (if orb (isnotin0 (a Vx)) (isnotin0 (a Vy)) then pfdiv_z (pcdiv_z a) else a) a.
Proof.
  intros a. destruct (orb (isnotin0 (a Vx)) (isnotin0 (a Vy))); [ | apply idle_refl ].
  eapply idle_trans; [ apply pfdiv_z_red | apply pcdiv_z_red ].
Qed.

Lemma step1_mono : forall a a', idle a a' ->
  idle (if orb (isnotin0 (a Vx)) (isnotin0 (a Vz)) then pfdiv_y (pcdiv_y a) else a)
       (if orb (isnotin0 (a' Vx)) (isnotin0 (a' Vz)) then pfdiv_y (pcdiv_y a') else a').
Proof.
  intros a a' Haa.
  destruct (classic (isbotI a)) as [Hb | Hb].
  { left. apply (idle_bot_inv _ _ (step1_red a) Hb). }
  assert (Hpt : forall w, iqle (a w) (a' w))
    by (destruct Haa as [H | H]; [ contradiction | exact H ]).
  destruct (orb (isnotin0 (a' Vx)) (isnotin0 (a' Vz))) eqn:Ht'.
  - assert (Ht : orb (isnotin0 (a Vx)) (isnotin0 (a Vz)) = true).
    { apply Bool.orb_true_iff. apply Bool.orb_true_iff in Ht'.
      destruct Ht' as [H | H];
        [ left; apply (isnotin0_anti _ _ (Hpt Vx) H)
        | right; apply (isnotin0_anti _ _ (Hpt Vz) H) ]. }
    rewrite Ht. apply pfdiv_y_mono, pcdiv_y_mono; exact Haa.
  - destruct (orb (isnotin0 (a Vx)) (isnotin0 (a Vz))).
    + eapply idle_trans; [ | exact Haa ].
      eapply idle_trans; [ apply pfdiv_y_red | apply pcdiv_y_red ].
    + exact Haa.
Qed.

Lemma step2_mono : forall a a', idle a a' ->
  idle (if orb (isnotin0 (a Vx)) (isnotin0 (a Vy)) then pfdiv_z (pcdiv_z a) else a)
       (if orb (isnotin0 (a' Vx)) (isnotin0 (a' Vy)) then pfdiv_z (pcdiv_z a') else a').
Proof.
  intros a a' Haa.
  destruct (classic (isbotI a)) as [Hb | Hb].
  { left. apply (idle_bot_inv _ _ (step2_red a) Hb). }
  assert (Hpt : forall w, iqle (a w) (a' w))
    by (destruct Haa as [H | H]; [ contradiction | exact H ]).
  destruct (orb (isnotin0 (a' Vx)) (isnotin0 (a' Vy))) eqn:Ht'.
  - assert (Ht : orb (isnotin0 (a Vx)) (isnotin0 (a Vy)) = true).
    { apply Bool.orb_true_iff. apply Bool.orb_true_iff in Ht'.
      destruct Ht' as [H | H];
        [ left; apply (isnotin0_anti _ _ (Hpt Vx) H)
        | right; apply (isnotin0_anti _ _ (Hpt Vy) H) ]. }
    rewrite Ht. apply pfdiv_z_mono, pcdiv_z_mono; exact Haa.
  - destruct (orb (isnotin0 (a Vx)) (isnotin0 (a Vy))).
    + eapply idle_trans; [ | exact Haa ].
      eapply idle_trans; [ apply pfdiv_z_red | apply pcdiv_z_red ].
    + exact Haa.
Qed.

Theorem claim17_monotone : monotone (@idle Var3) pmul.
Proof.
  intros d d' Hdd. unfold pmul. apply upd_mono.
  - exact Hdd.
  - intros Hnb.
    assert (Hpt : forall w, iqle (d w) (d' w))
      by (destruct Hdd as [H | H]; [ contradiction | exact H ]).
    assert (HY : ~ ibot (d Vy)) by (intros H; apply Hnb; exists Vy; exact H).
    assert (HZ : ~ ibot (d Vz)) by (intros H; apply Hnb; exists Vz; exact H).
    destruct (iqle_ile (d Vy) (d' Vy) HY (Hpt Vy)) as [HyL _].
    destruct (iqle_ile (d Vz) (d' Vz) HZ (Hpt Vz)) as [HzL _].
    right. apply imul_mono; assumption.
  - intros a. cbn beta zeta.
    eapply idle_trans; [ apply step2_red | apply step1_red ].
  - intros a a' Ha. cbn beta zeta.
    apply step2_mono. apply step1_mono. exact Ha.
Qed.

(** *** Claim 17 *)
Theorem claim17 :
  sound (@idle Var3) alphaIc gammaIc (csem cmul) pmul
  /\ (forall d asn, sing3 d asn -> eqv (@idle Var3) (isem cmul d) (pmul d))
  /\ reductive (@idle Var3) pmul
  /\ monotone (@idle Var3) pmul.
Proof.
  split; [ exact claim17_sound | ].
  split; [ exact claim17_best_on_asn | ].
  split; [ exact claim17_reductive | exact claim17_monotone ].
Qed.
