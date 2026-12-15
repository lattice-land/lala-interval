From Stdlib Require Import ZArith Lia Bool.
From LalaInterval Require Export ZItv Concrete.
Open Scope Z_scope.

Record zitv3 := ZItv3 { x : zitv ; y : zitv ; z : zitv }.

Definition in_zitv3 (s : zitv3) (vx vy vz : Z) : Prop :=
  in_zitv (x s) vx /\ in_zitv (y s) vy /\ in_zitv (z s) vz.

Definition is_not_bot_zitv3 (s : zitv3) : bool :=
  (is_not_bot_zitv (x s) && is_not_bot_zitv (y s) && is_not_bot_zitv (z s))%bool.

Definition join_nobot_zitv3 (s t : zitv3) : zitv3 :=
  ZItv3 (join_nobot_zitv (x s) (x t)) (join_nobot_zitv (y s) (y t)) (join_nobot_zitv (z s) (z t)).

Definition join_zitv3 (a b : zitv3) : zitv3 :=
  if negb (is_not_bot_zitv3 a) then b
  else if negb (is_not_bot_zitv3 b) then a
  else join_nobot_zitv3 a b.

(* interval order (containment) and store order — QUOTIENTED: every empty
   interval / failed store is identified with bottom and sits below all,
   matching the lattice \widetilde{I} and \mathbf{I} of the paper (the
   [is_not_bot_zitv(a,b) \/ ...] / [isboti(d) \/ ...] disjunctions). *)
Definition leq_zitv3 (a b : zitv3) : Prop :=
  is_not_bot_zitv3 a = false \/
  (leq_zitv (x a) (x b) /\ leq_zitv (y a) (y b) /\ leq_zitv (z a) (z b)).

Lemma leq_zitv3_intro : forall a b,
  leq_zitv (x a) (x b) -> leq_zitv (y a) (y b) -> leq_zitv (z a) (z b) -> leq_zitv3 a b.
Proof. intros a b Hx Hy Hz; right; split; [exact Hx | split; [exact Hy | exact Hz]]. Qed.

Lemma bot_is_leq_all_zitv3 : forall a b, is_not_bot_zitv3 a = false -> leq_zitv3 a b.
Proof. intros a b H; left; exact H. Qed.

Lemma leq_zitv3_nobot_inv : forall a b, is_not_bot_zitv3 a = true -> leq_zitv3 a b ->
  leq_zitv (x a) (x b) /\ leq_zitv (y a) (y b) /\ leq_zitv (z a) (z b).
Proof. intros a b Hne [Hb | Hraw]; [ rewrite Hne in Hb; discriminate | exact Hraw ]. Qed.

(* cw = component-wise *)
Lemma not_bot_zitv3_distributes_cw : forall s, is_not_bot_zitv3 s = true ->
  is_not_bot_zitv (x s) = true /\ is_not_bot_zitv (y s) = true /\ is_not_bot_zitv (z s) = true.
Proof.
  intros s H. unfold is_not_bot_zitv3 in H.
  apply andb_true_iff in H as [H Hz]. apply andb_true_iff in H as [Hx Hy].
  split; [exact Hx | split; [exact Hy | exact Hz]].
Qed.

(* ---- non-emptiness from membership ---- *)
Lemma nonempty_is_not_bot_zitv3 : forall s a b c, in_zitv3 s a b c -> is_not_bot_zitv3 s = true.
Proof.
  intros s a b c (Hx & Hy & Hz). unfold is_not_bot_zitv3.
  rewrite (nonempty_is_not_bot_zitv _ _ Hx), (nonempty_is_not_bot_zitv _ _ Hy), (nonempty_is_not_bot_zitv _ _ Hz).
  reflexivity.
Qed.

(* Convenience functions to negate some variables in the store. *)
Definition neg_yz_zitv3 (s : zitv3) : zitv3 :=
  ZItv3 (x s) (neg_zitv (y s)) (neg_zitv (z s)).
Definition neg_xy_zitv3 (s : zitv3) : zitv3 :=
  ZItv3 (neg_zitv (x s)) (neg_zitv (y s)) (z s).
Definition neg_xz_zitv3 (s : zitv3) : zitv3 :=
  ZItv3 (neg_zitv (x s)) (y s) (neg_zitv (z s)).

Definition pos_y (s : zitv3) : zitv3 :=
  ZItv3 (x s) (meet_zitv (y s) (ZItv (Fin 0) Pinf)) (z s).
Definition neg_y (s : zitv3) : zitv3 :=
  ZItv3 (x s) (meet_zitv (y s) (ZItv Ninf (Fin 0))) (z s).

Lemma join_no_bot_implies_one_no_bot : forall p q,
  is_not_bot_zitv3 (join_zitv3 p q) = true -> is_not_bot_zitv3 p = true \/ is_not_bot_zitv3 q = true.
Proof.
  intros p q H. unfold join_zitv3 in H.
  destruct (negb (is_not_bot_zitv3 p)) eqn:Ep.
  - right; exact H.
  - left. destruct (is_not_bot_zitv3 p); [reflexivity | discriminate Ep].
Qed.

(* TODO: following lemmas are not fully renamed yet. *)



Lemma leq_zitv_transitivityitivity : forall a b c, leq_zitv3 a b -> leq_zitv3 b c -> leq_zitv3 a c.
Proof.
  intros a b c H1 H2.
  destruct (is_not_bot_zitv3 a) eqn:Ea; [ | apply bot_is_leq_all_zitv3; exact Ea ].
  apply (leq_zitv3_nobot_inv a b Ea) in H1 as (Hx1 & Hy1 & Hz1).
  apply not_bot_zitv3_distributes_cw in Ea as (Eax & Eay & Eaz).
  assert (Ebx : is_not_bot_zitv (x b) = true).
  { apply (all_is_geq_bot_zitv _ _ Eax) in Hx1 as [Hl Hh]. apply (contains_not_bot_implies_not_bot_zitv _ _ Eax Hl Hh). }
  assert (Eby : is_not_bot_zitv (y b) = true).
  { apply (all_is_geq_bot_zitv _ _ Eay) in Hy1 as [Hl Hh]. apply (contains_not_bot_implies_not_bot_zitv _ _ Eay Hl Hh). }
  assert (Ebz : is_not_bot_zitv (z b) = true).
  { apply (all_is_geq_bot_zitv _ _ Eaz) in Hz1 as [Hl Hh]. apply (contains_not_bot_implies_not_bot_zitv _ _ Eaz Hl Hh). }
  assert (Eb : is_not_bot_zitv3 b = true)
    by (unfold is_not_bot_zitv3; rewrite Ebx, Eby, Ebz; reflexivity).
  apply (leq_zitv3_nobot_inv b c Eb) in H2 as (Hx2 & Hy2 & Hz2).
  apply leq_zitv3_intro; eapply leq_zitv_transitivity; eassumption.
Qed.

(* 
Lemma sqcupbot3_ile : forall a b t, leq_zitv3 a t -> leq_zitv3 b t -> leq_zitv3 (join_zitv3 a b) t.
Proof.
  intros a b t Ha Hb. unfold join_zitv3.
  destruct (is_not_bot_zitv3 a) eqn:Ea; destruct (is_not_bot_zitv3 b) eqn:Eb; cbn iota; try assumption.
  apply not_bot_zitv3_distributes_cw in Ea as (Eax & Eay & Eaz).
  apply not_bot_zitv3_distributes_cw in Eb as (Ebx & Eby & Ebz).
  apply (leq_zitv3_nobot_inv a t) in Ha; [ | unfold is_not_bot_zitv3; rewrite Eax,Eay,Eaz; reflexivity ].
  apply (leq_zitv3_nobot_inv b t) in Hb; [ | unfold is_not_bot_zitv3; rewrite Ebx,Eby,Ebz; reflexivity ].
  destruct Ha as (Hax & Hay & Haz). destruct Hb as (Hbx & Hby & Hbz).
  apply leq_zitv3_intro; unfold join_nobot_zitv3; cbn [x y z]; apply ijoin_leq_zitv; assumption.
Qed. *)

(* ================================================================== *)
(** ** Generic closure machinery over the QUOTIENT order.

    Any propagator that is sound, a best transformer (complete), and
    ne-feasible is UNCONDITIONALLY a lower closure operator: reductive,
    monotone, and idempotent up to the bottom equivalence (mutual
    [leq_zitv3]).  This is the payoff of quotienting: no feasibility guard. *)
(* ================================================================== *)

Definition preserve_solutions (P : Z -> Z -> Z -> Prop) (s t : zitv3) : Prop :=
  forall vx vy vz, in_zitv3 s vx vy vz -> P vx vy vz -> in_zitv3 t vx vy vz.
Definition feasible (P : Z -> Z -> Z -> Prop) (s : zitv3) : Prop :=
  exists vx vy vz, in_zitv3 s vx vy vz /\ P vx vy vz.



Lemma in_zitv3_sle3 : forall s t vx vy vz,
  leq_zitv3 s t -> in_zitv3 s vx vy vz -> in_zitv3 t vx vy vz.
Proof.
  intros s t vx vy vz Hst (Hx & Hy & Hz).
  assert (Ene : is_not_bot_zitv3 s = true) by
    (unfold is_not_bot_zitv3; rewrite (contains_nonempty _ _ Hx),(contains_nonempty _ _ Hy),(contains_nonempty _ _ Hz); reflexivity).
  apply (leq_zitv3_nobot_inv s t Ene) in Hst as (Hix & Hiy & Hiz).
  split; [ apply (contains_leq_zitv _ _ _ Hix Hx)
         | split; [ apply (contains_leq_zitv _ _ _ Hiy Hy) | apply (contains_leq_zitv _ _ _ Hiz Hz) ] ].
Qed.

Lemma closure_laws :
  forall (P : Z -> Z -> Z -> Prop) (f : zitv3 -> zitv3),
  (forall s vx vy vz, in_zitv3 s vx vy vz -> P vx vy vz -> in_zitv3 (f s) vx vy vz) ->
  (forall s, feasible P s -> forall t, preserve_solutions P s t -> leq_zitv3 (f s) t) ->
  (forall s, is_not_bot_zitv3 (f s) = true -> feasible P s) ->
  (forall s, leq_zitv3 (f s) s)
  /\ (forall s t, leq_zitv3 s t -> leq_zitv3 (f s) (f t))
  /\ (forall s, leq_zitv3 (f (f s)) (f s) /\ leq_zitv3 (f s) (f (f s))).
Proof.
  intros P f Hsound Hbest Hnef.
  assert (Hred : forall s, leq_zitv3 (f s) s).
  { intro s. destruct (is_not_bot_zitv3 (f s)) eqn:E; [ | apply bot_is_leq_all_zitv3; exact E ].
    apply Hbest; [ apply Hnef; exact E | ]. intros vx vy vz Hin _; exact Hin. }
  split; [ exact Hred | ]. split.
  - intros s t Hst. destruct (is_not_bot_zitv3 (f s)) eqn:E; [ | apply bot_is_leq_all_zitv3; exact E ].
    apply Hbest; [ apply Hnef; exact E | ].
    intros vx vy vz Hin HP.
    apply (Hsound t); [ apply (in_zitv3_sle3 s t _ _ _ Hst Hin) | exact HP ].
  - intro s. split; [ apply Hred | ].
    destruct (is_not_bot_zitv3 (f s)) eqn:E; [ | apply bot_is_leq_all_zitv3; exact E ].
    apply Hbest; [ apply Hnef; exact E | ].
    intros vx vy vz Hin HP.
    apply (Hsound (f s)); [ apply (Hsound s _ _ _ Hin HP) | exact HP ].
Qed.





  (* ===== Y corner brackets for floor (uniform over the sign of x) ===== *)
Lemma flo_ylo : forall s vy vz iz,
  1 <= vz -> leq_zinf (Fin 1) (lb iz) -> leq_zinf (lb iz) (Fin vz) -> leq_zinf (Fin vz) (ub iz) ->
  leq_zinf (lb (x s)) (Fin (vy / vz)) ->
  leq_zinf (min_zinf (mul_zinf (lb (x s)) (lb iz)) (mul_zinf (lb (x s)) (ub iz))) (Fin vy).
Proof.
  intros s vy vz iz Hvz Hz1 Hzl Hzu Hxl.
  destruct (lb iz) as [zl| |]; cbn in Hz1, Hzl; try contradiction.
  destruct (lb (x s)) as [a| |] eqn:Ex; cbn in Hxl; try contradiction.
  - pose proof (floor_lb a vy vz ltac:(lia) Hxl) as Hb.  (* a*vz <= vy *)
    destruct (ub iz) as [zu| |]; cbn in Hzu; try contradiction.
    + cbn. destruct (Z.le_gt_cases 0 a) as [Ha|Ha].
      * pose proof (Z.le_min_l (a*zl) (a*zu)). nia.
      * pose proof (Z.le_min_r (a*zl) (a*zu)). nia.
    + destruct (Z.lt_trichotomy a 0) as [Ha|[Ha|Ha]].
      * rewrite mul_zinf_fn by lia. cbn. exact I.
      * subst a. cbn. nia.
      * rewrite mul_zinf_fp by lia. cbn. nia.
  - rewrite mul_zinf_ninf_fp by lia. cbn. exact I.
Qed.



Lemma flo_yhi : forall s vy vz iz,
  1 <= vz -> leq_zinf (Fin 1) (lb iz) -> leq_zinf (lb iz) (Fin vz) -> leq_zinf (Fin vz) (ub iz) ->
  leq_zinf (Fin (vy / vz)) (ub (x s)) ->
  leq_zinf (Fin vy) (max_zinf (addk_zinf (mul_zinf (addk_zinf (ub (x s)) 1) (lb iz)) (-1))
                     (addk_zinf (mul_zinf (addk_zinf (ub (x s)) 1) (ub iz)) (-1))).
Proof.
  intros s vy vz iz Hvz Hz1 Hzl Hzu Hxu.
  destruct (lb iz) as [zl| |]; cbn in Hz1, Hzl; try contradiction.
  destruct (ub (x s)) as [b| |] eqn:Ex; cbn in Hxu; try contradiction.
  - pose proof (floor_ub b vy vz ltac:(lia) Hxu) as Hb.  (* vy <= (b+1)*vz-1 *)
    destruct (ub iz) as [zu| |]; cbn in Hzu; try contradiction.
    + cbn [addk_zinf mul_zinf]. cbn. destruct (Z.le_gt_cases 0 (b+1)) as [Hk|Hk].
      * pose proof (Z.le_max_r (b + 1 * zl + -1)%Z (b + 1 * zu + -1)%Z). nia.
      * pose proof (Z.le_max_l (b + 1 * zl + -1)%Z (b + 1 * zu + -1)%Z). nia.
    + cbn [addk_zinf]. destruct (Z.lt_trichotomy (b+1) 0) as [Hk|[Hk|Hk]].
      * rewrite mul_zinf_fn by lia. cbn [addk_zinf]. cbn. nia.
      * replace (b + 1) with 0 by lia. cbn. nia.
      * rewrite mul_zinf_fp by lia. cbn [addk_zinf]. cbn. exact I.
  - cbn [addk_zinf]. rewrite mul_zinf_pinf_fp by lia. cbn [addk_zinf]. cbn. exact I.
Qed.

(* ===== floor Z-step membership (whole 4-way if, bot_zitv => contradiction) ===== *)
Lemma flo_z1_mem : forall s vy vz z0,
  1 <= vz -> leq_zinf (lb z0) (Fin vz) -> leq_zinf (Fin vz) (ub z0) ->
  leq_zinf (lb (x s)) (Fin (vy / vz)) -> leq_zinf (Fin vy) (ub (y s)) ->
  in_zitv (if ispos_zinf (lb (x s))
        then ZItv (lb z0) (min_zinf (ub z0) (fdiv_zinf (ub (y s)) (lb (x s))))
        else if negb (iszero_zinf (lb (x s)))
             then ZItv (max_zinf (lb z0) (cdiv_zinf (ub (y s)) (lb (x s)))) (ub z0)
             else if isneg_zinf (ub (y s)) then bot_zitv else z0) vz.
Proof.
  intros s vy vz z0 Hvz Hz0l Hz0u Hxl Hyu.
  destruct (ispos_zinf (lb (x s))) eqn:Ezp.
  - (* hi-narrow *)
    apply contains_narrow_hi; [exact Hz0l | exact Hz0u | ].
    destruct (lb (x s)) as [a| |] eqn:Ex; cbn in Ezp, Hxl; try discriminate; try contradiction.
    apply Z.ltb_lt in Ezp. pose proof (floor_lb a vy vz ltac:(lia) Hxl) as Hb.
    destruct (ub (y s)) as [u| |] eqn:Ey; cbn in Hyu; try contradiction.
    + cbn [fdiv_zinf]. cbn. apply F1; lia.
    + cbn [fdiv_zinf]. rewrite (proj2 (Z.ltb_lt 0 a) Ezp). exact I.
  - destruct (iszero_zinf (lb (x s))) eqn:Ez; cbn [negb].
    + (* iszero_zinf true : lo x = 0 *)
      destruct (lb (x s)) as [a| |] eqn:Ex; cbn in Ez; try discriminate.
      apply Z.eqb_eq in Ez. subst a. cbn in Hxl. (* 0 <= vy/vz *)
      destruct (isneg_zinf (ub (y s))) eqn:Eyn.
      * (* bot_zitv : no solution *)
        exfalso.
        destruct (ub (y s)) as [u| |] eqn:Ey; cbn in Eyn, Hyu; try discriminate; try contradiction.
        apply Z.ltb_lt in Eyn. (* u < 0, vy <= u *)
        pose proof (Z.mul_div_le vy vz ltac:(lia)). nia.
      * exact (conj Hz0l Hz0u).
    + (* lo-narrow : lo x < 0 or Ninf *)
      apply contains_narrow_lo; [exact Hz0l | exact Hz0u | ].
      destruct (lb (x s)) as [a| |] eqn:Ex; cbn in Ezp, Ez, Hxl; try discriminate.
      * (* Fin a, a < 0 *)
        apply Z.ltb_ge in Ezp. apply Z.eqb_neq in Ez.
        pose proof (floor_lb a vy vz ltac:(lia) Hxl) as Hb.
        destruct (ub (y s)) as [u| |] eqn:Ey; cbn in Hyu; try contradiction.
        -- cbn [cdiv_zinf]. cbn. apply C1; [lia | nia].
        -- cbn [cdiv_zinf]. rewrite (proj2 (Z.ltb_ge 0 a) ltac:(lia)). exact I.
      * (* Ninf : bound 0 or 1 <= vz *)
        destruct (ub (y s)) as [u| |] eqn:Ey; cbn in Hyu; try contradiction.
        -- cbn [cdiv_zinf]. destruct (u <? 0); cbn; lia.
        -- cbn [cdiv_zinf]. cbn; lia.
Qed.

Lemma flo_z2_mem : forall s vy vz z0,
  1 <= vz -> leq_zinf (lb z0) (Fin vz) -> leq_zinf (Fin vz) (ub z0) ->
  leq_zinf (Fin (vy / vz)) (ub (x s)) -> leq_zinf (lb (y s)) (Fin vy) ->
  in_zitv (if geq0_zinf (ub (x s))
        then ZItv (max_zinf (lb z0) (cdiv_zinf (addk_zinf (lb (y s)) 1) (addk_zinf (ub (x s)) 1))) (ub z0)
        else if negb (eqm1_zinf (ub (x s)))
             then ZItv (lb z0) (min_zinf (ub z0) (fdiv_zinf (addk_zinf (lb (y s)) 1) (addk_zinf (ub (x s)) 1)))
             else if geq0_zinf (lb (y s)) then bot_zitv else z0) vz.
Proof.
  intros s vy vz z0 Hvz Hz0l Hz0u Hxu Hyl.
  destruct (geq0_zinf (ub (x s))) eqn:Ezg.
  - (* lo-narrow *)
    apply contains_narrow_lo; [exact Hz0l | exact Hz0u | ].
    destruct (ub (x s)) as [b| |] eqn:Ex; cbn in Ezg, Hxu; try discriminate; try contradiction.
    + apply Z.leb_le in Ezg. pose proof (floor_ub b vy vz ltac:(lia) Hxu) as Hb.
      destruct (lb (y s)) as [l| |] eqn:Ey; cbn in Hyl; try contradiction.
      * cbn [addk_zinf cdiv_zinf]. cbn. apply CC1; lia.
      * cbn [addk_zinf cdiv_zinf]. rewrite (proj2 (Z.ltb_lt 0 (b+1)) ltac:(lia)). exact I.
    + (* Pinf *)
      cbn [addk_zinf].
      destruct (lb (y s)) as [l| |] eqn:Ey; cbn in Hyl; try contradiction.
      * cbn [addk_zinf cdiv_zinf]. destruct (0 <? l + 1); cbn; lia.
      * cbn [addk_zinf cdiv_zinf]. cbn; lia.
  - destruct (eqm1_zinf (ub (x s))) eqn:Ee; cbn [negb].
    + (* eqm1_zinf true : hi x = -1 *)
      destruct (ub (x s)) as [b| |] eqn:Ex; cbn in Ee; try discriminate.
      apply Z.eqb_eq in Ee. subst b. cbn in Hxu. (* vy/vz <= -1 *)
      destruct (geq0_zinf (lb (y s))) eqn:Eyl.
      * (* bot_zitv : no solution *)
        exfalso.
        destruct (lb (y s)) as [l| |] eqn:Ey; cbn in Eyl, Hyl; try discriminate; try contradiction.
        apply Z.leb_le in Eyl. (* 0 <= l <= vy *)
        pose proof (Z.div_pos vy vz ltac:(lia) ltac:(lia)). lia.
      * exact (conj Hz0l Hz0u).
    + (* hi-narrow : hi x < 0, != -1, or Ninf *)
      apply contains_narrow_hi; [exact Hz0l | exact Hz0u | ].
      destruct (ub (x s)) as [b| |] eqn:Ex; cbn in Ezg, Ee, Hxu; try discriminate; try contradiction.
      * (* Fin b, b < 0, b <> -1 *)
        apply Z.leb_gt in Ezg. apply Z.eqb_neq in Ee.
        pose proof (floor_ub b vy vz ltac:(lia) Hxu) as Hb.
        destruct (lb (y s)) as [l| |] eqn:Ey; cbn in Hyl; try contradiction.
        -- cbn [addk_zinf fdiv_zinf]. cbn. apply FN1; [lia | nia].
        -- cbn [addk_zinf fdiv_zinf]. rewrite (proj2 (Z.ltb_ge 0 (b+1)) ltac:(lia)). exact I.
Qed.

(* ===== positivity of the narrowed z (lo stays >= 1) ===== *)
Lemma flo_z1_pos : forall s z0, leq_zinf (Fin 1) (lb z0) ->
  leq_zinf (Fin 1) (lb (if ispos_zinf (lb (x s))
        then ZItv (lb z0) (min_zinf (ub z0) (fdiv_zinf (ub (y s)) (lb (x s))))
        else if negb (iszero_zinf (lb (x s)))
             then ZItv (max_zinf (lb z0) (cdiv_zinf (ub (y s)) (lb (x s)))) (ub z0)
             else if isneg_zinf (ub (y s)) then bot_zitv else z0)).
Proof.
  intros s z0 H.
  destruct (ispos_zinf (lb (x s))); [cbn [lb]; exact H | ].
  destruct (iszero_zinf (lb (x s))); cbn [negb].
  - destruct (isneg_zinf (ub (y s))); [cbn; exact I | cbn [lb]; exact H].
  - cbn [lb]. eapply leq_zinf_trans; [exact H | apply leq_zinf_max_zinf_l].
Qed.

Lemma flo_z2_pos : forall s z0, leq_zinf (Fin 1) (lb z0) ->
  leq_zinf (Fin 1) (lb (if geq0_zinf (ub (x s))
        then ZItv (max_zinf (lb z0) (cdiv_zinf (addk_zinf (lb (y s)) 1) (addk_zinf (ub (x s)) 1))) (ub z0)
        else if negb (eqm1_zinf (ub (x s)))
             then ZItv (lb z0) (min_zinf (ub z0) (fdiv_zinf (addk_zinf (lb (y s)) 1) (addk_zinf (ub (x s)) 1)))
             else if geq0_zinf (lb (y s)) then bot_zitv else z0)).
Proof.
  intros s z0 H.
  destruct (geq0_zinf (ub (x s))); [cbn [lb]; eapply leq_zinf_trans; [exact H | apply leq_zinf_max_zinf_l] | ].
  destruct (eqm1_zinf (ub (x s))); cbn [negb].
  - destruct (geq0_zinf (lb (y s))); [cbn; exact I | cbn [lb]; exact H].
  - cbn [lb]; exact H.
Qed.



Lemma in_neg_xz_zitv3 : forall t a b c, in_zitv3 t a b c -> in_zitv3 (neg_xz_zitv3 t) (- a) b (- c).
Proof.
  intros t a b c (Hx & Hy & Hz).
  unfold neg_xz_zitv3, in_zitv3; cbn [x y z].
  split; [apply contains_mirror; exact Hx | split; [exact Hy | apply contains_mirror; exact Hz]].
Qed.




Lemma in_sjoin3_l : forall a b vx vy vz, in_zitv3 a vx vy vz -> in_zitv3 (join_nobot_zitv3 a b) vx vy vz.
Proof.
  intros a b vx vy vz (Hx & Hy & Hz). unfold join_nobot_zitv3, in_zitv3; cbn [x y z].
  split; [apply contains_ijoin_l; exact Hx | split; apply contains_ijoin_l; assumption].
Qed.
Lemma in_sjoin3_r : forall a b vx vy vz, in_zitv3 b vx vy vz -> in_zitv3 (join_nobot_zitv3 a b) vx vy vz.
Proof.
  intros a b vx vy vz (Hx & Hy & Hz). unfold join_nobot_zitv3, in_zitv3; cbn [x y z].
  split; [apply contains_ijoin_r; exact Hx | split; apply contains_ijoin_r; assumption].
Qed.

Lemma in_join4_l : forall pos neg vx vy vz,
  in_zitv3 pos vx vy vz -> in_zitv3 (join_zitv3 pos neg) vx vy vz.
Proof.
  intros pos neg vx vy vz H. unfold join_zitv3.
  rewrite (nonempty_is_not_bot_zitv3 _ _ _ _ H). cbn [negb].
  destruct (is_not_bot_zitv3 neg); cbn [negb].
  - apply in_sjoin3_l; exact H.
  - exact H.
Qed.
Lemma in_join4_r : forall pos neg vx vy vz,
  in_zitv3 neg vx vy vz -> in_zitv3 (join_zitv3 pos neg) vx vy vz.
Proof.
  intros pos neg vx vy vz H. unfold join_zitv3.
  destruct (negb (is_not_bot_zitv3 pos)) eqn:Ep.
  - exact H.
  - rewrite (nonempty_is_not_bot_zitv3 _ _ _ _ H). cbn [negb]. apply in_sjoin3_r; exact H.
Qed.

Lemma in_mir_yz : forall t a b c, in_zitv3 t a b c -> in_zitv3 (neg_yz_zitv3 t) a (- b) (- c).
Proof.
  intros t a b c (Hx & Hy & Hz).
  unfold neg_yz_zitv3, in_zitv3; cbn [x y z].
  split; [exact Hx | split; [apply contains_mirror; exact Hy | apply contains_mirror; exact Hz]].
Qed.


Lemma in_neg_xy : forall t a b c, in_zitv3 t a b c -> in_zitv3 (neg_xy_zitv3 t) (- a) (- b) c.
Proof.
  intros t a b c (Hx & Hy & Hz).
  unfold neg_xy_zitv3, in_zitv3; cbn [x y z].
  split; [apply contains_mirror; exact Hx | split; [apply contains_mirror; exact Hy | exact Hz]].
Qed.

Lemma ne_mir_xz : forall s, is_not_bot_zitv3 (neg_xz_zitv3 s) = is_not_bot_zitv3 s.
Proof.
  intros s. unfold is_not_bot_zitv3, neg_xz_zitv3; cbn [x y z].
  rewrite !isbot_mirror. reflexivity.
Qed.



Lemma sle3_mir_xz : forall a b, leq_zitv3 (neg_xz_zitv3 a) (neg_xz_zitv3 b) <-> leq_zitv3 a b.
Proof.
  intros a b. unfold leq_zitv3. rewrite (ne_mir_xz a).
  unfold neg_xz_zitv3; cbn [x y z]. rewrite !leq_zitv_mirror. tauto.
Qed.




Lemma mir_xz_invol : forall s, neg_xz_zitv3 (neg_xz_zitv3 s) = s.
Proof.
  intros [ix iy iz]. unfold neg_xz_zitv3; cbn [x y z].
  rewrite !mirror_i_invol. reflexivity.
Qed.

Lemma sjoin3_lub : forall a b t,
  is_not_bot_zitv3 a = true -> is_not_bot_zitv3 b = true ->
  leq_zitv3 a t -> leq_zitv3 b t -> leq_zitv3 (join_nobot_zitv3 a b) t.
Proof.
  intros a b t Ea Eb Ha Hb.
  destruct (not_bot_zitv3_distributes_cw a Ea) as (Eax & Eay & Eaz).
  destruct (not_bot_zitv3_distributes_cw b Eb) as (Ebx & Eby & Ebz).
  apply (leq_zitv3_nobot_inv a t Ea) in Ha as (Hax & Hay & Haz).
  apply (leq_zitv3_nobot_inv b t Eb) in Hb as (Hbx & Hby & Hbz).
  apply leq_zitv3_intro; unfold join_nobot_zitv3; cbn [x y z]; apply ijoin_leq_zitv; assumption.
Qed.


Lemma join4_sle_cases : forall pos neg t,
  (is_not_bot_zitv3 pos = true -> leq_zitv3 pos t) ->
  (is_not_bot_zitv3 neg = true -> leq_zitv3 neg t) ->
  is_not_bot_zitv3 (join_zitv3 pos neg) = true ->
  leq_zitv3 (join_zitv3 pos neg) t.
Proof.
  intros pos neg t Hp Hn Hne. unfold join_zitv3 in *.
  destruct (is_not_bot_zitv3 pos) eqn:Ep; cbn [negb] in *.
  - destruct (is_not_bot_zitv3 neg) eqn:En; cbn [negb] in *.
    + apply sjoin3_lub; [exact Ep | exact En | apply Hp; reflexivity | apply Hn; reflexivity].
    + apply Hp; reflexivity.
  - apply Hn; exact Hne.
Qed.

Lemma in_mir_xz_inv : forall s vx vy vz,
  in_zitv3 (neg_xz_zitv3 s) vx vy vz -> in_zitv3 s (- vx) vy (- vz).
Proof.
  intros s vx vy vz H. pose proof (in_neg_xz_zitv3 (neg_xz_zitv3 s) vx vy vz H) as H2.
  rewrite mir_xz_invol in H2. exact H2.
Qed.

(* Lemma not_bot_zitv3_distributes_cw : forall s, is_not_bot_zitv3 s = true ->
  is_not_bot_zitv (x s) = true /\ is_not_bot_zitv (y s) = true /\ is_not_bot_zitv (z s) = true.
Proof.
  intros s H. unfold is_not_bot_zitv3 in H.
  apply andb_true_iff in H as [H Hz]. apply andb_true_iff in H as [Hx Hy]. auto.
Qed. *)

Lemma ne_mir_yz : forall s, is_not_bot_zitv3 (neg_yz_zitv3 s) = is_not_bot_zitv3 s.
Proof.
  intros s. unfold is_not_bot_zitv3, neg_yz_zitv3; cbn [x y z].
  rewrite !isbot_mirror. reflexivity.
Qed.





Lemma sle3_mir_yz : forall a b, leq_zitv3 (neg_yz_zitv3 a) (neg_yz_zitv3 b) <-> leq_zitv3 a b.
Proof.
  intros a b. unfold leq_zitv3. rewrite (ne_mir_yz a).
  unfold neg_yz_zitv3; cbn [x y z]. rewrite !leq_zitv_mirror. tauto.
Qed.

Lemma mir_yz_invol : forall s, neg_yz_zitv3 (neg_yz_zitv3 s) = s.
Proof.
  intros [ix iy iz]. unfold neg_yz_zitv3; cbn [x y z]. rewrite !mirror_i_invol. reflexivity.
Qed.

Lemma in_mir_yz_inv : forall s vx vy vz,
  in_zitv3 (neg_yz_zitv3 s) vx vy vz -> in_zitv3 s vx (- vy) (- vz).
Proof.
  intros s vx vy vz H. pose proof (in_mir_yz (neg_yz_zitv3 s) vx vy vz H) as H2.
  rewrite mir_yz_invol in H2. exact H2.
Qed.


Lemma flo_z1_lo : forall s z0,
  leq_zinf (lb z0) (lb (if ispos_zinf (lb (x s))
        then ZItv (lb z0) (min_zinf (ub z0) (fdiv_zinf (ub (y s)) (lb (x s))))
        else if negb (iszero_zinf (lb (x s)))
             then ZItv (max_zinf (lb z0) (cdiv_zinf (ub (y s)) (lb (x s)))) (ub z0)
             else if isneg_zinf (ub (y s)) then bot_zitv else z0)).
Proof.
  intros s z0.
  destruct (ispos_zinf (lb (x s))); [cbn [lb]; apply leq_zinf_refl | ].
  destruct (iszero_zinf (lb (x s))); cbn [negb].
  - destruct (isneg_zinf (ub (y s))); [cbn; apply leq_zinf_Pinf | cbn [lb]; apply leq_zinf_refl].
  - cbn [lb]; apply leq_zinf_max_zinf_l.
Qed.

Lemma flo_z1_hi : forall s z0,
  leq_zinf (ub (if ispos_zinf (lb (x s))
        then ZItv (lb z0) (min_zinf (ub z0) (fdiv_zinf (ub (y s)) (lb (x s))))
        else if negb (iszero_zinf (lb (x s)))
             then ZItv (max_zinf (lb z0) (cdiv_zinf (ub (y s)) (lb (x s)))) (ub z0)
             else if isneg_zinf (ub (y s)) then bot_zitv else z0)) (ub z0).
Proof.
  intros s z0.
  destruct (ispos_zinf (lb (x s))); [cbn [ub]; apply leq_zinf_min_zinf_l | ].
  destruct (iszero_zinf (lb (x s))); cbn [negb].
  - destruct (isneg_zinf (ub (y s))); [cbn | cbn [ub]; apply leq_zinf_refl].
    destruct (ub z0); exact I.
  - cbn [ub]; apply leq_zinf_refl.
Qed.

Lemma flo_z2_lo : forall s z0,
  leq_zinf (lb z0) (lb (if geq0_zinf (ub (x s))
        then ZItv (max_zinf (lb z0) (cdiv_zinf (addk_zinf (lb (y s)) 1) (addk_zinf (ub (x s)) 1))) (ub z0)
        else if negb (eqm1_zinf (ub (x s)))
             then ZItv (lb z0) (min_zinf (ub z0) (fdiv_zinf (addk_zinf (lb (y s)) 1) (addk_zinf (ub (x s)) 1)))
             else if geq0_zinf (lb (y s)) then bot_zitv else z0)).
Proof.
  intros s z0.
  destruct (geq0_zinf (ub (x s))); [cbn [lb]; apply leq_zinf_max_zinf_l | ].
  destruct (eqm1_zinf (ub (x s))); cbn [negb].
  - destruct (geq0_zinf (lb (y s))); [cbn; apply leq_zinf_Pinf | cbn [lb]; apply leq_zinf_refl].
  - cbn [lb]; apply leq_zinf_refl.
Qed.

Lemma flo_z2_hi : forall s z0,
  leq_zinf (ub (if geq0_zinf (ub (x s))
        then ZItv (max_zinf (lb z0) (cdiv_zinf (addk_zinf (lb (y s)) 1) (addk_zinf (ub (x s)) 1))) (ub z0)
        else if negb (eqm1_zinf (ub (x s)))
             then ZItv (lb z0) (min_zinf (ub z0) (fdiv_zinf (addk_zinf (lb (y s)) 1) (addk_zinf (ub (x s)) 1)))
             else if geq0_zinf (lb (y s)) then bot_zitv else z0)) (ub z0).
Proof.
  intros s z0.
  destruct (geq0_zinf (ub (x s))); [cbn [ub]; apply leq_zinf_refl | ].
  destruct (eqm1_zinf (ub (x s))); cbn [negb].
  - destruct (geq0_zinf (lb (y s))); [cbn | cbn [ub]; apply leq_zinf_refl].
    destruct (ub z0); exact I.
  - cbn [ub]; apply leq_zinf_min_zinf_l.
Qed.


Lemma flo_Hband : forall s z0 z1 z2,
  is_not_bot_zitv (x s) = true -> is_not_bot_zitv (y s) = true ->
  z1 = (if ispos_zinf (lb (x s)) then ZItv (lb z0) (min_zinf (ub z0) (fdiv_zinf (ub (y s)) (lb (x s))))
        else if negb (iszero_zinf (lb (x s)))
             then ZItv (max_zinf (lb z0) (cdiv_zinf (ub (y s)) (lb (x s)))) (ub z0)
             else if isneg_zinf (ub (y s)) then bot_zitv else z0) ->
  z2 = (if geq0_zinf (ub (x s)) then ZItv (max_zinf (lb z1) (cdiv_zinf (addk_zinf (lb (y s)) 1) (addk_zinf (ub (x s)) 1))) (ub z1)
        else if negb (eqm1_zinf (ub (x s)))
             then ZItv (lb z1) (min_zinf (ub z1) (fdiv_zinf (addk_zinf (lb (y s)) 1) (addk_zinf (ub (x s)) 1)))
             else if geq0_zinf (lb (y s)) then bot_zitv else z1) ->
  is_not_bot_zitv z2 = true ->
  forall vz, 1 <= vz -> leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
  leq_zinf (fyminZ (lb (x s)) vz) (ub (y s)) /\ leq_zinf (lb (y s)) (fymaxZ (ub (x s)) vz).
Proof.
  intros s z0 z1 z2 Hx Hy Hz1 Hz2 E2 vz Hvz1 Hvlo Hvhi.
  pose proof (nonempty_bounds _ Hx) as [Hxlp Hxun].
  pose proof (nonempty_bounds _ Hy) as [Hylp Hyun].
  pose proof (nonempty_bounds _ E2) as [Hz2lp Hz2un].
  assert (Hlo12 : leq_zinf (lb z1) (lb z2)) by (rewrite Hz2; apply (flo_z2_lo s z1)).
  assert (Hhi12 : leq_zinf (ub z2) (ub z1)) by (rewrite Hz2; apply (flo_z2_hi s z1)).
  split.
  - destruct (lb (x s)) as [a| |] eqn:Exl; [ | congruence | ].
    2:{ cbn [fyminZ]. destruct (ub (y s)); exact I. }
    cbn [fyminZ].
    destruct (Z.lt_trichotomy a 0) as [Ha|[Ha|Ha]].
    + assert (Hzp : ispos_zinf (Fin a) = false) by (cbn; apply Z.ltb_ge; lia).
      assert (Hzz : iszero_zinf (Fin a) = false) by (cbn; apply Z.eqb_neq; lia).
      rewrite Hzp, Hzz in Hz1. cbn [negb] in Hz1.
      apply (flo_z1band_neg (ub (y s)) vz a Ha Hyun).
      eapply leq_zinf_trans; [ | eapply leq_zinf_trans; [exact Hlo12 | exact Hvlo] ].
      rewrite Hz1; cbn [lb]. apply leq_zinf_max_zinf_r.
    + subst a. assert (Hzp : ispos_zinf (Fin 0) = false) by reflexivity.
      assert (Hzz : iszero_zinf (Fin 0) = true) by reflexivity.
      rewrite Hzp, Hzz in Hz1. cbn [negb] in Hz1.
      destruct (isneg_zinf (ub (y s))) eqn:Eyn.
      * rewrite Hz1 in Hlo12. cbn [lb] in Hlo12.
        destruct (lb z2) as [m| |] eqn:Em; cbn in Hlo12; try contradiction; congruence.
      * destruct (ub (y s)) as [u| |] eqn:Ey; cbn in Eyn |- *.
        -- apply Z.ltb_ge in Eyn. lia.
        -- exact I.
        -- congruence.
    + assert (Hzp : ispos_zinf (Fin a) = true) by (cbn; apply Z.ltb_lt; lia).
      rewrite Hzp in Hz1.
      apply (z1band_pos (ub (y s)) vz a Ha Hyun).
      eapply leq_zinf_trans; [exact Hvhi | ]. eapply leq_zinf_trans; [exact Hhi12 | ].
      rewrite Hz1; cbn [ub]. apply leq_zinf_min_zinf_r.
  - destruct (ub (x s)) as [b| |] eqn:Exu; [ | | congruence ].
    2:{ cbn [fymaxZ]. destruct (lb (y s)); exact I. }
    cbn [fymaxZ].
    destruct (Z.lt_trichotomy b (-1)) as [Hb|[Hb|Hb]].
    + assert (Hzg : geq0_zinf (Fin b) = false) by (cbn; apply Z.leb_gt; lia).
      assert (Hze : eqm1_zinf (Fin b) = false) by (cbn; apply Z.eqb_neq; lia).
      rewrite Hzg, Hze in Hz2. cbn [negb] in Hz2.
      apply (flo_z2band_neg (lb (y s)) vz b Hb Hylp).
      eapply leq_zinf_trans; [exact Hvhi | ].
      rewrite Hz2; cbn [ub]. apply leq_zinf_min_zinf_r.
    + subst b. assert (Hzg : geq0_zinf (Fin (-1)) = false) by reflexivity.
      assert (Hze : eqm1_zinf (Fin (-1)) = true) by reflexivity.
      rewrite Hzg, Hze in Hz2. cbn [negb] in Hz2.
      destruct (geq0_zinf (lb (y s))) eqn:Eyl.
      * exfalso. rewrite Hz2 in E2. discriminate.
      * destruct (lb (y s)) as [l| |] eqn:Ey; cbn in Eyl |- *.
        -- apply Z.leb_gt in Eyl. lia.
        -- congruence.
        -- exact I.
    + assert (Hzg : geq0_zinf (Fin b) = true) by (cbn; apply Z.leb_le; lia).
      rewrite Hzg in Hz2.
      apply (z2band_pos (lb (y s)) vz b ltac:(lia) Hylp).
      eapply leq_zinf_trans; [ | exact Hvlo ].
      rewrite Hz2; cbn [lb]. apply leq_zinf_max_zinf_r.
Qed.



(* ================================================================== *)
(** ** (A) membership helpers for the y-slices                         *)
(* ================================================================== *)

Lemma contains_pos_y : forall s vx vy vz,
  in_zitv3 s vx vy vz -> 0 <= vy -> in_zitv3 (pos_y s) vx vy vz.
Proof.
  intros s vx vy vz (Hmx & Hmy & Hmz) Hy.
  destruct Hmy as [Hyl Hyu].
  unfold pos_y, in_zitv3, meet_zitv, in_zitv; cbn [x y z lb ub].
  split; [exact Hmx | split; [ | exact Hmz]].
  split.
  - apply max_zinf_lub; [exact Hyl | cbn; lia].
  - apply leq_zinf_min_zinf_glb; [exact Hyu | apply leq_zinf_Pinf].
Qed.

Lemma contains_pos_y_inv : forall s vx vy vz,
  in_zitv3 (pos_y s) vx vy vz -> in_zitv3 s vx vy vz /\ 0 <= vy.
Proof.
  intros s vx vy vz (Hmx & Hmy & Hmz).
  unfold pos_y, meet_zitv, in_zitv in *; cbn [x y z lb ub] in *.
  destruct Hmy as [Hyl Hyu].
  split.
  - unfold in_zitv3, in_zitv. split; [exact Hmx | split; [ | exact Hmz]].
    split.
    + eapply leq_zinf_trans; [apply leq_zinf_max_zinf_l | exact Hyl].
    + eapply leq_zinf_trans; [exact Hyu | apply leq_zinf_min_zinf_l].
  - assert (Hz0 : leq_zinf (Fin 0) (Fin vy)) by (eapply leq_zinf_trans; [apply leq_zinf_max_zinf_r | exact Hyl]).
    cbn in Hz0; exact Hz0.
Qed.

Lemma contains_neg_y : forall s vx vy vz,
  in_zitv3 s vx vy vz -> vy <= 0 -> in_zitv3 (neg_y s) vx vy vz.
Proof.
  intros s vx vy vz (Hmx & Hmy & Hmz) Hy.
  destruct Hmy as [Hyl Hyu].
  unfold neg_y, in_zitv3, meet_zitv, in_zitv; cbn [x y z lb ub].
  split; [exact Hmx | split; [ | exact Hmz]].
  split.
  - apply max_zinf_lub; [exact Hyl | exact I].
  - apply leq_zinf_min_zinf_glb; [exact Hyu | cbn; lia].
Qed.

Lemma contains_neg_y_inv : forall s vx vy vz,
  in_zitv3 (neg_y s) vx vy vz -> in_zitv3 s vx vy vz /\ vy <= 0.
Proof.
  intros s vx vy vz (Hmx & Hmy & Hmz).
  unfold neg_y, meet_zitv, in_zitv in *; cbn [x y z lb ub] in *.
  destruct Hmy as [Hyl Hyu].
  split.
  - unfold in_zitv3, in_zitv. split; [exact Hmx | split; [ | exact Hmz]].
    split.
    + eapply leq_zinf_trans; [apply leq_zinf_max_zinf_l | exact Hyl].
    + eapply leq_zinf_trans; [exact Hyu | apply leq_zinf_min_zinf_l].
  - assert (Hz0 : leq_zinf (Fin vy) (Fin 0)) by (eapply leq_zinf_trans; [exact Hyu | apply leq_zinf_min_zinf_r]).
    cbn in Hz0; exact Hz0.
Qed.


(* ================================================================== *)
(** ** (D) 4-way join lub combinator                                   *)
(* ================================================================== *)

Lemma geq_cw_implies_geq_join : forall a b c d t,
  (is_not_bot_zitv3 a = true -> leq_zitv3 a t) -> (is_not_bot_zitv3 b = true -> leq_zitv3 b t) ->
  (is_not_bot_zitv3 c = true -> leq_zitv3 c t) -> (is_not_bot_zitv3 d = true -> leq_zitv3 d t) ->
  is_not_bot_zitv3 (join_zitv3 a (join_zitv3 b (join_zitv3 c d))) = true ->
  leq_zitv3 (join_zitv3 a (join_zitv3 b (join_zitv3 c d))) t.
Proof.
  intros a b c d t Ha Hb Hc Hd Hne.
  apply join4_sle_cases; [exact Ha | | exact Hne].
  intro H1. apply join4_sle_cases; [exact Hb | | exact H1].
  intro H2. apply join4_sle_cases; [exact Hc | exact Hd | exact H2].
Qed.