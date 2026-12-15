(** * div4: the four division propagators with INFINITE bounds

    Rocq model of the C++ [ztdiv_4]/[zfdiv_4]/[zcdiv_4]/[zediv_4]
    (zinterval.hpp): one-pass slice decomposition.  Only two positive-slice
    solvers are needed ([fdiv_pos_z_zitv3] and [tdiv_pos_z_zitv3], mirroring the C++
    [zfdiv_pos]/[ztdiv_pos]); every other case reduces to them through the
    mirror identities
      trunc(y/z) = -trunc(y/(-z))        floor(y/z) = floor((-y)/(-z))
      ceil(y/z)  = -floor((-y)/z)        ceil(y/z)  = -floor(y/(-z))
    applied by mirroring the intervals of x, y and/or z ([neg_zitv], the C++
    [zmirror]).  The two slices are then joined ([join_zitv3]).

    Proved properties, following the paper's terminology:
      - soundness    : [z*div4_soundness]    (no solution is lost)
      - completeness : [z*div4_complete]     (a.k.a. optimality/best: the
        output is below every store containing the solutions), together with
        [z*div4_ne_feasible] (a non-empty output implies a solution exists),
        which extends completeness to infeasible inputs in the quotient
        lattice where all empty stores are identified with bottom.

    The zinf interval infrastructure ([zinf], [zitv], [zitv3], the
    infinity-aware helpers [addk_zinf]/[mul_zinf]/[fdiv_zinf]/[cdiv_zinf]) is reused from
    [fdiv3]. *)

From Stdlib Require Import ZArith Lia Bool.
From LalaInterval Require Import Concrete ZItv3.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(** ** The two positive-slice solvers                                  *)
(* ------------------------------------------------------------------ *)

(** Contracts x, y, z for x = fdiv(y, z) on the positive slice of z
    (z first met with [1, +oo]); mirrors the C++ [zfdiv_pos] line by line:
      Z: the feasible z form a contiguous range computed exactly from the
         band  fdiv(y, z) in [xl, xu]  <=>  y in [xl*z, (xu+1)*z - 1];
      Y: hull of the band endpoints over the narrowed z;
      X: 4-corner floor hull over the narrowed y, z. *)
Definition fdiv_pos_z_zitv3 (s : zitv3) : zitv3 :=
  let x := x s in let y := y s in
  let z := ZItv (max_zinf (lb (z s)) (Fin 1)) (ub (z s)) in
  if negb (is_not_bot_zitv z) then ZItv3 x y z else
  (* Z: x.lb * z <= y.ub *)
  let z :=
    if ispos_zinf (lb x) then ZItv (lb z) (min_zinf (ub z) (fdiv_zinf (ub y) (lb x)))
    else if negb (iszero_zinf (lb x)) then
      ZItv (max_zinf (lb z) (cdiv_zinf (ub y) (lb x))) (ub z)
    else if isneg_zinf (ub y) then bot_zitv else z in
  (* Z: (x.ub + 1) * z >= y.lb + 1 *)
  let z :=
    if geq0_zinf (ub x) then
      ZItv (max_zinf (lb z) (cdiv_zinf (addk_zinf (lb y) 1) (addk_zinf (ub x) 1))) (ub z)
    else if negb (eqm1_zinf (ub x)) then
      ZItv (lb z) (min_zinf (ub z) (fdiv_zinf (addk_zinf (lb y) 1) (addk_zinf (ub x) 1)))
    else if geq0_zinf (lb y) then bot_zitv else z in
  if negb (is_not_bot_zitv z) then ZItv3 x y z else
  (* Y: hull of [x.lb*z, (x.ub+1)*z - 1] over the narrowed z *)
  let y := ZItv
    (max_zinf (lb y) (min_zinf (mul_zinf (lb x) (lb z)) (mul_zinf (lb x) (ub z))))
    (min_zinf (ub y) (max_zinf (addk_zinf (mul_zinf (addk_zinf (ub x) 1) (lb z)) (-1))
                        (addk_zinf (mul_zinf (addk_zinf (ub x) 1) (ub z)) (-1)))) in
  if negb (is_not_bot_zitv y) then ZItv3 x y z else
  (* X: 4-corner hull of fdiv(y, z) *)
  let x := ZItv
    (max_zinf (lb x) (min_zinf (min_zinf (fdiv_zinf (lb y) (lb z)) (fdiv_zinf (lb y) (ub z)))
                        (min_zinf (fdiv_zinf (ub y) (lb z)) (fdiv_zinf (ub y) (ub z)))))
    (min_zinf (ub x) (max_zinf (max_zinf (fdiv_zinf (lb y) (lb z)) (fdiv_zinf (lb y) (ub z)))
                        (max_zinf (fdiv_zinf (ub y) (lb z)) (fdiv_zinf (ub y) (ub z))))) in
  ZItv3 x y z.

Definition fdiv_zitv3 (s : zitv3) : zitv3 :=
  if negb (is_not_bot_zitv3 s) then s
  else join_zitv3 (fdiv_pos_z_zitv3 s) (neg_yz_zitv3 (fdiv_pos_z_zitv3 (neg_yz_zitv3 s))).

Definition cdiv_zitv3 (s : zitv3) : zitv3 :=
  if negb (is_not_bot_zitv3 s) then s
  else join_zitv3 (neg_xy_zitv3 (fdiv_pos_z_zitv3 (neg_xy_zitv3 s))) (neg_xz_zitv3 (fdiv_pos_z_zitv3 (neg_xz_zitv3 s))).

Definition ediv_zitv3 (s : zitv3) : zitv3 :=
  if negb (is_not_bot_zitv3 s) then s
  else join_zitv3 (fdiv_pos_z_zitv3 s) (neg_xz_zitv3 (fdiv_pos_z_zitv3 (neg_xz_zitv3 s))).

(* ------------------------------------------------------------------ *)
(** ** Positive-slice theorems (the proof core)

    Everything below reduces to these six statements about the two
    positive-slice solvers, restricted to the solutions with vz >= 1. *)
(* ------------------------------------------------------------------ *)

Definition slice_feasible (P : Z -> Z -> Z -> Prop) (s : zitv3) : Prop :=
  exists vx vy vz, in_zitv3 s vx vy vz /\ P vx vy vz /\ 1 <= vz.
Definition slice_contains (P : Z -> Z -> Z -> Prop) (s t : zitv3) : Prop :=
  forall vx vy vz, in_zitv3 s vx vy vz -> P vx vy vz -> 1 <= vz ->
  in_zitv3 t vx vy vz.





Theorem fdiv_pos_z_zitv3_soundness : forall s vx vy vz,
  in_zitv3 s vx vy vz -> fdiv_rel vx vy vz -> 1 <= vz ->
  in_zitv3 (fdiv_pos_z_zitv3 s) vx vy vz.
Proof.
  intros s vx vy vz Hin Hsol Hvz1.
  destruct Hin as (Hmx & Hmy & Hmz).
  destruct Hsol as [Hnz Hq]. subst vx.
  destruct Hmx as [Hxl Hxu]; destruct Hmy as [Hyl Hyu]; destruct Hmz as [Hzl0 Hzu0].
  unfold fdiv_pos_z_zitv3; cbv zeta.
  match goal with |- context[is_not_bot_zitv ?Z] => remember Z as z0 eqn:Hz0 end.
  assert (Hmz0l : leq_zinf (lb z0) (Fin vz)) by (rewrite Hz0; cbn [lb]; apply max_zinf_lub; [exact Hzl0 | cbn; lia]).
  assert (Hmz0u : leq_zinf (Fin vz) (ub z0)) by (rewrite Hz0; cbn [ub]; exact Hzu0).
  assert (Hlz0 : leq_zinf (Fin 1) (lb z0)) by (rewrite Hz0; cbn [lb]; apply leq_zinf_max_zinf_r).
  destruct (negb (is_not_bot_zitv z0)) eqn:E0.
  { split; [exact (conj Hxl Hxu) | split; [exact (conj Hyl Hyu) | exact (conj Hmz0l Hmz0u)]]. }
  match goal with |- context[if ispos_zinf (lb (x s)) then ?A else ?B] =>
    remember (if ispos_zinf (lb (x s)) then A else B) as z1 eqn:Hz1 end.
  assert (Hmz1 : in_zitv z1 vz) by
    (rewrite Hz1; apply (flo_z1_mem s vy vz z0); [exact Hvz1|exact Hmz0l|exact Hmz0u|exact Hxl|exact Hyu]).
  assert (Hlz1 : leq_zinf (Fin 1) (lb z1)) by (rewrite Hz1; apply flo_z1_pos; exact Hlz0).
  destruct Hmz1 as [Hmz1l Hmz1u].
  match goal with |- context[if geq0_zinf (ub (x s)) then ?A else ?B] =>
    remember (if geq0_zinf (ub (x s)) then A else B) as z2 eqn:Hz2 end.
  assert (Hmz2 : in_zitv z2 vz) by
    (rewrite Hz2; apply (flo_z2_mem s vy vz z1); [exact Hvz1|exact Hmz1l|exact Hmz1u|exact Hxu|exact Hyl]).
  assert (Hlz2 : leq_zinf (Fin 1) (lb z2)) by (rewrite Hz2; apply flo_z2_pos; exact Hlz1).
  destruct Hmz2 as [Hmz2l Hmz2u].
  destruct (negb (is_not_bot_zitv z2)) eqn:E2.
  { split; [exact (conj Hxl Hxu) | split; [exact (conj Hyl Hyu) | exact (conj Hmz2l Hmz2u)]]. }
  match goal with |- context[is_not_bot_zitv ?Y] => remember Y as yF eqn:HyF end.
  assert (Hmy : in_zitv yF vy).
  { rewrite HyF. apply contains_narrow_both.
    - exact Hyl.
    - exact Hyu.
    - apply (flo_ylo s vy vz z2); [exact Hvz1|exact Hlz2|exact Hmz2l|exact Hmz2u|exact Hxl].
    - apply (flo_yhi s vy vz z2); [exact Hvz1|exact Hlz2|exact Hmz2l|exact Hmz2u|exact Hxu]. }
  destruct Hmy as [HmyL HmyU].
  destruct (negb (is_not_bot_zitv yF)) eqn:EY.
  { split; [exact (conj Hxl Hxu) | split; [exact (conj HmyL HmyU) | exact (conj Hmz2l Hmz2u)]]. }
  split.
  - apply contains_narrow_both.
    + exact Hxl.
    + exact Hxu.
    + eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l | ].
      apply (flo_xlo (lb yF) (lb z2) (ub z2)); [exact HmyL|exact Hlz2|exact Hmz2l|exact Hmz2u].
    + eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_r ].
      apply (flo_xhi (ub yF) (lb z2) (ub z2)); [exact HmyU|exact Hlz2|exact Hmz2l|exact Hmz2u].
  - split; [exact (conj HmyL HmyU) | exact (conj Hmz2l Hmz2u)].
Qed.





Theorem fdiv_zitv3_soundness : forall s vx vy vz,
  in_zitv3 s vx vy vz -> fdiv_rel vx vy vz -> in_zitv3 (fdiv_zitv3 s) vx vy vz.
Proof.
  intros s vx vy vz Hin Hsol.
  assert (Hne : is_not_bot_zitv3 s = true) by (eapply nonempty_is_not_bot_zitv3; exact Hin).
  unfold fdiv_zitv3. rewrite Hne. cbn [negb].
  destruct Hsol as [Hnz Hq].
  destruct (Z.lt_total vz 0) as [Hisneg_zinf | [Hz0 | Hispos_zinf]].
  - (* vz <= -1 : negative slice via neg_yz_zitv3 *)
    apply in_join4_r.
    assert (Hmir : in_zitv3 (neg_yz_zitv3 s) vx (- vy) (- vz)) by (apply in_mir_yz; exact Hin).
    assert (Hsmir : fdiv_rel vx (- vy) (- vz)).
    { split; [lia | ]. rewrite Hq. rewrite Z.div_opp_opp by lia. reflexivity. }
    pose proof (fdiv_pos_z_zitv3_soundness (neg_yz_zitv3 s) vx (- vy) (- vz) Hmir Hsmir ltac:(lia)) as Hp.
    pose proof (in_mir_yz (fdiv_pos_z_zitv3 (neg_yz_zitv3 s)) vx (- vy) (- vz) Hp) as Hback.
    rewrite !Z.opp_involutive in Hback. exact Hback.
  - exfalso; apply Hnz; exact Hz0.
  - (* vz >= 1 : positive slice directly *)
    apply in_join4_l.
    apply fdiv_pos_z_zitv3_soundness; [exact Hin | split; [exact Hnz | exact Hq] | lia].
Qed.

(* ================================================================== *)
(** Support lemmas for the ceiling / Euclidean soundness proofs:
    [neg_xy_zitv3] membership and the floor identity (-a)/b = a/(-b) *)
(* ================================================================== *)




Theorem cdiv_zitv3_soundness : forall s vx vy vz,
  in_zitv3 s vx vy vz -> cdiv_rel vx vy vz -> in_zitv3 (cdiv_zitv3 s) vx vy vz.
Proof.
  intros s vx vy vz Hin Hcsol.
  assert (Hne : is_not_bot_zitv3 s = true) by (eapply nonempty_is_not_bot_zitv3; exact Hin).
  unfold cdiv_zitv3. rewrite Hne. cbn [negb].
  destruct Hcsol as [Hnz Hq]. unfold cdiv in Hq.
  destruct (Z.lt_total vz 0) as [Hisneg_zinf | [Hz0 | Hispos_zinf]].
  - (* vz <= -1 : ceil(y/z) = -floor(y/(-z)) via neg_xz_zitv3 *)
    apply in_join4_r.
    assert (Hmir : in_zitv3 (neg_xz_zitv3 s) (- vx) vy (- vz)) by (apply in_neg_xz_zitv3; exact Hin).
    assert (Hsmir : fdiv_rel (- vx) vy (- vz)).
    { split; [lia | ]. rewrite Hq. rewrite Z.opp_involutive. apply div_opp_num_den; lia. }
    pose proof (fdiv_pos_z_zitv3_soundness (neg_xz_zitv3 s) (- vx) vy (- vz) Hmir Hsmir ltac:(lia)) as Hp.
    pose proof (in_neg_xz_zitv3 (fdiv_pos_z_zitv3 (neg_xz_zitv3 s)) (- vx) vy (- vz) Hp) as Hb.
    rewrite !Z.opp_involutive in Hb. exact Hb.
  - exfalso; apply Hnz; exact Hz0.
  - (* vz >= 1 : ceil(y/z) = -floor((-y)/z) via neg_xy_zitv3 *)
    apply in_join4_l.
    assert (Hmir : in_zitv3 (neg_xy_zitv3 s) (- vx) (- vy) vz) by (apply in_neg_xy; exact Hin).
    assert (Hsmir : fdiv_rel (- vx) (- vy) vz).
    { split; [lia | ]. rewrite Hq. lia. }
    pose proof (fdiv_pos_z_zitv3_soundness (neg_xy_zitv3 s) (- vx) (- vy) vz Hmir Hsmir ltac:(lia)) as Hp.
    pose proof (in_neg_xy (fdiv_pos_z_zitv3 (neg_xy_zitv3 s)) (- vx) (- vy) vz Hp) as Hb.
    rewrite !Z.opp_involutive in Hb. exact Hb.
Qed.

Theorem ediv_zitv3_soundness : forall s vx vy vz,
  in_zitv3 s vx vy vz -> ediv_rel vx vy vz -> in_zitv3 (ediv_zitv3 s) vx vy vz.
Proof.
  intros s vx vy vz Hin Hesol.
  assert (Hne : is_not_bot_zitv3 s = true) by (eapply nonempty_is_not_bot_zitv3; exact Hin).
  unfold ediv_zitv3. rewrite Hne. cbn [negb].
  destruct Hesol as [Hnz Hq].
  destruct (Z.lt_total vz 0) as [Hisneg_zinf | [Hz0 | Hispos_zinf]].
  - (* vz <= -1 : ediv = ceil = -floor(y/(-z)) via neg_xz_zitv3 *)
    rewrite (proj2 (Z.ltb_ge 0 vz) ltac:(lia)) in Hq.  (* 0<?vz = false -> vx = cdiv vy vz *)
    unfold cdiv in Hq.
    apply in_join4_r.
    assert (Hmir : in_zitv3 (neg_xz_zitv3 s) (- vx) vy (- vz)) by (apply in_neg_xz_zitv3; exact Hin).
    assert (Hsmir : fdiv_rel (- vx) vy (- vz)).
    { split; [lia | ]. rewrite Hq. rewrite Z.opp_involutive. apply div_opp_num_den; lia. }
    pose proof (fdiv_pos_z_zitv3_soundness (neg_xz_zitv3 s) (- vx) vy (- vz) Hmir Hsmir ltac:(lia)) as Hp.
    pose proof (in_neg_xz_zitv3 (fdiv_pos_z_zitv3 (neg_xz_zitv3 s)) (- vx) vy (- vz) Hp) as Hb.
    rewrite !Z.opp_involutive in Hb. exact Hb.
  - exfalso; apply Hnz; exact Hz0.
  - (* vz >= 1 : ediv = floor = y/z, positive slice directly *)
    rewrite (proj2 (Z.ltb_lt 0 vz) ltac:(lia)) in Hq.  (* 0<?vz = true -> vx = vy/vz *)
    apply in_join4_l.
    apply fdiv_pos_z_zitv3_soundness; [exact Hin | split; [exact Hnz | exact Hq] | lia].
Qed.



(* ------------------------------------------------------------------ *)
(** ** Completeness (best abstract transformer)                        *)
(* ------------------------------------------------------------------ *)

(* ================================================================== *)
(** Support lemmas for the completeness / feasibility theorems:
    mirroring on the interval order, the bottom-absorbing join as a
    lub, and the reductions to the positive-slice bricks. *)
(* ================================================================== *)





(* ===== join_zitv3 = the bottom-absorbing lub; case lemma for sle ===== *)

(* the naive join is a LUB only when both inputs are non-empty (quotient order) *)



(* ===== mirror relations for solutions ===== *)







(* ===== truncated best transformer (positive slice), transplanted ===== *)



Lemma fwit_in_t : forall s t vz vy,
  slice_contains fdiv_rel s t -> 1 <= vz -> in_zitv (z s) vz -> in_zitv (y s) vy ->
  leq_zinf (fyminZ (lb (x s)) vz) (Fin vy) -> leq_zinf (Fin vy) (fymaxZ (ub (x s)) vz) ->
  in_zitv (x t) (vy / vz) /\ in_zitv (y t) vy /\ in_zitv (z t) vz.
Proof.
  intros s t vz vy Hct Hvz1 Hmz Hmy Hb1 Hb2.
  assert (Hin : in_zitv3 s (vy / vz) vy vz).
  { split; [ split | split; [exact Hmy | exact Hmz]].
    - apply fdiv_ge; [exact Hvz1 | exact Hb1].
    - apply fdiv_le; [exact Hvz1 | exact Hb2]. }
  assert (Hsol : fdiv_rel (vy / vz) vy vz) by (split; [lia | reflexivity]).
  exact (Hct _ _ _ Hin Hsol Hvz1).
Qed.





Lemma fdiv_pos_z_zitv3_band : forall s,
  is_not_bot_zitv (x s) = true -> is_not_bot_zitv (y s) = true ->
  is_not_bot_zitv3 (fdiv_pos_z_zitv3 s) = true ->
  exists vz, 1 <= vz /\ in_zitv (z s) vz
    /\ leq_zinf (fyminZ (lb (x s)) vz) (ub (y s))
    /\ leq_zinf (lb (y s)) (fymaxZ (ub (x s)) vz).
Proof.
  intros s Hx Hy Hne.
  unfold fdiv_pos_z_zitv3 in Hne; cbv zeta in Hne.
  match type of Hne with context[is_not_bot_zitv ?Z] => remember Z as z0 eqn:Hz0 end.
  assert (Hz0l1 : leq_zinf (Fin 1) (lb z0)) by (rewrite Hz0; cbn [lb]; apply leq_zinf_max_zinf_r).
  assert (Hz0hi : ub z0 = ub (z s)) by (rewrite Hz0; cbn [ub]; reflexivity).
  assert (Hz0lo : leq_zinf (lb (z s)) (lb z0)) by (rewrite Hz0; cbn [lb]; apply leq_zinf_max_zinf_l).
  destruct (is_not_bot_zitv z0) eqn:E0; cbn [negb] in Hne;
    [ | unfold is_not_bot_zitv3 in Hne; cbn [x y z] in Hne;
        rewrite E0, !andb_false_r in Hne; discriminate ].
  match type of Hne with context[if ispos_zinf (lb (x s)) then ?A else ?B] =>
    remember (if ispos_zinf (lb (x s)) then A else B) as z1 eqn:Hz1 end.
  assert (Hz1l1 : leq_zinf (Fin 1) (lb z1)) by (rewrite Hz1; apply flo_z1_pos; exact Hz0l1).
  assert (Hlo01 : leq_zinf (lb z0) (lb z1)) by (rewrite Hz1; apply (flo_z1_lo s z0)).
  assert (Hhi01 : leq_zinf (ub z1) (ub z0)) by (rewrite Hz1; apply (flo_z1_hi s z0)).
  match type of Hne with context[if geq0_zinf (ub (x s)) then ?A else ?B] =>
    remember (if geq0_zinf (ub (x s)) then A else B) as z2 eqn:Hz2 end.
  assert (Hz2l1 : leq_zinf (Fin 1) (lb z2)) by (rewrite Hz2; apply flo_z2_pos; exact Hz1l1).
  assert (Hlo12 : leq_zinf (lb z1) (lb z2)) by (rewrite Hz2; apply (flo_z2_lo s z1)).
  assert (Hhi12 : leq_zinf (ub z2) (ub z1)) by (rewrite Hz2; apply (flo_z2_hi s z1)).
  destruct (is_not_bot_zitv z2) eqn:E2; cbn [negb] in Hne;
    [ | unfold is_not_bot_zitv3 in Hne; cbn [x y z] in Hne;
        rewrite E2, !andb_false_r in Hne; discriminate ].
  clear Hne.
  pose proof (nonempty_bounds _ E2) as [Hz2lp Hz2un].
  pose proof (not_bot_implies_lb_leq_ub_zitv _ E2) as Hz2ne.
  destruct (fin_of_ge1 (lb z2) Hz2l1 Hz2lp) as [zv [Ez2lo Hvz1]].
  exists zv. split; [exact Hvz1 | ].
  assert (Hzvhi : leq_zinf (Fin zv) (ub (z s))).
  { rewrite <- Hz0hi. eapply leq_zinf_trans; [ | exact Hhi01].
    eapply leq_zinf_trans; [ | exact Hhi12]. rewrite <- Ez2lo. exact Hz2ne. }
  assert (Hzvlo : leq_zinf (lb (z s)) (Fin zv)).
  { rewrite <- Ez2lo. eapply leq_zinf_trans; [exact Hz0lo | ].
    eapply leq_zinf_trans; [exact Hlo01 | exact Hlo12]. }
  split; [ split; [exact Hzvlo | exact Hzvhi] | ].
  assert (Hzvlo2 : leq_zinf (lb z2) (Fin zv)) by (rewrite Ez2lo; apply leq_zinf_refl).
  assert (Hzvhi2 : leq_zinf (Fin zv) (ub z2)) by (rewrite <- Ez2lo; exact Hz2ne).
  apply (flo_Hband s z0 z1 z2 Hx Hy Hz1 Hz2 E2 zv Hvz1 Hzvlo2 Hzvhi2).
Qed.

Theorem fdiv_pos_z_zitv3_not_bot_feasible : forall s,
  is_not_bot_zitv (x s) = true -> is_not_bot_zitv (y s) = true ->
  is_not_bot_zitv3 (fdiv_pos_z_zitv3 s) = true -> slice_feasible fdiv_rel s.
Proof.
  intros s Hx Hy Hne.
  destruct (fdiv_pos_z_zitv3_band s Hx Hy Hne) as [vz [Hvz1 [Hmz [Hb1 Hb2]]]].
  pose proof (not_bot_implies_lb_leq_ub_zitv _ Hx) as Hxle.
  pose proof (not_bot_implies_lb_leq_ub_zitv _ Hy) as Hyle.
  pose proof (fband_ne (lb (x s)) (ub (x s)) vz Hvz1 Hxle) as Hbn.
  pose proof (nonempty_bounds _ Hx) as [Hxlp Hxun].
  pose proof (nonempty_bounds _ Hy) as [Hylp Hyun].
  set (L := max_zinf (fyminZ (lb (x s)) vz) (lb (y s))).
  set (U := min_zinf (fymaxZ (ub (x s)) vz) (ub (y s))).
  assert (HLU : leq_zinf L U).
  { unfold L, U. apply leq_zinf_min_zinf_glb.
    - apply max_zinf_lub; [exact Hbn | exact Hb2].
    - apply max_zinf_lub; [exact Hb1 | exact Hyle]. }
  assert (HLp : L <> Pinf)
    by (unfold L; apply max_zinf_not_Pinf; [apply fyminZ_not_Pinf; exact Hxlp | exact Hylp]).
  assert (HUn : U <> Ninf)
    by (unfold U; apply min_zinf_not_Ninf; [apply fymaxZ_not_Ninf; exact Hxun | exact Hyun]).
  destruct (pickf_mem L U HLU HLp HUn) as [HLvy HvyU].
  unfold L in HLvy. unfold U in HvyU.
  set (vy := pickf L U) in *.
  exists (vy / vz), vy, vz.
  split.
  - split; [ | split ].
    + split.
      * apply fdiv_ge; [exact Hvz1 | eapply leq_zinf_trans; [apply leq_zinf_max_zinf_l | exact HLvy]].
      * apply fdiv_le; [exact Hvz1 | eapply leq_zinf_trans; [exact HvyU | apply leq_zinf_min_zinf_l]].
    + split.
      * eapply leq_zinf_trans; [apply leq_zinf_max_zinf_r | exact HLvy].
      * eapply leq_zinf_trans; [exact HvyU | apply leq_zinf_min_zinf_r].
    + exact Hmz.
  - split; [ split; [lia | reflexivity] | exact Hvz1 ].
Qed.

Theorem fdiv_pos_z_zitv3_completeness : forall s, slice_feasible fdiv_rel s ->
  forall t, slice_contains fdiv_rel s t -> leq_zitv3 (fdiv_pos_z_zitv3 s) t.
Proof.
  intros s Hfeas t Hct.
  destruct Hfeas as (fx & fy & fz & Hfin & Hfts & Hfz1).
  assert (HneO : is_not_bot_zitv3 (fdiv_pos_z_zitv3 s) = true).
  { eapply nonempty_is_not_bot_zitv3. apply fdiv_pos_z_zitv3_soundness; [exact Hfin | exact Hfts | exact Hfz1]. }
  destruct Hfin as (Hfxm & Hfym & Hfzm).
  assert (Hx : is_not_bot_zitv (x s) = true) by (eapply nonempty_is_not_bot_zitv; exact Hfxm).
  assert (Hy : is_not_bot_zitv (y s) = true) by (eapply nonempty_is_not_bot_zitv; exact Hfym).
  pose proof (nonempty_bounds _ Hx) as [Hxlp Hxun].
  pose proof (nonempty_bounds _ Hy) as [Hylp Hyun].
  pose proof (not_bot_implies_lb_leq_ub_zitv _ Hx) as Hxle.
  pose proof (not_bot_implies_lb_leq_ub_zitv _ Hy) as Hyle.
  unfold fdiv_pos_z_zitv3 in HneO |- *; cbv zeta in HneO |- *.
  match goal with |- context[is_not_bot_zitv ?Z] => remember Z as z0 eqn:Hz0 end.
  assert (Hz0l1 : leq_zinf (Fin 1) (lb z0)) by (rewrite Hz0; cbn [lb]; apply leq_zinf_max_zinf_r).
  assert (Hz0hi : ub z0 = ub (z s)) by (rewrite Hz0; cbn [ub]; reflexivity).
  assert (Hz0lo : leq_zinf (lb (z s)) (lb z0)) by (rewrite Hz0; cbn [lb]; apply leq_zinf_max_zinf_l).
  destruct (is_not_bot_zitv z0) eqn:E0; cbn [negb] in HneO |- *;
    [ | unfold is_not_bot_zitv3 in HneO; cbn [x y z] in HneO;
        rewrite E0, !andb_false_r in HneO; discriminate ].
  match goal with |- context[if ispos_zinf (lb (x s)) then ?A else ?B] =>
    remember (if ispos_zinf (lb (x s)) then A else B) as z1 eqn:Hz1 end.
  assert (Hz1l1 : leq_zinf (Fin 1) (lb z1)) by (rewrite Hz1; apply flo_z1_pos; exact Hz0l1).
  assert (Hlo01 : leq_zinf (lb z0) (lb z1)) by (rewrite Hz1; apply (flo_z1_lo s z0)).
  assert (Hhi01 : leq_zinf (ub z1) (ub z0)) by (rewrite Hz1; apply (flo_z1_hi s z0)).
  match goal with |- context[if geq0_zinf (ub (x s)) then ?A else ?B] =>
    remember (if geq0_zinf (ub (x s)) then A else B) as z2 eqn:Hz2 end.
  assert (Hz2l1 : leq_zinf (Fin 1) (lb z2)) by (rewrite Hz2; apply flo_z2_pos; exact Hz1l1).
  assert (Hlo12 : leq_zinf (lb z1) (lb z2)) by (rewrite Hz2; apply (flo_z2_lo s z1)).
  assert (Hhi12 : leq_zinf (ub z2) (ub z1)) by (rewrite Hz2; apply (flo_z2_hi s z1)).
  destruct (is_not_bot_zitv z2) eqn:E2; cbn [negb] in HneO |- *;
    [ | unfold is_not_bot_zitv3 in HneO; cbn [x y z] in HneO;
        rewrite E2, !andb_false_r in HneO; discriminate ].
  match goal with |- context[is_not_bot_zitv ?Y] => remember Y as yF eqn:HyF end.
  destruct (is_not_bot_zitv yF) eqn:EY; cbn [negb] in HneO |- *;
    [ | unfold is_not_bot_zitv3 in HneO; cbn [x y z] in HneO;
        rewrite EY, !andb_false_r in HneO; discriminate ].
  assert (Hv1 : forall vz, leq_zinf (lb z2) (Fin vz) -> 1 <= vz).
  { intros vz Hvlo. assert (HH : leq_zinf (Fin 1) (Fin vz)) by (eapply leq_zinf_trans; [exact Hz2l1 | exact Hvlo]).
    cbn in HH. lia. }
  assert (Hband : forall vz, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
    leq_zinf (fyminZ (lb (x s)) vz) (ub (y s)) /\ leq_zinf (lb (y s)) (fymaxZ (ub (x s)) vz)).
  { intros vz Hvlo Hvhi. apply (flo_Hband s z0 z1 z2 Hx Hy Hz1 Hz2 E2 vz (Hv1 vz Hvlo) Hvlo Hvhi). }
  assert (Hmemz : forall vz, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) -> in_zitv (z s) vz).
  { intros vz Hvlo Hvhi. unfold in_zitv. split.
    - eapply leq_zinf_trans; [exact Hz0lo | ]. eapply leq_zinf_trans; [exact Hlo01 | ].
      eapply leq_zinf_trans; [exact Hlo12 | exact Hvlo].
    - rewrite <- Hz0hi. eapply leq_zinf_trans; [exact Hvhi | ].
      eapply leq_zinf_trans; [exact Hhi12 | exact Hhi01]. }
  assert (Hwit : forall vz vy, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
    in_zitv (y s) vy -> leq_zinf (fyminZ (lb (x s)) vz) (Fin vy) -> leq_zinf (Fin vy) (fymaxZ (ub (x s)) vz) ->
    in_zitv (x t) (vy / vz) /\ in_zitv (y t) vy /\ in_zitv (z t) vz).
  { intros vz vy Hvlo Hvhi Hmy Hby1 Hby2.
    apply (fwit_in_t s t vz vy Hct (Hv1 vz Hvlo) (Hmemz vz Hvlo Hvhi) Hmy Hby1 Hby2). }
  assert (Hpickvy : forall vz, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
    exists vy, in_zitv (y s) vy /\ leq_zinf (fyminZ (lb (x s)) vz) (Fin vy) /\ leq_zinf (Fin vy) (fymaxZ (ub (x s)) vz)).
  { intros vz Hvlo Hvhi.
    destruct (Hband vz Hvlo Hvhi) as [Hb1 Hb2].
    pose proof (fband_ne (lb (x s)) (ub (x s)) vz (Hv1 vz Hvlo) Hxle) as Hbn.
    set (L := max_zinf (fyminZ (lb (x s)) vz) (lb (y s))).
    set (U := min_zinf (fymaxZ (ub (x s)) vz) (ub (y s))).
    assert (HLU : leq_zinf L U).
    { unfold L, U. apply leq_zinf_min_zinf_glb.
      - apply max_zinf_lub; [exact Hbn | exact Hb2].
      - apply max_zinf_lub; [exact Hb1 | exact Hyle]. }
    assert (HLp : L <> Pinf) by (unfold L; apply max_zinf_not_Pinf; [apply fyminZ_not_Pinf; exact Hxlp | exact Hylp]).
    assert (HUn : U <> Ninf) by (unfold U; apply min_zinf_not_Ninf; [apply fymaxZ_not_Ninf; exact Hxun | exact Hyun]).
    destruct (pickf_mem L U HLU HLp HUn) as [HLvy HvyU].
    unfold L in HLvy. unfold U in HvyU.
    exists (pickf L U). split; [ | split].
    - split; [ eapply leq_zinf_trans; [apply leq_zinf_max_zinf_r | exact HLvy] | eapply leq_zinf_trans; [exact HvyU | apply leq_zinf_min_zinf_r] ].
    - eapply leq_zinf_trans; [apply leq_zinf_max_zinf_l | exact HLvy].
    - eapply leq_zinf_trans; [exact HvyU | apply leq_zinf_min_zinf_l]. }
  assert (Hft : in_zitv3 t fx fy fz)
    by (apply Hct; [split; [exact Hfxm | split; [exact Hfym | exact Hfzm]] | exact Hfts | exact Hfz1]).
  destruct Hft as (Hftx & Hfty & Hftz).
  pose proof (nonempty_bounds _ E2) as [Hz2lp Hz2un].
  pose proof (not_bot_implies_lb_leq_ub_zitv _ E2) as Hz2ne.
  destruct (fin_of_ge1 (lb z2) Hz2l1 Hz2lp) as [zlo2 [Hzlo2 Hzlo21]].
  assert (Hzlo2lo : leq_zinf (lb z2) (Fin zlo2)) by (rewrite Hzlo2; apply leq_zinf_refl).
  assert (Hzlo2hi : leq_zinf (Fin zlo2) (ub z2)) by (rewrite <- Hzlo2; exact Hz2ne).
  assert (Hatt : forall vz vy, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
    leq_zinf (lb (y s)) (Fin vy) -> leq_zinf (Fin vy) (ub (y s)) ->
    leq_zinf (fyminZ (lb (x s)) vz) (Fin vy) -> leq_zinf (Fin vy) (fymaxZ (ub (x s)) vz) ->
    leq_zinf (lb (y t)) (Fin vy) /\ leq_zinf (Fin vy) (ub (y t))).
  { intros vz vy A1 A2 A3 A4 A5 A6.
    destruct (Hwit vz vy A1 A2 (conj A3 A4) A5 A6) as (_ & Hmyt & _).
    split; [apply (contains_lo _ _ Hmyt) | apply (contains_hi _ _ Hmyt)]. }
  assert (Hattx : forall vz vy, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
    leq_zinf (lb (y s)) (Fin vy) -> leq_zinf (Fin vy) (ub (y s)) ->
    leq_zinf (fyminZ (lb (x s)) vz) (Fin vy) -> leq_zinf (Fin vy) (fymaxZ (ub (x s)) vz) ->
    leq_zinf (lb (x t)) (Fin (vy / vz)) /\ leq_zinf (Fin (vy / vz)) (ub (x t))).
  { intros vz vy A1 A2 A3 A4 A5 A6.
    destruct (Hwit vz vy A1 A2 (conj A3 A4) A5 A6) as (Hmxt & _ & _).
    split; [apply (contains_lo _ _ Hmxt) | apply (contains_hi _ _ Hmxt)]. }
  pose proof (not_bot_implies_lb_leq_ub_zitv _ EY) as Hyfne.
  assert (Hyfyl : leq_zinf (lb (y s)) (lb yF)) by (rewrite HyF; cbn [lb]; apply leq_zinf_max_zinf_l).
  assert (Hyfyh : leq_zinf (ub yF) (ub (y s))) by (rewrite HyF; cbn [ub]; apply leq_zinf_min_zinf_l).
  assert (Hyflo_hi : leq_zinf (lb yF) (ub (y s))) by (eapply leq_zinf_trans; [exact Hyfne | exact Hyfyh]).
  assert (Hyfhi_lo : leq_zinf (lb (y s)) (ub yF)) by (eapply leq_zinf_trans; [exact Hyfyl | exact Hyfne]).
  apply leq_zitv3_intro; cbn [x y z].
  assert (Hlyf : forall vz, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
    leq_zinf (lb yF) (fymaxZ (ub (x s)) vz)).
  { intros vz Hvlo Hvhi.
    pose proof (Hband vz Hvlo Hvhi) as [Hb1 Hb2].
    pose proof (fband_ne (lb (x s)) (ub (x s)) vz (Hv1 vz Hvlo) Hxle) as Hbn.
    rewrite HyF; cbn [lb]. apply max_zinf_lub; [exact Hb2 | ].
    eapply leq_zinf_trans; [ | exact Hbn ].
    apply (flo_ycorner_lo (lb (x s)) (lb z2) (ub z2) vz Hz2l1 Hvlo Hvhi). }
  assert (Hhyf : forall vz, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
    leq_zinf (fyminZ (lb (x s)) vz) (ub yF)).
  { intros vz Hvlo Hvhi.
    pose proof (Hband vz Hvlo Hvhi) as [Hb1 Hb2].
    pose proof (fband_ne (lb (x s)) (ub (x s)) vz (Hv1 vz Hvlo) Hxle) as Hbn.
    rewrite HyF; cbn [ub]. apply leq_zinf_min_zinf_glb; [exact Hb1 | ].
    eapply leq_zinf_trans; [ exact Hbn | ].
    apply (flo_ycorner_hi (ub (x s)) (lb z2) (ub z2) vz Hz2l1 Hvlo Hvhi). }
  assert (Hbf : forall X a, leqb_zinf (Fin a) X = false -> leq_zinf X (Fin (a - 1))).
  { intros [x| |] a Hb; cbn in Hb |- *; [ apply Z.leb_gt in Hb; lia | discriminate | exact I ]. }
  apply leq_zitv_intro; cbn [lb ub].
  { assert (Hcx : forall vz, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
      forall ylv, lb yF = Fin ylv -> leq_zinf (lb (x s)) (Fin (ylv / vz)) ->
      leq_zinf (lb (x t)) (Fin (ylv / vz))).
    { intros vz Hvlo Hvhi ylv Eyl Hxc.
      assert (Hbl : leq_zinf (fyminZ (lb (x s)) vz) (Fin ylv)).
      { destruct (lb (x s)) as [a| |] eqn:Exl; cbn [fyminZ].
        - cbn in Hxc. cbn. apply (floor_lb a ylv vz); [pose proof (Hv1 vz Hvlo); lia | exact Hxc].
        - cbn in Hxc. contradiction.
        - exact I. }
      assert (Hbu : leq_zinf (Fin ylv) (fymaxZ (ub (x s)) vz)) by (rewrite <- Eyl; apply (Hlyf vz Hvlo Hvhi)).
      assert (Hy1 : leq_zinf (lb (y s)) (Fin ylv)) by (rewrite <- Eyl; exact Hyfyl).
      assert (Hy2 : leq_zinf (Fin ylv) (ub (y s))) by (rewrite <- Eyl; exact Hyflo_hi).
      destruct (Hattx vz ylv Hvlo Hvhi Hy1 Hy2 Hbl Hbu) as [HH _]. exact HH. }
    destruct (leqb_zinf (lb (x s)) (min_zinf (min_zinf (fdiv_zinf (lb yF) (lb z2)) (fdiv_zinf (lb yF) (ub z2)))
       (min_zinf (fdiv_zinf (ub yF) (lb z2)) (fdiv_zinf (ub yF) (ub z2))))) eqn:Hclip.
    - apply leq_zinf_prop_bool_equiv in Hclip.
      eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_r ].
      destruct (lb yF) as [ylv| |] eqn:Eyl.
      + assert (Hcll : leq_zinf (lb (x s)) (fdiv_zinf (Fin ylv) (lb z2))).
        { eapply leq_zinf_trans; [exact Hclip | ]. eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l | apply leq_zinf_min_zinf_l]. }
        assert (Hclh : leq_zinf (lb (x s)) (fdiv_zinf (Fin ylv) (ub z2))).
        { eapply leq_zinf_trans; [exact Hclip | ]. eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l | apply leq_zinf_min_zinf_r]. }
        assert (HA : leq_zinf (lb (x t)) (min_zinf (fdiv_zinf (Fin ylv) (lb z2)) (fdiv_zinf (Fin ylv) (ub z2)))).
        { apply leq_zinf_min_zinf_glb.
          - rewrite Hzlo2 in Hcll |- *. cbn [fdiv_zinf] in Hcll |- *. apply (Hcx zlo2 Hzlo2lo Hzlo2hi ylv eq_refl Hcll).
          - destruct (ub z2) as [zh| |] eqn:Eh.
            + cbn [fdiv_zinf] in Hclh |- *. apply (Hcx zh Hz2ne (leq_zinf_refl _) ylv eq_refl Hclh).
            + cbn [fdiv_zinf] in Hclh |- *.
              assert (Hq0 : ylv / (Z.max zlo2 (Z.abs ylv + 1)) = (if ylv <? 0 then -1 else 0)).
              { destruct (Z.ltb_spec ylv 0) as [Hn|Hp].
                - assert (HL0 : 0 < Z.max zlo2 (Z.abs ylv + 1)) by lia.
                  assert (ylv / (Z.max zlo2 (Z.abs ylv + 1)) < 0) by (apply Z.div_lt_upper_bound; lia).
                  assert (-1 <= ylv / (Z.max zlo2 (Z.abs ylv + 1))) by (apply Z.div_le_lower_bound; lia).
                  lia.
                - apply Z.div_small. lia. }
              rewrite <- Hq0. apply (Hcx (Z.max zlo2 (Z.abs ylv + 1)) ltac:(rewrite Hzlo2; cbn; lia) (leq_zinf_Pinf _) ylv eq_refl).
              rewrite Hq0. exact Hclh.
            + congruence. }
        apply leq_zinf_min_zinf_glb; [exact HA | ].
        eapply leq_zinf_trans; [exact HA | ].
        apply leq_zinf_min_zinf_glb.
        * eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l | rewrite Hzlo2; apply fdiv_zinf_mono_pos; [exact Hyfne | lia] ].
        * eapply leq_zinf_trans; [apply leq_zinf_min_zinf_r | ].
          destruct (ub z2) as [zh| |] eqn:Eh.
          { apply fdiv_zinf_mono_pos; [exact Hyfne | pose proof Hzlo2hi as HH; cbn in HH; lia]. }
          { destruct (ub yF) as [yhv| |] eqn:Eyh; cbn in Hyfne.
            - cbn [fdiv_zinf]. destruct (Z.ltb_spec ylv 0); destruct (Z.ltb_spec yhv 0); cbn; lia.
            - cbn [fdiv_zinf]. destruct (ylv <? 0); cbn; lia.
            - contradiction. }
          { congruence. }
      + pose proof (nonempty_bounds _ EY) as [HH _]; congruence.
      + assert (En : fdiv_zinf Ninf (Fin zlo2) = Ninf) by (cbn [fdiv_zinf]; rewrite (proj2 (Z.ltb_lt 0 zlo2) ltac:(lia)); reflexivity).
        rewrite Hzlo2, En. cbn [min_zinf].
        assert (Hxn : lb (x s) = Ninf).
        { pose proof Hclip as HC. rewrite Hzlo2, En in HC. cbn [min_zinf] in HC. destruct (lb (x s)) eqn:E; try reflexivity; cbn in HC; contradiction. }
        assert (Hyn : lb (y s) = Ninf).
        { pose proof Hyfyl as HH. destruct (lb (y s)) eqn:E; try reflexivity; cbn in HH; contradiction. }
        destruct (lb (x t)) as [M| |] eqn:EtL; [ | | exact I ].
        2:{ exfalso. pose proof (contains_lo (x t) fx Hftx) as HH. rewrite EtL in HH. cbn in HH. exact HH. }
        exfalso.
        destruct (Hpickvy zlo2 Hzlo2lo Hzlo2hi) as [vy0 [Hmy0 [Hby1 Hby2]]].
        set (vy := Z.min vy0 ((M-1) * zlo2)).
        assert (Hmemy : in_zitv (y s) vy).
        { split; [rewrite Hyn; exact I | eapply leq_zinf_trans; [ | apply (contains_hi _ _ Hmy0)]; cbn; unfold vy; lia]. }
        assert (Hbl : leq_zinf (fyminZ (lb (x s)) zlo2) (Fin vy)) by (rewrite Hxn; cbn; exact I).
        assert (Hbu : leq_zinf (Fin vy) (fymaxZ (ub (x s)) zlo2)) by (eapply leq_zinf_trans; [ | exact Hby2]; cbn; unfold vy; lia).
        destruct (Hwit zlo2 vy Hzlo2lo Hzlo2hi Hmemy Hbl Hbu) as (Hmxt & _ & _).
        pose proof (contains_lo (x t) _ Hmxt) as HH. rewrite EtL in HH. cbn in HH.
        assert (Hqle : vy / zlo2 <= ((M-1) * zlo2) / zlo2) by (apply Z.div_le_mono; [lia | unfold vy; lia]).
        rewrite Z.div_mul in Hqle by lia. lia.
    - eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_l ].
      destruct (lb (x s)) as [xl| |] eqn:Exl; [ | congruence | cbn [leqb_zinf] in Hclip; discriminate ].
      assert (Hclipx : forall vz, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
        leq_zinf (fdiv_zinf (lb yF) (Fin vz)) (Fin (xl - 1)) -> leq_zinf (lb (x t)) (Fin xl)).
      { intros vz Hvlo Hvhi Hcorner.
        pose proof (Hband vz Hvlo Hvhi) as [Hb1 Hb2].
        destruct (fattain_vx (Fin xl) (ub (x s)) vz xl ltac:(pose proof (Hv1 vz Hvlo); lia) (leq_zinf_refl _) Hxle) as (Hbl & Hbu & Hqeq).
        set (vy := xl * vz) in *.
        assert (Hvyhi : leq_zinf (Fin vy) (ub (y s))) by (unfold vy; cbn [fyminZ] in Hb1; exact Hb1).
        assert (Hvylo : leq_zinf (lb (y s)) (Fin vy)).
        { eapply leq_zinf_trans; [exact Hyfyl | ].
          destruct (lb yF) as [ylv| |] eqn:Eyl.
          - cbn [fdiv_zinf] in Hcorner. cbn in Hcorner. cbn.
            destruct (Z.lt_ge_cases ylv vy) as [H|H]; [lia | exfalso].
            pose proof (Z.div_le_mono vy ylv vz ltac:(pose proof (Hv1 vz Hvlo); lia) H) as HH. rewrite Hqeq in HH. lia.
          - pose proof (nonempty_bounds _ EY) as [HH _]; congruence.
          - exact I. }
        destruct (Hattx vz vy Hvlo Hvhi Hvylo Hvyhi Hbl Hbu) as [HH _]. rewrite Hqeq in HH. exact HH. }
      destruct (leqb_zinf (Fin xl) (fdiv_zinf (lb yF) (lb z2))) eqn:Ell.
      + destruct (ub z2) as [zh| |] eqn:Eh.
        * apply (Hclipx zh Hz2ne (leq_zinf_refl _)).
          destruct (leqb_zinf (Fin xl) (fdiv_zinf (lb yF) (Fin zh))) eqn:Elh.
          -- exfalso. apply leq_zinf_prop_bool_equiv in Ell, Elh.
             assert (Hge : leq_zinf (Fin xl) (min_zinf (min_zinf (fdiv_zinf (lb yF) (lb z2)) (fdiv_zinf (lb yF) (Fin zh)))
               (min_zinf (fdiv_zinf (ub yF) (lb z2)) (fdiv_zinf (ub yF) (Fin zh))))).
             { apply leq_zinf_min_zinf_glb; apply leq_zinf_min_zinf_glb; try assumption.
               - eapply leq_zinf_trans; [exact Ell | rewrite Hzlo2; apply fdiv_zinf_mono_pos; [exact Hyfne | lia] ].
               - eapply leq_zinf_trans; [exact Elh | apply fdiv_zinf_mono_pos; [exact Hyfne | pose proof Hzlo2hi as HH; cbn in HH; lia] ]. }
             apply leq_zinf_prop_bool_equiv in Hge. rewrite Hge in Hclip. discriminate.
          -- apply Hbf. exact Elh.
        * destruct (Z.le_gt_cases xl 0) as [Hxl0|Hxl0].
          -- exfalso. apply leq_zinf_prop_bool_equiv in Ell. rewrite Hzlo2 in Ell.
             assert (Hcp : forall yb, leq_zinf (Fin xl) (fdiv_zinf yb (Fin zlo2)) -> leq_zinf (Fin xl) (fdiv_zinf yb Pinf)).
             { intros yb Hyb. destruct yb as [v| |]; cbn [fdiv_zinf] in Hyb |- *.
               - destruct (Z.ltb_spec v 0) as [Hn|Hp]; cbn in Hyb |- *.
                 + assert (v / zlo2 < 0) by (apply Z.div_lt_upper_bound; lia). lia.
                 + lia.
               - cbn; lia.
               - rewrite (proj2 (Z.ltb_lt 0 zlo2) ltac:(lia)) in Hyb. cbn in Hyb. contradiction. }
             assert (Hge : leq_zinf (Fin xl) (min_zinf (min_zinf (fdiv_zinf (lb yF) (lb z2)) (fdiv_zinf (lb yF) Pinf))
               (min_zinf (fdiv_zinf (ub yF) (lb z2)) (fdiv_zinf (ub yF) Pinf)))).
             { apply leq_zinf_min_zinf_glb; apply leq_zinf_min_zinf_glb.
               - rewrite Hzlo2. exact Ell.
               - apply Hcp. exact Ell.
               - rewrite Hzlo2. eapply leq_zinf_trans; [exact Ell | apply fdiv_zinf_mono_pos; [exact Hyfne | lia] ].
               - apply Hcp. eapply leq_zinf_trans; [exact Ell | apply fdiv_zinf_mono_pos; [exact Hyfne | lia] ]. }
             apply leq_zinf_prop_bool_equiv in Hge. rewrite Hge in Hclip. discriminate.
          -- destruct (lb yF) as [ylv| |] eqn:Eyl.
             ++ apply (Hclipx (Z.max zlo2 (Z.abs ylv + 1)) ltac:(rewrite Hzlo2; cbn; lia) (leq_zinf_Pinf _)).
                cbn [fdiv_zinf].
                assert (Hq0 : ylv / (Z.max zlo2 (Z.abs ylv + 1)) = (if ylv <? 0 then -1 else 0)).
                { destruct (Z.ltb_spec ylv 0) as [Hn|Hp].
                  - assert (HL0 : 0 < Z.max zlo2 (Z.abs ylv + 1)) by lia.
                    assert (ylv / (Z.max zlo2 (Z.abs ylv + 1)) < 0) by (apply Z.div_lt_upper_bound; lia).
                    assert (-1 <= ylv / (Z.max zlo2 (Z.abs ylv + 1))) by (apply Z.div_le_lower_bound; lia).
                    lia.
                  - apply Z.div_small. lia. }
                rewrite Hq0. destruct (ylv <? 0); cbn; lia.
             ++ pose proof (nonempty_bounds _ EY) as [HH _]; congruence.
             ++ apply (Hclipx (Z.max zlo2 1) ltac:(rewrite Hzlo2; cbn; lia) (leq_zinf_Pinf _)).
                cbn [fdiv_zinf]. rewrite (proj2 (Z.ltb_lt 0 (Z.max zlo2 1)) ltac:(lia)). cbn. lia.
        * congruence.
      + apply (Hclipx zlo2 Hzlo2lo Hzlo2hi). rewrite Hzlo2 in Ell. apply Hbf. exact Ell. }
  { assert (Hcxu : forall vz, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
      forall yhv, ub yF = Fin yhv -> leq_zinf (Fin (yhv / vz)) (ub (x s)) ->
      leq_zinf (Fin (yhv / vz)) (ub (x t))).
    { intros vz Hvlo Hvhi yhv Eyh Hxc.
      assert (Hbu : leq_zinf (Fin yhv) (fymaxZ (ub (x s)) vz)).
      { destruct (ub (x s)) as [b| |] eqn:Exu; cbn [fymaxZ].
        - cbn in Hxc. cbn. apply (floor_ub b yhv vz); [pose proof (Hv1 vz Hvlo); lia | exact Hxc].
        - exact I.
        - cbn in Hxc. contradiction. }
      assert (Hbl : leq_zinf (fyminZ (lb (x s)) vz) (Fin yhv)) by (rewrite <- Eyh; apply (Hhyf vz Hvlo Hvhi)).
      assert (Hy1 : leq_zinf (lb (y s)) (Fin yhv)) by (rewrite <- Eyh; exact Hyfhi_lo).
      assert (Hy2 : leq_zinf (Fin yhv) (ub (y s))) by (rewrite <- Eyh; exact Hyfyh).
      destruct (Hattx vz yhv Hvlo Hvhi Hy1 Hy2 Hbl Hbu) as [_ HH]. exact HH. }
    destruct (leqb_zinf (max_zinf (max_zinf (fdiv_zinf (lb yF) (lb z2)) (fdiv_zinf (lb yF) (ub z2)))
       (max_zinf (fdiv_zinf (ub yF) (lb z2)) (fdiv_zinf (ub yF) (ub z2)))) (ub (x s))) eqn:Hclip.
    - apply leq_zinf_prop_bool_equiv in Hclip.
      eapply leq_zinf_trans; [ apply leq_zinf_min_zinf_r | ].
      destruct (ub yF) as [yhv| |] eqn:Eyh.
      + assert (Hchl : leq_zinf (fdiv_zinf (Fin yhv) (lb z2)) (ub (x s))).
        { eapply leq_zinf_trans; [ | exact Hclip ]. eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_r]. apply leq_zinf_max_zinf_l. }
        assert (Hchh : leq_zinf (fdiv_zinf (Fin yhv) (ub z2)) (ub (x s))).
        { eapply leq_zinf_trans; [ | exact Hclip ]. eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_r]. apply leq_zinf_max_zinf_r. }
        assert (HA : leq_zinf (max_zinf (fdiv_zinf (Fin yhv) (lb z2)) (fdiv_zinf (Fin yhv) (ub z2))) (ub (x t))).
        { apply max_zinf_lub.
          - rewrite Hzlo2 in Hchl |- *. cbn [fdiv_zinf] in Hchl |- *. apply (Hcxu zlo2 Hzlo2lo Hzlo2hi yhv eq_refl Hchl).
          - destruct (ub z2) as [zh| |] eqn:Eh.
            + cbn [fdiv_zinf] in Hchh |- *. apply (Hcxu zh Hz2ne (leq_zinf_refl _) yhv eq_refl Hchh).
            + cbn [fdiv_zinf] in Hchh |- *.
              assert (Hq0 : yhv / (Z.max zlo2 (Z.abs yhv + 1)) = (if yhv <? 0 then -1 else 0)).
              { destruct (Z.ltb_spec yhv 0) as [Hn|Hp].
                - assert (HL0 : 0 < Z.max zlo2 (Z.abs yhv + 1)) by lia.
                  assert (yhv / (Z.max zlo2 (Z.abs yhv + 1)) < 0) by (apply Z.div_lt_upper_bound; lia).
                  assert (-1 <= yhv / (Z.max zlo2 (Z.abs yhv + 1))) by (apply Z.div_le_lower_bound; lia).
                  lia.
                - apply Z.div_small. lia. }
              rewrite <- Hq0. apply (Hcxu (Z.max zlo2 (Z.abs yhv + 1)) ltac:(rewrite Hzlo2; cbn; lia) (leq_zinf_Pinf _) yhv eq_refl).
              rewrite Hq0. exact Hchh.
            + congruence. }
        apply max_zinf_lub; [ | exact HA ].
        eapply leq_zinf_trans; [ | exact HA ].
        apply max_zinf_lub.
        * eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_l ]. rewrite Hzlo2. apply fdiv_zinf_mono_pos; [exact Hyfne | lia].
        * eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_r ].
          destruct (ub z2) as [zh| |] eqn:Eh.
          { apply fdiv_zinf_mono_pos; [exact Hyfne | pose proof Hzlo2hi as HH; cbn in HH; lia]. }
          { apply fdiv_zinf_mono_num_pinf. exact Hyfne. }
          { congruence. }
      + assert (Ep : fdiv_zinf Pinf (Fin zlo2) = Pinf) by (cbn [fdiv_zinf]; rewrite (proj2 (Z.ltb_lt 0 zlo2) ltac:(lia)); reflexivity).
        assert (Hzp : forall x, max_zinf x Pinf = Pinf) by (intros [?| |]; reflexivity).
        rewrite Hzlo2, Ep. cbn [max_zinf]. rewrite Hzp.
        assert (Hxp : ub (x s) = Pinf).
        { pose proof Hclip as HC. rewrite Hzlo2, Ep in HC. cbn [max_zinf] in HC. rewrite Hzp in HC. destruct (ub (x s)) eqn:E; try reflexivity; cbn in HC; contradiction. }
        assert (Hyp : ub (y s) = Pinf).
        { pose proof Hyfyh as HH. destruct (ub (y s)) eqn:E; try reflexivity; cbn in HH; contradiction. }
        destruct (ub (x t)) as [M| |] eqn:EtH; [ | exact I | ].
        2:{ exfalso. pose proof (contains_hi (x t) fx Hftx) as HH. rewrite EtH in HH. cbn in HH. exact HH. }
        exfalso.
        destruct (Hpickvy zlo2 Hzlo2lo Hzlo2hi) as [vy0 [Hmy0 [Hby1 Hby2]]].
        set (vy := Z.max vy0 ((M+1) * zlo2)).
        assert (Hmemy : in_zitv (y s) vy).
        { split; [eapply leq_zinf_trans; [apply (contains_lo _ _ Hmy0) | ]; cbn; unfold vy; lia | rewrite Hyp; exact I]. }
        assert (Hbl : leq_zinf (fyminZ (lb (x s)) zlo2) (Fin vy)) by (eapply leq_zinf_trans; [exact Hby1 | ]; cbn; unfold vy; lia).
        assert (Hbu : leq_zinf (Fin vy) (fymaxZ (ub (x s)) zlo2)) by (rewrite Hxp; cbn; exact I).
        destruct (Hwit zlo2 vy Hzlo2lo Hzlo2hi Hmemy Hbl Hbu) as (Hmxt & _ & _).
        pose proof (contains_hi (x t) _ Hmxt) as HH. rewrite EtH in HH. cbn in HH.
        assert (Hqge : ((M+1) * zlo2) / zlo2 <= vy / zlo2) by (apply Z.div_le_mono; [lia | unfold vy; lia]).
        rewrite Z.div_mul in Hqge by lia. lia.
      + pose proof (nonempty_bounds _ EY) as [_ HH]; congruence.
    - eapply leq_zinf_trans; [ apply leq_zinf_min_zinf_l | ].
      assert (Hzlp : forall x, leqb_zinf x Pinf = true) by (intros [?| |]; reflexivity).
      destruct (ub (x s)) as [xu| |] eqn:Exu; [ | rewrite Hzlp in Hclip; discriminate | congruence ].
      assert (Hclipxu : forall vz, leq_zinf (lb z2) (Fin vz) -> leq_zinf (Fin vz) (ub z2) ->
        leq_zinf (Fin (xu + 1)) (fdiv_zinf (ub yF) (Fin vz)) -> leq_zinf (Fin xu) (ub (x t))).
      { intros vz Hvlo Hvhi Hcorner.
        pose proof (Hband vz Hvlo Hvhi) as [Hb1 Hb2].
        destruct (fattain_vx_hi (lb (x s)) (Fin xu) vz xu ltac:(pose proof (Hv1 vz Hvlo); lia) Hxle (leq_zinf_refl _)) as (Hbl & Hbu & Hqeq).
        set (vy := (xu + 1) * vz - 1) in *.
        assert (Hvylo : leq_zinf (lb (y s)) (Fin vy)) by (unfold vy; cbn [fymaxZ] in Hb2; exact Hb2).
        assert (Hvyhi : leq_zinf (Fin vy) (ub (y s))).
        { eapply leq_zinf_trans; [ | exact Hyfyh ].
          destruct (ub yF) as [yhv| |] eqn:Eyh.
          - cbn [fdiv_zinf] in Hcorner. cbn in Hcorner. cbn.
            destruct (Z.lt_ge_cases vy yhv) as [H|H]; [lia | exfalso].
            pose proof (Z.div_le_mono yhv vy vz ltac:(pose proof (Hv1 vz Hvlo); lia) H) as HH. rewrite Hqeq in HH. lia.
          - exact I.
          - pose proof (nonempty_bounds _ EY) as [_ HH]; congruence. }
        destruct (Hattx vz vy Hvlo Hvhi Hvylo Hvyhi Hbl Hbu) as [_ HH]. rewrite Hqeq in HH. exact HH. }
      assert (Hbfu : forall X a, leqb_zinf X (Fin a) = false -> leq_zinf (Fin (a + 1)) X).
      { intros [x| |] a Hb; cbn in Hb |- *; [ apply Z.leb_gt in Hb; lia | exact I | discriminate ]. }
      destruct (leqb_zinf (fdiv_zinf (ub yF) (lb z2)) (Fin xu)) eqn:Ehl.
      + destruct (ub z2) as [zh| |] eqn:Eh.
        * apply (Hclipxu zh Hz2ne (leq_zinf_refl _)).
          destruct (leqb_zinf (fdiv_zinf (ub yF) (Fin zh)) (Fin xu)) eqn:Ehh.
          -- exfalso. apply leq_zinf_prop_bool_equiv in Ehl, Ehh.
             assert (Hle : leq_zinf (max_zinf (max_zinf (fdiv_zinf (lb yF) (lb z2)) (fdiv_zinf (lb yF) (Fin zh)))
               (max_zinf (fdiv_zinf (ub yF) (lb z2)) (fdiv_zinf (ub yF) (Fin zh)))) (Fin xu)).
             { apply max_zinf_lub; apply max_zinf_lub.
               - eapply leq_zinf_trans; [ | exact Ehl ]. rewrite Hzlo2. apply fdiv_zinf_mono_pos; [exact Hyfne | lia].
               - eapply leq_zinf_trans; [ | exact Ehh ]. apply fdiv_zinf_mono_pos; [exact Hyfne | pose proof Hzlo2hi as HH; cbn in HH; lia].
               - exact Ehl.
               - exact Ehh. }
             apply leq_zinf_prop_bool_equiv in Hle. rewrite Hle in Hclip. discriminate.
          -- apply Hbfu. exact Ehh.
        * destruct (leqb_zinf (fdiv_zinf (ub yF) Pinf) (Fin xu)) eqn:Ehh.
          -- exfalso. apply leq_zinf_prop_bool_equiv in Ehl, Ehh.
             assert (Hle : leq_zinf (max_zinf (max_zinf (fdiv_zinf (lb yF) (lb z2)) (fdiv_zinf (lb yF) Pinf))
               (max_zinf (fdiv_zinf (ub yF) (lb z2)) (fdiv_zinf (ub yF) Pinf))) (Fin xu)).
             { apply max_zinf_lub; apply max_zinf_lub.
               - eapply leq_zinf_trans; [ | exact Ehl ]. rewrite Hzlo2. apply fdiv_zinf_mono_pos; [exact Hyfne | lia].
               - eapply leq_zinf_trans; [ | exact Ehh ]. apply fdiv_zinf_mono_num_pinf. exact Hyfne.
               - exact Ehl.
               - exact Ehh. }
             apply leq_zinf_prop_bool_equiv in Hle. rewrite Hle in Hclip. discriminate.
          -- apply Hbfu in Ehh.
             destruct (ub yF) as [yhv| |] eqn:Eyh.
             ++ apply (Hclipxu (Z.max zlo2 (Z.abs yhv + 1)) ltac:(rewrite Hzlo2; cbn; lia) (leq_zinf_Pinf _)).
                cbn [fdiv_zinf] in Ehh |- *.
                assert (Hq0 : yhv / (Z.max zlo2 (Z.abs yhv + 1)) = (if yhv <? 0 then -1 else 0)).
                { destruct (Z.ltb_spec yhv 0) as [Hn|Hp].
                  - assert (HL0 : 0 < Z.max zlo2 (Z.abs yhv + 1)) by lia.
                    assert (yhv / (Z.max zlo2 (Z.abs yhv + 1)) < 0) by (apply Z.div_lt_upper_bound; lia).
                    assert (-1 <= yhv / (Z.max zlo2 (Z.abs yhv + 1))) by (apply Z.div_le_lower_bound; lia).
                    lia.
                  - apply Z.div_small. lia. }
                rewrite Hq0. exact Ehh.
             ++ apply (Hclipxu (Z.max zlo2 1) ltac:(rewrite Hzlo2; cbn; lia) (leq_zinf_Pinf _)).
                cbn [fdiv_zinf]. rewrite (proj2 (Z.ltb_lt 0 (Z.max zlo2 1)) ltac:(lia)). exact I.
             ++ pose proof (nonempty_bounds _ EY) as [_ HH]; congruence.
        * congruence.
      + apply (Hclipxu zlo2 Hzlo2lo Hzlo2hi). rewrite Hzlo2 in Ehl. apply Hbfu. exact Ehl. }
  apply leq_zitv_intro; cbn [lb ub].
  { destruct (lb yF) as [vlo| |] eqn:Eylo.
    - assert (Hex : exists vzs, leq_zinf (lb z2) (Fin vzs) /\ leq_zinf (Fin vzs) (ub z2) /\
        leq_zinf (fyminZ (lb (x s)) vzs) (Fin vlo) /\ leq_zinf (Fin vlo) (fymaxZ (ub (x s)) vzs)).
      { destruct (lb (x s)) as [a| |] eqn:Exl.
        - destruct (Z.le_gt_cases 0 a) as [Ha|Ha].
          + exists zlo2. split; [exact Hzlo2lo | split; [exact Hzlo2hi | ]].
            pose proof (Hband zlo2 Hzlo2lo Hzlo2hi) as [Hb1 Hb2].
            pose proof (fband_ne (Fin a) (ub (x s)) zlo2 Hzlo21 Hxle) as Hbn.
            assert (Hmin_zinf : min_zinf (mul_zinf (Fin a) (lb z2)) (mul_zinf (Fin a) (ub z2)) = Fin (a*zlo2)).
            { rewrite Hzlo2. destruct (ub z2) as [zhi2| |] eqn:Eh; [ | | congruence ].
              - cbn. f_equal. assert (zlo2 <= zhi2) by (pose proof Hzlo2hi as HH; cbn in HH; lia). rewrite Z.min_l by nia; reflexivity.
              - destruct (Z.eq_dec a 0) as [->|Han].
                + cbn. reflexivity.
                + cbn. rewrite (proj2 (Z.eqb_neq a 0) Han), (proj2 (Z.ltb_lt 0 a) ltac:(lia)). reflexivity. }
            split.
            * rewrite <- Eylo, HyF; cbn [lb]; rewrite Hmin_zinf; cbn [fyminZ]. apply leq_zinf_max_zinf_r.
            * rewrite <- Eylo, HyF; cbn [lb]; rewrite Hmin_zinf.
              apply max_zinf_lub; [exact Hb2 | ]. change (Fin (a*zlo2)) with (fyminZ (Fin a) zlo2). exact Hbn.
          + destruct (ub z2) as [zhi2| |] eqn:Eh.
            * exists zhi2. split; [exact Hz2ne | split; [apply leq_zinf_refl | ]].
              pose proof (Hband zhi2 Hz2ne (leq_zinf_refl _)) as [Hb1 Hb2].
              pose proof (fband_ne (Fin a) (ub (x s)) zhi2 (Hv1 zhi2 Hz2ne) Hxle) as Hbn.
              assert (Hmin_zinf : min_zinf (mul_zinf (Fin a) (lb z2)) (mul_zinf (Fin a) (Fin zhi2)) = Fin (a*zhi2)).
              { rewrite Hzlo2. cbn. f_equal. assert (zlo2 <= zhi2) by (pose proof Hzlo2hi as HH; cbn in HH; lia). rewrite Z.min_r by nia; reflexivity. }
              split.
              -- rewrite <- Eylo, HyF; cbn [lb]; rewrite Hmin_zinf; cbn [fyminZ]. apply leq_zinf_max_zinf_r.
              -- rewrite <- Eylo, HyF; cbn [lb]; rewrite Hmin_zinf.
                 apply max_zinf_lub; [exact Hb2 | ]. change (Fin (a*zhi2)) with (fyminZ (Fin a) zhi2). exact Hbn.
            * assert (Hlbyf : lb yF = lb (y s)).
              { rewrite HyF; cbn [lb]; rewrite Hzlo2; rewrite mul_zinf_fn by lia; cbn; destruct (lb (y s)); reflexivity. }
              assert (Hyleq : lb (y s) = Fin vlo) by (rewrite <- Hlbyf; exact Eylo).
              set (vzs := Z.max zlo2 (Z.max 1 (1 - vlo))).
              assert (Hz1v : 1 <= vzs) by (unfold vzs; lia).
              assert (Hgev : 1 - vlo <= vzs) by (unfold vzs; lia).
              assert (Hzgev : zlo2 <= vzs) by (unfold vzs; lia).
              clearbody vzs.
              assert (HB1 : leq_zinf (lb z2) (Fin vzs)) by (rewrite Hzlo2; cbn; lia).
              exists vzs. split; [exact HB1 | split; [apply leq_zinf_Pinf | ]].
              pose proof (Hband vzs HB1 ltac:(apply leq_zinf_Pinf)) as [Hb1 Hb2].
              split.
              -- cbn [fyminZ]. cbn. nia.
              -- rewrite Hyleq in Hb2. exact Hb2.
            * congruence.
        - congruence.
        - exists zlo2. split; [exact Hzlo2lo | split; [exact Hzlo2hi | ]].
          pose proof (Hband zlo2 Hzlo2lo Hzlo2hi) as [Hb1 Hb2].
          assert (Hlbyf : lb yF = lb (y s)).
          { rewrite HyF; cbn [lb]; rewrite Hzlo2; rewrite mul_zinf_ninf_fp by lia; cbn; destruct (lb (y s)); reflexivity. }
          assert (Hyleq : lb (y s) = Fin vlo) by (rewrite <- Hlbyf; exact Eylo).
          split; [ cbn [fyminZ]; exact I | rewrite Hyleq in Hb2; exact Hb2 ]. }
      destruct Hex as [vzs [A [B [C D]]]].
      destruct (Hatt vzs vlo A B Hyfyl Hyflo_hi C D) as [HH _]. exact HH.
    - pose proof (nonempty_bounds _ EY) as [HH _]; congruence.
    - assert (Hlo0 : lb (y s) = Ninf) by (destruct (lb (y s)) eqn:E; try reflexivity; cbn in Hyfyl; contradiction).
      destruct (lb (y t)) as [M| |] eqn:EtL; [ | | exact I ].
      2:{ exfalso. pose proof (contains_lo (y t) fy Hfty) as HH. rewrite EtL in HH. cbn in HH. exact HH. }
      exfalso.
      assert (HMfy : M <= fy) by (pose proof (contains_lo (y t) fy Hfty) as HH; rewrite EtL in HH; cbn in HH; exact HH).
      assert (Hfyhi : leq_zinf (Fin fy) (ub (y s))) by (apply (contains_hi _ _ Hfym)).
      destruct (lb (x s)) as [a| |] eqn:Exl.
      + destruct (Z.le_gt_cases 0 a) as [Ha|Ha].
        * exfalso. rewrite HyF in Eylo; cbn [lb] in Eylo; rewrite Hlo0 in Eylo.
          rewrite Hzlo2 in Eylo. destruct (ub z2) as [zh| |] eqn:Eh.
          -- cbn in Eylo. discriminate.
          -- destruct (Z.eq_dec a 0) as [->|Han]; cbn in Eylo; try discriminate.
             rewrite (proj2 (Z.eqb_neq a 0) Han), (proj2 (Z.ltb_lt 0 a) ltac:(lia)) in Eylo. cbn in Eylo. discriminate.
          -- congruence.
        * destruct (ub z2) as [zh| |] eqn:Eh.
          -- exfalso. rewrite HyF in Eylo; cbn [lb] in Eylo; rewrite Hlo0, Hzlo2 in Eylo; cbn in Eylo; discriminate.
          -- destruct (ub (y s)) as [hh| |] eqn:Ehy.
             ++ set (vzs := Z.max zlo2 (Z.max 1 (Z.max (1-M) (1-hh)))).
                assert (Hz1v : 1 <= vzs) by (unfold vzs; lia).
                assert (HgeM : 1 - M <= vzs) by (unfold vzs; lia).
                assert (Ggehh : 1 - hh <= vzs) by (unfold vzs; lia).
                assert (Hzgev : zlo2 <= vzs) by (unfold vzs; lia).
                clearbody vzs.
                assert (HB1 : leq_zinf (lb z2) (Fin vzs)) by (rewrite Hzlo2; cbn; lia).
                assert (Hmemy : in_zitv (y s) (a * vzs)).
                { split; [rewrite Hlo0; exact I | rewrite Ehy; cbn; nia]. }
                assert (Hbl : leq_zinf (fyminZ (Fin a) vzs) (Fin (a * vzs))) by (cbn [fyminZ]; cbn; lia).
                assert (Hbu : leq_zinf (Fin (a * vzs)) (fymaxZ (ub (x s)) vzs)).
                { pose proof (fband_ne (Fin a) (ub (x s)) vzs Hz1v Hxle) as Hbn.
                  assert (Efym : fyminZ (Fin a) vzs = Fin (a * vzs)) by reflexivity.
                  rewrite Efym in Hbn. exact Hbn. }
                destruct (Hwit vzs (a * vzs) HB1 (leq_zinf_Pinf _) Hmemy Hbl Hbu) as (_ & Hmyt & _).
                pose proof (contains_lo (y t) (a * vzs) Hmyt) as HH. rewrite EtL in HH. cbn in HH. nia.
             ++ set (vzs := Z.max zlo2 (Z.max 1 (1-M))).
                assert (Hz1v : 1 <= vzs) by (unfold vzs; lia).
                assert (HgeM : 1 - M <= vzs) by (unfold vzs; lia).
                assert (Hzgev : zlo2 <= vzs) by (unfold vzs; lia).
                clearbody vzs.
                assert (HB1 : leq_zinf (lb z2) (Fin vzs)) by (rewrite Hzlo2; cbn; lia).
                assert (Hmemy : in_zitv (y s) (a * vzs)).
                { split; [rewrite Hlo0; exact I | rewrite Ehy; exact I]. }
                assert (Hbl : leq_zinf (fyminZ (Fin a) vzs) (Fin (a * vzs))) by (cbn [fyminZ]; cbn; lia).
                assert (Hbu : leq_zinf (Fin (a * vzs)) (fymaxZ (ub (x s)) vzs)).
                { pose proof (fband_ne (Fin a) (ub (x s)) vzs Hz1v Hxle) as Hbn.
                  assert (Efym : fyminZ (Fin a) vzs = Fin (a * vzs)) by reflexivity.
                  rewrite Efym in Hbn. exact Hbn. }
                destruct (Hwit vzs (a * vzs) HB1 (leq_zinf_Pinf _) Hmemy Hbl Hbu) as (_ & Hmyt & _).
                pose proof (contains_lo (y t) (a * vzs) Hmyt) as HH. rewrite EtL in HH. cbn in HH. nia.
             ++ congruence.
          -- congruence.
      + congruence.
      + destruct (fymaxZ (ub (x s)) zlo2) as [tm| |] eqn:Etm.
        * set (vy := Z.min (M-1) tm).
          assert (Hmemy : in_zitv (y s) vy).
          { split; [rewrite Hlo0; exact I | eapply leq_zinf_trans; [ | exact Hfyhi]; cbn; unfold vy; lia]. }
          assert (Hbl : leq_zinf (fyminZ Ninf zlo2) (Fin vy)) by (cbn [fyminZ]; exact I).
          assert (Hbu : leq_zinf (Fin vy) (fymaxZ (ub (x s)) zlo2)) by (rewrite Etm; cbn; unfold vy; lia).
          destruct (Hwit zlo2 vy Hzlo2lo Hzlo2hi Hmemy Hbl Hbu) as (_ & Hmyt & _).
          pose proof (contains_lo (y t) vy Hmyt) as HH. rewrite EtL in HH. cbn in HH. unfold vy in HH. lia.
        * set (vy := M-1).
          assert (Hmemy : in_zitv (y s) vy).
          { split; [rewrite Hlo0; exact I | eapply leq_zinf_trans; [ | exact Hfyhi]; cbn; unfold vy; lia]. }
          assert (Hbl : leq_zinf (fyminZ Ninf zlo2) (Fin vy)) by (cbn [fyminZ]; exact I).
          assert (Hbu : leq_zinf (Fin vy) (fymaxZ (ub (x s)) zlo2)) by (rewrite Etm; apply leq_zinf_Pinf).
          destruct (Hwit zlo2 vy Hzlo2lo Hzlo2hi Hmemy Hbl Hbu) as (_ & Hmyt & _).
          pose proof (contains_lo (y t) vy Hmyt) as HH. rewrite EtL in HH. cbn in HH. unfold vy in HH. lia.
        * exfalso. apply (fymaxZ_not_Ninf (ub (x s)) zlo2 Hxun). exact Etm. }
  { destruct (ub yF) as [vhi| |] eqn:Eyhi.
    - assert (Hexu : exists vzs, leq_zinf (lb z2) (Fin vzs) /\ leq_zinf (Fin vzs) (ub z2) /\
        leq_zinf (fyminZ (lb (x s)) vzs) (Fin vhi) /\ leq_zinf (Fin vhi) (fymaxZ (ub (x s)) vzs)).
      { destruct (ub (x s)) as [xu| |] eqn:Exu.
        - destruct (Z.le_gt_cases 0 xu) as [Hu|Hu].
          + destruct (ub z2) as [zhi2| |] eqn:Eh.
            * exists zhi2. split; [exact Hz2ne | split; [apply leq_zinf_refl | ]].
              pose proof (Hband zhi2 Hz2ne (leq_zinf_refl _)) as [Hb1 Hb2].
              pose proof (fband_ne (lb (x s)) (Fin xu) zhi2 (Hv1 zhi2 Hz2ne) Hxle) as Hbn.
              assert (Hmax_zinf : max_zinf (addk_zinf (mul_zinf (addk_zinf (Fin xu) 1) (lb z2)) (-1)) (addk_zinf (mul_zinf (addk_zinf (Fin xu) 1) (Fin zhi2)) (-1)) = Fin ((xu+1)*zhi2-1)).
              { rewrite Hzlo2. cbn. f_equal. assert (zlo2 <= zhi2) by (pose proof Hzlo2hi as HH; cbn in HH; lia). rewrite Z.max_r by nia; nia. }
              split.
              -- rewrite <- Eyhi, HyF; cbn [ub]; rewrite Hmax_zinf.
                 apply leq_zinf_min_zinf_glb; [exact Hb1 | ]. change (Fin ((xu+1)*zhi2-1)) with (fymaxZ (Fin xu) zhi2). exact Hbn.
              -- rewrite <- Eyhi, HyF; cbn [ub]; rewrite Hmax_zinf; cbn [fymaxZ]. apply leq_zinf_min_zinf_r.
            * assert (Hhi0 : ub yF = ub (y s)).
              { rewrite HyF; cbn [ub]; rewrite Hzlo2; cbn [addk_zinf]; rewrite mul_zinf_fp by lia; cbn; destruct (ub (y s)); reflexivity. }
              assert (Hyheq : ub (y s) = Fin vhi) by (rewrite <- Hhi0; exact Eyhi).
              set (vzs := Z.max zlo2 (Z.max 1 (vhi + 2))).
              assert (Hz1v : 1 <= vzs) by (unfold vzs; lia).
              assert (Hvge : vhi + 2 <= vzs) by (unfold vzs; lia).
              assert (Hzgev : zlo2 <= vzs) by (unfold vzs; lia).
              clearbody vzs.
              assert (HB1 : leq_zinf (lb z2) (Fin vzs)) by (rewrite Hzlo2; cbn; lia).
              exists vzs. split; [exact HB1 | split; [apply leq_zinf_Pinf | ]].
              pose proof (Hband vzs HB1 ltac:(apply leq_zinf_Pinf)) as [Hb1 Hb2].
              split.
              -- rewrite <- Hyheq. exact Hb1.
              -- cbn [fymaxZ]. cbn. nia.
            * congruence.
          + destruct (ub z2) as [zhi2| |] eqn:Eh.
            * exists zlo2. split; [exact Hzlo2lo | split; [exact Hzlo2hi | ]].
              pose proof (Hband zlo2 Hzlo2lo Hzlo2hi) as [Hb1 Hb2].
              pose proof (fband_ne (lb (x s)) (Fin xu) zlo2 Hzlo21 Hxle) as Hbn.
              assert (Hmax_zinf : max_zinf (addk_zinf (mul_zinf (addk_zinf (Fin xu) 1) (lb z2)) (-1)) (addk_zinf (mul_zinf (addk_zinf (Fin xu) 1) (Fin zhi2)) (-1)) = Fin ((xu+1)*zlo2-1)).
              { rewrite Hzlo2. cbn. f_equal. assert (zlo2 <= zhi2) by (pose proof Hzlo2hi as HH; cbn in HH; lia). rewrite Z.max_l by nia; nia. }
              split.
              -- rewrite <- Eyhi, HyF; cbn [ub]; rewrite Hmax_zinf.
                 apply leq_zinf_min_zinf_glb; [exact Hb1 | ]. change (Fin ((xu+1)*zlo2-1)) with (fymaxZ (Fin xu) zlo2). exact Hbn.
              -- rewrite <- Eyhi, HyF; cbn [ub]; rewrite Hmax_zinf; cbn [fymaxZ]. apply leq_zinf_min_zinf_r.
            * exists zlo2. split; [exact Hzlo2lo | split; [exact Hzlo2hi | ]].
              pose proof (Hband zlo2 Hzlo2lo Hzlo2hi) as [Hb1 Hb2].
              pose proof (fband_ne (lb (x s)) (Fin xu) zlo2 Hzlo21 Hxle) as Hbn.
              assert (Hmax_zinf : max_zinf (addk_zinf (mul_zinf (addk_zinf (Fin xu) 1) (lb z2)) (-1)) (addk_zinf (mul_zinf (addk_zinf (Fin xu) 1) Pinf) (-1)) = Fin ((xu+1)*zlo2-1)).
              { rewrite Hzlo2. cbn [addk_zinf]. destruct (Z.eq_dec (xu+1) 0) as [Hx1|Hx1].
                - rewrite Hx1. cbn. reflexivity.
                - rewrite mul_zinf_fn by lia. cbn. reflexivity. }
              split.
              -- rewrite <- Eyhi, HyF; cbn [ub]; rewrite Hmax_zinf.
                 apply leq_zinf_min_zinf_glb; [exact Hb1 | ]. change (Fin ((xu+1)*zlo2-1)) with (fymaxZ (Fin xu) zlo2). exact Hbn.
              -- rewrite <- Eyhi, HyF; cbn [ub]; rewrite Hmax_zinf; cbn [fymaxZ]. apply leq_zinf_min_zinf_r.
            * congruence.
        - assert (Hhi0 : ub yF = ub (y s)).
          { rewrite HyF; cbn [ub]; rewrite Hzlo2; cbn [addk_zinf]; rewrite mul_zinf_pinf_fp by lia; cbn; destruct (ub (y s)); reflexivity. }
          assert (Hyheq : ub (y s) = Fin vhi) by (rewrite <- Hhi0; exact Eyhi).
          exists zlo2. split; [exact Hzlo2lo | split; [exact Hzlo2hi | ]].
          pose proof (Hband zlo2 Hzlo2lo Hzlo2hi) as [Hb1 Hb2].
          split.
          -- rewrite <- Hyheq. exact Hb1.
          -- cbn [fymaxZ]. apply leq_zinf_Pinf.
        - congruence. }
      destruct Hexu as [vzs [A [B [C D]]]].
      destruct (Hatt vzs vhi A B Hyfhi_lo Hyfyh C D) as [_ HH]. exact HH.
    - assert (Hhi0 : ub (y s) = Pinf) by (destruct (ub (y s)) eqn:E; try reflexivity; cbn in Hyfyh; contradiction).
      destruct (ub (y t)) as [M| |] eqn:EtH; [ | exact I | ].
      2:{ exfalso. pose proof (contains_hi (y t) fy Hfty) as HH. rewrite EtH in HH. cbn in HH. exact HH. }
      exfalso.
      assert (HfyM : fy <= M) by (pose proof (contains_hi (y t) fy Hfty) as HH; rewrite EtH in HH; cbn in HH; exact HH).
      assert (Hfylo : leq_zinf (lb (y s)) (Fin fy)) by (apply (contains_lo _ _ Hfym)).
      destruct (ub (x s)) as [xu| |] eqn:Exu.
      + destruct (Z.le_gt_cases 0 xu) as [Hu|Hu].
        * destruct (ub z2) as [zh| |] eqn:Eh.
          -- exfalso. rewrite HyF in Eyhi; cbn [ub] in Eyhi; rewrite Hhi0, Hzlo2 in Eyhi; cbn in Eyhi; discriminate.
          -- set (vzs := Z.max zlo2 (Z.max 1 (M + 2))).
             assert (Hz1v : 1 <= vzs) by (unfold vzs; lia).
             assert (HgeM : M + 2 <= vzs) by (unfold vzs; lia).
             assert (Hzgev : zlo2 <= vzs) by (unfold vzs; lia).
             clearbody vzs.
             assert (HB1 : leq_zinf (lb z2) (Fin vzs)) by (rewrite Hzlo2; cbn; lia).
             assert (Hmemy : in_zitv (y s) ((xu+1)*vzs-1)).
             { split; [eapply leq_zinf_trans; [exact Hfylo | ]; cbn; nia | rewrite Hhi0; exact I]. }
             assert (Hbu : leq_zinf (Fin ((xu+1)*vzs-1)) (fymaxZ (Fin xu) vzs)) by (cbn [fymaxZ]; cbn; lia).
             assert (Hbl : leq_zinf (fyminZ (lb (x s)) vzs) (Fin ((xu+1)*vzs-1))).
             { pose proof (fband_ne (lb (x s)) (Fin xu) vzs Hz1v Hxle) as Hbn.
               assert (Efym : fymaxZ (Fin xu) vzs = Fin ((xu+1)*vzs-1)) by reflexivity.
               rewrite Efym in Hbn. exact Hbn. }
             destruct (Hwit vzs ((xu+1)*vzs-1) HB1 (leq_zinf_Pinf _) Hmemy Hbl Hbu) as (_ & Hmyt & _).
             pose proof (contains_hi (y t) ((xu+1)*vzs-1) Hmyt) as HH. rewrite EtH in HH. cbn in HH. nia.
          -- congruence.
        * exfalso. rewrite HyF in Eyhi; cbn [ub] in Eyhi; rewrite Hhi0, Hzlo2 in Eyhi.
          destruct (ub z2) as [zh| |] eqn:Eh; cbn [addk_zinf] in Eyhi.
          -- cbn in Eyhi. discriminate.
          -- destruct (Z.eq_dec (xu+1) 0) as [Hx1|Hx1].
             ++ rewrite Hx1 in Eyhi. cbn in Eyhi. discriminate.
             ++ rewrite mul_zinf_fn in Eyhi by lia. cbn in Eyhi. discriminate.
          -- congruence.
      + destruct (fyminZ (lb (x s)) zlo2) as [tmn| |] eqn:Etm.
        * set (vy := Z.max (M+1) tmn).
          assert (Hmemy : in_zitv (y s) vy).
          { split; [eapply leq_zinf_trans; [exact Hfylo | ]; cbn; unfold vy; lia | rewrite Hhi0; exact I]. }
          assert (Hbu : leq_zinf (Fin vy) (fymaxZ Pinf zlo2)) by (cbn [fymaxZ]; apply leq_zinf_Pinf).
          assert (Hbl : leq_zinf (fyminZ (lb (x s)) zlo2) (Fin vy)) by (rewrite Etm; cbn; unfold vy; lia).
          destruct (Hwit zlo2 vy Hzlo2lo Hzlo2hi Hmemy Hbl Hbu) as (_ & Hmyt & _).
          pose proof (contains_hi (y t) vy Hmyt) as HH. rewrite EtH in HH. cbn in HH. unfold vy in HH. lia.
        * exfalso. apply (fyminZ_not_Pinf (lb (x s)) zlo2 Hxlp). exact Etm.
        * set (vy := M+1).
          assert (Hmemy : in_zitv (y s) vy).
          { split; [eapply leq_zinf_trans; [exact Hfylo | ]; cbn; unfold vy; lia | rewrite Hhi0; exact I]. }
          assert (Hbu : leq_zinf (Fin vy) (fymaxZ Pinf zlo2)) by (cbn [fymaxZ]; apply leq_zinf_Pinf).
          assert (Hbl : leq_zinf (fyminZ (lb (x s)) zlo2) (Fin vy)) by (rewrite Etm; cbn; exact I).
          destruct (Hwit zlo2 vy Hzlo2lo Hzlo2hi Hmemy Hbl Hbu) as (_ & Hmyt & _).
          pose proof (contains_hi (y t) vy Hmyt) as HH. rewrite EtH in HH. cbn in HH. unfold vy in HH. lia.
      + congruence.
    - pose proof (nonempty_bounds _ EY) as [_ HH]; congruence. }
  apply leq_zitv_intro; cbn [lb ub].
  + destruct (Hpickvy zlo2 Hzlo2lo Hzlo2hi) as [vy [Hmy [Hby1 Hby2]]].
    destruct (Hwit zlo2 vy Hzlo2lo Hzlo2hi Hmy Hby1 Hby2) as (_ & _ & Hmzt).
    rewrite Hzlo2. apply (contains_lo (z t) zlo2 Hmzt).
  + destruct (ub z2) as [zhi2| |] eqn:Ehz2.
    * assert (Hlo : leq_zinf (lb z2) (Fin zhi2)) by exact Hz2ne.
      destruct (Hpickvy zhi2 Hlo (leq_zinf_refl _)) as [vy [Hmy [Hby1 Hby2]]].
      destruct (Hwit zhi2 vy Hlo (leq_zinf_refl _) Hmy Hby1 Hby2) as (_ & _ & Hmzt).
      apply (contains_hi (z t) zhi2 Hmzt).
    * destruct (ub (z t)) as [M| |] eqn:Eht.
      -- exfalso.
         assert (Hvzlo : leq_zinf (lb z2) (Fin (Z.max zlo2 (M+1)))) by (rewrite Hzlo2; cbn; lia).
         assert (Hvzhi : leq_zinf (Fin (Z.max zlo2 (M+1))) Pinf) by apply leq_zinf_Pinf.
         destruct (Hpickvy (Z.max zlo2 (M+1)) Hvzlo Hvzhi) as [vy [Hmy [Hby1 Hby2]]].
         destruct (Hwit (Z.max zlo2 (M+1)) vy Hvzlo Hvzhi Hmy Hby1 Hby2) as (_ & _ & Hmzt).
         pose proof (contains_hi (z t) _ Hmzt) as HH. rewrite Eht in HH. cbn in HH. lia.
      -- apply leq_zinf_Pinf.
      -- exfalso. pose proof (contains_hi (z t) fz Hftz) as HH. rewrite Eht in HH. cbn in HH. exact HH.
    * congruence.
Qed.

Lemma fdiv_zitv3_best_feasible : forall s,
  feasible fdiv_rel s -> forall t, preserve_solutions fdiv_rel s t -> leq_zitv3 (fdiv_zitv3 s) t.
Proof.
  intros s Hf t Hct.
  destruct Hf as (fx & fy & fz & Hfin & Hfsol).
  assert (Es : is_not_bot_zitv3 s = true) by (eapply nonempty_is_not_bot_zitv3; exact Hfin).
  destruct (not_bot_zitv3_distributes_cw s Es) as (Esx & Esy & Esz).
  assert (HneOut : is_not_bot_zitv3 (fdiv_zitv3 s) = true)
    by (eapply nonempty_is_not_bot_zitv3; apply fdiv_zitv3_soundness; [exact Hfin | exact Hfsol]).
  unfold fdiv_zitv3 in *. rewrite Es in *. cbn [negb] in *.
  apply join4_sle_cases; [ | | exact HneOut ].
  - intro Ep. apply fdiv_pos_z_zitv3_completeness.
    + apply (fdiv_pos_z_zitv3_not_bot_feasible s Esx Esy Ep).
    + intros vx vy vz Hin Hsol Hvz. apply Hct; assumption.
  - intro En.
    rewrite <- (mir_yz_invol t).
    apply (proj2 (sle3_mir_yz (fdiv_pos_z_zitv3 (neg_yz_zitv3 s)) (neg_yz_zitv3 t))).
    apply fdiv_pos_z_zitv3_completeness.
    + rewrite ne_mir_yz in En.
      assert (Esx' : is_not_bot_zitv (x (neg_yz_zitv3 s)) = true) by (unfold neg_yz_zitv3; cbn [x]; exact Esx).
      assert (Esy' : is_not_bot_zitv (y (neg_yz_zitv3 s)) = true)
        by (unfold neg_yz_zitv3; cbn [y]; rewrite isbot_mirror; exact Esy).
      apply (fdiv_pos_z_zitv3_not_bot_feasible (neg_yz_zitv3 s) Esx' Esy' En).
    + intros vx vy vz Hin Hsol Hvz.
      pose proof (in_mir_yz_inv s vx vy vz Hin) as Hins.
      pose proof (sol_mir vx vy vz Hsol) as Hsols.
      pose proof (Hct vx (- vy) (- vz) Hins Hsols) as Hint.
      pose proof (in_mir_yz t vx (- vy) (- vz) Hint) as Hmt.
      rewrite !Z.opp_involutive in Hmt. exact Hmt.
Qed.

(* ---- neg_xy_zitv3 plumbing + ceiling/floor solution correspondence ---- *)
Lemma neg_xy_invol : forall s, neg_xy_zitv3 (neg_xy_zitv3 s) = s.
Proof.
  intros [ix iy iz]. unfold neg_xy_zitv3; cbn [x y z].
  rewrite !mirror_i_invol. reflexivity.
Qed.

Lemma not_bot_neg_xy : forall s, is_not_bot_zitv3 (neg_xy_zitv3 s) = is_not_bot_zitv3 s.
Proof.
  intros s. unfold is_not_bot_zitv3, neg_xy_zitv3; cbn [x y z].
  rewrite !isbot_mirror. reflexivity.
Qed.

Lemma leq_zitv3_neg_xy : forall a b, leq_zitv3 (neg_xy_zitv3 a) (neg_xy_zitv3 b) <-> leq_zitv3 a b.
Proof.
  intros a b. unfold leq_zitv3. rewrite (not_bot_neg_xy a).
  unfold neg_xy_zitv3; cbn [x y z]. rewrite !leq_zitv_mirror. tauto.
Qed.

Lemma in_neg_xy_inv : forall s vx vy vz,
  in_zitv3 (neg_xy_zitv3 s) vx vy vz -> in_zitv3 s (- vx) (- vy) vz.
Proof.
  intros s vx vy vz H. pose proof (in_neg_xy (neg_xy_zitv3 s) vx vy vz H) as H2.
  rewrite neg_xy_invol in H2. exact H2.
Qed.

Lemma cdiv_zitv3_best_feasible : forall s,
  feasible cdiv_rel s -> forall t, preserve_solutions cdiv_rel s t -> leq_zitv3 (cdiv_zitv3 s) t.
Proof.
  intros s Hf t Hct.
  destruct Hf as (fx & fy & fz & Hfin & Hfcs).
  assert (Es : is_not_bot_zitv3 s = true) by (eapply nonempty_is_not_bot_zitv3; exact Hfin).
  destruct (not_bot_zitv3_distributes_cw s Es) as (Esx & Esy & Esz).
  assert (HneOut : is_not_bot_zitv3 (cdiv_zitv3 s) = true)
    by (eapply nonempty_is_not_bot_zitv3; apply cdiv_zitv3_soundness; [exact Hfin | exact Hfcs]).
  unfold cdiv_zitv3 in *. rewrite Es in *. cbn [negb] in *.
  apply join4_sle_cases; [ | | exact HneOut ].
  - intro Ep. rewrite not_bot_neg_xy in Ep.
    rewrite <- (neg_xy_invol t).
    apply (proj2 (leq_zitv3_neg_xy (fdiv_pos_z_zitv3 (neg_xy_zitv3 s)) (neg_xy_zitv3 t))).
    apply fdiv_pos_z_zitv3_completeness.
    + assert (Esx' : is_not_bot_zitv (x (neg_xy_zitv3 s)) = true)
        by (unfold neg_xy_zitv3; cbn [x]; rewrite isbot_mirror; exact Esx).
      assert (Esy' : is_not_bot_zitv (y (neg_xy_zitv3 s)) = true)
        by (unfold neg_xy_zitv3; cbn [y]; rewrite isbot_mirror; exact Esy).
      apply (fdiv_pos_z_zitv3_not_bot_feasible (neg_xy_zitv3 s) Esx' Esy' Ep).
    + intros vx vy vz Hin Hsol Hvz.
      pose proof (in_neg_xy_inv s vx vy vz Hin) as Hins.
      pose proof (fdiv_cdiv_xy_equiv vx vy vz Hsol) as Hcs.
      pose proof (Hct (- vx) (- vy) vz Hins Hcs) as Hint.
      pose proof (in_neg_xy t (- vx) (- vy) vz Hint) as Hmt.
      rewrite !Z.opp_involutive in Hmt. exact Hmt.
  - intro En. rewrite ne_mir_xz in En.
    rewrite <- (mir_xz_invol t).
    apply (proj2 (sle3_mir_xz (fdiv_pos_z_zitv3 (neg_xz_zitv3 s)) (neg_xz_zitv3 t))).
    apply fdiv_pos_z_zitv3_completeness.
    + assert (Esx' : is_not_bot_zitv (x (neg_xz_zitv3 s)) = true)
        by (unfold neg_xz_zitv3; cbn [x]; rewrite isbot_mirror; exact Esx).
      assert (Esy' : is_not_bot_zitv (y (neg_xz_zitv3 s)) = true) by (unfold neg_xz_zitv3; cbn [y]; exact Esy).
      apply (fdiv_pos_z_zitv3_not_bot_feasible (neg_xz_zitv3 s) Esx' Esy' En).
    + intros vx vy vz Hin Hsol Hvz.
      pose proof (in_mir_xz_inv s vx vy vz Hin) as Hins.
      pose proof (fdiv_cdiv_xz_equiv vx vy vz Hsol) as Hcs.
      pose proof (Hct (- vx) vy (- vz) Hins Hcs) as Hint.
      pose proof (in_neg_xz_zitv3 t (- vx) vy (- vz) Hint) as Hmt.
      rewrite !Z.opp_involutive in Hmt. exact Hmt.
Qed.

Lemma ediv_zitv3_best_feasible : forall s,
  feasible ediv_rel s -> forall t, preserve_solutions ediv_rel s t -> leq_zitv3 (ediv_zitv3 s) t.
Proof.
  intros s Hf t Hct.
  destruct Hf as (fx & fy & fz & Hfin & Hfes).
  assert (Es : is_not_bot_zitv3 s = true) by (eapply nonempty_is_not_bot_zitv3; exact Hfin).
  destruct (not_bot_zitv3_distributes_cw s Es) as (Esx & Esy & Esz).
  assert (HneOut : is_not_bot_zitv3 (ediv_zitv3 s) = true)
    by (eapply nonempty_is_not_bot_zitv3; apply ediv_zitv3_soundness; [exact Hfin | exact Hfes]).
  unfold ediv_zitv3 in *. rewrite Es in *. cbn [negb] in *.
  apply join4_sle_cases; [ | | exact HneOut ].
  - intro Ep. apply fdiv_pos_z_zitv3_completeness.
    + apply (fdiv_pos_z_zitv3_not_bot_feasible s Esx Esy Ep).
    + intros vx vy vz Hin Hsol Hvz.
      apply Hct; [exact Hin | apply fdiv_ediv_equiv_if_z_lt_0; [exact Hsol | lia]].
  - intro En. rewrite ne_mir_xz in En.
    rewrite <- (mir_xz_invol t).
    apply (proj2 (sle3_mir_xz (fdiv_pos_z_zitv3 (neg_xz_zitv3 s)) (neg_xz_zitv3 t))).
    apply fdiv_pos_z_zitv3_completeness.
    + assert (Esx' : is_not_bot_zitv (x (neg_xz_zitv3 s)) = true)
        by (unfold neg_xz_zitv3; cbn [x]; rewrite isbot_mirror; exact Esx).
      assert (Esy' : is_not_bot_zitv (y (neg_xz_zitv3 s)) = true) by (unfold neg_xz_zitv3; cbn [y]; exact Esy).
      apply (fdiv_pos_z_zitv3_not_bot_feasible (neg_xz_zitv3 s) Esx' Esy' En).
    + intros vx vy vz Hin Hsol Hvz.
      pose proof (in_mir_xz_inv s vx vy vz Hin) as Hins.
      pose proof (fdiv_ediv_xz_equiv_if_z_lt_0 vx vy vz Hsol ltac:(lia)) as Hes.
      pose proof (Hct (- vx) vy (- vz) Hins Hes) as Hint.
      pose proof (in_neg_xz_zitv3 t (- vx) vy (- vz) Hint) as Hmt.
      rewrite !Z.opp_involutive in Hmt. exact Hmt.
Qed.

(* completeness on infeasible inputs: a non-empty output implies a solution
   (contrapositive: no solution in s => the output is empty = bottom) *)

Theorem fdiv_zitv3_not_bot_feasible : forall s,
  is_not_bot_zitv3 (fdiv_zitv3 s) = true -> feasible fdiv_rel s.
Proof.
  intros s Hne. unfold fdiv_zitv3 in Hne.
  destruct (is_not_bot_zitv3 s) eqn:Es; [ | cbn in Hne; congruence ].
  cbn [negb] in Hne.
  destruct (not_bot_zitv3_distributes_cw s Es) as (Esx & Esy & Esz).
  unfold join_zitv3 in Hne.
  destruct (is_not_bot_zitv3 (fdiv_pos_z_zitv3 s)) eqn:Ep; cbn [negb] in Hne.
  - destruct (fdiv_pos_z_zitv3_not_bot_feasible s Esx Esy Ep) as (vx & vy & vz & Hin & Hsol & Hvz).
    exists vx, vy, vz. split; assumption.
  - rewrite ne_mir_yz in Hne.
    assert (Esx' : is_not_bot_zitv (x (neg_yz_zitv3 s)) = true) by (unfold neg_yz_zitv3; cbn [x]; exact Esx).
    assert (Esy' : is_not_bot_zitv (y (neg_yz_zitv3 s)) = true)
      by (unfold neg_yz_zitv3; cbn [y]; rewrite isbot_mirror; exact Esy).
    destruct (fdiv_pos_z_zitv3_not_bot_feasible (neg_yz_zitv3 s) Esx' Esy' Hne) as (vx & vy & vz & Hin & Hsol & Hvz).
    exists vx, (- vy), (- vz).
    split; [ apply in_mir_yz_inv; exact Hin | apply sol_mir; exact Hsol ].
Qed.

Theorem cdiv_zitv3_not_bot_feasible : forall s,
  is_not_bot_zitv3 (cdiv_zitv3 s) = true -> feasible cdiv_rel s.
Proof.
  intros s Hne. unfold cdiv_zitv3 in Hne.
  destruct (is_not_bot_zitv3 s) eqn:Es; [ | cbn in Hne; congruence ].
  cbn [negb] in Hne.
  destruct (not_bot_zitv3_distributes_cw s Es) as (Esx & Esy & Esz).
  unfold join_zitv3 in Hne.
  destruct (is_not_bot_zitv3 (neg_xy_zitv3 (fdiv_pos_z_zitv3 (neg_xy_zitv3 s)))) eqn:Ep; cbn [negb] in Hne.
  - rewrite not_bot_neg_xy in Ep.
    assert (Esx' : is_not_bot_zitv (x (neg_xy_zitv3 s)) = true)
      by (unfold neg_xy_zitv3; cbn [x]; rewrite isbot_mirror; exact Esx).
    assert (Esy' : is_not_bot_zitv (y (neg_xy_zitv3 s)) = true)
      by (unfold neg_xy_zitv3; cbn [y]; rewrite isbot_mirror; exact Esy).
    destruct (fdiv_pos_z_zitv3_not_bot_feasible (neg_xy_zitv3 s) Esx' Esy' Ep) as (vx & vy & vz & Hin & Hsol & Hvz).
    exists (- vx), (- vy), vz.
    split; [ apply in_neg_xy_inv; exact Hin | apply fdiv_cdiv_xy_equiv; exact Hsol ].
  - rewrite ne_mir_xz in Hne.
    assert (Esx' : is_not_bot_zitv (x (neg_xz_zitv3 s)) = true)
      by (unfold neg_xz_zitv3; cbn [x]; rewrite isbot_mirror; exact Esx).
    assert (Esy' : is_not_bot_zitv (y (neg_xz_zitv3 s)) = true) by (unfold neg_xz_zitv3; cbn [y]; exact Esy).
    destruct (fdiv_pos_z_zitv3_not_bot_feasible (neg_xz_zitv3 s) Esx' Esy' Hne) as (vx & vy & vz & Hin & Hsol & Hvz).
    exists (- vx), vy, (- vz).
    split; [ apply in_mir_xz_inv; exact Hin | apply fdiv_cdiv_xz_equiv; exact Hsol ].
Qed.

Theorem ediv_zitv3_not_bot_feasible : forall s,
  is_not_bot_zitv3 (ediv_zitv3 s) = true -> feasible ediv_rel s.
Proof.
  intros s Hne. unfold ediv_zitv3 in Hne.
  destruct (is_not_bot_zitv3 s) eqn:Es; [ | cbn in Hne; congruence ].
  cbn [negb] in Hne.
  destruct (not_bot_zitv3_distributes_cw s Es) as (Esx & Esy & Esz).
  unfold join_zitv3 in Hne.
  destruct (is_not_bot_zitv3 (fdiv_pos_z_zitv3 s)) eqn:Ep; cbn [negb] in Hne.
  - destruct (fdiv_pos_z_zitv3_not_bot_feasible s Esx Esy Ep) as (vx & vy & vz & Hin & Hsol & Hvz).
    exists vx, vy, vz. split; [exact Hin | apply fdiv_ediv_equiv_if_z_lt_0; [exact Hsol | lia]].
  - rewrite ne_mir_xz in Hne.
    assert (Esx' : is_not_bot_zitv (x (neg_xz_zitv3 s)) = true)
      by (unfold neg_xz_zitv3; cbn [x]; rewrite isbot_mirror; exact Esx).
    assert (Esy' : is_not_bot_zitv (y (neg_xz_zitv3 s)) = true) by (unfold neg_xz_zitv3; cbn [y]; exact Esy).
    destruct (fdiv_pos_z_zitv3_not_bot_feasible (neg_xz_zitv3 s) Esx' Esy' Hne) as (vx & vy & vz & Hin & Hsol & Hvz).
    exists (- vx), vy, (- vz).
    split; [ apply in_mir_xz_inv; exact Hin | apply fdiv_ediv_xz_equiv_if_z_lt_0; [exact Hsol | lia] ].
Qed.

(* ---- best abstract transformer, UNCONDITIONAL (no feasibility hypothesis):
        under the quotient order an empty output is bottom (below every [t]);
        a non-empty one is feasible (via ne-feasibility), so [_best_feasible]
        applies. *)
Theorem fdiv_zitv3_completeness : forall s t, preserve_solutions fdiv_rel s t -> leq_zitv3 (fdiv_zitv3 s) t.
Proof.
  intros s t Hct. destruct (is_not_bot_zitv3 (fdiv_zitv3 s)) eqn:E;
    [ exact (fdiv_zitv3_best_feasible s (fdiv_zitv3_not_bot_feasible s E) t Hct) | apply bot_is_leq_all_zitv3; exact E ].
Qed.
Theorem cdiv_zitv3_completeness : forall s t, preserve_solutions cdiv_rel s t -> leq_zitv3 (cdiv_zitv3 s) t.
Proof.
  intros s t Hct. destruct (is_not_bot_zitv3 (cdiv_zitv3 s)) eqn:E;
    [ exact (cdiv_zitv3_best_feasible s (cdiv_zitv3_not_bot_feasible s E) t Hct) | apply bot_is_leq_all_zitv3; exact E ].
Qed.
Theorem ediv_zitv3_completeness : forall s t, preserve_solutions ediv_rel s t -> leq_zitv3 (ediv_zitv3 s) t.
Proof.
  intros s t Hct. destruct (is_not_bot_zitv3 (ediv_zitv3 s)) eqn:E;
    [ exact (ediv_zitv3_best_feasible s (ediv_zitv3_not_bot_feasible s E) t Hct) | apply bot_is_leq_all_zitv3; exact E ].
Qed.

(* ================================================================== *)
(** ** Closure-operator properties of the four propagators             *)
(*                                                                     *)
(*  A generic derivation ([closure_laws], zitv): any propagator that is *)
(*  SOUND, a best abstract transformer, and ne-feasible is an           *)
(*  UNCONDITIONAL lower closure operator over the quotient order --      *)
(*  reductive, monotone, and idempotent up to the bottom equivalence ~. *)
(*  Instantiated for truncated/floor/ceiling/euclidean.                 *)
(* ================================================================== *)

(* Under the QUOTIENT order, soundness + best-transformer + ne-feasibility
   make each propagator an UNCONDITIONAL lower closure operator, via the
   generic [closure_laws] of zitv: reductive, monotone, and idempotent up
   to the bottom equivalence ~ (mutual [leq_zitv3]).  No feasibility guard. *)

(* Floor *)
Theorem fdiv_zitv3_reductive : forall s, leq_zitv3 (fdiv_zitv3 s) s.
Proof. exact (proj1 (closure_laws fdiv_rel fdiv_zitv3 fdiv_zitv3_soundness (fun s _ => fdiv_zitv3_completeness s) fdiv_zitv3_not_bot_feasible)). Qed.

Theorem fdiv_zitv3_monotone : forall s t, leq_zitv3 s t -> leq_zitv3 (fdiv_zitv3 s) (fdiv_zitv3 t).
Proof. exact (proj1 (proj2 (closure_laws fdiv_rel fdiv_zitv3 fdiv_zitv3_soundness (fun s _ => fdiv_zitv3_completeness s) fdiv_zitv3_not_bot_feasible))). Qed.

Theorem fdiv_zitv3_idempotent : forall s,
  leq_zitv3 (fdiv_zitv3 (fdiv_zitv3 s)) (fdiv_zitv3 s) /\ leq_zitv3 (fdiv_zitv3 s) (fdiv_zitv3 (fdiv_zitv3 s)).
Proof. exact (proj2 (proj2 (closure_laws fdiv_rel fdiv_zitv3 fdiv_zitv3_soundness (fun s _ => fdiv_zitv3_completeness s) fdiv_zitv3_not_bot_feasible))). Qed.

(* Ceiling *)
Theorem cdiv_zitv3_reductive : forall s, leq_zitv3 (cdiv_zitv3 s) s.
Proof. exact (proj1 (closure_laws cdiv_rel cdiv_zitv3 cdiv_zitv3_soundness (fun s _ => cdiv_zitv3_completeness s) cdiv_zitv3_not_bot_feasible)). Qed.

Theorem cdiv_zitv3_monotone : forall s t, leq_zitv3 s t -> leq_zitv3 (cdiv_zitv3 s) (cdiv_zitv3 t).
Proof. exact (proj1 (proj2 (closure_laws cdiv_rel cdiv_zitv3 cdiv_zitv3_soundness (fun s _ => cdiv_zitv3_completeness s) cdiv_zitv3_not_bot_feasible))). Qed.

Theorem cdiv_zitv3_idempotent : forall s,
  leq_zitv3 (cdiv_zitv3 (cdiv_zitv3 s)) (cdiv_zitv3 s) /\ leq_zitv3 (cdiv_zitv3 s) (cdiv_zitv3 (cdiv_zitv3 s)).
Proof. exact (proj2 (proj2 (closure_laws cdiv_rel cdiv_zitv3 cdiv_zitv3_soundness (fun s _ => cdiv_zitv3_completeness s) cdiv_zitv3_not_bot_feasible))). Qed.

(* Euclidean *)
Theorem ediv_zitv3_reductive : forall s, leq_zitv3 (ediv_zitv3 s) s.
Proof. exact (proj1 (closure_laws ediv_rel ediv_zitv3 ediv_zitv3_soundness (fun s _ => ediv_zitv3_completeness s) ediv_zitv3_not_bot_feasible)). Qed.

Theorem ediv_zitv3_monotone : forall s t, leq_zitv3 s t -> leq_zitv3 (ediv_zitv3 s) (ediv_zitv3 t).
Proof. exact (proj1 (proj2 (closure_laws ediv_rel ediv_zitv3 ediv_zitv3_soundness (fun s _ => ediv_zitv3_completeness s) ediv_zitv3_not_bot_feasible))). Qed.

Theorem ediv_zitv3_idempotent : forall s,
  leq_zitv3 (ediv_zitv3 (ediv_zitv3 s)) (ediv_zitv3 s) /\ leq_zitv3 (ediv_zitv3 s) (ediv_zitv3 (ediv_zitv3 s)).
Proof. exact (proj2 (proj2 (closure_laws ediv_rel ediv_zitv3 ediv_zitv3_soundness (fun s _ => ediv_zitv3_completeness s) ediv_zitv3_not_bot_feasible))). Qed.

(* ================================================================== *)
(** ** Truncated-integer division via the FLOOR solver + disjunction
       composition (moved here from the former tdiv.v).

    Built from the floor positive-slice solver [fdiv_pos_z_zitv3] and a four-way
    sign-quadrant decomposition (y-sign x z-sign); soundness/completeness
    compose over the disjunction (Prop 4).  The OLD direct tymin/tymax proof
    of the same operation lives in old_tdiv.v ([tdiv_fast_zitv3]). *)
(* ================================================================== *)

Definition tdiv_zitv3 (s : zitv3) : zitv3 :=
  if negb (is_not_bot_zitv3 s) then s
  else join_zitv3 (fdiv_pos_z_zitv3 (pos_y s))
       (join_zitv3 (neg_xz_zitv3 (fdiv_pos_z_zitv3 (neg_xz_zitv3 (pos_y s))))
       (join_zitv3 (neg_xy_zitv3 (fdiv_pos_z_zitv3 (neg_xy_zitv3 (neg_y s))))
              (neg_yz_zitv3 (fdiv_pos_z_zitv3 (neg_yz_zitv3 (neg_y s)))))).




(* ================================================================== *)
(** ** (B) [fdiv_pos_z_zitv3] output non-emptiness reflects to its input      *)
(* ================================================================== *)



Lemma zfp_sx_sub : forall s,
  leq_zinf (lb (x s)) (lb (x (fdiv_pos_z_zitv3 s)))
  /\ leq_zinf (ub (x (fdiv_pos_z_zitv3 s))) (ub (x s)).
Proof.
  intros s. unfold fdiv_pos_z_zitv3; cbv zeta.
  destruct (negb (is_not_bot_zitv _)); [ cbn [x lb ub]; split; apply leq_zinf_refl | ].
  destruct (negb (is_not_bot_zitv _)); [ cbn [x lb ub]; split; apply leq_zinf_refl | ].
  destruct (negb (is_not_bot_zitv _)); [ cbn [x lb ub]; split; apply leq_zinf_refl | ].
  cbn [x lb ub]. split; [apply leq_zinf_max_zinf_l | apply leq_zinf_min_zinf_l].
Qed.

Lemma zfp_sy_sub : forall s,
  leq_zinf (lb (y s)) (lb (y (fdiv_pos_z_zitv3 s)))
  /\ leq_zinf (ub (y (fdiv_pos_z_zitv3 s))) (ub (y s)).
Proof.
  intros s. unfold fdiv_pos_z_zitv3; cbv zeta.
  destruct (negb (is_not_bot_zitv _)); [ cbn [y lb ub]; split; apply leq_zinf_refl | ].
  destruct (negb (is_not_bot_zitv _)); [ cbn [y lb ub]; split; apply leq_zinf_refl | ].
  destruct (negb (is_not_bot_zitv _)); cbn [y lb ub]; split;
    solve [ apply leq_zinf_refl | apply leq_zinf_max_zinf_l | apply leq_zinf_min_zinf_l ].
Qed.

Lemma fdiv_zitv3_pos_z_not_bot_implies_not_bot_cw : forall s,
  is_not_bot_zitv3 (fdiv_pos_z_zitv3 s) = true ->
  is_not_bot_zitv (x s) = true /\ is_not_bot_zitv (y s) = true.
Proof.
  intros s Hne. destruct (not_bot_zitv3_distributes_cw _ Hne) as (Hx & Hy & _).
  destruct (zfp_sx_sub s) as [Hxl Hxh]. destruct (zfp_sy_sub s) as [Hyl Hyh].
  split.
  - apply (nonempty_sub (x (fdiv_pos_z_zitv3 s)) (x s) Hxl Hxh Hx).
  - apply (nonempty_sub (y (fdiv_pos_z_zitv3 s)) (y s) Hyl Hyh Hy).
Qed.

(* ================================================================== *)
(** ** (C) Soundness                                                   *)
(* ================================================================== *)

Theorem tdiv_zitv3_soundness : forall s vx vy vz,
  in_zitv3 s vx vy vz -> tdiv_rel vx vy vz -> in_zitv3 (tdiv_zitv3 s) vx vy vz.
Proof.
  intros s vx vy vz Hin Hts.
  assert (Hne : is_not_bot_zitv3 s = true) by (eapply nonempty_is_not_bot_zitv3; exact Hin).
  unfold tdiv_zitv3. rewrite Hne. cbn [negb].
  destruct (Z_le_gt_dec 0 vy) as [Hyp|Hyn];
    destruct (Z.lt_total vz 0) as [Hzn|[Hz0|Hzp]].
  - (* 0<=vy, vz<0 : Q2 *)
    apply in_join4_r. apply in_join4_l.
    replace vx with (- - vx) by lia. replace vz with (- - vz) by lia.
    apply in_neg_xz_zitv3. apply fdiv_pos_z_zitv3_soundness.
    + apply in_neg_xz_zitv3. apply contains_pos_y; [exact Hin | lia].
    + apply tdiv_rel_q2; [exact Hts | lia | lia].
    + lia.
  - exfalso. apply (proj1 Hts); exact Hz0.
  - (* 0<=vy, 0<vz : Q1 *)
    apply in_join4_l. apply fdiv_pos_z_zitv3_soundness.
    + apply contains_pos_y; [exact Hin | lia].
    + apply tdiv_rel_q1; [exact Hts | lia | lia].
    + lia.
  - (* vy<0, vz<0 : Q4 *)
    apply in_join4_r. apply in_join4_r. apply in_join4_r.
    replace vy with (- - vy) by lia. replace vz with (- - vz) by lia.
    apply in_mir_yz. apply fdiv_pos_z_zitv3_soundness.
    + apply in_mir_yz. apply contains_neg_y; [exact Hin | lia].
    + apply tdiv_rel_q4; [exact Hts | lia | lia].
    + lia.
  - exfalso. apply (proj1 Hts); exact Hz0.
  - (* vy<0, 0<vz : Q3 *)
    apply in_join4_r. apply in_join4_r. apply in_join4_l.
    replace vx with (- - vx) by lia. replace vy with (- - vy) by lia.
    apply in_neg_xy. apply fdiv_pos_z_zitv3_soundness.
    + apply in_neg_xy. apply contains_neg_y; [exact Hin | lia].
    + apply tdiv_rel_q3; [exact Hts | lia | lia].
    + lia.
Qed.



(* ================================================================== *)
(** ** (E) Best abstract transformer on feasible inputs                *)
(* ================================================================== *)

Theorem tdiv_zitv3_best_feasible : forall s,
  feasible tdiv_rel s -> forall t, preserve_solutions tdiv_rel s t -> leq_zitv3 (tdiv_zitv3 s) t.
Proof.
  intros s Hf t Hct.
  destruct Hf as (fx & fy & fz & Hfin & Hfts).
  assert (Es : is_not_bot_zitv3 s = true) by (eapply nonempty_is_not_bot_zitv3; exact Hfin).
  destruct (not_bot_zitv3_distributes_cw s Es) as (Esx & Esy & Esz).
  assert (HneOut : is_not_bot_zitv3 (tdiv_zitv3 s) = true)
    by (eapply nonempty_is_not_bot_zitv3; apply tdiv_zitv3_soundness; [exact Hfin | exact Hfts]).
  unfold tdiv_zitv3 in *. rewrite Es in *. cbn [negb] in *.
  apply geq_cw_implies_geq_join; [ | | | | exact HneOut ].
  - (* Q1 *)
    intro HneQ. destruct (fdiv_zitv3_pos_z_not_bot_implies_not_bot_cw _ HneQ) as [Hsx Hsy].
    apply fdiv_pos_z_zitv3_completeness.
    + apply (fdiv_pos_z_zitv3_not_bot_feasible (pos_y s) Hsx Hsy HneQ).
    + intros a0 b0 c0 Hinp Hsol Hc1.
      destruct (contains_pos_y_inv _ _ _ _ Hinp) as [Hins Hb].
      apply Hct; [exact Hins | apply sol_q1; [exact Hsol | exact Hb | exact Hc1]].
  - (* Q2 *)
    intro HneQ. rewrite <- (mir_xz_invol t).
    apply (proj2 (sle3_mir_xz (fdiv_pos_z_zitv3 (neg_xz_zitv3 (pos_y s))) (neg_xz_zitv3 t))).
    rewrite ne_mir_xz in HneQ.
    destruct (fdiv_zitv3_pos_z_not_bot_implies_not_bot_cw _ HneQ) as [Hsx Hsy].
    apply fdiv_pos_z_zitv3_completeness.
    + apply (fdiv_pos_z_zitv3_not_bot_feasible (neg_xz_zitv3 (pos_y s)) Hsx Hsy HneQ).
    + intros a0 b0 c0 Hinp Hsol Hc1.
      pose proof (in_mir_xz_inv _ _ _ _ Hinp) as Hins0.
      destruct (contains_pos_y_inv _ _ _ _ Hins0) as [Hins Hb].
      pose proof (sol_q2 a0 b0 c0 Hsol Hb Hc1) as Hts0.
      pose proof (Hct _ _ _ Hins Hts0) as Hint.
      pose proof (in_neg_xz_zitv3 t (- a0) b0 (- c0) Hint) as Hmt.
      rewrite !Z.opp_involutive in Hmt. exact Hmt.
  - (* Q3 *)
    intro HneQ. rewrite <- (neg_xy_invol t).
    apply (proj2 (leq_zitv3_neg_xy (fdiv_pos_z_zitv3 (neg_xy_zitv3 (neg_y s))) (neg_xy_zitv3 t))).
    rewrite not_bot_neg_xy in HneQ.
    destruct (fdiv_zitv3_pos_z_not_bot_implies_not_bot_cw _ HneQ) as [Hsx Hsy].
    apply fdiv_pos_z_zitv3_completeness.
    + apply (fdiv_pos_z_zitv3_not_bot_feasible (neg_xy_zitv3 (neg_y s)) Hsx Hsy HneQ).
    + intros a0 b0 c0 Hinp Hsol Hc1.
      pose proof (in_neg_xy_inv _ _ _ _ Hinp) as Hins0.
      destruct (contains_neg_y_inv _ _ _ _ Hins0) as [Hins Hb].
      pose proof (sol_q3 a0 b0 c0 Hsol ltac:(lia) Hc1) as Hts0.
      pose proof (Hct _ _ _ Hins Hts0) as Hint.
      pose proof (in_neg_xy t (- a0) (- b0) c0 Hint) as Hmt.
      rewrite !Z.opp_involutive in Hmt. exact Hmt.
  - (* Q4 *)
    intro HneQ. rewrite <- (mir_yz_invol t).
    apply (proj2 (sle3_mir_yz (fdiv_pos_z_zitv3 (neg_yz_zitv3 (neg_y s))) (neg_yz_zitv3 t))).
    rewrite ne_mir_yz in HneQ.
    destruct (fdiv_zitv3_pos_z_not_bot_implies_not_bot_cw _ HneQ) as [Hsx Hsy].
    apply fdiv_pos_z_zitv3_completeness.
    + apply (fdiv_pos_z_zitv3_not_bot_feasible (neg_yz_zitv3 (neg_y s)) Hsx Hsy HneQ).
    + intros a0 b0 c0 Hinp Hsol Hc1.
      pose proof (in_mir_yz_inv _ _ _ _ Hinp) as Hins0.
      destruct (contains_neg_y_inv _ _ _ _ Hins0) as [Hins Hb].
      pose proof (sol_q4 a0 b0 c0 Hsol ltac:(lia) Hc1) as Hts0.
      pose proof (Hct _ _ _ Hins Hts0) as Hint.
      pose proof (in_mir_yz t a0 (- b0) (- c0) Hint) as Hmt.
      rewrite !Z.opp_involutive in Hmt. exact Hmt.
Qed.

(* ================================================================== *)
(** ** (F) Non-empty output implies feasibility                        *)
(* ================================================================== *)

Theorem tdiv_zitv3_not_bot_feasible : forall s,
  is_not_bot_zitv3 (tdiv_zitv3 s) = true -> feasible tdiv_rel s.
Proof.
  intros s Hne. unfold tdiv_zitv3 in Hne.
  destruct (is_not_bot_zitv3 s) eqn:Es; [ | cbn in Hne; congruence ].
  cbn [negb] in Hne.
  destruct (not_bot_zitv3_distributes_cw s Es) as (Esx & Esy & Esz).
  destruct (join_no_bot_implies_one_no_bot _ _ Hne) as [H1 | Hne2].
  - (* Q1 *)
    destruct (fdiv_zitv3_pos_z_not_bot_implies_not_bot_cw _ H1) as [Hsx Hsy].
    destruct (fdiv_pos_z_zitv3_not_bot_feasible (pos_y s) Hsx Hsy H1)
      as (vx & vy & vz & Hin & Hsol & Hvz).
    destruct (contains_pos_y_inv _ _ _ _ Hin) as [Hins Hb].
    exists vx, vy, vz. split; [exact Hins | apply sol_q1; [exact Hsol | exact Hb | exact Hvz]].
  - destruct (join_no_bot_implies_one_no_bot _ _ Hne2) as [H2 | Hne3].
    + (* Q2 *)
      rewrite ne_mir_xz in H2.
      destruct (fdiv_zitv3_pos_z_not_bot_implies_not_bot_cw _ H2) as [Hsx Hsy].
      destruct (fdiv_pos_z_zitv3_not_bot_feasible (neg_xz_zitv3 (pos_y s)) Hsx Hsy H2)
        as (vx & vy & vz & Hin & Hsol & Hvz).
      pose proof (in_mir_xz_inv _ _ _ _ Hin) as Hins0.
      destruct (contains_pos_y_inv _ _ _ _ Hins0) as [Hins Hb].
      exists (- vx), vy, (- vz).
      split; [exact Hins | apply sol_q2; [exact Hsol | exact Hb | exact Hvz]].
    + destruct (join_no_bot_implies_one_no_bot _ _ Hne3) as [H3 | H4].
      * (* Q3 *)
        rewrite not_bot_neg_xy in H3.
        destruct (fdiv_zitv3_pos_z_not_bot_implies_not_bot_cw _ H3) as [Hsx Hsy].
        destruct (fdiv_pos_z_zitv3_not_bot_feasible (neg_xy_zitv3 (neg_y s)) Hsx Hsy H3)
          as (vx & vy & vz & Hin & Hsol & Hvz).
        pose proof (in_neg_xy_inv _ _ _ _ Hin) as Hins0.
        destruct (contains_neg_y_inv _ _ _ _ Hins0) as [Hins Hb].
        exists (- vx), (- vy), vz.
        split; [exact Hins | apply sol_q3; [exact Hsol | lia | exact Hvz]].
      * (* Q4 *)
        rewrite ne_mir_yz in H4.
        destruct (fdiv_zitv3_pos_z_not_bot_implies_not_bot_cw _ H4) as [Hsx Hsy].
        destruct (fdiv_pos_z_zitv3_not_bot_feasible (neg_yz_zitv3 (neg_y s)) Hsx Hsy H4)
          as (vx & vy & vz & Hin & Hsol & Hvz).
        pose proof (in_mir_yz_inv _ _ _ _ Hin) as Hins0.
        destruct (contains_neg_y_inv _ _ _ _ Hins0) as [Hins Hb].
        exists vx, (- vy), (- vz).
        split; [exact Hins | apply sol_q4; [exact Hsol | lia | exact Hvz]].
Qed.

(* ================================================================== *)
(** ** (G) Completeness (unconditional, quotient order)                *)
(* ================================================================== *)

Theorem tdiv_zitv3_completeness : forall s t, preserve_solutions tdiv_rel s t -> leq_zitv3 (tdiv_zitv3 s) t.
Proof.
  intros s t Hct. destruct (is_not_bot_zitv3 (tdiv_zitv3 s)) eqn:E;
    [ exact (tdiv_zitv3_best_feasible s (tdiv_zitv3_not_bot_feasible s E) t Hct)
    | apply bot_is_leq_all_zitv3; exact E ].
Qed.

(* [tdiv_zitv3] is a CLOSURE OPERATOR (reductive, monotone, idempotent up to ~):
   for free from soundness + completeness + ne-feasibility via [closure_laws]. *)
Theorem tdiv_zitv3_reductive : forall s, leq_zitv3 (tdiv_zitv3 s) s.
Proof. exact (proj1 (closure_laws tdiv_rel tdiv_zitv3 tdiv_zitv3_soundness (fun s _ => tdiv_zitv3_completeness s) tdiv_zitv3_not_bot_feasible)). Qed.
Theorem tdiv_zitv3_monotone : forall s t, leq_zitv3 s t -> leq_zitv3 (tdiv_zitv3 s) (tdiv_zitv3 t).
Proof. exact (proj1 (proj2 (closure_laws tdiv_rel tdiv_zitv3 tdiv_zitv3_soundness (fun s _ => tdiv_zitv3_completeness s) tdiv_zitv3_not_bot_feasible))). Qed.
Theorem tdiv_zitv3_idempotent : forall s,
  leq_zitv3 (tdiv_zitv3 (tdiv_zitv3 s)) (tdiv_zitv3 s) /\ leq_zitv3 (tdiv_zitv3 s) (tdiv_zitv3 (tdiv_zitv3 s)).
Proof. exact (proj2 (proj2 (closure_laws tdiv_rel tdiv_zitv3 tdiv_zitv3_soundness (fun s _ => tdiv_zitv3_completeness s) tdiv_zitv3_not_bot_feasible))). Qed.

(* Complete on singleton: on a fully-fixed store, a non-empty output forces the
   assignment to be an actual solution.  Immediate from [tdiv_zitv3_not_bot_feasible]
   (tdiv_zitv3 is the best propagator): a non-empty output makes the slice feasible,
   and on a singleton the only feasible point is (vx,vy,vz) itself. *)
Theorem tdiv_zitv3_singleton_complete : forall s vx vy vz,
  x s = ZItv (Fin vx) (Fin vx) ->
  y s = ZItv (Fin vy) (Fin vy) ->
  z s = ZItv (Fin vz) (Fin vz) ->
  is_not_bot_zitv3 (tdiv_zitv3 s) = true -> tdiv_rel vx vy vz.
Proof.
  intros s vx vy vz Hx Hy Hz Hne.
  destruct (tdiv_zitv3_not_bot_feasible s Hne) as (vx' & vy' & vz' & Hin & Hts).
  destruct Hin as (Hmx & Hmy & Hmz).
  rewrite Hx in Hmx; rewrite Hy in Hmy; rewrite Hz in Hmz.
  unfold in_zitv in Hmx, Hmy, Hmz; cbn in Hmx, Hmy, Hmz.
  destruct Hmx as [Hax Hbx]; destruct Hmy as [Hay Hby]; destruct Hmz as [Haz Hbz].
  assert (vx' = vx) by lia; assert (vy' = vy) by lia; assert (vz' = vz) by lia; subst.
  exact Hts.
Qed.
