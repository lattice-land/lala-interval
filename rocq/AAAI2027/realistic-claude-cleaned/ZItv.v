(** * zitv: consolidated interval + division machinery

    Self-contained merge of the [zitv], [fdiv2] and [fdiv3] modules (finite
    interval infrastructure, the compressed finite floored-division
    propagator, and the infinity-aware division helpers).  Nothing here
    changed except that [fdiv3]'s qualified [fdiv2.cdiv]/[fdiv2.sol]
    references are now local.  Provided so that [div4] depends on a single
    module. *)

From Stdlib Require Import ZArith Lia Bool.
From LalaInterval Require Export ZInf.
Open Scope Z_scope.

(* ================================================================== *)
(** Interval over extended integers (zinf) *)
(* ================================================================== *)

Record zitv := ZItv { lb : zinf ; ub : zinf }.

Definition bot_zitv : zitv := ZItv Pinf Ninf.

Definition in_zitv (i : zitv) (v : Z) : Prop :=
  leq_zinf (lb i) (Fin v) /\ leq_zinf (Fin v) (ub i).

(* [l, u] := [-u, -l] (bot maps to bot). *)
Definition neg_zitv (i : zitv) : zitv := ZItv (neg_zinf (ub i)) (neg_zinf (lb i)).

(* neq_zero: shave a zero bound *)
Definition neq0_zitv (i : zitv) : zitv :=
  ZItv (if iszero_zinf (lb i) then Fin 1 else lb i)
       (if iszero_zinf (ub i) then Fin (-1) else ub i).

(* 4-corner product hull *)
Definition mul_zitv (iy iz : zitv) : zitv :=
  ZItv (min_zinf (min_zinf (mul_zinf (lb iy) (lb iz)) (mul_zinf (lb iy) (ub iz)))
             (min_zinf (mul_zinf (ub iy) (lb iz)) (mul_zinf (ub iy) (ub iz))))
       (max_zinf (max_zinf (mul_zinf (lb iy) (lb iz)) (mul_zinf (lb iy) (ub iz)))
             (max_zinf (mul_zinf (ub iy) (lb iz)) (mul_zinf (ub iy) (ub iz)))).

Definition is_not_bot_zitv (i : zitv) : bool :=
  match lb i, ub i with
  | Pinf, _ => false
  | _, Ninf => false
  | Ninf, _ => true
  | _, Pinf => true
  | Fin a, Fin b => a <=? b
  end.

Definition leq_zitv (i j : zitv) : Prop :=
  is_not_bot_zitv i = false \/ (leq_zinf (lb j) (lb i) /\ leq_zinf (ub i) (ub j)).

Definition meet_zitv (i j : zitv) : zitv :=
  ZItv (max_zinf (lb i) (lb j)) (min_zinf (ub i) (ub j)).

Definition join_nobot_zitv (i j : zitv) : zitv :=
  ZItv (min_zinf (lb i) (lb j)) (max_zinf (ub i) (ub j)).

(* ---- intro / inversion helpers for the quotient order ---- *)
Lemma leq_zitv_intro : forall i j, leq_zinf (lb j) (lb i) -> leq_zinf (ub i) (ub j) -> leq_zitv i j.
Proof. intros i j Hl Hh; right; split; assumption. Qed.

Lemma bot_is_leq_all_zitv : forall i j, is_not_bot_zitv i = false -> leq_zitv i j.
Proof. intros i j H; left; exact H. Qed.

Lemma all_is_geq_bot_zitv : forall i j, is_not_bot_zitv i = true -> leq_zitv i j ->
  leq_zinf (lb j) (lb i) /\ leq_zinf (ub i) (ub j).
Proof. intros i j Hne [Hb | Hraw]; [ rewrite Hne in Hb; discriminate | exact Hraw ]. Qed.

Lemma contains_not_bot_implies_not_bot_zitv : forall i j, is_not_bot_zitv i = true ->
  leq_zinf (lb j) (lb i) -> leq_zinf (ub i) (ub j) -> is_not_bot_zitv j = true.
Proof.
  intros [[a| |] [b| |]] [[c| |] [d| |]]; cbn; intros Hne Hl Hh;
    try reflexivity; try discriminate; try (exfalso; exact Hl); try (exfalso; exact Hh);
    apply Z.leb_le in Hne; apply Z.leb_le; lia.
Qed.

(* ---- non-emptiness from membership ---- *)
Lemma nonempty_is_not_bot_zitv : forall i v, in_zitv i v -> is_not_bot_zitv i = true.
Proof.
  intros i v [Hlo Hhi]. unfold is_not_bot_zitv.
  destruct (lb i) as [a| |]; destruct (ub i) as [b| |]; cbn in *;
    try reflexivity; try contradiction. apply Z.leb_le; lia.
Qed.

Lemma not_bot_implies_lb_leq_ub_zitv : forall i, is_not_bot_zitv i = true -> leq_zinf (lb i) (ub i).
Proof.
  intros [[a| |] [b| |]]; cbn; intro H; try discriminate; try exact I. apply Z.leb_le; exact H.
Qed.

(* TODO: lemmas not fully renamed from here. *)

Lemma ne_inter_l : forall i j, is_not_bot_zitv (meet_zitv i j) = true -> is_not_bot_zitv i = true.
Proof.
  intros [[a| |] [b| |]] [[c| |] [d| |]]; cbn; intros H; try reflexivity; try discriminate;
    apply Z.leb_le; apply Z.leb_le in H; lia.
Qed.

Lemma ne_inter_r : forall i j, is_not_bot_zitv (meet_zitv i j) = true -> is_not_bot_zitv j = true.
Proof.
  intros [[a| |] [b| |]] [[c| |] [d| |]]; cbn; intros H; try reflexivity; try discriminate;
    apply Z.leb_le; apply Z.leb_le in H; lia.
Qed.

(* Meet is monotone in BOTH arguments, unconditionally under the quotient
   order: if the meet is empty it is bottom, otherwise both inputs are
   non-empty and the raw bounds move monotonically. *)
Lemma inter_mono : forall i i' j j',
  leq_zitv i i' -> leq_zitv j j' -> leq_zitv (meet_zitv i j) (meet_zitv i' j').
Proof.
  intros i i' j j' Hii Hjj.
  destruct (is_not_bot_zitv (meet_zitv i j)) eqn:E; [ | apply bot_is_leq_all_zitv; exact E ].
  pose proof (ne_inter_l _ _ E) as Ei. pose proof (ne_inter_r _ _ E) as Ej.
  apply (all_is_geq_bot_zitv i i' Ei) in Hii as [Hli Hhi].
  apply (all_is_geq_bot_zitv j j' Ej) in Hjj as [Hlj Hhj].
  apply leq_zitv_intro; unfold meet_zitv; cbn [lb ub].
  - apply max_zinf_monotone; assumption.
  - apply min_zinf_monotone; assumption.
Qed.

Lemma contains_inter : forall i j v, in_zitv i v -> in_zitv j v -> in_zitv (meet_zitv i j) v.
Proof.
  intros [li ui] [lj uj] v [H1 H2] [H3 H4]; cbn in *; split; cbn.
  - destruct li as [x| |], lj as [y| |]; cbn in *; try easy; lia.
  - destruct ui as [x| |], uj as [y| |]; cbn in *; try easy; lia.
Qed.

Lemma leq_zitv_reflexivity : forall i, leq_zitv i i.
Proof. intro i; apply leq_zitv_intro; apply leq_zinf_refl. Qed.

Lemma leq_zitv_transitivity : forall i j k, leq_zitv i j -> leq_zitv j k -> leq_zitv i k.
Proof.
  intros i j k H1 H2.
  destruct (is_not_bot_zitv i) eqn:Ei; [ | apply bot_is_leq_all_zitv; exact Ei ].
  apply (all_is_geq_bot_zitv i j Ei) in H1 as [Hl1 Hh1].
  assert (Enj : is_not_bot_zitv j = true) by (apply (contains_not_bot_implies_not_bot_zitv i j Ei Hl1 Hh1)).
  apply (all_is_geq_bot_zitv j k Enj) in H2 as [Hl2 Hh2].
  apply leq_zitv_intro; eapply leq_zinf_trans; eassumption.
Qed.

Lemma inter_leq_zitv_l : forall i j, leq_zitv (meet_zitv i j) i.
Proof.
  intros i j; apply leq_zitv_intro; unfold meet_zitv; cbn [lb ub];
  [ apply leq_zinf_max_zinf_l | apply leq_zinf_min_zinf_l ].
Qed.

(* the NAIVE join is a LUB only when both inputs are non-empty (the quotient
   order collapses empties, so [join_nobot_zitv] may overshoot on an empty input) *)
Lemma ijoin_leq_zitv : forall i j k,
  is_not_bot_zitv i = true -> is_not_bot_zitv j = true ->
  leq_zitv i k -> leq_zitv j k -> leq_zitv (join_nobot_zitv i j) k.
Proof.
  intros i j k Ei Ej H1 H2.
  apply (all_is_geq_bot_zitv i k Ei) in H1 as [Hli Hhi].
  apply (all_is_geq_bot_zitv j k Ej) in H2 as [Hlj Hhj].
  apply leq_zitv_intro; unfold join_nobot_zitv; cbn [lb ub].
  - apply leq_zinf_min_zinf_glb; assumption.
  - apply max_zinf_lub; assumption.
Qed.


(* ---- membership / bound projection helpers for addition ---- *)

Lemma mem_lo_le : forall i v, in_zitv i v -> leq_zinf (lb i) (Fin v).
Proof. intros i v [H1 H2]; exact H1. Qed.

Lemma mem_le_hi : forall i v, in_zitv i v -> leq_zinf (Fin v) (ub i).
Proof. intros i v [H1 H2]; exact H2. Qed.

Lemma bound_mem_hi : forall i H, is_not_bot_zitv i = true -> ub i = Fin H -> in_zitv i H.
Proof.
  intros i H Hne EH. pose proof (not_bot_implies_lb_leq_ub_zitv i Hne) as Hle.
  unfold in_zitv. rewrite EH in *. split; [ exact Hle | apply leq_zinf_refl ].
Qed.

Lemma bound_mem_lo : forall i L, is_not_bot_zitv i = true -> lb i = Fin L -> in_zitv i L.
Proof.
  intros i L Hne EL. pose proof (not_bot_implies_lb_leq_ub_zitv i Hne) as Hle.
  unfold in_zitv. rewrite EL in *. split; [ apply leq_zinf_refl | exact Hle ].
Qed.



(* The workhorses that reduce an [leq_zitv] bound to "every member of the
   refined interval lands in [t]", handling infinite bounds uniformly. *)
Lemma le_hi_via_witness : forall (J : zitv) (b : zinf),
  is_not_bot_zitv J = true ->
  (forall v, in_zitv J v -> leq_zinf (Fin v) b) ->
  leq_zinf (ub J) b.
Proof.
  intros J b Hne Hmem.
  destruct (ub J) as [H| |] eqn:EH.
  - apply Hmem. apply (bound_mem_hi J H Hne EH).
  - destruct b as [M| |].
    + exfalso. destruct (lb J) as [l| |] eqn:EL.
      * assert (in_zitv J (Z.max l (M+1))) as Hm.
        { unfold in_zitv. rewrite EH, EL. cbn. split; [ lia | exact I ]. }
        pose proof (Hmem _ Hm) as HH. cbn in HH. lia.
      * unfold is_not_bot_zitv in Hne. rewrite EL in Hne. discriminate.
      * assert (in_zitv J (M+1)) as Hm.
        { unfold in_zitv. rewrite EH, EL. cbn. split; [ exact I | exact I ]. }
        pose proof (Hmem _ Hm) as HH. cbn in HH. lia.
    + exact I.
    + exfalso. destruct (lb J) as [l| |] eqn:EL.
      * pose proof (Hmem l (bound_mem_lo J l Hne EL)) as HH. cbn in HH. exact HH.
      * unfold is_not_bot_zitv in Hne. rewrite EL in Hne. discriminate.
      * assert (in_zitv J 0) as Hm.
        { unfold in_zitv. rewrite EH, EL. split; [ exact I | exact I ]. }
        pose proof (Hmem _ Hm) as HH. cbn in HH. exact HH.
  - exfalso. unfold is_not_bot_zitv in Hne. rewrite EH in Hne.
    destruct (lb J); discriminate.
Qed.

Lemma ge_lo_via_witness : forall (J : zitv) (b : zinf),
  is_not_bot_zitv J = true ->
  (forall v, in_zitv J v -> leq_zinf b (Fin v)) ->
  leq_zinf b (lb J).
Proof.
  intros J b Hne Hmem.
  destruct (lb J) as [L| |] eqn:EL.
  - apply Hmem. apply (bound_mem_lo J L Hne EL).
  - exfalso. unfold is_not_bot_zitv in Hne. rewrite EL in Hne. discriminate.
  - destruct b as [M| |].
    + exfalso. destruct (ub J) as [h| |] eqn:EH.
      * assert (in_zitv J (Z.min h (M-1))) as Hm.
        { unfold in_zitv. rewrite EH, EL. cbn. split; [ exact I | lia ]. }
        pose proof (Hmem _ Hm) as HH. cbn in HH. lia.
      * assert (in_zitv J (M-1)) as Hm.
        { unfold in_zitv. rewrite EH, EL. cbn. split; [ exact I | exact I ]. }
        pose proof (Hmem _ Hm) as HH. cbn in HH. lia.
      * unfold is_not_bot_zitv in Hne. rewrite EL, EH in Hne. discriminate.
    + exfalso. destruct (ub J) as [h| |] eqn:EH.
      * pose proof (Hmem h (bound_mem_hi J h Hne EH)) as HH. cbn in HH. exact HH.
      * assert (in_zitv J 0) as Hm.
        { unfold in_zitv. rewrite EH, EL. split; [ exact I | exact I ]. }
        pose proof (Hmem _ Hm) as HH. cbn in HH. exact HH.
      * unfold is_not_bot_zitv in Hne. rewrite EL, EH in Hne. discriminate.
    + exact I.
Qed.

(* ---- intersection membership inversion + sum/difference attainment ---- *)
Lemma max_zinf_le_split : forall a b c, leq_zinf (max_zinf a b) c -> leq_zinf a c /\ leq_zinf b c.
Proof. intros [a| |] [b| |] [c| |] H; cbn in *; split; try easy; lia. Qed.

Lemma leq_zinf_min_zinf_split : forall a b c, leq_zinf c (min_zinf a b) -> leq_zinf c a /\ leq_zinf c b.
Proof. intros [a| |] [b| |] [c| |] H; cbn in *; split; try easy; lia. Qed.

Lemma contains_inter_inv : forall i j v, in_zitv (meet_zitv i j) v -> in_zitv i v /\ in_zitv j v.
Proof.
  intros i j v [H1 H2]. unfold meet_zitv in *. cbn [lb ub] in H1, H2.
  apply max_zinf_le_split in H1 as [Ha Hb]. apply leq_zinf_min_zinf_split in H2 as [Hc Hd].
  split; split; assumption.
Qed.


(* ---- ne-feasibility: a nonempty result means the input was feasible ---- *)
Lemma nonempty_witness : forall i, is_not_bot_zitv i = true -> exists v, in_zitv i v.
Proof.
  intros [[a| |] [b| |]] H; cbn in H; try discriminate.
  - apply Z.leb_le in H. exists a. unfold in_zitv; cbn. split; lia.
  - exists a. unfold in_zitv; cbn. split; [ lia | exact I ].
  - exists b. unfold in_zitv; cbn. split; [ exact I | lia ].
  - exists 0. unfold in_zitv; cbn. split; exact I.
Qed.



(* ===== corner bracket lemmas for the X step ===== *)
Lemma contains_narrow_hi : forall lo hi B v,
  leq_zinf lo (Fin v) -> leq_zinf (Fin v) hi -> leq_zinf (Fin v) B ->
  in_zitv (ZItv lo (min_zinf hi B)) v.
Proof. intros; unfold in_zitv; cbn [lb ub]; split; [assumption | apply leq_zinf_min_zinf_glb; assumption]. Qed.
Lemma contains_narrow_lo : forall lo hi B v,
  leq_zinf lo (Fin v) -> leq_zinf (Fin v) hi -> leq_zinf B (Fin v) ->
  in_zitv (ZItv (max_zinf lo B) hi) v.
Proof. intros; unfold in_zitv; cbn [lb ub]; split; [apply max_zinf_lub; assumption | assumption]. Qed.

  (* ===== Y-step obligations (abstract over the narrowed z-interval iz) ===== *)
Lemma contains_narrow_both : forall lo hi Bl Bh v,
  leq_zinf lo (Fin v) -> leq_zinf (Fin v) hi -> leq_zinf Bl (Fin v) -> leq_zinf (Fin v) Bh ->
  in_zitv (ZItv (max_zinf lo Bl) (min_zinf hi Bh)) v.
Proof.
  intros; unfold in_zitv; cbn [lb ub]; split;
    [apply max_zinf_lub; assumption | apply leq_zinf_min_zinf_glb; assumption].
Qed.





Lemma contains_nonempty : forall i v, in_zitv i v -> is_not_bot_zitv i = true.
Proof. intros [[a| |] [b| |]] v [H1 H2]; cbn in *; try easy; apply Z.leb_le; lia. Qed.

Lemma contains_leq_zitv : forall i j v, leq_zitv i j -> in_zitv i v -> in_zitv j v.
Proof.
  intros i j v Hij Hm. pose proof (contains_nonempty _ _ Hm) as Hne.
  apply (all_is_geq_bot_zitv i j Hne) in Hij as [Hl Hh]. destruct Hm as [M1 M2].
  split; [ eapply leq_zinf_trans; [exact Hl | exact M1] | eapply leq_zinf_trans; [exact M2 | exact Hh] ].
Qed.


Lemma nonempty_bounds : forall i, is_not_bot_zitv i = true -> lb i <> Pinf /\ ub i <> Ninf.
Proof. intros [[a| |] [b| |]]; cbn; intro H; try discriminate; split; discriminate. Qed.

(*
Lemma not_bot_implies_lb_leq_ub_zitv : forall i, is_not_bot_zitv i = true -> leq_zinf (lb i) (ub i).
Proof.
  intros [[a| |] [b| |]]; cbn; intro H; try discriminate; try exact I. apply Z.leb_le; exact H.
Qed. *)



Lemma contains_mirror : forall i v, in_zitv i v -> in_zitv (neg_zitv i) (- v).
Proof.
  intros i v [Hlo Hhi]. unfold neg_zitv, in_zitv; cbn [lb ub].
  split; [apply leq_zinf_neg_zinf_l; exact Hhi | apply leq_zinf_neg_zinf_r; exact Hlo].
Qed.



Lemma contains_ijoin_l : forall i j v, in_zitv i v -> in_zitv (join_nobot_zitv i j) v.
Proof.
  intros i j v [Hlo Hhi]. unfold join_nobot_zitv, in_zitv; cbn [lb ub]. split.
  - eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l | exact Hlo].
  - eapply leq_zinf_trans; [exact Hhi | apply leq_zinf_max_zinf_l].
Qed.
Lemma contains_ijoin_r : forall i j v, in_zitv j v -> in_zitv (join_nobot_zitv i j) v.
Proof.
  intros i j v [Hlo Hhi]. unfold join_nobot_zitv, in_zitv; cbn [lb ub]. split.
  - eapply leq_zinf_trans; [apply leq_zinf_min_zinf_r | exact Hlo].
  - eapply leq_zinf_trans; [exact Hhi | apply leq_zinf_max_zinf_r].
Qed.


Lemma isbot_mirror : forall i, is_not_bot_zitv (neg_zitv i) = is_not_bot_zitv i.
Proof.
  intros [[x| |] [y| |]]; cbn; try reflexivity;
    destruct (Z.leb_spec (- y) (- x)); destruct (Z.leb_spec x y);
    first [ reflexivity | exfalso; lia ].
Qed.




Lemma leq_zitv_mirror : forall i j, leq_zitv (neg_zitv i) (neg_zitv j) <-> leq_zitv i j.
Proof.
  intros i j. unfold leq_zitv. rewrite (isbot_mirror i).
  unfold neg_zitv; cbn [lb ub]. rewrite !neg_zinf_le. tauto.
Qed.

Lemma mirror_i_invol : forall i, neg_zitv (neg_zitv i) = i.
Proof.
  intros i. unfold neg_zitv; cbn [lb ub]. rewrite !neg_zinf_invol. destruct i; reflexivity.
Qed.


Lemma contains_lo : forall i v, in_zitv i v -> leq_zinf (lb i) (Fin v).
Proof. intros i v [H _]; exact H. Qed.
Lemma contains_hi : forall i v, in_zitv i v -> leq_zinf (Fin v) (ub i).
Proof. intros i v [_ H]; exact H. Qed.


  Lemma nonempty_sub : forall i j,
  leq_zinf (lb j) (lb i) -> leq_zinf (ub i) (ub j) -> is_not_bot_zitv i = true -> is_not_bot_zitv j = true.
Proof.
  intros [li ui] [lj uj]; cbn [lb ub]. unfold is_not_bot_zitv; cbn [lb ub].
  destruct li as [a1| |], ui as [b1| |], lj as [a2| |], uj as [b2| |];
    intros Hlo Hhi H; cbn in *;
    try congruence; try contradiction; try reflexivity;
    try (apply Z.leb_le in H; apply Z.leb_le; lia); try lia.
Qed.