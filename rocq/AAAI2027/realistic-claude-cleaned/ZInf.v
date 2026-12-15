From Stdlib Require Import ZArith Lia Bool Classical.
Open Scope Z_scope.
From LalaInterval Require Import Concrete.

(** I. Z with infinities with lattice operations. *)

Inductive zinf : Type := Fin (v : Z) | Pinf | Ninf.

Definition leq_zinf (a b : zinf) : Prop :=
  match a, b with
  | Ninf, _ => True
  | _, Pinf => True
  | Fin x, Fin y => x <= y
  | _, _ => False
  end.

Definition leqb_zinf (a b : zinf) : bool :=
  match a, b with
  | Ninf, _ => true
  | _, Pinf => true
  | Fin x, Fin y => x <=? y
  | _, _ => false
  end.

Lemma leq_zinf_prop_bool_equiv : forall a b, leqb_zinf a b = true <-> leq_zinf a b.
Proof.
  intros [x| |] [y| |]; cbn; try (split; auto; discriminate).
  apply Z.leb_le.
Qed.

Definition min_zinf (a b : zinf) : zinf :=
  match a, b with
  | Ninf, _ | _, Ninf => Ninf
  | Pinf, x => x
  | x, Pinf => x
  | Fin x, Fin y => Fin (Z.min x y)
  end.

Definition max_zinf (a b : zinf) : zinf :=
  match a, b with
  | Pinf, _ | _, Pinf => Pinf
  | Ninf, x => x
  | x, Ninf => x
  | Fin x, Fin y => Fin (Z.max x y)
  end.

(** II. Infinity-aware arithmetic *)

Definition neg_zinf (a : zinf) : zinf :=
  match a with Fin v => Fin (- v) | Pinf => Ninf | Ninf => Pinf end.

Definition add_zinf (a b : zinf) : zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x + y)
  | Pinf, _ => Pinf
  | Ninf, _ => Ninf
  | _, Pinf => Pinf
  | _, Ninf => Ninf
  end.

Definition sub_zinf (a b : zinf) : zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x - y)
  | Pinf, _ => Pinf
  | Ninf, _ => Ninf
  | _, Pinf => Ninf
  | _, Ninf => Pinf
  end.

(* saturating addition of a finite shift *)
Definition addk_zinf (a : zinf) (k : Z) : zinf :=
  match a with Fin v => Fin (v + k) | x => x end.

(* multiplication: sign rule with 0 * oo = 0 *)
Definition mul_zinf (a b : zinf) : zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x * y)
  | Pinf, Fin y => if y =? 0 then Fin 0 else if 0 <? y then Pinf else Ninf
  | Ninf, Fin y => if y =? 0 then Fin 0 else if 0 <? y then Ninf else Pinf
  | Fin x, Pinf => if x =? 0 then Fin 0 else if 0 <? x then Pinf else Ninf
  | Fin x, Ninf => if x =? 0 then Fin 0 else if 0 <? x then Ninf else Pinf
  | Pinf, Pinf => Pinf
  | Ninf, Ninf => Pinf
  | Pinf, Ninf => Ninf
  | Ninf, Pinf => Ninf
  end.

(* floor(n/m) with limit semantics (precondition of use: m <> Fin 0).
   Infinite divisor: the eventual value of floor(n/z) -- 0 if the signs
   agree, -1 otherwise; uniformly safe in every corner min/max. *)
Definition fdiv_zinf (n m : zinf) : zinf :=
  match m with
  | Pinf => match n with
            | Fin v => Fin (if v <? 0 then -1 else 0)
            | Pinf => Fin 0
            | Ninf => Fin (-1)
            end
  | Ninf => match n with
            | Fin v => Fin (if 0 <? v then -1 else 0)
            | Pinf => Fin (-1)
            | Ninf => Fin 0
            end
  | Fin w => match n with
             | Fin v => Fin (v / w)
             | Pinf => if 0 <? w then Pinf else Ninf
             | Ninf => if 0 <? w then Ninf else Pinf
             end
  end.

(* ceil(n/m) with limit semantics (precondition of use: m <> Fin 0). *)
Definition cdiv_zinf (n m : zinf) : zinf :=
  match m with
  | Pinf => match n with
            | Fin v => Fin (if 0 <? v then 1 else 0)
            | Pinf => Fin 1
            | Ninf => Fin 0
            end
  | Ninf => match n with
            | Fin v => Fin (if v <? 0 then 1 else 0)
            | Pinf => Fin 0
            | Ninf => Fin 1
            end
  | Fin w => match n with
             | Fin v => Fin (cdiv v w)
             | Pinf => if 0 <? w then Pinf else Ninf
             | Ninf => if 0 <? w then Ninf else Pinf
             end
  end.

Definition tdiv_zinf (n m : zinf) : zinf :=
  match m with
  | Pinf | Ninf => Fin 0
  | Fin w => match n with
             | Fin v => Fin (Z.quot v w)
             | Pinf => if 0 <? w then Pinf else Ninf
             | Ninf => if 0 <? w then Ninf else Pinf
             end
  end.


(* sign tests on zinf *)

Definition ispos_zinf (a : zinf) : bool :=
  match a with Fin v => 0 <? v | Pinf => true | Ninf => false end.
Definition isneg_zinf (a : zinf) : bool :=
  match a with Fin v => v <? 0 | Pinf => false | Ninf => true end.
Definition iszero_zinf (a : zinf) : bool :=
  match a with Fin v => v =? 0 | _ => false end.
Definition geq0_zinf (a : zinf) : bool :=
  match a with Fin v => 0 <=? v | Pinf => true | Ninf => false end.

Definition eqm1_zinf (a : zinf) : bool :=
  match a with Fin v => v =? -1 | _ => false end.

Definition pickf (L U : zinf) : Z :=
  match L with Fin l => l | _ => match U with Fin u => u | _ => 0 end end.

Lemma pickf_mem : forall L U, leq_zinf L U -> L <> Pinf -> U <> Ninf ->
  leq_zinf L (Fin (pickf L U)) /\ leq_zinf (Fin (pickf L U)) U.
Proof.
  intros [l| |] [u| |] H Hl Hu; cbn in *; try congruence; split; try exact I; lia.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Order and arithmetic lemmas                                     *)
(* ------------------------------------------------------------------ *)

Lemma leq_zinf_refl : forall a, leq_zinf a a.
Proof. intros [v| |]; cbn; try exact I; lia. Qed.

Lemma leq_zinf_trans : forall a b c, leq_zinf a b -> leq_zinf b c -> leq_zinf a c.
Proof. intros [x| |] [y| |] [z| |]; cbn; try tauto; lia. Qed.

Lemma leq_zinf_max_zinf_l : forall a b, leq_zinf a (max_zinf a b).
Proof. intros [x| |] [y| |]; cbn; try exact I; lia. Qed.

Lemma leq_zinf_min_zinf_l : forall a b, leq_zinf (min_zinf a b) a.
Proof. intros [x| |] [y| |]; cbn; try exact I; lia. Qed.

Lemma leq_zinf_min_zinf_r : forall a b, leq_zinf (min_zinf a b) b.
Proof. intros [x| |] [y| |]; cbn; try easy; lia. Qed.

Lemma leq_zinf_max_zinf_r : forall a b, leq_zinf b (max_zinf a b).
Proof. intros [x| |] [y| |]; cbn; try easy; lia. Qed.

Lemma leq_zinf_min_zinf_glb : forall a b c, leq_zinf c a -> leq_zinf c b -> leq_zinf c (min_zinf a b).
Proof. intros [x| |] [y| |] [z| |]; cbn; try tauto; lia. Qed.

Lemma max_zinf_lub : forall a b c, leq_zinf a c -> leq_zinf b c -> leq_zinf (max_zinf a b) c.
Proof. intros [x| |] [y| |] [z| |]; cbn; try tauto; lia. Qed.

Lemma add_zinf_ub : forall a b u v,
  leq_zinf a (Fin u) -> leq_zinf b (Fin v) -> leq_zinf (add_zinf a b) (Fin (u + v)).
Proof. intros [x| |] [y| |] u v Ha Hb; cbn in *; try easy; lia. Qed.

Lemma add_zinf_lb : forall a b u v,
  leq_zinf (Fin u) a -> leq_zinf (Fin v) b -> leq_zinf (Fin (u + v)) (add_zinf a b).
Proof. intros [x| |] [y| |] u v Ha Hb; cbn in *; try easy; lia. Qed.

Lemma sub_zinf_ub : forall a b u v,
  leq_zinf a (Fin u) -> leq_zinf (Fin v) b -> leq_zinf (sub_zinf a b) (Fin (u - v)).
Proof. intros [x| |] [y| |] u v Ha Hb; cbn in *; try easy; lia. Qed.

Lemma sub_zinf_lb : forall a b u v,
  leq_zinf (Fin u) a -> leq_zinf b (Fin v) -> leq_zinf (Fin (u - v)) (sub_zinf a b).
Proof. intros [x| |] [y| |] u v Ha Hb; cbn in *; try easy; lia. Qed.

Lemma max_zinf_monotone : forall a b c d, leq_zinf a b -> leq_zinf c d -> leq_zinf (max_zinf a c) (max_zinf b d).
Proof. intros [x| |] [y| |] [z| |] [w| |] H1 H2; cbn in *; try easy; lia. Qed.

Lemma min_zinf_monotone : forall a b c d, leq_zinf a b -> leq_zinf c d -> leq_zinf (min_zinf a c) (min_zinf b d).
Proof. intros [x| |] [y| |] [z| |] [w| |] H1 H2; cbn in *; try easy; lia. Qed.

Lemma sub_zinf_monotone : forall a a' b b',
  leq_zinf a a' -> leq_zinf b' b -> leq_zinf (sub_zinf a b) (sub_zinf a' b').
Proof. intros [x| |] [y| |] [z| |] [w| |] H1 H2; cbn in *; try easy; lia. Qed.

(* ---- arithmetic bridges between [add_zinf]/[sub_zinf] and [leq_zinf] ---- *)
Lemma add_sub_lb : forall a b x, leq_zinf (add_zinf a b) (Fin x) -> leq_zinf a (sub_zinf (Fin x) b).
Proof. intros [p| |] [q| |] x H; cbn in *; try easy; lia. Qed.

Lemma add_sub_ub : forall a b x, leq_zinf (Fin x) (add_zinf a b) -> leq_zinf (sub_zinf (Fin x) b) a.
Proof. intros [p| |] [q| |] x H; cbn in *; try easy; lia. Qed.

Lemma sub_lb : forall c x y, leq_zinf (Fin y) (sub_zinf (Fin x) c) -> leq_zinf c (Fin (x - y)).
Proof. intros [d| |] x y H; cbn in *; try easy; lia. Qed.

Lemma sub_ub : forall c x y, leq_zinf (sub_zinf (Fin x) c) (Fin y) -> leq_zinf (Fin (x - y)) c.
Proof. intros [d| |] x y H; cbn in *; try easy; lia. Qed.

Lemma sub_zinf_not_Pinf : forall x c, c <> Ninf -> sub_zinf (Fin x) c <> Pinf.
Proof. intros x [d| |] Hc; cbn; congruence. Qed.

Lemma sub_zinf_not_Ninf : forall x c, c <> Pinf -> sub_zinf (Fin x) c <> Ninf.
Proof. intros x [d| |] Hc; cbn; congruence. Qed.

Lemma sub_zinf_fin_not_Pinf : forall a v, a <> Pinf -> sub_zinf a (Fin v) <> Pinf.
Proof. intros [x| |] v Ha; cbn; congruence. Qed.

Lemma sub_zinf_fin_not_Ninf : forall a v, a <> Ninf -> sub_zinf a (Fin v) <> Ninf.
Proof. intros [x| |] v Ha; cbn; congruence. Qed.

Lemma sub_lo_bridge : forall c v z, leq_zinf (sub_zinf c (Fin v)) (Fin z) -> leq_zinf c (Fin (v + z)).
Proof. intros [x| |] v z H; cbn in *; try easy; lia. Qed.

Lemma sub_hi_bridge : forall c v z, leq_zinf (Fin z) (sub_zinf c (Fin v)) -> leq_zinf (Fin (v + z)) c.
Proof. intros [x| |] v z H; cbn in *; try easy; lia. Qed.

Lemma sub_rearr_b : forall hx lz v, leq_zinf (Fin v) (sub_zinf hx lz) -> leq_zinf lz (sub_zinf hx (Fin v)).
Proof. intros [x| |] [z| |] v H; cbn in *; try easy; lia. Qed.

Lemma sub_rearr_c : forall lx hz v, leq_zinf (sub_zinf lx hz) (Fin v) -> leq_zinf (sub_zinf lx (Fin v)) hz.
Proof. intros [x| |] [z| |] v H; cbn in *; try easy; lia. Qed.

(* the 4-corner min is below any element that one corner is below *)
Lemma leq_zinf_min_zinf4 : forall m1 m2 m3 m4 t,
  leq_zinf m1 t \/ leq_zinf m2 t \/ leq_zinf m3 t \/ leq_zinf m4 t ->
  leq_zinf (min_zinf (min_zinf m1 m2) (min_zinf m3 m4)) t.
Proof.
  intros m1 m2 m3 m4 t [H|[H|[H|H]]].
  - eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l|]. eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l|]. exact H.
  - eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l|]. eapply leq_zinf_trans; [apply leq_zinf_min_zinf_r|]. exact H.
  - eapply leq_zinf_trans; [apply leq_zinf_min_zinf_r|]. eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l|]. exact H.
  - eapply leq_zinf_trans; [apply leq_zinf_min_zinf_r|]. eapply leq_zinf_trans; [apply leq_zinf_min_zinf_r|]. exact H.
Qed.

Lemma leq_zinf_max_zinf4 : forall m1 m2 m3 m4 t,
  leq_zinf t m1 \/ leq_zinf t m2 \/ leq_zinf t m3 \/ leq_zinf t m4 ->
  leq_zinf t (max_zinf (max_zinf m1 m2) (max_zinf m3 m4)).
Proof.
  intros m1 m2 m3 m4 t [H|[H|[H|H]]].
  - eapply leq_zinf_trans; [exact H|]. eapply leq_zinf_trans; [apply leq_zinf_max_zinf_l|]. apply leq_zinf_max_zinf_l.
  - eapply leq_zinf_trans; [exact H|]. eapply leq_zinf_trans; [apply leq_zinf_max_zinf_r|]. apply leq_zinf_max_zinf_l.
  - eapply leq_zinf_trans; [exact H|]. eapply leq_zinf_trans; [apply leq_zinf_max_zinf_l|]. apply leq_zinf_max_zinf_r.
  - eapply leq_zinf_trans; [exact H|]. eapply leq_zinf_trans; [apply leq_zinf_max_zinf_r|]. apply leq_zinf_max_zinf_r.
Qed.


Lemma max_zinf_not_Pinf : forall a b, a <> Pinf -> b <> Pinf -> max_zinf a b <> Pinf.
Proof. intros [a| |] [b| |] Ha Hb; cbn; congruence. Qed.

Lemma min_zinf_not_Ninf : forall a b, a <> Ninf -> b <> Ninf -> min_zinf a b <> Ninf.
Proof. intros [a| |] [b| |] Ha Hb; cbn; congruence. Qed.

(* ================================================================== *)
(** ** zinf is a COMPLETE lattice

    Every subset of [zinf] has a supremum and an infimum.  This is the
    scalar core of interval completeness.  The supremum of an arbitrary
    integer set requires a bounded-maximum argument, which is classical. *)
(* ================================================================== *)

Lemma neg_zinf_invol : forall a, neg_zinf (neg_zinf a) = a.
Proof. intros [v| |]; cbn; try reflexivity. f_equal; lia. Qed.

Lemma neg_zinf_le : forall a b, leq_zinf (neg_zinf a) (neg_zinf b) <-> leq_zinf b a.
Proof. intros [x| |] [y| |]; cbn; try tauto; lia. Qed.

(* ===== Z-step obligations ===== *)
(* Z1: tymin(x.lb,z) <= y.ub  --> refine z *)
Lemma mul_zinf_fp : forall a, 0 < a -> mul_zinf (Fin a) Pinf = Pinf.
Proof. intros a Ha. cbn. rewrite (proj2 (Z.eqb_neq a 0) ltac:(lia)), (proj2 (Z.ltb_lt 0 a) Ha). reflexivity. Qed.
Lemma mul_zinf_fn : forall a, a < 0 -> mul_zinf (Fin a) Pinf = Ninf.
Proof. intros a Ha. cbn. rewrite (proj2 (Z.eqb_neq a 0) ltac:(lia)), (proj2 (Z.ltb_ge 0 a) ltac:(lia)). reflexivity. Qed.
Lemma mul_zinf_ninf_fp : forall z, 0 < z -> mul_zinf Ninf (Fin z) = Ninf.
Proof. intros z Hz. cbn. rewrite (proj2 (Z.eqb_neq z 0) ltac:(lia)), (proj2 (Z.ltb_lt 0 z) Hz). reflexivity. Qed.
Lemma mul_zinf_pinf_fp : forall z, 0 < z -> mul_zinf Pinf (Fin z) = Pinf.
Proof. intros z Hz. cbn. rewrite (proj2 (Z.eqb_neq z 0) ltac:(lia)), (proj2 (Z.ltb_lt 0 z) Hz). reflexivity. Qed.

(* ===== X corner brackets for floor ===== *)
Lemma flo_xlo : forall yb zl zu vy vz,
  leq_zinf yb (Fin vy) -> leq_zinf (Fin 1) zl -> leq_zinf zl (Fin vz) -> leq_zinf (Fin vz) zu ->
  leq_zinf (min_zinf (fdiv_zinf yb zl) (fdiv_zinf yb zu)) (Fin (vy / vz)).
Proof.
  intros yb zl zu vy vz Hyb Hz1 Hzl Hzu.
  destruct zl as [zlv| |]; cbn in Hz1, Hzl; try contradiction.
  destruct yb as [ylv| |]; cbn in Hyb; try contradiction.
  - assert (Hvz : 0 < vz) by lia.
    assert (Hmy : ylv / vz <= vy / vz) by (apply Z.div_le_mono; lia).
    destruct zu as [zuv| |]; cbn in Hzu; try contradiction.
    + cbn.
      assert (Hzb : Z.min (ylv / zlv) (ylv / zuv) <= ylv / vz).
      { destruct (Z.le_gt_cases 0 ylv) as [Hp|Hn].
        - pose proof (div_mono_z_ge0 ylv vz zuv Hp ltac:(lia) ltac:(lia)).
          pose proof (Z.le_min_r (ylv / zlv) (ylv / zuv)). lia.
        - pose proof (div_mono_z_le0 ylv zlv vz ltac:(lia) ltac:(lia) ltac:(lia)).
          pose proof (Z.le_min_l (ylv / zlv) (ylv / zuv)). lia. }
      lia.
    + (* zu = Pinf : fdiv_zinf (Fin ylv) Pinf = Fin (if ylv<?0 then -1 else 0) *)
      cbn.
      destruct (Z.ltb_spec ylv 0) as [Hn|Hp].
      * (* ylv<0 : corner -1 *)
        assert (Hzb : Z.min (ylv / zlv) (-1) <= ylv / vz).
        { pose proof (div_mono_z_le0 ylv zlv vz ltac:(lia) ltac:(lia) ltac:(lia)).
          pose proof (Z.le_min_l (ylv / zlv) (-1)). lia. }
        lia.
      * (* ylv>=0 : corner 0 *)
        assert (Hzb : Z.min (ylv / zlv) 0 <= ylv / vz).
        { pose proof (Z.div_pos ylv vz Hp Hvz).
          pose proof (Z.le_min_r (ylv / zlv) 0). lia. }
        lia.
  - cbn [fdiv_zinf]. rewrite (proj2 (Z.ltb_lt 0 zlv) ltac:(lia)). destruct zu; cbn; exact I.
Qed.

Lemma flo_xhi : forall yb zl zu vy vz,
  leq_zinf (Fin vy) yb -> leq_zinf (Fin 1) zl -> leq_zinf zl (Fin vz) -> leq_zinf (Fin vz) zu ->
  leq_zinf (Fin (vy / vz)) (max_zinf (fdiv_zinf yb zl) (fdiv_zinf yb zu)).
Proof.
  intros yb zl zu vy vz Hyb Hz1 Hzl Hzu.
  destruct zl as [zlv| |]; cbn in Hz1, Hzl; try contradiction.
  destruct yb as [yuv| |]; cbn in Hyb; try contradiction.
  - assert (Hvz : 0 < vz) by lia.
    assert (Hmy : vy / vz <= yuv / vz) by (apply Z.div_le_mono; lia).
    destruct zu as [zuv| |]; cbn in Hzu; try contradiction.
    + cbn.
      assert (Hzb : yuv / vz <= Z.max (yuv / zlv) (yuv / zuv)).
      { destruct (Z.le_gt_cases 0 yuv) as [Hp|Hn].
        - pose proof (div_mono_z_ge0 yuv zlv vz Hp ltac:(lia) ltac:(lia)).
          pose proof (Z.le_max_l (yuv / zlv) (yuv / zuv)). lia.
        - pose proof (div_mono_z_le0 yuv vz zuv ltac:(lia) ltac:(lia) ltac:(lia)).
          pose proof (Z.le_max_r (yuv / zlv) (yuv / zuv)). lia. }
      lia.
    + cbn.
      destruct (Z.ltb_spec yuv 0) as [Hn|Hp].
      * (* yuv<0 : corner -1, and vy/vz<=yuv/vz<=-1 *)
        pose proof (Z.mul_div_le yuv vz ltac:(lia)).
        assert (yuv / vz <= -1) by nia.
        pose proof (Z.le_max_r (yuv / zlv) (-1)). lia.
      * (* yuv>=0 : corner 0 *)
        assert (Hzb : yuv / vz <= Z.max (yuv / zlv) 0).
        { pose proof (div_mono_z_ge0 yuv zlv vz Hp ltac:(lia) ltac:(lia)).
          pose proof (Z.le_max_l (yuv / zlv) 0). lia. }
        lia.
  - cbn [fdiv_zinf]. rewrite (proj2 (Z.ltb_lt 0 zlv) ltac:(lia)). destruct zu; cbn; exact I.
Qed.




(* ===== zinf band bounds and their soundness for the witness ===== *)
Lemma z1band_pos : forall yu vz a, 0 < a -> yu <> Ninf ->
  leq_zinf (Fin vz) (fdiv_zinf yu (Fin a)) -> leq_zinf (Fin (a * vz)) yu.
Proof.
  intros yu vz a Ha Hyn H.
  destruct yu as [u| |]; try congruence.
  - cbn [fdiv_zinf] in H. cbn in H. cbn. apply mul_le_div; lia.
  - cbn. exact I.
Qed.



Lemma z2band_pos : forall yl vz b, 0 <= b -> yl <> Pinf ->
  leq_zinf (cdiv_zinf (addk_zinf yl 1) (addk_zinf (Fin b) 1)) (Fin vz) ->
  leq_zinf yl (Fin ((b + 1) * vz - 1)).
Proof.
  intros yl vz b Hb Hyp H. cbn [addk_zinf] in H.
  destruct yl as [l| |]; try congruence.
  - cbn [addk_zinf cdiv_zinf] in H. cbn in H.
    assert (Hle : l + 1 <= (b + 1) * vz) by (apply RCC1; [lia | exact H]). cbn. nia.
  - cbn. exact I.
Qed.

Lemma leq_zinf_Pinf : forall a, leq_zinf a Pinf.
Proof. intros [v| |]; cbn; exact I. Qed.

  Lemma fin_of_ge1 : forall a, leq_zinf (Fin 1) a -> a <> Pinf -> exists v, a = Fin v /\ 1 <= v.
Proof.
  intros [v| |] H Hp; cbn in *; [exists v; split; [reflexivity | lia] | congruence | contradiction].
Qed.



(* ===== the propagator-reconstruction core ===== *)
(* Lemma max_zinf_not_Pinf : forall a b, a <> Pinf -> b <> Pinf -> max_zinf a b <> Pinf.
Proof. intros [x| |] [y| |] Ha Hb; cbn; congruence. Qed. *)
(* Lemma min_zinf_not_Ninf : forall a b, a <> Ninf -> b <> Ninf -> min_zinf a b <> Ninf.
Proof. intros [x| |] [y| |] Ha Hb; cbn; congruence. Qed. *)
Lemma leq_zinf_neg_zinf_r : forall a v, leq_zinf a (Fin v) -> leq_zinf (Fin (- v)) (neg_zinf a).
Proof. intros [x| |] v H; cbn in *; try exact I; try contradiction; lia. Qed.
Lemma leq_zinf_neg_zinf_l : forall a v, leq_zinf (Fin v) a -> leq_zinf (neg_zinf a) (Fin (- v)).
Proof. intros [x| |] v H; cbn in *; try exact I; try contradiction; lia. Qed.



(* ===== mirroring on the interval order and non-emptiness ===== *)
(* Lemma neg_zinf_le : forall a b, leq_zinf (neg_zinf a) (neg_zinf b) <-> leq_zinf b a.
Proof. intros [x| |] [y| |]; cbn; try tauto; lia. Qed. *)


(* For any x-target v in [xl,xu] and vz>0, vy = tymin-numerator(v,vz) lies in the
   band and has quotient exactly v. *)
Definition fyminZ (xl : zinf) (vz : Z) : zinf :=
  match xl with Fin a => Fin (a * vz) | Ninf => Ninf | Pinf => Pinf end.
Definition fymaxZ (xu : zinf) (vz : Z) : zinf :=
  match xu with Fin b => Fin ((b+1) * vz - 1) | Pinf => Pinf | Ninf => Ninf end.

Lemma fdiv_ge : forall xl vy vz, 1 <= vz ->
  leq_zinf (fyminZ xl vz) (Fin vy) -> leq_zinf xl (Fin (vy / vz)).
Proof.
  intros [a| |] vy vz Hvz H; cbn in *; try exact I; try contradiction.
  apply F1; [lia | nia].
Qed.

Lemma fdiv_le : forall xu vy vz, 1 <= vz ->
  leq_zinf (Fin vy) (fymaxZ xu vz) -> leq_zinf (Fin (vy / vz)) xu.
Proof.
  intros [b| |] vy vz Hvz H; cbn in *; try exact I; try contradiction.
  assert (vy / vz < b + 1) by (apply Z.div_lt_upper_bound; [lia | nia]). lia.
Qed.

Lemma fband_ne : forall xl xu vz, 1 <= vz -> leq_zinf xl xu ->
  leq_zinf (fyminZ xl vz) (fymaxZ xu vz).
Proof.
  intros [a| |] [b| |] vz Hvz H; cbn in *; try exact I; try contradiction. nia.
Qed.

Lemma fyminZ_not_Pinf : forall xl vz, xl <> Pinf -> fyminZ xl vz <> Pinf.
Proof. intros [a| |] vz H; cbn; congruence. Qed.
Lemma fymaxZ_not_Ninf : forall xu vz, xu <> Ninf -> fymaxZ xu vz <> Ninf.
Proof. intros [b| |] vz H; cbn; congruence. Qed.

Lemma fdiv_zinf_mono_pos : forall n1 n2 w, leq_zinf n1 n2 -> 0 < w ->
  leq_zinf (fdiv_zinf n1 (Fin w)) (fdiv_zinf n2 (Fin w)).
Proof.
  intros [a| |] [b| |] w Hn Hw; cbn [fdiv_zinf] in *;
    try rewrite (proj2 (Z.ltb_lt 0 w) Hw); cbn in *;
    try exact I; try contradiction.
  apply Z.div_le_mono; lia.
Qed.

Lemma fattain_vx : forall xl xu vz v, 0 < vz -> leq_zinf xl (Fin v) -> leq_zinf (Fin v) xu ->
  leq_zinf (fyminZ xl vz) (Fin (v * vz)) /\
  leq_zinf (Fin (v * vz)) (fymaxZ xu vz) /\
  (v * vz) / vz = v.
Proof.
  intros xl xu vz v Hvz Hxl Hxu. split; [ | split ].
  - destruct xl as [a| |]; cbn in Hxl |- *; [ nia | contradiction | exact I ].
  - destruct xu as [b| |]; cbn in Hxu |- *; [ nia | exact I | contradiction ].
  - apply Z.div_mul; lia.
Qed.

Lemma fattain_vx_hi : forall xl xu vz v, 0 < vz -> leq_zinf xl (Fin v) -> leq_zinf (Fin v) xu ->
  leq_zinf (fyminZ xl vz) (Fin ((v + 1) * vz - 1)) /\
  leq_zinf (Fin ((v + 1) * vz - 1)) (fymaxZ xu vz) /\
  ((v + 1) * vz - 1) / vz = v.
Proof.
  intros xl xu vz v Hvz Hxl Hxu. split; [ | split ].
  - destruct xl as [a| |]; cbn in Hxl |- *; [ nia | contradiction | exact I ].
  - destruct xu as [b| |]; cbn in Hxu |- *; [ nia | exact I | contradiction ].
  - replace ((v + 1) * vz - 1) with (v * vz + (vz - 1)) by ring.
    rewrite Z.div_add_l by lia. rewrite (Z.div_small (vz - 1) vz) by lia. lia.
Qed.


Lemma flo_z1band_neg : forall yu vz a, a < 0 -> yu <> Ninf ->
  leq_zinf (cdiv_zinf yu (Fin a)) (Fin vz) -> leq_zinf (Fin (a * vz)) yu.
Proof.
  intros yu vz a Ha Hyn H.
  destruct yu as [u| |]; try congruence.
  - cbn [cdiv_zinf] in H. cbn in H. cbn. apply RC1; [lia | exact H].
  - cbn. exact I.
Qed.

Lemma flo_z2band_neg : forall yl vz b, b < -1 -> yl <> Pinf ->
  leq_zinf (Fin vz) (fdiv_zinf (addk_zinf yl 1) (addk_zinf (Fin b) 1)) ->
  leq_zinf yl (Fin ((b + 1) * vz - 1)).
Proof.
  intros yl vz b Hb Hyp H. cbn [addk_zinf] in H.
  destruct yl as [l| |]; try congruence.
  - cbn [addk_zinf fdiv_zinf] in H. cbn in H.
    assert (Hle : l + 1 <= (b + 1) * vz) by (apply mul_ge_div_neg; [lia | exact H]).
    cbn. lia.
  - cbn. exact I.
Qed.



Lemma flo_ycorner_lo : forall xl zl zu vz,
  leq_zinf (Fin 1) zl -> leq_zinf zl (Fin vz) -> leq_zinf (Fin vz) zu ->
  leq_zinf (min_zinf (mul_zinf xl zl) (mul_zinf xl zu)) (fyminZ xl vz).
Proof.
  intros xl zl zu vz Hz1 Hzl Hzu.
  destruct xl as [a| |]; cbn [fyminZ]; [ | apply leq_zinf_Pinf | ].
  - destruct zl as [l| |]; cbn in Hz1, Hzl; try contradiction.
    destruct (Z.le_gt_cases 0 a) as [Ha|Ha].
    + eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l | ]. cbn [mul_zinf]. cbn. nia.
    + eapply leq_zinf_trans; [apply leq_zinf_min_zinf_r | ].
      destruct zu as [u| |]; cbn in Hzu; try contradiction.
      * cbn [mul_zinf]. cbn. nia.
      * rewrite mul_zinf_fn by lia. exact I.
  - destruct zl as [l| |]; cbn in Hz1, Hzl; try contradiction.
    eapply leq_zinf_trans; [apply leq_zinf_min_zinf_l | ]. rewrite mul_zinf_ninf_fp by lia. exact I.
Qed.

Lemma flo_ycorner_hi : forall xu zl zu vz,
  leq_zinf (Fin 1) zl -> leq_zinf zl (Fin vz) -> leq_zinf (Fin vz) zu ->
  leq_zinf (fymaxZ xu vz) (max_zinf (addk_zinf (mul_zinf (addk_zinf xu 1) zl) (-1))
                          (addk_zinf (mul_zinf (addk_zinf xu 1) zu) (-1))).
Proof.
  intros xu zl zu vz Hz1 Hzl Hzu.
  destruct xu as [b| |]; cbn [fymaxZ].
  - cbn [addk_zinf]. destruct zl as [l| |]; cbn in Hz1, Hzl; try contradiction.
    destruct (Z.lt_trichotomy (b+1) 0) as [Hb|[Hb|Hb]].
    + eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_l ]. cbn [mul_zinf addk_zinf]. cbn. nia.
    + eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_l ]. rewrite Hb. cbn [mul_zinf addk_zinf]. cbn. nia.
    + eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_r ].
      destruct zu as [u| |]; cbn in Hzu; try contradiction.
      * cbn [mul_zinf addk_zinf]. cbn. nia.
      * rewrite mul_zinf_fp by lia. exact I.
  - cbn [addk_zinf]. destruct zl as [l| |]; cbn in Hz1, Hzl; try contradiction.
    eapply leq_zinf_trans; [ | apply leq_zinf_max_zinf_l ].
    rewrite mul_zinf_pinf_fp by lia. exact I.
  - exact I.
Qed.

Lemma fdiv_zinf_mono_num_pinf : forall n1 n2, leq_zinf n1 n2 -> leq_zinf (fdiv_zinf n1 Pinf) (fdiv_zinf n2 Pinf).
Proof.
  intros [a| |] [b| |] Hn; cbn in Hn |- *; try contradiction; try exact I;
    try (destruct (Z.ltb_spec a 0)); try (destruct (Z.ltb_spec b 0)); cbn; lia.
Qed.