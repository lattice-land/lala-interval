(** * Claim 20

    Paper claim:

    "Using autoformalization, we obtained the Rocq proofs that all four
     propagators are the best possible ones [20]."

    This file formalises parts V and VI of Figure 1:

    - [fdivp], [fdenp], [fnump] and the propagator [pfdivp] for the constraint
      [x = fdiv(y,z) /\ z >= 1];
    - the sign transformations [znegxy], [znegyz], [znegxz], [posy], [negy] and
      the four division propagators [pfdiv], [pcdiv], [pediv], [ptdiv] obtained
      from [pfdivp] by joins.

    The main theorem [claim20] states that the four propagators are the best
    ones, i.e. equal to [alpha_I o [[c]]_x o gamma_I].

    The proof structure is:

    - [fdenp_iff]: [fden+] is *exact* -- it characterises exactly the
      denominators [c] for which the constraint is feasible, namely
      [1 <= c /\ xl*c <= yu /\ yl <= (xu+1)*c - 1];
    - [bwin_to_X] / [feasible_window]: for a feasible [c] the numerators with a
      quotient inside [X] form the non-empty interval [ [xl*c, (xu+1)*c-1] ]
      (the staircase intervals [ [a*c,(a+1)*c-1] ] are contiguous);
    - [pf_lo_x] ... [pf_hi_z]: each of the six bounds computed by [pfdivp] is
      supported by an actual solution;
    - [acomp_id], [acomp_xy], [acomp_yz], [acomp_xz]: the support property is
      transported through the sign transformations;
    - claim 19 (join preserves alpha-completeness) assembles the four
      propagators.

    These definitions are also the ones needed by claims 17, 18 and 21. *)

From Stdlib Require Import ZArith List Lia Classical Description.
Import ListNotations.
From Paper Require Import claim1 claim2 claim3 claim4 claim6 claim8 claim9
                          claim10 claim11 claim12 claim15 claim16 claim19.

Open Scope Z_scope.

(** ** Sign tests on [Zinf] *)

Definition zgt0 (x : Zinf) : bool :=
  match x with NegInf => false | Fin a => 0 <? a | PosInf => true end.

Definition zeq0 (x : Zinf) : bool :=
  match x with Fin a => a =? 0 | _ => false end.

Definition zgtm1 (x : Zinf) : bool :=
  match x with NegInf => false | Fin a => -1 <? a | PosInf => true end.

Definition zeqm1 (x : Zinf) : bool :=
  match x with Fin a => a =? -1 | _ => false end.

(** ** Figure 1, V: the floor division propagator for [z > 0] *)

Definition fdivp (Y Z : Itv) : Itv :=
  mkI (zmin4 (zfdiv (ilo Y) (ilo Z)) (zfdiv (ilo Y) (ihi Z))
             (zfdiv (ihi Y) (ilo Z)) (zfdiv (ihi Y) (ihi Z)))
      (zmax4 (zfdiv (ilo Y) (ilo Z)) (zfdiv (ilo Y) (ihi Z))
             (zfdiv (ihi Y) (ilo Z)) (zfdiv (ihi Y) (ihi Z))).

(** [fden+]: the first conditional enforces [xl * z <= yu], the second one
    enforces [(xu + 1) * z >= yl + 1].  Returning [bot] and assigning an empty
    interval are interchangeable here, since the result is only ever used as
    the right-hand side of a meet. *)

Definition fdenp1 (X Y : Itv) : Itv :=
  if zgt0 (ilo X) then mkI NegInf (zfdiv (ihi Y) (ilo X))
  else if negb (zeq0 (ilo X)) then mkI (zcdiv (ihi Y) (ilo X)) PosInf
  else if zisneg (ihi Y) then ibotv
  else itop.

Definition fdenp2 (X Y : Itv) : Itv :=
  if zgtm1 (ihi X)
  then mkI (zcdiv (zadd (ilo Y) (Fin 1)) (zadd (ihi X) (Fin 1))) PosInf
  else if negb (zeqm1 (ihi X))
  then mkI NegInf (zfdiv (zadd (ilo Y) (Fin 1)) (zadd (ihi X) (Fin 1)))
  else if negb (zisneg (ilo Y)) then ibotv
  else itop.

Definition fdenp (X Y : Itv) : Itv :=
  imeet (imeet (mkI (Fin 1) PosInf) (fdenp1 X Y)) (fdenp2 X Y).

Definition fnump (X Z : Itv) : Itv :=
  mkI (zmin (zmul (ilo X) (ilo Z)) (zmul (ilo X) (ihi Z)))
      (zmax (zsub (zmul (zadd (ihi X) (Fin 1)) (ilo Z)) (Fin 1))
            (zsub (zmul (zadd (ihi X) (Fin 1)) (ihi Z)) (Fin 1))).

Definition pfdivp (d : IDom3) : IDom3 :=
  upd d  Vz (fdenp (d  Vx) (d  Vy)) (fun d1 =>
  upd d1 Vy (fnump (d1 Vx) (d1 Vz)) (fun d2 =>
  upd d2 Vx (fdivp (d2 Vy) (d2 Vz)) (fun d3 => d3))).

(** ** Figure 1, VI: the sign transformations and the four propagators *)

Definition znegxy (d : IDom3) : IDom3 :=
  fun w => match w with Vx => ineg (d Vx) | Vy => ineg (d Vy) | Vz => d Vz end.
Definition znegyz (d : IDom3) : IDom3 :=
  fun w => match w with Vx => d Vx | Vy => ineg (d Vy) | Vz => ineg (d Vz) end.
Definition znegxz (d : IDom3) : IDom3 :=
  fun w => match w with Vx => ineg (d Vx) | Vy => d Vy | Vz => ineg (d Vz) end.

Definition posy (d : IDom3) : IDom3 :=
  setv d Vy (imeet (d Vy) (mkI (Fin 0) PosInf)).
Definition negy (d : IDom3) : IDom3 :=
  setv d Vy (imeet (d Vy) (mkI NegInf (Fin 0))).

Definition pjoin2 (p q : IDom3 -> IDom3) : IDom3 -> IDom3 :=
  fun d => idjoin Vlist3 Vall3 (p d) (q d).

Definition pfdiv : IDom3 -> IDom3 :=
  pjoin2 pfdivp (fun d => znegyz (pfdivp (znegyz d))).

Definition pcdiv : IDom3 -> IDom3 :=
  pjoin2 (fun d => znegxy (pfdivp (znegxy d)))
         (fun d => znegxz (pfdivp (znegxz d))).

Definition pediv : IDom3 -> IDom3 :=
  pjoin2 pfdivp (fun d => znegxz (pfdivp (znegxz d))).

Definition ptdiv : IDom3 -> IDom3 :=
  pjoin2 (pjoin2 (fun d => pfdivp (posy d))
                 (fun d => znegxz (pfdivp (znegxz (posy d)))))
         (pjoin2 (fun d => znegxy (pfdivp (znegxy (negy d))))
                 (fun d => znegyz (pfdivp (znegyz (negy d))))).

(** The four division constraints. *)
Definition cfdiv : Constr Var3 := mkConstr Vx Vy Vz OFdiv.
Definition ccdiv : Constr Var3 := mkConstr Vx Vy Vz OCdiv.
Definition ctdiv : Constr Var3 := mkConstr Vx Vy Vz OTdiv.
Definition cediv : Constr Var3 := mkConstr Vx Vy Vz OEdiv.

Lemma rel_cfdiv : forall asn,
  rel cfdiv asn <-> (asn Vz <> 0 /\ asn Vx = asn Vy / asn Vz).
Proof.
  intros asn; split.
  - intros [[H | H] Heq]; [ discriminate H | split; assumption ].
  - intros [H1 H2]; split; [ right; exact H1 | exact H2 ].
Qed.

Lemma rel_ccdiv : forall asn,
  rel ccdiv asn <-> (asn Vz <> 0 /\ asn Vx = cdivZ (asn Vy) (asn Vz)).
Proof.
  intros asn; split.
  - intros [[H | H] Heq]; [ discriminate H | split; assumption ].
  - intros [H1 H2]; split; [ right; exact H1 | exact H2 ].
Qed.

Lemma rel_ctdiv : forall asn,
  rel ctdiv asn <-> (asn Vz <> 0 /\ asn Vx = Z.quot (asn Vy) (asn Vz)).
Proof.
  intros asn; split.
  - intros [[H | H] Heq]; [ discriminate H | split; assumption ].
  - intros [H1 H2]; split; [ right; exact H1 | exact H2 ].
Qed.

Lemma rel_cediv : forall asn,
  rel cediv asn <-> (asn Vz <> 0 /\ asn Vx = edivZ (asn Vy) (asn Vz)).
Proof.
  intros asn; split.
  - intros [[H | H] Heq]; [ discriminate H | split; assumption ].
  - intros [H1 H2]; split; [ right; exact H1 | exact H2 ].
Qed.

(** ** Integer facts about the floor division *)

Lemma Zfdiv_charac : forall a b c, 0 < c -> (a = b / c <-> (a * c <= b /\ b < (a + 1) * c)).
Proof.
  intros a b c Hc; split.
  - intros ->. split.
    + rewrite Z.mul_comm. apply Z.mul_div_le. exact Hc.
    + rewrite Z.mul_comm. apply Z.mul_succ_div_gt. exact Hc.
  - intros [H1 H2]. symmetry. apply Z.le_antisymm.
    + apply Z.lt_succ_r. apply Z.div_lt_upper_bound; [ exact Hc | ].
      rewrite Z.mul_comm. rewrite <- Z.add_1_r. exact H2.
    + apply Z.div_le_lower_bound; [ exact Hc | ]. rewrite Z.mul_comm. exact H1.
Qed.

Lemma Zdiv_neg_upper : forall a c, 0 < c -> a < 0 -> a / c <= -1.
Proof.
  intros a c Hc Ha. apply Z.lt_succ_r. simpl.
  apply Z.div_lt_upper_bound; [ exact Hc | lia ].
Qed.

Lemma Zdiv_le_compat_l_neg : forall a p q, 0 < p -> p <= q -> a < 0 -> a / p <= a / q.
Proof.
  intros a p q Hp Hpq Ha.
  apply Z.div_le_lower_bound; [ lia | ].
  assert (Ht : a / p <= -1) by (apply Zdiv_neg_upper; [ lia | exact Ha ]).
  assert (Hle : p * (a / p) <= a) by (apply Z.mul_div_le; lia).
  nia.
Qed.

Lemma Zdiv_le_compat_l_nonneg : forall a p q, 0 < p -> p <= q -> 0 <= a -> a / q <= a / p.
Proof. intros a p q Hp Hpq Ha. apply Z.div_le_compat_l; [ exact Ha | lia ]. Qed.

(** ** [zfdiv] and [zmul] with a positive denominator *)

Lemma zfdiv_pos_den : forall x p, 0 < p ->
  zfdiv x (Fin p) = match x with NegInf => NegInf | Fin a => Fin (a / p) | PosInf => PosInf end.
Proof.
  intros [ | a | ] p Hp; simpl; try reflexivity;
    (destruct (Z.ltb_spec 0 p) as [H | H]; [ reflexivity | lia ]).
Qed.

Lemma zfdiv_posinf_den : forall x,
  zfdiv x PosInf = if zisneg x then Fin (-1) else Fin 0.
Proof. intros [ | a | ]; reflexivity. Qed.

Lemma zmul_pos_den : forall x p, 0 < p ->
  zmul x (Fin p) = match x with
                   | NegInf => NegInf
                   | Fin a => Fin (a * p)
                   | PosInf => PosInf
                   end.
Proof.
  intros [ | a | ] p Hp; simpl; try reflexivity;
    (destruct (Z.eqb_spec p 0) as [H | H]; [ lia | ]);
    unfold sgne; simpl;
    (destruct (Z.ltb_spec p 0) as [H2 | H2]; [ lia | reflexivity ]).
Qed.

Lemma zmul_posinf_den : forall x,
  zmul x PosInf = match x with
                  | NegInf => NegInf
                  | Fin a => if Z.eqb a 0 then Fin 0 else if Z.ltb a 0 then NegInf else PosInf
                  | PosInf => PosInf
                  end.
Proof.
  intros [ | a | ]; simpl; try reflexivity.
  destruct (Z.eqb_spec a 0) as [H | H]; [ reflexivity | ].
  unfold sgne; simpl. destruct (Z.ltb_spec a 0) as [H2 | H2]; reflexivity.
Qed.

(** ** Monotonicity of [zfdiv] over a positive denominator range *)

Lemma zfdiv_mono_num : forall x x' y, zle x x' -> zle (Fin 1) y -> zle (zfdiv x y) (zfdiv x' y).
Proof.
  intros x x' y Hxx' Hy. destruct y as [ | k | ]; simpl in Hy; try tauto.
  - rewrite (zfdiv_pos_den x k) by lia. rewrite (zfdiv_pos_den x' k) by lia.
    destruct x as [ | a | ]; destruct x' as [ | b | ]; simpl in Hxx' |- *; try tauto.
    apply Z.div_le_mono; [ lia | exact Hxx' ].
  - rewrite !zfdiv_posinf_den.
    destruct x as [ | a | ]; destruct x' as [ | b | ]; simpl in Hxx' |- *; try tauto;
      repeat match goal with
      | |- context [ Z.ltb ?u 0 ] => destruct (Z.ltb_spec u 0)
      end; simpl; lia.
Qed.

Lemma zfdiv_den_lo : forall x zl zu c,
  zle (Fin 1) zl -> zle zl (Fin c) -> zle (Fin c) zu ->
  zle (zmin (zfdiv x zl) (zfdiv x zu)) (zfdiv x (Fin c)).
Proof.
  intros x zl zu c H1 H2 H3.
  destruct zl as [ | p | ]; simpl in H1, H2; try tauto.
  rewrite (zfdiv_pos_den x p) by lia. rewrite (zfdiv_pos_den x c) by lia.
  destruct x as [ | a | ].
  - exact I.
  - destruct zu as [ | r | ]; simpl in H3; try tauto.
    + rewrite (zfdiv_pos_den (Fin a) r) by lia. simpl.
      destruct (Z.le_gt_cases 0 a) as [Ha | Ha].
      * apply Z.le_trans with (a / r);
          [ apply Z.le_min_r | apply Zdiv_le_compat_l_nonneg; lia ].
      * apply Z.le_trans with (a / p);
          [ apply Z.le_min_l | apply Zdiv_le_compat_l_neg; lia ].
    + rewrite zfdiv_posinf_den. simpl.
      destruct (Z.ltb_spec a 0) as [Ha | Ha]; simpl.
      * apply Z.le_trans with (a / p);
          [ apply Z.le_min_l | apply Zdiv_le_compat_l_neg; lia ].
      * apply Z.le_trans with 0; [ apply Z.le_min_r | apply Z.div_pos; lia ].
  - apply zle_PosInf.
Qed.

Lemma zfdiv_den_hi : forall x zl zu c,
  zle (Fin 1) zl -> zle zl (Fin c) -> zle (Fin c) zu ->
  zle (zfdiv x (Fin c)) (zmax (zfdiv x zl) (zfdiv x zu)).
Proof.
  intros x zl zu c H1 H2 H3.
  destruct zl as [ | p | ]; simpl in H1, H2; try tauto.
  rewrite (zfdiv_pos_den x p) by lia. rewrite (zfdiv_pos_den x c) by lia.
  destruct x as [ | a | ].
  - apply zle_NegInf.
  - destruct zu as [ | r | ]; simpl in H3; try tauto.
    + rewrite (zfdiv_pos_den (Fin a) r) by lia. simpl.
      destruct (Z.le_gt_cases 0 a) as [Ha | Ha].
      * apply Z.le_trans with (a / p);
          [ apply Zdiv_le_compat_l_nonneg; lia | apply Z.le_max_l ].
      * apply Z.le_trans with (a / r);
          [ apply Zdiv_le_compat_l_neg; lia | apply Z.le_max_r ].
    + rewrite zfdiv_posinf_den. simpl.
      destruct (Z.ltb_spec a 0) as [Ha | Ha]; simpl.
      * apply Z.le_trans with (-1); [ apply Zdiv_neg_upper; lia | apply Z.le_max_r ].
      * apply Z.le_trans with (a / p);
          [ apply Zdiv_le_compat_l_nonneg; lia | apply Z.le_max_l ].
  - exact I.
Qed.

(** *** Soundness of [fdiv+] *)

Lemma gammai_fdivp : forall Y Z b c,
  gammai Y b -> gammai Z c -> zle (Fin 1) (ilo Z) ->
  gammai (fdivp Y Z) (b / c).
Proof.
  intros Y Z b c [Hb1 Hb2] [Hc1 Hc2] HZ.
  assert (Hc : zle (Fin 1) (Fin c)) by (eapply zle_trans; [ exact HZ | exact Hc1 ]).
  assert (Hcz : 1 <= c) by (exact Hc).
  assert (Heq : zfdiv (Fin b) (Fin c) = Fin (b / c)).
  { rewrite (zfdiv_pos_den (Fin b) c) by lia. reflexivity. }
  split.
  - rewrite <- Heq.
    apply (zle_trans _ (zfdiv (ilo Y) (Fin c))).
    + apply (zle_trans _ (zmin (zfdiv (ilo Y) (ilo Z)) (zfdiv (ilo Y) (ihi Z)))).
      * apply zmin_l.
      * apply (zfdiv_den_lo (ilo Y) (ilo Z) (ihi Z) c HZ Hc1 Hc2).
    + apply (zfdiv_mono_num (ilo Y) (Fin b) (Fin c) Hb1 Hc).
  - rewrite <- Heq.
    apply (zle_trans _ (zfdiv (ihi Y) (Fin c))).
    + apply (zfdiv_mono_num (Fin b) (ihi Y) (Fin c) Hb2 Hc).
    + apply (zle_trans _ (zmax (zfdiv (ihi Y) (ilo Z)) (zfdiv (ihi Y) (ihi Z)))).
      * apply (zfdiv_den_hi (ihi Y) (ilo Z) (ihi Z) c HZ Hc1 Hc2).
      * apply zmax_r.
Qed.

(** ** Monotonicity of [zmul] over a positive denominator range *)

Lemma zmul_mono_num_lo : forall x a c, zle x (Fin a) -> 0 < c -> zle (zmul x (Fin c)) (Fin (a * c)).
Proof.
  intros x a c H Hc. rewrite (zmul_pos_den x c) by lia.
  destruct x as [ | u | ]; simpl in H |- *; try tauto. nia.
Qed.

Lemma zmul_mono_num_hi : forall x a c, zle (Fin a) x -> 0 < c -> zle (Fin (a * c)) (zmul x (Fin c)).
Proof.
  intros x a c H Hc. rewrite (zmul_pos_den x c) by lia.
  destruct x as [ | u | ]; simpl in H |- *; try tauto. nia.
Qed.

Lemma zmul_den_lo : forall x zl zu c,
  zle (Fin 1) zl -> zle zl (Fin c) -> zle (Fin c) zu ->
  zle (zmin (zmul x zl) (zmul x zu)) (zmul x (Fin c)).
Proof.
  intros x zl zu c H1 H2 H3.
  destruct zl as [ | p | ]; simpl in H1, H2; try tauto.
  rewrite (zmul_pos_den x p) by lia. rewrite (zmul_pos_den x c) by lia.
  destruct x as [ | a | ].
  - exact I.
  - destruct zu as [ | r | ]; simpl in H3; try tauto.
    + rewrite (zmul_pos_den (Fin a) r) by lia. simpl.
      destruct (Z.le_gt_cases 0 a) as [Ha | Ha].
      * apply Z.le_trans with (a * p); [ apply Z.le_min_l | nia ].
      * apply Z.le_trans with (a * r); [ apply Z.le_min_r | nia ].
    + rewrite zmul_posinf_den.
      destruct (Z.eqb_spec a 0) as [Ha | Ha].
      * subst a. simpl. apply Z.le_trans with 0; [ apply Z.le_min_r | lia ].
      * destruct (Z.ltb_spec a 0) as [Ha2 | Ha2].
        -- exact I.
        -- simpl. nia.
  - apply zle_PosInf.
Qed.

Lemma zmul_den_hi : forall x zl zu c,
  zle (Fin 1) zl -> zle zl (Fin c) -> zle (Fin c) zu ->
  zle (zmul x (Fin c)) (zmax (zmul x zl) (zmul x zu)).
Proof.
  intros x zl zu c H1 H2 H3.
  destruct zl as [ | p | ]; simpl in H1, H2; try tauto.
  rewrite (zmul_pos_den x p) by lia. rewrite (zmul_pos_den x c) by lia.
  destruct x as [ | a | ].
  - apply zle_NegInf.
  - destruct zu as [ | r | ]; simpl in H3; try tauto.
    + rewrite (zmul_pos_den (Fin a) r) by lia. simpl.
      destruct (Z.le_gt_cases 0 a) as [Ha | Ha].
      * apply Z.le_trans with (a * r); [ nia | apply Z.le_max_r ].
      * apply Z.le_trans with (a * p); [ nia | apply Z.le_max_l ].
    + rewrite zmul_posinf_den.
      destruct (Z.eqb_spec a 0) as [Ha | Ha].
      * subst a. simpl. apply Z.le_trans with 0; [ lia | apply Z.le_max_r ].
      * destruct (Z.ltb_spec a 0) as [Ha2 | Ha2].
        -- simpl. nia.
        -- exact I.
  - exact I.
Qed.

Lemma zsub_mono_l : forall A B k, zle A B -> zle (zsub A (Fin k)) (zsub B (Fin k)).
Proof. intros [ | u | ] [ | v | ] k; simpl; intros; try tauto; lia. Qed.

Lemma zsub_zmax_le : forall A B k,
  zle (zsub (zmax A B) (Fin k)) (zmax (zsub A (Fin k)) (zsub B (Fin k))).
Proof. intros [ | u | ] [ | v | ] k; simpl; try exact I; lia. Qed.

(** *** Soundness of [fnum+] *)

Lemma gammai_fnump : forall X Z a b c,
  gammai X a -> gammai Z c -> zle (Fin 1) (ilo Z) -> a = b / c ->
  gammai (fnump X Z) b.
Proof.
  intros X Z a b c [Ha1 Ha2] [Hc1 Hc2] HZ Hdiv.
  assert (Hc : zle (Fin 1) (Fin c)) by (eapply zle_trans; [ exact HZ | exact Hc1 ]).
  assert (Hcz : 1 <= c) by (exact Hc).
  destruct (proj1 (Zfdiv_charac a b c ltac:(lia)) Hdiv) as [Hlo Hhi].
  split.
  - apply (zle_trans _ (zmul (ilo X) (Fin c))).
    + apply (zmul_den_lo (ilo X) (ilo Z) (ihi Z) c HZ Hc1 Hc2).
    + apply (zle_trans _ (Fin (a * c))).
      * apply zmul_mono_num_lo; [ exact Ha1 | lia ].
      * simpl; lia.
  - apply (zle_trans _ (zsub (zmul (zadd (ihi X) (Fin 1)) (Fin c)) (Fin 1))).
    + apply (zle_trans _ (zsub (Fin ((a + 1) * c)) (Fin 1))).
      * simpl; lia.
      * apply zsub_mono_l. apply zmul_mono_num_hi; [ | lia ].
        destruct (ihi X) as [ | u | ]; simpl in Ha2 |- *; try tauto; lia.
    + apply (zle_trans _ (zsub (zmax (zmul (zadd (ihi X) (Fin 1)) (ilo Z))
                                     (zmul (zadd (ihi X) (Fin 1)) (ihi Z))) (Fin 1))).
      * apply zsub_mono_l.
        apply (zmul_den_hi (zadd (ihi X) (Fin 1)) (ilo Z) (ihi Z) c HZ Hc1 Hc2).
      * apply zsub_zmax_le.
Qed.

(** ** Soundness of [fden+] *)

Lemma zcdiv_fin : forall w u, zcdiv (Fin w) (Fin u) = Fin (cdivZ w u).
Proof. intros w u. reflexivity. Qed.

Lemma Zdiv_opp_l : forall w u, u <> 0 -> (- w) / u = w / (- u).
Proof.
  intros w u Hu. rewrite <- (Z.div_opp_opp w (- u)) by lia.
  f_equal. lia.
Qed.

Lemma gammai_fdenp1 : forall X Y a b c,
  gammai X a -> gammai Y b -> 1 <= c -> a = b / c ->
  gammai (fdenp1 X Y) c.
Proof.
  intros X Y a b c [Ha1 Ha2] [Hb1 Hb2] Hc Hdiv.
  destruct (proj1 (Zfdiv_charac a b c ltac:(lia)) Hdiv) as [Hlo Hhi].
  unfold fdenp1.
  destruct (ilo X) as [ | u | ] eqn:EX; simpl in Ha1; cbn [zgt0 zeq0].
  - (* xl = -oo : second branch, [ceil(yu/xl), +oo] *)
    split; [ | exact I ].
    destruct (ihi Y) as [ | w | ] eqn:EY; simpl in Hb2; try tauto.
    + unfold zcdiv. simpl.
      destruct (Z.ltb_spec 0 (- w)) as [H | H]; simpl; lia.
    + unfold zcdiv. simpl. lia.
  - (* xl finite *)
    destruct (Z.ltb_spec 0 u) as [Hu | Hu].
    + (* xl > 0 : [-oo, floor(yu/xl)] *)
      split; [ exact I | ].
      destruct (ihi Y) as [ | w | ] eqn:EY; simpl in Hb2; try tauto.
      * rewrite (zfdiv_pos_den (Fin w) u) by lia. simpl.
        apply Z.div_le_lower_bound; [ lia | nia ].
      * rewrite (zfdiv_pos_den PosInf u) by lia. exact I.
    + destruct (Z.eqb_spec u 0) as [Hu0 | Hu0]; cbn [negb].
      * (* xl = 0 *)
        subst u.
        destruct (ihi Y) as [ | w | ] eqn:EY; simpl in Hb2; try tauto;
          cbn [zisneg].
        -- destruct (Z.ltb_spec w 0) as [Hw | Hw].
           ++ exfalso. nia.
           ++ split; exact I.
        -- split; exact I.
      * (* xl < 0 : [ceil(yu/xl), +oo] *)
        split; [ | exact I ].
        destruct (ihi Y) as [ | w | ] eqn:EY; simpl in Hb2; try tauto.
        -- rewrite zcdiv_fin. unfold cdivZ. simpl.
           rewrite (Zdiv_opp_l w u) by lia.
           assert (Hd : - c <= w / (- u)) by (apply Z.div_le_lower_bound; [ lia | nia ]).
           lia.
        -- unfold zcdiv. simpl.
           destruct (Z.ltb_spec 0 u) as [H | H]; [ lia | exact I ].
  - (* xl = +oo is impossible *)
    exfalso; exact Ha1.
Qed.

Lemma gammai_fdenp2 : forall X Y a b c,
  gammai X a -> gammai Y b -> 1 <= c -> a = b / c ->
  gammai (fdenp2 X Y) c.
Proof.
  intros X Y a b c [Ha1 Ha2] [Hb1 Hb2] Hc Hdiv.
  destruct (proj1 (Zfdiv_charac a b c ltac:(lia)) Hdiv) as [Hlo Hhi].
  unfold fdenp2.
  destruct (ihi X) as [ | v | ] eqn:EX; simpl in Ha2; cbn [zgtm1 zeqm1].
  - (* xu = -oo is impossible *) exfalso; exact Ha2.
  - destruct (Z.ltb_spec (-1) v) as [Hv | Hv].
    + (* xu > -1 : [ceil((yl+1)/(xu+1)), +oo] *)
      split; [ | exact I ].
      destruct (ilo Y) as [ | q | ] eqn:EY; simpl in Hb1; try tauto.
      * unfold zcdiv. simpl.
        destruct (Z.ltb_spec 0 (v + 1)) as [H | H]; [ exact I | lia ].
      * change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
        change (zadd (Fin v) (Fin 1)) with (Fin (v + 1)).
        rewrite zcdiv_fin. unfold cdivZ. simpl.
        assert (Hd : - c <= - (q + 1) / (v + 1))
          by (apply Z.div_le_lower_bound; [ lia | nia ]).
        lia.
    + destruct (Z.eqb_spec v (-1)) as [Hv1 | Hv1]; cbn [negb].
      * (* xu = -1 *)
        subst v.
        destruct (ilo Y) as [ | q | ] eqn:EY; simpl in Hb1; try tauto;
          cbn [zisneg negb].
        -- split; exact I.
        -- destruct (Z.ltb_spec q 0) as [Hq | Hq]; cbn [negb].
           ++ split; exact I.
           ++ exfalso. nia.
      * (* xu < -1 : [-oo, floor((yl+1)/(xu+1))] *)
        split; [ exact I | ].
        destruct (ilo Y) as [ | q | ] eqn:EY; simpl in Hb1; try tauto.
        -- change (zadd (Fin v) (Fin 1)) with (Fin (v + 1)).
           cbn [zadd ihi]. unfold zfdiv.
           destruct (Z.ltb_spec 0 (v + 1)) as [H | H]; [ exfalso; lia | exact I ].
        -- change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
           change (zadd (Fin v) (Fin 1)) with (Fin (v + 1)).
           simpl.
           replace ((q + 1) / (v + 1)) with ((- (q + 1)) / (- (v + 1)))
             by (rewrite Z.div_opp_opp; [ reflexivity | lia ]).
           apply Z.div_le_lower_bound; [ lia | nia ].
  - (* xu = +oo *)
    split; [ | exact I ].
    destruct (ilo Y) as [ | q | ] eqn:EY; simpl in Hb1; try tauto.
    + unfold zcdiv. simpl. lia.
    + change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
      change (zadd PosInf (Fin 1)) with PosInf.
      unfold zcdiv. simpl.
      destruct (Z.ltb_spec (- (q + 1)) 0) as [H | H]; simpl; lia.
Qed.

Lemma gammai_fdenp : forall X Y a b c,
  gammai X a -> gammai Y b -> 1 <= c -> a = b / c ->
  gammai (fdenp X Y) c.
Proof.
  intros X Y a b c HX HY Hc Hdiv. unfold fdenp.
  apply imeet_charac. split.
  - apply imeet_charac. split.
    + split; [ exact Hc | exact I ].
    + eapply gammai_fdenp1; eassumption.
  - eapply gammai_fdenp2; eassumption.
Qed.

Lemma fdenp_ge1 : forall X Y, zle (Fin 1) (ilo (fdenp X Y)).
Proof.
  intros X Y. unfold fdenp.
  apply (zle_trans _ (zmax (Fin 1) (ilo (fdenp1 X Y)))); apply zmax_l.
Qed.

Lemma imeet_ge1 : forall A B, zle (Fin 1) (ilo B) -> zle (Fin 1) (ilo (imeet A B)).
Proof.
  intros A B H. apply (zle_trans _ (ilo B)); [ exact H | apply zmax_r ].
Qed.

(** A version of [upd_sound] where the continuation sees the updated domain. *)
Lemma upd_sound' : forall d x e k asn,
  gammaIc d asn -> gammai e (asn x) ->
  gammaIc (k (setv d x (imeet (d x) e))) asn ->
  gammaIc (upd d x e k) asn.
Proof.
  intros d x e k asn Hd He Hk. unfold upd.
  destruct (ibot_dec (imeet (d x) e)) as [Hb | Hb]; [ | exact Hk ].
  apply gammaIc_setv; [ exact Hd | ].
  apply imeet_charac. split; [ apply Hd | exact He ].
Qed.

(** ** Soundness of the propagator for [x = fdiv(y,z) /\ z >= 1] *)

Definition Rfdivp (asn : Asn Var3) : Prop :=
  1 <= asn Vz /\ asn Vx = asn Vy / asn Vz.

Lemma pfdivp_sound_at : forall d asn,
  gammaIc d asn -> Rfdivp asn -> gammaIc (pfdivp d) asn.
Proof.
  intros d asn Hd [Hz Hdiv]. unfold pfdivp.
  apply upd_sound'.
  - exact Hd.
  - eapply gammai_fdenp; [ apply Hd | apply Hd | exact Hz | exact Hdiv ].
  - set (Z1 := imeet (d Vz) (fdenp (d Vx) (d Vy))).
    set (d1 := setv d Vz Z1).
    assert (HZ1 : zle (Fin 1) (ilo Z1)) by (apply imeet_ge1, fdenp_ge1).
    assert (Hd1 : gammaIc d1 asn).
    { apply gammaIc_setv; [ exact Hd | ].
      apply imeet_charac. split; [ apply Hd | ].
      eapply gammai_fdenp; [ apply Hd | apply Hd | exact Hz | exact Hdiv ]. }
    assert (E1x : d1 Vx = d Vx) by (unfold d1; apply setv_zx).
    assert (E1z : d1 Vz = Z1) by (unfold d1; apply setv_zz).
    apply upd_sound'.
    + exact Hd1.
    + rewrite E1x, E1z.
      eapply gammai_fnump; [ apply Hd | | exact HZ1 | exact Hdiv ].
      rewrite <- E1z. apply Hd1.
    + set (Y1 := imeet (d1 Vy) (fnump (d1 Vx) (d1 Vz))).
      set (d2 := setv d1 Vy Y1).
      assert (Hd2 : gammaIc d2 asn).
      { apply gammaIc_setv; [ exact Hd1 | ].
        apply imeet_charac. split; [ apply Hd1 | ].
        rewrite E1x, E1z.
        eapply gammai_fnump; [ apply Hd | | exact HZ1 | exact Hdiv ].
        rewrite <- E1z. apply Hd1. }
      assert (E2z : d2 Vz = Z1) by (unfold d2; rewrite setv_yz; exact E1z).
      apply upd_sound'.
      * exact Hd2.
      * rewrite Hdiv. apply gammai_fdivp.
        -- apply Hd2.
        -- apply Hd2.
        -- rewrite E2z. exact HZ1.
      * apply gammaIc_setv; [ exact Hd2 | ].
        apply imeet_charac. split; [ apply Hd2 | ].
        rewrite Hdiv. apply gammai_fdivp.
        -- apply Hd2.
        -- apply Hd2.
        -- rewrite E2z. exact HZ1.
Qed.

(** ** Transfer along the sign transformations *)

Definition anegxy (asn : Asn Var3) : Asn Var3 :=
  fun w => match w with Vx => - asn Vx | Vy => - asn Vy | Vz => asn Vz end.
Definition anegyz (asn : Asn Var3) : Asn Var3 :=
  fun w => match w with Vx => asn Vx | Vy => - asn Vy | Vz => - asn Vz end.
Definition anegxz (asn : Asn Var3) : Asn Var3 :=
  fun w => match w with Vx => - asn Vx | Vy => asn Vy | Vz => - asn Vz end.

Lemma gammaIc_znegxy_iff : forall d asn, gammaIc (znegxy d) asn <-> gammaIc d (anegxy asn).
Proof.
  intros d asn; split; intros H w; destruct w;
    solve [ apply ineg_charac; apply (H Vx) | apply ineg_charac; apply (H Vy)
          | apply (H Vz)
          | apply (ineg_charac (d Vx) (asn Vx)); apply (H Vx)
          | apply (ineg_charac (d Vy) (asn Vy)); apply (H Vy) ].
Qed.

Lemma gammaIc_znegyz_iff : forall d asn, gammaIc (znegyz d) asn <-> gammaIc d (anegyz asn).
Proof.
  intros d asn; split; intros H w; destruct w;
    solve [ apply (H Vx)
          | apply ineg_charac; apply (H Vy) | apply ineg_charac; apply (H Vz)
          | apply (ineg_charac (d Vy) (asn Vy)); apply (H Vy)
          | apply (ineg_charac (d Vz) (asn Vz)); apply (H Vz) ].
Qed.

Lemma gammaIc_znegxz_iff : forall d asn, gammaIc (znegxz d) asn <-> gammaIc d (anegxz asn).
Proof.
  intros d asn; split; intros H w; destruct w;
    solve [ apply (H Vy)
          | apply ineg_charac; apply (H Vx) | apply ineg_charac; apply (H Vz)
          | apply (ineg_charac (d Vx) (asn Vx)); apply (H Vx)
          | apply (ineg_charac (d Vz) (asn Vz)); apply (H Vz) ].
Qed.

Lemma gammaIc_znegxy_fwd : forall d asn, gammaIc d asn -> gammaIc (znegxy d) (anegxy asn).
Proof.
  intros d asn H w; destruct w; simpl;
    try (apply ineg_charac; rewrite Z.opp_involutive); apply H.
Qed.

Lemma gammaIc_znegyz_fwd : forall d asn, gammaIc d asn -> gammaIc (znegyz d) (anegyz asn).
Proof.
  intros d asn H w; destruct w; simpl;
    try (apply ineg_charac; rewrite Z.opp_involutive); apply H.
Qed.

Lemma gammaIc_znegxz_fwd : forall d asn, gammaIc d asn -> gammaIc (znegxz d) (anegxz asn).
Proof.
  intros d asn H w; destruct w; simpl;
    try (apply ineg_charac; rewrite Z.opp_involutive); apply H.
Qed.

(** ** Monotonicity of the concretisation and joins *)

Lemma gammaIc_mono : forall (e e' : IDom3) asn, idle e e' -> gammaIc e asn -> gammaIc e' asn.
Proof.
  intros e e' asn H.
  apply (galois_mono_gamma (@Incl Var3) (@idle Var3) alphaIc gammaIc
           (conj (@Incl_refl Var3) (@Incl_trans Var3)) (@idle_preorder Var3)
           galois_concrete_interval e e' H).
Qed.

Lemma gammaIc_join_l : forall (e e' : IDom3) asn,
  gammaIc e asn -> gammaIc (idjoin Vlist3 Vall3 e e') asn.
Proof.
  intros e e' asn H. eapply gammaIc_mono; [ | exact H ].
  apply (proj1 (idjoin_is_join Var3 Vlist3 Vall3 e e')). left; reflexivity.
Qed.

Lemma gammaIc_join_r : forall (e e' : IDom3) asn,
  gammaIc e' asn -> gammaIc (idjoin Vlist3 Vall3 e e') asn.
Proof.
  intros e e' asn H. eapply gammaIc_mono; [ | exact H ].
  apply (proj1 (idjoin_is_join Var3 Vlist3 Vall3 e e')). right; reflexivity.
Qed.

Lemma gammaIc_posy : forall d asn, gammaIc d asn -> 0 <= asn Vy -> gammaIc (posy d) asn.
Proof.
  intros d asn H Hy. apply gammaIc_setv; [ exact H | ].
  apply imeet_charac. split; [ apply H | split; [ exact Hy | exact I ]].
Qed.

Lemma gammaIc_negy : forall d asn, gammaIc d asn -> asn Vy <= 0 -> gammaIc (negy d) asn.
Proof.
  intros d asn H Hy. apply gammaIc_setv; [ exact H | ].
  apply imeet_charac. split; [ apply H | split; [ exact I | exact Hy ]].
Qed.

(** ** Soundness of the four division propagators *)

Lemma pfdiv_sound_at : forall d asn,
  gammaIc d asn -> rel cfdiv asn -> gammaIc (pfdiv d) asn.
Proof.
  intros d asn Hd Hr. apply rel_cfdiv in Hr. destruct Hr as [Hz Hdiv].
  unfold pfdiv, pjoin2.
  destruct (Z.le_gt_cases 1 (asn Vz)) as [Hz1 | Hz1].
  - apply gammaIc_join_l. apply pfdivp_sound_at; [ exact Hd | split; assumption ].
  - apply gammaIc_join_r.
    apply (proj2 (gammaIc_znegyz_iff _ _)).
    apply pfdivp_sound_at.
    + apply gammaIc_znegyz_fwd. exact Hd.
    + split; simpl; [ lia | ]. rewrite Z.div_opp_opp by lia. exact Hdiv.
Qed.

Lemma pcdiv_sound_at : forall d asn,
  gammaIc d asn -> rel ccdiv asn -> gammaIc (pcdiv d) asn.
Proof.
  intros d asn Hd Hr. apply rel_ccdiv in Hr. destruct Hr as [Hz Hdiv].
  unfold cdivZ in Hdiv. unfold pcdiv, pjoin2.
  destruct (Z.le_gt_cases 1 (asn Vz)) as [Hz1 | Hz1].
  - apply gammaIc_join_l.
    apply (proj2 (gammaIc_znegxy_iff _ _)).
    apply pfdivp_sound_at.
    + apply gammaIc_znegxy_fwd. exact Hd.
    + split; simpl; [ lia | ]. lia.
  - apply gammaIc_join_r.
    apply (proj2 (gammaIc_znegxz_iff _ _)).
    apply pfdivp_sound_at.
    + apply gammaIc_znegxz_fwd. exact Hd.
    + split; simpl; [ lia | ].
      rewrite <- (Zdiv_opp_l (asn Vy) (asn Vz)) by lia. lia.
Qed.

Lemma pediv_sound_at : forall d asn,
  gammaIc d asn -> rel cediv asn -> gammaIc (pediv d) asn.
Proof.
  intros d asn Hd Hr. apply rel_cediv in Hr. destruct Hr as [Hz Hdiv].
  unfold edivZ, cdivZ in Hdiv. unfold pediv, pjoin2.
  destruct (Z.le_gt_cases 1 (asn Vz)) as [Hz1 | Hz1].
  - apply gammaIc_join_l.
    destruct (Z.ltb_spec 0 (asn Vz)) as [H | H]; [ | lia ].
    apply pfdivp_sound_at; [ exact Hd | split; assumption ].
  - apply gammaIc_join_r.
    destruct (Z.ltb_spec 0 (asn Vz)) as [H | H]; [ lia | ].
    apply (proj2 (gammaIc_znegxz_iff _ _)).
    apply pfdivp_sound_at.
    + apply gammaIc_znegxz_fwd. exact Hd.
    + split; simpl; [ lia | ].
      rewrite <- (Zdiv_opp_l (asn Vy) (asn Vz)) by lia. lia.
Qed.

Lemma Zquot_neg_den : forall y z, 0 <= y -> z < 0 -> Z.quot y z = - (y / (- z)).
Proof.
  intros y z Hy Hz. rewrite <- (Z.opp_involutive z) at 1.
  rewrite Z.quot_opp_r by lia. rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

Lemma Zquot_neg_num : forall y z, y <= 0 -> 0 < z -> Z.quot y z = - ((- y) / z).
Proof.
  intros y z Hy Hz. rewrite <- (Z.opp_involutive y) at 1.
  rewrite Z.quot_opp_l by lia. rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

Lemma Zquot_neg_both : forall y z, y <= 0 -> z < 0 -> Z.quot y z = (- y) / (- z).
Proof.
  intros y z Hy Hz.
  rewrite <- (Z.opp_involutive y) at 1. rewrite <- (Z.opp_involutive z) at 1.
  rewrite Z.quot_opp_opp by lia. rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

Lemma ptdiv_sound_at : forall d asn,
  gammaIc d asn -> rel ctdiv asn -> gammaIc (ptdiv d) asn.
Proof.
  intros d asn Hd Hr. apply rel_ctdiv in Hr. destruct Hr as [Hz Hdiv].
  unfold ptdiv, pjoin2.
  destruct (Z.le_gt_cases 0 (asn Vy)) as [Hy | Hy];
  destruct (Z.le_gt_cases 1 (asn Vz)) as [Hz1 | Hz1].
  - (* quadrant 1: y >= 0, z >= 1 *)
    apply gammaIc_join_l. apply gammaIc_join_l.
    apply pfdivp_sound_at.
    + apply gammaIc_posy; assumption.
    + split; [ exact Hz1 | ].
      rewrite Hdiv. apply Z.quot_div_nonneg; lia.
  - (* quadrant 2: y >= 0, z <= -1 *)
    apply gammaIc_join_l. apply gammaIc_join_r.
    apply (proj2 (gammaIc_znegxz_iff _ _)).
    apply pfdivp_sound_at.
    + apply gammaIc_znegxz_fwd. apply gammaIc_posy; assumption.
    + split; simpl; [ lia | ].
      rewrite (Zquot_neg_den (asn Vy) (asn Vz)) in Hdiv by lia. lia.
  - (* quadrant 3: y <= 0, z >= 1 *)
    apply gammaIc_join_r. apply gammaIc_join_l.
    apply (proj2 (gammaIc_znegxy_iff _ _)).
    apply pfdivp_sound_at.
    + apply gammaIc_znegxy_fwd. apply gammaIc_negy; [ exact Hd | lia ].
    + split; simpl; [ lia | ].
      rewrite (Zquot_neg_num (asn Vy) (asn Vz)) in Hdiv by lia. lia.
  - (* quadrant 4: y <= 0, z <= -1 *)
    apply gammaIc_join_r. apply gammaIc_join_r.
    apply (proj2 (gammaIc_znegyz_iff _ _)).
    apply pfdivp_sound_at.
    + apply gammaIc_znegyz_fwd. apply gammaIc_negy; [ exact Hd | lia ].
    + split; simpl; [ lia | ].
      rewrite (Zquot_neg_both (asn Vy) (asn Vz)) in Hdiv by lia. exact Hdiv.
Qed.

(** Soundness of the four propagators, in the sense of the paper. *)
Theorem claim20_sound :
  sound (@idle Var3) alphaIc gammaIc (csem cfdiv) pfdiv
  /\ sound (@idle Var3) alphaIc gammaIc (csem ccdiv) pcdiv
  /\ sound (@idle Var3) alphaIc gammaIc (csem ctdiv) ptdiv
  /\ sound (@idle Var3) alphaIc gammaIc (csem cediv) pediv.
Proof.
  split; [ | split; [ | split ]]; apply sound_iff; intros d asn Hg Hr.
  - apply pfdiv_sound_at; assumption.
  - apply pcdiv_sound_at; assumption.
  - apply ptdiv_sound_at; assumption.
  - apply pediv_sound_at; assumption.
Qed.

(** ** Exactness of [fden+]

    [fden+ X Y] is not merely a sound relaxation: it characterises *exactly*
    the denominators [c] for which the constraint is feasible, namely
    [1 <= c /\ xl * c <= yu /\ yl <= (xu + 1) * c - 1].  This is the key
    property behind both the alpha-completeness and the monotonicity of the
    propagator. *)

Lemma Zdiv_le_lower_iff : forall a b q, 0 < b -> (q <= a / b <-> b * q <= a).
Proof.
  intros a b q Hb; split; intros H.
  - apply Z.le_trans with (b * (a / b)).
    + apply Z.mul_le_mono_nonneg_l; lia.
    + apply Z.mul_div_le; lia.
  - apply Z.div_le_lower_bound; assumption.
Qed.

Definition fden_cond (X Y : Itv) (c : Z) : Prop :=
  zle (zmul (ilo X) (Fin c)) (ihi Y)
  /\ zle (ilo Y) (zsub (zmul (zadd (ihi X) (Fin 1)) (Fin c)) (Fin 1)).

Lemma fdenp1_iff : forall X Y c, 1 <= c -> ~ ibot X -> ~ ibot Y ->
  (gammai (fdenp1 X Y) c <-> zle (zmul (ilo X) (Fin c)) (ihi Y)).
Proof.
  intros X Y c Hc HX HY.
  apply nibot_iff in HX; destruct HX as [_ [HXl _]].
  apply nibot_iff in HY; destruct HY as [_ [_ HYu]].
  unfold fdenp1.
  destruct (ilo X) as [ | u | ] eqn:EX; [ | | congruence ]; cbn [zgt0 zeq0].
  - (* xl = -oo : both sides hold *)
    rewrite (zmul_pos_den NegInf c) by lia.
    split; intros _; [ apply zle_NegInf | ].
    split; [ | exact I ].
    destruct (ihi Y) as [ | w | ] eqn:EY; [ congruence | | ].
    + unfold zcdiv; simpl. destruct (Z.ltb_spec 0 (- w)) as [H | H]; simpl; lia.
    + unfold zcdiv; simpl. lia.
  - destruct (Z.ltb_spec 0 u) as [Hu | Hu].
    + (* xl > 0 *)
      rewrite (zmul_pos_den (Fin u) c) by lia.
      destruct (ihi Y) as [ | w | ] eqn:EY; [ congruence | | ].
      * rewrite (zfdiv_pos_den (Fin w) u) by lia.
        split.
        -- intros [_ H2]. simpl in H2 |- *. apply Zdiv_le_lower_iff in H2; lia.
        -- intros H. simpl in H. split; [ exact I | ].
           simpl. apply Zdiv_le_lower_iff; lia.
      * rewrite (zfdiv_pos_den PosInf u) by lia.
        split; intros _; [ exact I | split; exact I ].
    + destruct (Z.eqb_spec u 0) as [Hu0 | Hu0]; cbn [negb].
      * (* xl = 0 *)
        subst u. rewrite (zmul_pos_den (Fin 0) c) by lia.
        destruct (ihi Y) as [ | w | ] eqn:EY; [ congruence | | ]; cbn [zisneg].
        -- destruct (Z.ltb_spec w 0) as [Hw | Hw].
           ++ split.
              ** intros [H1 H2]. simpl in H1, H2. lia.
              ** intros H. simpl in H. lia.
           ++ split; intros _; [ simpl; lia | split; exact I ].
        -- split; intros _; [ exact I | split; exact I ].
      * (* xl < 0 *)
        rewrite (zmul_pos_den (Fin u) c) by lia.
        destruct (ihi Y) as [ | w | ] eqn:EY; [ congruence | | ].
        -- rewrite zcdiv_fin. unfold cdivZ.
           rewrite (Zdiv_opp_l w u) by lia.
           split.
           ++ intros [H1 _]. simpl in H1 |- *.
              assert (H : - c <= w / (- u)) by lia.
              apply Zdiv_le_lower_iff in H; lia.
           ++ intros H. simpl in H. split; [ | exact I ]. simpl.
              assert (H2 : - c <= w / (- u)) by (apply Zdiv_le_lower_iff; lia).
              lia.
        -- split; intros _; [ exact I | ].
           split; [ | exact I ]. unfold zcdiv; simpl.
           destruct (Z.ltb_spec 0 u) as [H | H]; [ lia | exact I ].
Qed.

Lemma fdenp2_iff : forall X Y c, 1 <= c -> ~ ibot X -> ~ ibot Y ->
  (gammai (fdenp2 X Y) c <->
   zle (ilo Y) (zsub (zmul (zadd (ihi X) (Fin 1)) (Fin c)) (Fin 1))).
Proof.
  intros X Y c Hc HX HY.
  apply nibot_iff in HX; destruct HX as [_ [_ HXu]].
  apply nibot_iff in HY; destruct HY as [_ [HYl _]].
  unfold fdenp2.
  destruct (ihi X) as [ | v | ] eqn:EX; [ congruence | | ]; cbn [zgtm1 zeqm1].
  - destruct (Z.ltb_spec (-1) v) as [Hv | Hv].
    + (* xu > -1 *)
      change (zadd (Fin v) (Fin 1)) with (Fin (v + 1)).
      rewrite (zmul_pos_den (Fin (v + 1)) c) by lia.
      destruct (ilo Y) as [ | q | ] eqn:EY; [ | | congruence ].
      * (* yl = -oo : both sides hold *)
        change (zadd NegInf (Fin 1)) with NegInf.
        split; intros _; [ exact I | ].
        split; [ | exact I ]. unfold zcdiv; simpl.
        destruct (Z.ltb_spec 0 (v + 1)) as [H | H]; [ exact I | lia ].
      * change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
        rewrite zcdiv_fin. unfold cdivZ.
        split.
        -- intros [H1 _]. simpl in H1 |- *.
           assert (H : - c <= (- (q + 1)) / (v + 1)) by lia.
           apply Zdiv_le_lower_iff in H; lia.
        -- intros H. simpl in H. split; [ | exact I ]. simpl.
           assert (H2 : - c <= (- (q + 1)) / (v + 1))
             by (apply Zdiv_le_lower_iff; lia).
           lia.
    + destruct (Z.eqb_spec v (-1)) as [Hv1 | Hv1]; cbn [negb].
      * (* xu = -1 *)
        subst v. change (zadd (Fin (-1)) (Fin 1)) with (Fin 0).
        rewrite (zmul_pos_den (Fin 0) c) by lia.
        destruct (ilo Y) as [ | q | ] eqn:EY; [ | | congruence ]; cbn [zisneg negb].
        -- split; intros _; [ exact I | split; exact I ].
        -- destruct (Z.ltb_spec q 0) as [Hq | Hq]; cbn [negb].
           ++ split; intros _; [ simpl; lia | split; exact I ].
           ++ split.
              ** intros [H1 H2]. simpl in H1, H2. lia.
              ** intros H. simpl in H. lia.
      * (* xu < -1 *)
        change (zadd (Fin v) (Fin 1)) with (Fin (v + 1)).
        rewrite (zmul_pos_den (Fin (v + 1)) c) by lia.
        destruct (ilo Y) as [ | q | ] eqn:EY; [ | | congruence ].
        -- change (zadd NegInf (Fin 1)) with NegInf.
           split; intros _; [ exact I | ].
           split; [ exact I | ]. unfold zfdiv.
           destruct (Z.ltb_spec 0 (v + 1)) as [H | H]; [ lia | exact I ].
        -- change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
           replace (zfdiv (Fin (q + 1)) (Fin (v + 1)))
             with (Fin ((q + 1) / (v + 1))) by reflexivity.
           replace ((q + 1) / (v + 1)) with ((- (q + 1)) / (- (v + 1)))
             by (rewrite Z.div_opp_opp; [ reflexivity | lia ]).
           split.
           ++ intros [_ H2]. simpl in H2 |- *.
              apply Zdiv_le_lower_iff in H2; lia.
           ++ intros H. simpl in H. split; [ exact I | ]. simpl.
              apply Zdiv_le_lower_iff; lia.
  - (* xu = +oo : both sides hold *)
    change (zadd PosInf (Fin 1)) with PosInf.
    rewrite (zmul_pos_den PosInf c) by lia.
    split; intros _; [ apply zle_PosInf | ].
    split; [ | exact I ].
    destruct (ilo Y) as [ | q | ] eqn:EY; [ | | congruence ].
    + change (zadd NegInf (Fin 1)) with NegInf. unfold zcdiv; simpl. lia.
    + change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)). unfold zcdiv; simpl.
      destruct (Z.ltb_spec (- (q + 1)) 0) as [H | H]; simpl; lia.
Qed.

Lemma fdenp_iff : forall X Y c, ~ ibot X -> ~ ibot Y ->
  (gammai (fdenp X Y) c <-> (1 <= c /\ fden_cond X Y c)).
Proof.
  intros X Y c HX HY. unfold fdenp, fden_cond. split.
  - intros H.
    destruct (proj1 (imeet_charac _ _ _) H) as [H12 H2].
    destruct (proj1 (imeet_charac _ _ _) H12) as [H0 H1].
    assert (Hc : 1 <= c) by (destruct H0 as [Hc _]; exact Hc).
    split; [ exact Hc | split ].
    + apply (proj1 (fdenp1_iff X Y c Hc HX HY) H1).
    + apply (proj1 (fdenp2_iff X Y c Hc HX HY) H2).
  - intros [Hc [Hc1 Hc2]].
    apply imeet_charac; split; [ apply imeet_charac; split | ].
    + split; [ exact Hc | exact I ].
    + apply (proj2 (fdenp1_iff X Y c Hc HX HY) Hc1).
    + apply (proj2 (fdenp2_iff X Y c Hc HX HY) Hc2).
Qed.

(** ** From a feasible denominator to a solution

    For a fixed [c >= 1] the numerators that admit a quotient inside [X] form
    the interval [bwin X c = [xl*c, (xu+1)*c - 1]] (the union of the "staircase"
    intervals [ [a*c, (a+1)*c-1] ] for [a] in [X], which are contiguous). *)

Definition bwin (X : Itv) (c : Z) : Itv :=
  mkI (zmul (ilo X) (Fin c)) (zsub (zmul (zadd (ihi X) (Fin 1)) (Fin c)) (Fin 1)).

Lemma bwin_to_X : forall X c b, 1 <= c -> gammai (bwin X c) b -> gammai X (b / c).
Proof.
  intros X c b Hc [H1 H2]. unfold bwin in H1, H2; simpl in H1, H2. split.
  - destruct (ilo X) as [ | u | ].
    + exact I.
    + rewrite (zmul_pos_den (Fin u) c) in H1 by lia. simpl in H1 |- *.
      apply Zdiv_le_lower_iff; lia.
    + rewrite (zmul_pos_den PosInf c) in H1 by lia. exact H1.
  - destruct (ihi X) as [ | v | ].
    + change (zadd NegInf (Fin 1)) with NegInf in H2.
      rewrite (zmul_pos_den NegInf c) in H2 by lia. exact H2.
    + change (zadd (Fin v) (Fin 1)) with (Fin (v + 1)) in H2.
      rewrite (zmul_pos_den (Fin (v + 1)) c) in H2 by lia. simpl in H2 |- *.
      apply Z.lt_succ_r. apply Z.div_lt_upper_bound; [ lia | nia ].
    + exact I.
Qed.

Lemma bwin_nibot : forall X c, ~ ibot X -> 1 <= c -> ~ ibot (bwin X c).
Proof.
  intros X c HX Hc. apply nibot_iff in HX. destruct HX as [H1 [H2 H3]].
  apply nibot_iff. unfold bwin; simpl. split; [ | split ].
  - destruct (ilo X) as [ | u | ]; destruct (ihi X) as [ | v | ];
      simpl in H1; try congruence;
      repeat (rewrite (zmul_pos_den _ c) by lia);
      try (change (zadd (Fin v) (Fin 1)) with (Fin (v + 1)));
      try (change (zadd PosInf (Fin 1)) with PosInf);
      try (rewrite (zmul_pos_den _ c) by lia); simpl; try exact I; nia.
  - destruct (ilo X) as [ | u | ]; try congruence;
      rewrite (zmul_pos_den _ c) by lia; discriminate.
  - destruct (ihi X) as [ | v | ]; try congruence.
    + change (zadd (Fin v) (Fin 1)) with (Fin (v + 1)).
      rewrite (zmul_pos_den _ c) by lia. discriminate.
    + change (zadd PosInf (Fin 1)) with PosInf.
      rewrite (zmul_pos_den _ c) by lia. discriminate.
Qed.

(** The window of feasible numerators for a feasible denominator is non-empty. *)
Lemma feasible_window : forall X Y c,
  ~ ibot X -> ~ ibot Y -> 1 <= c -> fden_cond X Y c ->
  ~ ibot (imeet Y (bwin X c)).
Proof.
  intros X Y c HX HY Hc [Hf1 Hf2].
  assert (HB := bwin_nibot X c HX Hc).
  apply nibot_iff in HB. destruct HB as [HB1 [HB2 HB3]].
  assert (HY' := HY). apply nibot_iff in HY'. destruct HY' as [HY1 [HY2 HY3]].
  apply nibot_iff. unfold imeet; simpl. split; [ | split ].
  - apply zmax_lub; apply zmin_glb; assumption.
  - apply zmax_notPosInf; assumption.
  - apply zmin_notNegInf; assumption.
Qed.

Lemma solution_of_c : forall X Y c,
  ~ ibot X -> ~ ibot Y -> 1 <= c -> fden_cond X Y c ->
  exists b, gammai Y b /\ gammai X (b / c).
Proof.
  intros X Y c HX HY Hc Hf.
  destruct (gammai_nonempty _ (feasible_window X Y c HX HY Hc Hf)) as [b Hb].
  exists b. split.
  - apply (imeet_l _ _ _ Hb).
  - apply bwin_to_X; [ exact Hc | apply (imeet_r _ _ _ Hb) ].
Qed.

(** ** Choosing a concrete denominator

    The bounds of [fnum+] and [fdiv+] are minima/maxima over the two endpoints
    of the (possibly infinite) interval of denominators.  These lemmas turn
    such a bound into an actual integer denominator inside the interval. *)

Lemma zmin_cases : forall A B, zmin A B = A \/ zmin A B = B.
Proof. intros [ | a | ] [ | b | ]; simpl; auto.
  destruct (Z.min_dec a b) as [H | H]; rewrite H; auto. Qed.

Lemma zmax_cases : forall A B, zmax A B = A \/ zmax A B = B.
Proof. intros [ | a | ] [ | b | ]; simpl; auto.
  destruct (Z.max_dec a b) as [H | H]; rewrite H; auto. Qed.

Lemma Zge1_lo : forall Zi, ~ ibot Zi -> zle (Fin 1) (ilo Zi) ->
  exists p, ilo Zi = Fin p /\ 1 <= p /\ zle (Fin p) (ihi Zi).
Proof.
  intros Zi HZ H1. apply nibot_iff in HZ. destruct HZ as [Hle [Hp Hq]].
  destruct (ilo Zi) as [ | p | ] eqn:E; [ simpl in H1; tauto | | congruence ].
  exists p. split; [ reflexivity | split; [ exact H1 | exact Hle ]].
Qed.

Lemma find_c_lo : forall (xl : Zinf) (Zi : Itv) (m : Z),
  ~ ibot Zi -> zle (Fin 1) (ilo Zi) ->
  zle (zmin (zmul xl (ilo Zi)) (zmul xl (ihi Zi))) (Fin m) ->
  exists c, gammai Zi c /\ 1 <= c /\ zle (zmul xl (Fin c)) (Fin m).
Proof.
  intros xl Zi m HZ H1 Hmin.
  destruct (Zge1_lo Zi HZ H1) as [p [Ep [Hp Hpu]]].
  destruct (zmin_cases (zmul xl (ilo Zi)) (zmul xl (ihi Zi))) as [E | E];
    rewrite E in Hmin.
  - exists p. rewrite Ep in Hmin. split; [ split; [ rewrite Ep; apply zle_refl | exact Hpu ] | ].
    split; [ exact Hp | exact Hmin ].
  - destruct (ihi Zi) as [ | r | ] eqn:EU.
    + exfalso. apply nibot_iff in HZ. destruct HZ as [_ [_ H]]. congruence.
    + exists r. simpl in Hpu.
      split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; apply zle_refl ] | ].
      split; [ lia | exact Hmin ].
    + (* the interval of denominators is unbounded *)
      destruct xl as [ | u | ].
      * exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
        split; [ exact Hp | rewrite (zmul_pos_den NegInf p) by lia; apply zle_NegInf ].
      * rewrite zmul_posinf_den in Hmin.
        destruct (Z.eqb_spec u 0) as [Hu0 | Hu0].
        -- subst u. exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
           split; [ exact Hp | ].
           rewrite (zmul_pos_den (Fin 0) p) by lia. simpl in Hmin |- *. lia.
        -- destruct (Z.ltb_spec u 0) as [Hu | Hu]; [ | exfalso; exact Hmin ].
           exists (Z.max p (- m)).
           split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; exact I ] | ].
           split; [ lia | ].
           rewrite (zmul_pos_den (Fin u) (Z.max p (- m))) by lia. simpl. nia.
      * exfalso. rewrite zmul_posinf_den in Hmin. exact Hmin.
Qed.

Lemma find_c_hi : forall (t : Zinf) (Zi : Itv) (m : Z),
  ~ ibot Zi -> zle (Fin 1) (ilo Zi) ->
  zle (Fin m) (zmax (zsub (zmul t (ilo Zi)) (Fin 1)) (zsub (zmul t (ihi Zi)) (Fin 1))) ->
  exists c, gammai Zi c /\ 1 <= c /\ zle (Fin m) (zsub (zmul t (Fin c)) (Fin 1)).
Proof.
  intros t Zi m HZ H1 Hmax.
  destruct (Zge1_lo Zi HZ H1) as [p [Ep [Hp Hpu]]].
  destruct (zmax_cases (zsub (zmul t (ilo Zi)) (Fin 1)) (zsub (zmul t (ihi Zi)) (Fin 1)))
    as [E | E]; rewrite E in Hmax.
  - exists p. rewrite Ep in Hmax.
    split; [ split; [ rewrite Ep; apply zle_refl | exact Hpu ] | ].
    split; [ exact Hp | exact Hmax ].
  - destruct (ihi Zi) as [ | r | ] eqn:EU.
    + exfalso. apply nibot_iff in HZ. destruct HZ as [_ [_ H]]. congruence.
    + exists r. simpl in Hpu.
      split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; apply zle_refl ] | ].
      split; [ lia | exact Hmax ].
    + destruct t as [ | tt | ].
      * exfalso. rewrite (zmul_posinf_den NegInf) in Hmax. exact Hmax.
      * rewrite zmul_posinf_den in Hmax.
        destruct (Z.eqb_spec tt 0) as [Ht0 | Ht0].
        -- subst tt. exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
           split; [ exact Hp | ].
           rewrite (zmul_pos_den (Fin 0) p) by lia. simpl in Hmax |- *. lia.
        -- destruct (Z.ltb_spec tt 0) as [Ht | Ht]; [ exfalso; exact Hmax | ].
           exists (Z.max p (m + 1)).
           split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; exact I ] | ].
           split; [ lia | ].
           rewrite (zmul_pos_den (Fin tt) (Z.max p (m + 1))) by lia. simpl. nia.
      * exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
        split; [ exact Hp | ].
        rewrite (zmul_pos_den PosInf p) by lia. exact I.
Qed.

(** ** The three intervals computed by [pfdivp] *)

Definition pfZ (d : IDom3) : Itv := imeet (d Vz) (fdenp (d Vx) (d Vy)).
Definition pfY (d : IDom3) : Itv := imeet (d Vy) (fnump (d Vx) (pfZ d)).
Definition pfX (d : IDom3) : Itv := imeet (d Vx) (fdivp (pfY d) (pfZ d)).

Lemma pfdivp_spec : forall d,
  isbotI (pfdivp d)
  \/ (~ ibot (pfX d) /\ ~ ibot (pfY d) /\ ~ ibot (pfZ d)
      /\ pfdivp d Vx = pfX d /\ pfdivp d Vy = pfY d /\ pfdivp d Vz = pfZ d).
Proof.
  intros d. unfold pfdivp, upd, pfX, pfY, pfZ.
  destruct (ibot_dec (imeet (d Vz) (fdenp (d Vx) (d Vy)))) as [HZ | HZ].
  { left. apply setv_isbotI. exact HZ. }
  cbn beta. autorewrite with setvdb.
  destruct (ibot_dec (imeet (d Vy)
      (fnump (d Vx) (imeet (d Vz) (fdenp (d Vx) (d Vy)))))) as [HY | HY].
  { left. apply setv_isbotI. exact HY. }
  cbn beta. autorewrite with setvdb.
  destruct (ibot_dec (imeet (d Vx)
      (fdivp (imeet (d Vy) (fnump (d Vx) (imeet (d Vz) (fdenp (d Vx) (d Vy)))))
             (imeet (d Vz) (fdenp (d Vx) (d Vy)))))) as [HX | HX].
  { left. apply setv_isbotI. exact HX. }
  cbn beta. autorewrite with setvdb.
  right. repeat split; assumption.
Qed.

Lemma pfZ_ge1 : forall d, zle (Fin 1) (ilo (pfZ d)).
Proof. intros d. apply imeet_ge1, fdenp_ge1. Qed.

(** Every denominator surviving the first step yields a solution. *)
Lemma pfdivp_sol_of_c : forall d c,
  ~ ibot (d Vx) -> ~ ibot (d Vy) -> gammai (pfZ d) c ->
  exists asn, gammaIc d asn /\ Rfdivp asn /\ asn Vz = c /\
              gammai (imeet (d Vy) (bwin (d Vx) c)) (asn Vy).
Proof.
  intros d c HX HY Hc.
  assert (Hz0 : gammai (d Vz) c) by (apply (imeet_l _ _ _ Hc)).
  assert (Hf : gammai (fdenp (d Vx) (d Vy)) c) by (apply (imeet_r _ _ _ Hc)).
  destruct (proj1 (fdenp_iff (d Vx) (d Vy) c HX HY) Hf) as [Hc1 Hfc].
  destruct (gammai_nonempty _ (feasible_window (d Vx) (d Vy) c HX HY Hc1 Hfc))
    as [b Hb].
  assert (Hb0 : gammai (d Vy) b) by (apply (imeet_l _ _ _ Hb)).
  assert (Ha : gammai (d Vx) (b / c))
    by (apply bwin_to_X; [ exact Hc1 | apply (imeet_r _ _ _ Hb) ]).
  exists (asn3 (b / c) b c). split; [ | split; [ | split ]].
  - apply gammaIc_asn3; assumption.
  - split; simpl; [ lia | reflexivity ].
  - reflexivity.
  - exact Hb.
Qed.

Lemma Zdiv_le_upper_of : forall b c m, 1 <= c -> b <= (m + 1) * c - 1 -> b / c <= m.
Proof.
  intros b c m Hc Hb. apply Z.lt_succ_r.
  apply Z.div_lt_upper_bound; [ lia | nia ].
Qed.

Lemma Zdiv_upper_to_bound : forall s c m, 1 <= c -> s / c <= m -> s <= (m + 1) * c - 1.
Proof.
  intros s c m Hc H.
  assert (Hd := Z.div_mod s c ltac:(lia)).
  assert (Hm := Z.mod_pos_bound s c ltac:(lia)).
  nia.
Qed.

Lemma find_c_div_lo : forall (s : Zinf) (Zi : Itv) (m : Z),
  ~ ibot Zi -> zle (Fin 1) (ilo Zi) -> s <> PosInf ->
  zle (zmin (zfdiv s (ilo Zi)) (zfdiv s (ihi Zi))) (Fin m) ->
  exists c, gammai Zi c /\ 1 <= c /\ zle (zfdiv s (Fin c)) (Fin m).
Proof.
  intros s Zi m HZ H1 Hs Hmin.
  destruct (Zge1_lo Zi HZ H1) as [p [Ep [Hp Hpu]]].
  destruct (zmin_cases (zfdiv s (ilo Zi)) (zfdiv s (ihi Zi))) as [E | E];
    rewrite E in Hmin.
  - exists p. rewrite Ep in Hmin.
    split; [ split; [ rewrite Ep; apply zle_refl | exact Hpu ] | ].
    split; [ exact Hp | exact Hmin ].
  - destruct (ihi Zi) as [ | r | ] eqn:EU.
    + exfalso. apply nibot_iff in HZ. destruct HZ as [_ [_ H]]. congruence.
    + exists r. simpl in Hpu.
      split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; apply zle_refl ] | ].
      split; [ lia | exact Hmin ].
    + rewrite zfdiv_posinf_den in Hmin.
      destruct s as [ | t | ]; [ | | congruence ].
      * exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
        split; [ exact Hp | rewrite (zfdiv_pos_den NegInf p) by lia; exact I ].
      * cbn [zisneg] in Hmin. destruct (Z.ltb_spec t 0) as [Ht | Ht]; simpl in Hmin.
        -- exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
           split; [ exact Hp | ].
           rewrite (zfdiv_pos_den (Fin t) p) by lia. simpl.
           assert (H := Zdiv_neg_upper t p ltac:(lia) Ht). lia.
        -- exists (Z.max p (t + 1)).
           split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; exact I ] | ].
           split; [ lia | ].
           rewrite (zfdiv_pos_den (Fin t) (Z.max p (t + 1))) by lia. simpl.
           rewrite Z.div_small by lia. lia.
Qed.

Lemma find_c_div_hi : forall (s : Zinf) (Zi : Itv) (m : Z),
  ~ ibot Zi -> zle (Fin 1) (ilo Zi) -> s <> NegInf ->
  zle (Fin m) (zmax (zfdiv s (ilo Zi)) (zfdiv s (ihi Zi))) ->
  exists c, gammai Zi c /\ 1 <= c /\ zle (Fin m) (zfdiv s (Fin c)).
Proof.
  intros s Zi m HZ H1 Hs Hmax.
  destruct (Zge1_lo Zi HZ H1) as [p [Ep [Hp Hpu]]].
  destruct (zmax_cases (zfdiv s (ilo Zi)) (zfdiv s (ihi Zi))) as [E | E];
    rewrite E in Hmax.
  - exists p. rewrite Ep in Hmax.
    split; [ split; [ rewrite Ep; apply zle_refl | exact Hpu ] | ].
    split; [ exact Hp | exact Hmax ].
  - destruct (ihi Zi) as [ | r | ] eqn:EU.
    + exfalso. apply nibot_iff in HZ. destruct HZ as [_ [_ H]]. congruence.
    + exists r. simpl in Hpu.
      split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; apply zle_refl ] | ].
      split; [ lia | exact Hmax ].
    + rewrite zfdiv_posinf_den in Hmax.
      destruct s as [ | t | ]; [ congruence | | ].
      * cbn [zisneg] in Hmax. destruct (Z.ltb_spec t 0) as [Ht | Ht]; simpl in Hmax.
        -- (* t < 0 : take a denominator larger than |t|, where the quotient is -1 *)
           exists (Z.max p (- t + 1)).
           split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; exact I ] | ].
           split; [ lia | ].
           rewrite (zfdiv_pos_den (Fin t) (Z.max p (- t + 1))) by lia. simpl.
           assert (Hge : -1 <= t / Z.max p (- t + 1)).
           { apply Zdiv_le_lower_iff; lia. }
           lia.
        -- exists (Z.max p (t + 1)).
           split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; exact I ] | ].
           split; [ lia | ].
           rewrite (zfdiv_pos_den (Fin t) (Z.max p (t + 1))) by lia. simpl.
           rewrite Z.div_small by lia. lia.
      * exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
        split; [ exact Hp | rewrite (zfdiv_pos_den PosInf p) by lia; exact I ].
Qed.

(** ** Support lemmas: every bound computed by [pfdivp] is attained *)

Lemma pf_nibot0 : forall d, ~ ibot (pfX d) -> ~ ibot (pfY d) -> ~ ibot (pfZ d) ->
  ~ ibot (d Vx) /\ ~ ibot (d Vy) /\ ~ ibot (d Vz).
Proof.
  intros d HX HY HZ. split; [ | split ].
  - apply (imeet_nibot_l (d Vx) (fdivp (pfY d) (pfZ d))). exact HX.
  - apply (imeet_nibot_l (d Vy) (fnump (d Vx) (pfZ d))). exact HY.
  - apply (imeet_nibot_l (d Vz) (fdenp (d Vx) (d Vy))). exact HZ.
Qed.

Lemma pf_lo_z : forall d m, ~ ibot (pfX d) -> ~ ibot (pfY d) -> ~ ibot (pfZ d) ->
  zle (ilo (pfZ d)) (Fin m) ->
  exists asn, gammaIc d asn /\ Rfdivp asn /\ asn Vz <= m.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pf_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  destruct (clamp_lo (pfZ d) m HZ1 Hm) as [c [Hc Hcm]].
  destruct (pfdivp_sol_of_c d c HX0 HY0 Hc) as [asn [H1 [H2 [H3 _]]]].
  exists asn. split; [ exact H1 | split; [ exact H2 | rewrite H3; exact Hcm ]].
Qed.

Lemma pf_hi_z : forall d m, ~ ibot (pfX d) -> ~ ibot (pfY d) -> ~ ibot (pfZ d) ->
  zle (Fin m) (ihi (pfZ d)) ->
  exists asn, gammaIc d asn /\ Rfdivp asn /\ m <= asn Vz.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pf_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  destruct (clamp_hi (pfZ d) m HZ1 Hm) as [c [Hc Hcm]].
  destruct (pfdivp_sol_of_c d c HX0 HY0 Hc) as [asn [H1 [H2 [H3 _]]]].
  exists asn. split; [ exact H1 | split; [ exact H2 | rewrite H3; exact Hcm ]].
Qed.

Lemma pf_lo_y : forall d m, ~ ibot (pfX d) -> ~ ibot (pfY d) -> ~ ibot (pfZ d) ->
  zle (ilo (pfY d)) (Fin m) ->
  exists asn, gammaIc d asn /\ Rfdivp asn /\ asn Vy <= m.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pf_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  assert (Hy : zle (ilo (d Vy)) (Fin m)) by (eapply zle_trans; [ apply zmax_l | exact Hm ]).
  assert (Hf : zle (zmin (zmul (ilo (d Vx)) (ilo (pfZ d)))
                         (zmul (ilo (d Vx)) (ihi (pfZ d)))) (Fin m))
    by (eapply zle_trans; [ apply zmax_r | exact Hm ]).
  destruct (find_c_lo (ilo (d Vx)) (pfZ d) m HZ1 (pfZ_ge1 d) Hf) as [c [Hc [Hc1 Hxc]]].
  assert (Hfd : gammai (fdenp (d Vx) (d Vy)) c) by (apply (imeet_r _ _ _ Hc)).
  destruct (proj1 (fdenp_iff (d Vx) (d Vy) c HX0 HY0) Hfd) as [_ Hfc].
  assert (HW : ~ ibot (imeet (d Vy) (bwin (d Vx) c)))
    by (apply feasible_window; assumption).
  assert (HWlo : zle (ilo (imeet (d Vy) (bwin (d Vx) c))) (Fin m))
    by (apply zmax_lub; [ exact Hy | exact Hxc ]).
  destruct (clamp_lo _ m HW HWlo) as [b [Hb Hbm]].
  exists (asn3 (b / c) b c). split; [ | split ].
  - apply gammaIc_asn3.
    + apply bwin_to_X; [ exact Hc1 | apply (imeet_r _ _ _ Hb) ].
    + apply (imeet_l _ _ _ Hb).
    + apply (imeet_l _ _ _ Hc).
  - split; simpl; [ lia | reflexivity ].
  - simpl. exact Hbm.
Qed.

Lemma pf_hi_y : forall d m, ~ ibot (pfX d) -> ~ ibot (pfY d) -> ~ ibot (pfZ d) ->
  zle (Fin m) (ihi (pfY d)) ->
  exists asn, gammaIc d asn /\ Rfdivp asn /\ m <= asn Vy.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pf_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  assert (Hy : zle (Fin m) (ihi (d Vy))) by (eapply zle_trans; [ exact Hm | apply zmin_l ]).
  assert (Hf : zle (Fin m)
     (zmax (zsub (zmul (zadd (ihi (d Vx)) (Fin 1)) (ilo (pfZ d))) (Fin 1))
           (zsub (zmul (zadd (ihi (d Vx)) (Fin 1)) (ihi (pfZ d))) (Fin 1))))
    by (eapply zle_trans; [ exact Hm | apply zmin_r ]).
  destruct (find_c_hi (zadd (ihi (d Vx)) (Fin 1)) (pfZ d) m HZ1 (pfZ_ge1 d) Hf)
    as [c [Hc [Hc1 Hxc]]].
  assert (Hfd : gammai (fdenp (d Vx) (d Vy)) c) by (apply (imeet_r _ _ _ Hc)).
  destruct (proj1 (fdenp_iff (d Vx) (d Vy) c HX0 HY0) Hfd) as [_ Hfc].
  assert (HW : ~ ibot (imeet (d Vy) (bwin (d Vx) c)))
    by (apply feasible_window; assumption).
  assert (HWhi : zle (Fin m) (ihi (imeet (d Vy) (bwin (d Vx) c))))
    by (apply zmin_glb; [ exact Hy | exact Hxc ]).
  destruct (clamp_hi _ m HW HWhi) as [b [Hb Hbm]].
  exists (asn3 (b / c) b c). split; [ | split ].
  - apply gammaIc_asn3.
    + apply bwin_to_X; [ exact Hc1 | apply (imeet_r _ _ _ Hb) ].
    + apply (imeet_l _ _ _ Hb).
    + apply (imeet_l _ _ _ Hc).
  - split; simpl; [ lia | reflexivity ].
  - simpl. exact Hbm.
Qed.

Lemma zmin4_lo_reduce : forall A B C D w, zle A C -> zle B D ->
  zle (zmin4 A B C D) w -> zle (zmin A B) w.
Proof.
  intros A B C D w HAC HBD H.
  assert (Hle : zle (zmin A B) (zmin C D)).
  { apply zmin_glb.
    - eapply zle_trans; [ apply zmin_l | exact HAC ].
    - eapply zle_trans; [ apply zmin_r | exact HBD ]. }
  unfold zmin4 in H.
  destruct (zmin_cases (zmin A B) (zmin C D)) as [E | E]; rewrite E in H.
  - exact H.
  - eapply zle_trans; [ exact Hle | exact H ].
Qed.

Lemma zmax4_hi_reduce : forall A B C D w, zle A C -> zle B D ->
  zle w (zmax4 A B C D) -> zle w (zmax C D).
Proof.
  intros A B C D w HAC HBD H.
  assert (Hle : zle (zmax A B) (zmax C D)).
  { apply zmax_lub.
    - eapply zle_trans; [ exact HAC | apply zmax_l ].
    - eapply zle_trans; [ exact HBD | apply zmax_r ]. }
  unfold zmax4 in H.
  destruct (zmax_cases (zmax A B) (zmax C D)) as [E | E]; rewrite E in H.
  - eapply zle_trans; [ exact H | exact Hle ].
  - exact H.
Qed.

Lemma pf_lo_x : forall d m, ~ ibot (pfX d) -> ~ ibot (pfY d) -> ~ ibot (pfZ d) ->
  zle (ilo (pfX d)) (Fin m) ->
  exists asn, gammaIc d asn /\ Rfdivp asn /\ asn Vx <= m.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pf_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  assert (Hx : zle (ilo (d Vx)) (Fin m)) by (eapply zle_trans; [ apply zmax_l | exact Hm ]).
  assert (H4 : zle (ilo (fdivp (pfY d) (pfZ d))) (Fin m))
    by (eapply zle_trans; [ apply zmax_r | exact Hm ]).
  assert (Hzl : zle (Fin 1) (ilo (pfZ d))) by apply pfZ_ge1.
  destruct (proj1 (nibot_iff (pfZ d)) HZ1) as [HZle [_ _]].
  destruct (proj1 (nibot_iff (pfY d)) HY1) as [Hyle [Hylnp _]].
  assert (Hzu : zle (Fin 1) (ihi (pfZ d))) by (eapply zle_trans; [ exact Hzl | exact HZle ]).
  assert (Hred : zle (zmin (zfdiv (ilo (pfY d)) (ilo (pfZ d)))
                           (zfdiv (ilo (pfY d)) (ihi (pfZ d)))) (Fin m)).
  { apply (zmin4_lo_reduce _ _ _ _ _
             (zfdiv_mono_num (ilo (pfY d)) (ihi (pfY d)) (ilo (pfZ d)) Hyle Hzl)
             (zfdiv_mono_num (ilo (pfY d)) (ihi (pfY d)) (ihi (pfZ d)) Hyle Hzu)).
    exact H4. }
  destruct (find_c_div_lo (ilo (pfY d)) (pfZ d) m HZ1 Hzl Hylnp Hred) as [c [Hc [Hc1 Hdc]]].
  assert (Hfd : gammai (fdenp (d Vx) (d Vy)) c) by (apply (imeet_r _ _ _ Hc)).
  destruct (proj1 (fdenp_iff (d Vx) (d Vy) c HX0 HY0) Hfd) as [_ Hfc].
  assert (HW : ~ ibot (imeet (d Vy) (bwin (d Vx) c)))
    by (apply feasible_window; assumption).
  destruct (proj1 (nibot_iff _) HW) as [HWle [HWnp HWnn]].
  assert (HpyK : zle (ilo (pfY d)) (Fin ((m + 1) * c - 1))).
  { destruct (ilo (pfY d)) as [ | s | ] eqn:Es; [ exact I | | congruence ].
    rewrite (zfdiv_pos_den (Fin s) c) in Hdc by lia.
    simpl in Hdc. simpl. apply Zdiv_upper_to_bound; lia. }
  assert (HylK : zle (ilo (d Vy)) (Fin ((m + 1) * c - 1)))
    by (eapply zle_trans; [ apply zmax_l | exact HpyK ]).
  assert (HxK : zle (zmul (ilo (d Vx)) (Fin c)) (Fin ((m + 1) * c - 1))).
  { rewrite (zmul_pos_den (ilo (d Vx)) c) by lia.
    destruct (ilo (d Vx)) as [ | u | ]; [ exact I | | exact Hx ].
    simpl in Hx |- *. nia. }
  assert (HWn : ~ ibot (imeet (imeet (d Vy) (bwin (d Vx) c))
                              (mkI NegInf (Fin ((m + 1) * c - 1))))).
  { apply nibot_iff. split; [ | split ].
    - apply zmax_lub; [ | apply zle_NegInf ].
      apply zmin_glb; [ exact HWle | apply zmax_lub; [ exact HylK | exact HxK ]].
    - apply zmax_notPosInf; [ exact HWnp | discriminate ].
    - apply zmin_notNegInf; [ exact HWnn | discriminate ]. }
  destruct (gammai_nonempty _ HWn) as [b Hb].
  assert (Hb1 : gammai (imeet (d Vy) (bwin (d Vx) c)) b) by (apply (imeet_l _ _ _ Hb)).
  assert (HbK : b <= (m + 1) * c - 1)
    by (destruct (imeet_r _ _ _ Hb) as [_ H]; exact H).
  exists (asn3 (b / c) b c). split; [ | split ].
  - apply gammaIc_asn3.
    + apply bwin_to_X; [ exact Hc1 | apply (imeet_r _ _ _ Hb1) ].
    + apply (imeet_l _ _ _ Hb1).
    + apply (imeet_l _ _ _ Hc).
  - split; simpl; [ lia | reflexivity ].
  - simpl. apply Zdiv_le_upper_of; [ lia | exact HbK ].
Qed.

Lemma pf_hi_x : forall d m, ~ ibot (pfX d) -> ~ ibot (pfY d) -> ~ ibot (pfZ d) ->
  zle (Fin m) (ihi (pfX d)) ->
  exists asn, gammaIc d asn /\ Rfdivp asn /\ m <= asn Vx.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pf_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  assert (Hx : zle (Fin m) (ihi (d Vx))) by (eapply zle_trans; [ exact Hm | apply zmin_l ]).
  assert (H4 : zle (Fin m) (ihi (fdivp (pfY d) (pfZ d))))
    by (eapply zle_trans; [ exact Hm | apply zmin_r ]).
  assert (Hzl : zle (Fin 1) (ilo (pfZ d))) by apply pfZ_ge1.
  destruct (proj1 (nibot_iff (pfZ d)) HZ1) as [HZle [_ _]].
  destruct (proj1 (nibot_iff (pfY d)) HY1) as [Hyle [_ Hyunn]].
  assert (Hzu : zle (Fin 1) (ihi (pfZ d))) by (eapply zle_trans; [ exact Hzl | exact HZle ]).
  assert (Hred : zle (Fin m) (zmax (zfdiv (ihi (pfY d)) (ilo (pfZ d)))
                                   (zfdiv (ihi (pfY d)) (ihi (pfZ d))))).
  { apply (zmax4_hi_reduce _ _ _ _ _
             (zfdiv_mono_num (ilo (pfY d)) (ihi (pfY d)) (ilo (pfZ d)) Hyle Hzl)
             (zfdiv_mono_num (ilo (pfY d)) (ihi (pfY d)) (ihi (pfZ d)) Hyle Hzu)).
    exact H4. }
  destruct (find_c_div_hi (ihi (pfY d)) (pfZ d) m HZ1 Hzl Hyunn Hred) as [c [Hc [Hc1 Hdc]]].
  assert (Hfd : gammai (fdenp (d Vx) (d Vy)) c) by (apply (imeet_r _ _ _ Hc)).
  destruct (proj1 (fdenp_iff (d Vx) (d Vy) c HX0 HY0) Hfd) as [_ Hfc].
  assert (HW : ~ ibot (imeet (d Vy) (bwin (d Vx) c)))
    by (apply feasible_window; assumption).
  destruct (proj1 (nibot_iff _) HW) as [HWle [HWnp HWnn]].
  assert (HpyK : zle (Fin (m * c)) (ihi (pfY d))).
  { destruct (ihi (pfY d)) as [ | s | ] eqn:Es; [ congruence | | exact I ].
    rewrite (zfdiv_pos_den (Fin s) c) in Hdc by lia.
    simpl in Hdc. simpl. apply Zdiv_le_lower_iff in Hdc; lia. }
  assert (HylK : zle (Fin (m * c)) (ihi (d Vy)))
    by (eapply zle_trans; [ exact HpyK | apply zmin_l ]).
  assert (HxK : zle (Fin (m * c)) (ihi (bwin (d Vx) c))).
  { unfold bwin; simpl.
    destruct (ihi (d Vx)) as [ | v | ]; [ exfalso; exact Hx | | ].
    - change (zadd (Fin v) (Fin 1)) with (Fin (v + 1)).
      rewrite (zmul_pos_den (Fin (v + 1)) c) by lia. simpl in Hx |- *. nia.
    - change (zadd PosInf (Fin 1)) with PosInf.
      rewrite (zmul_pos_den PosInf c) by lia. exact I. }
  assert (HWn : ~ ibot (imeet (imeet (d Vy) (bwin (d Vx) c))
                              (mkI (Fin (m * c)) PosInf))).
  { apply nibot_iff. split; [ | split ].
    - apply zmax_lub.
      + apply zmin_glb; [ exact HWle | apply zle_PosInf ].
      + apply zmin_glb; [ apply zmin_glb; [ exact HylK | exact HxK ] | apply zle_PosInf ].
    - apply zmax_notPosInf; [ exact HWnp | discriminate ].
    - apply zmin_notNegInf; [ exact HWnn | discriminate ]. }
  destruct (gammai_nonempty _ HWn) as [b Hb].
  assert (Hb1 : gammai (imeet (d Vy) (bwin (d Vx) c)) b) by (apply (imeet_l _ _ _ Hb)).
  assert (HbK : m * c <= b) by (destruct (imeet_r _ _ _ Hb) as [H _]; exact H).
  exists (asn3 (b / c) b c). split; [ | split ].
  - apply gammaIc_asn3.
    + apply bwin_to_X; [ exact Hc1 | apply (imeet_r _ _ _ Hb1) ].
    + apply (imeet_l _ _ _ Hb1).
    + apply (imeet_l _ _ _ Hc).
  - split; simpl; [ lia | reflexivity ].
  - simpl. apply Zdiv_le_lower_iff; lia.
Qed.

(** ** From the support lemmas to alpha-completeness *)

Lemma pfdivp_lo_support : forall d x m,
  ~ isbotI (pfdivp d) -> zle (ilo (pfdivp d x)) (Fin m) ->
  exists asn, gammaIc d asn /\ Rfdivp asn /\ asn x <= m.
Proof.
  intros d x m Hnb Hm.
  destruct (pfdivp_spec d) as [Hb | [HX [HY [HZ [Ex [Ey Ez]]]]]]; [ contradiction | ].
  destruct x.
  - rewrite Ex in Hm. apply (pf_lo_x d m HX HY HZ Hm).
  - rewrite Ey in Hm. apply (pf_lo_y d m HX HY HZ Hm).
  - rewrite Ez in Hm. apply (pf_lo_z d m HX HY HZ Hm).
Qed.

Lemma pfdivp_hi_support : forall d x m,
  ~ isbotI (pfdivp d) -> zle (Fin m) (ihi (pfdivp d x)) ->
  exists asn, gammaIc d asn /\ Rfdivp asn /\ m <= asn x.
Proof.
  intros d x m Hnb Hm.
  destruct (pfdivp_spec d) as [Hb | [HX [HY [HZ [Ex [Ey Ez]]]]]]; [ contradiction | ].
  destruct x.
  - rewrite Ex in Hm. apply (pf_hi_x d m HX HY HZ Hm).
  - rewrite Ey in Hm. apply (pf_hi_y d m HX HY HZ Hm).
  - rewrite Ez in Hm. apply (pf_hi_z d m HX HY HZ Hm).
Qed.

Lemma zneg_lo_le : forall J m, zle (zneg (ihi J)) (Fin m) -> zle (Fin (- m)) (ihi J).
Proof. intros J m H. destruct (ihi J) as [ | t | ]; simpl in H |- *; try tauto; lia. Qed.

Lemma zneg_hi_ge : forall J m, zle (Fin m) (zneg (ilo J)) -> zle (ilo J) (Fin (- m)).
Proof. intros J m H. destruct (ilo J) as [ | t | ]; simpl in H |- *; try tauto; lia. Qed.

Lemma ineg_ibot_iff : forall j, ibot (ineg j) <-> ibot j.
Proof.
  intros [jl ju]; unfold ibot, ineg; simpl; split; intros [H | [H | H]];
    destruct jl as [ | a | ]; destruct ju as [ | b | ]; simpl in *;
    solve [ left; simpl; lia | left; simpl; tauto
          | right; left; reflexivity | right; right; reflexivity
          | exfalso; apply H; simpl; try exact I; lia
          | discriminate | congruence ].
Qed.

Lemma isbotI_znegyz : forall e, isbotI (znegyz e) -> isbotI e.
Proof.
  intros e [w Hw]. exists w. destruct w; simpl in Hw;
    solve [ exact Hw | apply (proj1 (ineg_ibot_iff _) Hw) ].
Qed.

Lemma isbotI_znegxy : forall e, isbotI (znegxy e) -> isbotI e.
Proof.
  intros e [w Hw]. exists w. destruct w; simpl in Hw;
    solve [ exact Hw | apply (proj1 (ineg_ibot_iff _) Hw) ].
Qed.

Lemma isbotI_znegxz : forall e, isbotI (znegxz e) -> isbotI e.
Proof.
  intros e [w Hw]. exists w. destruct w; simpl in Hw;
    solve [ exact Hw | apply (proj1 (ineg_ibot_iff _) Hw) ].
Qed.

Lemma gammaIc_setv_inv : forall (d : IDom3) x i asn,
  gammaIc (setv d x i) asn -> gammai i (asn x).
Proof.
  intros d x i asn H. assert (H2 := H x).
  change (gammai (setv d x i x) (asn x)) in H2. rewrite setv_eq in H2. exact H2.
Qed.

Lemma gammaIc_setv_meet_inv : forall (d : IDom3) x i asn,
  gammaIc (setv d x (imeet (d x) i)) asn -> gammaIc d asn.
Proof.
  intros d x i asn H w. destruct (Var3_eq_dec x w) as [E | E].
  - subst w. apply (imeet_l _ _ _ (gammaIc_setv_inv d x _ asn H)).
  - assert (H2 := H w).
    change (gammai (setv d x (imeet (d x) i) w) (asn w)) in H2.
    rewrite setv_neq in H2 by exact E. exact H2.
Qed.

Lemma posy_inv : forall d a, gammaIc (posy d) a -> gammaIc d a /\ 0 <= a Vy.
Proof.
  intros d a H. split.
  - apply (gammaIc_setv_meet_inv d Vy (mkI (Fin 0) PosInf) a H).
  - destruct (imeet_r _ _ _ (gammaIc_setv_inv d Vy _ a H)) as [H1 _]. exact H1.
Qed.

Lemma negy_inv : forall d a, gammaIc (negy d) a -> gammaIc d a /\ a Vy <= 0.
Proof.
  intros d a H. split.
  - apply (gammaIc_setv_meet_inv d Vy (mkI NegInf (Fin 0)) a H).
  - destruct (imeet_r _ _ _ (gammaIc_setv_inv d Vy _ a H)) as [_ H1]. exact H1.
Qed.

(** *** alpha-completeness transported through the sign transformations *)

Lemma acomp_id : forall (d e : IDom3) (c : Constr Var3),
  (forall a, gammaIc e a -> Rfdivp a -> rel c a) ->
  (forall a, gammaIc e a -> gammaIc d a) ->
  idle (pfdivp e) (isem c d).
Proof.
  intros d e c Hsub Hincl.
  destruct (classic (isbotI (pfdivp e))) as [Hb | Hnb]; [ left; exact Hb | ].
  right. intros x. right. split.
  - apply isem_lo_crit. intros m Hm.
    destruct (pfdivp_lo_support e x m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists asn. split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
  - apply isem_hi_crit. intros m Hm.
    destruct (pfdivp_hi_support e x m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists asn. split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
Qed.

Lemma acomp_yz : forall (d e : IDom3) (c : Constr Var3),
  (forall a, gammaIc e a -> Rfdivp a -> rel c (anegyz a)) ->
  (forall a, gammaIc e a -> gammaIc d (anegyz a)) ->
  idle (znegyz (pfdivp e)) (isem c d).
Proof.
  intros d e c Hsub Hincl.
  destruct (classic (isbotI (pfdivp e))) as [Hb | Hnb].
  { left. destruct Hb as [w Hw]. exists w. destruct w;
      solve [ exact Hw | apply (proj2 (ineg_ibot_iff _)); exact Hw ]. }
  right. intros x. right. destruct x; split.
  - apply isem_lo_crit. intros m Hm.
    destruct (pfdivp_lo_support e Vx m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegyz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
  - apply isem_hi_crit. intros m Hm.
    destruct (pfdivp_hi_support e Vx m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegyz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
  - apply isem_lo_crit. intros m Hm. apply zneg_lo_le in Hm.
    destruct (pfdivp_hi_support e Vy (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegyz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_hi_crit. intros m Hm. apply zneg_hi_ge in Hm.
    destruct (pfdivp_lo_support e Vy (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegyz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_lo_crit. intros m Hm. apply zneg_lo_le in Hm.
    destruct (pfdivp_hi_support e Vz (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegyz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_hi_crit. intros m Hm. apply zneg_hi_ge in Hm.
    destruct (pfdivp_lo_support e Vz (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegyz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
Qed.

Lemma acomp_xy : forall (d e : IDom3) (c : Constr Var3),
  (forall a, gammaIc e a -> Rfdivp a -> rel c (anegxy a)) ->
  (forall a, gammaIc e a -> gammaIc d (anegxy a)) ->
  idle (znegxy (pfdivp e)) (isem c d).
Proof.
  intros d e c Hsub Hincl.
  destruct (classic (isbotI (pfdivp e))) as [Hb | Hnb].
  { left. destruct Hb as [w Hw]. exists w. destruct w;
      solve [ exact Hw | apply (proj2 (ineg_ibot_iff _)); exact Hw ]. }
  right. intros x. right. destruct x; split.
  - apply isem_lo_crit. intros m Hm. apply zneg_lo_le in Hm.
    destruct (pfdivp_hi_support e Vx (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxy asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_hi_crit. intros m Hm. apply zneg_hi_ge in Hm.
    destruct (pfdivp_lo_support e Vx (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxy asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_lo_crit. intros m Hm. apply zneg_lo_le in Hm.
    destruct (pfdivp_hi_support e Vy (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxy asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_hi_crit. intros m Hm. apply zneg_hi_ge in Hm.
    destruct (pfdivp_lo_support e Vy (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxy asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_lo_crit. intros m Hm.
    destruct (pfdivp_lo_support e Vz m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxy asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
  - apply isem_hi_crit. intros m Hm.
    destruct (pfdivp_hi_support e Vz m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxy asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
Qed.

Lemma acomp_xz : forall (d e : IDom3) (c : Constr Var3),
  (forall a, gammaIc e a -> Rfdivp a -> rel c (anegxz a)) ->
  (forall a, gammaIc e a -> gammaIc d (anegxz a)) ->
  idle (znegxz (pfdivp e)) (isem c d).
Proof.
  intros d e c Hsub Hincl.
  destruct (classic (isbotI (pfdivp e))) as [Hb | Hnb].
  { left. destruct Hb as [w Hw]. exists w. destruct w;
      solve [ exact Hw | apply (proj2 (ineg_ibot_iff _)); exact Hw ]. }
  right. intros x. right. destruct x; split.
  - apply isem_lo_crit. intros m Hm. apply zneg_lo_le in Hm.
    destruct (pfdivp_hi_support e Vx (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_hi_crit. intros m Hm. apply zneg_hi_ge in Hm.
    destruct (pfdivp_lo_support e Vx (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_lo_crit. intros m Hm.
    destruct (pfdivp_lo_support e Vy m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
  - apply isem_hi_crit. intros m Hm.
    destruct (pfdivp_hi_support e Vy m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
  - apply isem_lo_crit. intros m Hm. apply zneg_lo_le in Hm.
    destruct (pfdivp_hi_support e Vz (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_hi_crit. intros m Hm. apply zneg_hi_ge in Hm.
    destruct (pfdivp_lo_support e Vz (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
Qed.

(** ** alpha-completeness of the four division propagators *)

Definition JOIN := idjoin Vlist3 Vall3.
Definition JOINok := idjoin_is_join Var3 Vlist3 Vall3.

Lemma pfdiv_acomplete : acomplete (@idle Var3) alphaIc gammaIc (csem cfdiv) pfdiv.
Proof.
  apply (proj2 (claim19 (@idle Var3) alphaIc gammaIc (@idle_preorder Var3)
                  JOIN JOINok (csem cfdiv)
                  pfdivp (fun d => znegyz (pfdivp (znegyz d))))).
  split; intros d.
  - apply (acomp_id d d cfdiv).
    + intros a _ [H1 H2]. apply rel_cfdiv. split; [ lia | exact H2 ].
    + intros a H; exact H.
  - apply (acomp_yz d (znegyz d) cfdiv).
    + intros a _ [H1 H2]. apply rel_cfdiv. simpl. split; [ lia | ].
      rewrite Z.div_opp_opp by lia. exact H2.
    + intros a H. apply (proj1 (gammaIc_znegyz_iff d a)). exact H.
Qed.

Lemma pcdiv_acomplete : acomplete (@idle Var3) alphaIc gammaIc (csem ccdiv) pcdiv.
Proof.
  apply (proj2 (claim19 (@idle Var3) alphaIc gammaIc (@idle_preorder Var3)
                  JOIN JOINok (csem ccdiv)
                  (fun d => znegxy (pfdivp (znegxy d)))
                  (fun d => znegxz (pfdivp (znegxz d))))).
  split; intros d.
  - apply (acomp_xy d (znegxy d) ccdiv).
    + intros a _ [H1 H2]. apply rel_ccdiv. simpl. split; [ lia | ].
      unfold cdivZ. rewrite Z.opp_involutive. lia.
    + intros a H. apply (proj1 (gammaIc_znegxy_iff d a)). exact H.
  - apply (acomp_xz d (znegxz d) ccdiv).
    + intros a _ [H1 H2]. apply rel_ccdiv. simpl. split; [ lia | ].
      unfold cdivZ. rewrite Z.div_opp_opp by lia. lia.
    + intros a H. apply (proj1 (gammaIc_znegxz_iff d a)). exact H.
Qed.

Lemma pediv_acomplete : acomplete (@idle Var3) alphaIc gammaIc (csem cediv) pediv.
Proof.
  apply (proj2 (claim19 (@idle Var3) alphaIc gammaIc (@idle_preorder Var3)
                  JOIN JOINok (csem cediv)
                  pfdivp (fun d => znegxz (pfdivp (znegxz d))))).
  split; intros d.
  - apply (acomp_id d d cediv).
    + intros a _ [H1 H2]. apply rel_cediv. split; [ lia | ].
      unfold edivZ. destruct (Z.ltb_spec 0 (a Vz)) as [H | H]; [ exact H2 | lia ].
    + intros a H; exact H.
  - apply (acomp_xz d (znegxz d) cediv).
    + intros a _ [H1 H2]. apply rel_cediv. simpl. split; [ lia | ].
      unfold edivZ. destruct (Z.ltb_spec 0 (- a Vz)) as [H | H]; [ lia | ].
      unfold cdivZ. rewrite Z.div_opp_opp by lia. lia.
    + intros a H. apply (proj1 (gammaIc_znegxz_iff d a)). exact H.
Qed.

Lemma ptdiv_acomplete : acomplete (@idle Var3) alphaIc gammaIc (csem ctdiv) ptdiv.
Proof.
  apply (proj2 (claim19 (@idle Var3) alphaIc gammaIc (@idle_preorder Var3)
                  JOIN JOINok (csem ctdiv)
                  (pjoin2 (fun d => pfdivp (posy d))
                          (fun d => znegxz (pfdivp (znegxz (posy d)))))
                  (pjoin2 (fun d => znegxy (pfdivp (znegxy (negy d))))
                          (fun d => znegyz (pfdivp (znegyz (negy d))))))).
  split.
  - apply (proj2 (claim19 (@idle Var3) alphaIc gammaIc (@idle_preorder Var3)
                    JOIN JOINok (csem ctdiv)
                    (fun d => pfdivp (posy d))
                    (fun d => znegxz (pfdivp (znegxz (posy d)))))).
    split; intros d.
    + (* quadrant 1 *)
      apply (acomp_id d (posy d) ctdiv).
      * intros a Hg [H1 H2]. destruct (posy_inv d a Hg) as [_ Hy].
        apply rel_ctdiv. split; [ lia | ].
        rewrite H2. symmetry. apply Z.quot_div_nonneg; lia.
      * intros a Hg. apply (posy_inv d a Hg).
    + (* quadrant 2 *)
      apply (acomp_xz d (znegxz (posy d)) ctdiv).
      * intros a Hg [H1 H2].
        assert (Hy : 0 <= a Vy).
        { destruct (posy_inv (d) (anegxz a)
                     (proj1 (gammaIc_znegxz_iff (posy d) a) Hg)) as [_ Hy]. exact Hy. }
        apply rel_ctdiv. simpl. split; [ lia | ].
        rewrite (Zquot_neg_den (a Vy) (- a Vz)) by lia.
        rewrite Z.opp_involutive. lia.
      * intros a Hg.
        destruct (posy_inv d (anegxz a)
                   (proj1 (gammaIc_znegxz_iff (posy d) a) Hg)) as [H _]. exact H.
  - apply (proj2 (claim19 (@idle Var3) alphaIc gammaIc (@idle_preorder Var3)
                    JOIN JOINok (csem ctdiv)
                    (fun d => znegxy (pfdivp (znegxy (negy d))))
                    (fun d => znegyz (pfdivp (znegyz (negy d)))))).
    split; intros d.
    + (* quadrant 3 *)
      apply (acomp_xy d (znegxy (negy d)) ctdiv).
      * intros a Hg [H1 H2].
        assert (Hy : 0 <= a Vy).
        { destruct (negy_inv d (anegxy a)
                     (proj1 (gammaIc_znegxy_iff (negy d) a) Hg)) as [_ Hy].
          simpl in Hy. lia. }
        apply rel_ctdiv. simpl. split; [ lia | ].
        rewrite (Zquot_neg_num (- a Vy) (a Vz)) by lia.
        rewrite Z.opp_involutive. lia.
      * intros a Hg.
        destruct (negy_inv d (anegxy a)
                   (proj1 (gammaIc_znegxy_iff (negy d) a) Hg)) as [H _]. exact H.
    + (* quadrant 4 *)
      apply (acomp_yz d (znegyz (negy d)) ctdiv).
      * intros a Hg [H1 H2].
        assert (Hy : 0 <= a Vy).
        { destruct (negy_inv d (anegyz a)
                     (proj1 (gammaIc_znegyz_iff (negy d) a) Hg)) as [_ Hy].
          simpl in Hy. lia. }
        apply rel_ctdiv. simpl. split; [ lia | ].
        rewrite (Zquot_neg_both (- a Vy) (- a Vz)) by lia.
        rewrite !Z.opp_involutive. exact H2.
      * intros a Hg.
        destruct (negy_inv d (anegyz a)
                   (proj1 (gammaIc_znegyz_iff (negy d) a) Hg)) as [H _]. exact H.
Qed.

(** *** Claim 20 *)
Theorem claim20 :
  best (@idle Var3) alphaIc gammaIc (csem cfdiv) pfdiv
  /\ best (@idle Var3) alphaIc gammaIc (csem ccdiv) pcdiv
  /\ best (@idle Var3) alphaIc gammaIc (csem ctdiv) ptdiv
  /\ best (@idle Var3) alphaIc gammaIc (csem cediv) pediv.
Proof.
  destruct claim20_sound as [S1 [S2 [S3 S4]]].
  split; [ | split; [ | split ]]; apply best_iff; split.
  - exact S1. - exact pfdiv_acomplete.
  - exact S2. - exact pcdiv_acomplete.
  - exact S3. - exact ptdiv_acomplete.
  - exact S4. - exact pediv_acomplete.
Qed.
