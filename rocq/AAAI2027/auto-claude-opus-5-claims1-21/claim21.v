(** * Claim 21

    Paper claim (appendix, "Simplified truncated division"):

      tdiv+([yl,yu],[zl,zu]) = [min{[yl/zl],[yl/zu],[yu/zl],[yu/zu]}, max{...}]

      tden+([xl,xu],[yl,yu]) =
        z = [1, +oo]
        if xl > 0  then z <- [-oo, floor(yu/xl)]  else z <- [ceil((yu-1)/(xl-1)), +oo]
        if xu > -1 then z <- [ceil((yl+1)/(xu+1)), +oo] else z <- [-oo, floor(yl/xu)]
        return z

      tnum+([xl,xu],[zl,zu]) =
        [ if xl > 0 then min{xl.zl, xl.zu} else min{((xl-1).zl)+1, ((xl-1).zu)+1},
          if xu < 0 then max{xu.zl, xu.zu} else max{((xu+1).zl)-1, ((xu+1).zu)-1} ]

      [[x = tdiv+(y,z)]]d = d(z) <- tden+(d(x),d(y)) ; d(y) <- tnum+(d(x),d(z))
                          ; d(x) <- tdiv+(d(y),d(z)) ; return d

      [[x = tdiv(y,z)]] = [[x = tdiv+(y,z)]] JOIN (zneg_xz o [[x = tdiv+(y,z)]] o zneg_xz)

    "It is also proven to the best propagator [21]."

    The proof follows exactly the shape of claim 20.  For [z >= 1] the
    numerators [y] with [trunc(y/z) = x] form the *window*

      [ tlo(x,z), thi(x,z) ]  with  tlo(x,z) = if x > 0 then x.z else (x-1).z+1
                                    thi(x,z) = if x < 0 then x.z else (x+1).z-1

    and consecutive windows abut ([thi(x,z) + 1 = tlo(x+1,z)]), so the union
    over [x] in [X] is again an interval -- this is what makes [tden+] exact and
    the propagator the best one. *)

From Stdlib Require Import ZArith List Lia Classical Description.
Import ListNotations.
From Paper Require Import claim1 claim2 claim3 claim4 claim6 claim8 claim9
                          claim10 claim11 claim12 claim15 claim16 claim19 claim20
                          claim17.

Open Scope Z_scope.

(** ** The truncated window, over Z *)

Definition tloz (a c : Z) : Z := if 0 <? a then a * c else (a - 1) * c + 1.
Definition thiz (a c : Z) : Z := if a <? 0 then a * c else (a + 1) * c - 1.

Lemma Zquot_pos_den : forall b c, 0 < c ->
  Z.quot b c = if 0 <=? b then b / c else - ((- b) / c).
Proof.
  intros b c Hc. destruct (Z.leb_spec 0 b) as [H | H].
  - apply Z.quot_div_nonneg; lia.
  - apply Zquot_neg_num; lia.
Qed.

Lemma Zquot_ge : forall u b c, 0 < c -> tloz u c <= b -> u <= Z.quot b c.
Proof.
  intros u b c Hc H. unfold tloz in H.
  destruct (Z.ltb_spec 0 u) as [Hu | Hu].
  - apply Z.quot_le_lower_bound; [ lia | nia ].
  - destruct (Z.le_gt_cases 0 b) as [Hb | Hb].
    + assert (Hq : 0 <= Z.quot b c).
      { rewrite (Z.quot_div_nonneg b c) by lia. apply Z.div_pos; lia. }
      lia.
    + rewrite (Zquot_neg_num b c) by lia.
      assert (Hd : (- b) / c < - u + 1)
        by (apply Z.div_lt_upper_bound; [ lia | nia ]).
      lia.
Qed.

Lemma Zquot_le : forall v b c, 0 < c -> b <= thiz v c -> Z.quot b c <= v.
Proof.
  intros v b c Hc H. unfold thiz in H.
  destruct (Z.ltb_spec v 0) as [Hv | Hv].
  - rewrite (Zquot_neg_num b c) by nia.
    assert (Hd : - v <= (- b) / c) by (apply Z.div_le_lower_bound; [ lia | nia ]).
    lia.
  - destruct (Z.le_gt_cases 0 b) as [Hb | Hb].
    + rewrite (Z.quot_div_nonneg b c) by lia.
      apply Z.lt_succ_r. apply Z.div_lt_upper_bound; [ lia | nia ].
    + assert (Hq : Z.quot b c <= 0).
      { rewrite (Zquot_neg_num b c) by lia.
        assert (0 <= (- b) / c) by (apply Z.div_pos; lia). lia. }
      lia.
Qed.

Lemma Zquot_tlo : forall b c, 0 < c -> tloz (Z.quot b c) c <= b.
Proof.
  intros b c Hc. unfold tloz.
  destruct (Z.le_gt_cases 0 b) as [Hb | Hb].
  - rewrite (Z.quot_div_nonneg b c) by lia.
    assert (Hpos : 0 <= b / c) by (apply Z.div_pos; lia).
    assert (Hle : c * (b / c) <= b) by (apply Z.mul_div_le; lia).
    destruct (Z.ltb_spec 0 (b / c)) as [H | H]; nia.
  - rewrite (Zquot_neg_num b c) by lia.
    assert (Hpos : 0 <= (- b) / c) by (apply Z.div_pos; lia).
    assert (Hlt : - b < c * ((- b) / c + 1)) by (apply Z.mul_succ_div_gt; lia).
    destruct (Z.ltb_spec 0 (- ((- b) / c))) as [H | H]; nia.
Qed.

Lemma Zquot_thi : forall b c, 0 < c -> b <= thiz (Z.quot b c) c.
Proof.
  intros b c Hc. unfold thiz.
  destruct (Z.le_gt_cases 0 b) as [Hb | Hb].
  - rewrite (Z.quot_div_nonneg b c) by lia.
    assert (Hpos : 0 <= b / c) by (apply Z.div_pos; lia).
    assert (Hlt : b < c * (b / c + 1)) by (apply Z.mul_succ_div_gt; lia).
    destruct (Z.ltb_spec (b / c) 0) as [H | H]; nia.
  - rewrite (Zquot_neg_num b c) by lia.
    assert (Hpos : 0 <= (- b) / c) by (apply Z.div_pos; lia).
    assert (Hle : c * ((- b) / c) <= - b) by (apply Z.mul_div_le; lia).
    destruct (Z.ltb_spec (- ((- b) / c)) 0) as [H | H]; nia.
Qed.

Lemma tloz_mono : forall a a' c, 0 < c -> a <= a' -> tloz a c <= tloz a' c.
Proof.
  intros a a' c Hc H. unfold tloz.
  destruct (Z.ltb_spec 0 a) as [H1 | H1]; destruct (Z.ltb_spec 0 a') as [H2 | H2]; nia.
Qed.

Lemma thiz_mono : forall a a' c, 0 < c -> a <= a' -> thiz a c <= thiz a' c.
Proof.
  intros a a' c Hc H. unfold thiz.
  destruct (Z.ltb_spec a 0) as [H1 | H1]; destruct (Z.ltb_spec a' 0) as [H2 | H2]; nia.
Qed.

Lemma tloz_le_thiz : forall a c, 0 < c -> tloz a c <= thiz a c.
Proof.
  intros a c Hc. unfold tloz, thiz.
  destruct (Z.ltb_spec 0 a) as [H1 | H1]; destruct (Z.ltb_spec a 0) as [H2 | H2]; nia.
Qed.

(** ** The truncated window, over Zinf *)

Definition ztlo (xl z : Zinf) : Zinf :=
  if zgt0 xl then zmul xl z else zadd (zmul (zsub xl (Fin 1)) z) (Fin 1).
Definition zthi (xu z : Zinf) : Zinf :=
  if zisneg xu then zmul xu z else zsub (zmul (zadd xu (Fin 1)) z) (Fin 1).

Lemma ztlo_spec : forall x c, 0 < c ->
  ztlo x (Fin c) =
  match x with NegInf => NegInf | Fin u => Fin (tloz u c) | PosInf => PosInf end.
Proof.
  intros [ | u | ] c Hc; unfold ztlo, tloz; cbn [zgt0 zsub].
  - rewrite (zmul_pos_den NegInf c) by lia. reflexivity.
  - destruct (Z.ltb_spec 0 u) as [H | H].
    + rewrite (zmul_pos_den (Fin u) c) by lia. reflexivity.
    + rewrite (zmul_pos_den (Fin (u - 1)) c) by lia. reflexivity.
  - rewrite (zmul_pos_den PosInf c) by lia. reflexivity.
Qed.

Lemma zthi_spec : forall x c, 0 < c ->
  zthi x (Fin c) =
  match x with NegInf => NegInf | Fin v => Fin (thiz v c) | PosInf => PosInf end.
Proof.
  intros [ | v | ] c Hc; unfold zthi, thiz; cbn [zisneg zadd].
  - rewrite (zmul_pos_den NegInf c) by lia. reflexivity.
  - destruct (Z.ltb_spec v 0) as [H | H].
    + rewrite (zmul_pos_den (Fin v) c) by lia. reflexivity.
    + rewrite (zmul_pos_den (Fin (v + 1)) c) by lia. reflexivity.
  - rewrite (zmul_pos_den PosInf c) by lia. reflexivity.
Qed.

Lemma ztlo_mono : forall x x' c, 0 < c -> zle x x' -> zle (ztlo x (Fin c)) (ztlo x' (Fin c)).
Proof.
  intros x x' c Hc H. rewrite !ztlo_spec by lia.
  destruct x as [ | u | ]; destruct x' as [ | u' | ]; simpl in H |- *; try tauto.
  apply tloz_mono; lia.
Qed.

Lemma zthi_mono : forall x x' c, 0 < c -> zle x x' -> zle (zthi x (Fin c)) (zthi x' (Fin c)).
Proof.
  intros x x' c Hc H. rewrite !zthi_spec by lia.
  destruct x as [ | v | ]; destruct x' as [ | v' | ]; simpl in H |- *; try tauto.
  apply thiz_mono; lia.
Qed.

(** ** Truncated division over Zinf *)

Definition ztdiv (x y : Zinf) : Zinf := if zisneg x then zcdiv x y else zfdiv x y.

Lemma ztdiv_pos_den : forall x c, 0 < c ->
  ztdiv x (Fin c) =
  match x with NegInf => NegInf | Fin a => Fin (Z.quot a c) | PosInf => PosInf end.
Proof.
  intros [ | a | ] c Hc; unfold ztdiv; cbn [zisneg].
  - unfold zcdiv. cbn [zneg]. rewrite (zfdiv_pos_den PosInf c) by lia. reflexivity.
  - destruct (Z.ltb_spec a 0) as [H | H].
    + unfold zcdiv. cbn [zneg]. rewrite (zfdiv_pos_den (Fin (- a)) c) by lia.
      cbn [zneg]. f_equal. rewrite (Zquot_neg_num a c) by lia. reflexivity.
    + rewrite (zfdiv_pos_den (Fin a) c) by lia. f_equal.
      symmetry. apply Z.quot_div_nonneg; lia.
  - rewrite (zfdiv_pos_den PosInf c) by lia. reflexivity.
Qed.

Lemma ztdiv_posinf_den : forall x, ztdiv x PosInf = Fin 0.
Proof.
  intros [ | a | ]; unfold ztdiv, zcdiv; cbn [zisneg zneg zfdiv]; try reflexivity.
  destruct (Z.ltb_spec a 0) as [H | H]; cbn [zneg zfdiv zisneg].
  - destruct (Z.ltb_spec (- a) 0) as [H2 | H2]; cbn [zneg]; [ lia | reflexivity ].
  - destruct (Z.ltb_spec a 0) as [H2 | H2]; cbn [zneg]; [ lia | reflexivity ].
Qed.

Lemma ztdiv_mono_num : forall x x' y,
  zle x x' -> zle (Fin 1) y -> zle (ztdiv x y) (ztdiv x' y).
Proof.
  intros x x' y Hxx Hy. destruct y as [ | c | ]; simpl in Hy; try tauto.
  - rewrite !(ztdiv_pos_den _ c) by lia.
    destruct x as [ | a | ]; destruct x' as [ | b | ]; simpl in Hxx |- *; try tauto.
    apply Z.quot_le_mono; lia.
  - rewrite !ztdiv_posinf_den. simpl. lia.
Qed.

Lemma Zquot_den_mono_nonneg : forall a p q, 0 < p -> p <= q -> 0 <= a ->
  Z.quot a q <= Z.quot a p.
Proof. intros a p q Hp Hpq Ha. apply Z.quot_le_compat_l; lia. Qed.

Lemma Zquot_den_mono_neg : forall a p q, 0 < p -> p <= q -> a < 0 ->
  Z.quot a p <= Z.quot a q.
Proof.
  intros a p q Hp Hpq Ha.
  rewrite (Zquot_neg_num a p) by lia. rewrite (Zquot_neg_num a q) by lia.
  assert (H : (- a) / q <= (- a) / p) by (apply Z.div_le_compat_l; lia).
  lia.
Qed.

Lemma ztdiv_den_lo : forall x zl zu c,
  zle (Fin 1) zl -> zle zl (Fin c) -> zle (Fin c) zu ->
  zle (zmin (ztdiv x zl) (ztdiv x zu)) (ztdiv x (Fin c)).
Proof.
  intros x zl zu c H1 H2 H3.
  destruct zl as [ | p | ]; simpl in H1, H2; try tauto.
  rewrite (ztdiv_pos_den x p) by lia. rewrite (ztdiv_pos_den x c) by lia.
  destruct x as [ | a | ].
  - exact I.
  - destruct zu as [ | r | ]; simpl in H3; try tauto.
    + rewrite (ztdiv_pos_den (Fin a) r) by lia. simpl.
      destruct (Z.le_gt_cases 0 a) as [Ha | Ha].
      * apply Z.le_trans with (Z.quot a r);
          [ apply Z.le_min_r | apply Zquot_den_mono_nonneg; lia ].
      * apply Z.le_trans with (Z.quot a p);
          [ apply Z.le_min_l | apply Zquot_den_mono_neg; lia ].
    + rewrite ztdiv_posinf_den. simpl.
      destruct (Z.le_gt_cases 0 a) as [Ha | Ha].
      * apply Z.le_trans with 0; [ apply Z.le_min_r | ].
        rewrite (Z.quot_div_nonneg a c) by lia. apply Z.div_pos; lia.
      * apply Z.le_trans with (Z.quot a p);
          [ apply Z.le_min_l | apply Zquot_den_mono_neg; lia ].
  - apply zle_PosInf.
Qed.

Lemma ztdiv_den_hi : forall x zl zu c,
  zle (Fin 1) zl -> zle zl (Fin c) -> zle (Fin c) zu ->
  zle (ztdiv x (Fin c)) (zmax (ztdiv x zl) (ztdiv x zu)).
Proof.
  intros x zl zu c H1 H2 H3.
  destruct zl as [ | p | ]; simpl in H1, H2; try tauto.
  rewrite (ztdiv_pos_den x p) by lia. rewrite (ztdiv_pos_den x c) by lia.
  destruct x as [ | a | ].
  - apply zle_NegInf.
  - destruct zu as [ | r | ]; simpl in H3; try tauto.
    + rewrite (ztdiv_pos_den (Fin a) r) by lia. simpl.
      destruct (Z.le_gt_cases 0 a) as [Ha | Ha].
      * apply Z.le_trans with (Z.quot a p);
          [ apply Zquot_den_mono_nonneg; lia | apply Z.le_max_l ].
      * apply Z.le_trans with (Z.quot a r);
          [ apply Zquot_den_mono_neg; lia | apply Z.le_max_r ].
    + rewrite ztdiv_posinf_den. simpl.
      destruct (Z.le_gt_cases 0 a) as [Ha | Ha].
      * apply Z.le_trans with (Z.quot a p); [ | apply Z.le_max_l ].
        rewrite (Z.quot_div_nonneg a p) by lia. rewrite (Z.quot_div_nonneg a c) by lia.
        apply Z.div_le_compat_l; lia.
      * apply Z.le_trans with 0; [ | apply Z.le_max_r ].
        rewrite (Zquot_neg_num a c) by lia.
        assert (0 <= (- a) / c) by (apply Z.div_pos; lia). lia.
  - exact I.
Qed.

(** ** The simplified truncated-division propagator *)

Definition tdivp (Y Zi : Itv) : Itv :=
  mkI (zmin4 (ztdiv (ilo Y) (ilo Zi)) (ztdiv (ilo Y) (ihi Zi))
             (ztdiv (ihi Y) (ilo Zi)) (ztdiv (ihi Y) (ihi Zi)))
      (zmax4 (ztdiv (ilo Y) (ilo Zi)) (ztdiv (ilo Y) (ihi Zi))
             (ztdiv (ihi Y) (ilo Zi)) (ztdiv (ihi Y) (ihi Zi))).

Definition tdenp1 (X Y : Itv) : Itv :=
  if zgt0 (ilo X) then mkI NegInf (zfdiv (ihi Y) (ilo X))
  else mkI (zcdiv (zsub (ihi Y) (Fin 1)) (zsub (ilo X) (Fin 1))) PosInf.

Definition tdenp2 (X Y : Itv) : Itv :=
  if zgtm1 (ihi X)
  then mkI (zcdiv (zadd (ilo Y) (Fin 1)) (zadd (ihi X) (Fin 1))) PosInf
  else mkI NegInf (zfdiv (ilo Y) (ihi X)).

Definition tdenp (X Y : Itv) : Itv :=
  imeet (imeet (mkI (Fin 1) PosInf) (tdenp1 X Y)) (tdenp2 X Y).

Definition tnump (X Zi : Itv) : Itv :=
  mkI (zmin (ztlo (ilo X) (ilo Zi)) (ztlo (ilo X) (ihi Zi)))
      (zmax (zthi (ihi X) (ilo Zi)) (zthi (ihi X) (ihi Zi))).

Definition ptdivp (d : IDom3) : IDom3 :=
  upd d  Vz (tdenp (d  Vx) (d  Vy)) (fun d1 =>
  upd d1 Vy (tnump (d1 Vx) (d1 Vz)) (fun d2 =>
  upd d2 Vx (tdivp (d2 Vy) (d2 Vz)) (fun d3 => d3))).

Definition ptdivs : IDom3 -> IDom3 :=
  pjoin2 ptdivp (fun d => znegxz (ptdivp (znegxz d))).

(** ** The window *)

Definition twin (X : Itv) (c : Z) : Itv :=
  mkI (ztlo (ilo X) (Fin c)) (zthi (ihi X) (Fin c)).

Lemma twin_to_X : forall X c b, 1 <= c -> gammai (twin X c) b -> gammai X (Z.quot b c).
Proof.
  intros X c b Hc [H1 H2]. unfold twin in H1, H2; simpl in H1, H2.
  rewrite ztlo_spec in H1 by lia. rewrite zthi_spec in H2 by lia.
  split.
  - destruct (ilo X) as [ | u | ]; [ exact I | | exact H1 ].
    simpl in H1 |- *. apply Zquot_ge; [ lia | exact H1 ].
  - destruct (ihi X) as [ | v | ]; [ exact H2 | | exact I ].
    simpl in H2 |- *. apply Zquot_le; [ lia | exact H2 ].
Qed.

Lemma twin_from_X : forall X a b c,
  gammai X a -> 1 <= c -> a = Z.quot b c -> gammai (twin X c) b.
Proof.
  intros X a b c [H1 H2] Hc Heq. subst a. split.
  - apply (zle_trans _ (ztlo (Fin (Z.quot b c)) (Fin c))).
    + apply ztlo_mono; [ lia | exact H1 ].
    + rewrite ztlo_spec by lia. simpl. apply Zquot_tlo; lia.
  - apply (zle_trans _ (zthi (Fin (Z.quot b c)) (Fin c))).
    + rewrite zthi_spec by lia. simpl. apply Zquot_thi; lia.
    + apply zthi_mono; [ lia | exact H2 ].
Qed.

Lemma twin_nibot : forall X c, ~ ibot X -> 1 <= c -> ~ ibot (twin X c).
Proof.
  intros X c HX Hc. apply nibot_iff in HX. destruct HX as [H1 [H2 H3]].
  apply nibot_iff. unfold twin; simpl.
  rewrite ztlo_spec by lia. rewrite zthi_spec by lia.
  split; [ | split ].
  - destruct (ilo X) as [ | u | ]; destruct (ihi X) as [ | v | ];
      simpl in H1 |- *; try exact I; try tauto; try congruence.
    apply Z.le_trans with (thiz u c); [ apply tloz_le_thiz; lia | apply thiz_mono; lia ].
  - destruct (ilo X); [ discriminate | discriminate | congruence ].
  - destruct (ihi X); [ congruence | discriminate | discriminate ].
Qed.

(** ** Exactness of [tden+] *)

Definition tden_cond (X Y : Itv) (c : Z) : Prop :=
  zle (ztlo (ilo X) (Fin c)) (ihi Y) /\ zle (ilo Y) (zthi (ihi X) (Fin c)).

Lemma tdenp1_iff : forall X Y c, 1 <= c -> ~ ibot X -> ~ ibot Y ->
  (gammai (tdenp1 X Y) c <-> zle (ztlo (ilo X) (Fin c)) (ihi Y)).
Proof.
  intros X Y c Hc HX HY.
  apply nibot_iff in HX; destruct HX as [_ [HXl _]].
  apply nibot_iff in HY; destruct HY as [_ [_ HYu]].
  rewrite (ztlo_spec (ilo X) c) by lia.
  unfold tdenp1.
  destruct (ilo X) as [ | u | ]; [ | | congruence ]; cbn [zgt0 zsub].
  - (* xl = -oo: both sides hold *)
    split; intros _; [ exact I | ]. split; [ | exact I ].
    destruct (ihi Y) as [ | w | ] eqn:EY; [ congruence | | ].
    + cbn [zsub]. unfold zcdiv. cbn [zneg zfdiv].
      destruct (Z.ltb_spec 0 (- (w - 1))) as [H | H]; cbn [zneg]; simpl; lia.
    + cbn [zsub]. unfold zcdiv. cbn [zneg zfdiv]. simpl. lia.
  - destruct (Z.ltb_spec 0 u) as [Hu | Hu].
    + (* xl > 0 *)
      unfold tloz. destruct (Z.ltb_spec 0 u) as [_ | H]; [ | lia ].
      destruct (ihi Y) as [ | w | ] eqn:EY; [ congruence | | ].
      * rewrite (zfdiv_pos_den (Fin w) u) by lia.
        split.
        -- intros [_ H2]. simpl in H2 |- *. apply Zdiv_le_lower_iff in H2; lia.
        -- intros H. simpl in H. split; [ exact I | simpl ].
           apply Zdiv_le_lower_iff; lia.
      * rewrite (zfdiv_pos_den PosInf u) by lia.
        split; intros _; [ exact I | split; exact I ].
    + (* xl <= 0 *)
      unfold tloz. destruct (Z.ltb_spec 0 u) as [H | _]; [ lia | ].
      destruct (ihi Y) as [ | w | ] eqn:EY; [ congruence | | ].
      * cbn [zsub]. rewrite zcdiv_fin. unfold cdivZ.
        rewrite (Zdiv_opp_l (w - 1) (u - 1)) by lia.
        split.
        -- intros [H1 _]. simpl in H1 |- *.
           assert (H : - c <= (w - 1) / (- (u - 1))) by lia.
           apply Zdiv_le_lower_iff in H; lia.
        -- intros H. simpl in H. split; [ | exact I ]. simpl.
           assert (H2 : - c <= (w - 1) / (- (u - 1)))
             by (apply Zdiv_le_lower_iff; lia).
           lia.
      * cbn [zsub]. split; intros _; [ exact I | ].
        split; [ | exact I ]. unfold zcdiv. cbn [zneg zfdiv].
        destruct (Z.ltb_spec 0 (u - 1)) as [H | H]; [ lia | cbn [zneg]; exact I ].
Qed.

Lemma tdenp2_iff : forall X Y c, 1 <= c -> ~ ibot X -> ~ ibot Y ->
  (gammai (tdenp2 X Y) c <-> zle (ilo Y) (zthi (ihi X) (Fin c))).
Proof.
  intros X Y c Hc HX HY.
  apply nibot_iff in HX; destruct HX as [_ [_ HXu]].
  apply nibot_iff in HY; destruct HY as [_ [HYl _]].
  rewrite (zthi_spec (ihi X) c) by lia.
  unfold tdenp2.
  destruct (ihi X) as [ | v | ]; [ congruence | | ]; cbn [zgtm1 zadd].
  - destruct (Z.ltb_spec (-1) v) as [Hv | Hv].
    + (* xu >= 0 *)
      unfold thiz. destruct (Z.ltb_spec v 0) as [H | _]; [ lia | ].
      destruct (ilo Y) as [ | q | ]; [ | | congruence ].
      * cbn [zadd]. split; intros _; [ exact I | ].
        split; [ | exact I ]. unfold zcdiv. cbn [zneg zfdiv].
        destruct (Z.ltb_spec 0 (v + 1)) as [H | H]; [ cbn [zneg]; exact I | lia ].
      * cbn [zadd]. rewrite zcdiv_fin. unfold cdivZ.
        split.
        -- intros [H1 _]. simpl in H1 |- *.
           assert (H : - c <= (- (q + 1)) / (v + 1)) by lia.
           apply Zdiv_le_lower_iff in H; lia.
        -- intros H. simpl in H. split; [ | exact I ]. simpl.
           assert (H2 : - c <= (- (q + 1)) / (v + 1))
             by (apply Zdiv_le_lower_iff; lia).
           lia.
    + (* xu <= -1 *)
      unfold thiz. destruct (Z.ltb_spec v 0) as [_ | H]; [ | lia ].
      destruct (ilo Y) as [ | q | ]; [ | | congruence ].
      * split; intros _; [ exact I | ].
        split; [ exact I | ]. unfold zfdiv.
        destruct (Z.ltb_spec 0 v) as [H | H]; [ lia | cbn [zneg]; exact I ].
      * replace (zfdiv (Fin q) (Fin v)) with (Fin (q / v)) by reflexivity.
        replace (q / v) with ((- q) / (- v))
          by (rewrite Z.div_opp_opp; [ reflexivity | lia ]).
        split.
        -- intros [_ H2]. simpl in H2 |- *. apply Zdiv_le_lower_iff in H2; lia.
        -- intros H. simpl in H. split; [ exact I | simpl ].
           apply Zdiv_le_lower_iff; lia.
  - (* xu = +oo: both sides hold *)
    split.
    + intros _. apply zle_PosInf.
    + intros _. split; [ | exact I ].
      destruct (ilo Y) as [ | q | ]; [ | | congruence ].
      * cbn [zadd]. unfold zcdiv. cbn [zneg zfdiv]. simpl. lia.
      * cbn [zadd]. unfold zcdiv. cbn [zneg zfdiv zisneg].
        destruct (Z.ltb_spec (- (q + 1)) 0) as [H | H]; cbn [zneg]; simpl; lia.
Qed.

Lemma tdenp_iff : forall X Y c, ~ ibot X -> ~ ibot Y ->
  (gammai (tdenp X Y) c <-> (1 <= c /\ tden_cond X Y c)).
Proof.
  intros X Y c HX HY. unfold tdenp, tden_cond. split.
  - intros H.
    destruct (proj1 (imeet_charac _ _ _) H) as [H12 H2].
    destruct (proj1 (imeet_charac _ _ _) H12) as [H0 H1].
    assert (Hc : 1 <= c) by (destruct H0 as [Hc _]; exact Hc).
    split; [ exact Hc | split ].
    + apply (proj1 (tdenp1_iff X Y c Hc HX HY) H1).
    + apply (proj1 (tdenp2_iff X Y c Hc HX HY) H2).
  - intros [Hc [Hc1 Hc2]].
    apply imeet_charac; split; [ apply imeet_charac; split | ].
    + split; [ exact Hc | exact I ].
    + apply (proj2 (tdenp1_iff X Y c Hc HX HY) Hc1).
    + apply (proj2 (tdenp2_iff X Y c Hc HX HY) Hc2).
Qed.

Lemma tdenp_ge1 : forall X Y, zle (Fin 1) (ilo (tdenp X Y)).
Proof.
  intros X Y. unfold tdenp.
  apply (zle_trans _ (zmax (Fin 1) (ilo (tdenp1 X Y)))); apply zmax_l.
Qed.

Lemma feasible_window_t : forall X Y c,
  ~ ibot X -> ~ ibot Y -> 1 <= c -> tden_cond X Y c ->
  ~ ibot (imeet Y (twin X c)).
Proof.
  intros X Y c HX HY Hc [Hf1 Hf2].
  assert (HB := twin_nibot X c HX Hc).
  apply nibot_iff in HB. destruct HB as [HB1 [HB2 HB3]].
  assert (HY' := HY). apply nibot_iff in HY'. destruct HY' as [HY1 [HY2 HY3]].
  apply nibot_iff. unfold imeet; simpl. split; [ | split ].
  - apply zmax_lub; apply zmin_glb; assumption.
  - apply zmax_notPosInf; assumption.
  - apply zmin_notNegInf; assumption.
Qed.

(** ** Soundness *)

Lemma zadd_zmin : forall A B k, zmin (zadd A (Fin k)) (zadd B (Fin k)) = zadd (zmin A B) (Fin k).
Proof.
  intros [ | a | ] [ | b | ] k; simpl; try reflexivity.
  f_equal. lia.
Qed.

Lemma ztlo_den_lo : forall x zl zu c, zle zl (Fin c) -> zle (Fin c) zu ->
  zle (zmin (ztlo x zl) (ztlo x zu)) (ztlo x (Fin c)).
Proof.
  intros x zl zu c H2 H3. unfold ztlo. destruct (zgt0 x).
  - apply zmul_between_r; assumption.
  - rewrite zadd_zmin. apply zadd_mono_l. apply zmul_between_r; assumption.
Qed.

Lemma zthi_den_hi : forall x zl zu c, zle zl (Fin c) -> zle (Fin c) zu ->
  zle (zthi x (Fin c)) (zmax (zthi x zl) (zthi x zu)).
Proof.
  intros x zl zu c H2 H3. unfold zthi. destruct (zisneg x).
  - apply zmul_between_r'; assumption.
  - apply (zle_trans _ (zsub (zmax (zmul (zadd x (Fin 1)) zl)
                                   (zmul (zadd x (Fin 1)) zu)) (Fin 1))).
    + apply zsub_mono_l. apply zmul_between_r'; assumption.
    + apply zsub_zmax_le.
Qed.

Lemma gammai_tnump : forall X Zi a b c,
  gammai X a -> gammai Zi c -> zle (Fin 1) (ilo Zi) -> a = Z.quot b c ->
  gammai (tnump X Zi) b.
Proof.
  intros X Zi a b c HX [Hc1 Hc2] HZ Heq.
  assert (Hcz : 1 <= c) by (assert (H := zle_trans _ _ _ HZ Hc1); exact H).
  destruct (twin_from_X X a b c HX Hcz Heq) as [Hw1 Hw2].
  split.
  - eapply zle_trans; [ apply ztlo_den_lo; eassumption | exact Hw1 ].
  - eapply zle_trans; [ exact Hw2 | apply zthi_den_hi; eassumption ].
Qed.

Lemma gammai_tdivp : forall Y Zi b c,
  gammai Y b -> gammai Zi c -> zle (Fin 1) (ilo Zi) ->
  gammai (tdivp Y Zi) (Z.quot b c).
Proof.
  intros Y Zi b c [Hb1 Hb2] [Hc1 Hc2] HZ.
  assert (Hc : zle (Fin 1) (Fin c)) by (eapply zle_trans; [ exact HZ | exact Hc1 ]).
  assert (Hcz : 1 <= c) by (exact Hc).
  assert (Heq : ztdiv (Fin b) (Fin c) = Fin (Z.quot b c))
    by (rewrite (ztdiv_pos_den (Fin b) c) by lia; reflexivity).
  split.
  - rewrite <- Heq.
    apply (zle_trans _ (ztdiv (ilo Y) (Fin c))).
    + apply (zle_trans _ (zmin (ztdiv (ilo Y) (ilo Zi)) (ztdiv (ilo Y) (ihi Zi)))).
      * apply zmin_l.
      * apply (ztdiv_den_lo (ilo Y) (ilo Zi) (ihi Zi) c HZ Hc1 Hc2).
    + apply (ztdiv_mono_num (ilo Y) (Fin b) (Fin c) Hb1 Hc).
  - rewrite <- Heq.
    apply (zle_trans _ (ztdiv (ihi Y) (Fin c))).
    + apply (ztdiv_mono_num (Fin b) (ihi Y) (Fin c) Hb2 Hc).
    + apply (zle_trans _ (zmax (ztdiv (ihi Y) (ilo Zi)) (ztdiv (ihi Y) (ihi Zi)))).
      * apply (ztdiv_den_hi (ihi Y) (ilo Zi) (ihi Zi) c HZ Hc1 Hc2).
      * apply zmax_r.
Qed.

Lemma gammai_tdenp : forall X Y a b c,
  gammai X a -> gammai Y b -> 1 <= c -> a = Z.quot b c ->
  gammai (tdenp X Y) c.
Proof.
  intros X Y a b c HX HY Hc Heq.
  destruct (twin_from_X X a b c HX Hc Heq) as [Hw1 Hw2].
  destruct HY as [Hy1 Hy2].
  unfold tdenp. apply imeet_charac; split; [ apply imeet_charac; split | ].
  - split; [ exact Hc | exact I ].
  - apply (proj2 (tdenp1_iff X Y c Hc
      (fun Hb => gammai_ibot X Hb a HX) (fun Hb => gammai_ibot Y Hb b (conj Hy1 Hy2)))).
    eapply zle_trans; [ exact Hw1 | exact Hy2 ].
  - apply (proj2 (tdenp2_iff X Y c Hc
      (fun Hb => gammai_ibot X Hb a HX) (fun Hb => gammai_ibot Y Hb b (conj Hy1 Hy2)))).
    eapply zle_trans; [ exact Hy1 | exact Hw2 ].
Qed.

Definition Rtdivp (asn : Asn Var3) : Prop :=
  1 <= asn Vz /\ asn Vx = Z.quot (asn Vy) (asn Vz).

Lemma ptdivp_sound_at : forall d asn,
  gammaIc d asn -> Rtdivp asn -> gammaIc (ptdivp d) asn.
Proof.
  intros d asn Hd [Hz Hdiv]. unfold ptdivp.
  apply upd_sound'.
  - exact Hd.
  - eapply gammai_tdenp; [ apply Hd | apply Hd | exact Hz | exact Hdiv ].
  - set (Z1 := imeet (d Vz) (tdenp (d Vx) (d Vy))).
    set (d1 := setv d Vz Z1).
    assert (HZ1 : zle (Fin 1) (ilo Z1)) by (apply imeet_ge1, tdenp_ge1).
    assert (Hd1 : gammaIc d1 asn).
    { apply gammaIc_setv; [ exact Hd | ].
      apply imeet_charac. split; [ apply Hd | ].
      eapply gammai_tdenp; [ apply Hd | apply Hd | exact Hz | exact Hdiv ]. }
    assert (E1x : d1 Vx = d Vx) by (unfold d1; apply setv_zx).
    assert (E1z : d1 Vz = Z1) by (unfold d1; apply setv_zz).
    apply upd_sound'.
    + exact Hd1.
    + rewrite E1x, E1z.
      eapply gammai_tnump; [ apply Hd | | exact HZ1 | exact Hdiv ].
      rewrite <- E1z. apply Hd1.
    + set (Y1 := imeet (d1 Vy) (tnump (d1 Vx) (d1 Vz))).
      set (d2 := setv d1 Vy Y1).
      assert (Hd2 : gammaIc d2 asn).
      { apply gammaIc_setv; [ exact Hd1 | ].
        apply imeet_charac. split; [ apply Hd1 | ].
        rewrite E1x, E1z.
        eapply gammai_tnump; [ apply Hd | | exact HZ1 | exact Hdiv ].
        rewrite <- E1z. apply Hd1. }
      assert (E2z : d2 Vz = Z1) by (unfold d2; rewrite setv_yz; exact E1z).
      apply upd_sound'.
      * exact Hd2.
      * rewrite Hdiv. apply gammai_tdivp;
          [ apply Hd2 | apply Hd2 | rewrite E2z; exact HZ1 ].
      * apply gammaIc_setv; [ exact Hd2 | ].
        apply imeet_charac. split; [ apply Hd2 | ].
        rewrite Hdiv. apply gammai_tdivp;
          [ apply Hd2 | apply Hd2 | rewrite E2z; exact HZ1 ].
Qed.

Lemma ptdivs_sound_at : forall d asn,
  gammaIc d asn -> rel ctdiv asn -> gammaIc (ptdivs d) asn.
Proof.
  intros d asn Hd Hr. apply rel_ctdiv in Hr. destruct Hr as [Hz Hdiv].
  unfold ptdivs, pjoin2.
  destruct (Z.le_gt_cases 1 (asn Vz)) as [Hz1 | Hz1].
  - apply gammaIc_join_l. apply ptdivp_sound_at; [ exact Hd | split; assumption ].
  - apply gammaIc_join_r.
    apply (proj2 (gammaIc_znegxz_iff _ _)).
    apply ptdivp_sound_at.
    + apply gammaIc_znegxz_fwd. exact Hd.
    + split; simpl; [ lia | ].
      rewrite Hdiv. rewrite <- (Z.quot_opp_r (asn Vy) (asn Vz)) by lia.
      reflexivity.
Qed.

(** ** Choosing a concrete denominator *)

Lemma zsub_zmax_eq : forall A B k,
  zsub (zmax A B) (Fin k) = zmax (zsub A (Fin k)) (zsub B (Fin k)).
Proof. intros [ | a | ] [ | b | ] k; simpl; try reflexivity. f_equal; lia. Qed.

Lemma zadd1_le : forall A m, zle (zadd A (Fin 1)) (Fin m) <-> zle A (Fin (m - 1)).
Proof. intros [ | a | ] m; simpl; split; intros; try tauto; lia. Qed.

Lemma zle_zsub1 : forall A m, zle (Fin m) A <-> zle (Fin (m - 1)) (zsub A (Fin 1)).
Proof. intros [ | a | ] m; simpl; split; intros; try tauto; lia. Qed.

Lemma find_c_tlo : forall (xl : Zinf) (Zi : Itv) (m : Z),
  ~ ibot Zi -> zle (Fin 1) (ilo Zi) ->
  zle (zmin (ztlo xl (ilo Zi)) (ztlo xl (ihi Zi))) (Fin m) ->
  exists c, gammai Zi c /\ 1 <= c /\ zle (ztlo xl (Fin c)) (Fin m).
Proof.
  intros xl Zi m HZ H1 Hmin. unfold ztlo in *.
  destruct (zgt0 xl).
  - apply (find_c_lo xl Zi m HZ H1 Hmin).
  - rewrite zadd_zmin in Hmin. apply (proj1 (zadd1_le _ _)) in Hmin.
    destruct (find_c_lo (zsub xl (Fin 1)) Zi (m - 1) HZ H1 Hmin) as [c [Hc [Hc1 Hxc]]].
    exists c. split; [ exact Hc | split; [ exact Hc1 | ]].
    apply (proj2 (zadd1_le _ _)). exact Hxc.
Qed.

Lemma find_c_thi : forall (xu : Zinf) (Zi : Itv) (m : Z),
  ~ ibot Zi -> zle (Fin 1) (ilo Zi) ->
  zle (Fin m) (zmax (zthi xu (ilo Zi)) (zthi xu (ihi Zi))) ->
  exists c, gammai Zi c /\ 1 <= c /\ zle (Fin m) (zthi xu (Fin c)).
Proof.
  intros xu Zi m HZ H1 Hmax. unfold zthi in *.
  destruct (zisneg xu).
  - apply (proj1 (zle_zsub1 _ _)) in Hmax. rewrite zsub_zmax_eq in Hmax.
    destruct (find_c_hi xu Zi (m - 1) HZ H1 Hmax) as [c [Hc [Hc1 Hxc]]].
    exists c. split; [ exact Hc | split; [ exact Hc1 | ]].
    apply (proj2 (zle_zsub1 _ _)). exact Hxc.
  - destruct (find_c_hi (zadd xu (Fin 1)) Zi m HZ H1 Hmax) as [c [Hc [Hc1 Hxc]]].
    exists c. split; [ exact Hc | split; [ exact Hc1 | exact Hxc ]].
Qed.

Lemma find_c_tdiv_lo : forall (s : Zinf) (Zi : Itv) (m : Z),
  ~ ibot Zi -> zle (Fin 1) (ilo Zi) -> s <> PosInf ->
  zle (zmin (ztdiv s (ilo Zi)) (ztdiv s (ihi Zi))) (Fin m) ->
  exists c, gammai Zi c /\ 1 <= c /\ zle (ztdiv s (Fin c)) (Fin m).
Proof.
  intros s Zi m HZ H1 Hs Hmin.
  destruct (Zge1_lo Zi HZ H1) as [p [Ep [Hp Hpu]]].
  destruct (zmin_cases (ztdiv s (ilo Zi)) (ztdiv s (ihi Zi))) as [E | E];
    rewrite E in Hmin.
  - exists p. rewrite Ep in Hmin.
    split; [ split; [ rewrite Ep; apply zle_refl | exact Hpu ] | ].
    split; [ exact Hp | exact Hmin ].
  - destruct (ihi Zi) as [ | r | ] eqn:EU.
    + exfalso. apply nibot_iff in HZ. destruct HZ as [_ [_ H]]. congruence.
    + exists r. simpl in Hpu.
      split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; apply zle_refl ] | ].
      split; [ lia | exact Hmin ].
    + rewrite ztdiv_posinf_den in Hmin. simpl in Hmin.
      destruct s as [ | t | ]; [ | | congruence ].
      * exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
        split; [ exact Hp | rewrite (ztdiv_pos_den NegInf p) by lia; exact I ].
      * destruct (Z.le_gt_cases t 0) as [Ht | Ht].
        -- exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
           split; [ exact Hp | ].
           rewrite (ztdiv_pos_den (Fin t) p) by lia. simpl.
           destruct (Z.eq_dec t 0) as [E0 | E0].
           ++ subst t. rewrite Z.quot_0_l by lia. lia.
           ++ rewrite (Zquot_neg_num t p) by lia.
              assert (0 <= (- t) / p) by (apply Z.div_pos; lia). lia.
        -- exists (Z.max p (t + 1)).
           split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; exact I ] | ].
           split; [ lia | ].
           rewrite (ztdiv_pos_den (Fin t) (Z.max p (t + 1))) by lia. simpl.
           rewrite (Z.quot_div_nonneg t (Z.max p (t + 1))) by lia.
           rewrite Z.div_small by lia. lia.
Qed.

Lemma find_c_tdiv_hi : forall (s : Zinf) (Zi : Itv) (m : Z),
  ~ ibot Zi -> zle (Fin 1) (ilo Zi) -> s <> NegInf ->
  zle (Fin m) (zmax (ztdiv s (ilo Zi)) (ztdiv s (ihi Zi))) ->
  exists c, gammai Zi c /\ 1 <= c /\ zle (Fin m) (ztdiv s (Fin c)).
Proof.
  intros s Zi m HZ H1 Hs Hmax.
  destruct (Zge1_lo Zi HZ H1) as [p [Ep [Hp Hpu]]].
  destruct (zmax_cases (ztdiv s (ilo Zi)) (ztdiv s (ihi Zi))) as [E | E];
    rewrite E in Hmax.
  - exists p. rewrite Ep in Hmax.
    split; [ split; [ rewrite Ep; apply zle_refl | exact Hpu ] | ].
    split; [ exact Hp | exact Hmax ].
  - destruct (ihi Zi) as [ | r | ] eqn:EU.
    + exfalso. apply nibot_iff in HZ. destruct HZ as [_ [_ H]]. congruence.
    + exists r. simpl in Hpu.
      split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; apply zle_refl ] | ].
      split; [ lia | exact Hmax ].
    + rewrite ztdiv_posinf_den in Hmax. simpl in Hmax.
      destruct s as [ | t | ]; [ congruence | | ].
      * destruct (Z.le_gt_cases 0 t) as [Ht | Ht].
        -- exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
           split; [ exact Hp | ].
           rewrite (ztdiv_pos_den (Fin t) p) by lia. simpl.
           rewrite (Z.quot_div_nonneg t p) by lia.
           assert (0 <= t / p) by (apply Z.div_pos; lia). lia.
        -- exists (Z.max p (- t + 1)).
           split; [ split; [ rewrite Ep; simpl; lia | rewrite EU; exact I ] | ].
           split; [ lia | ].
           rewrite (ztdiv_pos_den (Fin t) (Z.max p (- t + 1))) by lia. simpl.
           rewrite (Zquot_neg_num t (Z.max p (- t + 1))) by lia.
           rewrite Z.div_small by lia. lia.
      * exists p. split; [ split; [ rewrite Ep; apply zle_refl | rewrite EU; exact I ] | ].
        split; [ exact Hp | rewrite (ztdiv_pos_den PosInf p) by lia; exact I ].
Qed.

(** ** The three intervals computed by [ptdivp] *)

Definition ptZ (d : IDom3) : Itv := imeet (d Vz) (tdenp (d Vx) (d Vy)).
Definition ptY (d : IDom3) : Itv := imeet (d Vy) (tnump (d Vx) (ptZ d)).
Definition ptX (d : IDom3) : Itv := imeet (d Vx) (tdivp (ptY d) (ptZ d)).

Lemma ptdivp_spec : forall d,
  isbotI (ptdivp d)
  \/ (~ ibot (ptX d) /\ ~ ibot (ptY d) /\ ~ ibot (ptZ d)
      /\ ptdivp d Vx = ptX d /\ ptdivp d Vy = ptY d /\ ptdivp d Vz = ptZ d).
Proof.
  intros d. unfold ptdivp, upd, ptX, ptY, ptZ.
  destruct (ibot_dec (imeet (d Vz) (tdenp (d Vx) (d Vy)))) as [HZ | HZ].
  { left. apply setv_isbotI. exact HZ. }
  cbn beta. autorewrite with setvdb.
  destruct (ibot_dec (imeet (d Vy)
      (tnump (d Vx) (imeet (d Vz) (tdenp (d Vx) (d Vy)))))) as [HY | HY].
  { left. apply setv_isbotI. exact HY. }
  cbn beta. autorewrite with setvdb.
  destruct (ibot_dec (imeet (d Vx)
      (tdivp (imeet (d Vy) (tnump (d Vx) (imeet (d Vz) (tdenp (d Vx) (d Vy)))))
             (imeet (d Vz) (tdenp (d Vx) (d Vy)))))) as [HX | HX].
  { left. apply setv_isbotI. exact HX. }
  cbn beta. autorewrite with setvdb.
  right. repeat split; assumption.
Qed.

Lemma ptZ_ge1 : forall d, zle (Fin 1) (ilo (ptZ d)).
Proof. intros d. apply imeet_ge1, tdenp_ge1. Qed.

Lemma pt_nibot0 : forall d, ~ ibot (ptX d) -> ~ ibot (ptY d) -> ~ ibot (ptZ d) ->
  ~ ibot (d Vx) /\ ~ ibot (d Vy) /\ ~ ibot (d Vz).
Proof.
  intros d HX HY HZ. split; [ | split ].
  - apply (imeet_nibot_l (d Vx) (tdivp (ptY d) (ptZ d))). exact HX.
  - apply (imeet_nibot_l (d Vy) (tnump (d Vx) (ptZ d))). exact HY.
  - apply (imeet_nibot_l (d Vz) (tdenp (d Vx) (d Vy))). exact HZ.
Qed.

Lemma ptdivp_sol_of_c : forall d c,
  ~ ibot (d Vx) -> ~ ibot (d Vy) -> gammai (ptZ d) c ->
  exists asn, gammaIc d asn /\ Rtdivp asn /\ asn Vz = c.
Proof.
  intros d c HX HY Hc.
  assert (Hz0 : gammai (d Vz) c) by (apply (imeet_l _ _ _ Hc)).
  assert (Hf : gammai (tdenp (d Vx) (d Vy)) c) by (apply (imeet_r _ _ _ Hc)).
  destruct (proj1 (tdenp_iff (d Vx) (d Vy) c HX HY) Hf) as [Hc1 Hfc].
  destruct (gammai_nonempty _ (feasible_window_t (d Vx) (d Vy) c HX HY Hc1 Hfc))
    as [b Hb].
  exists (asn3 (Z.quot b c) b c). split; [ | split ].
  - apply gammaIc_asn3.
    + apply twin_to_X; [ exact Hc1 | apply (imeet_r _ _ _ Hb) ].
    + apply (imeet_l _ _ _ Hb).
    + exact Hz0.
  - split; simpl; [ lia | reflexivity ].
  - reflexivity.
Qed.

(** ** Support of the six bounds *)

Lemma pt_lo_z : forall d m, ~ ibot (ptX d) -> ~ ibot (ptY d) -> ~ ibot (ptZ d) ->
  zle (ilo (ptZ d)) (Fin m) ->
  exists asn, gammaIc d asn /\ Rtdivp asn /\ asn Vz <= m.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pt_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  destruct (clamp_lo (ptZ d) m HZ1 Hm) as [c [Hc Hcm]].
  destruct (ptdivp_sol_of_c d c HX0 HY0 Hc) as [asn [H1 [H2 H3]]].
  exists asn. split; [ exact H1 | split; [ exact H2 | rewrite H3; exact Hcm ]].
Qed.

Lemma pt_hi_z : forall d m, ~ ibot (ptX d) -> ~ ibot (ptY d) -> ~ ibot (ptZ d) ->
  zle (Fin m) (ihi (ptZ d)) ->
  exists asn, gammaIc d asn /\ Rtdivp asn /\ m <= asn Vz.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pt_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  destruct (clamp_hi (ptZ d) m HZ1 Hm) as [c [Hc Hcm]].
  destruct (ptdivp_sol_of_c d c HX0 HY0 Hc) as [asn [H1 [H2 H3]]].
  exists asn. split; [ exact H1 | split; [ exact H2 | rewrite H3; exact Hcm ]].
Qed.

Lemma pt_lo_y : forall d m, ~ ibot (ptX d) -> ~ ibot (ptY d) -> ~ ibot (ptZ d) ->
  zle (ilo (ptY d)) (Fin m) ->
  exists asn, gammaIc d asn /\ Rtdivp asn /\ asn Vy <= m.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pt_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  assert (Hy : zle (ilo (d Vy)) (Fin m)) by (eapply zle_trans; [ apply zmax_l | exact Hm ]).
  assert (Hf : zle (zmin (ztlo (ilo (d Vx)) (ilo (ptZ d)))
                         (ztlo (ilo (d Vx)) (ihi (ptZ d)))) (Fin m))
    by (eapply zle_trans; [ apply zmax_r | exact Hm ]).
  destruct (find_c_tlo (ilo (d Vx)) (ptZ d) m HZ1 (ptZ_ge1 d) Hf) as [c [Hc [Hc1 Hxc]]].
  assert (Hfd : gammai (tdenp (d Vx) (d Vy)) c) by (apply (imeet_r _ _ _ Hc)).
  destruct (proj1 (tdenp_iff (d Vx) (d Vy) c HX0 HY0) Hfd) as [_ Hfc].
  assert (HW : ~ ibot (imeet (d Vy) (twin (d Vx) c)))
    by (apply feasible_window_t; assumption).
  assert (HWlo : zle (ilo (imeet (d Vy) (twin (d Vx) c))) (Fin m))
    by (apply zmax_lub; [ exact Hy | exact Hxc ]).
  destruct (clamp_lo _ m HW HWlo) as [b [Hb Hbm]].
  exists (asn3 (Z.quot b c) b c). split; [ | split ].
  - apply gammaIc_asn3.
    + apply twin_to_X; [ exact Hc1 | apply (imeet_r _ _ _ Hb) ].
    + apply (imeet_l _ _ _ Hb).
    + apply (imeet_l _ _ _ Hc).
  - split; simpl; [ lia | reflexivity ].
  - simpl. exact Hbm.
Qed.

Lemma pt_hi_y : forall d m, ~ ibot (ptX d) -> ~ ibot (ptY d) -> ~ ibot (ptZ d) ->
  zle (Fin m) (ihi (ptY d)) ->
  exists asn, gammaIc d asn /\ Rtdivp asn /\ m <= asn Vy.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pt_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  assert (Hy : zle (Fin m) (ihi (d Vy))) by (eapply zle_trans; [ exact Hm | apply zmin_l ]).
  assert (Hf : zle (Fin m) (zmax (zthi (ihi (d Vx)) (ilo (ptZ d)))
                                 (zthi (ihi (d Vx)) (ihi (ptZ d)))))
    by (eapply zle_trans; [ exact Hm | apply zmin_r ]).
  destruct (find_c_thi (ihi (d Vx)) (ptZ d) m HZ1 (ptZ_ge1 d) Hf) as [c [Hc [Hc1 Hxc]]].
  assert (Hfd : gammai (tdenp (d Vx) (d Vy)) c) by (apply (imeet_r _ _ _ Hc)).
  destruct (proj1 (tdenp_iff (d Vx) (d Vy) c HX0 HY0) Hfd) as [_ Hfc].
  assert (HW : ~ ibot (imeet (d Vy) (twin (d Vx) c)))
    by (apply feasible_window_t; assumption).
  assert (HWhi : zle (Fin m) (ihi (imeet (d Vy) (twin (d Vx) c))))
    by (apply zmin_glb; [ exact Hy | exact Hxc ]).
  destruct (clamp_hi _ m HW HWhi) as [b [Hb Hbm]].
  exists (asn3 (Z.quot b c) b c). split; [ | split ].
  - apply gammaIc_asn3.
    + apply twin_to_X; [ exact Hc1 | apply (imeet_r _ _ _ Hb) ].
    + apply (imeet_l _ _ _ Hb).
    + apply (imeet_l _ _ _ Hc).
  - split; simpl; [ lia | reflexivity ].
  - simpl. exact Hbm.
Qed.

Lemma pt_lo_x : forall d m, ~ ibot (ptX d) -> ~ ibot (ptY d) -> ~ ibot (ptZ d) ->
  zle (ilo (ptX d)) (Fin m) ->
  exists asn, gammaIc d asn /\ Rtdivp asn /\ asn Vx <= m.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pt_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  assert (Hx : zle (ilo (d Vx)) (Fin m)) by (eapply zle_trans; [ apply zmax_l | exact Hm ]).
  assert (H4 : zle (ilo (tdivp (ptY d) (ptZ d))) (Fin m))
    by (eapply zle_trans; [ apply zmax_r | exact Hm ]).
  assert (Hzl : zle (Fin 1) (ilo (ptZ d))) by apply ptZ_ge1.
  destruct (proj1 (nibot_iff (ptZ d)) HZ1) as [HZle [_ _]].
  destruct (proj1 (nibot_iff (ptY d)) HY1) as [Hyle [Hylnp _]].
  assert (Hzu : zle (Fin 1) (ihi (ptZ d))) by (eapply zle_trans; [ exact Hzl | exact HZle ]).
  assert (Hred : zle (zmin (ztdiv (ilo (ptY d)) (ilo (ptZ d)))
                           (ztdiv (ilo (ptY d)) (ihi (ptZ d)))) (Fin m)).
  { apply (zmin4_lo_reduce _ _ _ _ _
             (ztdiv_mono_num (ilo (ptY d)) (ihi (ptY d)) (ilo (ptZ d)) Hyle Hzl)
             (ztdiv_mono_num (ilo (ptY d)) (ihi (ptY d)) (ihi (ptZ d)) Hyle Hzu)).
    exact H4. }
  destruct (find_c_tdiv_lo (ilo (ptY d)) (ptZ d) m HZ1 Hzl Hylnp Hred)
    as [c [Hc [Hc1 Hdc]]].
  assert (Hfd : gammai (tdenp (d Vx) (d Vy)) c) by (apply (imeet_r _ _ _ Hc)).
  destruct (proj1 (tdenp_iff (d Vx) (d Vy) c HX0 HY0) Hfd) as [_ Hfc].
  assert (HW : ~ ibot (imeet (d Vy) (twin (d Vx) c)))
    by (apply feasible_window_t; assumption).
  destruct (proj1 (nibot_iff _) HW) as [HWle [HWnp HWnn]].
  assert (HpyK : zle (ilo (ptY d)) (Fin (thiz m c))).
  { destruct (ilo (ptY d)) as [ | s | ] eqn:Es; [ exact I | | congruence ].
    rewrite (ztdiv_pos_den (Fin s) c) in Hdc by lia. simpl in Hdc. simpl.
    apply Z.le_trans with (thiz (Z.quot s c) c);
      [ apply Zquot_thi; lia | apply thiz_mono; lia ]. }
  assert (HylK : zle (ilo (d Vy)) (Fin (thiz m c)))
    by (eapply zle_trans; [ apply zmax_l | exact HpyK ]).
  assert (HxK : zle (ztlo (ilo (d Vx)) (Fin c)) (Fin (thiz m c))).
  { apply (zle_trans _ (ztlo (Fin m) (Fin c))).
    - apply ztlo_mono; [ lia | exact Hx ].
    - rewrite ztlo_spec by lia. simpl. apply tloz_le_thiz; lia. }
  assert (HWn : ~ ibot (imeet (imeet (d Vy) (twin (d Vx) c))
                              (mkI NegInf (Fin (thiz m c))))).
  { apply nibot_iff. split; [ | split ].
    - apply zmax_lub; [ | apply zle_NegInf ].
      apply zmin_glb; [ exact HWle | apply zmax_lub; [ exact HylK | exact HxK ]].
    - apply zmax_notPosInf; [ exact HWnp | discriminate ].
    - apply zmin_notNegInf; [ exact HWnn | discriminate ]. }
  destruct (gammai_nonempty _ HWn) as [b Hb].
  assert (Hb1 : gammai (imeet (d Vy) (twin (d Vx) c)) b) by (apply (imeet_l _ _ _ Hb)).
  assert (HbK : b <= thiz m c) by (destruct (imeet_r _ _ _ Hb) as [_ H]; exact H).
  exists (asn3 (Z.quot b c) b c). split; [ | split ].
  - apply gammaIc_asn3.
    + apply twin_to_X; [ exact Hc1 | apply (imeet_r _ _ _ Hb1) ].
    + apply (imeet_l _ _ _ Hb1).
    + apply (imeet_l _ _ _ Hc).
  - split; simpl; [ lia | reflexivity ].
  - simpl. apply Zquot_le; [ lia | exact HbK ].
Qed.

Lemma pt_hi_x : forall d m, ~ ibot (ptX d) -> ~ ibot (ptY d) -> ~ ibot (ptZ d) ->
  zle (Fin m) (ihi (ptX d)) ->
  exists asn, gammaIc d asn /\ Rtdivp asn /\ m <= asn Vx.
Proof.
  intros d m HX1 HY1 HZ1 Hm.
  destruct (pt_nibot0 d HX1 HY1 HZ1) as [HX0 [HY0 HZ0]].
  assert (Hx : zle (Fin m) (ihi (d Vx))) by (eapply zle_trans; [ exact Hm | apply zmin_l ]).
  assert (H4 : zle (Fin m) (ihi (tdivp (ptY d) (ptZ d))))
    by (eapply zle_trans; [ exact Hm | apply zmin_r ]).
  assert (Hzl : zle (Fin 1) (ilo (ptZ d))) by apply ptZ_ge1.
  destruct (proj1 (nibot_iff (ptZ d)) HZ1) as [HZle [_ _]].
  destruct (proj1 (nibot_iff (ptY d)) HY1) as [Hyle [_ Hyunn]].
  assert (Hzu : zle (Fin 1) (ihi (ptZ d))) by (eapply zle_trans; [ exact Hzl | exact HZle ]).
  assert (Hred : zle (Fin m) (zmax (ztdiv (ihi (ptY d)) (ilo (ptZ d)))
                                   (ztdiv (ihi (ptY d)) (ihi (ptZ d))))).
  { apply (zmax4_hi_reduce _ _ _ _ _
             (ztdiv_mono_num (ilo (ptY d)) (ihi (ptY d)) (ilo (ptZ d)) Hyle Hzl)
             (ztdiv_mono_num (ilo (ptY d)) (ihi (ptY d)) (ihi (ptZ d)) Hyle Hzu)).
    exact H4. }
  destruct (find_c_tdiv_hi (ihi (ptY d)) (ptZ d) m HZ1 Hzl Hyunn Hred)
    as [c [Hc [Hc1 Hdc]]].
  assert (Hfd : gammai (tdenp (d Vx) (d Vy)) c) by (apply (imeet_r _ _ _ Hc)).
  destruct (proj1 (tdenp_iff (d Vx) (d Vy) c HX0 HY0) Hfd) as [_ Hfc].
  assert (HW : ~ ibot (imeet (d Vy) (twin (d Vx) c)))
    by (apply feasible_window_t; assumption).
  destruct (proj1 (nibot_iff _) HW) as [HWle [HWnp HWnn]].
  assert (HpyK : zle (Fin (tloz m c)) (ihi (ptY d))).
  { destruct (ihi (ptY d)) as [ | s | ] eqn:Es; [ congruence | | exact I ].
    rewrite (ztdiv_pos_den (Fin s) c) in Hdc by lia. simpl in Hdc. simpl.
    apply Z.le_trans with (tloz (Z.quot s c) c);
      [ apply tloz_mono; lia | apply Zquot_tlo; lia ]. }
  assert (HylK : zle (Fin (tloz m c)) (ihi (d Vy)))
    by (eapply zle_trans; [ exact HpyK | apply zmin_l ]).
  assert (HxK : zle (Fin (tloz m c)) (zthi (ihi (d Vx)) (Fin c))).
  { apply (zle_trans _ (zthi (Fin m) (Fin c))).
    - rewrite zthi_spec by lia. simpl. apply tloz_le_thiz; lia.
    - apply zthi_mono; [ lia | exact Hx ]. }
  assert (HWn : ~ ibot (imeet (imeet (d Vy) (twin (d Vx) c))
                              (mkI (Fin (tloz m c)) PosInf))).
  { apply nibot_iff. split; [ | split ].
    - apply zmax_lub.
      + apply zmin_glb; [ exact HWle | apply zle_PosInf ].
      + apply zmin_glb; [ apply zmin_glb; [ exact HylK | exact HxK ] | apply zle_PosInf ].
    - apply zmax_notPosInf; [ exact HWnp | discriminate ].
    - apply zmin_notNegInf; [ exact HWnn | discriminate ]. }
  destruct (gammai_nonempty _ HWn) as [b Hb].
  assert (Hb1 : gammai (imeet (d Vy) (twin (d Vx) c)) b) by (apply (imeet_l _ _ _ Hb)).
  assert (HbK : tloz m c <= b) by (destruct (imeet_r _ _ _ Hb) as [H _]; exact H).
  exists (asn3 (Z.quot b c) b c). split; [ | split ].
  - apply gammaIc_asn3.
    + apply twin_to_X; [ exact Hc1 | apply (imeet_r _ _ _ Hb1) ].
    + apply (imeet_l _ _ _ Hb1).
    + apply (imeet_l _ _ _ Hc).
  - split; simpl; [ lia | reflexivity ].
  - simpl. apply Zquot_ge; [ lia | exact HbK ].
Qed.

(** ** From the support lemmas to the best propagator *)

Lemma ptdivp_lo_support : forall d x m,
  ~ isbotI (ptdivp d) -> zle (ilo (ptdivp d x)) (Fin m) ->
  exists asn, gammaIc d asn /\ Rtdivp asn /\ asn x <= m.
Proof.
  intros d x m Hnb Hm.
  destruct (ptdivp_spec d) as [Hb | [HX [HY [HZ [Ex [Ey Ez]]]]]]; [ contradiction | ].
  destruct x.
  - rewrite Ex in Hm. apply (pt_lo_x d m HX HY HZ Hm).
  - rewrite Ey in Hm. apply (pt_lo_y d m HX HY HZ Hm).
  - rewrite Ez in Hm. apply (pt_lo_z d m HX HY HZ Hm).
Qed.

Lemma ptdivp_hi_support : forall d x m,
  ~ isbotI (ptdivp d) -> zle (Fin m) (ihi (ptdivp d x)) ->
  exists asn, gammaIc d asn /\ Rtdivp asn /\ m <= asn x.
Proof.
  intros d x m Hnb Hm.
  destruct (ptdivp_spec d) as [Hb | [HX [HY [HZ [Ex [Ey Ez]]]]]]; [ contradiction | ].
  destruct x.
  - rewrite Ex in Hm. apply (pt_hi_x d m HX HY HZ Hm).
  - rewrite Ey in Hm. apply (pt_hi_y d m HX HY HZ Hm).
  - rewrite Ez in Hm. apply (pt_hi_z d m HX HY HZ Hm).
Qed.

Lemma acomp_id_t : forall (d e : IDom3) (c : Constr Var3),
  (forall a, gammaIc e a -> Rtdivp a -> rel c a) ->
  (forall a, gammaIc e a -> gammaIc d a) ->
  idle (ptdivp e) (isem c d).
Proof.
  intros d e c Hsub Hincl.
  destruct (classic (isbotI (ptdivp e))) as [Hb | Hnb]; [ left; exact Hb | ].
  right. intros x. right. split.
  - apply isem_lo_crit. intros m Hm.
    destruct (ptdivp_lo_support e x m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists asn. split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
  - apply isem_hi_crit. intros m Hm.
    destruct (ptdivp_hi_support e x m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists asn. split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
Qed.

Lemma acomp_xz_t : forall (d e : IDom3) (c : Constr Var3),
  (forall a, gammaIc e a -> Rtdivp a -> rel c (anegxz a)) ->
  (forall a, gammaIc e a -> gammaIc d (anegxz a)) ->
  idle (znegxz (ptdivp e)) (isem c d).
Proof.
  intros d e c Hsub Hincl.
  destruct (classic (isbotI (ptdivp e))) as [Hb | Hnb].
  { left. destruct Hb as [w Hw]. exists w. destruct w;
      solve [ exact Hw | apply (proj2 (ineg_ibot_iff _)); exact Hw ]. }
  right. intros x. right. destruct x; split.
  - apply isem_lo_crit. intros m Hm. apply zneg_lo_le in Hm.
    destruct (ptdivp_hi_support e Vx (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_hi_crit. intros m Hm. apply zneg_hi_ge in Hm.
    destruct (ptdivp_lo_support e Vx (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_lo_crit. intros m Hm.
    destruct (ptdivp_lo_support e Vy m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
  - apply isem_hi_crit. intros m Hm.
    destruct (ptdivp_hi_support e Vy m Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | exact H3 ].
  - apply isem_lo_crit. intros m Hm. apply zneg_lo_le in Hm.
    destruct (ptdivp_hi_support e Vz (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
  - apply isem_hi_crit. intros m Hm. apply zneg_hi_ge in Hm.
    destruct (ptdivp_lo_support e Vz (- m) Hnb Hm) as [asn [H1 [H2 H3]]].
    exists (anegxz asn). split; [ apply Hincl; exact H1 | ].
    split; [ apply Hsub; assumption | simpl; lia ].
Qed.

Lemma ptdivs_acomplete : acomplete (@idle Var3) alphaIc gammaIc (csem ctdiv) ptdivs.
Proof.
  apply (proj2 (claim19 (@idle Var3) alphaIc gammaIc (@idle_preorder Var3)
                  JOIN JOINok (csem ctdiv)
                  ptdivp (fun d => znegxz (ptdivp (znegxz d))))).
  split; intros d.
  - apply (acomp_id_t d d ctdiv).
    + intros a _ [H1 H2]. apply rel_ctdiv. split; [ lia | exact H2 ].
    + intros a H; exact H.
  - apply (acomp_xz_t d (znegxz d) ctdiv).
    + intros a _ [H1 H2]. apply rel_ctdiv. simpl. split; [ lia | ].
      rewrite H2. rewrite (Z.quot_opp_r (a Vy) (a Vz)) by lia. reflexivity.
    + intros a H. apply (proj1 (gammaIc_znegxz_iff d a)). exact H.
Qed.

(** *** Claim 21 *)
Theorem claim21 : best (@idle Var3) alphaIc gammaIc (csem ctdiv) ptdivs.
Proof.
  apply best_iff. split.
  - apply sound_iff. intros d asn Hg Hr. apply ptdivs_sound_at; assumption.
  - exact ptdivs_acomplete.
Qed.

(** The simplified propagator is therefore equivalent to the one of Figure 1,
    which claim 20 proved to be the best one as well. *)
Corollary claim21_equiv : forall d, eqv (@idle Var3) (ptdivs d) (ptdiv d).
Proof.
  intros d.
  destruct claim20 as [_ [_ [Ht _]]].
  eapply eqv_trans; [ apply idle_trans | | apply (Ht d) ].
  apply eqv_sym. apply (claim21 d).
Qed.
