(** This file in_zitv all the definitions and theorems relevant to the concrete domain. *)

From Stdlib Require Import ZArith Lia Bool.
Open Scope Z_scope.

(** Ceiling division for arbitrary signs: [cdiv a b = ceil(a/b) = -floor(-a/b)]. *)
Definition cdiv (a b : Z) : Z := - ((- a) / b).

(* The addition constraint as a ternary relation. *)
Definition add_rel (x y z : Z) : Prop := x = y + z.

(** The constraint relation: floored division with non-zero divisor. *)
Definition fdiv_rel (x y z : Z) : Prop := z <> 0 /\ x =  y / z.
Definition cdiv_rel (x y z : Z) : Prop := z <> 0 /\ x = cdiv y z.
Definition ediv_rel (x y z : Z) : Prop := z <> 0 /\ x = (if 0 <? z then y / z else cdiv y z).
Definition tdiv_rel (x y z : Z) : Prop := z <> 0 /\ x = Z.quot y z.
Definition mul_rel (x y z : Z) : Prop := x = y * z.

Lemma fdiv_cdiv_xy_equiv : forall vx vy vz, fdiv_rel vx vy vz -> cdiv_rel (- vx) (- vy) vz.
Proof.
  intros vx vy vz [Hnz Hq]. split; [lia | ].
  unfold cdiv. rewrite Z.opp_involutive. lia.
Qed.

Lemma fdiv_cdiv_xz_equiv : forall vx vy vz, fdiv_rel vx vy vz -> cdiv_rel (- vx) vy (- vz).
Proof.
  intros vx vy vz [Hnz Hq]. split; [lia | ].
  unfold cdiv. rewrite Z.div_opp_opp by lia. lia.
Qed.

(* ---- euclidean/floor solution correspondence ---- *)
Lemma fdiv_ediv_equiv_if_z_lt_0 : forall vx vy vz, fdiv_rel vx vy vz -> 0 < vz -> ediv_rel vx vy vz.
Proof.
  intros vx vy vz [Hnz Hq] Hpos. split; [lia | ].
  rewrite (proj2 (Z.ltb_lt 0 vz) Hpos). exact Hq.
Qed.

Lemma fdiv_ediv_xz_equiv_if_z_lt_0 : forall vx vy vz, fdiv_rel vx vy vz -> 0 < vz -> ediv_rel (- vx) vy (- vz).
Proof.
  intros vx vy vz Hsol Hpos. destruct (fdiv_cdiv_xz_equiv vx vy vz Hsol) as [Hnz Hq].
  split; [lia | ]. rewrite (proj2 (Z.ltb_ge 0 (- vz)) ltac:(lia)). exact Hq.
Qed.

(** Helper lemmas *)

Lemma fdiv_lt_neg : forall n M q, M < 0 -> M * q < n -> n / M < q.
Proof.
  intros n M q HM H. pose proof (Z.div_mod n M ltac:(lia)) as D.
  pose proof (Z.mod_neg_bound n M HM) as B. nia.
Qed.

Lemma fdiv_lb_neg : forall n M q, M < 0 -> n <= M * q -> q <= n / M.
Proof.
  intros n M q HM H. pose proof (Z.div_mod n M ltac:(lia)) as D.
  pose proof (Z.mod_neg_bound n M HM) as B. nia.
Qed.



(** Bound lemmas for [cdiv] with positive divisor (mirror of the [Z.div] ones). *)
Lemma cdiv_ub : forall n b q, 0 < b -> n <= b * q -> cdiv n b <= q.
Proof.
  intros n b q Hb H. unfold cdiv.
  assert (- q <= (- n) / b) by (apply Z.div_le_lower_bound; [lia| nia]).
  lia.
Qed.

Lemma cdiv_ub_neg : forall n M q, M < 0 -> M * q <= n -> cdiv n M <= q.
Proof.
  intros n M q HM H. unfold cdiv.
  pose proof (Z.div_mod (- n) M ltac:(lia)) as D.
  pose proof (Z.mod_neg_bound (- n) M HM) as B. nia.
Qed.

Lemma div_bracket_pos : forall y z,
  0 < z ->
  z * (y / z) <= y <= z * (y / z + 1) - 1.
Proof.
  intros y z Hz.
  assert (Hz' : z <> 0) by lia.
  pose proof (Z.div_mod y z Hz') as Hdm.
  pose proof (Z.mod_pos_bound y z Hz) as Hmod.
  nia.
Qed.



(** Divisor monotonicity for a *non-positive* numerator (the case
    [Z.div_le_compat_l] does not cover): [p<=0], [0<q<=r] give [p/q <= p/r]. *)
Lemma div_le_compat_l_neg : forall p q r, p <= 0 -> 0 < q <= r -> p / q <= p / r.
Proof.
  intros p q r Hp [Hq Hqr].
  assert (Hr : 0 < r) by lia.
  destruct (div_bracket_pos p r Hr) as [Hlo Hup].
  assert (p / q < p / r + 1) by (apply Z.div_lt_upper_bound; [nia| nia]).
  nia.
Qed.

(** Negative-divisor bound lemmas, proved uniformly from [Z.div_mod] +
    [Z.mod_neg_bound] + [nia].  [M < 0] throughout. *)
Lemma fdiv_ub_neg : forall n M q, M < 0 -> M * q <= n -> n / M <= q.
Proof.
  intros n M q HM H. pose proof (Z.div_mod n M ltac:(lia)) as D.
  pose proof (Z.mod_neg_bound n M HM) as B.
  nia.
Qed.

(* --- Finite arithmetic cores --- *)
Lemma mul_min_lb : forall x c v d, c <= v -> v <= d -> Z.min (x*c) (x*d) <= x*v.
Proof.
  intros; destruct (Z.le_ge_cases 0 x);
  [ assert (x*c <= x*v) by nia | assert (x*d <= x*v) by nia ]; lia.
Qed.

Lemma mul_max_ub : forall x c v d, c <= v -> v <= d -> x*v <= Z.max (x*c) (x*d).
Proof.
  intros; destruct (Z.le_ge_cases 0 x);
  [ assert (x*v <= x*d) by nia | assert (x*v <= x*c) by nia ]; lia.
Qed.

Ltac dfacts n m :=
  pose proof (Z.div_mod n m ltac:(lia));
  first [ pose proof (Z.mod_pos_bound n m ltac:(lia))
        | pose proof (Z.mod_neg_bound n m ltac:(lia)) ].

Lemma fdiv_num_max : forall a u b m, m <> 0 -> a <= u -> u <= b -> u / m <= Z.max (a / m) (b / m).
Proof.
  intros a u b m Hm Hau Hub.
  destruct (Z.lt_ge_cases m 0) as [HM|HM]; dfacts a m; dfacts u m; dfacts b m; nia.
Qed.

Lemma cdiv_num_min : forall a u b m, m <> 0 -> a <= u -> u <= b -> Z.min (cdiv a m) (cdiv b m) <= cdiv u m.
Proof.
  intros a u b m Hm Hau Hub. unfold cdiv.
  destruct (Z.lt_ge_cases m 0) as [HM|HM]; dfacts (-a) m; dfacts (-u) m; dfacts (-b) m; nia.
Qed.

Lemma fdiv_den_max_pos : forall n mc m md, 0 < mc -> mc <= m -> m <= md -> n / m <= Z.max (n / mc) (n / md).
Proof.
  intros. destruct (Z.le_ge_cases 0 n) as [Hn|Hn];
  [ assert (n/m <= n/mc) by (apply Z.div_le_compat_l; lia)
  | assert (n/m <= n/md) by (apply div_le_compat_l_neg; lia) ]; lia.
Qed.

Lemma fdiv_den_max_neg : forall n mc m md, md < 0 -> mc <= m -> m <= md -> n / m <= Z.max (n / mc) (n / md).
Proof.
  intros.
  pose proof (fdiv_den_max_pos (-n) (-md) (-m) (-mc) ltac:(lia) ltac:(lia) ltac:(lia)) as H2.
  rewrite (Z.div_opp_opp n md) in H2 by lia.
  rewrite (Z.div_opp_opp n m) in H2 by lia.
  rewrite (Z.div_opp_opp n mc) in H2 by lia. lia.
Qed.

Lemma cdiv_den_min_pos : forall n mc m md, 0 < mc -> mc <= m -> m <= md -> Z.min (cdiv n mc) (cdiv n md) <= cdiv n m.
Proof. intros. unfold cdiv. pose proof (fdiv_den_max_pos (-n) mc m md ltac:(lia) ltac:(lia) ltac:(lia)). lia. Qed.

Lemma cdiv_den_min_neg : forall n mc m md, md < 0 -> mc <= m -> m <= md -> Z.min (cdiv n mc) (cdiv n md) <= cdiv n m.
Proof. intros. unfold cdiv. pose proof (fdiv_den_max_neg (-n) mc m md ltac:(lia) ltac:(lia) ltac:(lia)). lia. Qed.

Lemma fdiv_mono_pos : forall a b m, 0 < m -> a <= b -> a / m <= b / m.
Proof. intros; apply Z.div_le_mono; lia. Qed.

Lemma div_le_mono_num_neg : forall a b c, c < 0 -> a <= b -> b / c <= a / c.
Proof.
  intros a b c Hc Hab.
  rewrite <- (Z.div_opp_opp a c) by lia.
  rewrite <- (Z.div_opp_opp b c) by lia.
  apply Z.div_le_mono; lia.
Qed.

Lemma fdiv_anti_neg : forall a b m, m < 0 -> a <= b -> b / m <= a / m.
Proof. intros; apply div_le_mono_num_neg; lia. Qed.

Lemma cdiv_mono_pos : forall a b m, 0 < m -> a <= b -> cdiv a m <= cdiv b m.
Proof. intros. unfold cdiv. pose proof (fdiv_mono_pos (-b) (-a) m ltac:(lia) ltac:(lia)). lia. Qed.

Lemma cdiv_anti_neg : forall a b m, m < 0 -> a <= b -> cdiv b m <= cdiv a m.
Proof. intros. unfold cdiv. pose proof (fdiv_anti_neg (-b) (-a) m ltac:(lia) ltac:(lia)). lia. Qed.

Lemma fdiv_neg_pos : forall n m, n < 0 -> 0 < m -> n / m <= -1.
Proof. intros. assert (n / m < 0) by (apply Z.div_lt_upper_bound; lia). lia. Qed.

Lemma fdiv_pos_neg : forall n m, 0 < n -> m < 0 -> n / m <= -1.
Proof. intros. assert (n / m < 0) by (apply fdiv_lt_neg; lia). lia. Qed.

Lemma cdiv_pos_pos : forall n m, 0 < n -> 0 < m -> 1 <= cdiv n m.
Proof. intros. unfold cdiv. pose proof (fdiv_neg_pos (-n) m ltac:(lia) ltac:(lia)). lia. Qed.

Lemma cdiv_neg_neg : forall n m, n < 0 -> m < 0 -> 1 <= cdiv n m.
Proof. intros. unfold cdiv. pose proof (fdiv_pos_neg (-n) m ltac:(lia) ltac:(lia)). lia. Qed.

Lemma fdiv_den_pinf_pos : forall n mc m, 0 < mc -> mc <= m -> n / m <= Z.max (n / mc) (if n <? 0 then -1 else 0).
Proof.
  intros. destruct (Z.ltb_spec n 0) as [HN|HN].
  - pose proof (fdiv_neg_pos n m ltac:(lia) ltac:(lia)). lia.
  - assert (n/m <= n/mc) by (apply Z.div_le_compat_l; lia). lia.
Qed.

Lemma fdiv_den_ninf_neg : forall n m md, md < 0 -> m <= md -> n / m <= Z.max (if 0 <? n then -1 else 0) (n / md).
Proof.
  intros. destruct (Z.ltb_spec 0 n) as [HN|HN].
  - pose proof (fdiv_pos_neg n m ltac:(lia) ltac:(lia)). lia.
  - assert (n/m <= n/md).
    { rewrite <- (Z.div_opp_opp n m) by lia. rewrite <- (Z.div_opp_opp n md) by lia.
      apply Z.div_le_compat_l; lia. } lia.
Qed.

Lemma cdiv_den_pinf_pos : forall n mc m, 0 < mc -> mc <= m -> Z.min (cdiv n mc) (if 0 <? n then 1 else 0) <= cdiv n m.
Proof.
  intros. destruct (Z.ltb_spec 0 n) as [HN|HN].
  - pose proof (cdiv_pos_pos n m ltac:(lia) ltac:(lia)). lia.
  - unfold cdiv. assert ((-n)/m <= (-n)/mc) by (apply Z.div_le_compat_l; lia). lia.
Qed.

Lemma cdiv_den_ninf_neg : forall n m md, md < 0 -> m <= md -> Z.min (if n <? 0 then 1 else 0) (cdiv n md) <= cdiv n m.
Proof.
  intros. destruct (Z.ltb_spec n 0) as [HN|HN].
  - pose proof (cdiv_neg_neg n m ltac:(lia) ltac:(lia)). lia.
  - unfold cdiv. assert ((-n)/m <= (-n)/md).
    { rewrite <- (Z.div_opp_opp (-n) m) by lia. rewrite <- (Z.div_opp_opp (-n) md) by lia.
      rewrite Z.opp_involutive. apply Z.div_le_compat_l; lia. } lia.
Qed.

Lemma fdiv_abs_ub : forall n m, m <> 0 -> n / m <= Z.max (- n) n.
Proof.
  intros. destruct (Z.lt_ge_cases m 0) as [HM|HM]; destruct (Z.le_ge_cases 0 n) as [HN|HN].
  - assert (n/m <= 0) by (apply fdiv_ub_neg; lia). lia.
  - assert (n/m <= -n) by (apply fdiv_ub_neg; nia). lia.
  - assert (n/m <= n) by (apply Z.div_le_upper_bound; nia). lia.
  - assert (n/m <= 0) by (dfacts n m; nia). lia.
Qed.

Lemma cdiv_abs_lb : forall n m, m <> 0 -> Z.min n (- n) <= cdiv n m.
Proof. intros. unfold cdiv. pose proof (fdiv_abs_ub (-n) m H). lia. Qed.



(* ================================================================== *)
(** Support lemmas for the truncated positive-slice soundness proof
    ([tdiv_pos_z_zitv3_soundness]).  Reusable arithmetic bridges (floor/ceil vs Z.quot),
    the band lemmas, corner-hull brackets, and step combinators *)
(* ================================================================== *)

(* ================= arithmetic bridge lemmas ================= *)
(* floor, positive divisor *)
Lemma F1 : forall n d q, 0 < d -> d*q <= n -> q <= n / d.
Proof. intros; apply Z.div_le_lower_bound; auto. Qed.
(* floor, negative divisor *)
Lemma FN1 : forall n d q, d < 0 -> n <= d*q -> q <= n / d.
Proof.
  intros n d q Hd Hle.
  rewrite <- (Z.div_opp_opp n d) by lia.
  apply Z.div_le_lower_bound; lia.
Qed.
(* ceil = cdiv, positive divisor *)
Lemma CC1 : forall n d q, 0 < d -> n <= d*q -> cdiv n d <= q.
Proof.
  intros n d q Hd Hle. unfold cdiv.
  assert (H: - q <= (- n) / d) by (apply Z.div_le_lower_bound; lia).
  lia.
Qed.
(* ceil = cdiv, negative divisor *)
Lemma C1 : forall n d q, d < 0 -> d*q <= n -> cdiv n d <= q.
Proof.
  intros n d q Hd Hle. unfold cdiv.
  rewrite <- (Z.div_opp_opp (-n) d) by lia.
  assert (H: - q <= (- - n) / (- d)) by (apply Z.div_le_lower_bound; lia).
  lia.
Qed.


Lemma mul_le_div : forall n a q, 0 < a -> q <= n / a -> a * q <= n.
Proof. intros n a q Ha H. pose proof (Z.mul_div_le n a Ha). nia. Qed.

Lemma mul_ge_div_neg : forall n m q, m < 0 -> q <= n / m -> n <= m * q.
Proof.
  intros n m q Hm H.
  pose proof (Z.div_mod n m ltac:(lia)).
  pose proof (Z.mod_neg_bound n m Hm). nia.
Qed.

Lemma RC1 : forall n m q, m < 0 -> cdiv n m <= q -> m * q <= n.
Proof.
  intros n m q Hm H. unfold cdiv in H.
  assert (E : (- n) / m = n / (- m)).
  { replace m with (- - m) at 1 by lia. rewrite (Z.div_opp_opp n (- m)) by lia. reflexivity. }
  rewrite E in H.
  pose proof (Z.mul_div_le n (- m) ltac:(lia)). nia.
Qed.

Lemma RCC1 : forall n m q, 0 < m -> cdiv n m <= q -> n <= m * q.
Proof.
  intros n m q Hm H. unfold cdiv in H.
  pose proof (Z.mul_div_le (- n) m Hm). nia.
Qed.



Lemma floor_lb : forall v y z, 0 < z -> v <= y / z -> v * z <= y.
Proof. intros v y z Hz Hv. pose proof (Z.mul_div_le y z ltac:(lia)). nia. Qed.
Lemma floor_ub : forall v y z, 0 < z -> y / z <= v -> y <= (v+1)*z - 1.
Proof.
  intros v y z Hz Hv.
  pose proof (Z.div_mod y z ltac:(lia)). pose proof (Z.mod_pos_bound y z ltac:(lia)). nia.
Qed.

(* ===== floor monotonicity in the divisor (z>=1) ===== *)
Lemma div_mono_z_ge0 : forall y z1 z2, 0 <= y -> 0 < z1 -> z1 <= z2 -> y / z2 <= y / z1.
Proof. intros; apply Z.div_le_compat_l; lia. Qed.
Lemma div_mono_z_le0 : forall y z1 z2, y <= 0 -> 0 < z1 -> z1 <= z2 -> y / z1 <= y / z2.
Proof.
  intros y z1 z2 Hy Hz1 Hz2.
  assert (Hle0 : y / z1 <= 0) by (apply Z.div_le_upper_bound; lia).
  pose proof (Z.mul_div_le y z1 ltac:(lia)).
  apply Z.div_le_lower_bound; [lia | nia].
Qed.


(* floor: (-a)/b = a/(-b) *)
Lemma div_opp_num_den : forall a b, b <> 0 -> (- a) / b = a / (- b).
Proof.
  intros a b Hb.
  replace b with (- - b) at 1 by lia.
  rewrite (Z.div_opp_opp a (- b)) by lia.
  reflexivity.
Qed.

Lemma sol_mir : forall vx vy vz, fdiv_rel vx vy vz -> fdiv_rel vx (- vy) (- vz).
Proof.
  intros vx vy vz [Hnz Hq]. split; [lia | ].
  rewrite Z.div_opp_opp by lia. exact Hq.
Qed.


(* ================================================================== *)
(** ** (0) quotient/division arithmetic bridges                        *)
(* ================================================================== *)



Lemma quot_eq_div : forall b c, 0 <= b -> 0 < c -> Z.quot b c = Z.div b c.
Proof. intros; apply Z.quot_div_nonneg; lia. Qed.



(* tdiv_rel at a point => fdiv_rel on the (mirrored) positive slice. *)
Lemma tdiv_rel_q1 : forall x y z, tdiv_rel x y z -> 0 <= y -> 0 < z -> fdiv_rel x y z.
Proof. intros x y z [Hnz Hq] Hy Hz. split; [exact Hnz | rewrite Hq; apply quot_eq_div; lia]. Qed.

Lemma tdiv_rel_q2 : forall x y z, tdiv_rel x y z -> 0 <= y -> z < 0 -> fdiv_rel (- x) y (- z).
Proof.
  intros x y z [Hnz Hq] Hy Hz. split; [lia | ].
  rewrite <- (quot_eq_div y (- z)) by lia.
  rewrite Z.quot_opp_r by lia. rewrite <- Hq. reflexivity.
Qed.

Lemma tdiv_rel_q3 : forall x y z, tdiv_rel x y z -> y <= 0 -> 0 < z -> fdiv_rel (- x) (- y) z.
Proof.
  intros x y z [Hnz Hq] Hy Hz. split; [lia | ].
  rewrite <- (quot_eq_div (- y) z) by lia.
  rewrite Z.quot_opp_l by lia. rewrite <- Hq. reflexivity.
Qed.

Lemma tdiv_rel_q4 : forall x y z, tdiv_rel x y z -> y <= 0 -> z < 0 -> fdiv_rel x (- y) (- z).
Proof.
  intros x y z [Hnz Hq] Hy Hz. split; [lia | ].
  rewrite <- (quot_eq_div (- y) (- z)) by lia.
  rewrite Z.quot_opp_l by lia. rewrite Z.quot_opp_r by lia.
  rewrite <- Hq. lia.
Qed.

(* fdiv_rel on the (mirrored) positive slice => tdiv_rel at the original point. *)
Lemma sol_q1 : forall a b c, fdiv_rel a b c -> 0 <= b -> 1 <= c -> tdiv_rel a b c.
Proof. intros a b c [Hnz Hd] Hb Hc. split; [lia | rewrite Hd; symmetry; apply quot_eq_div; lia]. Qed.

Lemma sol_q2 : forall a b c, fdiv_rel a b c -> 0 <= b -> 1 <= c -> tdiv_rel (- a) b (- c).
Proof.
  intros a b c [Hnz Hd] Hb Hc. split; [lia | ].
  rewrite Z.quot_opp_r by lia. rewrite (quot_eq_div b c) by lia.
  rewrite <- Hd. reflexivity.
Qed.

Lemma sol_q3 : forall a b c, fdiv_rel a b c -> 0 <= b -> 1 <= c -> tdiv_rel (- a) (- b) c.
Proof.
  intros a b c [Hnz Hd] Hb Hc. split; [lia | ].
  rewrite Z.quot_opp_l by lia. rewrite (quot_eq_div b c) by lia.
  rewrite <- Hd. reflexivity.
Qed.

Lemma sol_q4 : forall a b c, fdiv_rel a b c -> 0 <= b -> 1 <= c -> tdiv_rel a (- b) (- c).
Proof.
  intros a b c [Hnz Hd] Hb Hc. split; [lia | ].
  rewrite Z.quot_opp_l by lia. rewrite Z.quot_opp_r by lia.
  rewrite (quot_eq_div b c) by lia. rewrite <- Hd. lia.
Qed.