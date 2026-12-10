(** * Claim 16

    Paper claim:

    "Addition and subtraction propagators are the best propagators [16], but it
     is a well-known fact."

    This file contains the definitions of parts I, II and III of Figure 1
    (arithmetic over Zinf, interval arithmetic, and the addition/subtraction
    propagators), which are reused by claims 17, 18, 20 and 21. *)

From Stdlib Require Import ZArith List Lia Classical Description.
Import ListNotations.
From Paper Require Import claim1 claim2 claim3 claim4 claim6 claim8 claim9
                          claim10 claim11 claim12 claim15.

Open Scope Z_scope.

(** ** Bottom intervals, positively *)

Lemma nibot_iff : forall i,
  ~ ibot i <-> (zle (ilo i) (ihi i) /\ ilo i <> PosInf /\ ihi i <> NegInf).
Proof.
  intros i; split.
  - intros H. destruct (zle_dec (ilo i) (ihi i)) as [Hle | Hle];
      [ | exfalso; apply H; left; exact Hle ].
    split; [ exact Hle | ]. split; intros Heq; apply H;
      [ right; left | right; right ]; exact Heq.
  - intros [H1 [H2 H3]] [Hb | [Hb | Hb]]; contradiction.
Qed.

Lemma ibot_intro : forall i,
  zle (ilo i) (ihi i) -> ilo i <> PosInf -> ihi i <> NegInf -> ~ ibot i.
Proof. intros i H1 H2 H3. apply nibot_iff. split; [ | split ]; assumption. Qed.

(** ** Figure 1, I: arithmetic over Zinf *)

Definition zisneg (x : Zinf) : bool :=
  match x with NegInf => true | Fin a => Z.ltb a 0 | PosInf => false end.

(** [sgne(x,y) = (x < 0) <-> (y < 0)] *)
Definition sgne (x y : Zinf) : bool := Bool.eqb (zisneg x) (zisneg y).

Definition zadd (x y : Zinf) : Zinf :=
  match x with
  | NegInf => NegInf
  | PosInf => PosInf
  | Fin a  => match y with Fin b => Fin (a + b) | _ => y end
  end.

Definition zsub (x y : Zinf) : Zinf :=
  match x with
  | NegInf => NegInf
  | PosInf => PosInf
  | Fin a  => match y with
              | Fin b => Fin (a - b)
              | NegInf => PosInf
              | PosInf => NegInf
              end
  end.

Definition zmul (x y : Zinf) : Zinf :=
  match x, y with
  | Fin a, Fin b => Fin (a * b)
  | Fin a, _ => if Z.eqb a 0 then Fin 0 else if sgne x y then PosInf else NegInf
  | _, Fin b => if Z.eqb b 0 then Fin 0 else if sgne x y then PosInf else NegInf
  | _, _ => if sgne x y then PosInf else NegInf
  end.

(** [floor(x/y)]; the cases are read in the order of the paper, so the two
    infinite denominators take precedence. *)
Definition zfdiv (x y : Zinf) : Zinf :=
  match y with
  | PosInf => if zisneg x then Fin (-1) else Fin 0
  | NegInf => match x with
              | NegInf => Fin 0
              | Fin a => if Z.ltb 0 a then Fin (-1) else Fin 0
              | PosInf => Fin (-1)
              end
  | Fin b => match x with
             | Fin a => Fin (a / b)
             | _ => if Z.ltb 0 b then x else zneg x
             end
  end.

Definition zcdiv (x y : Zinf) : Zinf := zneg (zfdiv (zneg x) y).

(** ** Figure 1, II: interval arithmetic *)

Definition inotin (v : Zinf) (i : Itv) : Prop :=
  ~ zle (ilo i) v \/ ~ zle v (ihi i).

Definition ineg (i : Itv) : Itv := mkI (zneg (ihi i)) (zneg (ilo i)).

Definition iadd (i j : Itv) : Itv :=
  mkI (zadd (ilo i) (ilo j)) (zadd (ihi i) (ihi j)).

Definition isub (i j : Itv) : Itv :=
  mkI (zsub (ilo i) (ihi j)) (zsub (ihi i) (ilo j)).

Definition zmin4 (a b c d : Zinf) : Zinf := zmin (zmin a b) (zmin c d).
Definition zmax4 (a b c d : Zinf) : Zinf := zmax (zmax a b) (zmax c d).

Definition imul (i j : Itv) : Itv :=
  mkI (zmin4 (zmul (ilo i) (ilo j)) (zmul (ilo i) (ihi j))
             (zmul (ihi i) (ilo j)) (zmul (ihi i) (ihi j)))
      (zmax4 (zmul (ilo i) (ilo j)) (zmul (ilo i) (ihi j))
             (zmul (ihi i) (ilo j)) (zmul (ihi i) (ihi j))).

(** ** Elementary facts *)

Lemma zsub_zadd_zneg : forall x y, zsub x y = zadd x (zneg y).
Proof. intros [ | a | ] [ | b | ]; simpl; reflexivity. Qed.

Lemma isub_iadd_ineg : forall i j, isub i j = iadd i (ineg j).
Proof.
  intros [il iu] [jl ju]; unfold isub, iadd, ineg; simpl.
  rewrite !zsub_zadd_zneg. reflexivity.
Qed.

Lemma gammai_charac : forall i v, gammai i v <-> (zle (ilo i) (Fin v) /\ zle (Fin v) (ihi i)).
Proof. intros i v; split; intros H; exact H. Qed.

Lemma imeet_charac : forall i j v, gammai (imeet i j) v <-> (gammai i v /\ gammai j v).
Proof.
  intros i j v; split.
  - intros [H1 H2]. repeat split.
    + eapply zle_trans; [ apply zmax_l | exact H1 ].
    + eapply zle_trans; [ exact H2 | apply zmin_l ].
    + eapply zle_trans; [ apply zmax_r | exact H1 ].
    + eapply zle_trans; [ exact H2 | apply zmin_r ].
  - intros [[H1 H2] [H3 H4]]. split.
    + apply zmax_lub; assumption.
    + apply zmin_glb; assumption.
Qed.

Lemma imeet_l : forall i j v, gammai (imeet i j) v -> gammai i v.
Proof. intros i j v H. destruct (proj1 (imeet_charac i j v) H) as [H1 _]; exact H1. Qed.

Lemma imeet_r : forall i j v, gammai (imeet i j) v -> gammai j v.
Proof. intros i j v H. destruct (proj1 (imeet_charac i j v) H) as [_ H2]; exact H2. Qed.

Lemma ineg_charac : forall j v, gammai (ineg j) v <-> gammai j (- v).
Proof.
  intros [jl ju] v. unfold ineg, gammai; simpl.
  destruct jl as [ | p | ]; destruct ju as [ | q | ]; simpl;
    split; intros [H1 H2]; split; solve [ exact I | tauto | lia ].
Qed.

Lemma ineg_nibot : forall j, ~ ibot j -> ~ ibot (ineg j).
Proof.
  intros j Hj. apply nibot_iff in Hj. destruct Hj as [H1 [H2 H3]].
  apply nibot_iff. unfold ineg; simpl. split; [ | split ].
  - apply zneg_zle2. exact H1.
  - destruct (ihi j); simpl; congruence.
  - destruct (ilo j); simpl; congruence.
Qed.

(** Soundness of interval addition and subtraction. *)

Lemma zadd_lo : forall x y a b, zle x (Fin a) -> zle y (Fin b) -> zle (zadd x y) (Fin (a + b)).
Proof. intros [ | p | ] [ | q | ]; simpl; intros; try tauto; lia. Qed.

Lemma zadd_hi : forall x y a b, zle (Fin a) x -> zle (Fin b) y -> zle (Fin (a + b)) (zadd x y).
Proof. intros [ | p | ] [ | q | ]; simpl; intros; try tauto; lia. Qed.

Lemma gammai_iadd : forall i j a b, gammai i a -> gammai j b -> gammai (iadd i j) (a + b).
Proof.
  intros i j a b [H1 H2] [H3 H4]. split.
  - apply zadd_lo; assumption.
  - apply zadd_hi; assumption.
Qed.

Lemma gammai_isub : forall i j a b, gammai i a -> gammai j b -> gammai (isub i j) (a - b).
Proof.
  intros i j a b Hi Hj. rewrite isub_iadd_ineg.
  replace (a - b) with (a + (- b)) by lia.
  apply gammai_iadd; [ exact Hi | apply ineg_charac; rewrite Z.opp_involutive; exact Hj ].
Qed.

(** Exactness of interval addition: any value in [iadd i j] is a sum. *)

Lemma zsub_from_zadd_lo : forall x y v, zle (zadd x y) (Fin v) -> zle x (zsub (Fin v) y).
Proof. intros [ | p | ] [ | q | ]; simpl; intros; try tauto; lia. Qed.

Lemma zsub_from_zadd_hi : forall x y v, zle (Fin v) (zadd x y) -> zle (zsub (Fin v) y) x.
Proof. intros [ | p | ] [ | q | ]; simpl; intros; try tauto; lia. Qed.

Lemma zsub_antitone : forall v x y, zle x y -> zle (zsub (Fin v) y) (zsub (Fin v) x).
Proof. intros v [ | p | ] [ | q | ]; simpl; intros; try tauto; lia. Qed.

Lemma zsub_notPosInf : forall v y, y <> NegInf -> zsub (Fin v) y <> PosInf.
Proof. intros v [ | q | ]; simpl; intros H; congruence. Qed.

Lemma zsub_notNegInf : forall v y, y <> PosInf -> zsub (Fin v) y <> NegInf.
Proof. intros v [ | q | ]; simpl; intros H; congruence. Qed.

Lemma zmax_notPosInf : forall x y, x <> PosInf -> y <> PosInf -> zmax x y <> PosInf.
Proof. intros [ | p | ] [ | q | ]; simpl; congruence. Qed.

Lemma zmin_notNegInf : forall x y, x <> NegInf -> y <> NegInf -> zmin x y <> NegInf.
Proof. intros [ | p | ] [ | q | ]; simpl; congruence. Qed.

Lemma zle_sub_r : forall a v x, zle (Fin a) (zsub (Fin v) x) -> zle x (Fin (v - a)).
Proof. intros a v [ | q | ]; simpl; intros; try tauto; lia. Qed.

Lemma zle_sub_l : forall a v x, zle (zsub (Fin v) x) (Fin a) -> zle (Fin (v - a)) x.
Proof. intros a v [ | q | ]; simpl; intros; try tauto; lia. Qed.

Lemma sum_witness : forall i j v, ~ ibot i -> ~ ibot j -> gammai (iadd i j) v ->
  exists a b, gammai i a /\ gammai j b /\ v = a + b.
Proof.
  intros i j v Hi Hj [Hv1 Hv2]. simpl in Hv1, Hv2.
  apply nibot_iff in Hi; destruct Hi as [Hi1 [Hi2 Hi3]].
  apply nibot_iff in Hj; destruct Hj as [Hj1 [Hj2 Hj3]].
  set (k := mkI (zmax (ilo i) (zsub (Fin v) (ihi j)))
                (zmin (ihi i) (zsub (Fin v) (ilo j)))).
  assert (Hk : ~ ibot k).
  { apply nibot_iff. unfold k; simpl. split; [ | split ].
    - apply zmax_lub; apply zmin_glb.
      + exact Hi1.
      + apply zsub_from_zadd_lo. exact Hv1.
      + apply zsub_from_zadd_hi. exact Hv2.
      + apply zsub_antitone. exact Hj1.
    - apply zmax_notPosInf; [ exact Hi2 | apply zsub_notPosInf; exact Hj3 ].
    - apply zmin_notNegInf; [ exact Hi3 | apply zsub_notNegInf; exact Hj2 ]. }
  destruct (gammai_nonempty k Hk) as [a [Ha1 Ha2]]. unfold k in Ha1, Ha2; simpl in Ha1, Ha2.
  exists a, (v - a). split; [ | split ].
  - split.
    + eapply zle_trans; [ apply zmax_l | exact Ha1 ].
    + eapply zle_trans; [ exact Ha2 | apply zmin_l ].
  - split.
    + apply zle_sub_r. eapply zle_trans; [ exact Ha2 | apply zmin_r ].
    + apply zle_sub_l. eapply zle_trans; [ apply zmax_r | exact Ha1 ].
  - lia.
Qed.

Lemma sub_witness : forall i j v, ~ ibot i -> ~ ibot j -> gammai (isub i j) v ->
  exists a b, gammai i a /\ gammai j b /\ v = a - b.
Proof.
  intros i j v Hi Hj Hv. rewrite isub_iadd_ineg in Hv.
  destruct (sum_witness i (ineg j) v Hi (ineg_nibot j Hj) Hv) as [a [b [Ha [Hb Heq]]]].
  exists a, (- b). split; [ exact Ha | split ].
  - apply ineg_charac. exact Hb.
  - lia.
Qed.

(** Clamping an interval, used to produce witnesses below/above a given bound. *)

Lemma clamp_lo : forall i m, ~ ibot i -> zle (ilo i) (Fin m) ->
  exists v, gammai i v /\ v <= m.
Proof.
  intros i m Hi Hle. apply nibot_iff in Hi. destruct Hi as [H1 [H2 H3]].
  set (k := mkI (ilo i) (zmin (ihi i) (Fin m))).
  assert (Hk : ~ ibot k).
  { apply nibot_iff; unfold k; simpl. split; [ | split ].
    - apply zmin_glb; assumption.
    - exact H2.
    - apply zmin_notNegInf; [ exact H3 | discriminate ]. }
  destruct (gammai_nonempty k Hk) as [v [Hv1 Hv2]]. unfold k in Hv1, Hv2; simpl in Hv1, Hv2.
  exists v. split.
  - split; [ exact Hv1 | eapply zle_trans; [ exact Hv2 | apply zmin_l ]].
  - assert (Hm : zle (Fin v) (Fin m)) by (eapply zle_trans; [ exact Hv2 | apply zmin_r ]).
    simpl in Hm; exact Hm.
Qed.

Lemma clamp_hi : forall i m, ~ ibot i -> zle (Fin m) (ihi i) ->
  exists v, gammai i v /\ m <= v.
Proof.
  intros i m Hi Hle. apply nibot_iff in Hi. destruct Hi as [H1 [H2 H3]].
  set (k := mkI (zmax (ilo i) (Fin m)) (ihi i)).
  assert (Hk : ~ ibot k).
  { apply nibot_iff; unfold k; simpl. split; [ | split ].
    - apply zmax_lub; assumption.
    - apply zmax_notPosInf; [ exact H2 | discriminate ].
    - exact H3. }
  destruct (gammai_nonempty k Hk) as [v [Hv1 Hv2]]. unfold k in Hv1, Hv2; simpl in Hv1, Hv2.
  exists v. split.
  - split; [ eapply zle_trans; [ apply zmax_l | exact Hv1 ] | exact Hv2 ].
  - assert (Hm : zle (Fin m) (Fin v)) by (eapply zle_trans; [ apply zmax_r | exact Hv1 ]).
    simpl in Hm; exact Hm.
Qed.

(** ** Figure 1, III: the propagators *)

Definition setv (d : IDom3) (x : Var3) (i : Itv) : IDom3 :=
  fun y => if Var3_eq_dec x y then i else d y.

Lemma setv_eq : forall d x i, setv d x i x = i.
Proof. intros d x i. unfold setv. destruct (Var3_eq_dec x x); congruence. Qed.

Lemma setv_neq : forall d x y i, x <> y -> setv d x i y = d y.
Proof. intros d x y i H. unfold setv. destruct (Var3_eq_dec x y); congruence. Qed.

(** [d(x) <- E] followed by the continuation [k]: if the updated interval is
    empty, the current domain is returned immediately. *)
Definition upd (d : IDom3) (x : Var3) (e : Itv) (k : IDom3 -> IDom3) : IDom3 :=
  if ibot_dec (imeet (d x) e)
  then setv d x (imeet (d x) e)
  else k (setv d x (imeet (d x) e)).

Lemma gammaIc_setv : forall (d : IDom3) x i asn,
  gammaIc d asn -> gammai i (asn x) -> gammaIc (setv d x i) asn.
Proof.
  intros d x i asn Hd Hi y. change (gammai (setv d x i y) (asn y)).
  destruct (Var3_eq_dec x y) as [Heq | Hne].
  - subst y. rewrite setv_eq. exact Hi.
  - rewrite setv_neq by exact Hne. apply Hd.
Qed.

Lemma upd_sound : forall d x e k asn,
  gammaIc d asn -> gammai e (asn x) ->
  (forall d', gammaIc d' asn -> gammaIc (k d') asn) ->
  gammaIc (upd d x e k) asn.
Proof.
  intros d x e k asn Hd He Hk.
  assert (Hd' : gammaIc (setv d x (imeet (d x) e)) asn).
  { apply gammaIc_setv; [ exact Hd | ].
    apply imeet_charac. split; [ apply Hd | exact He ]. }
  unfold upd. destruct (ibot_dec (imeet (d x) e)); [ exact Hd' | apply Hk; exact Hd' ].
Qed.

Lemma setv_isbotI : forall d x i, ibot i -> isbotI (setv d x i).
Proof. intros d x i H. exists x. rewrite setv_eq. exact H. Qed.

(** The addition propagator of Figure 1. *)
Definition padd (d : IDom3) : IDom3 :=
  upd d  Vx (iadd (d  Vy) (d  Vz)) (fun d1 =>
  upd d1 Vy (isub (d1 Vx) (d1 Vz)) (fun d2 =>
  upd d2 Vz (isub (d2 Vx) (d2 Vy)) (fun d3 => d3))).

Definition cadd : Constr Var3 := mkConstr Vx Vy Vz OAdd.
Definition csub : Constr Var3 := mkConstr Vx Vy Vz OSub.

Lemma rel_cadd : forall asn, rel cadd asn <-> asn Vx = asn Vy + asn Vz.
Proof.
  intros asn; split.
  - intros [_ H]; exact H.
  - intros H; split; [ left; reflexivity | exact H ].
Qed.

Lemma rel_csub : forall asn, rel csub asn <-> asn Vx = asn Vy - asn Vz.
Proof.
  intros asn; split.
  - intros [_ H]; exact H.
  - intros H; split; [ left; reflexivity | exact H ].
Qed.

(** *** Soundness of [padd] *)

Lemma padd_sound_at : forall d asn,
  gammaIc d asn -> rel cadd asn -> gammaIc (padd d) asn.
Proof.
  intros d asn Hd Hr. apply rel_cadd in Hr.
  unfold padd. apply upd_sound.
  - exact Hd.
  - rewrite Hr. apply gammai_iadd; apply Hd.
  - intros d1 Hd1. apply upd_sound.
    + exact Hd1.
    + replace (asn Vy) with (asn Vx - asn Vz) by lia.
      apply gammai_isub; apply Hd1.
    + intros d2 Hd2. apply upd_sound.
      * exact Hd2.
      * replace (asn Vz) with (asn Vx - asn Vy) by lia.
        apply gammai_isub; apply Hd2.
      * intros d3 Hd3; exact Hd3.
Qed.

(** *** Auxiliary facts for the completeness proof *)

Lemma imeet_ibot_l : forall i j, ibot i -> ibot (imeet i j).
Proof.
  intros i j Hb. destruct Hb as [Hb | [Hb | Hb]].
  - left. intros Hle. apply Hb. eapply zle_trans; [ apply zmax_l | ].
    eapply zle_trans; [ exact Hle | apply zmin_l ].
  - right; left. unfold imeet; simpl. rewrite Hb. destruct (ilo j); reflexivity.
  - right; right. unfold imeet; simpl. rewrite Hb. destruct (ihi j); reflexivity.
Qed.

Lemma imeet_nibot_l : forall i j, ~ ibot (imeet i j) -> ~ ibot i.
Proof. intros i j H Hb. apply H. apply imeet_ibot_l. exact Hb. Qed.

Lemma gammaIc_asn3 : forall (d : IDom3) a b c,
  gammai (d Vx) a -> gammai (d Vy) b -> gammai (d Vz) c ->
  gammaIc d (asn3 a b c).
Proof. intros d a b c H1 H2 H3 [ | | ]; assumption. Qed.

Lemma upd_cases : forall (P : IDom3 -> Prop) d x e k,
  (ibot (imeet (d x) e) -> P (setv d x (imeet (d x) e))) ->
  (~ ibot (imeet (d x) e) -> P (k (setv d x (imeet (d x) e)))) ->
  P (upd d x e k).
Proof.
  intros P d x e k H1 H2. unfold upd.
  destruct (ibot_dec (imeet (d x) e)); [ apply H1 | apply H2 ]; assumption.
Qed.

(** Rewriting rules for the three variables. *)
Lemma setv_xx : forall d i, setv d Vx i Vx = i. Proof. intros; apply setv_eq. Qed.
Lemma setv_yy : forall d i, setv d Vy i Vy = i. Proof. intros; apply setv_eq. Qed.
Lemma setv_zz : forall d i, setv d Vz i Vz = i. Proof. intros; apply setv_eq. Qed.
Lemma setv_xy : forall d i, setv d Vx i Vy = d Vy. Proof. intros; apply setv_neq; discriminate. Qed.
Lemma setv_xz : forall d i, setv d Vx i Vz = d Vz. Proof. intros; apply setv_neq; discriminate. Qed.
Lemma setv_yx : forall d i, setv d Vy i Vx = d Vx. Proof. intros; apply setv_neq; discriminate. Qed.
Lemma setv_yz : forall d i, setv d Vy i Vz = d Vz. Proof. intros; apply setv_neq; discriminate. Qed.
Lemma setv_zx : forall d i, setv d Vz i Vx = d Vx. Proof. intros; apply setv_neq; discriminate. Qed.
Lemma setv_zy : forall d i, setv d Vz i Vy = d Vy. Proof. intros; apply setv_neq; discriminate. Qed.

#[export] Hint Rewrite setv_xx setv_yy setv_zz setv_xy setv_xz setv_yx setv_yz
                       setv_zx setv_zy : setvdb.

(** *** The three intervals computed by [padd] *)

Definition paddX (d : IDom3) : Itv := imeet (d Vx) (iadd (d Vy) (d Vz)).
Definition paddY (d : IDom3) : Itv := imeet (d Vy) (isub (paddX d) (d Vz)).
Definition paddZ (d : IDom3) : Itv := imeet (d Vz) (isub (paddX d) (paddY d)).

Lemma padd_spec : forall d,
  isbotI (padd d)
  \/ (~ ibot (paddX d) /\ ~ ibot (paddY d) /\ ~ ibot (paddZ d)
      /\ padd d Vx = paddX d /\ padd d Vy = paddY d /\ padd d Vz = paddZ d).
Proof.
  intros d. unfold padd, upd, paddX, paddY, paddZ.
  destruct (ibot_dec (imeet (d Vx) (iadd (d Vy) (d Vz)))) as [HX | HX].
  { left. apply setv_isbotI. exact HX. }
  cbn beta. autorewrite with setvdb.
  destruct (ibot_dec (imeet (d Vy) (isub (imeet (d Vx) (iadd (d Vy) (d Vz))) (d Vz))))
    as [HY | HY].
  { left. apply setv_isbotI. exact HY. }
  cbn beta. autorewrite with setvdb.
  destruct (ibot_dec (imeet (d Vz)
      (isub (imeet (d Vx) (iadd (d Vy) (d Vz)))
            (imeet (d Vy) (isub (imeet (d Vx) (iadd (d Vy) (d Vz))) (d Vz)))))) as [HZ | HZ].
  { left. apply setv_isbotI. exact HZ. }
  cbn beta. autorewrite with setvdb.
  right. repeat split; assumption.
Qed.

(** *** Claim 16, addition *)

Theorem claim16_add : forall d, eqv (@idle Var3) (isem cadd d) (padd d).
Proof.
  intros d. apply best_criterion; [ apply padd_sound_at | ].
  destruct (padd_spec d) as [Hb | [HX [HY [HZ [Ex [Ey Ez]]]]]]; [ left; exact Hb | ].
  right. intros x. right.
  assert (HX0 : ~ ibot (d Vx)) by (apply (imeet_nibot_l (d Vx) (iadd (d Vy) (d Vz))); exact HX).
  assert (HY0 : ~ ibot (d Vy)) by (apply (imeet_nibot_l (d Vy) (isub (paddX d) (d Vz))); exact HY).
  assert (HZ0 : ~ ibot (d Vz)) by (apply (imeet_nibot_l (d Vz) (isub (paddX d) (paddY d))); exact HZ).
  destruct x.
  - rewrite Ex. split.
    + apply isem_lo_crit. intros m Hm.
      destruct (clamp_lo (paddX d) m HX Hm) as [a [Ha Ham]].
      destruct (sum_witness (d Vy) (d Vz) a HY0 HZ0 (imeet_r _ _ _ Ha))
        as [b [c [Hb1 [Hc1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3; [ apply (imeet_l _ _ _ Ha) | exact Hb1 | exact Hc1 ] | ].
      split; [ apply rel_cadd; simpl; exact Heq | simpl; exact Ham ].
    + apply isem_hi_crit. intros m Hm.
      destruct (clamp_hi (paddX d) m HX Hm) as [a [Ha Ham]].
      destruct (sum_witness (d Vy) (d Vz) a HY0 HZ0 (imeet_r _ _ _ Ha))
        as [b [c [Hb1 [Hc1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3; [ apply (imeet_l _ _ _ Ha) | exact Hb1 | exact Hc1 ] | ].
      split; [ apply rel_cadd; simpl; exact Heq | simpl; exact Ham ].
  - rewrite Ey. split.
    + apply isem_lo_crit. intros m Hm.
      destruct (clamp_lo (paddY d) m HY Hm) as [b [Hb Hbm]].
      destruct (sub_witness (paddX d) (d Vz) b HX HZ0 (imeet_r _ _ _ Hb))
        as [a [c [Ha1 [Hc1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3;
          [ apply (imeet_l _ _ _ Ha1) | apply (imeet_l _ _ _ Hb) | exact Hc1 ] | ].
      split; [ apply rel_cadd; simpl; lia | simpl; exact Hbm ].
    + apply isem_hi_crit. intros m Hm.
      destruct (clamp_hi (paddY d) m HY Hm) as [b [Hb Hbm]].
      destruct (sub_witness (paddX d) (d Vz) b HX HZ0 (imeet_r _ _ _ Hb))
        as [a [c [Ha1 [Hc1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3;
          [ apply (imeet_l _ _ _ Ha1) | apply (imeet_l _ _ _ Hb) | exact Hc1 ] | ].
      split; [ apply rel_cadd; simpl; lia | simpl; exact Hbm ].
  - rewrite Ez. split.
    + apply isem_lo_crit. intros m Hm.
      destruct (clamp_lo (paddZ d) m HZ Hm) as [c [Hc Hcm]].
      destruct (sub_witness (paddX d) (paddY d) c HX HY (imeet_r _ _ _ Hc))
        as [a [b [Ha1 [Hb1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3;
          [ apply (imeet_l _ _ _ Ha1) | apply (imeet_l _ _ _ Hb1) | apply (imeet_l _ _ _ Hc) ] | ].
      split; [ apply rel_cadd; simpl; lia | simpl; exact Hcm ].
    + apply isem_hi_crit. intros m Hm.
      destruct (clamp_hi (paddZ d) m HZ Hm) as [c [Hc Hcm]].
      destruct (sub_witness (paddX d) (paddY d) c HX HY (imeet_r _ _ _ Hc))
        as [a [b [Ha1 [Hb1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3;
          [ apply (imeet_l _ _ _ Ha1) | apply (imeet_l _ _ _ Hb1) | apply (imeet_l _ _ _ Hc) ] | ].
      split; [ apply rel_cadd; simpl; lia | simpl; exact Hcm ].
Qed.

(** ** The subtraction propagator

    The paper defines [ [[x = y - z]] = [[y = x + z]] ], i.e. it is the very
    same algorithm with the roles of [x] and [y] exchanged. *)

Definition psub (d : IDom3) : IDom3 :=
  upd d  Vy (iadd (d  Vx) (d  Vz)) (fun d1 =>
  upd d1 Vx (isub (d1 Vy) (d1 Vz)) (fun d2 =>
  upd d2 Vz (isub (d2 Vy) (d2 Vx)) (fun d3 => d3))).

Definition psubY (d : IDom3) : Itv := imeet (d Vy) (iadd (d Vx) (d Vz)).
Definition psubX (d : IDom3) : Itv := imeet (d Vx) (isub (psubY d) (d Vz)).
Definition psubZ (d : IDom3) : Itv := imeet (d Vz) (isub (psubY d) (psubX d)).

Lemma psub_spec : forall d,
  isbotI (psub d)
  \/ (~ ibot (psubX d) /\ ~ ibot (psubY d) /\ ~ ibot (psubZ d)
      /\ psub d Vx = psubX d /\ psub d Vy = psubY d /\ psub d Vz = psubZ d).
Proof.
  intros d. unfold psub, upd, psubX, psubY, psubZ.
  destruct (ibot_dec (imeet (d Vy) (iadd (d Vx) (d Vz)))) as [HY | HY].
  { left. apply setv_isbotI. exact HY. }
  cbn beta. autorewrite with setvdb.
  destruct (ibot_dec (imeet (d Vx) (isub (imeet (d Vy) (iadd (d Vx) (d Vz))) (d Vz))))
    as [HX | HX].
  { left. apply setv_isbotI. exact HX. }
  cbn beta. autorewrite with setvdb.
  destruct (ibot_dec (imeet (d Vz)
      (isub (imeet (d Vy) (iadd (d Vx) (d Vz)))
            (imeet (d Vx) (isub (imeet (d Vy) (iadd (d Vx) (d Vz))) (d Vz)))))) as [HZ | HZ].
  { left. apply setv_isbotI. exact HZ. }
  cbn beta. autorewrite with setvdb.
  right. repeat split; assumption.
Qed.

Lemma psub_sound_at : forall d asn,
  gammaIc d asn -> rel csub asn -> gammaIc (psub d) asn.
Proof.
  intros d asn Hd Hr. apply rel_csub in Hr.
  unfold psub. apply upd_sound.
  - exact Hd.
  - replace (asn Vy) with (asn Vx + asn Vz) by lia.
    apply gammai_iadd; apply Hd.
  - intros d1 Hd1. apply upd_sound.
    + exact Hd1.
    + rewrite Hr. apply gammai_isub; apply Hd1.
    + intros d2 Hd2. apply upd_sound.
      * exact Hd2.
      * replace (asn Vz) with (asn Vy - asn Vx) by lia.
        apply gammai_isub; apply Hd2.
      * intros d3 Hd3; exact Hd3.
Qed.

(** *** Claim 16, subtraction *)

Theorem claim16_sub : forall d, eqv (@idle Var3) (isem csub d) (psub d).
Proof.
  intros d. apply best_criterion; [ apply psub_sound_at | ].
  destruct (psub_spec d) as [Hb | [HX [HY [HZ [Ex [Ey Ez]]]]]]; [ left; exact Hb | ].
  right. intros x. right.
  assert (HX0 : ~ ibot (d Vx)) by (apply (imeet_nibot_l (d Vx) (isub (psubY d) (d Vz))); exact HX).
  assert (HY0 : ~ ibot (d Vy)) by (apply (imeet_nibot_l (d Vy) (iadd (d Vx) (d Vz))); exact HY).
  assert (HZ0 : ~ ibot (d Vz)) by (apply (imeet_nibot_l (d Vz) (isub (psubY d) (psubX d))); exact HZ).
  destruct x.
  - rewrite Ex. split.
    + apply isem_lo_crit. intros m Hm.
      destruct (clamp_lo (psubX d) m HX Hm) as [a [Ha Ham]].
      destruct (sub_witness (psubY d) (d Vz) a HY HZ0 (imeet_r _ _ _ Ha))
        as [b [c [Hb1 [Hc1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3;
          [ apply (imeet_l _ _ _ Ha) | apply (imeet_l _ _ _ Hb1) | exact Hc1 ] | ].
      split; [ apply rel_csub; simpl; lia | simpl; exact Ham ].
    + apply isem_hi_crit. intros m Hm.
      destruct (clamp_hi (psubX d) m HX Hm) as [a [Ha Ham]].
      destruct (sub_witness (psubY d) (d Vz) a HY HZ0 (imeet_r _ _ _ Ha))
        as [b [c [Hb1 [Hc1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3;
          [ apply (imeet_l _ _ _ Ha) | apply (imeet_l _ _ _ Hb1) | exact Hc1 ] | ].
      split; [ apply rel_csub; simpl; lia | simpl; exact Ham ].
  - rewrite Ey. split.
    + apply isem_lo_crit. intros m Hm.
      destruct (clamp_lo (psubY d) m HY Hm) as [b [Hb Hbm]].
      destruct (sum_witness (d Vx) (d Vz) b HX0 HZ0 (imeet_r _ _ _ Hb))
        as [a [c [Ha1 [Hc1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3; [ exact Ha1 | apply (imeet_l _ _ _ Hb) | exact Hc1 ] | ].
      split; [ apply rel_csub; simpl; lia | simpl; exact Hbm ].
    + apply isem_hi_crit. intros m Hm.
      destruct (clamp_hi (psubY d) m HY Hm) as [b [Hb Hbm]].
      destruct (sum_witness (d Vx) (d Vz) b HX0 HZ0 (imeet_r _ _ _ Hb))
        as [a [c [Ha1 [Hc1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3; [ exact Ha1 | apply (imeet_l _ _ _ Hb) | exact Hc1 ] | ].
      split; [ apply rel_csub; simpl; lia | simpl; exact Hbm ].
  - rewrite Ez. split.
    + apply isem_lo_crit. intros m Hm.
      destruct (clamp_lo (psubZ d) m HZ Hm) as [c [Hc Hcm]].
      destruct (sub_witness (psubY d) (psubX d) c HY HX (imeet_r _ _ _ Hc))
        as [b [a [Hb1 [Ha1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3;
          [ apply (imeet_l _ _ _ Ha1) | apply (imeet_l _ _ _ Hb1) | apply (imeet_l _ _ _ Hc) ] | ].
      split; [ apply rel_csub; simpl; lia | simpl; exact Hcm ].
    + apply isem_hi_crit. intros m Hm.
      destruct (clamp_hi (psubZ d) m HZ Hm) as [c [Hc Hcm]].
      destruct (sub_witness (psubY d) (psubX d) c HY HX (imeet_r _ _ _ Hc))
        as [b [a [Hb1 [Ha1 Heq]]]].
      exists (asn3 a b c). split;
        [ apply gammaIc_asn3;
          [ apply (imeet_l _ _ _ Ha1) | apply (imeet_l _ _ _ Hb1) | apply (imeet_l _ _ _ Hc) ] | ].
      split; [ apply rel_csub; simpl; lia | simpl; exact Hcm ].
Qed.

(** *** Claim 16 *)
Theorem claim16 :
  best (@idle Var3) alphaIc gammaIc (csem cadd) padd
  /\ best (@idle Var3) alphaIc gammaIc (csem csub) psub.
Proof.
  split; intros d; [ apply claim16_add | apply claim16_sub ].
Qed.
