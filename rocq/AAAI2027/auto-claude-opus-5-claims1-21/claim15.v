(** * Claim 15

    Paper claim:

    "A sound and reductive propagator p_c in I -> I enforces bounds(Z)
     consistency on a constraint c iff for all x in X and v in {l,u} for
     [l,u] = p_c(d)(x), there exists asn in rel(c) such that
     asn(x) = v /\ forall y in X, asn(y) in p_c(d)(y).
     [...] a propagator p_c enforces bounds(Z) iff p_c = [[c]]_I (on bounded
     intervals as bounds(Z) consistency is not defined for infinite
     intervals) [15]."

    This file also sets up the toolbox used by claims 16 to 21: the best
    interval propagator [isem c = alpha_I o [[c]]_x o gamma_I] and the criteria
    for soundness and alpha-completeness. *)

From Stdlib Require Import ZArith List Lia Classical Description.
Import ListNotations.
From Paper Require Import claim1 claim2 claim3 claim4 claim6 claim8 claim9
                          claim10 claim11 claim12.

Open Scope Z_scope.

(** ** The finite set of variables X = {x, y, z} *)

Definition Vlist3 : list Var3 := [Vx; Vy; Vz].

Lemma Vall3 : forall x : Var3, In x Vlist3.
Proof. intros [ | | ]; simpl; auto. Qed.

Definition IDom3 : Type := IDom Var3.

(** ** Extensionality of the interval abstraction *)

Lemma zglb_ext : forall T T', (forall t, T t <-> T' t) -> zglb T = zglb T'.
Proof.
  intros T T' H.
  assert (Hspec' : is_glb zle T (zglb T')).
  { destruct (zglb_spec T') as [H1 H2]. split.
    - intros t Ht. apply H1, H, Ht.
    - intros w Hw. apply H2. intros t Ht. apply Hw, H, Ht. }
  destruct (zinf_glb_uex T) as [g [_ Huniq]].
  transitivity g.
  - symmetry. apply (Huniq (zglb T) (zglb_spec T)).
  - apply (Huniq (zglb T') Hspec').
Qed.

Lemma zlub_ext : forall T T', (forall t, T t <-> T' t) -> zlub T = zlub T'.
Proof.
  intros T T' H.
  assert (Hspec' : is_lub zle T (zlub T')).
  { destruct (zlub_spec T') as [H1 H2]. split.
    - intros t Ht. apply H1, H, Ht.
    - intros w Hw. apply H2. intros t Ht. apply Hw, H, Ht. }
  destruct (zinf_lub_uex T) as [u [_ Huniq]].
  transitivity u.
  - symmetry. apply (Huniq (zlub T) (zlub_spec T)).
  - apply (Huniq (zlub T') Hspec').
Qed.

Lemma alphai_ext : forall S S', (forall v, S v <-> S' v) -> alphai S = alphai S'.
Proof.
  intros S S' H. unfold alphai. f_equal.
  - apply zglb_ext. intros t; split; intros [v [Hv Heq]]; exists v; split;
      solve [ apply H; exact Hv | exact Heq ].
  - apply zlub_ext. intros t; split; intros [v [Hv Heq]]; exists v; split;
      solve [ apply H; exact Hv | exact Heq ].
Qed.

(** A finite bound of the abstraction is attained. *)
Lemma zglb_attained : forall S a, zglb (zembed S) = Fin a -> S a.
Proof.
  intros S a Heq. destruct (classic (S a)) as [H | H]; [ exact H | exfalso ].
  assert (Hlb : zle (Fin (a + 1)) (zglb (zembed S))).
  { apply zglb_greatest. intros t [v [Hv Ht]]. subst t.
    assert (Hle : zle (zglb (zembed S)) (Fin v)) by (apply zglb_lb, zembed_mem, Hv).
    rewrite Heq in Hle. simpl in Hle |- *.
    assert (v <> a) by (intros Hva; subst v; contradiction). lia. }
  rewrite Heq in Hlb. simpl in Hlb. lia.
Qed.

Lemma zlub_attained : forall S b, zlub (zembed S) = Fin b -> S b.
Proof.
  intros S b Heq. destruct (classic (S b)) as [H | H]; [ exact H | exfalso ].
  assert (Hub : zle (zlub (zembed S)) (Fin (b - 1))).
  { apply zlub_least. intros t [v [Hv Ht]]. subst t.
    assert (Hle : zle (Fin v) (zlub (zembed S))) by (apply zlub_ub, zembed_mem, Hv).
    rewrite Heq in Hle. simpl in Hle |- *.
    assert (v <> b) by (intros Hvb; subst v; contradiction). lia. }
  rewrite Heq in Hub. simpl in Hub. lia.
Qed.

(** ** The best interval propagator *)

Definition isem (c : Constr Var3) : IDom3 -> IDom3 :=
  bca alphaIc gammaIc (csem c).

(** The concretisation of an interval domain, spelled out. *)
Lemma gammaIc_charac : forall (d : IDom3) (asn : Asn Var3),
  gammaIc d asn <-> (forall y, gammai (d y) (asn y)).
Proof. intros d asn; split; intros H y; apply H. Qed.

(** The set of values taken by [x] in the solutions of [c] inside [gamma(d)]. *)
Definition solset (c : Constr Var3) (d : IDom3) (x : Var3) : Z -> Prop :=
  fun v => exists asn, gammaIc d asn /\ rel c asn /\ asn x = v.

Lemma isem_charac : forall c d x, isem c d x = alphai (solset c d x).
Proof.
  intros c d x. unfold isem, bca, alphaIc, alphaI, alphax.
  apply alphai_ext. intros v; split.
  - intros [asn [[Hg Hr] Heq]]. exists asn; split; [ exact Hg | split; assumption ].
  - intros [asn [Hg [Hr Heq]]]. exists asn; split; [ split; assumption | exact Heq ].
Qed.

(** *** Soundness criterion *)

Lemma sound_iff : forall c (p : IDom3 -> IDom3),
  sound (@idle Var3) alphaIc gammaIc (csem c) p <->
  (forall d asn, gammaIc d asn -> rel c asn -> gammaIc (p d) asn).
Proof.
  intros c p; split.
  - intros H d asn Hg Hr.
    apply (proj1 (galois_concrete_interval (csem c (gammaIc d)) (p d)) (H d) asn).
    split; assumption.
  - intros H d.
    apply (proj2 (galois_concrete_interval (csem c (gammaIc d)) (p d))).
    intros asn [Hg Hr]. apply H; assumption.
Qed.

Lemma sound_at : forall c (p : IDom3 -> IDom3) d,
  (forall asn, gammaIc d asn -> rel c asn -> gammaIc (p d) asn) ->
  idle (isem c d) (p d).
Proof.
  intros c p d H.
  apply (proj2 (galois_concrete_interval (csem c (gammaIc d)) (p d))).
  intros asn [Hg Hr]. apply H; assumption.
Qed.

(** *** alpha-completeness toolbox *)

Lemma isem_lo_witness : forall c d x asn w,
  gammaIc d asn -> rel c asn -> zle (Fin (asn x)) w ->
  zle (ilo (isem c d x)) w.
Proof.
  intros c d x asn w Hg Hr Hle. rewrite isem_charac. simpl.
  eapply zle_trans; [ | exact Hle ].
  apply zglb_lb. apply zembed_mem. exists asn; split; [ exact Hg | split; [ exact Hr | reflexivity ]].
Qed.

Lemma isem_hi_witness : forall c d x asn w,
  gammaIc d asn -> rel c asn -> zle w (Fin (asn x)) ->
  zle w (ihi (isem c d x)).
Proof.
  intros c d x asn w Hg Hr Hle. rewrite isem_charac. simpl.
  eapply zle_trans; [ exact Hle | ].
  apply zlub_ub. apply zembed_mem. exists asn; split; [ exact Hg | split; [ exact Hr | reflexivity ]].
Qed.

Lemma isem_lo_neginf : forall c d x,
  (forall n : Z, exists asn, gammaIc d asn /\ rel c asn /\ asn x <= n) ->
  ilo (isem c d x) = NegInf.
Proof.
  intros c d x H. rewrite isem_charac. simpl.
  remember (zglb (zembed (solset c d x))) as g eqn:Hg.
  destruct g as [ | m | ]; [ reflexivity | | ].
  - destruct (H (m - 1)) as [asn [Hga [Hr Hle]]].
    exfalso.
    assert (Hlb : zle (Fin m) (Fin (asn x))).
    { rewrite Hg. apply zglb_lb, zembed_mem.
      exists asn; split; [ exact Hga | split; [ exact Hr | reflexivity ]]. }
    simpl in Hlb. lia.
  - destruct (H 0) as [asn [Hga [Hr _]]].
    exfalso.
    assert (Hlb : zle PosInf (Fin (asn x))).
    { rewrite Hg. apply zglb_lb, zembed_mem.
      exists asn; split; [ exact Hga | split; [ exact Hr | reflexivity ]]. }
    simpl in Hlb. exact Hlb.
Qed.

Lemma isem_hi_posinf : forall c d x,
  (forall n : Z, exists asn, gammaIc d asn /\ rel c asn /\ n <= asn x) ->
  ihi (isem c d x) = PosInf.
Proof.
  intros c d x H. rewrite isem_charac. simpl.
  remember (zlub (zembed (solset c d x))) as u eqn:Hu.
  destruct u as [ | m | ]; [ | | reflexivity ].
  - destruct (H 0) as [asn [Hga [Hr _]]].
    exfalso.
    assert (Hub : zle (Fin (asn x)) NegInf).
    { rewrite Hu. apply zlub_ub, zembed_mem.
      exists asn; split; [ exact Hga | split; [ exact Hr | reflexivity ]]. }
    simpl in Hub. exact Hub.
  - destruct (H (m + 1)) as [asn [Hga [Hr Hle]]].
    exfalso.
    assert (Hub : zle (Fin (asn x)) (Fin m)).
    { rewrite Hu. apply zlub_ub, zembed_mem.
      exists asn; split; [ exact Hga | split; [ exact Hr | reflexivity ]]. }
    simpl in Hub. lia.
Qed.

(** A *uniform* criterion for the two bounds, which avoids splitting on whether
    the bound of the propagator is finite or infinite.  To prove that the lower
    bound computed by a propagator is not too large it suffices to exhibit, for
    every integer [m] above it, a solution whose value is at most [m]. *)

Lemma zglb_le_crit : forall T w,
  (forall m : Z, zle w (Fin m) -> exists t, T t /\ zle t (Fin m)) ->
  zle (zglb T) w.
Proof.
  intros T w H. destruct w as [ | k | ].
  - (* w = -oo *)
    assert (Hall : forall m : Z, zle (zglb T) (Fin m)).
    { intros m. destruct (H m I) as [t [Ht Hle]].
      eapply zle_trans; [ apply zglb_lb; exact Ht | exact Hle ]. }
    destruct (zglb T) as [ | p | ] eqn:Hg.
    + exact I.
    + exfalso. specialize (Hall (p - 1)). simpl in Hall. lia.
    + exfalso. specialize (Hall 0). simpl in Hall. exact Hall.
  - (* w = Fin k *)
    destruct (H k (zle_refl (Fin k))) as [t [Ht Hle]].
    eapply zle_trans; [ apply zglb_lb; exact Ht | exact Hle ].
  - apply zle_PosInf.
Qed.

Lemma zlub_ge_crit : forall T w,
  (forall m : Z, zle (Fin m) w -> exists t, T t /\ zle (Fin m) t) ->
  zle w (zlub T).
Proof.
  intros T w H. destruct w as [ | k | ].
  - apply zle_NegInf.
  - destruct (H k (zle_refl (Fin k))) as [t [Ht Hle]].
    eapply zle_trans; [ exact Hle | apply zlub_ub; exact Ht ].
  - assert (Hall : forall m : Z, zle (Fin m) (zlub T)).
    { intros m. destruct (H m I) as [t [Ht Hle]].
      eapply zle_trans; [ exact Hle | apply zlub_ub; exact Ht ]. }
    destruct (zlub T) as [ | p | ] eqn:Hu.
    + exfalso. specialize (Hall 0). simpl in Hall. exact Hall.
    + exfalso. specialize (Hall (p + 1)). simpl in Hall. lia.
    + exact I.
Qed.

Lemma isem_lo_crit : forall c d x w,
  (forall m : Z, zle w (Fin m) ->
     exists asn, gammaIc d asn /\ rel c asn /\ asn x <= m) ->
  zle (ilo (isem c d x)) w.
Proof.
  intros c d x w H. rewrite isem_charac. simpl.
  apply zglb_le_crit. intros m Hm.
  destruct (H m Hm) as [asn [Hg [Hr Hle]]].
  exists (Fin (asn x)). split.
  - apply zembed_mem. exists asn; split; [ exact Hg | split; [ exact Hr | reflexivity ]].
  - simpl. exact Hle.
Qed.

Lemma isem_hi_crit : forall c d x w,
  (forall m : Z, zle (Fin m) w ->
     exists asn, gammaIc d asn /\ rel c asn /\ m <= asn x) ->
  zle w (ihi (isem c d x)).
Proof.
  intros c d x w H. rewrite isem_charac. simpl.
  apply zlub_ge_crit. intros m Hm.
  destruct (H m Hm) as [asn [Hg [Hr Hle]]].
  exists (Fin (asn x)). split.
  - apply zembed_mem. exists asn; split; [ exact Hg | split; [ exact Hr | reflexivity ]].
  - simpl. exact Hle.
Qed.

(** The criterion used repeatedly in claims 16, 17, 20 and 21. *)
Lemma best_criterion : forall c (p : IDom3 -> IDom3) d,
  (forall asn, gammaIc d asn -> rel c asn -> gammaIc (p d) asn) ->
  (isbotI (p d)
   \/ (forall x, ibot (p d x)
                \/ (zle (ilo (isem c d x)) (ilo (p d x))
                    /\ zle (ihi (p d x)) (ihi (isem c d x))))) ->
  eqv (@idle Var3) (isem c d) (p d).
Proof.
  intros c p d Hs Hc. split.
  - apply sound_at; exact Hs.
  - destruct Hc as [Hb | Hc]; [ left; exact Hb | ].
    right. intros x. destruct (Hc x) as [Hb | [H1 H2]].
    + left; exact Hb.
    + right; split; assumption.
Qed.

(** ** Bounds(Z) consistency *)

(** [e] is made of non-empty intervals with finite bounds. *)
Definition finite_nonempty (e : IDom3) : Prop :=
  forall x, exists a b, e x = mkI (Fin a) (Fin b) /\ a <= b.

Lemma finite_nonempty_not_isbotI : forall e, finite_nonempty e -> ~ isbotI e.
Proof.
  intros e H [x Hb]. destruct (H x) as [a [b [Heq Hab]]].
  rewrite Heq in Hb. destruct Hb as [Hb | [Hb | Hb]]; simpl in Hb;
    [ apply Hb; simpl; lia | discriminate | discriminate ].
Qed.

(** The definition of the paper: every bound of every variable is supported by
    a solution of [c] lying inside [e]. *)
Definition bZconsistent (c : Constr Var3) (e : IDom3) : Prop :=
  forall x,
    (exists asn, rel c asn /\ (forall y, gammai (e y) (asn y)) /\ Fin (asn x) = ilo (e x))
    /\ (exists asn, rel c asn /\ (forall y, gammai (e y) (asn y)) /\ Fin (asn x) = ihi (e x)).

(** *** Claim 15 *)
Theorem claim15 : forall c (p : IDom3 -> IDom3) d,
  sound (@idle Var3) alphaIc gammaIc (csem c) p ->
  reductive (@idle Var3) p ->
  (bZconsistent c (p d) <->
   (finite_nonempty (p d) /\ eqv (@idle Var3) (p d) (isem c d))).
Proof.
  intros c p d Hsound Hred. split.
  - (* bounds(Z) consistency implies the propagator is the best one *)
    intros Hbz.
    (* the domain cannot be failed *)
    assert (Hnb : forall y, ~ ibot (p d y)).
    { intros y Hb. destruct (Hbz y) as [[asn [_ [Hin _]]] _].
      exact (gammai_ibot (p d y) Hb (asn y) (Hin y)). }
    (* every solution inside [p d] is a solution inside [d], by reductivity *)
    assert (Hsub : forall asn, (forall y, gammai (p d y) (asn y)) -> gammaIc d asn).
    { intros asn Hin y.
      destruct (Hred d) as [Hbot | Hle].
      - exfalso. destruct Hbot as [y0 Hy0]. exact (Hnb y0 Hy0).
      - destruct (Hle y) as [Hb | Hile]; [ exfalso; exact (Hnb y Hb) | ].
        destruct (Hin y) as [H1 H2]. destruct Hile as [H3 H4]. split.
        + eapply zle_trans; eassumption.
        + eapply zle_trans; eassumption. }
    split.
    + (* finiteness *)
      intros x. destruct (Hbz x) as [[asnl [Hrl [Hinl Heql]]] [asnu [Hru [Hinu Hequ]]]].
      exists (asnl x), (asnu x).
      assert (Hle : asnl x <= asnu x).
      { destruct (Hinl x) as [_ H2]. rewrite <- Hequ in H2. simpl in H2. exact H2. }
      split; [ | exact Hle ].
      destruct (p d x) as [lo hi]; simpl in *. rewrite <- Heql, <- Hequ. reflexivity.
    + split.
      * (* p d [=. isem c d *)
        right. intros x. right.
        destruct (Hbz x) as [[asnl [Hrl [Hinl Heql]]] [asnu [Hru [Hinu Hequ]]]].
        split.
        -- apply (isem_lo_witness c d x asnl); [ apply Hsub; exact Hinl | exact Hrl | ].
           rewrite Heql. apply zle_refl.
        -- apply (isem_hi_witness c d x asnu); [ apply Hsub; exact Hinu | exact Hru | ].
           rewrite Hequ. apply zle_refl.
      * (* isem c d [=. p d, i.e. soundness *)
        apply Hsound.
  - (* conversely *)
    intros [Hfin Heqv].
    assert (Hnb := finite_nonempty_not_isbotI (p d) Hfin).
    (* the two domains are pointwise equal *)
    assert (Hpt : forall x, p d x = isem c d x).
    { destruct (proj1 (eqv_idle_idsim (p d) (isem c d)) Heqv) as [[H1 _] | H];
        [ contradiction | exact H ]. }
    (* every value of [isem c d y] is between the bounds of the solution set *)
    assert (Hmem : forall y v, solset c d y v -> gammai (p d y) v).
    { intros y v Hv. rewrite (Hpt y), isem_charac. split.
      - apply zglb_lb, zembed_mem, Hv.
      - apply zlub_ub, zembed_mem, Hv. }
    intros x. destruct (Hfin x) as [a [b [Heq Hab]]].
    assert (Hlo : ilo (isem c d x) = Fin a) by (rewrite <- Hpt, Heq; reflexivity).
    assert (Hhi : ihi (isem c d x) = Fin b) by (rewrite <- Hpt, Heq; reflexivity).
    rewrite isem_charac in Hlo, Hhi. simpl in Hlo, Hhi.
    apply zglb_attained in Hlo. apply zlub_attained in Hhi.
    split.
    + destruct Hlo as [asn [Hg [Hr Hax]]].
      exists asn. split; [ exact Hr | ]. split.
      * intros y. apply Hmem. exists asn; split; [ exact Hg | split; [ exact Hr | reflexivity ]].
      * rewrite Hax, Heq. reflexivity.
    + destruct Hhi as [asn [Hg [Hr Hax]]].
      exists asn. split; [ exact Hr | ]. split.
      * intros y. apply Hmem. exists asn; split; [ exact Hg | split; [ exact Hr | reflexivity ]].
      * rewrite Hax, Heq. reflexivity.
Qed.
