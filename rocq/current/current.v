(** * Autoformalization of Interval Bound Propagation over Integers

    Rocq development accompanying the paper.  Each claim marked
    [\autorocq] in the paper is proved below; the corresponding
    theorem is annotated with a comment [(* [claim N] *)]. *)

From Stdlib Require Import ZArith Lia Bool List.
From Stdlib Require Import Classical ClassicalEpsilon.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(** * Part 1: extended integers [Z^oo] *)

Inductive zinf : Type := Fin (n : Z) | PInf | NInf.

Definition zle (a b : zinf) : Prop :=
  match a, b with
  | NInf, _ => True
  | _, PInf => True
  | Fin x, Fin y => x <= y
  | _, _ => False
  end.
Arguments zle : simpl never.

Definition zleb (a b : zinf) : bool :=
  match a, b with
  | NInf, _ => true
  | _, PInf => true
  | Fin x, Fin y => x <=? y
  | _, _ => false
  end.

Definition zltb (a b : zinf) : bool := negb (zleb b a).
Definition zeqb (a b : zinf) : bool := zleb a b && zleb b a.

Definition zmin (a b : zinf) : zinf := if zleb a b then a else b.
Definition zmax (a b : zinf) : zinf := if zleb a b then b else a.

(** Arithmetic over [Z^oo] (Figure 1-I). *)
Definition zneg (a : zinf) : zinf :=
  match a with Fin x => Fin (- x) | PInf => NInf | NInf => PInf end.

Definition zadd (a b : zinf) : zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x + y)
  | Fin _, _ => b
  | _, _ => a
  end.

Definition zsub (a b : zinf) : zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x - y)
  | Fin _, _ => zneg b
  | _, _ => a
  end.

Definition is_zero (a : zinf) : bool :=
  match a with Fin x => x =? 0 | _ => false end.

(** [a < 0] *)
Definition zneg_sign (a : zinf) : bool := zltb a (Fin 0).

(** [sgne(x,y)]: test if signs are identical. *)
Definition sgne (a b : zinf) : bool := Bool.eqb (zneg_sign a) (zneg_sign b).

Definition zmul (a b : zinf) : zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x * y)
  | _, _ => if is_zero a || is_zero b then Fin 0
            else if sgne a b then PInf else NInf
  end.

(** Floor of the division. *)
Definition zfloor (a b : zinf) : zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x / y)
  | _, PInf => if zltb a (Fin 0) then Fin (-1) else Fin 0
  | _, NInf => if zltb (Fin 0) a then Fin (-1) else Fin 0
  | _, Fin y => if 0 <? y then a else zneg a
  end.

(** Ceiling of the division. *)
Definition zceil (a b : zinf) : zinf := zneg (zfloor (zneg a) b).

(* ------------------------------------------------------------------ *)
(** ** Tactics *)

Ltac zb := repeat (rewrite ?andb_true_iff, ?orb_true_iff, ?negb_true_iff,
                     ?andb_false_iff, ?orb_false_iff, ?negb_false_iff,
                     ?Z.leb_le, ?Z.leb_gt, ?Z.ltb_lt, ?Z.ltb_ge,
                     ?Z.eqb_eq, ?Z.eqb_neq in *).

Ltac bdestr := repeat match goal with
  | |- context [if ?b then _ else _] => destruct b eqn:?
  | H : context [if ?b then _ else _] |- _ => destruct b eqn:?
  end.

Ltac zdestr := repeat match goal with
  | a : zinf |- _ => destruct a
  end.

Ltac zs := unfold zle in *; simpl in *.

Ltac zcrush :=
  zdestr; zs; bdestr; zb; zs; zb;
  try tauto; try discriminate; try lia.

(* ------------------------------------------------------------------ *)
(** ** Order lemmas *)

Lemma zleb_spec (a b : zinf) : zleb a b = true <-> zle a b.
Proof. destruct a, b; zs; zb; tauto || (split; intros; (discriminate || tauto)). Qed.

Lemma zleb_false (a b : zinf) : zleb a b = false <-> ~ zle a b.
Proof. rewrite <- zleb_spec. destruct (zleb a b); split; intros; congruence. Qed.

Lemma zle_refl (a : zinf) : zle a a.
Proof. destruct a; zs; auto; lia. Qed.

Lemma zle_trans (a b c : zinf) : zle a b -> zle b c -> zle a c.
Proof. destruct a, b, c; zs; auto; try tauto; lia. Qed.

Lemma zle_antisym (a b : zinf) : zle a b -> zle b a -> a = b.
Proof. destruct a, b; zs; try tauto; intros; f_equal; lia. Qed.

Lemma zle_total (a b : zinf) : zle a b \/ zle b a.
Proof. destruct a, b; zs; auto; lia. Qed.

Lemma zle_fin (a b : Z) : zle (Fin a) (Fin b) <-> a <= b.
Proof. reflexivity. Qed.

Lemma zle_ninf (a : zinf) : zle NInf a.
Proof. destruct a; exact I. Qed.

Lemma zle_pinf (a : zinf) : zle a PInf.
Proof. destruct a; exact I. Qed.

Lemma zle_not (a b : zinf) : ~ zle a b -> zle b a.
Proof. destruct (zle_total a b); tauto. Qed.

Lemma zltb_spec (a b : zinf) : zltb a b = true <-> ~ zle b a.
Proof. unfold zltb. rewrite negb_true_iff, zleb_false. tauto. Qed.

Lemma zltb_false (a b : zinf) : zltb a b = false <-> zle b a.
Proof. unfold zltb. rewrite negb_false_iff, zleb_spec. tauto. Qed.

Lemma zmin_le_iff (a b c : zinf) : zle (zmin a b) c <-> zle a c \/ zle b c.
Proof.
  unfold zmin. destruct (zleb a b) eqn:E.
  - apply zleb_spec in E. split; [tauto|]. intros [H|H]; auto. eapply zle_trans; eauto.
  - apply zleb_false, zle_not in E. split; [tauto|]. intros [H|H]; auto. eapply zle_trans; eauto.
Qed.

Lemma zle_min_iff (a b c : zinf) : zle c (zmin a b) <-> zle c a /\ zle c b.
Proof.
  unfold zmin. destruct (zleb a b) eqn:E.
  - apply zleb_spec in E. split; [|tauto]. intros H; split; auto. eapply zle_trans; eauto.
  - apply zleb_false, zle_not in E. split; [|tauto]. intros H; split; auto. eapply zle_trans; eauto.
Qed.

Lemma zle_max_iff (a b c : zinf) : zle c (zmax a b) <-> zle c a \/ zle c b.
Proof.
  unfold zmax. destruct (zleb a b) eqn:E.
  - apply zleb_spec in E. split; [tauto|]. intros [H|H]; auto. eapply zle_trans; eauto.
  - apply zleb_false, zle_not in E. split; [tauto|]. intros [H|H]; auto. eapply zle_trans; eauto.
Qed.

Lemma zmax_le_iff (a b c : zinf) : zle (zmax a b) c <-> zle a c /\ zle b c.
Proof.
  unfold zmax. destruct (zleb a b) eqn:E.
  - apply zleb_spec in E. split; [|tauto]. intros H; split; auto. eapply zle_trans; eauto.
  - apply zleb_false, zle_not in E. split; [|tauto]. intros H; split; auto. eapply zle_trans; eauto.
Qed.

Lemma zneg_involutive (a : zinf) : zneg (zneg a) = a.
Proof. destruct a; simpl; auto. f_equal; lia. Qed.

Lemma zle_neg (a b : zinf) : zle (zneg a) (zneg b) <-> zle b a.
Proof. destruct a, b; zs; try tauto; lia. Qed.

Lemma zle_neg_l (a : zinf) (v : Z) : zle (zneg a) (Fin v) <-> zle (Fin (- v)) a.
Proof. destruct a; zs; try tauto; lia. Qed.

Lemma zle_neg_r (a : zinf) (v : Z) : zle (Fin v) (zneg a) <-> zle a (Fin (- v)).
Proof. destruct a; zs; try tauto; lia. Qed.

(* ------------------------------------------------------------------ *)
(** * Part 2: intervals *)

Definition itv : Type := (zinf * zinf)%type.

Definition is_pinf (a : zinf) : bool := match a with PInf => true | _ => false end.
Definition is_ninf (a : zinf) : bool := match a with NInf => true | _ => false end.

(** [isbot([l,u]) = l > u \/ l = oo \/ u = -oo] *)
Definition isbot (i : itv) : bool :=
  zltb (snd i) (fst i) || is_pinf (fst i) || is_ninf (snd i).

(** Concretization of an interval: integer membership. *)
Definition mem (v : Z) (i : itv) : Prop := zle (fst i) (Fin v) /\ zle (Fin v) (snd i).

Definition ibot : itv := (PInf, NInf).
Definition itop : itv := (NInf, PInf).

Definition pick (i : itv) : Z :=
  match fst i with
  | Fin n => n
  | _ => match snd i with Fin n => n | _ => 0 end
  end.

Lemma isbot_false_iff (i : itv) : isbot i = false <-> exists v, mem v i.
Proof.
  destruct i as [l u]; unfold isbot, mem, zltb; simpl. split.
  - intros H. destruct l, u; zs; zb; try discriminate.
    all: try (exists n; lia). all: try (exists n0; lia). all: try (exists 0; tauto).
  - intros [v [H1 H2]]. destruct l, u; zs; zb; try tauto; try lia.
Qed.

Lemma isbot_true_iff (i : itv) : isbot i = true <-> forall v, ~ mem v i.
Proof.
  split.
  - intros H v Hv. assert (isbot i = false) by (apply isbot_false_iff; eauto). congruence.
  - intros H. destruct (isbot i) eqn:E; auto. apply isbot_false_iff in E.
    destruct E as [v Hv]. exfalso; eapply H; eauto.
Qed.

Lemma pick_mem (i : itv) : isbot i = false -> mem (pick i) i.
Proof.
  destruct i as [l u]; unfold isbot, mem, pick, zltb; simpl.
  destruct l, u; zs; zb; intros; try discriminate; try tauto; lia.
Qed.

Lemma mem_conv (a b c : Z) (i : itv) :
  mem a i -> mem b i -> a <= c -> c <= b -> mem c i.
Proof.
  destruct i as [l u]; unfold mem; simpl. intros [H1 H2] [H3 H4] H5 H6.
  destruct l, u; zs; try tauto; lia.
Qed.

Lemma mem_below (i : itv) (v : Z) :
  isbot i = false -> zle (fst i) (Fin v) -> exists w, mem w i /\ w <= v.
Proof.
  destruct i as [l u]; unfold isbot, mem, zltb; simpl. intros Hb Hl.
  destruct (zle_total (Fin v) u) as [Hu|Hu].
  - exists v; split; [split|]; auto; lia.
  - destruct u as [b| |]; zs; try tauto.
    + exists b. split; [split|]; zs; auto; try lia.
      destruct l; zs; zb; auto; try discriminate; lia.
    + destruct l; zs; discriminate.
Qed.

Lemma mem_above (i : itv) (v : Z) :
  isbot i = false -> zle (Fin v) (snd i) -> exists w, mem w i /\ v <= w.
Proof.
  destruct i as [l u]; unfold isbot, mem, zltb; simpl. intros Hb Hu.
  destruct (zle_total l (Fin v)) as [Hl|Hl].
  - exists v; split; [split|]; auto; lia.
  - destruct l as [a| |]; zs; try tauto.
    + exists a. split; [split|]; zs; auto; try lia.
      destruct u; zs; zb; auto; try discriminate; lia.
    + destruct u; zs; discriminate.
Qed.

(** If the lower bound is [-oo], arbitrarily small members exist. *)
Lemma mem_below_ninf (i : itv) (v : Z) :
  isbot i = false -> fst i = NInf -> exists w, mem w i /\ w <= v.
Proof. intros Hb Hl. apply mem_below; auto. rewrite Hl; apply zle_ninf. Qed.

Lemma mem_above_pinf (i : itv) (v : Z) :
  isbot i = false -> snd i = PInf -> exists w, mem w i /\ v <= w.
Proof. intros Hb Hl. apply mem_above; auto. rewrite Hl; apply zle_pinf. Qed.

Lemma mem_fst (i : itv) (a : Z) : isbot i = false -> fst i = Fin a -> mem a i.
Proof.
  destruct i as [l u]; unfold isbot, mem, zltb; simpl. intros Hb Hl; subst.
  split; zs; [lia|]. destruct u; zs; zb; auto; try discriminate; lia.
Qed.

Lemma mem_snd (i : itv) (a : Z) : isbot i = false -> snd i = Fin a -> mem a i.
Proof.
  destruct i as [l u]; unfold isbot, mem, zltb; simpl. intros Hb Hl; subst.
  split; zs; [|lia]. destruct l; zs; zb; auto; try discriminate; lia.
Qed.

Lemma isbot_fst (i : itv) : isbot i = false -> fst i <> PInf.
Proof. destruct i as [l u]; unfold isbot; simpl. destruct l; simpl; try congruence.
  rewrite !orb_false_iff. intros [[_ H] _]; discriminate. Qed.

Lemma isbot_snd (i : itv) : isbot i = false -> snd i <> NInf.
Proof. destruct i as [l u]; unfold isbot; simpl. destruct u; simpl; try congruence.
  rewrite !orb_false_iff. intros [_ H]; discriminate. Qed.

Lemma isbot_le (i : itv) : isbot i = false -> zle (fst i) (snd i).
Proof. destruct i as [l u]; unfold isbot; simpl. rewrite !orb_false_iff.
  intros [[H _] _]. apply zltb_false in H; auto. Qed.

(** Meet, negation, the order on intervals. *)
Definition curlyvee (i j : itv) : itv := (zmin (fst i) (fst j), zmax (snd i) (snd j)).
Definition curlywedge (i j : itv) : itv := (zmax (fst i) (fst j), zmin (snd i) (snd j)).
Definition preceq (i j : itv) : Prop := zle (fst j) (fst i) /\ zle (snd i) (snd j).

Definition imeet (i j : itv) : itv := curlywedge i j.
Definition ijoin (i j : itv) : itv :=
  if isbot i then j else if isbot j then i else curlyvee i j.
Definition itv_le (i j : itv) : Prop := isbot i = true \/ preceq i j.
Definition itv_eqv (i j : itv) : Prop := (isbot i = true /\ isbot j = true) \/ i = j.

Definition ineg (i : itv) : itv := (zneg (snd i), zneg (fst i)).

Lemma mem_meet (v : Z) (i j : itv) : mem v (imeet i j) <-> mem v i /\ mem v j.
Proof.
  unfold imeet, curlywedge, mem; cbn [fst snd]. rewrite zmax_le_iff, zle_min_iff. tauto.
Qed.

Lemma mem_ineg (v : Z) (i : itv) : mem v (ineg i) <-> mem (- v) i.
Proof.
  destruct i as [l u]; unfold ineg, mem; cbn [fst snd].
  rewrite zle_neg_l, zle_neg_r. replace (- - v) with v by lia. tauto.
Qed.

Lemma isbot_ineg (i : itv) : isbot (ineg i) = isbot i.
Proof.
  destruct (isbot i) eqn:E.
  - apply isbot_true_iff. intros v Hv. apply mem_ineg in Hv.
    rewrite isbot_true_iff in E. eapply E; eauto.
  - apply isbot_false_iff. apply isbot_false_iff in E. destruct E as [v Hv].
    exists (- v). apply mem_ineg. replace (- - v) with v by lia. auto.
Qed.

Lemma isbot_meet_mem (i j : itv) :
  isbot (imeet i j) = false <-> exists v, mem v i /\ mem v j.
Proof.
  rewrite isbot_false_iff. split; intros [v Hv]; exists v; apply mem_meet; auto.
Qed.

Lemma itv_le_mem (i j : itv) : itv_le i j <-> (forall v, mem v i -> mem v j).
Proof.
  split.
  - intros [H|[H1 H2]] v Hv.
    + rewrite isbot_true_iff in H. exfalso; eapply H; eauto.
    + destruct Hv as [Hv1 Hv2]. split; eapply zle_trans; eauto.
  - intros H. destruct (isbot i) eqn:Hb; [left; auto|right].
    destruct i as [l u], j as [l' u']; unfold preceq; simpl. split.
    + destruct l as [a| |] eqn:El.
      * assert (mem a (Fin a, u)) by (apply mem_fst; auto).
        apply H in H0. destruct H0; auto.
      * exfalso. apply (isbot_fst _ Hb); reflexivity.
      * destruct l' as [k| |]; zs; auto.
        -- destruct (mem_below_ninf (NInf, u) (k - 1) Hb eq_refl) as [w [Hw1 Hw2]].
           apply H in Hw1. destruct Hw1 as [Hw1 _]; zs; lia.
        -- exfalso. pose proof (pick_mem _ Hb) as Hm. apply H in Hm.
           destruct Hm as [Hm _]; zs; auto.
    + destruct u as [a| |] eqn:Eu.
      * assert (mem a (l, Fin a)) by (apply mem_snd; auto).
        apply H in H0. destruct H0; auto.
      * destruct u' as [k| |]; zs; auto.
        -- destruct (mem_above_pinf (l, PInf) (k + 1) Hb eq_refl) as [w [Hw1 Hw2]].
           apply H in Hw1. destruct Hw1 as [_ Hw1]; zs; lia.
        -- exfalso. pose proof (pick_mem (l, PInf) Hb) as Hm. apply H in Hm.
           destruct Hm as [_ Hm]; zs; auto.
      * exfalso. apply (isbot_snd _ Hb); reflexivity.
Qed.

Lemma itv_le_refl (i : itv) : itv_le i i.
Proof. apply itv_le_mem; auto. Qed.

Lemma itv_le_trans (i j k : itv) : itv_le i j -> itv_le j k -> itv_le i k.
Proof. rewrite !itv_le_mem; auto. Qed.

Lemma preceq_antisym (i j : itv) : preceq i j -> preceq j i -> i = j.
Proof.
  destruct i as [l u], j as [l' u']; unfold preceq; simpl. intros [H1 H2] [H3 H4].
  f_equal; apply zle_antisym; auto.
Qed.

Lemma itv_ext (i j : itv) :
  isbot i = false -> isbot j = false -> (forall v, mem v i <-> mem v j) -> i = j.
Proof.
  intros Hi Hj H.
  assert (H1 : itv_le i j) by (apply itv_le_mem; intros; apply H; auto).
  assert (H2 : itv_le j i) by (apply itv_le_mem; intros; apply H; auto).
  destruct H1 as [H1|H1]; [congruence|]. destruct H2 as [H2|H2]; [congruence|].
  apply preceq_antisym; auto.
Qed.

Lemma itv_eqv_le (i j : itv) : itv_eqv i j <-> itv_le i j /\ itv_le j i.
Proof.
  split.
  - intros [[H1 H2]|H]; [split; left; auto|subst; split; apply itv_le_refl].
  - intros [H1 H2]. rewrite itv_le_mem in H1, H2.
    destruct (isbot i) eqn:Ei.
    + left. split; auto. apply isbot_true_iff. intros v Hv.
      rewrite isbot_true_iff in Ei. apply (Ei v); auto.
    + right. assert (isbot j = false).
      { apply isbot_false_iff. apply isbot_false_iff in Ei. destruct Ei as [v Hv]. eauto. }
      apply itv_ext; auto. split; auto.
Qed.

Lemma itv_eqv_mem (i j : itv) : itv_eqv i j <-> (forall v, mem v i <-> mem v j).
Proof.
  rewrite itv_eqv_le, !itv_le_mem. split.
  - intros [H1 H2] v; split; auto.
  - intros H; split; intros v; apply H.
Qed.

Lemma mem_join_l (v : Z) (i j : itv) : mem v i -> mem v (ijoin i j).
Proof.
  intros Hv. unfold ijoin. destruct (isbot i) eqn:Ei.
  - rewrite isbot_true_iff in Ei. exfalso; eapply Ei; eauto.
  - destruct (isbot j); auto. destruct Hv as [H1 H2]. unfold curlyvee, mem; cbn [fst snd].
    rewrite zmin_le_iff, zle_max_iff. tauto.
Qed.

Lemma mem_join_r (v : Z) (i j : itv) : mem v j -> mem v (ijoin i j).
Proof.
  intros Hv. unfold ijoin. destruct (isbot i) eqn:Ei; auto.
  destruct (isbot j) eqn:Ej.
  - rewrite isbot_true_iff in Ej. exfalso; eapply Ej; eauto.
  - destruct Hv as [H1 H2]. unfold curlyvee, mem; cbn [fst snd].
    rewrite zmin_le_iff, zle_max_iff. tauto.
Qed.

(** Every member of a join lies between members of the two arguments. *)
Lemma mem_join_inv (v : Z) (i j : itv) :
  mem v (ijoin i j) ->
  (exists w, (mem w i \/ mem w j) /\ w <= v) /\ (exists w, (mem w i \/ mem w j) /\ v <= w).
Proof.
  unfold ijoin. destruct (isbot i) eqn:Ei.
  - intros H; split; exists v; split; auto; lia.
  - destruct (isbot j) eqn:Ej.
    + intros H; split; exists v; split; auto; lia.
    + unfold curlyvee, mem; cbn [fst snd]. rewrite zmin_le_iff, zle_max_iff.
      intros [[H1|H1] [H2|H2]]; split.
      all: first [ destruct (mem_below i v Ei H1) as [w [Hw1 Hw2]]
                 | destruct (mem_below j v Ej H1) as [w [Hw1 Hw2]] ];
           try (exists w; split; [tauto|lia]).
      all: first [ destruct (mem_above i v Ei H2) as [w' [Hw1' Hw2']]
                 | destruct (mem_above j v Ej H2) as [w' [Hw1' Hw2']] ];
           try (exists w'; split; [tauto|lia]).
Qed.

Lemma isbot_join (i j : itv) : isbot (ijoin i j) = isbot i && isbot j.
Proof.
  destruct (isbot i) eqn:Ei, (isbot j) eqn:Ej; simpl.
  - unfold ijoin; rewrite Ei; auto.
  - unfold ijoin; rewrite Ei; auto.
  - unfold ijoin; rewrite Ei, Ej; auto.
  - apply isbot_false_iff. apply isbot_false_iff in Ei. destruct Ei as [v Hv].
    exists v. apply mem_join_l; auto.
Qed.

(* ------------------------------------------------------------------ *)
(** * Part 3: generic order theory *)

Section OrderTheory.
  Context {A : Type} (le : A -> A -> Prop).

  Definition is_ub (S : A -> Prop) (u : A) : Prop := forall a, S a -> le a u.
  Definition is_lb (S : A -> Prop) (l : A) : Prop := forall a, S a -> le l a.
  Definition is_lub (S : A -> Prop) (u : A) : Prop :=
    is_ub S u /\ forall u', is_ub S u' -> le u u'.
  Definition is_glb (S : A -> Prop) (l : A) : Prop :=
    is_lb S l /\ forall l', is_lb S l' -> le l' l.

  Definition pair_set (a b : A) : A -> Prop := fun c => c = a \/ c = b.
End OrderTheory.

(** A lattice, possibly given as a quotient of a carrier [T] by an
    equivalence [eqv]: [le] is a preorder whose kernel is exactly
    [eqv], so that [T/eqv] is partially ordered, and [join]/[meet] are
    the least upper bound / greatest lower bound of two elements. *)
Record lattice {T : Type} (le : T -> T -> Prop) (eqv : T -> T -> Prop)
  (join meet : T -> T -> T) : Prop := {
  lat_refl : forall a, le a a;
  lat_trans : forall a b c, le a b -> le b c -> le a c;
  lat_kernel : forall a b, eqv a b <-> (le a b /\ le b a);
  lat_join : forall a b, is_lub le (pair_set a b) (join a b);
  lat_meet : forall a b, is_glb le (pair_set a b) (meet a b)
}.

(** A complete lattice: every subset has a least upper bound and a
    greatest lower bound. *)
Record complete_lattice {T : Type} (le : T -> T -> Prop) (eqv : T -> T -> Prop) : Prop := {
  cl_refl : forall a, le a a;
  cl_trans : forall a b c, le a b -> le b c -> le a c;
  cl_kernel : forall a b, eqv a b <-> (le a b /\ le b a);
  cl_lub : forall S : T -> Prop, exists u, is_lub le S u;
  cl_glb : forall S : T -> Prop, exists l, is_glb le S l
}.

(** Galois connections. *)
Definition galois {C A : Type} (leC : C -> C -> Prop) (leA : A -> A -> Prop)
  (alpha : C -> A) (gamma : A -> C) : Prop :=
  forall c a, leA (alpha c) a <-> leC c (gamma a).

(** Lower closure operators (idempotent, monotone, reductive); idempotence
    is stated up to the equivalence induced by the preorder. *)
Definition closure_op {A : Type} (le : A -> A -> Prop) (f : A -> A) : Prop :=
  (forall a b, le a b -> le (f a) (f b)) /\
  (forall a, le (f a) a) /\
  (forall a, le (f (f a)) (f a) /\ le (f a) (f (f a))).

Definition monotone {A : Type} (le : A -> A -> Prop) (f : A -> A) : Prop :=
  forall a b, le a b -> le (f a) (f b).

Definition reductive {A : Type} (le : A -> A -> Prop) (f : A -> A) : Prop :=
  forall a, le (f a) a.

(** Pointwise order on functions: [p <= p'] means [p] is stronger. *)
Definition fle {A : Type} (le : A -> A -> Prop) (p p' : A -> A) : Prop :=
  forall a, le (p a) (p' a).

(** [claim 4] (Proposition 1): for any Galois connection
    [A <-> B], if [f] is a closure operator on [A] then so is
    [alpha o f o gamma] on [B]. *)
Theorem claim_4_galois_closure {A B : Type} (leA : A -> A -> Prop) (leB : B -> B -> Prop)
  (alpha : A -> B) (gamma : B -> A) (f : A -> A) :
  (forall a, leA a a) -> (forall a b c, leA a b -> leA b c -> leA a c) ->
  (forall a, leB a a) -> (forall a b c, leB a b -> leB b c -> leB a c) ->
  galois leA leB alpha gamma -> closure_op leA f ->
  closure_op leB (fun b => alpha (f (gamma b))).
Proof.
  intros reflA transA reflB transB Hgc [Hmon [Hred Hidem]].
  (* basic consequences of the Galois connection *)
  assert (Hext : forall a, leA a (gamma (alpha a))) by (intros a; apply Hgc, reflB).
  assert (Hred2 : forall b, leB (alpha (gamma b)) b) by (intros b; apply Hgc, reflA).
  assert (Hamon : forall a a', leA a a' -> leB (alpha a) (alpha a')).
  { intros a a' H. apply Hgc. eapply transA; [exact H|]. apply Hext. }
  assert (Hgmon : forall b b', leB b b' -> leA (gamma b) (gamma b')).
  { intros b b' H. apply Hgc. eapply transB; [apply Hred2|exact H]. }
  split; [|split].
  - intros b b' H. apply Hamon, Hmon, Hgmon, H.
  - intros b. eapply transB; [apply Hamon, Hred|]. apply Hred2.
  - intros b. split.
    + eapply transB; [apply Hamon, Hred|]. apply Hred2.
    + apply Hamon.
      (* f (gamma b) <= f (gamma (alpha (f (gamma b)))) *)
      eapply transA; [apply Hidem|]. apply Hmon, Hext.
Qed.

(** [claim 16] (Theorem 2): join preserves alpha-completeness.  [p] is
    alpha-complete w.r.t. [g] iff [p <= alpha o g o gamma] pointwise. *)
Theorem claim_16_join_alpha_complete {C A : Type}
  (leC : C -> C -> Prop) (leA : A -> A -> Prop) (joinA : A -> A -> A)
  (alpha : C -> A) (gamma : A -> C) (g : C -> C) (p1 p2 : A -> A) :
  (forall a b c, leA a b -> leA b c -> leA a c) ->
  (forall a b, is_lub leA (pair_set a b) (joinA a b)) ->
  galois leC leA alpha gamma ->
  (fle leA (fun a => joinA (p1 a) (p2 a)) (fun a => alpha (g (gamma a))) <->
   fle leA p1 (fun a => alpha (g (gamma a))) /\ fle leA p2 (fun a => alpha (g (gamma a)))).
Proof.
  intros transA Hjoin _. split.
  - intros H. split; intros a; specialize (H a);
      destruct (Hjoin (p1 a) (p2 a)) as [Hub _].
    + eapply transA; [apply Hub; unfold pair_set; auto|exact H].
    + eapply transA; [apply Hub; unfold pair_set; auto|exact H].
  - intros [H1 H2] a. destruct (Hjoin (p1 a) (p2 a)) as [_ Hleast].
    apply Hleast. intros c [->| ->]; auto.
Qed.

(** Generic form of [claim 5]: the functional composition of sound
    propagators is sound (for monotone concrete transformers). *)
Theorem sound_compose {C A : Type} (leC : C -> C -> Prop) (leA : A -> A -> Prop)
  (alpha : C -> A) (gamma : A -> C) (f g : C -> C) (p q : A -> A) :
  (forall a, leA a a) -> (forall a b c, leC a b -> leC b c -> leC a c) ->
  galois leC leA alpha gamma -> monotone leC f ->
  fle leA (fun a => alpha (f (gamma a))) p ->
  fle leA (fun a => alpha (g (gamma a))) q ->
  fle leA (fun a => alpha (f (g (gamma a)))) (fun a => p (q a)).
Proof.
  intros reflA transC Hgc Hf Hp Hq a.
  assert (H1 : leC (g (gamma a)) (gamma (q a))) by (apply Hgc, Hq).
  assert (H2 : leC (f (g (gamma a))) (f (gamma (q a)))) by (apply Hf, H1).
  specialize (Hp (q a)). apply Hgc in Hp. apply Hgc. eapply transC; eauto.
Qed.

(** ** Chaotic iteration (generic part of [claim 6]). *)
Section Chaotic.
  Context {L : Type} (le : L -> L -> Prop).
  Hypothesis le_refl : forall a, le a a.
  Hypothesis le_trans : forall a b c, le a b -> le b c -> le a c.
  Variable ps : list (L -> L).
  Hypothesis ps_mono : forall p, In p ps -> monotone le p.
  Hypothesis ps_red : forall p, In p ps -> reductive le p.

  Definition leqv (a b : L) : Prop := le a b /\ le b a.
  Definition common_fix (a : L) : Prop := forall p, In p ps -> leqv (p a) a.
  Definition is_gcfp (d g : L) : Prop :=
    le g d /\ common_fix g /\ forall h, le h d -> common_fix h -> le h g.
  Definition is_gfp_below (F : L -> L) (d g : L) : Prop :=
    le g d /\ leqv (F g) g /\ forall h, le h d -> leqv (F h) h -> le h g.

  (** An execution: a finite sequence of propagators taken in [ps],
      applied one after the other from [d]. *)
  Definition run (seq : list (L -> L)) (d : L) : L := fold_left (fun a p => p a) seq d.
  (** The composition [p1 o ... o pn]. *)
  Definition compose (l : list (L -> L)) : L -> L := fold_right (fun p f a => p (f a)) (fun a => a) l.

  Lemma run_above (seq : list (L -> L)) :
    (forall p, In p seq -> In p ps) -> forall d g, le g d -> common_fix g -> le g (run seq d).
  Proof.
    induction seq as [|p seq IH]; intros Hin d g Hg Hfix; simpl; auto.
    apply IH; auto. { intros; apply Hin; simpl; auto. }
    assert (Hp : In p ps) by (apply Hin; simpl; auto).
    eapply le_trans; [apply (Hfix p Hp)|]. apply (ps_mono p Hp); auto.
  Qed.

  Lemma run_below (seq : list (L -> L)) :
    (forall p, In p seq -> In p ps) -> forall d, le (run seq d) d.
  Proof.
    induction seq as [|p seq IH]; intros Hin d; simpl; auto.
    eapply le_trans; [apply IH|]. { intros; apply Hin; simpl; auto. }
    apply ps_red, Hin; simpl; auto.
  Qed.

  (** Whatever the order of execution, an execution that stops on a
      common fixpoint of the propagators computes the greatest common
      fixpoint below [d]. *)
  Theorem chaotic_iteration (seq : list (L -> L)) (d g : L) :
    (forall p, In p seq -> In p ps) -> is_gcfp d g ->
    le g (run seq d) /\ (common_fix (run seq d) -> leqv (run seq d) g).
  Proof.
    intros Hin [Hgd [Hgfix Hgmax]]. split.
    - apply run_above; auto.
    - intros Hfix. split.
      + apply Hgmax; auto. apply run_below; auto.
      + apply run_above; auto.
  Qed.

  (** [claim 6]: two (fair) executions of the propagators, in any orders,
      that both stop on a mutual fixpoint compute the same result. *)
  Theorem claim_6_chaotic_iteration (seq1 seq2 : list (L -> L)) (d : L) :
    (forall p, In p seq1 -> In p ps) -> (forall p, In p seq2 -> In p ps) ->
    common_fix (run seq1 d) -> common_fix (run seq2 d) -> leqv (run seq1 d) (run seq2 d).
  Proof.
    intros H1 H2 F1 F2. split; apply run_above; auto; apply run_below; auto.
  Qed.

  Lemma compose_red (l : list (L -> L)) :
    (forall p, In p l -> In p ps) -> forall a, le (compose l a) a.
  Proof.
    induction l as [|p l IH]; intros Hin a; simpl; auto.
    eapply le_trans; [apply ps_red; apply Hin; simpl; auto|]. apply IH.
    intros; apply Hin; simpl; auto.
  Qed.

  (** The fixpoints of the composition of the propagators, in any order,
      are exactly their common fixpoints. *)
  Theorem compose_fix_iff (l : list (L -> L)) :
    (forall p, In p l <-> In p ps) -> forall a, leqv (compose l a) a <-> common_fix a.
  Proof.
    intros Hl a. split.
    - intros [H1 H2].
      assert (Hall : forall l', (forall p, In p l' -> In p ps) ->
                le a (compose l' a) -> forall p, In p l' -> leqv (p a) a).
      { induction l' as [|q l' IH]; intros Hin Hle p Hp; [destruct Hp|].
        assert (Hq : In q ps) by (apply Hin; simpl; auto).
        assert (Hcl : le (compose l' a) a) by (apply compose_red; intros; apply Hin; simpl; auto).
        assert (Ha : le a (compose l' a)).
        { eapply le_trans; [exact Hle|]. simpl. apply ps_red; auto. }
        destruct Hp as [<-|Hp].
        - split; [apply ps_red; auto|]. simpl in Hle. eapply le_trans; [exact Hle|].
          apply (ps_mono _ Hq); auto.
        - apply IH; auto. intros; apply Hin; simpl; auto. }
      intros p Hp. apply (Hall l); auto. { intros; apply Hl; auto. } apply Hl; auto.
    - intros Hfix. split.
      + apply compose_red. intros; apply Hl; auto.
      + assert (Hgen : forall l', (forall p, In p l' -> In p ps) -> le a (compose l' a)).
        { induction l' as [|q l' IH]; intros Hin; simpl; auto.
          assert (Hq : In q ps) by (apply Hin; simpl; auto).
          eapply le_trans; [apply (Hfix q Hq)|]. apply (ps_mono _ Hq).
          apply IH. intros; apply Hin; simpl; auto. }
        apply Hgen. intros; apply Hl; auto.
  Qed.

  (** Hence the greatest fixpoint below [d] of the composition does not
      depend on the order in which the propagators are composed. *)
  Theorem gfp_order_independent (l1 l2 : list (L -> L)) (d g1 g2 : L) :
    (forall p, In p l1 <-> In p ps) -> (forall p, In p l2 <-> In p ps) ->
    is_gfp_below (compose l1) d g1 -> is_gfp_below (compose l2) d g2 -> leqv g1 g2.
  Proof.
    intros H1 H2 [Hg1d [Hg1f Hg1m]] [Hg2d [Hg2f Hg2m]].
    rewrite (compose_fix_iff l1 H1) in Hg1f. rewrite (compose_fix_iff l2 H2) in Hg2f.
    split.
    - apply Hg2m; auto. apply (compose_fix_iff l2 H2); auto.
    - apply Hg1m; auto. apply (compose_fix_iff l1 H1); auto.
  Qed.
End Chaotic.

(* ------------------------------------------------------------------ *)
(** * Part 4: the interval lattice and its Galois connection *)

(** [claim 7]: [<I, preceq, curlyvee, curlywedge>] is a lattice
    (a partial order on pairs of extended integers). *)
Theorem claim_7_I_lattice : lattice preceq eq curlyvee curlywedge.
Proof.
  split.
  - intros [l u]; split; apply zle_refl.
  - intros [l1 u1] [l2 u2] [l3 u3] [H1 H2] [H3 H4]; split; simpl in *;
      eapply zle_trans; eauto.
  - intros a b; split; [intros ->; split; split; apply zle_refl|].
    intros [H1 H2]; apply preceq_antisym; auto.
  - intros [l1 u1] [l2 u2]; unfold curlyvee, preceq; simpl; split.
    + intros [l u] [H|H]; inversion H; subst; simpl; split;
        first [ rewrite zmin_le_iff | rewrite zle_max_iff ]; auto using zle_refl.
    + intros [l u] H. simpl.
      destruct (H (l1, u1) (or_introl eq_refl)) as [A1 A2].
      destruct (H (l2, u2) (or_intror eq_refl)) as [B1 B2]. simpl in *.
      rewrite zle_min_iff, zmax_le_iff; auto.
  - intros [l1 u1] [l2 u2]; unfold curlywedge, preceq; simpl; split.
    + intros [l u] [H|H]; inversion H; subst; simpl; split;
        first [ rewrite zle_max_iff | rewrite zmin_le_iff ]; auto using zle_refl.
    + intros [l u] H. simpl.
      destruct (H (l1, u1) (or_introl eq_refl)) as [A1 A2].
      destruct (H (l2, u2) (or_intror eq_refl)) as [B1 B2]. simpl in *.
      rewrite zmax_le_iff, zle_min_iff; auto.
Qed.

(** ** Infimum / supremum of a set of integers in [Z^oo] (classical). *)

Definition inf_spec (S : Z -> Prop) (l : zinf) : Prop :=
  forall v, zle l (Fin v) <-> exists s, S s /\ s <= v.
Definition sup_spec (S : Z -> Prop) (u : zinf) : Prop :=
  forall v, zle (Fin v) u <-> exists s, S s /\ v <= s.

Lemma Z_min_exists (S : Z -> Prop) (m s0 : Z) :
  S s0 -> (forall s, S s -> m <= s) -> exists k, S k /\ forall s, S s -> k <= s.
Proof.
  intros Hs0 Hm. apply NNPP. intros Hno.
  assert (Hdesc : forall s, S s -> exists s', S s' /\ s' < s).
  { intros s Hs. apply NNPP. intros Hn. apply Hno. exists s. split; auto.
    intros s' Hs'. apply Z.nlt_ge. intros Hlt. apply Hn. eauto. }
  assert (Hind : forall n : nat, forall s, S s -> m + Z.of_nat n <= s).
  { induction n; intros s Hs.
    - simpl. specialize (Hm s Hs). lia.
    - destruct (Hdesc s Hs) as [s' [Hs' Hlt]]. specialize (IHn s' Hs'). lia. }
  specialize (Hind (Z.to_nat (s0 - m + 1)) s0 Hs0).
  specialize (Hm s0 Hs0). rewrite Z2Nat.id in Hind; lia.
Qed.

Lemma inf_exists (S : Z -> Prop) : exists l, inf_spec S l.
Proof.
  destruct (classic (exists s, S s)) as [[s0 Hs0]|Hne].
  - destruct (classic (exists m, forall s, S s -> m <= s)) as [[m Hm]|Hunb].
    + destruct (Z_min_exists S m s0 Hs0 Hm) as [k [Hk1 Hk2]].
      exists (Fin k). intros v; rewrite zle_fin; split.
      * intros H; exists k; auto.
      * intros [s [Hs Hsv]]. specialize (Hk2 s Hs). lia.
    + exists NInf. intros v; split; [intros _|intros; apply zle_ninf].
      apply NNPP; intros Hn. apply Hunb. exists (v + 1). intros s Hs.
      apply Z.nlt_ge. intros Hlt. apply Hn. exists s; split; auto; lia.
  - exists PInf. intros v; split.
    + intros H; exact (match H with end).
    + intros [s [Hs _]]. exfalso; eauto.
Qed.

Lemma sup_exists (S : Z -> Prop) : exists u, sup_spec S u.
Proof.
  destruct (inf_exists (fun v => S (- v))) as [l Hl].
  exists (zneg l). intros v. rewrite zle_neg_r, (Hl (- v)). split.
  - intros [s [Hs Hsv]]. exists (- s). split; auto; lia.
  - intros [s [Hs Hsv]]. exists (- s). replace (- - s) with s by lia. split; auto; lia.
Qed.

Definition zinf_inf (S : Z -> Prop) : zinf :=
  proj1_sig (constructive_indefinite_description _ (inf_exists S)).
Definition zinf_sup (S : Z -> Prop) : zinf :=
  proj1_sig (constructive_indefinite_description _ (sup_exists S)).

Lemma zinf_inf_spec (S : Z -> Prop) : inf_spec S (zinf_inf S).
Proof. unfold zinf_inf. destruct (constructive_indefinite_description _ _); auto. Qed.
Lemma zinf_sup_spec (S : Z -> Prop) : sup_spec S (zinf_sup S).
Proof. unfold zinf_sup. destruct (constructive_indefinite_description _ _); auto. Qed.

Lemma inf_spec_unique (S : Z -> Prop) (l l' : zinf) : inf_spec S l -> inf_spec S l' -> l = l'.
Proof.
  intros H H'. assert (E : forall v, zle l (Fin v) <-> zle l' (Fin v)).
  { intros v; rewrite (H v), (H' v); tauto. }
  clear H H'.
  destruct l as [a| |], l' as [b| |]; try reflexivity.
  - pose proof (proj1 (E a) (zle_refl _)). pose proof (proj2 (E b) (zle_refl _)). zs. f_equal; lia.
  - specialize (E (a)). zs. exfalso; apply E; lia.
  - specialize (E (a - 1)). zs. lia.
  - specialize (E b). zs. exfalso; apply E; lia.
  - specialize (E 0). zs. tauto.
  - specialize (E (b - 1)). zs. lia.
  - specialize (E 0). zs. tauto.
Qed.

Lemma sup_spec_unique (S : Z -> Prop) (u u' : zinf) : sup_spec S u -> sup_spec S u' -> u = u'.
Proof.
  intros H H'. assert (E : forall v, zle (Fin v) u <-> zle (Fin v) u').
  { intros v; rewrite (H v), (H' v); tauto. }
  clear H H'.
  destruct u as [a| |], u' as [b| |]; try reflexivity.
  - pose proof (proj1 (E a) (zle_refl _)). pose proof (proj2 (E b) (zle_refl _)). zs. f_equal; lia.
  - specialize (E (a + 1)). zs. destruct E as [_ E]. specialize (E I). lia.
  - specialize (E a). zs. destruct E as [E _]. exfalso; apply E; lia.
  - specialize (E (b + 1)). zs. destruct E as [E _]. specialize (E I). lia.
  - specialize (E 0). zs. tauto.
  - specialize (E b). zs. destruct E as [_ E]. exfalso; apply E; lia.
  - specialize (E 0). zs. tauto.
Qed.

(** Abstraction and concretization for intervals:
    [alpha_i(S) = [inf S, sup S]] and [gamma_i([l,u]) = {v | l <= v <= u}]. *)
Definition alpha_i (S : Z -> Prop) : itv := (zinf_inf S, zinf_sup S).
Definition gamma_i (i : itv) : Z -> Prop := fun v => mem v i.

(** The conventions of the paper: [inf {} = oo], [sup {} = -oo], and
    [inf S = min S] (resp. [-oo]) for lower-bounded (resp. unbounded) sets. *)
Lemma alpha_i_empty (S : Z -> Prop) : (forall v, ~ S v) -> alpha_i S = (PInf, NInf).
Proof.
  intros H. unfold alpha_i. f_equal.
  - apply (inf_spec_unique S); [apply zinf_inf_spec|]. intros v; split.
    + intros Hc; exact (match Hc with end).
    + intros [s [Hs _]]; exfalso; eapply H; eauto.
  - apply (sup_spec_unique S); [apply zinf_sup_spec|]. intros v; split.
    + intros Hc; exact (match Hc with end).
    + intros [s [Hs _]]; exfalso; eapply H; eauto.
Qed.

Lemma alpha_i_min (S : Z -> Prop) (k : Z) :
  S k -> (forall s, S s -> k <= s) -> fst (alpha_i S) = Fin k.
Proof.
  intros Hk Hmin. simpl. apply (inf_spec_unique S); [apply zinf_inf_spec|].
  intros v; rewrite zle_fin; split; [intros; exists k; auto|].
  intros [s [Hs Hv]]; specialize (Hmin s Hs); lia.
Qed.

Lemma alpha_i_max (S : Z -> Prop) (k : Z) :
  S k -> (forall s, S s -> s <= k) -> snd (alpha_i S) = Fin k.
Proof.
  intros Hk Hmax. simpl. apply (sup_spec_unique S); [apply zinf_sup_spec|].
  intros v; rewrite zle_fin; split; [intros; exists k; auto|].
  intros [s [Hs Hv]]; specialize (Hmax s Hs); lia.
Qed.

Lemma alpha_i_unbounded_below (S : Z -> Prop) :
  (forall m, exists s, S s /\ s <= m) -> fst (alpha_i S) = NInf.
Proof.
  intros H. simpl. apply (inf_spec_unique S); [apply zinf_inf_spec|].
  intros v; split; [intros _; apply H|intros; apply zle_ninf].
Qed.

Lemma alpha_i_unbounded_above (S : Z -> Prop) :
  (forall m, exists s, S s /\ m <= s) -> snd (alpha_i S) = PInf.
Proof.
  intros H. simpl. apply (sup_spec_unique S); [apply zinf_sup_spec|].
  intros v; split; [intros _; apply H|intros; apply zle_pinf].
Qed.

(** The concretization of [alpha_i(S)] is the convex hull of [S]. *)
Lemma mem_alpha_i (S : Z -> Prop) (v : Z) :
  mem v (alpha_i S) <-> (exists s, S s /\ s <= v) /\ (exists s, S s /\ v <= s).
Proof.
  unfold mem, alpha_i; cbn [fst snd]. rewrite (zinf_inf_spec S v), (zinf_sup_spec S v). tauto.
Qed.

Lemma alpha_i_incl (S : Z -> Prop) (v : Z) : S v -> mem v (alpha_i S).
Proof. intros H. apply mem_alpha_i. split; exists v; split; auto; lia. Qed.

Lemma isbot_alpha_i (S : Z -> Prop) : isbot (alpha_i S) = false <-> exists v, S v.
Proof.
  rewrite isbot_false_iff. split.
  - intros [v Hv]. apply mem_alpha_i in Hv. destruct Hv as [[s [Hs _]] _]. eauto.
  - intros [v Hv]. exists v. apply alpha_i_incl; auto.
Qed.

(** Examples from the paper. *)
Example alpha_i_example1 :
  alpha_i (fun v => v = 1 \/ v = 3 \/ v = 7) = (Fin 1, Fin 7).
Proof.
  apply injective_projections.
  - apply alpha_i_min; [lia|]. intros s; lia.
  - apply alpha_i_max; [lia|]. intros s; lia.
Qed.

Example alpha_i_example2 : alpha_i (fun v => 0 <= v) = (Fin 0, PInf).
Proof.
  apply injective_projections.
  - apply alpha_i_min; [lia|]. intros s; lia.
  - apply alpha_i_unbounded_above. intros m. exists (Z.max m 0). lia.
Qed.

Example alpha_i_example3 : alpha_i (fun _ => False) = (PInf, NInf).
Proof. apply alpha_i_empty. auto. Qed.

(** [claim 9]: [<alpha_i, gamma_i>] is a Galois connection between
    [<P(Z), subseteq>] and the interval lattice. *)
Definition set_le {T : Type} (P Q : T -> Prop) : Prop := forall t, P t -> Q t.

Theorem claim_9_galois_i : galois set_le itv_le alpha_i gamma_i.
Proof.
  intros S i. rewrite itv_le_mem. unfold set_le, gamma_i. split.
  - intros H v Hv. apply H, alpha_i_incl, Hv.
  - intros H v Hv. apply mem_alpha_i in Hv. destruct Hv as [[s1 [Hs1 H1]] [s2 [Hs2 H2]]].
    apply (mem_conv s1 s2); auto.
Qed.

(** [claim 8]: the quotient [I~ = <I/~, sqsubseteq, sqcup, sqcap>] is a
    lattice whose join and meet are [ijoin] and [imeet]; it is complete,
    with top [[-oo,oo]] and bottom any empty interval. *)
Theorem claim_8_Itilde_complete :
  lattice itv_le itv_eqv ijoin imeet /\ complete_lattice itv_le itv_eqv /\
  (forall i, itv_le i itop) /\ (forall i, itv_le ibot i) /\
  (forall i, isbot i = true -> forall j, itv_le i j).
Proof.
  assert (Hrefl := itv_le_refl). assert (Htrans := itv_le_trans).
  assert (Hlub : forall S : itv -> Prop, exists u, is_lub itv_le S u).
  { intros S. exists (alpha_i (fun v => exists i, S i /\ mem v i)). split.
    - intros i Hi. apply itv_le_mem. intros v Hv. apply alpha_i_incl. eauto.
    - intros u Hu. apply claim_9_galois_i. intros v [i [Hi Hv]].
      specialize (Hu i Hi). rewrite itv_le_mem in Hu. apply Hu, Hv. }
  assert (Hglb : forall S : itv -> Prop, exists l, is_glb itv_le S l).
  { intros S. exists (alpha_i (fun v => forall i, S i -> mem v i)). split.
    - intros i Hi. apply claim_9_galois_i. intros v Hv. apply Hv, Hi.
    - intros l Hl. apply itv_le_mem. intros v Hv. apply alpha_i_incl. intros i Hi.
      specialize (Hl i Hi). rewrite itv_le_mem in Hl. apply Hl, Hv. }
  split; [|split; [|split; [|split]]].
  - split; auto.
    + apply itv_eqv_le.
    + intros i j. split.
      * intros k [-> | ->]; apply itv_le_mem; intros v Hv;
          [apply mem_join_l|apply mem_join_r]; auto.
      * intros u Hu. assert (Hi := Hu i (or_introl eq_refl)).
        assert (Hj := Hu j (or_intror eq_refl)). rewrite itv_le_mem in Hi, Hj |- *.
        intros v Hv. destruct (mem_join_inv v i j Hv) as [[w1 [Hw1 Hw1']] [w2 [Hw2 Hw2']]].
        apply (mem_conv w1 w2); auto; destruct Hw1, Hw2; auto.
    + intros i j. split.
      * intros k [-> | ->]; apply itv_le_mem; intros v Hv; apply mem_meet in Hv; tauto.
      * intros l Hl. assert (Hi := Hl i (or_introl eq_refl)).
        assert (Hj := Hl j (or_intror eq_refl)). rewrite itv_le_mem in Hi, Hj |- *.
        intros v Hv. apply mem_meet; auto.
  - split; auto. apply itv_eqv_le.
  - intros i. apply itv_le_mem. intros v _. split; [apply zle_ninf|apply zle_pinf].
  - intros i. left; reflexivity.
  - intros i Hi j. left; auto.
Qed.

Lemma itv_le_bot (i j : itv) : itv_le i j -> isbot j = true -> isbot i = true.
Proof.
  rewrite itv_le_mem. intros H Hj. apply isbot_true_iff. intros v Hv.
  rewrite isbot_true_iff in Hj. apply (Hj v), H, Hv.
Qed.

Lemma itv_eqv_nb (i j : itv) : itv_eqv i j -> isbot i = false -> i = j.
Proof. intros [[H _]|H] Hi; auto. congruence. Qed.

(* ------------------------------------------------------------------ *)
(** * Part 4b: arithmetic lemmas over [Z^oo] *)

Ltac zatoms := repeat (match goal with
  | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec x y)
  | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y)
  | |- context [Z.eqb ?x ?y] => destruct (Z.eqb_spec x y)
  | H : context [Z.leb ?x ?y] |- _ => destruct (Z.leb_spec x y)
  | H : context [Z.ltb ?x ?y] |- _ => destruct (Z.ltb_spec x y)
  | H : context [Z.eqb ?x ?y] |- _ => destruct (Z.eqb_spec x y)
  end; simpl in *).

Ltac zcr := zdestr; unfold sgne, zneg_sign, zceil, zmin, zmax, zeqb in *;
  unfold zltb in *; zs; zatoms; zs;
  try tauto; try discriminate; try lia.

(** ** Integer division lemmas *)
Lemma div_ge_iff (a b q : Z) : 0 < b -> (q <= a / b <-> q * b <= a).
Proof.
  intros Hb. split; intros H.
  - pose proof (Z.mul_div_le a b Hb). nia.
  - apply Z.div_le_lower_bound; lia.
Qed.

Lemma div_le_iff (a b q : Z) : 0 < b -> (a / b <= q <-> a < (q + 1) * b).
Proof.
  intros Hb. split; intros H.
  - pose proof (Z.mul_succ_div_gt a b Hb). nia.
  - assert (a / b < q + 1) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

Lemma div_small_neg (a b : Z) : 0 < b -> - b <= a < 0 -> a / b = -1.
Proof.
  intros Hb Ha. apply Z.le_antisymm.
  - apply div_le_iff; lia.
  - apply div_ge_iff; lia.
Qed.

Lemma div_small_pos (a b : Z) : 0 <= a < b -> a / b = 0.
Proof. intros. apply Z.div_small; lia. Qed.

Lemma div_mul_id (q b : Z) : 0 < b -> (q * b) / b = q.
Proof. intros. apply Z.div_mul; lia. Qed.

Lemma div_mono_num (a a' b : Z) : 0 < b -> a <= a' -> a / b <= a' / b.
Proof. intros. apply Z.div_le_mono; lia. Qed.

Lemma div_den_nonneg (a b c : Z) : 0 <= a -> 0 < b <= c -> a / c <= a / b.
Proof. intros. apply Z.div_le_compat_l; lia. Qed.

Lemma div_den_neg (a b c : Z) : a < 0 -> 0 < b <= c -> a / b <= a / c.
Proof.
  intros Ha Hbc. apply div_ge_iff; [lia|].
  pose proof (Z.mul_div_le a b ltac:(lia)).
  assert (a / b < 0) by (apply Z.div_lt_upper_bound; lia). nia.
Qed.

Lemma div_neg_bound (a b : Z) : a < 0 -> 0 < b -> a / b < 0.
Proof. intros. apply Z.div_lt_upper_bound; lia. Qed.

Lemma div_nonneg_bound (a b : Z) : 0 <= a -> 0 < b -> 0 <= a / b.
Proof. intros. apply Z.div_pos; lia. Qed.

(** ** Multiplication over [Z^oo] *)
Lemma zmul_comm (a b : zinf) : zmul a b = zmul b a.
Proof.
  destruct a, b; unfold zmul, sgne, is_zero, zneg_sign, zltb; simpl; try reflexivity;
    zatoms; try reflexivity; try (f_equal; lia).
Qed.

Lemma zmul_mono_r (a b c : zinf) : zle (Fin 0) a -> zle b c -> zle (zmul a b) (zmul a c).
Proof. intros. unfold zmul, is_zero. zcr; nia. Qed.

Lemma zmul_anti_r (a b c : zinf) : zle a (Fin 0) -> zle b c -> zle (zmul a c) (zmul a b).
Proof. intros. unfold zmul, is_zero. zcr; nia. Qed.

Lemma zmul_mono_l (a b c : zinf) : zle (Fin 0) c -> zle a b -> zle (zmul a c) (zmul b c).
Proof. intros. rewrite (zmul_comm a), (zmul_comm b). apply zmul_mono_r; auto. Qed.

Lemma zmul_anti_l (a b c : zinf) : zle c (Fin 0) -> zle a b -> zle (zmul b c) (zmul a c).
Proof. intros. rewrite (zmul_comm a), (zmul_comm b). apply zmul_anti_r; auto. Qed.

(** Mono/antitone maps send a point between two bounds between the images. *)
Lemma between_gen (f : zinf -> zinf) (lo hi t : zinf) :
  zle lo t -> zle t hi ->
  ((zle (f lo) (f t) /\ zle (f t) (f hi)) \/ (zle (f hi) (f t) /\ zle (f t) (f lo))) ->
  (zle (f lo) (f t) \/ zle (f hi) (f t)) /\ (zle (f t) (f lo) \/ zle (f t) (f hi)).
Proof. tauto. Qed.

Lemma zmul_between_r (a lo hi t : zinf) : zle lo t -> zle t hi ->
  (zle (zmul a lo) (zmul a t) \/ zle (zmul a hi) (zmul a t)) /\
  (zle (zmul a t) (zmul a lo) \/ zle (zmul a t) (zmul a hi)).
Proof.
  intros H1 H2. destruct (zle_total (Fin 0) a) as [Ha|Ha].
  - split; [left|right]; apply zmul_mono_r; auto.
  - split; [right|left]; apply zmul_anti_r; auto.
Qed.

Lemma zmul_between_l (a lo hi t : zinf) : zle lo t -> zle t hi ->
  (zle (zmul lo a) (zmul t a) \/ zle (zmul hi a) (zmul t a)) /\
  (zle (zmul t a) (zmul lo a) \/ zle (zmul t a) (zmul hi a)).
Proof. intros. rewrite !(zmul_comm _ a). apply zmul_between_r; auto. Qed.

(** ** min/max of four values *)
Definition zmin4 (a b c d : zinf) : zinf := zmin (zmin a b) (zmin c d).
Definition zmax4 (a b c d : zinf) : zinf := zmax (zmax a b) (zmax c d).

Lemma zmin4_le_iff (a b c d t : zinf) :
  zle (zmin4 a b c d) t <-> zle a t \/ zle b t \/ zle c t \/ zle d t.
Proof. unfold zmin4. rewrite !zmin_le_iff. tauto. Qed.

Lemma zle_max4_iff (a b c d t : zinf) :
  zle t (zmax4 a b c d) <-> zle t a \/ zle t b \/ zle t c \/ zle t d.
Proof. unfold zmax4. rewrite !zle_max_iff. tauto. Qed.

(** ** Approximating the bounds of a non-empty interval by members *)
Definition approx (i : itv) (p : zinf) : Prop :=
  match p with
  | Fin a => mem a i
  | PInf => forall N, exists v, mem v i /\ N <= v
  | NInf => forall N, exists v, mem v i /\ v <= N
  end.

Lemma approx_fst (i : itv) : isbot i = false -> approx i (fst i).
Proof.
  intros Hb. destruct (fst i) eqn:E; simpl.
  - apply mem_fst; auto.
  - exfalso; apply (isbot_fst i); auto.
  - intros N. apply mem_below_ninf; auto.
Qed.

Lemma approx_snd (i : itv) : isbot i = false -> approx i (snd i).
Proof.
  intros Hb. destruct (snd i) eqn:E; simpl.
  - apply mem_snd; auto.
  - intros N. apply mem_above_pinf; auto.
  - exfalso; apply (isbot_snd i); auto.
Qed.

(** ** Corners of a product *)
Lemma zmul_corner_lo (i j : itv) (p q : zinf) (v : Z) :
  approx i p -> approx j q -> zle (zmul p q) (Fin v) ->
  exists y z, mem y i /\ mem z j /\ y * z <= v.
Proof.
  intros Hp Hq H. destruct p as [a| |], q as [b| |]; simpl in Hp, Hq;
    unfold zmul, is_zero, sgne, zneg_sign, zltb in H; simpl in H; zatoms; zs; try tauto.
  all: try (exfalso; lia).
  - exists a, b; auto.
  - subst. destruct (Hq 0) as [z [Hz _]]. exists 0, z; split; [auto|split; [auto|lia]].
  - destruct (Hq (Z.max 0 (- v))) as [z [Hz Hz']]. exists a, z. split; [auto|split; [auto|nia]].
  - subst. destruct (Hq 0) as [z [Hz _]]. exists 0, z; split; [auto|split; [auto|lia]].
  - destruct (Hq (Z.min 0 v)) as [z [Hz Hz']]. exists a, z. split; [auto|split; [auto|nia]].
  - subst. destruct (Hp 0) as [y [Hy _]]. exists y, 0; split; [auto|split; [auto|lia]].
  - destruct (Hp (Z.max 0 (- v))) as [y [Hy Hy']]. exists y, b. split; [auto|split; [auto|nia]].
  - destruct (Hp 1) as [y [Hy Hy']]. destruct (Hq (Z.min (-1) v)) as [z [Hz Hz']].
    exists y, z. split; [auto|split; [auto|nia]].
  - subst. destruct (Hp 0) as [y [Hy _]]. exists y, 0; split; [auto|split; [auto|lia]].
  - destruct (Hp (Z.min 0 v)) as [y [Hy Hy']]. exists y, b. split; [auto|split; [auto|nia]].
  - destruct (Hp (-1)) as [y [Hy Hy']]. destruct (Hq (Z.max 1 (- v))) as [z [Hz Hz']].
    exists y, z. split; [auto|split; [auto|nia]].
Qed.

Lemma zmul_corner_hi (i j : itv) (p q : zinf) (v : Z) :
  approx i p -> approx j q -> zle (Fin v) (zmul p q) ->
  exists y z, mem y i /\ mem z j /\ v <= y * z.
Proof.
  intros Hp Hq H. destruct p as [a| |], q as [b| |]; simpl in Hp, Hq;
    unfold zmul, is_zero, sgne, zneg_sign, zltb in H; simpl in H; zatoms; zs; try tauto.
  all: try (exfalso; lia).
  - exists a, b; auto.
  - subst. destruct (Hq 0) as [z [Hz _]]. exists 0, z; split; [auto|split; [auto|lia]].
  - destruct (Hq (Z.max 0 v)) as [z [Hz Hz']]. exists a, z. split; [auto|split; [auto|nia]].
  - subst. destruct (Hq 0) as [z [Hz _]]. exists 0, z; split; [auto|split; [auto|lia]].
  - destruct (Hq (Z.min 0 (- v))) as [z [Hz Hz']]. exists a, z. split; [auto|split; [auto|nia]].
  - subst. destruct (Hp 0) as [y [Hy _]]. exists y, 0; split; [auto|split; [auto|lia]].
  - destruct (Hp (Z.max 0 v)) as [y [Hy Hy']]. exists y, b. split; [auto|split; [auto|nia]].
  - destruct (Hp 1) as [y [Hy Hy']]. destruct (Hq (Z.max 1 v)) as [z [Hz Hz']].
    exists y, z. split; [auto|split; [auto|nia]].
  - subst. destruct (Hp 0) as [y [Hy _]]. exists y, 0; split; [auto|split; [auto|lia]].
  - destruct (Hp (Z.min 0 (- v))) as [y [Hy Hy']]. exists y, b. split; [auto|split; [auto|nia]].
  - destruct (Hp (-1)) as [y [Hy Hy']]. destruct (Hq (Z.min (-1) (- v))) as [z [Hz Hz']].
    exists y, z. split; [auto|split; [auto|nia]].
Qed.

(** Soundness of the corners of a product. *)
Lemma zmul_corners_sound (i j : itv) (y z : Z) :
  mem y i -> mem z j ->
  (zle (zmul (fst i) (fst j)) (Fin (y * z)) \/ zle (zmul (fst i) (snd j)) (Fin (y * z)) \/
   zle (zmul (snd i) (fst j)) (Fin (y * z)) \/ zle (zmul (snd i) (snd j)) (Fin (y * z))) /\
  (zle (Fin (y * z)) (zmul (fst i) (fst j)) \/ zle (Fin (y * z)) (zmul (fst i) (snd j)) \/
   zle (Fin (y * z)) (zmul (snd i) (fst j)) \/ zle (Fin (y * z)) (zmul (snd i) (snd j))).
Proof.
  intros [Hy1 Hy2] [Hz1 Hz2]. change (Fin (y * z)) with (zmul (Fin y) (Fin z)).
  destruct (zmul_between_l (Fin z) _ _ _ Hy1 Hy2) as [L1 U1].
  destruct (zmul_between_r (fst i) _ _ _ Hz1 Hz2) as [L2 U2].
  destruct (zmul_between_r (snd i) _ _ _ Hz1 Hz2) as [L3 U3].
  split.
  - destruct L1 as [L1|L1].
    + destruct L2 as [L2|L2]; [left|right; left]; eapply zle_trans; eauto.
    + destruct L3 as [L3|L3]; [right; right; left|right; right; right]; eapply zle_trans; eauto.
  - destruct U1 as [U1|U1].
    + destruct U2 as [U2|U2]; [left|right; left]; eapply zle_trans; eauto.
    + destruct U3 as [U3|U3]; [right; right; left|right; right; right]; eapply zle_trans; eauto.
Qed.

(** ** Floor division over [Z^oo] (positive divisors) *)
Lemma zfloor_mono_num (a a' q : zinf) : zle (Fin 1) q -> zle a a' -> zle (zfloor a q) (zfloor a' q).
Proof. intros. unfold zfloor. zcr. all: apply div_mono_num; lia. Qed.

Lemma zfloor_den_nonneg (p q q' : zinf) :
  zle (Fin 0) p -> zle (Fin 1) q -> zle q q' -> zle (zfloor p q') (zfloor p q).
Proof.
  intros. unfold zfloor. zcr.
  all: first [apply div_den_nonneg; lia | apply div_nonneg_bound; lia].
Qed.

Lemma zfloor_den_neg (p q q' : zinf) :
  zle p (Fin (-1)) -> zle (Fin 1) q -> zle q q' -> zle (zfloor p q) (zfloor p q').
Proof.
  intros. unfold zfloor. zcr.
  all: first [apply div_den_neg; lia
             | match goal with |- ?a / ?b <= -1 =>
                 pose proof (div_neg_bound a b ltac:(lia) ltac:(lia)); lia end].
Qed.

Lemma zfloor_between_den (p lo hi t : zinf) :
  zle (Fin 1) lo -> zle lo t -> zle t hi ->
  (zle (zfloor p lo) (zfloor p t) \/ zle (zfloor p hi) (zfloor p t)) /\
  (zle (zfloor p t) (zfloor p lo) \/ zle (zfloor p t) (zfloor p hi)).
Proof.
  intros H1 H2 H3. assert (H1t : zle (Fin 1) t) by (eapply zle_trans; eauto).
  assert (Hcase : zle (Fin 0) p \/ zle p (Fin (-1))) by (destruct p; zs; auto; lia).
  destruct Hcase as [Hp|Hp].
  - split; [right|left]; apply zfloor_den_nonneg; auto.
  - split; [left|right]; apply zfloor_den_neg; auto.
Qed.

Ltac pos_of_mem :=
  match goal with
  | H : forall z, mem z ?j -> 1 <= z, Hz : mem ?z ?j |- _ =>
      let Hp := fresh "Hpos" in assert (Hp := H z Hz); clear H
  end.

Lemma zfloor_corner_lo (i j : itv) (p q : zinf) (v : Z) :
  approx i p -> approx j q -> (forall z, mem z j -> 1 <= z) -> zle (Fin 1) q ->
  zle (zfloor p q) (Fin v) -> exists y z, mem y i /\ mem z j /\ y / z <= v.
Proof.
  intros Hp Hq Hpos Hq1 H. destruct p as [a| |], q as [k| |]; simpl in Hp, Hq; zs; try tauto;
    unfold zfloor, zltb in H; simpl in H; zatoms; zs; try tauto; try (exfalso; lia).
  - exists a, k; auto.
  - destruct (Hq (Z.abs a + 1)) as [z [Hz Hz']]. exists a, z. split; [auto|split; [auto|]].
    rewrite div_small_pos; lia.
  - destruct (Hq (Z.abs a + 1)) as [z [Hz Hz']]. exists a, z. split; [auto|split; [auto|]].
    rewrite div_small_neg; lia.
  - destruct (Hp 0) as [y [Hy Hy']]. destruct (Hq (y + 1)) as [z [Hz Hz']].
    exists y, z. split; [auto|split; [auto|]]. rewrite div_small_pos; lia.
  - destruct (Hp (v * k)) as [y [Hy Hy']]. exists y, k. split; [auto|split; [auto|]].
    apply div_le_iff; nia.
  - destruct (Hp (-1)) as [y [Hy Hy']]. destruct (Hq (- y)) as [z [Hz Hz']].
    pose proof (Hpos z Hz). exists y, z. split; [auto|split; [auto|]].
    rewrite div_small_neg; lia.
Qed.

Lemma zfloor_corner_hi (i j : itv) (p q : zinf) (v : Z) :
  approx i p -> approx j q -> (forall z, mem z j -> 1 <= z) -> zle (Fin 1) q ->
  zle (Fin v) (zfloor p q) -> exists y z, mem y i /\ mem z j /\ v <= y / z.
Proof.
  intros Hp Hq Hpos Hq1 H. destruct p as [a| |], q as [k| |]; simpl in Hp, Hq; zs; try tauto;
    unfold zfloor, zltb in H; simpl in H; zatoms; zs; try tauto; try (exfalso; lia).
  - exists a, k; auto.
  - destruct (Hq (Z.abs a + 1)) as [z [Hz Hz']]. exists a, z. split; [auto|split; [auto|]].
    rewrite div_small_pos; lia.
  - destruct (Hq (Z.abs a + 1)) as [z [Hz Hz']]. exists a, z. split; [auto|split; [auto|]].
    rewrite div_small_neg; lia.
  - destruct (Hp (v * k)) as [y [Hy Hy']]. exists y, k. split; [auto|split; [auto|]].
    apply div_ge_iff; nia.
  - destruct (Hp 0) as [y [Hy Hy']]. destruct (Hq (y + 1)) as [z [Hz Hz']].
    exists y, z. split; [auto|split; [auto|]]. rewrite div_small_pos; lia.
  - destruct (Hp (-1)) as [y [Hy Hy']]. destruct (Hq (- y)) as [z [Hz Hz']].
    pose proof (Hpos z Hz). exists y, z. split; [auto|split; [auto|]].
    rewrite div_small_neg; lia.
Qed.

(** Soundness of the corners of a floor division (positive divisor). *)
Lemma zfloor_corners_sound (i j : itv) (y z : Z) :
  mem y i -> mem z j -> zle (Fin 1) (fst j) ->
  (zle (zfloor (fst i) (fst j)) (Fin (y / z)) \/ zle (zfloor (fst i) (snd j)) (Fin (y / z))) /\
  (zle (Fin (y / z)) (zfloor (snd i) (fst j)) \/ zle (Fin (y / z)) (zfloor (snd i) (snd j))).
Proof.
  intros [Hy1 Hy2] [Hz1 Hz2] H1. change (Fin (y / z)) with (zfloor (Fin y) (Fin z)).
  assert (Hz : zle (Fin 1) (Fin z)) by (eapply zle_trans; eauto).
  pose proof (zfloor_mono_num _ _ _ Hz Hy1) as M1.
  pose proof (zfloor_mono_num _ _ _ Hz Hy2) as M2.
  destruct (zfloor_between_den (fst i) _ _ _ H1 Hz1 Hz2) as [L _].
  destruct (zfloor_between_den (snd i) _ _ _ H1 Hz1 Hz2) as [_ U].
  split.
  - destruct L as [L|L]; [left|right]; eapply zle_trans; eauto.
  - destruct U as [U|U]; [left|right]; eapply zle_trans; eauto.
Qed.

(* ------------------------------------------------------------------ *)
(** * Part 4c: interval arithmetic (Figure 1-II) *)

(** [v notin [a,b] = a > v \/ b < v] *)
Definition notin (v : Z) (i : itv) : bool := zltb (Fin v) (fst i) || zltb (snd i) (Fin v).

Definition neqzero (i : itv) : itv :=
  (if zeqb (fst i) (Fin 0) then Fin 1 else fst i,
   if zeqb (snd i) (Fin 0) then Fin (-1) else snd i).

Definition iadd (i j : itv) : itv := (zadd (fst i) (fst j), zadd (snd i) (snd j)).
Definition isub (i j : itv) : itv := (zsub (fst i) (snd j), zsub (snd i) (fst j)).
Definition imul (i j : itv) : itv :=
  (zmin4 (zmul (fst i) (fst j)) (zmul (fst i) (snd j)) (zmul (snd i) (fst j)) (zmul (snd i) (snd j)),
   zmax4 (zmul (fst i) (fst j)) (zmul (fst i) (snd j)) (zmul (snd i) (fst j)) (zmul (snd i) (snd j))).

(** [I] is the smallest interval containing the set [S]. *)
Definition is_smallest (S : Z -> Prop) (i : itv) : Prop :=
  (forall s, S s -> mem s i) /\ (forall j, (forall s, S s -> mem s j) -> itv_le i j).

Lemma is_smallest_alpha (S : Z -> Prop) (i : itv) : is_smallest S i <-> itv_eqv i (alpha_i S).
Proof.
  rewrite itv_eqv_mem. split.
  - intros [H1 H2] v. rewrite mem_alpha_i. split.
    + intros Hv. specialize (H2 (alpha_i S)). rewrite itv_le_mem in H2.
      apply mem_alpha_i, H2; auto. intros s Hs; apply alpha_i_incl; auto.
    + intros [[s1 [Hs1 H1']] [s2 [Hs2 H2']]]. apply (mem_conv s1 s2); auto.
  - intros H. split.
    + intros s Hs. apply H, alpha_i_incl, Hs.
    + intros j Hj. apply itv_le_mem. intros v Hv. apply H in Hv.
      apply mem_alpha_i in Hv. destruct Hv as [[s1 [Hs1 H1']] [s2 [Hs2 H2']]].
      apply (mem_conv s1 s2); auto.
Qed.

Lemma is_smallest_intro (S : Z -> Prop) (i : itv) :
  (forall s, S s -> mem s i) ->
  (forall v, mem v i -> (exists s, S s /\ s <= v) /\ (exists s, S s /\ v <= s)) ->
  is_smallest S i.
Proof.
  intros H1 H2. split; auto. intros j Hj. apply itv_le_mem. intros v Hv.
  destruct (H2 v Hv) as [[s1 [Hs1 H1']] [s2 [Hs2 H2']]]. apply (mem_conv s1 s2); auto.
Qed.

Lemma notin_spec (v : Z) (i : itv) : notin v i = true <-> ~ mem v i.
Proof.
  destruct i as [l u]. unfold notin, mem; simpl. rewrite orb_true_iff, !zltb_spec.
  destruct (zle_total l (Fin v)), (zle_total (Fin v) u); try tauto.
  all: split; [intros [H1|H1] [H2 H3]; tauto|].
  all: intros H; destruct l, u; zs; try tauto; lia.
Qed.

Lemma notin_false (v : Z) (i : itv) : notin v i = false <-> mem v i.
Proof.
  pose proof (notin_spec v i) as H. destruct (notin v i); split; intros H'; try congruence.
  - exfalso. apply H in H'; auto.
  - destruct (classic (mem v i)) as [Hm|Hm]; auto. apply H in Hm. discriminate.
Qed.

Lemma mem_neqzero (v : Z) (i : itv) :
  mem v (neqzero i) <-> mem v i /\ (v <> 0 \/ (mem (-1) i /\ mem 1 i)).
Proof.
  destruct i as [l u]. unfold neqzero, mem; simpl. unfold zeqb.
  destruct l, u; zcr.
Qed.

Lemma zsub_zadd (a b : zinf) : zsub a b = zadd a (zneg b).
Proof. destruct a, b; simpl; auto. Qed.

Lemma isub_iadd (i j : itv) : isub i j = iadd i (ineg j).
Proof. destruct i, j; unfold isub, iadd, ineg; simpl. rewrite !zsub_zadd. auto. Qed.

Lemma iadd_sound (i j : itv) (y z : Z) : mem y i -> mem z j -> mem (y + z) (iadd i j).
Proof.
  destruct i as [l u], j as [l' u']; unfold mem, iadd; simpl. intros [H1 H2] [H3 H4].
  destruct l, u, l', u'; zs; try tauto; lia.
Qed.

Lemma iadd_exact (i j : itv) (v : Z) :
  isbot i = false -> isbot j = false ->
  (mem v (iadd i j) <-> exists y z, mem y i /\ mem z j /\ v = y + z).
Proof.
  intros Hi Hj. split; [|intros [y [z [Hy [Hz ->]]]]; apply iadd_sound; auto].
  intros [Hl Hu]. unfold iadd in Hl, Hu; simpl in Hl, Hu.
  pose proof (approx_fst i Hi) as Ai. pose proof (approx_fst j Hj) as Aj.
  pose proof (approx_snd i Hi) as Bi. pose proof (approx_snd j Hj) as Bj.
  pose proof (isbot_fst i Hi) as Ni. pose proof (isbot_fst j Hj) as Nj.
  pose proof (isbot_snd i Hi) as Mi. pose proof (isbot_snd j Hj) as Mj.
  (* lower support *)
  assert (Lo : exists y z, mem y i /\ mem z j /\ y + z <= v).
  { destruct (fst i) as [a| |] eqn:Ea; [|congruence|]; destruct (fst j) as [b| |] eqn:Eb;
      try congruence; simpl in Ai, Aj, Hl; zs.
    - exists a, b; auto.
    - destruct (Aj (v - a)) as [z [Hz Hz']]. exists a, z; split; [auto|split; [auto|lia]].
    - destruct (Ai (v - b)) as [y [Hy Hy']]. exists y, b; split; [auto|split; [auto|lia]].
    - destruct (Aj 0) as [z [Hz Hz']]. destruct (Ai (v - z)) as [y [Hy Hy']].
      exists y, z; split; [auto|split; [auto|lia]]. }
  assert (Up : exists y z, mem y i /\ mem z j /\ v <= y + z).
  { destruct (snd i) as [a| |] eqn:Ea; [| |congruence]; destruct (snd j) as [b| |] eqn:Eb;
      try congruence; simpl in Bi, Bj, Hu; zs.
    - exists a, b; auto.
    - destruct (Bj (v - a)) as [z [Hz Hz']]. exists a, z; split; [auto|split; [auto|lia]].
    - destruct (Bi (v - b)) as [y [Hy Hy']]. exists y, b; split; [auto|split; [auto|lia]].
    - destruct (Bj 0) as [z [Hz Hz']]. destruct (Bi (v - z)) as [y [Hy Hy']].
      exists y, z; split; [auto|split; [auto|lia]]. }
  destruct Lo as [y1 [z1 [Hy1 [Hz1 H1]]]]. destruct Up as [y2 [z2 [Hy2 [Hz2 H2]]]].
  (* discrete intermediate value argument *)
  destruct (Z_le_gt_dec (v - z1) y2) as [Hc|Hc].
  - destruct (Z_le_gt_dec y1 y2) as [Hc'|Hc'].
    + exists (v - z1), z1. split; [apply (mem_conv y1 y2); auto; lia|split; [auto|lia]].
    + (* y2 < y1 *)
      destruct (Z_le_gt_dec (v - z2) y1) as [Hd|Hd].
      * exists (v - z2), z2. split; [apply (mem_conv y2 y1); auto; lia|split; [auto|lia]].
      * exists y1, (v - y1). split; [auto|split; [apply (mem_conv z1 z2); auto; lia|lia]].
  - exists y2, (v - y2). split; [auto|split; [apply (mem_conv z1 z2); auto; lia|lia]].
Qed.

Lemma isub_exact (i j : itv) (v : Z) :
  isbot i = false -> isbot j = false ->
  (mem v (isub i j) <-> exists x z, mem x i /\ mem z j /\ v = x - z).
Proof.
  intros Hi Hj. rewrite isub_iadd, iadd_exact; auto; [|rewrite isbot_ineg; auto].
  split.
  - intros [y [z [Hy [Hz ->]]]]. exists y, (- z). apply mem_ineg in Hz. split; auto. split; auto. lia.
  - intros [y [z [Hy [Hz ->]]]]. exists y, (- z). split; auto. split; [apply mem_ineg; replace (- - z) with z by lia; auto|lia].
Qed.

Lemma imul_sound (i j : itv) (y z : Z) : mem y i -> mem z j -> mem (y * z) (imul i j).
Proof.
  intros Hy Hz. destruct (zmul_corners_sound i j y z Hy Hz) as [L U].
  unfold imul, mem; simpl. rewrite zmin4_le_iff, zle_max4_iff. tauto.
Qed.

Lemma imul_lo (i j : itv) (v : Z) :
  isbot i = false -> isbot j = false -> zle (fst (imul i j)) (Fin v) ->
  exists y z, mem y i /\ mem z j /\ y * z <= v.
Proof.
  intros Hi Hj H. unfold imul in H; simpl in H. rewrite zmin4_le_iff in H.
  destruct H as [H|[H|[H|H]]]; eapply zmul_corner_lo; eauto;
    first [apply approx_fst | apply approx_snd]; auto.
Qed.

Lemma imul_hi (i j : itv) (v : Z) :
  isbot i = false -> isbot j = false -> zle (Fin v) (snd (imul i j)) ->
  exists y z, mem y i /\ mem z j /\ v <= y * z.
Proof.
  intros Hi Hj H. unfold imul in H; simpl in H. rewrite zle_max4_iff in H.
  destruct H as [H|[H|[H|H]]]; eapply zmul_corner_hi; eauto;
    first [apply approx_fst | apply approx_snd]; auto.
Qed.

Lemma imul_mem (i j : itv) (v : Z) :
  isbot i = false -> isbot j = false ->
  (mem v (imul i j) <->
   (exists y z, mem y i /\ mem z j /\ y * z <= v) /\ (exists y z, mem y i /\ mem z j /\ v <= y * z)).
Proof.
  intros Hi Hj. split.
  - intros [H1 H2]. split; [apply imul_lo|apply imul_hi]; auto.
  - intros [[y1 [z1 [Hy1 [Hz1 H1]]]] [y2 [z2 [Hy2 [Hz2 H2]]]]].
    apply (mem_conv (y1 * z1) (y2 * z2)); auto; apply imul_sound; auto.
Qed.

(** [claim 13]: [v notin I] tests non-membership; [neqzero(I)] is the
    smallest interval containing the non-zero elements of [I]; and [neg],
    [add], [sub], [mul] compute the smallest interval containing all
    results of the corresponding operation on elements of the (non-empty)
    input intervals.  (For [add] and [sub] the result is even exact.) *)
Theorem claim_13_interval_arith :
  (forall v i, notin v i = true <-> ~ mem v i) /\
  (forall i, is_smallest (fun v => mem v i /\ v <> 0) (neqzero i)) /\
  (forall i, is_smallest (fun v => exists y, mem y i /\ v = - y) (ineg i)) /\
  (forall i j, isbot i = false -> isbot j = false ->
     is_smallest (fun v => exists y z, mem y i /\ mem z j /\ v = y + z) (iadd i j)) /\
  (forall i j, isbot i = false -> isbot j = false ->
     is_smallest (fun v => exists y z, mem y i /\ mem z j /\ v = y - z) (isub i j)) /\
  (forall i j, isbot i = false -> isbot j = false ->
     is_smallest (fun v => exists y z, mem y i /\ mem z j /\ v = y * z) (imul i j)).
Proof.
  split; [apply notin_spec|]. split; [|split; [|split; [|split]]].
  - intros i. apply is_smallest_intro.
    + intros s [Hs Hs0]. apply mem_neqzero. auto.
    + intros v Hv. apply mem_neqzero in Hv. destruct Hv as [Hv [Hv0|[Hm Hp]]].
      * split; exists v; (split; [split; [exact Hv|exact Hv0]|lia]).
      * destruct (Z.eq_dec v 0) as [->|Hv0].
        -- split; [exists (-1)|exists 1]; (split; [split; [assumption|lia]|lia]).
        -- split; exists v; (split; [split; [exact Hv|exact Hv0]|lia]).
  - intros i. apply is_smallest_intro.
    + intros s [y [Hy ->]]. apply mem_ineg. replace (- - y) with y by lia; auto.
    + intros v Hv. apply mem_ineg in Hv. split; exists v; split; try lia; exists (- v); split; auto; lia.
  - intros i j Hi Hj. apply is_smallest_intro.
    + intros s Hs. apply iadd_exact; auto.
    + intros v Hv. apply iadd_exact in Hv; auto. split; exists v; split; auto; lia.
  - intros i j Hi Hj. apply is_smallest_intro.
    + intros s Hs. apply isub_exact; auto.
    + intros v Hv. apply isub_exact in Hv; auto. split; exists v; split; auto; lia.
  - intros i j Hi Hj. apply is_smallest_intro.
    + intros s [y [z [Hy [Hz ->]]]]. apply imul_sound; auto.
    + intros v Hv. apply imul_mem in Hv; auto.
      destruct Hv as [[y1 [z1 [Hy1 [Hz1 H1]]]] [y2 [z2 [Hy2 [Hz2 H2]]]]].
      split; [exists (y1 * z1)|exists (y2 * z2)]; split; eauto 6.
Qed.

(* ------------------------------------------------------------------ *)
(** * Part 4d: interval functions for floor division (Figure 1-IV) *)

(** [fdiv+([yl,yu],[zl,zu])] (precondition: [zl <> 0 /\ zu <> 0]). *)
Definition fdivp (Y Z : itv) : itv :=
  (zmin4 (zfloor (fst Y) (fst Z)) (zfloor (fst Y) (snd Z)) (zfloor (snd Y) (fst Z)) (zfloor (snd Y) (snd Z)),
   zmax4 (zfloor (fst Y) (fst Z)) (zfloor (fst Y) (snd Z)) (zfloor (snd Y) (fst Z)) (zfloor (snd Y) (snd Z))).

(** [fnum+([xl,xu],[zl,zu])]. *)
Definition fnum (X Z : itv) : itv :=
  (zmin (zmul (fst X) (fst Z)) (zmul (fst X) (snd Z)),
   if zleb (Fin 0) (snd X) then zadd (zmul (snd X) (snd Z)) (zsub (snd Z) (Fin 1))
   else zsub (zmul (zadd (snd X) (Fin 1)) (fst Z)) (Fin 1)).

(** [a <- E; k]: refine the interval [a] with [E], returning it if it is
    empty, otherwise continuing with [k]. *)
Definition rf (a e : itv) (k : itv -> itv) : itv :=
  let a' := imeet a e in if isbot a' then a' else k a'.

(** [fden+([xl,xu],[yl,yu])]. *)
Definition fden (X Y : itv) : itv :=
  let xl := fst X in let xu := snd X in let yl := fst Y in let yu := snd Y in
  let k := fun z : itv =>
    if zltb (Fin (-1)) xu then rf z (zadd (zfloor yl (zadd xu (Fin 1))) (Fin 1), PInf) (fun z => z)
    else if negb (zeqb xu (Fin (-1))) then
      rf z (NInf, zsub (zceil yl (zadd xu (Fin 1))) (Fin 1)) (fun z => z)
    else if zleb (Fin 0) yl then ibot
    else z in
  let z := (Fin 1, PInf) in
  if zltb (Fin 0) xl then rf z (NInf, zfloor yu xl) k
  else if negb (zeqb xl (Fin 0)) then rf z (zceil yu xl, PInf) k
  else if zltb yu (Fin 0) then ibot
  else k z.

Lemma pos_mem (Z0 : itv) (z : Z) : zle (Fin 1) (fst Z0) -> mem z Z0 -> 1 <= z.
Proof. intros H [H1 _]. pose proof (zle_trans _ _ _ H H1). zs. lia. Qed.

Lemma pos_snd (Z0 : itv) : isbot Z0 = false -> zle (Fin 1) (fst Z0) -> zle (Fin 1) (snd Z0).
Proof. intros Hb H. eapply zle_trans; [exact H|]. apply isbot_le; auto. Qed.

Lemma fdivp_sound (Y Z0 : itv) (y z : Z) :
  mem y Y -> mem z Z0 -> zle (Fin 1) (fst Z0) -> mem (y / z) (fdivp Y Z0).
Proof.
  intros Hy Hz H1. destruct (zfloor_corners_sound Y Z0 y z Hy Hz H1) as [L U].
  unfold fdivp, mem; simpl. rewrite zmin4_le_iff, zle_max4_iff. tauto.
Qed.

Lemma fdivp_lo (Y Z0 : itv) (v : Z) :
  isbot Y = false -> isbot Z0 = false -> zle (Fin 1) (fst Z0) ->
  zle (fst (fdivp Y Z0)) (Fin v) -> exists y z, mem y Y /\ mem z Z0 /\ y / z <= v.
Proof.
  intros HY HZ H1 H. unfold fdivp in H; simpl in H. rewrite zmin4_le_iff in H.
  assert (Hpos : forall z, mem z Z0 -> 1 <= z) by (intros; eapply pos_mem; eauto).
  pose proof (pos_snd _ HZ H1).
  pose proof (approx_fst Y HY). pose proof (approx_snd Y HY).
  pose proof (approx_fst Z0 HZ). pose proof (approx_snd Z0 HZ).
  destruct H as [H|[H|[H|H]]].
  - apply (zfloor_corner_lo Y Z0 (fst Y) (fst Z0) v); auto.
  - apply (zfloor_corner_lo Y Z0 (fst Y) (snd Z0) v); auto.
  - apply (zfloor_corner_lo Y Z0 (snd Y) (fst Z0) v); auto.
  - apply (zfloor_corner_lo Y Z0 (snd Y) (snd Z0) v); auto.
Qed.

Lemma fdivp_hi (Y Z0 : itv) (v : Z) :
  isbot Y = false -> isbot Z0 = false -> zle (Fin 1) (fst Z0) ->
  zle (Fin v) (snd (fdivp Y Z0)) -> exists y z, mem y Y /\ mem z Z0 /\ v <= y / z.
Proof.
  intros HY HZ H1 H. unfold fdivp in H; simpl in H. rewrite zle_max4_iff in H.
  assert (Hpos : forall z, mem z Z0 -> 1 <= z) by (intros; eapply pos_mem; eauto).
  pose proof (pos_snd _ HZ H1).
  pose proof (approx_fst Y HY). pose proof (approx_snd Y HY).
  pose proof (approx_fst Z0 HZ). pose proof (approx_snd Z0 HZ).
  destruct H as [H|[H|[H|H]]].
  - apply (zfloor_corner_hi Y Z0 (fst Y) (fst Z0) v); auto.
  - apply (zfloor_corner_hi Y Z0 (fst Y) (snd Z0) v); auto.
  - apply (zfloor_corner_hi Y Z0 (snd Y) (fst Z0) v); auto.
  - apply (zfloor_corner_hi Y Z0 (snd Y) (snd Z0) v); auto.
Qed.

Lemma fnum_sound (X0 Z0 : itv) (x y z : Z) :
  mem x X0 -> mem z Z0 -> zle (Fin 1) (fst Z0) -> x * z <= y -> y < (x + 1) * z ->
  mem y (fnum X0 Z0).
Proof.
  intros Hx Hz H1 Hxy Hyx. assert (Hz1 := pos_mem _ _ H1 Hz). split.
  - unfold fnum; simpl. rewrite zmin_le_iff.
    destruct Hz as [Hz1' Hz2']. destruct Hx as [Hx1 Hx2].
    destruct (zmul_between_r (fst X0) _ _ _ Hz1' Hz2') as [L _].
    assert (M : zle (zmul (fst X0) (Fin z)) (Fin y)).
    { eapply zle_trans; [apply zmul_mono_l; [zs; lia|exact Hx1]|]. simpl; zs; lia. }
    destruct L as [L|L]; [left|right]; eapply zle_trans; eauto.
  - unfold fnum; simpl. destruct Hx as [Hx1 Hx2]. destruct Hz as [Hz1' Hz2'].
    destruct (snd X0) as [a| |], (snd Z0) as [b| |], (fst Z0) as [c| |];
      unfold zmul, is_zero, sgne, zneg_sign, zltb; simpl; zs; zatoms; zs; try tauto; try lia; nia.
Qed.

Lemma fnum_lo (X0 Z0 : itv) (v : Z) :
  isbot X0 = false -> isbot Z0 = false ->
  zle (fst (fnum X0 Z0)) (Fin v) -> exists x z, mem x X0 /\ mem z Z0 /\ x * z <= v.
Proof.
  intros HX HZ H. unfold fnum in H; simpl in H. rewrite zmin_le_iff in H.
  pose proof (approx_fst X0 HX). pose proof (approx_fst Z0 HZ). pose proof (approx_snd Z0 HZ).
  destruct H as [H|H].
  - apply (zmul_corner_lo X0 Z0 (fst X0) (fst Z0) v); auto.
  - apply (zmul_corner_lo X0 Z0 (fst X0) (snd Z0) v); auto.
Qed.

Lemma fnum_hi (X0 Z0 : itv) (v : Z) :
  isbot X0 = false -> isbot Z0 = false -> zle (Fin 1) (fst Z0) ->
  zle (Fin v) (snd (fnum X0 Z0)) -> exists x z, mem x X0 /\ mem z Z0 /\ v < (x + 1) * z.
Proof.
  intros HX HZ H1 H. unfold fnum in H; simpl in H.
  pose proof (approx_snd X0 HX) as AX. pose proof (approx_snd Z0 HZ) as AZ.
  pose proof (approx_fst Z0 HZ) as AZ'. pose proof (pos_snd _ HZ H1) as H2.
  pose proof (isbot_snd X0 HX) as NX.
  destruct (fst Z0) as [c| |] eqn:Ec; zs; try tauto;
    [|exfalso; apply (isbot_fst Z0); auto]. simpl in AZ'.
  destruct (snd X0) as [a| |] eqn:Ea; try congruence; simpl in AX.
  - destruct (snd Z0) as [b| |] eqn:Eb; zs; try tauto; simpl in AZ;
      unfold zmul, is_zero, sgne, zneg_sign, zltb in H; simpl in H; zatoms; zs; try tauto.
    + exists a, b. split; [auto|split; [auto|nia]].
    + exists a, c. split; [auto|split; [auto|nia]].
    + destruct (AZ (Z.max 1 (v + 1))) as [z [Hz Hz']]. exists a, z.
      split; [auto|split; [auto|nia]].
    + destruct (AZ (Z.max 1 (v + 1))) as [z [Hz Hz']]. exists a, z.
      split; [auto|split; [auto|nia]].
    + exists a, c. split; [auto|split; [auto|nia]].
  - destruct (AX (Z.max 0 v)) as [x [Hx Hx']]. exists x, c.
    split; [auto|split; [auto|nia]].
Qed.

Lemma mem_rf (a e : itv) (k : itv -> itv) (v : Z) :
  (forall b w, mem w (k b) -> mem w b) -> (mem v (rf a e k) <-> mem v (k (imeet a e))).
Proof.
  intros Hk. unfold rf. destruct (isbot (imeet a e)) eqn:E; [|tauto].
  split; intros H.
  - rewrite isbot_true_iff in E. exfalso; eapply E; eauto.
  - apply Hk in H. rewrite isbot_true_iff in E. exfalso; eapply E; eauto.
Qed.

Lemma rf_id (a e : itv) : rf a e (fun z => z) = imeet a e.
Proof. unfold rf. destruct (isbot (imeet a e)); auto. Qed.

Definition fden_P1 (X0 Y : itv) (v : Z) : Prop :=
  if zltb (Fin 0) (fst X0) then zle (Fin v) (zfloor (snd Y) (fst X0))
  else if negb (zeqb (fst X0) (Fin 0)) then zle (zceil (snd Y) (fst X0)) (Fin v)
  else zltb (snd Y) (Fin 0) = false.

Definition fden_P2 (X0 Y : itv) (v : Z) : Prop :=
  if zltb (Fin (-1)) (snd X0) then zle (zadd (zfloor (fst Y) (zadd (snd X0) (Fin 1))) (Fin 1)) (Fin v)
  else if negb (zeqb (snd X0) (Fin (-1))) then
    zle (Fin v) (zsub (zceil (fst Y) (zadd (snd X0) (Fin 1))) (Fin 1))
  else zleb (Fin 0) (fst Y) = false.

Lemma mem_fden (X0 Y : itv) (v : Z) :
  mem v (fden X0 Y) <-> 1 <= v /\ fden_P1 X0 Y v /\ fden_P2 X0 Y v.
Proof.
  set (k := fun z : itv =>
    if zltb (Fin (-1)) (snd X0) then
      rf z (zadd (zfloor (fst Y) (zadd (snd X0) (Fin 1))) (Fin 1), PInf) (fun z => z)
    else if negb (zeqb (snd X0) (Fin (-1))) then
      rf z (NInf, zsub (zceil (fst Y) (zadd (snd X0) (Fin 1))) (Fin 1)) (fun z => z)
    else if zleb (Fin 0) (fst Y) then ibot
    else z).
  assert (Hk : forall z w, mem w (k z) <-> mem w z /\ fden_P2 X0 Y w).
  { intros z w. unfold k, fden_P2.
    destruct (zltb (Fin (-1)) (snd X0)); [rewrite rf_id, mem_meet; unfold mem at 2; simpl;
      split; [intros [H1 [H2 H3]]; auto|intros [H1 H2]; split; auto; split; auto; apply zle_pinf]|].
    destruct (negb (zeqb (snd X0) (Fin (-1)))); [rewrite rf_id, mem_meet; unfold mem at 2; simpl;
      split; [intros [H1 [H2 H3]]; auto|intros [H1 H2]; split; auto; split; auto; apply zle_ninf]|].
    destruct (zleb (Fin 0) (fst Y)).
    - split; [intros [H _]; exact (match H with end)|intros [_ H]; discriminate].
    - tauto. }
  assert (Hkr : forall b w, mem w (k b) -> mem w b) by (intros b w H; apply Hk in H; tauto).
  unfold fden, fden_P1. fold k.
  destruct (zltb (Fin 0) (fst X0)).
  - rewrite mem_rf, Hk, mem_meet; auto. unfold mem; simpl. zs.
    split; [intros [[[H1 _] [_ H2]] H3]; auto|intros [H1 [H2 H3]]; repeat split; auto].
  - destruct (negb (zeqb (fst X0) (Fin 0))).
    + rewrite mem_rf, Hk, mem_meet; auto. unfold mem; simpl. zs.
      split; [intros [[[H1 _] [H2 _]] H3]; auto|intros [H1 [H2 H3]]; repeat split; auto].
    + destruct (zltb (snd Y) (Fin 0)).
      * split; [intros [H _]; exact (match H with end)|intros [_ [H _]]; discriminate].
      * change (mem v (k (Fin 1, PInf)) <-> 1 <= v /\ false = false /\ fden_P2 X0 Y v).
        rewrite Hk. unfold mem at 1; simpl. zs.
        split; [intros [[H1 _] H2]; auto|intros [H1 [_ H2]]; split; auto].
Qed.

Lemma floor_pos_iff (a b v : Z) : 0 < a -> (v <= b / a <-> a * v <= b).
Proof. intros H. rewrite div_ge_iff by lia. rewrite Z.mul_comm. tauto. Qed.

Lemma floor_pos_lt_iff (a b v : Z) : 0 < a -> (b / a + 1 <= v <-> b < a * v).
Proof.
  intros H. assert (E : b / a + 1 <= v <-> b / a <= v - 1) by lia. rewrite E, div_le_iff by lia.
  replace (v - 1 + 1) with v by lia. rewrite Z.mul_comm. tauto.
Qed.

Lemma opp_div_neg (a b : Z) : a < 0 -> (- b) / a = b / (- a).
Proof. intros H. rewrite <- (Z.div_opp_opp b (- a)) by lia. f_equal; lia. Qed.

Lemma ceil_neg_iff (a b v : Z) : a < 0 -> (- ((- b) / a) <= v <-> a * v <= b).
Proof.
  intros H. rewrite opp_div_neg by lia.
  assert (E : - (b / - a) <= v <-> - v <= b / - a) by lia. rewrite E, div_ge_iff by lia.
  split; intros; nia.
Qed.

Lemma ceil_neg_lt_iff (a b v : Z) : a < 0 -> (v <= - ((- b) / a) - 1 <-> b < a * v).
Proof.
  intros H. rewrite opp_div_neg by lia.
  assert (E : v <= - (b / - a) - 1 <-> b / - a <= - v - 1) by lia. rewrite E, div_le_iff by lia.
  replace (- v - 1 + 1) with (- v) by lia. split; intros; nia.
Qed.

Lemma fden_P1_iff (X0 Y : itv) (v : Z) :
  isbot X0 = false -> isbot Y = false -> 1 <= v ->
  (fden_P1 X0 Y v <-> exists x y, mem x X0 /\ mem y Y /\ x * v <= y).
Proof.
  intros HX HY Hv. unfold fden_P1.
  pose proof (approx_fst X0 HX) as AX. pose proof (approx_snd Y HY) as AY.
  pose proof (isbot_fst X0 HX) as NX. pose proof (isbot_snd Y HY) as NY.
  assert (MX : forall x, mem x X0 -> zle (fst X0) (Fin x)) by (intros x [H _]; exact H).
  assert (MY : forall y, mem y Y -> zle (Fin y) (snd Y)) by (intros y [_ H]; exact H).
  destruct (fst X0) as [a| |] eqn:Ea; [|congruence|];
    destruct (snd Y) as [b| |] eqn:Eb; try congruence; simpl in AX, AY.
  all: unfold zfloor, zceil, zltb, zeqb, zneg; simpl; unfold zltb; simpl; zs; zatoms; zs.
  all: split; [intros Hc|intros [x [y [Hx [Hy Hxy]]]]; pose proof (MX x Hx); pose proof (MY y Hy)].
  all: try rewrite ceil_neg_iff in * by lia; try rewrite floor_pos_iff in * by lia.
  all: try solve [auto | lia | nia | tauto | discriminate].
  all: first [ exists a, b; split; [auto|split; [auto|nia]]
    | destruct (AY (a*v)) as [y [Hy Hy']]; exists a, y; split; [auto|split; [auto|nia]]
    | destruct (AX (Z.min 0 b)) as [x [Hx Hx']]; exists x, b; split; [auto|split; [auto|nia]]
    | destruct (AX 0) as [x [Hx Hx']]; destruct (AY 0) as [y [Hy Hy']]; exists x, y;
      split; [auto|split; [auto|nia]] ].
Qed.

Lemma fden_P2_iff (X0 Y : itv) (v : Z) :
  isbot X0 = false -> isbot Y = false -> 1 <= v ->
  (fden_P2 X0 Y v <-> exists x y, mem x X0 /\ mem y Y /\ y < (x + 1) * v).
Proof.
  intros HX HY Hv. unfold fden_P2.
  pose proof (approx_snd X0 HX) as AX. pose proof (approx_fst Y HY) as AY.
  pose proof (isbot_snd X0 HX) as NX. pose proof (isbot_fst Y HY) as NY.
  assert (MX : forall x, mem x X0 -> zle (Fin x) (snd X0)) by (intros x [_ H]; exact H).
  assert (MY : forall y, mem y Y -> zle (fst Y) (Fin y)) by (intros y [H _]; exact H).
  destruct (snd X0) as [a| |] eqn:Ea; [| |congruence];
    destruct (fst Y) as [b| |] eqn:Eb; try congruence; simpl in AX, AY.
  all: unfold zfloor, zceil, zltb, zeqb, zneg, zadd, zsub; simpl; unfold zltb; simpl; zs; zatoms; zs.
  all: split; [intros Hc|intros [x [y [Hx [Hy Hxy]]]]; pose proof (MX x Hx); pose proof (MY y Hy)].
  all: try rewrite ceil_neg_lt_iff in * by lia; try rewrite floor_pos_lt_iff in * by lia.
  all: try solve [auto | lia | nia | tauto | discriminate].
  all: first [ exists a, b; split; [auto|split; [auto|nia]]
    | destruct (AY ((a + 1) * v - 1)) as [y [Hy Hy']]; exists a, y; split; [auto|split; [auto|nia]]
    | destruct (AX (Z.max 0 b)) as [x [Hx Hx']]; exists x, b; split; [auto|split; [auto|nia]]
    | destruct (AX 0) as [x [Hx Hx']]; destruct (AY (-1)) as [y [Hy Hy']]; exists x, y;
      split; [auto|split; [auto|nia]] ].
Qed.

(** Semantic characterization of [fden+]: [z] is kept iff [z >= 1] and
    both "half-constraints" [x * z <= y] and [y < (x+1) * z] are
    satisfiable. *)
Lemma mem_fden_iff (X0 Y : itv) (v : Z) :
  isbot X0 = false -> isbot Y = false ->
  (mem v (fden X0 Y) <-> 1 <= v /\ (exists x y, mem x X0 /\ mem y Y /\ x * v <= y) /\
                         (exists x y, mem x X0 /\ mem y Y /\ y < (x + 1) * v)).
Proof.
  intros HX HY. rewrite mem_fden. split.
  - intros [H1 [H2 H3]]. rewrite fden_P1_iff, fden_P2_iff in *; auto.
  - intros [H1 [H2 H3]]. rewrite fden_P1_iff, fden_P2_iff; auto.
Qed.

Lemma floor_eq (x y z : Z) : 0 < z -> x * z <= y -> y < (x + 1) * z -> y / z = x.
Proof. intros Hz H1 H2. apply Z.le_antisymm; [apply div_le_iff; lia|apply div_ge_iff; lia]. Qed.

Lemma floor_spec (y z : Z) : 0 < z -> (y / z) * z <= y /\ y < (y / z + 1) * z.
Proof. intros Hz. split; [apply div_ge_iff; lia|apply div_le_iff; lia]. Qed.

(** The two half-constraints can be satisfied simultaneously. *)
Lemma fden_exact (X0 Y : itv) (v : Z) : 1 <= v ->
  (exists x y, mem x X0 /\ mem y Y /\ x * v <= y) ->
  (exists x y, mem x X0 /\ mem y Y /\ y < (x + 1) * v) ->
  exists x y, mem x X0 /\ mem y Y /\ x * v <= y /\ y < (x + 1) * v.
Proof.
  intros Hv [x1 [y1 [Hx1 [Hy1 H1]]]] [x2 [y2 [Hx2 [Hy2 H2]]]].
  destruct (floor_spec y1 v) as [F1 F2]; [lia|].
  assert (Hm : x1 <= y1 / v) by (apply div_ge_iff; lia).
  destruct (Z_le_gt_dec x1 x2) as [Hle|Hgt].
  - destruct (Z_le_gt_dec (y1 / v) x2) as [Hm2|Hm2].
    + exists (y1 / v), y1. split; [apply (mem_conv x1 x2); auto|]. split; [auto|lia].
    + exists x2, (Z.max y2 (x2 * v)). split; [auto|]. split.
      * apply (mem_conv y2 y1); auto; nia.
      * nia.
  - exists x1, (x1 * v). split; [auto|]. split; [apply (mem_conv y2 y1); auto; nia|nia].
Qed.

Lemma fst_meet_ge (l : zinf) (a e : itv) : zle l (fst e) -> zle l (fst (imeet a e)).
Proof.
  intros H. unfold imeet, curlywedge; simpl. apply zle_max_iff. auto.
Qed.

Lemma fden_fst (X0 Y : itv) : zle (Fin 1) (fst (fden X0 Y)).
Proof.
  assert (Hrf : forall z e k, zle (Fin 1) (fst z) ->
            (forall w, zle (Fin 1) (fst w) -> zle (Fin 1) (fst (k w))) ->
            zle (Fin 1) (fst (rf z e k))).
  { intros z e k Hz Hk. unfold rf. destruct (isbot (imeet z e)).
    - unfold imeet, curlywedge; simpl. apply zle_max_iff; auto.
    - apply Hk. unfold imeet, curlywedge; simpl. apply zle_max_iff; auto. }
  assert (Hid : forall w : itv, zle (Fin 1) (fst w) -> zle (Fin 1) (fst w)) by auto.
  assert (Hk : forall z : itv, zle (Fin 1) (fst z) -> zle (Fin 1) (fst
    (if zltb (Fin (-1)) (snd X0) then
       rf z (zadd (zfloor (fst Y) (zadd (snd X0) (Fin 1))) (Fin 1), PInf) (fun z => z)
     else if negb (zeqb (snd X0) (Fin (-1))) then
       rf z (NInf, zsub (zceil (fst Y) (zadd (snd X0) (Fin 1))) (Fin 1)) (fun z => z)
     else if zleb (Fin 0) (fst Y) then ibot else z))).
  { intros z Hz. destruct (zltb _ _); [apply Hrf; auto|].
    destruct (negb _); [apply Hrf; auto|]. destruct (zleb _ _); auto. apply zle_pinf. }
  unfold fden.
  destruct (zltb (Fin 0) (fst X0)); [apply Hrf; [zs; lia|exact Hk]|].
  destruct (negb (zeqb (fst X0) (Fin 0))); [apply Hrf; [zs; lia|exact Hk]|].
  destruct (zltb (snd Y) (Fin 0)); [apply zle_pinf|]. apply Hk. zs; lia.
Qed.

(** Solutions of [x = fdiv+(y, z)] within intervals [X0], [Y0], [Z0]. *)
Definition fsol (X0 Y0 Z0 : itv) (x y z : Z) : Prop :=
  mem x X0 /\ mem y Y0 /\ mem z Z0 /\ 1 <= z /\ x = y / z.

Lemma fden_sol (X0 Y : itv) (v : Z) : isbot X0 = false -> isbot Y = false ->
  mem v (fden X0 Y) -> 1 <= v /\ exists x y, mem x X0 /\ mem y Y /\ x = y / v.
Proof.
  intros HX HY Hv. apply mem_fden_iff in Hv; auto. destruct Hv as [Hv [H1 H2]].
  destruct (fden_exact X0 Y v Hv H1 H2) as [x [y [Hx [Hy [L U]]]]].
  split; auto. exists x, y. split; [auto|split; [auto|]]. symmetry; apply floor_eq; lia.
Qed.

(** Step [d(z) <- fden+(d(x), d(y))] keeps exactly the projection of the
    solutions on [z]. *)
Lemma fdivp_step_z (X0 Y0 Z0 : itv) (v : Z) : isbot X0 = false -> isbot Y0 = false ->
  mem v (imeet Z0 (fden X0 Y0)) -> exists x y, fsol X0 Y0 Z0 x y v.
Proof.
  intros HX HY Hv. apply mem_meet in Hv. destruct Hv as [Hv0 Hv1].
  destruct (fden_sol X0 Y0 v HX HY Hv1) as [H1 [x [y [Hx [Hy E]]]]].
  exists x, y. split; [auto|split; [auto|split; [auto|split; auto]]].
Qed.

Lemma fdivp_step_y (X0 Y0 Z0 Z1 : itv) (v : Z) :
  Z1 = imeet Z0 (fden X0 Y0) -> isbot X0 = false -> isbot Y0 = false -> isbot Z1 = false ->
  mem v (imeet Y0 (fnum X0 Z1)) ->
  (exists x y z, fsol X0 Y0 Z0 x y z /\ y <= v) /\ (exists x y z, fsol X0 Y0 Z0 x y z /\ v <= y).
Proof.
  intros HZ1 HX HY HZ1nb Hv. apply mem_meet in Hv. destruct Hv as [Hv0 [L U]].
  assert (Z1pos : zle (Fin 1) (fst Z1)) by (subst; apply fst_meet_ge, fden_fst).
  assert (Hz1 : forall z, mem z Z1 -> exists x y, fsol X0 Y0 Z0 x y z)
    by (intros; subst; apply fdivp_step_z; auto).
  split.
  - destruct (fnum_lo X0 Z1 v HX HZ1nb L) as [x1 [z1 [Hx1 [Hz1m Hle]]]].
    destruct (Hz1 z1 Hz1m) as [x' [y' [Hx' [Hy' [Hz' [Hz1' E']]]]]].
    destruct (Z_le_gt_dec y' v) as [Hy'v|Hy'v].
    + exists x', y', z1. split; [split; [auto|split; [auto|split; auto]]|lia].
    + exists (v / z1), v, z1. split; [|lia]. split; [|split; [auto|split; [auto|split; auto]]].
      apply (mem_conv x1 x'); auto.
      * apply div_ge_iff; lia.
      * rewrite E'. apply div_mono_num; lia.
  - destruct (fnum_hi X0 Z1 v HX HZ1nb Z1pos U) as [x2 [z2 [Hx2 [Hz2m Hlt]]]].
    destruct (Hz1 z2 Hz2m) as [x' [y' [Hx' [Hy' [Hz' [Hz2' E']]]]]].
    destruct (Z_le_gt_dec v y') as [Hy'v|Hy'v].
    + exists x', y', z2. split; [split; [auto|split; [auto|split; auto]]|lia].
    + exists (v / z2), v, z2. split; [|lia]. split; [|split; [auto|split; [auto|split; auto]]].
      apply (mem_conv x' x2); auto.
      * rewrite E'. apply div_mono_num; lia.
      * apply div_le_iff; lia.
Qed.

Lemma fdivp_step_x (X0 Y0 Z0 Z1 Y1 : itv) (v : Z) :
  Z1 = imeet Z0 (fden X0 Y0) -> Y1 = imeet Y0 (fnum X0 Z1) ->
  isbot X0 = false -> isbot Y0 = false -> isbot Z1 = false -> isbot Y1 = false ->
  mem v (imeet X0 (fdivp Y1 Z1)) ->
  (exists x y z, fsol X0 Y0 Z0 x y z /\ x <= v) /\ (exists x y z, fsol X0 Y0 Z0 x y z /\ v <= x).
Proof.
  intros HZ1 HY1 HX HY HZ1nb HY1nb Hv. apply mem_meet in Hv. destruct Hv as [Hv0 [L U]].
  assert (Z1pos : zle (Fin 1) (fst Z1)) by (subst; apply fst_meet_ge, fden_fst).
  assert (Hz1 : forall z, mem z Z1 -> exists x y, fsol X0 Y0 Z0 x y z)
    by (intros; subst; apply fdivp_step_z; auto).
  assert (Hy1 : forall y, mem y Y1 -> mem y Y0) by (intros y Hy; subst; apply mem_meet in Hy; tauto).
  split.
  - destruct (fdivp_lo Y1 Z1 v HY1nb HZ1nb Z1pos L) as [y0 [z0 [Hy0 [Hz0 Hm]]]].
    destruct (Hz1 z0 Hz0) as [x' [y' [Hx' [Hy' [Hz' [Hz0' E']]]]]].
    destruct (floor_spec y0 z0) as [F1 F2]; [lia|]. destruct (floor_spec y' z0) as [G1 G2]; [lia|].
    rewrite <- E' in G1, G2.
    destruct (Z_lt_ge_dec (y0 / z0) (Z.min x' v)) as [Hlt|Hge].
    + assert (Ht : mem (Z.min x' v) X0).
      { destruct (Z.le_ge_cases x' v); [rewrite Z.min_l|rewrite Z.min_r]; auto. }
      exists (Z.min x' v), (Z.min x' v * z0), z0. split; [|lia].
      split; [auto|split; [|split; [auto|split; [auto|]]]].
      * apply (mem_conv y0 y'); auto; nia.
      * rewrite div_mul_id; lia.
    + exists (y0 / z0), y0, z0. split; [|lia]. split; [|split; [auto|split; [auto|split; auto]]].
      destruct (Z.le_ge_cases x' v) as [Hle|Hle].
      * rewrite Z.min_l in Hge by auto. apply (mem_conv x' v); auto; lia.
      * rewrite Z.min_r in Hge by auto. replace (y0 / z0) with v by lia. auto.
  - destruct (fdivp_hi Y1 Z1 v HY1nb HZ1nb Z1pos U) as [y0 [z0 [Hy0 [Hz0 Hm]]]].
    destruct (Hz1 z0 Hz0) as [x' [y' [Hx' [Hy' [Hz' [Hz0' E']]]]]].
    destruct (floor_spec y0 z0) as [F1 F2]; [lia|]. destruct (floor_spec y' z0) as [G1 G2]; [lia|].
    rewrite <- E' in G1, G2.
    destruct (Z_lt_ge_dec (Z.max x' v) (y0 / z0)) as [Hlt|Hge].
    + assert (Ht : mem (Z.max x' v) X0).
      { destruct (Z.le_ge_cases x' v); [rewrite Z.max_r|rewrite Z.max_l]; auto. }
      exists (Z.max x' v), (Z.max y' (Z.max x' v * z0)), z0. split; [|lia].
      split; [auto|split; [|split; [auto|split; [auto|]]]].
      * apply (mem_conv y' y0); auto; nia.
      * symmetry. apply floor_eq; nia.
    + exists (y0 / z0), y0, z0. split; [|lia]. split; [|split; [auto|split; [auto|split; auto]]].
      destruct (Z.le_ge_cases x' v) as [Hle|Hle].
      * rewrite Z.max_r in Hge by auto. replace (y0 / z0) with v by lia. auto.
      * rewrite Z.max_l in Hge by auto. apply (mem_conv v x'); auto; lia.
Qed.


(** Integer divisions.  [Z.div] rounds towards [-oo], hence
    [floor_div y z = floor(y/z)] and [ceil_div y z = ceil(y/z)] for
    [z <> 0].  For truncated division, [y/z >= 0] iff [y * z >= 0]
    (when [z <> 0]). *)
Definition floor_div (y z : Z) : Z := y / z.
Definition ceil_div (y z : Z) : Z := - ((- y) / z).
Definition trunc_div (y z : Z) : Z := if 0 <=? y * z then floor_div y z else ceil_div y z.
Definition eucl_div (y z : Z) : Z := if 0 <? z then floor_div y z else ceil_div y z.

Inductive op : Type := OAdd | OSub | OMul | OFdiv | OCdiv | OTdiv | OEdiv | OFdivP
  | OTmod | OFmod | OCmod | OEmod.

(** Semantics of [x = y op z]. *)
Definition rel_op (o : op) (x y z : Z) : Prop :=
  match o with
  | OAdd => x = y + z
  | OSub => x = y - z
  | OMul => x = y * z
  | OFdiv => z <> 0 /\ x = floor_div y z
  | OCdiv => z <> 0 /\ x = ceil_div y z
  | OTdiv => z <> 0 /\ x = trunc_div y z
  | OEdiv => z <> 0 /\ x = eucl_div y z
  | OFdivP => (z <> 0 /\ x = floor_div y z) /\ 0 < z
  | OTmod => z <> 0 /\ x = y - z * trunc_div y z
  | OFmod => z <> 0 /\ x = y - z * floor_div y z
  | OCmod => z <> 0 /\ x = y - z * ceil_div y z
  | OEmod => z <> 0 /\ x = y - z * eucl_div y z
  end.

(** Arithmetic case analyses used for Theorem 3. *)
Lemma div_opp_den (y z : Z) : z <> 0 -> y / (- z) = (- y) / z.
Proof. intros Hz. rewrite <- (Z.div_opp_opp (- y) z) by auto. rewrite Z.opp_involutive. reflexivity. Qed.

Lemma fdiv_cases (x y z : Z) :
  ((z <> 0 /\ x = floor_div y z) /\ 0 < z) \/ ((- z <> 0 /\ x = floor_div (- y) (- z)) /\ 0 < - z)
  <-> z <> 0 /\ x = floor_div y z.
Proof.
  unfold floor_div. split.
  - intros [[[H1 H2] H3]|[[H1 H2] H3]]; split; auto; try lia.
    rewrite H2. apply Z.div_opp_opp; lia.
  - intros [H1 H2]. destruct (Z_lt_ge_dec 0 z); [left; auto|right].
    split; [split; [lia|]|lia]. rewrite Z.div_opp_opp by lia. auto.
Qed.

Lemma cdiv_cases (x y z : Z) :
  ((z <> 0 /\ - x = floor_div (- y) z) /\ 0 < z) \/ ((- z <> 0 /\ - x = floor_div y (- z)) /\ 0 < - z)
  <-> z <> 0 /\ x = ceil_div y z.
Proof.
  unfold floor_div, ceil_div. split.
  - intros [[[H1 H2] H3]|[[H1 H2] H3]]; split; try lia.
    rewrite div_opp_den in H2 by lia. lia.
  - intros [H1 H2]. destruct (Z_lt_ge_dec 0 z).
    + left. split; [split; [auto|lia]|auto].
    + right. split; [split; [lia|]|lia]. rewrite div_opp_den by lia. lia.
Qed.

Lemma ediv_cases (x y z : Z) :
  ((z <> 0 /\ x = floor_div y z) /\ 0 < z) \/ ((- z <> 0 /\ - x = floor_div y (- z)) /\ 0 < - z)
  <-> z <> 0 /\ x = eucl_div y z.
Proof.
  unfold eucl_div. destruct (Z.ltb_spec 0 z); unfold floor_div, ceil_div; split.
  - intros [[[H1 H2] H3]|[[H1 H2] H3]]; split; lia.
  - intros [H1 H2]. left. auto.
  - intros [[[H1 H2] H3]|[[H1 H2] H3]]; split; try lia. rewrite div_opp_den in H2 by lia. lia.
  - intros [H1 H2]. right. split; [split; [lia|]|lia]. rewrite div_opp_den by lia. lia.
Qed.

Lemma tdiv_cases (x y z : Z) :
  (((((z <> 0 /\ x = floor_div y z) /\ 0 < z) /\ 0 <= y) \/
    (((- z <> 0 /\ - x = floor_div y (- z)) /\ 0 < - z) /\ 0 <= y)) \/
   (((z <> 0 /\ - x = floor_div (- y) z) /\ 0 < z) /\ y <= 0)) \/
  (((- z <> 0 /\ x = floor_div (- y) (- z)) /\ 0 < - z) /\ y <= 0)
  <-> z <> 0 /\ x = trunc_div y z.
Proof.
  unfold trunc_div, floor_div, ceil_div. split.
  - intros [[[ [[[H1 H2] H3] H4] | [[[H1 H2] H3] H4] ] | [[[H1 H2] H3] H4] ] | [[[H1 H2] H3] H4] ];
      split; try lia; destruct (Z.leb_spec 0 (y * z)); try nia.
    + assert (y = 0) by nia. subst y. rewrite !Z.div_0_l in * by lia. lia.
    + rewrite div_opp_den in H2 by lia. lia.
    + assert (y = 0) by nia. subst y. simpl in H2. rewrite !Z.div_0_l in * by lia. lia.
    + rewrite Z.div_opp_opp in H2 by lia. auto.
  - intros [H1 H2]. destruct (Z.leb_spec 0 (y * z)); destruct (Z_lt_ge_dec 0 z).
    + left; left; left. split; [split; [split; auto|auto]|nia].
    + right. split; [split; [split; [lia|]|lia]|nia]. rewrite Z.div_opp_opp by lia. auto.
    + left; right. split; [split; [split; [auto|lia]|auto]|nia].
    + left; left; right. split; [split; [split; [lia|]|lia]|nia]. rewrite div_opp_den by lia. lia.
Qed.

(** [claim 18]: for [z <> 0], [x = y * z] iff [y = cdiv(x, z)] and
    [y = fdiv(x, z)]. *)
Theorem claim_18_mul_cdiv_fdiv (x y z : Z) :
  z <> 0 -> (x = y * z <-> y = ceil_div x z /\ y = floor_div x z).
Proof.
  intros Hz. unfold ceil_div, floor_div. split.
  - intros ->. split.
    + replace (- (y * z)) with ((- y) * z) by ring. rewrite Z.div_mul by auto. ring.
    + rewrite Z.div_mul; auto.
  - intros [H1 H2].
    pose proof (Z.div_mod x z Hz) as D1. pose proof (Z.div_mod (- x) z Hz) as D2.
    rewrite <- H2 in D1. replace ((- x) / z) with (- y) in D2 by lia.
    destruct (Z_lt_ge_dec 0 z).
    + pose proof (Z.mod_pos_bound x z l). pose proof (Z.mod_pos_bound (- x) z l). nia.
    + assert (z < 0) by lia.
      pose proof (Z.mod_neg_bound x z H). pose proof (Z.mod_neg_bound (- x) z H). nia.
Qed.

(* ------------------------------------------------------------------ *)
(** * Part 4e: [mulback] of Apt and Zoeteweij (2007) (Figure 2) *)

(** Note that [notin 0 [a,b]] is exactly the test [a > 0 \/ b < 0]. *)
Definition mb_corners (X0 Z0 : itv) : itv :=
  let a := fst X0 in let b := snd X0 in let c := fst Z0 in let d := snd Z0 in
  (zmin4 (zceil a c) (zceil a d) (zceil b c) (zceil b d),
   zmax4 (zfloor a c) (zfloor a d) (zfloor b c) (zfloor b d)).

Definition mulback_core (X0 Z0 : itv) : itv :=
  if notin 0 Z0 then mb_corners X0 Z0
  else if notin 0 X0 then (zmin (fst X0) (zneg (snd X0)), zmax (zneg (fst X0)) (snd X0))
  else itop.

Definition mulback (X0 Z0 : itv) : itv :=
  if notin 0 X0 then rf Z0 (neqzero Z0) (mulback_core X0) else mulback_core X0 Z0.

(** Semantic counterpart: values between some [cdiv(x, z)] and some
    [fdiv(x, z)] with [x] in [X0] and [z] a non-zero member of [Z0]. *)
Definition Mset (X0 Z0 : itv) (v : Z) : Prop :=
  (exists x z, mem x X0 /\ mem z Z0 /\ z <> 0 /\ ceil_div x z <= v) /\
  (exists x z, mem x X0 /\ mem z Z0 /\ z <> 0 /\ v <= floor_div x z).

Lemma notin0_sign (Z0 : itv) : notin 0 Z0 = true -> isbot Z0 = false ->
  zle (Fin 1) (fst Z0) \/ zle (snd Z0) (Fin (-1)).
Proof.
  intros H Hb. pose proof (isbot_fst Z0 Hb). pose proof (isbot_snd Z0 Hb).
  unfold notin, zltb in H. apply orb_true_iff in H.
  destruct (fst Z0) as [c| |], (snd Z0) as [e| |]; simpl in H; zatoms; zs;
    try congruence; destruct H; try discriminate; lia.
Qed.

Lemma zfloor_neg_neg (p q : zinf) : zle q (Fin (-1)) -> zfloor (zneg p) (zneg q) = zfloor p q.
Proof.
  intros Hq. destruct p as [m| |], q as [k| |]; zs; try tauto;
    unfold zfloor, zneg, zltb; simpl; zatoms; try reflexivity; try lia.
  f_equal. apply Z.div_opp_opp. lia.
Qed.

Lemma floor_abs (x z : Z) : z <> 0 -> - Z.abs x <= x / z <= Z.abs x.
Proof.
  intros Hz. destruct (Z_lt_ge_dec 0 z).
  - split; [apply div_ge_iff; [lia|]; nia|apply div_le_iff; [lia|]; nia].
  - rewrite <- (Z.div_opp_opp x z) by lia.
    split; [apply div_ge_iff; [lia|]; nia|apply div_le_iff; [lia|]; nia].
Qed.

Lemma ceil_abs (x z : Z) : z <> 0 -> - Z.abs x <= ceil_div x z <= Z.abs x.
Proof. intros Hz. unfold ceil_div. pose proof (floor_abs (- x) z Hz). rewrite Z.abs_opp in H. lia. Qed.

Lemma div_m1 (w : Z) : w / (-1) = - w.
Proof. change (-1) with (- (1)). rewrite div_opp_den by lia. apply Z.div_1_r. Qed.

Lemma Mset_mono (X0 X1 Z0 Z1 : itv) (v : Z) :
  (forall x, mem x X0 -> mem x X1) -> (forall z, mem z Z0 -> z <> 0 -> mem z Z1) ->
  Mset X0 Z0 v -> Mset X1 Z1 v.
Proof.
  intros HX HZ [[x [z [Hx [Hz [Hz0 H]]]]] [x' [z' [Hx' [Hz' [Hz0' H']]]]]].
  split; [exists x, z|exists x', z']; auto.
Qed.

(** Upper corner: completeness and soundness, for a denominator interval of
    constant sign. *)
Lemma mb_floor_hi (X0 Z0 : itv) (v : Z) :
  isbot X0 = false -> isbot Z0 = false -> zle (Fin 1) (fst Z0) \/ zle (snd Z0) (Fin (-1)) ->
  zle (Fin v) (snd (mb_corners X0 Z0)) ->
  exists x z, mem x X0 /\ mem z Z0 /\ z <> 0 /\ v <= floor_div x z.
Proof.
  intros HX HZ [Hp|Hn] H; unfold mb_corners in H; simpl in H.
  - destruct (fdivp_hi X0 Z0 v HX HZ Hp H) as [x [z [Hx [Hz Hv]]]].
    exists x, z. assert (1 <= z) by (eapply pos_mem; eauto). split; [auto|split; [auto|split; [lia|auto]]].
  - assert (Hc : zle (fst Z0) (Fin (-1))) by (eapply zle_trans; [apply isbot_le; auto|exact Hn]).
    rewrite <- (zfloor_neg_neg (fst X0) (fst Z0)), <- (zfloor_neg_neg (fst X0) (snd Z0)),
      <- (zfloor_neg_neg (snd X0) (fst Z0)), <- (zfloor_neg_neg (snd X0) (snd Z0)) in H by auto.
    assert (H' : zle (Fin v) (snd (fdivp (ineg X0) (ineg Z0)))).
    { unfold fdivp, ineg; simpl. rewrite zle_max4_iff in H |- *. tauto. }
    destruct (fdivp_hi (ineg X0) (ineg Z0) v) as [y [z [Hy [Hz Hv]]]]; auto;
      try (rewrite isbot_ineg; auto).
    { unfold ineg; simpl. apply zle_neg_r. auto. }
    assert (Hz1 : 1 <= z).
    { eapply pos_mem; [|exact Hz]. unfold ineg; simpl. apply zle_neg_r. auto. }
    exists (- y), (- z). apply mem_ineg in Hy. apply mem_ineg in Hz.
    split; [auto|split; [auto|split; [lia|]]]. unfold floor_div. rewrite Z.div_opp_opp by lia. auto.
Qed.

Lemma mb_floor_sound (X0 Z0 : itv) (x z : Z) :
  mem x X0 -> mem z Z0 -> zle (Fin 1) (fst Z0) \/ zle (snd Z0) (Fin (-1)) ->
  zle (Fin (floor_div x z)) (snd (mb_corners X0 Z0)).
Proof.
  intros Hx Hz [Hp|Hn]; unfold mb_corners, floor_div; simpl; rewrite zle_max4_iff.
  - destruct (zfloor_corners_sound X0 Z0 x z Hx Hz Hp) as [_ H]. tauto.
  - assert (Hz1 : z <= -1) by (destruct Hz as [_ Hz]; pose proof (zle_trans _ _ _ Hz Hn); zs; lia).
    assert (Hc : zle (fst Z0) (Fin (-1))) by (destruct Hz as [Hz _]; eapply zle_trans; [exact Hz|zs; lia]).
    assert (Hx' : mem (- x) (ineg X0)) by (apply mem_ineg; rewrite Z.opp_involutive; auto).
    assert (Hz' : mem (- z) (ineg Z0)) by (apply mem_ineg; rewrite Z.opp_involutive; auto).
    assert (Hp : zle (Fin 1) (fst (ineg Z0))) by (unfold ineg; simpl; apply zle_neg_r; auto).
    destruct (zfloor_corners_sound (ineg X0) (ineg Z0) (- x) (- z) Hx' Hz' Hp) as [_ H].
    rewrite Z.div_opp_opp in H by lia. unfold ineg in H; simpl in H.
    rewrite (zfloor_neg_neg (fst X0) (fst Z0)), (zfloor_neg_neg (fst X0) (snd Z0)) in H by auto.
    tauto.
Qed.

(** Lower corner, via [ceil(x/z) = - floor(-x/z)]. *)
Lemma mb_ceil_eq (X0 Z0 : itv) (v : Z) :
  zle (fst (mb_corners X0 Z0)) (Fin v) <-> zle (Fin (- v)) (snd (mb_corners (ineg X0) Z0)).
Proof.
  unfold mb_corners, ineg, zceil; simpl. rewrite zmin4_le_iff, zle_max4_iff, !zle_neg_l. tauto.
Qed.

Lemma mb_ceil_lo (X0 Z0 : itv) (v : Z) :
  isbot X0 = false -> isbot Z0 = false -> zle (Fin 1) (fst Z0) \/ zle (snd Z0) (Fin (-1)) ->
  zle (fst (mb_corners X0 Z0)) (Fin v) ->
  exists x z, mem x X0 /\ mem z Z0 /\ z <> 0 /\ ceil_div x z <= v.
Proof.
  intros HX HZ Hs H. rewrite mb_ceil_eq in H.
  destruct (mb_floor_hi (ineg X0) Z0 (- v)) as [y [z [Hy [Hz [Hz0 Hv]]]]]; auto.
  { rewrite isbot_ineg; auto. }
  apply mem_ineg in Hy. exists (- y), z. split; [auto|split; [auto|split; [auto|]]].
  unfold ceil_div, floor_div in *. rewrite Z.opp_involutive. lia.
Qed.

Lemma mb_ceil_sound (X0 Z0 : itv) (x z : Z) :
  mem x X0 -> mem z Z0 -> zle (Fin 1) (fst Z0) \/ zle (snd Z0) (Fin (-1)) ->
  zle (fst (mb_corners X0 Z0)) (Fin (ceil_div x z)).
Proof.
  intros Hx Hz Hs. rewrite mb_ceil_eq. unfold ceil_div. rewrite Z.opp_involutive.
  apply (mb_floor_sound (ineg X0) Z0 (- x) z); auto.
  apply mem_ineg. rewrite Z.opp_involutive. auto.
Qed.

Lemma mb_corners_iff (X0 Z0 : itv) (v : Z) :
  isbot X0 = false -> isbot Z0 = false -> notin 0 Z0 = true ->
  (mem v (mb_corners X0 Z0) <-> Mset X0 Z0 v).
Proof.
  intros HX HZ HN. assert (Hs := notin0_sign Z0 HN HZ). split.
  - intros [L U]. split; [apply mb_ceil_lo|apply mb_floor_hi]; auto.
  - intros [[x [z [Hx [Hz [Hz0 H]]]]] [x' [z' [Hx' [Hz' [Hz0' H']]]]]]. split.
    + eapply zle_trans; [apply (mb_ceil_sound X0 Z0 x z); auto|zs; lia].
    + eapply zle_trans; [|apply (mb_floor_sound X0 Z0 x' z'); auto]. zs; lia.
Qed.

(** The case [0 notin X0] and [-1, 0, 1 in Z0]. *)
Lemma mb_abs_iff (X0 Z0 : itv) (v : Z) :
  isbot X0 = false -> mem (-1) Z0 -> mem 1 Z0 ->
  (mem v (zmin (fst X0) (zneg (snd X0)), zmax (zneg (fst X0)) (snd X0)) <-> Mset X0 Z0 v).
Proof.
  intros HX Hm1 Hp1. split.
  - intros [L U]; simpl in L, U. split.
    + rewrite zmin_le_iff in L. destruct L as [L|L].
      * destruct (mem_below X0 v HX L) as [w [Hw Hwv]]. exists w, 1.
        split; [auto|split; [auto|split; [lia|]]]. unfold ceil_div. rewrite Z.div_1_r. lia.
      * apply zle_neg_l in L. destruct (mem_above X0 (- v) HX L) as [w [Hw Hwv]]. exists w, (-1).
        split; [auto|split; [auto|split; [lia|]]]. unfold ceil_div. rewrite div_m1. lia.
    + rewrite zle_max_iff in U. destruct U as [U|U].
      * apply zle_neg_r in U. destruct (mem_below X0 (- v) HX U) as [w [Hw Hwv]]. exists w, (-1).
        split; [auto|split; [auto|split; [lia|]]]. unfold floor_div. rewrite div_m1. lia.
      * destruct (mem_above X0 v HX U) as [w [Hw Hwv]]. exists w, 1.
        split; [auto|split; [auto|split; [lia|]]]. unfold floor_div. rewrite Z.div_1_r. lia.
  - intros [[x [z [Hx [Hz [Hz0 H]]]]] [x' [z' [Hx' [Hz' [Hz0' H']]]]]].
    pose proof (ceil_abs x z Hz0). pose proof (floor_abs x' z' Hz0').
    destruct Hx as [Hx1 Hx2]. destruct Hx' as [Hx1' Hx2']. split; simpl.
    + rewrite zmin_le_iff. destruct (Z_le_gt_dec 0 x).
      * right. apply zle_neg_l. eapply zle_trans; [|exact Hx2]. zs; lia.
      * left. eapply zle_trans; [exact Hx1|]. zs; lia.
    + rewrite zle_max_iff. unfold floor_div in H'. destruct (Z_le_gt_dec 0 x').
      * right. eapply zle_trans; [|exact Hx2']. zs; lia.
      * left. apply zle_neg_r. eapply zle_trans; [exact Hx1'|]. zs; lia.
Qed.

Lemma Mset_neqzero (X0 Z0 : itv) (v : Z) : Mset X0 (imeet Z0 (neqzero Z0)) v <-> Mset X0 Z0 v.
Proof.
  split; apply Mset_mono; auto.
  - intros z Hz _. apply mem_meet in Hz. tauto.
  - intros z Hz Hz0. apply mem_meet. split; auto. apply mem_neqzero. auto.
Qed.

(** Characterization of [mulback]: it is [top] when [0] is in both
    intervals, and the interval hull of the quotients otherwise. *)
Lemma mem_mulback (X0 Z0 : itv) (v : Z) : isbot X0 = false -> isbot Z0 = false ->
  (mem v (mulback X0 Z0) <-> (mem 0 X0 /\ mem 0 Z0) \/ Mset X0 Z0 v).
Proof.
  intros HX HZ. unfold mulback. destruct (notin 0 X0) eqn:NX.
  - assert (NX' := proj1 (notin_spec 0 X0) NX).
    unfold rf. cbv zeta. set (Z1 := imeet Z0 (neqzero Z0)).
    destruct (isbot Z1) eqn:NZ1.
    + split.
      * intros Hv. exfalso. rewrite isbot_true_iff in NZ1. apply (NZ1 v Hv).
      * intros [[H _]|[[x [z [_ [Hz [Hz0 _]]]]] _]]; [contradiction|].
        exfalso. rewrite isbot_true_iff in NZ1. apply (NZ1 z). apply mem_meet. split; auto.
        apply mem_neqzero. auto.
    + unfold mulback_core. destruct (notin 0 Z1) eqn:NZ.
      * rewrite mb_corners_iff by auto. unfold Z1. rewrite Mset_neqzero. tauto.
      * rewrite NX. cbv iota. apply notin_false in NZ. unfold Z1 in NZ. apply mem_meet in NZ.
        destruct NZ as [_ NZ]. apply mem_neqzero in NZ. destruct NZ as [_ [NZ|[Hm1 Hp1]]]; [lia|].
        rewrite (mb_abs_iff X0 Z0 v) by auto. tauto.
  - apply notin_false in NX. unfold mulback_core. destruct (notin 0 Z0) eqn:NZ.
    + rewrite mb_corners_iff by auto. apply notin_spec in NZ. tauto.
    + apply notin_false in NZ. rewrite (proj2 (notin_false 0 X0) NX). cbv iota.
      split; [intros; left; auto|intros; split; simpl; [apply zle_ninf|apply zle_pinf]].
Qed.

Lemma mulback_sound (X0 Z0 : itv) (x y z : Z) :
  mem x X0 -> mem z Z0 -> x = y * z -> mem y (mulback X0 Z0).
Proof.
  intros Hx Hz E. apply mem_mulback; [apply isbot_false_iff; eauto|apply isbot_false_iff; eauto|].
  destruct (Z.eq_dec z 0) as [->|Hz0].
  - left. split; auto. replace 0 with x by lia. auto.
  - right. destruct (proj1 (claim_18_mul_cdiv_fdiv x y z Hz0) E) as [Hc Hf].
    split; exists x, z; (split; [auto|split; [auto|split; [auto|lia]]]).
Qed.

Lemma itv_le_nb (i j : itv) : itv_le i j -> isbot i = false -> isbot j = false.
Proof.
  intros H Hi. apply isbot_false_iff in Hi. destruct Hi as [v Hv]. apply isbot_false_iff.
  exists v. rewrite itv_le_mem in H. auto.
Qed.

Lemma mulback_mono (X0 X1 Z0 Z1 : itv) : isbot X0 = false -> isbot Z0 = false ->
  itv_le X0 X1 -> itv_le Z0 Z1 -> itv_le (mulback X0 Z0) (mulback X1 Z1).
Proof.
  intros HX HZ H1 H2. assert (HX1 := itv_le_nb _ _ H1 HX). assert (HZ1 := itv_le_nb _ _ H2 HZ).
  rewrite itv_le_mem in H1, H2 |- *. intros v Hv. rewrite mem_mulback in Hv |- * by auto.
  destruct Hv as [[Ha Hb]|Hm]; [left; split; [apply H1|apply H2]; auto|right].
  apply (Mset_mono X0 X1 Z0 Z1); auto.
Qed.

Section Domains.

(** A finite set of variables with decidable equality. *)
Variable X : Type.
Variable X_eq_dec : forall a b : X, {a = b} + {a <> b}.
Variable X_enum : list X.
Hypothesis X_enum_spec : forall x : X, In x X_enum.

Definition Asn : Type := X -> Z.

(** A constraint [x = y op z]. *)
Record cstr : Type := mkC { cx : X; cop : op; cy : X; cz : X }.

Definition rel (c : cstr) : Asn -> Prop :=
  fun a => rel_op (cop c) (a (cx c)) (a (cy c)) (a (cz c)).

(** ** The concrete domain [P(Asn)] and concrete propagators. *)
Definition PAsn : Type := Asn -> Prop.

Definition Sc (c : cstr) (P : PAsn) : PAsn := fun a => P a /\ rel c a.

(** [S[c1] o ... o S[cn]]. *)
Definition Scomp (cs : list cstr) : PAsn -> PAsn :=
  fold_right (fun c f P => Sc c (f P)) (fun P => P) cs.

Lemma Scomp_char (cs : list cstr) (P : PAsn) (a : Asn) :
  Scomp cs P a <-> P a /\ forall c, In c cs -> rel c a.
Proof.
  induction cs as [|c cs IH]; simpl.
  - split; [intros H; split; auto; intros c []|tauto].
  - unfold Sc. rewrite IH. split.
    + intros [[HP Hall] Hc]. split; auto. intros c' [<-|Hc']; auto.
    + intros [HP Hall]. split; [split; auto|]; auto.
Qed.

Lemma Sc_monotone (c : cstr) : monotone set_le (Sc c).
Proof. intros P Q H a [HP Hc]. split; auto. Qed.

(** [claim 1]: the composition [S[c1] o ... o S[cn]] is a (lower)
    closure operator; in particular so is each [S[c]]. *)
Theorem claim_1_Scomp_closure (cs : list cstr) : closure_op set_le (Scomp cs).
Proof.
  split; [|split].
  - intros P Q H a. rewrite !Scomp_char. intros [HP Hall]; auto.
  - intros P a. rewrite Scomp_char. tauto.
  - intros P. split; intros a; rewrite !Scomp_char; tauto.
Qed.

Corollary Sc_closure (c : cstr) : closure_op set_le (Sc c).
Proof.
  destruct (claim_1_Scomp_closure [c]) as [H1 [H2 H3]].
  assert (E : forall P a, Scomp [c] P a <-> Sc c P a) by (intros; simpl; tauto).
  split; [|split].
  - intros P Q H a Ha. apply E, (H1 P Q H), E, Ha.
  - intros P a Ha. apply (H2 P), E, Ha.
  - intros P; split; intros a Ha; unfold Sc in *; tauto.
Qed.

(** ** The Cartesian abstraction [D]. *)
Definition DX : Type := X -> Z -> Prop.

Definition isbotX (d : DX) : Prop := exists x, forall v, ~ d x v.
Definition eqvX (d d' : DX) : Prop :=
  (isbotX d /\ isbotX d') \/ (forall x v, d x v <-> d' x v).
Definition leX (d d' : DX) : Prop := isbotX d \/ (forall x v, d x v -> d' x v).

(** Solutions of a constraint network. *)
Definition sol (d : DX) (cs : list cstr) : PAsn :=
  fun a => (forall c, In c cs -> rel c a) /\ (forall x, d x (a x)).

Lemma leX_trans (a b c : DX) : leX a b -> leX b c -> leX a c.
Proof.
  intros [Ha|Hab] Hbc; [left; auto|].
  destruct Hbc as [[x Hx]|Hbc].
  - left. exists x. intros v Hv. apply (Hx v), Hab, Hv.
  - right. auto.
Qed.

(** [claim 2]: [D] is a complete lattice. *)
Theorem claim_2_D_complete : complete_lattice leX eqvX.
Proof.
  split.
  - intros d; right; auto.
  - apply leX_trans.
  - intros d d'. split.
    + intros [[H1 H2]|H]; [split; left; auto|split; right; intros x v; apply H].
    + intros [H1 H2]. destruct (classic (isbotX d)) as [Hd|Hd].
      * left. split; auto. destruct H2 as [H2|H2]; auto.
        destruct Hd as [x Hx]. exists x. intros v Hv. apply (Hx v), H2, Hv.
      * destruct H1 as [H1|H1]; [contradiction|].
        destruct H2 as [[x Hx]|H2].
        -- exfalso. apply Hd. exists x. intros v Hv. apply (Hx v), H1, Hv.
        -- right. intros x v; split; auto.
  - intros S. exists (fun x v => exists d, S d /\ ~ isbotX d /\ d x v). split.
    + intros d Hd. destruct (classic (isbotX d)) as [Hb|Hb]; [left; auto|].
      right. intros x v Hv. exists d; auto.
    + intros u Hu. right. intros x v [d [Hd [Hb Hv]]].
      destruct (Hu d Hd) as [H|H]; [contradiction|auto].
  - intros S. exists (fun x v => forall d, S d -> d x v). split.
    + intros d Hd. right. intros x v Hv. apply Hv, Hd.
    + intros l Hl. destruct (classic (isbotX l)) as [Hb|Hb]; [left; auto|].
      right. intros x v Hv d Hd. destruct (Hl d Hd) as [H|H]; [contradiction|auto].
Qed.

Definition alpha_x (P : PAsn) : DX := fun x v => exists a, P a /\ a x = v.
Definition gamma_x (d : DX) : PAsn := fun a => forall x, d x (a x).

(** [claim 3]: [<alpha_x, gamma_x>] is a Galois connection. *)
Theorem claim_3_galois_x : galois set_le leX alpha_x gamma_x.
Proof.
  intros P d. unfold set_le, leX, gamma_x, alpha_x. split.
  - intros [[x Hx]|H] a Ha.
    + exfalso. apply (Hx (a x)). exists a; auto.
    + intros x. apply H. exists a; auto.
  - intros H. right. intros x v [a [Ha <-]]. apply H, Ha.
Qed.

Lemma sol_char (d : DX) (cs : list cstr) (a : Asn) :
  sol d cs a <-> Scomp cs (gamma_x d) a.
Proof. rewrite Scomp_char. unfold sol, gamma_x. tauto. Qed.

(** The propagator inducing generalized arc consistency. *)
Definition Sx (c : cstr) (d : DX) : DX := alpha_x (Sc c (gamma_x d)).

(** ** The interval abstraction [I]. *)
Definition dom : Type := X -> itv.

Definition isbotI (d : dom) : bool := existsb (fun x => isbot (d x)) X_enum.
Definition eqvI (d d' : dom) : Prop :=
  (isbotI d = true /\ isbotI d' = true) \/ (forall x, d x = d' x).
Definition leI (d d' : dom) : Prop := isbotI d = true \/ (forall x, itv_le (d x) (d' x)).
Definition djoin (d d' : dom) : dom :=
  if isbotI d then d' else if isbotI d' then d else fun x => ijoin (d x) (d' x).
Definition dmeet (d d' : dom) : dom := fun x => imeet (d x) (d' x).

Definition alpha_I (d : DX) : dom := fun x => alpha_i (d x).
Definition gamma_I (d : dom) : DX := fun x v => mem v (d x).

Definition upd (d : dom) (x : X) (i : itv) : dom :=
  fun w => if X_eq_dec w x then i else d w.

Lemma upd_eq (d : dom) (x : X) (i : itv) : upd d x i x = i.
Proof. unfold upd. destruct (X_eq_dec x x); congruence. Qed.

Lemma upd_neq (d : dom) (x w : X) (i : itv) : w <> x -> upd d x i w = d w.
Proof. unfold upd. destruct (X_eq_dec w x); congruence. Qed.

Definition in_dom (a : Asn) (d : dom) : Prop := forall x, mem (a x) (d x).

Lemma isbotI_true (d : dom) : isbotI d = true <-> exists x, isbot (d x) = true.
Proof.
  unfold isbotI. rewrite existsb_exists. split.
  - intros [x [_ H]]; eauto.
  - intros [x H]; exists x; split; auto.
Qed.

Lemma isbotI_false (d : dom) : isbotI d = false <-> forall x, isbot (d x) = false.
Proof.
  split.
  - intros H x. destruct (isbot (d x)) eqn:E; auto.
    assert (isbotI d = true) by (apply isbotI_true; eauto). congruence.
  - intros H. destruct (isbotI d) eqn:E; auto. apply isbotI_true in E.
    destruct E as [x Hx]. rewrite H in Hx. discriminate.
Qed.

Lemma in_dom_nb (a : Asn) (d : dom) : in_dom a d -> isbotI d = false.
Proof.
  intros H. apply isbotI_false. intros x. apply isbot_false_iff. exists (a x); auto.
Qed.

Lemma isbotI_no_asn (d : dom) (a : Asn) : isbotI d = true -> ~ in_dom a d.
Proof. intros H1 H2. apply in_dom_nb in H2. congruence. Qed.

Lemma leI_mem (d d' : dom) :
  leI d d' <-> isbotI d = true \/ (forall x v, mem v (d x) -> mem v (d' x)).
Proof.
  unfold leI. split; intros [H|H]; auto; right; intros x; [apply itv_le_mem|]; auto.
  apply itv_le_mem; auto.
Qed.

Lemma leI_refl (d : dom) : leI d d.
Proof. right; intros; apply itv_le_refl. Qed.

Lemma leI_nb (d d' : dom) : leI d d' -> isbotI d = false -> isbotI d' = false.
Proof.
  intros [H|H] Hd; [congruence|]. apply isbotI_false. intros x.
  destruct (isbot (d' x)) eqn:E; auto. rewrite isbotI_false in Hd.
  specialize (Hd x). rewrite (itv_le_bot _ _ (H x) E) in Hd. discriminate.
Qed.

Lemma leI_trans (a b c : dom) : leI a b -> leI b c -> leI a c.
Proof.
  intros Hab Hbc. destruct (isbotI a) eqn:Ea; [left; auto|].
  assert (Eb := leI_nb _ _ Hab Ea).
  destruct Hab as [H|Hab]; [congruence|]. destruct Hbc as [H|Hbc]; [congruence|].
  right. intros x. eapply itv_le_trans; eauto.
Qed.

Lemma leI_bot (d d' : dom) : leI d d' -> isbotI d' = true -> isbotI d = true.
Proof.
  intros H H'. destruct (isbotI d) eqn:E; auto. rewrite (leI_nb _ _ H E) in H'. discriminate.
Qed.

Lemma leI_in_dom (d d' : dom) (a : Asn) : leI d d' -> in_dom a d -> in_dom a d'.
Proof.
  intros [H|H] Ha; [exfalso; eapply isbotI_no_asn; eauto|].
  intros x. specialize (H x). rewrite itv_le_mem in H. apply H, Ha.
Qed.

Lemma eqvI_le (d d' : dom) : eqvI d d' <-> leI d d' /\ leI d' d.
Proof.
  split.
  - intros [[H1 H2]|H]; [split; left; auto|].
    split; right; intros x; rewrite H; apply itv_le_refl.
  - intros [H1 H2]. destruct (isbotI d) eqn:E1.
    + left; split; auto. eapply leI_bot; eauto.
    + right. assert (E2 := leI_nb _ _ H1 E1).
      destruct H1 as [H1|H1]; [congruence|]. destruct H2 as [H2|H2]; [congruence|].
      intros x. apply itv_eqv_nb; [apply itv_eqv_le; auto|]. rewrite isbotI_false in E1; auto.
Qed.

Lemma eqvI_refl (d : dom) : eqvI d d.
Proof. right; auto. Qed.

Lemma eqvI_sym (d d' : dom) : eqvI d d' -> eqvI d' d.
Proof. rewrite !eqvI_le. tauto. Qed.

Lemma eqvI_trans (a b c : dom) : eqvI a b -> eqvI b c -> eqvI a c.
Proof. rewrite !eqvI_le. intros [H1 H2] [H3 H4]. split; eapply leI_trans; eauto. Qed.

Lemma isbotI_djoin (d d' : dom) : isbotI (djoin d d') = isbotI d && isbotI d'.
Proof.
  unfold djoin. destruct (isbotI d) eqn:E1; simpl; auto.
  destruct (isbotI d') eqn:E2; auto. apply isbotI_false. intros x.
  rewrite isbot_join. rewrite isbotI_false in E1. rewrite E1; auto.
Qed.

(** [claim 10]: [I] is a complete lattice (with pointwise join and meet). *)
Theorem claim_10_I_complete :
  lattice leI eqvI djoin dmeet /\ complete_lattice leI eqvI.
Proof.
  assert (Hlub : forall S : dom -> Prop, exists u, is_lub leI S u).
  { intros S. exists (fun x => alpha_i (fun v => exists d, S d /\ isbotI d = false /\ mem v (d x))).
    split.
    - intros d Hd. destruct (isbotI d) eqn:E; [left; auto|right]. intros x.
      apply itv_le_mem. intros v Hv. apply alpha_i_incl. exists d; auto.
    - intros u Hu. right. intros x. apply claim_9_galois_i. intros v [d [Hd [Hb Hv]]].
      destruct (Hu d Hd) as [H|H]; [congruence|]. specialize (H x).
      rewrite itv_le_mem in H. apply H, Hv. }
  assert (Hglb : forall S : dom -> Prop, exists l, is_glb leI S l).
  { intros S. exists (fun x => alpha_i (fun v => forall d, S d -> mem v (d x))). split.
    - intros d Hd. right. intros x. apply claim_9_galois_i. intros v Hv. apply Hv, Hd.
    - intros l Hl. destruct (isbotI l) eqn:E; [left; auto|right]. intros x.
      apply itv_le_mem. intros v Hv. apply alpha_i_incl. intros d Hd.
      destruct (Hl d Hd) as [H|H]; [congruence|]. specialize (H x).
      rewrite itv_le_mem in H. apply H, Hv. }
  split; split.
  all: try exact leI_refl. all: try exact leI_trans. all: try exact eqvI_le.
  all: try exact Hlub. all: try exact Hglb.
  - intros d d'. split.
    + intros k [-> | ->]; unfold djoin.
      * destruct (isbotI d) eqn:E1; [left; auto|].
        destruct (isbotI d') eqn:E2; [apply leI_refl|]. right; intros x.
        apply itv_le_mem; intros; apply mem_join_l; auto.
      * destruct (isbotI d) eqn:E1; [apply leI_refl|].
        destruct (isbotI d') eqn:E2; [left; auto|]. right; intros x.
        apply itv_le_mem; intros; apply mem_join_r; auto.
    + intros u Hu. assert (H1 := Hu d (or_introl eq_refl)).
      assert (H2 := Hu d' (or_intror eq_refl)). unfold djoin.
      destruct (isbotI d) eqn:E1; auto. destruct (isbotI d') eqn:E2; auto.
      destruct H1 as [H1|H1]; [congruence|]. destruct H2 as [H2|H2]; [congruence|].
      right. intros x. specialize (H1 x). specialize (H2 x).
      rewrite itv_le_mem in H1, H2 |- *. intros v Hv.
      destruct (mem_join_inv v _ _ Hv) as [[w1 [Hw1 Hw1']] [w2 [Hw2 Hw2']]].
      apply (mem_conv w1 w2); auto; destruct Hw1, Hw2; auto.
  - intros d d'. split.
    + intros k [-> | ->]; right; intros x; apply itv_le_mem; intros v Hv;
        apply mem_meet in Hv; tauto.
    + intros l Hl. assert (H1 := Hl d (or_introl eq_refl)).
      assert (H2 := Hl d' (or_intror eq_refl)).
      destruct (isbotI l) eqn:E; [left; auto|].
      destruct H1 as [H1|H1]; [congruence|]. destruct H2 as [H2|H2]; [congruence|].
      right. intros x. specialize (H1 x). specialize (H2 x).
      rewrite itv_le_mem in H1, H2 |- *. intros v Hv. apply mem_meet; auto.
Qed.

Lemma isbotI_alpha_I (d : DX) : isbotI (alpha_I d) = true <-> isbotX d.
Proof.
  rewrite isbotI_true. unfold alpha_I, isbotX. split.
  - intros [x Hx]. exists x. intros v Hv.
    assert (isbot (alpha_i (d x)) = false) by (apply isbot_alpha_i; eauto). congruence.
  - intros [x Hx]. exists x. destruct (isbot (alpha_i (d x))) eqn:E; auto.
    apply isbot_alpha_i in E. destruct E as [v Hv]. exfalso; eapply Hx; eauto.
Qed.

(** [claim 11]: [<alpha_I, gamma_I>] is a Galois connection between [D]
    and [I]. *)
Theorem claim_11_galois_I : galois leX leI alpha_I gamma_I.
Proof.
  intros dx d. unfold leI, leX. rewrite isbotI_alpha_I. split.
  - intros [H|H]; [left; auto|right]. intros x v Hv.
    specialize (H x). apply claim_9_galois_i in H. apply H, Hv.
  - intros [H|H]; [left; auto|right]. intros x. apply claim_9_galois_i.
    intros v Hv. apply H, Hv.
Qed.

Lemma galois_compose {A B C : Type} (leA : A -> A -> Prop) (leB : B -> B -> Prop)
  (leC : C -> C -> Prop) (a1 : A -> B) (g1 : B -> A) (a2 : B -> C) (g2 : C -> B) :
  galois leA leB a1 g1 -> galois leB leC a2 g2 ->
  galois leA leC (fun x => a2 (a1 x)) (fun y => g1 (g2 y)).
Proof. intros H1 H2 x y. rewrite (H2 (a1 x) y), (H1 x (g2 y)). tauto. Qed.

(** The composed Galois connection between [P(Asn)] and [I]. *)
Definition alphaA (P : PAsn) : dom := alpha_I (alpha_x P).
Definition gammaA (d : dom) : PAsn := gamma_x (gamma_I d).

Lemma galois_A : galois set_le leI alphaA gammaA.
Proof.
  exact (galois_compose set_le leX leI alpha_x gamma_x alpha_I gamma_I
           claim_3_galois_x claim_11_galois_I).
Qed.

Lemma gammaA_in_dom (d : dom) (a : Asn) : gammaA d a <-> in_dom a d.
Proof. reflexivity. Qed.

(** [claim 5]: the functional composition of sound propagators is sound
    (in [D] and in [I]). *)
Theorem claim_5_sound_compose_D (c1 c2 : cstr) (p1 p2 : DX -> DX) :
  fle leX (Sx c1) p1 -> fle leX (Sx c2) p2 ->
  fle leX (fun d => alpha_x (Sc c1 (Sc c2 (gamma_x d)))) (fun d => p1 (p2 d)).
Proof.
  intros H1 H2. apply (sound_compose set_le leX alpha_x gamma_x (Sc c1) (Sc c2)); auto.
  - intros d; right; auto.
  - unfold set_le; auto.
  - apply claim_3_galois_x.
  - apply Sc_monotone.
Qed.

Theorem claim_5_sound_compose_I (c1 c2 : cstr) (p1 p2 : dom -> dom) :
  fle leI (fun d => alphaA (Sc c1 (gammaA d))) p1 ->
  fle leI (fun d => alphaA (Sc c2 (gammaA d))) p2 ->
  fle leI (fun d => alphaA (Sc c1 (Sc c2 (gammaA d)))) (fun d => p1 (p2 d)).
Proof.
  intros H1 H2. apply (sound_compose set_le leI alphaA gammaA (Sc c1) (Sc c2)); auto.
  - apply leI_refl.
  - unfold set_le; auto.
  - apply galois_A.
  - apply Sc_monotone.
Qed.

(** ** Best propagators and their characterization. *)

(** [I^best[c] = alpha_I o S^x[c] o gamma_I]. *)
Definition best_I (c : cstr) (d : dom) : dom := alpha_I (Sx c (gamma_I d)).

Definition bestR (R : Asn -> Prop) (d : dom) : dom :=
  fun x => alpha_i (fun v => exists a, (in_dom a d /\ R a) /\ a x = v).

Lemma best_I_bestR (c : cstr) (d : dom) : best_I c d = bestR (rel c) d.
Proof. reflexivity. Qed.

Lemma best_I_alphaA (c : cstr) (d : dom) : best_I c d = alphaA (Sc c (gammaA d)).
Proof. reflexivity. Qed.

Lemma mem_bestR (R : Asn -> Prop) (d : dom) (x : X) (v : Z) :
  mem v (bestR R d x) <->
  (exists a, in_dom a d /\ R a /\ a x <= v) /\ (exists a, in_dom a d /\ R a /\ v <= a x).
Proof.
  unfold bestR. rewrite mem_alpha_i. split.
  - intros [[s [[a [[H1 H2] <-]] H3]] [s' [[a' [[H1' H2'] <-]] H3']]]. split; eauto.
  - intros [[a [H1 [H2 H3]]] [a' [H1' [H2' H3']]]].
    split; [exists (a x)|exists (a' x)]; split; eauto.
Qed.

Definition sound_at (R : Asn -> Prop) (d e : dom) : Prop :=
  forall a, in_dom a d -> R a -> in_dom a e.

Definition complete_at (R : Asn -> Prop) (d e : dom) : Prop :=
  isbotI e = false -> forall x v, mem v (e x) ->
  (exists a, in_dom a d /\ R a /\ a x <= v) /\ (exists a, in_dom a d /\ R a /\ v <= a x).

Definition is_best (R : Asn -> Prop) (d e : dom) : Prop := sound_at R d e /\ complete_at R d e.

Lemma sound_at_iff (R : Asn -> Prop) (d e : dom) : sound_at R d e <-> leI (bestR R d) e.
Proof.
  split.
  - intros H. destruct (isbotI (bestR R d)) eqn:E; [left; auto|right]. intros x.
    apply itv_le_mem. intros v Hv. apply mem_bestR in Hv.
    destruct Hv as [[a [Ha1 [Ha2 Ha3]]] [a' [Ha1' [Ha2' Ha3']]]].
    apply (mem_conv (a x) (a' x)); auto; [apply H|apply H]; auto.
  - intros H a Ha HR. destruct H as [H|H].
    + exfalso. apply isbotI_true in H. destruct H as [x Hx].
      rewrite isbot_true_iff in Hx. apply (Hx (a x)). apply mem_bestR.
      split; exists a; (split; [exact Ha|split; [exact HR|lia]]).
    + intros x. specialize (H x). rewrite itv_le_mem in H. apply H, mem_bestR.
      split; exists a; (split; [exact Ha|split; [exact HR|lia]]).
Qed.

Lemma complete_at_iff (R : Asn -> Prop) (d e : dom) : complete_at R d e <-> leI e (bestR R d).
Proof.
  split.
  - intros H. destruct (isbotI e) eqn:E; [left; auto|right]. intros x.
    apply itv_le_mem. intros v Hv. apply mem_bestR. apply H; auto.
  - intros [H|H] He x v Hv; [congruence|]. specialize (H x). rewrite itv_le_mem in H.
    apply mem_bestR, H, Hv.
Qed.

(** A propagator result [e] is equal (in the quotient [I]) to the best
    abstraction iff it is sound and complete in the above sense. *)
Lemma is_best_iff (R : Asn -> Prop) (d e : dom) : is_best R d e <-> eqvI e (bestR R d).
Proof.
  unfold is_best. rewrite sound_at_iff, complete_at_iff, eqvI_le. tauto.
Qed.

Lemma is_best_best_I (c : cstr) (p : dom -> dom) :
  (forall d, is_best (rel c) d (p d)) <-> (forall d, eqvI (p d) (best_I c d)).
Proof. split; intros H d; [apply is_best_iff|apply is_best_iff]; auto. Qed.

(** Best propagators are reductive and monotone. *)
Lemma is_best_reductive (R : Asn -> Prop) (d e : dom) : is_best R d e -> leI e d.
Proof.
  intros [_ Hc]. destruct (isbotI e) eqn:E; [left; auto|right]. intros x.
  apply itv_le_mem. intros v Hv. destruct (Hc E x v Hv) as [[a [Ha1 [_ Ha3]]] [a' [Ha1' [_ Ha3']]]].
  apply (mem_conv (a x) (a' x)); auto.
Qed.

Lemma is_best_monotone (R : Asn -> Prop) (d d' e e' : dom) :
  is_best R d e -> is_best R d' e' -> leI d d' -> leI e e'.
Proof.
  intros [_ Hc] [Hs' _] Hdd'. destruct (isbotI e) eqn:E; [left; auto|right]. intros x.
  apply itv_le_mem. intros v Hv.
  destruct (Hc E x v Hv) as [[a [Ha1 [Ha2 Ha3]]] [a' [Ha1' [Ha2' Ha3']]]].
  apply (mem_conv (a x) (a' x)); auto; apply Hs'; auto; eapply leI_in_dom; eauto.
Qed.

(** [claim 12]: a sound and reductive propagator enforces bounds(Z)
    consistency iff it coincides with the best propagator on all domains
    with finite bounds. *)
Definition finite_dom (d : dom) : Prop := forall x, exists l u, d x = (Fin l, Fin u).

Definition bounds_Z_consistent (c : cstr) (p : dom -> dom) (d : dom) : Prop :=
  isbotI (p d) = false ->
  forall x b, (b = fst (p d x) \/ b = snd (p d x)) ->
  exists a, rel c a /\ Fin (a x) = b /\ in_dom a (p d).

Theorem claim_12_bounds_Z (c : cstr) (p : dom -> dom) :
  (forall d, leI (best_I c d) (p d)) ->   (* sound *)
  (forall d, leI (p d) d) ->              (* reductive *)
  ((forall d, finite_dom d -> bounds_Z_consistent c p d) <->
   (forall d, finite_dom d -> eqvI (p d) (best_I c d))).
Proof.
  intros Hsound Hred.
  (* bounds of [p d] are finite *)
  assert (Hfin : forall d x, finite_dom d -> isbotI (p d) = false ->
            exists l u, p d x = (Fin l, Fin u) /\ mem l (p d x) /\ mem u (p d x)).
  { intros d x Hd Hnb. destruct (Hred d) as [H|H]; [congruence|].
    specialize (H x). destruct H as [H|[H1 H2]].
    - rewrite isbotI_false in Hnb. rewrite Hnb in H. discriminate.
    - destruct (Hd x) as [l0 [u0 E]]. rewrite E in H1, H2. simpl in H1, H2.
      assert (Hb : isbot (p d x) = false) by (rewrite isbotI_false in Hnb; auto).
      destruct (p d x) as [l u] eqn:Epd. simpl in *.
      destruct l as [l| |], u as [u| |]; unfold isbot in Hb; simpl in Hb; zs;
        try tauto; try discriminate.
      exists l, u. split; auto. split; [apply mem_fst|apply mem_snd]; auto. }
  split.
  - intros HBC d Hd. apply is_best_iff. split.
    + apply sound_at_iff, Hsound.
    + intros Hnb x v Hv. destruct (Hfin d x Hd Hnb) as [l [u [E [Hl Hu]]]].
      split.
      * destruct (HBC d Hd Hnb x (Fin l)) as [a [Ha1 [Ha2 Ha3]]]; [rewrite E; auto|].
        exists a. split; [eapply leI_in_dom; [apply Hred|exact Ha3]|split; auto].
        inversion Ha2. rewrite E in Hv. destruct Hv as [Hv _]. zs. lia.
      * destruct (HBC d Hd Hnb x (Fin u)) as [a [Ha1 [Ha2 Ha3]]]; [rewrite E; auto|].
        exists a. split; [eapply leI_in_dom; [apply Hred|exact Ha3]|split; auto].
        inversion Ha2. rewrite E in Hv. destruct Hv as [_ Hv]. zs. lia.
  - intros Hbest d Hd Hnb x b Hb.
    destruct (proj2 (is_best_iff _ _ _) (Hbest d Hd)) as [Hs Hc].
    destruct (Hfin d x Hd Hnb) as [l [u [E [Hl Hu]]]]. rewrite E in Hb; simpl in Hb.
    destruct Hb as [->| ->].
    + destruct (Hc Hnb x l Hl) as [[a [Ha1 [Ha2 Ha3]]] _].
      exists a. assert (Ha := Hs a Ha1 Ha2). split; auto. split; auto.
      specialize (Ha x). rewrite E in Ha. destruct Ha as [Ha _]. zs. f_equal; lia.
    + destruct (Hc Hnb x u Hu) as [_ [a [Ha1 [Ha2 Ha3]]]].
      exists a. assert (Ha := Hs a Ha1 Ha2). split; auto. split; auto.
      specialize (Ha x). rewrite E in Ha. destruct Ha as [_ Ha]. zs. f_equal; lia.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Interval propagators: combinators and generic lemmas *)

(** [d(w) <- E; k]: refine [d(w)] with [E]; return [d] if [d(w)] becomes
    empty, otherwise continue with [k]. *)
Definition rfd (d : dom) (w : X) (e : itv) (k : dom -> dom) : dom :=
  if isbot (imeet (d w) e) then upd d w (imeet (d w) e) else k (upd d w (imeet (d w) e)).

(** [d(w1) <- E1; d(w2) <- E2; d(w3) <- E3; return d]. *)
Definition prop3 (w1 : X) (E1 : dom -> itv) (w2 : X) (E2 : dom -> itv) (w3 : X)
  (E3 : dom -> itv) (d : dom) : dom :=
  rfd d w1 (E1 d) (fun d => rfd d w2 (E2 d) (fun d => rfd d w3 (E3 d) (fun d => d))).

Lemma isbotI_upd_bot (d : dom) (w : X) (i : itv) : isbot i = true -> isbotI (upd d w i) = true.
Proof. intros H. apply isbotI_true. exists w. rewrite upd_eq. auto. Qed.

Lemma in_dom_upd (a : Asn) (d : dom) (w : X) (i : itv) :
  in_dom a d -> mem (a w) i -> in_dom a (upd d w i).
Proof. intros H Hi u. unfold upd. destruct (X_eq_dec u w); subst; auto. Qed.

Lemma rfd_sound (a : Asn) (d : dom) (w : X) (e : itv) (k : dom -> dom) :
  in_dom a d -> mem (a w) e ->
  (in_dom a (upd d w (imeet (d w) e)) -> in_dom a (k (upd d w (imeet (d w) e)))) ->
  in_dom a (rfd d w e k).
Proof.
  intros Ha He Hk. assert (H1 : in_dom a (upd d w (imeet (d w) e))).
  { apply in_dom_upd; auto. apply mem_meet; auto. }
  unfold rfd. destruct (isbot _); auto.
Qed.

Lemma leI_upd_meet (d : dom) (w : X) (e : itv) : leI (upd d w (imeet (d w) e)) d.
Proof.
  right. intros u. apply itv_le_mem. intros v. unfold upd.
  destruct (X_eq_dec u w); subst; [rewrite mem_meet; tauto|auto].
Qed.

Lemma rfd_red (d : dom) (w : X) (e : itv) (k : dom -> dom) :
  (forall d', leI (k d') d') -> leI (rfd d w e k) d.
Proof.
  intros Hk. unfold rfd. destruct (isbot _); [apply leI_upd_meet|].
  eapply leI_trans; [apply Hk|apply leI_upd_meet].
Qed.

Lemma itv_le_meet (a a' e e' : itv) :
  itv_le a a' -> itv_le e e' -> itv_le (imeet a e) (imeet a' e').
Proof. rewrite !itv_le_mem. intros H1 H2 v. rewrite !mem_meet. intros [Ha He]; auto. Qed.

Lemma rfd_mono (d d' : dom) (w : X) (e e' : itv) (k k' : dom -> dom) :
  leI d d' -> (isbotI d = false -> itv_le e e') ->
  (forall d1 d1', leI d1 d1' -> leI (k d1) (k' d1')) -> (forall d1, leI (k d1) d1) ->
  leI (rfd d w e k) (rfd d' w e' k').
Proof.
  intros Hdd He Hk Hkr. destruct (isbotI d) eqn:Ed.
  - left. eapply leI_bot; [apply rfd_red; exact Hkr|exact Ed].
  - destruct Hdd as [Hdd|Hdd]; [congruence|]. specialize (He eq_refl).
    assert (H1 : leI (upd d w (imeet (d w) e)) (upd d' w (imeet (d' w) e'))).
    { right. intros u. unfold upd. destruct (X_eq_dec u w); subst; auto. apply itv_le_meet; auto. }
    unfold rfd.
    destruct (isbot (imeet (d w) e)) eqn:E1.
    + left. apply isbotI_upd_bot; auto.
    + destruct (isbot (imeet (d' w) e')) eqn:E2.
      * eapply leI_trans; [apply Hkr|exact H1].
      * apply Hk, H1.
Qed.

Lemma prop3_red (w1 : X) E1 (w2 : X) E2 (w3 : X) E3 (d : dom) :
  leI (prop3 w1 E1 w2 E2 w3 E3 d) d.
Proof.
  unfold prop3. apply rfd_red. intros d1. apply rfd_red. intros d2. apply rfd_red.
  intros d3. apply leI_refl.
Qed.

Lemma prop3_mono (w1 : X) E1 (w2 : X) E2 (w3 : X) E3 :
  (forall d d', leI d d' -> isbotI d = false -> itv_le (E1 d) (E1 d')) ->
  (forall d d', leI d d' -> isbotI d = false -> itv_le (E2 d) (E2 d')) ->
  (forall d d', leI d d' -> isbotI d = false -> itv_le (E3 d) (E3 d')) ->
  forall d d', leI d d' -> leI (prop3 w1 E1 w2 E2 w3 E3 d) (prop3 w1 E1 w2 E2 w3 E3 d').
Proof.
  intros H1 H2 H3 d d' Hdd. unfold prop3. apply rfd_mono; auto.
  - intros d1 d1' Hd1. apply rfd_mono; auto.
    + intros d2 d2' Hd2. apply rfd_mono; auto. intros d3. apply leI_refl.
    + intros d2. apply rfd_red. intros; apply leI_refl.
  - intros d1. apply rfd_red. intros d2. apply rfd_red. intros; apply leI_refl.
Qed.

Lemma prop3_sound (w1 : X) E1 (w2 : X) E2 (w3 : X) E3 (d : dom) (a : Asn) :
  in_dom a d -> mem (a w1) (E1 d) ->
  (forall d1, d1 = upd d w1 (imeet (d w1) (E1 d)) -> in_dom a d1 ->
     mem (a w2) (E2 d1) /\
     forall d2, d2 = upd d1 w2 (imeet (d1 w2) (E2 d1)) -> in_dom a d2 -> mem (a w3) (E3 d2)) ->
  in_dom a (prop3 w1 E1 w2 E2 w3 E3 d).
Proof.
  intros Ha H1 H. unfold prop3. apply rfd_sound; auto. intros Ha1.
  destruct (H _ eq_refl Ha1) as [H2 H3]. apply rfd_sound; auto. intros Ha2.
  apply rfd_sound; auto.
Qed.

Lemma prop3_spec (w1 : X) E1 (w2 : X) E2 (w3 : X) E3 (d : dom) :
  w1 <> w2 -> w1 <> w3 -> w2 <> w3 ->
  isbotI (prop3 w1 E1 w2 E2 w3 E3 d) = false ->
  exists I1 I2 I3,
    I1 = imeet (d w1) (E1 d) /\
    I2 = imeet (d w2) (E2 (upd d w1 I1)) /\
    I3 = imeet (d w3) (E3 (upd (upd d w1 I1) w2 I2)) /\
    isbot I1 = false /\ isbot I2 = false /\ isbot I3 = false /\
    prop3 w1 E1 w2 E2 w3 E3 d w1 = I1 /\ prop3 w1 E1 w2 E2 w3 E3 d w2 = I2 /\
    prop3 w1 E1 w2 E2 w3 E3 d w3 = I3 /\
    (forall w, w <> w1 -> w <> w2 -> w <> w3 -> prop3 w1 E1 w2 E2 w3 E3 d w = d w).
Proof.
  intros H12 H13 H23 Hnb. unfold prop3, rfd in *.
  set (I1 := imeet (d w1) (E1 d)) in *.
  destruct (isbot I1) eqn:N1; [rewrite isbotI_upd_bot in Hnb; [discriminate|exact N1]|].
  rewrite (upd_neq d w1 w2) in * by congruence.
  set (d1 := upd d w1 I1) in *.
  set (I2 := imeet (d w2) (E2 d1)) in *.
  destruct (isbot I2) eqn:N2; [rewrite isbotI_upd_bot in Hnb; [discriminate|exact N2]|].
  assert (Hd1w3 : upd d1 w2 I2 w3 = d w3).
  { rewrite upd_neq by congruence. unfold d1. rewrite upd_neq by congruence. reflexivity. }
  rewrite Hd1w3 in *.
  set (I3 := imeet (d w3) (E3 (upd d1 w2 I2))) in *.
  destruct (isbot I3) eqn:N3; [rewrite isbotI_upd_bot in Hnb; [discriminate|exact N3]|].
  exists I1, I2, I3. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [auto|]. split; [auto|]. split; [auto|]. split; [|split; [|split]].
  - rewrite upd_neq by congruence. rewrite upd_neq by congruence. unfold d1; apply upd_eq.
  - rewrite upd_neq by congruence. apply upd_eq.
  - apply upd_eq.
  - intros w Hw1 Hw2 Hw3. rewrite !upd_neq by congruence. unfold d1. rewrite upd_neq; auto.
Qed.

(** Relations over three variables, and solution builders. *)
Definition R3 (P : Z -> Z -> Z -> Prop) (x y z : X) : Asn -> Prop :=
  fun a => P (a x) (a y) (a z).

Definition asn_upd (a : Asn) (w : X) (v : Z) : Asn := fun u => if X_eq_dec u w then v else a u.

Definition asn3 (d : dom) (x y z : X) (vx vy vz : Z) : Asn :=
  fun u => if X_eq_dec u x then vx else if X_eq_dec u y then vy
           else if X_eq_dec u z then vz else pick (d u).

Lemma sol3 (P : Z -> Z -> Z -> Prop) (x y z : X) (d : dom) (vx vy vz : Z) :
  x <> y -> x <> z -> y <> z -> isbotI d = false ->
  mem vx (d x) -> mem vy (d y) -> mem vz (d z) -> P vx vy vz ->
  exists a, in_dom a d /\ R3 P x y z a /\ a x = vx /\ a y = vy /\ a z = vz.
Proof.
  intros Hxy Hxz Hyz Hd Hx Hy Hz HP.
  assert (Ex : asn3 d x y z vx vy vz x = vx).
  { unfold asn3. destruct (X_eq_dec x x); congruence. }
  assert (Ey : asn3 d x y z vx vy vz y = vy).
  { unfold asn3. destruct (X_eq_dec y x); [congruence|]. destruct (X_eq_dec y y); congruence. }
  assert (Ez : asn3 d x y z vx vy vz z = vz).
  { unfold asn3. destruct (X_eq_dec z x); [congruence|].
    destruct (X_eq_dec z y); [congruence|]. destruct (X_eq_dec z z); congruence. }
  exists (asn3 d x y z vx vy vz). split; [|split; [|split; [|split]]]; auto.
  - intros u. unfold asn3. destruct (X_eq_dec u x); [subst; auto|].
    destruct (X_eq_dec u y); [subst; auto|]. destruct (X_eq_dec u z); [subst; auto|].
    apply pick_mem. rewrite isbotI_false in Hd. auto.
  - unfold R3. rewrite Ex, Ey, Ez. auto.
Qed.

Definition hull_sol (R : Asn -> Prop) (d : dom) (w : X) (v : Z) : Prop :=
  (exists a, in_dom a d /\ R a /\ a w <= v) /\ (exists a, in_dom a d /\ R a /\ v <= a w).

Lemma hull_of_sol (R : Asn -> Prop) (d : dom) (w : X) (v : Z) (a : Asn) :
  in_dom a d -> R a -> a w = v -> hull_sol R d w v.
Proof. intros H1 H2 H3. split; exists a; (split; [auto|split; [auto|lia]]). Qed.

Lemma hull_sol3 (P : Z -> Z -> Z -> Prop) (x y z : X) (d : dom) (vx vy vz : Z) :
  x <> y -> x <> z -> y <> z -> isbotI d = false ->
  mem vx (d x) -> mem vy (d y) -> mem vz (d z) -> P vx vy vz ->
  hull_sol (R3 P x y z) d x vx /\ hull_sol (R3 P x y z) d y vy /\ hull_sol (R3 P x y z) d z vz.
Proof.
  intros. destruct (sol3 P x y z d vx vy vz) as [a [Ha [HR [Ex [Ey Ez]]]]]; auto.
  split; [|split]; eapply hull_of_sol; eauto.
Qed.

(** Completeness of a propagator result, variable by variable. *)
Lemma complete_at_intro (P : Z -> Z -> Z -> Prop) (x y z : X) (d e : dom) :
  leI e d ->
  (isbotI e = false -> forall w, w <> x -> w <> y -> w <> z -> e w = d w) ->
  (isbotI e = false -> forall v, mem v (e x) -> hull_sol (R3 P x y z) d x v) ->
  (isbotI e = false -> forall v, mem v (e y) -> hull_sol (R3 P x y z) d y v) ->
  (isbotI e = false -> forall v, mem v (e z) -> hull_sol (R3 P x y z) d z v) ->
  complete_at (R3 P x y z) d e.
Proof.
  intros Hred Hother Hx Hy Hz He w v Hv.
  destruct (X_eq_dec w x) as [->|Hwx]; [apply Hx; auto|].
  destruct (X_eq_dec w y) as [->|Hwy]; [apply Hy; auto|].
  destruct (X_eq_dec w z) as [->|Hwz]; [apply Hz; auto|].
  rewrite (Hother He w Hwx Hwy Hwz) in Hv.
  assert (Hex : isbot (e x) = false) by (rewrite isbotI_false in He; auto).
  destruct (proj1 (Hx He (pick (e x)) (pick_mem _ Hex))) as [a [Ha [HR _]]].
  assert (H : in_dom (asn_upd a w v) d /\ R3 P x y z (asn_upd a w v) /\ asn_upd a w v w = v).
  { unfold asn_upd, R3. split; [|split].
    - intros u. destruct (X_eq_dec u w); subst; auto.
    - destruct (X_eq_dec x w); [congruence|]. destruct (X_eq_dec y w); [congruence|].
      destruct (X_eq_dec z w); [congruence|]. exact HR.
    - destruct (X_eq_dec w w); congruence. }
  destruct H as [H1 [H2 H3]]. split; exists (asn_upd a w v); (split; [auto|split; [auto|lia]]).
Qed.

Lemma is_best_ext (R R' : Asn -> Prop) (d e : dom) :
  (forall a, R a <-> R' a) -> is_best R d e -> is_best R' d e.
Proof.
  intros HR [Hs Hc]. split.
  - intros a Ha H. apply Hs; auto. apply HR; auto.
  - intros He x v Hv. destruct (Hc He x v Hv) as [[a [H1 [H2 H3]]] [a' [H1' [H2' H3']]]].
    split; [exists a|exists a']; rewrite <- HR; auto.
Qed.

Lemma isbotI_comp (d : dom) (w : X) : isbotI d = false -> isbot (d w) = false.
Proof. rewrite isbotI_false. auto. Qed.

Lemma isub_sound (i j : itv) (x z : Z) : mem x i -> mem z j -> mem (x - z) (isub i j).
Proof.
  intros Hx Hz. rewrite isub_iadd. replace (x - z) with (x + - z) by lia.
  apply iadd_sound; auto. apply mem_ineg. rewrite Z.opp_involutive. auto.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Addition and subtraction propagators (Figure 1-III) *)

Definition prop_add (x y z : X) : dom -> dom :=
  prop3 x (fun d => iadd (d y) (d z)) y (fun d => isub (d x) (d z)) z (fun d => isub (d x) (d y)).

(** [I[x = y - z] = I[y = x + z]]. *)
Definition prop_sub (x y z : X) : dom -> dom := prop_add y x z.

Lemma prop_add_best (x y z : X) (d : dom) : x <> y -> x <> z -> y <> z ->
  is_best (R3 (fun u v w => u = v + w) x y z) d (prop_add x y z d).
Proof.
  intros Hxy Hxz Hyz. split.
  - intros a Ha HR. unfold R3 in HR. apply prop3_sound; auto.
    + rewrite HR. apply iadd_sound; auto.
    + intros d1 -> Ha1. split.
      * replace (a y) with (a x - a z) by lia. apply isub_sound; auto.
      * intros d2 -> Ha2. replace (a z) with (a x - a y) by lia. apply isub_sound; auto.
  - assert (Hred := prop3_red x (fun d => iadd (d y) (d z)) y (fun d => isub (d x) (d z))
                      z (fun d => isub (d x) (d y)) d).
    apply complete_at_intro; auto; intros He;
      assert (Hd := leI_nb _ _ Hred He);
      destruct (prop3_spec _ _ _ _ _ _ d Hxy Hxz Hyz He)
        as [I1 [I2 [I3 [D1 [D2 [D3 [N1 [N2 [N3 [Ex [Ey [Ez Ho]]]]]]]]]]]];
      unfold prop_add; try rewrite Ex; try rewrite Ey; try rewrite Ez; auto; intros v Hv.
    + rewrite D1 in Hv. apply mem_meet in Hv. destruct Hv as [Hv1 Hv2].
      apply iadd_exact in Hv2; try apply isbotI_comp; auto.
      destruct Hv2 as [vy [vz [Hvy [Hvz ->]]]].
      apply (hull_sol3 (fun u v w => u = v + w) x y z d (vy + vz) vy vz); auto.
    + rewrite D2 in Hv. rewrite upd_eq, upd_neq in Hv by congruence.
      apply mem_meet in Hv. destruct Hv as [Hv1 Hv2].
      apply isub_exact in Hv2; try apply isbotI_comp; auto.
      destruct Hv2 as [vx [vz [Hvx [Hvz ->]]]]. rewrite D1, mem_meet in Hvx.
      apply (hull_sol3 (fun u v w => u = v + w) x y z d vx (vx - vz) vz); try tauto; lia.
    + rewrite D3 in Hv. rewrite upd_eq, (upd_neq _ y x), upd_eq in Hv by congruence.
      apply mem_meet in Hv. destruct Hv as [Hv1 Hv2].
      apply isub_exact in Hv2; auto. destruct Hv2 as [vx [vy [Hvx [Hvy ->]]]].
      rewrite D1, mem_meet in Hvx. rewrite D2, mem_meet in Hvy.
      apply (hull_sol3 (fun u v w => u = v + w) x y z d vx vy (vx - vy)); try tauto; lia.
Qed.

(** [claim 14]: the addition and subtraction propagators are the best
    propagators (for pairwise distinct variables). *)
Theorem claim_14_add_sub_best (x y z : X) : x <> y -> x <> z -> y <> z ->
  (forall d, eqvI (prop_add x y z d) (best_I (mkC x OAdd y z) d)) /\
  (forall d, eqvI (prop_sub x y z d) (best_I (mkC x OSub y z) d)).
Proof.
  intros Hxy Hxz Hyz. split; intros d; rewrite best_I_bestR; apply is_best_iff.
  - apply (prop_add_best x y z d); auto.
  - eapply is_best_ext; [|apply (prop_add_best y x z d); auto].
    intros a. unfold R3, rel; simpl. lia.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Floor division propagator for a positive denominator (Figure 1-IV) *)

Definition prop_fdivp (x y z : X) : dom -> dom :=
  prop3 z (fun d => fden (d x) (d y)) y (fun d => fnum (d x) (d z)) x (fun d => fdivp (d y) (d z)).

Lemma fsol_sol (x y z : X) (d : dom) (vx vy vz : Z) :
  x <> y -> x <> z -> y <> z -> isbotI d = false -> fsol (d x) (d y) (d z) vx vy vz ->
  exists a, in_dom a d /\ R3 (rel_op OFdivP) x y z a /\ a x = vx /\ a y = vy /\ a z = vz.
Proof.
  intros Hxy Hxz Hyz Hd [Hx [Hy [Hz [Hz1 E]]]]. apply sol3; auto.
  simpl. unfold floor_div. split; [split|]; lia.
Qed.

Lemma prop_fdivp_best (x y z : X) (d : dom) : x <> y -> x <> z -> y <> z ->
  is_best (R3 (rel_op OFdivP) x y z) d (prop_fdivp x y z d).
Proof.
  intros Hxy Hxz Hyz. split.
  - intros a Ha HR. unfold R3 in HR; simpl in HR. unfold floor_div in HR.
    destruct HR as [[_ Ex] Hz].
    destruct (floor_spec (a y) (a z) Hz) as [F1 F2]. rewrite <- Ex in F1, F2.
    assert (Nx : isbot (d x) = false) by (apply isbot_false_iff; exists (a x); auto).
    assert (Ny : isbot (d y) = false) by (apply isbot_false_iff; exists (a y); auto).
    apply prop3_sound; auto.
    + apply mem_fden_iff; auto.
      split; [lia|split]; exists (a x), (a y); (split; [auto|split; [auto|lia]]).
    + intros d1 -> Ha1. split.
      * apply (fnum_sound _ _ (a x) (a y) (a z)); auto.
        rewrite upd_eq. apply fst_meet_ge, fden_fst.
      * intros d2 -> Ha2. rewrite Ex. apply fdivp_sound; auto.
        rewrite upd_neq by congruence. rewrite upd_eq. apply fst_meet_ge, fden_fst.
  - assert (Hred := prop3_red z (fun d => fden (d x) (d y)) y (fun d => fnum (d x) (d z))
                      x (fun d => fdivp (d y) (d z)) d).
    assert (Hzy : z <> y) by congruence. assert (Hzx : z <> x) by congruence.
    assert (Hyx : y <> x) by congruence.
    apply complete_at_intro; auto; intros He;
      assert (Hd := leI_nb _ _ Hred He);
      destruct (prop3_spec _ _ _ _ _ _ d Hzy Hzx Hyx He)
        as [I1 [I2 [I3 [D1 [D2 [D3 [N1 [N2 [N3 [Ez [Ey [Ex Ho]]]]]]]]]]]];
      unfold prop_fdivp; try rewrite Ex; try rewrite Ey; try rewrite Ez; auto; intros v Hv.
    all: cbv beta in D1, D2, D3.
    all: rewrite (upd_neq _ z x), upd_eq in D2 by congruence.
    all: rewrite upd_eq, (upd_neq _ y z), upd_eq in D3 by congruence.
    all: assert (Nx := isbotI_comp d x Hd); assert (Ny := isbotI_comp d y Hd).
    + rewrite D3 in Hv.
      destruct (fdivp_step_x (d x) (d y) (d z) I1 I2 v D1 D2 Nx Ny N1 N2 Hv)
        as [[vx [vy [vz [Hs Hle]]]] [vx' [vy' [vz' [Hs' Hle']]]]].
      destruct (fsol_sol x y z d vx vy vz) as [a [Ha [HR [Ea _]]]]; auto.
      destruct (fsol_sol x y z d vx' vy' vz') as [a' [Ha' [HR' [Ea' _]]]]; auto.
      split; [exists a|exists a']; (split; [auto|split; [auto|lia]]).
    + rewrite D2 in Hv.
      destruct (fdivp_step_y (d x) (d y) (d z) I1 v D1 Nx Ny N1 Hv)
        as [[vx [vy [vz [Hs Hle]]]] [vx' [vy' [vz' [Hs' Hle']]]]].
      destruct (fsol_sol x y z d vx vy vz) as [a [Ha [HR [_ [Ea _]]]]]; auto.
      destruct (fsol_sol x y z d vx' vy' vz') as [a' [Ha' [HR' [_ [Ea' _]]]]]; auto.
      split; [exists a|exists a']; (split; [auto|split; [auto|lia]]).
    + rewrite D1 in Hv.
      destruct (fdivp_step_z (d x) (d y) (d z) v Nx Ny Hv) as [vx [vy Hs]].
      destruct (fsol_sol x y z d vx vy v) as [a [Ha [HR [_ [_ Ea]]]]]; auto.
      eapply hull_of_sol; eauto.
Qed.

(** [claim 15] (Theorem 1): [I[x = fdiv+(y, z)] = I^best[x = fdiv+(y, z)]]
    (for pairwise distinct variables). *)
Theorem claim_15_fdivp_best (x y z : X) : x <> y -> x <> z -> y <> z ->
  forall d, eqvI (prop_fdivp x y z d) (best_I (mkC x OFdivP y z) d).
Proof.
  intros Hxy Hxz Hyz d. rewrite best_I_bestR. apply is_best_iff.
  apply (prop_fdivp_best x y z d); auto.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Combinators of Figure 1-V and preservation of the best property *)

(** Pointwise join of propagators. *)
Definition pjoin (p1 p2 : dom -> dom) : dom -> dom := fun d => djoin (p1 d) (p2 d).

(** [zneg_uv(d) = d[u -> neg(d(u)), v -> neg(d(v))]]. *)
Definition zneg2 (u v : X) (d : dom) : dom := upd (upd d u (ineg (d u))) v (ineg (d v)).

(** [zneg_uv o p o zneg_uv]. *)
Definition conj2 (u v : X) (p : dom -> dom) : dom -> dom := fun d => zneg2 u v (p (zneg2 u v d)).

(** [pos_v(d) = d[v -> d(v) meet [0, oo]]], [neg_v(d) = d[v -> d(v) meet [-oo, 0]]]. *)
Definition pos_v (v : X) (d : dom) : dom := upd d v (imeet (d v) (Fin 0, PInf)).
Definition neg_v (v : X) (d : dom) : dom := upd d v (imeet (d v) (NInf, Fin 0)).

(** Negation of two variables of an assignment. *)
Definition neg2 (u v : X) (a : Asn) : Asn :=
  fun w => if X_eq_dec w u then - a w else if X_eq_dec w v then - a w else a w.

Definition R_ext (R : Asn -> Prop) : Prop := forall a b, (forall w, a w = b w) -> R a -> R b.

Lemma R3_ext (P : Z -> Z -> Z -> Prop) (x y z : X) : R_ext (R3 P x y z).
Proof. intros a b H. unfold R3. rewrite !H. auto. Qed.

Lemma in_dom_ext (a b : Asn) (d : dom) : (forall w, a w = b w) -> in_dom a d -> in_dom b d.
Proof. intros H Ha w. rewrite <- H. auto. Qed.

Lemma is_best_join (R1 R2 : Asn -> Prop) (d e1 e2 : dom) :
  is_best R1 d e1 -> is_best R2 d e2 -> is_best (fun a => R1 a \/ R2 a) d (djoin e1 e2).
Proof.
  intros [S1 C1] [S2 C2]. split.
  - intros a Ha HR. unfold djoin.
    destruct HR as [H|H].
    + assert (Ha1 := S1 a Ha H). rewrite (in_dom_nb _ _ Ha1).
      destruct (isbotI e2); auto. intros w. apply mem_join_l; auto.
    + assert (Ha2 := S2 a Ha H). destruct (isbotI e1); auto.
      rewrite (in_dom_nb _ _ Ha2). intros w. apply mem_join_r; auto.
  - intros Hj w v Hv. unfold djoin in Hj, Hv. destruct (isbotI e1) eqn:E1.
    + destruct (C2 Hj w v Hv) as [[a [Ha1 [Ha2 Ha3]]] [a' [Ha1' [Ha2' Ha3']]]].
      split; [exists a|exists a']; auto.
    + destruct (isbotI e2) eqn:E2.
      * destruct (C1 Hj w v Hv) as [[a [Ha1 [Ha2 Ha3]]] [a' [Ha1' [Ha2' Ha3']]]].
        split; [exists a|exists a']; auto.
      * destruct (mem_join_inv v _ _ Hv) as [[w1 [Hw1 Hw1']] [w2 [Hw2 Hw2']]]. split.
        -- destruct Hw1 as [Hw1|Hw1].
           ++ destruct (C1 E1 w w1 Hw1) as [[a [Ha1 [Ha2 Ha3]]] _].
              exists a. split; [auto|split; [auto|lia]].
           ++ destruct (C2 E2 w w1 Hw1) as [[a [Ha1 [Ha2 Ha3]]] _].
              exists a. split; [auto|split; [auto|lia]].
        -- destruct Hw2 as [Hw2|Hw2].
           ++ destruct (C1 E1 w w2 Hw2) as [_ [a [Ha1 [Ha2 Ha3]]]].
              exists a. split; [auto|split; [auto|lia]].
           ++ destruct (C2 E2 w w2 Hw2) as [_ [a [Ha1 [Ha2 Ha3]]]].
              exists a. split; [auto|split; [auto|lia]].
Qed.

Lemma zneg2_at (u v : X) (d : dom) (w : X) : u <> v ->
  zneg2 u v d w = if X_eq_dec w u then ineg (d w) else if X_eq_dec w v then ineg (d w) else d w.
Proof.
  intros Huv. unfold zneg2, upd.
  destruct (X_eq_dec w v), (X_eq_dec w u); subst; try congruence;
    try (destruct (X_eq_dec u u); congruence).
Qed.

Lemma in_dom_zneg2 (u v : X) (d : dom) (a : Asn) : u <> v ->
  (in_dom a (zneg2 u v d) <-> in_dom (neg2 u v a) d).
Proof.
  intros Huv. split; intros H w; specialize (H w); rewrite ?zneg2_at in * by auto;
    unfold neg2 in *; destruct (X_eq_dec w u), (X_eq_dec w v); subst;
    rewrite ?mem_ineg in *; auto; rewrite ?Z.opp_involutive in *; auto.
Qed.

Lemma neg2_invol (u v : X) (a : Asn) (w : X) : neg2 u v (neg2 u v a) w = a w.
Proof. unfold neg2. destruct (X_eq_dec w u), (X_eq_dec w v); lia. Qed.

Lemma isbotI_zneg2 (u v : X) (d : dom) : u <> v -> isbotI (zneg2 u v d) = isbotI d.
Proof.
  intros Huv. assert (H : forall w, isbot (zneg2 u v d w) = isbot (d w)).
  { intros w. rewrite zneg2_at by auto. destruct (X_eq_dec w u), (X_eq_dec w v);
      rewrite ?isbot_ineg; auto. }
  destruct (isbotI d) eqn:E.
  - apply isbotI_true in E. destruct E as [w Hw]. apply isbotI_true. exists w. rewrite H; auto.
  - rewrite isbotI_false in E |- *. intros w. rewrite H; auto.
Qed.

Lemma is_best_conj (R : Asn -> Prop) (u v : X) (d e : dom) : u <> v -> R_ext R ->
  is_best R (zneg2 u v d) e -> is_best (fun a => R (neg2 u v a)) d (zneg2 u v e).
Proof.
  intros Huv HR [S C]. split.
  - intros a Ha Hr. apply in_dom_zneg2; auto. apply S; auto. apply in_dom_zneg2; auto.
    apply (in_dom_ext a); auto. intros w; rewrite neg2_invol; auto.
  - intros Hnb w v0 Hv. rewrite isbotI_zneg2 in Hnb by auto.
    assert (Hb : forall b, in_dom b (zneg2 u v d) -> R b ->
              in_dom (neg2 u v b) d /\ R (neg2 u v (neg2 u v b))).
    { intros b Hb1 Hb2. split; [apply in_dom_zneg2; auto|].
      apply (HR b); auto. intros w'; rewrite neg2_invol; auto. }
    rewrite zneg2_at in Hv by auto.
    destruct (X_eq_dec w u) as [Hwu|Hwu]; [|destruct (X_eq_dec w v) as [Hwv|Hwv]].
    1,2: apply mem_ineg in Hv; destruct (C Hnb w (- v0) Hv) as [[b [Hb1 [Hb2 Hb3]]] [b' [Hb1' [Hb2' Hb3']]]];
      destruct (Hb b Hb1 Hb2) as [Hn1 Hn2]; destruct (Hb b' Hb1' Hb2') as [Hn1' Hn2'];
      split; [exists (neg2 u v b')|exists (neg2 u v b)]; (split; [auto|split; [auto|]]);
      unfold neg2; destruct (X_eq_dec w u); try congruence; try destruct (X_eq_dec w v); try congruence; lia.
    destruct (C Hnb w v0 Hv) as [[b [Hb1 [Hb2 Hb3]]] [b' [Hb1' [Hb2' Hb3']]]].
    destruct (Hb b Hb1 Hb2) as [Hn1 Hn2]. destruct (Hb b' Hb1' Hb2') as [Hn1' Hn2'].
    split; [exists (neg2 u v b)|exists (neg2 u v b')]; (split; [auto|split; [auto|]]);
      unfold neg2; destruct (X_eq_dec w u); try congruence; destruct (X_eq_dec w v); try congruence; lia.
Qed.

Lemma in_dom_upd_meet (a : Asn) (d : dom) (v : X) (E : itv) :
  in_dom a (upd d v (imeet (d v) E)) <-> in_dom a d /\ mem (a v) E.
Proof.
  split.
  - intros H. split.
    + intros w. specialize (H w). unfold upd in H. destruct (X_eq_dec w v); subst; auto.
      apply mem_meet in H; tauto.
    + specialize (H v). rewrite upd_eq, mem_meet in H. tauto.
  - intros [H1 H2]. apply in_dom_upd; auto. apply mem_meet; auto.
Qed.

Lemma is_best_restrict (R : Asn -> Prop) (v : X) (E : itv) (d e : dom) :
  is_best R (upd d v (imeet (d v) E)) e -> is_best (fun a => R a /\ mem (a v) E) d e.
Proof.
  intros [S C]. split.
  - intros a Ha [Hr HE]. apply S; auto. apply in_dom_upd_meet; auto.
  - intros Hnb w v0 Hv. destruct (C Hnb w v0 Hv) as [[b [Hb1 [Hb2 Hb3]]] [b' [Hb1' [Hb2' Hb3']]]].
    apply in_dom_upd_meet in Hb1, Hb1'.
    split; [exists b|exists b']; tauto.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Integer division propagators (Figure 1-V) *)

Definition prop_fdiv (x y z : X) : dom -> dom :=
  pjoin (prop_fdivp x y z) (conj2 y z (prop_fdivp x y z)).

Definition prop_cdiv (x y z : X) : dom -> dom :=
  pjoin (conj2 x y (prop_fdivp x y z)) (conj2 x z (prop_fdivp x y z)).

Definition prop_ediv (x y z : X) : dom -> dom :=
  pjoin (prop_fdivp x y z) (conj2 x z (prop_fdivp x y z)).

Definition prop_tdiv (x y z : X) : dom -> dom :=
  pjoin (pjoin (pjoin (fun d => prop_fdivp x y z (pos_v y d))              (* quadrant 1 *)
                      (fun d => conj2 x z (prop_fdivp x y z) (pos_v y d)))  (* quadrant 2 *)
               (fun d => conj2 x y (prop_fdivp x y z) (neg_v y d)))         (* quadrant 3 *)
        (fun d => conj2 y z (prop_fdivp x y z) (neg_v y d)).                (* quadrant 4 *)

Lemma mem_pos_iff (v : Z) : mem v (Fin 0, PInf) <-> 0 <= v.
Proof. unfold mem; simpl; zs. tauto. Qed.

Lemma mem_neg_iff (v : Z) : mem v (NInf, Fin 0) <-> v <= 0.
Proof. unfold mem; simpl; zs. tauto. Qed.

Ltac neg2_simpl :=
  unfold neg2; repeat match goal with |- context [X_eq_dec ?a ?b] =>
    destruct (X_eq_dec a b); try congruence end.

(** [claim 17] (Theorem 3): the propagators for [fdiv], [cdiv], [ediv] and
    [tdiv] are the best propagators (for pairwise distinct variables). *)
Theorem claim_17_div_best (x y z : X) : x <> y -> x <> z -> y <> z -> forall d,
  eqvI (prop_fdiv x y z d) (best_I (mkC x OFdiv y z) d) /\
  eqvI (prop_cdiv x y z d) (best_I (mkC x OCdiv y z) d) /\
  eqvI (prop_ediv x y z d) (best_I (mkC x OEdiv y z) d) /\
  eqvI (prop_tdiv x y z d) (best_I (mkC x OTdiv y z) d).
Proof.
  intros Hxy Hxz Hyz d.
  assert (F : forall d, is_best (R3 (rel_op OFdivP) x y z) d (prop_fdivp x y z d))
    by (intros; apply prop_fdivp_best; auto).
  assert (C : forall u v d, u <> v ->
            is_best (fun a => R3 (rel_op OFdivP) x y z (neg2 u v a)) d (conj2 u v (prop_fdivp x y z) d)).
  { intros u v d0 Huv. apply is_best_conj; auto. apply R3_ext. }
  assert (Hzy : z <> y) by congruence.
  split; [|split; [|split]]; rewrite best_I_bestR; apply is_best_iff.
  - eapply is_best_ext; [|apply is_best_join; [apply F|apply C; auto]].
    intros a. unfold R3, rel. cbn [cx cop cy cz rel_op]. neg2_simpl. apply fdiv_cases.
  - eapply is_best_ext; [|apply is_best_join; apply C; auto].
    intros a. unfold R3, rel. cbn [cx cop cy cz rel_op]. neg2_simpl. apply cdiv_cases.
  - eapply is_best_ext; [|apply is_best_join; [apply F|apply C; auto]].
    intros a. unfold R3, rel. cbn [cx cop cy cz rel_op]. neg2_simpl. apply ediv_cases.
  - eapply is_best_ext.
    2: { unfold prop_tdiv, pjoin.
         apply is_best_join; [apply is_best_join; [apply is_best_join|]|];
           unfold pos_v, neg_v; apply is_best_restrict; [apply F|apply C|apply C|apply C]; auto. }
    intros a. unfold R3, rel. cbn [cx cop cy cz rel_op]. neg2_simpl.
    rewrite !mem_pos_iff, !mem_neg_iff. apply tdiv_cases.
Qed.

Lemma prop_fdiv_best (u v w : X) (d : dom) : u <> v -> u <> w -> v <> w ->
  is_best (rel (mkC u OFdiv v w)) d (prop_fdiv u v w d).
Proof.
  intros Huv Huw Hvw. apply is_best_iff. rewrite <- best_I_bestR.
  exact (proj1 (claim_17_div_best u v w Huv Huw Hvw d)).
Qed.

Lemma prop_cdiv_best (u v w : X) (d : dom) : u <> v -> u <> w -> v <> w ->
  is_best (rel (mkC u OCdiv v w)) d (prop_cdiv u v w d).
Proof.
  intros Huv Huw Hvw. apply is_best_iff. rewrite <- best_I_bestR.
  exact (proj1 (proj2 (claim_17_div_best u v w Huv Huw Hvw d))).
Qed.

(* ------------------------------------------------------------------ *)
(** ** Properties of propagators: soundness, best on assignments *)

Definition p_sound (c : cstr) (p : dom -> dom) : Prop := forall d, leI (best_I c d) (p d).

(** [gamma(d) = {asn}]. *)
Definition singleton (d : dom) (asn : Asn) : Prop := forall b, in_dom b d <-> (forall w, b w = asn w).

Definition p_best_asn (c : cstr) (p : dom -> dom) : Prop :=
  forall d asn, singleton d asn -> eqvI (p d) (best_I c d).

Lemma singleton_mem (d : dom) (asn : Asn) (w : X) (v : Z) :
  singleton d asn -> (mem v (d w) <-> v = asn w).
Proof.
  intros H. assert (Ha : in_dom asn d) by (apply H; auto). split.
  - intros Hv. assert (Hb : in_dom (asn_upd asn w v) d).
    { intros u. unfold asn_upd. destruct (X_eq_dec u w); subst; auto. }
    pose proof (proj1 (H _) Hb w) as Hw. unfold asn_upd in Hw.
    destruct (X_eq_dec w w); congruence.
  - intros ->. apply Ha.
Qed.

Lemma best_asn_intro (c : cstr) (p : dom -> dom) :
  p_sound c p -> reductive leI p ->
  (forall d asn, singleton d asn -> ~ rel c asn -> isbotI (p d) = true) ->
  p_best_asn c p.
Proof.
  intros S Rd B d asn Hs. apply eqvI_le. split; [|apply S].
  destruct (classic (rel c asn)) as [Hr|Hr]; [|left; apply (B d asn); auto].
  eapply leI_trans; [apply Rd|]. right. intros w. apply itv_le_mem. intros v Hv.
  rewrite best_I_bestR. apply mem_bestR. assert (Ha : in_dom asn d) by (apply Hs; auto).
  apply (singleton_mem d asn w v Hs) in Hv. subst v.
  split; exists asn; (split; [auto|split; [auto|lia]]).
Qed.

Lemma rfd_bot (d : dom) (w : X) (e : itv) (k : dom -> dom) :
  isbot (imeet (d w) e) = true -> isbotI (rfd d w e k) = true.
Proof. intros H. unfold rfd. rewrite H. apply isbotI_upd_bot; auto. Qed.

Lemma imul_singleton (d : dom) (asn : Asn) (x y z : X) : singleton d asn ->
  isbot (imeet (d x) (imul (d y) (d z))) = false -> asn x = asn y * asn z.
Proof.
  intros Hs Hnb. apply isbot_meet_mem in Hnb. destruct Hnb as [v [Hvx Hvm]].
  apply (singleton_mem _ _ _ _ Hs) in Hvx. assert (Ha : in_dom asn d) by (apply Hs; auto).
  assert (Ny : isbot (d y) = false) by (apply isbot_false_iff; exists (asn y); auto).
  assert (Nz : isbot (d z) = false) by (apply isbot_false_iff; exists (asn z); auto).
  apply imul_mem in Hvm; auto. destruct Hvm as [[y1 [z1 [H1 [H2 H3]]]] [y2 [z2 [H4 [H5 H6]]]]].
  apply (singleton_mem _ _ _ _ Hs) in H1, H2, H4, H5. subst. lia.
Qed.

Lemma imul_mono (i i' j j' : itv) : itv_le i i' -> itv_le j j' ->
  isbot i = false -> isbot j = false -> itv_le (imul i j) (imul i' j').
Proof.
  intros Hi Hj Ni Nj. assert (Ni' := itv_le_nb _ _ Hi Ni). assert (Nj' := itv_le_nb _ _ Hj Nj).
  rewrite itv_le_mem in Hi, Hj |- *. intros v Hv. apply imul_mem in Hv; auto. apply imul_mem; auto.
  destruct Hv as [[y1 [z1 [H1 [H2 H3]]]] [y2 [z2 [H4 [H5 H6]]]]].
  split; [exists y1, z1|exists y2, z2]; auto.
Qed.

Lemma notin_mono (i i' : itv) (v : Z) : itv_le i i' -> notin v i' = true -> notin v i = true.
Proof. rewrite !notin_spec, itv_le_mem. intros H H' Hi. apply H', H, Hi. Qed.

(** Conditional application of a propagator. *)
Definition cond_step (c : dom -> bool) (h : dom -> dom) : dom -> dom :=
  fun d => if c d then h d else d.

Lemma cond_step_red (c : dom -> bool) (h : dom -> dom) :
  reductive leI h -> reductive leI (cond_step c h).
Proof. intros H d. unfold cond_step. destruct (c d); auto. apply leI_refl. Qed.

Lemma cond_step_mono (c : dom -> bool) (h : dom -> dom) :
  (forall d d', leI d d' -> isbotI d = false -> c d' = true -> c d = true) ->
  monotone leI h -> reductive leI h -> monotone leI (cond_step c h).
Proof.
  intros Hc Hm Hr d d' Hdd. destruct (isbotI d) eqn:E.
  - left. eapply leI_bot; [apply cond_step_red; exact Hr|exact E].
  - unfold cond_step. destruct (c d') eqn:E2.
    + rewrite (Hc d d' Hdd E E2). apply Hm, Hdd.
    + destruct (c d); [eapply leI_trans; [apply Hr|exact Hdd]|exact Hdd].
Qed.

Lemma cond_notin2 (u v : X) (d d' : dom) : leI d d' -> isbotI d = false ->
  (notin 0 (d' u) || notin 0 (d' v)) = true -> (notin 0 (d u) || notin 0 (d v)) = true.
Proof.
  intros [H|H] Hd Hc; [congruence|]. apply orb_true_iff in Hc. apply orb_true_iff.
  destruct Hc; [left|right]; eapply notin_mono; eauto.
Qed.

(** Composition of two best propagators: monotone and reductive. *)
Lemma best2_mono_red (R1 R2 : Asn -> Prop) (p1 p2 : dom -> dom) :
  (forall d, is_best R1 d (p1 d)) -> (forall d, is_best R2 d (p2 d)) ->
  monotone leI (fun d => p2 (p1 d)) /\ reductive leI (fun d => p2 (p1 d)).
Proof.
  intros H1 H2. split.
  - intros d d' Hdd. apply (is_best_monotone R2 (p1 d) (p1 d')); auto.
    apply (is_best_monotone R1 d d'); auto.
  - intros d. eapply leI_trans; [apply (is_best_reductive R2), H2|apply (is_best_reductive R1), H1].
Qed.

(* ------------------------------------------------------------------ *)
(** ** Multiplication propagator [I^2026] (Figure 1-VI) *)

Definition prop_mul26 (x y z : X) (d : dom) : dom :=
  rfd d x (imul (d y) (d z)) (fun d =>
    cond_step (fun d => notin 0 (d x) || notin 0 (d y))
              (fun d => prop_fdiv z x y (prop_cdiv z x y d))
      (cond_step (fun d => notin 0 (d x) || notin 0 (d z))
                 (fun d => prop_fdiv y x z (prop_cdiv y x z d)) d)).

Lemma mul26_sound_at (x y z : X) (d : dom) (a : Asn) : x <> y -> x <> z -> y <> z ->
  in_dom a d -> a x = a y * a z -> in_dom a (prop_mul26 x y z d).
Proof.
  intros Hxy Hxz Hyz Ha Hax. unfold prop_mul26. apply rfd_sound; auto.
  { rewrite Hax. apply imul_sound; auto. }
  intros Ha1. set (d1 := upd d x (imeet (d x) (imul (d y) (d z)))) in *.
  assert (Ha2 : in_dom a (cond_step (fun d => notin 0 (d x) || notin 0 (d z))
                 (fun d => prop_fdiv y x z (prop_cdiv y x z d)) d1)).
  { unfold cond_step. destruct (notin 0 (d1 x) || notin 0 (d1 z)) eqn:Ec; auto.
    assert (Hz : a z <> 0).
    { intros Hz0. apply orb_true_iff in Ec. destruct Ec as [Ec|Ec]; apply notin_spec in Ec;
        apply Ec; [replace 0 with (a x) by lia|rewrite <- Hz0]; apply Ha1. }
    destruct (proj1 (claim_18_mul_cdiv_fdiv (a x) (a y) (a z) Hz) Hax) as [Hc Hf].
    apply (proj1 (prop_fdiv_best y x z _ (not_eq_sym Hxy) Hyz Hxz)); [|split; auto].
    apply (proj1 (prop_cdiv_best y x z _ (not_eq_sym Hxy) Hyz Hxz)); [auto|split; auto]. }
  set (d2 := cond_step _ _ d1) in *. unfold cond_step at 1.
  destruct (notin 0 (d2 x) || notin 0 (d2 y)) eqn:Ec; auto.
  assert (Hy : a y <> 0).
  { intros Hy0. apply orb_true_iff in Ec. destruct Ec as [Ec|Ec]; apply notin_spec in Ec;
      apply Ec; [replace 0 with (a x) by lia|rewrite <- Hy0]; apply Ha2. }
  assert (Hax' : a x = a z * a y) by lia.
  destruct (proj1 (claim_18_mul_cdiv_fdiv (a x) (a z) (a y) Hy) Hax') as [Hc Hf].
  apply (proj1 (prop_fdiv_best z x y _ (not_eq_sym Hxz) (not_eq_sym Hyz) Hxy)); [|split; auto].
  apply (proj1 (prop_cdiv_best z x y _ (not_eq_sym Hxz) (not_eq_sym Hyz) Hxy)); [auto|split; auto].
Qed.

(** [claim 19]: [I^2026[x = y * z]] is sound, best on assignments,
    reductive and monotone. *)
Theorem claim_19_mul26 (x y z : X) : x <> y -> x <> z -> y <> z ->
  p_sound (mkC x OMul y z) (prop_mul26 x y z) /\
  p_best_asn (mkC x OMul y z) (prop_mul26 x y z) /\
  reductive leI (prop_mul26 x y z) /\ monotone leI (prop_mul26 x y z).
Proof.
  intros Hxy Hxz Hyz.
  destruct (best2_mono_red _ _ _ _ (fun d => prop_cdiv_best y x z d (not_eq_sym Hxy) Hyz Hxz)
              (fun d => prop_fdiv_best y x z d (not_eq_sym Hxy) Hyz Hxz)) as [Mh1 Rh1].
  destruct (best2_mono_red _ _ _ _
              (fun d => prop_cdiv_best z x y d (not_eq_sym Hxz) (not_eq_sym Hyz) Hxy)
              (fun d => prop_fdiv_best z x y d (not_eq_sym Hxz) (not_eq_sym Hyz) Hxy)) as [Mh2 Rh2].
  assert (S : p_sound (mkC x OMul y z) (prop_mul26 x y z)).
  { intros d. rewrite best_I_bestR. apply sound_at_iff. intros a Ha HR.
    apply mul26_sound_at; auto. }
  assert (Rd : reductive leI (prop_mul26 x y z)).
  { intros d. unfold prop_mul26. apply rfd_red. intros d'.
    eapply leI_trans; apply cond_step_red; auto. }
  split; [exact S|split; [|split; [exact Rd|]]].
  - apply best_asn_intro; auto. intros d asn Hs Hr. unfold prop_mul26. apply rfd_bot.
    destruct (isbot (imeet (d x) (imul (d y) (d z)))) eqn:E; auto. exfalso. apply Hr.
    apply (imul_singleton d asn x y z Hs E).
  - intros d d' Hdd. unfold prop_mul26. apply rfd_mono; auto.
    + intros Hd. apply imul_mono; try apply isbotI_comp; auto;
        (destruct Hdd as [H|H]; [congruence|auto]).
    + intros d1 d1' Hd1.
      apply (cond_step_mono _ _ (fun d d' H1 H2 H3 => cond_notin2 x y d d' H1 H2 H3) Mh2 Rh2).
      apply (cond_step_mono _ _ (fun d d' H1 H2 H3 => cond_notin2 x z d d' H1 H2 H3) Mh1 Rh1).
      exact Hd1.
    + intros d1. eapply leI_trans; apply cond_step_red; auto.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Multiplication propagator [I^2007] of Apt and Zoeteweij (Figure 2) *)

Definition prop_mul07 (x y z : X) : dom -> dom :=
  prop3 x (fun d => imul (d y) (d z)) y (fun d => mulback (d x) (d z))
        z (fun d => mulback (d x) (d y)).

(** [claim 20]: [I^2007[x = y * z]] is sound, best on assignments,
    reductive and monotone. *)
Theorem claim_20_mul07 (x y z : X) : x <> y -> x <> z -> y <> z ->
  p_sound (mkC x OMul y z) (prop_mul07 x y z) /\
  p_best_asn (mkC x OMul y z) (prop_mul07 x y z) /\
  reductive leI (prop_mul07 x y z) /\ monotone leI (prop_mul07 x y z).
Proof.
  intros Hxy Hxz Hyz.
  assert (S : p_sound (mkC x OMul y z) (prop_mul07 x y z)).
  { intros d. rewrite best_I_bestR. apply sound_at_iff. intros a Ha HR.
    unfold rel in HR; cbn [cx cop cy cz rel_op] in HR.
    apply prop3_sound; auto.
    - rewrite HR. apply imul_sound; auto.
    - intros d1 -> Ha1. split.
      + apply (mulback_sound _ _ (a x) (a y) (a z)); auto.
      + intros d2 -> Ha2. apply (mulback_sound _ _ (a x) (a z) (a y)); auto. lia. }
  assert (Rd : reductive leI (prop_mul07 x y z)) by (intros d; apply prop3_red).
  split; [exact S|split; [|split; [exact Rd|]]].
  - apply best_asn_intro; auto. intros d asn Hs Hr. unfold prop_mul07, prop3. apply rfd_bot.
    destruct (isbot (imeet (d x) (imul (d y) (d z)))) eqn:E; auto. exfalso. apply Hr.
    apply (imul_singleton d asn x y z Hs E).
  - intros d d' Hdd. apply prop3_mono; auto.
    + intros d1 d1' [H|H] Hd1; [congruence|]. apply imul_mono; auto; apply isbotI_comp; auto.
    + intros d1 d1' [H|H] Hd1; [congruence|]. apply mulback_mono; auto; apply isbotI_comp; auto.
    + intros d1 d1' [H|H] Hd1; [congruence|]. apply mulback_mono; auto; apply isbotI_comp; auto.
Qed.

(* ------------------------------------------------------------------ *)
(** ** [I^2026] is strictly stronger than [I^2007] *)

Lemma rfd_nb_eq (d : dom) (w : X) (e : itv) (k : dom -> dom) :
  isbot (imeet (d w) e) = false -> rfd d w e k = k (upd d w (imeet (d w) e)).
Proof. intros H. unfold rfd. rewrite H. reflexivity. Qed.

Lemma prop3_eval (w1 : X) E1 (w2 : X) E2 (w3 : X) E3 (d : dom) (I1 I2 I3 : itv) :
  w1 <> w2 -> w1 <> w3 -> w2 <> w3 ->
  imeet (d w1) (E1 d) = I1 -> isbot I1 = false ->
  imeet (d w2) (E2 (upd d w1 I1)) = I2 -> isbot I2 = false ->
  imeet (d w3) (E3 (upd (upd d w1 I1) w2 I2)) = I3 -> isbot I3 = false ->
  prop3 w1 E1 w2 E2 w3 E3 d = upd (upd (upd d w1 I1) w2 I2) w3 I3.
Proof.
  intros H12 H13 H23 E1' N1 E2' N2 E3' N3. unfold prop3.
  rewrite rfd_nb_eq; rewrite E1'; auto.
  rewrite rfd_nb_eq; rewrite (upd_neq d w1 w2) by congruence; rewrite E2'; auto.
  rewrite rfd_nb_eq; rewrite (upd_neq _ w2 w3), (upd_neq d w1 w3) by congruence; rewrite E3'; auto.
Qed.

Lemma leI_sub (d d' : dom) (w : X) (v : Z) :
  leI d d' -> isbotI d = false -> mem v (d w) -> mem v (d' w).
Proof. intros [H|H] Hd Hv; [congruence|]. specialize (H w). rewrite itv_le_mem in H. auto. Qed.

(** Two successive best propagators for [u = cdiv(p, q)] and [u = fdiv(p, q)]
    keep only values between some [cdiv] and some [fdiv] of the input. *)
Lemma cdiv_fdiv_Mset (u p q : X) (d : dom) (v : Z) : u <> p -> u <> q -> p <> q ->
  isbotI (prop_fdiv u p q (prop_cdiv u p q d)) = false ->
  mem v (prop_fdiv u p q (prop_cdiv u p q d) u) -> Mset (d p) (d q) v.
Proof.
  intros Hup Huq Hpq Hnb Hv.
  destruct (prop_fdiv_best u p q (prop_cdiv u p q d) Hup Huq Hpq) as [_ Cf].
  assert (Bc := prop_cdiv_best u p q d Hup Huq Hpq).
  assert (Rc := is_best_reductive _ _ _ Bc). destruct Bc as [_ Cc].
  destruct (Cf Hnb u v Hv) as [[a [Ha [Hra Hau]]] [a' [Ha' [Hra' Hau']]]].
  unfold rel in Hra, Hra'; cbn [cx cop cy cz rel_op] in Hra, Hra'.
  destruct Hra as [Hq Ea]. destruct Hra' as [Hq' Ea'].
  assert (Ha'd := leI_in_dom _ _ _ Rc Ha').
  split.
  - assert (Hc : isbotI (prop_cdiv u p q d) = false) by (eapply in_dom_nb; eauto).
    destruct (Cc Hc u (a u) (Ha u)) as [[b [Hb [Hrb Hbu]]] _].
    unfold rel in Hrb; cbn [cx cop cy cz rel_op] in Hrb. destruct Hrb as [Hbq Eb].
    exists (b p), (b q). split; [apply Hb|split; [apply Hb|split; [auto|lia]]].
  - exists (a' p), (a' q). split; [apply Ha'd|split; [apply Ha'd|split; [auto|lia]]].
Qed.

Definition mul26_y (x y z : X) : dom -> dom :=
  cond_step (fun d => notin 0 (d x) || notin 0 (d z)) (fun d => prop_fdiv y x z (prop_cdiv y x z d)).
Definition mul26_z (x y z : X) : dom -> dom :=
  cond_step (fun d => notin 0 (d x) || notin 0 (d y)) (fun d => prop_fdiv z x y (prop_cdiv z x y d)).

Lemma mul26_eq (x y z : X) (d : dom) :
  isbot (imeet (d x) (imul (d y) (d z))) = false ->
  prop_mul26 x y z d = mul26_z x y z (mul26_y x y z (upd d x (imeet (d x) (imul (d y) (d z))))).
Proof. intros H. unfold prop_mul26. rewrite rfd_nb_eq by exact H. reflexivity. Qed.

Lemma mem_fin (v l u : Z) : mem v (Fin l, Fin u) <-> l <= v <= u.
Proof. unfold mem; simpl; zs. tauto. Qed.

(** [claim 21] (strictly stronger than Apt and Zoeteweij):
    [I^2026[x = y * z]] is pointwise below [I^2007[x = y * z]], and
    strictly below on some domain. *)
Theorem claim_21_mul26_stronger (x y z : X) : x <> y -> x <> z -> y <> z ->
  (forall d, leI (prop_mul26 x y z d) (prop_mul07 x y z d)) /\
  (exists d, ~ leI (prop_mul07 x y z d) (prop_mul26 x y z d)).
Proof.
  intros Hxy Hxz Hyz.
  destruct (best2_mono_red _ _ _ _ (fun d => prop_cdiv_best y x z d (not_eq_sym Hxy) Hyz Hxz)
              (fun d => prop_fdiv_best y x z d (not_eq_sym Hxy) Hyz Hxz)) as [_ Rh1].
  destruct (best2_mono_red _ _ _ _
              (fun d => prop_cdiv_best z x y d (not_eq_sym Hxz) (not_eq_sym Hyz) Hxy)
              (fun d => prop_fdiv_best z x y d (not_eq_sym Hxz) (not_eq_sym Hyz) Hxy)) as [_ Rh2].
  assert (Ry : reductive leI (mul26_y x y z)) by (apply cond_step_red; auto).
  assert (Rz : reductive leI (mul26_z x y z)) by (apply cond_step_red; auto).
  split.
  - (* pointwise comparison *)
    intros d. destruct (isbotI (prop_mul26 x y z d)) eqn:E26; [left; auto|].
    destruct (isbot (imeet (d x) (imul (d y) (d z)))) eqn:NX1.
    { exfalso. unfold prop_mul26 in E26. rewrite rfd_bot in E26 by exact NX1. discriminate. }
    rewrite mul26_eq in E26 |- * by exact NX1.
    remember (imeet (d x) (imul (d y) (d z))) as X1 eqn:HX1.
    remember (upd d x X1) as d1 eqn:Hd1.
    remember (mul26_y x y z d1) as d3 eqn:Hd3.
    assert (N3 : isbotI d3 = false) by (eapply leI_nb; [apply Rz|exact E26]).
    assert (N1 : isbotI d1 = false) by (apply (leI_nb d3 d1); [rewrite Hd3; apply Ry|exact N3]).
    assert (Nd : isbotI d = false).
    { eapply leI_nb; [|exact N1]. rewrite Hd1, HX1. apply leI_upd_meet. }
    assert (S5 : forall w v, mem v (mul26_z x y z d3 w) -> mem v (d3 w)).
    { intros w v Hv. apply (leI_sub (mul26_z x y z d3) d3); [apply Rz|exact E26|exact Hv]. }
    assert (S3 : forall w v, mem v (d3 w) -> mem v (d1 w)).
    { intros w v Hv. apply (leI_sub d3 d1); [rewrite Hd3; apply Ry|exact N3|exact Hv]. }
    assert (D1x : d1 x = X1) by (rewrite Hd1; apply upd_eq).
    assert (D1y : d1 y = d y) by (rewrite Hd1; apply upd_neq; congruence).
    assert (D1z : d1 z = d z) by (rewrite Hd1; apply upd_neq; congruence).
    remember (imeet (d y) (mulback X1 (d z))) as Y' eqn:HY'.
    assert (Iy : forall v, mem v (d3 y) -> mem v Y').
    { intros v Hv. rewrite HY'. apply mem_meet. split; [rewrite <- D1y; apply S3; auto|].
      apply mem_mulback; [auto|apply isbotI_comp; auto|].
      destruct (classic (mem 0 X1 /\ mem 0 (d z))) as [H0|H0]; [left; auto|right].
      assert (Hc : (notin 0 (d1 x) || notin 0 (d1 z)) = true).
      { rewrite D1x, D1z. apply orb_true_iff.
        destruct (classic (mem 0 X1)); [right|left]; apply notin_spec; tauto. }
      rewrite Hd3 in Hv, N3. unfold mul26_y, cond_step in Hv, N3. rewrite Hc in Hv, N3.
      rewrite <- D1x, <- D1z. apply (cdiv_fdiv_Mset y x z d1 v); auto. }
    assert (NY : isbot Y' = false).
    { destruct (isbot Y') eqn:E; auto. exfalso.
      assert (Hy3 : isbot (d3 y) = false) by (apply isbotI_comp; auto).
      apply isbot_false_iff in Hy3. destruct Hy3 as [v Hv]. apply Iy in Hv.
      rewrite isbot_true_iff in E. apply (E v Hv). }
    remember (imeet (d z) (mulback X1 Y')) as Z' eqn:HZ'.
    assert (Iz : forall v, mem v (mul26_z x y z d3 z) -> mem v Z').
    { intros v Hv. rewrite HZ'. apply mem_meet. split; [rewrite <- D1z; apply S3, S5; auto|].
      apply mem_mulback; auto.
      destruct (classic (mem 0 X1 /\ mem 0 Y')) as [H0|H0]; [left; auto|right].
      assert (Hc : (notin 0 (d3 x) || notin 0 (d3 y)) = true).
      { apply orb_true_iff. destruct (classic (mem 0 X1)) as [H1|H1]; [right|left]; apply notin_spec.
        - intros H2. apply H0. split; auto.
        - intros H2. apply H1. rewrite <- D1x. apply S3; auto. }
      assert (E5 := E26). unfold mul26_z, cond_step in Hv, E5. rewrite Hc in Hv, E5.
      apply (Mset_mono (d3 x) X1 (d3 y) Y').
      - intros; rewrite <- D1x; apply S3; auto.
      - intros; apply Iy; auto.
      - apply (cdiv_fdiv_Mset z x y d3 v); auto. }
    assert (NZ : isbot Z' = false).
    { destruct (isbot Z') eqn:E; auto. exfalso.
      assert (Hz5 : isbot (mul26_z x y z d3 z) = false) by (apply isbotI_comp; auto).
      apply isbot_false_iff in Hz5. destruct Hz5 as [v Hv]. apply Iz in Hv.
      rewrite isbot_true_iff in E. apply (E v Hv). }
    assert (P07 : prop_mul07 x y z d = upd (upd (upd d x X1) y Y') z Z').
    { unfold prop_mul07.
      apply prop3_eval; [congruence|congruence|congruence| |exact NX1| |exact NY| |exact NZ].
      - rewrite HX1. reflexivity.
      - cbv beta. rewrite upd_eq, upd_neq by congruence. rewrite HY'. reflexivity.
      - cbv beta. rewrite (upd_neq _ y x), upd_eq, upd_eq by congruence. rewrite HZ'. reflexivity. }
    apply leI_mem. right. intros w v Hv. rewrite P07.
    destruct (X_eq_dec w z) as [->|Hwz]; [rewrite upd_eq; apply Iz; auto|rewrite upd_neq by auto].
    destruct (X_eq_dec w y) as [->|Hwy]; [rewrite upd_eq; apply Iy, S5; auto|rewrite upd_neq by auto].
    destruct (X_eq_dec w x) as [->|Hwx];
      [rewrite upd_eq, <- D1x; apply S3, S5; auto|rewrite upd_neq by auto].
    rewrite <- (upd_neq d x w X1 Hwx), <- Hd1. apply S3, S5; auto.
  - (* the witness: x = [5,6], y = [2,2], z = [2,3] *)
    pose (d0 := fun w : X => if X_eq_dec w x then (Fin 5, Fin 6)
                             else if X_eq_dec w y then (Fin 2, Fin 2)
                             else if X_eq_dec w z then (Fin 2, Fin 3) else (Fin 0, Fin 0)).
    exists d0.
    assert (Ex : d0 x = (Fin 5, Fin 6)) by (unfold d0; destruct (X_eq_dec x x); congruence).
    assert (Ey : d0 y = (Fin 2, Fin 2)).
    { unfold d0. destruct (X_eq_dec y x); [congruence|]. destruct (X_eq_dec y y); congruence. }
    assert (Ez : d0 z = (Fin 2, Fin 3)).
    { unfold d0. destruct (X_eq_dec z x); [congruence|]. destruct (X_eq_dec z y); [congruence|].
      destruct (X_eq_dec z z); congruence. }
    assert (Nd0 : forall w, isbot (d0 w) = false).
    { intros w. unfold d0. destruct (X_eq_dec w x); [reflexivity|].
      destruct (X_eq_dec w y); [reflexivity|]. destruct (X_eq_dec w z); reflexivity. }
    assert (HX1 : imeet (d0 x) (imul (d0 y) (d0 z)) = (Fin 5, Fin 6))
      by (rewrite Ex, Ey, Ez; reflexivity).
    (* the 2007 propagator keeps [x = 5] *)
    assert (P07 : prop_mul07 x y z d0 =
                  upd (upd (upd d0 x (Fin 5, Fin 6)) y (Fin 2, Fin 2)) z (Fin 3, Fin 3)).
    { unfold prop_mul07.
      apply prop3_eval; [congruence|congruence|congruence|exact HX1|reflexivity| |reflexivity| |reflexivity].
      - cbv beta. rewrite upd_eq, upd_neq, Ey, Ez by congruence. reflexivity.
      - cbv beta. rewrite (upd_neq _ y x), upd_eq, upd_eq, Ez by congruence. reflexivity. }
    assert (N07 : isbotI (prop_mul07 x y z d0) = false).
    { apply isbotI_false. intros w. rewrite P07. unfold upd.
      destruct (X_eq_dec w z); [reflexivity|]. destruct (X_eq_dec w y); [reflexivity|].
      destruct (X_eq_dec w x); [reflexivity|]. apply Nd0. }
    assert (M07 : mem 5 (prop_mul07 x y z d0 x)).
    { rewrite P07, upd_neq, upd_neq, upd_eq by congruence. apply mem_fin. lia. }
    intros Hle. assert (N26 := leI_nb _ _ Hle N07).
    assert (M26 := leI_sub _ _ x 5 Hle N07 M07).
    rewrite mul26_eq in N26, M26 by (rewrite HX1; reflexivity). rewrite HX1 in N26, M26.
    remember (upd d0 x (Fin 5, Fin 6)) as d1 eqn:Hd1.
    assert (Hc : (notin 0 (d1 x) || notin 0 (d1 z)) = true) by (rewrite Hd1, upd_eq; reflexivity).
    assert (N3 : isbotI (mul26_y x y z d1) = false) by (eapply leI_nb; [apply Rz|exact N26]).
    assert (M3 : mem 5 (mul26_y x y z d1 x)) by (eapply leI_sub; [apply Rz|exact N26|exact M26]).
    unfold mul26_y, cond_step in N3, M3. rewrite Hc in N3, M3.
    (* completeness of the floor division step *)
    destruct (prop_fdiv_best y x z (prop_cdiv y x z d1) (not_eq_sym Hxy) Hyz Hxz) as [_ Cf].
    assert (Bc := prop_cdiv_best y x z d1 (not_eq_sym Hxy) Hyz Hxz).
    assert (Rc := is_best_reductive _ _ _ Bc). destruct Bc as [_ Cc].
    destruct (Cf N3 x 5 M3) as [[a [Ha [Hra Hax]]] _].
    unfold rel in Hra; cbn [cx cop cy cz rel_op] in Hra. destruct Hra as [Haz Eay].
    assert (Ha1 := leI_in_dom _ _ _ Rc Ha).
    assert (Hax' := Ha1 x). assert (Hay := Ha1 y). assert (Haz' := Ha1 z).
    rewrite Hd1, upd_eq, mem_fin in Hax'. rewrite Hd1, upd_neq, Ey, mem_fin in Hay by congruence.
    rewrite Hd1, upd_neq, Ez, mem_fin in Haz' by congruence.
    (* completeness of the ceiling division step: [z] must be [3] *)
    assert (Hc2 : isbotI (prop_cdiv y x z d1) = false) by (eapply in_dom_nb; eauto).
    destruct (Cc Hc2 z (a z) (Ha z)) as [[b [Hb [Hrb Hbz]]] _].
    unfold rel in Hrb; cbn [cx cop cy cz rel_op] in Hrb. destruct Hrb as [Hbz0 Eby].
    assert (Hbx := Hb x). assert (Hby := Hb y). assert (Hbz' := Hb z).
    rewrite Hd1, upd_eq, mem_fin in Hbx. rewrite Hd1, upd_neq, Ey, mem_fin in Hby by congruence.
    rewrite Hd1, upd_neq, Ez, mem_fin in Hbz' by congruence.
    assert (Hb3 : b z = 3).
    { assert (b z = 2 \/ b z = 3) as [E|E] by lia; auto.
      replace (b y) with 2 in Eby by lia. rewrite E in Eby.
      assert (b x = 5 \/ b x = 6) as [E'|E'] by lia; rewrite E' in Eby; discriminate. }
    replace (a z) with 3 in Eay by lia. replace (a x) with 5 in Eay by lia.
    replace (a y) with 2 in Eay by lia. discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(** * Appendix A: efficient truncated division (Figure 3) *)

(** ** Truncated division for a positive divisor *)

(** For [z >= 1], the numerators [y] such that [[y/z] = x] are exactly
    those with [tlo x z <= y <= thi x z]. *)
Definition tlo (x z : Z) : Z := if 0 <? x then x * z else (x - 1) * z + 1.
Definition thi (x z : Z) : Z := if x <? 0 then x * z else (x + 1) * z - 1.

Lemma trunc_nonneg (y z : Z) : 0 <= y -> 0 < z -> trunc_div y z = y / z.
Proof. intros. unfold trunc_div, floor_div. destruct (Z.leb_spec 0 (y * z)); [reflexivity|nia]. Qed.

Lemma trunc_nonpos (y z : Z) : y <= 0 -> 0 < z -> trunc_div y z = - ((- y) / z).
Proof.
  intros. unfold trunc_div, floor_div, ceil_div. destruct (Z.leb_spec 0 (y * z)); [|reflexivity].
  assert (y = 0) by nia. subst. reflexivity.
Qed.

Lemma tlo_le_thi (x z : Z) : 1 <= z -> tlo x z <= thi x z.
Proof. intros. unfold tlo, thi. destruct (Z.ltb_spec 0 x), (Z.ltb_spec x 0); nia. Qed.

Lemma thi_lt_tlo (x x' z : Z) : 1 <= z -> x < x' -> thi x z < tlo x' z.
Proof. intros. unfold tlo, thi. destruct (Z.ltb_spec 0 x'), (Z.ltb_spec x 0); nia. Qed.

Lemma tlo_mono (x x' z : Z) : 1 <= z -> x <= x' -> tlo x z <= tlo x' z.
Proof.
  intros Hz H. destruct (Z.eq_dec x x') as [->|Hne]; [lia|].
  pose proof (tlo_le_thi x z Hz). pose proof (thi_lt_tlo x x' z Hz ltac:(lia)). lia.
Qed.

Lemma thi_mono (x x' z : Z) : 1 <= z -> x <= x' -> thi x z <= thi x' z.
Proof.
  intros Hz H. destruct (Z.eq_dec x x') as [->|Hne]; [lia|].
  pose proof (tlo_le_thi x' z Hz). pose proof (thi_lt_tlo x x' z Hz ltac:(lia)). lia.
Qed.

Lemma trunc_spec (y z : Z) : 1 <= z -> tlo (trunc_div y z) z <= y <= thi (trunc_div y z) z.
Proof.
  intros Hz. destruct (Z_le_gt_dec 0 y) as [Hy|Hy].
  - rewrite trunc_nonneg by lia. destruct (floor_spec y z) as [F1 F2]; [lia|].
    pose proof (div_nonneg_bound y z Hy ltac:(lia)).
    generalize dependent (y / z). intros q F1 F2 Hq.
    unfold tlo, thi. destruct (Z.ltb_spec 0 q), (Z.ltb_spec q 0); nia.
  - rewrite trunc_nonpos by lia. destruct (floor_spec (- y) z) as [F1 F2]; [lia|].
    pose proof (div_nonneg_bound (- y) z ltac:(lia) ltac:(lia)).
    generalize dependent (- y / z). intros q F1 F2 Hq.
    unfold tlo, thi. destruct (Z.ltb_spec 0 (- q)), (Z.ltb_spec (- q) 0); nia.
Qed.

Lemma trunc_eq (x y z : Z) : 1 <= z -> tlo x z <= y -> y <= thi x z -> trunc_div y z = x.
Proof.
  intros Hz H1 H2. destruct (trunc_spec y z Hz) as [S1 S2].
  destruct (Z.lt_trichotomy (trunc_div y z) x) as [Hlt|[Heq|Hgt]]; auto.
  - pose proof (thi_lt_tlo _ _ z Hz Hlt). lia.
  - pose proof (thi_lt_tlo _ _ z Hz Hgt). lia.
Qed.

Lemma tlo_le_trunc (x y z : Z) : 1 <= z -> tlo x z <= y -> x <= trunc_div y z.
Proof.
  intros Hz H. destruct (trunc_spec y z Hz) as [S1 S2].
  destruct (Z_le_gt_dec x (trunc_div y z)) as [Hle|Hgt]; auto.
  pose proof (thi_lt_tlo (trunc_div y z) x z Hz ltac:(lia)). lia.
Qed.

Lemma trunc_le_thi (x y z : Z) : 1 <= z -> y <= thi x z -> trunc_div y z <= x.
Proof.
  intros Hz H. destruct (trunc_spec y z Hz) as [S1 S2].
  destruct (Z_le_gt_dec (trunc_div y z) x) as [Hle|Hgt]; auto.
  pose proof (thi_lt_tlo x (trunc_div y z) z Hz ltac:(lia)). lia.
Qed.

Lemma trunc_mono_num (y y' z : Z) : 1 <= z -> y <= y' -> trunc_div y z <= trunc_div y' z.
Proof. intros Hz H. apply tlo_le_trunc; auto. destruct (trunc_spec y z Hz). lia. Qed.

Lemma trunc_small (y z : Z) : 1 <= z -> Z.abs y < z -> trunc_div y z = 0.
Proof. intros Hz H. apply trunc_eq; unfold tlo, thi; destruct (Z.ltb_spec 0 0); lia. Qed.

Lemma trunc_nonneg_bound (a k : Z) : 0 <= a -> 1 <= k -> 0 <= trunc_div a k.
Proof. intros. rewrite trunc_nonneg by lia. apply div_nonneg_bound; lia. Qed.

Lemma trunc_nonpos_bound (a k : Z) : a <= 0 -> 1 <= k -> trunc_div a k <= 0.
Proof.
  intros. rewrite trunc_nonpos by lia. pose proof (div_nonneg_bound (- a) k ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma trunc_den_nonneg (a b c : Z) : 0 <= a -> 1 <= b <= c -> trunc_div a c <= trunc_div a b.
Proof. intros. rewrite !trunc_nonneg by lia. apply div_den_nonneg; lia. Qed.

Lemma trunc_den_nonpos (a b c : Z) : a <= 0 -> 1 <= b <= c -> trunc_div a b <= trunc_div a c.
Proof.
  intros. rewrite !trunc_nonpos by lia.
  pose proof (div_den_nonneg (- a) b c ltac:(lia) ltac:(lia)). lia.
Qed.

(** ** Truncated division over [Z^oo] (positive divisors) *)

(** [[x/y]] (Figure 3). *)
Definition ztrunc (a b : zinf) : zinf :=
  match a, b with
  | Fin x, Fin y => Fin (trunc_div x y)
  | _, PInf => Fin 0
  | _, NInf => Fin 0
  | _, Fin y => if 0 <? y then a else zneg a
  end.

Lemma ztrunc_mono_num (a a' q : zinf) : zle (Fin 1) q -> zle a a' -> zle (ztrunc a q) (ztrunc a' q).
Proof. intros. unfold ztrunc. zcr. all: apply trunc_mono_num; lia. Qed.

Lemma ztrunc_den_nonneg (p q q' : zinf) :
  zle (Fin 0) p -> zle (Fin 1) q -> zle q q' -> zle (ztrunc p q') (ztrunc p q).
Proof.
  intros. unfold ztrunc. zcr.
  all: first [apply trunc_den_nonneg; lia | apply trunc_nonneg_bound; lia].
Qed.

Lemma ztrunc_den_nonpos (p q q' : zinf) :
  zle p (Fin 0) -> zle (Fin 1) q -> zle q q' -> zle (ztrunc p q) (ztrunc p q').
Proof.
  intros. unfold ztrunc. zcr.
  all: first [apply trunc_den_nonpos; lia | apply trunc_nonpos_bound; lia].
Qed.

Lemma ztrunc_between_den (p lo hi t : zinf) :
  zle (Fin 1) lo -> zle lo t -> zle t hi ->
  (zle (ztrunc p lo) (ztrunc p t) \/ zle (ztrunc p hi) (ztrunc p t)) /\
  (zle (ztrunc p t) (ztrunc p lo) \/ zle (ztrunc p t) (ztrunc p hi)).
Proof.
  intros H1 H2 H3. assert (H1t : zle (Fin 1) t) by (eapply zle_trans; eauto).
  destruct (zle_total (Fin 0) p) as [Hp|Hp].
  - split; [right|left]; apply ztrunc_den_nonneg; auto.
  - split; [left|right]; apply ztrunc_den_nonpos; auto.
Qed.

Lemma ztrunc_corner_lo (i j : itv) (p q : zinf) (v : Z) :
  approx i p -> approx j q -> (forall z, mem z j -> 1 <= z) -> zle (Fin 1) q ->
  zle (ztrunc p q) (Fin v) -> exists y z, mem y i /\ mem z j /\ trunc_div y z <= v.
Proof.
  intros Hp Hq Hpos Hq1 H.
  assert (Big : forall y, (forall N, exists z, mem z j /\ N <= z) -> 0 <= v -> mem y i ->
            exists y z, mem y i /\ mem z j /\ trunc_div y z <= v).
  { intros y Hj Hv Hy. destruct (Hj (Z.abs y + 1)) as [z [Hz Hz']]. pose proof (Hpos z Hz).
    exists y, z. split; [auto|split; [auto|]]. rewrite trunc_small; lia. }
  destruct p as [a| |], q as [k| |]; simpl in Hp, Hq; zs; try tauto; zatoms; zs; try tauto;
    try (exfalso; lia).
  all: first
    [ solve [exists a, k; auto]
    | solve [apply (Big a); auto]
    | solve [destruct (Hp 0) as [y [Hy _]]; apply (Big y); auto]
    | destruct (Hp (Z.min 0 (v * k))) as [y [Hy Hy']]; exists y, k;
      split; [auto|split; [auto|]]; apply trunc_le_thi; [lia|];
      unfold thi; destruct (Z.ltb_spec v 0); nia ].
Qed.

Lemma ztrunc_corner_hi (i j : itv) (p q : zinf) (v : Z) :
  approx i p -> approx j q -> (forall z, mem z j -> 1 <= z) -> zle (Fin 1) q ->
  zle (Fin v) (ztrunc p q) -> exists y z, mem y i /\ mem z j /\ v <= trunc_div y z.
Proof.
  intros Hp Hq Hpos Hq1 H.
  assert (Big : forall y, (forall N, exists z, mem z j /\ N <= z) -> v <= 0 -> mem y i ->
            exists y z, mem y i /\ mem z j /\ v <= trunc_div y z).
  { intros y Hj Hv Hy. destruct (Hj (Z.abs y + 1)) as [z [Hz Hz']]. pose proof (Hpos z Hz).
    exists y, z. split; [auto|split; [auto|]]. rewrite trunc_small; lia. }
  destruct p as [a| |], q as [k| |]; simpl in Hp, Hq; zs; try tauto; zatoms; zs; try tauto;
    try (exfalso; lia).
  all: first
    [ solve [exists a, k; auto]
    | solve [apply (Big a); auto]
    | solve [destruct (Hp 0) as [y [Hy _]]; apply (Big y); auto]
    | destruct (Hp (Z.max 0 (v * k))) as [y [Hy Hy']]; exists y, k;
      split; [auto|split; [auto|]]; apply tlo_le_trunc; [lia|];
      unfold tlo; destruct (Z.ltb_spec 0 v); nia ].
Qed.

(** Soundness of the corners of a truncated division (positive divisor). *)
Lemma ztrunc_corners_sound (i j : itv) (y z : Z) :
  mem y i -> mem z j -> zle (Fin 1) (fst j) ->
  (zle (ztrunc (fst i) (fst j)) (Fin (trunc_div y z)) \/
   zle (ztrunc (fst i) (snd j)) (Fin (trunc_div y z))) /\
  (zle (Fin (trunc_div y z)) (ztrunc (snd i) (fst j)) \/
   zle (Fin (trunc_div y z)) (ztrunc (snd i) (snd j))).
Proof.
  intros [Hy1 Hy2] [Hz1 Hz2] H1. change (Fin (trunc_div y z)) with (ztrunc (Fin y) (Fin z)).
  assert (Hz : zle (Fin 1) (Fin z)) by (eapply zle_trans; eauto).
  pose proof (ztrunc_mono_num _ _ _ Hz Hy1) as M1.
  pose proof (ztrunc_mono_num _ _ _ Hz Hy2) as M2.
  destruct (ztrunc_between_den (fst i) _ _ _ H1 Hz1 Hz2) as [L _].
  destruct (ztrunc_between_den (snd i) _ _ _ H1 Hz1 Hz2) as [_ U].
  split.
  - destruct L as [L|L]; [left|right]; eapply zle_trans; eauto.
  - destruct U as [U|U]; [left|right]; eapply zle_trans; eauto.
Qed.

(** ** Interval functions for truncated division (Figure 3) *)

(** [tdiv+([yl,yu],[zl,zu])] (precondition: [zl <> 0 /\ zu <> 0]). *)
Definition tdivp (Y0 Z0 : itv) : itv :=
  (zmin4 (ztrunc (fst Y0) (fst Z0)) (ztrunc (fst Y0) (snd Z0))
         (ztrunc (snd Y0) (fst Z0)) (ztrunc (snd Y0) (snd Z0)),
   zmax4 (ztrunc (fst Y0) (fst Z0)) (ztrunc (fst Y0) (snd Z0))
         (ztrunc (snd Y0) (fst Z0)) (ztrunc (snd Y0) (snd Z0))).

(** [tnum+([xl,xu],[zl,zu])]. *)
Definition tnum (X0 Z0 : itv) : itv :=
  (if zltb (Fin 0) (fst X0) then zmin (zmul (fst X0) (fst Z0)) (zmul (fst X0) (snd Z0))
   else zmin (zsub (zmul (fst X0) (fst Z0)) (zsub (fst Z0) (Fin 1)))
             (zsub (zmul (fst X0) (snd Z0)) (zsub (snd Z0) (Fin 1))),
   if zltb (snd X0) (Fin 0) then zmax (zmul (snd X0) (fst Z0)) (zmul (snd X0) (snd Z0))
   else zmax (zadd (zmul (snd X0) (fst Z0)) (zsub (fst Z0) (Fin 1)))
             (zadd (zmul (snd X0) (snd Z0)) (zsub (snd Z0) (Fin 1)))).

(** [tden+([xl,xu],[yl,yu])]. *)
Definition tden (X0 Y0 : itv) : itv :=
  let xl := fst X0 in let xu := snd X0 in let yl := fst Y0 in let yu := snd Y0 in
  let k := fun z : itv =>
    if zltb (Fin (-1)) xu then rf z (zadd (zfloor yl (zadd xu (Fin 1))) (Fin 1), PInf) (fun z => z)
    else rf z (NInf, zfloor yl xu) (fun z => z) in
  let z := (Fin 1, PInf) in
  if zltb (Fin 0) xl then rf z (NInf, zfloor yu xl) k
  else rf z (zadd (zfloor yu (zsub xl (Fin 1))) (Fin 1), PInf) k.

Lemma tdivp_sound (Y0 Z0 : itv) (y z : Z) :
  mem y Y0 -> mem z Z0 -> zle (Fin 1) (fst Z0) -> mem (trunc_div y z) (tdivp Y0 Z0).
Proof.
  intros Hy Hz H1. destruct (ztrunc_corners_sound Y0 Z0 y z Hy Hz H1) as [L U].
  unfold tdivp, mem; cbn [fst snd]. rewrite zmin4_le_iff, zle_max4_iff. tauto.
Qed.

Lemma tdivp_lo (Y0 Z0 : itv) (v : Z) :
  isbot Y0 = false -> isbot Z0 = false -> zle (Fin 1) (fst Z0) ->
  zle (fst (tdivp Y0 Z0)) (Fin v) -> exists y z, mem y Y0 /\ mem z Z0 /\ trunc_div y z <= v.
Proof.
  intros HY HZ H1 H. unfold tdivp in H; cbn [fst] in H. rewrite zmin4_le_iff in H.
  assert (Hpos : forall z, mem z Z0 -> 1 <= z) by (intros; eapply pos_mem; eauto).
  pose proof (pos_snd _ HZ H1).
  pose proof (approx_fst Y0 HY). pose proof (approx_snd Y0 HY).
  pose proof (approx_fst Z0 HZ). pose proof (approx_snd Z0 HZ).
  destruct H as [H|[H|[H|H]]].
  - apply (ztrunc_corner_lo Y0 Z0 (fst Y0) (fst Z0) v); auto.
  - apply (ztrunc_corner_lo Y0 Z0 (fst Y0) (snd Z0) v); auto.
  - apply (ztrunc_corner_lo Y0 Z0 (snd Y0) (fst Z0) v); auto.
  - apply (ztrunc_corner_lo Y0 Z0 (snd Y0) (snd Z0) v); auto.
Qed.

Lemma tdivp_hi (Y0 Z0 : itv) (v : Z) :
  isbot Y0 = false -> isbot Z0 = false -> zle (Fin 1) (fst Z0) ->
  zle (Fin v) (snd (tdivp Y0 Z0)) -> exists y z, mem y Y0 /\ mem z Z0 /\ v <= trunc_div y z.
Proof.
  intros HY HZ H1 H. unfold tdivp in H; cbn [snd] in H. rewrite zle_max4_iff in H.
  assert (Hpos : forall z, mem z Z0 -> 1 <= z) by (intros; eapply pos_mem; eauto).
  pose proof (pos_snd _ HZ H1).
  pose proof (approx_fst Y0 HY). pose proof (approx_snd Y0 HY).
  pose proof (approx_fst Z0 HZ). pose proof (approx_snd Z0 HZ).
  destruct H as [H|[H|[H|H]]].
  - apply (ztrunc_corner_hi Y0 Z0 (fst Y0) (fst Z0) v); auto.
  - apply (ztrunc_corner_hi Y0 Z0 (fst Y0) (snd Z0) v); auto.
  - apply (ztrunc_corner_hi Y0 Z0 (snd Y0) (fst Z0) v); auto.
  - apply (ztrunc_corner_hi Y0 Z0 (snd Y0) (snd Z0) v); auto.
Qed.

Lemma pos_of_zltb (X0 : itv) (x : Z) : zltb (Fin 0) (fst X0) = true -> mem x X0 -> 0 < x.
Proof. intros H [H1 _]. apply zltb_spec in H. destruct (fst X0) as [a| |]; zs; try tauto; lia. Qed.

Lemma neg_of_zltb (X0 : itv) (x : Z) : zltb (snd X0) (Fin 0) = true -> mem x X0 -> x < 0.
Proof. intros H [_ H1]. apply zltb_spec in H. destruct (snd X0) as [a| |]; zs; try tauto; lia. Qed.

Lemma tnum_sound (X0 Z0 : itv) (x y z : Z) :
  mem x X0 -> mem z Z0 -> zle (Fin 1) (fst Z0) -> tlo x z <= y -> y <= thi x z ->
  mem y (tnum X0 Z0).
Proof.
  destruct X0 as [xl xu], Z0 as [zl zu]. unfold mem, tnum; cbn [fst snd].
  intros [Hx1 Hx2] [Hz1 Hz2] H1 Hlo Hhi.
  assert (Hz : 1 <= z) by (pose proof (zle_trans _ _ _ H1 Hz1); zs; lia).
  unfold tlo, thi in Hlo, Hhi. split.
  - destruct (zltb (Fin 0) xl) eqn:E; cbv beta iota; rewrite zmin_le_iff; [left|right].
    + destruct xl as [a| |], zl as [c| |];
        unfold zmul, is_zero, sgne, zneg_sign, zltb in *; zs; zatoms; zs;
        try tauto; try discriminate; nia.
    + destruct xl as [a| |], zu as [b| |];
        unfold zmul, zsub, zneg, is_zero, sgne, zneg_sign, zltb in *; zs; zatoms; zs;
        try tauto; try discriminate; nia.
  - destruct (zltb xu (Fin 0)) eqn:E; cbv beta iota; rewrite zle_max_iff; [left|right].
    + destruct xu as [a| |], zl as [c| |];
        unfold zmul, is_zero, sgne, zneg_sign, zltb in *; zs; zatoms; zs;
        try tauto; try discriminate; nia.
    + destruct xu as [a| |], zu as [b| |];
        unfold zmul, zadd, zsub, zneg, is_zero, sgne, zneg_sign, zltb in *; zs; zatoms; zs;
        try tauto; try discriminate; nia.
Qed.

Lemma tnum_lo (X0 Z0 : itv) (v : Z) :
  isbot X0 = false -> isbot Z0 = false -> zle (Fin 1) (fst Z0) ->
  zle (fst (tnum X0 Z0)) (Fin v) -> exists x z, mem x X0 /\ mem z Z0 /\ tlo x z <= v.
Proof.
  intros HX HZ H1 H. unfold tnum in H; cbn [fst] in H.
  assert (Hpos : forall z, mem z Z0 -> 1 <= z) by (intros; eapply pos_mem; eauto).
  pose proof (approx_fst X0 HX) as AX. pose proof (approx_fst Z0 HZ) as AZ1.
  pose proof (approx_snd Z0 HZ) as AZ2. pose proof (isbot_fst X0 HX) as NX.
  pose proof (isbot_fst Z0 HZ) as NZ1. pose proof (isbot_snd Z0 HZ) as NZ2.
  destruct (zltb (Fin 0) (fst X0)) eqn:E; cbv beta iota in H; rewrite zmin_le_iff in H.
  - assert (Hc : exists x z, mem x X0 /\ mem z Z0 /\ x * z <= v).
    { destruct H as [H|H]; [apply (zmul_corner_lo X0 Z0 (fst X0) (fst Z0) v)
                           |apply (zmul_corner_lo X0 Z0 (fst X0) (snd Z0) v)]; auto. }
    destruct Hc as [x [z [Hx [Hz Hxz]]]]. exists x, z. split; [auto|split; [auto|]].
    pose proof (pos_of_zltb X0 x E Hx). unfold tlo. destruct (Z.ltb_spec 0 x); lia.
  - apply zltb_false in E.
    destruct (fst X0) as [a| |] eqn:Ea; [|congruence|]; simpl in AX.
    + destruct H as [H|H].
      * destruct (fst Z0) as [c| |] eqn:Ec; [|congruence|zs; tauto]. simpl in AZ1. zs.
        exists a, c. split; [auto|split; [auto|]]. unfold tlo. destruct (Z.ltb_spec 0 a); nia.
      * destruct (snd Z0) as [b| |] eqn:Eb; [| |congruence]; simpl in AZ2.
        -- pose proof (Hpos b AZ2). zs. exists a, b. split; [auto|split; [auto|]].
           unfold tlo. destruct (Z.ltb_spec 0 a); nia.
        -- zs. destruct (AZ2 (Z.max 1 (1 - v))) as [z [Hz Hz']]. exists a, z.
           split; [auto|split; [auto|]]. unfold tlo. destruct (Z.ltb_spec 0 a); nia.
    + destruct (AX (Z.min 0 (v - 1))) as [x [Hx Hx']]. pose proof (pick_mem Z0 HZ) as Hp.
      pose proof (Hpos _ Hp). exists x, (pick Z0). split; [auto|split; [auto|]].
      unfold tlo. destruct (Z.ltb_spec 0 x); nia.
Qed.

Lemma tnum_hi (X0 Z0 : itv) (v : Z) :
  isbot X0 = false -> isbot Z0 = false -> zle (Fin 1) (fst Z0) ->
  zle (Fin v) (snd (tnum X0 Z0)) -> exists x z, mem x X0 /\ mem z Z0 /\ v <= thi x z.
Proof.
  intros HX HZ H1 H. unfold tnum in H; cbn [snd] in H.
  assert (Hpos : forall z, mem z Z0 -> 1 <= z) by (intros; eapply pos_mem; eauto).
  pose proof (approx_snd X0 HX) as AX. pose proof (approx_fst Z0 HZ) as AZ1.
  pose proof (approx_snd Z0 HZ) as AZ2. pose proof (isbot_snd X0 HX) as NX.
  pose proof (isbot_fst Z0 HZ) as NZ1. pose proof (isbot_snd Z0 HZ) as NZ2.
  destruct (zltb (snd X0) (Fin 0)) eqn:E; cbv beta iota in H; rewrite zle_max_iff in H.
  - assert (Hc : exists x z, mem x X0 /\ mem z Z0 /\ v <= x * z).
    { destruct H as [H|H]; [apply (zmul_corner_hi X0 Z0 (snd X0) (fst Z0) v)
                           |apply (zmul_corner_hi X0 Z0 (snd X0) (snd Z0) v)]; auto. }
    destruct Hc as [x [z [Hx [Hz Hxz]]]]. exists x, z. split; [auto|split; [auto|]].
    pose proof (neg_of_zltb X0 x E Hx). unfold thi. destruct (Z.ltb_spec x 0); lia.
  - apply zltb_false in E.
    destruct (snd X0) as [a| |] eqn:Ea; [| |congruence]; simpl in AX.
    + destruct H as [H|H].
      * destruct (fst Z0) as [c| |] eqn:Ec; [|congruence|zs; tauto]. simpl in AZ1. zs.
        exists a, c. split; [auto|split; [auto|]]. unfold thi. destruct (Z.ltb_spec a 0); nia.
      * destruct (snd Z0) as [b| |] eqn:Eb; [| |congruence]; simpl in AZ2.
        -- pose proof (Hpos b AZ2). zs. exists a, b. split; [auto|split; [auto|]].
           unfold thi. destruct (Z.ltb_spec a 0); nia.
        -- zs. destruct (AZ2 (Z.max 1 (v + 1))) as [z [Hz Hz']]. exists a, z.
           split; [auto|split; [auto|]]. unfold thi. destruct (Z.ltb_spec a 0); nia.
    + destruct (AX (Z.max 0 v)) as [x [Hx Hx']]. pose proof (pick_mem Z0 HZ) as Hp.
      pose proof (Hpos _ Hp). exists x, (pick Z0). split; [auto|split; [auto|]].
      unfold thi. destruct (Z.ltb_spec x 0); nia.
Qed.

Definition tden_P1 (X0 Y : itv) (v : Z) : Prop :=
  if zltb (Fin 0) (fst X0) then zle (Fin v) (zfloor (snd Y) (fst X0))
  else zle (zadd (zfloor (snd Y) (zsub (fst X0) (Fin 1))) (Fin 1)) (Fin v).

Definition tden_P2 (X0 Y : itv) (v : Z) : Prop :=
  if zltb (Fin (-1)) (snd X0) then zle (zadd (zfloor (fst Y) (zadd (snd X0) (Fin 1))) (Fin 1)) (Fin v)
  else zle (Fin v) (zfloor (fst Y) (snd X0)).

Lemma mem_tden (X0 Y : itv) (v : Z) :
  mem v (tden X0 Y) <-> 1 <= v /\ tden_P1 X0 Y v /\ tden_P2 X0 Y v.
Proof.
  set (k := fun z : itv =>
    if zltb (Fin (-1)) (snd X0) then
      rf z (zadd (zfloor (fst Y) (zadd (snd X0) (Fin 1))) (Fin 1), PInf) (fun z => z)
    else rf z (NInf, zfloor (fst Y) (snd X0)) (fun z => z)).
  assert (Hk : forall z w, mem w (k z) <-> mem w z /\ tden_P2 X0 Y w).
  { intros z w. unfold k, tden_P2. pose proof (zle_pinf (Fin w)). pose proof (zle_ninf (Fin w)).
    destruct (zltb (Fin (-1)) (snd X0)); rewrite rf_id, mem_meet; unfold mem at 2; cbn [fst snd];
      tauto. }
  assert (Hkr : forall b w, mem w (k b) -> mem w b) by (intros b w H; apply Hk in H; tauto).
  unfold tden, tden_P1. fold k.
  destruct (zltb (Fin 0) (fst X0)); rewrite mem_rf, Hk, mem_meet; auto; unfold mem; simpl; zs;
    tauto.
Qed.

Lemma floor_neg_iff (a b v : Z) : a < 0 -> (v <= b / a <-> b <= a * v).
Proof. intros H. rewrite <- (Z.div_opp_opp b a) by lia. rewrite floor_pos_iff by lia. nia. Qed.

Lemma floor_neg_lt_iff (a b v : Z) : a < 0 -> (b / a + 1 <= v <-> a * v < b).
Proof. intros H. rewrite <- (Z.div_opp_opp b a) by lia. rewrite floor_pos_lt_iff by lia. nia. Qed.

Lemma tden_P1_iff (X0 Y : itv) (v : Z) :
  isbot X0 = false -> isbot Y = false -> 1 <= v ->
  (tden_P1 X0 Y v <-> exists x y, mem x X0 /\ mem y Y /\ tlo x v <= y).
Proof.
  intros HX HY Hv. unfold tden_P1.
  pose proof (approx_fst X0 HX) as AX. pose proof (approx_snd Y HY) as AY.
  pose proof (isbot_fst X0 HX) as NX. pose proof (isbot_snd Y HY) as NY.
  assert (MX : forall x, mem x X0 -> zle (fst X0) (Fin x)) by (intros x [H _]; exact H).
  assert (MY : forall y, mem y Y -> zle (Fin y) (snd Y)) by (intros y [_ H]; exact H).
  destruct (fst X0) as [a| |] eqn:Ea; [|congruence|];
    destruct (snd Y) as [b| |] eqn:Eb; try congruence; simpl in AX, AY;
    unfold zfloor, zsub, zadd, zneg, zltb; simpl.
  - (* [xl = a], [yu = b] *)
    destruct (Z.leb_spec a 0); simpl; zs.
    + rewrite floor_neg_lt_iff by lia. split.
      * intros Hc. exists a, b. split; [auto|split; [auto|]].
        unfold tlo. destruct (Z.ltb_spec 0 a); nia.
      * intros [x [y [Hx [Hy Hxy]]]]. pose proof (MX x Hx). pose proof (MY y Hy). zs.
        unfold tlo in Hxy. destruct (Z.ltb_spec 0 x); nia.
    + rewrite floor_pos_iff by lia. split.
      * intros Hc. exists a, b. split; [auto|split; [auto|]].
        unfold tlo. destruct (Z.ltb_spec 0 a); nia.
      * intros [x [y [Hx [Hy Hxy]]]]. pose proof (MX x Hx). pose proof (MY y Hy). zs.
        unfold tlo in Hxy. destruct (Z.ltb_spec 0 x); nia.
  - (* [xl = a], [yu = +oo] *)
    split; intros _.
    + destruct (AY (tlo a v)) as [y [Hy Hy']]. exists a, y. auto.
    + destruct (Z.leb_spec a 0); simpl; zatoms; zs; auto; lia.
  - (* [xl = -oo], [yu = b] *)
    split; intros _.
    + destruct (AX (Z.min 0 (b - 1))) as [x [Hx Hx']]. exists x, b. split; [auto|split; [auto|]].
      unfold tlo. destruct (Z.ltb_spec 0 x); nia.
    + zatoms; zs; lia.
  - (* [xl = -oo], [yu = +oo] *)
    split; intros _.
    + destruct (AY 0) as [y [Hy _]]. destruct (AX (Z.min 0 (y - 1))) as [x [Hx Hx']].
      exists x, y. split; [auto|split; [auto|]]. unfold tlo. destruct (Z.ltb_spec 0 x); nia.
    + zs; lia.
Qed.

Lemma tden_P2_iff (X0 Y : itv) (v : Z) :
  isbot X0 = false -> isbot Y = false -> 1 <= v ->
  (tden_P2 X0 Y v <-> exists x y, mem x X0 /\ mem y Y /\ y <= thi x v).
Proof.
  intros HX HY Hv. unfold tden_P2.
  pose proof (approx_snd X0 HX) as AX. pose proof (approx_fst Y HY) as AY.
  pose proof (isbot_snd X0 HX) as NX. pose proof (isbot_fst Y HY) as NY.
  assert (MX : forall x, mem x X0 -> zle (Fin x) (snd X0)) by (intros x [_ H]; exact H).
  assert (MY : forall y, mem y Y -> zle (fst Y) (Fin y)) by (intros y [H _]; exact H).
  destruct (snd X0) as [a| |] eqn:Ea; [| |congruence];
    destruct (fst Y) as [b| |] eqn:Eb; try congruence; simpl in AX, AY;
    unfold zfloor, zsub, zadd, zneg, zltb; simpl.
  - (* [xu = a], [yl = b] *)
    destruct (Z.leb_spec a (-1)); simpl; zs.
    + rewrite floor_neg_iff by lia. split.
      * intros Hc. exists a, b. split; [auto|split; [auto|]].
        unfold thi. destruct (Z.ltb_spec a 0); nia.
      * intros [x [y [Hx [Hy Hxy]]]]. pose proof (MX x Hx). pose proof (MY y Hy). zs.
        unfold thi in Hxy. destruct (Z.ltb_spec x 0); nia.
    + rewrite floor_pos_lt_iff by lia. split.
      * intros Hc. exists a, b. split; [auto|split; [auto|]].
        unfold thi. destruct (Z.ltb_spec a 0); nia.
      * intros [x [y [Hx [Hy Hxy]]]]. pose proof (MX x Hx). pose proof (MY y Hy). zs.
        unfold thi in Hxy. destruct (Z.ltb_spec x 0); nia.
  - (* [xu = a], [yl = -oo] *)
    split; intros _.
    + destruct (AY (thi a v)) as [y [Hy Hy']]. exists a, y. auto.
    + destruct (Z.leb_spec a (-1)); simpl; zatoms; zs; auto; lia.
  - (* [xu = +oo], [yl = b] *)
    split; intros _.
    + destruct (AX (Z.max 0 b)) as [x [Hx Hx']]. exists x, b. split; [auto|split; [auto|]].
      unfold thi. destruct (Z.ltb_spec x 0); nia.
    + zatoms; zs; lia.
  - (* [xu = +oo], [yl = -oo] *)
    split; intros _.
    + destruct (AX 0) as [x [Hx Hx']]. destruct (AY (thi x v)) as [y [Hy Hy']].
      exists x, y. auto.
    + zs; lia.
Qed.

(** Semantic characterization of [tden+]: [z] is kept iff [z >= 1] and
    both "half-constraints" [tlo x z <= y] and [y <= thi x z] are
    satisfiable. *)
Lemma mem_tden_iff (X0 Y : itv) (v : Z) :
  isbot X0 = false -> isbot Y = false ->
  (mem v (tden X0 Y) <-> 1 <= v /\ (exists x y, mem x X0 /\ mem y Y /\ tlo x v <= y) /\
                         (exists x y, mem x X0 /\ mem y Y /\ y <= thi x v)).
Proof.
  intros HX HY. rewrite mem_tden. split.
  - intros [H1 [H2 H3]]. rewrite tden_P1_iff, tden_P2_iff in *; auto.
  - intros [H1 [H2 H3]]. rewrite tden_P1_iff, tden_P2_iff; auto.
Qed.

(** The two half-constraints can be satisfied simultaneously. *)
Lemma tden_exact (X0 Y : itv) (v : Z) : 1 <= v ->
  (exists x y, mem x X0 /\ mem y Y /\ tlo x v <= y) ->
  (exists x y, mem x X0 /\ mem y Y /\ y <= thi x v) ->
  exists x y, mem x X0 /\ mem y Y /\ tlo x v <= y /\ y <= thi x v.
Proof.
  intros Hv [x1 [y1 [Hx1 [Hy1 H1]]]] [x2 [y2 [Hx2 [Hy2 H2]]]].
  destruct (trunc_spec y1 v Hv) as [S1 S2].
  assert (Hq : x1 <= trunc_div y1 v) by (apply tlo_le_trunc; auto).
  destruct (Z_le_gt_dec (trunc_div y1 v) x2) as [Hle|Hgt].
  - exists (trunc_div y1 v), y1. split; [apply (mem_conv x1 x2); auto|]. split; [auto|lia].
  - assert (Hm : mem (Z.max x1 x2) X0)
      by (destruct (Z.le_ge_cases x1 x2); [rewrite Z.max_r|rewrite Z.max_l]; auto).
    pose proof (tlo_mono (Z.max x1 x2) (trunc_div y1 v) v Hv ltac:(lia)).
    pose proof (thi_mono x2 (Z.max x1 x2) v Hv ltac:(lia)).
    pose proof (thi_lt_tlo x2 (trunc_div y1 v) v Hv ltac:(lia)).
    pose proof (tlo_le_thi (Z.max x1 x2) v Hv).
    exists (Z.max x1 x2), (Z.max y2 (tlo (Z.max x1 x2) v)). split; [auto|split].
    + apply (mem_conv y2 y1); auto; lia.
    + lia.
Qed.

Lemma tden_fst (X0 Y : itv) : zle (Fin 1) (fst (tden X0 Y)).
Proof.
  assert (Hrf : forall z e k, zle (Fin 1) (fst z) ->
            (forall w, zle (Fin 1) (fst w) -> zle (Fin 1) (fst (k w))) ->
            zle (Fin 1) (fst (rf z e k))).
  { intros z e k Hz Hk. unfold rf. destruct (isbot (imeet z e)).
    - unfold imeet, curlywedge; simpl. apply zle_max_iff; auto.
    - apply Hk. unfold imeet, curlywedge; simpl. apply zle_max_iff; auto. }
  assert (Hk : forall z : itv, zle (Fin 1) (fst z) -> zle (Fin 1) (fst
    (if zltb (Fin (-1)) (snd X0) then
       rf z (zadd (zfloor (fst Y) (zadd (snd X0) (Fin 1))) (Fin 1), PInf) (fun z => z)
     else rf z (NInf, zfloor (fst Y) (snd X0)) (fun z => z)))).
  { intros z Hz. destruct (zltb _ _); apply Hrf; auto. }
  unfold tden.
  destruct (zltb (Fin 0) (fst X0)); apply Hrf; try exact Hk; zs; lia.
Qed.

(** Solutions of [x = tdiv+(y, z)] within intervals [X0], [Y0], [Z0]. *)
Definition tsol (X0 Y0 Z0 : itv) (x y z : Z) : Prop :=
  mem x X0 /\ mem y Y0 /\ mem z Z0 /\ 1 <= z /\ x = trunc_div y z.

Lemma tden_sol (X0 Y : itv) (v : Z) : isbot X0 = false -> isbot Y = false ->
  mem v (tden X0 Y) -> 1 <= v /\ exists x y, mem x X0 /\ mem y Y /\ x = trunc_div y v.
Proof.
  intros HX HY Hv. apply mem_tden_iff in Hv; auto. destruct Hv as [Hv [H1 H2]].
  destruct (tden_exact X0 Y v Hv H1 H2) as [x [y [Hx [Hy [L U]]]]].
  split; auto. exists x, y. split; [auto|split; [auto|]]. symmetry; apply trunc_eq; auto.
Qed.

(** Step [d(z) <- tden+(d(x), d(y))] keeps exactly the projection of the
    solutions on [z]. *)
Lemma tdivp_step_z (X0 Y0 Z0 : itv) (v : Z) : isbot X0 = false -> isbot Y0 = false ->
  mem v (imeet Z0 (tden X0 Y0)) -> exists x y, tsol X0 Y0 Z0 x y v.
Proof.
  intros HX HY Hv. apply mem_meet in Hv. destruct Hv as [Hv0 Hv1].
  destruct (tden_sol X0 Y0 v HX HY Hv1) as [H1 [x [y [Hx [Hy E]]]]].
  exists x, y. split; [auto|split; [auto|split; [auto|split; auto]]].
Qed.

Lemma tdivp_step_y (X0 Y0 Z0 Z1 : itv) (v : Z) :
  Z1 = imeet Z0 (tden X0 Y0) -> isbot X0 = false -> isbot Y0 = false -> isbot Z1 = false ->
  mem v (imeet Y0 (tnum X0 Z1)) ->
  (exists x y z, tsol X0 Y0 Z0 x y z /\ y <= v) /\ (exists x y z, tsol X0 Y0 Z0 x y z /\ v <= y).
Proof.
  intros HZ1 HX HY HZ1nb Hv. apply mem_meet in Hv. destruct Hv as [Hv0 [L U]].
  assert (Z1pos : zle (Fin 1) (fst Z1)) by (subst; apply fst_meet_ge, tden_fst).
  assert (Hz1 : forall z, mem z Z1 -> exists x y, tsol X0 Y0 Z0 x y z)
    by (intros; subst; apply tdivp_step_z; auto).
  split.
  - destruct (tnum_lo X0 Z1 v HX HZ1nb Z1pos L) as [x1 [z1 [Hx1 [Hz1m Hle]]]].
    destruct (Hz1 z1 Hz1m) as [x' [y' [Hx' [Hy' [Hz' [Hz1' E']]]]]].
    destruct (Z_le_gt_dec y' v) as [Hy'v|Hy'v].
    + exists x', y', z1. split; [split; [auto|split; [auto|split; auto]]|lia].
    + exists (trunc_div v z1), v, z1. split; [|lia].
      split; [|split; [auto|split; [auto|split; auto]]].
      apply (mem_conv x1 x'); auto.
      * apply tlo_le_trunc; lia.
      * rewrite E'. apply trunc_mono_num; lia.
  - destruct (tnum_hi X0 Z1 v HX HZ1nb Z1pos U) as [x2 [z2 [Hx2 [Hz2m Hle]]]].
    destruct (Hz1 z2 Hz2m) as [x' [y' [Hx' [Hy' [Hz' [Hz2' E']]]]]].
    destruct (Z_le_gt_dec v y') as [Hy'v|Hy'v].
    + exists x', y', z2. split; [split; [auto|split; [auto|split; auto]]|lia].
    + exists (trunc_div v z2), v, z2. split; [|lia].
      split; [|split; [auto|split; [auto|split; auto]]].
      apply (mem_conv x' x2); auto.
      * rewrite E'. apply trunc_mono_num; lia.
      * apply trunc_le_thi; lia.
Qed.

Lemma tdivp_step_x (X0 Y0 Z0 Z1 Y1 : itv) (v : Z) :
  Z1 = imeet Z0 (tden X0 Y0) -> Y1 = imeet Y0 (tnum X0 Z1) ->
  isbot X0 = false -> isbot Y0 = false -> isbot Z1 = false -> isbot Y1 = false ->
  mem v (imeet X0 (tdivp Y1 Z1)) ->
  (exists x y z, tsol X0 Y0 Z0 x y z /\ x <= v) /\ (exists x y z, tsol X0 Y0 Z0 x y z /\ v <= x).
Proof.
  intros HZ1 HY1 HX HY HZ1nb HY1nb Hv. apply mem_meet in Hv. destruct Hv as [Hv0 [L U]].
  assert (Z1pos : zle (Fin 1) (fst Z1)) by (subst; apply fst_meet_ge, tden_fst).
  assert (Hz1 : forall z, mem z Z1 -> exists x y, tsol X0 Y0 Z0 x y z)
    by (intros; subst; apply tdivp_step_z; auto).
  assert (Hy1 : forall y, mem y Y1 -> mem y Y0) by (intros y Hy; subst; apply mem_meet in Hy; tauto).
  split.
  - destruct (tdivp_lo Y1 Z1 v HY1nb HZ1nb Z1pos L) as [y0 [z0 [Hy0 [Hz0 Hm]]]].
    destruct (Hz1 z0 Hz0) as [x' [y' [Hx' [Hy' [Hz' [Hz0' E']]]]]].
    apply Hy1 in Hy0.
    destruct (trunc_spec y0 z0 Hz0') as [F1 F2]. destruct (trunc_spec y' z0 Hz0') as [G1 G2].
    rewrite <- E' in G1, G2.
    destruct (Z_lt_ge_dec (trunc_div y0 z0) (Z.min x' v)) as [Hlt|Hge].
    + assert (Ht : mem (Z.min x' v) X0).
      { destruct (Z.le_ge_cases x' v); [rewrite Z.min_l|rewrite Z.min_r]; auto. }
      pose proof (thi_lt_tlo _ (Z.min x' v) z0 Hz0' Hlt).
      pose proof (tlo_mono (Z.min x' v) x' z0 Hz0' ltac:(lia)).
      pose proof (tlo_le_thi (Z.min x' v) z0 Hz0').
      exists (Z.min x' v), (tlo (Z.min x' v) z0), z0. split; [|lia].
      split; [auto|split; [|split; [auto|split; [auto|]]]].
      * apply (mem_conv y0 y'); auto; lia.
      * symmetry. apply trunc_eq; lia.
    + exists (trunc_div y0 z0), y0, z0. split; [|lia].
      split; [|split; [auto|split; [auto|split; auto]]].
      destruct (Z.le_ge_cases x' v) as [Hle|Hle].
      * rewrite Z.min_l in Hge by auto. apply (mem_conv x' v); auto; lia.
      * rewrite Z.min_r in Hge by auto. replace (trunc_div y0 z0) with v by lia. auto.
  - destruct (tdivp_hi Y1 Z1 v HY1nb HZ1nb Z1pos U) as [y0 [z0 [Hy0 [Hz0 Hm]]]].
    destruct (Hz1 z0 Hz0) as [x' [y' [Hx' [Hy' [Hz' [Hz0' E']]]]]].
    apply Hy1 in Hy0.
    destruct (trunc_spec y0 z0 Hz0') as [F1 F2]. destruct (trunc_spec y' z0 Hz0') as [G1 G2].
    rewrite <- E' in G1, G2.
    destruct (Z_lt_ge_dec (Z.max x' v) (trunc_div y0 z0)) as [Hlt|Hge].
    + assert (Ht : mem (Z.max x' v) X0).
      { destruct (Z.le_ge_cases x' v); [rewrite Z.max_r|rewrite Z.max_l]; auto. }
      pose proof (thi_lt_tlo (Z.max x' v) _ z0 Hz0' Hlt).
      pose proof (thi_mono x' (Z.max x' v) z0 Hz0' ltac:(lia)).
      pose proof (tlo_le_thi (Z.max x' v) z0 Hz0').
      exists (Z.max x' v), (thi (Z.max x' v) z0), z0. split; [|lia].
      split; [auto|split; [|split; [auto|split; [auto|]]]].
      * apply (mem_conv y' y0); auto; lia.
      * symmetry. apply trunc_eq; lia.
    + exists (trunc_div y0 z0), y0, z0. split; [|lia].
      split; [|split; [auto|split; [auto|split; auto]]].
      destruct (Z.le_ge_cases x' v) as [Hle|Hle].
      * rewrite Z.max_r in Hge by auto. replace (trunc_div y0 z0) with v by lia. auto.
      * rewrite Z.max_l in Hge by auto. apply (mem_conv v x'); auto; lia.
Qed.

(** ** Truncated division propagator for a positive denominator (Figure 3) *)

(** The relation [x = tdiv(y, z) /\ z > 0]. *)
Definition tdivp_rel (x y z : Z) : Prop := 0 < z /\ x = trunc_div y z.

Definition prop_tdivp (x y z : X) : dom -> dom :=
  prop3 z (fun d => tden (d x) (d y)) y (fun d => tnum (d x) (d z)) x (fun d => tdivp (d y) (d z)).

Lemma tsol_sol (x y z : X) (d : dom) (vx vy vz : Z) :
  x <> y -> x <> z -> y <> z -> isbotI d = false -> tsol (d x) (d y) (d z) vx vy vz ->
  exists a, in_dom a d /\ R3 tdivp_rel x y z a /\ a x = vx /\ a y = vy /\ a z = vz.
Proof.
  intros Hxy Hxz Hyz Hd [Hx [Hy [Hz [Hz1 E]]]]. apply sol3; auto.
  unfold tdivp_rel. split; [lia|auto].
Qed.

Lemma prop_tdivp_best (x y z : X) (d : dom) : x <> y -> x <> z -> y <> z ->
  is_best (R3 tdivp_rel x y z) d (prop_tdivp x y z d).
Proof.
  intros Hxy Hxz Hyz. split.
  - intros a Ha HR. unfold R3, tdivp_rel in HR. destruct HR as [Hz Ex].
    destruct (trunc_spec (a y) (a z)) as [F1 F2]; [lia|]. rewrite <- Ex in F1, F2.
    assert (Nx : isbot (d x) = false) by (apply isbot_false_iff; exists (a x); auto).
    assert (Ny : isbot (d y) = false) by (apply isbot_false_iff; exists (a y); auto).
    apply prop3_sound; auto.
    + apply mem_tden_iff; auto.
      split; [lia|split]; exists (a x), (a y); (split; [auto|split; [auto|lia]]).
    + intros d1 -> Ha1. split.
      * apply (tnum_sound _ _ (a x) (a y) (a z)); auto.
        rewrite upd_eq. apply fst_meet_ge, tden_fst.
      * intros d2 -> Ha2. rewrite Ex. apply tdivp_sound; auto.
        rewrite upd_neq by congruence. rewrite upd_eq. apply fst_meet_ge, tden_fst.
  - assert (Hred := prop3_red z (fun d => tden (d x) (d y)) y (fun d => tnum (d x) (d z))
                      x (fun d => tdivp (d y) (d z)) d).
    assert (Hzy : z <> y) by congruence. assert (Hzx : z <> x) by congruence.
    assert (Hyx : y <> x) by congruence.
    apply complete_at_intro; auto; intros He;
      assert (Hd := leI_nb _ _ Hred He);
      destruct (prop3_spec _ _ _ _ _ _ d Hzy Hzx Hyx He)
        as [I1 [I2 [I3 [D1 [D2 [D3 [N1 [N2 [N3 [Ez [Ey [Ex Ho]]]]]]]]]]]];
      unfold prop_tdivp; try rewrite Ex; try rewrite Ey; try rewrite Ez; auto; intros v Hv.
    all: cbv beta in D1, D2, D3.
    all: rewrite (upd_neq _ z x), upd_eq in D2 by congruence.
    all: rewrite upd_eq, (upd_neq _ y z), upd_eq in D3 by congruence.
    all: assert (Nx := isbotI_comp d x Hd); assert (Ny := isbotI_comp d y Hd).
    + rewrite D3 in Hv.
      destruct (tdivp_step_x (d x) (d y) (d z) I1 I2 v D1 D2 Nx Ny N1 N2 Hv)
        as [[vx [vy [vz [Hs Hle]]]] [vx' [vy' [vz' [Hs' Hle']]]]].
      destruct (tsol_sol x y z d vx vy vz) as [a [Ha [HR [Ea _]]]]; auto.
      destruct (tsol_sol x y z d vx' vy' vz') as [a' [Ha' [HR' [Ea' _]]]]; auto.
      split; [exists a|exists a']; (split; [auto|split; [auto|lia]]).
    + rewrite D2 in Hv.
      destruct (tdivp_step_y (d x) (d y) (d z) I1 v D1 Nx Ny N1 Hv)
        as [[vx [vy [vz [Hs Hle]]]] [vx' [vy' [vz' [Hs' Hle']]]]].
      destruct (tsol_sol x y z d vx vy vz) as [a [Ha [HR [_ [Ea _]]]]]; auto.
      destruct (tsol_sol x y z d vx' vy' vz') as [a' [Ha' [HR' [_ [Ea' _]]]]]; auto.
      split; [exists a|exists a']; (split; [auto|split; [auto|lia]]).
    + rewrite D1 in Hv.
      destruct (tdivp_step_z (d x) (d y) (d z) v Nx Ny Hv) as [vx [vy Hs]].
      destruct (tsol_sol x y z d vx vy v) as [a [Ha [HR [_ [_ Ea]]]]]; auto.
      eapply hull_of_sol; eauto.
Qed.

(** ** The fast truncated division propagator (Figure 3) *)

(** [I^fast[x = tdiv(y, z)] = I[x = tdiv+(y, z)] join (zneg_xz o I[x = tdiv+(y, z)] o zneg_xz)]. *)
Definition prop_tdiv_fast (x y z : X) : dom -> dom :=
  pjoin (prop_tdivp x y z) (conj2 x z (prop_tdivp x y z)).

Lemma trunc_div_opp_den (y z : Z) : z <> 0 -> trunc_div y (- z) = - trunc_div y z.
Proof.
  intros Hz. unfold trunc_div, floor_div, ceil_div.
  destruct (Z.leb_spec 0 (y * - z)), (Z.leb_spec 0 (y * z)).
  - assert (y = 0) by nia. subst. rewrite !Z.div_0_l by lia. reflexivity.
  - rewrite div_opp_den by auto. lia.
  - rewrite Z.div_opp_opp by auto. reflexivity.
  - nia.
Qed.

(** For [z <> 0], [x = tdiv(y, z)] holds iff [x = tdiv(y, z) /\ z > 0] or
    [-x = tdiv(y, -z) /\ -z > 0]. *)
Lemma tdiv_fast_cases (x y z : Z) :
  tdivp_rel x y z \/ tdivp_rel (- x) y (- z) <-> z <> 0 /\ x = trunc_div y z.
Proof.
  unfold tdivp_rel. split.
  - intros [[Hz E]|[Hz E]]; split; try lia. rewrite trunc_div_opp_den in E by lia. lia.
  - intros [Hz E]. destruct (Z_lt_ge_dec 0 z) as [H|H]; [left; auto|right].
    split; [lia|]. rewrite trunc_div_opp_den by auto. lia.
Qed.

(** [claim 22] (Appendix A): [I^fast[x = tdiv(y, z)] = I^best[x = tdiv(y, z)]]
    (for pairwise distinct variables). *)
Theorem claim_22_tdiv_fast_best (x y z : X) : x <> y -> x <> z -> y <> z ->
  forall d, eqvI (prop_tdiv_fast x y z d) (best_I (mkC x OTdiv y z) d).
Proof.
  intros Hxy Hxz Hyz d. rewrite best_I_bestR. apply is_best_iff.
  assert (C : is_best (fun a => R3 tdivp_rel x y z (neg2 x z a)) d
                (conj2 x z (prop_tdivp x y z) d)).
  { apply is_best_conj; auto. apply R3_ext. apply prop_tdivp_best; auto. }
  eapply is_best_ext; [|apply is_best_join; [apply prop_tdivp_best; auto|exact C]].
  intros a. unfold R3, rel. cbn [cx cop cy cz rel_op]. neg2_simpl. apply tdiv_fast_cases.
Qed.

(** In particular, [I^fast[x = tdiv(y, z)]] is equivalent to the
    propagator [I[x = tdiv(y, z)]] of Figure 1-V. *)
Corollary tdiv_fast_eqv_tdiv (x y z : X) : x <> y -> x <> z -> y <> z ->
  forall d, eqvI (prop_tdiv_fast x y z d) (prop_tdiv x y z d).
Proof.
  intros Hxy Hxz Hyz d. eapply eqvI_trans; [apply claim_22_tdiv_fast_best; auto|].
  apply eqvI_sym. exact (proj2 (proj2 (proj2 (claim_17_div_best x y z Hxy Hxz Hyz d)))).
Qed.

(* ------------------------------------------------------------------ *)
(** * Appendix B: soundness of the modulus propagators *)

(** The four moduli [x = y - z * (y div z)] are propagated by the kernel
    [prop_fmodp] for [x = y fmod z] with [z > 0] (C++ [zfmod_zpos]),
    composed with negations and joins as in the C++ propagators [zfmod],
    [zcmod], [zemod] and [ztmod].  We prove that they are sound. *)

(** ** Soundness of propagators built from refinement steps *)

(** [p] keeps every solution of [R]. *)
Definition psound (R : Asn -> Prop) (p : dom -> dom) : Prop :=
  forall d a, in_dom a d -> R a -> in_dom a (p d).

Lemma psound_p_sound (c : cstr) (p : dom -> dom) : psound (rel c) p -> p_sound c p.
Proof.
  intros H d. rewrite best_I_bestR. apply sound_at_iff. intros a Ha HR. apply H; auto.
Qed.

Lemma psound_ext (R R' : Asn -> Prop) (p : dom -> dom) :
  (forall a, R' a -> R a) -> psound R p -> psound R' p.
Proof. intros H Hp d a Ha HR. apply Hp; auto. Qed.

(** [d(w) <- d(w) meet E(d)]. *)
Definition refine (w : X) (E : dom -> itv) (d : dom) : dom := upd d w (imeet (d w) (E d)).

(** Sequential composition. *)
Definition pseq (p1 p2 : dom -> dom) : dom -> dom := fun d => p2 (p1 d).

Lemma refine_sound (R : Asn -> Prop) (w : X) (E : dom -> itv) :
  (forall d a, in_dom a d -> R a -> mem (a w) (E d)) -> psound R (refine w E).
Proof. intros H d a Ha HR. apply in_dom_upd; auto. apply mem_meet; split; auto. Qed.

Lemma pseq_sound (R : Asn -> Prop) (p1 p2 : dom -> dom) :
  psound R p1 -> psound R p2 -> psound R (pseq p1 p2).
Proof. intros H1 H2 d a Ha HR. apply H2; auto. Qed.

(** Inclusion of domains, used as an invariant of the steps that follow a
    branch: they only refine the domain [d0] at the branching point. *)
Definition dsub (d d' : dom) : Prop := forall w v, mem v (d w) -> mem v (d' w).

Definition psound_in (d0 : dom) (R : Asn -> Prop) (p : dom -> dom) : Prop :=
  forall d a, dsub d d0 -> in_dom a d -> R a -> in_dom a (p d) /\ dsub (p d) d0.

Lemma refine_sound_in (d0 : dom) (R : Asn -> Prop) (w : X) (E : dom -> itv) :
  (forall d a, dsub d d0 -> in_dom a d -> R a -> mem (a w) (E d)) -> psound_in d0 R (refine w E).
Proof.
  intros H d a Hd Ha HR. split.
  - apply in_dom_upd; auto. apply mem_meet; split; auto.
  - intros u v Hv. unfold refine, upd in Hv. destruct (X_eq_dec u w); subst.
    + apply mem_meet in Hv. apply Hd. tauto.
    + apply Hd; auto.
Qed.

Lemma pseq_sound_in (d0 : dom) (R : Asn -> Prop) (p1 p2 : dom -> dom) :
  psound_in d0 R p1 -> psound_in d0 R p2 -> psound_in d0 R (pseq p1 p2).
Proof.
  intros H1 H2 d a Hd Ha HR. destruct (H1 d a Hd Ha HR) as [Ha1 Hd1]. apply H2; auto.
Qed.

Lemma psound_branch (R : Asn -> Prop) (f : dom -> dom -> dom) :
  (forall d0, psound_in d0 R (f d0)) -> psound R (fun d => f d d).
Proof. intros H d a Ha HR. apply (H d d a); auto. intros w v; auto. Qed.

(** Join of two propagators: sound for the union of the relations. *)
Lemma pjoin_sound (R1 R2 : Asn -> Prop) (p1 p2 : dom -> dom) :
  psound R1 p1 -> psound R2 p2 -> psound (fun a => R1 a \/ R2 a) (pjoin p1 p2).
Proof.
  intros H1 H2 d a Ha [HR|HR]; unfold pjoin, djoin.
  - assert (Ha1 := H1 d a Ha HR). rewrite (in_dom_nb _ _ Ha1).
    destruct (isbotI (p2 d)); auto. intros w. apply mem_join_l; auto.
  - assert (Ha2 := H2 d a Ha HR). destruct (isbotI (p1 d)); auto.
    rewrite (in_dom_nb _ _ Ha2). intros w. apply mem_join_r; auto.
Qed.

(** Negation of the variable [w]. *)
Definition negd (w : X) (d : dom) : dom := upd d w (ineg (d w)).
Definition nega (w : X) (a : Asn) : Asn := asn_upd a w (- a w).
Definition conj1 (w : X) (p : dom -> dom) : dom -> dom := fun d => negd w (p (negd w d)).

Lemma nega_eq (w : X) (a : Asn) : nega w a w = - a w.
Proof. unfold nega, asn_upd. destruct (X_eq_dec w w); congruence. Qed.

Lemma nega_neq (w u : X) (a : Asn) : u <> w -> nega w a u = a u.
Proof. intros H. unfold nega, asn_upd. destruct (X_eq_dec u w); congruence. Qed.

Lemma in_dom_negd (w : X) (d : dom) (a : Asn) : in_dom a (negd w d) <-> in_dom (nega w a) d.
Proof.
  split; intros H u; specialize (H u); unfold negd, nega, asn_upd, upd in *;
    destruct (X_eq_dec u w); subst; auto; rewrite ?mem_ineg in *; auto;
    rewrite ?Z.opp_involutive in *; auto.
Qed.

Lemma conj1_sound (R : Asn -> Prop) (w : X) (p : dom -> dom) :
  psound R p -> psound (fun a => R (nega w a)) (conj1 w p).
Proof.
  intros H d a Ha HR. unfold conj1. apply in_dom_negd. apply H; auto.
  apply in_dom_negd. apply (in_dom_ext a); auto.
  intros u. unfold nega, asn_upd. destruct (X_eq_dec u w); destruct (X_eq_dec w w); subst; try congruence; lia.
Qed.

(** Restriction of the variable [w] to the interval [E]. *)
Definition restrict (w : X) (E : itv) (p : dom -> dom) : dom -> dom :=
  fun d => p (upd d w (imeet (d w) E)).

Lemma restrict_sound (R : Asn -> Prop) (w : X) (E : itv) (p : dom -> dom) :
  psound R p -> psound (fun a => R a /\ mem (a w) E) (restrict w E p).
Proof. intros H d a Ha [HR HE]. apply H; auto. apply in_dom_upd_meet; auto. Qed.

(** ** Arithmetic lemmas *)

Definition fmodp_rel (x y z : Z) : Prop := 0 < z /\ x = y - z * floor_div y z.

Lemma mod_spec (y c : Z) : 0 < c -> c * (y / c) <= y < c * (y / c) + c.
Proof.
  intros Hc. pose proof (Z.mul_div_le y c Hc). pose proof (Z.mul_succ_div_gt y c Hc). lia.
Qed.

Lemma fmodp_range (x y z : Z) : fmodp_rel x y z -> 0 <= x < z.
Proof. unfold fmodp_rel, floor_div. intros [Hz ->]. pose proof (mod_spec y z Hz). lia. Qed.

(** Moving the lower bound [yl] of [y] to the first value whose remainder modulo [c] is in [[xl,xu]]. *)
Definition jump_lo (yl xl xu c : Z) : Z :=
  let r := yl - c * floor_div yl c in
  yl + (if r <=? xu then Z.max r xl - r else c - r + xl).

(** Moving the upper bound [yu] of [y] to the last value whose remainder modulo [c] is in [[xl,xu]]. *)
Definition jump_hi (yu xl xu c : Z) : Z :=
  let r := yu - c * floor_div yu c in
  yu - (if xl <=? r then r - Z.min r xu else r + c - xu).

Lemma jump_lo_sound (c yl y xl xu : Z) : 0 < c -> yl <= y ->
  xl <= y - c * (y / c) <= xu -> jump_lo yl xl xu c <= y.
Proof.
  unfold jump_lo, floor_div. intros Hc Hy Hx.
  pose proof (mod_spec yl c Hc). pose proof (mod_spec y c Hc).
  assert (Hq : yl / c <= y / c) by (apply Z.div_le_mono; lia).
  destruct (Z.eq_dec (y / c) (yl / c)) as [E|E].
  - rewrite E in *. destruct (Z.leb_spec (yl - c * (yl / c)) xu); lia.
  - assert (c * (yl / c) + c <= c * (y / c)) by nia.
    destruct (Z.leb_spec (yl - c * (yl / c)) xu); lia.
Qed.

Lemma jump_hi_sound (c yu y xl xu : Z) : 0 < c -> y <= yu ->
  xl <= y - c * (y / c) <= xu -> y <= jump_hi yu xl xu c.
Proof.
  unfold jump_hi, floor_div. intros Hc Hy Hx.
  pose proof (mod_spec yu c Hc). pose proof (mod_spec y c Hc).
  assert (Hq : y / c <= yu / c) by (apply Z.div_le_mono; lia).
  destruct (Z.eq_dec (y / c) (yu / c)) as [E|E].
  - rewrite E in *. destruct (Z.leb_spec xl (yu - c * (yu / c))); lia.
  - assert (c * (y / c) + c <= c * (yu / c)) by nia.
    destruct (Z.leb_spec xl (yu - c * (yu / c))); lia.
Qed.

(** Bounds of [z] from [q * z] in [[lo, hi]] (with [q <> 0]). *)
Lemma zceil_pos_sound (lo : zinf) (q z : Z) : 0 < q -> zle lo (Fin (q * z)) -> zle (zceil lo (Fin q)) (Fin z).
Proof.
  intros Hq H. unfold zceil. destruct lo as [l| |]; zs; bdestr; zb; try lia; try tauto.
  assert (- z <= - l / q) by (apply floor_pos_iff; lia). lia.
Qed.

Lemma zfloor_pos_sound (hi : zinf) (q z : Z) : 0 < q -> zle (Fin (q * z)) hi -> zle (Fin z) (zfloor hi (Fin q)).
Proof.
  intros Hq H. destruct hi as [h| |]; zs; bdestr; zb; try lia; try tauto.
  apply floor_pos_iff; lia.
Qed.

Lemma zceil_neg_sound (hi : zinf) (q z : Z) : q < 0 -> zle (Fin (q * z)) hi -> zle (zceil hi (Fin q)) (Fin z).
Proof.
  intros Hq H. unfold zceil. destruct hi as [h| |]; zs; bdestr; zb; try lia; try tauto.
  pose proof (proj2 (ceil_neg_iff q h z Hq)). lia.
Qed.

Lemma zfloor_neg_sound (lo : zinf) (q z : Z) : q < 0 -> zle lo (Fin (q * z)) -> zle (Fin z) (zfloor lo (Fin q)).
Proof.
  intros Hq H. destruct lo as [l| |]; zs; bdestr; zb; try lia; try tauto.
  apply floor_neg_iff; lia.
Qed.

(** The four moduli as a disjunction of instances of the kernel relation. *)
Lemma fmod_cases (x y z : Z) : z <> 0 /\ x = y - z * floor_div y z ->
  fmodp_rel x y z \/ fmodp_rel (- x) (- y) (- z).
Proof.
  unfold fmodp_rel, floor_div. intros [Hz E]. destruct (Z.lt_ge_cases 0 z); [left; lia|right].
  rewrite Z.div_opp_opp by lia. lia.
Qed.

Lemma cmod_cases (x y z : Z) : z <> 0 /\ x = y - z * ceil_div y z ->
  fmodp_rel (- x) (- y) z \/ fmodp_rel x y (- z).
Proof.
  unfold fmodp_rel, floor_div, ceil_div. intros [Hz E]. destruct (Z.lt_ge_cases 0 z); [left; lia|right].
  rewrite div_opp_den by lia. lia.
Qed.

Lemma emod_cases (x y z : Z) : z <> 0 /\ x = y - z * eucl_div y z ->
  fmodp_rel x y z \/ fmodp_rel x y (- z).
Proof.
  unfold fmodp_rel, eucl_div, floor_div, ceil_div. intros [Hz E].
  destruct (Z.ltb_spec 0 z); [left; lia|right]. rewrite div_opp_den by lia. lia.
Qed.

Lemma tmod_cases (x y z : Z) : z <> 0 /\ x = y - z * trunc_div y z ->
  ((fmodp_rel x y z /\ 0 <= y) \/ (fmodp_rel (- x) (- y) z /\ y <= -1)) \/
  ((fmodp_rel x y (- z) /\ 0 <= y) \/ (fmodp_rel (- x) (- y) (- z) /\ y <= -1)).
Proof.
  unfold fmodp_rel, trunc_div, floor_div, ceil_div. intros [Hz E].
  destruct (Z.leb_spec 0 (y * z)).
  - destruct (Z.lt_ge_cases 0 z).
    + left. left. split; [lia|]. destruct (Z.lt_ge_cases y 0); [nia|lia].
    + right. destruct (Z.lt_ge_cases y 0).
      * right. rewrite Z.div_opp_opp by lia. lia.
      * left. assert (y = 0) by nia. subst y. rewrite !Z.div_0_l in * by lia. lia.
  - destruct (Z.lt_ge_cases 0 z).
    + left. right. split; [lia|]. nia.
    + right. left. split; [|nia]. rewrite div_opp_den by lia. lia.
Qed.

(** ** The kernel [prop_fmodp] for [x = y fmod z] with [z > 0] (C++ [zfmod_zpos]) *)

Section Kernel.
Variables x y z : X.
Hypothesis Hxy : x <> y.
Hypothesis Hxz : x <> z.
Hypothesis Hyz : y <> z.

Definition Rk : Asn -> Prop := R3 fmodp_rel x y z.

(** Step 1: [z >= 1], [x >= 0], [x <= z - 1] and [z >= x + 1]. *)
Definition kstep1 : dom -> dom :=
  pseq (refine z (fun _ => (Fin 1, PInf)))
  (pseq (refine x (fun _ => (Fin 0, PInf)))
  (pseq (refine x (fun d => (NInf, zsub (snd (d z)) (Fin 1))))
        (refine z (fun d => (zadd (fst (d x)) (Fin 1), PInf))))).

(** Step 2: constant modulus [c], [y] is moved to the closest values whose remainder is in [x]. *)
Definition jump_itv (Y X0 : itv) (c : Z) : itv :=
  (match fst Y, fst X0, snd X0 with Fin yl, Fin xl, Fin xu => Fin (jump_lo yl xl xu c) | _, _, _ => NInf end,
   match snd Y, fst X0, snd X0 with Fin yu, Fin xl, Fin xu => Fin (jump_hi yu xl xu c) | _, _, _ => PInf end).

Definition kstep2 : dom -> dom :=
  refine y (fun d => match d z with
                     | (Fin c1, Fin c2) => if c1 =? c2 then jump_itv (d y) (d x) c1 else itop
                     | _ => itop
                     end).

(** Constant quotient [q]: the constraint is [y = x + q * z].  The bounds of [x]
    and [y] are computed from the corners with [q * c = w - fmod(w, c)]. *)
Definition fmod_lo (a c : zinf) : zinf :=
  match a, c with Fin a, Fin c => Fin (a - c * floor_div a c) | _, _ => NInf end.
Definition fmod_hi (a c : zinf) : zinf :=
  match a, c with Fin a, Fin c => Fin (a - c * floor_div a c) | _, _ => PInf end.
(** [w + (v - fmod(w, c))], that is [v + q * c]. *)
Definition shift_lo (w v c : zinf) : zinf :=
  match w, v, c with Fin w, Fin v, Fin c => Fin (w + (v - (w - c * floor_div w c))) | _, _, _ => NInf end.
Definition shift_hi (w v c : zinf) : zinf :=
  match w, v, c with Fin w, Fin v, Fin c => Fin (w + (v - (w - c * floor_div w c))) | _, _, _ => PInf end.

Definition lin_z (q : Z) (d : dom) : itv :=
  let lo := zsub (fst (d y)) (snd (d x)) in
  let hi := zsub (snd (d y)) (fst (d x)) in
  if 0 <? q then (zceil lo (Fin q), zfloor hi (Fin q)) else (zceil hi (Fin q), zfloor lo (Fin q)).

Definition lin_x (q : Z) (d : dom) : itv :=
  if 0 <? q then (fmod_lo (fst (d y)) (snd (d z)), fmod_hi (snd (d y)) (fst (d z)))
  else (fmod_lo (fst (d y)) (fst (d z)), fmod_hi (snd (d y)) (snd (d z))).

Definition lin_y (q : Z) (d : dom) : itv :=
  if 0 <? q then (shift_lo (fst (d y)) (fst (d x)) (fst (d z)), shift_hi (snd (d y)) (snd (d x)) (snd (d z)))
  else (shift_lo (fst (d y)) (fst (d x)) (snd (d z)), shift_hi (snd (d y)) (snd (d x)) (fst (d z))).

Definition klinear (q : Z) : dom -> dom :=
  if q =? 0 then pseq (refine x (fun d => d y)) (refine y (fun d => d x))
  else pseq (refine z (lin_z q)) (pseq (refine x (lin_x q)) (refine y (lin_y q))).

(** Otherwise: relaxation with the interval [Q] of the quotient, [y - x = q * z]. *)
Definition kquot (Q : itv) (d0 : dom) : itv := imeet Q (mulback (isub (d0 y) (d0 x)) (d0 z)).

Definition krelax (Q : itv) (d0 : dom) : dom -> dom :=
  let Q' := kquot Q d0 in
  pseq (refine x (fun _ => if isbot Q' then ibot else itop))
  (pseq (refine z (fun _ => mulback (isub (d0 y) (d0 x)) Q'))
  (pseq (refine x (fun d => isub (d y) (imul Q' (d z))))
  (pseq (refine y (fun d => iadd (d x) (imul Q' (d z))))
  (pseq (refine z (fun d => (zadd (fst (d x)) (Fin 1), PInf)))
        (refine x (fun d => (NInf, zsub (snd (d z)) (Fin 1)))))))).

Definition kbranch (d0 : dom) : dom -> dom :=
  match fdivp (d0 y) (d0 z) with
  | (Fin q1, Fin q2) => if q1 =? q2 then klinear q1 else krelax (fdivp (d0 y) (d0 z)) d0
  | Q => krelax Q d0
  end.

Definition prop_fmodp : dom -> dom := fun d => let d0 := pseq kstep1 kstep2 d in kbranch d0 d0.

(** *** Soundness of the kernel *)

Lemma Rk_spec (a : Asn) : Rk a -> 0 < a z /\ a x = a y - a z * (a y / a z).
Proof. unfold Rk, R3, fmodp_rel, floor_div. auto. Qed.

Lemma kstep1_sound : psound Rk kstep1.
Proof.
  assert (Hr : forall a, Rk a -> 0 <= a x < a z) by (intros a H; exact (fmodp_range (a x) (a y) (a z) H)).
  repeat apply pseq_sound; apply refine_sound; intros d a Ha HR; specialize (Hr a HR);
    unfold mem; simpl; zs; try lia.
  - specialize (Ha z). destruct Ha as [_ Hu]. destruct (snd (d z)); zs; lia.
  - specialize (Ha x). destruct Ha as [Hl _]. destruct (fst (d x)); zs; lia.
Qed.

Lemma kstep2_sound : psound Rk kstep2.
Proof.
  apply refine_sound. intros d a Ha HR. destruct (Rk_spec a HR) as [Hz E].
  pose proof (Ha x) as [Hxl Hxu]. pose proof (Ha y) as [Hyl Hyu]. pose proof (Ha z) as [Hzl Hzu].
  destruct (d z) as [[c1| |] [c2| |]]; try (unfold mem; simpl; zs; tauto).
  simpl in Hzl, Hzu. zs. destruct (Z.eqb_spec c1 c2); [|unfold mem; simpl; zs; tauto].
  assert (a z = c1) by lia. subst c1 c2.
  unfold jump_itv, mem; simpl. split.
  - destruct (fst (d y)) as [yl| |], (fst (d x)) as [xl| |], (snd (d x)) as [xu| |]; zs; try tauto.
    apply jump_lo_sound; lia.
  - destruct (snd (d y)) as [yu| |], (fst (d x)) as [xl| |], (snd (d x)) as [xu| |]; zs; try tauto.
    apply jump_hi_sound; lia.
Qed.

Lemma fst_meet_ge_l (l : zinf) (a e : itv) : zle l (fst a) -> zle l (fst (imeet a e)).
Proof. intros H. unfold imeet, curlywedge; simpl. apply zle_max_iff. auto. Qed.

(** [z >= 1] at the branching point. *)
Lemma kpre_z (d : dom) : zle (Fin 1) (fst (pseq kstep1 kstep2 d z)).
Proof.
  unfold pseq, kstep2, kstep1, refine.
  rewrite (upd_neq _ y z) by congruence. unfold pseq. rewrite upd_eq. apply fst_meet_ge_l.
  rewrite !(upd_neq _ x z) by congruence.
  rewrite upd_eq. apply fst_meet_ge. simpl. apply zle_refl.
Qed.

Lemma in_dom_isbot (a : Asn) (d : dom) (w : X) : in_dom a d -> isbot (d w) = false.
Proof. intros H. apply isbot_false_iff. exists (a w). apply H. Qed.

(** The quotient of any point of the box [d0] is in [fdivp]. *)
Lemma kquot_mem (d0 : dom) (vy vz : Z) : zle (Fin 1) (fst (d0 z)) ->
  mem vy (d0 y) -> mem vz (d0 z) -> mem (vy / vz) (fdivp (d0 y) (d0 z)).
Proof. intros H1 Hy Hz. apply fdivp_sound; auto. Qed.

Lemma klinear_sound (d0 : dom) (q : Z) : zle (Fin 1) (fst (d0 z)) ->
  fdivp (d0 y) (d0 z) = (Fin q, Fin q) -> psound_in d0 Rk (klinear q).
Proof.
  intros H1 HQ.
  (* every point of the box has the quotient [q] *)
  assert (Hbox : forall vy vz, mem vy (d0 y) -> mem vz (d0 z) -> vy / vz = q).
  { intros vy vz Hy Hz. pose proof (kquot_mem d0 vy vz H1 Hy Hz) as Hm. rewrite HQ in Hm.
    unfold mem in Hm; simpl in Hm; zs. lia. }
  assert (Hpos : forall vz, mem vz (d0 z) -> 1 <= vz).
  { intros vz [Hl _]. pose proof (zle_trans _ _ _ H1 Hl). zs. lia. }
  (* the solution [a] satisfies [x = y - z * q] *)
  assert (Ha : forall d a, dsub d d0 -> in_dom a d -> Rk a -> a x = a y - a z * q /\ 1 <= a z).
  { intros d a Hd Ha HR. destruct (Rk_spec a HR) as [Hz E].
    rewrite (Hbox (a y) (a z)) in E by (apply Hd, Ha). split; [lia|]. apply Hpos, Hd, Ha. }
  (* the corners of [d] are in [d0] *)
  assert (Hfst : forall d a w l, dsub d d0 -> in_dom a d -> fst (d w) = Fin l -> mem l (d0 w) /\ l <= a w).
  { intros d a w l Hd Hin E. split; [apply Hd, mem_fst; [eapply in_dom_isbot; eauto|auto]|].
    pose proof (proj1 (Hin w)) as Hl. rewrite E in Hl. zs. lia. }
  assert (Hsnd : forall d a w u, dsub d d0 -> in_dom a d -> snd (d w) = Fin u -> mem u (d0 w) /\ a w <= u).
  { intros d a w u Hd Hin E. split; [apply Hd, mem_snd; [eapply in_dom_isbot; eauto|auto]|].
    pose proof (proj2 (Hin w)) as Hu. rewrite E in Hu. zs. lia. }
  unfold klinear. destruct (Z.eqb_spec q 0) as [->|Hq0].
  - apply pseq_sound_in; apply refine_sound_in; intros d a Hd Hin HR;
      destruct (Ha d a Hd Hin HR) as [E _].
    + replace (a x) with (a y) by lia. apply Hin.
    + replace (a y) with (a x) by lia. apply Hin.
  - repeat apply pseq_sound_in; apply refine_sound_in; intros d a Hd Hin HR;
      destruct (Ha d a Hd Hin HR) as [E Hz1].
    + (* z *)
      pose proof (isub_sound (d y) (d x) (a y) (a x) (Hin y) (Hin x)) as [Hlo Hhi].
      unfold isub in Hlo, Hhi; simpl in Hlo, Hhi.
      replace (a y - a x) with (q * a z) in Hlo, Hhi by lia.
      unfold lin_z. destruct (Z.ltb_spec 0 q); split; simpl.
      * apply zceil_pos_sound; auto.
      * apply zfloor_pos_sound; auto.
      * apply zceil_neg_sound; [lia|auto].
      * apply zfloor_neg_sound; [lia|auto].
    + (* x *)
      unfold lin_x, fmod_lo, fmod_hi, floor_div. destruct (Z.ltb_spec 0 q); split; simpl.
      * destruct (fst (d y)) as [l| |] eqn:El, (snd (d z)) as [u| |] eqn:Eu; zs; try tauto.
        destruct (Hfst d a y l Hd Hin El), (Hsnd d a z u Hd Hin Eu).
        rewrite (Hbox l u) by auto. nia.
      * destruct (snd (d y)) as [l| |] eqn:El, (fst (d z)) as [u| |] eqn:Eu; zs; try tauto.
        destruct (Hsnd d a y l Hd Hin El), (Hfst d a z u Hd Hin Eu).
        rewrite (Hbox l u) by auto. nia.
      * destruct (fst (d y)) as [l| |] eqn:El, (fst (d z)) as [u| |] eqn:Eu; zs; try tauto.
        destruct (Hfst d a y l Hd Hin El), (Hfst d a z u Hd Hin Eu).
        rewrite (Hbox l u) by auto. nia.
      * destruct (snd (d y)) as [l| |] eqn:El, (snd (d z)) as [u| |] eqn:Eu; zs; try tauto.
        destruct (Hsnd d a y l Hd Hin El), (Hsnd d a z u Hd Hin Eu).
        rewrite (Hbox l u) by auto. nia.
    + (* y *)
      unfold lin_y, shift_lo, shift_hi, floor_div. destruct (Z.ltb_spec 0 q); split; simpl.
      * destruct (fst (d y)) as [l| |] eqn:El, (fst (d x)) as [v| |] eqn:Ev, (fst (d z)) as [u| |] eqn:Eu;
          zs; try tauto.
        destruct (Hfst d a y l Hd Hin El), (Hfst d a x v Hd Hin Ev), (Hfst d a z u Hd Hin Eu).
        rewrite (Hbox l u) by auto. nia.
      * destruct (snd (d y)) as [l| |] eqn:El, (snd (d x)) as [v| |] eqn:Ev, (snd (d z)) as [u| |] eqn:Eu;
          zs; try tauto.
        destruct (Hsnd d a y l Hd Hin El), (Hsnd d a x v Hd Hin Ev), (Hsnd d a z u Hd Hin Eu).
        rewrite (Hbox l u) by auto. nia.
      * destruct (fst (d y)) as [l| |] eqn:El, (fst (d x)) as [v| |] eqn:Ev, (snd (d z)) as [u| |] eqn:Eu;
          zs; try tauto.
        destruct (Hfst d a y l Hd Hin El), (Hfst d a x v Hd Hin Ev), (Hsnd d a z u Hd Hin Eu).
        rewrite (Hbox l u) by auto. nia.
      * destruct (snd (d y)) as [l| |] eqn:El, (snd (d x)) as [v| |] eqn:Ev, (fst (d z)) as [u| |] eqn:Eu;
          zs; try tauto.
        destruct (Hsnd d a y l Hd Hin El), (Hsnd d a x v Hd Hin Ev), (Hfst d a z u Hd Hin Eu).
        rewrite (Hbox l u) by auto. nia.
Qed.

Lemma krelax_sound (Q : itv) (d0 : dom) :
  (forall a, in_dom a d0 -> Rk a -> mem (a y / a z) Q) -> psound_in d0 Rk (krelax Q d0).
Proof.
  intros HQ.
  assert (Hq : forall d a, dsub d d0 -> in_dom a d -> Rk a ->
            mem (a y / a z) (kquot Q d0) /\ a y - a x = a z * (a y / a z) /\ in_dom a d0).
  { intros d a Hd Hin HR. destruct (Rk_spec a HR) as [Hz E].
    assert (H0 : in_dom a d0) by (intros w; apply Hd, Hin).
    split; [|split; [lia|auto]]. apply mem_meet. split; [apply HQ; auto|].
    apply (mulback_sound _ _ (a y - a x) _ (a z)); [apply isub_sound; apply H0|apply H0|lia]. }
  assert (Hr : forall a, Rk a -> 0 <= a x < a z) by (intros a H; exact (fmodp_range (a x) (a y) (a z) H)).
  unfold krelax. repeat apply pseq_sound_in; apply refine_sound_in; intros d a Hd Hin HR;
    destruct (Hq d a Hd Hin HR) as [Hm [E H0]]; specialize (Hr a HR).
  - assert (Hnb : isbot (kquot Q d0) = false) by (apply isbot_false_iff; eauto).
    rewrite Hnb. unfold mem, itop; simpl; zs; auto.
  - apply (mulback_sound _ _ (a y - a x) (a z) (a y / a z)); [apply isub_sound; apply H0|exact Hm|lia].
  - replace (a x) with (a y - a y / a z * a z) by lia.
    apply isub_sound; [apply Hin|apply imul_sound; [exact Hm|apply Hin]].
  - replace (a y) with (a x + a y / a z * a z) by lia.
    apply iadd_sound; [apply Hin|apply imul_sound; [exact Hm|apply Hin]].
  - specialize (Hin x). destruct Hin as [Hl _]. unfold mem; simpl.
    destruct (fst (d x)); zs; lia.
  - specialize (Hin z). destruct Hin as [_ Hu]. unfold mem; simpl.
    destruct (snd (d z)); zs; lia.
Qed.

Lemma kbranch_sound (d0 : dom) : zle (Fin 1) (fst (d0 z)) -> psound_in d0 Rk (kbranch d0).
Proof.
  intros H1.
  assert (HQ : forall a, in_dom a d0 -> Rk a -> mem (a y / a z) (fdivp (d0 y) (d0 z))).
  { intros a Ha _. apply kquot_mem; auto. }
  unfold kbranch. destruct (fdivp (d0 y) (d0 z)) as [[q1| |] [q2| |]] eqn:EQ.
  1: destruct (Z.eqb_spec q1 q2) as [<-|]; [apply klinear_sound; auto|apply krelax_sound; auto].
  all: apply krelax_sound; auto.
Qed.

Theorem prop_fmodp_sound : psound Rk prop_fmodp.
Proof.
  intros d a Ha HR. unfold prop_fmodp.
  assert (H0 : in_dom a (pseq kstep1 kstep2 d)).
  { apply (pseq_sound Rk kstep1 kstep2 kstep1_sound kstep2_sound); auto. }
  exact (proj1 (kbranch_sound _ (kpre_z d) _ a (fun w v H => H) H0 HR)).
Qed.

End Kernel.

(** ** The modulus propagators (C++ [zfmod], [zcmod], [zemod] and [ztmod]) *)

(** [fmod(y, z) = -fmod(-y, -z)]. *)
Definition prop_fmod (x y z : X) : dom -> dom :=
  pjoin (prop_fmodp x y z) (conj1 x (conj1 y (conj1 z (prop_fmodp x y z)))).

(** [cmod(y, z) = fmod(y, -z)]. *)
Definition prop_cmod (x y z : X) : dom -> dom :=
  pjoin (conj1 x (conj1 y (prop_fmodp x y z))) (conj1 z (prop_fmodp x y z)).

(** [emod(y, z) = fmod(y, |z|)]. *)
Definition prop_emod (x y z : X) : dom -> dom :=
  pjoin (prop_fmodp x y z) (conj1 z (prop_fmodp x y z)).

(** [tmod(y, z) = fmod(y, z)] if [y >= 0] and [-fmod(-y, z)] otherwise, for [z > 0] (C++ [ztmod_zpos]). *)
Definition prop_tmodp (x y z : X) : dom -> dom :=
  pjoin (restrict y (Fin 0, PInf) (prop_fmodp x y z))
        (restrict y (NInf, Fin (-1)) (conj1 x (conj1 y (prop_fmodp x y z)))).

(** [tmod(y, z) = tmod(y, -z)]. *)
Definition prop_tmod (x y z : X) : dom -> dom :=
  pjoin (prop_tmodp x y z) (conj1 z (prop_tmodp x y z)).

Ltac nega_simpl :=
  unfold nega, asn_upd; repeat match goal with |- context [X_eq_dec ?a ?b] =>
    destruct (X_eq_dec a b); try congruence end.

Lemma mem_ge0 (v : Z) : 0 <= v -> mem v (Fin 0, PInf).
Proof. intros H. unfold mem; simpl; zs. lia. Qed.

Lemma mem_lem1 (v : Z) : v <= -1 -> mem v (NInf, Fin (-1)).
Proof. intros H. unfold mem; simpl; zs. lia. Qed.

(** The four modulus propagators are sound (for pairwise distinct variables). *)
Theorem mod_sound (x y z : X) : x <> y -> x <> z -> y <> z ->
  p_sound (mkC x OFmod y z) (prop_fmod x y z) /\
  p_sound (mkC x OCmod y z) (prop_cmod x y z) /\
  p_sound (mkC x OEmod y z) (prop_emod x y z) /\
  p_sound (mkC x OTmod y z) (prop_tmod x y z).
Proof.
  intros Hxy Hxz Hyz.
  assert (K : psound (Rk x y z) (prop_fmodp x y z)) by (apply prop_fmodp_sound; auto).
  split; [|split; [|split]]; apply psound_p_sound.
  - eapply psound_ext; [|apply pjoin_sound; [exact K|repeat apply conj1_sound; exact K]].
    intros a Ha. unfold rel in Ha. cbn [cx cop cy cz rel_op] in Ha. unfold Rk, R3. nega_simpl.
    apply fmod_cases; auto.
  - eapply psound_ext; [|apply pjoin_sound; repeat apply conj1_sound; exact K].
    intros a Ha. unfold rel in Ha. cbn [cx cop cy cz rel_op] in Ha. unfold Rk, R3. nega_simpl.
    apply cmod_cases; auto.
  - eapply psound_ext; [|apply pjoin_sound; [exact K|repeat apply conj1_sound; exact K]].
    intros a Ha. unfold rel in Ha. cbn [cx cop cy cz rel_op] in Ha. unfold Rk, R3. nega_simpl.
    apply emod_cases; auto.
  - assert (T : psound (fun a => (Rk x y z a /\ mem (a y) (Fin 0, PInf)) \/
                                 (Rk x y z (nega y (nega x a)) /\ mem (a y) (NInf, Fin (-1))))
                       (prop_tmodp x y z)).
    { apply pjoin_sound; apply restrict_sound; [exact K|].
      apply (conj1_sound (fun a => Rk x y z (nega y a))). apply conj1_sound. exact K. }
    eapply psound_ext; [|apply pjoin_sound; [exact T|apply conj1_sound; exact T]].
    intros a Ha. unfold rel in Ha. cbn [cx cop cy cz rel_op] in Ha. unfold Rk, R3. nega_simpl.
    destruct (tmod_cases _ _ _ Ha) as [[[H1 H2]|[H1 H2]]|[[H1 H2]|[H1 H2]]];
      [left; left|left; right|right; left|right; right]; split; auto;
      try apply mem_ge0; try apply mem_lem1; lia.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Multiplication with a pseudo-Boolean or a constant factor *)

(** [I^2026] with the C++ order of [zmul_precise]: [fdiv] before [cdiv]. *)
Definition prop_mul26f (x y z : X) (d : dom) : dom :=
  rfd d x (imul (d y) (d z)) (fun d =>
    cond_step (fun d => notin 0 (d x) || notin 0 (d y))
              (fun d => prop_cdiv z x y (prop_fdiv z x y d))
      (cond_step (fun d => notin 0 (d x) || notin 0 (d z))
                 (fun d => prop_cdiv y x z (prop_fdiv y x z d)) d)).

(** C++ [zmul]: [I^2007] followed by [x <- x meet y * z]. *)
Definition prop_mulcpp (x y z : X) (d : dom) : dom :=
  rfd (prop_mul07 x y z d) x (imul (prop_mul07 x y z d y) (prop_mul07 x y z d z)) (fun d => d).

(** Reductivity and completeness of the best division propagators, as used below. *)
Lemma fdiv_red (u v w : X) (D : dom) : u <> v -> u <> w -> v <> w -> leI (prop_fdiv u v w D) D.
Proof. intros H1 H2 H3. exact (is_best_reductive _ _ _ (prop_fdiv_best u v w D H1 H2 H3)). Qed.

Lemma cdiv_red (u v w : X) (D : dom) : u <> v -> u <> w -> v <> w -> leI (prop_cdiv u v w D) D.
Proof. intros H1 H2 H3. exact (is_best_reductive _ _ _ (prop_cdiv_best u v w D H1 H2 H3)). Qed.

Lemma fdiv_comp (u v w : X) (D : dom) (t : X) (n : Z) : u <> v -> u <> w -> v <> w ->
  isbotI (prop_fdiv u v w D) = false -> mem n (prop_fdiv u v w D t) ->
  (exists a, in_dom a D /\ (a w <> 0 /\ a u = floor_div (a v) (a w)) /\ a t <= n) /\
  (exists a, in_dom a D /\ (a w <> 0 /\ a u = floor_div (a v) (a w)) /\ n <= a t).
Proof. intros H1 H2 H3 N Hn. exact (proj2 (prop_fdiv_best u v w D H1 H2 H3) N t n Hn). Qed.

Lemma cdiv_comp (u v w : X) (D : dom) (t : X) (n : Z) : u <> v -> u <> w -> v <> w ->
  isbotI (prop_cdiv u v w D) = false -> mem n (prop_cdiv u v w D t) ->
  (exists a, in_dom a D /\ (a w <> 0 /\ a u = ceil_div (a v) (a w)) /\ a t <= n) /\
  (exists a, in_dom a D /\ (a w <> 0 /\ a u = ceil_div (a v) (a w)) /\ n <= a t).
Proof. intros H1 H2 H3 N Hn. exact (proj2 (prop_cdiv_best u v w D H1 H2 H3) N t n Hn). Qed.

Lemma not_leI (a b : dom) (w : X) (v : Z) : isbotI a = false -> mem v (a w) ->
  (isbotI b = false -> ~ mem v (b w)) -> ~ leI a b.
Proof.
  intros Ha Hv Hb [H|H]; [congruence|].
  destruct (isbotI b) eqn:E.
  - apply isbotI_true in E. destruct E as [w' Hw']. rewrite isbotI_false in Ha.
    destruct (proj1 (isbot_false_iff _) (Ha w')) as [v' Hv']. specialize (H w').
    rewrite itv_le_mem in H. apply H in Hv'. rewrite isbot_true_iff in Hw'. exact (Hw' v' Hv').
  - apply (Hb eq_refl). specialize (H w). rewrite itv_le_mem in H. auto.
Qed.

Section MulCex.
Variables x y z : X.
Hypothesis Hxy : x <> y.
Hypothesis Hxz : x <> z.
Hypothesis Hyz : y <> z.

Definition dom3 (ix iy iz : itv) : dom := fun w =>
  if X_eq_dec w x then ix else if X_eq_dec w y then iy else if X_eq_dec w z then iz else itop.

Definition a3 (vx vy vz : Z) : Asn := fun w =>
  if X_eq_dec w x then vx else if X_eq_dec w y then vy else if X_eq_dec w z then vz else 0.

Ltac dec3 := unfold dom3, a3; repeat match goal with |- context [X_eq_dec ?a ?b] =>
  destruct (X_eq_dec a b); try congruence end.

Lemma dom3_x (ix iy iz : itv) : dom3 ix iy iz x = ix. Proof. dec3. Qed.
Lemma dom3_y (ix iy iz : itv) : dom3 ix iy iz y = iy. Proof. dec3. Qed.
Lemma dom3_z (ix iy iz : itv) : dom3 ix iy iz z = iz. Proof. dec3. Qed.
Lemma a3_x (vx vy vz : Z) : a3 vx vy vz x = vx. Proof. dec3. Qed.
Lemma a3_y (vx vy vz : Z) : a3 vx vy vz y = vy. Proof. dec3. Qed.
Lemma a3_z (vx vy vz : Z) : a3 vx vy vz z = vz. Proof. dec3. Qed.

Lemma in_dom3 (ix iy iz : itv) (vx vy vz : Z) : mem vx ix -> mem vy iy -> mem vz iz ->
  in_dom (a3 vx vy vz) (dom3 ix iy iz).
Proof.
  intros Hx Hy Hz w. unfold dom3, a3. destruct (X_eq_dec w x); auto.
  destruct (X_eq_dec w y); auto. destruct (X_eq_dec w z); auto.
  split; [apply zle_ninf|apply zle_pinf].
Qed.

(** The values of the solutions of [x = y * z] in [d] are on one side of [vb] in [x]. *)
Lemma not_best (c : cstr) (d e : dom) (vb : Z) : (forall a, rel c a -> a x = a y * a z) ->
  (forall a, in_dom a d -> a x = a y * a z -> a x < vb) \/
  (forall a, in_dom a d -> a x = a y * a z -> vb < a x) ->
  isbotI e = false -> mem vb (e x) -> ~ eqvI e (best_I c d).
Proof.
  intros Hc Hs He H1 [[He' _]|Heq]; [congruence|]. rewrite Heq, best_I_bestR, mem_bestR in H1.
  destruct H1 as [[a [Ha [HR Hle]]] [a' [Ha' [HR' Hle']]]]. apply Hc in HR. apply Hc in HR'.
  destruct Hs as [Hs|Hs]; [specialize (Hs a' Ha' HR')|specialize (Hs a Ha HR)]; lia.
Qed.

Lemma in_upd_x (d : dom) (I : itv) (a : Asn) :
  in_dom a d -> mem (a x) I -> in_dom a (upd d x (imeet (d x) I)).
Proof. intros H1 H2. apply in_dom_upd; auto. apply mem_meet; auto. Qed.

Lemma mem_imul_wit (i j : itv) (v y1 z1 y2 z2 : Z) : isbot i = false -> isbot j = false ->
  mem y1 i -> mem z1 j -> mem y2 i -> mem z2 j -> y1 * z1 <= v -> v <= y2 * z2 -> mem v (imul i j).
Proof. intros. apply imul_mem; auto. split; eauto. Qed.

(** Two best division propagators on [u = x / w] in sequence keep every
    assignment [b] built from the coordinates of solutions [a0], [a1], [a2]
    of the first one, if [b] is a solution of the second one. *)
Lemma div2_keep (o1 o2 : op) (p1 p2 : X -> X -> X -> dom -> dom) (u w : X) (d1 : dom)
  (a0 a1 a2 b : Asn) :
  (forall d, is_best (rel (mkC u o1 x w)) d (p1 u x w d)) ->
  (forall d, is_best (rel (mkC u o2 x w)) d (p2 u x w d)) ->
  in_dom a0 d1 -> in_dom a1 d1 -> in_dom a2 d1 ->
  rel (mkC u o1 x w) a0 -> rel (mkC u o1 x w) a1 -> rel (mkC u o1 x w) a2 ->
  (forall v, b v = a0 v \/ b v = a1 v \/ b v = a2 v) ->
  rel (mkC u o2 x w) a0 -> rel (mkC u o2 x w) b ->
  in_dom a0 (p2 u x w (p1 u x w d1)) /\ in_dom b (p2 u x w (p1 u x w d1)).
Proof.
  intros B1 B2 H0 H1 H2 C0 C1 C2 Hb F0 Fb.
  assert (S1 := proj1 (B1 d1)). assert (S2 := proj1 (B2 (p1 u x w d1))).
  assert (B : in_dom b (p1 u x w d1)).
  { intros v. destruct (Hb v) as [E|[E|E]]; rewrite E;
      [apply (S1 a0 H0 C0)|apply (S1 a1 H1 C1)|apply (S1 a2 H2 C2)]. }
  split; apply S2; auto.
Qed.

Lemma cdiv_fdiv_keep (u w : X) (d1 : dom) (a0 a1 a2 b : Asn) : u <> x -> u <> w -> x <> w ->
  in_dom a0 d1 -> in_dom a1 d1 -> in_dom a2 d1 ->
  rel (mkC u OCdiv x w) a0 -> rel (mkC u OCdiv x w) a1 -> rel (mkC u OCdiv x w) a2 ->
  (forall v, b v = a0 v \/ b v = a1 v \/ b v = a2 v) ->
  rel (mkC u OFdiv x w) a0 -> rel (mkC u OFdiv x w) b ->
  in_dom a0 (prop_fdiv u x w (prop_cdiv u x w d1)) /\ in_dom b (prop_fdiv u x w (prop_cdiv u x w d1)).
Proof.
  intros Hux Huw Hxw. apply (div2_keep OCdiv OFdiv prop_cdiv prop_fdiv u w d1 a0 a1 a2 b);
    intros d; [apply prop_cdiv_best|apply prop_fdiv_best]; auto.
Qed.

Lemma fdiv_cdiv_keep (u w : X) (d1 : dom) (a0 a1 a2 b : Asn) : u <> x -> u <> w -> x <> w ->
  in_dom a0 d1 -> in_dom a1 d1 -> in_dom a2 d1 ->
  rel (mkC u OFdiv x w) a0 -> rel (mkC u OFdiv x w) a1 -> rel (mkC u OFdiv x w) a2 ->
  (forall v, b v = a0 v \/ b v = a1 v \/ b v = a2 v) ->
  rel (mkC u OCdiv x w) a0 -> rel (mkC u OCdiv x w) b ->
  in_dom a0 (prop_cdiv u x w (prop_fdiv u x w d1)) /\ in_dom b (prop_cdiv u x w (prop_fdiv u x w d1)).
Proof.
  intros Hux Huw Hxw. apply (div2_keep OFdiv OCdiv prop_fdiv prop_cdiv u w d1 a0 a1 a2 b);
    intros d; [apply prop_fdiv_best|apply prop_cdiv_best]; auto.
Qed.

(** [I^2007] refines [x] once, first, with [x meet y * z]. *)
Lemma mul07_x (u v : X) (d : dom) (a0 : Asn) (vb : Z) : x <> u -> x <> v -> u <> v ->
  in_dom a0 d -> a0 x = a0 u * a0 v -> mem vb (d x) -> mem vb (imul (d u) (d v)) ->
  isbotI (prop_mul07 x u v d) = false /\ mem vb (prop_mul07 x u v d x).
Proof.
  intros Hxu Hxv Huv Ha0 HR Hx Hm.
  destruct (claim_20_mul07 x u v Hxu Hxv Huv) as [S _].
  assert (A : in_dom a0 (prop_mul07 x u v d)).
  { exact (proj2 (sound_at_iff (rel (mkC x OMul u v)) d _) (S d) a0 Ha0 HR). }
  assert (Nb := in_dom_nb _ _ A). split; auto. unfold prop_mul07 in *.
  destruct (prop3_spec x _ u _ v _ d Hxu Hxv Huv Nb)
    as [I1 [I2 [I3 [D1 [D2 [D3 [N1 [N2 [N3 [Ex [Ey [Ez Ho]]]]]]]]]]]].
  rewrite Ex, D1. apply mem_meet. auto.
Qed.

Lemma notin_d1 (d1 d : dom) (I i : itv) (w : X) : d1 = upd d x (imeet (d x) I) -> w <> x ->
  d w = i -> notin 0 i = true -> notin 0 (d1 w) = true.
Proof. intros -> Hw Hd Hn. rewrite upd_neq by auto. rewrite Hd. exact Hn. Qed.

Lemma notin_a (d : dom) (a : Asn) (w : X) : in_dom a d -> a w = 0 -> notin 0 (d w) = false.
Proof. intros Ha Hw. apply notin_false. rewrite <- Hw. apply Ha. Qed.

Lemma isbot_d1 (d : dom) (I : itv) (a : Asn) : in_dom a (upd d x (imeet (d x) I)) ->
  isbot (imeet (d x) I) = false.
Proof. intros Ha. apply isbot_false_iff. exists (a x). pose proof (Ha x) as H. rewrite upd_eq in H. exact H. Qed.

Ltac relc := unfold rel; cbn [cx cop cy cz rel_op]; rewrite ?a3_x, ?a3_y, ?a3_z; split; [lia|reflexivity].
Ltac coords := let v := fresh "v" in intros v; unfold a3;
  destruct (X_eq_dec v x); [|destruct (X_eq_dec v y); [|destruct (X_eq_dec v z)]]; lia.
Ltac memfin := apply mem_fin; lia.
Ltac sols d := let a := fresh "a" in let Ha := fresh "Ha" in let HR := fresh "HR" in
  intros a Ha HR; pose proof (Ha x) as Ax; pose proof (Ha y) as Ay; pose proof (Ha z) as Az;
  unfold d in Ax, Ay, Az; rewrite dom3_x, mem_fin in Ax; rewrite dom3_y, mem_fin in Ay;
  rewrite dom3_z, mem_fin in Az.

Lemma rel_mul (a : Asn) : rel (mkC x OMul y z) a \/ rel (mkC x OMul z y) a -> a x = a y * a z.
Proof. unfold rel; cbn [cx cop cy cz rel_op]. lia. Qed.

(** *** Pseudo-Boolean factor: [x in [0, 1]], [y = 2], [z in [0, 1]].
    Every solution has [x = 0] ([y * z] is [0] or [2]), but [I^2026] and
    [I^2007] keep [x = 1].  In [I^2026], [y] is not refined ([0] is in [x]
    and [z]), and the best [z = cdiv(x, y)] then [z = fdiv(x, y)] fix
    [z = 0] without removing [x = 1] (as [0 = fdiv(1, 2)]); [I^2007]
    refines [x] only once, first. *)
Definition db : dom := dom3 (Fin 0, Fin 1) (Fin 2, Fin 2) (Fin 0, Fin 1).

Lemma db_sol : forall a, in_dom a db -> a x = a y * a z -> a x < 1.
Proof. sols db. assert (a y = 2) as E by lia. rewrite E in HR. lia. Qed.

Theorem mul_bool_not_best :
  db z = (Fin 0, Fin 1) /\
  ~ eqvI (prop_mul26 x y z db) (best_I (mkC x OMul y z) db) /\
  ~ eqvI (prop_mul26 x z y db) (best_I (mkC x OMul z y) db) /\
  ~ eqvI (prop_mul07 x y z db) (best_I (mkC x OMul y z) db) /\
  ~ eqvI (prop_mul07 x z y db) (best_I (mkC x OMul z y) db).
Proof.
  assert (K : forall c e, (c = mkC x OMul y z \/ c = mkC x OMul z y) ->
            isbotI e = false -> mem 1 (e x) -> ~ eqvI e (best_I c db)).
  { intros c e Hc. apply not_best; [|left; apply db_sol].
    intros a Ha. apply rel_mul. destruct Hc; subst; auto. }
  assert (K1 : forall e, in_dom (a3 1 2 0) e -> ~ eqvI e (best_I (mkC x OMul y z) db) /\
                                              ~ eqvI e (best_I (mkC x OMul z y) db)).
  { intros e He. assert (N := in_dom_nb _ _ He). pose proof (He x) as H. rewrite a3_x in H.
    split; apply K; auto. }
  assert (A0 : in_dom (a3 0 2 0) db) by (apply in_dom3; memfin).
  assert (A1 : in_dom (a3 1 2 1) db) by (apply in_dom3; memfin).
  assert (Myz : forall v, 0 <= v <= 1 -> mem v (imul (db y) (db z))).
  { intros v Hv. unfold db. rewrite dom3_y, dom3_z.
    apply (mem_imul_wit _ _ _ 2 0 2 1); try reflexivity; try memfin; lia. }
  assert (Mzy : forall v, 0 <= v <= 1 -> mem v (imul (db z) (db y))).
  { intros v Hv. unfold db. rewrite dom3_y, dom3_z.
    apply (mem_imul_wit _ _ _ 0 2 1 2); try reflexivity; try memfin; lia. }
  split; [apply dom3_z|split; [|split; [|split]]].
  - (* I^2026, z pseudo-Boolean *)
    set (I := imul (db y) (db z)).
    assert (H0 : in_dom (a3 0 2 0) (upd db x (imeet (db x) I))).
    { apply in_upd_x; auto. rewrite a3_x. apply Myz; lia. }
    assert (H1 : in_dom (a3 1 2 1) (upd db x (imeet (db x) I))).
    { apply in_upd_x; auto. rewrite a3_x. apply Myz; lia. }
    rewrite mul26_eq by exact (isbot_d1 _ _ _ H0). fold I.
    set (d1 := upd db x (imeet (db x) I)) in *.
    assert (Ey : mul26_y x y z d1 = d1).
    { unfold mul26_y, cond_step. rewrite (notin_a _ _ x H0 (a3_x _ _ _)), (notin_a _ _ z H0 (a3_z _ _ _)). reflexivity. }
    rewrite Ey. unfold mul26_z, cond_step.
    rewrite (notin_d1 d1 db I (Fin 2, Fin 2) y eq_refl ltac:(auto) (dom3_y _ _ _) eq_refl), orb_true_r. cbv beta iota.
    apply (proj1 (K1 _ (proj2 (cdiv_fdiv_keep z y d1 (a3 0 2 0) (a3 1 2 1) (a3 1 2 1) (a3 1 2 0) ltac:(auto) ltac:(auto) ltac:(auto) H0 H1 H1 ltac:(relc) ltac:(relc) ltac:(relc) ltac:(coords) ltac:(relc) ltac:(relc))))).
  - (* I^2026, y pseudo-Boolean (the first factor is [z]) *)
    set (I := imul (db z) (db y)).
    assert (H0 : in_dom (a3 0 2 0) (upd db x (imeet (db x) I))).
    { apply in_upd_x; auto. rewrite a3_x. apply Mzy; lia. }
    assert (H1 : in_dom (a3 1 2 1) (upd db x (imeet (db x) I))).
    { apply in_upd_x; auto. rewrite a3_x. apply Mzy; lia. }
    rewrite mul26_eq by exact (isbot_d1 _ _ _ H0). fold I.
    set (d1 := upd db x (imeet (db x) I)) in *.
    unfold mul26_y. unfold cond_step at 1.
    rewrite (notin_d1 d1 db I (Fin 2, Fin 2) y eq_refl ltac:(auto) (dom3_y _ _ _) eq_refl), orb_true_r. cbv beta iota.
    destruct (cdiv_fdiv_keep z y d1 (a3 0 2 0) (a3 1 2 1) (a3 1 2 1) (a3 1 2 0)) as [D0 D1];
      auto; try relc; try coords.
    unfold mul26_z, cond_step.
    rewrite (notin_a _ _ x D0 (a3_x _ _ _)), (notin_a _ _ z D0 (a3_z _ _ _)). cbv beta iota.
    exact (proj2 (K1 _ D1)).
  - destruct (mul07_x y z db (a3 0 2 0) 1) as [N M]; auto; try (rewrite ?a3_x, ?a3_y, ?a3_z; lia);
      try (unfold db; rewrite dom3_x; memfin); try (apply Myz; lia).
  - destruct (mul07_x z y db (a3 0 2 0) 1) as [N M]; auto; try (rewrite ?a3_x, ?a3_y, ?a3_z; lia);
      try (unfold db; rewrite dom3_x; memfin); try (apply Mzy; lia).
Qed.

(** *** Constant factor.
    With [x in [0, 3]], [y in [0, 3]] and [z = 2], the solutions have
    [x in {0, 2}], but [I^2026] keeps [x = 3]: the best [y = cdiv(x, 2)]
    then [y = fdiv(x, 2)] give [y in [0, 1]] and keep [(x, y) = (3, 1)];
    [z] is then not refined ([0] is in [x] and [y]).  The C++ order
    ([fdiv] before [cdiv]) is not best either: with [x, y in [-6, 0]] and
    [z = 4], it keeps [x = -6] (with [y = -1 = cdiv(-6, 4)]) while the
    solutions have [x >= -4].  With [x in [5, 6]], [y in [2, 6]] and
    [z = 2], [I^2007] keeps [x = 5]: it refines [y] to [3] after [x]. *)
Definition dc : dom := dom3 (Fin 0, Fin 3) (Fin 0, Fin 3) (Fin 2, Fin 2).
Definition df : dom := dom3 (Fin (-6), Fin 0) (Fin (-6), Fin 0) (Fin 4, Fin 4).
Definition dk : dom := dom3 (Fin 5, Fin 6) (Fin 2, Fin 6) (Fin 2, Fin 2).

Lemma dc_sol : forall a, in_dom a dc -> a x = a y * a z -> a x < 3.
Proof. sols dc. assert (a z = 2) as E by lia. rewrite E in HR. lia. Qed.

Lemma df_sol : forall a, in_dom a df -> a x = a y * a z -> -6 < a x.
Proof. sols df. assert (a z = 4) as E by lia. rewrite E in HR. lia. Qed.

Lemma dk_sol : forall a, in_dom a dk -> a x = a y * a z -> 5 < a x.
Proof. sols dk. assert (a z = 2) as E by lia. rewrite E in HR. lia. Qed.

Lemma cex_K (d e : dom) (vb : Z) (b : Asn) :
  (forall a, in_dom a d -> a x = a y * a z -> a x < vb) \/
  (forall a, in_dom a d -> a x = a y * a z -> vb < a x) ->
  in_dom b e -> b x = vb ->
  ~ eqvI e (best_I (mkC x OMul y z) d) /\ ~ eqvI e (best_I (mkC x OMul z y) d).
Proof.
  intros Hs He Hb. assert (N := in_dom_nb _ _ He). pose proof (He x) as H. rewrite Hb in H.
  split; apply (not_best _ d e vb); auto; intros a Ha; apply rel_mul; auto.
Qed.

Theorem mul_const_not_best :
  dc z = (Fin 2, Fin 2) /\ df z = (Fin 4, Fin 4) /\ dk z = (Fin 2, Fin 2) /\
  ~ eqvI (prop_mul26 x y z dc) (best_I (mkC x OMul y z) dc) /\
  ~ eqvI (prop_mul26 x z y dc) (best_I (mkC x OMul z y) dc) /\
  ~ eqvI (prop_mul26f x y z df) (best_I (mkC x OMul y z) df) /\
  ~ eqvI (prop_mul26f x z y df) (best_I (mkC x OMul z y) df) /\
  ~ eqvI (prop_mul07 x y z dk) (best_I (mkC x OMul y z) dk) /\
  ~ eqvI (prop_mul07 x z y dk) (best_I (mkC x OMul z y) dk).
Proof.
  (* [dc]: solutions [(0, 0, 2)], [(3, 2, 2)], [(2, 1, 2)] of [y = cdiv(x, z)]. *)
  assert (C0 : in_dom (a3 0 0 2) dc) by (apply in_dom3; memfin).
  assert (C1 : in_dom (a3 3 2 2) dc) by (apply in_dom3; memfin).
  assert (C2 : in_dom (a3 2 1 2) dc) by (apply in_dom3; memfin).
  assert (Cyz : forall v, 0 <= v <= 3 -> mem v (imul (dc y) (dc z))).
  { intros v Hv. unfold dc. rewrite dom3_y, dom3_z.
    apply (mem_imul_wit _ _ _ 0 2 3 2); try reflexivity; try memfin; lia. }
  assert (Czy : forall v, 0 <= v <= 3 -> mem v (imul (dc z) (dc y))).
  { intros v Hv. unfold dc. rewrite dom3_y, dom3_z.
    apply (mem_imul_wit _ _ _ 2 0 2 3); try reflexivity; try memfin; lia. }
  (* [df]: solutions [(0, 0, 4)], [(-6, -2, 4)], [(-4, -1, 4)] of [y = fdiv(x, z)]. *)
  assert (F0 : in_dom (a3 0 0 4) df) by (apply in_dom3; memfin).
  assert (F1 : in_dom (a3 (-6) (-2) 4) df) by (apply in_dom3; memfin).
  assert (F2 : in_dom (a3 (-4) (-1) 4) df) by (apply in_dom3; memfin).
  assert (Fyz : forall v, -6 <= v <= 0 -> mem v (imul (df y) (df z))).
  { intros v Hv. unfold df. rewrite dom3_y, dom3_z.
    apply (mem_imul_wit _ _ _ (-6) 4 0 4); try reflexivity; try memfin; lia. }
  assert (Fzy : forall v, -6 <= v <= 0 -> mem v (imul (df z) (df y))).
  { intros v Hv. unfold df. rewrite dom3_y, dom3_z.
    apply (mem_imul_wit _ _ _ 4 (-6) 4 0); try reflexivity; try memfin; lia. }
  split; [apply dom3_z|split; [apply dom3_z|split; [apply dom3_z|]]].
  split; [|split; [|split; [|split; [|split]]]].
  - (* I^2026, z constant *)
    set (I := imul (dc y) (dc z)).
    assert (H0 : in_dom (a3 0 0 2) (upd dc x (imeet (dc x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Cyz; lia).
    assert (H1 : in_dom (a3 3 2 2) (upd dc x (imeet (dc x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Cyz; lia).
    assert (H2 : in_dom (a3 2 1 2) (upd dc x (imeet (dc x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Cyz; lia).
    rewrite mul26_eq by exact (isbot_d1 _ _ _ H0). fold I.
    set (d1 := upd dc x (imeet (dc x) I)) in *.
    unfold mul26_y. unfold cond_step at 1.
    rewrite (notin_d1 d1 dc I (Fin 2, Fin 2) z eq_refl ltac:(auto) (dom3_z _ _ _) eq_refl), orb_true_r. cbv beta iota.
    destruct (cdiv_fdiv_keep y z d1 (a3 0 0 2) (a3 3 2 2) (a3 2 1 2) (a3 3 1 2)) as [D0 D1];
      auto; try relc; try coords.
    unfold mul26_z, cond_step. rewrite (notin_a _ _ x D0 (a3_x _ _ _)), (notin_a _ _ y D0 (a3_y _ _ _)).
    cbv beta iota. apply (proj1 (cex_K dc _ 3 (a3 3 1 2) (or_introl dc_sol) D1 (a3_x _ _ _))).
  - (* I^2026, y constant (the first factor is [z]) *)
    set (I := imul (dc z) (dc y)).
    assert (H0 : in_dom (a3 0 0 2) (upd dc x (imeet (dc x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Czy; lia).
    assert (H1 : in_dom (a3 3 2 2) (upd dc x (imeet (dc x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Czy; lia).
    assert (H2 : in_dom (a3 2 1 2) (upd dc x (imeet (dc x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Czy; lia).
    rewrite mul26_eq by exact (isbot_d1 _ _ _ H0). fold I.
    set (d1 := upd dc x (imeet (dc x) I)) in *.
    assert (Ey : mul26_y x z y d1 = d1).
    { unfold mul26_y, cond_step. rewrite (notin_a _ _ x H0 (a3_x _ _ _)), (notin_a _ _ y H0 (a3_y _ _ _)). reflexivity. }
    rewrite Ey. unfold mul26_z, cond_step.
    rewrite (notin_d1 d1 dc I (Fin 2, Fin 2) z eq_refl ltac:(auto) (dom3_z _ _ _) eq_refl), orb_true_r. cbv beta iota.
    destruct (cdiv_fdiv_keep y z d1 (a3 0 0 2) (a3 3 2 2) (a3 2 1 2) (a3 3 1 2)) as [D0 D1];
      auto; try relc; try coords.
    cbv beta iota. apply (proj2 (cex_K dc _ 3 (a3 3 1 2) (or_introl dc_sol) D1 (a3_x _ _ _))).
  - (* C++ order, z constant *)
    set (I := imul (df y) (df z)).
    assert (H0 : in_dom (a3 0 0 4) (upd df x (imeet (df x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Fyz; lia).
    assert (H1 : in_dom (a3 (-6) (-2) 4) (upd df x (imeet (df x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Fyz; lia).
    assert (H2 : in_dom (a3 (-4) (-1) 4) (upd df x (imeet (df x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Fyz; lia).
    unfold prop_mul26f. rewrite rfd_nb_eq by exact (isbot_d1 _ _ _ H0). fold I.
    set (d1 := upd df x (imeet (df x) I)) in *.
    unfold cond_step at 2.
    rewrite (notin_d1 d1 df I (Fin 4, Fin 4) z eq_refl ltac:(auto) (dom3_z _ _ _) eq_refl), orb_true_r. cbv beta iota.
    destruct (fdiv_cdiv_keep y z d1 (a3 0 0 4) (a3 (-6) (-2) 4) (a3 (-4) (-1) 4) (a3 (-6) (-1) 4))
      as [D0 D1]; auto; try relc; try coords.
    unfold cond_step. rewrite (notin_a _ _ x D0 (a3_x _ _ _)), (notin_a _ _ y D0 (a3_y _ _ _)).
    cbv beta iota. apply (proj1 (cex_K df _ (-6) (a3 (-6) (-1) 4) (or_intror df_sol) D1 (a3_x _ _ _))).
  - (* C++ order, y constant (the first factor is [z]) *)
    set (I := imul (df z) (df y)).
    assert (H0 : in_dom (a3 0 0 4) (upd df x (imeet (df x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Fzy; lia).
    assert (H1 : in_dom (a3 (-6) (-2) 4) (upd df x (imeet (df x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Fzy; lia).
    assert (H2 : in_dom (a3 (-4) (-1) 4) (upd df x (imeet (df x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Fzy; lia).
    unfold prop_mul26f. rewrite rfd_nb_eq by exact (isbot_d1 _ _ _ H0). fold I.
    set (d1 := upd df x (imeet (df x) I)) in *.
    assert (Ey : cond_step (fun d => notin 0 (d x) || notin 0 (d y))
                   (fun d => prop_cdiv z x y (prop_fdiv z x y d)) d1 = d1).
    { unfold cond_step. rewrite (notin_a _ _ x H0 (a3_x _ _ _)), (notin_a _ _ y H0 (a3_y _ _ _)). reflexivity. }
    rewrite Ey. unfold cond_step.
    rewrite (notin_d1 d1 df I (Fin 4, Fin 4) z eq_refl ltac:(auto) (dom3_z _ _ _) eq_refl), orb_true_r. cbv beta iota.
    destruct (fdiv_cdiv_keep y z d1 (a3 0 0 4) (a3 (-6) (-2) 4) (a3 (-4) (-1) 4) (a3 (-6) (-1) 4))
      as [D0 D1]; auto; try relc; try coords.
    cbv beta iota. apply (proj2 (cex_K df _ (-6) (a3 (-6) (-1) 4) (or_intror df_sol) D1 (a3_x _ _ _))).
  - (* I^2007, z constant *)
    assert (Mk : mem 5 (imul (dk y) (dk z))).
    { unfold dk. rewrite dom3_y, dom3_z.
      apply (mem_imul_wit _ _ _ 2 2 6 2); try reflexivity; try memfin; lia. }
    assert (Ak : in_dom (a3 6 3 2) dk) by (apply in_dom3; memfin).
    assert (Rk : a3 6 3 2 x = a3 6 3 2 y * a3 6 3 2 z) by (rewrite a3_x, a3_y, a3_z; lia).
    assert (Xk : mem 5 (dk x)) by (unfold dk; rewrite dom3_x; memfin).
    destruct (mul07_x y z dk (a3 6 3 2) 5 ltac:(auto) ltac:(auto) ltac:(auto) Ak Rk Xk Mk) as [N M].
    exact (not_best _ dk _ 5 (fun a Ha => rel_mul a (or_introl Ha)) (or_intror dk_sol) N M).
  - (* I^2007, y constant (the first factor is [z]) *)
    assert (Mk : mem 5 (imul (dk z) (dk y))).
    { unfold dk. rewrite dom3_y, dom3_z.
      apply (mem_imul_wit _ _ _ 2 2 2 6); try reflexivity; try memfin; lia. }
    assert (Ak : in_dom (a3 6 3 2) dk) by (apply in_dom3; memfin).
    assert (Rk : a3 6 3 2 x = a3 6 3 2 z * a3 6 3 2 y) by (rewrite a3_x, a3_y, a3_z; lia).
    assert (Xk : mem 5 (dk x)) by (unfold dk; rewrite dom3_x; memfin).
    destruct (mul07_x z y dk (a3 6 3 2) 5 ltac:(auto) ltac:(auto) ltac:(auto) Ak Rk Xk Mk) as [N M].
    exact (not_best _ dk _ 5 (fun a Ha => rel_mul a (or_intror Ha)) (or_intror dk_sol) N M).
Qed.


(** *** The two orders of the division propagators in [I^2026] are incomparable. *)
Lemma dc_keep : in_dom (a3 3 1 2) (prop_mul26 x y z dc).
Proof.
  assert (C0 : in_dom (a3 0 0 2) dc) by (apply in_dom3; memfin).
  assert (C1 : in_dom (a3 3 2 2) dc) by (apply in_dom3; memfin).
  assert (C2 : in_dom (a3 2 1 2) dc) by (apply in_dom3; memfin).
  assert (Cyz : forall v, 0 <= v <= 3 -> mem v (imul (dc y) (dc z))).
  { intros v Hv. unfold dc. rewrite dom3_y, dom3_z.
    apply (mem_imul_wit _ _ _ 0 2 3 2); try reflexivity; try memfin; lia. }
  set (I := imul (dc y) (dc z)).
  assert (H0 : in_dom (a3 0 0 2) (upd dc x (imeet (dc x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Cyz; lia).
  assert (H1 : in_dom (a3 3 2 2) (upd dc x (imeet (dc x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Cyz; lia).
  assert (H2 : in_dom (a3 2 1 2) (upd dc x (imeet (dc x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Cyz; lia).
  rewrite mul26_eq by exact (isbot_d1 _ _ _ H0). fold I.
  set (d1 := upd dc x (imeet (dc x) I)) in *.
  unfold mul26_y. unfold cond_step at 1.
  rewrite (notin_d1 d1 dc I (Fin 2, Fin 2) z eq_refl ltac:(auto) (dom3_z _ _ _) eq_refl), orb_true_r. cbv beta iota.
  destruct (cdiv_fdiv_keep y z d1 (a3 0 0 2) (a3 3 2 2) (a3 2 1 2) (a3 3 1 2)) as [D0 D1];
    auto; try relc; try coords.
  unfold mul26_z, cond_step. rewrite (notin_a _ _ x D0 (a3_x _ _ _)), (notin_a _ _ y D0 (a3_y _ _ _)).
  cbv beta iota. exact D1.
Qed.

Lemma df_keep : in_dom (a3 (-6) (-1) 4) (prop_mul26f x y z df).
Proof.
  assert (F0 : in_dom (a3 0 0 4) df) by (apply in_dom3; memfin).
  assert (F1 : in_dom (a3 (-6) (-2) 4) df) by (apply in_dom3; memfin).
  assert (F2 : in_dom (a3 (-4) (-1) 4) df) by (apply in_dom3; memfin).
  assert (Fyz : forall v, -6 <= v <= 0 -> mem v (imul (df y) (df z))).
  { intros v Hv. unfold df. rewrite dom3_y, dom3_z.
    apply (mem_imul_wit _ _ _ (-6) 4 0 4); try reflexivity; try memfin; lia. }
  set (I := imul (df y) (df z)).
  assert (H0 : in_dom (a3 0 0 4) (upd df x (imeet (df x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Fyz; lia).
  assert (H1 : in_dom (a3 (-6) (-2) 4) (upd df x (imeet (df x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Fyz; lia).
  assert (H2 : in_dom (a3 (-4) (-1) 4) (upd df x (imeet (df x) I))) by (apply in_upd_x; auto; rewrite a3_x; apply Fyz; lia).
  unfold prop_mul26f. rewrite rfd_nb_eq by exact (isbot_d1 _ _ _ H0). fold I.
  set (d1 := upd df x (imeet (df x) I)) in *.
  unfold cond_step at 2.
  rewrite (notin_d1 d1 df I (Fin 4, Fin 4) z eq_refl ltac:(auto) (dom3_z _ _ _) eq_refl), orb_true_r. cbv beta iota.
  destruct (fdiv_cdiv_keep y z d1 (a3 0 0 4) (a3 (-6) (-2) 4) (a3 (-4) (-1) 4) (a3 (-6) (-1) 4))
    as [D0 D1]; auto; try relc; try coords.
  unfold cond_step. rewrite (notin_a _ _ x D0 (a3_x _ _ _)), (notin_a _ _ y D0 (a3_y _ _ _)).
  cbv beta iota. exact D1.
Qed.

(** On [df], [I^2026] removes [x = -6]: [y = cdiv(x, 4)] gives [y >= -1],
    then [y = fdiv(-6, 4) = -2] is excluded. *)
Lemma mul26_prunes_df (v : Z) : isbotI (prop_mul26 x y z df) = false ->
  mem v (prop_mul26 x y z df x) -> -6 < v.
Proof.
  intros N Hv.
  destruct (isbot (imeet (df x) (imul (df y) (df z)))) eqn:E1.
  { unfold prop_mul26 in N. rewrite (rfd_bot df x _ _ E1) in N. discriminate. }
  rewrite mul26_eq in N, Hv by exact E1.
  set (d1 := upd df x (imeet (df x) (imul (df y) (df z)))) in *.
  assert (Ey : mul26_y x y z d1 = prop_fdiv y x z (prop_cdiv y x z d1)).
  { unfold mul26_y, cond_step.
    rewrite (notin_d1 d1 df (imul (df y) (df z)) (Fin 4, Fin 4) z eq_refl ltac:(auto) (dom3_z _ _ _) eq_refl),
      orb_true_r. reflexivity. }
  rewrite Ey in N, Hv.
  set (C := prop_cdiv y x z d1) in *. set (D2 := prop_fdiv y x z C) in *.
  assert (Rz : leI (mul26_z x y z D2) D2).
  { unfold mul26_z. apply cond_step_red. intros d0.
    eapply leI_trans; [apply fdiv_red|apply cdiv_red]; congruence. }
  assert (N2 := leI_nb _ _ Rz N). assert (Hv2 := leI_sub _ _ x v Rz N Hv).
  assert (Rf : leI D2 C) by (apply fdiv_red; congruence).
  assert (Rc : leI C d1) by (apply cdiv_red; congruence).
  assert (NC := leI_nb _ _ Rf N2).
  assert (In1 : forall a, in_dom a d1 -> in_dom a df) by (intros a; apply leI_in_dom, leI_upd_meet).
  destruct (fdiv_comp y x z C x v ltac:(congruence) ltac:(congruence) ltac:(congruence) N2 Hv2)
    as [[a [Ha [[Ha0 Hay] La]]] _].
  assert (Had := In1 _ (leI_in_dom _ _ _ Rc Ha)).
  pose proof (Had x) as Ax. pose proof (Had z) as Az. unfold df in Ax, Az.
  rewrite dom3_x, mem_fin in Ax. rewrite dom3_z, mem_fin in Az.
  destruct (Z_lt_le_dec (-6) v) as [Hlt|Hle]; auto. exfalso.
  assert (Ex : a x = -6) by lia. assert (Ez : a z = 4) by lia.
  assert (Ey2 : a y = -2) by (rewrite Hay, Ex, Ez; reflexivity).
  assert (M2 : mem (-2) (C y)) by (rewrite <- Ey2; apply Ha).
  destruct (cdiv_comp y x z d1 y (-2) ltac:(congruence) ltac:(congruence) ltac:(congruence) NC M2)
    as [[b [Hb [[Hb0 Hby] Lb]]] _].
  assert (Hbd := In1 _ Hb). pose proof (Hbd x) as Bx. pose proof (Hbd z) as Bz. unfold df in Bx, Bz.
  rewrite dom3_x, mem_fin in Bx. rewrite dom3_z, mem_fin in Bz.
  assert (Bz4 : b z = 4) by lia. rewrite Bz4 in Hby. unfold ceil_div in Hby.
  pose proof (Z.mul_div_le (- b x) 4 ltac:(lia)). lia.
Qed.

(** On [dc], the C++ order removes [x = 3]: [y = fdiv(x, 2)] gives [y <= 1],
    then [y = cdiv(3, 2) = 2] is excluded. *)
Lemma mul26f_prunes_dc (v : Z) : isbotI (prop_mul26f x y z dc) = false ->
  mem v (prop_mul26f x y z dc x) -> v < 3.
Proof.
  intros N Hv. unfold prop_mul26f in N, Hv.
  destruct (isbot (imeet (dc x) (imul (dc y) (dc z)))) eqn:E1.
  { rewrite (rfd_bot dc x _ _ E1) in N. discriminate. }
  rewrite rfd_nb_eq in N, Hv by exact E1. cbv beta in N, Hv.
  set (d1 := upd dc x (imeet (dc x) (imul (dc y) (dc z)))) in *.
  assert (Ey : cond_step (fun d => notin 0 (d x) || notin 0 (d z))
                 (fun d => prop_cdiv y x z (prop_fdiv y x z d)) d1 = prop_cdiv y x z (prop_fdiv y x z d1)).
  { unfold cond_step.
    rewrite (notin_d1 d1 dc (imul (dc y) (dc z)) (Fin 2, Fin 2) z eq_refl ltac:(auto) (dom3_z _ _ _) eq_refl),
      orb_true_r. reflexivity. }
  rewrite Ey in N, Hv.
  set (C := prop_fdiv y x z d1) in *. set (D2 := prop_cdiv y x z C) in *.
  assert (Rz : leI (cond_step (fun d => notin 0 (d x) || notin 0 (d y))
                      (fun d => prop_cdiv z x y (prop_fdiv z x y d)) D2) D2).
  { apply cond_step_red. intros d0. eapply leI_trans; [apply cdiv_red|apply fdiv_red]; congruence. }
  assert (N2 := leI_nb _ _ Rz N). assert (Hv2 := leI_sub _ _ x v Rz N Hv).
  assert (Rc : leI D2 C) by (apply cdiv_red; congruence).
  assert (Rf : leI C d1) by (apply fdiv_red; congruence).
  assert (NC := leI_nb _ _ Rc N2).
  assert (In1 : forall a, in_dom a d1 -> in_dom a dc) by (intros a; apply leI_in_dom, leI_upd_meet).
  destruct (cdiv_comp y x z C x v ltac:(congruence) ltac:(congruence) ltac:(congruence) N2 Hv2)
    as [_ [a [Ha [[Ha0 Hay] La]]]].
  assert (Had := In1 _ (leI_in_dom _ _ _ Rf Ha)).
  pose proof (Had x) as Ax. pose proof (Had z) as Az. unfold dc in Ax, Az.
  rewrite dom3_x, mem_fin in Ax. rewrite dom3_z, mem_fin in Az.
  destruct (Z_lt_le_dec v 3) as [Hlt|Hle]; auto. exfalso.
  assert (Ex : a x = 3) by lia. assert (Ez : a z = 2) by lia.
  assert (Ey2 : a y = 2) by (rewrite Hay, Ex, Ez; reflexivity).
  assert (M2 : mem 2 (C y)) by (rewrite <- Ey2; apply Ha).
  destruct (fdiv_comp y x z d1 y 2 ltac:(congruence) ltac:(congruence) ltac:(congruence) NC M2)
    as [_ [b [Hb [[Hb0 Hby] Lb]]]].
  assert (Hbd := In1 _ Hb). pose proof (Hbd x) as Bx. pose proof (Hbd z) as Bz. unfold dc in Bx, Bz.
  rewrite dom3_x, mem_fin in Bx. rewrite dom3_z, mem_fin in Bz.
  assert (Bz2 : b z = 2) by lia. rewrite Bz2 in Hby. unfold floor_div in Hby.
  pose proof (Z.mul_div_le (b x) 2 ltac:(lia)). lia.
Qed.

(** Neither order is pointwise stronger than the other: [fdiv] before
    [cdiv] (C++ [zmul_precise]) keeps [x = -6] on [df] where [cdiv]
    before [fdiv] removes it, and conversely for [x = 3] on [dc]. *)
Theorem mul26_orders_incomparable :
  ~ (forall d, leI (prop_mul26f x y z d) (prop_mul26 x y z d)) /\
  ~ (forall d, leI (prop_mul26 x y z d) (prop_mul26f x y z d)).
Proof.
  split; intros H.
  - assert (K := df_keep). pose proof (K x) as Kx. rewrite a3_x in Kx.
    apply (not_leI (prop_mul26f x y z df) (prop_mul26 x y z df) x (-6) (in_dom_nb _ _ K) Kx); [|apply H].
    intros N Hm. pose proof (mul26_prunes_df (-6) N Hm). lia.
  - assert (K := dc_keep). pose proof (K x) as Kx. rewrite a3_x in Kx.
    apply (not_leI (prop_mul26 x y z dc) (prop_mul26f x y z dc) x 3 (in_dom_nb _ _ K) Kx); [|apply H].
    intros N Hm. pose proof (mul26f_prunes_dc 3 N Hm). lia.
Qed.

End MulCex.

(** *** The C++ [zmul] is best when [y] or [z] is a constant. *)

Lemma cdiv_mul_pos (t c : Z) : 0 < c -> t <= ceil_div t c * c.
Proof. intros H. unfold ceil_div. pose proof (Z.mul_div_le (- t) c H). nia. Qed.

Lemma fdiv_mul_pos (t c : Z) : 0 < c -> floor_div t c * c <= t.
Proof. intros H. unfold floor_div. pose proof (Z.mul_div_le t c H). nia. Qed.

Lemma div_neg_ge (a b : Z) : b < 0 -> a <= b * (a / b).
Proof. intros H. pose proof (Z.div_mod a b ltac:(lia)). pose proof (Z.mod_neg_bound a b H). lia. Qed.

Lemma cdiv_mul_neg (t c : Z) : c < 0 -> ceil_div t c * c <= t.
Proof. intros H. unfold ceil_div. pose proof (div_neg_ge (- t) c H). nia. Qed.

Lemma fdiv_mul_neg (t c : Z) : c < 0 -> t <= floor_div t c * c.
Proof. intros H. unfold floor_div. pose proof (div_neg_ge t c H). nia. Qed.

(** [mulback(X1, K)] with [K] the constant [c <> 0] is exact on [V] when
    every [t] in [X1] is between two products [u * c] with [u] in [V]. *)
Lemma mb_exact (X1 V K : itv) (c v : Z) : c <> 0 -> (forall t, mem t K -> t = c) ->
  (forall t, mem t X1 -> (exists u, mem u V /\ u * c <= t) /\ (exists u, mem u V /\ t <= u * c)) ->
  mem v V -> Mset X1 K v ->
  (exists u, mem u V /\ mem (u * c) X1 /\ u <= v) /\ (exists u, mem u V /\ mem (u * c) X1 /\ v <= u).
Proof.
  intros Hc HK HX Hv [[t1 [z1 [Ht1 [Hz1 [_ H1]]]]] [t2 [z2 [Ht2 [Hz2 [_ H2]]]]]].
  apply HK in Hz1. apply HK in Hz2. subst z1 z2.
  destruct (HX t1 Ht1) as [[ya [Hya Ha]] [yb [Hyb Hb]]].
  destruct (HX t2 Ht2) as [[ya' [Hya' Ha']] [yb' [Hyb' Hb']]].
  destruct (Z_lt_ge_dec 0 c) as [Hp|Hn].
  - pose proof (cdiv_mul_pos t1 c Hp). pose proof (fdiv_mul_pos t2 c Hp). split.
    + exists (ceil_div t1 c). split; [|split; [|lia]].
      * apply (mem_conv ya v); auto; nia.
      * apply (mem_conv t1 t2); auto; nia.
    + exists (floor_div t2 c). split; [|split; [|lia]].
      * apply (mem_conv v yb'); auto; nia.
      * apply (mem_conv t1 t2); auto; nia.
  - assert (Hn' : c < 0) by lia.
    pose proof (cdiv_mul_neg t1 c Hn'). pose proof (fdiv_mul_neg t2 c Hn'). split.
    + exists (ceil_div t1 c). split; [|split; [|lia]].
      * apply (mem_conv yb v); auto; nia.
      * apply (mem_conv t2 t1); auto; nia.
    + exists (floor_div t2 c). split; [|split; [|lia]].
      * apply (mem_conv v ya'); auto; nia.
      * apply (mem_conv t2 t1); auto; nia.
Qed.

(** The refinement of the non-constant factor [V] by [mulback(X1, K)] is exact. *)
Lemma vstep (X1 V K : itv) (c v : Z) : (forall t, mem t K -> t = c) ->
  isbot X1 = false -> isbot K = false ->
  (forall t, mem t X1 -> (exists u, mem u V /\ u * c <= t) /\ (exists u, mem u V /\ t <= u * c)) ->
  mem v V -> mem v (mulback X1 K) ->
  (exists u, mem u V /\ mem (u * c) X1 /\ u <= v) /\ (exists u, mem u V /\ mem (u * c) X1 /\ v <= u).
Proof.
  intros HK N1 NK HX Hv Hm. apply mem_mulback in Hm; auto.
  destruct (Z.eq_dec c 0) as [->|Hc].
  - assert (H0 : mem 0 X1).
    { apply isbot_false_iff in N1. destruct N1 as [t Ht].
      destruct (HX t Ht) as [[u [_ Hu]] [u' [_ Hu']]]. replace 0 with t by lia. exact Ht. }
    split; exists v; (split; [auto|split; [rewrite Z.mul_0_r; auto|lia]]).
  - destruct Hm as [[_ H0]|Hm]; [apply HK in H0; lia|].
    apply (mb_exact X1 V K c v); auto.
Qed.

(** The last refinement of [x] by [y * z] keeps the hull of [u * c] over the solutions. *)
Lemma x_hull (IV IK : itv) (c v : Z) (G : Z -> Prop) : (forall t, mem t IK -> t = c) ->
  isbot IV = false -> isbot IK = false ->
  (forall u0, mem u0 IV -> (exists u, G u /\ u <= u0) /\ (exists u, G u /\ u0 <= u)) ->
  mem v (imul IV IK) \/ mem v (imul IK IV) ->
  (exists u, G u /\ u * c <= v) /\ (exists u, G u /\ v <= u * c).
Proof.
  intros HK NV NK KV Hv.
  assert (W : exists u1 u2, mem u1 IV /\ mem u2 IV /\ u1 * c <= v /\ v <= u2 * c).
  { destruct Hv as [Hv|Hv]; apply imul_mem in Hv; auto;
      destruct Hv as [[p1 [q1 [Hp1 [Hq1 H1]]]] [p2 [q2 [Hp2 [Hq2 H2]]]]].
    - apply HK in Hq1. apply HK in Hq2. rewrite Hq1 in H1. rewrite Hq2 in H2.
      exists p1, p2. auto.
    - apply HK in Hp1. apply HK in Hp2. rewrite Hp1 in H1. rewrite Hp2 in H2.
      exists q1, q2. split; [|split; [|split]]; auto; nia. }
  destruct W as [u1 [u2 [H1 [H2 [L1 L2]]]]].
  destruct (KV u1 H1) as [[a [Ga Ha]] [b [Gb Hb]]].
  destruct (KV u2 H2) as [[a' [Ga' Ha']] [b' [Gb' Hb']]].
  destruct (Z_le_gt_dec 0 c).
  - split; [exists a|exists b']; split; auto; nia.
  - split; [exists b|exists a']; split; auto; nia.
Qed.

Lemma mem_meet_l (v : Z) (i j : itv) : mem v (imeet i j) -> mem v i.
Proof. rewrite mem_meet. tauto. Qed.

Lemma mem_meet_r (v : Z) (i j : itv) : mem v (imeet i j) -> mem v j.
Proof. rewrite mem_meet. tauto. Qed.

Lemma isbot_meet_l (i j : itv) : isbot (imeet i j) = false -> isbot i = false.
Proof.
  rewrite !isbot_false_iff. intros [v Hv]. exists v. eapply mem_meet_l; eauto.
Qed.

(** The C++ [zmul] ([I^2007] followed by [x <- x meet y * z]) is the best
    propagator of [x = y * z] on every domain where [y] or [z] has a single
    value [c]. *)
Theorem mul_const_best (x y z : X) (c : Z) : x <> y -> x <> z -> y <> z -> forall d,
  (forall t, mem t (d y) -> t = c) \/ (forall t, mem t (d z) -> t = c) ->
  eqvI (prop_mulcpp x y z d) (best_I (mkC x OMul y z) d).
Proof.
  intros Hxy Hxz Hyz d Hc.
  destruct (claim_20_mul07 x y z Hxy Hxz Hyz) as [S _].
  assert (S0 : forall a, in_dom a d -> a x = a y * a z -> in_dom a (prop_mul07 x y z d)).
  { intros a Ha HR. exact (proj2 (sound_at_iff (rel (mkC x OMul y z)) d _) (S d) a Ha HR). }
  rewrite best_I_bestR. apply is_best_iff. unfold prop_mulcpp.
  set (e0 := prop_mul07 x y z d) in *.
  split.
  { intros a Ha HR. unfold rel in HR; cbn [cx cop cy cz rel_op] in HR.
    assert (A := S0 a Ha HR). apply rfd_sound; auto. rewrite HR. apply imul_sound; auto. }
  change (complete_at (R3 (fun u v w => u = v * w) x y z) d (rfd e0 x (imul (e0 y) (e0 z)) (fun d => d))).
  assert (Hred : leI (rfd e0 x (imul (e0 y) (e0 z)) (fun d => d)) d).
  { eapply leI_trans; [apply rfd_red; intros; apply leI_refl|]. unfold e0, prop_mul07. apply prop3_red. }
  intros He.
  destruct (isbot (imeet (e0 x) (imul (e0 y) (e0 z)))) eqn:E4.
  { exfalso. rewrite (rfd_bot _ _ _ _ E4) in He. discriminate. }
  assert (Hd := leI_nb _ _ Hred He).
  rewrite rfd_nb_eq in He, Hred |- * by exact E4. cbv beta in He, Hred |- *.
  assert (N0 : isbotI e0 = false).
  { rewrite isbotI_false in He |- *. intros w. destruct (X_eq_dec w x) as [->|Hw].
    - apply isbot_false_iff in E4. destruct E4 as [v Hv]. apply isbot_false_iff. exists v.
      eapply mem_meet_l; eauto.
    - specialize (He w). rewrite upd_neq in He by auto. exact He. }
  destruct (prop3_spec x _ y _ z _ d Hxy Hxz Hyz N0)
    as [I1 [I2 [I3 [D1 [D2 [D3 [N1 [N2 [N3 [Ex [Ey [Ez Ho]]]]]]]]]]]].
  assert (Ex' : e0 x = I1) by exact Ex. assert (Ey' : e0 y = I2) by exact Ey.
  assert (Ez' : e0 z = I3) by exact Ez.
  assert (Ho' : forall w, w <> x -> w <> y -> w <> z -> e0 w = d w) by exact Ho.
  cbv beta in D1, D2, D3.
  rewrite upd_eq, (upd_neq d x z I1) in D2 by auto.
  rewrite (upd_neq (upd d x I1) y x I2) in D3 by auto. rewrite !upd_eq in D3.
  rewrite Ex', Ey', Ez' in E4, Hred, He |- *.
  set (I4 := imeet I1 (imul I2 I3)) in *.
  assert (NY : isbot (d y) = false) by (rewrite D2 in N2; eapply isbot_meet_l; eauto).
  assert (NZ : isbot (d z) = false) by (rewrite D3 in N3; eapply isbot_meet_l; eauto).
  assert (Hpick : forall i, isbot i = false -> exists v, mem v i) by (intros i; apply isbot_false_iff).
  (* Building a solution from [(vx, vy, vz)]. *)
  assert (Sol : forall vx vy vz, mem vx I1 -> mem vy (d y) -> mem vz (d z) -> vx = vy * vz ->
             exists a, in_dom a d /\ R3 (fun u v w => u = v * w) x y z a /\
                       a x = vx /\ a y = vy /\ a z = vz).
  { intros vx vy vz H1 H2 H3 H4. rewrite D1 in H1.
    apply (sol3 _ x y z d vx vy vz); auto. eapply mem_meet_l; eauto. }
  assert (Oth : isbotI (upd e0 x I4) = false -> forall w, w <> x -> w <> y -> w <> z -> upd e0 x I4 w = d w).
  { intros _ w H1 H2 H3. rewrite upd_neq by auto. apply Ho'; auto. }
  assert (HI2 : forall t, mem t I2 -> mem t (d y)) by (intros t Ht; rewrite D2 in Ht; eapply mem_meet_l; eauto).
  assert (HI3 : forall t, mem t I3 -> mem t (d z)) by (intros t Ht; rewrite D3 in Ht; eapply mem_meet_l; eauto).
  destruct Hc as [HY|HZ].
  - (* [y] constant: [I2] is [{c}] and [z] is refined exactly to [I3]. *)
    assert (HX1 : forall t, mem t I1 -> (exists u, mem u (d z) /\ u * c <= t) /\
                                            (exists u, mem u (d z) /\ t <= u * c))
           by (intros t Ht; rewrite D1 in Ht; apply mem_meet_r in Ht; apply imul_mem in Ht; auto;
               destruct Ht as [[p1 [q1 [Hp1 [Hq1 H1]]]] [p2 [q2 [Hp2 [Hq2 H2]]]]];
               apply HY in Hp1; apply HY in Hp2; rewrite Hp1 in H1; rewrite Hp2 in H2;
               split; [exists q1|exists q2]; split; auto; nia).
    assert (KV : forall v, mem v I3 ->
                  (exists u, (mem u (d z) /\ mem (u * c) I1) /\ u <= v) /\
                  (exists u, (mem u (d z) /\ mem (u * c) I1) /\ v <= u))
           by (intros v0 Hv0; rewrite D3 in Hv0; rewrite mem_meet in Hv0; destruct Hv0 as [Hv1 Hv2];
               destruct (vstep I1 (d z) I2 c v0 (fun t Ht => HY t (HI2 t Ht)) N1 N2 HX1 Hv1 Hv2)
                 as [[u [A [B C]]] [u' [A' [B' C']]]];
               split; [exists u|exists u']; auto).
    assert (Hcy : mem c (d y))
           by (destruct (Hpick _ NY) as [t Ht]; rewrite <- (HY t Ht); exact Ht).
    assert (G : forall u, mem u (d z) /\ mem (u * c) I1 ->
                  exists a, in_dom a d /\ R3 (fun u v w => u = v * w) x y z a /\
                            a x = u * c /\ a y = c /\ a z = u)
           by (intros u [Hu Huc]; apply Sol; auto; lia).
    revert He. refine (complete_at_intro _ x y z d _ Hred Oth _ _ _); intros _ v Hv;
      [rewrite upd_eq in Hv; unfold I4 in Hv; apply mem_meet_r in Hv
      |rewrite upd_neq, Ey' in Hv by auto|rewrite upd_neq, Ez' in Hv by auto].
    + destruct (x_hull I3 I2 c v (fun u => mem u (d z) /\ mem (u * c) I1)
                  (fun t Ht => HY t (HI2 t Ht)) N3 N2 KV (or_intror Hv)) as [[u [Gu Hu]] [u' [Gu' Hu']]].
      destruct (G u Gu) as [a [Ha [HR [Ax _]]]]. destruct (G u' Gu') as [a' [Ha' [HR' [Ax' _]]]].
      split; [exists a|exists a']; (split; [auto|split; [auto|lia]]).
    + assert (E : v = c) by (apply HY, HI2, Hv).
      destruct (Hpick _ N3) as [t Ht]. destruct (KV t Ht) as [[u [Gu _]] _].
      destruct (G u Gu) as [a [Ha [HR [_ [Ay _]]]]].
      split; exists a; (split; [auto|split; [auto|lia]]).
    + destruct (KV v Hv) as [[u [Gu Hu]] [u' [Gu' Hu']]].
      destruct (G u Gu) as [a [Ha [HR [_ [_ Az]]]]]. destruct (G u' Gu') as [a' [Ha' [HR' [_ [_ Az']]]]].
      split; [exists a|exists a']; (split; [auto|split; [auto|lia]]).
  - (* [z] constant: [I3] is [{c}] and [y] is refined exactly to [I2]. *)
    assert (HX1 : forall t, mem t I1 -> (exists u, mem u (d y) /\ u * c <= t) /\
                                            (exists u, mem u (d y) /\ t <= u * c))
           by (intros t Ht; rewrite D1 in Ht; apply mem_meet_r in Ht; apply imul_mem in Ht; auto;
               destruct Ht as [[p1 [q1 [Hp1 [Hq1 H1]]]] [p2 [q2 [Hp2 [Hq2 H2]]]]];
               apply HZ in Hq1; apply HZ in Hq2; rewrite Hq1 in H1; rewrite Hq2 in H2;
               split; [exists p1|exists p2]; split; auto; nia).
    assert (KV : forall v, mem v I2 ->
                  (exists u, (mem u (d y) /\ mem (u * c) I1) /\ u <= v) /\
                  (exists u, (mem u (d y) /\ mem (u * c) I1) /\ v <= u))
           by (intros v0 Hv0; rewrite D2 in Hv0; rewrite mem_meet in Hv0; destruct Hv0 as [Hv1 Hv2];
               destruct (vstep I1 (d y) (d z) c v0 HZ N1 NZ HX1 Hv1 Hv2)
                 as [[u [A [B C]]] [u' [A' [B' C']]]];
               split; [exists u|exists u']; auto).
    assert (Hcz : mem c (d z))
           by (destruct (Hpick _ NZ) as [t Ht]; rewrite <- (HZ t Ht); exact Ht).
    assert (G : forall u, mem u (d y) /\ mem (u * c) I1 ->
                  exists a, in_dom a d /\ R3 (fun u v w => u = v * w) x y z a /\
                            a x = u * c /\ a y = u /\ a z = c)
           by (intros u [Hu Huc]; apply Sol; auto).
    revert He. refine (complete_at_intro _ x y z d _ Hred Oth _ _ _); intros _ v Hv;
      [rewrite upd_eq in Hv; unfold I4 in Hv; apply mem_meet_r in Hv
      |rewrite upd_neq, Ey' in Hv by auto|rewrite upd_neq, Ez' in Hv by auto].
    + destruct (x_hull I2 I3 c v (fun u => mem u (d y) /\ mem (u * c) I1)
                  (fun t Ht => HZ t (HI3 t Ht)) N2 N3 KV (or_introl Hv)) as [[u [Gu Hu]] [u' [Gu' Hu']]].
      destruct (G u Gu) as [a [Ha [HR [Ax _]]]]. destruct (G u' Gu') as [a' [Ha' [HR' [Ax' _]]]].
      split; [exists a|exists a']; (split; [auto|split; [auto|lia]]).
    + destruct (KV v Hv) as [[u [Gu Hu]] [u' [Gu' Hu']]].
      destruct (G u Gu) as [a [Ha [HR [_ [Ay _]]]]]. destruct (G u' Gu') as [a' [Ha' [HR' [_ [Ay' _]]]]].
      split; [exists a|exists a']; (split; [auto|split; [auto|lia]]).
    + assert (E : v = c) by (apply HZ, HI3, Hv).
      destruct (Hpick _ N2) as [t Ht]. destruct (KV t Ht) as [[u [Gu _]] _].
      destruct (G u Gu) as [a [Ha [HR [_ [_ Az]]]]].
      split; exists a; (split; [auto|split; [auto|lia]]).
Qed.

(* ------------------------------------------------------------------ *)
(** ** [I^2026] with the C++ order ([fdiv] before [cdiv]): best cases *)

(** C++ [zmul_precise] followed by [x <- x meet y * z]. *)
Definition prop_mul26fp (x y z : X) (d : dom) : dom :=
  rfd (prop_mul26f x y z d) x (imul (prop_mul26f x y z d y) (prop_mul26f x y z d z)) (fun d => d).

Section MulMore.
Variables x y z : X.
Hypothesis Hxy : x <> y.
Hypothesis Hxz : x <> z.
Hypothesis Hyz : y <> z.

Definition Rm : Asn -> Prop := R3 (fun u v w => u = v * w) x y z.

Lemma mul26f_sound_at (d : dom) (a : Asn) :
  in_dom a d -> a x = a y * a z -> in_dom a (prop_mul26f x y z d).
Proof.
  intros Ha Hax. unfold prop_mul26f. apply rfd_sound; auto.
  { rewrite Hax. apply imul_sound; auto. }
  intros Ha1. set (d1 := upd d x (imeet (d x) (imul (d y) (d z)))) in *.
  assert (Ha2 : in_dom a (cond_step (fun d => notin 0 (d x) || notin 0 (d z))
                 (fun d => prop_cdiv y x z (prop_fdiv y x z d)) d1)).
  { unfold cond_step. destruct (notin 0 (d1 x) || notin 0 (d1 z)) eqn:Ec; auto.
    assert (Hz : a z <> 0).
    { intros Hz0. apply orb_true_iff in Ec. destruct Ec as [Ec|Ec]; apply notin_spec in Ec;
        apply Ec; [replace 0 with (a x) by lia|rewrite <- Hz0]; apply Ha1. }
    destruct (proj1 (claim_18_mul_cdiv_fdiv (a x) (a y) (a z) Hz) Hax) as [Hc Hf].
    apply (proj1 (prop_cdiv_best y x z _ (not_eq_sym Hxy) Hyz Hxz)); [|split; auto].
    apply (proj1 (prop_fdiv_best y x z _ (not_eq_sym Hxy) Hyz Hxz)); [auto|split; auto]. }
  set (d2 := cond_step _ _ d1) in *. unfold cond_step at 1.
  destruct (notin 0 (d2 x) || notin 0 (d2 y)) eqn:Ec; auto.
  assert (Hy : a y <> 0).
  { intros Hy0. apply orb_true_iff in Ec. destruct Ec as [Ec|Ec]; apply notin_spec in Ec;
      apply Ec; [replace 0 with (a x) by lia|rewrite <- Hy0]; apply Ha2. }
  assert (Hax' : a x = a z * a y) by lia.
  destruct (proj1 (claim_18_mul_cdiv_fdiv (a x) (a z) (a y) Hy) Hax') as [Hc Hf].
  apply (proj1 (prop_cdiv_best z x y _ (not_eq_sym Hxz) (not_eq_sym Hyz) Hxy)); [|split; auto].
  apply (proj1 (prop_fdiv_best z x y _ (not_eq_sym Hxz) (not_eq_sym Hyz) Hxy)); [auto|split; auto].
Qed.

Lemma hs_of (d : dom) (w : X) (v : Z) (a a' : Asn) : in_dom a d -> Rm a -> a w <= v ->
  in_dom a' d -> Rm a' -> v <= a' w -> hull_sol Rm d w v.
Proof. intros. split; [exists a|exists a']; auto. Qed.

Lemma hull_other (d : dom) (w : X) (v : Z) : w <> x -> w <> y -> w <> z -> mem v (d w) ->
  (exists a, in_dom a d /\ Rm a) -> hull_sol Rm d w v.
Proof.
  intros H1 H2 H3 Hv [a [Ha HR]]. apply (hull_of_sol _ _ _ _ (asn_upd a w v)).
  - intros u. unfold asn_upd. destruct (X_eq_dec u w); subst; auto.
  - unfold Rm, R3, asn_upd in *. destruct (X_eq_dec x w); [congruence|].
    destruct (X_eq_dec y w); [congruence|]. destruct (X_eq_dec z w); [congruence|]. exact HR.
  - unfold asn_upd. destruct (X_eq_dec w w); congruence.
Qed.

(** A solution from values of [x], of the factor [b] and of the factor [o]. *)
Lemma sol_bo (b o : X) (d : dom) (vx vb vo : Z) : (b = y /\ o = z) \/ (b = z /\ o = y) ->
  isbotI d = false -> mem vx (d x) -> mem vb (d b) -> mem vo (d o) -> vx = vb * vo ->
  exists a, in_dom a d /\ Rm a /\ a x = vx /\ a b = vb /\ a o = vo.
Proof.
  intros [[-> ->]|[-> ->]] Hd Hx Hb Ho E.
  - destruct (sol3 (fun u v w => u = v * w) x y z d vx vb vo) as [a [Ha [HR [E1 [E2 E3]]]]]; auto.
    exists a. unfold Rm. auto.
  - destruct (sol3 (fun u v w => u = v * w) x y z d vx vo vb) as [a [Ha [HR [E1 [E2 E3]]]]]; auto.
    + cbv beta. lia.
    + exists a. unfold Rm. auto.
Qed.

Lemma fdiv_eq1 (a b : Z) : b <> 0 -> floor_div a b = 1 ->
  (0 < b -> b <= a < 2 * b) /\ (b < 0 -> 2 * b < a <= b).
Proof.
  intros Hb E. unfold floor_div in E. pose proof (Z.div_mod a b Hb) as D. rewrite E in D.
  split; intros Hs.
  - pose proof (Z.mod_pos_bound a b Hs). lia.
  - pose proof (Z.mod_neg_bound a b Hs). lia.
Qed.

Lemma cdiv_ge1_pos (a b : Z) : 0 < b -> 0 < a -> 1 <= ceil_div a b.
Proof. intros Hb Ha. pose proof (cdiv_mul_pos a b Hb). nia. Qed.

Lemma cdiv_ge1_neg (a b : Z) : b < 0 -> a < 0 -> 1 <= ceil_div a b.
Proof. intros Hb Ha. pose proof (cdiv_mul_neg a b Hb). nia. Qed.

Lemma one_sign (Q : itv) (s t : Z) : ~ mem 0 Q -> mem s Q -> mem t Q ->
  (0 < s -> 0 < t) /\ (s < 0 -> t < 0).
Proof.
  intros H0 Hs Ht. split; intros Hs0.
  - destruct (Z_lt_le_dec 0 t); auto. exfalso. apply H0. apply (mem_conv t s); auto; lia.
  - destruct (Z_lt_le_dec t 0); auto. exfalso. apply H0. apply (mem_conv s t); auto; lia.
Qed.

(** If [o] is pseudo-Boolean, every solution of [b = fdiv(x, o)] has
    [o = 1] and [b = x], hence is a solution of [x = b * o]. *)
Lemma run_best (b o : X) (d E e : dom) : (b = y /\ o = z) \/ (b = z /\ o = y) ->
  (forall a, in_dom a E -> in_dom a d) -> (forall t, mem t (E o) -> 0 <= t <= 1) ->
  leI e (prop_fdiv b x o E) -> isbotI e = false -> forall w v, mem v (e w) -> hull_sol Rm d w v.
Proof.
  intros HBO HE Ho He N w v Hv.
  assert (Hbx : b <> x) by (destruct HBO as [[-> ->]|[-> ->]]; auto).
  assert (Hbo : b <> o) by (destruct HBO as [[-> ->]|[-> ->]]; auto).
  assert (Hxo : x <> o) by (destruct HBO as [[-> ->]|[-> ->]]; auto).
  assert (N' := leI_nb _ _ He N).
  destruct (fdiv_comp b x o E w v Hbx Hbo Hxo N' (leI_sub _ _ w v He N Hv))
    as [[a [Ha [Ra La]]] [a' [Ha' [Ra' La']]]].
  assert (M : forall c, in_dom c E -> c o <> 0 /\ c b = floor_div (c x) (c o) -> Rm c).
  { intros c Hc [Hc0 Hcb]. pose proof (Ho _ (Hc o)) as Ho1. assert (E1 : c o = 1) by lia.
    rewrite E1 in Hcb. unfold floor_div in Hcb. rewrite Z.div_1_r in Hcb. unfold Rm, R3.
    destruct HBO as [[-> ->]|[-> ->]]; rewrite E1; lia. }
  exact (hs_of d w v a a' (HE _ Ha) (M _ Ha Ra) La (HE _ Ha') (M _ Ha' Ra') La').
Qed.

(** [0] in [x], [y] and [z] with a pseudo-Boolean factor: the domain
    after [x <- x meet y * z] is already the best one. *)
Lemma zero_best (b o : X) (d e : dom) : (b = y /\ o = z) \/ (b = z /\ o = y) ->
  (forall t, mem t (d b) -> 0 <= t <= 1) -> mem 0 (d y) -> mem 0 (d z) ->
  mem 0 (imeet (d x) (imul (d y) (d z))) ->
  leI e (upd d x (imeet (d x) (imul (d y) (d z)))) -> isbotI e = false ->
  forall w v, mem v (e w) -> hull_sol Rm d w v.
Proof.
  intros HBO Hb Y0 Z0 X1 He N w v Hv.
  assert (N1 := leI_nb _ _ He N). assert (Hd := leI_nb _ _ (leI_upd_meet d x _) N1).
  assert (X0 : mem 0 (d x)) by (apply mem_meet in X1; tauto).
  assert (Hv1 := leI_sub _ _ w v He N Hv).
  assert (Sol : forall vx vy vz, mem vx (d x) -> mem vy (d y) -> mem vz (d z) -> vx = vy * vz ->
            exists a, in_dom a d /\ Rm a /\ a x = vx /\ a y = vy /\ a z = vz).
  { intros vx vy vz H1 H2 H3 H4.
    destruct (sol3 (fun u v w => u = v * w) x y z d vx vy vz) as [a [Ha [HR [E1 [E2 E3]]]]]; auto.
    exists a. unfold Rm. auto. }
  destruct (Sol 0 0 0 X0 Y0 Z0 ltac:(lia)) as [a0 [Ha0 [R0 [Ax0 [Ay0 Az0]]]]].
  destruct (X_eq_dec w x) as [->|Hwx]; [|destruct (X_eq_dec w y) as [->|Hwy];
    [|destruct (X_eq_dec w z) as [->|Hwz]]].
  - rewrite upd_eq in Hv1. apply mem_meet in Hv1. destruct Hv1 as [Hvx Hvm].
    assert (NY : isbot (d y) = false) by (apply isbot_false_iff; eauto).
    assert (NZ : isbot (d z) = false) by (apply isbot_false_iff; eauto).
    apply imul_mem in Hvm; auto. destruct Hvm as [[y1 [z1 [Hy1 [Hz1 L1]]]] [y2 [z2 [Hy2 [Hz2 L2]]]]].
    destruct (Z_lt_le_dec 0 v) as [Pv|Pv]; [|destruct (Z_lt_le_dec v 0) as [Nv|Nv]].
    + assert (Sv : exists a, in_dom a d /\ Rm a /\ v <= a x).
      { destruct HBO as [[-> ->]|[-> ->]].
        - pose proof (Hb _ Hy2). assert (E : y2 = 1) by (destruct (Z.eq_dec y2 0) as [E0|]; [rewrite E0 in *; lia|lia]). rewrite E in Hy2, L2.
          assert (Hvz : mem v (d z)) by (apply (mem_conv 0 z2); auto; lia).
          destruct (Sol v 1 v Hvx Hy2 Hvz ltac:(lia)) as [a [Ha [HR [Ax _]]]].
          exists a. split; auto. split; auto. lia.
        - pose proof (Hb _ Hz2). assert (E : z2 = 1) by (destruct (Z.eq_dec z2 0) as [E0|]; [rewrite E0 in *; lia|lia]). rewrite E in Hz2, L2.
          assert (Hvy : mem v (d y)) by (apply (mem_conv 0 y2); auto; lia).
          destruct (Sol v v 1 Hvx Hvy Hz2 ltac:(lia)) as [a [Ha [HR [Ax _]]]].
          exists a. split; auto. split; auto. lia. }
      destruct Sv as [a [Ha [HR Ax]]]. apply (hs_of _ _ _ a0 a); auto; lia.
    + assert (Sv : exists a, in_dom a d /\ Rm a /\ a x <= v).
      { destruct HBO as [[-> ->]|[-> ->]].
        - pose proof (Hb _ Hy1). assert (E : y1 = 1) by (destruct (Z.eq_dec y1 0) as [E0|]; [rewrite E0 in *; lia|lia]). rewrite E in Hy1, L1.
          assert (Hvz : mem v (d z)) by (apply (mem_conv z1 0); auto; lia).
          destruct (Sol v 1 v Hvx Hy1 Hvz ltac:(lia)) as [a [Ha [HR [Ax _]]]].
          exists a. split; auto. split; auto. lia.
        - pose proof (Hb _ Hz1). assert (E : z1 = 1) by (destruct (Z.eq_dec z1 0) as [E0|]; [rewrite E0 in *; lia|lia]). rewrite E in Hz1, L1.
          assert (Hvy : mem v (d y)) by (apply (mem_conv y1 0); auto; lia).
          destruct (Sol v v 1 Hvx Hvy Hz1 ltac:(lia)) as [a [Ha [HR [Ax _]]]].
          exists a. split; auto. split; auto. lia. }
      destruct Sv as [a [Ha [HR Ax]]]. apply (hs_of _ _ _ a a0); auto; lia.
    + apply (hs_of _ _ _ a0 a0); auto; lia.
  - rewrite upd_neq in Hv1 by auto.
    destruct (Sol 0 v 0 X0 Hv1 Z0 ltac:(lia)) as [a [Ha [HR [_ [Ay _]]]]].
    apply (hs_of _ _ _ a a); auto; lia.
  - rewrite upd_neq in Hv1 by auto.
    destruct (Sol 0 0 v X0 Y0 Hv1 ltac:(lia)) as [a [Ha [HR [_ [_ Az]]]]].
    apply (hs_of _ _ _ a a); auto; lia.
  - rewrite upd_neq in Hv1 by auto. apply hull_other; auto. exists a0. auto.
Qed.

(** [0] in [x] and in the pseudo-Boolean factor [b], but not in [o]: the
    best [b = fdiv(x, o)] then [b = cdiv(x, o)] give the best domain. *)
Lemma hard_best (b o : X) (d e : dom) : (b = y /\ o = z) \/ (b = z /\ o = y) ->
  (forall t, mem t (d b) -> 0 <= t <= 1) -> mem 0 (d b) -> ~ mem 0 (d o) ->
  mem 0 (imeet (d x) (imul (d y) (d z))) ->
  leI e (prop_cdiv b x o (prop_fdiv b x o (upd d x (imeet (d x) (imul (d y) (d z)))))) ->
  isbotI e = false -> forall w v, mem v (e w) -> hull_sol Rm d w v.
Proof.
  intros HBO Hb B0 O0 X1 He N w v Hv.
  assert (Hbx : b <> x) by (destruct HBO as [[-> ->]|[-> ->]]; auto).
  assert (Hbo : b <> o) by (destruct HBO as [[-> ->]|[-> ->]]; auto).
  assert (Hxo : x <> o) by (destruct HBO as [[-> ->]|[-> ->]]; auto).
  set (I := imul (d y) (d z)) in *.
  set (d1 := upd d x (imeet (d x) I)) in *.
  set (D1 := prop_fdiv b x o d1) in *.
  set (D2 := prop_cdiv b x o D1) in *.
  assert (R1 : leI D1 d1) by (apply fdiv_red; auto).
  assert (R2 : leI D2 D1) by (apply cdiv_red; auto).
  assert (N2 := leI_nb _ _ He N). assert (N1 := leI_nb _ _ R2 N2). assert (N0 := leI_nb _ _ R1 N1).
  assert (Nd := leI_nb _ _ (leI_upd_meet d x I) N0).
  assert (In1 : forall a, in_dom a d1 -> in_dom a d) by (intros a; apply leI_in_dom, leI_upd_meet).
  assert (InD1 : forall a, in_dom a D1 -> in_dom a d1) by (intros a; apply leI_in_dom; auto).
  assert (d1x : d1 x = imeet (d x) I) by apply upd_eq.
  assert (d1b : d1 b = d b) by (apply upd_neq; auto).
  assert (d1o : d1 o = d o) by (apply upd_neq; congruence).
  assert (X0 : mem 0 (d x)) by (apply mem_meet in X1; tauto).
  assert (Sol : forall vx vb vo, mem vx (d x) -> mem vb (d b) -> mem vo (d o) -> vx = vb * vo ->
            exists a, in_dom a d /\ Rm a /\ a x = vx /\ a b = vb /\ a o = vo)
    by (intros; apply sol_bo; auto).
  assert (NY : isbot (d y) = false) by (rewrite isbotI_false in Nd; auto).
  assert (NZ : isbot (d z) = false) by (rewrite isbotI_false in Nd; auto).
  assert (F1 : forall t, mem t (imeet (d x) I) ->
            (exists pb qo, mem pb (d b) /\ mem qo (d o) /\ pb * qo <= t) /\
            (exists pb qo, mem pb (d b) /\ mem qo (d o) /\ t <= pb * qo)).
  { intros t Ht. apply mem_meet in Ht. destruct Ht as [_ Ht]. unfold I in Ht. apply imul_mem in Ht; auto.
    destruct Ht as [[y1 [z1 [Hy1 [Hz1 L1]]]] [y2 [z2 [Hy2 [Hz2 L2]]]]].
    destruct HBO as [[-> ->]|[-> ->]].
    - split; [exists y1, z1|exists y2, z2]; auto.
    - split; [exists z1, y1|exists z2, y2]; (split; [auto|split; [auto|nia]]). }
  assert (Q0 : exists q0, mem q0 (d o)) by (apply isbot_false_iff; rewrite isbotI_false in Nd; auto).
  destruct Q0 as [q0 Hq0].
  (* a solution of [b = fdiv(x, o)] with [b = 1] has [x] in [o]. *)
  assert (F2 : forall c, in_dom c d1 -> c o <> 0 /\ c b = floor_div (c x) (c o) -> c b = 1 ->
            mem (c x) (d o)).
  { intros c Hc [Hc0 Hcb] E1. rewrite E1 in Hcb. symmetry in Hcb.
    destruct (fdiv_eq1 _ _ Hc0 Hcb) as [P1 P2].
    pose proof (Hc x) as Hcx. rewrite d1x in Hcx. pose proof (Hc o) as Hco. rewrite d1o in Hco.
    destruct (F1 _ Hcx) as [[pb1 [qo1 [Hp1 [Hq1 L1]]]] [pb2 [qo2 [Hp2 [Hq2 L2]]]]].
    pose proof (Hb _ Hp1). pose proof (Hb _ Hp2).
    destruct (Z_lt_le_dec 0 (c o)) as [Po|Po].
    - assert (S := proj1 (one_sign _ _ _ O0 Hco Hq2) Po). specialize (P1 Po).
      apply (mem_conv (c o) qo2); auto; nia.
    - assert (No : c o < 0) by lia. assert (S := proj2 (one_sign _ _ _ O0 Hco Hq1) No).
      specialize (P2 No). apply (mem_conv qo1 (c o)); auto; nia. }
  (* [1] in the domain of [b] after [b = fdiv(x, o)] gives a solution with [b = 1]. *)
  assert (G1 : mem 1 (D1 b) -> exists t, mem t (d x) /\ mem t (d o) /\ mem 1 (d b)).
  { intros H1. destruct (fdiv_comp b x o d1 b 1 Hbx Hbo Hxo N1 H1) as [_ [c [Hc [Rc Lc]]]].
    pose proof (Hc b) as Hcb. rewrite d1b in Hcb. pose proof (Hb _ Hcb). assert (E1 : c b = 1) by lia.
    exists (c x). split; [|split].
    - pose proof (Hc x) as Hcx. rewrite d1x in Hcx. apply mem_meet in Hcx. tauto.
    - exact (F2 c Hc Rc E1).
    - rewrite <- E1. exact Hcb. }
  assert (Hv2 : mem v (D2 w)) by (apply (leI_sub e D2); auto).
  assert (Hv1 : mem v (D1 w)) by (apply (leI_sub D2 D1); auto).
  assert (Hvd1 : mem v (d1 w)) by (apply (leI_sub D1 d1); auto).
  destruct (Sol 0 0 q0 X0 B0 Hq0 ltac:(lia)) as [a0 [Ha0 [R0 [Ax0 [Ab0 Ao0]]]]].
  destruct (X_eq_dec w x) as [->|Hwx].
  { rewrite d1x in Hvd1. pose proof Hvd1 as Hvx. apply mem_meet in Hvx. destruct Hvx as [Hvx _].
    destruct (F1 _ Hvd1) as [[pb1 [qo1 [Hp1 [Hq1 L1]]]] [pb2 [qo2 [Hp2 [Hq2 L2]]]]].
    pose proof (Hb _ Hp1). pose proof (Hb _ Hp2).
    destruct (Z_lt_le_dec 0 q0) as [Pq|Pq].
    - (* [o] positive: [x >= 0] *)
      assert (S1 := proj1 (one_sign _ _ _ O0 Hq0 Hq1) Pq).
      assert (S2 := proj1 (one_sign _ _ _ O0 Hq0 Hq2) Pq).
      destruct (Z.eq_dec v 0) as [->|Vnz]; [apply (hs_of _ _ _ a0 a0); auto; lia|].
      assert (Vp : 0 < v) by nia.
      destruct (cdiv_comp b x o D1 x v Hbx Hbo Hxo N2 Hv2) as [_ [c [Hc [[Hc0 Hcb] Lc]]]].
      pose proof (InD1 _ Hc) as Hc1. pose proof (Hc1 o) as Hco. rewrite d1o in Hco.
      assert (Pco := proj1 (one_sign _ _ _ O0 Hq0 Hco) Pq).
      pose proof (cdiv_ge1_pos (c x) (c o) Pco ltac:(lia)) as G.
      pose proof (Hc1 b) as Hcb'. rewrite d1b in Hcb'. pose proof (Hb _ Hcb').
      assert (E1 : c b = 1) by lia.
      assert (M1 : mem 1 (D1 b)) by (rewrite <- E1; apply Hc).
      destruct (G1 M1) as [t [Htx [Hto Hb1]]].
      destruct (Z_le_gt_dec v t) as [Vt|Vt].
      + destruct (Sol t 1 t Htx Hb1 Hto ltac:(lia)) as [a [Ha [HR [Ax _]]]].
        apply (hs_of _ _ _ a0 a); auto; lia.
      + assert (Hvo : mem v (d o)) by (apply (mem_conv t qo2); auto; nia).
        destruct (Sol v 1 v Hvx Hb1 Hvo ltac:(lia)) as [a [Ha [HR [Ax _]]]].
        apply (hs_of _ _ _ a0 a); auto; lia.
    - (* [o] negative: [x <= 0] *)
      assert (Nq : q0 < 0) by (destruct (Z.eq_dec q0 0) as [->|]; [contradiction|lia]).
      assert (S1 := proj2 (one_sign _ _ _ O0 Hq0 Hq1) Nq).
      assert (S2 := proj2 (one_sign _ _ _ O0 Hq0 Hq2) Nq).
      destruct (Z.eq_dec v 0) as [->|Vnz]; [apply (hs_of _ _ _ a0 a0); auto; lia|].
      assert (Vn : v < 0) by nia.
      destruct (cdiv_comp b x o D1 x v Hbx Hbo Hxo N2 Hv2) as [[c [Hc [[Hc0 Hcb] Lc]]] _].
      pose proof (InD1 _ Hc) as Hc1. pose proof (Hc1 o) as Hco. rewrite d1o in Hco.
      assert (Nco := proj2 (one_sign _ _ _ O0 Hq0 Hco) Nq).
      pose proof (cdiv_ge1_neg (c x) (c o) Nco ltac:(lia)) as G.
      pose proof (Hc1 b) as Hcb'. rewrite d1b in Hcb'. pose proof (Hb _ Hcb').
      assert (E1 : c b = 1) by lia.
      assert (M1 : mem 1 (D1 b)) by (rewrite <- E1; apply Hc).
      destruct (G1 M1) as [t [Htx [Hto Hb1]]].
      destruct (Z_le_gt_dec t v) as [Vt|Vt].
      + destruct (Sol t 1 t Htx Hb1 Hto ltac:(lia)) as [a [Ha [HR [Ax _]]]].
        apply (hs_of _ _ _ a a0); auto; lia.
      + assert (Hvo : mem v (d o)) by (apply (mem_conv qo1 t); auto; nia).
        destruct (Sol v 1 v Hvx Hb1 Hvo ltac:(lia)) as [a [Ha [HR [Ax _]]]].
        apply (hs_of _ _ _ a a0); auto; lia. }
  destruct (X_eq_dec w o) as [->|Hwo].
  { rewrite d1o in Hvd1. destruct (Sol 0 0 v X0 B0 Hvd1 ltac:(lia)) as [a [Ha [HR [_ [_ Ao]]]]].
    apply (hs_of _ _ _ a a); auto; lia. }
  destruct (X_eq_dec w b) as [->|Hwb].
  { rewrite d1b in Hvd1. pose proof (Hb _ Hvd1).
    destruct (Z.eq_dec v 0) as [->|Vnz]; [apply (hs_of _ _ _ a0 a0); auto; lia|].
    assert (V1 : v = 1) by lia. rewrite V1 in Hv1.
    destruct (G1 Hv1) as [t [Htx [Hto Hb1]]].
    destruct (Sol t 1 t Htx Hb1 Hto ltac:(lia)) as [a [Ha [HR [_ [Ab _]]]]].
    apply (hs_of _ _ _ a0 a); auto; lia. }
  assert (Hwy : w <> y) by (destruct HBO as [[-> ->]|[-> ->]]; auto).
  assert (Hwz : w <> z) by (destruct HBO as [[-> ->]|[-> ->]]; auto).
  assert (d1w : d1 w = d w) by (apply upd_neq; auto). rewrite d1w in Hvd1.
  apply hull_other; auto. exists a0. auto.
Qed.

(** [zmul_precise] (C++ order: [fdiv] before [cdiv]) is the best propagator
    of [x = y * z] when [y] or [z] is pseudo-Boolean. *)
Theorem mul26f_bool_best : forall d,
  (forall t, mem t (d y) -> 0 <= t <= 1) \/ (forall t, mem t (d z) -> 0 <= t <= 1) ->
  eqvI (prop_mul26f x y z d) (best_I (mkC x OMul y z) d).
Proof.
  intros d Hbool. rewrite best_I_bestR. apply is_best_iff. split.
  { intros a Ha HR. apply mul26f_sound_at; auto. }
  intros N w v Hv. change (hull_sol Rm d w v). revert w v Hv.
  unfold prop_mul26f in N |- *.
  destruct (isbot (imeet (d x) (imul (d y) (d z)))) eqn:E1.
  { rewrite (rfd_bot d x _ _ E1) in N. discriminate. }
  rewrite rfd_nb_eq in N |- * by exact E1. cbv beta in N |- *.
  set (d1 := upd d x (imeet (d x) (imul (d y) (d z)))) in *.
  assert (Hd1 : forall a, in_dom a d1 -> in_dom a d) by (intros a; apply leI_in_dom, leI_upd_meet).
  assert (d1x : d1 x = imeet (d x) (imul (d y) (d z))) by apply upd_eq.
  assert (d1y : d1 y = d y) by (apply upd_neq; auto).
  assert (d1z : d1 z = d z) by (apply upd_neq; auto).
  assert (Hzx : z <> x) by auto. assert (Hyx : y <> x) by auto. assert (Hzy : z <> y) by auto.
  assert (Ry : forall D, leI (prop_cdiv y x z (prop_fdiv y x z D)) (prop_fdiv y x z D))
    by (intros; apply cdiv_red; auto).
  assert (Rz : forall D, leI (prop_cdiv z x y (prop_fdiv z x y D)) (prop_fdiv z x y D))
    by (intros; apply cdiv_red; auto).
  assert (Ry' : forall D, leI (prop_fdiv y x z D) D) by (intros; apply fdiv_red; auto).
  assert (Rz' : forall D, leI (prop_fdiv z x y D) D) by (intros; apply fdiv_red; auto).
  assert (Hqz : (forall t, mem t (d z) -> 0 <= t <= 1) -> forall t, mem t (d1 z) -> 0 <= t <= 1)
    by (intros H t Ht; rewrite d1z in Ht; auto).
  assert (Hqy : (forall t, mem t (d y) -> 0 <= t <= 1) -> forall t, mem t (d1 y) -> 0 <= t <= 1)
    by (intros H t Ht; rewrite d1y in Ht; auto).
  assert (HYZ : (y = y /\ z = z) \/ (y = z /\ z = y)) by (left; split; reflexivity).
  assert (HZY : (z = y /\ y = z) \/ (z = z /\ y = y)) by (right; split; reflexivity).
  unfold cond_step in N |- *.
  destruct (notin 0 (d1 x) || notin 0 (d1 z)) eqn:Cy.
  - set (E2 := prop_cdiv y x z (prop_fdiv y x z d1)) in *.
    assert (LE2 : leI E2 d1) by (eapply leI_trans; [apply Ry|apply Ry']).
    assert (HE2 : forall a, in_dom a E2 -> in_dom a d) by (intros a Ha; apply Hd1; eapply leI_in_dom; eauto).
    destruct (notin 0 (E2 x) || notin 0 (E2 y)) eqn:Cz.
    + assert (NE2 : isbotI E2 = false) by (apply (leI_nb _ _ (leI_trans _ _ _ (Rz E2) (Rz' E2)) N)).
      destruct Hbool as [HY|HZ].
      * assert (Hq2 : forall t, mem t (E2 y) -> 0 <= t <= 1)
          by (intros t Ht; apply HY; rewrite <- d1y; apply (leI_sub E2 d1); auto).
        exact (run_best z y d E2 _ HZY HE2 Hq2 (Rz E2) N).
      * exact (run_best y z d d1 _ HYZ Hd1 (Hqz HZ)
                 (leI_trans _ _ _ (leI_trans _ _ _ (Rz E2) (Rz' E2)) (Ry d1)) N).
    + apply orb_false_iff in Cz. destruct Cz as [Cx Cyy].
      apply notin_false in Cx. apply notin_false in Cyy.
      destruct Hbool as [HY|HZ].
      * assert (X0 : mem 0 (d1 x)) by (apply (leI_sub E2 d1); auto).
        assert (Cy' : notin 0 (d1 x) = false) by (apply notin_false; auto).
        rewrite Cy', orb_false_l, notin_spec, d1z in Cy.
        assert (Y0 : mem 0 (d y)) by (rewrite <- d1y; apply (leI_sub E2 d1); auto).
        rewrite d1x in X0.
        exact (hard_best y z d E2 HYZ HY Y0 Cy X0 (leI_refl E2) N).
      * exact (run_best y z d d1 _ HYZ Hd1 (Hqz HZ) (Ry d1) N).
  - apply orb_false_iff in Cy. destruct Cy as [Cx Cz0].
    apply notin_false in Cx. apply notin_false in Cz0. rewrite d1z in Cz0. rewrite d1x in Cx.
    destruct (notin 0 (d1 x) || notin 0 (d1 y)) eqn:Cz.
    + assert (Cx' : notin 0 (d1 x) = false) by (apply notin_false; rewrite d1x; auto).
      rewrite Cx', orb_false_l, notin_spec, d1y in Cz.
      destruct Hbool as [HY|HZ].
      * exact (run_best z y d d1 _ HZY Hd1 (Hqy HY) (Rz d1) N).
      * exact (hard_best z y d _ HZY HZ Cz0 Cz Cx (leI_refl _) N).
    + apply orb_false_iff in Cz. destruct Cz as [_ Cy0]. apply notin_false in Cy0. rewrite d1y in Cy0.
      destruct Hbool as [HY|HZ].
      * exact (zero_best y z d _ HYZ HY Cy0 Cz0 Cx (leI_refl _) N).
      * exact (zero_best z y d _ HZY HZ Cy0 Cz0 Cx (leI_refl _) N).
Qed.


(** With [k] the constant [c <> 0], the best [u = fdiv(x, k)] then
    [u = cdiv(x, k)] keep in [u] only the hull of the values [u0] with
    [u0 * c] in [x]. *)
Lemma two_step (u k : X) (d E : dom) (c v : Z) : (u = y /\ k = z) \/ (u = z /\ k = y) -> c <> 0 ->
  (forall a, in_dom a E -> in_dom a d) -> (forall t, mem t (E k) -> t = c) ->
  (forall t, mem t (E x) -> (exists u1, mem u1 (d u) /\ u1 * c <= t) /\ (exists u2, mem u2 (d u) /\ t <= u2 * c)) ->
  isbotI (prop_cdiv u x k (prop_fdiv u x k E)) = false -> mem v (prop_cdiv u x k (prop_fdiv u x k E) u) ->
  (exists u0, mem u0 (d u) /\ mem (u0 * c) (d x) /\ u0 <= v) /\
  (exists u0, mem u0 (d u) /\ mem (u0 * c) (d x) /\ v <= u0).
Proof.
  intros HUK Hc HE HK HX N Hv.
  assert (Hux : u <> x) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  assert (Huk : u <> k) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  assert (Hxk : x <> k) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  set (D1 := prop_fdiv u x k E) in *.
  assert (R2 : leI (prop_cdiv u x k D1) D1) by (apply cdiv_red; auto).
  assert (R1 : leI D1 E) by (apply fdiv_red; auto).
  assert (N1 := leI_nb _ _ R2 N).
  destruct (cdiv_comp u x k D1 u v Hux Huk Hxk N Hv) as [[a [Ha [[Ha0 Hau] La]]] _].
  assert (Hv1 := leI_sub _ _ u v R2 N Hv).
  destruct (fdiv_comp u x k E u v Hux Huk Hxk N1 Hv1) as [_ [b [Hb [[Hb0 Hbu] Lb]]]].
  assert (HaE : in_dom a E) by (eapply leI_in_dom; eauto).
  assert (Ak : a k = c) by (apply HK, HaE). assert (Bk : b k = c) by (apply HK, Hb).
  rewrite Ak in Hau. rewrite Bk in Hbu.
  assert (Ax : mem (a x) (d x)) by (apply HE, HaE).
  assert (Bx : mem (b x) (d x)) by (apply HE, Hb).
  assert (Bu : mem (b u) (d u)) by (apply HE, Hb).
  destruct (HX (a x) (HaE x)) as [[u1 [Hu1 L1]] [u2 [Hu2 L2]]].
  destruct (Z_lt_ge_dec 0 c) as [Pc|Nc].
  - pose proof (cdiv_mul_pos (a x) c Pc) as Ca. pose proof (fdiv_mul_pos (b x) c Pc) as Fb.
    rewrite <- Hau in Ca. rewrite <- Hbu in Fb. split.
    + exists (a u). split; [|split; [|lia]].
      * apply (mem_conv u1 (b u)); auto; nia.
      * apply (mem_conv (a x) (b x)); auto; nia.
    + exists (b u). split; [auto|split; [|lia]]. apply (mem_conv (a x) (b x)); auto; nia.
  - assert (Nc' : c < 0) by lia.
    pose proof (cdiv_mul_neg (a x) c Nc') as Ca. pose proof (fdiv_mul_neg (b x) c Nc') as Fb.
    rewrite <- Hau in Ca. rewrite <- Hbu in Fb. split.
    + exists (a u). split; [|split; [|lia]].
      * apply (mem_conv u2 (b u)); auto; nia.
      * apply (mem_conv (b x) (a x)); auto; nia.
    + exists (b u). split; [auto|split; [|lia]]. apply (mem_conv (b x) (a x)); auto; nia.
Qed.

(** If [u] is refined exactly (as above) and [k] is the constant [c], the
    last projection [x <- x meet y * z] gives the best domain. *)
Lemma finish_const (u k : X) (d e0 : dom) (c : Z) : (u = y /\ k = z) \/ (u = z /\ k = y) ->
  isbotI e0 = false -> leI e0 d -> (forall t, mem t (d k) -> t = c) ->
  (forall v0, mem v0 (e0 u) -> (exists u0, mem u0 (d u) /\ mem (u0 * c) (d x) /\ u0 <= v0) /\
                               (exists u0, mem u0 (d u) /\ mem (u0 * c) (d x) /\ v0 <= u0)) ->
  forall w v, mem v (upd e0 x (imeet (e0 x) (imul (e0 y) (e0 z))) w) -> hull_sol Rm d w v.
Proof.
  intros HUK N0 L0 HK KV w v Hv.
  assert (Hux : u <> x) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  assert (Hkx : k <> x) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  assert (Huk : u <> k) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  assert (Nd := leI_nb _ _ L0 N0).
  assert (Hck : mem c (d k)).
  { rewrite isbotI_false in Nd. destruct (proj1 (isbot_false_iff _) (Nd k)) as [t Ht].
    rewrite <- (HK t Ht). exact Ht. }
  assert (G : forall u0, mem u0 (d u) /\ mem (u0 * c) (d x) ->
            exists a, in_dom a d /\ Rm a /\ a x = u0 * c /\ a u = u0 /\ a k = c)
    by (intros u0 [H1 H2]; apply sol_bo; auto).
  assert (Nu : isbot (e0 u) = false) by (rewrite isbotI_false in N0; auto).
  assert (Nk : isbot (e0 k) = false) by (rewrite isbotI_false in N0; auto).
  assert (HKe : forall t, mem t (e0 k) -> t = c) by (intros t Ht; apply HK, (leI_sub e0 d); auto).
  destruct (proj1 (isbot_false_iff _) Nu) as [t0 Ht0].
  destruct (KV t0 Ht0) as [[u0 [G0 [G0' _]]] _]. destruct (G u0 (conj G0 G0')) as [a0 [Ha0 [R0 [Ax0 [Au0 Ak0]]]]].
  destruct (X_eq_dec w x) as [->|Hwx].
  { rewrite upd_eq in Hv. apply mem_meet in Hv. destruct Hv as [_ Hv].
    assert (Hv' : mem v (imul (e0 u) (e0 k)) \/ mem v (imul (e0 k) (e0 u)))
      by (destruct HUK as [[-> ->]|[-> ->]]; auto).
    destruct (x_hull (e0 u) (e0 k) c v (fun u0 => mem u0 (d u) /\ mem (u0 * c) (d x)) HKe Nu Nk
                (fun u1 H1 => let (P, Q) := KV u1 H1 in
                   conj (let (w1, H) := P in ex_intro _ w1 (let (A, B) := H in let (C, D) := B in conj (conj A C) D))
                        (let (w1, H) := Q in ex_intro _ w1 (let (A, B) := H in let (C, D) := B in conj (conj A C) D)))
                Hv') as [[u1 [G1 L1]] [u2 [G2 L2]]].
    destruct (G u1 G1) as [a [Ha [HR [Ax _]]]]. destruct (G u2 G2) as [a' [Ha' [HR' [Ax' _]]]].
    apply (hs_of _ _ _ a a'); auto; lia. }
  rewrite upd_neq in Hv by auto.
  destruct (X_eq_dec w u) as [->|Hwu].
  { destruct (KV v Hv) as [[u1 [G1 [G1' L1]]] [u2 [G2 [G2' L2]]]].
    destruct (G u1 (conj G1 G1')) as [a [Ha [HR [_ [Au _]]]]].
    destruct (G u2 (conj G2 G2')) as [a' [Ha' [HR' [_ [Au' _]]]]].
    apply (hs_of _ _ _ a a'); auto; lia. }
  destruct (X_eq_dec w k) as [->|Hwk].
  { assert (E : v = c) by auto. apply (hs_of _ _ _ a0 a0); auto; lia. }
  assert (Hwy : w <> y) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  assert (Hwz : w <> z) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  apply hull_other; auto; [apply (leI_sub e0 d); auto|exists a0; auto].
Qed.

(** The constant [0]: every solution has [x = 0], and the domain after
    [x <- x meet y * z] is already the best one. *)
Lemma zero_const (u k : X) (d e : dom) : (u = y /\ k = z) \/ (u = z /\ k = y) ->
  (forall t, mem t (d k) -> t = 0) ->
  leI e (upd d x (imeet (d x) (imul (d y) (d z)))) -> isbotI e = false ->
  forall w v, mem v (e w) -> hull_sol Rm d w v.
Proof.
  intros HUK HK He N w v Hv.
  assert (Hux : u <> x) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  assert (Hkx : k <> x) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  assert (N1 := leI_nb _ _ He N). assert (Nd := leI_nb _ _ (leI_upd_meet d x _) N1).
  assert (NY : isbot (d y) = false) by (rewrite isbotI_false in Nd; auto).
  assert (NZ : isbot (d z) = false) by (rewrite isbotI_false in Nd; auto).
  assert (Hv1 := leI_sub _ _ w v He N Hv).
  (* [x] is [0] in [x meet y * z] *)
  assert (X1 : forall t, mem t (imeet (d x) (imul (d y) (d z))) -> t = 0 /\ mem t (d x)).
  { intros t Ht. apply mem_meet in Ht. destruct Ht as [Htx Ht]. split; auto. apply imul_mem in Ht; auto.
    destruct Ht as [[y1 [z1 [Hy1 [Hz1 L1]]]] [y2 [z2 [Hy2 [Hz2 L2]]]]].
    destruct HUK as [[-> ->]|[-> ->]].
    - apply HK in Hz1. apply HK in Hz2. subst z1 z2. lia.
    - apply HK in Hy1. apply HK in Hy2. subst y1 y2. lia. }
  assert (N1x : isbot (imeet (d x) (imul (d y) (d z))) = false).
  { rewrite isbotI_false in N1. pose proof (N1 x) as H. rewrite upd_eq in H. exact H. }
  destruct (proj1 (isbot_false_iff _) N1x) as [t0 Ht0]. destruct (X1 t0 Ht0) as [E0 X0]. rewrite E0 in X0.
  assert (Hk0 : mem 0 (d k)).
  { rewrite isbotI_false in Nd. destruct (proj1 (isbot_false_iff _) (Nd k)) as [t Ht].
    rewrite <- (HK t Ht). exact Ht. }
  assert (Sol : forall vu, mem vu (d u) -> exists a, in_dom a d /\ Rm a /\ a x = 0 /\ a u = vu /\ a k = 0)
    by (intros vu Hvu; apply sol_bo; auto; lia).
  destruct (proj1 (isbot_false_iff (d u)) ltac:(rewrite isbotI_false in Nd; auto)) as [u0 Hu0].
  destruct (Sol u0 Hu0) as [a0 [Ha0 [R0 [Ax0 [Au0 Ak0]]]]].
  destruct (X_eq_dec w x) as [->|Hwx].
  { rewrite upd_eq in Hv1. destruct (X1 v Hv1) as [-> _]. apply (hs_of _ _ _ a0 a0); auto; lia. }
  rewrite upd_neq in Hv1 by auto.
  destruct (X_eq_dec w u) as [->|Hwu].
  { destruct (Sol v Hv1) as [a [Ha [HR [_ [Au _]]]]]. apply (hs_of _ _ _ a a); auto; lia. }
  destruct (X_eq_dec w k) as [->|Hwk].
  { assert (E : v = 0) by auto. apply (hs_of _ _ _ a0 a0); auto; lia. }
  assert (Hwy : w <> y) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  assert (Hwz : w <> z) by (destruct HUK as [[-> ->]|[-> ->]]; auto).
  apply hull_other; auto. exists a0; auto.
Qed.

(** [zmul_precise] (C++ order: [fdiv] before [cdiv]) followed by
    [x <- x meet y * z] is the best propagator of [x = y * z] when [y] or
    [z] has a single value [c]. *)
Theorem mul26fp_const_best (c : Z) : forall d,
  (forall t, mem t (d y) -> t = c) \/ (forall t, mem t (d z) -> t = c) ->
  eqvI (prop_mul26fp x y z d) (best_I (mkC x OMul y z) d).
Proof.
  intros d Hc. rewrite best_I_bestR. apply is_best_iff. unfold prop_mul26fp. split.
  { intros a Ha HR. unfold rel in HR; cbn [cx cop cy cz rel_op] in HR.
    assert (A := mul26f_sound_at d a Ha HR). apply rfd_sound; auto. rewrite HR. apply imul_sound; auto. }
  intros N w v Hv. change (hull_sol Rm d w v). revert w v Hv.
  set (e0 := prop_mul26f x y z d) in *.
  destruct (isbot (imeet (e0 x) (imul (e0 y) (e0 z)))) eqn:E4.
  { rewrite (rfd_bot e0 x _ _ E4) in N. discriminate. }
  rewrite rfd_nb_eq in N |- * by exact E4. cbv beta in N |- *.
  assert (Le : leI (upd e0 x (imeet (e0 x) (imul (e0 y) (e0 z)))) e0) by apply leI_upd_meet.
  assert (N0 := leI_nb _ _ Le N).
  assert (Hzx : z <> x) by auto. assert (Hyx : y <> x) by auto. assert (Hzy : z <> y) by auto.
  assert (Rd : forall (u w : X) D, u <> x -> u <> w -> x <> w ->
            leI (prop_cdiv u x w (prop_fdiv u x w D)) D)
    by (intros; eapply leI_trans; [apply cdiv_red|apply fdiv_red]; auto).
  (* the structure of [e0] *)
  assert (E1 : isbot (imeet (d x) (imul (d y) (d z))) = false).
  { destruct (isbot (imeet (d x) (imul (d y) (d z)))) eqn:E1; auto.
    unfold e0, prop_mul26f in N0. rewrite (rfd_bot d x _ _ E1) in N0. discriminate. }
  set (d1 := upd d x (imeet (d x) (imul (d y) (d z)))) in *.
  set (E2 := cond_step (fun d => notin 0 (d x) || notin 0 (d z))
               (fun d => prop_cdiv y x z (prop_fdiv y x z d)) d1).
  assert (Ee0 : e0 = cond_step (fun d => notin 0 (d x) || notin 0 (d y))
                       (fun d => prop_cdiv z x y (prop_fdiv z x y d)) E2).
  { unfold e0, prop_mul26f. rewrite rfd_nb_eq by exact E1. reflexivity. }
  assert (L2 : leI E2 d1) by (apply cond_step_red; intros D; apply Rd; auto).
  assert (L02 : leI e0 E2) by (rewrite Ee0; apply cond_step_red; intros D; apply Rd; auto).
  assert (L1 : leI d1 d) by apply leI_upd_meet.
  assert (N2 := leI_nb _ _ L02 N0).
  assert (d1x : d1 x = imeet (d x) (imul (d y) (d z))) by apply upd_eq.
  assert (d1y : d1 y = d y) by (apply upd_neq; auto).
  assert (d1z : d1 z = d z) by (apply upd_neq; auto).
  assert (Nd := leI_nb _ _ L1 (leI_nb _ _ L2 N2)).
  assert (NY : isbot (d y) = false) by (rewrite isbotI_false in Nd; auto).
  assert (NZ : isbot (d z) = false) by (rewrite isbotI_false in Nd; auto).
  destruct (Z.eq_dec c 0) as [->|Hc0].
  { destruct Hc as [HY|HZ].
    - apply (zero_const z y d); auto. eapply leI_trans; [exact Le|]. eapply leI_trans; eauto.
    - apply (zero_const y z d); auto. eapply leI_trans; [exact Le|]. eapply leI_trans; eauto. }
  destruct Hc as [HY|HZ].
  - (* [y] constant: [z] is refined exactly by the second step. *)
    assert (Cz : notin 0 (E2 x) || notin 0 (E2 y) = true).
    { apply orb_true_iff. right. apply notin_spec. intros H0.
      apply Hc0. symmetry. apply HY. rewrite <- d1y. apply (leI_sub E2 d1); auto. }
    assert (Ee0' : e0 = prop_cdiv z x y (prop_fdiv z x y E2)) by (rewrite Ee0; unfold cond_step; rewrite Cz; reflexivity).
    apply (finish_const z y d e0 c); auto.
    + eapply leI_trans; [exact L02|]. eapply leI_trans; eauto.
    + intros v0 Hv0. rewrite Ee0' in Hv0, N0.
      apply (two_step z y d E2 c v0); auto.
      * intros a Ha. apply (leI_in_dom d1 d); auto. apply (leI_in_dom E2 d1); auto.
      * intros t Ht. apply HY. rewrite <- d1y. apply (leI_sub E2 d1); auto.
      * intros t Ht. assert (Ht1 : mem t (d1 x)) by (apply (leI_sub E2 d1); auto).
        rewrite d1x in Ht1. apply mem_meet in Ht1. destruct Ht1 as [_ Ht1]. apply imul_mem in Ht1; auto.
        destruct Ht1 as [[y1 [z1 [Hy1 [Hz1 Q1]]]] [y2 [z2 [Hy2 [Hz2 Q2]]]]].
        apply HY in Hy1. apply HY in Hy2. subst y1 y2.
        split; [exists z1|exists z2]; split; auto; nia.
  - (* [z] constant: [y] is refined exactly by the first step. *)
    assert (Cy : notin 0 (d1 x) || notin 0 (d1 z) = true).
    { apply orb_true_iff. right. apply notin_spec. rewrite d1z. intros H0. apply Hc0. symmetry. auto. }
    assert (EE2 : E2 = prop_cdiv y x z (prop_fdiv y x z d1)) by (unfold E2, cond_step; rewrite Cy; reflexivity).
    apply (finish_const y z d e0 c); auto.
    + eapply leI_trans; [exact L02|]. eapply leI_trans; eauto.
    + intros v0 Hv0. assert (Hv2 : mem v0 (E2 y)) by (apply (leI_sub e0 E2); auto).
      rewrite EE2 in Hv2, N2.
      apply (two_step y z d d1 c v0); auto.
      * intros a Ha. apply (leI_in_dom d1 d); auto.
      * intros t Ht. rewrite d1z in Ht. auto.
      * intros t Ht. rewrite d1x in Ht. apply mem_meet in Ht. destruct Ht as [_ Ht]. apply imul_mem in Ht; auto.
        destruct Ht as [[y1 [z1 [Hy1 [Hz1 Q1]]]] [y2 [z2 [Hy2 [Hz2 Q2]]]]].
        apply HZ in Hz1. apply HZ in Hz2. subst z1 z2.
        split; [exists y1|exists y2]; split; auto; nia.
Qed.

End MulMore.

End Domains.

(** * Axiom audit: only [classic] and [constructive_indefinite_description]. *)
Print Assumptions claim_1_Scomp_closure.
Print Assumptions claim_2_D_complete.
Print Assumptions claim_3_galois_x.
Print Assumptions claim_4_galois_closure.
Print Assumptions claim_5_sound_compose_D.
Print Assumptions claim_5_sound_compose_I.
Print Assumptions claim_6_chaotic_iteration.
Print Assumptions gfp_order_independent.
Print Assumptions claim_7_I_lattice.
Print Assumptions claim_8_Itilde_complete.
Print Assumptions claim_9_galois_i.
Print Assumptions claim_10_I_complete.
Print Assumptions claim_11_galois_I.
Print Assumptions claim_12_bounds_Z.
Print Assumptions claim_13_interval_arith.
Print Assumptions claim_14_add_sub_best.
Print Assumptions claim_15_fdivp_best.
Print Assumptions claim_16_join_alpha_complete.
Print Assumptions claim_17_div_best.
Print Assumptions claim_18_mul_cdiv_fdiv.
Print Assumptions claim_19_mul26.
Print Assumptions claim_20_mul07.
Print Assumptions claim_21_mul26_stronger.
Print Assumptions claim_22_tdiv_fast_best.
Print Assumptions mod_sound.
Print Assumptions mul_bool_not_best.
Print Assumptions mul_const_not_best.
Print Assumptions mul_const_best.
Print Assumptions mul26_orders_incomparable.
Print Assumptions mul26f_bool_best.
Print Assumptions mul26fp_const_best.
