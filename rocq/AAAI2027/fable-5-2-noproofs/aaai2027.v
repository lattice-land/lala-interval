(* ====================================================================== *)
(*  Autoformalization of Interval Bound Propagation over Integers         *)
(*                                                                        *)
(*  Each claim of the paper marked [n] is proven below by a theorem named *)
(*  [claim_n_...].  The only assumptions are the standard classical       *)
(*  axioms (excluded middle, definite description) and the axioms of the  *)
(*  real numbers of the standard library, which are used to state the     *)
(*  semantics of the four integer divisions faithfully to the paper       *)
(*  (floor and ceiling of a division in the real numbers).                *)
(* ====================================================================== *)

From Stdlib Require Import ZArith Lia List Bool Reals Lra Classical ClassicalDescription Psatz.
Import ListNotations.
Local Open Scope Z_scope.

Set Implicit Arguments.

(* ====================================================================== *)
(** * 1. Order theory                                                      *)
(* ====================================================================== *)

(** Lattices are presented as preorders [le] on a type of representatives
    together with an equivalence [eqv]: the lattice is the quotient of the
    type by [eqv].  [partial_order le eqv] states that [le] is a partial
    order on this quotient (antisymmetry holds up to [eqv]). *)

Section Order.
  Context {A : Type} (le : A -> A -> Prop).

  Definition preorder : Prop :=
    (forall a, le a a) /\ (forall a b c, le a b -> le b c -> le a c).

  Definition equiv (a b : A) : Prop := le a b /\ le b a.

  Definition partial_order (eqv : A -> A -> Prop) : Prop :=
    preorder /\ forall a b, eqv a b <-> equiv a b.

  Definition is_ub (S : A -> Prop) (u : A) : Prop := forall a, S a -> le a u.
  Definition is_lub (S : A -> Prop) (u : A) : Prop :=
    is_ub S u /\ forall v, is_ub S v -> le u v.
  Definition is_lb (S : A -> Prop) (l : A) : Prop := forall a, S a -> le l a.
  Definition is_glb (S : A -> Prop) (g : A) : Prop :=
    is_lb S g /\ forall v, is_lb S v -> le v g.

  Definition pair_set (a b : A) : A -> Prop := fun c => c = a \/ c = b.

  Definition lattice (eqv : A -> A -> Prop) (join meet : A -> A -> A) : Prop :=
    partial_order eqv
    /\ (forall a b, is_lub (pair_set a b) (join a b))
    /\ (forall a b, is_glb (pair_set a b) (meet a b)).

  Definition complete_lattice (eqv : A -> A -> Prop) : Prop :=
    partial_order eqv
    /\ (forall S : A -> Prop, exists u, is_lub S u)
    /\ (forall S : A -> Prop, exists g, is_glb S g).

  Definition monotone (f : A -> A) : Prop := forall a b, le a b -> le (f a) (f b).
  Definition reductive (f : A -> A) : Prop := forall a, le (f a) a.
  Definition idempotent (f : A -> A) : Prop := forall a, equiv (f (f a)) (f a).

  (** Lower closure operators (simply called closure operators in the paper). *)
  Definition closure_operator (f : A -> A) : Prop :=
    idempotent f /\ monotone f /\ reductive f.

  Hypothesis Hpre : preorder.

  Lemma equiv_refl a : equiv a a.
  Proof. split; apply Hpre. Qed.

  Lemma equiv_sym a b : equiv a b -> equiv b a.
  Proof. intros [H1 H2]; split; assumption. Qed.

  Lemma equiv_trans a b c : equiv a b -> equiv b c -> equiv a c.
  Proof.
    destruct Hpre as [_ T]. intros [H1 H2] [H3 H4]; split; eauto.
  Qed.

  Lemma lub_unique S u v : is_lub S u -> is_lub S v -> equiv u v.
  Proof. intros [U1 L1] [U2 L2]; split; auto. Qed.

  Lemma glb_unique S u v : is_glb S u -> is_glb S v -> equiv u v.
  Proof. intros [U1 L1] [U2 L2]; split; auto. Qed.

  Lemma monotone_equiv f a b : monotone f -> equiv a b -> equiv (f a) (f b).
  Proof. intros M [H1 H2]; split; apply M; assumption. Qed.

  Lemma lub_pair_equiv a b a' b' u u' :
    equiv a a' -> equiv b b' ->
    is_lub (pair_set a b) u -> is_lub (pair_set a' b') u' -> equiv u u'.
  Proof.
    destruct Hpre as [_ T].
    intros [A1 A2] [B1 B2] [U1 L1] [U2 L2]. split.
    - apply L1. intros c [-> | ->].
      + apply T with a'; [assumption | apply U2; left; reflexivity].
      + apply T with b'; [assumption | apply U2; right; reflexivity].
    - apply L2. intros c [-> | ->].
      + apply T with a; [assumption | apply U1; left; reflexivity].
      + apply T with b; [assumption | apply U1; right; reflexivity].
  Qed.
End Order.

(** Pointwise order on functions. *)
Definition pointwise {B A : Type} (le : A -> A -> Prop) (f g : B -> A) : Prop :=
  forall b, le (f b) (g b).

(** Transporting the lattice structures along equivalent presentations. *)
Lemma complete_lattice_ext {A : Type} (le le' eqv eqv' : A -> A -> Prop) :
  (forall a b, le a b <-> le' a b) -> (forall a b, eqv a b <-> eqv' a b) ->
  complete_lattice le eqv -> complete_lattice le' eqv'.
Proof.
  intros Hle Heq [[[R T] AS] [L G]].
  split; [split; [split|]|split].
  - intro a. apply Hle, R.
  - intros a b c H1 H2. apply Hle. apply T with b; apply Hle; assumption.
  - intros a b. split.
    + intro H. apply Heq, AS in H. destruct H. split; apply Hle; assumption.
    + intros [H1 H2]. apply Heq, AS. split; apply Hle; assumption.
  - intro S. destruct (L S) as [u [U1 U2]]. exists u. split.
    + intros a Ha. apply Hle, U1, Ha.
    + intros v Hv. apply Hle, U2. intros a Ha. apply Hle, Hv, Ha.
  - intro S. destruct (G S) as [u [U1 U2]]. exists u. split.
    + intros a Ha. apply Hle, U1, Ha.
    + intros v Hv. apply Hle, U2. intros a Ha. apply Hle, Hv, Ha.
Qed.

(** ** Galois connections *)

Definition galois {C A : Type} (leC : C -> C -> Prop) (leA : A -> A -> Prop)
    (alpha : C -> A) (gamma : A -> C) : Prop :=
  forall c a, leA (alpha c) a <-> leC c (gamma a).

Section Galois.
  Context {C A : Type} (leC : C -> C -> Prop) (leA : A -> A -> Prop).
  Context (alpha : C -> A) (gamma : A -> C).
  Hypothesis HC : preorder leC.
  Hypothesis HA : preorder leA.
  Hypothesis G : galois leC leA alpha gamma.

  Lemma galois_extensive c : leC c (gamma (alpha c)).
  Proof. apply G. apply HA. Qed.

  Lemma galois_reductive a : leA (alpha (gamma a)) a.
  Proof. apply G. apply HC. Qed.

  Lemma galois_alpha_mono c c' : leC c c' -> leA (alpha c) (alpha c').
  Proof.
    intro H. apply G. destruct HC as [_ T]. apply T with c'; [assumption|].
    apply galois_extensive.
  Qed.

  Lemma galois_gamma_mono a a' : leA a a' -> leC (gamma a) (gamma a').
  Proof.
    intro H. apply G. destruct HA as [_ T]. apply T with a; [|assumption].
    apply galois_reductive.
  Qed.

  (** Abstraction functions preserve least upper bounds. *)
  Lemma galois_alpha_lub (S : C -> Prop) u :
    is_lub leC S u -> is_lub leA (fun a => exists c, S c /\ a = alpha c) (alpha u).
  Proof.
    intros [U L]. split.
    - intros a [c [Hc ->]]. apply galois_alpha_mono, U, Hc.
    - intros v Hv. apply G, L. intros c Hc. apply G, Hv. exists c; auto.
  Qed.
End Galois.

(** Galois connections compose. *)
Lemma galois_compose {C B A : Type} (leC : C -> C -> Prop) (leB : B -> B -> Prop)
    (leA : A -> A -> Prop) (a1 : C -> B) (g1 : B -> C) (a2 : B -> A) (g2 : A -> B) :
  galois leC leB a1 g1 -> galois leB leA a2 g2 ->
  galois leC leA (fun c => a2 (a1 c)) (fun a => g1 (g2 a)).
Proof.
  intros G1 G2 c a. split; intro H.
  - apply G1, G2, H.
  - apply G2, G1, H.
Qed.

(** ** Soundness and completeness of abstract functions *)

Section Soundness.
  Context {C A : Type} (leC : C -> C -> Prop) (leA : A -> A -> Prop).
  Context (alpha : C -> A) (gamma : A -> C).

  (** [p] is sound w.r.t. [f]: alpha o f o gamma <= p (pointwise). *)
  Definition sound_wrt (f : C -> C) (p : A -> A) : Prop :=
    pointwise leA (fun a => alpha (f (gamma a))) p.

  (** [p] is alpha-complete w.r.t. [f]: alpha o f o gamma >= p (pointwise). *)
  Definition complete_wrt (f : C -> C) (p : A -> A) : Prop :=
    pointwise leA p (fun a => alpha (f (gamma a))).
End Soundness.

(* ---------------------------------------------------------------------- *)
(** ** Claim 4 (Proposition 1): closure operators and Galois connections   *)
(* ---------------------------------------------------------------------- *)

Theorem claim_4_galois_closure_operator {A B : Type}
    (leA : A -> A -> Prop) (leB : B -> B -> Prop)
    (alpha : A -> B) (gamma : B -> A) (f : A -> A) :
  preorder leA -> preorder leB -> galois leA leB alpha gamma ->
  closure_operator leA f ->
  closure_operator leB (fun b => alpha (f (gamma b))).
Proof.
  intros HA HB G [Idem [Mono Red]].
  assert (M : monotone leB (fun b => alpha (f (gamma b)))).
  { intros b b' H.
    apply (galois_alpha_mono HA HB G), Mono, (galois_gamma_mono HA HB G), H. }
  assert (R : reductive leB (fun b => alpha (f (gamma b)))).
  { intro b. apply G, Red. }
  split; [|split]; try assumption.
  intro b. split.
  - apply R.
  - apply (galois_alpha_mono HA HB G).
    destruct HA as [_ T].
    apply T with (f (f (gamma b))).
    + apply (Idem (gamma b)).
    + apply Mono. apply (galois_extensive HB G).
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Claim 5 (general form): composition of sound functions is sound     *)
(* ---------------------------------------------------------------------- *)

Theorem sound_compose {C A : Type} (leC : C -> C -> Prop) (leA : A -> A -> Prop)
    (alpha : C -> A) (gamma : A -> C) (f1 f2 : C -> C) (p1 p2 : A -> A) :
  preorder leC -> preorder leA -> galois leC leA alpha gamma ->
  monotone leC f1 ->
  sound_wrt leA alpha gamma f1 p1 -> sound_wrt leA alpha gamma f2 p2 ->
  sound_wrt leA alpha gamma (fun c => f1 (f2 c)) (fun a => p1 (p2 a)).
Proof.
  intros HC HA G M1 S1 S2 a.
  destruct HA as [RA TA].
  apply TA with (alpha (f1 (gamma (p2 a)))); [|apply S1].
  apply (galois_alpha_mono HC (conj RA TA) G), M1.
  apply G, S2.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Claim 16 (Theorem 2): join preserves alpha-completeness             *)
(* ---------------------------------------------------------------------- *)

Theorem claim_16_join_preserves_completeness {C A : Type}
    (leC : C -> C -> Prop) (eqvC : C -> C -> Prop) (joinC meetC : C -> C -> C)
    (leA : A -> A -> Prop) (eqvA : A -> A -> Prop) (joinA meetA : A -> A -> A)
    (alpha : C -> A) (gamma : A -> C) (g : C -> C) (p1 p2 : A -> A) :
  lattice leC eqvC joinC meetC -> lattice leA eqvA joinA meetA ->
  galois leC leA alpha gamma ->
  (complete_wrt leA alpha gamma g (fun a => joinA (p1 a) (p2 a))
   <-> complete_wrt leA alpha gamma g p1 /\ complete_wrt leA alpha gamma g p2).
Proof.
  intros _ [[[RA TA] _] [J _]] _. split.
  - intro H. split; intro a.
    + apply TA with (joinA (p1 a) (p2 a)); [|apply H].
      apply (J (p1 a) (p2 a)). left; reflexivity.
    + apply TA with (joinA (p1 a) (p2 a)); [|apply H].
      apply (J (p1 a) (p2 a)). right; reflexivity.
  - intros [H1 H2] a. apply (J (p1 a) (p2 a)).
    intros c [-> | ->]; [apply H1 | apply H2].
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Claim 6: fair (chaotic) iterations                                  *)
(* ---------------------------------------------------------------------- *)

(** A finite collection [ps] of monotone and reductive propagators is
    executed according to a schedule [s : nat -> A -> A] choosing which
    propagator is applied at each step.  The schedule is fair when every
    propagator is applied infinitely often.  We show that the result does
    not depend on the (fair) schedule: all fair iterations are mutually
    cofinal, hence have the same limit (greatest lower bound); and as soon
    as one fair iteration stabilizes, its value is the greatest common
    fixpoint of the propagators below the initial element, and every other
    fair iteration stabilizes on the same element. *)

Section Chaotic.
  Context {A : Type} (le : A -> A -> Prop).
  Hypothesis Hpre : preorder le.
  Variable ps : list (A -> A).
  Hypothesis ps_mono : forall p, In p ps -> monotone le p.
  Hypothesis ps_red : forall p, In p ps -> reductive le p.

  Definition fair (s : nat -> A -> A) : Prop :=
    (forall n, In (s n) ps)
    /\ (forall p, In p ps -> forall n, exists m, (n <= m)%nat /\ s m = p).

  Fixpoint iter (s : nat -> A -> A) (d : A) (n : nat) : A :=
    match n with
    | O => d
    | S n => s n (iter s d n)
    end.

  Definition common_fixpoint (e : A) : Prop :=
    forall p, In p ps -> equiv le (p e) e.

  Definition greatest_common_fixpoint_below (d g : A) : Prop :=
    le g d /\ common_fixpoint g
    /\ forall e, le e d -> common_fixpoint e -> le e g.

  Definition stabilizes (s : nat -> A -> A) (d : A) (k : nat) : Prop :=
    forall j, (k <= j)%nat -> equiv le (iter s d j) (iter s d k).

  Definition chain (s : nat -> A -> A) (d : A) : A -> Prop :=
    fun a => exists n, a = iter s d n.

  Lemma iter_decreasing s d : fair s ->
    forall n m, (n <= m)%nat -> le (iter s d m) (iter s d n).
  Proof.
    intros [Hin _] n m H. destruct Hpre as [R T].
    induction H.
    - apply R.
    - simpl. apply T with (iter s d m); [|assumption].
      apply ps_red, Hin.
  Qed.

  Lemma fixpoint_below_iter s d e : fair s ->
    le e d -> common_fixpoint e -> forall n, le e (iter s d n).
  Proof.
    intros [Hin _] Hed Hfix n. destruct Hpre as [R T].
    induction n; simpl.
    - assumption.
    - apply T with (s n e).
      + apply (Hfix (s n) (Hin n)).
      + apply ps_mono; [apply Hin | assumption].
  Qed.

  Lemma chaotic_cofinal s s' d : fair s -> fair s' ->
    forall k, exists m, le (iter s' d m) (iter s d k).
  Proof.
    intros Hs Hs' k. destruct Hpre as [R T].
    induction k.
    - exists O. apply R.
    - destruct IHk as [m Hm].
      destruct Hs as [Hin Hfair]. destruct Hs' as [Hin' Hfair'].
      destruct (Hfair' (s k) (Hin k) m) as [m' [Hle Heq]].
      exists (S m'). simpl. rewrite Heq.
      apply ps_mono; [apply Hin|].
      apply T with (iter s' d m); [|assumption].
      apply iter_decreasing; [split; assumption | assumption].
  Qed.

  Lemma chaotic_limit s d k : fair s -> stabilizes s d k ->
    greatest_common_fixpoint_below d (iter s d k).
  Proof.
    intros Hs Hstab. split; [|split].
    - apply (iter_decreasing d Hs (n:=O)). lia.
    - intros p Hp. destruct Hs as [Hin Hfair].
      destruct (Hfair p Hp k) as [m [Hle Heq]].
      assert (E1 : equiv le (iter s d m) (iter s d k)) by (apply Hstab; assumption).
      assert (E2 : equiv le (iter s d (S m)) (iter s d k)) by (apply Hstab; lia).
      simpl in E2. rewrite Heq in E2.
      apply equiv_trans with (p (iter s d m)); try assumption.
      apply monotone_equiv; [apply ps_mono; assumption|].
      apply equiv_sym; assumption.
    - intros e Hed Hfix. apply fixpoint_below_iter; assumption.
  Qed.

  Lemma chaotic_confluence s s' d k : fair s -> fair s' -> stabilizes s d k ->
    exists k', stabilizes s' d k' /\ equiv le (iter s' d k') (iter s d k).
  Proof.
    intros Hs Hs' Hstab.
    destruct (chaotic_limit Hs Hstab) as [Hgd [Hfix _]].
    destruct (chaotic_cofinal d Hs Hs' k) as [m Hm].
    assert (Hlow : forall j, le (iter s d k) (iter s' d j)).
    { intro j. apply fixpoint_below_iter; assumption. }
    destruct Hpre as [R T].
    assert (Hup : forall j, (m <= j)%nat -> le (iter s' d j) (iter s d k)).
    { intros j Hj. apply T with (iter s' d m); [|assumption].
      apply iter_decreasing; assumption. }
    exists m. split.
    - intros j Hj. split.
      + apply T with (iter s d k); [apply Hup; assumption | apply Hlow].
      + apply T with (iter s d k); [apply Hup; lia | apply Hlow].
    - split; [apply Hup; lia | apply Hlow].
  Qed.

  Lemma chaotic_same_limit s s' d g : fair s -> fair s' ->
    is_glb le (chain s d) g -> is_glb le (chain s' d) g.
  Proof.
    intros Hs Hs' [L G]. destruct Hpre as [R T]. split.
    - intros a [n ->].
      destruct (chaotic_cofinal d Hs' Hs n) as [m Hm].
      apply T with (iter s d m); [|assumption].
      apply L. exists m; reflexivity.
    - intros v Hv. apply G. intros a [n ->].
      destruct (chaotic_cofinal d Hs Hs' n) as [m Hm].
      apply T with (iter s' d m); [|assumption].
      apply Hv. exists m; reflexivity.
  Qed.

  Theorem claim_6_fair_iterations s s' d : fair s -> fair s' ->
    (* all fair iterations have the same limit *)
    (forall g, is_glb le (chain s d) g <-> is_glb le (chain s' d) g)
    (* a stable fair iteration has reached the greatest common fixpoint *)
    /\ (forall k, stabilizes s d k ->
          greatest_common_fixpoint_below d (iter s d k)
          /\ exists k', stabilizes s' d k'
               /\ equiv le (iter s' d k') (iter s d k)).
  Proof.
    intros Hs Hs'. split.
    - intro g. split; apply chaotic_same_limit; assumption.
    - intros k Hk. split.
      + apply chaotic_limit; assumption.
      + apply chaotic_confluence; assumption.
  Qed.
End Chaotic.

(* ====================================================================== *)
(** * 2. Sets, and the smashed power of a complete lattice                 *)
(* ====================================================================== *)

Definition subset {T : Type} (P Q : T -> Prop) : Prop := forall a, P a -> Q a.
Definition same_set {T : Type} (P Q : T -> Prop) : Prop := forall a, P a <-> Q a.

Lemma subset_preorder (T : Type) : preorder (@subset T).
Proof. split; unfold subset; auto. Qed.

Lemma subset_partial_order (T : Type) : partial_order (@subset T) (@same_set T).
Proof.
  split; [apply subset_preorder|].
  intros P Q. unfold same_set, equiv, subset. split.
  - intro H; split; intros a Ha; apply H; assumption.
  - intros [H1 H2] a; split; auto.
Qed.

Definition set_union {T : Type} (F : (T -> Prop) -> Prop) : T -> Prop :=
  fun a => exists P, F P /\ P a.
Definition set_inter {T : Type} (F : (T -> Prop) -> Prop) : T -> Prop :=
  fun a => forall P, F P -> P a.

Lemma set_union_lub (T : Type) (F : (T -> Prop) -> Prop) :
  is_lub subset F (set_union F).
Proof.
  split.
  - intros P HP a Ha. exists P; auto.
  - intros Q HQ a [P [HP Ha]]. apply (HQ P HP a Ha).
Qed.

Lemma set_inter_glb (T : Type) (F : (T -> Prop) -> Prop) :
  is_glb subset F (set_inter F).
Proof.
  split.
  - intros P HP a Ha. apply Ha, HP.
  - intros Q HQ a Ha P HP. apply (HQ P HP a Ha).
Qed.

(** The powerset ordered by inclusion is a complete lattice (the join is
    the union, the meet is the intersection). *)
Theorem powerset_complete_lattice (T : Type) :
  complete_lattice (@subset T) (@same_set T).
Proof.
  split; [apply subset_partial_order|]. split; intro F.
  - exists (set_union F). apply set_union_lub.
  - exists (set_inter F). apply set_inter_glb.
Qed.

(** Smashed power: functions [X -> L] where all the functions having a
    bottom (least) component are identified.  Both the Cartesian
    abstraction and the interval abstraction are instances. *)
Section Smash.
  Context {X L : Type} (le : L -> L -> Prop).
  Hypothesis Hpre : preorder le.

  Definition least (a : L) : Prop := forall b, le a b.
  Definition sbot (d : X -> L) : Prop := exists x, least (d x).
  Definition sle (d d' : X -> L) : Prop := sbot d \/ forall x, le (d x) (d' x).
  Definition ssim (d d' : X -> L) : Prop :=
    (sbot d /\ sbot d') \/ forall x, equiv le (d x) (d' x).

  Lemma least_down a b : le a b -> least b -> least a.
  Proof. intros H Hb c. destruct Hpre as [_ T]. apply T with b; auto. Qed.

  Lemma sbot_down d d' : sle d d' -> sbot d' -> sbot d.
  Proof.
    intros [H|H] [x Hx]; [assumption|].
    exists x. apply least_down with (d' x); auto.
  Qed.

  Lemma sle_preorder : preorder sle.
  Proof.
    destruct Hpre as [R T]. split.
    - intro d. right. intro x. apply R.
    - intros a b c Hab Hbc. destruct Hab as [Ha | Hab]; [left; assumption|].
      destruct Hbc as [Hb | Hbc].
      + left. apply sbot_down with b; [right; assumption | assumption].
      + right. intro x. apply T with (b x); auto.
  Qed.

  Lemma sle_partial_order : partial_order sle ssim.
  Proof.
    split; [apply sle_preorder|].
    intros d d'. split.
    - intros [[Hb Hb'] | H].
      + split; left; assumption.
      + split; right; intro x; apply H.
    - intros [H1 H2].
      destruct H1 as [Hb | H1].
      + left. split; [assumption|]. apply sbot_down with d; assumption.
      + destruct H2 as [Hb' | H2].
        * left. split; [|assumption].
          apply sbot_down with d'; [right; assumption | assumption].
        * right. intro x. split; auto.
  Qed.

  Variables (lub glb : (L -> Prop) -> L).
  Hypothesis Hlub : forall S, is_lub le S (lub S).
  Hypothesis Hglb : forall S, is_glb le S (glb S).

  Definition slub (S : (X -> L) -> Prop) : X -> L :=
    fun x => lub (fun a => exists d, S d /\ ~ sbot d /\ a = d x).
  Definition sglb (S : (X -> L) -> Prop) : X -> L :=
    fun x => glb (fun a => exists d, S d /\ a = d x).

  Lemma slub_is_lub S : is_lub sle S (slub S).
  Proof.
    split.
    - intros d Hd. destruct (classic (sbot d)) as [Hb | Hnb]; [left; assumption|].
      right. intro x. apply (proj1 (Hlub _)). exists d. auto.
    - intros v Hv. right. intro x. apply (proj2 (Hlub _)).
      intros a [d [Hd [Hnb ->]]].
      destruct (Hv d Hd) as [Hb | H]; [contradiction | apply H].
  Qed.

  Lemma sglb_is_glb S : is_glb sle S (sglb S).
  Proof.
    split.
    - intros d Hd. right. intro x. apply (proj1 (Hglb _)). exists d; auto.
    - intros v Hv. destruct (classic (sbot v)) as [Hb | Hnb]; [left; assumption|].
      right. intro x. apply (proj2 (Hglb _)). intros a [d [Hd ->]].
      destruct (Hv d Hd) as [Hb | H]; [contradiction | apply H].
  Qed.

  Theorem smash_complete_lattice : complete_lattice sle ssim.
  Proof.
    split; [apply sle_partial_order|]. split; intro S.
    - exists (slub S). apply slub_is_lub.
    - exists (sglb S). apply sglb_is_glb.
  Qed.
End Smash.

(* ====================================================================== *)
(** * 3. Floor and ceiling of real numbers                                 *)
(* ====================================================================== *)

(** The semantics of the division constraints is stated, as in the paper,
    with the division in the real numbers followed by the floor or ceiling
    function.  We relate them to the Euclidean division of [Z]. *)

Definition floorR (r : R) : Z := up r - 1.
Definition ceilR (r : R) : Z := - floorR (- r).

Lemma floorR_spec r : (IZR (floorR r) <= r < IZR (floorR r) + 1)%R.
Proof.
  unfold floorR. rewrite minus_IZR. destruct (archimed r). lra.
Qed.

Lemma ceilR_spec r : (IZR (ceilR r) - 1 < r <= IZR (ceilR r))%R.
Proof.
  unfold ceilR. rewrite opp_IZR. destruct (floorR_spec (- r)). lra.
Qed.

Lemma floorR_unique r z : (IZR z <= r < IZR z + 1)%R -> floorR r = z.
Proof.
  intros [H1 H2]. destruct (floorR_spec r) as [H3 H4].
  assert (floorR r < z + 1). { apply lt_IZR. rewrite plus_IZR. lra. }
  assert (z < floorR r + 1). { apply lt_IZR. rewrite plus_IZR. lra. }
  lia.
Qed.

Lemma floorR_div y z : z <> 0 -> floorR (IZR y / IZR z) = y / z.
Proof.
  intro Hz. apply floorR_unique.
  pose proof (Z.div_mod y z Hz) as E.
  assert (EY : IZR y = (IZR z * IZR (y / z) + IZR (y mod z))%R).
  { rewrite <- mult_IZR, <- plus_IZR. f_equal. exact E. }
  assert (Hz' : IZR z <> 0%R). { intro H. apply Hz. apply eq_IZR. exact H. }
  assert (EQ : (IZR y / IZR z = IZR (y / z) + IZR (y mod z) * / IZR z)%R).
  { rewrite EY. field. assumption. }
  rewrite EQ.
  pose proof (Rinv_r (IZR z) Hz') as Hinv.
  destruct (Z_lt_le_dec 0 z) as [Hpos | Hneg].
  - destruct (Z.mod_pos_bound y z Hpos) as [M1 M2].
    apply IZR_le in M1. apply IZR_lt in M2.
    assert (Hp : (0 < IZR z)%R) by (apply IZR_lt; assumption).
    assert (Hi : (0 < / IZR z)%R) by (apply Rinv_0_lt_compat; assumption).
    assert (B1 : (0 <= IZR (y mod z) * / IZR z)%R).
    { apply Rmult_le_pos; lra. }
    assert (B2 : (IZR (y mod z) * / IZR z < IZR z * / IZR z)%R).
    { apply Rmult_lt_compat_r; assumption. }
    lra.
  - assert (Hlt : z < 0) by lia.
    destruct (Z.mod_neg_bound y z Hlt) as [M1 M2].
    apply IZR_lt in M1. apply IZR_le in M2.
    assert (Hp : (IZR z < 0)%R) by (apply IZR_lt; assumption).
    assert (Hi : (/ IZR z < 0)%R) by (apply Rinv_lt_0_compat; assumption).
    assert (B1 : (0 <= (- IZR (y mod z)) * (- / IZR z))%R).
    { apply Rmult_le_pos; lra. }
    assert (B2 : ((- IZR (y mod z)) * (- / IZR z) < (- IZR z) * (- / IZR z))%R).
    { apply Rmult_lt_compat_r; lra. }
    lra.
Qed.

Lemma ceilR_div y z : z <> 0 -> ceilR (IZR y / IZR z) = - ((- y) / z).
Proof.
  intro Hz. unfold ceilR. f_equal.
  assert (Hz' : IZR z <> 0%R). { intro H. apply Hz. apply eq_IZR. exact H. }
  replace (- (IZR y / IZR z))%R with (IZR (- y) / IZR z)%R.
  - apply floorR_div; assumption.
  - rewrite opp_IZR. field. assumption.
Qed.

Lemma Rdiv_sign y z : z <> 0 -> ((0 <= IZR y / IZR z)%R <-> 0 <= y * z).
Proof.
  intro Hz.
  assert (Hz' : IZR z <> 0%R). { intro H. apply Hz. apply eq_IZR. exact H. }
  assert (Hi' : (/ IZR z <> 0)%R) by (apply Rinv_neq_0_compat; assumption).
  assert (E1 : (IZR y / IZR z = (IZR y * IZR z) * (/ IZR z * / IZR z))%R).
  { field. assumption. }
  assert (E2 : (IZR y * IZR z = (IZR y / IZR z) * (IZR z * IZR z))%R).
  { field. assumption. }
  assert (P1 : (0 < IZR z * IZR z)%R).
  { destruct (Rtotal_order (IZR z) 0) as [H | [H | H]]; [nra | contradiction | nra]. }
  assert (P2 : (0 < / IZR z * / IZR z)%R).
  { destruct (Rtotal_order (/ IZR z) 0) as [H | [H | H]]; [nra | contradiction | nra]. }
  split; intro H.
  - apply le_IZR. rewrite mult_IZR, E2. apply Rmult_le_pos; lra.
  - rewrite E1. apply Rmult_le_pos; [|lra].
    rewrite <- mult_IZR. apply IZR_le. assumption.
Qed.

(* ====================================================================== *)
(** * 4. Extended integers                                                 *)
(* ====================================================================== *)

Inductive Zinf : Type := NInf | Fin (z : Z) | PInf.

Definition zle (a b : Zinf) : Prop :=
  match a, b with
  | NInf, _ => True
  | _, PInf => True
  | Fin x, Fin y => x <= y
  | _, _ => False
  end.

Definition zlt (a b : Zinf) : Prop :=
  match a, b with
  | Fin x, Fin y => x < y
  | NInf, Fin _ | NInf, PInf | Fin _, PInf => True
  | _, _ => False
  end.

Definition zleb (a b : Zinf) : bool :=
  match a, b with
  | NInf, _ => true
  | _, PInf => true
  | Fin x, Fin y => x <=? y
  | _, _ => false
  end.

Definition zltb (a b : Zinf) : bool :=
  match a, b with
  | Fin x, Fin y => x <? y
  | NInf, Fin _ | NInf, PInf | Fin _, PInf => true
  | _, _ => false
  end.

Definition zeqb (a b : Zinf) : bool :=
  match a, b with
  | NInf, NInf | PInf, PInf => true
  | Fin x, Fin y => x =? y
  | _, _ => false
  end.

Definition zmin (a b : Zinf) : Zinf := if zleb a b then a else b.
Definition zmax (a b : Zinf) : Zinf := if zleb a b then b else a.
Definition zmin4 (a b c d : Zinf) : Zinf := zmin (zmin a b) (zmin c d).
Definition zmax4 (a b c d : Zinf) : Zinf := zmax (zmax a b) (zmax c d).

(** Case analysis on the boolean comparisons of [Z]. *)
Ltac zbcase t Ht Hf :=
  let b := fresh "b" in
  let E := fresh "E" in
  remember t as b eqn:E in *; symmetry in E; destruct b;
  [apply Ht in E | apply Hf in E].

Ltac zb1 :=
  match goal with
  | H : context [Z.leb ?a ?b] |- _ => zbcase (Z.leb a b) (Z.leb_le a b) (Z.leb_gt a b)
  | |- context [Z.leb ?a ?b] => zbcase (Z.leb a b) (Z.leb_le a b) (Z.leb_gt a b)
  | H : context [Z.ltb ?a ?b] |- _ => zbcase (Z.ltb a b) (Z.ltb_lt a b) (Z.ltb_ge a b)
  | |- context [Z.ltb ?a ?b] => zbcase (Z.ltb a b) (Z.ltb_lt a b) (Z.ltb_ge a b)
  | H : context [Z.eqb ?a ?b] |- _ => zbcase (Z.eqb a b) (Z.eqb_eq a b) (Z.eqb_neq a b)
  | |- context [Z.eqb ?a ?b] => zbcase (Z.eqb a b) (Z.eqb_eq a b) (Z.eqb_neq a b)
  end.

Ltac zb := repeat (zb1; simpl in *; try lia).

Ltac zdestruct := repeat match goal with a : Zinf |- _ => destruct a end.

Ltac zfinish :=
  try solve [ exact I | lia | tauto | congruence | discriminate
            | f_equal; lia
            | intuition (try lia; try congruence; try discriminate) ].

Ltac zsolve := intros; zdestruct; simpl in *; zb; zfinish.

Lemma zleb_spec a b : zleb a b = true <-> zle a b.
Proof. zsolve. Qed.

Lemma zltb_spec a b : zltb a b = true <-> zlt a b.
Proof. zsolve. Qed.

Lemma zeqb_spec a b : zeqb a b = true <-> a = b.
Proof. zsolve. Qed.

Lemma zle_refl a : zle a a.
Proof. zsolve. Qed.

Lemma zle_trans a b c : zle a b -> zle b c -> zle a c.
Proof. zsolve. Qed.

Lemma zle_antisym a b : zle a b -> zle b a -> a = b.
Proof. zsolve. Qed.

Lemma zle_total a b : zle a b \/ zle b a.
Proof. zsolve. Qed.

Lemma zlt_nle a b : zlt a b <-> ~ zle b a.
Proof. zsolve. Qed.

Lemma zle_nlt a b : zle a b <-> ~ zlt b a.
Proof. zsolve. Qed.

Lemma zlt_le a b : zlt a b -> zle a b.
Proof. zsolve. Qed.

Lemma zle_or_lt a b : zle a b \/ zlt b a.
Proof. zsolve. Qed.

Lemma zmin_l a b : zle (zmin a b) a.
Proof. unfold zmin. zsolve. Qed.

Lemma zmin_r a b : zle (zmin a b) b.
Proof. unfold zmin. zsolve. Qed.

Lemma zmin_glb a b c : zle c a -> zle c b -> zle c (zmin a b).
Proof. unfold zmin. zsolve. Qed.

Lemma zmax_l a b : zle a (zmax a b).
Proof. unfold zmax. zsolve. Qed.

Lemma zmax_r a b : zle b (zmax a b).
Proof. unfold zmax. zsolve. Qed.

Lemma zmax_lub a b c : zle a c -> zle b c -> zle (zmax a b) c.
Proof. unfold zmax. zsolve. Qed.

Lemma zmin_cases a b : zmin a b = a \/ zmin a b = b.
Proof. unfold zmin. destruct (zleb a b); auto. Qed.

Lemma zmax_cases a b : zmax a b = a \/ zmax a b = b.
Proof. unfold zmax. destruct (zleb a b); auto. Qed.

(** ** Arithmetic over extended integers (Figure 1-I) *)

Definition zneg (a : Zinf) : Zinf :=
  match a with
  | NInf => PInf
  | Fin x => Fin (- x)
  | PInf => NInf
  end.

Definition zadd (a b : Zinf) : Zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x + y)
  | Fin _, _ => b
  | _, _ => a
  end.

Definition zsub (a b : Zinf) : Zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x - y)
  | Fin _, _ => zneg b
  | _, _ => a
  end.

(** [sgne a b]: the signs of [a] and [b] are identical. *)
Definition sgne (a b : Zinf) : bool := Bool.eqb (zltb a (Fin 0)) (zltb b (Fin 0)).

Definition zmul (a b : Zinf) : Zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x * y)
  | _, _ =>
      if zeqb a (Fin 0) || zeqb b (Fin 0) then Fin 0
      else if sgne a b then PInf else NInf
  end.

(** Floor division; the divisor is never zero when the propagators use it. *)
Definition zfdiv (a b : Zinf) : Zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x / y)
  | _, PInf => if zltb a (Fin 0) then Fin (-1) else Fin 0
  | _, NInf => if zltb (Fin 0) a then Fin (-1) else Fin 0
  | _, Fin y => if 0 <? y then a else zneg a
  end.

Definition zcdiv (a b : Zinf) : Zinf := zneg (zfdiv (zneg a) b).

Lemma zneg_involutive a : zneg (zneg a) = a.
Proof. zsolve. Qed.

Lemma zle_zneg a b : zle (zneg a) (zneg b) <-> zle b a.
Proof. zsolve. Qed.

Lemma zle_zneg_l a b : zle (zneg a) b <-> zle (zneg b) a.
Proof. zsolve. Qed.

Lemma zle_zneg_r a b : zle a (zneg b) <-> zle b (zneg a).
Proof. zsolve. Qed.

(** ** Infimum and supremum of sets of extended integers *)

Lemma Z_least (P : Z -> Prop) (b v : Z) :
  P v -> (forall u, P u -> b <= u) -> exists m, P m /\ forall u, P u -> m <= u.
Proof.
  intros Hv Hb.
  assert (H : forall n : nat, forall w, P w -> w - b <= Z.of_nat n ->
                exists m, P m /\ forall u, P u -> m <= u).
  { induction n; intros w Hw Hn.
    - exists w. split; [assumption|]. intros u Hu.
      pose proof (Hb u Hu). pose proof (Hb w Hw). lia.
    - destruct (classic (exists u, P u /\ u < w)) as [[u [Hu Hlt]] | Hno].
      + apply (IHn u Hu). lia.
      + exists w. split; [assumption|]. intros u Hu.
        destruct (Z_lt_le_dec u w); [|assumption].
        exfalso. apply Hno. exists u; auto. }
  apply (H (Z.to_nat (v - b)) v Hv). pose proof (Hb v Hv). lia.
Qed.

Definition zglb_spec (S : Zinf -> Prop) (m : Zinf) : Prop :=
  (forall e, S e -> zle m e) /\ (forall m', (forall e, S e -> zle m' e) -> zle m' m).

Lemma zglb_exists (S : Zinf -> Prop) : exists! m, zglb_spec S m.
Proof.
  assert (Hex : exists m, zglb_spec S m).
  { destruct (classic (S NInf)) as [HN | HN].
    { exists NInf. split; [intros; exact I | intros m' H; apply H; assumption]. }
    destruct (classic (exists b, forall v, S (Fin v) -> b <= v)) as [[b Hb] | Hunb].
    - destruct (classic (exists v, S (Fin v))) as [[v Hv] | Hnone].
      + destruct (@Z_least (fun v => S (Fin v)) b v Hv Hb) as [m [Hm Hmin]].
        exists (Fin m). split.
        * intros e He. destruct e; simpl;
            [contradiction | apply Hmin; assumption | exact I].
        * intros m' H. apply H; assumption.
      + exists PInf. split.
        * intros e He. destruct e; simpl;
            [contradiction | apply Hnone; eexists; eassumption | exact I].
        * intros m' H. destruct m'; exact I.
    - exists NInf. split; [intros; exact I|].
      intros m' H. destruct m' as [|k|]; simpl; [exact I | | ].
      + apply Hunb. exists k. intros v Hv. exact (H (Fin v) Hv).
      + apply Hunb. exists 0. intros v Hv. destruct (H (Fin v) Hv). }
  destruct Hex as [m Hm]. exists m. split; [assumption|].
  intros m' Hm'. apply zle_antisym.
  - apply (proj2 Hm'). apply (proj1 Hm).
  - apply (proj2 Hm). apply (proj1 Hm').
Qed.

Definition zinf (S : Zinf -> Prop) : Zinf :=
  proj1_sig (constructive_definite_description _ (zglb_exists S)).

Definition zsup (S : Zinf -> Prop) : Zinf :=
  zneg (zinf (fun e => S (zneg e))).

Lemma zinf_lb S e : S e -> zle (zinf S) e.
Proof.
  unfold zinf.
  destruct (constructive_definite_description _ (zglb_exists S)) as [m [H1 H2]].
  simpl. apply H1.
Qed.

Lemma zinf_glb S m : (forall e, S e -> zle m e) -> zle m (zinf S).
Proof.
  unfold zinf.
  destruct (constructive_definite_description _ (zglb_exists S)) as [m' [H1 H2]].
  simpl. apply H2.
Qed.

Lemma zsup_ub S e : S e -> zle e (zsup S).
Proof.
  intro He. unfold zsup. apply zle_zneg_r. apply zinf_lb.
  rewrite zneg_involutive. assumption.
Qed.

Lemma zsup_lub S m : (forall e, S e -> zle e m) -> zle (zsup S) m.
Proof.
  intro H. unfold zsup. apply zle_zneg_l. apply zinf_glb.
  intros e He. apply zle_zneg_l. apply H. assumption.
Qed.

(* ====================================================================== *)
(** * 5. Intervals                                                         *)
(* ====================================================================== *)

Definition Itv : Type := (Zinf * Zinf)%type.

Definition itop : Itv := (NInf, PInf).
Definition ibot : Itv := (PInf, NInf).

(** Concretization of an interval. *)
Definition gamma_i (i : Itv) : Z -> Prop :=
  fun v => zle (fst i) (Fin v) /\ zle (Fin v) (snd i).

(** Order, join and meet of the lattice <I, ≼, ⋎, ⋏>. *)
Definition ile (i j : Itv) : Prop := zle (fst j) (fst i) /\ zle (snd i) (snd j).
Definition ijoin (i j : Itv) : Itv := (zmin (fst i) (fst j), zmax (snd i) (snd j)).
Definition imeet (i j : Itv) : Itv := (zmax (fst i) (fst j), zmin (snd i) (snd j)).

(** Empty intervals. *)
Definition isbot (i : Itv) : Prop :=
  zlt (snd i) (fst i) \/ fst i = PInf \/ snd i = NInf.
Definition isbotb (i : Itv) : bool :=
  zltb (snd i) (fst i) || zeqb (fst i) PInf || zeqb (snd i) NInf.

(** The lattice of intervals where all empty intervals are equivalent. *)
Definition isim (i j : Itv) : Prop := (isbot i /\ isbot j) \/ i = j.
Definition ble (i j : Itv) : Prop := isbot i \/ ile i j.
Definition bjoin (i j : Itv) : Itv :=
  if isbotb i then j else if isbotb j then i else ijoin i j.
Definition bmeet (i j : Itv) : Itv := imeet i j.

Ltac idestruct :=
  repeat match goal with i : Itv |- _ => destruct i end.

Ltac iunfold :=
  unfold isim, ble, bmeet, ile, ijoin, imeet, isbot, isbotb, gamma_i, itop, ibot,
         zmin4, zmax4, zmin, zmax in *.

Ltac isolve := intros; idestruct; iunfold; zsolve.

Lemma isbotb_spec i : isbotb i = true <-> isbot i.
Proof. isolve. Qed.

Lemma isbotb_false i : isbotb i = false <-> ~ isbot i.
Proof.
  rewrite <- isbotb_spec. destruct (isbotb i); split; congruence.
Qed.

Lemma isbot_dec i : {isbot i} + {~ isbot i}.
Proof.
  destruct (isbotb i) eqn:E; [left; apply isbotb_spec | right; apply isbotb_false];
    assumption.
Qed.

Lemma ile_refl i : ile i i.
Proof. split; apply zle_refl. Qed.

Lemma ile_trans i j k : ile i j -> ile j k -> ile i k.
Proof. intros [H1 H2] [H3 H4]. split; eapply zle_trans; eauto. Qed.

Lemma ile_antisym i j : ile i j -> ile j i -> i = j.
Proof.
  destruct i, j. intros [H1 H2] [H3 H4]. simpl in *.
  f_equal; apply zle_antisym; assumption.
Qed.

Lemma isbot_down i j : ile i j -> isbot j -> isbot i.
Proof. isolve. Qed.

Lemma gamma_isbot i v : gamma_i i v -> ~ isbot i.
Proof. isolve. Qed.

Lemma isbot_gamma i v : isbot i -> ~ gamma_i i v.
Proof. intros H G. exact (gamma_isbot G H). Qed.

Lemma ile_gamma i j v : ile i j -> gamma_i i v -> gamma_i j v.
Proof.
  intros [H1 H2] [H3 H4]. split; eapply zle_trans; eauto.
Qed.

Lemma ble_gamma i j v : ble i j -> gamma_i i v -> gamma_i j v.
Proof.
  intros [H | H] G; [exfalso; exact (gamma_isbot G H) | eapply ile_gamma; eauto].
Qed.

Lemma gamma_imeet i j v : gamma_i (imeet i j) v <-> gamma_i i v /\ gamma_i j v.
Proof. isolve. Qed.

Lemma imeet_ile_l i j : ile (imeet i j) i.
Proof. split; [apply zmax_l | apply zmin_l]. Qed.

Lemma imeet_ile_r i j : ile (imeet i j) j.
Proof. split; [apply zmax_r | apply zmin_r]. Qed.

Lemma imeet_glb i j k : ile k i -> ile k j -> ile k (imeet i j).
Proof. intros [H1 H2] [H3 H4]. split; [apply zmax_lub | apply zmin_glb]; assumption. Qed.

(* ---------------------------------------------------------------------- *)
(** ** Claim 7: <I, ≼, ⋎, ⋏> is a lattice                                  *)
(* ---------------------------------------------------------------------- *)

Lemma ile_preorder : preorder ile.
Proof. split; [apply ile_refl | apply ile_trans]. Qed.

Theorem claim_7_interval_lattice : lattice ile eq ijoin imeet.
Proof.
  split; [split; [apply ile_preorder|] | split].
  - intros i j. split.
    + intros ->. split; apply ile_refl.
    + intros [H1 H2]. apply ile_antisym; assumption.
  - intros i j. split.
    + intros k [-> | ->]; (split; [first [apply zmin_l | apply zmin_r]
                                  | first [apply zmax_l | apply zmax_r]]).
    + intros k Hk.
      destruct (Hk i (or_introl eq_refl)) as [H1 H2].
      destruct (Hk j (or_intror eq_refl)) as [H3 H4].
      split; [apply zmin_glb | apply zmax_lub]; assumption.
  - intros i j. split.
    + intros k [-> | ->]; [apply imeet_ile_l | apply imeet_ile_r].
    + intros k Hk. apply imeet_glb; apply Hk; [left | right]; reflexivity.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Claim 8: the quotient of intervals is a complete lattice            *)
(* ---------------------------------------------------------------------- *)

Lemma ble_preorder : preorder ble.
Proof.
  split.
  - intro i. right. apply ile_refl.
  - intros i j k [H | H] H'; [left; assumption|].
    destruct H' as [H' | H'].
    + left. eapply isbot_down; eauto.
    + right. eapply ile_trans; eauto.
Qed.

Lemma ble_partial_order : partial_order ble isim.
Proof.
  split; [apply ble_preorder|].
  intros i j. split.
  - intros [[Hi Hj] | ->].
    + split; left; assumption.
    + split; right; apply ile_refl.
  - intros [[Hi | Hij] [Hj | Hji]].
    + left; auto.
    + left. split; [assumption|]. eapply isbot_down; eauto.
    + left. split; [|assumption]. eapply isbot_down; eauto.
    + right. apply ile_antisym; assumption.
Qed.

Lemma ble_nonbot i j : ble i j -> ~ isbot i -> ile i j.
Proof. intros [H | H] Hn; [contradiction | assumption]. Qed.

Lemma ble_nonbot_r i j : ble i j -> ~ isbot i -> ~ isbot j.
Proof.
  intros H Hn Hj. apply Hn. destruct H as [H | H]; [assumption|].
  eapply isbot_down; eauto.
Qed.

Lemma bjoin_lub i j : is_lub ble (pair_set i j) (bjoin i j).
Proof.
  unfold bjoin.
  destruct (isbotb i) eqn:Ei.
  { apply isbotb_spec in Ei. split.
    - intros k [-> | ->]; [left; assumption | right; apply ile_refl].
    - intros k Hk. apply Hk. right; reflexivity. }
  apply isbotb_false in Ei.
  destruct (isbotb j) eqn:Ej.
  { apply isbotb_spec in Ej. split.
    - intros k [-> | ->]; [right; apply ile_refl | left; assumption].
    - intros k Hk. apply Hk. left; reflexivity. }
  apply isbotb_false in Ej.
  destruct claim_7_interval_lattice as [_ [J _]].
  destruct (J i j) as [U L]. split.
  - intros k Hk. right. apply U, Hk.
  - intros k Hk. right. apply L. intros c [-> | ->].
    + apply ble_nonbot; [apply Hk; left; reflexivity | assumption].
    + apply ble_nonbot; [apply Hk; right; reflexivity | assumption].
Qed.

Lemma bmeet_glb i j : is_glb ble (pair_set i j) (bmeet i j).
Proof.
  split.
  - intros k [-> | ->]; right; [apply imeet_ile_l | apply imeet_ile_r].
  - intros k Hk. destruct (isbot_dec k) as [Hb | Hn]; [left; assumption|].
    right. apply imeet_glb; apply ble_nonbot; try assumption;
      apply Hk; [left | right]; reflexivity.
Qed.

(** Arbitrary least upper bounds and greatest lower bounds. *)
Definition ilub (T : Itv -> Prop) : Itv :=
  (zinf (fun e => exists i, T i /\ ~ isbot i /\ e = fst i),
   zsup (fun e => exists i, T i /\ ~ isbot i /\ e = snd i)).

Definition iglb (T : Itv -> Prop) : Itv :=
  (zsup (fun e => exists i, T i /\ e = fst i),
   zinf (fun e => exists i, T i /\ e = snd i)).

Lemma ilub_is_lub T : is_lub ble T (ilub T).
Proof.
  split.
  - intros i Hi. destruct (isbot_dec i) as [Hb | Hn]; [left; assumption|].
    right. split; simpl.
    + apply zinf_lb. exists i; auto.
    + apply zsup_ub. exists i; auto.
  - intros k Hk. right. split; simpl.
    + apply zinf_glb. intros e [i [Hi [Hn ->]]].
      apply (ble_nonbot (Hk i Hi) Hn).
    + apply zsup_lub. intros e [i [Hi [Hn ->]]].
      apply (ble_nonbot (Hk i Hi) Hn).
Qed.

Lemma iglb_is_glb T : is_glb ble T (iglb T).
Proof.
  split.
  - intros i Hi. right. split; simpl.
    + apply zsup_ub. exists i; auto.
    + apply zinf_lb. exists i; auto.
  - intros k Hk. destruct (isbot_dec k) as [Hb | Hn]; [left; assumption|].
    right. split; simpl.
    + apply zsup_lub. intros e [i [Hi ->]].
      apply (ble_nonbot (Hk i Hi) Hn).
    + apply zinf_glb. intros e [i [Hi ->]].
      apply (ble_nonbot (Hk i Hi) Hn).
Qed.

Theorem claim_8_interval_complete_lattice :
  lattice ble isim bjoin bmeet
  /\ complete_lattice ble isim
  /\ (forall i, ble i itop)
  /\ (forall b i, isbot b -> ble b i).
Proof.
  split; [|split; [|split]].
  - split; [apply ble_partial_order|]. split; [apply bjoin_lub | apply bmeet_glb].
  - split; [apply ble_partial_order|]. split; intro T.
    + exists (ilub T). apply ilub_is_lub.
    + exists (iglb T). apply iglb_is_glb.
  - intro i. right. split; simpl; [exact I | destruct (snd i); exact I].
  - intros b i H. left. assumption.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Claim 9: Galois connection between sets of integers and intervals   *)
(* ---------------------------------------------------------------------- *)

Definition fin_set (S : Z -> Prop) : Zinf -> Prop := fun e => exists v, S v /\ e = Fin v.

Definition ainf (S : Z -> Prop) : Zinf := zinf (fin_set S).
Definition asup (S : Z -> Prop) : Zinf := zsup (fin_set S).

Definition alpha_i (S : Z -> Prop) : Itv := (ainf S, asup S).

Lemma ainf_lb S v : S v -> zle (ainf S) (Fin v).
Proof. intro H. apply zinf_lb. exists v; auto. Qed.

Lemma asup_ub S v : S v -> zle (Fin v) (asup S).
Proof. intro H. apply zsup_ub. exists v; auto. Qed.

Lemma ainf_glb S m : (forall v, S v -> zle m (Fin v)) -> zle m (ainf S).
Proof. intro H. apply zinf_glb. intros e [v [Hv ->]]. auto. Qed.

Lemma asup_lub S m : (forall v, S v -> zle (Fin v) m) -> zle (asup S) m.
Proof. intro H. apply zsup_lub. intros e [v [Hv ->]]. auto. Qed.

Lemma alpha_i_gamma S v : S v -> gamma_i (alpha_i S) v.
Proof. intro H. split; [apply ainf_lb | apply asup_ub]; assumption. Qed.

Theorem claim_9_interval_galois : galois subset ble alpha_i gamma_i.
Proof.
  intros S i. split.
  - intros H v Hv. apply (ble_gamma H). apply alpha_i_gamma; assumption.
  - intro H. right. split; simpl.
    + apply ainf_glb. intros v Hv. apply (H v Hv).
    + apply asup_lub. intros v Hv. apply (H v Hv).
Qed.

(* ====================================================================== *)
(** * 6. Hulls: a relational characterization of [alpha_i]                 *)
(* ====================================================================== *)

(** [lower_tight S l]: the infimum of [S] is below [l];
    [upper_tight S u]: the supremum of [S] is above [u]. *)
Definition lower_tight (S : Z -> Prop) (l : Zinf) : Prop :=
  forall m : Z, (forall v, S v -> m <= v) -> zle (Fin m) l.
Definition upper_tight (S : Z -> Prop) (u : Zinf) : Prop :=
  forall m : Z, (forall v, S v -> v <= m) -> zle u (Fin m).

(** [hull S i]: [i] is the smallest interval containing [S]. *)
Definition hull (S : Z -> Prop) (i : Itv) : Prop :=
  (forall v, S v -> gamma_i i v) /\ lower_tight S (fst i) /\ upper_tight S (snd i).

Lemma lower_tight_subset S S' l : subset S S' -> lower_tight S l -> lower_tight S' l.
Proof. intros H T m Hm. apply T. intros v Hv. apply Hm, H, Hv. Qed.

Lemma upper_tight_subset S S' u : subset S S' -> upper_tight S u -> upper_tight S' u.
Proof. intros H T m Hm. apply T. intros v Hv. apply Hm, H, Hv. Qed.

Lemma lower_tight_zmin S a b : lower_tight S a -> lower_tight S b -> lower_tight S (zmin a b).
Proof. intros Ha Hb. destruct (zmin_cases a b) as [-> | ->]; assumption. Qed.

Lemma upper_tight_zmax S a b : upper_tight S a -> upper_tight S b -> upper_tight S (zmax a b).
Proof. intros Ha Hb. destruct (zmax_cases a b) as [-> | ->]; assumption. Qed.

Lemma lower_tight_fin (S : Z -> Prop) v v' : S v' -> v' <= v -> lower_tight S (Fin v).
Proof. intros Hv Hle m Hm. simpl. specialize (Hm v' Hv). lia. Qed.

Lemma upper_tight_fin (S : Z -> Prop) v v' : S v' -> v <= v' -> upper_tight S (Fin v).
Proof. intros Hv Hle m Hm. simpl. specialize (Hm v' Hv). lia. Qed.

Lemma lower_tight_pinf S : lower_tight S PInf.
Proof. intros m _. exact I. Qed.

Lemma upper_tight_ninf S : upper_tight S NInf.
Proof. intros m _. exact I. Qed.

Lemma lower_tight_ninf (S : Z -> Prop) :
  (forall m, exists v, S v /\ v < m) -> lower_tight S NInf.
Proof.
  intros H m Hm. destruct (H m) as [v [Hv Hlt]]. specialize (Hm v Hv). simpl. lia.
Qed.

Lemma upper_tight_pinf (S : Z -> Prop) :
  (forall m, exists v, S v /\ m < v) -> upper_tight S PInf.
Proof.
  intros H m Hm. destruct (H m) as [v [Hv Hlt]]. specialize (Hm v Hv). simpl. lia.
Qed.

Lemma lower_tight_ainf S l :
  lower_tight S l -> (forall v, S v -> zle l (Fin v)) -> l = ainf S.
Proof.
  intros T Hl. apply zle_antisym.
  - apply ainf_glb; assumption.
  - destruct (ainf S) eqn:E.
    + exact I.
    + apply T. intros v Hv. pose proof (ainf_lb S v Hv) as H. rewrite E in H. exact H.
    + assert (Hemp : forall v, ~ S v).
      { intros v Hv. pose proof (ainf_lb S v Hv) as H. rewrite E in H. exact H. }
      destruct l as [|k|]; [ | | exact I]; exfalso.
      * assert (H0 : zle (Fin 0) NInf) by (apply T; intros v Hv; destruct (Hemp v Hv)).
        exact H0.
      * assert (H0 : zle (Fin (k + 1)) (Fin k)) by (apply T; intros v Hv; destruct (Hemp v Hv)).
        simpl in H0. lia.
Qed.

Lemma upper_tight_asup S u :
  upper_tight S u -> (forall v, S v -> zle (Fin v) u) -> u = asup S.
Proof.
  intros T Hu. apply zle_antisym.
  - destruct (asup S) eqn:E.
    + assert (Hemp : forall v, ~ S v).
      { intros v Hv. pose proof (asup_ub S v Hv) as H. rewrite E in H. exact H. }
      destruct u as [|k|]; [exact I | | ]; exfalso.
      * assert (H0 : zle (Fin k) (Fin (k - 1))) by (apply T; intros v Hv; destruct (Hemp v Hv)).
        simpl in H0. lia.
      * assert (H0 : zle PInf (Fin 0)) by (apply T; intros v Hv; destruct (Hemp v Hv)).
        exact H0.
    + apply T. intros v Hv. pose proof (asup_ub S v Hv) as H. rewrite E in H. exact H.
    + destruct u; exact I.
  - apply asup_lub; assumption.
Qed.

Lemma hull_unique S i : hull S i -> i = alpha_i S.
Proof.
  destruct i as [l u]. intros [Hs [Hl Hu]]. unfold alpha_i. simpl in *. f_equal.
  - apply lower_tight_ainf; [assumption | intros v Hv; apply (Hs v Hv)].
  - apply upper_tight_asup; [assumption | intros v Hv; apply (Hs v Hv)].
Qed.

Lemma alpha_hull S : hull S (alpha_i S).
Proof.
  split; [|split].
  - intros v Hv. apply alpha_i_gamma; assumption.
  - intros m Hm. unfold alpha_i. cbn [fst snd]. apply ainf_glb.
    intros v Hv. simpl. apply Hm; assumption.
  - intros m Hm. unfold alpha_i. cbn [fst snd]. apply asup_lub.
    intros v Hv. simpl. apply Hm; assumption.
Qed.

Lemma hull_ext S S' i : same_set S S' -> hull S i -> hull S' i.
Proof.
  intros E [Hs [Hl Hu]]. split; [|split].
  - intros v Hv. apply Hs, E, Hv.
  - apply lower_tight_subset with S; [intros v Hv; apply E, Hv | assumption].
  - apply upper_tight_subset with S; [intros v Hv; apply E, Hv | assumption].
Qed.

Lemma alpha_i_ext S S' : same_set S S' -> alpha_i S = alpha_i S'.
Proof.
  intro E. apply hull_unique. apply hull_ext with S; [assumption | apply alpha_hull].
Qed.

Lemma alpha_i_mono S S' : subset S S' -> ile (alpha_i S) (alpha_i S').
Proof.
  intro H. split; simpl.
  - apply ainf_glb. intros v Hv. apply ainf_lb, H, Hv.
  - apply asup_lub. intros v Hv. apply asup_ub, H, Hv.
Qed.

Lemma alpha_i_nonbot (S : Z -> Prop) v : S v -> ~ isbot (alpha_i S).
Proof. intro H. apply gamma_isbot with v. apply alpha_i_gamma; assumption. Qed.

Lemma ainf_empty S : (forall v, ~ S v) -> ainf S = PInf.
Proof.
  intro H. assert (Hle : zle PInf (ainf S)).
  { apply ainf_glb. intros v Hv. destruct (H v Hv). }
  destruct (ainf S); simpl in Hle; try contradiction; reflexivity.
Qed.

Lemma asup_empty S : (forall v, ~ S v) -> asup S = NInf.
Proof.
  intro H. assert (Hle : zle (asup S) NInf).
  { apply asup_lub. intros v Hv. destruct (H v Hv). }
  destruct (asup S); simpl in Hle; try contradiction; reflexivity.
Qed.

Lemma alpha_i_empty S : (forall v, ~ S v) -> alpha_i S = ibot.
Proof.
  intro H. unfold alpha_i, ibot. rewrite ainf_empty, asup_empty by assumption.
  reflexivity.
Qed.

Lemma isbot_ibot : isbot ibot.
Proof. right; left; reflexivity. Qed.

Lemma nonbot_cases l u : ~ isbot (l, u) -> zle l u /\ l <> PInf /\ u <> NInf.
Proof. isolve. Qed.

Lemma nonbot_intro l u : zle l u -> l <> PInf -> u <> NInf -> ~ isbot (l, u).
Proof. isolve. Qed.

Definition pick (i : Itv) : Z :=
  match i with
  | (Fin l, _) => l
  | (_, Fin u) => u
  | _ => 0
  end.

Lemma nonbot_pick i : ~ isbot i -> gamma_i i (pick i).
Proof. unfold pick. isolve. Qed.

Lemma nonbot_exists i : ~ isbot i -> exists v, gamma_i i v.
Proof. intro H. exists (pick i). apply nonbot_pick; assumption. Qed.

Lemma hull_gamma i : ~ isbot i -> hull (gamma_i i) i.
Proof.
  destruct i as [l u]. intro Hn. apply nonbot_cases in Hn. destruct Hn as [H1 [H2 H3]].
  split; [auto | split]; simpl.
  - intros m Hm. destruct l as [|a|]; simpl.
    + destruct u as [|b|]; [congruence | | ].
      * assert (H : m <= Z.min (m - 1) b) by (apply Hm; split; simpl; [exact I | lia]).
        lia.
      * assert (H : m <= m - 1) by (apply Hm; split; exact I). lia.
    + apply Hm. split; simpl; [lia | exact H1].
    + exact I.
  - intros m Hm. destruct u as [|b|]; simpl.
    + exact I.
    + apply Hm. split; simpl; [exact H1 | lia].
    + destruct l as [|a|]; [ | | congruence].
      * assert (H : m + 1 <= m) by (apply Hm; split; exact I). lia.
      * assert (H : Z.max (m + 1) a <= m) by (apply Hm; split; simpl; [lia | exact I]).
        lia.
Qed.

Lemma alpha_gamma i : ~ isbot i -> alpha_i (gamma_i i) = i.
Proof. intro H. symmetry. apply hull_unique, hull_gamma, H. Qed.

(** An interval that soundly contains [S] and is tight when it is not
    empty is (equivalent to) the abstraction of [S]. *)
Lemma isim_alpha_intro S i :
  (forall v, S v -> gamma_i i v) ->
  (~ isbot i -> lower_tight S (fst i) /\ upper_tight S (snd i)) ->
  isim i (alpha_i S).
Proof.
  intros Hs Ht. destruct (isbot_dec i) as [Hb | Hn].
  - left. split; [assumption|]. rewrite alpha_i_empty; [apply isbot_ibot|].
    intros v Hv. exact (isbot_gamma Hb (Hs v Hv)).
  - right. apply hull_unique. destruct (Ht Hn). split; [|split]; assumption.
Qed.

Lemma gamma_alpha_between S n :
  gamma_i (alpha_i S) n -> exists s1 s2, S s1 /\ S s2 /\ s1 <= n <= s2.
Proof.
  intros [H1 H2]. unfold alpha_i in *. cbn [fst snd] in *.
  assert (E1 : exists s1, S s1 /\ s1 <= n).
  { apply NNPP. intro Hno.
    assert (H : zle (Fin (n + 1)) (ainf S)).
    { apply ainf_glb. intros v Hv. simpl.
      destruct (Z_le_gt_dec v n); [|lia]. exfalso. apply Hno. exists v; auto. }
    pose proof (zle_trans _ _ _ H H1) as H0. simpl in H0. lia. }
  assert (E2 : exists s2, S s2 /\ n <= s2).
  { apply NNPP. intro Hno.
    assert (H : zle (asup S) (Fin (n - 1))).
    { apply asup_lub. intros v Hv. simpl.
      destruct (Z_le_gt_dec n v); [|lia]. exfalso. apply Hno. exists v; auto. }
    pose proof (zle_trans _ _ _ H2 H) as H0. simpl in H0. lia. }
  destruct E1 as [s1 [A1 B1]]. destruct E2 as [s2 [A2 B2]].
  exists s1, s2. auto.
Qed.

(** Hull of a union of convex slices, each of them meeting [Y]. *)
Lemma hull_meet_slices (Y W : Itv) (U : Z -> Prop) :
  hull U W ->
  (forall s, U s -> exists s', U s' /\ gamma_i Y s' /\
      forall v, Z.min s s' <= v <= Z.max s s' -> U v) ->
  hull (fun v => gamma_i Y v /\ U v) (imeet Y W).
Proof.
  intros [Hs [Hl Hu]] Hconn. split; [|split].
  - intros v [HY HU]. apply gamma_imeet. split; [assumption | apply Hs; assumption].
  - intros m Hm. unfold imeet. cbn [fst snd].
    destruct (zle_or_lt (Fin m) (fst Y)) as [Hle | Hlt].
    { eapply zle_trans; [eassumption | apply zmax_l]. }
    eapply zle_trans; [|apply zmax_r].
    apply Hl. intros s Us.
    destruct (Z_le_gt_dec m s) as [|Hgt]; [assumption|]. exfalso.
    destruct (Hconn s Us) as [s' [Us' [Ys' Hseg]]].
    assert (Hms : m <= s') by (apply Hm; split; assumption).
    assert (Hin : gamma_i Y (m - 1) /\ U (m - 1)).
    { split.
      - destruct Ys' as [Y1 Y2]. split.
        + destruct (fst Y); simpl in *; first [exact I | lia | contradiction].
        + eapply zle_trans; [|exact Y2]. simpl. lia.
      - apply Hseg. lia. }
    specialize (Hm (m - 1) Hin). lia.
  - intros m Hm. unfold imeet. cbn [fst snd].
    destruct (zle_or_lt (snd Y) (Fin m)) as [Hle | Hlt].
    { eapply zle_trans; [apply zmin_l | eassumption]. }
    eapply zle_trans; [apply zmin_r|].
    apply Hu. intros s Us.
    destruct (Z_le_gt_dec s m) as [|Hgt]; [assumption|]. exfalso.
    destruct (Hconn s Us) as [s' [Us' [Ys' Hseg]]].
    assert (Hms : s' <= m) by (apply Hm; split; assumption).
    assert (Hin : gamma_i Y (m + 1) /\ U (m + 1)).
    { split.
      - destruct Ys' as [Y1 Y2]. split.
        + eapply zle_trans; [exact Y1|]. simpl. lia.
        + destruct (snd Y); simpl in *; first [exact I | lia | contradiction].
      - apply Hseg. lia. }
    specialize (Hm (m + 1) Hin). lia.
Qed.

(** Limits of sets of integers along the extended integers. *)
Definition approach (P : Z -> Prop) (x : Zinf) : Prop :=
  match x with
  | Fin v => P v
  | NInf => exists v0, forall v, v <= v0 -> P v
  | PInf => exists v0, forall v, v0 <= v -> P v
  end.

Lemma approach_fst i : ~ isbot i -> approach (gamma_i i) (fst i).
Proof.
  destruct i as [l u]. intro H. apply nonbot_cases in H. destruct H as [H1 [H2 H3]].
  destruct l as [|a|]; simpl.
  - destruct u as [|b|]; [congruence | | ].
    + exists b. intros v Hv. split; simpl; [exact I | lia].
    + exists 0. intros v Hv. split; exact I.
  - split; simpl; [lia | exact H1].
  - congruence.
Qed.

Lemma approach_snd i : ~ isbot i -> approach (gamma_i i) (snd i).
Proof.
  destruct i as [l u]. intro H. apply nonbot_cases in H. destruct H as [H1 [H2 H3]].
  destruct u as [|b|]; simpl.
  - congruence.
  - split; simpl; [exact H1 | lia].
  - destruct l as [|a|]; [ | | congruence].
    + exists 0. intros v Hv. split; exact I.
    + exists a. intros v Hv. split; simpl; [lia | exact I].
Qed.

Definition in_hull (S : Z -> Prop) (c : Zinf) : Prop :=
  lower_tight S c /\ upper_tight S c.

Lemma in_hull_fin (S : Z -> Prop) v : S v -> in_hull S (Fin v).
Proof.
  intro H. split; [apply lower_tight_fin with v | apply upper_tight_fin with v];
    auto; lia.
Qed.

Lemma in_hull_pinf (S : Z -> Prop) :
  (forall m, exists v, S v /\ m < v) -> in_hull S PInf.
Proof. intro H. split; [apply lower_tight_pinf | apply upper_tight_pinf, H]. Qed.

Lemma in_hull_ninf (S : Z -> Prop) :
  (forall m, exists v, S v /\ v < m) -> in_hull S NInf.
Proof. intro H. split; [apply lower_tight_ninf, H | apply upper_tight_ninf]. Qed.

Lemma zmin4_le a b c d : zle (zmin4 a b c d) a /\ zle (zmin4 a b c d) b
  /\ zle (zmin4 a b c d) c /\ zle (zmin4 a b c d) d.
Proof.
  unfold zmin4. repeat split.
  - eapply zle_trans; [apply zmin_l | apply zmin_l].
  - eapply zle_trans; [apply zmin_l | apply zmin_r].
  - eapply zle_trans; [apply zmin_r | apply zmin_l].
  - eapply zle_trans; [apply zmin_r | apply zmin_r].
Qed.

Lemma zmax4_ge a b c d : zle a (zmax4 a b c d) /\ zle b (zmax4 a b c d)
  /\ zle c (zmax4 a b c d) /\ zle d (zmax4 a b c d).
Proof.
  unfold zmax4. repeat split.
  - eapply zle_trans; [apply zmax_l | apply zmax_l].
  - eapply zle_trans; [apply zmax_r | apply zmax_l].
  - eapply zle_trans; [apply zmax_l | apply zmax_r].
  - eapply zle_trans; [apply zmax_r | apply zmax_r].
Qed.

Lemma zmin4_glb a b c d m :
  zle m a -> zle m b -> zle m c -> zle m d -> zle m (zmin4 a b c d).
Proof. intros. unfold zmin4. repeat apply zmin_glb; assumption. Qed.

Lemma zmax4_lub a b c d m :
  zle a m -> zle b m -> zle c m -> zle d m -> zle (zmax4 a b c d) m.
Proof. intros. unfold zmax4. repeat apply zmax_lub; assumption. Qed.

Lemma lower_tight_zmin4 S a b c d :
  lower_tight S a -> lower_tight S b -> lower_tight S c -> lower_tight S d ->
  lower_tight S (zmin4 a b c d).
Proof. intros. unfold zmin4. repeat apply lower_tight_zmin; assumption. Qed.

Lemma upper_tight_zmax4 S a b c d :
  upper_tight S a -> upper_tight S b -> upper_tight S c -> upper_tight S d ->
  upper_tight S (zmax4 a b c d).
Proof. intros. unfold zmax4. repeat apply upper_tight_zmax; assumption. Qed.

(* ====================================================================== *)
(** * 7. Interval arithmetic (Figure 1-II)                                 *)
(* ====================================================================== *)

(** [notin v i]: the test "v ∉ i". *)
Definition notin (v : Z) (i : Itv) : bool :=
  zltb (Fin v) (fst i) || zltb (snd i) (Fin v).

Definition neqzero (i : Itv) : Itv :=
  (if zeqb (fst i) (Fin 0) then Fin 1 else fst i,
   if zeqb (snd i) (Fin 0) then Fin (-1) else snd i).

Definition ineg (i : Itv) : Itv := (zneg (snd i), zneg (fst i)).
Definition iadd (i j : Itv) : Itv := (zadd (fst i) (fst j), zadd (snd i) (snd j)).
Definition isub (i j : Itv) : Itv := (zsub (fst i) (snd j), zsub (snd i) (fst j)).
Definition imul (i j : Itv) : Itv :=
  (zmin4 (zmul (fst i) (fst j)) (zmul (fst i) (snd j))
         (zmul (snd i) (fst j)) (zmul (snd i) (snd j)),
   zmax4 (zmul (fst i) (fst j)) (zmul (fst i) (snd j))
         (zmul (snd i) (fst j)) (zmul (snd i) (snd j))).

Lemma notin_spec v i : notin v i = true <-> ~ gamma_i i v.
Proof. unfold notin. isolve. Qed.

Lemma notin_false v i : notin v i = false <-> gamma_i i v.
Proof. unfold notin. isolve. Qed.

(** *** Negation *)

Lemma gamma_ineg i r : gamma_i (ineg i) r <-> gamma_i i (- r).
Proof. unfold ineg. isolve. Qed.

Lemma isbot_ineg i : isbot (ineg i) <-> isbot i.
Proof. unfold ineg. isolve. Qed.

Lemma ineg_involutive i : ineg (ineg i) = i.
Proof. destruct i as [l u]. unfold ineg. simpl. rewrite !zneg_involutive. reflexivity. Qed.

Lemma ile_ineg i j : ile (ineg i) (ineg j) <-> ile i j.
Proof. unfold ineg. isolve. Qed.

(** *** Addition and subtraction *)

Lemma isub_iadd_ineg i j : isub i j = iadd i (ineg j).
Proof.
  destruct i as [a b], j as [c d]. unfold isub, iadd, ineg. simpl.
  f_equal; [destruct a, d | destruct b, c]; reflexivity.
Qed.

Lemma gamma_iadd i j r : ~ isbot i -> ~ isbot j ->
  (gamma_i (iadd i j) r <-> exists v w, gamma_i i v /\ gamma_i j w /\ r = v + w).
Proof.
  intros Hi Hj. split.
  - intro H.
    assert (Hn : ~ isbot (imeet i (isub (Fin r, Fin r) j))).
    { revert Hi Hj H. unfold iadd, isub. isolve. }
    destruct (nonbot_exists Hn) as [v Hv]. apply gamma_imeet in Hv.
    destruct Hv as [Hv1 Hv2].
    exists v, (r - v). split; [assumption | split; [|lia]].
    revert Hj Hv2. unfold isub. isolve.
  - intros [v [w [Hv [Hw ->]]]]. revert Hv Hw. unfold iadd. isolve.
Qed.

Lemma gamma_isub i j r : ~ isbot i -> ~ isbot j ->
  (gamma_i (isub i j) r <-> exists v w, gamma_i i v /\ gamma_i j w /\ r = v - w).
Proof.
  intros Hi Hj. rewrite isub_iadd_ineg.
  rewrite gamma_iadd; [|assumption | rewrite isbot_ineg; assumption].
  split.
  - intros [v [w [Hv [Hw ->]]]]. exists v, (- w). split; [assumption|].
    split; [apply gamma_ineg; assumption | lia].
  - intros [v [w [Hv [Hw ->]]]]. exists v, (- w). split; [assumption|].
    split; [apply gamma_ineg; replace (- - w) with w by lia; assumption | lia].
Qed.

(** *** Multiplication *)

Lemma Zmul_between x c w d :
  c <= w <= d -> Z.min (x * c) (x * d) <= x * w <= Z.max (x * c) (x * d).
Proof. intros. destruct (Z_le_gt_dec 0 x); nia. Qed.

Lemma zmul_comm a b : zmul a b = zmul b a.
Proof. unfold zmul, sgne. zsolve. Qed.

Lemma zmul_between x c w d : zle c w -> zle w d ->
  zle (zmin (zmul x c) (zmul x d)) (zmul x w)
  /\ zle (zmul x w) (zmax (zmul x c) (zmul x d)).
Proof.
  unfold zmin, zmax, zmul, sgne.
  destruct x as [|x|], c as [|c|], w as [|w|], d as [|d|]; simpl; intros H1 H2;
    try contradiction; try (pose proof (@Zmul_between x c w d));
    zb; zfinish; try nia.
Qed.

Definition prod_set (P Q : Z -> Prop) : Z -> Prop :=
  fun r => exists v w, P v /\ Q w /\ r = v * w.

Lemma zmul_in_hull (P Q : Z -> Prop) x y :
  approach P x -> approach Q y -> in_hull (prod_set P Q) (zmul x y).
Proof.
  unfold zmul, sgne.
  destruct x as [|x|], y as [|y|]; simpl.
  - intros [v0 HP] [w0 HQ]. apply in_hull_pinf. intro m.
    exists ((- (Z.abs v0 + Z.abs m + 1)) * (- (Z.abs w0 + 1))). split; [|nia].
    exists (- (Z.abs v0 + Z.abs m + 1)), (- (Z.abs w0 + 1)).
    split; [apply HP; lia | split; [apply HQ; lia | reflexivity]].
  - intros [v0 HP] HQ.
    destruct (Z.eqb_spec y 0) as [-> | Hy]; simpl.
    + apply in_hull_fin. exists v0, 0.
      split; [apply HP; lia | split; [assumption | lia]].
    + destruct (Z.ltb_spec y 0); simpl.
      * apply in_hull_pinf. intro m.
        exists ((- (Z.abs v0 + Z.abs m + 1)) * y). split; [|nia].
        exists (- (Z.abs v0 + Z.abs m + 1)), y.
        split; [apply HP; lia | split; [assumption | reflexivity]].
      * apply in_hull_ninf. intro m.
        exists ((- (Z.abs v0 + Z.abs m + 1)) * y). split; [|nia].
        exists (- (Z.abs v0 + Z.abs m + 1)), y.
        split; [apply HP; lia | split; [assumption | reflexivity]].
  - intros [v0 HP] [w0 HQ]. apply in_hull_ninf. intro m.
    exists ((- (Z.abs v0 + Z.abs m + 1)) * (Z.abs w0 + 1)). split; [|nia].
    exists (- (Z.abs v0 + Z.abs m + 1)), (Z.abs w0 + 1).
    split; [apply HP; lia | split; [apply HQ; lia | reflexivity]].
  - intros HP [w0 HQ].
    destruct (Z.eqb_spec x 0) as [-> | Hx]; simpl.
    + apply in_hull_fin. exists 0, w0.
      split; [assumption | split; [apply HQ; lia | lia]].
    + destruct (Z.ltb_spec x 0); simpl.
      * apply in_hull_pinf. intro m.
        exists (x * (- (Z.abs w0 + Z.abs m + 1))). split; [|nia].
        exists x, (- (Z.abs w0 + Z.abs m + 1)).
        split; [assumption | split; [apply HQ; lia | reflexivity]].
      * apply in_hull_ninf. intro m.
        exists (x * (- (Z.abs w0 + Z.abs m + 1))). split; [|nia].
        exists x, (- (Z.abs w0 + Z.abs m + 1)).
        split; [assumption | split; [apply HQ; lia | reflexivity]].
  - intros HP HQ. apply in_hull_fin. exists x, y. auto.
  - intros HP [w0 HQ].
    destruct (Z.eqb_spec x 0) as [-> | Hx]; simpl.
    + apply in_hull_fin. exists 0, w0.
      split; [assumption | split; [apply HQ; lia | lia]].
    + destruct (Z.ltb_spec x 0); simpl.
      * apply in_hull_ninf. intro m.
        exists (x * (Z.abs w0 + Z.abs m + 1)). split; [|nia].
        exists x, (Z.abs w0 + Z.abs m + 1).
        split; [assumption | split; [apply HQ; lia | reflexivity]].
      * apply in_hull_pinf. intro m.
        exists (x * (Z.abs w0 + Z.abs m + 1)). split; [|nia].
        exists x, (Z.abs w0 + Z.abs m + 1).
        split; [assumption | split; [apply HQ; lia | reflexivity]].
  - intros [v0 HP] [w0 HQ]. apply in_hull_ninf. intro m.
    exists ((Z.abs v0 + 1) * (- (Z.abs w0 + Z.abs m + 1))). split; [|nia].
    exists (Z.abs v0 + 1), (- (Z.abs w0 + Z.abs m + 1)).
    split; [apply HP; lia | split; [apply HQ; lia | reflexivity]].
  - intros [v0 HP] HQ.
    destruct (Z.eqb_spec y 0) as [-> | Hy]; simpl.
    + apply in_hull_fin. exists v0, 0.
      split; [apply HP; lia | split; [assumption | lia]].
    + destruct (Z.ltb_spec y 0); simpl.
      * apply in_hull_ninf. intro m.
        exists ((Z.abs v0 + Z.abs m + 1) * y). split; [|nia].
        exists (Z.abs v0 + Z.abs m + 1), y.
        split; [apply HP; lia | split; [assumption | reflexivity]].
      * apply in_hull_pinf. intro m.
        exists ((Z.abs v0 + Z.abs m + 1) * y). split; [|nia].
        exists (Z.abs v0 + Z.abs m + 1), y.
        split; [apply HP; lia | split; [assumption | reflexivity]].
  - intros [v0 HP] [w0 HQ]. apply in_hull_pinf. intro m.
    exists ((Z.abs v0 + Z.abs m + 1) * (Z.abs w0 + 1)). split; [|nia].
    exists (Z.abs v0 + Z.abs m + 1), (Z.abs w0 + 1).
    split; [apply HP; lia | split; [apply HQ; lia | reflexivity]].
Qed.

Lemma imul_sound i j v w :
  gamma_i i v -> gamma_i j w -> gamma_i (imul i j) (v * w).
Proof.
  destruct i as [a b], j as [c d]. intros [Hv1 Hv2] [Hw1 Hw2].
  unfold imul, gamma_i. cbn [fst snd] in *.
  destruct (@zmul_between (Fin v) c (Fin w) d Hw1 Hw2) as [L U].
  destruct (@zmul_between c a (Fin v) b Hv1 Hv2) as [Lc Uc].
  destruct (@zmul_between d a (Fin v) b Hv1 Hv2) as [Ld Ud].
  rewrite (zmul_comm c (Fin v)), (zmul_comm c a), (zmul_comm c b) in Lc, Uc.
  rewrite (zmul_comm d (Fin v)), (zmul_comm d a), (zmul_comm d b) in Ld, Ud.
  change (Fin (v * w)) with (zmul (Fin v) (Fin w)).
  destruct (zmin4_le (zmul a c) (zmul a d) (zmul b c) (zmul b d)) as [M1 [M2 [M3 M4]]].
  destruct (zmax4_ge (zmul a c) (zmul a d) (zmul b c) (zmul b d)) as [N1 [N2 [N3 N4]]].
  split.
  - eapply zle_trans; [|exact L]. apply zmin_glb.
    + eapply zle_trans; [|exact Lc]. apply zmin_glb; assumption.
    + eapply zle_trans; [|exact Ld]. apply zmin_glb; assumption.
  - eapply zle_trans; [exact U|]. apply zmax_lub.
    + eapply zle_trans; [exact Uc|]. apply zmax_lub; assumption.
    + eapply zle_trans; [exact Ud|]. apply zmax_lub; assumption.
Qed.

Lemma imul_hull i j : ~ isbot i -> ~ isbot j ->
  hull (prod_set (gamma_i i) (gamma_i j)) (imul i j).
Proof.
  intros Hi Hj.
  pose proof (approach_fst Hi) as Ai1. pose proof (approach_snd Hi) as Ai2.
  pose proof (approach_fst Hj) as Aj1. pose proof (approach_snd Hj) as Aj2.
  split; [|split].
  - intros r [v [w [Hv [Hw ->]]]]. apply imul_sound; assumption.
  - unfold imul. cbn [fst snd]. apply lower_tight_zmin4; apply zmul_in_hull; assumption.
  - unfold imul. cbn [fst snd]. apply upper_tight_zmax4; apply zmul_in_hull; assumption.
Qed.

(** *** Non-zero part of an interval *)

Lemma neqzero_sound i v : gamma_i i v -> v <> 0 -> gamma_i (neqzero i) v.
Proof. unfold neqzero. isolve. Qed.

Lemma neqzero_ile i : ~ isbot i -> ile (neqzero i) i.
Proof. unfold neqzero. isolve. Qed.

Lemma neqzero_tight i : ~ isbot (neqzero i) ->
  lower_tight (fun v => gamma_i i v /\ v <> 0) (fst (neqzero i))
  /\ upper_tight (fun v => gamma_i i v /\ v <> 0) (snd (neqzero i)).
Proof.
  destruct i as [l u]. unfold neqzero. cbn [fst snd]. intro Hn.
  apply nonbot_cases in Hn. destruct Hn as [H1 [H2 H3]]. split.
  - intros m Hm.
    destruct l as [|a|]; simpl in *; [ | | congruence].
    + exfalso. destruct u as [|b|]; simpl in *; [congruence | | ].
      * assert (H : m <= Z.min (m - 1) (Z.min (-1) b)).
        { apply Hm. split; [split; simpl; [exact I | lia] | lia]. }
        lia.
      * assert (H : m <= Z.min (m - 1) (-1)).
        { apply Hm. split; [split; exact I | lia]. }
        lia.
    + assert (G : gamma_i (Fin a, u) (if a =? 0 then 1 else a)
                  /\ (if a =? 0 then 1 else a) <> 0).
      { destruct u as [|b|]; unfold gamma_i; simpl in *; zb; zfinish. }
      specialize (Hm _ G). zb; zfinish.
  - intros m Hm.
    destruct u as [|b|]; simpl in *; [congruence | | ].
    + assert (G : gamma_i (l, Fin b) (if b =? 0 then -1 else b)
                  /\ (if b =? 0 then -1 else b) <> 0).
      { destruct l as [|a|]; unfold gamma_i; simpl in *; zb; zfinish. }
      specialize (Hm _ G). zb; zfinish.
    + exfalso. destruct l as [|a|]; simpl in *; [ | | congruence].
      * assert (H : Z.max (m + 1) 1 <= m).
        { apply Hm. split; [split; exact I | lia]. }
        lia.
      * assert (H : Z.max (m + 1) (Z.max 1 a) <= m).
        { apply Hm. split; [split; simpl; [lia | exact I] | lia]. }
        lia.
Qed.

(* ---------------------------------------------------------------------- *)
(** ** Claim 13: the interval functions compute the smallest interval      *)
(* ---------------------------------------------------------------------- *)

Theorem claim_13_interval_arithmetic :
  (* membership test *)
  (forall v i, notin v i = true <-> ~ gamma_i i v)
  (* neqzero: smallest interval containing the non-zero elements *)
  /\ (forall i, ~ isbot i ->
        isim (neqzero i) (alpha_i (fun v => gamma_i i v /\ v <> 0)))
  (* negation *)
  /\ (forall i, ~ isbot i ->
        ineg i = alpha_i (fun r => exists v, gamma_i i v /\ r = - v))
  (* addition *)
  /\ (forall i j, ~ isbot i -> ~ isbot j ->
        iadd i j = alpha_i (fun r => exists v w, gamma_i i v /\ gamma_i j w /\ r = v + w))
  (* subtraction *)
  /\ (forall i j, ~ isbot i -> ~ isbot j ->
        isub i j = alpha_i (fun r => exists v w, gamma_i i v /\ gamma_i j w /\ r = v - w))
  (* multiplication *)
  /\ (forall i j, ~ isbot i -> ~ isbot j ->
        imul i j = alpha_i (fun r => exists v w, gamma_i i v /\ gamma_i j w /\ r = v * w)).
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - apply notin_spec.
  - intros i Hi. apply isim_alpha_intro.
    + intros v [Hv Hnz]. apply neqzero_sound; assumption.
    + apply neqzero_tight.
  - intros i Hi.
    assert (Hn : ~ isbot (ineg i)) by (rewrite isbot_ineg; assumption).
    rewrite <- (alpha_gamma Hn). apply alpha_i_ext. intro r.
    rewrite gamma_ineg. split.
    + intro H. exists (- r). split; [assumption | lia].
    + intros [v [Hv ->]]. replace (- - v) with v by lia. assumption.
  - intros i j Hi Hj.
    assert (Hn : ~ isbot (iadd i j)).
    { destruct (nonbot_exists Hi) as [v Hv]. destruct (nonbot_exists Hj) as [w Hw].
      apply gamma_isbot with (v + w). apply gamma_iadd; try assumption.
      exists v, w. auto. }
    rewrite <- (alpha_gamma Hn). apply alpha_i_ext. intro r.
    apply gamma_iadd; assumption.
  - intros i j Hi Hj.
    assert (Hn : ~ isbot (isub i j)).
    { destruct (nonbot_exists Hi) as [v Hv]. destruct (nonbot_exists Hj) as [w Hw].
      apply gamma_isbot with (v - w). apply gamma_isub; try assumption.
      exists v, w. auto. }
    rewrite <- (alpha_gamma Hn). apply alpha_i_ext. intro r.
    apply gamma_isub; assumption.
  - intros i j Hi Hj. apply hull_unique. apply imul_hull; assumption.
Qed.

(* ====================================================================== *)
(** * 7b. Floor division over intervals (Figure 1-IV, interval level)      *)
(* ====================================================================== *)

Ltac zfinish_n :=
  try solve [ exact I | lia | nia | tauto | congruence | discriminate
            | intuition (try discriminate; try congruence; try lia; try nia) ].

Lemma ble_refl i : ble i i.
Proof. right. apply ile_refl. Qed.

Lemma zlt_le_trans a b c : zlt a b -> zle b c -> zlt a c.
Proof. zsolve. Qed.

Lemma zle_lt_trans a b c : zle a b -> zlt b c -> zlt a c.
Proof. zsolve. Qed.

Lemma gamma_convex i a b v : gamma_i i a -> gamma_i i b -> a <= v <= b -> gamma_i i v.
Proof.
  intros [A1 _] [_ B2] H.
  split; [eapply zle_trans; [exact A1|] | eapply zle_trans; [|exact B2]]; simpl; lia.
Qed.

Lemma nonbot_iff l u : ~ isbot (l, u) <-> zle l u /\ l <> PInf /\ u <> NInf.
Proof. isolve. Qed.

Lemma hull_inhabited S i : hull S i -> ~ isbot i -> exists v, S v.
Proof.
  intros H Hn. apply NNPP. intro Hno. apply Hn. rewrite (hull_unique H).
  rewrite alpha_i_empty; [apply isbot_ibot|].
  intros v Hv. apply Hno. exists v; assumption.
Qed.

(** ** Facts about the Euclidean division of [Z] *)

Lemma div_iff u v w : 0 < w -> (u = v / w <-> u * w <= v < (u + 1) * w).
Proof.
  intro Hw. split.
  - intros ->. pose proof (Z.div_mod v w ltac:(lia)).
    pose proof (Z.mod_pos_bound v w Hw). nia.
  - intros [H1 H2]. apply Z.div_unique_pos with (r := v - u * w); [lia | ring].
Qed.

Lemma Zdiv_ge_iff a y z : 0 < z -> (a <= y / z <-> a * z <= y).
Proof.
  intro Hz. pose proof (Z.div_mod y z ltac:(lia)).
  pose proof (Z.mod_pos_bound y z Hz). split; intro; nia.
Qed.

Lemma Zdiv_le_iff a y z : 0 < z -> (y / z <= a <-> y < (a + 1) * z).
Proof.
  intro Hz. pose proof (Z.div_mod y z ltac:(lia)).
  pose proof (Z.mod_pos_bound y z Hz). split; intro; nia.
Qed.

Lemma Zdiv_le_pos a b v : 0 < a -> (v <= b / a <-> a * v <= b).
Proof. intro Ha. pose proof (@Zdiv_ge_iff v b a Ha). lia. Qed.

Lemma Zdiv_opp_l a b : b <> 0 -> (- a) / b = a / (- b).
Proof.
  intro Hb. rewrite <- (Z.div_opp_opp a (- b)) by lia. f_equal. lia.
Qed.

Lemma Zcdiv_le_neg a b v : a < 0 -> (- ((- b) / a) <= v <-> a * v <= b).
Proof.
  intro Ha. rewrite Zdiv_opp_l by lia.
  pose proof (@Zdiv_ge_iff (- v) b (- a) ltac:(lia)). lia.
Qed.

Lemma Zdiv_lt_pos b c v : 0 < c -> (b / c + 1 <= v <-> b < c * v).
Proof. intro Hc. pose proof (@Zdiv_le_iff (v - 1) b c Hc). lia. Qed.

Lemma Zcdiv_gt_neg c b v : c < 0 -> (v <= - ((- b) / c) - 1 <-> b < c * v).
Proof.
  intro Hc. rewrite Zdiv_opp_l by lia.
  pose proof (@Zdiv_le_iff (- v - 1) b (- c) ltac:(lia)). lia.
Qed.

Lemma Zdiv_le_mono_neg a b w : w < 0 -> a <= b -> b / w <= a / w.
Proof.
  intros Hw Hab. rewrite <- (Z.div_opp_opp a w), <- (Z.div_opp_opp b w) by lia.
  apply Z.div_le_mono; lia.
Qed.

Lemma Zdiv_pos_den x q r :
  0 < q <= r -> (0 <= x -> x / r <= x / q) /\ (x <= 0 -> x / q <= x / r).
Proof.
  intros [Hq Hqr]. split; intro Hx.
  - apply Z.div_le_compat_l; lia.
  - apply Z.div_le_lower_bound; [lia|].
    pose proof (Z.mul_div_le x q Hq).
    assert (x / q <= 0) by (apply Z.div_le_upper_bound; lia).
    nia.
Qed.

Lemma Zdiv_neg_den x q r :
  q <= r < 0 -> (0 <= x -> x / r <= x / q) /\ (x <= 0 -> x / q <= x / r).
Proof.
  intros [Hqr Hr].
  destruct (@Zdiv_pos_den (- x) (- r) (- q)) as [H1 H2]; [lia|].
  rewrite !Z.div_opp_opp in H1, H2 by lia.
  split; intro; [apply H2 | apply H1]; lia.
Qed.

Lemma Zdiv_sign x z :
  (0 < z -> 0 <= x -> 0 <= x / z) /\ (0 < z -> x < 0 -> x / z <= -1)
  /\ (z < 0 -> 0 < x -> x / z <= -1) /\ (z < 0 -> x <= 0 -> 0 <= x / z).
Proof.
  split; [|split; [|split]]; intros Hz Hx.
  - apply Z.div_pos; lia.
  - assert (x / z < 0) by (apply Z.div_lt_upper_bound; lia). lia.
  - rewrite <- Z.div_opp_opp by lia.
    assert (- x / - z < 0) by (apply Z.div_lt_upper_bound; lia). lia.
  - rewrite <- Z.div_opp_opp by lia. apply Z.div_pos; lia.
Qed.

(** ** Monotonicity of the extended floor division *)

Lemma zfdiv_num_pos a b z : zlt (Fin 0) z -> zle a b -> zle (zfdiv a z) (zfdiv b z).
Proof.
  destruct a as [|a|], b as [|b|], z as [|z|]; simpl; intros Hz Hab;
    try contradiction; try (pose proof (Z.div_le_mono a b z)); zb; zfinish.
Qed.

Lemma zfdiv_num_neg a b z : zlt z (Fin 0) -> zle a b -> zle (zfdiv b z) (zfdiv a z).
Proof.
  destruct a as [|a|], b as [|b|], z as [|z|]; simpl; intros Hz Hab;
    try contradiction; try (pose proof (@Zdiv_le_mono_neg a b z)); zb; zfinish.
Qed.

Lemma zfdiv_den x c z d :
  (zlt (Fin 0) c \/ zlt d (Fin 0)) -> zle c z -> zle z d ->
  zle (zmin (zfdiv x c) (zfdiv x d)) (zfdiv x z)
  /\ zle (zfdiv x z) (zmax (zfdiv x c) (zfdiv x d)).
Proof.
  unfold zmin, zmax.
  destruct x as [|x|], c as [|c|], z as [|z|], d as [|d|]; simpl; intros Hs Hcz Hzd;
    try contradiction; try tauto;
    try (pose proof (@Zdiv_pos_den x c z)); try (pose proof (@Zdiv_pos_den x z d));
    try (pose proof (@Zdiv_neg_den x c z)); try (pose proof (@Zdiv_neg_den x z d));
    try (pose proof (Zdiv_sign x z)); try (pose proof (Zdiv_sign x c));
    try (pose proof (Zdiv_sign x d));
    zb; zfinish.
Qed.

Lemma zfdiv_box a b c d x z :
  (zlt (Fin 0) c \/ zlt d (Fin 0)) -> zle a x -> zle x b -> zle c z -> zle z d ->
  zle (zmin4 (zfdiv a c) (zfdiv a d) (zfdiv b c) (zfdiv b d)) (zfdiv x z)
  /\ zle (zfdiv x z) (zmax4 (zfdiv a c) (zfdiv a d) (zfdiv b c) (zfdiv b d)).
Proof.
  intros Hs Hax Hxb Hcz Hzd.
  destruct (zfdiv_den x c z d Hs Hcz Hzd) as [L U].
  destruct (zmin4_le (zfdiv a c) (zfdiv a d) (zfdiv b c) (zfdiv b d)) as [M1 [M2 [M3 M4]]].
  destruct (zmax4_ge (zfdiv a c) (zfdiv a d) (zfdiv b c) (zfdiv b d)) as [N1 [N2 [N3 N4]]].
  assert (Hcd : zle c d) by (eapply zle_trans; eauto).
  destruct Hs as [Hc | Hd].
  - assert (Hd : zlt (Fin 0) d) by (eapply zlt_le_trans; eauto).
    split.
    + eapply zle_trans; [|exact L]. apply zmin_glb.
      * eapply zle_trans; [exact M1|]. apply zfdiv_num_pos; assumption.
      * eapply zle_trans; [exact M2|]. apply zfdiv_num_pos; assumption.
    + eapply zle_trans; [exact U|]. apply zmax_lub.
      * eapply zle_trans; [|exact N3]. apply zfdiv_num_pos; assumption.
      * eapply zle_trans; [|exact N4]. apply zfdiv_num_pos; assumption.
  - assert (Hc : zlt c (Fin 0)) by (eapply zle_lt_trans; eauto).
    split.
    + eapply zle_trans; [|exact L]. apply zmin_glb.
      * eapply zle_trans; [exact M3|]. apply zfdiv_num_neg; assumption.
      * eapply zle_trans; [exact M4|]. apply zfdiv_num_neg; assumption.
    + eapply zle_trans; [exact U|]. apply zmax_lub.
      * eapply zle_trans; [|exact N1]. apply zfdiv_num_neg; assumption.
      * eapply zle_trans; [|exact N2]. apply zfdiv_num_neg; assumption.
Qed.

(** ** The three interval functions of the floor division propagator *)

(** "z <- E" on an interval, with an early return when [z] becomes empty. *)
Definition iassign (z E : Itv) (k : Itv -> Itv) : Itv :=
  let z' := imeet z E in if isbotb z' then z' else k z'.

Definition fdivp (Y Z0 : Itv) : Itv :=
  let yl := fst Y in let yu := snd Y in
  let zl := fst Z0 in let zu := snd Z0 in
  (zmin4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu),
   zmax4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu)).

(** Second half of [fden]: the constraints derived from the upper bound of x. *)
Definition fden_upper (xu yl : Zinf) (z : Itv) : Itv :=
  if zltb (Fin (-1)) xu then
    iassign z (zadd (zfdiv yl (zadd xu (Fin 1))) (Fin 1), PInf) (fun z => z)
  else if negb (zeqb xu (Fin (-1))) then
    iassign z (NInf, zsub (zcdiv yl (zadd xu (Fin 1))) (Fin 1)) (fun z => z)
  else if zleb (Fin 0) yl then ibot
  else z.

Definition fden (X Y : Itv) : Itv :=
  let xl := fst X in let xu := snd X in
  let yl := fst Y in let yu := snd Y in
  let z := (Fin 1, PInf) in
  if zltb (Fin 0) xl then iassign z (NInf, zfdiv yu xl) (fden_upper xu yl)
  else if negb (zeqb xl (Fin 0)) then iassign z (zcdiv yu xl, PInf) (fden_upper xu yl)
  else if zltb yu (Fin 0) then ibot
  else fden_upper xu yl z.

Definition fnum (X Z0 : Itv) : Itv :=
  let xl := fst X in let xu := snd X in
  let zl := fst Z0 in let zu := snd Z0 in
  (zmin (zmul xl zl) (zmul xl zu),
   if zleb (Fin 0) xu then zadd (zmul xu zu) (zsub zu (Fin 1))
   else zsub (zmul (zadd xu (Fin 1)) zl) (Fin 1)).

Lemma iassign_ble z E k : (forall z', ble (k z') z') -> ble (iassign z E k) z.
Proof.
  intro Hk. unfold iassign. destruct (isbotb (imeet z E)) eqn:Eb.
  - left. apply isbotb_spec; assumption.
  - eapply (proj2 ble_preorder); [apply Hk | right; apply imeet_ile_l].
Qed.

Lemma gamma_iassign_id z E v :
  gamma_i (iassign z E (fun z => z)) v <-> gamma_i z v /\ gamma_i E v.
Proof. unfold iassign. destruct (isbotb (imeet z E)); apply gamma_imeet. Qed.

(** *** [fden] computes exactly the feasible denominators *)

Definition fden_c1 (xl yu : Zinf) (z : Z) : Prop :=
  match xl, yu with
  | Fin a, Fin b => a * z <= b
  | _, _ => True
  end.

Definition fden_c2 (xu yl : Zinf) (z : Z) : Prop :=
  match xu, yl with
  | Fin a, Fin b => b < (a + 1) * z
  | _, _ => True
  end.

Lemma fden_upper_ble xu yl z : ble (fden_upper xu yl z) z.
Proof.
  unfold fden_upper.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [ apply iassign_ble; intro; apply ble_refl
          | left; apply isbot_ibot
          | apply ble_refl ].
Qed.

Lemma fden_ble X Y : ble (fden X Y) (Fin 1, PInf).
Proof.
  unfold fden. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [ apply iassign_ble; intro; apply fden_upper_ble
          | left; apply isbot_ibot
          | apply fden_upper_ble ].
Qed.

Lemma fden_upper_spec xu yl z v : xu <> NInf -> yl <> PInf -> 1 <= v ->
  (gamma_i (fden_upper xu yl z) v <-> gamma_i z v /\ fden_c2 xu yl v).
Proof.
  intros H1 H2 Hv. unfold fden_upper, fden_c2, zcdiv.
  destruct xu as [|a|], yl as [|b|]; try congruence; simpl;
    try (pose proof (@Zdiv_lt_pos b (a + 1) v));
    try (pose proof (@Zcdiv_gt_neg (a + 1) b v));
    zb; rewrite ?gamma_iassign_id; unfold gamma_i, ibot; simpl; zb; zfinish.
Qed.

Lemma gamma_iassign_upper xu yl z E v : xu <> NInf -> yl <> PInf -> 1 <= v ->
  (gamma_i (iassign z E (fden_upper xu yl)) v
   <-> gamma_i z v /\ gamma_i E v /\ fden_c2 xu yl v).
Proof.
  intros H1 H2 Hv. unfold iassign. destruct (isbotb (imeet z E)) eqn:Eb.
  - apply isbotb_spec in Eb. split.
    + intro H. exfalso. exact (isbot_gamma Eb H).
    + intros [G1 [G2 _]]. exfalso. apply (@isbot_gamma (imeet z E) v Eb).
      apply gamma_imeet; auto.
  - rewrite fden_upper_spec by assumption. rewrite gamma_imeet. tauto.
Qed.

Lemma fden_spec X Y v : ~ isbot X -> ~ isbot Y -> 1 <= v ->
  (gamma_i (fden X Y) v <-> fden_c1 (fst X) (snd Y) v /\ fden_c2 (snd X) (fst Y) v).
Proof.
  destruct X as [xl xu], Y as [yl yu]. intros HX HY Hv.
  apply nonbot_cases in HX. apply nonbot_cases in HY.
  destruct HX as [X1 [X2 X3]]. destruct HY as [Y1 [Y2 Y3]].
  unfold fden, fden_c1, zcdiv. cbn [fst snd].
  destruct xl as [|a|], yu as [|b|]; try congruence; simpl;
    try (pose proof (@Zdiv_le_pos a b v)); try (pose proof (@Zcdiv_le_neg a b v));
    zb; rewrite ?gamma_iassign_upper by assumption;
    rewrite ?fden_upper_spec by assumption;
    unfold gamma_i, ibot; simpl; zb; zfinish.
Qed.

(** [slice X w]: the numerators whose quotient by [w] lies in [X]. *)
Definition slice (X : Itv) (w : Z) : Itv :=
  (zmul (fst X) (Fin w), zsub (zmul (zadd (snd X) (Fin 1)) (Fin w)) (Fin 1)).

Lemma slice_spec X w v : 0 < w -> ~ isbot X ->
  (gamma_i (slice X w) v <-> gamma_i X (v / w)).
Proof.
  destruct X as [xl xu]. intros Hw HX. apply nonbot_cases in HX.
  destruct HX as [X1 [X2 X3]].
  unfold slice, gamma_i, zmul, sgne. cbn [fst snd].
  destruct xl as [|a|], xu as [|b|]; try congruence; simpl;
    try (pose proof (@Zdiv_ge_iff a v w Hw)); try (pose proof (@Zdiv_le_iff b v w Hw));
    zb; zfinish.
Qed.

Lemma slice_meet_nonbot X Y w : 1 <= w -> ~ isbot X -> ~ isbot Y ->
  (~ isbot (imeet Y (slice X w))
   <-> fden_c1 (fst X) (snd Y) w /\ fden_c2 (snd X) (fst Y) w).
Proof.
  destruct X as [xl xu], Y as [yl yu]. intros Hw HX HY.
  apply nonbot_cases in HX. apply nonbot_cases in HY.
  destruct HX as [X1 [X2 X3]]. destruct HY as [Y1 [Y2 Y3]].
  unfold slice, imeet. cbn [fst snd]. rewrite nonbot_iff.
  unfold fden_c1, fden_c2, zmin, zmax, zmul, sgne.
  destruct xl as [|a|], xu as [|a'|], yl as [|b|], yu as [|b'|]; try congruence;
    simpl in *; zb; zfinish_n.
Qed.

Lemma fden_exact X Y w : ~ isbot X -> ~ isbot Y ->
  (gamma_i (fden X Y) w <-> 1 <= w /\ exists v, gamma_i Y v /\ gamma_i X (v / w)).
Proof.
  intros HX HY. split.
  - intro H.
    assert (Hw : 1 <= w).
    { pose proof (ble_gamma (fden_ble X Y) H) as [G _]. simpl in G. exact G. }
    split; [assumption|].
    apply fden_spec in H; try assumption.
    apply slice_meet_nonbot in H; try assumption.
    destruct (nonbot_exists H) as [v Hv]. apply gamma_imeet in Hv.
    destruct Hv as [Hv1 Hv2].
    exists v. split; [assumption|]. apply slice_spec in Hv2; [assumption | lia | assumption].
  - intros [Hw [v [Hv HXv]]]. apply fden_spec; try assumption.
    apply slice_meet_nonbot; try assumption.
    apply gamma_isbot with v. apply gamma_imeet. split; [assumption|].
    apply slice_spec; [lia | assumption | assumption].
Qed.

(** *** [fnum] computes the hull of the feasible numerators *)

Definition fp_num_set (X Z0 : Itv) : Z -> Prop :=
  fun v => exists u w, gamma_i X u /\ gamma_i Z0 w /\ u = v / w.

Lemma fnum_upper_bound xu zl zu w :
  xu <> NInf -> zle (Fin 1) zl -> zle zl (Fin w) -> zle (Fin w) zu ->
  zle (zsub (zmul (zadd xu (Fin 1)) (Fin w)) (Fin 1))
      (if zleb (Fin 0) xu then zadd (zmul xu zu) (zsub zu (Fin 1))
       else zsub (zmul (zadd xu (Fin 1)) zl) (Fin 1)).
Proof.
  unfold zmul, sgne.
  destruct xu as [|a|], zl as [|c|], zu as [|e|]; simpl; intros;
    try congruence; try contradiction; zb; zfinish_n.
Qed.

Lemma fnum_sound X Z0 u v w :
  ~ isbot X -> zle (Fin 1) (fst Z0) -> gamma_i X u -> gamma_i Z0 w -> u = v / w ->
  gamma_i (fnum X Z0) v.
Proof.
  intros HX H1 Hu [Hw1 Hw2] E.
  assert (Hw : 0 < w).
  { pose proof (zle_trans _ _ _ H1 Hw1) as H. simpl in H. lia. }
  assert (G : gamma_i (slice X w) v).
  { apply slice_spec; try assumption. subst u. assumption. }
  destruct G as [G1 G2]. destruct X as [xl xu], Z0 as [zl zu].
  unfold slice, fnum in *. cbn [fst snd] in *.
  apply nonbot_cases in HX. destruct HX as [X1 [X2 X3]].
  split; cbn [fst snd].
  - eapply zle_trans; [|exact G1].
    apply (proj1 (zmul_between xl zl (Fin w) zu Hw1 Hw2)).
  - eapply zle_trans; [exact G2|]. apply fnum_upper_bound; assumption.
Qed.

Lemma fnum_hull X Z0 : ~ isbot X -> ~ isbot Z0 -> zle (Fin 1) (fst Z0) ->
  hull (fp_num_set X Z0) (fnum X Z0).
Proof.
  intros HX HZ H1.
  assert (Hpos : forall w, gamma_i Z0 w -> 0 < w).
  { intros w [Hw1 _]. pose proof (zle_trans _ _ _ H1 Hw1) as H. simpl in H. lia. }
  split; [|split].
  - intros v [u [w [Hu [Hw E]]]]. eapply fnum_sound; eauto.
  - unfold fnum. cbn [fst snd].
    assert (Hsub : subset (prod_set (gamma_i X) (gamma_i Z0)) (fp_num_set X Z0)).
    { intros r [u [w [Hu [Hw ->]]]]. exists u, w. split; [assumption | split; [assumption|]].
      symmetry. apply Z.div_mul. specialize (Hpos w Hw). lia. }
    apply lower_tight_zmin; (eapply lower_tight_subset; [exact Hsub|]);
      apply zmul_in_hull; first [apply approach_fst | apply approach_snd]; assumption.
  - pose proof (approach_snd HX) as AX. pose proof (approach_snd HZ) as AZ.
    pose proof (approach_fst HZ) as AZl.
    destruct X as [xl xu], Z0 as [zl zu].
    apply nonbot_cases in HX. apply nonbot_cases in HZ.
    destruct HX as [X1 [X2 X3]]. destruct HZ as [Z1 [Z2 Z3]].
    unfold fnum. cbn [fst snd] in *.
    destruct zl as [|c|]; simpl in H1; try contradiction; try congruence.
    simpl in AZl.
    destruct xu as [|a|]; [congruence | | ].
    + (* xu finite *)
      simpl in AX.
      destruct zu as [|e|]; [congruence | | ].
      * (* zu finite *)
        simpl in AZ. simpl.
        assert (He : 0 < e) by (apply Hpos; assumption).
        destruct (Z.leb_spec 0 a) as [Ha | Ha].
        -- apply upper_tight_fin with (a * e + (e - 1)); [|lia].
           exists a, e. split; [assumption | split; [assumption|]].
           apply div_iff; lia.
        -- apply upper_tight_fin with ((a + 1) * c - 1); [|lia].
           exists a, c. split; [assumption | split; [assumption|]].
           apply div_iff; lia.
      * (* zu infinite *)
        destruct AZ as [w0 AZ].
        destruct (Z.leb_spec 0 a) as [Ha | Ha].
        -- assert (E : zadd (zmul (Fin a) PInf) (zsub PInf (Fin 1)) = PInf).
           { unfold zmul, sgne. simpl. zb; reflexivity. }
           simpl. destruct (Z.leb_spec 0 a) as [_ | Hc]; [|lia].
           simpl in E. rewrite E.
           apply upper_tight_pinf. intro m.
           exists ((a + 1) * (Z.max w0 (Z.abs m + 2)) - 1). split; [|nia].
           exists a, (Z.max w0 (Z.abs m + 2)).
           split; [assumption | split; [apply AZ; lia|]].
           apply div_iff; lia.
        -- simpl. destruct (Z.leb_spec 0 a) as [Hc | _]; [lia|].
           apply upper_tight_fin with ((a + 1) * c - 1); [|lia].
           exists a, c. split; [assumption | split; [assumption|]].
           apply div_iff; lia.
    + (* xu infinite *)
      destruct AX as [u0 AX].
      assert (E : zadd (zmul PInf zu) (zsub zu (Fin 1)) = PInf).
      { unfold zmul, sgne. destruct zu as [|e|]; simpl in *; try congruence; zb; reflexivity. }
      change (zleb (Fin 0) PInf) with true. cbv iota. rewrite E.
      apply upper_tight_pinf. intro m.
      exists ((Z.max u0 (Z.abs m + 1)) * c). split; [|nia].
      exists (Z.max u0 (Z.abs m + 1)), c.
      split; [apply AX; lia | split; [assumption|]].
      symmetry. apply Z.div_mul. lia.
Qed.

(** *** [fdivp] computes the hull of the quotients *)

Definition fp_quo_set (Y Z0 : Itv) : Z -> Prop :=
  fun u => exists v w, gamma_i Y v /\ gamma_i Z0 w /\ u = v / w.

Lemma fdivp_sound Y Z0 v w :
  zle (Fin 1) (fst Z0) -> gamma_i Y v -> gamma_i Z0 w -> gamma_i (fdivp Y Z0) (v / w).
Proof.
  destruct Y as [yl yu], Z0 as [zl zu]. unfold fdivp, gamma_i. cbn [fst snd].
  intros H1 [Hv1 Hv2] [Hw1 Hw2].
  change (Fin (v / w)) with (zfdiv (Fin v) (Fin w)).
  apply zfdiv_box; try assumption.
  left. revert H1. clear. zsolve.
Qed.

Lemma zfdiv_in_hull (P Q : Z -> Prop) y z :
  approach P y -> approach Q z -> (forall w, Q w -> 1 <= w) ->
  in_hull (fun r => exists v w, P v /\ Q w /\ r = v / w) (zfdiv y z).
Proof.
  intros HP HQ Hpos.
  destruct z as [|w|].
  - (* the denominators are bounded below: impossible *)
    destruct HQ as [w0 HQ]. exfalso.
    assert (H : 1 <= Z.min w0 0) by (apply Hpos, HQ; lia). lia.
  - simpl in HQ. pose proof (Hpos w HQ) as Hw.
    destruct y as [|v|]; simpl.
    + destruct HP as [v0 HP].
      destruct (Z.ltb_spec 0 w) as [_ | Hc]; [|lia].
      apply in_hull_ninf. intro m.
      exists (- (Z.abs v0 + Z.abs m + 1)). split; [|lia].
      exists ((- (Z.abs v0 + Z.abs m + 1)) * w), w.
      split; [apply HP; nia | split; [assumption|]].
      symmetry. apply Z.div_mul. lia.
    + apply in_hull_fin. exists v, w. auto.
    + destruct HP as [v0 HP].
      destruct (Z.ltb_spec 0 w) as [_ | Hc]; [|lia].
      apply in_hull_pinf. intro m.
      exists (Z.abs v0 + Z.abs m + 1). split; [|lia].
      exists ((Z.abs v0 + Z.abs m + 1) * w), w.
      split; [apply HP; nia | split; [assumption|]].
      symmetry. apply Z.div_mul. lia.
  - destruct HQ as [w0 HQ].
    destruct y as [|v|]; simpl.
    + destruct HP as [v0 HP]. apply in_hull_fin.
      exists (Z.min v0 (-1)), (Z.max (Z.max w0 1) (- Z.min v0 (-1))).
      split; [apply HP; lia | split; [apply HQ; lia|]].
      apply div_iff; lia.
    + destruct (Z.ltb_spec v 0) as [Hv | Hv]; apply in_hull_fin;
        exists v, (Z.max (Z.max w0 1) (Z.abs v + 1));
        (split; [assumption | split; [apply HQ; lia|]]); apply div_iff; lia.
    + destruct HP as [v0 HP]. apply in_hull_fin.
      exists (Z.max v0 0), (Z.max (Z.max w0 1) (Z.max v0 0 + 1)).
      split; [apply HP; lia | split; [apply HQ; lia|]].
      apply div_iff; lia.
Qed.

Lemma fdivp_hull Y Z0 : ~ isbot Y -> ~ isbot Z0 -> zle (Fin 1) (fst Z0) ->
  hull (fp_quo_set Y Z0) (fdivp Y Z0).
Proof.
  intros HY HZ H1.
  assert (Hpos : forall w, gamma_i Z0 w -> 1 <= w).
  { intros w [Hw1 _]. pose proof (zle_trans _ _ _ H1 Hw1) as H. simpl in H. lia. }
  pose proof (approach_fst HY) as AY1. pose proof (approach_snd HY) as AY2.
  pose proof (approach_fst HZ) as AZ1. pose proof (approach_snd HZ) as AZ2.
  split; [|split].
  - intros u [v [w [Hv [Hw ->]]]]. apply fdivp_sound; assumption.
  - unfold fdivp. cbn [fst snd].
    apply lower_tight_zmin4; apply zfdiv_in_hull; assumption.
  - unfold fdivp. cbn [fst snd].
    apply upper_tight_zmax4; apply zfdiv_in_hull; assumption.
Qed.

(** ** The three steps of the floor division propagator, on intervals *)

Lemma fdivp_step1 X Y Z0 w : ~ isbot X -> ~ isbot Y ->
  (gamma_i (imeet Z0 (fden X Y)) w
   <-> exists u v, gamma_i X u /\ gamma_i Y v /\ gamma_i Z0 w /\ (0 < w /\ u = v / w)).
Proof.
  intros HX HY. rewrite gamma_imeet. split.
  - intros [Hz Hf]. apply fden_exact in Hf; try assumption.
    destruct Hf as [Hw [v [Hv Hu]]].
    exists (v / w), v. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [lia | reflexivity].
  - intros [u [v [Hu [Hv [Hz [Hw ->]]]]]]. split; [assumption|].
    apply fden_exact; try assumption. split; [lia|]. exists v; auto.
Qed.

Lemma fden_meet_ge1 X Y Z0 :
  ~ isbot (imeet Z0 (fden X Y)) -> zle (Fin 1) (fst (imeet Z0 (fden X Y))).
Proof.
  intro Hn.
  assert (Hf : ~ isbot (fden X Y)).
  { intro Hb. apply Hn. eapply isbot_down; [apply imeet_ile_r | exact Hb]. }
  pose proof (ble_nonbot (fden_ble X Y) Hf) as [H _]. cbn [fst snd] in H.
  eapply zle_trans; [exact H|]. unfold imeet. cbn [fst snd]. apply zmax_r.
Qed.

Lemma fdivp_step2 X Y Z0 : ~ isbot X -> ~ isbot Y ->
  ~ isbot (imeet Z0 (fden X Y)) ->
  hull (fun v => exists u w,
          gamma_i X u /\ gamma_i Y v /\ gamma_i Z0 w /\ (0 < w /\ u = v / w))
       (imeet Y (fnum X (imeet Z0 (fden X Y)))).
Proof.
  intros HX HY Hz1.
  pose proof (fun w => @fdivp_step1 X Y Z0 w HX HY) as G1.
  pose proof (@fden_meet_ge1 X Y Z0 Hz1) as Hge.
  set (z1 := imeet Z0 (fden X Y)) in *.
  apply hull_ext with (S := fun v => gamma_i Y v /\ fp_num_set X z1 v).
  - intro v. split.
    + intros [Hv [u [w [Hu [Hw E]]]]]. exists u, w.
      apply G1 in Hw. destruct Hw as [u' [v' [_ [_ [Hz [Hpos _]]]]]].
      split; [assumption|]. split; [assumption|]. split; [assumption|].
      split; assumption.
    + intros [u [w [Hu [Hv [Hz HR]]]]]. split; [assumption|]. exists u, w.
      split; [assumption|]. split; [apply G1; exists u, v; auto | apply HR].
  - apply hull_meet_slices.
    + apply fnum_hull; assumption.
    + intros s [u [w [Hu [Hw E]]]].
      pose proof Hw as Hw'. apply G1 in Hw'.
      destruct Hw' as [u0 [v0 [Hu0 [Hv0 [Hz0 [Hpos E0]]]]]].
      exists v0. split; [exists u0, w; auto | split; [assumption|]].
      intros v Hv. exists (v / w), w. split; [|split; [assumption | reflexivity]].
      subst u u0.
      destruct (Z_le_gt_dec s v0) as [Hle | Hgt].
      * apply gamma_convex with (a := s / w) (b := v0 / w); try assumption.
        split; apply Z.div_le_mono; lia.
      * apply gamma_convex with (a := v0 / w) (b := s / w); try assumption.
        split; apply Z.div_le_mono; lia.
Qed.

Lemma fdivp_step3 X Y Z0 : ~ isbot X -> ~ isbot Y ->
  ~ isbot (imeet Z0 (fden X Y)) ->
  ~ isbot (imeet Y (fnum X (imeet Z0 (fden X Y)))) ->
  hull (fun u => exists v w,
          gamma_i X u /\ gamma_i Y v /\ gamma_i Z0 w /\ (0 < w /\ u = v / w))
       (imeet X (fdivp (imeet Y (fnum X (imeet Z0 (fden X Y))))
                       (imeet Z0 (fden X Y)))).
Proof.
  intros HX HY Hz1 Hy1.
  pose proof (fun w => @fdivp_step1 X Y Z0 w HX HY) as G1.
  pose proof (@fden_meet_ge1 X Y Z0 Hz1) as Hge.
  pose proof (@fdivp_step2 X Y Z0 HX HY Hz1) as [S2 _].
  set (z1 := imeet Z0 (fden X Y)) in *.
  set (y1 := imeet Y (fnum X z1)) in *.
  apply hull_ext with (S := fun u => gamma_i X u /\ fp_quo_set y1 z1 u).
  - intro u. split.
    + intros [Hu [v [w [Hv [Hw E]]]]]. exists v, w.
      apply G1 in Hw. destruct Hw as [u' [v' [_ [_ [Hz [Hpos _]]]]]].
      apply gamma_imeet in Hv. destruct Hv as [Hv _].
      split; [assumption|]. split; [assumption|]. split; [assumption|].
      split; assumption.
    + intros [v [w [Hu [Hv [Hz HR]]]]]. split; [assumption|]. exists v, w.
      split; [apply S2; exists u, w; auto|].
      split; [apply G1; exists u, v; auto | apply HR].
  - apply hull_meet_slices.
    + apply fdivp_hull; assumption.
    + intros s [v [w [Hv [Hw E]]]].
      pose proof Hw as Hw'. apply G1 in Hw'.
      destruct Hw' as [u0 [v0 [Hu0 [Hv0 [Hz0 [Hpos E0]]]]]].
      assert (Hv0' : gamma_i y1 v0) by (apply S2; exists u0, w; auto).
      exists u0. split; [exists v0, w; auto | split; [assumption|]].
      intros n Hn.
      destruct (Z.eq_dec n s) as [-> | Ns]; [exists v, w; auto|].
      destruct (Z.eq_dec n u0) as [-> | Nu]; [exists v0, w; auto|].
      exists (n * w), w. split; [|split; [assumption | symmetry; apply Z.div_mul; lia]].
      subst s u0.
      pose proof (Z.div_mod v w ltac:(lia)). pose proof (Z.mod_pos_bound v w Hpos).
      pose proof (Z.div_mod v0 w ltac:(lia)). pose proof (Z.mod_pos_bound v0 w Hpos).
      assert (C : (v / w < n /\ n < v0 / w) \/ (v0 / w < n /\ n < v / w)) by lia.
      destruct C as [[C1 C2] | [C1 C2]].
      * assert ((v / w + 1) * w <= n * w) by (apply Z.mul_le_mono_nonneg_r; lia).
        assert (n * w <= (v0 / w - 1) * w) by (apply Z.mul_le_mono_nonneg_r; lia).
        apply gamma_convex with (a := v) (b := v0); try assumption. lia.
      * assert ((v0 / w + 1) * w <= n * w) by (apply Z.mul_le_mono_nonneg_r; lia).
        assert (n * w <= (v / w - 1) * w) by (apply Z.mul_le_mono_nonneg_r; lia).
        apply gamma_convex with (a := v0) (b := v); try assumption. lia.
Qed.

(* ====================================================================== *)
(** * 8. Constraints                                                       *)
(* ====================================================================== *)

Inductive Op : Type := Add | Sub | Mul | FDiv | CDiv | TDiv | EDiv | FDivPos.

(** Truncation of a real number (floor if non-negative, ceiling otherwise). *)
Definition truncR (r : R) : Z := if Rle_dec 0 r then floorR r else ceilR r.

(** [relR op x y z]: the relation x = y op z, exactly as in the paper
    (the divisions are performed in the real numbers). *)
Definition relR (op : Op) (x y z : Z) : Prop :=
  match op with
  | Add => x = y + z
  | Sub => x = y - z
  | Mul => x = y * z
  | FDiv => z <> 0 /\ x = floorR (IZR y / IZR z)
  | CDiv => z <> 0 /\ x = ceilR (IZR y / IZR z)
  | TDiv => z <> 0 /\ x = truncR (IZR y / IZR z)
  | EDiv => z <> 0 /\
            x = if Z_lt_dec 0 z then floorR (IZR y / IZR z) else ceilR (IZR y / IZR z)
  | FDivPos => (z <> 0 /\ x = floorR (IZR y / IZR z)) /\ 0 < z
  end.

(** The same relations expressed with the Euclidean division of [Z]. *)
Definition relZ (op : Op) (x y z : Z) : Prop :=
  match op with
  | Add => x = y + z
  | Sub => x = y - z
  | Mul => x = y * z
  | FDiv => z <> 0 /\ x = y / z
  | CDiv => z <> 0 /\ x = - ((- y) / z)
  | TDiv => z <> 0 /\ x = if 0 <=? y * z then y / z else - ((- y) / z)
  | EDiv => z <> 0 /\ x = if 0 <? z then y / z else - ((- y) / z)
  | FDivPos => 0 < z /\ x = y / z
  end.

Lemma truncR_div y z : z <> 0 ->
  truncR (IZR y / IZR z) = if 0 <=? y * z then y / z else - ((- y) / z).
Proof.
  intro Hz. pose proof (Rdiv_sign y Hz) as Hs. unfold truncR.
  rewrite (floorR_div y Hz), (ceilR_div y Hz).
  destruct (Rle_dec 0 (IZR y / IZR z)) as [Hr | Hr];
    destruct (Z.leb_spec 0 (y * z)) as [Hl | Hl]; try reflexivity; exfalso.
  - apply Hs in Hr. lia.
  - apply Hr, Hs, Hl.
Qed.

Lemma relR_relZ op x y z : relR op x y z <-> relZ op x y z.
Proof.
  destruct op; simpl; try tauto.
  - split; intros [Hz H]; (split; [assumption|]).
    + rewrite <- (floorR_div y Hz). assumption.
    + rewrite (floorR_div y Hz). assumption.
  - split; intros [Hz H]; (split; [assumption|]).
    + rewrite <- (ceilR_div y Hz). assumption.
    + rewrite (ceilR_div y Hz). assumption.
  - split; intros [Hz H]; (split; [assumption|]).
    + rewrite <- (truncR_div y Hz). assumption.
    + rewrite (truncR_div y Hz). assumption.
  - split; intros [Hz H]; (split; [assumption|]); subst x;
      destruct (Z_lt_dec 0 z); destruct (Z.ltb_spec 0 z); try lia;
      first [ apply floorR_div | apply ceilR_div
            | symmetry; apply floorR_div | symmetry; apply ceilR_div ]; assumption.
  - split.
    + intros [[Hz H] Hp]. split; [assumption|].
      rewrite <- (floorR_div y Hz). assumption.
    + intros [Hp H]. assert (Hz : z <> 0) by lia. split; [split|]; try assumption.
      rewrite (floorR_div y Hz). assumption.
Qed.

Fixpoint compose_all {T : Type} (fs : list (T -> T)) : T -> T :=
  match fs with
  | [] => fun t => t
  | f :: fs => fun t => f (compose_all fs t)
  end.

(* ====================================================================== *)
(** * 8b. Ternary constraints over intervals                               *)
(* ====================================================================== *)

(** [sol3 R3 A B C u v w]: (u, v, w) is a solution of [R3] in the box
    A x B x C. *)
Definition sol3 (R3 : Z -> Z -> Z -> Prop) (A B C : Itv) (u v w : Z) : Prop :=
  gamma_i A u /\ gamma_i B v /\ gamma_i C w /\ R3 u v w.

(** ** Addition: the three steps of the propagator are exact *)

Lemma add_step1 X0 Y0 Z0 u : ~ isbot Y0 -> ~ isbot Z0 ->
  (gamma_i (imeet X0 (iadd Y0 Z0)) u <-> exists v w, sol3 (relZ Add) X0 Y0 Z0 u v w).
Proof.
  intros HY HZ. split.
  - intro H. apply gamma_imeet in H. destruct H as [Hu H].
    apply (gamma_iadd u HY HZ) in H. destruct H as [v [w [Hv [Hw E]]]].
    exists v, w. split; [assumption | split; [assumption | split; [assumption | exact E]]].
  - intros [v [w [Hu [Hv [Hw E]]]]]. apply gamma_imeet. split; [assumption|].
    apply (gamma_iadd u HY HZ). exists v, w.
    split; [assumption | split; [assumption | exact E]].
Qed.

Lemma add_step2 X0 Y0 Z0 x1 v :
  (forall u, gamma_i x1 u <-> exists v w, sol3 (relZ Add) X0 Y0 Z0 u v w) ->
  ~ isbot x1 -> ~ isbot Z0 ->
  (gamma_i (imeet Y0 (isub x1 Z0)) v <-> exists u w, sol3 (relZ Add) X0 Y0 Z0 u v w).
Proof.
  intros C1 HX HZ. split.
  - intro H. apply gamma_imeet in H. destruct H as [Hv H].
    apply (gamma_isub v HX HZ) in H. destruct H as [u [w [Hu [Hw E]]]].
    apply C1 in Hu. destruct Hu as [v' [w' [Hu _]]].
    exists u, w. split; [assumption | split; [assumption | split; [assumption|]]].
    change (u = v + w). lia.
  - intros [u [w [Hu [Hv [Hw E]]]]]. apply gamma_imeet. split; [assumption|].
    apply (gamma_isub v HX HZ). exists u, w. split; [|split; [assumption|]].
    + apply C1. exists v, w.
      split; [assumption | split; [assumption | split; [assumption | exact E]]].
    + change (u = v + w) in E. lia.
Qed.

Lemma add_step3 X0 Y0 Z0 x1 y1 w :
  (forall u, gamma_i x1 u <-> exists v w, sol3 (relZ Add) X0 Y0 Z0 u v w) ->
  (forall v, gamma_i y1 v <-> exists u w, sol3 (relZ Add) X0 Y0 Z0 u v w) ->
  ~ isbot x1 -> ~ isbot y1 ->
  (gamma_i (imeet Z0 (isub x1 y1)) w <-> exists u v, sol3 (relZ Add) X0 Y0 Z0 u v w).
Proof.
  intros C1 C2 HX HY. split.
  - intro H. apply gamma_imeet in H. destruct H as [Hw H].
    apply (gamma_isub w HX HY) in H. destruct H as [u [v [Hu [Hv E]]]].
    apply C1 in Hu. destruct Hu as [v' [w' [Hu _]]].
    apply C2 in Hv. destruct Hv as [u' [w'' [_ [Hv _]]]].
    exists u, v. split; [assumption | split; [assumption | split; [assumption|]]].
    change (u = v + w). lia.
  - intros [u [v [Hu [Hv [Hw E]]]]]. apply gamma_imeet. split; [assumption|].
    apply (gamma_isub w HX HY). exists u, v.
    assert (S : sol3 (relZ Add) X0 Y0 Z0 u v w).
    { split; [assumption | split; [assumption | split; [assumption | exact E]]]. }
    split; [apply C1; exists v, w; exact S | split; [apply C2; exists u, w; exact S|]].
    change (u = v + w) in E. lia.
Qed.

Lemma add_steps X0 Y0 Z0 :
  (forall u v w, sol3 (relZ Add) X0 Y0 Z0 u v w ->
     gamma_i (imeet X0 (iadd Y0 Z0)) u
     /\ gamma_i (imeet Y0 (isub (imeet X0 (iadd Y0 Z0)) Z0)) v
     /\ gamma_i (imeet Z0 (isub (imeet X0 (iadd Y0 Z0))
                               (imeet Y0 (isub (imeet X0 (iadd Y0 Z0)) Z0)))) w)
  /\ (~ isbot (imeet X0 (iadd Y0 Z0)) ->
      ~ isbot (imeet Y0 (isub (imeet X0 (iadd Y0 Z0)) Z0)) ->
      ~ isbot (imeet Z0 (isub (imeet X0 (iadd Y0 Z0))
                              (imeet Y0 (isub (imeet X0 (iadd Y0 Z0)) Z0)))) ->
      hull (fun u => exists v w, sol3 (relZ Add) X0 Y0 Z0 u v w)
           (imeet X0 (iadd Y0 Z0))
      /\ hull (fun v => exists u w, sol3 (relZ Add) X0 Y0 Z0 u v w)
              (imeet Y0 (isub (imeet X0 (iadd Y0 Z0)) Z0))
      /\ hull (fun w => exists u v, sol3 (relZ Add) X0 Y0 Z0 u v w)
              (imeet Z0 (isub (imeet X0 (iadd Y0 Z0))
                              (imeet Y0 (isub (imeet X0 (iadd Y0 Z0)) Z0))))).
Proof.
  remember (imeet X0 (iadd Y0 Z0)) as x1 eqn:Ex1.
  remember (imeet Y0 (isub x1 Z0)) as y1 eqn:Ey1.
  remember (imeet Z0 (isub x1 y1)) as z1 eqn:Ez1.
  split.
  - intros u v w S. pose proof S as [Hu [Hv [Hw HR]]].
    pose proof (gamma_isbot Hv) as HY. pose proof (gamma_isbot Hw) as HZ.
    assert (C1 : forall u, gamma_i x1 u <-> exists v w, sol3 (relZ Add) X0 Y0 Z0 u v w).
    { intro u0. rewrite Ex1. exact (@add_step1 X0 Y0 Z0 u0 HY HZ). }
    assert (G1 : gamma_i x1 u) by (apply C1; exists v, w; exact S).
    assert (C2 : forall v, gamma_i y1 v <-> exists u w, sol3 (relZ Add) X0 Y0 Z0 u v w).
    { intro v0. rewrite Ey1. exact (@add_step2 X0 Y0 Z0 x1 v0 C1 (gamma_isbot G1) HZ). }
    assert (G2 : gamma_i y1 v) by (apply C2; exists u, w; exact S).
    split; [exact G1 | split; [exact G2|]].
    rewrite Ez1.
    apply (@add_step3 X0 Y0 Z0 x1 y1 w C1 C2 (gamma_isbot G1) (gamma_isbot G2)).
    exists u, v. exact S.
  - intros N1 N2 N3.
    assert (HY : ~ isbot Y0).
    { intro B. apply N2. rewrite Ey1. eapply isbot_down; [apply imeet_ile_l | exact B]. }
    assert (HZ : ~ isbot Z0).
    { intro B. apply N3. rewrite Ez1. eapply isbot_down; [apply imeet_ile_l | exact B]. }
    assert (C1 : forall u, gamma_i x1 u <-> exists v w, sol3 (relZ Add) X0 Y0 Z0 u v w).
    { intro u0. rewrite Ex1. exact (@add_step1 X0 Y0 Z0 u0 HY HZ). }
    assert (C2 : forall v, gamma_i y1 v <-> exists u w, sol3 (relZ Add) X0 Y0 Z0 u v w).
    { intro v0. rewrite Ey1. exact (@add_step2 X0 Y0 Z0 x1 v0 C1 N1 HZ). }
    assert (C3 : forall w, gamma_i z1 w <-> exists u v, sol3 (relZ Add) X0 Y0 Z0 u v w).
    { intro w0. rewrite Ez1. exact (@add_step3 X0 Y0 Z0 x1 y1 w0 C1 C2 N1 N2). }
    split; [|split].
    + apply hull_ext with (S := gamma_i x1); [exact C1 | apply hull_gamma; assumption].
    + apply hull_ext with (S := gamma_i y1); [exact C2 | apply hull_gamma; assumption].
    + apply hull_ext with (S := gamma_i z1); [exact C3 | apply hull_gamma; assumption].
Qed.

(** ** Floor division with a positive divisor: the three steps *)

Lemma fdivp_steps X0 Y0 Z0 :
  (forall u v w, sol3 (relZ FDivPos) X0 Y0 Z0 u v w ->
     gamma_i (imeet X0 (fdivp (imeet Y0 (fnum X0 (imeet Z0 (fden X0 Y0))))
                              (imeet Z0 (fden X0 Y0)))) u
     /\ gamma_i (imeet Y0 (fnum X0 (imeet Z0 (fden X0 Y0)))) v
     /\ gamma_i (imeet Z0 (fden X0 Y0)) w)
  /\ (~ isbot (imeet X0 (fdivp (imeet Y0 (fnum X0 (imeet Z0 (fden X0 Y0))))
                               (imeet Z0 (fden X0 Y0)))) ->
      ~ isbot (imeet Y0 (fnum X0 (imeet Z0 (fden X0 Y0)))) ->
      ~ isbot (imeet Z0 (fden X0 Y0)) ->
      hull (fun u => exists v w, sol3 (relZ FDivPos) X0 Y0 Z0 u v w)
           (imeet X0 (fdivp (imeet Y0 (fnum X0 (imeet Z0 (fden X0 Y0))))
                            (imeet Z0 (fden X0 Y0))))
      /\ hull (fun v => exists u w, sol3 (relZ FDivPos) X0 Y0 Z0 u v w)
              (imeet Y0 (fnum X0 (imeet Z0 (fden X0 Y0))))
      /\ hull (fun w => exists u v, sol3 (relZ FDivPos) X0 Y0 Z0 u v w)
              (imeet Z0 (fden X0 Y0))).
Proof.
  split.
  - intros u v w S. pose proof S as [Hu [Hv [Hw HR]]].
    pose proof (gamma_isbot Hu) as HX. pose proof (gamma_isbot Hv) as HY.
    assert (G1 : gamma_i (imeet Z0 (fden X0 Y0)) w).
    { apply (@fdivp_step1 X0 Y0 Z0 w HX HY). exists u, v. exact S. }
    pose proof (gamma_isbot G1) as N1.
    destruct (@fdivp_step2 X0 Y0 Z0 HX HY N1) as [S2 _].
    assert (G2 : gamma_i (imeet Y0 (fnum X0 (imeet Z0 (fden X0 Y0)))) v).
    { apply S2. exists u, w. exact S. }
    pose proof (gamma_isbot G2) as N2.
    destruct (@fdivp_step3 X0 Y0 Z0 HX HY N1 N2) as [S3 _].
    split; [apply S3; exists v, w; exact S | split; [exact G2 | exact G1]].
  - intros N3 N2 N1.
    assert (HX : ~ isbot X0).
    { intro B. apply N3. eapply isbot_down; [apply imeet_ile_l | exact B]. }
    assert (HY : ~ isbot Y0).
    { intro B. apply N2. eapply isbot_down; [apply imeet_ile_l | exact B]. }
    split; [exact (@fdivp_step3 X0 Y0 Z0 HX HY N1 N2)|].
    split; [exact (@fdivp_step2 X0 Y0 Z0 HX HY N1)|].
    apply hull_ext with (S := gamma_i (imeet Z0 (fden X0 Y0))); [|apply hull_gamma; assumption].
    intro w. exact (@fdivp_step1 X0 Y0 Z0 w HX HY).
Qed.

(** ** The four integer divisions in terms of the positive floor division *)

Lemma relZ_fdiv_split u v w :
  relZ FDiv u v w <-> relZ FDivPos u v w \/ relZ FDivPos u (- v) (- w).
Proof.
  simpl. destruct (Z.eq_dec w 0) as [Hw | Hw]; [lia|].
  rewrite (Z.div_opp_opp v w Hw). lia.
Qed.

Lemma relZ_cdiv_split u v w :
  relZ CDiv u v w <-> relZ FDivPos (- u) (- v) w \/ relZ FDivPos (- u) v (- w).
Proof.
  simpl. destruct (Z.eq_dec w 0) as [Hw | Hw]; [lia|].
  rewrite <- (Zdiv_opp_l v Hw). lia.
Qed.

Lemma relZ_ediv_split u v w :
  relZ EDiv u v w <-> relZ FDivPos u v w \/ relZ FDivPos (- u) v (- w).
Proof.
  simpl. destruct (Z.eq_dec w 0) as [Hw | Hw]; [lia|].
  rewrite <- (Zdiv_opp_l v Hw). destruct (Z.ltb_spec 0 w); lia.
Qed.

Lemma relZ_tdiv_split u v w :
  relZ TDiv u v w <->
  (((relZ FDivPos u v w /\ 0 <= v) \/ (relZ FDivPos (- u) v (- w) /\ 0 <= v))
   \/ (relZ FDivPos (- u) (- v) w /\ v <= 0))
  \/ (relZ FDivPos u (- v) (- w) /\ v <= 0).
Proof.
  simpl. destruct (Z.eq_dec w 0) as [Hw | Hw]; [lia|].
  rewrite (Z.div_opp_opp v w Hw), <- (Zdiv_opp_l v Hw).
  destruct (Z.eq_dec v 0) as [Hv | Hv].
  - subst v. replace (0 * w) with 0 by ring. replace (- 0) with 0 by ring.
    rewrite (Z.div_0_l w Hw). simpl. lia.
  - destruct (Z.leb_spec 0 (v * w)) as [H | H].
    + assert ((0 < v /\ 0 < w) \/ (v < 0 /\ w < 0)) by nia. lia.
    + assert ((0 < v /\ w < 0) \/ (v < 0 /\ 0 < w)) by nia. lia.
Qed.

(** *** Claim 18 (on integers): for z <> 0, x = y * z iff y = cdiv(x, z)
        and y = fdiv(x, z) *)

Lemma mul_iff_divs u v w : w <> 0 ->
  (u = v * w <-> relZ CDiv v u w /\ relZ FDiv v u w).
Proof.
  intro Hw. simpl. split.
  - intros ->. split; (split; [assumption|]).
    + replace (- (v * w)) with ((- v) * w) by ring. rewrite (Z.div_mul (- v) w Hw). lia.
    + rewrite (Z.div_mul v w Hw). reflexivity.
  - intros [[_ H1] [_ H2]].
    pose proof (Z.div_mod u w Hw) as D1. pose proof (Z.div_mod (- u) w Hw) as D2.
    rewrite <- H2 in D1.
    assert (E : - u / w = - v) by lia. rewrite E in D2.
    destruct (Z_lt_le_dec 0 w) as [Hp | Hn].
    + pose proof (Z.mod_pos_bound u w Hp). pose proof (Z.mod_pos_bound (- u) w Hp). lia.
    + assert (Hn' : w < 0) by lia.
      pose proof (Z.mod_neg_bound u w Hn'). pose proof (Z.mod_neg_bound (- u) w Hn'). lia.
Qed.

(** ** The backward multiplication function of Apt and Zoeteweij *)

Lemma Zdiv_abs_bound_pos x z : 0 < z -> - Z.abs x <= x / z <= Z.abs x.
Proof.
  intro Hz. destruct (Z_le_gt_dec 0 x) as [Hx | Hx].
  - assert (0 <= x / z) by (apply Z.div_pos; lia).
    assert (x / z <= x) by (apply (proj2 (@Zdiv_le_iff x x z Hz)); nia).
    lia.
  - assert (x / z < 0) by (apply Z.div_lt_upper_bound; lia).
    assert (x <= x / z) by (apply (proj2 (@Zdiv_ge_iff x x z Hz)); nia).
    lia.
Qed.

Lemma Zdiv_abs_bound x z : z <> 0 -> - Z.abs x <= x / z <= Z.abs x.
Proof.
  intro Hz. destruct (Z_lt_le_dec 0 z) as [Hp | Hn].
  - apply Zdiv_abs_bound_pos; assumption.
  - rewrite <- (Z.div_opp_opp x z Hz).
    pose proof (@Zdiv_abs_bound_pos (- x) (- z) ltac:(lia)). lia.
Qed.

Lemma zfdiv_sym_bound a b x z :
  (zlt (Fin 0) a \/ zlt b (Fin 0)) -> zle a x -> zle x b ->
  (zlt (Fin 0) z \/ zlt z (Fin 0)) ->
  zle (zmin a (zneg b)) (zfdiv x z) /\ zle (zfdiv x z) (zmax (zneg a) b).
Proof.
  unfold zmin, zmax.
  destruct a as [|a|], b as [|b|], x as [|x|], z as [|z|]; simpl; intros Hs Hax Hxb Hz;
    try contradiction; try tauto;
    try (pose proof (@Zdiv_abs_bound x z ltac:(lia)));
    zb; zfinish.
Qed.

Lemma zcdiv_sym_bound a b x z :
  (zlt (Fin 0) a \/ zlt b (Fin 0)) -> zle a x -> zle x b ->
  (zlt (Fin 0) z \/ zlt z (Fin 0)) ->
  zle (zmin a (zneg b)) (zcdiv x z) /\ zle (zcdiv x z) (zmax (zneg a) b).
Proof.
  unfold zmin, zmax, zcdiv.
  destruct a as [|a|], b as [|b|], x as [|x|], z as [|z|]; simpl; intros Hs Hax Hxb Hz;
    try contradiction; try tauto;
    try (pose proof (@Zdiv_abs_bound (- x) z ltac:(lia)));
    zb; zfinish.
Qed.

Lemma zmin4_zneg_le p q r s :
  zle (zmin4 (zneg r) (zneg s) (zneg p) (zneg q)) (zneg (zmax4 p q r s)).
Proof.
  destruct (zmin4_le (zneg r) (zneg s) (zneg p) (zneg q)) as [M1 [M2 [M3 M4]]].
  apply (proj2 (zle_zneg_r _ _)).
  apply zmax4_lub; apply (proj1 (zle_zneg_r _ _)); assumption.
Qed.

Lemma zmax4_zneg_ge p q r s :
  zle (zneg (zmin4 p q r s)) (zmax4 (zneg r) (zneg s) (zneg p) (zneg q)).
Proof.
  destruct (zmax4_ge (zneg r) (zneg s) (zneg p) (zneg q)) as [M1 [M2 [M3 M4]]].
  apply (proj2 (zle_zneg_l _ _)).
  apply zmin4_glb; apply (proj1 (zle_zneg_l _ _)); assumption.
Qed.

Lemma zcdiv_box a b c d x z :
  (zlt (Fin 0) c \/ zlt d (Fin 0)) -> zle a x -> zle x b -> zle c z -> zle z d ->
  zle (zmin4 (zcdiv a c) (zcdiv a d) (zcdiv b c) (zcdiv b d)) (zcdiv x z)
  /\ zle (zcdiv x z) (zmax4 (zcdiv a c) (zcdiv a d) (zcdiv b c) (zcdiv b d)).
Proof.
  intros Hs Hax Hxb Hcz Hzd. unfold zcdiv.
  destruct (@zfdiv_box (zneg b) (zneg a) c d (zneg x) z Hs
              (proj2 (zle_zneg b x) Hxb) (proj2 (zle_zneg x a) Hax) Hcz Hzd) as [L U].
  split.
  - eapply zle_trans; [apply zmin4_zneg_le|]. apply (proj2 (zle_zneg _ _)). exact U.
  - eapply zle_trans; [|apply zmax4_zneg_ge]. apply (proj2 (zle_zneg _ _)). exact L.
Qed.

(** [mulback_k A C]: second part of [mulback], once zero has been removed
    from the bounds of the divisor [C] when the dividend [A] is non-zero. *)
Definition mulback_k (A C : Itv) : Itv :=
  let a := fst A in let b := snd A in
  let c := fst C in let d := snd C in
  if notin 0 C then
    (zmin4 (zcdiv a c) (zcdiv a d) (zcdiv b c) (zcdiv b d),
     zmax4 (zfdiv a c) (zfdiv a d) (zfdiv b c) (zfdiv b d))
  else if notin 0 A then (zmin a (zneg b), zmax (zneg a) b)
  else itop.

(** [mulback [a,b] [c,d]] (Figure 2); the tests "a > 0 \/ b < 0" and
    "c > 0 \/ d < 0" are the tests "0 notin [a,b]" and "0 notin [c,d]". *)
Definition mulback (A C : Itv) : Itv :=
  if notin 0 A then iassign C (neqzero C) (mulback_k A) else mulback_k A C.

Lemma notin0_cases A : notin 0 A = true -> zlt (Fin 0) (fst A) \/ zlt (snd A) (Fin 0).
Proof.
  unfold notin. intro H. apply orb_true_iff in H.
  destruct H as [H | H]; [left | right]; apply zltb_spec; assumption.
Qed.

Lemma notin_anti v i j : ile i j -> notin v j = true -> notin v i = true.
Proof.
  intros H Hj. apply notin_spec. intro G. apply (proj1 (notin_spec v j) Hj).
  eapply ile_gamma; eauto.
Qed.

Lemma ile_top i : ile i itop.
Proof. isolve. Qed.

Lemma mulback_k_bounds A C vx vz :
  gamma_i A vx -> gamma_i C vz -> vz <> 0 ->
  notin 0 A || notin 0 C = true ->
  zle (fst (mulback_k A C)) (Fin (- ((- vx) / vz)))
  /\ zle (Fin (vx / vz)) (snd (mulback_k A C)).
Proof.
  intros [Ha Hb] [Hc Hd] Hvz Hg. unfold mulback_k. cbv zeta.
  assert (Hnz : zlt (Fin 0) (Fin vz) \/ zlt (Fin vz) (Fin 0)) by (simpl; lia).
  destruct (notin 0 C) eqn:EC.
  - pose proof (@notin0_cases C EC) as Hs. cbn [fst snd]. split.
    + change (Fin (- (- vx / vz))) with (zcdiv (Fin vx) (Fin vz)).
      apply (proj1 (@zcdiv_box (fst A) (snd A) (fst C) (snd C) (Fin vx) (Fin vz)
                      Hs Ha Hb Hc Hd)).
    + change (Fin (vx / vz)) with (zfdiv (Fin vx) (Fin vz)).
      apply (proj2 (@zfdiv_box (fst A) (snd A) (fst C) (snd C) (Fin vx) (Fin vz)
                      Hs Ha Hb Hc Hd)).
  - destruct (notin 0 A) eqn:EA; [|simpl in Hg; discriminate].
    pose proof (@notin0_cases A EA) as Hs. cbn [fst snd]. split.
    + change (Fin (- (- vx / vz))) with (zcdiv (Fin vx) (Fin vz)).
      apply (proj1 (@zcdiv_sym_bound (fst A) (snd A) (Fin vx) (Fin vz) Hs Ha Hb Hnz)).
    + change (Fin (vx / vz)) with (zfdiv (Fin vx) (Fin vz)).
      apply (proj2 (@zfdiv_sym_bound (fst A) (snd A) (Fin vx) (Fin vz) Hs Ha Hb Hnz)).
Qed.

(** For x in A and a non-zero z in C: ceil(x/z) and floor(x/z) lie within
    the bounds computed by [mulback]. *)
Lemma mulback_bounds A C vx vz :
  gamma_i A vx -> gamma_i C vz -> vz <> 0 ->
  notin 0 A || notin 0 C = true ->
  zle (fst (mulback A C)) (Fin (- ((- vx) / vz)))
  /\ zle (Fin (vx / vz)) (snd (mulback A C)).
Proof.
  intros HA HC Hvz Hg. unfold mulback.
  destruct (notin 0 A) eqn:En.
  - unfold iassign.
    assert (G : gamma_i (imeet C (neqzero C)) vz).
    { apply gamma_imeet. split; [assumption | apply neqzero_sound; assumption]. }
    destruct (isbotb (imeet C (neqzero C))) eqn:Eb.
    + apply isbotb_spec in Eb. exfalso. exact (isbot_gamma Eb G).
    + apply mulback_k_bounds; try assumption. rewrite En. reflexivity.
  - apply mulback_k_bounds; try assumption. rewrite En. exact Hg.
Qed.

Lemma mulback_top A C : notin 0 A = false -> notin 0 C = false -> mulback A C = itop.
Proof. intros H1 H2. unfold mulback, mulback_k. rewrite H1, H2. reflexivity. Qed.

Lemma mulback_sound A C vx vy vz :
  gamma_i A vx -> gamma_i C vz -> vx = vy * vz -> gamma_i (mulback A C) vy.
Proof.
  intros HA HC E.
  destruct (notin 0 A || notin 0 C) eqn:Eg.
  - assert (Hz : vz <> 0).
    { intro Hz. subst vz. replace (vy * 0) with 0 in E by ring. subst vx.
      apply orb_true_iff in Eg.
      destruct Eg as [Eg | Eg]; apply notin_spec in Eg; contradiction. }
    destruct (@mulback_bounds A C vx vz HA HC Hz Eg) as [L U].
    assert (E1 : - (- vx / vz) = vy).
    { subst vx. replace (- (vy * vz)) with ((- vy) * vz) by ring.
      rewrite (Z.div_mul (- vy) vz Hz). lia. }
    assert (E2 : vx / vz = vy) by (subst vx; apply Z.div_mul; assumption).
    rewrite E1 in L. rewrite E2 in U. split; assumption.
  - apply orb_false_iff in Eg. destruct Eg as [E1 E2]. rewrite (@mulback_top A C E1 E2).
    unfold gamma_i, itop. simpl. tauto.
Qed.

Lemma sym_itv_mono a b a' b' : zle a' a -> zle b b' ->
  zle (zmin a' (zneg b')) (zmin a (zneg b)) /\ zle (zmax (zneg a) b) (zmax (zneg a') b').
Proof.
  intros H1 H2. split.
  - apply zmin_glb.
    + eapply zle_trans; [apply zmin_l | exact H1].
    + eapply zle_trans; [apply zmin_r | apply (proj2 (zle_zneg _ _)); exact H2].
  - apply zmax_lub.
    + apply zle_trans with (zneg a'); [apply (proj2 (zle_zneg a a')); exact H1 | apply zmax_l].
    + apply zle_trans with b'; [exact H2 | apply zmax_r].
Qed.

Lemma mulback_k_mono A A' C C' :
  ~ isbot A -> ~ isbot C -> ile A A' -> ile C C' ->
  ile (mulback_k A C) (mulback_k A' C').
Proof.
  destruct A as [a b], A' as [a' b'], C as [c d], C' as [c' d'].
  intros HA HC HAA HCC.
  pose proof HAA as [Ha1 Ha2]. pose proof HCC as [Hc1 Hc2]. cbn [fst snd] in *.
  apply nonbot_cases in HA. destruct HA as [Hab _].
  apply nonbot_cases in HC. destruct HC as [Hcd _].
  assert (Hab' : zle a b') by (eapply zle_trans; eauto).
  assert (Ha'b : zle a' b) by (eapply zle_trans; eauto).
  assert (Hcd' : zle c d') by (eapply zle_trans; eauto).
  assert (Hc'd : zle c' d) by (eapply zle_trans; eauto).
  unfold mulback_k. cbv zeta. cbn [fst snd].
  destruct (notin 0 (c', d')) eqn:EC'.
  - rewrite (@notin_anti 0 (c, d) (c', d') HCC EC').
    pose proof (@notin0_cases (c', d') EC') as Hs. cbn [fst snd] in Hs.
    split; cbn [fst snd].
    + apply zmin4_glb.
      * apply (proj1 (@zcdiv_box a' b' c' d' a c Hs Ha1 Hab' Hc1 Hcd')).
      * apply (proj1 (@zcdiv_box a' b' c' d' a d Hs Ha1 Hab' Hc'd Hc2)).
      * apply (proj1 (@zcdiv_box a' b' c' d' b c Hs Ha'b Ha2 Hc1 Hcd')).
      * apply (proj1 (@zcdiv_box a' b' c' d' b d Hs Ha'b Ha2 Hc'd Hc2)).
    + apply zmax4_lub.
      * apply (proj2 (@zfdiv_box a' b' c' d' a c Hs Ha1 Hab' Hc1 Hcd')).
      * apply (proj2 (@zfdiv_box a' b' c' d' a d Hs Ha1 Hab' Hc'd Hc2)).
      * apply (proj2 (@zfdiv_box a' b' c' d' b c Hs Ha'b Ha2 Hc1 Hcd')).
      * apply (proj2 (@zfdiv_box a' b' c' d' b d Hs Ha'b Ha2 Hc'd Hc2)).
  - destruct (notin 0 (c, d)) eqn:EC.
    + destruct (notin 0 (a', b')) eqn:EA'; [|apply ile_top].
      pose proof (@notin0_cases (a', b') EA') as Hs. cbn [fst snd] in Hs.
      pose proof (@notin0_cases (c, d) EC) as Hg. cbn [fst snd] in Hg.
      assert (Hcz : zlt (Fin 0) c \/ zlt c (Fin 0)).
      { destruct Hg as [Hg | Hg]; [left; assumption|].
        right. apply zle_lt_trans with d; assumption. }
      assert (Hdz : zlt (Fin 0) d \/ zlt d (Fin 0)).
      { destruct Hg as [Hg | Hg]; [|right; assumption].
        left. apply zlt_le_trans with c; assumption. }
      split; cbn [fst snd].
      * apply zmin4_glb.
        -- apply (proj1 (@zcdiv_sym_bound a' b' a c Hs Ha1 Hab' Hcz)).
        -- apply (proj1 (@zcdiv_sym_bound a' b' a d Hs Ha1 Hab' Hdz)).
        -- apply (proj1 (@zcdiv_sym_bound a' b' b c Hs Ha'b Ha2 Hcz)).
        -- apply (proj1 (@zcdiv_sym_bound a' b' b d Hs Ha'b Ha2 Hdz)).
      * apply zmax4_lub.
        -- apply (proj2 (@zfdiv_sym_bound a' b' a c Hs Ha1 Hab' Hcz)).
        -- apply (proj2 (@zfdiv_sym_bound a' b' a d Hs Ha1 Hab' Hdz)).
        -- apply (proj2 (@zfdiv_sym_bound a' b' b c Hs Ha'b Ha2 Hcz)).
        -- apply (proj2 (@zfdiv_sym_bound a' b' b d Hs Ha'b Ha2 Hdz)).
    + destruct (notin 0 (a', b')) eqn:EA'; [|apply ile_top].
      rewrite (@notin_anti 0 (a, b) (a', b') HAA EA').
      destruct (@sym_itv_mono a b a' b' Ha1 Ha2) as [S1 S2].
      split; cbn [fst snd]; assumption.
Qed.

Lemma neqzero_mono C C' : ile C C' -> ile (neqzero C) (neqzero C').
Proof. unfold neqzero. isolve. Qed.

Lemma imeet_mono i i' j j' : ile i i' -> ile j j' -> ile (imeet i j) (imeet i' j').
Proof.
  intros H1 H2. apply imeet_glb.
  - eapply ile_trans; [apply imeet_ile_l | exact H1].
  - eapply ile_trans; [apply imeet_ile_r | exact H2].
Qed.

Lemma mulback_mono A A' C C' :
  ~ isbot A -> ~ isbot C -> ile A A' -> ile C C' ->
  ble (mulback A C) (mulback A' C').
Proof.
  intros HA HC HAA HCC. unfold mulback.
  assert (HM : ile (imeet C (neqzero C)) (imeet C' (neqzero C'))).
  { apply imeet_mono; [assumption | apply neqzero_mono; assumption]. }
  destruct (notin 0 A') eqn:EA'.
  - rewrite (@notin_anti 0 A A' HAA EA'). unfold iassign.
    destruct (isbotb (imeet C (neqzero C))) eqn:Eb.
    + left. apply isbotb_spec; assumption.
    + apply isbotb_false in Eb.
      assert (Eb' : isbotb (imeet C' (neqzero C')) = false).
      { apply isbotb_false. intro Hb. apply Eb. eapply isbot_down; eauto. }
      rewrite Eb'. right. apply mulback_k_mono; assumption.
  - destruct (notin 0 A) eqn:EA.
    + unfold iassign. destruct (isbotb (imeet C (neqzero C))) eqn:Eb.
      * left. apply isbotb_spec; assumption.
      * apply isbotb_false in Eb. right. apply mulback_k_mono; try assumption.
        eapply ile_trans; [apply imeet_ile_l | exact HCC].
    + right. apply mulback_k_mono; assumption.
Qed.

(* ====================================================================== *)
(** * 9. Abstract satisfaction over a finite set of variables              *)
(* ====================================================================== *)

Section Propagation.
  (** [X] is the finite set of variables. *)
  Variable X : Type.
  Hypothesis X_eq_dec : forall x y : X, {x = y} + {x <> y}.
  Variable Xs : list X.
  Hypothesis Xs_full : forall x : X, In x Xs.

  (** ** Concrete domain *)

  Definition Asn : Type := X -> Z.
  Definition PAsn : Type := Asn -> Prop.

  (** [mkC op x y z] is the constraint "x = y op z". *)
  Record Constraint : Type := mkC { c_op : Op; c_x : X; c_y : X; c_z : X }.

  (** The variables of a constraint are pairwise distinct. *)
  Definition wf (c : Constraint) : Prop :=
    c_x c <> c_y c /\ c_x c <> c_z c /\ c_y c <> c_z c.

  Definition rel (c : Constraint) : PAsn :=
    fun a => relR (c_op c) (a (c_x c)) (a (c_y c)) (a (c_z c)).

  (** Concrete propagator of a relation and of a constraint. *)
  Definition SR (R : PAsn) : PAsn -> PAsn := fun P a => P a /\ R a.
  Definition Sc (c : Constraint) : PAsn -> PAsn := SR (rel c).

  Lemma SR_closure R : closure_operator subset (SR R).
  Proof.
    split; [|split].
    - intro P. split; intros a; unfold SR; tauto.
    - intros P Q H a [H1 H2]. split; [apply H; assumption | assumption].
    - intros P a [H1 H2]. assumption.
  Qed.

  Lemma compose_Sc cs P a :
    compose_all (map Sc cs) P a <-> P a /\ Forall (fun c => rel c a) cs.
  Proof.
    induction cs as [|c cs IH]; simpl.
    - split; [intro H; split; [assumption | constructor] | intros [H _]; assumption].
    - split.
      + intros [H1 H2]. apply IH in H1. destruct H1 as [HP HF].
        split; [assumption | constructor; assumption].
      + intros [HP HF]. inversion HF; subst.
        split; [apply IH; split; assumption | assumption].
  Qed.

  (* -------------------------------------------------------------------- *)
  (** *** Claim 1: the composition of concrete propagators is a closure    *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_1_concrete_composition_closure (cs : list Constraint) :
    closure_operator subset (compose_all (map Sc cs)).
  Proof.
    split; [|split].
    - intro P. split; intros a Ha; apply compose_Sc; apply compose_Sc in Ha.
      + destruct Ha as [Ha HF]. apply compose_Sc in Ha. exact Ha.
      + destruct Ha as [Ha HF]. split; [apply compose_Sc; split; assumption | assumption].
    - intros P Q H a Ha. apply compose_Sc. apply compose_Sc in Ha.
      destruct Ha; split; [apply H; assumption | assumption].
    - intros P a Ha. apply compose_Sc in Ha. apply Ha.
  Qed.

  (* -------------------------------------------------------------------- *)
  (** *** Claim 5: the composition of sound propagators is sound           *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_5_sound_composition {A : Type} (leA : A -> A -> Prop)
      (alpha : PAsn -> A) (gamma : A -> PAsn)
      (cps : list (Constraint * (A -> A))) :
    preorder leA -> galois subset leA alpha gamma ->
    Forall (fun cp => sound_wrt leA alpha gamma (Sc (fst cp)) (snd cp)) cps ->
    sound_wrt leA alpha gamma
      (compose_all (map (fun cp => Sc (fst cp)) cps))
      (compose_all (map snd cps)).
  Proof.
    intros HA G HF. induction HF as [| cp cps Hcp HF IH]; simpl.
    - intro a. cbv beta. apply (galois_reductive (subset_preorder Asn) G).
    - apply (@sound_compose PAsn A subset leA alpha gamma
               (Sc (fst cp)) (compose_all (map (fun cp0 => Sc (fst cp0)) cps))
               (snd cp) (compose_all (map snd cps))
               (subset_preorder Asn) HA G); [ | exact Hcp | exact IH].
      intros P Q HPQ a [H1 H2]. split; [apply HPQ; assumption | assumption].
  Qed.

  (** ** Cartesian abstraction *)

  Definition DomX : Type := X -> Z -> Prop.

  Definition isbotx (d : DomX) : Prop := exists x, forall v, ~ d x v.
  Definition simx (d d' : DomX) : Prop :=
    (isbotx d /\ isbotx d') \/ forall x v, d x v <-> d' x v.
  Definition lex (d d' : DomX) : Prop :=
    isbotx d \/ forall x, subset (d x) (d' x).

  Lemma least_subset (T : Type) (S : T -> Prop) :
    least subset S <-> forall v, ~ S v.
  Proof.
    split.
    - intros H v Hv. exact (H (fun _ => False) v Hv).
    - intros H Q v Hv. destruct (H v Hv).
  Qed.

  Lemma isbotx_sbot d : isbotx d <-> sbot subset d.
  Proof.
    split; intros [x Hx]; exists x; apply least_subset; assumption.
  Qed.

  Lemma lex_sle d d' : lex d d' <-> sle subset d d'.
  Proof.
    unfold lex, sle. rewrite isbotx_sbot. tauto.
  Qed.

  Lemma simx_ssim d d' : simx d d' <-> ssim subset d d'.
  Proof.
    unfold simx, ssim. rewrite !isbotx_sbot. split; (intros [H | H]; [left; assumption|]).
    - right. intro x. split; intros v Hv; apply (H x v); assumption.
    - right. intros x v. destruct (H x) as [H1 H2]. split; [apply H1 | apply H2].
  Qed.

  (* -------------------------------------------------------------------- *)
  (** *** Claim 2: the Cartesian abstraction is a complete lattice         *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_2_cartesian_complete_lattice : complete_lattice lex simx.
  Proof.
    apply complete_lattice_ext with (le := sle subset) (eqv := ssim subset).
    - intros; symmetry; apply lex_sle.
    - intros; symmetry; apply simx_ssim.
    - apply (@smash_complete_lattice X (Z -> Prop) subset (subset_preorder Z)
               (@set_union Z) (@set_inter Z) (@set_union_lub Z) (@set_inter_glb Z)).
  Qed.

  Definition alphaX (P : PAsn) : DomX := fun x v => exists a, P a /\ a x = v.
  Definition gammaX (d : DomX) : PAsn := fun a => forall x, d x (a x).

  (* -------------------------------------------------------------------- *)
  (** *** Claim 3: Galois connection of the Cartesian abstraction          *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_3_cartesian_galois : galois subset lex alphaX gammaX.
  Proof.
    intros P d. split.
    - intros [[x Hx] | H] a Ha.
      + exfalso. apply (Hx (a x)). exists a; auto.
      + intro x. apply (H x). exists a; auto.
    - intro H. right. intros x v [a [Ha <-]]. apply (H a Ha).
  Qed.

  (** The propagator enforcing generalized arc consistency. *)
  Definition Sx (c : Constraint) : DomX -> DomX :=
    fun d => alphaX (Sc c (gammaX d)).

  Lemma lex_preorder : preorder lex.
  Proof. destruct claim_2_cartesian_complete_lattice as [[H _] _]. exact H. Qed.

  (** Corollary of Proposition 1: GAC propagators are closure operators. *)
  Corollary Sx_closure c : closure_operator lex (Sx c).
  Proof.
    exact (claim_4_galois_closure_operator (subset_preorder Asn) lex_preorder
             claim_3_cartesian_galois (SR_closure (rel c))).
  Qed.

  (** ** Interval abstraction *)

  Definition DomI : Type := X -> Itv.

  Definition isbotI (d : DomI) : Prop := exists x, isbot (d x).
  Definition simI (d d' : DomI) : Prop :=
    (isbotI d /\ isbotI d') \/ forall x, d x = d' x.
  Definition leI (d d' : DomI) : Prop :=
    isbotI d \/ forall x, ble (d x) (d' x).

  (** Deciding whether a domain function is bottom uses the finiteness of X. *)
  Definition isbotIb (d : DomI) : bool := existsb (fun x => isbotb (d x)) Xs.

  Definition joinI (d d' : DomI) : DomI :=
    if isbotIb d then d'
    else if isbotIb d' then d
    else fun x => bjoin (d x) (d' x).
  Definition meetI (d d' : DomI) : DomI := fun x => bmeet (d x) (d' x).

  Lemma isbotIb_spec d : isbotIb d = true <-> isbotI d.
  Proof.
    unfold isbotIb. rewrite existsb_exists. split.
    - intros [x [_ Hx]]. exists x. apply isbotb_spec. assumption.
    - intros [x Hx]. exists x. split; [apply Xs_full | apply isbotb_spec; assumption].
  Qed.

  Lemma isbotIb_false d : isbotIb d = false <-> ~ isbotI d.
  Proof.
    rewrite <- isbotIb_spec. destruct (isbotIb d); split; congruence.
  Qed.

  Lemma isbotI_dec d : {isbotI d} + {~ isbotI d}.
  Proof.
    destruct (isbotIb d) eqn:E;
      [left; apply isbotIb_spec | right; apply isbotIb_false]; assumption.
  Qed.

  Lemma least_ble i : least ble i <-> isbot i.
  Proof.
    split.
    - intro H. destruct (H ibot) as [Hb | Hi]; [assumption|].
      eapply isbot_down; [exact Hi | apply isbot_ibot].
    - intros H j. left; assumption.
  Qed.

  Lemma isbotI_sbot d : isbotI d <-> sbot ble d.
  Proof.
    split; intros [x Hx]; exists x; apply least_ble; assumption.
  Qed.

  Lemma leI_sle d d' : leI d d' <-> sle ble d d'.
  Proof. unfold leI, sle. rewrite isbotI_sbot. tauto. Qed.

  Lemma simI_ssim d d' : simI d d' <-> ssim ble d d'.
  Proof.
    unfold simI, ssim. rewrite !isbotI_sbot. split; (intros [H | H]; [left; assumption|]).
    - right. intro x. rewrite H. split; right; apply ile_refl.
    - rewrite <- !isbotI_sbot.
      assert (Hsim : forall x, isim (d x) (d' x)).
      { intro x. apply ble_partial_order. apply H. }
      destruct (isbotI_dec d) as [[x Hx] | Hn].
      + left. split; [exists x; assumption|]. exists x.
        destruct (Hsim x) as [[_ Hb] | Heq]; [assumption | rewrite <- Heq; assumption].
      + right. intro x. destruct (Hsim x) as [[Hb _] | Heq]; [|assumption].
        exfalso. apply Hn. exists x; assumption.
  Qed.

  Lemma leI_complete_lattice : complete_lattice leI simI.
  Proof.
    apply complete_lattice_ext with (le := sle ble) (eqv := ssim ble).
    - intros; symmetry; apply leI_sle.
    - intros; symmetry; apply simI_ssim.
    - apply (@smash_complete_lattice X Itv ble ble_preorder ilub iglb
               ilub_is_lub iglb_is_glb).
  Qed.

  Lemma leI_partial_order : partial_order leI simI.
  Proof. apply leI_complete_lattice. Qed.

  Lemma leI_preorder : preorder leI.
  Proof. apply leI_partial_order. Qed.

  Lemma leI_refl d : leI d d.
  Proof. apply leI_preorder. Qed.

  Lemma leI_trans d1 d2 d3 : leI d1 d2 -> leI d2 d3 -> leI d1 d3.
  Proof. apply leI_preorder. Qed.

  Lemma simI_leI d d' : simI d d' <-> leI d d' /\ leI d' d.
  Proof. apply leI_partial_order. Qed.

  Lemma simI_refl d : simI d d.
  Proof. right. reflexivity. Qed.

  Lemma simI_sym d d' : simI d d' -> simI d' d.
  Proof. intros [[H1 H2] | H]; [left; auto | right; intro x; symmetry; apply H]. Qed.

  Lemma simI_trans d1 d2 d3 : simI d1 d2 -> simI d2 d3 -> simI d1 d3.
  Proof.
    intros H1 H2. apply simI_leI in H1. apply simI_leI in H2. apply simI_leI.
    destruct H1, H2. split; eapply leI_trans; eauto.
  Qed.

  Lemma leI_nonbot d d' : leI d d' -> ~ isbotI d -> forall x, ile (d x) (d' x).
  Proof.
    intros [H | H] Hn x; [contradiction|].
    apply ble_nonbot; [apply H|]. intro Hb. apply Hn. exists x; assumption.
  Qed.

  Lemma isbotI_down d d' : leI d d' -> isbotI d' -> isbotI d.
  Proof.
    intros [H | H] [x Hx]; [assumption|]. exists x.
    destruct (H x) as [Hb | Hi]; [assumption | eapply isbot_down; eauto].
  Qed.

  Lemma simI_isbotI d d' : simI d d' -> (isbotI d <-> isbotI d').
  Proof.
    intro H. apply simI_leI in H. destruct H.
    split; intro; eapply isbotI_down; eauto.
  Qed.

  Lemma simI_nonbot d d' : simI d d' -> ~ isbotI d -> forall x, d x = d' x.
  Proof. intros [[H _] | H] Hn; [contradiction | assumption]. Qed.

  Lemma joinI_lub d d' : is_lub leI (pair_set d d') (joinI d d').
  Proof.
    unfold joinI.
    destruct (isbotIb d) eqn:Ed.
    { apply isbotIb_spec in Ed. split.
      - intros k [-> | ->]; [left; assumption | apply leI_refl].
      - intros k Hk. apply Hk. right; reflexivity. }
    apply isbotIb_false in Ed.
    destruct (isbotIb d') eqn:Ed'.
    { apply isbotIb_spec in Ed'. split.
      - intros k [-> | ->]; [apply leI_refl | left; assumption].
      - intros k Hk. apply Hk. left; reflexivity. }
    apply isbotIb_false in Ed'. split.
    - intros k [-> | ->]; right; intro x; apply (bjoin_lub (d x) (d' x));
        [left | right]; reflexivity.
    - intros k Hk. right. intro x. apply (bjoin_lub (d x) (d' x)).
      intros c [-> | ->]; right.
      + apply (leI_nonbot (Hk d (or_introl eq_refl)) Ed).
      + apply (leI_nonbot (Hk d' (or_intror eq_refl)) Ed').
  Qed.

  Lemma meetI_glb d d' : is_glb leI (pair_set d d') (meetI d d').
  Proof.
    split.
    - intros k [-> | ->]; right; intro x; apply (bmeet_glb (d x) (d' x));
        [left | right]; reflexivity.
    - intros k Hk. destruct (isbotI_dec k) as [Hb | Hn]; [left; assumption|].
      right. intro x. apply (bmeet_glb (d x) (d' x)).
      intros c [-> | ->]; right.
      + apply (leI_nonbot (Hk d (or_introl eq_refl)) Hn).
      + apply (leI_nonbot (Hk d' (or_intror eq_refl)) Hn).
  Qed.

  (* -------------------------------------------------------------------- *)
  (** *** Claim 10: the interval abstract domain is a complete lattice     *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_10_interval_domain_complete_lattice :
    lattice leI simI joinI meetI /\ complete_lattice leI simI.
  Proof.
    split; [|apply leI_complete_lattice].
    split; [apply leI_partial_order|]. split; [apply joinI_lub | apply meetI_glb].
  Qed.

  Definition alphaI (dx : DomX) : DomI := fun x => alpha_i (dx x).
  Definition gammaI (d : DomI) : DomX := fun x => gamma_i (d x).

  (* -------------------------------------------------------------------- *)
  (** *** Claim 11: Galois connection between the two abstractions         *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_11_interval_domain_galois : galois lex leI alphaI gammaI.
  Proof.
    intros dx d. split.
    - intros [[x Hx] | H].
      + left. exists x. intros v Hv. exact (@alpha_i_nonbot (dx x) v Hv Hx).
      + right. intros x v Hv. apply (ble_gamma (H x)). apply alpha_i_gamma. assumption.
    - intros [[x Hx] | H].
      + left. exists x. unfold alphaI. rewrite alpha_i_empty; [apply isbot_ibot | assumption].
      + right. intro x. apply claim_9_interval_galois. apply H.
  Qed.

  (** ** Propagators over the interval abstraction *)

  (** The Galois connection between the concrete domain and intervals. *)
  Definition alphaA (P : PAsn) : DomI := alphaI (alphaX P).
  Definition gam (d : DomI) : PAsn := gammaX (gammaI d).

  Lemma galois_A : galois subset leI alphaA gam.
  Proof.
    exact (galois_compose claim_3_cartesian_galois claim_11_interval_domain_galois).
  Qed.

  (** Best interval propagator of a relation and of a constraint:
      best(c) = alpha_I o S×[c] o gamma_I. *)
  Definition bestR (R : PAsn) : DomI -> DomI :=
    fun d => alphaI (alphaX (SR R (gammaX (gammaI d)))).
  Definition best (c : Constraint) : DomI -> DomI :=
    fun d => alphaI (Sx c (gammaI d)).

  Lemma best_bestR c d : best c d = bestR (rel c) d.
  Proof. reflexivity. Qed.

  Definition sound (p : DomI -> DomI) (c : Constraint) : Prop :=
    sound_wrt leI alphaA gam (Sc c) p.
  Definition alpha_complete (p : DomI -> DomI) (c : Constraint) : Prop :=
    complete_wrt leI alphaA gam (Sc c) p.
  Definition is_best (p : DomI -> DomI) (c : Constraint) : Prop :=
    forall d, simI (p d) (best c d).
  Definition best_on_assignments (p : DomI -> DomI) (c : Constraint) : Prop :=
    forall d asn, (forall a, gam d a <-> (forall x, a x = asn x)) ->
    simI (p d) (best c d).

  Lemma is_best_iff p c : is_best p c <-> sound p c /\ alpha_complete p c.
  Proof.
    split.
    - intro H. split; intro d; apply (simI_leI (p d) (best c d)); apply H.
    - intros [H1 H2] d. apply simI_leI. split; [apply H2 | apply H1].
  Qed.

  Lemma bestR_le R d e :
    leI (bestR R d) e <-> forall a, gam d a -> R a -> gam e a.
  Proof.
    split.
    - intros H a Ha HR. apply (proj1 (galois_A (SR R (gam d)) e) H). split; assumption.
    - intro H. apply (proj2 (galois_A (SR R (gam d)) e)).
      intros a [Ha HR]. apply H; assumption.
  Qed.

  Lemma sound_iff p c :
    sound p c <-> forall d a, gam d a -> rel c a -> gam (p d) a.
  Proof.
    split.
    - intros H d. apply (bestR_le (rel c) d (p d)). apply H.
    - intros H d. apply (bestR_le (rel c) d (p d)). apply H.
  Qed.

  Lemma bestR_closure R : closure_operator leI (bestR R).
  Proof.
    exact (claim_4_galois_closure_operator (subset_preorder Asn) leI_preorder
             galois_A (SR_closure R)).
  Qed.

  Lemma bestR_mono R d d' : leI d d' -> leI (bestR R d) (bestR R d').
  Proof. apply bestR_closure. Qed.

  Lemma bestR_reductive R d : leI (bestR R d) d.
  Proof. apply bestR_closure. Qed.

  Lemma bestR_ext R R' d d' :
    (forall a, (gam d a /\ R a) <-> (gam d' a /\ R' a)) ->
    simI (bestR R d) (bestR R' d').
  Proof.
    intro H. apply simI_leI. split; apply bestR_le; intros a Ha HR.
    - apply (bestR_le R' d' (bestR R' d')); [apply leI_refl | |]; apply H; auto.
    - apply (bestR_le R d (bestR R d)); [apply leI_refl | |]; apply H; auto.
  Qed.

  Lemma bestR_subset R R' d :
    (forall a, gam d a -> R a -> R' a) -> leI (bestR R d) (bestR R' d).
  Proof.
    intro H. apply bestR_le. intros a Ha HR.
    apply (bestR_le R' d (bestR R' d)); [apply leI_refl | assumption | auto].
  Qed.

  (** Characterization of the best propagator: soundness and tightness. *)
  Lemma bestR_char R d d' :
    (forall a, gam d a -> R a -> gam d' a) ->
    (~ isbotI d' -> forall x,
        lower_tight (alphaX (SR R (gam d)) x) (fst (d' x))
        /\ upper_tight (alphaX (SR R (gam d)) x) (snd (d' x))) ->
    simI d' (bestR R d).
  Proof.
    intros Hs Ht. destruct (isbotI_dec d') as [Hb | Hn].
    - left. split; [assumption|]. destruct Hb as [x Hx]. exists x.
      unfold bestR, alphaI. rewrite alpha_i_empty; [apply isbot_ibot|].
      intros v [a [[Ha HR] <-]]. exact (isbot_gamma Hx (Hs a Ha HR x)).
    - right. intro x. apply hull_unique. destruct (Ht Hn x) as [H1 H2].
      split; [|split]; try assumption.
      intros v [a [[Ha HR] <-]]. exact (Hs a Ha HR x).
  Qed.

  (* -------------------------------------------------------------------- *)
  (** *** Claim 12: bounds(Z) consistency and the best propagator          *)
  (* -------------------------------------------------------------------- *)

  Definition finite_bounds (d : DomI) : Prop :=
    forall x, exists l u, d x = (Fin l, Fin u).

  (** For every variable, both bounds of the propagated domain are
      supported by a solution of the constraint lying in the propagated
      domains. *)
  Definition bounds_consistent (p : DomI -> DomI) (c : Constraint) : Prop :=
    forall d, finite_bounds d -> ~ isbotI (p d) ->
    forall x, exists al au,
      rel c al /\ gam (p d) al /\ fst (p d x) = Fin (al x)
      /\ rel c au /\ gam (p d) au /\ snd (p d x) = Fin (au x).

  Lemma ainf_attained (S : Z -> Prop) b v0 :
    S v0 -> (forall v, S v -> b <= v) -> exists v, S v /\ ainf S = Fin v.
  Proof.
    intros H0 Hb. destruct (@Z_least S b v0 H0 Hb) as [m [Hm Hmin]].
    exists m. split; [assumption|]. symmetry. apply lower_tight_ainf.
    - apply lower_tight_fin with m; [assumption | lia].
    - intros v Hv. simpl. apply Hmin; assumption.
  Qed.

  Lemma asup_attained (S : Z -> Prop) b v0 :
    S v0 -> (forall v, S v -> v <= b) -> exists v, S v /\ asup S = Fin v.
  Proof.
    intros H0 Hb.
    destruct (@Z_least (fun v => S (- v)) (- b) (- v0)) as [m [Hm Hmin]].
    - replace (- - v0) with v0 by lia. assumption.
    - intros u Hu. specialize (Hb _ Hu). lia.
    - exists (- m). split; [assumption|]. symmetry. apply upper_tight_asup.
      + apply upper_tight_fin with (- m); [assumption | lia].
      + intros v Hv. simpl. specialize (Hmin (- v)).
        replace (- - v) with v in Hmin by lia. specialize (Hmin Hv). lia.
  Qed.

  Theorem claim_12_bounds_consistency p c :
    sound p c -> reductive leI p ->
    (bounds_consistent p c <-> forall d, finite_bounds d -> simI (p d) (best c d)).
  Proof.
    intros Hsound Hred. split.
    - intros Hbc d Hfin. rewrite best_bestR. apply bestR_char.
      + apply sound_iff. assumption.
      + intros Hn x. destruct (Hbc d Hfin Hn x) as [al [au [R1 [G1 [E1 [R2 [G2 E2]]]]]]].
        assert (Hsub : forall a, gam (p d) a -> gam d a).
        { intros a Ha y. apply ile_gamma with (p d y); [|apply Ha].
          apply (leI_nonbot (Hred d) Hn). }
        split.
        * rewrite E1. apply lower_tight_fin with (al x); [|lia].
          exists al. split; [split; [apply Hsub; assumption | assumption] | reflexivity].
        * rewrite E2. apply upper_tight_fin with (au x); [|lia].
          exists au. split; [split; [apply Hsub; assumption | assumption] | reflexivity].
    - intros Hbest d Hfin Hn x.
      pose proof (simI_nonbot (Hbest d Hfin) Hn) as Heq.
      set (Sv := fun y => alphaX (SR (rel c) (gam d)) y).
      assert (Hval : forall y, p d y = alpha_i (Sv y)) by (intro y; apply Heq).
      assert (Hin : forall a, gam d a -> rel c a -> gam (p d) a).
      { intros a Ha HR y. unfold gammaI. rewrite Hval. apply alpha_i_gamma.
        exists a. split; [split; assumption | reflexivity]. }
      destruct (Hfin x) as [l [u Hlu]].
      assert (Hbnd : forall v, Sv x v -> l <= v <= u).
      { intros v [a [[Ha _] <-]]. specialize (Ha x). unfold gammaI in Ha.
        rewrite Hlu in Ha. destruct Ha as [A1 A2]. simpl in A1, A2. lia. }
      assert (Hne : exists v, Sv x v).
      { apply NNPP. intro Hno. apply Hn. exists x. rewrite Hval.
        rewrite alpha_i_empty; [apply isbot_ibot|].
        intros v Hv. apply Hno. exists v; assumption. }
      destruct Hne as [v0 Hv0].
      destruct (@ainf_attained (Sv x) l v0 Hv0) as [vl [[al [[Al Rl] El]] Il]].
      { intros v Hv. apply Hbnd; assumption. }
      destruct (@asup_attained (Sv x) u v0 Hv0) as [vu [[au [[Au Ru] Eu]] Iu]].
      { intros v Hv. apply Hbnd; assumption. }
      exists al, au.
      assert (F1 : fst (p d x) = Fin (al x)).
      { rewrite Hval. unfold alpha_i. cbn [fst snd]. rewrite Il, El. reflexivity. }
      assert (F2 : snd (p d x) = Fin (au x)).
      { rewrite Hval. unfold alpha_i. cbn [fst snd]. rewrite Iu, Eu. reflexivity. }
      split; [exact Rl|]. split; [apply Hin; assumption|]. split; [exact F1|].
      split; [exact Ru|]. split; [apply Hin; assumption | exact F2].
  Qed.

  (* ==================================================================== *)
  (** ** Semantic toolbox for interval propagators                         *)
  (* ==================================================================== *)

  (** Case analysis on all the equality tests between variables. *)
  Ltac xdec :=
    repeat match goal with
      | |- context [X_eq_dec ?a ?b] =>
          destruct (X_eq_dec a b); try solve [exfalso; congruence]
      end.

  Lemma gam_nonbot d a : gam d a -> ~ isbotI d.
  Proof. intros Ha [x Hx]. exact (isbot_gamma Hx (Ha x)). Qed.

  Lemma leI_gam d e a : leI d e -> gam d a -> gam e a.
  Proof.
    intros H Ha x. apply ile_gamma with (d x); [|apply Ha].
    apply (leI_nonbot H (@gam_nonbot d a Ha)).
  Qed.

  Definition pickA (d : DomI) : Asn := fun x => pick (d x).

  Lemma pickA_gam d : ~ isbotI d -> gam d (pickA d).
  Proof.
    intros Hn x. apply nonbot_pick. intro Hb. apply Hn. exists x; assumption.
  Qed.

  Definition updA (a : Asn) (x : X) (v : Z) : Asn :=
    fun w => if X_eq_dec w x then v else a w.

  Lemma updA_eq a x v : updA a x v x = v.
  Proof. unfold updA. destruct (X_eq_dec x x); congruence. Qed.

  Lemma gam_updA d a x v : gam d a -> gamma_i (d x) v -> gam d (updA a x v).
  Proof.
    intros Ha Hv w. unfold gammaI, updA.
    destruct (X_eq_dec w x) as [-> | N]; [exact Hv | apply Ha].
  Qed.

  (** The order of the interval domain is the inclusion of concretizations. *)
  Lemma gam_leI d e : (forall a, gam d a -> gam e a) -> leI d e.
  Proof.
    intro H. destruct (isbotI_dec d) as [Hb | Hn]; [left; assumption|].
    right. intro x.
    assert (Hx : ~ isbot (d x)) by (intro Hb; apply Hn; exists x; assumption).
    rewrite <- (@alpha_gamma (d x) Hx). apply claim_9_interval_galois.
    intros v Hv.
    pose proof (H _ (@gam_updA d (pickA d) x v (@pickA_gam d Hn) Hv) x) as K.
    unfold gammaI in K. rewrite updA_eq in K. exact K.
  Qed.

  Lemma gam_ext d a a' : (forall w, a w = a' w) -> gam d a -> gam d a'.
  Proof. intros E H w. unfold gammaI. rewrite <- E. apply H. Qed.

  Lemma yoneda A B : (forall e, leI A e <-> leI B e) -> simI A B.
  Proof.
    intro H. apply simI_leI.
    split; [apply (proj2 (H B)) | apply (proj1 (H A))]; apply leI_refl.
  Qed.

  (** Ternary relations over three variables. *)
  Definition rel3 (R3 : Z -> Z -> Z -> Prop) (x y z : X) : PAsn :=
    fun a => R3 (a x) (a y) (a z).

  Lemma rel_rel3 c a :
    rel c a <-> rel3 (relZ (c_op c)) (c_x c) (c_y c) (c_z c) a.
  Proof. apply relR_relZ. Qed.

  (** [bestfor R p]: [p] is the best interval propagator of the relation [R]. *)
  Definition bestfor (R : PAsn) (p : DomI -> DomI) : Prop :=
    forall d, simI (p d) (bestR R d).

  Lemma is_best_bestfor p c : is_best p c <-> bestfor (rel c) p.
  Proof. split; intro H; exact H. Qed.

  Lemma bestfor_ext R R' p : (forall a, R a <-> R' a) -> bestfor R p -> bestfor R' p.
  Proof.
    intros E H d. eapply simI_trans; [apply H|]. apply bestR_ext.
    intro a. pose proof (E a). tauto.
  Qed.

  Lemma bestfor_mono R p : bestfor R p -> monotone leI p.
  Proof.
    intros H d d' Hd.
    pose proof (proj1 (simI_leI _ _) (H d)) as [A _].
    pose proof (proj1 (simI_leI _ _) (H d')) as [_ B].
    eapply leI_trans; [exact A|]. eapply leI_trans; [|exact B].
    apply bestR_mono; assumption.
  Qed.

  Lemma bestfor_reductive R p : bestfor R p -> reductive leI p.
  Proof.
    intros H d. pose proof (proj1 (simI_leI _ _) (H d)) as [A _].
    eapply leI_trans; [exact A | apply bestR_reductive].
  Qed.

  Definition psound (R : PAsn) (p : DomI -> DomI) : Prop :=
    forall d a, gam d a -> R a -> gam (p d) a.

  Lemma bestfor_psound R p : bestfor R p -> psound R p.
  Proof.
    intros H d a Ha HR. pose proof (proj1 (simI_leI _ _) (H d)) as [_ B].
    apply (@leI_gam (bestR R d) (p d) a B).
    apply (proj1 (bestR_le R d (bestR R d))); [apply leI_refl | assumption | assumption].
  Qed.

  Lemma bestfor_le R p d e :
    bestfor R p -> (forall a, gam d a -> R a -> gam e a) -> leI (p d) e.
  Proof.
    intros H K. pose proof (proj1 (simI_leI _ _) (H d)) as [A _].
    eapply leI_trans; [exact A|]. apply bestR_le; assumption.
  Qed.

  (** Characterization of the best propagator of a ternary relation: the
      three touched variables carry the hulls of the three projections of
      the solutions. *)
  Lemma best3_char (R3 : Z -> Z -> Z -> Prop) x y z d d' :
    x <> y -> x <> z -> y <> z ->
    (forall w, w <> x -> w <> y -> w <> z -> d' w = d w) ->
    (forall u v w, sol3 R3 (d x) (d y) (d z) u v w ->
       gamma_i (d' x) u /\ gamma_i (d' y) v /\ gamma_i (d' z) w) ->
    (~ isbot (d' x) -> ~ isbot (d' y) -> ~ isbot (d' z) ->
       hull (fun u => exists v w, sol3 R3 (d x) (d y) (d z) u v w) (d' x)
       /\ hull (fun v => exists u w, sol3 R3 (d x) (d y) (d z) u v w) (d' y)
       /\ hull (fun w => exists u v, sol3 R3 (d x) (d y) (d z) u v w) (d' z)) ->
    simI d' (bestR (rel3 R3 x y z) d).
  Proof.
    intros Hxy Hxz Hyz Hoff Hs Ht.
    apply bestR_char.
    - intros a Ha HR w.
      destruct (Hs (a x) (a y) (a z)) as [S1 [S2 S3]].
      { split; [exact (Ha x) | split; [exact (Ha y) | split; [exact (Ha z) | exact HR]]]. }
      destruct (X_eq_dec w x) as [-> | Nx]; [exact S1|].
      destruct (X_eq_dec w y) as [-> | Ny]; [exact S2|].
      destruct (X_eq_dec w z) as [-> | Nz]; [exact S3|].
      unfold gammaI. rewrite (Hoff w Nx Ny Nz). apply Ha.
    - intros Hn w.
      assert (Hnb : forall t, ~ isbot (d' t)).
      { intros t Hb. apply Hn. exists t. exact Hb. }
      destruct (Ht (Hnb x) (Hnb y) (Hnb z)) as [Hx [Hy Hz]].
      destruct (hull_inhabited Hx (Hnb x)) as [u0 [v0 [w0 S0]]].
      assert (Hd : forall t, t <> x -> t <> y -> t <> z -> ~ isbot (d t)).
      { intros t N1 N2 N3. rewrite <- (Hoff t N1 N2 N3). apply Hnb. }
      pose (mk := fun (u v w1 : Z) (t : X) (val : Z) (s : X) =>
             if X_eq_dec s x then u else if X_eq_dec s y then v
             else if X_eq_dec s z then w1 else if X_eq_dec s t then val
             else pick (d s)).
      assert (Hmk : forall u v w1 t val, sol3 R3 (d x) (d y) (d z) u v w1 ->
                 (t = x \/ t = y \/ t = z \/ gamma_i (d t) val) ->
                 SR (rel3 R3 x y z) (gam d) (mk u v w1 t val)).
      { intros u v w1 t val [G1 [G2 [G3 HR]]] Ht'. split.
        - intro s. unfold gammaI, mk.
          destruct (X_eq_dec s x) as [-> | Nx]; [exact G1|].
          destruct (X_eq_dec s y) as [-> | Ny]; [exact G2|].
          destruct (X_eq_dec s z) as [-> | Nz]; [exact G3|].
          destruct (X_eq_dec s t) as [-> | Nt].
          + destruct Ht' as [E | [E | [E | G]]];
              [congruence | congruence | congruence | exact G].
          + apply nonbot_pick. apply Hd; assumption.
        - unfold rel3, mk. xdec. exact HR. }
      assert (HsubX : subset (fun u => exists v w1, sol3 R3 (d x) (d y) (d z) u v w1)
                             (alphaX (SR (rel3 R3 x y z) (gam d)) x)).
      { intros u [v [w1 S]]. exists (mk u v w1 x 0). split.
        - apply Hmk; [exact S | left; reflexivity].
        - unfold mk. xdec. reflexivity. }
      assert (HsubY : subset (fun v => exists u w1, sol3 R3 (d x) (d y) (d z) u v w1)
                             (alphaX (SR (rel3 R3 x y z) (gam d)) y)).
      { intros v [u [w1 S]]. exists (mk u v w1 x 0). split.
        - apply Hmk; [exact S | left; reflexivity].
        - unfold mk. xdec. reflexivity. }
      assert (HsubZ : subset (fun w1 => exists u v, sol3 R3 (d x) (d y) (d z) u v w1)
                             (alphaX (SR (rel3 R3 x y z) (gam d)) z)).
      { intros w1 [u [v S]]. exists (mk u v w1 x 0). split.
        - apply Hmk; [exact S | left; reflexivity].
        - unfold mk. xdec. reflexivity. }
      destruct (X_eq_dec w x) as [-> | Nx].
      { destruct Hx as [_ [L U]]. split.
        - eapply lower_tight_subset; [exact HsubX | exact L].
        - eapply upper_tight_subset; [exact HsubX | exact U]. }
      destruct (X_eq_dec w y) as [-> | Ny].
      { destruct Hy as [_ [L U]]. split.
        - eapply lower_tight_subset; [exact HsubY | exact L].
        - eapply upper_tight_subset; [exact HsubY | exact U]. }
      destruct (X_eq_dec w z) as [-> | Nz].
      { destruct Hz as [_ [L U]]. split.
        - eapply lower_tight_subset; [exact HsubZ | exact L].
        - eapply upper_tight_subset; [exact HsubZ | exact U]. }
      rewrite (Hoff w Nx Ny Nz).
      destruct (hull_gamma (Hd w Nx Ny Nz)) as [_ [L U]].
      assert (Hsub : subset (gamma_i (d w)) (alphaX (SR (rel3 R3 x y z) (gam d)) w)).
      { intros val G. exists (mk u0 v0 w0 w val). split.
        - apply Hmk; [exact S0 | right; right; right; exact G].
        - unfold mk. xdec. reflexivity. }
      split.
      + eapply lower_tight_subset; [exact Hsub | exact L].
      + eapply upper_tight_subset; [exact Hsub | exact U].
  Qed.

  (* ==================================================================== *)
  (** ** The statement "d(x) <- E" of Figure 1                             *)
  (* ==================================================================== *)

  (** [upd d x i] is d[x |-> i]. *)
  Definition upd (d : DomI) (x : X) (i : Itv) : DomI :=
    fun w => if X_eq_dec w x then i else d w.

  Lemma upd_eq d x i : upd d x i x = i.
  Proof. unfold upd. destruct (X_eq_dec x x); congruence. Qed.

  Lemma upd_neq d x i w : w <> x -> upd d x i w = d w.
  Proof. intro H. unfold upd. destruct (X_eq_dec w x); congruence. Qed.

  (** [narrow x E d] is d[x |-> d(x) /\ E(d)]. *)
  Definition narrow (x : X) (E : DomI -> Itv) (d : DomI) : DomI :=
    upd d x (imeet (d x) (E d)).

  (** "d(x) <- E; k": narrow d(x), return immediately if it becomes empty,
      and continue with [k] otherwise. *)
  Definition assign (x : X) (E : DomI -> Itv) (k : DomI -> DomI) (d : DomI) : DomI :=
    let d' := narrow x E d in if isbotb (d' x) then d' else k d'.

  Lemma narrow_ile x E d w : ile (narrow x E d w) (d w).
  Proof.
    unfold narrow, upd.
    destruct (X_eq_dec w x) as [-> | H]; [apply imeet_ile_l | apply ile_refl].
  Qed.

  Lemma narrow_reductive x E : reductive leI (narrow x E).
  Proof. intro d. right. intro w. right. apply narrow_ile. Qed.

  Lemma gam_narrow x E d a :
    gam (narrow x E d) a <-> gam d a /\ gamma_i (E d) (a x).
  Proof.
    split.
    - intro H. split.
      + intro w. apply ile_gamma with (narrow x E d w); [apply narrow_ile | apply H].
      + specialize (H x). unfold gammaI, narrow in H. rewrite upd_eq in H.
        apply gamma_imeet in H. apply H.
    - intros [H1 H2] w. unfold gammaI, narrow, upd.
      destruct (X_eq_dec w x) as [-> | Hw]; [|apply H1].
      apply gamma_imeet. split; [apply H1 | assumption].
  Qed.

  (** [E] is a sound expression for variable [x] and relation [R]. *)
  Definition Esound (R : PAsn) (x : X) (E : DomI -> Itv) : Prop :=
    forall d a, gam d a -> R a -> gamma_i (E d) (a x).

  (** [E] is a monotone expression (on non-empty domains). *)
  Definition Emono (E : DomI -> Itv) : Prop :=
    forall d d', ~ isbotI d -> (forall w, ile (d w) (d' w)) -> ble (E d) (E d').

  Lemma narrow_mono x E : Emono E -> monotone leI (narrow x E).
  Proof.
    intros HE d d' H. destruct (isbotI_dec d) as [Hb | Hn].
    - left. apply (isbotI_down (narrow_reductive x E d) Hb).
    - pose proof (leI_nonbot H Hn) as Hi.
      destruct (HE d d' Hn Hi) as [Hb | Hi2].
      + left. exists x. unfold narrow. rewrite upd_eq.
        eapply isbot_down; [apply imeet_ile_r | exact Hb].
      + right. intro w. right. unfold narrow, upd.
        destruct (X_eq_dec w x) as [-> | Hw]; [|apply Hi].
        apply imeet_glb.
        * eapply ile_trans; [apply imeet_ile_l | apply Hi].
        * eapply ile_trans; [apply imeet_ile_r | exact Hi2].
  Qed.

  Lemma assign_reductive x E k : reductive leI k -> reductive leI (assign x E k).
  Proof.
    intros Hk d. unfold assign. cbv zeta.
    destruct (isbotb (narrow x E d x)).
    - apply narrow_reductive.
    - eapply leI_trans; [apply Hk | apply narrow_reductive].
  Qed.

  Lemma assign_psound R x E k :
    Esound R x E -> psound R k -> psound R (assign x E k).
  Proof.
    intros HE Hk d a Ha HR. unfold assign. cbv zeta.
    assert (G : gam (narrow x E d) a).
    { apply (proj2 (gam_narrow x E d a)). split; [assumption | apply HE; assumption]. }
    destruct (isbotb (narrow x E d x)); [assumption | apply Hk; assumption].
  Qed.

  Lemma assign_mono x E k :
    Emono E -> monotone leI k -> reductive leI k -> monotone leI (assign x E k).
  Proof.
    intros HE Hm Hr d d' H.
    pose proof (@narrow_mono x E HE d d' H) as Hn.
    unfold assign. cbv zeta.
    destruct (isbotb (narrow x E d x)) eqn:Eb.
    - left. exists x. apply isbotb_spec. assumption.
    - destruct (isbotb (narrow x E d' x)) eqn:Eb'.
      + eapply leI_trans; [apply Hr | exact Hn].
      + apply Hm. exact Hn.
  Qed.

  (** Up to the equivalence of empty domains, early returns can be ignored. *)
  Lemma assign_narrow x E k d :
    reductive leI k -> simI (assign x E k d) (k (narrow x E d)).
  Proof.
    intro Hk. unfold assign. cbv zeta. destruct (isbotb (narrow x E d x)) eqn:Eb.
    - apply isbotb_spec in Eb. left. split; [exists x; assumption|].
      apply (isbotI_down (Hk (narrow x E d))). exists x; assumption.
    - apply simI_refl.
  Qed.

  Lemma chain3_narrow v1 E1 v2 E2 v3 E3 d :
    simI (assign v1 E1 (assign v2 E2 (assign v3 E3 (fun d => d))) d)
         (narrow v3 E3 (narrow v2 E2 (narrow v1 E1 d))).
  Proof.
    assert (R0 : reductive leI (fun d : DomI => d)) by (intro e; apply leI_refl).
    pose proof (@assign_reductive v3 E3 _ R0) as R3.
    pose proof (@assign_reductive v2 E2 _ R3) as R2.
    eapply simI_trans; [exact (@assign_narrow v1 E1 _ d R2)|].
    eapply simI_trans; [exact (@assign_narrow v2 E2 _ (narrow v1 E1 d) R3)|].
    exact (@assign_narrow v3 E3 _ (narrow v2 E2 (narrow v1 E1 d)) R0).
  Qed.

  Lemma assign_bot x E k d : isbot (narrow x E d x) -> isbotI (assign x E k d).
  Proof.
    intro B. unfold assign. cbv zeta. rewrite (proj2 (isbotb_spec _) B).
    exists x. exact B.
  Qed.

  Lemma assign_le x E k k' d :
    (forall e, leI (k e) (k' e)) -> leI (assign x E k d) (assign x E k' d).
  Proof.
    intro H. unfold assign. cbv zeta.
    destruct (isbotb (narrow x E d x)); [apply leI_refl | apply H].
  Qed.

  Lemma assign_le_k x E k d : leI (assign x E k d) (k (narrow x E d)).
  Proof.
    unfold assign. cbv zeta.
    destruct (isbotb (narrow x E d x)) eqn:Eb; [|apply leI_refl].
    left. exists x. apply isbotb_spec. exact Eb.
  Qed.

  (* ==================================================================== *)
  (** ** Figure 1-III: addition and subtraction propagators                *)
  (* ==================================================================== *)

  Definition prop_add (x y z : X) : DomI -> DomI :=
    assign x (fun d => iadd (d y) (d z))
   (assign y (fun d => isub (d x) (d z))
   (assign z (fun d => isub (d x) (d y)) (fun d => d))).

  (** I[x = y - z] is defined as I[y = x + z]. *)
  Definition prop_sub (x y z : X) : DomI -> DomI := prop_add y x z.

  Lemma prop_add_best x y z : x <> y -> x <> z -> y <> z ->
    is_best (prop_add x y z) (mkC Add x y z).
  Proof.
    intros Hxy Hxz Hyz.
    apply (proj2 (is_best_bestfor _ _)).
    apply (@bestfor_ext (rel3 (relZ Add) x y z) (rel (mkC Add x y z)) (prop_add x y z)).
    { intro a. symmetry. exact (rel_rel3 (mkC Add x y z) a). }
    intro d. unfold prop_add.
    eapply simI_trans; [apply chain3_narrow|].
    set (d3 := narrow z _ (narrow y _ (narrow x _ d))).
    assert (Ex : d3 x = imeet (d x) (iadd (d y) (d z))).
    { unfold d3, narrow, upd. cbv beta. xdec. reflexivity. }
    assert (Ey : d3 y = imeet (d y) (isub (imeet (d x) (iadd (d y) (d z))) (d z))).
    { unfold d3, narrow, upd. cbv beta. xdec. reflexivity. }
    assert (Ez : d3 z = imeet (d z) (isub (imeet (d x) (iadd (d y) (d z)))
                   (imeet (d y) (isub (imeet (d x) (iadd (d y) (d z))) (d z))))).
    { unfold d3, narrow, upd. cbv beta. xdec. reflexivity. }
    destruct (add_steps (d x) (d y) (d z)) as [S H].
    apply (@best3_char (relZ Add) x y z d d3 Hxy Hxz Hyz).
    - intros w N1 N2 N3. unfold d3, narrow, upd. cbv beta. xdec. reflexivity.
    - rewrite Ex, Ey, Ez. exact S.
    - rewrite Ex, Ey, Ez. exact H.
  Qed.

  (* -------------------------------------------------------------------- *)
  (** *** Claim 14: the addition and subtraction propagators are the best  *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_14_add_sub_best x y z : x <> y -> x <> z -> y <> z ->
    is_best (prop_add x y z) (mkC Add x y z)
    /\ is_best (prop_sub x y z) (mkC Sub x y z).
  Proof.
    intros Hxy Hxz Hyz. split; [apply prop_add_best; assumption|].
    apply (proj2 (is_best_bestfor _ _)). unfold prop_sub.
    apply (@bestfor_ext (rel (mkC Add y x z)) (rel (mkC Sub x y z)) (prop_add y x z)).
    - intro a. unfold rel. cbn [c_op c_x c_y c_z]. simpl. lia.
    - apply (proj1 (is_best_bestfor _ _)). apply prop_add_best; auto.
  Qed.

  (* ==================================================================== *)
  (** ** Figure 1-IV: floor division with a positive divisor               *)
  (* ==================================================================== *)

  Definition prop_fdivp (x y z : X) : DomI -> DomI :=
    assign z (fun d => fden (d x) (d y))
   (assign y (fun d => fnum (d x) (d z))
   (assign x (fun d => fdivp (d y) (d z)) (fun d => d))).

  (* -------------------------------------------------------------------- *)
  (** *** Claim 15 (Theorem 1): I[x = fdiv+(y, z)] is the best propagator  *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_15_fdivp_best x y z : x <> y -> x <> z -> y <> z ->
    is_best (prop_fdivp x y z) (mkC FDivPos x y z).
  Proof.
    intros Hxy Hxz Hyz.
    apply (proj2 (is_best_bestfor _ _)).
    apply (@bestfor_ext (rel3 (relZ FDivPos) x y z) (rel (mkC FDivPos x y z))
             (prop_fdivp x y z)).
    { intro a. symmetry. exact (rel_rel3 (mkC FDivPos x y z) a). }
    intro d. unfold prop_fdivp.
    eapply simI_trans; [apply chain3_narrow|].
    set (d3 := narrow x _ (narrow y _ (narrow z _ d))).
    assert (Ez : d3 z = imeet (d z) (fden (d x) (d y))).
    { unfold d3, narrow, upd. cbv beta. xdec. reflexivity. }
    assert (Ey : d3 y = imeet (d y) (fnum (d x) (imeet (d z) (fden (d x) (d y))))).
    { unfold d3, narrow, upd. cbv beta. xdec. reflexivity. }
    assert (Ex : d3 x = imeet (d x)
                   (fdivp (imeet (d y) (fnum (d x) (imeet (d z) (fden (d x) (d y)))))
                          (imeet (d z) (fden (d x) (d y))))).
    { unfold d3, narrow, upd. cbv beta. xdec. reflexivity. }
    destruct (fdivp_steps (d x) (d y) (d z)) as [S H].
    apply (@best3_char (relZ FDivPos) x y z d d3 Hxy Hxz Hyz).
    - intros w N1 N2 N3. unfold d3, narrow, upd. cbv beta. xdec. reflexivity.
    - rewrite Ex, Ey, Ez. exact S.
    - rewrite Ex, Ey, Ez. exact H.
  Qed.

  (* ==================================================================== *)
  (** ** Figure 1-V: integer division propagators                          *)
  (* ==================================================================== *)

  (** zneg_{uv}(d) = d[u |-> neg(d(u)), v |-> neg(d(v))]. *)
  Definition znegd (u v : X) (d : DomI) : DomI :=
    upd (upd d u (ineg (d u))) v (ineg (d v)).
  (** pos_x(d) = d[x |-> d(x) /\ [0, oo]] and neg_x(d) = d[x |-> d(x) /\ [-oo, 0]]. *)
  Definition posd (x : X) (d : DomI) : DomI := upd d x (imeet (d x) (Fin 0, PInf)).
  Definition negd (x : X) (d : DomI) : DomI := upd d x (imeet (d x) (NInf, Fin 0)).

  (** Pointwise join of propagators, and conjugation by zneg. *)
  Definition pjoin (p q : DomI -> DomI) : DomI -> DomI := fun d => joinI (p d) (q d).
  Definition conj (u v : X) (p : DomI -> DomI) : DomI -> DomI :=
    fun d => znegd u v (p (znegd u v d)).

  Definition prop_fdiv (x y z : X) : DomI -> DomI :=
    pjoin (prop_fdivp x y z) (conj y z (prop_fdivp x y z)).
  Definition prop_cdiv (x y z : X) : DomI -> DomI :=
    pjoin (conj x y (prop_fdivp x y z)) (conj x z (prop_fdivp x y z)).
  Definition prop_ediv (x y z : X) : DomI -> DomI :=
    pjoin (prop_fdivp x y z) (conj x z (prop_fdivp x y z)).
  Definition prop_tdiv (x y z : X) : DomI -> DomI :=
    pjoin (pjoin (pjoin
      (fun d => prop_fdivp x y z (posd y d))
      (fun d => conj x z (prop_fdivp x y z) (posd y d)))
      (fun d => conj x y (prop_fdivp x y z) (negd y d)))
      (fun d => conj y z (prop_fdivp x y z) (negd y d)).

  (** *** Join of best propagators (uses the join of [I], cf. Theorem 2) *)

  Lemma joinI_le d d' e : leI (joinI d d') e <-> leI d e /\ leI d' e.
  Proof.
    destruct (joinI_lub d d') as [U L]. split.
    - intro H. split; (eapply leI_trans; [|exact H]); apply U; [left | right]; reflexivity.
    - intros [H1 H2]. apply L. intros c [-> | ->]; assumption.
  Qed.

  Lemma bestfor_join R1 R2 p1 p2 :
    bestfor R1 p1 -> bestfor R2 p2 ->
    bestfor (fun a => R1 a \/ R2 a) (pjoin p1 p2).
  Proof.
    intros H1 H2 d. apply yoneda. intro e. unfold pjoin.
    pose proof (proj1 (simI_leI _ _) (H1 d)) as [A1 B1].
    pose proof (proj1 (simI_leI _ _) (H2 d)) as [A2 B2].
    split.
    - intro H. apply (proj1 (joinI_le _ _ _)) in H. destruct H as [K1 K2].
      apply bestR_le. intros a Ha [HR | HR].
      + apply (proj1 (bestR_le R1 d e)); [eapply leI_trans; eauto | assumption | assumption].
      + apply (proj1 (bestR_le R2 d e)); [eapply leI_trans; eauto | assumption | assumption].
    - intro H. pose proof (proj1 (bestR_le _ d e) H) as K.
      apply (proj2 (joinI_le _ _ _)). split.
      + eapply leI_trans; [exact A1|]. apply bestR_le. intros a Ha HR. apply K; auto.
      + eapply leI_trans; [exact A2|]. apply bestR_le. intros a Ha HR. apply K; auto.
  Qed.

  (** *** Conjugation by a negation of two variables *)

  Definition sigma (u v : X) (a : Asn) : Asn :=
    fun w => if X_eq_dec w u then - a w else if X_eq_dec w v then - a w else a w.

  Lemma znegd_at u v d w :
    znegd u v d w =
    if X_eq_dec w u then ineg (d w) else if X_eq_dec w v then ineg (d w) else d w.
  Proof.
    unfold znegd, upd.
    destruct (X_eq_dec w v) as [E1 | N1]; destruct (X_eq_dec w u) as [E2 | N2];
      try reflexivity; subst; reflexivity.
  Qed.

  Lemma gam_znegd u v d a : gam (znegd u v d) a <-> gam d (sigma u v a).
  Proof.
    split; intros H w; specialize (H w); unfold gammaI in *.
    - rewrite znegd_at in H. unfold sigma.
      destruct (X_eq_dec w u); [|destruct (X_eq_dec w v)];
        first [assumption | apply (proj1 (gamma_ineg _ _)); assumption].
    - rewrite znegd_at. unfold sigma in H.
      destruct (X_eq_dec w u); [|destruct (X_eq_dec w v)];
        first [assumption | apply (proj2 (gamma_ineg _ _)); assumption].
  Qed.

  Lemma sigma_invol u v a w : sigma u v (sigma u v a) w = a w.
  Proof.
    unfold sigma. destruct (X_eq_dec w u); [lia|]. destruct (X_eq_dec w v); lia.
  Qed.

  Lemma znegd_adj u v A e : leI (znegd u v A) e <-> leI A (znegd u v e).
  Proof.
    split; intro H; apply gam_leI; intros a Ha.
    - apply (proj2 (gam_znegd u v e a)).
      apply (@leI_gam (znegd u v A) e (sigma u v a) H).
      apply (proj2 (gam_znegd u v A (sigma u v a))).
      apply gam_ext with a; [intro w; symmetry; apply sigma_invol | assumption].
    - apply (proj1 (gam_znegd u v A a)) in Ha.
      apply (@leI_gam A (znegd u v e) (sigma u v a) H) in Ha.
      apply (proj1 (gam_znegd u v e (sigma u v a))) in Ha.
      apply gam_ext with (sigma u v (sigma u v a)); [intro w; apply sigma_invol | assumption].
  Qed.

  Lemma bestfor_conj R u v p :
    (forall a a', (forall w, a w = a' w) -> R a -> R a') ->
    bestfor R p -> bestfor (fun a => R (sigma u v a)) (conj u v p).
  Proof.
    intros Hext Hp d. apply yoneda. intro e. unfold conj.
    pose proof (proj1 (simI_leI _ _) (Hp (znegd u v d))) as [A B].
    split.
    - intro H. apply (proj1 (znegd_adj u v _ e)) in H.
      assert (K : leI (bestR R (znegd u v d)) (znegd u v e)) by (eapply leI_trans; eauto).
      apply bestR_le. intros b Hb HR.
      pose proof (proj1 (bestR_le R (znegd u v d) (znegd u v e)) K (sigma u v b)) as K'.
      apply gam_ext with (sigma u v (sigma u v b)); [intro w; apply sigma_invol|].
      apply (proj1 (gam_znegd u v e (sigma u v b))). apply K'; [|exact HR].
      apply (proj2 (gam_znegd u v d (sigma u v b))).
      apply gam_ext with b; [intro w; symmetry; apply sigma_invol | assumption].
    - intro H. apply (proj2 (znegd_adj u v _ e)).
      eapply leI_trans; [exact A|]. apply bestR_le. intros a Ha HR.
      apply (proj2 (gam_znegd u v e a)).
      apply (proj1 (bestR_le _ d e) H).
      + apply (proj1 (gam_znegd u v d a)). assumption.
      + apply Hext with a; [intro w; symmetry; apply sigma_invol | assumption].
  Qed.

  (** *** Restriction of the domain of a variable before propagating *)

  Lemma gam_posd y d a : gam (posd y d) a <-> gam d a /\ 0 <= a y.
  Proof.
    change (posd y d) with (narrow y (fun _ => (Fin 0, PInf)) d). split.
    - intro H. apply (proj1 (gam_narrow _ _ _ _)) in H. destruct H as [H1 [H2 _]].
      split; [assumption | exact H2].
    - intros [H1 H2]. apply (proj2 (gam_narrow _ _ _ _)).
      split; [assumption | split; [exact H2 | exact I]].
  Qed.

  Lemma gam_negd y d a : gam (negd y d) a <-> gam d a /\ a y <= 0.
  Proof.
    change (negd y d) with (narrow y (fun _ => (NInf, Fin 0)) d). split.
    - intro H. apply (proj1 (gam_narrow _ _ _ _)) in H. destruct H as [H1 [_ H2]].
      split; [assumption | exact H2].
    - intros [H1 H2]. apply (proj2 (gam_narrow _ _ _ _)).
      split; [assumption | split; [exact I | exact H2]].
  Qed.

  Lemma bestfor_pre R p (f : DomI -> DomI) (Q : PAsn) :
    (forall d a, gam (f d) a <-> gam d a /\ Q a) ->
    bestfor R p -> bestfor (fun a => R a /\ Q a) (fun d => p (f d)).
  Proof.
    intros Hf Hp d. eapply simI_trans; [apply Hp|]. apply bestR_ext.
    intro a. pose proof (Hf d a). tauto.
  Qed.

  (* -------------------------------------------------------------------- *)
  (** *** Claim 17 (Theorem 3): the division propagators are the best      *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_17_divisions_best x y z : x <> y -> x <> z -> y <> z ->
    is_best (prop_fdiv x y z) (mkC FDiv x y z)
    /\ is_best (prop_cdiv x y z) (mkC CDiv x y z)
    /\ is_best (prop_ediv x y z) (mkC EDiv x y z)
    /\ is_best (prop_tdiv x y z) (mkC TDiv x y z).
  Proof.
    intros Hxy Hxz Hyz.
    pose (Rp := rel3 (relZ FDivPos) x y z).
    assert (Hp : bestfor Rp (prop_fdivp x y z)).
    { apply (@bestfor_ext (rel (mkC FDivPos x y z)) Rp (prop_fdivp x y z)).
      - intro a. exact (rel_rel3 (mkC FDivPos x y z) a).
      - apply (proj1 (is_best_bestfor _ _)). apply claim_15_fdivp_best; assumption. }
    assert (Hext : forall a a', (forall w, a w = a' w) -> Rp a -> Rp a').
    { intros a a' E H. unfold Rp, rel3 in *. rewrite <- !E. exact H. }
    assert (Hc : forall u v,
               bestfor (fun a => Rp (sigma u v a)) (conj u v (prop_fdivp x y z))).
    { intros u v. apply bestfor_conj; [exact Hext | exact Hp]. }
    split; [|split; [|split]]; apply (proj2 (is_best_bestfor _ _)).
    - eapply bestfor_ext;
        [|unfold prop_fdiv; apply bestfor_join; [exact Hp | exact (Hc y z)]].
      intro a. cbv beta. unfold Rp, rel3, sigma, rel. cbn [c_op c_x c_y c_z].
      xdec. cbv beta iota.
      pose proof (relR_relZ FDiv (a x) (a y) (a z)) as H1.
      pose proof (relZ_fdiv_split (a x) (a y) (a z)) as H2. tauto.
    - eapply bestfor_ext;
        [|unfold prop_cdiv; apply bestfor_join; [exact (Hc x y) | exact (Hc x z)]].
      intro a. cbv beta. unfold Rp, rel3, sigma, rel. cbn [c_op c_x c_y c_z].
      xdec. cbv beta iota.
      pose proof (relR_relZ CDiv (a x) (a y) (a z)) as H1.
      pose proof (relZ_cdiv_split (a x) (a y) (a z)) as H2. tauto.
    - eapply bestfor_ext;
        [|unfold prop_ediv; apply bestfor_join; [exact Hp | exact (Hc x z)]].
      intro a. cbv beta. unfold Rp, rel3, sigma, rel. cbn [c_op c_x c_y c_z].
      xdec. cbv beta iota.
      pose proof (relR_relZ EDiv (a x) (a y) (a z)) as H1.
      pose proof (relZ_ediv_split (a x) (a y) (a z)) as H2. tauto.
    - eapply bestfor_ext;
        [|unfold prop_tdiv; apply bestfor_join;
          [apply bestfor_join; [apply bestfor_join|]|]].
      2: { exact (@bestfor_pre Rp (prop_fdivp x y z) (posd y) (fun a => 0 <= a y)
                    (gam_posd y) Hp). }
      2: { exact (@bestfor_pre _ (conj x z (prop_fdivp x y z)) (posd y)
                    (fun a => 0 <= a y) (gam_posd y) (Hc x z)). }
      2: { exact (@bestfor_pre _ (conj x y (prop_fdivp x y z)) (negd y)
                    (fun a => a y <= 0) (gam_negd y) (Hc x y)). }
      2: { exact (@bestfor_pre _ (conj y z (prop_fdivp x y z)) (negd y)
                    (fun a => a y <= 0) (gam_negd y) (Hc y z)). }
      intro a. cbv beta. unfold Rp, rel3, sigma, rel. cbn [c_op c_x c_y c_z].
      xdec. cbv beta iota.
      pose proof (relR_relZ TDiv (a x) (a y) (a z)) as H1.
      pose proof (relZ_tdiv_split (a x) (a y) (a z)) as H2. tauto.
  Qed.

  (* -------------------------------------------------------------------- *)
  (** *** Claim 18: for z <> 0, x = y * z iff y = cdiv(x, z) and
          y = fdiv(x, z)                                                   *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_18_mul_as_divisions x y z (a : Asn) : a z <> 0 ->
    (rel (mkC Mul x y z) a
     <-> rel (mkC CDiv y x z) a /\ rel (mkC FDiv y x z) a).
  Proof.
    intro Hz.
    pose proof (relR_relZ CDiv (a y) (a x) (a z)) as H1.
    pose proof (relR_relZ FDiv (a y) (a x) (a z)) as H2.
    pose proof (@mul_iff_divs (a x) (a y) (a z) Hz) as H3.
    unfold rel. cbn [c_op c_x c_y c_z].
    change (relR Mul (a x) (a y) (a z)) with (a x = a y * a z). tauto.
  Qed.

  (* ==================================================================== *)
  (** ** Figure 1-VI and Figure 2: multiplication propagators              *)
  (* ==================================================================== *)

  (** *** Best on assignments, from soundness and reductivity *)

  Lemma singleton_gam d asn :
    (forall a, gam d a <-> (forall x, a x = asn x)) ->
    forall x v, gamma_i (d x) v -> v = asn x.
  Proof.
    intros H x v Hv.
    assert (G : gam d asn) by (apply (proj2 (H asn)); intro; reflexivity).
    pose proof (proj1 (H (updA asn x v)) (@gam_updA d asn x v G Hv) x) as K.
    rewrite updA_eq in K. exact K.
  Qed.

  Lemma boa_char p c :
    sound p c -> reductive leI p ->
    (forall d asn, (forall a, gam d a <-> (forall x, a x = asn x)) ->
       ~ rel c asn -> isbotI (p d)) ->
    best_on_assignments p c.
  Proof.
    intros Hs Hr Hb d asn Hd.
    assert (Hasn : gam d asn) by (apply (proj2 (Hd asn)); intro; reflexivity).
    destruct (classic (rel c asn)) as [HR | HR].
    - apply simI_leI. split; [|apply Hs].
      eapply leI_trans; [apply Hr|].
      apply gam_leI. intros a Ha.
      pose proof (proj1 (Hd a) Ha) as E.
      apply gam_ext with asn; [intro w; symmetry; apply E|].
      apply (proj1 (bestR_le (rel c) d (best c d)));
        [apply leI_refl | assumption | assumption].
    - pose proof (Hb d asn Hd HR) as B. left. split; [exact B|].
      destruct B as [x _]. exists x.
      unfold best, Sx, alphaI. rewrite alpha_i_empty; [apply isbot_ibot|].
      intros v [a [[Ha HRa] _]]. apply HR.
      pose proof (proj1 (Hd a) Ha) as E.
      unfold rel in *. rewrite <- !E. exact HRa.
  Qed.

  (** *** The expressions used by the multiplication propagators *)

  Lemma Esound_mul x y z :
    Esound (rel (mkC Mul x y z)) x (fun d => imul (d y) (d z)).
  Proof.
    intros d a Ha HR. cbv beta.
    assert (HR' : a x = a y * a z) by exact HR.
    rewrite HR'. apply imul_sound; [exact (Ha y) | exact (Ha z)].
  Qed.

  Lemma Emono_mul y z : Emono (fun d => imul (d y) (d z)).
  Proof.
    intros d d' Hn Hi. cbv beta. right.
    assert (Ny : ~ isbot (d y)) by (intro B; apply Hn; exists y; exact B).
    assert (Nz : ~ isbot (d z)) by (intro B; apply Hn; exists z; exact B).
    assert (Ny' : ~ isbot (d' y)).
    { intro B; apply Ny; eapply isbot_down; [apply Hi | exact B]. }
    assert (Nz' : ~ isbot (d' z)).
    { intro B; apply Nz; eapply isbot_down; [apply Hi | exact B]. }
    rewrite (@hull_unique _ _ (@imul_hull (d y) (d z) Ny Nz)).
    rewrite (@hull_unique _ _ (@imul_hull (d' y) (d' z) Ny' Nz')).
    apply alpha_i_mono. intros r [v [w [Hv [Hw E]]]]. exists v, w.
    split; [eapply ile_gamma; [apply Hi | exact Hv]|].
    split; [eapply ile_gamma; [apply Hi | exact Hw] | exact E].
  Qed.

  Lemma Esound_mulback x y z :
    Esound (rel (mkC Mul x y z)) y (fun d => mulback (d x) (d z)).
  Proof.
    intros d a Ha HR. cbv beta.
    assert (HR' : a x = a y * a z) by exact HR.
    exact (@mulback_sound (d x) (d z) (a x) (a y) (a z) (Ha x) (Ha z) HR').
  Qed.

  Lemma Esound_mulback' x y z :
    Esound (rel (mkC Mul x y z)) z (fun d => mulback (d x) (d y)).
  Proof.
    intros d a Ha HR. cbv beta.
    assert (HR' : a x = a y * a z) by exact HR.
    apply (@mulback_sound (d x) (d y) (a x) (a z) (a y) (Ha x) (Ha y)).
    rewrite HR'. ring.
  Qed.

  Lemma Emono_mulback x z : Emono (fun d => mulback (d x) (d z)).
  Proof.
    intros d d' Hn Hi. cbv beta. apply mulback_mono; try apply Hi.
    - intro B. apply Hn. exists x. exact B.
    - intro B. apply Hn. exists z. exact B.
  Qed.

  (** If d is an assignment violating x = y * z, the first statement of
      both multiplication propagators empties d(x). *)
  Lemma mul_step_bot x y z d asn :
    (forall a, gam d a <-> (forall w, a w = asn w)) ->
    ~ rel (mkC Mul x y z) asn ->
    isbot (narrow x (fun d => imul (d y) (d z)) d x).
  Proof.
    intros Hd HR. unfold narrow. rewrite upd_eq. cbv beta.
    destruct (isbot_dec (imeet (d x) (imul (d y) (d z)))) as [B | NB];
      [assumption | exfalso].
    destruct (nonbot_exists NB) as [v Hv]. apply gamma_imeet in Hv.
    destruct Hv as [V1 V2].
    pose proof (@singleton_gam d asn Hd) as Hs.
    assert (G : gam d asn) by (apply (proj2 (Hd asn)); intro; reflexivity).
    assert (Ny : ~ isbot (d y)) by (exact (@gamma_isbot (d y) (asn y) (G y))).
    assert (Nz : ~ isbot (d z)) by (exact (@gamma_isbot (d z) (asn z) (G z))).
    rewrite (@hull_unique _ _ (@imul_hull (d y) (d z) Ny Nz)) in V2.
    destruct (gamma_alpha_between V2)
      as [s1 [s2 [[v1 [w1 [P1 [Q1 E1]]]] [[v2 [w2 [P2 [Q2 E2]]]] Hb]]]].
    apply Hs in P1. apply Hs in Q1. apply Hs in P2. apply Hs in Q2. apply Hs in V1.
    subst. apply HR. change (asn x = asn y * asn z). lia.
  Qed.

  (** *** Figure 2: the propagator of Apt and Zoeteweij (2007) *)

  Definition prop_mul07 (x y z : X) : DomI -> DomI :=
    assign x (fun d => imul (d y) (d z))
   (assign y (fun d => mulback (d x) (d z))
   (assign z (fun d => mulback (d x) (d y)) (fun d => d))).

  (* -------------------------------------------------------------------- *)
  (** *** Claim 20: I2007[x = y * z] is sound, best on assignments,
          reductive and monotone                                           *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_20_apt_mul_properties x y z :
    sound (prop_mul07 x y z) (mkC Mul x y z)
    /\ best_on_assignments (prop_mul07 x y z) (mkC Mul x y z)
    /\ reductive leI (prop_mul07 x y z)
    /\ monotone leI (prop_mul07 x y z).
  Proof.
    assert (R0 : reductive leI (fun d : DomI => d)) by (intro e; apply leI_refl).
    assert (M0 : monotone leI (fun d : DomI => d)) by (intros d d' H; exact H).
    pose proof (@assign_reductive z (fun d => mulback (d x) (d y)) _ R0) as R3.
    pose proof (@assign_reductive y (fun d => mulback (d x) (d z)) _ R3) as R2.
    pose proof (@assign_reductive x (fun d => imul (d y) (d z)) _ R2) as R1.
    assert (Hs : sound (prop_mul07 x y z) (mkC Mul x y z)).
    { apply (proj2 (sound_iff _ _)).
      change (psound (rel (mkC Mul x y z)) (prop_mul07 x y z)).
      unfold prop_mul07.
      apply assign_psound; [apply Esound_mul|].
      apply assign_psound; [apply Esound_mulback|].
      apply assign_psound; [apply Esound_mulback'|].
      intros d a Ha _. exact Ha. }
    split; [exact Hs|]. split; [|split; [exact R1|]].
    - apply boa_char; [exact Hs | exact R1|].
      intros d asn Hd HR. unfold prop_mul07. apply assign_bot.
      exact (@mul_step_bot x y z d asn Hd HR).
    - unfold prop_mul07.
      apply assign_mono; [apply Emono_mul | | exact R2].
      apply assign_mono; [apply Emono_mulback | | exact R3].
      apply assign_mono; [apply Emono_mulback | exact M0 | exact R0].
  Qed.

  (** *** Figure 1-VI: the new multiplication propagator *)

  (** "if 0 notin d(x) \/ 0 notin d(z) then d = I[y = cdiv(x, z)] d;
       d = I[y = fdiv(x, z)] d". *)
  Definition divblock (x y z : X) (d : DomI) : DomI :=
    if notin 0 (d x) || notin 0 (d z)
    then prop_fdiv y x z (prop_cdiv y x z d) else d.

  Definition prop_mul26 (x y z : X) : DomI -> DomI :=
    assign x (fun d => imul (d y) (d z))
      (fun d => divblock x z y (divblock x y z d)).

  Lemma divblock_best x y z : x <> y -> x <> z -> y <> z ->
    bestfor (rel (mkC FDiv y x z)) (prop_fdiv y x z)
    /\ bestfor (rel (mkC CDiv y x z)) (prop_cdiv y x z).
  Proof.
    intros Hxy Hxz Hyz.
    destruct (@claim_17_divisions_best y x z (not_eq_sym Hxy) Hyz Hxz) as [Hf [Hc _]].
    split; [exact Hf | exact Hc].
  Qed.

  Lemma divblock_reductive x y z : x <> y -> x <> z -> y <> z ->
    reductive leI (divblock x y z).
  Proof.
    intros Hxy Hxz Hyz d. unfold divblock.
    destruct (@divblock_best x y z Hxy Hxz Hyz) as [Hf Hc].
    destruct (notin 0 (d x) || notin 0 (d z)); [|apply leI_refl].
    eapply leI_trans;
      [apply (@bestfor_reductive _ _ Hf) | apply (@bestfor_reductive _ _ Hc)].
  Qed.

  Lemma divblock_psound x y z : x <> y -> x <> z -> y <> z ->
    psound (rel (mkC Mul x y z)) (divblock x y z).
  Proof.
    intros Hxy Hxz Hyz d a Ha HR. unfold divblock.
    destruct (@divblock_best x y z Hxy Hxz Hyz) as [Hf Hc].
    destruct (notin 0 (d x) || notin 0 (d z)) eqn:Eg; [|assumption].
    assert (HR' : a x = a y * a z) by exact HR.
    assert (Hz : a z <> 0).
    { intro E0. apply orb_true_iff in Eg.
      destruct Eg as [Eg | Eg]; apply notin_spec in Eg; apply Eg.
      - replace 0 with (a x) by (rewrite HR', E0; ring). exact (Ha x).
      - rewrite <- E0. exact (Ha z). }
    apply (proj1 (@claim_18_mul_as_divisions x y z a Hz)) in HR.
    destruct HR as [R1 R2].
    apply (@bestfor_psound _ _ Hf); [|assumption].
    apply (@bestfor_psound _ _ Hc); assumption.
  Qed.

  Lemma divblock_mono x y z : x <> y -> x <> z -> y <> z ->
    monotone leI (divblock x y z).
  Proof.
    intros Hxy Hxz Hyz d d' Hd.
    destruct (isbotI_dec d) as [B | NB].
    { left. apply (isbotI_down (@divblock_reductive x y z Hxy Hxz Hyz d) B). }
    pose proof (leI_nonbot Hd NB) as Hi.
    unfold divblock.
    destruct (@divblock_best x y z Hxy Hxz Hyz) as [Hf Hc].
    destruct (notin 0 (d' x) || notin 0 (d' z)) eqn:Eg'.
    - assert (Eg : notin 0 (d x) || notin 0 (d z) = true).
      { apply orb_true_iff in Eg'. apply orb_true_iff.
        destruct Eg' as [E | E]; [left | right];
          (eapply notin_anti; [apply Hi | exact E]). }
      rewrite Eg. apply (@bestfor_mono _ _ Hf). apply (@bestfor_mono _ _ Hc).
      assumption.
    - destruct (notin 0 (d x) || notin 0 (d z)); [|assumption].
      eapply leI_trans; [|exact Hd].
      eapply leI_trans;
        [apply (@bestfor_reductive _ _ Hf) | apply (@bestfor_reductive _ _ Hc)].
  Qed.

  (* -------------------------------------------------------------------- *)
  (** *** Claim 19 (Theorem 4): I2026[x = y * z] is sound, best on
          assignments, reductive and monotone                              *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_19_mul_properties x y z : x <> y -> x <> z -> y <> z ->
    sound (prop_mul26 x y z) (mkC Mul x y z)
    /\ best_on_assignments (prop_mul26 x y z) (mkC Mul x y z)
    /\ reductive leI (prop_mul26 x y z)
    /\ monotone leI (prop_mul26 x y z).
  Proof.
    intros Hxy Hxz Hyz.
    assert (Hzy : z <> y) by (apply not_eq_sym; exact Hyz).
    pose (k := fun d : DomI => divblock x z y (divblock x y z d)).
    assert (Rk : reductive leI k).
    { intro d. unfold k. eapply leI_trans.
      - apply (@divblock_reductive x z y Hxz Hxy Hzy).
      - apply (@divblock_reductive x y z Hxy Hxz Hyz). }
    assert (Mk : monotone leI k).
    { intros d d' H. unfold k. apply (@divblock_mono x z y Hxz Hxy Hzy).
      apply (@divblock_mono x y z Hxy Hxz Hyz). exact H. }
    assert (Sk : psound (rel (mkC Mul x y z)) k).
    { intros d a Ha HR. unfold k.
      apply (@divblock_psound x z y Hxz Hxy Hzy).
      - apply (@divblock_psound x y z Hxy Hxz Hyz); assumption.
      - assert (HR' : a x = a y * a z) by exact HR.
        change (a x = a z * a y). rewrite HR'. ring. }
    pose proof (@assign_reductive x (fun d => imul (d y) (d z)) k Rk) as R1.
    assert (Hs : sound (prop_mul26 x y z) (mkC Mul x y z)).
    { apply (proj2 (sound_iff _ _)).
      change (psound (rel (mkC Mul x y z)) (prop_mul26 x y z)).
      unfold prop_mul26. apply assign_psound; [apply Esound_mul | exact Sk]. }
    split; [exact Hs|]. split; [|split; [exact R1|]].
    - apply boa_char; [exact Hs | exact R1|].
      intros d asn Hd HR. unfold prop_mul26. apply assign_bot.
      exact (@mul_step_bot x y z d asn Hd HR).
    - unfold prop_mul26. apply assign_mono; [apply Emono_mul | exact Mk | exact Rk].
  Qed.

  (** *** Comparison of the two multiplication propagators *)

  (** One block of divisions refines at least as much as [mulback]. *)
  Lemma divblock_le_mulback x y z : x <> y -> x <> z -> y <> z ->
    forall e, leI (divblock x y z e) (narrow y (fun d => mulback (d x) (d z)) e).
  Proof.
    intros Hxy Hxz Hyz e.
    destruct (@divblock_best x y z Hxy Hxz Hyz) as [Hf Hc].
    unfold divblock. destruct (notin 0 (e x) || notin 0 (e z)) eqn:Eg.
    - apply gam_leI. intros a Ha.
      assert (Hca : gam (prop_cdiv y x z e) a).
      { apply (@leI_gam _ _ a (@bestfor_reductive _ _ Hf (prop_cdiv y x z e))).
        exact Ha. }
      assert (Hea : gam e a).
      { apply (@leI_gam _ _ a (@bestfor_reductive _ _ Hc e)). exact Hca. }
      apply (proj2 (gam_narrow _ _ _ _)). split; [exact Hea|]. cbv beta.
      assert (L : leI (prop_cdiv y x z e)
                      (narrow y (fun _ => (fst (mulback (e x) (e z)), PInf)) e)).
      { apply (@bestfor_le _ _ e _ Hc). intros b Hb HR.
        apply (proj2 (gam_narrow _ _ _ _)). split; [assumption|]. cbv beta.
        unfold rel in HR. cbn [c_op c_x c_y c_z] in HR.
        apply (proj1 (relR_relZ _ _ _ _)) in HR. destruct HR as [Hz HR].
        split; [|exact I]. cbn [fst snd]. rewrite HR.
        exact (proj1 (@mulback_bounds (e x) (e z) (b x) (b z) (Hb x) (Hb z) Hz Eg)). }
      assert (U : leI (prop_fdiv y x z (prop_cdiv y x z e))
                      (narrow y (fun _ => (NInf, snd (mulback (e x) (e z)))) e)).
      { eapply leI_trans.
        - apply (@bestfor_mono _ _ Hf). apply (@bestfor_reductive _ _ Hc).
        - apply (@bestfor_le _ _ e _ Hf). intros b Hb HR.
          apply (proj2 (gam_narrow _ _ _ _)). split; [assumption|]. cbv beta.
          unfold rel in HR. cbn [c_op c_x c_y c_z] in HR.
          apply (proj1 (relR_relZ _ _ _ _)) in HR. destruct HR as [Hz HR].
          split; [exact I|]. cbn [fst snd]. rewrite HR.
          exact (proj2 (@mulback_bounds (e x) (e z) (b x) (b z) (Hb x) (Hb z) Hz Eg)). }
      pose proof (@leI_gam _ _ a L Hca) as La.
      pose proof (@leI_gam _ _ a U Ha) as Ua.
      apply (proj1 (gam_narrow _ _ _ _)) in La.
      apply (proj1 (gam_narrow _ _ _ _)) in Ua.
      destruct La as [_ [La _]]. destruct Ua as [_ [_ Ua]].
      split; [exact La | exact Ua].
    - apply orb_false_iff in Eg. destruct Eg as [E1 E2].
      apply gam_leI. intros a Ha.
      apply (proj2 (gam_narrow _ _ _ _)). split; [assumption|].
      cbv beta. rewrite (@mulback_top (e x) (e z) E1 E2).
      unfold gamma_i, itop. simpl. tauto.
  Qed.

  Lemma mul26_le_mul07 x y z : x <> y -> x <> z -> y <> z ->
    forall d, leI (prop_mul26 x y z d) (prop_mul07 x y z d).
  Proof.
    intros Hxy Hxz Hyz d. unfold prop_mul26, prop_mul07.
    apply assign_le. intro e.
    assert (Hzy : z <> y) by (apply not_eq_sym; exact Hyz).
    pose proof (@divblock_le_mulback x y z Hxy Hxz Hyz e) as A1.
    pose proof (@divblock_le_mulback x z y Hxz Hxy Hzy (divblock x y z e)) as A2.
    assert (A3 : leI (narrow z (fun d => mulback (d x) (d y)) (divblock x y z e))
                     (narrow z (fun d => mulback (d x) (d y))
                        (narrow y (fun d => mulback (d x) (d z)) e))).
    { apply narrow_mono; [apply Emono_mulback | exact A1]. }
    unfold assign. cbv beta zeta.
    destruct (isbotb (narrow y (fun d0 : DomI => mulback (d0 x) (d0 z)) e y)).
    - eapply leI_trans; [apply (@divblock_reductive x z y Hxz Hxy Hzy) | exact A1].
    - match goal with |- context [if ?c then _ else _] => destruct c end;
        (eapply leI_trans; [exact A2 | exact A3]).
  Qed.

  (** The witness of strictness: x in [2,3], y in [0,2], z in [2,2]. *)
  Definition wit (x y z : X) : DomI := fun w =>
    if X_eq_dec w x then (Fin 2, Fin 3)
    else if X_eq_dec w y then (Fin 0, Fin 2)
    else if X_eq_dec w z then (Fin 2, Fin 2)
    else itop.

  Definition wit_sol (x y z : X) : Asn := fun w =>
    if X_eq_dec w x then 2 else if X_eq_dec w y then 1
    else if X_eq_dec w z then 2 else 0.

  Lemma mul07_not_le_mul26 x y z : x <> y -> x <> z -> y <> z ->
    ~ leI (prop_mul07 x y z (wit x y z)) (prop_mul26 x y z (wit x y z)).
  Proof.
    intros Hxy Hxz Hyz Hle.
    assert (Hzy : z <> y) by (apply not_eq_sym; exact Hyz).
    remember (wit x y z) as d eqn:Ed.
    assert (Wx : d x = (Fin 2, Fin 3)) by (rewrite Ed; unfold wit; xdec; reflexivity).
    assert (Wy : d y = (Fin 0, Fin 2)) by (rewrite Ed; unfold wit; xdec; reflexivity).
    assert (Wz : d z = (Fin 2, Fin 2)) by (rewrite Ed; unfold wit; xdec; reflexivity).
    assert (Hgam : forall a, gam d a -> 2 <= a x <= 3 /\ 0 <= a y <= 2 /\ a z = 2).
    { intros a Ha. pose proof (Ha x) as Gx. pose proof (Ha y) as Gy.
      pose proof (Ha z) as Gz. unfold gammaI in Gx, Gy, Gz.
      rewrite Wx in Gx. rewrite Wy in Gy. rewrite Wz in Gz.
      destruct Gx as [Gx1 Gx2]. destruct Gy as [Gy1 Gy2]. destruct Gz as [Gz1 Gz2].
      simpl in Gx1, Gx2, Gy1, Gy2, Gz1, Gz2. lia. }
    (* The propagator of 2007 keeps 3 in the domain of x. *)
    assert (A0 : gam d (wit_sol x y z)).
    { intro w. rewrite Ed. unfold gammaI, wit, wit_sol.
      destruct (X_eq_dec w x); [|destruct (X_eq_dec w y); [|destruct (X_eq_dec w z)]];
        split; simpl; try lia; exact I. }
    assert (R0 : rel (mkC Mul x y z) (wit_sol x y z)).
    { change (wit_sol x y z x = wit_sol x y z y * wit_sol x y z z).
      unfold wit_sol. xdec. reflexivity. }
    destruct (claim_20_apt_mul_properties x y z) as [S07 _].
    pose proof (proj1 (sound_iff _ _) S07 d (wit_sol x y z) A0 R0) as A07.
    assert (P07 : prop_mul07 x y z d x = (Fin 2, Fin 3)).
    { rewrite Ed. unfold prop_mul07, assign, narrow, upd, wit. cbv beta zeta.
      xdec. cbv. xdec. reflexivity. }
    assert (A3 : gam (prop_mul07 x y z d) (updA (wit_sol x y z) x 3)).
    { apply gam_updA; [exact A07|]. rewrite P07. split; simpl; lia. }
    (* The propagator of 2026 removes 3 from the domain of x. *)
    destruct (@divblock_best x y z Hxy Hxz Hyz) as [Hf Hc].
    destruct (@divblock_best x z y Hxz Hxy Hzy) as [Hf' Hc'].
    pose (e1 := narrow y (fun _ => (Fin 1, Fin 2)) d).
    pose (e2 := narrow y (fun _ => (Fin 1, Fin 1)) e1).
    pose (e3 := narrow x (fun _ => (Fin 2, Fin 2)) e2).
    assert (B1 : leI (divblock x y z d) e2).
    { assert (G1 : notin 0 (d x) || notin 0 (d z) = true) by (rewrite Wx; reflexivity).
      unfold divblock. rewrite G1. eapply leI_trans.
      - apply (@bestfor_mono _ _ Hf). apply (@bestfor_le _ _ d e1 Hc).
        intros b Hb HR. apply (proj2 (gam_narrow _ _ _ _)). split; [assumption|].
        cbv beta. destruct (Hgam b Hb) as [Bx [By Bz]].
        unfold rel in HR. cbn [c_op c_x c_y c_z] in HR.
        apply (proj1 (relR_relZ _ _ _ _)) in HR. destruct HR as [_ HR].
        rewrite Bz in HR.
        pose proof (Z.div_mod (- b x) 2 ltac:(lia)) as D.
        pose proof (Z.mod_pos_bound (- b x) 2 ltac:(lia)) as M.
        split; simpl; lia.
      - apply (@bestfor_le _ _ e1 e2 Hf).
        intros b Hb HR. apply (proj2 (gam_narrow _ _ _ _)). split; [assumption|].
        cbv beta. apply (proj1 (gam_narrow _ _ _ _)) in Hb. destruct Hb as [Hb _].
        destruct (Hgam b Hb) as [Bx [By Bz]].
        unfold rel in HR. cbn [c_op c_x c_y c_z] in HR.
        apply (proj1 (relR_relZ _ _ _ _)) in HR. destruct HR as [_ HR].
        rewrite Bz in HR.
        pose proof (Z.div_mod (b x) 2 ltac:(lia)) as D.
        pose proof (Z.mod_pos_bound (b x) 2 ltac:(lia)) as M.
        split; simpl; lia. }
    assert (B2 : leI (divblock x z y e2) e3).
    { assert (E2x : e2 x = (Fin 2, Fin 3)).
      { unfold e2, e1, narrow. rewrite !upd_neq by exact Hxy. exact Wx. }
      assert (G2 : notin 0 (e2 x) || notin 0 (e2 y) = true) by (rewrite E2x; reflexivity).
      unfold divblock. rewrite G2.
      eapply leI_trans; [apply (@bestfor_reductive _ _ Hf')|].
      apply (@bestfor_le _ _ e2 e3 Hc').
      intros b Hb HR. apply (proj2 (gam_narrow _ _ _ _)). split; [assumption|].
      cbv beta. apply (proj1 (gam_narrow _ _ _ _)) in Hb. destruct Hb as [Hb [Y1 Y2]].
      apply (proj1 (gam_narrow _ _ _ _)) in Hb. destruct Hb as [Hb _].
      destruct (Hgam b Hb) as [Bx [By Bz]].
      simpl in Y1, Y2. assert (Ey : b y = 1) by lia.
      unfold rel in HR. cbn [c_op c_x c_y c_z] in HR.
      apply (proj1 (relR_relZ _ _ _ _)) in HR. destruct HR as [_ HR].
      rewrite Ey, Z.div_1_r in HR.
      split; simpl; lia. }
    assert (B3 : leI (prop_mul26 x y z d) e3).
    { unfold prop_mul26. eapply leI_trans; [apply assign_le_k|]. cbv beta.
      eapply leI_trans; [|exact B2]. apply (@divblock_mono x z y Hxz Hxy Hzy).
      eapply leI_trans; [|exact B1]. apply (@divblock_mono x y z Hxy Hxz Hyz).
      apply narrow_reductive. }
    pose proof (@leI_gam _ _ _ (leI_trans Hle B3) A3) as G.
    apply (proj1 (gam_narrow _ _ _ _)) in G. destruct G as [_ [_ G]].
    rewrite updA_eq in G. simpl in G. lia.
  Qed.

  (* -------------------------------------------------------------------- *)
  (** *** Claim 21 (Theorem 5): I2026[x = y * z] is strictly stronger than
          I2007[x = y * z]                                                 *)
  (* -------------------------------------------------------------------- *)

  Theorem claim_21_strictly_stronger x y z : x <> y -> x <> z -> y <> z ->
    (forall d, leI (prop_mul26 x y z d) (prop_mul07 x y z d))
    /\ (exists d, ~ leI (prop_mul07 x y z d) (prop_mul26 x y z d)).
  Proof.
    intros Hxy Hxz Hyz. split.
    - apply mul26_le_mul07; assumption.
    - exists (wit x y z). apply mul07_not_le_mul26; assumption.
  Qed.

End Propagation.

(* ====================================================================== *)
(** * Axiom audit                                                          *)
(* ====================================================================== *)

(** The claims only depend on the standard classical axioms: excluded
    middle, definite description, and the axioms of the real numbers of the
    standard library (used to state the divisions exactly as in the paper;
    they rely on functional extensionality). *)

Print Assumptions claim_1_concrete_composition_closure.
Print Assumptions claim_2_cartesian_complete_lattice.
Print Assumptions claim_3_cartesian_galois.
Print Assumptions claim_4_galois_closure_operator.
Print Assumptions claim_5_sound_composition.
Print Assumptions claim_6_fair_iterations.
Print Assumptions claim_7_interval_lattice.
Print Assumptions claim_8_interval_complete_lattice.
Print Assumptions claim_9_interval_galois.
Print Assumptions claim_10_interval_domain_complete_lattice.
Print Assumptions claim_11_interval_domain_galois.
Print Assumptions claim_12_bounds_consistency.
Print Assumptions claim_13_interval_arithmetic.
Print Assumptions claim_14_add_sub_best.
Print Assumptions claim_15_fdivp_best.
Print Assumptions claim_16_join_preserves_completeness.
Print Assumptions claim_17_divisions_best.
Print Assumptions claim_18_mul_as_divisions.
Print Assumptions claim_19_mul_properties.
Print Assumptions claim_20_apt_mul_properties.
Print Assumptions claim_21_strictly_stronger.
