(* ======================================================================= *)
(*  Autoformalization of "Autoformalization of Interval Bound Propagation  *)
(*  over Integers" (aaai2027.tex).                                         *)
(*                                                                         *)
(*  Each claim marked [\autorocq] in the paper is proven below; the        *)
(*  corresponding theorems are tagged with  "[autorocq N]".                *)
(*  Only standard classical axioms are used: excluded middle [classic],    *)
(*  indefinite description (used to define inf/sup), and the axioms of the *)
(*  Stdlib real numbers ([sig_forall_dec], [functional_extensionality_dep])*)
(*  that come with [Rfloor]/[Rceil] in the definition of the divisions.    *)
(*  See the axiom audit at the end of the file.                            *)
(* ======================================================================= *)

From Stdlib Require Import ZArith Lia Reals Classical ClassicalEpsilon List Bool Psatz.

(* ======================================================================= *)
(** * Generic order theory                                                 *)
(* ======================================================================= *)

Section Order.
Context {A : Type} (le : A -> A -> Prop).

Definition preorder : Prop :=
  (forall a, le a a) /\ (forall a b c, le a b -> le b c -> le a c).

(** Equivalence induced by a preorder. *)
Definition oeq (a b : A) : Prop := le a b /\ le b a.

Definition is_ub (S : A -> Prop) (u : A) : Prop := forall a, S a -> le a u.
Definition is_lb (S : A -> Prop) (l : A) : Prop := forall a, S a -> le l a.
Definition is_lub (S : A -> Prop) (u : A) : Prop :=
  is_ub S u /\ forall v, is_ub S v -> le u v.
Definition is_glb (S : A -> Prop) (l : A) : Prop :=
  is_lb S l /\ forall v, is_lb S v -> le v l.
Definition pair_set (a b : A) : A -> Prop := fun c => c = a \/ c = b.

(** [le] is a partial order on the quotient [A/sim]: [sim] is an
    equivalence relation, [le] is a preorder, and it is antisymmetric
    modulo [sim]. *)
Definition partial_order_mod (sim : A -> A -> Prop) : Prop :=
  (forall a, sim a a) /\ (forall a b, sim a b -> sim b a) /\
  (forall a b c, sim a b -> sim b c -> sim a c) /\
  preorder /\ (forall a b, sim a b <-> (le a b /\ le b a)).

(** Lattice on the quotient [A/sim] with join and meet. *)
Definition lattice_mod (sim : A -> A -> Prop) (join meet : A -> A -> A) : Prop :=
  partial_order_mod sim /\
  (forall a b, is_lub (pair_set a b) (join a b)) /\
  (forall a b, is_glb (pair_set a b) (meet a b)) /\
  (forall a a' b b', sim a a' -> sim b b' -> sim (join a b) (join a' b')) /\
  (forall a a' b b', sim a a' -> sim b b' -> sim (meet a b) (meet a' b')).

(** Complete lattice on the quotient [A/sim]: every subset has a least
    upper bound and a greatest lower bound. *)
Definition complete_lattice_mod (sim : A -> A -> Prop) : Prop :=
  partial_order_mod sim /\
  (forall S, exists u, is_lub S u) /\ (forall S, exists l, is_glb S l).

Definition monotone (f : A -> A) : Prop := forall a b, le a b -> le (f a) (f b).
Definition reductive (f : A -> A) : Prop := forall a, le (f a) a.
Definition idempotent (f : A -> A) : Prop := forall a, oeq (f (f a)) (f a).
(** (Lower) closure operator. *)
Definition closure_op (f : A -> A) : Prop :=
  monotone f /\ reductive f /\ idempotent f.

End Order.

Definition galois {C A : Type} (leC : C -> C -> Prop) (leA : A -> A -> Prop)
  (alpha : C -> A) (gamma : A -> C) : Prop :=
  forall c a, leA (alpha c) a <-> leC c (gamma a).

(** Soundness of a propagator [p] with respect to a concrete function [f]:
    [alpha o f o gamma <= p] (pointwise). *)
Definition sound {C A : Type} (leA : A -> A -> Prop)
  (alpha : C -> A) (gamma : A -> C) (f : C -> C) (p : A -> A) : Prop :=
  forall a, leA (alpha (f (gamma a))) (p a).

(** alpha-completeness: [alpha o f o gamma >= p] (pointwise). *)
Definition alpha_complete {C A : Type} (leA : A -> A -> Prop)
  (alpha : C -> A) (gamma : A -> C) (f : C -> C) (p : A -> A) : Prop :=
  forall a, leA (p a) (alpha (f (gamma a))).

Section GaloisFacts.
Context {C A : Type} (leC : C -> C -> Prop) (leA : A -> A -> Prop)
  (alpha : C -> A) (gamma : A -> C).
Hypothesis HC : preorder leC.
Hypothesis HA : preorder leA.
Hypothesis HG : galois leC leA alpha gamma.

Lemma galois_extensive : forall c, leC c (gamma (alpha c)).
Proof. intro c. apply HG. apply (proj1 HA). Qed.

Lemma galois_reductive : forall a, leA (alpha (gamma a)) a.
Proof. intro a. apply HG. apply (proj1 HC). Qed.

Lemma galois_alpha_mono : forall c c', leC c c' -> leA (alpha c) (alpha c').
Proof.
  intros c c' H. apply HG. eapply (proj2 HC); [exact H|]. apply galois_extensive.
Qed.

Lemma galois_gamma_mono : forall a a', leA a a' -> leC (gamma a) (gamma a').
Proof.
  intros a a' H. apply HG. eapply (proj2 HA); [|exact H]. apply galois_reductive.
Qed.

End GaloisFacts.

(** Composition of Galois connections. *)
Lemma galois_compose {C B A : Type} (leC : C -> C -> Prop) (leB : B -> B -> Prop)
  (leA : A -> A -> Prop) a1 g1 a2 g2 :
  galois leC leB a1 g1 -> galois leB leA a2 g2 ->
  galois leC leA (fun c => a2 (a1 c)) (fun a => g1 (g2 a)).
Proof.
  intros H1 H2 c a. rewrite (H2 (a1 c) a). apply H1.
Qed.

(** ** [autorocq 4] Proposition 1: for any Galois connection
    [A <-> B], if [f] is a closure operator on [A], so is
    [alpha o f o gamma]. *)
Theorem galois_closure {A B : Type} (leA : A -> A -> Prop) (leB : B -> B -> Prop)
  (alpha : A -> B) (gamma : B -> A) (f : A -> A) :
  preorder leA -> preorder leB -> galois leA leB alpha gamma ->
  closure_op leA f -> closure_op leB (fun b => alpha (f (gamma b))).
Proof.
  intros HA HB HG [Hm [Hr Hi]].
  pose proof (galois_alpha_mono leA leB alpha gamma HA HB HG) as Am.
  pose proof (galois_gamma_mono leA leB alpha gamma HA HB HG) as Gm.
  pose proof (galois_extensive leA leB alpha gamma HB HG) as Ext.
  pose proof (galois_reductive leA leB alpha gamma HA HG) as Red.
  destruct HA as [rA tA]. destruct HB as [rB tB].
  split; [|split].
  - intros b b' H. apply Am, Hm, Gm, H.
  - intros b. eapply tB; [|apply Red]. apply Am, Hr.
  - intros b. split.
    + eapply tB; [|apply Red]. apply Am, Hr.
    + apply Am. eapply tA; [apply (proj2 (Hi (gamma b)))|].
      apply Hm. apply Ext.
Qed.

Fixpoint compose {T : Type} (fs : list (T -> T)) : T -> T :=
  match fs with
  | nil => fun t => t
  | f :: fs' => fun t => f (compose fs' t)
  end.

(** ** [autorocq 5] The functional composition of sound propagators is
    sound. *)
Theorem sound_compose {C A : Type} (leC : C -> C -> Prop) (leA : A -> A -> Prop)
  (alpha : C -> A) (gamma : A -> C) (f1 f2 : C -> C) (p1 p2 : A -> A) :
  preorder leC -> preorder leA -> galois leC leA alpha gamma ->
  monotone leC f1 ->
  sound leA alpha gamma f1 p1 -> sound leA alpha gamma f2 p2 ->
  sound leA alpha gamma (fun c => f1 (f2 c)) (fun a => p1 (p2 a)).
Proof.
  intros HC HA HG Hm1 S1 S2 a.
  pose proof (galois_alpha_mono leC leA alpha gamma HC HA HG) as Am.
  pose proof (galois_gamma_mono leC leA alpha gamma HC HA HG) as Gm.
  pose proof (galois_extensive leC leA alpha gamma HA HG) as Ext.
  destruct HC as [rC tC]. destruct HA as [rA tA].
  eapply tA; [|apply S1].
  apply Am. apply Hm1.
  eapply tC; [apply Ext|]. apply Gm. apply S2.
Qed.

(** List version: the composition of a list of sound propagators is sound
    for the composition of the corresponding (monotone) concrete functions. *)
Theorem sound_compose_list {C A : Type} (leC : C -> C -> Prop) (leA : A -> A -> Prop)
  (alpha : C -> A) (gamma : A -> C) (fs : list (C -> C)) (ps : list (A -> A)) :
  preorder leC -> preorder leA -> galois leC leA alpha gamma ->
  Forall2 (fun f p => monotone leC f /\ sound leA alpha gamma f p) fs ps ->
  sound leA alpha gamma (compose fs) (compose ps).
Proof.
  intros HC HA HG H. induction H as [|f p fs ps [Hm Hs] _ IH].
  - intro a. simpl. apply (galois_reductive leC leA alpha gamma HC HG).
  - apply (sound_compose leC leA alpha gamma f (compose fs) p (compose ps)); auto.
Qed.

(** ** [autorocq 6] Chaotic iteration: for monotone and reductive
    propagators on a complete lattice, the greatest fixpoint below [d] of
    the composition of the propagators exists and does not depend on the
    order of execution (any fair schedule, i.e. any list containing each
    propagator at least once, gives the same greatest fixpoint, which is
    the greatest common fixpoint of all the propagators). *)

Definition is_gfp_below {A : Type} (le : A -> A -> Prop) (F : A -> A) (d g : A) : Prop :=
  le g d /\ oeq le (F g) g /\ (forall a, le a d -> oeq le (F a) a -> le a g).

Section Chaotic.
Context {A : Type} (le : A -> A -> Prop).
Hypothesis Hpre : preorder le.

Lemma compose_mono_red : forall fs,
  (forall f, In f fs -> monotone le f /\ reductive le f) ->
  monotone le (compose fs) /\ reductive le (compose fs).
Proof.
  destruct Hpre as [r t].
  induction fs as [|f fs IH]; intros H.
  - split; intros ?; simpl; auto.
  - destruct (H f (or_introl eq_refl)) as [Hm Hr].
    destruct IH as [IHm IHr]. { intros g Hg. apply H. right. exact Hg. }
    split.
    + intros a b Hab. simpl. apply Hm, IHm, Hab.
    + intros a. simpl. eapply t; [apply Hr|apply IHr].
Qed.

Lemma compose_fix_iff : forall fs,
  (forall f, In f fs -> monotone le f /\ reductive le f) ->
  forall a, oeq le (compose fs a) a <-> (forall f, In f fs -> oeq le (f a) a).
Proof.
  destruct Hpre as [r t].
  induction fs as [|f fs IH]; intros H a.
  - simpl. split; [tauto|]. intros _. split; apply r.
  - destruct (H f (or_introl eq_refl)) as [Hm Hr].
    assert (H' : forall g, In g fs -> monotone le g /\ reductive le g).
    { intros g Hg. apply H. right. exact Hg. }
    destruct (compose_mono_red fs H') as [Cm Cr].
    simpl. split.
    + intros [H1 H2].
      assert (Hc : oeq le (compose fs a) a).
      { split; [apply Cr|]. eapply t; [exact H2|apply Hr]. }
      assert (Hf : oeq le (f a) a).
      { split; [apply Hr|]. eapply t; [exact H2|]. apply Hm. apply Cr. }
      intros g [<-|Hg]; [exact Hf|]. apply (proj1 (IH H' a) Hc). exact Hg.
    + intros Hall.
      assert (Hc : oeq le (compose fs a) a) by (apply (IH H'); intros g Hg; apply Hall; right; exact Hg).
      destruct (Hall f (or_introl eq_refl)) as [_ Hf2].
      split.
      * eapply t; [apply Hr|apply Cr].
      * eapply t; [exact Hf2|]. apply Hm. apply Hc.
Qed.

Lemma knaster_tarski_below : forall (F : A -> A),
  (forall S, exists u, is_lub le S u) ->
  monotone le F -> reductive le F -> forall d, exists g, is_gfp_below le F d g.
Proof.
  destruct Hpre as [r t].
  intros F Hcl Hm Hr d.
  destruct (Hcl (fun a => le a d /\ le a (F a))) as [g [Hub Hlub]].
  exists g.
  assert (Hgd : le g d) by (apply Hlub; intros a [Ha _]; exact Ha).
  assert (HgF : le g (F g)).
  { apply Hlub. intros a [Ha1 Ha2]. eapply t; [exact Ha2|]. apply Hm. apply Hub. split; auto. }
  split; [exact Hgd|split].
  - split; [apply Hr|exact HgF].
  - intros a Had [_ Ha]. apply Hub. split; auto.
Qed.

Theorem chaotic_iteration : forall (fs gs : list (A -> A)),
  (forall S, exists u, is_lub le S u) ->
  (forall f, In f fs -> monotone le f /\ reductive le f) ->
  (forall f, In f fs <-> In f gs) ->
  forall d, exists g,
    is_gfp_below le (compose fs) d g /\ is_gfp_below le (compose gs) d g /\
    (* g is the greatest common fixpoint of the propagators below d *)
    le g d /\ (forall f, In f fs -> oeq le (f g) g) /\
    (forall a, le a d -> (forall f, In f fs -> oeq le (f a) a) -> le a g).
Proof.
  intros fs gs Hcl Hfs Hsame d.
  assert (Hgs : forall f, In f gs -> monotone le f /\ reductive le f).
  { intros f Hf. apply Hfs. apply Hsame. exact Hf. }
  destruct (compose_mono_red fs Hfs) as [Fm Fr].
  destruct (knaster_tarski_below (compose fs) Hcl Fm Fr d) as [g [Hgd [Hfix Hgr]]].
  exists g.
  assert (Hcommon : forall f, In f fs -> oeq le (f g) g) by (apply compose_fix_iff; auto).
  split; [split; [|split]; auto|].
  split; [|split; [exact Hgd|split; [exact Hcommon|]]].
  - split; [exact Hgd|split].
    + apply compose_fix_iff; auto. intros f Hf. apply Hcommon. apply Hsame. exact Hf.
    + intros a Had Ha. apply Hgr; auto. apply compose_fix_iff; auto.
      intros f Hf. apply (proj1 (compose_fix_iff gs Hgs a) Ha). apply Hsame. exact Hf.
  - intros a Had Ha. apply Hgr; auto. apply compose_fix_iff; auto.
Qed.

End Chaotic.

(** ** [autorocq 16] Theorem 2: join preserves alpha-completeness.
    Given a Galois connection [C <-> A], a function [g] on [C] and
    propagators [p1, p2], the propagator [p1 (pointwise join) p2] is
    alpha-complete w.r.t. [g] iff both [p1] and [p2] are. *)
Theorem join_preserves_alpha_completeness {C A : Type}
  (leC : C -> C -> Prop) (leA : A -> A -> Prop) (joinA : A -> A -> A)
  (alpha : C -> A) (gamma : A -> C) (g : C -> C) (p1 p2 : A -> A) :
  preorder leA ->
  (forall a b, is_lub leA (pair_set a b) (joinA a b)) ->
  galois leC leA alpha gamma ->
  alpha_complete leA alpha gamma g (fun a => joinA (p1 a) (p2 a)) <->
  (alpha_complete leA alpha gamma g p1 /\ alpha_complete leA alpha gamma g p2).
Proof.
  intros [r t] Hj _. unfold alpha_complete. split.
  - intros H. split; intro a; (eapply t; [|apply H]); apply (proj1 (Hj _ _)); unfold pair_set; auto.
  - intros [H1 H2] a. apply (proj2 (Hj _ _)). intros b [->| ->]; auto.
Qed.

(** In a partial order modulo [sim], least upper bounds and greatest lower
    bounds are unique up to [sim], hence binary joins/meets that are
    lubs/glbs respect [sim]. *)
Lemma lub_respects_sim {A : Type} (le : A -> A -> Prop) (sim : A -> A -> Prop) (join : A -> A -> A) :
  partial_order_mod le sim -> (forall a b, is_lub le (pair_set a b) (join a b)) ->
  forall a a' b b', sim a a' -> sim b b' -> sim (join a b) (join a' b').
Proof.
  intros (_ & _ & _ & [r t] & Hs) Hj a a' b b' Ha Hb.
  apply Hs in Ha. apply Hs in Hb. apply Hs.
  destruct Ha as [Ha1 Ha2], Hb as [Hb1 Hb2].
  split; apply (proj2 (Hj _ _)); intros c [->| ->].
  - eapply t; [exact Ha1|]. apply (proj1 (Hj _ _)). left; reflexivity.
  - eapply t; [exact Hb1|]. apply (proj1 (Hj _ _)). right; reflexivity.
  - eapply t; [exact Ha2|]. apply (proj1 (Hj _ _)). left; reflexivity.
  - eapply t; [exact Hb2|]. apply (proj1 (Hj _ _)). right; reflexivity.
Qed.

Lemma glb_respects_sim {A : Type} (le : A -> A -> Prop) (sim : A -> A -> Prop) (meet : A -> A -> A) :
  partial_order_mod le sim -> (forall a b, is_glb le (pair_set a b) (meet a b)) ->
  forall a a' b b', sim a a' -> sim b b' -> sim (meet a b) (meet a' b').
Proof.
  intros (_ & _ & _ & [r t] & Hs) Hj a a' b b' Ha Hb.
  apply Hs in Ha. apply Hs in Hb. apply Hs.
  destruct Ha as [Ha1 Ha2], Hb as [Hb1 Hb2].
  split; apply (proj2 (Hj _ _)); intros c [->| ->].
  - eapply t; [|exact Ha1]. apply (proj1 (Hj _ _)). left; reflexivity.
  - eapply t; [|exact Hb1]. apply (proj1 (Hj _ _)). right; reflexivity.
  - eapply t; [|exact Ha2]. apply (proj1 (Hj _ _)). left; reflexivity.
  - eapply t; [|exact Hb2]. apply (proj1 (Hj _ _)). right; reflexivity.
Qed.

(* ======================================================================= *)
(** * Extended integers Z^infty (Figure 1-I)                               *)
(* ======================================================================= *)

Open Scope Z_scope.

Inductive Zinf : Type := NInf | Fin (n : Z) | PInf.

Definition zle (a b : Zinf) : Prop :=
  match a, b with
  | NInf, _ => True
  | _, PInf => True
  | Fin x, Fin y => x <= y
  | _, _ => False
  end.

Arguments zle _ _ : simpl nomatch.

Definition zlt (a b : Zinf) : Prop := ~ zle b a.

Definition zleb (a b : Zinf) : bool :=
  match a, b with
  | NInf, _ => true
  | _, PInf => true
  | Fin x, Fin y => x <=? y
  | _, _ => false
  end.

Definition zltb (a b : Zinf) : bool := negb (zleb b a).

Definition zeqb (a b : Zinf) : bool :=
  match a, b with
  | NInf, NInf => true
  | PInf, PInf => true
  | Fin x, Fin y => x =? y
  | _, _ => false
  end.

Definition zmin (a b : Zinf) : Zinf := if zleb a b then a else b.
Definition zmax (a b : Zinf) : Zinf := if zleb a b then b else a.

(** Figure 1-I: arithmetic over Z^infty. *)
Definition zneg (a : Zinf) : Zinf :=
  match a with NInf => PInf | Fin x => Fin (- x) | PInf => NInf end.

Definition zadd (a b : Zinf) : Zinf :=
  match a with
  | Fin x => match b with Fin y => Fin (x + y) | _ => b end
  | _ => a
  end.

Definition zsub (a b : Zinf) : Zinf :=
  match a with
  | Fin x => match b with Fin y => Fin (x - y) | _ => zneg b end
  | _ => a
  end.

(** [sgne a b]: the signs of [a] and [b] are identical. *)
Definition sgne (a b : Zinf) : bool := Bool.eqb (zltb a (Fin 0)) (zltb b (Fin 0)).

Definition zmul (a b : Zinf) : Zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x * y)
  | _, _ => if zeqb a (Fin 0) || zeqb b (Fin 0) then Fin 0
            else if sgne a b then PInf else NInf
  end.

(** Floor division [floor(a/b)] ([Z.div] is the floor of the rational
    quotient, see [Zdiv_floor] below). *)
Definition zfdiv (a b : Zinf) : Zinf :=
  match a, b with
  | Fin x, Fin y => Fin (x / y)
  | _, PInf => if zltb a (Fin 0) then Fin (-1) else Fin 0
  | _, NInf => if zltb (Fin 0) a then Fin (-1) else Fin 0
  | _, Fin y => if 0 <? y then a else zneg a
  end.

(** Ceiling division [ceil(a/b) = - floor(-a/b)]. *)
Definition zcdiv (a b : Zinf) : Zinf := zneg (zfdiv (zneg a) b).

Ltac zbools :=
  repeat match goal with
  | |- context [ (?a <=? ?b) ] => destruct (Z.leb_spec a b)
  | H : context [ (?a <=? ?b) ] |- _ => destruct (Z.leb_spec a b)
  | |- context [ (?a <? ?b) ] => destruct (Z.ltb_spec a b)
  | H : context [ (?a <? ?b) ] |- _ => destruct (Z.ltb_spec a b)
  | |- context [ (?a =? ?b) ] => destruct (Z.eqb_spec a b)
  | H : context [ (?a =? ?b) ] |- _ => destruct (Z.eqb_spec a b)
  end.

Ltac zunfold := unfold sgne, zcdiv, zlt, zltb, zmin, zmax in *.

Ltac zdestr :=
  repeat match goal with
  | z : Zinf |- _ => destruct z
  end.

Ltac zsimp := repeat progress (simpl in *; zbools).

Ltac zcrush :=
  zunfold; zdestr; zsimp;
  try discriminate; try tauto; try (f_equal; lia); try lia.

Lemma zleb_spec : forall a b, zleb a b = true <-> zle a b.
Proof. intros [|x|] [|y|]; simpl; try tauto; try (split; intro; easy). apply Z.leb_le. Qed.

Lemma zleb_false : forall a b, zleb a b = false <-> ~ zle a b.
Proof. intros a b. rewrite <- zleb_spec. destruct (zleb a b); split; congruence. Qed.

Lemma zltb_spec : forall a b, zltb a b = true <-> zlt a b.
Proof. intros a b. unfold zltb, zlt. rewrite <- zleb_spec. destruct (zleb b a); simpl; split; congruence. Qed.

Lemma zeqb_spec : forall a b, zeqb a b = true <-> a = b.
Proof.
  intros [|x|] [|y|]; simpl; split; intro H; try discriminate; try congruence; auto.
  - apply Z.eqb_eq in H. subst. reflexivity.
  - apply Z.eqb_eq. congruence.
Qed.

Lemma zle_refl : forall a, zle a a.
Proof. intros [|x|]; simpl; auto; lia. Qed.

Lemma zle_trans : forall a b c, zle a b -> zle b c -> zle a c.
Proof. intros [|x|] [|y|] [|z|]; simpl; auto; try tauto; lia. Qed.

Lemma zle_antisym : forall a b, zle a b -> zle b a -> a = b.
Proof. intros [|x|] [|y|]; simpl; try tauto; intros; f_equal; lia. Qed.

Lemma zle_total : forall a b, zle a b \/ zle b a.
Proof. intros [|x|] [|y|]; simpl; auto; lia. Qed.

Lemma zlt_le : forall a b, zlt a b -> zle a b.
Proof. intros a b H. destruct (zle_total a b); auto. contradiction. Qed.

Lemma zle_dec : forall a b, {zle a b} + {~ zle a b}.
Proof. intros a b. destruct (zleb a b) eqn:E; [left|right]; [apply zleb_spec|apply zleb_false]; auto. Qed.

Lemma zle_NInf : forall a, zle NInf a.
Proof. intros; simpl; auto. Qed.

Lemma zle_PInf : forall a, zle a PInf.
Proof. intros [|x|]; simpl; auto. Qed.

Lemma zneg_involutive : forall a, zneg (zneg a) = a.
Proof. intros [|x|]; simpl; auto. f_equal. lia. Qed.

Lemma zle_neg : forall a b, zle (zneg a) (zneg b) <-> zle b a.
Proof. intros [|x|] [|y|]; simpl; try tauto; lia. Qed.

Lemma zmin_le_l : forall a b, zle (zmin a b) a.
Proof. intros. zcrush. Qed.
Lemma zmin_le_r : forall a b, zle (zmin a b) b.
Proof. intros. zcrush. Qed.
Lemma zmax_ge_l : forall a b, zle a (zmax a b).
Proof. intros. zcrush. Qed.
Lemma zmax_ge_r : forall a b, zle b (zmax a b).
Proof. intros. zcrush. Qed.
Lemma zle_min : forall a b c, zle c (zmin a b) <-> zle c a /\ zle c b.
Proof. intros. zcrush. Qed.
Lemma zmax_le : forall a b c, zle (zmax a b) c <-> zle a c /\ zle b c.
Proof. intros. zcrush. Qed.
Lemma zmin_le : forall a b c, zle (zmin a b) c <-> zle a c \/ zle b c.
Proof. intros. zcrush. Qed.
Lemma zle_max : forall a b c, zle c (zmax a b) <-> zle c a \/ zle c b.
Proof. intros. zcrush. Qed.

(** Infimum and supremum of sets of extended integers (Z^infty is a
    complete lattice).  They are defined with the classical epsilon
    operator. *)
Definition is_zsup (T : Zinf -> Prop) (s : Zinf) : Prop :=
  (forall t, T t -> zle t s) /\ (forall s', (forall t, T t -> zle t s') -> zle s s').
Definition is_zinf (T : Zinf -> Prop) (s : Zinf) : Prop :=
  (forall t, T t -> zle s t) /\ (forall s', (forall t, T t -> zle s' t) -> zle s' s).

Lemma Z_max_exists : forall (S : Z -> Prop) m b,
  S m -> (forall x, S x -> x <= b) -> exists M, S M /\ forall x, S x -> x <= M.
Proof.
  intros S m b Hm Hb.
  assert (H : forall n : nat, forall m, S m -> (Z.to_nat (b - m) <= n)%nat ->
              exists M, S M /\ forall x, S x -> x <= M).
  { induction n as [|n IH]; intros m' Hm' Hn.
    - exists m'. split; auto. intros x Hx. specialize (Hb x Hx). lia.
    - destruct (classic (exists x, S x /\ m' < x)) as [[x [Hx Hlt]]|Hno].
      + apply (IH x Hx). pose proof (Hb x Hx). lia.
      + exists m'. split; auto. intros x Hx. destruct (Z_le_gt_dec x m'); auto.
        exfalso. apply Hno. exists x. split; auto. lia. }
  apply (H (Z.to_nat (b - m)) m Hm). lia.
Qed.

Lemma zsup_exists : forall T, exists s, is_zsup T s.
Proof.
  intros T.
  destruct (classic (T PInf)) as [HP|HP].
  { exists PInf. split; [intros; apply zle_PInf|]. intros s' Hs'. apply Hs'. exact HP. }
  destruct (classic (exists x, T (Fin x))) as [[m Hm]|HF].
  - destruct (classic (exists b, forall x, T (Fin x) -> x <= b)) as [[b Hb]|Hub].
    + destruct (Z_max_exists (fun x => T (Fin x)) m b Hm Hb) as [M [HM HMmax]].
      exists (Fin M). split.
      * intros [|x|] Ht; simpl; auto.
      * intros s' Hs'. apply Hs'. exact HM.
    + exists PInf. split; [intros; apply zle_PInf|].
      intros [|c|] Hs'; simpl; auto.
      * specialize (Hs' _ Hm). simpl in Hs'. exact Hs'.
      * exfalso. apply Hub. exists c. intros x Hx. specialize (Hs' _ Hx). simpl in Hs'. exact Hs'.
  - exists NInf. split.
    + intros [|x|] Ht; simpl; auto. apply HF. exists x. exact Ht.
    + intros; simpl; auto.
Qed.

Lemma zinf_exists : forall T, exists s, is_zinf T s.
Proof.
  intros T. destruct (zsup_exists (fun t => T (zneg t))) as [s [H1 H2]].
  exists (zneg s). split.
  - intros t Ht. rewrite <- (zneg_involutive t). apply zle_neg. apply H1.
    rewrite zneg_involutive. exact Ht.
  - intros s' Hs'. rewrite <- (zneg_involutive s'). apply zle_neg. apply H2.
    intros t Ht. rewrite <- (zneg_involutive t) at 1. apply zle_neg. apply Hs'. exact Ht.
Qed.

Definition zsup (T : Zinf -> Prop) : Zinf := epsilon (inhabits NInf) (is_zsup T).
Definition zinf (T : Zinf -> Prop) : Zinf := epsilon (inhabits NInf) (is_zinf T).

Lemma zsup_spec : forall T, is_zsup T (zsup T).
Proof. intros. unfold zsup. apply epsilon_spec. apply zsup_exists. Qed.
Lemma zinf_spec : forall T, is_zinf T (zinf T).
Proof. intros. unfold zinf. apply epsilon_spec. apply zinf_exists. Qed.

(* ======================================================================= *)
(** * Intervals (Section 3)                                                *)
(* ======================================================================= *)

Definition itv : Type := (Zinf * Zinf)%type.

(** [isbot([l,u]) = l > u \/ l = infty \/ u = -infty] *)
Definition isbot (i : itv) : Prop := zlt (snd i) (fst i) \/ fst i = PInf \/ snd i = NInf.
Definition isbotb (i : itv) : bool :=
  zltb (snd i) (fst i) || zeqb (fst i) PInf || zeqb (snd i) NInf.

(** Concretization [gamma_i([l,u]) = {v in Z | l <= v <= u}]. *)
Definition mem (v : Z) (i : itv) : Prop := zle (fst i) (Fin v) /\ zle (Fin v) (snd i).
Definition gamma_i (i : itv) : Z -> Prop := fun v => mem v i.

Definition itop : itv := (NInf, PInf).
Definition ibot : itv := (PInf, NInf).

Lemma isbotb_spec : forall i, isbotb i = true <-> isbot i.
Proof.
  intros [l u]. unfold isbotb, isbot. simpl.
  rewrite !orb_true_iff, zltb_spec, !zeqb_spec. tauto.
Qed.

Lemma isbotb_false : forall i, isbotb i = false <-> ~ isbot i.
Proof. intros i. rewrite <- isbotb_spec. destruct (isbotb i); split; congruence. Qed.

Lemma isbot_dec : forall i, {isbot i} + {~ isbot i}.
Proof. intros i. destruct (isbotb i) eqn:E; [left|right]; [apply isbotb_spec|apply isbotb_false]; auto. Qed.

Lemma isbot_empty : forall i, isbot i <-> forall v, ~ mem v i.
Proof.
  intros [l u]. unfold isbot, mem. simpl. split.
  - intros H v [H1 H2]. destruct H as [H|[H|H]]; subst; simpl in *; auto.
    apply H. eapply zle_trans; eauto.
  - intros H. destruct l as [|a|], u as [|b|]; auto.
    + exfalso. apply (H b). simpl. lia.
    + exfalso. apply (H 0). simpl. auto.
    + destruct (Z_le_gt_dec a b).
      * exfalso. apply (H a). simpl. lia.
      * left. unfold zlt. simpl. lia.
    + exfalso. apply (H a). simpl. lia.
Qed.

Lemma nonbot_mem : forall i, ~ isbot i -> exists v, mem v i.
Proof.
  intros i H. apply NNPP. intro H'. apply H. apply isbot_empty. intros v Hv. apply H'. exists v. exact Hv.
Qed.

Lemma mem_nonbot : forall v i, mem v i -> ~ isbot i.
Proof. intros v i Hv Hb. apply (proj1 (isbot_empty i) Hb v Hv). Qed.

Lemma isbot_nomem : forall v i, isbot i -> mem v i -> False.
Proof. intros v i Hb Hv. apply (mem_nonbot v i Hv Hb). Qed.

(** Elements of a non-empty interval below/above a bound. *)
Lemma itv_below : forall i n, ~ isbot i -> zlt (fst i) (Fin n) -> exists v, mem v i /\ v < n.
Proof.
  intros [l u] n Hnb Hlt. unfold isbot, zlt in *. simpl in *.
  destruct l as [|a|], u as [|b|]; simpl in *; try (exfalso; apply Hnb; auto; fail).
  - exists (Z.min b (n - 1)). unfold mem. simpl. lia.
  - exists (n - 1). unfold mem. simpl. lia.
  - exists a. unfold mem. simpl.
    assert (a <= b) by (destruct (Z_le_gt_dec a b); auto; exfalso; apply Hnb; left; lia). lia.
  - exists a. unfold mem. simpl. lia.
Qed.

Lemma itv_above : forall i n, ~ isbot i -> zlt (Fin n) (snd i) -> exists v, mem v i /\ n < v.
Proof.
  intros [l u] n Hnb Hlt. unfold isbot, zlt in *. simpl in *.
  destruct l as [|a|], u as [|b|]; simpl in *; try (exfalso; apply Hnb; auto; fail).
  - exists b. unfold mem. simpl. lia.
  - exists (n + 1). unfold mem. simpl. lia.
  - exists b. unfold mem. simpl.
    assert (a <= b) by (destruct (Z_le_gt_dec a b); auto; exfalso; apply Hnb; left; lia). lia.
  - exists (Z.max a (n + 1)). unfold mem. simpl. lia.
Qed.

(** ** The lattice [<I, preceq, curlyvee, curlywedge>] *)
Definition preceq (i j : itv) : Prop := zle (fst j) (fst i) /\ zle (snd i) (snd j).
Definition curlyvee (i j : itv) : itv := (zmin (fst i) (fst j), zmax (snd i) (snd j)).
Definition curlywedge (i j : itv) : itv := (zmax (fst i) (fst j), zmin (snd i) (snd j)).

(** ** [autorocq 7] [<I, preceq, curlyvee, curlywedge>] is a lattice. *)
Theorem I_lattice : lattice_mod preceq eq curlyvee curlywedge.
Proof.
  assert (Hpo : partial_order_mod preceq eq).
  { split; [auto|split; [auto|split; [intros; congruence|split]]].
    - split.
      + intros i. split; apply zle_refl.
      + intros i j k [H1 H2] [H3 H4]. split; eapply zle_trans; eauto.
    - intros [a b] [c d]. split.
      + intros E. inversion E; subst. split; split; apply zle_refl.
      + intros [[H1 H2] [H3 H4]]. simpl in *. f_equal; apply zle_antisym; auto. }
  assert (Hj : forall a b, is_lub preceq (pair_set a b) (curlyvee a b)).
  { intros [a b] [c d]. unfold is_lub, is_ub, preceq, pair_set. simpl. split.
    - intros [e f] [E|E]; inversion E; subst; simpl;
      split; auto using zmin_le_l, zmin_le_r, zmax_ge_l, zmax_ge_r.
    - intros [e f] H. simpl.
      destruct (H (a, b) (or_introl eq_refl)) as [H1 H2].
      destruct (H (c, d) (or_intror eq_refl)) as [H3 H4]. simpl in *.
      split; [apply zle_min|apply zmax_le]; auto. }
  assert (Hm : forall a b, is_glb preceq (pair_set a b) (curlywedge a b)).
  { intros [a b] [c d]. unfold is_glb, is_lb, preceq, pair_set. simpl. split.
    - intros [e f] [E|E]; inversion E; subst; simpl;
      split; auto using zmin_le_l, zmin_le_r, zmax_ge_l, zmax_ge_r.
    - intros [e f] H. simpl.
      destruct (H (a, b) (or_introl eq_refl)) as [H1 H2].
      destruct (H (c, d) (or_intror eq_refl)) as [H3 H4]. simpl in *.
      split; [apply zmax_le|apply zle_min]; auto. }
  split; [exact Hpo|split; [exact Hj|split; [exact Hm|]]].
  split; intros; subst; reflexivity.
Qed.

(** ** The lattice [I~ = <I/~, sqle, sqjoin, sqmeet>] *)
Definition isim (i j : itv) : Prop := (isbot i /\ isbot j) \/ i = j.
Definition sqle (i j : itv) : Prop := isbot i \/ preceq i j.
Definition sqjoin (i j : itv) : itv :=
  if isbotb i then j else if isbotb j then i else curlyvee i j.
Definition sqmeet (i j : itv) : itv := curlywedge i j.

Lemma mem_meet : forall v i j, mem v (sqmeet i j) <-> mem v i /\ mem v j.
Proof.
  intros v [a b] [c d]. unfold mem, sqmeet, curlywedge. simpl.
  rewrite zmax_le, zle_min. tauto.
Qed.

(** The order of [I~] coincides with inclusion of concretizations. *)
Lemma sqle_sub : forall i j, sqle i j <-> (forall v, mem v i -> mem v j).
Proof.
  intros i j. split.
  - intros [H|[H1 H2]] v Hv.
    + exfalso. apply (isbot_nomem v i H Hv).
    + destruct Hv as [Hv1 Hv2]. split; eapply zle_trans; eauto.
  - intros H. destruct (isbot_dec i) as [Hb|Hnb]; [left; exact Hb|right].
    destruct (nonbot_mem i Hnb) as [w Hw].
    split.
    + destruct (zle_dec (fst j) (fst i)) as [Hle|Hnle]; [exact Hle|exfalso].
      destruct (fst j) as [|c|] eqn:Ej.
      * apply Hnle. simpl. auto.
      * destruct (itv_below i c Hnb Hnle) as [v [Hv Hlt]].
        destruct (H v Hv) as [Hv1 _]. rewrite Ej in Hv1. simpl in Hv1. lia.
      * destruct (H w Hw) as [Hw1 _]. rewrite Ej in Hw1. simpl in Hw1. exact Hw1.
    + destruct (zle_dec (snd i) (snd j)) as [Hle|Hnle]; [exact Hle|exfalso].
      destruct (snd j) as [|c|] eqn:Ej.
      * destruct (H w Hw) as [_ Hw2]. rewrite Ej in Hw2. simpl in Hw2. exact Hw2.
      * destruct (itv_above i c Hnb Hnle) as [v [Hv Hlt]].
        destruct (H v Hv) as [_ Hv2]. rewrite Ej in Hv2. simpl in Hv2. lia.
      * apply Hnle. apply zle_PInf.
Qed.

Lemma sqle_refl : forall i, sqle i i.
Proof. intros i. apply sqle_sub. auto. Qed.

Lemma sqle_trans : forall i j k, sqle i j -> sqle j k -> sqle i k.
Proof. intros i j k H1 H2. rewrite sqle_sub in *. auto. Qed.

Lemma sqle_bot : forall i j, sqle i j -> isbot j -> isbot i.
Proof.
  intros i j H Hj. rewrite sqle_sub in H. apply isbot_empty. intros v Hv.
  apply (isbot_nomem v j Hj). auto.
Qed.

Lemma sqle_nonbot_preceq : forall i j, sqle i j -> ~ isbot i -> preceq i j.
Proof. intros i j [H|H] Hnb; [contradiction|exact H]. Qed.

Lemma isim_sqle : forall i j, isim i j <-> sqle i j /\ sqle j i.
Proof.
  intros i j. split.
  - intros [[H1 H2]| ->]; [split; left; auto|split; apply sqle_refl].
  - intros [H1 H2].
    destruct (isbot_dec i) as [Hb|Hnb].
    + left. split; auto. eapply sqle_bot; eauto.
    + right. assert (Hnbj : ~ isbot j) by (intro Hj; apply Hnb; eapply sqle_bot; eauto).
      destruct (sqle_nonbot_preceq _ _ H1 Hnb) as [A1 A2].
      destruct (sqle_nonbot_preceq _ _ H2 Hnbj) as [A3 A4].
      destruct i as [a b], j as [c d]. simpl in *. f_equal; apply zle_antisym; auto.
Qed.

Lemma isim_equiv : (forall a, isim a a) /\ (forall a b, isim a b -> isim b a) /\
  (forall a b c, isim a b -> isim b c -> isim a c).
Proof.
  split; [|split].
  - intros a. right. reflexivity.
  - intros a b [[H1 H2]|H]; [left; auto|right; auto].
  - intros a b c H1 H2. apply isim_sqle in H1. apply isim_sqle in H2. apply isim_sqle.
    destruct H1, H2. split; eapply sqle_trans; eauto.
Qed.

Lemma Itilde_po : partial_order_mod sqle isim.
Proof.
  destruct isim_equiv as (r & s & t).
  split; [exact r|split; [exact s|split; [exact t|split]]].
  - split; [exact sqle_refl|exact sqle_trans].
  - exact isim_sqle.
Qed.

Lemma sqjoin_lub : forall a b, is_lub sqle (pair_set a b) (sqjoin a b).
Proof.
  intros a b. unfold sqjoin. split.
  - intros c [->| ->].
    + destruct (isbot_dec a) as [Ha|Ha]; [left; auto|].
      rewrite (proj2 (isbotb_false a) Ha).
      destruct (isbotb b) eqn:Eb; [apply sqle_refl|].
      right. destruct a, b. split; simpl; auto using zmin_le_l, zmax_ge_l.
    + destruct (isbot_dec b) as [Hb|Hb]; [left; auto|].
      destruct (isbotb a) eqn:Ea; [apply sqle_refl|].
      rewrite (proj2 (isbotb_false b) Hb).
      right. destruct a, b. split; simpl; auto using zmin_le_r, zmax_ge_r.
  - intros k Hk. unfold is_ub, pair_set in Hk.
    pose proof (Hk a (or_introl eq_refl)) as Ha. pose proof (Hk b (or_intror eq_refl)) as Hb.
    destruct (isbotb a) eqn:Ea; [exact Hb|].
    destruct (isbotb b) eqn:Eb; [exact Ha|].
    apply isbotb_false in Ea. apply isbotb_false in Eb.
    right. destruct (sqle_nonbot_preceq _ _ Ha Ea) as [A1 A2].
    destruct (sqle_nonbot_preceq _ _ Hb Eb) as [B1 B2].
    destruct a, b. unfold curlyvee. split; simpl in *; [apply zle_min|apply zmax_le]; auto.
Qed.

Lemma sqmeet_glb : forall a b, is_glb sqle (pair_set a b) (sqmeet a b).
Proof.
  intros a b. split.
  - intros c [->| ->]; apply sqle_sub; intros v Hv; apply mem_meet in Hv; tauto.
  - intros k Hk. unfold is_lb, pair_set in Hk.
    pose proof (Hk a (or_introl eq_refl)) as Ha. pose proof (Hk b (or_intror eq_refl)) as Hb.
    rewrite sqle_sub in *. intros v Hv. apply mem_meet. auto.
Qed.

(** Lower and upper bounds of a set of integers ([inf] and [sup]). *)
Definition img (S : Z -> Prop) : Zinf -> Prop := fun t => exists v, S v /\ t = Fin v.

(** [alpha_i(S) = [inf S, sup S]] *)
Definition alpha_i (S : Z -> Prop) : itv := (zinf (img S), zsup (img S)).

(** Least upper bound and greatest lower bound of an arbitrary set of
    intervals. *)
Definition lubT (T : itv -> Prop) : itv :=
  (zinf (fun t => exists i, T i /\ ~ isbot i /\ t = fst i),
   zsup (fun t => exists i, T i /\ ~ isbot i /\ t = snd i)).
Definition glbT (T : itv -> Prop) : itv :=
  (zsup (fun t => exists i, T i /\ t = fst i),
   zinf (fun t => exists i, T i /\ t = snd i)).

Lemma lubT_spec : forall T, is_lub sqle T (lubT T).
Proof.
  intros S. split.
  - intros i Hi. destruct (isbot_dec i) as [Hb|Hnb]; [left; exact Hb|right].
    split; simpl.
    + apply (proj1 (zinf_spec _)). exists i. auto.
    + apply (proj1 (zsup_spec _)). exists i. auto.
  - intros k Hk. right. split; simpl.
    + apply (proj2 (zinf_spec _)). intros t [i [Hi [Hnb ->]]].
      apply (sqle_nonbot_preceq _ _ (Hk i Hi) Hnb).
    + apply (proj2 (zsup_spec _)). intros t [i [Hi [Hnb ->]]].
      apply (sqle_nonbot_preceq _ _ (Hk i Hi) Hnb).
Qed.

Lemma glbT_spec : forall T, is_glb sqle T (glbT T).
Proof.
  intros S. split.
  - intros i Hi. right. split; simpl.
    + apply (proj1 (zsup_spec _)). exists i. auto.
    + apply (proj1 (zinf_spec _)). exists i. auto.
  - intros k Hk. destruct (isbot_dec k) as [Hb|Hnb]; [left; exact Hb|right].
    split; simpl.
    + apply (proj2 (zsup_spec _)). intros t [i [Hi ->]].
      apply (sqle_nonbot_preceq _ _ (Hk i Hi) Hnb).
    + apply (proj2 (zinf_spec _)). intros t [i [Hi ->]].
      apply (sqle_nonbot_preceq _ _ (Hk i Hi) Hnb).
Qed.

(** ** [autorocq 8] [I~] is a complete lattice, with top [[-oo,oo]] and
    bottom [[oo,-oo]]. *)
Theorem Itilde_complete_lattice :
  lattice_mod sqle isim sqjoin sqmeet /\ complete_lattice_mod sqle isim /\
  (forall i, sqle i itop) /\ (forall i, sqle ibot i).
Proof.
  split; [|split; [|split]].
  - split; [exact Itilde_po|split; [exact sqjoin_lub|split; [exact sqmeet_glb|split]]].
    + apply (lub_respects_sim sqle); [exact Itilde_po|exact sqjoin_lub].
    + apply (glb_respects_sim sqle); [exact Itilde_po|exact sqmeet_glb].
  - split; [exact Itilde_po|split].
    + intros S. exists (lubT S). apply lubT_spec.
    + intros S. exists (glbT S). apply glbT_spec.
  - intros i. apply sqle_sub. intros v _. split; simpl; auto.
  - intros i. left. right. left. reflexivity.
Qed.

Definition zsubset (S S' : Z -> Prop) : Prop := forall v, S v -> S' v.

Lemma alpha_i_mem : forall S v, S v -> mem v (alpha_i S).
Proof.
  intros S v Hv. split; simpl.
  - apply (proj1 (zinf_spec _)). exists v. auto.
  - apply (proj1 (zsup_spec _)). exists v. auto.
Qed.

(** ** [autorocq 9] [<alpha_i, gamma_i>] is a Galois connection between
    [P(Z)] and [I~]. *)
Theorem galois_i : galois zsubset sqle alpha_i gamma_i.
Proof.
  intros S i. split.
  - intros H v Hv. apply (proj1 (sqle_sub _ _) H). apply alpha_i_mem. exact Hv.
  - intros H. right. split; simpl.
    + apply (proj2 (zinf_spec _)). intros t [v [Hv ->]]. apply (H v Hv).
    + apply (proj2 (zsup_spec _)). intros t [v [Hv ->]]. apply (H v Hv).
Qed.

(** Characterization of [alpha_i S]: [l] and [u] bound [S] and are
    reached (or approached when infinite) by elements of [S]. *)
Definition reach_lo (S : Z -> Prop) (l : Zinf) : Prop :=
  forall n, zlt l (Fin n) -> exists v, S v /\ v < n.
Definition reach_hi (S : Z -> Prop) (u : Zinf) : Prop :=
  forall n, zlt (Fin n) u -> exists v, S v /\ n < v.

Lemma alpha_i_eq : forall S l u,
  (forall v, S v -> mem v (l, u)) -> reach_lo S l -> reach_hi S u -> alpha_i S = (l, u).
Proof.
  intros S l u Hb Hlo Hhi. unfold alpha_i. f_equal.
  - apply zle_antisym.
    + destruct (zle_dec (zinf (img S)) l) as [H|H]; [exact H|exfalso].
      destruct (zinf (img S)) as [|c|] eqn:E.
      * apply H. simpl. auto.
      * destruct (Hlo c H) as [v [Hv Hlt]].
        pose proof (proj1 (zinf_spec (img S)) (Fin v) (ex_intro _ v (conj Hv eq_refl))) as Hi.
        rewrite E in Hi. simpl in Hi. lia.
      * destruct l as [|a|].
        -- destruct (Hlo 0) as [v [Hv _]]; [unfold zlt; simpl; auto|].
           pose proof (proj1 (zinf_spec (img S)) (Fin v) (ex_intro _ v (conj Hv eq_refl))) as Hi.
           rewrite E in Hi. simpl in Hi. exact Hi.
        -- destruct (Hlo (a + 1)) as [v [Hv _]]; [unfold zlt; simpl; lia|].
           pose proof (proj1 (zinf_spec (img S)) (Fin v) (ex_intro _ v (conj Hv eq_refl))) as Hi.
           rewrite E in Hi. simpl in Hi. exact Hi.
        -- apply H. apply zle_PInf.
    + apply (proj2 (zinf_spec _)). intros t [v [Hv ->]]. apply (Hb v Hv).
  - apply zle_antisym.
    + apply (proj2 (zsup_spec _)). intros t [v [Hv ->]]. apply (Hb v Hv).
    + destruct (zle_dec u (zsup (img S))) as [H|H]; [exact H|exfalso].
      destruct (zsup (img S)) as [|c|] eqn:E.
      * destruct u as [|a|].
        -- apply H. simpl. auto.
        -- destruct (Hhi (a - 1)) as [v [Hv _]]; [unfold zlt; simpl; lia|].
           pose proof (proj1 (zsup_spec (img S)) (Fin v) (ex_intro _ v (conj Hv eq_refl))) as Hi.
           rewrite E in Hi. simpl in Hi. exact Hi.
        -- destruct (Hhi 0) as [v [Hv _]]; [unfold zlt; simpl; auto|].
           pose proof (proj1 (zsup_spec (img S)) (Fin v) (ex_intro _ v (conj Hv eq_refl))) as Hi.
           rewrite E in Hi. simpl in Hi. exact Hi.
      * destruct (Hhi c H) as [v [Hv Hlt]].
        pose proof (proj1 (zsup_spec (img S)) (Fin v) (ex_intro _ v (conj Hv eq_refl))) as Hi.
        rewrite E in Hi. simpl in Hi. lia.
      * apply H. apply zle_PInf.
Qed.

Lemma alpha_gamma_i : forall i, ~ isbot i -> alpha_i (gamma_i i) = i.
Proof.
  intros [l u] Hnb. apply alpha_i_eq.
  - intros v Hv. exact Hv.
  - intros n Hn. apply (itv_below (l, u) n Hnb Hn).
  - intros n Hn. apply (itv_above (l, u) n Hnb Hn).
Qed.

Lemma alpha_i_empty : forall S, (forall v, ~ S v) -> isbot (alpha_i S).
Proof.
  intros S H. right. left. unfold alpha_i. simpl.
  apply zle_antisym; [apply zle_PInf|].
  apply (proj2 (zinf_spec _)). intros t [v [Hv _]]. exfalso. apply (H v Hv).
Qed.

Lemma alpha_i_nonbot : forall S v, S v -> ~ isbot (alpha_i S).
Proof. intros S v Hv. apply (mem_nonbot v). apply alpha_i_mem. exact Hv. Qed.

Lemma alpha_i_lower : forall S l, (forall v, S v -> zle l (Fin v)) -> zle l (fst (alpha_i S)).
Proof. intros S l H. simpl. apply (proj2 (zinf_spec _)). intros t [v [Hv ->]]. auto. Qed.

Lemma alpha_i_upper : forall S u, (forall v, S v -> zle (Fin v) u) -> zle (snd (alpha_i S)) u.
Proof. intros S u H. simpl. apply (proj2 (zsup_spec _)). intros t [v [Hv ->]]. auto. Qed.

Lemma alpha_i_reach_lo : forall S, reach_lo S (fst (alpha_i S)).
Proof.
  intros S n Hn. apply NNPP. intro H. apply Hn. apply alpha_i_lower.
  intros v Hv. simpl. destruct (Z_le_gt_dec n v); auto. exfalso. apply H. exists v. split; auto. lia.
Qed.

Lemma alpha_i_reach_hi : forall S, reach_hi S (snd (alpha_i S)).
Proof.
  intros S n Hn. apply NNPP. intro H. apply Hn. apply alpha_i_upper.
  intros v Hv. simpl. destruct (Z_le_gt_dec v n); auto. exfalso. apply H. exists v. split; auto. lia.
Qed.

Lemma alpha_i_ext : forall S S', (forall v, S v <-> S' v) -> alpha_i S = alpha_i S'.
Proof.
  intros S S' H. symmetry. destruct (alpha_i S) as [l u] eqn:E. apply alpha_i_eq.
  - intros v Hv. rewrite <- E. apply alpha_i_mem. apply H. exact Hv.
  - intros n Hn. destruct (alpha_i_reach_lo S n) as [v [Hv Hlt]]; [rewrite E; exact Hn|].
    exists v. split; auto. apply H. exact Hv.
  - intros n Hn. destruct (alpha_i_reach_hi S n) as [v [Hv Hlt]]; [rewrite E; exact Hn|].
    exists v. split; auto. apply H. exact Hv.
Qed.

Lemma alpha_i_mono : forall S S', (forall v, S v -> S' v) -> sqle (alpha_i S) (alpha_i S').
Proof.
  intros S S' H. apply galois_i. intros v Hv. apply alpha_i_mem. auto.
Qed.

(** Two non-empty intervals that overlap have a common element. *)
Lemma inter_nonempty : forall i j, ~ isbot i -> ~ isbot j ->
  zle (fst i) (snd j) -> zle (fst j) (snd i) -> exists v, mem v i /\ mem v j.
Proof.
  intros i j Hi Hj H1 H2.
  assert (Hm : ~ isbot (sqmeet i j)).
  { destruct i as [a b], j as [c d]. unfold isbot, sqmeet, curlywedge, zlt in *. simpl in *.
    intros [H|[H|H]].
    - apply H. apply zle_min. split; apply zmax_le; split; auto;
      apply NNPP; intro Hn; apply Hi + apply Hj; left; exact Hn.
    - unfold zmax in H. destruct (zleb a c); subst; auto.
    - unfold zmin in H. destruct (zleb b d); subst; auto. }
  destruct (nonbot_mem _ Hm) as [v Hv]. apply mem_meet in Hv. exists v. exact Hv.
Qed.

(* ======================================================================= *)
(** * Interval arithmetic (Figure 1-II)                                    *)
(* ======================================================================= *)

(** [v notin [a,b] = a > v \/ b < v] *)
Definition znotin (v : Z) (i : itv) : bool := zltb (Fin v) (fst i) || zltb (snd i) (Fin v).

Definition neqzero (i : itv) : itv :=
  (if zeqb (fst i) (Fin 0) then Fin 1 else fst i,
   if zeqb (snd i) (Fin 0) then Fin (-1) else snd i).

Definition ineg (i : itv) : itv := (zneg (snd i), zneg (fst i)).
Definition iadd (i j : itv) : itv := (zadd (fst i) (fst j), zadd (snd i) (snd j)).
Definition isub (i j : itv) : itv := (zsub (fst i) (snd j), zsub (snd i) (fst j)).

Definition zmin4 (a b c d : Zinf) : Zinf := zmin a (zmin b (zmin c d)).
Definition zmax4 (a b c d : Zinf) : Zinf := zmax a (zmax b (zmax c d)).

Definition imul (i j : itv) : itv :=
  (zmin4 (zmul (fst i) (fst j)) (zmul (fst i) (snd j)) (zmul (snd i) (fst j)) (zmul (snd i) (snd j)),
   zmax4 (zmul (fst i) (fst j)) (zmul (fst i) (snd j)) (zmul (snd i) (fst j)) (zmul (snd i) (snd j))).

Lemma znotin_spec : forall v i, znotin v i = true <-> ~ mem v i.
Proof.
  intros v [a b]. unfold znotin, mem. simpl. rewrite orb_true_iff, !zltb_spec. unfold zlt.
  split.
  - intros [H|H] [H1 H2]; auto.
  - intros H. destruct (zle_dec a (Fin v)); [|left; auto]. right. intro. apply H. auto.
Qed.

Lemma ineg_mem : forall v i, mem v (ineg i) <-> mem (- v) i.
Proof.
  intros v [a b]. unfold mem, ineg. simpl. zcrush.
Qed.

Lemma ineg_involutive : forall i, ineg (ineg i) = i.
Proof. intros [a b]. unfold ineg. simpl. rewrite !zneg_involutive. reflexivity. Qed.

Lemma ineg_isbot : forall i, isbot (ineg i) <-> isbot i.
Proof.
  intros i. rewrite !isbot_empty. split; intros H v Hv.
  - apply (H (- v)). apply ineg_mem. rewrite Z.opp_involutive. exact Hv.
  - apply (H (- v)). apply ineg_mem. exact Hv.
Qed.

Lemma zsub_zadd : forall a b, zsub a b = zadd a (zneg b).
Proof. intros [|x|] [|y|]; reflexivity. Qed.

Lemma isub_iadd : forall i j, isub i j = iadd i (ineg j).
Proof. intros [a b] [c d]. unfold isub, iadd, ineg. simpl. rewrite !zsub_zadd. reflexivity. Qed.

Lemma nonbot_iff : forall l u, ~ isbot (l, u) <-> zle l u /\ l <> PInf /\ u <> NInf.
Proof.
  intros l u. unfold isbot, zlt. simpl. split.
  - intros H. split; [apply NNPP; intro; apply H; left; auto|split; intro; apply H; auto].
  - intros (H1 & H2 & H3) [H|[H|H]]; auto.
Qed.

Ltac zfin := zunfold; zdestr; zsimp; repeat split;
  try congruence; try tauto; try lia.

Lemma iadd_exact : forall i j v, ~ isbot i -> ~ isbot j ->
  (mem v (iadd i j) <-> exists a b, mem a i /\ mem b j /\ v = a + b).
Proof.
  intros [l1 u1] [l2 u2] v Hi Hj.
  pose proof (proj1 (nonbot_iff _ _) Hi) as (Hi1 & Hi2 & Hi3).
  pose proof (proj1 (nonbot_iff _ _) Hj) as (Hj1 & Hj2 & Hj3).
  unfold mem, iadd. simpl. split.
  - intros [Hv1 Hv2].
    destruct (inter_nonempty (zsub (Fin v) u1, zsub (Fin v) l1) (l2, u2)) as [b [[Hb1 Hb2] [Hb3 Hb4]]].
    + apply nonbot_iff. clear Hv1 Hv2 Hj1 Hj2 Hj3 Hi Hj. zfin.
    + exact Hj.
    + simpl. clear Hi Hj Hv1. zfin.
    + simpl. clear Hi Hj Hv2. zfin.
    + simpl in *. exists (v - b), b. clear Hi Hj Hv1 Hv2. zfin.
  - intros [a [b [[Ha1 Ha2] [[Hb1 Hb2] ->]]]]. clear Hi Hj. zfin.
Qed.

Lemma isub_exact : forall i j v, ~ isbot i -> ~ isbot j ->
  (mem v (isub i j) <-> exists a b, mem a i /\ mem b j /\ v = a - b).
Proof.
  intros i j v Hi Hj. rewrite isub_iadd, iadd_exact; auto; [|rewrite ineg_isbot; auto].
  split.
  - intros [a [b [Ha [Hb ->]]]]. exists a, (- b). rewrite ineg_mem in Hb. split; auto. split; auto. lia.
  - intros [a [b [Ha [Hb ->]]]]. exists a, (- b). split; auto. split; [|lia].
    apply ineg_mem. rewrite Z.opp_involutive. exact Hb.
Qed.

(** Approaching an endpoint of an interval. *)
Definition approx (i : itv) (p : Zinf) : Prop :=
  match p with
  | Fin x => mem x i
  | NInf => forall n, exists a, mem a i /\ a < n
  | PInf => forall n, exists a, mem a i /\ n < a
  end.

Lemma approx_fst : forall i, ~ isbot i -> approx i (fst i).
Proof.
  intros i Hi. destruct (fst i) as [|x|] eqn:E; simpl.
  - intros n. apply itv_below; auto. rewrite E. unfold zlt. simpl. auto.
  - destruct (nonbot_mem i Hi) as [w [Hw1 Hw2]]. split; [rewrite E; simpl; lia|].
    rewrite E in Hw1. simpl in Hw1. eapply zle_trans; [|exact Hw2]. simpl. lia.
  - exfalso. apply Hi. right. left. exact E.
Qed.

Lemma approx_snd : forall i, ~ isbot i -> approx i (snd i).
Proof.
  intros i Hi. destruct (snd i) as [|x|] eqn:E; simpl.
  - exfalso. apply Hi. right. right. exact E.
  - destruct (nonbot_mem i Hi) as [w [Hw1 Hw2]]. split; [|rewrite E; simpl; lia].
    rewrite E in Hw2. simpl in Hw2. eapply zle_trans; [exact Hw1|]. simpl. lia.
  - intros n. apply itv_above; auto. rewrite E. unfold zlt. simpl. auto.
Qed.

Ltac zcrush_nia :=
  zunfold; zdestr; zsimp;
  try discriminate; try tauto; try (f_equal; nia); try nia.

Ltac zcrush_sign b :=
  zunfold; zdestr; zsimp;
  try discriminate; try tauto; destruct (Z.le_gt_cases 0 b); try nia.

Lemma zmul_comm : forall a b, zmul a b = zmul b a.
Proof.
  intros [|x|] [|y|]; unfold zmul, sgne, zltb; simpl; zbools; simpl; auto; f_equal; lia.
Qed.

Ltac inst_approx n :=
  repeat match goal with
  | H : forall m : Z, exists a : Z, mem a ?i /\ a < m |- _ =>
      let a1 := fresh "a" in let a2 := fresh "a" in
      destruct (H (Z.min n 0)) as [a1 [? ?]]; destruct (H (Z.min (- n) 0)) as [a2 [? ?]]; clear H
  | H : forall m : Z, exists a : Z, mem a ?i /\ m < a |- _ =>
      let a1 := fresh "a" in let a2 := fresh "a" in
      destruct (H (Z.max n 0)) as [a1 [? ?]]; destruct (H (Z.max (- n) 0)) as [a2 [? ?]]; clear H
  end.

Ltac corner_finish :=
  match goal with
  | Ha : mem ?a ?i, Hb : mem ?b ?j |- exists x y, mem x ?i /\ mem y ?j /\ _ =>
      exists a, b; split; [exact Ha|split; [exact Hb|nia]]
  end.

Lemma zmul_corner_lo : forall i j p q n, approx i p -> approx j q -> zlt (zmul p q) (Fin n) ->
  exists a b, mem a i /\ mem b j /\ a * b < n.
Proof.
  intros i j p q n Hp Hq Hlt.
  destruct p as [|x|], q as [|y|]; simpl in Hp, Hq; unfold zmul, sgne, zltb, zlt in Hlt; simpl in Hlt;
    zbools; simpl in Hlt; try (exfalso; apply Hlt; simpl; auto; fail); inst_approx n; corner_finish.
Qed.

Lemma zmul_corner_hi : forall i j p q n, approx i p -> approx j q -> zlt (Fin n) (zmul p q) ->
  exists a b, mem a i /\ mem b j /\ n < a * b.
Proof.
  intros i j p q n Hp Hq Hlt.
  destruct p as [|x|], q as [|y|]; simpl in Hp, Hq; unfold zmul, sgne, zltb, zlt in Hlt; simpl in Hlt;
    zbools; simpl in Hlt; try (exfalso; apply Hlt; simpl; auto; fail); inst_approx n; corner_finish.
Qed.

(** Bounds of a product by the products of the bounds (monotonicity of
    multiplication in each argument, extended to Z^infty). *)
Lemma zmul_lin_lo : forall p1 p2 a b, zle p1 (Fin a) -> zle (Fin a) p2 ->
  zle (zmin (zmul p1 (Fin b)) (zmul p2 (Fin b))) (Fin (a * b)).
Proof. intros. unfold zmul in *. zcrush_sign b. Qed.

Lemma zmul_lin_hi : forall p1 p2 a b, zle p1 (Fin a) -> zle (Fin a) p2 ->
  zle (Fin (a * b)) (zmax (zmul p1 (Fin b)) (zmul p2 (Fin b))).
Proof. intros. unfold zmul in *. zcrush_sign b. Qed.

Lemma zmul_lin2_lo : forall p q1 q2 b, zle q1 (Fin b) -> zle (Fin b) q2 ->
  zle (zmin (zmul p q1) (zmul p q2)) (zmul p (Fin b)).
Proof.
  intros p. unfold zmul. destruct p as [|x|]; intros; [| |];
  zunfold; zdestr; zsimp; try discriminate; try tauto; try nia;
  destruct (Z.le_gt_cases 0 x); nia.
Qed.

Lemma zmul_lin2_hi : forall p q1 q2 b, zle q1 (Fin b) -> zle (Fin b) q2 ->
  zle (zmul p (Fin b)) (zmax (zmul p q1) (zmul p q2)).
Proof.
  intros p. unfold zmul. destruct p as [|x|]; intros; [| |];
  zunfold; zdestr; zsimp; try discriminate; try tauto; try nia;
  destruct (Z.le_gt_cases 0 x); nia.
Qed.

Lemma imul_sound : forall i j a b, mem a i -> mem b j -> mem (a * b) (imul i j).
Proof.
  intros [l1 u1] [l2 u2] a b [Ha1 Ha2] [Hb1 Hb2]. unfold imul, mem, zmin4, zmax4. simpl in *.
  pose proof (zmul_lin_lo l1 u1 a b Ha1 Ha2) as L1.
  pose proof (zmul_lin_hi l1 u1 a b Ha1 Ha2) as U1.
  pose proof (zmul_lin2_lo l1 l2 u2 b Hb1 Hb2) as L2.
  pose proof (zmul_lin2_lo u1 l2 u2 b Hb1 Hb2) as L3.
  pose proof (zmul_lin2_hi l1 l2 u2 b Hb1 Hb2) as U2.
  pose proof (zmul_lin2_hi u1 l2 u2 b Hb1 Hb2) as U3.
  split.
  - apply zmin_le in L1. rewrite !zmin_le. apply zmin_le in L2. apply zmin_le in L3.
    destruct L1 as [L1|L1]; [destruct L2 as [L2|L2]|destruct L3 as [L3|L3]];
      eauto 6 using zle_trans.
  - apply zle_max in U1. rewrite !zle_max. apply zle_max in U2. apply zle_max in U3.
    destruct U1 as [U1|U1]; [destruct U2 as [U2|U2]|destruct U3 as [U3|U3]];
      eauto 6 using zle_trans.
Qed.

Lemma neqzero_sound : forall v i, mem v i -> v <> 0 -> mem v (neqzero i).
Proof. intros v [l u] [H1 H2] H0. unfold neqzero, mem in *. simpl in *. zfin. Qed.

Lemma neqzero_sub : forall v i, mem v (neqzero i) -> mem v i.
Proof. intros v [l u] [H1 H2]. unfold neqzero, mem in *. simpl in *. zfin. Qed.

Lemma neqzero_zero : forall i, mem 0 (neqzero i) -> mem 1 i.
Proof. intros [l u] [H1 H2]. unfold neqzero, mem in *. simpl in *. zfin. Qed.

Lemma neqzero_reach_lo : forall i w, mem w i -> w <> 0 ->
  reach_lo (fun v => mem v i /\ v <> 0) (fst (neqzero i)).
Proof.
  intros [l u] w [Hw1 Hw2] Hw0 n Hn. unfold neqzero in Hn. simpl in *.
  destruct l as [|a|].
  - destruct (itv_below (NInf, u) (Z.min n 0)) as [v [Hv Hlt]].
    + apply (mem_nonbot w). split; auto.
    + unfold zlt. simpl. auto.
    + exists v. split; [split; auto|]; lia.
  - unfold zlt in Hn; simpl in Hn, Hw1. destruct (Z.eqb_spec a 0) as [->|Ha]; simpl in Hn.
    + exists 1. split; [split; [split; simpl|]|]; try lia. eapply zle_trans; [|exact Hw2]. simpl; lia.
    + exists a. split; [split; [split; simpl|]|]; try lia. eapply zle_trans; [|exact Hw2]. simpl. lia.
  - simpl in Hw1. contradiction.
Qed.

Lemma neqzero_reach_hi : forall i w, mem w i -> w <> 0 ->
  reach_hi (fun v => mem v i /\ v <> 0) (snd (neqzero i)).
Proof.
  intros [l u] w [Hw1 Hw2] Hw0 n Hn. unfold neqzero in Hn. simpl in *.
  destruct u as [|b|].
  - simpl in Hw2. contradiction.
  - unfold zlt in Hn; simpl in Hn, Hw2. destruct (Z.eqb_spec b 0) as [->|Hb]; simpl in Hn.
    + exists (-1). split; [split; [split; simpl|]|]; try lia. eapply zle_trans; [exact Hw1|]. simpl; lia.
    + exists b. split; [split; [split; simpl|]|]; try lia. eapply zle_trans; [exact Hw1|]. simpl. lia.
  - destruct (itv_above (l, PInf) (Z.max n 0)) as [v [Hv Hlt]].
    + apply (mem_nonbot w). split; auto.
    + unfold zlt. simpl. auto.
    + exists v. split; [split; auto|]; lia.
Qed.

Lemma zmin_lt : forall a b c, zlt (zmin a b) c -> zlt a c \/ zlt b c.
Proof. intros. zcrush. Qed.
Lemma zmax_gt : forall a b c, zlt c (zmax a b) -> zlt c a \/ zlt c b.
Proof. intros. zcrush. Qed.

(** ** [autorocq 13] The interval operations compute the smallest interval
    containing all results of the corresponding operation on the elements
    of the (non-empty) input intervals.  We also prove the claims on
    [v notin [a,b]] and on [neqzero]. *)
Theorem interval_arith_best :
  (forall v i, znotin v i = true <-> ~ mem v i) /\
  (forall i, isim (neqzero i) (alpha_i (fun v => mem v i /\ v <> 0))) /\
  (forall i, ~ isbot i -> ineg i = alpha_i (fun v => exists a, mem a i /\ v = - a)) /\
  (forall i j, ~ isbot i -> ~ isbot j ->
     iadd i j = alpha_i (fun v => exists a b, mem a i /\ mem b j /\ v = a + b)) /\
  (forall i j, ~ isbot i -> ~ isbot j ->
     isub i j = alpha_i (fun v => exists a b, mem a i /\ mem b j /\ v = a - b)) /\
  (forall i j, ~ isbot i -> ~ isbot j ->
     imul i j = alpha_i (fun v => exists a b, mem a i /\ mem b j /\ v = a * b)).
Proof.
  split; [exact znotin_spec|split; [|split; [|split; [|split]]]].
  - (* neqzero *)
    intros i.
    destruct (classic (exists v, mem v i /\ v <> 0)) as [[w [Hw Hw0]]|Hno].
    + right. symmetry. destruct (neqzero i) as [l' u'] eqn:E. apply alpha_i_eq.
      * intros v [Hv Hv0]. rewrite <- E. apply neqzero_sound; auto.
      * pose proof (neqzero_reach_lo i w Hw Hw0) as R. rewrite E in R. exact R.
      * pose proof (neqzero_reach_hi i w Hw Hw0) as R. rewrite E in R. exact R.
    + left. split.
      * apply isbot_empty. intros v Hv. apply Hno.
        destruct (Z.eq_dec v 0) as [->|Hv0].
        -- exists 1. split; [apply neqzero_zero; exact Hv|lia].
        -- exists v. split; auto. apply neqzero_sub. exact Hv.
      * apply alpha_i_empty. intros v Hv. apply Hno. exists v. exact Hv.
  - (* neg *)
    intros i Hi. rewrite <- (alpha_gamma_i (ineg i)) by (rewrite ineg_isbot; auto).
    apply alpha_i_ext. intros v. unfold gamma_i. rewrite ineg_mem. split.
    + intros H. exists (- v). split; auto. lia.
    + intros [a [Ha ->]]. rewrite Z.opp_involutive. exact Ha.
  - (* add *)
    intros i j Hi Hj. destruct (nonbot_mem i Hi) as [a Ha]. destruct (nonbot_mem j Hj) as [b Hb].
    rewrite <- (alpha_gamma_i (iadd i j)).
    + apply alpha_i_ext. intros v. unfold gamma_i. apply iadd_exact; auto.
    + apply (mem_nonbot (a + b)). apply iadd_exact; auto. exists a, b. auto.
  - (* sub *)
    intros i j Hi Hj. destruct (nonbot_mem i Hi) as [a Ha]. destruct (nonbot_mem j Hj) as [b Hb].
    rewrite <- (alpha_gamma_i (isub i j)).
    + apply alpha_i_ext. intros v. unfold gamma_i. apply isub_exact; auto.
    + apply (mem_nonbot (a - b)). apply isub_exact; auto. exists a, b. auto.
  - (* mul *)
    intros i j Hi Hj. symmetry. destruct (imul i j) as [l u] eqn:E. apply alpha_i_eq.
    + intros v [a [b [Ha [Hb ->]]]]. rewrite <- E. apply imul_sound; auto.
    + intros n Hn. unfold imul, zmin4 in E. inversion E as [[El Eu]]. rewrite <- El in Hn.
      pose proof (approx_fst i Hi). pose proof (approx_snd i Hi).
      pose proof (approx_fst j Hj). pose proof (approx_snd j Hj).
      repeat (apply zmin_lt in Hn; destruct Hn as [Hn|Hn]);
        match type of Hn with zlt (zmul ?p ?q) _ =>
          destruct (zmul_corner_lo i j p q n ltac:(assumption) ltac:(assumption) Hn) as [a [b [Ha [Hb Hab]]]]
        end;
        exists (a * b); split; auto; exists a, b; auto.
    + intros n Hn. unfold imul, zmax4 in E. inversion E as [[El Eu]]. rewrite <- Eu in Hn.
      pose proof (approx_fst i Hi). pose proof (approx_snd i Hi).
      pose proof (approx_fst j Hj). pose proof (approx_snd j Hj).
      repeat (apply zmax_gt in Hn; destruct Hn as [Hn|Hn]);
        match type of Hn with zlt _ (zmul ?p ?q) =>
          destruct (zmul_corner_hi i j p q n ltac:(assumption) ltac:(assumption) Hn) as [a [b [Ha [Hb Hab]]]]
        end;
        exists (a * b); split; auto; exists a, b; auto.
Qed.

(* ======================================================================= *)
(** * Floor and ceiling of real divisions                                  *)
(* ======================================================================= *)

(** [floor] and [ceil] of a real number. *)
Definition Rfloor (r : R) : Z := Int_part r.
Definition Rceil (r : R) : Z := - Int_part (- r).
(** Division in the real numbers of two integers. *)
Definition rdiv (a b : Z) : R := (IZR a / IZR b)%R.

Lemma Int_part_unique : forall r q, (IZR q <= r < IZR q + 1)%R -> Int_part r = q.
Proof.
  intros r q [H1 H2]. unfold Int_part.
  assert (E : up r = (q + 1)%Z).
  { symmetry. apply tech_up; rewrite plus_IZR; lra. }
  lia.
Qed.

Lemma rdiv_mul : forall y z, z <> 0 -> (rdiv y z * IZR z = IZR y)%R.
Proof. intros y z Hz. unfold rdiv. field. apply not_0_IZR. exact Hz. Qed.

(** [Z.div] is the floor of the real division. *)
Lemma Zdiv_floor : forall y z, z <> 0 -> Rfloor (rdiv y z) = y / z.
Proof.
  intros y z Hz. unfold Rfloor. apply Int_part_unique.
  pose proof (Z.div_mod y z Hz) as E.
  pose proof (rdiv_mul y z Hz) as Ht.
  set (q := y / z) in *. set (r := y mod z) in *. set (t := rdiv y z) in *.
  assert (Hr : (0 <= r < z)%Z \/ (z < r <= 0)%Z).
  { destruct (Z_lt_le_dec 0 z); [left; apply Z.mod_pos_bound; lia|right; apply Z.mod_neg_bound; lia]. }
  assert (Ey : IZR y = (IZR z * IZR q + IZR r)%R) by (rewrite E, plus_IZR, mult_IZR; reflexivity).
  rewrite Ey in Ht.
  destruct Hr as [[H1 H2]|[H1 H2]].
  - apply IZR_le in H1. apply IZR_lt in H2. split; nra.
  - apply IZR_lt in H1. apply IZR_le in H2. split; nra.
Qed.

Lemma Zcdiv_ceil : forall y z, z <> 0 -> Rceil (rdiv y z) = - ((- y) / z).
Proof.
  intros y z Hz. unfold Rceil. f_equal. rewrite <- Zdiv_floor by exact Hz.
  unfold Rfloor, rdiv. f_equal. rewrite opp_IZR. field. apply not_0_IZR. exact Hz.
Qed.

Lemma rdiv_nonneg : forall y z, z <> 0 -> ((0 <= rdiv y z)%R <-> 0 <= y * z).
Proof.
  intros y z Hz. pose proof (rdiv_mul y z Hz) as Ht. set (t := rdiv y z) in *.
  assert (Hz2 : (0 < IZR z * IZR z)%R).
  { destruct (Z_lt_le_dec 0 z).
    - apply IZR_lt in l. nra.
    - assert (z < 0) by lia. apply IZR_lt in H. nra. }
  split.
  - intros H. apply le_IZR. rewrite mult_IZR. rewrite <- Ht. nra.
  - intros H. apply IZR_le in H. rewrite mult_IZR in H. rewrite <- Ht in H. nra.
Qed.

(* ======================================================================= *)
(** * Integer division facts and monotonicity of floor division on Z^infty *)
(* ======================================================================= *)

Lemma div_ge_iff : forall b c m, 0 < c -> (m <= b / c <-> m * c <= b).
Proof.
  intros b c m Hc. pose proof (Z.div_mod b c ltac:(lia)) as E. pose proof (Z.mod_pos_bound b c Hc) as B.
  set (q := b / c) in *. set (r := b mod c) in *. split; intro H; nia.
Qed.

Lemma div_lt_iff : forall b c m, 0 < c -> (b / c < m <-> b < m * c).
Proof.
  intros b c m Hc. pose proof (div_ge_iff b c m Hc). lia.
Qed.

Lemma div_le_iff : forall b c m, 0 < c -> (b / c <= m <-> b <= (m + 1) * c - 1).
Proof.
  intros b c m Hc. pose proof (div_lt_iff b c (m + 1) Hc). lia.
Qed.

Lemma div_pos_neg : forall b c, 0 < c -> b < 0 -> b / c <= -1.
Proof. intros b c Hc Hb. apply div_le_iff; lia. Qed.

Lemma div_pos_nonneg : forall b c, 0 < c -> 0 <= b -> 0 <= b / c.
Proof. intros b c Hc Hb. apply div_ge_iff; lia. Qed.

Lemma div_mono_num : forall b1 b2 c, 0 < c -> b1 <= b2 -> b1 / c <= b2 / c.
Proof. intros. apply Z.div_le_mono; lia. Qed.

Lemma div_anti_den : forall b c1 c2, 0 <= b -> 0 < c1 <= c2 -> b / c2 <= b / c1.
Proof. intros. apply Z.div_le_compat_l; lia. Qed.

Lemma div_mono_den_neg : forall b c1 c2, b < 0 -> 0 < c1 <= c2 -> b / c1 <= b / c2.
Proof.
  intros b c1 c2 Hb Hc. apply div_ge_iff; [lia|].
  pose proof (Z.div_mod b c1 ltac:(lia)) as E1. pose proof (Z.mod_pos_bound b c1 ltac:(lia)) as B1.
  assert (Hq : b / c1 <= -1) by (apply div_pos_neg; lia). nia.
Qed.

Lemma div_large : forall b c, 0 <= b < c -> b / c = 0.
Proof. intros. apply Z.div_small. lia. Qed.

Lemma div_neg_large : forall b c, 0 < c -> - c <= b < 0 -> b / c = -1.
Proof.
  intros b c Hc Hb. pose proof (div_pos_neg b c Hc ltac:(lia)). pose proof (proj2 (div_ge_iff b c (-1) Hc) ltac:(lia)). lia.
Qed.

(** Monotonicity of [zfdiv] for positive denominators. *)
Lemma zfdiv_mono_num : forall y1 y2 q, zle (Fin 1) q -> zle y1 y2 -> zle (zfdiv y1 q) (zfdiv y2 q).
Proof.
  intros y1 y2 q Hq Hy. destruct q as [|k|]; [simpl in Hq; destruct Hq| |].
  - simpl in Hq. destruct y1 as [|m1|], y2 as [|m2|]; simpl in *; zbools; simpl; auto; try lia.
    apply div_mono_num; lia.
  - destruct y1 as [|m1|], y2 as [|m2|]; unfold zfdiv, zltb; simpl in *; zbools; simpl; auto; lia.
Qed.

Lemma zfdiv_anti_den : forall y q1 q2, zle (Fin 0) y -> zle (Fin 1) q1 -> zle q1 q2 ->
  zle (zfdiv y q2) (zfdiv y q1).
Proof.
  intros y q1 q2 Hy H1 H12.
  destruct y as [|m|], q1 as [|k1|], q2 as [|k2|]; unfold zfdiv, zltb; simpl in *; zbools; simpl;
    auto; try lia; try tauto.
  - apply div_anti_den; lia.
  - apply div_pos_nonneg; lia.
Qed.

Lemma zfdiv_mono_den_neg : forall y q1 q2, zlt y (Fin 0) -> zle (Fin 1) q1 -> zle q1 q2 ->
  zle (zfdiv y q1) (zfdiv y q2).
Proof.
  intros y q1 q2 Hy H1 H12. unfold zlt in Hy.
  destruct y as [|m|], q1 as [|k1|], q2 as [|k2|]; unfold zfdiv, zltb; simpl in *; zbools; simpl;
    auto; try lia; try tauto.
  - apply div_mono_den_neg; lia.
  - pose proof (div_pos_neg m k1). lia.
Qed.

Lemma zfdiv_fin : forall b c, zfdiv (Fin b) (Fin c) = Fin (b / c).
Proof. reflexivity. Qed.

(** Soundness of [fdiv+] corners: for [c] in [[zl,zu]] with [zl >= 1] and
    [b] in [[yl,yu]], [b/c] lies between the minimum and maximum of the
    corners. *)
Lemma zfdiv_corners : forall yl yu zl zu b c, zle yl (Fin b) -> zle (Fin b) yu ->
  zle zl (Fin c) -> zle (Fin c) zu -> zle (Fin 1) zl ->
  zle (zmin4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu)) (Fin (b / c)) /\
  zle (Fin (b / c)) (zmax4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu)).
Proof.
  intros yl yu zl zu b c Hb1 Hb2 Hc1 Hc2 Hz.
  assert (Hc : zle (Fin 1) (Fin c)) by (eapply zle_trans; eauto).
  rewrite <- zfdiv_fin. unfold zmin4, zmax4. split.
  - eapply zle_trans; [|apply (zfdiv_mono_num yl (Fin b) (Fin c) Hc Hb1)].
    rewrite !zmin_le.
    destruct (zle_dec (Fin 0) yl) as [Hy|Hy].
    + right. left. apply zfdiv_anti_den; auto.
    + left. apply zfdiv_mono_den_neg; auto.
  - eapply zle_trans; [apply (zfdiv_mono_num (Fin b) yu (Fin c) Hc Hb2)|].
    rewrite !zle_max.
    destruct (zle_dec (Fin 0) yu) as [Hy|Hy].
    + right. right. left. apply zfdiv_anti_den; auto.
    + right. right. right. apply zfdiv_mono_den_neg; eauto using zle_trans.
Qed.

(* ======================================================================= *)
(** * Floor division propagator for positive denominators (Figure 1-IV)    *)
(* ======================================================================= *)

(** [a <- E] on intervals: [a = a meet E; if isbot(a) then return a],
    followed by the continuation [k]. *)
Definition irefine (a E : itv) (k : itv -> itv) : itv :=
  let a' := sqmeet a E in if isbotb a' then a' else k a'.

(** Second half of [fden+] (the tests on [xu]). *)
Definition fden_step2 (xi yi : itv) (z : itv) : itv :=
  let xu := snd xi in let yl := fst yi in
  if zltb (Fin (-1)) xu then irefine z (zadd (zfdiv yl (zadd xu (Fin 1))) (Fin 1), PInf) (fun z => z)
  else if negb (zeqb xu (Fin (-1))) then
    irefine z (NInf, zsub (zcdiv yl (zadd xu (Fin 1))) (Fin 1)) (fun z => z)
  else if zleb (Fin 0) yl then ibot
  else z.

Definition fden (xi yi : itv) : itv :=
  let xl := fst xi in let yu := snd yi in
  let z := (Fin 1, PInf) in
  if zltb (Fin 0) xl then irefine z (NInf, zfdiv yu xl) (fden_step2 xi yi)
  else if negb (zeqb xl (Fin 0)) then irefine z (zcdiv yu xl, PInf) (fden_step2 xi yi)
  else if zltb yu (Fin 0) then ibot
  else fden_step2 xi yi z.

Definition fnum (xi zi : itv) : itv :=
  let xl := fst xi in let xu := snd xi in let zl := fst zi in let zu := snd zi in
  (zmin (zmul xl zl) (zmul xl zu),
   if zleb (Fin 0) xu then zadd (zmul xu zu) (zsub zu (Fin 1))
   else zsub (zmul (zadd xu (Fin 1)) zl) (Fin 1)).

Definition fdivpos (yi zi : itv) : itv :=
  let yl := fst yi in let yu := snd yi in let zl := fst zi in let zu := snd zi in
  (zmin4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu),
   zmax4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu)).

(** The interval [W(c) = [xl * c, (xu + 1) * c - 1]] of numerators [b]
    such that [floor(b/c)] belongs to [[xl, xu]]. *)
Definition Wi (I1 : itv) (c : Z) : itv :=
  (zmul (fst I1) (Fin c), zsub (zmul (zadd (snd I1) (Fin 1)) (Fin c)) (Fin 1)).

Lemma Wi_spec : forall I1 b c, 1 <= c -> (mem b (Wi I1 c) <-> mem (b / c) I1).
Proof.
  intros [xl xu] b c Hc. unfold Wi, mem. simpl.
  destruct xl as [|p|], xu as [|q|]; unfold zmul, sgne, zltb, zsub, zadd; simpl; zbools; simpl;
    try (pose proof (div_ge_iff b c p ltac:(lia)));
    try (pose proof (div_le_iff b c q ltac:(lia))); try tauto; try lia.
Qed.

Lemma Wi_nonbot : forall I1 c, ~ isbot I1 -> 1 <= c -> ~ isbot (Wi I1 c).
Proof.
  intros I1 c H Hc. destruct (nonbot_mem I1 H) as [a Ha].
  apply (mem_nonbot (a * c)). apply Wi_spec; auto.
  rewrite Z.div_mul by lia. exact Ha.
Qed.

Lemma irefine_mem : forall a E k (P : Z -> Prop) v,
  (forall a', mem v (k a') <-> mem v a' /\ P v) ->
  (mem v (irefine a E k) <-> mem v a /\ mem v E /\ P v).
Proof.
  intros a E k P v Hk. unfold irefine. destruct (isbotb (sqmeet a E)) eqn:Eb.
  - apply isbotb_spec in Eb. split.
    + intros Hv. exfalso. apply (isbot_nomem v _ Eb Hv).
    + intros [H1 [H2 _]]. exfalso. apply (isbot_nomem v _ Eb). apply mem_meet. auto.
  - rewrite Hk, mem_meet. tauto.
Qed.

Lemma irefine_mem' : forall a E k (P : Prop) v,
  (forall a', mem v (k a') <-> mem v a' /\ P) ->
  (mem v (irefine a E k) <-> mem v a /\ mem v E /\ P).
Proof. intros a E k P v H. exact (irefine_mem a E k (fun _ => P) v H). Qed.

Lemma irefine_sub : forall a E k v, (forall a', mem v (k a') -> mem v a') ->
  mem v (irefine a E k) -> mem v a /\ mem v E.
Proof.
  intros a E k v Hk. unfold irefine. destruct (isbotb (sqmeet a E)); intros H;
  apply mem_meet; auto.
Qed.

Lemma ibot_nomem : forall v, ~ mem v ibot.
Proof. intros v [H _]. simpl in H. exact H. Qed.

Lemma fden_step2_sub : forall I1 I2 z c, mem c (fden_step2 I1 I2 z) -> mem c z.
Proof.
  intros I1 I2 z c. unfold fden_step2.
  destruct (zltb _ _); [intros H; apply (irefine_sub _ _ _ c (fun a' H => H)) in H; tauto|].
  destruct (negb _); [intros H; apply (irefine_sub _ _ _ c (fun a' H => H)) in H; tauto|].
  destruct (zleb _ _); auto. intros H. exfalso. apply (ibot_nomem c H).
Qed.

Lemma fden_ge1 : forall I1 I2 c, mem c (fden I1 I2) -> 1 <= c.
Proof.
  intros I1 I2 c. unfold fden.
  assert (H1 : mem c (Fin 1, PInf) -> 1 <= c) by (intros [H _]; simpl in H; lia).
  destruct (zltb _ _).
  { intros H. apply irefine_sub in H; [tauto|]. intros a'. apply fden_step2_sub. }
  destruct (negb _).
  { intros H. apply irefine_sub in H; [tauto|]. intros a'. apply fden_step2_sub. }
  destruct (zltb _ _).
  - intros H. exfalso. apply (ibot_nomem c H).
  - intros H. apply fden_step2_sub in H. auto.
Qed.

Lemma cdiv_neg_ge : forall q p c, p < 0 -> (- ((- q) / p) <= c <-> p * c <= q).
Proof.
  intros q p c Hp. rewrite <- (Z.opp_involutive p) at 1. rewrite Z.div_opp_opp by lia.
  pose proof (div_ge_iff q (- p) (- c) ltac:(lia)). nia.
Qed.

Lemma cdiv_neg_le : forall m k c, k < 0 -> (c <= - ((- m) / k) - 1 <-> m <= k * c - 1).
Proof.
  intros m k c Hk. rewrite <- (Z.opp_involutive k) at 1. rewrite Z.div_opp_opp by lia.
  pose proof (div_le_iff m (- k) (- c - 1) ltac:(lia)). nia.
Qed.

Lemma fdiv_pos_ge : forall m k c, 0 < k -> (m / k + 1 <= c <-> m <= k * c - 1).
Proof.
  intros m k c Hk. pose proof (div_lt_iff m k c Hk). nia.
Qed.

(** Exact characterization of the second half of [fden+]. *)
Lemma fden_step2_mem : forall I1 I2 z c, ~ isbot I1 -> ~ isbot I2 -> 1 <= c ->
  (mem c (fden_step2 I1 I2 z) <-> mem c z /\ zle (fst I2) (snd (Wi I1 c))).
Proof.
  intros [xl xu] [yl yu] z c H1 H2 Hc.
  pose proof (proj1 (nonbot_iff _ _) H1) as (A1 & A2 & A3).
  pose proof (proj1 (nonbot_iff _ _) H2) as (B1 & B2 & B3).
  assert (Hid : forall a', mem c ((fun z => z) a') <-> mem c a' /\ True) by tauto.
  unfold fden_step2, Wi. cbn [fst snd].
  destruct (zltb (Fin (-1)) xu) eqn:E1;
    [|destruct (negb (zeqb xu (Fin (-1)))) eqn:E2; [|destruct (zleb (Fin 0) yl) eqn:E3]].
  - rewrite (irefine_mem _ _ _ _ _ Hid).
    match goal with |- _ /\ mem c ?E /\ True <-> _ /\ ?P =>
      assert (K : mem c E <-> P); [|tauto] end.
    unfold mem; cbn [fst snd].
    destruct xu as [|q|]; [congruence| |]; destruct yl as [|m|]; try congruence;
      unfold zltb in E1; simpl in E1; zbools; simpl in *; try discriminate.
    all: unfold zltb, sgne in *; simpl in *; zbools; simpl in *.
    all: repeat (unfold zltb in *; simpl in *; zbools; simpl in *);
      try (pose proof (fdiv_pos_ge m (q+1) c ltac:(lia))); try tauto;
      split; intros; try tauto; try lia.
  - rewrite (irefine_mem _ _ _ _ _ Hid).
    match goal with |- _ /\ mem c ?E /\ True <-> _ /\ ?P =>
      assert (K : mem c E <-> P); [|tauto] end.
    unfold mem; cbn [fst snd].
    destruct xu as [|q|]; [congruence| |]; destruct yl as [|m|]; try congruence;
      unfold zltb, zeqb in E1, E2; simpl in E1, E2; zbools; simpl in *; try discriminate.
    all: unfold zcdiv, zltb, sgne in *; repeat (simpl in *; zbools; simpl in *).
    all: try (pose proof (cdiv_neg_le m (q+1) c ltac:(lia))); try tauto;
      split; intros; try tauto; try lia.
  - destruct xu as [|q|]; [congruence| |]; unfold zltb, zeqb in E1, E2; simpl in E1, E2;
      zbools; simpl in *; try discriminate.
    assert (q = -1) by lia. subst q. simpl.
    destruct yl as [|m|]; try congruence; unfold zleb in E3; simpl in E3; zbools; try discriminate.
    split; [intros Hb; exfalso; apply (ibot_nomem c Hb)
           |intros [_ Hb]; unfold zle in Hb; simpl in Hb; lia].
  - destruct xu as [|q|]; [congruence| |]; unfold zltb, zeqb in E1, E2; simpl in E1, E2;
      zbools; simpl in *; try discriminate.
    assert (q = -1) by lia. subst q. simpl.
    assert (zle yl (Fin (-1))) by
      (destruct yl as [|m|]; simpl in *; zbools; try discriminate; auto; lia).
    tauto.
Qed.

(** Exact characterization of [fden+]: for non-empty [I1], [I2], the
    values [c] of [fden+(I1, I2)] are exactly the [c >= 1] such that
    [W(c)] meets [I2]. *)
Lemma fden_mem : forall I1 I2 c, ~ isbot I1 -> ~ isbot I2 ->
  (mem c (fden I1 I2) <->
   1 <= c /\ zle (zmul (fst I1) (Fin c)) (snd I2) /\ zle (fst I2) (snd (Wi I1 c))).
Proof.
  intros I1 I2 c H1 H2.
  destruct (Z_lt_le_dec c 1) as [Hc|Hc].
  { split; [intros H; apply fden_ge1 in H; lia|lia]. }
  assert (Hs : forall a', mem c (fden_step2 I1 I2 a') <-> mem c a' /\ zle (fst I2) (snd (Wi I1 c))).
  { intros a'. apply fden_step2_mem; auto. }
  revert Hs. generalize (zle (fst I2) (snd (Wi I1 c))) as W. intros W Hs.
  destruct I1 as [xl xu], I2 as [yl yu].
  pose proof (proj1 (nonbot_iff _ _) H1) as (A1 & A2 & A3).
  pose proof (proj1 (nonbot_iff _ _) H2) as (B1 & B2 & B3).
  unfold fden. cbn [fst snd].
  assert (Hm1 : mem c (Fin 1, PInf)) by (split; simpl; auto; lia).
  destruct (zltb (Fin 0) xl) eqn:E1;
    [|destruct (negb (zeqb xl (Fin 0))) eqn:E2; [|destruct (zltb yu (Fin 0)) eqn:E3]].
  - rewrite (irefine_mem' _ _ _ _ _ Hs).
    match goal with |- _ /\ mem c ?E /\ W <-> _ /\ ?P /\ W =>
      assert (K : mem c E <-> P); [|tauto] end.
    unfold mem; cbn [fst snd].
    destruct xl as [|p|]; try congruence; destruct yu as [|q|]; try congruence;
      unfold zltb in E1; simpl in E1; zbools; simpl in *; try discriminate.
    all: unfold zltb, sgne in *; repeat (simpl in *; zbools; simpl in *).
    all: try (pose proof (div_ge_iff q p c ltac:(lia))); try tauto;
      split; intros; try tauto; try lia.
  - rewrite (irefine_mem' _ _ _ _ _ Hs).
    match goal with |- _ /\ mem c ?E /\ W <-> _ /\ ?P /\ W =>
      assert (K : mem c E <-> P); [|tauto] end.
    unfold mem; cbn [fst snd].
    destruct xl as [|p|]; try congruence; destruct yu as [|q|]; try congruence;
      unfold zltb, zeqb in E1, E2; simpl in E1, E2; zbools; simpl in *; try discriminate.
    all: unfold zcdiv, zltb, sgne in *; repeat (simpl in *; zbools; simpl in *).
    all: repeat (unfold zltb in *; simpl in *; zbools; simpl in *);
      try (pose proof (cdiv_neg_ge q p c ltac:(lia))); try tauto;
      split; intros; try tauto; try lia.
  - destruct xl as [|p|]; try congruence; unfold zltb, zeqb in E1, E2; simpl in E1, E2;
      zbools; simpl in *; try discriminate.
    subst p.
    destruct yu as [|q|]; try congruence; unfold zltb in E3; simpl in E3; zbools; try discriminate.
    split; [intros Hb; exfalso; apply (ibot_nomem c Hb)
           |intros [_ [Hb _]]; simpl in Hb; zbools; simpl in Hb; lia].
  - destruct xl as [|p|]; try congruence; unfold zltb, zeqb in E1, E2; simpl in E1, E2;
      zbools; simpl in *; try discriminate.
    subst p. rewrite Hs.
    assert (zle (Fin (0 * c)) yu) by
      (destruct yu as [|q|]; unfold zltb in E3; simpl in *; zbools; try discriminate; auto; lia).
    tauto.
Qed.

(* ======================================================================= *)
(** * Propagators on triples of intervals                                  *)
(* ======================================================================= *)

(** A ternary constraint [r3 x y z] is propagated on the intervals of its
    three variables; [t1], [t2], [t3] are the resulting intervals. *)
Definition itv3 : Type := (itv * itv * itv)%type.
Definition t1 (t : itv3) : itv := fst (fst t).
Definition t2 (t : itv3) : itv := snd (fst t).
Definition t3 (t : itv3) : itv := snd t.

Definition reach_itv (P : Z -> Prop) (J : itv) : Prop := reach_lo P (fst J) /\ reach_hi P (snd J).

Section Triples.
Variable r3 : Z -> Z -> Z -> Prop.
Variables I1 I2 I3 : itv.
(** Solutions of [r3] within the three intervals and their projections. *)
Definition T3 (a b c : Z) : Prop := mem a I1 /\ mem b I2 /\ mem c I3 /\ r3 a b c.
Definition P1 : Z -> Prop := fun a => exists b c, T3 a b c.
Definition P2 : Z -> Prop := fun b => exists a c, T3 a b c.
Definition P3 : Z -> Prop := fun c => exists a b, T3 a b c.
(** [t] is the best result: it is reductive, sound, and every bound is
    reached by a solution when the result is not empty. *)
Definition best3_at (t : itv3) : Prop :=
  sqle (t1 t) I1 /\ sqle (t2 t) I2 /\ sqle (t3 t) I3 /\
  (forall a b c, T3 a b c -> mem a (t1 t) /\ mem b (t2 t) /\ mem c (t3 t)) /\
  (~ isbot I1 -> ~ isbot I2 -> ~ isbot I3 ->
   ~ isbot (t1 t) -> ~ isbot (t2 t) -> ~ isbot (t3 t) ->
   reach_itv P1 (t1 t) /\ reach_itv P2 (t2 t) /\ reach_itv P3 (t3 t)).
End Triples.

Definition best3 (r3 : Z -> Z -> Z -> Prop) (f : itv -> itv -> itv -> itv3) : Prop :=
  forall I1 I2 I3, best3_at r3 I1 I2 I3 (f I1 I2 I3).

Lemma meet_sub_l : forall i j, sqle (sqmeet i j) i.
Proof. intros i j. apply sqle_sub. intros v Hv. apply mem_meet in Hv. tauto. Qed.

Lemma reach_itv_of : forall (P : Z -> Prop) J, ~ isbot J ->
  (forall v, mem v J -> P v) -> reach_itv P J.
Proof.
  intros P J HJ H. split.
  - intros n Hn. destruct (itv_below J n HJ Hn) as [v [Hv Hlt]]. exists v. auto.
  - intros n Hn. destruct (itv_above J n HJ Hn) as [v [Hv Hlt]]. exists v. auto.
Qed.

Lemma reach_itv_mono : forall (P Q : Z -> Prop) J, (forall v, P v -> Q v) ->
  reach_itv P J -> reach_itv Q J.
Proof.
  intros P Q J H [H1 H2]. split.
  - intros n Hn. destruct (H1 n Hn) as [v [Hv Hlt]]. exists v. auto.
  - intros n Hn. destruct (H2 n Hn) as [v [Hv Hlt]]. exists v. auto.
Qed.

Lemma reach_nonempty : forall (P : Z -> Prop) J, ~ isbot J -> reach_itv P J -> exists v, P v.
Proof.
  intros P J HJ [H1 _]. destruct (nonbot_mem J HJ) as [v [Hv _]].
  destruct (H1 (v + 1)) as [w [Hw _]]; [|exists w; exact Hw].
  unfold zlt. intro H. pose proof (zle_trans _ _ _ H Hv). simpl in *. lia.
Qed.

(** Addition [x = y + z] (Figure 1-III) on triples. *)
Definition add3 (I1 I2 I3 : itv) : itv3 :=
  let X1 := sqmeet I1 (iadd I2 I3) in
  if isbotb X1 then (X1, I2, I3) else
  let Y1 := sqmeet I2 (isub X1 I3) in
  if isbotb Y1 then (X1, Y1, I3) else
  (X1, Y1, sqmeet I3 (isub X1 Y1)).

Definition radd3 (a b c : Z) : Prop := a = b + c.

Lemma add3_best : best3 radd3 add3.
Proof.
  intros I1 I2 I3. unfold add3.
  set (X1 := sqmeet I1 (iadd I2 I3)).
  assert (HX1 : forall a b c, T3 radd3 I1 I2 I3 a b c -> mem a X1).
  { intros a b c (Ha & Hb & Hc & Hr). apply mem_meet. split; auto.
    apply iadd_exact; eauto using mem_nonbot. }
  destruct (isbotb X1) eqn:E1.
  { apply isbotb_spec in E1. unfold best3_at, t1, t2, t3; simpl.
    split; [apply meet_sub_l|]. split; [apply sqle_refl|]. split; [apply sqle_refl|].
    split; [intros a b c H; exfalso; apply (isbot_nomem a X1 E1); eauto|].
    intros _ _ _ H. contradiction. }
  apply isbotb_false in E1.
  set (Y1 := sqmeet I2 (isub X1 I3)).
  assert (HY1 : forall a b c, T3 radd3 I1 I2 I3 a b c -> mem b Y1).
  { intros a b c HT. pose proof (HX1 a b c HT) as Ha. destruct HT as (Ha' & Hb & Hc & Hr).
    apply mem_meet. split; auto. apply isub_exact; eauto using mem_nonbot.
    exists a, c. unfold radd3 in Hr. split; [exact Ha|split; [exact Hc|lia]]. }
  destruct (isbotb Y1) eqn:E2.
  { apply isbotb_spec in E2. unfold best3_at, t1, t2, t3; simpl.
    split; [apply meet_sub_l|]. split; [apply meet_sub_l|]. split; [apply sqle_refl|].
    split; [intros a b c H; exfalso; apply (isbot_nomem b Y1 E2); eauto|].
    intros _ _ _ _ H. contradiction. }
  apply isbotb_false in E2.
  unfold best3_at, t1, t2, t3; simpl.
  split; [apply meet_sub_l|]. split; [apply meet_sub_l|]. split; [apply meet_sub_l|].
  split.
  - intros a b c HT. split; [eauto|]. split; [eauto|].
    pose proof (HX1 a b c HT) as Ha. pose proof (HY1 a b c HT) as Hb.
    destruct HT as (_ & _ & Hc & Hr). apply mem_meet. split; auto.
    apply isub_exact; eauto using mem_nonbot. exists a, b. unfold radd3 in Hr.
    split; [exact Ha|split; [exact Hb|lia]].
  - intros N1 N2 N3 _ _ N4. split; [|split]; apply reach_itv_of; auto.
    + intros v Hv. apply mem_meet in Hv. destruct Hv as [Hv1 Hv2].
      apply iadd_exact in Hv2; auto. destruct Hv2 as [b [c (Hb & Hc & ->)]].
      exists b, c. split; [exact Hv1|split; [exact Hb|split; [exact Hc|reflexivity]]].
    + intros v Hv. apply mem_meet in Hv. destruct Hv as [Hv1 Hv2].
      apply isub_exact in Hv2; auto. destruct Hv2 as [a [c (Ha & Hc & ->)]].
      exists a, c. apply mem_meet in Ha.
      split; [tauto|split; [exact Hv1|split; [exact Hc|unfold radd3; lia]]].
    + intros v Hv. apply mem_meet in Hv. destruct Hv as [Hv1 Hv2].
      apply isub_exact in Hv2; auto. destruct Hv2 as [a [b (Ha & Hb & ->)]].
      exists a, b. apply mem_meet in Ha. apply mem_meet in Hb.
      split; [tauto|split; [tauto|split; [exact Hv1|unfold radd3; lia]]].
Qed.

(** ** The floor division propagator [x = fdiv+(y, z)] on triples. *)

Definition fdivpos3 (I1 I2 I3 : itv) : itv3 :=
  let Z1 := sqmeet I3 (fden I1 I2) in
  if isbotb Z1 then (I1, I2, Z1) else
  let Y1 := sqmeet I2 (fnum I1 Z1) in
  if isbotb Y1 then (I1, Y1, Z1) else
  (sqmeet I1 (fdivpos Y1 Z1), Y1, Z1).

Definition rfdivpos3 (a b c : Z) : Prop := 0 < c /\ a = b / c.

Lemma zmax_lt : forall a b c, zlt (zmax a b) c <-> zlt a c /\ zlt b c.
Proof. intros a b c. unfold zlt. rewrite zle_max. tauto. Qed.

Lemma zlt_min : forall a b c, zlt c (zmin a b) <-> zlt c a /\ zlt c b.
Proof. intros a b c. unfold zlt. rewrite zmin_le. tauto. Qed.

Lemma zle_lt_trans : forall a b c, zle a b -> zlt b c -> zlt a c.
Proof. intros a b c H1 H2 H3. apply H2. eapply zle_trans; eauto. Qed.

Lemma zlt_le_trans : forall a b c, zlt a b -> zle b c -> zlt a c.
Proof. intros a b c H1 H2 H3. apply H1. eapply zle_trans; eauto. Qed.

Lemma lower_ge : forall J m, ~ isbot J -> (forall v, mem v J -> m <= v) -> zle (Fin m) (fst J).
Proof.
  intros J m HJ H. destruct (zle_dec (Fin m) (fst J)) as [|Hn]; auto. exfalso.
  destruct (itv_below J m HJ Hn) as [v [Hv Hlt]]. specialize (H v Hv). lia.
Qed.

Lemma T3_fdivpos : forall I1 I2 I3 a b c, T3 rfdivpos3 I1 I2 I3 a b c <->
  mem c I3 /\ 1 <= c /\ mem b I2 /\ mem b (Wi I1 c) /\ a = b / c.
Proof.
  intros I1 I2 I3 a b c. unfold T3, rfdivpos3. split.
  - intros (Ha & Hb & Hc & Hp & ->).
    split; [exact Hc|split; [lia|split; [exact Hb|split; [apply Wi_spec; auto; lia|reflexivity]]]].
  - intros (Hc & H1 & Hb & HW & ->). apply Wi_spec in HW; [|exact H1].
    split; [exact HW|split; [exact Hb|split; [exact Hc|split; [lia|reflexivity]]]].
Qed.

Lemma fden_W : forall I1 I2 c, ~ isbot I1 -> ~ isbot I2 ->
  (mem c (fden I1 I2) <-> 1 <= c /\ exists b, mem b I2 /\ mem b (Wi I1 c)).
Proof.
  intros I1 I2 c H1 H2. rewrite fden_mem; auto. split.
  - intros (Hc & A & B). split; auto. apply inter_nonempty; auto. apply Wi_nonbot; auto.
  - intros (Hc & b & [Hb1 Hb2] & [Hw1 Hw2]). split; auto. split.
    + eapply zle_trans; [exact Hw1|exact Hb2].
    + eapply zle_trans; [exact Hb1|exact Hw2].
Qed.

Lemma fnum_sound : forall I1 Z1 b c, zle (Fin 1) (fst Z1) -> mem c Z1 ->
  mem b (Wi I1 c) -> mem b (fnum I1 Z1).
Proof.
  intros [xl xu] [zl zu] b c Hz [Hc1 Hc2] [Hb1 Hb2]. unfold fnum, Wi, mem in *; simpl in *.
  assert (Hc : 1 <= c) by (pose proof (zle_trans _ _ _ Hz Hc1); simpl in *; lia).
  split.
  - eapply zle_trans; [apply (zmul_lin2_lo xl zl zu c Hc1 Hc2)|exact Hb1].
  - eapply zle_trans; [exact Hb2|]. clear Hb1 Hb2.
    destruct xu as [|q|], zl as [|l|], zu as [|u|]; unfold zmul, zadd, zsub, sgne, zltb, zeqb in *;
      simpl in *; zbools; simpl in *; try discriminate; try tauto; try nia.
Qed.

(** Choice of a denominator [c] reaching the bounds of [fnum+]. *)
Lemma choose_lo_mul : forall xl Z1 n, ~ isbot Z1 -> zle (Fin 1) (fst Z1) -> xl <> PInf ->
  zlt (zmin (zmul xl (fst Z1)) (zmul xl (snd Z1))) (Fin n) ->
  exists c, mem c Z1 /\ zlt (zmul xl (Fin c)) (Fin n).
Proof.
  intros xl [zl zu] n HZ Hz Hx Hn. pose proof (proj1 (nonbot_iff _ _) HZ) as (A1 & A2 & A3).
  simpl in *. apply zmin_lt in Hn.
  destruct zl as [|l|]; [simpl in Hz; destruct Hz| |congruence]. simpl in Hz.
  assert (Ml : mem l (Fin l, zu)) by (split; simpl; auto; lia).
  destruct Hn as [Hn|Hn]; [exists l; split; [exact Ml|exact Hn]|].
  destruct zu as [|u|]; [congruence| |].
  - exists u. split; [split; simpl; auto; lia|exact Hn].
  - destruct xl as [|p|]; [|destruct (Z_lt_le_dec p 0) as [Hp|Hp]|congruence].
    + exists l. split; [exact Ml|].
      unfold zmul, zlt, sgne, zltb, zeqb in *. simpl in *. zbools; simpl; auto; lia.
    + destruct (itv_above (Fin l, PInf) (Z.abs n + l) HZ) as [c [Hc Hlt]];
        [unfold zlt; simpl; auto|].
      exists c. split; [exact Hc|]. destruct Hc as [Hc1 _]. simpl in Hc1.
      unfold zlt, zmul; simpl. nia.
    + destruct (Z.eq_dec p 0) as [->|Hp0].
      * exists l. split; [exact Ml|]. unfold zlt, zmul in *. simpl in *. lia.
      * exfalso. apply Hn. unfold zmul, sgne, zltb, zeqb. simpl. zbools; simpl; auto; lia.
Qed.

Lemma choose_hi_W : forall xu Z1 n, ~ isbot Z1 -> zle (Fin 1) (fst Z1) -> xu <> NInf ->
  zlt (Fin n) (if zleb (Fin 0) xu then zadd (zmul xu (snd Z1)) (zsub (snd Z1) (Fin 1))
               else zsub (zmul (zadd xu (Fin 1)) (fst Z1)) (Fin 1)) ->
  exists c, mem c Z1 /\ zlt (Fin n) (zsub (zmul (zadd xu (Fin 1)) (Fin c)) (Fin 1)).
Proof.
  intros xu [zl zu] n HZ Hz Hx Hn. pose proof (proj1 (nonbot_iff _ _) HZ) as (A1 & A2 & A3).
  simpl in *.
  destruct zl as [|l|]; [simpl in Hz; destruct Hz| |congruence]. simpl in Hz.
  assert (Ml : mem l (Fin l, zu)) by (split; simpl; auto; lia).
  destruct xu as [|q|]; [congruence| |].
  - destruct (Z_lt_le_dec q 0) as [Hq|Hq].
    + exists l. split; [exact Ml|]. unfold zleb in Hn. simpl in Hn.
      destruct (Z.leb_spec 0 q); [lia|]. exact Hn.
    + destruct zu as [|u|]; [congruence| |].
      * exists u. split; [split; simpl; auto; lia|].
        unfold zleb in Hn. simpl in Hn. destruct (Z.leb_spec 0 q); [|lia].
        unfold zlt in *. simpl in *. nia.
      * destruct (itv_above (Fin l, PInf) (Z.abs n + 1) HZ) as [c [Hc Hlt]];
          [unfold zlt; simpl; auto|].
        exists c. split; [exact Hc|]. destruct Hc as [Hc1 _]. simpl in Hc1.
        unfold zlt; simpl. nia.
  - exists l. split; [exact Ml|].
    unfold zmul, zadd, zsub, sgne, zltb, zeqb, zlt. simpl. zbools; simpl; auto; lia.
Qed.

(** Choice of a denominator [c] reaching the corners of [fdiv+]. *)
Lemma corners_lo : forall yl yu zl zu n, zle yl yu -> zle (Fin 1) zl -> zle zl zu ->
  zlt (zmin4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu)) (Fin n) ->
  zlt (zfdiv yl zl) (Fin n) \/ zlt (zfdiv yl zu) (Fin n).
Proof.
  intros yl yu zl zu n Hy H1 H12 Hn. unfold zmin4 in Hn.
  assert (H2 : zle (Fin 1) zu) by (eapply zle_trans; eauto).
  apply zmin_lt in Hn. destruct Hn as [Hn|Hn]; auto.
  apply zmin_lt in Hn. destruct Hn as [Hn|Hn]; auto.
  apply zmin_lt in Hn. destruct Hn as [Hn|Hn].
  - left. eapply zle_lt_trans; [apply zfdiv_mono_num; eauto|exact Hn].
  - right. eapply zle_lt_trans; [apply zfdiv_mono_num; eauto|exact Hn].
Qed.

Lemma corners_hi : forall yl yu zl zu n, zle yl yu -> zle (Fin 1) zl -> zle zl zu ->
  zlt (Fin n) (zmax4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu)) ->
  zlt (Fin n) (zfdiv yu zl) \/ zlt (Fin n) (zfdiv yu zu).
Proof.
  intros yl yu zl zu n Hy H1 H12 Hn. unfold zmax4 in Hn.
  assert (H2 : zle (Fin 1) zu) by (eapply zle_trans; eauto).
  apply zmax_gt in Hn. destruct Hn as [Hn|Hn].
  - left. eapply zlt_le_trans; [exact Hn|apply zfdiv_mono_num; eauto].
  - apply zmax_gt in Hn. destruct Hn as [Hn|Hn].
    + right. eapply zlt_le_trans; [exact Hn|apply zfdiv_mono_num; eauto].
    + apply zmax_gt in Hn. destruct Hn as [Hn|Hn]; auto.
Qed.

Lemma choose_lo_div : forall p Z1 n, ~ isbot Z1 -> zle (Fin 1) (fst Z1) -> p <> PInf ->
  zlt (zfdiv p (fst Z1)) (Fin n) \/ zlt (zfdiv p (snd Z1)) (Fin n) ->
  exists c, mem c Z1 /\ zlt (zfdiv p (Fin c)) (Fin n).
Proof.
  intros p [zl zu] n HZ Hz Hp Hn. pose proof (proj1 (nonbot_iff _ _) HZ) as (A1 & A2 & A3).
  simpl in *.
  destruct zl as [|l|]; [simpl in Hz; destruct Hz| |congruence]. simpl in Hz.
  assert (Ml : mem l (Fin l, zu)) by (split; simpl; auto; lia).
  destruct Hn as [Hn|Hn]; [exists l; split; [exact Ml|exact Hn]|].
  destruct zu as [|u|]; [congruence| |].
  - exists u. split; [split; simpl; auto; lia|exact Hn].
  - destruct p as [|m|]; [| |congruence].
    + exists l. split; [exact Ml|]. unfold zfdiv, zlt. simpl. zbools; simpl; auto; lia.
    + destruct (itv_above (Fin l, PInf) (Z.abs m + 1) HZ) as [c [Hc Hlt]];
        [unfold zlt; simpl; auto|].
      exists c. split; [exact Hc|]. destruct Hc as [Hc1 _]. simpl in Hc1.
      unfold zfdiv, zltb, zlt in *. simpl in *. zbools; simpl in *;
      (destruct (Z_lt_le_dec m 0); [rewrite div_neg_large by lia|rewrite div_large by lia]; lia).
Qed.

Lemma choose_hi_div : forall p Z1 n, ~ isbot Z1 -> zle (Fin 1) (fst Z1) -> p <> NInf ->
  zlt (Fin n) (zfdiv p (fst Z1)) \/ zlt (Fin n) (zfdiv p (snd Z1)) ->
  exists c, mem c Z1 /\ zlt (Fin n) (zfdiv p (Fin c)).
Proof.
  intros p [zl zu] n HZ Hz Hp Hn. pose proof (proj1 (nonbot_iff _ _) HZ) as (A1 & A2 & A3).
  simpl in *.
  destruct zl as [|l|]; [simpl in Hz; destruct Hz| |congruence]. simpl in Hz.
  assert (Ml : mem l (Fin l, zu)) by (split; simpl; auto; lia).
  destruct Hn as [Hn|Hn]; [exists l; split; [exact Ml|exact Hn]|].
  destruct zu as [|u|]; [congruence| |].
  - exists u. split; [split; simpl; auto; lia|exact Hn].
  - destruct p as [|m|]; [congruence| |].
    + destruct (itv_above (Fin l, PInf) (Z.abs m + 1) HZ) as [c [Hc Hlt]];
        [unfold zlt; simpl; auto|].
      exists c. split; [exact Hc|]. destruct Hc as [Hc1 _]. simpl in Hc1.
      unfold zfdiv, zltb, zlt in *. simpl in *. zbools; simpl in *;
      (destruct (Z_lt_le_dec m 0); [rewrite div_neg_large by lia|rewrite div_large by lia]; lia).
    + exists l. split; [exact Ml|]. unfold zfdiv, zlt. simpl. zbools; simpl; auto; lia.
Qed.

Lemma zfdiv_lt : forall p c n, 1 <= c -> zlt (zfdiv p (Fin c)) (Fin n) -> zlt p (Fin (n * c)).
Proof.
  intros p c n Hc H. destruct p as [|m|]; unfold zfdiv, zlt in *; simpl in *; zbools; simpl in *;
    auto; try lia.
  pose proof (div_lt_iff m c n ltac:(lia)). lia.
Qed.

Lemma zfdiv_gt : forall p c n, 1 <= c -> zlt (Fin n) (zfdiv p (Fin c)) ->
  zlt (Fin ((n + 1) * c - 1)) p.
Proof.
  intros p c n Hc H. destruct p as [|m|]; unfold zfdiv, zlt in *; simpl in *; zbools; simpl in *;
    auto; try lia.
  pose proof (div_ge_iff m c (n + 1) ltac:(lia)). lia.
Qed.

Lemma zmul_lt : forall p c n, 1 <= c -> zlt p (Fin n) -> zlt (zmul p (Fin c)) (Fin (n * c)).
Proof.
  intros p c n Hc H. destruct p as [|m|]; unfold zmul, sgne, zltb, zeqb, zlt in *; simpl in *;
    zbools; simpl in *; auto; try lia; nia.
Qed.

Lemma W_hi_gt : forall q c n, 1 <= c -> zlt (Fin n) q ->
  zlt (Fin ((n + 1) * c - 1)) (zsub (zmul (zadd q (Fin 1)) (Fin c)) (Fin 1)).
Proof.
  intros q c n Hc H. destruct q as [|m|]; unfold zmul, zadd, zsub, sgne, zltb, zeqb, zlt in *;
    simpl in *; zbools; simpl in *; auto; try lia; nia.
Qed.

(** Theorem 1 on triples: [fdiv+] is the best propagator. *)
Lemma fdivpos3_best : best3 rfdivpos3 fdivpos3.
Proof.
  intros I1 I2 I3. unfold fdivpos3.
  set (Z1 := sqmeet I3 (fden I1 I2)).
  assert (HZ1 : forall a b c, T3 rfdivpos3 I1 I2 I3 a b c -> mem c Z1).
  { intros a b c HT. pose proof HT as (Ha & Hb & _). apply T3_fdivpos in HT.
    destruct HT as (Hc & H1 & Hb' & HW & _). apply mem_meet. split; auto.
    apply fden_W; eauto using mem_nonbot. }
  destruct (isbotb Z1) eqn:E1.
  { apply isbotb_spec in E1. unfold best3_at, t1, t2, t3; simpl.
    split; [apply sqle_refl|]. split; [apply sqle_refl|]. split; [apply meet_sub_l|].
    split; [intros a b c H; exfalso; apply (isbot_nomem c Z1 E1); eauto|].
    intros _ _ _ _ _ H. contradiction. }
  apply isbotb_false in E1.
  assert (Z1ge : zle (Fin 1) (fst Z1)).
  { apply lower_ge; auto. intros v Hv. apply mem_meet in Hv. apply (fden_ge1 I1 I2 v). tauto. }
  set (Y1 := sqmeet I2 (fnum I1 Z1)).
  assert (HY1 : forall a b c, T3 rfdivpos3 I1 I2 I3 a b c -> mem b Y1).
  { intros a b c HT. pose proof (HZ1 a b c HT) as Hc. apply T3_fdivpos in HT.
    destruct HT as (_ & H1 & Hb & HW & _). apply mem_meet. split; auto.
    apply (fnum_sound I1 Z1 b c); auto. }
  destruct (isbotb Y1) eqn:E2.
  { apply isbotb_spec in E2. unfold best3_at, t1, t2, t3; simpl.
    split; [apply sqle_refl|]. split; [apply meet_sub_l|]. split; [apply meet_sub_l|].
    split; [intros a b c H; exfalso; apply (isbot_nomem b Y1 E2); eauto|].
    intros _ _ _ _ H. contradiction. }
  apply isbotb_false in E2.
  set (X1 := sqmeet I1 (fdivpos Y1 Z1)).
  assert (HX1 : forall a b c, T3 rfdivpos3 I1 I2 I3 a b c -> mem a X1).
  { intros a b c HT. pose proof (HZ1 a b c HT) as Hc. pose proof (HY1 a b c HT) as Hb.
    pose proof HT as (Ha & _). apply T3_fdivpos in HT. destruct HT as (_ & H1 & _ & _ & ->).
    apply mem_meet. split; auto. destruct Hb as [Hb1 Hb2], Hc as [Hc1 Hc2].
    unfold mem, fdivpos. simpl.
    exact (zfdiv_corners (fst Y1) (snd Y1) (fst Z1) (snd Z1) b c Hb1 Hb2 Hc1 Hc2 Z1ge). }
  unfold best3_at, t1, t2, t3; simpl. fold X1.
  split; [apply meet_sub_l|]. split; [apply meet_sub_l|]. split; [apply meet_sub_l|].
  split; [intros a b c HT; split; [eauto|split; eauto]|].
  intros N1 N2 N3 NX _ _.
  pose proof (proj1 (nonbot_iff _ _) N1) as (A1 & A2 & A3).
  pose proof (proj1 (nonbot_iff _ _) E2) as (B1 & B2 & B3).
  pose proof (proj1 (nonbot_iff _ _) E1) as (C1 & C2 & C3).
  (* Every [c] of [Z1] and every [b] of [I2 meet W(c)] give a solution. *)
  assert (HJ : forall c, mem c Z1 -> 1 <= c /\ ~ isbot (sqmeet I2 (Wi I1 c)) /\
             forall b, mem b (sqmeet I2 (Wi I1 c)) -> T3 rfdivpos3 I1 I2 I3 (b / c) b c).
  { intros c Hc. pose proof Hc as Hc'. apply mem_meet in Hc'. destruct Hc' as [Hc3 Hcf].
    apply fden_W in Hcf; auto. destruct Hcf as [H1 [b0 [Hb0 Hw0]]].
    split; auto. split; [apply (mem_nonbot b0); apply mem_meet; auto|].
    intros b Hb. apply mem_meet in Hb. apply T3_fdivpos. tauto. }
  split; [|split].
  - (* x *) split.
    + intros n Hn. unfold X1, sqmeet, curlywedge, fdivpos in Hn. simpl in Hn.
      apply zmax_lt in Hn. destruct Hn as [Hn1 Hn2].
      apply corners_lo in Hn2; auto.
      destruct (choose_lo_div (fst Y1) Z1 n E1 Z1ge B2 Hn2) as [c [Hc Hlt]].
      destruct (HJ c Hc) as (Hc1 & HN & HT).
      destruct (itv_below _ (n * c) HN) as [b [Hb Hbn]].
      { unfold sqmeet, curlywedge, Wi. simpl. apply zmax_lt. split.
        - eapply zle_lt_trans; [|apply (zfdiv_lt _ c n Hc1 Hlt)].
          unfold Y1, sqmeet, curlywedge. simpl. apply zmax_ge_l.
        - apply zmul_lt; auto. }
      exists (b / c). split; [exists b, c; apply HT; exact Hb|].
      pose proof (div_lt_iff b c n ltac:(lia)). lia.
    + intros n Hn. unfold X1, sqmeet, curlywedge, fdivpos in Hn. simpl in Hn.
      apply zlt_min in Hn. destruct Hn as [Hn1 Hn2].
      apply corners_hi in Hn2; auto.
      destruct (choose_hi_div (snd Y1) Z1 n E1 Z1ge B3 Hn2) as [c [Hc Hlt]].
      destruct (HJ c Hc) as (Hc1 & HN & HT).
      destruct (itv_above _ ((n + 1) * c - 1) HN) as [b [Hb Hbn]].
      { unfold sqmeet, curlywedge, Wi. simpl. apply zlt_min. split.
        - eapply zlt_le_trans; [apply (zfdiv_gt _ c n Hc1 Hlt)|].
          unfold Y1, sqmeet, curlywedge. simpl. apply zmin_le_l.
        - apply W_hi_gt; auto. }
      exists (b / c). split; [exists b, c; apply HT; exact Hb|].
      pose proof (div_ge_iff b c (n + 1) ltac:(lia)). lia.
  - (* y *) split.
    + intros n Hn. unfold Y1, sqmeet, curlywedge, fnum in Hn. simpl in Hn.
      apply zmax_lt in Hn. destruct Hn as [Hn1 Hn2].
      destruct (choose_lo_mul (fst I1) Z1 n E1 Z1ge A2 Hn2) as [c [Hc Hlt]].
      destruct (HJ c Hc) as (Hc1 & HN & HT).
      destruct (itv_below _ n HN) as [b [Hb Hbn]].
      { unfold sqmeet, curlywedge, Wi. simpl. apply zmax_lt. auto. }
      exists b. split; [exists (b / c), c; apply HT; exact Hb|exact Hbn].
    + intros n Hn. unfold Y1, sqmeet, curlywedge, fnum in Hn. simpl in Hn.
      apply zlt_min in Hn. destruct Hn as [Hn1 Hn2].
      destruct (choose_hi_W (snd I1) Z1 n E1 Z1ge A3 Hn2) as [c [Hc Hlt]].
      destruct (HJ c Hc) as (Hc1 & HN & HT).
      destruct (itv_above _ n HN) as [b [Hb Hbn]].
      { unfold sqmeet, curlywedge, Wi. simpl. apply zlt_min. auto. }
      exists b. split; [exists (b / c), c; apply HT; exact Hb|exact Hbn].
  - (* z *) apply reach_itv_of; auto. intros c Hc. destruct (HJ c Hc) as (_ & HN & HT).
    destruct (nonbot_mem _ HN) as [b Hb]. exists (b / c), b. apply HT. exact Hb.
Qed.

(** ** The divisions as unions of [fdiv+] relations (proof of Theorem 3). *)

Lemma div_opp_r : forall a b, b <> 0 -> a / (- b) = (- a) / b.
Proof.
  intros a b H. rewrite <- (Z.opp_involutive a) at 1. rewrite Z.div_opp_opp; auto.
Qed.

Lemma fdiv_union : forall a b c,
  (0 < c /\ a = b / c) \/ (0 < - c /\ a = (- b) / (- c)) <-> c <> 0 /\ a = b / c.
Proof.
  intros a b c. destruct (Z.lt_trichotomy c 0) as [H|[H|H]].
  - rewrite Z.div_opp_opp by lia. lia.
  - subst. lia.
  - lia.
Qed.

Lemma cdiv_union : forall a b c,
  (0 < c /\ - a = (- b) / c) \/ (0 < - c /\ - a = b / (- c)) <-> c <> 0 /\ a = - ((- b) / c).
Proof.
  intros a b c. destruct (Z.lt_trichotomy c 0) as [H|[H|H]].
  - rewrite div_opp_r by lia. lia.
  - subst. lia.
  - lia.
Qed.

Lemma ediv_union : forall a b c,
  (0 < c /\ a = b / c) \/ (0 < - c /\ - a = b / (- c)) <->
  c <> 0 /\ a = (if 0 <? c then b / c else - ((- b) / c)).
Proof.
  intros a b c. destruct (Z.ltb_spec 0 c).
  - lia.
  - destruct (Z.eq_dec c 0) as [->|Hc]; [lia|]. rewrite div_opp_r by lia. lia.
Qed.

Lemma tdiv_union : forall a b c,
  ((((0 < c /\ a = b / c) /\ 0 <= b) \/ ((0 < - c /\ - a = b / (- c)) /\ 0 <= b)) \/
   ((0 < c /\ - a = (- b) / c) /\ b <= 0)) \/ ((0 < - c /\ a = (- b) / (- c)) /\ b <= 0) <->
  c <> 0 /\ a = (if 0 <=? b * c then b / c else - ((- b) / c)).
Proof.
  intros a b c. destruct (Z.eq_dec c 0) as [->|Hc]; [lia|].
  rewrite div_opp_r, Z.div_opp_opp by lia.
  destruct (Z.lt_trichotomy b 0) as [Hb|[Hb|Hb]].
  - destruct (Z.leb_spec 0 (b * c)) as [Hm|Hm]; destruct (Z.lt_trichotomy c 0) as [Hs|[Hs|Hs]];
      try nia.
  - subst b. rewrite !Z.div_0_l by lia. simpl. try rewrite Z.div_0_l by lia. lia.
  - destruct (Z.leb_spec 0 (b * c)) as [Hm|Hm]; destruct (Z.lt_trichotomy c 0) as [Hs|[Hs|Hs]];
      try nia.
Qed.

Lemma mul_div_iff : forall a b c, c <> 0 -> (a = b * c <-> b = - ((- a) / c) /\ b = a / c).
Proof.
  intros a b c Hc. split.
  - intros ->. split.
    + rewrite <- Z.mul_opp_l. rewrite Z.div_mul by auto. lia.
    + rewrite Z.div_mul by auto. reflexivity.
  - intros [H1 H2]. pose proof (Z.div_mod a c Hc) as D1. pose proof (Z.div_mod (- a) c Hc) as D2.
    assert (E : (- a) / c = - b) by lia. rewrite E in D2. rewrite <- H2 in D1.
    destruct (Z_lt_le_dec 0 c).
    + pose proof (Z.mod_pos_bound a c ltac:(lia)). pose proof (Z.mod_pos_bound (- a) c ltac:(lia)).
      nia.
    + pose proof (Z.mod_neg_bound a c ltac:(lia)). pose proof (Z.mod_neg_bound (- a) c ltac:(lia)).
      nia.
Qed.

(* ======================================================================= *)
(** * Multiplication propagator of Apt and Zoeteweij (Figure 2)            *)
(* ======================================================================= *)

Definition mulcorners (xi zi : itv) : itv :=
  let a := fst xi in let b := snd xi in let c := fst zi in let d := snd zi in
  (zmin4 (zcdiv a c) (zcdiv a d) (zcdiv b c) (zcdiv b d),
   zmax4 (zfdiv a c) (zfdiv a d) (zfdiv b c) (zfdiv b d)).

Definition msym (xi : itv) : itv := (zmin (fst xi) (zneg (snd xi)), zmax (zneg (fst xi)) (snd xi)).

Definition mulback_body (xi zi : itv) : itv :=
  if znotin 0 zi then mulcorners xi zi
  else if znotin 0 xi then msym xi
  else itop.

(** [mulback([a,b],[c,d])]: the test [a > 0 \/ b < 0] is [0 notin [a,b]]. *)
Definition mulback (xi zi : itv) : itv :=
  if znotin 0 xi then irefine zi (neqzero zi) (mulback_body xi) else mulback_body xi zi.

(** Corners of [fdiv] for arbitrary extended integers. *)
Lemma zfdiv_corners_gen : forall yl yu zl zu p q, zle yl p -> zle p yu ->
  zle zl q -> zle q zu -> zle (Fin 1) zl ->
  zle (zmin4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu)) (zfdiv p q) /\
  zle (zfdiv p q) (zmax4 (zfdiv yl zl) (zfdiv yl zu) (zfdiv yu zl) (zfdiv yu zu)).
Proof.
  intros yl yu zl zu p q Hb1 Hb2 Hc1 Hc2 Hz.
  assert (Hc : zle (Fin 1) q) by (eapply zle_trans; eauto).
  unfold zmin4, zmax4. split.
  - eapply zle_trans; [|apply (zfdiv_mono_num yl p q Hc Hb1)].
    rewrite !zmin_le.
    destruct (zle_dec (Fin 0) yl) as [Hy|Hy].
    + right. left. apply zfdiv_anti_den; auto.
    + left. apply zfdiv_mono_den_neg; auto.
  - eapply zle_trans; [apply (zfdiv_mono_num p yu q Hc Hb2)|].
    rewrite !zle_max.
    destruct (zle_dec (Fin 0) yu) as [Hy|Hy].
    + right. right. left. apply zfdiv_anti_den; auto.
    + right. right. right. apply zfdiv_mono_den_neg; eauto using zle_trans.
Qed.

Lemma zfdiv_negneg : forall p q, zlt q (Fin 0) -> zfdiv (zneg p) (zneg q) = zfdiv p q.
Proof.
  intros [|x|] [|y|] H; unfold zlt in H; simpl in H; try (exfalso; apply H; auto; fail);
    unfold zfdiv, zneg, zltb; simpl; zbools; simpl; auto; try lia.
  f_equal. apply Z.div_opp_opp. lia.
Qed.

Lemma zmax4_perm : forall p1 p2 p3 p4, zle (zmax4 p4 p3 p2 p1) (zmax4 p1 p2 p3 p4).
Proof.
  intros. unfold zmax4. rewrite !zmax_le, !zle_max.
  pose proof (zle_refl p1). pose proof (zle_refl p2). pose proof (zle_refl p3).
  pose proof (zle_refl p4). tauto.
Qed.

Lemma zle_neg_fin : forall p, zlt p (Fin 0) -> zle (Fin 1) (zneg p).
Proof. intros [|x|] H; unfold zlt in H; simpl in *; auto; lia. Qed.

(** Every point of a sign-definite box lies below the maximum floor corner
    and above the minimum ceiling corner. *)
Lemma corner_hi_max : forall a b c d p q, zle a p -> zle p b -> zle c q -> zle q d ->
  (zle (Fin 1) c \/ zlt d (Fin 0)) ->
  zle (zfdiv p q) (zmax4 (zfdiv a c) (zfdiv a d) (zfdiv b c) (zfdiv b d)).
Proof.
  intros a b c d p q H1 H2 H3 H4 [Hc|Hd].
  - apply (zfdiv_corners_gen a b c d p q); auto.
  - assert (Hq : zlt q (Fin 0)) by (eapply zle_lt_trans; eauto).
    assert (Hc : zlt c (Fin 0)) by (eapply zle_lt_trans; [exact H3|exact Hq]).
    rewrite <- (zfdiv_negneg p q Hq), <- (zfdiv_negneg a c Hc), <- (zfdiv_negneg a d Hd),
      <- (zfdiv_negneg b c Hc), <- (zfdiv_negneg b d Hd).
    destruct (zfdiv_corners_gen (zneg b) (zneg a) (zneg d) (zneg c) (zneg p) (zneg q)) as [_ H].
    { apply zle_neg. exact H2. }
    { apply zle_neg. exact H1. }
    { apply zle_neg. exact H4. }
    { apply zle_neg. exact H3. }
    { apply (zle_neg_fin d Hd). }
    eapply zle_trans; [exact H|]. apply zmax4_perm.
Qed.

Lemma corner_lo_min : forall a b c d p q, zle a p -> zle p b -> zle c q -> zle q d ->
  (zle (Fin 1) c \/ zlt d (Fin 0)) ->
  zle (zmin4 (zcdiv a c) (zcdiv a d) (zcdiv b c) (zcdiv b d)) (zcdiv p q).
Proof.
  intros a b c d p q H1 H2 H3 H4 Hs.
  pose proof (corner_hi_max (zneg b) (zneg a) c d (zneg p) q) as H.
  rewrite !zle_neg in H. specialize (H H2 H1 H3 H4 Hs).
  unfold zcdiv, zmin4. rewrite !zmin_le. unfold zmax4 in H. rewrite !zle_max in H.
  rewrite !zle_neg. tauto.
Qed.

Lemma znotin0_sign : forall i, znotin 0 i = true -> zle (Fin 1) (fst i) \/ zlt (snd i) (Fin 0).
Proof.
  intros [c d] H. unfold znotin in H. simpl in H. apply orb_true_iff in H.
  destruct H as [H|H]; apply zltb_spec in H; [left|right; exact H].
  destruct c as [|x|]; unfold zlt in H; simpl in *; auto; lia.
Qed.

Lemma mulcorners_bounds : forall xi zi X Z, mem X xi -> mem Z zi -> znotin 0 zi = true ->
  zle (fst (mulcorners xi zi)) (Fin (- ((- X) / Z))) /\ zle (Fin (X / Z)) (snd (mulcorners xi zi)).
Proof.
  intros [a b] [c d] X Z [H1 H2] [H3 H4] Hs. apply znotin0_sign in Hs. simpl in *. split.
  - exact (corner_lo_min a b c d (Fin X) (Fin Z) H1 H2 H3 H4 Hs).
  - exact (corner_hi_max a b c d (Fin X) (Fin Z) H1 H2 H3 H4 Hs).
Qed.

Lemma div_le_abs : forall x z, z <> 0 -> x / z <= Z.abs x.
Proof.
  intros x z Hz. destruct (Z_lt_le_dec 0 z) as [H|H].
  - pose proof (div_le_iff x z (Z.abs x) H). nia.
  - rewrite <- (Z.div_opp_opp x z) by lia. pose proof (div_le_iff (- x) (- z) (Z.abs x)). nia.
Qed.

Lemma msym_bounds : forall xi X Z, mem X xi -> Z <> 0 ->
  zle (fst (msym xi)) (Fin (- ((- X) / Z))) /\ zle (Fin (X / Z)) (snd (msym xi)).
Proof.
  intros [a b] X Z [H1 H2] Hz. unfold msym. simpl in *.
  pose proof (div_le_abs X Z Hz). pose proof (div_le_abs (- X) Z Hz). rewrite Z.abs_opp in *.
  destruct a as [|p|], b as [|q|]; unfold zmin, zmax, zneg; simpl in *; zbools; simpl; split;
    auto; lia.
Qed.

Lemma mulback_body_bounds : forall xi zi X Z, mem X xi -> mem Z zi -> Z <> 0 ->
  zle (fst (mulback_body xi zi)) (Fin (- ((- X) / Z))) /\
  zle (Fin (X / Z)) (snd (mulback_body xi zi)).
Proof.
  intros xi zi X Z HX HZ Hz. unfold mulback_body.
  destruct (znotin 0 zi) eqn:D; [apply mulcorners_bounds; auto|].
  destruct (znotin 0 xi); [apply msym_bounds; auto|]. split; simpl; auto.
Qed.

(** Bounds of [mulback]: for [X] in [xi] and non-zero [Z] in [zi],
    [mulback(xi, zi)] lies between [ceil(X/Z)] and [floor(X/Z)]. *)
Lemma mulback_bounds : forall xi zi X Z, mem X xi -> mem Z zi -> Z <> 0 ->
  zle (fst (mulback xi zi)) (Fin (- ((- X) / Z))) /\ zle (Fin (X / Z)) (snd (mulback xi zi)).
Proof.
  intros xi zi X Z HX HZ Hz. unfold mulback.
  destruct (znotin 0 xi); [|apply mulback_body_bounds; auto].
  unfold irefine.
  assert (Hm : mem Z (sqmeet zi (neqzero zi))) by (apply mem_meet; split; auto; apply neqzero_sound; auto).
  replace (isbotb (sqmeet zi (neqzero zi))) with false
    by (symmetry; apply isbotb_false; apply (mem_nonbot Z); exact Hm).
  apply mulback_body_bounds; auto.
Qed.

Lemma mulback_sound : forall xi zi X Y Z, mem X xi -> mem Z zi -> X = Y * Z -> mem Y (mulback xi zi).
Proof.
  intros xi zi X Y Z HX HZ HE. destruct (Z.eq_dec Z 0) as [->|Hz].
  - assert (HX0 : mem 0 xi) by (replace 0 with X by lia; exact HX).
    assert (E1 : znotin 0 xi = false) by (destruct (znotin 0 xi) eqn:E; auto;
      apply znotin_spec in E; contradiction).
    assert (E2 : znotin 0 zi = false) by (destruct (znotin 0 zi) eqn:E; auto;
      apply znotin_spec in E; contradiction).
    unfold mulback, mulback_body. rewrite E1, E2. split; simpl; auto.
  - destruct (mulback_bounds xi zi X Z HX HZ Hz) as [L U].
    apply (mul_div_iff X Y Z Hz) in HE. destruct HE as [E1 E2].
    split; [rewrite E1|rewrite E2]; auto.
Qed.

(** Monotonicity of [mulback]. *)
Lemma znotin_anti : forall v i j, sqle i j -> znotin v j = true -> znotin v i = true.
Proof.
  intros v i j H Hj. apply znotin_spec. apply znotin_spec in Hj. intro Hi. apply Hj.
  apply (proj1 (sqle_sub _ _) H). exact Hi.
Qed.

Lemma znotin_neq : forall v w i, znotin v i = true -> mem w i -> w <> v.
Proof. intros v w i H Hw ->. apply znotin_spec in H. contradiction. Qed.

Lemma sqle_top : forall i, sqle i itop.
Proof. intros i. right. exact (conj (zle_NInf (fst i)) (zle_PInf (snd i))). Qed.

Lemma preceq_bounds : forall i j, ~ isbot i -> sqle i j ->
  zle (fst j) (fst i) /\ zle (snd i) (snd j).
Proof. intros i j Hi H. exact (sqle_nonbot_preceq i j H Hi). Qed.

Lemma mulcorners_mono : forall xi zi xi' zi', ~ isbot xi -> ~ isbot zi ->
  sqle xi xi' -> sqle zi zi' -> znotin 0 zi' = true ->
  sqle (mulcorners xi zi) (mulcorners xi' zi').
Proof.
  intros [a b] [c d] [a' b'] [c' d'] Hx Hz H1 H2 Hs.
  apply znotin0_sign in Hs. simpl in Hs.
  destruct (preceq_bounds _ _ Hx H1) as [A1 A2]. destruct (preceq_bounds _ _ Hz H2) as [C1 C2].
  pose proof (proj1 (nonbot_iff _ _) Hx) as (Hab & _). pose proof (proj1 (nonbot_iff _ _) Hz) as (Hcd & _).
  simpl in *. right. unfold mulcorners. simpl. split.
  - unfold zmin4 at 2. cbn [fst snd]. rewrite !zle_min.
    repeat split; apply corner_lo_min; eauto using zle_trans.
  - unfold zmax4 at 1. cbn [fst snd]. rewrite !zmax_le.
    repeat split; apply corner_hi_max; eauto using zle_trans.
Qed.

Lemma zfdiv_abs : forall p q, (zle (Fin 1) q \/ zlt q (Fin 0)) -> zle (zfdiv p q) (zmax (zneg p) p).
Proof.
  intros [|x|] [|y|] H; unfold zlt in H; simpl in H; unfold zfdiv, zmax, zneg, zltb; simpl;
    zbools; simpl; auto; try (destruct H; lia); try lia.
  - pose proof (div_le_abs x y ltac:(destruct H; lia)). lia.
  - pose proof (div_le_abs x y ltac:(destruct H; lia)). lia.
Qed.

Lemma zneg_zmax_self : forall p, zneg (zmax p (zneg p)) = zmin p (zneg p).
Proof. intros [|x|]; unfold zmax, zmin, zneg; simpl; zbools; simpl; auto; f_equal; lia. Qed.

Lemma zcdiv_abs : forall p q, (zle (Fin 1) q \/ zlt q (Fin 0)) -> zle (zmin p (zneg p)) (zcdiv p q).
Proof.
  intros p q H. pose proof (zfdiv_abs (zneg p) q H) as H1. rewrite zneg_involutive in H1.
  unfold zcdiv. rewrite <- zneg_zmax_self. apply zle_neg. eapply zle_trans; [exact H1|].
  rewrite zmax_le. split; [apply zmax_ge_l|apply zmax_ge_r].
Qed.

Lemma mulcorners_msym : forall xi zi, ~ isbot xi -> ~ isbot zi -> znotin 0 zi = true ->
  sqle (mulcorners xi zi) (msym xi).
Proof.
  intros [a b] [c d] Hx Hz Hs. apply znotin0_sign in Hs. simpl in Hs.
  pose proof (proj1 (nonbot_iff _ _) Hx) as (Hab & _). pose proof (proj1 (nonbot_iff _ _) Hz) as (Hcd & _).
  assert (Sc : zle (Fin 1) c \/ zlt c (Fin 0)) by
    (destruct Hs as [Hs|Hs]; [left; auto|right; eapply zle_lt_trans; eauto]).
  assert (Sd : zle (Fin 1) d \/ zlt d (Fin 0)) by
    (destruct Hs as [Hs|Hs]; [left; eapply zle_trans; eauto|right; auto]).
  assert (Lo : forall p q, zle a p -> zle p b -> (zle (Fin 1) q \/ zlt q (Fin 0)) ->
             zle (zmin a (zneg b)) (zcdiv p q)).
  { intros p q Hp1 Hp2 Hq. eapply zle_trans; [|apply (zcdiv_abs p q Hq)].
    rewrite zle_min. split; [eapply zle_trans; [apply zmin_le_l|exact Hp1]|].
    eapply zle_trans; [apply zmin_le_r|]. apply zle_neg. exact Hp2. }
  assert (Hi : forall p q, zle a p -> zle p b -> (zle (Fin 1) q \/ zlt q (Fin 0)) ->
             zle (zfdiv p q) (zmax (zneg a) b)).
  { intros p q Hp1 Hp2 Hq. eapply zle_trans; [apply (zfdiv_abs p q Hq)|].
    rewrite zmax_le. split; [eapply zle_trans; [|apply zmax_ge_l]; apply zle_neg; exact Hp1|].
    eapply zle_trans; [exact Hp2|apply zmax_ge_r]. }
  right. unfold mulcorners, msym. simpl. split; cbn [fst snd].
  - unfold zmin4. rewrite !zle_min. repeat split; apply Lo; auto using zle_refl.
  - unfold zmax4. rewrite !zmax_le. repeat split; apply Hi; auto using zle_refl.
Qed.

Lemma msym_mono : forall xi xi', ~ isbot xi -> sqle xi xi' -> sqle (msym xi) (msym xi').
Proof.
  intros [a b] [a' b'] Hx H. destruct (preceq_bounds _ _ Hx H) as [A1 A2]. simpl in *.
  right. unfold msym. simpl. split; cbn [fst snd].
  - rewrite zle_min. split.
    + eapply zle_trans; [apply zmin_le_l|exact A1].
    + eapply zle_trans; [apply zmin_le_r|]. apply zle_neg. exact A2.
  - rewrite zmax_le. split.
    + eapply zle_trans; [|apply zmax_ge_l]. apply zle_neg. exact A1.
    + eapply zle_trans; [exact A2|apply zmax_ge_r].
Qed.

Lemma isim_mem : forall v i j, isim i j -> mem v i -> mem v j.
Proof.
  intros v i j [[Bi _]|E] H; [exfalso; apply (isbot_nomem v i Bi H)|subst; exact H].
Qed.

Lemma neqzero_mono : forall i j, sqle i j -> sqle (sqmeet i (neqzero i)) (sqmeet j (neqzero j)).
Proof.
  intros i j H. apply sqle_sub. intros v Hv. apply mem_meet in Hv. destruct Hv as [Hv1 Hv2].
  apply mem_meet. split; [apply (proj1 (sqle_sub _ _) H); exact Hv1|].
  pose proof (proj1 (proj2 interval_arith_best) i) as Ei.
  pose proof (proj1 (proj2 interval_arith_best) j) as Ej.
  apply (isim_mem v _ _ (proj1 (proj2 isim_equiv) _ _ Ej)).
  apply (proj1 (sqle_sub _ _) (alpha_i_mono (fun v => mem v i /\ v <> 0) (fun v => mem v j /\ v <> 0)
          (fun w Hw => conj (proj1 (sqle_sub _ _) H w (proj1 Hw)) (proj2 Hw)))).
  apply (isim_mem v _ _ Ei). exact Hv2.
Qed.

Lemma mulback_body_mono : forall xi zi xi' zi', ~ isbot xi -> ~ isbot zi ->
  sqle xi xi' -> sqle zi zi' -> sqle (mulback_body xi zi) (mulback_body xi' zi').
Proof.
  intros xi zi xi' zi' Hx Hz H1 H2. unfold mulback_body.
  destruct (znotin 0 zi') eqn:D'.
  { rewrite (znotin_anti 0 zi zi' H2 D'). apply mulcorners_mono; auto. }
  destruct (znotin 0 xi') eqn:C'; [|apply sqle_top].
  rewrite (znotin_anti 0 xi xi' H1 C').
  destruct (znotin 0 zi) eqn:D.
  - eapply sqle_trans; [apply mulcorners_msym; auto|apply msym_mono; auto].
  - apply msym_mono; auto.
Qed.

Lemma mulback_mono : forall xi zi xi' zi', ~ isbot xi -> ~ isbot zi ->
  sqle xi xi' -> sqle zi zi' -> sqle (mulback xi zi) (mulback xi' zi').
Proof.
  intros xi zi xi' zi' Hx Hz H1 H2. unfold mulback, irefine.
  assert (Hr : sqle (sqmeet zi (neqzero zi)) (sqmeet zi' (neqzero zi'))) by (apply neqzero_mono; auto).
  destruct (znotin 0 xi') eqn:C'.
  - rewrite (znotin_anti 0 xi xi' H1 C').
    destruct (isbotb (sqmeet zi (neqzero zi))) eqn:B; [left; apply isbotb_spec; exact B|].
    destruct (isbotb (sqmeet zi' (neqzero zi'))) eqn:B'.
    + exfalso. apply isbotb_false in B. apply B. apply isbotb_spec in B'.
      exact (sqle_bot _ _ Hr B').
    + apply mulback_body_mono; auto. apply isbotb_false. exact B.
  - destruct (znotin 0 xi); [|apply mulback_body_mono; auto].
    destruct (isbotb (sqmeet zi (neqzero zi))) eqn:B; [left; apply isbotb_spec; exact B|].
    apply mulback_body_mono; auto; [apply isbotb_false; exact B|].
    eapply sqle_trans; [apply meet_sub_l|exact H2].
Qed.

(* ======================================================================= *)
(** * Variables, assignments, constraints (Section 2)                      *)
(* ======================================================================= *)

Section Vars.

(** [X] is a finite set of variables with decidable equality. *)
Variable X : Type.
Hypothesis X_eq_dec : forall a b : X, {a = b} + {a <> b}.
Variable Xs : list X.
Hypothesis X_finite : forall x, In x Xs.

Definition Asn : Type := X -> Z.
(** The concrete domain [P(Asn)] ordered by inclusion. *)
Definition cset : Type := Asn -> Prop.
Definition csub (P Q : cset) : Prop := forall a, P a -> Q a.

Inductive cons : Type :=
| CAdd (x y z : X)      (* x = y + z *)
| CSub (x y z : X)      (* x = y - z *)
| CMul (x y z : X)      (* x = y * z *)
| CFdiv (x y z : X)     (* x = fdiv(y,z) *)
| CCdiv (x y z : X)     (* x = cdiv(y,z) *)
| CTdiv (x y z : X)     (* x = tdiv(y,z) *)
| CEdiv (x y z : X)     (* x = ediv(y,z) *)
| CFdivPos (x y z : X). (* x = fdiv+(y,z) *)

Definition rel_fdiv (x y z : X) : cset :=
  fun a => a z <> 0 /\ a x = Rfloor (rdiv (a y) (a z)).

(** The relation [rel] of Section 2 (divisions are defined with the floor
    and ceiling of the real division). *)
Definition rel (c : cons) : cset :=
  match c with
  | CAdd x y z => fun a => a x = a y + a z
  | CSub x y z => fun a => a x = a y - a z
  | CMul x y z => fun a => a x = a y * a z
  | CFdiv x y z => rel_fdiv x y z
  | CCdiv x y z => fun a => a z <> 0 /\ a x = Rceil (rdiv (a y) (a z))
  | CTdiv x y z => fun a => a z <> 0 /\
      a x = (if Rle_dec 0 (rdiv (a y) (a z)) then Rfloor (rdiv (a y) (a z))
             else Rceil (rdiv (a y) (a z)))
  | CEdiv x y z => fun a => a z <> 0 /\
      a x = (if Z_gt_dec (a z) 0 then Rfloor (rdiv (a y) (a z))
             else Rceil (rdiv (a y) (a z)))
  | CFdivPos x y z => fun a => rel_fdiv x y z a /\ a z > 0
  end.

(** Integer characterizations of the division relations. *)
Lemma rel_fdiv_iff : forall x y z a, rel (CFdiv x y z) a <-> a z <> 0 /\ a x = a y / a z.
Proof.
  intros x y z a. simpl. unfold rel_fdiv. split; intros [H1 H2]; split; auto;
  rewrite H2; [|symmetry]; apply Zdiv_floor; auto.
Qed.

Lemma rel_cdiv_iff : forall x y z a, rel (CCdiv x y z) a <-> a z <> 0 /\ a x = - ((- a y) / a z).
Proof.
  intros x y z a. simpl. split; intros [H1 H2]; split; auto;
  rewrite H2; [|symmetry]; apply Zcdiv_ceil; auto.
Qed.

Lemma rel_tdiv_iff : forall x y z a, rel (CTdiv x y z) a <->
  a z <> 0 /\ a x = (if 0 <=? a y * a z then a y / a z else - ((- a y) / a z)).
Proof.
  intros x y z a. simpl.
  assert (Hc : a z <> 0 ->
    (if Rle_dec 0 (rdiv (a y) (a z)) then Rfloor (rdiv (a y) (a z)) else Rceil (rdiv (a y) (a z))) =
    (if 0 <=? a y * a z then a y / a z else - ((- a y) / a z))).
  { intros H. pose proof (rdiv_nonneg (a y) (a z) H) as Hn.
    destruct (Rle_dec 0 (rdiv (a y) (a z))) as [Hr|Hr]; destruct (Z.leb_spec 0 (a y * a z)) as [Hz|Hz].
    - apply Zdiv_floor; auto.
    - exfalso. apply Hn in Hr. lia.
    - exfalso. apply Hr. apply Hn. exact Hz.
    - apply Zcdiv_ceil; auto. }
  split; intros [H1 H2]; split; auto; rewrite H2; [|symmetry]; apply Hc; auto.
Qed.

Lemma rel_ediv_iff : forall x y z a, rel (CEdiv x y z) a <->
  a z <> 0 /\ a x = (if 0 <? a z then a y / a z else - ((- a y) / a z)).
Proof.
  intros x y z a. simpl.
  assert (Hc : a z <> 0 ->
    (if Z_gt_dec (a z) 0 then Rfloor (rdiv (a y) (a z)) else Rceil (rdiv (a y) (a z))) =
    (if 0 <? a z then a y / a z else - ((- a y) / a z))).
  { intros H. destruct (Z_gt_dec (a z) 0); destruct (Z.ltb_spec 0 (a z)); try lia.
    - apply Zdiv_floor; auto.
    - apply Zcdiv_ceil; auto. }
  split; intros [H1 H2]; split; auto; rewrite H2; [|symmetry]; apply Hc; auto.
Qed.

Lemma rel_fdivpos_iff : forall x y z a, rel (CFdivPos x y z) a <-> 0 < a z /\ a x = a y / a z.
Proof.
  intros x y z a. change (rel (CFdiv x y z) a /\ a z > 0 <-> 0 < a z /\ a x = a y / a z).
  rewrite rel_fdiv_iff. lia.
Qed.

(** Concrete propagators [S[c] P = P inter rel(c)]. *)
Definition Sc (c : cons) (P : cset) : cset := fun a => P a /\ rel c a.

Lemma Sc_compose : forall cs P a,
  compose (map Sc cs) P a <-> P a /\ (forall c, In c cs -> rel c a).
Proof.
  induction cs as [|c cs IH]; intros P a; simpl.
  - split; [intros H; split; auto; intros c []|tauto].
  - unfold Sc at 1. rewrite IH. split.
    + intros [[HP Hcs] Hc]. split; auto. intros c' [<-|Hc']; auto.
    + intros [HP Hall]. split; [split; auto|]; auto.
Qed.

(** ** [autorocq 1] The concrete propagators, and any composition of them,
    are (lower) closure operators on [P(Asn)]. *)
Theorem concrete_closure : forall cs, closure_op csub (compose (map Sc cs)).
Proof.
  intros cs. split; [|split].
  - intros P Q H a. rewrite !Sc_compose. intros [HP Hc]. split; auto.
  - intros P a. rewrite Sc_compose. tauto.
  - intros P. split; intros a; rewrite !Sc_compose; tauto.
Qed.

Corollary concrete_closure_single : forall c, closure_op csub (Sc c).
Proof.
  intros c. pose proof (concrete_closure (c :: nil)) as H. simpl in H.
  destruct H as [Hm [Hr Hi]]. split; [|split].
  - intros P Q HPQ a [HP Hc]. split; auto.
  - intros P a [HP _]. exact HP.
  - intros P. split; intros a; unfold Sc; tauto.
Qed.

Lemma csub_preorder : preorder csub.
Proof. split; [intros P a H; exact H|intros P Q R H1 H2 a H; auto]. Qed.

(* ----------------------------------------------------------------------- *)
(** ** Cartesian abstraction [D] *)

Definition domx : Type := X -> Z -> Prop.
Definition isbot_x (d : domx) : Prop := exists x, forall v, ~ d x v.
(** [sim_x]: all bottom domain functions are equivalent; sets are compared
    extensionally. *)
Definition sim_x (d d' : domx) : Prop :=
  (isbot_x d /\ isbot_x d') \/ (forall x v, d x v <-> d' x v).
Definition le_x (d d' : domx) : Prop := isbot_x d \/ (forall x v, d x v -> d' x v).

Lemma le_x_bot : forall d d', le_x d d' -> isbot_x d' -> isbot_x d.
Proof.
  intros d d' [H|H] [x Hx]; auto. exists x. intros v Hv. apply (Hx v). auto.
Qed.

Lemma le_x_refl : forall d, le_x d d.
Proof. intros d. right. auto. Qed.

Lemma le_x_trans : forall d1 d2 d3, le_x d1 d2 -> le_x d2 d3 -> le_x d1 d3.
Proof.
  intros d1 d2 d3 H1 H2. destruct (classic (isbot_x d1)) as [B|NB]; [left; exact B|].
  destruct H1 as [H1|H1]; [contradiction|].
  destruct H2 as [H2|H2].
  - exfalso. apply NB. apply (le_x_bot d1 d2); [right; exact H1|exact H2].
  - right. auto.
Qed.

Lemma sim_x_le : forall d d', sim_x d d' <-> le_x d d' /\ le_x d' d.
Proof.
  intros d d'. split.
  - intros [[H1 H2]|H]; [split; left; auto|split; right; intros x v; apply H].
  - intros [H1 H2]. destruct (classic (isbot_x d)) as [B|NB].
    + left. split; auto. destruct H2 as [H2|H2]; auto.
      destruct B as [x Hx]. exists x. intros v Hv. apply (Hx v). auto.
    + right. destruct H1 as [H1|H1]; [contradiction|].
      destruct H2 as [H2|H2].
      * exfalso. apply NB. apply (le_x_bot d d'); [right; exact H1|exact H2].
      * intros x v. split; auto.
Qed.

Lemma D_po : partial_order_mod le_x sim_x.
Proof.
  split; [|split; [|split; [|split]]].
  - intros d. right. tauto.
  - intros d d' H. apply sim_x_le in H. apply sim_x_le. tauto.
  - intros d1 d2 d3 H1 H2. apply sim_x_le in H1. apply sim_x_le in H2. apply sim_x_le.
    destruct H1, H2. split; eapply le_x_trans; eauto.
  - split; [exact le_x_refl|exact le_x_trans].
  - exact sim_x_le.
Qed.

(** ** [autorocq 2] [D] is a complete lattice. *)
Theorem D_complete_lattice : complete_lattice_mod le_x sim_x.
Proof.
  split; [exact D_po|split].
  - intros S. exists (fun x v => exists d, S d /\ ~ isbot_x d /\ d x v). split.
    + intros d Hd. destruct (classic (isbot_x d)) as [B|NB]; [left; exact B|right].
      intros x v Hv. exists d. auto.
    + intros u Hu. right. intros x v [d [Hd [NB Hv]]].
      destruct (Hu d Hd) as [B|H]; [contradiction|]. auto.
  - intros S. exists (fun x v => forall d, S d -> d x v). split.
    + intros d Hd. right. intros x v Hv. apply Hv. exact Hd.
    + intros l Hl. destruct (classic (isbot_x l)) as [B|NB]; [left; exact B|right].
      intros x v Hv d Hd. destruct (Hl d Hd) as [B|H]; [contradiction|]. auto.
Qed.

Definition alpha_x (P : cset) : domx := fun x v => exists a, P a /\ a x = v.
Definition gamma_x (d : domx) : cset := fun a => forall x, d x (a x).

(** ** [autorocq 3] [<alpha_x, gamma_x>] is a Galois connection. *)
Theorem galois_x : galois csub le_x alpha_x gamma_x.
Proof.
  intros P d. split.
  - intros [[x Hx]|H] a Ha.
    + exfalso. apply (Hx (a x)). exists a. auto.
    + intros x. apply H. exists a. auto.
  - intros H. destruct (classic (exists a, P a)) as [[a0 Ha0]|NP].
    + right. intros x v [a [Ha <-]]. apply H. exact Ha.
    + destruct (classic (exists x0 : X, True)) as [[x0 _]|NX].
      * left. exists x0. intros v [a [Ha _]]. apply NP. exists a. exact Ha.
      * right. intros x. exfalso. apply NX. exists x. auto.
Qed.

(** Propagators [S_x[c] = alpha_x o S[c] o gamma_x]. *)
Definition Sx (c : cons) (d : domx) : domx := alpha_x (Sc c (gamma_x d)).

(* ----------------------------------------------------------------------- *)
(** ** Interval abstraction [I] *)

Definition dom : Type := X -> itv.
Definition isbotI (d : dom) : Prop := exists x, isbot (d x).
Definition isbotIb (d : dom) : bool := existsb (fun x => isbotb (d x)) Xs.
Definition simI (d d' : dom) : Prop := (isbotI d /\ isbotI d') \/ (forall x, d x = d' x).
Definition leI (d d' : dom) : Prop := isbotI d \/ (forall x, sqle (d x) (d' x)).
Definition joinI (d d' : dom) : dom :=
  if isbotIb d then d' else if isbotIb d' then d else fun x => sqjoin (d x) (d' x).
Definition meetI (d d' : dom) : dom := fun x => sqmeet (d x) (d' x).

Definition alpha_I (d : domx) : dom := fun x => alpha_i (d x).
Definition gamma_I (d : dom) : domx := fun x => gamma_i (d x).

(** Concretization of a domain function into sets of assignments. *)
Definition gammaA (d : dom) : cset := gamma_x (gamma_I d).
Definition alphaA (P : cset) : dom := alpha_I (alpha_x P).

Lemma isbotIb_spec : forall d, isbotIb d = true <-> isbotI d.
Proof.
  intros d. unfold isbotIb, isbotI. rewrite existsb_exists. split.
  - intros [x [_ H]]. exists x. apply isbotb_spec. exact H.
  - intros [x H]. exists x. split; [apply X_finite|apply isbotb_spec; exact H].
Qed.

Lemma isbotIb_false : forall d, isbotIb d = false <-> ~ isbotI d.
Proof. intros d. rewrite <- isbotIb_spec. destruct (isbotIb d); split; congruence. Qed.

(** An element of a non-empty interval. *)
Definition ipick (i : itv) : Z :=
  match fst i with Fin a => a | _ => match snd i with Fin b => b | _ => 0 end end.

Lemma ipick_mem : forall i, ~ isbot i -> mem (ipick i) i.
Proof.
  intros [l u] H. apply nonbot_iff in H. destruct H as (H1 & H2 & H3).
  unfold ipick, mem. simpl. destruct l, u; simpl in *; try congruence; try lia; auto.
Qed.

Definition aupd (a : Asn) (w : X) (v : Z) : Asn := fun x => if X_eq_dec x w then v else a x.

Lemma aupd_eq : forall a w v, aupd a w v w = v.
Proof. intros. unfold aupd. destruct (X_eq_dec w w); congruence. Qed.
Lemma aupd_neq : forall a w v x, x <> w -> aupd a w v x = a x.
Proof. intros. unfold aupd. destruct (X_eq_dec x w); congruence. Qed.

Lemma gammaA_nonbot : forall d, ~ isbotI d -> gammaA d (fun x => ipick (d x)).
Proof.
  intros d H x. apply ipick_mem. intro Hb. apply H. exists x. exact Hb.
Qed.

Lemma gammaA_aupd : forall d a w v, gammaA d a -> mem v (d w) -> gammaA d (aupd a w v).
Proof.
  intros d a w v Ha Hv x. unfold aupd. destruct (X_eq_dec x w) as [->|]; auto.
Qed.

Lemma isbotI_gamma : forall d, isbotI d <-> forall a, ~ gammaA d a.
Proof.
  intros d. split.
  - intros [x Hx] a Ha. apply (isbot_nomem (a x) (d x) Hx). apply Ha.
  - intros H. apply NNPP. intro NB. apply (H _ (gammaA_nonbot d NB)).
Qed.

Lemma leI_gamma : forall d d', leI d d' <-> csub (gammaA d) (gammaA d').
Proof.
  intros d d'. split.
  - intros [B|H] a Ha.
    + exfalso. rewrite isbotI_gamma in B. apply (B a Ha).
    + intros x. apply (proj1 (sqle_sub _ _) (H x)). apply Ha.
  - intros H. destruct (classic (isbotI d)) as [B|NB]; [left; exact B|right].
    intros x. apply sqle_sub. intros v Hv.
    pose proof (H _ (gammaA_aupd d _ x v (gammaA_nonbot d NB) Hv) x) as Hx.
    unfold gamma_I, gamma_i in Hx. rewrite aupd_eq in Hx. exact Hx.
Qed.

Lemma simI_gamma : forall d d', simI d d' <-> (forall a, gammaA d a <-> gammaA d' a).
Proof.
  intros d d'. split.
  - intros [[B1 B2]|E] a.
    + rewrite isbotI_gamma in B1, B2. split; intro H; exfalso; [apply (B1 a)|apply (B2 a)]; auto.
    + unfold gammaA, gamma_x, gamma_I. split; intros H x; [rewrite <- E|rewrite E]; apply H.
  - intros H. destruct (classic (isbotI d)) as [B|NB].
    + left. split; auto. rewrite isbotI_gamma in *. intros a Ha. apply (B a). apply H. exact Ha.
    + right. intros x.
      assert (L1 : leI d d') by (apply leI_gamma; intros a; apply H).
      assert (L2 : leI d' d) by (apply leI_gamma; intros a; apply H).
      destruct L1 as [B|L1]; [contradiction|].
      destruct L2 as [B|L2].
      * exfalso. apply NB. apply isbotI_gamma. intros a Ha. rewrite isbotI_gamma in B.
        apply (B a). apply H. exact Ha.
      * destruct (proj2 (isim_sqle (d x) (d' x)) (conj (L1 x) (L2 x))) as [[Bx _]|E]; auto.
        exfalso. apply NB. exists x. exact Bx.
Qed.

Lemma leI_refl : forall d, leI d d.
Proof. intros d. apply leI_gamma. intros a H. exact H. Qed.

Lemma leI_trans : forall d1 d2 d3, leI d1 d2 -> leI d2 d3 -> leI d1 d3.
Proof. intros d1 d2 d3 H1 H2. rewrite leI_gamma in *. intros a H. auto. Qed.

Lemma leI_preorder : preorder leI.
Proof. split; [exact leI_refl|exact leI_trans]. Qed.

Lemma simI_leI : forall d d', simI d d' <-> leI d d' /\ leI d' d.
Proof.
  intros d d'. rewrite simI_gamma, !leI_gamma. unfold csub. split.
  - intros H. split; intros a; apply H.
  - intros [H1 H2] a. split; auto.
Qed.

Lemma I_po : partial_order_mod leI simI.
Proof.
  split; [|split; [|split; [|split]]].
  - intros d. apply simI_leI. split; apply leI_refl.
  - intros d d' H. apply simI_leI in H. apply simI_leI. tauto.
  - intros d1 d2 d3 H1 H2. apply simI_leI in H1. apply simI_leI in H2. apply simI_leI.
    destruct H1, H2. split; eapply leI_trans; eauto.
  - exact leI_preorder.
  - exact simI_leI.
Qed.

Lemma gammaA_meetI : forall d d' a, gammaA (meetI d d') a <-> gammaA d a /\ gammaA d' a.
Proof.
  intros d d' a. unfold gammaA, gamma_x, gamma_I, gamma_i, meetI. split.
  - intros H. split; intros x; apply (proj1 (mem_meet _ _ _) (H x)).
  - intros [H1 H2] x. apply mem_meet. auto.
Qed.

Lemma joinI_lub : forall d d', is_lub leI (pair_set d d') (joinI d d').
Proof.
  intros d d'. unfold joinI. split.
  - intros c [->| ->].
    + destruct (isbotIb d) eqn:E1; [left; apply isbotIb_spec; exact E1|].
      destruct (isbotIb d') eqn:E2; [apply leI_refl|].
      right. intros x. apply (proj1 (sqjoin_lub (d x) (d' x))). left. reflexivity.
    + destruct (isbotIb d) eqn:E1; [apply leI_refl|].
      destruct (isbotIb d') eqn:E2; [left; apply isbotIb_spec; exact E2|].
      right. intros x. apply (proj1 (sqjoin_lub (d x) (d' x))). right. reflexivity.
  - intros u Hu. pose proof (Hu d (or_introl eq_refl)) as H1. pose proof (Hu d' (or_intror eq_refl)) as H2.
    destruct (isbotIb d) eqn:E1; [exact H2|].
    destruct (isbotIb d') eqn:E2; [exact H1|].
    apply isbotIb_false in E1. apply isbotIb_false in E2.
    destruct H1 as [B|H1]; [contradiction|]. destruct H2 as [B|H2]; [contradiction|].
    right. intros x. apply (proj2 (sqjoin_lub (d x) (d' x))). intros c [->| ->]; auto.
Qed.

Lemma meetI_glb : forall d d', is_glb leI (pair_set d d') (meetI d d').
Proof.
  intros d d'. split.
  - intros c [->| ->]; apply leI_gamma; intros a Ha; apply gammaA_meetI in Ha; tauto.
  - intros l Hl. pose proof (Hl d (or_introl eq_refl)) as H1. pose proof (Hl d' (or_intror eq_refl)) as H2.
    rewrite leI_gamma in *. intros a Ha. apply gammaA_meetI. auto.
Qed.

(** ** [autorocq 10] [I] is a complete lattice. *)
Theorem I_complete_lattice :
  lattice_mod leI simI joinI meetI /\ complete_lattice_mod leI simI.
Proof.
  split.
  - split; [exact I_po|split; [exact joinI_lub|split; [exact meetI_glb|split]]].
    + apply (lub_respects_sim leI); [exact I_po|exact joinI_lub].
    + apply (glb_respects_sim leI); [exact I_po|exact meetI_glb].
  - split; [exact I_po|split].
    + intros S. exists (fun x => lubT (fun i => exists d, S d /\ ~ isbotI d /\ i = d x)). split.
      * intros d Hd. destruct (classic (isbotI d)) as [B|NB]; [left; exact B|right].
        intros x. apply (proj1 (lubT_spec _)). exists d. auto.
      * intros u Hu. right. intros x. apply (proj2 (lubT_spec _)).
        intros i [d [Hd [NB ->]]]. destruct (Hu d Hd) as [B|H]; [contradiction|]. apply H.
    + intros S. exists (fun x => glbT (fun i => exists d, S d /\ i = d x)). split.
      * intros d Hd. right. intros x. apply (proj1 (glbT_spec _)). exists d. auto.
      * intros l Hl. destruct (classic (isbotI l)) as [B|NB]; [left; exact B|right].
        intros x. apply (proj2 (glbT_spec _)). intros i [d [Hd ->]].
        destruct (Hl d Hd) as [B|H]; [contradiction|]. apply H.
Qed.

(** ** [autorocq 11] [<alpha_I, gamma_I>] is a Galois connection between
    [D] and [I]. *)
Theorem galois_I : galois le_x leI alpha_I gamma_I.
Proof.
  intros dx d. split.
  - intros [[x Hx]|H].
    + left. exists x. intros v Hv. apply (alpha_i_nonbot (dx x) v Hv). exact Hx.
    + right. intros x v Hv. apply (proj1 (galois_i (dx x) (d x)) (H x)). exact Hv.
  - intros [[x Hx]|H].
    + left. exists x. apply alpha_i_empty. exact Hx.
    + right. intros x. apply galois_i. intros v Hv. apply H. exact Hv.
Qed.

Lemma galois_A : galois csub leI alphaA gammaA.
Proof. apply (galois_compose csub le_x leI); [exact galois_x|exact galois_I]. Qed.

(** The best interval propagator [I_best[c] = alpha_I o S_x[c] o gamma_I]. *)
Definition Ibest (c : cons) (d : dom) : dom := alpha_I (Sx c (gamma_I d)).

(** Best propagator for an arbitrary relation, and the set of solutions. *)
Definition Sol (R : cset) (d : dom) : cset := fun a => gammaA d a /\ R a.
Definition proj (P : cset) (x : X) : Z -> Prop := fun v => exists a, P a /\ a x = v.
Definition Ibest_rel (R : cset) (d : dom) : dom := fun x => alpha_i (proj (Sol R d) x).

Lemma Ibest_Ibest_rel : forall c d, Ibest c d = Ibest_rel (rel c) d.
Proof. reflexivity. Qed.

Lemma Ibest_alphaA : forall c d, Ibest c d = alphaA (Sc c (gammaA d)).
Proof. reflexivity. Qed.

(** Soundness w.r.t. [S[c]] in [I]. *)
Definition soundI (c : cons) (p : dom -> dom) : Prop := sound leI alphaA gammaA (Sc c) p.

Lemma soundI_iff : forall c p, soundI c p <-> forall d a, gammaA d a -> rel c a -> gammaA (p d) a.
Proof.
  intros c p. unfold soundI, sound. split.
  - intros H d a Ha Hr. apply (proj1 (galois_A _ _) (H d)). split; auto.
  - intros H d. apply galois_A. intros a [Ha Hr]. auto.
Qed.

Definition finite_dom (d : dom) : Prop := forall x, exists l u, d x = (Fin l, Fin u).

(** bounds(Z) consistency. *)
Definition boundsZ (c : cons) (p : dom -> dom) : Prop :=
  forall d, finite_dom d -> ~ isbotI (p d) ->
  forall x v, (v = fst (p d x) \/ v = snd (p d x)) ->
  exists a, rel c a /\ Fin (a x) = v /\ (forall y, mem (a y) (p d y)).

Lemma Ibest_bot : forall R d, (forall a, ~ Sol R d a) -> forall x, isbot (Ibest_rel R d x).
Proof. intros R d H x. apply alpha_i_empty. intros v [a [Ha _]]. apply (H a Ha). Qed.

Lemma Ibest_sol_mem : forall R d a x, Sol R d a -> mem (a x) (Ibest_rel R d x).
Proof. intros R d a x H. apply alpha_i_mem. exists a. auto. Qed.

(** ** [autorocq 12] A sound and reductive propagator enforces
    bounds(Z) consistency iff it coincides with [I_best] on domain functions
    with finite bounds. *)
Theorem boundsZ_iff_best : forall c p, soundI c p -> reductive leI p ->
  (boundsZ c p <-> forall d, finite_dom d -> simI (p d) (Ibest c d)).
Proof.
  intros c p Hs Hr. rewrite soundI_iff in Hs. split.
  - intros Hb d Hf. rewrite Ibest_Ibest_rel.
    destruct (classic (isbotI (p d))) as [B|NB].
    + left. split; auto. destruct B as [x Hx]. exists x. apply Ibest_bot.
      intros a [Ha Hr']. apply (isbot_nomem (a x) _ Hx). apply (Hs d a Ha Hr').
    + right. intros x.
      assert (Hpd : forall y, sqle (p d y) (d y)).
      { destruct (Hr d) as [B|H]; [contradiction|exact H]. }
      assert (Hsol : forall y v, (v = fst (p d y) \/ v = snd (p d y)) ->
                exists a, Sol (rel c) d a /\ Fin (a y) = v).
      { intros y v Hv. destruct (Hb d Hf NB y v Hv) as [a [Hra [Hay Hall]]].
        exists a. split; auto. split; auto. intros w. apply (proj1 (sqle_sub _ _) (Hpd w)). apply Hall. }
      destruct (p d x) as [l u] eqn:E.
      symmetry. apply alpha_i_eq.
      * intros v [a [[Ha Hra] <-]]. rewrite <- E. apply (Hs d a Ha Hra).
      * intros n Hn. destruct (Hsol x l) as [a [Ha Hax]]; [left; rewrite E; reflexivity|].
        exists (a x). split; [exists a; auto|]. rewrite <- Hax in Hn. unfold zlt in Hn. simpl in Hn. lia.
      * intros n Hn. destruct (Hsol x u) as [a [Ha Hax]]; [right; rewrite E; reflexivity|].
        exists (a x). split; [exists a; auto|]. rewrite <- Hax in Hn. unfold zlt in Hn. simpl in Hn. lia.
  - intros Hbest d Hf NB x v Hv.
    specialize (Hbest d Hf). rewrite Ibest_Ibest_rel in Hbest.
    destruct Hbest as [[B _]|E]; [contradiction|].
    assert (Hpd : forall y, sqle (p d y) (d y)).
    { destruct (Hr d) as [B|H]; [contradiction|exact H]. }
    assert (Hnb : ~ isbot (p d x)) by (intro B; apply NB; exists x; exact B).
    destruct (Hf x) as [lx [ux Ex]].
    pose proof (sqle_nonbot_preceq _ _ (Hpd x) Hnb) as [P1 P2]. rewrite Ex in P1, P2. simpl in P1, P2.
    rewrite E in Hv, Hnb, P1, P2. unfold Ibest_rel in Hv, Hnb, P1, P2.
    set (S := proj (Sol (rel c) d) x) in *.
    assert (Hne : exists w, S w).
    { apply NNPP. intro H. apply Hnb.
      apply alpha_i_empty. intros w Hw. apply H. exists w. exact Hw. }
    destruct Hne as [w Hw].
    pose proof (alpha_i_mem S w Hw) as [Hm1 Hm2].
    destruct Hv as [Hv|Hv].
    + rewrite <- Hv in Hm1, P1.
      destruct v as [|m|]; [simpl in P1; destruct P1| |simpl in Hm1; destruct Hm1].
      destruct (alpha_i_reach_lo S (m + 1)) as [v' [[a [[Ha Hra] Hav]] Hlt]];
        [rewrite <- Hv; unfold zlt; simpl; lia|].
      pose proof (alpha_i_mem S v' (ex_intro _ a (conj (conj Ha Hra) Hav))) as [Hm _].
      rewrite <- Hv in Hm. simpl in Hm.
      exists a. split; auto. split; [f_equal; lia|].
      intros y. rewrite E. apply Ibest_sol_mem. split; auto.
    + rewrite <- Hv in Hm2, P2.
      destruct v as [|m|]; [simpl in Hm2; destruct Hm2| |simpl in P2; destruct P2].
      destruct (alpha_i_reach_hi S (m - 1)) as [v' [[a [[Ha Hra] Hav]] Hlt]];
        [rewrite <- Hv; unfold zlt; simpl; lia|].
      pose proof (alpha_i_mem S v' (ex_intro _ a (conj (conj Ha Hra) Hav))) as [_ Hm].
      rewrite <- Hv in Hm. simpl in Hm.
      exists a. split; auto. split; [f_equal; lia|].
      intros y. rewrite E. apply Ibest_sol_mem. split; auto.
Qed.

(* ----------------------------------------------------------------------- *)
(** ** Interval propagators on domain functions (Figure 1) *)

Ltac xsimp := repeat match goal with
  | H : ?a <> ?b |- context [X_eq_dec ?a ?b] => destruct (X_eq_dec a b) as [?|_]; [congruence|]
  | H : ?b <> ?a |- context [X_eq_dec ?a ?b] => destruct (X_eq_dec a b) as [?|_]; [congruence|]
  | |- context [X_eq_dec ?a ?a] => destruct (X_eq_dec a a) as [_|?]; [|congruence]
  end.

Ltac lift_eq :=
  repeat (cbv beta; xsimp; simpl;
          match goal with |- context [isbotb ?i] => destruct (isbotb i) end); simpl;
  repeat match goal with |- context [X_eq_dec ?a ?b] =>
    destruct (X_eq_dec a b); subst; try congruence end.

(** [d[x |-> i]] *)
Definition dupd (d : dom) (x : X) (i : itv) : dom :=
  fun w => if X_eq_dec w x then i else d w.

(** [d(x) <- E] followed by the rest [k] of the propagator: the domain of
    [x] is intersected with [E], and [d] is returned if it is empty. *)
Definition refine (d : dom) (x : X) (E : itv) (k : dom -> dom) : dom :=
  let d' := dupd d x (sqmeet (d x) E) in
  if isbotb (sqmeet (d x) E) then d' else k d'.

(** Figure 1-III. *)
Definition prop_add (x y z : X) (d : dom) : dom :=
  refine d x (iadd (d y) (d z)) (fun d =>
  refine d y (isub (d x) (d z)) (fun d =>
  refine d z (isub (d x) (d y)) (fun d => d))).

Definition prop_sub (x y z : X) : dom -> dom := prop_add y x z.

Lemma simI_sym : forall d d', simI d d' -> simI d' d.
Proof. intros d d'. rewrite !simI_gamma. intros H a. rewrite H. tauto. Qed.

Lemma simI_trans : forall d1 d2 d3, simI d1 d2 -> simI d2 d3 -> simI d1 d3.
Proof. intros d1 d2 d3. rewrite !simI_gamma. intros H1 H2 a. rewrite H1. apply H2. Qed.

Lemma simI_pointwise : forall d d', (forall w, d w = d' w) -> simI d d'.
Proof. intros d d' H. right. exact H. Qed.

Lemma Ibest_rel_ext : forall (R R' : cset) d, (forall a, R a <-> R' a) ->
  forall w, Ibest_rel R d w = Ibest_rel R' d w.
Proof.
  intros R R' d H w. unfold Ibest_rel. apply alpha_i_ext. intros v. unfold proj, Sol.
  split; intros [a [[Ha Hr] Hv]]; exists a; (split; [split|]; auto); apply H; auto.
Qed.

(** Characterization of the best propagator: a sound result whose bounds
    are all reached by solutions. *)
Lemma best_char : forall R d p,
  (forall a, Sol R d a -> gammaA p a) ->
  (~ isbotI p -> forall w, reach_itv (proj (Sol R d) w) (p w)) ->
  simI p (Ibest_rel R d).
Proof.
  intros R d p Hs Hc. destruct (classic (isbotI p)) as [B|NB].
  - left. split; auto. destruct B as [w Hw]. exists w. apply Ibest_bot.
    intros a Ha. apply (isbot_nomem (a w) (p w) Hw). apply (Hs a Ha).
  - right. intros w. symmetry. destruct (Hc NB w) as [H1 H2].
    destruct (p w) as [l u] eqn:E. apply alpha_i_eq; auto.
    intros v [a [Ha <-]]. rewrite <- E. apply (Hs a Ha).
Qed.

(** Updating the domains of three variables. *)
Definition set3 (d : dom) (x y z : X) (t : itv3) : dom :=
  fun w => if X_eq_dec w x then t1 t else if X_eq_dec w y then t2 t
           else if X_eq_dec w z then t3 t else d w.

Definition lift3 (f : itv -> itv -> itv -> itv3) (x y z : X) (d : dom) : dom :=
  set3 d x y z (f (d x) (d y) (d z)).

Lemma set3_x : forall d x y z t, set3 d x y z t x = t1 t.
Proof. intros. unfold set3. xsimp. reflexivity. Qed.
Lemma set3_y : forall d x y z t, x <> y -> set3 d x y z t y = t2 t.
Proof. intros. unfold set3. xsimp. reflexivity. Qed.
Lemma set3_z : forall d x y z t, x <> z -> y <> z -> set3 d x y z t z = t3 t.
Proof. intros. unfold set3. xsimp. reflexivity. Qed.
Lemma set3_other : forall d x y z t w, w <> x -> w <> y -> w <> z -> set3 d x y z t w = d w.
Proof. intros. unfold set3. xsimp. reflexivity. Qed.

Definition ext3 (a0 : Asn) (x y z : X) (a b c : Z) : Asn := aupd (aupd (aupd a0 x a) y b) z c.

Lemma ext3_x : forall a0 x y z a b c, x <> y -> x <> z -> ext3 a0 x y z a b c x = a.
Proof. intros. unfold ext3. rewrite aupd_neq, aupd_neq, aupd_eq; auto. Qed.
Lemma ext3_y : forall a0 x y z a b c, y <> z -> ext3 a0 x y z a b c y = b.
Proof. intros. unfold ext3. rewrite aupd_neq, aupd_eq; auto. Qed.
Lemma ext3_z : forall a0 x y z a b c, ext3 a0 x y z a b c z = c.
Proof. intros. unfold ext3. rewrite aupd_eq; auto. Qed.
Lemma ext3_other : forall a0 x y z a b c w, w <> x -> w <> y -> w <> z ->
  ext3 a0 x y z a b c w = a0 w.
Proof. intros. unfold ext3. rewrite !aupd_neq; auto. Qed.
Lemma ext3_gamma : forall d a0 x y z a b c, gammaA d a0 ->
  mem a (d x) -> mem b (d y) -> mem c (d z) -> gammaA d (ext3 a0 x y z a b c).
Proof. intros. unfold ext3. repeat apply gammaA_aupd; auto. Qed.

(** A best propagator on triples yields the best propagator on domain
    functions. *)
Lemma best3_lift : forall r3 f x y z d, x <> y -> y <> z -> x <> z -> best3 r3 f ->
  simI (lift3 f x y z d) (Ibest_rel (fun a => r3 (a x) (a y) (a z)) d).
Proof.
  intros r3 f x y z d Hxy Hyz Hxz Hb.
  destruct (Hb (d x) (d y) (d z)) as (S1 & S2 & S3 & Hs & Hc).
  unfold lift3. set (t := f (d x) (d y) (d z)) in *.
  set (R := fun a : Asn => r3 (a x) (a y) (a z)).
  assert (HT : forall a, Sol R d a -> T3 r3 (d x) (d y) (d z) (a x) (a y) (a z)).
  { intros a [Ha Hr]. split; [apply Ha|split; [apply Ha|split; [apply Ha|exact Hr]]]. }
  apply best_char.
  - intros a Ha w. pose proof (HT a Ha) as HTa. destruct Ha as [Ha _].
    destruct (Hs _ _ _ HTa) as (M1 & M2 & M3).
    unfold gamma_I, gamma_i, set3.
    destruct (X_eq_dec w x) as [->|]; [exact M1|].
    destruct (X_eq_dec w y) as [->|]; [exact M2|].
    destruct (X_eq_dec w z) as [->|]; [exact M3|]. apply Ha.
  - intros NB.
    assert (N : forall w, ~ isbot (set3 d x y z t w)) by (intros w B; apply NB; exists w; exact B).
    assert (N1 : ~ isbot (t1 t)) by (rewrite <- (set3_x d x y z t); apply N).
    assert (N2 : ~ isbot (t2 t)) by (rewrite <- (set3_y d x y z t); auto).
    assert (N3 : ~ isbot (t3 t)) by (rewrite <- (set3_z d x y z t); auto).
    assert (D1 : ~ isbot (d x)) by (intro B; apply N1; exact (sqle_bot _ _ S1 B)).
    assert (D2 : ~ isbot (d y)) by (intro B; apply N2; exact (sqle_bot _ _ S2 B)).
    assert (D3 : ~ isbot (d z)) by (intro B; apply N3; exact (sqle_bot _ _ S3 B)).
    assert (Dw : forall w, ~ isbot (d w)).
    { intros w. destruct (X_eq_dec w x) as [->|]; auto. destruct (X_eq_dec w y) as [->|]; auto.
      destruct (X_eq_dec w z) as [->|]; auto. rewrite <- (set3_other d x y z t w); auto. }
    assert (Hd : ~ isbotI d) by (intros [w Hw]; apply (Dw w Hw)).
    set (a0 := fun w => ipick (d w)).
    assert (Ha0 : gammaA d a0) by (apply gammaA_nonbot; exact Hd).
    destruct (Hc D1 D2 D3 N1 N2 N3) as (R1 & R2 & R3).
    assert (Hsol : forall a1 b c, T3 r3 (d x) (d y) (d z) a1 b c ->
              forall a', gammaA d a' -> Sol R d (ext3 a' x y z a1 b c)).
    { intros a1 b c (Ha & Hb' & Hc' & Hr) a' Ha'. split.
      - apply ext3_gamma; auto.
      - unfold R. rewrite ext3_x, ext3_y, ext3_z; auto. }
    intros w.
    destruct (X_eq_dec w x) as [->|Hwx].
    { rewrite set3_x. apply (reach_itv_mono (P1 r3 (d x) (d y) (d z))); auto.
      intros v [b [c H]]. exists (ext3 a0 x y z v b c).
      split; [apply Hsol; auto|apply ext3_x; auto]. }
    destruct (X_eq_dec w y) as [->|Hwy].
    { rewrite set3_y by auto. apply (reach_itv_mono (P2 r3 (d x) (d y) (d z))); auto.
      intros v [a1 [c H]]. exists (ext3 a0 x y v a1 v c) || exists (ext3 a0 x y z a1 v c).
      split; [apply Hsol; auto|apply ext3_y; auto]. }
    destruct (X_eq_dec w z) as [->|Hwz].
    { rewrite set3_z by auto. apply (reach_itv_mono (P3 r3 (d x) (d y) (d z))); auto.
      intros v [a1 [b H]]. exists (ext3 a0 x y z a1 b v).
      split; [apply Hsol; auto|apply ext3_z; auto]. }
    rewrite set3_other by auto.
    destruct (reach_nonempty _ _ N1 R1) as [a1 [b [c HT1]]].
    apply reach_itv_of; auto. intros v Hv.
    exists (ext3 (aupd a0 w v) x y z a1 b c). split.
    + apply Hsol; auto. apply gammaA_aupd; auto.
    + rewrite ext3_other by auto. apply aupd_eq.
Qed.

Lemma prop_add_lift : forall x y z d, x <> y -> y <> z -> x <> z ->
  forall w, prop_add x y z d w = lift3 add3 x y z d w.
Proof.
  intros x y z d Hxy Hyz Hxz w.
  unfold prop_add, refine, lift3, add3, set3, dupd, t1, t2, t3. lift_eq.
Qed.

(** ** [autorocq 14] The addition and subtraction propagators are the best
    propagators (for three distinct variables). *)
Theorem add_sub_best : forall x y z, x <> y -> y <> z -> x <> z ->
  (forall d, simI (prop_add x y z d) (Ibest (CAdd x y z) d)) /\
  (forall d, simI (prop_sub x y z d) (Ibest (CSub x y z) d)).
Proof.
  intros x y z Hxy Hyz Hxz. split; intros d.
  - eapply simI_trans; [apply simI_pointwise; apply prop_add_lift; auto|].
    apply (best3_lift radd3 add3 x y z d); auto. apply add3_best.
  - unfold prop_sub. eapply simI_trans; [apply simI_pointwise; apply prop_add_lift; auto|].
    eapply simI_trans; [apply (best3_lift radd3 add3 y x z d); auto; apply add3_best|].
    apply simI_pointwise. rewrite Ibest_Ibest_rel. apply Ibest_rel_ext.
    intros a. unfold radd3. simpl. lia.
Qed.

(** Figure 1-IV. *)
Definition prop_fdivpos (x y z : X) (d : dom) : dom :=
  refine d z (fden (d x) (d y)) (fun d =>
  refine d y (fnum (d x) (d z)) (fun d =>
  refine d x (fdivpos (d y) (d z)) (fun d => d))).

Lemma prop_fdivpos_lift : forall x y z d, x <> y -> y <> z -> x <> z ->
  forall w, prop_fdivpos x y z d w = lift3 fdivpos3 x y z d w.
Proof.
  intros x y z d Hxy Hyz Hxz w.
  unfold prop_fdivpos, refine, lift3, fdivpos3, set3, dupd, t1, t2, t3. lift_eq.
Qed.

(** ** [autorocq 15] Theorem 1 (best abstraction of [fdiv+]): for three
    distinct variables, [I[x = fdiv+(y,z)] = I_best[x = fdiv+(y,z)]]. *)
Theorem fdivpos_best : forall x y z, x <> y -> y <> z -> x <> z ->
  forall d, simI (prop_fdivpos x y z d) (Ibest (CFdivPos x y z) d).
Proof.
  intros x y z Hxy Hyz Hxz d.
  eapply simI_trans; [apply simI_pointwise; apply prop_fdivpos_lift; auto|].
  eapply simI_trans;
    [apply (best3_lift rfdivpos3 fdivpos3 x y z d); auto; apply fdivpos3_best|].
  apply simI_pointwise. rewrite Ibest_Ibest_rel. apply Ibest_rel_ext.
  intros a. rewrite rel_fdivpos_iff. unfold rfdivpos3. tauto.
Qed.

(* ----------------------------------------------------------------------- *)
(** ** Integer division propagators (Figure 1-V) *)

(** [zneg_xy], [pos_x], [neg_x] and the pointwise join of propagators. *)
Definition zneg2 (x y : X) (d : dom) : dom := dupd (dupd d x (ineg (d x))) y (ineg (d y)).
Definition posv (x : X) (d : dom) : dom := dupd d x (sqmeet (d x) (Fin 0, PInf)).
Definition negv (x : X) (d : dom) : dom := dupd d x (sqmeet (d x) (NInf, Fin 0)).
Definition pjoin (p1 p2 : dom -> dom) : dom -> dom := fun d => joinI (p1 d) (p2 d).

Definition prop_fdiv (x y z : X) : dom -> dom :=
  pjoin (prop_fdivpos x y z) (fun d => zneg2 y z (prop_fdivpos x y z (zneg2 y z d))).
Definition prop_cdiv (x y z : X) : dom -> dom :=
  pjoin (fun d => zneg2 x y (prop_fdivpos x y z (zneg2 x y d)))
        (fun d => zneg2 x z (prop_fdivpos x y z (zneg2 x z d))).
Definition prop_ediv (x y z : X) : dom -> dom :=
  pjoin (prop_fdivpos x y z) (fun d => zneg2 x z (prop_fdivpos x y z (zneg2 x z d))).
Definition prop_tdiv (x y z : X) : dom -> dom :=
  pjoin (pjoin (pjoin
    (fun d => prop_fdivpos x y z (posv y d))
    (fun d => zneg2 x z (prop_fdivpos x y z (zneg2 x z (posv y d)))))
    (fun d => zneg2 x y (prop_fdivpos x y z (zneg2 x y (negv y d)))))
    (fun d => zneg2 y z (prop_fdivpos x y z (zneg2 y z (negv y d)))).

(** Negation of two variables in an assignment. *)
Definition aneg2 (x y : X) (a : Asn) : Asn :=
  fun w => if X_eq_dec w x then - a w else if X_eq_dec w y then - a w else a w.

(** Relations that only depend on the values of the variables. *)
Definition Rext (R : cset) : Prop := forall a a', (forall w, a w = a' w) -> R a -> R a'.

Lemma Rext_aneg2 : forall x y R, Rext R -> Rext (fun a => R (aneg2 x y a)).
Proof.
  intros x y R HR a a' H. apply HR. intros w. unfold aneg2. rewrite H. reflexivity.
Qed.

Lemma aneg2_x : forall x y a, aneg2 x y a x = - a x.
Proof. intros. unfold aneg2. xsimp. reflexivity. Qed.
Lemma aneg2_y : forall x y a, aneg2 x y a y = - a y.
Proof. intros. unfold aneg2. destruct (X_eq_dec y x); xsimp; reflexivity. Qed.
Lemma aneg2_o : forall x y a w, w <> x -> w <> y -> aneg2 x y a w = a w.
Proof. intros. unfold aneg2. xsimp. reflexivity. Qed.

Lemma aneg2_inv : forall x y a w, aneg2 x y (aneg2 x y a) w = a w.
Proof.
  intros x y a w. unfold aneg2. destruct (X_eq_dec w x); [lia|]. destruct (X_eq_dec w y); lia.
Qed.

Lemma gammaA_ext : forall d a a', (forall w, a w = a' w) -> gammaA d a -> gammaA d a'.
Proof. intros d a a' H Ha w. unfold gamma_I, gamma_i. rewrite <- H. apply Ha. Qed.

Lemma zneg2_at : forall x y d w, zneg2 x y d w =
  if X_eq_dec w x then ineg (d w) else if X_eq_dec w y then ineg (d w) else d w.
Proof.
  intros x y d w. unfold zneg2, dupd.
  destruct (X_eq_dec w y), (X_eq_dec w x); subst; auto.
Qed.

Lemma gammaA_zneg2 : forall x y d a, gammaA (zneg2 x y d) a <-> gammaA d (aneg2 x y a).
Proof.
  intros x y d a. unfold gammaA, gamma_x, gamma_I, gamma_i.
  split; intros H w; specialize (H w); rewrite ?zneg2_at in *; unfold aneg2 in *;
    destruct (X_eq_dec w x); try (rewrite ineg_mem in *; auto; fail);
    destruct (X_eq_dec w y); try (rewrite ineg_mem in *; auto; fail); auto.
Qed.

Lemma simI_zneg2 : forall x y d d', simI d d' -> simI (zneg2 x y d) (zneg2 x y d').
Proof. intros x y d d'. rewrite !simI_gamma. intros H a. rewrite !gammaA_zneg2. apply H. Qed.

Lemma gammaA_posv : forall y d a, gammaA (posv y d) a <-> gammaA d a /\ 0 <= a y.
Proof.
  intros y d a. unfold gammaA, gamma_x, gamma_I, gamma_i, posv, dupd. split.
  - intros H. split.
    + intros w. specialize (H w). destruct (X_eq_dec w y) as [->|]; auto.
      apply mem_meet in H. tauto.
    + specialize (H y). destruct (X_eq_dec y y) as [_|]; [|congruence].
      apply mem_meet in H. destruct H as [_ [H _]]. simpl in H. lia.
  - intros [H Hy] w. destruct (X_eq_dec w y) as [->|]; auto.
    apply mem_meet. split; auto. split; simpl; auto; lia.
Qed.

Lemma gammaA_negv : forall y d a, gammaA (negv y d) a <-> gammaA d a /\ a y <= 0.
Proof.
  intros y d a. unfold gammaA, gamma_x, gamma_I, gamma_i, negv, dupd. split.
  - intros H. split.
    + intros w. specialize (H w). destruct (X_eq_dec w y) as [->|]; auto.
      apply mem_meet in H. tauto.
    + specialize (H y). destruct (X_eq_dec y y) as [_|]; [|congruence].
      apply mem_meet in H. destruct H as [_ [_ H]]. simpl in H. lia.
  - intros [H Hy] w. destruct (X_eq_dec w y) as [->|]; auto.
    apply mem_meet. split; auto. split; simpl; auto; lia.
Qed.

Lemma Ibest_rel_sol_ext : forall R R' d d', (forall a, Sol R d a <-> Sol R' d' a) ->
  forall w, Ibest_rel R d w = Ibest_rel R' d' w.
Proof.
  intros R R' d d' H w. unfold Ibest_rel. apply alpha_i_ext. intros v. unfold proj.
  split; intros [a [Ha Hv]]; exists a; split; auto; apply H; auto.
Qed.

Lemma alpha_i_neg : forall S, ineg (alpha_i S) = alpha_i (fun v => S (- v)).
Proof.
  intros S. unfold ineg. symmetry. apply alpha_i_eq.
  - intros v Hv. apply (proj2 (ineg_mem v (alpha_i S))). apply alpha_i_mem. exact Hv.
  - intros n Hn. destruct (alpha_i_reach_hi S (- n)) as [v [Hv Hlt]].
    { unfold zlt in *. intro H. apply Hn. destruct (snd (alpha_i S)); simpl in *; auto; lia. }
    exists (- v). rewrite Z.opp_involutive. split; auto. lia.
  - intros n Hn. destruct (alpha_i_reach_lo S (- n)) as [v [Hv Hlt]].
    { unfold zlt in *. intro H. apply Hn. destruct (fst (alpha_i S)); simpl in *; auto; lia. }
    exists (- v). rewrite Z.opp_involutive. split; auto. lia.
Qed.

Lemma proj_zneg2 : forall x y R d w v, Rext R ->
  (proj (Sol R (zneg2 x y d)) w v <->
   exists a, Sol (fun a => R (aneg2 x y a)) d a /\ aneg2 x y a w = v).
Proof.
  intros x y R d w v HR. unfold proj, Sol. split.
  - intros [a [[Ha Hr] Hv]]. exists (aneg2 x y a). split; [split|].
    + apply gammaA_zneg2. exact Ha.
    + apply (HR a); auto. intros u. symmetry. apply aneg2_inv.
    + rewrite aneg2_inv. exact Hv.
  - intros [a [[Ha Hr] Hv]]. exists (aneg2 x y a). split; [split|]; auto.
    apply gammaA_zneg2. apply (gammaA_ext d a); auto. intros u. symmetry. apply aneg2_inv.
Qed.

(** Conjugating a best propagator by [zneg] gives the best propagator of the
    relation with negated variables. *)
Lemma zneg2_best : forall x y R d, Rext R ->
  forall w, zneg2 x y (Ibest_rel R (zneg2 x y d)) w = Ibest_rel (fun a => R (aneg2 x y a)) d w.
Proof.
  intros x y R d HR w. rewrite zneg2_at. unfold Ibest_rel at 1 2 3.
  destruct (X_eq_dec w x) as [->|Hx]; [|destruct (X_eq_dec w y) as [->|Hy]].
  - rewrite alpha_i_neg. apply alpha_i_ext. intros v. rewrite proj_zneg2 by auto.
    unfold proj. split; intros [a [Ha Hv]]; exists a; split; auto;
      try rewrite aneg2_x in Hv; try rewrite aneg2_x; lia.
  - rewrite alpha_i_neg. apply alpha_i_ext. intros v. rewrite proj_zneg2 by auto.
    unfold proj. split; intros [a [Ha Hv]]; exists a; split; auto;
      try rewrite aneg2_y in Hv; try rewrite aneg2_y; lia.
  - apply alpha_i_ext. intros v. rewrite proj_zneg2 by auto.
    unfold proj. split; intros [a [Ha Hv]]; exists a; split; auto;
      try rewrite aneg2_o in Hv by auto; try rewrite aneg2_o by auto; lia.
Qed.

Lemma alpha_i_union : forall S1 S2,
  sqjoin (alpha_i S1) (alpha_i S2) = alpha_i (fun v => S1 v \/ S2 v).
Proof.
  intros S1 S2. unfold sqjoin.
  destruct (isbotb (alpha_i S1)) eqn:E1.
  { apply isbotb_spec in E1. apply alpha_i_ext. intros v. split; [tauto|].
    intros [H|H]; auto. exfalso. apply (alpha_i_nonbot S1 v H E1). }
  destruct (isbotb (alpha_i S2)) eqn:E2.
  { apply isbotb_spec in E2. apply alpha_i_ext. intros v. split; [tauto|].
    intros [H|H]; auto. exfalso. apply (alpha_i_nonbot S2 v H E2). }
  unfold curlyvee. symmetry. apply alpha_i_eq.
  - intros v [H|H]; pose proof (alpha_i_mem _ _ H) as [H1 H2]; split; simpl.
    + eapply zle_trans; [apply zmin_le_l|exact H1].
    + eapply zle_trans; [exact H2|apply zmax_ge_l].
    + eapply zle_trans; [apply zmin_le_r|exact H1].
    + eapply zle_trans; [exact H2|apply zmax_ge_r].
  - intros n Hn. simpl in Hn. apply zmin_lt in Hn. destruct Hn as [Hn|Hn].
    + destruct (alpha_i_reach_lo S1 n Hn) as [v [Hv Hlt]]. exists v. auto.
    + destruct (alpha_i_reach_lo S2 n Hn) as [v [Hv Hlt]]. exists v. auto.
  - intros n Hn. simpl in Hn. apply zmax_gt in Hn. destruct Hn as [Hn|Hn].
    + destruct (alpha_i_reach_hi S1 n Hn) as [v [Hv Hlt]]. exists v. auto.
    + destruct (alpha_i_reach_hi S2 n Hn) as [v [Hv Hlt]]. exists v. auto.
Qed.

Lemma Ibest_rel_bot : forall R d, isbotI (Ibest_rel R d) -> forall a, ~ Sol R d a.
Proof.
  intros R d [w Hw] a Ha. apply (alpha_i_nonbot (proj (Sol R d) w) (a w)).
  - exists a. split; auto.
  - exact Hw.
Qed.

(** The join of two best propagators is the best propagator of the union. *)
Lemma join_Ibest : forall R1 R2 d,
  simI (joinI (Ibest_rel R1 d) (Ibest_rel R2 d)) (Ibest_rel (fun a => R1 a \/ R2 a) d).
Proof.
  intros R1 R2 d. unfold joinI.
  destruct (isbotIb (Ibest_rel R1 d)) eqn:E1.
  { apply isbotIb_spec in E1. pose proof (Ibest_rel_bot _ _ E1) as H1.
    apply simI_pointwise. apply Ibest_rel_sol_ext. intros a. specialize (H1 a).
    unfold Sol in *. tauto. }
  destruct (isbotIb (Ibest_rel R2 d)) eqn:E2.
  { apply isbotIb_spec in E2. pose proof (Ibest_rel_bot _ _ E2) as H2.
    apply simI_pointwise. apply Ibest_rel_sol_ext. intros a. specialize (H2 a).
    unfold Sol in *. tauto. }
  apply simI_pointwise. intros w. unfold Ibest_rel. rewrite alpha_i_union.
  apply alpha_i_ext. intros v. unfold proj, Sol. split.
  - intros [[a [[Ha Hr] Hv]]|[a [[Ha Hr] Hv]]]; exists a; auto.
  - intros [a [[Ha [Hr|Hr]] Hv]]; [left|right]; exists a; auto.
Qed.

Lemma joinI_sim : forall a a' b b', simI a a' -> simI b b' -> simI (joinI a b) (joinI a' b').
Proof. destruct I_complete_lattice as [(_ & _ & _ & H & _) _]. exact H. Qed.

Lemma join_best_gen : forall p1 p2 R1 R2,
  (forall d, simI (p1 d) (Ibest_rel R1 d)) -> (forall d, simI (p2 d) (Ibest_rel R2 d)) ->
  forall d, simI (pjoin p1 p2 d) (Ibest_rel (fun a => R1 a \/ R2 a) d).
Proof.
  intros p1 p2 R1 R2 H1 H2 d. unfold pjoin.
  eapply simI_trans; [apply joinI_sim; eauto|apply join_Ibest].
Qed.

Lemma conj_best_gen : forall x y p R, Rext R -> (forall d, simI (p d) (Ibest_rel R d)) ->
  forall d, simI (zneg2 x y (p (zneg2 x y d))) (Ibest_rel (fun a => R (aneg2 x y a)) d).
Proof.
  intros x y p R HR H d. eapply simI_trans; [apply simI_zneg2; apply H|].
  apply simI_pointwise. apply zneg2_best; auto.
Qed.

Lemma posv_best_gen : forall y p R, (forall d, simI (p d) (Ibest_rel R d)) ->
  forall d, simI (p (posv y d)) (Ibest_rel (fun a => R a /\ 0 <= a y) d).
Proof.
  intros y p R H d. eapply simI_trans; [apply H|]. apply simI_pointwise.
  apply Ibest_rel_sol_ext. intros a. unfold Sol. rewrite gammaA_posv. tauto.
Qed.

Lemma negv_best_gen : forall y p R, (forall d, simI (p d) (Ibest_rel R d)) ->
  forall d, simI (p (negv y d)) (Ibest_rel (fun a => R a /\ a y <= 0) d).
Proof.
  intros y p R H d. eapply simI_trans; [apply H|]. apply simI_pointwise.
  apply Ibest_rel_sol_ext. intros a. unfold Sol. rewrite gammaA_negv. tauto.
Qed.

Definition Rfp (x y z : X) : cset := fun a => rfdivpos3 (a x) (a y) (a z).

Lemma Rext_Rfp : forall x y z, Rext (Rfp x y z).
Proof. intros x y z a a' H Hr. unfold Rfp in *. rewrite <- !H. exact Hr. Qed.

Lemma fdivpos_best_rel : forall x y z, x <> y -> y <> z -> x <> z ->
  forall d, simI (prop_fdivpos x y z d) (Ibest_rel (Rfp x y z) d).
Proof.
  intros x y z Hxy Hyz Hxz d.
  eapply simI_trans; [apply simI_pointwise; apply prop_fdivpos_lift; auto|].
  apply (best3_lift rfdivpos3 fdivpos3); auto. apply fdivpos3_best.
Qed.

(** ** [autorocq 17] Theorem 3 (best abstraction of divisions): for three
    distinct variables, the four division propagators are the best ones. *)
Theorem div_best : forall x y z, x <> y -> y <> z -> x <> z ->
  (forall d, simI (prop_fdiv x y z d) (Ibest (CFdiv x y z) d)) /\
  (forall d, simI (prop_cdiv x y z d) (Ibest (CCdiv x y z) d)) /\
  (forall d, simI (prop_ediv x y z d) (Ibest (CEdiv x y z) d)) /\
  (forall d, simI (prop_tdiv x y z d) (Ibest (CTdiv x y z) d)).
Proof.
  intros x y z Hxy Hyz Hxz.
  pose proof (fdivpos_best_rel x y z Hxy Hyz Hxz) as HP.
  assert (HC : forall u v d, simI (zneg2 u v (prop_fdivpos x y z (zneg2 u v d)))
                 (Ibest_rel (fun a => Rfp x y z (aneg2 u v a)) d)).
  { intros u v. apply conj_best_gen; auto. apply Rext_Rfp. }
  split; [|split; [|split]]; intros d.
  - eapply simI_trans; [apply (join_best_gen _ _ _ _ HP (HC y z))|].
    apply simI_pointwise. rewrite Ibest_Ibest_rel. apply Ibest_rel_ext. intros a.
    rewrite rel_fdiv_iff. unfold Rfp, rfdivpos3, aneg2. xsimp. apply fdiv_union.
  - eapply simI_trans; [apply (join_best_gen _ _ _ _ (HC x y) (HC x z))|].
    apply simI_pointwise. rewrite Ibest_Ibest_rel. apply Ibest_rel_ext. intros a.
    rewrite rel_cdiv_iff. unfold Rfp, rfdivpos3, aneg2. xsimp. apply cdiv_union.
  - eapply simI_trans; [apply (join_best_gen _ _ _ _ HP (HC x z))|].
    apply simI_pointwise. rewrite Ibest_Ibest_rel. apply Ibest_rel_ext. intros a.
    rewrite rel_ediv_iff. unfold Rfp, rfdivpos3, aneg2. xsimp. apply ediv_union.
  - eapply simI_trans.
    { apply join_best_gen; [apply join_best_gen; [apply join_best_gen|]|].
      - apply (posv_best_gen y (prop_fdivpos x y z) _ HP).
      - apply (posv_best_gen y (fun d => zneg2 x z (prop_fdivpos x y z (zneg2 x z d))) _ (HC x z)).
      - apply (negv_best_gen y (fun d => zneg2 x y (prop_fdivpos x y z (zneg2 x y d))) _ (HC x y)).
      - apply (negv_best_gen y (fun d => zneg2 y z (prop_fdivpos x y z (zneg2 y z d))) _ (HC y z)). }
    apply simI_pointwise. rewrite Ibest_Ibest_rel. apply Ibest_rel_ext. intros a.
    rewrite rel_tdiv_iff. unfold Rfp, rfdivpos3, aneg2. xsimp. apply tdiv_union.
Qed.

(* ----------------------------------------------------------------------- *)
(** ** Multiplication propagators (Figure 1-VI and Figure 2) *)

(** ** [autorocq 18] For [z <> 0], [x = y * z] iff [y = cdiv(x, z)] and
    [y = fdiv(x, z)]. *)
Theorem mul_cdiv_fdiv : forall x y z a, a z <> 0 ->
  (rel (CMul x y z) a <-> rel (CCdiv y x z) a /\ rel (CFdiv y x z) a).
Proof.
  intros x y z a Hz. rewrite rel_cdiv_iff, rel_fdiv_iff. simpl.
  pose proof (mul_div_iff (a x) (a y) (a z) Hz). tauto.
Qed.

(** Properties of propagators stated on the concretizations. *)
Definition Gsub (d e : dom) : Prop := forall a, gammaA d a -> gammaA e a.
Definition Pmono (p : dom -> dom) : Prop := forall d e, Gsub d e -> Gsub (p d) (p e).
Definition Pred (p : dom -> dom) : Prop := forall d, Gsub (p d) d.
Definition Psound (R : cset) (p : dom -> dom) : Prop :=
  forall d a, gammaA d a -> R a -> gammaA (p d) a.

Lemma Pmono_monotone : forall p, Pmono p -> monotone leI p.
Proof. intros p H d e L. apply leI_gamma. apply H. apply leI_gamma. exact L. Qed.

Lemma Pred_reductive : forall p, Pred p -> reductive leI p.
Proof. intros p H d. apply leI_gamma. apply H. Qed.

Lemma Psound_soundI : forall c p, Psound (rel c) p -> soundI c p.
Proof. intros c p H. apply soundI_iff. exact H. Qed.

Lemma Gsub_leI : forall d e, Gsub d e -> leI d e.
Proof. intros d e H. apply leI_gamma. exact H. Qed.

Lemma nonbot_of_gamma : forall d a, gammaA d a -> ~ isbotI d.
Proof. intros d a Ha. rewrite isbotI_gamma. intro H. apply (H a Ha). Qed.

Lemma leI_nonbot : forall d e, ~ isbotI d -> leI d e -> forall w, sqle (d w) (e w).
Proof. intros d e NB [B|H]; [contradiction|exact H]. Qed.

Lemma Ibest_rel_red : forall R d, Gsub (Ibest_rel R d) d.
Proof.
  intros R d a Ha w. pose proof (Ha w) as Hw. unfold gamma_I, gamma_i, Ibest_rel in Hw.
  assert (L : sqle (alpha_i (proj (Sol R d) w)) (d w)).
  { apply galois_i. intros v [a' [[Ha' _] <-]]. apply Ha'. }
  apply (proj1 (sqle_sub _ _) L). exact Hw.
Qed.

Lemma Ibest_rel_mono : forall R, Pmono (Ibest_rel R).
Proof.
  intros R d e H a Ha w. pose proof (Ha w) as Hw. unfold gamma_I, gamma_i, Ibest_rel in *.
  assert (L : sqle (alpha_i (proj (Sol R d) w)) (alpha_i (proj (Sol R e) w))).
  { apply alpha_i_mono. intros v [a' [[Ha' Hr] Hv]]. exists a'. split; auto. split; auto. }
  apply (proj1 (sqle_sub _ _) L). exact Hw.
Qed.

Lemma Ibest_rel_sound : forall R, Psound R (Ibest_rel R).
Proof. intros R d a Ha Hr w. apply Ibest_sol_mem. split; auto. Qed.

Lemma best_props : forall p R, (forall d, simI (p d) (Ibest_rel R d)) ->
  Pmono p /\ Pred p /\ Psound R p.
Proof.
  intros p R H. assert (E : forall d a, gammaA (p d) a <-> gammaA (Ibest_rel R d) a).
  { intros d. apply simI_gamma. apply H. }
  split; [|split].
  - intros d e Hde a Ha. apply E. apply E in Ha. apply (Ibest_rel_mono R d e Hde a Ha).
  - intros d a Ha. apply E in Ha. apply (Ibest_rel_red R d a Ha).
  - intros d a Ha Hr. apply E. apply Ibest_rel_sound; auto.
Qed.

Lemma Pmono_comp : forall p q, Pmono p -> Pmono q -> Pmono (fun d => p (q d)).
Proof. intros p q Hp Hq d e H. apply Hp. apply Hq. exact H. Qed.

Lemma Pred_comp : forall p q, Pred p -> Pred q -> Pred (fun d => p (q d)).
Proof. intros p q Hp Hq d a Ha. apply Hq. apply Hp. exact Ha. Qed.

(** Conditional application [if c(d) then F(d) else d]. *)
Definition Pcond (c : dom -> bool) (F : dom -> dom) : dom -> dom :=
  fun d => if c d then F d else d.

Lemma Pred_cond : forall c F, Pred F -> Pred (Pcond c F).
Proof. intros c F H d a Ha. unfold Pcond in Ha. destruct (c d); [apply (H d a Ha)|exact Ha]. Qed.

Lemma Pmono_cond : forall c F, Pmono F -> Pred F ->
  (forall d e, ~ isbotI d -> leI d e -> c e = true -> c d = true) -> Pmono (Pcond c F).
Proof.
  intros c F Hm Hr Hc d e H a Ha. unfold Pcond in *.
  assert (Had : gammaA d a) by (destruct (c d); auto; apply Hr; auto).
  assert (NB := nonbot_of_gamma d a Had).
  destruct (c e) eqn:Ee.
  - rewrite (Hc d e NB (Gsub_leI d e H) Ee) in Ha. apply (Hm d e H a Ha).
  - apply H. exact Had.
Qed.

(** [d(x) <- E] *)
Lemma gammaA_dupd_meet : forall d x E a,
  gammaA (dupd d x (sqmeet (d x) E)) a <-> gammaA d a /\ mem (a x) E.
Proof.
  intros d x E a. unfold gammaA, gamma_x, gamma_I, gamma_i, dupd. split.
  - intros H. split.
    + intros w. specialize (H w). destruct (X_eq_dec w x) as [->|]; auto.
      apply mem_meet in H. tauto.
    + specialize (H x). destruct (X_eq_dec x x) as [_|]; [|congruence].
      apply mem_meet in H. tauto.
  - intros [H Hx] w. destruct (X_eq_dec w x) as [->|]; auto. apply mem_meet. auto.
Qed.

Lemma refine_in : forall d x E k a, gammaA d a -> mem (a x) E ->
  gammaA (k (dupd d x (sqmeet (d x) E))) a -> gammaA (refine d x E k) a.
Proof.
  intros d x E k a Ha Hx Hk. unfold refine. destruct (isbotb _); auto.
  apply gammaA_dupd_meet. auto.
Qed.

Lemma refine_out : forall d x E k a, gammaA (refine d x E k) a ->
  isbotb (sqmeet (d x) E) = false /\ gammaA (k (dupd d x (sqmeet (d x) E))) a.
Proof.
  intros d x E k a. unfold refine. destruct (isbotb (sqmeet (d x) E)) eqn:Eb; auto.
  intros Ha. exfalso. apply isbotb_spec in Eb. apply gammaA_dupd_meet in Ha.
  destruct Ha as [Ha Hx]. apply (isbot_nomem (a x) _ Eb). apply mem_meet. split; auto. apply Ha.
Qed.

Lemma Pred_refine : forall x Ef k, Pred k -> Pred (fun d => refine d x (Ef d) k).
Proof.
  intros x Ef k Hk d a Ha. apply refine_out in Ha. destruct Ha as [_ Ha].
  apply Hk in Ha. apply gammaA_dupd_meet in Ha. tauto.
Qed.

Lemma Psound_refine : forall R x Ef k, (forall d a, gammaA d a -> R a -> mem (a x) (Ef d)) ->
  Psound R k -> Psound R (fun d => refine d x (Ef d) k).
Proof.
  intros R x Ef k HE Hk d a Ha Hr. apply refine_in; auto. apply Hk; auto.
  apply gammaA_dupd_meet. auto.
Qed.

Lemma Pmono_refine : forall x Ef k,
  (forall d e, ~ isbotI d -> leI d e -> sqle (Ef d) (Ef e)) -> Pmono k -> Pred k ->
  Pmono (fun d => refine d x (Ef d) k).
Proof.
  intros x Ef k HE Hm Hr d e Hde a Ha. apply refine_out in Ha. destruct Ha as [_ Ha].
  pose proof (Hr _ a Ha) as Hd1. apply gammaA_dupd_meet in Hd1. destruct Hd1 as [Had Hax].
  pose proof (HE d e (nonbot_of_gamma d a Had) (Gsub_leI d e Hde)) as HS.
  rewrite sqle_sub in HS.
  apply refine_in; auto.
  apply (Hm (dupd d x (sqmeet (d x) (Ef d)))); auto.
  intros b Hb. apply gammaA_dupd_meet in Hb. apply gammaA_dupd_meet. destruct Hb. split; auto.
Qed.

(** Best on assignments: [alpha o S[c] o gamma] and [p] coincide on the
    domain functions representing a single assignment. *)
Definition best_on_asn (c : cons) (p : dom -> dom) : Prop :=
  forall d (asn : Asn), (forall a, gammaA d a <-> forall w, a w = asn w) -> simI (p d) (Ibest c d).

Lemma best_on_asn_gen : forall c p, Rext (rel c) -> Psound (rel c) p -> Pred p ->
  (forall d (asn : Asn), (forall a, gammaA d a <-> forall w, a w = asn w) ->
     forall a, gammaA (p d) a -> rel c a) ->
  best_on_asn c p.
Proof.
  intros c p HR Hs Hr Hc d asn Hd. apply simI_gamma. intros a. rewrite Ibest_Ibest_rel. split.
  - intros Ha. apply Ibest_rel_sound; [apply (Hr d a Ha)|apply (Hc d asn Hd a Ha)].
  - intros Ha w. pose proof (Ha w) as Hw. unfold gamma_I, gamma_i, Ibest_rel in Hw.
    destruct (classic (exists v, proj (Sol (rel c) d) w v)) as [[v [a' [[Ha' Hr'] _]]]|N].
    + assert (Had : gammaA d a) by (apply (Ibest_rel_red (rel c) d a Ha)).
      pose proof (proj1 (Hd a) Had) as Ea. pose proof (proj1 (Hd a') Ha') as Ea'.
      assert (Hra : rel c a) by (apply (HR a'); auto; intros u; rewrite Ea, Ea'; reflexivity).
      apply (Hs d a Had Hra).
    + exfalso. apply (isbot_nomem (a w) _ (alpha_i_empty _ (fun v Hv => N (ex_intro _ v Hv))) Hw).
Qed.

Lemma singleton_mem : forall d (asn : Asn), (forall a, gammaA d a <-> forall w, a w = asn w) ->
  forall w v, mem v (d w) <-> v = asn w.
Proof.
  intros d asn Hd w v. assert (Hasn : gammaA d asn) by (apply Hd; reflexivity). split.
  - intros Hv. pose proof (proj1 (Hd _) (gammaA_aupd d asn w v Hasn Hv) w) as H.
    rewrite aupd_eq in H. exact H.
  - intros ->. apply Hasn.
Qed.

Lemma alpha_i_single_mem : forall (S : Z -> Prop) k v, (forall u, S u -> u = k) ->
  mem v (alpha_i S) -> v = k.
Proof.
  intros S k v H Hv.
  assert (L : sqle (alpha_i S) (Fin k, Fin k)).
  { apply galois_i. intros u Hu. rewrite (H u Hu). split; simpl; lia. }
  apply (proj1 (sqle_sub _ _) L) in Hv. destruct Hv as [H1 H2]. simpl in *. lia.
Qed.

Lemma imul_exact : forall i j, ~ isbot i -> ~ isbot j ->
  imul i j = alpha_i (fun v => exists a b, mem a i /\ mem b j /\ v = a * b).
Proof. intros i j Hi Hj. apply interval_arith_best; auto. Qed.

Lemma imul_mono : forall i j i' j', ~ isbot i -> ~ isbot j -> sqle i i' -> sqle j j' ->
  sqle (imul i j) (imul i' j').
Proof.
  intros i j i' j' Hi Hj H1 H2.
  assert (Hi' : ~ isbot i') by (intro B; apply Hi; exact (sqle_bot _ _ H1 B)).
  assert (Hj' : ~ isbot j') by (intro B; apply Hj; exact (sqle_bot _ _ H2 B)).
  rewrite !imul_exact by auto. apply alpha_i_mono.
  intros v [a [b (Ha & Hb & ->)]]. exists a, b.
  split; [apply (proj1 (sqle_sub _ _) H1); exact Ha|].
  split; [apply (proj1 (sqle_sub _ _) H2); exact Hb|reflexivity].
Qed.

Lemma Rext_mul : forall x y z, Rext (rel (CMul x y z)).
Proof. intros x y z a a' H Hr. simpl in *. rewrite <- !H. exact Hr. Qed.

(** The first update [d(x) <- mul(d(y), d(z))] of both multiplication
    propagators. *)
Lemma mul_first_sound : forall x y z d a, gammaA d a -> rel (CMul x y z) a ->
  mem (a x) (imul (d y) (d z)).
Proof. intros x y z d a Ha Hr. simpl in Hr. rewrite Hr. apply imul_sound; apply Ha. Qed.

Lemma mul_first_mono : forall (y z : X) d e, ~ isbotI d -> leI d e ->
  sqle (imul (d y) (d z)) (imul (e y) (e z)).
Proof.
  intros y z d e NB L. apply imul_mono; try apply leI_nonbot; auto;
    intro B; apply NB; eexists; exact B.
Qed.

Lemma mul_first_asn : forall x y z d (asn : Asn) k a,
  (forall a, gammaA d a <-> forall w, a w = asn w) -> Pred k ->
  gammaA (refine d x (imul (d y) (d z)) k) a -> rel (CMul x y z) a.
Proof.
  intros x y z d asn k a Hd Hk Ha. apply refine_out in Ha. destruct Ha as [_ Ha].
  apply Hk in Ha. apply gammaA_dupd_meet in Ha. destruct Ha as [Ha Hx].
  pose proof (proj1 (Hd a) Ha) as Ea. simpl.
  pose proof (singleton_mem d asn Hd) as Hs.
  assert (Ny : ~ isbot (d y)) by (apply (mem_nonbot (asn y)); apply Hs; reflexivity).
  assert (Nz : ~ isbot (d z)) by (apply (mem_nonbot (asn z)); apply Hs; reflexivity).
  rewrite imul_exact in Hx by auto.
  apply (alpha_i_single_mem _ (asn y * asn z)) in Hx.
  - rewrite Hx, !Ea. reflexivity.
  - intros u [b [c (Hb & Hc & ->)]]. apply Hs in Hb. apply Hs in Hc. subst. reflexivity.
Qed.

(** Figure 1-VI. *)
Definition prop_mul2026 (x y z : X) (d : dom) : dom :=
  refine d x (imul (d y) (d z)) (fun d =>
  let d := (if znotin 0 (d x) || znotin 0 (d z) then prop_fdiv y x z (prop_cdiv y x z d) else d) in
  (if znotin 0 (d x) || znotin 0 (d y) then prop_fdiv z x y (prop_cdiv z x y d) else d)).

Lemma div_props : forall x y z, x <> y -> y <> z -> x <> z ->
  Pmono (fun d => prop_fdiv x y z (prop_cdiv x y z d)) /\
  Pred (fun d => prop_fdiv x y z (prop_cdiv x y z d)) /\
  Psound (fun a => rel (CCdiv x y z) a /\ rel (CFdiv x y z) a)
         (fun d => prop_fdiv x y z (prop_cdiv x y z d)).
Proof.
  intros x y z Hxy Hyz Hxz.
  destruct (div_best x y z Hxy Hyz Hxz) as (Hf & Hc & _).
  destruct (best_props (prop_fdiv x y z) (rel (CFdiv x y z))) as (Mf & Rf & Sf);
    [intros d; rewrite <- Ibest_Ibest_rel; apply Hf|].
  destruct (best_props (prop_cdiv x y z) (rel (CCdiv x y z))) as (Mc & Rc & Sc');
    [intros d; rewrite <- Ibest_Ibest_rel; apply Hc|].
  split; [apply Pmono_comp; auto|split; [apply Pred_comp; auto|]].
  intros d a Ha [H1 H2]. apply Sf; auto.
Qed.

Lemma cond_anti : forall u v, forall d e, ~ isbotI d -> leI d e ->
  (znotin 0 (e u) || znotin 0 (e v)) = true -> (znotin 0 (d u) || znotin 0 (d v)) = true.
Proof.
  intros u v d e NB L H. apply orb_true_iff in H. apply orb_true_iff.
  destruct H as [H|H]; [left|right]; eapply znotin_anti; eauto; apply leI_nonbot; auto.
Qed.

(** ** [autorocq 19] Properties of [I^2026[x = y * z]]: sound, best on
    assignments, reductive and monotone. *)
Theorem mul2026_props : forall x y z, x <> y -> y <> z -> x <> z ->
  soundI (CMul x y z) (prop_mul2026 x y z) /\ best_on_asn (CMul x y z) (prop_mul2026 x y z) /\
  reductive leI (prop_mul2026 x y z) /\ monotone leI (prop_mul2026 x y z).
Proof.
  intros x y z Hxy Hyz Hxz.
  set (c1 := fun d : dom => znotin 0 (d x) || znotin 0 (d z)).
  set (c2 := fun d : dom => znotin 0 (d x) || znotin 0 (d y)).
  set (F1 := fun d => prop_fdiv y x z (prop_cdiv y x z d)).
  set (F2 := fun d => prop_fdiv z x y (prop_cdiv z x y d)).
  set (k := fun d => Pcond c2 F2 (Pcond c1 F1 d)).
  assert (E : prop_mul2026 x y z = fun d => refine d x (imul (d y) (d z)) k) by reflexivity.
  destruct (div_props y x z) as (M1 & R1 & S1); auto.
  destruct (div_props z x y) as (M2 & R2 & S2); auto.
  assert (Rk : Pred k).
  { apply (Pred_comp (Pcond c2 F2) (Pcond c1 F1)); apply Pred_cond; auto. }
  assert (Mk : Pmono k).
  { apply (Pmono_comp (Pcond c2 F2) (Pcond c1 F1)); apply Pmono_cond; auto;
      intros; eapply cond_anti; eauto. }
  assert (Sk : Psound (rel (CMul x y z)) k).
  { intros d a Ha Hr. unfold k, Pcond.
    assert (H1 : gammaA (if c1 d then F1 d else d) a).
    { destruct (c1 d) eqn:Ec; auto. apply S1; auto. apply mul_cdiv_fdiv; auto.
      unfold c1 in Ec. apply orb_true_iff in Ec. simpl in Hr.
      destruct Ec as [Ec|Ec]; intro Hz.
      - apply (znotin_neq 0 (a x) (d x) Ec (Ha x)). rewrite Hr, Hz. lia.
      - apply (znotin_neq 0 (a z) (d z) Ec (Ha z)). exact Hz. }
    set (d1 := if c1 d then F1 d else d) in *.
    destruct (c2 d1) eqn:Ec; auto. apply S2; auto. apply mul_cdiv_fdiv.
    - unfold c2 in Ec. apply orb_true_iff in Ec. simpl in Hr.
      destruct Ec as [Ec|Ec]; intro Hy.
      + apply (znotin_neq 0 (a x) (d1 x) Ec (H1 x)). rewrite Hr, Hy. lia.
      + apply (znotin_neq 0 (a y) (d1 y) Ec (H1 y)). exact Hy.
    - simpl in *. lia. }
  rewrite E. split; [|split; [|split]].
  - apply Psound_soundI. apply Psound_refine; auto. intros d a Ha Hr. apply mul_first_sound; auto.
  - apply best_on_asn_gen.
    + apply Rext_mul.
    + apply Psound_refine; auto. intros d a Ha Hr. apply mul_first_sound; auto.
    + apply Pred_refine. exact Rk.
    + intros d asn Hd a Ha. eapply mul_first_asn; eauto.
  - apply Pred_reductive. apply Pred_refine. exact Rk.
  - apply Pmono_monotone. apply Pmono_refine; auto.
    intros d e NB L. apply mul_first_mono; auto.
Qed.

(** Figure 2: the multiplication propagator of Apt and Zoeteweij. *)
Definition prop_mul2007 (x y z : X) (d : dom) : dom :=
  refine d x (imul (d y) (d z)) (fun d =>
  refine d y (mulback (d x) (d z)) (fun d =>
  refine d z (mulback (d x) (d y)) (fun d => d))).

Lemma mulback_Ef_mono : forall (u v : X) d e, ~ isbotI d -> leI d e ->
  sqle (mulback (d u) (d v)) (mulback (e u) (e v)).
Proof.
  intros u v d e NB L. apply mulback_mono; try apply leI_nonbot; auto;
    intro B; apply NB; eexists; exact B.
Qed.

(** ** [autorocq 20] Properties of [I^2007[x = y * z]]: sound, best on
    assignments, reductive and monotone. *)
Theorem mul2007_props : forall x y z, x <> y -> y <> z -> x <> z ->
  soundI (CMul x y z) (prop_mul2007 x y z) /\ best_on_asn (CMul x y z) (prop_mul2007 x y z) /\
  reductive leI (prop_mul2007 x y z) /\ monotone leI (prop_mul2007 x y z).
Proof.
  intros x y z Hxy Hyz Hxz.
  set (k3 := fun d : dom => d).
  set (k2 := fun d => refine d z (mulback (d x) (d y)) k3).
  set (k1 := fun d => refine d y (mulback (d x) (d z)) k2).
  assert (E : prop_mul2007 x y z = fun d => refine d x (imul (d y) (d z)) k1) by reflexivity.
  assert (R3 : Pred k3) by (intros d a Ha; exact Ha).
  assert (M3 : Pmono k3) by (intros d e H; exact H).
  assert (S3 : Psound (rel (CMul x y z)) k3) by (intros d a Ha _; exact Ha).
  assert (R2 : Pred k2) by (apply (Pred_refine z (fun d => mulback (d x) (d y)) k3); exact R3).
  assert (M2 : Pmono k2).
  { apply (Pmono_refine z (fun d => mulback (d x) (d y)) k3); auto.
    intros; apply mulback_Ef_mono; auto. }
  assert (S2 : Psound (rel (CMul x y z)) k2).
  { apply (Psound_refine _ z (fun d => mulback (d x) (d y)) k3); auto. intros d a Ha Hr. simpl in Hr.
    apply (mulback_sound (d x) (d y) (a x) (a z) (a y)); [apply Ha|apply Ha|rewrite Hr; ring]. }
  assert (R1 : Pred k1) by (apply (Pred_refine y (fun d => mulback (d x) (d z)) k2); exact R2).
  assert (M1 : Pmono k1).
  { apply (Pmono_refine y (fun d => mulback (d x) (d z)) k2); auto.
    intros; apply mulback_Ef_mono; auto. }
  assert (S1 : Psound (rel (CMul x y z)) k1).
  { apply (Psound_refine _ y (fun d => mulback (d x) (d z)) k2); auto. intros d a Ha Hr. simpl in Hr.
    apply (mulback_sound (d x) (d z) (a x) (a y) (a z)); [apply Ha|apply Ha|exact Hr]. }
  rewrite E. split; [|split; [|split]].
  - apply Psound_soundI. apply Psound_refine; auto. intros d a Ha Hr. apply mul_first_sound; auto.
  - apply best_on_asn_gen.
    + apply Rext_mul.
    + apply Psound_refine; auto. intros d a Ha Hr. apply mul_first_sound; auto.
    + apply Pred_refine. exact R1.
    + intros d asn Hd a Ha. eapply mul_first_asn; eauto.
  - apply Pred_reductive. apply Pred_refine. exact R1.
  - apply Pmono_monotone. apply Pmono_refine; auto.
    intros d e NB L. apply mul_first_mono; auto.
Qed.

(** Comparison of the two multiplication propagators. *)
Definition pleI (p p' : dom -> dom) : Prop := forall d, leI (p d) (p' d).
Definition pltI (p p' : dom -> dom) : Prop := pleI p p' /\ ~ pleI p' p.

Lemma mem_itop : forall v, mem v itop.
Proof. intros v. exact (conj (zle_NInf (Fin v)) (zle_PInf (Fin v))). Qed.

Lemma Ibest_rel_lo : forall R d (w : X) l, (forall b, Sol R d b -> zle l (Fin (b w))) ->
  forall v, mem v (alpha_i (proj (Sol R d) w)) -> zle l (Fin v).
Proof.
  intros R d w l H v Hv.
  assert (L : sqle (alpha_i (proj (Sol R d) w)) (l, PInf)).
  { apply galois_i. intros t [b [Hb <-]]. split; [apply H; exact Hb|apply zle_PInf]. }
  apply (proj1 (sqle_sub _ _) L) in Hv. destruct Hv as [Hv _]. exact Hv.
Qed.

Lemma Ibest_rel_hi : forall R d (w : X) h, (forall b, Sol R d b -> zle (Fin (b w)) h) ->
  forall v, mem v (alpha_i (proj (Sol R d) w)) -> zle (Fin v) h.
Proof.
  intros R d w h H v Hv.
  assert (L : sqle (alpha_i (proj (Sol R d) w)) (NInf, h)).
  { apply galois_i. intros t [b [Hb <-]]. split; [apply zle_NInf|apply H; exact Hb]. }
  apply (proj1 (sqle_sub _ _) L) in Hv. destruct Hv as [_ Hv]. exact Hv.
Qed.

(** After the conditional [cdiv]/[fdiv] step of [I^2026] on [v = u * w],
    the value of [v] lies in [mulback(d(u), d(w))]. *)
Lemma div_pair_mulback : forall u v w d a, u <> v -> v <> w -> u <> w ->
  gammaA (Pcond (fun d : dom => znotin 0 (d u) || znotin 0 (d w))
                (fun d => prop_fdiv v u w (prop_cdiv v u w d)) d) a ->
  mem (a v) (mulback (d u) (d w)).
Proof.
  intros u v w d a Huv Hvw Huw H. unfold Pcond in H.
  destruct (znotin 0 (d u) || znotin 0 (d w)) eqn:C.
  - destruct (div_best v u w) as (Hf & Hc & _); auto.
    destruct (best_props (prop_fdiv v u w) (rel (CFdiv v u w))) as (Mf & Rf & Sf);
      [intros e; rewrite <- Ibest_Ibest_rel; apply Hf|].
    destruct (best_props (prop_cdiv v u w) (rel (CCdiv v u w))) as (Mc & Rc & Sc');
      [intros e; rewrite <- Ibest_Ibest_rel; apply Hc|].
    assert (Hg : gammaA (prop_cdiv v u w d) a) by (apply Rf; exact H).
    pose proof (proj1 (simI_gamma _ _) (Hc d) a) as Ec. rewrite Ibest_Ibest_rel in Ec.
    apply Ec in Hg.
    pose proof (proj1 (simI_gamma _ _) (Hf (prop_cdiv v u w d)) a) as Ef. rewrite Ibest_Ibest_rel in Ef.
    apply Ef in H. apply (Ibest_rel_mono _ (prop_cdiv v u w d) d (Rc d)) in H.
    split.
    + apply (Ibest_rel_lo (rel (CCdiv v u w)) d v _); [|exact (Hg v)].
      intros b [Hb Hr]. apply rel_cdiv_iff in Hr. destruct Hr as [Hz Hr]. rewrite Hr.
      apply (proj1 (mulback_bounds (d u) (d w) (b u) (b w) (Hb u) (Hb w) Hz)).
    + apply (Ibest_rel_hi (rel (CFdiv v u w)) d v _); [|exact (H v)].
      intros b [Hb Hr]. apply rel_fdiv_iff in Hr. destruct Hr as [Hz Hr]. rewrite Hr.
      apply (proj2 (mulback_bounds (d u) (d w) (b u) (b w) (Hb u) (Hb w) Hz)).
  - apply orb_false_iff in C. destruct C as [C1 C2].
    unfold mulback, mulback_body. rewrite C1, C2. apply mem_itop.
Qed.

Lemma mul2026_sub_2007 : forall x y z, x <> y -> y <> z -> x <> z ->
  forall d, Gsub (prop_mul2026 x y z d) (prop_mul2007 x y z d).
Proof.
  intros x y z Hxy Hyz Hxz d a Ha.
  set (c1 := fun d : dom => znotin 0 (d x) || znotin 0 (d z)).
  set (c2 := fun d : dom => znotin 0 (d x) || znotin 0 (d y)).
  set (F1 := fun d => prop_fdiv y x z (prop_cdiv y x z d)).
  set (F2 := fun d => prop_fdiv z x y (prop_cdiv z x y d)).
  destruct (div_props y x z) as (M1 & R1 & S1); auto.
  destruct (div_props z x y) as (M2 & R2 & S2); auto.
  change (gammaA (refine d x (imul (d y) (d z)) (fun d => Pcond c2 F2 (Pcond c1 F1 d))) a) in Ha.
  apply refine_out in Ha. destruct Ha as [_ Ha].
  set (d1 := dupd d x (sqmeet (d x) (imul (d y) (d z)))) in *.
  set (e1 := Pcond c1 F1 d1) in *.
  assert (Pc1 : Pred (Pcond c1 F1)) by (apply Pred_cond; exact R1).
  assert (Pc2 : Pred (Pcond c2 F2)) by (apply Pred_cond; exact R2).
  assert (He1 : gammaA e1 a) by (apply Pc2; exact Ha).
  assert (Hd1 : gammaA d1 a) by (apply Pc1; exact He1).
  assert (K1 : forall b, gammaA e1 b -> mem (b y) (mulback (d1 x) (d1 z)))
    by (intros b Hb; exact (div_pair_mulback x y z d1 b Hxy Hyz Hxz Hb)).
  set (d2 := dupd d1 y (sqmeet (d1 y) (mulback (d1 x) (d1 z)))).
  assert (Ge : Gsub e1 d2).
  { intros b Hb. apply gammaA_dupd_meet. split; [apply Pc1; exact Hb|apply K1; exact Hb]. }
  assert (K2 : mem (a z) (mulback (e1 x) (e1 y)))
    by exact (div_pair_mulback x z y e1 a Hxz (not_eq_sym Hyz) Hxy Ha).
  assert (NBe1 : ~ isbotI e1) by exact (nonbot_of_gamma e1 a He1).
  assert (L : forall w, sqle (e1 w) (d2 w)) by (apply leI_nonbot; auto; apply Gsub_leI; exact Ge).
  assert (K2' : mem (a z) (mulback (d2 x) (d2 y))).
  { apply (proj1 (sqle_sub _ _) (mulback_mono (e1 x) (e1 y) (d2 x) (d2 y)
             (fun B => NBe1 (ex_intro _ x B)) (fun B => NBe1 (ex_intro _ y B)) (L x) (L y))).
    exact K2. }
  assert (Hd2 : gammaA d2 a) by (apply Ge; exact He1).
  pose proof (proj1 (gammaA_dupd_meet _ _ _ _) Hd1) as [Hd Hx].
  unfold prop_mul2007. apply refine_in; [exact Hd|exact Hx|]. cbv beta. fold d1.
  apply refine_in; [exact Hd1|apply K1; exact He1|]. cbv beta. fold d2.
  apply refine_in; [exact Hd2|exact K2'|]. cbv beta.
  apply gammaA_dupd_meet. split; [exact Hd2|exact K2'].
Qed.

(** The domain function [d = {x |-> [2,2], y |-> [-1,1], z |-> [-1,2]}]. *)
Definition dex (x y z : X) : dom :=
  dupd (dupd (dupd (fun _ => itop) z (Fin (-1), Fin 2)) y (Fin (-1), Fin 1)) x (Fin 2, Fin 2).

Lemma dupd_eq : forall d x i, dupd d x i x = i.
Proof. intros d x i. unfold dupd. xsimp. reflexivity. Qed.

Lemma dupd_neq : forall d x i w, w <> x -> dupd d x i w = d w.
Proof. intros d x i w H. unfold dupd. xsimp. reflexivity. Qed.

Lemma mul_counterexample : forall x y z, x <> y -> y <> z -> x <> z ->
  ~ leI (prop_mul2007 x y z (dex x y z)) (prop_mul2026 x y z (dex x y z)).
Proof.
  intros x y z Hxy Hyz Hxz L. apply leI_gamma in L.
  set (d := dex x y z) in *.
  assert (Dx : d x = (Fin 2, Fin 2)) by (unfold d, dex; apply dupd_eq).
  assert (Dy : d y = (Fin (-1), Fin 1))
    by (unfold d, dex; rewrite dupd_neq by congruence; apply dupd_eq).
  assert (Dz : d z = (Fin (-1), Fin 2))
    by (unfold d, dex; rewrite !dupd_neq by congruence; apply dupd_eq).
  assert (Do : forall w, w <> x -> w <> y -> w <> z -> d w = itop)
    by (intros w H1 H2 H3; unfold d, dex; rewrite !dupd_neq by congruence; reflexivity).
  set (a := aupd (aupd (aupd (fun _ => 0) z (-1)) y (-1)) x 2).
  assert (Ax : a x = 2) by (unfold a; apply aupd_eq).
  assert (Ay : a y = -1) by (unfold a; rewrite aupd_neq by congruence; apply aupd_eq).
  assert (Az : a z = -1) by (unfold a; rewrite !aupd_neq by congruence; apply aupd_eq).
  assert (Ha : gammaA d a).
  { intros w. change (mem (a w) (d w)).
    destruct (X_eq_dec w x) as [->|nx]; [rewrite Dx, Ax; split; simpl; lia|].
    destruct (X_eq_dec w y) as [->|ny]; [rewrite Dy, Ay; split; simpl; lia|].
    destruct (X_eq_dec w z) as [->|nz]; [rewrite Dz, Az; split; simpl; lia|].
    rewrite Do by auto. apply mem_itop. }
  set (d1 := dupd d x (sqmeet (d x) (imul (d y) (d z)))).
  assert (E1x : d1 x = (Fin 2, Fin 2)) by (unfold d1; rewrite dupd_eq, Dx, Dy, Dz; reflexivity).
  assert (E1y : d1 y = (Fin (-1), Fin 1)) by (unfold d1; rewrite dupd_neq by congruence; exact Dy).
  assert (E1z : d1 z = (Fin (-1), Fin 2)) by (unfold d1; rewrite dupd_neq by congruence; exact Dz).
  (* [a] is in the result of [I^2007] *)
  assert (H07 : gammaA (prop_mul2007 x y z d) a).
  { assert (Mx : mem (a x) (imul (d y) (d z))) by (rewrite Ax, Dy, Dz; split; simpl; lia).
    assert (Hd1 : gammaA d1 a) by (apply gammaA_dupd_meet; split; auto).
    assert (My : mem (a y) (mulback (d1 x) (d1 z))) by (rewrite Ay, E1x, E1z; split; simpl; lia).
    set (d2 := dupd d1 y (sqmeet (d1 y) (mulback (d1 x) (d1 z)))).
    assert (Hd2 : gammaA d2 a) by (apply gammaA_dupd_meet; split; auto).
    assert (E2x : d2 x = (Fin 2, Fin 2)) by (unfold d2; rewrite dupd_neq by congruence; exact E1x).
    assert (E2y : d2 y = (Fin (-1), Fin 1))
      by (unfold d2; rewrite dupd_eq, E1y, E1x, E1z; reflexivity).
    assert (Mz : mem (a z) (mulback (d2 x) (d2 y))) by (rewrite Az, E2x, E2y; split; simpl; lia).
    unfold prop_mul2007. apply refine_in; [exact Ha|exact Mx|]. cbv beta. fold d1.
    apply refine_in; [exact Hd1|exact My|]. cbv beta. fold d2.
    apply refine_in; [exact Hd2|exact Mz|]. cbv beta.
    apply gammaA_dupd_meet. split; [exact Hd2|exact Mz]. }
  (* but not in the result of [I^2026] *)
  apply L in H07. clear L.
  destruct (div_best y x z) as (Hf & Hc & _); auto.
  destruct (best_props (prop_fdiv y x z) (rel (CFdiv y x z))) as (Mf & Rf & Sf);
    [intros e; rewrite <- Ibest_Ibest_rel; apply Hf|].
  destruct (div_props z x y) as (M2 & R2 & S2); auto.
  change (gammaA (refine d x (imul (d y) (d z)) (fun d0 =>
    Pcond (fun d : dom => znotin 0 (d x) || znotin 0 (d y)) (fun d => prop_fdiv z x y (prop_cdiv z x y d))
     (Pcond (fun d : dom => znotin 0 (d x) || znotin 0 (d z))
            (fun d => prop_fdiv y x z (prop_cdiv y x z d)) d0))) a) in H07.
  apply refine_out in H07. destruct H07 as [_ H07]. fold d1 in H07.
  apply (Pred_cond _ _ R2) in H07.
  unfold Pcond in H07. cbv beta in H07.
  assert (C1 : znotin 0 (d1 x) || znotin 0 (d1 z) = true) by (rewrite E1x, E1z; reflexivity).
  rewrite C1 in H07. apply Rf in H07.
  apply (proj1 (simI_gamma _ _) (Hc d1) a) in H07. rewrite Ibest_Ibest_rel in H07.
  pose proof (H07 y) as Hy. change (mem (a y) (alpha_i (proj (Sol (rel (CCdiv y x z)) d1) y))) in Hy.
  apply (alpha_i_single_mem _ 1) in Hy; [rewrite Ay in Hy; discriminate|].
  intros u [b [[Hb Hr] <-]]. apply rel_cdiv_iff in Hr. destruct Hr as [Hbz Hr].
  pose proof (Hb x) as Bx. pose proof (Hb y) as By. pose proof (Hb z) as Bz.
  change (mem (b x) (d1 x)) in Bx. change (mem (b y) (d1 y)) in By. change (mem (b z) (d1 z)) in Bz.
  rewrite E1x in Bx. rewrite E1y in By. rewrite E1z in Bz.
  destruct Bx as [Bx1 Bx2]. destruct By as [By1 By2]. destruct Bz as [Bz1 Bz2]. simpl in *.
  assert (Ex : b x = 2) by lia. rewrite Ex in Hr.
  assert (Hz3 : b z = -1 \/ b z = 1 \/ b z = 2) by lia.
  destruct Hz3 as [Ez|[Ez|Ez]]; rewrite Ez in Hr; simpl in Hr; lia.
Qed.

(** ** [autorocq 21] [I^2026[x = y * z]] is strictly stronger than
    [I^2007[x = y * z]], with the counterexample
    [d = {x |-> [2,2], y |-> [-1,1], z |-> [-1,2]}]. *)
Theorem mul2026_lt_mul2007 : forall x y z, x <> y -> y <> z -> x <> z ->
  pltI (prop_mul2026 x y z) (prop_mul2007 x y z) /\
  ~ leI (prop_mul2007 x y z (dex x y z)) (prop_mul2026 x y z (dex x y z)).
Proof.
  intros x y z Hxy Hyz Hxz.
  assert (C : ~ leI (prop_mul2007 x y z (dex x y z)) (prop_mul2026 x y z (dex x y z)))
    by (apply mul_counterexample; auto).
  split; [split|exact C].
  - intros d. apply Gsub_leI. apply mul2026_sub_2007; auto.
  - intros H. apply C. apply H.
Qed.

End Vars.

(* ======================================================================= *)
(** * Axiom audit of the 21 claims                                         *)
(* ======================================================================= *)

Print Assumptions concrete_closure.            (* 1 *)
Print Assumptions D_complete_lattice.          (* 2 *)
Print Assumptions galois_x.                    (* 3 *)
Print Assumptions galois_closure.              (* 4 *)
Print Assumptions sound_compose.               (* 5 *)
Print Assumptions chaotic_iteration.           (* 6 *)
Print Assumptions I_lattice.                   (* 7 *)
Print Assumptions Itilde_complete_lattice.     (* 8 *)
Print Assumptions galois_i.                    (* 9 *)
Print Assumptions I_complete_lattice.          (* 10 *)
Print Assumptions galois_I.                    (* 11 *)
Print Assumptions boundsZ_iff_best.            (* 12 *)
Print Assumptions interval_arith_best.         (* 13 *)
Print Assumptions add_sub_best.                (* 14 *)
Print Assumptions fdivpos_best.                (* 15 *)
Print Assumptions join_preserves_alpha_completeness. (* 16 *)
Print Assumptions div_best.                    (* 17 *)
Print Assumptions mul_cdiv_fdiv.               (* 18 *)
Print Assumptions mul2026_props.               (* 19 *)
Print Assumptions mul2007_props.               (* 20 *)
Print Assumptions mul2026_lt_mul2007.          (* 21 *)
