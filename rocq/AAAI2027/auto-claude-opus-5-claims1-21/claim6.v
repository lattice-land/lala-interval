(** * Claim 6

    Paper claim:

    "The functional composition of monotone and sound propagators is sound [6]:
     this is important as it means it suffices to prove soundness independently
     on each propagator."

    Recall the definitions of the paper: given a Galois connection
    P(Asn) <-alpha,gamma-> A and a constraint c, a propagator p_c in A -> A is

      sound            iff  alpha o [[c]] o gamma  <=  p_c
      alpha-complete    iff  alpha o [[c]] o gamma  >=  p_c
      best             iff  both.

    This file introduces those notions (they are used again in claims 13, 14,
    15, 16, 17, 19, 20 and 21) together with the composition of a list of
    functions, and proves the claim. *)

From Stdlib Require Import ZArith List.
Import ListNotations.
From Paper Require Import claim1 claim2 claim3.

(** ** Soundness, alpha-completeness, best propagators *)

Section SoundnessDefs.

  Context {C A : Type}.
  Variable leA : A -> A -> Prop.
  Variable alpha : C -> A.
  Variable gamma : A -> C.

  (** The best correct upper approximation [alpha o f o gamma]. *)
  Definition bca (f : C -> C) : A -> A := fun a => alpha (f (gamma a)).

  Definition sound (f : C -> C) (p : A -> A) : Prop := ple leA (bca f) p.
  Definition acomplete (f : C -> C) (p : A -> A) : Prop := ple leA p (bca f).
  Definition best (f : C -> C) (p : A -> A) : Prop :=
    forall a, eqv leA (bca f a) (p a).

  Lemma best_iff : forall f p, best f p <-> (sound f p /\ acomplete f p).
  Proof.
    intros f p; split.
    - intros H; split; intros a; apply (H a).
    - intros [H1 H2] a; split; [ apply H1 | apply H2 ].
  Qed.

End SoundnessDefs.

Arguments bca {C A} alpha gamma f a.
Arguments sound {C A} leA alpha gamma f p.
Arguments acomplete {C A} leA alpha gamma f p.
Arguments best {C A} leA alpha gamma f p.

(** ** Composition of a list of functions *)

Fixpoint comp_list {X : Type} (ps : list (X -> X)) (x : X) : X :=
  match ps with
  | []       => x
  | p :: ps' => p (comp_list ps' x)
  end.

Lemma comp_list_monotone {X} (le : X -> X -> Prop) (ps : list (X -> X)) :
  (forall p, In p ps -> monotone le p) -> monotone le (comp_list ps).
Proof.
  induction ps as [ | p ps IH ]; simpl; intros H x y Hxy.
  - exact Hxy.
  - apply H; [ left; reflexivity | ].
    apply IH; [ intros q Hq; apply H; right; exact Hq | exact Hxy ].
Qed.

Lemma comp_list_reductive {X} (le : X -> X -> Prop) (ps : list (X -> X)) :
  preorder le ->
  (forall p, In p ps -> reductive le p) -> reductive le (comp_list ps).
Proof.
  intros [Hrefl Htrans].
  induction ps as [ | p ps IH ]; simpl; intros H x.
  - apply Hrefl.
  - eapply Htrans.
    + apply H; left; reflexivity.
    + apply IH. intros q Hq; apply H; right; exact Hq.
Qed.

(** ** Claim 6 *)

Section Composition.

  Context {C A : Type}.
  Variable leC : C -> C -> Prop.
  Variable leA : A -> A -> Prop.
  Variable alpha : C -> A.
  Variable gamma : A -> C.

  Hypothesis PC : preorder leC.
  Hypothesis PA : preorder leA.
  Hypothesis G : galois leC leA alpha gamma.

  (** The identity (empty composition) is sound. *)
  Lemma sound_id : sound leA alpha gamma (fun c => c) (fun a => a).
  Proof.
    intros a. unfold bca. apply (galois_reductive leC leA alpha gamma PC PA G).
  Qed.

  (** *** Claim 6: soundness is preserved by functional composition. *)
  Theorem claim6 : forall (f g : C -> C) (p q : A -> A),
    monotone leC f -> monotone leC g ->
    sound leA alpha gamma f p ->
    sound leA alpha gamma g q ->
    sound leA alpha gamma (fun c => f (g c)) (fun a => p (q a)).
  Proof.
    intros f g p q Hf Hg Hp Hq a.
    unfold bca in *.
    eapply (proj2 PA).
    - (* alpha (f (g (gamma a))) <= alpha (f (gamma (q a))) *)
      apply (galois_mono_alpha leC leA alpha gamma PC PA G).
      apply Hf.
      eapply (proj2 PC).
      + apply (galois_extensive leC leA alpha gamma PC PA G).
      + apply (galois_mono_gamma leC leA alpha gamma PC PA G). apply Hq.
    - (* alpha (f (gamma (q a))) <= p (q a) *)
      apply Hp.
  Qed.

  (** The same statement for an arbitrary number of propagators. *)
  Theorem claim6_list : forall (fs : list (C -> C)) (ps : list (A -> A)),
    length fs = length ps ->
    (forall f, In f fs -> monotone leC f) ->
    Forall2 (sound leA alpha gamma) fs ps ->
    sound leA alpha gamma (comp_list fs) (comp_list ps).
  Proof.
    intros fs ps _ Hmono HF. revert Hmono.
    induction HF as [ | f p fs ps Hfp HF IH ]; simpl; intros Hmono.
    - apply sound_id.
    - apply (claim6 f (comp_list fs) p (comp_list ps)).
      + apply Hmono; left; reflexivity.
      + apply comp_list_monotone. intros q Hq; apply Hmono; right; exact Hq.
      + exact Hfp.
      + apply IH. intros q Hq; apply Hmono; right; exact Hq.
  Qed.

  (** Monotonicity and reductivity are preserved by composition as well, which
      is what guarantees the existence of the greatest fixpoint (see claim 7). *)
  Lemma comp_preserves_monotone : forall f g,
    monotone leC f -> monotone leC g -> monotone leC (fun c => f (g c)).
  Proof. intros f g Hf Hg x y H; apply Hf, Hg, H. Qed.

  Lemma comp_preserves_reductive : forall f g,
    reductive leC f -> reductive leC g -> reductive leC (fun c => f (g c)).
  Proof. intros f g Hf Hg x. eapply (proj2 PC); [ apply Hf | apply Hg ]. Qed.

End Composition.

(** *** Instance: propagators over the Cartesian abstraction.

    Since the concrete propagators [[c]] are monotone (claim 1), soundness of
    each [p_i] with respect to its own constraint [c_i] entails soundness of
    their composition with respect to [ [[c_1]] o ... o [[c_n]] ]. *)
Lemma csem_list_comp_list (V : Type) : forall (cs : list (Constr V)),
  csem_list cs = comp_list (map (@csem V) cs).
Proof.
  induction cs as [ | c cs IH ]; simpl; [ reflexivity | rewrite IH; reflexivity ].
Qed.

Corollary claim6_cartesian (V : Type) :
  forall (cs : list (Constr V)) (ps : list (CartD V -> CartD V)),
    Forall2 (fun c p => sound (@dle V) alphax gammax (csem c) p) cs ps ->
    sound (@dle V) alphax gammax (csem_list cs) (comp_list ps).
Proof.
  intros cs ps HF.
  rewrite (csem_list_comp_list V cs).
  apply (claim6_list (@Incl V) (@dle V) alphax gammax).
  - split; [ apply Incl_refl | apply Incl_trans ].
  - apply dle_preorder.
  - apply claim3.
  - rewrite length_map.
    induction HF as [ | c p cs ps Hcp HF IH ]; simpl; [ reflexivity | ].
    rewrite IH; reflexivity.
  - intros f Hf. apply in_map_iff in Hf. destruct Hf as [c [Heqf _]].
    subst f. apply csem_monotone.
  - induction HF as [ | c p cs ps Hcp HF IH ]; simpl.
    + constructor.
    + constructor; assumption.
Qed.
