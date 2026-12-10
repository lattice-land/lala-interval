(** * Claim 14

    Paper claim:

    "A corollary that the best and best on assignment properties also commute:
     since we have [=, it also covers = [14]."

    That is, in the setting of claim 13, replacing the two inequalities by
    equalities (up to the equivalence induced by the orders) yields an
    equality; and the same holds when the equalities are only required on the
    abstract elements whose concretisation is a single assignment (the "best on
    assignment" property).

    The restriction is captured by an arbitrary predicate [Good] on concrete
    elements; instantiating [Good] with "is a singleton set of assignments"
    gives exactly the "best on assignment" property of the paper, see
    [claim14_boa_interval]. *)

From Stdlib Require Import ZArith List.
From Paper Require Import claim1 claim2 claim3 claim6 claim8 claim9 claim10
                          claim11 claim12 claim13.

(** The heterogeneous counterpart of [eqv_mono]. *)
Lemma eqv_hmono {A B} (leA : A -> A -> Prop) (leB : B -> B -> Prop) (f : A -> B) :
  hmonotone leA leB f -> forall x y, eqv leA x y -> eqv leB (f x) (f y).
Proof. intros Hf x y [H1 H2]; split; apply Hf; assumption. Qed.

Section BestCommutation.

  Context {C A B : Type}.
  Variable leA : A -> A -> Prop.
  Variable leB : B -> B -> Prop.
  Variable alpha : C -> A.   Variable gamma : A -> C.
  Variable alpha' : A -> B.  Variable gamma' : B -> A.

  Hypothesis PA : preorder leA.
  Hypothesis PB : preorder leB.
  Hypothesis G' : galois leA leB alpha' gamma'.

  (** *** Claim 14, "best" case *)
  Theorem claim14_best : forall (f : C -> C) (pA : A -> A) (pB : B -> B),
    best leA alpha gamma f pA ->
    best leB alpha' gamma' pA pB ->
    best leB (alphac alpha alpha') (gammac gamma gamma') f pB.
  Proof.
    intros f pA pB H1 H2 b.
    eapply eqv_trans; [ apply (proj2 PB) | | apply (H2 b) ].
    unfold bca, alphac, gammac.
    apply (eqv_hmono leA leB alpha').
    - apply (galois_mono_alpha leA leB alpha' gamma' PA PB G').
    - apply (H1 (gamma' b)).
  Qed.

  (** *** Claim 14, "best on assignment" case *)

  Variable Good : C -> Prop.

  Definition best_on (al : C -> A) (ga : A -> C) (f : C -> C) (p : A -> A) : Prop :=
    forall a, Good (ga a) -> eqv leA (bca al ga f a) (p a).

  Definition best_on' (al : A -> B) (ga : B -> A) (f : A -> A) (p : B -> B) : Prop :=
    forall b, Good (gamma (ga b)) -> eqv leB (bca al ga f b) (p b).

  Theorem claim14_boa : forall (f : C -> C) (pA : A -> A) (pB : B -> B),
    best_on alpha gamma f pA ->
    best_on' alpha' gamma' pA pB ->
    forall b, Good (gammac gamma gamma' b) ->
      eqv leB (bca (alphac alpha alpha') (gammac gamma gamma') f b) (pB b).
  Proof.
    intros f pA pB H1 H2 b Hb.
    eapply eqv_trans; [ apply (proj2 PB) | | apply (H2 b Hb) ].
    unfold bca, alphac, gammac in *.
    apply (eqv_hmono leA leB alpha').
    - apply (galois_mono_alpha leA leB alpha' gamma' PA PB G').
    - apply (H1 (gamma' b) Hb).
  Qed.

End BestCommutation.

Arguments claim14_best {C A B} leA leB alpha gamma alpha' gamma' PA PB G' f pA pB.
Arguments best_on {C A} leA Good al ga f p.
Arguments claim14_boa {C A B} leA leB alpha gamma alpha' gamma' PA PB G' Good f pA pB.

(** *** Instances for the concrete / Cartesian / interval chain *)

Corollary claim14_best_interval (V : Type) :
  forall (c : Constr V) (pD : CartD V -> CartD V) (pI : IDom V -> IDom V),
    best (@dle V) alphax gammax (csem c) pD ->
    best (@idle V) alphaI gammaI pD pI ->
    best (@idle V) alphaIc gammaIc (csem c) pI.
Proof.
  intros c pD pI H1 H2.
  apply (claim14_best (@dle V) (@idle V) alphax gammax alphaI gammaI
                      (dle_preorder V) (@idle_preorder V) claim12 (csem c) pD pI H1 H2).
Qed.

(** "Best on assignment": the concretisation contains exactly one assignment. *)
Definition is_singleton {V : Type} (P : PAsn V) : Prop :=
  exists asn, SEq P (fun a => a = asn).

Corollary claim14_boa_interval (V : Type) :
  forall (c : Constr V) (pD : CartD V -> CartD V) (pI : IDom V -> IDom V),
    (forall d, is_singleton (gammax d) ->
       eqv (@dle V) (bca alphax gammax (csem c) d) (pD d)) ->
    (forall e, is_singleton (gammax (gammaI e)) ->
       eqv (@idle V) (bca alphaI gammaI pD e) (pI e)) ->
    forall e, is_singleton (gammaIc e) ->
      eqv (@idle V) (bca alphaIc gammaIc (csem c) e) (pI e).
Proof.
  intros c pD pI H1 H2 e He.
  apply (claim14_boa (@dle V) (@idle V) alphax gammax alphaI gammaI
                     (dle_preorder V) (@idle_preorder V) claim12
                     (@is_singleton V) (csem c) pD pI H1 H2 e He).
Qed.
