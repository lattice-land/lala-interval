(** * Claim 13

    Paper claim (Theorem "Soundness commutation" [13]):

    "Let <P(Asn), subseteq> <-alpha,gamma-> <A, <=> <-alpha',gamma'-> <B, [=> be
     successive abstractions of the concrete domain and S^A[.] in A -> A and
     S^B[.] in B -> B.  Then, for every constraint c, if we have

        alpha o [[c]] o gamma <= S^A[.]   and   alpha' o S^A[c] o gamma' [= S^B[.]

     then alpha' o alpha o [[c]] o gamma o gamma' [= S^B[.]"

    Only the monotonicity of [alpha'] (a consequence of the second Galois
    connection) and the transitivity of [ [= ] are needed. *)

From Stdlib Require Import ZArith List.
From Paper Require Import claim1 claim2 claim3 claim6.

Section SoundnessCommutation.

  Context {C A B : Type}.
  Variable leC : C -> C -> Prop.
  Variable leA : A -> A -> Prop.
  Variable leB : B -> B -> Prop.
  Variable alpha : C -> A.   Variable gamma : A -> C.
  Variable alpha' : A -> B.  Variable gamma' : B -> A.

  Hypothesis PA : preorder leA.
  Hypothesis PB : preorder leB.
  Hypothesis G' : galois leA leB alpha' gamma'.

  (** The composite abstraction. *)
  Definition alphac : C -> B := fun x => alpha' (alpha x).
  Definition gammac : B -> C := fun z => gamma (gamma' z).

  (** *** Claim 13 *)
  Theorem claim13 : forall (f : C -> C) (pA : A -> A) (pB : B -> B),
    sound leA alpha gamma f pA ->
    sound leB alpha' gamma' pA pB ->
    sound leB alphac gammac f pB.
  Proof.
    intros f pA pB H1 H2 b. unfold bca, alphac, gammac.
    eapply (proj2 PB).
    - apply (galois_mono_alpha leA leB alpha' gamma' PA PB G').
      apply (H1 (gamma' b)).
    - apply (H2 b).
  Qed.

End SoundnessCommutation.

Arguments alphac {C A B} alpha alpha' x.
Arguments gammac {C A B} gamma gamma' z.
Arguments claim13 {C A B} leA leB alpha gamma alpha' gamma' PA PB G' f pA pB.

(** *** Instance: the concrete / Cartesian / interval chain.

    Proving a propagator sound with respect to the *Cartesian* abstraction, and
    then proving the interval propagator sound with respect to the Cartesian
    one, gives soundness with respect to the concrete semantics for free. *)

From Paper Require Import claim8 claim9 claim10 claim11 claim12.

Corollary claim13_interval (V : Type) :
  forall (c : Constr V) (pD : CartD V -> CartD V) (pI : IDom V -> IDom V),
    sound (@dle V) alphax gammax (csem c) pD ->
    sound (@idle V) alphaI gammaI pD pI ->
    sound (@idle V) alphaIc gammaIc (csem c) pI.
Proof.
  intros c pD pI H1 H2.
  apply (claim13 (@dle V) (@idle V) alphax gammax alphaI gammaI
                 (dle_preorder V) (@idle_preorder V) claim12 (csem c) pD pI H1 H2).
Qed.
