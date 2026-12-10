(** * Claim 5

    Paper claim (Proposition, [galois-closure-proposition]):

    "For any Galois connection A <-alpha,gamma-> B, if f in A -> A is a closure
     operator, then so is alpha o f o gamma [5]."

    Recall that in the paper a closure operator is monotone, *reductive* and
    idempotent (constraint propagation removes values). *)

From Stdlib Require Import ZArith List.
From Paper Require Import claim1 claim2 claim3.

Section GaloisClosure.

  Context {A B : Type}.
  Variable leA : A -> A -> Prop.
  Variable leB : B -> B -> Prop.
  Variable alpha : A -> B.
  Variable gamma : B -> A.

  Hypothesis PA : preorder leA.
  Hypothesis PB : preorder leB.
  Hypothesis G : galois leA leB alpha gamma.

  Let trA := proj2 PA.
  Let trB := proj2 PB.

  Definition gtransfer (f : A -> A) : B -> B := fun b => alpha (f (gamma b)).

  Lemma gtransfer_monotone : forall f,
    monotone leA f -> monotone leB (gtransfer f).
  Proof.
    intros f Hf b b' H. unfold gtransfer.
    apply (galois_mono_alpha leA leB alpha gamma PA PB G).
    apply Hf.
    apply (galois_mono_gamma leA leB alpha gamma PA PB G).
    exact H.
  Qed.

  Lemma gtransfer_reductive : forall f,
    monotone leA f -> reductive leA f -> reductive leB (gtransfer f).
  Proof.
    intros f Hmono Hred b. unfold gtransfer.
    eapply trB.
    - apply (galois_mono_alpha leA leB alpha gamma PA PB G). apply Hred.
    - apply (galois_reductive leA leB alpha gamma PA PB G).
  Qed.

  Lemma gtransfer_idempotent : forall f,
    monotone leA f -> reductive leA f -> idempotent leA f ->
    idempotent leB (gtransfer f).
  Proof.
    intros f Hmono Hred Hidem b. split.
    - (* g (g b) <= g b : follows from monotonicity and reductivity of g *)
      apply gtransfer_monotone; [ exact Hmono | ].
      apply gtransfer_reductive; assumption.
    - (* g b <= g (g b) *)
      unfold gtransfer.
      (* let u := f (gamma b); we show u <= f (gamma (alpha u)) *)
      apply (galois_mono_alpha leA leB alpha gamma PA PB G).
      eapply trA.
      + (* u <= f u, because f u = f (f (gamma b)) is equivalent to u *)
        apply (proj2 (Hidem (gamma b))).
      + (* f u <= f (gamma (alpha u)) by monotonicity of f and extensivity *)
        apply Hmono.
        apply (galois_extensive leA leB alpha gamma PA PB G).
  Qed.

  (** *** Claim 5 *)
  Theorem claim5 : forall f, closure_op leA f -> closure_op leB (gtransfer f).
  Proof.
    intros f [Hmono [Hred Hidem]].
    split; [ apply gtransfer_monotone; assumption | ].
    split; [ apply gtransfer_reductive; assumption
           | apply gtransfer_idempotent; assumption ].
  Qed.

End GaloisClosure.

Arguments gtransfer {A B} alpha gamma f b.
Arguments claim5 {A B} leA leB alpha gamma PA PB G f.

(** As a corollary, the best Cartesian propagator [[c]]_x is a closure
    operator, since the concrete propagator [[c]] is one (claim 1). *)
Corollary dsem_closure : forall (V : Type) (c : Constr V),
  closure_op (@dle V) (dsem c).
Proof.
  intros V c.
  apply (claim5 (@Incl V) (@dle V) alphax gammax).
  - split; [ apply Incl_refl | apply Incl_trans ].
  - apply dle_preorder.
  - apply claim3.
  - apply csem_closure.
Qed.
