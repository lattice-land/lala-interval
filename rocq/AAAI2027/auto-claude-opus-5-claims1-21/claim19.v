(** * Claim 19

    Paper claim (Theorem "Join preserves alpha-completeness" [19]):

    "Let C and A be lattices equipped with a Galois connection C <-a,g-> A, and
     p in A -> A a propagator of the form p1 |_|. p2 given p1, p2 in A -> A with
     |_|. the pointwise join on A.  Then, p is alpha-complete iff both p1 and p2
     are alpha-complete."

    The paper also remarks that a function returning the bottom element is
    always alpha-complete but never sound; this is [bot_acomplete] below. *)

From Stdlib Require Import ZArith List.
From Paper Require Import claim1 claim2 claim3 claim6.

Section JoinCompleteness.

  Context {C A : Type}.
  Variable leA : A -> A -> Prop.
  Variable alpha : C -> A.
  Variable gamma : A -> C.

  Hypothesis PA : preorder leA.

  Variable join : A -> A -> A.
  Hypothesis Hjoin : forall x y, is_join leA x y (join x y).

  (** The pointwise join of two propagators. *)
  Definition pjoin (p1 p2 : A -> A) : A -> A := fun a => join (p1 a) (p2 a).

  (** *** Claim 19 *)
  Theorem claim19 : forall (f : C -> C) (p1 p2 : A -> A),
    acomplete leA alpha gamma f (pjoin p1 p2) <->
    (acomplete leA alpha gamma f p1 /\ acomplete leA alpha gamma f p2).
  Proof.
    intros f p1 p2; split.
    - intros H; split; intros a; eapply (proj2 PA); [ | apply (H a) | | apply (H a) ].
      + apply (proj1 (Hjoin (p1 a) (p2 a))). left; reflexivity.
      + apply (proj1 (Hjoin (p1 a) (p2 a))). right; reflexivity.
    - intros [H1 H2] a. unfold pjoin.
      apply (proj2 (Hjoin (p1 a) (p2 a))).
      intros k [Hk | Hk]; subst k; [ apply H1 | apply H2 ].
  Qed.

  (** The remark of the paper: the constant bottom function is alpha-complete. *)
  Lemma bot_acomplete : forall (bot : A), (forall a, leA bot a) ->
    forall f, acomplete leA alpha gamma f (fun _ => bot).
  Proof. intros bot Hbot f a. apply Hbot. Qed.

End JoinCompleteness.

Arguments pjoin {A} join p1 p2.
Arguments claim19 {C A} leA alpha gamma PA join Hjoin f p1 p2.
