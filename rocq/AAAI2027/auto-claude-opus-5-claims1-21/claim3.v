(** * Claim 3

    Paper claim:

    "The pair <alpha_x, gamma_x> is a Galois connection [3]."

    with

      alpha_x(P) = x in X |-> { asn(x) | asn in P }
      gamma_x(Pbar) = { asn in Asn | forall x in X, asn(x) in Pbar(x) }

    This file also introduces the generic notion of Galois connection used
    throughout, and defines the best Cartesian propagator
    [dsem c = alpha_x o [[c]] o gamma_x]. *)

From Stdlib Require Import ZArith List.
From Paper Require Import claim1 claim2.

Open Scope Z_scope.

(** ** Generic Galois connections *)

Section GaloisDefs.
  Context {A B : Type}.
  (** [monotone] of [claim1] is stated for endofunctions; here we need the
      heterogeneous version. *)
  Variable leA : A -> A -> Prop.
  Variable leB : B -> B -> Prop.
  Variable alpha : A -> B.
  Variable gamma : B -> A.

  Definition hmonotone (f : A -> B) : Prop := forall x y, leA x y -> leB (f x) (f y).

  Definition galois : Prop := forall a b, leB (alpha a) b <-> leA a (gamma b).

End GaloisDefs.

Arguments hmonotone {A B} leA leB f.
Arguments galois {A B} leA leB alpha gamma.

(** Standard consequences of a Galois connection.  We state them as plain
    lemmas (rather than inside a section) so that all of them take exactly the
    same explicit arguments. *)

Lemma galois_extensive {A B} (leA : A -> A -> Prop) (leB : B -> B -> Prop)
      (alpha : A -> B) (gamma : B -> A)
      (PA : preorder leA) (PB : preorder leB) (G : galois leA leB alpha gamma) :
  forall a, leA a (gamma (alpha a)).
Proof. intros a. apply G. apply PB. Qed.

Lemma galois_reductive {A B} (leA : A -> A -> Prop) (leB : B -> B -> Prop)
      (alpha : A -> B) (gamma : B -> A)
      (PA : preorder leA) (PB : preorder leB) (G : galois leA leB alpha gamma) :
  forall b, leB (alpha (gamma b)) b.
Proof. intros b. apply G. apply PA. Qed.

Lemma galois_mono_alpha {A B} (leA : A -> A -> Prop) (leB : B -> B -> Prop)
      (alpha : A -> B) (gamma : B -> A)
      (PA : preorder leA) (PB : preorder leB) (G : galois leA leB alpha gamma) :
  hmonotone leA leB alpha.
Proof.
  intros a a' H. apply G.
  eapply (proj2 PA); [ exact H | apply (galois_extensive leA leB alpha gamma PA PB G) ].
Qed.

Lemma galois_mono_gamma {A B} (leA : A -> A -> Prop) (leB : B -> B -> Prop)
      (alpha : A -> B) (gamma : B -> A)
      (PA : preorder leA) (PB : preorder leB) (G : galois leA leB alpha gamma) :
  hmonotone leB leA gamma.
Proof.
  intros b b' H. apply G.
  eapply (proj2 PB); [ apply (galois_reductive leA leB alpha gamma PA PB G) | exact H ].
Qed.

(** ** The Cartesian abstraction *)

Section CartesianGalois.

  Variable V : Type.

  Definition alphax (P : PAsn V) : CartD V :=
    fun x v => exists a, P a /\ a x = v.

  Definition gammax (d : CartD V) : PAsn V :=
    fun a => forall x, d x (a x).

  (** *** Claim 3 *)
  Theorem claim3 : galois (@Incl V) (@dle V) alphax gammax.
  Proof.
    intros P d; split.
    - (* alpha(P) <= d  ->  P subseteq gamma(d) *)
      intros [Hbot | Hincl] a Ha x.
      + exfalso. destruct Hbot as [x0 Hx0]. apply (Hx0 (a x0)).
        exists a; split; [ exact Ha | reflexivity ].
      + apply Hincl. exists a; split; [ exact Ha | reflexivity ].
    - (* P subseteq gamma(d)  ->  alpha(P) <= d *)
      intros H. right. intros x v [a [Ha Heq]]. subst v. apply H, Ha.
  Qed.

  (** The best Cartesian propagator of a constraint, i.e. the GAC propagator. *)
  Definition dsem (c : Constr V) (d : CartD V) : CartD V :=
    alphax (csem c (gammax d)).

  Lemma alphax_mono : hmonotone (@Incl V) (@dle V) alphax.
  Proof.
    apply (galois_mono_alpha (@Incl V) (@dle V) alphax gammax).
    - split; [ apply Incl_refl | apply Incl_trans ].
    - apply dle_preorder.
    - apply claim3.
  Qed.

  Lemma gammax_mono : hmonotone (@dle V) (@Incl V) gammax.
  Proof.
    apply (galois_mono_gamma (@Incl V) (@dle V) alphax gammax).
    - split; [ apply Incl_refl | apply Incl_trans ].
    - apply dle_preorder.
    - apply claim3.
  Qed.

  (** An explicit description of [dsem]: it keeps the values of [d] that are
      supported by a solution of [c] inside [gamma_x(d)]. *)
  Lemma dsem_charac : forall c d x v,
    dsem c d x v <-> (exists a, gammax d a /\ rel c a /\ a x = v).
  Proof.
    intros c d x v; split.
    - intros [a [[Hg Hr] Heq]]. exists a; split; [ | split ]; assumption.
    - intros [a [Hg [Hr Heq]]]. exists a; split; [ split | ]; assumption.
  Qed.

End CartesianGalois.

Arguments alphax {V} P.
Arguments gammax {V} d.
Arguments dsem {V} c d.
Arguments dsem_charac {V} c d x v.
