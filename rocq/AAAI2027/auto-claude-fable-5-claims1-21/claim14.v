(* ========================================================================= *)
(* Claim 14                                                     *)
(* Best commutation: if S_A is the best abstraction of f w.r.t. (α,γ)    *)
(*     and S_B is the best abstraction of S_A w.r.t. (α',γ'), then S_B is    *)
(*     the best abstraction of f w.r.t. the composed Galois connection.      *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Lia.
From Paper Require Import claim1 claim2 claim3 claim6 claim13.

(* The "best" property: p is the best abstraction of f (α ∘ f ∘ γ ≐ p). *)
Definition bestP {C A : OSet} (G : GaloisConnection C A)
  (f : oc C -> oc C) (p : oc A -> oc A) : Prop :=
  forall a, oeq (galpha G (f (ggamma G a))) (p a).

(* ======================= CLAIM 14 ======================= *)

(* (a) The best property commutes. *)
Theorem claim14_best :
  forall (C A B : OSet)
         (G1 : GaloisConnection C A) (G2 : GaloisConnection A B)
         (f : oc C -> oc C) (SA : oc A -> oc A) (SB : oc B -> oc B),
    bestP G1 f SA ->
    bestP G2 SA SB ->
    bestP (GC_compose G1 G2) f SB.
Proof.
  intros C A B G1 G2 f SA SB Hb1 Hb2 b. simpl.
  eapply oeq_trans; [|apply (Hb2 b)].
  apply (gc_alpha_proper G2). apply Hb1.
Qed.
