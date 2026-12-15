(** * Autoformalization of Interval Bound Propagation over Integers

    Machine-checked companion to the paper
    "Autoformalization of Interval Bound Propagation over Integers".

    Each claim of the paper marked [ROBOT n] is formalized here and
    tagged with a comment [CLAIM n].

    Only the standard classical axioms are used (classical logic and
    functional extensionality). *)

From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
From Stdlib Require Import Classical.
From Stdlib Require Import ClassicalEpsilon.
From Stdlib Require Import FunctionalExtensionality.

(** Classical conditional: used to formalize the paper's notation
    [( b ? X : Y )] for arbitrary (not necessarily decidable) tests. *)
Definition cond {A : Type} (P : Prop) (x y : A) : A :=
  if excluded_middle_informative P then x else y.

Lemma cond_true {A} (P : Prop) (x y : A) : P -> cond P x y = x.
Proof. intros H. unfold cond. destruct (excluded_middle_informative P); tauto. Qed.

Lemma cond_false {A} (P : Prop) (x y : A) : ~ P -> cond P x y = y.
Proof. intros H. unfold cond. destruct (excluded_middle_informative P); tauto. Qed.

Ltac dcond := unfold cond in *;
  repeat match goal with
  | |- context [excluded_middle_informative ?P] =>
      destruct (excluded_middle_informative P)
  | H : context [excluded_middle_informative ?P] |- _ =>
      destruct (excluded_middle_informative P)
  end.

Open Scope Z_scope.

(** ** Part 0: classical preliminaries *)

(** Every non-empty, lower-bounded set of integers has a least element. *)
Lemma Zmin_exists (S : Z -> Prop) (b : Z) :
  (forall z, S z -> b <= z) -> (exists z, S z) ->
  exists m, S m /\ forall z, S z -> m <= z.
Proof.
  intros Hb [z0 Hz0]. revert Hz0.
  induction z0 as [z0 IH] using (well_founded_induction (Z.lt_wf b)).
  intros Hz0.
  destruct (classic (exists z, S z /\ z < z0)) as [[z [Hz Hlt]]|Hno].
  - apply (IH z); [ split; [ apply Hb; auto | exact Hlt ] | exact Hz ].
  - exists z0. split; auto. intros z Hz.
    destruct (Z_le_gt_dec z0 z) as [|Hgt]; auto.
    exfalso. apply Hno. exists z. split; auto. lia.
Qed.

(** Dually, every non-empty, upper-bounded set of integers has a greatest
    element. *)
Lemma Zmax_exists (S : Z -> Prop) (b : Z) :
  (forall z, S z -> z <= b) -> (exists z, S z) ->
  exists m, S m /\ forall z, S z -> z <= m.
Proof.
  intros Hb Hne.
  destruct (Zmin_exists (fun z => S (-z)) (-b)) as [m [Hm Hle]].
  - intros z Hz. specialize (Hb _ Hz). lia.
  - destruct Hne as [z Hz]. exists (-z). now rewrite Z.opp_involutive.
  - exists (-m). split; auto.
    intros z Hz. specialize (Hle (-z)). rewrite Z.opp_involutive in Hle.
    specialize (Hle Hz). lia.
Qed.

(** ** Part 1: the extended integers Z^infinity *)

Inductive zinf : Set := NInf | Fin (z : Z) | PInf.

Definition zle (x y : zinf) : Prop :=
  match x, y with
  | NInf, _ => True
  | _, PInf => True
  | Fin a, Fin b => a <= b
  | _, _ => False
  end.

Definition zlt (x y : zinf) : Prop := zle x y /\ x <> y.

Notation "x <=i y" := (zle x y) (at level 70).
Notation "x <i y" := (zlt x y) (at level 70).

Lemma zle_refl x : x <=i x.
Proof. destruct x; simpl; auto; lia. Qed.

Lemma zle_trans x y z : x <=i y -> y <=i z -> x <=i z.
Proof. destruct x, y, z; simpl; try tauto; lia. Qed.

Lemma zle_antisym x y : x <=i y -> y <=i x -> x = y.
Proof. destruct x, y; simpl; try tauto. intros. f_equal. lia. Qed.

Lemma zle_total x y : x <=i y \/ y <=i x.
Proof. destruct x, y; simpl; try tauto; lia. Qed.

Lemma zle_dec x y : {x <=i y} + {~ x <=i y}.
Proof.
  destruct x, y; simpl; try (left; exact I); try (right; tauto).
  apply Z_le_dec.
Defined.

Lemma zeq_dec (x y : zinf) : {x = y} + {x <> y}.
Proof. decide equality. apply Z.eq_dec. Defined.

Definition zleb (x y : zinf) : bool :=
  match x, y with
  | NInf, _ => true
  | _, PInf => true
  | Fin a, Fin b => Z.leb a b
  | _, _ => false
  end.

Definition zltb (x y : zinf) : bool := negb (zleb y x).

Lemma zleb_true x y : zleb x y = true <-> x <=i y.
Proof.
  destruct x as [|a|], y as [|b|]; simpl; try apply Z.leb_le;
    (split; [intros H | intros H]); try exact I; try reflexivity;
    try discriminate; try contradiction.
Qed.

Lemma zleb_false x y : zleb x y = false <-> ~ x <=i y.
Proof.
  split.
  - intros H Hle. apply zleb_true in Hle. congruence.
  - intros H. destruct (zleb x y) eqn:E; auto.
    exfalso. apply H, zleb_true, E.
Qed.

Lemma znot_le x y : ~ x <=i y -> y <=i x.
Proof. destruct (zle_total x y); tauto. Qed.

Lemma zltb_true x y : zltb x y = true <-> ~ y <=i x.
Proof.
  unfold zltb. rewrite negb_true_iff. apply zleb_false.
Qed.

Lemma zltb_false x y : zltb x y = false <-> y <=i x.
Proof.
  unfold zltb. rewrite negb_false_iff. apply zleb_true.
Qed.

(** Minimum and maximum on Z^infinity. *)
Definition zmin (x y : zinf) : zinf := if zleb x y then x else y.
Definition zmax (x y : zinf) : zinf := if zleb x y then y else x.

Lemma zmin_le_l x y : zmin x y <=i x.
Proof.
  unfold zmin. destruct (zleb x y) eqn:E.
  - apply zle_refl.
  - apply znot_le. now rewrite <- zleb_false.
Qed.

Lemma zmin_le_r x y : zmin x y <=i y.
Proof.
  unfold zmin. destruct (zleb x y) eqn:E.
  - now apply zleb_true.
  - apply zle_refl.
Qed.

Lemma zmin_glb x y z : z <=i x -> z <=i y -> z <=i zmin x y.
Proof. unfold zmin. destruct (zleb x y); auto. Qed.

Lemma zmax_ge_l x y : x <=i zmax x y.
Proof.
  unfold zmax. destruct (zleb x y) eqn:E.
  - now apply zleb_true.
  - apply zle_refl.
Qed.

Lemma zmax_ge_r x y : y <=i zmax x y.
Proof.
  unfold zmax. destruct (zleb x y) eqn:E.
  - apply zle_refl.
  - apply znot_le. now rewrite <- zleb_false.
Qed.

Lemma zmax_lub x y z : x <=i z -> y <=i z -> zmax x y <=i z.
Proof. unfold zmax. destruct (zleb x y); auto. Qed.

Lemma zmin_case x y : zmin x y = x \/ zmin x y = y.
Proof. unfold zmin. destruct (zleb x y); auto. Qed.

Lemma zmax_case x y : zmax x y = x \/ zmax x y = y.
Proof. unfold zmax. destruct (zleb x y); auto. Qed.

Lemma zmax_l x y : y <=i x -> zmax x y = x.
Proof.
  intros H. apply zle_antisym;
    [apply zmax_lub; [apply zle_refl | exact H] | apply zmax_ge_l].
Qed.

Lemma zmax_r x y : x <=i y -> zmax x y = y.
Proof.
  intros H. apply zle_antisym;
    [apply zmax_lub; [exact H | apply zle_refl] | apply zmax_ge_r].
Qed.

(** *** Arithmetic over Z^infinity (Figure 1-I) *)

Definition zneg (x : zinf) : zinf :=
  match x with NInf => PInf | Fin a => Fin (-a) | PInf => NInf end.

Definition zadd (x y : zinf) : zinf :=
  match x with
  | Fin a => match y with Fin b => Fin (a + b) | _ => y end
  | _ => x
  end.

Definition zsub (x y : zinf) : zinf :=
  match x with
  | Fin a => match y with Fin b => Fin (a - b) | _ => zneg y end
  | _ => x
  end.

Definition iszero (x : zinf) : bool :=
  match x with Fin 0 => true | _ => false end.

(** [sgne x y] tests whether [x] and [y] have identical signs. *)
Definition sgne (x y : zinf) : bool := Bool.eqb (zltb x (Fin 0)) (zltb y (Fin 0)).

Definition zmul (x y : zinf) : zinf :=
  match x, y with
  | Fin a, Fin b => Fin (a * b)
  | _, _ => if iszero x || iszero y then Fin 0
            else if sgne x y then PInf else NInf
  end.

Definition zfdiv (x y : zinf) : zinf :=
  match y with
  | PInf => if zltb x (Fin 0) then Fin (-1) else Fin 0
  | NInf => if zltb (Fin 0) x then Fin (-1) else Fin 0
  | Fin b => match x with
             | Fin a => Fin (a / b)
             | _ => if 0 <? b then x else zneg x
             end
  end.

Definition zcdiv (x y : zinf) : zinf := zneg (zfdiv (zneg x) y).

(** Basic algebraic facts. *)

Lemma zneg_involutive x : zneg (zneg x) = x.
Proof. destruct x; simpl; auto. f_equal; lia. Qed.

Lemma zneg_le x y : x <=i y <-> zneg y <=i zneg x.
Proof. destruct x, y; simpl; try tauto; lia. Qed.

Lemma zneg_zmin x y : zneg (zmin x y) = zmax (zneg x) (zneg y).
Proof.
  apply zle_antisym.
  - destruct (zmin_case x y) as [E|E]; rewrite E;
      [apply zmax_ge_l | apply zmax_ge_r].
  - apply zmax_lub.
    + apply (proj1 (zneg_le (zmin x y) x)). apply zmin_le_l.
    + apply (proj1 (zneg_le (zmin x y) y)). apply zmin_le_r.
Qed.

Lemma zneg_zmax x y : zneg (zmax x y) = zmin (zneg x) (zneg y).
Proof.
  rewrite <- (zneg_involutive (zmin _ _)), zneg_zmin,
          !zneg_involutive. reflexivity.
Qed.

(** *** Computation rules for the multiplication over Z^infinity *)

Lemma iszero_false (v : Z) : v <> 0 -> iszero (Fin v) = false.
Proof. destruct v; simpl; congruence. Qed.

Lemma zmul_fin (p s : Z) : zmul (Fin p) (Fin s) = Fin (p * s).
Proof. reflexivity. Qed.

Lemma zmul_zero_l (y : zinf) : zmul (Fin 0) y = Fin 0.
Proof. destruct y as [|s|]; simpl; auto. Qed.

Lemma zmul_zero_r (x : zinf) : zmul x (Fin 0) = Fin 0.
Proof.
  destruct x as [|p|]; simpl; auto; f_equal; lia.
Qed.

Lemma zmul_NInf_pos (s : Z) : 0 < s -> zmul NInf (Fin s) = NInf.
Proof.
  intros H. unfold zmul. rewrite iszero_false by lia. simpl.
  unfold sgne, zltb; simpl. rewrite (proj2 (Z.leb_le 0 s)) by lia. reflexivity.
Qed.

Lemma zmul_NInf_neg (s : Z) : s < 0 -> zmul NInf (Fin s) = PInf.
Proof.
  intros H. unfold zmul. rewrite iszero_false by lia. simpl.
  unfold sgne, zltb; simpl.
  replace (0 <=? s) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma zmul_PInf_pos (s : Z) : 0 < s -> zmul PInf (Fin s) = PInf.
Proof.
  intros H. unfold zmul. rewrite iszero_false by lia. simpl.
  unfold sgne, zltb; simpl. rewrite (proj2 (Z.leb_le 0 s)) by lia. reflexivity.
Qed.

Lemma zmul_PInf_neg (s : Z) : s < 0 -> zmul PInf (Fin s) = NInf.
Proof.
  intros H. unfold zmul. rewrite iszero_false by lia. simpl.
  unfold sgne, zltb; simpl.
  replace (0 <=? s) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma zmul_pos_NInf (p : Z) : 0 < p -> zmul (Fin p) NInf = NInf.
Proof.
  intros H. unfold zmul. rewrite iszero_false by lia. simpl.
  unfold sgne, zltb; simpl. rewrite (proj2 (Z.leb_le 0 p)) by lia. reflexivity.
Qed.

Lemma zmul_neg_NInf (p : Z) : p < 0 -> zmul (Fin p) NInf = PInf.
Proof.
  intros H. unfold zmul. rewrite iszero_false by lia. simpl.
  unfold sgne, zltb; simpl.
  replace (0 <=? p) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma zmul_pos_PInf (p : Z) : 0 < p -> zmul (Fin p) PInf = PInf.
Proof.
  intros H. unfold zmul. rewrite iszero_false by lia. simpl.
  unfold sgne, zltb; simpl. rewrite (proj2 (Z.leb_le 0 p)) by lia. reflexivity.
Qed.

Lemma zmul_neg_PInf (p : Z) : p < 0 -> zmul (Fin p) PInf = NInf.
Proof.
  intros H. unfold zmul. rewrite iszero_false by lia. simpl.
  unfold sgne, zltb; simpl.
  replace (0 <=? p) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma zmul_NInf_NInf : zmul NInf NInf = PInf.
Proof. reflexivity. Qed.

Lemma zmul_NInf_PInf : zmul NInf PInf = NInf.
Proof. reflexivity. Qed.

Lemma zmul_PInf_NInf : zmul PInf NInf = NInf.
Proof. reflexivity. Qed.

Lemma zmul_PInf_PInf : zmul PInf PInf = PInf.
Proof. reflexivity. Qed.

Lemma zmul_comm (x y : zinf) : zmul x y = zmul y x.
Proof.
  destruct x as [|p|]; destruct y as [|s|]; try reflexivity.
  - destruct (Z.eq_dec s 0) as [->|Hs].
    + now rewrite zmul_zero_r.
    + destruct (Z_lt_dec s 0).
      * now rewrite zmul_NInf_neg, zmul_neg_NInf by lia.
      * rewrite zmul_NInf_pos, zmul_pos_NInf by lia. reflexivity.
  - destruct (Z.eq_dec p 0) as [->|Hp].
    + now rewrite zmul_zero_l.
    + destruct (Z_lt_dec p 0).
      * now rewrite zmul_neg_NInf, zmul_NInf_neg by lia.
      * rewrite zmul_pos_NInf, zmul_NInf_pos by lia. reflexivity.
  - simpl. f_equal; lia.
  - destruct (Z.eq_dec p 0) as [->|Hp].
    + now rewrite zmul_zero_l.
    + destruct (Z_lt_dec p 0).
      * now rewrite zmul_neg_PInf, zmul_PInf_neg by lia.
      * rewrite zmul_pos_PInf, zmul_PInf_pos by lia. reflexivity.
  - destruct (Z.eq_dec s 0) as [->|Hs].
    + now rewrite zmul_zero_r.
    + destruct (Z_lt_dec s 0).
      * now rewrite zmul_PInf_neg, zmul_neg_PInf by lia.
      * rewrite zmul_PInf_pos, zmul_pos_PInf by lia. reflexivity.
Qed.

(** ** Part 2: posets, complete lattices and Galois connections

    Following standard practice, quotients by an equivalence (such as the
    collapsing of all empty intervals into a single bottom element) are
    modelled by working with a preorder whose induced equivalence
    [peq x y := ple x y /\ ple y x] *is* the quotienting equivalence.
    Antisymmetry then holds by construction on the quotient. *)

Record Poset := {
  pcarrier : Type;
  ple : pcarrier -> pcarrier -> Prop;
  ple_refl : forall x, ple x x;
  ple_trans : forall x y z, ple x y -> ple y z -> ple x z
}.

Coercion pcarrier : Poset >-> Sortclass.

Arguments ple {p} _ _.
Arguments ple_refl {p} _.
Arguments ple_trans {p} [x y z] _ _.

Definition peq {P : Poset} (x y : P) : Prop := ple x y /\ ple y x.

Lemma peq_refl {P : Poset} (x : P) : peq x x.
Proof. split; apply ple_refl. Qed.

Lemma peq_sym {P : Poset} (x y : P) : peq x y -> peq y x.
Proof. unfold peq; tauto. Qed.

Lemma peq_trans {P : Poset} (x y z : P) : peq x y -> peq y z -> peq x z.
Proof.
  unfold peq; intros [??] [??]; split; eapply ple_trans; eauto.
Qed.

(** *** Upper and lower bounds, completeness *)

Definition is_ub {P : Poset} (S : P -> Prop) (m : P) := forall x, S x -> ple x m.
Definition is_lb {P : Poset} (S : P -> Prop) (m : P) := forall x, S x -> ple m x.
Definition is_lub {P : Poset} (S : P -> Prop) (m : P) :=
  is_ub S m /\ forall u, is_ub S u -> ple m u.
Definition is_glb {P : Poset} (S : P -> Prop) (m : P) :=
  is_lb S m /\ forall u, is_lb S u -> ple u m.

Lemma is_lub_unique {P : Poset} (S : P -> Prop) m m' :
  is_lub S m -> is_lub S m' -> peq m m'.
Proof. intros [??] [??]; split; auto. Qed.

Lemma is_glb_unique {P : Poset} (S : P -> Prop) m m' :
  is_glb S m -> is_glb S m' -> peq m m'.
Proof. intros [??] [??]; split; auto. Qed.

(** A poset is a complete lattice when every subset has a greatest lower
    bound and a least upper bound. *)
Definition complete_lattice (P : Poset) : Prop :=
  (forall S : P -> Prop, exists m, is_glb S m) /\
  (forall S : P -> Prop, exists m, is_lub S m).

(** The classical fact that arbitrary meets suffice. *)
Lemma glb_implies_lub (P : Poset) :
  (forall S : P -> Prop, exists m, is_glb S m) -> complete_lattice P.
Proof.
  intros Hglb. split; [exact Hglb|].
  intros S. destruct (Hglb (fun u => is_ub S u)) as [m [Hlb Hgt]].
  exists m. split.
  - intros x Hx. apply Hgt. intros u Hu. apply Hu, Hx.
  - intros u Hu. apply Hlb, Hu.
Qed.

(** *** Monotone functions, closure operators *)

Definition monotone {P : Poset} (f : P -> P) := forall x y, ple x y -> ple (f x) (f y).
Definition reductive {P : Poset} (f : P -> P) := forall x, ple (f x) x.
Definition idempotent {P : Poset} (f : P -> P) := forall x, peq (f (f x)) (f x).
Definition closure {P : Poset} (f : P -> P) :=
  monotone f /\ reductive f /\ idempotent f.

(** Pointwise order on propagators: [pple p q] means [p] is stronger. *)
Definition pple {P : Poset} (p q : P -> P) := forall a, ple (p a) (q a).

(** *** Galois connections *)

Record Galois (C A : Poset) := {
  gal_a : C -> A;
  gal_g : A -> C;
  gal_adj : forall (c : C) (a : A), ple (gal_a c) a <-> ple c (gal_g a)
}.

Arguments gal_a {C A} _ _.
Arguments gal_g {C A} _ _.
Arguments gal_adj {C A} _ _ _.

Section GaloisFacts.
  Context {C A : Poset} (G : Galois C A).
  Let al := gal_a G.
  Let ga := gal_g G.

  Lemma gal_unit (c : C) : ple c (ga (al c)).
  Proof. apply (gal_adj G). apply ple_refl. Qed.

  Lemma gal_counit (a : A) : ple (al (ga a)) a.
  Proof. apply (gal_adj G). apply ple_refl. Qed.

  Lemma gal_a_monotone (c c' : C) : ple c c' -> ple (al c) (al c').
  Proof.
    intros H. apply (gal_adj G). eapply ple_trans; [exact H | apply gal_unit].
  Qed.

  Lemma gal_g_monotone (a a' : A) : ple a a' -> ple (ga a) (ga a').
  Proof.
    intros H. apply (gal_adj G). eapply ple_trans; [apply gal_counit | exact H].
  Qed.

  (** [CLAIM 4] Proposition 1: for any Galois connection, the abstraction of
      a closure operator is a closure operator. *)
  Theorem galois_closure (f : C -> C) : closure f -> closure (fun a => al (f (ga a))).
  Proof.
    intros [Hmono [Hred Hidem]]. split; [|split].
    - intros a a' Hle. apply gal_a_monotone, Hmono, gal_g_monotone, Hle.
    - intros a. eapply ple_trans; [| apply gal_counit].
      apply gal_a_monotone, Hred.
    - intros a. split.
      + eapply ple_trans; [| apply gal_counit].
        apply gal_a_monotone, Hred.
      + (* al (f (ga a)) <= al (f (ga (al (f (ga a))))) *)
        apply gal_a_monotone.
        eapply ple_trans; [ apply (proj2 (Hidem (ga a))) |].
        apply Hmono. apply gal_unit.
  Qed.
End GaloisFacts.

(** *** Soundness, alpha-completeness, bestness *)

Definition sound {C A : Poset} (G : Galois C A) (g : C -> C) (p : A -> A) :=
  pple (fun a => gal_a G (g (gal_g G a))) p.

Definition acomplete {C A : Poset} (G : Galois C A) (g : C -> C) (p : A -> A) :=
  pple p (fun a => gal_a G (g (gal_g G a))).

Definition best {C A : Poset} (G : Galois C A) (g : C -> C) (p : A -> A) :=
  forall a, peq (p a) (gal_a G (g (gal_g G a))).

Lemma best_iff {C A : Poset} (G : Galois C A) g p :
  best G g p <-> (sound G g p /\ acomplete G g p).
Proof.
  unfold best, sound, acomplete, pple, peq. split.
  - intros H. split; intros a; apply H.
  - intros [H1 H2] a. split; [apply H2 | apply H1].
Qed.

(** [CLAIM 5] Soundness is preserved by functional composition. *)
Theorem sound_compose {C A : Poset} (G : Galois C A) (g1 g2 : C -> C) (p1 p2 : A -> A) :
  monotone g1 -> monotone p1 ->
  sound G g1 p1 -> sound G g2 p2 ->
  sound G (fun c => g1 (g2 c)) (fun a => p1 (p2 a)).
Proof.
  intros Hg1 Hp1 H1 H2 a. simpl.
  eapply ple_trans with (y := gal_a G (g1 (gal_g G (gal_a G (g2 (gal_g G a)))))).
  - apply gal_a_monotone, Hg1, gal_unit.
  - eapply ple_trans with (y := p1 (gal_a G (g2 (gal_g G a)))).
    + apply (H1 (gal_a G (g2 (gal_g G a)))).
    + apply Hp1, H2.
Qed.

(** [CLAIM 16] Theorem 3: the join of two propagators is alpha-complete iff
    both of them are. *)
Theorem join_preserves_acomplete {C A : Poset} (G : Galois C A) (g : C -> C)
        (jn : A -> A -> A)
        (Hjn : forall x y, is_lub (fun z => z = x \/ z = y) (jn x y))
        (p1 p2 : A -> A) :
  acomplete G g (fun a => jn (p1 a) (p2 a)) <-> (acomplete G g p1 /\ acomplete G g p2).
Proof.
  unfold acomplete, pple. split.
  - intros H. split; intros a; eapply ple_trans; [| apply (H a) | | apply (H a)].
    + apply (proj1 (Hjn (p1 a) (p2 a))). now left.
    + apply (proj1 (Hjn (p1 a) (p2 a))). now right.
  - intros [H1 H2] a. apply (proj2 (Hjn (p1 a) (p2 a))).
    unfold is_ub. intros z Hz. destruct Hz as [E|E]; rewrite E; auto.
Qed.

(** *** Chaotic iteration: the result does not depend on the execution order *)

(** An execution order is a list of propagators; [comp l] runs them in sequence. *)
Fixpoint comp {P : Poset} (l : list (P -> P)) (a : P) : P :=
  match l with
  | [] => a
  | f :: l' => f (comp l' a)
  end.

Section Chaotic.
  Context {P : Poset}.

  Lemma comp_monotone (l : list (P -> P)) :
    (forall f, In f l -> monotone f) -> monotone (comp l).
  Proof.
    induction l as [|f l IH]; simpl; intros Hm x y Hxy; auto.
    apply Hm; [now left|]. apply IH; [intros g Hg; apply Hm; now right | exact Hxy].
  Qed.

  Lemma comp_reductive (l : list (P -> P)) :
    (forall f, In f l -> reductive f) -> reductive (comp l).
  Proof.
    induction l as [|f l IH]; simpl; intros Hr x; [apply ple_refl|].
    eapply ple_trans; [apply Hr; now left|].
    apply IH. intros g Hg. apply Hr; now right.
  Qed.

  (** A common post-fixpoint of all propagators is a post-fixpoint of their
      composition. *)
  Lemma comp_post (l : list (P -> P)) (a : P) :
    (forall f, In f l -> monotone f) ->
    (forall f, In f l -> ple a (f a)) ->
    ple a (comp l a).
  Proof.
    induction l as [|f l IH]; simpl; intros Hm Hp; [apply ple_refl|].
    eapply ple_trans; [apply Hp; now left|].
    apply Hm; [now left|]. apply IH; intros g Hg; [apply Hm|apply Hp]; now right.
  Qed.

  (** Conversely the composition is below each individual propagator. *)
  Lemma comp_elim (l : list (P -> P)) (f : P -> P) (a : P) :
    In f l ->
    (forall g, In g l -> monotone g) ->
    (forall g, In g l -> reductive g) ->
    ple (comp l a) (f a).
  Proof.
    induction l as [|g l IH]; simpl; [tauto|]. intros [Heq|Hin] Hm Hr.
    - subst g. apply Hm; [now left|]. apply comp_reductive.
      intros h Hh. apply Hr; now right.
    - eapply ple_trans; [apply Hr; now left|].
      apply IH; [exact Hin | intros h Hh; apply Hm; now right
                           | intros h Hh; apply Hr; now right].
  Qed.

  (** The declarative set of common post-fixpoints below [d]. *)
  Definition gcfp_set (ps : list (P -> P)) (d : P) : P -> Prop :=
    fun a => ple a d /\ forall f, In f ps -> ple a (f a).

  (** The set of post-fixpoints of one particular execution order. *)
  Definition iter_set (l : list (P -> P)) (d : P) : P -> Prop :=
    fun a => ple a d /\ ple a (comp l a).

  (** Fairness: every propagator of [ps] is executed, and only those. *)
  Definition fair (ps l : list (P -> P)) := forall f, In f l <-> In f ps.

  Lemma iter_set_eq (ps l : list (P -> P)) (d : P) :
    (forall f, In f ps -> monotone f) ->
    (forall f, In f ps -> reductive f) ->
    fair ps l ->
    forall a, gcfp_set ps d a <-> iter_set l d a.
  Proof.
    intros Hm Hr Hfair a.
    assert (Hml : forall f, In f l -> monotone f) by (intros f Hf; apply Hm, Hfair, Hf).
    assert (Hrl : forall f, In f l -> reductive f) by (intros f Hf; apply Hr, Hfair, Hf).
    unfold gcfp_set, iter_set. split.
    - intros [Hd Hpost]. split; auto. apply comp_post; auto.
      intros f Hf. apply Hpost, Hfair, Hf.
    - intros [Hd Hpost]. split; auto. intros f Hf.
      eapply ple_trans; [exact Hpost|]. apply comp_elim; auto. now apply Hfair.
  Qed.

  (** Knaster--Tarski: the least upper bound of the post-fixpoints below [d]
      is the greatest fixpoint of [comp l] below [d]. *)
  Lemma lub_is_gfp (l : list (P -> P)) (d m : P) :
    (forall f, In f l -> monotone f) ->
    (forall f, In f l -> reductive f) ->
    is_lub (iter_set l d) m ->
    ple m d /\ peq (comp l m) m /\
    (forall a, ple a d -> peq (comp l a) a -> ple a m).
  Proof.
    intros Hm Hr [Hub Hlst].
    assert (Hmd : ple m d).
    { apply Hlst. intros x [Hx _]; exact Hx. }
    split; [exact Hmd|]. split.
    - split.
      + apply comp_reductive; auto.
      + apply Hlst. intros x Hx. destruct Hx as [Hxd Hxp].
        eapply ple_trans; [exact Hxp|].
        apply comp_monotone; auto. apply Hub. split; auto.
    - intros a Had [_ Hfa]. apply Hub. split; auto.
  Qed.

  (** [CLAIM 6] Whatever the (fair) execution order, propagation computes the
      same result, namely the greatest common fixpoint below [d]. *)
  Theorem fair_order_independent (ps l1 l2 : list (P -> P)) (d m1 m2 : P) :
    (forall f, In f ps -> monotone f) ->
    (forall f, In f ps -> reductive f) ->
    fair ps l1 -> fair ps l2 ->
    is_lub (iter_set l1 d) m1 -> is_lub (iter_set l2 d) m2 ->
    peq m1 m2 /\ is_lub (gcfp_set ps d) m1.
  Proof.
    intros Hm Hr F1 F2 H1 H2.
    assert (E1 : forall a, gcfp_set ps d a <-> iter_set l1 d a)
      by (apply iter_set_eq; auto).
    assert (E2 : forall a, gcfp_set ps d a <-> iter_set l2 d a)
      by (apply iter_set_eq; auto).
    assert (G1 : is_lub (gcfp_set ps d) m1).
    { destruct H1 as [Hub Hlst]. split.
      - intros x Hx. apply Hub, E1, Hx.
      - intros u Hu. apply Hlst. intros x Hx. apply Hu, E1, Hx. }
    assert (G2 : is_lub (gcfp_set ps d) m2).
    { destruct H2 as [Hub Hlst]. split.
      - intros x Hx. apply Hub, E2, Hx.
      - intros u Hu. apply Hlst. intros x Hx. apply Hu, E2, Hx. }
    split; [eapply is_lub_unique; eauto | exact G1].
  Qed.
End Chaotic.

(** ** Part 3: constraints, the concrete domain and concrete propagators *)

(** Integer division operators.  [Z.div] is the floor division of the Rocq
    standard library; the three other roundings are derived from it. *)
Definition dfloor (a b : Z) : Z := a / b.
Definition dceil (a b : Z) : Z := - ((- a) / b).
(** Truncated division rounds towards zero, i.e. floor when the real quotient
    [a/b] is non-negative and ceiling otherwise. *)
Definition dtrunc (a b : Z) : Z :=
  if ((0 <=? a) && (0 <? b) || (a <=? 0) && (b <? 0))%bool then dfloor a b else dceil a b.
(** Euclidean division: floor for a positive denominator, ceiling otherwise. *)
Definition deucl (a b : Z) : Z := if 0 <? b then dfloor a b else dceil a b.

Section Domains.
Context {V : Type} (Veq_dec : forall a b : V, {a = b} + {a <> b}).

Definition Asn := V -> Z.

Inductive op := OAdd | OSub | OMul | OFdiv | OCdiv | OTdiv | OEdiv | OFdivP.

(** A constraint [x = y op z] with [x], [y], [z] pairwise distinct. *)
Record constr := mkC { cx : V; cy : V; cz : V; cop : op }.

Definition wf_constr (c : constr) : Prop :=
  cx c <> cy c /\ cx c <> cz c /\ cy c <> cz c.

Definition rel (c : constr) (a : Asn) : Prop :=
  let x := a (cx c) in let y := a (cy c) in let z := a (cz c) in
  match cop c with
  | OAdd => x = y + z
  | OSub => x = y - z
  | OMul => x = y * z
  | OFdiv => z <> 0 /\ x = dfloor y z
  | OCdiv => z <> 0 /\ x = dceil y z
  | OTdiv => z <> 0 /\ x = dtrunc y z
  | OEdiv => z <> 0 /\ x = deucl y z
  | OFdivP => z > 0 /\ x = dfloor y z
  end.

(** The concrete domain [P(Asn)] ordered by inclusion. *)
Definition Conc : Poset.
Proof.
  refine {| pcarrier := Asn -> Prop; ple := fun P Q => forall a, P a -> Q a |};
    auto.
Defined.

(** Concrete propagator of a constraint. *)
Definition csem (c : constr) : Conc -> Conc := fun P a => P a /\ rel c a.

Lemma comp_csem_char (cs : list constr) (P : Conc) (a : Asn) :
  comp (map csem cs) P a <-> (P a /\ forall c, In c cs -> rel c a).
Proof.
  induction cs as [|c cs IH]; simpl.
  - intuition.
  - unfold csem at 1. split.
    + intros [Hc Hr]. apply IH in Hc. destruct Hc as [HP Hall].
      split; auto. intros c' [->|Hin]; auto.
    + intros [HP Hall]. split.
      * apply IH. split; auto.
      * apply Hall; now left.
Qed.

(** [CLAIM 1] The composition of the concrete propagators of a set of
    constraints is a (lower) closure operator. *)
Theorem concrete_composition_closure (cs : list constr) :
  closure (comp (map csem cs)).
Proof.
  split; [|split].
  - intros P Q Hpq a Ha. apply comp_csem_char.
    apply comp_csem_char in Ha. destruct Ha as [HP Hall]. split; auto.
  - intros P a Ha. apply comp_csem_char in Ha. tauto.
  - intros P. split; simpl; intros a Ha.
    + apply comp_csem_char in Ha. apply Ha.
    + apply comp_csem_char. split; [exact Ha|].
      apply comp_csem_char in Ha. apply Ha.
Qed.

(** Each concrete propagator is in particular a closure operator. *)
Lemma csem_closure (c : constr) : closure (csem c).
Proof.
  assert (E : forall P a, csem c P a <-> comp (map csem [c]) P a).
  { intros P a. simpl. unfold csem. tauto. }
  destruct (concrete_composition_closure [c]) as [Hm [Hr Hi]].
  split; [|split].
  - intros P Q Hpq a Ha. apply E. apply (Hm P Q Hpq). now apply E.
  - intros P a Ha. apply (Hr P a). now apply E.
  - intros P. split; simpl; intros a Ha.
    + apply E. apply (proj1 (Hi P) a). apply E. apply E in Ha.
      simpl in *. unfold csem in *. tauto.
    + apply E in Ha. apply E. apply (proj2 (Hi P) a) in Ha.
      simpl in *. unfold csem in *. tauto.
Qed.

(** ** Part 4: the Cartesian abstraction D *)

Definition dom := V -> Z -> Prop.

Definition isbotx (d : dom) : Prop := exists x, forall v, ~ d x v.

Definition dlex (d d' : dom) : Prop :=
  isbotx d \/ forall x v, d x v -> d' x v.

Lemma dlex_refl d : dlex d d.
Proof. right; auto. Qed.

Lemma dlex_trans d d' d'' : dlex d d' -> dlex d' d'' -> dlex d d''.
Proof.
  intros [H|H] H2; [now left|].
  destruct H2 as [[x Hx]|H2].
  - left. exists x. intros v Hv. apply (Hx v), H, Hv.
  - right. auto.
Qed.

Definition Cart : Poset :=
  {| pcarrier := dom; ple := dlex; ple_refl := dlex_refl; ple_trans := dlex_trans |}.

(** [CLAIM 2] D is a complete lattice. *)
Theorem Cart_complete : complete_lattice Cart.
Proof.
  apply glb_implies_lub. intros S.
  exists (fun x v => forall d, S d -> d x v). split.
  - intros d Hd. right. simpl. intros x v Hv. apply Hv, Hd.
  - intros u Hu. destruct (classic (isbotx u)) as [Hb|Hb]; [now left|].
    right. simpl. intros x v Hv d Hd.
    destruct (Hu d Hd) as [Hc|Hc]; [contradiction|]. apply Hc, Hv.
Qed.

Definition alphax (P : Conc) : Cart := fun x v => exists a : Asn, P a /\ a x = v.
Definition gammax (d : Cart) : Conc := fun a => forall x, d x (a x).

(** [CLAIM 3] <alphax, gammax> is a Galois connection. *)
Theorem Galois_x_adj (P : Conc) (d : Cart) :
  ple (alphax P) d <-> ple P (gammax d).
Proof.
  split.
  - intros [[x Hx]|H].
    + intros a Ha. exfalso. apply (Hx (a x)). exists a. auto.
    + intros a Ha x. apply H. exists a; auto.
  - intros H. right. simpl. intros x v [a [Ha Hax]]. subst v. apply H, Ha.
Qed.

Definition GalX : Galois Conc Cart :=
  {| gal_a := alphax; gal_g := gammax; gal_adj := Galois_x_adj |}.

(** The GAC propagator induced by the Galois connection. *)
Definition xsem (c : constr) : Cart -> Cart := fun d => alphax (csem c (gammax d)).

(** Being an abstraction of a closure operator, it is a closure operator
    (instance of Proposition 1). *)
Lemma xsem_closure (c : constr) : closure (xsem c).
Proof. apply (galois_closure GalX), csem_closure. Qed.

(** ** Part 5: the interval abstraction *)

Definition Itv := (zinf * zinf)%type.

Definition igam (i : Itv) (v : Z) : Prop := zle (fst i) (Fin v) /\ zle (Fin v) (snd i).

Definition isbot (i : Itv) : Prop :=
  ~ zle (fst i) (snd i) \/ fst i = PInf \/ snd i = NInf.

Definition ibot : Itv := (PInf, NInf).
Definition itop : Itv := (NInf, PInf).

Lemma isbot_ibot : isbot ibot.
Proof. right; now left. Qed.

(** An interval is bottom exactly when its concretization is empty. *)
Lemma isbot_iff (i : Itv) : isbot i <-> ~ (exists v, igam i v).
Proof.
  destruct i as [a b]. unfold isbot, igam; simpl. split.
  - intros H [v [Hv1 Hv2]]. destruct H as [H|[H|H]].
    + apply H. eapply zle_trans; eauto.
    + subst a. destruct Hv1.
    + subst b. destruct Hv2.
  - intros H. destruct (classic (zle a b)) as [Hab|Hab]; [|now left].
    right. destruct a as [|a|]; destruct b as [|b|]; simpl in *;
      try (left; reflexivity); try (right; reflexivity);
      exfalso; apply H.
    + exists b. split; [exact I | lia].
    + exists 0. split; exact I.
    + exists a. split; lia.
    + exists a. split; [lia | exact I].
Qed.

Lemma notbot_inv (i : Itv) :
  ~ isbot i -> zle (fst i) (snd i) /\ fst i <> PInf /\ snd i <> NInf.
Proof.
  intros H. unfold isbot in H. split; [|split].
  - apply NNPP. intro. apply H. now left.
  - intro. apply H. right; now left.
  - intro. apply H. right; now right.
Qed.

Lemma notbot_nonempty (i : Itv) : ~ isbot i -> exists v, igam i v.
Proof.
  intros H. apply NNPP. intro Hn. apply H, isbot_iff, Hn.
Qed.

Lemma igam_notbot (i : Itv) (v : Z) : igam i v -> ~ isbot i.
Proof. intros Hv Hb. apply (proj1 (isbot_iff i) Hb). now exists v. Qed.

Lemma isbot_mono (i j : Itv) :
  (forall v, igam i v -> igam j v) -> isbot j -> isbot i.
Proof.
  intros Hsub Hj. apply isbot_iff. intros [v Hv].
  apply (proj1 (isbot_iff j) Hj). exists v. now apply Hsub.
Qed.

(** The lower bound of a non-bottom interval is the infimum of its
    concretization. *)
Lemma ibound_lb (i : Itv) (c : zinf) : ~ isbot i ->
  ((forall v, igam i v -> zle c (Fin v)) <-> zle c (fst i)).
Proof.
  intros Hnb. destruct (notbot_inv i Hnb) as [Hab [Ha Hb]].
  destruct i as [a b]; simpl in *. split.
  - intros Hall. destruct c as [|m|].
    + exact I.
    + destruct a as [|a|].
      * exfalso. destruct b as [|b|]; [congruence| |].
        -- assert (HH : zle (Fin m) (Fin (Z.min b (m - 1)))).
           { apply Hall. split; [exact I | simpl; lia]. }
           simpl in HH; lia.
        -- assert (HH : zle (Fin m) (Fin (m - 1))).
           { apply Hall. split; exact I. }
           simpl in HH; lia.
      * apply (Hall a). split; [simpl; lia | exact Hab].
      * congruence.
    + exfalso. destruct (notbot_nonempty (a,b) Hnb) as [v Hv].
      specialize (Hall v Hv). destruct Hall.
  - intros Hc v [H1 H2]. eapply zle_trans; eauto.
Qed.

(** Dually for the upper bound. *)
Lemma ibound_ub (i : Itv) (d : zinf) : ~ isbot i ->
  ((forall v, igam i v -> zle (Fin v) d) <-> zle (snd i) d).
Proof.
  intros Hnb. destruct (notbot_inv i Hnb) as [Hab [Ha Hb]].
  destruct i as [a b]; simpl in *. split.
  - intros Hall. destruct d as [|m|].
    + exfalso. destruct (notbot_nonempty (a,b) Hnb) as [v Hv].
      specialize (Hall v Hv). destruct Hall.
    + destruct b as [|b|].
      * congruence.
      * apply (Hall b). split; [exact Hab | simpl; lia].
      * exfalso. destruct a as [|a|]; [| |congruence].
        -- assert (HH : zle (Fin (m + 1)) (Fin m)).
           { apply Hall. split; exact I. }
           simpl in HH; lia.
        -- assert (HH : zle (Fin (Z.max a (m + 1))) (Fin m)).
           { apply Hall. split; [simpl; lia | exact I]. }
           simpl in HH; lia.
    + destruct b; exact I.
  - intros Hd v [H1 H2]. exact (zle_trans (Fin v) b d H2 Hd).
Qed.

(** *** The plain interval lattice (Figure "I. Interval operations") *)

Definition ipre (i j : Itv) : Prop := zle (fst j) (fst i) /\ zle (snd i) (snd j).
Definition ijoinp (i j : Itv) : Itv := (zmin (fst i) (fst j), zmax (snd i) (snd j)).
Definition imeetp (i j : Itv) : Itv := (zmax (fst i) (fst j), zmin (snd i) (snd j)).

Lemma ipre_refl i : ipre i i.
Proof. split; apply zle_refl. Qed.

Lemma ipre_trans i j k : ipre i j -> ipre j k -> ipre i k.
Proof.
  intros [??] [??]; split; eapply zle_trans; eauto.
Qed.

Definition IPre : Poset :=
  {| pcarrier := Itv; ple := ipre; ple_refl := ipre_refl; ple_trans := ipre_trans |}.

Lemma ipre_antisym (i j : Itv) : ipre i j -> ipre j i -> i = j.
Proof.
  destruct i as [a b]; destruct j as [c d]. unfold ipre; simpl.
  intros [??] [??]. f_equal; apply zle_antisym; auto.
Qed.

(** [CLAIM 7] <I, <=, join, meet> is a lattice. *)
Theorem Itv_lattice :
  (forall i j : IPre, ipre i j -> ipre j i -> i = j) /\
  (forall i j : IPre, is_lub (fun k => k = i \/ k = j) (ijoinp i j)) /\
  (forall i j : IPre, is_glb (fun k => k = i \/ k = j) (imeetp i j)).
Proof.
  split; [exact ipre_antisym | split].
  - intros i j. split.
    + intros k Hk. destruct Hk as [E|E]; subst k; split; simpl.
      * apply zmin_le_l.
      * apply zmax_ge_l.
      * apply zmin_le_r.
      * apply zmax_ge_r.
    + intros u Hu. destruct (Hu i (or_introl eq_refl)) as [Hi1 Hi2].
      destruct (Hu j (or_intror eq_refl)) as [Hj1 Hj2].
      split; simpl; [apply zmin_glb | apply zmax_lub]; auto.
  - intros i j. split.
    + intros k Hk. destruct Hk as [E|E]; subst k; split; simpl.
      * apply zmax_ge_l.
      * apply zmin_le_l.
      * apply zmax_ge_r.
      * apply zmin_le_r.
    + intros u Hu. destruct (Hu i (or_introl eq_refl)) as [Hi1 Hi2].
      destruct (Hu j (or_intror eq_refl)) as [Hj1 Hj2].
      split; simpl; [apply zmax_lub | apply zmin_glb]; auto.
Qed.

(** *** The interval lattice modulo the bottom equivalence *)

Definition ile (i j : Itv) : Prop := isbot i \/ ipre i j.
Definition ijoin (i j : Itv) : Itv := cond (isbot i) j (cond (isbot j) i (ijoinp i j)).
Definition imeet (i j : Itv) : Itv := imeetp i j.

(** The order is exactly the inclusion of concretizations. *)
Lemma ile_gam (i j : Itv) : ile i j <-> (forall v, igam i v -> igam j v).
Proof.
  split.
  - intros [Hb|[H1 H2]] v Hv.
    + exfalso. apply (proj1 (isbot_iff i) Hb). now exists v.
    + destruct Hv as [Hv1 Hv2]. split; eapply zle_trans; eauto.
  - intros Hsub. destruct (classic (isbot i)) as [Hb|Hb]; [now left|].
    right. split.
    + apply (ibound_lb i (fst j) Hb). intros v Hv. apply Hsub, Hv.
    + apply (ibound_ub i (snd j) Hb). intros v Hv. apply Hsub, Hv.
Qed.

Lemma ile_refl i : ile i i.
Proof. apply ile_gam; auto. Qed.

Lemma ile_trans i j k : ile i j -> ile j k -> ile i k.
Proof.
  rewrite !ile_gam. auto.
Qed.

Definition ILat : Poset :=
  {| pcarrier := Itv; ple := ile; ple_refl := ile_refl; ple_trans := ile_trans |}.

Lemma ile_bot (i : Itv) : isbot i -> ile i ibot.
Proof. intros H. now left. Qed.

Lemma ibot_le (i : Itv) : ile ibot i.
Proof. left. apply isbot_ibot. Qed.

Lemma itop_ge (i : Itv) : ile i itop.
Proof. apply ile_gam. intros v _. split; exact I. Qed.

Lemma ijoin_bot_l (i j : Itv) : isbot i -> ijoin i j = j.
Proof. intros H. unfold ijoin. now rewrite cond_true. Qed.

Lemma ijoin_bot_r (i j : Itv) : ~ isbot i -> isbot j -> ijoin i j = i.
Proof.
  intros H1 H2. unfold ijoin. rewrite cond_false by assumption.
  now rewrite cond_true.
Qed.

Lemma ijoin_nobot (i j : Itv) : ~ isbot i -> ~ isbot j -> ijoin i j = ijoinp i j.
Proof.
  intros H1 H2. unfold ijoin. rewrite cond_false by assumption.
  now rewrite cond_false.
Qed.

(** Meet and join are the greatest lower / least upper bounds. *)
Lemma igam_imeet (i j : Itv) (v : Z) : igam (imeet i j) v <-> (igam i v /\ igam j v).
Proof.
  unfold imeet, imeetp, igam; cbn [fst snd]. split.
  - intros [H1 H2]. repeat split.
    + exact (zle_trans _ _ _ (zmax_ge_l (fst i) (fst j)) H1).
    + exact (zle_trans _ _ _ H2 (zmin_le_l (snd i) (snd j))).
    + exact (zle_trans _ _ _ (zmax_ge_r (fst i) (fst j)) H1).
    + exact (zle_trans _ _ _ H2 (zmin_le_r (snd i) (snd j))).
  - intros [[??] [??]]. split; [apply zmax_lub | apply zmin_glb]; auto.
Qed.

Lemma igam_ijoin (i j : Itv) (v : Z) : igam i v \/ igam j v -> igam (ijoin i j) v.
Proof.
  intros H.
  destruct (classic (isbot i)) as [Hbi|Hbi].
  { rewrite ijoin_bot_l by assumption. destruct H as [H|H]; [|exact H].
    exfalso. apply (proj1 (isbot_iff i) Hbi). now exists v. }
  destruct (classic (isbot j)) as [Hbj|Hbj].
  { rewrite ijoin_bot_r by assumption. destruct H as [H|H]; [exact H|].
    exfalso. apply (proj1 (isbot_iff j) Hbj). now exists v. }
  rewrite ijoin_nobot by assumption.
  unfold ijoinp, igam in *; cbn [fst snd].
  destruct H as [[Ha Hb]|[Ha Hb]]; split.
  - exact (zle_trans _ _ _ (zmin_le_l (fst i) (fst j)) Ha).
  - exact (zle_trans _ _ _ Hb (zmax_ge_l (snd i) (snd j))).
  - exact (zle_trans _ _ _ (zmin_le_r (fst i) (fst j)) Ha).
  - exact (zle_trans _ _ _ Hb (zmax_ge_r (snd i) (snd j))).
Qed.

Lemma ijoin_lub (i j k : Itv) : ile i k -> ile j k -> ile (ijoin i j) k.
Proof.
  intros Hi Hj.
  destruct (classic (isbot i)) as [Hbi|Hbi].
  { rewrite ijoin_bot_l by assumption. exact Hj. }
  destruct (classic (isbot j)) as [Hbj|Hbj].
  { rewrite ijoin_bot_r by assumption. exact Hi. }
  rewrite ijoin_nobot by assumption.
  destruct Hi as [Hb|[Hi1 Hi2]]; [contradiction|].
  destruct Hj as [Hb|[Hj1 Hj2]]; [contradiction|].
  right. unfold ijoinp, ipre; cbn [fst snd]. split.
  - apply zmin_glb; assumption.
  - apply zmax_lub; assumption.
Qed.

Lemma imeet_glb (i j k : Itv) : ile k i -> ile k j -> ile k (imeet i j).
Proof.
  rewrite !ile_gam. intros Hi Hj v Hv. apply igam_imeet. auto.
Qed.

Lemma imeet_le_l (i j : Itv) : ile (imeet i j) i.
Proof. apply ile_gam. intros v Hv. apply igam_imeet in Hv. tauto. Qed.

Lemma imeet_le_r (i j : Itv) : ile (imeet i j) j.
Proof. apply ile_gam. intros v Hv. apply igam_imeet in Hv. tauto. Qed.

Lemma ijoin_ge_l (i j : Itv) : ile i (ijoin i j).
Proof. apply ile_gam. intros v Hv. apply igam_ijoin. now left. Qed.

Lemma ijoin_ge_r (i j : Itv) : ile j (ijoin i j).
Proof. apply ile_gam. intros v Hv. apply igam_ijoin. now right. Qed.

(** *** Z^infinity is a complete lattice (used to build arbitrary meets of
        intervals and the abstraction function alpha_i). *)

Definition zub (T : zinf -> Prop) (m : zinf) := forall x, T x -> zle x m.
Definition zlb (T : zinf -> Prop) (m : zinf) := forall x, T x -> zle m x.
Definition zis_lub (T : zinf -> Prop) (m : zinf) :=
  zub T m /\ forall u, zub T u -> zle m u.
Definition zis_glb (T : zinf -> Prop) (m : zinf) :=
  zlb T m /\ forall u, zlb T u -> zle u m.

Lemma zle_PInf x : zle x PInf.
Proof. destruct x; exact I. Qed.

Lemma zle_NInf x : zle NInf x.
Proof. destruct x; exact I. Qed.

Lemma zinf_lub_exists (T : zinf -> Prop) : exists m, zis_lub T m.
Proof.
  destruct (classic (T PInf)) as [HP|HP].
  { exists PInf. split; [intros x Hx; apply zle_PInf|].
    intros u Hu. exact (Hu PInf HP). }
  destruct (classic (exists b : Z, forall z, T (Fin z) -> z <= b)) as [[b Hb]|Hunb].
  - destruct (classic (exists z, T (Fin z))) as [Hne|Hemp].
    + destruct (Zmax_exists (fun z => T (Fin z)) b Hb Hne) as [m [Hm Hmax]].
      exists (Fin m). split.
      * intros x Hx. destruct x as [|z|]; [exact I | apply Hmax, Hx | contradiction].
      * intros u Hu. exact (Hu (Fin m) Hm).
    + exists NInf. split.
      * intros x Hx. destruct x as [|z|];
          [apply zle_refl | exfalso; apply Hemp; now exists z | contradiction].
      * intros u Hu. apply zle_NInf.
  - exists PInf. split; [intros x Hx; apply zle_PInf|].
    intros u Hu. destruct u as [|b|].
    + exfalso. apply Hunb. exists 0. intros z Hz. destruct (Hu _ Hz).
    + exfalso. apply Hunb. exists b. intros z Hz. exact (Hu _ Hz).
    + exact I.
Qed.

Lemma zinf_glb_exists (T : zinf -> Prop) : exists m, zis_glb T m.
Proof.
  destruct (classic (T NInf)) as [HP|HP].
  { exists NInf. split; [intros x Hx; apply zle_NInf|].
    intros u Hu. exact (Hu NInf HP). }
  destruct (classic (exists b : Z, forall z, T (Fin z) -> b <= z)) as [[b Hb]|Hunb].
  - destruct (classic (exists z, T (Fin z))) as [Hne|Hemp].
    + destruct (Zmin_exists (fun z => T (Fin z)) b Hb Hne) as [m [Hm Hmin]].
      exists (Fin m). split.
      * intros x Hx. destruct x as [|z|]; [contradiction | apply Hmin, Hx | exact I].
      * intros u Hu. exact (Hu (Fin m) Hm).
    + exists PInf. split.
      * intros x Hx. destruct x as [|z|];
          [contradiction | exfalso; apply Hemp; now exists z | apply zle_refl].
      * intros u Hu. apply zle_PInf.
  - exists NInf. split; [intros x Hx; apply zle_NInf|].
    intros u Hu. destruct u as [|b|].
    + exact I.
    + exfalso. apply Hunb. exists b. intros z Hz. exact (Hu _ Hz).
    + exfalso. apply Hunb. exists 0. intros z Hz. destruct (Hu _ Hz).
Qed.

Definition zsup (T : zinf -> Prop) : zinf :=
  proj1_sig (constructive_indefinite_description _ (zinf_lub_exists T)).
Definition zinfimum (T : zinf -> Prop) : zinf :=
  proj1_sig (constructive_indefinite_description _ (zinf_glb_exists T)).

Lemma zsup_spec (T : zinf -> Prop) : zis_lub T (zsup T).
Proof. unfold zsup. apply (proj2_sig (constructive_indefinite_description _ _)). Qed.

Lemma zinfimum_spec (T : zinf -> Prop) : zis_glb T (zinfimum T).
Proof. unfold zinfimum. apply (proj2_sig (constructive_indefinite_description _ _)). Qed.

(** The greatest lower bound of an arbitrary family of intervals. *)
Definition iglb (S : Itv -> Prop) : Itv :=
  (zsup (fun x => exists i, S i /\ x = fst i),
   zinfimum (fun x => exists i, S i /\ x = snd i)).

Lemma iglb_gam (S : Itv -> Prop) (v : Z) :
  igam (iglb S) v <-> (forall i, S i -> igam i v).
Proof.
  intros. unfold igam, iglb; cbn [fst snd]. split.
    - intros [H1 H2] i Hi. split.
      + eapply zle_trans; [| exact H1].
        apply (proj1 (zsup_spec _)). now exists i.
      + eapply zle_trans; [exact H2 |].
        apply (proj1 (zinfimum_spec _)). now exists i.
    - intros H. split.
      + apply (proj2 (zsup_spec _)). intros x [i [Hi Hx]]. subst x.
        apply (H i Hi).
      + apply (proj2 (zinfimum_spec _)). intros x [i [Hi Hx]]. subst x.
        apply (H i Hi).
Qed.

Lemma iglb_spec (S : Itv -> Prop) : is_glb (P := ILat) S (iglb S).
Proof.
  split.
  - intros i Hi. apply ile_gam. intros v Hv.
    exact (proj1 (iglb_gam S v) Hv i Hi).
  - intros u Hu. apply ile_gam. intros v Hv. apply (proj2 (iglb_gam S v)).
    intros i Hi. apply (proj1 (ile_gam u i) (Hu i Hi)). exact Hv.
Qed.

(** [CLAIM 8] The interval lattice modulo the bottom equivalence is a
    complete lattice. *)
Theorem ILat_complete : complete_lattice ILat.
Proof.
  apply glb_implies_lub. intros S. exists (iglb S). apply iglb_spec.
Qed.

(** *** The Galois connection between P(Z) and intervals *)

Definition PZ : Poset.
Proof.
  refine {| pcarrier := Z -> Prop; ple := fun S T => forall v, S v -> T v |}; auto.
Defined.

Definition alphai (S : PZ) : Itv :=
  (zinfimum (fun x => exists v, S v /\ x = Fin v),
   zsup (fun x => exists v, S v /\ x = Fin v)).

Definition gammai (i : Itv) : PZ := igam i.

Lemma igam_alphai (S : PZ) (v : Z) : S v -> igam (alphai S) v.
Proof.
  intros Hv. unfold alphai, igam; cbn [fst snd]. split.
  - apply (proj1 (zinfimum_spec _)). now exists v.
  - apply (proj1 (zsup_spec _)). now exists v.
Qed.

Lemma isbot_alphai (S : PZ) : isbot (alphai S) <-> ~ (exists v, S v).
Proof.
  split.
  - intros Hb [v Hv]. apply (proj1 (isbot_iff _) Hb). exists v.
    now apply igam_alphai.
  - intros Hemp. apply isbot_iff. intros [v Hv].
    unfold alphai, igam in Hv; cbn [fst snd] in Hv. destruct Hv as [H1 H2].
    assert (HP : zinfimum (fun x => exists w, S w /\ x = Fin w) = PInf).
    { apply zle_antisym; [apply zle_PInf|].
      apply (proj2 (zinfimum_spec _)). intros x [w [Hw _]].
      exfalso. apply Hemp. now exists w. }
    rewrite HP in H1. destruct H1.
Qed.

(** [CLAIM 9] <alpha_i, gamma_i> is a Galois connection between P(Z) and the
    interval lattice. *)
Theorem Galois_i_adj (S : PZ) (i : Itv) :
  ple (p := ILat) (alphai S) i <-> ple (p := PZ) S (gammai i).
Proof.
  split.
  - intros H v Hv. apply (proj1 (ile_gam _ _) H). now apply igam_alphai.
  - intros H. right. unfold alphai, ipre; cbn [fst snd]. split.
    + apply (proj2 (zinfimum_spec _)). intros x [v [Hv Hx]]. subst x.
      apply (H v Hv).
    + apply (proj2 (zsup_spec _)). intros x [v [Hv Hx]]. subst x.
      apply (H v Hv).
Qed.

Definition GalI1 : Galois PZ ILat :=
  Build_Galois PZ ILat alphai gammai Galois_i_adj.

(** *** The interval abstract domain I = (X -> Itv) / ~ *)

Definition idom := V -> Itv.

Definition isbotI (d : idom) : Prop := exists x, isbot (d x).

Definition ileI (d d' : idom) : Prop := isbotI d \/ forall x, ile (d x) (d' x).

Lemma ileI_refl d : ileI d d.
Proof. right. intros x. apply ile_refl. Qed.

Lemma ileI_trans d d' d'' : ileI d d' -> ileI d' d'' -> ileI d d''.
Proof.
  intros [H|H] H2; [now left|].
  destruct H2 as [[x Hx]|H2].
  - left. exists x. apply (isbot_mono (d x) (d' x)); auto.
    apply ile_gam, H.
  - right. intros x. eapply ile_trans; eauto.
Qed.

Definition IDom : Poset :=
  {| pcarrier := idom; ple := ileI; ple_refl := ileI_refl; ple_trans := ileI_trans |}.

(** [CLAIM 10] I is a complete lattice. *)
Theorem IDom_complete : complete_lattice IDom.
Proof.
  apply glb_implies_lub. intros S.
  pose (m := fun x : V => iglb (fun i => exists d, S d /\ i = d x)).
  assert (Hmspec : forall x : V,
            is_glb (P := ILat) (fun i => exists d, S d /\ i = d x) (m x))
    by (intros x; apply iglb_spec).
  exists m. split.
  - intros d Hd. right. intros x.
    apply (proj1 (Hmspec x)). now exists d.
  - intros u Hu. destruct (classic (isbotI u)) as [Hb|Hb]; [now left|].
    right. intros x. apply (proj2 (Hmspec x)).
    intros i [d [Hd Hi]]. subst i.
    destruct (Hu d Hd) as [Hc|Hc]; [contradiction | apply Hc].
Qed.

Definition alphaI (dx : Cart) : IDom := fun x => alphai (dx x).
Definition gammaI (d : IDom) : Cart := fun x v => igam (d x) v.

(** [CLAIM 11] <alpha_I, gamma_I> is a Galois connection between D and I. *)
Theorem Galois_I_adj (dx : Cart) (d : IDom) :
  ple (alphaI dx) d <-> ple dx (gammaI d).
Proof.
  split.
  - intros [[x Hx]|H].
    + left. exists x. intros v Hv.
      apply (proj1 (isbot_alphai (dx x)) Hx). now exists v.
    + right. intros x v Hv.
      apply (proj1 (Galois_i_adj (dx x) (d x)) (H x)). exact Hv.
  - intros [[x Hx]|H].
    + left. exists x. apply isbot_alphai. intros [v Hv]. exact (Hx v Hv).
    + right. intros x. apply Galois_i_adj. intros v Hv. apply H, Hv.
Qed.

Definition GalI : Galois Cart IDom :=
  Build_Galois Cart IDom alphaI gammaI Galois_I_adj.

(** ** Part 6: interval arithmetic (Figure 1-II) *)

Definition ineg (i : Itv) : Itv := (zneg (snd i), zneg (fst i)).
Definition iadd (i j : Itv) : Itv := (zadd (fst i) (fst j), zadd (snd i) (snd j)).
Definition isub (i j : Itv) : Itv := (zsub (fst i) (snd j), zsub (snd i) (fst j)).
Definition ipoint (v : Z) : Itv := (Fin v, Fin v).

(** [v notin i] of Figure 1-II. *)
Definition inotin (v : Z) (i : Itv) : Prop := ~ igam i v.

Lemma inotin_spec (v : Z) (i : Itv) :
  inotin v i <-> (~ zle (fst i) (Fin v) \/ ~ zle (Fin v) (snd i)).
Proof.
  unfold inotin, igam. split; [intros H | tauto].
  apply not_and_or, H.
Qed.

(** *** Elementary facts *)

Lemma zmax_not_PInf (x y : zinf) : x <> PInf -> y <> PInf -> zmax x y <> PInf.
Proof. intros Hx Hy. destruct (zmax_case x y) as [E|E]; rewrite E; auto. Qed.

Lemma zmin_not_NInf (x y : zinf) : x <> NInf -> y <> NInf -> zmin x y <> NInf.
Proof. intros Hx Hy. destruct (zmin_case x y) as [E|E]; rewrite E; auto. Qed.

Lemma imeet_nonbot (i j : Itv) :
  ~ isbot i -> ~ isbot j -> zle (fst i) (snd j) -> zle (fst j) (snd i) ->
  ~ isbot (imeet i j).
Proof.
  intros Hi Hj H1 H2.
  destruct (notbot_inv i Hi) as [Hi1 [Hi2 Hi3]].
  destruct (notbot_inv j Hj) as [Hj1 [Hj2 Hj3]].
  intros [H|[H|H]].
  - apply H. unfold imeet, imeetp; cbn [fst snd].
    apply zmax_lub; apply zmin_glb; auto.
  - revert H. unfold imeet, imeetp; cbn [fst snd]. now apply zmax_not_PInf.
  - revert H. unfold imeet, imeetp; cbn [fst snd]. now apply zmin_not_NInf.
Qed.

Lemma igam_ineg (i : Itv) (v : Z) : igam (ineg i) v <-> igam i (- v).
Proof.
  unfold ineg, igam; cbn [fst snd]. destruct i as [a b]; cbn [fst snd].
  destruct a as [|p|]; destruct b as [|t|]; simpl; intuition lia.
Qed.

Lemma isbot_ineg (i : Itv) : isbot (ineg i) <-> isbot i.
Proof.
  rewrite !isbot_iff. split; intros H [v Hv]; apply H.
  - exists (- v). apply igam_ineg. now rewrite Z.opp_involutive.
  - exists (- v). now apply igam_ineg.
Qed.

Lemma ineg_involutive (i : Itv) : ineg (ineg i) = i.
Proof.
  destruct i as [a b]. unfold ineg; cbn [fst snd].
  now rewrite !zneg_involutive.
Qed.

Lemma zsub_eq (x y : zinf) : zsub x y = zadd x (zneg y).
Proof. destruct x, y; reflexivity. Qed.

Lemma isub_eq (i j : Itv) : isub i j = iadd i (ineg j).
Proof.
  destruct i as [a b]; destruct j as [c d].
  unfold isub, iadd, ineg; cbn [fst snd]. now rewrite !zsub_eq.
Qed.

(** *** Addition: the interval of sums is exactly the sum of the intervals *)

Lemma zadd_le_l (a c : zinf) (v : Z) : a <> PInf -> c <> PInf ->
  (zle (zadd a c) (Fin v) <-> zle a (zsub (Fin v) c)).
Proof.
  intros Ha Hc. destruct a as [|p|]; destruct c as [|s|];
    simpl; try tauto; try congruence; try lia.
Qed.

Lemma zadd_le_r (b d : zinf) (v : Z) : b <> NInf -> d <> NInf ->
  (zle (Fin v) (zadd b d) <-> zle (zsub (Fin v) d) b).
Proof.
  intros Hb Hd. destruct b as [|t|]; destruct d as [|u|];
    simpl; try tauto; try congruence; try lia.
Qed.

Lemma zsub_shift_l (c : zinf) (v q : Z) : c <> PInf ->
  (zle (Fin q) (zsub (Fin v) c) <-> zle c (Fin (v - q))).
Proof. intros Hc. destruct c as [|s|]; simpl; try tauto; try congruence; lia. Qed.

Lemma zsub_shift_r (d : zinf) (v q : Z) : d <> NInf ->
  (zle (zsub (Fin v) d) (Fin q) <-> zle (Fin (v - q)) d).
Proof. intros Hd. destruct d as [|u|]; simpl; try tauto; try congruence; lia. Qed.

Lemma zsub_antitone (c d : zinf) (v : Z) :
  zle c d -> zle (zsub (Fin v) d) (zsub (Fin v) c).
Proof. destruct c as [|s|]; destruct d as [|u|]; simpl; try tauto; lia. Qed.

Lemma iadd_sound (i j : Itv) (q r : Z) :
  igam i q -> igam j r -> igam (iadd i j) (q + r).
Proof.
  destruct i as [a b]; destruct j as [c d].
  unfold igam, iadd; cbn [fst snd]. intros [H1 H2] [H3 H4].
  destruct a as [|p|]; destruct b as [|t|]; destruct c as [|s|];
    destruct d as [|u|]; simpl in *; try tauto; try lia.
Qed.

Lemma iadd_exact (i j : Itv) (v : Z) :
  ~ isbot i -> ~ isbot j ->
  (igam (iadd i j) v <-> exists q r, igam i q /\ igam j r /\ v = q + r).
Proof.
  intros Hi Hj.
  destruct (notbot_inv i Hi) as [Hi1 [Hi2 Hi3]].
  destruct (notbot_inv j Hj) as [Hj1 [Hj2 Hj3]].
  split.
  - intros [H1 H2]. cbn [fst snd] in H1, H2. unfold iadd in H1, H2.
    cbn [fst snd] in H1, H2.
    apply zadd_le_l in H1; auto. apply zadd_le_r in H2; auto.
    set (k := isub (ipoint v) j).
    assert (Hk : ~ isbot k).
    { apply (notbot_inv j) in Hj. unfold k, isub, ipoint, isbot; cbn [fst snd].
      intros [H|[H|H]].
      - apply H. now apply zsub_antitone.
      - destruct (snd j) as [|u|]; simpl in H; congruence.
      - destruct (fst j) as [|s|]; simpl in H; congruence. }
    assert (Hmeet : ~ isbot (imeet i k)).
    { apply imeet_nonbot; auto; unfold k, isub, ipoint; cbn [fst snd]; auto. }
    destruct (notbot_nonempty _ Hmeet) as [q Hq].
    apply igam_imeet in Hq. destruct Hq as [Hqi Hqk].
    exists q, (v - q). split; [exact Hqi | split; [| lia]].
    destruct Hqk as [Hk1 Hk2]. unfold k, isub, ipoint in Hk1, Hk2.
    cbn [fst snd] in Hk1, Hk2.
    split.
    + apply zsub_shift_l in Hk2; auto.
    + apply zsub_shift_r in Hk1; auto.
  - intros [q [r [Hq [Hr Hv]]]]. subst v. now apply iadd_sound.
Qed.

Lemma isub_sound (i j : Itv) (q r : Z) :
  igam i q -> igam j r -> igam (isub i j) (q - r).
Proof.
  intros Hq Hr. rewrite isub_eq.
  replace (q - r) with (q + (- r)) by lia.
  apply iadd_sound; auto. apply igam_ineg. now rewrite Z.opp_involutive.
Qed.

Lemma isub_exact (i j : Itv) (v : Z) :
  ~ isbot i -> ~ isbot j ->
  (igam (isub i j) v <-> exists q r, igam i q /\ igam j r /\ v = q - r).
Proof.
  intros Hi Hj. rewrite isub_eq.
  assert (Hnj : ~ isbot (ineg j)) by (rewrite isbot_ineg; exact Hj).
  rewrite (iadd_exact i (ineg j) v Hi Hnj). split.
  - intros [q [r [Hq [Hr Hv]]]]. exists q, (- r). split; [exact Hq|].
    split; [now apply igam_ineg | lia].
  - intros [q [r [Hq [Hr Hv]]]]. exists q, (- r). split; [exact Hq|].
    split; [apply igam_ineg; now rewrite Z.opp_involutive | lia].
Qed.

(** *** Multiplication *)

Definition zmin4 (x y z w : zinf) : zinf := zmin (zmin x y) (zmin z w).
Definition zmax4 (x y z w : zinf) : zinf := zmax (zmax x y) (zmax z w).

Definition imul (i j : Itv) : Itv :=
  (zmin4 (zmul (fst i) (fst j)) (zmul (fst i) (snd j))
         (zmul (snd i) (fst j)) (zmul (snd i) (snd j)),
   zmax4 (zmul (fst i) (fst j)) (zmul (fst i) (snd j))
         (zmul (snd i) (fst j)) (zmul (snd i) (snd j))).

Lemma zmin_mono (x x' y y' : zinf) :
  zle x x' -> zle y y' -> zle (zmin x y) (zmin x' y').
Proof.
  intros H1 H2. apply zmin_glb.
  - eapply zle_trans; [apply zmin_le_l | exact H1].
  - eapply zle_trans; [apply zmin_le_r | exact H2].
Qed.

Lemma zmax_mono (x x' y y' : zinf) :
  zle x x' -> zle y y' -> zle (zmax x y) (zmax x' y').
Proof.
  intros H1 H2. apply zmax_lub.
  - eapply zle_trans; [exact H1 | apply zmax_ge_l].
  - eapply zle_trans; [exact H2 | apply zmax_ge_r].
Qed.

Lemma zle_NInf_eq (L : zinf) : zle L NInf -> L = NInf.
Proof. intros H. apply zle_antisym; [exact H | apply zle_NInf]. Qed.

Lemma zle_PInf_eq (U : zinf) : zle PInf U -> U = PInf.
Proof. intros H. apply zle_antisym; [apply zle_PInf | exact H]. Qed.

Lemma igam_fst (j : Itv) (s : Z) : ~ isbot j -> fst j = Fin s -> igam j s.
Proof.
  intros Hnb Hc. destruct (notbot_inv j Hnb) as [H1 _].
  unfold igam. rewrite Hc in *. split; [simpl; lia | exact H1].
Qed.

Lemma igam_snd (j : Itv) (u : Z) : ~ isbot j -> snd j = Fin u -> igam j u.
Proof.
  intros Hnb Hd. destruct (notbot_inv j Hnb) as [H1 _].
  unfold igam. rewrite Hd in *. split; [exact H1 | simpl; lia].
Qed.

Lemma exists_small (j : Itv) :
  fst j = NInf -> ~ isbot j -> forall m : Z, exists r, igam j r /\ r <= m.
Proof.
  intros Hc Hnb m. destruct (notbot_inv j Hnb) as [_ [_ Hd]].
  destruct (snd j) as [|u|] eqn:E.
  - congruence.
  - exists (Z.min m u). split; [| lia]. unfold igam.
    rewrite Hc, E. split; [exact I | simpl; lia].
  - exists m. split; [| lia]. unfold igam. rewrite Hc, E. split; exact I.
Qed.

Lemma exists_large (j : Itv) :
  snd j = PInf -> ~ isbot j -> forall m : Z, exists r, igam j r /\ m <= r.
Proof.
  intros Hd Hnb m. destruct (notbot_inv j Hnb) as [_ [Hc _]].
  destruct (fst j) as [|s|] eqn:E.
  - exists m. split; [| lia]. unfold igam. rewrite Hd, E. split; exact I.
  - exists (Z.max m s). split; [| lia]. unfold igam.
    rewrite Hd, E. split; [simpl; lia | exact I].
  - congruence.
Qed.

Lemma zle_all_small (L : zinf) :
  (forall m : Z, exists v : Z, v <= m /\ zle L (Fin v)) -> L = NInf.
Proof.
  intros H. destruct L as [|l|]; auto.
  - destruct (H (l - 1)) as [v [Hv1 Hv2]]. simpl in Hv2. lia.
  - destruct (H 0) as [v [_ Hv2]]. destruct Hv2.
Qed.

Lemma zle_all_large (U : zinf) :
  (forall m : Z, exists v : Z, m <= v /\ zle (Fin v) U) -> U = PInf.
Proof.
  intros H. destruct U as [|l|]; auto.
  - destruct (H 0) as [v [_ Hv2]]. destruct Hv2.
  - destruct (H (l + 1)) as [v [Hv1 Hv2]]. simpl in Hv2. lia.
Qed.

(** One-dimensional soundness: the product by a fixed (possibly infinite)
    factor is bracketed by the products of the bounds. *)
Lemma zmul_mono_glb (j : Itv) (e : zinf) (r : Z) :
  igam j r -> zle (zmin (zmul e (fst j)) (zmul e (snd j))) (zmul e (Fin r)).
Proof.
  intros [H1 H2]. destruct e as [|p|].
  - (* e = NInf *)
    destruct (Z.compare_spec r 0) as [Hr|Hr|Hr].
    + subst r. rewrite zmul_zero_r.
      eapply zle_trans; [apply zmin_le_r|].
      destruct (snd j) as [|u|]; [destruct H2 | | ].
      * destruct (Z.eq_dec u 0) as [->|Hu].
        -- rewrite zmul_zero_r. apply zle_refl.
        -- rewrite zmul_NInf_pos by (simpl in H2; lia). apply zle_NInf.
      * rewrite zmul_NInf_PInf. apply zle_NInf.
    + rewrite zmul_NInf_neg by lia. apply zle_PInf.
    + rewrite zmul_NInf_pos by lia.
      eapply zle_trans; [apply zmin_le_r|].
      destruct (snd j) as [|u|]; [destruct H2 | | ].
      * rewrite zmul_NInf_pos by (simpl in H2; lia). apply zle_refl.
      * rewrite zmul_NInf_PInf. apply zle_refl.
  - (* e = Fin p *)
    destruct (Z.compare_spec p 0) as [Hp|Hp|Hp].
    + subst p. rewrite !zmul_zero_l. apply zle_refl.
    + (* p < 0: use the upper bound *)
      eapply zle_trans; [apply zmin_le_r|].
      destruct (snd j) as [|u|]; [destruct H2 | | ].
      * simpl in H2. simpl. nia.
      * rewrite zmul_neg_PInf by lia. apply zle_NInf.
    + (* p > 0: use the lower bound *)
      eapply zle_trans; [apply zmin_le_l|].
      destruct (fst j) as [|s|]; [| | destruct H1 ].
      * rewrite zmul_pos_NInf by lia. apply zle_NInf.
      * simpl in H1. simpl. nia.
  - (* e = PInf *)
    destruct (Z.compare_spec r 0) as [Hr|Hr|Hr].
    + subst r. rewrite zmul_zero_r.
      eapply zle_trans; [apply zmin_le_l|].
      destruct (fst j) as [|s|]; [| | destruct H1 ].
      * rewrite zmul_PInf_NInf. apply zle_NInf.
      * destruct (Z.eq_dec s 0) as [->|Hs].
        -- rewrite zmul_zero_r. apply zle_refl.
        -- rewrite zmul_PInf_neg by (simpl in H1; lia). apply zle_NInf.
    + rewrite zmul_PInf_neg by lia.
      eapply zle_trans; [apply zmin_le_l|].
      destruct (fst j) as [|s|]; [| | destruct H1 ].
      * rewrite zmul_PInf_NInf. apply zle_refl.
      * rewrite zmul_PInf_neg by (simpl in H1; lia). apply zle_refl.
    + rewrite zmul_PInf_pos by lia. apply zle_PInf.
Qed.

Lemma zmul_mono_lub (j : Itv) (e : zinf) (r : Z) :
  igam j r -> zle (zmul e (Fin r)) (zmax (zmul e (fst j)) (zmul e (snd j))).
Proof.
  intros [H1 H2]. destruct e as [|p|].
  - (* e = NInf *)
    destruct (Z.compare_spec r 0) as [Hr|Hr|Hr].
    + subst r. rewrite zmul_zero_r.
      eapply zle_trans; [| apply zmax_ge_l].
      destruct (fst j) as [|s|]; [| | destruct H1 ].
      * rewrite zmul_NInf_NInf. apply zle_PInf.
      * destruct (Z.eq_dec s 0) as [->|Hs].
        -- rewrite zmul_zero_r. apply zle_refl.
        -- rewrite zmul_NInf_neg by (simpl in H1; lia). apply zle_PInf.
    + rewrite zmul_NInf_neg by lia.
      eapply zle_trans; [| apply zmax_ge_l].
      destruct (fst j) as [|s|]; [| | destruct H1 ].
      * rewrite zmul_NInf_NInf. apply zle_refl.
      * rewrite zmul_NInf_neg by (simpl in H1; lia). apply zle_refl.
    + rewrite zmul_NInf_pos by lia. apply zle_NInf.
  - (* e = Fin p *)
    destruct (Z.compare_spec p 0) as [Hp|Hp|Hp].
    + subst p. rewrite !zmul_zero_l. apply zle_refl.
    + (* p < 0: the maximum is reached at the lower bound *)
      eapply zle_trans; [| apply zmax_ge_l].
      destruct (fst j) as [|s|]; [| | destruct H1 ].
      * rewrite zmul_neg_NInf by lia. apply zle_PInf.
      * simpl in H1. simpl. nia.
    + eapply zle_trans; [| apply zmax_ge_r].
      destruct (snd j) as [|u|]; [destruct H2 | | ].
      * simpl in H2. simpl. nia.
      * rewrite zmul_pos_PInf by lia. apply zle_PInf.
  - (* e = PInf *)
    destruct (Z.compare_spec r 0) as [Hr|Hr|Hr].
    + subst r. rewrite zmul_zero_r.
      eapply zle_trans; [| apply zmax_ge_r].
      destruct (snd j) as [|u|]; [destruct H2 | | ].
      * destruct (Z.eq_dec u 0) as [->|Hu].
        -- rewrite zmul_zero_r. apply zle_refl.
        -- rewrite zmul_PInf_pos by (simpl in H2; lia). apply zle_PInf.
      * rewrite zmul_PInf_PInf. apply zle_PInf.
    + rewrite zmul_PInf_neg by lia. apply zle_NInf.
    + rewrite zmul_PInf_pos by lia.
      eapply zle_trans; [| apply zmax_ge_r].
      destruct (snd j) as [|u|]; [destruct H2 | | ].
      * rewrite zmul_PInf_pos by (simpl in H2; lia). apply zle_refl.
      * rewrite zmul_PInf_PInf. apply zle_refl.
Qed.

(** One-dimensional optimality. *)
Lemma zmul_glb (j : Itv) (e L : zinf) :
  ~ isbot j -> (forall r, igam j r -> zle L (zmul e (Fin r))) ->
  zle L (zmin (zmul e (fst j)) (zmul e (snd j))).
Proof.
  intros Hnb H. apply zmin_glb.
  - destruct (fst j) as [|s|] eqn:Ec.
    + destruct e as [|p|].
      * rewrite zmul_NInf_NInf. apply zle_PInf.
      * destruct (Z.compare_spec p 0) as [Hp|Hp|Hp].
        -- subst p. rewrite zmul_zero_l.
           destruct (notbot_nonempty j Hnb) as [r Hr].
           specialize (H r Hr). now rewrite zmul_zero_l in H.
        -- rewrite zmul_neg_NInf by lia. apply zle_PInf.
        -- rewrite zmul_pos_NInf by lia.
           rewrite (zle_all_small L); [apply zle_refl|].
           intros m. destruct (exists_small j Ec Hnb (- (Z.abs m) - 1))
             as [r [Hr Hrm]].
           exists (p * r). split; [nia|]. specialize (H r Hr).
           now rewrite zmul_fin in H.
      * rewrite zmul_PInf_NInf.
        destruct (exists_small j Ec Hnb (-1)) as [r [Hr Hr1]].
        specialize (H r Hr). rewrite zmul_PInf_neg in H by lia.
        rewrite (zle_NInf_eq L H). apply zle_refl.
    + apply H. now apply igam_fst.
    + destruct (notbot_inv j Hnb) as [_ [Hc _]]. congruence.
  - destruct (snd j) as [|u|] eqn:Ed.
    + destruct (notbot_inv j Hnb) as [_ [_ Hd]]. congruence.
    + apply H. now apply igam_snd.
    + destruct e as [|p|].
      * rewrite zmul_NInf_PInf.
        destruct (exists_large j Ed Hnb 1) as [r [Hr Hr1]].
        specialize (H r Hr). rewrite zmul_NInf_pos in H by lia.
        rewrite (zle_NInf_eq L H). apply zle_refl.
      * destruct (Z.compare_spec p 0) as [Hp|Hp|Hp].
        -- subst p. rewrite zmul_zero_l.
           destruct (notbot_nonempty j Hnb) as [r Hr].
           specialize (H r Hr). now rewrite zmul_zero_l in H.
        -- rewrite zmul_neg_PInf by lia.
           rewrite (zle_all_small L); [apply zle_refl|].
           intros m. destruct (exists_large j Ed Hnb (Z.abs m + 1))
             as [r [Hr Hrm]].
           exists (p * r). split; [nia|]. specialize (H r Hr).
           now rewrite zmul_fin in H.
        -- rewrite zmul_pos_PInf by lia. apply zle_PInf.
      * rewrite zmul_PInf_PInf. apply zle_PInf.
Qed.

Lemma zmul_lub (j : Itv) (e U : zinf) :
  ~ isbot j -> (forall r, igam j r -> zle (zmul e (Fin r)) U) ->
  zle (zmax (zmul e (fst j)) (zmul e (snd j))) U.
Proof.
  intros Hnb H. apply zmax_lub.
  - destruct (fst j) as [|s|] eqn:Ec.
    + destruct e as [|p|].
      * rewrite zmul_NInf_NInf.
        destruct (exists_small j Ec Hnb (-1)) as [r [Hr Hr1]].
        specialize (H r Hr). rewrite zmul_NInf_neg in H by lia.
        rewrite (zle_PInf_eq U H). apply zle_PInf.
      * destruct (Z.compare_spec p 0) as [Hp|Hp|Hp].
        -- subst p. rewrite zmul_zero_l.
           destruct (notbot_nonempty j Hnb) as [r Hr].
           specialize (H r Hr). now rewrite zmul_zero_l in H.
        -- rewrite zmul_neg_NInf by lia.
           rewrite (zle_all_large U); [apply zle_refl|].
           intros m. destruct (exists_small j Ec Hnb (- (Z.abs m) - 1))
             as [r [Hr Hrm]].
           exists (p * r). split; [nia|]. specialize (H r Hr).
           now rewrite zmul_fin in H.
        -- rewrite zmul_pos_NInf by lia. apply zle_NInf.
      * rewrite zmul_PInf_NInf. apply zle_NInf.
    + apply H. now apply igam_fst.
    + destruct (notbot_inv j Hnb) as [_ [Hc _]]. congruence.
  - destruct (snd j) as [|u|] eqn:Ed.
    + destruct (notbot_inv j Hnb) as [_ [_ Hd]]. congruence.
    + apply H. now apply igam_snd.
    + destruct e as [|p|].
      * rewrite zmul_NInf_PInf. apply zle_NInf.
      * destruct (Z.compare_spec p 0) as [Hp|Hp|Hp].
        -- subst p. rewrite zmul_zero_l.
           destruct (notbot_nonempty j Hnb) as [r Hr].
           specialize (H r Hr). now rewrite zmul_zero_l in H.
        -- rewrite zmul_neg_PInf by lia. apply zle_NInf.
        -- rewrite zmul_pos_PInf by lia.
           rewrite (zle_all_large U); [apply zle_refl|].
           intros m. destruct (exists_large j Ed Hnb (Z.abs m + 1))
             as [r [Hr Hrm]].
           exists (p * r). split; [nia|]. specialize (H r Hr).
           now rewrite zmul_fin in H.
      * rewrite zmul_PInf_PInf.
        destruct (exists_large j Ed Hnb 1) as [r [Hr Hr1]].
        specialize (H r Hr). rewrite zmul_PInf_pos in H by lia.
        rewrite (zle_PInf_eq U H). apply zle_refl.
Qed.

Lemma imul_sound (i j : Itv) (q r : Z) :
  igam i q -> igam j r -> igam (imul i j) (q * r).
Proof.
  intros Hq Hr. unfold imul, igam, zmin4, zmax4; cbn [fst snd]. split.
  - eapply zle_trans.
    + apply zmin_mono; apply (zmul_mono_glb j _ r Hr).
    + rewrite (zmul_comm (fst i) (Fin r)), (zmul_comm (snd i) (Fin r)).
      replace (Fin (q * r)) with (zmul (Fin r) (Fin q))
        by (rewrite zmul_fin; f_equal; lia).
      apply (zmul_mono_glb i (Fin r) q Hq).
  - eapply zle_trans; [| apply zmax_mono; apply (zmul_mono_lub j _ r Hr)].
    rewrite (zmul_comm (fst i) (Fin r)), (zmul_comm (snd i) (Fin r)).
    replace (Fin (q * r)) with (zmul (Fin r) (Fin q))
      by (rewrite zmul_fin; f_equal; lia).
    apply (zmul_mono_lub i (Fin r) q Hq).
Qed.

Lemma imul_lb (i j : Itv) (L : zinf) :
  ~ isbot i -> ~ isbot j ->
  (forall q r, igam i q -> igam j r -> zle L (Fin (q * r))) ->
  zle L (fst (imul i j)).
Proof.
  intros Hi Hj H. unfold imul, zmin4; cbn [fst snd].
  assert (Hkey : forall e, (e = fst i \/ e = snd i) ->
            forall r, igam j r -> zle L (zmul e (Fin r))).
  { intros e He r Hr.
    assert (Hq : forall q, igam i q -> zle L (zmul (Fin r) (Fin q))).
    { intros q Hq. rewrite zmul_fin.
      replace (r * q) with (q * r) by lia. now apply H. }
    pose proof (zmul_glb i (Fin r) L Hi Hq) as Hgl.
    destruct He as [He|He]; subst e;
      rewrite zmul_comm;
      [ eapply zle_trans; [exact Hgl | apply zmin_le_l]
      | eapply zle_trans; [exact Hgl | apply zmin_le_r] ]. }
  apply zmin_glb.
  - apply zmul_glb; [exact Hj | apply Hkey; now left].
  - apply zmul_glb; [exact Hj | apply Hkey; now right].
Qed.

Lemma imul_ub (i j : Itv) (U : zinf) :
  ~ isbot i -> ~ isbot j ->
  (forall q r, igam i q -> igam j r -> zle (Fin (q * r)) U) ->
  zle (snd (imul i j)) U.
Proof.
  intros Hi Hj H. unfold imul, zmax4; cbn [fst snd].
  assert (Hkey : forall e, (e = fst i \/ e = snd i) ->
            forall r, igam j r -> zle (zmul e (Fin r)) U).
  { intros e He r Hr.
    assert (Hq : forall q, igam i q -> zle (zmul (Fin r) (Fin q)) U).
    { intros q Hq. rewrite zmul_fin.
      replace (r * q) with (q * r) by lia. now apply H. }
    pose proof (zmul_lub i (Fin r) U Hi Hq) as Hlu.
    destruct He as [He|He]; subst e;
      rewrite zmul_comm;
      [ eapply zle_trans; [apply zmax_ge_l | exact Hlu]
      | eapply zle_trans; [apply zmax_ge_r | exact Hlu] ]. }
  apply zmax_lub.
  - apply zmul_lub; [exact Hj | apply Hkey; now left].
  - apply zmul_lub; [exact Hj | apply Hkey; now right].
Qed.

(** *** Removing zero from the bounds *)

Definition ineqzero (i : Itv) : Itv :=
  (cond (fst i = Fin 0) (Fin 1) (fst i), cond (snd i = Fin 0) (Fin (-1)) (snd i)).

(** *** The best abstraction of a set of integers *)

Lemma alphai_best_bounds (S : PZ) (k : Itv) :
  (forall v, S v -> igam k v) ->
  (~ isbot k -> forall L, (forall v, S v -> zle L (Fin v)) -> zle L (fst k)) ->
  (~ isbot k -> forall U, (forall v, S v -> zle (Fin v) U) -> zle (snd k) U) ->
  peq (P := ILat) (alphai S) k.
Proof.
  intros Hsound HL HU. split.
  - apply Galois_i_adj. intros v Hv. apply Hsound, Hv.
  - destruct (classic (isbot k)) as [Hb|Hb]; [now left|].
    right. split.
    + apply HL; auto. intros v Hv.
      apply (proj1 (zinfimum_spec _)). now exists v.
    + apply HU; auto. intros v Hv.
      apply (proj1 (zsup_spec _)). now exists v.
Qed.

Lemma alphai_exact (S : PZ) (k : Itv) :
  (forall v, igam k v <-> S v) -> peq (P := ILat) (alphai S) k.
Proof.
  intros H. apply alphai_best_bounds.
  - intros v Hv. now apply H.
  - intros Hb L HLb. apply (ibound_lb k L Hb). intros v Hv. apply HLb, H, Hv.
  - intros Hb U HUb. apply (ibound_ub k U Hb). intros v Hv. apply HUb, H, Hv.
Qed.

(** [CLAIM 13] The interval operations of Figure 1-II compute the smallest
    interval containing all the results of the corresponding operation on the
    elements of the (non-empty) input intervals. *)
Theorem interval_arith_best (i j : Itv) :
  ~ isbot i -> ~ isbot j ->
  peq (P := ILat) (alphai (fun v => exists q, igam i q /\ v = - q)) (ineg i) /\
  peq (P := ILat)
      (alphai (fun v => exists q r, igam i q /\ igam j r /\ v = q + r)) (iadd i j) /\
  peq (P := ILat)
      (alphai (fun v => exists q r, igam i q /\ igam j r /\ v = q - r)) (isub i j) /\
  peq (P := ILat)
      (alphai (fun v => exists q r, igam i q /\ igam j r /\ v = q * r)) (imul i j) /\
  peq (P := ILat) (alphai (fun v => igam i v /\ v <> 0)) (ineqzero i).
Proof.
  intros Hi Hj. split; [| split; [| split; [| split]]].
  - apply alphai_exact. intros v. rewrite igam_ineg. split.
    + intros H. exists (- v). split; [exact H | lia].
    + intros [q [Hq Hv]]. subst v. now rewrite Z.opp_involutive.
  - apply alphai_exact. intros v. now apply iadd_exact.
  - apply alphai_exact. intros v. now apply isub_exact.
  - apply alphai_best_bounds.
    + intros v [q [r [Hq [Hr Hv]]]]. subst v. now apply imul_sound.
    + intros _ L HL. apply imul_lb; auto.
      intros q r Hq Hr. apply HL. exists q, r. auto.
    + intros _ U HU. apply imul_ub; auto.
      intros q r Hq Hr. apply HU. exists q, r. auto.
  - (* neqzero *)
    apply alphai_best_bounds.
    + intros v [Hv Hv0]. unfold ineqzero, igam; cbn [fst snd]. split.
      * destruct (classic (fst i = Fin 0)) as [E|E].
        -- rewrite cond_true by exact E. simpl.
           destruct Hv as [Hv1 _]. rewrite E in Hv1. simpl in Hv1. lia.
        -- rewrite cond_false by exact E. apply Hv.
      * destruct (classic (snd i = Fin 0)) as [E|E].
        -- rewrite cond_true by exact E. simpl.
           destruct Hv as [_ Hv2]. rewrite E in Hv2. simpl in Hv2. lia.
        -- rewrite cond_false by exact E. apply Hv.
    + intros Hnb L HL. unfold ineqzero; cbn [fst snd].
      destruct (classic (fst i = Fin 0)) as [E|E].
      * rewrite cond_true by exact E.
        destruct (notbot_inv _ Hnb) as [H1 _].
        unfold ineqzero in H1; cbn [fst snd] in H1. rewrite cond_true in H1 by exact E.
        assert (Hd : snd i <> Fin 0).
        { intros Hd0. rewrite cond_true in H1 by exact Hd0. simpl in H1; lia. }
        rewrite cond_false in H1 by exact Hd.
        apply HL. split; [| lia]. split; [rewrite E; simpl; lia | exact H1].
      * rewrite cond_false by exact E.
        apply (ibound_lb i L Hi). intros v Hv.
        destruct (Z.eq_dec v 0) as [Hv0|Hv0]; [| apply HL; auto].
        subst v. destruct (fst i) as [|s|] eqn:Ef.
        -- assert (Him : igam i (-1)).
           { destruct Hv as [_ Hv2]. split; [rewrite Ef; exact I|].
             simpl in Hv2 |- *. destruct (snd i); simpl in *; auto; lia. }
           assert (Hne : (-1) <> 0) by lia.
           eapply zle_trans; [apply (HL (-1) (conj Him Hne)) | simpl; lia].
        -- assert (Him : igam i s) by (apply igam_fst; auto).
           assert (Hs : s <> 0) by congruence.
           eapply zle_trans; [apply (HL s (conj Him Hs)) |].
           destruct Hv as [Hv1 _]. rewrite Ef in Hv1. exact Hv1.
        -- destruct Hv as [Hv1 _]. rewrite Ef in Hv1. destruct Hv1.
    + intros Hnb U HU. unfold ineqzero; cbn [fst snd].
      destruct (classic (snd i = Fin 0)) as [E|E].
      * rewrite cond_true by exact E.
        destruct (notbot_inv _ Hnb) as [H1 _].
        unfold ineqzero in H1; cbn [fst snd] in H1.
        rewrite (cond_true (snd i = Fin 0) (Fin (-1)) (snd i) E) in H1.
        assert (Hc : fst i <> Fin 0).
        { intros Hc0. rewrite cond_true in H1 by exact Hc0. simpl in H1; lia. }
        rewrite cond_false in H1 by exact Hc.
        apply HU. split; [| lia]. split; [exact H1 | rewrite E; simpl; lia].
      * rewrite cond_false by exact E.
        apply (ibound_ub i U Hi). intros v Hv.
        destruct (Z.eq_dec v 0) as [Hv0|Hv0]; [| apply HU; auto].
        subst v. destruct (snd i) as [|u|] eqn:Ef.
        -- destruct Hv as [_ Hv2]. rewrite Ef in Hv2. destruct Hv2.
        -- assert (Him : igam i u) by (apply igam_snd; auto).
           assert (Hs : u <> 0) by congruence.
           eapply zle_trans; [| apply (HU u (conj Him Hs))].
           destruct Hv as [_ Hv2]. rewrite Ef in Hv2. exact Hv2.
        -- assert (Him : igam i 1).
           { destruct Hv as [Hv1 _]. split; [| rewrite Ef; exact I].
             simpl in Hv1 |- *. destruct (fst i); simpl in *; auto; lia. }
           assert (Hne : 1 <> 0) by lia.
           eapply zle_trans; [| apply (HU 1 (conj Him Hne))]. simpl; lia.
Qed.

(** ** Part 7: the best interval propagator and bounds(Z) consistency *)

Definition isem_best (c : constr) : IDom -> IDom :=
  fun d => alphaI (xsem c (gammaI d)).

(** The set of values taken by [x] in the solutions of [c] inside [d]. *)
Definition solset (c : constr) (d : IDom) (x : V) : PZ :=
  fun v => exists a : Asn, ((forall y, igam (d y) (a y)) /\ rel c a) /\ a x = v.

Lemma isem_best_char (c : constr) (d : IDom) (x : V) :
  isem_best c d x = alphai (solset c d x).
Proof. reflexivity. Qed.

Lemma solset_igam (c : constr) (d : IDom) (x : V) (v : Z) :
  solset c d x v -> igam (isem_best c d x) v.
Proof. intros H. rewrite isem_best_char. now apply igam_alphai. Qed.

Lemma zinf_finite (a b : Z) (z : zinf) :
  zle (Fin a) z -> zle z (Fin b) -> exists w, z = Fin w.
Proof. destruct z as [|w|]; simpl; try contradiction. intros. now exists w. Qed.

(** When the lower bound of the best abstraction is finite it is attained. *)
Lemma alphai_fst_attained (S : PZ) (w : Z) :
  (exists v, S v) -> fst (alphai S) = Fin w -> S w.
Proof.
  intros Hne Hw.
  assert (Hlb : forall v, S v -> w <= v).
  { intros v Hv. pose proof (proj1 (zinfimum_spec
      (fun x => exists u, S u /\ x = Fin u)) (Fin v) (ex_intro _ v (conj Hv eq_refl))) as H.
    unfold alphai in Hw; cbn [fst snd] in Hw. rewrite Hw in H. exact H. }
  destruct (Zmin_exists S w Hlb Hne) as [m [Hm Hmin]].
  assert (Hle : zle (Fin m) (fst (alphai S))).
  { unfold alphai; cbn [fst snd]. apply (proj2 (zinfimum_spec _)).
    intros z [u [Hu Hz]]. subst z. simpl. now apply Hmin. }
  rewrite Hw in Hle. simpl in Hle.
  replace w with m by (specialize (Hlb m Hm); lia). exact Hm.
Qed.

Lemma alphai_snd_attained (S : PZ) (w : Z) :
  (exists v, S v) -> snd (alphai S) = Fin w -> S w.
Proof.
  intros Hne Hw.
  assert (Hub : forall v, S v -> v <= w).
  { intros v Hv. pose proof (proj1 (zsup_spec
      (fun x => exists u, S u /\ x = Fin u)) (Fin v) (ex_intro _ v (conj Hv eq_refl))) as H.
    unfold alphai in Hw; cbn [fst snd] in Hw. rewrite Hw in H. exact H. }
  destruct (Zmax_exists S w Hub Hne) as [m [Hm Hmax]].
  assert (Hle : zle (snd (alphai S)) (Fin m)).
  { unfold alphai; cbn [fst snd]. apply (proj2 (zsup_spec _)).
    intros z [u [Hu Hz]]. subst z. simpl. now apply Hmax. }
  rewrite Hw in Hle. simpl in Hle.
  replace w with m by (specialize (Hub m Hm); lia). exact Hm.
Qed.

(** Pointwise consequences of an equality in the quotient lattice I. *)
Lemma peq_IDom_pointwise (d d' : IDom) :
  peq (P := IDom) d d' -> ~ isbotI d -> forall x, d x = d' x.
Proof.
  intros [H1 H2] Hnb.
  assert (Hnb' : ~ isbotI d').
  { intros [y Hy]. apply Hnb. exists y.
    destruct H1 as [Hb|H1]; [contradiction|].
    apply (isbot_mono (d y) (d' y)); [apply ile_gam, H1 | exact Hy]. }
  intros x. destruct H1 as [Hb|H1]; [contradiction|].
  destruct H2 as [Hb|H2]; [contradiction|].
  apply ipre_antisym.
  - destruct (H1 x) as [Hb|Hp]; [| exact Hp].
    exfalso. apply Hnb. now exists x.
  - destruct (H2 x) as [Hb|Hp]; [| exact Hp].
    exfalso. apply Hnb'. now exists x.
Qed.

Definition finite_bounds (d : IDom) : Prop :=
  forall x, (exists a, fst (d x) = Fin a) /\ (exists b, snd (d x) = Fin b).

(** Bounds(Z) consistency, as defined in the paper. *)
Definition bzc (c : constr) (p : IDom -> IDom) : Prop :=
  forall d, finite_bounds d -> ~ isbotI (p d) ->
  forall (x : V) (w : Z), (fst (p d x) = Fin w \/ snd (p d x) = Fin w) ->
  exists a : Asn, rel c a /\ a x = w /\ (forall y, igam (p d y) (a y)).

(** [CLAIM 12] A sound and reductive propagator enforces bounds(Z) consistency
    iff it coincides with the best interval propagator on the domain functions
    with finite bounds. *)
Theorem bzc_iff_best (c : constr) (p : IDom -> IDom) :
  sound GalI (xsem c) p -> reductive (P := IDom) p ->
  (bzc c p <->
   forall d, finite_bounds d -> peq (P := IDom) (p d) (isem_best c d)).
Proof.
  intros Hsound Hred. split.
  - (* bounds(Z) consistency implies bestness on finite domains *)
    intros Hbzc d Hfin. split; [| apply (Hsound d)].
    destruct (classic (isbotI (p d))) as [Hb|Hb]; [now left|].
    right. intros x.
    (* [p d] is below [d] and [d] has finite bounds *)
    assert (Hpd : forall y, ile (p d y) (d y)).
    { destruct (Hred d) as [Hc|Hc]; [contradiction | exact Hc]. }
    assert (Hpre : forall y, ipre (p d y) (d y)).
    { intros y. destruct (Hpd y) as [Hc|Hc]; [| exact Hc].
      exfalso. apply Hb. now exists y. }
    assert (Hnby : forall y, ~ isbot (p d y)) by (intros y Hy; apply Hb; now exists y).
    assert (Hfinp : forall y, (exists w, fst (p d y) = Fin w) /\
                              (exists w, snd (p d y) = Fin w)).
    { intros y. destruct (Hfin y) as [[a Ha] [b Hb']].
      destruct (notbot_inv _ (Hnby y)) as [Hle _].
      destruct (Hpre y) as [Hp1 Hp2]. rewrite Ha in Hp1. rewrite Hb' in Hp2.
      split.
      - apply (zinf_finite a b); [exact Hp1 | eapply zle_trans; eauto].
      - apply (zinf_finite a b); [eapply zle_trans; eauto | exact Hp2]. }
    (* each bound of [p d x] is realized by a solution *)
    right. split.
    + destruct (proj1 (Hfinp x)) as [w Hw].
      destruct (Hbzc d Hfin Hb x w (or_introl Hw)) as [a [Hrel [Hax Hin]]].
      assert (Hsol : solset c d x w).
      { exists a. split; [split; [| exact Hrel] | exact Hax].
        intros y. apply (proj1 (ile_gam (p d y) (d y)) (Hpd y)). apply Hin. }
      rewrite Hw, isem_best_char.
      exact (proj1 (igam_alphai (solset c d x) w Hsol)).
    + destruct (proj2 (Hfinp x)) as [w Hw].
      destruct (Hbzc d Hfin Hb x w (or_intror Hw)) as [a [Hrel [Hax Hin]]].
      assert (Hsol : solset c d x w).
      { exists a. split; [split; [| exact Hrel] | exact Hax].
        intros y. apply (proj1 (ile_gam (p d y) (d y)) (Hpd y)). apply Hin. }
      rewrite Hw, isem_best_char.
      exact (proj2 (igam_alphai (solset c d x) w Hsol)).
  - (* bestness on finite domains implies bounds(Z) consistency *)
    intros Hbest d Hfin Hnb x w Hw.
    pose proof (peq_IDom_pointwise _ _ (Hbest d Hfin) Hnb) as Hpt.
    assert (Hne : exists v, solset c d x v).
    { apply NNPP. intros Hemp.
      apply (Hnb). exists x. rewrite Hpt. rewrite isem_best_char.
      apply isbot_alphai. exact Hemp. }
    assert (Hsol : solset c d x w).
    { rewrite Hpt in Hw. rewrite isem_best_char in Hw. destruct Hw as [Hw|Hw].
      - now apply alphai_fst_attained.
      - now apply alphai_snd_attained. }
    destruct Hsol as [a [[Hdom Hrel] Hax]].
    exists a. split; [exact Hrel | split; [exact Hax|]].
    intros y. rewrite Hpt. apply solset_igam. exists a. split; auto.
Qed.

(** ** Part 8: propagators on domain functions *)

Definition upd (d : IDom) (x : V) (i : Itv) : IDom :=
  fun y => if Veq_dec x y then i else d y.

Lemma upd_eq (d : IDom) (x : V) (i : Itv) : upd d x i x = i.
Proof. unfold upd. destruct (Veq_dec x x); congruence. Qed.

Lemma upd_neq (d : IDom) (x : V) (i : Itv) (y : V) : x <> y -> upd d x i y = d y.
Proof. intros H. unfold upd. destruct (Veq_dec x y); congruence. Qed.

(** The paper's assignment [d(x) <- E], which returns immediately when the
    updated interval becomes empty. *)
Definition seqset (x : V) (e : IDom -> Itv) (k : IDom -> IDom) : IDom -> IDom :=
  fun d => let d' := upd d x (imeet (d x) (e d)) in
           cond (isbot (d' x)) d' (k d').

(** Pointwise reductivity: a propagator only shrinks each interval. *)
Definition pw_red (p : IDom -> IDom) : Prop := forall d u, ile (p d u) (d u).

Lemma pw_red_id : pw_red (fun d => d).
Proof. intros d u. apply ile_refl. Qed.

Lemma pw_red_seqset (x : V) (e : IDom -> Itv) (k : IDom -> IDom) :
  pw_red k -> pw_red (seqset x e k).
Proof.
  intros Hk d u. unfold seqset.
  destruct (classic (isbot (upd d x (imeet (d x) (e d)) x))) as [Hb|Hb].
  - rewrite cond_true by exact Hb.
    destruct (Veq_dec x u) as [E|E].
    + subst u. rewrite upd_eq. apply imeet_le_l.
    + rewrite upd_neq by exact E. apply ile_refl.
  - rewrite cond_false by exact Hb.
    eapply ile_trans; [apply Hk|].
    destruct (Veq_dec x u) as [E|E].
    + subst u. rewrite upd_eq. apply imeet_le_l.
    + rewrite upd_neq by exact E. apply ile_refl.
Qed.

Lemma pw_red_isbotI (p : IDom -> IDom) (d : IDom) :
  pw_red p -> isbotI d -> isbotI (p d).
Proof.
  intros Hp [u Hu]. exists u.
  apply (isbot_mono (p d u) (d u)); [apply ile_gam, Hp | exact Hu].
Qed.

(** *** Choice of a witness inside a non-empty interval *)

Definition pick (i : Itv) : Z :=
  match excluded_middle_informative (exists v, igam i v) with
  | left H => proj1_sig (constructive_indefinite_description _ H)
  | right _ => 0
  end.

Lemma pick_spec (i : Itv) : ~ isbot i -> igam i (pick i).
Proof.
  intros Hnb. unfold pick.
  destruct (excluded_middle_informative (exists v, igam i v)) as [H|H].
  - apply (proj2_sig (constructive_indefinite_description _ H)).
  - exfalso. apply Hnb, isbot_iff, H.
Qed.

(** An assignment prescribing the values of [x], [y], [z] and picking an
    arbitrary value inside [d u] for the other variables. *)
Definition asn3 (d : IDom) (x y z : V) (vx vy vz : Z) : Asn :=
  fun u => if Veq_dec u x then vx
           else if Veq_dec u y then vy
           else if Veq_dec u z then vz
           else pick (d u).

Lemma asn3_x d x y z vx vy vz : asn3 d x y z vx vy vz x = vx.
Proof. unfold asn3. destruct (Veq_dec x x); congruence. Qed.

Lemma asn3_y d x y z vx vy vz : y <> x -> asn3 d x y z vx vy vz y = vy.
Proof.
  intros H. unfold asn3. destruct (Veq_dec y x); [congruence|].
  destruct (Veq_dec y y); congruence.
Qed.

Lemma asn3_z d x y z vx vy vz : z <> x -> z <> y -> asn3 d x y z vx vy vz z = vz.
Proof.
  intros H1 H2. unfold asn3. destruct (Veq_dec z x); [congruence|].
  destruct (Veq_dec z y); [congruence|]. destruct (Veq_dec z z); congruence.
Qed.

Lemma asn3_dom (d : IDom) (x y z : V) (vx vy vz : Z) :
  (forall u, ~ isbot (d u)) ->
  igam (d x) vx -> igam (d y) vy -> igam (d z) vz ->
  forall u, igam (d u) (asn3 d x y z vx vy vz u).
Proof.
  intros Hnb Hx Hy Hz u. unfold asn3.
  destruct (Veq_dec u x) as [E|E]; [subst u; exact Hx|].
  destruct (Veq_dec u y) as [E'|E']; [subst u; exact Hy|].
  destruct (Veq_dec u z) as [E''|E'']; [subst u; exact Hz|].
  apply pick_spec, Hnb.
Qed.

(** *** Tools to establish bestness *)

Lemma peq_pointwise (d d' : IDom) :
  (forall x, peq (P := ILat) (d x) (d' x)) -> peq (P := IDom) d d'.
Proof. intros H. split; right; intros x; apply H. Qed.

Lemma peq_bot (d d' : IDom) : isbotI d -> isbotI d' -> peq (P := IDom) d d'.
Proof. intros H1 H2. split; now left. Qed.

Lemma best_via_gam (c : constr) (d dp : IDom) :
  (forall w v, igam (dp w) v <-> solset c d w v) ->
  peq (P := IDom) dp (isem_best c d).
Proof.
  intros H. apply peq_pointwise. intros w. rewrite isem_best_char.
  apply peq_sym. apply alphai_exact. apply H.
Qed.

Lemma isbotI_best (c : constr) (d : IDom) :
  isbotI d -> isbotI (isem_best c d).
Proof.
  intros [u Hu]. exists u. rewrite isem_best_char. apply isbot_alphai.
  intros [v [a [[Hdom _] _]]]. apply (proj1 (isbot_iff (d u)) Hu).
  exists (a u). apply Hdom.
Qed.

(** If some variable has no support, the whole best abstraction is bottom. *)
Lemma isbotI_best_var (c : constr) (d : IDom) (x0 : V) :
  (forall v, ~ solset c d x0 v) -> isbotI (isem_best c d).
Proof.
  intros H. exists x0. rewrite isem_best_char. apply isbot_alphai.
  intros [v Hv]. exact (H v Hv).
Qed.

Lemma alphai_ext (S S' : PZ) :
  (forall v, S v <-> S' v) -> peq (P := ILat) (alphai S) (alphai S').
Proof.
  intros H. split; apply Galois_i_adj; intros v Hv; apply igam_alphai, H, Hv.
Qed.

Lemma isem_best_ext (c c' : constr) (d : IDom) :
  (forall a, rel c a <-> rel c' a) ->
  peq (P := IDom) (isem_best c d) (isem_best c' d).
Proof.
  intros H. apply peq_pointwise. intros w.
  rewrite !isem_best_char. apply alphai_ext. intros v. unfold solset.
  split; intros [a [[Hdom Hr] Ha]]; exists a; split; auto; split; auto;
    now apply H.
Qed.

(** *** Addition and subtraction propagators (Figure 1-III) *)

Definition isem_add (x y z : V) : IDom -> IDom :=
  seqset x (fun d => iadd (d y) (d z))
    (seqset y (fun d => isub (d x) (d z))
      (seqset z (fun d => isub (d x) (d y)) (fun d => d))).

Definition isem_sub (x y z : V) : IDom -> IDom := isem_add y x z.

Lemma pw_red_add (x y z : V) : pw_red (isem_add x y z).
Proof.
  unfold isem_add. apply pw_red_seqset, pw_red_seqset, pw_red_seqset, pw_red_id.
Qed.

Lemma seqset_bot (x : V) (e : IDom -> Itv) (k : IDom -> IDom) (d : IDom) :
  isbot (imeet (d x) (e d)) -> seqset x e k d = upd d x (imeet (d x) (e d)).
Proof. intros H. unfold seqset. rewrite cond_true; [reflexivity|]. now rewrite upd_eq. Qed.

Lemma seqset_nobot (x : V) (e : IDom -> Itv) (k : IDom -> IDom) (d : IDom) :
  ~ isbot (imeet (d x) (e d)) ->
  seqset x e k d = k (upd d x (imeet (d x) (e d))).
Proof. intros H. unfold seqset. rewrite cond_false; [reflexivity|]. now rewrite upd_eq. Qed.

Definition aupd (a : Asn) (w : V) (v : Z) : Asn :=
  fun u => if Veq_dec u w then v else a u.

Lemma aupd_eq a w v : aupd a w v w = v.
Proof. unfold aupd. destruct (Veq_dec w w); congruence. Qed.

Lemma aupd_neq a w v u : u <> w -> aupd a w v u = a u.
Proof. intros H. unfold aupd. destruct (Veq_dec u w); congruence. Qed.

(** [CLAIM 14] The propagators of Figure 1-III for addition and subtraction
    are the best interval propagators. *)
Theorem add_best (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (isem_add x y z d) (isem_best (mkC x y z OAdd) d).
Proof.
  intros Hxy Hxz Hyz.
  destruct (classic (isbotI d)) as [Hbd|Hbd].
  { apply peq_bot; [apply pw_red_isbotI; [apply pw_red_add | exact Hbd]
                   | now apply isbotI_best]. }
  assert (Hnb : forall u, ~ isbot (d u)) by (intros u Hu; apply Hbd; now exists u).
  set (A1 := imeet (d x) (iadd (d y) (d z))).
  set (A2 := imeet (d y) (isub A1 (d z))).
  set (A3 := imeet (d z) (isub A1 A2)).
  set (c := mkC x y z OAdd).
  (* soundness of each refinement step *)
  assert (SX : forall (a : Asn), (forall u, igam (d u) (a u)) ->
               a x = a y + a z -> igam A1 (a x)).
  { intros a Hdom Hr. apply igam_imeet. split; [apply Hdom|].
    rewrite Hr. apply iadd_sound; apply Hdom. }
  assert (SY : forall (a : Asn), (forall u, igam (d u) (a u)) ->
               a x = a y + a z -> igam A2 (a y)).
  { intros a Hdom Hr. apply igam_imeet. split; [apply Hdom|].
    replace (a y) with (a x - a z) by lia.
    apply isub_sound; [now apply SX | apply Hdom]. }
  assert (SZ : forall (a : Asn), (forall u, igam (d u) (a u)) ->
               a x = a y + a z -> igam A3 (a z)).
  { intros a Hdom Hr. apply igam_imeet. split; [apply Hdom|].
    replace (a z) with (a x - a y) by lia.
    apply isub_sound; [now apply SX | now apply SY]. }
  (* the three failure cases *)
  destruct (classic (isbot A1)) as [HA1|HA1].
  { assert (E : isem_add x y z d = upd d x A1) by (apply seqset_bot; exact HA1).
    apply peq_bot.
    - exists x. rewrite E, upd_eq. exact HA1.
    - apply (isbotI_best_var c d x). intros v [a [[Hdom Hr] Ha]].
      apply (proj1 (isbot_iff A1) HA1). exists v. rewrite <- Ha.
      now apply SX. }
  set (d1 := upd d x A1).
  assert (Hd1x : d1 x = A1) by apply upd_eq.
  assert (Hd1y : d1 y = d y) by (apply upd_neq; exact Hxy).
  assert (Hd1z : d1 z = d z) by (apply upd_neq; exact Hxz).
  assert (HE2 : imeet (d1 y) (isub (d1 x) (d1 z)) = A2).
  { rewrite Hd1x, Hd1y, Hd1z. reflexivity. }
  assert (Estep1 : isem_add x y z d =
                   seqset y (fun dd => isub (dd x) (dd z))
                           (seqset z (fun dd => isub (dd x) (dd y)) (fun dd => dd)) d1).
  { unfold isem_add. apply seqset_nobot. exact HA1. }
  destruct (classic (isbot A2)) as [HA2|HA2].
  { assert (E : isem_add x y z d = upd d1 y A2).
    { rewrite Estep1, (seqset_bot y (fun dd => isub (dd x) (dd z)) _ d1)
        by (rewrite HE2; exact HA2). now rewrite HE2. }
    apply peq_bot.
    - exists y. rewrite E, upd_eq. exact HA2.
    - apply (isbotI_best_var c d y). intros v [a [[Hdom Hr] Ha]].
      apply (proj1 (isbot_iff A2) HA2). exists v. rewrite <- Ha.
      now apply SY. }
  set (d2 := upd d1 y A2).
  assert (Hd2x : d2 x = A1).
  { unfold d2. rewrite upd_neq by (intros E; apply Hxy; congruence). exact Hd1x. }
  assert (Hd2y : d2 y = A2) by apply upd_eq.
  assert (Hd2z : d2 z = d z).
  { unfold d2. rewrite upd_neq by exact Hyz. exact Hd1z. }
  assert (HE3 : imeet (d2 z) (isub (d2 x) (d2 y)) = A3).
  { rewrite Hd2x, Hd2y, Hd2z. reflexivity. }
  assert (Estep2 : isem_add x y z d = upd d2 z A3).
  { rewrite Estep1, (seqset_nobot y (fun dd => isub (dd x) (dd z)) _ d1)
      by (rewrite HE2; exact HA2).
    rewrite HE2. fold d2.
    destruct (classic (isbot A3)) as [HA3|HA3].
    - rewrite (seqset_bot z (fun dd => isub (dd x) (dd y)) _ d2)
        by (rewrite HE3; exact HA3). now rewrite HE3.
    - rewrite (seqset_nobot z (fun dd => isub (dd x) (dd y)) _ d2)
        by (rewrite HE3; exact HA3). now rewrite HE3. }
  set (d3 := upd d2 z A3).
  assert (Hd3x : d3 x = A1).
  { unfold d3. rewrite upd_neq by (intros E; apply Hxz; congruence). exact Hd2x. }
  assert (Hd3y : d3 y = A2).
  { unfold d3. rewrite upd_neq by (intros E; apply Hyz; congruence). exact Hd2y. }
  assert (Hd3z : d3 z = A3) by apply upd_eq.
  assert (Hd3o : forall u, u <> x -> u <> y -> u <> z -> d3 u = d u).
  { intros u H1 H2 H3. unfold d3, d2, d1.
    rewrite upd_neq by congruence. rewrite upd_neq by congruence.
    rewrite upd_neq by congruence. reflexivity. }
  destruct (classic (isbot A3)) as [HA3|HA3].
  { apply peq_bot.
    - exists z. rewrite Estep2. fold d3. rewrite Hd3z. exact HA3.
    - apply (isbotI_best_var c d z). intros v [a [[Hdom Hr] Ha]].
      apply (proj1 (isbot_iff A3) HA3). exists v. rewrite <- Ha.
      now apply SZ. }
  (* the interesting case: all three refinements are non-empty *)
  assert (HA1x : forall v, igam A1 v -> igam (d x) v).
  { intros v Hv. apply igam_imeet in Hv. tauto. }
  assert (HA2y : forall v, igam A2 v -> igam (d y) v).
  { intros v Hv. apply igam_imeet in Hv. tauto. }
  assert (HA3z : forall v, igam A3 v -> igam (d z) v).
  { intros v Hv. apply igam_imeet in Hv. tauto. }
  rewrite Estep2. fold d3. apply (best_via_gam c d d3).
  intros w v. split.
  - (* completeness: every value left is supported *)
    intros Hv.
    destruct (Veq_dec w x) as [Ew|Ew].
    { subst w. rewrite Hd3x in Hv. apply igam_imeet in Hv.
      destruct Hv as [Hvx Hvsum].
      apply (proj1 (iadd_exact (d y) (d z) v (Hnb y) (Hnb z))) in Hvsum.
      destruct Hvsum as [q [r [Hq [Hr Hv]]]].
      exists (asn3 d x y z v q r). split; [split|].
      - apply asn3_dom; auto.
      - unfold rel, c; cbn [cx cy cz cop].
        rewrite asn3_x, asn3_y, asn3_z by auto. exact Hv.
      - apply asn3_x. }
    destruct (Veq_dec w y) as [Ey|Ey].
    { subst w. rewrite Hd3y in Hv. apply igam_imeet in Hv.
      destruct Hv as [Hvy Hvsub].
      apply (proj1 (isub_exact A1 (d z) v HA1 (Hnb z))) in Hvsub.
      destruct Hvsub as [q [r [Hq [Hr Hv]]]].
      exists (asn3 d x y z q v r). split; [split|].
      - apply asn3_dom; auto.
      - unfold rel, c; cbn [cx cy cz cop].
        rewrite asn3_x, asn3_y, asn3_z by auto. lia.
      - apply asn3_y; auto. }
    destruct (Veq_dec w z) as [Ez|Ez].
    { subst w. rewrite Hd3z in Hv. apply igam_imeet in Hv.
      destruct Hv as [Hvz Hvsub].
      apply (proj1 (isub_exact A1 A2 v HA1 HA2)) in Hvsub.
      destruct Hvsub as [q [r [Hq [Hr Hv]]]].
      exists (asn3 d x y z q r v). split; [split|].
      - apply asn3_dom; auto.
      - unfold rel, c; cbn [cx cy cz cop].
        rewrite asn3_x, asn3_y, asn3_z by auto. lia.
      - apply asn3_z; auto. }
    (* a variable not occurring in the constraint *)
    rewrite Hd3o in Hv by auto.
    destruct (notbot_nonempty A1 HA1) as [v1 Hv1].
    assert (Hv1' : igam (iadd (d y) (d z)) v1)
      by (apply igam_imeet in Hv1; tauto).
    apply (proj1 (iadd_exact (d y) (d z) v1 (Hnb y) (Hnb z))) in Hv1'.
    destruct Hv1' as [q [r [Hq [Hr Hsum]]]].
    exists (aupd (asn3 d x y z v1 q r) w v). split; [split|].
    + intros u. destruct (Veq_dec u w) as [E|E].
      * subst u. rewrite aupd_eq. exact Hv.
      * rewrite aupd_neq by exact E. apply asn3_dom; auto.
    + unfold rel, c; cbn [cx cy cz cop].
      rewrite !aupd_neq by auto. rewrite asn3_x, asn3_y, asn3_z by auto. exact Hsum.
    + apply aupd_eq.
  - (* soundness *)
    intros [a [[Hdom Hr] Ha]].
    unfold rel, c in Hr; cbn [cx cy cz cop] in Hr.
    destruct (Veq_dec w x) as [Ew|Ew].
    { subst w. rewrite Hd3x, <- Ha. now apply SX. }
    destruct (Veq_dec w y) as [Ey|Ey].
    { subst w. rewrite Hd3y, <- Ha. now apply SY. }
    destruct (Veq_dec w z) as [Ez|Ez].
    { subst w. rewrite Hd3z, <- Ha. now apply SZ. }
    rewrite Hd3o by auto. rewrite <- Ha. apply Hdom.
Qed.

Theorem sub_best (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (isem_sub x y z d) (isem_best (mkC x y z OSub) d).
Proof.
  intros Hxy Hxz Hyz. unfold isem_sub.
  eapply peq_trans; [apply add_best; auto|].
  apply isem_best_ext. intros a. unfold rel; cbn [cx cy cz cop]. lia.
Qed.

(** ** Part 9: integer division *)

Lemma dfloor_lb (y z : Z) : 0 < z -> dfloor y z * z <= y.
Proof.
  intros H. unfold dfloor.
  assert (Hz : z <> 0) by lia.
  pose proof (Z.div_mod y z Hz) as Hd.
  pose proof (Z.mod_pos_bound y z H) as Hm.
  rewrite Z.mul_comm. lia.
Qed.

Lemma dfloor_ub (y z : Z) : 0 < z -> y < (dfloor y z + 1) * z.
Proof.
  intros H. unfold dfloor.
  assert (Hz : z <> 0) by lia.
  pose proof (Z.div_mod y z Hz) as Hd.
  pose proof (Z.mod_pos_bound y z H) as Hm.
  replace ((y / z + 1) * z) with (z * (y / z) + z) by ring. lia.
Qed.

Lemma dfloor_unique (x y z : Z) :
  0 < z -> x * z <= y -> y < (x + 1) * z -> x = dfloor y z.
Proof.
  intros Hz H1 H2. unfold dfloor.
  assert (Ha : x <= y / z)
    by (apply Z.div_le_lower_bound; [lia | rewrite Z.mul_comm; lia]).
  assert (Hb : y / z < x + 1)
    by (apply Z.div_lt_upper_bound; [lia | rewrite Z.mul_comm; lia]).
  lia.
Qed.

(** The key characterization of the floor division with a positive divisor. *)
Lemma dfloor_char (x y z : Z) :
  0 < z -> (x = dfloor y z <-> (x * z <= y /\ y < (x + 1) * z)).
Proof.
  intros Hz. split.
  - intros E. subst x. split; [now apply dfloor_lb | now apply dfloor_ub].
  - intros [H1 H2]. now apply dfloor_unique.
Qed.

Lemma dfloor_mono (y y' z : Z) : 0 < z -> y <= y' -> dfloor y z <= dfloor y' z.
Proof. intros. unfold dfloor. now apply Z.div_le_mono. Qed.

Lemma dceil_opp (y z : Z) : dceil y z = - dfloor (- y) z.
Proof. reflexivity. Qed.

(** [CLAIM 18] For a non-zero [z], [x = y * z] holds iff [y] is both the
    ceiling and the floor of [x / z]. *)
Theorem mul_iff_cdiv_fdiv (x y z : Z) :
  z <> 0 -> (x = y * z <-> (y = dceil x z /\ y = dfloor x z)).
Proof.
  intros Hz. split.
  - intros E. subst x. unfold dceil, dfloor. split.
    + replace (- (y * z)) with ((- y) * z) by ring.
      rewrite Z.div_mul by exact Hz. lia.
    + now rewrite Z.div_mul by exact Hz.
  - intros [Hc Hf]. unfold dceil, dfloor in *.
    pose proof (Z.div_mod x z Hz) as Hd.
    pose proof (Z.div_mod (- x) z Hz) as Hd'.
    assert (Hy : (- x) / z = - y) by lia.
    rewrite <- Hf in Hd. rewrite Hy in Hd'.
    assert (Hsum : x mod z + (- x) mod z = 0) by lia.
    destruct (Z_lt_le_dec 0 z) as [Hpos|Hneg].
    + pose proof (Z.mod_pos_bound x z Hpos).
      pose proof (Z.mod_pos_bound (- x) z Hpos). lia.
    + assert (Hlt : z < 0) by lia.
      pose proof (Z.mod_neg_bound x z Hlt).
      pose proof (Z.mod_neg_bound (- x) z Hlt). lia.
Qed.

(** *** Galois-style characterizations of the floor and ceiling divisions *)

Lemma dfloor_pos_bounds (a m : Z) :
  0 < m -> m * dfloor a m <= a /\ a < m * dfloor a m + m.
Proof.
  intros Hm. unfold dfloor. assert (Hz : m <> 0) by lia.
  pose proof (Z.div_mod a m Hz). pose proof (Z.mod_pos_bound a m Hm). lia.
Qed.

Lemma dfloor_neg_bounds (a m : Z) :
  m < 0 -> a <= m * dfloor a m /\ m * dfloor a m + m < a.
Proof.
  intros Hm. unfold dfloor. assert (Hz : m <> 0) by lia.
  pose proof (Z.div_mod a m Hz). pose proof (Z.mod_neg_bound a m Hm). lia.
Qed.

Lemma div_le_iff_pos (a m w : Z) : 0 < m -> (w <= dfloor a m <-> m * w <= a).
Proof.
  intros Hm. destruct (dfloor_pos_bounds a m Hm) as [H1 H2]. split; intros H; nia.
Qed.

Lemma div_le_iff_neg (a m w : Z) : m < 0 -> (w <= dfloor a m <-> a <= m * w).
Proof.
  intros Hm. destruct (dfloor_neg_bounds a m Hm) as [H1 H2]. split; intros H; nia.
Qed.

Lemma div_lt_iff_pos (a m w : Z) : 0 < m -> (dfloor a m < w <-> a < m * w).
Proof.
  intros Hm. pose proof (div_le_iff_pos a m w Hm). lia.
Qed.

Lemma div_lt_iff_neg (a m w : Z) : m < 0 -> (dfloor a m < w <-> m * w < a).
Proof.
  intros Hm. pose proof (div_le_iff_neg a m w Hm). lia.
Qed.

Lemma ceil_le_iff_neg (a m w : Z) : m < 0 -> (dceil a m <= w <-> m * w <= a).
Proof.
  intros Hm. unfold dceil.
  pose proof (div_le_iff_neg (- a) m (- w) Hm) as H.
  unfold dfloor in H. replace (m * - w) with (- (m * w)) in H by ring. lia.
Qed.

Lemma ceil_lt_iff_neg (a m w : Z) : m < 0 -> (w < dceil a m <-> a < m * w).
Proof.
  intros Hm. pose proof (ceil_le_iff_neg a m w Hm). lia.
Qed.

(** *** Computation rules for the floor division over Z^infinity *)

Lemma zfdiv_fin (a b : Z) : zfdiv (Fin a) (Fin b) = Fin (dfloor a b).
Proof. reflexivity. Qed.

Lemma zfdiv_NInf_pos (b : Z) : 0 < b -> zfdiv NInf (Fin b) = NInf.
Proof.
  intros H. unfold zfdiv. rewrite (proj2 (Z.ltb_lt 0 b) H). reflexivity.
Qed.

Lemma zfdiv_NInf_neg (b : Z) : b < 0 -> zfdiv NInf (Fin b) = PInf.
Proof.
  intros H. unfold zfdiv.
  replace (0 <? b) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma zfdiv_PInf_pos (b : Z) : 0 < b -> zfdiv PInf (Fin b) = PInf.
Proof.
  intros H. unfold zfdiv. rewrite (proj2 (Z.ltb_lt 0 b) H). reflexivity.
Qed.

Lemma zfdiv_PInf_neg (b : Z) : b < 0 -> zfdiv PInf (Fin b) = NInf.
Proof.
  intros H. unfold zfdiv.
  replace (0 <? b) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma zfdiv_by_PInf_neg (x : zinf) : ~ zle (Fin 0) x -> zfdiv x PInf = Fin (-1).
Proof.
  intros H. unfold zfdiv, zltb. rewrite (proj2 (zleb_false (Fin 0) x) H). reflexivity.
Qed.

Lemma zfdiv_by_PInf_nonneg (x : zinf) : zle (Fin 0) x -> zfdiv x PInf = Fin 0.
Proof.
  intros H. unfold zfdiv, zltb. rewrite (proj2 (zleb_true (Fin 0) x) H). reflexivity.
Qed.

Lemma zfdiv_by_NInf_pos (x : zinf) : ~ zle x (Fin 0) -> zfdiv x NInf = Fin (-1).
Proof.
  intros H. unfold zfdiv, zltb. rewrite (proj2 (zleb_false x (Fin 0)) H). reflexivity.
Qed.

Lemma zfdiv_by_NInf_nonpos (x : zinf) : zle x (Fin 0) -> zfdiv x NInf = Fin 0.
Proof.
  intros H. unfold zfdiv, zltb. rewrite (proj2 (zleb_true x (Fin 0)) H). reflexivity.
Qed.

Lemma zcdiv_fin (a b : Z) : zcdiv (Fin a) (Fin b) = Fin (dceil a b).
Proof. reflexivity. Qed.

Lemma zcdiv_NInf_neg (b : Z) : b < 0 -> zcdiv NInf (Fin b) = PInf.
Proof.
  intros H. unfold zcdiv. change (zneg NInf) with PInf.
  rewrite zfdiv_PInf_neg by exact H. reflexivity.
Qed.

Lemma zcdiv_PInf_neg (b : Z) : b < 0 -> zcdiv PInf (Fin b) = NInf.
Proof.
  intros H. unfold zcdiv. change (zneg PInf) with NInf.
  rewrite zfdiv_NInf_neg by exact H. reflexivity.
Qed.

Lemma zcdiv_by_NInf_neg (x : zinf) : ~ zle (Fin 0) x -> zcdiv x NInf = Fin 1.
Proof.
  intros H. unfold zcdiv. rewrite zfdiv_by_NInf_pos.
  - reflexivity.
  - intros Hc. apply H. destruct x as [|p|]; simpl in *; try tauto; lia.
Qed.

Lemma zcdiv_by_NInf_nonneg (x : zinf) : zle (Fin 0) x -> zcdiv x NInf = Fin 0.
Proof.
  intros H. unfold zcdiv. rewrite zfdiv_by_NInf_nonpos.
  - reflexivity.
  - destruct x as [|p|]; simpl in *; try tauto; lia.
Qed.

(** Monotonicity of the floor division in its numerator. *)
Lemma zfdiv_mono_num (a b : zinf) (z : Z) :
  0 < z -> zle a b -> zle (zfdiv a (Fin z)) (zfdiv b (Fin z)).
Proof.
  intros Hz Hab. destruct a as [|p|]; destruct b as [|t|]; simpl in Hab;
    try contradiction.
  - rewrite zfdiv_NInf_pos by lia. apply zle_NInf.
  - rewrite zfdiv_NInf_pos by lia. apply zle_NInf.
  - rewrite zfdiv_NInf_pos by lia. apply zle_NInf.
  - rewrite !zfdiv_fin. simpl. now apply dfloor_mono.
  - rewrite zfdiv_PInf_pos by lia. apply zle_PInf.
  - rewrite zfdiv_PInf_pos by lia. apply zle_PInf.
Qed.

Lemma zmul_mono_pos (a b : zinf) (z : Z) :
  0 < z -> zle a b -> zle (zmul a (Fin z)) (zmul b (Fin z)).
Proof.
  intros Hz Hab. destruct a as [|p|]; destruct b as [|t|]; simpl in Hab;
    try contradiction.
  - rewrite zmul_NInf_pos by lia. apply zle_NInf.
  - rewrite zmul_NInf_pos by lia. apply zle_NInf.
  - rewrite zmul_NInf_pos by lia. apply zle_NInf.
  - rewrite !zmul_fin. simpl. nia.
  - rewrite zmul_PInf_pos by lia. apply zle_PInf.
  - rewrite zmul_PInf_pos by lia. apply zle_PInf.
Qed.

Lemma zadd_one_mono (a b : zinf) : zle a b -> zle (zadd a (Fin 1)) (zadd b (Fin 1)).
Proof. destruct a as [|p|]; destruct b as [|q|]; simpl; try tauto; lia. Qed.

Lemma zle_pred (m : Z) (a : zinf) : ~ zle (Fin m) a <-> zle a (Fin (m - 1)).
Proof. destruct a as [|r|]; simpl; try tauto; lia. Qed.

(** The adjunction between multiplication and floor division by a positive
    integer. *)
Lemma zmul_zfdiv_adj (a b : zinf) (z : Z) :
  0 < z -> a <> PInf -> b <> NInf ->
  (zle a (zfdiv b (Fin z)) <-> zle (zmul a (Fin z)) b).
Proof.
  intros Hz Ha Hb. destruct a as [|p|]; [| | congruence].
  - rewrite zmul_NInf_pos by lia. split; intros _; [apply zle_NInf | apply zle_NInf].
  - destruct b as [|t|]; [congruence | |].
    + rewrite zfdiv_fin, zmul_fin. simpl.
      pose proof (div_le_iff_pos t z p Hz). nia.
    + rewrite zfdiv_PInf_pos by lia. rewrite zmul_fin.
      split; intros _; [apply zle_PInf | exact I].
Qed.

Lemma zfdiv_lt_adj (a b : zinf) (z : Z) :
  0 < z -> a <> NInf -> b <> PInf ->
  (zle (zfdiv b (Fin z)) a <-> ~ zle (zmul (zadd a (Fin 1)) (Fin z)) b).
Proof.
  intros Hz Ha Hb. destruct b as [|t|]; [| | congruence].
  - rewrite zfdiv_NInf_pos by lia.
    split; intros _; [| apply zle_NInf].
    destruct a as [|q|]; [congruence | |].
    + simpl zadd. rewrite zmul_fin. simpl. tauto.
    + simpl zadd. rewrite zmul_PInf_pos by lia. simpl. tauto.
  - destruct a as [|q|]; [congruence | |].
    + simpl zadd. rewrite zfdiv_fin, zmul_fin. simpl.
      pose proof (div_lt_iff_pos t z (q + 1) Hz). nia.
    + simpl zadd. rewrite zmul_PInf_pos by lia.
      rewrite zfdiv_fin. split; intros _; [simpl; tauto | exact I].
Qed.

(** *** The three interval operations of the [fdiv+] propagator (Figure 1-IV) *)

Definition ifdivP (iy iz : Itv) : Itv :=
  (zmin4 (zfdiv (fst iy) (fst iz)) (zfdiv (fst iy) (snd iz))
         (zfdiv (snd iy) (fst iz)) (zfdiv (snd iy) (snd iz)),
   zmax4 (zfdiv (fst iy) (fst iz)) (zfdiv (fst iy) (snd iz))
         (zfdiv (snd iy) (fst iz)) (zfdiv (snd iy) (snd iz))).

Definition fden_lo (ix iy : Itv) : Itv :=
  cond (~ zle (fst ix) (Fin 0)) (NInf, zfdiv (snd iy) (fst ix))
    (cond (fst ix <> Fin 0) (zcdiv (snd iy) (fst ix), PInf)
      (cond (~ zle (Fin 0) (snd iy)) ibot itop)).

Definition fden_hi (ix iy : Itv) : Itv :=
  cond (~ zle (snd ix) (Fin (-1)))
       (zadd (zfdiv (fst iy) (zadd (snd ix) (Fin 1))) (Fin 1), PInf)
    (cond (snd ix <> Fin (-1))
          (NInf, zsub (zcdiv (fst iy) (zadd (snd ix) (Fin 1))) (Fin 1))
      (cond (zle (Fin 0) (fst iy)) ibot itop)).

(** [z] is restricted to [[1, +infinity]] and then by the two constraints.
    Since the paper identifies all empty intervals, the early returns of
    [fden+] are rendered by the meet. *)
Definition ifdenP (ix iy : Itv) : Itv :=
  imeet (imeet (Fin 1, PInf) (fden_lo ix iy)) (fden_hi ix iy).

(** The numerator [y] of [x = floor(y/z)] ranges over the union, for [z] in
    [iz], of the intervals [[xl*z, (xu+1)*z-1]]. *)
Definition ifnumP (ix iz : Itv) : Itv :=
  (zmin (zmul (fst ix) (fst iz)) (zmul (fst ix) (snd iz)),
   cond (zle (Fin 0) (snd ix))
        (zadd (zmul (snd ix) (snd iz)) (zsub (snd iz) (Fin 1)))
        (zsub (zmul (zadd (snd ix) (Fin 1)) (fst iz)) (Fin 1))).

(** Equivalently, the bounds are the greatest lower bound of [xl*z] and the
    least upper bound of [(xu+1)*z - 1]; this form is the one used in the
    proofs. *)
Definition ifnumMax (ix iz : Itv) : Itv :=
  (zmin (zmul (fst ix) (fst iz)) (zmul (fst ix) (snd iz)),
   zsub (zmax (zmul (zadd (snd ix) (Fin 1)) (fst iz))
              (zmul (zadd (snd ix) (Fin 1)) (snd iz))) (Fin 1)).

(** The two forms agree whenever the denominators are positive, which is
    guaranteed by [fden+]. *)
Lemma ifnumP_eq (ix iz : Itv) :
  zle (Fin 1) (fst iz) -> zle (fst iz) (snd iz) -> ifnumP ix iz = ifnumMax ix iz.
Proof.
  intros H1 H2. unfold ifnumP, ifnumMax. f_equal.
  destruct (fst iz) as [|s|] eqn:Es; [simpl in H1; tauto | |].
  - simpl in H1.
    destruct (snd iz) as [|u|] eqn:Eu; [simpl in H2; tauto | |].
    + simpl in H2.
      destruct (snd ix) as [|q|] eqn:Ex.
      * rewrite cond_false by (simpl; tauto).
        change (zadd NInf (Fin 1)) with NInf.
        rewrite (zmul_NInf_pos s) by lia. rewrite (zmul_NInf_pos u) by lia.
        rewrite zmax_l by apply zle_refl. reflexivity.
      * change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
        rewrite !zmul_fin.
        destruct (Z_le_dec 0 q) as [Hq|Hq].
        -- rewrite cond_true by (simpl; lia).
           rewrite zmax_r by (simpl; nia). simpl. f_equal. lia.
        -- rewrite cond_false by (simpl; lia).
           rewrite zmax_l by (simpl; nia). reflexivity.
      * rewrite cond_true by (simpl; exact I).
        change (zadd PInf (Fin 1)) with PInf.
        rewrite (zmul_PInf_pos s) by lia. rewrite (zmul_PInf_pos u) by lia.
        rewrite zmax_l by apply zle_refl. reflexivity.
    + destruct (snd ix) as [|q|] eqn:Ex.
      * rewrite cond_false by (simpl; tauto).
        change (zadd NInf (Fin 1)) with NInf.
        rewrite (zmul_NInf_pos s) by lia. rewrite zmul_NInf_PInf.
        rewrite zmax_l by apply zle_refl. reflexivity.
      * change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
        rewrite (zmul_fin (q + 1) s).
        destruct (Z_le_dec 0 q) as [Hq|Hq].
        -- rewrite cond_true by (simpl; lia).
           rewrite (zmul_pos_PInf (q + 1)) by lia.
           rewrite zmax_r by (simpl; exact I).
           destruct (Z.eq_dec q 0) as [->|Hq0].
           ++ rewrite zmul_zero_l. reflexivity.
           ++ rewrite (zmul_pos_PInf q) by lia. reflexivity.
        -- rewrite cond_false by (simpl; lia).
           destruct (Z.eq_dec q (-1)) as [->|Hq1].
           ++ replace (-1 + 1) with 0 by lia. rewrite zmul_zero_l.
              rewrite zmax_l by (simpl; nia). reflexivity.
           ++ rewrite (zmul_neg_PInf (q + 1)) by lia.
              rewrite zmax_l by (simpl; exact I). reflexivity.
      * rewrite cond_true by (simpl; exact I).
        change (zadd PInf (Fin 1)) with PInf.
        rewrite (zmul_PInf_pos s) by lia. rewrite zmul_PInf_PInf.
        rewrite zmax_l by apply zle_refl. reflexivity.
  - destruct (snd iz) as [|u|] eqn:Eu; [simpl in H2; tauto | simpl in H2; tauto |].
    destruct (snd ix) as [|q|] eqn:Ex.
    + rewrite cond_false by (simpl; tauto).
      change (zadd NInf (Fin 1)) with NInf. rewrite zmul_NInf_PInf.
      rewrite zmax_l by apply zle_refl. reflexivity.
    + change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
      destruct (Z_le_dec 0 q) as [Hq|Hq].
      * rewrite cond_true by (simpl; lia).
        rewrite (zmul_pos_PInf (q + 1)) by lia.
        rewrite zmax_l by apply zle_refl.
        destruct (Z.eq_dec q 0) as [->|Hq0].
        -- rewrite zmul_zero_l. reflexivity.
        -- rewrite (zmul_pos_PInf q) by lia. reflexivity.
      * rewrite cond_false by (simpl; lia).
        rewrite zmax_l by apply zle_refl. reflexivity.
    + rewrite cond_true by (simpl; exact I).
      change (zadd PInf (Fin 1)) with PInf. rewrite zmul_PInf_PInf.
      rewrite zmax_l by apply zle_refl. reflexivity.
Qed.

(** *** Characterization of [fden+] *)

Lemma fden_lo_gam (X Y : Itv) (z : Z) :
  ~ isbot X -> ~ isbot Y -> 0 < z ->
  (igam (fden_lo X Y) z <-> zle (zmul (fst X) (Fin z)) (snd Y)).
Proof.
  intros HX HY Hz.
  destruct (notbot_inv X HX) as [_ [HXl _]].
  destruct (notbot_inv Y HY) as [_ [_ HYu]].
  unfold fden_lo.
  destruct (classic (~ zle (fst X) (Fin 0))) as [Hpos|Hpos].
  - rewrite cond_true by exact Hpos.
    destruct (fst X) as [|p|] eqn:EX; [simpl in Hpos; tauto | | congruence].
    assert (Hp : 0 < p) by (simpl in Hpos; lia).
    rewrite zmul_fin. unfold igam; cbn [fst snd].
    destruct (snd Y) as [|t|] eqn:EY; [congruence | |].
    + rewrite zfdiv_fin. simpl.
      pose proof (div_le_iff_pos t p z Hp) as Hd.
      split; [intros [_ H] | intros H]; [tauto | split; [exact I | tauto]].
    + rewrite zfdiv_PInf_pos by lia.
      split; intros _; [exact I | split; [exact I | exact I]].
  - rewrite cond_false by exact Hpos.
    destruct (classic (fst X <> Fin 0)) as [Hnz|Hnz].
    + rewrite cond_true by exact Hnz.
      destruct (fst X) as [|p|] eqn:EX; [| | congruence].
      * rewrite zmul_NInf_pos by lia.
        split; intros _; [destruct (snd Y); exact I |].
        unfold igam; cbn [fst snd]. split; [| exact I].
        destruct (classic (zle (Fin 0) (snd Y))) as [H0|H0].
        -- rewrite zcdiv_by_NInf_nonneg by exact H0. simpl. lia.
        -- rewrite zcdiv_by_NInf_neg by exact H0. simpl. lia.
      * apply NNPP in Hpos. simpl in Hpos.
        assert (Hp0 : p <> 0) by congruence.
        assert (Hp : p < 0) by lia.
        rewrite zmul_fin. unfold igam; cbn [fst snd].
        destruct (snd Y) as [|t|] eqn:EY; [congruence | |].
        -- rewrite zcdiv_fin. simpl.
           pose proof (ceil_le_iff_neg t p z Hp) as Hd.
           split; [intros [H _] | intros H]; [tauto | split; [tauto | exact I]].
        -- rewrite zcdiv_PInf_neg by lia.
           split; intros _; [exact I | split; exact I].
    + rewrite cond_false by exact Hnz.
      apply NNPP in Hnz. rewrite Hnz, zmul_zero_l.
      destruct (classic (~ zle (Fin 0) (snd Y))) as [Hneg|Hneg].
      * rewrite cond_true by exact Hneg. split.
        -- intros Hc. exfalso. apply (proj1 (isbot_iff ibot) isbot_ibot).
           now exists z.
        -- intros Hc. tauto.
      * rewrite cond_false by exact Hneg. apply NNPP in Hneg.
        split; intros _; [exact Hneg | split; exact I].
Qed.

Lemma fden_hi_gam (X Y : Itv) (z : Z) :
  ~ isbot X -> ~ isbot Y -> 0 < z ->
  (igam (fden_hi X Y) z <-> ~ zle (zmul (zadd (snd X) (Fin 1)) (Fin z)) (fst Y)).
Proof.
  intros HX HY Hz.
  destruct (notbot_inv X HX) as [_ [_ HXu]].
  destruct (notbot_inv Y HY) as [_ [HYl _]].
  unfold fden_hi.
  destruct (classic (~ zle (snd X) (Fin (-1)))) as [Hpos|Hpos].
  - rewrite cond_true by exact Hpos.
    destruct (snd X) as [|q|] eqn:EX; [congruence | |].
    + assert (Hq : 0 <= q) by (simpl in Hpos; lia).
      change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
      rewrite zmul_fin. unfold igam; cbn [fst snd].
      destruct (fst Y) as [|r|] eqn:EY; [| | congruence].
      * rewrite zfdiv_NInf_pos by lia. simpl. tauto.
      * rewrite zfdiv_fin. simpl.
        pose proof (div_lt_iff_pos r (q + 1) z ltac:(lia)) as Hd.
        split; [intros [H _] | intros H]; [lia | split; [lia | exact I]].
    + change (zadd PInf (Fin 1)) with PInf.
      rewrite zmul_PInf_pos by lia. split.
      * intros _. destruct (fst Y) as [|r|] eqn:EY; [simpl; tauto | simpl; tauto | congruence].
      * intros _. unfold igam; cbn [fst snd]. split; [| exact I].
        destruct (classic (zle (Fin 0) (fst Y))) as [H0|H0].
        -- rewrite (zfdiv_by_PInf_nonneg (fst Y) H0). simpl. lia.
        -- rewrite (zfdiv_by_PInf_neg (fst Y) H0). simpl. lia.
  - rewrite cond_false by exact Hpos. apply NNPP in Hpos.
    destruct (classic (snd X <> Fin (-1))) as [Hnz|Hnz].
    + rewrite cond_true by exact Hnz.
      destruct (snd X) as [|q|] eqn:EX; [congruence | | simpl in Hpos; tauto].
      assert (Hq : q <= -1) by (simpl in Hpos; lia).
      assert (Hq2 : q <> -1) by congruence.
      change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
      rewrite zmul_fin. unfold igam; cbn [fst snd].
      destruct (fst Y) as [|r|] eqn:EY; [| | congruence].
      * rewrite zcdiv_NInf_neg by lia. simpl. tauto.
      * rewrite zcdiv_fin. simpl.
        pose proof (ceil_lt_iff_neg r (q + 1) z ltac:(lia)) as Hd.
        split; [intros [_ H] | intros H]; [lia | split; [exact I | lia]].
    + rewrite cond_false by exact Hnz. apply NNPP in Hnz.
      rewrite Hnz. change (zadd (Fin (-1)) (Fin 1)) with (Fin 0).
      rewrite zmul_zero_l.
      destruct (classic (zle (Fin 0) (fst Y))) as [H0|H0].
      * rewrite cond_true by exact H0. split.
        -- intros Hc. exfalso. apply (proj1 (isbot_iff ibot) isbot_ibot).
           now exists z.
        -- intros Hc. tauto.
      * rewrite cond_false by exact H0.
        split; intros _; [exact H0 | split; exact I].
Qed.

Lemma zfdiv_pos_notPInf (a : zinf) (z : Z) :
  0 < z -> a <> PInf -> zfdiv a (Fin z) <> PInf.
Proof.
  intros Hz Ha. destruct a as [|r|]; [| | congruence].
  - rewrite zfdiv_NInf_pos by lia. discriminate.
  - rewrite zfdiv_fin. discriminate.
Qed.

Lemma zfdiv_pos_notNInf (a : zinf) (z : Z) :
  0 < z -> a <> NInf -> zfdiv a (Fin z) <> NInf.
Proof.
  intros Hz Ha. destruct a as [|r|]; [congruence | |].
  - rewrite zfdiv_fin. discriminate.
  - rewrite zfdiv_PInf_pos by lia. discriminate.
Qed.

(** The denominator [z] is supported, i.e. it participates in a solution of
    [x = floor(y/z)] with [x] in [X] and [y] in [Y], exactly when the two
    conditions computed by [fden+] hold. *)
Lemma fden_support (X Y : Itv) (z : Z) :
  ~ isbot X -> ~ isbot Y -> 0 < z ->
  ((exists xv yv, igam X xv /\ igam Y yv /\ xv * z <= yv /\ yv < (xv + 1) * z)
   <-> (zle (zmul (fst X) (Fin z)) (snd Y) /\
        ~ zle (zmul (zadd (snd X) (Fin 1)) (Fin z)) (fst Y))).
Proof.
  intros HX HY Hz.
  destruct (notbot_inv X HX) as [HXo [HXl HXu]].
  destruct (notbot_inv Y HY) as [HYo [HYl HYu]].
  split.
  - intros [xv [yv [Hx [Hy [H1 H2]]]]]. split.
    + apply (zle_trans _ (Fin (xv * z))).
      * rewrite <- (zmul_fin xv z). apply zmul_mono_pos; [lia | exact (proj1 Hx)].
      * apply (zle_trans _ (Fin yv)); [simpl; lia | exact (proj2 Hy)].
    + intros Hc.
      assert (Hle : zle (zmul (Fin (xv + 1)) (Fin z))
                        (zmul (zadd (snd X) (Fin 1)) (Fin z))).
      { apply zmul_mono_pos; [lia |].
        change (Fin (xv + 1)) with (zadd (Fin xv) (Fin 1)).
        apply zadd_one_mono. exact (proj2 Hx). }
      pose proof (zle_trans _ _ _ Hle Hc) as Hc2.
      rewrite zmul_fin in Hc2.
      pose proof (zle_trans _ _ _ Hc2 (proj1 Hy)) as Hc3.
      simpl in Hc3. lia.
  - intros [H1 H2].
    assert (HQ : ~ isbot (zfdiv (fst Y) (Fin z), zfdiv (snd Y) (Fin z))).
    { unfold isbot; cbn [fst snd]. intros [Hc|[Hc|Hc]].
      - apply Hc. apply zfdiv_mono_num; [lia | exact HYo].
      - now apply (zfdiv_pos_notPInf (fst Y) z Hz HYl).
      - now apply (zfdiv_pos_notNInf (snd Y) z Hz HYu). }
    assert (HK : ~ isbot (imeet X (zfdiv (fst Y) (Fin z), zfdiv (snd Y) (Fin z)))).
    { apply imeet_nonbot; [exact HX | exact HQ | cbn [fst snd] | cbn [fst snd]].
      - apply (zmul_zfdiv_adj (fst X) (snd Y) z Hz HXl HYu). exact H1.
      - apply (zfdiv_lt_adj (snd X) (fst Y) z Hz HXu HYl). exact H2. }
    destruct (notbot_nonempty _ HK) as [xv Hxv].
    apply igam_imeet in Hxv. destruct Hxv as [Hx HxQ].
    unfold igam in HxQ; cbn [fst snd] in HxQ. destruct HxQ as [Hq1 Hq2].
    assert (Hu : zle (Fin (xv * z)) (snd Y)).
    { rewrite <- (zmul_fin xv z).
      apply (zmul_zfdiv_adj (Fin xv) (snd Y) z Hz ltac:(discriminate) HYu). exact Hq2. }
    assert (Hl : zle (fst Y) (Fin ((xv + 1) * z - 1))).
    { apply zle_pred.
      assert (Hadj := zfdiv_lt_adj (Fin xv) (fst Y) z Hz ltac:(discriminate) HYl).
      change (zadd (Fin xv) (Fin 1)) with (Fin (xv + 1)) in Hadj.
      rewrite zmul_fin in Hadj. apply Hadj. exact Hq1. }
    assert (HR : ~ isbot (Fin (xv * z), Fin ((xv + 1) * z - 1))).
    { unfold isbot; cbn [fst snd]. intros [Hc|[Hc|Hc]];
        [apply Hc; simpl; nia | discriminate | discriminate]. }
    assert (HM : ~ isbot (imeet Y (Fin (xv * z), Fin ((xv + 1) * z - 1)))).
    { apply imeet_nonbot; [exact HY | exact HR | exact Hl | cbn [fst snd]; exact Hu]. }
    destruct (notbot_nonempty _ HM) as [yv Hyv].
    apply igam_imeet in Hyv. destruct Hyv as [Hy HyR].
    unfold igam in HyR; cbn [fst snd] in HyR. simpl in HyR.
    exists xv, yv. split; [exact Hx | split; [exact Hy | lia]].
Qed.

(** Characterization of the interval computed by [fden+]. *)
Lemma ifdenP_gam (X Y : Itv) (z : Z) :
  ~ isbot X -> ~ isbot Y ->
  (igam (ifdenP X Y) z <->
   (0 < z /\ exists xv yv, igam X xv /\ igam Y yv /\
                           xv * z <= yv /\ yv < (xv + 1) * z)).
Proof.
  intros HX HY. unfold ifdenP.
  rewrite igam_imeet, igam_imeet.
  assert (Hone : igam (Fin 1, PInf) z <-> 0 < z).
  { unfold igam; cbn [fst snd]; simpl. split; [intros [H _]; lia | intros H; split; [lia | exact I]]. }
  split.
  - intros [[H1 H2] H3]. apply Hone in H1.
    split; [exact H1 |].
    apply (fden_support X Y z HX HY H1). split.
    + apply (fden_lo_gam X Y z HX HY H1). exact H2.
    + apply (fden_hi_gam X Y z HX HY H1). exact H3.
  - intros [Hz Hex].
    apply (fden_support X Y z HX HY Hz) in Hex. destruct Hex as [Ha Hb].
    split; [split |].
    + apply Hone. exact Hz.
    + apply (fden_lo_gam X Y z HX HY Hz). exact Ha.
    + apply (fden_hi_gam X Y z HX HY Hz). exact Hb.
Qed.

(** *** Generic tools: density arguments for optimality

    When the set of supported values is not an interval, bestness cannot be
    obtained by [best_via_gam].  Instead we show that the bounds of the
    computed interval are *dense* in the support: any strictly better bound
    is refuted by an actual solution. *)

Lemma zle_sub_add (m e : zinf) : zle (zsub m (Fin 1)) e <-> zle m (zadd e (Fin 1)).
Proof. destruct m as [|s|]; destruct e as [|t|]; simpl; try tauto; lia. Qed.

Lemma zle_add_sub (e m : zinf) : zle (zadd e (Fin 1)) m <-> zle e (zsub m (Fin 1)).
Proof. destruct m as [|s|]; destruct e as [|t|]; simpl; try tauto; lia. Qed.

Lemma zlt_sub_one (m c : zinf) : ~ zle m c -> zle c (zsub m (Fin 1)).
Proof.
  intros H. apply zle_add_sub. destruct m as [|s|]; destruct c as [|t|];
    simpl in *; try tauto; lia.
Qed.

Lemma itv_small (i : Itv) (e : zinf) :
  ~ isbot i -> ~ zle e (fst i) -> exists v, igam i v /\ ~ zle e (Fin v).
Proof.
  intros Hnb He. destruct (fst i) as [|t|] eqn:E.
  - destruct e as [|m|].
    + exfalso. apply He. exact I.
    + destruct (exists_small i E Hnb (m - 1)) as [v [Hv Hle]].
      exists v. split; [exact Hv | simpl; lia].
    + destruct (exists_small i E Hnb 0) as [v [Hv _]].
      exists v. split; [exact Hv | simpl; tauto].
  - exists t. split; [apply igam_fst; auto | exact He].
  - destruct (notbot_inv i Hnb) as [_ [Hc _]]. congruence.
Qed.

Lemma itv_large (i : Itv) (e : zinf) :
  ~ isbot i -> ~ zle (snd i) e -> exists v, igam i v /\ ~ zle (Fin v) e.
Proof.
  intros Hnb He. destruct (snd i) as [|t|] eqn:E.
  - destruct (notbot_inv i Hnb) as [_ [_ Hc]]. congruence.
  - exists t. split; [apply igam_snd; auto | exact He].
  - destruct e as [|m|].
    + destruct (exists_large i E Hnb 0) as [v [Hv _]].
      exists v. split; [exact Hv | simpl; tauto].
    + destruct (exists_large i E Hnb (m + 1)) as [v [Hv Hle]].
      exists v. split; [exact Hv | simpl; lia].
    + exfalso. apply He. exact I.
Qed.

Lemma best_via_dense (c : constr) (d dp : IDom) :
  (forall w v, solset c d w v -> igam (dp w) v) ->
  (forall w e, ~ isbot (dp w) -> ~ zle e (fst (dp w)) ->
     exists v, solset c d w v /\ ~ zle e (Fin v)) ->
  (forall w e, ~ isbot (dp w) -> ~ zle (snd (dp w)) e ->
     exists v, solset c d w v /\ ~ zle (Fin v) e) ->
  peq (P := IDom) dp (isem_best c d).
Proof.
  intros H1 H2 H3. apply peq_pointwise. intros w. rewrite isem_best_char.
  apply peq_sym. apply alphai_best_bounds.
  - intros v Hv. apply H1, Hv.
  - intros Hnb L HL. apply NNPP. intros Hc.
    destruct (H2 w L Hnb Hc) as [v [Hv Hnv]]. apply Hnv, HL, Hv.
  - intros Hnb U HU. apply NNPP. intros Hc.
    destruct (H3 w U Hnb Hc) as [v [Hv Hnv]]. apply Hnv, HU, Hv.
Qed.

(** *** Arithmetic toolkit for the division propagator *)

Lemma zmul_succ_gap (e f : zinf) (v : Z) :
  0 < v -> zle e f ->
  zle (zadd (zmul e (Fin v)) (Fin 1)) (zmul (zadd f (Fin 1)) (Fin v)).
Proof.
  intros Hv Hef. destruct e as [|p|].
  - rewrite zmul_NInf_pos by lia. exact I.
  - destruct f as [|q|]; [simpl in Hef; tauto | |].
    + change (zadd (Fin q) (Fin 1)) with (Fin (q + 1)).
      rewrite !zmul_fin. simpl. simpl in Hef. nia.
    + change (zadd PInf (Fin 1)) with PInf.
      rewrite zmul_PInf_pos by lia. rewrite zmul_fin. exact I.
  - destruct f as [|q|]; [simpl in Hef; tauto | simpl in Hef; tauto |].
    change (zadd PInf (Fin 1)) with PInf.
    rewrite !zmul_PInf_pos by lia. exact I.
Qed.

(** From the two bounding conditions one recovers an actual value of [x]. *)
Lemma piece_support (X : Itv) (z0 v : Z) :
  0 < z0 -> ~ isbot X ->
  zle (zmul (fst X) (Fin z0)) (Fin v) ->
  ~ zle (zmul (zadd (snd X) (Fin 1)) (Fin z0)) (Fin v) ->
  igam X (dfloor v z0) /\ dfloor v z0 * z0 <= v /\ v < (dfloor v z0 + 1) * z0.
Proof.
  intros Hz HX H1 H2.
  destruct (notbot_inv X HX) as [_ [HXl HXu]].
  split; [split |].
  - apply (proj2 (zmul_zfdiv_adj (fst X) (Fin v) z0 Hz HXl ltac:(discriminate))) in H1.
    rewrite zfdiv_fin in H1. exact H1.
  - apply (proj2 (zfdiv_lt_adj (snd X) (Fin v) z0 Hz HXu ltac:(discriminate))) in H2.
    rewrite zfdiv_fin in H2. exact H2.
  - split; [apply dfloor_lb; lia | apply dfloor_ub; lia].
Qed.

Lemma dfloor_nonneg (c z : Z) : 0 < z -> 0 <= c -> 0 <= dfloor c z.
Proof. intros Hz Hc. apply (div_le_iff_pos c z 0 Hz). lia. Qed.

Lemma dfloor_neg (c z : Z) : 0 < z -> c < 0 -> dfloor c z < 0.
Proof. intros Hz Hc. apply (div_lt_iff_pos c z 0 Hz). lia. Qed.

Lemma dfloor_small (c z : Z) : 0 <= c -> c < z -> dfloor c z = 0.
Proof.
  intros H1 H2. assert (Hz : 0 < z) by lia.
  pose proof (div_lt_iff_pos c z 1 Hz) as Ha.
  pose proof (dfloor_nonneg c z Hz H1) as Hb. lia.
Qed.

Lemma dfloor_smallneg (c z : Z) : c < 0 -> - c < z -> dfloor c z = -1.
Proof.
  intros H1 H2. assert (Hz : 0 < z) by lia.
  pose proof (div_le_iff_pos c z (-1) Hz) as Ha.
  pose proof (dfloor_neg c z Hz H1) as Hb. lia.
Qed.

(** The quotient is monotone in the denominator, in a direction given by the
    sign of the numerator. *)
Lemma dfloor_den_mono_nonneg (c a b : Z) :
  0 < a -> a <= b -> 0 <= c -> dfloor c b <= dfloor c a.
Proof.
  intros Ha Hab Hc. assert (Hb : 0 < b) by lia.
  pose proof (dfloor_lb c b Hb) as H1.
  pose proof (dfloor_nonneg c b Hb Hc) as H2.
  apply (div_le_iff_pos c a (dfloor c b) Ha). nia.
Qed.

Lemma dfloor_den_mono_neg (c a b : Z) :
  0 < a -> a <= b -> c < 0 -> dfloor c a <= dfloor c b.
Proof.
  intros Ha Hab Hc. assert (Hb : 0 < b) by lia.
  pose proof (dfloor_lb c a Ha) as H1.
  pose proof (dfloor_neg c a Ha Hc) as H2.
  apply (div_le_iff_pos c b (dfloor c a) Hb). nia.
Qed.

(** One-dimensional soundness in the denominator direction. *)
Lemma zfdiv_den_glb (Zi : Itv) (e : zinf) (zv : Z) :
  zle (Fin 1) (fst Zi) -> igam Zi zv ->
  zle (zmin (zfdiv e (fst Zi)) (zfdiv e (snd Zi))) (zfdiv e (Fin zv)).
Proof.
  intros H1 [Hz1 Hz2].
  destruct (fst Zi) as [|s|] eqn:E1; [simpl in H1; tauto | | simpl in Hz1; tauto].
  assert (Hs : 1 <= s) by (simpl in H1; lia).
  assert (Hsv : s <= zv) by (simpl in Hz1; lia).
  destruct e as [|c|].
  - rewrite (zfdiv_NInf_pos zv ltac:(lia)).
    eapply zle_trans; [apply zmin_le_l |].
    rewrite (zfdiv_NInf_pos s ltac:(lia)). apply zle_refl.
  - destruct (snd Zi) as [|u|] eqn:E2; [simpl in Hz2; tauto | |].
    + rewrite !zfdiv_fin.
      destruct (Z.le_gt_cases 0 c) as [Hc|Hc].
      * eapply zle_trans; [apply zmin_le_r | simpl].
        apply dfloor_den_mono_nonneg; [lia | simpl in Hz2; lia | lia].
      * eapply zle_trans; [apply zmin_le_l | simpl].
        apply dfloor_den_mono_neg; [lia | lia | lia].
    + rewrite !zfdiv_fin.
      destruct (Z.le_gt_cases 0 c) as [Hc|Hc].
      * rewrite (zfdiv_by_PInf_nonneg (Fin c) ltac:(simpl; lia)).
        eapply zle_trans; [apply zmin_le_r | simpl].
        apply dfloor_nonneg; lia.
      * rewrite (zfdiv_by_PInf_neg (Fin c) ltac:(simpl; lia)).
        eapply zle_trans; [apply zmin_le_l | simpl].
        pose proof (dfloor_den_mono_neg c s zv ltac:(lia) Hsv Hc).
        pose proof (dfloor_neg c s ltac:(lia) Hc). lia.
  - rewrite (zfdiv_PInf_pos zv ltac:(lia)). apply zle_PInf.
Qed.

Lemma zfdiv_den_lub (Zi : Itv) (e : zinf) (zv : Z) :
  zle (Fin 1) (fst Zi) -> igam Zi zv ->
  zle (zfdiv e (Fin zv)) (zmax (zfdiv e (fst Zi)) (zfdiv e (snd Zi))).
Proof.
  intros H1 [Hz1 Hz2].
  destruct (fst Zi) as [|s|] eqn:E1; [simpl in H1; tauto | | simpl in Hz1; tauto].
  assert (Hs : 1 <= s) by (simpl in H1; lia).
  assert (Hsv : s <= zv) by (simpl in Hz1; lia).
  destruct e as [|c|].
  - rewrite (zfdiv_NInf_pos zv ltac:(lia)). apply zle_NInf.
  - destruct (snd Zi) as [|u|] eqn:E2; [simpl in Hz2; tauto | |].
    + rewrite !zfdiv_fin.
      destruct (Z.le_gt_cases 0 c) as [Hc|Hc].
      * eapply zle_trans; [| apply zmax_ge_l]. simpl.
        apply dfloor_den_mono_nonneg; [lia | lia | lia].
      * eapply zle_trans; [| apply zmax_ge_r]. simpl.
        apply dfloor_den_mono_neg; [lia | simpl in Hz2; lia | lia].
    + rewrite !zfdiv_fin.
      destruct (Z.le_gt_cases 0 c) as [Hc|Hc].
      * rewrite (zfdiv_by_PInf_nonneg (Fin c) ltac:(simpl; lia)).
        eapply zle_trans; [| apply zmax_ge_l]. simpl.
        apply dfloor_den_mono_nonneg; [lia | lia | lia].
      * rewrite (zfdiv_by_PInf_neg (Fin c) ltac:(simpl; lia)).
        eapply zle_trans; [| apply zmax_ge_r]. simpl.
        pose proof (dfloor_neg c zv ltac:(lia) Hc). lia.
  - rewrite (zfdiv_PInf_pos zv ltac:(lia)).
    eapply zle_trans; [| apply zmax_ge_l].
    rewrite (zfdiv_PInf_pos s ltac:(lia)). apply zle_refl.
Qed.

(** One-dimensional density in the denominator direction. *)
Lemma den_small (Zi : Itv) (a e : zinf) :
  ~ isbot Zi -> zle (Fin 1) (fst Zi) -> a <> PInf ->
  ~ zle e (zmin (zfdiv a (fst Zi)) (zfdiv a (snd Zi))) ->
  exists zv, igam Zi zv /\ ~ zle e (zfdiv a (Fin zv)).
Proof.
  intros Hnb H1 Ha He.
  destruct (fst Zi) as [|s|] eqn:E1.
  { simpl in H1; tauto. }
  2:{ destruct (notbot_inv Zi Hnb) as [_ [Hc _]]. congruence. }
  assert (Hs : 1 <= s) by (simpl in H1; lia).
  assert (Hsg : igam Zi s) by (apply igam_fst; auto).
  destruct (classic (zle e (zfdiv a (Fin s)))) as [Hc1|Hc1];
    [| exists s; split; assumption].
  assert (Hc2 : ~ zle e (zfdiv a (snd Zi))).
  { intros Hc. apply He. apply zmin_glb; [exact Hc1 | exact Hc]. }
  destruct (snd Zi) as [|u|] eqn:E2.
  - destruct (notbot_inv Zi Hnb) as [_ [_ Hd]]. congruence.
  - exists u. split; [apply igam_snd; auto | exact Hc2].
  - destruct a as [|c|]; [| | congruence].
    + exists s. split; [exact Hsg |].
      rewrite (zfdiv_NInf_pos s ltac:(lia)). intros Hc.
      apply Hc2. exact (zle_trans e NInf _ Hc (zle_NInf _)).
    + destruct (exists_large Zi E2 Hnb (Z.abs c + 1)) as [r [Hr Hge]].
      exists r. split; [exact Hr |]. rewrite zfdiv_fin.
      destruct (Z.le_gt_cases 0 c) as [Hc0|Hc0].
      * rewrite (dfloor_small c r Hc0 ltac:(lia)).
        rewrite (zfdiv_by_PInf_nonneg (Fin c) ltac:(simpl; lia)) in Hc2. exact Hc2.
      * rewrite (dfloor_smallneg c r Hc0 ltac:(lia)).
        rewrite (zfdiv_by_PInf_neg (Fin c) ltac:(simpl; lia)) in Hc2. exact Hc2.
Qed.

Lemma den_large (Zi : Itv) (b e : zinf) :
  ~ isbot Zi -> zle (Fin 1) (fst Zi) -> b <> NInf ->
  ~ zle (zmax (zfdiv b (fst Zi)) (zfdiv b (snd Zi))) e ->
  exists zv, igam Zi zv /\ ~ zle (zfdiv b (Fin zv)) e.
Proof.
  intros Hnb H1 Hb He.
  destruct (fst Zi) as [|s|] eqn:E1.
  { simpl in H1; tauto. }
  2:{ destruct (notbot_inv Zi Hnb) as [_ [Hc _]]. congruence. }
  assert (Hs : 1 <= s) by (simpl in H1; lia).
  assert (Hsg : igam Zi s) by (apply igam_fst; auto).
  destruct (classic (zle (zfdiv b (Fin s)) e)) as [Hc1|Hc1];
    [| exists s; split; assumption].
  assert (Hc2 : ~ zle (zfdiv b (snd Zi)) e).
  { intros Hc. apply He. apply zmax_lub; [exact Hc1 | exact Hc]. }
  destruct (snd Zi) as [|u|] eqn:E2.
  - destruct (notbot_inv Zi Hnb) as [_ [_ Hd]]. congruence.
  - exists u. split; [apply igam_snd; auto | exact Hc2].
  - destruct b as [|c|]; [congruence | |].
    + destruct (exists_large Zi E2 Hnb (Z.abs c + 1)) as [r [Hr Hge]].
      exists r. split; [exact Hr |]. rewrite zfdiv_fin.
      destruct (Z.le_gt_cases 0 c) as [Hc0|Hc0].
      * rewrite (dfloor_small c r Hc0 ltac:(lia)).
        rewrite (zfdiv_by_PInf_nonneg (Fin c) ltac:(simpl; lia)) in Hc2. exact Hc2.
      * rewrite (dfloor_smallneg c r Hc0 ltac:(lia)).
        rewrite (zfdiv_by_PInf_neg (Fin c) ltac:(simpl; lia)) in Hc2. exact Hc2.
    + exists s. split; [exact Hsg |].
      rewrite (zfdiv_PInf_pos s ltac:(lia)). intros Hc.
      apply Hc2. exact (zle_trans _ PInf e (zle_PInf _) Hc).
Qed.

(** Every value between the two quotient bounds is an actual quotient. *)
Lemma dfloor_surj (Yi : Itv) (zv t : Z) :
  0 < zv -> ~ isbot Yi ->
  zle (zfdiv (fst Yi) (Fin zv)) (Fin t) -> zle (Fin t) (zfdiv (snd Yi) (Fin zv)) ->
  exists yv, igam Yi yv /\ dfloor yv zv = t.
Proof.
  intros Hz HY H1 H2.
  destruct (notbot_inv Yi HY) as [_ [HYl HYu]].
  assert (Hlo : zle (Fin (t * zv)) (snd Yi)).
  { rewrite <- (zmul_fin t zv).
    apply (zmul_zfdiv_adj (Fin t) (snd Yi) zv Hz ltac:(discriminate) HYu). exact H2. }
  assert (Hhi : zle (fst Yi) (Fin ((t + 1) * zv - 1))).
  { apply zle_pred.
    assert (Hadj := zfdiv_lt_adj (Fin t) (fst Yi) zv Hz ltac:(discriminate) HYl).
    change (zadd (Fin t) (Fin 1)) with (Fin (t + 1)) in Hadj.
    rewrite zmul_fin in Hadj. apply Hadj. exact H1. }
  assert (HR : ~ isbot (Fin (t * zv), Fin ((t + 1) * zv - 1))).
  { unfold isbot; cbn [fst snd]. intros [Hc|[Hc|Hc]];
      [apply Hc; simpl; nia | discriminate | discriminate]. }
  assert (HM : ~ isbot (imeet Yi (Fin (t * zv), Fin ((t + 1) * zv - 1)))).
  { apply imeet_nonbot; [exact HY | exact HR | exact Hhi | cbn [fst snd]; exact Hlo]. }
  destruct (notbot_nonempty _ HM) as [yv Hyv].
  apply igam_imeet in Hyv. destruct Hyv as [Hy HyR].
  unfold igam in HyR; cbn [fst snd] in HyR. simpl in HyR.
  exists yv. split; [exact Hy | symmetry; apply dfloor_unique; lia].
Qed.

Lemma zmul_notPInf (a : zinf) (v : Z) : a <> PInf -> 0 < v -> zmul a (Fin v) <> PInf.
Proof.
  intros Ha Hv. destruct a as [|p|]; [| | congruence].
  - rewrite zmul_NInf_pos by lia. discriminate.
  - rewrite zmul_fin. discriminate.
Qed.

Lemma zmul_notNInf (a : zinf) (v : Z) : a <> NInf -> 0 < v -> zmul a (Fin v) <> NInf.
Proof.
  intros Ha Hv. destruct a as [|p|]; [congruence | |].
  - rewrite zmul_fin. discriminate.
  - rewrite zmul_PInf_pos by lia. discriminate.
Qed.

Lemma zadd_one_absurd (m n : zinf) :
  m <> PInf -> n <> NInf -> zle (zadd m (Fin 1)) n -> zle n m -> False.
Proof.
  intros Hm Hn H1 H2. destruct m as [|p|]; [| | congruence].
  - destruct n as [|t|]; [congruence | simpl in H2; tauto | simpl in H2; tauto].
  - destruct n as [|t|]; [congruence | simpl in H1, H2; lia | simpl in H2; tauto].
Qed.

(** *** The three successive narrowings of [fdiv+] *)

Definition fdA1 (X Y Zd : Itv) : Itv := imeet Zd (ifdenP X Y).
Definition fdA2 (X Y Zd : Itv) : Itv := imeet Y (ifnumP X (fdA1 X Y Zd)).
Definition fdA3 (X Y Zd : Itv) : Itv :=
  imeet X (ifdivP (fdA2 X Y Zd) (fdA1 X Y Zd)).

Lemma fdA1_one (X Y Zd : Itv) : zle (Fin 1) (fst (fdA1 X Y Zd)).
Proof.
  unfold fdA1, ifdenP, imeet, imeetp; cbn [fst snd].
  eapply zle_trans; [| apply zmax_ge_r].
  eapply zle_trans; [| apply zmax_ge_l].
  eapply zle_trans; [| apply zmax_ge_l].
  apply zle_refl.
Qed.

Lemma fdA2_eq (X Y Zd : Itv) :
  ~ isbot (fdA1 X Y Zd) -> fdA2 X Y Zd = imeet Y (ifnumMax X (fdA1 X Y Zd)).
Proof.
  intros HA. unfold fdA2. rewrite ifnumP_eq;
    [reflexivity | apply fdA1_one | exact (proj1 (notbot_inv _ HA))].
Qed.

Lemma fdA1_cond (X Y Zd : Itv) (v : Z) :
  ~ isbot X -> ~ isbot Y -> igam (fdA1 X Y Zd) v ->
  0 < v /\ igam Zd v /\ zle (zmul (fst X) (Fin v)) (snd Y)
  /\ ~ zle (zmul (zadd (snd X) (Fin 1)) (Fin v)) (fst Y).
Proof.
  intros HX HY Hv. unfold fdA1 in Hv. apply igam_imeet in Hv.
  destruct Hv as [Hz Hd].
  assert (H0 : 0 < v) by exact (proj1 (proj1 (ifdenP_gam X Y v HX HY) Hd)).
  unfold ifdenP in Hd. apply igam_imeet in Hd. destruct Hd as [Hd1 Hd2].
  apply igam_imeet in Hd1. destruct Hd1 as [_ Hdlo].
  split; [exact H0 | split; [exact Hz | split]].
  - apply (proj1 (fden_lo_gam X Y v HX HY H0)); exact Hdlo.
  - apply (proj1 (fden_hi_gam X Y v HX HY H0)); exact Hd2.
Qed.

(** The denominators retained by [fden+] are exactly the supported ones. *)
Lemma fdA1_sol (X Y Zd : Itv) (v : Z) :
  ~ isbot X -> ~ isbot Y ->
  (igam (fdA1 X Y Zd) v <->
   (igam Zd v /\ 0 < v /\ exists xv yv, igam X xv /\ igam Y yv /\ xv = dfloor yv v)).
Proof.
  intros HX HY. unfold fdA1. rewrite igam_imeet. split.
  - intros [Hz Hd]. apply (proj1 (ifdenP_gam X Y v HX HY)) in Hd.
    destruct Hd as [H0 [xv [yv [Hx [Hy [H1 H2]]]]]].
    split; [exact Hz | split; [exact H0 |]].
    exists xv, yv. split; [exact Hx | split; [exact Hy | apply dfloor_unique; lia]].
  - intros [Hz [H0 [xv [yv [Hx [Hy Hr]]]]]].
    split; [exact Hz |]. apply (proj2 (ifdenP_gam X Y v HX HY)).
    split; [exact H0 |]. exists xv, yv. split; [exact Hx | split; [exact Hy |]].
    subst xv. split; [apply dfloor_lb; lia | apply dfloor_ub; lia].
Qed.

(** The conditions ensured by [fden+] survive the narrowing of [y]. *)
Lemma fdA2_cond (X Y Zd : Itv) (v : Z) :
  ~ isbot X -> ~ isbot Y -> igam (fdA1 X Y Zd) v ->
  zle (zmul (fst X) (Fin v)) (snd (fdA2 X Y Zd))
  /\ ~ zle (zmul (zadd (snd X) (Fin 1)) (Fin v)) (fst (fdA2 X Y Zd)).
Proof.
  intros HX HY Hv.
  destruct (fdA1_cond X Y Zd v HX HY Hv) as [H0 [_ [Hlo Hhi]]].
  destruct (notbot_inv X HX) as [HXo [HXl HXu]].
  assert (Hgap : zle (zadd (zmul (fst X) (Fin v)) (Fin 1))
                     (zmul (zadd (snd X) (Fin 1)) (Fin v)))
    by (apply zmul_succ_gap; [exact H0 | exact HXo]).
  rewrite (fdA2_eq X Y Zd (igam_notbot _ _ Hv)).
  unfold ifnumMax, imeet, imeetp; cbn [fst snd]. split.
  - apply zmin_glb; [exact Hlo |].
    apply zle_add_sub.
    eapply zle_trans; [exact Hgap |].
    apply (zmul_mono_lub (fdA1 X Y Zd) (zadd (snd X) (Fin 1)) v Hv).
  - intros Hc. destruct (zmax_case (fst Y)
      (zmin (zmul (fst X) (fst (fdA1 X Y Zd))) (zmul (fst X) (snd (fdA1 X Y Zd)))))
      as [E|E]; rewrite E in Hc.
    + exact (Hhi Hc).
    + apply (zadd_one_absurd (zmul (fst X) (Fin v))
                            (zmul (zadd (snd X) (Fin 1)) (Fin v))).
      * apply zmul_notPInf; [exact HXl | exact H0].
      * apply zmul_notNInf; [destruct (snd X); simpl; congruence | exact H0].
      * exact Hgap.
      * eapply zle_trans; [exact Hc |].
        apply (zmul_mono_glb (fdA1 X Y Zd) (fst X) v Hv).
Qed.

Lemma zadd_one_notNInf (m : zinf) : m <> NInf -> zadd m (Fin 1) <> NInf.
Proof. intros H. destruct m as [|t|]; [congruence | discriminate | discriminate]. Qed.

Lemma zsub_one_notNInf (m : zinf) : m <> NInf -> zsub m (Fin 1) <> NInf.
Proof. intros H. destruct m as [|t|]; [congruence | discriminate | discriminate]. Qed.

(** For a fixed denominator [z0], the numerators with quotient in [X]. *)
Definition fdpiece (X : Itv) (z0 : Z) : Itv :=
  (zmul (fst X) (Fin z0), zsub (zmul (zadd (snd X) (Fin 1)) (Fin z0)) (Fin 1)).

Lemma fdpiece_nobot (X : Itv) (z0 : Z) :
  ~ isbot X -> 0 < z0 -> ~ isbot (fdpiece X z0).
Proof.
  intros HX Hz. destruct (notbot_inv X HX) as [HXo [HXl HXu]].
  unfold fdpiece, isbot; cbn [fst snd]. intros [Hc|[Hc|Hc]].
  - apply Hc. apply zle_add_sub. apply zmul_succ_gap; assumption.
  - exact (zmul_notPInf (fst X) z0 HXl Hz Hc).
  - apply (zsub_one_notNInf (zmul (zadd (snd X) (Fin 1)) (Fin z0))); [| exact Hc].
    apply zmul_notNInf; [apply zadd_one_notNInf; exact HXu | exact Hz].
Qed.

Lemma fdpiece_meet (X Y Zd : Itv) (z0 : Z) :
  ~ isbot X -> ~ isbot Y -> igam (fdA1 X Y Zd) z0 ->
  ~ isbot (imeet Y (fdpiece X z0)).
Proof.
  intros HX HY Hz0.
  destruct (fdA1_cond X Y Zd z0 HX HY Hz0) as [H0 [_ [Hlo Hhi]]].
  apply imeet_nonbot.
  - exact HY.
  - apply fdpiece_nobot; assumption.
  - unfold fdpiece; cbn [snd]. apply zlt_sub_one. exact Hhi.
  - unfold fdpiece; cbn [fst]. exact Hlo.
Qed.

Lemma fdpiece_support (X Y Zd : Itv) (z0 v : Z) :
  ~ isbot X -> ~ isbot Y -> igam (fdA1 X Y Zd) z0 ->
  igam (imeet Y (fdpiece X z0)) v ->
  igam Y v /\ igam X (dfloor v z0) /\ 0 < z0 /\ igam Zd z0.
Proof.
  intros HX HY Hz0 Hv.
  destruct (fdA1_cond X Y Zd z0 HX HY Hz0) as [H0 [HZ0 _]].
  apply igam_imeet in Hv. destruct Hv as [HvY HvP].
  unfold igam, fdpiece in HvP; cbn [fst snd] in HvP. destruct HvP as [Hp1 Hp2].
  assert (Hp3 : ~ zle (zmul (zadd (snd X) (Fin 1)) (Fin z0)) (Fin v)).
  { intros Hc. apply (zadd_one_absurd (Fin v) (zmul (zadd (snd X) (Fin 1)) (Fin z0))).
    - discriminate.
    - apply zmul_notNInf;
        [apply zadd_one_notNInf; exact (proj2 (proj2 (notbot_inv X HX))) | exact H0].
    - apply zle_add_sub. exact Hp2.
    - exact Hc. }
  destruct (piece_support X z0 v H0 HX Hp1 Hp3) as [Hx _].
  split; [exact HvY | split; [exact Hx | split; [exact H0 | exact HZ0]]].
Qed.

(** Soundness of the narrowing of the numerator. *)
Lemma fdA2_sound (X Y Zd : Itv) (xv yv zv : Z) :
  ~ isbot X -> ~ isbot Y ->
  igam X xv -> igam Y yv -> igam Zd zv -> 0 < zv -> xv = dfloor yv zv ->
  igam (fdA2 X Y Zd) yv.
Proof.
  intros HX HY Hx Hy Hz H0 Hr.
  assert (HA1 : igam (fdA1 X Y Zd) zv).
  { apply (proj2 (fdA1_sol X Y Zd zv HX HY)).
    split; [exact Hz | split; [exact H0 |]].
    exists xv, yv. split; [exact Hx | split; [exact Hy | exact Hr]]. }
  rewrite (fdA2_eq X Y Zd (igam_notbot _ _ HA1)).
  apply igam_imeet. split; [exact Hy |].
  unfold ifnumMax, igam; cbn [fst snd]. split.
  - eapply zle_trans; [apply (zmul_mono_glb (fdA1 X Y Zd) (fst X) zv HA1) |].
    eapply zle_trans; [apply (zmul_mono_pos (fst X) (Fin xv) zv H0 (proj1 Hx)) |].
    rewrite zmul_fin. simpl. subst xv. apply dfloor_lb. lia.
  - apply zle_add_sub.
    eapply zle_trans;
      [| apply (zmul_mono_lub (fdA1 X Y Zd) (zadd (snd X) (Fin 1)) zv HA1)].
    eapply zle_trans;
      [| apply (zmul_mono_pos (zadd (Fin xv) (Fin 1)) (zadd (snd X) (Fin 1)) zv H0
                  (zadd_one_mono _ _ (proj2 Hx)))].
    change (zadd (Fin xv) (Fin 1)) with (Fin (xv + 1)).
    rewrite zmul_fin. simpl. subst xv.
    pose proof (dfloor_ub yv zv H0). lia.
Qed.

(** Density of the lower bound of the narrowed numerator. *)
Lemma fdA2_small (X Y Zd : Itv) (e : zinf) :
  ~ isbot X -> ~ isbot Y -> ~ isbot (fdA1 X Y Zd) ->
  ~ zle e (fst (fdA2 X Y Zd)) ->
  exists yv zv, igam Y yv /\ igam Zd zv /\ 0 < zv /\ igam X (dfloor yv zv)
                /\ ~ zle e (Fin yv).
Proof.
  intros HX HY HA1 He.
  rewrite (fdA2_eq X Y Zd HA1) in He.
  unfold ifnumMax, imeet, imeetp in He; cbn [fst snd] in He.
  assert (HeY : ~ zle e (fst Y)).
  { intros Hc. apply He. eapply zle_trans; [exact Hc | apply zmax_ge_l]. }
  assert (HeL : ~ zle e (zmin (zmul (fst X) (fst (fdA1 X Y Zd)))
                              (zmul (fst X) (snd (fdA1 X Y Zd))))).
  { intros Hc. apply He. eapply zle_trans; [exact Hc | apply zmax_ge_r]. }
  assert (Hex : exists z0, igam (fdA1 X Y Zd) z0 /\ ~ zle e (zmul (fst X) (Fin z0))).
  { apply NNPP. intros Hc. apply HeL. apply zmul_glb; [exact HA1 |].
    intros r Hr. apply NNPP. intros Hc2. apply Hc. exists r. split; assumption. }
  destruct Hex as [z0 [Hz0 Hez0]].
  assert (HM : ~ isbot (imeet Y (fdpiece X z0)))
    by exact (fdpiece_meet X Y Zd z0 HX HY Hz0).
  assert (HeM : ~ zle e (fst (imeet Y (fdpiece X z0)))).
  { unfold imeet, imeetp; cbn [fst snd].
    destruct (zmax_case (fst Y) (fst (fdpiece X z0))) as [E|E]; rewrite E.
    - exact HeY.
    - unfold fdpiece; cbn [fst]. exact Hez0. }
  destruct (itv_small _ e HM HeM) as [v [Hv Hev]].
  destruct (fdpiece_support X Y Zd z0 v HX HY Hz0 Hv) as [HvY [HvX [H0 HZ0]]].
  exists v, z0.
  split; [exact HvY | split; [exact HZ0 | split; [exact H0 |
    split; [exact HvX | exact Hev]]]].
Qed.

Lemma fdA2_large (X Y Zd : Itv) (e : zinf) :
  ~ isbot X -> ~ isbot Y -> ~ isbot (fdA1 X Y Zd) ->
  ~ zle (snd (fdA2 X Y Zd)) e ->
  exists yv zv, igam Y yv /\ igam Zd zv /\ 0 < zv /\ igam X (dfloor yv zv)
                /\ ~ zle (Fin yv) e.
Proof.
  intros HX HY HA1 He.
  rewrite (fdA2_eq X Y Zd HA1) in He.
  unfold ifnumMax, imeet, imeetp in He; cbn [fst snd] in He.
  assert (HeY : ~ zle (snd Y) e).
  { intros Hc. apply He. eapply zle_trans; [apply zmin_le_l | exact Hc]. }
  assert (HeL : ~ zle (zsub (zmax (zmul (zadd (snd X) (Fin 1)) (fst (fdA1 X Y Zd)))
                                  (zmul (zadd (snd X) (Fin 1)) (snd (fdA1 X Y Zd))))
                            (Fin 1)) e).
  { intros Hc. apply He. eapply zle_trans; [apply zmin_le_r | exact Hc]. }
  assert (Hex : exists z0, igam (fdA1 X Y Zd) z0 /\
                  ~ zle (zsub (zmul (zadd (snd X) (Fin 1)) (Fin z0)) (Fin 1)) e).
  { apply NNPP. intros Hc. apply HeL. apply zle_sub_add.
    apply zmul_lub; [exact HA1 |]. intros r Hr. apply zle_sub_add.
    apply NNPP. intros Hc2. apply Hc. exists r. split; assumption. }
  destruct Hex as [z0 [Hz0 Hez0]].
  assert (HM : ~ isbot (imeet Y (fdpiece X z0)))
    by exact (fdpiece_meet X Y Zd z0 HX HY Hz0).
  assert (HeM : ~ zle (snd (imeet Y (fdpiece X z0))) e).
  { unfold imeet, imeetp; cbn [fst snd].
    destruct (zmin_case (snd Y) (snd (fdpiece X z0))) as [E|E]; rewrite E.
    - exact HeY.
    - unfold fdpiece; cbn [snd]. exact Hez0. }
  destruct (itv_large _ e HM HeM) as [v [Hv Hev]].
  destruct (fdpiece_support X Y Zd z0 v HX HY Hz0 Hv) as [HvY [HvX [H0 HZ0]]].
  exists v, z0.
  split; [exact HvY | split; [exact HZ0 | split; [exact H0 |
    split; [exact HvX | exact Hev]]]].
Qed.

Lemma zfdiv_mono_num2 (a b c : zinf) :
  zle a b -> zle (Fin 1) c -> zle (zfdiv a c) (zfdiv b c).
Proof.
  intros Hab Hc. destruct c as [|s|]; [simpl in Hc; tauto | |].
  - apply zfdiv_mono_num; [simpl in Hc; lia | exact Hab].
  - destruct (classic (zle (Fin 0) a)) as [H0|H0].
    + rewrite (zfdiv_by_PInf_nonneg a H0).
      rewrite (zfdiv_by_PInf_nonneg b (zle_trans _ _ _ H0 Hab)). apply zle_refl.
    + rewrite (zfdiv_by_PInf_neg a H0).
      destruct (classic (zle (Fin 0) b)) as [H1|H1].
      * rewrite (zfdiv_by_PInf_nonneg b H1). simpl. lia.
      * rewrite (zfdiv_by_PInf_neg b H1). apply zle_refl.
Qed.

(** The extremal quotients are reached at the extremal numerator. *)
Lemma ifdivP_fst_ge (Yi Zi : Itv) :
  zle (fst Yi) (snd Yi) -> zle (Fin 1) (fst Zi) -> zle (Fin 1) (snd Zi) ->
  zle (zmin (zfdiv (fst Yi) (fst Zi)) (zfdiv (fst Yi) (snd Zi))) (fst (ifdivP Yi Zi)).
Proof.
  intros HY H1 H2. unfold ifdivP, zmin4; cbn [fst snd].
  apply zmin_glb; [apply zle_refl |].
  apply zmin_mono; apply zfdiv_mono_num2; assumption.
Qed.

Lemma ifdivP_snd_le (Yi Zi : Itv) :
  zle (fst Yi) (snd Yi) -> zle (Fin 1) (fst Zi) -> zle (Fin 1) (snd Zi) ->
  zle (snd (ifdivP Yi Zi)) (zmax (zfdiv (snd Yi) (fst Zi)) (zfdiv (snd Yi) (snd Zi))).
Proof.
  intros HY H1 H2. unfold ifdivP, zmax4; cbn [fst snd].
  apply zmax_lub; [| apply zle_refl].
  apply zmax_mono; apply zfdiv_mono_num2; assumption.
Qed.

Lemma fdA1_one_snd (X Y Zd : Itv) :
  ~ isbot (fdA1 X Y Zd) -> zle (Fin 1) (snd (fdA1 X Y Zd)).
Proof.
  intros H. eapply zle_trans; [apply fdA1_one | apply (proj1 (notbot_inv _ H))].
Qed.

(** Soundness of the narrowing of the quotient. *)
Lemma fdA3_sound (X Y Zd : Itv) (xv yv zv : Z) :
  ~ isbot X -> ~ isbot Y ->
  igam X xv -> igam Y yv -> igam Zd zv -> 0 < zv -> xv = dfloor yv zv ->
  igam (fdA3 X Y Zd) xv.
Proof.
  intros HX HY Hx Hy Hz H0 Hr.
  assert (HA1 : igam (fdA1 X Y Zd) zv).
  { apply (proj2 (fdA1_sol X Y Zd zv HX HY)).
    split; [exact Hz | split; [exact H0 |]].
    exists xv, yv. split; [exact Hx | split; [exact Hy | exact Hr]]. }
  assert (HA2 : igam (fdA2 X Y Zd) yv)
    by exact (fdA2_sound X Y Zd xv yv zv HX HY Hx Hy Hz H0 Hr).
  unfold fdA3. apply igam_imeet. split; [exact Hx |].
  unfold ifdivP, igam, zmin4, zmax4; cbn [fst snd]. subst xv. split.
  - eapply zle_trans; [apply zmin_le_l |].
    eapply zle_trans;
      [apply (zfdiv_den_glb (fdA1 X Y Zd) (fst (fdA2 X Y Zd)) zv
                (fdA1_one X Y Zd) HA1) |].
    rewrite <- zfdiv_fin.
    apply zfdiv_mono_num; [exact H0 | exact (proj1 HA2)].
  - eapply zle_trans; [| apply zmax_ge_r].
    eapply zle_trans;
      [| apply (zfdiv_den_lub (fdA1 X Y Zd) (snd (fdA2 X Y Zd)) zv
                  (fdA1_one X Y Zd) HA1)].
    rewrite <- zfdiv_fin.
    apply zfdiv_mono_num; [exact H0 | exact (proj2 HA2)].
Qed.

(** For a fixed denominator [z0], the quotients obtained from [fdA2]. *)
Definition fdqpiece (A2i : Itv) (z0 : Z) : Itv :=
  (zfdiv (fst A2i) (Fin z0), zfdiv (snd A2i) (Fin z0)).

Lemma fdqpiece_nobot (A2i : Itv) (z0 : Z) :
  ~ isbot A2i -> 0 < z0 -> ~ isbot (fdqpiece A2i z0).
Proof.
  intros H Hz. destruct (notbot_inv A2i H) as [Ho [Hl Hu]].
  unfold fdqpiece, isbot; cbn [fst snd]. intros [Hc|[Hc|Hc]].
  - apply Hc. apply zfdiv_mono_num; assumption.
  - exact (zfdiv_pos_notPInf (fst A2i) z0 Hz Hl Hc).
  - exact (zfdiv_pos_notNInf (snd A2i) z0 Hz Hu Hc).
Qed.

Lemma fdqpiece_meet (X Y Zd : Itv) (z0 : Z) :
  ~ isbot X -> ~ isbot Y -> ~ isbot (fdA2 X Y Zd) -> igam (fdA1 X Y Zd) z0 ->
  ~ isbot (imeet X (fdqpiece (fdA2 X Y Zd) z0)).
Proof.
  intros HX HY H2 Hz0.
  destruct (fdA1_cond X Y Zd z0 HX HY Hz0) as [H0 _].
  destruct (fdA2_cond X Y Zd z0 HX HY Hz0) as [Hc1 Hc2].
  destruct (notbot_inv X HX) as [_ [HXl HXu]].
  destruct (notbot_inv (fdA2 X Y Zd) H2) as [_ [HA2l HA2u]].
  apply imeet_nonbot.
  - exact HX.
  - apply fdqpiece_nobot; assumption.
  - unfold fdqpiece; cbn [snd].
    apply (zmul_zfdiv_adj (fst X) (snd (fdA2 X Y Zd)) z0 H0 HXl HA2u). exact Hc1.
  - unfold fdqpiece; cbn [fst].
    apply (zfdiv_lt_adj (snd X) (fst (fdA2 X Y Zd)) z0 H0 HXu HA2l). exact Hc2.
Qed.

Lemma fdqpiece_support (X Y Zd : Itv) (z0 t : Z) :
  ~ isbot X -> ~ isbot Y -> ~ isbot (fdA2 X Y Zd) -> igam (fdA1 X Y Zd) z0 ->
  igam (imeet X (fdqpiece (fdA2 X Y Zd) z0)) t ->
  exists yv, igam X t /\ igam Y yv /\ igam Zd z0 /\ 0 < z0 /\ t = dfloor yv z0.
Proof.
  intros HX HY H2 Hz0 Ht.
  destruct (fdA1_cond X Y Zd z0 HX HY Hz0) as [H0 [HZ0 _]].
  apply igam_imeet in Ht. destruct Ht as [HtX HtK].
  unfold igam, fdqpiece in HtK; cbn [fst snd] in HtK.
  destruct (dfloor_surj (fdA2 X Y Zd) z0 t H0 H2 (proj1 HtK) (proj2 HtK))
    as [yv [Hy Hr]].
  assert (HyY : igam Y yv).
  { unfold fdA2 in Hy. apply igam_imeet in Hy. tauto. }
  exists yv. split; [exact HtX | split; [exact HyY |
    split; [exact HZ0 | split; [exact H0 | now rewrite Hr]]]].
Qed.

Lemma fdA3_small (X Y Zd : Itv) (e : zinf) :
  ~ isbot X -> ~ isbot Y -> ~ isbot (fdA1 X Y Zd) -> ~ isbot (fdA2 X Y Zd) ->
  ~ zle e (fst (fdA3 X Y Zd)) ->
  exists xv yv zv, igam X xv /\ igam Y yv /\ igam Zd zv /\ 0 < zv /\
                   xv = dfloor yv zv /\ ~ zle e (Fin xv).
Proof.
  intros HX HY H1 H2 He.
  unfold fdA3, imeet, imeetp in He; cbn [fst snd] in He.
  assert (HeX : ~ zle e (fst X)).
  { intros Hc. apply He. eapply zle_trans; [exact Hc | apply zmax_ge_l]. }
  assert (Hem : ~ zle e (fst (ifdivP (fdA2 X Y Zd) (fdA1 X Y Zd)))).
  { intros Hc. apply He. eapply zle_trans; [exact Hc | apply zmax_ge_r]. }
  assert (Hemin : ~ zle e (zmin (zfdiv (fst (fdA2 X Y Zd)) (fst (fdA1 X Y Zd)))
                                (zfdiv (fst (fdA2 X Y Zd)) (snd (fdA1 X Y Zd))))).
  { intros Hc. apply Hem. eapply zle_trans; [exact Hc |].
    apply ifdivP_fst_ge;
      [exact (proj1 (notbot_inv _ H2)) | apply fdA1_one | apply fdA1_one_snd; exact H1]. }
  destruct (den_small (fdA1 X Y Zd) (fst (fdA2 X Y Zd)) e H1 (fdA1_one X Y Zd)
              (proj1 (proj2 (notbot_inv _ H2))) Hemin) as [z0 [Hz0 Hez0]].
  assert (HM : ~ isbot (imeet X (fdqpiece (fdA2 X Y Zd) z0)))
    by exact (fdqpiece_meet X Y Zd z0 HX HY H2 Hz0).
  assert (HeM : ~ zle e (fst (imeet X (fdqpiece (fdA2 X Y Zd) z0)))).
  { unfold imeet, imeetp; cbn [fst snd].
    destruct (zmax_case (fst X) (fst (fdqpiece (fdA2 X Y Zd) z0))) as [E|E];
      rewrite E.
    - exact HeX.
    - unfold fdqpiece; cbn [fst]. exact Hez0. }
  destruct (itv_small _ e HM HeM) as [t [Ht Het]].
  destruct (fdqpiece_support X Y Zd z0 t HX HY H2 Hz0 Ht)
    as [yv [HtX [HyY [HZ0 [H0 Hr]]]]].
  exists t, yv, z0.
  split; [exact HtX | split; [exact HyY | split; [exact HZ0 |
    split; [exact H0 | split; [exact Hr | exact Het]]]]].
Qed.

Lemma fdA3_large (X Y Zd : Itv) (e : zinf) :
  ~ isbot X -> ~ isbot Y -> ~ isbot (fdA1 X Y Zd) -> ~ isbot (fdA2 X Y Zd) ->
  ~ zle (snd (fdA3 X Y Zd)) e ->
  exists xv yv zv, igam X xv /\ igam Y yv /\ igam Zd zv /\ 0 < zv /\
                   xv = dfloor yv zv /\ ~ zle (Fin xv) e.
Proof.
  intros HX HY H1 H2 He.
  unfold fdA3, imeet, imeetp in He; cbn [fst snd] in He.
  assert (HeX : ~ zle (snd X) e).
  { intros Hc. apply He. eapply zle_trans; [apply zmin_le_l | exact Hc]. }
  assert (Hem : ~ zle (snd (ifdivP (fdA2 X Y Zd) (fdA1 X Y Zd))) e).
  { intros Hc. apply He. eapply zle_trans; [apply zmin_le_r | exact Hc]. }
  assert (Hemax : ~ zle (zmax (zfdiv (snd (fdA2 X Y Zd)) (fst (fdA1 X Y Zd)))
                              (zfdiv (snd (fdA2 X Y Zd)) (snd (fdA1 X Y Zd)))) e).
  { intros Hc. apply Hem. eapply zle_trans; [| exact Hc].
    apply ifdivP_snd_le;
      [exact (proj1 (notbot_inv _ H2)) | apply fdA1_one | apply fdA1_one_snd; exact H1]. }
  destruct (den_large (fdA1 X Y Zd) (snd (fdA2 X Y Zd)) e H1 (fdA1_one X Y Zd)
              (proj2 (proj2 (notbot_inv _ H2))) Hemax) as [z0 [Hz0 Hez0]].
  assert (HM : ~ isbot (imeet X (fdqpiece (fdA2 X Y Zd) z0)))
    by exact (fdqpiece_meet X Y Zd z0 HX HY H2 Hz0).
  assert (HeM : ~ zle (snd (imeet X (fdqpiece (fdA2 X Y Zd) z0))) e).
  { unfold imeet, imeetp; cbn [fst snd].
    destruct (zmin_case (snd X) (snd (fdqpiece (fdA2 X Y Zd) z0))) as [E|E];
      rewrite E.
    - exact HeX.
    - unfold fdqpiece; cbn [snd]. exact Hez0. }
  destruct (itv_large _ e HM HeM) as [t [Ht Het]].
  destruct (fdqpiece_support X Y Zd z0 t HX HY H2 Hz0 Ht)
    as [yv [HtX [HyY [HZ0 [H0 Hr]]]]].
  exists t, yv, z0.
  split; [exact HtX | split; [exact HyY | split; [exact HZ0 |
    split; [exact H0 | split; [exact Hr | exact Het]]]]].
Qed.

(** *** The propagator of Figure 1-IV and its optimality *)

Definition isem_fdivP (x y z : V) : IDom -> IDom :=
  seqset z (fun d => ifdenP (d x) (d y))
    (seqset y (fun d => ifnumP (d x) (d z))
      (seqset x (fun d => ifdivP (d y) (d z)) (fun d => d))).

Lemma pw_red_fdivP (x y z : V) : pw_red (isem_fdivP x y z).
Proof.
  unfold isem_fdivP.
  apply pw_red_seqset, pw_red_seqset, pw_red_seqset, pw_red_id.
Qed.

Lemma fdiv_solset (d : IDom) (x y z : V) (xv yv zv : Z) :
  x <> y -> x <> z -> y <> z -> (forall u, ~ isbot (d u)) ->
  igam (d x) xv -> igam (d y) yv -> igam (d z) zv -> 0 < zv -> xv = dfloor yv zv ->
  solset (mkC x y z OFdivP) d x xv /\ solset (mkC x y z OFdivP) d y yv /\
  solset (mkC x y z OFdivP) d z zv.
Proof.
  intros Hxy Hxz Hyz Hnb Hx Hy Hz H0 Hr.
  assert (Hdom : forall u, igam (d u) (asn3 d x y z xv yv zv u))
    by (apply asn3_dom; assumption).
  assert (Hrel : rel (mkC x y z OFdivP) (asn3 d x y z xv yv zv)).
  { unfold rel; cbn [cx cy cz cop].
    rewrite asn3_x. rewrite asn3_y by congruence. rewrite asn3_z by congruence.
    split; [lia | exact Hr]. }
  split; [| split].
  - exists (asn3 d x y z xv yv zv). split; [split; assumption | apply asn3_x].
  - exists (asn3 d x y z xv yv zv).
    split; [split; assumption | apply asn3_y; congruence].
  - exists (asn3 d x y z xv yv zv).
    split; [split; assumption | apply asn3_z; congruence].
Qed.

Lemma fdiv_solset_other (d : IDom) (x y z : V) (xv yv zv : Z) (w : V) (v : Z) :
  x <> y -> x <> z -> y <> z -> (forall u, ~ isbot (d u)) ->
  igam (d x) xv -> igam (d y) yv -> igam (d z) zv -> 0 < zv -> xv = dfloor yv zv ->
  w <> x -> w <> y -> w <> z -> igam (d w) v ->
  solset (mkC x y z OFdivP) d w v.
Proof.
  intros Hxy Hxz Hyz Hnb Hx Hy Hz H0 Hr Hwx Hwy Hwz Hv.
  exists (aupd (asn3 d x y z xv yv zv) w v). split; [split |].
  - intros u. destruct (Veq_dec u w) as [E|E].
    + subst u. rewrite aupd_eq. exact Hv.
    + rewrite aupd_neq by exact E. apply asn3_dom; assumption.
  - unfold rel; cbn [cx cy cz cop].
    rewrite !aupd_neq by congruence.
    rewrite asn3_x. rewrite asn3_y by congruence. rewrite asn3_z by congruence.
    split; [lia | exact Hr].
  - apply aupd_eq.
Qed.

(** [CLAIM 15] Theorem 1: the propagator [fdiv+] of Figure 1-IV is the best
    interval propagator of [x = floor(y / z)] with [z >= 1]. *)
Theorem fdivP_best (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (isem_fdivP x y z d) (isem_best (mkC x y z OFdivP) d).
Proof.
  intros Hxy Hxz Hyz.
  destruct (classic (isbotI d)) as [Hbd|Hbd].
  { apply peq_bot; [apply pw_red_isbotI; [apply pw_red_fdivP | exact Hbd]
                   | now apply isbotI_best]. }
  assert (Hnb : forall u, ~ isbot (d u)) by (intros u Hu; apply Hbd; now exists u).
  set (c := mkC x y z OFdivP).
  set (A1 := imeet (d z) (ifdenP (d x) (d y))).
  set (A2 := imeet (d y) (ifnumP (d x) A1)).
  set (A3 := imeet (d x) (ifdivP A2 A1)).
  assert (SZ : forall a : Asn, (forall u, igam (d u) (a u)) -> rel c a -> igam A1 (a z)).
  { intros a Hdom Hr. unfold rel, c in Hr; cbn [cx cy cz cop] in Hr.
    destruct Hr as [H0 Hr].
    apply (proj2 (fdA1_sol (d x) (d y) (d z) (a z) (Hnb x) (Hnb y))).
    split; [apply Hdom | split; [lia |]].
    exists (a x), (a y). split; [apply Hdom | split; [apply Hdom | exact Hr]]. }
  assert (SY : forall a : Asn, (forall u, igam (d u) (a u)) -> rel c a -> igam A2 (a y)).
  { intros a Hdom Hr. unfold rel, c in Hr; cbn [cx cy cz cop] in Hr.
    destruct Hr as [H0 Hr].
    exact (fdA2_sound (d x) (d y) (d z) (a x) (a y) (a z) (Hnb x) (Hnb y)
             (Hdom x) (Hdom y) (Hdom z) ltac:(lia) Hr). }
  assert (SX : forall a : Asn, (forall u, igam (d u) (a u)) -> rel c a -> igam A3 (a x)).
  { intros a Hdom Hr. unfold rel, c in Hr; cbn [cx cy cz cop] in Hr.
    destruct Hr as [H0 Hr].
    exact (fdA3_sound (d x) (d y) (d z) (a x) (a y) (a z) (Hnb x) (Hnb y)
             (Hdom x) (Hdom y) (Hdom z) ltac:(lia) Hr). }
  destruct (classic (isbot A1)) as [HA1|HA1].
  { assert (E : isem_fdivP x y z d = upd d z A1) by (apply seqset_bot; exact HA1).
    apply peq_bot.
    - exists z. rewrite E, upd_eq. exact HA1.
    - apply (isbotI_best_var c d z). intros v [a [[Hdom Hr] Ha]].
      apply (proj1 (isbot_iff A1) HA1). exists v. rewrite <- Ha. now apply SZ. }
  set (d1 := upd d z A1).
  assert (Hd1x : d1 x = d x) by (apply upd_neq; congruence).
  assert (Hd1y : d1 y = d y) by (apply upd_neq; congruence).
  assert (Hd1z : d1 z = A1) by apply upd_eq.
  assert (HE2 : imeet (d1 y) (ifnumP (d1 x) (d1 z)) = A2).
  { rewrite Hd1x, Hd1y, Hd1z. reflexivity. }
  assert (Estep1 : isem_fdivP x y z d =
                   seqset y (fun dd => ifnumP (dd x) (dd z))
                           (seqset x (fun dd => ifdivP (dd y) (dd z)) (fun dd => dd)) d1).
  { unfold isem_fdivP. apply seqset_nobot. exact HA1. }
  destruct (classic (isbot A2)) as [HA2|HA2].
  { assert (E : isem_fdivP x y z d = upd d1 y A2).
    { rewrite Estep1, (seqset_bot y (fun dd => ifnumP (dd x) (dd z)) _ d1)
        by (rewrite HE2; exact HA2). now rewrite HE2. }
    apply peq_bot.
    - exists y. rewrite E, upd_eq. exact HA2.
    - apply (isbotI_best_var c d y). intros v [a [[Hdom Hr] Ha]].
      apply (proj1 (isbot_iff A2) HA2). exists v. rewrite <- Ha. now apply SY. }
  set (d2 := upd d1 y A2).
  assert (Hd2x : d2 x = d x) by (unfold d2; rewrite upd_neq by congruence; exact Hd1x).
  assert (Hd2y : d2 y = A2) by apply upd_eq.
  assert (Hd2z : d2 z = A1) by (unfold d2; rewrite upd_neq by congruence; exact Hd1z).
  assert (HE3 : imeet (d2 x) (ifdivP (d2 y) (d2 z)) = A3).
  { rewrite Hd2x, Hd2y, Hd2z. reflexivity. }
  assert (Estep2 : isem_fdivP x y z d = upd d2 x A3).
  { rewrite Estep1, (seqset_nobot y (fun dd => ifnumP (dd x) (dd z)) _ d1)
      by (rewrite HE2; exact HA2).
    rewrite HE2. fold d2.
    destruct (classic (isbot A3)) as [HA3|HA3].
    - rewrite (seqset_bot x (fun dd => ifdivP (dd y) (dd z)) _ d2)
        by (rewrite HE3; exact HA3). now rewrite HE3.
    - rewrite (seqset_nobot x (fun dd => ifdivP (dd y) (dd z)) _ d2)
        by (rewrite HE3; exact HA3). now rewrite HE3. }
  set (d3 := upd d2 x A3).
  assert (Hd3x : d3 x = A3) by apply upd_eq.
  assert (Hd3y : d3 y = A2) by (unfold d3; rewrite upd_neq by congruence; exact Hd2y).
  assert (Hd3z : d3 z = A1) by (unfold d3; rewrite upd_neq by congruence; exact Hd2z).
  assert (Hd3o : forall u, u <> x -> u <> y -> u <> z -> d3 u = d u).
  { intros u H1 H2 H3. unfold d3, d2, d1.
    rewrite upd_neq by congruence. rewrite upd_neq by congruence.
    rewrite upd_neq by congruence. reflexivity. }
  destruct (classic (isbot A3)) as [HA3|HA3].
  { apply peq_bot.
    - exists x. rewrite Estep2. fold d3. rewrite Hd3x. exact HA3.
    - apply (isbotI_best_var c d x). intros v [a [[Hdom Hr] Ha]].
      apply (proj1 (isbot_iff A3) HA3). exists v. rewrite <- Ha. now apply SX. }
  (* A solution always exists in this case. *)
  destruct (notbot_nonempty A1 HA1) as [z0 Hz0].
  destruct (proj1 (fdA1_sol (d x) (d y) (d z) z0 (Hnb x) (Hnb y)) Hz0)
    as [HZ0 [H00 [x0 [y0 [Hx0 [Hy0 Hr0]]]]]].
  rewrite Estep2. fold d3. apply (best_via_dense c d d3).
  - (* soundness *)
    intros w v [a [[Hdom Hr] Ha]].
    destruct (Veq_dec w x) as [E|E].
    { subst w. rewrite Hd3x, <- Ha. now apply SX. }
    destruct (Veq_dec w y) as [E'|E'].
    { subst w. rewrite Hd3y, <- Ha. now apply SY. }
    destruct (Veq_dec w z) as [E''|E''].
    { subst w. rewrite Hd3z, <- Ha. now apply SZ. }
    rewrite Hd3o by auto. rewrite <- Ha. apply Hdom.
  - (* density of the lower bounds *)
    intros w e Hnbw He.
    destruct (Veq_dec w x) as [E|E].
    { subst w. rewrite Hd3x in He.
      destruct (fdA3_small (d x) (d y) (d z) e (Hnb x) (Hnb y) HA1 HA2 He)
        as [xv [yv [zv [Hx [Hy [Hz [H0 [Hr Hev]]]]]]]].
      exists xv. split; [| exact Hev].
      exact (proj1 (fdiv_solset d x y z xv yv zv Hxy Hxz Hyz Hnb Hx Hy Hz H0 Hr)). }
    destruct (Veq_dec w y) as [E'|E'].
    { subst w. rewrite Hd3y in He.
      destruct (fdA2_small (d x) (d y) (d z) e (Hnb x) (Hnb y) HA1 He)
        as [yv [zv [Hy [Hz [H0 [Hx Hev]]]]]].
      exists yv. split; [| exact Hev].
      exact (proj1 (proj2 (fdiv_solset d x y z (dfloor yv zv) yv zv
                             Hxy Hxz Hyz Hnb Hx Hy Hz H0 eq_refl))). }
    destruct (Veq_dec w z) as [E''|E''].
    { subst w. rewrite Hd3z in He.
      destruct (itv_small A1 e HA1 He) as [v [Hv Hev]].
      destruct (proj1 (fdA1_sol (d x) (d y) (d z) v (Hnb x) (Hnb y)) Hv)
        as [HZv [H0 [xv [yv [Hx [Hy Hr]]]]]].
      exists v. split; [| exact Hev].
      exact (proj2 (proj2 (fdiv_solset d x y z xv yv v
                             Hxy Hxz Hyz Hnb Hx Hy HZv H0 Hr))). }
    rewrite Hd3o in He by auto.
    destruct (itv_small (d w) e (Hnb w) He) as [v [Hv Hev]].
    exists v. split; [| exact Hev].
    exact (fdiv_solset_other d x y z x0 y0 z0 w v Hxy Hxz Hyz Hnb Hx0 Hy0 HZ0
             H00 Hr0 E E' E'' Hv).
  - (* density of the upper bounds *)
    intros w e Hnbw He.
    destruct (Veq_dec w x) as [E|E].
    { subst w. rewrite Hd3x in He.
      destruct (fdA3_large (d x) (d y) (d z) e (Hnb x) (Hnb y) HA1 HA2 He)
        as [xv [yv [zv [Hx [Hy [Hz [H0 [Hr Hev]]]]]]]].
      exists xv. split; [| exact Hev].
      exact (proj1 (fdiv_solset d x y z xv yv zv Hxy Hxz Hyz Hnb Hx Hy Hz H0 Hr)). }
    destruct (Veq_dec w y) as [E'|E'].
    { subst w. rewrite Hd3y in He.
      destruct (fdA2_large (d x) (d y) (d z) e (Hnb x) (Hnb y) HA1 He)
        as [yv [zv [Hy [Hz [H0 [Hx Hev]]]]]].
      exists yv. split; [| exact Hev].
      exact (proj1 (proj2 (fdiv_solset d x y z (dfloor yv zv) yv zv
                             Hxy Hxz Hyz Hnb Hx Hy Hz H0 eq_refl))). }
    destruct (Veq_dec w z) as [E''|E''].
    { subst w. rewrite Hd3z in He.
      destruct (itv_large A1 e HA1 He) as [v [Hv Hev]].
      destruct (proj1 (fdA1_sol (d x) (d y) (d z) v (Hnb x) (Hnb y)) Hv)
        as [HZv [H0 [xv [yv [Hx [Hy Hr]]]]]].
      exists v. split; [| exact Hev].
      exact (proj2 (proj2 (fdiv_solset d x y z xv yv v
                             Hxy Hxz Hyz Hnb Hx Hy HZv H0 Hr))). }
    rewrite Hd3o in He by auto.
    destruct (itv_large (d w) e (Hnb w) He) as [v [Hv Hev]].
    exists v. split; [| exact Hev].
    exact (fdiv_solset_other d x y z x0 y0 z0 w v Hxy Hxz Hyz Hnb Hx0 Hy0 HZ0
             H00 Hr0 E E' E'' Hv).
Qed.

(** ** Part 10: the four general division propagators

    They are obtained from [fdiv+] by negating some of the variables (which
    turns one rounding into another, and a negative denominator into a
    positive one) and by joining the resulting propagators. *)

Definition flipa (sg : V -> bool) (a : Asn) : Asn :=
  fun u => if sg u then - (a u) else a u.

Definition flipd (sg : V -> bool) (d : IDom) : IDom :=
  fun u => if sg u then ineg (d u) else d u.

Lemma ineg_invol (i : Itv) : ineg (ineg i) = i.
Proof. destruct i as [a b]. unfold ineg; cbn [fst snd]. now rewrite !zneg_involutive. Qed.

Lemma flipa_invol (sg : V -> bool) (a : Asn) : flipa sg (flipa sg a) = a.
Proof.
  apply functional_extensionality. intros u. unfold flipa.
  destruct (sg u); [lia | reflexivity].
Qed.

Lemma flipd_invol (sg : V -> bool) (d : IDom) : flipd sg (flipd sg d) = d.
Proof.
  apply functional_extensionality. intros u. unfold flipd.
  destruct (sg u); [apply ineg_invol | reflexivity].
Qed.

Lemma flipd_gam (sg : V -> bool) (d : IDom) (a : Asn) :
  (forall u, igam (flipd sg d u) (a u)) <-> (forall u, igam (d u) (flipa sg a u)).
Proof.
  unfold flipd, flipa. split; intros H u; specialize (H u); destruct (sg u).
  - now apply igam_ineg.
  - exact H.
  - apply igam_ineg. exact H.
  - exact H.
Qed.

Lemma ineg_mono (i j : Itv) : ile i j -> ile (ineg i) (ineg j).
Proof.
  intros H. apply ile_gam. intros v Hv. apply igam_ineg.
  apply (proj1 (ile_gam i j) H). now apply igam_ineg in Hv.
Qed.

Lemma ineg_peq (i j : Itv) : peq (P := ILat) i j -> peq (P := ILat) (ineg i) (ineg j).
Proof. intros [H1 H2]. split; now apply ineg_mono. Qed.

Lemma alphai_neg (S : PZ) :
  peq (P := ILat) (alphai (fun v => S (- v))) (ineg (alphai S)).
Proof.
  assert (K : forall T : PZ, ile (alphai (fun v => T (- v))) (ineg (alphai T))).
  { intros T. apply Galois_i_adj. intros v Hv. apply igam_ineg.
    apply igam_alphai. exact Hv. }
  split; [apply K |].
  pose proof (K (fun v => S (- v))) as K1. cbn beta in K1.
  assert (E : ile (alphai S) (alphai (fun v => S (- - v)))).
  { apply (alphai_ext S (fun v => S (- - v))). intros w. now rewrite Z.opp_involutive. }
  assert (K2 : ile (alphai S) (ineg (alphai (fun v => S (- v))))).
  { eapply ile_trans; [exact E | exact K1]. }
  apply ineg_mono in K2. rewrite ineg_invol in K2. exact K2.
Qed.

(** A generalized constraint is an arbitrary relation between assignments;
    this is needed because the sign cases of a division are not themselves
    constraints of the language. *)
Definition gsolset (R : Asn -> Prop) (d : IDom) (w : V) : PZ :=
  fun v => exists a, ((forall u, igam (d u) (a u)) /\ R a) /\ a w = v.

Definition gbest (R : Asn -> Prop) (d : IDom) : IDom :=
  fun w => alphai (gsolset R d w).

Lemma gbest_best (c : constr) (d : IDom) :
  peq (P := IDom) (gbest (rel c) d) (isem_best c d).
Proof.
  apply peq_pointwise. intros w. rewrite isem_best_char. unfold gbest.
  apply alphai_ext. intros v. unfold gsolset, solset. tauto.
Qed.

Lemma best_flip (sg : V -> bool) (R R' : Asn -> Prop) (d : IDom) :
  (forall a, R a <-> R' (flipa sg a)) ->
  peq (P := IDom) (gbest R d) (flipd sg (gbest R' (flipd sg d))).
Proof.
  intros H. apply peq_pointwise. intros w.
  assert (Key : forall v, gsolset R' (flipd sg d) w v <->
                          gsolset R d w (if sg w then - v else v)).
  { intros v. split.
    - intros [a' [[Hdom Hr] Ha]]. exists (flipa sg a'). split; [split |].
      + apply (proj1 (flipd_gam sg d a')). exact Hdom.
      + apply H. rewrite flipa_invol. exact Hr.
      + unfold flipa. rewrite Ha. reflexivity.
    - intros [a [[Hdom Hr] Ha]]. exists (flipa sg a). split; [split |].
      + apply (proj2 (flipd_gam sg d (flipa sg a))). rewrite flipa_invol. exact Hdom.
      + now apply H.
      + unfold flipa. destruct (sg w); [lia | exact Ha]. }
  unfold flipd at 1, gbest. destruct (sg w) eqn:E.
  - assert (E1 : peq (P := ILat) (alphai (gsolset R' (flipd sg d) w))
                     (alphai (fun v => gsolset R d w (- v))))
      by (apply alphai_ext; intros v; apply Key).
    assert (E3 : peq (P := ILat) (alphai (gsolset R' (flipd sg d) w))
                     (ineg (alphai (gsolset R d w))))
      by exact (peq_trans _ _ _ E1 (alphai_neg (gsolset R d w))).
    apply ineg_peq in E3. rewrite ineg_invol in E3.
    apply peq_sym. exact E3.
  - apply peq_sym. apply alphai_ext. intros v. apply Key.
Qed.

Definition conjflip (sg : V -> bool) (p : IDom -> IDom) : IDom -> IDom :=
  fun d => flipd sg (p (flipd sg d)).

Lemma flipd_isbotI (sg : V -> bool) (d : IDom) : isbotI (flipd sg d) <-> isbotI d.
Proof.
  unfold isbotI, flipd. split; intros [u Hu]; exists u; destruct (sg u);
    try (now apply isbot_ineg in Hu); try (now apply isbot_ineg); exact Hu.
Qed.

Lemma flipd_peq (sg : V -> bool) (d d' : IDom) :
  peq (P := IDom) d d' -> peq (P := IDom) (flipd sg d) (flipd sg d').
Proof.
  assert (K : forall e e' : IDom, ileI e e' -> ileI (flipd sg e) (flipd sg e')).
  { intros e e' [Hb|Hb].
    - left. now apply flipd_isbotI.
    - right. intros u. unfold flipd. destruct (sg u);
        [apply ineg_mono | ]; apply Hb. }
  intros [H1 H2]. split; now apply K.
Qed.

(** *** Restriction of one variable by an interval *)

Definition restr (w : V) (i : Itv) (d : IDom) : IDom := upd d w (imeet (d w) i).

Lemma restr_gam (w : V) (i : Itv) (d : IDom) (a : Asn) :
  (forall u, igam (restr w i d u) (a u)) <->
  ((forall u, igam (d u) (a u)) /\ igam i (a w)).
Proof.
  unfold restr. split.
  - intros H. split.
    + intros u. destruct (Veq_dec w u) as [E|E].
      * subst u. specialize (H w). rewrite upd_eq in H.
        apply igam_imeet in H. tauto.
      * specialize (H u). rewrite upd_neq in H by exact E. exact H.
    + specialize (H w). rewrite upd_eq in H. apply igam_imeet in H. tauto.
  - intros [H1 H2] u. destruct (Veq_dec w u) as [E|E].
    + subst u. rewrite upd_eq. apply igam_imeet. split; [apply H1 | exact H2].
    + rewrite upd_neq by exact E. apply H1.
Qed.

Lemma best_restr (R R' : Asn -> Prop) (w : V) (i : Itv) (d : IDom) :
  (forall a, R a <-> (R' a /\ igam i (a w))) ->
  peq (P := IDom) (gbest R d) (gbest R' (restr w i d)).
Proof.
  intros H. apply peq_pointwise. intros u. unfold gbest.
  apply alphai_ext. intros v. unfold gsolset. split.
  - intros [a [[Hdom Hr] Ha]]. apply H in Hr. exists a.
    split; [split; [apply restr_gam; split; [exact Hdom | tauto] | tauto] | exact Ha].
  - intros [a [[Hdom Hr] Ha]]. apply restr_gam in Hdom. exists a.
    split; [split; [tauto | apply H; split; [exact Hr | tauto]] | exact Ha].
Qed.

(** *** Pointwise join of two propagators (the operator [⊔̈]) *)

Definition pjoin (p q : IDom -> IDom) : IDom -> IDom :=
  fun d => cond (isbotI (p d)) (q d)
                (cond (isbotI (q d)) (p d) (fun u => ijoin (p d u) (q d u))).

Lemma peq_isbotI (d d' : IDom) :
  peq (P := IDom) d d' -> (isbotI d <-> isbotI d').
Proof.
  intros [H1 H2]. split; intros Hb.
  - destruct H2 as [Hb2|Hb2]; [exact Hb2 |].
    destruct Hb as [u Hu]. exists u.
    apply (isbot_mono (d' u) (d u)); [apply ile_gam, Hb2 | exact Hu].
  - destruct H1 as [Hb1|Hb1]; [exact Hb1 |].
    destruct Hb as [u Hu]. exists u.
    apply (isbot_mono (d u) (d' u)); [apply ile_gam, Hb1 | exact Hu].
Qed.

Lemma peq_pointwise_inv (d d' : IDom) :
  ~ isbotI d -> peq (P := IDom) d d' -> forall u, peq (P := ILat) (d u) (d' u).
Proof.
  intros Hnb Hpq u. destruct Hpq as [H1 H2]. split.
  - destruct H1 as [Hb|Hb]; [tauto | apply Hb].
  - destruct H2 as [Hb|Hb]; [| apply Hb].
    exfalso. apply Hnb. destruct H1 as [Hb1|Hb1]; [exact Hb1 |].
    destruct Hb as [u0 Hu0]. exists u0.
    apply (isbot_mono (d u0) (d' u0)); [apply ile_gam, Hb1 | exact Hu0].
Qed.

Lemma ijoin_peq (i i' j j' : Itv) :
  peq (P := ILat) i i' -> peq (P := ILat) j j' ->
  peq (P := ILat) (ijoin i j) (ijoin i' j').
Proof.
  intros [Hi1 Hi2] [Hj1 Hj2]. split; apply ijoin_lub.
  - eapply ile_trans; [exact Hi1 | apply ijoin_ge_l].
  - eapply ile_trans; [exact Hj1 | apply ijoin_ge_r].
  - eapply ile_trans; [exact Hi2 | apply ijoin_ge_l].
  - eapply ile_trans; [exact Hj2 | apply ijoin_ge_r].
Qed.

Lemma alphai_union (S T : PZ) :
  peq (P := ILat) (alphai (fun v => S v \/ T v)) (ijoin (alphai S) (alphai T)).
Proof.
  split.
  - apply Galois_i_adj. intros v [Hv|Hv].
    + apply (proj1 (ile_gam _ _) (ijoin_ge_l (alphai S) (alphai T))).
      now apply igam_alphai.
    + apply (proj1 (ile_gam _ _) (ijoin_ge_r (alphai S) (alphai T))).
      now apply igam_alphai.
  - apply ijoin_lub; apply Galois_i_adj; intros v Hv; apply igam_alphai;
      [now left | now right].
Qed.

Lemma isbotI_gbest_iff (w0 : V) (R : Asn -> Prop) (d : IDom) :
  isbotI (gbest R d) <->
  ~ (exists a, (forall u, igam (d u) (a u)) /\ R a).
Proof.
  split.
  - intros [u Hu] [a [Hdom Hr]]. unfold gbest in Hu.
    apply (proj1 (isbot_alphai _) Hu). exists (a u), a.
    split; [split; assumption | reflexivity].
  - intros H. exists w0. unfold gbest. apply isbot_alphai.
    intros [v [a [[Hdom Hr] Ha]]]. apply H. exists a. split; assumption.
Qed.

(** The join of the best propagators of a case split is the best propagator. *)
Lemma pjoin_best (w0 : V) (R R1 R2 : Asn -> Prop) (p1 p2 : IDom -> IDom)
  (d : IDom) :
  (forall a, R a <-> (R1 a \/ R2 a)) ->
  peq (P := IDom) (p1 d) (gbest R1 d) ->
  peq (P := IDom) (p2 d) (gbest R2 d) ->
  peq (P := IDom) (pjoin p1 p2 d) (gbest R d).
Proof.
  intros H H1 H2. unfold pjoin.
  destruct (classic (isbotI (p1 d))) as [Hb1|Hb1].
  { rewrite cond_true by exact Hb1.
    assert (Hno : ~ (exists a, (forall u, igam (d u) (a u)) /\ R1 a))
      by (apply (isbotI_gbest_iff w0); apply (peq_isbotI (p1 d)); assumption).
    eapply peq_trans; [exact H2 |].
    apply peq_sym. apply peq_pointwise. intros w.
    unfold gbest. apply alphai_ext. intros v. unfold gsolset. split.
    - intros [a [[Hdom Hr] Ha]]. apply H in Hr. destruct Hr as [Hr|Hr].
      + exfalso. apply Hno. exists a. split; assumption.
      + exists a. split; [split; assumption | exact Ha].
    - intros [a [[Hdom Hr] Ha]]. exists a.
      split; [split; [exact Hdom | apply H; now right] | exact Ha]. }
  rewrite cond_false by exact Hb1.
  destruct (classic (isbotI (p2 d))) as [Hb2|Hb2].
  { rewrite cond_true by exact Hb2.
    assert (Hno : ~ (exists a, (forall u, igam (d u) (a u)) /\ R2 a))
      by (apply (isbotI_gbest_iff w0); apply (peq_isbotI (p2 d)); assumption).
    eapply peq_trans; [exact H1 |].
    apply peq_sym. apply peq_pointwise. intros w.
    unfold gbest. apply alphai_ext. intros v. unfold gsolset. split.
    - intros [a [[Hdom Hr] Ha]]. apply H in Hr. destruct Hr as [Hr|Hr].
      + exists a. split; [split; assumption | exact Ha].
      + exfalso. apply Hno. exists a. split; assumption.
    - intros [a [[Hdom Hr] Ha]]. exists a.
      split; [split; [exact Hdom | apply H; now left] | exact Ha]. }
  rewrite cond_false by exact Hb2.
  apply peq_pointwise. intros w.
  eapply peq_trans;
    [apply ijoin_peq; [apply (peq_pointwise_inv _ _ Hb1 H1)
                      | apply (peq_pointwise_inv _ _ Hb2 H2)] |].
  unfold gbest.
  eapply peq_trans; [apply peq_sym; apply alphai_union |].
  apply alphai_ext. intros v. unfold gsolset. split.
  - intros [[a [[Hdom Hr] Ha]]|[a [[Hdom Hr] Ha]]]; exists a;
      (split; [split; [exact Hdom | apply H] | exact Ha]); [now left | now right].
  - intros [a [[Hdom Hr] Ha]]. apply H in Hr. destruct Hr as [Hr|Hr];
      [left | right]; exists a; split; [split; assumption | exact Ha |
                                        split; assumption | exact Ha].
Qed.

(** *** Arithmetic of the four roundings under negation *)

Lemma dfloor_opp_opp (y z : Z) : z < 0 -> dfloor (- y) (- z) = dfloor y z.
Proof.
  intros Hz. assert (Hp : 0 < - z) by lia.
  apply Z.le_antisymm.
  - apply (div_le_iff_neg y z (dfloor (- y) (- z)) Hz).
    assert (Hb : (- z) * dfloor (- y) (- z) <= - y)
      by (apply (div_le_iff_pos (- y) (- z) (dfloor (- y) (- z)) Hp); lia).
    replace ((- z) * dfloor (- y) (- z)) with (- (z * dfloor (- y) (- z)))
      in Hb by ring.
    lia.
  - apply (div_le_iff_pos (- y) (- z) (dfloor y z) Hp).
    assert (Hb : y <= z * dfloor y z)
      by (apply (div_le_iff_neg y z (dfloor y z) Hz); lia).
    replace ((- z) * dfloor y z) with (- (z * dfloor y z)) by ring.
    lia.
Qed.

Lemma dceil_as_floor (y z : Z) : dceil y z = - dfloor (- y) z.
Proof. reflexivity. Qed.

Lemma dceil_opp_den (y z : Z) : z < 0 -> dceil y z = - dfloor y (- z).
Proof.
  intros Hz. pose proof (dfloor_opp_opp (- y) z Hz) as E.
  replace (- - y) with y in E by lia.
  rewrite dceil_as_floor. lia.
Qed.

Lemma deucl_pos (y z : Z) : 0 < z -> deucl y z = dfloor y z.
Proof.
  intros Hz. unfold deucl.
  replace (0 <? z) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma deucl_neg (y z : Z) : z < 0 -> deucl y z = dceil y z.
Proof.
  intros Hz. unfold deucl.
  replace (0 <? z) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma dtrunc_pos_nonneg (y z : Z) : 0 < z -> 0 <= y -> dtrunc y z = dfloor y z.
Proof.
  intros Hz Hy. unfold dtrunc.
  replace (0 <=? y) with true by (symmetry; apply Z.leb_le; lia).
  replace (0 <? z) with true by (symmetry; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

Lemma dtrunc_pos_neg (y z : Z) : 0 < z -> y < 0 -> dtrunc y z = dceil y z.
Proof.
  intros Hz Hy. unfold dtrunc.
  replace (0 <=? y) with false by (symmetry; apply Z.leb_gt; lia).
  replace (z <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (y <=? 0) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma dtrunc_neg_pos (y z : Z) : z < 0 -> 0 < y -> dtrunc y z = dceil y z.
Proof.
  intros Hz Hy. unfold dtrunc.
  replace (0 <? z) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (y <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  replace (0 <=? y) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma dtrunc_neg_nonpos (y z : Z) : z < 0 -> y <= 0 -> dtrunc y z = dfloor y z.
Proof.
  intros Hz Hy. unfold dtrunc.
  replace (0 <? z) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (y <=? 0) with true by (symmetry; apply Z.leb_le; lia).
  replace (z <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
  destruct (0 <=? y); reflexivity.
Qed.

(** *** Negating two variables *)

Lemma dtrunc_neg_nonneg (y z : Z) : z < 0 -> 0 <= y -> dtrunc y z = dceil y z.
Proof.
  intros Hz Hy. destruct (Z.eq_dec y 0) as [->|Hy0].
  - rewrite (dtrunc_neg_nonpos 0 z Hz ltac:(lia)).
    unfold dfloor, dceil. replace (- 0) with 0 by lia.
    rewrite Z.div_0_l by lia. lia.
  - apply dtrunc_neg_pos; lia.
Qed.

Lemma dtrunc_pos_nonpos (y z : Z) : 0 < z -> y <= 0 -> dtrunc y z = dceil y z.
Proof.
  intros Hz Hy. destruct (Z.eq_dec y 0) as [->|Hy0].
  - rewrite (dtrunc_pos_nonneg 0 z Hz ltac:(lia)).
    unfold dfloor, dceil. replace (- 0) with 0 by lia.
    rewrite Z.div_0_l by lia. lia.
  - apply dtrunc_pos_neg; lia.
Qed.

Definition sg2 (v1 v2 : V) : V -> bool :=
  fun u => if Veq_dec u v1 then true else if Veq_dec u v2 then true else false.

Lemma sg2_1 (v1 v2 : V) : sg2 v1 v2 v1 = true.
Proof. unfold sg2. destruct (Veq_dec v1 v1); congruence. Qed.

Lemma sg2_2 (v1 v2 : V) : sg2 v1 v2 v2 = true.
Proof.
  unfold sg2. destruct (Veq_dec v2 v1); [reflexivity |].
  destruct (Veq_dec v2 v2); congruence.
Qed.

Lemma sg2_other (v1 v2 u : V) : u <> v1 -> u <> v2 -> sg2 v1 v2 u = false.
Proof.
  intros H1 H2. unfold sg2. destruct (Veq_dec u v1); [congruence |].
  destruct (Veq_dec u v2); congruence.
Qed.

Lemma flipd_false (d : IDom) : flipd (fun _ => false) d = d.
Proof. apply functional_extensionality. intros u. reflexivity. Qed.

Lemma conjflip_false (p : IDom -> IDom) (d : IDom) :
  conjflip (fun _ => false) p d = p d.
Proof. unfold conjflip. now rewrite !flipd_false. Qed.

Lemma gbest_ext (R R' : Asn -> Prop) (d : IDom) :
  (forall a, R a <-> R' a) -> peq (P := IDom) (gbest R d) (gbest R' d).
Proof.
  intros H. apply peq_pointwise. intros w. unfold gbest.
  apply alphai_ext. intros v. unfold gsolset.
  split; intros [a [[Hdom Hr] Ha]]; exists a;
    (split; [split; [exact Hdom | now apply H] | exact Ha]).
Qed.

(** Each branch of a division propagator is the best propagator of the
    corresponding generalized constraint. *)
Lemma branch_best (sg : V -> bool) (x y z : V) (R : Asn -> Prop) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  (forall a, R a <-> rel (mkC x y z OFdivP) (flipa sg a)) ->
  peq (P := IDom) (conjflip sg (isem_fdivP x y z) d) (gbest R d).
Proof.
  intros Hxy Hxz Hyz H. apply peq_sym.
  eapply peq_trans; [apply (best_flip sg R (rel (mkC x y z OFdivP)) d H) |].
  unfold conjflip. apply flipd_peq. apply peq_sym.
  eapply peq_trans; [apply (fdivP_best x y z (flipd sg d) Hxy Hxz Hyz) |].
  apply peq_sym. apply gbest_best.
Qed.

Lemma branch_best_restr (sg : V -> bool) (x y z : V) (R R' : Asn -> Prop)
  (w : V) (i : Itv) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  (forall a, R a <-> (R' a /\ igam i (a w))) ->
  (forall a, R' a <-> rel (mkC x y z OFdivP) (flipa sg a)) ->
  peq (P := IDom) (conjflip sg (isem_fdivP x y z) (restr w i d)) (gbest R d).
Proof.
  intros Hxy Hxz Hyz H H'.
  eapply peq_trans; [apply (branch_best sg x y z R' (restr w i d) Hxy Hxz Hyz H') |].
  apply peq_sym. apply best_restr. exact H.
Qed.

Lemma flipa_sg2_eq (v1 v2 : V) (a : Asn) :
  flipa (sg2 v1 v2) a v1 = - a v1 /\ flipa (sg2 v1 v2) a v2 = - a v2 /\
  (forall u, u <> v1 -> u <> v2 -> flipa (sg2 v1 v2) a u = a u).
Proof.
  unfold flipa. split; [rewrite sg2_1; reflexivity |].
  split; [rewrite sg2_2; reflexivity |].
  intros u H1 H2. rewrite sg2_other; auto.
Qed.

Lemma igam_ge (m v : Z) : igam (Fin m, PInf) v <-> m <= v.
Proof. unfold igam; cbn [fst snd]; simpl. tauto. Qed.

Lemma igam_le (m v : Z) : igam (NInf, Fin m) v <-> v <= m.
Proof. unfold igam; cbn [fst snd]; simpl. tauto. Qed.

(** The four sign cases of a division. *)
Definition rdivP (x y z : V) : Asn -> Prop :=
  fun a => a z > 0 /\ a x = dfloor (a y) (a z).
Definition rdivN (x y z : V) : Asn -> Prop :=
  fun a => a z < 0 /\ a x = dfloor (a y) (a z).
Definition rceilP (x y z : V) : Asn -> Prop :=
  fun a => a z > 0 /\ a x = dceil (a y) (a z).
Definition rceilN (x y z : V) : Asn -> Prop :=
  fun a => a z < 0 /\ a x = dceil (a y) (a z).

Lemma branch_divP (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (conjflip (fun _ => false) (isem_fdivP x y z) d)
      (gbest (rdivP x y z) d).
Proof.
  intros Hxy Hxz Hyz. apply branch_best; auto. intros a.
  unfold flipa. unfold rdivP, rel; cbn [cx cy cz cop]. tauto.
Qed.

Lemma branch_divN (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (conjflip (sg2 y z) (isem_fdivP x y z) d)
      (gbest (rdivN x y z) d).
Proof.
  intros Hxy Hxz Hyz. apply branch_best; auto. intros a.
  destruct (flipa_sg2_eq y z a) as [E1 [E2 E3]].
  unfold rdivN, rel; cbn [cx cy cz cop]. rewrite E1, E2, (E3 x Hxy Hxz).
  split.
  - intros [Hz Hr]. rewrite (dfloor_opp_opp (a y) (a z) Hz). split; [lia | exact Hr].
  - intros [Hz Hr]. assert (Hneg : a z < 0) by lia.
    rewrite (dfloor_opp_opp (a y) (a z) Hneg) in Hr. split; [exact Hneg | exact Hr].
Qed.

Lemma branch_ceilP (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (conjflip (sg2 x y) (isem_fdivP x y z) d)
      (gbest (rceilP x y z) d).
Proof.
  intros Hxy Hxz Hyz. apply branch_best; auto. intros a.
  destruct (flipa_sg2_eq x y a) as [E1 [E2 E3]].
  unfold rceilP, rel; cbn [cx cy cz cop].
  rewrite E1, E2, (E3 z ltac:(congruence) ltac:(congruence)).
  rewrite dceil_as_floor. split.
  - intros [Hz Hr]. split; [exact Hz | lia].
  - intros [Hz Hr]. split; [exact Hz | lia].
Qed.

Lemma branch_ceilN (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (conjflip (sg2 x z) (isem_fdivP x y z) d)
      (gbest (rceilN x y z) d).
Proof.
  intros Hxy Hxz Hyz. apply branch_best; auto. intros a.
  destruct (flipa_sg2_eq x z a) as [E1 [E2 E3]].
  unfold rceilN, rel; cbn [cx cy cz cop].
  rewrite E1, E2, (E3 y ltac:(congruence) ltac:(congruence)).
  split.
  - intros [Hz Hr]. rewrite (dceil_opp_den (a y) (a z) Hz) in Hr.
    split; [lia | lia].
  - intros [Hz Hr]. assert (Hneg : a z < 0) by lia.
    rewrite (dceil_opp_den (a y) (a z) Hneg). split; [exact Hneg | lia].
Qed.

Lemma branch_restrict (sg : V -> bool) (x y z : V) (R' : Asn -> Prop)
  (w : V) (i : Itv) (d : IDom) :
  (forall dd, peq (P := IDom) (conjflip sg (isem_fdivP x y z) dd) (gbest R' dd)) ->
  peq (P := IDom) (conjflip sg (isem_fdivP x y z) (restr w i d))
      (gbest (fun a => R' a /\ igam i (a w)) d).
Proof.
  intros H. eapply peq_trans; [apply H |]. apply peq_sym. apply best_restr.
  intros a. tauto.
Qed.

(** *** The four general division propagators *)

Definition isem_fdiv (x y z : V) : IDom -> IDom :=
  pjoin (conjflip (fun _ => false) (isem_fdivP x y z))
        (conjflip (sg2 y z) (isem_fdivP x y z)).

Definition isem_cdiv (x y z : V) : IDom -> IDom :=
  pjoin (conjflip (sg2 x y) (isem_fdivP x y z))
        (conjflip (sg2 x z) (isem_fdivP x y z)).

Definition isem_ediv (x y z : V) : IDom -> IDom :=
  pjoin (conjflip (fun _ => false) (isem_fdivP x y z))
        (conjflip (sg2 x z) (isem_fdivP x y z)).

(** [pos_y] and [neg_y] restrict the numerator to the non-negative,
    respectively non-positive, integers. *)
Definition isem_tdiv (x y z : V) : IDom -> IDom :=
  pjoin
    (pjoin
      (pjoin (fun d => conjflip (fun _ => false) (isem_fdivP x y z)
                         (restr y (Fin 0, PInf) d))
             (fun d => conjflip (sg2 x z) (isem_fdivP x y z)
                         (restr y (Fin 0, PInf) d)))
      (fun d => conjflip (sg2 x y) (isem_fdivP x y z)
                  (restr y (NInf, Fin 0) d)))
    (fun d => conjflip (sg2 y z) (isem_fdivP x y z)
                (restr y (NInf, Fin 0) d)).

Theorem fdiv_best (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (isem_fdiv x y z d) (isem_best (mkC x y z OFdiv) d).
Proof.
  intros Hxy Hxz Hyz. unfold isem_fdiv.
  eapply peq_trans; [| apply gbest_best].
  apply (pjoin_best x (rel (mkC x y z OFdiv)) (rdivP x y z) (rdivN x y z)).
  - intros a. unfold rel, rdivP, rdivN; cbn [cx cy cz cop]. split.
    + intros [Hz Hr]. destruct (classic (a z < 0)) as [H|H];
        [right | left]; split; auto; lia.
    + intros [[Hz Hr]|[Hz Hr]]; split; auto; lia.
  - apply branch_divP; auto.
  - apply branch_divN; auto.
Qed.

Theorem cdiv_best (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (isem_cdiv x y z d) (isem_best (mkC x y z OCdiv) d).
Proof.
  intros Hxy Hxz Hyz. unfold isem_cdiv.
  eapply peq_trans; [| apply gbest_best].
  apply (pjoin_best x (rel (mkC x y z OCdiv)) (rceilP x y z) (rceilN x y z)).
  - intros a. unfold rel, rceilP, rceilN; cbn [cx cy cz cop]. split.
    + intros [Hz Hr]. destruct (classic (a z < 0)) as [H|H];
        [right | left]; split; auto; lia.
    + intros [[Hz Hr]|[Hz Hr]]; split; auto; lia.
  - apply branch_ceilP; auto.
  - apply branch_ceilN; auto.
Qed.

Theorem ediv_best (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (isem_ediv x y z d) (isem_best (mkC x y z OEdiv) d).
Proof.
  intros Hxy Hxz Hyz. unfold isem_ediv.
  eapply peq_trans; [| apply gbest_best].
  apply (pjoin_best x (rel (mkC x y z OEdiv)) (rdivP x y z) (rceilN x y z)).
  - intros a. unfold rel, rdivP, rceilN; cbn [cx cy cz cop]. split.
    + intros [Hz Hr]. destruct (classic (a z < 0)) as [H|H].
      * right. rewrite (deucl_neg (a y) (a z) H) in Hr. split; [exact H | exact Hr].
      * left. assert (Hp : 0 < a z) by lia.
        rewrite (deucl_pos (a y) (a z) Hp) in Hr. split; [lia | exact Hr].
    + intros [[Hz Hr]|[Hz Hr]].
      * assert (Hp : 0 < a z) by lia.
        rewrite (deucl_pos (a y) (a z) Hp). split; [lia | exact Hr].
      * rewrite (deucl_neg (a y) (a z) Hz). split; [lia | exact Hr].
  - apply branch_divP; auto.
  - apply branch_ceilN; auto.
Qed.

Theorem tdiv_best (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (isem_tdiv x y z d) (isem_best (mkC x y z OTdiv) d).
Proof.
  intros Hxy Hxz Hyz. unfold isem_tdiv.
  eapply peq_trans; [| apply gbest_best].
  apply (pjoin_best x (rel (mkC x y z OTdiv))
           (fun a => ((rdivP x y z a /\ igam (Fin 0, PInf) (a y)) \/
                      (rceilN x y z a /\ igam (Fin 0, PInf) (a y))) \/
                     (rceilP x y z a /\ igam (NInf, Fin 0) (a y)))
           (fun a => rdivN x y z a /\ igam (NInf, Fin 0) (a y))).
  - intros a. unfold rel, rdivP, rdivN, rceilP, rceilN; cbn [cx cy cz cop].
    rewrite !igam_ge, !igam_le. split.
    + intros [Hz Hr]. destruct (classic (a z < 0)) as [H|H].
      * destruct (classic (0 <= a y)) as [Hy|Hy].
        -- left; left; right.
           rewrite (dtrunc_neg_nonneg (a y) (a z) H Hy) in Hr.
           split; [split; [exact H | exact Hr] | lia].
        -- right. rewrite (dtrunc_neg_nonpos (a y) (a z) H ltac:(lia)) in Hr.
           split; [split; [exact H | exact Hr] | lia].
      * assert (Hp : 0 < a z) by lia.
        destruct (classic (0 <= a y)) as [Hy|Hy].
        -- left; left; left.
           rewrite (dtrunc_pos_nonneg (a y) (a z) Hp Hy) in Hr.
           split; [split; [lia | exact Hr] | lia].
        -- left; right.
           rewrite (dtrunc_pos_nonpos (a y) (a z) Hp ltac:(lia)) in Hr.
           split; [split; [lia | exact Hr] | lia].
    + intros [[[[[Hz Hr] Hy]|[[Hz Hr] Hy]]|[[Hz Hr] Hy]]|[[Hz Hr] Hy]].
      * assert (Hp : 0 < a z) by lia.
        rewrite (dtrunc_pos_nonneg (a y) (a z) Hp Hy). split; [lia | exact Hr].
      * rewrite (dtrunc_neg_nonneg (a y) (a z) Hz Hy). split; [lia | exact Hr].
      * assert (Hp : 0 < a z) by lia.
        rewrite (dtrunc_pos_nonpos (a y) (a z) Hp Hy). split; [lia | exact Hr].
      * rewrite (dtrunc_neg_nonpos (a y) (a z) Hz Hy). split; [lia | exact Hr].
  - apply (pjoin_best x _
             (fun a => (rdivP x y z a /\ igam (Fin 0, PInf) (a y)) \/
                       (rceilN x y z a /\ igam (Fin 0, PInf) (a y)))
             (fun a => rceilP x y z a /\ igam (NInf, Fin 0) (a y))).
    + intros a. tauto.
    + apply (pjoin_best x _ (fun a => rdivP x y z a /\ igam (Fin 0, PInf) (a y))
               (fun a => rceilN x y z a /\ igam (Fin 0, PInf) (a y))).
      * intros a. tauto.
      * apply branch_restrict. intros dd. apply branch_divP; auto.
      * apply branch_restrict. intros dd. apply branch_ceilN; auto.
    + apply branch_restrict. intros dd. apply branch_ceilP; auto.
  - apply branch_restrict. intros dd. apply branch_divN; auto.
Qed.

(** [CLAIM 17] Theorem 3: the four propagators obtained from [fdiv+] by
    negation and join are the best interval propagators of the four integer
    divisions. *)
Theorem div_best (x y z : V) (d : IDom) :
  x <> y -> x <> z -> y <> z ->
  peq (P := IDom) (isem_fdiv x y z d) (isem_best (mkC x y z OFdiv) d) /\
  peq (P := IDom) (isem_cdiv x y z d) (isem_best (mkC x y z OCdiv) d) /\
  peq (P := IDom) (isem_ediv x y z d) (isem_best (mkC x y z OEdiv) d) /\
  peq (P := IDom) (isem_tdiv x y z d) (isem_best (mkC x y z OTdiv) d).
Proof.
  intros Hxy Hxz Hyz.
  split; [apply fdiv_best; auto | split; [apply cdiv_best; auto |
    split; [apply ediv_best; auto | apply tdiv_best; auto]]].
Qed.

(** ** Part 11: the multiplication propagators *)

(** *** Four-corner lattice helpers *)

Lemma zmin4_le1 (a b c d : zinf) : zle (zmin4 a b c d) a.
Proof. unfold zmin4. eapply zle_trans; [apply zmin_le_l | apply zmin_le_l]. Qed.

Lemma zmin4_le2 (a b c d : zinf) : zle (zmin4 a b c d) b.
Proof. unfold zmin4. eapply zle_trans; [apply zmin_le_l | apply zmin_le_r]. Qed.

Lemma zmin4_le3 (a b c d : zinf) : zle (zmin4 a b c d) c.
Proof. unfold zmin4. eapply zle_trans; [apply zmin_le_r | apply zmin_le_l]. Qed.

Lemma zmin4_le4 (a b c d : zinf) : zle (zmin4 a b c d) d.
Proof. unfold zmin4. eapply zle_trans; [apply zmin_le_r | apply zmin_le_r]. Qed.

Lemma zmin4_glb (a b c d e : zinf) :
  zle e a -> zle e b -> zle e c -> zle e d -> zle e (zmin4 a b c d).
Proof. intros. unfold zmin4. apply zmin_glb; apply zmin_glb; assumption. Qed.

Lemma zmax4_ge1 (a b c d : zinf) : zle a (zmax4 a b c d).
Proof. unfold zmax4. eapply zle_trans; [apply zmax_ge_l | apply zmax_ge_l]. Qed.

Lemma zmax4_ge2 (a b c d : zinf) : zle b (zmax4 a b c d).
Proof. unfold zmax4. eapply zle_trans; [apply zmax_ge_r | apply zmax_ge_l]. Qed.

Lemma zmax4_ge3 (a b c d : zinf) : zle c (zmax4 a b c d).
Proof. unfold zmax4. eapply zle_trans; [apply zmax_ge_l | apply zmax_ge_r]. Qed.

Lemma zmax4_ge4 (a b c d : zinf) : zle d (zmax4 a b c d).
Proof. unfold zmax4. eapply zle_trans; [apply zmax_ge_r | apply zmax_ge_r]. Qed.

Lemma zmax4_lub (a b c d e : zinf) :
  zle a e -> zle b e -> zle c e -> zle d e -> zle (zmax4 a b c d) e.
Proof. intros. unfold zmax4. apply zmax_lub; apply zmax_lub; assumption. Qed.

Lemma zneg_zmin4 (a b c d : zinf) :
  zneg (zmin4 a b c d) = zmax4 (zneg a) (zneg b) (zneg c) (zneg d).
Proof. unfold zmin4, zmax4. now rewrite !zneg_zmin. Qed.

Lemma zmin_idem (x : zinf) : zmin x x = x.
Proof. unfold zmin. destruct (zleb x x); reflexivity. Qed.

Lemma zmax_idem (x : zinf) : zmax x x = x.
Proof. unfold zmax. destruct (zleb x x); reflexivity. Qed.

(** *** Elementary bounds on the integer quotients *)

Lemma dfloor_num_nonneg (a m : Z) : 0 < m -> 0 <= a -> 0 <= dfloor a m <= a.
Proof.
  intros Hm Ha. split; [apply dfloor_nonneg; lia |].
  assert (H : dfloor a m < a + 1) by (apply (div_lt_iff_pos a m (a + 1) Hm); nia).
  lia.
Qed.

Lemma dfloor_num_neg (a m : Z) : 0 < m -> a < 0 -> a <= dfloor a m <= 0.
Proof.
  intros Hm Ha. split.
  - apply (div_le_iff_pos a m a Hm). nia.
  - pose proof (dfloor_neg a m Hm Ha). lia.
Qed.

Lemma dfloor_num_bound (a m : Z) :
  m <> 0 -> (0 <= a -> - a <= dfloor a m <= a) /\ (a < 0 -> a <= dfloor a m <= - a).
Proof.
  intros Hm. destruct (Z_lt_dec m 0) as [Hneg|Hpos].
  - rewrite <- (dfloor_opp_opp a m Hneg).
    assert (Hp : 0 < - m) by lia. split; intros Ha.
    + destruct (Z.eq_dec a 0) as [->|Hne].
      * replace (- 0) with 0 by lia. unfold dfloor. rewrite Z.div_0_l by lia. lia.
      * pose proof (dfloor_num_neg (- a) (- m) Hp ltac:(lia)). lia.
    + pose proof (dfloor_num_nonneg (- a) (- m) Hp ltac:(lia)). lia.
  - assert (Hp : 0 < m) by lia. split; intros Ha.
    + pose proof (dfloor_num_nonneg a m Hp Ha). lia.
    + pose proof (dfloor_num_neg a m Hp Ha). lia.
Qed.

Lemma dceil_num_bound (a m : Z) :
  m <> 0 -> (0 <= a -> - a <= dceil a m <= a) /\ (a < 0 -> a <= dceil a m <= - a).
Proof.
  intros Hm. rewrite dceil_opp.
  destruct (dfloor_num_bound (- a) m Hm) as [H1 H2]. split; intros Ha.
  - destruct (Z.eq_dec a 0) as [->|Hne].
    + replace (- 0) with 0 by lia. unfold dfloor. rewrite Z.div_0_l by lia. lia.
    + specialize (H2 ltac:(lia)). lia.
  - specialize (H1 ltac:(lia)). lia.
Qed.

(** *** Quotients of extended integers over a box of denominators *)

Lemma zfdiv_den_glb2 (e c d q : zinf) :
  zle (Fin 1) c -> zle c q -> zle q d ->
  zle (zmin (zfdiv e c) (zfdiv e d)) (zfdiv e q).
Proof.
  intros H1 Hcq Hqd. destruct q as [|t|].
  - exfalso. destruct c as [|s|]; simpl in H1, Hcq; tauto.
  - exact (zfdiv_den_glb (c, d) e t H1 (conj Hcq Hqd)).
  - destruct d as [|u|]; simpl in Hqd; try tauto. apply zmin_le_r.
Qed.

Lemma zfdiv_den_lub2 (e c d q : zinf) :
  zle (Fin 1) c -> zle c q -> zle q d ->
  zle (zfdiv e q) (zmax (zfdiv e c) (zfdiv e d)).
Proof.
  intros H1 Hcq Hqd. destruct q as [|t|].
  - exfalso. destruct c as [|s|]; simpl in H1, Hcq; tauto.
  - exact (zfdiv_den_lub (c, d) e t H1 (conj Hcq Hqd)).
  - destruct d as [|u|]; simpl in Hqd; try tauto. apply zmax_ge_r.
Qed.

(** The four corners bound the quotients over the whole box, for positive
    denominators. *)
Lemma box_fdiv_pos (a b c d p q : zinf) :
  zle (Fin 1) c -> zle a p -> zle p b -> zle c q -> zle q d ->
  zle (zmin4 (zfdiv a c) (zfdiv a d) (zfdiv b c) (zfdiv b d)) (zfdiv p q)
  /\ zle (zfdiv p q) (zmax4 (zfdiv a c) (zfdiv a d) (zfdiv b c) (zfdiv b d)).
Proof.
  intros Hc Hap Hpb Hcq Hqd.
  assert (Hq : zle (Fin 1) q) by (eapply zle_trans; [exact Hc | exact Hcq]).
  split.
  - eapply zle_trans; [| apply (zfdiv_mono_num2 a p q Hap Hq)].
    eapply zle_trans; [| apply (zfdiv_den_glb2 a c d q Hc Hcq Hqd)].
    apply zmin_glb; [apply zmin4_le1 | apply zmin4_le2].
  - eapply zle_trans; [apply (zfdiv_mono_num2 p b q Hpb Hq) |].
    eapply zle_trans; [apply (zfdiv_den_lub2 b c d q Hc Hcq Hqd) |].
    apply zmax_lub; [apply zmax4_ge3 | apply zmax4_ge4].
Qed.

Lemma zfdiv_opp_opp (x y : zinf) :
  y <> Fin 0 -> zfdiv x y = zfdiv (zneg x) (zneg y).
Proof.
  intros Hy. destruct x as [|v|]; destruct y as [|b|]; cbn [zneg].
  - reflexivity.
  - destruct (Z_lt_dec b 0) as [Hneg|Hpos].
    + rewrite zfdiv_NInf_neg by lia. rewrite zfdiv_PInf_pos by lia. reflexivity.
    + assert (Hb : 0 < b) by (assert (b <> 0) by congruence; lia).
      rewrite zfdiv_NInf_pos by lia. rewrite zfdiv_PInf_neg by lia. reflexivity.
  - reflexivity.
  - unfold zfdiv, zltb.
    destruct (Z_le_dec v 0) as [Hv|Hv].
    + rewrite (proj2 (zleb_true (Fin v) (Fin 0))) by (simpl; lia).
      rewrite (proj2 (zleb_true (Fin 0) (Fin (- v)))) by (simpl; lia).
      reflexivity.
    + rewrite (proj2 (zleb_false (Fin v) (Fin 0))) by (simpl; lia).
      rewrite (proj2 (zleb_false (Fin 0) (Fin (- v)))) by (simpl; lia).
      reflexivity.
  - unfold zfdiv. f_equal. unfold dfloor. symmetry. apply Z.div_opp_opp.
    congruence.
  - unfold zfdiv, zltb.
    destruct (Z_lt_dec v 0) as [Hv|Hv].
    + rewrite (proj2 (zleb_false (Fin 0) (Fin v))) by (simpl; lia).
      rewrite (proj2 (zleb_false (Fin (- v)) (Fin 0))) by (simpl; lia).
      reflexivity.
    + rewrite (proj2 (zleb_true (Fin 0) (Fin v))) by (simpl; lia).
      rewrite (proj2 (zleb_true (Fin (- v)) (Fin 0))) by (simpl; lia).
      reflexivity.
  - reflexivity.
  - destruct (Z_lt_dec b 0) as [Hneg|Hpos].
    + rewrite zfdiv_PInf_neg by lia. rewrite zfdiv_NInf_pos by lia. reflexivity.
    + assert (Hb : 0 < b) by (assert (b <> 0) by congruence; lia).
      rewrite zfdiv_PInf_pos by lia. rewrite zfdiv_NInf_neg by lia. reflexivity.
  - reflexivity.
Qed.

Lemma zcdiv_opp_den (x y : zinf) :
  y <> Fin 0 -> zcdiv x y = zneg (zfdiv x (zneg y)).
Proof.
  intros Hy. unfold zcdiv.
  rewrite (zfdiv_opp_opp (zneg x) y Hy), zneg_involutive. reflexivity.
Qed.

(** The lower corner bound for the ceiling, over a box of positive
    denominators. *)
Lemma box_cdiv_pos (a b c d p q : zinf) :
  zle (Fin 1) c -> zle a p -> zle p b -> zle c q -> zle q d ->
  zle (zmin4 (zcdiv a c) (zcdiv a d) (zcdiv b c) (zcdiv b d)) (zcdiv p q).
Proof.
  intros Hc Hap Hpb Hcq Hqd. unfold zcdiv.
  apply (proj2 (zneg_le _ _)). rewrite zneg_involutive.
  rewrite zneg_zmin4, !zneg_involutive.
  eapply zle_trans;
    [apply (proj2 (box_fdiv_pos (zneg b) (zneg a) c d (zneg p) q Hc
                     (proj1 (zneg_le p b) Hpb) (proj1 (zneg_le a p) Hap) Hcq Hqd)) |].
  apply zmax4_lub; [apply zmax4_ge3 | apply zmax4_ge4 | apply zmax4_ge1 | apply zmax4_ge2].
Qed.

(** The same bounds over a box of negative denominators, obtained by negating
    both the numerators and the denominators. *)

Lemma zneg_zmax4 (a b c d : zinf) :
  zneg (zmax4 a b c d) = zmin4 (zneg a) (zneg b) (zneg c) (zneg d).
Proof. unfold zmin4, zmax4. now rewrite !zneg_zmax. Qed.

Lemma zmin_NInf_l (x : zinf) : zmin NInf x = NInf.
Proof. reflexivity. Qed.

Lemma zmin_NInf_r (x : zinf) : zmin x NInf = NInf.
Proof. apply zle_antisym; [apply zmin_le_r | apply zle_NInf]. Qed.

Lemma zmax_PInf_l (x : zinf) : zmax PInf x = PInf.
Proof. apply zle_antisym; [apply zle_PInf | apply zmax_ge_l]. Qed.

Lemma zmax_PInf_r (x : zinf) : zmax x PInf = PInf.
Proof. apply zle_antisym; [apply zle_PInf | apply zmax_ge_r]. Qed.

Lemma zneg_le_neg1 (w : zinf) : zle w (Fin (-1)) -> w <> Fin 0.
Proof. intros H E. subst w. simpl in H. lia. Qed.

Lemma box_fdiv_neg (a b c d p q : zinf) :
  zle d (Fin (-1)) -> zle a p -> zle p b -> zle c q -> zle q d ->
  zle (zfdiv p q) (zmax4 (zfdiv a c) (zfdiv a d) (zfdiv b c) (zfdiv b d)).
Proof.
  intros Hd Hap Hpb Hcq Hqd.
  assert (Hq : zle q (Fin (-1))) by (eapply zle_trans; [exact Hqd | exact Hd]).
  assert (Hc : zle c (Fin (-1))) by (eapply zle_trans; [exact Hcq | exact Hq]).
  rewrite (zfdiv_opp_opp p q (zneg_le_neg1 q Hq)).
  rewrite (zfdiv_opp_opp a c (zneg_le_neg1 c Hc)),
          (zfdiv_opp_opp a d (zneg_le_neg1 d Hd)),
          (zfdiv_opp_opp b c (zneg_le_neg1 c Hc)),
          (zfdiv_opp_opp b d (zneg_le_neg1 d Hd)).
  eapply zle_trans;
    [apply (proj2 (box_fdiv_pos (zneg b) (zneg a) (zneg d) (zneg c) (zneg p) (zneg q)
                     (proj1 (zneg_le d (Fin (-1))) Hd)
                     (proj1 (zneg_le p b) Hpb) (proj1 (zneg_le a p) Hap)
                     (proj1 (zneg_le q d) Hqd) (proj1 (zneg_le c q) Hcq))) |].
  apply zmax4_lub; [apply zmax4_ge4 | apply zmax4_ge3 | apply zmax4_ge2 | apply zmax4_ge1].
Qed.

Lemma box_cdiv_neg (a b c d p q : zinf) :
  zle d (Fin (-1)) -> zle a p -> zle p b -> zle c q -> zle q d ->
  zle (zmin4 (zcdiv a c) (zcdiv a d) (zcdiv b c) (zcdiv b d)) (zcdiv p q).
Proof.
  intros Hd Hap Hpb Hcq Hqd.
  assert (Hq : zle q (Fin (-1))) by (eapply zle_trans; [exact Hqd | exact Hd]).
  assert (Hc : zle c (Fin (-1))) by (eapply zle_trans; [exact Hcq | exact Hq]).
  rewrite (zcdiv_opp_den p q (zneg_le_neg1 q Hq)).
  rewrite (zcdiv_opp_den a c (zneg_le_neg1 c Hc)),
          (zcdiv_opp_den a d (zneg_le_neg1 d Hd)),
          (zcdiv_opp_den b c (zneg_le_neg1 c Hc)),
          (zcdiv_opp_den b d (zneg_le_neg1 d Hd)).
  rewrite <- zneg_zmax4.
  apply (proj2 (zneg_le _ _)). rewrite !zneg_involutive.
  eapply zle_trans;
    [apply (proj2 (box_fdiv_pos a b (zneg d) (zneg c) p (zneg q)
                     (proj1 (zneg_le d (Fin (-1))) Hd) Hap Hpb
                     (proj1 (zneg_le q d) Hqd) (proj1 (zneg_le c q) Hcq))) |].
  apply zmax4_lub; [apply zmax4_ge2 | apply zmax4_ge1 | apply zmax4_ge4 | apply zmax4_ge3].
Qed.

(** The four corners bound the quotients over the whole box, whenever the
    denominators all have the same sign. *)
Lemma corner_cdiv_lb (i j : Itv) (p q : zinf) :
  (zle (Fin 1) (fst j) \/ zle (snd j) (Fin (-1))) ->
  zle (fst i) p -> zle p (snd i) -> zle (fst j) q -> zle q (snd j) ->
  zle (zmin4 (zcdiv (fst i) (fst j)) (zcdiv (fst i) (snd j))
             (zcdiv (snd i) (fst j)) (zcdiv (snd i) (snd j))) (zcdiv p q).
Proof.
  intros [H|H] H1 H2 H3 H4;
    [apply (box_cdiv_pos (fst i) (snd i) (fst j) (snd j) p q) |
     apply (box_cdiv_neg (fst i) (snd i) (fst j) (snd j) p q)]; assumption.
Qed.

Lemma corner_fdiv_ub (i j : Itv) (p q : zinf) :
  (zle (Fin 1) (fst j) \/ zle (snd j) (Fin (-1))) ->
  zle (fst i) p -> zle p (snd i) -> zle (fst j) q -> zle q (snd j) ->
  zle (zfdiv p q) (zmax4 (zfdiv (fst i) (fst j)) (zfdiv (fst i) (snd j))
                         (zfdiv (snd i) (fst j)) (zfdiv (snd i) (snd j))).
Proof.
  intros [H|H] H1 H2 H3 H4.
  - apply (proj2 (box_fdiv_pos (fst i) (snd i) (fst j) (snd j) p q H H1 H2 H3 H4)).
  - apply (box_fdiv_neg (fst i) (snd i) (fst j) (snd j) p q H H1 H2 H3 H4).
Qed.

(** *** Quotients never exceed the numerator in absolute value *)

Lemma zdiv_num_bound (v : Z) (q : zinf) :
  (zle (Fin 1) q \/ zle q (Fin (-1))) ->
  (0 <= v -> zle (Fin (- v)) (zcdiv (Fin v) q) /\ zle (zfdiv (Fin v) q) (Fin v))
  /\ (v < 0 -> zle (Fin v) (zcdiv (Fin v) q) /\ zle (zfdiv (Fin v) q) (Fin (- v))).
Proof.
  intros Hq. destruct q as [|w|].
  - split; intros Hv.
    + rewrite (zcdiv_by_NInf_nonneg (Fin v)) by (simpl; lia).
      destruct (Z.eq_dec v 0) as [->|Hne].
      * rewrite (zfdiv_by_NInf_nonpos (Fin 0)) by (simpl; lia).
        simpl; split; lia.
      * rewrite (zfdiv_by_NInf_pos (Fin v)) by (simpl; lia).
        simpl; split; lia.
    + rewrite (zcdiv_by_NInf_neg (Fin v)) by (simpl; lia).
      rewrite (zfdiv_by_NInf_nonpos (Fin v)) by (simpl; lia).
      simpl; split; lia.
  - assert (Hw : w <> 0).
    { destruct Hq as [H|H]; simpl in H; lia. }
    rewrite zcdiv_fin, zfdiv_fin.
    destruct (dceil_num_bound v w Hw) as [Hc1 Hc2].
    destruct (dfloor_num_bound v w Hw) as [Hf1 Hf2].
    split; intros Hv; simpl.
    + specialize (Hc1 Hv). specialize (Hf1 Hv). split; lia.
    + specialize (Hc2 Hv). specialize (Hf2 Hv). split; lia.
  - split; intros Hv.
    + rewrite (zfdiv_by_PInf_nonneg (Fin v)) by (simpl; lia).
      destruct (Z.eq_dec v 0) as [->|Hne].
      * unfold zcdiv. cbn [zneg].
        rewrite (zfdiv_by_PInf_nonneg (Fin (- 0))) by (simpl; lia).
        simpl; split; lia.
      * unfold zcdiv. cbn [zneg].
        rewrite (zfdiv_by_PInf_neg (Fin (- v))) by (simpl; lia).
        simpl; split; lia.
    + rewrite (zfdiv_by_PInf_neg (Fin v)) by (simpl; lia).
      unfold zcdiv. cbn [zneg].
      rewrite (zfdiv_by_PInf_nonneg (Fin (- v))) by (simpl; lia).
      simpl; split; lia.
Qed.

Lemma crude_bounds (i : Itv) (p q : zinf) :
  zle (fst i) p -> zle p (snd i) -> (zle (Fin 1) q \/ zle q (Fin (-1))) ->
  zle (zmin (fst i) (zneg (snd i))) (zcdiv p q)
  /\ zle (zfdiv p q) (zmax (zneg (fst i)) (snd i)).
Proof.
  intros H1 H2 Hq. destruct p as [|v|].
  - assert (E : fst i = NInf).
    { destruct (fst i) as [|s|]; [reflexivity | simpl in H1; tauto | simpl in H1; tauto]. }
    rewrite E. split.
    + rewrite zmin_NInf_l. apply zle_NInf.
    + cbn [zneg]. rewrite zmax_PInf_l. apply zle_PInf.
  - destruct (zdiv_num_bound v q Hq) as [Hnn Hng].
    destruct (Z_le_dec 0 v) as [Hv|Hv].
    + destruct (Hnn Hv) as [Hc Hf]. split.
      * eapply zle_trans; [apply zmin_le_r |].
        eapply zle_trans; [| exact Hc].
        exact (proj1 (zneg_le (Fin v) (snd i)) H2).
      * eapply zle_trans; [exact Hf |].
        eapply zle_trans; [exact H2 | apply zmax_ge_r].
    + destruct (Hng ltac:(lia)) as [Hc Hf]. split.
      * eapply zle_trans; [apply zmin_le_l |].
        eapply zle_trans; [exact H1 | exact Hc].
      * eapply zle_trans; [exact Hf |].
        eapply zle_trans; [| apply zmax_ge_l].
        exact (proj1 (zneg_le (fst i) (Fin v)) H1).
  - assert (E : snd i = PInf).
    { destruct (snd i) as [|s|]; [simpl in H2; tauto | simpl in H2; tauto | reflexivity]. }
    rewrite E. split.
    + cbn [zneg]. rewrite zmin_NInf_r. apply zle_NInf.
    + rewrite zmax_PInf_r. apply zle_PInf.
Qed.

(** *** Removing zero from the bounds of an interval *)

Lemma igam_ineqzero (i : Itv) (v : Z) : igam i v -> v <> 0 -> igam (ineqzero i) v.
Proof.
  intros [H1 H2] Hv. unfold ineqzero, igam; cbn [fst snd]. split.
  - destruct (classic (fst i = Fin 0)) as [E|E].
    + rewrite cond_true by exact E. rewrite E in H1. simpl in H1 |- *. lia.
    + rewrite cond_false by exact E. exact H1.
  - destruct (classic (snd i = Fin 0)) as [E|E].
    + rewrite cond_true by exact E. rewrite E in H2. simpl in H2 |- *. lia.
    + rewrite cond_false by exact E. exact H2.
Qed.

Lemma ineqzero_red (i : Itv) (v : Z) : igam (ineqzero i) v -> igam i v.
Proof.
  unfold ineqzero, igam; cbn [fst snd]. intros [H1 H2]. split.
  - destruct (classic (fst i = Fin 0)) as [E|E].
    + rewrite E. rewrite cond_true in H1 by exact E. simpl in H1 |- *. lia.
    + rewrite cond_false in H1 by exact E. exact H1.
  - destruct (classic (snd i = Fin 0)) as [E|E].
    + rewrite E. rewrite cond_true in H2 by exact E. simpl in H2 |- *. lia.
    + rewrite cond_false in H2 by exact E. exact H2.
Qed.

Lemma ineqzero_mono (i j : Itv) : ile i j -> ile (ineqzero i) (ineqzero j).
Proof.
  intros H. apply ile_gam. intros v Hv.
  assert (Hi : igam i v) by (apply ineqzero_red; exact Hv).
  assert (Hj : igam j v) by (apply (proj1 (ile_gam i j) H); exact Hi).
  destruct (Z.eq_dec v 0) as [->|Hv0]; [| apply igam_ineqzero; assumption].
  destruct Hv as [Hv1 Hv2].
  unfold ineqzero, igam in Hv1, Hv2 |- *; cbn [fst snd] in Hv1, Hv2 |- *.
  assert (Ei : fst i <> Fin 0).
  { intros E. rewrite cond_true in Hv1 by exact E. simpl in Hv1. lia. }
  assert (Es : snd i <> Fin 0).
  { intros E. rewrite cond_true in Hv2 by exact E. simpl in Hv2. lia. }
  rewrite cond_false in Hv1 by exact Ei. rewrite cond_false in Hv2 by exact Es.
  destruct H as [Hb|[Hp1 Hp2]]; [exfalso; exact (igam_notbot i 0 Hi Hb) |].
  assert (Ej : fst j <> Fin 0).
  { intros E. rewrite E in Hp1.
    pose proof (zle_antisym (fst i) (Fin 0) Hv1 Hp1). congruence. }
  assert (Eu : snd j <> Fin 0).
  { intros E. rewrite E in Hp2.
    pose proof (zle_antisym (Fin 0) (snd i) Hv2 Hp2). congruence. }
  rewrite cond_false by exact Ej. rewrite cond_false by exact Eu. split.
  - eapply zle_trans; [exact Hp1 | exact Hv1].
  - eapply zle_trans; [exact Hv2 | exact Hp2].
Qed.

(** *** Point intervals *)

Lemma zmin_l (x y : zinf) : zle x y -> zmin x y = x.
Proof.
  intros H. apply zle_antisym;
    [apply zmin_le_l | apply zmin_glb; [apply zle_refl | exact H]].
Qed.

Lemma zmin_r (x y : zinf) : zle y x -> zmin x y = y.
Proof.
  intros H. apply zle_antisym;
    [apply zmin_le_r | apply zmin_glb; [exact H | apply zle_refl]].
Qed.

Lemma imul_point (p q : Z) : imul (ipoint p) (ipoint q) = ipoint (p * q).
Proof.
  unfold imul, ipoint, zmin4, zmax4; cbn [fst snd].
  rewrite !zmul_fin, !zmin_idem, !zmax_idem. reflexivity.
Qed.

Lemma imeet_point_in (v : Z) (k : Itv) : igam k v -> imeet (ipoint v) k = ipoint v.
Proof.
  intros [H1 H2]. unfold imeet, imeetp, ipoint; cbn [fst snd].
  rewrite (zmax_l (Fin v) (fst k) H1), (zmin_l (Fin v) (snd k) H2). reflexivity.
Qed.

Lemma imeet_point_out (v : Z) (k : Itv) : ~ igam k v -> isbot (imeet (ipoint v) k).
Proof.
  intros H. apply isbot_iff. intros [w Hw]. apply igam_imeet in Hw.
  destruct Hw as [Hw1 Hw2]. unfold ipoint, igam in Hw1; cbn [fst snd] in Hw1.
  simpl in Hw1. replace w with v in Hw2 by lia. tauto.
Qed.

Lemma imeet_mono (i i' j j' : Itv) :
  ile i i' -> ile j j' -> ile (imeet i j) (imeet i' j').
Proof.
  rewrite !ile_gam. intros Hi Hj v Hv. apply igam_imeet in Hv.
  apply igam_imeet. split; [apply Hi | apply Hj]; tauto.
Qed.

Lemma upd_same (d : IDom) (x : V) : upd d x (d x) = d.
Proof.
  apply functional_extensionality. intros u. unfold upd.
  destruct (Veq_dec x u) as [E|E]; [now subst u | reflexivity].
Qed.

(** *** Generic properties of propagators over I *)

Lemma red_pointwise (p : IDom -> IDom) (d : IDom) :
  ple (p := IDom) (p d) d -> ~ isbotI (p d) -> forall u, ile (p d u) (d u).
Proof. intros [Hb|H] Hnb u; [contradiction | exact (H u)]. Qed.

Lemma isem_best_closure (c : constr) : closure (P := IDom) (isem_best c).
Proof. apply (galois_closure GalI (xsem c)), xsem_closure. Qed.

Lemma best_monotone (c : constr) : monotone (P := IDom) (isem_best c).
Proof. apply isem_best_closure. Qed.

Lemma best_reductive (c : constr) : reductive (P := IDom) (isem_best c).
Proof. apply isem_best_closure. Qed.

Lemma monotone_peq (p q : IDom -> IDom) :
  (forall d, peq (P := IDom) (p d) (q d)) ->
  monotone (P := IDom) q -> monotone (P := IDom) p.
Proof.
  intros H Hq d d' Hd. eapply ple_trans; [apply (proj1 (H d)) |].
  eapply ple_trans; [apply Hq, Hd | apply (proj2 (H d'))].
Qed.

Lemma reductive_peq (p q : IDom -> IDom) :
  (forall d, peq (P := IDom) (p d) (q d)) ->
  reductive (P := IDom) q -> reductive (P := IDom) p.
Proof. intros H Hq d. eapply ple_trans; [apply (proj1 (H d)) | apply Hq]. Qed.

(** A propagator that keeps every solution of its constraint is sound. *)
Lemma sound_via_keep (c : constr) (p : IDom -> IDom) :
  (forall (d : IDom) (a : Asn), (forall u, igam (d u) (a u)) -> rel c a ->
                                forall u, igam (p d u) (a u)) ->
  sound GalI (xsem c) p.
Proof.
  intros H d.
  change (ple (p := IDom) (isem_best c d) (p d)).
  right. intros u. rewrite isem_best_char. apply Galois_i_adj.
  intros v [a [[Hdom Hr] Ha]]. subst v. apply H; assumption.
Qed.

(** A best propagator keeps the solutions of its constraint. *)
Lemma best_keeps (c : constr) (p : IDom -> IDom) (d : IDom) (a : Asn) :
  peq (P := IDom) (p d) (isem_best c d) ->
  (forall u, igam (d u) (a u)) -> rel c a -> forall u, igam (p d u) (a u).
Proof.
  intros Hpeq Hdom Hr u. destruct Hpeq as [_ H2].
  destruct H2 as [[u0 Hu0]|H2].
  - exfalso. rewrite isem_best_char in Hu0. apply (proj1 (isbot_alphai _) Hu0).
    exists (a u0), a. split; [split; assumption | reflexivity].
  - apply (proj1 (ile_gam _ _) (H2 u)). apply solset_igam.
    exists a. split; [split; assumption | reflexivity].
Qed.

Lemma best_keeps_bot (c : constr) (p : IDom -> IDom) (d : IDom) :
  peq (P := IDom) (p d) (isem_best c d) -> isbotI d -> isbotI (p d).
Proof.
  intros Hpeq Hb.
  apply (proj2 (peq_isbotI (p d) (isem_best c d) Hpeq)). now apply isbotI_best.
Qed.

(** Monotonicity, in the form used for the composite propagators: it is
    enough to compare the results on non-bottom inputs. *)
Definition mono_nb (p : IDom -> IDom) : Prop :=
  forall d d', ~ isbotI d -> (forall u, ile (d u) (d' u)) -> ~ isbotI (p d) ->
               forall u, ile (p d u) (p d' u).

Lemma mono_nb_of_monotone (p : IDom -> IDom) : monotone (P := IDom) p -> mono_nb p.
Proof.
  intros Hm d d' _ H Hnb u.
  destruct (Hm d d' (or_intror H)) as [Hb|Hp]; [contradiction | exact (Hp u)].
Qed.

Lemma monotone_of_nb (p : IDom -> IDom) :
  (forall d, isbotI d -> isbotI (p d)) -> mono_nb p -> monotone (P := IDom) p.
Proof.
  intros Hbot Hnb d d' [Hb|H]; [left; now apply Hbot |].
  destruct (classic (isbotI (p d))) as [Hb|Hb]; [now left |].
  right. intros u. apply Hnb; [intros Hc; apply Hb, Hbot, Hc | exact H | exact Hb].
Qed.

Lemma mono_nb_id : mono_nb (fun d => d).
Proof. intros d d' _ H _ u. apply H. Qed.

Lemma notbotI_upd (d : IDom) (x : V) (i : Itv) :
  ~ isbotI d -> ~ isbot i -> ~ isbotI (upd d x i).
Proof.
  intros Hd Hi [u Hu]. destruct (Veq_dec x u) as [E|E].
  - subst u. rewrite upd_eq in Hu. contradiction.
  - rewrite upd_neq in Hu by exact E. apply Hd. now exists u.
Qed.

Lemma mono_nb_seqset (x : V) (e : IDom -> Itv) (k : IDom -> IDom) :
  (forall d d', ~ isbotI d -> (forall u, ile (d u) (d' u)) -> ile (e d) (e d')) ->
  mono_nb k -> mono_nb (seqset x e k).
Proof.
  intros He Hk d d' Hd H Hnb u.
  assert (Hmm : ile (imeet (d x) (e d)) (imeet (d' x) (e d')))
    by (apply imeet_mono; [apply H | apply He; assumption]).
  assert (Hm : ~ isbot (imeet (d x) (e d))).
  { intros Hb. apply Hnb. exists x. rewrite (seqset_bot x e k d Hb), upd_eq. exact Hb. }
  assert (Hm' : ~ isbot (imeet (d' x) (e d'))).
  { intros Hb. apply Hm.
    apply (isbot_mono _ _ (proj1 (ile_gam _ _) Hmm) Hb). }
  rewrite (seqset_nobot x e k d Hm) in Hnb.
  rewrite (seqset_nobot x e k d Hm), (seqset_nobot x e k d' Hm').
  apply Hk; [now apply notbotI_upd | | exact Hnb].
  intros w. destruct (Veq_dec x w) as [E|E].
  - subst w. rewrite !upd_eq. exact Hmm.
  - rewrite !upd_neq by exact E. apply H.
Qed.

Lemma mono_nb_comp (p q : IDom -> IDom) :
  (forall d, isbotI d -> isbotI (p d)) ->
  mono_nb p -> mono_nb q -> mono_nb (fun d => p (q d)).
Proof.
  intros Hbot Hp Hq d d' Hd H Hnb u.
  assert (Hqnb : ~ isbotI (q d)) by (intros Hb; apply Hnb, Hbot, Hb).
  apply Hp; [exact Hqnb | intros w; apply Hq; assumption | exact Hnb].
Qed.

(** *** Best on assignments *)

Definition ipoints (a : Asn) : IDom := fun u => ipoint (a u).

Lemma igam_ipoints (a : Asn) (u : V) (v : Z) : igam (ipoints a u) v <-> v = a u.
Proof. unfold ipoints, ipoint, igam; cbn [fst snd]; simpl. lia. Qed.

Lemma ipoints_nobot (a : Asn) : ~ isbotI (ipoints a).
Proof.
  intros [u Hu]. apply (proj1 (isbot_iff _) Hu). exists (a u).
  apply igam_ipoints. reflexivity.
Qed.

Lemma best_point_sol (c : constr) (a : Asn) :
  rel c a -> peq (P := IDom) (isem_best c (ipoints a)) (ipoints a).
Proof.
  intros Hr. apply peq_sym. apply best_via_gam. intros w v. split.
  - intros Hv. apply igam_ipoints in Hv. exists a.
    split; [split; [intros u; apply igam_ipoints; reflexivity | exact Hr] |].
    now symmetry.
  - intros [b [[Hdom _] Hb]]. apply igam_ipoints.
    rewrite <- Hb. apply igam_ipoints, Hdom.
Qed.

Lemma best_point_nosol (c : constr) (a : Asn) (x0 : V) :
  ~ rel c a -> isbotI (isem_best c (ipoints a)).
Proof.
  intros Hr. apply (isbotI_best_var c (ipoints a) x0).
  intros v [b [[Hdom Hrb] Hb]]. apply Hr.
  replace a with b; [exact Hrb |].
  apply functional_extensionality. intros u. apply igam_ipoints, Hdom.
Qed.

(** The paper's property: the propagator is exact on the domain functions
    whose concretization is a single assignment. *)
Definition best_on_asn (c : constr) (p : IDom -> IDom) : Prop :=
  forall a : Asn, peq (P := IDom) (p (ipoints a)) (isem_best c (ipoints a)).

(** *** Multiplication of intervals: monotonicity and absorption *)

Lemma imul_mono (i i' j j' : Itv) :
  ~ isbot i -> ~ isbot j -> ile i i' -> ile j j' -> ile (imul i j) (imul i' j').
Proof.
  intros Hi Hj Hii Hjj.
  assert (Hi' : ~ isbot i')
    by (intros Hb; apply Hi; apply (isbot_mono _ _ (proj1 (ile_gam _ _) Hii) Hb)).
  assert (Hj' : ~ isbot j')
    by (intros Hb; apply Hj; apply (isbot_mono _ _ (proj1 (ile_gam _ _) Hjj) Hb)).
  right. split.
  - apply imul_lb; [exact Hi | exact Hj |].
    intros q r Hq Hr.
    apply (proj1 (imul_sound i' j' q r (proj1 (ile_gam _ _) Hii q Hq)
                             (proj1 (ile_gam _ _) Hjj r Hr))).
  - apply imul_ub; [exact Hi | exact Hj |].
    intros q r Hq Hr.
    apply (proj2 (imul_sound i' j' q r (proj1 (ile_gam _ _) Hii q Hq)
                             (proj1 (ile_gam _ _) Hjj r Hr))).
Qed.

Lemma imul_zero_r (i : Itv) : imul i (ipoint 0) = ipoint 0.
Proof.
  unfold imul, ipoint, zmin4, zmax4; cbn [fst snd].
  rewrite !zmul_zero_r, !zmin_idem, !zmax_idem. reflexivity.
Qed.

Lemma imul_zero_l (j : Itv) : imul (ipoint 0) j = ipoint 0.
Proof.
  unfold imul, ipoint, zmin4, zmax4; cbn [fst snd].
  rewrite !zmul_zero_l, !zmin_idem, !zmax_idem. reflexivity.
Qed.

(** A non-bottom interval whose elements are all zero is the point [0]. *)
Lemma gam_only_zero (i : Itv) :
  ~ isbot i -> (forall w, igam i w -> w = 0) -> i = ipoint 0.
Proof.
  intros Hnb H.
  assert (Ef : fst i = Fin 0).
  { destruct (fst i) as [|s|] eqn:E.
    - destruct (exists_small i E Hnb (-1)) as [r [Hr Hle]].
      specialize (H r Hr). lia.
    - f_equal. apply H. apply igam_fst; assumption.
    - exfalso. exact (proj1 (proj2 (notbot_inv i Hnb)) E). }
  assert (Es : snd i = Fin 0).
  { destruct (snd i) as [|s|] eqn:E.
    - exfalso. exact (proj2 (proj2 (notbot_inv i Hnb)) E).
    - f_equal. apply H. apply igam_snd; assumption.
    - destruct (exists_large i E Hnb 1) as [r [Hr Hle]].
      specialize (H r Hr). lia. }
  destruct i as [a b]; cbn [fst snd] in Ef, Es. unfold ipoint. congruence.
Qed.

(** *** Signs of the quotients *)

Lemma dceil_pos (v w : Z) : 0 < v -> 0 < w -> 1 <= dceil v w.
Proof.
  intros Hv Hw. unfold dceil.
  assert (H : dfloor (- v) w < 0) by (apply (div_lt_iff_pos (- v) w 0 Hw); lia).
  unfold dfloor in H. lia.
Qed.

Lemma dceil_pos_neg (v w : Z) : v < 0 -> w < 0 -> 1 <= dceil v w.
Proof.
  intros Hv Hw. unfold dceil.
  assert (H : dfloor (- v) w < 0) by (apply (div_lt_iff_neg (- v) w 0 Hw); lia).
  unfold dfloor in H. lia.
Qed.

Lemma dfloor_negq (v w : Z) : 0 < v -> w < 0 -> dfloor v w <= -1.
Proof.
  intros Hv Hw.
  assert (H : dfloor v w < 0) by (apply (div_lt_iff_neg v w 0 Hw); lia). lia.
Qed.

Lemma dfloor_negq' (v w : Z) : v < 0 -> 0 < w -> dfloor v w <= -1.
Proof. intros Hv Hw. pose proof (dfloor_neg v w Hw Hv). lia. Qed.

Lemma zcdiv_ge_one (p q : zinf) :
  (zle (Fin 1) p /\ zle (Fin 1) q) \/ (zle p (Fin (-1)) /\ zle q (Fin (-1))) ->
  zle (Fin 1) (zcdiv p q).
Proof.
  intros [[Hp Hq]|[Hp Hq]]; destruct p as [|v|]; destruct q as [|w|];
    simpl in Hp, Hq; try tauto.
  - rewrite zcdiv_fin. simpl. apply dceil_pos; lia.
  - unfold zcdiv; cbn [zneg].
    rewrite (zfdiv_by_PInf_neg (Fin (- v))) by (simpl; lia). simpl. lia.
  - unfold zcdiv; cbn [zneg]. rewrite zfdiv_NInf_pos by lia. exact I.
  - unfold zcdiv; cbn [zneg].
    rewrite (zfdiv_by_PInf_neg NInf) by (simpl; tauto). simpl. lia.
  - unfold zcdiv; cbn [zneg].
    rewrite (zfdiv_by_NInf_pos PInf) by (simpl; tauto). simpl. lia.
  - rewrite zcdiv_NInf_neg by lia. exact I.
  - rewrite (zcdiv_by_NInf_neg (Fin v)) by (simpl; lia). simpl. lia.
  - rewrite zcdiv_fin. simpl. apply dceil_pos_neg; lia.
Qed.

Lemma zfdiv_le_neg_one (p q : zinf) :
  (zle (Fin 1) p /\ zle q (Fin (-1))) \/ (zle p (Fin (-1)) /\ zle (Fin 1) q) ->
  zle (zfdiv p q) (Fin (-1)).
Proof.
  intros [[Hp Hq]|[Hp Hq]]; destruct p as [|v|]; destruct q as [|w|];
    simpl in Hp, Hq; try tauto.
  - rewrite (zfdiv_by_NInf_pos (Fin v)) by (simpl; lia). simpl. lia.
  - rewrite zfdiv_fin. simpl. apply dfloor_negq; lia.
  - rewrite (zfdiv_by_NInf_pos PInf) by (simpl; tauto). simpl. lia.
  - rewrite zfdiv_PInf_neg by lia. exact I.
  - rewrite zfdiv_NInf_pos by lia. exact I.
  - rewrite (zfdiv_by_PInf_neg NInf) by (simpl; tauto). simpl. lia.
  - rewrite zfdiv_fin. simpl. apply dfloor_negq'; lia.
  - rewrite (zfdiv_by_PInf_neg (Fin v)) by (simpl; lia). simpl. lia.
Qed.

(** *** The backward multiplication operator of Figure 2

    [inotin 0 i] renders the paper's test [a > 0 or b < 0] on [i = [a,b]]:
    the two are equivalent, both for a non-empty and for an empty interval.
    The assignment [[c,d] <- neqzero([c,d])] is rendered by [mbden], the
    three branches by [mbcorner], [mbcrude] and [itop]. *)

Definition mbden (i j : Itv) : Itv := cond (inotin 0 i) (ineqzero j) j.

Definition mbcorner (i j : Itv) : Itv :=
  (zmin4 (zcdiv (fst i) (fst j)) (zcdiv (fst i) (snd j))
         (zcdiv (snd i) (fst j)) (zcdiv (snd i) (snd j)),
   zmax4 (zfdiv (fst i) (fst j)) (zfdiv (fst i) (snd j))
         (zfdiv (snd i) (fst j)) (zfdiv (snd i) (snd j))).

Definition mbcrude (i : Itv) : Itv :=
  (zmin (fst i) (zneg (snd i)), zmax (zneg (fst i)) (snd i)).

Definition mulback (i j : Itv) : Itv :=
  cond (inotin 0 (mbden i j)) (mbcorner i (mbden i j))
       (cond (inotin 0 i) (mbcrude i) itop).

Lemma inotin_zero_sign (j : Itv) :
  inotin 0 j -> (zle (Fin 1) (fst j) \/ zle (snd j) (Fin (-1))).
Proof.
  intros H. apply inotin_spec in H. destruct H as [H|H].
  - left. destruct (fst j) as [|s|];
      [exfalso; apply H; exact I | simpl in H |- *; lia | exact I].
  - right. destruct (snd j) as [|s|];
      [exact I | simpl in H |- *; lia | exfalso; apply H; exact I].
Qed.

Lemma mbden_gam (i j : Itv) (w : Z) : igam j w -> w <> 0 -> igam (mbden i j) w.
Proof.
  intros Hw Hw0. unfold mbden. destruct (classic (inotin 0 i)) as [H|H].
  - rewrite cond_true by exact H. apply igam_ineqzero; assumption.
  - rewrite cond_false by exact H. exact Hw.
Qed.

Lemma mbden_red (i j : Itv) (w : Z) : igam (mbden i j) w -> igam j w.
Proof.
  unfold mbden. destruct (classic (inotin 0 i)) as [H|H].
  - rewrite cond_true by exact H. apply ineqzero_red.
  - rewrite cond_false by exact H. tauto.
Qed.

Lemma mbden_mono (i i' j j' : Itv) :
  ile i i' -> ile j j' -> ile (mbden i j) (mbden i' j').
Proof.
  intros Hi Hj. unfold mbden. destruct (classic (inotin 0 i')) as [H'|H'].
  - assert (H : inotin 0 i) by (intros Hc; apply H', (proj1 (ile_gam i i') Hi), Hc).
    rewrite !cond_true by assumption. now apply ineqzero_mono.
  - rewrite (cond_false (inotin 0 i') (ineqzero j') j' H').
    destruct (classic (inotin 0 i)) as [H|H].
    + rewrite cond_true by exact H.
      eapply ile_trans; [| exact Hj]. apply ile_gam. apply ineqzero_red.
    + rewrite cond_false by exact H. exact Hj.
Qed.

(** Soundness: [mulback] keeps every rounded quotient of the box. *)
Lemma mulback_bounds (i j : Itv) (v w : Z) :
  igam i v -> igam j w -> w <> 0 ->
  zle (fst (mulback i j)) (Fin (dceil v w))
  /\ zle (Fin (dfloor v w)) (snd (mulback i j)).
Proof.
  intros Hv Hw Hw0.
  assert (Hd : igam (mbden i j) w) by (apply mbden_gam; assumption).
  assert (Hsgn : zle (Fin 1) (Fin w) \/ zle (Fin w) (Fin (-1)))
    by (destruct (Z_lt_dec w 0); [right; simpl; lia | left; simpl; lia]).
  unfold mulback. destruct (classic (inotin 0 (mbden i j))) as [H|H].
  - rewrite cond_true by exact H. unfold mbcorner; cbn [fst snd]. split.
    + rewrite <- zcdiv_fin.
      apply (corner_cdiv_lb i (mbden i j) (Fin v) (Fin w));
        [apply inotin_zero_sign; exact H
        | exact (proj1 Hv) | exact (proj2 Hv) | exact (proj1 Hd) | exact (proj2 Hd)].
    + rewrite <- zfdiv_fin.
      apply (corner_fdiv_ub i (mbden i j) (Fin v) (Fin w));
        [apply inotin_zero_sign; exact H
        | exact (proj1 Hv) | exact (proj2 Hv) | exact (proj1 Hd) | exact (proj2 Hd)].
  - rewrite cond_false by exact H. destruct (classic (inotin 0 i)) as [H2|H2].
    + rewrite cond_true by exact H2. unfold mbcrude; cbn [fst snd].
      destruct (crude_bounds i (Fin v) (Fin w) (proj1 Hv) (proj2 Hv) Hsgn) as [Hc Hf].
      rewrite zcdiv_fin in Hc. rewrite zfdiv_fin in Hf. split; assumption.
    + rewrite cond_false by exact H2. unfold itop; cbn [fst snd]. split; exact I.
Qed.

Lemma mulback_sound (i j : Itv) (v w q : Z) :
  igam i v -> igam j w -> w <> 0 -> v = q * w -> igam (mulback i j) q.
Proof.
  intros Hv Hw Hw0 E.
  destruct (proj1 (mul_iff_cdiv_fdiv v q w Hw0) E) as [Ec Ef].
  destruct (mulback_bounds i j v w Hv Hw Hw0) as [H1 H2].
  split; [rewrite Ec; exact H1 | rewrite Ef; exact H2].
Qed.

(** When zero is excluded from the numerators, it is excluded from the
    corner-based result as well. *)
Lemma mbcorner_no_zero (i j : Itv) :
  ~ isbot i -> ~ isbot j -> inotin 0 i -> inotin 0 j -> inotin 0 (mbcorner i j).
Proof.
  intros Hi Hj Hzi Hzj.
  destruct (notbot_inv i Hi) as [Hord _]. destruct (notbot_inv j Hj) as [Hordj _].
  intros [Hc1 Hc2].
  destruct (inotin_zero_sign i Hzi) as [Hsi|Hsi];
    destruct (inotin_zero_sign j Hzj) as [Hsj|Hsj].
  - assert (H1 : zle (Fin 1) (fst (mbcorner i j))).
    { unfold mbcorner; cbn [fst snd]. apply zmin4_glb; apply zcdiv_ge_one; left;
        split; first [exact Hsi | exact Hsj
                     | eapply zle_trans; [exact Hsi | exact Hord]
                     | eapply zle_trans; [exact Hsj | exact Hordj]]. }
    pose proof (zle_trans _ _ _ H1 Hc1) as Hx. simpl in Hx. lia.
  - assert (H1 : zle (snd (mbcorner i j)) (Fin (-1))).
    { unfold mbcorner; cbn [fst snd]. apply zmax4_lub; apply zfdiv_le_neg_one; left;
        split; first [exact Hsi | exact Hsj
                     | eapply zle_trans; [exact Hsi | exact Hord]
                     | eapply zle_trans; [exact Hordj | exact Hsj]]. }
    pose proof (zle_trans _ _ _ Hc2 H1) as Hx. simpl in Hx. lia.
  - assert (H1 : zle (snd (mbcorner i j)) (Fin (-1))).
    { unfold mbcorner; cbn [fst snd]. apply zmax4_lub; apply zfdiv_le_neg_one; right;
        split; first [exact Hsi | exact Hsj
                     | eapply zle_trans; [exact Hord | exact Hsi]
                     | eapply zle_trans; [exact Hsj | exact Hordj]]. }
    pose proof (zle_trans _ _ _ Hc2 H1) as Hx. simpl in Hx. lia.
  - assert (H1 : zle (Fin 1) (fst (mbcorner i j))).
    { unfold mbcorner; cbn [fst snd]. apply zmin4_glb; apply zcdiv_ge_one; right;
        split; first [exact Hsi | exact Hsj
                     | eapply zle_trans; [exact Hord | exact Hsi]
                     | eapply zle_trans; [exact Hordj | exact Hsj]]. }
    pose proof (zle_trans _ _ _ H1 Hc1) as Hx. simpl in Hx. lia.
Qed.

Lemma mbcrude_pm_one (i : Itv) :
  ~ isbot i -> inotin 0 i ->
  zle (fst (mbcrude i)) (Fin (-1)) /\ zle (Fin 1) (snd (mbcrude i)).
Proof.
  intros Hnb H. destruct (notbot_inv i Hnb) as [Hord _].
  destruct (inotin_zero_sign i H) as [Hs|Hs]; unfold mbcrude; cbn [fst snd]; split.
  - eapply zle_trans; [apply zmin_le_r |].
    apply (proj1 (zneg_le (Fin 1) (snd i))). eapply zle_trans; [exact Hs | exact Hord].
  - eapply zle_trans; [| apply zmax_ge_r]. eapply zle_trans; [exact Hs | exact Hord].
  - eapply zle_trans; [apply zmin_le_l |]. eapply zle_trans; [exact Hord | exact Hs].
  - eapply zle_trans; [| apply zmax_ge_l].
    apply (proj1 (zneg_le (fst i) (Fin (-1)))). eapply zle_trans; [exact Hord | exact Hs].
Qed.

(** Monotonicity of [mulback], for non-degenerate arguments. *)
Lemma mulback_mono (i i' j j' : Itv) :
  ~ isbot i -> ~ isbot (mbden i j) -> ile i i' -> ile j j' ->
  ile (mulback i j) (mulback i' j').
Proof.
  intros Hi Hm Hii Hjj.
  assert (Hi' : ~ isbot i')
    by (intros Hb; apply Hi, (isbot_mono _ _ (proj1 (ile_gam _ _) Hii) Hb)).
  assert (Hdd : ile (mbden i j) (mbden i' j')) by (apply mbden_mono; assumption).
  assert (Hm' : ~ isbot (mbden i' j'))
    by (intros Hb; apply Hm, (isbot_mono _ _ (proj1 (ile_gam _ _) Hdd) Hb)).
  destruct (notbot_inv i Hi) as [Hord _].
  destruct (notbot_inv (mbden i j) Hm) as [Hordm _].
  assert (Hpi : ipre i i') by (destruct Hii as [Hb|Hp]; [contradiction | exact Hp]).
  assert (Hpm : ipre (mbden i j) (mbden i' j'))
    by (destruct Hdd as [Hb|Hp]; [contradiction | exact Hp]).
  assert (A1 : zle (fst i') (fst i)) by exact (proj1 Hpi).
  assert (A4 : zle (snd i) (snd i')) by exact (proj2 Hpi).
  assert (A2 : zle (fst i) (snd i')) by (eapply zle_trans; [exact Hord | exact A4]).
  assert (A3 : zle (fst i') (snd i)) by (eapply zle_trans; [exact A1 | exact Hord]).
  assert (B1 : zle (fst (mbden i' j')) (fst (mbden i j))) by exact (proj1 Hpm).
  assert (B4 : zle (snd (mbden i j)) (snd (mbden i' j'))) by exact (proj2 Hpm).
  assert (B2 : zle (fst (mbden i j)) (snd (mbden i' j')))
    by (eapply zle_trans; [exact Hordm | exact B4]).
  assert (B3 : zle (fst (mbden i' j')) (snd (mbden i j)))
    by (eapply zle_trans; [exact B1 | exact Hordm]).
  unfold mulback. destruct (classic (inotin 0 (mbden i' j'))) as [H'|H'].
  - assert (H : inotin 0 (mbden i j))
      by (intros Hc; apply H', (proj1 (ile_gam _ _) Hdd), Hc).
    rewrite !cond_true by assumption.
    assert (Hs' : zle (Fin 1) (fst (mbden i' j')) \/ zle (snd (mbden i' j')) (Fin (-1)))
      by (apply inotin_zero_sign; exact H').
    right. unfold mbcorner; cbn [fst snd]. split.
    + apply zmin4_glb; apply (corner_cdiv_lb i' (mbden i' j')); assumption.
    + apply zmax4_lub; apply (corner_fdiv_ub i' (mbden i' j')); assumption.
  - rewrite (cond_false (inotin 0 (mbden i' j')) _ _ H').
    destruct (classic (inotin 0 (mbden i j))) as [H|H].
    + rewrite cond_true by exact H.
      destruct (classic (inotin 0 i')) as [Hz'|Hz'].
      * rewrite cond_true by exact Hz'.
        assert (Sq1 : zle (Fin 1) (fst (mbden i j)) \/ zle (fst (mbden i j)) (Fin (-1))).
        { destruct (inotin_zero_sign (mbden i j) H) as [S|S];
            [left; exact S | right; eapply zle_trans; [exact Hordm | exact S]]. }
        assert (Sq2 : zle (Fin 1) (snd (mbden i j)) \/ zle (snd (mbden i j)) (Fin (-1))).
        { destruct (inotin_zero_sign (mbden i j) H) as [S|S];
            [left; eapply zle_trans; [exact S | exact Hordm] | right; exact S]. }
        right. unfold mbcorner, mbcrude; cbn [fst snd]. split.
        -- apply zmin4_glb;
             [ apply (proj1 (crude_bounds i' (fst i) (fst (mbden i j)) A1 A2 Sq1))
             | apply (proj1 (crude_bounds i' (fst i) (snd (mbden i j)) A1 A2 Sq2))
             | apply (proj1 (crude_bounds i' (snd i) (fst (mbden i j)) A3 A4 Sq1))
             | apply (proj1 (crude_bounds i' (snd i) (snd (mbden i j)) A3 A4 Sq2))].
        -- apply zmax4_lub;
             [ apply (proj2 (crude_bounds i' (fst i) (fst (mbden i j)) A1 A2 Sq1))
             | apply (proj2 (crude_bounds i' (fst i) (snd (mbden i j)) A1 A2 Sq2))
             | apply (proj2 (crude_bounds i' (snd i) (fst (mbden i j)) A3 A4 Sq1))
             | apply (proj2 (crude_bounds i' (snd i) (snd (mbden i j)) A3 A4 Sq2))].
      * rewrite cond_false by exact Hz'. apply itop_ge.
    + rewrite cond_false by exact H.
      destruct (classic (inotin 0 i')) as [Hz'|Hz'].
      * assert (Hz : inotin 0 i)
          by (intros Hc; apply Hz', (proj1 (ile_gam _ _) Hii), Hc).
        rewrite !cond_true by assumption. right. unfold mbcrude; cbn [fst snd]. split.
        -- apply zmin_mono; [exact A1 | apply (proj1 (zneg_le (snd i) (snd i'))); exact A4].
        -- apply zmax_mono; [apply (proj1 (zneg_le (fst i') (fst i))); exact A1 | exact A4].
      * rewrite (cond_false (inotin 0 i') (mbcrude i') itop Hz'). apply itop_ge.
Qed.

(** *** The two multiplication propagators *)

(** The propagator of Figure 1-III: the product is propagated forward, and
    the two divisions are run backwards whenever zero is excluded. *)
Definition mul2026_y (x y z : V) (d : IDom) : IDom :=
  cond (inotin 0 (d x) \/ inotin 0 (d z))
       (isem_fdiv y x z (isem_cdiv y x z d)) d.

Definition mul2026_z (x y z : V) (d : IDom) : IDom :=
  cond (inotin 0 (d x) \/ inotin 0 (d y))
       (isem_fdiv z x y (isem_cdiv z x y d)) d.

Definition isem_mul2026 (x y z : V) : IDom -> IDom :=
  seqset x (fun d => imul (d y) (d z))
    (fun d => mul2026_z x y z (mul2026_y x y z d)).

(** The propagator of Figure 2 (Apt and Zoeteweij). *)
Definition isem_mul2007 (x y z : V) : IDom -> IDom :=
  seqset x (fun d => imul (d y) (d z))
    (seqset y (fun d => mulback (d x) (d z))
      (seqset z (fun d => mulback (d x) (d y)) (fun d => d))).

(** *** Generic consequences of bestness *)

Lemma best_props (p : IDom -> IDom) (c : constr) :
  (forall d, peq (P := IDom) (p d) (isem_best c d)) ->
  reductive (P := IDom) p /\ monotone (P := IDom) p
  /\ (forall d, isbotI d -> isbotI (p d)).
Proof.
  intros H. split; [| split].
  - apply (reductive_peq p (isem_best c) H), best_reductive.
  - apply (monotone_peq p (isem_best c) H), best_monotone.
  - intros d Hb. exact (best_keeps_bot c p d (H d) Hb).
Qed.

Lemma monotone_comp (p q : IDom -> IDom) :
  monotone (P := IDom) p -> monotone (P := IDom) q ->
  monotone (P := IDom) (fun d => p (q d)).
Proof. intros Hp Hq d d' H. apply Hp, Hq, H. Qed.

Lemma ple_upd_meet (d : IDom) (x : V) (i : Itv) :
  ple (p := IDom) (upd d x (imeet (d x) i)) d.
Proof.
  right. intros u. destruct (Veq_dec x u) as [E|E].
  - subst u. rewrite upd_eq. apply imeet_le_l.
  - rewrite upd_neq by exact E. apply ile_refl.
Qed.

Lemma seqset_botI (x : V) (e : IDom -> Itv) (k : IDom -> IDom) (d : IDom) :
  (forall dd, isbotI dd -> isbotI (k dd)) -> isbotI d -> isbotI (seqset x e k d).
Proof.
  intros Hk Hb. destruct (classic (isbot (imeet (d x) (e d)))) as [H|H].
  - rewrite (seqset_bot x e k d H). exists x. rewrite upd_eq. exact H.
  - rewrite (seqset_nobot x e k d H). apply Hk.
    destruct Hb as [u Hu]. exists u. destruct (Veq_dec x u) as [E|E].
    + exfalso. subst u. apply H.
      apply (isbot_mono _ (d x));
        [intros v Hv; exact (proj1 (proj1 (igam_imeet _ _ v) Hv)) | exact Hu].
    + rewrite upd_neq by exact E. exact Hu.
Qed.

(** *** Elementary facts about the two conditional blocks *)

Lemma guard_nonzero_z (d : IDom) (x y z : V) (a : Asn) :
  (forall u, igam (d u) (a u)) -> a x = a y * a z ->
  (inotin 0 (d x) \/ inotin 0 (d z)) -> a z <> 0.
Proof.
  intros Hdom Hr [H|H] E.
  - apply H. replace 0 with (a x) by (rewrite Hr, E; ring). apply Hdom.
  - apply H. rewrite <- E. apply Hdom.
Qed.

Lemma guard_nonzero_y (d : IDom) (x y z : V) (a : Asn) :
  (forall u, igam (d u) (a u)) -> a x = a y * a z ->
  (inotin 0 (d x) \/ inotin 0 (d y)) -> a y <> 0.
Proof.
  intros Hdom Hr [H|H] E.
  - apply H. replace 0 with (a x) by (rewrite Hr, E; ring). apply Hdom.
  - apply H. rewrite <- E. apply Hdom.
Qed.

(** The constraint [x = y.z] entails the two division constraints used by
    the propagator (Theorem of Section "Multiplication"). *)
Lemma mul_rel_cdiv_y (x y z : V) (a : Asn) :
  a x = a y * a z -> a z <> 0 -> rel (mkC y x z OCdiv) a.
Proof.
  intros Hr Hz. unfold rel; cbn [cx cy cz cop]. split; [exact Hz |].
  exact (proj1 (proj1 (mul_iff_cdiv_fdiv (a x) (a y) (a z) Hz) Hr)).
Qed.

Lemma mul_rel_fdiv_y (x y z : V) (a : Asn) :
  a x = a y * a z -> a z <> 0 -> rel (mkC y x z OFdiv) a.
Proof.
  intros Hr Hz. unfold rel; cbn [cx cy cz cop]. split; [exact Hz |].
  exact (proj2 (proj1 (mul_iff_cdiv_fdiv (a x) (a y) (a z) Hz) Hr)).
Qed.

Lemma mul_rel_cdiv_z (x y z : V) (a : Asn) :
  a x = a y * a z -> a y <> 0 -> rel (mkC z x y OCdiv) a.
Proof.
  intros Hr Hy. unfold rel; cbn [cx cy cz cop]. split; [exact Hy |].
  assert (Hr' : a x = a z * a y) by (rewrite Hr; ring).
  exact (proj1 (proj1 (mul_iff_cdiv_fdiv (a x) (a z) (a y) Hy) Hr')).
Qed.

Lemma mul_rel_fdiv_z (x y z : V) (a : Asn) :
  a x = a y * a z -> a y <> 0 -> rel (mkC z x y OFdiv) a.
Proof.
  intros Hr Hy. unfold rel; cbn [cx cy cz cop]. split; [exact Hy |].
  assert (Hr' : a x = a z * a y) by (rewrite Hr; ring).
  exact (proj2 (proj1 (mul_iff_cdiv_fdiv (a x) (a z) (a y) Hy) Hr')).
Qed.

Lemma igam_ipoint (v w : Z) : igam (ipoint w) v <-> v = w.
Proof. unfold ipoint, igam; cbn [fst snd]; simpl. lia. Qed.

Lemma igam_ipoints_refl (a : Asn) (u : V) : igam (ipoints a u) (a u).
Proof. apply igam_ipoints. reflexivity. Qed.

(** A best propagator leaves a solution point untouched. *)
Lemma best_point_id (c : constr) (p : IDom -> IDom) (a : Asn) :
  (forall d, peq (P := IDom) (p d) (isem_best c d)) -> rel c a ->
  p (ipoints a) = ipoints a.
Proof.
  intros Hbest Hr.
  assert (Hpeq : peq (P := IDom) (p (ipoints a)) (ipoints a))
    by (eapply peq_trans; [apply Hbest | apply best_point_sol; exact Hr]).
  assert (Hnb : ~ isbotI (p (ipoints a)))
    by (intros Hb; apply (ipoints_nobot a); exact (proj1 (peq_isbotI _ _ Hpeq) Hb)).
  apply functional_extensionality. intros u.
  exact (peq_IDom_pointwise _ _ Hpeq Hnb u).
Qed.

(** *** The two division blocks of the 2026 propagator *)

Lemma divy_props (x y z : V) : x <> y -> x <> z -> y <> z ->
  (forall d, ple (p := IDom) (isem_fdiv y x z (isem_cdiv y x z d)) d)
  /\ monotone (P := IDom) (fun d => isem_fdiv y x z (isem_cdiv y x z d))
  /\ (forall d, isbotI d -> isbotI (isem_fdiv y x z (isem_cdiv y x z d))).
Proof.
  intros Hxy Hxz Hyz.
  assert (Hf : forall d, peq (P := IDom) (isem_fdiv y x z d) (isem_best (mkC y x z OFdiv) d))
    by (intros d; apply fdiv_best; congruence).
  assert (Hc : forall d, peq (P := IDom) (isem_cdiv y x z d) (isem_best (mkC y x z OCdiv) d))
    by (intros d; apply cdiv_best; congruence).
  destruct (best_props _ _ Hf) as (Hfr & Hfm & Hfb).
  destruct (best_props _ _ Hc) as (Hcr & Hcm & Hcb).
  split; [| split].
  - intros d. eapply ple_trans; [apply Hfr | apply Hcr].
  - apply monotone_comp; assumption.
  - intros d Hb. apply Hfb, Hcb, Hb.
Qed.

Lemma divz_props (x y z : V) : x <> y -> x <> z -> y <> z ->
  (forall d, ple (p := IDom) (isem_fdiv z x y (isem_cdiv z x y d)) d)
  /\ monotone (P := IDom) (fun d => isem_fdiv z x y (isem_cdiv z x y d))
  /\ (forall d, isbotI d -> isbotI (isem_fdiv z x y (isem_cdiv z x y d))).
Proof.
  intros Hxy Hxz Hyz.
  assert (Hf : forall d, peq (P := IDom) (isem_fdiv z x y d) (isem_best (mkC z x y OFdiv) d))
    by (intros d; apply fdiv_best; congruence).
  assert (Hc : forall d, peq (P := IDom) (isem_cdiv z x y d) (isem_best (mkC z x y OCdiv) d))
    by (intros d; apply cdiv_best; congruence).
  destruct (best_props _ _ Hf) as (Hfr & Hfm & Hfb).
  destruct (best_props _ _ Hc) as (Hcr & Hcm & Hcb).
  split; [| split].
  - intros d. eapply ple_trans; [apply Hfr | apply Hcr].
  - apply monotone_comp; assumption.
  - intros d Hb. apply Hfb, Hcb, Hb.
Qed.

Lemma divy_keeps (x y z : V) : x <> y -> x <> z -> y <> z ->
  forall (d : IDom) (a : Asn), (forall u, igam (d u) (a u)) ->
  a x = a y * a z -> a z <> 0 ->
  forall u, igam (isem_fdiv y x z (isem_cdiv y x z d) u) (a u).
Proof.
  intros Hxy Hxz Hyz d a Hdom Hr Hz.
  assert (H1 : forall u, igam (isem_cdiv y x z d u) (a u)).
  { apply (best_keeps (mkC y x z OCdiv) _ d a);
      [intros; apply cdiv_best; congruence | exact Hdom
       | apply mul_rel_cdiv_y; assumption]. }
  apply (best_keeps (mkC y x z OFdiv) _ _ a);
    [intros; apply fdiv_best; congruence | exact H1
     | apply mul_rel_fdiv_y; assumption].
Qed.

Lemma divz_keeps (x y z : V) : x <> y -> x <> z -> y <> z ->
  forall (d : IDom) (a : Asn), (forall u, igam (d u) (a u)) ->
  a x = a y * a z -> a y <> 0 ->
  forall u, igam (isem_fdiv z x y (isem_cdiv z x y d) u) (a u).
Proof.
  intros Hxy Hxz Hyz d a Hdom Hr Hy.
  assert (H1 : forall u, igam (isem_cdiv z x y d u) (a u)).
  { apply (best_keeps (mkC z x y OCdiv) _ d a);
      [intros; apply cdiv_best; congruence | exact Hdom
       | apply mul_rel_cdiv_z; assumption]. }
  apply (best_keeps (mkC z x y OFdiv) _ _ a);
    [intros; apply fdiv_best; congruence | exact H1
     | apply mul_rel_fdiv_z; assumption].
Qed.

(** *** The two conditional blocks *)

Lemma mul2026_y_red (x y z : V) : x <> y -> x <> z -> y <> z ->
  reductive (P := IDom) (mul2026_y x y z).
Proof.
  intros Hxy Hxz Hyz. destruct (divy_props x y z Hxy Hxz Hyz) as (Hr & _ & _).
  intros d. unfold mul2026_y.
  destruct (classic (inotin 0 (d x) \/ inotin 0 (d z))) as [H|H].
  - rewrite cond_true by exact H. apply Hr.
  - rewrite cond_false by exact H. apply ple_refl.
Qed.

Lemma mul2026_z_red (x y z : V) : x <> y -> x <> z -> y <> z ->
  reductive (P := IDom) (mul2026_z x y z).
Proof.
  intros Hxy Hxz Hyz. destruct (divz_props x y z Hxy Hxz Hyz) as (Hr & _ & _).
  intros d. unfold mul2026_z.
  destruct (classic (inotin 0 (d x) \/ inotin 0 (d y))) as [H|H].
  - rewrite cond_true by exact H. apply Hr.
  - rewrite cond_false by exact H. apply ple_refl.
Qed.

Lemma mul2026_y_bot (x y z : V) : x <> y -> x <> z -> y <> z ->
  forall d, isbotI d -> isbotI (mul2026_y x y z d).
Proof.
  intros Hxy Hxz Hyz d Hbd. destruct (divy_props x y z Hxy Hxz Hyz) as (_ & _ & Hb).
  unfold mul2026_y.
  destruct (classic (inotin 0 (d x) \/ inotin 0 (d z))) as [H|H].
  - rewrite cond_true by exact H. now apply Hb.
  - rewrite cond_false by exact H. exact Hbd.
Qed.

Lemma mul2026_z_bot (x y z : V) : x <> y -> x <> z -> y <> z ->
  forall d, isbotI d -> isbotI (mul2026_z x y z d).
Proof.
  intros Hxy Hxz Hyz d Hbd. destruct (divz_props x y z Hxy Hxz Hyz) as (_ & _ & Hb).
  unfold mul2026_z.
  destruct (classic (inotin 0 (d x) \/ inotin 0 (d y))) as [H|H].
  - rewrite cond_true by exact H. now apply Hb.
  - rewrite cond_false by exact H. exact Hbd.
Qed.

Lemma mul2026_y_mono_nb (x y z : V) : x <> y -> x <> z -> y <> z ->
  mono_nb (mul2026_y x y z).
Proof.
  intros Hxy Hxz Hyz. destruct (divy_props x y z Hxy Hxz Hyz) as (Hr & Hm & _).
  intros d d' Hd H Hnb u. unfold mul2026_y in Hnb |- *.
  destruct (classic (inotin 0 (d x) \/ inotin 0 (d z))) as [Hg|Hg].
  - rewrite (cond_true (inotin 0 (d x) \/ inotin 0 (d z)) _ _ Hg) in Hnb |- *.
    destruct (classic (inotin 0 (d' x) \/ inotin 0 (d' z))) as [Hg'|Hg'].
    + rewrite (cond_true (inotin 0 (d' x) \/ inotin 0 (d' z)) _ _ Hg').
      exact (mono_nb_of_monotone _ Hm d d' Hd H Hnb u).
    + rewrite (cond_false (inotin 0 (d' x) \/ inotin 0 (d' z)) _ _ Hg').
      eapply ile_trans; [| apply H].
      apply (red_pointwise (fun dd => isem_fdiv y x z (isem_cdiv y x z dd)) d);
        [apply Hr | exact Hnb].
  - rewrite (cond_false (inotin 0 (d x) \/ inotin 0 (d z)) _ _ Hg).
    assert (Hg' : ~ (inotin 0 (d' x) \/ inotin 0 (d' z))).
    { intros [Hc|Hc]; apply Hg; [left | right]; intros Hv; apply Hc;
        exact (proj1 (ile_gam _ _) (H _) _ Hv). }
    rewrite (cond_false (inotin 0 (d' x) \/ inotin 0 (d' z)) _ _ Hg'). apply H.
Qed.

Lemma mul2026_z_mono_nb (x y z : V) : x <> y -> x <> z -> y <> z ->
  mono_nb (mul2026_z x y z).
Proof.
  intros Hxy Hxz Hyz. destruct (divz_props x y z Hxy Hxz Hyz) as (Hr & Hm & _).
  intros d d' Hd H Hnb u. unfold mul2026_z in Hnb |- *.
  destruct (classic (inotin 0 (d x) \/ inotin 0 (d y))) as [Hg|Hg].
  - rewrite (cond_true (inotin 0 (d x) \/ inotin 0 (d y)) _ _ Hg) in Hnb |- *.
    destruct (classic (inotin 0 (d' x) \/ inotin 0 (d' y))) as [Hg'|Hg'].
    + rewrite (cond_true (inotin 0 (d' x) \/ inotin 0 (d' y)) _ _ Hg').
      exact (mono_nb_of_monotone _ Hm d d' Hd H Hnb u).
    + rewrite (cond_false (inotin 0 (d' x) \/ inotin 0 (d' y)) _ _ Hg').
      eapply ile_trans; [| apply H].
      apply (red_pointwise (fun dd => isem_fdiv z x y (isem_cdiv z x y dd)) d);
        [apply Hr | exact Hnb].
  - rewrite (cond_false (inotin 0 (d x) \/ inotin 0 (d y)) _ _ Hg).
    assert (Hg' : ~ (inotin 0 (d' x) \/ inotin 0 (d' y))).
    { intros [Hc|Hc]; apply Hg; [left | right]; intros Hv; apply Hc;
        exact (proj1 (ile_gam _ _) (H _) _ Hv). }
    rewrite (cond_false (inotin 0 (d' x) \/ inotin 0 (d' y)) _ _ Hg'). apply H.
Qed.

(** *** [CLAIM 19] The 2026 propagator for [x = y.z] *)

Lemma mul2026_bot (x y z : V) : x <> y -> x <> z -> y <> z ->
  forall d, isbotI d -> isbotI (isem_mul2026 x y z d).
Proof.
  intros Hxy Hxz Hyz d Hb. unfold isem_mul2026.
  apply seqset_botI; [| exact Hb].
  intros dd Hdd. apply mul2026_z_bot; try assumption.
  apply mul2026_y_bot; assumption.
Qed.

Lemma mul2026_red (x y z : V) : x <> y -> x <> z -> y <> z ->
  reductive (P := IDom) (isem_mul2026 x y z).
Proof.
  intros Hxy Hxz Hyz d. unfold isem_mul2026.
  destruct (classic (isbot (imeet (d x) (imul (d y) (d z))))) as [H|H].
  - rewrite (seqset_bot _ _ _ _ H). left. exists x. rewrite upd_eq. exact H.
  - rewrite (seqset_nobot _ _ _ _ H).
    eapply ple_trans; [apply mul2026_z_red; assumption |].
    eapply ple_trans; [apply mul2026_y_red; assumption |].
    apply ple_upd_meet.
Qed.

Lemma mul2026_mono (x y z : V) : x <> y -> x <> z -> y <> z ->
  monotone (P := IDom) (isem_mul2026 x y z).
Proof.
  intros Hxy Hxz Hyz.
  apply monotone_of_nb; [now apply mul2026_bot |].
  unfold isem_mul2026. apply mono_nb_seqset.
  - intros d d' Hd H. apply imul_mono;
      [intros Hc; apply Hd; now exists y | intros Hc; apply Hd; now exists z
       | apply H | apply H].
  - apply mono_nb_comp.
    + intros dd Hdd. now apply mul2026_z_bot.
    + now apply mul2026_z_mono_nb.
    + now apply mul2026_y_mono_nb.
Qed.

Lemma mul2026_sound (x y z : V) : x <> y -> x <> z -> y <> z ->
  sound GalI (xsem (mkC x y z OMul)) (isem_mul2026 x y z).
Proof.
  intros Hxy Hxz Hyz. apply sound_via_keep.
  intros d a Hdom Hr u. unfold rel in Hr; cbn [cx cy cz cop] in Hr.
  assert (Hm : igam (imeet (d x) (imul (d y) (d z))) (a x)).
  { apply igam_imeet. split; [apply Hdom |].
    rewrite Hr. apply imul_sound; apply Hdom. }
  unfold isem_mul2026.
  rewrite (seqset_nobot _ _ _ _ (igam_notbot _ _ Hm)).
  set (d1 := upd d x (imeet (d x) (imul (d y) (d z)))).
  assert (Hdom1 : forall w, igam (d1 w) (a w)).
  { intros w. unfold d1. destruct (Veq_dec x w) as [E|E].
    - subst w. rewrite upd_eq. exact Hm.
    - rewrite upd_neq by exact E. apply Hdom. }
  assert (Hdom2 : forall w, igam (mul2026_y x y z d1 w) (a w)).
  { intros w. unfold mul2026_y.
    destruct (classic (inotin 0 (d1 x) \/ inotin 0 (d1 z))) as [Hg|Hg].
    - rewrite cond_true by exact Hg. apply divy_keeps; try assumption.
      exact (guard_nonzero_z d1 x y z a Hdom1 Hr Hg).
    - rewrite cond_false by exact Hg. apply Hdom1. }
  set (d2 := mul2026_y x y z d1) in *.
  unfold mul2026_z.
  destruct (classic (inotin 0 (d2 x) \/ inotin 0 (d2 y))) as [Hg|Hg].
  - rewrite cond_true by exact Hg. apply divz_keeps; try assumption.
    exact (guard_nonzero_y d2 x y z a Hdom2 Hr Hg).
  - rewrite cond_false by exact Hg. apply Hdom2.
Qed.

Lemma mul2026_on_asn (x y z : V) : x <> y -> x <> z -> y <> z ->
  best_on_asn (mkC x y z OMul) (isem_mul2026 x y z).
Proof.
  intros Hxy Hxz Hyz a.
  destruct (classic (rel (mkC x y z OMul) a)) as [Hr|Hr].
  - assert (Hrel : a x = a y * a z) by (unfold rel in Hr; cbn [cx cy cz cop] in Hr; exact Hr).
    assert (Hcy : forall d, peq (P := IDom) (isem_cdiv y x z d) (isem_best (mkC y x z OCdiv) d))
      by (intros d; apply cdiv_best; congruence).
    assert (Hfy : forall d, peq (P := IDom) (isem_fdiv y x z d) (isem_best (mkC y x z OFdiv) d))
      by (intros d; apply fdiv_best; congruence).
    assert (Hcz : forall d, peq (P := IDom) (isem_cdiv z x y d) (isem_best (mkC z x y OCdiv) d))
      by (intros d; apply cdiv_best; congruence).
    assert (Hfz : forall d, peq (P := IDom) (isem_fdiv z x y d) (isem_best (mkC z x y OFdiv) d))
      by (intros d; apply fdiv_best; congruence).
    assert (Em : imeet (ipoints a x) (imul (ipoints a y) (ipoints a z)) = ipoints a x).
    { unfold ipoints. rewrite imul_point, <- Hrel. apply imeet_point_in.
      apply igam_ipoint. reflexivity. }
    assert (Ey : mul2026_y x y z (ipoints a) = ipoints a).
    { unfold mul2026_y.
      destruct (classic (inotin 0 (ipoints a x) \/ inotin 0 (ipoints a z))) as [Hg|Hg].
      - rewrite cond_true by exact Hg.
        assert (Hz : a z <> 0)
          by (exact (guard_nonzero_z (ipoints a) x y z a (igam_ipoints_refl a) Hrel Hg)).
        rewrite (best_point_id _ _ a Hcy (mul_rel_cdiv_y x y z a Hrel Hz)).
        exact (best_point_id _ _ a Hfy (mul_rel_fdiv_y x y z a Hrel Hz)).
      - rewrite cond_false by exact Hg. reflexivity. }
    assert (Ez : mul2026_z x y z (ipoints a) = ipoints a).
    { unfold mul2026_z.
      destruct (classic (inotin 0 (ipoints a x) \/ inotin 0 (ipoints a y))) as [Hg|Hg].
      - rewrite cond_true by exact Hg.
        assert (Hy : a y <> 0)
          by (exact (guard_nonzero_y (ipoints a) x y z a (igam_ipoints_refl a) Hrel Hg)).
        rewrite (best_point_id _ _ a Hcz (mul_rel_cdiv_z x y z a Hrel Hy)).
        exact (best_point_id _ _ a Hfz (mul_rel_fdiv_z x y z a Hrel Hy)).
      - rewrite cond_false by exact Hg. reflexivity. }
    assert (E : isem_mul2026 x y z (ipoints a) = ipoints a).
    { unfold isem_mul2026.
      rewrite (seqset_nobot x _ _ (ipoints a)) by
        (rewrite Em; exact (igam_notbot _ _ (igam_ipoints_refl a x))).
      rewrite Em, upd_same, Ey. exact Ez. }
    rewrite E. apply peq_sym, best_point_sol, Hr.
  - assert (Hb : isbot (imeet (ipoints a x) (imul (ipoints a y) (ipoints a z)))).
    { unfold ipoints. rewrite imul_point. apply imeet_point_out.
      intros Hv. apply Hr. unfold rel; cbn [cx cy cz cop].
      exact (proj1 (igam_ipoint _ _) Hv). }
    apply peq_bot; [| exact (best_point_nosol _ a x Hr)].
    unfold isem_mul2026. rewrite (seqset_bot x _ _ (ipoints a) Hb).
    exists x. rewrite upd_eq. exact Hb.
Qed.

(** *** [CLAIM 20] The propagator of Apt and Zoeteweij *)

Lemma igam_itop (v : Z) : igam itop v.
Proof. split; simpl; exact I. Qed.

Lemma igam_convex (i : Itv) (u v w : Z) :
  igam i u -> igam i w -> u <= v <= w -> igam i v.
Proof.
  intros [H1 _] [_ H2] Hle. split.
  - eapply zle_trans; [exact H1 | simpl; lia].
  - eapply zle_trans; [| exact H2]. simpl; lia.
Qed.

Lemma zero_in_of_le_point (i : Itv) : ~ isbot i -> ile i (ipoint 0) -> igam i 0.
Proof.
  intros Hnb Hle. destruct (notbot_nonempty i Hnb) as [v Hv].
  assert (Hv0 : v = 0)
    by (apply (proj1 (igam_ipoint v 0)); apply (proj1 (ile_gam _ _) Hle); exact Hv).
  subst v. exact Hv.
Qed.

(** When zero belongs to both arguments, [mulback] gives no information. *)
Lemma mulback_top (i j : Itv) : igam i 0 -> igam j 0 -> mulback i j = itop.
Proof.
  intros Hi Hj. assert (Hni : ~ inotin 0 i) by (intros H; apply H; exact Hi).
  unfold mulback. rewrite (cond_false (inotin 0 (mbden i j))).
  - rewrite (cond_false (inotin 0 i) _ _ Hni). reflexivity.
  - unfold mbden. rewrite (cond_false (inotin 0 i) _ _ Hni).
    intros H; apply H; exact Hj.
Qed.

Lemma mulback_sound_all (i j : Itv) (v w q : Z) :
  igam i v -> igam j w -> v = q * w -> igam (mulback i j) q.
Proof.
  intros Hv Hw Hr. destruct (Z.eq_dec w 0) as [E|E].
  - subst w. rewrite (mulback_top i j).
    + apply igam_itop.
    + replace 0 with v by (rewrite Hr; ring). exact Hv.
    + exact Hw.
  - exact (mulback_sound i j v w q Hv Hw E Hr).
Qed.

Lemma mul2007_pw_red (x y z : V) : pw_red (isem_mul2007 x y z).
Proof.
  unfold isem_mul2007.
  apply pw_red_seqset, pw_red_seqset, pw_red_seqset, pw_red_id.
Qed.

Lemma mul2007_red (x y z : V) : reductive (P := IDom) (isem_mul2007 x y z).
Proof. intros d. right. intros u. apply mul2007_pw_red. Qed.

Lemma mul2007_bot (x y z : V) :
  forall d, isbotI d -> isbotI (isem_mul2007 x y z d).
Proof. intros d Hb. exact (pw_red_isbotI _ d (mul2007_pw_red x y z) Hb). Qed.

Lemma mul2007_sound (x y z : V) : x <> y -> x <> z -> y <> z ->
  sound GalI (xsem (mkC x y z OMul)) (isem_mul2007 x y z).
Proof.
  intros Hxy Hxz Hyz. apply sound_via_keep.
  intros d a Hdom Hr u. unfold rel in Hr; cbn [cx cy cz cop] in Hr.
  unfold isem_mul2007.
  assert (Hmx : igam (imeet (d x) (imul (d y) (d z))) (a x)).
  { apply igam_imeet. split; [apply Hdom |].
    rewrite Hr. apply imul_sound; apply Hdom. }
  rewrite (seqset_nobot _ _ _ _ (igam_notbot _ _ Hmx)).
  set (d1 := upd d x (imeet (d x) (imul (d y) (d z)))).
  assert (Hdom1 : forall w, igam (d1 w) (a w)).
  { intros w. unfold d1. destruct (Veq_dec x w) as [E|E].
    - subst w. rewrite upd_eq. exact Hmx.
    - rewrite upd_neq by exact E. apply Hdom. }
  assert (Hmy : igam (imeet (d1 y) (mulback (d1 x) (d1 z))) (a y)).
  { apply igam_imeet. split; [apply Hdom1 |].
    apply (mulback_sound_all _ _ (a x) (a z) (a y));
      [apply Hdom1 | apply Hdom1 | exact Hr]. }
  rewrite (seqset_nobot _ _ _ _ (igam_notbot _ _ Hmy)).
  set (d2 := upd d1 y (imeet (d1 y) (mulback (d1 x) (d1 z)))).
  assert (Hdom2 : forall w, igam (d2 w) (a w)).
  { intros w. unfold d2. destruct (Veq_dec y w) as [E|E].
    - subst w. rewrite upd_eq. exact Hmy.
    - rewrite upd_neq by exact E. apply Hdom1. }
  assert (Hmz : igam (imeet (d2 z) (mulback (d2 x) (d2 y))) (a z)).
  { apply igam_imeet. split; [apply Hdom2 |].
    apply (mulback_sound_all _ _ (a x) (a y) (a z));
      [apply Hdom2 | apply Hdom2 | rewrite Hr; ring]. }
  rewrite (seqset_nobot _ _ _ _ (igam_notbot _ _ Hmz)).
  destruct (Veq_dec z u) as [E|E].
  - subst u. rewrite upd_eq. exact Hmz.
  - rewrite upd_neq by exact E. apply Hdom2.
Qed.

Lemma mul2007_on_asn (x y z : V) : x <> y -> x <> z -> y <> z ->
  best_on_asn (mkC x y z OMul) (isem_mul2007 x y z).
Proof.
  intros Hxy Hxz Hyz a.
  destruct (classic (rel (mkC x y z OMul) a)) as [Hr|Hr].
  - assert (Hrel : a x = a y * a z)
      by (unfold rel in Hr; cbn [cx cy cz cop] in Hr; exact Hr).
    assert (E : isem_mul2007 x y z (ipoints a) = ipoints a).
    { unfold isem_mul2007.
      assert (Em : imeet (ipoints a x) (imul (ipoints a y) (ipoints a z)) = ipoints a x).
      { unfold ipoints. rewrite imul_point, <- Hrel.
        apply imeet_point_in, igam_ipoint. reflexivity. }
      rewrite (seqset_nobot x _ _ (ipoints a))
        by (rewrite Em; exact (igam_notbot _ _ (igam_ipoints_refl a x))).
      rewrite Em, upd_same.
      assert (Ey : imeet (ipoints a y) (mulback (ipoints a x) (ipoints a z)) = ipoints a y).
      { apply (imeet_point_in (a y)).
        apply (mulback_sound_all _ _ (a x) (a z) (a y));
          [apply igam_ipoints_refl | apply igam_ipoints_refl | exact Hrel]. }
      rewrite (seqset_nobot y _ _ (ipoints a))
        by (rewrite Ey; exact (igam_notbot _ _ (igam_ipoints_refl a y))).
      rewrite Ey, upd_same.
      assert (Ez : imeet (ipoints a z) (mulback (ipoints a x) (ipoints a y)) = ipoints a z).
      { apply (imeet_point_in (a z)).
        apply (mulback_sound_all _ _ (a x) (a y) (a z));
          [apply igam_ipoints_refl | apply igam_ipoints_refl | rewrite Hrel; ring]. }
      rewrite (seqset_nobot z _ _ (ipoints a))
        by (rewrite Ez; exact (igam_notbot _ _ (igam_ipoints_refl a z))).
      rewrite Ez, upd_same. reflexivity. }
    rewrite E. apply peq_sym, best_point_sol, Hr.
  - assert (Hb : isbot (imeet (ipoints a x) (imul (ipoints a y) (ipoints a z)))).
    { unfold ipoints. rewrite imul_point. apply imeet_point_out.
      intros Hv. apply Hr. unfold rel; cbn [cx cy cz cop].
      exact (proj1 (igam_ipoint _ _) Hv). }
    apply peq_bot; [| exact (best_point_nosol _ a x Hr)].
    unfold isem_mul2007. rewrite (seqset_bot x _ _ (ipoints a) Hb).
    exists x. rewrite upd_eq. exact Hb.
Qed.

(** Monotonicity needs an invariant: [mulback] is monotone only when its
    denominator is not empty, which the composition maintains. *)

Definition mono_nb_on (I : IDom -> Prop) (p : IDom -> IDom) : Prop :=
  forall d d', I d -> ~ isbotI d -> (forall u, ile (d u) (d' u)) -> ~ isbotI (p d) ->
               forall u, ile (p d u) (p d' u).

Lemma mono_nb_on_id (I : IDom -> Prop) : mono_nb_on I (fun d => d).
Proof. intros d d' _ _ H _ u. apply H. Qed.

Lemma mono_nb_on_seqset (w : V) (e : IDom -> Itv) (k : IDom -> IDom)
      (I J : IDom -> Prop) :
  (forall d d', I d -> ~ isbotI d -> (forall u, ile (d u) (d' u)) -> ile (e d) (e d')) ->
  (forall d, I d -> ~ isbotI d -> ~ isbotI (upd d w (imeet (d w) (e d))) ->
             J (upd d w (imeet (d w) (e d)))) ->
  mono_nb_on J k -> mono_nb_on I (seqset w e k).
Proof.
  intros He HJ Hk d d' HI Hd H Hnb u.
  assert (Hmm : ile (imeet (d w) (e d)) (imeet (d' w) (e d')))
    by (apply imeet_mono; [apply H | apply He; assumption]).
  assert (Hm : ~ isbot (imeet (d w) (e d))).
  { intros Hb. apply Hnb. exists w. rewrite (seqset_bot w e k d Hb), upd_eq. exact Hb. }
  assert (Hm' : ~ isbot (imeet (d' w) (e d'))).
  { intros Hb. apply Hm. apply (isbot_mono _ _ (proj1 (ile_gam _ _) Hmm) Hb). }
  rewrite (seqset_nobot w e k d Hm) in Hnb.
  rewrite (seqset_nobot w e k d Hm), (seqset_nobot w e k d' Hm').
  apply Hk.
  - apply HJ; [exact HI | exact Hd | apply notbotI_upd; assumption].
  - apply notbotI_upd; assumption.
  - intros v. destruct (Veq_dec w v) as [E|E].
    + subst v. rewrite !upd_eq. exact Hmm.
    + rewrite !upd_neq by exact E. apply H.
  - exact Hnb.
Qed.

Lemma mbden_nobot (i j : Itv) :
  ~ isbot i -> ~ isbot j -> (inotin 0 i -> exists w, igam j w /\ w <> 0) ->
  ~ isbot (mbden i j).
Proof.
  intros Hi Hj H. unfold mbden.
  destruct (classic (inotin 0 i)) as [Hz|Hz].
  - rewrite cond_true by exact Hz. destruct (H Hz) as [w [Hw Hw0]].
    exact (igam_notbot _ w (igam_ineqzero j w Hw Hw0)).
  - rewrite cond_false by exact Hz. exact Hj.
Qed.

Lemma nonzero_of_mul (i j k : Itv) :
  ~ isbot i -> ~ isbot k -> ile i (imul j k) -> inotin 0 i ->
  exists w, igam k w /\ w <> 0.
Proof.
  intros Hi Hk Hle Hz.
  destruct (classic (exists w, igam k w /\ w <> 0)) as [H|H]; [exact H |].
  exfalso. apply Hz.
  assert (Ek : k = ipoint 0).
  { apply gam_only_zero; [exact Hk |]. intros w Hw.
    apply NNPP. intros Hw0. apply H. exists w. split; assumption. }
  apply zero_in_of_le_point; [exact Hi |].
  rewrite Ek, imul_zero_r in Hle. exact Hle.
Qed.

Lemma invy_mbden (x y z : V) (d : IDom) :
  ~ isbotI d -> ile (d x) (imul (d y) (d z)) -> ~ isbot (mbden (d x) (d z)).
Proof.
  intros Hd Hle. apply mbden_nobot.
  - intros Hb; apply Hd; now exists x.
  - intros Hb; apply Hd; now exists z.
  - intros Hz. apply (nonzero_of_mul (d x) (d y) (d z));
      [intros Hb; apply Hd; now exists x | intros Hb; apply Hd; now exists z
       | exact Hle | exact Hz].
Qed.

Lemma invz_mbden (x y z : V) (d : IDom) : x <> y ->
  ~ isbotI d -> ile (d x) (imul (d y) (d z)) ->
  ~ isbotI (upd d y (imeet (d y) (mulback (d x) (d z)))) ->
  ~ isbot (mbden ((upd d y (imeet (d y) (mulback (d x) (d z)))) x)
                 ((upd d y (imeet (d y) (mulback (d x) (d z)))) y)).
Proof.
  intros Hxy Hd Hle Hd2.
  assert (Hdx : ~ isbot (d x)) by (intros Hb; apply Hd; now exists x).
  rewrite upd_neq by (intros E; apply Hxy; symmetry; exact E).
  rewrite upd_eq.
  assert (Hnb2 : ~ isbot (imeet (d y) (mulback (d x) (d z))))
    by (intros Hb; apply Hd2; exists y; rewrite upd_eq; exact Hb).
  apply mbden_nobot; [exact Hdx | exact Hnb2 |].
  intros Hz.
  destruct (notbot_nonempty _ Hnb2) as [b Hb].
  destruct (Z.eq_dec b 0) as [E|E]; [| exists b; split; assumption].
  subst b.
  destruct (proj1 (igam_imeet _ _ _) Hb) as [Hy0 Hm0].
  assert (HD : ~ isbot (mbden (d x) (d z))) by (apply (invy_mbden x y z d); assumption).
  assert (Hcrude : mulback (d x) (d z) = mbcrude (d x)).
  { unfold mulback.
    destruct (classic (inotin 0 (mbden (d x) (d z)))) as [Hc|Hc].
    - exfalso. apply (mbcorner_no_zero (d x) (mbden (d x) (d z)));
        [exact Hdx | exact HD | exact Hz | exact Hc |].
      unfold mulback in Hm0.
      rewrite (cond_true (inotin 0 (mbden (d x) (d z))) _ _ Hc) in Hm0. exact Hm0.
    - rewrite (cond_false (inotin 0 (mbden (d x) (d z))) _ _ Hc).
      rewrite (cond_true (inotin 0 (d x)) _ _ Hz). reflexivity. }
  destruct (mbcrude_pm_one (d x) Hdx Hz) as [Hc1 Hc2].
  assert (Hm1 : igam (mulback (d x) (d z)) 1).
  { rewrite Hcrude. split; [eapply zle_trans; [exact Hc1 | simpl; lia] | exact Hc2]. }
  assert (Hmn1 : igam (mulback (d x) (d z)) (-1)).
  { rewrite Hcrude. split; [exact Hc1 | eapply zle_trans; [| exact Hc2]; simpl; lia]. }
  destruct (classic (exists v, igam (d y) v /\ v <> 0)) as [[v [Hv Hv0]]|Hno].
  - destruct (Z.lt_ge_cases v 0) as [Hneg|Hpos].
    + exists (-1). split; [| lia]. apply igam_imeet. split; [| exact Hmn1].
      apply (igam_convex (d y) v (-1) 0); [exact Hv | exact Hy0 | lia].
    + exists 1. split; [| lia]. apply igam_imeet. split; [| exact Hm1].
      apply (igam_convex (d y) 0 1 v); [exact Hy0 | exact Hv | lia].
  - exfalso. apply Hz.
    assert (Ey : d y = ipoint 0).
    { apply gam_only_zero; [intros Hb'; apply Hd; now exists y |].
      intros v Hv. apply NNPP. intros Hv0. apply Hno. exists v. split; assumption. }
    apply zero_in_of_le_point; [exact Hdx |].
    rewrite Ey, imul_zero_l in Hle. exact Hle.
Qed.

Lemma mul2007_mono (x y z : V) : x <> y -> x <> z -> y <> z ->
  monotone (P := IDom) (isem_mul2007 x y z).
Proof.
  intros Hxy Hxz Hyz.
  apply monotone_of_nb; [now apply mul2007_bot |].
  assert (Hm : mono_nb_on (fun _ => True) (isem_mul2007 x y z)).
  { unfold isem_mul2007.
    apply (mono_nb_on_seqset x _ _ (fun _ => True)
             (fun d => ile (d x) (imul (d y) (d z)))).
    - intros d d' _ Hd H. apply imul_mono;
        [intros Hb; apply Hd; now exists y | intros Hb; apply Hd; now exists z
         | apply H | apply H].
    - intros d _ _ _. rewrite upd_eq, !upd_neq by assumption. apply imeet_le_r.
    - apply (mono_nb_on_seqset y _ _ _ (fun d => ~ isbot (mbden (d x) (d y)))).
      + intros d d' HI Hd H. apply mulback_mono;
          [intros Hb; apply Hd; now exists x | apply (invy_mbden x y z d); assumption
           | apply H | apply H].
      + intros d HI Hd Hd2. now apply invz_mbden.
      + apply (mono_nb_on_seqset z _ _ _ (fun _ => True)).
        * intros d d' HI Hd H. apply mulback_mono;
            [intros Hb; apply Hd; now exists x | exact HI | apply H | apply H].
        * intros. exact I.
        * apply mono_nb_on_id. }
  intros d d' Hd H Hnb u. exact (Hm d d' I Hd H Hnb u).
Qed.

(** *** [CLAIM 21] The 2026 propagator is strictly stronger *)

Lemma ile_bounds (i j : Itv) :
  ile i (fst j, PInf) -> ile i (NInf, snd j) -> ile i j.
Proof.
  intros H1 H2. destruct H1 as [Hb|[Ha _]]; [now left |].
  destruct H2 as [Hb|[_ Hb2]]; [now left |].
  right. split; [exact Ha | exact Hb2].
Qed.

(** An upper bound on a best propagator: it keeps only the projections of the
    solutions of its constraint. *)
Lemma best_bound (c : constr) (p : IDom -> IDom) (d : IDom) (u : V) (k : Itv) :
  peq (P := IDom) (p d) (isem_best c d) -> ~ isbotI (p d) ->
  (forall a : Asn, (forall w, igam (d w) (a w)) -> rel c a -> igam k (a u)) ->
  ile (p d u) k.
Proof.
  intros Hpeq Hnb Hk.
  destruct (proj1 Hpeq) as [Hb|H]; [contradiction |].
  eapply ile_trans; [exact (H u) |].
  rewrite isem_best_char. apply Galois_i_adj.
  intros v [a [[Hdom Hr] Ha]]. subst v. apply Hk; assumption.
Qed.

Lemma mulback_lower_bound (i j : Itv) (v w q : Z) :
  igam i v -> igam j w -> w <> 0 -> q = dceil v w ->
  igam (fst (mulback i j), PInf) q.
Proof.
  intros Hv Hw Hw0 E. split; cbn [fst snd].
  - subst q. exact (proj1 (mulback_bounds i j v w Hv Hw Hw0)).
  - simpl. exact I.
Qed.

Lemma mulback_upper_bound (i j : Itv) (v w q : Z) :
  igam i v -> igam j w -> w <> 0 -> q = dfloor v w ->
  igam (NInf, snd (mulback i j)) q.
Proof.
  intros Hv Hw Hw0 E. split; cbn [fst snd].
  - simpl. exact I.
  - subst q. exact (proj2 (mulback_bounds i j v w Hv Hw Hw0)).
Qed.

Lemma seqset_id (v : V) (e : IDom -> Itv) (d : IDom) :
  seqset v e (fun dd => dd) d = upd d v (imeet (d v) (e d)).
Proof.
  unfold seqset.
  destruct (classic (isbot (upd d v (imeet (d v) (e d)) v))) as [H|H];
    [rewrite cond_true by exact H | rewrite cond_false by exact H]; reflexivity.
Qed.

(** The two conditional blocks of the 2026 propagator are at least as precise
    as the backward multiplication of Figure 2. *)
Lemma mul2026_y_in_mulback (x y z : V) (d : IDom) (i j : Itv) :
  x <> y -> x <> z -> y <> z -> ~ isbotI (mul2026_y x y z d) ->
  (forall v, igam (d x) v -> igam i v) ->
  (forall v, igam (d z) v -> igam j v) ->
  ile (mul2026_y x y z d y) (mulback i j).
Proof.
  intros Hxy Hxz Hyz Hnb Hix Hjz.
  assert (Hc : forall dd, peq (P := IDom) (isem_cdiv y x z dd)
                              (isem_best (mkC y x z OCdiv) dd))
    by (intros dd; apply cdiv_best; congruence).
  assert (Hf : forall dd, peq (P := IDom) (isem_fdiv y x z dd)
                              (isem_best (mkC y x z OFdiv) dd))
    by (intros dd; apply fdiv_best; congruence).
  destruct (best_props _ _ Hc) as (Hcr & _ & Hcb).
  destruct (best_props _ _ Hf) as (Hfr & _ & Hfb).
  unfold mul2026_y in Hnb |- *.
  destruct (classic (inotin 0 (d x) \/ inotin 0 (d z))) as [Hg|Hg].
  - rewrite (cond_true _ _ _ Hg) in Hnb |- *.
    assert (HCnb : ~ isbotI (isem_cdiv y x z d))
      by (intros Hb; apply Hnb; now apply Hfb).
    assert (HCd : forall u, ile (isem_cdiv y x z d u) (d u))
      by (apply red_pointwise; [apply Hcr | exact HCnb]).
    assert (HAC : forall u, ile (isem_fdiv y x z (isem_cdiv y x z d) u)
                                (isem_cdiv y x z d u))
      by (apply red_pointwise; [apply Hfr | exact Hnb]).
    apply ile_bounds.
    + eapply ile_trans; [apply HAC |].
      apply (best_bound (mkC y x z OCdiv) (isem_cdiv y x z) d y);
        [apply Hc | exact HCnb |].
      intros a Hdom Hr. unfold rel in Hr; cbn [cx cy cz cop] in Hr.
      destruct Hr as [Hz0 Hq].
      apply (mulback_lower_bound i j (a x) (a z) (a y));
        [apply Hix, Hdom | apply Hjz, Hdom | exact Hz0 | exact Hq].
    + apply (best_bound (mkC y x z OFdiv) (isem_fdiv y x z) (isem_cdiv y x z d) y);
        [apply Hf | exact Hnb |].
      intros a Hdom Hr. unfold rel in Hr; cbn [cx cy cz cop] in Hr.
      destruct Hr as [Hz0 Hq].
      apply (mulback_upper_bound i j (a x) (a z) (a y));
        [apply Hix, (proj1 (ile_gam _ _) (HCd x)), Hdom
         | apply Hjz, (proj1 (ile_gam _ _) (HCd z)), Hdom | exact Hz0 | exact Hq].
  - rewrite (cond_false _ _ _ Hg). rewrite (mulback_top i j).
    + apply itop_ge.
    + apply Hix. apply NNPP. intros H. apply Hg. now left.
    + apply Hjz. apply NNPP. intros H. apply Hg. now right.
Qed.

Lemma mul2026_z_in_mulback (x y z : V) (d : IDom) (i j : Itv) :
  x <> y -> x <> z -> y <> z -> ~ isbotI (mul2026_z x y z d) ->
  (forall v, igam (d x) v -> igam i v) ->
  (forall v, igam (d y) v -> igam j v) ->
  ile (mul2026_z x y z d z) (mulback i j).
Proof.
  intros Hxy Hxz Hyz Hnb Hix Hjy.
  assert (Hc : forall dd, peq (P := IDom) (isem_cdiv z x y dd)
                              (isem_best (mkC z x y OCdiv) dd))
    by (intros dd; apply cdiv_best; congruence).
  assert (Hf : forall dd, peq (P := IDom) (isem_fdiv z x y dd)
                              (isem_best (mkC z x y OFdiv) dd))
    by (intros dd; apply fdiv_best; congruence).
  destruct (best_props _ _ Hc) as (Hcr & _ & Hcb).
  destruct (best_props _ _ Hf) as (Hfr & _ & Hfb).
  unfold mul2026_z in Hnb |- *.
  destruct (classic (inotin 0 (d x) \/ inotin 0 (d y))) as [Hg|Hg].
  - rewrite (cond_true _ _ _ Hg) in Hnb |- *.
    assert (HCnb : ~ isbotI (isem_cdiv z x y d))
      by (intros Hb; apply Hnb; now apply Hfb).
    assert (HCd : forall u, ile (isem_cdiv z x y d u) (d u))
      by (apply red_pointwise; [apply Hcr | exact HCnb]).
    assert (HAC : forall u, ile (isem_fdiv z x y (isem_cdiv z x y d) u)
                                (isem_cdiv z x y d u))
      by (apply red_pointwise; [apply Hfr | exact Hnb]).
    apply ile_bounds.
    + eapply ile_trans; [apply HAC |].
      apply (best_bound (mkC z x y OCdiv) (isem_cdiv z x y) d z);
        [apply Hc | exact HCnb |].
      intros a Hdom Hr. unfold rel in Hr; cbn [cx cy cz cop] in Hr.
      destruct Hr as [Hz0 Hq].
      apply (mulback_lower_bound i j (a x) (a y) (a z));
        [apply Hix, Hdom | apply Hjy, Hdom | exact Hz0 | exact Hq].
    + apply (best_bound (mkC z x y OFdiv) (isem_fdiv z x y) (isem_cdiv z x y d) z);
        [apply Hf | exact Hnb |].
      intros a Hdom Hr. unfold rel in Hr; cbn [cx cy cz cop] in Hr.
      destruct Hr as [Hz0 Hq].
      apply (mulback_upper_bound i j (a x) (a y) (a z));
        [apply Hix, (proj1 (ile_gam _ _) (HCd x)), Hdom
         | apply Hjy, (proj1 (ile_gam _ _) (HCd y)), Hdom | exact Hz0 | exact Hq].
  - rewrite (cond_false _ _ _ Hg). rewrite (mulback_top i j).
    + apply itop_ge.
    + apply Hix. apply NNPP. intros H. apply Hg. now left.
    + apply Hjy. apply NNPP. intros H. apply Hg. now right.
Qed.

(** [CLAIM 21, first half] The 2026 propagator is at least as strong as the
    one of Apt and Zoeteweij. *)
Theorem mul2026_le_mul2007 (x y z : V) : x <> y -> x <> z -> y <> z ->
  forall d, ple (p := IDom) (isem_mul2026 x y z d) (isem_mul2007 x y z d).
Proof.
  intros Hxy Hxz Hyz d. unfold isem_mul2026, isem_mul2007.
  destruct (classic (isbot (imeet (d x) (imul (d y) (d z))))) as [HM|HM].
  - rewrite (seqset_bot x (fun dd => imul (dd y) (dd z)) _ d HM).
    rewrite (seqset_bot x (fun dd => imul (dd y) (dd z)) _ d HM).
    apply ple_refl.
  - rewrite (seqset_nobot x (fun dd => imul (dd y) (dd z)) _ d HM).
    rewrite (seqset_nobot x (fun dd => imul (dd y) (dd z)) _ d HM).
    set (D1 := upd d x (imeet (d x) (imul (d y) (d z)))).
    destruct (classic (isbotI (mul2026_z x y z (mul2026_y x y z D1)))) as [HR|HR];
      [now left |].
    assert (HAnb : ~ isbotI (mul2026_y x y z D1))
      by (intros Hb; apply HR; apply mul2026_z_bot; assumption).
    assert (HRA : forall u, ile (mul2026_z x y z (mul2026_y x y z D1) u)
                                (mul2026_y x y z D1 u))
      by (apply red_pointwise; [apply mul2026_z_red; assumption | exact HR]).
    assert (HAD : forall u, ile (mul2026_y x y z D1 u) (D1 u))
      by (apply red_pointwise; [apply mul2026_y_red; assumption | exact HAnb]).
    assert (HRD : forall u, ile (mul2026_z x y z (mul2026_y x y z D1) u) (D1 u))
      by (intros u; eapply ile_trans; [apply HRA | apply HAD]).
    assert (HAy : ile (mul2026_y x y z D1 y) (mulback (D1 x) (D1 z)))
      by (apply (mul2026_y_in_mulback x y z D1); auto).
    assert (HAyN : ile (mul2026_y x y z D1 y) (imeet (D1 y) (mulback (D1 x) (D1 z))))
      by (apply imeet_glb; [apply HAD | exact HAy]).
    right. intros u.
    destruct (classic (isbot (imeet (D1 y) (mulback (D1 x) (D1 z))))) as [HN|HN].
    + rewrite (seqset_bot y (fun dd => mulback (dd x) (dd z)) _ D1 HN).
      destruct (Veq_dec y u) as [E|E].
      * subst u. rewrite upd_eq. eapply ile_trans; [apply HRA | exact HAyN].
      * rewrite upd_neq by exact E. apply HRD.
    + rewrite (seqset_nobot y (fun dd => mulback (dd x) (dd z)) _ D1 HN).
      rewrite (seqset_id z (fun dd => mulback (dd x) (dd y))).
      set (D2 := upd D1 y (imeet (D1 y) (mulback (D1 x) (D1 z)))).
      assert (E2x : D2 x = D1 x) by (unfold D2; apply upd_neq; congruence).
      assert (E2y : D2 y = imeet (D1 y) (mulback (D1 x) (D1 z)))
        by (unfold D2; apply upd_eq).
      assert (E2z : D2 z = D1 z) by (unfold D2; apply upd_neq; congruence).
      destruct (Veq_dec z u) as [E|E].
      * subst u. rewrite upd_eq. apply imeet_glb.
        -- rewrite E2z. apply HRD.
        -- apply (mul2026_z_in_mulback x y z (mul2026_y x y z D1)); auto.
           ++ intros v Hv. rewrite E2x. exact (proj1 (ile_gam _ _) (HAD x) v Hv).
           ++ intros v Hv. rewrite E2y. exact (proj1 (ile_gam _ _) HAyN v Hv).
      * rewrite upd_neq by exact E.
        destruct (Veq_dec y u) as [E2|E2].
        -- subst u. rewrite E2y. eapply ile_trans; [apply HRA | exact HAyN].
        -- unfold D2. rewrite upd_neq by exact E2. apply HRD.
Qed.

(** A witness of the strictness: [d(x) = [3,3]], [d(y) = [2,3]], [d(z) = [1,2]].
    The 2026 propagator deduces [y = 3] (only [3 = 3/1] is an exact quotient),
    whereas [mulback] only gives [y in [2,3]]. *)
Definition mulwit (x y z : V) : IDom :=
  upd (upd (upd (fun _ : V => itop) x (Fin 3, Fin 3)) y (Fin 2, Fin 3)) z (Fin 1, Fin 2).

Lemma notbot_fin (a b : Z) : a <= b -> ~ isbot (Fin a, Fin b).
Proof.
  intros H [Hc|[Hc|Hc]]; [apply Hc; simpl; lia | discriminate | discriminate].
Qed.

Lemma inotin_fin (a b v : Z) : (v < a \/ b < v) -> inotin v (Fin a, Fin b).
Proof. intros H [H1 H2]. simpl in H1, H2. lia. Qed.

Lemma mulwit_x (x y z : V) : x <> y -> x <> z -> mulwit x y z x = (Fin 3, Fin 3).
Proof.
  intros Hxy Hxz. unfold mulwit.
  rewrite upd_neq by congruence. rewrite upd_neq by congruence. apply upd_eq.
Qed.

Lemma mulwit_y (x y z : V) : y <> z -> mulwit x y z y = (Fin 2, Fin 3).
Proof. intros Hyz. unfold mulwit. rewrite upd_neq by congruence. apply upd_eq. Qed.

Lemma mulwit_z (x y z : V) : mulwit x y z z = (Fin 1, Fin 2).
Proof. unfold mulwit. apply upd_eq. Qed.

Lemma mulwit_nobot (x y z : V) : ~ isbotI (mulwit x y z).
Proof.
  intros [u Hu]. unfold mulwit in Hu.
  assert (H12 : (1 <= 2)%Z) by lia.
  assert (H23 : (2 <= 3)%Z) by lia.
  assert (H33 : (3 <= 3)%Z) by lia.
  destruct (Veq_dec z u) as [E|E].
  - subst u. rewrite upd_eq in Hu. exact (notbot_fin 1 2 H12 Hu).
  - rewrite upd_neq in Hu by exact E. destruct (Veq_dec y u) as [E2|E2].
    + subst u. rewrite upd_eq in Hu. exact (notbot_fin 2 3 H23 Hu).
    + rewrite upd_neq in Hu by exact E2. destruct (Veq_dec x u) as [E3|E3].
      * subst u. rewrite upd_eq in Hu. exact (notbot_fin 3 3 H33 Hu).
      * rewrite upd_neq in Hu by exact E3.
        exact (igam_notbot itop 0 (igam_itop 0) Hu).
Qed.

Lemma mulback_33_12 : mulback (Fin 3, Fin 3) (Fin 1, Fin 2) = (Fin 2, Fin 3).
Proof.
  assert (H1 : inotin 0 (Fin 3, Fin 3)) by (apply inotin_fin; lia).
  assert (Hd : mbden (Fin 3, Fin 3) (Fin 1, Fin 2) = (Fin 1, Fin 2)).
  { unfold mbden. rewrite cond_true by exact H1. unfold ineqzero; cbn [fst snd].
    rewrite cond_false by discriminate. rewrite cond_false by discriminate.
    reflexivity. }
  unfold mulback. rewrite Hd. rewrite cond_true by (apply inotin_fin; lia).
  vm_compute. reflexivity.
Qed.

Lemma mulback_33_23 : mulback (Fin 3, Fin 3) (Fin 2, Fin 3) = (Fin 1, Fin 1).
Proof.
  assert (H1 : inotin 0 (Fin 3, Fin 3)) by (apply inotin_fin; lia).
  assert (Hd : mbden (Fin 3, Fin 3) (Fin 2, Fin 3) = (Fin 2, Fin 3)).
  { unfold mbden. rewrite cond_true by exact H1. unfold ineqzero; cbn [fst snd].
    rewrite cond_false by discriminate. rewrite cond_false by discriminate.
    reflexivity. }
  unfold mulback. rewrite Hd. rewrite cond_true by (apply inotin_fin; lia).
  vm_compute. reflexivity.
Qed.

Lemma mul2007_mulwit (x y z : V) : x <> y -> x <> z -> y <> z ->
  isem_mul2007 x y z (mulwit x y z)
  = upd (upd (mulwit x y z) y (Fin 2, Fin 3)) z (Fin 1, Fin 1).
Proof.
  intros Hxy Hxz Hyz.
  assert (Ex : mulwit x y z x = (Fin 3, Fin 3)) by (apply mulwit_x; assumption).
  assert (Ey : mulwit x y z y = (Fin 2, Fin 3)) by (apply mulwit_y; assumption).
  assert (Ez : mulwit x y z z = (Fin 1, Fin 2)) by apply mulwit_z.
  assert (EM : imeet (mulwit x y z x) (imul (mulwit x y z y) (mulwit x y z z))
               = mulwit x y z x)
    by (rewrite Ex, Ey, Ez; vm_compute; reflexivity).
  assert (HM : ~ isbot (imeet (mulwit x y z x) (imul (mulwit x y z y) (mulwit x y z z))))
    by (rewrite EM, Ex; apply notbot_fin; lia).
  unfold isem_mul2007.
  rewrite (seqset_nobot x (fun dd => imul (dd y) (dd z)) _ (mulwit x y z) HM).
  cbv beta. rewrite EM, upd_same.
  assert (EN : imeet (mulwit x y z y) (mulback (mulwit x y z x) (mulwit x y z z))
               = (Fin 2, Fin 3))
    by (rewrite Ex, Ey, Ez, mulback_33_12; vm_compute; reflexivity).
  assert (HN : ~ isbot (imeet (mulwit x y z y)
                              (mulback (mulwit x y z x) (mulwit x y z z))))
    by (rewrite EN; apply notbot_fin; lia).
  rewrite (seqset_nobot y (fun dd => mulback (dd x) (dd z)) _ (mulwit x y z) HN).
  cbv beta. rewrite EN.
  rewrite (seqset_id z (fun dd => mulback (dd x) (dd y))). cbv beta.
  assert (E2x : upd (mulwit x y z) y (Fin 2, Fin 3) x = (Fin 3, Fin 3))
    by (rewrite upd_neq by congruence; exact Ex).
  assert (E2y : upd (mulwit x y z) y (Fin 2, Fin 3) y = (Fin 2, Fin 3)) by apply upd_eq.
  assert (E2z : upd (mulwit x y z) y (Fin 2, Fin 3) z = (Fin 1, Fin 2))
    by (rewrite upd_neq by congruence; exact Ez).
  rewrite E2x, E2y, E2z, mulback_33_23.
  assert (EP : imeet (Fin 1, Fin 2) (Fin 1, Fin 1) = (Fin 1, Fin 1))
    by (vm_compute; reflexivity).
  rewrite EP. reflexivity.
Qed.

Lemma mul2007_mulwit_y (x y z : V) : x <> y -> x <> z -> y <> z ->
  isem_mul2007 x y z (mulwit x y z) y = (Fin 2, Fin 3).
Proof.
  intros Hxy Hxz Hyz. rewrite mul2007_mulwit by assumption.
  rewrite upd_neq by congruence. apply upd_eq.
Qed.

Lemma mul2007_mulwit_nobot (x y z : V) : x <> y -> x <> z -> y <> z ->
  ~ isbotI (isem_mul2007 x y z (mulwit x y z)).
Proof.
  intros Hxy Hxz Hyz. rewrite mul2007_mulwit by assumption.
  apply notbotI_upd; [apply notbotI_upd; [apply mulwit_nobot | apply notbot_fin; lia]
                     | apply notbot_fin; lia].
Qed.

Lemma mul2026_mulwit_y (x y z : V) : x <> y -> x <> z -> y <> z ->
  isbotI (isem_mul2026 x y z (mulwit x y z))
  \/ ile (isem_mul2026 x y z (mulwit x y z) y) (ipoint 3).
Proof.
  intros Hxy Hxz Hyz.
  destruct (classic (isbotI (isem_mul2026 x y z (mulwit x y z)))) as [Hb|Hb];
    [now left | right].
  assert (Ex : mulwit x y z x = (Fin 3, Fin 3)) by (apply mulwit_x; assumption).
  assert (Ey : mulwit x y z y = (Fin 2, Fin 3)) by (apply mulwit_y; assumption).
  assert (Ez : mulwit x y z z = (Fin 1, Fin 2)) by apply mulwit_z.
  assert (EM : imeet (mulwit x y z x) (imul (mulwit x y z y) (mulwit x y z z))
               = mulwit x y z x)
    by (rewrite Ex, Ey, Ez; vm_compute; reflexivity).
  assert (HM : ~ isbot (imeet (mulwit x y z x) (imul (mulwit x y z y) (mulwit x y z z))))
    by (rewrite EM, Ex; apply notbot_fin; lia).
  unfold isem_mul2026 in Hb |- *.
  rewrite (seqset_nobot x (fun dd => imul (dd y) (dd z)) _ (mulwit x y z) HM) in Hb |- *.
  cbv beta in Hb |- *. rewrite EM, upd_same in Hb |- *.
  assert (HAnb : ~ isbotI (mul2026_y x y z (mulwit x y z)))
    by (intros Hc; apply Hb; apply mul2026_z_bot; assumption).
  assert (HRA : forall u, ile (mul2026_z x y z (mul2026_y x y z (mulwit x y z)) u)
                              (mul2026_y x y z (mulwit x y z) u))
    by (apply red_pointwise; [apply mul2026_z_red; assumption | exact Hb]).
  eapply ile_trans; [apply HRA |].
  assert (Hc : forall dd, peq (P := IDom) (isem_cdiv y x z dd)
                              (isem_best (mkC y x z OCdiv) dd))
    by (intros dd; apply cdiv_best; congruence).
  assert (Hf : forall dd, peq (P := IDom) (isem_fdiv y x z dd)
                              (isem_best (mkC y x z OFdiv) dd))
    by (intros dd; apply fdiv_best; congruence).
  destruct (best_props _ _ Hc) as (Hcr & _ & Hcb).
  destruct (best_props _ _ Hf) as (Hfr & _ & Hfb).
  unfold mul2026_y in HAnb |- *.
  assert (Hg : inotin 0 (mulwit x y z x) \/ inotin 0 (mulwit x y z z))
    by (left; rewrite Ex; apply inotin_fin; lia).
  rewrite (cond_true _ _ _ Hg) in HAnb |- *.
  assert (HCnb : ~ isbotI (isem_cdiv y x z (mulwit x y z)))
    by (intros Hcc; apply HAnb; now apply Hfb).
  assert (HCd : forall u, ile (isem_cdiv y x z (mulwit x y z) u) (mulwit x y z u))
    by (apply red_pointwise; [apply Hcr | exact HCnb]).
  apply (best_bound (mkC y x z OFdiv) (isem_fdiv y x z)
                    (isem_cdiv y x z (mulwit x y z)) y);
    [apply Hf | exact HAnb |].
  intros a Hdom Hr. unfold rel in Hr; cbn [cx cy cz cop] in Hr.
  destruct Hr as [Hz0 Hq].
  assert (Hax : igam (mulwit x y z x) (a x))
    by (exact (proj1 (ile_gam _ _) (HCd x) _ (Hdom x))).
  assert (Hay : igam (mulwit x y z y) (a y))
    by (exact (proj1 (ile_gam _ _) (HCd y) _ (Hdom y))).
  assert (Haz : igam (mulwit x y z z) (a z))
    by (exact (proj1 (ile_gam _ _) (HCd z) _ (Hdom z))).
  rewrite Ex in Hax. rewrite Ey in Hay. rewrite Ez in Haz.
  destruct Hax as [Hx1 Hx2]. destruct Hay as [Hy1 Hy2]. destruct Haz as [Hz1 Hz2].
  simpl in Hx1, Hx2, Hy1, Hy2, Hz1, Hz2.
  apply (proj2 (igam_ipoint (a y) 3)).
  unfold dfloor in Hq.
  assert (Eax : a x = 3) by lia.
  assert (Eaz : a z = 1 \/ a z = 2) by lia.
  rewrite Eax in Hq.
  destruct Eaz as [E|E]; rewrite E in Hq; vm_compute in Hq; lia.
Qed.

(** [CLAIM 21] The 2026 propagator is strictly stronger than the propagator of
    Apt and Zoeteweij. *)
Theorem mul2026_strictly_stronger (x y z : V) : x <> y -> x <> z -> y <> z ->
  (forall d, ple (p := IDom) (isem_mul2026 x y z d) (isem_mul2007 x y z d))
  /\ ~ (forall d, ple (p := IDom) (isem_mul2007 x y z d) (isem_mul2026 x y z d)).
Proof.
  intros Hxy Hxz Hyz. split; [now apply mul2026_le_mul2007 |].
  intros Hle. specialize (Hle (mulwit x y z)).
  destruct Hle as [Hb|Hpt].
  - exact (mul2007_mulwit_nobot x y z Hxy Hxz Hyz Hb).
  - destruct (mul2026_mulwit_y x y z Hxy Hxz Hyz) as [Hbot|Hb3].
    + destruct Hbot as [u Hu].
      apply (mul2007_mulwit_nobot x y z Hxy Hxz Hyz). exists u.
      exact (isbot_mono _ _ (proj1 (ile_gam _ _) (Hpt u)) Hu).
    + specialize (Hpt y). rewrite (mul2007_mulwit_y x y z Hxy Hxz Hyz) in Hpt.
      assert (H2 : igam (isem_mul2026 x y z (mulwit x y z) y) 2)
        by (apply (proj1 (ile_gam _ _) Hpt); split; simpl; lia).
      assert (H3 : igam (ipoint 3) 2) by (exact (proj1 (ile_gam _ _) Hb3 2 H2)).
      apply (proj1 (igam_ipoint 2 3)) in H3. lia.
Qed.

(** [CLAIM 20] The propagator of Figure 2 for [x = y.z] is sound, best on
    assignments, reductive and monotone. *)
Theorem mul2007_best_on_asn (x y z : V) : x <> y -> x <> z -> y <> z ->
  sound GalI (xsem (mkC x y z OMul)) (isem_mul2007 x y z)
  /\ best_on_asn (mkC x y z OMul) (isem_mul2007 x y z)
  /\ reductive (P := IDom) (isem_mul2007 x y z)
  /\ monotone (P := IDom) (isem_mul2007 x y z).
Proof.
  intros Hxy Hxz Hyz.
  split; [now apply mul2007_sound | split; [now apply mul2007_on_asn |
    split; [apply mul2007_red | now apply mul2007_mono]]].
Qed.

(** [CLAIM 19] The propagator of Figure 1-III for [x = y.z] is sound, best on
    assignments, reductive and monotone. *)
Theorem mul2026_best_on_asn (x y z : V) : x <> y -> x <> z -> y <> z ->
  sound GalI (xsem (mkC x y z OMul)) (isem_mul2026 x y z)
  /\ best_on_asn (mkC x y z OMul) (isem_mul2026 x y z)
  /\ reductive (P := IDom) (isem_mul2026 x y z)
  /\ monotone (P := IDom) (isem_mul2026 x y z).
Proof.
  intros Hxy Hxz Hyz.
  split; [now apply mul2026_sound | split; [now apply mul2026_on_asn |
    split; [now apply mul2026_red | now apply mul2026_mono]]].
Qed.

End Domains.
