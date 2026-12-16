import Mathlib.Algebra.Order.CompleteField
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Card
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Alignments of the HOL-Light types and functions

This file aligns the types and functions of the HOL-Light base library (`hol.ml`) with types and
functions of Lean and Mathlib.

It the order of the HOL-Light definitions:

- logic: connectives, the choice operator `Classical.epsilon`, the conditional,
  and the generic alignments of types defined as subtypes or quotients,
  followed by the unit and product types.
- meta: tactics used to prove alignments, and the attribute `hol_readable` that states the
  translated theorems on the aligned types and functions;
- natural numbers: the infinite type `ind`, `ℕ` and its arithmetic, parity, well-founded
  relations, the encodings of pairs and sums of natural numbers, and the recursive types
  (`recspace`) used to define characters, sums, options and lists;
- real numbers: the HOL-Light construction (Eudoxus numbers) aligned with `ℝ` (Cauchy sequences)
  along with its basic arithmetic operations.
- integers, sets (including finite sets and real-valued sets), and vectors over finite index types.
-/

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.missingEnd false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.nameCheck false

namespace HOLLight_to_Real.alignment

noncomputable def el {α : Type*} [h : Nonempty α] : α := Nonempty.some h

instance {A B : Type*} [h : Nonempty B] : Nonempty (A -> B) :=
 Nonempty.intro (fun _ => Nonempty.some h)

/-
Currified versions of some connectives
-/

def imp (p q : Prop) : Prop := p -> q

/-
Proof of some HOL Light rules
-/

theorem MK_COMB {α β : Type*} {s t : α -> β } {u v : α } (h1 : s = t) (h2 : u = v) : s u = t v := by
    rw [h1, h2]

theorem EQ_MP {p q : Prop} (e : p = q) (h : p) : q := by
 subst e ; exact h

/-
Proof of some natural deduction rules
-/

theorem or_intro1 {p : Prop} (h : p) (q : Prop) : p ∨ q := Or.inl h

theorem or_intro2 {q : Prop} (h : q) (p : Prop) : p ∨ q := Or.inr h

theorem or_elim {p q : Prop} (h : p ∨ q) {r : Prop} (h1 : p -> r) (h2: q -> r) : r := Or.elim h h1 h2

theorem ex_elim {a : Type*} {p : a -> Prop} (h1 : exists x, p x)
    {r : Prop} (h2 : forall x : a, (p x) -> r) : r := Exists.elim h1 h2

theorem is_True P : (P = True) = P := by
    apply Eq.propIntro
    · intro h
      rewrite [h]
      exact trivial
    · exact fun h => Eq.propIntro (fun a => trivial) (fun a_1 => h)

/--
From hypothesis h : P, rewrite P to True
-/
macro "is_True" h:ident : tactic =>
  `(tactic |
    let h' := $h <;>
    rw [← is_True (type_of% h')] at h' <;>
    rw [h'] at * <;>
    try clear $h
  )

theorem is_False P : (P = False) = ¬ P := by
    apply Eq.propIntro
    ·   intro h
        rewrite [h]
        exact (fun a => a)
    ·   exact fun h => Eq.propIntro h (fun a_1 => False.elim a_1)

macro "is_False" h:ident : tactic =>
  `(tactic |
    have h' := $h <;>
    rw [← is_True (type_of% h')] at h' <;>
    rw [h'] at * <;>
    try clear $h
  )

/-!
# Alignment of connectives
-/

theorem True_def : Eq True (Eq (fun p : Prop => p) (fun p : Prop => p)) :=
by simp

theorem and_def : Eq And (fun p : Prop => fun q : Prop => Eq (fun f : Prop -> Prop -> Prop => f p q)
(fun f : Prop -> Prop -> Prop => f True True)) := by
    funext P Q;
    apply Eq.propIntro
    ·   intro h
        funext a
        have h1 : P = True := by exact Eq.propIntro (fun a ↦ trivial) (fun True ↦ h.left)
        have h2 : Q = True := by exact Eq.propIntro (fun a ↦ trivial) (fun True ↦ h.right)
        rewrite [h1,h2]
        rfl
    ·   intro h
        have h_t := congrArg (fun f => f And) h
        simp only [and_self, eq_iff_iff, iff_true] at h_t
        exact h_t

theorem imp_def : Eq imp (fun p : Prop => fun q : Prop => Eq (And p q) p) := by
    unfold imp
    funext P Q
    apply Eq.propIntro
    ·   intro h
        simp only [eq_iff_iff, and_iff_left_iff_imp]
        exact h
    ·   intro h
        rw [← h]
        exact fun a ↦ a.right

def FORALL {α : Type*} [Nonempty α] (P : α -> Prop) := ∀ x : α, P x

theorem FORALL_def : ∀ {α : Type*} [Nonempty α], (@FORALL α _) =
(fun P : α -> Prop => Eq P (fun _ : α => True)) := by
    intros α _
    funext P
    apply Eq.propIntro
    ·   intro h
        unfold FORALL at h
        funext x
        specialize h x
        is_True h
    ·   intro h
        unfold FORALL
        intro x
        have hx := congrArg (fun f => f x) h ; simp only [eq_iff_iff, iff_true] at hx
        exact hx

def EXISTS {α : Type*} [Nonempty α] (P : α -> Prop) := ∃ x : α, P x
theorem EXISTS_exists : ∀ {α : Type*} [Nonempty α], (@EXISTS α _) = (@Exists α) := rfl

theorem exists_def : ∀ {α : Type*} [Nonempty α], (@Exists α) =
(fun P : α -> Prop => ∀ q : Prop, (∀ x : α, (P x) -> q) -> q) := by
    intros α N
    funext P
    apply Eq.propIntro
    ·   intros h Q h1
        obtain ⟨x, px⟩ := h
        have h1x := h1 x
        exact h1x px
    ·   intros h
        apply h
        intros x px
        exact ⟨x, px⟩

def exists_intro {α : Type*} (P : α -> Prop) (w : α) (h : P w):= @Exists.intro _ P w h

def or_inl {a : Prop} (h : a) (b : Prop) : a ∨ b := Or.inl h
def or_inr {b : Prop} (a : Prop) (h : b) : a ∨ b := Or.inr h

theorem or_def : Eq Or (fun p : Prop => fun q : Prop => ∀ r : Prop, (p -> r) -> (q -> r) -> r) := by
    funext P
    funext Q
    apply Eq.propIntro
    ·   intros h h1 h2 h3
        exact Or.elim h h2 h3
    ·   intros h
        apply h
        · exact Or.inl
        · exact Or.inr

theorem false_def : Eq False (∀ p : Prop, p) := by
    apply Eq.propIntro
    ·   intro h
        contradiction
    ·   intro h
        apply h

theorem not_def : Eq Not (fun p : Prop => p -> False) := by
    funext P ; apply Eq.propIntro <;> (intro h ; exact h)

def EXISTSUNIQUE {α : Type*} [Nonempty α] (P : α -> Prop) := ExistsUnique P

theorem EXISTSUNIQUE_def : ∀ {α : Type*} [Nonempty α], Eq (@EXISTSUNIQUE α _) (fun P : α -> Prop => And (Exists P) (∀ x : α, ∀ y : α, (And (P x) (P y)) -> Eq x y)) := by
    intros α _
    funext P
    apply Eq.propIntro
    ·   intro h
        unfold EXISTSUNIQUE at h
        obtain ⟨x,hx⟩ := h
        apply And.intro
        ·   exact ⟨x, hx.left⟩
        ·   rintro a b ⟨ha, hb⟩
            have ⟨h1,h2⟩ := hx
            exact Eq.trans (h2 a ha) (h2 b hb).symm
    ·   rintro ⟨hl, hr⟩
        unfold EXISTSUNIQUE
        obtain ⟨x,hx⟩ := hl
        apply Exists.intro x
        apply And.intro
        ·   exact hx
        ·   intro y hy
            exact (hr x y ⟨hx,hy⟩).symm

/-!
# epsilon operator alignment
-/

theorem align_epsilon (α : Type*) [Nonempty α] (P : α -> Prop) (a : α) :
P a -> (forall x, P a -> P x -> a = x) -> a = Classical.epsilon P := by
    intros h1 h2
    apply h2
    ·   exact h1
    ·   apply Classical.epsilon_spec_aux
        exact Exists.intro a h1

theorem partial_align_1 {U A B : Type*} [Nonempty B] {uv0 : U} {x : A} (Q : A -> Prop) (f : U -> A -> B) (P : (U -> A -> B) -> Prop) :
P f -> (∀ x', Q x' -> f uv0 x' = Classical.epsilon P uv0 x') ->
(forall f' uv x', P f ->  P f' -> (forall x'', Q x'' -> f uv x'' = f' uv x'') ->
f uv x' = f' uv x') -> f uv0 x = Classical.epsilon P uv0 x := by
    intros Hf HQ Hunique
    apply Hunique <;> try assumption
    apply Classical.epsilon_spec ; exact ⟨f, Hf⟩

theorem partial_align_2 {U A B C : Type*} [Nonempty C] {uv0 : U} {x : B} {y : A}
(Q : A -> Prop) (f : U -> B -> A -> C) (P : (U -> B -> A -> C) -> Prop) :
P f -> (forall x' y', Q y' -> f uv0 x' y' = Classical.epsilon P uv0 x' y') ->
(forall f' uv x' y', P f ->  P f' ->
(forall x'' y'', Q y'' -> f uv x'' y'' = f' uv x'' y'') ->
f uv x' y' = f' uv x' y') -> f uv0 x y = Classical.epsilon P uv0 x y := by
    intros Hf HQ Hunique
    apply Hunique <;> try assumption
    apply Classical.epsilon_spec ; exact ⟨f, Hf⟩

theorem partial_align_3 {U A B C D : Type*} [Nonempty C] [Nonempty D] {uv0 : U} {x : B} {y : C} {z : A}
(Q : A -> Prop) (f : U -> B -> C -> A -> D) (P : (U -> B -> C -> A -> D) -> Prop) :
P f -> (forall x' y' z', Q z' -> f uv0 x' y' z' = Classical.epsilon P uv0 x' y' z') ->
(forall f' uv x' y' z', P f ->  P f' ->
(forall x'' y'' z'', Q z'' -> f uv x'' y'' z'' = f' uv x'' y'' z'') ->
f uv x' y' z' = f' uv x' y' z') -> f uv0 x y z = Classical.epsilon P uv0 x y z := by
    intros Hf HQ Hunique
    apply Hunique <;> try assumption
    apply Classical.epsilon_spec ; exact ⟨f, Hf⟩

/-!
# COND aligning
-/

open Classical in @[simp]
noncomputable def COND {α : Type*} [Nonempty α] (P : Prop) (x y : α) := if P then x else y

open Classical in @[simp]
theorem COND_def {α : Type*} [Nonempty α] : (@COND α _) =
(fun P : Prop => fun x : α => fun y : α => epsilon (fun z : α => And ((P = True) -> z = x) ((P = False) -> z = y) )) := by
    funext P x y
    unfold COND
    apply align_epsilon
    ·   simp_all only [↓reduceIte, implies_true, and_self]
    ·   intro x_2 a a_1
        simp_all only [↓reduceIte, implies_true, and_self]
        obtain ⟨left, right⟩ := a_1
        split <;>
        next h => simp_all only [forall_const]

@[simp]
theorem COND_True {α : Type*} [Nonempty α] (x y : α) : COND True x y = x := by
  unfold COND ; simp

@[simp]
theorem COND_False {α : Type*} [Nonempty α] (x y : α) : COND False x y = y := by
  unfold COND ; simp

/-!
# Subtype alignment
-/

section Subtype

variable {α : Type*} {P : α → Prop} {a : α} (h : P a)

/--
In HOL Light one can define a type `β` from a type `α`, a proposition `P : α → β` and
a proof `h : P a` for some `a : α` (i.e, it is not empty).
This construction generates in HOL Light the functions `mk : α → β` and `dest : β → α` stating that

· `mk(dest b) = b` for all `b : β`.
  Hence `mk` is surjective and `dest` injective

· `P a = (dest (mk a) = a)` for all `a : α`.
  The image of `dest` is the subset generated by `P` on `α`.

In Lean we have the Subtype construction `{x:α // P x}` but it does not need a proof
of non-emptiness, so we extend it to need one, defining `SUBTYPE` which at every
declaration will have its own instance of non-emptiness.
-/
def SUBTYPE (_ : P a) := Subtype P

instance : Nonempty (SUBTYPE h) := ⟨⟨a,h⟩⟩

def dest : SUBTYPE h -> α := fun x => x.val

open Classical in noncomputable def mk : α -> SUBTYPE h :=
fun x => dite (P x) (fun y => Subtype.mk x y) (fun _ => Subtype.mk a h)

theorem dest_mk x : P x = (dest h (mk _ x) = x) := by
  apply Eq.propIntro
  · intro H
    unfold mk dite
    cases (Classical.propDecidable (P x))
    · contradiction
    · rfl
  · unfold dest
    obtain  ⟨val, prp⟩ := mk h x
    simp only
    intro h_eq
    rw [← h_eq]
    exact prp

theorem dest_mk_aux x : P x → (dest h (mk _ x) = x) := (Iff.of_eq (dest_mk h x)).1

theorem mk_dest x : mk h (dest _ x) = x := by
    unfold mk dite
    obtain ⟨val,prp⟩ := x
    cases (Classical.propDecidable (P _))
    ·   simp only
        rename _ => h_f
        exact False.elim (h_f prp)
    ·   rfl

theorem dest_inj x y : dest h x = dest _ y → x = y := by
    intro h_dest ; obtain ⟨x,hx⟩ := x; obtain ⟨y,hy⟩ := y ;
    subst h_dest ; rfl

theorem mk_inj x y : P x → P y → mk h x = mk _ y → x = y := by
  intros hPx hPy ; unfold mk
  cases (em (P x)) <;> cases (em (P y)) <;> intro h_em  <;> lia

end Subtype

/-!
# Quotient Alignment
-/

section Quotient

variable {α : Type*} (R : α → α → Prop)

def is_eq_class (A : α → Prop) := ∃ a : α, A = R a
def class_of (a : α) := R a

theorem is_eq_class_of (a : α) : is_eq_class R (class_of R a) := ⟨a, by rfl⟩

variable [h : Nonempty α]

theorem non_empty : is_eq_class R (class_of R h.some) := ⟨h.some, by rfl⟩

/--
the QUOTIENT type is represented as the subtype of sets of elements in α that
are equivalence classes under the equivalence relation R.

`{q : α → Prop | ∃ a : α, q = R a}`
-/
def QUOTIENT := SUBTYPE (non_empty R)
instance : Nonempty (QUOTIENT R) := instNonemptySUBTYPE (non_empty R)

noncomputable def mk_quotient : (α → Prop) → QUOTIENT R := mk (non_empty R)
def dest_quotient : QUOTIENT R -> (α → Prop) := dest (non_empty R)

theorem mk_dest_quotient : ∀ q : QUOTIENT R, mk_quotient R (dest_quotient R q) = q :=
mk_dest (non_empty R)

theorem dest_mk_quotient : ∀ A : α → Prop,
  is_eq_class R A = (dest_quotient R (mk_quotient R A) = A) :=
  dest_mk (non_empty R)

noncomputable def elt_of : QUOTIENT R → α := fun q => Classical.epsilon (dest_quotient R q)

variable {Rrefl : ∀ a, R a a}
         {Rsymm : ∀ a b, R a b = R b a}
         {Rtrans : ∀ a b c, R a b → R b c → R a c}

include Rrefl

theorem eq_elt_of a : R a (Classical.epsilon (R a)) := by
  apply Classical.epsilon_spec
  exact ⟨a, Rrefl a⟩

theorem dest_quotient_elt_of q : dest_quotient R q (elt_of R q) := by
  unfold elt_of dest_quotient dest ; obtain ⟨a, ⟨b, A⟩⟩ := q ; simp only
  subst A ; apply Classical.epsilon_spec ; exact ⟨b, Rrefl b⟩

include Rsymm Rtrans

theorem dest_quotient_elim q a : dest_quotient R q a → R (elt_of R q) a := by
  unfold elt_of dest_quotient dest ; obtain ⟨b, ⟨c, A⟩⟩ := q ; simp only
  subst A ; intro h1 ; apply Rtrans _ c
  · rw[Rsymm]
    apply eq_elt_of
    exact Rrefl
  · exact h1

theorem eq_class_intro_elt (q1 q2 : QUOTIENT R) : R (elt_of R q1) (elt_of R q2) → q1 = q2 := by
  intros h
  obtain ⟨q1, ⟨a, hq1⟩⟩ := q1 ; obtain ⟨q2, ⟨b, hq2⟩⟩ := q2
  congr
  subst q1 q2
  funext c
  apply Eq.propIntro <;> intro h_p <;> unfold elt_of dest_quotient dest at h <;> simp only at h
  · apply Rtrans b (Classical.epsilon (R b)) _
    · apply eq_elt_of ; apply Rrefl
    apply Rtrans _ a c ;
    · apply Rtrans _ (Classical.epsilon (R a)) a ;
      · rw[Rsymm]; exact h
      · rw[Rsymm] ; apply eq_elt_of ; exact Rrefl ;
    exact h_p
  · apply Rtrans a (Classical.epsilon (R a)) _
    · apply eq_elt_of ; apply Rrefl
    apply Rtrans _ b c ;
    · apply Rtrans _ (Classical.epsilon (R b)) b ;
      · exact h
      · rw[Rsymm] ; apply eq_elt_of ; exact Rrefl ;
    exact h_p

omit h Rtrans in
theorem eq_class_intro (a b : α) : R a = R b -> R a b := by
  intro h
  have ha := congrArg (fun f => f a) h
  rw[Rsymm, ← ha]
  exact Rrefl a

theorem mk_quotient_elt_of q : mk_quotient R (R (elt_of R q)) = q := by
    apply eq_class_intro_elt _ <;> try assumption
    generalize (elt_of R q) = a ; unfold elt_of
    obtain ⟨q, h_eq⟩ := q
    have h_aux := (Iff.of_eq (@dest_mk_quotient α R h (R a))).1
    rw[h_aux, Rsymm]
    · apply eq_elt_of R ; assumption
    · unfold is_eq_class ; exact ⟨a, by rfl⟩

def setoid_quot : Setoid α := ⟨R, ⟨Rrefl, (Iff.of_eq (Rsymm _ _)).1, Rtrans _ _ _⟩⟩

noncomputable def QUOT_to_quot : QUOTIENT R → Quotient (@setoid_quot α R Rrefl Rsymm Rtrans)
  := fun (q : QUOTIENT R) => Quotient.mk (@setoid_quot α R Rrefl Rsymm Rtrans) (elt_of R q)

noncomputable def quot_to_QUOT : Quotient (@setoid_quot α R Rrefl Rsymm Rtrans) → QUOTIENT R
  := fun q => mk_quotient R (class_of R (q.out))

theorem Qq_qQ : ∀ q : Quotient (@setoid_quot α R Rrefl Rsymm Rtrans),
  QUOT_to_quot R (quot_to_QUOT R q) = q := by
    intro q
    unfold QUOT_to_quot quot_to_QUOT mk_quotient mk ;
    have h_y : is_eq_class R (class_of R q.out) :=
      by unfold is_eq_class class_of ; exact ⟨q.out, by rfl⟩
    simp only [h_y] ; unfold elt_of dest_quotient dest class_of ; simp
    have h_1 : R q.out (Classical.epsilon (R q.out)) :=
      Classical.epsilon_spec ⟨q.out, Rrefl q.out⟩
    rw[Rsymm] at h_1
    have h_2 : ⟦Classical.epsilon (R q.out)⟧ = ⟦q.out⟧
      := @Quotient.sound _ (@setoid_quot α R Rrefl Rsymm Rtrans) _ _ h_1
    simpa [Quot.out_eq] using h_2

omit h in
theorem rel_out : ∀ a : α,
  R a (⟦a⟧ : Quotient ((@setoid_quot α R Rrefl Rsymm Rtrans))).out := by
    intro x
    have h1 : ⟦(⟦x⟧ : Quotient (@setoid_quot α R Rrefl Rsymm Rtrans)).out⟧ = ⟦x⟧ :=
      Quotient.out_eq ⟦x⟧
    exact Quotient.exact (h1.symm)

theorem qQ_Qq : ∀ q : QUOTIENT R,
   @quot_to_QUOT α R h Rrefl Rsymm Rtrans (QUOT_to_quot R q) = q := by
    intro q
    unfold quot_to_QUOT QUOT_to_quot mk_quotient mk
    have h_y : is_eq_class R
        (class_of R (@Quotient.out α (@setoid_quot α R Rrefl Rsymm Rtrans) ⟦elt_of R q⟧))
        := by unfold is_eq_class class_of ; exact ⟨⟦elt_of R q⟧.out, by rfl⟩
    simp only [h_y, ↓reduceDIte]
    obtain ⟨q, ⟨a, A⟩⟩ := q
    congr ; funext x
    apply Eq.propIntro <;> intro h
    · unfold class_of elt_of dest_quotient dest at h
      simp only at h
      subst A
      have h_1 : R a (Classical.epsilon (R a)) := by apply eq_elt_of R ; assumption
      have h_2 : R (Classical.epsilon (R a))
                  (@Quotient.out α (@setoid_quot α R Rrefl Rsymm Rtrans) ⟦Classical.epsilon (R a)⟧)
                  := by apply rel_out
      have h_t := Rtrans _ _ _ h_1 h_2
      apply Rtrans _ _ _ h_t h
    · unfold class_of elt_of dest_quotient dest ; simp only
      subst A
      have h_1 : R (Classical.epsilon (R a))
        (@Quotient.out α (@setoid_quot α R Rrefl Rsymm Rtrans) ⟦Classical.epsilon (R a)⟧)
          := by apply rel_out
      rw[Rsymm] at h
      have h_2 := @eq_elt_of α R _ Rrefl a
      have h_t := Rtrans _ _ _ h h_2
      rw[Rsymm]
      apply Rtrans _ _ _ h_t h_1

end Quotient

/-!
# Alignment of Unit
-/

def one_ABS : Prop -> Unit := fun _ => ()

def one_REP : Unit -> Prop := fun _ => True

theorem axiom_0 : ∀ {α β : Type*} [Nonempty α] [Nonempty β], ∀ (t : α -> β),
Eq (fun x : α => t x) t := by
    intros α β _ _ t
    rfl

theorem axiom_1 : ∀ {α : Type*} [Nonempty α], ∀ P : α -> Prop, ∀ x : α,
(P x) -> P (@Classical.epsilon  α _ P) := by
    intros _ _ _ x h
    apply Classical.epsilon_spec_aux
    exact ⟨x, h⟩

theorem axiom_2 : ∀ (a : Unit), Eq (one_ABS (one_REP a)) a := fun _ => rfl

theorem axiom_3 : ∀ (r : Prop), Eq ((fun b : Prop => b) r) (Eq (one_REP (one_ABS r)) r) := by
    intros r
    unfold one_REP
    simp

theorem one_def : Eq () (@Classical.epsilon Unit _ one_REP ) := Eq.refl ()

/-!
# Alignment of Product Type*
-/

def prod (A B : Type*) [Nonempty A] [Nonempty B] := Prod A B
def prod_mk {A B : Type*} [Nonempty A] [Nonempty B] := @Prod.mk A B
def prod_fst {A B : Type*} [Nonempty A] [Nonempty B] (P : A × B) := Prod.fst P
def prod_snd {A B : Type*} [Nonempty A] [Nonempty B] (P : A × B) := Prod.snd P

instance (A B : Type*) [Nonempty A] [Nonempty B] : Nonempty (prod A B) :=
      Nonempty.intro (prod_mk (@Classical.ofNonempty A _) (@Classical.ofNonempty B _))

@[simp]
theorem prod_def (A B : Type*) [Nonempty A] [Nonempty B] : prod A B = Prod A B := rfl

def mk_pair {α β : Type*} [Nonempty α] [Nonempty β] := fun x : α => fun y : β =>
fun a : α => fun b : β => (a = x) ∧ (b = y)

noncomputable def ABS_prod : ∀ {α β : Type*} [Nonempty α] [Nonempty β], (α -> β -> Prop) -> Prod α β
:= fun f => Classical.epsilon (fun p => f = mk_pair (Prod.fst p) (Prod.snd p))

def REP_prod : ∀ {α β : Type*} [Nonempty α] [Nonempty β], Prod α β -> α -> β -> Prop
:= fun P a b => mk_pair (Prod.fst P) (Prod.snd P) a b

theorem mk_pair_inj {α β : Type*} [Nonempty α] [Nonempty β] {x x1 : α} {y y1 : β} :
mk_pair x y = mk_pair x1 y1 -> x = x1 ∧ y = y1 := by
    intro h
    unfold mk_pair at h
    have hxy := congrArg (fun f => f x y) h
    simp only [and_self, eq_iff_iff, true_iff] at hxy
    exact hxy

theorem ABS_prod_mk_pair {α β : Type*} [Nonempty α] [Nonempty β] {x : α} {y : β} :
(x,y) = ABS_prod (mk_pair x y) := by
    unfold ABS_prod
    apply align_epsilon
    ·   rfl
    ·   intros _ _ _; expose_names
        apply (Prod.ext_iff).2
        symm at h
        have h_aux := Eq.trans h h_1
        exact mk_pair_inj h_aux

theorem axiom_4 : ∀ {α β : Type*} [Nonempty α] [Nonempty β] (a : Prod α β),
Eq (@ABS_prod α β _ _ (@REP_prod α β _ _ a)) a := fun _ => ABS_prod_mk_pair.symm

theorem axiom_5 : ∀ {α β : Type*} [Nonempty α] [Nonempty β] (r : α -> β -> Prop), Eq ((fun x : α -> β -> Prop => ∃ a : α, ∃ b : β, Eq x (@mk_pair α β _ _ a b)) r) (Eq (@REP_prod α β _ _ (@ABS_prod α β _ _ r)) r) := by
    intro α β _ _ r
    apply Eq.propIntro
    ·   intro h
        simp only at h
        obtain ⟨a, b, hr⟩ := h
        rewrite [hr, <- ABS_prod_mk_pair]
        rfl
    ·   intro h
        simp only
        generalize ABS_prod r = p at h
        unfold REP_prod at h
        refine ⟨p.fst,p.snd,?_⟩
        symm
        exact h

theorem mk_pair_def {α β : Type*} [Nonempty α] [Nonempty β] : Eq (@mk_pair α β _ _) (fun x : α => fun y : β => fun a : α => fun b : β => And (Eq a x) (Eq b y)) := Eq.refl (@mk_pair α β _ _)

theorem pair_def {α β : Type*} [Nonempty α] [Nonempty β] : Eq (@prod_mk α β _ _) (fun x : α => fun y : β => @ABS_prod α β _ _ (@mk_pair α β _ _ x y)) := by
    funext x y ; exact ABS_prod_mk_pair

theorem FST_def {α β : Type*} [Nonempty α] [Nonempty β] : Eq (@prod_fst α β _ _) (fun p : Prod α β => @Classical.epsilon α _ (fun x : α => ∃ y : β, Eq p (@prod_mk α β _ _ x y))) := by
    funext p
    apply align_epsilon
    ·   exact ⟨p.snd, rfl⟩
    ·   intro x _ h
        obtain ⟨y', h⟩ := h
        unfold prod_mk at h; unfold prod_fst
        rw [h]

theorem SND_def {α β : Type*} [Nonempty α] [Nonempty β] : Eq (@prod_snd α β _ _) (fun p : Prod α β => @Classical.epsilon β _ (fun y : β => ∃ x : α, Eq p (@prod_mk α β _ _ x y))) := by
    funext p
    apply align_epsilon
    ·   exact ⟨p.fst, rfl⟩
    ·   intro x _ h
        obtain ⟨y, h⟩ := h
        unfold prod_mk at h; unfold prod_snd
        rw [h]

/-!
# Misc
-/

@[reducible]
noncomputable def _FALSITY_ : Prop := False
theorem _FALSITY__def : _FALSITY_ = False := by apply Eq.refl _FALSITY_
@[reducible]
noncomputable def o {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C] : (B -> C) -> (A -> B) -> A -> C := fun f : B -> C => fun g : A -> B => fun x : A => f (g x)
theorem o_def {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C] : (@o A B C _ _ _) = (fun f : B -> C => fun g : A -> B => fun x : A => f (g x)) := by apply Eq.refl (@o A B C _ _ _)
@[reducible]
noncomputable def I {A : Type*} [Nonempty A] : A -> A := fun x : A => x
theorem I_def {A : Type*} [Nonempty A] : (@I A _) = (fun x : A => x) := by apply Eq.refl (@I A _)
@[reducible]
noncomputable def hashek : Prop := True
theorem hashek_def : hashek = True := by apply Eq.refl hashek
@[reducible]
noncomputable def LET {A B : Type*} [Nonempty A] [Nonempty B] : (A -> B) -> A -> B := fun f : A -> B => fun x : A => f x
theorem LET_def {A B : Type*} [Nonempty A] [Nonempty B] : (@LET A B _ _) = (fun f : A -> B => fun x : A => f x) := by apply Eq.refl (@LET A B _ _)
@[reducible]
noncomputable def LET_END {A : Type*} [Nonempty A] : A -> A := fun t : A => t
theorem LET_END_def {A : Type*} [Nonempty A] : (@LET_END A _) = (fun t : A => t) := by apply Eq.refl (@LET_END A _)
@[reducible]
noncomputable def GABS {A : Type*} [Nonempty A] : (A -> Prop) -> A := fun P : A -> Prop => @Classical.epsilon A _ P
theorem GABS_def {A : Type*} [Nonempty A] : (@GABS A _) = (fun P : A -> Prop => @Classical.epsilon A _ P) := by apply Eq.refl (@GABS A _)
@[reducible]
noncomputable def _SEQPATTERN {A B : Type*} [Nonempty A] [Nonempty B] : (A -> B -> Prop) -> (A -> B -> Prop) -> A -> B -> Prop := fun r : A -> B -> Prop => fun s : A -> B -> Prop => fun x : A => @COND (B -> Prop) _ (∃ y : B, r x y) (r x) (s x)
theorem _SEQPATTERN_def {A B : Type*} [Nonempty A] [Nonempty B] : (@_SEQPATTERN A B _ _) = (fun r : A -> B -> Prop => fun s : A -> B -> Prop => fun x : A => @COND (B -> Prop) _ (∃ y : B, r x y) (r x) (s x)) := by apply Eq.refl (@_SEQPATTERN A B _ _)
@[reducible]
noncomputable def _UNGUARDED_PATTERN : Prop -> Prop -> Prop := fun p : Prop => fun r : Prop => p ∧ r
theorem _UNGUARDED_PATTERN_def : _UNGUARDED_PATTERN = (fun p : Prop => fun r : Prop => p ∧ r) := by apply Eq.refl _UNGUARDED_PATTERN
@[reducible]
noncomputable def _GUARDED_PATTERN : Prop -> Prop -> Prop -> Prop := fun p : Prop => fun g : Prop => fun r : Prop => p ∧ (g ∧ r)
theorem _GUARDED_PATTERN_def : _GUARDED_PATTERN = (fun p : Prop => fun g : Prop => fun r : Prop => p ∧ (g ∧ r)) := by apply Eq.refl _GUARDED_PATTERN
@[reducible]
noncomputable def _MATCH {A B : Type*} [Nonempty A] [Nonempty B] : A -> (A -> B -> Prop) -> B := fun e : A => fun r : A -> B -> Prop => @COND B _ (@EXISTSUNIQUE B _ (r e)) (@Classical.epsilon B _ (r e)) (@Classical.epsilon B _ (fun z : B => False))
theorem _MATCH_def {A B : Type*} [Nonempty A] [Nonempty B] : (@_MATCH A B _ _) = (fun e : A => fun r : A -> B -> Prop => @COND B _ (@EXISTSUNIQUE B _ (r e)) (@Classical.epsilon B _ (r e)) (@Classical.epsilon B _ (fun z : B => False))) := by apply Eq.refl (@_MATCH A B _ _)
@[reducible]
noncomputable def _FUNCTION {A B : Type*} [Nonempty A] [Nonempty B] : (A -> B -> Prop) -> A -> B := fun r : A -> B -> Prop => fun x : A => @COND B _ (@EXISTSUNIQUE B _ (r x)) (@Classical.epsilon B _ (r x)) (@Classical.epsilon B _ (fun z : B => False))
theorem _FUNCTION_def {A B : Type*} [Nonempty A] [Nonempty B] : (@_FUNCTION A B _ _) = (fun r : A -> B -> Prop => fun x : A => @COND B _ (@EXISTSUNIQUE B _ (r x)) (@Classical.epsilon B _ (r x)) (@Classical.epsilon B _ (fun z : B => False))) := by apply Eq.refl (@_FUNCTION A B _ _)

/-!
# Tactics for alignments
-/

macro "finisher_tacs" : tactic =>
  `(tactic |
    first | rfl | lia | grind | (aesop; done) | done
  )

elab "epsilon_elim" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    Lean.Elab.Tactic.evalTactic (← `(tactic|try unfold NUMERAL BIT0 BIT1 at *))
    let goalType ← Lean.Elab.Tactic.getMainTarget
    let goalMvar ← Lean.Elab.Tactic.getMainGoal
    let some (_, lhs, rhs) := goalType.eq? | throwError "Goal is not an equality"
    let β ← Lean.Meta.inferType lhs
    let srtv ← Lean.Meta.whnf (← Lean.Meta.inferType β)
    let v := srtv.sortLevel!
    let_expr Classical.epsilon _ _ _ a := rhs
      | throwError "Right hand side is not of the form ε P r"
    let α' ← Lean.Meta.inferType a
    let α := .forallE `x α' β .default
    let srtu ← Lean.Meta.whnf (← Lean.Meta.inferType α)
    let u := srtu.sortLevel!
    let w ← Lean.Meta.mkFreshLevelMVar
    let a2 ← Lean.Meta.mkFreshExprMVar α
    let a1 := .lam `x α' lhs .default
    Lean.Meta.withLocalDecl `x default α fun g => do
      let f : Lean.Expr ← Lean.Meta.mkLambdaFVars #[g] (Lean.mkApp g a)
      let congrApp := Lean.mkAppN (.const ``congrArg [u, v]) #[α, β, a1, a2, f]
      let newMvars ← goalMvar.apply congrApp
      let [newGoal] := newMvars | unreachable!
      let newMvars ← newGoal.apply (.const ``align_epsilon [w])
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      Lean.Elab.Tactic.replaceMainGoal newMvars

/--
After epsilon_tac, prove that λ_,f satisfies the total recursive inductive predicate.
-/
elab "epsilon_align_1_total_rec_nat"  : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic|
  intro;
  constructor <;> (
  (try intros)
  simp_all +arith;
  finisher_tacs
    )
  ))

elab "ind_on_2_of2" : tactic => do
Lean.Elab.Tactic.evalTactic (← `(tactic|
funext m;
induction m
))

elab "ind_on_2_of3" : tactic => do
Lean.Elab.Tactic.evalTactic (← `(tactic|
funext m _;
induction m
))

elab "ind_on_3" : tactic => do
Lean.Elab.Tactic.evalTactic (← `(tactic|
funext _ k;
induction k
))

/--
Now prove that λ_,f is the unique term satisfying P

∀ x, P x → P (λ_, f) → x = λ_,f
-/
elab "epsilon_align_2_total_rec_nat"  : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic|
  intros _ hP hPf;
  funext N;
  specialize hP N;
  specialize hPf N;
  first
    | (ind_on_2_of2 <;> finisher_tacs)
    | (ind_on_2_of3 <;> finisher_tacs)
    | (ind_on_3 <;> finisher_tacs)
  ))

macro "epsilon_align_total" : tactic => `(tactic | (
  epsilon_elim ;
  epsilon_align_1_total_rec_nat;
  epsilon_align_2_total_rec_nat))

/--
Shared finishing step
-/
opaque partTacFinish (lemmaName : Lean.Name) (realArgs : Nat) (goalMvar : Lean.MVarId)
    (lhs a : Lean.Expr) (leadingArgs : Array (Option Lean.Expr)) (P : Lean.Expr) :
    Lean.Elab.Tactic.TacticM Unit := do
  let x := lhs.getAppPrefix ((Array.size lhs.getAppArgs) - realArgs)
  let β ← Lean.Meta.whnf (← Lean.Meta.inferType a)
  let f := .lam `_ β x .default
  let partial_app ← Lean.Meta.mkAppOptM lemmaName (leadingArgs ++ #[some f, P])
  let newMvars ← goalMvar.apply partial_app
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  Lean.Elab.Tactic.replaceMainGoal newMvars

elab "part_tac_1" Q:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let Q' ← Lean.Elab.Tactic.elabTerm Q none
    let goalType ← Lean.Elab.Tactic.getMainTarget
    let goalMvar ← Lean.Elab.Tactic.getMainGoal
    match_expr goalType with
    | Eq _ lhs rhs =>
      match_expr rhs with
      | Classical.epsilon _ _ P a S =>
        partTacFinish ``partial_align_1 1 goalMvar lhs a #[none, none, none, none, a, S, Q'] P
      | _ => throwError "Right hand side is not of the form ε P uv0 x"
    | _ => throwError "Goal is not an equality"

elab "part_tac_2" Q:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let Q' ← Lean.Elab.Tactic.elabTerm Q none
    let goalType ← Lean.Elab.Tactic.getMainTarget
    let goalMvar ← Lean.Elab.Tactic.getMainGoal
    match_expr goalType with
    | Eq _ lhs rhs =>
      match_expr rhs with
      | Classical.epsilon _ _ P a x S =>
        let leadingArgs : Array (Option Lean.Expr) := #[none, none, none, none, none, a, x, S, Q']
        partTacFinish ``partial_align_2 2 goalMvar lhs a leadingArgs P
      | _ => throwError "Right hand side is not of the form ε P uv0 x y"
    | _ => throwError "Goal is not an equality"

elab "part_tac_3" Q:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let Q' ← Lean.Elab.Tactic.elabTerm Q none
    let goalType ← Lean.Elab.Tactic.getMainTarget
    let goalMvar ← Lean.Elab.Tactic.getMainGoal
    match_expr goalType with
    | Eq _ lhs rhs =>
      match_expr rhs with
      | Classical.epsilon _ _ P a x y S =>
        let leadingArgs : Array (Option Lean.Expr) :=
          #[none, none, none, none, none, none, none, a, x, y, S, Q']
        partTacFinish ``partial_align_3 3 goalMvar lhs a leadingArgs P
      | _ => throwError "Right hand side is not of the form ε P uv0 x y z"
    | _ => throwError "Goal is not an equality"

macro "epsilon_part_elim" Q:term : tactic =>
  `(tactic| first | part_tac_1 $Q | part_tac_2 $Q | part_tac_3 $Q)

/-
Once `epsilon_part_elim` has run, there are three goals left:

  1. `P f`, the Lean function satisfies the HOL specification.
  2.  The equality holds inside the predicate `Q`.
  3.  Uniqueness.
-/

macro "epsilon_part_g1" τ:term : tactic =>
  `(tactic| ((try intros)
             (try casesm* Prod _ _, prod _ _)
             first
               | (finisher_tacs; done)
               | (induction ‹$τ› <;> simp_all; done)
               | (induction ‹$τ› <;> finisher_tacs; done)))

macro "epsilon_part_g2" : tactic =>
  `(tactic| (intros
             (try casesm* Exists _, _ ∧ _)
             (try subst_vars)
             finisher_tacs))

macro "epsilon_part_g3" τ:term : tactic =>
  `(tactic| (intros
             (try casesm* Prod _ _, prod _ _)
             first
               | (induction ‹$τ› <;> simp_all; done)
               | (induction ‹$τ› <;> finisher_tacs; done)))

syntax "epsilon_align_partial" term : tactic

macro_rules
  | `(tactic| epsilon_align_partial (fun $x : $τ => $b)) =>
    `(tactic| (epsilon_part_elim (fun $x : $τ => $b)
               on_goal 3 => (try epsilon_part_g3 $τ)
               on_goal 2 => (try epsilon_part_g2)
               on_goal 1 => (try epsilon_part_g1 $τ)))

syntax (name := holInd) "ind_align" (" using " term)? : tactic

macro_rules
  | `(tactic| ind_align $[using $e]?) =>
    `(tactic|
      (funext x
       apply Eq.propIntro <;>
         first
           | (intro h P hP
              (first
                | induction h $[using $e]?
                | induction x, h $[using $e]?) <;> finisher_tacs)
           | (intro h; apply h; intro a hc; finisher_tacs)))

macro "gspec_align" : tactic =>
  `(tactic|
    (try unfold GSPEC SETSPEC id IN
     repeat funext _
     apply Eq.propIntro
     · intro h
       first
         | refine ⟨_, ?_, rfl⟩
         | refine ⟨_, _, ?_, rfl⟩
       first | exact h | finisher_tacs
     · first
         | (rintro ⟨_, h, heq⟩; subst heq)
         | (rintro ⟨_, _, h, heq⟩; subst heq)
       first | exact h | finisher_tacs))

macro "set_align" : tactic =>
  `(tactic|
    (try simp_all
     first
       | done
       | gspec_align
       | (repeat funext _
          apply Eq.propIntro <;> intro h <;>
            first | finisher_tacs | solve_by_elim | skip)))

/--
This attribute generates HOL Light readable theorems from theorems obtained
using [hol2dk](https://github.com/Deducteam/hol2dk) and an instance of the `HolTheory` class that parametrizes over the results.
Example:

```lean4
@[hol_readable holTheoryInst]
axiom thm_T_DEF [T : HOLTheory] : hol_eq htrue (hol_eq (fun p : Prop => p) (fun p : Prop => p))
```

generates the theorem `hol_T_DEF` of type

```lean4
True = ((fun p ↦ p) = fun p ↦ p)
```
-/
syntax (name := holReadable) "hol_readable " term:max (" [" ident,* "]")? : attr

section HolReadable
open Lean Meta Elab Term

/-- Unfold the projections of class `className` applied to an instance,
e.g. `@HOLTheory.real_add holTheoryInst x y` ↦ `real_add x y`. -/
def unfoldInstProjections (className : Name) (e : Expr) : MetaM Expr :=
  transform e (post := fun e => do
    if let .const f _ := e.getAppFn then
      if let some info ← getProjectionFnInfo? f then
        if info.fromClass && info.ctorName.getPrefix == className then
          if let some e' ← unfoldProjInst? e then
            return .visit e'
    return .continue)

/-- `thm_<name>` ↦ `hol_<name>`, in the same namespace. -/
def holReadableName : Name → Name
  | .str p s =>
    .str p ("hol_" ++ if s.startsWith "thm_" then String.ofList (s.toList.drop 4) else s)
  | n => n.appendBefore "hol_"

/-- Add the theorem `hol_<name>` stating `thm_<name> inst` with the projections of `inst`
unfolded and the sugar applied. The first argument of `thm_<name>` must be the instance. -/
def mkHolReadable (declName : Name) (inst : Expr) : MetaM Name := do
  let info ← getConstInfo declName
  let instTy ← whnf (← inferType inst)
  let .const className _ := instTy.getAppFn | throwError "{inst} is not a class instance"
  let .forallE _ d b _ ← whnf info.type | throwError "{declName} has no {className} argument"
  unless ← isDefEq d instTy do
    throwError "the first argument of {declName} is not of type {instTy}"
  let ty ← unfoldInstProjections className (b.instantiate1 inst)
  let pf := mkApp (mkConst declName (info.levelParams.map mkLevelParam)) inst
  let newName := holReadableName declName
  addDecl <| .thmDecl {
    name := newName, levelParams := info.levelParams
    type := ← instantiateMVars ty, value := ← instantiateMVars pf}
  return newName

/-- Elaborate the instance and the sugar lemmas, then call `mkHolReadable`. -/
def elabHolReadable (declName : Name) (inst : Term) : TermElabM Unit := do
  let inst ← instantiateMVars (← elabTermAndSynthesize inst none)
  discard <| mkHolReadable declName inst

initialize registerBuiltinAttribute {
  name := `holReadable
  descr := "generate the readable theorem hol_<name> from thm_<name> and a class instance"
  applicationTime := .afterTypeChecking
  add := fun declName stx _ => MetaM.run' <| TermElabM.run' do
    match stx with
    | `(attr| hol_readable $inst ) => elabHolReadable declName inst
    | _ => throwUnsupportedSyntax }

end HolReadable

/-!
# Alignment of infinite Type ind
-/

def ind : Type := Nat

instance : Nonempty ind := Nonempty.intro Nat.zero

def ONE_ONE {α β : Type*} [Nonempty α] [Nonempty β] :=
fun _2064 : α -> β => forall x1 : α, forall x2 : α, ((_2064 x1) = (_2064 x2)) -> x1 = x2

theorem ONE_ONE_def {α β : Type*} [Nonempty α] [Nonempty β] :
Eq (@ONE_ONE α β _ _) (fun _2064 : α -> β => ∀ x1 : α, ∀ x2 : α, (Eq (_2064 x1) (_2064 x2)) -> Eq x1 x2) :=  Eq.refl (@ONE_ONE α β _ _)

noncomputable def ONTO {α β : Type*} [Nonempty α] [Nonempty β] : (α -> β) -> Prop := fun _2069 : α -> β => ∀ y : β, ∃ x : α, Eq y (_2069 x)

theorem ONTO_def {α β : Type*} [Nonempty α] [Nonempty β] :
Eq (@ONTO α β _ _) (fun _2069 : α -> β => ∀ y : β, ∃ x : α, Eq y (_2069 x))
:= Eq.refl (@ONTO α β _ _)

theorem axiom_6 : ∃ f : ind -> ind, And (@ONE_ONE ind ind _ _ f) (Not (@ONTO ind ind _ _ f)) := by
  refine ⟨Nat.succ,?_⟩
  apply And.intro
  · unfold ONE_ONE
    intros x1 x2
    exact (Nat.succ_inj).1
  · intro h
    unfold ONTO at h
    have h0 := h Nat.zero
    obtain ⟨x, h0x⟩ := h0
    contradiction

def IND_SUC_pred : (ind -> ind) -> Prop := (fun f : ind -> ind =>
∃ z : ind, And (∀ x1 : ind, ∀ x2 : ind, Eq (Eq (f x1) (f x2)) (Eq x1 x2))
(∀ x : ind, Not (Eq (f x) z)))

noncomputable def IND_SUC : ind -> ind := @Classical.epsilon (ind -> ind) _ IND_SUC_pred

theorem IND_SUC_def : Eq IND_SUC (@Classical.epsilon (Nat -> ind) _ (fun f : ind -> ind => ∃ z : ind, And (∀ x1 : ind, ∀ x2 : ind, Eq (Eq (f x1) (f x2)) (Eq x1 x2)) (∀ x : ind, Not (Eq (f x) z)))) := Eq.refl IND_SUC

def IND_0_pred : ind -> Prop := (fun z : ind => And (∀ x1 : ind, ∀ x2 : ind, Eq
(Eq (IND_SUC x1) (IND_SUC x2)) (Eq x1 x2)) (∀ x : ind, Not (Eq (IND_SUC x) z)))

noncomputable def IND_0 : ind := @Classical.epsilon ind _ IND_0_pred

theorem IND_0_def : Eq IND_0 (@Classical.epsilon ind _ (fun z : ind => And (∀ x1 : ind, ∀ x2 : ind, Eq (Eq (IND_SUC x1) (IND_SUC x2)) (Eq x1 x2)) (∀ x : ind, Not (Eq (IND_SUC x) z)))) := Eq.refl IND_0

theorem IND_SUC_ex : ∃ f, IND_SUC_pred f := by
  obtain ⟨f,⟨h1,h2⟩⟩ := by apply axiom_6
  apply Exists.intro f
  unfold ONTO at h2
  rewrite [Classical.not_forall] at h2
  obtain ⟨z,h2⟩ := h2
  unfold IND_SUC_pred
  apply Exists.intro z
  apply And.intro
  · unfold ONE_ONE at h1
    exact fun x1 x2 ↦ Eq.propIntro (h1 x1 x2) (congrArg f)
  · intros x h
    rewrite [not_exists] at h2
    have ff := (h2 x) h.symm
    contradiction

theorem IND_SUC_prop : IND_SUC_pred IND_SUC := by
  unfold IND_SUC
  apply Classical.epsilon_spec
  exact IND_SUC_ex

theorem IND_SUC_inj : ONE_ONE IND_SUC := by
  unfold ONE_ONE
  have h := IND_SUC_prop
  unfold IND_SUC_pred at h
  obtain ⟨z,⟨inj,onto⟩⟩ := h
  intros x y h
  have inj := inj x y
  rewrite [<- inj]
  exact h

theorem IND_0_ex : exists z, IND_0_pred z := by
  have h := IND_SUC_prop
  unfold IND_SUC_pred at h
  obtain ⟨z,⟨inj,onto⟩⟩ := h
  apply Exists.intro z
  unfold IND_0_pred
  apply And.intro
  · exact inj
  · exact onto

theorem IND_0_prop : IND_0_pred IND_0 := by
  unfold IND_0
  apply Classical.epsilon_spec
  exact IND_0_ex

theorem IND_SUC_neq_0 i : IND_SUC i ≠ IND_0 := by
  have h := IND_0_prop
  unfold IND_0_pred at h
  obtain ⟨left,right⟩ := h
  intros _
  have right := right i
  contradiction

/-!
# Alignment of Nat
-/

@[grind]
noncomputable def NUM_REP : ind -> Prop := fun a : ind => ∀ NUM_REP' : ind -> Prop, (∀ a' : ind, (Or (Eq a' IND_0) (∃ i : ind, And (Eq a' (IND_SUC i)) (NUM_REP' i))) -> NUM_REP' a') -> NUM_REP' a

theorem NUM_REP_def : Eq NUM_REP (fun a : ind => ∀ NUM_REP' : ind -> Prop,
(∀ a' : ind, (Or (Eq a' IND_0) (∃ i : ind, And (Eq a' (IND_SUC i)) (NUM_REP' i))) -> NUM_REP' a') -> NUM_REP' a) := Eq.refl NUM_REP

@[grind intro]
inductive NUM_REP_id : ind -> Prop where
| NUM_REP_id_0 : NUM_REP_id IND_0
| NUM_REP_id_SUC i : NUM_REP_id i -> NUM_REP_id (IND_SUC i)

theorem NUM_REP_eq_id : NUM_REP = NUM_REP_id := by ind_align

noncomputable def dest_num : Nat -> ind
| 0 => IND_0
| Nat.succ m => IND_SUC (dest_num m)

theorem dest_num_inj (n m : Nat) : dest_num n = dest_num m -> n = m := by
  induction n generalizing m
  · cases m
    · simp
    · rename Nat => m ; intro h1
      unfold dest_num at h1
      have h_aux := (IND_SUC_neq_0 (dest_num m)).symm
      have false := h_aux h1
      contradiction
  · expose_names
    cases m
    · expose_names ; intro h1
      unfold dest_num at h1
      have h_aux := (IND_SUC_neq_0 (dest_num n))
      have false := h_aux h1
      contradiction
    · rename Nat => m ; intro h ; expose_names
      unfold dest_num at h
      have h_inj := (IND_SUC_inj (dest_num n) (dest_num m)) h
      apply (Nat.succ_inj).2
      exact (h_1 m) h_inj

def mk_num_pred (i : ind) (n : Nat) := i = dest_num n

noncomputable def mk_num (i : ind) := Classical.epsilon (mk_num_pred i)

theorem axiom_7 : ∀ (a : Nat), Eq (mk_num (dest_num a)) a := by
  intro n
  unfold mk_num
  symm
  apply align_epsilon Nat
  · rfl
  · intros x h1 h2
    unfold mk_num_pred at *
    exact dest_num_inj n x (Eq.trans h1 h2)

theorem NUM_REP_eq_dest_num_img : NUM_REP = (fun i : ind => ∃ n, (i = dest_num n)) := by
  rw [NUM_REP_eq_id]
  funext i
  apply Eq.propIntro
  · intro h
    induction h
    · apply Exists.intro 0 ; rfl
    · expose_names
      obtain ⟨n,h_aux⟩ := a_ih
      rw [h_aux]
      apply Exists.intro n.succ
      rfl
  · intro h
    obtain ⟨n,hn⟩ := h
    rw [hn]
    clear hn
    induction n
    · unfold dest_num
      exact NUM_REP_id.NUM_REP_id_0
    · expose_names
      unfold dest_num
      apply NUM_REP_id.NUM_REP_id_SUC (dest_num n)
      exact h

theorem axiom_8_left {i : ind} : NUM_REP i -> ∃ n, mk_num_pred i n := by
  rw [NUM_REP_eq_id]
  intro h
  induction h
  · apply Exists.intro 0 ; rfl
  · expose_names
    obtain ⟨n,hn⟩ := a_ih
    apply Exists.intro (Nat.succ n)
    unfold mk_num_pred
    rw [hn]
    rfl

theorem axiom_8 : ∀ (i : ind), Eq (NUM_REP i) (Eq (dest_num (mk_num i)) i) := by
  intro i
  apply Eq.propIntro
  · intro h
    symm
    exact Classical.epsilon_spec (axiom_8_left h)
  · intro h
    rw [<- h, NUM_REP_eq_dest_num_img]
    simp only
    apply Exists.intro (mk_num i)
    rfl

theorem _0_def : Eq Nat.zero (mk_num IND_0) := by
  rw [Nat.zero_eq] at *
  apply align_epsilon
  · rfl
  · intros x h1 h2
    unfold mk_num_pred at *
    exact dest_num_inj _ _ (Eq.trans h1 h2)

theorem SUC_def : Eq Nat.succ (fun _2104 : Nat => mk_num (IND_SUC (dest_num _2104))) := by
  funext n
  apply align_epsilon
  · rfl
  · intros m h1 h2
    unfold mk_num_pred at *
    exact dest_num_inj _ _ (Eq.trans h1 h2)

/-!
# Aligment of arithmetical operations on Nat
-/

@[simp]
def NUMERAL (n : Nat) := n

@[simp]
def BIT0 := fun n : Nat => n + n

@[simp]
def BIT1 := fun n : Nat => Nat.succ (BIT0 n)

theorem BIT1_def : BIT1 = (fun _2143 : Nat => Nat.succ (BIT0 _2143)) := rfl

theorem NUMERAL_def : Eq NUMERAL (fun _2128 : Nat => _2128) := Eq.refl NUMERAL

theorem BIT0_def : BIT0 = @Classical.epsilon (Nat -> Nat) _ (fun y0 : Nat -> Nat => ((y0 (NUMERAL Nat.zero)) = (NUMERAL Nat.zero)) ∧ (forall y1 : Nat, (y0 (Nat.succ y1)) = (Nat.succ (Nat.succ (y0 y1))))) := by
  apply align_epsilon
  · simp only [Nat.zero_eq, Nat.succ_eq_add_one]
    unfold BIT0 NUMERAL
    grind only
  · intros f h1 h2
    unfold BIT0 NUMERAL at *
    simp only [Nat.zero_eq, Nat.add_zero, Nat.succ_eq_add_one, true_and] at h1
    funext n;
    induction n
    · simp only [Nat.add_zero]
      exact h2.left.symm
    · rename Nat => n
      have h2 := h2.right n
      have h1 := h1 n
      lia

theorem PRE_def : Eq Nat.pred (@Classical.epsilon ((Prod Nat (Prod Nat Nat)) -> Nat -> Nat) _
(fun PRE' : (Prod Nat (Prod Nat Nat)) -> Nat -> Nat =>
∀ _2151 : Prod Nat (Prod Nat Nat), And (Eq (PRE' _2151 (NUMERAL Nat.zero)) (NUMERAL Nat.zero))
(∀ n : Nat, Eq (PRE' _2151 (Nat.succ n)) n))
(@prod_mk Nat (Prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))
(@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))
(NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))))) := by
  epsilon_align_total

theorem add_def : Eq Nat.add (@Classical.epsilon (Nat -> Nat -> Nat -> Nat) _
(fun add' : Nat -> Nat -> Nat -> Nat => ∀ _2155 : Nat,
And (∀ n : Nat, Eq (add' _2155 (NUMERAL Nat.zero) n) n)
(∀ m : Nat, ∀ n : Nat, Eq (add' _2155 (Nat.succ m) n) (Nat.succ (add' _2155 m n))))
(NUMERAL (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) := by
  epsilon_align_total

theorem mul_def : Eq Nat.mul (@Classical.epsilon (Nat -> Nat -> Nat -> Nat) _
(fun mul' : Nat -> Nat -> Nat -> Nat => ∀ _2186 : Nat,
And (∀ n : Nat, Eq (mul' _2186 (NUMERAL Nat.zero) n) (NUMERAL Nat.zero)) (∀ m : Nat, ∀ n : Nat,
Eq (mul' _2186 (Nat.succ m) n) (Nat.add (mul' _2186 m n) n)))
(NUMERAL (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) := by
  epsilon_align_total

theorem EXP_def : Eq Nat.pow (@Classical.epsilon ((Prod Nat (Prod Nat Nat)) -> Nat -> Nat -> Nat) _
(fun EXP' : (Prod Nat (Prod Nat Nat)) -> Nat -> Nat -> Nat => ∀ _2224 : Prod Nat (Prod Nat Nat),
And (∀ m : Nat, Eq (EXP' _2224 m (NUMERAL Nat.zero)) (NUMERAL (BIT1 Nat.zero)))
(∀ m : Nat, ∀ n : Nat, Eq (EXP' _2224 m (Nat.succ n)) (Nat.mul m (EXP' _2224 m n))))
(@prod_mk Nat (Prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
(@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero))))))))
(NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))) := by
  epsilon_align_total

theorem le_def : Eq Nat.le (@Classical.epsilon ((Prod Nat Nat) -> Nat -> Nat -> Prop) _
(fun le' : (Prod Nat Nat) -> Nat -> Nat -> Prop => ∀ _2241 : Prod Nat Nat, And
(∀ m : Nat, Eq (le' _2241 m (NUMERAL Nat.zero))
(Eq m (NUMERAL Nat.zero)))
(∀ m : Nat, ∀ n : Nat, Eq (le' _2241 m (Nat.succ n)) (Or (Eq m (Nat.succ n))
(le' _2241 m n))))
(@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 (BIT1 Nat.zero)))))))
(NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 (BIT1 Nat.zero))))))))) := by
  epsilon_align_total

theorem lt_def : Eq Nat.lt (@Classical.epsilon (Nat -> Nat -> Nat -> Prop) _
(fun lt : Nat -> Nat -> Nat -> Prop =>
∀ _2248 : Nat, And (∀ m : Nat, Eq (lt _2248 m (NUMERAL Nat.zero)) False) (∀ m : Nat, ∀ n : Nat,
Eq (lt _2248 m (Nat.succ n)) (Or (Eq m n) (lt _2248 m n))))
(NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) := by
  epsilon_align_total

theorem ge_def : Eq GE.ge (fun _2249 : Nat => fun _2250 : Nat => Nat.le _2250 _2249) := by
  unfold GE.ge
  simp

theorem gt_def : Eq GT.gt (fun _2261 : Nat => fun _2262 : Nat => Nat.lt _2262 _2261) := by
  unfold GT.gt
  simp

theorem MAX_def : Eq Nat.max (fun _2273 : Nat => fun _2274 : Nat =>
@COND Nat _ (Nat.le _2273 _2274) _2274 _2273) := by
  unfold Nat.max
  funext n m;
  simp only [Nat.le_eq]
  unfold COND
  grind

theorem MIN_def : Eq Nat.min (fun _2285 : Nat => fun _2286 : Nat =>
@COND Nat _ (Nat.le _2285 _2286) _2285 _2286) := by
  unfold Nat.min
  funext n m;
  simp only [Nat.le_eq]
  unfold COND
  grind

theorem minus_def : Eq Nat.sub (@Classical.epsilon (Nat -> Nat -> Nat -> Nat) _
(fun minus' : Nat -> Nat -> Nat -> Nat => ∀ _2766 : Nat,
And (∀ m : Nat, Eq (minus' _2766 m (NUMERAL Nat.zero)) m) (∀ m : Nat, ∀ n : Nat,
Eq (minus' _2766 m (Nat.succ n)) (Nat.pred (minus' _2766 m n))))
(NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) := by
  epsilon_align_total

theorem FACT_def : Eq Nat.factorial (@Classical.epsilon ((Prod Nat (Prod Nat (Prod Nat Nat))) -> Nat -> Nat) _ (fun FACT' : (Prod Nat (Prod Nat (Prod Nat Nat))) -> Nat -> Nat => ∀ _2944 : Prod Nat
(Prod Nat (Prod Nat Nat)), And (Eq (FACT' _2944 (NUMERAL Nat.zero)) (NUMERAL (BIT1 Nat.zero))) (∀ n : Nat, Eq (FACT' _2944 (Nat.succ n)) (Nat.mul (Nat.succ n) (FACT' _2944 n))))
(@prod_mk Nat (Prod Nat (Prod Nat Nat)) _ _
(NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
(@prod_mk Nat (Prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
(@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
(NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))))) := by
  epsilon_align_total

theorem DIV_def : Eq Nat.div (@Classical.epsilon ((Prod Nat (Prod Nat Nat)) -> Nat -> Nat -> Nat) _
(fun q : (Prod Nat (Prod Nat Nat)) -> Nat -> Nat -> Nat => ∀ _3086 : Prod Nat (Prod Nat Nat),
  ∃ r : Nat -> Nat -> Nat, ∀ m : Nat, ∀ n : Nat, @COND Prop _ (Eq n (NUMERAL Nat.zero))
  (And (Eq (q _3086 m n) (NUMERAL Nat.zero)) (Eq (r m n) m))
  (And (Eq m (Nat.add (Nat.mul (q _3086 m n) n) (r m n))) (Nat.lt (r m n) n)))
(@prod_mk Nat (Prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
  (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
  (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))) := by
  epsilon_elim
  · simp_all +arith only [Nat.zero_eq, forall_const]
    apply Exists.intro Nat.mod
    · intros m n
      cases n
      · simp only [NUMERAL, Nat.mul_eq, mul_zero, add_zero, Nat.lt_eq, Nat.not_lt_zero, and_false]
        rw [COND_True]
        apply And.intro
        · exact Nat.div_zero m
        · exact Nat.mod_zero m
      · simp only [NUMERAL, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.mul_eq, Nat.lt_eq,
        Order.lt_add_one_iff]
        expose_names
        rw [COND_False]
        apply And.intro
        · rw [Nat.mul_comm]
          symm
          exact Nat.mod_add_div m _
        · exact Nat.le_of_lt_succ (@Nat.mod_lt m (n+1) (by lia))
  · simp_all +arith only [Nat.zero_eq, Nat.mul_eq, Nat.add_eq, Nat.lt_eq,
                          forall_const, Prod.forall, forall_exists_index]
    intros div mod hm hd
    funext n m k;
    have h1 := hd n.1 n.2.1 n.2.2
    obtain ⟨r, h1⟩ := h1
    have h1 := h1 m k
    have h2 := hm m k
    expose_names
    clear hd hm h1_1
    cases k
    · simp_all
    · simp_all +arith only [Nat.succ_eq_add_one, NUMERAL, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Prod.mk.eta, Order.lt_add_one_iff]
      rewrite [COND_False] at h1 h2
      obtain ⟨h1_l, h1_r⟩ := h1
      obtain ⟨h2_l, h2_r⟩ := h2
      expose_names
      let k := n_1 + 1
      have hk : 0 < k := Nat.succ_pos _
      have h1' : r m k + k * div n m k = m := by
          simpa [k, Nat.mul_comm] using h1_l.symm
      have h := (Nat.div_mod_unique hk).mpr ⟨h1', by simpa [k] using h1_r⟩
      exact h.1

theorem MOD_def : Eq Nat.mod (@Classical.epsilon ((Prod Nat (Prod Nat Nat)) -> Nat -> Nat -> Nat) _
(fun r : (Prod Nat (Prod Nat Nat)) -> Nat -> Nat -> Nat => ∀ _3087 : Prod Nat (Prod Nat Nat),
  ∀ m : Nat, ∀ n : Nat, @COND Prop _ (Eq n (NUMERAL Nat.zero))
  (And (Eq (Nat.div m n) (NUMERAL Nat.zero))
    (Eq (r _3087 m n) m)) (And (Eq m (Nat.add (Nat.mul (Nat.div m n) n)
    (r _3087 m n))) (Nat.lt (r _3087 m n) n)))
(@prod_mk Nat (Prod Nat Nat) _ _
  (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
  (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
    (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))))) := by
  epsilon_elim
  · simp_all +arith only [Nat.zero_eq, forall_const]
    intros m n
    cases n
    · simp_all only [NUMERAL, Nat.mul_eq, mul_zero, add_zero, Nat.lt_eq,
                  Nat.not_lt_zero, and_false]
      rw [COND_True]
      apply And.intro
      · exact Nat.div_zero m
      · exact Nat.mod_zero m
    · simp_all +arith only [NUMERAL, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.mul_eq,
      Nat.lt_eq, Order.lt_add_one_iff]
      expose_names
      rw [COND_False]
      apply And.intro
      · rw [Nat.mul_comm]
        symm
        exact Nat.mod_add_div m _
      · exact Nat.le_of_lt_succ (@Nat.mod_lt m (n+1) (by lia))
  · simp_all +arith only [Nat.zero_eq, Nat.mul_eq, Nat.add_eq, Nat.lt_eq,
                          forall_const, Prod.forall]
    intros div hm hd
    funext n m k;
    have h1 := hd n.1 n.2.1 n.2.2
    have h1 := h1 m k
    have h2 := hm m k
    expose_names
    clear hd hm h1_1
    cases k
    · simp_all
    · simp_all only [NUMERAL, Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero,
                      and_false, Prod.mk.eta]
      rewrite [COND_False] at h1 h2
      obtain ⟨h1_l, h1_r⟩ := h1
      obtain ⟨h2_l, h2_r⟩ := h2
      grind

/-!
# Even & Odd alignment
-/

@[simp]
def EVEN := @Even Nat _

instance EVEN_decidable (n : Nat) [h : Decidable (Even n)] : Decidable (EVEN n) := h

theorem EVEN_def : Eq EVEN (@Classical.epsilon ((Prod Nat (Prod Nat (Prod Nat Nat))) -> Nat -> Prop) _
(fun EVEN' : (Prod Nat (Prod Nat (Prod Nat Nat))) -> Nat -> Prop =>
  ∀ _2603 : Prod Nat (Prod Nat (Prod Nat Nat)), And (Eq (EVEN' _2603 (NUMERAL Nat.zero)) True)
  (∀ n : Nat, Eq (EVEN' _2603 (Nat.succ n)) (Not (EVEN' _2603 n))))
(@prod_mk Nat (Prod Nat (Prod Nat Nat)) _ _
  (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (Prod Nat Nat)
  _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))
   (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
   (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))))) := by
  unfold EVEN
  epsilon_align_total

@[simp]
def ODD := @Odd Nat _

instance ODD_decidable (n : Nat) [h : Decidable (Odd n)] : Decidable (ODD n) := h

theorem ODD_def : Eq ODD (@Classical.epsilon ((Prod Nat (Prod Nat Nat)) -> Nat -> Prop) _
(fun ODD' : (Prod Nat (Prod Nat Nat)) -> Nat -> Prop => ∀ _2607 : Prod Nat (Prod Nat Nat), And
  (Eq (ODD' _2607 (NUMERAL Nat.zero)) False)
  (∀ n : Nat, Eq (ODD' _2607 (Nat.succ n)) (Not (ODD' _2607 n))))
(@prod_mk Nat (Prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
  (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
  (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))))) := by
  unfold ODD
  epsilon_align_total

/-!
# well founded alignment
-/

def WF {α : Type*} [Nonempty α] := @WellFounded α

theorem well_founded_induction {α : Type*} {r : α → α → Prop} (hwf : WellFounded r) : ∀ P:α  -> Prop,
    (∀ x:α , (∀ y:α , r y x -> P y) -> P x) -> ∀ a:α, P a := by
  induction hwf
  expose_names
  exact fun P a a_1 ↦ WellFounded.fixF a a_1 (h a_1)

theorem WF_def {A : Type*} [Nonempty A] : Eq (@WF A _) (fun _6923 : A -> A -> Prop => ∀ P : A -> Prop, (∃ x : A, P x) -> ∃ x : A, And (P x) (∀ y : A, (_6923 y x) -> Not (P y))) := by
  funext R;
  apply Eq.propIntro
  · intros h P h_ex
    obtain ⟨a,h_Pa⟩ := h_ex
    rewrite [← @Classical.not_not (∃ x, P x ∧ ∀ (y : A), R y x → ¬P y)]
    intro goal
    cases (Classical.propComplete (forall y: A, ¬ P y))
    · expose_names
      rw [is_True] at h_1
      have h_1 := h_1 a
      contradiction
    · expose_names
      rw [is_False] at h_1
      apply h_1
      apply well_founded_induction h
      intros x h_2 h_Px
      apply goal
      exact ⟨x,⟨h_Px, h_2⟩⟩
  · intro h
    unfold WF
    cases (Classical.propComplete (∀ a : A, Acc R a))
    · rename _ => h_t
      rw[is_True] at h_t
      exact WellFounded.intro h_t
    · rename _ => h_f
      rw[is_False] at h_f
      apply False.elim
      simp only [not_forall] at h_f
      have h_aux := h _ h_f
      obtain ⟨x,h_x⟩ := h_aux
      obtain ⟨h_l, h_r⟩ := h_x
      apply h_l
      apply Acc.intro
      intros y h_Ryx
      rw [← @Classical.not_not (Acc R y)]
      apply h_r
      exact h_Ryx

/-!
# Measure alignment
-/

/-- A measure is a function to Nat that creates wf order by its inverse image -/
noncomputable def MEASURE {A : Type*} [Nonempty A] : (A -> Nat) -> A -> A -> Prop := fun _8094 : A -> Nat => fun x : A => fun y : A => Nat.lt (_8094 x) (_8094 y)
theorem MEASURE_def {A : Type*} [Nonempty A] : Eq (@MEASURE A _) (fun _8094 : A -> Nat => fun x : A => fun y : A => Nat.lt (_8094 x) (_8094 y)) := Eq.refl (@MEASURE A _)

/-!
# NUMPAIR
-/

/--
A bijection between `Nat²` and `Nat\{0}`.

`NUMPAIR(x,y) := (2^x)·(2y+1)`
-/
def NUMPAIR : Nat -> Nat -> Nat := fun _17487 : Nat => fun _17488 : Nat => Nat.mul (Nat.pow (NUMERAL (BIT0 (BIT1 Nat.zero))) _17487) (Nat.add (Nat.mul (NUMERAL (BIT0 (BIT1 Nat.zero))) _17488) (NUMERAL (BIT1 Nat.zero)))

theorem NUMPAIR_def : Eq (fun x y => (2 ^ x * (2 * y + 1))) (fun _17487 : Nat => fun _17488 : Nat => Nat.mul (Nat.pow (NUMERAL (BIT0 (BIT1 Nat.zero))) _17487) (Nat.add (Nat.mul (NUMERAL (BIT0 (BIT1 Nat.zero))) _17488) (NUMERAL (BIT1 Nat.zero)))) := Eq.refl NUMPAIR

theorem NUMPAIR_def_def x y : NUMPAIR x y = (2 ^ x * (2 * y + 1)) := rfl

theorem NUMPAIR_INJ1 : ∀ x1 y1 x2 y2 : Nat, (NUMPAIR x1 y1 = NUMPAIR x2 y2) → (x1 = x2 ∧ y1 = y2) := by
  intros x1 y1 x2 y2 h
  delta NUMPAIR NUMERAL BIT0 BIT1 at h
  simp +arith only [Nat.zero_eq, add_zero, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd, Nat.pow_eq,
    Nat.mul_eq, Nat.add_eq] at h
  obtain ⟨_, _⟩ := Classical.em (x1 < x2)
  · apply False.elim
    have h_aux := (congrArg (fun x => x / (2 ^ x1)) h)
    revert h_aux
    simp +arith only [Nat.pow_succ, ne_eq, Nat.pow_eq_zero, Nat.mul_assoc, OfNat.ofNat_ne_zero, false_and, not_false_eq_true, mul_div_cancel_left₀]
    lia
  · expose_names ; simp_all only [Nat.succ_eq_add_one, Nat.le_eq, Order.add_one_le_iff]
    have h_m := Nat.exists_eq_add_of_le h_1
    obtain ⟨k, h_add⟩ := h_m
    have h_aux := (congrArg (fun x => x / (2 ^ x1)) h)
    revert h_aux
    subst h_add
    simp +arith only [Nat.pow_add, ne_eq, Nat.pow_eq_zero, Nat.mul_assoc, OfNat.ofNat_ne_zero, false_and, not_false_eq_true, mul_div_cancel_left₀]
    lia
  · expose_names ; simp_all only [not_lt]
    obtain ⟨_,_⟩ := h_1
    · have h_aux := (congrArg (fun x => x / (2 ^ x1)) h)
      revert h_aux
      simp +arith only [ne_eq, Nat.pow_eq_zero, OfNat.ofNat_ne_zero, false_and, not_false_eq_true, mul_div_cancel_left₀]
      lia
    · expose_names ; simp_all only [Nat.le_eq, Nat.succ_eq_add_one]
      have h_m := Nat.exists_eq_add_of_le h_1
      obtain ⟨k, h_add⟩ := h_m
      have h_aux := (congrArg (fun x => x / (2 ^ x2)) h)
      revert h_aux
      subst h_add
      simp +arith only [Nat.pow_add, Nat.mul_assoc, ne_eq, Nat.pow_eq_zero, OfNat.ofNat_ne_zero, false_and, not_false_eq_true, mul_div_cancel_left₀]
      intro h_eq
      lia

theorem NUMPAIR_INJ : ∀ x1 y1 x2 y2 : Nat, (NUMPAIR x1 y1 = NUMPAIR x2 y2) = (x1 = x2 ∧ y1 = y2) := by
  intros x1 y1 x2 y2
  apply Eq.propIntro
  · exact (NUMPAIR_INJ1 x1 y1 x2 y2)
  · intro a
    simp_all only

theorem NUMPAIR_nonzero x y : NUMPAIR x y ≠ 0 := by
  unfold NUMPAIR NUMERAL BIT1 BIT0
  simp_all +arith only [Nat.zero_eq, add_zero, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd,
    Nat.pow_eq, Nat.mul_eq, Nat.add_eq, ne_eq, mul_eq_zero, Nat.pow_eq_zero, OfNat.ofNat_ne_zero,
    false_and, Nat.add_eq_zero_iff, false_or, one_ne_zero, and_false, or_self, not_false_eq_true]

/-!
# NUMFST and NUMSND. Inverse of NUMPAIR
-/

theorem INJ_INVERSE2 {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C] :
∀ P : A -> B -> C, (∀ x1 : A, ∀ y1 : B, ∀ x2 : A, ∀ y2 : B, ((P x1 y1) = (P x2 y2)) = ((x1 = x2) ∧ (y1 = y2))) -> ∃ X : C -> A, ∃ Y : C -> B, ∀ x : A, ∀ y : B, ((X (P x y)) = x) /\ ((Y (P x y)) = y) := by
  intros f h
  refine ⟨fun z => Classical.epsilon (fun x => ∃ y, f x y = z), fun z => Classical.epsilon (fun y => ∃ x, f x y = z),?_⟩
  intros a b
  constructor <;> simp only <;> symm <;> apply align_epsilon
  · exact ⟨b, by rfl⟩
  · rintro x ⟨b1, hb1⟩ ⟨b2, hb2⟩
    specialize h x b2 a b
    rw[h] at hb2
    exact hb2.left.symm
  · exact ⟨a, by rfl⟩
  · rintro x ⟨b1, hb1⟩ ⟨b2, hb2⟩
    specialize h b2 x a b
    rw[h] at hb2
    exact hb2.right.symm

def NUMFST0_pred := fun X : Nat -> Nat => ∃ Y : Nat -> Nat, ∀ x : Nat, ∀ y : Nat, ((X (NUMPAIR x y)) = x) ∧ ((Y (NUMPAIR x y)) = y)

noncomputable def NUMFST0 := Classical.epsilon NUMFST0_pred

theorem NUMFST0_NUMPAIR x y : NUMFST0 (NUMPAIR x y) = x := by
  obtain ⟨f,⟨s,h⟩⟩ := (INJ_INVERSE2 NUMPAIR NUMPAIR_INJ)
  have h_i : ∃ q, NUMFST0_pred q := ⟨f,s,by assumption⟩
  generalize Classical.epsilon_spec h_i = a
  revert a
  unfold NUMFST0_pred
  rintro ⟨s', h'⟩
  obtain ⟨j, k⟩ := (h' x y)
  assumption

def NUMSND0_pred := fun Y : Nat -> Nat => ∃ X : Nat -> Nat, ∀ x : Nat, ∀ y : Nat, ((X (NUMPAIR x y)) = x) ∧ ((Y (NUMPAIR x y)) = y)

noncomputable def NUMSND0 := Classical.epsilon NUMSND0_pred

theorem NUMSND0_NUMPAIR x y : NUMSND0 (NUMPAIR x y) = y := by
  obtain ⟨f,⟨s,h⟩⟩ := (INJ_INVERSE2 NUMPAIR NUMPAIR_INJ)
  have h_i : ∃ q, NUMSND0_pred q := ⟨s,f,by assumption⟩
  generalize Classical.epsilon_spec h_i = a
  revert a
  unfold NUMSND0_pred
  rintro ⟨s', h'⟩
  obtain ⟨j, k⟩ := (h' x y)
  assumption

noncomputable def NUMFST : Nat -> Nat :=
  @Classical.epsilon
    ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> Nat -> Nat)
    _
    (fun X : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> Nat -> Nat =>
      ∀ _17503 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))),
       ∃ Y : Nat -> Nat, ∀ x : Nat, ∀ y : Nat, And (Eq (X _17503 (NUMPAIR x y)) x) (Eq (Y (NUMPAIR x y)) y)) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))))))

theorem NUMFST_def : Eq NUMFST (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> Nat -> Nat) _ (fun X : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> Nat -> Nat => ∀ _17503 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))), ∃ Y : Nat -> Nat, ∀ x : Nat, ∀ y : Nat, And (Eq (X _17503 (NUMPAIR x y)) x) (Eq (Y (NUMPAIR x y)) y)) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))))))) := Eq.refl NUMFST

theorem NUMFST_NUMPAIR : ∀ x y, NUMFST (NUMPAIR x y) = x := by
  intros x y
  unfold NUMFST prod
  generalize (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 0))))))),
      (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 0))))))),
        (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 0))))))),
        (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 0))))))),
          (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 0))))))),
            NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 0)))))))))))) = a
  generalize     (prod_mk (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
        (prod_mk (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))
          (prod_mk (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
            (prod_mk (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
              (prod_mk (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))
                (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))))) = A
  set Q := fun X : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ ↦
        ∀ (_17503 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
          ∃ Y : ℕ → ℕ, ∀ (x y : ℕ), X _17503 (NUMPAIR x y) = x ∧ Y (NUMPAIR x y) = y
  set fst := Classical.epsilon (fun X : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ ↦
        ∀ (_17503 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
          ∃ Y : ℕ → ℕ, ∀ (x y : ℕ), X _17503 (NUMPAIR x y) = x ∧ Y (NUMPAIR x y) = y)
  have h : ∃ x, Q x := by unfold Q ; refine ⟨fun _ => NUMFST0, ?_⟩ ; simp only [forall_const] ; exists NUMSND0 ; intros x y ; rw[NUMFST0_NUMPAIR, NUMSND0_NUMPAIR] ; trivial
  have h_spec := Classical.epsilon_spec h
  change (Q fst) at h_spec
  obtain ⟨s, j⟩ := h_spec A
  obtain ⟨j1, j2⟩ := j x y
  exact j1

def NUMSND1_pred := fun Y : ℕ -> ℕ => forall x : ℕ, forall y : ℕ, ((NUMFST (NUMPAIR x y)) = x) ∧ ((Y (NUMPAIR x y)) = y)

noncomputable def NUMSND1 := Classical.epsilon NUMSND1_pred

theorem NUMSND1_NUMPAIR x y : NUMSND1 (NUMPAIR x y) = y := by
  obtain ⟨f,⟨s,h⟩⟩ := (INJ_INVERSE2 NUMPAIR NUMPAIR_INJ)
  have h_i : ∃ q, NUMSND1_pred q := ⟨s, by unfold NUMSND1_pred ; intros x' y' ; rw[NUMFST_NUMPAIR] ; obtain ⟨h1, h2⟩ := h x' y' ; simp_all only [and_self]⟩
  generalize Classical.epsilon_spec h_i = a
  revert a
  unfold NUMSND1_pred
  intro j
  obtain ⟨j1, j2⟩ := (j x y)
  assumption

noncomputable def NUMSND : Nat -> Nat := @Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> Nat -> Nat) _ (fun Y : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> Nat -> Nat => ∀ _17504 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))), ∀ x : Nat, ∀ y : Nat, And (Eq (NUMFST (NUMPAIR x y)) x) (Eq (Y _17504 (NUMPAIR x y)) y)) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))))))
theorem NUMSND_def : Eq NUMSND (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> Nat -> Nat) _ (fun Y : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> Nat -> Nat => ∀ _17504 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))), ∀ x : Nat, ∀ y : Nat, And (Eq (NUMFST (NUMPAIR x y)) x) (Eq (Y _17504 (NUMPAIR x y)) y)) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))))))) := Eq.refl NUMSND

theorem NUMSND_NUMPAIR x y : NUMSND (NUMPAIR x y) = y := by
  unfold NUMSND prod
  generalize (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 0))))))),
      (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 0))))))),
        (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 0))))))),
        (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 0))))))),
          (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 0))))))),
            NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 0)))))))))))) = a
  generalize         (prod_mk (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
        (prod_mk (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))
          (prod_mk (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
            (prod_mk (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))
              (prod_mk (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))
                (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))))))) = A
  set Q := (fun Y : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ ↦ ∀ (_17504 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (x y : ℕ), NUMFST (NUMPAIR x y) = x ∧ Y _17504 (NUMPAIR x y) = y)
  set snd := Classical.epsilon Q
  have h : ∃ x, Q x := by unfold Q ; refine ⟨fun _ => NUMSND1, ?_⟩ ; simp only [forall_const] ; intros x y ; rw[NUMFST_NUMPAIR, NUMSND1_NUMPAIR] ; trivial
  have h_spec := Classical.epsilon_spec h
  change (Q snd) at h_spec
  obtain ⟨h1, h2⟩ := h_spec A x y
  assumption

/-!
# NUMSUM
-/

/--
A bijection between Bool × Nat and Nat.

`NUMSUM(b,n) := if b then 2n+1 else 2n`
-/
noncomputable def NUMSUM : Prop -> Nat -> Nat := fun _17505 : Prop => fun _17506 : Nat => @COND Nat _ _17505 (Nat.succ (Nat.mul (NUMERAL (BIT0 (BIT1 Nat.zero))) _17506)) (Nat.mul (NUMERAL (BIT0 (BIT1 Nat.zero))) _17506)
theorem NUMSUM_def : Eq NUMSUM (fun _17505 : Prop => fun _17506 : Nat => @COND Nat _ _17505 (Nat.succ (Nat.mul (NUMERAL (BIT0 (BIT1 Nat.zero))) _17506)) (Nat.mul (NUMERAL (BIT0 (BIT1 Nat.zero))) _17506)) := Eq.refl NUMSUM
noncomputable def NUMLEFT : Nat -> Prop := @Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> Nat -> Prop) _ (fun X : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> Nat -> Prop => ∀ _17535 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))), ∃ Y : Nat -> Nat, ∀ x : Prop, ∀ y : Nat, And (Eq (X _17535 (NUMSUM x y)) x) (Eq (Y (NUMSUM x y)) y)) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))))))
theorem NUMLEFT_def : Eq NUMLEFT (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> Nat -> Prop) _ (fun X : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> Nat -> Prop => ∀ _17535 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))), ∃ Y : Nat -> Nat, ∀ x : Prop, ∀ y : Nat, And (Eq (X _17535 (NUMSUM x y)) x) (Eq (Y (NUMSUM x y)) y)) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))))))) := Eq.refl NUMLEFT
noncomputable def NUMRIGHT : Nat -> Nat := @Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> Nat -> Nat) _ (fun Y : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> Nat -> Nat => ∀ _17536 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))), ∀ x : Prop, ∀ y : Nat, And (Eq (NUMLEFT (NUMSUM x y)) x) (Eq (Y _17536 (NUMSUM x y)) y)) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))))))))
theorem NUMRIGHT_def : Eq NUMRIGHT (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> Nat -> Nat) _ (fun Y : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> Nat -> Nat => ∀ _17536 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))), ∀ x : Prop, ∀ y : Nat, And (Eq (NUMLEFT (NUMSUM x y)) x) (Eq (Y _17536 (NUMSUM x y)) y)) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))))))))) := Eq.refl NUMRIGHT

/-!
# RECSPACE alignment
-/

noncomputable def INJN {A : Type*} [Nonempty A] : Nat -> Nat -> A -> Prop := fun _17537 : Nat => fun n : Nat => fun a : A => Eq n _17537

theorem INJN_def {A : Type*} [Nonempty A] : Eq (@INJN A _) (fun _17537 : Nat => fun n : Nat => fun a : A => Eq n _17537) := Eq.refl (@INJN A _)

noncomputable def INJA {A : Type*} [Nonempty A] : A -> Nat -> A -> Prop := fun _17542 : A => fun n : Nat => fun b : A => Eq b _17542

theorem INJA_def {A : Type*} [Nonempty A] : Eq (@INJA A _) (fun _17542 : A => fun n : Nat => fun b : A => Eq b _17542) := Eq.refl (@INJA A _)

noncomputable def INJF {A : Type*} [Nonempty A] : (Nat -> Nat -> A -> Prop) -> Nat -> A -> Prop := fun _17549 : Nat -> Nat -> A -> Prop => fun n : Nat => _17549 (NUMFST n) (NUMSND n)

theorem INJF_def {A : Type*} [Nonempty A] : Eq (@INJF A _) (fun _17549 : Nat -> Nat -> A -> Prop => fun n : Nat => _17549 (NUMFST n) (NUMSND n)) := Eq.refl (@INJF A _)

noncomputable def INJP {A : Type*} [Nonempty A] : (Nat -> A -> Prop) -> (Nat -> A -> Prop) -> Nat -> A -> Prop := fun _17554 : Nat -> A -> Prop => fun _17555 : Nat -> A -> Prop => fun n : Nat => fun a : A => @COND Prop _ (NUMLEFT n) (_17554 (NUMRIGHT n) a) (_17555 (NUMRIGHT n) a)

theorem INJP_def {A : Type*} [Nonempty A] : Eq (@INJP A _) (fun _17554 : Nat -> A -> Prop => fun _17555 : Nat -> A -> Prop => fun n : Nat => fun a : A => @COND Prop _ (NUMLEFT n) (_17554 (NUMRIGHT n) a) (_17555 (NUMRIGHT n) a)) := Eq.refl (@INJP A _)

noncomputable def ZCONSTR {A : Type*} [Nonempty A] : Nat -> A -> (Nat -> Nat -> A -> Prop) -> Nat -> A -> Prop := fun _17566 : Nat => fun _17567 : A => fun _17568 : Nat -> Nat -> A -> Prop => @INJP A _ (@INJN A _ (Nat.succ _17566)) (@INJP A _ (@INJA A _ _17567) (@INJF A _ _17568))

theorem ZCONSTR_def {A : Type*} [Nonempty A] : Eq (@ZCONSTR A _) (fun _17566 : Nat => fun _17567 : A => fun _17568 : Nat -> Nat -> A -> Prop => @INJP A _ (@INJN A _ (Nat.succ _17566)) (@INJP A _ (@INJA A _ _17567) (@INJF A _ _17568))) := Eq.refl (@ZCONSTR A _)

noncomputable def ZBOT {A : Type*} [Nonempty A] : Nat -> A -> Prop := @INJP A _ (@INJN A _ (NUMERAL Nat.zero)) (@Classical.epsilon (Nat -> A -> Prop) _ (fun z : Nat -> A -> Prop => True))

theorem ZBOT_def {A : Type*} [Nonempty A] : Eq (@ZBOT A _) (@INJP A _ (@INJN A _ (NUMERAL Nat.zero)) (@Classical.epsilon (Nat -> A -> Prop) _ (fun z : Nat -> A -> Prop => True))) := Eq.refl (@ZBOT A _)

@[grind intro]
inductive _ZRECSPACE {α : Type*} [Nonempty α] : (Nat -> α -> Prop) -> Prop
| ZRECSPACE0 : _ZRECSPACE ZBOT
| ZRECSPACE1 c i r : (forall n, _ZRECSPACE (r n)) -> _ZRECSPACE (ZCONSTR c i r)

open _ZRECSPACE

def ZRECSPACE {α : Type*} [Nonempty α] := @_ZRECSPACE α _

theorem ZRECSPACE_def {A : Type*} [Nonempty A] : Eq (@ZRECSPACE A _) (fun a : Nat -> A -> Prop => ∀ ZRECSPACE' : (Nat -> A -> Prop) -> Prop, (∀ a' : Nat -> A -> Prop, (Or (Eq a' (@ZBOT A _)) (∃ c : Nat, ∃ i : A, ∃ r : Nat -> Nat -> A -> Prop, And (Eq a' (@ZCONSTR A _ c i r)) (∀ n : Nat, ZRECSPACE' (r n)))) -> ZRECSPACE' a') -> ZRECSPACE' a) := by
  unfold ZRECSPACE
  ind_align

def recspace := fun (α : Type*) [Nonempty α] => SUBTYPE (@ZRECSPACE0 α _)

instance (α : Type*) [Nonempty α] : Nonempty (recspace α) := instNonemptySUBTYPE (@ZRECSPACE0 α _)

def _dest_rec {α : Type*} [Nonempty α] : (recspace α) -> Nat -> α -> Prop :=
  fun A => dest _ A

noncomputable def _mk_rec {α : Type*} [Nonempty α] : (Nat -> α -> Prop) -> recspace α :=
  fun A => mk _ A

noncomputable def BOTTOM {A : Type*} [Nonempty A] : recspace A := @_mk_rec A _ (@ZBOT A _)

theorem BOTTOM_def {A : Type*} [Nonempty A] : Eq (@BOTTOM A _) (@_mk_rec A _ (@ZBOT A _)) := Eq.refl (@BOTTOM A _)

noncomputable def CONSTR {A : Type*} [Nonempty A] : Nat -> A -> (Nat -> recspace A) -> recspace A := fun _17591 : Nat => fun _17592 : A => fun _17593 : Nat -> recspace A => @_mk_rec A _ (@ZCONSTR A _ _17591 _17592 (fun n : Nat => @_dest_rec A _ (_17593 n)))

theorem CONSTR_def {A : Type*} [Nonempty A] : Eq (@CONSTR A _) (fun _17591 : Nat => fun _17592 : A => fun _17593 : Nat -> recspace A => @_mk_rec A _ (@ZCONSTR A _ _17591 _17592 (fun n : Nat => @_dest_rec A _ (_17593 n)))) := Eq.refl (@CONSTR A _)

theorem axiom_9 : ∀ {A : Type*} [Nonempty A] (a : recspace A), Eq (@_mk_rec A _ (@_dest_rec A _ a)) a := by
  intros α _ a
  apply mk_dest

theorem axiom_10 : ∀ {A : Type*} [Nonempty A] (r : Nat -> A -> Prop), Eq (@ZRECSPACE A _ r) (Eq (@_dest_rec A _ (@_mk_rec A _ r)) r) := by
  intros α _ r
  apply dest_mk

theorem NUMSUM_INJ (b1 : Prop) (x1 : Nat) (b2 : Prop) (x2 : Nat) : (NUMSUM b1 x1 = NUMSUM b2 x2) = (b1 = b2 ∧ x1 = x2) := by
  apply Eq.propIntro <;> unfold NUMSUM NUMERAL BIT0 BIT1 <;>
  simp_all +arith only [eq_iff_iff, Nat.zero_eq, Nat.succ_eq_add_one, Nat.mul_eq, implies_true]; intro h ; cases (Classical.propComplete b1) <;> cases (Classical.propComplete b2) <;> expose_names
  · rewrite[h_1, h_2, COND_True] at h
    rw[COND_True] at h
    exact ⟨by grind,
          by simp only [Nat.add_right_cancel_iff, mul_eq_mul_left_iff,
              Nat.add_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, and_false, or_false] at h ; exact h⟩
  · rewrite[h_1, h_2, COND_True] at h
    rw[COND_False] at h
    exact ⟨by apply False.elim ; grind, by apply False.elim ; grind⟩
  · rewrite[h_1, h_2, COND_True] at h
    rw[COND_False] at h
    exact ⟨by apply False.elim ; grind, by apply False.elim ; grind⟩
  · rewrite[h_1, h_2, COND_False] at h
    rw[COND_False] at h
    exact ⟨by grind,
          by simp only [mul_eq_mul_left_iff, Nat.add_eq_zero_iff, mul_eq_zero,
          OfNat.ofNat_ne_zero, false_or, and_false, or_false] at h ; exact h⟩

theorem NUMLEFT_NUMSUM : ∀ b x, NUMLEFT (NUMSUM b x) = b := by
  intros b x
  let P : ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> Nat -> Prop) → Prop :=
    fun X => ∀ _17535 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))),
      ∃ Y : Nat -> Nat, ∀ x : Prop, ∀ y : Nat,
        And (Eq (X _17535 (NUMSUM x y)) x) (Eq (Y (NUMSUM x y)) y)
  have hP : ∃ X, P X := by
    refine ⟨fun _ n => Classical.epsilon (fun b' => ∃ x', NUMSUM b' x' = n), ?_⟩
    intro _
    refine ⟨fun n => Classical.epsilon (fun x' => ∃ b', NUMSUM b' x' = n), ?_⟩
    intros b x
    refine ⟨?_, ?_⟩
    · have h_ex : ∃ b', ∃ x', NUMSUM b' x' = NUMSUM b x := ⟨b, x, rfl⟩
      obtain ⟨x', h_eq⟩ := Classical.epsilon_spec h_ex
      exact ((Iff.of_eq (NUMSUM_INJ _ _ _ _)).1 h_eq).1
    · have h_ex : ∃ x', ∃ b', NUMSUM b' x' = NUMSUM b x := ⟨x, b, rfl⟩
      obtain ⟨b', h_eq⟩ := Classical.epsilon_spec h_ex
      exact ((Iff.of_eq (NUMSUM_INJ _ _ _ _)).1 h_eq).2
  have h_NUMLEFT : P (Classical.epsilon P) := Classical.epsilon_spec hP
  obtain ⟨_Y, hY⟩ := h_NUMLEFT _
  exact (hY b x).1

theorem NUMRIGHT_NUMSUM : ∀ b x, NUMRIGHT (NUMSUM b x) = x := by
  intros b x
  let P : ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> Nat -> Nat) → Prop :=
    fun Y => ∀ _17536 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))),
      ∀ x : Prop, ∀ y : Nat,
        And (Eq (NUMLEFT (NUMSUM x y)) x) (Eq (Y _17536 (NUMSUM x y)) y)
  have hP : ∃ Y, P Y := by
    refine ⟨fun _ n => Classical.epsilon (fun x' => ∃ b', NUMSUM b' x' = n), ?_⟩
    intros _ b x
    refine ⟨NUMLEFT_NUMSUM b x, ?_⟩
    have h_ex : ∃ x', ∃ b', NUMSUM b' x' = NUMSUM b x := ⟨x, b, rfl⟩
    obtain ⟨b', h_eq⟩ := Classical.epsilon_spec h_ex
    exact ((Iff.of_eq (NUMSUM_INJ _ _ _ _)).1 h_eq).2
  have h_NUMRIGHT : P (Classical.epsilon P) := Classical.epsilon_spec hP
  exact (h_NUMRIGHT _ b x).2

theorem INJN_INJ {A : Type*} [Nonempty A] : ∀ n1 n2 : Nat, ((@INJN A _ n1) = (@INJN A _ n2)) = (n1 = n2) := by
  intros n1 n2
  apply Eq.propIntro <;> intro h
  · unfold INJN at h
    have h_1 := congrArg (fun f => f n1) h
    have h_2 := congrArg (fun f => f (Nonempty.some (inferInstance))) h_1
    simp only [eq_iff_iff, true_iff] at h_2
    exact h_2
  · rw[h]

theorem INJA_INJ {A : Type*} [Nonempty A] : ∀ (a1 a2 : A), ((@INJA A _ a1) = (@INJA A _ a2)) = (a1 = a2) := by
  intros a1 a2
  apply Eq.propIntro <;> intro h
  · unfold INJA at h
    have h_1 := congrArg (fun f => f 0 a1) h
    simp only [eq_iff_iff, true_iff] at h_1
    exact h_1
  · rw[h]

theorem INJF_INJ {A : Type*} [Nonempty A] :
    ∀ f1 f2 : Nat → Nat → A → Prop,
      (@INJF A _ f1 = @INJF A _ f2) = (f1 = f2) := by
  intro f1 f2; apply Eq.propIntro
  · intro e; funext x y a
    have h := congrFun (congrFun e (NUMPAIR x y)) a
    simp only [INJF] at h
    rw[NUMFST_NUMPAIR, NUMSND_NUMPAIR] at h
    exact h
  · intro e; subst e; rfl

theorem INJP_INJ {A : Type*} [Nonempty A] :
    ∀ f1 f1' f2 f2' : Nat → A → Prop,
      (@INJP A _ f1 f2 = @INJP A _ f1' f2') = (f1 = f1' ∧ f2 = f2') := by
  intro f1 f1' f2 f2'; apply Eq.propIntro
  · intro e; constructor
    · funext x a
      have h := congrFun (congrFun e (NUMSUM True x)) a
      simp only [INJP] at h
      rw [NUMLEFT_NUMSUM, NUMRIGHT_NUMSUM, COND_True, COND_True] at h
      exact h
    · funext x a
      have h := congrFun (congrFun e (NUMSUM False x)) a
      simp only [INJP] at h
      rw [NUMLEFT_NUMSUM, NUMRIGHT_NUMSUM, COND_False, COND_False] at h
      exact h
  · intro ⟨e1, e2⟩; subst e1; subst e2; rfl

theorem ZCONSTR_INJ {A : Type*} [Nonempty A]
    {c1 c2 : Nat} {i1 i2 : A} {r1 r2 : Nat → Nat → A → Prop} :
    @ZCONSTR A _ c1 i1 r1 = ZCONSTR c2 i2 r2 → c1 = c2 ∧ i1 = i2 ∧ r1 = r2 := by
  unfold ZCONSTR; intro e
  rw [INJP_INJ] at e; obtain ⟨e1, e2⟩ := e
  rw [INJN_INJ] at e1
  rw [INJP_INJ] at e2; obtain ⟨e2a, e3⟩ := e2
  rw [INJA_INJ] at e2a; rw [INJF_INJ] at e3
  exact ⟨Nat.succ_injective e1, e2a, e3⟩

theorem MK_REC_INJ {A : Type*} [Nonempty A] :
    ∀ x y : Nat → A → Prop,
      @_mk_rec A _ x = @_mk_rec A _ y →
      (@ZRECSPACE A _ x ∧ @ZRECSPACE A _ y) → x = y := by
  intro x y e ⟨hx, hy⟩
  rw [axiom_10] at hx; rw [axiom_10] at hy
  rw [← hx, ← hy]; congr 1

theorem CONSTR_INJ {A : Type*} [Nonempty A] :
    ∀ c1 : Nat, ∀ i1 : A, ∀ r1 : Nat → recspace A,
    ∀ c2 : Nat, ∀ i2 : A, ∀ r2 : Nat → recspace A,
      (@CONSTR A _ c1 i1 r1 = @CONSTR A _ c2 i2 r2) =
      (c1 = c2 ∧ i1 = i2 ∧ r1 = r2) := by
  intro c1 i1 r1 c2 i2 r2; apply Eq.propIntro
  · unfold CONSTR; intro e
    have e' := (MK_REC_INJ _ _ e)
    have h_aux := ZCONSTR c1 i1 (fun n ↦ _dest_rec (r1 n))
    have h_ZR1 : @ZRECSPACE A _ (@ZCONSTR A _ c1 i1 (fun n => @_dest_rec A _ (r1 n))) := by
      apply _ZRECSPACE.ZRECSPACE1
      intro n; exact (r1 n).property
    have h_ZR2 : @ZRECSPACE A _ (@ZCONSTR A _ c2 i2 (fun n => @_dest_rec A _ (r2 n))) := by
      apply _ZRECSPACE.ZRECSPACE1
      intro n; exact (r2 n).property
    have e' := MK_REC_INJ _ _ e ⟨h_ZR1, h_ZR2⟩
    obtain ⟨hc, hi, hr⟩ := ZCONSTR_INJ e'
    refine ⟨hc, hi, ?_⟩
    funext n
    exact Subtype.ext (congrFun hr n)
  · intro ⟨e1, e2, e3⟩; subst e1; subst e2; subst e3; rfl

theorem Nodd_double (n : Nat) : Odd (2 * n) = false := by
  simp only [Bool.false_eq_true, eq_iff_iff, iff_false,
             Nat.not_odd_iff_even, even_two, Even.mul_right]

theorem Neven_double (n : Nat) : Even (2 * n) = true := by
  simp only [even_two, Even.mul_right]

noncomputable def FNIL {A : Type*} [Nonempty A] : Nat -> A := fun _17624 : Nat => @Classical.epsilon A _ (fun x : A => True)

theorem FNIL_def {A : Type*} [Nonempty A] : Eq (@FNIL A _) (fun _17624 : Nat => @Classical.epsilon A _ (fun x : A => True)) := Eq.refl (@FNIL A _)

/-!
# CHAR Type alignment
-/

axiom CHAR : Type

axiom _mk_char : (recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))))) -> CHAR
axiom _dest_char : CHAR -> recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))))

axiom axiom_17 : ∀ (a : CHAR), Eq (_mk_char (_dest_char a)) a
axiom axiom_18 : ∀ (r : recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))))), Eq ((fun a : recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) => ∀ char' : (recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))))) -> Prop, (∀ a' : recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))), (∃ a0 : Prop, ∃ a1 : Prop, ∃ a2 : Prop, ∃ a3 : Prop, ∃ a4 : Prop, ∃ a5 : Prop, ∃ a6 : Prop, ∃ a7 : Prop, Eq a' ((fun a0' : Prop => fun a1' : Prop => fun a2' : Prop => fun a3' : Prop => fun a4' : Prop => fun a5' : Prop => fun a6' : Prop => fun a7' : Prop => @CONSTR (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) _ (NUMERAL Nat.zero) (@prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))) _ _ a0' (@prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))) _ _ a1' (@prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))) _ _ a2' (@prod_mk Prop (prod Prop (prod Prop (prod Prop Prop))) _ _ a3' (@prod_mk Prop (prod Prop (prod Prop Prop)) _ _ a4' (@prod_mk Prop (prod Prop Prop) _ _ a5' (@prod_mk Prop Prop _ _ a6' a7'))))))) (fun n : Nat => @BOTTOM (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) _)) a0 a1 a2 a3 a4 a5 a6 a7)) -> char' a') -> char' a) r) (Eq (_dest_char (_mk_char r)) r)

instance : Nonempty CHAR := ⟨_mk_char Classical.ofNonempty⟩

/-!
# SUM Type ⊕ alignment
-/

def SUM (α β : Type*) [Nonempty α] [Nonempty β] := Sum α β
@[simp] def INL {α β : Type*} [Nonempty α] [Nonempty β] := @Sum.inl α β
@[simp] def INR {α β : Type*} [Nonempty α] [Nonempty β] := @Sum.inr α β

instance {A B : Type*} [h : Nonempty A] [Nonempty B] : Nonempty (SUM A B) := ⟨INL h.some⟩

theorem SUM_equiv {A B : Type*} [Nonempty A] [Nonempty B] : SUM A B = Sum A B := rfl

noncomputable def _dest_sum : forall {A B : Type*} [Nonempty A] [Nonempty B], SUM A B -> recspace (prod A B) :=
fun p => match p with
| Sum.inl a => CONSTR (NUMERAL Nat.zero) (a, Classical.epsilon (fun _ => True)) (fun _ => BOTTOM)
| Sum.inr b => CONSTR (Nat.succ (NUMERAL Nat.zero)) (Classical.epsilon (fun _ => True) , b) (fun _ => BOTTOM)

noncomputable def _mk_sum : ∀ {α β : Type*} [Nonempty α] [Nonempty β], recspace (prod α β) -> SUM α β :=
  fun f => Classical.epsilon (fun p => f = _dest_sum p)

theorem _dest_sum_inj : forall {A B : Type*} [Nonempty A] [Nonempty B] (f g : SUM A B), _dest_sum f = _dest_sum g -> f = g := by
  intros A B _ _ f g h
  induction f <;> induction g <;> unfold _dest_sum at h <;> expose_names <;>
  simp_all only [Nat.zero_eq] <;> rw[CONSTR_INJ] at h
  · have h := congrArg (fun p => p.fst) (h.right.left) ; simp only at h
    rw[h]
  · have h_f := h.left ; simp at h_f
  · have h_f := h.left ; simp at h_f
  · have h := congrArg (fun p => p.snd) (h.right.left) ; simp only at h
    rw[h]

theorem axiom_11 : ∀ {A B : Type*} [Nonempty A] [Nonempty B] (a : SUM A B), Eq (@_mk_sum A B _ _ (@_dest_sum A B _ _ a)) a := by
  intros A B _ _ a
  unfold _mk_sum
  apply _dest_sum_inj
  symm
  apply (@Classical.epsilon_spec (SUM A B) (fun p => _dest_sum a = _dest_sum p))
  exact ⟨a, by rfl⟩

theorem axiom_12 : ∀ {A B : Type*} [Nonempty A] [Nonempty B] (r : recspace (prod A B)), Eq ((fun a : recspace (prod A B) => ∀ sum' : (recspace (prod A B)) -> Prop, (∀ a' : recspace (prod A B), (Or (∃ a'' : A, Eq a' ((fun a''' : A => @CONSTR (prod A B) _ (NUMERAL Nat.zero) (@prod_mk A B _ _ a''' (@Classical.epsilon B _ (fun v : B => True))) (fun n : Nat => @BOTTOM (prod A B) _)) a'')) (∃ a'' : B, Eq a' ((fun a''' : B => @CONSTR (prod A B) _ (Nat.succ (NUMERAL Nat.zero)) (@prod_mk A B _ _ (@Classical.epsilon A _ (fun v : A => True)) a''') (fun n : Nat => @BOTTOM (prod A B) _)) a''))) -> sum' a') -> sum' a) r) (Eq (@_dest_sum A B _ _ (@_mk_sum A B _ _ r)) r) := by
  intros A B _ _ r
  simp only [Nat.zero_eq, Nat.succ_eq_add_one]
  apply Eq.propIntro <;> intro h
  · unfold _mk_sum
    symm
    apply @Classical.epsilon_spec (SUM A B) (fun p => r = _dest_sum p)
    apply (h (fun r : recspace (prod A B) => exists x : SUM A B, r = _dest_sum x))
    intros r' h_exists
    obtain ⟨a,h_1⟩ := h_exists
    · exact ⟨INL a, h_1⟩
    · expose_names
      obtain ⟨b, h_2⟩ := h_1
      exact ⟨INR b, h_2⟩
  · intros P h_1
    unfold prod_mk at h_1
    apply h_1
    rw[← h]
    cases _mk_sum r <;> expose_names
    · left
      exact ⟨val, rfl⟩
    · right
      exact ⟨val, rfl⟩

theorem INL_def {A B : Type*} [Nonempty A] [Nonempty B] : Eq (@INL A B _ _) (fun a : A => @_mk_sum A B _ _ ((fun a' : A => @CONSTR (prod A B) _ (NUMERAL Nat.zero) (@prod_mk A B _ _ a' (@Classical.epsilon B _ (fun v : B => True))) (fun n : Nat => @BOTTOM (prod A B) _)) a)) := by
  funext a;
  unfold _mk_sum INL _dest_sum
  apply align_epsilon
  · simp only [Nat.zero_eq]
    unfold prod_mk
    rfl
  · intro S h1 _
    simp_all only [Nat.zero_eq, Nat.succ_eq_add_one]
    apply _dest_sum_inj
    unfold _dest_sum ; simp only [Nat.zero_eq, Nat.succ_eq_add_one]
    exact h1.symm

theorem INR_def {A B : Type*} [Nonempty A] [Nonempty B] : Eq (@INR A B _ _) (fun a : B => @_mk_sum A B _ _ ((fun a' : B => @CONSTR (prod A B) _ (Nat.succ (NUMERAL Nat.zero)) (@prod_mk A B _ _ (@Classical.epsilon A _ (fun v : A => True)) a') (fun n : Nat => @BOTTOM (prod A B) _)) a)) := by
  funext b;
  unfold _mk_sum INR _dest_sum
  apply align_epsilon
  · simp only [Nat.zero_eq]
    unfold prod_mk
    rfl
  · intro S h1 _
    simp_all only [Nat.zero_eq, Nat.succ_eq_add_one]
    apply _dest_sum_inj
    unfold _dest_sum ; simp only [Nat.zero_eq, Nat.succ_eq_add_one]
    exact h1.symm

noncomputable def OUTL_HOL {A B : Type*} [Nonempty A] [Nonempty B] := (@Classical.epsilon ((prod Nat (prod Nat (prod Nat Nat))) -> (SUM A B) -> A) _ (fun OUTL' :
((prod Nat (prod Nat (prod Nat Nat))) -> (SUM A B) -> A)
=> ∀ _17649 : prod Nat (prod Nat (prod Nat Nat)), ∀ x : A, Eq (OUTL' _17649 (@INL A B _ _ x)) x)
(@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))))))

noncomputable def OUTL {A B : Type*} [Nonempty A] [Nonempty B] : (SUM A B) -> A := fun S => match S with
| Sum.inl a => a
| Sum.inr b => OUTL_HOL (INR b)

open Classical in theorem OUTL_def {A B : Type*} [Nonempty A] [Nonempty B] : (@OUTL A B _ _) = (@OUTL_HOL A B _ _) := by
  unfold OUTL_HOL
  funext S
  epsilon_align_partial (fun S : SUM A B => ∃ b : B, S = INR b)

noncomputable def OUTR_HOL {A B : Type*} [Nonempty A] [Nonempty B] : (SUM A B) -> B := @Classical.epsilon ((prod Nat (prod Nat (prod Nat Nat))) -> (SUM A B) -> B) _ (fun OUTR' : (prod Nat (prod Nat (prod Nat Nat))) -> (SUM A B) -> B => ∀ _17651 : prod Nat (prod Nat (prod Nat Nat)), ∀ y : B, Eq (OUTR' _17651 (@INR A B _ _ y)) y) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))))

noncomputable def OUTR {A B : Type*} [Nonempty A] [Nonempty B] : (SUM A B) -> B := fun S => match S with
| Sum.inl a => OUTR_HOL (INL a)
| Sum.inr b => b

theorem OUTR_def {A B : Type*} [h1 : Nonempty A] [h2 : Nonempty B] : (@OUTR A B _ _) = (@OUTR_HOL A B _ _) := by
  unfold OUTR_HOL
  funext S
  epsilon_align_partial (fun S : SUM A B => ∃ a : A, S = INL a)

/-!
# Option Alignment
-/

noncomputable def _dest_option {A : Type*} [Nonempty A] : (Option A) -> recspace A := fun (o : Option A) => match o with
| none => CONSTR (NUMERAL Nat.zero) (Classical.epsilon (fun _ => True)) (fun _ => BOTTOM)
| some a => CONSTR (Nat.succ (NUMERAL Nat.zero)) a (fun _ => BOTTOM)

def _mk_option_pred {A : Type*} [Nonempty A] (r : recspace A) : Option A -> Prop := fun o => _dest_option o = r

noncomputable def _mk_option {A : Type*} [Nonempty A] : (recspace A) -> Option A := fun r => Classical.epsilon (_mk_option_pred r)

theorem _dest_option_inj {A : Type*} [Nonempty A] (o1 o2 : Option A) : _dest_option o1 = _dest_option o2 → o1 = o2 :=
  fun h => (by induction o1 <;> induction o2 <;> delta _dest_option at * <;> simp_all <;> rw [(@CONSTR_INJ A _)] at h <;> simp_all)

theorem axiom_13 : ∀ {A : Type*} [Nonempty A] (o : Option A), Eq (@_mk_option A _ (@_dest_option A _ o)) o := by
  intros A _ o
  unfold _mk_option
  have h : ∃ x : Option A, _mk_option_pred (_dest_option o) x := ⟨o, rfl⟩
  have h_ε := (Classical.epsilon_spec h)
  unfold _mk_option_pred at h_ε
  apply _dest_option_inj
  exact h_ε

def option_pred {A : Type*} [Nonempty A] (r : recspace A) :=
  ∀ option' : recspace A -> Prop,
      (∀ a' : recspace A,
       a' = CONSTR (NUMERAL Nat.zero) (Classical.epsilon (fun _ : A => True)) (fun _ : Nat => BOTTOM) ∨
       (exists a'' : A, a' = CONSTR (Nat.succ (NUMERAL Nat.zero)) a'' (fun _ : Nat => BOTTOM)) ->
       option' a') -> option' r

inductive option_ind {A : Type*} [Nonempty A] : recspace A → Prop where
| option_ind0 : option_ind (CONSTR (NUMERAL Nat.zero) (Classical.epsilon (fun _ : A => True)) (fun _ : Nat => BOTTOM))
| option_ind1 a'' : option_ind (CONSTR (Nat.succ (NUMERAL Nat.zero)) a'' (fun _ : Nat => BOTTOM))

theorem option_eq {A : Type*} [Nonempty A] : @option_pred A _ = @option_ind A _ := by
  funext r
  apply Eq.propIntro <;> intro h
  · apply h
    rintro a ⟨_,⟨a,_⟩⟩
    · exact @option_ind.option_ind0 A _
    · expose_names
      obtain ⟨a',h_2⟩ := h_1 ; subst a
      apply option_ind.option_ind1
  · induction h <;> unfold option_pred <;> intros r h <;> apply h
    · left ; rfl
    · right ; exact ⟨_, rfl⟩

theorem axiom_14 : ∀ {A : Type*} [Nonempty A] (r : recspace A), Eq ((fun a : recspace A => ∀ option' : (recspace A) -> Prop, (∀ a' : recspace A, (Or (Eq a' (@CONSTR A _ (NUMERAL Nat.zero) (@Classical.epsilon A _ (fun v : A => True)) (fun n : Nat => @BOTTOM A _))) (∃ a'' : A, Eq a' ((fun a''' : A => @CONSTR A _ (Nat.succ (NUMERAL Nat.zero)) a''' (fun n : Nat => @BOTTOM A _)) a''))) -> option' a') -> option' a) r) (Eq (@_dest_option A _ (@_mk_option A _ r)) r) := by
  intros A _ r
  have lma_aux : (option_pred r) = ((@_dest_option A _ (@_mk_option A _ r)) = r) := by
    apply Eq.propIntro <;> intro h
    · apply (@Classical.epsilon_spec _ (_mk_option_pred r))
      rw[option_eq] at h ; induction h
      · exact ⟨none, rfl⟩
      · exact ⟨some _, rfl⟩
    · rw[← h]
      intros P h_1
      apply h_1
      cases _mk_option r
      · left ; rfl
      · right ; exact ⟨_, rfl⟩
  exact lma_aux

def NONE {A : Type*} [Nonempty A] := @none A

@[simp]
theorem NONE_none {A : Type*} [Nonempty A] : @NONE A _ = @none A := rfl

theorem NONE_def {A : Type*} [Nonempty A] : Eq (@none A) (@_mk_option A _ (@CONSTR A _ (NUMERAL Nat.zero) (@Classical.epsilon A _ (fun v : A => True)) (fun n : Nat => @BOTTOM A _))) := by
  rw[← axiom_13 none] ; rfl

def SOME {A : Type*} [Nonempty A] := @some A

@[simp]
theorem SOME_some {A : Type*} [Nonempty A] : @SOME A _ = @some A := rfl

theorem SOME_def {A : Type*} [Nonempty A] : Eq (@some A) (fun a : A => @_mk_option A _ ((fun a' : A => @CONSTR A _ (Nat.succ (NUMERAL Nat.zero)) a' (fun n : Nat => @BOTTOM A _)) a)) := by
  funext a ; rw[← axiom_13 (@some A a)] ; rfl

/-!
# List alignment
-/

def FCONS {A : Type*} [Nonempty A] (a : A) (f : Nat -> A) (n : Nat) : A := @Nat.rec (fun _ => A) a (fun m _ => f m) n

theorem FCONS_def {A : Type*} [Nonempty A] : Eq (@FCONS A _) (@Classical.epsilon ((Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat)))) -> A -> (Nat -> A) -> Nat -> A) _ (fun FCONS' : (Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat)))) -> A -> (Nat -> A) -> Nat -> A => ∀ _17623 : Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat))), And (∀ a : A, ∀ f : Nat -> A, Eq (FCONS' _17623 a f (NUMERAL Nat.zero)) a) (∀ a : A, ∀ f : Nat -> A, ∀ n : Nat, Eq (FCONS' _17623 a f (Nat.succ n)) (f n))) (@prod_mk Nat (Prod Nat (Prod Nat (Prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (Prod Nat (Prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (Prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))))) := by
  unfold FCONS
  epsilon_elim
  · intro b ; constructor <;> intros a f <;> simp_all only [implies_true, NUMERAL, Nat.zero_eq, Nat.rec_zero]
  · intros P _ h2
    simp_all only [Nat.zero_eq, implies_true, Prod.forall, Nat.succ_eq_add_one]
    ext b a f n
    obtain ⟨h_l, h_r⟩ := (h2 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)
    specialize h_l a f
    specialize h_r a f n
    induction n <;> simp_all only
    · simp_all only [NUMERAL, Nat.rec_zero, implies_true, and_self]

noncomputable def _dest_list {A : Type*} [Nonempty A] (l : List A) : recspace A :=
  match l with
  | List.nil => CONSTR (NUMERAL Nat.zero) (Classical.epsilon (fun _ => True)) (fun _ => BOTTOM)
  | List.cons a l => CONSTR (Nat.succ (NUMERAL Nat.zero)) a (FCONS (_dest_list l) (fun _ => BOTTOM))

theorem FCONS_inj_0 {A : Type*} [Nonempty A] (a : A) (f : Nat → A) : FCONS a f (NUMERAL Nat.zero) = a := rfl

theorem _dest_list_inj {A : Type*} [Nonempty A] (l1 l2 : List A) : _dest_list l1 = _dest_list l2 → l1 = l2 := by
  intro h
  induction l1 generalizing l2 <;> induction l2 <;> unfold _dest_list at h <;>
  rw[CONSTR_INJ] at h <;> obtain ⟨h_l,⟨h_rl,h_rr⟩⟩ := h <;>
  simp_all only [List.nil_eq,
    Nat.zero_eq, Nat.succ_eq_add_one, Nat.left_eq_add, one_ne_zero]
  · symm ; simp_all only [Nat.add_eq_left, one_ne_zero]
  · expose_names ; simp only [List.cons.injEq, true_and]
    apply tail_ih
    rw[← FCONS_inj_0 (_dest_list tail), ← FCONS_inj_0 (_dest_list tail_1), h_rr]

def _mk_list_pred {A : Type*} [Nonempty A] (r : recspace A) : List A -> Prop :=
  fun l => _dest_list l = r

noncomputable def _mk_list {A : Type*} [Nonempty A] (r : recspace A) : List A := @Classical.epsilon (List A) _ (_mk_list_pred r)

theorem axiom_15 : ∀ {A : Type*} [Nonempty A] (a : List A), Eq (@_mk_list A _ (@_dest_list A _ a)) a := by
  intros A _ a
  unfold _mk_list
  symm
  apply align_epsilon
  · rfl
  · intros x h_a h_x
    unfold _mk_list_pred at *
    exact _dest_list_inj _ _ (Eq.trans h_a h_x.symm)

def list_pred {A : Type*} [Nonempty A] (r : recspace A) :=
∀ list' : (recspace A) -> Prop, (∀ a' : recspace A, (Or (Eq a' (@CONSTR A _ (NUMERAL Nat.zero) (@Classical.epsilon A _ (fun v : A => True)) (fun n : Nat => @BOTTOM A _))) (∃ a0 : A, ∃ a1 : recspace A, And (Eq a' ((fun a0' : A => fun a1' : recspace A => @CONSTR A _ (Nat.succ (NUMERAL Nat.zero)) a0' (@FCONS (recspace A) _ a1' (fun n : Nat => @BOTTOM A _))) a0 a1)) (list' a1))) -> list' a') -> list' r

inductive list_ind {A : Type*} [Nonempty A] : recspace A → Prop where
| list_ind0 : list_ind (CONSTR (NUMERAL Nat.zero) (Classical.epsilon (fun _ : A => True)) (fun _ : Nat => BOTTOM))
| list_ind1 h t : list_ind (CONSTR (NUMERAL Nat.zero).succ h (FCONS (_dest_list t) (fun _ : Nat => BOTTOM)))

theorem list_pred_eq_ind {A : Type*} [Nonempty A] : @list_pred A _ = list_ind := by
  funext r
  apply Eq.propIntro <;> intro h
  · unfold list_pred at h ; apply h
    intros r' h1 ; rcases h1
    · rename_i h1 ; rw[h1] ; exact list_ind.list_ind0
    · rename_i h1 ; obtain ⟨head, tail, ⟨h_l,h_r⟩⟩ := h1
      simp_all only [Nat.zero_eq, Nat.succ_eq_add_one, forall_eq_or_imp, forall_exists_index, and_imp] ; cases h_r
      · have h_nil : _dest_list [] = (CONSTR (NUMERAL Nat.zero) (Classical.epsilon fun x ↦ True) fun x ↦ @BOTTOM A _) := rfl
        rw[← h_nil] ; exact list_ind.list_ind1 head []
      · expose_names
        have h_cons : _dest_list (h_1::t) = (@CONSTR A _ (NUMERAL Nat.zero).succ h_1 (@FCONS (recspace A) _ (@_dest_list A _ t) fun x ↦ @BOTTOM A _)) := rfl
        rw[← h_cons] ; exact list_ind.list_ind1 head (h_1 :: t)
  · unfold list_pred ; intros l' h' ; apply h' ; induction h
    · left ; rfl
    · rename_i head tail ; right ; exists head ; exists (_dest_list tail) ; constructor
      · rfl
      · apply h' ; induction tail
        · left ; rfl
        · right ; rename_i hd' tl' tail_ih ; exists hd' ; exists (_dest_list tl') ; exact ⟨rfl, by apply h' ; exact tail_ih⟩

theorem axiom_16' : ∀ {A : Type*} [Nonempty A] (r : recspace A), list_pred r = ((@_dest_list A _ (@_mk_list A _ r)) = r) := by
  intros A _ r
  apply Eq.propIntro <;> intro h
  · unfold _mk_list ; apply @Classical.epsilon_spec _ (_mk_list_pred r)
    rw[list_pred_eq_ind] at h ; induction h
    · exact ⟨[],rfl⟩
    · expose_names ; exact ⟨h::t , rfl⟩
  · rw[← h] ; unfold list_pred ; intros P h1 ; apply h1
    cases _mk_list r <;> simp_all only [Nat.zero_eq, Nat.succ_eq_add_one, forall_eq_or_imp,
      forall_exists_index, and_imp]
    · left ; rfl
    · right ; expose_names
      exists head ; exists (_dest_list tail) ; constructor
      · rfl
      · obtain ⟨h_l, h_r⟩ := h1
        have h_r := h_r r head (_dest_list tail) ; induction tail
        · exact h_l
        · rename_i h_r_1 head_1 tail tail_ih
          simp_all only [implies_true, forall_const]
          apply h_r_1
          · rfl
          · simp_all only

theorem axiom_16 : ∀ {A : Type*} [Nonempty A] (r : recspace A), Eq ((fun a : recspace A => ∀ list' : (recspace A) -> Prop, (∀ a' : recspace A, (Or (Eq a' (@CONSTR A _ (NUMERAL Nat.zero) (@Classical.epsilon A _ (fun v : A => True)) (fun n : Nat => @BOTTOM A _))) (exists a0 : A, exists a1 : recspace A, And (Eq a' ((fun a0' : A => fun a1' : recspace A => @CONSTR A _ (Nat.succ (NUMERAL Nat.zero)) a0' (@FCONS (recspace A) _ a1' (fun n : Nat => @BOTTOM A _))) a0 a1)) (list' a1))) -> list' a') -> list' a) r) (Eq (@_dest_list A _ (@_mk_list A _ r)) r) := by exact axiom_16'

noncomputable def NIL {A : Type*} [Nonempty A] : List A := @List.nil A

theorem NIL_def {A : Type*} [Nonempty A] : Eq (@List.nil A) (@_mk_list A _ (@CONSTR A _ (NUMERAL Nat.zero) (@Classical.epsilon A _ (fun v : A => True)) (fun n : Nat => @BOTTOM A _))) := by
  unfold _mk_list
  apply align_epsilon
  · unfold _mk_list_pred _dest_list ; rfl
  · intro x h1 h2 ; unfold _mk_list_pred at h1 h2
    exact _dest_list_inj _ _ (Eq.trans h1 h2.symm)

def CONS {A : Type*} [Nonempty A] := @List.cons A

theorem CONS_def {A : Type*} [Nonempty A] : Eq (@CONS A _) (fun a0 : A => fun a1 : List A => @_mk_list A _ ((fun a0' : A => fun a1' : recspace A => @CONSTR A _ (Nat.succ (NUMERAL Nat.zero)) a0' (@FCONS (recspace A) _ a1' (fun n : Nat => @BOTTOM A _))) a0 (@_dest_list A _ a1))) := by
  funext a l
  unfold _mk_list
  apply align_epsilon
  · unfold _mk_list_pred  ; rfl
  · intro x h1 h2 ; unfold _mk_list_pred at h1 h2
    exact _dest_list_inj _ _ (Eq.trans h1 h2.symm)

noncomputable def ISO {A B : Type*} [Nonempty A] [Nonempty B] : (A -> B) -> (B -> A) -> Prop := fun _17732 : A -> B => fun _17733 : B -> A => And (∀ x : B, Eq (_17732 (_17733 x)) x) (∀ y : A, Eq (_17733 (_17732 y)) y)
theorem ISO_def {A B : Type*} [Nonempty A] [Nonempty B] : Eq (@ISO A B _ _) (fun _17732 : A -> B => fun _17733 : B -> A => And (∀ x : B, Eq (_17732 (_17733 x)) x) (∀ y : A, Eq (_17733 (_17732 y)) y)) := Eq.refl (@ISO A B _ _)

noncomputable def GEQ {A : Type*} [Nonempty A] := @Eq A
theorem GEQ_def {A : Type*} [Nonempty A] : Eq (@GEQ A _) (fun a : A => fun b : A => Eq a b) := by rfl

def APPEND {A : Type*} [Nonempty A] : (List A) -> (List A) -> List A := List.append

theorem APPEND_def {A : Type*} [Nonempty A] : Eq (@APPEND A _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> (List A) -> (List A) -> List A) _ (fun APPEND' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> (List A) -> (List A) -> List A => ∀ _18098 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))), And (∀ l : List A, Eq (APPEND' _18098 (@NIL A _) l) l) (∀ h : A, ∀ t : List A, ∀ l : List A, Eq (APPEND' _18098 (@List.cons A h t) l) (@List.cons A h (APPEND' _18098 t l)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))))))) := by
  unfold APPEND NIL
  epsilon_align_total

def REVERSE {A : Type*} [Nonempty A] : (List A) -> List A := @List.reverse A

theorem REVERSE_def {A : Type*} [Nonempty A] : Eq (@REVERSE A _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (List A) -> List A) _ (fun REVERSE' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (List A) -> List A => ∀ _18102 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))), And (Eq (REVERSE' _18102 (@NIL A _)) (@NIL A _)) (∀ l : List A, ∀ x : A, Eq (REVERSE' _18102 (@List.cons A x l)) (@APPEND A _ (REVERSE' _18102 l) (@List.cons A x (@NIL A _))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))))))))) := by
  unfold REVERSE
  epsilon_align_total

noncomputable def LENGTH {A : Type*} [Nonempty A] : (List A) -> Nat := @List.length A
theorem LENGTH_def {A : Type*} [Nonempty A] : Eq (@LENGTH A _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> (List A) -> Nat) _ (fun LENGTH' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> (List A) -> Nat => ∀ _18106 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))), And (Eq (LENGTH' _18106 (@NIL A _)) (NUMERAL Nat.zero)) (∀ h : A, ∀ t : List A, Eq (LENGTH' _18106 (@List.cons A h t)) (Nat.succ (LENGTH' _18106 t)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))))))) := by
  unfold LENGTH
  epsilon_align_total

def MAP {A B : Type*} [Nonempty A] [Nonempty B] : (A -> B) -> (List A) -> List B := @List.map A B

theorem MAP_def {A B : Type*} [Nonempty A] [Nonempty B] : Eq (@MAP A B _ _) (@Classical.epsilon ((prod Nat (prod Nat Nat)) -> (A -> B) -> (List A) -> List B) _ (fun MAP' : (prod Nat (prod Nat Nat)) -> (A -> B) -> (List A) -> List B => ∀ _18113 : prod Nat (prod Nat Nat), And (∀ f : A -> B, Eq (MAP' _18113 f (@NIL A _)) (@NIL B _)) (∀ f : A -> B, ∀ h : A, ∀ t : List A, Eq (MAP' _18113 f (@List.cons A h t)) (@List.cons B (f h) (MAP' _18113 f t)))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))) := by
  unfold MAP
  epsilon_align_total

def BUTLAST {A : Type*} [Nonempty A] : (List A) -> List A := List.dropLast

theorem BUTLAST_def {A : Type*} [Nonempty A] : Eq (@BUTLAST A _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (List A) -> List A) _ (fun BUTLAST' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (List A) -> List A => ∀ _18121 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))), And (Eq (BUTLAST' _18121 (@NIL A _)) (@NIL A _)) (∀ h : A, ∀ t : List A, Eq (BUTLAST' _18121 (@List.cons A h t)) (@COND (List A) _ (Eq t (@NIL A _)) (@NIL A _) (@List.cons A h (BUTLAST' _18121 t))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))))))) := by
  unfold BUTLAST
  epsilon_elim
  · intro B'
    simp_all only
    apply And.intro
    · rfl
    · intro h t
      simp only [COND]
      cases t
      · simp ; rfl
      · rename_i h' t'
        simp only [List.dropLast_cons_cons, right_eq_ite_iff]
        intro H ; contradiction
  · intros f hQ hQf
    funext B' l
    specialize hQ B'
    specialize hQf B'
    induction l
    · have hQ := hQ.1
      have hQf := hQf.1
      unfold NIL at hQf hQ
      lia
    · rename_i h t ih
      have hQ := hQ.2 h t
      have hQf := hQf.2 h t
      rw[ih] at hQ
      lia

noncomputable def HD_HOL {A : Type*} [Nonempty A] : (List A) -> A := @Classical.epsilon ((prod Nat Nat) -> (List A) -> A) _ (fun HD' : (prod Nat Nat) -> (List A) -> A => ∀ _18090 : prod Nat Nat, ∀ t : List A, ∀ h : A, Eq (HD' _18090 (@List.cons A h t)) h) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))

noncomputable def HD {A : Type*} [Nonempty A] (l : List A) : A :=
List.headD l (HD_HOL [])

theorem HD_def {A : Type*} [Nonempty A] : (@HD A _) = (@HD_HOL A _) := by
  unfold HD_HOL
  funext l
  epsilon_align_partial (fun l : List A => l = [])

noncomputable def TL_HOL {A : Type*} [Nonempty A] := @Classical.epsilon ((prod Nat Nat) -> (List A) -> List A) _ (fun TL' : (prod Nat Nat) -> (List A) -> List A => ∀ _18094 : prod Nat Nat, ∀ h : A, ∀ t : List A, Eq (TL' _18094 (@List.cons A h t)) t) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))

noncomputable def TL {A : Type*} [Nonempty A] : List A → List A := fun l =>
match l with
| [] => @TL_HOL A _ l
| hd :: t => List.tail (hd :: t)

theorem TL_def {A : Type*} [Nonempty A] : Eq (@TL A _) (@TL_HOL A _) := by
  unfold TL_HOL
  funext l
  epsilon_align_partial (fun l : List A => l = [])

noncomputable def LAST_HOL {A : Type*} [Nonempty A] : (List A) -> A := @Classical.epsilon ((prod Nat (prod Nat (prod Nat Nat))) -> (List A) -> A) _ (fun LAST' : (prod Nat (prod Nat (prod Nat Nat))) -> (List A) -> A => ∀ _18117 : prod Nat (prod Nat (prod Nat Nat)), ∀ h : A, ∀ t : List A, Eq (LAST' _18117 (@List.cons A h t)) (@COND A _ (Eq t (@NIL A _)) h (LAST' _18117 t))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))))

noncomputable def LAST {A : Type*} [Nonempty A] (l : List A) : A :=
List.getLastD l (LAST_HOL [])

theorem LAST_def {A : Type*} [Nonempty A] : (@LAST A _) = (@LAST_HOL A _) := by
  unfold LAST_HOL
  funext l
  epsilon_align_partial (fun l : List A => l = [])

def REPLICATE {A : Type*} [Nonempty A] : Nat -> A -> List A := List.replicate

theorem REPLICATE_def {A : Type*} [Nonempty A] : Eq (@REPLICATE A _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))))) -> Nat -> A -> List A) _ (fun REPLICATE' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))))) -> Nat -> A -> List A => ∀ _18125 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))), And (∀ x : A, Eq (REPLICATE' _18125 (NUMERAL Nat.zero) x) (@NIL A _)) (∀ n : Nat, ∀ x : A, Eq (REPLICATE' _18125 (Nat.succ n) x) (@List.cons A x (REPLICATE' _18125 n x)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))))))))))) := by
  unfold REPLICATE NIL
  epsilon_align_total

noncomputable def NULL {A : Type*} [Nonempty A] : (List A) -> Prop := fun l => l.isEmpty

theorem NULL_def {A : Type*} [Nonempty A] : Eq (@NULL A _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat Nat))) -> (List A) -> Prop) _ (fun NULL' : (prod Nat (prod Nat (prod Nat Nat))) -> (List A) -> Prop => ∀ _18129 : prod Nat (prod Nat (prod Nat Nat)), And (Eq (NULL' _18129 (@NIL A _)) True) (∀ h : A, ∀ t : List A, Eq (NULL' _18129 (@List.cons A h t)) False)) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))))) := by
  unfold NULL
  epsilon_align_total

open Classical in noncomputable def ALL {A : Type*} [Nonempty A] : (A -> Prop) -> (List A) -> Prop := fun P l => l.all P

theorem ALL_def {A : Type*} [Nonempty A] : Eq (@ALL A _) (@Classical.epsilon ((prod Nat (prod Nat Nat)) -> (A -> Prop) -> (List A) -> Prop) _ (fun ALL' : (prod Nat (prod Nat Nat)) -> (A -> Prop) -> (List A) -> Prop => ∀ _18136 : prod Nat (prod Nat Nat), And (∀ P : A -> Prop, Eq (ALL' _18136 P (@NIL A _)) True) (∀ h : A, ∀ P : A -> Prop, ∀ t : List A, Eq (ALL' _18136 P (@List.cons A h t)) (And (P h) (ALL' _18136 P t)))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))))) := by
  unfold ALL NIL
  epsilon_align_total

open Classical in noncomputable def EX {A : Type*} [Nonempty A] : (A -> Prop) -> (List A) -> Prop := fun P l => l.any P
/- could be replaced by λ P l, (∃ x ∈ l, P x)
  since we are in classical logic, propositions are decidable both definitions are equivalent by `List.any_eq`.
-/

theorem EX_def {A : Type*} [Nonempty A] : Eq (@EX A _) (@Classical.epsilon ((prod Nat Nat) -> (A -> Prop) -> (List A) -> Prop) _ (fun EX' : (prod Nat Nat) -> (A -> Prop) -> (List A) -> Prop => ∀ _18143 : prod Nat Nat, And (∀ P : A -> Prop, Eq (EX' _18143 P (@NIL A _)) False) (∀ h : A, ∀ P : A -> Prop, ∀ t : List A, Eq (EX' _18143 P (@List.cons A h t)) (Or (P h) (EX' _18143 P t)))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))) := by
  unfold EX NIL
  epsilon_align_total

noncomputable def ITLIST {A B : Type*} [Nonempty A] [Nonempty B] (f : A -> B -> B) (l : List A) (b : B) : B := @List.foldr A B f b l

theorem ITLIST_def {A B : Type*} [Nonempty A] [Nonempty B] : Eq (@ITLIST A B _ _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> (A -> B -> B) -> (List A) -> B -> B) _ (fun ITLIST' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> (A -> B -> B) -> (List A) -> B -> B => ∀ _18151 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))), And (∀ f : A -> B -> B, ∀ b : B, Eq (ITLIST' _18151 f (@NIL A _) b) b) (∀ h : A, ∀ f : A -> B -> B, ∀ t : List A, ∀ b : B, Eq (ITLIST' _18151 f (@List.cons A h t) b) (f h (ITLIST' _18151 f t b)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))))))) := by
  unfold ITLIST NIL
  epsilon_align_total

noncomputable def MEM {A : Type*} [Nonempty A] : A -> (List A) -> Prop := fun a l => a ∈ l

theorem MEM_def {A : Type*} [Nonempty A] : Eq (@MEM A _) (@Classical.epsilon ((prod Nat (prod Nat Nat)) -> A -> (List A) -> Prop) _ (fun MEM' : (prod Nat (prod Nat Nat)) -> A -> (List A) -> Prop => ∀ _18158 : prod Nat (prod Nat Nat), And (∀ x : A, Eq (MEM' _18158 x (@NIL A _)) False) (∀ h : A, ∀ x : A, ∀ t : List A, Eq (MEM' _18158 x (@List.cons A h t)) (Or (Eq x h) (MEM' _18158 x t)))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero))))))))))) := by
  unfold MEM NIL
  epsilon_align_total

open Classical in def ALL2 {A B : Type*} [Nonempty A] [Nonempty B] : (A -> B -> Prop) -> (List A) -> (List B) -> Prop := fun P lA lB => lA.length = lB.length ∧ (List.zip lA lB).all (fun (a,b) => P a b)

noncomputable def ALL2_HOL {A B : Type*} [Nonempty A] [Nonempty B] : (A -> B -> Prop) -> (List A) -> (List B) -> Prop := @Classical.epsilon ((prod Nat (prod Nat (prod Nat Nat))) -> (A -> B -> Prop) -> (List A) -> (List B) -> Prop) _ (fun ALL2' : (prod Nat (prod Nat (prod Nat Nat))) -> (A -> B -> Prop) -> (List A) -> (List B) -> Prop => ∀ _18166 : prod Nat (prod Nat (prod Nat Nat)), And (∀ P : A -> B -> Prop, ∀ l2 : List B, Eq (ALL2' _18166 P (@NIL A _) l2) (Eq l2 (@NIL B _))) (∀ h1' : A, ∀ P : A -> B -> Prop, ∀ t1 : List A, ∀ l2 : List B, Eq (ALL2' _18166 P (@List.cons A h1' t1) l2) (@COND Prop _ (Eq l2 (@NIL B _)) False (And (P h1' (@HD B _ l2)) (ALL2' _18166 P t1 (@TL B _ l2)))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero))))))))))

theorem ALL2_def {A B : Type*} [Nonempty A] [Nonempty B] : (@ALL2 A B _ _) = (@ALL2_HOL  A B _ _) := by
  unfold ALL2_HOL
  epsilon_elim
  · intro r
    refine ⟨fun P l2 => ?_, fun h P t l2 => ?_⟩
    · simp [ALL2, NIL, eq_comm]
    · cases l2 with
      | nil => simp [ALL2, NIL, COND]
      | cons b tb => simp [ALL2, NIL, COND, HD, TL] ; tauto
  · intro g hA hg
    funext r P lA
    induction lA with
    | nil => funext l2 ; exact ((hA r).1 P l2).trans ((hg r).1 P l2).symm
    | cons h t ih =>
      funext l2
      rw [(hA r).2 h P t l2, (hg r).2 h P t l2, congrFun ih (TL l2)]

noncomputable def MAP2_HOL {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C] : (A -> B -> C) -> (List A) -> (List B) -> List C := @Classical.epsilon ((prod Nat (prod Nat (prod Nat Nat))) -> (A -> B -> C) -> (List A) -> (List B) -> List C) _ (fun MAP2' : (prod Nat (prod Nat (prod Nat Nat))) -> (A -> B -> C) -> (List A) -> (List B) -> List C => ∀ _18174 : prod Nat (prod Nat (prod Nat Nat)), And (∀ f : A -> B -> C, ∀ l : List B, Eq (MAP2' _18174 f (@NIL A _) l) (@NIL C _)) (∀ h1' : A, ∀ f : A -> B -> C, ∀ t1 : List A, ∀ l : List B, Eq (MAP2' _18174 f (@List.cons A h1' t1) l) (@List.cons C (f h1' (@HD B _ l)) (MAP2' _18174 f t1 (@TL B _ l))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero))))))))))

noncomputable def MAP2_Ind {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C] :
    (prod Nat (prod Nat (prod Nat Nat))) -> (A -> B -> C) -> (List A) -> (List B) -> List C :=
  fun R f lA lB => match lA with
    | [] => []
    | h :: t => f h (HD lB) :: MAP2_Ind R f t (TL lB)

open Classical in
noncomputable def MAP2 {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C] : (A -> B -> C) -> (List A) -> (List B) -> List C :=
fun f lA lB => if lA.length = lB.length then (List.zip lA lB).map (fun (a,b) => f a b)
               else MAP2_HOL f lA lB

/-- `MAP2_HOL` is forced to agree with the structurally recursive `MAP2_Ind`. -/
theorem MAP2_HOL_eq_Ind {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C] :
    ∀ (f : A -> B -> C) (lA : List A) (lB : List B),
      MAP2_HOL f lA lB = MAP2_Ind (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))))) f lA lB := by
  set P := (fun MAP2' : prod ℕ (prod ℕ (prod ℕ ℕ)) → (A -> B -> C) → List A → List B → List C ↦
    ∀ _18174 : prod ℕ (prod ℕ (prod ℕ ℕ)),
      (∀ (f : A -> B -> C) (l : List B), MAP2' _18174 f NIL l = NIL) ∧
      (∀ (h1' : A) (f : A -> B -> C) (t1 : List A) (l : List B),
        MAP2' _18174 f (h1' :: t1) l = f h1' (HD l) :: MAP2' _18174 f t1 (TL l)))
  set R := (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero))))))))))
  have spec := @Classical.epsilon_spec _ P ⟨MAP2_Ind, by
    intro _18174 ; exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
  intro f lA
  induction lA with
  | nil => intro lB ; exact (spec R).1 f lB
  | cons h t ih =>
    intro lB
    exact ((spec R).2 h f t lB).trans (congrArg (fun z => f h (HD lB) :: z) (ih (TL lB)))

/-- `MAP2_Ind` ignores its numeric tag. -/
theorem MAP2_Ind_tag_irrel {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C]
    (r r' : prod Nat (prod Nat (prod Nat Nat))) :
    ∀ (f : A -> B -> C) (lA : List A) (lB : List B), MAP2_Ind r f lA lB = MAP2_Ind r' f lA lB := by
  intro f lA
  induction lA with
  | nil => intro lB ; rfl
  | cons h t ih => intro lB ; exact congrArg (fun z => f h (HD lB) :: z) (ih (TL lB))

/-- On equal-length lists `zip`-then-`map` agrees with `MAP2_Ind`. -/
theorem map2Ind_eq {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C]
    (R : prod Nat (prod Nat (prod Nat Nat))) (f : A -> B -> C) :
    ∀ (lA : List A) (lB : List B), lA.length = lB.length →
      (List.zip lA lB).map (fun (a,b) => f a b) = MAP2_Ind R f lA lB := by
  intro lA
  induction lA with
  | nil => intro lB _ ; rfl
  | cons h t ih =>
    intro lB hlen
    cases lB with
    | nil => exact absurd hlen (by simp)
    | cons b tb =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      change (List.zip (h :: t) (b :: tb)).map _ = f h (HD (b :: tb)) :: MAP2_Ind R f t (TL (b :: tb))
      rw [List.zip_cons_cons, List.map_cons, ih tb hlen]
      rfl

theorem MAP2_def {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C] : (@MAP2 A B C _ _ _) = (@MAP2_HOL A B C _ _ _) := by
  unfold MAP2_HOL
  epsilon_elim
  · intro r
    have hM : ∀ (f : A -> B -> C) (lA : List A) (lB : List B), MAP2 f lA lB = MAP2_Ind r f lA lB := by
      intro f lA lB
      change (if lA.length = lB.length then (List.zip lA lB).map (fun (a,b) => f a b)
              else MAP2_HOL f lA lB) = _
      by_cases h : lA.length = lB.length
      · rw [if_pos h] ; exact map2Ind_eq r f lA lB h
      · rw [if_neg h]
        exact (MAP2_HOL_eq_Ind f lA lB).trans (MAP2_Ind_tag_irrel _ r f lA lB)
    refine ⟨fun f l => ?_, fun h f t l => ?_⟩
    · change MAP2 f NIL l = NIL
      rw [hM] ; rfl
    · change MAP2 f (h :: t) l = f h (HD l) :: MAP2 f t (TL l)
      rw [hM, hM] ; rfl
  · intro g hM hg
    funext r f lA
    induction lA with
    | nil => funext l ; exact ((hM r).1 f l).trans ((hg r).1 f l).symm
    | cons h t ih =>
      funext l
      rw [(hM r).2 h f t l, (hg r).2 h f t l, congrFun ih (TL l)]

noncomputable def EL_HOL {A : Type*} [Nonempty A] : Nat -> (List A) -> A := @Classical.epsilon ((prod Nat Nat) -> Nat -> (List A) -> A) _ (fun EL' : (prod Nat Nat) -> Nat -> (List A) -> A => ∀ _18178 : prod Nat Nat, And (∀ l : List A, Eq (EL' _18178 (NUMERAL Nat.zero) l) (@HD A _ l)) (∀ n : Nat, ∀ l : List A, Eq (EL' _18178 (Nat.succ n) l) (EL' _18178 n (@TL A _ l)))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))

noncomputable def EL_Ind {A : Type*} [Nonempty A] : (prod Nat Nat) -> Nat -> (List A) -> A :=
  fun R n l => match n with
    | 0 => HD l
    | Nat.succ m => EL_Ind R m (TL l)

/-- Within range, the ε-defined `EL_HOL` really is list indexing. -/
theorem EL_HOL_get {A : Type*} [Nonempty A] :
    ∀ (n : Nat) (l : List A) (h : n < l.length), EL_HOL n l = l.get ⟨n, h⟩ := by
  set P := (fun EL' : prod ℕ ℕ → ℕ → List A → A ↦ ∀ _18178 : prod ℕ ℕ,
    (∀ l : List A, EL' _18178 (NUMERAL Nat.zero) l = HD l) ∧
    (∀ (n : ℕ) (l : List A), EL' _18178 (Nat.succ n) l = EL' _18178 n (TL l)))
  set R := (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))
  have spec := @Classical.epsilon_spec _ P ⟨EL_Ind, by
    intro _18178 ; exact ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
  intro n
  induction n with
  | zero =>
    intro l h
    cases l with
    | nil => exact absurd h (by simp)
    | cons b tb => exact ((spec R).1 (b :: tb)).trans rfl
  | succ n ih =>
    intro l h
    cases l with
    | nil => exact absurd h (by simp)
    | cons b tb =>
      have h' : n < tb.length := by simp only [List.length_cons] at h ; omega
      exact ((spec R).2 n (b :: tb)).trans (ih tb h')

open Classical in
noncomputable def EL {A : Type*} [Nonempty A] : Nat -> (List A) -> A := fun n l =>
  if h : n < l.length then l.get ⟨n, h⟩ else EL_HOL n l

theorem EL_def {A : Type*} [Nonempty A] : Eq (@EL A _) (@Classical.epsilon ((prod Nat Nat) -> Nat -> (List A) -> A) _ (fun EL' : (prod Nat Nat) -> Nat -> (List A) -> A => ∀ _18178 : prod Nat Nat, And (∀ l : List A, Eq (EL' _18178 (NUMERAL Nat.zero) l) (@HD A _ l)) (∀ n : Nat, ∀ l : List A, Eq (EL' _18178 (Nat.succ n) l) (EL' _18178 n (@TL A _ l)))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))) := by
  funext n l
  change (if h : n < l.length then l.get ⟨n, h⟩ else EL_HOL n l) = EL_HOL n l
  by_cases h : n < l.length
  · rw [dif_pos h] ; exact (EL_HOL_get n l h).symm
  · rw [dif_neg h]

open Classical in noncomputable def FILTER {A : Type*} [Nonempty A] : (A -> Prop) -> (List A) -> List A := fun P l => @List.filter A P l

theorem FILTER_def {A : Type*} [Nonempty A] : Eq (@FILTER A _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> (A -> Prop) -> (List A) -> List A) _ (fun FILTER' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> (A -> Prop) -> (List A) -> List A => ∀ _18185 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))), And (∀ P : A -> Prop, Eq (FILTER' _18185 P (@NIL A _)) (@NIL A _)) (∀ h : A, ∀ P : A -> Prop, ∀ t : List A, Eq (FILTER' _18185 P (@List.cons A h t)) (@COND (List A) _ (P h) (@List.cons A h (FILTER' _18185 P t)) (FILTER' _18185 P t)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))))))) := by
  unfold FILTER
  epsilon_elim
  · intros B
    constructor
    · intros P
      unfold NIL
      simp_all only [List.filter_nil]
    · intros h P t
      simp[COND]
      by_cases hP : P h <;> simp[hP]
  · intros f hQ hQf
    funext B' P
    specialize hQ B'
    specialize hQf B'
    funext l
    induction l
    · have hQ := hQ.1 P
      have hQf := hQf.1 P
      unfold NIL at hQf hQ
      rw[hQf] ; exact hQ
    · rename_i h t ih
      have hQ := hQ.2 h P t
      have hQf := hQf.2 h P t
      rw[ih] at hQ
      rw[hQf]
      exact hQ

noncomputable def ASSOC_HOL {A B : Type*} [Nonempty A] [Nonempty B] : A -> (List (prod A B)) -> B := @Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat Nat)))) -> A -> (List (prod A B)) -> B) _ (fun ASSOC' : (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) -> A -> (List (prod A B)) -> B => ∀ _18192 : prod Nat (prod Nat (prod Nat (prod Nat Nat))), ∀ h : prod A B, ∀ a : A, ∀ t : List (prod A B), Eq (ASSOC' _18192 a (@List.cons (prod A B) h t)) (@COND B _ (Eq (@prod_fst A B _ _ h) a) (@prod_snd A B _ _ h) (ASSOC' _18192 a t))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero))))))))))))

open Classical in noncomputable def ASSOC {A B : Type*} [Nonempty A] [Nonempty B] : A -> (List (prod A B)) -> B := fun a l => match l with
| [] => ASSOC_HOL a []
| (a',b)::l' => if a = a' then b else ASSOC a l'

theorem ASSOC_def {A B : Type*} [Nonempty A] [Nonempty B] : (@ASSOC A B _ _) = (@ASSOC_HOL A B _ _) := by
  unfold ASSOC_HOL
  funext a l
  epsilon_align_partial (fun l : List (prod A B) => l = [])
  · intros r p hd t
    simp only
    by_cases h1 : (prod_fst p = hd)
    · subst h1
      unfold COND
      simp only [↓reduceIte]
      unfold ASSOC
      cases p ; unfold prod_fst ; simp only [↓reduceIte] ; rfl
    · simp only [h1]
      unfold ASSOC COND
      simp only [↓reduceIte]
      cases p ; unfold prod_fst at h1 ; simp only at h1 ; cases t <;> have h := by simpa [eq_comm] using h1
      · simp [h, ASSOC, ASSOC_HOL]
      · simp only [h, ↓reduceIte] ; rfl
  · intros f r a' l' h1 h2 h3
    specialize h1 r
    specialize h2 r
    induction l'
    · apply h3 a' [] (by rfl)
    · rename_i hd t ih
      specialize h1 hd a' t
      specialize h2 hd a' t
      simp_all only [forall_eq]

noncomputable def ITLIST2 {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C] : (A -> B -> C -> C) -> (List A) -> (List B) -> C -> C := fun f lA lB c =>
match lA with
|[] => c
|a::l => (f a (HD lB) (ITLIST2 f l (TL lB) c))

theorem ITLIST2_def {A B C : Type*} [Nonempty A] [Nonempty B] [Nonempty C] : Eq (@ITLIST2 A B C _ _ _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (A -> B -> C -> C) -> (List A) -> (List B) -> C -> C) _ (fun ITLIST2' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (A -> B -> C -> C) -> (List A) -> (List B) -> C -> C => ∀ _18201 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))), And (∀ f : A -> B -> C -> C, ∀ l2 : List B, ∀ b : C, Eq (ITLIST2' _18201 f (@NIL A _) l2 b) b) (∀ h1' : A, ∀ f : A -> B -> C -> C, ∀ t1 : List A, ∀ l2 : List B, ∀ b : C, Eq (ITLIST2' _18201 f (@List.cons A h1' t1) l2 b) (f h1' (@HD B _ l2) (ITLIST2' _18201 f t1 (@TL B _ l2) b)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))))))))) := by
  epsilon_elim
  · epsilon_align_1_total_rec_nat
  · intro g hI hg
    funext r
    specialize hI r
    specialize hg r
    funext f lA
    induction lA
    · funext lB b ; exact ((hI).1 f lB b).trans ((hg).1 f lB b).symm
    · expose_names
      funext lB b
      rw [(hI).2 head f tail lB b, (hg).2 head f tail lB b]
      exact congrArg (fun z => f head (HD lB) z) (congrFun (congrFun tail_ih (TL lB)) b)

noncomputable def ZIP_HOL {A B : Type*} [Nonempty A] [Nonempty B] := @Classical.epsilon ((prod Nat (prod Nat Nat)) -> (List A) -> (List B) -> List (prod A B)) _ (fun ZIP' : (prod Nat (prod Nat Nat)) -> (List A) -> (List B) -> List (prod A B) => ∀ _18205 : prod Nat (prod Nat Nat), And (∀ l2 : List B, Eq (ZIP' _18205 (@NIL A _) l2) (@NIL (prod A B) _)) (∀ h1' : A, ∀ t1 : List A, ∀ l2 : List B, Eq (ZIP' _18205 (@List.cons A h1' t1) l2) (@List.cons (prod A B) (@prod_mk A B _ _ h1' (@HD B _ l2)) (ZIP' _18205 t1 (@TL B _ l2))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))

noncomputable def ZIP_Ind {A B : Type*} [Nonempty A] [Nonempty B] : ((prod Nat (prod Nat Nat)) -> (List A) -> (List B) -> List (prod A B)) := fun R lA lB => match lA with
    | [] => []
    | h::t => prod_mk h (HD lB) :: ZIP_Ind R t (TL lB)

@[simp]
theorem ZIP_HOL_empty {A B : Type*} [Nonempty A] [Nonempty B] : ∀ l : List B, ZIP_HOL (@NIL A _) l = [] := by
  intro lB
  set P := (fun ZIP' : prod ℕ (prod ℕ ℕ) → List A → List B → List (prod A B)  ↦ ∀ (_18205 : prod ℕ (prod ℕ ℕ)), (∀ (l2 : List B), ZIP' _18205 NIL l2 = NIL) ∧ ∀ (h1' : A) (t1 : List A) (l2 : List B), ZIP' _18205 (h1' :: t1) l2 = prod_mk h1' (HD l2) :: ZIP' _18205 t1 (TL l2))
  set R := (prod_mk (NUMERAL (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (prod_mk (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))
  have spec := @Classical.epsilon_spec _ P ⟨ZIP_Ind ,by
  intro _18205
  apply And.intro
  · intro l2
    rfl
  · intro h1' t1 l2
    rfl⟩
  have := (spec R).1 lB
  exact this

instance {A B : Type*} [Nonempty A] [Nonempty B] : CoeSort (List (A × B)) (List (prod A B)) := ⟨fun x => x⟩

instance {A B : Type*} [Nonempty A] [Nonempty B] : CoeSort (List (prod A B)) (List (A × B)) := ⟨fun x => x⟩

noncomputable def ZIP {A B : Type*} [Nonempty A] [Nonempty B] : (List A) -> (List B) -> List (prod A B) :=
  fun lA lB => if lA.length = lB.length then List.zip lA lB else ZIP_HOL lA lB

/-- `ZIP_HOL` is forced to agree with the structurally recursive `ZIP_Ind`. -/
theorem ZIP_HOL_eq_ZIP_Ind {A B : Type*} [Nonempty A] [Nonempty B] :
    ∀ (lA : List A) (lB : List B), ZIP_HOL lA lB = ZIP_Ind
      (prod_mk (NUMERAL (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (prod_mk (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))
      lA lB := by
  set P := (fun ZIP' : prod ℕ (prod ℕ ℕ) → List A → List B → List (prod A B)  ↦ ∀ (_18205 : prod ℕ (prod ℕ ℕ)), (∀ (l2 : List B), ZIP' _18205 NIL l2 = NIL) ∧ ∀ (h1' : A) (t1 : List A) (l2 : List B), ZIP' _18205 (h1' :: t1) l2 = prod_mk h1' (HD l2) :: ZIP' _18205 t1 (TL l2))
  set R := (prod_mk (NUMERAL (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (prod_mk (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero))))))))))
  have spec := @Classical.epsilon_spec _ P ⟨ZIP_Ind, by
    intro _18205 ; exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩⟩
  intro lA
  induction lA with
  | nil => intro lB ; exact (spec R).1 lB
  | cons h t ih =>
    intro lB
    exact ((spec R).2 h t lB).trans
      (congrArg (fun z => prod_mk h (HD lB) :: z) (ih (TL lB)))

/-- `ZIP_Ind` ignores its numeric tag. -/
theorem ZIP_Ind_tag_irrel {A B : Type*} [Nonempty A] [Nonempty B]
    (r r' : prod Nat (prod Nat Nat)) :
    ∀ (lA : List A) (lB : List B), ZIP_Ind r lA lB = ZIP_Ind r' lA lB := by
  intro lA
  induction lA with
  | nil => intro lB ; rfl
  | cons h t ih =>
    intro lB
    exact congrArg (fun z => prod_mk h (HD lB) :: z) (ih (TL lB))

/-- On equal-length lists `List.zip` satisfies the same recursion as `ZIP_Ind`. -/
theorem zipInd_eq {A B : Type*} [Nonempty A] [Nonempty B] (R : prod Nat (prod Nat Nat)) :
    ∀ (lA : List A) (lB : List B), lA.length = lB.length → List.zip lA lB = ZIP_Ind R lA lB := by
  intro lA
  induction lA with
  | nil => intro lB _ ; rfl
  | cons h t ih =>
    intro lB hlen
    cases lB with
    | nil => exact absurd hlen (by simp)
    | cons b tb =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      change List.zip (h :: t) (b :: tb) = prod_mk h (HD (b :: tb)) :: ZIP_Ind R t (TL (b :: tb))
      rw [List.zip_cons_cons, ih tb hlen]
      rfl

theorem ZIP_def {A B : Type*} [Nonempty A] [Nonempty B] : Eq (@ZIP A B _ _) (@ZIP_HOL A B _ _) := by
  unfold ZIP_HOL
  epsilon_elim
  · intro r
    have hZIP : ∀ (lA : List A) (lB : List B), ZIP lA lB = ZIP_Ind r lA lB := by
      intro lA lB
      change (if lA.length = lB.length then List.zip lA lB else ZIP_HOL lA lB) = _
      by_cases h : lA.length = lB.length
      · rw [if_pos h] ; exact zipInd_eq r lA lB h
      · rw [if_neg h]
        exact (ZIP_HOL_eq_ZIP_Ind lA lB).trans (ZIP_Ind_tag_irrel _ r lA lB)
    refine ⟨fun l2 => ?_, fun h t l2 => ?_⟩
    · change ZIP NIL l2 = NIL
      rw [hZIP] ; rfl
    · change ZIP (h :: t) l2 = prod_mk h (HD l2) :: ZIP t (TL l2)
      rw [hZIP, hZIP] ; rfl
  · intro f hZ hf
    funext r lA lB
    induction lA generalizing lB with
    | nil => exact ((hZ r).1 lB).trans ((hf r).1 lB).symm
    | cons h t ih => rw [(hZ r).2 h t lB, (hf r).2 h t lB, ih]

open Classical in noncomputable def ALLPAIRS {A B : Type*} [Nonempty A] [Nonempty B] : (A -> B -> Prop) -> (List A) -> (List B) -> Prop := fun R lA lB => lA.all (fun a => lB.all (fun b => R a b))

theorem ALLPAIRS_def {A B : Type*} [Nonempty A] [Nonempty B] : Eq (@ALLPAIRS A B _ _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> (A -> B -> Prop) -> (List A) -> (List B) -> Prop) _ (fun ALLPAIRS' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> (A -> B -> Prop) -> (List A) -> (List B) -> Prop => ∀ _18213 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))), And (∀ f : A -> B -> Prop, ∀ l : List B, Eq (ALLPAIRS' _18213 f (@NIL A _) l) True) (∀ h : A, ∀ f : A -> B -> Prop, ∀ t : List A, ∀ l : List B, Eq (ALLPAIRS' _18213 f (@List.cons A h t) l) (And (@ALL B _ (f h) l) (ALLPAIRS' _18213 f t l)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))))))))))) := by
  epsilon_elim
  · intro r
    constructor
    · simp [ALLPAIRS, NIL]
    · simp [ALLPAIRS, ALL, List.all_cons, Bool.and_eq_true]
  · intro g hA hg
    funext r f lA
    induction lA with
    | nil => funext l ; exact ((hA r).1 f l).trans ((hg r).1 f l).symm
    | cons h t ih =>
      funext l
      rw [(hA r).2 h f t l, (hg r).2 h f t l, congrFun ih l]

noncomputable def PAIRWISE {A : Type*} [Nonempty A] : (A -> A -> Prop) -> (List A) -> Prop := List.Pairwise

theorem PAIRWISE_def {A : Type*} [Nonempty A] : Eq (@PAIRWISE A _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> (A -> A -> Prop) -> (List A) -> Prop) _ (fun PAIRWISE' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> (A -> A -> Prop) -> (List A) -> Prop => ∀ _18220 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))), And (∀ r : A -> A -> Prop, Eq (PAIRWISE' _18220 r (@NIL A _)) True) (∀ h : A, ∀ r : A -> A -> Prop, ∀ t : List A, Eq (PAIRWISE' _18220 r (@List.cons A h t)) (And (@ALL A _ (r h) t) (PAIRWISE' _18220 r t)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))))))))) := by
  unfold PAIRWISE NIL ALL
  epsilon_align_total

def list_of_seq {A : Type*} [Nonempty A] : (Nat -> A) -> Nat -> List A := fun f n => let
  F : (Fin n) → A := fun i => (f i.val)
@List.ofFn A n F

theorem list_of_seq_def {A : Type*} [Nonempty A] : Eq (@list_of_seq A _) (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))))))) -> (Nat -> A) -> Nat -> List A) _ (fun list_of_seq' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))))))) -> (Nat -> A) -> Nat -> List A => ∀ _18227 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))))), And (∀ s : Nat -> A, Eq (list_of_seq' _18227 s (NUMERAL Nat.zero)) (@NIL A _)) (∀ s : Nat -> A, ∀ n : Nat, Eq (list_of_seq' _18227 s (Nat.succ n)) (@APPEND A _ (list_of_seq' _18227 s n) (@List.cons A (s n) (@NIL A _))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero))))))))))))))))))) := by
  epsilon_elim
  · intro r
    refine ⟨fun s => ?_, fun s n => ?_⟩
    · simp [list_of_seq, NIL]
    · change List.ofFn (fun i : Fin (n+1) => s i.val) = APPEND (List.ofFn (fun i : Fin n => s i.val)) (s n :: NIL)
      rw [List.ofFn_succ']
      simp [APPEND, NIL]
  · intro g hL hg
    funext r s n
    induction n with
    | zero => exact ((hL r).1 s).trans ((hg r).1 s).symm
    | succ n ih => rw [(hL r).2 s n, (hg r).2 s n, ih]

/-!
# nadd (nearly additive sequences) alignment
-/

/--
Distance between two natural numbers : `DIST(x,y)=(x-y)+(y-x)`. Note that if `x>y`, then `Nat.sub y x = 0`.
-/
@[simp]
def DIST : (prod Nat Nat) -> Nat :=
  fun p : Nat × Nat => ((p.fst) - (p.snd)) + ((p.snd) - (p.fst))

theorem DIST_def : Eq DIST (fun _23033 : prod Nat Nat => Nat.add (Nat.sub (@Prod.fst Nat Nat _23033) (@Prod.snd Nat Nat _23033)) (Nat.sub (@Prod.snd Nat Nat _23033) (@Prod.fst Nat Nat _23033))) := Eq.refl DIST

@[simp]
lemma DIST_REFL : ∀ n, DIST (n,n) = 0 :=
  by intro n ; unfold DIST ; simp only [tsub_self, add_zero]
@[simp]
lemma DIST_SYM (x y : Nat) : DIST (x,y) = DIST (y,x) := by unfold DIST ; lia
@[simp]
lemma DIST_TRIANGLE (x y z : Nat) : DIST (x,z) ≤  DIST (x,y) + DIST (y,z) := by
  unfold DIST ; lia

--is easier to express nearly additive sequences as nearly multiplicative ones
def is_nadd : (Nat -> Nat) -> Prop := fun f : Nat -> Nat =>
  ∃ B : Nat, ∀ m n : Nat, DIST ((m * (f n)),(n *(f m))) ≤ (B * (m + n))

theorem is_nadd_def : Eq is_nadd (fun _23343 : Nat -> Nat => ∃ B : Nat, ∀ m : Nat, ∀ n : Nat, Nat.le (DIST (@prod_mk Nat Nat _ _ (Nat.mul m (_23343 n)) (Nat.mul n (_23343 m)))) (Nat.mul B (Nat.add m n))) := Eq.refl is_nadd

--non-emptiness condition of is_nadd
theorem is_nadd_times (n : Nat) : is_nadd (fun x ↦ n * x) := by
  unfold is_nadd ; simp only ; exact ⟨0, fun m1 m2  => by unfold DIST ; lia⟩

/--
`{f : Nat → Nat | is_nadd f}`
-/
def nadd := SUBTYPE (is_nadd_times 0)
instance : Nonempty nadd := instNonemptySUBTYPE (is_nadd_times 0)

noncomputable def mk_nadd : (Nat -> Nat) -> nadd := mk (is_nadd_times 0)
def dest_nadd : nadd -> (Nat -> Nat) := dest (is_nadd_times 0)

@[simp]
theorem dest_nadd_fun (f : Nat → Nat) (h : is_nadd f) : dest_nadd ⟨f, h⟩ = f := by rfl

theorem axiom_19 : ∀ (a : nadd), Eq (mk_nadd (dest_nadd a)) a := mk_dest (is_nadd_times 0)
theorem axiom_20 : ∀ (r : Nat -> Nat), (is_nadd r) = ((dest_nadd (mk_nadd r)) = r) := dest_mk (is_nadd_times 0)
theorem axiom_20_aux : ∀ (r : Nat -> Nat), (is_nadd r) → ((dest_nadd (mk_nadd r)) = r) := fun r => (Iff.of_eq (axiom_20 r)).1

def nadd_eq : nadd -> nadd -> Prop :=
  fun f : nadd => fun g : nadd => ∃ B : Nat, ∀ n : Nat, DIST ((dest_nadd f n, dest_nadd g n)) ≤ B
theorem nadd_eq_def : Eq nadd_eq (fun _23362 : nadd => fun _23363 : nadd => ∃ B : Nat, ∀ n : Nat, Nat.le (DIST (@prod_mk Nat Nat _ _ (dest_nadd _23362 n) (dest_nadd _23363 n))) B) := Eq.refl nadd_eq

theorem nadd_eq_rfl (f : nadd) : nadd_eq f f := by
  unfold nadd_eq DIST ; exact ⟨0,by lia⟩

theorem nadd_eq_symm (f g : nadd) : nadd_eq f g → nadd_eq g f := by
  intro h ; unfold nadd_eq at * ;
  obtain ⟨B, hB⟩ := h ; exact ⟨B, fun n => by rw[DIST_SYM] ; exact hB n⟩

theorem nadd_eq_trans (f1 f2 f3 : nadd) : nadd_eq f1 f2 → nadd_eq f2 f3 → nadd_eq f1 f3 := by
  intros h12 h23 ; unfold nadd_eq at *
  obtain ⟨B12,hb12⟩ := h12
  obtain ⟨B23,hb23⟩ := h23
  exists B12+B23
  intros n
  specialize hb12 n
  specialize hb23 n
  have h_dt := DIST_TRIANGLE (dest_nadd f1 n) (dest_nadd f2 n) (dest_nadd f3 n)
  lia

theorem nadd_eq_rw (f1 f2 f3 : nadd) : nadd_eq f1 f2 → nadd_eq f1 f3 = nadd_eq f2 f3 := by
  intros h12
  apply Eq.propIntro <;> intros h
  · exact nadd_eq_trans f2 f1 f3 (nadd_eq_symm f1 f2 h12) h
  · exact nadd_eq_trans _ _ _ h12 h

instance : Setoid nadd where
r := nadd_eq
iseqv := ⟨nadd_eq_rfl, nadd_eq_symm _ _, nadd_eq_trans _ _ _⟩

noncomputable def nadd_of_num : Nat -> nadd := fun n : Nat => mk_nadd (fun m : Nat => n * m)
theorem nadd_of_num_def : Eq nadd_of_num (fun _23374 : Nat => mk_nadd (fun n : Nat => Nat.mul _23374 n)) := Eq.refl nadd_of_num

def nadd_le : nadd -> nadd -> Prop := fun f : nadd => fun g : nadd => ∃ B : Nat, ∀ n : Nat, (dest_nadd f n) ≤ ((dest_nadd g n) + B)
theorem nadd_le_def : Eq nadd_le (fun _23381 : nadd => fun _23382 : nadd => ∃ B : Nat, ∀ n : Nat, Nat.le (dest_nadd _23381 n) (Nat.add (dest_nadd _23382 n) B)) := Eq.refl nadd_le
instance : LE nadd := ⟨nadd_le⟩
@[refl]
theorem nadd_le_rfl (f : nadd) : nadd_le f f := ⟨0, fun n => by rfl⟩
@[trans]
theorem nadd_le_trans (f1 f2 f3 : nadd) : nadd_le f1 f2 → nadd_le f2 f3 → nadd_le f1 f3 := by
  intros h12 h23
  unfold nadd_le at *
  obtain ⟨B12,hb12⟩ := h12
  obtain ⟨B23,hb23⟩ := h23
  exists B12+B23
  intros n
  specialize hb12 n
  specialize hb23 n
  have h_dt := DIST_TRIANGLE (dest_nadd f1 n) (dest_nadd f2 n) (dest_nadd f3 n)
  lia

noncomputable def nadd_add : nadd -> nadd -> nadd := fun f : nadd => fun g: nadd => mk_nadd (fun n : Nat => (dest_nadd f n) + (dest_nadd g n))
theorem nadd_add_def : Eq nadd_add (fun _23397 : nadd => fun _23398 : nadd => mk_nadd (fun n : Nat => Nat.add (dest_nadd _23397 n) (dest_nadd _23398 n))) := Eq.refl nadd_add
noncomputable instance : Add nadd := ⟨nadd_add⟩

lemma is_nadd_add_aux (f g : Nat → Nat) : is_nadd f → is_nadd g → is_nadd (fun n => f n + g n) := by
  rintro ⟨Bf, hf⟩ ⟨Bg, hg⟩
  unfold is_nadd ; exists (Bf + Bg) ; intros m n
  specialize hf m n ; specialize hg m n
  unfold DIST at * ; simp_all +arith only ; lia

theorem is_nadd_add (f g : nadd) : is_nadd (fun n ↦ dest_nadd f n + dest_nadd g n) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  exact is_nadd_add_aux f g hf hg

@[symm]
theorem nadd_add_sym (f g : nadd) : nadd_add f g = nadd_add g f := by
  unfold nadd_add ; lia
@[simp]
theorem nadd_add_assoc (f1 f2 f3 : nadd) : nadd_add (nadd_add f1 f2) f3 = nadd_add f1 (nadd_add f2 f3) := by
  unfold nadd_add
  congr ; funext m  ; simp_all +arith only ;
  have h_a1 := (Iff.of_eq (axiom_20 (fun n ↦ dest_nadd f1 n + dest_nadd f2 n))).1
  have h_a2 := (Iff.of_eq (axiom_20 (fun n ↦ dest_nadd f2 n + dest_nadd f3 n))).1
  rw[h_a1 (is_nadd_add f1 f2), h_a2 (is_nadd_add f2 f3)]
  simp only
  lia

theorem nadd_add_of_num (n m : Nat) : nadd_of_num (n + m) = nadd_add (nadd_of_num n) (nadd_of_num m) := by
  unfold nadd_of_num nadd_add
  congr ; funext k ;
  rw[(Iff.of_eq (axiom_20 _)).1 (is_nadd_times n), (Iff.of_eq (axiom_20 _)).1 (is_nadd_times m)]
  lia

theorem nadd_add_eq_rw (f1 f2 f3 : nadd) : nadd_eq f1 f2 → nadd_eq (nadd_add f1 f3) (nadd_add f2 f3) := by
  rintro ⟨B,h⟩ ; unfold nadd_add nadd_eq at *
  rw[(Iff.of_eq (axiom_20 _)).1 (is_nadd_add f1 f3),
    (Iff.of_eq (axiom_20 _)).1 (is_nadd_add f2 f3)] ; simp only
  exists B ; intro n ; specialize h n
  unfold DIST dest_nadd dest at * ; simp_all ; lia

theorem nadd_add_proper x y p q : nadd_eq x p → nadd_eq y q → nadd_eq (nadd_add x y) (nadd_add p q) := by
  rintro ⟨Bxp, hxp⟩ ⟨Byq, hyq⟩
  unfold nadd_eq nadd_add
  rw[axiom_20_aux _ (is_nadd_add x y), axiom_20_aux _ (is_nadd_add p q)]
  simp only ; unfold dest_nadd dest DIST at * ; simp_all only
  exists (Bxp + Byq) ; intro n
  specialize hxp n
  specialize hyq n
  lia

noncomputable def nadd_mul : nadd -> nadd -> nadd := fun f : nadd => fun g : nadd => mk_nadd (fun n : Nat => dest_nadd f (dest_nadd g n))
theorem nadd_mul_def : Eq nadd_mul (fun _23411 : nadd => fun _23412 : nadd => mk_nadd (fun n : Nat => dest_nadd _23411 (dest_nadd _23412 n))) := Eq.refl nadd_mul
noncomputable instance : Mul nadd := ⟨nadd_mul⟩

noncomputable def nadd_rinv : nadd -> (Nat -> Nat) := fun f : nadd => fun n : Nat => (n * n) / (dest_nadd f n)
theorem nadd_rinv_def : Eq nadd_rinv (fun _23548 : nadd => fun n : Nat => Nat.div (Nat.mul n n) (dest_nadd _23548 n)) := Eq.refl nadd_rinv

noncomputable def nadd_inv : nadd -> nadd := fun f : nadd => @COND nadd _ (nadd_eq f (nadd_of_num (NUMERAL Nat.zero))) (nadd_of_num (NUMERAL Nat.zero)) (mk_nadd (nadd_rinv f))
theorem nadd_inv_def : Eq nadd_inv (fun _23562 : nadd => @COND nadd _ (nadd_eq _23562 (nadd_of_num (NUMERAL Nat.zero))) (nadd_of_num (NUMERAL Nat.zero)) (mk_nadd (nadd_rinv _23562))) := Eq.refl nadd_inv
noncomputable instance : Inv nadd := ⟨nadd_inv⟩

theorem nadd_add_lcancel_Eq f1 f2 f3 : nadd_add f1 f2 = nadd_add f1 f3 → f2 = f3 := by
  intro h_add
  obtain ⟨f1,h1⟩ := f1 ; obtain ⟨f2,h2⟩ := f2 ; obtain ⟨f3,h3⟩ := f3
  unfold nadd_add at h_add
  congr
  have h_a1 : is_nadd fun n ↦ dest_nadd ⟨f1, h1⟩ n + dest_nadd ⟨f2, h2⟩ n := by apply is_nadd_add
  have h_a2 : is_nadd fun n ↦ dest_nadd ⟨f1, h1⟩ n + dest_nadd ⟨f3, h3⟩ n := by apply is_nadd_add
  have h_add := mk_inj _ _ _ h_a1 h_a2 h_add ; clear h_a1 h_a2
  funext a
  have h_add := congrArg (fun f => f a) h_add ; simp only [Nat.add_left_cancel_iff] at h_add
  simp_all only
  exact h_add

theorem nadd_add_lcancel_nadd_eq f1 f2 f3 : nadd_add f1 f2 ≈ nadd_add f1 f3 → f2 ≈ f3 := by
  rintro ⟨B, h⟩
  obtain ⟨f1,h1⟩ := f1 ; obtain ⟨f2,h2⟩ := f2 ; obtain ⟨f3,h3⟩ := f3
  exists B ; intro n ; specialize h n ; revert h
  unfold nadd_add ; simp only [dest_nadd_fun]
  have h_a1 : is_nadd fun n ↦ f1 n + f2 n := by apply is_nadd_add_aux _ _ h1 h2
  have h_a2 : is_nadd fun n ↦ f1 n + f3 n := by apply is_nadd_add_aux _ _ h1 h3
  unfold dest_nadd mk_nadd
  rw[(dest_mk_aux _ _ h_a1), (dest_mk_aux _ _ h_a2)]
  unfold DIST ; lia

/-!
# hreal (non negative real numbers) alignment
hreal is the type of nearly additive (aka nearly multiplicative) sequences on the natural numbers quotiented by the equivalence relation `nadd_eq`, this type defines the positive real numbers.
For more info, see Eudoxus reals: https://ncatlab.org/nlab/show/Eudoxus+real+number
-/

def hreal := QUOTIENT nadd_eq
instance : Nonempty hreal := instNonemptyQUOTIENT nadd_eq

noncomputable def mk_hreal : (nadd -> Prop) -> hreal := mk_quotient nadd_eq
def dest_hreal : hreal -> nadd -> Prop := dest_quotient nadd_eq

theorem axiom_21 : ∀ (a : hreal), Eq (mk_hreal (dest_hreal a)) a := mk_dest_quotient nadd_eq

theorem axiom_22 : ∀ (r : nadd -> Prop), Eq ((fun s : nadd -> Prop => ∃ x : nadd, Eq s (nadd_eq x)) r) (Eq (dest_hreal (mk_hreal r)) r) := dest_mk_quotient nadd_eq
theorem axiom_22_aux : ∀ (r : nadd -> Prop), ((fun s : nadd -> Prop => ∃ x : nadd, s = (nadd_eq x)) r) → ((dest_hreal (mk_hreal r)) = r) := fun r => (Iff.of_eq (axiom_22 r)).1

noncomputable def hreal_of_num : Nat -> hreal := fun m : Nat => mk_hreal (fun u : nadd => nadd_eq (nadd_of_num m) u)

theorem hreal_of_num_def : Eq hreal_of_num (fun m : Nat => mk_hreal (fun u : nadd => nadd_eq (nadd_of_num m) u)) := Eq.refl hreal_of_num

noncomputable def hreal_add : hreal -> hreal -> hreal := fun x : hreal => fun y : hreal => mk_hreal (fun u : nadd => ∃ x' : nadd, ∃ y' : nadd, And (nadd_eq (nadd_add x' y') u) (And (dest_hreal x x') (dest_hreal y y')))

theorem hreal_add_def : Eq hreal_add (fun x : hreal => fun y : hreal => mk_hreal (fun u : nadd => ∃ x' : nadd, ∃ y' : nadd, And (nadd_eq (nadd_add x' y') u) (And (dest_hreal x x') (dest_hreal y y')))) := Eq.refl hreal_add

theorem hreal_add_of_num (n m : Nat) : hreal_of_num (n + m) = hreal_add (hreal_of_num n) (hreal_of_num m) := by
  unfold hreal_of_num hreal_add
  congr
  funext s
  apply Eq.propIntro <;> intro h
  · exists (nadd_of_num n), (nadd_of_num m)
    constructor <;> rw[nadd_add_of_num] at h
    · exact h
    · constructor
      · rw[axiom_22_aux _ ⟨nadd_of_num n, by rfl⟩] ; exact nadd_eq_rfl (nadd_of_num n)
      · rw[axiom_22_aux _ ⟨nadd_of_num m, by rfl⟩] ; exact nadd_eq_rfl (nadd_of_num m)
  · obtain ⟨x,y,⟨h_l,⟨h_rl,h_rr⟩⟩⟩ := h
    rw[axiom_22_aux _ ⟨nadd_of_num n, by rfl⟩] at h_rl
    rw[axiom_22_aux _ ⟨nadd_of_num m, by rfl⟩] at h_rr
    rw[nadd_add_of_num]
    have := nadd_add_eq_rw (nadd_of_num n) x (nadd_of_num m) h_rl
    apply nadd_eq_trans _ _ _ this ; clear this
    have h_aux := nadd_add_eq_rw (nadd_of_num m) y x h_rr
    rw[nadd_add_sym] at h_aux
    apply nadd_eq_trans _ _ _ h_aux ; rw[nadd_add_sym] ; exact h_l

@[simp]
theorem hreal_of_num_succ n : hreal_of_num (Nat.succ n) = hreal_add (hreal_of_num n) (hreal_of_num 1) := by
  simp only [Nat.succ_eq_add_one] ; exact hreal_add_of_num n 1

@[simp]
theorem hreal_add_sym p q : hreal_add p q = hreal_add q p := by
  unfold hreal_add ; congr ; funext u ;
  apply Eq.propIntro <;>
  rintro ⟨x,y,⟨h_l,⟨h_px,h_qy⟩⟩⟩ <;>
  rw[nadd_add_sym x y] at h_l <;>
  exact ⟨y,x,⟨h_l,⟨h_qy,h_px⟩⟩⟩

theorem hreal_add_of_mk_hreal p q :
  hreal_add (mk_hreal (nadd_eq p)) (mk_hreal (nadd_eq q))
  = mk_hreal (nadd_eq (nadd_add p q)) := by
  unfold hreal_add ; congr ; funext u ; apply Eq.propIntro
  · rintro ⟨x,y,⟨h_l,⟨h_1,h_2⟩⟩⟩
    unfold dest_hreal mk_hreal at h_1 h_2
    have h_aux := (Iff.of_eq (dest_mk_quotient nadd_eq (nadd_eq p))).1 (is_eq_class_of nadd_eq p)
    rw[h_aux] at h_1 ; clear h_aux
    have h_aux := (Iff.of_eq (dest_mk_quotient nadd_eq (nadd_eq q))).1 (is_eq_class_of nadd_eq q)
    rw[h_aux] at h_2 ; clear h_aux
    refine nadd_eq_trans (nadd_add p q) (nadd_add x y) u ?_ h_l
    exact nadd_add_proper _ _ _ _ h_1 h_2
  · intro h
    exists p, q
    constructor
    · exact h
    · constructor
      · have h_aux := (Iff.of_eq (dest_mk_quotient nadd_eq (nadd_eq p))).1 (is_eq_class_of nadd_eq p)
        unfold dest_hreal mk_hreal
        rw[h_aux] ; exact nadd_eq_rfl p
      · have h_aux := (Iff.of_eq (dest_mk_quotient nadd_eq (nadd_eq q))).1 (is_eq_class_of nadd_eq q)
        unfold dest_hreal mk_hreal
        rw[h_aux] ; exact nadd_eq_rfl q

@[simp]
theorem mk_hreal_nadd_eq p : mk_hreal (nadd_eq (elt_of _ p)) = p := by
  apply mk_quotient_elt_of
      (Rrefl := nadd_eq_rfl)
      (Rsymm := fun a b => propext ⟨nadd_eq_symm a b, nadd_eq_symm b a⟩)
      (Rtrans := nadd_eq_trans)

@[simp]
theorem hreal_add_assoc p q r : hreal_add (hreal_add p q) r = hreal_add p (hreal_add q r) := by
  rw [← mk_hreal_nadd_eq p, ← mk_hreal_nadd_eq q, ← mk_hreal_nadd_eq r,
      hreal_add_of_mk_hreal, hreal_add_of_mk_hreal,
      hreal_add_of_mk_hreal, hreal_add_of_mk_hreal, nadd_add_assoc]

theorem hreal_add_lcancel p q r : hreal_add p r = hreal_add q r -> p = q := by
  intro h
  rw [← mk_hreal_nadd_eq p, ← mk_hreal_nadd_eq q, ← mk_hreal_nadd_eq r,
      hreal_add_of_mk_hreal, hreal_add_of_mk_hreal] at h
  unfold mk_hreal mk_quotient at h
  have h2 := mk_inj _ _ _ (is_eq_class_of nadd_eq _) (is_eq_class_of nadd_eq _) h
  have h3 : nadd_eq (nadd_add (elt_of _ p) (elt_of _ r)) (nadd_add (elt_of _ q) (elt_of _ r)) := by
    apply eq_class_intro (Rsymm := fun a b => propext ⟨nadd_eq_symm a b, nadd_eq_symm b a⟩) (Rrefl := nadd_eq_rfl) ; exact h2
  rw [nadd_add_sym (elt_of _ p) (elt_of _ r), nadd_add_sym (elt_of _ q) (elt_of _ r)] at h3
  have h4 := nadd_add_lcancel_nadd_eq _ _ _ h3
  apply eq_class_intro_elt (Rrefl := nadd_eq_rfl) (Rsymm := fun a b => propext ⟨nadd_eq_symm a b, nadd_eq_symm b a⟩) (Rtrans := nadd_eq_trans)
  exact h4

noncomputable def hreal_mul : hreal -> hreal -> hreal := fun x : hreal => fun y : hreal => mk_hreal (fun u : nadd => ∃ x' : nadd, ∃ y' : nadd, And (nadd_eq (nadd_mul x' y') u) (And (dest_hreal x x') (dest_hreal y y')))

theorem hreal_mul_def : Eq hreal_mul (fun x : hreal => fun y : hreal => mk_hreal (fun u : nadd => ∃ x' : nadd, ∃ y' : nadd, And (nadd_eq (nadd_mul x' y') u) (And (dest_hreal x x') (dest_hreal y y')))) := Eq.refl hreal_mul
noncomputable def hreal_le : hreal -> hreal -> Prop := fun x : hreal => fun y : hreal => @Classical.epsilon Prop _ (fun u : Prop => ∃ x' : nadd, ∃ y' : nadd, And (Eq (nadd_le x' y') u) (And (dest_hreal x x') (dest_hreal y y')))
theorem hreal_le_def : Eq hreal_le (fun x : hreal => fun y : hreal => @Classical.epsilon Prop _ (fun u : Prop => ∃ x' : nadd, ∃ y' : nadd, And (Eq (nadd_le x' y') u) (And (dest_hreal x x') (dest_hreal y y')))) := Eq.refl hreal_le
noncomputable def hreal_inv : hreal -> hreal := fun x : hreal => mk_hreal (fun u : nadd => ∃ x' : nadd, And (nadd_eq (nadd_inv x') u) (dest_hreal x x'))
theorem hreal_inv_def : Eq hreal_inv (fun x : hreal => mk_hreal (fun u : nadd => ∃ x' : nadd, And (nadd_eq (nadd_inv x') u) (dest_hreal x x'))) := Eq.refl hreal_inv

/-!
# treal alignment
treal is just the product type `hreal × hreal`
-/

noncomputable def treal_of_num : Nat -> prod hreal hreal := fun _23807 : Nat => @prod_mk hreal hreal _ _ (hreal_of_num _23807) (hreal_of_num (NUMERAL Nat.zero))
theorem treal_of_num_def : Eq treal_of_num (fun _23807 : Nat => @prod_mk hreal hreal _ _ (hreal_of_num _23807) (hreal_of_num (NUMERAL Nat.zero))) := Eq.refl treal_of_num

noncomputable def treal_neg : (prod hreal hreal) -> prod hreal hreal := fun _23812 : prod hreal hreal => @prod_mk hreal hreal _ _ (@prod_snd hreal hreal _ _ _23812) (@prod_fst hreal hreal _ _ _23812)
theorem treal_neg_def : Eq treal_neg (fun _23812 : prod hreal hreal => @prod_mk hreal hreal _ _ (@prod_snd hreal hreal _ _ _23812) (@prod_fst hreal hreal _ _ _23812)) := Eq.refl treal_neg

noncomputable def treal_add : (prod hreal hreal) -> (prod hreal hreal) -> prod hreal hreal := fun _23821 : prod hreal hreal => fun _23822 : prod hreal hreal => @prod_mk hreal hreal _ _ (hreal_add (@prod_fst hreal hreal _ _ _23821) (@prod_fst hreal hreal _ _ _23822)) (hreal_add (@prod_snd hreal hreal _ _ _23821) (@prod_snd hreal hreal _ _ _23822))
theorem treal_add_def : Eq treal_add (fun _23821 : prod hreal hreal => fun _23822 : prod hreal hreal => @prod_mk hreal hreal _ _ (hreal_add (@prod_fst hreal hreal _ _ _23821) (@prod_fst hreal hreal _ _ _23822)) (hreal_add (@prod_snd hreal hreal _ _ _23821) (@prod_snd hreal hreal _ _ _23822))) := Eq.refl treal_add

theorem treal_add_of_num p q : treal_of_num (p + q) = treal_add (treal_of_num p) (treal_of_num q) := by
  unfold treal_of_num treal_add prod_mk prod_fst prod_snd
  rw [hreal_add_of_num p q]
  congr 1
  exact hreal_add_of_num 0 0

theorem treal_add_symm p q : treal_add p q = treal_add q p := by
  unfold treal_add prod_mk prod_fst prod_snd
  rw [hreal_add_sym p.1 q.1, hreal_add_sym p.2 q.2]

noncomputable instance : Add hreal := ⟨hreal_add⟩

noncomputable instance : AddCommSemigroup hreal where
  add := hreal_add
  add_assoc := hreal_add_assoc
  add_comm := hreal_add_sym

noncomputable def treal_mul : (prod hreal hreal) -> (prod hreal hreal) -> prod hreal hreal := fun _23843 : prod hreal hreal => fun _23844 : prod hreal hreal => @prod_mk hreal hreal _ _ (hreal_add (hreal_mul (@prod_fst hreal hreal _ _ _23843) (@prod_fst hreal hreal _ _ _23844)) (hreal_mul (@prod_snd hreal hreal _ _ _23843) (@prod_snd hreal hreal _ _ _23844))) (hreal_add (hreal_mul (@prod_fst hreal hreal _ _ _23843) (@prod_snd hreal hreal _ _ _23844)) (hreal_mul (@prod_snd hreal hreal _ _ _23843) (@prod_fst hreal hreal _ _ _23844)))
theorem treal_mul_def : Eq treal_mul (fun _23843 : prod hreal hreal => fun _23844 : prod hreal hreal => @prod_mk hreal hreal _ _ (hreal_add (hreal_mul (@prod_fst hreal hreal _ _ _23843) (@prod_fst hreal hreal _ _ _23844)) (hreal_mul (@prod_snd hreal hreal _ _ _23843) (@prod_snd hreal hreal _ _ _23844))) (hreal_add (hreal_mul (@prod_fst hreal hreal _ _ _23843) (@prod_snd hreal hreal _ _ _23844)) (hreal_mul (@prod_snd hreal hreal _ _ _23843) (@prod_fst hreal hreal _ _ _23844)))) := Eq.refl treal_mul

noncomputable def treal_le : (prod hreal hreal) -> (prod hreal hreal) -> Prop := fun _23865 : prod hreal hreal => fun _23866 : prod hreal hreal => hreal_le (hreal_add (@prod_fst hreal hreal _ _ _23865) (@prod_snd hreal hreal _ _ _23866)) (hreal_add (@prod_fst hreal hreal _ _ _23866) (@prod_snd hreal hreal _ _ _23865))
theorem treal_le_def : Eq treal_le (fun _23865 : prod hreal hreal => fun _23866 : prod hreal hreal => hreal_le (hreal_add (@prod_fst hreal hreal _ _ _23865) (@prod_snd hreal hreal _ _ _23866)) (hreal_add (@prod_fst hreal hreal _ _ _23866) (@prod_snd hreal hreal _ _ _23865))) := Eq.refl treal_le

noncomputable def treal_inv : (prod hreal hreal) -> prod hreal hreal := fun _23887 : prod hreal hreal => @COND (prod hreal hreal) _ (Eq (@prod_fst hreal hreal _ _ _23887) (@prod_snd hreal hreal _ _ _23887)) (@prod_mk hreal hreal _ _ (hreal_of_num (NUMERAL Nat.zero)) (hreal_of_num (NUMERAL Nat.zero))) (@COND (prod hreal hreal) _ (hreal_le (@prod_snd hreal hreal _ _ _23887) (@prod_fst hreal hreal _ _ _23887)) (@prod_mk hreal hreal _ _ (hreal_inv (@Classical.epsilon hreal _ (fun d : hreal => Eq (@prod_fst hreal hreal _ _ _23887) (hreal_add (@prod_snd hreal hreal _ _ _23887) d)))) (hreal_of_num (NUMERAL Nat.zero))) (@prod_mk hreal hreal _ _ (hreal_of_num (NUMERAL Nat.zero)) (hreal_inv (@Classical.epsilon hreal _ (fun d : hreal => Eq (@prod_snd hreal hreal _ _ _23887) (hreal_add (@prod_fst hreal hreal _ _ _23887) d))))))
theorem treal_inv_def : Eq treal_inv (fun _23887 : prod hreal hreal => @COND (prod hreal hreal) _ (Eq (@prod_fst hreal hreal _ _ _23887) (@prod_snd hreal hreal _ _ _23887)) (@prod_mk hreal hreal _ _ (hreal_of_num (NUMERAL Nat.zero)) (hreal_of_num (NUMERAL Nat.zero))) (@COND (prod hreal hreal) _ (hreal_le (@prod_snd hreal hreal _ _ _23887) (@prod_fst hreal hreal _ _ _23887)) (@prod_mk hreal hreal _ _ (hreal_inv (@Classical.epsilon hreal _ (fun d : hreal => Eq (@prod_fst hreal hreal _ _ _23887) (hreal_add (@prod_snd hreal hreal _ _ _23887) d)))) (hreal_of_num (NUMERAL Nat.zero))) (@prod_mk hreal hreal _ _ (hreal_of_num (NUMERAL Nat.zero)) (hreal_inv (@Classical.epsilon hreal _ (fun d : hreal => Eq (@prod_snd hreal hreal _ _ _23887) (hreal_add (@prod_fst hreal hreal _ _ _23887) d))))))) := Eq.refl treal_inv

noncomputable def treal_eq : (prod hreal hreal) -> (prod hreal hreal) -> Prop := fun _23896 : prod hreal hreal => fun _23897 : prod hreal hreal => Eq (hreal_add (@prod_fst hreal hreal _ _ _23896) (@prod_snd hreal hreal _ _ _23897)) (hreal_add (@prod_fst hreal hreal _ _ _23897) (@prod_snd hreal hreal _ _ _23896))
theorem treal_eq_def : Eq treal_eq (fun _23896 : prod hreal hreal => fun _23897 : prod hreal hreal => Eq (hreal_add (@prod_fst hreal hreal _ _ _23896) (@prod_snd hreal hreal _ _ _23897)) (hreal_add (@prod_fst hreal hreal _ _ _23897) (@prod_snd hreal hreal _ _ _23896))) := Eq.refl treal_eq

@[refl]
theorem treal_eq_rfl x : treal_eq x x := rfl

@[symm]
theorem treal_eq_sym x y : treal_eq x y -> treal_eq y x := by
  unfold treal_eq prod_fst prod_snd
  exact Eq.symm

@[trans]
theorem treal_eq_trans x y z : treal_eq x y -> treal_eq y z -> treal_eq x z := by
  unfold treal_eq prod_fst prod_snd
  intros xy yz
  apply hreal_add_lcancel _ _ (hreal_add y.1 y.2)
  change hreal_add x.1 z.2 + hreal_add y.1 y.2 = hreal_add z.1 x.2 + hreal_add y.1 y.2
  change x.1 + z.2 + (y.1 + y.2) = z.1 + x.2 + (y.1 + y.2)
  have xy' : x.1 + y.2 = y.1 + x.2 := xy
  have yz' : y.1 + z.2 = z.1 + y.2 := yz
  calc x.1 + z.2 + (y.1 + y.2)
      = (x.1 + y.2) + (y.1 + z.2) := by simp [add_comm, add_left_comm]
    _ = (y.1 + x.2) + (z.1 + y.2) := by rw [xy', yz']
    _ = z.1 + x.2 + (y.1 + y.2) := by simp [add_comm, add_left_comm]

instance : Setoid (prod hreal hreal) := ⟨treal_eq, ⟨treal_eq_rfl,@treal_eq_sym,@treal_eq_trans⟩⟩

/-!
# real alignment
Reals in HOL Light are defined as the Quotient type of `treal` over the relation `(x1,y1)≈(x2,y2) ↔ x1+y2 = y1+x2` where `+` is `hreal_add`
-/

def real := QUOTIENT (treal_eq)
instance : Nonempty real := instNonemptyQUOTIENT (treal_eq)

namespace real

noncomputable def mk_real : ((prod hreal hreal) → Prop) → real := mk_quotient treal_eq
def dest_real : real → (prod hreal hreal) → Prop := dest_quotient treal_eq

theorem axiom_23 : ∀ (a : real), (mk_real (dest_real a)) = a := fun a => mk_dest_quotient treal_eq a

theorem axiom_24 : ∀ (r : (prod hreal hreal) -> Prop), Eq ((fun s : (prod hreal hreal) -> Prop => ∃ x : prod hreal hreal, Eq s (treal_eq x)) r) (Eq (dest_real (mk_real r)) r) := dest_mk_quotient treal_eq

theorem axiom_24_aux : ∀ (r : (prod hreal hreal) -> Prop), ((fun s : (prod hreal hreal) -> Prop => ∃ x : prod hreal hreal, Eq s (treal_eq x)) r) → (Eq (dest_real (mk_real r)) r) := fun r => (Iff.of_eq (axiom_24 r)).1

end real

/-! ### Generated HOL Light definitions on `real` -/

namespace HolLightLean.hol_up_real_terms
open real

@[reducible]
noncomputable def real_of_num : Nat -> real := fun m : Nat => mk_real (fun u : prod hreal hreal => treal_eq (treal_of_num m) u)
theorem real_of_num_def : real_of_num = (fun m : Nat => mk_real (fun u : prod hreal hreal => treal_eq (treal_of_num m) u)) := by apply Eq.refl real_of_num
@[reducible]
noncomputable def real_neg : real -> real := fun x1 : real => mk_real (fun u : prod hreal hreal => ∃ x1' : prod hreal hreal, (treal_eq (treal_neg x1') u) ∧ (dest_real x1 x1'))
theorem real_neg_def : real_neg = (fun x1 : real => mk_real (fun u : prod hreal hreal => ∃ x1' : prod hreal hreal, (treal_eq (treal_neg x1') u) ∧ (dest_real x1 x1'))) := by apply Eq.refl real_neg
@[reducible]
noncomputable def real_add : real -> real -> real := fun x1 : real => fun y1 : real => mk_real (fun u : prod hreal hreal => ∃ x1' : prod hreal hreal, ∃ y1' : prod hreal hreal, (treal_eq (treal_add x1' y1') u) ∧ ((dest_real x1 x1') ∧ (dest_real y1 y1')))
theorem real_add_def : real_add = (fun x1 : real => fun y1 : real => mk_real (fun u : prod hreal hreal => ∃ x1' : prod hreal hreal, ∃ y1' : prod hreal hreal, (treal_eq (treal_add x1' y1') u) ∧ ((dest_real x1 x1') ∧ (dest_real y1 y1')))) := by apply Eq.refl real_add
@[reducible]
noncomputable def real_mul : real -> real -> real := fun x1 : real => fun y1 : real => mk_real (fun u : prod hreal hreal => ∃ x1' : prod hreal hreal, ∃ y1' : prod hreal hreal, (treal_eq (treal_mul x1' y1') u) ∧ ((dest_real x1 x1') ∧ (dest_real y1 y1')))
theorem real_mul_def : real_mul = (fun x1 : real => fun y1 : real => mk_real (fun u : prod hreal hreal => ∃ x1' : prod hreal hreal, ∃ y1' : prod hreal hreal, (treal_eq (treal_mul x1' y1') u) ∧ ((dest_real x1 x1') ∧ (dest_real y1 y1')))) := by apply Eq.refl real_mul
@[reducible]
noncomputable def real_le : real -> real -> Prop := fun x1 : real => fun y1 : real => @Classical.epsilon Prop _ (fun u : Prop => ∃ x1' : prod hreal hreal, ∃ y1' : prod hreal hreal, ((treal_le x1' y1') = u) ∧ ((dest_real x1 x1') ∧ (dest_real y1 y1')))
theorem real_le_def : real_le = (fun x1 : real => fun y1 : real => @Classical.epsilon Prop _ (fun u : Prop => ∃ x1' : prod hreal hreal, ∃ y1' : prod hreal hreal, ((treal_le x1' y1') = u) ∧ ((dest_real x1 x1') ∧ (dest_real y1 y1')))) := by apply Eq.refl real_le
@[reducible]
noncomputable def real_inv : real -> real := fun x : real => mk_real (fun u : prod hreal hreal => ∃ x' : prod hreal hreal, (treal_eq (treal_inv x') u) ∧ (dest_real x x'))
theorem real_inv_def : real_inv = (fun x : real => mk_real (fun u : prod hreal hreal => ∃ x' : prod hreal hreal, (treal_eq (treal_inv x') u) ∧ (dest_real x x'))) := by apply Eq.refl real_inv
@[reducible]
noncomputable def real_sub : real -> real -> real := fun _24112 : real => fun _24113 : real => real_add _24112 (real_neg _24113)
theorem real_sub_def : real_sub = (fun _24112 : real => fun _24113 : real => real_add _24112 (real_neg _24113)) := by apply Eq.refl real_sub
@[reducible]
noncomputable def real_lt : real -> real -> Prop := fun _24124 : real => fun _24125 : real => ¬ (real_le _24125 _24124)
theorem real_lt_def : real_lt = (fun _24124 : real => fun _24125 : real => ¬ (real_le _24125 _24124)) := by apply Eq.refl real_lt
@[reducible]
noncomputable def real_ge : real -> real -> Prop := fun _24136 : real => fun _24137 : real => real_le _24137 _24136
theorem real_ge_def : real_ge = (fun _24136 : real => fun _24137 : real => real_le _24137 _24136) := by apply Eq.refl real_ge
@[reducible]
noncomputable def real_gt : real -> real -> Prop := fun _24148 : real => fun _24149 : real => real_lt _24149 _24148
theorem real_gt_def : real_gt = (fun _24148 : real => fun _24149 : real => real_lt _24149 _24148) := by apply Eq.refl real_gt
@[reducible]
noncomputable def real_abs : real -> real := fun _24160 : real => @COND real _ (real_le (real_of_num (NUMERAL Nat.zero)) _24160) _24160 (real_neg _24160)
theorem real_abs_def : real_abs = (fun _24160 : real => @COND real _ (real_le (real_of_num (NUMERAL Nat.zero)) _24160) _24160 (real_neg _24160)) := by apply Eq.refl real_abs
@[reducible]
noncomputable def real_pow : real -> Nat -> real := @Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> real -> Nat -> real) _ (fun real_pow' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> real -> Nat -> real => ∀ _24171 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))), (∀ x : real, (real_pow' _24171 x (NUMERAL Nat.zero)) = (real_of_num (NUMERAL (BIT1 Nat.zero)))) ∧ (∀ x : real, ∀ n : Nat, (real_pow' _24171 x (Nat.succ n)) = (real_mul x (real_pow' _24171 x n)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))))))))))
theorem real_pow_def : real_pow = (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> real -> Nat -> real) _ (fun real_pow' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> real -> Nat -> real => ∀ _24171 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))), (∀ x : real, (real_pow' _24171 x (NUMERAL Nat.zero)) = (real_of_num (NUMERAL (BIT1 Nat.zero)))) ∧ (∀ x : real, ∀ n : Nat, (real_pow' _24171 x (Nat.succ n)) = (real_mul x (real_pow' _24171 x n)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))))))))))) := by apply Eq.refl real_pow
@[reducible]
noncomputable def real_div : real -> real -> real := fun _24172 : real => fun _24173 : real => real_mul _24172 (real_inv _24173)
theorem real_div_def : real_div = (fun _24172 : real => fun _24173 : real => real_mul _24172 (real_inv _24173)) := by apply Eq.refl real_div
@[reducible]
noncomputable def real_max : real -> real -> real := fun _24184 : real => fun _24185 : real => @COND real _ (real_le _24184 _24185) _24185 _24184
theorem real_max_def : real_max = (fun _24184 : real => fun _24185 : real => @COND real _ (real_le _24184 _24185) _24185 _24184) := by apply Eq.refl real_max
@[reducible]
noncomputable def real_min : real -> real -> real := fun _24196 : real => fun _24197 : real => @COND real _ (real_le _24196 _24197) _24196 _24197
theorem real_min_def : real_min = (fun _24196 : real => fun _24197 : real => @COND real _ (real_le _24196 _24197) _24196 _24197) := by apply Eq.refl real_min
@[reducible]
noncomputable def real_sgn : real -> real := fun _26684 : real => @COND real _ (real_lt (real_of_num (NUMERAL Nat.zero)) _26684) (real_of_num (NUMERAL (BIT1 Nat.zero))) (@COND real _ (real_lt _26684 (real_of_num (NUMERAL Nat.zero))) (real_neg (real_of_num (NUMERAL (BIT1 Nat.zero)))) (real_of_num (NUMERAL Nat.zero)))
theorem real_sgn_def : real_sgn = (fun _26684 : real => @COND real _ (real_lt (real_of_num (NUMERAL Nat.zero)) _26684) (real_of_num (NUMERAL (BIT1 Nat.zero))) (@COND real _ (real_lt _26684 (real_of_num (NUMERAL Nat.zero))) (real_neg (real_of_num (NUMERAL (BIT1 Nat.zero)))) (real_of_num (NUMERAL Nat.zero)))) := by apply Eq.refl real_sgn
@[reducible]
noncomputable def SQRT : real -> real := fun _27235 : real => @Classical.epsilon real _ (fun y : real => ((real_sgn y) = (real_sgn _27235)) ∧ ((real_pow y (NUMERAL (BIT0 (BIT1 Nat.zero)))) = (real_abs _27235)))
theorem SQRT_def : SQRT = (fun _27235 : real => @Classical.epsilon real _ (fun y : real => ((real_sgn y) = (real_sgn _27235)) ∧ ((real_pow y (NUMERAL (BIT0 (BIT1 Nat.zero)))) = (real_abs _27235)))) := by apply Eq.refl SQRT

end HolLightLean.hol_up_real_terms

/-! ### Generated HOL Light theorems on `real` used to align it with ℝ, assumed as axioms -/

namespace HolLightLean.hol_up_real_opam
open real
open HolLightLean.hol_up_real_terms

axiom thm_REAL_ADD_SYM : ∀ x : real, ∀ y : real, (real_add x y) = (real_add y x)
axiom thm_REAL_ADD_ASSOC : ∀ x : real, ∀ y : real, ∀ z : real, (real_add x (real_add y z)) = (real_add (real_add x y) z)
axiom thm_REAL_ADD_LID : ∀ x : real, (real_add (real_of_num (NUMERAL Nat.zero)) x) = x
axiom thm_REAL_ADD_LINV : ∀ x : real, (real_add (real_neg x) x) = (real_of_num (NUMERAL Nat.zero))
axiom thm_REAL_MUL_SYM : ∀ x : real, ∀ y : real, (real_mul x y) = (real_mul y x)
axiom thm_REAL_MUL_ASSOC : ∀ x : real, ∀ y : real, ∀ z : real, (real_mul x (real_mul y z)) = (real_mul (real_mul x y) z)
axiom thm_REAL_MUL_LID : ∀ x : real, (real_mul (real_of_num (NUMERAL (BIT1 Nat.zero))) x) = x
axiom thm_REAL_ADD_LDISTRIB : ∀ x : real, ∀ y : real, ∀ z : real, (real_mul x (real_add y z)) = (real_add (real_mul x y) (real_mul x z))
axiom thm_REAL_LE_REFL : ∀ x : real, real_le x x
axiom thm_REAL_LE_ANTISYM : ∀ x : real, ∀ y : real, ((real_le x y) ∧ (real_le y x)) = (x = y)
axiom thm_REAL_LE_TRANS : ∀ x : real, ∀ y : real, ∀ z : real, ((real_le x y) ∧ (real_le y z)) -> real_le x z
axiom thm_REAL_LE_TOTAL : ∀ x : real, ∀ y : real, (real_le x y) ∨ (real_le y x)
axiom thm_REAL_LE_LADD_IMP : ∀ x : real, ∀ y : real, ∀ z : real, (real_le y z) -> real_le (real_add x y) (real_add x z)
axiom thm_REAL_INV_0 : (real_inv (real_of_num (NUMERAL Nat.zero))) = (real_of_num (NUMERAL Nat.zero))
axiom thm_REAL_OF_NUM_EQ : ∀ m : Nat, ∀ n : Nat, ((real_of_num m) = (real_of_num n)) = (m = n)
axiom thm_REAL_OF_NUM_ADD : ∀ m : Nat, ∀ n : Nat, (real_add (real_of_num m) (real_of_num n)) = (real_of_num (Nat.add m n))
axiom thm_real_lt : ∀ y : real, ∀ x : real, (real_lt x y) = (¬ (real_le y x))
axiom thm_real_pow : ∀ (x : real), ((real_pow x (NUMERAL Nat.zero)) = (real_of_num (NUMERAL (BIT1 Nat.zero)))) ∧ (∀ n : Nat, (real_pow x (Nat.succ n)) = (real_mul x (real_pow x n)))
axiom thm_REAL_COMPLETE : ∀ P : real -> Prop, ((∃ x : real, P x) ∧ (∃ M : real, ∀ x : real, (P x) -> real_le x M)) -> ∃ M : real, (∀ x : real, (P x) -> real_le x M) ∧ (∀ M' : real, (∀ x : real, (P x) -> real_le x M') -> real_le M M')
axiom thm_REAL_MUL_RZERO : ∀ x : real, (real_mul x (real_of_num (NUMERAL Nat.zero))) = (real_of_num (NUMERAL Nat.zero))
axiom thm_REAL_MUL_LZERO : ∀ x : real, (real_mul (real_of_num (NUMERAL Nat.zero)) x) = (real_of_num (NUMERAL Nat.zero))
axiom thm_REAL_ADD_RID : ∀ x : real, (real_add x (real_of_num (NUMERAL Nat.zero))) = x
axiom thm_REAL_LT_IMP_LE : ∀ x : real, ∀ y : real, (real_lt x y) -> real_le x y
axiom thm_REAL_MUL_RID : ∀ x : real, (real_mul x (real_of_num (NUMERAL (BIT1 Nat.zero)))) = x
axiom thm_REAL_ADD_RDISTRIB : ∀ x : real, ∀ y : real, ∀ z : real, (real_mul (real_add x y) z) = (real_add (real_mul x z) (real_mul y z))
axiom thm_REAL_LE_01 : real_le (real_of_num (NUMERAL Nat.zero)) (real_of_num (NUMERAL (BIT1 Nat.zero)))
axiom thm_REAL_LT_LMUL : ∀ x : real, ∀ y : real, ∀ z : real, ((real_lt (real_of_num (NUMERAL Nat.zero)) x) ∧ (real_lt y z)) -> real_lt (real_mul x y) (real_mul x z)
axiom thm_REAL_LT_RMUL : ∀ x : real, ∀ y : real, ∀ z : real, ((real_lt x y) ∧ (real_lt (real_of_num (NUMERAL Nat.zero)) z)) -> real_lt (real_mul x z) (real_mul y z)
axiom thm_REAL_MUL_RINV : ∀ x : real, (¬ (x = (real_of_num (NUMERAL Nat.zero)))) -> (real_mul x (real_inv x)) = (real_of_num (NUMERAL (BIT1 Nat.zero)))

end HolLightLean.hol_up_real_opam

/-!
# Alignment of real with ℝ
-/

section RealAlign
open HolLightLean.hol_up_real_terms
open HolLightLean.hol_up_real_opam

noncomputable instance {n : Nat} : OfNat real n := ⟨real_of_num n⟩
noncomputable instance : Neg real := ⟨real_neg⟩
noncomputable instance : Add real := ⟨real_add⟩
noncomputable instance : Sub real := ⟨real_sub⟩
noncomputable instance : Mul real := ⟨real_mul⟩
noncomputable instance : Inv real := ⟨real_inv⟩
noncomputable instance : Div real := ⟨real_div⟩
noncomputable instance : Pow real Nat := ⟨real_pow⟩
noncomputable instance : LE real := ⟨real_le⟩
noncomputable instance : LT real := ⟨real_lt⟩
noncomputable instance : Max real := ⟨real_max⟩
noncomputable instance : Min real := ⟨real_min⟩

noncomputable instance instFieldReal : Field real where
  zero := 0
  one := 1
  add := real_add
  mul := real_mul
  neg := real_neg
  inv := real_inv
  add_assoc := fun a b c => (thm_REAL_ADD_ASSOC a b c).symm
  add_comm := thm_REAL_ADD_SYM
  zero_add := thm_REAL_ADD_LID
  add_zero := thm_REAL_ADD_RID
  zero_mul := thm_REAL_MUL_LZERO
  mul_zero := thm_REAL_MUL_RZERO
  mul_assoc := fun a b c => (thm_REAL_MUL_ASSOC a b c).symm
  mul_comm := thm_REAL_MUL_SYM
  mul_one := thm_REAL_MUL_RID
  one_mul := thm_REAL_MUL_LID
  mul_inv_cancel := thm_REAL_MUL_RINV
  inv_zero := thm_REAL_INV_0
  left_distrib := thm_REAL_ADD_LDISTRIB
  right_distrib := thm_REAL_ADD_RDISTRIB
  neg_add_cancel := thm_REAL_ADD_LINV
  exists_pair_ne := ⟨real_of_num 0, real_of_num 1, by intro h; rw[thm_REAL_OF_NUM_EQ 0 1] at h; lia⟩
  npow := fun n a => real_pow a n
  npow_zero := fun a => (thm_real_pow a).1
  npow_succ := fun n a => ((thm_real_pow a).2 n).trans (thm_REAL_MUL_SYM a (real_pow a n))
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _

theorem real_lt_iff_le_not_ge : ∀ a b, real_lt a b ↔ real_le a b ∧ ¬ real_le b a := by
  intros a b
  constructor
  · intro h
    have h_1 := thm_REAL_LT_IMP_LE a b h
    exact ⟨h_1, by rw[(thm_real_lt b a)] at h ; exact h⟩
  · rintro ⟨l,r⟩
    rw[(thm_real_lt b a)] ; exact r

noncomputable instance instLinearOrderReal : LinearOrder real where
  le := real_le
  lt := real_lt
  le_refl := thm_REAL_LE_REFL
  le_trans := fun a b c hab hbc => thm_REAL_LE_TRANS a b c ⟨hab, hbc⟩
  le_antisymm := fun a b hab hba => by rw[← thm_REAL_LE_ANTISYM a b] ; exact ⟨hab,hba⟩
  le_total := thm_REAL_LE_TOTAL
  lt_iff_le_not_ge := real_lt_iff_le_not_ge
  toDecidableLE := Classical.decRel _

instance instIsOrderedAddMonoidReal : IsOrderedAddMonoid real where
  add_le_add_left a b hab c := by
    have h := thm_REAL_LE_LADD_IMP c a b hab
    rewrite [(thm_REAL_ADD_SYM c a), (thm_REAL_ADD_SYM c b)] at h
    exact h

instance instContravariantClassReal :
    ContravariantClass real real (· + ·) (· ≤ ·) where
  elim a b c h := by
   simp only [add_le_add_iff_left] at * ; exact h

instance : ZeroLEOneClass real := ⟨thm_REAL_LE_01⟩

noncomputable instance instIsStrictOrderedRingReal : IsStrictOrderedRing real where
mul_lt_mul_of_pos_left := fun a ha0 b c hbc => thm_REAL_LT_LMUL a b c ⟨ha0,hbc⟩
mul_lt_mul_of_pos_right := fun a ha0 b c hbc => thm_REAL_LT_RMUL b c a ⟨hbc,ha0⟩

noncomputable def real_sup : (Set real) → real := by
  intro P
  by_cases h : ∃ x, P x
  · by_cases i : ∃ M, ∀ x, P x → x ≤ M
    · let Q : Set real :=
        fun M =>
          (∀ x : real, P x → x ≤ M) ∧
          (∀ M' : real, (∀ x : real, P x → x ≤ M') → M ≤ M')
      exact Classical.epsilon Q
    · exact 0
  · exact 0

noncomputable def real_inf : (Set real) → real := by
  intro P
  by_cases h : ∃ x, P x
  · by_cases i : ∃ m, ∀ x, P x → m ≤ x
    · let Q : Set real :=
        fun m =>
          (∀ x : real, P x → m ≤ x) ∧
          (∀ m' : real, (∀ x : real, P x → m'≤ x) → m'≤ m)
      exact Classical.epsilon Q
    · exact 0
  · exact 0

theorem real_IsLUB_pred_csSup : ∀ (s : Set real),
  s.Nonempty → BddAbove s → IsLUB s (real_sup s) := by
    intro S hS h1
    unfold IsLUB IsLeast upperBounds lowerBounds real_sup
    constructor <;>
    simp only [dite_eq_ite, Set.mem_setOf_eq] <;>
    intro r hr <;>
    have he : ∃ x, S x := hS <;>
    simp only [he] <;>
    by_cases hM : ∃ M, ∀ (x : real), S x → x ≤ M <;>
    simp only [hM] <;>
    try contradiction
    · have h_aux := @Classical.epsilon_spec _ _ (thm_REAL_COMPLETE S ⟨he, hM⟩)
      exact h_aux.1 r hr
    · have h_aux := @Classical.epsilon_spec _ _ (thm_REAL_COMPLETE S ⟨he, hM⟩)
      exact h_aux.2 r hr

def real_IsGLB_pred (S : Set real) (m : real) : Prop :=
  (∀ x, S x → m ≤ x) ∧
  ∀ m', (∀ x, S x → m' ≤ x) → m' ≤ m

def real_IsLUB_pred (S : Set real) (M : real) : Prop :=
  (∀ x, S x → x ≤ M) ∧
  ∀ M', (∀ x, S x → x ≤ M') → M ≤ M'

lemma real_IsGLB_pred_neg_iff_isLUB_pred_neg {S : Set real} {m : real}
: real_IsGLB_pred S m ↔ real_IsLUB_pred (-S) (-m) := by
    constructor
    · intro h
      rcases h with ⟨h_lb, h_greatest⟩
      constructor
      · intro x hx
        change S (-x) at hx
        have := h_lb (-x) hx
        linarith
      · intro M hM
        have hLower : ∀ x, S x → -M ≤ x := by
          intro x hx
          have := hM (-x)
          have hx' : (-S) (-x) := by
            change S (- (- x))
            simpa using hx
          have h := this hx'
          linarith
        have := h_greatest (-M) hLower
        linarith
    · intro h
      rcases h with ⟨h_ub, h_least⟩
      constructor
      · intro x hx
        have h := h_ub (-x)
        have hx' : (-S) (-x) := by
          change S (- (- x))
          simpa using hx
        have := h hx'
        linarith
      · intro m' hm'
        have hUpper : ∀ x, (-S) x → x ≤ -m' := by
          intro x hx
          change S (-x) at hx
          have := hm' (-x) hx
          linarith
        have := h_least (-m') hUpper
        linarith

theorem real_IsLUB_pred_unique {S : Set real} {a b : real} :
    real_IsLUB_pred S a → real_IsLUB_pred S b → a = b := by
      rintro ⟨ha_upper, ha_least⟩ ⟨hb_upper, hb_least⟩
      apply le_antisymm
      · exact ha_least b hb_upper
      · exact hb_least a ha_upper

theorem real_isGLB_csInf_aux : ∀ S : Set real,
  S.Nonempty → BddBelow S → IsGLB S (- real_sup (-S)) := by
    intros S hS hb
    rw[← bddAbove_neg] at hb
    rw[← isLUB_neg]
    have hnS : (-S).Nonempty := Set.Nonempty.neg hS
    apply real_IsLUB_pred_csSup (-S) hnS hb

lemma set_neg_neg : ∀ S : Set real, ∀  x : real, S x ↔ (-S) (-x) := by
  intros S x
  constructor <;> intro h
  · change S (-(-x))
    simp only [neg_neg] ; exact h
  · change S (-(-x))  at h ; simp only [neg_neg] at h ; exact h

theorem real_inf_neg_sup : ∀ (S : Set real), - (real_inf S) = real_sup (-S) := by
    intro S
    unfold real_inf real_sup
    by_cases h : (∃ x, S x)
    · simp only [h, ↓reduceDIte, dite_eq_ite]
      by_cases (∃ m, ∀ (x : real), S x → m ≤ x) <;> rename_i h1 <;>
      have h_aux1 : ∃ x, (-S) x := by apply (Set.nonempty_def).1 (Set.Nonempty.neg h)
      · have h_aux2 : ∃ M, ∀ (x : real), (-S) x → x ≤ M := by
              obtain ⟨m,h1⟩ := h1 ; exists (-m) ; intro x h' ; specialize h1 (-x) h' ; grind only
        simp only [h1, ↓reduceIte, h_aux1, h_aux2]
        apply real_IsLUB_pred_unique
        · apply (@real_IsGLB_pred_neg_iff_isLUB_pred_neg S).1
          refine Classical.epsilon_spec ?_
          exact ⟨- real_sup (-S), real_isGLB_csInf_aux S (Set.nonempty_def.2 h) h1⟩
        · refine Classical.epsilon_spec ?_
          exact ⟨real_sup (-S), real_IsLUB_pred_csSup (-S) (Set.nonempty_def.2 h_aux1) h_aux2⟩
      · have h_aux2 : ¬ ∃ M, ∀ (x : real), (-S) x → x ≤ M
        := by rintro ⟨m,h1'⟩ ;
                have : ∃ m, ∀ (x : real), S x → m ≤ x
                := ⟨-m, by intro x h' ;
                            have : (-S) (-x) :=
                              (set_neg_neg  S x).1 h' ;
                            specialize h1' (-x) this ;
                            grind⟩ ;
                contradiction
        simp[h1, h_aux1,h_aux2 ]
    · have h_neg : ¬ ∃ x, (-S) x := by rintro ⟨x',h'⟩ ;
                                        have : ∃ x, S x := ⟨-x', h'⟩ ;
                                        contradiction
      simp[h, h_neg]

theorem real_IsGLB_pred_csInf : ∀ (s : Set real),
    s.Nonempty → BddBelow s → IsGLB s (real_inf s) := by
      intros S hS hbB
      have : (real_inf S) = - real_sup (-S)
        := by
          rw[← neg_neg (real_inf S)] ;
          apply congrArg (fun a : real => - a) ;
          exact real_inf_neg_sup S
      rw[this]
      exact real_isGLB_csInf_aux S hS hbB

theorem real_csSup_of_not_bddAbove : ∀ (s : Set real),
  ¬BddAbove s → real_sup s = real_sup ∅ := by
    intros S h ; unfold real_sup ; unfold BddAbove upperBounds at h
    rw[Set.nonempty_def] at h
    by_cases hS : ∃ x, S x <;>
    change ¬ ∃ M, ∀ (x : real), S x → x ≤ M at h <;>
    simp only [hS, ↓reduceDIte, h, dite_eq_ite, right_eq_ite_iff,
        forall_exists_index] <;>
    intro x1 h0 x2 h0_1 <;>
    apply align_epsilon <;> contradiction

theorem real_csInf_of_not_bddBelow : ∀ (s : Set real),
 ¬BddBelow s → real_inf s = real_inf ∅ := by
    intros S h ; unfold real_inf
    unfold BddBelow lowerBounds at h
    rw[Set.nonempty_def] at h
    by_cases hS : ∃ x, S x <;>
    change ¬ ∃ m, ∀ (x : real), S x → m ≤ x at h <;>
    simp only [hS, ↓reduceDIte, h, dite_eq_ite, right_eq_ite_iff,
        forall_exists_index] <;>
    intro x1 h0 x2 h0_1 <;>
    apply align_epsilon <;> contradiction

noncomputable instance instConditionallyCompleteLinearOrderReal :
    ConditionallyCompleteLinearOrder real where
  __ := instLinearOrderReal
  sup := fun a b => real_max a b
  inf := fun a b => real_min a b
  le_sup_left := le_max_left
  le_sup_right := le_max_right
  sup_le := fun _ _ _ => max_le
  inf_le_left := min_le_left
  inf_le_right := min_le_right
  le_inf := fun _ _ _ => le_min
  sSup := real_sup
  sInf := real_inf
  isLUB_csSup := real_IsLUB_pred_csSup
  isGLB_csInf := real_IsGLB_pred_csInf
  csSup_of_not_bddAbove := real_csSup_of_not_bddAbove
  csInf_of_not_bddBelow := real_csInf_of_not_bddBelow

noncomputable def iso_real_Real : real ≃+*o ℝ :=
  (ConditionallyCompleteLinearOrderedField.uniqueOrderRingIso (β := real) (γ := ℝ)).default

noncomputable def iso_Real_real : ℝ ≃+*o real := iso_real_Real.symm

theorem iso_Real_real_inv : iso_real_Real = iso_Real_real.symm := OrderRingIso.ext (congrFun rfl)

noncomputable def mk_real := iso_real_Real ∘ (real.mk_real)
def dest_real := real.dest_real ∘ iso_Real_real

theorem axiom_23 : ∀ (a : Real), (mk_real (dest_real a)) = a := fun a =>
by
  unfold mk_real dest_real
  simp only [Function.comp_apply]
  rw[real.axiom_23 (iso_Real_real a)]
  unfold iso_Real_real
  simp only [OrderRingIso.apply_symm_apply]

theorem axiom_24 : ∀ (r : (prod hreal hreal) -> Prop), Eq ((fun s : (prod hreal hreal) -> Prop =>
∃ x : prod hreal hreal, Eq s (treal_eq x)) r) (Eq (dest_real (mk_real r)) r) := fun r => by
    unfold mk_real dest_real
    rw[real.axiom_24 r]
    simp only [Function.comp_apply, iso_Real_real_inv, OrderRingIso.apply_symm_apply]

theorem real_symm_apply_eq (x : real) (y : Real) : iso_real_Real x = y ↔ x = iso_Real_real y := by
  unfold iso_Real_real
  apply Iff.intro <;> intro a <;> subst a
  · simp_all only [OrderRingIso.symm_apply_apply]
  · simp_all only [OrderRingIso.apply_symm_apply]

noncomputable def real_le : Real -> Real -> Prop := @LE.le ℝ _

theorem real_le_def : @LE.le ℝ _ = (fun x1 : Real => fun y1 : Real => @Classical.epsilon Prop _ (fun u : Prop => ∃ x1' : prod hreal hreal, ∃ y1' : prod hreal hreal, ((treal_le x1' y1') = u) ∧ ((dest_real x1 x1') ∧ (dest_real y1 y1')))) := by
  have h : (fun x y : Real => @LE.le real _ (iso_Real_real x) (iso_Real_real y)) = @LE.le ℝ _ := by
    funext x y
    simp only [iso_Real_real]
    ext ; constructor <;>
    intro a <;>
    simp_all only [map_le_map_iff]
  rw [← h]
  funext x y
  simp only [dest_real, Function.comp_apply]
  generalize iso_Real_real x = a
  generalize iso_Real_real y = b
  rfl

noncomputable def real_add : Real -> Real -> Real := @Add.add ℝ _

theorem real_add_def : @Add.add ℝ _ = fun x1 : Real => fun y1 : Real => mk_real (fun u : prod hreal hreal => ∃ x1' : prod hreal hreal, ∃ y1' : prod hreal hreal, (treal_eq (treal_add x1' y1') u) ∧ ((dest_real x1 x1') ∧ (dest_real y1 y1'))) := by
  have h : (fun x y : Real => iso_real_Real (@Add.add real _ (iso_Real_real x) (iso_Real_real y))) = @Add.add ℝ _ := by
    funext r s
    simp only [iso_Real_real, real_symm_apply_eq]
    symm
    exact iso_real_Real.symm.map_add r s
  rw [← h]
  funext x y
  simp only [iso_Real_real,real_symm_apply_eq]
  unfold mk_real
  simp only [Function.comp_apply, OrderRingIso.symm_apply_apply]
  congr

noncomputable def real_mul : Real -> Real -> Real := @Mul.mul ℝ _

theorem real_mul_def : @Mul.mul Real _ = (fun x1 : Real => fun y1 : Real => mk_real (fun u : prod hreal hreal => ∃ x1' : prod hreal hreal, ∃ y1' : prod hreal hreal, (treal_eq (treal_mul x1' y1') u) ∧ ((dest_real x1 x1') ∧ (dest_real y1 y1')))) := by
  have h : (fun x y : Real => iso_real_Real (@Mul.mul real _ (iso_Real_real x) (iso_Real_real y))) = @Mul.mul ℝ _ := by
    funext r s
    simp only [iso_Real_real, real_symm_apply_eq]
    symm
    exact iso_real_Real.symm.map_mul r s
  rw [← h]
  funext x y
  simp only [iso_Real_real,real_symm_apply_eq]
  unfold mk_real
  simp only [Function.comp_apply, OrderRingIso.symm_apply_apply]
  congr

noncomputable def real_neg : Real → Real := @Neg.neg ℝ _

theorem real_neg_def :
    @Neg.neg Real _ =
      (fun x1 : Real =>
        mk_real (fun u : prod hreal hreal =>
          ∃ x1' : prod hreal hreal,
            (treal_eq (treal_neg x1') u) ∧
            (dest_real x1 x1'))) := by
  have h : (fun x : Real => iso_real_Real (@Neg.neg real _ (iso_Real_real x))) = @Neg.neg ℝ _ := by
    funext r
    simp only [iso_Real_real, real_symm_apply_eq]
    symm
    exact iso_real_Real.symm.map_neg r
  rw [← h]
  funext x
  simp only [iso_Real_real, real_symm_apply_eq]
  unfold mk_real
  simp only [Function.comp_apply, OrderRingIso.symm_apply_apply]
  congr

noncomputable def real_inv : Real → Real := @Inv.inv ℝ _

theorem real_inv_def :
    @Inv.inv Real _ =
      (fun x : Real =>
        mk_real (fun u : prod hreal hreal =>
          ∃ x' : prod hreal hreal,
            (treal_eq (treal_inv x') u) ∧
            (dest_real x x'))) := by
  have h : (fun x : Real => iso_real_Real (@Inv.inv real _ (iso_Real_real x))) = @Inv.inv ℝ _ := by
    funext r
    simp only [iso_Real_real, real_symm_apply_eq]
    symm
    exact map_inv₀ iso_real_Real.symm r
  rw [← h]
  funext x
  simp only [iso_Real_real, real_symm_apply_eq]
  unfold mk_real
  simp only [Function.comp_apply, OrderRingIso.symm_apply_apply]
  congr

noncomputable def real_sub : Real → Real → Real := @Sub.sub ℝ _

theorem real_sub_def : @Sub.sub Real _ = fun _24112 : Real => fun _24113 : Real => real_add _24112 (real_neg _24113) := by
  funext x y
  exact sub_eq_add_neg x y

noncomputable def real_lt : Real → Real → Prop := @LT.lt ℝ _

theorem real_lt_def :
    @LT.lt Real _ =
      (fun x y : Real => ¬ (real_le y x)) := by
  funext x y
  unfold LT.lt
  rw [HOLLight_to_Real.alignment.real_le]
  simp_all only [not_le, eq_iff_iff]
  rfl

def real_ge : ℝ → ℝ → Prop := @GE.ge ℝ _

theorem real_ge_def :
    @GE.ge Real _ =
      (fun x y : Real => real_le y x) := by
  funext x y
  unfold GE.ge
  rw [HOLLight_to_Real.alignment.real_le]

def real_gt : ℝ → ℝ → Prop := @GT.gt ℝ _

theorem real_gt_def :
    @GT.gt Real _ =
      (fun x y : Real => real_lt y x) := rfl

noncomputable def real_div : Real → Real → Real := @Div.div ℝ _

theorem real_div_def :
    @Div.div Real _ =
      (fun x y : Real => real_mul x (real_inv y)) := by
  funext x y
  unfold Div.div
  rw [HOLLight_to_Real.alignment.real_mul, HOLLight_to_Real.alignment.real_inv]
  rfl

noncomputable def real_max : ℝ → ℝ → ℝ := @max ℝ _

theorem real_max_def :
    max =
      (fun x y : Real =>
        @COND Real _ (real_le x y) y x) := by
  funext x y
  unfold max
  rw [HOLLight_to_Real.alignment.real_le]
  unfold COND
  split_ifs <;> grind

noncomputable def real_min : ℝ → ℝ → ℝ := @min ℝ _

theorem real_min_def :
    min =
      (fun x y : Real =>
        @COND Real _ (real_le x y) x y) := by
  funext x y
  unfold min
  rw [HOLLight_to_Real.alignment.real_le]
  unfold COND
  split_ifs <;> grind

noncomputable def real_of_num : Nat -> Real := @Nat.cast ℝ _

theorem real_of_num_def : @Nat.cast ℝ _ = fun m : Nat => mk_real (fun u : prod hreal hreal =>
    treal_eq (treal_of_num m) u) := by
    symm
    funext n
    unfold mk_real
    simp only [Function.comp_apply]
    induction n
    · simp ; rfl
    · expose_names
      simp_all only [prod_def, real_symm_apply_eq, map_natCast, Nat.cast_add, Nat.cast_one, map_add,
        map_one]
      have : (HolLightLean.hol_up_real_terms.real_of_num 1) = 1 := by exact Eq.refl (HolLightLean.hol_up_real_terms.real_of_num 1)
      rw[← h, ← this]
      have := (thm_REAL_OF_NUM_ADD n 1).symm
      simp only [HolLightLean.hol_up_real_terms.real_of_num] at this
      exact this

def real_abs : Real → Real := abs

theorem real_abs_def : abs = (fun _24160 : Real => @COND Real _ (real_le (real_of_num (NUMERAL Nat.zero)) _24160) _24160 (real_neg _24160)) := by
  funext x
  unfold abs
  rw [HOLLight_to_Real.alignment.real_le, HOLLight_to_Real.alignment.real_of_num, HOLLight_to_Real.alignment.real_neg]
  unfold COND
  split_ifs <;> simp_all only [NUMERAL, Nat.zero_eq, CharP.cast_eq_zero, neg_le_self_iff,
    sup_of_le_left] ; grind

noncomputable def real_pow : Real → Nat → Real := @Pow.pow Real Nat _

theorem real_pow_def : @Pow.pow Real Nat _ = (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> Real -> Nat -> Real) _ (fun real_pow' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> Real -> Nat -> Real => ∀ _24171 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))), (∀ x : Real, (real_pow' _24171 x (NUMERAL Nat.zero)) = (HOLLight_to_Real.alignment.real_of_num (NUMERAL (BIT1 Nat.zero)))) ∧ (∀ x : Real, ∀ n : Nat, (real_pow' _24171 x (Nat.succ n)) = (real_mul x (real_pow' _24171 x n)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))))))))))) := by
  epsilon_elim
  · intros r
    constructor
    · intro x
      simp only [NUMERAL, Nat.zero_eq, HOLLight_to_Real.alignment.real_of_num, BIT1, BIT0, add_zero,
        Nat.succ_eq_add_one, zero_add, Nat.cast_one]
      rfl
    · intro x n ;
      simp[HOLLight_to_Real.alignment.real_mul, Pow.pow, Mul.mul, pow_succ'] ; rfl
  · intros HOL_POW h h1
    funext r x n
    specialize h r
    specialize h1 r
    simp_all only [NUMERAL, Nat.zero_eq, BIT1, BIT0, add_zero, Nat.succ_eq_add_one, zero_add]
    induction n
    · grind
    · grind

noncomputable def real_sgn : Real -> Real := Real.sign

theorem real_sgn_def : Real.sign = (fun _26684 : Real => @COND Real _ (real_lt (real_of_num (NUMERAL Nat.zero)) _26684) (real_of_num (NUMERAL (BIT1 Nat.zero))) (@COND Real _ (real_lt _26684 (real_of_num (NUMERAL Nat.zero))) (real_neg (real_of_num (NUMERAL (BIT1 Nat.zero)))) (real_of_num (NUMERAL Nat.zero)))) := by
  funext x
  simp only [COND, HOLLight_to_Real.alignment.real_lt, HOLLight_to_Real.alignment.real_of_num, NUMERAL, Nat.zero_eq, CharP.cast_eq_zero,
    BIT1, BIT0, add_zero, Nat.succ_eq_add_one, zero_add, Nat.cast_one, HOLLight_to_Real.alignment.real_neg]
  split_ifs
  · (expose_names; exact Real.sign_of_pos h)
  · (expose_names; exact Real.sign_of_neg h_1)
  · simp_all ; grind

/-!
### `SQRT`

`SQRT` is transported from `real` to `ℝ` like the other operations, but its `_eq` lemma
cannot be a one-line `map_*`: HOL Light defines it with `ε`, so it is not the image of a
homomorphism.  Instead we transport `sgn`, `pow` and `abs` across the isomorphism and use
that the specification determines its solution uniquely (`eq_of_sign_eq_of_sq_eq`).
-/

theorem iso_inj {a b : real} (h : iso_real_Real a = iso_real_Real b) : a = b :=
  iso_real_Real.injective h

theorem iso_pow (a : real) (n : Nat) : iso_real_Real (HolLightLean.hol_up_real_terms.real_pow a n) = (iso_real_Real a) ^ n :=
  map_pow iso_real_Real a n

theorem iso_abs (a : real) : iso_real_Real (HolLightLean.hol_up_real_terms.real_abs a) = |iso_real_Real a| := by
  have h0 : iso_real_Real (0 : real) = 0 := map_zero _
  unfold HolLightLean.hol_up_real_terms.real_abs COND
  split_ifs with h
  · have hge : (0:ℝ) ≤ iso_real_Real a := by
      rw [← h0] ; exact (map_le_map_iff iso_real_Real).2 h
    exact (abs_of_nonneg hge).symm
  · have hlt : iso_real_Real a < 0 := by
      rw [← h0] ; exact (map_lt_map_iff iso_real_Real).2 (lt_of_not_ge h)
    change iso_real_Real (-a) = _
    rw [map_neg, abs_of_neg hlt]

theorem iso_sgn (a : real) : iso_real_Real (HolLightLean.hol_up_real_terms.real_sgn a) = Real.sign (iso_real_Real a) := by
  have h0 : iso_real_Real (0 : real) = 0 := map_zero _
  have h1 : iso_real_Real (1 : real) = 1 := map_one _
  unfold HolLightLean.hol_up_real_terms.real_sgn COND
  split_ifs with hp hn
  · have hpos : (0:ℝ) < iso_real_Real a := by
      rw [← h0] ; exact (map_lt_map_iff iso_real_Real).2 hp
    rw [Real.sign_of_pos hpos] ; exact h1
  · have hneg : iso_real_Real a < 0 := by
      rw [← h0] ; exact (map_lt_map_iff iso_real_Real).2 hn
    rw [Real.sign_of_neg hneg]
    change iso_real_Real (-(1:real)) = -1
    rw [map_neg, h1]
  · have ha : a = 0 := le_antisymm (not_lt.1 hp) (not_lt.1 hn)
    subst ha
    change iso_real_Real (0:real) = Real.sign (iso_real_Real (0:real))
    rw [h0, Real.sign_zero]

noncomputable def SQRT_HOL := fun x : Real => if x ≥ 0 then Real.sqrt x else - (Real.sqrt (-x))

theorem eq_of_sign_eq_of_sq_eq {x y : ℝ} (hs : Real.sign x = Real.sign y) (hq : x ^ 2 = y ^ 2) :
    x = y := by
  have habs : |x| = |y| := by
    have h := congrArg Real.sqrt hq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at h
  rcases abs_eq_abs.1 habs with h | h
  · exact h
  · subst h
    rw [Real.sign_neg] at hs
    have hy : Real.sign y = 0 := by linarith
    rw [Real.sign_eq_zero_iff] at hy
    simp [hy]

theorem sqrt_hol_spec (s : ℝ) :
    Real.sign (SQRT_HOL s) = Real.sign s ∧ (SQRT_HOL s) ^ 2 = |s| := by
  unfold SQRT_HOL
  rcases lt_trichotomy s 0 with h | h | h
  · rw [if_neg (by simpa using h)]
    refine ⟨?_, ?_⟩
    · rw [Real.sign_neg, Real.sign_of_pos (Real.sqrt_pos.2 (neg_pos.2 h)), Real.sign_of_neg h]
    · rw [neg_sq, Real.sq_sqrt (neg_nonneg.2 h.le), abs_of_neg h]
  · subst h ; simp
  · rw [if_pos h.le]
    exact ⟨by rw [Real.sign_of_pos (Real.sqrt_pos.2 h), Real.sign_of_pos h],
           by rw [Real.sq_sqrt h.le, abs_of_pos h]⟩

noncomputable def real_SQRT : Real -> Real := fun x =>
  iso_real_Real (HolLightLean.hol_up_real_terms.SQRT (iso_Real_real x))

theorem real_SQRT_eq : real_SQRT = SQRT_HOL := by
  have hsymm : ∀ y : Real, iso_real_Real (iso_Real_real y) = y :=
    fun y => iso_real_Real.apply_symm_apply y
  have hSQ : ∀ w : real, HolLightLean.hol_up_real_terms.SQRT w = Classical.epsilon (fun y : real =>
      HolLightLean.hol_up_real_terms.real_sgn y = HolLightLean.hol_up_real_terms.real_sgn w ∧
      HolLightLean.hol_up_real_terms.real_pow y (NUMERAL (BIT0 (BIT1 Nat.zero))) = HolLightLean.hol_up_real_terms.real_abs w) :=
    fun w => congrFun HolLightLean.hol_up_real_terms.SQRT_def w
  funext x
  have hxz : iso_real_Real (iso_Real_real x) = x := hsymm x
  have hsat : ∃ y : real, HolLightLean.hol_up_real_terms.real_sgn y = HolLightLean.hol_up_real_terms.real_sgn (iso_Real_real x) ∧
      HolLightLean.hol_up_real_terms.real_pow y (NUMERAL (BIT0 (BIT1 Nat.zero))) = HolLightLean.hol_up_real_terms.real_abs (iso_Real_real x) := by
    refine ⟨iso_Real_real (SQRT_HOL x), ?_, ?_⟩
    · refine iso_inj ?_
      rw [iso_sgn, iso_sgn, hsymm, hxz]
      exact (sqrt_hol_spec x).1
    · refine iso_inj ?_
      rw [iso_pow, iso_abs, hsymm, hxz]
      exact (sqrt_hol_spec x).2
  have hspec := Classical.epsilon_spec hsat
  rw [← hSQ (iso_Real_real x)] at hspec
  have hs1 : Real.sign (real_SQRT x) = Real.sign x := by
    have h := congrArg iso_real_Real hspec.1
    rwa [iso_sgn, iso_sgn, hxz] at h
  have hs2 : (real_SQRT x) ^ 2 = |x| := by
    have h := congrArg iso_real_Real hspec.2
    rwa [iso_pow, iso_abs, hxz] at h
  exact eq_of_sign_eq_of_sq_eq (hs1.trans (sqrt_hol_spec x).1.symm)
    (hs2.trans (sqrt_hol_spec x).2.symm)

theorem SQRT_def : SQRT_HOL = (fun _27235 : Real => @Classical.epsilon Real _ (fun y : Real => ((real_sgn y) = (real_sgn _27235)) ∧ ((real_pow y (NUMERAL (BIT0 (BIT1 Nat.zero)))) = (real_abs _27235)))) := by
  simp only [HOLLight_to_Real.alignment.real_sgn, HOLLight_to_Real.alignment.real_pow, HOLLight_to_Real.alignment.real_abs, NUMERAL, BIT0, BIT1]
  funext s
  change SQRT_HOL s = Classical.epsilon (fun y : ℝ => Real.sign y = Real.sign s ∧ y ^ 2 = |s|)
  apply align_epsilon
  · exact sqrt_hol_spec s
  · rintro x _ ⟨hx1, hx2⟩
    exact eq_of_sign_eq_of_sq_eq (((sqrt_hol_spec s).1).trans hx1.symm)
      (((sqrt_hol_spec s).2).trans hx2.symm)

end RealAlign

end HOLLight_to_Real.alignment

namespace HOLLight.alignment

open HOLLight_to_Real.alignment

/-!
# Integer alignments
-/

noncomputable def int_of_real : Real -> ℤ := fun r => ⌊r⌋
def real_of_int : ℤ -> Real := fun z : ℤ => ↑z

theorem axiom_25 : ∀ (a : Int), (int_of_real (real_of_int a)) = a := fun a => Int.floor_intCast a

noncomputable def integer : Real -> Prop := fun _28801 : Real => ∃ n : Nat, (real_abs _28801) = (real_of_num n)
theorem integer_def : integer = (fun _28801 : Real => ∃ n : Nat, (real_abs _28801) = (real_of_num n)) := by apply Eq.refl integer

def int_pred_of_real (r : ℝ) := ((∃ k, r = Int.ofNat k) ∨ (∃ k, r = Int.negSucc k))

theorem Int_of_integer : ∀ a : ℝ, integer a → int_pred_of_real a := by
  intro a h
  unfold int_pred_of_real
  unfold integer real_abs at h
  rw[real_of_num] at h
  obtain ⟨n,h⟩ := h
  by_cases ha : a ≤ 0
  · rw[abs_of_nonpos ha] at h
    rw[← neg_neg a, h]
    norm_cast
    simp_all only [Int.ofNat_eq_natCast, Nat.neg_cast_eq_cast, exists_eq_right,
      Int.neg_ofNat_eq_negSucc_iff, Nat.exists_eq_add_one]
    grind
  · simp_all only [not_le, Int.ofNat_eq_natCast, Int.cast_natCast]
    rw[abs_of_pos ha] at h
    grind

theorem Int_of_floor_eq : ∀ r : ℝ, ⌊r⌋ = r → int_pred_of_real r := by
  intro r h
  unfold int_pred_of_real
  rw[← h]
  norm_cast
  by_cases hr : r < 0
  · have : ⌊r⌋ < 0 := by exact Int.floor_lt_zero.mpr hr
    apply Or.inr
    cases hc : ⌊r⌋
    · simp_all only [Int.ofNat_eq_natCast, Int.cast_natCast, reduceCtorEq, exists_const]
      contradiction
    · simp only [Int.negSucc.injEq, exists_eq']
  · simp_all only [not_lt, Int.ofNat_eq_natCast]
    apply Or.inl
    have : ⌊r⌋ ≥ 0 := Int.floor_nonneg.2 hr
    refine ⟨Int.toNat ⌊r⌋, by grind⟩

theorem axiom_26 : ∀ (r : Real), ((fun x : Real => integer x) r) = ((real_of_int (int_of_real r)) = r) := by
  intro r
  apply Eq.propIntro <;> simp only <;> intro h
  · unfold real_of_int int_of_real
    obtain ⟨k,h_1⟩ := Int_of_integer r h
    · rw[h_1]
      simp_all only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.floor_natCast]
    · expose_names
      obtain ⟨k,h_1⟩ := h_1
      rw[h_1, @Int.floor_intCast]
  · unfold integer real_abs ; rw[real_of_num]
    unfold real_of_int int_of_real at h
    have := Int_of_floor_eq r h
    apply Or.elim this <;> rintro ⟨k,h'⟩
    · subst h'
      simp_all only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.floor_natCast, Nat.abs_cast,
        Nat.cast_inj, exists_eq']
    · refine ⟨k + 1, ?_⟩
      rw [h']
      simp_all
      grind

@[simp]
def int_le := @LE.le ℤ _

theorem int_le_def : int_le = (fun _28827 : ℤ => fun _28828 : ℤ => real_le (real_of_int _28827) (real_of_int _28828)) := by
  funext x y
  rw[int_le, real_le]
  simp_all only [real_of_int, Int.cast_le]

@[simp]
def int_lt := @LT.lt ℤ _

theorem int_lt_def : int_lt = (fun _28839 : ℤ => fun _28840 : ℤ => real_lt (real_of_int _28839) (real_of_int _28840)) := by
  funext x y
  rw[int_lt, real_lt]
  simp_all only [real_of_int, Int.cast_lt]

@[simp]
def int_ge := @GE.ge ℤ _

theorem int_ge_def :
    int_ge = (fun x : ℤ => fun y : ℤ => real_ge (real_of_int x) (real_of_int y)) := by
  funext x y
  unfold int_ge real_ge
  simp_all only [ge_iff_le, real_of_int, Int.cast_le]

@[simp]
def int_gt := @GT.gt ℤ _

theorem int_gt_def :
    int_gt = (fun x : ℤ => fun y : ℤ => real_gt (real_of_int x) (real_of_int y)) := by
  funext x y
  unfold int_gt real_gt
  simp_all only [gt_iff_lt, real_of_int, Int.cast_lt]

@[simp]
def int_of_num : Nat -> ℤ := Int.ofNat

theorem int_of_num_def : int_of_num = (fun _28875 : Nat => int_of_real (real_of_num _28875)) := by
  funext n
  simp only [int_of_num, Int.ofNat_eq_natCast, int_of_real, real_of_num, Int.floor_natCast]

@[simp]
noncomputable def int_neg : ℤ -> ℤ := Int.neg

theorem int_neg_def : int_neg = (fun _28880 : ℤ => int_of_real (real_neg (real_of_int _28880))) := by
  funext z
  simp only [int_neg, int_of_real, real_neg, real_of_int]
  norm_cast
  rw[Int.floor_intCast]
  rfl

@[simp]
noncomputable def int_add : ℤ -> ℤ -> ℤ := Int.add

theorem int_add_def : int_add = (fun _28889 : ℤ => fun _28890 : ℤ => int_of_real (real_add (real_of_int _28889) (real_of_int _28890))) := by
  funext x y
  simp only [int_add, Int.add_def, int_of_real, real_add, real_of_int]
  rw[← @Int.floor_intCast ℝ _ _ _ _ (x+y)]
  have : @Add.add ℝ _ ↑x ↑y = ↑(x + y) := by norm_num ; rfl
  rw[this]

@[simp]
noncomputable def int_sub : ℤ -> ℤ -> ℤ := Int.sub

theorem int_sub_def : int_sub = (fun _28921 : ℤ => fun _28922 : ℤ => int_of_real (real_sub (real_of_int _28921) (real_of_int _28922))) := by
  funext x y
  simp only [int_sub, int_of_real, real_sub, real_of_int]
  rw[← @Int.floor_intCast ℝ _ _ _ _ (x.sub y)]
  have : @Sub.sub ℝ _ ↑x ↑y = ↑(x - y) := by norm_num ; rfl
  rw[this] ; rfl

@[simp]
noncomputable def int_mul : ℤ → ℤ → ℤ := Int.mul

theorem int_mul_def :
    int_mul =
      (fun x : ℤ => fun y : ℤ =>
        int_of_real (real_mul (real_of_int x) (real_of_int y))) := by
  funext x y
  simp only [int_mul, Int.mul_def, int_of_real, real_mul, real_of_int]
  rw [← @Int.floor_intCast ℝ _ _ _ _ (x * y)]
  have : @Mul.mul ℝ _ ↑x ↑y = ↑(x * y) := by
    norm_num
    rfl
  rw [this]

@[simp]
noncomputable def int_abs : ℤ → ℤ := abs

theorem int_abs_def : int_abs = (fun x : ℤ => int_of_real (real_abs (real_of_int x))) := by
  funext x
  simp only [int_abs, int_of_real, real_abs, real_of_int]
  norm_cast
  rw [@Int.floor_intCast ℝ _ _ _ _ (abs (x))]

@[simp]
noncomputable def int_sgn : ℤ → ℤ := Int.sign

theorem int_sgn_def : int_sgn = (fun x : ℤ => int_of_real (real_sgn (real_of_int x))) := by
  funext x
  simp only [int_sgn, int_of_real, real_sgn, real_of_int]
  rw[Real.sign_intCast]
  rw [@Int.floor_intCast ℝ _ _ _ _ (x.sign)]

@[simp]
noncomputable def int_max : ℤ → ℤ → ℤ := max

theorem int_max_def :
    int_max =
      (fun x : ℤ => fun y : ℤ =>
        int_of_real (real_max (real_of_int x) (real_of_int y))) := by
  funext x y
  simp only [int_max, int_of_real, real_of_int]
  have : @max ℝ _ ↑x ↑y = ↑(max x y) := by norm_cast
  have h2 : real_max ↑x ↑y = max ↑x ↑y := by unfold real_max ; rw[real_max_def]
  rw[h2, this]
  rw [@Int.floor_intCast ℝ _ _ _ _ (max x y)]

@[simp]
noncomputable def int_min : ℤ -> ℤ -> ℤ := min

theorem int_min_def : int_min = (fun _29042 : ℤ => fun _29043 : ℤ => int_of_real (real_min (real_of_int _29042) (real_of_int _29043))) := by
  funext x y
  simp only [int_min, int_of_real, real_of_int]
  have : @min ℝ _ ↑x ↑y = ↑(min x y) := by norm_cast
  have h2 : real_min ↑x ↑y = min ↑x ↑y := by unfold real_min; rw[real_min_def]
  rw[h2, this]
  rw [@Int.floor_intCast ℝ _ _ _ _ (min x y)]

@[simp]
noncomputable def int_pow : ℤ → Nat → ℤ := Int.pow

theorem int_pow_def :
    int_pow =
      (fun x : ℤ => fun n : Nat =>
        int_of_real (real_pow (real_of_int x) n)) := by
  funext x n
  simp only [int_pow, Int.pow_eq, int_of_real, real_pow, real_of_int]
  rw [← @Int.floor_intCast ℝ _ _ _ _ (x ^ n)]
  have : @Pow.pow ℝ _ _ ↑x n = ↑(x ^ n) := by
    norm_num
    rfl
  rw [this]

@[simp]
noncomputable def div : ℤ -> ℤ -> ℤ := Int.ediv

theorem div_def : div = (@Classical.epsilon ((prod Nat (prod Nat Nat)) -> ℤ -> ℤ -> ℤ) _ (fun q : (prod Nat (prod Nat Nat)) -> ℤ -> ℤ -> ℤ => ∀ _29412 : prod Nat (prod Nat Nat), ∃ r : ℤ -> ℤ -> ℤ, ∀ m : ℤ, ∀ n : ℤ, @COND Prop _ (n = (int_of_num (NUMERAL Nat.zero))) (((q _29412 m n) = (int_of_num (NUMERAL Nat.zero))) ∧ ((r m n) = m)) ((int_le (int_of_num (NUMERAL Nat.zero)) (r m n)) ∧ ((int_lt (r m n) (int_abs n)) ∧ (m = (int_add (int_mul (q _29412 m n) n) (r m n)))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero))))))))))) := by
  epsilon_elim
  · intro ascii
    constructor ; pick_goal 2
    · exact Mod.mod
    · intro a b
      simp only [COND, NUMERAL, Nat.zero_eq]
      split
      · simp_all only [int_of_num, Int.ofNat_eq_natCast, CharP.cast_eq_zero, div, Mod.mod]
        exact ⟨Int.ediv_zero a, Int.emod_zero a⟩
      · simp_all only [int_of_num, Int.ofNat_eq_natCast, CharP.cast_eq_zero, int_le, int_lt, int_abs, int_add, int_mul, Mod.mod, div]
        expose_names
        have := ((@Int.ediv_emod_unique'' a b (a.emod b) (a.ediv b) h).1 ⟨rfl, rfl⟩)
        grind
  · intro dany hdiv hany
    funext ascii a b
    obtain ⟨rany,hany⟩ := hany ascii
    obtain ⟨rmod, hdiv⟩ := hdiv ascii
    specialize hany a b
    specialize hdiv a b
    simp_all only [prod_def, COND, int_of_num, NUMERAL, Nat.zero_eq, Int.ofNat_eq_natCast,
      CharP.cast_eq_zero, div, int_le, int_lt, int_abs, int_add, int_mul, Int.mul_def, Int.add_def,
      forall_const, Prod.forall]
    by_cases hb : b = 0
    · simp_all only [↓reduceIte]
    · simp[hb] at hdiv hany
      have := ((@Int.ediv_emod_unique'' a b (rmod a b) (a.ediv b) hb).2)
      have := ((@Int.ediv_emod_unique'' a b (rany a b) ((dany ascii) a b) hb).2)
      have hdiv1 : a / b = (dany ascii) a b := by grind
      have hdiv2 : a / b = a.ediv b := by grind
      rw[← hdiv1,hdiv2]

@[simp]
noncomputable def rem : ℤ -> ℤ -> ℤ := Int.emod

theorem rem_def : rem = (@Classical.epsilon ((prod Nat (prod Nat Nat)) -> ℤ -> ℤ -> ℤ) _ (fun r : (prod Nat (prod Nat Nat)) -> ℤ -> ℤ -> ℤ => ∀ _29413 : prod Nat (prod Nat Nat), ∀ m : ℤ, ∀ n : ℤ, @COND Prop _ (n = (int_of_num (NUMERAL Nat.zero))) (((div m n) = (int_of_num (NUMERAL Nat.zero))) ∧ ((r _29413 m n) = m)) ((int_le (int_of_num (NUMERAL Nat.zero)) (r _29413 m n)) ∧ ((int_lt (r _29413 m n) (int_abs n)) ∧ (m = (int_add (int_mul (div m n) n) (r _29413 m n)))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero))))))))))) := by
  epsilon_elim
  · intro ascii x y
    simp only [COND, NUMERAL, Nat.zero_eq]
    split <;> expose_names
    · simp only [div, h, int_of_num, Int.ofNat_eq_natCast, CharP.cast_eq_zero, rem]
      exact ⟨Int.ediv_zero x, Int.emod_zero x⟩
    · simp only [int_of_num, Int.ofNat_eq_natCast, CharP.cast_eq_zero, int_le, rem, int_lt,
      int_abs, int_add, int_mul, div, Int.mul_def, Int.add_def]
      have := ((@Int.ediv_emod_unique'' x y (x.emod y) (x.ediv y) h)).1 ⟨rfl,rfl⟩
      grind
  · intro rany hrem hrany
    funext ascii a b
    specialize hrem ascii a b
    specialize hrany ascii a b
    simp_all[COND, int_of_num, NUMERAL, Nat.zero_eq, Int.ofNat_eq_natCast,
      CharP.cast_eq_zero, div, int_le, int_lt, int_abs, int_add, int_mul, Int.mul_def, Int.add_def]
    grind

noncomputable def eq2 {A : Type _} [Nonempty A] : A -> A -> (A -> A -> Prop) -> Prop := fun _29688 : A => fun _29689 : A => fun _29690 : A -> A -> Prop => _29690 _29688 _29689
theorem eq2_def {A : Type _} [Nonempty A] : (@eq2 A _) = (fun _29688 : A => fun _29689 : A => fun _29690 : A -> A -> Prop => _29690 _29688 _29689) := by apply Eq.refl (@eq2 A _)

@[simp]
noncomputable def real_mod : Real -> Real -> Real -> Prop := fun _29709 : Real => fun _29710 : Real => fun _29711 : Real => ∃ q : Real, (integer q) ∧ ((real_sub _29710 _29711) = (real_mul q _29709))

theorem real_mod_def : real_mod = (fun _29709 : Real => fun _29710 : Real => fun _29711 : Real => ∃ q : Real, (integer q) ∧ ((real_sub _29710 _29711) = (real_mul q _29709))) := by apply Eq.refl real_mod

@[simp]
noncomputable def int_divides : ℤ -> ℤ -> Prop := Dvd.dvd

theorem int_divides_def : int_divides = (fun _29730 : ℤ => fun _29731 : ℤ => ∃ x : ℤ, _29731 = (int_mul _29730 x)) := by apply Eq.refl int_divides

@[simp]
noncomputable def int_mod : ℤ -> ℤ -> ℤ -> Prop := fun _29750 : ℤ => fun _29751 : ℤ => fun _29752 : ℤ => int_divides _29750 (int_sub _29751 _29752)

theorem int_mod_def : int_mod = (fun _29750 : ℤ => fun _29751 : ℤ => fun _29752 : ℤ => int_divides _29750 (int_sub _29751 _29752)) := by apply Eq.refl int_mod

@[simp]
noncomputable def int_coprime : (prod ℤ ℤ) -> Prop := fun p => IsCoprime p.1 p.2

theorem int_coprime_def : int_coprime = (fun _29777 : prod ℤ ℤ => ∃ x : ℤ, ∃ y : ℤ, (int_add (int_mul (@prod_fst ℤ ℤ _ _ _29777) x) (int_mul (@prod_snd ℤ ℤ _ _ _29777) y)) = (int_of_num (NUMERAL (BIT1 Nat.zero)))) := by
  funext x
  simp only [int_coprime, IsCoprime, int_add, int_mul, prod_fst, Int.mul_def, prod_snd, Int.add_def,
    int_of_num, NUMERAL, BIT1, BIT0, Nat.zero_eq, add_zero, Nat.succ_eq_add_one, zero_add,
    Int.ofNat_eq_natCast, Nat.cast_one, eq_iff_iff]
  refine exists₂_congr (by grind)

@[simp]
noncomputable def int_gcd : (prod ℤ ℤ) -> ℤ := fun (x,y) => ↑(Int.gcd x y)

theorem int_gcd_def : int_gcd = (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (prod ℤ ℤ) -> ℤ) _ (fun d : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (prod ℤ ℤ) -> ℤ => ∀ _31046 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))), ∀ a : ℤ, ∀ b : ℤ, (int_le (int_of_num (NUMERAL Nat.zero)) (d _31046 (@prod_mk ℤ ℤ _ _ a b))) ∧ ((int_divides (d _31046 (@prod_mk ℤ ℤ _ _ a b)) a) ∧ ((int_divides (d _31046 (@prod_mk ℤ ℤ _ _ a b)) b) ∧ (∃ x : ℤ, ∃ y : ℤ, (d _31046 (@prod_mk ℤ ℤ _ _ a b)) = (int_add (int_mul a x) (int_mul b y)))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero))))))))))))))) := by
  epsilon_elim
  · intro ascii a b
    simp only [int_le, int_of_num, NUMERAL, Nat.zero_eq, Int.ofNat_eq_natCast, CharP.cast_eq_zero,
      int_gcd, prod_mk, Nat.cast_nonneg, int_divides, int_add, int_mul, Int.mul_def, Int.add_def,
      true_and]
    exact ⟨Int.gcd_dvd_left a b, ⟨Int.gcd_dvd_right a b,exists_gcd_eq_mul_add_mul a b⟩⟩
  · intro f hgcd hf
    funext ascii (x,y)
    specialize hgcd ascii x y
    specialize hf ascii x y
    simp_all only [int_le, int_of_num, NUMERAL, Nat.zero_eq, Int.ofNat_eq_natCast,
      CharP.cast_eq_zero, prod_mk, int_divides, int_add, int_mul, Int.mul_def, Int.add_def, int_gcd,
      Nat.cast_nonneg, true_and]
    have : (f ascii (x,y)).toNat = (f ascii (x,y)) := by apply Int.toNat_of_nonneg hf.1
    have h_2 := (@Int.gcd_eq_iff x y (f ascii (x,y)).toNat).2
    rw[this] at h_2
    specialize h_2 ⟨hf.2.1,⟨hf.2.2.1, ?_⟩⟩
    · intro c hx hy
      obtain ⟨a,b,hab⟩ := hf.2.2.2
      rw[hab]
      refine (Int.dvd_add_right (Int.dvd_mul_of_dvd_left hx)).mpr (Int.dvd_mul_of_dvd_left hy)
    rw[← this, h_2]

@[simp]
noncomputable def int_lcm : (prod ℤ ℤ) -> ℤ := fun (x,y) => ↑(Int.lcm x y)
theorem int_lcm_def : int_lcm = (fun _31047 : prod ℤ ℤ => @COND ℤ _ ((int_mul (@prod_fst ℤ ℤ _ _ _31047) (@prod_snd ℤ ℤ _ _ _31047)) = (int_of_num (NUMERAL Nat.zero))) (int_of_num (NUMERAL Nat.zero)) (div (int_abs (int_mul (@prod_fst ℤ ℤ _ _ _31047) (@prod_snd ℤ ℤ _ _ _31047))) (int_gcd (@prod_mk ℤ ℤ _ _ (@prod_fst ℤ ℤ _ _ _31047) (@prod_snd ℤ ℤ _ _ _31047))))) := by
  funext (x,y)
  simp only [int_lcm, COND, int_mul, prod_fst, prod_snd, Int.mul_def, int_of_num, NUMERAL,
    Nat.zero_eq, Int.ofNat_eq_natCast, CharP.cast_eq_zero, mul_eq_zero, div, int_abs, abs_mul,
    int_gcd, prod_mk]
  split <;> expose_names <;> norm_cast
  · apply Or.elim h <;> intro h0
    · subst x; exact Int.lcm_zero_left y
    · subst y; exact Int.lcm_zero
  · have := Int.lcm_eq_mul_div x y
    simp_all only [not_or, Int.natCast_ediv, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs,
      Int.cast_eq]
    rfl

/-! ## Non-aligned maps -/

noncomputable def num_of_int : ℤ -> Nat := (fun _31320 : ℤ => @Classical.epsilon Nat _ (fun n : Nat => (int_of_num n) = _31320))
theorem num_of_int_def : num_of_int = (fun _31320 : ℤ => @Classical.epsilon Nat _ (fun n : Nat => (int_of_num n) = _31320)) := rfl

noncomputable def num_divides : Nat -> Nat -> Prop := fun _31352 : Nat => fun _31353 : Nat => int_divides (int_of_num _31352) (int_of_num _31353)
theorem num_divides_def : num_divides = (fun _31352 : Nat => fun _31353 : Nat => int_divides (int_of_num _31352) (int_of_num _31353)) := by apply Eq.refl num_divides

noncomputable def num_mod : Nat -> Nat -> Nat -> Prop := fun _31364 : Nat => fun _31365 : Nat => fun _31366 : Nat => int_mod (int_of_num _31364) (int_of_num _31365) (int_of_num _31366)
theorem num_mod_def : num_mod = (fun _31364 : Nat => fun _31365 : Nat => fun _31366 : Nat => int_mod (int_of_num _31364) (int_of_num _31365) (int_of_num _31366)) := by apply Eq.refl num_mod

noncomputable def num_coprime : (prod Nat Nat) -> Prop := fun _31385 : prod Nat Nat => int_coprime (@prod_mk ℤ ℤ _ _ (int_of_num (@prod_fst Nat Nat _ _ _31385)) (int_of_num (@prod_snd Nat Nat _ _ _31385)))
theorem num_coprime_def : num_coprime = (fun _31385 : prod Nat Nat => int_coprime (@prod_mk ℤ ℤ _ _ (int_of_num (@prod_fst Nat Nat _ _ _31385)) (int_of_num (@prod_snd Nat Nat _ _ _31385)))) := by apply Eq.refl num_coprime

noncomputable def num_gcd : (prod Nat Nat) -> Nat := fun _31394 : prod Nat Nat => num_of_int (int_gcd (@prod_mk ℤ ℤ _ _ (int_of_num (@prod_fst Nat Nat _ _ _31394)) (int_of_num (@prod_snd Nat Nat _ _ _31394))))
theorem num_gcd_def : num_gcd = (fun _31394 : prod Nat Nat => num_of_int (int_gcd (@prod_mk ℤ ℤ _ _ (int_of_num (@prod_fst Nat Nat _ _ _31394)) (int_of_num (@prod_snd Nat Nat _ _ _31394))))) := by apply Eq.refl num_gcd

noncomputable def num_lcm : (prod Nat Nat) -> Nat := fun _31403 : prod Nat Nat => num_of_int (int_lcm (@prod_mk ℤ ℤ _ _ (int_of_num (@prod_fst Nat Nat _ _ _31403)) (int_of_num (@prod_snd Nat Nat _ _ _31403))))
theorem num_lcm_def : num_lcm = (fun _31403 : prod Nat Nat => num_of_int (int_lcm (@prod_mk ℤ ℤ _ _ (int_of_num (@prod_fst Nat Nat _ _ _31403)) (int_of_num (@prod_snd Nat Nat _ _ _31403))))) := by apply Eq.refl num_lcm

noncomputable def prime : Nat -> Prop := fun _32188 : Nat => (¬ (_32188 = (NUMERAL (BIT1 Nat.zero)))) ∧ (∀ x : Nat, (num_divides x _32188) -> (x = (NUMERAL (BIT1 Nat.zero))) ∨ (x = _32188))
theorem prime_def : prime = (fun _32188 : Nat => (¬ (_32188 = (NUMERAL (BIT1 Nat.zero)))) ∧ (∀ x : Nat, (num_divides x _32188) -> (x = (NUMERAL (BIT1 Nat.zero))) ∨ (x = _32188))) := by apply Eq.refl prime

noncomputable def real_zpow : Real -> ℤ -> Real := fun _32346 : Real => fun _32347 : ℤ => @COND Real _ (int_le (int_of_num (NUMERAL Nat.zero)) _32347) (real_pow _32346 (num_of_int _32347)) (real_inv (real_pow _32346 (num_of_int (int_neg _32347))))
theorem real_zpow_def : real_zpow = (fun _32346 : Real => fun _32347 : ℤ => @COND Real _ (int_le (int_of_num (NUMERAL Nat.zero)) _32347) (real_pow _32346 (num_of_int _32347)) (real_inv (real_pow _32346 (num_of_int (int_neg _32347))))) := by apply Eq.refl real_zpow

/-!
# Set Theory alignment
-/

@[simp]
noncomputable def IN {A : Type _} [Nonempty A] : A -> Set A -> Prop := fun (a : A) (S : Set A) => a ∈ S
theorem IN_def {A : Type _} [Nonempty A] : (@IN A _) = (fun _32403 : A => fun _32404 : A -> Prop => _32404 _32403) := by apply Eq.refl (@IN A _)

@[simp]
noncomputable def GSPEC {A : Type _} [Nonempty A] : (A -> Prop) -> Set A := setOf
theorem GSPEC_def {A : Type _} [Nonempty A] : (@GSPEC A _) = (fun _32415 : A -> Prop => _32415) := by apply Eq.refl (@GSPEC A _)

@[simp]
noncomputable def SETSPEC {A : Type _} [Nonempty A] : A -> Prop -> A -> Prop := fun x P => {x' | P ∧ x = x'}
theorem SETSPEC_def {A : Type _} [Nonempty A] : (@SETSPEC A _) = (fun _32420 : A => fun _32421 : Prop => fun _32422 : A => _32421 ∧ (_32420 = _32422)) := by apply Eq.refl (@SETSPEC A _)

@[simp]
noncomputable def EMPTY {A : Type _} [Nonempty A] : Set A := Set.instEmptyCollection.emptyCollection
theorem EMPTY_def {A : Type _} [Nonempty A] : (@EMPTY A _) = (fun x : A => False) := by apply Eq.refl (@EMPTY A _)

@[simp]
noncomputable def INSERT {A : Type _} [Nonempty A] : A -> Set A -> Set A := fun a S x => IN x (Set.insert a S)
theorem INSERT_def {A : Type _} [Nonempty A] : (@INSERT A _) = (fun _32459 : A => fun _32460 : A -> Prop => fun y : A => (@IN A _ y _32460) ∨ (y = _32459)) := by
  unfold INSERT IN Set.insert
  funext a S x
  simp [or_comm]

@[simp]
theorem EMPTY_eq {A : Type _} [Nonempty A] : (@EMPTY A _) = (∅ : Set A) := rfl

@[simp]
theorem INSERT_eq {A : Type _} [Nonempty A] (a : A) (S : Set A) :
  (@INSERT A _ a S) = insert a S := rfl

@[simp]
noncomputable def UNIV {A : Type _} [Nonempty A] : Set A := Set.univ
theorem UNIV_def {A : Type _} [Nonempty A] : (@UNIV A _) = (fun x : A => True) := by apply Eq.refl (@UNIV A _)

@[simp]
noncomputable def UNION {A : Type _} [Nonempty A] : Set A -> Set A -> Set A := fun (U V : Set A) => (U ∪ V: Set A)
theorem UNION_def {A : Type _} [Nonempty A] : (@UNION A _) = (fun _32471 : A -> Prop => fun _32472 : A -> Prop => @GSPEC A _ (fun GEN_PVAR_0 : A => ∃ x : A, @SETSPEC A _ GEN_PVAR_0 ((@IN A _ x _32471) ∨ (@IN A _ x _32472)) x)) := by
  unfold UNION
  set_align

@[simp]
noncomputable def UNIONS {A : Type _} [Nonempty A] : Set (Set A) -> Set A := fun F : Set (Set A) => ⋃₀ F

@[simp]
theorem UNIONS_def {A : Type _} [Nonempty A] : (@UNIONS A _) = (fun _32483 : (A -> Prop) -> Prop => @GSPEC A _ (fun GEN_PVAR_1 : A => ∃ x : A, @SETSPEC A _ GEN_PVAR_1 (∃ u : A -> Prop, (@IN (A -> Prop) _ u _32483) ∧ (@IN A _ x u)) x)) := by
  unfold UNIONS
  gspec_align

@[simp]
noncomputable def INTER {A : Type _} [Nonempty A] : Set A -> Set A -> Set A := fun (U V : Set A) => (U ∩ V : Set A)

theorem INTER_def {A : Type _} [Nonempty A] : (@INTER A _) = (fun _32488 : A -> Prop => fun _32489 : A -> Prop => @GSPEC A _ (fun GEN_PVAR_2 : A => ∃ x : A, @SETSPEC A _ GEN_PVAR_2 ((@IN A _ x _32488) ∧ (@IN A _ x _32489)) x)) := by
  unfold INTER ; set_align

@[simp]
noncomputable def INTERS {A : Type _} [Nonempty A] : Set (Set A) -> Set A := fun F : Set (Set A) => ⋂₀ F

theorem INTERS_def {A : Type _} [Nonempty A] : (@INTERS A _) = (fun _32500 : (A -> Prop) -> Prop => @GSPEC A _ (fun GEN_PVAR_3 : A => ∃ x : A, @SETSPEC A _ GEN_PVAR_3 (∀ u : A -> Prop, (@IN (A -> Prop) _ u _32500) -> @IN A _ x u) x)) := by
  unfold INTERS
  gspec_align

@[simp]
noncomputable def DIFF {A : Type _} [Nonempty A] : Set A -> Set A -> Set A := fun (U V : Set A) => U \ V

theorem DIFF_def {A : Type _} [Nonempty A] : (@DIFF A _) = (fun _32505 : A -> Prop => fun _32506 : A -> Prop => @GSPEC A _ (fun GEN_PVAR_4 : A => ∃ x : A, @SETSPEC A _ GEN_PVAR_4 ((@IN A _ x _32505) ∧ (¬ (@IN A _ x _32506))) x)) := by
  unfold DIFF
  set_align

@[simp]
noncomputable def DELETE {A : Type _} [Nonempty A] : Set A -> A -> Set A := fun (S : Set A) (a : A) => S \ ({a} : Set A)
theorem DELETE_def {A : Type _} [Nonempty A] : (@DELETE A _) = (fun _32517 : A -> Prop => fun _32518 : A => @GSPEC A _ (fun GEN_PVAR_6 : A => ∃ y : A, @SETSPEC A _ GEN_PVAR_6 ((@IN A _ y _32517) ∧ (¬ (y = _32518))) y)) := by
  unfold DELETE ; set_align

@[simp]
noncomputable def SUBSET {A : Type _} [Nonempty A] : Set A -> Set A -> Prop := fun (U V : Set A) => U ⊆ V
theorem SUBSET_def {A : Type _} [Nonempty A] : (@SUBSET A _) = (fun _32529 : A -> Prop => fun _32530 : A -> Prop => ∀ x : A, (@IN A _ x _32529) -> @IN A _ x _32530) := by apply Eq.refl (@SUBSET A _)

@[simp]
noncomputable def PSUBSET {A : Type _} [Nonempty A] : Set A -> Set A -> Prop := fun (U V : Set A) => U ⊂ V
theorem PSUBSET_def {A : Type _} [Nonempty A] : (@PSUBSET A _) = (fun _32541 : A -> Prop => fun _32542 : A -> Prop => (@SUBSET A _ _32541 _32542) ∧ (¬ (_32541 = _32542))) := by
  unfold PSUBSET SUBSET
  funext U V
  grind[Set.ssubset_iff_subset_ne]

@[simp]
noncomputable def DISJOINT {A : Type _} [Nonempty A] : Set A -> Set A -> Prop := fun (U V : Set A) => Disjoint U V

theorem DISJOINT_def {A : Type _} [Nonempty A] : (@DISJOINT A _) = (fun _32553 : A -> Prop => fun _32554 : A -> Prop => (@INTER A _ _32553 _32554) = (@EMPTY A _)) := by
  set_align <;> expose_names
  · exact Disjoint.inter_eq h
  · exact Set.disjoint_iff_inter_eq_empty.mpr h

@[simp]
noncomputable def SING {A : Type _} [Nonempty A] : Set A -> Prop := fun S => ∃ a : A, S = ({a} : Set A)
theorem SING_def {A : Type _} [Nonempty A] : (@SING A _) = (fun _32565 : A -> Prop => ∃ x : A, _32565 = (@INSERT A _ x (@EMPTY A _))) := by
  set_align

@[simp]
noncomputable def FINITE {A : Type _} [Nonempty A] : Set A -> Prop := Set.Finite
theorem FINITE_def {A : Type _} [Nonempty A] : (@FINITE A _) = (fun a : A -> Prop => ∀ FINITE' : (A -> Prop) -> Prop, (∀ a' : A -> Prop, ((a' = (@EMPTY A _)) ∨ (∃ x : A, ∃ s : A -> Prop, (a' = (@INSERT A _ x s)) ∧ (FINITE' s))) -> FINITE' a') -> FINITE' a) := by
  unfold FINITE
  ind_align using Set.Finite.induction_on

@[simp]
noncomputable def INFINITE {A : Type _} [Nonempty A] : Set A -> Prop := fun _32574 : A -> Prop => ¬ (@FINITE A _ _32574)
theorem INFINITE_def {A : Type _} [Nonempty A] : (@INFINITE A _) = (fun _32574 : A -> Prop => ¬ (@FINITE A _ _32574)) := by apply Eq.refl (@INFINITE A _)

@[simp]
noncomputable def IMAGE {A B : Type _} [Nonempty A] [Nonempty B] : (A -> B) -> Set A -> Set B := fun f (S : Set A) => f '' S

theorem IMAGE_def {A B : Type _} [Nonempty A] [Nonempty B] : (@IMAGE A B _ _) = (fun _32579 : A -> B => fun _32580 : A -> Prop => @GSPEC B _ (fun GEN_PVAR_7 : B => ∃ y : B, @SETSPEC B _ GEN_PVAR_7 (∃ x : A, (@IN A _ x _32580) ∧ (y = (_32579 x))) y)) := by
  unfold IMAGE GSPEC SETSPEC IN setOf
  funext f S b
  apply Eq.propIntro <;> intro h
  · obtain ⟨a,_⟩ := h
    exact ⟨b,⟨⟨a,by grind⟩,rfl⟩⟩
  · obtain ⟨a,⟨⟨x,h1⟩,h2⟩⟩ := h
    rw[h2]
    exact ⟨x,by grind⟩

@[simp]
def hasImage {A B : Type _} [Nonempty A] [Nonempty B] : (A -> B) -> Set A -> Set B -> Prop := fun f (S : Set A) (U : Set B) => f '' S ⊆ U

@[simp]
noncomputable def INJ {A B : Type _} [Nonempty A] [Nonempty B] : (A -> B) -> Set A -> Set B -> Prop := fun f (S : Set A) (U : Set B) => hasImage f S U ∧ Set.InjOn f S

theorem INJ_def {A B : Type _} [Nonempty A] [Nonempty B] : (@INJ A B _ _) = (fun _32591 : A -> B => fun _32592 : A -> Prop => fun _32593 : B -> Prop => (∀ x : A, (@IN A _ x _32592) -> @IN B _ (_32591 x) _32593) ∧ (∀ x : A, ∀ y : A, ((@IN A _ x _32592) ∧ ((@IN A _ y _32592) ∧ ((_32591 x) = (_32591 y)))) -> x = y)) := by
  unfold INJ IN hasImage Set.InjOn
  grind

@[simp]
noncomputable def SURJ {A B : Type _} [Nonempty A] [Nonempty B] : (A -> B) -> Set A -> Set B -> Prop := fun f (S : Set A) (U : Set B) => hasImage f S U ∧ Set.SurjOn f S U

theorem SURJ_def {A B : Type _} [Nonempty A] [Nonempty B] : (@SURJ A B _ _) = (fun _32612 : A -> B => fun _32613 : A -> Prop => fun _32614 : B -> Prop => (∀ x : A, (@IN A _ x _32613) -> @IN B _ (_32612 x) _32614) ∧ (∀ x : B, (@IN B _ x _32614) -> ∃ y : A, (@IN A _ y _32613) ∧ ((_32612 y) = x))) := by
  unfold SURJ hasImage Set.SurjOn IN
  grind

@[simp]
noncomputable def BIJ {A B : Type _} [Nonempty A] [Nonempty B] : (A -> B) -> Set A -> Set B -> Prop := fun f (S : Set A) (U : Set B) => hasImage f S U ∧ Set.BijOn f S U

theorem BIJ_def {A B : Type _} [Nonempty A] [Nonempty B] : (@BIJ A B _ _) = (fun _32633 : A -> B => fun _32634 : A -> Prop => fun _32635 : B -> Prop => (@INJ A B _ _ _32633 _32634 _32635) ∧ (@SURJ A B _ _ _32633 _32634 _32635)) := by
  delta BIJ hasImage Set.BijOn Set.MapsTo SURJ INJ Set.InjOn Set.SurjOn
  grind

@[simp]
noncomputable def CHOICE {A : Type _} [Nonempty A] : Set A -> A := fun (S : Set A) => Classical.epsilon S

theorem CHOICE_def {A : Type _} [Nonempty A] : (@CHOICE A _) = (fun _32654 : A -> Prop => @Classical.epsilon A _ (fun x : A => @IN A _ x _32654)) := rfl

@[simp]
noncomputable def REST {A : Type _} [Nonempty A] : Set A -> Set A := fun _32659 : A -> Prop => @DELETE A _ _32659 (@CHOICE A _ _32659)
theorem REST_def {A : Type _} [Nonempty A] : (@REST A _) = (fun _32659 : A -> Prop => @DELETE A _ _32659 (@CHOICE A _ _32659)) := by apply Eq.refl (@REST A _)

@[simp]
noncomputable def CROSS {A B : Type _} [Nonempty A] [Nonempty B] : Set A -> Set B -> Set (prod A B) := fun (S : Set A) (U : Set B) => Set.prod S U

theorem CROSS_def {A B : Type _} [Nonempty A] [Nonempty B] : (@CROSS A B _ _) = (fun _47408 : A -> Prop => fun _47409 : B -> Prop => @GSPEC (prod A B) _ (fun GEN_PVAR_132 : prod A B => ∃ x : A, ∃ y : B, @SETSPEC (prod A B) _ GEN_PVAR_132 ((@IN A _ x _47408) ∧ (@IN B _ y _47409)) (@prod_mk A B _ _ x y))) := by
  unfold CROSS
  set_align

-- an arbitrary element `a : A`
@[simp]
noncomputable def ARB {A : Type _} [Nonempty A] : A := @Classical.epsilon A _ (fun x : A => False)
theorem ARB_def {A : Type _} [Nonempty A] : (@ARB A _) = (@Classical.epsilon A _ (fun x : A => False)) := by apply Eq.refl (@ARB A _)

/--
Let `S : Set A`, `EXTENSIONAL S` returns a set of functions `f : A → B` such that for every term `a : A` not in `S`, `f a : B` is an arbitrary term.
-/
@[simp]
noncomputable def EXTENSIONAL {A B : Type _} [Nonempty A] [Nonempty B] : Set A -> Set (A -> B) := fun (S : Set A) => {f | ∀ a : A, ¬ S a → f a = ARB}
theorem EXTENSIONAL_def {A B : Type _} [Nonempty A] [Nonempty B] : (@EXTENSIONAL A B _ _) = (fun _48182 : A -> Prop => @GSPEC (A -> B) _ (fun GEN_PVAR_141 : A -> B => ∃ f : A -> B, @SETSPEC (A -> B) _ GEN_PVAR_141 (∀ x : A, (¬ (@IN A _ x _48182)) -> (f x) = (@ARB B _)) f)) := by
  unfold EXTENSIONAL ARB
  set_align

open Classical in @[simp]
noncomputable def RESTRICTION {A B : Type _} [Nonempty A] [Nonempty B] : Set A -> (A -> B) -> A -> B := fun (S : Set A) f a => if h : a ∈ S then S.restrict f ⟨a,h⟩ else (@ARB B _)

theorem RESTRICTION_def {A B : Type _} [Nonempty A] [Nonempty B] : (@RESTRICTION A B _ _) = (fun _48234 : A -> Prop => fun _48235 : A -> B => fun _48236 : A => @COND B _ (@IN A _ _48236 _48234) (_48235 _48236) (@ARB B _)) := by
  rfl

/--
Let `S : Set K` and `F : Set (K → A)`, `cartesian_product S F` is the set of functions from `K → A` such that for every `k ∈ S`, it gives the set `F k`.
-/
@[simp]
noncomputable def cartesian_product {A K : Type _} [Nonempty A] [Nonempty K] : Set K -> (K -> Set A) -> Set (K -> A) := fun S F => ↑(Set.pi {k | S k} (fun k => F k) ∩ EXTENSIONAL S)
theorem cartesian_product_def {A K : Type _} [Nonempty A] [Nonempty K] : (@cartesian_product A K _ _) = (fun _48429 : K -> Prop => fun _48430 : K -> A -> Prop => @GSPEC (K -> A) _ (fun GEN_PVAR_142 : K -> A => ∃ f : K -> A, @SETSPEC (K -> A) _ GEN_PVAR_142 ((@EXTENSIONAL K A _ _ _48429 f) ∧ (∀ i : K, (@IN K _ i _48429) -> @IN A _ (f i) (_48430 i))) f)) := by
  unfold cartesian_product Set.pi
  simp only [Set.mem_setOf_eq, SETSPEC, EXTENSIONAL, ARB, IN, GSPEC]
  funext S F f
  apply Eq.propIntro <;> intro h
  · refine ⟨f,⟨?_,?_⟩⟩
    · constructor
      · intro a ha
        exact h.2 a ha
      · intro i a
        apply h.1
        exact a
    · grind
  · obtain ⟨f',⟨⟨h1,h2⟩,hr⟩⟩ := h
    rw[hr]
    subst hr
    apply And.intro
    · intro i a
      apply h2
      exact a
    · intro a a_1
      apply h1
      simp_all only [not_false_eq_true]

noncomputable def product_map {A B K : Type _} [Nonempty A] [Nonempty B] [Nonempty K] : Set K -> (K -> A -> B) -> (K -> A) -> K -> B := fun _49478 : K -> Prop => fun _49479 : K -> A -> B => fun x : K -> A => @RESTRICTION K B _ _ _49478 (fun i : K => _49479 i (x i))
theorem product_map_def {A B K : Type _} [Nonempty A] [Nonempty B] [Nonempty K] : (@product_map A B K _ _ _) = (fun _49478 : K -> Prop => fun _49479 : K -> A -> B => fun x : K -> A => @RESTRICTION K B _ _ _49478 (fun i : K => _49479 i (x i))) := by apply Eq.refl (@product_map A B K _ _ _)

@[simp]
noncomputable def disjoint_union {A K : Type _} [Nonempty A] [Nonempty K] : Set K -> (K -> Set A) -> Set (prod K A) := fun (S : Set K) F => {(i,x) | S i ∧  F i x}
theorem disjoint_union_def {A K : Type _} [Nonempty A] [Nonempty K] : (@disjoint_union A K _ _) = (fun _49614 : K -> Prop => fun _49615 : K -> A -> Prop => @GSPEC (prod K A) _ (fun GEN_PVAR_145 : prod K A => ∃ i : K, ∃ x : A, @SETSPEC (prod K A) _ GEN_PVAR_145 ((@IN K _ i _49614) ∧ (@IN A _ x (_49615 i))) (@prod_mk K A _ _ i x))) := by
  set_align

noncomputable def set_of_list {A : Type _} [Nonempty A] : (List A) -> Set A := fun L => {x | x ∈ L}

theorem set_of_list_def {A : Type _} [Nonempty A] : (@set_of_list A _) = (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))))))) -> (List A) -> A -> Prop) _ (fun set_of_list' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))))))) -> (List A) -> A -> Prop => ∀ _56511 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))))), ((set_of_list' _56511 (@NIL A _)) = (@EMPTY A _)) ∧ (∀ h : A, ∀ t : List A, (set_of_list' _56511 (@CONS A _ h t)) = (@INSERT A _ h (set_of_list' _56511 t)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))))) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero))))))))))))))))))) := by
  epsilon_elim
  · intro ascii
    refine ⟨?_, fun h t => ?_⟩
    · ext x; simp [set_of_list, NIL, EMPTY]
    · ext x
      simp only [set_of_list, CONS, INSERT, IN, Set.insert, Set.mem_setOf_eq, List.mem_cons]
      exact Iff.rfl
  · intro f H hf
    funext ascii L
    specialize H ascii
    specialize hf ascii
    induction L with
    | nil => exact H.1.trans hf.1.symm
    | cons head tail ih =>
      exact (H.2 head tail).trans ((congrArg (INSERT head) ih).trans (hf.2 head tail).symm)

noncomputable def pairwise {A : Type _} [Nonempty A] : (A -> A -> Prop) -> Set A -> Prop := fun _56702 : A -> A -> Prop => fun _56703 : A -> Prop => ∀ x : A, ∀ y : A, ((@IN A _ x _56703) ∧ ((@IN A _ y _56703) ∧ (¬ (x = y)))) -> _56702 x y
theorem pairwise_def {A : Type _} [Nonempty A] : (@pairwise A _) = (fun _56702 : A -> A -> Prop => fun _56703 : A -> Prop => ∀ x : A, ∀ y : A, ((@IN A _ x _56703) ∧ ((@IN A _ y _56703) ∧ (¬ (x = y)))) -> _56702 x y) := by apply Eq.refl (@pairwise A _)

noncomputable def UNION_OF {A : Type _} [Nonempty A] : (Set (Set A) -> Prop) -> Set (Set A) -> Set (Set A) := fun (P : Set (Set (Set A))) (Q : Set (Set A)) => { s | ∃ u ∈ P, u ⊆ Q ∧ ⋃₀ u = s }
theorem UNION_OF_def {A : Type _} [Nonempty A] : (@UNION_OF A _) = (fun _57415 : ((A -> Prop) -> Prop) -> Prop => fun _57416 : (A -> Prop) -> Prop => fun s : A -> Prop => ∃ u : (A -> Prop) -> Prop, (_57415 u) ∧ ((∀ c : A -> Prop, (@IN (A -> Prop) _ c u) -> _57416 c) ∧ ((@UNIONS A _ u) = s))) := by
  rfl

noncomputable def INTERSECTION_OF {A : Type _} [Nonempty A] : (Set (Set A) -> Prop) -> Set (Set A) -> Set (Set A) := fun (P : Set (Set (Set A))) (Q : Set (Set A)) => { s | ∃ u ∈ P, u ⊆ Q ∧ ⋂₀ u = s }
theorem INTERSECTION_OF_def {A : Type _} [Nonempty A] : (@INTERSECTION_OF A _) = (fun _57427 : ((A -> Prop) -> Prop) -> Prop => fun _57428 : (A -> Prop) -> Prop => fun s : A -> Prop => ∃ u : (A -> Prop) -> Prop, (_57427 u) ∧ ((∀ c : A -> Prop, (@IN (A -> Prop) _ c u) -> _57428 c) ∧ ((@INTERS A _ u) = s))) := by
  rfl

noncomputable def ARBITRARY {A : Type _} [Nonempty A] : Set (Set A) -> Prop := fun _57563 : (A -> Prop) -> Prop => True
theorem ARBITRARY_def {A : Type _} [Nonempty A] : (@ARBITRARY A _) = (fun _57563 : (A -> Prop) -> Prop => True) := by apply Eq.refl (@ARBITRARY A _)

/-!
## Aligments involving finite sets
-/

/--
Auxiliary structural recursion behind `FINREC`: `FINRECaux f b n s a` says that `a` is
obtained from `b` by applying `f` to `n` (distinct) elements taken out of `s`, and that
`s` is exhausted after those `n` steps.
-/
def FINRECaux {A B : Type _} (f : A -> B -> B) (b : B) : Nat -> Set A -> B -> Prop
  | 0, s, a => s = (∅ : Set A) ∧ a = b
  | n + 1, s, a => ∃ x : A, ∃ c : B, x ∈ s ∧ FINRECaux f b n (s \ {x}) c ∧ a = f x c

/--
`FINREC (b₀, s, f)` is the inductive set defined by a base element `b₀`, a set `s` and a function `f`. The set contains the pairs of elements `(b,n)` such that
  - `(b₀,0) ∈ FINREC(b₀,∅,f)`
  - `(f x b, n+1) ∈ FINREC(b₀,s,f)` whenever `(b,n) ∈ FINREC(b₀,s\{x},f)`
Intuitively, `FINREC(b₀, s, f)` is the set of all iterations of `f` for some `b₀ : B` over elements of `S`
-/
def FINREC {A B : Type _} [Nonempty A] [Nonempty B] : (A -> B -> B) -> B -> Set A -> B -> Nat -> Prop :=
  fun f b s a n => FINRECaux f b n s a
theorem FINREC_def {A B : Type _} [Nonempty A] [Nonempty B] : (@FINREC A B _ _) = (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> (A -> B -> B) -> B -> (A -> Prop) -> B -> Nat -> Prop) _ (fun FINREC' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) -> (A -> B -> B) -> B -> (A -> Prop) -> B -> Nat -> Prop => ∀ _42261 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))), (∀ f : A -> B -> B, ∀ s : A -> Prop, ∀ a : B, ∀ b : B, (FINREC' _42261 f b s a (NUMERAL Nat.zero)) = ((s = (@EMPTY A _)) ∧ (a = b))) ∧ (∀ b : B, ∀ s : A -> Prop, ∀ n : Nat, ∀ a : B, ∀ f : A -> B -> B, (FINREC' _42261 f b s a (Nat.succ n)) = (∃ x : A, ∃ c : B, (@IN A _ x s) ∧ ((FINREC' _42261 f b (@DELETE A _ s x) c n) ∧ (a = (f x c)))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))))))) := by
  epsilon_elim
  · intro tag
    constructor
    · intro f s a b'
      rfl
    · intro b' s n a f
      rfl
  · intro g _ hg
    unfold NUMERAL at hg
    funext tag f b' s a n
    induction n generalizing s a with
    | zero => rw [(hg tag).1 f s a b'] ; rfl
    | succ n ih => rw [(hg tag).2 b' s n a f] ; simp only [← ih] ; rfl

open Classical in
/-- The `ε`-definition of `ITSET` coming from HOL Light, kept as the fallback value. -/
noncomputable def HITSET {A B : Type _} [Nonempty A] [Nonempty B] : (A -> B -> B) -> Set A -> B -> B :=
  fun f s b => Classical.epsilon (fun g : Set A -> B =>
    g ∅ = b ∧ ∀ (x : A) (s : Set A), Set.Finite s ->
      g (insert x s) = if x ∈ s then g s else f x (g s)) s

open Classical in
/-- `foldSet f b s` folds `f` over the elements of the finite set `s`, starting from `b`.
The enumeration order of `s` is arbitrary, so this is only well behaved when `f` is
left-commutative (see `foldSet_insert`). -/
noncomputable def foldSet {A B : Type _} (f : A -> B -> B) (b : B) (s : Set A) : B :=
  if h : s.Finite then h.toFinset.toList.foldr f b else b

theorem foldSet_empty {A B : Type _} (f : A -> B -> B) (b : B) : foldSet f b (∅ : Set A) = b := by
  rw [foldSet, dif_pos Set.finite_empty]
  simp

open Classical in
theorem foldSet_insert {A B : Type _} (f : A -> B -> B) [LeftCommutative f] (b : B)
    (x : A) (s : Set A) (hs : s.Finite) :
    foldSet f b (insert x s) = if x ∈ s then foldSet f b s else f x (foldSet f b s) := by
  by_cases hx : x ∈ s
  · rw [if_pos hx, Set.insert_eq_self.2 hx]
  · rw [if_neg hx, foldSet, foldSet, dif_pos (hs.insert x), dif_pos hs]
    have hx' : x ∉ hs.toFinset := by simpa using hx
    have hperm := Finset.toList_insert hx'
    have hset : (hs.insert x).toFinset = insert x hs.toFinset := by
      ext y ; simp
    rw [show ((hs.insert x).toFinset).toList.foldr f b = (insert x hs.toFinset).toList.foldr f b by
      rw [hset]]
    rw [hperm.foldr_eq b]
    rfl

open Classical in
/-- The HOL Light recursion equations pin down a function on *finite* sets. -/
theorem itset_unique {A B : Type _} (f : A -> B -> B) (b : B) (g g' : Set A -> B)
    (hg : g ∅ = b ∧ ∀ (x : A) (s : Set A), Set.Finite s ->
      g (insert x s) = if x ∈ s then g s else f x (g s))
    (hg' : g' ∅ = b ∧ ∀ (x : A) (s : Set A), Set.Finite s ->
      g' (insert x s) = if x ∈ s then g' s else f x (g' s)) :
    ∀ s : Set A, s.Finite -> g s = g' s := by
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [hg.1, hg'.1]
  | insert hx ht ih =>
    rename_i a t
    rw [hg.2 a t ht, hg'.2 a t ht, ih]

open Classical in
theorem HITSET_eq_foldSet {A B : Type _} [Nonempty A] [Nonempty B] (f : A -> B -> B)
    [LeftCommutative f] (b : B) (s : Set A) (hs : s.Finite) : HITSET f s b = foldSet f b s := by
  have hsat : ∃ g : Set A -> B, g ∅ = b ∧ ∀ (x : A) (s : Set A), Set.Finite s ->
      g (insert x s) = if x ∈ s then g s else f x (g s) :=
    ⟨foldSet f b, foldSet_empty f b, fun x s hs => foldSet_insert f b x s hs⟩
  have spec := Classical.epsilon_spec hsat
  exact itset_unique f b _ _ spec ⟨foldSet_empty f b, fun x s hs => foldSet_insert f b x s hs⟩ s hs

open Classical in
/-- `ITSET f s b` iterates `f` over the elements of `s`. Whenever the HOL Light
specification actually determines a value -- that is, on finite `s` with left-commutative
`f` -- it is computed by `foldSet`; elsewhere it falls back to the HOL Light `ε`-term. -/
noncomputable def ITSET {A B : Type _} [Nonempty A] [Nonempty B] : (A -> B -> B) -> Set A -> B -> B :=
  fun f s b => if LeftCommutative f ∧ Set.Finite s then foldSet f b s else HITSET f s b
open Classical in
theorem ITSET_def {A B : Type _} [Nonempty A] [Nonempty B] : (@ITSET A B _ _) = (fun _43111 : A -> B -> B => fun _43112 : A -> Prop => fun _43113 : B => @Classical.epsilon ((A -> Prop) -> B) _ (fun g : (A -> Prop) -> B => ((g (@EMPTY A _)) = _43113) ∧ (∀ x : A, ∀ s : A -> Prop, (@FINITE A _ s) -> (g (@INSERT A _ x s)) = (@COND B _ (@IN A _ x s) (g s) (_43111 x (g s))))) _43112) := by
  funext f s b
  change (if LeftCommutative f ∧ Set.Finite s then foldSet f b s else HITSET f s b) = HITSET f s b
  by_cases h : LeftCommutative f ∧ Set.Finite s
  · rw [if_pos h]
    haveI := h.1
    exact (HITSET_eq_foldSet f b s h.2).symm
  · rw [if_neg h]

noncomputable def HCARD {A : Type _} [Nonempty A] : Set A -> Nat := fun S : Set A => ITSET (fun _ => Nat.succ) S 0

open Classical in
noncomputable def CARD {A : Type _} [Nonempty A] : Set A -> Nat := fun S : Set A => if S.Finite then S.ncard else HCARD S

open Classical in
theorem ncard_eq_ITSET_succ {A : Type _} [Nonempty A] :
    ∀ S : Set A, S.Finite →
      Set.ncard S = @ITSET A Nat _ _ (fun _ : A => fun n : Nat => Nat.succ n) S (NUMERAL Nat.zero) := by
  have hlen : ∀ l : List A,
      l.foldr (fun _ : A => fun n : Nat => Nat.succ n) (NUMERAL Nat.zero) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp
  haveI hlc : LeftCommutative (fun _ : A => fun n : Nat => Nat.succ n) := ⟨fun _ _ _ => rfl⟩
  intro S hS
  unfold ITSET
  rw [if_pos ⟨hlc, hS⟩, foldSet, dif_pos hS, hlen, Finset.length_toList,
    Set.ncard_eq_toFinset_card S hS]

open Classical in
theorem CARD_def {A : Type _} [Nonempty A] : (@CARD A _) = (fun _43314 : A -> Prop => @ITSET A Nat _ _ (fun x : A => fun n : Nat => Nat.succ n) _43314 (NUMERAL Nat.zero)) := by
  funext S
  change (if Set.Finite S then Set.ncard S else HCARD S) = _
  by_cases hS : Set.Finite (S : Set A)
  · rw [if_pos hS] ; exact ncard_eq_ITSET_succ S hS
  · rw [if_neg hS] ; rfl

open Classical in
/-- The usable half of the `CARD` alignment: `CARD_def` only pins down the HOL `ε`-term. -/
theorem CARD_eq_ncard {A : Type _} [Nonempty A] {S : Set A} (hS : S.Finite) :
    CARD S = Set.ncard S := by
  change (if Set.Finite S then Set.ncard S else HCARD S) = _
  rw [if_pos hS]

noncomputable def HAS_SIZE {A : Type _} [Nonempty A] : Set A -> Nat -> Prop :=
  fun (s : Set A) (n : Nat) => s.Finite ∧ s.ncard = n
theorem HAS_SIZE_def {A : Type _} [Nonempty A] : (@HAS_SIZE A _) = (fun _43489 : A -> Prop => fun _43490 : Nat => (@FINITE A _ _43489) ∧ ((@CARD A _ _43489) = _43490)):= by
  funext s n
  apply propext
  constructor
  · rintro ⟨hf, hc⟩ ; exact ⟨hf, (CARD_eq_ncard hf).trans hc⟩
  · rintro ⟨hf, hc⟩ ; exact ⟨hf, (CARD_eq_ncard hf).symm.trans hc⟩

open Classical in
noncomputable def list_of_set {A : Type _} [Nonempty A] : Set A -> List A := fun _56512 : A -> Prop => @Classical.epsilon (List A) _ (fun l : List A => ((@set_of_list A _ l) = _56512) ∧ ((@LENGTH A _ l) = (@CARD A _ _56512)))
theorem list_of_set_def {A : Type _} [Nonempty A] : (@list_of_set A _) = (fun _56512 : A -> Prop => @Classical.epsilon (List A) _ (fun l : List A => ((@set_of_list A _ l) = _56512) ∧ ((@LENGTH A _ l) = (@CARD A _ _56512)))) := by apply Eq.refl (@list_of_set A _)

/-
HOL Light's specification only says that the list
enumerates `S` and has the right length -- it does not fix the *order*, so `list_of_set`
cannot be equated with any particular concrete enumeration (e.g. `hS.toFinset.toList`):
for `#S >= 2` several lists satisfy the spec and `epsilon` may pick any of them.
What does hold, for finite `S`, is the specification itself.
-/

/-- `A` and `B` may live in different universes, hence the `Cardinal.lift`s. -/
noncomputable def le_c {A : Type u} {B : Type v} [Nonempty A] [Nonempty B] : Set A -> Set B -> Prop :=
  fun (s : Set A) (t : Set B) => Cardinal.lift.{v} (Cardinal.mk ↥s) ≤ Cardinal.lift.{u} (Cardinal.mk ↥t)

open Classical in
theorem le_c_iff {A : Type u} {B : Type v} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) :
    le_c s t ↔ ∃ f : A -> B, (∀ x : A, x ∈ s -> f x ∈ t) ∧
      (∀ x : A, ∀ y : A, (x ∈ s ∧ y ∈ s ∧ f x = f y) -> x = y) := by
  unfold le_c
  rw [Cardinal.lift_mk_le']
  constructor
  · rintro ⟨e⟩
    refine ⟨fun x => if h : x ∈ s then (e ⟨x, h⟩ : B) else Classical.arbitrary B, ?_, ?_⟩
    · intro x hx
      dsimp only
      rw [dif_pos hx]
      exact (e ⟨x, hx⟩).2
    · rintro x y ⟨hx, hy, hxy⟩
      dsimp only at hxy
      rw [dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  · rintro ⟨f, hmap, hinj⟩
    refine ⟨⟨fun x => ⟨f x.1, hmap x.1 x.2⟩, ?_⟩⟩
    intro x y hxy
    exact Subtype.ext (hinj x.1 y.1 ⟨x.2, y.2, congrArg Subtype.val hxy⟩)

theorem le_c_def {A B : Type _} [Nonempty A] [Nonempty B] : (@le_c A B _ _) = (fun _64157 : A -> Prop => fun _64158 : B -> Prop => ∃ f : A -> B, (∀ x : A, (@IN A _ x _64157) -> @IN B _ (f x) _64158) ∧ (∀ x : A, ∀ y : A, ((@IN A _ x _64157) ∧ ((@IN A _ y _64157) ∧ ((f x) = (f y)))) -> x = y)) := by
  funext s t
  exact propext (le_c_iff s t)

noncomputable def lt_c {A : Type u} {B : Type v} [Nonempty A] [Nonempty B] : Set A -> Set B -> Prop :=
  fun (s : Set A) (t : Set B) => Cardinal.lift.{v} (Cardinal.mk ↥s) < Cardinal.lift.{u} (Cardinal.mk ↥t)
theorem lt_c_def {A B : Type _} [Nonempty A] [Nonempty B] : (@lt_c A B _ _) = (fun _64169 : A -> Prop => fun _64170 : B -> Prop => (@le_c A B _ _ _64169 _64170) ∧ (¬ (@le_c B A _ _ _64170 _64169))) := by
  rfl

noncomputable def eq_c {A : Type u} {B : Type v} [Nonempty A] [Nonempty B] : Set A -> Set B -> Prop :=
  fun (s : Set A) (t : Set B) => Cardinal.lift.{v} (Cardinal.mk ↥s) = Cardinal.lift.{u} (Cardinal.mk ↥t)

open Classical in
theorem eq_c_iff {A : Type u} {B : Type v} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) :
    eq_c s t ↔ ∃ f : A -> B, (∀ x : A, x ∈ s -> f x ∈ t) ∧
      (∀ y : B, y ∈ t -> ∃! x : A, x ∈ s ∧ f x = y) := by
  unfold eq_c
  rw [Cardinal.lift_mk_eq']
  constructor
  · rintro ⟨e⟩
    refine ⟨fun x => if h : x ∈ s then (e ⟨x, h⟩ : B) else Classical.arbitrary B, ?_, ?_⟩
    · intro x hx
      dsimp only
      rw [dif_pos hx]
      exact (e ⟨x, hx⟩).2
    · intro y hy
      refine ⟨(e.symm ⟨y, hy⟩ : A), ⟨(e.symm ⟨y, hy⟩).2, ?_⟩, ?_⟩
      · dsimp only
        rw [dif_pos (e.symm ⟨y, hy⟩).2]
        have h : e ⟨(e.symm ⟨y, hy⟩ : A), (e.symm ⟨y, hy⟩).2⟩ = ⟨y, hy⟩ := by
          rw [Subtype.coe_eta] ; exact e.apply_symm_apply _
        exact congrArg Subtype.val h
      · rintro x ⟨hx, hfx⟩
        dsimp only at hfx
        rw [dif_pos hx] at hfx
        have h : e ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext hfx
        have h2 : (⟨x, hx⟩ : ↥s) = e.symm ⟨y, hy⟩ := by
          rw [← h, Equiv.symm_apply_apply]
        exact congrArg Subtype.val h2
  · rintro ⟨f, hmap, huniq⟩
    refine ⟨Equiv.ofBijective (fun x : ↥s => (⟨f x.1, hmap x.1 x.2⟩ : ↥t)) ⟨?_, ?_⟩⟩
    · intro x y hxy
      obtain ⟨z, _, hz⟩ := huniq (f x.1) (hmap x.1 x.2)
      exact Subtype.ext ((hz x.1 ⟨x.2, rfl⟩).trans (hz y.1 ⟨y.2, (congrArg Subtype.val hxy).symm⟩).symm)
    · rintro ⟨y, hy⟩
      obtain ⟨x, ⟨hx, hfx⟩, _⟩ := huniq y hy
      exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩

theorem eq_c_def {A B : Type _} [Nonempty A] [Nonempty B] : (@eq_c A B _ _) = (fun _64181 : A -> Prop => fun _64182 : B -> Prop => ∃ f : A -> B, (∀ x : A, (@IN A _ x _64181) -> @IN B _ (f x) _64182) ∧ (∀ y : B, (@IN B _ y _64182) -> @EXISTSUNIQUE A _ (fun x : A => (@IN A _ x _64181) ∧ ((f x) = y)))) := by
  funext s t
  exact propext (eq_c_iff s t)

noncomputable def ge_c {A : Type u} {B : Type v} [Nonempty A] [Nonempty B] : Set A -> Set B -> Prop :=
  fun (s : Set A) (t : Set B) => Cardinal.lift.{u} (Cardinal.mk ↥t) ≤ Cardinal.lift.{v} (Cardinal.mk ↥s)
theorem ge_c_def {A B : Type _} [Nonempty A] [Nonempty B] : (@ge_c A B _ _) = (fun _64193 : A -> Prop => fun _64194 : B -> Prop => @le_c B A _ _ _64194 _64193) := by apply Eq.refl (@ge_c A B _ _)

noncomputable def gt_c {A : Type u} {B : Type v} [Nonempty A] [Nonempty B] : Set A -> Set B -> Prop :=
  fun (s : Set A) (t : Set B) => Cardinal.lift.{u} (Cardinal.mk ↥t) < Cardinal.lift.{v} (Cardinal.mk ↥s)
theorem gt_c_def {A B : Type _} [Nonempty A] [Nonempty B] : (@gt_c A B _ _) = (fun _64205 : A -> Prop => fun _64206 : B -> Prop => @lt_c B A _ _ _64206 _64205) := by apply Eq.refl (@gt_c A B _ _)

noncomputable def COUNTABLE {A : Type _} [Nonempty A] : Set A -> Prop := fun (S : Set A) => S.Countable
theorem COUNTABLE_def {A : Type _} [Nonempty A] : (@COUNTABLE A _) = (fun _64356 : A -> Prop => @ge_c Nat A _ _ (@UNIV Nat _) _64356) := by
  funext S
  unfold COUNTABLE
  apply propext
  rw [Set.countable_iff_exists_injOn]
  rw [show (@ge_c Nat A _ _ (@UNIV Nat _) S) = @le_c A Nat _ _ S (@UNIV Nat _) from rfl,
    le_c_iff, UNIV]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun x _ => trivial, fun x y h => hf h.1 h.2.1 h.2.2⟩
  · rintro ⟨f, _, hinj⟩
    exact ⟨f, fun x hx y hy hxy => hinj x y ⟨hx, hy, hxy⟩⟩

/-!
## Real valued sets
-/

open Classical in
noncomputable def sup : Set Real -> Real := fun S : Set Real =>
  if Set.Nonempty S ∧ BddAbove S then sSup S
  else @Classical.epsilon Real _ (fun a : Real => (∀ x : Real, (@IN Real _ x S) -> real_le x a) ∧ (∀ b : Real, (∀ x : Real, (@IN Real _ x S) -> real_le x b) -> real_le a b))

open Classical in
theorem sup_def : sup = (fun _64361 : Real -> Prop => @Classical.epsilon Real _ (fun a : Real => (∀ x : Real, (@IN Real _ x _64361) -> real_le x a) ∧ (∀ b : Real, (∀ x : Real, (@IN Real _ x _64361) -> real_le x b) -> real_le a b))) := by
  funext S
  change (if Set.Nonempty S ∧ BddAbove S then sSup S else _) = _
  by_cases h : Set.Nonempty S ∧ BddAbove S
  · rw [if_pos h]
    apply align_epsilon
    · simp only [real_le, IN]
      exact ⟨fun x hx => le_csSup h.2 hx, fun b hb => csSup_le h.1 hb⟩
    · intro y hP hy
      simp only [real_le, IN] at hP hy
      exact le_antisymm (hP.2 y hy.1) (hy.2 _ hP.1)
  · rw [if_neg h]

open Classical in
noncomputable def inf : Set Real -> Real := fun S : Set Real =>
  if Set.Nonempty S ∧ BddBelow S then sInf S
  else @Classical.epsilon Real _ (fun a : Real => (∀ x : Real, (@IN Real _ x S) -> real_le a x) ∧ (∀ b : Real, (∀ x : Real, (@IN Real _ x S) -> real_le b x) -> real_le b a))

open Classical in
theorem inf_def : inf = (fun _65220 : Real -> Prop => @Classical.epsilon Real _ (fun a : Real => (∀ x : Real, (@IN Real _ x _65220) -> real_le a x) ∧ (∀ b : Real, (∀ x : Real, (@IN Real _ x _65220) -> real_le b x) -> real_le b a))) := by
  funext S
  change (if Set.Nonempty S ∧ BddBelow S then sInf S else _) = _
  by_cases h : Set.Nonempty S ∧ BddBelow S
  · rw [if_pos h]
    apply align_epsilon
    · simp only [real_le, IN]
      exact ⟨fun x hx => csInf_le h.2 hx, fun b hb => le_csInf h.1 hb⟩
    · intro y hP hy
      simp only [real_le, IN] at hP hy
      exact le_antisymm (hy.2 _ hP.1) (hP.2 y hy.1)
  · rw [if_neg h]

noncomputable def has_inf : Set Real -> Real -> Prop := fun S b => IsGLB S b

theorem has_inf_def : has_inf = (fun _66570 : Real -> Prop => fun _66571 : Real => ∀ c : Real, (∀ x : Real, (@IN Real _ x _66570) -> real_le c x) = (real_le c _66571)) := by
  simp only [real_le, IN]
  unfold has_inf
  funext S b
  apply propext
  constructor
  · intro h c
    apply propext
    exact ⟨fun hc => h.2 hc, fun hcb x hx => le_trans hcb (h.1 hx)⟩
  · intro h
    refine ⟨fun {x} hx => ?_, fun c hc => (Iff.of_eq (h c)).1 hc⟩
    exact (Iff.of_eq (h b)).2 le_rfl x hx

noncomputable def has_sup : Set Real -> Real -> Prop := fun S b => IsLUB S b

theorem has_sup_def : has_sup = (fun _66582 : Real -> Prop => fun _66583 : Real => ∀ c : Real, (∀ x : Real, (@IN Real _ x _66582) -> real_le x c) = (real_le _66583 c)) := by
  simp only [real_le, IN]
  unfold has_sup
  funext S b
  apply propext
  constructor
  · intro h c
    apply propext
    exact ⟨fun hc => h.2 hc, fun hbc x hx => le_trans (h.1 hx) hbc⟩
  · intro h
    refine ⟨fun {x} hx => ?_, fun c hc => (Iff.of_eq (h c)).1 hc⟩
    exact (Iff.of_eq (h b)).2 le_rfl x hx

noncomputable def dotdot : Nat -> Nat -> Set Nat := fun n m => (Set.Icc n m : Set ℕ)
theorem dotdot_def : dotdot = (fun _67008 : Nat => fun _67009 : Nat => @GSPEC Nat _ (fun GEN_PVAR_231 : Nat => ∃ x : Nat, @SETSPEC Nat _ GEN_PVAR_231 ((Nat.le _67008 x) ∧ (Nat.le x _67009)) x)) := by
  unfold dotdot
  set_align

noncomputable def neutral {A : Type _} [Nonempty A] : (A -> A -> A) -> A := fun _68920 : A -> A -> A => @Classical.epsilon A _ (fun x : A => ∀ y : A, ((_68920 x y) = y) ∧ ((_68920 y x) = y))
theorem neutral_def {A : Type _} [Nonempty A] : (@neutral A _) = (fun _68920 : A -> A -> A => @Classical.epsilon A _ (fun x : A => ∀ y : A, ((_68920 x y) = y) ∧ ((_68920 y x) = y))) := by apply Eq.refl (@neutral A _)

noncomputable def monoidal {A : Type _} [Nonempty A] : (A -> A -> A) -> Prop := fun _68925 : A -> A -> A => (∀ x : A, ∀ y : A, (_68925 x y) = (_68925 y x)) ∧ ((∀ x : A, ∀ y : A, ∀ z : A, (_68925 x (_68925 y z)) = (_68925 (_68925 x y) z)) ∧ (∀ x : A, (_68925 (@neutral A _ _68925) x) = x))
theorem monoidal_def {A : Type _} [Nonempty A] : (@monoidal A _) = (fun _68925 : A -> A -> A => (∀ x : A, ∀ y : A, (_68925 x y) = (_68925 y x)) ∧ ((∀ x : A, ∀ y : A, ∀ z : A, (_68925 x (_68925 y z)) = (_68925 (_68925 x y) z)) ∧ (∀ x : A, (_68925 (@neutral A _ _68925) x) = x))) := by apply Eq.refl (@monoidal A _)

noncomputable def support {A B : Type _} [Nonempty A] [Nonempty B] : (B -> B -> B) -> (A -> B) -> Set A -> Set A := fun _69010 : B -> B -> B => fun _69011 : A -> B => fun _69012 : A -> Prop => @GSPEC A _ (fun GEN_PVAR_239 : A => ∃ x : A, @SETSPEC A _ GEN_PVAR_239 ((@IN A _ x _69012) ∧ (¬ ((_69011 x) = (@neutral B _ _69010)))) x)
theorem support_def {A B : Type _} [Nonempty A] [Nonempty B] : (@support A B _ _) = (fun _69010 : B -> B -> B => fun _69011 : A -> B => fun _69012 : A -> Prop => @GSPEC A _ (fun GEN_PVAR_239 : A => ∃ x : A, @SETSPEC A _ GEN_PVAR_239 ((@IN A _ x _69012) ∧ (¬ ((_69011 x) = (@neutral B _ _69010)))) x)) := by apply Eq.refl (@support A B _ _)

/-!
### `iterate` as a Mathlib big operator

HOL Light's `iterate op s f` multiplies `f` over `s` when the *support*
`{x ∈ s | f x ≠ neutral op}` is finite, and returns `neutral op` otherwise -- `s` itself
may perfectly well be infinite.  That is exactly the contract of Mathlib's `finprod`
(`∏ᶠ i ∈ s, f i`) and `finsum` (`∑ᶠ i ∈ s, f i`), so the two agree unconditionally on any
commutative monoid.
-/
noncomputable def iterate {A B : Type _} [Nonempty A] [Nonempty B] : (B -> B -> B) -> Set A -> (A -> B) -> B := fun _69031 : B -> B -> B => fun _69032 : A -> Prop => fun _69033 : A -> B => @COND B _ (@FINITE A _ (@support A B _ _ _69031 _69033 _69032)) (@ITSET A B _ _ (fun x : A => fun a : B => _69031 (_69033 x) a) (@support A B _ _ _69031 _69033 _69032) (@neutral B _ _69031)) (@neutral B _ _69031)
theorem iterate_def {A B : Type _} [Nonempty A] [Nonempty B] : (@iterate A B _ _) = (fun _69031 : B -> B -> B => fun _69032 : A -> Prop => fun _69033 : A -> B => @COND B _ (@FINITE A _ (@support A B _ _ _69031 _69033 _69032)) (@ITSET A B _ _ (fun x : A => fun a : B => _69031 (_69033 x) a) (@support A B _ _ _69031 _69033 _69032) (@neutral B _ _69031)) (@neutral B _ _69031)) := by apply Eq.refl (@iterate A B _ _)

/-- `1` is the unique two-sided unit of multiplication, so it is what `neutral` picks. -/
theorem neutral_mul {M : Type _} [CommMonoid M] [Nonempty M] :
    @neutral M _ (fun x y : M => x * y) = 1 := by
  symm
  unfold neutral
  apply align_epsilon
  · intro y ; exact ⟨one_mul y, mul_one y⟩
  · intro x _ hx
    have h := (hx 1).1
    dsimp only at h
    rw [mul_one] at h
    exact h.symm

theorem support_mul {A M : Type _} [Nonempty A] [CommMonoid M] [Nonempty M]
    (f : A -> M) (s : Set A) :
    @support A M _ _ (fun x y : M => x * y) f s = s ∩ Function.mulSupport f := by
  unfold support GSPEC SETSPEC setOf IN
  rw [neutral_mul]
  funext x
  apply propext
  constructor
  · rintro ⟨y, ⟨hy, rfl⟩⟩
    exact ⟨hy.1, hy.2⟩
  · rintro ⟨hx, hf⟩
    exact ⟨x, ⟨⟨hx, hf⟩, rfl⟩⟩

theorem leftCommutative_mul {A M : Type _} [CommMonoid M] (f : A -> M) :
    LeftCommutative (fun (x : A) (a : M) => f x * a) :=
  ⟨fun a b c => by rw [← mul_assoc, ← mul_assoc, mul_comm (f a)]⟩

theorem ITSET_mul_eq_prod {A M : Type _} [Nonempty A] [CommMonoid M] [Nonempty M]
    (f : A -> M) (S : Set A) (hS : S.Finite) :
    @ITSET A M _ _ (fun x a => f x * a) S 1 = ∏ x ∈ hS.toFinset, f x := by
  unfold ITSET
  rw [if_pos ⟨leftCommutative_mul f, hS⟩, foldSet, dif_pos hS]
  rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList]
  induction hS.toFinset.toList with
  | nil => simp
  | cons a t ih => simp [ih]

theorem iterate_eq_finprod {A M : Type _} [Nonempty A] [CommMonoid M] [Nonempty M]
    (s : Set A) (f : A -> M) :
    @iterate A M _ _ (fun x y : M => x * y) s f = ∏ᶠ i ∈ s, f i := by
  unfold iterate COND FINITE
  rw [support_mul, neutral_mul]
  by_cases h : (s ∩ Function.mulSupport f).Finite
  · rw [if_pos h, finprod_mem_eq_prod f h, ITSET_mul_eq_prod f _ h]
  · rw [if_neg h, finprod_mem_eq_one_of_infinite h]

theorem neutral_add {M : Type _} [AddCommMonoid M] [Nonempty M] :
    @neutral M _ (fun x y : M => x + y) = 0 := by
  symm
  unfold neutral
  apply align_epsilon
  · intro y ; exact ⟨zero_add y, add_zero y⟩
  · intro x _ hx
    have h := (hx 0).1
    dsimp only at h
    rw [add_zero] at h
    exact h.symm

theorem support_add {A M : Type _} [Nonempty A] [AddCommMonoid M] [Nonempty M]
    (f : A -> M) (s : Set A) :
    @support A M _ _ (fun x y : M => x + y) f s = s ∩ Function.support f := by
  unfold support GSPEC SETSPEC setOf IN
  rw [neutral_add]
  funext x
  apply propext
  constructor
  · rintro ⟨y, ⟨hy, rfl⟩⟩
    exact ⟨hy.1, hy.2⟩
  · rintro ⟨hx, hf⟩
    exact ⟨x, ⟨⟨hx, hf⟩, rfl⟩⟩

theorem leftCommutative_add {A M : Type _} [AddCommMonoid M] (f : A -> M) :
    LeftCommutative (fun (x : A) (a : M) => f x + a) :=
  ⟨fun a b c => by rw [← add_assoc, ← add_assoc, add_comm (f a)]⟩

theorem ITSET_add_eq_sum {A M : Type _} [Nonempty A] [AddCommMonoid M] [Nonempty M]
    (f : A -> M) (S : Set A) (hS : S.Finite) :
    @ITSET A M _ _ (fun x a => f x + a) S 0 = ∑ x ∈ hS.toFinset, f x := by
  unfold ITSET
  rw [if_pos ⟨leftCommutative_add f, hS⟩, foldSet, dif_pos hS]
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList]
  induction hS.toFinset.toList with
  | nil => simp
  | cons a t ih => simp [ih]

theorem iterate_eq_finsum {A M : Type _} [Nonempty A] [AddCommMonoid M] [Nonempty M]
    (s : Set A) (f : A -> M) :
    @iterate A M _ _ (fun x y : M => x + y) s f = ∑ᶠ i ∈ s, f i := by
  unfold iterate COND FINITE
  rw [support_add, neutral_add]
  by_cases h : (s ∩ Function.support f).Finite
  · rw [if_pos h, finsum_mem_eq_sum f h, ITSET_add_eq_sum f _ h]
  · rw [if_neg h, finsum_mem_eq_zero_of_infinite h]

/--
HOL Light's ordered iteration for non-commutative operations along a linear order.
-/
noncomputable def iterato {A K : Type _} [Nonempty A] [Nonempty K] : Set A -> A -> (A -> A -> A) -> (K -> K -> Prop) -> Set K -> (K -> A) -> A := @Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (A -> Prop) -> A -> (A -> A -> A) -> (K -> K -> Prop) -> (K -> Prop) -> (K -> A) -> A) _ (fun itty : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (A -> Prop) -> A -> (A -> A -> A) -> (K -> K -> Prop) -> (K -> Prop) -> (K -> A) -> A => ∀ _76787 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))), ∀ dom : A -> Prop, ∀ neut : A, ∀ op : A -> A -> A, ∀ ltle : K -> K -> Prop, ∀ k : K -> Prop, ∀ f : K -> A, (itty _76787 dom neut op ltle k f) = (@COND A _ ((@FINITE K _ (@GSPEC K _ (fun GEN_PVAR_265 : K => ∃ i : K, @SETSPEC K _ GEN_PVAR_265 ((@IN K _ i k) ∧ (@IN A _ (f i) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _))))) i))) ∧ (¬ ((@GSPEC K _ (fun GEN_PVAR_266 : K => ∃ i : K, @SETSPEC K _ GEN_PVAR_266 ((@IN K _ i k) ∧ (@IN A _ (f i) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _))))) i)) = (@EMPTY K _)))) (@LET K A _ _ (fun i : K => @LET_END A _ (op (f i) (itty _76787 dom neut op ltle (@GSPEC K _ (fun GEN_PVAR_267 : K => ∃ j : K, @SETSPEC K _ GEN_PVAR_267 ((@IN K _ j (@DELETE K _ k i)) ∧ (@IN A _ (f j) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _))))) j)) f))) (@COND K _ (∃ i : K, (@IN K _ i k) ∧ ((@IN A _ (f i) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _)))) ∧ (∀ j : K, ((ltle j i) ∧ ((@IN K _ j k) ∧ (@IN A _ (f j) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _)))))) -> j = i))) (@Classical.epsilon K _ (fun i : K => (@IN K _ i k) ∧ ((@IN A _ (f i) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _)))) ∧ (∀ j : K, ((ltle j i) ∧ ((@IN K _ j k) ∧ (@IN A _ (f j) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _)))))) -> j = i)))) (@Classical.epsilon K _ (fun i : K => (@IN K _ i k) ∧ (@IN A _ (f i) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _)))))))) neut)) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero))))))))))))))
theorem iterato_def {A K : Type _} [Nonempty A] [Nonempty K] : (@iterato A K _ _) = (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (A -> Prop) -> A -> (A -> A -> A) -> (K -> K -> Prop) -> (K -> Prop) -> (K -> A) -> A) _ (fun itty : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) -> (A -> Prop) -> A -> (A -> A -> A) -> (K -> K -> Prop) -> (K -> Prop) -> (K -> A) -> A => ∀ _76787 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))), ∀ dom : A -> Prop, ∀ neut : A, ∀ op : A -> A -> A, ∀ ltle : K -> K -> Prop, ∀ k : K -> Prop, ∀ f : K -> A, (itty _76787 dom neut op ltle k f) = (@COND A _ ((@FINITE K _ (@GSPEC K _ (fun GEN_PVAR_265 : K => ∃ i : K, @SETSPEC K _ GEN_PVAR_265 ((@IN K _ i k) ∧ (@IN A _ (f i) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _))))) i))) ∧ (¬ ((@GSPEC K _ (fun GEN_PVAR_266 : K => ∃ i : K, @SETSPEC K _ GEN_PVAR_266 ((@IN K _ i k) ∧ (@IN A _ (f i) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _))))) i)) = (@EMPTY K _)))) (@LET K A _ _ (fun i : K => @LET_END A _ (op (f i) (itty _76787 dom neut op ltle (@GSPEC K _ (fun GEN_PVAR_267 : K => ∃ j : K, @SETSPEC K _ GEN_PVAR_267 ((@IN K _ j (@DELETE K _ k i)) ∧ (@IN A _ (f j) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _))))) j)) f))) (@COND K _ (∃ i : K, (@IN K _ i k) ∧ ((@IN A _ (f i) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _)))) ∧ (∀ j : K, ((ltle j i) ∧ ((@IN K _ j k) ∧ (@IN A _ (f j) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _)))))) -> j = i))) (@Classical.epsilon K _ (fun i : K => (@IN K _ i k) ∧ ((@IN A _ (f i) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _)))) ∧ (∀ j : K, ((ltle j i) ∧ ((@IN K _ j k) ∧ (@IN A _ (f j) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _)))))) -> j = i)))) (@Classical.epsilon K _ (fun i : K => (@IN K _ i k) ∧ (@IN A _ (f i) (@DIFF A _ dom (@INSERT A _ neut (@EMPTY A _)))))))) neut)) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 Nat.zero))))))))))))))) := by apply Eq.refl (@iterato A K _ _)

noncomputable def nproduct {A : Type _} [Nonempty A] : Set A -> (A -> Nat) -> Nat :=
  fun (s : Set A) (f : A -> Nat) => ∏ᶠ i ∈ s, f i
theorem nproduct_def {A : Type _} [Nonempty A] : (@nproduct A _) = (@iterate A Nat _ _ Nat.mul) := by
  funext s f
  exact (iterate_eq_finprod s f).symm

noncomputable def iproduct {A : Type _} [Nonempty A] : Set A -> (A -> ℤ) -> ℤ :=
  fun (s : Set A) (f : A -> ℤ) => ∏ᶠ i ∈ s, f i
theorem iproduct_def {A : Type _} [Nonempty A] : (@iproduct A _) = (@iterate A ℤ _ _ int_mul) := by
  funext s f
  exact (iterate_eq_finprod s f).symm

noncomputable def product {A : Type _} [Nonempty A] : Set A -> (A -> Real) -> Real :=
  fun (s : Set A) (f : A -> Real) => ∏ᶠ i ∈ s, f i
theorem product_def {A : Type _} [Nonempty A] : (@product A _) = (@iterate A Real _ _ real_mul) := by
  rw [real_mul]
  funext s f
  exact (iterate_eq_finprod s f).symm

noncomputable def isum {A : Type _} [Nonempty A] : Set A -> (A -> ℤ) -> ℤ :=
  fun (s : Set A) (f : A -> ℤ) => ∑ᶠ i ∈ s, f i
theorem isum_def {A : Type _} [Nonempty A] : (@isum A _) = (@iterate A ℤ _ _ int_add) := by
  funext s f
  exact (iterate_eq_finsum s f).symm

noncomputable def nsum {A : Type _} [Nonempty A] : Set A -> (A -> Nat) -> Nat :=
  fun (s : Set A) (f : A -> Nat) => ∑ᶠ i ∈ s, f i
theorem nsum_def {A : Type _} [Nonempty A] : (@nsum A _) = (@iterate A Nat _ _ Nat.add) := by
  funext s f
  exact (iterate_eq_finsum s f).symm

noncomputable def sum {A : Type _} [Nonempty A] : Set A -> (A -> Real) -> Real :=
  fun (s : Set A) (f : A -> Real) => ∑ᶠ i ∈ s, f i
theorem sum_def {A : Type _} [Nonempty A] : (@sum A _) = (@iterate A Real _ _ real_add) := by
  rw [real_add]
  funext s f
  exact (iterate_eq_finsum s f).symm

theorem finsum_Icc_eq_range (m : Nat) (g : Nat -> ℝ) :
    (∑ᶠ i ∈ (Set.Icc 0 m : Set Nat), g i) = ∑ i ∈ Finset.range (m + 1), g i := by
  rw [← Finset.coe_Icc, finsum_mem_coe_finset]
  congr 1
  ext i
  simp

/--
A function `f : ℝ → ℝ` is a polynomial if it is of the form `∑_{i=0..m} c i * x^i` for every `x : ℝ`
-/
noncomputable def polynomial_function : (Real -> Real) -> Prop :=
  fun f => ∃ p : Polynomial ℝ, ∀ x : ℝ, f x = Polynomial.eval x p
theorem polynomial_function_def : polynomial_function = (fun _94200 : Real -> Real => ∃ m : Nat, ∃ c : Nat -> Real, ∀ x : Real, (_94200 x) = (@sum Nat _ (dotdot (NUMERAL Nat.zero) m) (fun i : Nat => real_mul (c i) (real_pow x i)))):= by
  funext f
  apply propext
  unfold polynomial_function sum dotdot NUMERAL
  simp only [real_mul, real_pow, Nat.zero_eq]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.natDegree, p.coeff, fun x => ?_⟩
    rw [hp x, finsum_Icc_eq_range]
    exact Polynomial.eval_eq_sum_range x
  · rintro ⟨m, c, hc⟩
    refine ⟨∑ i ∈ Finset.range (m + 1), Polynomial.C (c i) * Polynomial.X ^ i, fun x => ?_⟩
    rw [hc x, finsum_Icc_eq_range]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rfl

/-!
## Vector space constructors
-/
open Classical in
noncomputable def dimindex {A : Type _} [Nonempty A] : Set A -> Nat :=
  fun _ => if Finite A then Nat.card A else 1

open Classical in
theorem dimindex_def {A : Type _} [Nonempty A] : (@dimindex A _) = (fun _94242 : A -> Prop => @COND Nat _ (@FINITE A _ (@UNIV A _)) (@CARD A _ (@UNIV A _)) (NUMERAL (BIT1 Nat.zero))):= by
  funext S
  unfold UNIV
  change (if Finite A then Nat.card A else 1) = if (Set.univ : Set A).Finite then _ else _
  by_cases h : Finite A
  · rw [if_pos h, if_pos (Set.finite_univ_iff.2 h),
      CARD_eq_ncard (Set.finite_univ_iff.2 h), Set.ncard_univ]
  · rw [if_neg h, if_neg (fun hc => h (Set.finite_univ_iff.1 hc))]
    rfl

/-!
## Vectors and finite index types
-/

open Classical in
/-- HOL Light has no empty types, so `dimindex` is always at least `1`. -/
theorem one_le_dimindex {A : Type _} [Nonempty A] : 1 ≤ @dimindex A _ (@UNIV A _) := by
  unfold dimindex
  by_cases h : Finite A
  · rw [if_pos h] ; haveI := h ; exact Nat.card_pos
  · rw [if_neg h]

/-!
### Index types
-/

abbrev enum_type {n : Nat} (_ : 0 < n) : Type := Fin n

instance {n : Nat} (h : 0 < n) : Nonempty (enum_type h) := ⟨⟨0, h⟩⟩

def mk_enum {n : Nat} (h : 0 < n) (k : Nat) : enum_type h :=
  if hk : k - 1 < n then ⟨k - 1, hk⟩ else ⟨0, h⟩

def dest_enum {n : Nat} (k : Fin n) : Nat := k.val + 1

theorem mk_dest_enum {n : Nat} (h : 0 < n) (k : enum_type h) :
    mk_enum h (dest_enum k) = k := by
  have hk : k.val + 1 - 1 < n := k.isLt
  simp only [mk_enum, dest_enum, dif_pos hk]
  exact Fin.ext rfl

theorem dest_mk_enum {n : Nat} (h : 0 < n) (k : Nat) :
    (@IN Nat _ k (dotdot (NUMERAL (BIT1 Nat.zero)) n)) = (dest_enum (mk_enum h k) = k) := by
  have hmem : @IN Nat _ k (dotdot (NUMERAL (BIT1 Nat.zero)) n) ↔ (1 ≤ k ∧ k ≤ n) := Set.mem_Icc
  apply propext
  rw [hmem]
  unfold dest_enum mk_enum
  constructor
  · rintro ⟨h1, h2⟩
    rw [dif_pos (by omega : k - 1 < n)]
    change k - 1 + 1 = k
    omega
  · intro he
    by_cases hk : k - 1 < n
    · rw [dif_pos hk] at he
      have he' : k - 1 + 1 = k := he
      omega
    · rw [dif_neg hk] at he
      have he' : (0 : Nat) + 1 = k := he
      omega

/-!
### `finite_image`: the index type of `A`
-/

theorem dimindex_pos (A : Type _) [Nonempty A] : 0 < @dimindex A _ (@UNIV A _) :=
  one_le_dimindex

noncomputable abbrev finite_image (A : Type _) [Nonempty A] :=
  enum_type (dimindex_pos A)

instance {A : Type _} [Nonempty A] : Nonempty (finite_image A) := ⟨⟨0, dimindex_pos A⟩⟩

noncomputable def finite_index {A : Type _} [Nonempty A] : Nat -> finite_image A :=
  mk_enum (dimindex_pos A)

noncomputable def dest_finite_image {A : Type _} [Nonempty A] : (finite_image A) -> Nat :=
  dest_enum

theorem axiom_27 : ∀ {A : Type*} [Nonempty A] (a : finite_image A), (@finite_index A _ (@dest_finite_image A _ a)) = a :=
  fun {A} _ => mk_dest_enum (dimindex_pos A)

theorem axiom_28 : ∀ {A : Type*} [Nonempty A] (r : Nat), ((fun x : Nat => @IN Nat _ x (dotdot (NUMERAL (BIT1 Nat.zero)) (@dimindex A _ (@UNIV A _)))) r) = ((@dest_finite_image A _ (@finite_index A _ r)) = r) :=
  fun {A} _ => dest_mk_enum (dimindex_pos A)

/-! ### `cart`: `A` to the power of the index type of `B` -/

noncomputable abbrev cart (A B : Type _) [Nonempty A] [Nonempty B] :=
  (finite_image B) -> A

noncomputable def mk_cart {A B : Type _} [Nonempty A] [Nonempty B] :
    ((finite_image B) -> A) -> cart A B := id

noncomputable def dest_cart {A B : Type _} [Nonempty A] [Nonempty B] :
    (cart A B) -> (finite_image B) -> A := id

theorem axiom_29 : ∀ {A B : Type*} [Nonempty A] [Nonempty B] (a : cart A B), (@mk_cart A B _ _ (@dest_cart A B _ _ a)) = a :=
  fun {A B} _ _ _ => rfl

theorem axiom_30 : ∀ {A B : Type*} [Nonempty A] [Nonempty B] (r : (finite_image B) -> A), ((fun f : (finite_image B) -> A => True) r) = ((@dest_cart A B _ _ (@mk_cart A B _ _ r)) = r) :=
  fun {A B} _ _ r => (eq_true (rfl : (@dest_cart A B _ _ (@mk_cart A B _ _ r)) = r)).symm

/-!
### Arithmetic on index types
-/

theorem finite_sum_pos (A B : Type _) [Nonempty A] [Nonempty B] :
    0 < Nat.add (@dimindex A _ (@UNIV A _)) (@dimindex B _ (@UNIV B _)) :=
  Nat.lt_of_lt_of_le (dimindex_pos A) (Nat.le_add_right _ _)

noncomputable abbrev finite_sum (A B : Type _) [Nonempty A] [Nonempty B] :=
  enum_type (finite_sum_pos A B)

instance {A B : Type _} [Nonempty A] [Nonempty B] : Nonempty (finite_sum A B) :=
  ⟨⟨0, finite_sum_pos A B⟩⟩

noncomputable def mk_finite_sum {A B : Type _} [Nonempty A] [Nonempty B] :
    Nat -> finite_sum A B := mk_enum (finite_sum_pos A B)

noncomputable def dest_finite_sum {A B : Type _} [Nonempty A] [Nonempty B] :
    (finite_sum A B) -> Nat := dest_enum

theorem axiom_31 : ∀ {A B : Type*} [Nonempty A] [Nonempty B] (a : finite_sum A B), (@mk_finite_sum A B _ _ (@dest_finite_sum A B _ _ a)) = a :=
  fun {A B} _ _ => mk_dest_enum (finite_sum_pos A B)

theorem axiom_32 : ∀ {A B : Type*} [Nonempty A] [Nonempty B] (r : Nat), ((fun x : Nat => @IN Nat _ x (dotdot (NUMERAL (BIT1 Nat.zero)) (Nat.add (@dimindex A _ (@UNIV A _)) (@dimindex B _ (@UNIV B _))))) r) = ((@dest_finite_sum A B _ _ (@mk_finite_sum A B _ _ r)) = r) :=
  fun {A B} _ _ => dest_mk_enum (finite_sum_pos A B)

theorem finite_diff_pos (A B : Type _) [Nonempty A] [Nonempty B] :
    0 < max (Nat.sub (@dimindex A _ (@UNIV A _)) (@dimindex B _ (@UNIV B _))) 1 :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

open Classical in
/-- HOL Light guards the subtraction with a `COND`; `max _ 1` is the same number. -/
theorem finite_diff_bound (A B : Type _) [Nonempty A] [Nonempty B] :
    (@COND Nat _ (Nat.lt (@dimindex B _ (@UNIV B _)) (@dimindex A _ (@UNIV A _)))
      (Nat.sub (@dimindex A _ (@UNIV A _)) (@dimindex B _ (@UNIV B _)))
      (NUMERAL (BIT1 Nat.zero)))
      = max (Nat.sub (@dimindex A _ (@UNIV A _)) (@dimindex B _ (@UNIV B _))) 1 := by
  unfold COND
  split_ifs with h
  · have h' : @dimindex B _ (@UNIV B _) < @dimindex A _ (@UNIV A _) := h
    change (@dimindex A _ (@UNIV A _)) - (@dimindex B _ (@UNIV B _))
      = max ((@dimindex A _ (@UNIV A _)) - (@dimindex B _ (@UNIV B _))) 1
    omega
  · have h' : ¬ (@dimindex B _ (@UNIV B _) < @dimindex A _ (@UNIV A _)) := h
    change (1 : Nat) = max ((@dimindex A _ (@UNIV A _)) - (@dimindex B _ (@UNIV B _))) 1
    omega

noncomputable abbrev finite_diff (A B : Type _) [Nonempty A] [Nonempty B] :=
  enum_type (finite_diff_pos A B)

instance {A B : Type _} [Nonempty A] [Nonempty B] : Nonempty (finite_diff A B) :=
  ⟨⟨0, finite_diff_pos A B⟩⟩

noncomputable def mk_finite_diff {A B : Type _} [Nonempty A] [Nonempty B] :
    Nat -> finite_diff A B := mk_enum (finite_diff_pos A B)

noncomputable def dest_finite_diff {A B : Type _} [Nonempty A] [Nonempty B] :
    (finite_diff A B) -> Nat := dest_enum

theorem axiom_33 : ∀ {A B : Type*} [Nonempty A] [Nonempty B] (a : finite_diff A B), (@mk_finite_diff A B _ _ (@dest_finite_diff A B _ _ a)) = a :=
  fun {A B} _ _ => mk_dest_enum (finite_diff_pos A B)

theorem axiom_34 : ∀ {A B : Type*} [Nonempty A] [Nonempty B] (r : Nat), ((fun x : Nat => @IN Nat _ x (dotdot (NUMERAL (BIT1 Nat.zero)) (@COND Nat _ (Nat.lt (@dimindex B _ (@UNIV B _)) (@dimindex A _ (@UNIV A _))) (Nat.sub (@dimindex A _ (@UNIV A _)) (@dimindex B _ (@UNIV B _))) (NUMERAL (BIT1 Nat.zero))))) r) = ((@dest_finite_diff A B _ _ (@mk_finite_diff A B _ _ r)) = r) :=
  fun {A B} _ _ r => by
    rw [finite_diff_bound A B]
    exact dest_mk_enum (finite_diff_pos A B) r

theorem finite_prod_pos (A B : Type _) [Nonempty A] [Nonempty B] :
    0 < Nat.mul (@dimindex A _ (@UNIV A _)) (@dimindex B _ (@UNIV B _)) :=
  Nat.mul_pos (dimindex_pos A) (dimindex_pos B)

noncomputable abbrev finite_prod (A B : Type _) [Nonempty A] [Nonempty B] :=
  enum_type (finite_prod_pos A B)

instance {A B : Type _} [Nonempty A] [Nonempty B] : Nonempty (finite_prod A B) :=
  ⟨⟨0, finite_prod_pos A B⟩⟩

noncomputable def mk_finite_prod {A B : Type _} [Nonempty A] [Nonempty B] :
    Nat -> finite_prod A B := mk_enum (finite_prod_pos A B)

noncomputable def dest_finite_prod {A B : Type _} [Nonempty A] [Nonempty B] :
    (finite_prod A B) -> Nat := dest_enum

theorem axiom_35 : ∀ {A B : Type*} [Nonempty A] [Nonempty B] (a : finite_prod A B), (@mk_finite_prod A B _ _ (@dest_finite_prod A B _ _ a)) = a :=
  fun {A B} _ _ => mk_dest_enum (finite_prod_pos A B)

theorem axiom_36 : ∀ {A B : Type*} [Nonempty A] [Nonempty B] (r : Nat), ((fun x : Nat => @IN Nat _ x (dotdot (NUMERAL (BIT1 Nat.zero)) (Nat.mul (@dimindex A _ (@UNIV A _)) (@dimindex B _ (@UNIV B _))))) r) = ((@dest_finite_prod A B _ _ (@mk_finite_prod A B _ _ r)) = r) :=
  fun {A B} _ _ => dest_mk_enum (finite_prod_pos A B)

/-!
### `tybit0` and `tybit1`
-/

section CopyType

variable {A : Type _} [Nonempty A]

noncomputable def cp_dest (a : A) : recspace A :=
  @CONSTR A _ (NUMERAL Nat.zero) a (fun _ : Nat => @BOTTOM A _)

def cp_pred (r : recspace A) : Prop := ∃ a : A, r = cp_dest a

noncomputable def cp_mk (r : recspace A) : A := Classical.epsilon (fun a => cp_dest a = r)

theorem cp_dest_inj {a b : A} (h : cp_dest a = cp_dest b) : a = b :=
  ((Iff.of_eq (CONSTR_INJ _ _ _ _ _ _)).1 h).2.1

theorem cp_mk_dest (a : A) : cp_mk (cp_dest a) = a :=
  cp_dest_inj (Classical.epsilon_spec (⟨a, rfl⟩ : ∃ b : A, cp_dest b = cp_dest a))

theorem cp_dest_mk (r : recspace A) :
    (∀ P : (recspace A) -> Prop, (∀ r' : recspace A, (∃ a : A, r' = cp_dest a) -> P r') -> P r)
      = (cp_dest (cp_mk r) = r) := by
  apply propext
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := h (fun r' => ∃ a : A, r' = cp_dest a) (fun _ hr' => hr')
    rw [cp_mk_dest]
  · intro h P hP
    exact h ▸ hP (cp_dest (cp_mk r)) ⟨cp_mk r, rfl⟩

end CopyType

noncomputable abbrev tybit0 (A : Type _) [Nonempty A] := finite_sum A A

noncomputable def _mk_tybit0 {A : Type _} [Nonempty A] :
    (recspace (finite_sum A A)) -> tybit0 A := cp_mk

noncomputable def _dest_tybit0 {A : Type _} [Nonempty A] :
    (tybit0 A) -> recspace (finite_sum A A) := cp_dest

noncomputable abbrev tybit1 (A : Type _) [Nonempty A] :=
  finite_sum (finite_sum A A) Unit

noncomputable def _mk_tybit1 {A : Type _} [Nonempty A] :
    (recspace (finite_sum (finite_sum A A) Unit)) -> tybit1 A := cp_mk

noncomputable def _dest_tybit1 {A : Type _} [Nonempty A] :
    (tybit1 A) -> recspace (finite_sum (finite_sum A A) Unit) := cp_dest

theorem axiom_37 : ∀ {A : Type*} [Nonempty A] (a : tybit0 A), (@_mk_tybit0 A _ (@_dest_tybit0 A _ a)) = a :=
  fun {A} _ => cp_mk_dest

theorem axiom_38 : ∀ {A : Type*} [Nonempty A] (r : recspace (finite_sum A A)), ((fun a : recspace (finite_sum A A) => ∀ tybit0' : (recspace (finite_sum A A)) -> Prop, (∀ a' : recspace (finite_sum A A), (∃ a'' : finite_sum A A, a' = ((fun a''' : finite_sum A A => @CONSTR (finite_sum A A) _ (NUMERAL Nat.zero) a''' (fun n : Nat => @BOTTOM (finite_sum A A) _)) a'')) -> tybit0' a') -> tybit0' a) r) = ((@_dest_tybit0 A _ (@_mk_tybit0 A _ r)) = r) :=
  fun {A} _ => cp_dest_mk

theorem axiom_39 : ∀ {A : Type*} [Nonempty A] (a : tybit1 A), (@_mk_tybit1 A _ (@_dest_tybit1 A _ a)) = a :=
  fun {A} _ => cp_mk_dest

theorem axiom_40 : ∀ {A : Type*} [Nonempty A] (r : recspace (finite_sum (finite_sum A A) Unit)), ((fun a : recspace (finite_sum (finite_sum A A) Unit) => ∀ tybit1' : (recspace (finite_sum (finite_sum A A) Unit)) -> Prop, (∀ a' : recspace (finite_sum (finite_sum A A) Unit), (∃ a'' : finite_sum (finite_sum A A) Unit, a' = ((fun a''' : finite_sum (finite_sum A A) Unit => @CONSTR (finite_sum (finite_sum A A) Unit) _ (NUMERAL Nat.zero) a''' (fun n : Nat => @BOTTOM (finite_sum (finite_sum A A) Unit) _)) a'')) -> tybit1' a') -> tybit1' a) r) = ((@_dest_tybit1 A _ (@_mk_tybit1 A _ r)) = r) :=
  fun {A} _ => cp_dest_mk

noncomputable def dollar {A N' : Type _} [Nonempty A] [Nonempty N'] : (cart A N') -> Nat -> A := fun _94652 : cart A N' => fun _94653 : Nat => @dest_cart A N' _ _ _94652 (@finite_index N' _ _94653)
theorem dollar_def {A N' : Type _} [Nonempty A] [Nonempty N'] : (@dollar A N' _ _) = (fun _94652 : cart A N' => fun _94653 : Nat => @dest_cart A N' _ _ _94652 (@finite_index N' _ _94653)) := by apply Eq.refl (@dollar A N' _ _)

noncomputable def lambda {A B : Type _} [Nonempty A] [Nonempty B] : (Nat -> A) -> cart A B := fun _94688 : Nat -> A => @Classical.epsilon (cart A B) _ (fun f : cart A B => ∀ i : Nat, ((Nat.le (NUMERAL (BIT1 Nat.zero)) i) ∧ (Nat.le i (@dimindex B _ (@UNIV B _)))) -> (@dollar A B _ _ f i) = (_94688 i))
theorem lambda_def {A B : Type _} [Nonempty A] [Nonempty B] : (@lambda A B _ _) = (fun _94688 : Nat -> A => @Classical.epsilon (cart A B) _ (fun f : cart A B => ∀ i : Nat, ((Nat.le (NUMERAL (BIT1 Nat.zero)) i) ∧ (Nat.le i (@dimindex B _ (@UNIV B _)))) -> (@dollar A B _ _ f i) = (_94688 i))) := by apply Eq.refl (@lambda A B _ _)

theorem lambda_eq {A B : Type _} [Nonempty A] [Nonempty B] (f : Nat -> A) :
    @lambda A B _ _ f = fun k : finite_image B => f (@dest_finite_image B _ k) := by
  unfold lambda
  refine (align_epsilon _ _ (fun k : finite_image B => f (@dest_finite_image B _ k)) ?_ ?_).symm
  · intro i hi
    have hm : @IN Nat _ i (dotdot (NUMERAL (BIT1 Nat.zero)) (@dimindex B _ (@UNIV B _))) :=
      Set.mem_Icc.2 ⟨hi.1, hi.2⟩
    exact congrArg f ((Iff.of_eq (dest_mk_enum (dimindex_pos B) i)).1 hm)
  · intro g _ hg
    funext k
    have hb : (Nat.le (NUMERAL (BIT1 Nat.zero)) (@dest_finite_image B _ k))
        ∧ (Nat.le (@dest_finite_image B _ k) (@dimindex B _ (@UNIV B _))) :=
      ⟨Nat.succ_le_succ (Nat.zero_le _), k.isLt⟩
    have hk : g (@finite_index B _ (@dest_finite_image B _ k)) = f (@dest_finite_image B _ k) :=
      hg (@dest_finite_image B _ k) hb
    rw [show @finite_index B _ (@dest_finite_image B _ k) = k from
      mk_dest_enum (dimindex_pos B) k] at hk
    exact hk.symm

theorem dollar_lambda {A B : Type _} [Nonempty A] [Nonempty B] (f : Nat -> A) (i : Nat)
    (h1 : 1 ≤ i) (h2 : i ≤ @dimindex B _ (@UNIV B _)) :
    @dollar A B _ _ (@lambda A B _ _ f) i = f i := by
  rw [lambda_eq]
  exact congrArg f ((Iff.of_eq (dest_mk_enum (dimindex_pos B) i)).1 (Set.mem_Icc.2 ⟨h1, h2⟩))

noncomputable def pastecart {A M N' : Type _} [Nonempty A] [Nonempty M] [Nonempty N'] : (cart A M) -> (cart A N') -> cart A (finite_sum M N') := fun _94979 : cart A M => fun _94980 : cart A N' => @lambda A (finite_sum M N') _ _ (fun i : Nat => @COND A _ (Nat.le i (@dimindex M _ (@UNIV M _))) (@dollar A M _ _ _94979 i) (@dollar A N' _ _ _94980 (Nat.sub i (@dimindex M _ (@UNIV M _)))))
theorem pastecart_def {A M N' : Type _} [Nonempty A] [Nonempty M] [Nonempty N'] : (@pastecart A M N' _ _ _) = (fun _94979 : cart A M => fun _94980 : cart A N' => @lambda A (finite_sum M N') _ _ (fun i : Nat => @COND A _ (Nat.le i (@dimindex M _ (@UNIV M _))) (@dollar A M _ _ _94979 i) (@dollar A N' _ _ _94980 (Nat.sub i (@dimindex M _ (@UNIV M _)))))) := by apply Eq.refl (@pastecart A M N' _ _ _)

noncomputable def fstcart {A M N' : Type _} [Nonempty A] [Nonempty M] [Nonempty N'] : (cart A (finite_sum M N')) -> cart A M := fun _94991 : cart A (finite_sum M N') => @lambda A M _ _ (fun i : Nat => @dollar A (finite_sum M N') _ _ _94991 i)
theorem fstcart_def {A M N' : Type _} [Nonempty A] [Nonempty M] [Nonempty N'] : (@fstcart A M N' _ _ _) = (fun _94991 : cart A (finite_sum M N') => @lambda A M _ _ (fun i : Nat => @dollar A (finite_sum M N') _ _ _94991 i)) := by apply Eq.refl (@fstcart A M N' _ _ _)

noncomputable def sndcart {A M N' : Type _} [Nonempty A] [Nonempty M] [Nonempty N'] : (cart A (finite_sum M N')) -> cart A N' := fun _94996 : cart A (finite_sum M N') => @lambda A N' _ _ (fun i : Nat => @dollar A (finite_sum M N') _ _ _94996 (Nat.add i (@dimindex M _ (@UNIV M _))))
theorem sndcart_def {A M N' : Type _} [Nonempty A] [Nonempty M] [Nonempty N'] : (@sndcart A M N' _ _ _) = (fun _94996 : cart A (finite_sum M N') => @lambda A N' _ _ (fun i : Nat => @dollar A (finite_sum M N') _ _ _94996 (Nat.add i (@dimindex M _ (@UNIV M _))))) := by apply Eq.refl (@sndcart A M N' _ _ _)

noncomputable def _100406 {A : Type _} [Nonempty A] : (finite_sum A A) -> tybit0 A := fun a : finite_sum A A => @_mk_tybit0 A _ ((fun a' : finite_sum A A => @CONSTR (finite_sum A A) _ (NUMERAL Nat.zero) a' (fun n : Nat => @BOTTOM (finite_sum A A) _)) a)
theorem _100406_def {A : Type _} [Nonempty A] : (@_100406 A _) = (fun a : finite_sum A A => @_mk_tybit0 A _ ((fun a' : finite_sum A A => @CONSTR (finite_sum A A) _ (NUMERAL Nat.zero) a' (fun n : Nat => @BOTTOM (finite_sum A A) _)) a)) := by apply Eq.refl (@_100406 A _)

noncomputable def mktybit0 {A : Type _} [Nonempty A] : (finite_sum A A) -> tybit0 A := @_100406 A _
theorem mktybit0_def {A : Type _} [Nonempty A] : (@mktybit0 A _) = (@_100406 A _) := by apply Eq.refl (@mktybit0 A _)

noncomputable def _100425 {A : Type _} [Nonempty A] : (finite_sum (finite_sum A A) Unit) -> tybit1 A := fun a : finite_sum (finite_sum A A) Unit => @_mk_tybit1 A _ ((fun a' : finite_sum (finite_sum A A) Unit => @CONSTR (finite_sum (finite_sum A A) Unit) _ (NUMERAL Nat.zero) a' (fun n : Nat => @BOTTOM (finite_sum (finite_sum A A) Unit) _)) a)
theorem _100425_def {A : Type _} [Nonempty A] : (@_100425 A _) = (fun a : finite_sum (finite_sum A A) Unit => @_mk_tybit1 A _ ((fun a' : finite_sum (finite_sum A A) Unit => @CONSTR (finite_sum (finite_sum A A) Unit) _ (NUMERAL Nat.zero) a' (fun n : Nat => @BOTTOM (finite_sum (finite_sum A A) Unit) _)) a)) := by apply Eq.refl (@_100425 A _)

noncomputable def mktybit1 {A : Type _} [Nonempty A] : (finite_sum (finite_sum A A) Unit) -> tybit1 A := @_100425 A _
theorem mktybit1_def {A : Type _} [Nonempty A] : (@mktybit1 A _) = (@_100425 A _) := by apply Eq.refl (@mktybit1 A _)

noncomputable def vector {A N' : Type _} [Nonempty A] [Nonempty N'] : (List A) -> cart A N' := fun _102119 : List A => @lambda A N' _ _ (fun i : Nat => @EL A _ (Nat.sub i (NUMERAL (BIT1 Nat.zero))) _102119)
theorem vector_def {A N' : Type _} [Nonempty A] [Nonempty N'] : (@vector A N' _ _) = (fun _102119 : List A => @lambda A N' _ _ (fun i : Nat => @EL A _ (Nat.sub i (NUMERAL (BIT1 Nat.zero))) _102119)) := by apply Eq.refl (@vector A N' _ _)

noncomputable def PCROSS {A M N' : Type _} [Nonempty A] [Nonempty M] [Nonempty N'] :
    Set (cart A M) -> Set (cart A N') -> Set (cart A (finite_sum M N')) :=
  fun (s : Set (cart A M)) (t : Set (cart A N')) => Set.image2 pastecart s t
theorem PCROSS_def {A M N' : Type _} [Nonempty A] [Nonempty M] [Nonempty N'] : (@PCROSS A M N' _ _ _) = (fun _102146 : (cart A M) -> Prop => fun _102147 : (cart A N') -> Prop => @GSPEC (cart A (finite_sum M N')) _ (fun GEN_PVAR_363 : cart A (finite_sum M N') => ∃ x : cart A M, ∃ y : cart A N', @SETSPEC (cart A (finite_sum M N')) _ GEN_PVAR_363 ((@IN (cart A M) _ x _102146) ∧ (@IN (cart A N') _ y _102147)) (@pastecart A M N' _ _ _ x y))):= by
  funext s t
  unfold PCROSS GSPEC SETSPEC setOf IN
  funext z
  apply propext
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

open Classical in
/-- Structural recursion behind `CASEWISE`: walk the clause list and fire the first clause
whose pattern matches `x`; on an empty list the value is unspecified, as in HOL Light. -/
noncomputable def CASEWISEaux {A B C D : Type _} [Nonempty A] [Nonempty B] [Nonempty C]
    [Nonempty D] :
    List (prod (B -> C) (D -> B -> A)) -> D -> C -> A
  | [], _, _ => Classical.epsilon (fun _ : A => True)
  | h :: t, f, x =>
      if ∃ y : B, prod_fst h y = x
      then prod_snd h f (Classical.epsilon (fun y : B => prod_fst h y = x))
      else CASEWISEaux t f x

noncomputable def CASEWISE {_138002 _138038 _138042 _138043 : Type _} [Nonempty _138002] [Nonempty _138038] [Nonempty _138042] [Nonempty _138043] : (List (prod (_138038 -> _138042) (_138043 -> _138038 -> _138002))) -> _138043 -> _138042 -> _138002 :=
  CASEWISEaux
theorem CASEWISE_def {_138002 _138038 _138042 _138043 : Type _} [Nonempty _138002] [Nonempty _138038] [Nonempty _138042] [Nonempty _138043] : (@CASEWISE _138002 _138038 _138042 _138043 _ _ _ _) = (@Classical.epsilon ((prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> (List (prod (_138038 -> _138042) (_138043 -> _138038 -> _138002))) -> _138043 -> _138042 -> _138002) _ (fun CASEWISE' : (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))))) -> (List (prod (_138038 -> _138042) (_138043 -> _138038 -> _138002))) -> _138043 -> _138042 -> _138002 => ∀ _102751 : prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))), (∀ f : _138043, ∀ x : _138042, (CASEWISE' _102751 (@NIL (prod (_138038 -> _138042) (_138043 -> _138038 -> _138002)) _) f x) = (@Classical.epsilon _138002 _ (fun y : _138002 => True))) ∧ (∀ h : prod (_138038 -> _138042) (_138043 -> _138038 -> _138002), ∀ t : List (prod (_138038 -> _138042) (_138043 -> _138038 -> _138002)), ∀ f : _138043, ∀ x : _138042, (CASEWISE' _102751 (@CONS (prod (_138038 -> _138042) (_138043 -> _138038 -> _138002)) _ h t) f x) = (@COND _138002 _ (∃ y : _138038, (@prod_fst (_138038 -> _138042) (_138043 -> _138038 -> _138002) _ _ h y) = x) (@prod_snd (_138038 -> _138042) (_138043 -> _138038 -> _138002) _ _ h f (@Classical.epsilon _138038 _ (fun y : _138038 => (@prod_fst (_138038 -> _138042) (_138043 -> _138038 -> _138002) _ _ h y) = x))) (CASEWISE' _102751 t f x)))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))))) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat (prod Nat Nat)))) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat (prod Nat Nat))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat (prod Nat Nat)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat (prod Nat Nat) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 Nat.zero)))))))) (@prod_mk Nat Nat _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 Nat.zero)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 Nat.zero)))))))))))))))):= by
  epsilon_elim
  · intro tag
    simp only [NIL, CONS, COND]
    exact ⟨fun f x => rfl, fun h t f x => rfl⟩
  · intro g _ hg
    unfold NIL CONS COND at hg
    funext tag l f x
    induction l with
    | nil => rw [(hg tag).1 f x] ; rfl
    | cons h t ih => rw [(hg tag).2 h t f x, ← ih] ; rfl

noncomputable def admissible {_138333 _138336 _138340 _138341 _138346 : Type _} [Nonempty _138333] [Nonempty _138336] [Nonempty _138340] [Nonempty _138341] [Nonempty _138346] : (_138340 -> _138333 -> Prop) -> ((_138340 -> _138336) -> _138346 -> Prop) -> (_138346 -> _138333) -> ((_138340 -> _138336) -> _138346 -> _138341) -> Prop := fun _103818 : _138340 -> _138333 -> Prop => fun _103819 : (_138340 -> _138336) -> _138346 -> Prop => fun _103820 : _138346 -> _138333 => fun _103821 : (_138340 -> _138336) -> _138346 -> _138341 => ∀ f : _138340 -> _138336, ∀ g : _138340 -> _138336, ∀ a : _138346, ((_103819 f a) ∧ ((_103819 g a) ∧ (∀ z : _138340, (_103818 z (_103820 a)) -> (f z) = (g z)))) -> (_103821 f a) = (_103821 g a)
theorem admissible_def {_138333 _138336 _138340 _138341 _138346 : Type _} [Nonempty _138333] [Nonempty _138336] [Nonempty _138340] [Nonempty _138341] [Nonempty _138346] : (@admissible _138333 _138336 _138340 _138341 _138346 _ _ _ _ _) = (fun _103818 : _138340 -> _138333 -> Prop => fun _103819 : (_138340 -> _138336) -> _138346 -> Prop => fun _103820 : _138346 -> _138333 => fun _103821 : (_138340 -> _138336) -> _138346 -> _138341 => ∀ f : _138340 -> _138336, ∀ g : _138340 -> _138336, ∀ a : _138346, ((_103819 f a) ∧ ((_103819 g a) ∧ (∀ z : _138340, (_103818 z (_103820 a)) -> (f z) = (g z)))) -> (_103821 f a) = (_103821 g a)) := by apply Eq.refl (@admissible _138333 _138336 _138340 _138341 _138346 _ _ _ _ _)

noncomputable def tailadmissible {A B P : Type _} [Nonempty A] [Nonempty B] [Nonempty P] : (A -> A -> Prop) -> ((A -> B) -> P -> Prop) -> (P -> A) -> ((A -> B) -> P -> B) -> Prop := fun _103850 : A -> A -> Prop => fun _103851 : (A -> B) -> P -> Prop => fun _103852 : P -> A => fun _103853 : (A -> B) -> P -> B => ∃ P' : (A -> B) -> P -> Prop, ∃ G : (A -> B) -> P -> A, ∃ H : (A -> B) -> P -> B, (∀ f : A -> B, ∀ a : P, ∀ y : A, ((P' f a) ∧ (_103850 y (G f a))) -> _103850 y (_103852 a)) ∧ ((∀ f : A -> B, ∀ g : A -> B, ∀ a : P, (∀ z : A, (_103850 z (_103852 a)) -> (f z) = (g z)) -> ((P' f a) = (P' g a)) ∧ (((G f a) = (G g a)) ∧ ((H f a) = (H g a)))) ∧ (∀ f : A -> B, ∀ a : P, (_103851 f a) -> (_103853 f a) = (@COND B _ (P' f a) (f (G f a)) (H f a))))
theorem tailadmissible_def {A B P : Type _} [Nonempty A] [Nonempty B] [Nonempty P] : (@tailadmissible A B P _ _ _) = (fun _103850 : A -> A -> Prop => fun _103851 : (A -> B) -> P -> Prop => fun _103852 : P -> A => fun _103853 : (A -> B) -> P -> B => ∃ P' : (A -> B) -> P -> Prop, ∃ G : (A -> B) -> P -> A, ∃ H : (A -> B) -> P -> B, (∀ f : A -> B, ∀ a : P, ∀ y : A, ((P' f a) ∧ (_103850 y (G f a))) -> _103850 y (_103852 a)) ∧ ((∀ f : A -> B, ∀ g : A -> B, ∀ a : P, (∀ z : A, (_103850 z (_103852 a)) -> (f z) = (g z)) -> ((P' f a) = (P' g a)) ∧ (((G f a) = (G g a)) ∧ ((H f a) = (H g a)))) ∧ (∀ f : A -> B, ∀ a : P, (_103851 f a) -> (_103853 f a) = (@COND B _ (P' f a) (f (G f a)) (H f a))))) := by apply Eq.refl (@tailadmissible A B P _ _ _)

noncomputable def superadmissible {_138490 _138492 _138498 : Type _} [Nonempty _138490] [Nonempty _138492] [Nonempty _138498] : (_138490 -> _138490 -> Prop) -> ((_138490 -> _138492) -> _138498 -> Prop) -> (_138498 -> _138490) -> ((_138490 -> _138492) -> _138498 -> _138492) -> Prop := fun _103882 : _138490 -> _138490 -> Prop => fun _103883 : (_138490 -> _138492) -> _138498 -> Prop => fun _103884 : _138498 -> _138490 => fun _103885 : (_138490 -> _138492) -> _138498 -> _138492 => (@admissible _138490 _138492 _138490 Prop _138498 _ _ _ _ _ _103882 (fun f : _138490 -> _138492 => fun a : _138498 => True) _103884 _103883) -> @tailadmissible _138490 _138492 _138498 _ _ _ _103882 _103883 _103884 _103885
theorem superadmissible_def {_138490 _138492 _138498 : Type _} [Nonempty _138490] [Nonempty _138492] [Nonempty _138498] : (@superadmissible _138490 _138492 _138498 _ _ _) = (fun _103882 : _138490 -> _138490 -> Prop => fun _103883 : (_138490 -> _138492) -> _138498 -> Prop => fun _103884 : _138498 -> _138490 => fun _103885 : (_138490 -> _138492) -> _138498 -> _138492 => (@admissible _138490 _138492 _138490 Prop _138498 _ _ _ _ _ _103882 (fun f : _138490 -> _138492 => fun a : _138498 => True) _103884 _103883) -> @tailadmissible _138490 _138492 _138498 _ _ _ _103882 _103883 _103884 _103885) := by apply Eq.refl (@superadmissible _138490 _138492 _138498 _ _ _)

end HOLLight.alignment
