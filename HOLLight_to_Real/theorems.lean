import HOLLight_to_Real.alignment

set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.nameCheck false
                

attribute [local instance 10000] Classical.propDecidable

open HOLLight_to_Real.alignment

def hol_imp (p q : Prop) : Prop := p -> q

def hol_FORALL {A : Type} [Nonempty A] (P : A -> Prop) : Prop := ∀ x : A, P x

noncomputable def hol_el {A : Type} [h : Nonempty A] : A := Classical.choice h

axiom hol_T_DEF : 
  True = ((fun (p : Prop) ↦ p) = fun (p : Prop) ↦ p)

axiom hol_AND_DEF : 
  And = fun (p q : Prop) ↦ (fun (f : Prop → Set Prop) ↦ f p q) = fun (f : Prop → Set Prop) ↦ f True True

axiom hol_IMP_DEF : 
  hol_imp = fun (p q : Prop) ↦ (p ∧ q) = p

axiom hol_FORALL_DEF : 
  ∀ {A : Type} [inst : Nonempty A], hol_FORALL = fun (P : Set A) ↦ P = fun (x : A) ↦ True

axiom hol_EXISTS_DEF : 
  ∀ {A : Type} [Nonempty A], Exists = fun (P : Set A) ↦ ∀ (q : Prop), (∀ (x : A), P x → q) → q

axiom hol_OR_DEF : 
  Or = fun (p q : Prop) ↦ ∀ (r : Prop), (p → r) → (q → r) → r

axiom hol_F_DEF : 
  False = ∀ (p : Prop), p

axiom hol_NOT_DEF : 
  Not = fun (p : Prop) ↦ p → False

axiom hol_EXISTS_UNIQUE_DEF : 
  ∀ {A : Type} [Nonempty A], ExistsUnique = fun (P : Set A) ↦ Exists P ∧ ∀ (x y : A), P x ∧ P y → x = y

axiom hol__FALSITY_ : 
  False = False

axiom hol_EQ_REFL : 
  ∀ {A : Type} [Nonempty A] (x : A), x = x

axiom hol_REFL_CLAUSE : 
  ∀ {A : Type} [Nonempty A] (x : A), (x = x) = True

axiom hol_EQ_SYM : 
  ∀ {A : Type} [Nonempty A] (x y : A), x = y → y = x

axiom hol_EQ_SYM_EQ : 
  ∀ {A : Type} [Nonempty A] (x y : A), (x = y) = (y = x)

axiom hol_EQ_TRANS : 
  ∀ {A : Type} [Nonempty A] (x y z : A), x = y ∧ y = z → x = z

axiom hol_BETA_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (y : A), (fun (x : A) ↦ f x) y = f y

axiom hol_ABS_SIMP : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t1 : A) (t2 : B), (fun (x : B) ↦ t1) t2 = t1

axiom hol_CONJ_ASSOC : 
  ∀ (t1 t2 t3 : Prop), (t1 ∧ t2 ∧ t3) = ((t1 ∧ t2) ∧ t3)

axiom hol_CONJ_SYM : 
  ∀ (t1 t2 : Prop), (t1 ∧ t2) = (t2 ∧ t1)

axiom hol_CONJ_ACI : 
  ∀ (r p q : Prop),
    (p ∧ q) = (q ∧ p) ∧ ((p ∧ q) ∧ r) = (p ∧ q ∧ r) ∧ (p ∧ q ∧ r) = (q ∧ p ∧ r) ∧ (p ∧ p) = p ∧ (p ∧ p ∧ q) = (p ∧ q)

axiom hol_DISJ_ASSOC : 
  ∀ (t1 t2 t3 : Prop), (t1 ∨ t2 ∨ t3) = ((t1 ∨ t2) ∨ t3)

axiom hol_DISJ_SYM : 
  ∀ (t1 t2 : Prop), (t1 ∨ t2) = (t2 ∨ t1)

axiom hol_DISJ_ACI : 
  ∀ (r p q : Prop),
    (p ∨ q) = (q ∨ p) ∧ ((p ∨ q) ∨ r) = (p ∨ q ∨ r) ∧ (p ∨ q ∨ r) = (q ∨ p ∨ r) ∧ (p ∨ p) = p ∧ (p ∨ p ∨ q) = (p ∨ q)

axiom hol_IMP_CONJ : 
  ∀ (p q r : Prop), (p ∧ q → r) = (p → q → r)

axiom hol_IMP_CONJ_ALT : 
  ∀ (q p r : Prop), (p ∧ q → r) = (q → p → r)

axiom hol_LEFT_OR_DISTRIB : 
  ∀ (p q r : Prop), (p ∧ (q ∨ r)) = (p ∧ q ∨ p ∧ r)

axiom hol_RIGHT_OR_DISTRIB : 
  ∀ (p q r : Prop), ((p ∨ q) ∧ r) = (p ∧ r ∨ q ∧ r)

axiom hol_FORALL_SIMP : 
  ∀ {A : Type} [Nonempty A] (t : Prop), (∀ (x : A), t) = t

axiom hol_EXISTS_SIMP : 
  ∀ {A : Type} [Nonempty A] (t : Prop), (∃ (x : A), t) = t

axiom hol_EQ_CLAUSES : 
  ∀ (t : Prop), (True = t) = t ∧ (t = True) = t ∧ (False = t) = ¬t ∧ (t = False) = ¬t

axiom hol_NOT_CLAUSES_WEAK : 
  (¬True) = False ∧ (¬False) = True

axiom hol_AND_CLAUSES : 
  ∀ (t : Prop), (True ∧ t) = t ∧ (t ∧ True) = t ∧ (False ∧ t) = False ∧ (t ∧ False) = False ∧ (t ∧ t) = t

axiom hol_OR_CLAUSES : 
  ∀ (t : Prop), (True ∨ t) = True ∧ (t ∨ True) = True ∧ (False ∨ t) = t ∧ (t ∨ False) = t ∧ (t ∨ t) = t

axiom hol_IMP_CLAUSES : 
  ∀ (t : Prop), (True → t) = t ∧ (t → True) = True ∧ (False → t) = True ∧ (t → t) = True ∧ (t → False) = ¬t

axiom hol_EXISTS_UNIQUE_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A), (∃! x : A, P x) = ((∃ (x : A), P x) ∧ ∀ (x x' : A), P x ∧ P x' → x = x')

axiom hol_EXISTS_REFL : 
  ∀ {A : Type} [Nonempty A] (a : A), ∃ (x : A), x = a

axiom hol_EXISTS_UNIQUE_REFL : 
  ∀ {A : Type} [Nonempty A] (a : A), ∃! x : A, x = a

axiom hol_UNWIND_THM1 : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (a : A), (∃ (x : A), a = x ∧ P x) = P a

axiom hol_UNWIND_THM2 : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (a : A), (∃ (x : A), x = a ∧ P x) = P a

axiom hol_FORALL_UNWIND_THM2 : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (a : A), (∀ (x : A), x = a → P x) = P a

axiom hol_FORALL_UNWIND_THM1 : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (a : A), (∀ (x : A), a = x → P x) = P a

axiom hol_SWAP_FORALL_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B), (∀ (x : A) (y : B), P x y) = ∀ (y : B) (x : A), P x y

axiom hol_SWAP_EXISTS_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B), (∃ (x : A) (y : B), P x y) = ∃ (y : B) (x : A), P x y

axiom hol_FORALL_AND_THM : 
  ∀ {A : Type} [Nonempty A] (P Q : Set A), (∀ (x : A), P x ∧ Q x) = ((∀ (x : A), P x) ∧ ∀ (x : A), Q x)

axiom hol_AND_FORALL_THM : 
  ∀ {A : Type} [Nonempty A] (P Q : Set A), ((∀ (x : A), P x) ∧ ∀ (x : A), Q x) = ∀ (x : A), P x ∧ Q x

axiom hol_LEFT_AND_FORALL_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∀ (x : A), P x) ∧ Q) = ∀ (x : A), P x ∧ Q

axiom hol_RIGHT_AND_FORALL_THM : 
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P ∧ ∀ (x : A), Q x) = ∀ (x : A), P ∧ Q x

axiom hol_EXISTS_OR_THM : 
  ∀ {A : Type} [Nonempty A] (P Q : Set A), (∃ (x : A), P x ∨ Q x) = ((∃ (x : A), P x) ∨ ∃ (x : A), Q x)

axiom hol_OR_EXISTS_THM : 
  ∀ {A : Type} [Nonempty A] (P Q : Set A), ((∃ (x : A), P x) ∨ ∃ (x : A), Q x) = ∃ (x : A), P x ∨ Q x

axiom hol_LEFT_OR_EXISTS_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∃ (x : A), P x) ∨ Q) = ∃ (x : A), P x ∨ Q

axiom hol_RIGHT_OR_EXISTS_THM : 
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P ∨ ∃ (x : A), Q x) = ∃ (x : A), P ∨ Q x

axiom hol_LEFT_EXISTS_AND_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), (∃ (x : A), P x ∧ Q) = ((∃ (x : A), P x) ∧ Q)

axiom hol_RIGHT_EXISTS_AND_THM : 
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (∃ (x : A), P ∧ Q x) = (P ∧ ∃ (x : A), Q x)

axiom hol_TRIV_EXISTS_AND_THM : 
  ∀ {A : Type} [Nonempty A] (P Q : Prop), (∃ (x : A), P ∧ Q) = ((∃ (x : A), P) ∧ ∃ (x : A), Q)

axiom hol_LEFT_AND_EXISTS_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∃ (x : A), P x) ∧ Q) = ∃ (x : A), P x ∧ Q

axiom hol_RIGHT_AND_EXISTS_THM : 
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P ∧ ∃ (x : A), Q x) = ∃ (x : A), P ∧ Q x

axiom hol_TRIV_AND_EXISTS_THM : 
  ∀ {A : Type} [Nonempty A] (P Q : Prop), ((∃ (x : A), P) ∧ ∃ (x : A), Q) = ∃ (x : A), P ∧ Q

axiom hol_TRIV_FORALL_OR_THM : 
  ∀ {A : Type} [Nonempty A] (P Q : Prop), (∀ (x : A), P ∨ Q) = ((∀ (x : A), P) ∨ ∀ (x : A), Q)

axiom hol_TRIV_OR_FORALL_THM : 
  ∀ {A : Type} [Nonempty A] (P Q : Prop), ((∀ (x : A), P) ∨ ∀ (x : A), Q) = ∀ (x : A), P ∨ Q

axiom hol_RIGHT_IMP_FORALL_THM : 
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P → ∀ (x : A), Q x) = ∀ (x : A), P → Q x

axiom hol_RIGHT_FORALL_IMP_THM : 
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (∀ (x : A), P → Q x) = (P → ∀ (x : A), Q x)

axiom hol_LEFT_IMP_EXISTS_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∃ (x : A), P x) → Q) = ∀ (x : A), P x → Q

axiom hol_LEFT_FORALL_IMP_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), (∀ (x : A), P x → Q) = ((∃ (x : A), P x) → Q)

axiom hol_TRIV_FORALL_IMP_THM : 
  ∀ {A : Type} [Nonempty A] (P Q : Prop), (∀ (x : A), P → Q) = ((∃ (x : A), P) → ∀ (x : A), Q)

axiom hol_TRIV_EXISTS_IMP_THM : 
  ∀ {A : Type} [Nonempty A] (P Q : Prop), (∃ (x : A), P → Q) = ((∀ (x : A), P) → ∃ (x : A), Q)

axiom hol_MONO_FORALL : 
  ∀ {A : Type} [Nonempty A] (P Q : Set A), (∀ (x : A), P x → Q x) → (∀ (x : A), P x) → ∀ (x : A), Q x

axiom hol_MONO_EXISTS : 
  ∀ {A : Type} [Nonempty A] (P Q : Set A), (∀ (x : A), P x → Q x) → (∃ (x : A), P x) → ∃ (x : A), Q x

axiom hol_WLOG_RELATION : 
  ∀ {A : Type} [Nonempty A] (R' P : A → Set A),
    ((∀ (x y : A), P x y → P y x) ∧ (∀ (x y : A), R' x y ∨ R' y x) ∧ ∀ (x y : A), R' x y → P x y) → ∀ (x y : A), P x y

axiom hol_EXISTS_UNIQUE_ALT : 
  ∀ {A : Type} [Nonempty A] (P : Set A), (∃! x : A, P x) = ∃ (x : A), ∀ (y : A), P y = (x = y)

axiom hol_EXISTS_UNIQUE : 
  ∀ {A : Type} [Nonempty A] (P : Set A), (∃! x : A, P x) = ∃ (x : A), P x ∧ ∀ (y : A), P y → y = x

axiom hol_ETA_AX : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t : A → B), (fun (x : A) ↦ t x) = t

axiom hol_EQ_EXT : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f g : A → B), (∀ (x : A), f x = g x) → f = g

axiom hol_FUN_EQ_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f g : A → B), (f = g) = ∀ (x : A), f x = g x

axiom hol_SELECT_AX : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (x : A), P x → P (Classical.epsilon P)

axiom hol_EXISTS_THM : 
  ∀ {A : Type} [inst : Nonempty A], Exists = fun (P : Set A) ↦ P (Classical.epsilon P)

axiom hol_SELECT_REFL : 
  ∀ {A : Type} [inst : Nonempty A] (x : A), (Classical.epsilon fun (y : A) ↦ y = x) = x

axiom hol_SELECT_UNIQUE : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (x : A), (∀ (y : A), P y = (y = x)) → Classical.epsilon P = x

axiom hol_EXCLUDED_MIDDLE : 
  ∀ (t : Prop), t ∨ ¬t

axiom hol_BOOL_CASES_AX : 
  ∀ (t : Prop), t = True ∨ t = False

axiom hol_DE_MORGAN_THM : 
  ∀ (t1 t2 : Prop), (¬(t1 ∧ t2)) = (¬t1 ∨ ¬t2) ∧ (¬(t1 ∨ t2)) = (¬t1 ∧ ¬t2)

axiom hol_NOT_CLAUSES : 
  (∀ (t : Prop), (¬¬t) = t) ∧ (¬True) = False ∧ (¬False) = True

axiom hol_NOT_IMP : 
  ∀ (t1 t2 : Prop), (¬(t1 → t2)) = (t1 ∧ ¬t2)

axiom hol_CONTRAPOS_THM : 
  ∀ (t1 t2 : Prop), (¬t1 → ¬t2) = (t2 → t1)

axiom hol_NOT_EXISTS_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A), (¬∃ (x : A), P x) = ∀ (x : A), ¬P x

axiom hol_EXISTS_NOT_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A), (∃ (x : A), ¬P x) = ¬∀ (x : A), P x

axiom hol_NOT_FORALL_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A), (¬∀ (x : A), P x) = ∃ (x : A), ¬P x

axiom hol_FORALL_NOT_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A), (∀ (x : A), ¬P x) = ¬∃ (x : A), P x

axiom hol_FORALL_BOOL_THM : 
  ∀ (P : Set Prop), (∀ (b : Prop), P b) = (P True ∧ P False)

axiom hol_EXISTS_BOOL_THM : 
  ∀ (P : Set Prop), (∃ (b : Prop), P b) = (P True ∨ P False)

axiom hol_LEFT_FORALL_OR_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), (∀ (x : A), P x ∨ Q) = ((∀ (x : A), P x) ∨ Q)

axiom hol_RIGHT_FORALL_OR_THM : 
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (∀ (x : A), P ∨ Q x) = (P ∨ ∀ (x : A), Q x)

axiom hol_LEFT_OR_FORALL_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∀ (x : A), P x) ∨ Q) = ∀ (x : A), P x ∨ Q

axiom hol_RIGHT_OR_FORALL_THM : 
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P ∨ ∀ (x : A), Q x) = ∀ (x : A), P ∨ Q x

axiom hol_LEFT_IMP_FORALL_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∀ (x : A), P x) → Q) = ∃ (x : A), P x → Q

axiom hol_LEFT_EXISTS_IMP_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), (∃ (x : A), P x → Q) = ((∀ (x : A), P x) → Q)

axiom hol_RIGHT_IMP_EXISTS_THM : 
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P → ∃ (x : A), Q x) = ∃ (x : A), P → Q x

axiom hol_RIGHT_EXISTS_IMP_THM : 
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (∃ (x : A), P → Q x) = (P → ∃ (x : A), Q x)

axiom hol_COND_DEF : 
  ∀ {A : Type} [inst : Nonempty A],
    (fun (P : Prop) (x y : A) ↦ if P then x else y) = fun (t : Prop) (t1 t2 : A) ↦
      Classical.epsilon fun (x : A) ↦ (t = True → x = t1) ∧ (t = False → x = t2)

axiom hol_COND_CLAUSES : 
  ∀ {A : Type} [Nonempty A] (t1 t2 : A), (if True then t1 else t2) = t1 ∧ (if False then t1 else t2) = t2

axiom hol_COND_EXPAND : 
  ∀ (b t1 t2 : Prop), (if b then t1 else t2) = ((¬b ∨ t1) ∧ (b ∨ t2))

axiom hol_COND_ID : 
  ∀ {A : Type} [Nonempty A] (b : Prop) (t : A), (if b then t else t) = t

axiom hol_COND_RAND : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (b : Prop) (f : A → B) (x y : A),
    f (if b then x else y) = if b then f x else f y

axiom hol_COND_RATOR : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (b : Prop) (f g : A → B) (x : A),
    (if b then f else g) x = if b then f x else g x

axiom hol_COND_ABS : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (b : Prop) (f g : A → B),
    (fun (x : A) ↦ if b then f x else g x) = if b then f else g

axiom hol_COND_SWAP : 
  ∀ {A : Type} [Nonempty A] (p : Prop) (x y : A), (if ¬p then x else y) = if p then y else x

axiom hol_MONO_COND : 
  ∀ (A C b B D : Prop), (A → B) ∧ (C → D) → (if b then A else C) → if b then B else D

axiom hol_COND_ELIM_THM : 
  ∀ {A : Type} [Nonempty A] (x : A) (c : Prop) (P : Set A) (y : A), P (if c then x else y) = ((c → P x) ∧ (¬c → P y))

axiom hol_SKOLEM_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B),
    (∀ (x : A), ∃ (y : B), P x y) = ∃ (y : A → B), ∀ (x : A), P x (y x)

axiom hol_SKOLEM_THM_GEN : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set A) (R' : A → Set B),
    (∀ (x : A), P x → ∃ (y : B), R' x y) = ∃ (f : A → B), ∀ (x : A), P x → R' x (f x)

axiom hol_UNIQUE_SKOLEM_ALT : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B),
    (∀ (x : A), ∃! y : B, P x y) = ∃ (f : A → B), ∀ (x : A) (y : B), P x y = (f x = y)

axiom hol_UNIQUE_SKOLEM_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B),
    (∀ (x : A), ∃! y : B, P x y) = ∃! f : A → B, ∀ (x : A), P x (f x)

axiom hol_bool_INDUCT : 
  ∀ (P : Set Prop), P False ∧ P True → ∀ (x : Prop), P x

axiom hol_bool_RECURSION : 
  ∀ {A : Type} [Nonempty A] (a b : A), ∃ (f : Prop → A), f False = a ∧ f True = b

axiom hol_o_DEF : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : B → C) (g : A → B), f ∘ g = fun (x : A) ↦ f (g x)

axiom hol_I_DEF : 
  ∀ {A : Type} [Nonempty A], id = fun (x : A) ↦ x

axiom hol_o_THM : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : B → C) (g : A → B) (x : A), (f ∘ g) x = f (g x)

axiom hol_o_ASSOC : 
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] (f : C → D) (g : B → C) (h : A → B),
    f ∘ g ∘ h = (f ∘ g) ∘ h

axiom hol_I_THM : 
  ∀ {A : Type} [Nonempty A] (x : A), id x = x

axiom hol_I_O_ID : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B), id ∘ f = f ∧ f ∘ id = f

axiom hol_EXISTS_ONE_REP : 
  ∃ (b : Prop), b

axiom hol_one_DEF : 
  () = Classical.epsilon fun (x : Unit) ↦ True

axiom hol_one : 
  ∀ (v : Unit), v = ()

axiom hol_one_axiom : 
  ∀ {A : Type} [Nonempty A] (f g : A → Unit), f = g

axiom hol_one_INDUCT : 
  ∀ (P : Set Unit), P () → ∀ (x : Unit), P x

axiom hol_one_RECURSION : 
  ∀ {A : Type} [Nonempty A] (e : A), ∃ (fn : Unit → A), fn () = e

axiom hol_one_Axiom : 
  ∀ {A : Type} [Nonempty A] (e : A), ∃! fn : Unit → A, fn () = e

axiom hol_FORALL_ONE_THM : 
  ∀ (P : Set Unit), (∀ (x : Unit), P x) = P ()

axiom hol_EXISTS_ONE_THM : 
  ∀ (P : Set Unit), (∃ (x : Unit), P x) = P ()

axiom hol_ETA_ONE : 
  ∀ {A : Type} [Nonempty A] (f : Unit → A), (fun (x : Unit) ↦ f ()) = f

axiom hol_LET_DEF : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (x : A), f x = f x

axiom hol_LET_END_DEF : 
  ∀ {A : Type} [Nonempty A] (t : A), id t = t

axiom hol_GABS_DEF : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A), Classical.epsilon P = Classical.epsilon P

axiom hol_GEQ_DEF : 
  ∀ {A : Type} [Nonempty A] (a b : A), (a = b) = (a = b)

axiom hol__SEQPATTERN : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    _SEQPATTERN = fun (r s : A → Set B) (x : A) ↦ if ∃ (y : B), r x y then r x else s x

axiom hol__UNGUARDED_PATTERN : 
  (fun (p r : Prop) ↦ p ∧ r) = fun (p r : Prop) ↦ p ∧ r

axiom hol__GUARDED_PATTERN : 
  (fun (p g r : Prop) ↦ p ∧ g ∧ r) = fun (p g r : Prop) ↦ p ∧ g ∧ r

axiom hol__MATCH : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    _MATCH = fun (e : A) (r : A → Set B) ↦
      if ExistsUnique (r e) then Classical.epsilon (r e) else Classical.epsilon fun (z : B) ↦ False

axiom hol__FUNCTION : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    _FUNCTION = fun (r : A → Set B) (x : A) ↦
      if ExistsUnique (r x) then Classical.epsilon (r x) else Classical.epsilon fun (z : B) ↦ False

axiom hol_mk_pair_def : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (x : A) (y : B),
    mk_pair x y = fun (a : A) (b : B) ↦ a = x ∧ b = y

axiom hol_PAIR_EXISTS_THM : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B], ∃ (x : A → Set B) (a : A) (b : B), x = mk_pair a b

axiom hol_REP_ABS_PAIR : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (x : A) (y : B),
    REP_prod (ABS_prod (mk_pair x y)) = mk_pair x y

axiom hol_COMMA_DEF : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (x : A) (y : B), (x, y) = ABS_prod (mk_pair x y)

axiom hol_FST_DEF : 
  ∀ {A B : Type} [inst : Nonempty A] [Nonempty B] (p : A × B),
    p.1 = Classical.epsilon fun (x : A) ↦ ∃ (y : B), p = (x, y)

axiom hol_SND_DEF : 
  ∀ {A B : Type} [Nonempty A] [inst : Nonempty B] (p : A × B),
    p.2 = Classical.epsilon fun (y : B) ↦ ∃ (x : A), p = (x, y)

axiom hol_PAIR_EQ : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A) (y : B) (a : A) (b : B), ((x, y) = (a, b)) = (x = a ∧ y = b)

axiom hol_PAIR_SURJECTIVE : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (p : A × B), ∃ (x : A) (y : B), p = (x, y)

axiom hol_FST : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A) (y : B), (x, y).1 = x

axiom hol_SND : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A) (y : B), (x, y).2 = y

axiom hol_PAIR : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A × B), (x.1, x.2) = x

axiom hol_pair_INDUCT : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A × B)), (∀ (x : A) (y : B), P (x, y)) → ∀ (p : A × B), P p

axiom hol_pair_RECURSION : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (PAIR' : A → B → C),
    ∃ (fn : A × B → C), ∀ (a0 : A) (a1 : B), fn (a0, a1) = PAIR' a0 a1

axiom hol_CURRY_DEF : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : A × B → C) (x : A) (y : B), f (x, y) = f (x, y)

axiom hol_UNCURRY_DEF : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : A → B → C) (x : A) (y : B), f (x, y).1 (x, y).2 = f x y

axiom hol_PASSOC_DEF : 
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] (f : (A × B) × C → D) (x : A) (y : B) (z : C),
    f (((x, y, z).1, (x, y, z).2.1), (x, y, z).2.2) = f ((x, y), z)

axiom hol_FORALL_PAIR_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A × B)), (∀ (p : A × B), P p) = ∀ (p1 : A) (p2 : B), P (p1, p2)

axiom hol_EXISTS_PAIR_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A × B)), (∃ (p : A × B), P p) = ∃ (p1 : A) (p2 : B), P (p1, p2)

axiom hol_LAMBDA_PAIR_THM : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [inst : Nonempty C] (t : A × B → C),
    (fun (p : A × B) ↦ t p) = Classical.epsilon fun (f : A × B → C) ↦ ∀ (x : A) (y : B), f (x, y) = t (x, y)

axiom hol_LAMBDA_PAIR : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [inst : Nonempty C] (f : A → B → C),
    (Classical.epsilon fun (f' : A × B → C) ↦ ∀ (x : A) (y : B), f' (x, y) = f x y) = fun (p : A × B) ↦ f p.1 p.2

axiom hol_LAMBDA_TRIPLE_THM : 
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [inst : Nonempty D] (f : A × B × C → D),
    (fun (t : A × B × C) ↦ f t) =
      Classical.epsilon fun (f' : A × B × C → D) ↦ ∀ (x : A) (y : B) (z : C), f' (x, y, z) = f (x, y, z)

axiom hol_LAMBDA_TRIPLE : 
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [inst : Nonempty D] (f : A → B → C → D),
    (Classical.epsilon fun (f' : A × B × C → D) ↦ ∀ (x : A) (y : B) (z : C), f' (x, y, z) = f x y z) =
      fun (t : A × B × C) ↦ f t.1 t.2.1 t.2.2

axiom hol_PAIRED_ETA_THM : 
  ∀ {A B C D E : Type} [Nonempty A] [Nonempty B] [inst : Nonempty C] [inst_1 : Nonempty D] [inst_2 : Nonempty E],
    (∀ (f : A × B → C), (Classical.epsilon fun (f' : A × B → C) ↦ ∀ (x : A) (y : B), f' (x, y) = f (x, y)) = f) ∧
      (∀ (f : A × B × C → D),
          (Classical.epsilon fun (f' : A × B × C → D) ↦ ∀ (x : A) (y : B) (z : C), f' (x, y, z) = f (x, y, z)) = f) ∧
        ∀ (f : A × B × C × D → E),
          (Classical.epsilon fun (f' : A × B × C × D → E) ↦
              ∀ (w : A) (x : B) (y : C) (z : D), f' (w, x, y, z) = f (w, x, y, z)) =
            f

axiom hol_FORALL_UNCURRY : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set (A → B → C)),
    (∀ (f : A → B → C), P f) = ∀ (f : A × B → C), P fun (a : A) (b : B) ↦ f (a, b)

axiom hol_EXISTS_UNCURRY : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set (A → B → C)),
    (∃ (f : A → B → C), P f) = ∃ (f : A × B → C), P fun (a : A) (b : B) ↦ f (a, b)

axiom hol_EXISTS_CURRY : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [inst : Nonempty C] (P : Set (A × B → C)),
    (∃ (f : A × B → C), P f) =
      ∃ (f : A → B → C), P (Classical.epsilon fun (f' : A × B → C) ↦ ∀ (a : A) (b : B), f' (a, b) = f a b)

axiom hol_FORALL_CURRY : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [inst : Nonempty C] (P : Set (A × B → C)),
    (∀ (f : A × B → C), P f) =
      ∀ (f : A → B → C), P (Classical.epsilon fun (f' : A × B → C) ↦ ∀ (a : A) (b : B), f' (a, b) = f a b)

axiom hol_FORALL_UNPAIR_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B), (∀ (x : A) (y : B), P x y) = ∀ (z : A × B), P z.1 z.2

axiom hol_EXISTS_UNPAIR_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B), (∃ (x : A) (y : B), P x y) = ∃ (z : A × B), P z.1 z.2

axiom hol_FORALL_PAIR_FUN_THM : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set (A → B × C)),
    (∀ (f : A → B × C), P f) = ∀ (g : A → B) (h : A → C), P fun (a : A) ↦ (g a, h a)

axiom hol_EXISTS_PAIR_FUN_THM : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set (A → B × C)),
    (∃ (f : A → B × C), P f) = ∃ (g : A → B) (h : A → C), P fun (a : A) ↦ (g a, h a)

axiom hol_FORALL_UNPAIR_FUN_THM : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : (A → B) → Set (A → C)),
    (∀ (f : A → B) (g : A → C), P f g) = ∀ (h : A → B × C), P (Prod.fst ∘ h) (Prod.snd ∘ h)

axiom hol_EXISTS_UNPAIR_FUN_THM : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : (A → B) → Set (A → C)),
    (∃ (f : A → B) (g : A → C), P f g) = ∃ (h : A → B × C), P (Prod.fst ∘ h) (Prod.snd ∘ h)

axiom hol_EXISTS_SWAP_FUN_THM : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set (A → B → C)),
    (∃ (f : A → B → C), P f) = ∃ (f : B → A → C), P fun (a : A) (b : B) ↦ f b a

axiom hol_FORALL_PAIRED_THM : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : A → Set B),
    hol_FORALL (Classical.epsilon fun (f : Set (A × B)) ↦ ∀ (x : A) (y : B), f (x, y) = P x y) =
      ∀ (x : A) (y : B), P x y

axiom hol_EXISTS_PAIRED_THM : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B),
    Exists (Classical.epsilon fun (f : Set (A × B)) ↦ ∀ (x : A) (y : B), f (x, y) = P x y) = ∃ (x : A) (y : B), P x y

axiom hol_FORALL_TRIPLED_THM : 
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (P : A → B → Set C),
    hol_FORALL (Classical.epsilon fun (f : Set (A × B × C)) ↦ ∀ (x : A) (y : B) (z : C), f (x, y, z) = P x y z) =
      ∀ (x : A) (y : B) (z : C), P x y z

axiom hol_EXISTS_TRIPLED_THM : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : A → B → Set C),
    Exists (Classical.epsilon fun (f : Set (A × B × C)) ↦ ∀ (x : A) (y : B) (z : C), f (x, y, z) = P x y z) =
      ∃ (x : A) (y : B) (z : C), P x y z

axiom hol_CHOICE_UNPAIR_THM : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : A → Set B),
    Classical.epsilon (Classical.epsilon fun (f : Set (A × B)) ↦ ∀ (x : A) (y : B), f (x, y) = P x y) =
      Classical.epsilon fun (p : A × B) ↦ P p.1 p.2

axiom hol_CHOICE_PAIRED_THM : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : A → Set B) (Q : Set (A × B)),
    ((∃ (x : A) (y : B), P x y) ∧ ∀ (x : A) (y : B), P x y → Q (x, y)) →
      Q (Classical.epsilon (Classical.epsilon fun (f : Set (A × B)) ↦ ∀ (x : A) (y : B), f (x, y) = P x y))

axiom hol_ONE_ONE : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B), Function.Injective f = ∀ (x1 x2 : A), f x1 = f x2 → x1 = x2

axiom hol_ONTO : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B), (∀ (y : B), ∃ (x : A), y = f x) = ∀ (y : B), ∃ (x : A), y = f x

axiom hol_INFINITY_AX : 
  ∃ (f : ℕ → ℕ), Function.Injective f ∧ ¬∀ (y : ℕ), ∃ (x : ℕ), y = f x

axiom hol_IND_SUC_0_EXISTS : 
  ∃ (f : ℕ → ℕ) (z : ℕ), (∀ (x1 x2 : ℕ), (f x1 = f x2) = (x1 = x2)) ∧ ∀ (x : ℕ), ¬f x = z

axiom hol_NUM_REP_RULES : 
  NUM_REP IND_0 ∧ ∀ (i : ℕ), NUM_REP i → NUM_REP (IND_SUC i)

axiom hol_NUM_REP_CASES : 
  ∀ (a : ℕ), NUM_REP a = (a = IND_0 ∨ ∃ (i : ℕ), a = IND_SUC i ∧ NUM_REP i)

axiom hol_NUM_REP_INDUCT : 
  ∀ (NUM_REP' : Set ℕ),
    (NUM_REP' IND_0 ∧ ∀ (i : ℕ), NUM_REP' i → NUM_REP' (IND_SUC i)) → ∀ (a : ℕ), NUM_REP a → NUM_REP' a

axiom hol_ZERO_DEF : 
  (0 : ℕ) = mk_num IND_0

axiom hol_SUC_DEF : 
  ∀ (n : ℕ), n + (1 : ℕ) = mk_num (IND_SUC (dest_num n))

axiom hol_SUC_INJ : 
  ∀ (m n : ℕ), (m + (1 : ℕ) = n + (1 : ℕ)) = (m = n)

axiom hol_NOT_SUC : 
  ∀ (n : ℕ), ¬n + (1 : ℕ) = (0 : ℕ)

axiom hol_num_INDUCTION : 
  ∀ (P : Set ℕ), (P (0 : ℕ) ∧ ∀ (n : ℕ), P n → P (n + (1 : ℕ))) → ∀ (n : ℕ), P n

axiom hol_num_Axiom : 
  ∀ {A : Type} [Nonempty A] (e : A) (f : A → ℕ → A),
    ∃! fn : ℕ → A, fn (0 : ℕ) = e ∧ ∀ (n : ℕ), fn (n + (1 : ℕ)) = f (fn n) n

axiom hol_num_CASES : 
  ∀ (m : ℕ), m = (0 : ℕ) ∨ ∃ (n : ℕ), m = n + (1 : ℕ)

axiom hol_PRE : 
  (0 : ℕ) - (1 : ℕ) = (0 : ℕ) ∧ ∀ (n : ℕ), n + (1 : ℕ) - (1 : ℕ) = n

axiom hol_ADD : 
  (∀ (n : ℕ), (0 : ℕ) + n = n) ∧ ∀ (m n : ℕ), m + (1 : ℕ) + n = m + n + (1 : ℕ)

axiom hol_ADD_0 : 
  ∀ (m : ℕ), m + (0 : ℕ) = m

axiom hol_ADD_SUC : 
  ∀ (m n : ℕ), m + (n + (1 : ℕ)) = m + n + (1 : ℕ)

axiom hol_ADD_CLAUSES : 
  (∀ (n : ℕ), (0 : ℕ) + n = n) ∧
    (∀ (m : ℕ), m + (0 : ℕ) = m) ∧
      (∀ (m n : ℕ), m + (1 : ℕ) + n = m + n + (1 : ℕ)) ∧ ∀ (m n : ℕ), m + (n + (1 : ℕ)) = m + n + (1 : ℕ)

axiom hol_ADD_SYM : 
  ∀ (m n : ℕ), m + n = n + m

axiom hol_ADD_ASSOC : 
  ∀ (m n p : ℕ), m + (n + p) = m + n + p

axiom hol_ADD_AC : 
  ∀ (n m p : ℕ), m + n = n + m ∧ m + n + p = m + (n + p) ∧ m + (n + p) = n + (m + p)

axiom hol_ADD_EQ_0 : 
  ∀ (m n : ℕ), (m + n = (0 : ℕ)) = (m = (0 : ℕ) ∧ n = (0 : ℕ))

axiom hol_EQ_ADD_LCANCEL : 
  ∀ (m n p : ℕ), (m + n = m + p) = (n = p)

axiom hol_EQ_ADD_RCANCEL : 
  ∀ (m n p : ℕ), (m + p = n + p) = (m = n)

axiom hol_EQ_ADD_LCANCEL_0 : 
  ∀ (m n : ℕ), (m + n = m) = (n = (0 : ℕ))

axiom hol_EQ_ADD_RCANCEL_0 : 
  ∀ (m n : ℕ), (m + n = n) = (m = (0 : ℕ))

axiom hol_BIT0 : 
  ∀ (n : ℕ), n + n = n + n

axiom hol_BIT1 : 
  ∀ (n : ℕ), n + n + (1 : ℕ) = n + n + (1 : ℕ)

axiom hol_BIT0_THM : 
  ∀ (n : ℕ), n + n = n + n

axiom hol_BIT1_THM : 
  ∀ (n : ℕ), n + n + (1 : ℕ) = n + n + (1 : ℕ)

axiom hol_ONE : 
  (0 : ℕ) + (0 : ℕ) + (1 : ℕ) = (0 : ℕ) + (1 : ℕ)

axiom hol_TWO : 
  (0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) + (1 : ℕ)

axiom hol_ADD1 : 
  ∀ (m : ℕ), m + (1 : ℕ) = m + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_MULT : 
  (∀ (n : ℕ), (0 : ℕ) * n = (0 : ℕ)) ∧ ∀ (m n : ℕ), (m + (1 : ℕ)) * n = m * n + n

axiom hol_MULT_0 : 
  ∀ (m : ℕ), m * (0 : ℕ) = (0 : ℕ)

axiom hol_MULT_SUC : 
  ∀ (m n : ℕ), m * (n + (1 : ℕ)) = m + m * n

axiom hol_MULT_CLAUSES : 
  (∀ (n : ℕ), (0 : ℕ) * n = (0 : ℕ)) ∧
    (∀ (m : ℕ), m * (0 : ℕ) = (0 : ℕ)) ∧
      (∀ (n : ℕ), ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * n = n) ∧
        (∀ (m : ℕ), m * ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = m) ∧
          (∀ (m n : ℕ), (m + (1 : ℕ)) * n = m * n + n) ∧ ∀ (m n : ℕ), m * (n + (1 : ℕ)) = m + m * n

axiom hol_MULT_SYM : 
  ∀ (m n : ℕ), m * n = n * m

axiom hol_LEFT_ADD_DISTRIB : 
  ∀ (m n p : ℕ), m * (n + p) = m * n + m * p

axiom hol_RIGHT_ADD_DISTRIB : 
  ∀ (m n p : ℕ), (m + n) * p = m * p + n * p

axiom hol_MULT_ASSOC : 
  ∀ (m n p : ℕ), m * (n * p) = m * n * p

axiom hol_MULT_AC : 
  ∀ (n m p : ℕ), m * n = n * m ∧ m * n * p = m * (n * p) ∧ m * (n * p) = n * (m * p)

axiom hol_MULT_EQ_0 : 
  ∀ (m n : ℕ), (m * n = (0 : ℕ)) = (m = (0 : ℕ) ∨ n = (0 : ℕ))

axiom hol_EQ_MULT_LCANCEL : 
  ∀ (m n p : ℕ), (m * n = m * p) = (m = (0 : ℕ) ∨ n = p)

axiom hol_EQ_MULT_RCANCEL : 
  ∀ (m n p : ℕ), (m * p = n * p) = (m = n ∨ p = (0 : ℕ))

axiom hol_MULT_2 : 
  ∀ (n : ℕ), ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n = n + n

axiom hol_MULT_EQ_1 : 
  ∀ (m n : ℕ),
    (m * n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = (m = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∧ n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_EXP : 
  (∀ (m : ℕ), m ^ (0 : ℕ) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ ∀ (m n : ℕ), m ^ (n + (1 : ℕ)) = m * m ^ n

axiom hol_EXP_EQ_0 : 
  ∀ (m n : ℕ), (m ^ n = (0 : ℕ)) = (m = (0 : ℕ) ∧ ¬n = (0 : ℕ))

axiom hol_EXP_EQ_1 : 
  ∀ (x n : ℕ), (x ^ n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = (x = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ n = (0 : ℕ))

axiom hol_EXP_ZERO : 
  ∀ (n : ℕ), (0 : ℕ) ^ n = if n = (0 : ℕ) then (0 : ℕ) + (0 : ℕ) + (1 : ℕ) else (0 : ℕ)

axiom hol_EXP_ADD : 
  ∀ (m n p : ℕ), m ^ (n + p) = m ^ n * m ^ p

axiom hol_EXP_ONE : 
  ∀ (n : ℕ), ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ^ n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_EXP_1 : 
  ∀ (n : ℕ), n ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = n

axiom hol_EXP_2 : 
  ∀ (n : ℕ), n ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = n * n

axiom hol_MULT_EXP : 
  ∀ (p m n : ℕ), (m * n) ^ p = m ^ p * n ^ p

axiom hol_EXP_MULT : 
  ∀ (m n p : ℕ), m ^ (n * p) = (m ^ n) ^ p

axiom hol_EXP_EXP : 
  ∀ (x m n : ℕ), (x ^ m) ^ n = x ^ (m * n)

axiom hol_LE : 
  (∀ (m : ℕ), (m ≤ (0 : ℕ)) = (m = (0 : ℕ))) ∧ ∀ (m n : ℕ), (m ≤ n + (1 : ℕ)) = (m = n + (1 : ℕ) ∨ m ≤ n)

axiom hol_LT : 
  (∀ (m : ℕ), (m < (0 : ℕ)) = False) ∧ ∀ (m n : ℕ), (m < n + (1 : ℕ)) = (m = n ∨ m < n)

axiom hol_GE : 
  ∀ (n m : ℕ), (m ≥ n) = (n ≤ m)

axiom hol_GT : 
  ∀ (n m : ℕ), (m > n) = (n < m)

axiom hol_MAX : 
  ∀ (m n : ℕ), max m n = if m ≤ n then n else m

axiom hol_MIN : 
  ∀ (m n : ℕ), min m n = if m ≤ n then m else n

axiom hol_LE_SUC_LT : 
  ∀ (m n : ℕ), (m + (1 : ℕ) ≤ n) = (m < n)

axiom hol_LT_SUC_LE : 
  ∀ (m n : ℕ), (m < n + (1 : ℕ)) = (m ≤ n)

axiom hol_LE_SUC : 
  ∀ (m n : ℕ), (m + (1 : ℕ) ≤ n + (1 : ℕ)) = (m ≤ n)

axiom hol_LT_SUC : 
  ∀ (m n : ℕ), (m + (1 : ℕ) < n + (1 : ℕ)) = (m < n)

axiom hol_LE_0 : 
  ∀ (n : ℕ), (0 : ℕ) ≤ n

axiom hol_LT_0 : 
  ∀ (n : ℕ), (0 : ℕ) < n + (1 : ℕ)

axiom hol_LE_REFL : 
  ∀ (n : ℕ), n ≤ n

axiom hol_LT_REFL : 
  ∀ (n : ℕ), ¬n < n

axiom hol_LT_IMP_NE : 
  ∀ (m n : ℕ), m < n → ¬m = n

axiom hol_LE_ANTISYM : 
  ∀ (m n : ℕ), (m ≤ n ∧ n ≤ m) = (m = n)

axiom hol_LT_ANTISYM : 
  ∀ (m n : ℕ), ¬(m < n ∧ n < m)

axiom hol_LET_ANTISYM : 
  ∀ (m n : ℕ), ¬(m ≤ n ∧ n < m)

axiom hol_LTE_ANTISYM : 
  ∀ (m n : ℕ), ¬(m < n ∧ n ≤ m)

axiom hol_LE_TRANS : 
  ∀ (m n p : ℕ), m ≤ n ∧ n ≤ p → m ≤ p

axiom hol_LT_TRANS : 
  ∀ (m n p : ℕ), m < n ∧ n < p → m < p

axiom hol_LET_TRANS : 
  ∀ (m n p : ℕ), m ≤ n ∧ n < p → m < p

axiom hol_LTE_TRANS : 
  ∀ (m n p : ℕ), m < n ∧ n ≤ p → m < p

axiom hol_LE_CASES : 
  ∀ (m n : ℕ), m ≤ n ∨ n ≤ m

axiom hol_LT_CASES : 
  ∀ (m n : ℕ), m < n ∨ n < m ∨ m = n

axiom hol_LET_CASES : 
  ∀ (m n : ℕ), m ≤ n ∨ n < m

axiom hol_LTE_CASES : 
  ∀ (m n : ℕ), m < n ∨ n ≤ m

axiom hol_LE_LT : 
  ∀ (m n : ℕ), (m ≤ n) = (m < n ∨ m = n)

axiom hol_LT_LE : 
  ∀ (m n : ℕ), (m < n) = (m ≤ n ∧ ¬m = n)

axiom hol_NOT_LE : 
  ∀ (m n : ℕ), (¬m ≤ n) = (n < m)

axiom hol_NOT_LT : 
  ∀ (m n : ℕ), (¬m < n) = (n ≤ m)

axiom hol_LT_IMP_LE : 
  ∀ (m n : ℕ), m < n → m ≤ n

axiom hol_EQ_IMP_LE : 
  ∀ (m n : ℕ), m = n → m ≤ n

axiom hol_LT_NZ : 
  ∀ (n : ℕ), ((0 : ℕ) < n) = ¬n = (0 : ℕ)

axiom hol_LE_1 : 
  (∀ (n : ℕ), ¬n = (0 : ℕ) → (0 : ℕ) < n) ∧
    (∀ (n : ℕ), ¬n = (0 : ℕ) → (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n) ∧
      (∀ (n : ℕ), (0 : ℕ) < n → ¬n = (0 : ℕ)) ∧
        (∀ (n : ℕ), (0 : ℕ) < n → (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n) ∧
          (∀ (n : ℕ), (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n → (0 : ℕ) < n) ∧
            ∀ (n : ℕ), (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n → ¬n = (0 : ℕ)

axiom hol_LE_EXISTS : 
  ∀ (m n : ℕ), (m ≤ n) = ∃ (d : ℕ), n = m + d

axiom hol_LT_EXISTS : 
  ∀ (m n : ℕ), (m < n) = ∃ (d : ℕ), n = m + (d + (1 : ℕ))

axiom hol_LE_ADD : 
  ∀ (m n : ℕ), m ≤ m + n

axiom hol_LE_ADDR : 
  ∀ (m n : ℕ), n ≤ m + n

axiom hol_LT_ADD : 
  ∀ (m n : ℕ), (m < m + n) = ((0 : ℕ) < n)

axiom hol_LT_ADDR : 
  ∀ (m n : ℕ), (n < m + n) = ((0 : ℕ) < m)

axiom hol_LE_ADD_LCANCEL : 
  ∀ (m n p : ℕ), (m + n ≤ m + p) = (n ≤ p)

axiom hol_LE_ADD_RCANCEL : 
  ∀ (m n p : ℕ), (m + p ≤ n + p) = (m ≤ n)

axiom hol_LT_ADD_LCANCEL : 
  ∀ (m n p : ℕ), (m + n < m + p) = (n < p)

axiom hol_LT_ADD_RCANCEL : 
  ∀ (m n p : ℕ), (m + p < n + p) = (m < n)

axiom hol_LE_ADD2 : 
  ∀ (m n p q : ℕ), m ≤ p ∧ n ≤ q → m + n ≤ p + q

axiom hol_LET_ADD2 : 
  ∀ (m n p q : ℕ), m ≤ p ∧ n < q → m + n < p + q

axiom hol_LTE_ADD2 : 
  ∀ (m n p q : ℕ), m < p ∧ n ≤ q → m + n < p + q

axiom hol_LT_ADD2 : 
  ∀ (m n p q : ℕ), m < p ∧ n < q → m + n < p + q

axiom hol_LT_MULT : 
  ∀ (m n : ℕ), ((0 : ℕ) < m * n) = ((0 : ℕ) < m ∧ (0 : ℕ) < n)

axiom hol_LE_MULT2 : 
  ∀ (m n p q : ℕ), m ≤ n ∧ p ≤ q → m * p ≤ n * q

axiom hol_LT_LMULT : 
  ∀ (m n p : ℕ), ¬m = (0 : ℕ) ∧ n < p → m * n < m * p

axiom hol_LE_MULT_LCANCEL : 
  ∀ (m n p : ℕ), (m * n ≤ m * p) = (m = (0 : ℕ) ∨ n ≤ p)

axiom hol_LE_MULT_RCANCEL : 
  ∀ (m n p : ℕ), (m * p ≤ n * p) = (m ≤ n ∨ p = (0 : ℕ))

axiom hol_LT_MULT_LCANCEL : 
  ∀ (m n p : ℕ), (m * n < m * p) = (¬m = (0 : ℕ) ∧ n < p)

axiom hol_LT_MULT_RCANCEL : 
  ∀ (m n p : ℕ), (m * p < n * p) = (m < n ∧ ¬p = (0 : ℕ))

axiom hol_LT_MULT2 : 
  ∀ (m n p q : ℕ), m < n ∧ p < q → m * p < n * q

axiom hol_LE_SQUARE_REFL : 
  ∀ (n : ℕ), n ≤ n * n

axiom hol_LT_POW2_REFL : 
  ∀ (n : ℕ), n < ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ n

axiom hol_WLOG_LE : 
  ∀ (P : ℕ → Set ℕ), ((∀ (m n : ℕ), P m n = P n m) ∧ ∀ (m n : ℕ), m ≤ n → P m n) → ∀ (m n : ℕ), P m n

axiom hol_WLOG_LT : 
  ∀ (P : ℕ → Set ℕ),
    ((∀ (m : ℕ), P m m) ∧ (∀ (m n : ℕ), P m n = P n m) ∧ ∀ (m n : ℕ), m < n → P m n) → ∀ (m y : ℕ), P m y

axiom hol_WLOG_LE_3 : 
  ∀ (P : ℕ → ℕ → Set ℕ),
    ((∀ (x y z : ℕ), P x y z → P y x z ∧ P x z y) ∧ ∀ (x y z : ℕ), x ≤ y ∧ y ≤ z → P x y z) → ∀ (x y z : ℕ), P x y z

axiom hol_num_WF : 
  ∀ (P : Set ℕ), (∀ (n : ℕ), (∀ m < n, P m) → P n) → ∀ (n : ℕ), P n

axiom hol_num_WOP : 
  ∀ (P : Set ℕ), (∃ (n : ℕ), P n) = ∃ (n : ℕ), P n ∧ ∀ m < n, ¬P m

axiom hol_num_MAX : 
  ∀ (P : Set ℕ), ((∃ (x : ℕ), P x) ∧ ∃ (M : ℕ), ∀ (x : ℕ), P x → x ≤ M) = ∃ (m : ℕ), P m ∧ ∀ (x : ℕ), P x → x ≤ m

axiom hol_LE_INDUCT : 
  ∀ (P : ℕ → Set ℕ), ((∀ (m : ℕ), P m m) ∧ ∀ (m n : ℕ), m ≤ n ∧ P m n → P m (n + (1 : ℕ))) → ∀ (m n : ℕ), m ≤ n → P m n

axiom hol_num_INDUCTION_DOWN : 
  ∀ (P : Set ℕ) (m : ℕ),
    ((∀ (n : ℕ), m ≤ n → P n) ∧ ∀ (n : ℕ), n < m ∧ P (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) → P n) → ∀ (n : ℕ), P n

axiom hol_EVEN : 
  Even (0 : ℕ) = True ∧ ∀ (n : ℕ), Even (n + (1 : ℕ)) = ¬Even n

axiom hol_ODD : 
  Odd (0 : ℕ) = False ∧ ∀ (n : ℕ), Odd (n + (1 : ℕ)) = ¬Odd n

axiom hol_NOT_EVEN : 
  ∀ (n : ℕ), (¬Even n) = Odd n

axiom hol_NOT_ODD : 
  ∀ (n : ℕ), (¬Odd n) = Even n

axiom hol_EVEN_OR_ODD : 
  ∀ (n : ℕ), Even n ∨ Odd n

axiom hol_EVEN_AND_ODD : 
  ∀ (n : ℕ), ¬(Even n ∧ Odd n)

axiom hol_EVEN_ADD : 
  ∀ (m n : ℕ), Even (m + n) = (Even m = Even n)

axiom hol_EVEN_MULT : 
  ∀ (m n : ℕ), Even (m * n) = (Even m ∨ Even n)

axiom hol_EVEN_EXP : 
  ∀ (m n : ℕ), Even (m ^ n) = (Even m ∧ ¬n = (0 : ℕ))

axiom hol_ODD_ADD : 
  ∀ (m n : ℕ), Odd (m + n) = ¬Odd m = Odd n

axiom hol_ODD_MULT : 
  ∀ (m n : ℕ), Odd (m * n) = (Odd m ∧ Odd n)

axiom hol_ODD_EXP : 
  ∀ (m n : ℕ), Odd (m ^ n) = (Odd m ∨ n = (0 : ℕ))

axiom hol_EVEN_DOUBLE : 
  ∀ (n : ℕ), Even (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n)

axiom hol_ODD_DOUBLE : 
  ∀ (n : ℕ), Odd (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n + (1 : ℕ))

axiom hol_EVEN_EXISTS_LEMMA : 
  ∀ (n : ℕ),
    (Even n → ∃ (m : ℕ), n = ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m) ∧
      (¬Even n → ∃ (m : ℕ), n = ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m + (1 : ℕ))

axiom hol_EVEN_EXISTS : 
  ∀ (n : ℕ), Even n = ∃ (m : ℕ), n = ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m

axiom hol_ODD_EXISTS : 
  ∀ (n : ℕ), Odd n = ∃ (m : ℕ), n = ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m + (1 : ℕ)

axiom hol_EVEN_ODD_DECOMPOSITION : 
  ∀ (n : ℕ),
    (∃ (k : ℕ) (m : ℕ), Odd m ∧ n = ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ k * m) =
      ¬n = (0 : ℕ)

axiom hol_SUB : 
  (∀ (m : ℕ), m - (0 : ℕ) = m) ∧ ∀ (m n : ℕ), m - (n + (1 : ℕ)) = m - n - (1 : ℕ)

axiom hol_SUB_0 : 
  ∀ (m : ℕ), (0 : ℕ) - m = (0 : ℕ) ∧ m - (0 : ℕ) = m

axiom hol_SUB_PRESUC : 
  ∀ (m n : ℕ), m + (1 : ℕ) - n - (1 : ℕ) = m - n

axiom hol_SUB_SUC : 
  ∀ (m n : ℕ), m + (1 : ℕ) - (n + (1 : ℕ)) = m - n

axiom hol_SUB_REFL : 
  ∀ (n : ℕ), n - n = (0 : ℕ)

axiom hol_ADD_SUB : 
  ∀ (m n : ℕ), m + n - n = m

axiom hol_ADD_SUB2 : 
  ∀ (m n : ℕ), m + n - m = n

axiom hol_SUB_EQ_0 : 
  ∀ (m n : ℕ), (m - n = (0 : ℕ)) = (m ≤ n)

axiom hol_ADD_SUBR2 : 
  ∀ (m n : ℕ), m - (m + n) = (0 : ℕ)

axiom hol_ADD_SUBR : 
  ∀ (m n : ℕ), n - (m + n) = (0 : ℕ)

axiom hol_SUB_ADD : 
  ∀ (m n : ℕ), n ≤ m → m - n + n = m

axiom hol_SUB_ADD_LCANCEL : 
  ∀ (m n p : ℕ), m + n - (m + p) = n - p

axiom hol_SUB_ADD_RCANCEL : 
  ∀ (m n p : ℕ), m + p - (n + p) = m - n

axiom hol_LEFT_SUB_DISTRIB : 
  ∀ (m n p : ℕ), m * (n - p) = m * n - m * p

axiom hol_RIGHT_SUB_DISTRIB : 
  ∀ (m n p : ℕ), (m - n) * p = m * p - n * p

axiom hol_SUC_SUB1 : 
  ∀ (n : ℕ), n + (1 : ℕ) - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = n

axiom hol_EVEN_SUB : 
  ∀ (m n : ℕ), Even (m - n) = (m ≤ n ∨ Even m = Even n)

axiom hol_ODD_SUB : 
  ∀ (m n : ℕ), Odd (m - n) = (n < m ∧ ¬Odd m = Odd n)

axiom hol_FACT : 
  Nat.factorial (0 : ℕ) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∧ ∀ (n : ℕ), (n + (1 : ℕ)).factorial = (n + (1 : ℕ)) * n.factorial

axiom hol_FACT_LT : 
  ∀ (n : ℕ), (0 : ℕ) < n.factorial

axiom hol_FACT_LE : 
  ∀ (n : ℕ), (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n.factorial

axiom hol_FACT_NZ : 
  ∀ (n : ℕ), ¬n.factorial = (0 : ℕ)

axiom hol_FACT_MONO : 
  ∀ (m n : ℕ), m ≤ n → m.factorial ≤ n.factorial

axiom hol_EXP_LT_0 : 
  ∀ (n x : ℕ), ((0 : ℕ) < x ^ n) = (¬x = (0 : ℕ) ∨ n = (0 : ℕ))

axiom hol_LT_EXP : 
  ∀ (x m n : ℕ),
    (x ^ m < x ^ n) =
      ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x ∧ m < n ∨
        x = (0 : ℕ) ∧ ¬m = (0 : ℕ) ∧ n = (0 : ℕ))

axiom hol_LE_EXP : 
  ∀ (x m n : ℕ),
    (x ^ m ≤ x ^ n) = if x = (0 : ℕ) then m = (0 : ℕ) → n = (0 : ℕ) else x = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ m ≤ n

axiom hol_EQ_EXP : 
  ∀ (x m n : ℕ),
    (x ^ m = x ^ n) = if x = (0 : ℕ) then (m = (0 : ℕ)) = (n = (0 : ℕ)) else x = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ m = n

axiom hol_EXP_MONO_LE_IMP : 
  ∀ (x y n : ℕ), x ≤ y → x ^ n ≤ y ^ n

axiom hol_EXP_MONO_LT_IMP : 
  ∀ (x y n : ℕ), x < y ∧ ¬n = (0 : ℕ) → x ^ n < y ^ n

axiom hol_EXP_MONO_LE : 
  ∀ (x y n : ℕ), (x ^ n ≤ y ^ n) = (x ≤ y ∨ n = (0 : ℕ))

axiom hol_EXP_MONO_LT : 
  ∀ (x y n : ℕ), (x ^ n < y ^ n) = (x < y ∧ ¬n = (0 : ℕ))

axiom hol_EXP_MONO_EQ : 
  ∀ (x y n : ℕ), (x ^ n = y ^ n) = (x = y ∨ n = (0 : ℕ))

axiom hol_DIVMOD_EXIST : 
  ∀ (m n : ℕ), ¬n = (0 : ℕ) → ∃ (q : ℕ) (r : ℕ), m = q * n + r ∧ r < n

axiom hol_DIVMOD_EXIST_0 : 
  ∀ (m n : ℕ), ∃ (q : ℕ) (r : ℕ), if n = (0 : ℕ) then q = (0 : ℕ) ∧ r = m else m = q * n + r ∧ r < n

axiom hol_DIVISION : 
  ∀ (m n : ℕ), ¬n = (0 : ℕ) → m = m / n * n + m % n ∧ m % n < n

axiom hol_DIV_ZERO : 
  ∀ (n : ℕ), n / (0 : ℕ) = (0 : ℕ)

axiom hol_MOD_ZERO : 
  ∀ (n : ℕ), n % (0 : ℕ) = n

axiom hol_DIVISION_SIMP : 
  (∀ (m n : ℕ), m / n * n + m % n = m) ∧ ∀ (m n : ℕ), n * (m / n) + m % n = m

axiom hol_EQ_DIVMOD : 
  ∀ (p m n : ℕ), (m / p = n / p ∧ m % p = n % p) = (m = n)

axiom hol_MOD_LT_EQ : 
  ∀ (m n : ℕ), (m % n < n) = ¬n = (0 : ℕ)

axiom hol_MOD_LT_EQ_LT : 
  ∀ (m n : ℕ), (m % n < n) = ((0 : ℕ) < n)

axiom hol_DIVMOD_UNIQ_LEMMA : 
  ∀ (m n q1 r1 q2 r2 : ℕ), (m = q1 * n + r1 ∧ r1 < n) ∧ m = q2 * n + r2 ∧ r2 < n → q1 = q2 ∧ r1 = r2

axiom hol_DIVMOD_UNIQ : 
  ∀ (m n q r : ℕ), m = q * n + r ∧ r < n → m / n = q ∧ m % n = r

axiom hol_MOD_UNIQ : 
  ∀ (m n q r : ℕ), m = q * n + r ∧ r < n → m % n = r

axiom hol_DIV_UNIQ : 
  ∀ (m n q r : ℕ), m = q * n + r ∧ r < n → m / n = q

axiom hol_MOD_0 : 
  ∀ (n : ℕ), (0 : ℕ) % n = (0 : ℕ)

axiom hol_DIV_0 : 
  ∀ (n : ℕ), (0 : ℕ) / n = (0 : ℕ)

axiom hol_MOD_MULT : 
  ∀ (m n : ℕ), m * n % m = (0 : ℕ)

axiom hol_DIV_MULT : 
  ∀ (m n : ℕ), ¬m = (0 : ℕ) → m * n / m = n

axiom hol_MOD_LT : 
  ∀ (m n : ℕ), m < n → m % n = m

axiom hol_MOD_EQ_SELF : 
  ∀ (m n : ℕ), (m % n = m) = (n = (0 : ℕ) ∨ m < n)

axiom hol_MOD_CASES : 
  ∀ (n p : ℕ),
    n < ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * p → n % p = if n < p then n else n - p

axiom hol_MOD_ADD_CASES : 
  ∀ (m n p : ℕ), m < p ∧ n < p → (m + n) % p = if m + n < p then m + n else m + n - p

axiom hol_MOD_EQ : 
  ∀ (m n p q : ℕ), m = n + q * p → m % p = n % p

axiom hol_DIV_LE : 
  ∀ (m n : ℕ), m / n ≤ m

axiom hol_DIV_MUL_LE : 
  ∀ (m n : ℕ), n * (m / n) ≤ m

axiom hol_MOD_LE_TWICE : 
  ∀ (m n : ℕ), (0 : ℕ) < m ∧ m ≤ n → ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * (n % m) ≤ n

axiom hol_MOD_1 : 
  ∀ (n : ℕ), n % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = (0 : ℕ)

axiom hol_DIV_1 : 
  ∀ (n : ℕ), n / ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = n

axiom hol_DIV_LT : 
  ∀ (m n : ℕ), m < n → m / n = (0 : ℕ)

axiom hol_MOD_MOD : 
  ∀ (m n p : ℕ), m % (n * p) % n = m % n

axiom hol_MOD_MOD_REFL : 
  ∀ (m n : ℕ), m % n % n = m % n

axiom hol_MOD_MOD_LE : 
  ∀ (m n p : ℕ), ¬n = (0 : ℕ) ∧ n ≤ p → m % n % p = m % n

axiom hol_MOD_EVEN_2 : 
  ∀ (m n : ℕ),
    Even n →
      m % n % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        m % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_DIV_MULT2 : 
  ∀ (m n p : ℕ), ¬m = (0 : ℕ) → m * n / (m * p) = n / p

axiom hol_MOD_MULT2 : 
  ∀ (m n p : ℕ), m * n % (m * p) = m * (n % p)

axiom hol_MOD_EXISTS : 
  ∀ (m n : ℕ), (∃ (q : ℕ), m = n * q) = if n = (0 : ℕ) then m = (0 : ℕ) else m % n = (0 : ℕ)

axiom hol_LE_RDIV_EQ : 
  ∀ (a b n : ℕ), ¬a = (0 : ℕ) → (n ≤ b / a) = (a * n ≤ b)

axiom hol_RDIV_LT_EQ : 
  ∀ (a b n : ℕ), ¬a = (0 : ℕ) → (b / a < n) = (b < a * n)

axiom hol_LE_LDIV_EQ : 
  ∀ (a b n : ℕ), ¬a = (0 : ℕ) → (b / a ≤ n) = (b < a * (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_LDIV_LT_EQ : 
  ∀ (a b n : ℕ), ¬a = (0 : ℕ) → (n < b / a) = (a * (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ≤ b)

axiom hol_LE_LDIV : 
  ∀ (a b n : ℕ), ¬a = (0 : ℕ) ∧ b ≤ a * n → b / a ≤ n

axiom hol_DIV_MONO : 
  ∀ (m n p : ℕ), m ≤ n → m / p ≤ n / p

axiom hol_DIV_MONO_LT : 
  ∀ (m n p : ℕ), ¬p = (0 : ℕ) ∧ m + p ≤ n → m / p < n / p

axiom hol_DIV_EQ_0 : 
  ∀ (m n : ℕ), ¬n = (0 : ℕ) → (m / n = (0 : ℕ)) = (m < n)

axiom hol_MOD_DIV_EQ_0 : 
  ∀ (m n : ℕ), ¬n = (0 : ℕ) → m % n / n = (0 : ℕ)

axiom hol_MOD_EQ_0 : 
  ∀ (m n : ℕ), (m % n = (0 : ℕ)) = ∃ (q : ℕ), m = q * n

axiom hol_DIV_EQ_SELF : 
  ∀ (m n : ℕ), (m / n = m) = (m = (0 : ℕ) ∨ n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_MOD_REFL : 
  ∀ (n : ℕ), n % n = (0 : ℕ)

axiom hol_EVEN_MOD : 
  ∀ (n : ℕ), Even n = (n % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (0 : ℕ))

axiom hol_ODD_MOD : 
  ∀ (n : ℕ), Odd n = (n % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_MOD_2_CASES : 
  ∀ (n : ℕ),
    n % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      if Even n then (0 : ℕ) else (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_EVEN_MOD_EVEN : 
  ∀ (m n : ℕ), Even n → Even (m % n) = Even m

axiom hol_ODD_MOD_EVEN : 
  ∀ (m n : ℕ), Even n → Odd (m % n) = Odd m

axiom hol_HALF_DOUBLE : 
  (∀ (n : ℕ),
      ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n /
          ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        n) ∧
    ∀ (n : ℕ),
      n * ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) /
          ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        n

axiom hol_DOUBLE_HALF : 
  (∀ (n : ℕ),
      Even n →
        ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) *
            (n / ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) =
          n) ∧
    ∀ (n : ℕ),
      Even n →
        n / ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) *
            ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
          n

axiom hol_MOD_MULT_RMOD : 
  ∀ (m n p : ℕ), m * (p % n) % n = m * p % n

axiom hol_MOD_MULT_LMOD : 
  ∀ (m n p : ℕ), m % n * p % n = m * p % n

axiom hol_MOD_MULT_MOD2 : 
  ∀ (m n p : ℕ), m % n * (p % n) % n = m * p % n

axiom hol_MOD_EXP_MOD : 
  ∀ (m n p : ℕ), (m % n) ^ p % n = m ^ p % n

axiom hol_MOD_MULT_ADD : 
  (∀ (m n p : ℕ), (m * n + p) % n = p % n) ∧
    (∀ (m n p : ℕ), (n * m + p) % n = p % n) ∧
      (∀ (m n p : ℕ), (p + m * n) % n = p % n) ∧ ∀ (m n p : ℕ), (p + n * m) % n = p % n

axiom hol_DIV_MULT_ADD : 
  (∀ (a b n : ℕ), ¬n = (0 : ℕ) → (a * n + b) / n = a + b / n) ∧
    (∀ (a b n : ℕ), ¬n = (0 : ℕ) → (n * a + b) / n = a + b / n) ∧
      (∀ (a b n : ℕ), ¬n = (0 : ℕ) → (b + a * n) / n = b / n + a) ∧
        ∀ (a b n : ℕ), ¬n = (0 : ℕ) → (b + n * a) / n = b / n + a

axiom hol_MOD_ADD_MOD : 
  ∀ (a b n : ℕ), (a % n + b % n) % n = (a + b) % n

axiom hol_DIV_ADD_MOD : 
  ∀ (a b n : ℕ), ¬n = (0 : ℕ) → ((a + b) % n = a % n + b % n) = ((a + b) / n = a / n + b / n)

axiom hol_MOD_ADD_EQ_EQ : 
  ∀ (n x y : ℕ), ((x + y) % n = x % n + y % n) = (n = (0 : ℕ) ∨ x % n + y % n < n)

axiom hol_DIV_ADD_EQ_EQ : 
  ∀ (n x y : ℕ), ((x + y) / n = x / n + y / n) = (n = (0 : ℕ) ∨ x % n + y % n < n)

axiom hol_DIV_ADD_EQ : 
  ∀ (n x y : ℕ), x % n + y % n < n → (x + y) / n = x / n + y / n

axiom hol_MOD_ADD_EQ : 
  ∀ (n x y : ℕ), x % n + y % n < n → (x + y) % n = x % n + y % n

axiom hol_DIV_REFL : 
  ∀ (n : ℕ), ¬n = (0 : ℕ) → n / n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_MOD_LE : 
  ∀ (m n : ℕ), m % n ≤ m

axiom hol_DIV_MONO2 : 
  ∀ (m n p : ℕ), ¬p = (0 : ℕ) ∧ p ≤ m → n / m ≤ n / p

axiom hol_DIV_LE_EXCLUSION : 
  ∀ (a b c d : ℕ), ¬b = (0 : ℕ) ∧ b * c < (a + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * d → c / d ≤ a / b

axiom hol_DIV_EQ_EXCLUSION : 
  ∀ (a b c d : ℕ),
    b * c < (a + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * d ∧ a * d < (c + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * b → a / b = c / d

axiom hol_MULT_DIV_LE : 
  ∀ (m n p : ℕ), m * (n / p) ≤ m * n / p

axiom hol_DIV_DIV : 
  ∀ (m n p : ℕ), m / n / p = m / (n * p)

axiom hol_DIV_MOD : 
  ∀ (m n p : ℕ), m / n % p = m % (n * p) / n

axiom hol_MOD_MULT_MOD : 
  ∀ (m n p : ℕ), m % (n * p) = n * (m / n % p) + m % n

axiom hol_MOD_MOD_EXP_MIN : 
  ∀ (x p m n : ℕ), x % p ^ m % p ^ n = x % p ^ min m n

axiom hol_MOD_EXP : 
  ∀ (m n p : ℕ), ¬m = (0 : ℕ) → m ^ n % m ^ p = if p ≤ n ∨ m = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) then (0 : ℕ) else m ^ n

axiom hol_DIV_EXP : 
  ∀ (m n p : ℕ),
    ¬m = (0 : ℕ) →
      m ^ n / m ^ p =
        if p ≤ n then m ^ (n - p) else if m = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) then (0 : ℕ) + (0 : ℕ) + (1 : ℕ) else (0 : ℕ)

axiom hol_FORALL_LT_MOD_THM : 
  ∀ (P : Set ℕ) (n : ℕ), (∀ a < n, P a) = (n = (0 : ℕ) ∨ ∀ (a : ℕ), P (a % n))

axiom hol_FORALL_MOD_THM : 
  ∀ (P : Set ℕ) (n : ℕ), ¬n = (0 : ℕ) → (∀ (a : ℕ), P (a % n)) = ∀ a < n, P a

axiom hol_EXISTS_LT_MOD_THM : 
  ∀ (P : Set ℕ) (n : ℕ), (∃ a < n, P a) = (¬n = (0 : ℕ) ∧ ∃ (a : ℕ), P (a % n))

axiom hol_EXISTS_MOD_THM : 
  ∀ (P : Set ℕ) (n : ℕ), ¬n = (0 : ℕ) → (∃ (a : ℕ), P (a % n)) = ∃ a < n, P a

axiom hol_PRE_ELIM_THM : 
  ∀ (n : ℕ) (P : Set ℕ), P (n - (1 : ℕ)) = ∀ (m : ℕ), n = m + (1 : ℕ) ∨ m = (0 : ℕ) ∧ n = (0 : ℕ) → P m

axiom hol_SUB_ELIM_THM : 
  ∀ (a b : ℕ) (P : Set ℕ), P (a - b) = ∀ (d : ℕ), a = b + d ∨ a < b ∧ d = (0 : ℕ) → P d

axiom hol_DIVMOD_ELIM_THM : 
  ∀ (m n : ℕ) (P : ℕ → Set ℕ),
    P (m / n) (m % n) = ∀ (q r : ℕ), n = (0 : ℕ) ∧ q = (0 : ℕ) ∧ r = m ∨ m = q * n + r ∧ r < n → P q r

axiom hol_minimal : 
  ∀ (P : Set ℕ),
    (Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) = Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m

axiom hol_MINIMAL : 
  ∀ (P : Set ℕ),
    (∃ (n : ℕ), P n) =
      (P (Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) ∧
        ∀ m < Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m, ¬P m)

axiom hol_MINIMAL_UNIQUE : 
  ∀ (P : Set ℕ) (n : ℕ), (P n ∧ ∀ m < n, ¬P m) → (Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) = n

axiom hol_LE_MINIMAL : 
  ∀ (P : Set ℕ) (n : ℕ),
    (∃ (r : ℕ), P r) → (n ≤ Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) = ∀ (i : ℕ), P i → n ≤ i

axiom hol_MINIMAL_LE : 
  ∀ (P : Set ℕ) (n : ℕ), (∃ (r : ℕ), P r) → ((Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) ≤ n) = ∃ i ≤ n, P i

axiom hol_MINIMAL_UBOUND : 
  ∀ (P : Set ℕ) (n : ℕ), P n → (Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) ≤ n

axiom hol_MINIMAL_LBOUND : 
  ∀ (P : Set ℕ) (n : ℕ), ((∃ (r : ℕ), P r) ∧ ∀ m < n, ¬P m) → n ≤ Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m

axiom hol_MINIMAL_MONO : 
  ∀ (P Q : Set ℕ),
    ((∃ (n : ℕ), P n) ∧ ∀ (n : ℕ), P n → Q n) →
      (Classical.epsilon fun (n : ℕ) ↦ Q n ∧ ∀ m < n, ¬Q m) ≤ Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m

axiom hol_TRANSITIVE_STEPWISE_LT_EQ : 
  ∀ (R' : ℕ → Set ℕ),
    (∀ (x y z : ℕ), R' x y ∧ R' y z → R' x z) → (∀ (m n : ℕ), m < n → R' m n) = ∀ (n : ℕ), R' n (n + (1 : ℕ))

axiom hol_TRANSITIVE_STEPWISE_LT : 
  ∀ (R' : ℕ → Set ℕ),
    ((∀ (x y z : ℕ), R' x y ∧ R' y z → R' x z) ∧ ∀ (n : ℕ), R' n (n + (1 : ℕ))) → ∀ (m n : ℕ), m < n → R' m n

axiom hol_TRANSITIVE_STEPWISE_LE_EQ : 
  ∀ (R' : ℕ → Set ℕ),
    ((∀ (x : ℕ), R' x x) ∧ ∀ (x y z : ℕ), R' x y ∧ R' y z → R' x z) →
      (∀ (m n : ℕ), m ≤ n → R' m n) = ∀ (n : ℕ), R' n (n + (1 : ℕ))

axiom hol_TRANSITIVE_STEPWISE_LE : 
  ∀ (R' : ℕ → Set ℕ),
    ((∀ (x : ℕ), R' x x) ∧ (∀ (x y z : ℕ), R' x y ∧ R' y z → R' x z) ∧ ∀ (n : ℕ), R' n (n + (1 : ℕ))) →
      ∀ (m n : ℕ), m ≤ n → R' m n

axiom hol_DEPENDENT_CHOICE_FIXED : 
  ∀ {A : Type} [Nonempty A] (P : ℕ → Set A) (R' : ℕ → A → Set A) (a : A),
    (P (0 : ℕ) a ∧ ∀ (n : ℕ) (x : A), P n x → ∃ (y : A), P (n + (1 : ℕ)) y ∧ R' n x y) →
      ∃ (f : ℕ → A), f (0 : ℕ) = a ∧ (∀ (n : ℕ), P n (f n)) ∧ ∀ (n : ℕ), R' n (f n) (f (n + (1 : ℕ)))

axiom hol_DEPENDENT_CHOICE : 
  ∀ {A : Type} [Nonempty A] (P : ℕ → Set A) (R' : ℕ → A → Set A),
    ((∃ (a : A), P (0 : ℕ) a) ∧ ∀ (n : ℕ) (x : A), P n x → ∃ (y : A), P (n + (1 : ℕ)) y ∧ R' n x y) →
      ∃ (f : ℕ → A), (∀ (n : ℕ), P n (f n)) ∧ ∀ (n : ℕ), R' n (f n) (f (n + (1 : ℕ)))

axiom hol_WF : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    WellFounded lt2 = ∀ (P : Set A), (∃ (x : A), P x) → ∃ (x : A), P x ∧ ∀ (y : A), lt2 y x → ¬P y

axiom hol_WF_EQ : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    WellFounded lt2 = ∀ (P : Set A), (∃ (x : A), P x) = ∃ (x : A), P x ∧ ∀ (y : A), lt2 y x → ¬P y

axiom hol_WF_IND : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    WellFounded lt2 = ∀ (P : Set A), (∀ (x : A), (∀ (y : A), lt2 y x → P y) → P x) → ∀ (x : A), P x

axiom hol_WF_DCHAIN : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A), WellFounded lt2 = ¬∃ (s : ℕ → A), ∀ (n : ℕ), lt2 (s (n + (1 : ℕ))) (s n)

axiom hol_WF_DHAIN_TRANSITIVE : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    (∀ (x y z : A), lt2 x y ∧ lt2 y z → lt2 x z) →
      WellFounded lt2 = ¬∃ (s : ℕ → A), ∀ (i j : ℕ), i < j → lt2 (s j) (s i)

axiom hol_WF_UREC : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A),
    WellFounded lt2 →
      ∀ (H : (A → B) → A → B),
        (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) →
          ∀ (f g : A → B), ((∀ (x : A), f x = H f x) ∧ ∀ (x : A), g x = H g x) → f = g

axiom hol_WF_UREC_WF : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    (∀ (H : Set A → Set A),
        (∀ (f g : Set A) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) →
          ∀ (f g : Set A), ((∀ (x : A), f x = H f x) ∧ ∀ (x : A), g x = H g x) → f = g) →
      WellFounded lt2

axiom hol_WF_REC_INVARIANT : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A),
    WellFounded lt2 →
      ∀ (H : (A → B) → A → B) (S' : A → Set B),
        (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z ∧ S' z (f z)) → H f x = H g x ∧ S' x (H f x)) →
          ∃ (f : A → B), ∀ (x : A), f x = H f x

axiom hol_WF_REC : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A),
    WellFounded lt2 →
      ∀ (H : (A → B) → A → B),
        (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) →
          ∃ (f : A → B), ∀ (x : A), f x = H f x

axiom hol_WF_REC_WF : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    (∀ (H : (A → ℕ) → A → ℕ),
        (∀ (f g : A → ℕ) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) →
          ∃ (f : A → ℕ), ∀ (x : A), f x = H f x) →
      WellFounded lt2

axiom hol_WF_EREC : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A),
    WellFounded lt2 →
      ∀ (H : (A → B) → A → B),
        (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) →
          ∃! f : A → B, ∀ (x : A), f x = H f x

axiom hol_WF_REC_EXISTS : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A),
    WellFounded lt2 →
      ∀ (P : (A → B) → A → Set B),
        ((∀ (f g : A → B) (x : A) (y : B), (∀ (z : A), lt2 z x → f z = g z) → P f x y = P g x y) ∧
            ∀ (f : A → B) (x : A), (∀ (z : A), lt2 z x → P f z (f z)) → ∃ (y : B), P f x y) →
          ∃ (f : A → B), ∀ (x : A), P f x (f x)

axiom hol_WF_SUBSET : 
  ∀ {A : Type} [Nonempty A] (lt2 lt3 : A → Set A), (∀ (x y : A), lt2 x y → lt3 x y) ∧ WellFounded lt3 → WellFounded lt2

axiom hol_WF_RESTRICT : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A) (P : Set A),
    WellFounded lt2 → WellFounded fun (x y : A) ↦ P x ∧ P y ∧ lt2 x y

axiom hol_WF_MEASURE_GEN : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : B → Set B) (m : A → B),
    WellFounded lt2 → WellFounded fun (x x' : A) ↦ lt2 (m x) (m x')

axiom hol_WF_LEX_DEPENDENT : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (R' : A → Set A) (S' : A → B → Set B),
    (WellFounded R' ∧ ∀ (a : A), WellFounded (S' a)) →
      WellFounded
        (Classical.epsilon fun (f : A × B → Set (A × B)) ↦
          ∀ (r1 : A) (s1 : B),
            f (r1, s1) =
              Classical.epsilon fun (f' : Set (A × B)) ↦
                ∀ (r2 : A) (s2 : B), f' (r2, s2) = (R' r1 r2 ∨ r1 = r2 ∧ S' r1 s1 s2))

axiom hol_WF_LEX : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (R' : A → Set A) (S' : B → Set B),
    WellFounded R' ∧ WellFounded S' →
      WellFounded
        (Classical.epsilon fun (f : A × B → Set (A × B)) ↦
          ∀ (r1 : A) (s1 : B),
            f (r1, s1) =
              Classical.epsilon fun (f' : Set (A × B)) ↦
                ∀ (r2 : A) (s2 : B), f' (r2, s2) = (R' r1 r2 ∨ r1 = r2 ∧ S' s1 s2))

axiom hol_WF_POINTWISE : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A) (lt3 : B → Set B),
    WellFounded lt2 ∧ WellFounded lt3 →
      WellFounded
        (Classical.epsilon fun (f : A × B → Set (A × B)) ↦
          ∀ (x1 : A) (y1 : B),
            f (x1, y1) =
              Classical.epsilon fun (f' : Set (A × B)) ↦ ∀ (x2 : A) (y2 : B), f' (x2, y2) = (lt2 x1 x2 ∧ lt3 y1 y2))

axiom hol_WF_num : 
  WellFounded fun (x1 x2 : ℕ) ↦ x1 < x2

axiom hol_WF_REC_num : 
  ∀ {A : Type} [Nonempty A] (H : (ℕ → A) → ℕ → A),
    (∀ (f g : ℕ → A) (n : ℕ), (∀ m < n, f m = g m) → H f n = H g n) → ∃ (f : ℕ → A), ∀ (n : ℕ), f n = H f n

axiom hol_MEASURE : 
  ∀ {A : Type} [Nonempty A] (m : A → ℕ), (fun (x y : A) ↦ m x < m y) = fun (x y : A) ↦ m x < m y

axiom hol_WF_MEASURE : 
  ∀ {A : Type} [Nonempty A] (m : A → ℕ), WellFounded fun (x y : A) ↦ m x < m y

axiom hol_MEASURE_LE : 
  ∀ {A : Type} [Nonempty A] (a b : A) (m : A → ℕ), (∀ (y : A), m y < m a → m y < m b) = (m a ≤ m b)

axiom hol_WF_ANTISYM : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A) (x y : A), WellFounded lt2 → ¬(lt2 x y ∧ lt2 y x)

axiom hol_WF_REFL : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A) (x : A), WellFounded lt2 → ¬lt2 x x

axiom hol_WF_FALSE : 
  ∀ {A : Type} [Nonempty A], WellFounded fun (x y : A) ↦ False

axiom hol_MINIMAL_BAD_SEQUENCE : 
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A) (bad : Set (ℕ → A)),
    (WellFounded lt2 ∧
        (∀ (x : ℕ → A), ¬bad x → ∃ (n : ℕ), ∀ (y : ℕ → A), (∀ k < n, y k = x k) → ¬bad y) ∧ ∃ (x : ℕ → A), bad x) →
      ∃ (y : ℕ → A), bad y ∧ ∀ (z : ℕ → A) (n : ℕ), (bad z ∧ ∀ k < n, z k = y k) → ¬lt2 (z n) (y n)

axiom hol_WF_REC_TAIL : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set A) (g : A → A) (h : A → B),
    ∃ (f : A → B), ∀ (x : A), f x = if P x then f (g x) else h x

axiom hol_WF_REC_TAIL_GENERAL : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A) (P : (A → B) → Set A) (G : (A → B) → A → A)
    (H : (A → B) → A → B),
    (WellFounded lt2 ∧
        (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z) → P f x = P g x ∧ G f x = G g x ∧ H f x = H g x) ∧
          (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) ∧
            ∀ (f : A → B) (x y : A), P f x ∧ lt2 y (G f x) → lt2 y x) →
      ∃ (f : A → B), ∀ (x : A), f x = if P f x then f (G f x) else H f x

axiom hol_ARITH_ZERO : 
  (0 : ℕ) = (0 : ℕ) ∧ (0 : ℕ) + (0 : ℕ) = (0 : ℕ)

axiom hol_BIT0_0 : 
  (0 : ℕ) + (0 : ℕ) = (0 : ℕ)

axiom hol_BIT1_0 : 
  (0 : ℕ) + (0 : ℕ) + (1 : ℕ) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_ARITH_SUC : 
  (∀ (n : ℕ), n + (1 : ℕ) = n + (1 : ℕ)) ∧
    (0 : ℕ) + (1 : ℕ) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∧
      (∀ (n : ℕ), n + n + (1 : ℕ) = n + n + (1 : ℕ)) ∧
        ∀ (n : ℕ), n + n + (1 : ℕ) + (1 : ℕ) = n + (1 : ℕ) + (n + (1 : ℕ))

axiom hol_ARITH_PRE : 
  (∀ (n : ℕ), n - (1 : ℕ) = n - (1 : ℕ)) ∧
    (0 : ℕ) - (1 : ℕ) = (0 : ℕ) ∧
      (∀ (n : ℕ), n + n - (1 : ℕ) = if n = (0 : ℕ) then (0 : ℕ) else n - (1 : ℕ) + (n - (1 : ℕ)) + (1 : ℕ)) ∧
        ∀ (n : ℕ), n + n + (1 : ℕ) - (1 : ℕ) = n + n

axiom hol_ARITH_ADD : 
  (∀ (m n : ℕ), m + n = m + n) ∧
    (0 : ℕ) + (0 : ℕ) = (0 : ℕ) ∧
      (∀ (n : ℕ), (0 : ℕ) + (n + n) = n + n) ∧
        (∀ (n : ℕ), (0 : ℕ) + (n + n + (1 : ℕ)) = n + n + (1 : ℕ)) ∧
          (∀ (n : ℕ), n + n + (0 : ℕ) = n + n) ∧
            (∀ (n : ℕ), n + n + (1 : ℕ) + (0 : ℕ) = n + n + (1 : ℕ)) ∧
              (∀ (m n : ℕ), m + m + (n + n) = m + n + (m + n)) ∧
                (∀ (m n : ℕ), m + m + (n + n + (1 : ℕ)) = m + n + (m + n) + (1 : ℕ)) ∧
                  (∀ (m n : ℕ), m + m + (1 : ℕ) + (n + n) = m + n + (m + n) + (1 : ℕ)) ∧
                    ∀ (m n : ℕ), m + m + (1 : ℕ) + (n + n + (1 : ℕ)) = m + n + (1 : ℕ) + (m + n + (1 : ℕ))

axiom hol_ARITH_MULT : 
  (∀ (m n : ℕ), m * n = m * n) ∧
    (0 : ℕ) * (0 : ℕ) = (0 : ℕ) ∧
      (∀ (n : ℕ), (0 : ℕ) * (n + n) = (0 : ℕ)) ∧
        (∀ (n : ℕ), (0 : ℕ) * (n + n + (1 : ℕ)) = (0 : ℕ)) ∧
          (∀ (n : ℕ), (n + n) * (0 : ℕ) = (0 : ℕ)) ∧
            (∀ (n : ℕ), (n + n + (1 : ℕ)) * (0 : ℕ) = (0 : ℕ)) ∧
              (∀ (m n : ℕ), (m + m) * (n + n) = m * n + m * n + (m * n + m * n)) ∧
                (∀ (m n : ℕ), (m + m) * (n + n + (1 : ℕ)) = m + m + (m * n + m * n + (m * n + m * n))) ∧
                  (∀ (m n : ℕ), (m + m + (1 : ℕ)) * (n + n) = n + n + (m * n + m * n + (m * n + m * n))) ∧
                    ∀ (m n : ℕ),
                      (m + m + (1 : ℕ)) * (n + n + (1 : ℕ)) =
                        m + m + (1 : ℕ) + (n + n + (m * n + m * n + (m * n + m * n)))

axiom hol_ARITH_EXP : 
  (∀ (m n : ℕ), m ^ n = m ^ n) ∧
    (0 : ℕ) ^ (0 : ℕ) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∧
      (∀ (m : ℕ), (m + m) ^ (0 : ℕ) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧
        (∀ (m : ℕ), (m + m + (1 : ℕ)) ^ (0 : ℕ) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧
          (∀ (n : ℕ), (0 : ℕ) ^ (n + n) = (0 : ℕ) ^ n * (0 : ℕ) ^ n) ∧
            (∀ (m n : ℕ), (m + m) ^ (n + n) = (m + m) ^ n * (m + m) ^ n) ∧
              (∀ (m n : ℕ), (m + m + (1 : ℕ)) ^ (n + n) = (m + m + (1 : ℕ)) ^ n * (m + m + (1 : ℕ)) ^ n) ∧
                (∀ (n : ℕ), (0 : ℕ) ^ (n + n + (1 : ℕ)) = (0 : ℕ)) ∧
                  (∀ (m n : ℕ), (m + m) ^ (n + n + (1 : ℕ)) = (m + m) * ((m + m) ^ n * (m + m) ^ n)) ∧
                    ∀ (m n : ℕ),
                      (m + m + (1 : ℕ)) ^ (n + n + (1 : ℕ)) =
                        (m + m + (1 : ℕ)) * ((m + m + (1 : ℕ)) ^ n * (m + m + (1 : ℕ)) ^ n)

axiom hol_ARITH_EVEN : 
  (∀ (n : ℕ), Even n = Even n) ∧
    Even (0 : ℕ) = True ∧ (∀ (n : ℕ), Even (n + n) = True) ∧ ∀ (n : ℕ), Even (n + n + (1 : ℕ)) = False

axiom hol_ARITH_ODD : 
  (∀ (n : ℕ), Odd n = Odd n) ∧
    Odd (0 : ℕ) = False ∧ (∀ (n : ℕ), Odd (n + n) = False) ∧ ∀ (n : ℕ), Odd (n + n + (1 : ℕ)) = True

axiom hol_ARITH_LE : 
  (∀ (m n : ℕ), (m ≤ n) = (m ≤ n)) ∧
    ((0 : ℕ) ≤ (0 : ℕ)) = True ∧
      (∀ (n : ℕ), (n + n ≤ (0 : ℕ)) = (n ≤ (0 : ℕ))) ∧
        (∀ (n : ℕ), (n + n + (1 : ℕ) ≤ (0 : ℕ)) = False) ∧
          (∀ (n : ℕ), ((0 : ℕ) ≤ n + n) = True) ∧
            (∀ (n : ℕ), ((0 : ℕ) ≤ n + n + (1 : ℕ)) = True) ∧
              (∀ (m n : ℕ), (m + m ≤ n + n) = (m ≤ n)) ∧
                (∀ (m n : ℕ), (m + m ≤ n + n + (1 : ℕ)) = (m ≤ n)) ∧
                  (∀ (m n : ℕ), (m + m + (1 : ℕ) ≤ n + n) = (m < n)) ∧
                    ∀ (m n : ℕ), (m + m + (1 : ℕ) ≤ n + n + (1 : ℕ)) = (m ≤ n)

axiom hol_ARITH_LT : 
  (∀ (m n : ℕ), (m < n) = (m < n)) ∧
    ((0 : ℕ) < (0 : ℕ)) = False ∧
      (∀ (n : ℕ), (n + n < (0 : ℕ)) = False) ∧
        (∀ (n : ℕ), (n + n + (1 : ℕ) < (0 : ℕ)) = False) ∧
          (∀ (n : ℕ), ((0 : ℕ) < n + n) = ((0 : ℕ) < n)) ∧
            (∀ (n : ℕ), ((0 : ℕ) < n + n + (1 : ℕ)) = True) ∧
              (∀ (m n : ℕ), (m + m < n + n) = (m < n)) ∧
                (∀ (m n : ℕ), (m + m < n + n + (1 : ℕ)) = (m ≤ n)) ∧
                  (∀ (m n : ℕ), (m + m + (1 : ℕ) < n + n) = (m < n)) ∧
                    ∀ (m n : ℕ), (m + m + (1 : ℕ) < n + n + (1 : ℕ)) = (m < n)

axiom hol_ARITH_EQ : 
  (∀ (m n : ℕ), (m = n) = (m = n)) ∧
    ((0 : ℕ) = (0 : ℕ)) = True ∧
      (∀ (n : ℕ), (n + n = (0 : ℕ)) = (n = (0 : ℕ))) ∧
        (∀ (n : ℕ), (n + n + (1 : ℕ) = (0 : ℕ)) = False) ∧
          (∀ (n : ℕ), ((0 : ℕ) = n + n) = ((0 : ℕ) = n)) ∧
            (∀ (n : ℕ), ((0 : ℕ) = n + n + (1 : ℕ)) = False) ∧
              (∀ (m n : ℕ), (m + m = n + n) = (m = n)) ∧
                (∀ (m n : ℕ), (m + m = n + n + (1 : ℕ)) = False) ∧
                  (∀ (m n : ℕ), (m + m + (1 : ℕ) = n + n) = False) ∧
                    ∀ (m n : ℕ), (m + m + (1 : ℕ) = n + n + (1 : ℕ)) = (m = n)

axiom hol_ARITH_SUB : 
  (∀ (m n : ℕ), m - n = m - n) ∧
    (0 : ℕ) - (0 : ℕ) = (0 : ℕ) ∧
      (∀ (n : ℕ), (0 : ℕ) - (n + n) = (0 : ℕ)) ∧
        (∀ (n : ℕ), (0 : ℕ) - (n + n + (1 : ℕ)) = (0 : ℕ)) ∧
          (∀ (n : ℕ), n + n - (0 : ℕ) = n + n) ∧
            (∀ (n : ℕ), n + n + (1 : ℕ) - (0 : ℕ) = n + n + (1 : ℕ)) ∧
              (∀ (m n : ℕ), m + m - (n + n) = m - n + (m - n)) ∧
                (∀ (m n : ℕ), m + m - (n + n + (1 : ℕ)) = m - n + (m - n) - (1 : ℕ)) ∧
                  (∀ (m n : ℕ), m + m + (1 : ℕ) - (n + n) = if n ≤ m then m - n + (m - n) + (1 : ℕ) else (0 : ℕ)) ∧
                    ∀ (m n : ℕ), m + m + (1 : ℕ) - (n + n + (1 : ℕ)) = m - n + (m - n)

axiom hol_EXP_2_NE_0 : 
  ∀ (n : ℕ), ¬((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ n = (0 : ℕ)

axiom hol_INJ_INVERSE2 : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : A → B → C),
    (∀ (x1 : A) (y1 : B) (x2 : A) (y2 : B), (P x1 y1 = P x2 y2) = (x1 = x2 ∧ y1 = y2)) →
      ∃ (X : C → A) (Y : C → B), ∀ (x : A) (y : B), X (P x y) = x ∧ Y (P x y) = y

axiom hol_NUMPAIR : 
  ∀ (x y : ℕ),
    NUMPAIR x y =
      ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ x *
        (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * y + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_NUMPAIR_INJ_LEMMA : 
  ∀ (x1 y1 x2 y2 : ℕ), NUMPAIR x1 y1 = NUMPAIR x2 y2 → x1 = x2

axiom hol_NUMPAIR_INJ : 
  ∀ (x1 y1 x2 y2 : ℕ), (NUMPAIR x1 y1 = NUMPAIR x2 y2) = (x1 = x2 ∧ y1 = y2)

axiom hol_NUMSUM : 
  ∀ (b : Prop) (x : ℕ),
    NUMSUM b x =
      if b then ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * x + (1 : ℕ)
      else ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * x

axiom hol_NUMSUM_INJ : 
  ∀ (b1 : Prop) (x1 : ℕ) (b2 : Prop) (x2 : ℕ), (NUMSUM b1 x1 = NUMSUM b2 x2) = (b1 = b2 ∧ x1 = x2)

axiom hol_INJN : 
  ∀ {A : Type} [inst : Nonempty A] (m : ℕ), INJN m = fun (n : ℕ) (a : A) ↦ n = m

axiom hol_INJN_INJ : 
  ∀ {A : Type} [inst : Nonempty A] (n1 n2 : ℕ), Eq (α := ℕ → Set A) (INJN n1) (INJN n2) = (n1 = n2)

axiom hol_INJA : 
  ∀ {A : Type} [inst : Nonempty A] (a : A), INJA a = fun (n : ℕ) (b : A) ↦ b = a

axiom hol_INJA_INJ : 
  ∀ {A : Type} [inst : Nonempty A] (a1 a2 : A), (INJA a1 = INJA a2) = (a1 = a2)

axiom hol_INJF : 
  ∀ {A : Type} [inst : Nonempty A] (f : ℕ → ℕ → Set A), INJF f = fun (n : ℕ) ↦ f (NUMFST n) (NUMSND n)

axiom hol_INJF_INJ : 
  ∀ {A : Type} [inst : Nonempty A] (f1 f2 : ℕ → ℕ → Set A), (INJF f1 = INJF f2) = (f1 = f2)

axiom hol_INJP : 
  ∀ {A : Type} [inst : Nonempty A] (f1 f2 : ℕ → Set A),
    INJP f1 f2 = fun (n : ℕ) (a : A) ↦ if NUMLEFT n then f1 (NUMRIGHT n) a else f2 (NUMRIGHT n) a

axiom hol_INJP_INJ : 
  ∀ {A : Type} [inst : Nonempty A] (f1 f1' f2 f2' : ℕ → Set A), (INJP f1 f2 = INJP f1' f2') = (f1 = f1' ∧ f2 = f2')

axiom hol_ZCONSTR : 
  ∀ {A : Type} [inst : Nonempty A] (c : ℕ) (i : A) (r : ℕ → ℕ → Set A),
    ZCONSTR c i r = INJP (INJN (c + (1 : ℕ))) (INJP (INJA i) (INJF r))

axiom hol_ZBOT : 
  ∀ {A : Type} [inst : Nonempty A], ZBOT = INJP (INJN (0 : ℕ)) (Classical.epsilon fun (z : ℕ → Set A) ↦ True)

axiom hol_ZCONSTR_ZBOT : 
  ∀ {A : Type} [inst : Nonempty A] (c : ℕ) (i : A) (r : ℕ → ℕ → Set A), ¬ZCONSTR c i r = ZBOT

axiom hol_ZRECSPACE_RULES : 
  ∀ {A : Type} [inst : Nonempty A],
    ZRECSPACE (α := A) ZBOT ∧
      ∀ (c : ℕ) (i : A) (r : ℕ → ℕ → Set A), (∀ (n : ℕ), ZRECSPACE (r n)) → ZRECSPACE (ZCONSTR c i r)

axiom hol_ZRECSPACE_CASES : 
  ∀ {A : Type} [inst : Nonempty A] (a : ℕ → Set A),
    ZRECSPACE a = (a = ZBOT ∨ ∃ (c : ℕ) (i : A) (r : ℕ → ℕ → Set A), a = ZCONSTR c i r ∧ ∀ (n : ℕ), ZRECSPACE (r n))

axiom hol_ZRECSPACE_INDUCT : 
  ∀ {A : Type} [inst : Nonempty A] (ZRECSPACE' : Set (ℕ → Set A)),
    (ZRECSPACE' ZBOT ∧
        ∀ (c : ℕ) (i : A) (r : ℕ → ℕ → Set A), (∀ (n : ℕ), ZRECSPACE' (r n)) → ZRECSPACE' (ZCONSTR c i r)) →
      ∀ (a : ℕ → Set A), ZRECSPACE a → ZRECSPACE' a

axiom hol_BOTTOM : 
  ∀ {A : Type} [inst : Nonempty A], Eq (α := recspace A) BOTTOM (_mk_rec ZBOT)

axiom hol_CONSTR : 
  ∀ {A : Type} [inst : Nonempty A] (c : ℕ) (i : A) (r : ℕ → recspace A),
    CONSTR c i r = _mk_rec (ZCONSTR c i fun (n : ℕ) ↦ _dest_rec (r n))

axiom hol_MK_REC_INJ : 
  ∀ {A : Type} [inst : Nonempty A] (x y : ℕ → Set A), _mk_rec x = _mk_rec y → ZRECSPACE x ∧ ZRECSPACE y → x = y

axiom hol_DEST_REC_INJ : 
  ∀ {A : Type} [inst : Nonempty A] (x y : recspace A), (_dest_rec x = _dest_rec y) = (x = y)

axiom hol_CONSTR_BOT : 
  ∀ {A : Type} [inst : Nonempty A] (c : ℕ) (i : A) (r : ℕ → recspace A), ¬CONSTR c i r = BOTTOM

axiom hol_CONSTR_INJ : 
  ∀ {A : Type} [inst : Nonempty A] (c1 : ℕ) (i1 : A) (r1 : ℕ → recspace A) (c2 : ℕ) (i2 : A) (r2 : ℕ → recspace A),
    (CONSTR c1 i1 r1 = CONSTR c2 i2 r2) = (c1 = c2 ∧ i1 = i2 ∧ r1 = r2)

axiom hol_CONSTR_IND : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set (recspace A)),
    (P BOTTOM ∧ ∀ (c : ℕ) (i : A) (r : ℕ → recspace A), (∀ (n : ℕ), P (r n)) → P (CONSTR c i r)) →
      ∀ (x : recspace A), P x

axiom hol_CONSTR_REC : 
  ∀ {A B : Type} [inst : Nonempty A] [Nonempty B] (Fn : ℕ → A → (ℕ → recspace A) → (ℕ → B) → B),
    ∃ (f : recspace A → B), ∀ (c : ℕ) (i : A) (r : ℕ → recspace A), f (CONSTR c i r) = Fn c i r fun (n : ℕ) ↦ f (r n)

axiom hol_FCONS : 
  ∀ {A : Type} [inst : Nonempty A],
    (∀ (a : A) (f : ℕ → A), FCONS a f (0 : ℕ) = a) ∧ ∀ (a : A) (f : ℕ → A) (n : ℕ), FCONS a f (n + (1 : ℕ)) = f n

axiom hol_FCONS_UNDO : 
  ∀ {A : Type} [inst : Nonempty A] (f : ℕ → A), f = FCONS (f (0 : ℕ)) (f ∘ fun (x : ℕ) ↦ x + (1 : ℕ))

axiom hol_FNIL : 
  ∀ {A : Type} [inst : Nonempty A] (n : ℕ), FNIL n = Classical.epsilon fun (x : A) ↦ True

axiom hol_sum_INDUCT : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A ⊕ B)),
    ((∀ (a : A), P (Sum.inl a)) ∧ ∀ (a : B), P (Sum.inr a)) → ∀ (x : A ⊕ B), P x

axiom hol_sum_RECURSION : 
  ∀ {A B Z' : Type} [Nonempty A] [Nonempty B] [Nonempty Z'] (INL' : A → Z') (INR' : B → Z'),
    ∃ (fn : A ⊕ B → Z'), (∀ (a : A), fn (Sum.inl a) = INL' a) ∧ ∀ (a : B), fn (Sum.inr a) = INR' a

axiom hol_OUTL : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (x : A), OUTL (B := B) (Sum.inl x) = x

axiom hol_OUTR : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (y : B), OUTR (A := A) (Sum.inr y) = y

axiom hol_option_INDUCT : 
  ∀ {A : Type} [Nonempty A] (P : Set (Option A)), (P none ∧ ∀ (a : A), P (some a)) → ∀ (x : Option A), P x

axiom hol_option_RECURSION : 
  ∀ {A Z' : Type} [Nonempty A] [Nonempty Z'] (NONE' : Z') (SOME' : A → Z'),
    ∃ (fn : Option A → Z'), fn none = NONE' ∧ ∀ (a : A), fn (some a) = SOME' a

axiom hol_list_INDUCT : 
  ∀ {A : Type} [Nonempty A] (P : Set (List A)),
    (P ([] : List A) ∧ ∀ (a0 : A) (a1 : List A), P a1 → P (a0 :: a1)) → ∀ (x : List A), P x

axiom hol_list_RECURSION : 
  ∀ {A Z' : Type} [Nonempty A] [Nonempty Z'] (NIL' : Z') (CONS' : A → List A → Z' → Z'),
    ∃ (fn : List A → Z'), fn ([] : List A) = NIL' ∧ ∀ (a0 : A) (a1 : List A), fn (a0 :: a1) = CONS' a0 a1 (fn a1)

axiom hol_FORALL_OPTION_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set (Option A)), (∀ (x : Option A), P x) = (P none ∧ ∀ (a : A), P (some a))

axiom hol_EXISTS_OPTION_THM : 
  ∀ {A : Type} [Nonempty A] (P : Set (Option A)), (∃ (x : Option A), P x) = (P none ∨ ∃ (a : A), P (some a))

axiom hol_option_DISTINCT : 
  ∀ {A : Type} [Nonempty A] (a : A), ¬some a = none

axiom hol_option_INJ : 
  ∀ {A : Type} [Nonempty A] (a b : A), (some a = some b) = (a = b)

axiom hol_ISO : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (g : B → A) (f : A → B),
    ISO f g = ((∀ (x : B), f (g x) = x) ∧ ∀ (y : A), g (f y) = y)

axiom hol_ISO_REFL : 
  ∀ {A : Type} [inst : Nonempty A], ISO (fun (x : A) ↦ x) fun (x : A) ↦ x

axiom hol_ISO_FUN : 
  ∀ {A A' B B' : Type} [inst : Nonempty A] [inst_1 : Nonempty A'] [inst_2 : Nonempty B] [inst_3 : Nonempty B']
    (g : B → B') (f' : A' → A) (g' : B' → B) (f : A → A'),
    ISO f f' ∧ ISO g g' → ISO (fun (h : A → B) (a' : A') ↦ g (h (f' a'))) fun (h : A' → B') (a : A) ↦ g' (h (f a))

axiom hol_ISO_USAGE : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (g : B → A) (f : A → B),
    ISO f g →
      (∀ (P : Set A), (∀ (x : A), P x) = ∀ (x : B), P (g x)) ∧
        (∀ (P : Set A), (∃ (x : A), P x) = ∃ (x : B), P (g x)) ∧ ∀ (a : A) (b : B), (a = g b) = (f a = b)

axiom hol_HD : 
  ∀ {A : Type} [inst : Nonempty A] (t : List A) (h : A), HD (h :: t) = h

axiom hol_TL : 
  ∀ {A : Type} [inst : Nonempty A] (h : A) (t : List A), TL (h :: t) = t

axiom hol_APPEND : 
  ∀ {A : Type} [Nonempty A],
    (∀ (l : List A), ([] : List A).append l = l) ∧ ∀ (h : A) (t l : List A), (h :: t).append l = h :: t.append l

axiom hol_REVERSE : 
  ∀ {A : Type} [Nonempty A] (l : List A) (x : A),
    ([] : List A).reverse = ([] : List A) ∧ (x :: l).reverse = l.reverse.append (x :: ([] : List A))

axiom hol_LENGTH : 
  ∀ {A : Type} [Nonempty A],
    ([] : List A).length = (0 : ℕ) ∧ ∀ (h : A) (t : List A), (h :: t).length = t.length + (1 : ℕ)

axiom hol_MAP : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (f : A → B), List.map f ([] : List A) = ([] : List B)) ∧
      ∀ (f : A → B) (h : A) (t : List A), List.map f (h :: t) = f h :: List.map f t

axiom hol_LAST : 
  ∀ {A : Type} [inst : Nonempty A] (h : A) (t : List A), LAST (h :: t) = if t = ([] : List A) then h else LAST t

axiom hol_BUTLAST : 
  ∀ {A : Type} [Nonempty A] (h : A) (t : List A),
    ([] : List A).dropLast = ([] : List A) ∧
      (h :: t).dropLast = if t = ([] : List A) then ([] : List A) else h :: t.dropLast

axiom hol_REPLICATE : 
  ∀ {A : Type} [Nonempty A] (n : ℕ) (x : A),
    List.replicate (0 : ℕ) x = ([] : List A) ∧ List.replicate (n + (1 : ℕ)) x = x :: List.replicate n x

axiom hol_NULL : 
  ∀ {A : Type} [Nonempty A] (h : A) (t : List A),
    (([] : List A).isEmpty = true) = True ∧ ((h :: t).isEmpty = true) = False

axiom hol_ALL : 
  ∀ {A : Type} [inst : Nonempty A] (h : A) (P : Set A) (t : List A),
    ALL P ([] : List A) = True ∧ ALL P (h :: t) = (P h ∧ ALL P t)

axiom hol_EX : 
  ∀ {A : Type} [inst : Nonempty A] (h : A) (P : Set A) (t : List A),
    EX P ([] : List A) = False ∧ EX P (h :: t) = (P h ∨ EX P t)

axiom hol_ITLIST : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (h : A) (f : A → B → B) (t : List A) (b : B),
    List.foldr f b ([] : List A) = b ∧ List.foldr f b (h :: t) = f h (List.foldr f b t)

axiom hol_MEM : 
  ∀ {A : Type} [Nonempty A] (h x : A) (t : List A), (x ∈ ([] : List A)) = False ∧ (x ∈ h :: t) = (x = h ∨ x ∈ t)

axiom hol_ALL2_DEF : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h1' : A) (P : A → Set B) (t1 : List A) (l2 : List B),
    ALL2 P ([] : List A) l2 = (l2 = ([] : List B)) ∧
      ALL2 P (h1' :: t1) l2 = if l2 = ([] : List B) then False else P h1' (HD l2) ∧ ALL2 P t1 (TL l2)

axiom hol_ALL2 : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h1' : A) (h2' : B) (P : A → Set B) (t1 : List A)
    (t2 : List B),
    ALL2 P ([] : List A) ([] : List B) = True ∧
      ALL2 P (h1' :: t1) ([] : List B) = False ∧
        ALL2 P ([] : List A) (h2' :: t2) = False ∧ ALL2 P (h1' :: t1) (h2' :: t2) = (P h1' h2' ∧ ALL2 P t1 t2)

axiom hol_MAP2_DEF : 
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (h1' : A) (f : A → B → C)
    (t1 : List A) (l : List B),
    MAP2 f ([] : List A) l = ([] : List C) ∧ MAP2 f (h1' :: t1) l = f h1' (HD l) :: MAP2 f t1 (TL l)

axiom hol_MAP2 : 
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (h1' : A) (h2' : B) (f : A → B → C)
    (t1 : List A) (t2 : List B),
    MAP2 f ([] : List A) ([] : List B) = ([] : List C) ∧ MAP2 f (h1' :: t1) (h2' :: t2) = f h1' h2' :: MAP2 f t1 t2

axiom hol_EL : 
  ∀ {A : Type} [inst : Nonempty A] (n : ℕ) (l : List A), EL (0 : ℕ) l = HD l ∧ EL (n + (1 : ℕ)) l = EL n (TL l)

axiom hol_FILTER : 
  ∀ {A : Type} [inst : Nonempty A] (h : A) (P : Set A) (t : List A),
    FILTER P ([] : List A) = ([] : List A) ∧ FILTER P (h :: t) = if P h then h :: FILTER P t else FILTER P t

axiom hol_ASSOC : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h : A × B) (a : A) (t : List (A × B)),
    ASSOC a (h :: t) = if h.1 = a then h.2 else ASSOC a t

axiom hol_ITLIST2_DEF : 
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (h1' : A) (f : A → B → C → C)
    (t1 : List A) (l2 : List B) (b : C),
    ITLIST2 f ([] : List A) l2 b = b ∧ ITLIST2 f (h1' :: t1) l2 b = f h1' (HD l2) (ITLIST2 f t1 (TL l2) b)

axiom hol_ITLIST2 : 
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (h1' : A) (h2' : B)
    (f : A → B → C → C) (t1 : List A) (t2 : List B) (b : C),
    ITLIST2 f ([] : List A) ([] : List B) b = b ∧ ITLIST2 f (h1' :: t1) (h2' :: t2) b = f h1' h2' (ITLIST2 f t1 t2 b)

axiom hol_ZIP_DEF : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h1' : A) (t1 : List A) (l2 : List B),
    ZIP ([] : List A) l2 = ([] : List (A × B)) ∧ ZIP (h1' :: t1) l2 = (h1', HD l2) :: ZIP t1 (TL l2)

axiom hol_ZIP : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h1' : A) (h2' : B) (t1 : List A) (t2 : List B),
    ZIP ([] : List A) ([] : List B) = ([] : List (A × B)) ∧ ZIP (h1' :: t1) (h2' :: t2) = (h1', h2') :: ZIP t1 t2

axiom hol_ALLPAIRS : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h : A) (f : A → Set B) (t : List A) (l : List B),
    ALLPAIRS f ([] : List A) l = True ∧ ALLPAIRS f (h :: t) l = (ALL (f h) l ∧ ALLPAIRS f t l)

axiom hol_PAIRWISE : 
  ∀ {A : Type} [inst : Nonempty A] (h : A) (r : A → Set A) (t : List A),
    List.Pairwise r ([] : List A) = True ∧ List.Pairwise r (h :: t) = (ALL (r h) t ∧ List.Pairwise r t)

axiom hol_list_of_seq : 
  ∀ {A : Type} [Nonempty A] (s : ℕ → A) (n : ℕ),
    (List.ofFn fun (i : Fin (0 : ℕ)) ↦ s ↑i) = ([] : List A) ∧
      (List.ofFn fun (i : Fin (n + (1 : ℕ))) ↦ s ↑i) = (List.ofFn fun (i : Fin n) ↦ s ↑i).append (s n :: ([] : List A))

axiom hol_NOT_CONS_NIL : 
  ∀ {A : Type} [Nonempty A] (h : A) (t : List A), ¬h :: t = ([] : List A)

axiom hol_LAST_CLAUSES : 
  ∀ {A : Type} [inst : Nonempty A] (h k : A) (t : List A),
    LAST (h :: ([] : List A)) = h ∧ LAST (h :: k :: t) = LAST (k :: t)

axiom hol_APPEND_NIL : 
  ∀ {A : Type} [Nonempty A] (l : List A), l.append ([] : List A) = l

axiom hol_APPEND_ASSOC : 
  ∀ {A : Type} [Nonempty A] (l m n : List A), l.append (m.append n) = (l.append m).append n

axiom hol_REVERSE_APPEND : 
  ∀ {A : Type} [Nonempty A] (l m : List A), (l.append m).reverse = m.reverse.append l.reverse

axiom hol_REVERSE_REVERSE : 
  ∀ {A : Type} [Nonempty A] (l : List A), l.reverse.reverse = l

axiom hol_REVERSE_EQ_EMPTY : 
  ∀ {A : Type} [Nonempty A] (l : List A), (l.reverse = ([] : List A)) = (l = ([] : List A))

axiom hol_CONS_11 : 
  ∀ {A : Type} [Nonempty A] (h1' h2' : A) (t1 t2 : List A), (h1' :: t1 = h2' :: t2) = (h1' = h2' ∧ t1 = t2)

axiom hol_list_CASES : 
  ∀ {A : Type} [Nonempty A] (l : List A), l = ([] : List A) ∨ ∃ (h : A) (t : List A), l = h :: t

axiom hol_LIST_EQ : 
  ∀ {A : Type} [inst : Nonempty A] (l1 l2 : List A),
    (l1 = l2) = (l1.length = l2.length ∧ ∀ n < l2.length, EL n l1 = EL n l2)

axiom hol_LENGTH_APPEND : 
  ∀ {A : Type} [Nonempty A] (l m : List A), (l.append m).length = l.length + m.length

axiom hol_MAP_APPEND : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (l1 l2 : List A),
    List.map f (l1.append l2) = (List.map f l1).append (List.map f l2)

axiom hol_LENGTH_MAP : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (l : List A) (f : A → B), (List.map f l).length = l.length

axiom hol_LENGTH_EQ_NIL : 
  ∀ {A : Type} [Nonempty A] (l : List A), (l.length = (0 : ℕ)) = (l = ([] : List A))

axiom hol_LENGTH_EQ_CONS : 
  ∀ {A : Type} [Nonempty A] (l : List A) (n : ℕ),
    (l.length = n + (1 : ℕ)) = ∃ (h : A) (t : List A), l = h :: t ∧ t.length = n

axiom hol_LENGTH_REVERSE : 
  ∀ {A : Type} [Nonempty A] (l : List A), l.reverse.length = l.length

axiom hol_MAP_o : 
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : A → B) (g : B → C) (l : List A),
    List.map (g ∘ f) l = List.map g (List.map f l)

axiom hol_MAP_EQ : 
  ∀ {A B : Type} [inst : Nonempty A] [Nonempty B] (f g : A → B) (l : List A),
    ALL (fun (x : A) ↦ f x = g x) l → List.map f l = List.map g l

axiom hol_ALL_IMP : 
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), (∀ (x : A), x ∈ l ∧ P x → Q x) ∧ ALL P l → ALL Q l

axiom hol_NOT_EX : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (¬EX P l) = ALL (fun (x : A) ↦ ¬P x) l

axiom hol_NOT_ALL : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (¬ALL P l) = EX (fun (x : A) ↦ ¬P x) l

axiom hol_ALL_MAP : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : Set B) (f : A → B) (l : List A),
    ALL P (List.map f l) = ALL (P ∘ f) l

axiom hol_ALL_EQ : 
  ∀ {A : Type} [inst : Nonempty A] (R' P Q : Set A) (l : List A),
    (ALL R' l ∧ ∀ (x : A), R' x → P x = Q x) → ALL P l = ALL Q l

axiom hol_ALL_T : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ALL (fun (x : A) ↦ True) l

axiom hol_MAP_EQ_ALL2 : 
  ∀ {A B : Type} [inst : Nonempty A] [Nonempty B] (f : A → B) (l m : List A),
    ALL2 (fun (x y : A) ↦ f x = f y) l m → List.map f l = List.map f m

axiom hol_ALL2_MAP : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : B → Set A) (f : A → B) (l : List A),
    ALL2 P (List.map f l) l = ALL (fun (a : A) ↦ P (f a) a) l

axiom hol_MAP_EQ_DEGEN : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A) (f : A → A), ALL (fun (x : A) ↦ f x = x) l → List.map f l = l

axiom hol_ALL2_AND_RIGHT : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (l : List A) (m : List B) (P : Set A) (Q : A → Set B),
    ALL2 (fun (x : A) (y : B) ↦ P x ∧ Q x y) l m = (ALL P l ∧ ALL2 Q l m)

axiom hol_ITLIST_APPEND : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B → B) (a : B) (l1 l2 : List A),
    List.foldr f a (l1.append l2) = List.foldr f (List.foldr f a l2) l1

axiom hol_ITLIST_EXTRA : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (a : A) (b : B) (f : A → B → B) (l : List A),
    List.foldr f b (l.append (a :: ([] : List A))) = List.foldr f (f a b) l

axiom hol_ALL_MP : 
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), ALL (fun (x : A) ↦ P x → Q x) l ∧ ALL P l → ALL Q l

axiom hol_AND_ALL : 
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), (ALL P l ∧ ALL Q l) = ALL (fun (x : A) ↦ P x ∧ Q x) l

axiom hol_EX_IMP : 
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), (∀ (x : A), x ∈ l ∧ P x → Q x) ∧ EX P l → EX Q l

axiom hol_ALL_MEM : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (∀ x ∈ l, P x) = ALL P l

axiom hol_LENGTH_REPLICATE : 
  ∀ {A : Type} [Nonempty A] (n : ℕ) (x : A), (List.replicate n x).length = n

axiom hol_MEM_REPLICATE : 
  ∀ {A : Type} [Nonempty A] (n : ℕ) (x y : A), (x ∈ List.replicate n y) = (x = y ∧ ¬n = (0 : ℕ))

axiom hol_EX_MAP : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : Set B) (f : A → B) (l : List A),
    EX P (List.map f l) = EX (P ∘ f) l

axiom hol_EXISTS_EX : 
  ∀ {A B : Type} [Nonempty A] [inst : Nonempty B] (P : A → Set B) (l : List B),
    (∃ (x : A), EX (P x) l) = EX (fun (s : B) ↦ ∃ (x : A), P x s) l

axiom hol_FORALL_ALL : 
  ∀ {A B : Type} [Nonempty A] [inst : Nonempty B] (P : A → Set B) (l : List B),
    (∀ (x : A), ALL (P x) l) = ALL (fun (s : B) ↦ ∀ (x : A), P x s) l

axiom hol_MEM_APPEND : 
  ∀ {A : Type} [Nonempty A] (x : A) (l1 l2 : List A), (x ∈ l1.append l2) = (x ∈ l1 ∨ x ∈ l2)

axiom hol_MEM_MAP : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (y : B) (l : List A), (y ∈ List.map f l) = ∃ x ∈ l, y = f x

axiom hol_FILTER_APPEND : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l1 l2 : List A),
    FILTER P (l1.append l2) = (FILTER P l1).append (FILTER P l2)

axiom hol_FILTER_MAP : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : Set B) (f : A → B) (l : List A),
    FILTER P (List.map f l) = List.map f (FILTER (P ∘ f) l)

axiom hol_MEM_FILTER : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A) (x : A), (x ∈ FILTER P l) = (P x ∧ x ∈ l)

axiom hol_LENGTH_FILTER : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (FILTER P l).length ≤ l.length

axiom hol_EX_MEM : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (∃ (x : A), P x ∧ x ∈ l) = EX P l

axiom hol_MAP_FST_ZIP : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (l1 : List A) (l2 : List B),
    l1.length = l2.length → List.map Prod.fst (ZIP l1 l2) = l1

axiom hol_MAP_SND_ZIP : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (l1 : List A) (l2 : List B),
    l1.length = l2.length → List.map Prod.snd (ZIP l1 l2) = l2

axiom hol_LENGTH_ZIP : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (l1 : List A) (l2 : List B),
    l1.length = l2.length → (ZIP l1 l2).length = l2.length

axiom hol_MEM_ASSOC : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (l : List (A × B)) (x : A),
    ((x, ASSOC x l) ∈ l) = (x ∈ List.map Prod.fst l)

axiom hol_ALL_APPEND : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l1 l2 : List A), ALL P (l1.append l2) = (ALL P l1 ∧ ALL P l2)

axiom hol_MEM_EL : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ∀ n < l.length, EL n l ∈ l

axiom hol_MEM_EXISTS_EL : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A) (x : A), (x ∈ l) = ∃ i < l.length, x = EL i l

axiom hol_ALL_EL : 
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (∀ i < l.length, P (EL i l)) = ALL P l

axiom hol_ALL2_MAP2 : 
  ∀ {A B C D : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] [inst_3 : Nonempty D]
    (P : B → Set D) (f : A → B) (g : C → D) (l : List A) (m : List C),
    ALL2 P (List.map f l) (List.map g m) = ALL2 (fun (x : A) (y : C) ↦ P (f x) (g y)) l m

axiom hol_AND_ALL2 : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P Q : A → Set B) (l : List A) (m : List B),
    (ALL2 P l m ∧ ALL2 Q l m) = ALL2 (fun (x : A) (y : B) ↦ P x y ∧ Q x y) l m

axiom hol_ALLPAIRS_SYM : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : A → Set B) (l : List A) (m : List B),
    ALLPAIRS P l m = ALLPAIRS (fun (x : B) (y : A) ↦ P y x) m l

axiom hol_ALLPAIRS_MEM : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : A → Set B) (l : List A) (m : List B),
    (∀ (x : A) (y : B), x ∈ l ∧ y ∈ m → P x y) = ALLPAIRS P l m

axiom hol_ALLPAIRS_MAP : 
  ∀ {A B C D : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] [inst_3 : Nonempty D]
    (P : B → Set D) (f : A → B) (g : C → D) (l : List A) (m : List C),
    ALLPAIRS P (List.map f l) (List.map g m) = ALLPAIRS (fun (x : A) (y : C) ↦ P (f x) (g y)) l m

axiom hol_ALLPAIRS_EQ : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (R' R'' : A → Set B) (l : List A) (m : List B) (P : Set A)
    (Q : Set B),
    (ALL P l ∧ ALL Q m ∧ ∀ (p : A) (q : B), P p ∧ Q q → R' p q = R'' p q) → ALLPAIRS R' l m = ALLPAIRS R'' l m

axiom hol_ALL2_ALL : 
  ∀ {A : Type} [inst : Nonempty A] (P : A → Set A) (l : List A), ALL2 P l l = ALL (fun (x : A) ↦ P x x) l

axiom hol_APPEND_EQ_NIL : 
  ∀ {A : Type} [Nonempty A] (l m : List A), (l.append m = ([] : List A)) = (l = ([] : List A) ∧ m = ([] : List A))

axiom hol_APPEND_LCANCEL : 
  ∀ {A : Type} [Nonempty A] (l1 l2 l3 : List A), (l1.append l2 = l1.append l3) = (l2 = l3)

axiom hol_APPEND_RCANCEL : 
  ∀ {A : Type} [Nonempty A] (l1 l2 l3 : List A), (l1.append l3 = l2.append l3) = (l1 = l2)

axiom hol_LENGTH_MAP2 : 
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (f : A → B → C) (l : List A)
    (m : List B), l.length = m.length → (MAP2 f l m).length = m.length

axiom hol_EL_MAP2 : 
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (f : A → B → C) (l : List A)
    (m : List B) (k : ℕ), k < l.length ∧ k < m.length → EL k (MAP2 f l m) = f (EL k l) (EL k m)

axiom hol_MAP_EQ_NIL : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (l : List A),
    (List.map f l = ([] : List B)) = (l = ([] : List A))

axiom hol_INJECTIVE_MAP : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (l m : List A), List.map f l = List.map f m → l = m) = ∀ (x y : A), f x = f y → x = y

axiom hol_SURJECTIVE_MAP : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (m : List B), ∃ (l : List A), List.map f l = m) = ∀ (y : B), ∃ (x : A), f x = y

axiom hol_MAP_ID : 
  ∀ {A : Type} [Nonempty A] (l : List A), List.map (fun (x : A) ↦ x) l = l

axiom hol_MAP_I : 
  ∀ {A : Type} [Nonempty A], Eq (α := List A → List A) (List.map id) id

axiom hol_BUTLAST_CLAUSES : 
  ∀ {A : Type} [Nonempty A],
    ([] : List A).dropLast = ([] : List A) ∧
      (∀ (a : A), (a :: ([] : List A)).dropLast = ([] : List A)) ∧
        ∀ (a h : A) (t : List A), (a :: h :: t).dropLast = a :: (h :: t).dropLast

axiom hol_BUTLAST_APPEND : 
  ∀ {A : Type} [Nonempty A] (l m : List A),
    (l.append m).dropLast = if m = ([] : List A) then l.dropLast else l.append m.dropLast

axiom hol_APPEND_BUTLAST_LAST : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ¬l = ([] : List A) → l.dropLast.append (LAST l :: ([] : List A)) = l

axiom hol_LAST_APPEND : 
  ∀ {A : Type} [inst : Nonempty A] (p q : List A), LAST (p.append q) = if q = ([] : List A) then LAST p else LAST q

axiom hol_LENGTH_TL : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A),
    ¬l = ([] : List A) → (TL l).length = l.length - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_LAST_REVERSE : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ¬l = ([] : List A) → LAST l.reverse = HD l

axiom hol_HD_REVERSE : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ¬l = ([] : List A) → HD l.reverse = LAST l

axiom hol_EL_APPEND : 
  ∀ {A : Type} [inst : Nonempty A] (k : ℕ) (l m : List A),
    EL k (l.append m) = if k < l.length then EL k l else EL (k - l.length) m

axiom hol_EL_TL : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A) (n : ℕ), EL n (TL l) = EL (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) l

axiom hol_EL_CONS : 
  ∀ {A : Type} [inst : Nonempty A] (n : ℕ) (h : A) (t : List A),
    EL n (h :: t) = if n = (0 : ℕ) then h else EL (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) t

axiom hol_LAST_EL : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A),
    ¬l = ([] : List A) → LAST l = EL (l.length - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) l

axiom hol_HD_APPEND : 
  ∀ {A : Type} [inst : Nonempty A] (l m : List A), HD (l.append m) = if l = ([] : List A) then HD m else HD l

axiom hol_CONS_HD_TL : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ¬l = ([] : List A) → l = HD l :: TL l

axiom hol_EL_MAP : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (n : ℕ) (l : List A),
    n < l.length → EL n (List.map f l) = f (EL n l)

axiom hol_MAP_REVERSE : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (l : List A), (List.map f l).reverse = List.map f l.reverse

axiom hol_ALL_FILTER : 
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), ALL P (FILTER Q l) = ALL (fun (x : A) ↦ Q x → P x) l

axiom hol_APPEND_SING : 
  ∀ {A : Type} [Nonempty A] (h : A) (t : List A), (h :: ([] : List A)).append t = h :: t

axiom hol_MEM_APPEND_DECOMPOSE_LEFT : 
  ∀ {A : Type} [Nonempty A] (x : A) (l : List A),
    (x ∈ l) = ∃ (l1 : List A) (l2 : List A), x ∉ l1 ∧ l = l1.append (x :: l2)

axiom hol_MEM_APPEND_DECOMPOSE : 
  ∀ {A : Type} [Nonempty A] (x : A) (l : List A), (x ∈ l) = ∃ (l1 : List A) (l2 : List A), l = l1.append (x :: l2)

axiom hol_PAIRWISE_APPEND : 
  ∀ {A : Type} [Nonempty A] (R' : A → Set A) (l m : List A),
    List.Pairwise R' (l.append m) = (List.Pairwise R' l ∧ List.Pairwise R' m ∧ ∀ (x y : A), x ∈ l ∧ y ∈ m → R' x y)

axiom hol_PAIRWISE_MAP : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (R' : B → Set B) (f : A → B) (l : List A),
    List.Pairwise R' (List.map f l) = List.Pairwise (fun (x y : A) ↦ R' (f x) (f y)) l

axiom hol_PAIRWISE_IMPLIES : 
  ∀ {A : Type} [Nonempty A] (R' R'' : A → Set A) (l : List A),
    (List.Pairwise R' l ∧ ∀ (x y : A), x ∈ l ∧ y ∈ l ∧ R' x y → R'' x y) → List.Pairwise R'' l

axiom hol_PAIRWISE_TRANSITIVE : 
  ∀ {A : Type} [Nonempty A] (R' : A → Set A) (x y : A) (l : List A),
    (∀ (x' y' z : A), R' x' y' ∧ R' y' z → R' x' z) →
      List.Pairwise R' (x :: y :: l) = (R' x y ∧ List.Pairwise R' (y :: l))

axiom hol_LENGTH_LIST_OF_SEQ : 
  ∀ {A : Type} [Nonempty A] (s : ℕ → A) (n : ℕ), (List.ofFn fun (i : Fin n) ↦ s ↑i).length = n

axiom hol_EL_LIST_OF_SEQ : 
  ∀ {A : Type} [inst : Nonempty A] (s : ℕ → A) (m n : ℕ), m < n → EL m (List.ofFn fun (i : Fin n) ↦ s ↑i) = s m

axiom hol_LIST_OF_SEQ_EQ_NIL : 
  ∀ {A : Type} [Nonempty A] (s : ℕ → A) (n : ℕ), ((List.ofFn fun (i : Fin n) ↦ s ↑i) = ([] : List A)) = (n = (0 : ℕ))

axiom hol_LIST_OF_SEQ_EQ_SELF : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A), (List.ofFn fun (i : Fin l.length) ↦ (fun (i : ℕ) ↦ EL i l) ↑i) = l

axiom hol_LENGTH_EQ_LIST_OF_SEQ : 
  ∀ {A : Type} [inst : Nonempty A] (l : List A) (n : ℕ),
    (l.length = n) = (l = List.ofFn fun (i : Fin n) ↦ (fun (i : ℕ) ↦ EL i l) ↑i)

axiom hol_MAP_LIST_OF_SEQ : 
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : ℕ → A) (g : A → B) (n : ℕ),
    List.map g (List.ofFn fun (i : Fin n) ↦ f ↑i) = List.ofFn fun (i : Fin n) ↦ (g ∘ f) ↑i

axiom hol_LIST_OF_SEQ : 
  ∀ {A : Type} [Nonempty A],
    (∀ (f : ℕ → A), (List.ofFn fun (i : Fin (0 : ℕ)) ↦ f ↑i) = ([] : List A)) ∧
      ∀ (f : ℕ → A) (n : ℕ),
        (List.ofFn fun (i : Fin (n + (1 : ℕ))) ↦ f ↑i) =
          f (0 : ℕ) :: List.ofFn fun (i : Fin n) ↦ (f ∘ fun (x : ℕ) ↦ x + (1 : ℕ)) ↑i

axiom hol_MONO_ALL : 
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), (∀ (x : A), P x → Q x) → ALL P l → ALL Q l

axiom hol_MONO_ALL2 : 
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P Q : A → Set B) (l : List A) (l' : List B),
    (∀ (x : A) (y : B), P x y → Q x y) → ALL2 P l l' → ALL2 Q l l'

axiom hol_char_INDUCT : 
  ∀ (P : Set CHAR),
    (∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Prop),
        P
          (_mk_char
            ((fun (a0' a1' a2' a3' a4' a5' a6' a7' : Prop) ↦
                CONSTR (NUMERAL Nat.zero)
                  (prod_mk a0' (prod_mk a1' (prod_mk a2' (prod_mk a3' (prod_mk a4' (prod_mk a5' (prod_mk a6' a7')))))))
                  fun (n : ℕ) ↦ BOTTOM)
              a0 a1 a2 a3 a4 a5 a6 a7))) →
      ∀ (x : CHAR), P x

axiom hol_char_RECURSION : 
  ∀ {Z' : Type} [Nonempty Z'] (f : Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop → Z'),
    ∃ (fn : CHAR → Z'),
      ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Prop),
        fn
            (_mk_char
              ((fun (a0' a1' a2' a3' a4' a5' a6' a7' : Prop) ↦
                  CONSTR (NUMERAL Nat.zero)
                    (prod_mk a0'
                      (prod_mk a1' (prod_mk a2' (prod_mk a3' (prod_mk a4' (prod_mk a5' (prod_mk a6' a7')))))))
                    fun (n : ℕ) ↦ BOTTOM)
                a0 a1 a2 a3 a4 a5 a6 a7)) =
          f a0 a1 a2 a3 a4 a5 a6 a7

axiom hol_dist : 
  ∀ (n m : ℕ), (m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1) = m - n + (n - m)

axiom hol_DIST_REFL : 
  ∀ (n : ℕ), (n, n).1 - (n, n).2 + ((n, n).2 - (n, n).1) = (0 : ℕ)

axiom hol_DIST_LZERO : 
  ∀ (n : ℕ), ((0 : ℕ), n).1 - ((0 : ℕ), n).2 + (((0 : ℕ), n).2 - ((0 : ℕ), n).1) = n

axiom hol_DIST_RZERO : 
  ∀ (n : ℕ), (n, (0 : ℕ)).1 - (n, (0 : ℕ)).2 + ((n, (0 : ℕ)).2 - (n, (0 : ℕ)).1) = n

axiom hol_DIST_SYM : 
  ∀ (m n : ℕ), (m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1) = (n, m).1 - (n, m).2 + ((n, m).2 - (n, m).1)

axiom hol_DIST_LADD : 
  ∀ (m p n : ℕ),
    (m + n, m + p).1 - (m + n, m + p).2 + ((m + n, m + p).2 - (m + n, m + p).1) =
      (n, p).1 - (n, p).2 + ((n, p).2 - (n, p).1)

axiom hol_DIST_RADD : 
  ∀ (m p n : ℕ),
    (m + p, n + p).1 - (m + p, n + p).2 + ((m + p, n + p).2 - (m + p, n + p).1) =
      (m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1)

axiom hol_DIST_LADD_0 : 
  ∀ (m n : ℕ), (m + n, m).1 - (m + n, m).2 + ((m + n, m).2 - (m + n, m).1) = n

axiom hol_DIST_RADD_0 : 
  ∀ (m n : ℕ), (m, m + n).1 - (m, m + n).2 + ((m, m + n).2 - (m, m + n).1) = n

axiom hol_DIST_LMUL : 
  ∀ (m n p : ℕ),
    m * ((n, p).1 - (n, p).2 + ((n, p).2 - (n, p).1)) =
      (m * n, m * p).1 - (m * n, m * p).2 + ((m * n, m * p).2 - (m * n, m * p).1)

axiom hol_DIST_RMUL : 
  ∀ (m n p : ℕ),
    ((m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1)) * p =
      (m * p, n * p).1 - (m * p, n * p).2 + ((m * p, n * p).2 - (m * p, n * p).1)

axiom hol_DIST_EQ_0 : 
  ∀ (m n : ℕ), ((m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1) = (0 : ℕ)) = (m = n)

axiom hol_DIST_ELIM_THM : 
  ∀ (y x : ℕ) (P : Set ℕ),
    P ((x, y).1 - (x, y).2 + ((x, y).2 - (x, y).1)) = ∀ (d : ℕ), (x = y + d → P d) ∧ (y = x + d → P d)

axiom hol_DIST_TRIANGLE_LE : 
  ∀ (m n p q : ℕ),
    (m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1) + ((n, p).1 - (n, p).2 + ((n, p).2 - (n, p).1)) ≤ q →
      (m, p).1 - (m, p).2 + ((m, p).2 - (m, p).1) ≤ q

axiom hol_DIST_TRIANGLES_LE : 
  ∀ (m n p q r s : ℕ),
    (m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1) ≤ r ∧ (p, q).1 - (p, q).2 + ((p, q).2 - (p, q).1) ≤ s →
      (m, p).1 - (m, p).2 + ((m, p).2 - (m, p).1) ≤ (n, q).1 - (n, q).2 + ((n, q).2 - (n, q).1) + (r + s)

axiom hol_BOUNDS_LINEAR : 
  ∀ (A B C : ℕ), (∀ (n : ℕ), A * n ≤ B * n + C) = (A ≤ B)

axiom hol_BOUNDS_LINEAR_0 : 
  ∀ (A B : ℕ), (∀ (n : ℕ), A * n ≤ B) = (A = (0 : ℕ))

axiom hol_BOUNDS_DIVIDED : 
  ∀ (P : ℕ → ℕ), (∃ (B : ℕ), ∀ (n : ℕ), P n ≤ B) = ∃ (A : ℕ) (B : ℕ), ∀ (n : ℕ), n * P n ≤ A * n + B

axiom hol_BOUNDS_NOTZERO : 
  ∀ (P : ℕ → ℕ → ℕ) (A B : ℕ),
    (P (0 : ℕ) (0 : ℕ) = (0 : ℕ) ∧ ∀ (m n : ℕ), P m n ≤ A * (m + n) + B) → ∃ (B' : ℕ), ∀ (m n : ℕ), P m n ≤ B' * (m + n)

axiom hol_BOUNDS_IGNORE : 
  ∀ (P Q : ℕ → ℕ), (∃ (B : ℕ), ∀ (i : ℕ), P i ≤ Q i + B) = ∃ (B : ℕ) (N' : ℕ), ∀ (i : ℕ), N' ≤ i → P i ≤ Q i + B

axiom hol_is_nadd : 
  ∀ (x : ℕ → ℕ),
    is_nadd x =
      ∃ (B : ℕ),
        ∀ (m n : ℕ),
          (m * x n, n * x m).1 - (m * x n, n * x m).2 + ((m * x n, n * x m).2 - (m * x n, n * x m).1) ≤ B * (m + n)

axiom hol_is_nadd_0 : 
  is_nadd fun (n : ℕ) ↦ (0 : ℕ)

axiom hol_NADD_CAUCHY : 
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (m n : ℕ),
        (m * dest_nadd x n, n * dest_nadd x m).1 - (m * dest_nadd x n, n * dest_nadd x m).2 +
            ((m * dest_nadd x n, n * dest_nadd x m).2 - (m * dest_nadd x n, n * dest_nadd x m).1) ≤
          B * (m + n)

axiom hol_NADD_BOUND : 
  ∀ (x : nadd), ∃ (A : ℕ) (B : ℕ), ∀ (n : ℕ), dest_nadd x n ≤ A * n + B

axiom hol_NADD_MULTIPLICATIVE : 
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (m n : ℕ),
        (dest_nadd x (m * n), m * dest_nadd x n).1 - (dest_nadd x (m * n), m * dest_nadd x n).2 +
            ((dest_nadd x (m * n), m * dest_nadd x n).2 - (dest_nadd x (m * n), m * dest_nadd x n).1) ≤
          B * m + B

axiom hol_NADD_ADDITIVE : 
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (m n : ℕ),
        (dest_nadd x (m + n), dest_nadd x m + dest_nadd x n).1 -
              (dest_nadd x (m + n), dest_nadd x m + dest_nadd x n).2 +
            ((dest_nadd x (m + n), dest_nadd x m + dest_nadd x n).2 -
              (dest_nadd x (m + n), dest_nadd x m + dest_nadd x n).1) ≤
          B

axiom hol_NADD_SUC : 
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (n : ℕ),
        (dest_nadd x (n + (1 : ℕ)), dest_nadd x n).1 - (dest_nadd x (n + (1 : ℕ)), dest_nadd x n).2 +
            ((dest_nadd x (n + (1 : ℕ)), dest_nadd x n).2 - (dest_nadd x (n + (1 : ℕ)), dest_nadd x n).1) ≤
          B

axiom hol_NADD_DIST_LEMMA : 
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (m n : ℕ),
        (dest_nadd x (m + n), dest_nadd x m).1 - (dest_nadd x (m + n), dest_nadd x m).2 +
            ((dest_nadd x (m + n), dest_nadd x m).2 - (dest_nadd x (m + n), dest_nadd x m).1) ≤
          B * n

axiom hol_NADD_DIST : 
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (m n : ℕ),
        (dest_nadd x m, dest_nadd x n).1 - (dest_nadd x m, dest_nadd x n).2 +
            ((dest_nadd x m, dest_nadd x n).2 - (dest_nadd x m, dest_nadd x n).1) ≤
          B * ((m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1))

axiom hol_NADD_ALTMUL : 
  ∀ (x y : nadd),
    ∃ (A : ℕ) (B : ℕ),
      ∀ (n : ℕ),
        (n * dest_nadd x (dest_nadd y n), dest_nadd x n * dest_nadd y n).1 -
              (n * dest_nadd x (dest_nadd y n), dest_nadd x n * dest_nadd y n).2 +
            ((n * dest_nadd x (dest_nadd y n), dest_nadd x n * dest_nadd y n).2 -
              (n * dest_nadd x (dest_nadd y n), dest_nadd x n * dest_nadd y n).1) ≤
          A * n + B

axiom hol_nadd_eq : 
  ∀ (x y : nadd),
    nadd_eq x y =
      ∃ (B : ℕ),
        ∀ (n : ℕ),
          (dest_nadd x n, dest_nadd y n).1 - (dest_nadd x n, dest_nadd y n).2 +
              ((dest_nadd x n, dest_nadd y n).2 - (dest_nadd x n, dest_nadd y n).1) ≤
            B

axiom hol_NADD_EQ_REFL : 
  ∀ (x : nadd), nadd_eq x x

axiom hol_NADD_EQ_SYM : 
  ∀ (x y : nadd), nadd_eq x y = nadd_eq y x

axiom hol_NADD_EQ_TRANS : 
  ∀ (x y z : nadd), nadd_eq x y ∧ nadd_eq y z → nadd_eq x z

axiom hol_nadd_of_num : 
  ∀ (k : ℕ), nadd_of_num k = mk_nadd fun (n : ℕ) ↦ k * n

axiom hol_NADD_OF_NUM : 
  ∀ (k : ℕ), dest_nadd (nadd_of_num k) = fun (n : ℕ) ↦ k * n

axiom hol_NADD_OF_NUM_WELLDEF : 
  ∀ (m n : ℕ), m = n → nadd_eq (nadd_of_num m) (nadd_of_num n)

axiom hol_NADD_OF_NUM_EQ : 
  ∀ (m n : ℕ), nadd_eq (nadd_of_num m) (nadd_of_num n) = (m = n)

axiom hol_nadd_le : 
  ∀ (x y : nadd), nadd_le x y = ∃ (B : ℕ), ∀ (n : ℕ), dest_nadd x n ≤ dest_nadd y n + B

axiom hol_NADD_LE_WELLDEF_LEMMA : 
  ∀ (x x' y y' : nadd), nadd_eq x x' ∧ nadd_eq y y' ∧ nadd_le x y → nadd_le x' y'

axiom hol_NADD_LE_WELLDEF : 
  ∀ (x x' y y' : nadd), nadd_eq x x' ∧ nadd_eq y y' → nadd_le x y = nadd_le x' y'

axiom hol_NADD_LE_REFL : 
  ∀ (x : nadd), nadd_le x x

axiom hol_NADD_LE_TRANS : 
  ∀ (x y z : nadd), nadd_le x y ∧ nadd_le y z → nadd_le x z

axiom hol_NADD_LE_ANTISYM : 
  ∀ (x y : nadd), (nadd_le x y ∧ nadd_le y x) = nadd_eq x y

axiom hol_NADD_LE_TOTAL_LEMMA : 
  ∀ (x y : nadd), ¬nadd_le x y → ∀ (B : ℕ), ∃ (n : ℕ), ¬n = (0 : ℕ) ∧ dest_nadd y n + B < dest_nadd x n

axiom hol_NADD_LE_TOTAL : 
  ∀ (x y : nadd), nadd_le x y ∨ nadd_le y x

axiom hol_NADD_ARCH : 
  ∀ (x : nadd), ∃ (n : ℕ), nadd_le x (nadd_of_num n)

axiom hol_NADD_OF_NUM_LE : 
  ∀ (m n : ℕ), nadd_le (nadd_of_num m) (nadd_of_num n) = (m ≤ n)

axiom hol_nadd_add : 
  ∀ (x y : nadd), nadd_add x y = mk_nadd fun (n : ℕ) ↦ dest_nadd x n + dest_nadd y n

axiom hol_NADD_ADD : 
  ∀ (x y : nadd), dest_nadd (nadd_add x y) = fun (n : ℕ) ↦ dest_nadd x n + dest_nadd y n

axiom hol_NADD_ADD_WELLDEF : 
  ∀ (x x' y y' : nadd), nadd_eq x x' ∧ nadd_eq y y' → nadd_eq (nadd_add x y) (nadd_add x' y')

axiom hol_NADD_ADD_SYM : 
  ∀ (x y : nadd), nadd_eq (nadd_add x y) (nadd_add y x)

axiom hol_NADD_ADD_ASSOC : 
  ∀ (x y z : nadd), nadd_eq (nadd_add x (nadd_add y z)) (nadd_add (nadd_add x y) z)

axiom hol_NADD_ADD_LID : 
  ∀ (x : nadd), nadd_eq (nadd_add (nadd_of_num (0 : ℕ)) x) x

axiom hol_NADD_ADD_LCANCEL : 
  ∀ (x y z : nadd), nadd_eq (nadd_add x y) (nadd_add x z) → nadd_eq y z

axiom hol_NADD_LE_ADD : 
  ∀ (x y : nadd), nadd_le x (nadd_add x y)

axiom hol_NADD_LE_EXISTS : 
  ∀ (x y : nadd), nadd_le x y → ∃ (d : nadd), nadd_eq y (nadd_add x d)

axiom hol_NADD_OF_NUM_ADD : 
  ∀ (m n : ℕ), nadd_eq (nadd_add (nadd_of_num m) (nadd_of_num n)) (nadd_of_num (m + n))

axiom hol_nadd_mul : 
  ∀ (x y : nadd), nadd_mul x y = mk_nadd fun (n : ℕ) ↦ dest_nadd x (dest_nadd y n)

axiom hol_NADD_MUL : 
  ∀ (x y : nadd), dest_nadd (nadd_mul x y) = fun (n : ℕ) ↦ dest_nadd x (dest_nadd y n)

axiom hol_NADD_MUL_SYM : 
  ∀ (x y : nadd), nadd_eq (nadd_mul x y) (nadd_mul y x)

axiom hol_NADD_MUL_ASSOC : 
  ∀ (x y z : nadd), nadd_eq (nadd_mul x (nadd_mul y z)) (nadd_mul (nadd_mul x y) z)

axiom hol_NADD_MUL_LID : 
  ∀ (x : nadd), nadd_eq (nadd_mul (nadd_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) x) x

axiom hol_NADD_LDISTRIB : 
  ∀ (x y z : nadd), nadd_eq (nadd_mul x (nadd_add y z)) (nadd_add (nadd_mul x y) (nadd_mul x z))

axiom hol_NADD_MUL_WELLDEF_LEMMA : 
  ∀ (x y y' : nadd), nadd_eq y y' → nadd_eq (nadd_mul x y) (nadd_mul x y')

axiom hol_NADD_MUL_WELLDEF : 
  ∀ (x x' y y' : nadd), nadd_eq x x' ∧ nadd_eq y y' → nadd_eq (nadd_mul x y) (nadd_mul x' y')

axiom hol_NADD_OF_NUM_MUL : 
  ∀ (m n : ℕ), nadd_eq (nadd_mul (nadd_of_num m) (nadd_of_num n)) (nadd_of_num (m * n))

axiom hol_NADD_LE_0 : 
  ∀ (x : nadd), nadd_le (nadd_of_num (0 : ℕ)) x

axiom hol_NADD_EQ_IMP_LE : 
  ∀ (x y : nadd), nadd_eq x y → nadd_le x y

axiom hol_NADD_LE_LMUL : 
  ∀ (x y z : nadd), nadd_le y z → nadd_le (nadd_mul x y) (nadd_mul x z)

axiom hol_NADD_LE_RMUL : 
  ∀ (x y z : nadd), nadd_le x y → nadd_le (nadd_mul x z) (nadd_mul y z)

axiom hol_NADD_LE_RADD : 
  ∀ (x y z : nadd), nadd_le (nadd_add x z) (nadd_add y z) = nadd_le x y

axiom hol_NADD_LE_LADD : 
  ∀ (x y z : nadd), nadd_le (nadd_add x y) (nadd_add x z) = nadd_le y z

axiom hol_NADD_RDISTRIB : 
  ∀ (x y z : nadd), nadd_eq (nadd_mul (nadd_add x y) z) (nadd_add (nadd_mul x z) (nadd_mul y z))

axiom hol_NADD_ARCH_MULT : 
  ∀ (x : nadd) (k : ℕ),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) → ∃ (N' : ℕ), nadd_le (nadd_of_num k) (nadd_mul (nadd_of_num N') x)

axiom hol_NADD_ARCH_ZERO : 
  ∀ (x k : nadd), (∀ (n : ℕ), nadd_le (nadd_mul (nadd_of_num n) x) k) → nadd_eq x (nadd_of_num (0 : ℕ))

axiom hol_NADD_ARCH_LEMMA : 
  ∀ (x y z : nadd),
    (∀ (n : ℕ), nadd_le (nadd_mul (nadd_of_num n) x) (nadd_add (nadd_mul (nadd_of_num n) y) z)) → nadd_le x y

axiom hol_NADD_COMPLETE : 
  ∀ (P : Set nadd),
    ((∃ (x : nadd), P x) ∧ ∃ (M : nadd), ∀ (x : nadd), P x → nadd_le x M) →
      ∃ (M : nadd), (∀ (x : nadd), P x → nadd_le x M) ∧ ∀ (M' : nadd), (∀ (x : nadd), P x → nadd_le x M') → nadd_le M M'

axiom hol_NADD_UBOUND : 
  ∀ (x : nadd), ∃ (B : ℕ) (N' : ℕ), ∀ (n : ℕ), N' ≤ n → dest_nadd x n ≤ B * n

axiom hol_NADD_NONZERO : 
  ∀ (x : nadd), ¬nadd_eq x (nadd_of_num (0 : ℕ)) → ∃ (N' : ℕ), ∀ (n : ℕ), N' ≤ n → ¬dest_nadd x n = (0 : ℕ)

axiom hol_NADD_LBOUND : 
  ∀ (x : nadd), ¬nadd_eq x (nadd_of_num (0 : ℕ)) → ∃ (A : ℕ) (N' : ℕ), ∀ (n : ℕ), N' ≤ n → n ≤ A * dest_nadd x n

axiom hol_nadd_rinv : 
  ∀ (x : nadd), nadd_rinv x = fun (n : ℕ) ↦ n * n / dest_nadd x n

axiom hol_NADD_MUL_LINV_LEMMA0 : 
  ∀ (x : nadd), ¬nadd_eq x (nadd_of_num (0 : ℕ)) → ∃ (A : ℕ) (B : ℕ), ∀ (n : ℕ), nadd_rinv x n ≤ A * n + B

axiom hol_NADD_MUL_LINV_LEMMA1 : 
  ∀ (x : nadd) (n : ℕ),
    ¬dest_nadd x n = (0 : ℕ) →
      (dest_nadd x n * nadd_rinv x n, n * n).1 - (dest_nadd x n * nadd_rinv x n, n * n).2 +
          ((dest_nadd x n * nadd_rinv x n, n * n).2 - (dest_nadd x n * nadd_rinv x n, n * n).1) ≤
        dest_nadd x n

axiom hol_NADD_MUL_LINV_LEMMA2 : 
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (N' : ℕ),
        ∀ (n : ℕ),
          N' ≤ n →
            (dest_nadd x n * nadd_rinv x n, n * n).1 - (dest_nadd x n * nadd_rinv x n, n * n).2 +
                ((dest_nadd x n * nadd_rinv x n, n * n).2 - (dest_nadd x n * nadd_rinv x n, n * n).1) ≤
              dest_nadd x n

axiom hol_NADD_MUL_LINV_LEMMA3 : 
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (N' : ℕ),
        ∀ (m n : ℕ),
          N' ≤ n →
            (m * (dest_nadd x m * (dest_nadd x n * nadd_rinv x n)), m * (dest_nadd x m * (n * n))).1 -
                  (m * (dest_nadd x m * (dest_nadd x n * nadd_rinv x n)), m * (dest_nadd x m * (n * n))).2 +
                ((m * (dest_nadd x m * (dest_nadd x n * nadd_rinv x n)), m * (dest_nadd x m * (n * n))).2 -
                  (m * (dest_nadd x m * (dest_nadd x n * nadd_rinv x n)), m * (dest_nadd x m * (n * n))).1) ≤
              m * (dest_nadd x m * dest_nadd x n)

axiom hol_NADD_MUL_LINV_LEMMA4 : 
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (N' : ℕ),
        ∀ (m n : ℕ),
          N' ≤ m ∧ N' ≤ n →
            dest_nadd x m * dest_nadd x n *
                ((m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
                  ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1)) ≤
              m * n *
                  ((m * dest_nadd x n, n * dest_nadd x m).1 - (m * dest_nadd x n, n * dest_nadd x m).2 +
                    ((m * dest_nadd x n, n * dest_nadd x m).2 - (m * dest_nadd x n, n * dest_nadd x m).1)) +
                dest_nadd x m * dest_nadd x n * (m + n)

axiom hol_NADD_MUL_LINV_LEMMA5 : 
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (B : ℕ) (N' : ℕ),
        ∀ (m n : ℕ),
          N' ≤ m ∧ N' ≤ n →
            dest_nadd x m * dest_nadd x n *
                ((m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
                  ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1)) ≤
              B * (m * n * (m + n))

axiom hol_NADD_MUL_LINV_LEMMA6 : 
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (B : ℕ) (N' : ℕ),
        ∀ (m n : ℕ),
          N' ≤ m ∧ N' ≤ n →
            m * n *
                ((m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
                  ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1)) ≤
              B * (m * n * (m + n))

axiom hol_NADD_MUL_LINV_LEMMA7 : 
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (B : ℕ) (N' : ℕ),
        ∀ (m n : ℕ),
          N' ≤ m ∧ N' ≤ n →
            (m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
                ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1) ≤
              B * (m + n)

axiom hol_NADD_MUL_LINV_LEMMA7a : 
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∀ (N' : ℕ),
        ∃ (A : ℕ) (B : ℕ),
          ∀ (m n : ℕ),
            m ≤ N' →
              (m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
                  ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1) ≤
                A * n + B

axiom hol_NADD_MUL_LINV_LEMMA8 : 
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (B : ℕ),
        ∀ (m n : ℕ),
          (m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
              ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1) ≤
            B * (m + n)

axiom hol_nadd_inv : 
  ∀ (x : nadd), nadd_inv x = if nadd_eq x (nadd_of_num (0 : ℕ)) then nadd_of_num (0 : ℕ) else mk_nadd (nadd_rinv x)

axiom hol_NADD_INV : 
  ∀ (x : nadd), dest_nadd (nadd_inv x) = if nadd_eq x (nadd_of_num (0 : ℕ)) then fun (n : ℕ) ↦ (0 : ℕ) else nadd_rinv x

axiom hol_NADD_MUL_LINV : 
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) → nadd_eq (nadd_mul (nadd_inv x) x) (nadd_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_NADD_INV_0 : 
  nadd_eq (nadd_inv (nadd_of_num (0 : ℕ))) (nadd_of_num (0 : ℕ))

axiom hol_NADD_INV_WELLDEF : 
  ∀ (x y : nadd), nadd_eq x y → nadd_eq (nadd_inv x) (nadd_inv y)

axiom hol_HREAL_OF_NUM_EQ : 
  ∀ (m n : ℕ), (hreal_of_num m = hreal_of_num n) = (m = n)

axiom hol_HREAL_OF_NUM_LE : 
  ∀ (m n : ℕ), hreal_le (hreal_of_num m) (hreal_of_num n) = (m ≤ n)

axiom hol_HREAL_OF_NUM_ADD : 
  ∀ (m n : ℕ), hreal_add (hreal_of_num m) (hreal_of_num n) = hreal_of_num (m + n)

axiom hol_HREAL_OF_NUM_MUL : 
  ∀ (m n : ℕ), hreal_mul (hreal_of_num m) (hreal_of_num n) = hreal_of_num (m * n)

axiom hol_HREAL_LE_REFL : 
  ∀ (x : hreal), hreal_le x x

axiom hol_HREAL_LE_TRANS : 
  ∀ (x y z : hreal), hreal_le x y ∧ hreal_le y z → hreal_le x z

axiom hol_HREAL_LE_ANTISYM : 
  ∀ (x y : hreal), (hreal_le x y ∧ hreal_le y x) = (x = y)

axiom hol_HREAL_LE_TOTAL : 
  ∀ (x y : hreal), hreal_le x y ∨ hreal_le y x

axiom hol_HREAL_LE_ADD : 
  ∀ (x y : hreal), hreal_le x (hreal_add x y)

axiom hol_HREAL_LE_EXISTS : 
  ∀ (x y : hreal), hreal_le x y → ∃ (d : hreal), y = hreal_add x d

axiom hol_HREAL_ARCH : 
  ∀ (x : hreal), ∃ (n : ℕ), hreal_le x (hreal_of_num n)

axiom hol_HREAL_ADD_SYM : 
  ∀ (x y : hreal), hreal_add x y = hreal_add y x

axiom hol_HREAL_ADD_ASSOC : 
  ∀ (x y z : hreal), hreal_add x (hreal_add y z) = hreal_add (hreal_add x y) z

axiom hol_HREAL_ADD_LID : 
  ∀ (x : hreal), hreal_add (hreal_of_num (0 : ℕ)) x = x

axiom hol_HREAL_ADD_LCANCEL : 
  ∀ (x y z : hreal), hreal_add x y = hreal_add x z → y = z

axiom hol_HREAL_MUL_SYM : 
  ∀ (x y : hreal), hreal_mul x y = hreal_mul y x

axiom hol_HREAL_MUL_ASSOC : 
  ∀ (x y z : hreal), hreal_mul x (hreal_mul y z) = hreal_mul (hreal_mul x y) z

axiom hol_HREAL_MUL_LID : 
  ∀ (x : hreal), hreal_mul (hreal_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) x = x

axiom hol_HREAL_ADD_LDISTRIB : 
  ∀ (x y z : hreal), hreal_mul x (hreal_add y z) = hreal_add (hreal_mul x y) (hreal_mul x z)

axiom hol_HREAL_MUL_LINV : 
  ∀ (x : hreal), ¬x = hreal_of_num (0 : ℕ) → hreal_mul (hreal_inv x) x = hreal_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_HREAL_INV_0 : 
  hreal_inv (hreal_of_num (0 : ℕ)) = hreal_of_num (0 : ℕ)

axiom hol_HREAL_LE_EXISTS_DEF : 
  ∀ (m n : hreal), hreal_le m n = ∃ (d : hreal), n = hreal_add m d

axiom hol_HREAL_EQ_ADD_LCANCEL : 
  ∀ (m n p : hreal), (hreal_add m n = hreal_add m p) = (n = p)

axiom hol_HREAL_EQ_ADD_RCANCEL : 
  ∀ (m n p : hreal), (hreal_add m p = hreal_add n p) = (m = n)

axiom hol_HREAL_LE_ADD_LCANCEL : 
  ∀ (m n p : hreal), hreal_le (hreal_add m n) (hreal_add m p) = hreal_le n p

axiom hol_HREAL_LE_ADD_RCANCEL : 
  ∀ (m n p : hreal), hreal_le (hreal_add m p) (hreal_add n p) = hreal_le m n

axiom hol_HREAL_ADD_RID : 
  ∀ (n : hreal), hreal_add n (hreal_of_num (0 : ℕ)) = n

axiom hol_HREAL_ADD_RDISTRIB : 
  ∀ (m n p : hreal), hreal_mul (hreal_add m n) p = hreal_add (hreal_mul m p) (hreal_mul n p)

axiom hol_HREAL_MUL_LZERO : 
  ∀ (m : hreal), hreal_mul (hreal_of_num (0 : ℕ)) m = hreal_of_num (0 : ℕ)

axiom hol_HREAL_MUL_RZERO : 
  ∀ (m : hreal), hreal_mul m (hreal_of_num (0 : ℕ)) = hreal_of_num (0 : ℕ)

axiom hol_HREAL_ADD_AC : 
  ∀ (n m p : hreal),
    hreal_add m n = hreal_add n m ∧
      hreal_add (hreal_add m n) p = hreal_add m (hreal_add n p) ∧
        hreal_add m (hreal_add n p) = hreal_add n (hreal_add m p)

axiom hol_HREAL_LE_ADD2 : 
  ∀ (a b c d : hreal), hreal_le a b ∧ hreal_le c d → hreal_le (hreal_add a c) (hreal_add b d)

axiom hol_HREAL_LE_MUL_RCANCEL_IMP : 
  ∀ (a b c : hreal), hreal_le a b → hreal_le (hreal_mul a c) (hreal_mul b c)

axiom hol_treal_of_num : 
  ∀ (n : ℕ), treal_of_num n = (hreal_of_num n, hreal_of_num (0 : ℕ))

axiom hol_treal_neg : 
  ∀ (y x : hreal), treal_neg (x, y) = (y, x)

axiom hol_treal_add : 
  ∀ (x1 x2 y1 y2 : hreal), treal_add (x1, y1) (x2, y2) = (hreal_add x1 x2, hreal_add y1 y2)

axiom hol_treal_mul : 
  ∀ (x1 y2 y1 x2 : hreal),
    treal_mul (x1, y1) (x2, y2) =
      (hreal_add (hreal_mul x1 x2) (hreal_mul y1 y2), hreal_add (hreal_mul x1 y2) (hreal_mul y1 x2))

axiom hol_treal_le : 
  ∀ (x1 y2 x2 y1 : hreal), treal_le (x1, y1) (x2, y2) = hreal_le (hreal_add x1 y2) (hreal_add x2 y1)

axiom hol_treal_inv : 
  ∀ (y x : hreal),
    treal_inv (x, y) =
      if x = y then (hreal_of_num (0 : ℕ), hreal_of_num (0 : ℕ))
      else
        if hreal_le y x then (hreal_inv (Classical.epsilon fun (d : hreal) ↦ x = hreal_add y d), hreal_of_num (0 : ℕ))
        else (hreal_of_num (0 : ℕ), hreal_inv (Classical.epsilon fun (d : hreal) ↦ y = hreal_add x d))

axiom hol_treal_eq : 
  ∀ (x1 y2 x2 y1 : hreal), treal_eq (x1, y1) (x2, y2) = (hreal_add x1 y2 = hreal_add x2 y1)

axiom hol_TREAL_EQ_REFL : 
  ∀ (x : hreal × hreal), treal_eq x x

axiom hol_TREAL_EQ_SYM : 
  ∀ (x y : hreal × hreal), treal_eq x y = treal_eq y x

axiom hol_TREAL_EQ_TRANS : 
  ∀ (x y z : hreal × hreal), treal_eq x y ∧ treal_eq y z → treal_eq x z

axiom hol_TREAL_EQ_AP : 
  ∀ (x y : hreal × hreal), x = y → treal_eq x y

axiom hol_TREAL_OF_NUM_EQ : 
  ∀ (m n : ℕ), treal_eq (treal_of_num m) (treal_of_num n) = (m = n)

axiom hol_TREAL_OF_NUM_LE : 
  ∀ (m n : ℕ), treal_le (treal_of_num m) (treal_of_num n) = (m ≤ n)

axiom hol_TREAL_OF_NUM_ADD : 
  ∀ (m n : ℕ), treal_eq (treal_add (treal_of_num m) (treal_of_num n)) (treal_of_num (m + n))

axiom hol_TREAL_OF_NUM_MUL : 
  ∀ (m n : ℕ), treal_eq (treal_mul (treal_of_num m) (treal_of_num n)) (treal_of_num (m * n))

axiom hol_TREAL_ADD_SYM_EQ : 
  ∀ (x y : hreal × hreal), treal_add x y = treal_add y x

axiom hol_TREAL_MUL_SYM_EQ : 
  ∀ (x y : hreal × hreal), treal_mul x y = treal_mul y x

axiom hol_TREAL_ADD_SYM : 
  ∀ (x y : hreal × hreal), treal_eq (treal_add x y) (treal_add y x)

axiom hol_TREAL_ADD_ASSOC : 
  ∀ (x y z : hreal × hreal), treal_eq (treal_add x (treal_add y z)) (treal_add (treal_add x y) z)

axiom hol_TREAL_ADD_LID : 
  ∀ (x : hreal × hreal), treal_eq (treal_add (treal_of_num (0 : ℕ)) x) x

axiom hol_TREAL_ADD_LINV : 
  ∀ (x : hreal × hreal), treal_eq (treal_add (treal_neg x) x) (treal_of_num (0 : ℕ))

axiom hol_TREAL_MUL_SYM : 
  ∀ (x y : hreal × hreal), treal_eq (treal_mul x y) (treal_mul y x)

axiom hol_TREAL_MUL_ASSOC : 
  ∀ (x y z : hreal × hreal), treal_eq (treal_mul x (treal_mul y z)) (treal_mul (treal_mul x y) z)

axiom hol_TREAL_MUL_LID : 
  ∀ (x : hreal × hreal), treal_eq (treal_mul (treal_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) x) x

axiom hol_TREAL_ADD_LDISTRIB : 
  ∀ (x y z : hreal × hreal), treal_eq (treal_mul x (treal_add y z)) (treal_add (treal_mul x y) (treal_mul x z))

axiom hol_TREAL_LE_REFL : 
  ∀ (x : hreal × hreal), treal_le x x

axiom hol_TREAL_LE_ANTISYM : 
  ∀ (x y : hreal × hreal), (treal_le x y ∧ treal_le y x) = treal_eq x y

axiom hol_TREAL_LE_TRANS : 
  ∀ (x y z : hreal × hreal), treal_le x y ∧ treal_le y z → treal_le x z

axiom hol_TREAL_LE_TOTAL : 
  ∀ (x y : hreal × hreal), treal_le x y ∨ treal_le y x

axiom hol_TREAL_LE_LADD_IMP : 
  ∀ (x y z : hreal × hreal), treal_le y z → treal_le (treal_add x y) (treal_add x z)

axiom hol_TREAL_LE_MUL : 
  ∀ (x y : hreal × hreal),
    treal_le (treal_of_num (0 : ℕ)) x ∧ treal_le (treal_of_num (0 : ℕ)) y →
      treal_le (treal_of_num (0 : ℕ)) (treal_mul x y)

axiom hol_TREAL_INV_0 : 
  treal_eq (treal_inv (treal_of_num (0 : ℕ))) (treal_of_num (0 : ℕ))

axiom hol_TREAL_MUL_LINV : 
  ∀ (x : hreal × hreal),
    ¬treal_eq x (treal_of_num (0 : ℕ)) →
      treal_eq (treal_mul (treal_inv x) x) (treal_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_TREAL_OF_NUM_WELLDEF : 
  ∀ (m n : ℕ), m = n → treal_eq (treal_of_num m) (treal_of_num n)

axiom hol_TREAL_NEG_WELLDEF : 
  ∀ (x1 x2 : hreal × hreal), treal_eq x1 x2 → treal_eq (treal_neg x1) (treal_neg x2)

axiom hol_TREAL_ADD_WELLDEFR : 
  ∀ (x1 x2 y : hreal × hreal), treal_eq x1 x2 → treal_eq (treal_add x1 y) (treal_add x2 y)

axiom hol_TREAL_ADD_WELLDEF : 
  ∀ (x1 x2 y1 y2 : hreal × hreal), treal_eq x1 x2 ∧ treal_eq y1 y2 → treal_eq (treal_add x1 y1) (treal_add x2 y2)

axiom hol_TREAL_MUL_WELLDEFR : 
  ∀ (x1 x2 y : hreal × hreal), treal_eq x1 x2 → treal_eq (treal_mul x1 y) (treal_mul x2 y)

axiom hol_TREAL_MUL_WELLDEF : 
  ∀ (x1 x2 y1 y2 : hreal × hreal), treal_eq x1 x2 ∧ treal_eq y1 y2 → treal_eq (treal_mul x1 y1) (treal_mul x2 y2)

axiom hol_TREAL_EQ_IMP_LE : 
  ∀ (x y : hreal × hreal), treal_eq x y → treal_le x y

axiom hol_TREAL_LE_WELLDEF : 
  ∀ (x1 x2 y1 y2 : hreal × hreal), treal_eq x1 x2 ∧ treal_eq y1 y2 → treal_le x1 y1 = treal_le x2 y2

axiom hol_TREAL_INV_WELLDEF : 
  ∀ (x y : hreal × hreal), treal_eq x y → treal_eq (treal_inv x) (treal_inv y)

axiom hol_REAL_ADD_SYM : 
  ∀ (x y : ℝ), x + y = y + x

axiom hol_REAL_ADD_ASSOC : 
  ∀ (x y z : ℝ), x + (y + z) = x + y + z

axiom hol_REAL_ADD_LID : 
  ∀ (x : ℝ), ↑(0 : ℕ) + x = x

axiom hol_REAL_ADD_LINV : 
  ∀ (x : ℝ), -x + x = ↑(0 : ℕ)

axiom hol_REAL_MUL_SYM : 
  ∀ (x y : ℝ), x * y = y * x

axiom hol_REAL_MUL_ASSOC : 
  ∀ (x y z : ℝ), x * (y * z) = x * y * z

axiom hol_REAL_MUL_LID : 
  ∀ (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * x = x

axiom hol_REAL_ADD_LDISTRIB : 
  ∀ (x y z : ℝ), x * (y + z) = x * y + x * z

axiom hol_REAL_LE_REFL : 
  ∀ (x : ℝ), x ≤ x

axiom hol_REAL_LE_ANTISYM : 
  ∀ (x y : ℝ), (x ≤ y ∧ y ≤ x) = (x = y)

axiom hol_REAL_LE_TRANS : 
  ∀ (x y z : ℝ), x ≤ y ∧ y ≤ z → x ≤ z

axiom hol_REAL_LE_TOTAL : 
  ∀ (x y : ℝ), x ≤ y ∨ y ≤ x

axiom hol_REAL_LE_LADD_IMP : 
  ∀ (x y z : ℝ), y ≤ z → x + y ≤ x + z

axiom hol_REAL_LE_MUL : 
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) ≤ x * y

axiom hol_REAL_INV_0 : 
  (↑(0 : ℕ) : ℝ)⁻¹ = (↑(0 : ℕ) : ℝ)

axiom hol_REAL_MUL_LINV : 
  ∀ (x : ℝ), ¬x = ↑(0 : ℕ) → x⁻¹ * x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_OF_NUM_EQ : 
  ∀ (m n : ℕ), ((↑m : ℝ) = (↑n : ℝ)) = (m = n)

axiom hol_REAL_OF_NUM_LE : 
  ∀ (m n : ℕ), ((↑m : ℝ) ≤ (↑n : ℝ)) = (m ≤ n)

axiom hol_REAL_OF_NUM_ADD : 
  ∀ (m n : ℕ), (↑m : ℝ) + (↑n : ℝ) = (↑(m + n) : ℝ)

axiom hol_REAL_OF_NUM_MUL : 
  ∀ (m n : ℕ), (↑m : ℝ) * (↑n : ℝ) = (↑(m * n) : ℝ)

axiom hol_real_sub : 
  ∀ (x y : ℝ), x - y = x + -y

axiom hol_real_lt : 
  ∀ (y x : ℝ), (x < y) = ¬y ≤ x

axiom hol_real_ge : 
  ∀ (y x : ℝ), (x ≥ y) = (y ≤ x)

axiom hol_real_gt : 
  ∀ (y x : ℝ), (x > y) = (y < x)

axiom hol_real_abs : 
  ∀ (x : ℝ), |(x)| = if ↑(0 : ℕ) ≤ x then x else -x

axiom hol_real_pow : 
  ∀ (x : ℝ), x ^ (0 : ℕ) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ ∀ (n : ℕ), x ^ (n + (1 : ℕ)) = x * x ^ n

axiom hol_real_div : 
  ∀ (x y : ℝ), x / y = x * y⁻¹

axiom hol_real_max : 
  ∀ (n m : ℝ), max m n = if m ≤ n then n else m

axiom hol_real_min : 
  ∀ (m n : ℝ), min m n = if m ≤ n then m else n

axiom hol_REAL_HREAL_LEMMA1 : 
  ∃ (r : hreal → ℝ), (∀ (x : ℝ), (↑(0 : ℕ) ≤ x) = ∃ (y : hreal), x = r y) ∧ ∀ (y z : hreal), hreal_le y z = (r y ≤ r z)

axiom hol_REAL_HREAL_LEMMA2 : 
  ∃ (h : ℝ → hreal) (r : hreal → ℝ),
    (∀ (x : hreal), h (r x) = x) ∧
      (∀ (x : ℝ), ↑(0 : ℕ) ≤ x → r (h x) = x) ∧
        (∀ (x : hreal), ↑(0 : ℕ) ≤ r x) ∧ ∀ (x y : hreal), hreal_le x y = (r x ≤ r y)

axiom hol_REAL_COMPLETE_SOMEPOS : 
  ∀ (P : Set ℝ),
    ((∃ (x : ℝ), P x ∧ ↑(0 : ℕ) ≤ x) ∧ ∃ (M : ℝ), ∀ (x : ℝ), P x → x ≤ M) →
      ∃ (M : ℝ), (∀ (x : ℝ), P x → x ≤ M) ∧ ∀ (M' : ℝ), (∀ (x : ℝ), P x → x ≤ M') → M ≤ M'

axiom hol_REAL_COMPLETE : 
  ∀ (P : Set ℝ),
    ((∃ (x : ℝ), P x) ∧ ∃ (M : ℝ), ∀ (x : ℝ), P x → x ≤ M) →
      ∃ (M : ℝ), (∀ (x : ℝ), P x → x ≤ M) ∧ ∀ (M' : ℝ), (∀ (x : ℝ), P x → x ≤ M') → M ≤ M'

axiom hol_REAL_ADD_AC : 
  ∀ (n m p : ℝ), m + n = n + m ∧ m + n + p = m + (n + p) ∧ m + (n + p) = n + (m + p)

axiom hol_REAL_ADD_RINV : 
  ∀ (x : ℝ), x + -x = ↑(0 : ℕ)

axiom hol_REAL_EQ_ADD_LCANCEL : 
  ∀ (x y z : ℝ), (x + y = x + z) = (y = z)

axiom hol_REAL_EQ_ADD_RCANCEL : 
  ∀ (x y z : ℝ), (x + z = y + z) = (x = y)

axiom hol_REAL_MUL_RZERO : 
  ∀ (x : ℝ), x * ↑(0 : ℕ) = ↑(0 : ℕ)

axiom hol_REAL_MUL_LZERO : 
  ∀ (x : ℝ), ↑(0 : ℕ) * x = ↑(0 : ℕ)

axiom hol_REAL_NEG_NEG : 
  ∀ (x : ℝ), - -x = x

axiom hol_REAL_MUL_RNEG : 
  ∀ (x y : ℝ), x * -y = -(x * y)

axiom hol_REAL_MUL_LNEG : 
  ∀ (x y : ℝ), -x * y = -(x * y)

axiom hol_REAL_NEG_ADD : 
  ∀ (x y : ℝ), -(x + y) = -x + -y

axiom hol_REAL_ADD_RID : 
  ∀ (x : ℝ), x + ↑(0 : ℕ) = x

axiom hol_REAL_NEG_0 : 
  -(↑(0 : ℕ) : ℝ) = (↑(0 : ℕ) : ℝ)

axiom hol_REAL_LE_LNEG : 
  ∀ (x y : ℝ), (-x ≤ y) = (↑(0 : ℕ) ≤ x + y)

axiom hol_REAL_LE_NEG2 : 
  ∀ (x y : ℝ), (-x ≤ -y) = (y ≤ x)

axiom hol_REAL_LE_RNEG : 
  ∀ (x y : ℝ), (x ≤ -y) = (x + y ≤ ↑(0 : ℕ))

axiom hol_REAL_OF_NUM_POW : 
  ∀ (x n : ℕ), (↑x : ℝ) ^ n = (↑(x ^ n) : ℝ)

axiom hol_REAL_POW_NEG : 
  ∀ (x : ℝ) (n : ℕ), (-x) ^ n = if Even n then x ^ n else -x ^ n

axiom hol_REAL_ABS_NUM : 
  ∀ (n : ℕ), |((↑n : ℝ))| = (↑n : ℝ)

axiom hol_REAL_ABS_NEG : 
  ∀ (x : ℝ), |(-x)| = |(x)|

axiom hol_REAL_LTE_TOTAL : 
  ∀ (x y : ℝ), x < y ∨ y ≤ x

axiom hol_REAL_LET_TOTAL : 
  ∀ (x y : ℝ), x ≤ y ∨ y < x

axiom hol_REAL_LT_IMP_LE : 
  ∀ (x y : ℝ), x < y → x ≤ y

axiom hol_REAL_LTE_TRANS : 
  ∀ (x y z : ℝ), x < y ∧ y ≤ z → x < z

axiom hol_REAL_LET_TRANS : 
  ∀ (x y z : ℝ), x ≤ y ∧ y < z → x < z

axiom hol_REAL_LT_TRANS : 
  ∀ (x y z : ℝ), x < y ∧ y < z → x < z

axiom hol_REAL_LE_ADD : 
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) ≤ x + y

axiom hol_REAL_LTE_ANTISYM : 
  ∀ (x y : ℝ), ¬(x < y ∧ y ≤ x)

axiom hol_REAL_SUB_LE : 
  ∀ (x y : ℝ), (↑(0 : ℕ) ≤ x - y) = (y ≤ x)

axiom hol_REAL_NEG_SUB : 
  ∀ (x y : ℝ), -(x - y) = y - x

axiom hol_REAL_LE_LT : 
  ∀ (x y : ℝ), (x ≤ y) = (x < y ∨ x = y)

axiom hol_REAL_SUB_LT : 
  ∀ (x y : ℝ), (↑(0 : ℕ) < x - y) = (y < x)

axiom hol_REAL_NOT_LT : 
  ∀ (x y : ℝ), (¬x < y) = (y ≤ x)

axiom hol_REAL_SUB_0 : 
  ∀ (x y : ℝ), (x - y = ↑(0 : ℕ)) = (x = y)

axiom hol_REAL_LT_LE : 
  ∀ (x y : ℝ), (x < y) = (x ≤ y ∧ ¬x = y)

axiom hol_REAL_LT_REFL : 
  ∀ (x : ℝ), ¬x < x

axiom hol_REAL_LTE_ADD : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) < x + y

axiom hol_REAL_LET_ADD : 
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x + y

axiom hol_REAL_LT_ADD : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x + y

axiom hol_REAL_ENTIRE : 
  ∀ (x y : ℝ), (x * y = ↑(0 : ℕ)) = (x = ↑(0 : ℕ) ∨ y = ↑(0 : ℕ))

axiom hol_REAL_LE_NEGTOTAL : 
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x ∨ ↑(0 : ℕ) ≤ -x

axiom hol_REAL_LE_SQUARE : 
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x * x

axiom hol_REAL_MUL_RID : 
  ∀ (x : ℝ), x * ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = x

axiom hol_REAL_POW_2 : 
  ∀ (x : ℝ), x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x * x

axiom hol_REAL_POLY_CLAUSES : 
  (∀ (x y z : ℝ), x + (y + z) = x + y + z) ∧
    (∀ (x y : ℝ), x + y = y + x) ∧
      (∀ (x : ℝ), ↑(0 : ℕ) + x = x) ∧
        (∀ (x y z : ℝ), x * (y * z) = x * y * z) ∧
          (∀ (x y : ℝ), x * y = y * x) ∧
            (∀ (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * x = x) ∧
              (∀ (x : ℝ), ↑(0 : ℕ) * x = ↑(0 : ℕ)) ∧
                (∀ (x y z : ℝ), x * (y + z) = x * y + x * z) ∧
                  (∀ (x : ℝ), x ^ (0 : ℕ) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∧
                    ∀ (x : ℝ) (n : ℕ), x ^ (n + (1 : ℕ)) = x * x ^ n

axiom hol_REAL_POLY_NEG_CLAUSES : 
  (∀ (x : ℝ), -x = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * x) ∧ ∀ (x y : ℝ), x - y = x + -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * y

axiom hol_REAL_POS : 
  ∀ (n : ℕ), (↑(0 : ℕ) : ℝ) ≤ (↑n : ℝ)

axiom hol_REAL_LT_NZ : 
  ∀ (n : ℕ), (¬(↑n : ℝ) = (↑(0 : ℕ) : ℝ)) = ((↑(0 : ℕ) : ℝ) < (↑n : ℝ))

axiom hol_REAL_POS_LT : 
  ∀ (n : ℕ), (↑(0 : ℕ) : ℝ) < (↑(n + (1 : ℕ)) : ℝ)

axiom hol_REAL_OF_NUM_LT : 
  ∀ (m n : ℕ), ((↑m : ℝ) < (↑n : ℝ)) = (m < n)

axiom hol_REAL_OF_NUM_GE : 
  ∀ (m n : ℕ), ((↑m : ℝ) ≥ (↑n : ℝ)) = (m ≥ n)

axiom hol_REAL_OF_NUM_GT : 
  ∀ (m n : ℕ), ((↑m : ℝ) > (↑n : ℝ)) = (m > n)

axiom hol_REAL_OF_NUM_MAX : 
  ∀ (m n : ℕ), max (↑m : ℝ) (↑n : ℝ) = (↑(max m n) : ℝ)

axiom hol_REAL_OF_NUM_MIN : 
  ∀ (m n : ℕ), min (↑m : ℝ) (↑n : ℝ) = (↑(min m n) : ℝ)

axiom hol_REAL_OF_NUM_SUC : 
  ∀ (n : ℕ), (↑n : ℝ) + (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ) = (↑(n + (1 : ℕ)) : ℝ)

axiom hol_REAL_OF_NUM_SUB : 
  ∀ (m n : ℕ), m ≤ n → (↑n : ℝ) - (↑m : ℝ) = (↑(n - m) : ℝ)

axiom hol_REAL_OF_NUM_SUB_CASES : 
  ∀ (m n : ℕ), (↑m : ℝ) - (↑n : ℝ) = if n ≤ m then (↑(m - n) : ℝ) else -(↑(n - m) : ℝ)

axiom hol_REAL_OF_NUM_CLAUSES : 
  (∀ (m n : ℕ), ((↑m : ℝ) = (↑n : ℝ)) = (m = n)) ∧
    (∀ (m n : ℕ), ((↑m : ℝ) ≥ (↑n : ℝ)) = (m ≥ n)) ∧
      (∀ (m n : ℕ), ((↑m : ℝ) > (↑n : ℝ)) = (m > n)) ∧
        (∀ (m n : ℕ), ((↑m : ℝ) ≤ (↑n : ℝ)) = (m ≤ n)) ∧
          (∀ (m n : ℕ), ((↑m : ℝ) < (↑n : ℝ)) = (m < n)) ∧
            (∀ (m n : ℕ), max (↑m : ℝ) (↑n : ℝ) = (↑(max m n) : ℝ)) ∧
              (∀ (m n : ℕ), min (↑m : ℝ) (↑n : ℝ) = (↑(min m n) : ℝ)) ∧
                (∀ (m n : ℕ), (↑m : ℝ) + (↑n : ℝ) = (↑(m + n) : ℝ)) ∧
                  (∀ (m n : ℕ), (↑m : ℝ) * (↑n : ℝ) = (↑(m * n) : ℝ)) ∧ ∀ (x n : ℕ), (↑x : ℝ) ^ n = (↑(x ^ n) : ℝ)

axiom hol_REAL_MUL_AC : 
  ∀ (n m p : ℝ), m * n = n * m ∧ m * n * p = m * (n * p) ∧ m * (n * p) = n * (m * p)

axiom hol_REAL_ADD_RDISTRIB : 
  ∀ (x y z : ℝ), (x + y) * z = x * z + y * z

axiom hol_REAL_LT_LADD_IMP : 
  ∀ (x y z : ℝ), y < z → x + y < x + z

axiom hol_REAL_LT_MUL : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x * y

axiom hol_REAL_EQ_ADD_LCANCEL_0 : 
  ∀ (x y : ℝ), (x + y = x) = (y = ↑(0 : ℕ))

axiom hol_REAL_EQ_ADD_RCANCEL_0 : 
  ∀ (x y : ℝ), (x + y = y) = (x = ↑(0 : ℕ))

axiom hol_REAL_LNEG_UNIQ : 
  ∀ (x y : ℝ), (x + y = ↑(0 : ℕ)) = (x = -y)

axiom hol_REAL_RNEG_UNIQ : 
  ∀ (x y : ℝ), (x + y = ↑(0 : ℕ)) = (y = -x)

axiom hol_REAL_NEG_LMUL : 
  ∀ (x y : ℝ), -(x * y) = -x * y

axiom hol_REAL_NEG_RMUL : 
  ∀ (x y : ℝ), -(x * y) = x * -y

axiom hol_REAL_NEG_MUL2 : 
  ∀ (x y : ℝ), -x * -y = x * y

axiom hol_REAL_LT_LADD : 
  ∀ (x y z : ℝ), (x + y < x + z) = (y < z)

axiom hol_REAL_LT_RADD : 
  ∀ (x y z : ℝ), (x + z < y + z) = (x < y)

axiom hol_REAL_LT_ANTISYM : 
  ∀ (x y : ℝ), ¬(x < y ∧ y < x)

axiom hol_REAL_LT_GT : 
  ∀ (x y : ℝ), x < y → ¬y < x

axiom hol_REAL_NOT_EQ : 
  ∀ (x y : ℝ), (¬x = y) = (x < y ∨ y < x)

axiom hol_REAL_NOT_LE : 
  ∀ (x y : ℝ), (¬x ≤ y) = (y < x)

axiom hol_REAL_LET_ANTISYM : 
  ∀ (x y : ℝ), ¬(x ≤ y ∧ y < x)

axiom hol_REAL_NEG_LT0 : 
  ∀ (x : ℝ), (-x < ↑(0 : ℕ)) = (↑(0 : ℕ) < x)

axiom hol_REAL_NEG_GT0 : 
  ∀ (x : ℝ), (↑(0 : ℕ) < -x) = (x < ↑(0 : ℕ))

axiom hol_REAL_NEG_LE0 : 
  ∀ (x : ℝ), (-x ≤ ↑(0 : ℕ)) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_NEG_GE0 : 
  ∀ (x : ℝ), (↑(0 : ℕ) ≤ -x) = (x ≤ ↑(0 : ℕ))

axiom hol_REAL_LT_TOTAL : 
  ∀ (x y : ℝ), x = y ∨ x < y ∨ y < x

axiom hol_REAL_LT_NEGTOTAL : 
  ∀ (x : ℝ), x = ↑(0 : ℕ) ∨ ↑(0 : ℕ) < x ∨ ↑(0 : ℕ) < -x

axiom hol_REAL_LE_01 : 
  (↑(0 : ℕ) : ℝ) ≤ (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)

axiom hol_REAL_LT_01 : 
  (↑(0 : ℕ) : ℝ) < (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)

axiom hol_REAL_LE_LADD : 
  ∀ (x y z : ℝ), (x + y ≤ x + z) = (y ≤ z)

axiom hol_REAL_LE_RADD : 
  ∀ (x y z : ℝ), (x + z ≤ y + z) = (x ≤ y)

axiom hol_REAL_LT_ADD2 : 
  ∀ (w x y z : ℝ), w < x ∧ y < z → w + y < x + z

axiom hol_REAL_LE_ADD2 : 
  ∀ (w x y z : ℝ), w ≤ x ∧ y ≤ z → w + y ≤ x + z

axiom hol_REAL_LT_LNEG : 
  ∀ (x y : ℝ), (-x < y) = (↑(0 : ℕ) < x + y)

axiom hol_REAL_LT_RNEG : 
  ∀ (x y : ℝ), (x < -y) = (x + y < ↑(0 : ℕ))

axiom hol_REAL_LT_ADDNEG : 
  ∀ (x y z : ℝ), (y < x + -z) = (y + z < x)

axiom hol_REAL_LT_ADDNEG2 : 
  ∀ (x y z : ℝ), (x + -y < z) = (x < z + y)

axiom hol_REAL_LT_ADD1 : 
  ∀ (x y : ℝ), x ≤ y → x < y + ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_SUB_ADD : 
  ∀ (x y : ℝ), x - y + y = x

axiom hol_REAL_SUB_ADD2 : 
  ∀ (x y : ℝ), y + (x - y) = x

axiom hol_REAL_SUB_REFL : 
  ∀ (x : ℝ), x - x = ↑(0 : ℕ)

axiom hol_REAL_LE_DOUBLE : 
  ∀ (x : ℝ), (↑(0 : ℕ) ≤ x + x) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_LE_NEGL : 
  ∀ (x : ℝ), (-x ≤ x) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_LE_NEGR : 
  ∀ (x : ℝ), (x ≤ -x) = (x ≤ ↑(0 : ℕ))

axiom hol_REAL_NEG_EQ_0 : 
  ∀ (x : ℝ), (-x = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_REAL_ADD_SUB : 
  ∀ (x y : ℝ), x + y - x = y

axiom hol_REAL_NEG_EQ : 
  ∀ (x y : ℝ), (-x = y) = (x = -y)

axiom hol_REAL_NEG_MINUS1 : 
  ∀ (x : ℝ), -x = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * x

axiom hol_REAL_LT_IMP_NE : 
  ∀ (x y : ℝ), x < y → ¬x = y

axiom hol_REAL_LE_ADDR : 
  ∀ (x y : ℝ), (x ≤ x + y) = (↑(0 : ℕ) ≤ y)

axiom hol_REAL_LE_ADDL : 
  ∀ (x y : ℝ), (y ≤ x + y) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_LT_ADDR : 
  ∀ (x y : ℝ), (x < x + y) = (↑(0 : ℕ) < y)

axiom hol_REAL_LT_ADDL : 
  ∀ (x y : ℝ), (y < x + y) = (↑(0 : ℕ) < x)

axiom hol_REAL_SUB_SUB : 
  ∀ (x y : ℝ), x - y - x = -y

axiom hol_REAL_LT_ADD_SUB : 
  ∀ (x y z : ℝ), (x + y < z) = (x < z - y)

axiom hol_REAL_LT_SUB_RADD : 
  ∀ (x y z : ℝ), (x - y < z) = (x < z + y)

axiom hol_REAL_LT_SUB_LADD : 
  ∀ (x y z : ℝ), (x < y - z) = (x + z < y)

axiom hol_REAL_LE_SUB_LADD : 
  ∀ (x y z : ℝ), (x ≤ y - z) = (x + z ≤ y)

axiom hol_REAL_LE_SUB_RADD : 
  ∀ (x y z : ℝ), (x - y ≤ z) = (x ≤ z + y)

axiom hol_REAL_ADD2_SUB2 : 
  ∀ (a b c d : ℝ), a + b - (c + d) = a - c + (b - d)

axiom hol_REAL_SUB_LZERO : 
  ∀ (x : ℝ), ↑(0 : ℕ) - x = -x

axiom hol_REAL_SUB_RZERO : 
  ∀ (x : ℝ), x - ↑(0 : ℕ) = x

axiom hol_REAL_LET_ADD2 : 
  ∀ (w x y z : ℝ), w ≤ x ∧ y < z → w + y < x + z

axiom hol_REAL_LTE_ADD2 : 
  ∀ (w x y z : ℝ), w < x ∧ y ≤ z → w + y < x + z

axiom hol_REAL_SUB_LNEG : 
  ∀ (x y : ℝ), -x - y = -(x + y)

axiom hol_REAL_SUB_RNEG : 
  ∀ (x y : ℝ), x - -y = x + y

axiom hol_REAL_SUB_NEG2 : 
  ∀ (x y : ℝ), -x - -y = y - x

axiom hol_REAL_SUB_TRIANGLE : 
  ∀ (a b c : ℝ), a - b + (b - c) = a - c

axiom hol_REAL_EQ_SUB_LADD : 
  ∀ (x y z : ℝ), (x = y - z) = (x + z = y)

axiom hol_REAL_EQ_SUB_RADD : 
  ∀ (x y z : ℝ), (x - y = z) = (x = z + y)

axiom hol_REAL_SUB_SUB2 : 
  ∀ (x y : ℝ), x - (x - y) = y

axiom hol_REAL_ADD_SUB2 : 
  ∀ (x y : ℝ), x - (x + y) = -y

axiom hol_REAL_EQ_IMP_LE : 
  ∀ (x y : ℝ), x = y → x ≤ y

axiom hol_REAL_LT_IMP_NZ : 
  ∀ (x : ℝ), ↑(0 : ℕ) < x → ¬x = ↑(0 : ℕ)

axiom hol_REAL_DIFFSQ : 
  ∀ (x y : ℝ), (x + y) * (x - y) = x * x - y * y

axiom hol_REAL_EQ_NEG2 : 
  ∀ (x y : ℝ), (-x = -y) = (x = y)

axiom hol_REAL_LT_NEG2 : 
  ∀ (x y : ℝ), (-x < -y) = (y < x)

axiom hol_REAL_SUB_LDISTRIB : 
  ∀ (x y z : ℝ), x * (y - z) = x * y - x * z

axiom hol_REAL_SUB_RDISTRIB : 
  ∀ (x y z : ℝ), (x - y) * z = x * z - y * z

axiom hol_REAL_ABS_ZERO : 
  ∀ (x : ℝ), (|(x)| = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_REAL_ABS_0 : 
  |((↑(0 : ℕ) : ℝ))| = (↑(0 : ℕ) : ℝ)

axiom hol_REAL_ABS_1 : 
  |((↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ))| = (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)

axiom hol_REAL_ABS_TRIANGLE : 
  ∀ (x y : ℝ), |(x + y)| ≤ |(x)| + |(y)|

axiom hol_REAL_ABS_TRIANGLE_LE : 
  ∀ (x y z : ℝ), |(x)| + |(y - x)| ≤ z → |(y)| ≤ z

axiom hol_REAL_ABS_TRIANGLE_LT : 
  ∀ (x y z : ℝ), |(x)| + |(y - x)| < z → |(y)| < z

axiom hol_REAL_ABS_POS : 
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ |(x)|

axiom hol_REAL_ABS_SUB : 
  ∀ (x y : ℝ), |(x - y)| = |(y - x)|

axiom hol_REAL_ABS_NZ : 
  ∀ (x : ℝ), (¬x = ↑(0 : ℕ)) = (↑(0 : ℕ) < |(x)|)

axiom hol_REAL_ABS_ABS : 
  ∀ (x : ℝ), |(|(x)|)| = |(x)|

axiom hol_REAL_ABS_LE : 
  ∀ (x : ℝ), x ≤ |(x)|

axiom hol_REAL_ABS_REFL : 
  ∀ (x : ℝ), (|(x)| = x) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_ABS_BETWEEN : 
  ∀ (x y d : ℝ), (↑(0 : ℕ) < d ∧ x - d < y ∧ y < x + d) = (|(y - x)| < d)

axiom hol_REAL_ABS_BOUND : 
  ∀ (x y d : ℝ), |(x - y)| < d → y < x + d

axiom hol_REAL_ABS_STILLNZ : 
  ∀ (x y : ℝ), |(x - y)| < |(y)| → ¬x = ↑(0 : ℕ)

axiom hol_REAL_ABS_CASES : 
  ∀ (x : ℝ), x = ↑(0 : ℕ) ∨ ↑(0 : ℕ) < |(x)|

axiom hol_REAL_ABS_BETWEEN1 : 
  ∀ (x y z : ℝ), x < z ∧ |(y - x)| < z - x → y < z

axiom hol_REAL_ABS_SIGN : 
  ∀ (x y : ℝ), |(x - y)| < y → ↑(0 : ℕ) < x

axiom hol_REAL_ABS_SIGN2 : 
  ∀ (x y : ℝ), |(x - y)| < -y → x < ↑(0 : ℕ)

axiom hol_REAL_ABS_CIRCLE : 
  ∀ (x y h : ℝ), |(h)| < |(y)| - |(x)| → |(x + h)| < |(y)|

axiom hol_REAL_SUB_ABS : 
  ∀ (x y : ℝ), |(x)| - |(y)| ≤ |(x - y)|

axiom hol_REAL_ABS_SUB_ABS : 
  ∀ (x y : ℝ), |(|(x)| - |(y)|)| ≤ |(x - y)|

axiom hol_REAL_ABS_BETWEEN2 : 
  ∀ (x0 x y0 y : ℝ),
    x0 < y0 ∧
        ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * |(x - x0)| < y0 - x0 ∧
          ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * |(y - y0)| < y0 - x0 →
      x < y

axiom hol_REAL_ABS_BOUNDS : 
  ∀ (x k : ℝ), (|(x)| ≤ k) = (-k ≤ x ∧ x ≤ k)

axiom hol_REAL_BOUNDS_LE : 
  ∀ (x k : ℝ), (-k ≤ x ∧ x ≤ k) = (|(x)| ≤ k)

axiom hol_REAL_BOUNDS_LT : 
  ∀ (x k : ℝ), (-k < x ∧ x < k) = (|(x)| < k)

axiom hol_REAL_MIN_MAX : 
  ∀ (x y : ℝ), min x y = -max (-x) (-y)

axiom hol_REAL_MAX_MIN : 
  ∀ (x y : ℝ), max x y = -min (-x) (-y)

axiom hol_REAL_MAX_MAX : 
  ∀ (x y : ℝ), x ≤ max x y ∧ y ≤ max x y

axiom hol_REAL_MIN_MIN : 
  ∀ (x y : ℝ), min x y ≤ x ∧ min x y ≤ y

axiom hol_REAL_MAX_SYM : 
  ∀ (x y : ℝ), max x y = max y x

axiom hol_REAL_MIN_SYM : 
  ∀ (x y : ℝ), min x y = min y x

axiom hol_REAL_LE_MAX : 
  ∀ (x y z : ℝ), (z ≤ max x y) = (z ≤ x ∨ z ≤ y)

axiom hol_REAL_LE_MIN : 
  ∀ (x y z : ℝ), (z ≤ min x y) = (z ≤ x ∧ z ≤ y)

axiom hol_REAL_LT_MAX : 
  ∀ (x y z : ℝ), (z < max x y) = (z < x ∨ z < y)

axiom hol_REAL_LT_MIN : 
  ∀ (x y z : ℝ), (z < min x y) = (z < x ∧ z < y)

axiom hol_REAL_MAX_LE : 
  ∀ (x y z : ℝ), (max x y ≤ z) = (x ≤ z ∧ y ≤ z)

axiom hol_REAL_MIN_LE : 
  ∀ (x y z : ℝ), (min x y ≤ z) = (x ≤ z ∨ y ≤ z)

axiom hol_REAL_MAX_LT : 
  ∀ (x y z : ℝ), (max x y < z) = (x < z ∧ y < z)

axiom hol_REAL_MIN_LT : 
  ∀ (x y z : ℝ), (min x y < z) = (x < z ∨ y < z)

axiom hol_REAL_MAX_ASSOC : 
  ∀ (x y z : ℝ), max x (max y z) = max (max x y) z

axiom hol_REAL_MIN_ASSOC : 
  ∀ (x y z : ℝ), min x (min y z) = min (min x y) z

axiom hol_REAL_MAX_ACI : 
  ∀ (z x y : ℝ),
    max x y = max y x ∧
      max (max x y) z = max x (max y z) ∧ max x (max y z) = max y (max x z) ∧ max x x = x ∧ max x (max x y) = max x y

axiom hol_REAL_MIN_ACI : 
  ∀ (z x y : ℝ),
    min x y = min y x ∧
      min (min x y) z = min x (min y z) ∧ min x (min y z) = min y (min x z) ∧ min x x = x ∧ min x (min x y) = min x y

axiom hol_REAL_ABS_MUL : 
  ∀ (x y : ℝ), |(x * y)| = |(x)| * |(y)|

axiom hol_REAL_POW_LE : 
  ∀ (x : ℝ) (n : ℕ), ↑(0 : ℕ) ≤ x → ↑(0 : ℕ) ≤ x ^ n

axiom hol_REAL_POW_LT : 
  ∀ (x : ℝ) (n : ℕ), ↑(0 : ℕ) < x → ↑(0 : ℕ) < x ^ n

axiom hol_REAL_ABS_POW : 
  ∀ (x : ℝ) (n : ℕ), |(x ^ n)| = |(x)| ^ n

axiom hol_REAL_LE_LMUL : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) ≤ x ∧ y ≤ z → x * y ≤ x * z

axiom hol_REAL_LE_RMUL : 
  ∀ (x y z : ℝ), x ≤ y ∧ ↑(0 : ℕ) ≤ z → x * z ≤ y * z

axiom hol_REAL_LT_LMUL : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < x ∧ y < z → x * y < x * z

axiom hol_REAL_LT_RMUL : 
  ∀ (x y z : ℝ), x < y ∧ ↑(0 : ℕ) < z → x * z < y * z

axiom hol_REAL_EQ_MUL_LCANCEL : 
  ∀ (x y z : ℝ), (x * y = x * z) = (x = ↑(0 : ℕ) ∨ y = z)

axiom hol_REAL_EQ_MUL_RCANCEL : 
  ∀ (x y z : ℝ), (x * z = y * z) = (x = y ∨ z = ↑(0 : ℕ))

axiom hol_REAL_MUL_LINV_UNIQ : 
  ∀ (x y : ℝ), x * y = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → y⁻¹ = x

axiom hol_REAL_MUL_RINV_UNIQ : 
  ∀ (x y : ℝ), x * y = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → x⁻¹ = y

axiom hol_REAL_INV_INV : 
  ∀ (x : ℝ), x⁻¹⁻¹ = x

axiom hol_REAL_EQ_INV2 : 
  ∀ (x y : ℝ), (x⁻¹ = y⁻¹) = (x = y)

axiom hol_REAL_INV_EQ_0 : 
  ∀ (x : ℝ), (x⁻¹ = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_REAL_LT_INV : 
  ∀ (x : ℝ), ↑(0 : ℕ) < x → ↑(0 : ℕ) < x⁻¹

axiom hol_REAL_LT_INV_EQ : 
  ∀ (x : ℝ), (↑(0 : ℕ) < x⁻¹) = (↑(0 : ℕ) < x)

axiom hol_REAL_INV_NEG : 
  ∀ (x : ℝ), (-x)⁻¹ = -x⁻¹

axiom hol_REAL_LE_INV_EQ : 
  ∀ (x : ℝ), (↑(0 : ℕ) ≤ x⁻¹) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_LE_INV : 
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x → ↑(0 : ℕ) ≤ x⁻¹

axiom hol_REAL_MUL_RINV : 
  ∀ (x : ℝ), ¬x = ↑(0 : ℕ) → x * x⁻¹ = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_INV_1 : 
  (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)⁻¹ = (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)

axiom hol_REAL_INV_EQ_1 : 
  ∀ (x : ℝ), (x⁻¹ = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_REAL_DIV_1 : 
  ∀ (x : ℝ), x / ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = x

axiom hol_REAL_DIV_REFL : 
  ∀ (x : ℝ), ¬x = ↑(0 : ℕ) → x / x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_DIV_RMUL : 
  ∀ (x y : ℝ), ¬y = ↑(0 : ℕ) → x / y * y = x

axiom hol_REAL_DIV_LMUL : 
  ∀ (x y : ℝ), ¬y = ↑(0 : ℕ) → y * (x / y) = x

axiom hol_REAL_DIV_EQ_1 : 
  ∀ (x y : ℝ), (x / y = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x = y ∧ ¬x = ↑(0 : ℕ) ∧ ¬y = ↑(0 : ℕ))

axiom hol_REAL_ABS_INV : 
  ∀ (x : ℝ), |(x⁻¹)| = |(x)|⁻¹

axiom hol_REAL_ABS_DIV : 
  ∀ (x y : ℝ), |(x / y)| = |(x)| / |(y)|

axiom hol_REAL_INV_MUL : 
  ∀ (x y : ℝ), (x * y)⁻¹ = x⁻¹ * y⁻¹

axiom hol_REAL_INV_DIV : 
  ∀ (x y : ℝ), (x / y)⁻¹ = y / x

axiom hol_REAL_POW_MUL : 
  ∀ (x y : ℝ) (n : ℕ), (x * y) ^ n = x ^ n * y ^ n

axiom hol_REAL_POW_INV : 
  ∀ (x : ℝ) (n : ℕ), x⁻¹ ^ n = (x ^ n)⁻¹

axiom hol_REAL_INV_POW : 
  ∀ (x : ℝ) (n : ℕ), (x ^ n)⁻¹ = x⁻¹ ^ n

axiom hol_REAL_POW_DIV : 
  ∀ (x y : ℝ) (n : ℕ), (x / y) ^ n = x ^ n / y ^ n

axiom hol_REAL_DIV_EQ_0 : 
  ∀ (x y : ℝ), (x / y = ↑(0 : ℕ)) = (x = ↑(0 : ℕ) ∨ y = ↑(0 : ℕ))

axiom hol_REAL_POW_ADD : 
  ∀ (x : ℝ) (m n : ℕ), x ^ (m + n) = x ^ m * x ^ n

axiom hol_REAL_POW_NZ : 
  ∀ (x : ℝ) (n : ℕ), ¬x = ↑(0 : ℕ) → ¬x ^ n = ↑(0 : ℕ)

axiom hol_REAL_POW_SUB : 
  ∀ (x : ℝ) (m n : ℕ), ¬x = ↑(0 : ℕ) ∧ m ≤ n → x ^ (n - m) = x ^ n / x ^ m

axiom hol_REAL_LT_LCANCEL_IMP : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < x ∧ x * y < x * z → y < z

axiom hol_REAL_LT_RCANCEL_IMP : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z ∧ x * z < y * z → x < y

axiom hol_REAL_LE_LCANCEL_IMP : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < x ∧ x * y ≤ x * z → y ≤ z

axiom hol_REAL_LE_RCANCEL_IMP : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z ∧ x * z ≤ y * z → x ≤ y

axiom hol_REAL_LE_RMUL_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x * z ≤ y * z) = (x ≤ y)

axiom hol_REAL_LE_LMUL_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (z * x ≤ z * y) = (x ≤ y)

axiom hol_REAL_LT_RMUL_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x * z < y * z) = (x < y)

axiom hol_REAL_LT_LMUL_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (z * x < z * y) = (x < y)

axiom hol_REAL_LE_MUL_EQ : 
  (∀ (x y : ℝ), ↑(0 : ℕ) < x → (↑(0 : ℕ) ≤ x * y) = (↑(0 : ℕ) ≤ y)) ∧
    ∀ (x y : ℝ), ↑(0 : ℕ) < y → (↑(0 : ℕ) ≤ x * y) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_LT_MUL_EQ : 
  (∀ (x y : ℝ), ↑(0 : ℕ) < x → (↑(0 : ℕ) < x * y) = (↑(0 : ℕ) < y)) ∧
    ∀ (x y : ℝ), ↑(0 : ℕ) < y → (↑(0 : ℕ) < x * y) = (↑(0 : ℕ) < x)

axiom hol_REAL_MUL_POS_LT : 
  ∀ (x y : ℝ), (↑(0 : ℕ) < x * y) = (↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y ∨ x < ↑(0 : ℕ) ∧ y < ↑(0 : ℕ))

axiom hol_REAL_MUL_POS_LE : 
  ∀ (x y : ℝ),
    (↑(0 : ℕ) ≤ x * y) = (x = ↑(0 : ℕ) ∨ y = ↑(0 : ℕ) ∨ ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y ∨ x < ↑(0 : ℕ) ∧ y < ↑(0 : ℕ))

axiom hol_REAL_LE_RDIV_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x ≤ y / z) = (x * z ≤ y)

axiom hol_REAL_LE_LDIV_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x / z ≤ y) = (x ≤ y * z)

axiom hol_REAL_LT_RDIV_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x < y / z) = (x * z < y)

axiom hol_REAL_LT_LDIV_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x / z < y) = (x < y * z)

axiom hol_REAL_EQ_RDIV_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x = y / z) = (x * z = y)

axiom hol_REAL_EQ_LDIV_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x / z = y) = (x = y * z)

axiom hol_REAL_LT_DIV2_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x / z < y / z) = (x < y)

axiom hol_REAL_LE_DIV2_EQ : 
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x / z ≤ y / z) = (x ≤ y)

axiom hol_REAL_MUL_2 : 
  ∀ (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * x = x + x

axiom hol_REAL_POW_EQ_0 : 
  ∀ (x : ℝ) (n : ℕ), (x ^ n = ↑(0 : ℕ)) = (x = ↑(0 : ℕ) ∧ ¬n = (0 : ℕ))

axiom hol_REAL_LE_MUL2 : 
  ∀ (w x y z : ℝ), ↑(0 : ℕ) ≤ w ∧ w ≤ x ∧ ↑(0 : ℕ) ≤ y ∧ y ≤ z → w * y ≤ x * z

axiom hol_REAL_LT_MUL2 : 
  ∀ (w x y z : ℝ), ↑(0 : ℕ) ≤ w ∧ w < x ∧ ↑(0 : ℕ) ≤ y ∧ y < z → w * y < x * z

axiom hol_REAL_LT_SQUARE : 
  ∀ (x : ℝ), (↑(0 : ℕ) < x * x) = ¬x = ↑(0 : ℕ)

axiom hol_REAL_POW_1 : 
  ∀ (x : ℝ), x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = x

axiom hol_REAL_POW_ONE : 
  ∀ (n : ℕ), (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ) ^ n = (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)

axiom hol_REAL_LT_INV2 : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ x < y → y⁻¹ < x⁻¹

axiom hol_REAL_LE_INV2 : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ x ≤ y → y⁻¹ ≤ x⁻¹

axiom hol_REAL_LT_LINV : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < y ∧ y⁻¹ < x → x⁻¹ < y

axiom hol_REAL_LT_RINV : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ x < y⁻¹ → y < x⁻¹

axiom hol_REAL_LE_LINV : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < y ∧ y⁻¹ ≤ x → x⁻¹ ≤ y

axiom hol_REAL_LE_RINV : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ x ≤ y⁻¹ → y ≤ x⁻¹

axiom hol_REAL_INV_LE_1 : 
  ∀ (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x → x⁻¹ ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_INV_1_LE : 
  ∀ (x : ℝ), ↑(0 : ℕ) < x ∧ x ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x⁻¹

axiom hol_REAL_INV_LT_1 : 
  ∀ (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x → x⁻¹ < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_INV_1_LT : 
  ∀ (x : ℝ), ↑(0 : ℕ) < x ∧ x < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x⁻¹

axiom hol_REAL_SUB_INV : 
  ∀ (x y : ℝ), ¬x = ↑(0 : ℕ) ∧ ¬y = ↑(0 : ℕ) → x⁻¹ - y⁻¹ = (y - x) / (x * y)

axiom hol_REAL_DOWN : 
  ∀ (d : ℝ), ↑(0 : ℕ) < d → ∃ (e : ℝ), ↑(0 : ℕ) < e ∧ e < d

axiom hol_REAL_DOWN2 : 
  ∀ (d1 d2 : ℝ), ↑(0 : ℕ) < d1 ∧ ↑(0 : ℕ) < d2 → ∃ (e : ℝ), ↑(0 : ℕ) < e ∧ e < d1 ∧ e < d2

axiom hol_REAL_POW_LE2 : 
  ∀ (n : ℕ) (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ x ≤ y → x ^ n ≤ y ^ n

axiom hol_REAL_POW_LE_1 : 
  ∀ (n : ℕ) (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x ^ n

axiom hol_REAL_POW_1_LE : 
  ∀ (n : ℕ) (x : ℝ), ↑(0 : ℕ) ≤ x ∧ x ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → x ^ n ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_POW_MONO : 
  ∀ (m n : ℕ) (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x ∧ m ≤ n → x ^ m ≤ x ^ n

axiom hol_REAL_POW_LT2 : 
  ∀ (n : ℕ) (x y : ℝ), ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ x ∧ x < y → x ^ n < y ^ n

axiom hol_REAL_POW_LT_1 : 
  ∀ (n : ℕ) (x : ℝ), ¬n = (0 : ℕ) ∧ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x ^ n

axiom hol_REAL_POW_1_LT : 
  ∀ (n : ℕ) (x : ℝ),
    ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ x ∧ x < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → x ^ n < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_POW_MONO_LT : 
  ∀ (m n : ℕ) (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x ∧ m < n → x ^ m < x ^ n

axiom hol_REAL_POW_POW : 
  ∀ (x : ℝ) (m n : ℕ), (x ^ m) ^ n = x ^ (m * n)

axiom hol_REAL_EQ_RCANCEL_IMP : 
  ∀ (x y z : ℝ), ¬z = ↑(0 : ℕ) ∧ x * z = y * z → x = y

axiom hol_REAL_EQ_LCANCEL_IMP : 
  ∀ (x y z : ℝ), ¬z = ↑(0 : ℕ) ∧ z * x = z * y → x = y

axiom hol_REAL_LT_DIV : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x / y

axiom hol_REAL_LE_DIV : 
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) ≤ x / y

axiom hol_REAL_DIV_POW2 : 
  ∀ (x : ℝ) (m n : ℕ), ¬x = ↑(0 : ℕ) → x ^ m / x ^ n = if n ≤ m then x ^ (m - n) else (x ^ (n - m))⁻¹

axiom hol_REAL_DIV_POW2_ALT : 
  ∀ (x : ℝ) (m n : ℕ), ¬x = ↑(0 : ℕ) → x ^ m / x ^ n = if n < m then x ^ (m - n) else (x ^ (n - m))⁻¹

axiom hol_REAL_LT_POW2 : 
  ∀ (n : ℕ), (↑(0 : ℕ) : ℝ) < (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) : ℝ) ^ n

axiom hol_REAL_LE_POW2 : 
  ∀ (n : ℕ),
    (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ) ≤ (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) : ℝ) ^ n

axiom hol_REAL_POW2_ABS : 
  ∀ (x : ℝ),
    |(x)| ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_REAL_LE_SQUARE_ABS : 
  ∀ (x y : ℝ),
    (|(x)| ≤ |(y)|) =
      (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ≤
        y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_REAL_LT_SQUARE_ABS : 
  ∀ (x y : ℝ),
    (|(x)| < |(y)|) =
      (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) <
        y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_REAL_EQ_SQUARE_ABS : 
  ∀ (x y : ℝ),
    (|(x)| = |(y)|) =
      (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_REAL_LE_POW_2 : 
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_REAL_LT_POW_2 : 
  ∀ (x : ℝ), (↑(0 : ℕ) < x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) = ¬x = ↑(0 : ℕ)

axiom hol_REAL_SOS_EQ_0 : 
  ∀ (x y : ℝ),
    (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) +
          y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        ↑(0 : ℕ)) =
      (x = ↑(0 : ℕ) ∧ y = ↑(0 : ℕ))

axiom hol_REAL_POW_ZERO : 
  ∀ (n : ℕ), (↑(0 : ℕ) : ℝ) ^ n = if n = (0 : ℕ) then (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ) else (↑(0 : ℕ) : ℝ)

axiom hol_REAL_POW_MONO_INV : 
  ∀ (m n : ℕ) (x : ℝ), ↑(0 : ℕ) ≤ x ∧ x ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ n ≤ m → x ^ m ≤ x ^ n

axiom hol_REAL_POW_LE2_REV : 
  ∀ (n : ℕ) (x y : ℝ), ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ y ∧ x ^ n ≤ y ^ n → x ≤ y

axiom hol_REAL_POW_LT2_REV : 
  ∀ (n : ℕ) (x y : ℝ), ↑(0 : ℕ) ≤ y ∧ x ^ n < y ^ n → x < y

axiom hol_REAL_POW_EQ : 
  ∀ (n : ℕ) (x y : ℝ), ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y ∧ x ^ n = y ^ n → x = y

axiom hol_REAL_POW_EQ_ABS : 
  ∀ (n : ℕ) (x y : ℝ), ¬n = (0 : ℕ) ∧ x ^ n = y ^ n → |(x)| = |(y)|

axiom hol_REAL_POW_EQ_1_IMP : 
  ∀ (x : ℝ) (n : ℕ), ¬n = (0 : ℕ) ∧ x ^ n = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → |(x)| = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_POW_EQ_1 : 
  ∀ (x : ℝ) (n : ℕ),
    (x ^ n = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      (|(x)| = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ (x < ↑(0 : ℕ) → Even n) ∨ n = (0 : ℕ))

axiom hol_REAL_POW_LT2_ODD : 
  ∀ (n : ℕ) (x y : ℝ), x < y ∧ Odd n → x ^ n < y ^ n

axiom hol_REAL_POW_LE2_ODD : 
  ∀ (n : ℕ) (x y : ℝ), x ≤ y ∧ Odd n → x ^ n ≤ y ^ n

axiom hol_REAL_POW_LT2_ODD_EQ : 
  ∀ (n : ℕ) (x y : ℝ), Odd n → (x ^ n < y ^ n) = (x < y)

axiom hol_REAL_POW_LE2_ODD_EQ : 
  ∀ (n : ℕ) (x y : ℝ), Odd n → (x ^ n ≤ y ^ n) = (x ≤ y)

axiom hol_REAL_POW_EQ_ODD_EQ : 
  ∀ (n : ℕ) (x y : ℝ), Odd n → (x ^ n = y ^ n) = (x = y)

axiom hol_REAL_POW_EQ_ODD : 
  ∀ (n : ℕ) (x y : ℝ), Odd n ∧ x ^ n = y ^ n → x = y

axiom hol_REAL_POW_EQ_EQ : 
  ∀ (n : ℕ) (x y : ℝ), (x ^ n = y ^ n) = if Even n then n = (0 : ℕ) ∨ |(x)| = |(y)| else x = y

axiom hol_REAL_EVENPOW_ABS : 
  ∀ (x : ℝ) (n : ℕ), Even n → |(x)| ^ n = x ^ n

axiom hol_REAL_OF_NUM_MOD : 
  ∀ (m n : ℕ), (↑(m % n) : ℝ) = (↑m : ℝ) - (↑(m / n) : ℝ) * (↑n : ℝ)

axiom hol_REAL_OF_NUM_DIV : 
  ∀ (m n : ℕ), (↑(m / n) : ℝ) = (↑m : ℝ) / (↑n : ℝ) - (↑(m % n) : ℝ) / (↑n : ℝ)

axiom hol_REAL_CONVEX_BOUND2_LT : 
  ∀ (b x y a u v : ℝ),
    x < a ∧ y < b ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → u * x + v * y < u * a + v * b

axiom hol_REAL_CONVEX_BOUND2_LE : 
  ∀ (b x y a u v : ℝ),
    x ≤ a ∧ y ≤ b ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → u * x + v * y ≤ u * a + v * b

axiom hol_REAL_CONVEX_BOUND_LT : 
  ∀ (x y a u v : ℝ),
    x < a ∧ y < a ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → u * x + v * y < a

axiom hol_REAL_CONVEX_BOUND_LE : 
  ∀ (x y a u v : ℝ),
    x ≤ a ∧ y ≤ a ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → u * x + v * y ≤ a

axiom hol_REAL_CONVEX_BOUND_GT : 
  ∀ (x y a u v : ℝ),
    a < x ∧ a < y ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → a < u * x + v * y

axiom hol_REAL_CONVEX_BOUND_GE : 
  ∀ (x y a u v : ℝ),
    a ≤ x ∧ a ≤ y ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → a ≤ u * x + v * y

axiom hol_REAL_CONVEX_BOUNDS_LE : 
  ∀ (x y a b u v : ℝ),
    a ≤ x ∧ x ≤ b ∧ a ≤ y ∧ y ≤ b ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) →
      a ≤ u * x + v * y ∧ u * x + v * y ≤ b

axiom hol_REAL_CONVEX_BOUNDS_LT : 
  ∀ (x y a b u v : ℝ),
    a < x ∧ x < b ∧ a < y ∧ y < b ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) →
      a < u * x + v * y ∧ u * x + v * y < b

axiom hol_REAL_ARCH_SIMPLE : 
  ∀ (x : ℝ), ∃ (n : ℕ), x ≤ ↑n

axiom hol_REAL_ARCH_LT : 
  ∀ (x : ℝ), ∃ (n : ℕ), x < ↑n

axiom hol_REAL_ARCH : 
  ∀ (x : ℝ), ↑(0 : ℕ) < x → ∀ (y : ℝ), ∃ (n : ℕ), y < ↑n * x

axiom hol_REAL_ARCH_INV : 
  ∀ (e : ℝ), ((↑(0 : ℕ) : ℝ) < e) = ∃ (n : ℕ), ¬n = (0 : ℕ) ∧ (↑(0 : ℕ) : ℝ) < (↑n : ℝ)⁻¹ ∧ (↑n : ℝ)⁻¹ < e

axiom hol_REAL_POW_LBOUND : 
  ∀ (x : ℝ) (n : ℕ), ↑(0 : ℕ) ≤ x → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + ↑n * x ≤ (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + x) ^ n

axiom hol_REAL_ARCH_POW : 
  ∀ (x y : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x → ∃ (n : ℕ), y < x ^ n

axiom hol_REAL_ARCH_POW2 : 
  ∀ (x : ℝ), ∃ (n : ℕ), x < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ n

axiom hol_REAL_ARCH_POW_INV : 
  ∀ (x y : ℝ), ↑(0 : ℕ) < y ∧ x < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → ∃ (n : ℕ), x ^ n < y

axiom hol_real_sgn : 
  ∀ (x : ℝ),
    x.sign =
      if ↑(0 : ℕ) < x then ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))
      else if x < ↑(0 : ℕ) then -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) else ↑(0 : ℕ)

axiom hol_REAL_SGN_0 : 
  (↑(0 : ℕ) : ℝ).sign = (↑(0 : ℕ) : ℝ)

axiom hol_REAL_SGN_NEG : 
  ∀ (x : ℝ), (-x).sign = -x.sign

axiom hol_REAL_SGN_ABS : 
  ∀ (x : ℝ), x.sign * |(x)| = x

axiom hol_REAL_SGN_ABS_ALT : 
  ∀ (x : ℝ), x.sign * x = |(x)|

axiom hol_REAL_EQ_SGN_ABS : 
  ∀ (x y : ℝ), (x = y) = (x.sign = y.sign ∧ |(x)| = |(y)|)

axiom hol_REAL_ABS_SGN : 
  ∀ (x : ℝ), |(x.sign)| = |(x)|.sign

axiom hol_REAL_SGN : 
  ∀ (x : ℝ), x.sign = x / |(x)|

axiom hol_REAL_SGN_MUL : 
  ∀ (x y : ℝ), (x * y).sign = x.sign * y.sign

axiom hol_REAL_SGN_INV : 
  ∀ (x : ℝ), x⁻¹.sign = x.sign

axiom hol_REAL_SGN_DIV : 
  ∀ (x y : ℝ), (x / y).sign = x.sign / y.sign

axiom hol_REAL_SGN_EQ : 
  (∀ (x : ℝ), (x.sign = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))) ∧
    (∀ (x : ℝ), (x.sign = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x > ↑(0 : ℕ))) ∧
      ∀ (x : ℝ), (x.sign = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x < ↑(0 : ℕ))

axiom hol_REAL_SGN_CASES : 
  ∀ (x : ℝ), x.sign = ↑(0 : ℕ) ∨ x.sign = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∨ x.sign = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_SGN_INEQS : 
  (∀ (x : ℝ), (↑(0 : ℕ) ≤ x.sign) = (↑(0 : ℕ) ≤ x)) ∧
    (∀ (x : ℝ), (↑(0 : ℕ) < x.sign) = (↑(0 : ℕ) < x)) ∧
      (∀ (x : ℝ), (↑(0 : ℕ) ≥ x.sign) = (↑(0 : ℕ) ≥ x)) ∧
        (∀ (x : ℝ), (↑(0 : ℕ) > x.sign) = (↑(0 : ℕ) > x)) ∧
          (∀ (x : ℝ), (↑(0 : ℕ) = x.sign) = (↑(0 : ℕ) = x)) ∧
            (∀ (x : ℝ), (x.sign ≤ ↑(0 : ℕ)) = (x ≤ ↑(0 : ℕ))) ∧
              (∀ (x : ℝ), (x.sign < ↑(0 : ℕ)) = (x < ↑(0 : ℕ))) ∧
                (∀ (x : ℝ), (x.sign ≥ ↑(0 : ℕ)) = (x ≥ ↑(0 : ℕ))) ∧
                  (∀ (x : ℝ), (x.sign > ↑(0 : ℕ)) = (x > ↑(0 : ℕ))) ∧ ∀ (x : ℝ), (x.sign = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_REAL_SGN_POW : 
  ∀ (x : ℝ) (n : ℕ), (x ^ n).sign = x.sign ^ n

axiom hol_REAL_SGN_POW_2 : 
  ∀ (x : ℝ), (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))).sign = |(x)|.sign

axiom hol_REAL_SGN_REAL_SGN : 
  ∀ (x : ℝ), x.sign.sign = x.sign

axiom hol_REAL_INV_SGN : 
  ∀ (x : ℝ), x.sign⁻¹ = x.sign

axiom hol_REAL_SGN_EQ_INEQ : 
  ∀ (x y : ℝ), (x.sign = y.sign) = (x = y ∨ |(x - y)| < max |(x)| |(y)|)

axiom hol_REAL_SGNS_EQ : 
  ∀ (x y : ℝ),
    (x.sign = y.sign) =
      ((x = ↑(0 : ℕ)) = (y = ↑(0 : ℕ)) ∧ (x > ↑(0 : ℕ)) = (y > ↑(0 : ℕ)) ∧ (x < ↑(0 : ℕ)) = (y < ↑(0 : ℕ)))

axiom hol_REAL_SGNS_EQ_ALT : 
  ∀ (x y : ℝ),
    (x.sign = y.sign) = ((x = ↑(0 : ℕ) → y = ↑(0 : ℕ)) ∧ (x > ↑(0 : ℕ) → y > ↑(0 : ℕ)) ∧ (x < ↑(0 : ℕ) → y < ↑(0 : ℕ)))

axiom hol_REAL_WLOG_LE : 
  ∀ (P : ℝ → Set ℝ), ((∀ (x y : ℝ), P x y = P y x) ∧ ∀ (x y : ℝ), x ≤ y → P x y) → ∀ (x y : ℝ), P x y

axiom hol_REAL_WLOG_LT : 
  ∀ (P : ℝ → Set ℝ),
    ((∀ (x : ℝ), P x x) ∧ (∀ (x y : ℝ), P x y = P y x) ∧ ∀ (x y : ℝ), x < y → P x y) → ∀ (x y : ℝ), P x y

axiom hol_REAL_WLOG_LE_3 : 
  ∀ (P : ℝ → ℝ → Set ℝ),
    ((∀ (x y z : ℝ), P x y z → P y x z ∧ P x z y) ∧ ∀ (x y z : ℝ), x ≤ y ∧ y ≤ z → P x y z) → ∀ (x y z : ℝ), P x y z

axiom hol_sqrt : 
  ∀ (x : ℝ),
    SQRT_HOL x =
      Classical.epsilon fun (y : ℝ) ↦
        y.sign = x.sign ∧ y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = |(x)|

axiom hol_SQRT_UNIQUE : 
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ y ∧ y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x → SQRT_HOL x = y

axiom hol_POW_2_SQRT : 
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x → SQRT_HOL (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) = x

axiom hol_SQRT_0 : 
  SQRT_HOL ↑(0 : ℕ) = ↑(0 : ℕ)

axiom hol_SQRT_1 : 
  SQRT_HOL ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_POW_2_SQRT_ABS : 
  ∀ (x : ℝ), SQRT_HOL (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) = |(x)|

axiom hol_SQRT_WORKS_GEN : 
  ∀ (x : ℝ),
    (SQRT_HOL x).sign = x.sign ∧ SQRT_HOL x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = |(x)|

axiom hol_SQRT_UNIQUE_GEN : 
  ∀ (x y : ℝ),
    y.sign = x.sign ∧ y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = |(x)| → SQRT_HOL x = y

axiom hol_SQRT_NEG : 
  ∀ (x : ℝ), SQRT_HOL (-x) = -SQRT_HOL x

axiom hol_REAL_SGN_SQRT : 
  ∀ (x : ℝ), (SQRT_HOL x).sign = x.sign

axiom hol_SQRT_WORKS : 
  ∀ (x : ℝ),
    ↑(0 : ℕ) ≤ x →
      ↑(0 : ℕ) ≤ SQRT_HOL x ∧ SQRT_HOL x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x

axiom hol_REAL_POS_EQ_SQUARE : 
  ∀ (x : ℝ), (↑(0 : ℕ) ≤ x) = ∃ (y : ℝ), y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x

axiom hol_SQRT_POS_LE : 
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x → ↑(0 : ℕ) ≤ SQRT_HOL x

axiom hol_SQRT_POW_2 : 
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x → SQRT_HOL x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x

axiom hol_SQRT_POW2 : 
  ∀ (x : ℝ), (SQRT_HOL x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x) = (↑(0 : ℕ) ≤ x)

axiom hol_SQRT_MUL : 
  ∀ (x y : ℝ), SQRT_HOL (x * y) = SQRT_HOL x * SQRT_HOL y

axiom hol_SQRT_INV : 
  ∀ (x : ℝ), SQRT_HOL x⁻¹ = (SQRT_HOL x)⁻¹

axiom hol_SQRT_DIV : 
  ∀ (x y : ℝ), SQRT_HOL (x / y) = SQRT_HOL x / SQRT_HOL y

axiom hol_SQRT_LT_0 : 
  ∀ (x : ℝ), (↑(0 : ℕ) < SQRT_HOL x) = (↑(0 : ℕ) < x)

axiom hol_SQRT_EQ_0 : 
  ∀ (x : ℝ), (SQRT_HOL x = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_SQRT_LE_0 : 
  ∀ (x : ℝ), (↑(0 : ℕ) ≤ SQRT_HOL x) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_ABS_SQRT : 
  ∀ (x : ℝ), |(SQRT_HOL x)| = SQRT_HOL |(x)|

axiom hol_SQRT_MONO_LT : 
  ∀ (x y : ℝ), x < y → SQRT_HOL x < SQRT_HOL y

axiom hol_SQRT_MONO_LE : 
  ∀ (x y : ℝ), x ≤ y → SQRT_HOL x ≤ SQRT_HOL y

axiom hol_SQRT_MONO_LT_EQ : 
  ∀ (x y : ℝ), (SQRT_HOL x < SQRT_HOL y) = (x < y)

axiom hol_SQRT_MONO_LE_EQ : 
  ∀ (x y : ℝ), (SQRT_HOL x ≤ SQRT_HOL y) = (x ≤ y)

axiom hol_SQRT_INJ : 
  ∀ (x y : ℝ), (SQRT_HOL x = SQRT_HOL y) = (x = y)

axiom hol_SQRT_EQ_1 : 
  ∀ (x : ℝ), (SQRT_HOL x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_SQRT_POS_LT : 
  ∀ (x : ℝ), ↑(0 : ℕ) < x → ↑(0 : ℕ) < SQRT_HOL x

axiom hol_REAL_LE_LSQRT : 
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ y ∧ x ≤ y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) → SQRT_HOL x ≤ y

axiom hol_REAL_LE_RSQRT : 
  ∀ (x y : ℝ), x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ≤ y → x ≤ SQRT_HOL y

axiom hol_REAL_LT_LSQRT : 
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ y ∧ x < y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) → SQRT_HOL x < y

axiom hol_REAL_LT_RSQRT : 
  ∀ (x y : ℝ), x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) < y → x < SQRT_HOL y

axiom hol_SQRT_EVEN_POW2 : 
  ∀ (n : ℕ),
    Even n →
      SQRT_HOL (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ n) =
        ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^
          (n / ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_REAL_DIV_SQRT : 
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x → x / SQRT_HOL x = SQRT_HOL x

axiom hol_REAL_RSQRT_LE : 
  ∀ (x y : ℝ),
    ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y ∧ x ≤ SQRT_HOL y → x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ≤ y

axiom hol_REAL_LSQRT_LE : 
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ SQRT_HOL x ≤ y → x ≤ y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_REAL_SQRT_POW_2 : 
  ∀ (x : ℝ), SQRT_HOL x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = |(x)|

axiom hol_REAL_ABS_LE_SQRT_POS : 
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → |(SQRT_HOL x - SQRT_HOL y)| ≤ SQRT_HOL |(x - y)|

axiom hol_REAL_ABS_LE_SQRT : 
  ∀ (x y : ℝ),
    |(SQRT_HOL x - SQRT_HOL y)| ≤ SQRT_HOL (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * |(x - y)|)