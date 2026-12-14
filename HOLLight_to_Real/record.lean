/- Record fully parametrizing the translation from Lambdapi (lp) to Lean.
   Every HOL-Light type, constant and definition of the standard
   library is a field. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option genInjectivity false
set_option linter.unusedVariables false

namespace HOLTheory

instance {A B : Type} [h : Nonempty B] : Nonempty (A -> B) := Nonempty.intro (fun _ => Classical.choice h)

def imp (p q : Prop) : Prop := p -> q

def FORALL {A : Type} [Nonempty A] (P : A -> Prop) : Prop := ∀ x : A, P x

noncomputable def el {A : Type} [h : Nonempty A] : A := Classical.choice h

end HOLTheory

open HOLTheory

class HOLTheory where
  hol_eq : ∀ {A : Type} [Nonempty A], A -> A -> Prop
  epsilon : ∀ {A : Type} [Nonempty A], (A -> Prop) -> A
  fun_ext : ∀ {a b : Type} [Nonempty a] [Nonempty b] {f g : a -> b}, (∀ x, hol_eq (f x) (g x)) -> hol_eq f g
  prop_ext : ∀ {p q : Prop}, (p -> q) -> (q -> p) -> hol_eq p q
  REFL : ∀ {a : Type} [Nonempty a] (t : a), hol_eq t t
  MK_COMB : ∀ {a b : Type} [Nonempty a] [Nonempty b] {s t : a -> b} {u v : a}, (hol_eq s t) -> (hol_eq u v) -> hol_eq (s u) (t v)
  EQ_MP : ∀ {p q : Prop}, (hol_eq p q) -> p -> q
  TRANS : ∀ {a : Type} [Nonempty a] {x y z : a} (xy : hol_eq x y) (yz : hol_eq y z), hol_eq x z
  SYM : ∀ {a : Type} [Nonempty a] {x y : a} (xy : hol_eq x y), hol_eq y x
  hexists_one : ∀ {A : Type} [Nonempty A], (A -> Prop) -> Prop
  hnot : Prop -> Prop
  hfalse : Prop
  hor : Prop -> Prop -> Prop
  hexists : ∀ {A : Type} [Nonempty A], (A -> Prop) -> Prop
  hand : Prop -> Prop -> Prop
  htrue : Prop
  htrue_intro : htrue
  hand_intro : ∀ {p : Prop}, p -> ∀ {q : Prop}, q -> hand p q
  hand_elim_left : ∀ {p q : Prop}, (hand p q) -> p
  hand_elim_right : ∀ {p q : Prop}, (hand p q) -> q
  hexists_intro : ∀ {a : Type} [Nonempty a] (p : a -> Prop) t, (p t) -> hexists p
  hexists_elim : ∀ {a : Type} [Nonempty a] {p : a -> Prop}, (hexists (fun x => p x)) -> ∀ {r : Prop}, (∀ x : a, (p x) -> r) -> r
  hor_intro_left : ∀ {p : Prop}, p -> ∀ q : Prop, hor p q
  hor_intro_right : ∀ (p : Prop) {q : Prop}, q -> hor p q
  hor_elim : ∀ {p q : Prop}, (hor p q) -> ∀ {r : Prop}, (p -> r) -> (q -> r) -> r
  unit : Type
  [ne_unit : Nonempty unit]
  prod (a0 a1 : Type) [Nonempty a0] [Nonempty a1] : Type
  [ne_prod (a0 a1 : Type) [Nonempty a0] [Nonempty a1] : Nonempty (prod a0 a1)]
  ind : Type
  [ne_ind : Nonempty ind]
  num : Type
  [ne_num : Nonempty num]
  recspace (a0 : Type) [Nonempty a0] : Type
  [ne_recspace (a0 : Type) [Nonempty a0] : Nonempty (recspace a0)]
  SUM (a0 a1 : Type) [Nonempty a0] [Nonempty a1] : Type
  [ne_SUM (a0 a1 : Type) [Nonempty a0] [Nonempty a1] : Nonempty (SUM a0 a1)]
  option (a0 : Type) [Nonempty a0] : Type
  [ne_option (a0 : Type) [Nonempty a0] : Nonempty (option a0)]
  list (a0 : Type) [Nonempty a0] : Type
  [ne_list (a0 : Type) [Nonempty a0] : Nonempty (list a0)]
  char : Type
  [ne_char : Nonempty char]
  nadd : Type
  [ne_nadd : Nonempty nadd]
  hreal : Type
  [ne_hreal : Nonempty hreal]
  Real : Type
  [ne_Real : Nonempty Real]
  htrue_def : hol_eq htrue (hol_eq (fun p : Prop => p) (fun p : Prop => p))
  hand_def : hol_eq hand (fun p : Prop => fun q : Prop => hol_eq (fun f : Prop -> Prop -> Prop => f p q) (fun f : Prop -> Prop -> Prop => f htrue htrue))
  himpl_def : hol_eq imp (fun p : Prop => fun q : Prop => hol_eq (hand p q) p)
  hforall_def : ∀ {A : Type} [Nonempty A], hol_eq (@FORALL A _) (fun P : A -> Prop => hol_eq P (fun x : A => htrue))
  hexists_def : ∀ {A : Type} [Nonempty A], hol_eq (@hexists A _) (fun P : A -> Prop => ∀ q : Prop, (∀ x : A, (P x) -> q) -> q)
  hor_def : hol_eq hor (fun p : Prop => fun q : Prop => ∀ r : Prop, (p -> r) -> (q -> r) -> r)
  hfalse_def : hol_eq hfalse (∀ p : Prop, p)
  hnot_def : hol_eq hnot (fun p : Prop => p -> hfalse)
  hexists_one_def : ∀ {A : Type} [Nonempty A], hol_eq (@hexists_one A _) (fun P : A -> Prop => hand (hexists P) (∀ x : A, ∀ y : A, (hand (P x) (P y)) -> hol_eq x y))
  _FALSITY_ : Prop
  _FALSITY__def : hol_eq _FALSITY_ hfalse
  COND : ∀ {A : Type} [Nonempty A], Prop -> A -> A -> A
  COND_def : ∀ {A : Type} [Nonempty A], hol_eq (@COND A _) (fun t : Prop => fun t1 : A => fun t2 : A => @epsilon A _ (fun x : A => hand ((hol_eq t htrue) -> hol_eq x t1) ((hol_eq t hfalse) -> hol_eq x t2)))
  o : ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C], (B -> C) -> (A -> B) -> A -> C
  o_def : ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C], hol_eq (@o A B C _ _ _) (fun f : B -> C => fun g : A -> B => fun x : A => f (g x))
  I : ∀ {A : Type} [Nonempty A], A -> A
  I_def : ∀ {A : Type} [Nonempty A], hol_eq (@I A _) (fun x : A => x)
  one_ABS : Prop -> unit
  one_REP : unit -> Prop
  one : unit
  one_def : hol_eq one (@epsilon unit _ (fun x : unit => htrue))
  hashek : Prop
  hashek_def : hol_eq hashek htrue
  LET : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B) -> A -> B
  LET_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@LET A B _ _) (fun f : A -> B => fun x : A => f x)
  LET_END : ∀ {A : Type} [Nonempty A], A -> A
  LET_END_def : ∀ {A : Type} [Nonempty A], hol_eq (@LET_END A _) (fun t : A => t)
  GABS : ∀ {A : Type} [Nonempty A], (A -> Prop) -> A
  GABS_def : ∀ {A : Type} [Nonempty A], hol_eq (@GABS A _) (fun P : A -> Prop => @epsilon A _ P)
  GEQ : ∀ {A : Type} [Nonempty A], A -> A -> Prop
  GEQ_def : ∀ {A : Type} [Nonempty A], hol_eq (@GEQ A _) (fun a : A => fun b : A => hol_eq a b)
  _SEQPATTERN : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B -> Prop) -> (A -> B -> Prop) -> A -> B -> Prop
  _SEQPATTERN_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@_SEQPATTERN A B _ _) (fun r : A -> B -> Prop => fun s : A -> B -> Prop => fun x : A => @COND (B -> Prop) _ (hexists (fun y : B => r x y)) (r x) (s x))
  _UNGUARDED_PATTERN : Prop -> Prop -> Prop
  _UNGUARDED_PATTERN_def : hol_eq _UNGUARDED_PATTERN (fun p : Prop => fun r : Prop => hand p r)
  _GUARDED_PATTERN : Prop -> Prop -> Prop -> Prop
  _GUARDED_PATTERN_def : hol_eq _GUARDED_PATTERN (fun p : Prop => fun g : Prop => fun r : Prop => hand p (hand g r))
  _MATCH : ∀ {A B : Type} [Nonempty A] [Nonempty B], A -> (A -> B -> Prop) -> B
  _MATCH_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@_MATCH A B _ _) (fun e : A => fun r : A -> B -> Prop => @COND B _ (@hexists_one B _ (r e)) (@epsilon B _ (r e)) (@epsilon B _ (fun z : B => hfalse)))
  _FUNCTION : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B -> Prop) -> A -> B
  _FUNCTION_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@_FUNCTION A B _ _) (fun r : A -> B -> Prop => fun x : A => @COND B _ (@hexists_one B _ (r x)) (@epsilon B _ (r x)) (@epsilon B _ (fun z : B => hfalse)))
  mk_pair : ∀ {A B : Type} [Nonempty A] [Nonempty B], A -> B -> A -> B -> Prop
  mk_pair_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@mk_pair A B _ _) (fun x : A => fun y : B => fun a : A => fun b : B => hand (hol_eq a x) (hol_eq b y))
  ABS_prod : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B -> Prop) -> prod A B
  REP_prod : ∀ {A B : Type} [Nonempty A] [Nonempty B], (prod A B) -> A -> B -> Prop
  Prod_mk : ∀ {A B : Type} [Nonempty A] [Nonempty B], A -> B -> prod A B
  pair_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@Prod_mk A B _ _) (fun x : A => fun y : B => @ABS_prod A B _ _ (@mk_pair A B _ _ x y))
  FST : ∀ {A B : Type} [Nonempty A] [Nonempty B], (prod A B) -> A
  FST_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@FST A B _ _) (fun p : prod A B => @epsilon A _ (fun x : A => hexists (fun y : B => hol_eq p (@Prod_mk A B _ _ x y))))
  SND : ∀ {A B : Type} [Nonempty A] [Nonempty B], (prod A B) -> B
  SND_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@SND A B _ _) (fun p : prod A B => @epsilon B _ (fun y : B => hexists (fun x : A => hol_eq p (@Prod_mk A B _ _ x y))))
  CURRY : ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C], ((prod A B) -> C) -> A -> B -> C
  CURRY_def : ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C], hol_eq (@CURRY A B C _ _ _) (fun _1283 : (prod A B) -> C => fun _1284 : A => fun _1285 : B => _1283 (@Prod_mk A B _ _ _1284 _1285))
  UNCURRY : ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C], (A -> B -> C) -> (prod A B) -> C
  UNCURRY_def : ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C], hol_eq (@UNCURRY A B C _ _ _) (fun _1304 : A -> B -> C => fun _1305 : prod A B => _1304 (@FST A B _ _ _1305) (@SND A B _ _ _1305))
  PASSOC : ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D], ((prod (prod A B) C) -> D) -> (prod A (prod B C)) -> D
  PASSOC_def : ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D], hol_eq (@PASSOC A B C D _ _ _ _) (fun _1321 : (prod (prod A B) C) -> D => fun _1322 : prod A (prod B C) => _1321 (@Prod_mk (prod A B) C _ _ (@Prod_mk A B _ _ (@FST A (prod B C) _ _ _1322) (@FST B C _ _ (@SND A (prod B C) _ _ _1322))) (@SND B C _ _ (@SND A (prod B C) _ _ _1322))))
  ONE_ONE : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B) -> Prop
  ONE_ONE_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@ONE_ONE A B _ _) (fun _2064 : A -> B => ∀ x1 : A, ∀ x2 : A, (hol_eq (_2064 x1) (_2064 x2)) -> hol_eq x1 x2)
  ONTO : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B) -> Prop
  ONTO_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@ONTO A B _ _) (fun _2069 : A -> B => ∀ y : B, hexists (fun x : A => hol_eq y (_2069 x)))
  IND_SUC : ind -> ind
  IND_SUC_def : hol_eq IND_SUC (@epsilon (ind -> ind) _ (fun f : ind -> ind => hexists (fun z : ind => hand (∀ x1 : ind, ∀ x2 : ind, hol_eq (hol_eq (f x1) (f x2)) (hol_eq x1 x2)) (∀ x : ind, hnot (hol_eq (f x) z)))))
  IND_0 : ind
  IND_0_def : hol_eq IND_0 (@epsilon ind _ (fun z : ind => hand (∀ x1 : ind, ∀ x2 : ind, hol_eq (hol_eq (IND_SUC x1) (IND_SUC x2)) (hol_eq x1 x2)) (∀ x : ind, hnot (hol_eq (IND_SUC x) z))))
  NUM_REP : ind -> Prop
  NUM_REP_def : hol_eq NUM_REP (fun a : ind => ∀ NUM_REP' : ind -> Prop, (∀ a' : ind, (hor (hol_eq a' IND_0) (hexists (fun i : ind => hand (hol_eq a' (IND_SUC i)) (NUM_REP' i)))) -> NUM_REP' a') -> NUM_REP' a)
  mk_num : ind -> num
  dest_num : num -> ind
  _0 : num
  _0_def : hol_eq _0 (mk_num IND_0)
  SUC : num -> num
  SUC_def : hol_eq SUC (fun _2104 : num => mk_num (IND_SUC (dest_num _2104)))
  NUMERAL : num -> num
  NUMERAL_def : hol_eq NUMERAL (fun _2128 : num => _2128)
  BIT0 : num -> num
  BIT0_def : hol_eq BIT0 (@epsilon (num -> num) _ (fun fn : num -> num => hand (hol_eq (fn (NUMERAL _0)) (NUMERAL _0)) (∀ n : num, hol_eq (fn (SUC n)) (SUC (SUC (fn n))))))
  BIT1 : num -> num
  BIT1_def : hol_eq BIT1 (fun _2143 : num => SUC (BIT0 _2143))
  PRE : num -> num
  PRE_def : hol_eq PRE (@epsilon ((prod num (prod num num)) -> num -> num) _ (fun PRE' : (prod num (prod num num)) -> num -> num => ∀ _2151 : prod num (prod num num), hand (hol_eq (PRE' _2151 (NUMERAL _0)) (NUMERAL _0)) (∀ n : num, hol_eq (PRE' _2151 (SUC n)) n)) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))))))
  Nat_add : num -> num -> num
  add_def : hol_eq Nat_add (@epsilon (num -> num -> num -> num) _ (fun add' : num -> num -> num -> num => ∀ _2155 : num, hand (∀ n : num, hol_eq (add' _2155 (NUMERAL _0) n) n) (∀ m : num, ∀ n : num, hol_eq (add' _2155 (SUC m) n) (SUC (add' _2155 m n)))) (NUMERAL (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0))))))))
  Nat_mul : num -> num -> num
  mul_def : hol_eq Nat_mul (@epsilon (num -> num -> num -> num) _ (fun mul' : num -> num -> num -> num => ∀ _2186 : num, hand (∀ n : num, hol_eq (mul' _2186 (NUMERAL _0) n) (NUMERAL _0)) (∀ m : num, ∀ n : num, hol_eq (mul' _2186 (SUC m) n) (Nat_add (mul' _2186 m n) n))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0))))))))
  EXP : num -> num -> num
  EXP_def : hol_eq EXP (@epsilon ((prod num (prod num num)) -> num -> num -> num) _ (fun EXP' : (prod num (prod num num)) -> num -> num -> num => ∀ _2224 : prod num (prod num num), hand (∀ m : num, hol_eq (EXP' _2224 m (NUMERAL _0)) (NUMERAL (BIT1 _0))) (∀ m : num, ∀ n : num, hol_eq (EXP' _2224 m (SUC n)) (Nat_mul m (EXP' _2224 m n)))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))))))
  Nat_le : num -> num -> Prop
  le_def : hol_eq Nat_le (@epsilon ((prod num num) -> num -> num -> Prop) _ (fun le' : (prod num num) -> num -> num -> Prop => ∀ _2241 : prod num num, hand (∀ m : num, hol_eq (le' _2241 m (NUMERAL _0)) (hol_eq m (NUMERAL _0))) (∀ m : num, ∀ n : num, hol_eq (le' _2241 m (SUC n)) (hor (hol_eq m (SUC n)) (le' _2241 m n)))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 (BIT1 _0))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 (BIT1 _0)))))))))
  Nat_lt : num -> num -> Prop
  lt_def : hol_eq Nat_lt (@epsilon (num -> num -> num -> Prop) _ (fun lt : num -> num -> num -> Prop => ∀ _2248 : num, hand (∀ m : num, hol_eq (lt _2248 m (NUMERAL _0)) hfalse) (∀ m : num, ∀ n : num, hol_eq (lt _2248 m (SUC n)) (hor (hol_eq m n) (lt _2248 m n)))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 (BIT1 _0))))))))
  Nat_ge : num -> num -> Prop
  ge_def : hol_eq Nat_ge (fun _2249 : num => fun _2250 : num => Nat_le _2250 _2249)
  Nat_gt : num -> num -> Prop
  gt_def : hol_eq Nat_gt (fun _2261 : num => fun _2262 : num => Nat_lt _2262 _2261)
  MAX : num -> num -> num
  MAX_def : hol_eq MAX (fun _2273 : num => fun _2274 : num => @COND num _ (Nat_le _2273 _2274) _2274 _2273)
  MIN : num -> num -> num
  MIN_def : hol_eq MIN (fun _2285 : num => fun _2286 : num => @COND num _ (Nat_le _2285 _2286) _2285 _2286)
  EVEN : num -> Prop
  EVEN_def : hol_eq EVEN (@epsilon ((prod num (prod num (prod num num))) -> num -> Prop) _ (fun EVEN' : (prod num (prod num (prod num num))) -> num -> Prop => ∀ _2603 : prod num (prod num (prod num num)), hand (hol_eq (EVEN' _2603 (NUMERAL _0)) htrue) (∀ n : num, hol_eq (EVEN' _2603 (SUC n)) (hnot (EVEN' _2603 n)))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0))))))))))))
  ODD : num -> Prop
  ODD_def : hol_eq ODD (@epsilon ((prod num (prod num num)) -> num -> Prop) _ (fun ODD' : (prod num (prod num num)) -> num -> Prop => ∀ _2607 : prod num (prod num num), hand (hol_eq (ODD' _2607 (NUMERAL _0)) hfalse) (∀ n : num, hol_eq (ODD' _2607 (SUC n)) (hnot (ODD' _2607 n)))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))))))
  Nat_minus : num -> num -> num
  minus_def : hol_eq Nat_minus (@epsilon (num -> num -> num -> num) _ (fun minus' : num -> num -> num -> num => ∀ _2766 : num, hand (∀ m : num, hol_eq (minus' _2766 m (NUMERAL _0)) m) (∀ m : num, ∀ n : num, hol_eq (minus' _2766 m (SUC n)) (PRE (minus' _2766 m n)))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 _0))))))))
  FACT : num -> num
  FACT_def : hol_eq FACT (@epsilon ((prod num (prod num (prod num num))) -> num -> num) _ (fun FACT' : (prod num (prod num (prod num num))) -> num -> num => ∀ _2944 : prod num (prod num (prod num num)), hand (hol_eq (FACT' _2944 (NUMERAL _0)) (NUMERAL (BIT1 _0))) (∀ n : num, hol_eq (FACT' _2944 (SUC n)) (Nat_mul (SUC n) (FACT' _2944 n)))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0))))))))))))
  DIV : num -> num -> num
  DIV_def : hol_eq DIV (@epsilon ((prod num (prod num num)) -> num -> num -> num) _ (fun q : (prod num (prod num num)) -> num -> num -> num => ∀ _3086 : prod num (prod num num), hexists (fun r : num -> num -> num => ∀ m : num, ∀ n : num, @COND Prop _ (hol_eq n (NUMERAL _0)) (hand (hol_eq (q _3086 m n) (NUMERAL _0)) (hol_eq (r m n) m)) (hand (hol_eq m (Nat_add (Nat_mul (q _3086 m n) n) (r m n))) (Nat_lt (r m n) n)))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))))))
  MOD : num -> num -> num
  MOD_def : hol_eq MOD (@epsilon ((prod num (prod num num)) -> num -> num -> num) _ (fun r : (prod num (prod num num)) -> num -> num -> num => ∀ _3087 : prod num (prod num num), ∀ m : num, ∀ n : num, @COND Prop _ (hol_eq n (NUMERAL _0)) (hand (hol_eq (DIV m n) (NUMERAL _0)) (hol_eq (r _3087 m n) m)) (hand (hol_eq m (Nat_add (Nat_mul (DIV m n) n) (r _3087 m n))) (Nat_lt (r _3087 m n) n))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))))))
  minimal : (num -> Prop) -> num
  minimal_def : hol_eq minimal (fun _6536 : num -> Prop => @epsilon num _ (fun n : num => hand (_6536 n) (∀ m : num, (Nat_lt m n) -> hnot (_6536 m))))
  WF : ∀ {A : Type} [Nonempty A], (A -> A -> Prop) -> Prop
  WF_def : ∀ {A : Type} [Nonempty A], hol_eq (@WF A _) (fun _6923 : A -> A -> Prop => ∀ P : A -> Prop, (hexists (fun x : A => P x)) -> hexists (fun x : A => hand (P x) (∀ y : A, (_6923 y x) -> hnot (P y))))
  MEASURE : ∀ {A : Type} [Nonempty A], (A -> num) -> A -> A -> Prop
  MEASURE_def : ∀ {A : Type} [Nonempty A], hol_eq (@MEASURE A _) (fun _8094 : A -> num => fun x : A => fun y : A => Nat_lt (_8094 x) (_8094 y))
  NUMPAIR : num -> num -> num
  NUMPAIR_def : hol_eq NUMPAIR (fun _17487 : num => fun _17488 : num => Nat_mul (EXP (NUMERAL (BIT0 (BIT1 _0))) _17487) (Nat_add (Nat_mul (NUMERAL (BIT0 (BIT1 _0))) _17488) (NUMERAL (BIT1 _0))))
  NUMFST : num -> num
  NUMFST_def : hol_eq NUMFST (@epsilon ((prod num (prod num (prod num (prod num (prod num num))))) -> num -> num) _ (fun X : (prod num (prod num (prod num (prod num (prod num num))))) -> num -> num => ∀ _17503 : prod num (prod num (prod num (prod num (prod num num)))), hexists (fun Y : num -> num => ∀ x : num, ∀ y : num, hand (hol_eq (X _17503 (NUMPAIR x y)) x) (hol_eq (Y (NUMPAIR x y)) y))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0))))))))))))))
  NUMSND : num -> num
  NUMSND_def : hol_eq NUMSND (@epsilon ((prod num (prod num (prod num (prod num (prod num num))))) -> num -> num) _ (fun Y : (prod num (prod num (prod num (prod num (prod num num))))) -> num -> num => ∀ _17504 : prod num (prod num (prod num (prod num (prod num num)))), ∀ x : num, ∀ y : num, hand (hol_eq (NUMFST (NUMPAIR x y)) x) (hol_eq (Y _17504 (NUMPAIR x y)) y)) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0))))))))))))))
  NUMSUM : Prop -> num -> num
  NUMSUM_def : hol_eq NUMSUM (fun _17505 : Prop => fun _17506 : num => @COND num _ _17505 (SUC (Nat_mul (NUMERAL (BIT0 (BIT1 _0))) _17506)) (Nat_mul (NUMERAL (BIT0 (BIT1 _0))) _17506))
  NUMLEFT : num -> Prop
  NUMLEFT_def : hol_eq NUMLEFT (@epsilon ((prod num (prod num (prod num (prod num (prod num (prod num num)))))) -> num -> Prop) _ (fun X : (prod num (prod num (prod num (prod num (prod num (prod num num)))))) -> num -> Prop => ∀ _17535 : prod num (prod num (prod num (prod num (prod num (prod num num))))), hexists (fun Y : num -> num => ∀ x : Prop, ∀ y : num, hand (hol_eq (X _17535 (NUMSUM x y)) x) (hol_eq (Y (NUMSUM x y)) y))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num num))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))))))))))
  NUMRIGHT : num -> num
  NUMRIGHT_def : hol_eq NUMRIGHT (@epsilon ((prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))) -> num -> num) _ (fun Y : (prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))) -> num -> num => ∀ _17536 : prod num (prod num (prod num (prod num (prod num (prod num (prod num num)))))), ∀ x : Prop, ∀ y : num, hand (hol_eq (NUMLEFT (NUMSUM x y)) x) (hol_eq (Y _17536 (NUMSUM x y)) y)) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num (prod num num)))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num num))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0))))))))))))))))
  INJN : ∀ {A : Type} [Nonempty A], num -> num -> A -> Prop
  INJN_def : ∀ {A : Type} [Nonempty A], hol_eq (@INJN A _) (fun _17537 : num => fun n : num => fun a : A => hol_eq n _17537)
  INJA : ∀ {A : Type} [Nonempty A], A -> num -> A -> Prop
  INJA_def : ∀ {A : Type} [Nonempty A], hol_eq (@INJA A _) (fun _17542 : A => fun n : num => fun b : A => hol_eq b _17542)
  INJF : ∀ {A : Type} [Nonempty A], (num -> num -> A -> Prop) -> num -> A -> Prop
  INJF_def : ∀ {A : Type} [Nonempty A], hol_eq (@INJF A _) (fun _17549 : num -> num -> A -> Prop => fun n : num => _17549 (NUMFST n) (NUMSND n))
  INJP : ∀ {A : Type} [Nonempty A], (num -> A -> Prop) -> (num -> A -> Prop) -> num -> A -> Prop
  INJP_def : ∀ {A : Type} [Nonempty A], hol_eq (@INJP A _) (fun _17554 : num -> A -> Prop => fun _17555 : num -> A -> Prop => fun n : num => fun a : A => @COND Prop _ (NUMLEFT n) (_17554 (NUMRIGHT n) a) (_17555 (NUMRIGHT n) a))
  ZCONSTR : ∀ {A : Type} [Nonempty A], num -> A -> (num -> num -> A -> Prop) -> num -> A -> Prop
  ZCONSTR_def : ∀ {A : Type} [Nonempty A], hol_eq (@ZCONSTR A _) (fun _17566 : num => fun _17567 : A => fun _17568 : num -> num -> A -> Prop => @INJP A _ (@INJN A _ (SUC _17566)) (@INJP A _ (@INJA A _ _17567) (@INJF A _ _17568)))
  ZBOT : ∀ {A : Type} [Nonempty A], num -> A -> Prop
  ZBOT_def : ∀ {A : Type} [Nonempty A], hol_eq (@ZBOT A _) (@INJP A _ (@INJN A _ (NUMERAL _0)) (@epsilon (num -> A -> Prop) _ (fun z : num -> A -> Prop => htrue)))
  ZRECSPACE : ∀ {A : Type} [Nonempty A], (num -> A -> Prop) -> Prop
  ZRECSPACE_def : ∀ {A : Type} [Nonempty A], hol_eq (@ZRECSPACE A _) (fun a : num -> A -> Prop => ∀ ZRECSPACE' : (num -> A -> Prop) -> Prop, (∀ a' : num -> A -> Prop, (hor (hol_eq a' (@ZBOT A _)) (hexists (fun c : num => hexists (fun i : A => hexists (fun r : num -> num -> A -> Prop => hand (hol_eq a' (@ZCONSTR A _ c i r)) (∀ n : num, ZRECSPACE' (r n))))))) -> ZRECSPACE' a') -> ZRECSPACE' a)
  _mk_rec : ∀ {A : Type} [Nonempty A], (num -> A -> Prop) -> recspace A
  _dest_rec : ∀ {A : Type} [Nonempty A], (recspace A) -> num -> A -> Prop
  BOTTOM : ∀ {A : Type} [Nonempty A], recspace A
  BOTTOM_def : ∀ {A : Type} [Nonempty A], hol_eq (@BOTTOM A _) (@_mk_rec A _ (@ZBOT A _))
  CONSTR : ∀ {A : Type} [Nonempty A], num -> A -> (num -> recspace A) -> recspace A
  CONSTR_def : ∀ {A : Type} [Nonempty A], hol_eq (@CONSTR A _) (fun _17591 : num => fun _17592 : A => fun _17593 : num -> recspace A => @_mk_rec A _ (@ZCONSTR A _ _17591 _17592 (fun n : num => @_dest_rec A _ (_17593 n))))
  FCONS : ∀ {A : Type} [Nonempty A], A -> (num -> A) -> num -> A
  FCONS_def : ∀ {A : Type} [Nonempty A], hol_eq (@FCONS A _) (@epsilon ((prod num (prod num (prod num (prod num num)))) -> A -> (num -> A) -> num -> A) _ (fun FCONS' : (prod num (prod num (prod num (prod num num)))) -> A -> (num -> A) -> num -> A => ∀ _17623 : prod num (prod num (prod num (prod num num))), hand (∀ a : A, ∀ f : num -> A, hol_eq (FCONS' _17623 a f (NUMERAL _0)) a) (∀ a : A, ∀ f : num -> A, ∀ n : num, hol_eq (FCONS' _17623 a f (SUC n)) (f n))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))))))))
  FNIL : ∀ {A : Type} [Nonempty A], num -> A
  FNIL_def : ∀ {A : Type} [Nonempty A], hol_eq (@FNIL A _) (fun _17624 : num => @epsilon A _ (fun x : A => htrue))
  _mk_sum : ∀ {A B : Type} [Nonempty A] [Nonempty B], (recspace (prod A B)) -> SUM A B
  _dest_sum : ∀ {A B : Type} [Nonempty A] [Nonempty B], (SUM A B) -> recspace (prod A B)
  INL : ∀ {A B : Type} [Nonempty A] [Nonempty B], A -> SUM A B
  INL_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@INL A B _ _) (fun a : A => @_mk_sum A B _ _ ((fun a' : A => @CONSTR (prod A B) _ (NUMERAL _0) (@Prod_mk A B _ _ a' (@epsilon B _ (fun v : B => htrue))) (fun n : num => @BOTTOM (prod A B) _)) a))
  INR : ∀ {A B : Type} [Nonempty A] [Nonempty B], B -> SUM A B
  INR_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@INR A B _ _) (fun a : B => @_mk_sum A B _ _ ((fun a' : B => @CONSTR (prod A B) _ (SUC (NUMERAL _0)) (@Prod_mk A B _ _ (@epsilon A _ (fun v : A => htrue)) a') (fun n : num => @BOTTOM (prod A B) _)) a))
  OUTL : ∀ {A B : Type} [Nonempty A] [Nonempty B], (SUM A B) -> A
  OUTL_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@OUTL A B _ _) (@epsilon ((prod num (prod num (prod num num))) -> (SUM A B) -> A) _ (fun OUTL' : (prod num (prod num (prod num num))) -> (SUM A B) -> A => ∀ _17649 : prod num (prod num (prod num num)), ∀ x : A, hol_eq (OUTL' _17649 (@INL A B _ _ x)) x) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0))))))))))))
  OUTR : ∀ {A B : Type} [Nonempty A] [Nonempty B], (SUM A B) -> B
  OUTR_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@OUTR A B _ _) (@epsilon ((prod num (prod num (prod num num))) -> (SUM A B) -> B) _ (fun OUTR' : (prod num (prod num (prod num num))) -> (SUM A B) -> B => ∀ _17651 : prod num (prod num (prod num num)), ∀ y : B, hol_eq (OUTR' _17651 (@INR A B _ _ y)) y) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0))))))))))))
  _mk_option : ∀ {A : Type} [Nonempty A], (recspace A) -> option A
  _dest_option : ∀ {A : Type} [Nonempty A], (option A) -> recspace A
  NONE : ∀ {A : Type} [Nonempty A], option A
  NONE_def : ∀ {A : Type} [Nonempty A], hol_eq (@NONE A _) (@_mk_option A _ (@CONSTR A _ (NUMERAL _0) (@epsilon A _ (fun v : A => htrue)) (fun n : num => @BOTTOM A _)))
  SOME : ∀ {A : Type} [Nonempty A], A -> option A
  SOME_def : ∀ {A : Type} [Nonempty A], hol_eq (@SOME A _) (fun a : A => @_mk_option A _ ((fun a' : A => @CONSTR A _ (SUC (NUMERAL _0)) a' (fun n : num => @BOTTOM A _)) a))
  _mk_list : ∀ {A : Type} [Nonempty A], (recspace A) -> list A
  _dest_list : ∀ {A : Type} [Nonempty A], (list A) -> recspace A
  NIL : ∀ {A : Type} [Nonempty A], list A
  NIL_def : ∀ {A : Type} [Nonempty A], hol_eq (@NIL A _) (@_mk_list A _ (@CONSTR A _ (NUMERAL _0) (@epsilon A _ (fun v : A => htrue)) (fun n : num => @BOTTOM A _)))
  CONS : ∀ {A : Type} [Nonempty A], A -> (list A) -> list A
  CONS_def : ∀ {A : Type} [Nonempty A], hol_eq (@CONS A _) (fun a0 : A => fun a1 : list A => @_mk_list A _ ((fun a0' : A => fun a1' : recspace A => @CONSTR A _ (SUC (NUMERAL _0)) a0' (@FCONS (recspace A) _ a1' (fun n : num => @BOTTOM A _))) a0 (@_dest_list A _ a1)))
  ISO : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B) -> (B -> A) -> Prop
  ISO_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@ISO A B _ _) (fun _17732 : A -> B => fun _17733 : B -> A => hand (∀ x : B, hol_eq (_17732 (_17733 x)) x) (∀ y : A, hol_eq (_17733 (_17732 y)) y))
  HD : ∀ {A : Type} [Nonempty A], (list A) -> A
  HD_def : ∀ {A : Type} [Nonempty A], hol_eq (@HD A _) (@epsilon ((prod num num) -> (list A) -> A) _ (fun HD' : (prod num num) -> (list A) -> A => ∀ _18090 : prod num num, ∀ t : list A, ∀ h : A, hol_eq (HD' _18090 (@CONS A _ h t)) h) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0))))))))))
  TL : ∀ {A : Type} [Nonempty A], (list A) -> list A
  TL_def : ∀ {A : Type} [Nonempty A], hol_eq (@TL A _) (@epsilon ((prod num num) -> (list A) -> list A) _ (fun TL' : (prod num num) -> (list A) -> list A => ∀ _18094 : prod num num, ∀ h : A, ∀ t : list A, hol_eq (TL' _18094 (@CONS A _ h t)) t) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0))))))))))
  APPEND : ∀ {A : Type} [Nonempty A], (list A) -> (list A) -> list A
  APPEND_def : ∀ {A : Type} [Nonempty A], hol_eq (@APPEND A _) (@epsilon ((prod num (prod num (prod num (prod num (prod num num))))) -> (list A) -> (list A) -> list A) _ (fun APPEND' : (prod num (prod num (prod num (prod num (prod num num))))) -> (list A) -> (list A) -> list A => ∀ _18098 : prod num (prod num (prod num (prod num (prod num num)))), hand (∀ l : list A, hol_eq (APPEND' _18098 (@NIL A _) l) l) (∀ h : A, ∀ t : list A, ∀ l : list A, hol_eq (APPEND' _18098 (@CONS A _ h t) l) (@CONS A _ h (APPEND' _18098 t l)))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0))))))))))))))
  REVERSE : ∀ {A : Type} [Nonempty A], (list A) -> list A
  REVERSE_def : ∀ {A : Type} [Nonempty A], hol_eq (@REVERSE A _) (@epsilon ((prod num (prod num (prod num (prod num (prod num (prod num num)))))) -> (list A) -> list A) _ (fun REVERSE' : (prod num (prod num (prod num (prod num (prod num (prod num num)))))) -> (list A) -> list A => ∀ _18102 : prod num (prod num (prod num (prod num (prod num (prod num num))))), hand (hol_eq (REVERSE' _18102 (@NIL A _)) (@NIL A _)) (∀ l : list A, ∀ x : A, hol_eq (REVERSE' _18102 (@CONS A _ x l)) (@APPEND A _ (REVERSE' _18102 l) (@CONS A _ x (@NIL A _))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num num))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))))))))))
  LENGTH : ∀ {A : Type} [Nonempty A], (list A) -> num
  LENGTH_def : ∀ {A : Type} [Nonempty A], hol_eq (@LENGTH A _) (@epsilon ((prod num (prod num (prod num (prod num (prod num num))))) -> (list A) -> num) _ (fun LENGTH' : (prod num (prod num (prod num (prod num (prod num num))))) -> (list A) -> num => ∀ _18106 : prod num (prod num (prod num (prod num (prod num num)))), hand (hol_eq (LENGTH' _18106 (@NIL A _)) (NUMERAL _0)) (∀ h : A, ∀ t : list A, hol_eq (LENGTH' _18106 (@CONS A _ h t)) (SUC (LENGTH' _18106 t)))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0))))))))))))))
  MAP : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B) -> (list A) -> list B
  MAP_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@MAP A B _ _) (@epsilon ((prod num (prod num num)) -> (A -> B) -> (list A) -> list B) _ (fun MAP' : (prod num (prod num num)) -> (A -> B) -> (list A) -> list B => ∀ _18113 : prod num (prod num num), hand (∀ f : A -> B, hol_eq (MAP' _18113 f (@NIL A _)) (@NIL B _)) (∀ f : A -> B, ∀ h : A, ∀ t : list A, hol_eq (MAP' _18113 f (@CONS A _ h t)) (@CONS B _ (f h) (MAP' _18113 f t)))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))))))
  LAST : ∀ {A : Type} [Nonempty A], (list A) -> A
  LAST_def : ∀ {A : Type} [Nonempty A], hol_eq (@LAST A _) (@epsilon ((prod num (prod num (prod num num))) -> (list A) -> A) _ (fun LAST' : (prod num (prod num (prod num num))) -> (list A) -> A => ∀ _18117 : prod num (prod num (prod num num)), ∀ h : A, ∀ t : list A, hol_eq (LAST' _18117 (@CONS A _ h t)) (@COND A _ (hol_eq t (@NIL A _)) h (LAST' _18117 t))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0))))))))))))
  BUTLAST : ∀ {A : Type} [Nonempty A], (list A) -> list A
  BUTLAST_def : ∀ {A : Type} [Nonempty A], hol_eq (@BUTLAST A _) (@epsilon ((prod num (prod num (prod num (prod num (prod num (prod num num)))))) -> (list A) -> list A) _ (fun BUTLAST' : (prod num (prod num (prod num (prod num (prod num (prod num num)))))) -> (list A) -> list A => ∀ _18121 : prod num (prod num (prod num (prod num (prod num (prod num num))))), hand (hol_eq (BUTLAST' _18121 (@NIL A _)) (@NIL A _)) (∀ h : A, ∀ t : list A, hol_eq (BUTLAST' _18121 (@CONS A _ h t)) (@COND (list A) _ (hol_eq t (@NIL A _)) (@NIL A _) (@CONS A _ h (BUTLAST' _18121 t))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num num))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))))))))))
  REPLICATE : ∀ {A : Type} [Nonempty A], num -> A -> list A
  REPLICATE_def : ∀ {A : Type} [Nonempty A], hol_eq (@REPLICATE A _) (@epsilon ((prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num num)))))))) -> num -> A -> list A) _ (fun REPLICATE' : (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num num)))))))) -> num -> A -> list A => ∀ _18125 : prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))), hand (∀ x : A, hol_eq (REPLICATE' _18125 (NUMERAL _0) x) (@NIL A _)) (∀ n : num, ∀ x : A, hol_eq (REPLICATE' _18125 (SUC n) x) (@CONS A _ x (REPLICATE' _18125 n x)))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num (prod num num)))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num num))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))))))))))))
  NULL : ∀ {A : Type} [Nonempty A], (list A) -> Prop
  NULL_def : ∀ {A : Type} [Nonempty A], hol_eq (@NULL A _) (@epsilon ((prod num (prod num (prod num num))) -> (list A) -> Prop) _ (fun NULL' : (prod num (prod num (prod num num))) -> (list A) -> Prop => ∀ _18129 : prod num (prod num (prod num num)), hand (hol_eq (NULL' _18129 (@NIL A _)) htrue) (∀ h : A, ∀ t : list A, hol_eq (NULL' _18129 (@CONS A _ h t)) hfalse)) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0))))))))))))
  ALL : ∀ {A : Type} [Nonempty A], (A -> Prop) -> (list A) -> Prop
  ALL_def : ∀ {A : Type} [Nonempty A], hol_eq (@ALL A _) (@epsilon ((prod num (prod num num)) -> (A -> Prop) -> (list A) -> Prop) _ (fun ALL' : (prod num (prod num num)) -> (A -> Prop) -> (list A) -> Prop => ∀ _18136 : prod num (prod num num), hand (∀ P : A -> Prop, hol_eq (ALL' _18136 P (@NIL A _)) htrue) (∀ h : A, ∀ P : A -> Prop, ∀ t : list A, hol_eq (ALL' _18136 P (@CONS A _ h t)) (hand (P h) (ALL' _18136 P t)))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))))))
  EX : ∀ {A : Type} [Nonempty A], (A -> Prop) -> (list A) -> Prop
  EX_def : ∀ {A : Type} [Nonempty A], hol_eq (@EX A _) (@epsilon ((prod num num) -> (A -> Prop) -> (list A) -> Prop) _ (fun EX' : (prod num num) -> (A -> Prop) -> (list A) -> Prop => ∀ _18143 : prod num num, hand (∀ P : A -> Prop, hol_eq (EX' _18143 P (@NIL A _)) hfalse) (∀ h : A, ∀ P : A -> Prop, ∀ t : list A, hol_eq (EX' _18143 P (@CONS A _ h t)) (hor (P h) (EX' _18143 P t)))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 _0))))))))))
  ITLIST : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B -> B) -> (list A) -> B -> B
  ITLIST_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@ITLIST A B _ _) (@epsilon ((prod num (prod num (prod num (prod num (prod num num))))) -> (A -> B -> B) -> (list A) -> B -> B) _ (fun ITLIST' : (prod num (prod num (prod num (prod num (prod num num))))) -> (A -> B -> B) -> (list A) -> B -> B => ∀ _18151 : prod num (prod num (prod num (prod num (prod num num)))), hand (∀ f : A -> B -> B, ∀ b : B, hol_eq (ITLIST' _18151 f (@NIL A _) b) b) (∀ h : A, ∀ f : A -> B -> B, ∀ t : list A, ∀ b : B, hol_eq (ITLIST' _18151 f (@CONS A _ h t) b) (f h (ITLIST' _18151 f t b)))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0))))))))))))))
  MEM : ∀ {A : Type} [Nonempty A], A -> (list A) -> Prop
  MEM_def : ∀ {A : Type} [Nonempty A], hol_eq (@MEM A _) (@epsilon ((prod num (prod num num)) -> A -> (list A) -> Prop) _ (fun MEM' : (prod num (prod num num)) -> A -> (list A) -> Prop => ∀ _18158 : prod num (prod num num), hand (∀ x : A, hol_eq (MEM' _18158 x (@NIL A _)) hfalse) (∀ h : A, ∀ x : A, ∀ t : list A, hol_eq (MEM' _18158 x (@CONS A _ h t)) (hor (hol_eq x h) (MEM' _18158 x t)))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))))))
  ALL2 : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B -> Prop) -> (list A) -> (list B) -> Prop
  ALL2_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@ALL2 A B _ _) (@epsilon ((prod num (prod num (prod num num))) -> (A -> B -> Prop) -> (list A) -> (list B) -> Prop) _ (fun ALL2' : (prod num (prod num (prod num num))) -> (A -> B -> Prop) -> (list A) -> (list B) -> Prop => ∀ _18166 : prod num (prod num (prod num num)), hand (∀ P : A -> B -> Prop, ∀ l2 : list B, hol_eq (ALL2' _18166 P (@NIL A _) l2) (hol_eq l2 (@NIL B _))) (∀ h1' : A, ∀ P : A -> B -> Prop, ∀ t1 : list A, ∀ l2 : list B, hol_eq (ALL2' _18166 P (@CONS A _ h1' t1) l2) (@COND Prop _ (hol_eq l2 (@NIL B _)) hfalse (hand (P h1' (@HD B _ l2)) (ALL2' _18166 P t1 (@TL B _ l2)))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 _0)))))))))))
  MAP2 : ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C], (A -> B -> C) -> (list A) -> (list B) -> list C
  MAP2_def : ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C], hol_eq (@MAP2 A B C _ _ _) (@epsilon ((prod num (prod num (prod num num))) -> (A -> B -> C) -> (list A) -> (list B) -> list C) _ (fun MAP2' : (prod num (prod num (prod num num))) -> (A -> B -> C) -> (list A) -> (list B) -> list C => ∀ _18174 : prod num (prod num (prod num num)), hand (∀ f : A -> B -> C, ∀ l : list B, hol_eq (MAP2' _18174 f (@NIL A _) l) (@NIL C _)) (∀ h1' : A, ∀ f : A -> B -> C, ∀ t1 : list A, ∀ l : list B, hol_eq (MAP2' _18174 f (@CONS A _ h1' t1) l) (@CONS C _ (f h1' (@HD B _ l)) (MAP2' _18174 f t1 (@TL B _ l))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 _0)))))))))))
  EL : ∀ {A : Type} [Nonempty A], num -> (list A) -> A
  EL_def : ∀ {A : Type} [Nonempty A], hol_eq (@EL A _) (@epsilon ((prod num num) -> num -> (list A) -> A) _ (fun EL' : (prod num num) -> num -> (list A) -> A => ∀ _18178 : prod num num, hand (∀ l : list A, hol_eq (EL' _18178 (NUMERAL _0) l) (@HD A _ l)) (∀ n : num, ∀ l : list A, hol_eq (EL' _18178 (SUC n) l) (EL' _18178 n (@TL A _ l)))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0))))))))))
  FILTER : ∀ {A : Type} [Nonempty A], (A -> Prop) -> (list A) -> list A
  FILTER_def : ∀ {A : Type} [Nonempty A], hol_eq (@FILTER A _) (@epsilon ((prod num (prod num (prod num (prod num (prod num num))))) -> (A -> Prop) -> (list A) -> list A) _ (fun FILTER' : (prod num (prod num (prod num (prod num (prod num num))))) -> (A -> Prop) -> (list A) -> list A => ∀ _18185 : prod num (prod num (prod num (prod num (prod num num)))), hand (∀ P : A -> Prop, hol_eq (FILTER' _18185 P (@NIL A _)) (@NIL A _)) (∀ h : A, ∀ P : A -> Prop, ∀ t : list A, hol_eq (FILTER' _18185 P (@CONS A _ h t)) (@COND (list A) _ (P h) (@CONS A _ h (FILTER' _18185 P t)) (FILTER' _18185 P t)))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0))))))))))))))
  ASSOC : ∀ {A B : Type} [Nonempty A] [Nonempty B], A -> (list (prod A B)) -> B
  ASSOC_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@ASSOC A B _ _) (@epsilon ((prod num (prod num (prod num (prod num num)))) -> A -> (list (prod A B)) -> B) _ (fun ASSOC' : (prod num (prod num (prod num (prod num num)))) -> A -> (list (prod A B)) -> B => ∀ _18192 : prod num (prod num (prod num (prod num num))), ∀ h : prod A B, ∀ a : A, ∀ t : list (prod A B), hol_eq (ASSOC' _18192 a (@CONS (prod A B) _ h t)) (@COND B _ (hol_eq (@FST A B _ _ h) a) (@SND A B _ _ h) (ASSOC' _18192 a t))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))))))))
  ITLIST2 : ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C], (A -> B -> C -> C) -> (list A) -> (list B) -> C -> C
  ITLIST2_def : ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C], hol_eq (@ITLIST2 A B C _ _ _) (@epsilon ((prod num (prod num (prod num (prod num (prod num (prod num num)))))) -> (A -> B -> C -> C) -> (list A) -> (list B) -> C -> C) _ (fun ITLIST2' : (prod num (prod num (prod num (prod num (prod num (prod num num)))))) -> (A -> B -> C -> C) -> (list A) -> (list B) -> C -> C => ∀ _18201 : prod num (prod num (prod num (prod num (prod num (prod num num))))), hand (∀ f : A -> B -> C -> C, ∀ l2 : list B, ∀ b : C, hol_eq (ITLIST2' _18201 f (@NIL A _) l2 b) b) (∀ h1' : A, ∀ f : A -> B -> C -> C, ∀ t1 : list A, ∀ l2 : list B, ∀ b : C, hol_eq (ITLIST2' _18201 f (@CONS A _ h1' t1) l2 b) (f h1' (@HD B _ l2) (ITLIST2' _18201 f t1 (@TL B _ l2) b)))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num num))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 _0))))))))))))))
  ZIP : ∀ {A B : Type} [Nonempty A] [Nonempty B], (list A) -> (list B) -> list (prod A B)
  ZIP_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@ZIP A B _ _) (@epsilon ((prod num (prod num num)) -> (list A) -> (list B) -> list (prod A B)) _ (fun ZIP' : (prod num (prod num num)) -> (list A) -> (list B) -> list (prod A B) => ∀ _18205 : prod num (prod num num), hand (∀ l2 : list B, hol_eq (ZIP' _18205 (@NIL A _) l2) (@NIL (prod A B) _)) (∀ h1' : A, ∀ t1 : list A, ∀ l2 : list B, hol_eq (ZIP' _18205 (@CONS A _ h1' t1) l2) (@CONS (prod A B) _ (@Prod_mk A B _ _ h1' (@HD B _ l2)) (ZIP' _18205 t1 (@TL B _ l2))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))))))
  ALLPAIRS : ∀ {A B : Type} [Nonempty A] [Nonempty B], (A -> B -> Prop) -> (list A) -> (list B) -> Prop
  ALLPAIRS_def : ∀ {A B : Type} [Nonempty A] [Nonempty B], hol_eq (@ALLPAIRS A B _ _) (@epsilon ((prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))) -> (A -> B -> Prop) -> (list A) -> (list B) -> Prop) _ (fun ALLPAIRS' : (prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))) -> (A -> B -> Prop) -> (list A) -> (list B) -> Prop => ∀ _18213 : prod num (prod num (prod num (prod num (prod num (prod num (prod num num)))))), hand (∀ f : A -> B -> Prop, ∀ l : list B, hol_eq (ALLPAIRS' _18213 f (@NIL A _) l) htrue) (∀ h : A, ∀ f : A -> B -> Prop, ∀ t : list A, ∀ l : list B, hol_eq (ALLPAIRS' _18213 f (@CONS A _ h t) l) (hand (@ALL B _ (f h) l) (ALLPAIRS' _18213 f t l)))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num (prod num num)))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num num))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0))))))))))))))))
  PAIRWISE : ∀ {A : Type} [Nonempty A], (A -> A -> Prop) -> (list A) -> Prop
  PAIRWISE_def : ∀ {A : Type} [Nonempty A], hol_eq (@PAIRWISE A _) (@epsilon ((prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))) -> (A -> A -> Prop) -> (list A) -> Prop) _ (fun PAIRWISE' : (prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))) -> (A -> A -> Prop) -> (list A) -> Prop => ∀ _18220 : prod num (prod num (prod num (prod num (prod num (prod num (prod num num)))))), hand (∀ r : A -> A -> Prop, hol_eq (PAIRWISE' _18220 r (@NIL A _)) htrue) (∀ h : A, ∀ r : A -> A -> Prop, ∀ t : list A, hol_eq (PAIRWISE' _18220 r (@CONS A _ h t)) (hand (@ALL A _ (r h) t) (PAIRWISE' _18220 r t)))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num (prod num num)))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num num))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 _0)))))))) (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 _0))))))))))))))))
  list_of_seq : ∀ {A : Type} [Nonempty A], (num -> A) -> num -> list A
  list_of_seq_def : ∀ {A : Type} [Nonempty A], hol_eq (@list_of_seq A _) (@epsilon ((prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num num)))))))))) -> (num -> A) -> num -> list A) _ (fun list_of_seq' : (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num num)))))))))) -> (num -> A) -> num -> list A => ∀ _18227 : prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))))), hand (∀ s : num -> A, hol_eq (list_of_seq' _18227 s (NUMERAL _0)) (@NIL A _)) (∀ s : num -> A, ∀ n : num, hol_eq (list_of_seq' _18227 s (SUC n)) (@APPEND A _ (list_of_seq' _18227 s n) (@CONS A _ (s n) (@NIL A _))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num (prod num (prod num (prod num num)))))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num (prod num num)))))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num num))))) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT1 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 _0)))))))) (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 _0)))))))))))))))))))
  _mk_char : (recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))))) -> char
  _dest_char : char -> recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))))
  _22943 : Prop -> Prop -> Prop -> Prop -> Prop -> Prop -> Prop -> Prop -> char
  _22943_def : hol_eq _22943 (fun a0 : Prop => fun a1 : Prop => fun a2 : Prop => fun a3 : Prop => fun a4 : Prop => fun a5 : Prop => fun a6 : Prop => fun a7 : Prop => _mk_char ((fun a0' : Prop => fun a1' : Prop => fun a2' : Prop => fun a3' : Prop => fun a4' : Prop => fun a5' : Prop => fun a6' : Prop => fun a7' : Prop => @CONSTR (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) _ (NUMERAL _0) (@Prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))) _ _ a0' (@Prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))) _ _ a1' (@Prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))) _ _ a2' (@Prod_mk Prop (prod Prop (prod Prop (prod Prop Prop))) _ _ a3' (@Prod_mk Prop (prod Prop (prod Prop Prop)) _ _ a4' (@Prod_mk Prop (prod Prop Prop) _ _ a5' (@Prod_mk Prop Prop _ _ a6' a7'))))))) (fun n : num => @BOTTOM (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) _)) a0 a1 a2 a3 a4 a5 a6 a7))
  ASCII : Prop -> Prop -> Prop -> Prop -> Prop -> Prop -> Prop -> Prop -> char
  ASCII_def : hol_eq ASCII _22943
  dist : (prod num num) -> num
  dist_def : hol_eq dist (fun _23033 : prod num num => Nat_add (Nat_minus (@FST num num _ _ _23033) (@SND num num _ _ _23033)) (Nat_minus (@SND num num _ _ _23033) (@FST num num _ _ _23033)))
  is_nadd : (num -> num) -> Prop
  is_nadd_def : hol_eq is_nadd (fun _23343 : num -> num => hexists (fun B : num => ∀ m : num, ∀ n : num, Nat_le (dist (@Prod_mk num num _ _ (Nat_mul m (_23343 n)) (Nat_mul n (_23343 m)))) (Nat_mul B (Nat_add m n))))
  mk_nadd : (num -> num) -> nadd
  dest_nadd : nadd -> num -> num
  nadd_eq : nadd -> nadd -> Prop
  nadd_eq_def : hol_eq nadd_eq (fun _23362 : nadd => fun _23363 : nadd => hexists (fun B : num => ∀ n : num, Nat_le (dist (@Prod_mk num num _ _ (dest_nadd _23362 n) (dest_nadd _23363 n))) B))
  nadd_of_num : num -> nadd
  nadd_of_num_def : hol_eq nadd_of_num (fun _23374 : num => mk_nadd (fun n : num => Nat_mul _23374 n))
  nadd_le : nadd -> nadd -> Prop
  nadd_le_def : hol_eq nadd_le (fun _23381 : nadd => fun _23382 : nadd => hexists (fun B : num => ∀ n : num, Nat_le (dest_nadd _23381 n) (Nat_add (dest_nadd _23382 n) B)))
  nadd_add : nadd -> nadd -> nadd
  nadd_add_def : hol_eq nadd_add (fun _23397 : nadd => fun _23398 : nadd => mk_nadd (fun n : num => Nat_add (dest_nadd _23397 n) (dest_nadd _23398 n)))
  nadd_mul : nadd -> nadd -> nadd
  nadd_mul_def : hol_eq nadd_mul (fun _23411 : nadd => fun _23412 : nadd => mk_nadd (fun n : num => dest_nadd _23411 (dest_nadd _23412 n)))
  nadd_rinv : nadd -> num -> num
  nadd_rinv_def : hol_eq nadd_rinv (fun _23548 : nadd => fun n : num => DIV (Nat_mul n n) (dest_nadd _23548 n))
  nadd_inv : nadd -> nadd
  nadd_inv_def : hol_eq nadd_inv (fun _23562 : nadd => @COND nadd _ (nadd_eq _23562 (nadd_of_num (NUMERAL _0))) (nadd_of_num (NUMERAL _0)) (mk_nadd (nadd_rinv _23562)))
  mk_hreal : (nadd -> Prop) -> hreal
  dest_hreal : hreal -> nadd -> Prop
  hreal_of_num : num -> hreal
  hreal_of_num_def : hol_eq hreal_of_num (fun m : num => mk_hreal (fun u : nadd => nadd_eq (nadd_of_num m) u))
  hreal_add : hreal -> hreal -> hreal
  hreal_add_def : hol_eq hreal_add (fun x : hreal => fun y : hreal => mk_hreal (fun u : nadd => hexists (fun x' : nadd => hexists (fun y' : nadd => hand (nadd_eq (nadd_add x' y') u) (hand (dest_hreal x x') (dest_hreal y y'))))))
  hreal_mul : hreal -> hreal -> hreal
  hreal_mul_def : hol_eq hreal_mul (fun x : hreal => fun y : hreal => mk_hreal (fun u : nadd => hexists (fun x' : nadd => hexists (fun y' : nadd => hand (nadd_eq (nadd_mul x' y') u) (hand (dest_hreal x x') (dest_hreal y y'))))))
  hreal_le : hreal -> hreal -> Prop
  hreal_le_def : hol_eq hreal_le (fun x : hreal => fun y : hreal => @epsilon Prop _ (fun u : Prop => hexists (fun x' : nadd => hexists (fun y' : nadd => hand (hol_eq (nadd_le x' y') u) (hand (dest_hreal x x') (dest_hreal y y'))))))
  hreal_inv : hreal -> hreal
  hreal_inv_def : hol_eq hreal_inv (fun x : hreal => mk_hreal (fun u : nadd => hexists (fun x' : nadd => hand (nadd_eq (nadd_inv x') u) (dest_hreal x x'))))
  treal_of_num : num -> prod hreal hreal
  treal_of_num_def : hol_eq treal_of_num (fun _23807 : num => @Prod_mk hreal hreal _ _ (hreal_of_num _23807) (hreal_of_num (NUMERAL _0)))
  treal_neg : (prod hreal hreal) -> prod hreal hreal
  treal_neg_def : hol_eq treal_neg (fun _23812 : prod hreal hreal => @Prod_mk hreal hreal _ _ (@SND hreal hreal _ _ _23812) (@FST hreal hreal _ _ _23812))
  treal_add : (prod hreal hreal) -> (prod hreal hreal) -> prod hreal hreal
  treal_add_def : hol_eq treal_add (fun _23821 : prod hreal hreal => fun _23822 : prod hreal hreal => @Prod_mk hreal hreal _ _ (hreal_add (@FST hreal hreal _ _ _23821) (@FST hreal hreal _ _ _23822)) (hreal_add (@SND hreal hreal _ _ _23821) (@SND hreal hreal _ _ _23822)))
  treal_mul : (prod hreal hreal) -> (prod hreal hreal) -> prod hreal hreal
  treal_mul_def : hol_eq treal_mul (fun _23843 : prod hreal hreal => fun _23844 : prod hreal hreal => @Prod_mk hreal hreal _ _ (hreal_add (hreal_mul (@FST hreal hreal _ _ _23843) (@FST hreal hreal _ _ _23844)) (hreal_mul (@SND hreal hreal _ _ _23843) (@SND hreal hreal _ _ _23844))) (hreal_add (hreal_mul (@FST hreal hreal _ _ _23843) (@SND hreal hreal _ _ _23844)) (hreal_mul (@SND hreal hreal _ _ _23843) (@FST hreal hreal _ _ _23844))))
  treal_le : (prod hreal hreal) -> (prod hreal hreal) -> Prop
  treal_le_def : hol_eq treal_le (fun _23865 : prod hreal hreal => fun _23866 : prod hreal hreal => hreal_le (hreal_add (@FST hreal hreal _ _ _23865) (@SND hreal hreal _ _ _23866)) (hreal_add (@FST hreal hreal _ _ _23866) (@SND hreal hreal _ _ _23865)))
  treal_inv : (prod hreal hreal) -> prod hreal hreal
  treal_inv_def : hol_eq treal_inv (fun _23887 : prod hreal hreal => @COND (prod hreal hreal) _ (hol_eq (@FST hreal hreal _ _ _23887) (@SND hreal hreal _ _ _23887)) (@Prod_mk hreal hreal _ _ (hreal_of_num (NUMERAL _0)) (hreal_of_num (NUMERAL _0))) (@COND (prod hreal hreal) _ (hreal_le (@SND hreal hreal _ _ _23887) (@FST hreal hreal _ _ _23887)) (@Prod_mk hreal hreal _ _ (hreal_inv (@epsilon hreal _ (fun d : hreal => hol_eq (@FST hreal hreal _ _ _23887) (hreal_add (@SND hreal hreal _ _ _23887) d)))) (hreal_of_num (NUMERAL _0))) (@Prod_mk hreal hreal _ _ (hreal_of_num (NUMERAL _0)) (hreal_inv (@epsilon hreal _ (fun d : hreal => hol_eq (@SND hreal hreal _ _ _23887) (hreal_add (@FST hreal hreal _ _ _23887) d)))))))
  treal_eq : (prod hreal hreal) -> (prod hreal hreal) -> Prop
  treal_eq_def : hol_eq treal_eq (fun _23896 : prod hreal hreal => fun _23897 : prod hreal hreal => hol_eq (hreal_add (@FST hreal hreal _ _ _23896) (@SND hreal hreal _ _ _23897)) (hreal_add (@FST hreal hreal _ _ _23897) (@SND hreal hreal _ _ _23896)))
  mk_real : ((prod hreal hreal) -> Prop) -> Real
  dest_real : Real -> (prod hreal hreal) -> Prop
  real_of_num : num -> Real
  real_of_num_def : hol_eq real_of_num (fun m : num => mk_real (fun u : prod hreal hreal => treal_eq (treal_of_num m) u))
  real_neg : Real -> Real
  real_neg_def : hol_eq real_neg (fun x1 : Real => mk_real (fun u : prod hreal hreal => hexists (fun x1' : prod hreal hreal => hand (treal_eq (treal_neg x1') u) (dest_real x1 x1'))))
  real_add : Real -> Real -> Real
  real_add_def : hol_eq real_add (fun x1 : Real => fun y1 : Real => mk_real (fun u : prod hreal hreal => hexists (fun x1' : prod hreal hreal => hexists (fun y1' : prod hreal hreal => hand (treal_eq (treal_add x1' y1') u) (hand (dest_real x1 x1') (dest_real y1 y1'))))))
  real_mul : Real -> Real -> Real
  real_mul_def : hol_eq real_mul (fun x1 : Real => fun y1 : Real => mk_real (fun u : prod hreal hreal => hexists (fun x1' : prod hreal hreal => hexists (fun y1' : prod hreal hreal => hand (treal_eq (treal_mul x1' y1') u) (hand (dest_real x1 x1') (dest_real y1 y1'))))))
  real_le : Real -> Real -> Prop
  real_le_def : hol_eq real_le (fun x1 : Real => fun y1 : Real => @epsilon Prop _ (fun u : Prop => hexists (fun x1' : prod hreal hreal => hexists (fun y1' : prod hreal hreal => hand (hol_eq (treal_le x1' y1') u) (hand (dest_real x1 x1') (dest_real y1 y1'))))))
  real_inv : Real -> Real
  real_inv_def : hol_eq real_inv (fun x : Real => mk_real (fun u : prod hreal hreal => hexists (fun x' : prod hreal hreal => hand (treal_eq (treal_inv x') u) (dest_real x x'))))
  real_sub : Real -> Real -> Real
  real_sub_def : hol_eq real_sub (fun _24112 : Real => fun _24113 : Real => real_add _24112 (real_neg _24113))
  real_lt : Real -> Real -> Prop
  real_lt_def : hol_eq real_lt (fun _24124 : Real => fun _24125 : Real => hnot (real_le _24125 _24124))
  real_ge : Real -> Real -> Prop
  real_ge_def : hol_eq real_ge (fun _24136 : Real => fun _24137 : Real => real_le _24137 _24136)
  real_gt : Real -> Real -> Prop
  real_gt_def : hol_eq real_gt (fun _24148 : Real => fun _24149 : Real => real_lt _24149 _24148)
  real_abs : Real -> Real
  real_abs_def : hol_eq real_abs (fun _24160 : Real => @COND Real _ (real_le (real_of_num (NUMERAL _0)) _24160) _24160 (real_neg _24160))
  real_pow : Real -> num -> Real
  real_pow_def : hol_eq real_pow (@epsilon ((prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))) -> Real -> num -> Real) _ (fun real_pow' : (prod num (prod num (prod num (prod num (prod num (prod num (prod num num))))))) -> Real -> num -> Real => ∀ _24171 : prod num (prod num (prod num (prod num (prod num (prod num (prod num num)))))), hand (∀ x : Real, hol_eq (real_pow' _24171 x (NUMERAL _0)) (real_of_num (NUMERAL (BIT1 _0)))) (∀ x : Real, ∀ n : num, hol_eq (real_pow' _24171 x (SUC n)) (real_mul x (real_pow' _24171 x n)))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num (prod num num)))))) _ _ (NUMERAL (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num (prod num num))))) _ _ (NUMERAL (BIT1 (BIT0 (BIT1 (BIT0 (BIT0 (BIT1 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num (prod num num)))) _ _ (NUMERAL (BIT1 (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num (prod num num))) _ _ (NUMERAL (BIT0 (BIT0 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 _0)))))))) (@Prod_mk num (prod num (prod num num)) _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 _0)))))))) (@Prod_mk num (prod num num) _ _ (NUMERAL (BIT0 (BIT0 (BIT0 (BIT0 (BIT1 (BIT1 (BIT1 _0)))))))) (@Prod_mk num num _ _ (NUMERAL (BIT1 (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 _0)))))))) (NUMERAL (BIT1 (BIT1 (BIT1 (BIT0 (BIT1 (BIT1 (BIT1 _0))))))))))))))))
  real_div : Real -> Real -> Real
  real_div_def : hol_eq real_div (fun _24172 : Real => fun _24173 : Real => real_mul _24172 (real_inv _24173))
  real_max : Real -> Real -> Real
  real_max_def : hol_eq real_max (fun _24184 : Real => fun _24185 : Real => @COND Real _ (real_le _24184 _24185) _24185 _24184)
  real_min : Real -> Real -> Real
  real_min_def : hol_eq real_min (fun _24196 : Real => fun _24197 : Real => @COND Real _ (real_le _24196 _24197) _24196 _24197)
  real_sgn : Real -> Real
  real_sgn_def : hol_eq real_sgn (fun _26684 : Real => @COND Real _ (real_lt (real_of_num (NUMERAL _0)) _26684) (real_of_num (NUMERAL (BIT1 _0))) (@COND Real _ (real_lt _26684 (real_of_num (NUMERAL _0))) (real_neg (real_of_num (NUMERAL (BIT1 _0)))) (real_of_num (NUMERAL _0))))
  SQRT : Real -> Real
  SQRT_def : hol_eq SQRT (fun _27235 : Real => @epsilon Real _ (fun y : Real => hand (hol_eq (real_sgn y) (real_sgn _27235)) (hol_eq (real_pow y (NUMERAL (BIT0 (BIT1 _0)))) (real_abs _27235))))
  axiom_0 : ∀ {A B : Type} [Nonempty A] [Nonempty B], ∀ t : A -> B, hol_eq (fun x : A => t x) t
  axiom_1 : ∀ {A : Type} [Nonempty A], ∀ P : A -> Prop, ∀ x : A, (P x) -> P (@epsilon A _ P)
  axiom_2 : ∀ (a : unit), hol_eq (one_ABS (one_REP a)) a
  axiom_3 : ∀ (r : Prop), hol_eq ((fun b : Prop => b) r) (hol_eq (one_REP (one_ABS r)) r)
  axiom_4 : ∀ {A B : Type} [Nonempty A] [Nonempty B] (a : prod A B), hol_eq (@ABS_prod A B _ _ (@REP_prod A B _ _ a)) a
  axiom_5 : ∀ {A B : Type} [Nonempty A] [Nonempty B] (r : A -> B -> Prop), hol_eq ((fun x : A -> B -> Prop => hexists (fun a : A => hexists (fun b : B => hol_eq x (@mk_pair A B _ _ a b)))) r) (hol_eq (@REP_prod A B _ _ (@ABS_prod A B _ _ r)) r)
  axiom_6 : hexists (fun f : ind -> ind => hand (@ONE_ONE ind ind _ _ f) (hnot (@ONTO ind ind _ _ f)))
  axiom_7 : ∀ (a : num), hol_eq (mk_num (dest_num a)) a
  axiom_8 : ∀ (r : ind), hol_eq (NUM_REP r) (hol_eq (dest_num (mk_num r)) r)
  axiom_9 : ∀ {A : Type} [Nonempty A] (a : recspace A), hol_eq (@_mk_rec A _ (@_dest_rec A _ a)) a
  axiom_10 : ∀ {A : Type} [Nonempty A] (r : num -> A -> Prop), hol_eq (@ZRECSPACE A _ r) (hol_eq (@_dest_rec A _ (@_mk_rec A _ r)) r)
  axiom_11 : ∀ {A B : Type} [Nonempty A] [Nonempty B] (a : SUM A B), hol_eq (@_mk_sum A B _ _ (@_dest_sum A B _ _ a)) a
  axiom_12 : ∀ {A B : Type} [Nonempty A] [Nonempty B] (r : recspace (prod A B)), hol_eq ((fun a : recspace (prod A B) => ∀ sum' : (recspace (prod A B)) -> Prop, (∀ a' : recspace (prod A B), (hor (hexists (fun a'' : A => hol_eq a' ((fun a''' : A => @CONSTR (prod A B) _ (NUMERAL _0) (@Prod_mk A B _ _ a''' (@epsilon B _ (fun v : B => htrue))) (fun n : num => @BOTTOM (prod A B) _)) a''))) (hexists (fun a'' : B => hol_eq a' ((fun a''' : B => @CONSTR (prod A B) _ (SUC (NUMERAL _0)) (@Prod_mk A B _ _ (@epsilon A _ (fun v : A => htrue)) a''') (fun n : num => @BOTTOM (prod A B) _)) a'')))) -> sum' a') -> sum' a) r) (hol_eq (@_dest_sum A B _ _ (@_mk_sum A B _ _ r)) r)
  axiom_13 : ∀ {A : Type} [Nonempty A] (a : option A), hol_eq (@_mk_option A _ (@_dest_option A _ a)) a
  axiom_14 : ∀ {A : Type} [Nonempty A] (r : recspace A), hol_eq ((fun a : recspace A => ∀ option' : (recspace A) -> Prop, (∀ a' : recspace A, (hor (hol_eq a' (@CONSTR A _ (NUMERAL _0) (@epsilon A _ (fun v : A => htrue)) (fun n : num => @BOTTOM A _))) (hexists (fun a'' : A => hol_eq a' ((fun a''' : A => @CONSTR A _ (SUC (NUMERAL _0)) a''' (fun n : num => @BOTTOM A _)) a'')))) -> option' a') -> option' a) r) (hol_eq (@_dest_option A _ (@_mk_option A _ r)) r)
  axiom_15 : ∀ {A : Type} [Nonempty A] (a : list A), hol_eq (@_mk_list A _ (@_dest_list A _ a)) a
  axiom_16 : ∀ {A : Type} [Nonempty A] (r : recspace A), hol_eq ((fun a : recspace A => ∀ list' : (recspace A) -> Prop, (∀ a' : recspace A, (hor (hol_eq a' (@CONSTR A _ (NUMERAL _0) (@epsilon A _ (fun v : A => htrue)) (fun n : num => @BOTTOM A _))) (hexists (fun a0 : A => hexists (fun a1 : recspace A => hand (hol_eq a' ((fun a0' : A => fun a1' : recspace A => @CONSTR A _ (SUC (NUMERAL _0)) a0' (@FCONS (recspace A) _ a1' (fun n : num => @BOTTOM A _))) a0 a1)) (list' a1))))) -> list' a') -> list' a) r) (hol_eq (@_dest_list A _ (@_mk_list A _ r)) r)
  axiom_17 : ∀ (a : char), hol_eq (_mk_char (_dest_char a)) a
  axiom_18 : ∀ (r : recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))))), hol_eq ((fun a : recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) => ∀ char' : (recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))))) -> Prop, (∀ a' : recspace (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))), (hexists (fun a0 : Prop => hexists (fun a1 : Prop => hexists (fun a2 : Prop => hexists (fun a3 : Prop => hexists (fun a4 : Prop => hexists (fun a5 : Prop => hexists (fun a6 : Prop => hexists (fun a7 : Prop => hol_eq a' ((fun a0' : Prop => fun a1' : Prop => fun a2' : Prop => fun a3' : Prop => fun a4' : Prop => fun a5' : Prop => fun a6' : Prop => fun a7' : Prop => @CONSTR (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) _ (NUMERAL _0) (@Prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))) _ _ a0' (@Prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))) _ _ a1' (@Prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))) _ _ a2' (@Prod_mk Prop (prod Prop (prod Prop (prod Prop Prop))) _ _ a3' (@Prod_mk Prop (prod Prop (prod Prop Prop)) _ _ a4' (@Prod_mk Prop (prod Prop Prop) _ _ a5' (@Prod_mk Prop Prop _ _ a6' a7'))))))) (fun n : num => @BOTTOM (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) _)) a0 a1 a2 a3 a4 a5 a6 a7)))))))))) -> char' a') -> char' a) r) (hol_eq (_dest_char (_mk_char r)) r)
  axiom_19 : ∀ (a : nadd), hol_eq (mk_nadd (dest_nadd a)) a
  axiom_20 : ∀ (r : num -> num), hol_eq (is_nadd r) (hol_eq (dest_nadd (mk_nadd r)) r)
  axiom_21 : ∀ (a : hreal), hol_eq (mk_hreal (dest_hreal a)) a
  axiom_22 : ∀ (r : nadd -> Prop), hol_eq ((fun s : nadd -> Prop => hexists (fun x : nadd => hol_eq s (nadd_eq x))) r) (hol_eq (dest_hreal (mk_hreal r)) r)
  axiom_23 : ∀ (a : Real), hol_eq (mk_real (dest_real a)) a
  axiom_24 : ∀ (r : (prod hreal hreal) -> Prop), hol_eq ((fun s : (prod hreal hreal) -> Prop => hexists (fun x : prod hreal hreal => hol_eq s (treal_eq x))) r) (hol_eq (dest_real (mk_real r)) r)

-- make the Nonempty witnesses usable by instance search
attribute [instance] HOLTheory.ne_unit HOLTheory.ne_prod HOLTheory.ne_ind HOLTheory.ne_num HOLTheory.ne_recspace HOLTheory.ne_SUM HOLTheory.ne_option HOLTheory.ne_list HOLTheory.ne_char HOLTheory.ne_nadd HOLTheory.ne_hreal HOLTheory.ne_Real
