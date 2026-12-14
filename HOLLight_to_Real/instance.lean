import HOLLight_to_Real.mapping
import HOLLight_to_Real.terms
import HOLLight_to_Real.record

/-!
# `HOLTheory` inhabited by the alignments

Every field of the record `HOLTheory` (see `record.lean`) is filled with the Lean/Mathlib
term it is aligned to. When the alignment in `mapping.lean` is a definition whose body is
plain Lean/Mathlib, the field is that body (or the corresponding notation), so the readable
theorems `hol_<name>` read in Lean terms; HOL-specific constructions keep their name.
The `_def` fields are the alignment theorems: if this file compiles, every alignment
satisfies the HOL-Light definition.
-/

set_option linter.style.longLine false
set_option linter.unusedVariables false

open Classical in
noncomputable instance HolTheoryInst : HOLTheory where
  hol_eq := Eq
  epsilon := Classical.epsilon
  fun_ext := fun h => funext h
  prop_ext := fun h1 h2 => propext ⟨h1, h2⟩
  REFL := Eq.refl
  MK_COMB := fun h1 h2 => MK_COMB h1 h2
  EQ_MP := fun h1 h2 => EQ_MP h1 h2
  TRANS := fun xy yz => Eq.trans xy yz
  SYM := fun xy => Eq.symm xy
  hexists_one := ExistsUnique
  hnot := Not
  hfalse := False
  hor := Or
  hexists := Exists
  hand := And
  htrue := True
  htrue_intro := trivial
  hand_intro := fun {_} hp {_} hq => And.intro hp hq
  hand_elim_left := fun h => And.left h
  hand_elim_right := fun h => And.right h
  hexists_intro := fun _ t h => Exists.intro t h
  hexists_elim := fun {a} [Nonempty a] {_} h1 {_} h2 => Exists.elim h1 h2
  hor_intro_left := fun hp _ => Or.inl hp
  hor_intro_right := fun _ {_} hq => Or.inr hq
  hor_elim := fun {_ _} h {_} h1 h2 => Or.elim h h1 h2
  unit := Unit
  ne_unit := inferInstance
  prod := fun A B _ _ => A × B
  ne_prod := fun _ _ _ _ => inferInstance
  ind := Nat
  ne_ind := inferInstance
  num := Nat
  ne_num := inferInstance
  recspace := recspace
  ne_recspace := fun _ _ => inferInstance
  SUM := fun A B _ _ => A ⊕ B
  ne_SUM := fun _ _ _ _ => inferInstance
  option := fun A _ => Option A
  ne_option := fun _ _ => ⟨none⟩
  list := fun A _ => List A
  ne_list := fun _ _ => ⟨[]⟩
  char := CHAR
  ne_char := inferInstance
  nadd := nadd
  ne_nadd := inferInstance
  hreal := hreal
  ne_hreal := inferInstance
  Real := ℝ
  ne_Real := inferInstance
  htrue_def := True_def
  hand_def := and_def
  himpl_def := imp_def
  hforall_def := FORALL_def
  hexists_def := exists_def
  hor_def := or_def
  hfalse_def := false_def
  hnot_def := not_def
  hexists_one_def := EXISTSUNIQUE_def
  _FALSITY_ := False
  _FALSITY__def := _FALSITY__def
  COND := fun P x y => if P then x else y
  COND_def := COND_def
  o := fun f g => f ∘ g
  o_def := o_def
  I := id
  I_def := I_def
  one_ABS := one_ABS
  one_REP := one_REP
  one := ()
  one_def := one_def
  hashek := True
  hashek_def := hashek_def
  LET := fun f x => f x
  LET_def := LET_def
  LET_END := id
  LET_END_def := LET_END_def
  GABS := Classical.epsilon
  GABS_def := GABS_def
  GEQ := Eq
  GEQ_def := GEQ_def
  _SEQPATTERN := _SEQPATTERN
  _SEQPATTERN_def := _SEQPATTERN_def
  _UNGUARDED_PATTERN := fun p r => p ∧ r
  _UNGUARDED_PATTERN_def := _UNGUARDED_PATTERN_def
  _GUARDED_PATTERN := fun p g r => p ∧ g ∧ r
  _GUARDED_PATTERN_def := _GUARDED_PATTERN_def
  _MATCH := _MATCH
  _MATCH_def := _MATCH_def
  _FUNCTION := _FUNCTION
  _FUNCTION_def := _FUNCTION_def
  mk_pair := mk_pair
  mk_pair_def := mk_pair_def
  ABS_prod := ABS_prod
  REP_prod := REP_prod
  Prod_mk := Prod.mk
  pair_def := pair_def
  FST := Prod.fst
  FST_def := FST_def
  SND := Prod.snd
  SND_def := SND_def
  CURRY := fun f a b => f (a, b)
  CURRY_def := HOLLight_to_Real.terms.CURRY_def
  UNCURRY := fun f p => f p.1 p.2
  UNCURRY_def := HOLLight_to_Real.terms.UNCURRY_def
  PASSOC := fun f p => f ((p.1, p.2.1), p.2.2)
  PASSOC_def := HOLLight_to_Real.terms.PASSOC_def
  ONE_ONE := Function.Injective
  ONE_ONE_def := ONE_ONE_def
  ONTO := fun f => ∀ y, ∃ x, y = f x
  ONTO_def := ONTO_def
  IND_SUC := IND_SUC
  IND_SUC_def := IND_SUC_def
  IND_0 := IND_0
  IND_0_def := IND_0_def
  NUM_REP := NUM_REP
  NUM_REP_def := NUM_REP_def
  mk_num := mk_num
  dest_num := dest_num
  _0 := 0
  _0_def := _0_def
  SUC := (· + 1)
  SUC_def := SUC_def
  NUMERAL := fun n => n
  NUMERAL_def := NUMERAL_def
  BIT0 := fun n => n + n
  BIT0_def := BIT0_def
  BIT1 := fun n => n + n + 1
  BIT1_def := BIT1_def
  PRE := (· - 1)
  PRE_def := PRE_def
  Nat_add := (· + ·)
  add_def := add_def
  Nat_mul := (· * ·)
  mul_def := mul_def
  EXP := (· ^ ·)
  EXP_def := EXP_def
  Nat_le := (· ≤ ·)
  le_def := le_def
  Nat_lt := (· < ·)
  lt_def := lt_def
  Nat_ge := (· ≥ ·)
  ge_def := ge_def
  Nat_gt := (· > ·)
  gt_def := gt_def
  MAX := max
  MAX_def := MAX_def
  MIN := min
  MIN_def := MIN_def
  EVEN := Even
  EVEN_def := EVEN_def
  ODD := Odd
  ODD_def := ODD_def
  Nat_minus := (· - ·)
  minus_def := minus_def
  FACT := Nat.factorial
  FACT_def := FACT_def
  DIV := (· / ·)
  DIV_def := DIV_def
  MOD := (· % ·)
  MOD_def := MOD_def
  minimal := HOLLight_to_Real.terms.minimal
  minimal_def := HOLLight_to_Real.terms.minimal_def
  WF := WellFounded
  WF_def := WF_def
  MEASURE := fun f x y => f x < f y
  MEASURE_def := MEASURE_def
  NUMPAIR := NUMPAIR
  NUMPAIR_def := NUMPAIR_def
  NUMFST := NUMFST
  NUMFST_def := NUMFST_def
  NUMSND := NUMSND
  NUMSND_def := NUMSND_def
  NUMSUM := NUMSUM
  NUMSUM_def := NUMSUM_def
  NUMLEFT := NUMLEFT
  NUMLEFT_def := NUMLEFT_def
  NUMRIGHT := NUMRIGHT
  NUMRIGHT_def := NUMRIGHT_def
  INJN := INJN
  INJN_def := INJN_def
  INJA := INJA
  INJA_def := INJA_def
  INJF := INJF
  INJF_def := INJF_def
  INJP := INJP
  INJP_def := INJP_def
  ZCONSTR := ZCONSTR
  ZCONSTR_def := ZCONSTR_def
  ZBOT := ZBOT
  ZBOT_def := ZBOT_def
  ZRECSPACE := ZRECSPACE
  ZRECSPACE_def := ZRECSPACE_def
  _mk_rec := _mk_rec
  _dest_rec := _dest_rec
  BOTTOM := BOTTOM
  BOTTOM_def := BOTTOM_def
  CONSTR := CONSTR
  CONSTR_def := CONSTR_def
  FCONS := FCONS
  FCONS_def := FCONS_def
  FNIL := FNIL
  FNIL_def := FNIL_def
  _mk_sum := _mk_sum
  _dest_sum := _dest_sum
  INL := Sum.inl
  INL_def := INL_def
  INR := Sum.inr
  INR_def := INR_def
  OUTL := OUTL
  OUTL_def := OUTL_def
  OUTR := OUTR
  OUTR_def := OUTR_def
  _mk_option := _mk_option
  _dest_option := _dest_option
  NONE := none
  NONE_def := NONE_def
  SOME := some
  SOME_def := SOME_def
  _mk_list := _mk_list
  _dest_list := _dest_list
  NIL := List.nil
  NIL_def := NIL_def
  CONS := List.cons
  CONS_def := CONS_def
  ISO := ISO
  ISO_def := ISO_def
  HD := HD
  HD_def := HD_def
  TL := TL
  TL_def := TL_def
  APPEND := List.append
  APPEND_def := APPEND_def
  REVERSE := List.reverse
  REVERSE_def := REVERSE_def
  LENGTH := List.length
  LENGTH_def := LENGTH_def
  MAP := List.map
  MAP_def := MAP_def
  LAST := LAST
  LAST_def := LAST_def
  BUTLAST := List.dropLast
  BUTLAST_def := BUTLAST_def
  REPLICATE := List.replicate
  REPLICATE_def := REPLICATE_def
  NULL := fun l => l.isEmpty
  NULL_def := NULL_def
  ALL := ALL
  ALL_def := ALL_def
  EX := EX
  EX_def := EX_def
  ITLIST := fun f l b => List.foldr f b l
  ITLIST_def := ITLIST_def
  MEM := (· ∈ ·)
  MEM_def := MEM_def
  ALL2 := ALL2
  ALL2_def := ALL2_def
  MAP2 := MAP2
  MAP2_def := MAP2_def
  EL := EL
  EL_def := EL_def
  FILTER := FILTER
  FILTER_def := FILTER_def
  ASSOC := ASSOC
  ASSOC_def := ASSOC_def
  ITLIST2 := ITLIST2
  ITLIST2_def := ITLIST2_def
  ZIP := ZIP
  ZIP_def := ZIP_def
  ALLPAIRS := ALLPAIRS
  ALLPAIRS_def := ALLPAIRS_def
  PAIRWISE := List.Pairwise
  PAIRWISE_def := PAIRWISE_def
  list_of_seq := fun f n => List.ofFn (fun i : Fin n => f i)
  list_of_seq_def := list_of_seq_def
  _mk_char := _mk_char
  _dest_char := _dest_char
  _22943 := (fun a0 : Prop => fun a1 : Prop => fun a2 : Prop => fun a3 : Prop => fun a4 : Prop => fun a5 : Prop => fun a6 : Prop => fun a7 : Prop => _mk_char ((fun a0' : Prop => fun a1' : Prop => fun a2' : Prop => fun a3' : Prop => fun a4' : Prop => fun a5' : Prop => fun a6' : Prop => fun a7' : Prop => @CONSTR (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) _ (NUMERAL Nat.zero) (@prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))) _ _ a0' (@prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))) _ _ a1' (@prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))) _ _ a2' (@prod_mk Prop (prod Prop (prod Prop (prod Prop Prop))) _ _ a3' (@prod_mk Prop (prod Prop (prod Prop Prop)) _ _ a4' (@prod_mk Prop (prod Prop Prop) _ _ a5' (@prod_mk Prop Prop _ _ a6' a7'))))))) (fun n : Nat => @BOTTOM (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) _)) a0 a1 a2 a3 a4 a5 a6 a7))
  _22943_def := rfl
  ASCII := (fun a0 : Prop => fun a1 : Prop => fun a2 : Prop => fun a3 : Prop => fun a4 : Prop => fun a5 : Prop => fun a6 : Prop => fun a7 : Prop => _mk_char ((fun a0' : Prop => fun a1' : Prop => fun a2' : Prop => fun a3' : Prop => fun a4' : Prop => fun a5' : Prop => fun a6' : Prop => fun a7' : Prop => @CONSTR (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) _ (NUMERAL Nat.zero) (@prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))))) _ _ a0' (@prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))) _ _ a1' (@prod_mk Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop)))) _ _ a2' (@prod_mk Prop (prod Prop (prod Prop (prod Prop Prop))) _ _ a3' (@prod_mk Prop (prod Prop (prod Prop Prop)) _ _ a4' (@prod_mk Prop (prod Prop Prop) _ _ a5' (@prod_mk Prop Prop _ _ a6' a7'))))))) (fun n : Nat => @BOTTOM (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop (prod Prop Prop))))))) _)) a0 a1 a2 a3 a4 a5 a6 a7))
  ASCII_def := rfl
  dist := fun p => (p.1 - p.2) + (p.2 - p.1)
  dist_def := DIST_def
  is_nadd := is_nadd
  is_nadd_def := is_nadd_def
  mk_nadd := mk_nadd
  dest_nadd := dest_nadd
  nadd_eq := nadd_eq
  nadd_eq_def := nadd_eq_def
  nadd_of_num := nadd_of_num
  nadd_of_num_def := nadd_of_num_def
  nadd_le := nadd_le
  nadd_le_def := nadd_le_def
  nadd_add := nadd_add
  nadd_add_def := nadd_add_def
  nadd_mul := nadd_mul
  nadd_mul_def := nadd_mul_def
  nadd_rinv := nadd_rinv
  nadd_rinv_def := nadd_rinv_def
  nadd_inv := nadd_inv
  nadd_inv_def := nadd_inv_def
  mk_hreal := mk_hreal
  dest_hreal := dest_hreal
  hreal_of_num := hreal_of_num
  hreal_of_num_def := hreal_of_num_def
  hreal_add := hreal_add
  hreal_add_def := hreal_add_def
  hreal_mul := hreal_mul
  hreal_mul_def := hreal_mul_def
  hreal_le := hreal_le
  hreal_le_def := hreal_le_def
  hreal_inv := hreal_inv
  hreal_inv_def := hreal_inv_def
  treal_of_num := treal_of_num
  treal_of_num_def := treal_of_num_def
  treal_neg := treal_neg
  treal_neg_def := treal_neg_def
  treal_add := treal_add
  treal_add_def := treal_add_def
  treal_mul := treal_mul
  treal_mul_def := treal_mul_def
  treal_le := treal_le
  treal_le_def := treal_le_def
  treal_inv := treal_inv
  treal_inv_def := treal_inv_def
  treal_eq := treal_eq
  treal_eq_def := treal_eq_def
  mk_real := mk_real
  dest_real := dest_real
  real_of_num := Nat.cast
  real_of_num_def := real_of_num_def
  real_neg := (- ·)
  real_neg_def := real_neg_def
  real_add := (· + ·)
  real_add_def := real_add_def
  real_mul := (· * ·)
  real_mul_def := real_mul_def
  real_le := (· ≤ ·)
  real_le_def := real_le_def
  real_inv := (·⁻¹)
  real_inv_def := real_inv_def
  real_sub := (· - ·)
  real_sub_def := real_sub_def
  real_lt := (· < ·)
  real_lt_def := real_lt_def
  real_ge := (· ≥ ·)
  real_ge_def := real_ge_def
  real_gt := (· > ·)
  real_gt_def := real_gt_def
  real_abs := abs
  real_abs_def := real_abs_def
  real_pow := (· ^ ·)
  real_pow_def := real_pow_def
  real_div := (· / ·)
  real_div_def := real_div_def
  real_max := max
  real_max_def := real_max_def
  real_min := min
  real_min_def := real_min_def
  real_sgn := Real.sign
  real_sgn_def := real_sgn_def
  SQRT := SQRT_HOL
  SQRT_def := SQRT_def
  axiom_0 := axiom_0
  axiom_1 := axiom_1
  axiom_2 := axiom_2
  axiom_3 := axiom_3
  axiom_4 := axiom_4
  axiom_5 := axiom_5
  axiom_6 := axiom_6
  axiom_7 := axiom_7
  axiom_8 := axiom_8
  axiom_9 := axiom_9
  axiom_10 := axiom_10
  axiom_11 := axiom_11
  axiom_12 := axiom_12
  axiom_13 := axiom_13
  axiom_14 := axiom_14
  axiom_15 := axiom_15
  axiom_16 := axiom_16
  axiom_17 := axiom_17
  axiom_18 := axiom_18
  axiom_19 := axiom_19
  axiom_20 := axiom_20
  axiom_21 := axiom_21
  axiom_22 := axiom_22
  axiom_23 := axiom_23
  axiom_24 := axiom_24
