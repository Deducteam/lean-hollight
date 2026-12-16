// map for renaming dk/lp identifiers (on the right)
// to Lean expressions (on the left)

//hol theory
// To be used with --parametrized and encoding.lp
builtin "hol_eq"  ≔ =;
builtin "hexists_one" ≔ ∃₁;
builtin "epsilon" ≔ ε;
builtin "hfalse" ≔ ⊥;
builtin "hor" ≔ ∨;
builtin "hexists" ≔ ∃;
builtin "hand" ≔ ∧;
builtin "htrue" ≔ ⊤;
builtin "htrue_intro" ≔ ⊤ᵢ;
builtin "hand_intro" ≔ ∧ᵢ;
builtin "hand_elim_left" ≔ ∧ₑ₁;
builtin "hand_elim_right" ≔ ∧ₑ₂;
builtin "hexists_intro" ≔ ∃ᵢ;
builtin "hexists_elim" ≔ ∃ₑ;
builtin "hor_intro_left" ≔ ∨ᵢ₁;
builtin "hor_intro_right" ≔ ∨ᵢ₂;
builtin "hor_elim" ≔ ∨ₑ;
builtin "htrue_def" ≔ ⊤_def;
builtin "hand_def" ≔ ∧_def;
builtin "himpl_def" ≔ ⇒_def;
builtin "hforall_def" ≔ ∀_def;
builtin "hexists_def" ≔ ∃_def;
builtin "hor_def" ≔ ∨_def;
builtin "hfalse_def" ≔ ⊥_def;
builtin "hexists_one_def" ≔ ∃₁_def;

//misc
builtin "whileterm" ≔ while;

builtin "Nat_minus" ≔ -;
builtin "minus_def" ≔ -_def;
builtin "minus'" ≔ -';

builtin "Nat_gt" ≔ >;
builtin "gt_def" ≔ >_def;

builtin "Nat_ge" ≔ >=;
builtin "ge_def" ≔ >=_def;

builtin "Nat_lt" ≔ <;
builtin "lt_def" ≔ <_def;
builtin "lt" ≔ <';

builtin "Nat_le" ≔ <=;
builtin "le_def" ≔ <=_def;
builtin "le'" ≔ <=';

builtin "Nat_mul" ≔ *;
builtin "mul_def" ≔ *_def;
builtin "mul'" ≔ *';

builtin "Nat_add" ≔ +;
builtin "add_def" ≔ +_def;
builtin "add'" ≔ +';

builtin "SQRT" ≔ sqrt;
builtin "SQRT_def" ≔ sqrt_def;

builtin "Prod_mk" ≔ ̦‚;
builtin "pair_def" ≔ ̦‚_def;

builtin "gt_c" ≔ >_c;
builtin "gt_c_def" ≔ >_c_def;

builtin "ge_c" ≔ >=_c;
builtin "ge_c_def" ≔ >=_c_def;

builtin "eq_c" ≔ =_c;
builtin "eq_c_def" ≔ =_c_def;

builtin "lt_c" ≔ <_c;
builtin "lt_c_def" ≔ <_c_def;

builtin "le_c" ≔ <=_c;
builtin "le_c_def" ≔ <=_c_def;

builtin "eq2" ≔ ==;
builtin "eq2_def" ≔ ==_def;

builtin "lt2" ≔ <<;

builtin "lt3" ≔ <<<;

builtin "hol_not" ≔ ¬;
builtin "hol_not_def" ≔ ¬_def;

// names of Mathlib's root namespace, which the theorems importing the
// instance would find ambiguous with the fields of HOLTheory
builtin "hol_real" ≔ Real;

builtin "dotdot" ≔ …;
builtin "dotdot_def" ≔ …_def;

builtin "dollar" ≔ ﹩;
builtin "dollar_def" ≔ ﹩_def;

// sum
builtin "SUM" ≔ Sum;

// Arithmetic

builtin "ltle" ≔ <<=;

// Multivariate

builtin "N'" ≔ N;

builtin "R'" ≔ R;
builtin "R''" ≔ R';

builtin "S'" ≔ S;

builtin "Z'" ≔ Z;
builtin "Z''" ≔ Z';
