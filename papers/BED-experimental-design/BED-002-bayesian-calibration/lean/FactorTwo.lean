import Std
/- Arithmetic core of the factor-two bound (separate versus joint purchase), over exact rationals.
   Symbols: x = baseline in (0,1), y = paid optimum, p = joint purchase, t = value reached,
   s = separate rate.
   The policy model, optimality of y and the meaning of the rates are hypotheses.
   Only the stated inequalities are used. No asymptotic statement is proved.
   Cases are written without denominators: 2*x ≤ 1 means x ≤ 1/2, and 1 ≤ 2*x means x ≥ 1/2. -/
namespace FactorTwo

/-- Negated non-strict order gives strict order. -/
theorem strict_of_not_le (a b : Rat) (h : ¬ a ≤ b) : b < a := by
  first
    | exact Rat.not_le.mp h
    | grind

/-- Antisymmetry of the order on Rat. -/
theorem antisymm_rat (a b : Rat) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  first
    | exact Rat.le_antisymm h1 h2
    | grind

/-- A product of two positive rationals is positive. -/
theorem pos_mul (a b : Rat) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  first
    | exact Rat.mul_pos ha hb
    | (have h : a * 0 < a * b := Rat.mul_lt_mul_of_pos_left hb ha; grind)
    | (have h : a * 0 < a * b := Rat.mul_lt_mul_of_pos_left ha hb; grind)
    | grind

/-- Cancel a positive factor from a * d ≤ 0. -/
theorem cancel_pos (a d : Rat) (ha : 0 < a) (h : a * d ≤ 0) : d ≤ 0 := by
  by_cases hd : d ≤ 0
  · exact hd
  · have hdpos : 0 < d := strict_of_not_le d 0 hd
    have hprod : 0 < a * d := pos_mul a d ha hdpos
    grind

/-- Cancel a positive factor from a * d = 0. -/
theorem cancel_eq (a d : Rat) (ha : 0 < a) (h : a * d = 0) : d = 0 := by
  have h1 : a * d ≤ 0 := by grind
  have h2 : a * (-d) ≤ 0 := by grind
  have d1 : d ≤ 0 := cancel_pos a d ha h1
  have d2 : -d ≤ 0 := cancel_pos a (-d) ha h2
  have d3 : 0 ≤ d := by grind
  exact antisymm_rat d 0 d1 d3

/-- Case x ≤ 1/2 (written 2*x ≤ 1). Uses only the joint bound t ≤ x + p*x. -/
theorem factor_two_low (x y p s t : Rat)
    (hxpos : 0 < x) (hlow : 2 * x ≤ 1)
    (hy : 2 * x - x * x ≤ y)
    (hjoint : t ≤ x + p * x)
    (hs : 0 ≤ s)
    (hsep : t = x + s * (y - x)) :
    s ≤ 2 * p := by
  subst hsep
  have hhalf : (1 : Rat) ≤ 2 * (1 - x) := by grind
  have h1 : x * 1 ≤ x * (2 * (1 - x)) :=
    Rat.mul_le_mul_of_nonneg_left hhalf (Rat.le_of_lt hxpos)
  have h2 : s * (x * 1) ≤ s * (x * (2 * (1 - x))) :=
    Rat.mul_le_mul_of_nonneg_left h1 hs
  have hgap : x * (1 - x) ≤ y - x := by grind
  have h3 : s * (x * (1 - x)) ≤ s * (y - x) :=
    Rat.mul_le_mul_of_nonneg_left hgap hs
  have hkey : x * (s - 2 * p) ≤ 0 := by grind
  have hd : s - 2 * p ≤ 0 := cancel_pos x (s - 2 * p) hxpos hkey
  grind

/-- Case x ≥ 1/2 (written 1 ≤ 2*x). Uses only the joint bound t ≤ x + p*(1-x). -/
theorem factor_two_high (x y p s t : Rat)
    (hxlt : x < 1) (hhigh : 1 ≤ 2 * x)
    (hy : 2 * x - x * x ≤ y)
    (hjoint : t ≤ x + p * (1 - x))
    (hs : 0 ≤ s)
    (hsep : t = x + s * (y - x)) :
    s ≤ 2 * p := by
  subst hsep
  have hc0 : (0 : Rat) ≤ 1 - x := by grind
  have hcpos : (0 : Rat) < 1 - x := by grind
  have h1 : (1 - x) * 1 ≤ (1 - x) * (2 * x) :=
    Rat.mul_le_mul_of_nonneg_left hhigh hc0
  have h2 : s * ((1 - x) * 1) ≤ s * ((1 - x) * (2 * x)) :=
    Rat.mul_le_mul_of_nonneg_left h1 hs
  have hgap : x * (1 - x) ≤ y - x := by grind
  have h3 : s * (x * (1 - x)) ≤ s * (y - x) :=
    Rat.mul_le_mul_of_nonneg_left hgap hs
  have hkey : (1 - x) * (s - 2 * p) ≤ 0 := by grind
  have hd : s - 2 * p ≤ 0 := cancel_pos (1 - x) (s - 2 * p) hcpos hkey
  grind

/-- Factor-two bound with all assumptions as stated in the request.
    The hypotheses 0 ≤ x, x ≤ 1 and 0 ≤ p are listed for fidelity but are not needed. -/
theorem factor_two (x y p s t : Rat)
    (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1)
    (hxpos : 0 < x) (hxlt : x < 1)
    (hy : 2 * x - x * x ≤ y)
    (_hp : 0 ≤ p)
    (hjoint1 : t ≤ x + p * x)
    (hjoint2 : t ≤ x + p * (1 - x))
    (hs : 0 ≤ s)
    (hsep : t = x + s * (y - x)) :
    s ≤ 2 * p := by
  by_cases h : 2 * x ≤ 1
  · exact factor_two_low x y p s t hxpos h hy hjoint1 hs hsep
  · have h1 : 1 < 2 * x := strict_of_not_le (2 * x) 1 h
    exact factor_two_high x y p s t hxlt (Rat.le_of_lt h1) hy hjoint2 hs hsep

end FactorTwo

#print axioms FactorTwo.factor_two
