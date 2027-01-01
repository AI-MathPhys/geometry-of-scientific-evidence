import Std

/- Rational algebra for the additive envelope and the ten-action example.
   The underlying finite minimax and incidence facts are hypotheses. -/
namespace FixedRate

theorem quarter (j s : Rat) (h : s - j ≤ j * (1 - j)) :
    4 * (s - j) ≤ 1 := by
  have sq : 0 ≤ (2*j-1)*(2*j-1) := by
    by_cases hp : 0 ≤ 2*j-1
    · have := Rat.mul_le_mul_of_nonneg_left hp hp
      grind
    · have hn : 0 ≤ 1-2*j := by grind
      have := Rat.mul_le_mul_of_nonneg_left hn hn
      grind
  grind

/-- 1/2 unaided success, paid error 1/7, target 3/4. -/
theorem exact_separate (s : Rat)
    (target : 4 * (7 * (1 - s) + 12 * s) ≥ 42) :
    10 * s ≥ 7 := by
  grind

/-- Prior mass 2/7 on A. Paid error on A at most 1/7 + 1/100.
    The target inequality is the uniform B average. -/
theorem relaxed_floor (s errA errB : Rat)
    (nonneg : 0 ≤ s)
    (hard : 2 * errA + 5 * errB ≥ 1)
    (slack : 700 * errA ≤ 107)
    (target : 2 * (1 - s) + 4 * s * errB ≤ 1) :
    1264 * s ≥ 875 := by
  have h : 1750 * errB ≥ 243 := by grind
  have := Rat.mul_le_mul_of_nonneg_left h nonneg
  grind

end FixedRate

#print axioms FixedRate.quarter
#print axioms FixedRate.exact_separate
#print axioms FixedRate.relaxed_floor
