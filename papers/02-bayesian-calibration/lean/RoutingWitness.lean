import Std

/-!
# RoutingWitness: algebraic core of the review-budget witness

PARTIAL formalization. Only the rational algebra is proved here. The reduction from the
finite probability / total-variation model to the formulas `min b p` (first coordinate) and
`b * d` (second coordinate), and the singleton bound `z ≤ (x + y) / 2`, are external.
-/

namespace RoutingWitness

/-- Best coordinate signal mass under joint adaptive routing at budget `b`. -/
def routed (p d b : Rat) : Rat := max (min b p) (b * d)

/-- Routing gap: half the excess of the routed mass over the second-coordinate mass. -/
def gap (p d b : Rat) : Rat := (max (min b p) (b * d) - b * d) / 2

/-- Case description of `min` on `Rat`. -/
theorem min_spec (a b : Rat) : (a ≤ b ∧ min a b = a) ∨ (b ≤ a ∧ min a b = b) := by
  grind

/-- Case description of `max` on `Rat`. -/
theorem max_spec (a b : Rat) : (a ≤ b ∧ max a b = b) ∨ (b ≤ a ∧ max a b = a) := by
  grind

/-- Product of nonnegative rationals (the only nonlinear input besides `rat_mul_pos`). -/
theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact Rat.mul_nonneg ha hb

/-- Product of positive rationals. -/
theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact Rat.mul_pos ha hb

/-- The gap is never negative (no hypotheses needed). -/
theorem gap_nonneg (p d b : Rat) : 0 ≤ gap p d b := by
  have h2 := max_spec (min b p) (b * d)
  unfold gap
  grind

/-- The gap is strictly positive exactly when `0 < b` and `b * d < p`. -/
theorem gap_pos_iff {p d b : Rat} (hp : 0 < p) (hpd : p < d) (hd : d < 1)
    (hb0 : 0 ≤ b) (_hb1 : b ≤ 1) : 0 < gap p d b ↔ (0 < b ∧ b * d < p) := by
  have hD : 0 ≤ b * d := rat_mul_nonneg hb0 (by grind)
  have hS : 0 < b → 0 < b * (1 - d) := fun h => rat_mul_pos h (by grind)
  have h1 := min_spec b p
  have h2 := max_spec (min b p) (b * d)
  unfold gap
  grind

/-- Uniform upper bound on the gap. -/
theorem gap_le {p d b : Rat} (hp : 0 < p) (hpd : p < d) (hd : d < 1)
    (_hb0 : 0 ≤ b) (_hb1 : b ≤ 1) : gap p d b ≤ p * (1 - d) / 2 := by
  have hP : 0 ≤ p * (1 - d) := rat_mul_nonneg (by grind) (by grind)
  have hA : b ≤ p → 0 ≤ (p - b) * (1 - d) := fun h => rat_mul_nonneg (by grind) (by grind)
  have hB : p ≤ b → 0 ≤ (b - p) * d := fun h => rat_mul_nonneg (by grind) (by grind)
  have h1 := min_spec b p
  have h2 := max_spec (min b p) (b * d)
  unfold gap
  grind

/-- The upper bound is attained at budget `b = p`. -/
theorem gap_eq_at_p {p d : Rat} (hp : 0 < p) (_hpd : p < d) (hd : d < 1) :
    gap p d p = p * (1 - d) / 2 := by
  have hP : 0 ≤ p * (1 - d) := rat_mul_nonneg (by grind) (by grind)
  have h1 := min_spec p p
  have h2 := max_spec (min p p) (p * d)
  unfold gap
  grind

/-- Main algebraic theorem under exactly the source hypotheses. -/
theorem gap_main {p d b : Rat} (hp : 0 < p) (hpd : p < d) (hd : d < 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (0 < gap p d b ↔ (0 < b ∧ b * d < p)) ∧ gap p d b ≤ p * (1 - d) / 2 ∧
      gap p d p = p * (1 - d) / 2 :=
  ⟨gap_pos_iff hp hpd hd hb0 hb1, gap_le hp hpd hd hb0 hb1, gap_eq_at_p hp hpd hd⟩

/-- Numeric witness, `p = 1/2`, `d = 3/5`, budget `b = 1/2`: the gap is `1/10`. -/
theorem gap_example_half : gap (1/2) (3/5) (1/2) = 1/10 := by
  decide +kernel

/-- Numeric witness, `p = 1/2`, `d = 3/5`, full budget `b = 1`: the gap vanishes. -/
theorem gap_example_one : gap (1/2) (3/5) 1 = 0 := by
  decide +kernel

/-- A singleton bit whose mass is at most the average of two attainable coordinate masses
is no better than the routed mass. -/
theorem singleton_le_routed {p d b x y z : Rat} (hx : x ≤ min b p) (hy : y ≤ b * d)
    (hz : z ≤ (x + y) / 2) : z ≤ routed p d b := by
  have h := max_spec (min b p) (b * d)
  unfold routed
  grind

end RoutingWitness
