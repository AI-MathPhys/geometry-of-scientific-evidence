import Std
/- Exact rational mass checks for a finite lottery.
   The common law, minimax witness and probability interpretation are hypotheses.
   No asymptotic or statistical guarantee is imported. -/
namespace Purchase

theorem lower (paid freeMass gamma delta rho bad : Rat)
    (complete : gamma ≤ freeMass + paid)
    (hard : rho * freeMass ≤ bad)
    (risk : bad ≤ delta)
    (pos : 0 < rho) :
    rho * gamma ≤ rho * paid + delta := by
  have h : rho * gamma ≤ rho * (freeMass + paid) :=
    Rat.mul_le_mul_of_nonneg_left complete (Rat.le_of_lt pos)
  grind

theorem attainable (paid freeMass gamma delta rho : Rat)
    (total : gamma = freeMass + paid)
    (tight : rho * freeMass = delta) :
    rho * gamma = rho * paid + delta := by
  grind

theorem triangle (x y z q g d : Rat) (hx : x ≤ d) (hy : y ≤ d) (hz : z ≤ d)
    (comp : g ≤ x + y + z + q) : g ≤ q + 3*d := by
  grind

theorem four (x y z w q g d : Rat) (hx : x ≤ d) (hy : y ≤ d)
    (hz : z ≤ d) (hw : w ≤ d) (comp : g ≤ x + y + z + w + q) :
    g ≤ q + 4*d := by
  grind

/- Four-state reference design with full completion. x and y denote the
   unconditional masses of singleton and paid lists containing action zero.
   The hypotheses bound the special error and the sum of ordinary errors. -/
theorem binary_floor (q x y : Rat) (nonneg : 0 ≤ x)
    (special : 3*(1-x-y) ≤ 1)
    (ordinary : 1-q+2*x+y ≤ 1) : 2 ≤ 3*q := by
  grind

theorem separate_floor (q : Rat)
    (risk : 36*(1-q)+15*q ≤ 20) : 16 ≤ 21*q := by
  grind

theorem ranking : (2:Rat)/3 < (8:Rat)/5 * (4/9) ∧
    (8:Rat)/5 * (4/9) < 16/21 := by grind

#print axioms binary_floor
#print axioms separate_floor
#print axioms ranking
#print axioms lower
#print axioms attainable
#print axioms triangle
#print axioms four
end Purchase
