import Std

/- Conditional rational lemmas for five exploratory results. These do not
   establish the underlying coverage, minimax, or limiting arguments. -/
namespace ExplorationChecks

/-- Half-rate witness. The eligible paid ceiling is 5/6, the unpaid ceiling
    is 17/36 and the target is 17/24. Clear denominators by multiplying by 72. -/
theorem witness (q : Rat) :
    51 ≤ (1-q)*34+q*60 ↔ 17 ≤ 26*q := by
  grind

/-- Higher-rate family. If y = 1 - (1-j)(1-2/n)/(2(2-j)),
    then the diluted rate q at t=(1+j)/2 has the indicated finite correction. -/
theorem upper_family (j n q y : Rat)
    (coverage : 2*(2-j)*n*(1-y) = (1-j)*(n-2))
    (target : q*(2*y-1) = j) :
    q*(n+2*(1-j)) = j*(2-j)*n := by
  have h := congrArg (fun x : Rat => q*x) coverage
  have k := congrArg (fun x : Rat => (2-j)*n*x) target
  grind

/-- Robustness. The change in the objective as d varies from a critical
    point d0 is a square after clearing denominators. The hypothesis is
    (1+14 eta/3) d0^2 = 7 eta/8. For d>0 this proves optimality at d0. -/
theorem robust_square (d d0 eta : Rat)
    (stationary : 8*(3+14*eta)*d0*d0 = 21*eta)
    (coeff : 0 ≤ 3+14*eta) :
    16*(3+14*eta)*d*d0 ≤ 8*(3+14*eta)*d*d+21*eta := by
  have sq : 0 ≤ (d-d0)*(d-d0) := by
    by_cases h : 0 ≤ d-d0
    · have := Rat.mul_le_mul_of_nonneg_left h h
      grind
    · have g : 0 ≤ d0-d := by grind
      have := Rat.mul_le_mul_of_nonneg_left g g
      grind
  have := Rat.mul_le_mul_of_nonneg_left sq coeff
  grind

/-- Noisy classification. Aggregate the two class ceilings using the
    half-budget constraint and the mass p of purchased separating bits. -/
theorem noisy_budget (a b u v r k l p : Rat)
    (budget : 79*u+66*v+15*r ≤ 80)
    (first : 320*a ≤ 79*(1+u)+2*k)
    (second : 160*b ≤ 44*(1+v)+14*l)
    (slots : k+l ≤ 1+r) (paired : l ≤ 1+p) (mass : p ≤ r) :
    80*(4*a+3*b) ≤ 246+6*p := by
  grind

/-- Low-rate secant. When L-r*z is nonnegative, squaring the unpaid
    miss bound loses at most the gap r^2*z*(1-z) to the endpoint chord. -/
theorem low_secant (a l r z : Rat)
    (pos : 0 ≤ a) (bound : a ≤ l-r*z)
    (lo : 0 ≤ z) (hi : z ≤ 1) (rate : 0 ≤ r) :
    a*a ≤ l*l-(2*l*r-r*r)*z := by
  have h1 := Rat.mul_le_mul_of_nonneg_left bound pos
  have h2 := Rat.mul_le_mul_of_nonneg_left bound (show 0 ≤ l-r*z by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ 1-z by grind) lo
  have h4 := Rat.mul_le_mul_of_nonneg_left h3 (show 0 ≤ r*r by
    have := Rat.mul_le_mul_of_nonneg_left rate rate
    grind)
  grind

end ExplorationChecks

#print axioms ExplorationChecks.witness
#print axioms ExplorationChecks.upper_family
#print axioms ExplorationChecks.robust_square
#print axioms ExplorationChecks.noisy_budget
#print axioms ExplorationChecks.low_secant
