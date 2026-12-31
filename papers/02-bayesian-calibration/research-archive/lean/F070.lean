import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr


/- A finite distribution over deterministic plans models private randomization.
   At fixed observation, the same atom carries an unpaid action, a binary question,
   a full decoder, a refitted decoder and the decision to purchase. -/
namespace CalibrationDecision

noncomputable def law {I : Type} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) : PMF I :=
  PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), total, ENNReal.ofReal_one])

theorem law_apply {I : Type} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (i : I) :
    law w hw total i = ENNReal.ofReal (w i) := by
  rfl

noncomputable def mass {I : Type} [Fintype I] (w : I → ℝ) (event : I → Bool) : ℝ :=
  ∑ i, if event i then w i else 0

theorem thinning {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (buy selected : I → Bool) :
    mass w (fun i => buy i && selected i) ≤ mass w selected := by
  apply Finset.sum_le_sum
  intro i _
  cases h : buy i <;> cases k : selected i <;> simp [h, k, hw i]

theorem question_mass {I H : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (buy : I → Bool) (ask : I → H → Bool) (event : (H → Bool) → Bool) :
    mass w (fun i => buy i && event (ask i)) ≤ mass w (fun i => event (ask i)) := by
  exact thinning w hw buy (fun i => event (ask i))

def action {I H A : Type} (buy : I → Bool) (ask : I → H → Bool)
    (free : I → A) (decode : I → Bool → A) (i : I) (h : H) : A :=
  if buy i then decode i (ask i h) else free i

noncomputable def success {I H A : Type} [Fintype I] (w : I → ℝ)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A)
    (decode : I → Bool → A) (score : A → ℝ) (h : H) : ℝ :=
  ∑ i, w i * score (action buy ask free decode i h)

/-- Split expected success into unnormalized unpaid and paid contributions.
    This works at both zero and full purchase without conditioning on a null event. -/
theorem split_success {I H A : Type} [Fintype I] (w : I → ℝ)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A)
    (decode : I → Bool → A) (score : A → ℝ) (h : H) :
    success w buy ask free decode score h =
      (∑ i, (if buy i then 0 else w i) * score (free i)) +
      (∑ i, (if buy i then w i else 0) * score (decode i (ask i h))) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hbuy : buy i <;> simp [action, hbuy]

/-- Any prior that bounds each deterministic plan also bounds a randomized
    policy. The atom scores v can already be averaged over the state prior. -/
theorem dual_bound {I : Type} [Fintype I] (w v : I → ℝ) (buy : I → Bool)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (x y : ℝ)
    (cap : ∀ i, v i ≤ if buy i then y else x) :
    ∑ i, w i * v i ≤ (1 - mass w buy) * x + mass w buy * y := by
  have bound : ∀ i, w i * v i ≤ w i * x + (if buy i then w i else 0) * (y - x) := by
    intro i
    have hi := mul_le_mul_of_nonneg_left (cap i) (hw i)
    cases h : buy i <;> simp [h] at hi ⊢ <;> linarith
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, total] at upper
  unfold mass
  linarith

theorem refit_witness_threshold {I : Type} [Fintype I] (w v : I → ℝ)
    (buy : I → Bool) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (cap : ∀ i, v i ≤ if buy i then 5/6 else 17/36)
    (target : 17/24 ≤ ∑ i, w i * v i) :
    17/26 ≤ mass w buy := by
  have upper := dual_bound w v buy hw total (17/36) (5/6) cap
  linarith

/-- Normalization for independent draws from a single lottery. Adapted from
    AI-MathPhys/dag-cert, JointRootCert/NewMA.lean, prod_weight_sum and marg1,
    revision 4ad9933337e2e5cfbd36c0c409bff8edc76a751b. -/
theorem prod_weight_sum {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    (p : I → ℝ) (hp : ∑ i, p i = 1) :
    ∑ y : Fin k → I, ∏ j, p (y j) = 1 := by
  have h := Finset.prod_univ_sum (fun (_ : Fin k) => (Finset.univ : Finset I)) (fun _ i => p i)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [hp]

theorem marg1 {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    (p : I → ℝ) (hp : ∑ i, p i = 1) (j : Fin k) (f : I → ℝ) :
    ∑ y : Fin k → I, (∏ i, p (y i)) * f (y j) = ∑ a, p a * f a := by
  have h : ∀ y : Fin k → I, (∏ i, p (y i)) * f (y j) =
      ∏ i, (p (y i) * if i = j then f (y i) else 1) := by
    intro y
    rw [Finset.prod_mul_distrib]
    simp
  have h2 := Finset.prod_univ_sum (fun (_ : Fin k) => (Finset.univ : Finset I))
    (fun i a => p a * if i = j then f a else 1)
  rw [Fintype.piFinset_univ] at h2
  rw [Finset.sum_congr rfl (fun y _ => h y)]
  rw [← h2, Finset.prod_eq_single j (fun i _ hij => by simp [hij, hp]) (by simp)]
  simp

/-- Drawing a tuple of independent plans preserves the purchase rate of any
    designated coordinate before the bit is observed. -/
theorem iid_purchase {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    (p : I → ℝ) (hp : ∑ i, p i = 1) (j : Fin k) (buy : I → Bool) :
    mass (fun y : Fin k → I => ∏ i, p (y i)) (fun y => buy (y j)) = mass p buy := by
  have h := marg1 p hp j (fun i => if buy i then (1 : ℝ) else 0)
  simpa [mass, mul_ite] using h

end CalibrationDecision

/-!
# robust_refit_price: exact-arithmetic backbone (partial formalisation)

Target claim, not stated in Lean here: at joint rate one half,
W(eta) = 3/4 + 14 eta/3 - sqrt((7 eta/2)(1 + 14 eta/3)) for 0 <= eta <= 1/10000.

The integer sections below avoid real numbers and square roots; the final section uses Mathlib reals for the plan model. This module proves the
algebraic statements on which Sections 1 to 7 of the argument rest. Each rational quantity
is an integer numerator over a common positive denominator (N, b or n), and each statement
is the source identity or inequality with denominators cleared. The decision-theoretic and
probabilistic steps are not formalised.
-/

namespace RobustRefitPrice

/-! ## Section 1: universal lottery. Scaling: c = C/N, h = H/N, b = B/N, p = P/N. -/

/-- Second component: p + (1 - p)(1 - h) = 1 - h + h p, where p is the chance that the
uniformly chosen endpoint is acceptable. Scaled by N^2. -/
theorem second_component_success (N H P : Int) :
    P * N + (N - P) * (N - H) = N * N - H * N + H * P := by
  grind

/-- Mixture with weights 1 : 2 : (2 - c):
(1 - h^2) + 2 (1 - h + h b/2) + (2 - c) b = 3 - h^2 - 2 h + (h + 2 - c) b. Scaled by N^2. -/
theorem universal_lottery_mixture (N C H B : Int) :
    (N * N - H * H) + (2 * (N * N) - 2 * (H * N) + H * B) + (2 * N - C) * B =
      3 * (N * N) - H * H - 2 * (H * N) + (H + 2 * N - C) * B := by
  grind

/-- If b >= h + c and h + 2 - c >= 0 then
3 - h^2 - 2 h + (h + 2 - c) b >= (1 + c)(3 - c). Dividing by 5 - c > 0 gives g(c).
Scaled by N^2. -/
theorem universal_lottery_guarantee (N C H B : Int)
    (hcov : H + C ≤ B) (hw : 0 ≤ H + 2 * N - C) :
    (N + C) * (3 * N - C) ≤
      3 * (N * N) - H * H - 2 * (H * N) + (H + 2 * N - C) * B := by
  have e : 3 * (N * N) - H * H - 2 * (H * N) + (H + 2 * N - C) * B -
        (N + C) * (3 * N - C) =
      (H + 2 * N - C) * (B - (H + C)) := by
    grind
  have hp : 0 ≤ (H + 2 * N - C) * (B - (H + C)) :=
    Int.mul_nonneg hw (by omega)
  omega

/-- Reusable fraction f(c) = (4 - c)/(5 - c) exceeds 1/2 whenever c <= 1. -/
theorem reusable_fraction_gt_half (N C : Int) (hN : 0 < N) (hC : C ≤ N) :
    5 * N - C < 2 * (4 * N - C) := by
  omega

/-! ## Section 2: stability of the purchase bound. Scaling: c = C/N, s = S/N. -/

/-- Low branch (c <= 1/2, x >= (1 + c)/3). Six s times the bracket of the deficit bound:
(5 - c)(1 + 2 s) - 6 s (3 - c) = 5 - c - 8 s + 4 c s. Scaled by N^2. -/
theorem deficit_numerator_low (N C S : Int) :
    (5 * N - C) * (N + 2 * S) - 6 * S * (3 * N - C) =
      5 * (N * N) - C * N - 8 * (S * N) + 4 * (C * S) := by
  grind

/-- High branch (c >= 1/2, x >= c), after substituting y <= (1 - c + 2 c s)/(2 s):
(5 - c)(1 - c + 2 c s) - 2 s (1 + c)(3 - c) = (1 - c)(5 - c - 6 s). Scaled by N^3. -/
theorem deficit_numerator_high (N C S : Int) :
    (5 * N - C) * (N * N - C * N + 2 * (C * S)) - 2 * S * (N + C) * (3 * N - C) =
      N * (N - C) * (5 * N - C - 6 * S) := by
  grind

/-- Low branch monotonicity certificate. With Br = 5 - c - 8 s + 4 c s >= 0, c <= 1/2, s >= 0:
14 (1 + c) Br <= 9 (3 - 4 s)(4 - c), that is
(1 + c)/(4 - c) * Br/(6 s) <= 3 (3/4 - s)/(7 s). The gap equals
(1/2 - c)(14 Br + 6 + 48 s). Scaled by N^3. -/
theorem stability_low (N C S : Int)
    (hN : 0 ≤ N) (hS : 0 ≤ S) (hC : 2 * C ≤ N)
    (hB : 0 ≤ 5 * (N * N) - C * N - 8 * (S * N) + 4 * (C * S)) :
    14 * ((N + C) * (5 * (N * N) - C * N - 8 * (S * N) + 4 * (C * S))) ≤
      9 * (N * ((3 * N - 4 * S) * (4 * N - C))) := by
  have e : 9 * (N * ((3 * N - 4 * S) * (4 * N - C))) -
        14 * ((N + C) * (5 * (N * N) - C * N - 8 * (S * N) + 4 * (C * S))) =
      (N - 2 * C) *
        (7 * (5 * (N * N) - C * N - 8 * (S * N) + 4 * (C * S)) + 3 * (N * N) + 24 * (S * N)) := by
    grind
  have hNN : 0 ≤ N * N := Int.mul_nonneg hN hN
  have hSN : 0 ≤ S * N := Int.mul_nonneg hS hN
  have hp : 0 ≤ (N - 2 * C) *
      (7 * (5 * (N * N) - C * N - 8 * (S * N) + 4 * (C * S)) + 3 * (N * N) + 24 * (S * N)) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

/-- High branch monotonicity certificate. With 1/2 <= c <= 1 and 5 - c - 6 s >= 0:
14 (1 - c)(5 - c - 6 s) <= 3 (3 - 4 s)(4 - c), that is
(1 - c)/(4 - c) * ((5 - c)/(2 s) - 3) <= 3 (3/4 - s)/(7 s). The gap equals
(c - 1/2)(68 - 72 s - 14 c). Scaled by N^2. -/
theorem stability_high (N C S : Int)
    (hlo : N ≤ 2 * C) (hhi : C ≤ N)
    (hB : 0 ≤ 5 * N - C - 6 * S) :
    14 * ((N - C) * (5 * N - C - 6 * S)) ≤
      3 * ((3 * N - 4 * S) * (4 * N - C)) := by
  have e : 3 * ((3 * N - 4 * S) * (4 * N - C)) -
        14 * ((N - C) * (5 * N - C - 6 * S)) =
      (2 * C - N) * (34 * N - 36 * S - 7 * C) := by
    grind
  have hp : 0 ≤ (2 * C - N) * (34 * N - 36 * S - 7 * C) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

/-! ## Section 3: thinning with enforced question mass.
Scaling: m = M/N, s = S/N, c = C/N, a = A/N, b = B/N, t = T/N, D = D/N, eta = E/N, d = P/N. -/

/-- Total mass: m + (1 - 2 m) s + m + (1 - 2 m)(1 - s) = 1. Scaled by N^2. -/
theorem thinned_masses_total (N M S : Int) :
    M * N + (N - 2 * M) * S + M * N + (N - 2 * M) * (N - S) = N * N := by
  grind

/-- Purchase probability: m + (1 - 2 m) s = s - m (2 s - 1). Scaled by N^2. -/
theorem thinned_purchase_probability (N M S : Int) :
    M * N + (N - 2 * M) * S = S * N - M * (2 * S - N) := by
  grind

/-- Target: if a + b >= 2 t and m >= 0 then m b + m a + (1 - 2 m) t >= t, where the last
summand uses the standalone mixture of success t. Scaled by N^2. -/
theorem thinned_policy_meets_target (N M A B T : Int)
    (hM : 0 ≤ M) (hjoint : 2 * T ≤ A + B) :
    T * N ≤ M * (A + B) + (N - 2 * M) * T := by
  have e : M * (A + B) + (N - 2 * M) * T - T * N = M * (A + B - 2 * T) := by
    grind
  have hp : 0 ≤ M * (A + B - 2 * T) := Int.mul_nonneg hM (by omega)
  omega

/-- Available mass: for 0 <= m <= 1/2, s <= 1, c <= 1,
(1 - 2 m) s <= 1 - 2 m and m (5 - c) <= 2 m (4 - c), the latter being
1 - 2 m <= 1 - m/f(c). Scaled by N^2. -/
theorem thinning_feasible (N M S C : Int)
    (hM : 0 ≤ M) (hM2 : 2 * M ≤ N) (hS : S ≤ N) (hC : C ≤ N) :
    (N - 2 * M) * S ≤ (N - 2 * M) * N ∧
    M * (5 * N - C) ≤ 2 * (M * (4 * N - C)) := by
  have e1 : (N - 2 * M) * N - (N - 2 * M) * S = (N - 2 * M) * (N - S) := by
    grind
  have e2 : 2 * (M * (4 * N - C)) - M * (5 * N - C) = M * (3 * N - C) := by
    grind
  have hp1 : 0 ≤ (N - 2 * M) * (N - S) := Int.mul_nonneg (by omega) (by omega)
  have hp2 : 0 ≤ M * (3 * N - C) := Int.mul_nonneg hM (by omega)
  exact ⟨by omega, by omega⟩

/-- If m D = eta, m >= 0 and 7 s D <= 3 d then 7 s eta <= 3 d m, that is
m >= 7 s eta/(3 d) when d > 0. Stated with one extra factor N on both sides. -/
theorem purchase_mass_lower_bound (N M D E S P : Int)
    (hM : 0 ≤ M) (hmD : M * D = E * N) (hD : 7 * (S * D) ≤ 3 * (P * N)) :
    7 * (S * E * N) ≤ 3 * (P * M * N) := by
  have e : M * (3 * (P * N) - 7 * (S * D)) = 3 * (P * M * N) - 7 * (S * (M * D)) := by
    grind
  have e2 : S * (M * D) = S * E * N := by
    rw [hmD]
    exact (Int.mul_assoc S E N).symm
  have hp : 0 ≤ M * (3 * (P * N) - 7 * (S * D)) := Int.mul_nonneg hM (by omega)
  omega

/-- With s = 3/4 - d: 24 d (s - (2 s - 1) 7 s eta/(3 d)) equals
24 d (3/4 + 14 eta/3 - (1 + 14 eta/3) d - 7 eta/(8 d)). Scaled by N^3. -/
theorem purchase_bound_expansion (N P E : Int) :
    6 * (P * ((3 * N - 4 * P) * N)) - 7 * (E * ((3 * N - 4 * P) * (N - 4 * P))) =
      18 * (P * (N * N)) + 112 * (E * (P * N)) - 24 * (P * (P * N)) -
        112 * (E * (P * P)) - 21 * (E * (N * N)) := by
  grind

/-- Arithmetic-geometric inequality without square roots: 4 u w <= (u + w)^2. -/
theorem four_mul_le_add_sq (u w : Int) : 4 * (u * w) ≤ (u + w) * (u + w) := by
  by_cases h : w ≤ u
  · have e : (u + w) * (u + w) - 4 * (u * w) = (u - w) * (u - w) := by
      grind
    have hp : 0 ≤ (u - w) * (u - w) := Int.mul_nonneg (by omega) (by omega)
    omega
  · have e : (u + w) * (u + w) - 4 * (u * w) = (w - u) * (w - u) := by
      grind
    have hp : 0 ≤ (w - u) * (w - u) := Int.mul_nonneg (by omega) (by omega)
    omega

/-- Equality case of the previous inequality. -/
theorem add_sq_eq_four_mul_of_eq (u w : Int) (h : u = w) :
    (u + w) * (u + w) = 4 * (u * w) := by
  subst h
  grind

/-- Bookkeeping for u = 8 P^2 (3 N + 14 E) and w = 21 E N^2. -/
theorem penalty_product_identity (N P E : Int) :
    4 * (8 * (P * P * (3 * N + 14 * E)) * (21 * (E * (N * N)))) =
      672 * (E * (3 * N + 14 * E) * (N * N) * (P * P)) := by
  grind

/-- Squared form of the optimisation over d: for every d = P/N,
((1 + 14 eta/3) d + 7 eta/(8 d))^2 >= (7 eta/2)(1 + 14 eta/3).
Scaled by (24 N^2 P)^2. -/
theorem penalty_sq_lower_bound (N P E : Int) :
    672 * (E * (3 * N + 14 * E) * (N * N) * (P * P)) ≤
      (8 * (P * P * (3 * N + 14 * E)) + 21 * (E * (N * N))) *
        (8 * (P * P * (3 * N + 14 * E)) + 21 * (E * (N * N))) := by
  have h := four_mul_le_add_sq (8 * (P * P * (3 * N + 14 * E))) (21 * (E * (N * N)))
  have e := penalty_product_identity N P E
  omega

/-- Equality holds when (1 + 14 eta/3) d^2 = 7 eta/8, the stationarity condition for d. -/
theorem penalty_sq_equality (N P E : Int)
    (hopt : 8 * (P * P * (3 * N + 14 * E)) = 21 * (E * (N * N))) :
    (8 * (P * P * (3 * N + 14 * E)) + 21 * (E * (N * N))) *
        (8 * (P * P * (3 * N + 14 * E)) + 21 * (E * (N * N))) =
      672 * (E * (3 * N + 14 * E) * (N * N) * (P * P)) := by
  have h := add_sq_eq_four_mul_of_eq
    (8 * (P * P * (3 * N + 14 * E))) (21 * (E * (N * N))) hopt
  have e := penalty_product_identity N P E
  exact h.trans e

/-- For 0 <= eta <= 1/10000 the radicand (7 eta/2)(1 + 14 eta/3) is below 1/16, so the
closed form exceeds 1/2. -/
theorem radicand_lt_sixteenth (N E : Int)
    (hN : 0 < N) (hE : 0 ≤ E) (hsmall : 10000 * E ≤ N) :
    56 * (E * (3 * N + 14 * E)) < 3 * (N * N) := by
  have e1 : E * (N - 14 * E) = 4 * (E * N) - E * (3 * N + 14 * E) := by
    grind
  have e2 : (N - 10000 * E) * N = N * N - 10000 * (E * N) := by
    grind
  have h1 : 0 ≤ E * (N - 14 * E) := Int.mul_nonneg hE (by omega)
  have h2 : 0 ≤ (N - 10000 * E) * N := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 < N * N := Int.mul_pos hN hN
  omega

/-- If d >= 0, d^2 <= 7 eta/8 and eta <= 1/10000 then d < 9/412. This is equivalent to
r = d/(3 (3/4 - d)) < 1/100 and implies d < 1/4. -/
theorem tuned_surplus_admissible (N P E : Int)
    (hN : 0 < N) (hP : 0 ≤ P) (hsmall : 10000 * E ≤ N)
    (hd : 8 * (P * P) ≤ 7 * (E * N)) :
    412 * P < 9 * N := by
  by_cases h : 412 * P < 9 * N
  · exact h
  · have e1 : (412 * P - 9 * N) * (412 * P + 9 * N) =
        169744 * (P * P) - 81 * (N * N) := by
      grind
    have e2 : (N - 10000 * E) * N = N * N - 10000 * (E * N) := by
      grind
    have h1 : 0 ≤ (412 * P - 9 * N) * (412 * P + 9 * N) :=
      Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (N - 10000 * E) * N := Int.mul_nonneg (by omega) (by omega)
    have h3 : 0 < N * N := Int.mul_pos hN hN
    omega

/-! ## Section 4: least favourable prior R. Scaling: r = a/b with 0 < r <= 1/100. -/

/-- Weights times 21 b are 7 b - 132 a, 288 a, 14 b - 156 a on h = 0, 1/4, 1/2.
They are positive and sum to 21 b. Further:
84 b E[h] = 28 b - 24 a, that is E[h] = 1/3 - 2 r/7;
336 b E[h^2] = 56 b - 336 a, that is E[h^2] = 1/6 - r;
designated Y pair miss (1/2, 1/4, 0 by type) averages to 1/6 + 2 r/7;
X-Y pair miss (0, 5/32, 1/4 by type) averages to 1/6 + 2 r/7. -/
theorem least_favourable_prior (a b : Int) (ha : 0 < a) (hr : 100 * a ≤ b) :
    0 < 7 * b - 132 * a ∧
    0 < 288 * a ∧
    0 < 14 * b - 156 * a ∧
    (7 * b - 132 * a) + 288 * a + (14 * b - 156 * a) = 21 * b ∧
    288 * a + 2 * (14 * b - 156 * a) = 28 * b - 24 * a ∧
    288 * a + 4 * (14 * b - 156 * a) = 56 * b - 336 * a ∧
    2 * (7 * b - 132 * a) + 288 * a = 14 * b + 24 * a ∧
    5 * (288 * a) + 8 * (14 * b - 156 * a) = 112 * b + 192 * a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Section 5: quantitative obstruction to refitting. -/

/-- Side conditions for 0 < r <= 1/100 and n >= 100: R(B) = 2/3 - 52 r/7 > 1/2, and
1 - y_n = 1/6 - r - 1/n > 2 Delta = 18 r/7 (scaled by 42 b n). -/
theorem refit_gap_side_conditions (a b n : Int)
    (ha : 0 < a) (hr : 100 * a ≤ b) (hn : 100 ≤ n) :
    21 * b < 2 * (14 * b - 156 * a) ∧
    108 * (a * n) < 7 * (b * n) - 42 * b - 42 * (a * n) := by
  have e1 : (b - 100 * a) * n = b * n - 100 * (a * n) := by
    grind
  have e2 : b * (n - 100) = b * n - 100 * b := by
    grind
  have h1 : 0 ≤ (b - 100 * a) * n := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ b * (n - 100) := Int.mul_nonneg (by omega) (by omega)
  exact ⟨by omega, by omega⟩

/-- Scalar core of the claim S_B(G) <= y + ((1 - y)/Delta)(y - S_R(F)) for a designated
Y refit. Scaling by N: S_B(G) = SB/N, ell = L/N, y = Y/N, deficit y - S_R(F) = Dl/N,
R(B) = Rr/N, kappa = (1 - y)/Delta = K/N. From S_B(G) <= 3/4 + ell, deficit >= R(B) ell,
R(B) >= 1/2, kappa >= 2, y >= 3/4, ell >= 0 and deficit >= 0 it follows that
S_B(G) <= y + kappa * deficit. Scaled by N^2. -/
theorem refit_obstruction_arith (N SB L Y Dl Rr K : Int)
    (hN : 0 ≤ N) (hL : 0 ≤ L) (hDl : 0 ≤ Dl)
    (hSB : 4 * SB ≤ 3 * N + 4 * L)
    (hdef : Rr * L ≤ Dl * N)
    (hR : N ≤ 2 * Rr) (hK : 2 * N ≤ K) (hY : 3 * N ≤ 4 * Y) :
    SB * N ≤ Y * N + K * Dl := by
  have e1 : (3 * N + 4 * L - 4 * SB) * N =
      3 * (N * N) + 4 * (L * N) - 4 * (SB * N) := by
    grind
  have e2 : (2 * Rr - N) * L = 2 * (Rr * L) - L * N := by
    grind
  have e3 : (K - 2 * N) * Dl = K * Dl - 2 * (Dl * N) := by
    grind
  have e4 : (4 * Y - 3 * N) * N = 4 * (Y * N) - 3 * (N * N) := by
    grind
  have h1 : 0 ≤ (3 * N + 4 * L - 4 * SB) * N := Int.mul_nonneg (by omega) hN
  have h2 : 0 ≤ (2 * Rr - N) * L := Int.mul_nonneg (by omega) hL
  have h3 : 0 ≤ (K - 2 * N) * Dl := Int.mul_nonneg (by omega) hDl
  have h4 : 0 ≤ (4 * Y - 3 * N) * N := Int.mul_nonneg (by omega) hN
  omega

/-! ## Section 6: matching the two bounds. -/

/-- With r = a/b, s_r = 1/(4 (1/3 + r)) = 3 b/(4 (b + 3 a)) and Delta = 9 a/(7 b):
7 s_r Delta = 3 (3/4 - s_r), cross-multiplied. -/
theorem delta_matches_stability (a b : Int) :
    (7 * (3 * b) * (9 * a)) * (16 * (b + 3 * a)) =
      (3 * (12 * (b + 3 * a) - 12 * b)) * (4 * (b + 3 * a) * (7 * b)) := by
  grind

/-! ## Section 7: corrected numerics for the provisional n = 20 construction. -/

/-- f(1/2) = 7/9; g(1/2) = 5/6; (9/14)(7/9) = 1/2; (9/14)(17/20 - 5/6) = 3/280.
Each equation is cross-multiplied. -/
theorem section7_numerics :
    ((2 * 4 - 1) * 9 : Int) = 7 * (2 * 5 - 1) ∧
    ((2 + 1) * (2 * 3 - 1) * 6 : Int) = 5 * (2 * (2 * 5 - 1)) ∧
    (9 * 7 * 2 : Int) = 14 * 9 ∧
    (9 * (17 * 6 - 5 * 20) * 280 : Int) = 3 * (14 * (20 * 6)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (first | decide | omega)

/-! ## Finite thinning ledger (Sections 3 and 5).
A ledger lists the deterministic questions of an eligible lottery. All quantities are integers
over a common scale N: lam is the full-lottery mass of the question, p the purchased mass,
dl the R-deficit of its witnessing full decoder, sb the B-success of the refitted decoder. -/

/-- One question of the full lottery together with its thinned purchase. -/
structure Entry where
  lam : Int
  p : Int
  dl : Int
  sb : Int

/-- Total purchased mass, the purchase rate q scaled by N. -/
def purchased : List Entry → Int
  | [] => 0
  | e :: l => e.p + purchased l

/-- Total offered question mass. -/
def offered : List Entry → Int
  | [] => 0
  | e :: l => e.lam + offered l

/-- Unnormalised deficit of the full lottery, scaled by N^2. -/
def deficitMass : List Entry → Int
  | [] => 0
  | e :: l => e.lam * e.dl + deficitMass l

/-- Unnormalised deficit carried by the purchased realisations. -/
def thinnedDeficit : List Entry → Int
  | [] => 0
  | e :: l => e.p * e.dl + thinnedDeficit l

/-- Paid contribution to B-success after refitting, scaled by N^2. -/
def refitSuccess : List Entry → Int
  | [] => 0
  | e :: l => e.p * e.sb + refitSuccess l

/-- One-question step: p <= lam and deficit >= 0 give p dl + T <= lam dl + D. -/
theorem thinning_step (p lam dl T D : Int)
    (hdl : 0 ≤ dl) (hpl : p ≤ lam) (ih : T ≤ D) :
    p * dl + T ≤ lam * dl + D := by
  have e : (lam - p) * dl = lam * dl - p * dl := by
    grind
  have h1 : 0 ≤ (lam - p) * dl := Int.mul_nonneg (by omega) hdl
  omega

/-- Thinning cannot increase the unnormalised sum of nonnegative deficits, for an arbitrary
finite lottery and arbitrary purchase masses p_f <= lambda_f. -/
theorem thinned_deficit_le (l : List Entry)
    (h : ∀ e : Entry, e ∈ l → 0 ≤ e.dl ∧ e.p ≤ e.lam) :
    thinnedDeficit l ≤ deficitMass l := by
  induction l with
  | nil =>
    show (0 : Int) ≤ 0
    omega
  | cons x l ih =>
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have hl := ih (fun e he => h e (List.mem_cons.mpr (Or.inr he)))
    show x.p * x.dl + thinnedDeficit l ≤ x.lam * x.dl + deficitMass l
    exact thinning_step x.p x.lam x.dl (thinnedDeficit l) (deficitMass l) hx.1 hx.2 hl

/-- One-question step of the aggregation of the Section 5 claim. -/
theorem refit_step (N Y K p lam dl sb P D R : Int)
    (hK : 0 ≤ K) (hp : 0 ≤ p) (hpl : p ≤ lam) (hdl : 0 ≤ dl)
    (hsb : sb * N ≤ Y * N + K * dl)
    (ih : R * N ≤ Y * N * P + K * D) :
    (p * sb + R) * N ≤ Y * N * (p + P) + K * (lam * dl + D) := by
  have e : Y * N * (p + P) + K * (lam * dl + D) - (p * sb + R) * N =
      (Y * N * P + K * D - R * N) + p * (Y * N + K * dl - sb * N) +
        K * ((lam - p) * dl) := by
    grind
  have h1 : 0 ≤ p * (Y * N + K * dl - sb * N) := Int.mul_nonneg hp (by omega)
  have h2 : 0 ≤ K * ((lam - p) * dl) :=
    Int.mul_nonneg hK (Int.mul_nonneg (by omega) hdl)
  omega

/-- Aggregation under arbitrary thinning: if every question satisfies
S_B(G) <= y + kappa * deficit and 0 <= p_f <= lambda_f, then the paid B-success is at most
q y + kappa * (full-lottery deficit). Scaled by N^3. -/
theorem refit_aggregate (N Y K : Int) (l : List Entry) (hK : 0 ≤ K)
    (h : ∀ e : Entry, e ∈ l →
      0 ≤ e.p ∧ e.p ≤ e.lam ∧ 0 ≤ e.dl ∧ e.sb * N ≤ Y * N + K * e.dl) :
    refitSuccess l * N ≤ Y * N * purchased l + K * deficitMass l := by
  induction l with
  | nil =>
    show (0 : Int) * N ≤ Y * N * 0 + K * 0
    omega
  | cons x l ih =>
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have hl := ih (fun e he => h e (List.mem_cons.mpr (Or.inr he)))
    show (x.p * x.sb + refitSuccess l) * N ≤
      Y * N * (x.p + purchased l) + K * (x.lam * x.dl + deficitMass l)
    exact refit_step N Y K x.p x.lam x.dl x.sb (purchased l) (deficitMass l)
      (refitSuccess l) hK hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hl

/-- The three decoder cases of Section 5 for one question, giving
S_B(G) <= y + kappa * deficit. Case one: the witnessing range is outside the two exceptional
categories, so kappa * deficit >= 1 - y. Case two: the refit is not a designated Y pair, so
S_B(G) <= y. Case three: designated Y refit with error mass ell, by refit_obstruction_arith. -/
theorem refit_entry_bound (N Y K Rr sb dl : Int)
    (hN : 0 ≤ N) (hK : 2 * N ≤ K) (hR : N ≤ 2 * Rr) (hY : 3 * N ≤ 4 * Y) (hdl : 0 ≤ dl)
    (hcase : (sb ≤ N ∧ (N - Y) * N ≤ K * dl) ∨ sb ≤ Y ∨
      ∃ L : Int, 0 ≤ L ∧ 4 * sb ≤ 3 * N + 4 * L ∧ Rr * L ≤ dl * N) :
    sb * N ≤ Y * N + K * dl := by
  rcases hcase with ⟨ha1, ha2⟩ | hb | ⟨L, hL, hSB, hdef⟩
  · have e1 : (N - sb) * N = N * N - sb * N := by
      grind
    have e2 : (N - Y) * N = N * N - Y * N := by
      grind
    have h1 : 0 ≤ (N - sb) * N := Int.mul_nonneg (by omega) hN
    omega
  · have e1 : (Y - sb) * N = Y * N - sb * N := by
      grind
    have h1 : 0 ≤ (Y - sb) * N := Int.mul_nonneg (by omega) hN
    have h2 : 0 ≤ K * dl := Int.mul_nonneg (by omega) hdl
    omega
  · exact refit_obstruction_arith N sb L Y dl Rr K hN hL hdl hSB hdef hR hK hY

/-- Scalar closing step: paid success <= q y + kappa * deficit, deficit <= eta, unpaid
B-success <= (1 - q)/2 and target 3/4 give 3/4 <= (1 - q)/2 + q y + kappa eta.
Scaled by 4 N^3. -/
theorem refit_rate_arith (N Y K E U Q RS DM : Int)
    (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hagg : RS * N ≤ Y * N * Q + K * DM)
    (heta : DM ≤ E * N)
    (hU : 2 * U ≤ (N - Q) * N)
    (ht : 3 * (N * N) ≤ 4 * (U + RS)) :
    3 * (N * N * N) ≤
      2 * ((N - Q) * (N * N)) + 4 * (Y * N * Q) + 4 * (K * (E * N)) := by
  have e1 : K * (E * N - DM) = K * (E * N) - K * DM := by
    grind
  have e2 : (4 * (U + RS) - 3 * (N * N)) * N =
      4 * (U * N) + 4 * (RS * N) - 3 * (N * N * N) := by
    grind
  have e3 : ((N - Q) * N - 2 * U) * N = (N - Q) * (N * N) - 2 * (U * N) := by
    grind
  have h1 : 0 ≤ K * (E * N - DM) := Int.mul_nonneg hK (by omega)
  have h2 : 0 ≤ (4 * (U + RS) - 3 * (N * N)) * N := Int.mul_nonneg (by omega) hN
  have h3 : 0 ≤ ((N - Q) * N - 2 * U) * N := Int.mul_nonneg (by omega) hN
  omega

/-- Section 5 finite lower bound for an arbitrary finite eligible lottery and arbitrary
thinning. Hypotheses: every question has 0 <= p_f <= lambda_f, a nonnegative witness deficit
and one of the three decoder cases; the deficits average to at most eta over the full
lottery; unpaid B-success is at most (1 - q)/2; the policy attains 3/4 under B.
Conclusion: 3/4 <= (1 - q)/2 + q y + kappa eta, with q the purchased mass. Scaled by 4 N^3. -/
theorem refit_rate_lower_bound (N Y K Rr E U : Int) (l : List Entry)
    (hN : 0 ≤ N) (hK : 2 * N ≤ K) (hR : N ≤ 2 * Rr) (hY : 3 * N ≤ 4 * Y)
    (h : ∀ e : Entry, e ∈ l →
      0 ≤ e.p ∧ e.p ≤ e.lam ∧ 0 ≤ e.dl ∧
        ((e.sb ≤ N ∧ (N - Y) * N ≤ K * e.dl) ∨ e.sb ≤ Y ∨
          ∃ L : Int, 0 ≤ L ∧ 4 * e.sb ≤ 3 * N + 4 * L ∧ Rr * L ≤ e.dl * N))
    (heta : deficitMass l ≤ E * N)
    (hU : 2 * U ≤ (N - purchased l) * N)
    (ht : 3 * (N * N) ≤ 4 * (U + refitSuccess l)) :
    3 * (N * N * N) ≤
      2 * ((N - purchased l) * (N * N)) + 4 * (Y * N * purchased l) +
        4 * (K * (E * N)) := by
  have h' : ∀ e : Entry, e ∈ l →
      0 ≤ e.p ∧ e.p ≤ e.lam ∧ 0 ≤ e.dl ∧ e.sb * N ≤ Y * N + K * e.dl := by
    intro e he
    have hc := h e he
    exact ⟨hc.1, hc.2.1, hc.2.2.1,
      refit_entry_bound N Y K Rr e.sb e.dl hN hK hR hY hc.2.2.1 hc.2.2.2⟩
  have hagg := refit_aggregate N Y K l (by omega) h'
  exact refit_rate_arith N Y K E U (purchased l) (refitSuccess l) (deficitMass l)
    hN (by omega) hagg heta hU ht

/-- Section 3, per-question capacity: buying a fraction R/N in [0, 1] of a question of mass
lam >= 0 gives a purchase mass p with 0 <= p <= lam. -/
theorem proportional_thinning_capacity (N R p lam : Int)
    (hN : 0 < N) (hR : 0 ≤ R) (hRN : R ≤ N) (hlam : 0 ≤ lam)
    (hp : p * N = R * lam) :
    0 ≤ p ∧ p ≤ lam := by
  have h1 : 0 ≤ R * lam := Int.mul_nonneg hR hlam
  have h2 : 0 ≤ (N - R) * lam := Int.mul_nonneg (by omega) hlam
  have e2 : (N - R) * lam = lam * N - R * lam := by
    grind
  refine ⟨?_, ?_⟩
  · by_cases h : 0 ≤ p
    · exact h
    · have h3 : 0 ≤ (-1 - p) * N := Int.mul_nonneg (by omega) (by omega)
      have e3 : (-1 - p) * N = -N - p * N := by
        grind
      omega
  · by_cases h : p ≤ lam
    · exact h
    · have h3 : 0 ≤ (p - lam - 1) * N := Int.mul_nonneg (by omega) (by omega)
      have e3 : (p - lam - 1) * N = p * N - lam * N - N := by
        grind
      omega

/-- One-question step for the purchased total of a proportionally thinned component. -/
theorem proportional_step (N R p lam P O : Int)
    (hp : p * N = R * lam) (ih : P * N = R * O) :
    (p + P) * N = R * (lam + O) := by
  have e1 : (p + P) * N = p * N + P * N := by
    grind
  have e2 : R * (lam + O) = R * lam + R * O := by
    grind
  omega

/-- Section 3: a component thinned at the common fraction R/N has purchased mass R/N times
its offered mass, for any finite list of questions. -/
theorem proportional_thinning_total (N R : Int) (l : List Entry)
    (h : ∀ e : Entry, e ∈ l → e.p * N = R * e.lam) :
    purchased l * N = R * offered l := by
  induction l with
  | nil =>
    show (0 : Int) * N = R * 0
    omega
  | cons x l ih =>
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have hl := ih (fun e he => h e (List.mem_cons.mpr (Or.inr he)))
    show (x.p + purchased l) * N = R * (x.lam + offered l)
    exact proportional_step N R x.p x.lam (purchased l) (offered l) hx hl

/-! ## Real-valued plan model for refitted policies (Sections 3 and 5).
A refitted policy is a finite family of deterministic plans with nonnegative real weights
summing to one. Plan i carries a binary question ask i, a witnessing full-purchase decoder
full i, a purchase bit buy i, a refitted decoder decode i and an unpaid action free i. The
question lottery is the marginal of the weights on questions. Arbitrary couplings of the five
components are allowed; no independence is assumed. -/

/-- Conditional reduction when the condition holds. This local form and the next four lemmas keep
the proofs below independent of library names that the pinned toolchain deprecates or may rename. -/
theorem if_pos {c : Prop} {inst : Decidable c} (hc : c) {T : Type} {t e : T} :
    (if c then t else e) = t := by
  first
    | simp [hc]
    | exact ite_eq_left hc

/-- Conditional reduction when the condition fails. -/
theorem if_neg {c : Prop} {inst : Decidable c} (hc : ¬ c) {T : Type} {t e : T} :
    (if c then t else e) = e := by
  first
    | simp [hc]
    | exact ite_eq_right hc

theorem eq_false_of_ne_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · exact (h rfl).elim

theorem mul_neg_of_neg_of_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have h := mul_pos (sub_pos.mpr ha) hb
  linarith

theorem mul_neg_of_pos_of_neg {a b : ℝ} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := mul_pos ha (sub_pos.mpr hb)
  linarith

/-- A weighted average dominates any uniform lower bound. Same averaging principle as
worstBound in AI-MathPhys/MemDyn,
https://github.com/AI-MathPhys/MemDyn/blob/514ff419c58018c9862cde6e39a63e25869184ab/lean/MemDyn/Design.lean#L54
proved here directly. -/
theorem prior_average_ge {H : Type} [Fintype H] (pr v : H → ℝ)
    (hpr : ∀ h, 0 ≤ pr h) (total : ∑ h, pr h = 1) (c : ℝ) (hv : ∀ h, c ≤ v h) :
    c ≤ ∑ h, pr h * v h := by
  have hb : ∀ h, pr h * c ≤ pr h * v h := by
    intro h
    exact mul_le_mul_of_nonneg_left (hv h) (hpr h)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun h _ => hb h)
  have e : ∑ h, pr h * c = c := by
    rw [← Finset.sum_mul, total, one_mul]
  linarith

/-- Interchange of the prior average over states with the average over plans. -/
theorem sum_interchange {I H : Type} [Fintype I] [Fintype H]
    (w : I → ℝ) (pr : H → ℝ) (v : I → H → ℝ) :
    ∑ h, pr h * ∑ i, w i * v i h = ∑ i, w i * ∑ h, pr h * v i h := by
  have e1 : ∑ h, pr h * ∑ i, w i * v i h = ∑ h, ∑ i, w i * (pr h * v i h) := by
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm (pr h) (w i) (v i h)
  have e2 : ∑ i, w i * ∑ h, pr h * v i h = ∑ i, ∑ h, w i * (pr h * v i h) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  rw [e1, e2]
  exact Finset.sum_comm

/-- The average deficit below y of a normalized family equals y minus the average. -/
theorem weighted_deficit {I : Type} [Fintype I] (w s : I → ℝ)
    (total : ∑ i, w i = 1) (y : ℝ) :
    ∑ i, w i * (y - s i) = y - ∑ i, w i * s i := by
  have e1 : ∑ i, (w i * (y - s i) + w i * s i) = ∑ i, w i * y := by
    apply Finset.sum_congr rfl
    intro i _
    first
      | linarith
      | grind
  have e2 : ∑ i, w i * y = y := by
    rw [← Finset.sum_mul, total, one_mul]
  have e3 : ∑ i, (w i * (y - s i) + w i * s i) = y := by
    rw [e1]
    exact e2
  rw [Finset.sum_add_distrib] at e3
  linarith

/-- Plan-level aggregation under arbitrary thinning. Unpaid plans are capped by x, paid plans
by y plus kappa times their own nonnegative deficit. The deficits of unpurchased plans only
enlarge the right side, which is the statement that thinning cannot increase the
unnormalised deficit sum. Reduces to CalibrationDecision.dual_bound. -/
theorem plan_sum_bound {I : Type} [Fintype I] (w v d : I → ℝ) (buy : I → Bool)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (x y kappa : ℝ) (hkappa : 0 ≤ kappa)
    (hd : ∀ i, 0 ≤ d i)
    (capU : ∀ i, buy i = false → v i ≤ x)
    (capP : ∀ i, buy i = true → v i ≤ y + kappa * d i) :
    ∑ i, w i * v i ≤
      (1 - CalibrationDecision.mass w buy) * x + CalibrationDecision.mass w buy * y +
        kappa * ∑ i, w i * d i := by
  have cap : ∀ i, v i - kappa * d i ≤ if buy i then y else x := by
    intro i
    have hkd : 0 ≤ kappa * d i := mul_nonneg hkappa (hd i)
    by_cases hb : buy i = true
    · rw [if_pos hb]
      have h1 := capP i hb
      linarith
    · rw [if_neg hb]
      have h1 := capU i (eq_false_of_ne_true hb)
      linarith
  have upper : ∑ i, w i * (v i - kappa * d i) ≤
      (1 - CalibrationDecision.mass w buy) * x + CalibrationDecision.mass w buy * y :=
    CalibrationDecision.dual_bound w (fun i => v i - kappa * d i) buy hw total x y cap
  have e : ∑ i, w i * v i =
      ∑ i, w i * (v i - kappa * d i) + kappa * ∑ i, w i * d i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    first
      | linarith
      | grind
  linarith

/-- Section 5 aggregate rate inequality for an arbitrary finite plan-represented refitted
policy, with real weights. Hypotheses: statewise eligibility of the full-purchase lottery
(success at least y - eta in every state), statewise target success t of the refitted policy,
the singleton bound x under the prior beta, the coverage bound y under the prior rho for every
witnessing decoder, and the shared-question decoder bound for every purchased plan.
Conclusion: t <= (1 - q) x + q y + kappa eta, where q is the purchase probability. -/
theorem refit_plan_rate_bound {I H A : Type} [Fintype I] [Fintype H]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A)
    (full decode : I → Bool → A) (score : H → A → ℝ)
    (rho beta : H → ℝ) (hrho : ∀ h, 0 ≤ rho h) (rho_total : ∑ h, rho h = 1)
    (hbeta : ∀ h, 0 ≤ beta h) (beta_total : ∑ h, beta h = 1)
    (x y t eta kappa : ℝ) (hkappa : 0 ≤ kappa)
    (eligible : ∀ h, y - eta ≤ ∑ i, w i * score h (full i (ask i h)))
    (target : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode (score h) h)
    (hsingle : ∀ a, ∑ h, beta h * score h a ≤ x)
    (coverage : ∀ i, ∑ h, rho h * score h (full i (ask i h)) ≤ y)
    (obstruction : ∀ i, buy i = true →
      ∑ h, beta h * score h (decode i (ask i h)) ≤
        y + kappa * (y - ∑ h, rho h * score h (full i (ask i h)))) :
    t ≤ (1 - CalibrationDecision.mass w buy) * x + CalibrationDecision.mass w buy * y +
      kappa * eta := by
  have hd : ∀ i, 0 ≤ y - ∑ h, rho h * score h (full i (ask i h)) := by
    intro i
    have hc := coverage i
    linarith
  have capU : ∀ i, buy i = false →
      ∑ h, beta h * score h (CalibrationDecision.action buy ask free decode i h) ≤ x := by
    intro i hb
    have hact : ∀ h, CalibrationDecision.action buy ask free decode i h = free i := by
      intro h
      simp [CalibrationDecision.action, hb]
    simp only [hact]
    exact hsingle (free i)
  have capP : ∀ i, buy i = true →
      ∑ h, beta h * score h (CalibrationDecision.action buy ask free decode i h) ≤
        y + kappa * (y - ∑ h, rho h * score h (full i (ask i h))) := by
    intro i hb
    have hact : ∀ h, CalibrationDecision.action buy ask free decode i h =
        decode i (ask i h) := by
      intro h
      simp [CalibrationDecision.action, hb]
    simp only [hact]
    exact obstruction i hb
  have h1 : t ≤ ∑ h, beta h * CalibrationDecision.success w buy ask free decode (score h) h :=
    prior_average_ge beta
      (fun h => CalibrationDecision.success w buy ask free decode (score h) h)
      hbeta beta_total t target
  have h2 : ∑ h, beta h * CalibrationDecision.success w buy ask free decode (score h) h =
      ∑ i, w i * ∑ h, beta h * score h (CalibrationDecision.action buy ask free decode i h) :=
    sum_interchange w beta
      (fun i h => score h (CalibrationDecision.action buy ask free decode i h))
  have h3 : ∑ i, w i * ∑ h, beta h * score h (CalibrationDecision.action buy ask free decode i h) ≤
      (1 - CalibrationDecision.mass w buy) * x + CalibrationDecision.mass w buy * y +
        kappa * ∑ i, w i * (y - ∑ h, rho h * score h (full i (ask i h))) :=
    plan_sum_bound w
      (fun i => ∑ h, beta h * score h (CalibrationDecision.action buy ask free decode i h))
      (fun i => y - ∑ h, rho h * score h (full i (ask i h)))
      buy hw total x y kappa hkappa hd capU capP
  have h4 : ∑ i, w i * (y - ∑ h, rho h * score h (full i (ask i h))) =
      y - ∑ i, w i * ∑ h, rho h * score h (full i (ask i h)) :=
    weighted_deficit w (fun i => ∑ h, rho h * score h (full i (ask i h))) total y
  have h5 : ∑ h, rho h * ∑ i, w i * score h (full i (ask i h)) =
      ∑ i, w i * ∑ h, rho h * score h (full i (ask i h)) :=
    sum_interchange w rho (fun i h => score h (full i (ask i h)))
  have h6 : y - eta ≤ ∑ h, rho h * ∑ i, w i * score h (full i (ask i h)) :=
    prior_average_ge rho (fun h => ∑ i, w i * score h (full i (ask i h)))
      hrho rho_total (y - eta) eligible
  have h7 : ∑ i, w i * (y - ∑ h, rho h * score h (full i (ask i h))) ≤ eta := by
    linarith
  have h8 : kappa * ∑ i, w i * (y - ∑ h, rho h * score h (full i (ask i h))) ≤ kappa * eta :=
    mul_le_mul_of_nonneg_left h7 hkappa
  linarith

/-- Real-valued form of the three decoder cases of Section 5 for one purchased plan, with
sb the B-success of the refitted decoder, dl the R-deficit of the witnessing decoder and
rb the R-mass of B. Each case gives sb <= y + kappa dl. -/
theorem refit_case_obstruction (y kappa rb sb dl : ℝ)
    (hkappa : 2 ≤ kappa) (hrb : 1 / 2 ≤ rb) (hy : 3 / 4 ≤ y) (hdl : 0 ≤ dl)
    (hcase : (sb ≤ 1 ∧ 1 - y ≤ kappa * dl) ∨ sb ≤ y ∨
      ∃ l : ℝ, 0 ≤ l ∧ sb ≤ 3 / 4 + l ∧ rb * l ≤ dl) :
    sb ≤ y + kappa * dl := by
  rcases hcase with ⟨h1, h2⟩ | h3 | ⟨l, hl, hsb, hdef⟩
  · linarith
  · have hk : 0 ≤ kappa * dl := mul_nonneg (by linarith) hdl
    linarith
  · have h4 : 0 ≤ (rb - 1 / 2) * l := mul_nonneg (by linarith) hl
    have h5 : 0 ≤ (kappa - 2) * dl := mul_nonneg (by linarith) hdl
    linarith

/-- The aggregate rate inequality at x = 1/2 and t = 3/4 with the shared-question premise
stated through the three decoder cases of Section 5. -/
theorem refit_plan_rate_bound_cases {I H A : Type} [Fintype I] [Fintype H]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A)
    (full decode : I → Bool → A) (score : H → A → ℝ)
    (rho beta : H → ℝ) (hrho : ∀ h, 0 ≤ rho h) (rho_total : ∑ h, rho h = 1)
    (hbeta : ∀ h, 0 ≤ beta h) (beta_total : ∑ h, beta h = 1)
    (y eta kappa rb : ℝ) (hkappa : 2 ≤ kappa) (hrb : 1 / 2 ≤ rb) (hy : 3 / 4 ≤ y)
    (eligible : ∀ h, y - eta ≤ ∑ i, w i * score h (full i (ask i h)))
    (target : ∀ h, 3 / 4 ≤ CalibrationDecision.success w buy ask free decode (score h) h)
    (hsingle : ∀ a, ∑ h, beta h * score h a ≤ 1 / 2)
    (coverage : ∀ i, ∑ h, rho h * score h (full i (ask i h)) ≤ y)
    (cases3 : ∀ i, buy i = true →
      ((∑ h, beta h * score h (decode i (ask i h)) ≤ 1 ∧
          1 - y ≤ kappa * (y - ∑ h, rho h * score h (full i (ask i h)))) ∨
        (∑ h, beta h * score h (decode i (ask i h)) ≤ y) ∨
        ∃ l : ℝ, 0 ≤ l ∧ (∑ h, beta h * score h (decode i (ask i h)) ≤ 3 / 4 + l) ∧
          rb * l ≤ y - ∑ h, rho h * score h (full i (ask i h)))) :
    3 / 4 ≤ (1 - CalibrationDecision.mass w buy) * (1 / 2) +
      CalibrationDecision.mass w buy * y + kappa * eta := by
  have hobs : ∀ i, buy i = true →
      ∑ h, beta h * score h (decode i (ask i h)) ≤
        y + kappa * (y - ∑ h, rho h * score h (full i (ask i h))) := by
    intro i hb
    exact refit_case_obstruction y kappa rb _ _ hkappa hrb hy
      (sub_nonneg.mpr (coverage i)) (cases3 i hb)
  exact refit_plan_rate_bound w hw total buy ask free full decode score rho beta
    hrho rho_total hbeta beta_total (1 / 2) y (3 / 4) eta kappa (by linarith)
    eligible target hsingle coverage hobs

/-- Rearrangement of the finite bound, division free: with 4 s (y - 1/2) = 1 and s >= 0,
3/4 <= (1 - q)/2 + q y + (1 - y) e gives q >= s - (2 s - 1) e. Uses 4 s (1 - y) = 2 s - 1. -/
theorem refit_rate_rearranged_core (q y s e : ℝ) (hs0 : 0 ≤ s)
    (hs : 4 * s * (y - 1 / 2) = 1)
    (h : 3 / 4 ≤ (1 - q) * (1 / 2) + q * y + (1 - y) * e) :
    s - (2 * s - 1) * e ≤ q := by
  have h1 : 0 ≤ 4 * s * ((1 - q) * (1 / 2) + q * y + (1 - y) * e - 3 / 4) :=
    mul_nonneg (by linarith) (by linarith)
  have e1 : 4 * s * ((1 - q) * (1 / 2) + q * y + (1 - y) * e - 3 / 4) =
      q * (4 * s * (y - 1 / 2)) - s + (2 * s - 4 * s * (y - 1 / 2)) * e := by
    first
      | linarith
      | grind
  have h2 : q * (4 * s * (y - 1 / 2)) = q := by
    rw [hs, mul_one]
  have h3 : (2 * s - 4 * s * (y - 1 / 2)) * e = (2 * s - 1) * e := by
    rw [hs]
  linarith

/-- Section 5 rearranged rate bound: q >= s - (2 s - 1) eta/Delta with s = 1/(4 (y - 1/2)). -/
theorem refit_rate_rearranged (q y eta delta : ℝ) (hy : 1 / 2 < y)
    (h : 3 / 4 ≤ (1 - q) * (1 / 2) + q * y + (1 - y) / delta * eta) :
    1 / (4 * (y - 1 / 2)) - (2 * (1 / (4 * (y - 1 / 2))) - 1) * (eta / delta) ≤ q := by
  have hpos : 0 < 4 * (y - 1 / 2) := by linarith
  have hne : 4 * (y - 1 / 2) ≠ 0 := hpos.ne'
  have hs0 : (0 : ℝ) ≤ 1 / (4 * (y - 1 / 2)) := div_nonneg zero_le_one (le_of_lt hpos)
  have hc : 1 / (4 * (y - 1 / 2)) * (4 * (y - 1 / 2)) = 1 := by
    first
      | exact one_div_mul_cancel hne
      | (rw [one_div]; exact inv_mul_cancel₀ hne)
      | exact div_mul_cancel₀ 1 hne
      | grind
  have e1 : ∀ a b : ℝ, 4 * a * b = a * (4 * b) := by
    intro a b
    first
      | linarith
      | (rw [mul_comm 4 a, mul_assoc])
      | grind
  have hs : 4 * (1 / (4 * (y - 1 / 2))) * (y - 1 / 2) = 1 :=
    (e1 (1 / (4 * (y - 1 / 2))) (y - 1 / 2)).trans hc
  have e2 : (1 - y) / delta * eta = (1 - y) * (eta / delta) := by
    first
      | (rw [div_mul_eq_mul_div, mul_div_assoc])
      | grind
      | (simp only [div_eq_mul_inv]; linarith)
  rw [e2] at h
  exact refit_rate_rearranged_core q y (1 / (4 * (y - 1 / 2))) (eta / delta) hs0 hs h

/-- Section 5 purchase-rate lower bound for every plan-represented refitted policy:
q >= s - (2 s - 1) eta/Delta with s = 1/(4 (y - 1/2)), from statewise eligibility, statewise
target 3/4, the singleton bound 1/2 under beta, the coverage bound y under rho and the
shared-question decoder bound with kappa = (1 - y)/Delta. -/
theorem refit_plan_purchase_lower_bound {I H A : Type} [Fintype I] [Fintype H]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A)
    (full decode : I → Bool → A) (score : H → A → ℝ)
    (rho beta : H → ℝ) (hrho : ∀ h, 0 ≤ rho h) (rho_total : ∑ h, rho h = 1)
    (hbeta : ∀ h, 0 ≤ beta h) (beta_total : ∑ h, beta h = 1)
    (y eta delta : ℝ) (hy : 1 / 2 < y) (hy1 : y ≤ 1) (hdelta : 0 < delta)
    (eligible : ∀ h, y - eta ≤ ∑ i, w i * score h (full i (ask i h)))
    (target : ∀ h, 3 / 4 ≤ CalibrationDecision.success w buy ask free decode (score h) h)
    (hsingle : ∀ a, ∑ h, beta h * score h a ≤ 1 / 2)
    (coverage : ∀ i, ∑ h, rho h * score h (full i (ask i h)) ≤ y)
    (obstruction : ∀ i, buy i = true →
      ∑ h, beta h * score h (decode i (ask i h)) ≤
        y + (1 - y) / delta * (y - ∑ h, rho h * score h (full i (ask i h)))) :
    1 / (4 * (y - 1 / 2)) - (2 * (1 / (4 * (y - 1 / 2))) - 1) * (eta / delta) ≤
      CalibrationDecision.mass w buy := by
  have hk : 0 ≤ (1 - y) / delta := div_nonneg (by linarith) (le_of_lt hdelta)
  have hb : 3 / 4 ≤ (1 - CalibrationDecision.mass w buy) * (1 / 2) +
      CalibrationDecision.mass w buy * y + (1 - y) / delta * eta :=
    refit_plan_rate_bound w hw total buy ask free full decode score rho beta
      hrho rho_total hbeta beta_total (1 / 2) y (3 / 4) eta ((1 - y) / delta) hk
      eligible target hsingle coverage obstruction
  exact refit_rate_rearranged (CalibrationDecision.mass w buy) y eta delta hy hb

/-! ## Projection of a plan family onto a question lottery with thinning.
The label lab i is the question of plan i (any finite label type with decidable equality). -/

/-- A point indicator sums to its value. -/
theorem indicator_sum {Q : Type} [Fintype Q] [DecidableEq Q] (a : Q) (c : ℝ) :
    ∑ f, (if a = f then c else 0) = c := by
  first
    | exact (by simp)
    | exact (Finset.sum_ite_eq Finset.univ a (fun _ => c)).trans (if_pos (Finset.mem_univ a))

/-- Lottery mass of question f: total weight of the plans asking f. -/
noncomputable def questionMass {I Q : Type} [Fintype I] [DecidableEq Q]
    (w : I → ℝ) (lab : I → Q) (f : Q) : ℝ :=
  ∑ i, if lab i = f then w i else 0

/-- Purchased mass of question f: total weight of the plans asking f and buying. -/
noncomputable def questionPurchase {I Q : Type} [Fintype I] [DecidableEq Q]
    (w : I → ℝ) (buy : I → Bool) (lab : I → Q) (f : Q) : ℝ :=
  ∑ i, if lab i = f then (if buy i then w i else 0) else 0

/-- Available question mass under thinning: 0 <= p_f <= lambda_f for every question, for an
arbitrary coupling of purchase bits with questions. -/
theorem question_purchase_capacity {I Q : Type} [Fintype I] [DecidableEq Q]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (buy : I → Bool) (lab : I → Q) (f : Q) :
    0 ≤ questionPurchase w buy lab f ∧
      questionPurchase w buy lab f ≤ questionMass w lab f := by
  have hpt : ∀ i, 0 ≤ (if buy i then w i else 0) ∧ (if buy i then w i else 0) ≤ w i := by
    intro i
    by_cases hb : buy i = true
    · rw [if_pos hb]
      exact ⟨hw i, le_refl _⟩
    · rw [if_neg hb]
      exact ⟨le_refl _, hw i⟩
  unfold questionPurchase questionMass
  refine ⟨?_, ?_⟩
  · apply Finset.sum_nonneg
    intro i _
    by_cases h1 : lab i = f
    · rw [if_pos h1]
      exact (hpt i).1
    · simp [h1]
  · apply Finset.sum_le_sum
    intro i _
    by_cases h1 : lab i = f
    · rw [if_pos h1, if_pos h1]
      exact (hpt i).2
    · simp [h1]

/-- The projected question masses have the same total as the plan weights, so they form a
lottery when the weights are normalized. -/
theorem question_lottery_total {I Q : Type} [Fintype I] [Fintype Q] [DecidableEq Q]
    (w : I → ℝ) (lab : I → Q) :
    ∑ f, questionMass w lab f = ∑ i, w i := by
  unfold questionMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact indicator_sum (lab i) (w i)

/-- The projected purchase masses sum to the purchase probability of the plan family. -/
theorem question_purchase_total {I Q : Type} [Fintype I] [Fintype Q] [DecidableEq Q]
    (w : I → ℝ) (buy : I → Bool) (lab : I → Q) :
    ∑ f, questionPurchase w buy lab f = CalibrationDecision.mass w buy := by
  unfold questionPurchase CalibrationDecision.mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact indicator_sum (lab i) (if buy i then w i else 0)

/-! ## Binary problems and the shared-question obstruction (Section 5).
A state h accepts action a when acc h a is true. A decoder F has endpoints F true and F false.
The question ask is an arbitrary deterministic binary function of the state. -/

/-- Success indicator of an action in a state. -/
noncomputable def hit {H A : Type} (acc : H → A → Bool) (h : H) (a : A) : ℝ :=
  if acc h a then 1 else 0

/-- Indicator that at least one endpoint of a decoder is acceptable. -/
noncomputable def pairCover {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H) : ℝ :=
  if acc h (F true) || acc h (F false) then 1 else 0

/-- The event that exactly one endpoint of a decoder is acceptable. -/
def splitEvent {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H) : Bool :=
  (acc h (F true) && !acc h (F false)) || ((!acc h (F true)) && acc h (F false))

theorem hit_of_true {H A : Type} (acc : H → A → Bool) (h : H) (a : A)
    (hb : acc h a = true) : hit acc h a = 1 := by
  unfold hit
  exact if_pos hb

theorem hit_of_false {H A : Type} (acc : H → A → Bool) (h : H) (a : A)
    (hb : acc h a = false) : hit acc h a = 0 := by
  unfold hit
  simp [hb]

theorem hit_nonneg {H A : Type} (acc : H → A → Bool) (h : H) (a : A) :
    0 ≤ hit acc h a := by
  by_cases hb : acc h a = true
  · have e := hit_of_true acc h a hb
    linarith
  · have e := hit_of_false acc h a (eq_false_of_ne_true hb)
    linarith

theorem hit_le_one {H A : Type} (acc : H → A → Bool) (h : H) (a : A) :
    hit acc h a ≤ 1 := by
  by_cases hb : acc h a = true
  · have e := hit_of_true acc h a hb
    linarith
  · have e := hit_of_false acc h a (eq_false_of_ne_true hb)
    linarith

theorem pairCover_of_true {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H)
    (hb : (acc h (F true) || acc h (F false)) = true) : pairCover acc F h = 1 := by
  unfold pairCover
  exact if_pos hb

theorem pairCover_nonneg {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H) :
    0 ≤ pairCover acc F h := by
  by_cases hb : (acc h (F true) || acc h (F false)) = true
  · have e := pairCover_of_true acc F h hb
    linarith
  · have e : pairCover acc F h = 0 := by
      unfold pairCover
      exact if_neg hb
    linarith

/-- Whatever the answer, a decoder succeeds only when its range covers the state. -/
theorem hit_le_pairCover {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H) (b : Bool) :
    hit acc h (F b) ≤ pairCover acc F h := by
  by_cases hb : acc h (F b) = true
  · have hor : (acc h (F true) || acc h (F false)) = true := by
      cases b
      · simp [hb]
      · simp [hb]
    have e1 := hit_le_one acc h (F b)
    have e2 := pairCover_of_true acc F h hor
    linarith
  · have e1 := hit_of_false acc h (F b) (eq_false_of_ne_true hb)
    have e2 := pairCover_nonneg acc F h
    linarith

theorem bool_split_cover (u v : Bool) :
    ((u && !v) || ((!u) && v)) = true → (u || v) = true := by
  cases u <;> cases v <;> decide

theorem bool_split_false (u v : Bool) :
    ((u && !v) || ((!u) && v)) = true → false ≠ u → v = false := by
  cases u <;> cases v <;> decide

theorem bool_split_true (u v : Bool) :
    ((u && !v) || ((!u) && v)) = true → true ≠ u → u = false := by
  cases u <;> cases v <;> decide

theorem split_covers {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H)
    (hs : splitEvent acc F h = true) : pairCover acc F h = 1 := by
  unfold splitEvent at hs
  exact pairCover_of_true acc F h (bool_split_cover (acc h (F true)) (acc h (F false)) hs)

/-- On the split event the witnessing decoder succeeds only if the answer equals
acc h (F true); any other answer returns the rejected endpoint. -/
theorem split_required {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H) (w : Bool)
    (hs : splitEvent acc F h = true) (hw : w ≠ acc h (F true)) : acc h (F w) = false := by
  unfold splitEvent at hs
  cases w
  · exact bool_split_false (acc h (F true)) (acc h (F false)) hs hw
  · exact bool_split_true (acc h (F true)) (acc h (F false)) hs hw

/-- Success under a prior is bounded by range coverage under the same prior. -/
theorem hit_sum_le_cover_sum {H A : Type} [Fintype H] (acc : H → A → Bool) (pr : H → ℝ)
    (hpr : ∀ h, 0 ≤ pr h) (F : Bool → A) (ask : H → Bool) :
    ∑ h, pr h * hit acc h (F (ask h)) ≤ ∑ h, pr h * pairCover acc F h := by
  exact Finset.sum_le_sum
    (fun h _ => mul_le_mul_of_nonneg_left (hit_le_pairCover acc F h (ask h)) (hpr h))

/-- Pairing states under a prior-preserving bijection tau. If g h + g (tau h) <= 1 on an
invariant event E then g has mass at most half of E. Proved directly; a related two-point
principle is thm4_indistinguishability_half_lower_bound in AI-MathPhys/bayesian-calibration,
https://github.com/AI-MathPhys/bayesian-calibration/blob/adca2db48f26ae29a795d35ce80c467b6869bfa9/lean/BayesianCalib/Certifiability.lean#L82 -/
theorem flip_half_bound {H : Type} [Fintype H] (beta g : H → ℝ) (tau : Equiv H H) (E : H → Bool)
    (hbeta : ∀ h, 0 ≤ beta h) (hprior : ∀ h, beta (tau h) = beta h)
    (hE : ∀ h, E (tau h) = E h)
    (hopp : ∀ h, E h = true → g h + g (tau h) ≤ 1) :
    2 * (∑ h : H, if E h then beta h * g h else 0) ≤ CalibrationDecision.mass beta E := by
  have e1 : (∑ h : H, if E (tau h) then beta (tau h) * g (tau h) else 0) =
      ∑ h : H, if E h then beta h * g h else 0 := by
    first
      | exact Equiv.sum_comp tau (fun h => if E h then beta h * g h else 0)
      | exact Fintype.sum_equiv tau _ _ (fun h => rfl)
  have e2 : (∑ h : H, if E h then beta h * g (tau h) else 0) =
      ∑ h : H, if E (tau h) then beta (tau h) * g (tau h) else 0 := by
    apply Finset.sum_congr rfl
    intro h _
    rw [hE h, hprior h]
  have hp : ∀ h : H, (if E h then beta h * g h else 0) +
      (if E h then beta h * g (tau h) else 0) ≤ (if E h then beta h else 0) := by
    intro h
    by_cases hb : E h = true
    · have h1 := mul_le_mul_of_nonneg_left (hopp h hb) (hbeta h)
      rw [if_pos hb, if_pos hb, if_pos hb] <;> linarith
    · rw [if_neg hb, if_neg hb, if_neg hb] <;> linarith
  have hs : ∑ h : H, ((if E h then beta h * g h else 0) +
      (if E h then beta h * g (tau h) else 0)) ≤ ∑ h : H, (if E h then beta h else 0) :=
    Finset.sum_le_sum (fun h _ => hp h)
  rw [Finset.sum_add_distrib] at hs
  unfold CalibrationDecision.mass
  linarith

theorem outside_mass {H : Type} [Fintype H] (beta : H → ℝ) (total : ∑ h, beta h = 1)
    (E : H → Bool) :
    (∑ h : H, if E h then (0 : ℝ) else beta h) = 1 - CalibrationDecision.mass beta E := by
  have e : ∑ h : H, ((if E h then (0 : ℝ) else beta h) + (if E h then beta h else 0)) =
      ∑ h, beta h := by
    apply Finset.sum_congr rfl
    intro h _
    by_cases hb : E h = true
    · rw [if_pos hb, if_pos hb, zero_add]
    · rw [if_neg hb, if_neg hb, add_zero]
  rw [Finset.sum_add_distrib, total] at e
  unfold CalibrationDecision.mass
  linarith

/-- Shared-question bound. The bijection tau preserves the prior and both endpoints of the
witness F, and it never leaves an endpoint of the refit G acceptable in both paired states.
For every question, S_B(G) <= 1 - P_B(split F)/2 + (mass of split states where F fails). -/
theorem shared_question_bound {H A : Type} [Fintype H] (acc : H → A → Bool) (beta : H → ℝ)
    (hbeta : ∀ h, 0 ≤ beta h) (beta_total : ∑ h, beta h = 1)
    (tau : Equiv H H) (hprior : ∀ h, beta (tau h) = beta h)
    (F G : Bool → A) (ask : H → Bool)
    (hF : ∀ h b, acc (tau h) (F b) = acc h (F b))
    (hG : ∀ h b, acc h (G b) = true → acc (tau h) (G b) = false) :
    ∑ h, beta h * hit acc h (G (ask h)) ≤
      1 - CalibrationDecision.mass beta (splitEvent acc F) / 2 +
        (∑ h : H, if splitEvent acc F h then beta h * (1 - hit acc h (F (ask h))) else 0) := by
  have hE : ∀ h, splitEvent acc F (tau h) = splitEvent acc F h := by
    intro h
    unfold splitEvent
    rw [hF h true, hF h false]
  have hopp : ∀ h, splitEvent acc F h = true →
      hit acc h (G (acc h (F true))) + hit acc (tau h) (G (acc (tau h) (F true))) ≤ 1 := by
    intro h _
    rw [hF h true]
    by_cases hb : acc h (G (acc h (F true))) = true
    · have e1 := hit_le_one acc h (G (acc h (F true)))
      have e2 := hit_of_false acc (tau h) (G (acc h (F true))) (hG h (acc h (F true)) hb)
      linarith
    · have e1 := hit_of_false acc h (G (acc h (F true))) (eq_false_of_ne_true hb)
      have e2 := hit_le_one acc (tau h) (G (acc h (F true)))
      linarith
  have half : 2 * (∑ h : H, if splitEvent acc F h then
      beta h * hit acc h (G (acc h (F true))) else 0) ≤
      CalibrationDecision.mass beta (splitEvent acc F) :=
    flip_half_bound beta (fun h => hit acc h (G (acc h (F true)))) tau (splitEvent acc F)
      hbeta hprior hE hopp
  have hout := outside_mass beta beta_total (splitEvent acc F)
  have point : ∀ h : H, beta h * hit acc h (G (ask h)) ≤
      (if splitEvent acc F h then (0 : ℝ) else beta h) +
        ((if splitEvent acc F h then beta h * hit acc h (G (acc h (F true))) else 0) +
          (if splitEvent acc F h then beta h * (1 - hit acc h (F (ask h))) else 0)) := by
    intro h
    have h1 : beta h * hit acc h (G (ask h)) ≤ beta h * 1 :=
      mul_le_mul_of_nonneg_left (hit_le_one acc h (G (ask h))) (hbeta h)
    by_cases hb : splitEvent acc F h = true
    · rw [if_pos hb, if_pos hb, if_pos hb]
      by_cases ha : ask h = acc h (F true)
      · rw [ha]
        have h2 : 0 ≤ 1 - hit acc h (F (acc h (F true))) :=
          sub_nonneg.mpr (hit_le_one acc h (F (acc h (F true))))
        have h3 := mul_nonneg (hbeta h) h2
        linarith
      · have h0 := hit_of_false acc h (F (ask h)) (split_required acc F h (ask h) hb ha)
        have h2 := mul_nonneg (hbeta h) (hit_nonneg acc h (G (acc h (F true))))
        rw [h0]
        linarith
    · rw [if_neg hb, if_neg hb, if_neg hb]
      linarith
  have hsum : ∑ h, beta h * hit acc h (G (ask h)) ≤
      ∑ h : H, ((if splitEvent acc F h then (0 : ℝ) else beta h) +
        ((if splitEvent acc F h then beta h * hit acc h (G (acc h (F true))) else 0) +
          (if splitEvent acc F h then beta h * (1 - hit acc h (F (ask h))) else 0))) :=
    Finset.sum_le_sum (fun h _ => point h)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linarith

/-- Failure of the witness on split states costs R-success: with rb * beta <= rho pointwise,
rb times the failure mass is at most the R-deficit below the coverage bound y. -/
theorem witness_deficit_bound {H A : Type} [Fintype H] (acc : H → A → Bool)
    (rho beta : H → ℝ) (rb : ℝ) (hrho : ∀ h, 0 ≤ rho h)
    (hdom : ∀ h, rb * beta h ≤ rho h) (F : Bool → A) (ask : H → Bool) (y : ℝ)
    (hy : ∑ h, rho h * pairCover acc F h ≤ y) :
    rb * (∑ h : H, if splitEvent acc F h then beta h * (1 - hit acc h (F (ask h))) else 0) ≤
      y - ∑ h, rho h * hit acc h (F (ask h)) := by
  have point : ∀ h : H,
      rb * (if splitEvent acc F h then beta h * (1 - hit acc h (F (ask h))) else 0) +
        rho h * hit acc h (F (ask h)) ≤ rho h * pairCover acc F h := by
    intro h
    by_cases hb : splitEvent acc F h = true
    · rw [if_pos hb, split_covers acc F h hb]
      have h1 : 0 ≤ 1 - hit acc h (F (ask h)) :=
        sub_nonneg.mpr (hit_le_one acc h (F (ask h)))
      have h2 := mul_le_mul_of_nonneg_right (hdom h) h1
      linarith
    · rw [if_neg hb]
      have h1 := mul_le_mul_of_nonneg_left (hit_le_pairCover acc F h (ask h)) (hrho h)
      linarith
  have hsum : ∑ h : H,
      (rb * (if splitEvent acc F h then beta h * (1 - hit acc h (F (ask h))) else 0) +
        rho h * hit acc h (F (ask h))) ≤ ∑ h, rho h * pairCover acc F h :=
    Finset.sum_le_sum (fun h _ => point h)
  have e : rb * (∑ h : H,
      if splitEvent acc F h then beta h * (1 - hit acc h (F (ask h))) else 0) =
      ∑ h : H, rb *
        (if splitEvent acc F h then beta h * (1 - hit acc h (F (ask h))) else 0) := by
    rw [Finset.mul_sum]
  rw [Finset.sum_add_distrib] at hsum
  linarith

theorem kappa_ge_two (kappa delta g : ℝ) (hdelta : 0 < delta) (hgap : 2 * delta ≤ g)
    (e : kappa * delta = g) : 2 ≤ kappa := by
  by_cases hc : 2 ≤ kappa
  · exact hc
  · have h1 := mul_pos (sub_pos.mpr (not_le.mp hc)) hdelta
    linarith

theorem scaled_deficit_ge (kappa delta g dl : ℝ) (hk : 0 ≤ kappa)
    (e : kappa * delta = g) (h : delta ≤ dl) : g ≤ kappa * dl := by
  have h1 := mul_le_mul_of_nonneg_left h hk
  linarith

/-- The Section 5 claim for every deterministic question, witness F and refit G:
S_B(G) <= y + kappa (y - S_R(F)) with kappa delta = 1 - y. The premises concern only
coverage of ranges of at most two actions, the split mass of nearly optimal ranges, and a
prior-preserving bijection for each refit range whose B-coverage exceeds y. No premise
mentions questions or answers. -/
theorem split_obstruction {H A : Type} [Fintype H] (acc : H → A → Bool)
    (rho beta : H → ℝ) (hrho : ∀ h, 0 ≤ rho h) (hbeta : ∀ h, 0 ≤ beta h)
    (beta_total : ∑ h, beta h = 1)
    (y delta rb kappa : ℝ) (hy : 3 / 4 ≤ y) (hdelta : 0 < delta)
    (hgap : 2 * delta ≤ 1 - y) (hrb : 1 / 2 ≤ rb) (hkd : kappa * delta = 1 - y)
    (hdom : ∀ h, rb * beta h ≤ rho h)
    (hcover : ∀ F : Bool → A, ∑ h, rho h * pairCover acc F h ≤ y)
    (hsplit : ∀ F : Bool → A, y - delta < ∑ h, rho h * pairCover acc F h →
      1 / 2 ≤ CalibrationDecision.mass beta (splitEvent acc F))
    (hrefit : ∀ G : Bool → A, (∑ h, beta h * pairCover acc G h ≤ y) ∨
      ∃ tau : Equiv H H, (∀ h, beta (tau h) = beta h) ∧
        (∀ h b, acc h (G b) = true → acc (tau h) (G b) = false) ∧
        (∀ F : Bool → A, y - delta < ∑ h, rho h * pairCover acc F h →
          ∀ h b, acc (tau h) (F b) = acc h (F b)))
    (ask : H → Bool) (F G : Bool → A) :
    ∑ h, beta h * hit acc h (G (ask h)) ≤
      y + kappa * (y - ∑ h, rho h * hit acc h (F (ask h))) := by
  have hFc := hit_sum_le_cover_sum acc rho hrho F ask
  have hGc := hit_sum_le_cover_sum acc beta hbeta G ask
  have hFy := hcover F
  have hdl : 0 ≤ y - ∑ h, rho h * hit acc h (F (ask h)) := by linarith
  have hk : 2 ≤ kappa := kappa_ge_two kappa delta (1 - y) hdelta hgap hkd
  refine refit_case_obstruction y kappa rb _ _ hk hrb hy hdl ?_
  by_cases hex : y - delta < ∑ h, rho h * pairCover acc F h
  · rcases hrefit G with hG | ⟨tau, hprior, hswap, hfix⟩
    · exact Or.inr (Or.inl (le_trans hGc hG))
    · refine Or.inr (Or.inr ⟨∑ h : H,
        (if splitEvent acc F h then beta h * (1 - hit acc h (F (ask h))) else 0), ?_, ?_, ?_⟩)
      · apply Finset.sum_nonneg
        intro h _
        by_cases hb : splitEvent acc F h = true
        · rw [if_pos hb]
          exact mul_nonneg (hbeta h) (sub_nonneg.mpr (hit_le_one acc h (F (ask h))))
        · first
            | exact le_of_eq (if_neg hb).symm
            | simp [hb]
      · have h1 := shared_question_bound acc beta hbeta beta_total tau hprior F G ask
          (hfix F hex) hswap
        have h2 := hsplit F hex
        linarith
      · exact witness_deficit_bound acc rho beta rb hrho hdom F ask y hFy
  · refine Or.inl ⟨?_, ?_⟩
    · have hp : ∀ h : H, beta h * hit acc h (G (ask h)) ≤ beta h := by
        intro h
        have h1 := mul_le_mul_of_nonneg_left (hit_le_one acc h (G (ask h))) (hbeta h)
        linarith
      have hs : ∑ h, beta h * hit acc h (G (ask h)) ≤ ∑ h, beta h :=
        Finset.sum_le_sum (fun h _ => hp h)
      linarith
    · have h1 := not_lt.mp hex
      have h2 : delta ≤ y - ∑ h, rho h * hit acc h (F (ask h)) := by linarith
      exact scaled_deficit_ge kappa delta (1 - y) _ (by linarith) hkd h2

/-! ## The original policy class (Sections 3 and 5).
A policy consists of a question lottery lam, purchase masses p with 0 <= p f <= lam f, for
each question a lottery phi f over witnessing full-purchase decoders and a lottery gam f over
refitted decoders, and a lottery mu over unpaid actions. The bounds below average directly
over these lotteries, so zero masses need no conditioning and equal questions need no merging. -/

theorem lottery_average_const {J : Type} [Fintype J] (m : J → ℝ) (hm : ∑ j, m j = 1)
    (c : ℝ) : ∑ j, m j * c = c := by
  rw [← Finset.sum_mul, hm, one_mul]

/-- A weighted average is at most any uniform upper bound. -/
theorem lottery_average_le {J : Type} [Fintype J] (m v : J → ℝ) (hm : ∀ j, 0 ≤ m j)
    (total : ∑ j, m j = 1) (c : ℝ) (hv : ∀ j, v j ≤ c) : ∑ j, m j * v j ≤ c := by
  have hs : ∑ j, m j * v j ≤ ∑ j, m j * c :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j) (hm j))
  have e := lottery_average_const m total c
  linarith

/-- Averaging a bound that holds for every witness and every refit of one question over the
witness lottery phi and the refit lottery gam. -/
theorem decoder_average_bound {D E : Type} [Fintype D] [Fintype E]
    (phi a : D → ℝ) (gam b : E → ℝ) (hphi : ∀ d, 0 ≤ phi d) (phi_total : ∑ d, phi d = 1)
    (hgam : ∀ g, 0 ≤ gam g) (gam_total : ∑ g, gam g = 1) (y kappa : ℝ)
    (bound : ∀ d g, b g ≤ y + kappa * (y - a d)) :
    ∑ g, gam g * b g ≤ y + kappa * (y - ∑ d, phi d * a d) := by
  have h1 : ∀ d, ∑ g, gam g * b g ≤ y + kappa * (y - a d) := by
    intro d
    exact lottery_average_le gam b hgam gam_total (y + kappa * (y - a d)) (bound d)
  have h2 : ∑ g, gam g * b g ≤ ∑ d, phi d * (y + kappa * (y - a d)) :=
    prior_average_ge phi (fun d => y + kappa * (y - a d)) hphi phi_total
      (∑ g, gam g * b g) h1
  have h3 : ∑ d, phi d * (y + kappa * (y - a d)) =
      (∑ d, phi d * y) + kappa * ∑ d, phi d * (y - a d) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    first
      | linarith
      | grind
  have h4 : ∑ d, phi d * y = y := lottery_average_const phi phi_total y
  have h5 : ∑ d, phi d * (y - a d) = y - ∑ d, phi d * a d :=
    weighted_deficit phi a phi_total y
  rw [h3, h4, h5] at h2
  exact h2

/-- Aggregation over the question lottery with the available mass enforced. The witness success
r is averaged under lam, the refitted success b under p, and 0 <= p f <= lam f. The deficits of
unpurchased mass are nonnegative, so thinning cannot increase the unnormalised deficit. -/
theorem thinned_lottery_bound {Q : Type} [Fintype Q] (lam p r b : Q → ℝ)
    (lam_total : ∑ f, lam f = 1) (hp : ∀ f, 0 ≤ p f ∧ p f ≤ lam f)
    (y eta kappa : ℝ) (hkappa : 0 ≤ kappa) (hr : ∀ f, r f ≤ y)
    (hb : ∀ f, b f ≤ y + kappa * (y - r f))
    (eligible : y - eta ≤ ∑ f, lam f * r f) :
    ∑ f, p f * b f ≤ (∑ f, p f) * y + kappa * eta := by
  have point : ∀ f, p f * b f ≤ p f * y + kappa * (lam f * (y - r f)) := by
    intro f
    have h1 := mul_le_mul_of_nonneg_left (hb f) (hp f).1
    have h2 : 0 ≤ (lam f - p f) * (y - r f) :=
      mul_nonneg (sub_nonneg.mpr (hp f).2) (sub_nonneg.mpr (hr f))
    have h3 : 0 ≤ kappa * ((lam f - p f) * (y - r f)) := mul_nonneg hkappa h2
    first
      | linarith
      | grind
  have hs : ∑ f, p f * b f ≤ ∑ f, (p f * y + kappa * (lam f * (y - r f))) :=
    Finset.sum_le_sum (fun f _ => point f)
  have e1 : ∑ f, p f * y = (∑ f, p f) * y := by
    rw [Finset.sum_mul]
  have e2 : ∑ f, kappa * (lam f * (y - r f)) = kappa * ∑ f, lam f * (y - r f) := by
    rw [Finset.mul_sum]
  have e3 : ∑ f, lam f * (y - r f) = y - ∑ f, lam f * r f :=
    weighted_deficit lam r lam_total y
  rw [Finset.sum_add_distrib, e1, e2, e3] at hs
  have h4 : y - ∑ f, lam f * r f ≤ eta := by linarith
  have h5 : kappa * (y - ∑ f, lam f * r f) ≤ kappa * eta :=
    mul_le_mul_of_nonneg_left h4 hkappa
  linarith

/-- Prior average of a paid part plus a constant multiple of an unpaid part. -/
theorem affine_average {H : Type} [Fintype H] (pr P U : H → ℝ) (c : ℝ) :
    ∑ h, pr h * (P h + c * U h) = (∑ h, pr h * P h) + c * ∑ h, pr h * U h := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  first
    | linarith
    | grind

/-- Interchange of a state prior with a question lottery and its decoder lotteries. The masses m
need not be normalized, so the identity applies to both lam and p. -/
theorem decoder_sum_interchange {H A Q : Type} [Fintype H] [Fintype A] [Fintype Q]
    (acc : H → A → Bool) (ask : Q → H → Bool) (pr : H → ℝ) (m : Q → ℝ)
    (nu : Q → (Bool → A) → ℝ) :
    ∑ h, pr h * ∑ f, m f * ∑ F : Bool → A, nu f F * hit acc h (F (ask f h)) =
      ∑ f, m f * ∑ F : Bool → A, nu f F * ∑ h, pr h * hit acc h (F (ask f h)) := by
  have e1 : ∑ h, pr h * ∑ f, m f * ∑ F : Bool → A, nu f F * hit acc h (F (ask f h)) =
      ∑ f, m f * ∑ h, pr h * ∑ F : Bool → A, nu f F * hit acc h (F (ask f h)) :=
    sum_interchange m pr (fun f h => ∑ F : Bool → A, nu f F * hit acc h (F (ask f h)))
  refine e1.trans ?_
  apply Finset.sum_congr rfl
  intro f _
  have e2 : ∑ h, pr h * ∑ F : Bool → A, nu f F * hit acc h (F (ask f h)) =
      ∑ F : Bool → A, nu f F * ∑ h, pr h * hit acc h (F (ask f h)) :=
    sum_interchange (nu f) pr (fun F h => hit acc h (F (ask f h)))
  rw [e2]

/-- Statewise success of the full-purchase lottery lam with witness decoders phi. -/
noncomputable def policyWitnessSuccess {H A Q : Type} [Fintype A] [Fintype Q]
    (acc : H → A → Bool) (ask : Q → H → Bool) (lam : Q → ℝ) (phi : Q → (Bool → A) → ℝ)
    (h : H) : ℝ :=
  ∑ f, lam f * ∑ F : Bool → A, phi f F * hit acc h (F (ask f h))

/-- Statewise success of the refitted policy with purchase masses p, refitted decoders gam and
unpaid action lottery mu. -/
noncomputable def policyRefitSuccess {H A Q : Type} [Fintype A] [Fintype Q]
    (acc : H → A → Bool) (ask : Q → H → Bool) (p : Q → ℝ) (gam : Q → (Bool → A) → ℝ)
    (mu : A → ℝ) (h : H) : ℝ :=
  (∑ f, p f * ∑ G : Bool → A, gam f G * hit acc h (G (ask f h))) +
    (1 - ∑ f, p f) * ∑ a, mu a * hit acc h a

/-- Prior-averaged success of a policy, split into its paid and unpaid parts. -/
theorem policy_prior_split {H A Q : Type} [Fintype H] [Fintype A] [Fintype Q]
    (acc : H → A → Bool) (ask : Q → H → Bool) (pr : H → ℝ) (p : Q → ℝ)
    (gam : Q → (Bool → A) → ℝ) (mu : A → ℝ) :
    ∑ h, pr h * policyRefitSuccess acc ask p gam mu h =
      (∑ f, p f * ∑ G : Bool → A, gam f G * ∑ h, pr h * hit acc h (G (ask f h))) +
        (1 - ∑ f, p f) * ∑ a, mu a * ∑ h, pr h * hit acc h a := by
  have s1 : ∑ h, pr h * policyRefitSuccess acc ask p gam mu h =
      (∑ h, pr h * ∑ f, p f * ∑ G : Bool → A, gam f G * hit acc h (G (ask f h))) +
        (1 - ∑ f, p f) * ∑ h, pr h * ∑ a, mu a * hit acc h a :=
    affine_average pr
      (fun h => ∑ f, p f * ∑ G : Bool → A, gam f G * hit acc h (G (ask f h)))
      (fun h => ∑ a, mu a * hit acc h a) (1 - ∑ f, p f)
  have s2 : ∑ h, pr h * ∑ f, p f * ∑ G : Bool → A, gam f G * hit acc h (G (ask f h)) =
      ∑ f, p f * ∑ G : Bool → A, gam f G * ∑ h, pr h * hit acc h (G (ask f h)) :=
    decoder_sum_interchange acc ask pr p gam
  have s3 : ∑ h, pr h * ∑ a, mu a * hit acc h a =
      ∑ a, mu a * ∑ h, pr h * hit acc h a :=
    sum_interchange mu pr (fun a h => hit acc h a)
  rw [s1, s2, s3]

/-- Section 4, lower bound on the joint rate: if every action has success at most 1/2 under a
prior beta, then every policy with success 3/4 in every state buys with probability at least
1/2. The questions, decoders and purchase masses are unrestricted. -/
theorem joint_purchase_at_least_half {H A Q : Type} [Fintype H] [Fintype A] [Fintype Q]
    (acc : H → A → Bool) (beta : H → ℝ)
    (hbeta : ∀ h, 0 ≤ beta h) (beta_total : ∑ h, beta h = 1)
    (hsingle : ∀ a, ∑ h, beta h * hit acc h a ≤ 1 / 2)
    (ask : Q → H → Bool) (p : Q → ℝ) (gam : Q → (Bool → A) → ℝ) (mu : A → ℝ)
    (hp : ∀ f, 0 ≤ p f) (p_total : ∑ f, p f ≤ 1)
    (hgam : ∀ f G, 0 ≤ gam f G) (gam_total : ∀ f, ∑ G, gam f G = 1)
    (hmu : ∀ a, 0 ≤ mu a) (mu_total : ∑ a, mu a = 1)
    (target : ∀ h, 3 / 4 ≤ policyRefitSuccess acc ask p gam mu h) :
    1 / 2 ≤ ∑ f, p f := by
  have ht : 3 / 4 ≤ ∑ h, beta h * policyRefitSuccess acc ask p gam mu h :=
    prior_average_ge beta (fun h => policyRefitSuccess acc ask p gam mu h)
      hbeta beta_total (3 / 4) target
  rw [policy_prior_split acc ask beta p gam mu] at ht
  have hone : ∀ f, ∑ G : Bool → A, gam f G * ∑ h, beta h * hit acc h (G (ask f h)) ≤ 1 := by
    intro f
    refine lottery_average_le (gam f)
      (fun (G : Bool → A) => ∑ h, beta h * hit acc h (G (ask f h)))
      (hgam f) (gam_total f) 1 ?_
    intro G
    exact lottery_average_le beta (fun h => hit acc h (G (ask f h))) hbeta beta_total 1
      (fun h => hit_le_one acc h (G (ask f h)))
  have hpaid : ∑ f, p f * ∑ G : Bool → A, gam f G * ∑ h, beta h * hit acc h (G (ask f h)) ≤
      ∑ f, p f * (1 : ℝ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hone f) (hp f))
  have hpone : ∑ f, p f * (1 : ℝ) = ∑ f, p f :=
    Finset.sum_congr rfl (fun f _ => mul_one (p f))
  have hfree : ∑ a, mu a * ∑ h, beta h * hit acc h a ≤ 1 / 2 :=
    lottery_average_le mu (fun a => ∑ h, beta h * hit acc h a) hmu mu_total (1 / 2) hsingle
  have hunpaid := mul_le_mul_of_nonneg_left hfree (sub_nonneg.mpr p_total)
  linarith

/-- Aggregate rate inequality on the original policy class. The question lottery lam with
witness decoders phi attains y - eta in every state, the masses satisfy 0 <= p f <= lam f, and
the refitted decoders gam and unpaid lottery mu attain t in every state. -/
theorem policy_rate_bound {H A Q : Type} [Fintype H] [Fintype A] [Fintype Q]
    (acc : H → A → Bool) (rho beta : H → ℝ)
    (hrho : ∀ h, 0 ≤ rho h) (rho_total : ∑ h, rho h = 1)
    (hbeta : ∀ h, 0 ≤ beta h) (beta_total : ∑ h, beta h = 1)
    (x y t eta kappa : ℝ) (hkappa : 0 ≤ kappa)
    (ask : Q → H → Bool) (lam p : Q → ℝ) (phi gam : Q → (Bool → A) → ℝ) (mu : A → ℝ)
    (lam_total : ∑ f, lam f = 1) (hp : ∀ f, 0 ≤ p f ∧ p f ≤ lam f)
    (hphi : ∀ f F, 0 ≤ phi f F) (phi_total : ∀ f, ∑ F, phi f F = 1)
    (hgam : ∀ f G, 0 ≤ gam f G) (gam_total : ∀ f, ∑ G, gam f G = 1)
    (hmu : ∀ a, 0 ≤ mu a) (mu_total : ∑ a, mu a = 1)
    (hsingle : ∀ a, ∑ h, beta h * hit acc h a ≤ x)
    (coverage : ∀ f, ∀ F : Bool → A, ∑ h, rho h * hit acc h (F (ask f h)) ≤ y)
    (obstruction : ∀ f, ∀ F : Bool → A, ∀ G : Bool → A,
      ∑ h, beta h * hit acc h (G (ask f h)) ≤
        y + kappa * (y - ∑ h, rho h * hit acc h (F (ask f h))))
    (eligible : ∀ h, y - eta ≤ policyWitnessSuccess acc ask lam phi h)
    (target : ∀ h, t ≤ policyRefitSuccess acc ask p gam mu h) :
    t ≤ (1 - ∑ f, p f) * x + (∑ f, p f) * y + kappa * eta := by
  have q1 : ∑ f, p f ≤ 1 := by
    have h1 : ∑ f, p f ≤ ∑ f, lam f := Finset.sum_le_sum (fun f _ => (hp f).2)
    linarith
  have hr : ∀ f, ∑ F : Bool → A, phi f F * ∑ h, rho h * hit acc h (F (ask f h)) ≤ y := by
    intro f
    exact lottery_average_le (phi f)
      (fun (F : Bool → A) => ∑ h, rho h * hit acc h (F (ask f h)))
      (hphi f) (phi_total f) y (coverage f)
  have hb : ∀ f, ∑ G : Bool → A, gam f G * ∑ h, beta h * hit acc h (G (ask f h)) ≤
      y + kappa *
        (y - ∑ F : Bool → A, phi f F * ∑ h, rho h * hit acc h (F (ask f h))) := by
    intro f
    exact decoder_average_bound (phi f)
      (fun (F : Bool → A) => ∑ h, rho h * hit acc h (F (ask f h))) (gam f)
      (fun (G : Bool → A) => ∑ h, beta h * hit acc h (G (ask f h)))
      (hphi f) (phi_total f) (hgam f) (gam_total f) y kappa (obstruction f)
  have he : y - eta ≤ ∑ h, rho h * policyWitnessSuccess acc ask lam phi h :=
    prior_average_ge rho (fun h => policyWitnessSuccess acc ask lam phi h)
      hrho rho_total (y - eta) eligible
  have er : ∑ h, rho h * policyWitnessSuccess acc ask lam phi h =
      ∑ f, lam f * ∑ F : Bool → A, phi f F * ∑ h, rho h * hit acc h (F (ask f h)) :=
    decoder_sum_interchange acc ask rho lam phi
  rw [er] at he
  have hpaid : ∑ f, p f * ∑ G : Bool → A, gam f G * ∑ h, beta h * hit acc h (G (ask f h)) ≤
      (∑ f, p f) * y + kappa * eta :=
    thinned_lottery_bound lam p
      (fun f => ∑ F : Bool → A, phi f F * ∑ h, rho h * hit acc h (F (ask f h)))
      (fun f => ∑ G : Bool → A, gam f G * ∑ h, beta h * hit acc h (G (ask f h)))
      lam_total hp y eta kappa hkappa hr hb he
  have ht : t ≤ ∑ h, beta h * policyRefitSuccess acc ask p gam mu h :=
    prior_average_ge beta (fun h => policyRefitSuccess acc ask p gam mu h)
      hbeta beta_total t target
  rw [policy_prior_split acc ask beta p gam mu] at ht
  have hfree : ∑ a, mu a * ∑ h, beta h * hit acc h a ≤ x :=
    lottery_average_le mu (fun a => ∑ h, beta h * hit acc h a) hmu mu_total x hsingle
  have hunpaid := mul_le_mul_of_nonneg_left hfree (sub_nonneg.mpr q1)
  linarith

/-- Section 5 purchase-rate lower bound over the original policy class of a binary problem.
For every finite family of binary questions, every question lottery lam whose witness decoders
attain y - eta in every state, every thinning 0 <= p f <= lam f, every randomized refit and
every unpaid action lottery, target success 3/4 in every state forces
sum p >= s - (2 s - 1) eta/delta with s = 1/(4 (y - 1/2)).
The premises on the problem concern singletons and ranges of at most two actions only. -/
theorem binary_problem_refit_lower_bound {H A Q : Type} [Fintype H] [Fintype A] [Fintype Q]
    (acc : H → A → Bool) (rho beta : H → ℝ)
    (hrho : ∀ h, 0 ≤ rho h) (rho_total : ∑ h, rho h = 1)
    (hbeta : ∀ h, 0 ≤ beta h) (beta_total : ∑ h, beta h = 1)
    (y eta delta rb : ℝ) (hy : 3 / 4 ≤ y) (hdelta : 0 < delta)
    (hgap : 2 * delta ≤ 1 - y) (hrb : 1 / 2 ≤ rb)
    (hdom : ∀ h, rb * beta h ≤ rho h)
    (hsingle : ∀ a, ∑ h, beta h * hit acc h a ≤ 1 / 2)
    (hcover : ∀ F : Bool → A, ∑ h, rho h * pairCover acc F h ≤ y)
    (hsplit : ∀ F : Bool → A, y - delta < ∑ h, rho h * pairCover acc F h →
      1 / 2 ≤ CalibrationDecision.mass beta (splitEvent acc F))
    (hrefit : ∀ G : Bool → A, (∑ h, beta h * pairCover acc G h ≤ y) ∨
      ∃ tau : Equiv H H, (∀ h, beta (tau h) = beta h) ∧
        (∀ h b, acc h (G b) = true → acc (tau h) (G b) = false) ∧
        (∀ F : Bool → A, y - delta < ∑ h, rho h * pairCover acc F h →
          ∀ h b, acc (tau h) (F b) = acc h (F b)))
    (ask : Q → H → Bool) (lam p : Q → ℝ) (phi gam : Q → (Bool → A) → ℝ) (mu : A → ℝ)
    (lam_total : ∑ f, lam f = 1) (hp : ∀ f, 0 ≤ p f ∧ p f ≤ lam f)
    (hphi : ∀ f F, 0 ≤ phi f F) (phi_total : ∀ f, ∑ F, phi f F = 1)
    (hgam : ∀ f G, 0 ≤ gam f G) (gam_total : ∀ f, ∑ G, gam f G = 1)
    (hmu : ∀ a, 0 ≤ mu a) (mu_total : ∑ a, mu a = 1)
    (eligible : ∀ h, y - eta ≤ policyWitnessSuccess acc ask lam phi h)
    (target : ∀ h, 3 / 4 ≤ policyRefitSuccess acc ask p gam mu h) :
    1 / (4 * (y - 1 / 2)) - (2 * (1 / (4 * (y - 1 / 2))) - 1) * (eta / delta) ≤
      ∑ f, p f := by
  have hne : delta ≠ 0 := hdelta.ne'
  have hkd : (1 - y) / delta * delta = 1 - y := by
    first
      | exact div_mul_cancel₀ (1 - y) hne
      | (rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one])
      | grind
  have hk : 0 ≤ (1 - y) / delta := div_nonneg (by linarith) (le_of_lt hdelta)
  have hbound : 3 / 4 ≤ (1 - ∑ f, p f) * (1 / 2) + (∑ f, p f) * y +
      (1 - y) / delta * eta :=
    policy_rate_bound acc rho beta hrho rho_total hbeta beta_total (1 / 2) y (3 / 4) eta
      ((1 - y) / delta) hk ask lam p phi gam mu lam_total hp hphi phi_total hgam gam_total
      hmu mu_total hsingle
      (fun f F => le_trans (hit_sum_le_cover_sum acc rho hrho F (ask f)) (hcover F))
      (fun f F G => split_obstruction acc rho beta hrho hbeta beta_total y delta rb
        ((1 - y) / delta) hy hdelta hgap hrb hkd hdom hcover hsplit hrefit (ask f) F G)
      eligible target
  exact refit_rate_rearranged (∑ f, p f) y eta delta (by linarith) hbound

/-! ## Upper bound (Sections 1 to 3): an explicit refitted policy for every binary problem.
A block is a finite family of labelled questions with full-lottery masses lam, purchase masses
0 <= p f <= lam f, a witnessing full-purchase decoder and a refitted decoder for each label.
Blocks are combined by disjoint union, so the available mass is enforced label by label. -/

/-- Nonnegative weights with total one on a finite type. -/
def IsLottery {J : Type} [Fintype J] (m : J → ℝ) : Prop :=
  (∀ j, 0 ≤ m j) ∧ ∑ j, m j = 1

theorem quotient_mul_cancel (a b : ℝ) (hb : b ≠ 0) : a / b * b = a := by
  first
    | exact div_mul_cancel₀ a hb
    | (rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one])
    | grind

theorem sum_over_sum {I J : Type} [Fintype I] [Fintype J] (g : Sum I J → ℝ) :
    ∑ z, g z = (∑ i, g (Sum.inl i)) + ∑ j, g (Sum.inr j) := by
  first
    | exact Fintype.sum_sum_type g
    | (rw [← Finset.univ_disjSum_univ, Finset.sum_disjSum])
    | simp

theorem sum_over_prod {I J : Type} [Fintype I] [Fintype J] (g : Prod I J → ℝ) :
    ∑ z, g z = ∑ i, ∑ j, g (i, j) := by
  first
    | exact Fintype.sum_prod_type g
    | (rw [← Finset.univ_product_univ, Finset.sum_product])

theorem point_mass_average {D : Type} [Fintype D] [DecidableEq D] (d : D) (v : D → ℝ) :
    ∑ e : D, (if d = e then (1 : ℝ) else 0) * v e = v d := by
  have h : ∀ e : D, (if d = e then (1 : ℝ) else 0) * v e = if d = e then v d else 0 := by
    intro e
    by_cases hde : d = e
    · rw [if_pos hde, if_pos hde, one_mul, hde]
    · rw [if_neg hde, if_neg hde, zero_mul]
  have s : ∑ e : D, (if d = e then (1 : ℝ) else 0) * v e =
      ∑ e : D, (if d = e then v d else 0) :=
    Finset.sum_congr rfl (fun e _ => h e)
  rw [s]
  exact indicator_sum d (v d)

/-- Averages under the image of a finite lottery. -/
theorem push_average {D E : Type} [Fintype D] [Fintype E] [DecidableEq E] (nu : D → ℝ)
    (g : D → E) (v : E → ℝ) :
    ∑ e : E, (∑ d : D, nu d * (if g d = e then (1 : ℝ) else 0)) * v e =
      ∑ d : D, nu d * v (g d) := by
  have e1 : ∀ e : E, (∑ d : D, nu d * (if g d = e then (1 : ℝ) else 0)) * v e =
      ∑ d : D, nu d * ((if g d = e then (1 : ℝ) else 0) * v e) := by
    intro e
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun d _ => mul_assoc _ _ _)
  have s1 : ∑ e : E, (∑ d : D, nu d * (if g d = e then (1 : ℝ) else 0)) * v e =
      ∑ e : E, ∑ d : D, nu d * ((if g d = e then (1 : ℝ) else 0) * v e) :=
    Finset.sum_congr rfl (fun e _ => e1 e)
  have s2 : ∑ e : E, ∑ d : D, nu d * ((if g d = e then (1 : ℝ) else 0) * v e) =
      ∑ d : D, ∑ e : E, nu d * ((if g d = e then (1 : ℝ) else 0) * v e) :=
    Finset.sum_comm
  have s3 : ∑ d : D, ∑ e : E, nu d * ((if g d = e then (1 : ℝ) else 0) * v e) =
      ∑ d : D, nu d * v (g d) := by
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.mul_sum, point_mass_average (g d) v]
  exact s1.trans (s2.trans s3)

/-- Image of a finite lottery, with decidable equality of labels supplied explicitly. -/
theorem push_lottery_dec {D E : Type} [Fintype D] [Fintype E] (dec : DecidableEq E)
    (nu : D → ℝ) (hnu : IsLottery nu)
    (g : D → E) :
    ∃ n : E → ℝ, IsLottery n ∧
      ∀ v : E → ℝ, ∑ e : E, n e * v e = ∑ d : D, nu d * v (g d) := by
  have avg : ∀ v : E → ℝ,
      ∑ e : E, (∑ d : D, nu d * (if g d = e then (1 : ℝ) else 0)) * v e =
        ∑ d : D, nu d * v (g d) := fun v => push_average nu g v
  refine ⟨fun e => ∑ d : D, nu d * (if g d = e then (1 : ℝ) else 0), ⟨?_, ?_⟩, avg⟩
  · intro e
    have hpt : ∀ d : D, 0 ≤ nu d * (if g d = e then (1 : ℝ) else 0) := by
      intro d
      refine mul_nonneg (hnu.1 d) ?_
      by_cases hde : g d = e
      · rw [if_pos hde]
        exact zero_le_one
      · exact le_of_eq (if_neg hde).symm
    exact Finset.sum_nonneg (fun d _ => hpt d)
  · have e1 : ∑ e : E, (∑ d : D, nu d * (if g d = e then (1 : ℝ) else 0)) * (1 : ℝ) =
        ∑ d : D, nu d * (1 : ℝ) := avg (fun _ => 1)
    have e2 : ∑ e : E, (∑ d : D, nu d * (if g d = e then (1 : ℝ) else 0)) * (1 : ℝ) =
        ∑ e : E, ∑ d : D, nu d * (if g d = e then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun e _ => mul_one _)
    have e3 : ∑ d : D, nu d * (1 : ℝ) = ∑ d : D, nu d :=
      Finset.sum_congr rfl (fun d _ => mul_one (nu d))
    exact e2.symm.trans (e1.trans (e3.trans hnu.2))

theorem push_lottery {D E : Type} [Fintype D] [Fintype E] (nu : D → ℝ) (hnu : IsLottery nu)
    (g : D → E) :
    ∃ n : E → ℝ, IsLottery n ∧
      ∀ v : E → ℝ, ∑ e : E, n e * v e = ∑ d : D, nu d * v (g d) :=
  push_lottery_dec (fun (a b : E) => Classical.propDecidable (a = b)) nu hnu g

/-- Point-mass lottery, with decidable equality supplied explicitly. -/
theorem exists_point_lottery_dec {D : Type} [Fintype D] (dec : DecidableEq D) (d : D) :
    ∃ m : D → ℝ, IsLottery m ∧ ∀ v : D → ℝ, ∑ e : D, m e * v e = v d := by
  refine ⟨fun e => if d = e then (1 : ℝ) else 0, ⟨?_, ?_⟩, ?_⟩
  · intro e
    have h : (0 : ℝ) ≤ if d = e then (1 : ℝ) else 0 := by
      by_cases hde : d = e
      · rw [if_pos hde]
        exact zero_le_one
      · exact le_of_eq (if_neg hde).symm
    exact h
  · exact indicator_sum d (1 : ℝ)
  · intro v
    exact point_mass_average d v

theorem exists_point_lottery {D : Type} [Fintype D] (d : D) :
    ∃ m : D → ℝ, IsLottery m ∧ ∀ v : D → ℝ, ∑ e : D, m e * v e = v d :=
  exists_point_lottery_dec (fun (a b : D) => Classical.propDecidable (a = b)) d

/-- Normalized mixture of two lotteries with unnormalized weights a and b of positive total T. -/
theorem mix_lotteries {J : Type} [Fintype J] (m1 m2 : J → ℝ) (h1 : IsLottery m1)
    (h2 : IsLottery m2) (a b T : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 < T) (hab : a + b = T) :
    ∃ m : J → ℝ, IsLottery m ∧
      ∀ v : J → ℝ, T * ∑ j, m j * v j =
        a * (∑ j, m1 j * v j) + b * ∑ j, m2 j * v j := by
  rcases (⟨1 / T, quotient_mul_cancel 1 T hT.ne'⟩ : ∃ r : ℝ, r * T = 1) with ⟨r, hr⟩
  have hr0 : 0 ≤ r := by
    refine not_lt.mp (fun hn => ?_)
    have h3 := mul_neg_of_neg_of_pos hn hT
    linarith
  have avg : ∀ v : J → ℝ, ∑ j, (r * (a * m1 j + b * m2 j)) * v j =
      r * (a * (∑ j, m1 j * v j) + b * ∑ j, m2 j * v j) := by
    intro v
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by first | linarith | grind)
  have s1 : ∑ j, m1 j = 1 := h1.2
  have s2 : ∑ j, m2 j = 1 := h2.2
  have t1 : ∑ j, r * (a * m1 j + b * m2 j) = r * (a * (∑ j, m1 j) + b * ∑ j, m2 j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [s1, s2] at t1
  have t2 : r * (a * 1 + b * 1) = r * T := by
    rw [← hab]
    first
      | linarith
      | grind
  refine ⟨fun j => r * (a * m1 j + b * m2 j), ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact mul_nonneg hr0 (add_nonneg (mul_nonneg ha (h1.1 j)) (mul_nonneg hb (h2.1 j)))
  · exact t1.trans (t2.trans hr)
  · intro v
    have e2 : T * (r * (a * (∑ j, m1 j * v j) + b * ∑ j, m2 j * v j)) =
        (r * T) * (a * (∑ j, m1 j * v j) + b * ∑ j, m2 j * v j) := by
      first
        | linarith
        | grind
    have g : T * ∑ j, (r * (a * m1 j + b * m2 j)) * v j =
        a * (∑ j, m1 j * v j) + b * ∑ j, m2 j * v j := by
      rw [avg v, e2, hr, one_mul]
    exact g

theorem lottery_affine {J : Type} [Fintype J] (n u : J → ℝ) (hn : ∑ j, n j = 1) (c d : ℝ) :
    ∑ j, n j * (c + d * u j) = c + d * ∑ j, n j * u j := by
  have e1 : ∑ j, n j * (c + d * u j) = ∑ j, (n j * c + d * (n j * u j)) :=
    Finset.sum_congr rfl (fun j _ => by first | linarith | grind)
  rw [e1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hn, one_mul]

/-- Two independent draws: the first success u, otherwise the fallback success v. -/
theorem product_average {I J : Type} [Fintype I] [Fintype J] (m v : I → ℝ) (n u : J → ℝ)
    (hm : ∑ i, m i = 1) (hn : ∑ j, n j = 1) (k : ℝ) :
    ∑ z : Prod I J, (k * (m z.1 * n z.2)) * (u z.2 + (1 - u z.2) * v z.1) =
      k * ((∑ j, n j * u j) + (1 - ∑ j, n j * u j) * ∑ i, m i * v i) := by
  have inner : ∀ i, ∑ j, (k * (m i * n j)) * (u j + (1 - u j) * v i) =
      m i * (k * (∑ j, n j * u j) + (k * (1 - ∑ j, n j * u j)) * v i) := by
    intro i
    have e1 : ∑ j, (k * (m i * n j)) * (u j + (1 - u j) * v i) =
        ∑ j, n j * (k * m i * v i + (k * m i * (1 - v i)) * u j) :=
      Finset.sum_congr rfl (fun j _ => by first | linarith | grind)
    rw [e1, lottery_affine n u hn]
    first
      | linarith
      | grind
  have outer : ∑ z : Prod I J, (k * (m z.1 * n z.2)) * (u z.2 + (1 - u z.2) * v z.1) =
      ∑ i, m i * (k * (∑ j, n j * u j) + (k * (1 - ∑ j, n j * u j)) * v i) := by
    refine (sum_over_prod (fun z : Prod I J =>
      (k * (m z.1 * n z.2)) * (u z.2 + (1 - u z.2) * v z.1))).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact inner i
  rw [outer, lottery_affine m v hm]
  first
    | linarith
    | grind

theorem product_marginal {I J : Type} [Fintype I] [Fintype J] (m : I → ℝ) (n u : J → ℝ)
    (hm : ∑ i, m i = 1) (k : ℝ) :
    ∑ z : Prod I J, (k * (m z.1 * n z.2)) * u z.2 = k * ∑ j, n j * u j := by
  have inner : ∀ i, ∑ j, (k * (m i * n j)) * u j = m i * (k * ∑ j, n j * u j) := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by first | linarith | grind)
  have outer : ∑ z : Prod I J, (k * (m z.1 * n z.2)) * u z.2 =
      ∑ i, m i * (k * ∑ j, n j * u j) := by
    refine (sum_over_prod (fun z : Prod I J => (k * (m z.1 * n z.2)) * u z.2)).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact inner i
  rw [outer, ← Finset.sum_mul, hm, one_mul]

theorem product_total {I J : Type} [Fintype I] [Fintype J] (m : I → ℝ) (n : J → ℝ)
    (hm : ∑ i, m i = 1) (hn : ∑ j, n j = 1) (k : ℝ) :
    ∑ z : Prod I J, k * (m z.1 * n z.2) = k := by
  have e1 : ∑ z : Prod I J, k * (m z.1 * n z.2) =
      ∑ z : Prod I J, (k * (m z.1 * n z.2)) * (1 : ℝ) :=
    Finset.sum_congr rfl (fun z _ => (mul_one _).symm)
  have e2 : ∑ z : Prod I J, (k * (m z.1 * n z.2)) * (1 : ℝ) = k * ∑ j, n j * (1 : ℝ) :=
    product_marginal m n (fun _ => (1 : ℝ)) hm k
  have e3 : ∑ j, n j * (1 : ℝ) = 1 :=
    Eq.trans (Finset.sum_congr rfl (fun j _ => mul_one (n j)) :
      ∑ j, n j * (1 : ℝ) = ∑ j, n j) hn
  rw [e1, e2, e3, mul_one]

/-- Asking whether endpoint e is acceptable and otherwise returning the other endpoint attains
the coverage of the pair, for either choice of e. -/
theorem coverage_answer {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H) (e : Bool) :
    hit acc h (if acc h (F e) then F e else F (!e)) = pairCover acc F h := by
  by_cases hb : acc h (F e) = true
  · have hor : (acc h (F true) || acc h (F false)) = true := by
      cases e
      · simp [hb]
      · simp [hb]
    rw [if_pos hb, hit_of_true acc h (F e) hb, pairCover_of_true acc F h hor]
  · have hf : acc h (F e) = false := eq_false_of_ne_true hb
    rw [if_neg hb]
    unfold hit pairCover
    cases e
    · cases ht : acc h (F true) <;> simp [hf, ht]
    · cases ht : acc h (F false) <;> simp [hf, ht]

/-- Asking whether u is acceptable and otherwise returning a. -/
theorem fallback_answer {H A : Type} (acc : H → A → Bool) (h : H) (u a : A) :
    hit acc h (if acc h u then u else a) =
      hit acc h u + (1 - hit acc h u) * hit acc h a := by
  by_cases hb : acc h u = true
  · rw [if_pos hb, hit_of_true acc h u hb, sub_self, zero_mul, add_zero]
  · rw [if_neg hb, hit_of_false acc h u (eq_false_of_ne_true hb), sub_zero, one_mul, zero_add]

theorem pairCover_le_one {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H) :
    pairCover acc F h ≤ 1 := by
  rw [← coverage_answer acc F h true]
  exact hit_le_one acc h _

theorem cover_le_endpoints {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H) :
    pairCover acc F h ≤ hit acc h (F true) + hit acc h (F false) := by
  have e : pairCover acc F h =
      hit acc h (F true) + (1 - hit acc h (F true)) * hit acc h (F false) :=
    (coverage_answer acc F h true).symm.trans (fallback_answer acc h (F true) (F (!true)))
  have h1 := mul_nonneg (hit_nonneg acc h (F true)) (hit_nonneg acc h (F false))
  rw [e]
  first
    | linarith
    | grind

theorem cover_average_le {H A : Type} [Fintype A] (acc : H → A → Bool)
    (nu : (Bool → A) → ℝ) (hnu : IsLottery nu) (h : H) :
    ∑ F : Bool → A, nu F * pairCover acc F h ≤
      (∑ F : Bool → A, nu F * hit acc h (F true)) +
        ∑ F : Bool → A, nu F * hit acc h (F false) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro F _
  have h1 := mul_le_mul_of_nonneg_left (cover_le_endpoints acc F h) (hnu.1 F)
  linarith

/-- Labelled questions of total mass k, of which mass q is purchased. W bounds the unnormalized
witness success from below and R the unnormalized success of the purchased refitted part. -/
def Block {H A : Type} (acc : H → A → Bool) (k q : ℝ) (W R : H → ℝ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (ask : Q → H → Bool) (lam p : Q → ℝ) (full dec : Q → Bool → A),
    (∀ f, 0 ≤ p f ∧ p f ≤ lam f) ∧ (∑ f, lam f = k) ∧ (∑ f, p f = q) ∧
      (∀ h, W h ≤ ∑ f, lam f * hit acc h (full f (ask f h))) ∧
      (∀ h, R h ≤ ∑ f, p f * hit acc h (dec f (ask f h)))

theorem block_mono {H A : Type} {acc : H → A → Bool} {k q k' q' : ℝ} {W R W' R' : H → ℝ}
    (b : Block acc k q W R) (hk : k = k') (hq : q = q') (hW : ∀ h, W' h ≤ W h)
    (hR : ∀ h, R' h ≤ R h) : Block acc k' q' W' R' := by
  rcases b with ⟨Q, i, ask, lam, p, full, dec, cap, l, s, w, r⟩
  exact ⟨Q, i, ask, lam, p, full, dec, cap, l.trans hk, s.trans hq,
    fun h => le_trans (hW h) (w h), fun h => le_trans (hR h) (r h)⟩

theorem block_add {H A : Type} (acc : H → A → Bool) {k1 q1 k2 q2 : ℝ} {W1 R1 W2 R2 : H → ℝ}
    (b1 : Block acc k1 q1 W1 R1) (b2 : Block acc k2 q2 W2 R2) :
    Block acc (k1 + k2) (q1 + q2) (fun h => W1 h + W2 h) (fun h => R1 h + R2 h) := by
  rcases b1 with ⟨Q1, i1, ask1, lam1, p1, full1, dec1, c1, l1, s1, w1, r1⟩
  rcases b2 with ⟨Q2, i2, ask2, lam2, p2, full2, dec2, c2, l2, s2, w2, r2⟩
  refine ⟨Sum Q1 Q2, inferInstance, Sum.elim ask1 ask2, Sum.elim lam1 lam2, Sum.elim p1 p2,
    Sum.elim full1 full2, Sum.elim dec1 dec2, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    cases f with
    | inl a => exact c1 a
    | inr a => exact c2 a
  · have e : ∑ f : Sum Q1 Q2, Sum.elim lam1 lam2 f = (∑ a, lam1 a) + ∑ a, lam2 a :=
      sum_over_sum (Sum.elim lam1 lam2)
    exact e.trans (by rw [l1, l2])
  · have e : ∑ f : Sum Q1 Q2, Sum.elim p1 p2 f = (∑ a, p1 a) + ∑ a, p2 a :=
      sum_over_sum (Sum.elim p1 p2)
    exact e.trans (by rw [s1, s2])
  · intro h
    have e : ∑ f : Sum Q1 Q2, Sum.elim lam1 lam2 f *
        hit acc h ((Sum.elim full1 full2 f) ((Sum.elim ask1 ask2 f) h)) =
        (∑ a, lam1 a * hit acc h (full1 a (ask1 a h))) +
          ∑ a, lam2 a * hit acc h (full2 a (ask2 a h)) :=
      sum_over_sum (fun f : Sum Q1 Q2 => Sum.elim lam1 lam2 f *
        hit acc h ((Sum.elim full1 full2 f) ((Sum.elim ask1 ask2 f) h)))
    exact le_trans (add_le_add (w1 h) (w2 h)) (le_of_eq e.symm)
  · intro h
    have e : ∑ f : Sum Q1 Q2, Sum.elim p1 p2 f *
        hit acc h ((Sum.elim dec1 dec2 f) ((Sum.elim ask1 ask2 f) h)) =
        (∑ a, p1 a * hit acc h (dec1 a (ask1 a h))) +
          ∑ a, p2 a * hit acc h (dec2 a (ask2 a h)) :=
      sum_over_sum (fun f : Sum Q1 Q2 => Sum.elim p1 p2 f *
        hit acc h ((Sum.elim dec1 dec2 f) ((Sum.elim ask1 ask2 f) h)))
    exact le_trans (add_le_add (r1 h) (r2 h)) (le_of_eq e.symm)

/-- A pair lottery with its coverage questions, thinned from mass k to mass l. -/
theorem pair_block {H A : Type} [Fintype A] (acc : H → A → Bool) (nu : (Bool → A) → ℝ)
    (hnu : IsLottery nu) (k l : ℝ) (hl : 0 ≤ l) (hlk : l ≤ k) :
    Block acc k l (fun h => k * ∑ F : Bool → A, nu F * pairCover acc F h)
      (fun h => l * ∑ F : Bool → A, nu F * pairCover acc F h) := by
  have tot : ∀ r : ℝ, ∑ F : Bool → A, r * nu F = r := by
    intro r
    have h1 : ∑ F : Bool → A, nu F = 1 := hnu.2
    rw [← Finset.mul_sum, h1, mul_one]
  have cov : ∀ (r : ℝ) (h : H), ∑ F : Bool → A, (r * nu F) *
      hit acc h (if acc h (F true) then F true else F (!true)) =
      r * ∑ F : Bool → A, nu F * pairCover acc F h := by
    intro r h
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F _
    rw [coverage_answer acc F h true]
    exact mul_assoc _ _ _
  refine ⟨Bool → A, inferInstance, fun F h => acc h (F true), fun F => k * nu F,
    fun F => l * nu F, fun F r => if r then F true else F (!true),
    fun F r => if r then F true else F (!true), ?_, tot k, tot l, ?_, ?_⟩
  · intro F
    exact ⟨mul_nonneg hl (hnu.1 F), mul_le_mul_of_nonneg_right hlk (hnu.1 F)⟩
  · intro h
    exact le_of_eq (cov k h).symm
  · intro h
    exact le_of_eq (cov l h).symm

/-- First component of Section 1: two independent unpaid actions and their coverage question.
Nothing is purchased from it. -/
theorem double_block {H A : Type} [Fintype A] (acc : H → A → Bool) (mu : A → ℝ)
    (hmu : IsLottery mu) (k : ℝ) (hk : 0 ≤ k) :
    Block acc k 0
      (fun h => k * ((∑ a, mu a * hit acc h a) +
        (1 - ∑ a, mu a * hit acc h a) * ∑ a, mu a * hit acc h a))
      (fun _ => 0) := by
  have wit : ∀ h : H, ∑ z : Prod A A,
      (k * (mu z.1 * mu z.2)) * hit acc h (if acc h z.2 then z.2 else z.1) =
      k * ((∑ a, mu a * hit acc h a) +
        (1 - ∑ a, mu a * hit acc h a) * ∑ a, mu a * hit acc h a) := by
    intro h
    refine Eq.trans ?_ (product_average mu (fun a => hit acc h a) mu (fun a => hit acc h a)
      hmu.2 hmu.2 k)
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg (fun r => (k * (mu z.1 * mu z.2)) * r) (fallback_answer acc h z.2 z.1)
  refine ⟨Prod A A, inferInstance, fun z h => acc h z.2, fun z => k * (mu z.1 * mu z.2),
    fun _ => 0, fun z r => if r then z.2 else z.1, fun z r => if r then z.2 else z.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨le_refl _, mul_nonneg hk (mul_nonneg (hmu.1 z.1) (hmu.1 z.2))⟩
  · exact product_total mu mu hmu.2 hmu.2 k
  · first
      | exact Finset.sum_const_zero
      | simp
  · intro h
    exact le_of_eq (wit h).symm
  · intro h
    have e : (0 : ℝ) ≤ ∑ z : Prod A A,
        (0 : ℝ) * hit acc h (if acc h z.2 then z.2 else z.1) :=
      Finset.sum_nonneg (fun z _ => mul_nonneg (le_refl _) (hit_nonneg acc h _))
    exact e

/-- Second component of Section 1 for a fixed endpoint e: an independent unpaid action and a
pair, with the question whether endpoint e is acceptable. The witness falls back to the unpaid
action, whereas the refit falls back to the other endpoint and attains the pair coverage. -/
theorem endpoint_block {H A : Type} [Fintype A] (acc : H → A → Bool) (mu : A → ℝ)
    (nu : (Bool → A) → ℝ) (hmu : IsLottery mu) (hnu : IsLottery nu) (e : Bool) (k : ℝ)
    (hk : 0 ≤ k) :
    Block acc k k
      (fun h => k * ((∑ F : Bool → A, nu F * hit acc h (F e)) +
        (1 - ∑ F : Bool → A, nu F * hit acc h (F e)) * ∑ a, mu a * hit acc h a))
      (fun h => k * ∑ F : Bool → A, nu F * pairCover acc F h) := by
  have wit : ∀ h : H, ∑ z : Prod A (Bool → A),
      (k * (mu z.1 * nu z.2)) * hit acc h (if acc h (z.2 e) then z.2 e else z.1) =
      k * ((∑ F : Bool → A, nu F * hit acc h (F e)) +
        (1 - ∑ F : Bool → A, nu F * hit acc h (F e)) * ∑ a, mu a * hit acc h a) := by
    intro h
    refine Eq.trans ?_ (product_average mu (fun a => hit acc h a) nu
      (fun F : Bool → A => hit acc h (F e)) hmu.2 hnu.2 k)
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg (fun r => (k * (mu z.1 * nu z.2)) * r)
      (fallback_answer acc h (z.2 e) z.1)
  have ref : ∀ h : H, ∑ z : Prod A (Bool → A),
      (k * (mu z.1 * nu z.2)) * hit acc h (if acc h (z.2 e) then z.2 e else z.2 (!e)) =
      k * ∑ F : Bool → A, nu F * pairCover acc F h := by
    intro h
    refine Eq.trans ?_ (product_marginal mu nu (fun F : Bool → A => pairCover acc F h) hmu.2 k)
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg (fun r => (k * (mu z.1 * nu z.2)) * r) (coverage_answer acc z.2 h e)
  refine ⟨Prod A (Bool → A), inferInstance, fun z h => acc h (z.2 e),
    fun z => k * (mu z.1 * nu z.2), fun z => k * (mu z.1 * nu z.2),
    fun z r => if r then z.2 e else z.1, fun z r => if r then z.2 e else z.2 (!e),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨mul_nonneg hk (mul_nonneg (hmu.1 z.1) (hnu.1 z.2)), le_refl _⟩
  · exact product_total mu nu hmu.2 hnu.2 k
  · exact product_total mu nu hmu.2 hnu.2 k
  · intro h
    exact le_of_eq (wit h).symm
  · intro h
    exact le_of_eq (ref h).symm

theorem universal_scalar (kap c a b u1 u0 : ℝ) (hkap : 0 ≤ kap) (hc : c ≤ 1) (ha : a ≤ 1)
    (hu : b ≤ u1 + u0) (hab : 1 + c ≤ a + b) :
    kap * ((1 + c) * (3 - c)) ≤
      ((kap * (a + (1 - a) * a) + kap * (u1 + (1 - u1) * a)) + kap * (u0 + (1 - u0) * a)) +
        kap * (2 - c) * b := by
  have h1 : 0 ≤ (1 - a) * (u1 + u0 - b) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (3 - a - c) * (a + b - 1 - c) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ kap * ((1 - a) * (u1 + u0 - b) + (3 - a - c) * (a + b - 1 - c)) :=
    mul_nonneg hkap (add_nonneg h1 h2)
  have e : ((kap * (a + (1 - a) * a) + kap * (u1 + (1 - u1) * a)) +
        kap * (u0 + (1 - u0) * a)) + kap * (2 - c) * b - kap * ((1 + c) * (3 - c)) =
      kap * ((1 - a) * (u1 + u0 - b) + (3 - a - c) * (a + b - 1 - c)) := by
    first
      | linarith
      | grind
  exact sub_nonneg.mp (le_trans h3 (le_of_eq e.symm))

theorem reuse_scalar (kap c b : ℝ) :
    kap * (4 - c) * b ≤ ((0 + kap * b) + kap * b) + kap * (2 - c) * b :=
  le_of_eq (by first | linarith | grind)

/-- Section 1. If U and V satisfy a + b >= 1 + c in every state, the three components have total
mass kap (5 - c), witness success at least kap (1 + c)(3 - c), and reusable mass kap (4 - c)
that reproduces the coverage of V after refitting. -/
theorem universal_block {H A : Type} [Fintype A] (acc : H → A → Bool) (mu : A → ℝ)
    (nu : (Bool → A) → ℝ) (hmu : IsLottery mu) (hnu : IsLottery nu) (c kap : ℝ)
    (hc : c ≤ 1) (hkap : 0 ≤ kap)
    (hj : ∀ h, 1 + c ≤ (∑ a, mu a * hit acc h a) +
      ∑ F : Bool → A, nu F * pairCover acc F h) :
    Block acc (kap * (5 - c)) (kap * (4 - c)) (fun _ => kap * ((1 + c) * (3 - c)))
      (fun h => kap * (4 - c) * ∑ F : Bool → A, nu F * pairCover acc F h) := by
  have b1 := double_block acc mu hmu kap hkap
  have b2 := endpoint_block acc mu nu hmu hnu true kap hkap
  have b3 := endpoint_block acc mu nu hmu hnu false kap hkap
  have b4 := pair_block acc nu hnu (kap * (2 - c)) (kap * (2 - c))
    (mul_nonneg hkap (by linarith)) (le_refl _)
  refine block_mono (block_add acc (block_add acc (block_add acc b1 b2) b3) b4) ?_ ?_ ?_ ?_
  · first
      | linarith
      | grind
  · first
      | linarith
      | grind
  · intro h
    have ha : ∑ a, mu a * hit acc h a ≤ 1 :=
      lottery_average_le mu (fun a => hit acc h a) hmu.1 hmu.2 1 (fun a => hit_le_one acc h a)
    exact universal_scalar kap c (∑ a, mu a * hit acc h a)
      (∑ F : Bool → A, nu F * pairCover acc F h)
      (∑ F : Bool → A, nu F * hit acc h (F true))
      (∑ F : Bool → A, nu F * hit acc h (F false))
      hkap hc ha (cover_average_le acc nu hnu h) (hj h)
  · intro h
    exact reuse_scalar kap c (∑ F : Bool → A, nu F * pairCover acc F h)

/-- x is the optimal worst-state success of a randomized unpaid action, attained. -/
def IsUnassistedValue {H A : Type} [Fintype A] (acc : H → A → Bool) (x : ℝ) : Prop :=
  (∃ mu : A → ℝ, IsLottery mu ∧ ∀ h, x ≤ ∑ a, mu a * hit acc h a) ∧
    ∀ (mu : A → ℝ) (v : ℝ), IsLottery mu → (∀ h, v ≤ ∑ a, mu a * hit acc h a) → v ≤ x

/-- y is the optimal worst-state success at full purchase, attained, written through lotteries
over pairs with coverage questions. full_policy_le_value shows that arbitrary questions and
decoder lotteries cannot exceed it. -/
def IsFullValue {H A : Type} [Fintype A] (acc : H → A → Bool) (y : ℝ) : Prop :=
  (∃ nu : (Bool → A) → ℝ, IsLottery nu ∧
      ∀ h, y ≤ ∑ F : Bool → A, nu F * pairCover acc F h) ∧
    ∀ (nu : (Bool → A) → ℝ) (v : ℝ), IsLottery nu →
      (∀ h, v ≤ ∑ F : Bool → A, nu F * pairCover acc F h) → v ≤ y

/-- Some jointly designed policy of purchase probability q succeeds with probability t in every
state. Questions, decoder lotteries and the unpaid lottery are unrestricted. -/
def JointAttains {H A : Type} [Fintype A] (acc : H → A → Bool) (t q : ℝ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (ask : Q → H → Bool) (p : Q → ℝ)
    (gam : Q → (Bool → A) → ℝ) (mu : A → ℝ),
    (∀ f, 0 ≤ p f) ∧ (∑ f, p f = q) ∧ (∀ f, IsLottery (gam f)) ∧ IsLottery mu ∧
      ∀ h, t ≤ policyRefitSuccess acc ask p gam mu h

/-- Some refitted policy of purchase probability q attains t in every state while its question
lottery admits full-purchase success y - eta in every state and 0 <= p f <= lam f. -/
def AdmissibleRefit {H A : Type} [Fintype A] (acc : H → A → Bool) (y eta t q : ℝ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (ask : Q → H → Bool) (lam p : Q → ℝ)
    (phi gam : Q → (Bool → A) → ℝ) (mu : A → ℝ),
    IsLottery lam ∧ (∀ f, 0 ≤ p f ∧ p f ≤ lam f) ∧ (∀ f, IsLottery (phi f)) ∧
      (∀ f, IsLottery (gam f)) ∧ IsLottery mu ∧
      (∀ h, y - eta ≤ policyWitnessSuccess acc ask lam phi h) ∧
      (∀ h, t ≤ policyRefitSuccess acc ask p gam mu h) ∧ ∑ f, p f = q

/-- Witness success of a normalized block cannot exceed the full-purchase value. -/
theorem block_value_le {H A : Type} [Fintype A] {acc : H → A → Bool} {y q v : ℝ} {R : H → ℝ}
    (hy : IsFullValue acc y) (b : Block acc 1 q (fun _ => v) R) : v ≤ y := by
  rcases b with ⟨Q, i, ask, lam, p, full, dec, cap, l, s, w, r⟩
  have hlam : ∀ f, 0 ≤ lam f := fun f => le_trans (cap f).1 (cap f).2
  rcases push_lottery lam ⟨hlam, l⟩ full with ⟨n, hn, hv⟩
  refine hy.2 n v hn (fun h => ?_)
  have e : ∑ F : Bool → A, n F * pairCover acc F h = ∑ f, lam f * pairCover acc (full f) h :=
    hv (fun F => pairCover acc F h)
  have h1 : ∑ f, lam f * hit acc h (full f (ask f h)) ≤
      ∑ f, lam f * pairCover acc (full f) h :=
    Finset.sum_le_sum (fun f _ =>
      mul_le_mul_of_nonneg_left (hit_le_pairCover acc (full f) h (ask f h)) (hlam f))
  exact le_trans (w h) (le_trans h1 (le_of_eq e.symm))

/-- The full-purchase value is at least g(c) = (1 + c)(3 - c)/(5 - c), so the deficit D of
Section 1 is nonnegative. -/
theorem universal_value_gap {H A : Type} [Fintype A] (acc : H → A → Bool) (y c : ℝ)
    (hy : IsFullValue acc y) (mu : A → ℝ) (nu : (Bool → A) → ℝ) (hmu : IsLottery mu)
    (hnu : IsLottery nu) (hc : c ≤ 1)
    (hj : ∀ h, 1 + c ≤ (∑ a, mu a * hit acc h a) +
      ∑ F : Bool → A, nu F * pairCover acc F h) :
    0 ≤ (5 - c) * y - (1 + c) * (3 - c) := by
  have h5 : 0 < 5 - c := by linarith
  rcases (⟨1 / (5 - c), quotient_mul_cancel 1 (5 - c) h5.ne'⟩ :
      ∃ kap : ℝ, kap * (5 - c) = 1) with ⟨kap, hkap⟩
  have hk0 : 0 ≤ kap := by
    refine not_lt.mp (fun hn => ?_)
    have h1 := mul_neg_of_neg_of_pos hn h5
    linarith
  have b := universal_block acc mu nu hmu hnu c kap hc hk0 hj
  rw [hkap] at b
  have h1 : kap * ((1 + c) * (3 - c)) ≤ y := block_value_le hy b
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt h5)
  have h3 : (5 - c) * (kap * ((1 + c) * (3 - c))) =
      (kap * (5 - c)) * ((1 + c) * (3 - c)) := by
    first
      | linarith
      | grind
  rw [h3, hkap, one_mul] at h2
  exact sub_nonneg.mpr h2

/-- Paid success under arbitrary questions is at most the coverage of the induced pair weights. -/
theorem induced_cover {H A Q : Type} [Fintype A] [Fintype Q] (acc : H → A → Bool)
    (ask : Q → H → Bool) (p : Q → ℝ) (hp : ∀ f, 0 ≤ p f) (gam : Q → (Bool → A) → ℝ)
    (hgam : ∀ f G, 0 ≤ gam f G) (h : H) :
    ∑ f, p f * ∑ G : Bool → A, gam f G * hit acc h (G (ask f h)) ≤
      ∑ G : Bool → A, (∑ f, p f * gam f G) * pairCover acc G h := by
  have e1 : ∀ G : Bool → A, (∑ f, p f * gam f G) * pairCover acc G h =
      ∑ f, p f * (gam f G * pairCover acc G h) := by
    intro G
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun f _ => mul_assoc _ _ _)
  have e2 : ∀ f, p f * ∑ G : Bool → A, gam f G * pairCover acc G h =
      ∑ G : Bool → A, p f * (gam f G * pairCover acc G h) := by
    intro f
    rw [Finset.mul_sum]
  have s1 : ∑ G : Bool → A, (∑ f, p f * gam f G) * pairCover acc G h =
      ∑ G : Bool → A, ∑ f, p f * (gam f G * pairCover acc G h) :=
    Finset.sum_congr rfl (fun G _ => e1 G)
  have s2 : ∑ f, p f * ∑ G : Bool → A, gam f G * pairCover acc G h =
      ∑ f, ∑ G : Bool → A, p f * (gam f G * pairCover acc G h) :=
    Finset.sum_congr rfl (fun f _ => e2 f)
  have s3 : ∑ G : Bool → A, ∑ f, p f * (gam f G * pairCover acc G h) =
      ∑ f, ∑ G : Bool → A, p f * (gam f G * pairCover acc G h) := Finset.sum_comm
  have s4 : ∑ f, p f * ∑ G : Bool → A, gam f G * hit acc h (G (ask f h)) ≤
      ∑ f, p f * ∑ G : Bool → A, gam f G * pairCover acc G h :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun G _ =>
        mul_le_mul_of_nonneg_left (hit_le_pairCover acc G h (ask f h)) (hgam f G))) (hp f))
  exact le_trans s4 (le_of_eq (s2.trans (s3.symm.trans s1.symm)))

theorem induced_total {A Q : Type} [Fintype A] [Fintype Q] (p : Q → ℝ)
    (gam : Q → (Bool → A) → ℝ) (ht : ∀ f, ∑ G : Bool → A, gam f G = 1) :
    ∑ G : Bool → A, ∑ f, p f * gam f G = ∑ f, p f := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.mul_sum, ht f, mul_one]

/-- No full-purchase policy with arbitrary questions and decoder lotteries exceeds y. -/
theorem full_policy_le_value {H A Q : Type} [Fintype A] [Fintype Q] (acc : H → A → Bool)
    (y v : ℝ) (hy : IsFullValue acc y) (ask : Q → H → Bool) (lam : Q → ℝ)
    (phi : Q → (Bool → A) → ℝ) (hlam : IsLottery lam) (hphi : ∀ f, IsLottery (phi f))
    (hv : ∀ h, v ≤ policyWitnessSuccess acc ask lam phi h) : v ≤ y := by
  refine hy.2 (fun F => ∑ f, lam f * phi f F) v ⟨?_, ?_⟩ (fun h => ?_)
  · intro F
    exact Finset.sum_nonneg (fun f _ => mul_nonneg (hlam.1 f) ((hphi f).1 F))
  · exact (induced_total lam phi (fun f => (hphi f).2)).trans hlam.2
  · exact le_trans (hv h) (induced_cover acc ask lam hlam.1 phi (fun f => (hphi f).1) h)

/-- A joint policy at purchase probability one half yields the unpaid lottery U and the paid pair
lottery V of Section 1 with a + b >= 2 t in every state. -/
theorem joint_half_lotteries {H A : Type} [Fintype A] (acc : H → A → Bool) (t : ℝ)
    (hjoint : JointAttains acc t (1 / 2)) :
    ∃ (mu : A → ℝ) (nu : (Bool → A) → ℝ), IsLottery mu ∧ IsLottery nu ∧
      ∀ h, 2 * t ≤ (∑ a, mu a * hit acc h a) + ∑ F : Bool → A, nu F * pairCover acc F h := by
  rcases hjoint with ⟨Q, i, ask, p, gam, mu, hp, hq, hgam, hmu, ht⟩
  refine ⟨mu, fun G => 2 * ∑ f, p f * gam f G, hmu, ⟨?_, ?_⟩, ?_⟩
  · intro G
    exact mul_nonneg (by linarith)
      (Finset.sum_nonneg (fun f _ => mul_nonneg (hp f) ((hgam f).1 G)))
  · have a1 : ∑ G : Bool → A, 2 * ∑ f, p f * gam f G =
        2 * ∑ G : Bool → A, ∑ f, p f * gam f G := by
      rw [Finset.mul_sum]
    rw [induced_total p gam (fun f => (hgam f).2), hq] at a1
    exact a1.trans (by first | linarith | grind)
  · intro h
    have h1 := ht h
    unfold policyRefitSuccess at h1
    rw [hq] at h1
    have h2 := induced_cover acc ask p hp gam (fun f => (hgam f).1) h
    have e : ∑ G : Bool → A, (2 * ∑ f, p f * gam f G) * pairCover acc G h =
        2 * ∑ G : Bool → A, (∑ f, p f * gam f G) * pairCover acc G h := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun G _ => by first | linarith | grind)
    have g : 2 * t ≤ (∑ a, mu a * hit acc h a) +
        ∑ G : Bool → A, (2 * ∑ f, p f * gam f G) * pairCover acc G h := by
      rw [e]
      linarith
    exact g

/-- Section 2 bounds on the unassisted value, x >= (1 + c)/3 and x >= c with c = 2 t - 1. Both
are obtained from explicit unpaid lotteries, without a minimax theorem. -/
theorem unassisted_lower_bounds {H A : Type} [Fintype A] (acc : H → A → Bool) (x t : ℝ)
    (hx : IsUnassistedValue acc x) (mu : A → ℝ) (nu : (Bool → A) → ℝ) (hmu : IsLottery mu)
    (hnu : IsLottery nu)
    (hj : ∀ h, 2 * t ≤ (∑ a, mu a * hit acc h a) +
      ∑ F : Bool → A, nu F * pairCover acc F h) :
    2 * t ≤ 3 * x ∧ 2 * t - 1 ≤ x := by
  refine ⟨?_, ?_⟩
  · rcases push_lottery nu hnu (fun F : Bool → A => F true) with ⟨n1, hn1, v1⟩
    rcases push_lottery nu hnu (fun F : Bool → A => F false) with ⟨n0, hn0, v0⟩
    rcases mix_lotteries n1 n0 hn1 hn0 1 1 2 zero_le_one zero_le_one
      (by linarith) (by linarith) with ⟨n2, hn2, v2⟩
    rcases mix_lotteries mu n2 hmu hn2 1 2 3 zero_le_one (by linarith)
      (by linarith) (by linarith) with ⟨n3, hn3, v3⟩
    have key : 2 * t / 3 ≤ x := by
      refine hx.2 n3 (2 * t / 3) hn3 (fun h => ?_)
      have g1 := hj h
      have g2 := cover_average_le acc nu hnu h
      have e1 : ∑ a, n1 a * hit acc h a = ∑ F : Bool → A, nu F * hit acc h (F true) :=
        v1 (fun a => hit acc h a)
      have e0 : ∑ a, n0 a * hit acc h a = ∑ F : Bool → A, nu F * hit acc h (F false) :=
        v0 (fun a => hit acc h a)
      have e2 : 2 * ∑ a, n2 a * hit acc h a =
          1 * (∑ a, n1 a * hit acc h a) + 1 * ∑ a, n0 a * hit acc h a :=
        v2 (fun a => hit acc h a)
      have e3 : 3 * ∑ a, n3 a * hit acc h a =
          1 * (∑ a, mu a * hit acc h a) + 2 * ∑ a, n2 a * hit acc h a :=
        v3 (fun a => hit acc h a)
      linarith
    linarith
  · refine hx.2 mu (2 * t - 1) hmu (fun h => ?_)
    have g1 := hj h
    have g2 : ∑ F : Bool → A, nu F * pairCover acc F h ≤ 1 :=
      lottery_average_le nu (fun F => pairCover acc F h) hnu.1 hnu.2 1
        (fun F => pairCover_le_one acc F h)
    linarith

/-- Section 2 stability on the branch c <= 1/2, using x >= (1 + c)/3. -/
theorem purchase_stability_low (x y c s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmix : s * y + (1 - s) * x = (1 + c) / 2) (hx1 : 1 + c ≤ 3 * x)
    (hc0 : 0 < 1 + c) (hc1 : c < 1) (hlow : 2 * c ≤ 1)
    (hK : 0 ≤ (5 - c) * y - (1 + c) * (3 - c)) :
    28 * (s * ((5 - c) * y - (1 + c) * (3 - c))) ≤ 3 * ((3 - 4 * s) * (4 - c)) := by
  have h5 : 0 ≤ s * ((5 - c) * y - (1 + c) * (3 - c)) := mul_nonneg hs0 hK
  · have h1 : 0 ≤ (1 - s) * (3 * x - (1 + c)) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 + c) * (1 + 2 * s) - 6 * (s * y) := by linarith
    have h3 : 0 ≤ (5 - c) * ((1 + c) * (1 + 2 * s) - 6 * (s * y)) :=
      mul_nonneg (by linarith) h2
    have e4 : (1 + c) * (5 - c - 8 * s + 4 * (c * s)) -
        6 * (s * ((5 - c) * y - (1 + c) * (3 - c))) =
        (5 - c) * ((1 + c) * (1 + 2 * s) - 6 * (s * y)) := by
      first
        | linarith
        | grind
    have h4 := le_trans h3 (le_of_eq e4.symm)
    have h6 : 0 ≤ (1 + c) * (5 - c - 8 * s + 4 * (c * s)) := by linarith
    have h7 : 0 ≤ 5 - c - 8 * s + 4 * (c * s) := by
      refine not_lt.mp (fun hn => ?_)
      exact absurd h6 (not_le.mpr (mul_neg_of_pos_of_neg hc0 hn))
    have h8 : 0 ≤ (1 - 2 * c) * (7 * (5 - c - 8 * s + 4 * (c * s)) + 3 + 24 * s) :=
      mul_nonneg (by linarith) (by linarith)
    have e8 : 9 * ((3 - 4 * s) * (4 - c)) -
        14 * ((1 + c) * (5 - c - 8 * s + 4 * (c * s))) =
        (1 - 2 * c) * (7 * (5 - c - 8 * s + 4 * (c * s)) + 3 + 24 * s) := by
      first
        | linarith
        | grind
    have h9 := le_trans h8 (le_of_eq e8.symm)
    linarith

/-- Section 2 stability on the branch c > 1/2, using x >= c. -/
theorem purchase_stability_high (x y c s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmix : s * y + (1 - s) * x = (1 + c) / 2) (hx2 : c ≤ x)
    (hc1 : c < 1) (hhigh : 1 < 2 * c)
    (hK : 0 ≤ (5 - c) * y - (1 + c) * (3 - c)) :
    28 * (s * ((5 - c) * y - (1 + c) * (3 - c))) ≤ 3 * ((3 - 4 * s) * (4 - c)) := by
    have h5 : 0 ≤ s * ((5 - c) * y - (1 + c) * (3 - c)) := mul_nonneg hs0 hK
    have h1 : 0 ≤ (1 - s) * (x - c) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - c + 2 * (c * s)) - 2 * (s * y) := by linarith
    have h3 : 0 ≤ (5 - c) * ((1 - c + 2 * (c * s)) - 2 * (s * y)) :=
      mul_nonneg (by linarith) h2
    have e4 : (1 - c) * (5 - c - 6 * s) -
        2 * (s * ((5 - c) * y - (1 + c) * (3 - c))) =
        (5 - c) * ((1 - c + 2 * (c * s)) - 2 * (s * y)) := by
      first
        | linarith
        | grind
    have h4 := le_trans h3 (le_of_eq e4.symm)
    have h6 : 0 ≤ (1 - c) * (5 - c - 6 * s) := by linarith
    have hc2 : 0 < 1 - c := by linarith
    have h7 : 0 ≤ 5 - c - 6 * s := by
      refine not_lt.mp (fun hn => ?_)
      exact absurd h6 (not_le.mpr (mul_neg_of_pos_of_neg hc2 hn))
    have h8 : 0 ≤ (2 * c - 1) * (34 - 36 * s - 7 * c) :=
      mul_nonneg (by linarith) (by linarith)
    have e8 : 3 * ((3 - 4 * s) * (4 - c)) - 14 * ((1 - c) * (5 - c - 6 * s)) =
        (2 * c - 1) * (34 - 36 * s - 7 * c) := by
      first
        | linarith
        | grind
    have h9 := le_trans h8 (le_of_eq e8.symm)
    linarith

/-- Section 2 stability over the reals, division free. With K = (5 - c) y - (1 + c)(3 - c) and
D = K/(4 - c), the conclusion is 7 s D <= 3 (3/4 - s). -/
theorem purchase_stability (x y c s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmix : s * y + (1 - s) * x = (1 + c) / 2) (hx1 : 1 + c ≤ 3 * x) (hx2 : c ≤ x)
    (hc0 : 0 < 1 + c) (hc1 : c < 1) (hK : 0 ≤ (5 - c) * y - (1 + c) * (3 - c)) :
    28 * (s * ((5 - c) * y - (1 + c) * (3 - c))) ≤ 3 * ((3 - 4 * s) * (4 - c)) := by
  by_cases hlow : 2 * c ≤ 1
  · exact purchase_stability_low x y c s hs0 hs1 hmix hx1 hc0 hc1 hlow hK
  · exact purchase_stability_high x y c s hs0 hs1 hmix hx2 hc1 (not_le.mp hlow) hK

/-- The tuning equation in the scaled slack u = eta/3, where it has integer coefficients. -/
theorem scaled_root (eta S : ℝ) (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) :
    2 * (S * S) = 21 * (eta / 3 * (1 + 14 * (eta / 3))) := by
  rw [hS2]
  first
    | linarith
    | grind

theorem small_root_scaled (u S : ℝ) (hu : 0 ≤ u) (hsmall : 30000 * u ≤ 1)
    (hS2 : 2 * (S * S) = 21 * (u * (1 + 14 * u))) : 4 * S ≤ 1 := by
  refine not_lt.mp (fun hn => ?_)
  have h1 : 0 < (4 * S - 1) * (4 * S + 1) := mul_pos (by linarith) (by linarith)
  have h2 : 0 ≤ u * (1 - 30000 * u) := mul_nonneg hu (by linarith)
  linarith

theorem small_root (eta S : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000)
    (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) : S ≤ 1 / 4 := by
  have h := small_root_scaled (eta / 3) S (by linarith) (by linarith) (scaled_root eta S hS2)
  linarith

/-- Division-free core of the optimization over d, with u = eta/3 and s = 3/4 - d. The square
(2 (1 + 14 u) d - S)^2 >= 0 gives 8 (1 + 14 u) d^2 - 8 S d + 21 u >= 0. -/
theorem optimized_core (u S d m : ℝ) (hu : 0 ≤ u)
    (hS2 : 2 * (S * S) = 21 * (u * (1 + 14 * u))) (hd : 0 < d) (hd4 : 4 * d ≤ 1)
    (hm : 7 * ((3 - 4 * d) * u) ≤ 4 * (d * m)) :
    2 * S ≤ 28 * u + 2 * d + m * (1 - 4 * d) := by
  have h1 : 0 ≤ (2 * ((1 + 14 * u) * d) - S) * (2 * ((1 + 14 * u) * d) - S) :=
    mul_self_nonneg _
  have h2 : 0 ≤ (1 + 14 * u) * (8 * ((1 + 14 * u) * (d * d)) - 8 * (S * d) + 21 * u) := by
    linarith
  have hL : 0 < 1 + 14 * u := by linarith
  have h3 : 0 ≤ 8 * ((1 + 14 * u) * (d * d)) - 8 * (S * d) + 21 * u := by
    refine not_lt.mp (fun hn => ?_)
    exact absurd h2 (not_le.mpr (mul_neg_of_pos_of_neg hL hn))
  have h4 : 0 ≤ (1 - 4 * d) * (4 * (d * m) - 7 * ((3 - 4 * d) * u)) :=
    mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ d * (28 * u + 2 * d + m * (1 - 4 * d) - 2 * S) := by linarith
  have h6 : 0 ≤ 28 * u + 2 * d + m * (1 - 4 * d) - 2 * S := by
    refine not_lt.mp (fun hn => ?_)
    exact absurd h5 (not_le.mpr (mul_neg_of_pos_of_neg hd hn))
  linarith

/-- Section 3 optimization over d without square roots. S is any real with
S^2 = (7 eta/2)(1 + 14 eta/3), in particular the nonnegative root. -/
theorem optimized_rate (eta S s d m : ℝ) (heta : 0 ≤ eta)
    (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) (hd : 0 < d) (hsd : s = 3 / 4 - d)
    (hs2 : 1 ≤ 2 * s) (hm : 7 * (s * eta) ≤ 3 * (d * m)) :
    s - m * (2 * s - 1) ≤ 3 / 4 + 14 * eta / 3 - S := by
  subst hsd
  have h := optimized_core (eta / 3) S d m (by linarith) (scaled_root eta S hS2) hd
    (by linarith) (by linarith)
  linarith

/-- Section 3 choice of the reusable mass m = kap f, equal to min(1/2, eta/D) with D = K/f.
The saturated case includes D = 0, and eta = 0 with D > 0 gives m = 0. -/
theorem scalar_tuning_core (K f eta s S : ℝ) (hf : 0 < f) (hK : 0 ≤ K) (hs : 0 < s)
    (hstab : 28 * (s * K) ≤ 3 * ((3 - 4 * s) * f)) (heta : 0 ≤ eta) (hS4 : S ≤ 1 / 4)
    (hopt : ∀ m : ℝ, 0 < 3 / 4 - s → 1 ≤ 2 * s → 7 * (s * eta) ≤ 3 * ((3 / 4 - s) * m) →
      s - m * (2 * s - 1) ≤ 3 / 4 + 14 * eta / 3 - S) :
    ∃ kap : ℝ, 0 ≤ kap ∧ 2 * (kap * f) ≤ 1 ∧ kap * K ≤ eta ∧
      kap * f + (1 - 2 * (kap * f)) * s < 1 ∧
      kap * f + (1 - 2 * (kap * f)) * s ≤ 3 / 4 + 14 * eta / 3 - S := by
  have hsK : 0 ≤ s * K := mul_nonneg (le_of_lt hs) hK
  have hs34 : 4 * s ≤ 3 := by
    refine not_lt.mp (fun hn => ?_)
    have h1 := mul_pos (sub_pos.mpr hn) hf
    linarith
  have hrate : ∀ kap : ℝ, 0 ≤ kap → 2 * (kap * f) ≤ 1 →
      kap * f + (1 - 2 * (kap * f)) * s < 1 := by
    intro kap hk hcap
    have h1 : 0 ≤ (1 - 2 * (kap * f)) * (3 - 4 * s) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ kap * f := mul_nonneg hk (le_of_lt hf)
    linarith
  by_cases hcase : K ≤ 2 * (eta * f)
  · rcases (⟨1 / 2 / f, quotient_mul_cancel (1 / 2) f hf.ne'⟩ :
        ∃ kap : ℝ, kap * f = 1 / 2) with ⟨kap, hkap⟩
    have hk0 : 0 ≤ kap := by
      refine not_lt.mp (fun hn => ?_)
      have h1 := mul_neg_of_neg_of_pos hn hf
      linarith
    have hcap : 2 * (kap * f) ≤ 1 := by linarith
    refine ⟨kap, hk0, hcap, ?_, hrate kap hk0 hcap, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hcase hk0
      have h2 : kap * (2 * (eta * f)) = 2 * (kap * f) * eta := by
        first
          | linarith
          | grind
      rw [h2, hkap] at h1
      linarith
    · rw [hkap]
      linarith
  · have hK2 : 2 * (eta * f) < K := not_le.mp hcase
    have h0 : 0 ≤ 2 * (eta * f) := mul_nonneg (by linarith) (mul_nonneg heta (le_of_lt hf))
    have hKpos : 0 < K := lt_of_le_of_lt h0 hK2
    rcases (⟨eta / K, quotient_mul_cancel eta K hKpos.ne'⟩ :
        ∃ kap : ℝ, kap * K = eta) with ⟨kap, hkap⟩
    have hk0 : 0 ≤ kap := by
      refine not_lt.mp (fun hn => ?_)
      have h1 := mul_neg_of_neg_of_pos hn hKpos
      linarith
    have hcap : 2 * (kap * f) ≤ 1 := by
      refine not_lt.mp (fun hn => ?_)
      have h1 := mul_pos (sub_pos.mpr hn) hKpos
      have h2 : (2 * (kap * f) - 1) * K = 2 * (kap * K * f) - K := by
        first
          | linarith
          | grind
      rw [h2, hkap] at h1
      linarith
    refine ⟨kap, hk0, hcap, le_of_eq hkap, hrate kap hk0 hcap, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hstab hk0
    have h2 : kap * (28 * (s * K)) = 28 * (s * (kap * K)) := by
      first
        | linarith
        | grind
    have h3 : kap * (3 * ((3 - 4 * s) * f)) = 12 * ((3 / 4 - s) * (kap * f)) := by
      first
        | linarith
        | grind
    rw [h2, h3, hkap] at h1
    by_cases hhalf : 1 ≤ 2 * s
    · have hd : 0 < 3 / 4 - s := by
        refine not_le.mp (fun hn => ?_)
        have h4 : 0 ≤ (4 * s - 3) * f := mul_nonneg (by linarith) (le_of_lt hf)
        have h5 := mul_pos hs hKpos
        linarith
      have h6 := hopt (kap * f) hd hhalf (by linarith)
      linarith
    · have h4 : 2 * s < 1 := not_le.mp hhalf
      have h5 : 0 ≤ (1 - 2 * (kap * f)) * (1 - 2 * s) :=
        mul_nonneg (by linarith) (by linarith)
      linarith

/-- The choice of reusable mass with both premises of scalar_tuning_core discharged from the
tuning equation for S. -/
theorem scalar_tuning (K f eta s S : ℝ) (hf : 0 < f) (hK : 0 ≤ K) (hs : 0 < s)
    (hstab : 28 * (s * K) ≤ 3 * ((3 - 4 * s) * f)) (heta : 0 ≤ eta)
    (hsmall : eta ≤ 1 / 10000) (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) :
    ∃ kap : ℝ, 0 ≤ kap ∧ 2 * (kap * f) ≤ 1 ∧ kap * K ≤ eta ∧
      kap * f + (1 - 2 * (kap * f)) * s < 1 ∧
      kap * f + (1 - 2 * (kap * f)) * s ≤ 3 / 4 + 14 * eta / 3 - S := by
  refine scalar_tuning_core K f eta s S hf hK hs hstab heta
    (small_root eta S heta hsmall hS2) ?_
  intro m hd hhalf hm
  exact optimized_rate eta S s (3 / 4 - s) m heta hS2 hd (by linarith) hhalf hm

/-- A normalized block together with an unpaid lottery is a member of the original refitted
policy class, with point-mass decoder lotteries. -/
theorem block_to_policy {H A : Type} [Fintype A] {acc : H → A → Bool} {q y eta t : ℝ}
    {W R : H → ℝ} (b : Block acc 1 q W R) (mu : A → ℝ) (hmu : IsLottery mu)
    (hW : ∀ h, y - eta ≤ W h)
    (hR : ∀ h, t ≤ R h + (1 - q) * ∑ a, mu a * hit acc h a) :
    AdmissibleRefit acc y eta t q := by
  rcases b with ⟨Q, i, ask, lam, p, full, dec, cap, l, s, w, r⟩
  have hF : ∀ f : Q, ∃ m : (Bool → A) → ℝ, IsLottery m ∧
      ∀ v : (Bool → A) → ℝ, ∑ F : Bool → A, m F * v F = v (full f) :=
    fun f => exists_point_lottery (full f)
  have hG : ∀ f : Q, ∃ m : (Bool → A) → ℝ, IsLottery m ∧
      ∀ v : (Bool → A) → ℝ, ∑ F : Bool → A, m F * v F = v (dec f) :=
    fun f => exists_point_lottery (dec f)
  refine ⟨Q, i, ask, lam, p, fun f => (hF f).choose, fun f => (hG f).choose, mu, ⟨?_, l⟩, cap,
    fun f => (hF f).choose_spec.1, fun f => (hG f).choose_spec.1, hmu, ?_, ?_, s⟩
  · intro f
    exact le_trans (cap f).1 (cap f).2
  · intro h
    have e : ∑ f, lam f * ∑ F : Bool → A, (hF f).choose F * hit acc h (F (ask f h)) =
        ∑ f, lam f * hit acc h (full f (ask f h)) := by
      apply Finset.sum_congr rfl
      intro f _
      exact congrArg (fun z => lam f * z)
        ((hF f).choose_spec.2 (fun F => hit acc h (F (ask f h))))
    have g : y - eta ≤ ∑ f, lam f * ∑ F : Bool → A, (hF f).choose F * hit acc h (F (ask f h)) :=
      le_trans (hW h) (le_trans (w h) (le_of_eq e.symm))
    exact g
  · intro h
    have e : ∑ f, p f * ∑ G : Bool → A, (hG f).choose G * hit acc h (G (ask f h)) =
        ∑ f, p f * hit acc h (dec f (ask f h)) := by
      apply Finset.sum_congr rfl
      intro f _
      exact congrArg (fun z => p f * z)
        ((hG f).choose_spec.2 (fun F => hit acc h (F (ask f h))))
    have h1 := r h
    have h2 := hR h
    have g : t ≤ (∑ f, p f * ∑ G : Bool → A, (hG f).choose G * hit acc h (G (ask f h))) +
        (1 - ∑ f, p f) * ∑ a, mu a * hit acc h a := by
      rw [e, s]
      linarith
    exact g

theorem target_scalar (m s x y c a b ux cy T U : ℝ) (hm : 0 ≤ m) (hl : 0 ≤ (1 - 2 * m) * s)
    (hr : 0 ≤ (1 - 2 * m) * (1 - s)) (hmix : s * y + (1 - s) * x = (1 + c) / 2)
    (h1 : 1 + c ≤ a + b) (h2 : x ≤ ux) (h3 : y ≤ cy)
    (e : T * U = m * a + (1 - 2 * m) * (1 - s) * ux) :
    (1 + c) / 2 ≤ m * b + (1 - 2 * m) * s * cy + T * U := by
  have g1 := mul_le_mul_of_nonneg_left h1 hm
  have g2 := mul_le_mul_of_nonneg_left h2 hr
  have g3 := mul_le_mul_of_nonneg_left h3 hl
  have g4 : (1 - 2 * m) * (s * y + (1 - s) * x) = (1 - 2 * m) * ((1 + c) / 2) := by rw [hmix]
  rw [e]
  linarith

/-- Section 3 policy. Mixing the universal lottery with a full-purchase optimum and thinning
within the available masses gives purchase probability m + (1 - 2 m) s with m = kap (4 - c). -/
theorem refit_policy_exists {H A : Type} [Fintype A] (acc : H → A → Bool)
    (x y c eta s kap : ℝ) (mu mux : A → ℝ) (nu nuy : (Bool → A) → ℝ)
    (hmu : IsLottery mu) (hmux : IsLottery mux) (hnu : IsLottery nu) (hnuy : IsLottery nuy)
    (hxv : ∀ h, x ≤ ∑ a, mux a * hit acc h a)
    (hyv : ∀ h, y ≤ ∑ F : Bool → A, nuy F * pairCover acc F h)
    (hj : ∀ h, 1 + c ≤ (∑ a, mu a * hit acc h a) +
      ∑ F : Bool → A, nu F * pairCover acc F h)
    (hc : c ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hmix : s * y + (1 - s) * x = (1 + c) / 2)
    (hkap : 0 ≤ kap) (hcap : 2 * (kap * (4 - c)) ≤ 1)
    (hdef : kap * ((5 - c) * y - (1 + c) * (3 - c)) ≤ eta)
    (hlt : kap * (4 - c) + (1 - 2 * (kap * (4 - c))) * s < 1) :
    AdmissibleRefit acc y eta ((1 + c) / 2)
      (kap * (4 - c) + (1 - 2 * (kap * (4 - c))) * s) := by
  have hm : 0 ≤ kap * (4 - c) := mul_nonneg hkap (by linarith)
  have hl : 0 ≤ (1 - 2 * (kap * (4 - c))) * s := mul_nonneg (by linarith) hs0
  have hr : 0 ≤ (1 - 2 * (kap * (4 - c))) * (1 - s) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ kap * (3 - c) := mul_nonneg hkap (by linarith)
  have hw : (1 - 2 * (kap * (4 - c))) * s ≤ 1 - kap * (5 - c) := by linarith
  have hrest : 0 ≤ 1 - kap * (5 - c) := le_trans hl hw
  have b1 := universal_block acc mu nu hmu hnu c kap hc hkap hj
  have b2 := pair_block acc nuy hnuy (1 - kap * (5 - c))
    ((1 - 2 * (kap * (4 - c))) * s) hl hw
  have hW : ∀ h : H, y - eta ≤ kap * ((1 + c) * (3 - c)) +
      (1 - kap * (5 - c)) * ∑ F : Bool → A, nuy F * pairCover acc F h := by
    intro h
    have g := mul_le_mul_of_nonneg_left (hyv h) hrest
    have g2 : y - eta ≤ kap * ((1 + c) * (3 - c)) + (1 - kap * (5 - c)) * y := by linarith
    exact le_trans g2 (add_le_add (le_refl _) g)
  have b3 : Block acc 1 (kap * (4 - c) + (1 - 2 * (kap * (4 - c))) * s) (fun _ => y - eta)
      (fun h => kap * (4 - c) * (∑ F : Bool → A, nu F * pairCover acc F h) +
        (1 - 2 * (kap * (4 - c))) * s * ∑ F : Bool → A, nuy F * pairCover acc F h) :=
    block_mono (block_add acc b1 b2) (by first | linarith | grind) rfl hW (fun h => le_refl _)
  have hT : kap * (4 - c) + (1 - 2 * (kap * (4 - c))) * (1 - s) =
      1 - (kap * (4 - c) + (1 - 2 * (kap * (4 - c))) * s) := by
    first
      | linarith
      | grind
  rcases mix_lotteries mu mux hmu hmux (kap * (4 - c))
    ((1 - 2 * (kap * (4 - c))) * (1 - s))
    (1 - (kap * (4 - c) + (1 - 2 * (kap * (4 - c))) * s)) hm hr (by linarith) hT with ⟨mu', hmu', hv⟩
  refine block_to_policy b3 mu' hmu' (fun h => le_refl _) ?_
  intro h
  exact target_scalar (kap * (4 - c)) s x y c (∑ a, mu a * hit acc h a)
    (∑ F : Bool → A, nu F * pairCover acc F h) (∑ a, mux a * hit acc h a)
    (∑ F : Bool → A, nuy F * pairCover acc F h)
    (1 - (kap * (4 - c) + (1 - 2 * (kap * (4 - c))) * s)) (∑ a, mu' a * hit acc h a)
    hm hl hr hmix (hj h) (hxv h) (hyv h) (hv (fun a => hit acc h a))

theorem refit_rate_core {H A : Type} [Fintype A] (acc : H → A → Bool) (x y c eta S : ℝ)
    (mu mux : A → ℝ) (nu nuy : (Bool → A) → ℝ)
    (hmu : IsLottery mu) (hmux : IsLottery mux) (hnu : IsLottery nu) (hnuy : IsLottery nuy)
    (hxv : ∀ h, x ≤ ∑ a, mux a * hit acc h a)
    (hyv : ∀ h, y ≤ ∑ F : Bool → A, nuy F * pairCover acc F h)
    (hj : ∀ h, 1 + c ≤ (∑ a, mu a * hit acc h a) +
      ∑ F : Bool → A, nu F * pairCover acc F h)
    (hx1 : 1 + c ≤ 3 * x) (hx2 : c ≤ x) (hxt : 2 * x < 1 + c) (hty : 1 + c ≤ 2 * y)
    (hK : 0 ≤ (5 - c) * y - (1 + c) * (3 - c))
    (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000)
    (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) :
    ∃ q : ℝ, AdmissibleRefit acc y eta ((1 + c) / 2) q ∧ q ≤ 3 / 4 + 14 * eta / 3 - S := by
  have hc1 : c < 1 := by linarith
  have hc0 : 0 < 1 + c := by linarith
  have hyx : 0 < y - x := by linarith
  have hf : 0 < 4 - c := by linarith
  rcases (⟨((1 + c) / 2 - x) / (y - x),
      quotient_mul_cancel ((1 + c) / 2 - x) (y - x) hyx.ne'⟩ :
      ∃ s : ℝ, s * (y - x) = (1 + c) / 2 - x) with ⟨s, hs⟩
  have hs0 : 0 < s := by
    refine not_le.mp (fun hn => ?_)
    have h1 : 0 ≤ (0 - s) * (y - x) := mul_nonneg (by linarith) (le_of_lt hyx)
    linarith
  have hs1 : s ≤ 1 := by
    refine not_lt.mp (fun hn => ?_)
    have h1 := mul_pos (sub_pos.mpr hn) hyx
    linarith
  have hmix : s * y + (1 - s) * x = (1 + c) / 2 := by linarith
  have hstab := purchase_stability x y c s (le_of_lt hs0) hs1 hmix hx1 hx2 hc0 hc1 hK
  rcases scalar_tuning ((5 - c) * y - (1 + c) * (3 - c)) (4 - c) eta s S hf hK hs0 hstab heta
      hsmall hS2 with ⟨kap, hkap0, hcap, hdef, hlt, hq⟩
  exact ⟨kap * (4 - c) + (1 - 2 * (kap * (4 - c))) * s,
    refit_policy_exists acc x y c eta s kap mu mux nu nuy hmu hmux hnu hnuy hxv hyv hj
      (le_of_lt hc1) (le_of_lt hs0) hs1 hmix hkap0 hcap hdef hlt, hq⟩

/-- Upper half of the refitting theorem, for every binary problem with finitely many actions.
Let x and y be the optimal unassisted and full-purchase values, x < t <= y, and suppose a joint
policy of purchase probability 1/2 attains t in every state. For 0 <= eta <= 1/10000 some
refitted policy on an eta-eligible question lottery attains t in every state, respects
0 <= p f <= lam f, and buys with probability at most 3/4 + 14 eta/3 - S, where
S^2 = (7 eta/2)(1 + 14 eta/3). -/
theorem refit_rate_upper_bound {H A : Type} [Fintype A] (acc : H → A → Bool)
    (x y t eta S : ℝ) (hx : IsUnassistedValue acc x) (hy : IsFullValue acc y)
    (hxt : x < t) (hty : t ≤ y) (hjoint : JointAttains acc t (1 / 2))
    (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000)
    (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) :
    ∃ q : ℝ, AdmissibleRefit acc y eta t q ∧ q ≤ 3 / 4 + 14 * eta / 3 - S := by
  rcases joint_half_lotteries acc t hjoint with ⟨mu, nu, hmu, hnu, hj⟩
  rcases unassisted_lower_bounds acc x t hx mu nu hmu hnu hj with ⟨hlow1, hlow2⟩
  rcases hx.1 with ⟨mux, hmux, hxv⟩
  rcases hy.1 with ⟨nuy, hnuy, hyv⟩
  have hj2 : ∀ h, 1 + (2 * t - 1) ≤ (∑ a, mu a * hit acc h a) +
      ∑ F : Bool → A, nu F * pairCover acc F h := by
    intro h
    have h1 := hj h
    linarith
  have hc1 : 2 * t - 1 ≤ 1 := by linarith
  have hK := universal_value_gap acc y (2 * t - 1) hy mu nu hmu hnu hc1 hj2
  have h := refit_rate_core acc x y (2 * t - 1) eta S mu mux nu nuy hmu hmux hnu hnuy hxv hyv
    hj2 (by linarith) hlow2 (by linarith) (by linarith) hK heta hsmall hS2
  have e : (1 + (2 * t - 1)) / 2 = t := by
    first
      | linarith
      | grind
  rw [e] at h
  exact h

/-- The Section 5 lower bound restated on the same policy predicate as refit_rate_upper_bound. -/
theorem admissible_refit_lower_bound {H A : Type} [Fintype H] [Fintype A]
    (acc : H → A → Bool) (rho beta : H → ℝ)
    (hrho : ∀ h, 0 ≤ rho h) (rho_total : ∑ h, rho h = 1)
    (hbeta : ∀ h, 0 ≤ beta h) (beta_total : ∑ h, beta h = 1)
    (y eta delta rb : ℝ) (hy : 3 / 4 ≤ y) (hdelta : 0 < delta)
    (hgap : 2 * delta ≤ 1 - y) (hrb : 1 / 2 ≤ rb)
    (hdom : ∀ h, rb * beta h ≤ rho h)
    (hsingle : ∀ a, ∑ h, beta h * hit acc h a ≤ 1 / 2)
    (hcover : ∀ F : Bool → A, ∑ h, rho h * pairCover acc F h ≤ y)
    (hsplit : ∀ F : Bool → A, y - delta < ∑ h, rho h * pairCover acc F h →
      1 / 2 ≤ CalibrationDecision.mass beta (splitEvent acc F))
    (hrefit : ∀ G : Bool → A, (∑ h, beta h * pairCover acc G h ≤ y) ∨
      ∃ tau : Equiv H H, (∀ h, beta (tau h) = beta h) ∧
        (∀ h b, acc h (G b) = true → acc (tau h) (G b) = false) ∧
        (∀ F : Bool → A, y - delta < ∑ h, rho h * pairCover acc F h →
          ∀ h b, acc (tau h) (F b) = acc h (F b)))
    (q : ℝ) (hadm : AdmissibleRefit acc y eta (3 / 4) q) :
    1 / (4 * (y - 1 / 2)) - (2 * (1 / (4 * (y - 1 / 2))) - 1) * (eta / delta) ≤ q := by
  rcases hadm with ⟨Q, i, ask, lam, p, phi, gam, mu, hlam, hp, hphi, hgam, hmu, he, ht, hq⟩
  rw [← hq]
  exact binary_problem_refit_lower_bound acc rho beta hrho rho_total hbeta beta_total
    y eta delta rb hy hdelta hgap hrb hdom hsingle hcover hsplit hrefit ask lam p phi gam mu
    hlam.2 hp (fun f => (hphi f).1) (fun f => (hphi f).2) (fun f => (hgam f).1)
    (fun f => (hgam f).2) hmu.1 hmu.2 he ht

end RobustRefitPrice
namespace RobustRefitPrice

/-! ## Section 4: finite occupancy designs and the coverage of every action pair.
A design is a finite family of rejection or activity patterns with prescribed statewise counts,
closed under all coordinate permutations. Inclusion probabilities follow from this symmetry and
double counting. Orientation bits are averaged by explicit bit flips. -/

noncomputable def boolVal (b : Bool) : ℝ := if b then 1 else 0

theorem boolVal_true : boolVal true = 1 := by
  simp [boolVal]

theorem boolVal_false : boolVal false = 0 := by
  simp [boolVal]

theorem boolVal_add_not (b : Bool) : boolVal b + boolVal (!b) = 1 := by
  cases b
  · show boolVal false + boolVal true = 1
    rw [boolVal_false, boolVal_true, zero_add]
  · show boolVal true + boolVal false = 1
    rw [boolVal_false, boolVal_true, add_zero]

theorem boolVal_and (a b : Bool) : boolVal (a && b) = boolVal a * boolVal b := by
  cases a <;> cases b <;> norm_num [boolVal]

theorem boolVal_or (a b : Bool) :
    boolVal (a || b) = 1 - (1 - boolVal a) * (1 - boolVal b) := by
  cases a <;> cases b <;> norm_num [boolVal]

theorem boolVal_collapse (r : ℝ) (b : Bool) :
    boolVal b * (r - boolVal b) = (r - 1) * boolVal b := by
  cases b
  · rw [boolVal_false, zero_mul, mul_zero]
  · rw [boolVal_true, one_mul, mul_one]

/-- Double counting under symmetry. If every coordinate k of nonzero weight c k can be moved to i
by a bijection of the states that preserves g, the average at i is the weighted average over k. -/
theorem orbit_average {S I : Type} [Fintype S] [Fintype I] (c : I → ℝ) (g : S → ℝ)
    (u : S → I → ℝ) (i : I)
    (sym : ∀ k, c k = 0 ∨ ∃ tau : Equiv S S, ∀ s, g (tau s) = g s ∧ u (tau s) i = u s k) :
    (∑ k, c k) * ∑ s, g s * u s i = ∑ s, g s * ∑ k, c k * u s k := by
  have e : ∀ k, c k * ∑ s, g s * u s i = ∑ s, g s * (c k * u s k) := by
    intro k
    rcases sym k with hk | hk
    · rw [hk, zero_mul]
      refine Eq.symm ?_
      apply Finset.sum_eq_zero
      intro s _
      rw [zero_mul, mul_zero]
    · rcases hk with ⟨tau, ht⟩
      have h0 : ∑ s, g (tau s) * u (tau s) i = ∑ s, g s * u s i :=
        Equiv.sum_comp tau (fun s => g s * u s i)
      have h2 : ∑ s, g (tau s) * u (tau s) i = ∑ s, g s * u s k := by
        apply Finset.sum_congr rfl
        intro s _
        rw [(ht s).1, (ht s).2]
      have h1 : ∑ s, g s * u s i = ∑ s, g s * u s k := h0.symm.trans h2
      rw [h1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      exact mul_left_comm (c k) (g s) (u s k)
  have h1 : (∑ k, c k) * ∑ s, g s * u s i = ∑ k, c k * ∑ s, g s * u s i := by
    rw [Finset.sum_mul]
  have h2 : ∑ k, c k * ∑ s, g s * u s i = ∑ k, ∑ s, g s * (c k * u s k) :=
    Finset.sum_congr rfl (fun k _ => e k)
  have h3 : ∑ k, ∑ s, g s * (c k * u s k) = ∑ s, ∑ k, g s * (c k * u s k) :=
    Finset.sum_comm
  have h4 : ∑ s, ∑ k, g s * (c k * u s k) = ∑ s, g s * ∑ k, c k * u s k := by
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
  exact h1.trans (h2.trans (h3.trans h4))

/-- The pattern S has the same number of marked coordinates as base, for each type t. -/
def OccupancyMatch {T I : Type} [Fintype I] (base S : T → I → Bool) : Prop :=
  ∀ t, ∑ i, boolVal (S t i) = ∑ i, boolVal (base t i)

theorem occupancy_perm {T I : Type} [Fintype I] (base S : T → I → Bool) (e : Equiv I I)
    (h : OccupancyMatch base S) : OccupancyMatch base (fun t i => S t (e i)) := by
  intro t
  have h0 : ∑ i, boolVal (S t (e i)) = ∑ i, boolVal (S t i) :=
    Equiv.sum_comp e (fun i => boolVal (S t i))
  exact h0.trans (h t)

theorem occupancy_equiv {T I : Type} [Fintype I] (base : T → I → Bool) (e : Equiv I I) :
    ∃ tau : Equiv (Subtype (OccupancyMatch base)) (Subtype (OccupancyMatch base)),
      ∀ w t i, (tau w).val t i = w.val t (e i) := by
  refine ⟨⟨fun w => ⟨fun t i => w.val t (e i), occupancy_perm base w.val e w.property⟩,
    fun w => ⟨fun t i => w.val t (e.symm i), occupancy_perm base w.val e.symm w.property⟩,
    ?_, ?_⟩, ?_⟩
  · intro w
    refine Subtype.ext (funext fun t => funext fun i => ?_)
    show w.val t (e (e.symm i)) = w.val t i
    rw [Equiv.apply_symm_apply]
  · intro w
    refine Subtype.ext (funext fun t => funext fun i => ?_)
    show w.val t (e.symm (e i)) = w.val t i
    rw [Equiv.symm_apply_apply]
  · intro w t i
    rfl

/-- Statewise counts equal to those of base, together with closure under permutations. -/
def IsDesign {W T I : Type} [Fintype I] (base : T → I → Bool) (S : W → T → I → Bool) : Prop :=
  (∀ w t, ∑ i, boolVal (S w t i) = ∑ i, boolVal (base t i)) ∧
    ∀ e : Equiv I I, ∃ tau : Equiv W W, ∀ w t i, S (tau w) t i = S w t (e i)

/-- Every base pattern generates a finite nonempty design. -/
theorem design_exists {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    (base : T → I → Bool) :
    ∃ (W : Type) (_ : Fintype W) (S : W → T → I → Bool), Nonempty W ∧ IsDesign base S := by
  refine ⟨Subtype (OccupancyMatch base),
    Fintype.ofInjective Subtype.val Subtype.val_injective, fun w => w.val, ?_, ?_⟩
  · exact ⟨⟨base, fun t => rfl⟩⟩
  · refine And.intro ?_ ?_
    · intro w t
      exact w.property t
    · intro e
      exact occupancy_equiv base e

/-- One-coordinate count: n times the marked mass of i is the count times the number of states. -/
theorem design_single {W T I : Type} [Fintype W] [Fintype I] [DecidableEq I]
    (base : T → I → Bool) (S : W → T → I → Bool) (hS : IsDesign base S) (t : T) (i : I) :
    (∑ _k : I, (1 : ℝ)) * ∑ w, boolVal (S w t i) =
      (∑ k, boolVal (base t k)) * ∑ _w : W, (1 : ℝ) := by
  have h : (∑ _k : I, (1 : ℝ)) * ∑ w, (1 : ℝ) * boolVal (S w t i) =
      ∑ w, (1 : ℝ) * ∑ k, (1 : ℝ) * boolVal (S w t k) :=
    orbit_average (fun _ : I => (1 : ℝ)) (fun _ : W => (1 : ℝ))
      (fun w k => boolVal (S w t k)) i (by
        intro k
        refine Or.inr ?_
        rcases hS.2 (Equiv.swap i k) with ⟨tau, ht⟩
        refine ⟨tau, fun w => ⟨rfl, ?_⟩⟩
        show boolVal (S (tau w) t i) = boolVal (S w t k)
        rw [ht w t i, Equiv.swap_apply_left])
  have h1 : (∑ _k : I, (1 : ℝ)) * ∑ w, boolVal (S w t i) =
      (∑ _k : I, (1 : ℝ)) * ∑ w, (1 : ℝ) * boolVal (S w t i) := by
    simp only [one_mul]
  have h2 : ∑ w, (1 : ℝ) * ∑ k, (1 : ℝ) * boolVal (S w t k) =
      ∑ _w : W, (∑ k, boolVal (base t k)) * (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [← hS.1 w t]
    simp only [one_mul, mul_one]
  have h3 : ∑ _w : W, (∑ k, boolVal (base t k)) * (1 : ℝ) =
      (∑ k, boolVal (base t k)) * ∑ _w : W, (1 : ℝ) := by
    rw [Finset.mul_sum]
  exact h1.trans (h.trans (h2.trans h3))

/-- Two-coordinate count without replacement: for i different from j,
(n - 1) #(i and j marked) = (count - 1) #(j marked). -/
theorem design_pair {W T I : Type} [Fintype W] [Fintype I] [DecidableEq I]
    (base : T → I → Bool) (S : W → T → I → Bool) (hS : IsDesign base S) (t : T) (i j : I)
    (hij : i ≠ j) :
    ((∑ _k : I, (1 : ℝ)) - 1) * ∑ w, boolVal (S w t j) * boolVal (S w t i) =
      ((∑ k, boolVal (base t k)) - 1) * ∑ w, boolVal (S w t j) := by
  have h : (∑ k : I, (1 - (if j = k then (1 : ℝ) else 0))) *
      ∑ w, boolVal (S w t j) * boolVal (S w t i) =
      ∑ w, boolVal (S w t j) *
        ∑ k : I, (1 - (if j = k then (1 : ℝ) else 0)) * boolVal (S w t k) :=
    orbit_average (fun k : I => 1 - (if j = k then (1 : ℝ) else 0))
      (fun w => boolVal (S w t j)) (fun w k => boolVal (S w t k)) i (by
        intro k
        rcases Classical.em (j = k) with hk | hk
        · refine Or.inl ?_
          show (1 : ℝ) - (if j = k then (1 : ℝ) else 0) = 0
          rw [if_pos hk, sub_self]
        · refine Or.inr ?_
          rcases hS.2 (Equiv.swap i k) with ⟨tau, ht⟩
          refine ⟨tau, fun w => ⟨?_, ?_⟩⟩
          · show boolVal (S (tau w) t j) = boolVal (S w t j)
            rw [ht w t j, Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) hk]
          · show boolVal (S (tau w) t i) = boolVal (S w t k)
            rw [ht w t i, Equiv.swap_apply_left])
  have h1 : ∑ k : I, (1 - (if j = k then (1 : ℝ) else 0)) = (∑ _k : I, (1 : ℝ)) - 1 := by
    rw [Finset.sum_sub_distrib, indicator_sum j (1 : ℝ)]
  have h2 : ∀ w, ∑ k : I, (1 - (if j = k then (1 : ℝ) else 0)) * boolVal (S w t k) =
      (∑ k, boolVal (base t k)) - boolVal (S w t j) := by
    intro w
    have e1 : ∑ k : I, (if j = k then (1 : ℝ) else 0) * boolVal (S w t k) =
        boolVal (S w t j) := point_mass_average j (fun k => boolVal (S w t k))
    have e2 : ∑ k, boolVal (S w t k) = ∑ k, boolVal (base t k) := hS.1 w t
    have e3 : ∑ k : I, (1 - (if j = k then (1 : ℝ) else 0)) * boolVal (S w t k) =
        ∑ k : I, (boolVal (S w t k) -
          (if j = k then (1 : ℝ) else 0) * boolVal (S w t k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [sub_mul, one_mul]
    have e4 : ∑ k : I, (boolVal (S w t k) -
          (if j = k then (1 : ℝ) else 0) * boolVal (S w t k)) =
        (∑ k, boolVal (S w t k)) -
          ∑ k : I, (if j = k then (1 : ℝ) else 0) * boolVal (S w t k) := by
      rw [Finset.sum_sub_distrib]
    rw [e3, e4, e2, e1]
  have h0 : ((∑ _k : I, (1 : ℝ)) - 1) * ∑ w, boolVal (S w t j) * boolVal (S w t i) =
      (∑ k : I, (1 - (if j = k then (1 : ℝ) else 0))) *
        ∑ w, boolVal (S w t j) * boolVal (S w t i) := by
    rw [h1]
  have h3 : ∑ w, boolVal (S w t j) *
        ∑ k : I, (1 - (if j = k then (1 : ℝ) else 0)) * boolVal (S w t k) =
      ∑ w, ((∑ k, boolVal (base t k)) - 1) * boolVal (S w t j) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [h2 w]
    exact boolVal_collapse _ _
  have h4 : ∑ w, ((∑ k, boolVal (base t k)) - 1) * boolVal (S w t j) =
      ((∑ k, boolVal (base t k)) - 1) * ∑ w, boolVal (S w t j) := by
    rw [Finset.mul_sum]
  exact h0.trans (h.trans (h3.trans h4))

/-! ### Uniform averages on finite types -/

noncomputable def avg {W : Type} [Fintype W] (f : W → ℝ) : ℝ :=
  (∑ w, f w) / ∑ _w : W, (1 : ℝ)

theorem total_pos {W : Type} [Fintype W] (hW : Nonempty W) : 0 < ∑ _w : W, (1 : ℝ) := by
  rcases hW with ⟨w⟩
  exact Finset.sum_pos (fun _ _ => zero_lt_one) ⟨w, Finset.mem_univ w⟩

theorem avg_congr {W : Type} [Fintype W] {a b : W → ℝ} (h : ∀ w, a w = b w) :
    avg a = avg b := by
  have e : a = b := funext h
  rw [e]

theorem avg_const {W : Type} [Fintype W] (hW : Nonempty W) (c : ℝ) :
    avg (fun _ : W => c) = c := by
  have hN := total_pos hW
  have e : ∑ _w : W, c = c * ∑ _w : W, (1 : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => (mul_one c).symm)
  show (∑ _w : W, c) / (∑ _w : W, (1 : ℝ)) = c
  rw [div_eq_iff hN.ne']
  exact e

theorem avg_sub {W : Type} [Fintype W] (a b : W → ℝ) :
    avg (fun w => a w - b w) = avg a - avg b := by
  show (∑ w, (a w - b w)) / (∑ _w : W, (1 : ℝ)) =
    (∑ w, a w) / (∑ _w : W, (1 : ℝ)) - (∑ w, b w) / (∑ _w : W, (1 : ℝ))
  rw [Finset.sum_sub_distrib, sub_div]

theorem avg_mono {W : Type} [Fintype W] {a b : W → ℝ} (h : ∀ w, a w ≤ b w) :
    avg a ≤ avg b := by
  have hN : 0 ≤ ∑ _w : W, (1 : ℝ) := Finset.sum_nonneg (fun _ _ => zero_le_one)
  have hs : ∑ w, a w ≤ ∑ w, b w := Finset.sum_le_sum (fun w _ => h w)
  show (∑ w, a w) / (∑ _w : W, (1 : ℝ)) ≤ (∑ w, b w) / (∑ _w : W, (1 : ℝ))
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr hN)

theorem sum_prod_mul {P K : Type} [Fintype P] [Fintype K] (a : P → ℝ) (b : K → ℝ) :
    ∑ s : Prod P K, a s.1 * b s.2 = (∑ p, a p) * ∑ k, b k := by
  have h1 : ∑ s : Prod P K, a s.1 * b s.2 = ∑ p, ∑ k, a p * b k :=
    sum_over_prod (fun s : Prod P K => a s.1 * b s.2)
  have h2 : ∑ p, ∑ k, a p * b k = ∑ p, a p * ∑ k, b k := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
  have h3 : ∑ p, a p * ∑ k, b k = (∑ p, a p) * ∑ k, b k := by
    rw [Finset.sum_mul]
  exact h1.trans (h2.trans h3)

/-- Independence of the two coordinates of a uniform product. -/
theorem avg_prod {P K : Type} [Fintype P] [Fintype K] (a : P → ℝ) (b : K → ℝ) :
    avg (fun s : Prod P K => a s.1 * b s.2) = avg a * avg b := by
  have e1 := sum_prod_mul a b
  have e3 : ∑ _s : Prod P K, (1 : ℝ) = ∑ _s : Prod P K, (1 : ℝ) * 1 :=
    Finset.sum_congr rfl (fun _ _ => (mul_one (1 : ℝ)).symm)
  have e4 : ∑ _s : Prod P K, (1 : ℝ) * 1 = (∑ _p : P, (1 : ℝ)) * ∑ _k : K, (1 : ℝ) :=
    sum_prod_mul (fun _ : P => (1 : ℝ)) (fun _ : K => (1 : ℝ))
  have e2 : ∑ _s : Prod P K, (1 : ℝ) = (∑ _p : P, (1 : ℝ)) * ∑ _k : K, (1 : ℝ) :=
    e3.trans e4
  show (∑ s : Prod P K, a s.1 * b s.2) / (∑ _s : Prod P K, (1 : ℝ)) =
    (∑ p, a p) / (∑ _p : P, (1 : ℝ)) * ((∑ k, b k) / (∑ _k : K, (1 : ℝ)))
  rw [e1, e2, mul_div_mul_comm]

theorem avg_fst {P K : Type} [Fintype P] [Fintype K] (hK : Nonempty K) (a : P → ℝ) :
    avg (fun s : Prod P K => a s.1) = avg a := by
  have h : avg (fun s : Prod P K => a s.1 * (1 : ℝ)) = avg a * avg (fun _ : K => (1 : ℝ)) :=
    avg_prod a (fun _ : K => (1 : ℝ))
  rw [avg_const hK 1, mul_one] at h
  have e : avg (fun s : Prod P K => a s.1) = avg (fun s : Prod P K => a s.1 * (1 : ℝ)) :=
    avg_congr (fun s => (mul_one (a s.1)).symm)
  exact e.trans h

theorem avg_snd {P K : Type} [Fintype P] [Fintype K] (hP : Nonempty P) (b : K → ℝ) :
    avg (fun s : Prod P K => b s.2) = avg b := by
  have h : avg (fun s : Prod P K => (1 : ℝ) * b s.2) = avg (fun _ : P => (1 : ℝ)) * avg b :=
    avg_prod (fun _ : P => (1 : ℝ)) b
  rw [avg_const hP 1, one_mul] at h
  have e : avg (fun s : Prod P K => b s.2) = avg (fun s : Prod P K => (1 : ℝ) * b s.2) :=
    avg_congr (fun s => (one_mul (b s.2)).symm)
  exact e.trans h

theorem avg_mixed {P K O : Type} [Fintype P] [Fintype K] [Fintype O]
    (hQ : Nonempty (Prod K O)) (r : P → ℝ) (a : K → ℝ) (o : O → ℝ) :
    avg (fun s : Prod P (Prod K O) => r s.1 * (1 - a s.2.1 * o s.2.2)) =
      avg r * (1 - avg a * avg o) := by
  have h1 : avg (fun s : Prod P (Prod K O) => r s.1 * (1 - a s.2.1 * o s.2.2)) =
      avg r * avg (fun q : Prod K O => 1 - a q.1 * o q.2) :=
    avg_prod r (fun q : Prod K O => 1 - a q.1 * o q.2)
  have h3 : avg (fun q : Prod K O => 1 - a q.1 * o q.2) =
      avg (fun _ : Prod K O => (1 : ℝ)) - avg (fun q : Prod K O => a q.1 * o q.2) :=
    avg_sub (fun _ : Prod K O => (1 : ℝ)) (fun q : Prod K O => a q.1 * o q.2)
  rw [h1, h3, avg_const hQ 1, avg_prod a o]

/-- Inclusion probability of one coordinate of a design: n P(i) = count. -/
theorem design_single_avg {W T I : Type} [Fintype W] [Fintype I] [DecidableEq I]
    (hW : Nonempty W) (base : T → I → Bool) (S : W → T → I → Bool) (hS : IsDesign base S)
    (t : T) (i : I) :
    (∑ _k : I, (1 : ℝ)) * avg (fun w => boolVal (S w t i)) = ∑ k, boolVal (base t k) := by
  have hN := total_pos hW
  have h := design_single base S hS t i
  show (∑ _k : I, (1 : ℝ)) * ((∑ w, boolVal (S w t i)) / (∑ _w : W, (1 : ℝ))) =
    ∑ k, boolVal (base t k)
  rw [← mul_div_assoc, div_eq_iff hN.ne']
  exact h

/-- Joint inclusion probability of two distinct coordinates: (n - 1) P(i, j) = (count - 1) P(j). -/
theorem design_pair_avg {W T I : Type} [Fintype W] [Fintype I] [DecidableEq I]
    (base : T → I → Bool) (S : W → T → I → Bool) (hS : IsDesign base S)
    (t : T) (i j : I) (hij : i ≠ j) :
    ((∑ _k : I, (1 : ℝ)) - 1) * avg (fun w => boolVal (S w t j) * boolVal (S w t i)) =
      ((∑ k, boolVal (base t k)) - 1) * avg (fun w => boolVal (S w t j)) := by
  have h := design_pair base S hS t i j hij
  show ((∑ _k : I, (1 : ℝ)) - 1) *
      ((∑ w, boolVal (S w t j) * boolVal (S w t i)) / (∑ _w : W, (1 : ℝ))) =
    ((∑ k, boolVal (base t k)) - 1) *
      ((∑ w, boolVal (S w t j)) / (∑ _w : W, (1 : ℝ)))
  rw [← mul_div_assoc, h, mul_div_assoc]

/-! ### Orientation bits -/

theorem match_not (a e : Bool) : BEq.beq a (!e) = (!(BEq.beq a e)) := by
  cases a <;> cases e <;> rfl

theorem flip_match (a e : Bool) : BEq.beq (!a) e = BEq.beq a (!e) := by
  cases a <;> cases e <;> rfl

theorem flip_reject (a b e : Bool) :
    (a && BEq.beq b e) = true → (a && BEq.beq (!b) e) = false := by
  cases a <;> cases b <;> cases e <;> simp

theorem mask_twice {J : Type} (m o : J → Bool) :
    (fun k => if m k then !(if m k then !(o k) else o k) else
      (if m k then !(o k) else o k)) = o := by
  refine funext fun k => ?_
  show (if m k then !(if m k then !(o k) else o k) else
      (if m k then !(o k) else o k)) = o k
  cases m k <;> cases o k <;> rfl

/-- Reversing the orientation of the pairs selected by m is a bijection. -/
theorem orient_equiv {J : Type} (m : J → Bool) :
    ∃ tau : Equiv (J → Bool) (J → Bool), ∀ (o : J → Bool) (k : J),
      tau o k = if m k then !(o k) else o k :=
  ⟨⟨fun o k => if m k then !(o k) else o k, fun o k => if m k then !(o k) else o k,
    mask_twice m, mask_twice m⟩, fun _ _ => rfl⟩

/-- A fair orientation bit is independent of every function of the other bits. -/
theorem orient_half {J : Type} [Fintype J] [DecidableEq J] (g : (J → Bool) → ℝ) (j : J)
    (e : Bool)
    (hg : ∀ o p : J → Bool, (∀ k, k ≠ j → o k = p k) → g o = g p) :
    2 * ∑ o : J → Bool, g o * boolVal (BEq.beq (o j) e) = ∑ o : J → Bool, g o := by
  rcases orient_equiv (fun k => decide (k = j)) with ⟨tau, ht⟩
  have h1 : ∀ o, g (tau o) = g o := by
    intro o
    apply hg
    intro k hk
    rw [ht o k]
    simp [hk]
  have h2 : ∀ o, tau o j = !(o j) := by
    intro o
    rw [ht o j]
    simp
  have h0 : ∑ o : J → Bool, g (tau o) * boolVal (BEq.beq (tau o j) e) =
      ∑ o : J → Bool, g o * boolVal (BEq.beq (o j) e) :=
    Equiv.sum_comp tau (fun o => g o * boolVal (BEq.beq (o j) e))
  have h3 : ∑ o : J → Bool, g (tau o) * boolVal (BEq.beq (tau o j) e) =
      ∑ o : J → Bool, g o * boolVal (BEq.beq (o j) (!e)) := by
    apply Finset.sum_congr rfl
    intro o _
    rw [h1 o, h2 o, flip_match (o j) e]
  have h4 : (∑ o : J → Bool, g o * boolVal (BEq.beq (o j) e)) +
      ∑ o : J → Bool, g o * boolVal (BEq.beq (o j) (!e)) = ∑ o : J → Bool, g o := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    rw [← mul_add, match_not (o j) e, boolVal_add_not, mul_one]
  linarith

theorem orient_single_sum {J : Type} [Fintype J] [DecidableEq J] (j : J) (e : Bool) :
    2 * ∑ o : J → Bool, boolVal (BEq.beq (o j) e) = ∑ _o : J → Bool, (1 : ℝ) := by
  have h : 2 * ∑ o : J → Bool, (1 : ℝ) * boolVal (BEq.beq (o j) e) =
      ∑ _o : J → Bool, (1 : ℝ) :=
    orient_half (fun _ : J → Bool => (1 : ℝ)) j e (fun _ _ _ => rfl)
  have h1 : ∑ o : J → Bool, (1 : ℝ) * boolVal (BEq.beq (o j) e) =
      ∑ o : J → Bool, boolVal (BEq.beq (o j) e) :=
    Finset.sum_congr rfl (fun o _ => one_mul (boolVal (BEq.beq (o j) e)))
  rw [← h1]
  exact h

theorem orient_single_avg {J : Type} [Fintype J] [DecidableEq J] (j : J) (e : Bool) :
    avg (fun o : J → Bool => boolVal (BEq.beq (o j) e)) = 1 / 2 := by
  have hO : Nonempty (J → Bool) := ⟨fun _ => true⟩
  have hN := total_pos hO
  have h := orient_single_sum j e
  show (∑ o : J → Bool, boolVal (BEq.beq (o j) e)) / (∑ _o : J → Bool, (1 : ℝ)) = 1 / 2
  rw [div_eq_iff hN.ne']
  linarith

theorem orient_pair_avg {J : Type} [Fintype J] [DecidableEq J] (j k : J) (hjk : j ≠ k)
    (d e : Bool) :
    avg (fun o : J → Bool => boolVal (BEq.beq (o j) d) * boolVal (BEq.beq (o k) e)) = 1 / 4 := by
  have hO : Nonempty (J → Bool) := ⟨fun _ => true⟩
  have hN := total_pos hO
  have h1 := orient_single_sum j d
  have h2 : 2 * ∑ o : J → Bool, boolVal (BEq.beq (o j) d) * boolVal (BEq.beq (o k) e) =
      ∑ o : J → Bool, boolVal (BEq.beq (o j) d) :=
    orient_half (fun o : J → Bool => boolVal (BEq.beq (o j) d)) k e (fun o p ho => by
      show boolVal (BEq.beq (o j) d) = boolVal (BEq.beq (p j) d)
      rw [ho j hjk])
  show (∑ o : J → Bool, boolVal (BEq.beq (o j) d) * boolVal (BEq.beq (o k) e)) /
    (∑ _o : J → Bool, (1 : ℝ)) = 1 / 4
  rw [div_eq_iff hN.ne']
  linarith

/-! ### The typed family
A state is (t, p, k, o): a type t, a rejection pattern p for the X actions, an activity pattern k
for the endpoint pairs J, and one orientation bit for each pair. An X action is accepted when it is
not rejected. The endpoint (j, e) is accepted when pair j is active and oriented towards e. -/

def familyAcc {T X J P K : Type} (rej : P → T → X → Bool) (act : K → T → J → Bool)
    (h : Prod T (Prod P (Prod K (J → Bool)))) : Sum X (Prod J Bool) → Bool
  | Sum.inl x => !(rej h.2.1 h.1 x)
  | Sum.inr z => act h.2.2.1 h.1 z.1 && BEq.beq (h.2.2.2 z.1) z.2

theorem miss_x {T X J P K : Type} (rej : P → T → X → Bool) (act : K → T → J → Bool)
    (t : T) (s : Prod P (Prod K (J → Bool))) (x : X) :
    1 - hit (familyAcc rej act) (t, s) (Sum.inl x) = boolVal (rej s.1 t x) := by
  have e : hit (familyAcc rej act) (t, s) (Sum.inl x) = boolVal (!(rej s.1 t x)) := rfl
  have e2 := boolVal_add_not (rej s.1 t x)
  rw [e]
  linarith

theorem miss_j {T X J P K : Type} (rej : P → T → X → Bool) (act : K → T → J → Bool)
    (t : T) (s : Prod P (Prod K (J → Bool))) (j : J) (e : Bool) :
    1 - hit (familyAcc rej act) (t, s) (Sum.inr (j, e)) =
      1 - boolVal (act s.2.1 t j) * boolVal (BEq.beq (s.2.2 j) e) := by
  have h : hit (familyAcc rej act) (t, s) (Sum.inr (j, e)) =
      boolVal (act s.2.1 t j && BEq.beq (s.2.2 j) e) := rfl
  rw [h, boolVal_and]

/-- Coverage of a range is one minus the product of the two endpoint misses. -/
theorem pairCover_complement {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H) :
    pairCover acc F h = 1 - (1 - hit acc h (F true)) * (1 - hit acc h (F false)) := by
  have e := boolVal_or (acc h (F true)) (acc h (F false))
  exact e

/-- Probability that both actions of a range are rejected, conditional on type t. -/
noncomputable def missAvg {T X J P K : Type} [Fintype P] [Fintype K] [Fintype J] [DecidableEq J]
    (rej : P → T → X → Bool) (act : K → T → J → Bool) (t : T)
    (a b : Sum X (Prod J Bool)) : ℝ :=
  avg (fun s : Prod P (Prod K (J → Bool)) =>
    (1 - hit (familyAcc rej act) (t, s) a) * (1 - hit (familyAcc rej act) (t, s) b))

theorem missAvg_comm {T X J P K : Type} [Fintype P] [Fintype K] [Fintype J] [DecidableEq J]
    (rej : P → T → X → Bool) (act : K → T → J → Bool) (t : T)
    (a b : Sum X (Prod J Bool)) : missAvg rej act t a b = missAvg rej act t b a :=
  avg_congr (fun s => mul_comm (1 - hit (familyAcc rej act) (t, s) a)
    (1 - hit (familyAcc rej act) (t, s) b))

/-- Two X actions: the miss probability depends on the rejection design only. -/
theorem missAvg_xx {T X J P K : Type} [Fintype P] [Fintype K] [Fintype J] [DecidableEq J]
    (hK : Nonempty K) (rej : P → T → X → Bool) (act : K → T → J → Bool) (t : T) (x y : X) :
    missAvg rej act t (Sum.inl x) (Sum.inl y) =
      avg (fun w => boolVal (rej w t x) * boolVal (rej w t y)) := by
  have hQ : Nonempty (Prod K (J → Bool)) := by
    rcases hK with ⟨k⟩
    exact ⟨(k, fun _ => true)⟩
  have h1 : missAvg rej act t (Sum.inl x) (Sum.inl y) =
      avg (fun s : Prod P (Prod K (J → Bool)) =>
        boolVal (rej s.1 t x) * boolVal (rej s.1 t y)) :=
    avg_congr (fun s => by
      show (1 - hit (familyAcc rej act) (t, s) (Sum.inl x)) *
        (1 - hit (familyAcc rej act) (t, s) (Sum.inl y)) =
          boolVal (rej s.1 t x) * boolVal (rej s.1 t y)
      rw [miss_x rej act t s x, miss_x rej act t s y])
  exact h1.trans (avg_fst hQ (fun w => boolVal (rej w t x) * boolVal (rej w t y)))

/-- Two distinct X actions, with the without-replacement correction. With n actions of which r are
rejected at type t, n (n - 1) times the miss probability is (r - 1) r. -/
theorem missAvg_distinct_x {T X J P K : Type} [Fintype P] [Fintype K] [Fintype J]
    [DecidableEq J] [Fintype X] [DecidableEq X] (hP : Nonempty P) (hK : Nonempty K)
    (base : T → X → Bool) (rej : P → T → X → Bool) (hrej : IsDesign base rej)
    (act : K → T → J → Bool) (t : T) (x y : X) (hxy : x ≠ y) :
    (∑ _k : X, (1 : ℝ)) * (((∑ _k : X, (1 : ℝ)) - 1) *
        missAvg rej act t (Sum.inl x) (Sum.inl y)) =
      ((∑ k, boolVal (base t k)) - 1) * ∑ k, boolVal (base t k) := by
  have h1 := missAvg_xx hK rej act t x y
  have h2 := design_pair_avg base rej hrej t y x (Ne.symm hxy)
  have h3 := design_single_avg hP base rej hrej t x
  have h4 : (∑ _k : X, (1 : ℝ)) * (((∑ k, boolVal (base t k)) - 1) *
        avg (fun w => boolVal (rej w t x))) =
      ((∑ k, boolVal (base t k)) - 1) *
        ((∑ _k : X, (1 : ℝ)) * avg (fun w => boolVal (rej w t x))) := mul_left_comm _ _ _
  rw [h1, h2, h4, h3]

/-- An X action and an endpoint: h (1 - alpha/2), with h the rejection probability of the action
and alpha the activity probability of the pair. -/
theorem missAvg_xj {T X J P K : Type} [Fintype P] [Fintype K] [Fintype J] [DecidableEq J]
    (hK : Nonempty K) (rej : P → T → X → Bool) (act : K → T → J → Bool) (t : T) (x : X)
    (j : J) (e : Bool) :
    missAvg rej act t (Sum.inl x) (Sum.inr (j, e)) =
      avg (fun w => boolVal (rej w t x)) * (1 - avg (fun k => boolVal (act k t j)) / 2) := by
  have hQ : Nonempty (Prod K (J → Bool)) := by
    rcases hK with ⟨k⟩
    exact ⟨(k, fun _ => true)⟩
  have h1 : missAvg rej act t (Sum.inl x) (Sum.inr (j, e)) =
      avg (fun s : Prod P (Prod K (J → Bool)) =>
        boolVal (rej s.1 t x) *
          (1 - boolVal (act s.2.1 t j) * boolVal (BEq.beq (s.2.2 j) e))) :=
    avg_congr (fun s => by
      show (1 - hit (familyAcc rej act) (t, s) (Sum.inl x)) *
        (1 - hit (familyAcc rej act) (t, s) (Sum.inr (j, e))) =
          boolVal (rej s.1 t x) *
            (1 - boolVal (act s.2.1 t j) * boolVal (BEq.beq (s.2.2 j) e))
      rw [miss_x rej act t s x, miss_j rej act t s j e])
  have h2 := avg_mixed hQ (fun w => boolVal (rej w t x)) (fun k => boolVal (act k t j))
    (fun o : J → Bool => boolVal (BEq.beq (o j) e))
  refine h1.trans (h2.trans ?_)
  rw [orient_single_avg j e, mul_one_div]

theorem opposite_miss (a c : Bool) :
    (1 - boolVal a * boolVal c) * (1 - boolVal a * boolVal (!c)) = 1 - boolVal a := by
  cases a <;> cases c <;> norm_num [boolVal]

theorem repeated_miss (a c : Bool) :
    (1 - boolVal a * boolVal c) * (1 - boolVal a * boolVal c) =
      1 * (1 - boolVal a * boolVal c) := by
  cases a <;> cases c <;> norm_num [boolVal]

theorem distinct_miss (a b c d : Bool) :
    boolVal (!c) * boolVal (!d) ≤
      (1 - boolVal a * boolVal c) * (1 - boolVal b * boolVal d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [boolVal]

/-- Both endpoints of one pair are rejected exactly when the pair is inactive. -/
theorem missAvg_pair {T X J P K : Type} [Fintype P] [Fintype K] [Fintype J] [DecidableEq J]
    (hP : Nonempty P) (hK : Nonempty K) (rej : P → T → X → Bool) (act : K → T → J → Bool)
    (t : T) (j : J) (e : Bool) :
    missAvg rej act t (Sum.inr (j, e)) (Sum.inr (j, (!e))) =
      1 - avg (fun k => boolVal (act k t j)) := by
  have hO : Nonempty (J → Bool) := ⟨fun _ => true⟩
  have h1 : missAvg rej act t (Sum.inr (j, e)) (Sum.inr (j, (!e))) =
      avg (fun s : Prod P (Prod K (J → Bool)) => 1 - boolVal (act s.2.1 t j)) :=
    avg_congr (fun s => by
      show (1 - hit (familyAcc rej act) (t, s) (Sum.inr (j, e))) *
        (1 - hit (familyAcc rej act) (t, s) (Sum.inr (j, (!e)))) =
          1 - boolVal (act s.2.1 t j)
      rw [miss_j rej act t s j e, miss_j rej act t s j (!e), match_not (s.2.2 j) e]
      exact opposite_miss _ _)
  have h2 : avg (fun s : Prod P (Prod K (J → Bool)) => 1 - boolVal (act s.2.1 t j)) =
      avg (fun q : Prod K (J → Bool) => 1 - boolVal (act q.1 t j)) :=
    avg_snd hP (fun q : Prod K (J → Bool) => 1 - boolVal (act q.1 t j))
  have h3 : avg (fun q : Prod K (J → Bool) => 1 - boolVal (act q.1 t j)) =
      avg (fun k : K => 1 - boolVal (act k t j)) :=
    avg_fst hO (fun k : K => 1 - boolVal (act k t j))
  have h4 : avg (fun k : K => 1 - boolVal (act k t j)) =
      avg (fun _ : K => (1 : ℝ)) - avg (fun k => boolVal (act k t j)) :=
    avg_sub (fun _ : K => (1 : ℝ)) (fun k => boolVal (act k t j))
  rw [h1, h2, h3, h4, avg_const hK 1]

/-- A repeated endpoint is rejected with probability 1 - alpha/2. -/
theorem missAvg_repeat {T X J P K : Type} [Fintype P] [Fintype K] [Fintype J] [DecidableEq J]
    (hP : Nonempty P) (hK : Nonempty K) (rej : P → T → X → Bool) (act : K → T → J → Bool)
    (t : T) (j : J) (e : Bool) :
    missAvg rej act t (Sum.inr (j, e)) (Sum.inr (j, e)) =
      1 - avg (fun k => boolVal (act k t j)) / 2 := by
  have hQ : Nonempty (Prod K (J → Bool)) := by
    rcases hK with ⟨k⟩
    exact ⟨(k, fun _ => true)⟩
  have h1 : missAvg rej act t (Sum.inr (j, e)) (Sum.inr (j, e)) =
      avg (fun s : Prod P (Prod K (J → Bool)) =>
        (1 : ℝ) * (1 - boolVal (act s.2.1 t j) * boolVal (BEq.beq (s.2.2 j) e))) :=
    avg_congr (fun s => by
      show (1 - hit (familyAcc rej act) (t, s) (Sum.inr (j, e))) *
        (1 - hit (familyAcc rej act) (t, s) (Sum.inr (j, e))) =
          (1 : ℝ) * (1 - boolVal (act s.2.1 t j) * boolVal (BEq.beq (s.2.2 j) e))
      rw [miss_j rej act t s j e]
      exact repeated_miss _ _)
  have h2 := avg_mixed hQ (fun _ : P => (1 : ℝ)) (fun k => boolVal (act k t j))
    (fun o : J → Bool => boolVal (BEq.beq (o j) e))
  refine h1.trans (h2.trans ?_)
  rw [avg_const hP 1, orient_single_avg j e, one_mul, mul_one_div]

/-- Endpoints of two different pairs are both rejected with probability at least 1/4, whatever the
joint law of the two activity indicators. -/
theorem missAvg_distinct_pairs {T X J P K : Type} [Fintype P] [Fintype K] [Fintype J]
    [DecidableEq J] (hP : Nonempty P) (hK : Nonempty K) (rej : P → T → X → Bool)
    (act : K → T → J → Bool) (t : T) (j k : J) (hjk : j ≠ k) (d e : Bool) :
    1 / 4 ≤ missAvg rej act t (Sum.inr (j, d)) (Sum.inr (k, e)) := by
  have h1 : avg (fun s : Prod P (Prod K (J → Bool)) =>
      boolVal (BEq.beq (s.2.2 j) (!d)) * boolVal (BEq.beq (s.2.2 k) (!e))) ≤
      missAvg rej act t (Sum.inr (j, d)) (Sum.inr (k, e)) :=
    avg_mono (fun s => by
      show boolVal (BEq.beq (s.2.2 j) (!d)) * boolVal (BEq.beq (s.2.2 k) (!e)) ≤
        (1 - hit (familyAcc rej act) (t, s) (Sum.inr (j, d))) *
          (1 - hit (familyAcc rej act) (t, s) (Sum.inr (k, e)))
      rw [miss_j rej act t s j d, miss_j rej act t s k e, match_not (s.2.2 j) d,
        match_not (s.2.2 k) e]
      exact distinct_miss _ _ _ _)
  have h2 : avg (fun s : Prod P (Prod K (J → Bool)) =>
      boolVal (BEq.beq (s.2.2 j) (!d)) * boolVal (BEq.beq (s.2.2 k) (!e))) =
      avg (fun q : Prod K (J → Bool) =>
        boolVal (BEq.beq (q.2 j) (!d)) * boolVal (BEq.beq (q.2 k) (!e))) :=
    avg_snd hP (fun q : Prod K (J → Bool) =>
      boolVal (BEq.beq (q.2 j) (!d)) * boolVal (BEq.beq (q.2 k) (!e)))
  have h3 : avg (fun q : Prod K (J → Bool) =>
      boolVal (BEq.beq (q.2 j) (!d)) * boolVal (BEq.beq (q.2 k) (!e))) =
      avg (fun o : J → Bool =>
        boolVal (BEq.beq (o j) (!d)) * boolVal (BEq.beq (o k) (!e))) :=
    avg_snd hK (fun o : J → Bool =>
      boolVal (BEq.beq (o j) (!d)) * boolVal (BEq.beq (o k) (!e)))
  have h4 := orient_pair_avg j k hjk (!d) (!e)
  have h5 := h2.trans (h3.trans h4)
  exact le_trans (le_of_eq h5.symm) h1

/-! ### Priors that are uniform within each type -/

theorem prior_type_average {T V : Type} [Fintype T] [Fintype V] (R : T → ℝ)
    (v : Prod T V → ℝ) :
    ∑ h : Prod T V, R h.1 / (∑ _s : V, (1 : ℝ)) * v h =
      ∑ t, R t * avg (fun s => v (t, s)) := by
  have h1 : ∑ h : Prod T V, R h.1 / (∑ _s : V, (1 : ℝ)) * v h =
      ∑ t : T, ∑ s : V, R t / (∑ _s : V, (1 : ℝ)) * v (t, s) :=
    sum_over_prod (fun h : Prod T V => R h.1 / (∑ _s : V, (1 : ℝ)) * v h)
  have h2 : ∑ t : T, ∑ s : V, R t / (∑ _s : V, (1 : ℝ)) * v (t, s) =
      ∑ t : T, R t * avg (fun s : V => v (t, s)) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum]
    show R t / (∑ _s : V, (1 : ℝ)) * (∑ s : V, v (t, s)) =
      R t * ((∑ s : V, v (t, s)) / (∑ _s : V, (1 : ℝ)))
    rw [div_mul_eq_mul_div, mul_div_assoc]
  exact h1.trans h2

/-- Coverage of an arbitrary range under a prior with type weights R, uniform within type. This is
the quantity bounded by the coverage premises of admissible_refit_lower_bound. -/
theorem family_cover_average {T X J P K : Type} [Fintype T] [Fintype P] [Fintype K] [Fintype J]
    [DecidableEq J] (hP : Nonempty P) (hK : Nonempty K) (rej : P → T → X → Bool)
    (act : K → T → J → Bool) (R : T → ℝ) (hR : ∑ t, R t = 1)
    (F : Bool → Sum X (Prod J Bool)) :
    ∑ h : Prod T (Prod P (Prod K (J → Bool))),
        R h.1 / (∑ _s : Prod P (Prod K (J → Bool)), (1 : ℝ)) *
          pairCover (familyAcc rej act) F h =
      1 - ∑ t, R t * missAvg rej act t (F true) (F false) := by
  have hV : Nonempty (Prod P (Prod K (J → Bool))) := by
    rcases hP with ⟨p⟩
    rcases hK with ⟨k⟩
    exact ⟨(p, (k, fun _ => true))⟩
  have h1 : ∀ t, avg (fun s : Prod P (Prod K (J → Bool)) =>
      pairCover (familyAcc rej act) F (t, s)) =
        1 - missAvg rej act t (F true) (F false) := by
    intro t
    have h2 : avg (fun s : Prod P (Prod K (J → Bool)) =>
        pairCover (familyAcc rej act) F (t, s)) =
        avg (fun s : Prod P (Prod K (J → Bool)) =>
          1 - (1 - hit (familyAcc rej act) (t, s) (F true)) *
            (1 - hit (familyAcc rej act) (t, s) (F false))) :=
      avg_congr (fun s => pairCover_complement (familyAcc rej act) F (t, s))
    have h3 : avg (fun s : Prod P (Prod K (J → Bool)) =>
          1 - (1 - hit (familyAcc rej act) (t, s) (F true)) *
            (1 - hit (familyAcc rej act) (t, s) (F false))) =
        avg (fun _ : Prod P (Prod K (J → Bool)) => (1 : ℝ)) -
          missAvg rej act t (F true) (F false) :=
      avg_sub (fun _ : Prod P (Prod K (J → Bool)) => (1 : ℝ))
        (fun s : Prod P (Prod K (J → Bool)) =>
          (1 - hit (familyAcc rej act) (t, s) (F true)) *
            (1 - hit (familyAcc rej act) (t, s) (F false)))
    rw [h2, h3, avg_const hV 1]
  have h4 : ∑ h : Prod T (Prod P (Prod K (J → Bool))),
        R h.1 / (∑ _s : Prod P (Prod K (J → Bool)), (1 : ℝ)) *
          pairCover (familyAcc rej act) F h =
      ∑ t, R t * avg (fun s : Prod P (Prod K (J → Bool)) =>
        pairCover (familyAcc rej act) F (t, s)) :=
    prior_type_average R (fun h : Prod T (Prod P (Prod K (J → Bool))) =>
      pairCover (familyAcc rej act) F h)
  have h5 : ∑ t, R t * avg (fun s : Prod P (Prod K (J → Bool)) =>
        pairCover (familyAcc rej act) F (t, s)) =
      ∑ t, (R t - R t * missAvg rej act t (F true) (F false)) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [h1 t, mul_sub, mul_one]
  have h6 : ∑ t, (R t - R t * missAvg rej act t (F true) (F false)) =
      (∑ t, R t) - ∑ t, R t * missAvg rej act t (F true) (F false) := by
    rw [Finset.sum_sub_distrib]
  rw [h4, h5, h6, hR]

/-! ### The orientation flip required by the refitting obstruction -/

theorem state_flip_equiv {T P K J : Type} (m : J → Bool) :
    ∃ tau : Equiv (Prod T (Prod P (Prod K (J → Bool))))
        (Prod T (Prod P (Prod K (J → Bool)))),
      ∀ (t : T) (p : P) (k : K) (o : J → Bool), tau (t, (p, (k, o))) =
        (t, (p, (k, fun j => if m j then !(o j) else o j))) := by
  rcases orient_equiv m with ⟨sig, hs⟩
  have hl : ∀ h : Prod T (Prod P (Prod K (J → Bool))),
      (h.1, (h.2.1, (h.2.2.1, sig.symm (sig h.2.2.2)))) = h := by
    intro h
    rcases h with ⟨t, p, k, o⟩
    show (t, (p, (k, sig.symm (sig o)))) = (t, (p, (k, o)))
    rw [Equiv.symm_apply_apply]
  have hr : ∀ h : Prod T (Prod P (Prod K (J → Bool))),
      (h.1, (h.2.1, (h.2.2.1, sig (sig.symm h.2.2.2)))) = h := by
    intro h
    rcases h with ⟨t, p, k, o⟩
    show (t, (p, (k, sig (sig.symm o)))) = (t, (p, (k, o)))
    rw [Equiv.apply_symm_apply]
  refine ⟨⟨fun h => (h.1, (h.2.1, (h.2.2.1, sig h.2.2.2))),
    fun h => (h.1, (h.2.1, (h.2.2.1, sig.symm h.2.2.2))), hl, hr⟩, ?_⟩
  intro t p k o
  have hso : sig o = fun j => if m j then !(o j) else o j := funext (hs o)
  show (t, (p, (k, sig o))) = (t, (p, (k, fun j => if m j then !(o j) else o j)))
  rw [hso]

/-- Reversing the pairs selected by m preserves the type, hence every prior that is uniform within
type. It fixes acceptance of all X actions and of all unselected pairs, and an accepted endpoint
of a selected pair becomes rejected. -/
theorem family_orientation_flip {T X J P K : Type} (rej : P → T → X → Bool)
    (act : K → T → J → Bool) (m : J → Bool) :
    ∃ tau : Equiv (Prod T (Prod P (Prod K (J → Bool))))
        (Prod T (Prod P (Prod K (J → Bool)))),
      (∀ h, (tau h).1 = h.1) ∧
      (∀ h x, familyAcc rej act (tau h) (Sum.inl x) = familyAcc rej act h (Sum.inl x)) ∧
      (∀ h j e, m j = false →
        familyAcc rej act (tau h) (Sum.inr (j, e)) = familyAcc rej act h (Sum.inr (j, e))) ∧
      (∀ h j e, m j = true → familyAcc rej act h (Sum.inr (j, e)) = true →
        familyAcc rej act (tau h) (Sum.inr (j, e)) = false) := by
  have hf : ∃ tau : Equiv (Prod T (Prod P (Prod K (J → Bool))))
        (Prod T (Prod P (Prod K (J → Bool)))),
      ∀ (t : T) (p : P) (k : K) (o : J → Bool), tau (t, (p, (k, o))) =
        (t, (p, (k, fun j => if m j then !(o j) else o j))) := state_flip_equiv m
  rcases hf with ⟨tau, ht⟩
  have hv : ∀ (t : T) (p : P) (k : K) (o : J → Bool) (j : J) (e : Bool),
      familyAcc rej act (tau (t, (p, (k, o)))) (Sum.inr (j, e)) =
        (act k t j && BEq.beq (if m j then !(o j) else o j) e) := by
    intro t p k o j e
    exact congrArg (fun h => familyAcc rej act h (Sum.inr (j, e))) (ht t p k o)
  have hw : ∀ (t : T) (p : P) (k : K) (o : J → Bool) (j : J) (e : Bool),
      familyAcc rej act (t, (p, (k, o))) (Sum.inr (j, e)) = (act k t j && BEq.beq (o j) e) := by
    intro t p k o j e
    rfl
  refine ⟨tau, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases h with ⟨t, p, k, o⟩
    have e := congrArg Prod.fst (ht t p k o)
    exact e
  · intro h
    rcases h with ⟨t, p, k, o⟩
    intro x
    have e := congrArg (fun s : Prod T (Prod P (Prod K (J → Bool))) =>
      familyAcc rej act s (Sum.inl x)) (ht t p k o)
    exact e
  · intro h
    rcases h with ⟨t, p, k, o⟩
    intro j e hj
    have hm : (if m j then !(o j) else o j) = o j := by simp [hj]
    rw [hv t p k o j e, hw t p k o j e, hm]
  · intro h
    rcases h with ⟨t, p, k, o⟩
    intro j e hj hacc
    have hm : (if m j then !(o j) else o j) = !(o j) := by simp [hj]
    rw [hw t p k o j e] at hacc
    rw [hv t p k o j e, hm]
    exact flip_reject (act k t j) (o j) e hacc

/-! ### Existence of the state space for prescribed X, Y and Z occupancies -/

/-- For arbitrary base patterns of rejected X actions and active Y and Z pairs there are finite
nonempty pattern spaces with these exact counts in every state. The X patterns form a design, and
the activity probability of a pair is the count divided by the number of pairs in its group. -/
theorem occupancy_family_exists {T X Y Z : Type} [Fintype T] [DecidableEq T]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (bX : T → X → Bool) (bY : T → Y → Bool) (bZ : T → Z → Bool) :
    ∃ (P : Type) (_ : Fintype P) (K : Type) (_ : Fintype K) (rej : P → T → X → Bool)
      (act : K → T → Sum Y Z → Bool),
      Nonempty P ∧ Nonempty K ∧ IsDesign bX rej ∧
      (∀ k t, ∑ y, boolVal (act k t (Sum.inl y)) = ∑ y, boolVal (bY t y)) ∧
      (∀ k t, ∑ z, boolVal (act k t (Sum.inr z)) = ∑ z, boolVal (bZ t z)) ∧
      (∀ t y, (∑ _i : Y, (1 : ℝ)) * avg (fun k => boolVal (act k t (Sum.inl y))) =
        ∑ i, boolVal (bY t i)) ∧
      (∀ t z, (∑ _i : Z, (1 : ℝ)) * avg (fun k => boolVal (act k t (Sum.inr z))) =
        ∑ i, boolVal (bZ t i)) := by
  rcases design_exists bX with ⟨P, fP, rej, hP, dX⟩
  rcases design_exists bY with ⟨KY, fKY, SY, hKY, dY⟩
  rcases design_exists bZ with ⟨KZ, fKZ, SZ, hKZ, dZ⟩
  have hK : Nonempty (Prod KY KZ) := by
    rcases hKY with ⟨a⟩
    rcases hKZ with ⟨b⟩
    exact ⟨(a, b)⟩
  refine ⟨P, fP, Prod KY KZ, inferInstance, rej,
    fun k t => Sum.elim (SY k.1 t) (SZ k.2 t), hP, hK, dX, ?_, ?_, ?_, ?_⟩
  · intro k t
    exact dY.1 k.1 t
  · intro k t
    exact dZ.1 k.2 t
  · intro t y
    have h := design_single_avg hKY bY SY dY t y
    have e : avg (fun k : Prod KY KZ => boolVal (SY k.1 t y)) =
        avg (fun w => boolVal (SY w t y)) := avg_fst hKZ (fun w => boolVal (SY w t y))
    show (∑ _i : Y, (1 : ℝ)) * avg (fun k : Prod KY KZ => boolVal (SY k.1 t y)) =
      ∑ i, boolVal (bY t i)
    rw [e]
    exact h
  · intro t z
    have h := design_single_avg hKZ bZ SZ dZ t z
    have e : avg (fun k : Prod KY KZ => boolVal (SZ k.2 t z)) =
        avg (fun w => boolVal (SZ w t z)) := avg_snd hKY (fun w => boolVal (SZ w t z))
    show (∑ _i : Z, (1 : ℝ)) * avg (fun k : Prod KY KZ => boolVal (SZ k.2 t z)) =
      ∑ i, boolVal (bZ t i)
    rw [e]
    exact h

end RobustRefitPrice

namespace RobustRefitPrice

/-! ## Split mass from coverage (Sections 4 and 5) -/

/-- Exactly one endpoint is acceptable: twice the coverage indicator minus the two endpoint
indicators. A repeated endpoint gives zero. -/
theorem split_indicator {H A : Type} (acc : H → A → Bool) (F : Bool → A) (h : H) :
    (if splitEvent acc F h then (1 : ℝ) else 0) =
      2 * pairCover acc F h - hit acc h (F true) - hit acc h (F false) := by
  unfold splitEvent pairCover hit
  cases acc h (F true) <;> cases acc h (F false) <;> norm_num

/-- Mass of the split event under any weights: twice the coverage minus the two endpoint
successes. -/
theorem split_mass_eq {H A : Type} [Fintype H] (acc : H → A → Bool) (beta : H → ℝ)
    (F : Bool → A) :
    CalibrationDecision.mass beta (splitEvent acc F) =
      2 * (∑ h, beta h * pairCover acc F h) - (∑ h, beta h * hit acc h (F true)) -
        ∑ h, beta h * hit acc h (F false) := by
  have key : ∀ h : H, (if splitEvent acc F h then beta h else 0) =
      2 * (beta h * pairCover acc F h) - beta h * hit acc h (F true) -
        beta h * hit acc h (F false) := by
    intro h
    have e1 : (if splitEvent acc F h then beta h else 0) =
        beta h * (if splitEvent acc F h then (1 : ℝ) else 0) := by
      cases splitEvent acc F h <;> simp
    rw [e1, split_indicator acc F h]
    linarith
  have step : CalibrationDecision.mass beta (splitEvent acc F) =
      ∑ h, (2 * (beta h * pairCover acc F h) - beta h * hit acc h (F true) -
        beta h * hit acc h (F false)) := by
    unfold CalibrationDecision.mass
    exact Finset.sum_congr rfl (fun h _ => key h)
  rw [step, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The split premise of admissible_refit_lower_bound follows from the singleton bound and
coverage at least 3/4 under the same prior. -/
theorem split_mass_ge_half {H A : Type} [Fintype H] (acc : H → A → Bool) (beta : H → ℝ)
    (hsingle : ∀ a, ∑ h, beta h * hit acc h a ≤ 1 / 2) (F : Bool → A)
    (hF : 3 / 4 ≤ ∑ h, beta h * pairCover acc F h) :
    1 / 2 ≤ CalibrationDecision.mass beta (splitEvent acc F) := by
  rw [split_mass_eq acc beta F]
  have h1 := hsingle (F true)
  have h2 := hsingle (F false)
  linarith

/-! ## The three-type instance (Sections 4 and 5)
State types are elements of Sum Unit Bool: Sum.inl () has level 0, Sum.inr false has level 1/4 and
Sum.inr true has level 1/2. The level is the rejected fraction h of the X actions. A fraction
1/2 + h of the designated Y pairs and a fraction y of the designated Z pairs is active. -/

noncomputable def level : Sum Unit Bool → ℝ
  | Sum.inl _ => 0
  | Sum.inr false => 1 / 4
  | Sum.inr true => 1 / 2

theorem level_low : level (Sum.inl ()) = 0 := rfl

theorem level_mid : level (Sum.inr false) = 1 / 4 := rfl

theorem level_high : level (Sum.inr true) = 1 / 2 := rfl

theorem level_le_half (t : Sum Unit Bool) : level t ≤ 1 / 2 := by
  rcases t with u | b
  · show (0 : ℝ) ≤ 1 / 2
    norm_num
  · cases b with
    | false =>
      show (1 / 4 : ℝ) ≤ 1 / 2
      norm_num
    | true =>
      show (1 / 2 : ℝ) ≤ 1 / 2
      norm_num

/-- Type weights of the least favourable prior R. -/
noncomputable def priorR (r : ℝ) : Sum Unit Bool → ℝ
  | Sum.inl _ => 1 / 3 - 44 * r / 7
  | Sum.inr false => 96 * r / 7
  | Sum.inr true => 2 / 3 - 52 * r / 7

/-- Type weights of the prior B, concentrated on level 1/2. -/
noncomputable def priorB : Sum Unit Bool → ℝ
  | Sum.inl _ => 0
  | Sum.inr false => 0
  | Sum.inr true => 1

theorem priorR_low (r : ℝ) : priorR r (Sum.inl ()) = 1 / 3 - 44 * r / 7 := rfl

theorem priorR_mid (r : ℝ) : priorR r (Sum.inr false) = 96 * r / 7 := rfl

theorem priorR_high (r : ℝ) : priorR r (Sum.inr true) = 2 / 3 - 52 * r / 7 := rfl

theorem priorB_low : priorB (Sum.inl ()) = 0 := rfl

theorem priorB_mid : priorB (Sum.inr false) = 0 := rfl

theorem priorB_high : priorB (Sum.inr true) = 1 := rfl

theorem type_sum (f : Sum Unit Bool → ℝ) :
    ∑ t, f t = f (Sum.inl ()) + (f (Sum.inr true) + f (Sum.inr false)) := by
  have h1 : ∑ i : Unit, f (Sum.inl i) = f (Sum.inl ()) := by simp
  have h2 : ∑ j : Bool, f (Sum.inr j) = f (Sum.inr true) + f (Sum.inr false) := by simp
  rw [sum_over_sum f, h1, h2]

theorem priorR_avg (r : ℝ) (f : Sum Unit Bool → ℝ) :
    ∑ t, priorR r t * f t = (1 / 3 - 44 * r / 7) * f (Sum.inl ()) +
      ((2 / 3 - 52 * r / 7) * f (Sum.inr true) + 96 * r / 7 * f (Sum.inr false)) := by
  have h : ∑ t, priorR r t * f t = priorR r (Sum.inl ()) * f (Sum.inl ()) +
      (priorR r (Sum.inr true) * f (Sum.inr true) +
        priorR r (Sum.inr false) * f (Sum.inr false)) :=
    type_sum (fun t => priorR r t * f t)
  rw [h, priorR_low, priorR_high, priorR_mid]

/-- First two moments of the level under R: E h = 1/3 - 2 r/7 and E h^2 = 1/6 - r. -/
theorem priorR_quadratic (r a b c : ℝ) (f : Sum Unit Bool → ℝ)
    (hf : ∀ t, f t = a + b * level t + c * (level t * level t)) :
    ∑ t, priorR r t * f t = a + b * (1 / 3 - 2 * r / 7) + c * (1 / 6 - r) := by
  rw [priorR_avg r f, hf (Sum.inl ()), hf (Sum.inr true), hf (Sum.inr false), level_low,
    level_high, level_mid]
  linarith

theorem priorB_avg (f : Sum Unit Bool → ℝ) : ∑ t, priorB t * f t = f (Sum.inr true) := by
  have h : ∑ t, priorB t * f t = priorB (Sum.inl ()) * f (Sum.inl ()) +
      (priorB (Sum.inr true) * f (Sum.inr true) +
        priorB (Sum.inr false) * f (Sum.inr false)) :=
    type_sum (fun t => priorB t * f t)
  rw [h, priorB_low, priorB_high, priorB_mid]
  simp

theorem priorR_total (r : ℝ) : ∑ t, priorR r t = 1 := by
  rw [type_sum (priorR r), priorR_low, priorR_high, priorR_mid]
  linarith

theorem priorB_total : ∑ t, priorB t = 1 := by
  rw [type_sum priorB, priorB_low, priorB_high, priorB_mid]
  norm_num

theorem priorR_nonneg (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (t : Sum Unit Bool) :
    0 ≤ priorR r t := by
  rcases t with u | b
  · show (0 : ℝ) ≤ 1 / 3 - 44 * r / 7
    linarith
  · cases b with
    | false =>
      show (0 : ℝ) ≤ 96 * r / 7
      linarith
    | true =>
      show (0 : ℝ) ≤ 2 / 3 - 52 * r / 7
      linarith

theorem priorB_nonneg (t : Sum Unit Bool) : 0 ≤ priorB t := by
  rcases t with u | b
  · show (0 : ℝ) ≤ 0
    norm_num
  · cases b with
    | false =>
      show (0 : ℝ) ≤ 0
      norm_num
    | true =>
      show (0 : ℝ) ≤ 1
      norm_num

/-- R dominates R(B) times B, with R(B) = 2/3 - 52 r/7. -/
theorem prior_dom (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (t : Sum Unit Bool) :
    (2 / 3 - 52 * r / 7) * priorB t ≤ priorR r t := by
  rcases t with u | b
  · show (2 / 3 - 52 * r / 7) * (0 : ℝ) ≤ 1 / 3 - 44 * r / 7
    linarith
  · cases b with
    | false =>
      show (2 / 3 - 52 * r / 7) * (0 : ℝ) ≤ 96 * r / 7
      linarith
    | true =>
      show (2 / 3 - 52 * r / 7) * (1 : ℝ) ≤ 2 / 3 - 52 * r / 7
      linarith

/-! ### Scalar estimates -/

theorem cancel_pos_left (c a b : ℝ) (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  refine not_lt.mp (fun h0 => ?_)
  have h1 : 0 < a - b := by linarith
  have h2 := mul_pos hc h1
  have h3 : c * (a - b) = c * a - c * b := by linarith
  rw [h3] at h2
  linarith

theorem cancel_eq_left (c a b : ℝ) (hc : 0 < c) (h : c * a = c * b) : a = b :=
  le_antisymm (cancel_pos_left c a b hc (le_of_eq h))
    (cancel_pos_left c b a hc (le_of_eq h.symm))

/-- The equation n (y - 5/6 - r) = 1 is y = 5/6 + r + 1/n. -/
theorem surplus_bounds (n y r : ℝ) (hn : 100 ≤ n) (hne : n * (y - 5 / 6 - r) = 1) :
    5 / 6 + r < y ∧ y ≤ 5 / 6 + r + 1 / 100 := by
  have hpos : 5 / 6 + r < y := by
    refine not_le.mp (fun h0 => ?_)
    have h1 : 0 ≤ 5 / 6 + r - y := by linarith
    have hn0 : 0 ≤ n := by linarith
    have h2 := mul_nonneg hn0 h1
    have h3 : n * (5 / 6 + r - y) = -(n * (y - 5 / 6 - r)) := by linarith
    rw [h3, hne] at h2
    linarith
  have h1 : 0 ≤ y - 5 / 6 - r := by linarith
  have hn1 : 0 ≤ n - 100 := by linarith
  have h2 := mul_nonneg hn1 h1
  have h3 : (n - 100) * (y - 5 / 6 - r) =
      n * (y - 5 / 6 - r) - 100 * (y - 5 / 6 - r) := by linarith
  rw [h3, hne] at h2
  exact ⟨hpos, by linarith⟩

/-- Two distinct X actions: R-miss at least 1 - y, and B-miss between 1 - y and 1/4. -/
theorem numeric_distinct_x (n y r : ℝ) (hn : 100 ≤ n) (hne : n * (y - 5 / 6 - r) = 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (f : Sum Unit Bool → ℝ)
    (hf : ∀ t, (n - 1) * f t = level t * (level t * n - 1)) :
    1 - y ≤ ∑ t, priorR r t * f t ∧ 1 - y ≤ f (Sum.inr true) ∧
      f (Sum.inr true) ≤ 1 / 4 := by
  obtain ⟨b1, b2⟩ := surplus_bounds n y r hn hne
  have hpos : 0 < n - 1 := by linarith
  have hnr : 0 ≤ n * r := mul_nonneg (by linarith) (le_of_lt hr0)
  have e2 : (n - 1) * (1 - y) = n * (1 / 6 - r) - n * (y - 5 / 6 - r) - 1 + y := by linarith
  have e1 : (n - 1) * ∑ t, priorR r t * f t = ∑ t, priorR r t * ((n - 1) * f t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => mul_left_comm (n - 1) (priorR r t) (f t))
  have hs : ∑ t, priorR r t * ((n - 1) * f t) =
      0 + (-1) * (1 / 3 - 2 * r / 7) + n * (1 / 6 - r) :=
    priorR_quadratic r 0 (-1) n (fun t => (n - 1) * f t) (fun t => (hf t).trans (by linarith))
  have hB := hf (Sum.inr true)
  rw [level_high] at hB
  refine ⟨?_, ?_, ?_⟩
  · refine cancel_pos_left (n - 1) _ _ hpos ?_
    rw [e1, hs, e2, hne]
    linarith
  · refine cancel_pos_left (n - 1) _ _ hpos ?_
    rw [hB, e2, hne]
    linarith
  · refine cancel_pos_left (n - 1) _ _ hpos ?_
    rw [hB]
    linarith

/-- A designated Z pair has miss 1 - y at every type. -/
theorem numeric_z_pair (n y r : ℝ) (hn : 100 ≤ n) (hne : n * (y - 5 / 6 - r) = 1)
    (hr0 : 0 < r) (f : Sum Unit Bool → ℝ) (hf : ∀ t, f t = 1 - y) :
    1 - y ≤ ∑ t, priorR r t * f t ∧ 1 - y ≤ f (Sum.inr true) ∧
      f (Sum.inr true) ≤ 1 / 4 := by
  obtain ⟨b1, b2⟩ := surplus_bounds n y r hn hne
  have hS := priorR_quadratic r (1 - y) 0 0 f (fun t => (hf t).trans (by simp))
  have hB := hf (Sum.inr true)
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]
    linarith
  · linarith
  · linarith

/-- A designated Y pair has R-miss 1/6 + 2 r/7. -/
theorem numeric_y_pair (n y r : ℝ) (hn : 100 ≤ n) (hne : n * (y - 5 / 6 - r) = 1)
    (f : Sum Unit Bool → ℝ) (hf : ∀ t, f t = 1 / 2 - level t) :
    1 - y + 9 * r / 7 ≤ ∑ t, priorR r t * f t := by
  obtain ⟨b1, b2⟩ := surplus_bounds n y r hn hne
  have hS := priorR_quadratic r (1 / 2) (-1) 0 f (fun t => (hf t).trans (by linarith))
  rw [hS]
  linarith

/-- The remaining range categories: R-miss at least 1 - y + 9 r/7 and B-miss at least 1 - y. -/
theorem numeric_other (n y r : ℝ) (hn : 100 ≤ n) (hne : n * (y - 5 / 6 - r) = 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (f : Sum Unit Bool → ℝ)
    (hf : (∀ t, f t = level t) ∨ (∀ t, f t = level t * (1 - (1 / 2 + level t) / 2)) ∨
      (∀ t, f t = level t * (1 - y / 2)) ∨ (∀ t, f t = 1 - (1 / 2 + level t) / 2) ∨
      (∀ t, f t = 1 - y / 2) ∨ (∀ t, 1 / 4 ≤ f t)) :
    1 - y + 9 * r / 7 ≤ ∑ t, priorR r t * f t ∧ 1 - y ≤ f (Sum.inr true) := by
  obtain ⟨b1, b2⟩ := surplus_bounds n y r hn hne
  rcases hf with hf | hf | hf | hf | hf | hf
  · have hS := priorR_quadratic r 0 1 0 f (fun t => (hf t).trans (by simp))
    have hB := hf (Sum.inr true)
    rw [level_high] at hB
    constructor
    · rw [hS]
      linarith
    · linarith
  · have hS := priorR_quadratic r 0 (3 / 4) (-1 / 2) f (fun t => (hf t).trans (by linarith))
    have hB := hf (Sum.inr true)
    rw [level_high] at hB
    constructor
    · rw [hS]
      linarith
    · linarith
  · have hS := priorR_quadratic r 0 (1 - y / 2) 0 f (fun t => (hf t).trans (by linarith))
    have hB := hf (Sum.inr true)
    rw [level_high] at hB
    constructor
    · rw [hS]
      have p1 : 0 ≤ 1 - y / 2 - 57 / 100 := by linarith
      have p2 : 0 ≤ 1 / 3 - 2 * r / 7 - 33 / 100 := by linarith
      have hp := mul_nonneg p1 p2
      linarith
    · linarith
  · have hS := priorR_quadratic r (3 / 4) (-1 / 2) 0 f (fun t => (hf t).trans (by linarith))
    have hB := hf (Sum.inr true)
    rw [level_high] at hB
    constructor
    · rw [hS]
      linarith
    · linarith
  · have hS := priorR_quadratic r (1 - y / 2) 0 0 f (fun t => (hf t).trans (by simp))
    have hB := hf (Sum.inr true)
    constructor
    · rw [hS]
      linarith
    · linarith
  · have hS := prior_average_ge (priorR r) f (priorR_nonneg r hr0 hr1) (priorR_total r)
      (1 / 4) hf
    have hB := hf (Sum.inr true)
    constructor
    · linarith
    · linarith

/-! ### Coverage of every ordered action pair -/

/-- Inclusion probabilities of the three-type family with n X actions and Z activity y. -/
def ThreeTypeData {X Y Z P K : Type} [Fintype P] [Fintype K]
    (rej : P → Sum Unit Bool → X → Bool) (act : K → Sum Unit Bool → Sum Y Z → Bool)
    (n y : ℝ) : Prop :=
  (∀ t x, avg (fun w => boolVal (rej w t x)) = level t) ∧
    (∀ t x u, x ≠ u →
      (n - 1) * avg (fun w => boolVal (rej w t x) * boolVal (rej w t u)) =
        level t * (level t * n - 1)) ∧
    (∀ t i, avg (fun k => boolVal (act k t (Sum.inl i))) = 1 / 2 + level t) ∧
    (∀ t z, avg (fun k => boolVal (act k t (Sum.inr z))) = y)

theorem boolVal_sq (b : Bool) : boolVal b * boolVal b = boolVal b := by
  cases b <;> norm_num [boolVal]

theorem bool_ne_not (d e : Bool) (h : ¬ e = d) : e = (!d) := by
  cases d with
  | false =>
    cases e with
    | false => exact absurd rfl h
    | true => rfl
  | true =>
    cases e with
    | false => rfl
    | true => exact absurd rfl h

theorem miss_same_x {T X J P K : Type} [Fintype P] [Fintype K] [Fintype J] [DecidableEq J]
    (hK : Nonempty K) (rej : P → T → X → Bool) (act : K → T → J → Bool) (t : T) (x : X) :
    missAvg rej act t (Sum.inl x) (Sum.inl x) = avg (fun w => boolVal (rej w t x)) := by
  rw [missAvg_xx hK rej act t x x]
  exact avg_congr (fun w => boolVal_sq (rej w t x))

/-- Exhaustive classification of ordered action pairs, with the conditional miss probability of
each category at every type. Repeated actions and both orders are included. -/
theorem three_type_table {X Y Z P K : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype P] [Fintype K] (hP : Nonempty P) (hK : Nonempty K)
    (rej : P → Sum Unit Bool → X → Bool) (act : K → Sum Unit Bool → Sum Y Z → Bool)
    (n y : ℝ) (hD : ThreeTypeData rej act n y) (a b : Sum X (Prod (Sum Y Z) Bool)) :
    (((∀ i e, a ≠ Sum.inr (Sum.inl i, e)) ∧ (∀ i e, b ≠ Sum.inr (Sum.inl i, e))) ∧
      ((∀ t, (n - 1) * missAvg rej act t a b = level t * (level t * n - 1)) ∨
        (∀ t, missAvg rej act t a b = 1 - y))) ∨
    ((∃ i e, a = Sum.inr (Sum.inl i, e) ∧ b = Sum.inr (Sum.inl i, (!e))) ∧
      (∀ t, missAvg rej act t a b = 1 / 2 - level t)) ∨
    (∀ t, missAvg rej act t a b = level t) ∨
    (∀ t, missAvg rej act t a b = level t * (1 - (1 / 2 + level t) / 2)) ∨
    (∀ t, missAvg rej act t a b = level t * (1 - y / 2)) ∨
    (∀ t, missAvg rej act t a b = 1 - (1 / 2 + level t) / 2) ∨
    (∀ t, missAvg rej act t a b = 1 - y / 2) ∨
    (∀ t, 1 / 4 ≤ missAvg rej act t a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := hD
  rcases a with x | ⟨j, d⟩
  · rcases b with u | ⟨k, e⟩
    · rcases Classical.em (x = u) with hx | hx
      · rw [← hx]
        refine Or.inr (Or.inr (Or.inl (fun t => ?_)))
        rw [miss_same_x hK rej act t x, h1 t x]
      · refine Or.inl ⟨⟨fun i e h => ?_, fun i e h => ?_⟩, Or.inl (fun t => ?_)⟩
        · cases h
        · cases h
        · rw [missAvg_xx hK rej act t x u]
          exact h2 t x u hx
    · rcases k with i | z
      · refine Or.inr (Or.inr (Or.inr (Or.inl (fun t => ?_))))
        rw [missAvg_xj hK rej act t x (Sum.inl i) e, h1 t x, h3 t i]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun t => ?_)))))
        rw [missAvg_xj hK rej act t x (Sum.inr z) e, h1 t x, h4 t z]
  · rcases b with u | ⟨k, e⟩
    · rcases j with i | z
      · refine Or.inr (Or.inr (Or.inr (Or.inl (fun t => ?_))))
        rw [missAvg_comm rej act t (Sum.inr (Sum.inl i, d)) (Sum.inl u),
          missAvg_xj hK rej act t u (Sum.inl i) d, h1 t u, h3 t i]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun t => ?_)))))
        rw [missAvg_comm rej act t (Sum.inr (Sum.inr z, d)) (Sum.inl u),
          missAvg_xj hK rej act t u (Sum.inr z) d, h1 t u, h4 t z]
    · rcases Classical.em (j = k) with hjk | hjk
      · rw [← hjk]
        rcases Classical.em (e = d) with hde | hde
        · rw [hde]
          rcases j with i | z
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun t => ?_))))))
            rw [missAvg_repeat hP hK rej act t (Sum.inl i) d, h3 t i]
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun t => ?_)))))))
            rw [missAvg_repeat hP hK rej act t (Sum.inr z) d, h4 t z]
        · rw [bool_ne_not d e hde]
          rcases j with i | z
          · refine Or.inr (Or.inl ⟨⟨i, d, rfl, rfl⟩, fun t => ?_⟩)
            rw [missAvg_pair hP hK rej act t (Sum.inl i) d, h3 t i]
            linarith
          · refine Or.inl ⟨⟨fun i c h => ?_, fun i c h => ?_⟩, Or.inr (fun t => ?_)⟩
            · cases h
            · cases h
            · rw [missAvg_pair hP hK rej act t (Sum.inr z) d, h4 t z]
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fun t => ?_)))))))
        exact missAvg_distinct_pairs hP hK rej act t j k hjk d e

/-- Every ordered pair is exceptional and avoids Y, or is a designated Y pair, or is
uninformative under both priors. The gap is 9 r/7. -/
theorem three_type_range {X Y Z P K : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype P] [Fintype K] (hP : Nonempty P) (hK : Nonempty K)
    (rej : P → Sum Unit Bool → X → Bool) (act : K → Sum Unit Bool → Sum Y Z → Bool)
    (n y r : ℝ) (hn : 100 ≤ n) (hne : n * (y - 5 / 6 - r) = 1) (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 100) (hD : ThreeTypeData rej act n y)
    (a b : Sum X (Prod (Sum Y Z) Bool)) :
    ((1 - y ≤ ∑ t, priorR r t * missAvg rej act t a b ∧
        1 - y ≤ missAvg rej act (Sum.inr true) a b ∧
        missAvg rej act (Sum.inr true) a b ≤ 1 / 4) ∧
      ((∀ i e, a ≠ Sum.inr (Sum.inl i, e)) ∧ (∀ i e, b ≠ Sum.inr (Sum.inl i, e)))) ∨
    (1 - y + 9 * r / 7 ≤ ∑ t, priorR r t * missAvg rej act t a b ∧
      (∃ i e, a = Sum.inr (Sum.inl i, e) ∧ b = Sum.inr (Sum.inl i, (!e)))) ∨
    (1 - y + 9 * r / 7 ≤ ∑ t, priorR r t * missAvg rej act t a b ∧
      1 - y ≤ missAvg rej act (Sum.inr true) a b) := by
  rcases three_type_table hP hK rej act n y hD a b with ⟨hav, hf | hf⟩ | ⟨hex, hf⟩ | hf
  · exact Or.inl ⟨numeric_distinct_x n y r hn hne hr0 hr1
      (fun t => missAvg rej act t a b) hf, hav⟩
  · exact Or.inl ⟨numeric_z_pair n y r hn hne hr0 (fun t => missAvg rej act t a b) hf, hav⟩
  · exact Or.inr (Or.inl ⟨numeric_y_pair n y r hn hne
      (fun t => missAvg rej act t a b) hf, hex⟩)
  · exact Or.inr (Or.inr (numeric_other n y r hn hne hr0 hr1
      (fun t => missAvg rej act t a b) hf))

/-- A repeated action is rejected with probability at least 1/2 at level 1/2. -/
theorem three_type_single {X Y Z P K : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype P] [Fintype K] (hP : Nonempty P) (hK : Nonempty K)
    (rej : P → Sum Unit Bool → X → Bool) (act : K → Sum Unit Bool → Sum Y Z → Bool)
    (n y : ℝ) (hy1 : y ≤ 1) (hD : ThreeTypeData rej act n y)
    (a : Sum X (Prod (Sum Y Z) Bool)) :
    1 / 2 ≤ missAvg rej act (Sum.inr true) a a := by
  obtain ⟨h1, _, h3, h4⟩ := hD
  rcases a with x | ⟨j, e⟩
  · have h : missAvg rej act (Sum.inr true) (Sum.inl x) (Sum.inl x) = 1 / 2 := by
      rw [miss_same_x hK rej act (Sum.inr true) x, h1 (Sum.inr true) x, level_high]
    linarith
  · rcases j with i | z
    · have h : missAvg rej act (Sum.inr true) (Sum.inr (Sum.inl i, e))
          (Sum.inr (Sum.inl i, e)) = 1 - (1 / 2 + 1 / 2) / 2 := by
        rw [missAvg_repeat hP hK rej act (Sum.inr true) (Sum.inl i) e,
          h3 (Sum.inr true) i, level_high]
      linarith
    · have h : missAvg rej act (Sum.inr true) (Sum.inr (Sum.inr z, e))
          (Sum.inr (Sum.inr z, e)) = 1 - y / 2 := by
        rw [missAvg_repeat hP hK rej act (Sum.inr true) (Sum.inr z) e,
          h4 (Sum.inr true) z]
      linarith

/-! ### State priors that are uniform within type -/

noncomputable def typePrior {T V : Type} [Fintype V] (R : T → ℝ) (h : Prod T V) : ℝ :=
  R h.1 / (∑ _s : V, (1 : ℝ))

theorem typePrior_nonneg {T V : Type} [Fintype V] (hV : Nonempty V) (R : T → ℝ)
    (hR : ∀ t, 0 ≤ R t) (h : Prod T V) : 0 ≤ typePrior R h := by
  unfold typePrior
  exact div_nonneg (hR h.1) (le_of_lt (total_pos hV))

theorem typePrior_total {T V : Type} [Fintype T] [Fintype V] (hV : Nonempty V) (R : T → ℝ)
    (hR : ∑ t, R t = 1) : ∑ h : Prod T V, typePrior R h = 1 := by
  have h : ∑ z : Prod T V, typePrior R z * 1 = ∑ t, R t * avg (fun _s : V => (1 : ℝ)) :=
    prior_type_average R (fun _ => (1 : ℝ))
  rw [avg_const hV 1] at h
  simp only [mul_one] at h
  exact h.trans hR

theorem scaled_weight_le (a b c N : ℝ) (hN : 0 < N) (h : a * b ≤ c) :
    a * (b / N) ≤ c / N := by
  have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos.mpr hN))
  rw [div_eq_mul_inv b N, div_eq_mul_inv c N, ← mul_assoc]
  exact h1

theorem typePrior_dom {T V : Type} [Fintype V] (hV : Nonempty V) (a : ℝ) (B R : T → ℝ)
    (hle : ∀ t, a * B t ≤ R t) (h : Prod T V) : a * typePrior B h ≤ typePrior R h := by
  unfold typePrior
  exact scaled_weight_le a (B h.1) (R h.1) _ (total_pos hV) (hle h.1)

theorem three_type_cover_R {X Y Z P K : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype P] [Fintype K] (hP : Nonempty P) (hK : Nonempty K)
    (rej : P → Sum Unit Bool → X → Bool) (act : K → Sum Unit Bool → Sum Y Z → Bool)
    (r : ℝ) (F : Bool → Sum X (Prod (Sum Y Z) Bool)) :
    ∑ h : Prod (Sum Unit Bool) (Prod P (Prod K (Sum Y Z → Bool))),
        typePrior (priorR r) h * pairCover (familyAcc rej act) F h =
      1 - ∑ t, priorR r t * missAvg rej act t (F true) (F false) :=
  family_cover_average hP hK rej act (priorR r) (priorR_total r) F

theorem three_type_cover_B {X Y Z P K : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype P] [Fintype K] (hP : Nonempty P) (hK : Nonempty K)
    (rej : P → Sum Unit Bool → X → Bool) (act : K → Sum Unit Bool → Sum Y Z → Bool)
    (F : Bool → Sum X (Prod (Sum Y Z) Bool)) :
    ∑ h : Prod (Sum Unit Bool) (Prod P (Prod K (Sum Y Z → Bool))),
        typePrior priorB h * pairCover (familyAcc rej act) F h =
      1 - missAvg rej act (Sum.inr true) (F true) (F false) := by
  have h : ∑ h : Prod (Sum Unit Bool) (Prod P (Prod K (Sum Y Z → Bool))),
        typePrior priorB h * pairCover (familyAcc rej act) F h =
      1 - ∑ t, priorB t * missAvg rej act t (F true) (F false) :=
    family_cover_average hP hK rej act priorB priorB_total F
  have e : ∑ t, priorB t * missAvg rej act t (F true) (F false) =
      missAvg rej act (Sum.inr true) (F true) (F false) :=
    priorB_avg (fun t => missAvg rej act t (F true) (F false))
  rw [e] at h
  exact h

theorem pairCover_const {H A : Type} (acc : H → A → Bool) (a : A) (h : H) :
    pairCover acc (fun _ => a) h = hit acc h a := by
  show (if (acc h a || acc h a) then (1 : ℝ) else 0) = (if acc h a then 1 else 0)
  cases acc h a <;> norm_num

/-- Singleton bound under B. -/
theorem three_type_single_success {X Y Z P K : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype P] [Fintype K] (hP : Nonempty P) (hK : Nonempty K)
    (rej : P → Sum Unit Bool → X → Bool) (act : K → Sum Unit Bool → Sum Y Z → Bool)
    (n y : ℝ) (hy1 : y ≤ 1) (hD : ThreeTypeData rej act n y)
    (a : Sum X (Prod (Sum Y Z) Bool)) :
    ∑ h : Prod (Sum Unit Bool) (Prod P (Prod K (Sum Y Z → Bool))),
        typePrior priorB h * hit (familyAcc rej act) h a ≤ 1 / 2 := by
  have e : ∑ h : Prod (Sum Unit Bool) (Prod P (Prod K (Sum Y Z → Bool))),
        typePrior priorB h * hit (familyAcc rej act) h a =
      ∑ h : Prod (Sum Unit Bool) (Prod P (Prod K (Sum Y Z → Bool))),
        typePrior priorB h * pairCover (familyAcc rej act) (fun _ => a) h :=
    Finset.sum_congr rfl (fun h _ => by rw [pairCover_const (familyAcc rej act) a h])
  have c : ∑ h : Prod (Sum Unit Bool) (Prod P (Prod K (Sum Y Z → Bool))),
        typePrior priorB h * pairCover (familyAcc rej act) (fun _ => a) h =
      1 - missAvg rej act (Sum.inr true) a a :=
    three_type_cover_B hP hK rej act (fun _ => a)
  have s := three_type_single hP hK rej act n y hy1 hD a
  rw [e, c]
  linarith

/-- No range has R-coverage above y. -/
theorem three_type_cover_le {X Y Z P K : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype P] [Fintype K] (hP : Nonempty P) (hK : Nonempty K)
    (rej : P → Sum Unit Bool → X → Bool) (act : K → Sum Unit Bool → Sum Y Z → Bool)
    (n y r : ℝ) (hn : 100 ≤ n) (hne : n * (y - 5 / 6 - r) = 1) (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 100) (hD : ThreeTypeData rej act n y)
    (F : Bool → Sum X (Prod (Sum Y Z) Bool)) :
    ∑ h : Prod (Sum Unit Bool) (Prod P (Prod K (Sum Y Z → Bool))),
        typePrior (priorR r) h * pairCover (familyAcc rej act) F h ≤ y := by
  rw [three_type_cover_R hP hK rej act r F]
  rcases three_type_range hP hK rej act n y r hn hne hr0 hr1 hD (F true) (F false) with
    ⟨⟨h1, _⟩, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · linarith
  · linarith
  · linarith

/-! ### The refitting lower bound for the three-type family -/

def leftMask {Y Z : Type} : Sum Y Z → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

theorem flip_fixes {X Y Z : Type} (acc1 acc2 : Sum X (Prod (Sum Y Z) Bool) → Bool)
    (h2 : ∀ x, acc1 (Sum.inl x) = acc2 (Sum.inl x))
    (h3 : ∀ z e, acc1 (Sum.inr (Sum.inr z, e)) = acc2 (Sum.inr (Sum.inr z, e)))
    (a : Sum X (Prod (Sum Y Z) Bool)) (ha : ∀ i e, a ≠ Sum.inr (Sum.inl i, e)) :
    acc1 a = acc2 a := by
  rcases a with x | ⟨j, e⟩
  · exact h2 x
  · rcases j with i | z
    · exact absurd rfl (ha i e)
    · exact h3 z e

/-- All premises of admissible_refit_lower_bound hold for the three-type family, so every
eligible refitted policy buys with probability at least s - (2 s - 1) eta/Delta, where
s = 1/(4 (y - 1/2)) and Delta = 9 r/7. -/
theorem three_type_refit_lower_bound {X Y Z P K : Type} [Fintype X] [Fintype Y]
    [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype P] [Fintype K]
    (hP : Nonempty P) (hK : Nonempty K)
    (rej : P → Sum Unit Bool → X → Bool) (act : K → Sum Unit Bool → Sum Y Z → Bool)
    (n y r : ℝ) (hn : 100 ≤ n) (hne : n * (y - 5 / 6 - r) = 1) (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 100) (hD : ThreeTypeData rej act n y) (eta q : ℝ)
    (hadm : AdmissibleRefit (familyAcc rej act) y eta (3 / 4) q) :
    1 / (4 * (y - 1 / 2)) - (2 * (1 / (4 * (y - 1 / 2))) - 1) * (eta / (9 * r / 7)) ≤ q := by
  obtain ⟨b1, b2⟩ := surplus_bounds n y r hn hne
  have hV : Nonempty (Prod P (Prod K (Sum Y Z → Bool))) := by
    obtain ⟨p⟩ := hP
    obtain ⟨k⟩ := hK
    exact ⟨(p, (k, fun _ => true))⟩
  have cls := three_type_range hP hK rej act n y r hn hne hr0 hr1 hD
  have cR := three_type_cover_R hP hK rej act r
  have cB := three_type_cover_B hP hK rej act
  have sg := three_type_single_success hP hK rej act n y (by linarith) hD
  have hnear : ∀ F : Bool → Sum X (Prod (Sum Y Z) Bool),
      y - 9 * r / 7 < ∑ h : Prod (Sum Unit Bool) (Prod P (Prod K (Sum Y Z → Bool))),
        typePrior (priorR r) h * pairCover (familyAcc rej act) F h →
      missAvg rej act (Sum.inr true) (F true) (F false) ≤ 1 / 4 ∧
        ((∀ i e, F true ≠ Sum.inr (Sum.inl i, e)) ∧
          (∀ i e, F false ≠ Sum.inr (Sum.inl i, e))) := by
    intro F hF
    rw [cR F] at hF
    rcases cls (F true) (F false) with ⟨⟨_, _, h3⟩, h4⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨h3, h4⟩
    · exact absurd hF (not_lt.mpr (by linarith))
    · exact absurd hF (not_lt.mpr (by linarith))
  obtain ⟨tau, t1, t2, t3, t4⟩ :=
    family_orientation_flip rej act (leftMask : Sum Y Z → Bool)
  refine admissible_refit_lower_bound (familyAcc rej act) (typePrior (priorR r))
    (typePrior priorB) (typePrior_nonneg hV (priorR r) (priorR_nonneg r hr0 hr1))
    (typePrior_total hV (priorR r) (priorR_total r))
    (typePrior_nonneg hV priorB priorB_nonneg) (typePrior_total hV priorB priorB_total)
    y eta (9 * r / 7) (2 / 3 - 52 * r / 7) (by linarith) (by linarith) (by linarith)
    (by linarith)
    (typePrior_dom hV (2 / 3 - 52 * r / 7) priorB (priorR r) (prior_dom r hr0 hr1)) sg
    (three_type_cover_le hP hK rej act n y r hn hne hr0 hr1 hD) ?_ ?_ q hadm
  · intro F hF
    obtain ⟨h1, _⟩ := hnear F hF
    refine split_mass_ge_half (familyAcc rej act) (typePrior priorB) sg F ?_
    rw [cB F]
    linarith
  · intro G
    rcases cls (G true) (G false) with ⟨⟨_, h2, _⟩, _⟩ | ⟨_, i, e, hGt, hGf⟩ | ⟨_, h2⟩
    · refine Or.inl ?_
      rw [cB G]
      linarith
    · refine Or.inr ⟨tau, ?_, ?_, ?_⟩
      · intro h
        unfold typePrior
        rw [t1 h]
      · intro h b hb
        cases b with
        | false =>
          rw [hGf] at hb
          rw [hGf]
          exact t4 h (Sum.inl i) (!e) rfl hb
        | true =>
          rw [hGt] at hb
          rw [hGt]
          exact t4 h (Sum.inl i) e rfl hb
      · intro F hF h b
        obtain ⟨_, h4, h5⟩ := hnear F hF
        cases b with
        | false =>
          exact flip_fixes (familyAcc rej act (tau h)) (familyAcc rej act h) (t2 h)
            (fun z c => t3 h (Sum.inr z) c rfl) (F false) h5
        | true =>
          exact flip_fixes (familyAcc rej act (tau h)) (familyAcc rej act h) (t2 h)
            (fun z c => t3 h (Sum.inr z) c rfl) (F true) h4
    · refine Or.inl ?_
      rw [cB G]
      linarith

/-! ### Explicit base patterns and their counts
There are 4 m X actions, indexed by Prod (Prod Bool Bool) (Fin m), four designated Y pairs, and
A + C designated Z pairs of which A are active. -/

def instRej : Sum Unit Bool → Prod Bool Bool → Bool
  | Sum.inl _, _ => false
  | Sum.inr false, b => b.1 && b.2
  | Sum.inr true, b => b.1

def instAct : Sum Unit Bool → Prod Bool Bool → Bool
  | Sum.inl _, b => b.1
  | Sum.inr false, b => b.1 || b.2
  | Sum.inr true, _ => true

theorem count_ones (k : ℕ) : ∑ _i : Fin k, (1 : ℝ) = (k : ℝ) := by simp

theorem bool_sum (f : Bool → ℝ) : ∑ b, f b = f true + f false := by
  simp

theorem quad_sum (g : Prod Bool Bool → ℝ) :
    ∑ b, g b = g (true, true) + g (true, false) + g (false, true) + g (false, false) := by
  have h1 : ∀ i : Bool, ∑ j : Bool, g (i, j) = g (i, true) + g (i, false) :=
    fun i => bool_sum (fun j => g (i, j))
  have h2 : ∑ i : Bool, ∑ j : Bool, g (i, j) =
      ∑ i : Bool, (g (i, true) + g (i, false)) := Finset.sum_congr rfl (fun i _ => h1 i)
  have h3 : ∑ i : Bool, (g (i, true) + g (i, false)) =
      (g (true, true) + g (true, false)) + (g (false, true) + g (false, false)) :=
    bool_sum (fun i => g (i, true) + g (i, false))
  exact (((sum_over_prod g).trans h2).trans h3).trans (add_assoc _ _ _).symm

theorem block_count {V : Type} [Fintype V] (g : Prod Bool Bool → ℝ) :
    ∑ x : Prod (Prod Bool Bool) V, g x.1 =
      (g (true, true) + g (true, false) + g (false, true) + g (false, false)) *
        ∑ _v : V, (1 : ℝ) := by
  have h : ∑ x : Prod (Prod Bool Bool) V, g x.1 * 1 = (∑ b, g b) * ∑ _v : V, (1 : ℝ) :=
    sum_prod_mul g (fun _ : V => (1 : ℝ))
  simp only [mul_one] at h
  rw [quad_sum g] at h
  exact h

theorem rej_quad (t : Sum Unit Bool) :
    boolVal (instRej t (true, true)) + boolVal (instRej t (true, false)) +
      boolVal (instRej t (false, true)) + boolVal (instRej t (false, false)) =
        4 * level t := by
  rcases t with u | b
  · show boolVal false + boolVal false + boolVal false + boolVal false = 4 * (0 : ℝ)
    rw [boolVal_false]
    norm_num
  · cases b with
    | false =>
      show boolVal true + boolVal false + boolVal false + boolVal false = 4 * (1 / 4 : ℝ)
      rw [boolVal_true, boolVal_false]
      norm_num
    | true =>
      show boolVal true + boolVal true + boolVal false + boolVal false = 4 * (1 / 2 : ℝ)
      rw [boolVal_true, boolVal_false]
      norm_num

theorem act_quad (t : Sum Unit Bool) :
    boolVal (instAct t (true, true)) + boolVal (instAct t (true, false)) +
      boolVal (instAct t (false, true)) + boolVal (instAct t (false, false)) =
        (1 / 2 + level t) * 4 := by
  rcases t with u | b
  · show boolVal true + boolVal true + boolVal false + boolVal false =
      (1 / 2 + (0 : ℝ)) * 4
    rw [boolVal_true, boolVal_false]
    norm_num
  · cases b with
    | false =>
      show boolVal true + boolVal true + boolVal true + boolVal false =
        (1 / 2 + (1 / 4 : ℝ)) * 4
      rw [boolVal_true, boolVal_false]
      norm_num
    | true =>
      show boolVal true + boolVal true + boolVal true + boolVal true =
        (1 / 2 + (1 / 2 : ℝ)) * 4
      rw [boolVal_true]
      norm_num

theorem rej_count (m : ℕ) (t : Sum Unit Bool) :
    ∑ x : Prod (Prod Bool Bool) (Fin m), boolVal (instRej t x.1) =
      level t * (4 * (m : ℝ)) := by
  have h : ∑ x : Prod (Prod Bool Bool) (Fin m), boolVal (instRej t x.1) =
      (boolVal (instRej t (true, true)) + boolVal (instRej t (true, false)) +
        boolVal (instRej t (false, true)) + boolVal (instRej t (false, false))) *
        ∑ _v : Fin m, (1 : ℝ) :=
    block_count (fun b => boolVal (instRej t b))
  rw [h, rej_quad t, count_ones m]
  linarith

theorem act_count (t : Sum Unit Bool) :
    ∑ i : Prod Bool Bool, boolVal (instAct t i) = (1 / 2 + level t) * 4 := by
  have h : ∑ i : Prod Bool Bool, boolVal (instAct t i) =
      boolVal (instAct t (true, true)) + boolVal (instAct t (true, false)) +
        boolVal (instAct t (false, true)) + boolVal (instAct t (false, false)) :=
    quad_sum (fun b => boolVal (instAct t b))
  rw [h, act_quad t]

theorem total_x (m : ℕ) :
    ∑ _x : Prod (Prod Bool Bool) (Fin m), (1 : ℝ) = 4 * (m : ℝ) := by
  have h : ∑ _x : Prod (Prod Bool Bool) (Fin m), (1 : ℝ) =
      (1 + 1 + 1 + 1) * ∑ _v : Fin m, (1 : ℝ) := block_count (fun _ => (1 : ℝ))
  rw [h, count_ones m]
  linarith

theorem total_y : ∑ _i : Prod Bool Bool, (1 : ℝ) = 4 := by
  have h : ∑ _i : Prod Bool Bool, (1 : ℝ) = 1 + 1 + 1 + 1 := quad_sum (fun _ => (1 : ℝ))
  rw [h]
  norm_num

theorem total_z (A C : ℕ) :
    ∑ _i : Sum (Fin A) (Fin C), (1 : ℝ) = (A : ℝ) + (C : ℝ) := by
  have h : ∑ _i : Sum (Fin A) (Fin C), (1 : ℝ) =
      (∑ _i : Fin A, (1 : ℝ)) + ∑ _j : Fin C, (1 : ℝ) :=
    sum_over_sum (fun _ : Sum (Fin A) (Fin C) => (1 : ℝ))
  rw [h, count_ones A, count_ones C]

theorem mask_count (A C : ℕ) :
    ∑ i : Sum (Fin A) (Fin C), boolVal (leftMask i) = (A : ℝ) := by
  have h1 : ∑ i : Fin A, boolVal (leftMask (Sum.inl i : Sum (Fin A) (Fin C))) =
      ∑ _i : Fin A, (1 : ℝ) := Finset.sum_congr rfl (fun _ _ => boolVal_true)
  have h2 : ∑ j : Fin C, boolVal (leftMask (Sum.inr j : Sum (Fin A) (Fin C))) = 0 :=
    Finset.sum_eq_zero (fun _ _ => boolVal_false)
  have h : ∑ i : Sum (Fin A) (Fin C), boolVal (leftMask i) =
      (∑ i : Fin A, boolVal (leftMask (Sum.inl i : Sum (Fin A) (Fin C)))) +
        ∑ j : Fin C, boolVal (leftMask (Sum.inr j : Sum (Fin A) (Fin C))) :=
    sum_over_sum (fun i : Sum (Fin A) (Fin C) => boolVal (leftMask i))
  rw [h, h1, h2, count_ones A, add_zero]

/-- Finite pattern spaces realizing the three-type inclusion probabilities, with exact counts in
every state. -/
theorem three_type_instance_exists (m A C : ℕ) (y : ℝ) (hm : 0 < 4 * (m : ℝ))
    (hAC : 0 < (A : ℝ) + (C : ℝ)) (hy : ((A : ℝ) + (C : ℝ)) * y = (A : ℝ)) :
    ∃ (P : Type) (_ : Fintype P) (K : Type) (_ : Fintype K)
      (rej : P → Sum Unit Bool → Prod (Prod Bool Bool) (Fin m) → Bool)
      (act : K → Sum Unit Bool → Sum (Prod Bool Bool) (Sum (Fin A) (Fin C)) → Bool),
      Nonempty P ∧ Nonempty K ∧ ThreeTypeData rej act (4 * (m : ℝ)) y ∧
      (∀ w t, ∑ x, boolVal (rej w t x) =
        level t * ∑ _x : Prod (Prod Bool Bool) (Fin m), (1 : ℝ)) ∧
      (∀ k t, ∑ i, boolVal (act k t (Sum.inl i)) =
        (1 / 2 + level t) * ∑ _i : Prod Bool Bool, (1 : ℝ)) ∧
      (∀ k t, ∑ z, boolVal (act k t (Sum.inr z)) =
        y * ∑ _z : Sum (Fin A) (Fin C), (1 : ℝ)) := by
  obtain ⟨P, iP, K, iK, rej, act, hP, hK, hdes, cY, cZ, aY, aZ⟩ :=
    occupancy_family_exists
      (fun (t : Sum Unit Bool) (x : Prod (Prod Bool Bool) (Fin m)) => instRej t x.1) instAct
      (fun (_ : Sum Unit Bool) (z : Sum (Fin A) (Fin C)) => leftMask z)
  have s1 : ∀ (t : Sum Unit Bool) (x : Prod (Prod Bool Bool) (Fin m)),
      avg (fun w => boolVal (rej w t x)) = level t := by
    intro t x
    have h : (∑ _k : Prod (Prod Bool Bool) (Fin m), (1 : ℝ)) *
        avg (fun w => boolVal (rej w t x)) =
          ∑ k : Prod (Prod Bool Bool) (Fin m), boolVal (instRej t k.1) :=
      design_single_avg hP _ rej hdes t x
    rw [total_x m, rej_count m t] at h
    exact cancel_eq_left (4 * (m : ℝ)) _ _ hm (h.trans (mul_comm _ _))
  have s2 : ∀ (t : Sum Unit Bool) (x u : Prod (Prod Bool Bool) (Fin m)), x ≠ u →
      (4 * (m : ℝ) - 1) * avg (fun w => boolVal (rej w t x) * boolVal (rej w t u)) =
        level t * (level t * (4 * (m : ℝ)) - 1) := by
    intro t x u hx
    have h : ((∑ _k : Prod (Prod Bool Bool) (Fin m), (1 : ℝ)) - 1) *
        avg (fun w => boolVal (rej w t x) * boolVal (rej w t u)) =
          ((∑ k : Prod (Prod Bool Bool) (Fin m), boolVal (instRej t k.1)) - 1) *
            avg (fun w => boolVal (rej w t x)) :=
      design_pair_avg _ rej hdes t u x (fun h => hx h.symm)
    rw [total_x m, rej_count m t, s1 t x] at h
    exact h.trans (mul_comm _ _)
  have s3 : ∀ (t : Sum Unit Bool) (i : Prod Bool Bool),
      avg (fun k => boolVal (act k t (Sum.inl i))) = 1 / 2 + level t := by
    intro t i
    have h := aY t i
    rw [total_y, act_count t] at h
    exact cancel_eq_left 4 _ _ (by norm_num) (h.trans (mul_comm _ _))
  have s4 : ∀ (t : Sum Unit Bool) (z : Sum (Fin A) (Fin C)),
      avg (fun k => boolVal (act k t (Sum.inr z))) = y := by
    intro t z
    have h : (∑ _i : Sum (Fin A) (Fin C), (1 : ℝ)) *
        avg (fun k => boolVal (act k t (Sum.inr z))) =
          ∑ i : Sum (Fin A) (Fin C), boolVal (leftMask i) := aZ t z
    rw [total_z A C, mask_count A C] at h
    exact cancel_eq_left ((A : ℝ) + (C : ℝ)) _ _ hAC (h.trans hy.symm)
  refine ⟨P, iP, K, iK, rej, act, hP, hK, ⟨s1, s2, s3, s4⟩, ?_, ?_, ?_⟩
  · intro w t
    have h : ∑ x, boolVal (rej w t x) =
        ∑ x : Prod (Prod Bool Bool) (Fin m), boolVal (instRej t x.1) := hdes.1 w t
    rw [h, rej_count m t, total_x m]
  · intro k t
    have h := cY k t
    rw [h, act_count t, total_y]
  · intro k t
    have h : ∑ z, boolVal (act k t (Sum.inr z)) =
        ∑ z : Sum (Fin A) (Fin C), boolVal (leftMask z) := cZ k t
    rw [h, mask_count A C, total_z A C]
    exact hy.symm.trans (mul_comm _ _)

/-! ### Uniform lotteries and the values of the instance -/

noncomputable def uniformWeight (D : Type) [Fintype D] (_d : D) : ℝ :=
  1 / (∑ _i : D, (1 : ℝ))

theorem inv_scale (S c : ℝ) (hS : 0 < S) : 1 / S * (c * S) = c := by
  have h : S ≠ 0 := hS.ne'
  have e := quotient_mul_cancel 1 S h
  rw [mul_left_comm (1 / S) c S, e, mul_one]

theorem uniform_average {D : Type} [Fintype D] (hD : Nonempty D) (v : D → ℝ) (c : ℝ)
    (hv : ∑ d, v d = c * ∑ _i : D, (1 : ℝ)) : ∑ d, uniformWeight D d * v d = c := by
  unfold uniformWeight
  rw [← Finset.mul_sum, hv]
  exact inv_scale _ c (total_pos hD)

theorem uniform_lottery {D : Type} [Fintype D] (hD : Nonempty D) :
    IsLottery (uniformWeight D) := by
  refine ⟨fun d => ?_, ?_⟩
  · unfold uniformWeight
    exact div_nonneg (by norm_num) (le_of_lt (total_pos hD))
  · have h := uniform_average hD (fun _ => (1 : ℝ)) 1 (one_mul _).symm
    simp only [mul_one] at h
    exact h

/-- The uniform X lottery succeeds with probability one minus the rejected fraction. -/
theorem uniform_action_lottery {T X J P K : Type} [Fintype X] [Fintype J] (hX : Nonempty X)
    (rej : P → T → X → Bool) (act : K → T → J → Bool) (c : T → ℝ)
    (hc : ∀ w t, ∑ x, boolVal (rej w t x) = c t * ∑ _x : X, (1 : ℝ)) :
    ∃ mu : Sum X (Prod J Bool) → ℝ, IsLottery mu ∧
      ∀ h : Prod T (Prod P (Prod K (J → Bool))),
        ∑ a, mu a * hit (familyAcc rej act) h a = 1 - c h.1 := by
  obtain ⟨mu, hmu, hv⟩ := push_lottery (uniformWeight X) (uniform_lottery hX)
    (fun x => (Sum.inl x : Sum X (Prod J Bool)))
  refine ⟨mu, hmu, fun h => ?_⟩
  obtain ⟨t, s⟩ := h
  have e0 : ∀ x : X, hit (familyAcc rej act) (t, s) (Sum.inl x) =
      1 - boolVal (rej s.1 t x) := by
    intro x
    have h := miss_x rej act t s x
    linarith
  have e1 : ∑ x : X, hit (familyAcc rej act) (t, s) (Sum.inl x) =
      (1 - c t) * ∑ _x : X, (1 : ℝ) := by
    have a1 : ∑ x : X, hit (familyAcc rej act) (t, s) (Sum.inl x) =
        ∑ x : X, (1 - boolVal (rej s.1 t x)) := Finset.sum_congr rfl (fun x _ => e0 x)
    rw [a1, Finset.sum_sub_distrib, hc s.1 t]
    linarith
  exact (hv (fun a => hit (familyAcc rej act) (t, s) a)).trans
    (uniform_average hX (fun x => hit (familyAcc rej act) (t, s) (Sum.inl x)) (1 - c t) e1)

/-- The two endpoints of one pair cover the state exactly when the pair is active. -/
theorem pair_success {T X J P K : Type} (rej : P → T → X → Bool) (act : K → T → J → Bool)
    (t : T) (s : Prod P (Prod K (J → Bool))) (j : J) :
    pairCover (familyAcc rej act) (fun e => Sum.inr (j, e)) (t, s) =
      boolVal (act s.2.1 t j) := by
  have c : pairCover (familyAcc rej act) (fun e => Sum.inr (j, e)) (t, s) =
      1 - (1 - hit (familyAcc rej act) (t, s) (Sum.inr (j, true))) *
        (1 - hit (familyAcc rej act) (t, s) (Sum.inr (j, false))) :=
    pairCover_complement (familyAcc rej act) (fun e => Sum.inr (j, e)) (t, s)
  have h4 : BEq.beq (s.2.2 j) false = (!(BEq.beq (s.2.2 j) true)) :=
    match_not (s.2.2 j) true
  rw [c, miss_j rej act t s j true, miss_j rej act t s j false, h4, opposite_miss]
  linarith

/-- A uniform lottery over a selected group of pairs has coverage equal to the active fraction. -/
theorem uniform_pair_lottery {T X J P K D : Type} [Fintype X] [Fintype J] [Fintype D]
    (hD : Nonempty D) (rej : P → T → X → Bool) (act : K → T → J → Bool) (sel : D → J)
    (c : T → ℝ)
    (hc : ∀ k t, ∑ d, boolVal (act k t (sel d)) = c t * ∑ _d : D, (1 : ℝ)) :
    ∃ nu : (Bool → Sum X (Prod J Bool)) → ℝ, IsLottery nu ∧
      ∀ h : Prod T (Prod P (Prod K (J → Bool))),
        ∑ F : Bool → Sum X (Prod J Bool), nu F * pairCover (familyAcc rej act) F h =
          c h.1 := by
  obtain ⟨nu, hnu, hv⟩ := push_lottery (uniformWeight D) (uniform_lottery hD)
    (fun d => (fun e : Bool => (Sum.inr (sel d, e) : Sum X (Prod J Bool))))
  refine ⟨nu, hnu, fun h => ?_⟩
  obtain ⟨t, s⟩ := h
  have e1 : ∑ d : D, pairCover (familyAcc rej act) (fun e => Sum.inr (sel d, e)) (t, s) =
      ∑ d : D, boolVal (act s.2.1 t (sel d)) :=
    Finset.sum_congr rfl (fun d _ => pair_success rej act t s (sel d))
  exact (hv (fun F => pairCover (familyAcc rej act) F (t, s))).trans
    (uniform_average hD
      (fun d => pairCover (familyAcc rej act) (fun e => Sum.inr (sel d, e)) (t, s)) (c t)
      (e1.trans (hc s.2.1 t)))

/-- Weak duality certificate for the unassisted value. -/
theorem unassisted_value_of_prior {H A : Type} [Fintype H] [Fintype A] (acc : H → A → Bool)
    (x : ℝ) (beta : H → ℝ) (hbeta : ∀ h, 0 ≤ beta h) (total : ∑ h, beta h = 1)
    (hsingle : ∀ a, ∑ h, beta h * hit acc h a ≤ x) (mu : A → ℝ) (hmu : IsLottery mu)
    (hatt : ∀ h, x ≤ ∑ a, mu a * hit acc h a) : IsUnassistedValue acc x := by
  refine ⟨⟨mu, hmu, hatt⟩, fun m v hm hv => ?_⟩
  have h1 : v ≤ ∑ h, beta h * ∑ a, m a * hit acc h a :=
    prior_average_ge beta (fun h => ∑ a, m a * hit acc h a) hbeta total v hv
  have e : ∑ h, beta h * ∑ a, m a * hit acc h a = ∑ a, m a * ∑ h, beta h * hit acc h a :=
    sum_interchange m beta (fun a h => hit acc h a)
  have h2 : ∑ a, m a * ∑ h, beta h * hit acc h a ≤ x :=
    lottery_average_le m (fun a => ∑ h, beta h * hit acc h a) hm.1 hm.2 x hsingle
  exact le_trans h1 (le_trans (le_of_eq e) h2)

/-- Weak duality certificate for the full-purchase value. -/
theorem full_value_of_prior {H A : Type} [Fintype H] [Fintype A] (acc : H → A → Bool)
    (y : ℝ) (rho : H → ℝ) (hrho : ∀ h, 0 ≤ rho h) (total : ∑ h, rho h = 1)
    (hcover : ∀ F : Bool → A, ∑ h, rho h * pairCover acc F h ≤ y)
    (nu : (Bool → A) → ℝ) (hnu : IsLottery nu)
    (hatt : ∀ h, y ≤ ∑ F : Bool → A, nu F * pairCover acc F h) : IsFullValue acc y := by
  refine ⟨⟨nu, hnu, hatt⟩, fun m v hm hv => ?_⟩
  have h1 : v ≤ ∑ h, rho h * ∑ F : Bool → A, m F * pairCover acc F h :=
    prior_average_ge rho (fun h => ∑ F : Bool → A, m F * pairCover acc F h) hrho total v hv
  have e : ∑ h, rho h * ∑ F : Bool → A, m F * pairCover acc F h =
      ∑ F : Bool → A, m F * ∑ h, rho h * pairCover acc F h :=
    sum_interchange m rho (fun F h => pairCover acc F h)
  have h2 : ∑ F : Bool → A, m F * ∑ h, rho h * pairCover acc F h ≤ y :=
    lottery_average_le m (fun F => ∑ h, rho h * pairCover acc F h) hm.1 hm.2 y hcover
  exact le_trans h1 (le_trans (le_of_eq e) h2)

/-- An unpaid lottery and a paid pair lottery with total success 3/2 attain 3/4 at rate 1/2. -/
theorem joint_half_attained {H A : Type} [Fintype A] (acc : H → A → Bool) (mu : A → ℝ)
    (nu : (Bool → A) → ℝ) (hmu : IsLottery mu) (hnu : IsLottery nu)
    (hs : ∀ h, 3 / 2 ≤ (∑ a, mu a * hit acc h a) +
      ∑ F : Bool → A, nu F * pairCover acc F h) : JointAttains acc (3 / 4) (1 / 2) := by
  have b := pair_block acc nu hnu 1 (1 / 2) (by norm_num) (by norm_num)
  have hadm : AdmissibleRefit acc 0 0 (3 / 4) (1 / 2) := by
    refine block_to_policy b mu hmu (fun h => ?_) (fun h => ?_)
    · have p : 0 ≤ ∑ F : Bool → A, nu F * pairCover acc F h :=
        Finset.sum_nonneg (fun F _ => mul_nonneg (hnu.1 F) (pairCover_nonneg acc F h))
      show (0 : ℝ) - 0 ≤ 1 * ∑ F : Bool → A, nu F * pairCover acc F h
      linarith
    · have p := hs h
      show (3 / 4 : ℝ) ≤ 1 / 2 * (∑ F : Bool → A, nu F * pairCover acc F h) +
        (1 - 1 / 2) * ∑ a, mu a * hit acc h a
      linarith
  obtain ⟨Q, iQ, ask, _, p, _, gam, m, _, hp, _, hgam, hm, _, ht, hq⟩ := hadm
  exact ⟨Q, iQ, ask, p, gam, m, fun f => (hp f).1, hq, hgam, hm, ht⟩

/-- Every valid joint rate is at least 1/2 under the singleton bound. -/
theorem joint_rate_ge_half {H A : Type} [Fintype H] [Fintype A] (acc : H → A → Bool)
    (beta : H → ℝ) (hbeta : ∀ h, 0 ≤ beta h) (total : ∑ h, beta h = 1)
    (hsingle : ∀ a, ∑ h, beta h * hit acc h a ≤ 1 / 2) (q : ℝ) (hq1 : q ≤ 1)
    (hj : JointAttains acc (3 / 4) q) : 1 / 2 ≤ q := by
  obtain ⟨Q, iQ, ask, p, gam, mu, hp, hq, hgam, hmu, ht⟩ := hj
  have h := joint_purchase_at_least_half acc beta hbeta total hsingle ask p gam mu hp
    (le_trans (le_of_eq hq) hq1) (fun f => (hgam f).1) (fun f => (hgam f).2) hmu.1 hmu.2 ht
  rw [hq] at h
  exact h

theorem exists_accept {H A : Type} [Fintype A] (acc : H → A → Bool) (mu : A → ℝ) (x : ℝ)
    (hx : 0 < x) (h : H) (hle : x ≤ ∑ a, mu a * hit acc h a) : ∃ a, acc h a = true := by
  refine Classical.byContradiction (fun hno => ?_)
  have z : ∑ a, mu a * hit acc h a = 0 := by
    refine Finset.sum_eq_zero (fun a _ => ?_)
    have ha : acc h a = false := eq_false_of_ne_true (fun hb => hno ⟨a, hb⟩)
    rw [hit_of_false acc h a ha, mul_zero]
  rw [z] at hle
  linarith

/-- Unconditional finite instance for Sections 4 and 5. With 4 m >= 100 X actions, A active out of
A + C designated Z pairs, y = A/(A + C) and 0 < r = y - 5/6 - 1/(4 m) <= 1/100, there is a finite
binary problem with nonempty acceptable sets, unassisted value 1/2, full-purchase value y and
optimal joint rate 1/2 at target 3/4, for which every eta-eligible refitted policy buys with
probability at least s - (2 s - 1) eta/Delta, s = 1/(4 (y - 1/2)), Delta = 9 r/7. -/
theorem three_type_finite_instance (m A C : ℕ) (y r : ℝ) (hm : 100 ≤ 4 * (m : ℝ))
    (hAC : 0 < (A : ℝ) + (C : ℝ)) (hy : ((A : ℝ) + (C : ℝ)) * y = (A : ℝ))
    (hne : 4 * (m : ℝ) * (y - 5 / 6 - r) = 1) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) :
    ∃ (H B : Type) (_ : Fintype H) (_ : Fintype B) (acc : H → B → Bool),
      Nonempty H ∧ (∀ h, ∃ a, acc h a = true) ∧
      IsUnassistedValue acc (1 / 2) ∧ IsFullValue acc y ∧
      JointAttains acc (3 / 4) (1 / 2) ∧
      (∀ q : ℝ, q ≤ 1 → JointAttains acc (3 / 4) q → 1 / 2 ≤ q) ∧
      (∀ eta q : ℝ, AdmissibleRefit acc y eta (3 / 4) q →
        1 / (4 * (y - 1 / 2)) - (2 * (1 / (4 * (y - 1 / 2))) - 1) * (eta / (9 * r / 7)) ≤ q) := by
  obtain ⟨b1, b2⟩ := surplus_bounds (4 * (m : ℝ)) y r hm hne
  have hmr : (0 : ℝ) < (m : ℝ) := by linarith
  have hm0 : 0 < m := Nat.cast_pos.mp hmr
  have hAr : (0 : ℝ) < (A : ℝ) := by
    have hy0 : (0 : ℝ) < y := by linarith
    have hp := mul_pos hAC hy0
    rw [hy] at hp
    exact hp
  have hA0 : 0 < A := Nat.cast_pos.mp hAr
  have hX : Nonempty (Prod (Prod Bool Bool) (Fin m)) := ⟨((true, true), ⟨0, hm0⟩)⟩
  have hY : Nonempty (Prod Bool Bool) := ⟨(true, true)⟩
  have hZ : Nonempty (Sum (Fin A) (Fin C)) := ⟨Sum.inl ⟨0, hA0⟩⟩
  obtain ⟨P, iP, K, iK, rej, act, hP, hK, hD, cX, cY, cZ⟩ :=
    three_type_instance_exists m A C y (by linarith) hAC hy
  have hV : Nonempty (Prod P (Prod K (Sum (Prod Bool Bool) (Sum (Fin A) (Fin C)) → Bool))) := by
    obtain ⟨p⟩ := hP
    obtain ⟨k⟩ := hK
    exact ⟨(p, (k, fun _ => true))⟩
  obtain ⟨mu, hmu, vmu⟩ := uniform_action_lottery hX rej act level cX
  obtain ⟨nY, hnY, vY⟩ :=
    uniform_pair_lottery hY rej act Sum.inl (fun t => 1 / 2 + level t) cY
  obtain ⟨nZ, hnZ, vZ⟩ := uniform_pair_lottery hZ rej act Sum.inr (fun _ => y) cZ
  have sg := three_type_single_success hP hK rej act (4 * (m : ℝ)) y (by linarith) hD
  have attU : ∀ h : Prod (Sum Unit Bool)
      (Prod P (Prod K (Sum (Prod Bool Bool) (Sum (Fin A) (Fin C)) → Bool))),
      1 / 2 ≤ ∑ a, mu a * hit (familyAcc rej act) h a := by
    intro h
    have l := level_le_half h.1
    have v := vmu h
    linarith
  have attJ : ∀ h : Prod (Sum Unit Bool)
      (Prod P (Prod K (Sum (Prod Bool Bool) (Sum (Fin A) (Fin C)) → Bool))),
      3 / 2 ≤ (∑ a, mu a * hit (familyAcc rej act) h a) +
        ∑ F, nY F * pairCover (familyAcc rej act) F h := by
    intro h
    have v := vmu h
    have w : ∑ F, nY F * pairCover (familyAcc rej act) F h = 1 / 2 + level h.1 := vY h
    linarith
  have attZ : ∀ h : Prod (Sum Unit Bool)
      (Prod P (Prod K (Sum (Prod Bool Bool) (Sum (Fin A) (Fin C)) → Bool))),
      y ≤ ∑ F, nZ F * pairCover (familyAcc rej act) F h := fun h => le_of_eq (vZ h).symm
  have bn := typePrior_nonneg hV priorB priorB_nonneg
  have bt := typePrior_total hV priorB priorB_total
  have p0 : Nonempty (Prod (Sum Unit Bool)
      (Prod P (Prod K (Sum (Prod Bool Bool) (Sum (Fin A) (Fin C)) → Bool)))) :=
    hV.elim (fun v => ⟨(Sum.inl (), v)⟩)
  have p2 := unassisted_value_of_prior (familyAcc rej act) (1 / 2) (typePrior priorB) bn bt sg
    mu hmu attU
  have p3 := full_value_of_prior (familyAcc rej act) y (typePrior (priorR r))
    (typePrior_nonneg hV (priorR r) (priorR_nonneg r hr0 hr1))
    (typePrior_total hV (priorR r) (priorR_total r))
    (three_type_cover_le hP hK rej act (4 * (m : ℝ)) y r hm hne hr0 hr1 hD) nZ hnZ attZ
  refine ⟨Prod (Sum Unit Bool)
      (Prod P (Prod K (Sum (Prod Bool Bool) (Sum (Fin A) (Fin C)) → Bool))),
    Sum (Prod (Prod Bool Bool) (Fin m))
      (Prod (Sum (Prod Bool Bool) (Sum (Fin A) (Fin C))) Bool),
    inferInstance, inferInstance, familyAcc rej act, p0, ?_, p2, p3, ?_, ?_, ?_⟩
  · intro h
    exact exists_accept (familyAcc rej act) mu (1 / 2) (by norm_num) h (attU h)
  · exact joint_half_attained (familyAcc rej act) mu nY hmu hnY attJ
  · intro q hq1 hj
    exact joint_rate_ge_half (familyAcc rej act) (typePrior priorB) bn bt sg q hq1 hj
  · intro eta q hadm
    exact three_type_refit_lower_bound hP hK rej act (4 * (m : ℝ)) y r hm hne hr0 hr1 hD
      eta q hadm

end RobustRefitPrice

namespace RobustRefitPrice

/-! ## Section 6: the supremum over finite binary instances
The finite instances of three_type_finite_instance are tuned with integers. With n = 4 m, take
r = k/n where k is the least natural number above n rs, A = 5 n + 6 (k + 1) and
C = n - 6 (k + 1), so y = A/(6 n) = 5/6 + r + 1/n. Monotonicity in r gives an explicit error of
at most 5/n, so no continuity argument is needed. The case eta = 0 is covered by rs = 0. -/

/-! ### Elementary tools -/

/-- If w inverts 4 m then m a w = a/4. -/
theorem quarter_scale (m w a : ℝ) (h : w * (4 * m) = 1) : m * a * w = a / 4 := by
  have h1 : w * (4 * m) * a = 1 * a := by rw [h]
  linarith

theorem root_mono (a b : ℝ) (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases h1 : a ≤ b
  · exact h1
  · exfalso
    have h2 : b < a := not_le.mp h1
    have h3 : 0 < (a - b) * (a + b) := mul_pos (by linarith) (by linarith)
    linarith

/-- The least natural number above a nonnegative real exceeds it by at most one. -/
theorem nat_ceiling (x : ℝ) (hx : 0 ≤ x) : ∃ k : ℕ, x < (k : ℝ) ∧ (k : ℝ) ≤ x + 1 := by
  have aux : ∀ n : ℕ, x < (n : ℝ) → ∃ k : ℕ, x < (k : ℝ) ∧ (k : ℝ) ≤ x + 1 := by
    intro n
    induction n with
    | zero =>
      intro h
      have h1 : x < 0 := lt_of_lt_of_eq h Nat.cast_zero
      exact absurd hx (not_le.mpr h1)
    | succ n ih =>
      intro h
      by_cases hc : x < (n : ℝ)
      · exact ih hc
      · have e : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
        have hc2 : (n : ℝ) ≤ x := not_lt.mp hc
        have h2 : ((n + 1 : ℕ) : ℝ) ≤ x + 1 := by
          rw [e]
          linarith
        exact ⟨n + 1, h, h2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact aux n hn

theorem large_nat (c g : ℝ) (hg : 0 < g) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → c ≤ (m : ℝ) * g := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / g)
  refine ⟨N, ?_⟩
  intro m hm
  have h1 : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have h2 : c / g ≤ (m : ℝ) := le_trans (le_of_lt hN) h1
  have h3 : c / g * g ≤ (m : ℝ) * g := mul_le_mul_of_nonneg_right h2 (le_of_lt hg)
  rw [quotient_mul_cancel c g hg.ne'] at h3
  exact h3

/-! ### Integer realization of a prescribed surplus -/

/-- For every surplus rs in [0, 1/100) and tolerance eps there are integers satisfying all
hypotheses of three_type_finite_instance with rs < r <= rs + w and 5 w <= eps, w = 1/(4 m). -/
theorem tuned_integers (rs eps : ℝ) (hrs0 : 0 ≤ rs) (hrs1 : rs < 1 / 100) (heps : 0 < eps) :
    ∃ (m A C : ℕ) (y r w : ℝ), 100 ≤ 4 * (m : ℝ) ∧ 0 < (A : ℝ) + (C : ℝ) ∧
      ((A : ℝ) + (C : ℝ)) * y = (A : ℝ) ∧ 4 * (m : ℝ) * (y - 5 / 6 - r) = 1 ∧
      rs < r ∧ r ≤ 1 / 100 ∧ r ≤ rs + w ∧ y = 5 / 6 + r + w ∧ 0 < w ∧ 5 * w ≤ eps := by
  have hgap : 0 < 1 / 100 - rs := by linarith
  obtain ⟨N1, hN1⟩ := large_nat 1 (1 / 100 - rs) hgap
  obtain ⟨N2, hN2⟩ := large_nat 5 eps heps
  obtain ⟨N3, hN3⟩ := large_nat 25 1 zero_lt_one
  have hmex : ∃ m : ℕ, N1 ≤ m ∧ N2 ≤ m ∧ N3 ≤ m :=
    ⟨N1 + N2 + N3, by omega, by omega, by omega⟩
  obtain ⟨m, hm1, hm2, hm3⟩ := hmex
  have hm5 : 25 ≤ (m : ℝ) * 1 := hN3 m hm3
  have hm4 : 25 ≤ (m : ℝ) := by linarith
  have hg1 : 1 ≤ (m : ℝ) * (1 / 100 - rs) := hN1 m hm1
  have hg2 : 5 ≤ (m : ℝ) * eps := hN2 m hm2
  have hx0 : 0 ≤ 4 * (m : ℝ) * rs := mul_nonneg (by linarith) hrs0
  obtain ⟨k, hk1, hk2⟩ := nat_ceiling (4 * (m : ℝ) * rs) hx0
  have hmr : (m : ℝ) * rs ≤ (m : ℝ) * (1 / 100) :=
    mul_le_mul_of_nonneg_left (le_of_lt hrs1) (by linarith)
  have hkr : 6 * ((k : ℝ) + 1) ≤ 4 * (m : ℝ) := by linarith
  have c1 : ((6 * (k + 1) : ℕ) : ℝ) = 6 * ((k : ℝ) + 1) := by simp
  have c2 : ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by simp
  have hkc : ((6 * (k + 1) : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := by
    rw [c1, c2]
    exact hkr
  have hkn : 6 * (k + 1) ≤ 4 * m := Nat.cast_le.mp hkc
  have hCex : ∃ C : ℕ, 4 * m = 6 * (k + 1) + C := ⟨4 * m - 6 * (k + 1), by omega⟩
  obtain ⟨C, hC⟩ := hCex
  have c3 : ((6 * (k + 1) + C : ℕ) : ℝ) = 6 * ((k : ℝ) + 1) + (C : ℝ) := by simp
  have hCr : 4 * (m : ℝ) = 6 * ((k : ℝ) + 1) + (C : ℝ) := by rw [← c2, ← c3, hC]
  have hAex : ∃ A : ℕ, A = 20 * m + 6 * (k + 1) := ⟨20 * m + 6 * (k + 1), rfl⟩
  obtain ⟨A, hA⟩ := hAex
  have c4 : ((20 * m + 6 * (k + 1) : ℕ) : ℝ) = 20 * (m : ℝ) + 6 * ((k : ℝ) + 1) := by simp
  have hAr : (A : ℝ) = 20 * (m : ℝ) + 6 * ((k : ℝ) + 1) := by rw [hA, c4]
  have hnpos : 0 < 4 * (m : ℝ) := by linarith
  have hwex : ∃ w : ℝ, 0 < w ∧ w * (4 * (m : ℝ)) = 1 :=
    ⟨1 / (4 * (m : ℝ)), div_pos zero_lt_one hnpos,
      quotient_mul_cancel 1 (4 * (m : ℝ)) hnpos.ne'⟩
  obtain ⟨w, hw0, hw1⟩ := hwex
  have hw2 : 0 ≤ w := le_of_lt hw0
  have e0 : (m : ℝ) * rs * w = rs / 4 := quarter_scale (m : ℝ) w rs hw1
  have e1 : 4 * (m : ℝ) * rs * w = rs := by linarith
  have e2 : (m : ℝ) * (1 / 100 - rs) * w = (1 / 100 - rs) / 4 :=
    quarter_scale (m : ℝ) w (1 / 100 - rs) hw1
  have e3 : (m : ℝ) * eps * w = eps / 4 := quarter_scale (m : ℝ) w eps hw1
  have e4 : (4 * (m : ℝ) * rs + 1) * w = rs + w := by linarith
  have e5 : (m : ℝ) * (k : ℝ) * w = (k : ℝ) / 4 := quarter_scale (m : ℝ) w (k : ℝ) hw1
  have i1 : 4 * (m : ℝ) * rs * w < (k : ℝ) * w := mul_lt_mul_of_pos_right hk1 hw0
  have i2 : (k : ℝ) * w ≤ (4 * (m : ℝ) * rs + 1) * w := mul_le_mul_of_nonneg_right hk2 hw2
  have i3 : 1 * w ≤ (m : ℝ) * (1 / 100 - rs) * w := mul_le_mul_of_nonneg_right hg1 hw2
  have i4 : 5 * w ≤ (m : ℝ) * eps * w := mul_le_mul_of_nonneg_right hg2 hw2
  rw [e1] at i1
  rw [e4] at i2
  rw [e2] at i3
  rw [e3] at i4
  have hsum : (A : ℝ) + (C : ℝ) = 24 * (m : ℝ) := by linarith
  have hyeq : ((A : ℝ) + (C : ℝ)) * (5 / 6 + (k : ℝ) * w + w) = (A : ℝ) := by
    rw [hsum]
    linarith
  have hne : 4 * (m : ℝ) * (5 / 6 + (k : ℝ) * w + w - 5 / 6 - (k : ℝ) * w) = 1 := by
    linarith
  have j1 : 100 ≤ 4 * (m : ℝ) := by linarith
  have j2 : 0 < (A : ℝ) + (C : ℝ) := by linarith
  have j3 : (k : ℝ) * w ≤ 1 / 100 := by linarith
  have j4 : 5 * w ≤ eps := by linarith
  exact ⟨m, A, C, 5 / 6 + (k : ℝ) * w + w, (k : ℝ) * w, w, j1, j2, hyeq, hne, i1, j3, i2, rfl,
    hw0, j4⟩

/-! ### Transfer of the finite bound to its limiting value -/

/-- Here s and g are the purchase rate and the normalized slack of the finite instance, while ss
and e are their limiting values at surplus rs. -/
theorem rate_transfer_core (rs ss e w r s g : ℝ) (hrs0 : 0 ≤ rs)
    (hss : 4 * ss * (1 / 3 + rs) = 1) (hss2 : 1 ≤ 2 * ss) (he0 : 0 ≤ e) (hw : 0 < w)
    (hr : rs < r) (hrw : r ≤ rs + w) (hs0 : 0 ≤ s)
    (hs1 : s * (4 * (1 / 3 + r + w)) = 1) (hg0 : 0 ≤ g)
    (hg1 : g * (9 * r / 7) = e * (9 * rs / 7)) :
    ss - (2 * ss - 1) * e - 5 * w ≤ s - (2 * s - 1) * g := by
  have hr0 : 0 < r := lt_of_le_of_lt hrs0 hr
  have h1 : 0 ≤ s * (r + w - rs) := mul_nonneg hs0 (by linarith)
  have h2 : (ss - s) * (1 / 3 + rs) = s * (r + w - rs) := by linarith
  have h3 : s ≤ ss := cancel_pos_left (1 / 3 + rs) s ss (by linarith) (by linarith)
  have h5 : 0 ≤ s * (r + w) := mul_nonneg hs0 (by linarith)
  have h6 : s ≤ 3 / 4 := by linarith
  have h7 : s * (r + w - rs) ≤ s * (2 * w) := mul_le_mul_of_nonneg_left (by linarith) hs0
  have h8 : s * w ≤ 3 / 4 * w := mul_le_mul_of_nonneg_right h6 (le_of_lt hw)
  have h9 : 0 ≤ (ss - s) * rs := mul_nonneg (by linarith) hrs0
  have h10 : ss - s ≤ 5 * w := by linarith
  have h11 : e * rs ≤ e * r := mul_le_mul_of_nonneg_left (le_of_lt hr) he0
  have h12 : g ≤ e := cancel_pos_left (9 * r / 7) g e (by linarith) (by linarith)
  have h13 : (2 * s - 1) * g ≤ (2 * ss - 1) * g :=
    mul_le_mul_of_nonneg_right (by linarith) hg0
  have h14 : (2 * ss - 1) * g ≤ (2 * ss - 1) * e :=
    mul_le_mul_of_nonneg_left h12 (by linarith)
  linarith

theorem rate_transfer (eta rs ss e w r y : ℝ) (hrs0 : 0 ≤ rs)
    (hss : 4 * ss * (1 / 3 + rs) = 1) (hss2 : 1 ≤ 2 * ss) (he0 : 0 ≤ e)
    (he : e * (9 * rs / 7) = eta) (hw : 0 < w) (hr : rs < r) (hrw : r ≤ rs + w)
    (hy : y = 5 / 6 + r + w) :
    ss - (2 * ss - 1) * e - 5 * w ≤
      1 / (4 * (y - 1 / 2)) - (2 * (1 / (4 * (y - 1 / 2))) - 1) * (eta / (9 * r / 7)) := by
  have hr0 : 0 < r := lt_of_le_of_lt hrs0 hr
  have hu : 0 < 4 * (y - 1 / 2) := by linarith
  have hv : 0 < 9 * r / 7 := by linarith
  have h9 : 0 ≤ 9 * rs / 7 := by linarith
  have h0 : 0 ≤ e * (9 * rs / 7) := mul_nonneg he0 h9
  have heta : 0 ≤ eta := by linarith
  have e1 : 4 * (1 / 3 + r + w) = 4 * (y - 1 / 2) := by linarith
  have hs1 : 1 / (4 * (y - 1 / 2)) * (4 * (1 / 3 + r + w)) = 1 := by
    rw [e1]
    exact quotient_mul_cancel 1 (4 * (y - 1 / 2)) hu.ne'
  have hg1 : eta / (9 * r / 7) * (9 * r / 7) = e * (9 * rs / 7) :=
    (quotient_mul_cancel eta (9 * r / 7) hv.ne').trans he.symm
  exact rate_transfer_core rs ss e w r (1 / (4 * (y - 1 / 2))) (eta / (9 * r / 7)) hrs0 hss hss2
    he0 hw hr hrw (div_nonneg zero_le_one (le_of_lt hu)) hs1
    (div_nonneg heta (le_of_lt hv)) hg1

/-- Finite instances whose refitting bound is within eps of its limiting value at surplus rs. -/
theorem refit_instance_near (eta rs ss e eps : ℝ) (hrs0 : 0 ≤ rs) (hrs1 : rs < 1 / 100)
    (hss : 4 * ss * (1 / 3 + rs) = 1) (he0 : 0 ≤ e) (he : e * (9 * rs / 7) = eta)
    (heps : 0 < eps) :
    ∃ (y : ℝ) (H B : Type) (_ : Fintype H) (_ : Fintype B) (acc : H → B → Bool),
      Nonempty H ∧ (∀ h, ∃ a, acc h a = true) ∧
      IsUnassistedValue acc (1 / 2) ∧ IsFullValue acc y ∧ 3 / 4 ≤ y ∧
      JointAttains acc (3 / 4) (1 / 2) ∧
      (∀ q : ℝ, q ≤ 1 → JointAttains acc (3 / 4) q → 1 / 2 ≤ q) ∧
      (∀ q : ℝ, AdmissibleRefit acc y eta (3 / 4) q →
        ss - (2 * ss - 1) * e - eps ≤ q) := by
  have hss2 : 1 ≤ 2 * ss :=
    cancel_pos_left (1 / 3 + rs) 1 (2 * ss) (by linarith) (by linarith)
  obtain ⟨m, A, C, y, r, w, hm, hAC, hy, hne, hr, hr1, hrw, hyw, hw, hwe⟩ :=
    tuned_integers rs eps hrs0 hrs1 heps
  have hr0 : 0 < r := lt_of_le_of_lt hrs0 hr
  have hy34 : 3 / 4 ≤ y := by linarith
  obtain ⟨H, B, iH, iB, acc, h1, h2, h3, h4, h5, h6, h7⟩ :=
    three_type_finite_instance m A C y r hm hAC hy hne hr0 hr1
  refine ⟨y, H, B, iH, iB, acc, h1, h2, h3, h4, hy34, h5, h6, ?_⟩
  intro q hq
  have h10 : ss - (2 * ss - 1) * e - 5 * w ≤ q :=
    le_trans (rate_transfer eta rs ss e w r y hrs0 hss hss2 he0 he hw hr hrw hyw) (h7 eta q hq)
  linarith

/-! ### The optimal surplus -/

/-- Stationarity: d (2 L) = S and S^2 = (7 eta/2) L give 8 L d^2 = 7 eta. -/
theorem tuned_square (eta L S d : ℝ) (hL : 0 < L) (hS2 : S * S = 7 * eta / 2 * L)
    (hd : d * (2 * L) = S) : 8 * (L * (d * d)) = 7 * eta := by
  have h1 : d * (2 * L) * (d * (2 * L)) = S * S := by rw [hd]
  exact cancel_eq_left L (8 * (L * (d * d))) (7 * eta) hL (by linarith)

/-- With 3 s rs = d and 3 d e = 7 s eta, the normalized slack satisfies e (9 rs/7) = eta. -/
theorem tuned_slack (eta s d rs e : ℝ) (hd0 : 0 < d) (hrs : rs * (3 * s) = d)
    (he : e * (3 * d) = 7 * (s * eta)) : e * (9 * rs / 7) = eta := by
  have h1 : e * (3 * d) * rs = 7 * (s * eta) * rs := by rw [he]
  have h2 : rs * (3 * s) * eta = d * eta := by rw [hrs]
  exact cancel_eq_left (3 * d) (e * (9 * rs / 7)) eta (by linarith) (by linarith)

/-- Value of the limiting lower bound at the stationary deficit d. -/
theorem tuned_value (eta S d e : ℝ) (hd0 : 0 < d) (hd : d * (2 * (1 + 14 * eta / 3)) = S)
    (hdd : 8 * ((1 + 14 * eta / 3) * (d * d)) = 7 * eta)
    (he : e * (3 * d) = 7 * ((3 / 4 - d) * eta)) :
    3 / 4 - d - (2 * (3 / 4 - d) - 1) * e = 3 / 4 + 14 * eta / 3 - S := by
  have h1 : e * (3 * d) * (1 / 2 - 2 * d) = 7 * ((3 / 4 - d) * eta) * (1 / 2 - 2 * d) := by
    rw [he]
  have h2 : d * (2 * (1 + 14 * eta / 3)) * d = S * d := by rw [hd]
  exact cancel_eq_left (3 * d) (3 / 4 - d - (2 * (3 / 4 - d) - 1) * e)
    (3 / 4 + 14 * eta / 3 - S) (by linarith) (by linarith)

/-- Optimal parameters for positive slack: with L = 1 + 14 eta/3 take d = S/(2 L), ss = 3/4 - d,
rs = d/(3 ss) and e = 7 ss eta/(3 d). -/
theorem tuned_parameters (eta S : ℝ) (heta : 0 < eta) (hsmall : eta ≤ 1 / 10000) (hS0 : 0 < S)
    (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) :
    ∃ rs ss e : ℝ, 0 ≤ rs ∧ rs < 1 / 100 ∧ 4 * ss * (1 / 3 + rs) = 1 ∧ 0 ≤ e ∧
      e * (9 * rs / 7) = eta ∧ ss - (2 * ss - 1) * e = 3 / 4 + 14 * eta / 3 - S := by
  have hL : 0 < 1 + 14 * eta / 3 := by linarith
  have hL2 : 0 < 2 * (1 + 14 * eta / 3) := by linarith
  have hdex : ∃ d : ℝ, 0 < d ∧ d * (2 * (1 + 14 * eta / 3)) = S :=
    ⟨S / (2 * (1 + 14 * eta / 3)), div_pos hS0 hL2,
      quotient_mul_cancel S (2 * (1 + 14 * eta / 3)) hL2.ne'⟩
  obtain ⟨d, hd0, hd⟩ := hdex
  have hdd : 8 * ((1 + 14 * eta / 3) * (d * d)) = 7 * eta :=
    tuned_square eta (1 + 14 * eta / 3) S d hL hS2 hd
  have hp : 0 ≤ eta * (d * d) := mul_nonneg (le_of_lt heta) (mul_self_nonneg d)
  have hdsq : 8 * (d * d) ≤ 7 * eta := by linarith
  have hd1 : d < 1 / 50 := by
    by_cases h : d < 1 / 50
    · exact h
    · exfalso
      have h2 : 1 / 50 ≤ d := not_lt.mp h
      have h3 : 0 ≤ (d - 1 / 50) * (d + 1 / 50) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
  have hs0 : 0 < 3 * (3 / 4 - d) := by linarith
  have h3d : 0 < 3 * d := by linarith
  have hse0 : 0 < (3 / 4 - d) * eta := mul_pos (by linarith) heta
  have hse : 0 < 7 * ((3 / 4 - d) * eta) := by linarith
  have hrsex : ∃ rs : ℝ, 0 < rs ∧ rs * (3 * (3 / 4 - d)) = d :=
    ⟨d / (3 * (3 / 4 - d)), div_pos hd0 hs0,
      quotient_mul_cancel d (3 * (3 / 4 - d)) hs0.ne'⟩
  obtain ⟨rs, hrs0, hrs⟩ := hrsex
  have heex : ∃ e : ℝ, 0 < e ∧ e * (3 * d) = 7 * ((3 / 4 - d) * eta) :=
    ⟨7 * ((3 / 4 - d) * eta) / (3 * d), div_pos hse h3d,
      quotient_mul_cancel (7 * ((3 / 4 - d) * eta)) (3 * d) h3d.ne'⟩
  obtain ⟨e, he0, he⟩ := heex
  have g1 : rs < 1 / 100 := by
    by_cases h : rs < 1 / 100
    · exact h
    · exfalso
      have h2 : 1 / 100 ≤ rs := not_lt.mp h
      have h3 : 1 / 100 * (3 * (3 / 4 - d)) ≤ rs * (3 * (3 / 4 - d)) :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt hs0)
      rw [hrs] at h3
      linarith
  have g2 : 4 * (3 / 4 - d) * (1 / 3 + rs) = 1 := by linarith
  have g3 : e * (9 * rs / 7) = eta := tuned_slack eta (3 / 4 - d) d rs e hd0 hrs he
  have g4 : 3 / 4 - d - (2 * (3 / 4 - d) - 1) * e = 3 / 4 + 14 * eta / 3 - S :=
    tuned_value eta S d e hd0 hd hdd he
  exact ⟨rs, 3 / 4 - d, e, le_of_lt hrs0, g1, g2, le_of_lt he0, g3, g4⟩

/-- Optimal parameters for every slack in the interval, with rs = 0 at zero slack. -/
theorem tuned_parameters_all (eta S : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000)
    (hS0 : 0 ≤ S) (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) :
    ∃ rs ss e : ℝ, 0 ≤ rs ∧ rs < 1 / 100 ∧ 4 * ss * (1 / 3 + rs) = 1 ∧ 0 ≤ e ∧
      e * (9 * rs / 7) = eta ∧ ss - (2 * ss - 1) * e = 3 / 4 + 14 * eta / 3 - S := by
  by_cases h : eta = 0
  · have h1 : S * S = 0 := by
      rw [hS2, h]
      simp
    have hS : S = 0 := mul_self_eq_zero.mp h1
    exact ⟨0, 3 / 4, 0, le_refl 0, by linarith, by linarith, le_refl 0, by rw [h, zero_mul],
      by linarith⟩
  · have hpos : 0 < eta := lt_of_le_of_ne heta (Ne.symm h)
    have h2 : 0 < 7 * eta / 2 * (1 + 14 * eta / 3) := mul_pos (by linarith) (by linarith)
    have hSpos : 0 < S := by
      by_cases h3 : 0 < S
      · exact h3
      · exfalso
        have h4 : S = 0 := le_antisymm (not_lt.mp h3) hS0
        have h5 : S * S = 0 := by rw [h4, mul_zero]
        linarith
    exact tuned_parameters eta S hpos hsmall hSpos hS2

/-- For every slack in the interval and every eps > 0 there is a finite binary problem at target
3/4 with optimal joint rate 1/2 on which every eligible refitted policy buys with probability at
least 3/4 + 14 eta/3 - S - eps. -/
theorem half_rate_instance_near_formula (eta S eps : ℝ) (heta : 0 ≤ eta)
    (hsmall : eta ≤ 1 / 10000) (hS0 : 0 ≤ S)
    (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) (heps : 0 < eps) :
    ∃ (y : ℝ) (H B : Type) (_ : Fintype H) (_ : Fintype B) (acc : H → B → Bool),
      Nonempty H ∧ (∀ h, ∃ a, acc h a = true) ∧
      IsUnassistedValue acc (1 / 2) ∧ IsFullValue acc y ∧ 3 / 4 ≤ y ∧
      JointAttains acc (3 / 4) (1 / 2) ∧
      (∀ q : ℝ, q ≤ 1 → JointAttains acc (3 / 4) q → 1 / 2 ≤ q) ∧
      (∀ q : ℝ, AdmissibleRefit acc y eta (3 / 4) q →
        3 / 4 + 14 * eta / 3 - S - eps ≤ q) := by
  obtain ⟨rs, ss, e, hrs0, hrs1, hss, he0, he, hT⟩ :=
    tuned_parameters_all eta S heta hsmall hS0 hS2
  obtain ⟨y, H, B, iH, iB, acc, h1, h2, h3, h4, hy, h5, h6, h7⟩ :=
    refit_instance_near eta rs ss e eps hrs0 hrs1 hss he0 he heps
  refine ⟨y, H, B, iH, iB, acc, h1, h2, h3, h4, hy, h5, h6, ?_⟩
  intro q hq
  have h8 : ss - (2 * ss - 1) * e - eps ≤ q := h7 q hq
  linarith

/-! ### Completeness of the reals -/

theorem exists_lub (s : Set ℝ) (hne : s.Nonempty) (hb : BddAbove s) : ∃ x, IsLUB s x := by
  exact ⟨sSup s, isLUB_csSup hne hb⟩

theorem exists_glb (s : Set ℝ) (hne : s.Nonempty) (hb : BddBelow s) : ∃ x, IsGLB s x := by
  exact ⟨sInf s, isGLB_csInf hne hb⟩

theorem lub_value (s : Set ℝ) (T : ℝ) (h : IsLUB s T) (hne : s.Nonempty) : sSup s = T := by
  exact h.csSup_eq hne

theorem lub_of_approx (s : Set ℝ) (T : ℝ) (hup : ∀ v, v ∈ s → v ≤ T)
    (happ : ∀ eps : ℝ, 0 < eps → ∃ v, v ∈ s ∧ T - eps ≤ v) : IsLUB s T := by
  have hT : T ∈ upperBounds s := by
    intro v hv
    exact hup v hv
  refine ⟨hT, ?_⟩
  intro b hb
  by_cases h : T ≤ b
  · exact h
  · exfalso
    have h1 : b < T := not_le.mp h
    obtain ⟨v, hv, hv1⟩ := happ ((T - b) / 2) (by linarith)
    have h2 : v ≤ b := hb hv
    linarith

/-- Nonnegative square roots, proved directly from completeness. -/
theorem exists_nonneg_root (c : ℝ) (hc : 0 ≤ c) : ∃ S : ℝ, 0 ≤ S ∧ S * S = c := by
  have h00 : (0 : ℝ) * 0 ≤ c := by linarith
  have hmem0 : (0 : ℝ) ∈ setOf (fun x : ℝ => 0 ≤ x ∧ x * x ≤ c) := ⟨le_refl 0, h00⟩
  have hbdd : BddAbove (setOf (fun x : ℝ => 0 ≤ x ∧ x * x ≤ c)) := by
    refine ⟨c + 1, ?_⟩
    intro x hx
    have hx2 : x * x ≤ c := hx.2
    have h1 : 0 ≤ c * c := mul_nonneg hc hc
    exact root_mono x (c + 1) (by linarith) (by linarith)
  obtain ⟨S, hS⟩ := exists_lub (setOf (fun x : ℝ => 0 ≤ x ∧ x * x ≤ c)) ⟨0, hmem0⟩ hbdd
  have hS0 : 0 ≤ S := hS.1 hmem0
  have hA : S * S ≤ c := by
    by_cases h : S * S ≤ c
    · exact h
    · exfalso
      have h1 : c < S * S := not_le.mp h
      have hSpos : 0 < S := by
        by_cases h2 : 0 < S
        · exact h2
        · exfalso
          have h3 : S = 0 := le_antisymm (not_lt.mp h2) hS0
          have h4 : S * S = 0 := by rw [h3, mul_zero]
          linarith
      have h2S : 0 < 2 * S := by linarith
      have hnum : 0 < S * S - c := by linarith
      have hdex : ∃ d : ℝ, 0 < d ∧ d * (2 * S) = S * S - c :=
        ⟨(S * S - c) / (2 * S), div_pos hnum h2S,
          quotient_mul_cancel (S * S - c) (2 * S) h2S.ne'⟩
      obtain ⟨d, hd0, hd⟩ := hdex
      have hdS : d ≤ S := cancel_pos_left S d S hSpos (by linarith)
      have hdd : 0 ≤ d * d := mul_self_nonneg d
      have hub : S - d ∈ upperBounds (setOf (fun x : ℝ => 0 ≤ x ∧ x * x ≤ c)) := by
        intro x hx
        have hx2 : x * x ≤ c := hx.2
        exact root_mono x (S - d) (by linarith) (by linarith)
      have h5 : S ≤ S - d := hS.2 hub
      linarith
  have hB : c ≤ S * S := by
    by_cases h : c ≤ S * S
    · exact h
    · exfalso
      have h1 : S * S < c := not_le.mp h
      have hnum : 0 < c - S * S := by linarith
      have hD : 0 < 2 * S + 1 + (c - S * S) := by linarith
      have hdex : ∃ d : ℝ, 0 < d ∧ d * (2 * S + 1 + (c - S * S)) = c - S * S :=
        ⟨(c - S * S) / (2 * S + 1 + (c - S * S)), div_pos hnum hD,
          quotient_mul_cancel (c - S * S) (2 * S + 1 + (c - S * S)) hD.ne'⟩
      obtain ⟨d, hd0, hd⟩ := hdex
      have hd1 : d ≤ 1 :=
        cancel_pos_left (2 * S + 1 + (c - S * S)) d 1 hD (by linarith)
      have hdd : d * d ≤ 1 * d := mul_le_mul_of_nonneg_right hd1 (le_of_lt hd0)
      have hdg : 0 ≤ d * (c - S * S) := mul_nonneg (le_of_lt hd0) (le_of_lt hnum)
      have m1 : 0 ≤ S + d := by linarith
      have m2 : (S + d) * (S + d) ≤ c := by linarith
      have hmem : S + d ∈ setOf (fun x : ℝ => 0 ≤ x ∧ x * x ≤ c) := ⟨m1, m2⟩
      have h5 : S + d ≤ S := hS.1 hmem
      linarith
  exact ⟨S, hS0, le_antisymm hA hB⟩

/-! ### The worst refitted purchase rate -/

/-- A binary problem with nonempty acceptable sets, unassisted value x, full-purchase value y,
target x < t <= y and optimal joint purchase probability exactly 1/2. -/
def IsHalfRateInstance {H A : Type} [Fintype A] (acc : H → A → Bool) (x y t : ℝ) : Prop :=
  (∀ h, ∃ a, acc h a = true) ∧ IsUnassistedValue acc x ∧ IsFullValue acc y ∧ x < t ∧ t ≤ y ∧
    JointAttains acc t (1 / 2) ∧ ∀ q : ℝ, q ≤ 1 → JointAttains acc t q → 1 / 2 ≤ q

/-- v is the infimum of the eligible refitted purchase rates on some finite instance with target t
and optimal joint rate 1/2. -/
def IsRefitPrice (eta t v : ℝ) : Prop :=
  ∃ (H B : Type) (_ : Fintype H) (_ : Fintype B) (acc : H → B → Bool) (x y : ℝ),
    Nonempty H ∧ IsHalfRateInstance acc x y t ∧
      IsGLB (setOf (fun q : ℝ => AdmissibleRefit acc y eta t q)) v

/-- W(eta), the supremum of the refitted purchase rate over all finite instances and targets. -/
noncomputable def worstRefitPrice (eta : ℝ) : ℝ :=
  sSup (setOf (fun v : ℝ => ∃ t : ℝ, IsRefitPrice eta t v))

theorem refit_price_le (eta S t v : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000)
    (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) (hv : IsRefitPrice eta t v) :
    v ≤ 3 / 4 + 14 * eta / 3 - S := by
  obtain ⟨H, B, iH, iB, acc, x, y, _, hinst, hglb⟩ := hv
  obtain ⟨_, hx, hy, hxt, hty, hj, _⟩ := hinst
  obtain ⟨q, hq, hq1⟩ :=
    refit_rate_upper_bound acc x y t eta S hx hy hxt hty hj heta hsmall hS2
  have hq2 : q ∈ setOf (fun p : ℝ => AdmissibleRefit acc y eta t p) := hq
  have h1 : v ≤ q := hglb.1 hq2
  exact le_trans h1 hq1

theorem refit_price_lower_instance (eta S eps : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000)
    (hS0 : 0 ≤ S) (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) (heps : 0 < eps) :
    ∃ v : ℝ, IsRefitPrice eta (3 / 4) v ∧ 3 / 4 + 14 * eta / 3 - S - eps ≤ v := by
  obtain ⟨y, H, B, iH, iB, acc, h1, h2, h3, h4, hy, h5, h6, h7⟩ :=
    half_rate_instance_near_formula eta S eps heta hsmall hS0 hS2 heps
  have hxt : (1 : ℝ) / 2 < 3 / 4 := by linarith
  obtain ⟨q, hq, hq1⟩ :=
    refit_rate_upper_bound acc (1 / 2) y (3 / 4) eta S h3 h4 hxt hy h5 heta hsmall hS2
  have hne : Set.Nonempty (setOf (fun p : ℝ => AdmissibleRefit acc y eta (3 / 4) p)) :=
    ⟨q, hq⟩
  have hlow : 3 / 4 + 14 * eta / 3 - S - eps ∈
      lowerBounds (setOf (fun p : ℝ => AdmissibleRefit acc y eta (3 / 4) p)) := by
    intro p hp
    exact h7 p hp
  obtain ⟨v, hv⟩ :=
    exists_glb (setOf (fun p : ℝ => AdmissibleRefit acc y eta (3 / 4) p)) hne ⟨_, hlow⟩
  have hinst : IsHalfRateInstance acc (1 / 2) y (3 / 4) := ⟨h2, h3, h4, hxt, hy, h5, h6⟩
  have hprice : IsRefitPrice eta (3 / 4) v := ⟨H, B, iH, iB, acc, 1 / 2, y, h1, hinst, hv⟩
  have hle : 3 / 4 + 14 * eta / 3 - S - eps ≤ v := hv.2 hlow
  exact ⟨v, hprice, hle⟩

/-- The supremum formula already holds with the target fixed at 3/4. -/
theorem fixed_target_price_isLUB (eta S : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000)
    (hS0 : 0 ≤ S) (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) :
    IsLUB (setOf (fun v : ℝ => IsRefitPrice eta (3 / 4) v)) (3 / 4 + 14 * eta / 3 - S) := by
  apply lub_of_approx
  · intro v hv
    exact refit_price_le eta S (3 / 4) v heta hsmall hS2 hv
  · intro eps heps
    obtain ⟨v, hv, hv1⟩ := refit_price_lower_instance eta S eps heta hsmall hS0 hS2 heps
    exact ⟨v, hv, hv1⟩

/-- The supremum formula over all finite instances and all admissible targets. -/
theorem worst_price_isLUB (eta S : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000)
    (hS0 : 0 ≤ S) (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) :
    IsLUB (setOf (fun v : ℝ => ∃ t : ℝ, IsRefitPrice eta t v)) (3 / 4 + 14 * eta / 3 - S) := by
  apply lub_of_approx
  · intro v hv
    obtain ⟨t, ht⟩ := hv
    exact refit_price_le eta S t v heta hsmall hS2 ht
  · intro eps heps
    obtain ⟨v, hv, hv1⟩ := refit_price_lower_instance eta S eps heta hsmall hS0 hS2 heps
    exact ⟨v, ⟨3 / 4, hv⟩, hv1⟩

theorem worst_price_formula (eta S : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000)
    (hS0 : 0 ≤ S) (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) :
    worstRefitPrice eta = 3 / 4 + 14 * eta / 3 - S := by
  obtain ⟨v, hv, _⟩ :=
    refit_price_lower_instance eta S 1 heta hsmall hS0 hS2 zero_lt_one
  have hne : Set.Nonempty (setOf (fun v : ℝ => ∃ t : ℝ, IsRefitPrice eta t v)) :=
    ⟨v, ⟨3 / 4, hv⟩⟩
  have h := worst_price_isLUB eta S heta hsmall hS0 hS2
  unfold worstRefitPrice
  exact lub_value _ _ h hne

/-- Exact local formula. For 0 <= eta <= 1/10000, W(eta) = 3/4 + 14 eta/3 - S where S is the
nonnegative square root of (7 eta/2)(1 + 14 eta/3), and the same supremum is obtained at the
fixed target 3/4. -/
theorem robust_refit_price (eta : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000) :
    ∃ S : ℝ, 0 ≤ S ∧ S * S = 7 * eta / 2 * (1 + 14 * eta / 3) ∧
      worstRefitPrice eta = 3 / 4 + 14 * eta / 3 - S ∧
      IsLUB (setOf (fun v : ℝ => IsRefitPrice eta (3 / 4) v)) (worstRefitPrice eta) := by
  have hc : 0 ≤ 7 * eta / 2 * (1 + 14 * eta / 3) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨S, hS0, hS2⟩ := exists_nonneg_root (7 * eta / 2 * (1 + 14 * eta / 3)) hc
  have h1 : worstRefitPrice eta = 3 / 4 + 14 * eta / 3 - S :=
    worst_price_formula eta S heta hsmall hS0 hS2
  have h2 := fixed_target_price_isLUB eta S heta hsmall hS0 hS2
  refine ⟨S, hS0, hS2, h1, ?_⟩
  rw [h1]
  exact h2

/-- Leading constant: with R the nonnegative square root of 7 eta/2, W(eta) lies between 3/4 - R
and 3/4 - R + 14 eta/3, so W(eta) = 3/4 - R + O(eta) with an explicit constant. -/
theorem robust_refit_price_expansion (eta : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000) :
    ∃ R : ℝ, 0 ≤ R ∧ R * R = 7 * eta / 2 ∧ 3 / 4 - R ≤ worstRefitPrice eta ∧
      worstRefitPrice eta ≤ 3 / 4 - R + 14 * eta / 3 := by
  obtain ⟨S, hS0, hS2, hW, _⟩ := robust_refit_price eta heta hsmall
  have hc : 0 ≤ 7 * eta / 2 := by linarith
  obtain ⟨R, hR0, hR2⟩ := exists_nonneg_root (7 * eta / 2) hc
  have hee : 0 ≤ eta * eta := mul_nonneg heta heta
  have hRe : 0 ≤ R * eta := mul_nonneg hR0 heta
  have hS3 : S * S = 7 * eta / 2 + 49 / 3 * (eta * eta) := by
    linarith
  have h1 : R ≤ S := root_mono R S hS0 (by linarith)
  have h2 : S ≤ R + 14 * eta / 3 :=
    root_mono S (R + 14 * eta / 3) (by linarith) (by linarith)
  refine ⟨R, hR0, hR2, ?_, ?_⟩
  · rw [hW]
    linarith
  · rw [hW]
    linarith

/-- Square-root law: with q the nonnegative square root of eta, 3/4 - 2 q <= W(eta) <= 3/4 - q. -/
theorem robust_refit_price_theta (eta q : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000)
    (hq0 : 0 ≤ q) (hq : q * q = eta) :
    3 / 4 - 2 * q ≤ worstRefitPrice eta ∧ worstRefitPrice eta ≤ 3 / 4 - q := by
  obtain ⟨R, hR0, hR2, h1, h2⟩ := robust_refit_price_expansion eta heta hsmall
  have hq1 : q ≤ 1 / 100 := root_mono q (1 / 100) (by linarith) (by linarith)
  have a1 : q * eta ≤ 1 / 100 * eta := mul_le_mul_of_nonneg_right hq1 heta
  have a2 : eta * eta ≤ 1 / 10000 * eta := mul_le_mul_of_nonneg_right hsmall heta
  have h3 : R ≤ 2 * q := root_mono R (2 * q) (by linarith) (by linarith)
  have h4 : q + 14 * eta / 3 ≤ R := root_mono (q + 14 * eta / 3) R hR0 (by linarith)
  exact ⟨by linarith, by linarith⟩

/-! ## Attainment of the refitted minimum on distinct binary partitions
A labelled policy is compressed to nonnegative masses on pairs (partition, decoder). Partitions are
listed once each by fixing the answer at a reference state, and a complementary label is absorbed by
relabelling the decoder. The feasible masses form a closed subset of a finite-dimensional unit box,
so the purchase rate attains its minimum. Null fibers receive an arbitrary default lottery. -/

/-! ### Elementary tools -/

theorem ite_unit_nonneg {c : Prop} {inst : Decidable c} :
    (0 : ℝ) ≤ (if c then (1 : ℝ) else 0) := by
  by_cases h : c
  · simp [h]
  · simp [h]

theorem not_twice (b : Bool) : (!(!b)) = b := by
  cases b with
  | true => rfl
  | false => rfl

theorem bool_ne_self (b : Bool) : ¬ (b = (!b)) := by
  cases b with
  | true => decide
  | false => decide

theorem sum_one_nonempty {J : Type} [Fintype J] (w : J → ℝ) (h : ∑ j, w j = 1) :
    Nonempty J := by
  by_cases hn : Nonempty J
  · exact hn
  · exfalso
    have h0 : ∑ j, w j = 0 :=
      Finset.sum_eq_zero (fun j _ => absurd (Nonempty.intro j) hn)
    linarith

theorem coordinate_le_total {J : Type} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (j : J) :
    w j ≤ ∑ i, w i := by
  exact Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ j)

/-- Normalization of nonnegative weights. On zero total weight any default lottery works. -/
theorem normalize_weights {J : Type} [Fintype J] (hJ : Nonempty J) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) :
    ∃ m : J → ℝ, IsLottery m ∧
      ∀ v : J → ℝ, (∑ j, w j) * ∑ j, m j * v j = ∑ j, w j * v j := by
  have hT : 0 ≤ ∑ j, w j := Finset.sum_nonneg (fun j _ => hw j)
  by_cases h : 0 < ∑ j, w j
  · have hrex : ∃ r : ℝ, 0 ≤ r ∧ r * (∑ j, w j) = 1 :=
      ⟨1 / (∑ j, w j), div_nonneg zero_le_one hT, quotient_mul_cancel 1 (∑ j, w j) h.ne'⟩
    obtain ⟨r, hr0, hr⟩ := hrex
    have h1 : ∑ j, w j * r = 1 := by
      rw [← Finset.sum_mul, mul_comm]
      exact hr
    have h4 : ∀ v : J → ℝ, (∑ j, w j) * ∑ j, w j * r * v j = ∑ j, w j * v j := by
      intro v
      have h2 : ∀ j, w j * r * v j = r * (w j * v j) := by
        intro j
        rw [mul_comm (w j) r, mul_assoc]
      have h3 : ∑ j, w j * r * v j = r * ∑ j, w j * v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => h2 j)
      rw [h3, ← mul_assoc, mul_comm (∑ j, w j) r, hr, one_mul]
    exact ⟨fun j => w j * r, ⟨fun j => mul_nonneg (hw j) hr0, h1⟩, h4⟩
  · have h0 : ∑ j, w j = 0 := le_antisymm (not_lt.mp h) hT
    obtain ⟨j0⟩ := hJ
    obtain ⟨m, hm, _⟩ := exists_point_lottery j0
    have hz : ∀ j, w j = 0 := by
      intro j
      have h1 : w j ≤ ∑ i, w i := coordinate_le_total w hw j
      exact le_antisymm (by linarith) (hw j)
    refine ⟨m, hm, ?_⟩
    intro v
    have h2 : ∑ j, w j * v j = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hz j, zero_mul])
    rw [h0, h2, zero_mul]

/-- Image of nonnegative weights, with decidable equality of labels supplied explicitly. -/
theorem merge_weights_dec {I J : Type} [Fintype I] [Fintype J] (dec : DecidableEq J)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (g : I → J) :
    ∃ m : J → ℝ, (∀ j, 0 ≤ m j) ∧
      ∀ v : J → ℝ, ∑ j, m j * v j = ∑ i, w i * v (g i) := by
  refine ⟨fun j => ∑ i, w i * (if g i = j then (1 : ℝ) else 0), ?_, ?_⟩
  · intro j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) ite_unit_nonneg)
  · intro v
    exact push_average w g v

theorem merge_weights {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (g : I → J) :
    ∃ m : J → ℝ, (∀ j, 0 ≤ m j) ∧
      ∀ v : J → ℝ, ∑ j, m j * v j = ∑ i, w i * v (g i) :=
  merge_weights_dec (fun a b => Classical.propDecidable (a = b)) w hw g

theorem fiber_sum {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] (e0 : E)
    (m : Prod E D → ℝ) :
    ∑ j : Prod E D, m j * (if e0 = j.1 then (1 : ℝ) else 0) = ∑ F : D, m (e0, F) := by
  have h1 : ∑ j : Prod E D, m j * (if e0 = j.1 then (1 : ℝ) else 0) =
      ∑ e : E, ∑ F : D, m (e, F) * (if e0 = e then (1 : ℝ) else 0) :=
    sum_over_prod (fun j : Prod E D => m j * (if e0 = j.1 then (1 : ℝ) else 0))
  have h2 : ∀ e : E, ∑ F : D, m (e, F) * (if e0 = e then (1 : ℝ) else 0) =
      (if e0 = e then (1 : ℝ) else 0) * ∑ F : D, m (e, F) := by
    intro e
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun F _ => mul_comm _ _)
  have h3 : ∑ e : E, ∑ F : D, m (e, F) * (if e0 = e then (1 : ℝ) else 0) =
      ∑ e : E, (if e0 = e then (1 : ℝ) else 0) * ∑ F : D, m (e, F) :=
    Finset.sum_congr rfl (fun e _ => h2 e)
  rw [h1, h3]
  exact point_mass_average e0 (fun e : E => ∑ F : D, m (e, F))

/-- Unnormalized unpaid masses of total r. -/
theorem unpaid_masses {A : Type} [Fintype A] (mu : A → ℝ) (hmu : IsLottery mu) (r : ℝ)
    (hr : 0 ≤ r) :
    (∀ a, 0 ≤ mu a * r) ∧ (∑ a, mu a * r = r) ∧
      ∀ v : A → ℝ, ∑ a, mu a * r * v a = r * ∑ a, mu a * v a := by
  refine ⟨fun a => mul_nonneg (hmu.1 a) hr, lottery_average_const mu hmu.2 r, ?_⟩
  intro v
  have h : ∀ a, mu a * r * v a = r * (mu a * v a) := by
    intro a
    rw [mul_comm (mu a) r, mul_assoc]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => h a)

/-! ### A catalogue listing every binary partition once -/

/-- Every deterministic binary question is one of the listed questions up to a relabelling of its two
answers. -/
def IsCatalogue {H E : Type} (ask : E → H → Bool) : Prop :=
  ∀ f : H → Bool, ∃ u : Prod E (Bool → Bool), ∀ h, u.2 (ask u.1 h) = f h

theorem partition_catalogue_dec {H : Type} [Fintype H] (dec : DecidableEq H) (h0 : H) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (ask : E → H → Bool),
      IsCatalogue ask ∧
      ∀ a b : E, ((∀ h, ask a h = ask b h) ∨ (∀ h, ask a h = (!(ask b h)))) → a = b := by
  refine ⟨Subtype (fun f : H → Bool => f h0 = true), inferInstance,
    fun a b => Classical.propDecidable (a = b), fun e => e.val, ?_, ?_⟩
  · intro f
    by_cases hf : f h0 = true
    · exact ⟨(⟨f, hf⟩, fun b => b), fun h => rfl⟩
    · have hf2 : f h0 = false := eq_false_of_ne_true hf
      have hg : (fun h : H => (!(f h))) h0 = true := by simp [hf2]
      exact ⟨(⟨fun h : H => (!(f h)), hg⟩, fun b => (!b)), fun h => not_twice (f h)⟩
  · intro a b hab
    have ha : a.val h0 = true := a.property
    have hb : b.val h0 = true := b.property
    cases hab with
    | inl h => exact Subtype.ext (funext h)
    | inr h =>
      exfalso
      have h1 : a.val h0 = (!(b.val h0)) := h h0
      have h2 : b.val h0 = (!(b.val h0)) := (hb.trans ha.symm).trans h1
      exact bool_ne_self (b.val h0) h2

/-- A finite list of binary questions containing each binary partition of the states exactly once.
Two listed questions that agree, or that are complementary, are the same entry. -/
theorem partition_catalogue_exists {H : Type} [Fintype H] (h0 : H) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (ask : E → H → Bool),
      IsCatalogue ask ∧
      ∀ a b : E, ((∀ h, ask a h = ask b h) ∨ (∀ h, ask a h = (!(ask b h)))) → a = b :=
  partition_catalogue_dec (fun a b => Classical.propDecidable (a = b)) h0

/-! ### Compression of labelled policies to masses -/

/-- Merging all labels that ask the same partition. Total mass, the mass of each partition and the
statewise success are preserved. -/
theorem merge_policy {H A E Q : Type} [Fintype A] [Fintype E] [DecidableEq E] [Fintype Q]
    (acc : H → A → Bool) (ask : E → H → Bool) (askQ : Q → H → Bool)
    (c : Q → Prod E (Bool → Bool)) (hc : ∀ i h, (c i).2 (ask (c i).1 h) = askQ i h)
    (m : Q → ℝ) (hm : ∀ i, 0 ≤ m i) (nu : Q → (Bool → A) → ℝ) (hnu : ∀ i, IsLottery (nu i)) :
    ∃ al : Prod E (Bool → A) → ℝ, (∀ j, 0 ≤ al j) ∧ (∑ j, al j = ∑ i, m i) ∧
      (∀ e : E, ∑ F : Bool → A, al (e, F) =
        ∑ i, m i * (if e = (c i).1 then (1 : ℝ) else 0)) ∧
      (∀ h : H, ∑ j : Prod E (Bool → A), al j * hit acc h (j.2 (ask j.1 h)) =
        ∑ i, m i * ∑ F : Bool → A, nu i F * hit acc h (F (askQ i h))) := by
  obtain ⟨al, hal, hv⟩ := merge_weights (fun x : Prod Q (Bool → A) => m x.1 * nu x.1 x.2)
    (fun x => mul_nonneg (hm x.1) ((hnu x.1).1 x.2))
    (fun x : Prod Q (Bool → A) => ((c x.1).1, fun b : Bool => x.2 ((c x.1).2 b)))
  have hlab : ∀ v : E → ℝ,
      ∑ j : Prod E (Bool → A), al j * v j.1 = ∑ i, m i * v (c i).1 := by
    intro v
    have h1 : ∑ j : Prod E (Bool → A), al j * v j.1 =
        ∑ x : Prod Q (Bool → A), m x.1 * nu x.1 x.2 * v (c x.1).1 :=
      hv (fun j : Prod E (Bool → A) => v j.1)
    have h2 : ∑ x : Prod Q (Bool → A), m x.1 * nu x.1 x.2 * v (c x.1).1 =
        ∑ i : Q, ∑ F : Bool → A, m i * nu i F * v (c i).1 :=
      sum_over_prod (fun x : Prod Q (Bool → A) => m x.1 * nu x.1 x.2 * v (c x.1).1)
    have h3 : ∀ i : Q, ∑ F : Bool → A, m i * nu i F * v (c i).1 = m i * v (c i).1 := by
      intro i
      have h4 : ∑ F : Bool → A, m i * nu i F * v (c i).1 =
          m i * v (c i).1 * ∑ F : Bool → A, nu i F := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun F _ => mul_right_comm (m i) (nu i F) (v (c i).1))
      rw [h4, (hnu i).2, mul_one]
    rw [h1, h2]
    exact Finset.sum_congr rfl (fun i _ => h3 i)
  have hone : ∑ j, al j = ∑ i, m i := by
    have h1 : ∑ j : Prod E (Bool → A), al j * (1 : ℝ) = ∑ i, m i * (1 : ℝ) :=
      hlab (fun _ => 1)
    simp only [mul_one] at h1
    exact h1
  have hfib : ∀ e : E, ∑ F : Bool → A, al (e, F) =
      ∑ i, m i * (if e = (c i).1 then (1 : ℝ) else 0) := by
    intro e
    have h1 : ∑ j : Prod E (Bool → A), al j * (if e = j.1 then (1 : ℝ) else 0) =
        ∑ i, m i * (if e = (c i).1 then (1 : ℝ) else 0) :=
      hlab (fun x : E => if e = x then (1 : ℝ) else 0)
    exact (fiber_sum e al).symm.trans h1
  have hsucc : ∀ h : H, ∑ j : Prod E (Bool → A), al j * hit acc h (j.2 (ask j.1 h)) =
      ∑ i, m i * ∑ F : Bool → A, nu i F * hit acc h (F (askQ i h)) := by
    intro h
    have h1 : ∑ j : Prod E (Bool → A), al j * hit acc h (j.2 (ask j.1 h)) =
        ∑ x : Prod Q (Bool → A),
          m x.1 * nu x.1 x.2 * hit acc h (x.2 ((c x.1).2 (ask (c x.1).1 h))) :=
      hv (fun j : Prod E (Bool → A) => hit acc h (j.2 (ask j.1 h)))
    have h0 : ∀ x : Prod Q (Bool → A),
        m x.1 * nu x.1 x.2 * hit acc h (x.2 ((c x.1).2 (ask (c x.1).1 h))) =
          m x.1 * nu x.1 x.2 * hit acc h (x.2 (askQ x.1 h)) := by
      intro x
      rw [hc x.1 h]
    have h2 : ∑ x : Prod Q (Bool → A),
          m x.1 * nu x.1 x.2 * hit acc h (x.2 ((c x.1).2 (ask (c x.1).1 h))) =
        ∑ x : Prod Q (Bool → A), m x.1 * nu x.1 x.2 * hit acc h (x.2 (askQ x.1 h)) :=
      Finset.sum_congr rfl (fun x _ => h0 x)
    have h3 : ∑ x : Prod Q (Bool → A), m x.1 * nu x.1 x.2 * hit acc h (x.2 (askQ x.1 h)) =
        ∑ i : Q, ∑ F : Bool → A, m i * nu i F * hit acc h (F (askQ i h)) :=
      sum_over_prod
        (fun x : Prod Q (Bool → A) => m x.1 * nu x.1 x.2 * hit acc h (x.2 (askQ x.1 h)))
    have h4 : ∀ i : Q, ∑ F : Bool → A, m i * nu i F * hit acc h (F (askQ i h)) =
        m i * ∑ F : Bool → A, nu i F * hit acc h (F (askQ i h)) := by
      intro i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun F _ => mul_assoc _ _ _)
    rw [h1, h2, h3]
    exact Finset.sum_congr rfl (fun i _ => h4 i)
  exact ⟨al, hal, hone, hfib, hsucc⟩

/-- Linear description of refitted policies. al are witness masses, be purchased decoder masses and
ga unpaid action masses. The sixth condition is the available question mass, partition by
partition. -/
def MassFeasible {H A E : Type} [Fintype A] [Fintype E] (acc : H → A → Bool)
    (ask : E → H → Bool) (w t : ℝ) (al be : Prod E (Bool → A) → ℝ) (ga : A → ℝ) : Prop :=
  (∀ j, 0 ≤ al j) ∧ (∀ j, 0 ≤ be j) ∧ (∀ a, 0 ≤ ga a) ∧ (∑ j, al j = 1) ∧
    ((∑ j, be j) + ∑ a, ga a = 1) ∧
    (∀ e : E, ∑ G : Bool → A, be (e, G) ≤ ∑ F : Bool → A, al (e, F)) ∧
    (∀ h : H, w ≤ ∑ j : Prod E (Bool → A), al j * hit acc h (j.2 (ask j.1 h))) ∧
    (∀ h : H, t ≤ (∑ j : Prod E (Bool → A), be j * hit acc h (j.2 (ask j.1 h))) +
      ∑ a, ga a * hit acc h a)

theorem refit_to_masses {H A E : Type} [Fintype A] [Fintype E] [DecidableEq E]
    (acc : H → A → Bool) (ask : E → H → Bool) (hcat : IsCatalogue ask) (y eta t q : ℝ)
    (hadm : AdmissibleRefit acc y eta t q) :
    ∃ (al be : Prod E (Bool → A) → ℝ) (ga : A → ℝ),
      MassFeasible acc ask (y - eta) t al be ga ∧ ∑ j, be j = q := by
  obtain ⟨Q, iQ, askQ, lam, p, phi, gam, mu, hlam, hp, hphi, hgam, hmu, hW, hT, hq⟩ := hadm
  have hcex : ∃ c : Q → Prod E (Bool → Bool), ∀ i h, (c i).2 (ask (c i).1 h) = askQ i h :=
    ⟨fun i => Classical.choose (hcat (askQ i)),
      fun i => Classical.choose_spec (hcat (askQ i))⟩
  obtain ⟨c, hc⟩ := hcex
  obtain ⟨al, hal0, halT, halF, halS⟩ :=
    merge_policy acc ask askQ c hc lam hlam.1 phi hphi
  obtain ⟨be, hbe0, hbeT, hbeF, hbeS⟩ :=
    merge_policy acc ask askQ c hc p (fun i => (hp i).1) gam hgam
  have hpl : ∑ i, p i ≤ ∑ i, lam i := Finset.sum_le_sum (fun i _ => (hp i).2)
  have hple : ∑ i, p i ≤ 1 := le_trans hpl (le_of_eq hlam.2)
  obtain ⟨g3, gaT, gaS⟩ := unpaid_masses mu hmu (1 - ∑ i, p i) (sub_nonneg.mpr hple)
  have g5 : (∑ j, be j) + ∑ a, mu a * (1 - ∑ i, p i) = 1 := by
    rw [hbeT, gaT]
    linarith
  have g6 : ∀ e : E, ∑ G : Bool → A, be (e, G) ≤ ∑ F : Bool → A, al (e, F) := by
    intro e
    rw [hbeF e, halF e]
    exact Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_right (hp i).2 ite_unit_nonneg)
  have g7 : ∀ h : H, y - eta ≤
      ∑ j : Prod E (Bool → A), al j * hit acc h (j.2 (ask j.1 h)) := by
    intro h
    have h1 : y - eta ≤
        ∑ i, lam i * ∑ F : Bool → A, phi i F * hit acc h (F (askQ i h)) := hW h
    rw [halS h]
    exact h1
  have g8 : ∀ h : H, t ≤
      (∑ j : Prod E (Bool → A), be j * hit acc h (j.2 (ask j.1 h))) +
        ∑ a, mu a * (1 - ∑ i, p i) * hit acc h a := by
    intro h
    have h1 : t ≤ (∑ i, p i * ∑ G : Bool → A, gam i G * hit acc h (G (askQ i h))) +
        (1 - ∑ i, p i) * ∑ a, mu a * hit acc h a := hT h
    have h2 : ∑ a, mu a * (1 - ∑ i, p i) * hit acc h a =
        (1 - ∑ i, p i) * ∑ a, mu a * hit acc h a := gaS (fun a => hit acc h a)
    rw [hbeS h, h2]
    exact h1
  exact ⟨al, be, fun a => mu a * (1 - ∑ i, p i),
    ⟨hal0, hbe0, g3, halT.trans hlam.2, g5, g6, g7, g8⟩, hbeT.trans hq⟩

/-! ### Recovery of a policy from masses -/

/-- Refitted policies whose question labels are the entries of a fixed list. -/
def CatalogueRefit {H A E : Type} [Fintype A] [Fintype E] (acc : H → A → Bool)
    (ask : E → H → Bool) (y eta t q : ℝ) : Prop :=
  ∃ (lam p : E → ℝ) (phi gam : E → (Bool → A) → ℝ) (mu : A → ℝ),
    IsLottery lam ∧ (∀ f, 0 ≤ p f ∧ p f ≤ lam f) ∧ (∀ f, IsLottery (phi f)) ∧
      (∀ f, IsLottery (gam f)) ∧ IsLottery mu ∧
      (∀ h, y - eta ≤ policyWitnessSuccess acc ask lam phi h) ∧
      (∀ h, t ≤ policyRefitSuccess acc ask p gam mu h) ∧ ∑ f, p f = q

theorem fiber_lotteries {E D : Type} [Fintype D] (hD : Nonempty D) (al : Prod E D → ℝ)
    (hal : ∀ j, 0 ≤ al j) :
    ∃ phi : E → D → ℝ, ∀ e, IsLottery (phi e) ∧
      ∀ v : D → ℝ, (∑ F : D, al (e, F)) * ∑ F : D, phi e F * v F =
        ∑ F : D, al (e, F) * v F := by
  have hall : ∀ e : E, ∃ m : D → ℝ, IsLottery m ∧
      ∀ v : D → ℝ, (∑ F : D, al (e, F)) * ∑ F : D, m F * v F =
        ∑ F : D, al (e, F) * v F :=
    fun e => normalize_weights hD (fun F => al (e, F)) (fun F => hal (e, F))
  exact ⟨fun e => Classical.choose (hall e), fun e => Classical.choose_spec (hall e)⟩

theorem fiber_success {H A E : Type} [Fintype A] [Fintype E] (acc : H → A → Bool)
    (ask : E → H → Bool) (al : Prod E (Bool → A) → ℝ) (phi : E → (Bool → A) → ℝ)
    (hphi : ∀ e : E, ∀ v : (Bool → A) → ℝ,
      (∑ F : Bool → A, al (e, F)) * ∑ F : Bool → A, phi e F * v F =
        ∑ F : Bool → A, al (e, F) * v F) (h : H) :
    ∑ e : E, (∑ F : Bool → A, al (e, F)) *
        ∑ F : Bool → A, phi e F * hit acc h (F (ask e h)) =
      ∑ j : Prod E (Bool → A), al j * hit acc h (j.2 (ask j.1 h)) := by
  have h1 : ∀ e : E, (∑ F : Bool → A, al (e, F)) *
      ∑ F : Bool → A, phi e F * hit acc h (F (ask e h)) =
        ∑ F : Bool → A, al (e, F) * hit acc h (F (ask e h)) :=
    fun e => hphi e (fun F => hit acc h (F (ask e h)))
  have h2 : ∑ j : Prod E (Bool → A), al j * hit acc h (j.2 (ask j.1 h)) =
      ∑ e : E, ∑ F : Bool → A, al (e, F) * hit acc h (F (ask e h)) :=
    sum_over_prod (fun j : Prod E (Bool → A) => al j * hit acc h (j.2 (ask j.1 h)))
  rw [h2]
  exact Finset.sum_congr rfl (fun e _ => h1 e)

/-- Feasible masses disintegrate into a policy with the same purchase rate. -/
theorem masses_to_catalogue {H A E : Type} [Fintype A] [Fintype E] (acc : H → A → Bool)
    (ask : E → H → Bool) (y eta t : ℝ) (al be : Prod E (Bool → A) → ℝ) (ga : A → ℝ)
    (hf : MassFeasible acc ask (y - eta) t al be ga) :
    CatalogueRefit acc ask y eta t (∑ j, be j) := by
  obtain ⟨hal, hbe, hga, halT, hT, hcap, hW, hR⟩ := hf
  obtain ⟨z0⟩ := sum_one_nonempty al halT
  have hD : Nonempty (Bool → A) := ⟨z0.2⟩
  have hA : Nonempty A := ⟨z0.2 true⟩
  obtain ⟨phi, hphi⟩ := fiber_lotteries hD al hal
  obtain ⟨gam, hgam⟩ := fiber_lotteries hD be hbe
  obtain ⟨mu, hmu, hmuv⟩ := normalize_weights hA ga hga
  have hpT : ∑ e : E, ∑ G : Bool → A, be (e, G) = ∑ j, be j := (sum_over_prod be).symm
  have hrest : 1 - ∑ e : E, ∑ G : Bool → A, be (e, G) = ∑ a, ga a := by
    rw [hpT]
    linarith
  have h1 : ∑ e : E, ∑ F : Bool → A, al (e, F) = 1 := (sum_over_prod al).symm.trans halT
  have h2 : ∀ e : E, 0 ≤ ∑ F : Bool → A, al (e, F) :=
    fun e => Finset.sum_nonneg (fun F _ => hal (e, F))
  have h3 : ∀ e : E, 0 ≤ ∑ G : Bool → A, be (e, G) :=
    fun e => Finset.sum_nonneg (fun G _ => hbe (e, G))
  have h4 : ∀ h : H, y - eta ≤ ∑ e : E, (∑ F : Bool → A, al (e, F)) *
      ∑ F : Bool → A, phi e F * hit acc h (F (ask e h)) := by
    intro h
    rw [fiber_success acc ask al phi (fun e => (hphi e).2) h]
    exact hW h
  have h5 : ∀ h : H, t ≤ (∑ e : E, (∑ G : Bool → A, be (e, G)) *
      ∑ G : Bool → A, gam e G * hit acc h (G (ask e h))) +
        (1 - ∑ e : E, ∑ G : Bool → A, be (e, G)) * ∑ a, mu a * hit acc h a := by
    intro h
    have h6 : (∑ a, ga a) * ∑ a, mu a * hit acc h a = ∑ a, ga a * hit acc h a :=
      hmuv (fun a => hit acc h a)
    rw [fiber_success acc ask be gam (fun e => (hgam e).2) h, hrest, h6]
    exact hR h
  exact ⟨fun e => ∑ F : Bool → A, al (e, F), fun e => ∑ G : Bool → A, be (e, G), phi, gam, mu,
    ⟨h2, h1⟩, fun e => ⟨h3 e, hcap e⟩, fun e => (hphi e).1, fun e => (hgam e).1, hmu, h4, h5,
    hpT⟩

/-- Labelled policies and policies on the listed partitions have the same purchase rates. -/
theorem refit_iff_catalogue {H A E : Type} [Fintype A] [iE : Fintype E] [DecidableEq E]
    (acc : H → A → Bool) (ask : E → H → Bool) (hcat : IsCatalogue ask) (y eta t q : ℝ) :
    AdmissibleRefit acc y eta t q ↔ CatalogueRefit acc ask y eta t q := by
  constructor
  · intro hadm
    obtain ⟨al, be, ga, hf, hq⟩ := refit_to_masses acc ask hcat y eta t q hadm
    have h1 := masses_to_catalogue acc ask y eta t al be ga hf
    rw [hq] at h1
    exact h1
  · intro hc
    obtain ⟨lam, p, phi, gam, mu, h⟩ := hc
    exact ⟨E, iE, ask, lam, p, phi, gam, mu, h⟩

/-- Representation over distinct binary partitions. Coincident questions, complementary answer labels
and zero masses change nothing, for every value of y, eta, t and q. -/
theorem refit_partition_representation {H A : Type} [Fintype H] [Fintype A] (h0 : H)
    (acc : H → A → Bool) :
    ∃ (E : Type) (_ : Fintype E) (ask : E → H → Bool), IsCatalogue ask ∧
      (∀ a b : E, ((∀ h, ask a h = ask b h) ∨ (∀ h, ask a h = (!(ask b h)))) → a = b) ∧
      ∀ y eta t q : ℝ, AdmissibleRefit acc y eta t q ↔ CatalogueRefit acc ask y eta t q := by
  obtain ⟨E, iE, dE, ask, hcat, hdist⟩ := partition_catalogue_exists h0
  exact ⟨E, iE, ask, hcat, hdist, fun y eta t q => refit_iff_catalogue acc ask hcat y eta t q⟩

/-! ### Closedness and compactness -/

theorem continuous_sum_dec {X I : Type} [TopologicalSpace X] (dec : DecidableEq I)
    (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) (s : Finset I) :
    Continuous (fun x : X => Finset.sum s (fun i => f i x)) := by
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact continuous_const
  · intro a u ha ih
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

theorem continuous_fintype_sum {X I : Type} [TopologicalSpace X] [Fintype I]
    (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x : X => ∑ i, f i x) :=
  continuous_sum_dec (fun a b => Classical.propDecidable (a = b)) f hf Finset.univ

theorem closed_conj {X : Type} [TopologicalSpace X] {P Q : X → Prop}
    (hP : IsClosed (setOf P)) (hQ : IsClosed (setOf Q)) :
    IsClosed (setOf (fun x => P x ∧ Q x)) := by
  have h := hP.inter hQ
  exact h

theorem closed_all {X K : Type} [TopologicalSpace X] {P : K → X → Prop}
    (h : ∀ k, IsClosed (setOf (P k))) : IsClosed (setOf (fun x => ∀ k, P k x)) := by
  have e : setOf (fun x => ∀ k, P k x) = Set.iInter (fun k => setOf (P k)) := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hx2 : ∀ k, P k x := hx
      exact Set.mem_iInter.mpr (fun k => hx2 k)
    · intro hx
      have hx2 : ∀ k, P k x := fun k => Set.mem_iInter.mp hx k
      exact hx2
  rw [e]
  exact isClosed_iInter h

/-- A continuous function attains its minimum on a nonempty closed part of the unit box. -/
theorem box_minimum {J : Type} (C : (J → ℝ) → Prop) (hC : IsClosed (setOf C))
    (hb : ∀ z, C z → ∀ j, 0 ≤ z j ∧ z j ≤ 1) (c : (J → ℝ) → ℝ) (hc : Continuous c)
    (z0 : J → ℝ) (h0 : C z0) :
    ∃ z, C z ∧ ∀ w, C w → c z ≤ c w := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : J => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hK : IsCompact (setOf C) := by
    refine hbox.of_isClosed_subset hC ?_
    intro z hz j hj
    exact hb z hz j
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨z0, h0⟩ hc.continuousOn
  exact ⟨z, hz, fun w hw => isMinOn_iff.mp hmin w hw⟩

/-- The feasible masses form a closed set, for masses read off arbitrary coordinates of z. -/
theorem mass_closed {H A E J : Type} [Fintype A] [Fintype E] (acc : H → A → Bool)
    (ask : E → H → Bool) (w t : ℝ) (i1 i2 : Prod E (Bool → A) → J) (i3 : A → J) :
    IsClosed (setOf (fun z : J → ℝ => MassFeasible acc ask w t (fun j => z (i1 j))
      (fun j => z (i2 j)) (fun a => z (i3 a)))) := by
  have c0 : ∀ r : ℝ, Continuous (fun _ : J → ℝ => r) := fun r => continuous_const
  have c1 : ∀ j : Prod E (Bool → A), Continuous (fun z : J → ℝ => z (i1 j)) :=
    fun j => continuous_apply (i1 j)
  have c2 : ∀ j : Prod E (Bool → A), Continuous (fun z : J → ℝ => z (i2 j)) :=
    fun j => continuous_apply (i2 j)
  have c3 : ∀ a : A, Continuous (fun z : J → ℝ => z (i3 a)) :=
    fun a => continuous_apply (i3 a)
  have s1 : Continuous (fun z : J → ℝ => ∑ j : Prod E (Bool → A), z (i1 j)) :=
    continuous_fintype_sum (fun (j : Prod E (Bool → A)) (z : J → ℝ) => z (i1 j)) c1
  have s2a : Continuous (fun z : J → ℝ => ∑ j : Prod E (Bool → A), z (i2 j)) :=
    continuous_fintype_sum (fun (j : Prod E (Bool → A)) (z : J → ℝ) => z (i2 j)) c2
  have s2b : Continuous (fun z : J → ℝ => ∑ a : A, z (i3 a)) :=
    continuous_fintype_sum (fun (a : A) (z : J → ℝ) => z (i3 a)) c3
  have s2 : Continuous
      (fun z : J → ℝ => (∑ j : Prod E (Bool → A), z (i2 j)) + ∑ a : A, z (i3 a)) :=
    s2a.add s2b
  have s3 : ∀ e : E, Continuous (fun z : J → ℝ => ∑ G : Bool → A, z (i2 (e, G))) :=
    fun e => continuous_fintype_sum (fun (G : Bool → A) (z : J → ℝ) => z (i2 (e, G)))
      (fun G => c2 (e, G))
  have s4 : ∀ e : E, Continuous (fun z : J → ℝ => ∑ F : Bool → A, z (i1 (e, F))) :=
    fun e => continuous_fintype_sum (fun (F : Bool → A) (z : J → ℝ) => z (i1 (e, F)))
      (fun F => c1 (e, F))
  have s5 : ∀ h : H, Continuous (fun z : J → ℝ =>
      ∑ j : Prod E (Bool → A), z (i1 j) * hit acc h (j.2 (ask j.1 h))) :=
    fun h => continuous_fintype_sum
      (fun (j : Prod E (Bool → A)) (z : J → ℝ) => z (i1 j) * hit acc h (j.2 (ask j.1 h)))
      (fun j => (c1 j).mul (c0 (hit acc h (j.2 (ask j.1 h)))))
  have s6a : ∀ h : H, Continuous (fun z : J → ℝ =>
      ∑ j : Prod E (Bool → A), z (i2 j) * hit acc h (j.2 (ask j.1 h))) :=
    fun h => continuous_fintype_sum
      (fun (j : Prod E (Bool → A)) (z : J → ℝ) => z (i2 j) * hit acc h (j.2 (ask j.1 h)))
      (fun j => (c2 j).mul (c0 (hit acc h (j.2 (ask j.1 h)))))
  have s6b : ∀ h : H, Continuous (fun z : J → ℝ => ∑ a : A, z (i3 a) * hit acc h a) :=
    fun h => continuous_fintype_sum (fun (a : A) (z : J → ℝ) => z (i3 a) * hit acc h a)
      (fun a => (c3 a).mul (c0 (hit acc h a)))
  have s6 : ∀ h : H, Continuous (fun z : J → ℝ =>
      (∑ j : Prod E (Bool → A), z (i2 j) * hit acc h (j.2 (ask j.1 h))) +
        ∑ a : A, z (i3 a) * hit acc h a) := fun h => (s6a h).add (s6b h)
  have k1 : IsClosed (setOf (fun z : J → ℝ => ∀ j : Prod E (Bool → A), 0 ≤ z (i1 j))) :=
    closed_all (fun j => isClosed_le (c0 0) (c1 j))
  have k2 : IsClosed (setOf (fun z : J → ℝ => ∀ j : Prod E (Bool → A), 0 ≤ z (i2 j))) :=
    closed_all (fun j => isClosed_le (c0 0) (c2 j))
  have k3 : IsClosed (setOf (fun z : J → ℝ => ∀ a : A, 0 ≤ z (i3 a))) :=
    closed_all (fun a => isClosed_le (c0 0) (c3 a))
  have k4 : IsClosed (setOf (fun z : J → ℝ => ∑ j : Prod E (Bool → A), z (i1 j) = 1)) :=
    isClosed_eq s1 (c0 1)
  have k5 : IsClosed (setOf (fun z : J → ℝ =>
      (∑ j : Prod E (Bool → A), z (i2 j)) + ∑ a : A, z (i3 a) = 1)) :=
    isClosed_eq s2 (c0 1)
  have k6 : IsClosed (setOf (fun z : J → ℝ =>
      ∀ e : E, ∑ G : Bool → A, z (i2 (e, G)) ≤ ∑ F : Bool → A, z (i1 (e, F)))) :=
    closed_all (fun e => isClosed_le (s3 e) (s4 e))
  have k7 : IsClosed (setOf (fun z : J → ℝ => ∀ h : H, w ≤
      ∑ j : Prod E (Bool → A), z (i1 j) * hit acc h (j.2 (ask j.1 h)))) :=
    closed_all (fun h => isClosed_le (c0 w) (s5 h))
  have k8 : IsClosed (setOf (fun z : J → ℝ => ∀ h : H, t ≤
      (∑ j : Prod E (Bool → A), z (i2 j) * hit acc h (j.2 (ask j.1 h))) +
        ∑ a : A, z (i3 a) * hit acc h a)) :=
    closed_all (fun h => isClosed_le (c0 t) (s6 h))
  have k := closed_conj k1 (closed_conj k2 (closed_conj k3 (closed_conj k4
    (closed_conj k5 (closed_conj k6 (closed_conj k7 k8))))))
  exact k

theorem mass_bounds {H A E : Type} [Fintype A] [Fintype E] (acc : H → A → Bool)
    (ask : E → H → Bool) (w t : ℝ) (al be : Prod E (Bool → A) → ℝ) (ga : A → ℝ)
    (hf : MassFeasible acc ask w t al be ga) :
    (∀ j, 0 ≤ al j ∧ al j ≤ 1) ∧ (∀ j, 0 ≤ be j ∧ be j ≤ 1) ∧
      (∀ a, 0 ≤ ga a ∧ ga a ≤ 1) := by
  obtain ⟨h1, h2, h3, h4, h5, _, _, _⟩ := hf
  have t2 : 0 ≤ ∑ j, be j := Finset.sum_nonneg (fun j _ => h2 j)
  have t3 : 0 ≤ ∑ a, ga a := Finset.sum_nonneg (fun a _ => h3 a)
  have u1 : ∀ j, al j ≤ 1 := by
    intro j
    have h := coordinate_le_total al h1 j
    linarith
  have u2 : ∀ j, be j ≤ 1 := by
    intro j
    have h := coordinate_le_total be h2 j
    linarith
  have u3 : ∀ a, ga a ≤ 1 := by
    intro a
    have h := coordinate_le_total ga h3 a
    linarith
  exact ⟨fun j => ⟨h1 j, u1 j⟩, fun j => ⟨h2 j, u2 j⟩, fun a => ⟨h3 a, u3 a⟩⟩

/-- The purchased mass attains its minimum over the feasible masses. -/
theorem mass_minimum {H A E : Type} [Fintype A] [Fintype E] (acc : H → A → Bool)
    (ask : E → H → Bool) (w t : ℝ) (al0 be0 : Prod E (Bool → A) → ℝ) (ga0 : A → ℝ)
    (h0 : MassFeasible acc ask w t al0 be0 ga0) :
    ∃ (al be : Prod E (Bool → A) → ℝ) (ga : A → ℝ), MassFeasible acc ask w t al be ga ∧
      ∀ (al1 be1 : Prod E (Bool → A) → ℝ) (ga1 : A → ℝ),
        MassFeasible acc ask w t al1 be1 ga1 → ∑ j, be j ≤ ∑ j, be1 j := by
  have hcl : IsClosed (setOf
      (fun z : Sum (Prod E (Bool → A)) (Sum (Prod E (Bool → A)) A) → ℝ =>
        MassFeasible acc ask w t (fun j => z (Sum.inl j)) (fun j => z (Sum.inr (Sum.inl j)))
          (fun a => z (Sum.inr (Sum.inr a))))) :=
    mass_closed acc ask w t
      (fun j => Sum.inl j :
        Prod E (Bool → A) → Sum (Prod E (Bool → A)) (Sum (Prod E (Bool → A)) A))
      (fun j => Sum.inr (Sum.inl j))
      (fun a => Sum.inr (Sum.inr a))
  have hb : ∀ z : Sum (Prod E (Bool → A)) (Sum (Prod E (Bool → A)) A) → ℝ,
      MassFeasible acc ask w t (fun j => z (Sum.inl j)) (fun j => z (Sum.inr (Sum.inl j)))
        (fun a => z (Sum.inr (Sum.inr a))) → ∀ j, 0 ≤ z j ∧ z j ≤ 1 := by
    intro z hz j
    obtain ⟨b1, b2, b3⟩ := mass_bounds acc ask w t _ _ _ hz
    cases j with
    | inl j => exact b1 j
    | inr j =>
      cases j with
      | inl j => exact b2 j
      | inr a => exact b3 a
  have hc : Continuous
      (fun z : Sum (Prod E (Bool → A)) (Sum (Prod E (Bool → A)) A) → ℝ =>
        ∑ j : Prod E (Bool → A), z (Sum.inr (Sum.inl j))) :=
    continuous_fintype_sum
      (fun (j : Prod E (Bool → A))
        (z : Sum (Prod E (Bool → A)) (Sum (Prod E (Bool → A)) A) → ℝ) =>
          z (Sum.inr (Sum.inl j)))
      (fun j => continuous_apply (Sum.inr (Sum.inl j)))
  have hpack : ∀ (al1 be1 : Prod E (Bool → A) → ℝ) (ga1 : A → ℝ),
      MassFeasible acc ask w t al1 be1 ga1 →
        MassFeasible acc ask w t (fun j => Sum.elim al1 (Sum.elim be1 ga1) (Sum.inl j))
          (fun j => Sum.elim al1 (Sum.elim be1 ga1) (Sum.inr (Sum.inl j)))
          (fun a => Sum.elim al1 (Sum.elim be1 ga1) (Sum.inr (Sum.inr a))) :=
    fun al1 be1 ga1 h => h
  obtain ⟨z, hz, hmin⟩ := box_minimum _ hcl hb _ hc (Sum.elim al0 (Sum.elim be0 ga0))
    (hpack al0 be0 ga0 h0)
  refine ⟨fun j => z (Sum.inl j), fun j => z (Sum.inr (Sum.inl j)),
    fun a => z (Sum.inr (Sum.inr a)), hz, ?_⟩
  intro al1 be1 ga1 h
  exact hmin (Sum.elim al1 (Sum.elim be1 ga1)) (hpack al1 be1 ga1 h)

/-! ### The refitted minimum is attained -/

theorem refit_rate_minimum {H A : Type} [Fintype H] [Fintype A] (hH : Nonempty H)
    (acc : H → A → Bool) (y eta t : ℝ) (hne : ∃ q : ℝ, AdmissibleRefit acc y eta t q) :
    ∃ q : ℝ, AdmissibleRefit acc y eta t q ∧
      ∀ r : ℝ, AdmissibleRefit acc y eta t r → q ≤ r := by
  obtain ⟨h0⟩ := hH
  obtain ⟨E, iE, dE, ask, hcat, _⟩ := partition_catalogue_exists h0
  obtain ⟨q0, hq0⟩ := hne
  obtain ⟨al0, be0, ga0, hf0, _⟩ := refit_to_masses acc ask hcat y eta t q0 hq0
  obtain ⟨al, be, ga, hf, hmin⟩ := mass_minimum acc ask (y - eta) t al0 be0 ga0 hf0
  have h1 : AdmissibleRefit acc y eta t (∑ j, be j) :=
    (refit_iff_catalogue acc ask hcat y eta t (∑ j, be j)).mpr
      (masses_to_catalogue acc ask y eta t al be ga hf)
  refine ⟨∑ j, be j, h1, ?_⟩
  intro r hr
  obtain ⟨al1, be1, ga1, hf1, hr1⟩ := refit_to_masses acc ask hcat y eta t r hr
  have h2 := hmin al1 be1 ga1 hf1
  rw [hr1] at h2
  exact h2

/-- The infimum of the eligible refitted rates is itself an eligible refitted rate. -/
theorem refit_infimum_attained {H A : Type} [Fintype H] [Fintype A] (hH : Nonempty H)
    (acc : H → A → Bool) (y eta t v : ℝ)
    (hv : IsGLB (setOf (fun q : ℝ => AdmissibleRefit acc y eta t q)) v) :
    IsLeast (setOf (fun q : ℝ => AdmissibleRefit acc y eta t q)) v := by
  have hne : ∃ q : ℝ, AdmissibleRefit acc y eta t q := by
    by_cases h : ∃ q : ℝ, AdmissibleRefit acc y eta t q
    · exact h
    · exfalso
      have h1 : v + 1 ∈ lowerBounds (setOf (fun q : ℝ => AdmissibleRefit acc y eta t q)) := by
        intro q hq
        have hx : ∃ q : ℝ, AdmissibleRefit acc y eta t q := ⟨q, hq⟩
        exact absurd hx h
      have h2 : v + 1 ≤ v := hv.2 h1
      linarith
  obtain ⟨q, hq, hmin⟩ := refit_rate_minimum hH acc y eta t hne
  have hq2 : q ∈ setOf (fun p : ℝ => AdmissibleRefit acc y eta t p) := hq
  have h1 : v ≤ q := hv.1 hq2
  have h2 : q ∈ lowerBounds (setOf (fun p : ℝ => AdmissibleRefit acc y eta t p)) := by
    intro r hr
    exact hmin r hr
  have h3 : q ≤ v := hv.2 h2
  have h4 : v = q := le_antisymm h1 h3
  rw [h4]
  exact ⟨hq2, h2⟩

/-- Every half-rate problem has a least eligible refitted purchase rate. -/
theorem half_rate_minimum_exists {H A : Type} [Fintype H] [Fintype A] (hH : Nonempty H)
    (acc : H → A → Bool) (x y t eta : ℝ) (hinst : IsHalfRateInstance acc x y t)
    (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000) :
    ∃ v : ℝ, IsLeast (setOf (fun q : ℝ => AdmissibleRefit acc y eta t q)) v := by
  obtain ⟨_, hx, hy, hxt, hty, hj, _⟩ := hinst
  have hc : 0 ≤ 7 * eta / 2 * (1 + 14 * eta / 3) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨S, _, hS2⟩ := exists_nonneg_root (7 * eta / 2 * (1 + 14 * eta / 3)) hc
  obtain ⟨q, hq, _⟩ :=
    refit_rate_upper_bound acc x y t eta S hx hy hxt hty hj heta hsmall hS2
  obtain ⟨v, hv, hmin⟩ := refit_rate_minimum hH acc y eta t ⟨q, hq⟩
  have h2 : v ∈ lowerBounds (setOf (fun p : ℝ => AdmissibleRefit acc y eta t p)) := by
    intro r hr
    exact hmin r hr
  exact ⟨v, ⟨hv, h2⟩⟩

/-- v is the minimum eligible refitted purchase rate on some finite problem with target t and
optimal joint rate 1/2. -/
def IsMinimumRefitPrice (eta t v : ℝ) : Prop :=
  ∃ (H B : Type) (_ : Fintype H) (_ : Fintype B) (acc : H → B → Bool) (x y : ℝ),
    Nonempty H ∧ IsHalfRateInstance acc x y t ∧
      IsLeast (setOf (fun q : ℝ => AdmissibleRefit acc y eta t q)) v

theorem refit_price_iff_minimum (eta t v : ℝ) :
    IsRefitPrice eta t v ↔ IsMinimumRefitPrice eta t v := by
  constructor
  · intro hv
    obtain ⟨H, B, iH, iB, acc, x, y, hH, hinst, hglb⟩ := hv
    exact ⟨H, B, iH, iB, acc, x, y, hH, hinst,
      refit_infimum_attained hH acc y eta t v hglb⟩
  · intro hv
    obtain ⟨H, B, iH, iB, acc, x, y, hH, hinst, hleast⟩ := hv
    exact ⟨H, B, iH, iB, acc, x, y, hH, hinst, hleast.isGLB⟩

/-- The supremum over finite problems and targets of the minimum refitted purchase rate. -/
noncomputable def worstMinimumPrice (eta : ℝ) : ℝ :=
  sSup (setOf (fun v : ℝ => ∃ t : ℝ, IsMinimumRefitPrice eta t v))

theorem worst_minimum_eq (eta : ℝ) : worstMinimumPrice eta = worstRefitPrice eta := by
  have e : setOf (fun v : ℝ => ∃ t : ℝ, IsMinimumRefitPrice eta t v) =
      setOf (fun v : ℝ => ∃ t : ℝ, IsRefitPrice eta t v) := by
    apply Set.ext
    intro v
    constructor
    · intro hv
      obtain ⟨t, ht⟩ := hv
      exact ⟨t, (refit_price_iff_minimum eta t v).mpr ht⟩
    · intro hv
      obtain ⟨t, ht⟩ := hv
      exact ⟨t, (refit_price_iff_minimum eta t v).mp ht⟩
  unfold worstMinimumPrice worstRefitPrice
  rw [e]

/-- Exact local formula for the supremum of attained minima, with the same supremum at the fixed
target 3/4. S is the nonnegative square root of (7 eta/2)(1 + 14 eta/3). -/
theorem robust_refit_price_attained (eta : ℝ) (heta : 0 ≤ eta) (hsmall : eta ≤ 1 / 10000) :
    ∃ S : ℝ, 0 ≤ S ∧ S * S = 7 * eta / 2 * (1 + 14 * eta / 3) ∧
      worstMinimumPrice eta = 3 / 4 + 14 * eta / 3 - S ∧
      IsLUB (setOf (fun v : ℝ => IsMinimumRefitPrice eta (3 / 4) v))
        (worstMinimumPrice eta) := by
  obtain ⟨S, hS0, hS2, hW, hL⟩ := robust_refit_price eta heta hsmall
  have e1 : worstMinimumPrice eta = worstRefitPrice eta := worst_minimum_eq eta
  have e2 : setOf (fun v : ℝ => IsMinimumRefitPrice eta (3 / 4) v) =
      setOf (fun v : ℝ => IsRefitPrice eta (3 / 4) v) := by
    apply Set.ext
    intro v
    exact (refit_price_iff_minimum eta (3 / 4) v).symm
  refine ⟨S, hS0, hS2, ?_, ?_⟩
  · rw [e1]
    exact hW
  · rw [e1, e2]
    exact hL

/-- Square-root law for the supremum of attained minima. -/
theorem robust_refit_price_attained_theta (eta q : ℝ) (heta : 0 ≤ eta)
    (hsmall : eta ≤ 1 / 10000) (hq0 : 0 ≤ q) (hq : q * q = eta) :
    3 / 4 - 2 * q ≤ worstMinimumPrice eta ∧ worstMinimumPrice eta ≤ 3 / 4 - q := by
  rw [worst_minimum_eq eta]
  exact robust_refit_price_theta eta q heta hsmall hq0 hq

/-! ### Existence of the standalone and joint optima
The premises of IsHalfRateInstance on x, y and the optimal joint rate refer to optima that always
exist on finite problems. -/

theorem lottery_value_exists {J H : Type} [Fintype J] (hJ : Nonempty J) (hH : Nonempty H)
    (s : H → J → ℝ) (hs0 : ∀ h j, 0 ≤ s h j) (hs1 : ∀ h j, s h j ≤ 1) :
    ∃ x : ℝ, (∃ mu : J → ℝ, IsLottery mu ∧ ∀ h, x ≤ ∑ j, mu j * s h j) ∧
      ∀ (mu : J → ℝ) (v : ℝ), IsLottery mu → (∀ h, v ≤ ∑ j, mu j * s h j) → v ≤ x := by
  obtain ⟨h0⟩ := hH
  obtain ⟨j0⟩ := hJ
  obtain ⟨m0, hm0, _⟩ := exists_point_lottery j0
  have c1 : ∀ j : J, Continuous (fun z : Sum J Unit → ℝ => z (Sum.inl j)) :=
    fun j => continuous_apply (Sum.inl j)
  have c2 : Continuous (fun z : Sum J Unit → ℝ => z (Sum.inr ())) :=
    continuous_apply (Sum.inr ())
  have c0 : ∀ r : ℝ, Continuous (fun _ : Sum J Unit → ℝ => r) := fun r => continuous_const
  have s1 : Continuous (fun z : Sum J Unit → ℝ => ∑ j : J, z (Sum.inl j)) :=
    continuous_fintype_sum (fun (j : J) (z : Sum J Unit → ℝ) => z (Sum.inl j)) c1
  have s2 : ∀ h : H, Continuous (fun z : Sum J Unit → ℝ => ∑ j : J, z (Sum.inl j) * s h j) :=
    fun h => continuous_fintype_sum
      (fun (j : J) (z : Sum J Unit → ℝ) => z (Sum.inl j) * s h j)
      (fun j => (c1 j).mul (c0 (s h j)))
  have k1 : IsClosed (setOf (fun z : Sum J Unit → ℝ => ∀ j : J, 0 ≤ z (Sum.inl j))) :=
    closed_all (fun j => isClosed_le (c0 0) (c1 j))
  have k2 : IsClosed (setOf (fun z : Sum J Unit → ℝ => ∑ j : J, z (Sum.inl j) = 1)) :=
    isClosed_eq s1 (c0 1)
  have k3 : IsClosed (setOf (fun z : Sum J Unit → ℝ => 0 ≤ z (Sum.inr ()))) :=
    isClosed_le (c0 0) c2
  have k4 : IsClosed (setOf (fun z : Sum J Unit → ℝ =>
      ∀ h : H, z (Sum.inr ()) ≤ ∑ j : J, z (Sum.inl j) * s h j)) :=
    closed_all (fun h => isClosed_le c2 (s2 h))
  have hcl : IsClosed (setOf (fun z : Sum J Unit → ℝ => (∀ j : J, 0 ≤ z (Sum.inl j)) ∧
      (∑ j : J, z (Sum.inl j) = 1) ∧ 0 ≤ z (Sum.inr ()) ∧
      ∀ h : H, z (Sum.inr ()) ≤ ∑ j : J, z (Sum.inl j) * s h j)) :=
    closed_conj k1 (closed_conj k2 (closed_conj k3 k4))
  have hb : ∀ z : Sum J Unit → ℝ, ((∀ j : J, 0 ≤ z (Sum.inl j)) ∧
      (∑ j : J, z (Sum.inl j) = 1) ∧ 0 ≤ z (Sum.inr ()) ∧
      ∀ h : H, z (Sum.inr ()) ≤ ∑ j : J, z (Sum.inl j) * s h j) →
        ∀ j, 0 ≤ z j ∧ z j ≤ 1 := by
    intro z hz j
    obtain ⟨h1, h2, h3, h4⟩ := hz
    cases j with
    | inl j =>
      have h : z (Sum.inl j) ≤ ∑ i : J, z (Sum.inl i) :=
        coordinate_le_total (fun i : J => z (Sum.inl i)) h1 j
      have h5 : z (Sum.inl j) ≤ 1 := by linarith
      exact ⟨h1 j, h5⟩
    | inr u =>
      have h6 : ∑ j : J, z (Sum.inl j) * s h0 j ≤ 1 :=
        lottery_average_le (fun j : J => z (Sum.inl j)) (s h0) h1 h2 1 (hs1 h0)
      have h5 : z (Sum.inr ()) ≤ 1 := le_trans (h4 h0) h6
      cases u
      exact ⟨h3, h5⟩
  have hc : Continuous (fun z : Sum J Unit → ℝ => 1 - z (Sum.inr ())) := (c0 1).sub c2
  have hpack : ∀ (mu : J → ℝ) (v : ℝ), IsLottery mu → 0 ≤ v →
      (∀ h, v ≤ ∑ j, mu j * s h j) →
      ((∀ j : J, 0 ≤ Sum.elim mu (fun _ : Unit => v) (Sum.inl j)) ∧
        (∑ j : J, Sum.elim mu (fun _ : Unit => v) (Sum.inl j) = 1) ∧
        0 ≤ Sum.elim mu (fun _ : Unit => v) (Sum.inr ()) ∧
        ∀ h : H, Sum.elim mu (fun _ : Unit => v) (Sum.inr ()) ≤
          ∑ j : J, Sum.elim mu (fun _ : Unit => v) (Sum.inl j) * s h j) :=
    fun mu v hmu hv hh => ⟨hmu.1, hmu.2, hv, hh⟩
  have hstart : ∀ h : H, (0 : ℝ) ≤ ∑ j, m0 j * s h j :=
    fun h => Finset.sum_nonneg (fun j _ => mul_nonneg (hm0.1 j) (hs0 h j))
  obtain ⟨z, hz, hmin⟩ := box_minimum _ hcl hb _ hc (Sum.elim m0 (fun _ : Unit => (0 : ℝ)))
    (hpack m0 0 hm0 (le_refl 0) hstart)
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine ⟨z (Sum.inr ()), ⟨fun j => z (Sum.inl j), ⟨h1, h2⟩, h4⟩, ?_⟩
  intro mu v hmu hv
  by_cases h : 0 ≤ v
  · have h5 : 1 - z (Sum.inr ()) ≤ 1 - v :=
      hmin (Sum.elim mu (fun _ : Unit => v)) (hpack mu v hmu h hv)
    linarith
  · have h6 : v < 0 := not_le.mp h
    linarith

theorem unassisted_value_exists {H A : Type} [Fintype A] (hH : Nonempty H) (hA : Nonempty A)
    (acc : H → A → Bool) : ∃ x : ℝ, IsUnassistedValue acc x := by
  obtain ⟨x, h1, h2⟩ := lottery_value_exists hA hH (fun h a => hit acc h a)
    (fun h a => hit_nonneg acc h a) (fun h a => hit_le_one acc h a)
  exact ⟨x, ⟨h1, h2⟩⟩

theorem full_value_exists {H A : Type} [Fintype A] (hH : Nonempty H) (hA : Nonempty A)
    (acc : H → A → Bool) : ∃ y : ℝ, IsFullValue acc y := by
  obtain ⟨a0⟩ := hA
  have hD : Nonempty (Bool → A) := ⟨fun _ => a0⟩
  obtain ⟨y, h1, h2⟩ := lottery_value_exists hD hH
    (fun (h : H) (F : Bool → A) => pairCover acc F h)
    (fun h F => pairCover_nonneg acc F h) (fun h F => pairCover_le_one acc F h)
  exact ⟨y, ⟨h1, h2⟩⟩

/-- An eligible refit is in particular a joint policy of rate at most one. -/
theorem refit_to_joint {H A : Type} [Fintype A] (acc : H → A → Bool) (y eta t q : ℝ)
    (hadm : AdmissibleRefit acc y eta t q) : q ≤ 1 ∧ JointAttains acc t q := by
  obtain ⟨Q, iQ, askQ, lam, p, phi, gam, mu, hlam, hp, _, hgam, hmu, _, hT, hq⟩ := hadm
  have h1 : ∑ i, p i ≤ ∑ i, lam i := Finset.sum_le_sum (fun i _ => (hp i).2)
  have h2 : ∑ i, lam i = 1 := hlam.2
  have h3 : q ≤ 1 := by linarith
  exact ⟨h3, ⟨Q, iQ, askQ, p, gam, mu, fun f => (hp f).1, hq, hgam, hmu, hT⟩⟩

/-- A joint policy of rate at most one is an eligible refit when the witness requirement is
vacuous. The unused question mass is placed on one arbitrary partition. -/
theorem joint_to_refit {H A : Type} [Fintype H] [Fintype A] (hH : Nonempty H)
    (acc : H → A → Bool) (t q : ℝ) (hq1 : q ≤ 1) (hj : JointAttains acc t q) :
    AdmissibleRefit acc 0 0 t q := by
  obtain ⟨h0⟩ := hH
  obtain ⟨E, iE, dE, ask, hcat, _⟩ := partition_catalogue_exists h0
  obtain ⟨Q, iQ, askQ, p, gam, mu, hp, hq, hgam, hmu, hT⟩ := hj
  have hcex : ∃ c : Q → Prod E (Bool → Bool), ∀ i h, (c i).2 (ask (c i).1 h) = askQ i h :=
    ⟨fun i => Classical.choose (hcat (askQ i)),
      fun i => Classical.choose_spec (hcat (askQ i))⟩
  obtain ⟨c, hc⟩ := hcex
  obtain ⟨be, hbe0, hbeT, _, hbeS⟩ := merge_policy acc ask askQ c hc p hp gam hgam
  obtain ⟨a0⟩ := sum_one_nonempty mu hmu.2
  obtain ⟨u0, _⟩ := hcat (fun _ => true)
  obtain ⟨m, hm, _⟩ := exists_point_lottery (u0.1, fun _ : Bool => a0)
  have hrest : 0 ≤ 1 - ∑ i, p i := by
    rw [hq]
    linarith
  obtain ⟨g3, gaT, gaS⟩ := unpaid_masses mu hmu (1 - ∑ i, p i) hrest
  have g1 : ∀ j, 0 ≤ be j + m j * (1 - ∑ i, p i) :=
    fun j => add_nonneg (hbe0 j) (mul_nonneg (hm.1 j) hrest)
  have hle : ∀ j, be j ≤ be j + m j * (1 - ∑ i, p i) := by
    intro j
    have h1 : 0 ≤ m j * (1 - ∑ i, p i) := mul_nonneg (hm.1 j) hrest
    linarith
  have mT : ∑ j, m j * (1 - ∑ i, p i) = 1 - ∑ i, p i :=
    lottery_average_const m hm.2 (1 - ∑ i, p i)
  have g4 : ∑ j, (be j + m j * (1 - ∑ i, p i)) = 1 := by
    rw [Finset.sum_add_distrib, hbeT, mT]
    linarith
  have g5 : (∑ j, be j) + ∑ a, mu a * (1 - ∑ i, p i) = 1 := by
    rw [hbeT, gaT]
    linarith
  have g6 : ∀ e : E, ∑ G : Bool → A, be (e, G) ≤
      ∑ F : Bool → A, (be (e, F) + m (e, F) * (1 - ∑ i, p i)) :=
    fun e => Finset.sum_le_sum (fun G _ => hle (e, G))
  have g7 : ∀ h : H, (0 : ℝ) - 0 ≤ ∑ j : Prod E (Bool → A),
      (be j + m j * (1 - ∑ i, p i)) * hit acc h (j.2 (ask j.1 h)) := by
    intro h
    have h1 : 0 ≤ ∑ j : Prod E (Bool → A),
        (be j + m j * (1 - ∑ i, p i)) * hit acc h (j.2 (ask j.1 h)) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (g1 j) (hit_nonneg acc h (j.2 (ask j.1 h))))
    rw [sub_zero]
    exact h1
  have g8 : ∀ h : H, t ≤
      (∑ j : Prod E (Bool → A), be j * hit acc h (j.2 (ask j.1 h))) +
        ∑ a, mu a * (1 - ∑ i, p i) * hit acc h a := by
    intro h
    have h1 : t ≤ (∑ i, p i * ∑ G : Bool → A, gam i G * hit acc h (G (askQ i h))) +
        (1 - ∑ i, p i) * ∑ a, mu a * hit acc h a := hT h
    have h2 : ∑ a, mu a * (1 - ∑ i, p i) * hit acc h a =
        (1 - ∑ i, p i) * ∑ a, mu a * hit acc h a := gaS (fun a => hit acc h a)
    rw [hbeS h, h2]
    exact h1
  have hf : MassFeasible acc ask ((0 : ℝ) - 0) t (fun j => be j + m j * (1 - ∑ i, p i)) be
      (fun a => mu a * (1 - ∑ i, p i)) := ⟨g1, hbe0, g3, g4, g5, g6, g7, g8⟩
  have h2 := masses_to_catalogue acc ask 0 0 t _ _ _ hf
  have h3 : ∑ j, be j = q := hbeT.trans hq
  rw [h3] at h2
  exact (refit_iff_catalogue acc ask hcat 0 0 t q).mpr h2

/-- The optimal joint purchase rate is attained whenever some valid joint policy exists. -/
theorem joint_rate_minimum {H A : Type} [Fintype H] [Fintype A] (hH : Nonempty H)
    (acc : H → A → Bool) (t : ℝ) (hne : ∃ q : ℝ, q ≤ 1 ∧ JointAttains acc t q) :
    ∃ q : ℝ, q ≤ 1 ∧ JointAttains acc t q ∧
      ∀ r : ℝ, r ≤ 1 → JointAttains acc t r → q ≤ r := by
  obtain ⟨q0, h1, h2⟩ := hne
  obtain ⟨q, hq, hmin⟩ :=
    refit_rate_minimum hH acc 0 0 t ⟨q0, joint_to_refit hH acc t q0 h1 h2⟩
  obtain ⟨h3, h4⟩ := refit_to_joint acc 0 0 t q hq
  exact ⟨q, h3, h4, fun r hr hj => hmin r (joint_to_refit hH acc t r hr hj)⟩

theorem full_purchase_feasible {H A : Type} [Fintype A] (acc : H → A → Bool) (y t : ℝ)
    (hy : IsFullValue acc y) (hty : t ≤ y) : JointAttains acc t 1 := by
  obtain ⟨hatt, _⟩ := hy
  obtain ⟨nu, hnu, hyv⟩ := hatt
  obtain ⟨F0⟩ := sum_one_nonempty nu hnu.2
  obtain ⟨mu, hmu, _⟩ := exists_point_lottery (F0 true)
  have b := pair_block acc nu hnu 1 1 zero_le_one (le_refl 1)
  have hW : ∀ h : H, y - 0 ≤ 1 * ∑ F : Bool → A, nu F * pairCover acc F h := by
    intro h
    have h2 := hyv h
    linarith
  have hR : ∀ h : H, t ≤ 1 * (∑ F : Bool → A, nu F * pairCover acc F h) +
      (1 - 1) * ∑ a, mu a * hit acc h a := by
    intro h
    have h2 := hyv h
    linarith
  have h1 : AdmissibleRefit acc y 0 t 1 := block_to_policy b mu hmu hW hR
  exact (refit_to_joint acc y 0 t 1 h1).2

/-- For every target up to the full-purchase value the optimal joint rate exists and is attained. -/
theorem optimal_joint_rate_exists {H A : Type} [Fintype H] [Fintype A] (hH : Nonempty H)
    (acc : H → A → Bool) (y t : ℝ) (hy : IsFullValue acc y) (hty : t ≤ y) :
    ∃ q : ℝ, q ≤ 1 ∧ JointAttains acc t q ∧
      ∀ r : ℝ, r ≤ 1 → JointAttains acc t r → q ≤ r :=
  joint_rate_minimum hH acc t ⟨1, le_refl 1, full_purchase_feasible acc y t hy hty⟩

end RobustRefitPrice

namespace RobustRefitPrice

/-! ## Reduction from the free-observation model to the acceptance relation
A policy in the original model sees a free observation o, whose law is the same in every state, and a
private coin s that is independent of the state and of o. The pair (o, s) selects a deterministic plan:
a binary question, a witnessing full-purchase decoder, a purchase bit, a refitted decoder and an unpaid
action. The five components may be coupled arbitrarily through (o, s). -/

/-! ### Elementary conditional identities -/

theorem ite_weight_bounds (b : Bool) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ (if b then c else 0) ∧ (if b then c else 0) ≤ c := by
  cases b
  · exact ⟨by simp, by simpa using hc⟩
  · exact ⟨by simpa using hc, by simp⟩

theorem ite_unpaid_nonneg (b : Bool) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ (if b then (0 : ℝ) else c) := by
  cases b
  · simpa using hc
  · simp

theorem ite_weight_mul (b : Bool) (c : ℝ) :
    (if b then c else 0) = c * (if b then (1 : ℝ) else 0) := by
  cases b <;> simp

/-! ### Finite lotteries over deterministic plans -/

/-- A refitted policy written as one finite lottery over deterministic plans, with an arbitrary
coupling of question, witness decoder, purchase bit, refitted decoder and unpaid action. -/
def PlanRefit {H A : Type} (acc : H → A → Bool) (y eta t q : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (ask : I → H → Bool) (full dec : I → Bool → A)
    (buy : I → Bool) (free : I → A),
    IsLottery w ∧ (∀ h, y - eta ≤ ∑ i, w i * hit acc h (full i (ask i h))) ∧
      (∀ h, t ≤ CalibrationDecision.success w buy ask free dec (hit acc h) h) ∧
      CalibrationDecision.mass w buy = q

theorem plan_refit_of {H A I : Type} [iI : Fintype I] (acc : H → A → Bool) (y eta t q : ℝ)
    (w : I → ℝ) (ask : I → H → Bool) (full dec : I → Bool → A) (buy : I → Bool) (free : I → A)
    (hw : IsLottery w) (hel : ∀ h, y - eta ≤ ∑ i, w i * hit acc h (full i (ask i h)))
    (htar : ∀ h, t ≤ CalibrationDecision.success w buy ask free dec (hit acc h) h)
    (hq : CalibrationDecision.mass w buy = q) : PlanRefit acc y eta t q :=
  ⟨I, iI, w, ask, full, dec, buy, free, hw, hel, htar, hq⟩

theorem plan_point_decoders {I A : Type} [Fintype A] (g : I → Bool → A) :
    ∃ n : I → (Bool → A) → ℝ, ∀ i, IsLottery (n i) ∧
      ∀ v : (Bool → A) → ℝ, ∑ F : Bool → A, n i F * v F = v (g i) := by
  have hc : ∀ i, ∃ m : (Bool → A) → ℝ, IsLottery m ∧
      ∀ v : (Bool → A) → ℝ, ∑ F : Bool → A, m F * v F = v (g i) :=
    fun i => exists_point_lottery (g i)
  exact ⟨fun i => Classical.choose (hc i), fun i => Classical.choose_spec (hc i)⟩

/-- Every coupled plan lottery is a member of the lottery and thinning class. Each plan keeps its own
question label, and the unpaid actions are averaged into one state-independent lottery. -/
theorem plans_to_refit {H A : Type} [Fintype A] (acc : H → A → Bool) (y eta t q : ℝ)
    (hplan : PlanRefit acc y eta t q) : AdmissibleRefit acc y eta t q := by
  obtain ⟨I, iI, w, ask, full, dec, buy, free, hw, hel, htar, hq⟩ := hplan
  have hw0 : ∀ i, 0 ≤ w i := hw.1
  have hw1 : ∑ i, w i = 1 := hw.2
  have hA : Nonempty A := by
    obtain ⟨i⟩ := sum_one_nonempty w hw1
    exact ⟨free i⟩
  obtain ⟨phi, hphi⟩ := plan_point_decoders full
  obtain ⟨gam, hgam⟩ := plan_point_decoders dec
  obtain ⟨m, hm0, hm⟩ := merge_weights (fun i : I => if buy i then (0 : ℝ) else w i)
    (fun i => ite_unpaid_nonneg (buy i) (w i) (hw0 i)) free
  obtain ⟨mu, hmu, hmuv⟩ := normalize_weights hA m hm0
  have h1 : ∑ a, m a = ∑ i, (if buy i then (0 : ℝ) else w i) := by
    have k := hm (fun _ => (1 : ℝ))
    simpa only [mul_one] using k
  have htot : ∑ a, m a = 1 - ∑ i, (if buy i then w i else 0) :=
    h1.trans (outside_mass w hw1 buy)
  refine ⟨I, iI, ask, w, (fun i => if buy i then w i else 0), phi, gam, mu, hw, ?_,
    (fun i => (hphi i).1), (fun i => (hgam i).1), hmu, ?_, ?_, hq⟩
  · intro i
    exact ite_weight_bounds (buy i) (w i) (hw0 i)
  · intro h
    have e : (∑ i, w i * ∑ F : Bool → A, phi i F * hit acc h (F (ask i h))) =
        ∑ i, w i * hit acc h (full i (ask i h)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun r : ℝ => w i * r)
        ((hphi i).2 (fun F : Bool → A => hit acc h (F (ask i h))))
    exact le_trans (hel h) (le_of_eq e.symm)
  · intro h
    have hs := CalibrationDecision.split_success w buy ask free dec (hit acc h) h
    have hT : t ≤ (∑ i, (if buy i then (0 : ℝ) else w i) * hit acc h (free i)) +
        ∑ i, (if buy i then w i else 0) * hit acc h (dec i (ask i h)) :=
      le_trans (htar h) (le_of_eq hs)
    have e1 : (∑ i, (if buy i then w i else 0) *
        ∑ G : Bool → A, gam i G * hit acc h (G (ask i h))) =
        ∑ i, (if buy i then w i else 0) * hit acc h (dec i (ask i h)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun r : ℝ => (if buy i then w i else 0) * r)
        ((hgam i).2 (fun G : Bool → A => hit acc h (G (ask i h))))
    have e2 : (1 - ∑ i, (if buy i then w i else 0)) * ∑ a, mu a * hit acc h a =
        ∑ i, (if buy i then (0 : ℝ) else w i) * hit acc h (free i) := by
      rw [← htot]
      exact (hmuv (fun a => hit acc h a)).trans (hm (fun a => hit acc h a))
    show t ≤ (∑ i, (if buy i then w i else 0) *
        ∑ G : Bool → A, gam i G * hit acc h (G (ask i h))) +
      (1 - ∑ i, (if buy i then w i else 0)) * ∑ a, mu a * hit acc h a
    rw [e1, e2, add_comm]
    exact hT

/-! ### Policies that see a free observation -/

/-- obs h is the law of the free observation in state h. The laws are normalized and identical. -/
def IdenticalLaws {H O : Type} [Fintype O] (obs : H → O → ℝ) : Prop :=
  (∀ h, IsLottery (obs h)) ∧ ∀ h k o, obs h o = obs k o

/-- Refitted policies in the observation model. All components may depend on the observation o and on
a private coin s drawn independently of the state. The purchase rate is q in every state. -/
def ObservationRefit {H A O : Type} [Fintype O] (acc : H → A → Bool) (obs : H → O → ℝ)
    (y eta t q : ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (coin : S → ℝ) (ask : O → S → H → Bool)
    (full dec : O → S → Bool → A) (buy : O → S → Bool) (free : O → S → A),
    IsLottery coin ∧
      (∀ h, y - eta ≤ ∑ o, obs h o * ∑ s, coin s * hit acc h (full o s (ask o s h))) ∧
      (∀ h, t ≤ ∑ o, obs h o * ∑ s, coin s *
        hit acc h (if buy o s then dec o s (ask o s h) else free o s)) ∧
      (∀ h, ∑ o, obs h o * ∑ s, coin s * (if buy o s then (1 : ℝ) else 0) = q)

theorem product_lottery {O S : Type} [Fintype O] [Fintype S] (a : O → ℝ) (b : S → ℝ)
    (ha : IsLottery a) (hb : IsLottery b) :
    IsLottery (fun z : Prod O S => a z.1 * b z.2) := by
  refine ⟨fun z => mul_nonneg (ha.1 z.1) (hb.1 z.2), ?_⟩
  have e : (∑ z : Prod O S, a z.1 * b z.2) = (∑ o, a o) * ∑ s, b s := sum_prod_mul a b
  have h1 : ∑ o, a o = 1 := ha.2
  have h2 : ∑ s, b s = 1 := hb.2
  have e2 : (∑ o, a o) * ∑ s, b s = 1 := by
    rw [h1, h2, mul_one]
  exact e.trans e2

theorem observation_average {O S : Type} [Fintype O] [Fintype S] (a : O → ℝ) (b : S → ℝ)
    (v : O → S → ℝ) :
    ∑ z : Prod O S, (a z.1 * b z.2) * v z.1 z.2 = ∑ o, a o * ∑ s, b s * v o s := by
  refine (sum_over_prod (fun z : Prod O S => (a z.1 * b z.2) * v z.1 z.2)).trans ?_
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact mul_assoc (a o) (b s) (v o s)

theorem identical_average {H O : Type} [Fintype O] (obs : H → O → ℝ) (hobs : IdenticalLaws obs)
    (h k : H) (v : O → ℝ) : ∑ o, obs h o * v o = ∑ o, obs k o * v o := by
  apply Finset.sum_congr rfl
  intro o _
  exact congrArg (fun r : ℝ => r * v o) (hobs.2 h k o)

/-- The common observation law and the private coin push forward to one lottery over plans. -/
theorem observation_to_plans {H A O : Type} [Fintype O] (hH : Nonempty H)
    (acc : H → A → Bool) (obs : H → O → ℝ) (hobs : IdenticalLaws obs) (y eta t q : ℝ)
    (hr : ObservationRefit acc obs y eta t q) : PlanRefit acc y eta t q := by
  obtain ⟨S, iS, coin, ask, full, dec, buy, free, hc, hel, htar, hq⟩ := hr
  obtain ⟨h0⟩ := hH
  refine plan_refit_of acc y eta t q (fun z : Prod O S => obs h0 z.1 * coin z.2)
    (fun z => ask z.1 z.2) (fun z => full z.1 z.2) (fun z => dec z.1 z.2)
    (fun z => buy z.1 z.2) (fun z => free z.1 z.2)
    (product_lottery (obs h0) coin (hobs.1 h0) hc) ?_ ?_ ?_
  · intro h
    have e1 := observation_average (obs h0) coin
      (fun o s => hit acc h (full o s (ask o s h)))
    have e2 := identical_average obs hobs h h0
      (fun o => ∑ s, coin s * hit acc h (full o s (ask o s h)))
    exact le_trans (hel h) (le_of_eq (e2.trans e1.symm))
  · intro h
    have e1 := observation_average (obs h0) coin
      (fun o s => hit acc h (if buy o s then dec o s (ask o s h) else free o s))
    have e2 := identical_average obs hobs h h0
      (fun o => ∑ s, coin s * hit acc h (if buy o s then dec o s (ask o s h) else free o s))
    show t ≤ ∑ z : Prod O S, (obs h0 z.1 * coin z.2) *
      hit acc h (if buy z.1 z.2 then dec z.1 z.2 (ask z.1 z.2 h) else free z.1 z.2)
    exact le_trans (htar h) (le_of_eq (e2.trans e1.symm))
  · have e1 := observation_average (obs h0) coin (fun o s => if buy o s then (1 : ℝ) else 0)
    have e2 : CalibrationDecision.mass (fun z : Prod O S => obs h0 z.1 * coin z.2)
        (fun z => buy z.1 z.2) =
        ∑ z : Prod O S, (obs h0 z.1 * coin z.2) * (if buy z.1 z.2 then (1 : ℝ) else 0) := by
      show (∑ z : Prod O S, (if buy z.1 z.2 then obs h0 z.1 * coin z.2 else 0)) = _
      apply Finset.sum_congr rfl
      intro z _
      exact ite_weight_mul (buy z.1 z.2) (obs h0 z.1 * coin z.2)
    exact e2.trans (e1.trans (hq h0))

/-- Conversely a plan lottery is implemented by private coins alone, whatever the observation. -/
theorem plans_to_observation {H A O : Type} [Fintype O] (acc : H → A → Bool)
    (obs : H → O → ℝ) (hobs : IdenticalLaws obs) (y eta t q : ℝ)
    (hr : PlanRefit acc y eta t q) : ObservationRefit acc obs y eta t q := by
  obtain ⟨I, iI, w, ask, full, dec, buy, free, hw, hel, htar, hq⟩ := hr
  refine ⟨I, iI, w, fun _ => ask, fun _ => full, fun _ => dec, fun _ => buy, fun _ => free,
    hw, ?_, ?_, ?_⟩
  · intro h
    have e := lottery_average_const (obs h) (hobs.1 h).2
      (∑ i, w i * hit acc h (full i (ask i h)))
    exact le_trans (hel h) (le_of_eq e.symm)
  · intro h
    have k : t ≤ ∑ i, w i * hit acc h (if buy i then dec i (ask i h) else free i) := htar h
    have e := lottery_average_const (obs h) (hobs.1 h).2
      (∑ i, w i * hit acc h (if buy i then dec i (ask i h) else free i))
    exact le_trans k (le_of_eq e.symm)
  · intro h
    have e1 : (∑ i, w i * (if buy i then (1 : ℝ) else 0)) = CalibrationDecision.mass w buy := by
      show _ = ∑ i, (if buy i then w i else 0)
      apply Finset.sum_congr rfl
      intro i _
      exact (ite_weight_mul (buy i) (w i)).symm
    have e := lottery_average_const (obs h) (hobs.1 h).2
      (∑ i, w i * (if buy i then (1 : ℝ) else 0))
    exact e.trans (e1.trans hq)

/-- Observation irrelevance. With identical free-observation laws, observation-based refitted
policies and coupled lotteries over deterministic plans have the same eligibility, statewise targets
and purchase rates. -/
theorem observation_refit_iff_plans {H A O : Type} [Fintype O] (hH : Nonempty H)
    (acc : H → A → Bool) (obs : H → O → ℝ) (hobs : IdenticalLaws obs) (y eta t q : ℝ) :
    ObservationRefit acc obs y eta t q ↔ PlanRefit acc y eta t q := by
  constructor
  · intro hr
    exact observation_to_plans hH acc obs hobs y eta t q hr
  · intro hr
    exact plans_to_observation acc obs hobs y eta t q hr

/-- Every observation-based refitted policy, with arbitrary couplings, is a member of the lottery and
thinning class at the same eligibility level, target and purchase rate. -/
theorem observation_to_refit {H A O : Type} [Fintype A] [Fintype O] (hH : Nonempty H)
    (acc : H → A → Bool) (obs : H → O → ℝ) (hobs : IdenticalLaws obs) (y eta t q : ℝ)
    (hr : ObservationRefit acc obs y eta t q) : AdmissibleRefit acc y eta t q :=
  plans_to_refit acc y eta t q (observation_to_plans hH acc obs hobs y eta t q hr)

/-- Lower half of the refitting law in the observation model. For every slack in the interval and
every eps > 0 one finite binary problem at target 3/4 with optimal joint rate 1/2 has the following
property. For every finite observation space with identical laws, every eligible observation-based
refitted policy buys with probability at least 3/4 + 14 eta/3 - S - eps. -/
theorem observation_rate_lower_instance (eta S eps : ℝ) (heta : 0 ≤ eta)
    (hsmall : eta ≤ 1 / 10000) (hS0 : 0 ≤ S)
    (hS2 : S * S = 7 * eta / 2 * (1 + 14 * eta / 3)) (heps : 0 < eps) :
    ∃ (y : ℝ) (H B : Type) (_ : Fintype H) (_ : Fintype B) (acc : H → B → Bool),
      Nonempty H ∧ (∀ h, ∃ a, acc h a = true) ∧
      IsUnassistedValue acc (1 / 2) ∧ IsFullValue acc y ∧ 3 / 4 ≤ y ∧
      JointAttains acc (3 / 4) (1 / 2) ∧
      (∀ q : ℝ, q ≤ 1 → JointAttains acc (3 / 4) q → 1 / 2 ≤ q) ∧
      (∀ (O : Type) (_ : Fintype O) (obs : H → O → ℝ), IdenticalLaws obs →
        ∀ q : ℝ, ObservationRefit acc obs y eta (3 / 4) q →
          3 / 4 + 14 * eta / 3 - S - eps ≤ q) := by
  obtain ⟨y, H, B, iH, iB, acc, hH, hacc, hx, hy, hty, hj, hjm, hlow⟩ :=
    half_rate_instance_near_formula eta S eps heta hsmall hS0 hS2 heps
  refine ⟨y, H, B, iH, iB, acc, hH, hacc, hx, hy, hty, hj, hjm, ?_⟩
  intro O iO obs hobs q hr
  exact hlow q (observation_to_refit hH acc obs hobs y eta (3 / 4) q hr)

end RobustRefitPrice
