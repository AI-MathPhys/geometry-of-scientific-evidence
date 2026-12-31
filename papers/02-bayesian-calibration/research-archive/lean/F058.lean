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
# Complete binary frontier: arithmetic core of the rare-purchase regime

Scope.  The decision-theoretic objects of the source (finite instances, question
lotteries, the purchase probabilities q_J, q_S, q_R, least favorable priors) are
not formalized in this integer section; finite policies and the universal upper
bound over the reals are in the namespace BinaryFrontierModel below.  This
section certifies the analytic steps that turn the
structural inequalities of the argument into the frontier

  F(j) = 2 j (1 - j - j^2) / (1 - 3 j^2)   for 0 < j < 1/3,
  F(j) = j (2 - j)                         for 1/3 <= j <= 1.

Encoding.  Every rational is written over a positive common denominator and each
statement is the cross-multiplied, division-free form of the rational statement:
j = a / N, t = u / N, x = p / N, y = q / N.  All proofs are polynomial identities
over Int plus sign bookkeeping.
-/

namespace CompleteBinaryFrontier

/-! ## Linear order helpers -/

theorem le_of_sub_nonneg' {X Y : Int} (h : 0 ≤ X - Y) : Y ≤ X := by
  omega

theorem sub_nonneg_of_le' {X Y : Int} (h : Y ≤ X) : 0 ≤ X - Y := by
  omega

theorem lt_of_sub_eq_pos {X Y D : Int} (key : X - Y = D) (hD : 0 < D) : Y < X := by
  omega

theorem le_of_sub_eq_nonneg {X Y D : Int} (key : X - Y = D) (hD : 0 ≤ D) : Y ≤ X := by
  omega

theorem neg_mul_neg_self (x : Int) : (-x) * (-x) = x * x := by
  grind

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hx : 0 ≤ -x := by omega
    have hpos : 0 ≤ (-x) * (-x) := Int.mul_nonneg hx hx
    have e := neg_mul_neg_self x
    omega

/-- Cancellation of a positive factor. -/
theorem nonneg_of_pos_mul_nonneg {P G : Int} (hP : 0 < P) (h : 0 ≤ P * G) : 0 ≤ G := by
  by_cases hG : 0 ≤ G
  · exact hG
  · have hneg : 0 < -G := by omega
    have hpos : 0 < P * (-G) := Int.mul_pos hP hneg
    have e : P * (-G) = -(P * G) := by first | exact Int.mul_neg P G | grind
    omega

/-- Certificate rule: a positive multiple of G is a sum of two nonnegative terms. -/
theorem nonneg_of_cert2 {P G T1 T2 : Int} (hP : 0 < P) (key : P * G = T1 + T2)
    (h1 : 0 ≤ T1) (h2 : 0 ≤ T2) : 0 ≤ G := by
  have h : 0 ≤ P * G := by omega
  exact nonneg_of_pos_mul_nonneg hP h

/-- Certificate rule: a positive multiple of G is a sum of three nonnegative terms. -/
theorem nonneg_of_cert3 {P G T1 T2 T3 : Int} (hP : 0 < P) (key : P * G = T1 + T2 + T3)
    (h1 : 0 ≤ T1) (h2 : 0 ≤ T2) (h3 : 0 ≤ T3) : 0 ≤ G := by
  have h : 0 ≤ P * G := by omega
  exact nonneg_of_pos_mul_nonneg hP h

/-! ## Positivity of the denominators -/

theorem split_E (a N : Int) :
    N * N - a * N - a * a = (N - 2 * a) * (N + a) + a * a := by
  grind

theorem split_D (a N : Int) :
    N * N - 3 * (a * a) = (N - 3 * a) * (N + 3 * a) + 6 * (a * a) := by
  grind

theorem split_P (a N u : Int) :
    N * N - 2 * a * u = N * (N - 2 * a) + 2 * a * (N - u) := by
  grind

theorem split_Q (a N p : Int) :
    N * N - a * p = N * (N - p) + (N - a) * p := by
  grind

/-- 1 - j - j^2 > 0 whenever 0 < j < 1/2. -/
theorem denom_E_pos (a N : Int) (ha : 0 < a) (h2 : 2 * a < N) :
    0 < N * N - a * N - a * a := by
  have e := split_E a N
  have p1 : 0 < (N - 2 * a) * (N + a) := Int.mul_pos (by omega) (by omega)
  have p2 : 0 < a * a := Int.mul_pos ha ha
  omega

/-- 1 - 3 j^2 > 0 whenever 0 < j < 1/3. -/
theorem denom_D_pos (a N : Int) (ha : 0 < a) (h3 : 3 * a < N) :
    0 < N * N - 3 * (a * a) := by
  have e := split_D a N
  have p1 : 0 < (N - 3 * a) * (N + 3 * a) := Int.mul_pos (by omega) (by omega)
  have p2 : 0 < a * a := Int.mul_pos ha ha
  omega

/-- 1 - 2 j t > 0 whenever 0 < j < 1/2 and t <= 1. -/
theorem one_sub_two_jt_pos (a N u : Int) (ha : 0 < a) (h2 : 2 * a < N) (hu1 : u ≤ N) :
    0 < N * N - 2 * a * u := by
  have e := split_P a N u
  have p1 : 0 < N * (N - 2 * a) := Int.mul_pos (by omega) (by omega)
  have p2 : 0 ≤ 2 * a * (N - u) := Int.mul_nonneg (by omega) (by omega)
  omega

/-! ## Section 1: closed form of j / (1 - 2 d) and exclusion of the rival curve -/

/-- With h = hn / hd = (1 - 3 j) / (2 (1 - j)) and d = hd^2 / (5 hd^2 - 4 hn^2):
the denominator of d is 16 (N^2 - a N - a^2) and the numerator of 1 - 2 d is
8 (N^2 - 3 a^2).  Hence d = (1 - j)^2 / (4 (1 - j - j^2)) and
1 - 2 d = (1 - 3 j^2) / (2 (1 - j - j^2)). -/
theorem d_closed_form (a N hn hd : Int) (hhn : hn = N - 3 * a) (hhd : hd = 2 * (N - a)) :
    5 * (hd * hd) - 4 * (hn * hn) = 16 * (N * N - a * N - a * a) ∧
    5 * (hd * hd) - 4 * (hn * hn) - 2 * (hd * hd) = 8 * (N * N - 3 * (a * a)) := by
  subst hhn
  subst hhd
  constructor
  · grind
  · grind

/-- j / (1 - 2 d) = 2 j (1 - j - j^2) / (1 - 3 j^2), cross-multiplied, where
d = dn / dd and j / (1 - 2 d) = a dd / (N (dd - 2 dn)). -/
theorem frontier_closed_form (a N hn hd dn dd : Int)
    (hhn : hn = N - 3 * a) (hhd : hd = 2 * (N - a))
    (hdn : dn = hd * hd) (hdd : dd = 5 * (hd * hd) - 4 * (hn * hn)) :
    a * dd * (N * (N * N - 3 * (a * a)))
      = 2 * a * (N * N - a * N - a * a) * (N * (dd - 2 * dn)) := by
  subst hhn
  subst hhd
  subst hdn
  subst hdd
  grind

/-- j (2 - j) - F(j) = j^2 (1 - j) (1 - 3 j) / (1 - 3 j^2), numerator form. -/
theorem rival_gap_identity (a N : Int) :
    a * (2 * N - a) * (N * N - 3 * (a * a)) - 2 * a * N * (N * N - a * N - a * a)
      = a * a * (N - a) * (N - 3 * a) := by
  grind

/-- F(j) < j (2 - j) for 0 < j < 1/3 (cross-multiplied by N (N^2 - 3 a^2) > 0). -/
theorem rival_strictly_excluded (a N : Int) (ha : 0 < a) (h3 : 3 * a < N) :
    2 * a * N * (N * N - a * N - a * a) < a * (2 * N - a) * (N * N - 3 * (a * a)) := by
  have hpos : 0 < a * a * (N - a) * (N - 3 * a) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos ha ha) (by omega)) (by omega)
  exact lt_of_sub_eq_pos (by first | exact rival_gap_identity a N | grind) hpos

/-- The two branches of F agree at j = 1/3 (both equal 5/9). -/
theorem frontier_branches_agree_at_third (a : Int) :
    2 * a * (3 * a) * ((3 * a) * (3 * a) - a * (3 * a) - a * a)
      = a * (2 * (3 * a) - a) * ((3 * a) * (3 * a) - 3 * (a * a)) := by
  grind

/-! ## Section 2: the secant majorant and the coverage bound

Pointwise variables over a common denominator M > 0:
unpaid failure a_w = A / M, paid miss z_w = Z / M, L = L / M, r = R / M. -/

theorem secant_interior_cert (M A Z L R : Int) :
    M * (M * (L * L) - (2 * L * R - R * R) * Z - M * (A * A))
      = (M * L - R * Z - M * A) * (M * L - R * Z + M * A) + R * R * Z * (M - Z) := by
  grind

/-- If 0 <= a_w <= L - r z_w and 0 <= z_w <= 1 then
a_w^2 <= L^2 - (2 L r - r^2) z_w.  This is the secant bound with
K = 2 L r - r^2, the value of K when L >= r; the inequality itself needs no
comparison of L and r. -/
theorem secant_majorant_interior (M A Z L R : Int) (hM : 0 < M) (hA : 0 ≤ A)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ M) (hR : 0 ≤ R)
    (hfeas : M * A ≤ M * L - R * Z) :
    M * (A * A) ≤ M * (L * L) - (2 * L * R - R * R) * Z := by
  have hMA : 0 ≤ M * A := Int.mul_nonneg (by omega) hA
  have f1 : 0 ≤ M * L - R * Z - M * A := sub_nonneg_of_le' hfeas
  have f2 : 0 ≤ M * L - R * Z + M * A := by omega
  have t1 : 0 ≤ (M * L - R * Z - M * A) * (M * L - R * Z + M * A) := Int.mul_nonneg f1 f2
  have t2 : 0 ≤ R * R * Z * (M - Z) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hR hR) hZ0) (by omega)
  exact le_of_sub_nonneg'
    (nonneg_of_cert2 hM (by first | exact secant_interior_cert M A Z L R | grind) t1 t2)

theorem secant_truncated_cert (M A Z L R : Int) :
    M * (L * L * (M - Z) - M * (A * A))
      = (M * L - R * Z - M * A + (R - L) * Z) * (L * (M - Z) + M * A)
        + L * L * (M - Z) * Z := by
  grind

/-- Truncated case 0 <= L <= r (targets above 1 - j), where K = L^2:
if 0 <= a_w <= L - r z_w and 0 <= z_w <= 1 then a_w^2 <= L^2 (1 - z_w). -/
theorem secant_majorant_truncated (M A Z L R : Int) (hM : 0 < M) (hA : 0 ≤ A)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ M) (hL : 0 ≤ L) (hLR : L ≤ R)
    (hfeas : M * A ≤ M * L - R * Z) :
    M * (A * A) ≤ L * L * (M - Z) := by
  have hMA : 0 ≤ M * A := Int.mul_nonneg (by omega) hA
  have f1 : 0 ≤ M * L - R * Z - M * A := sub_nonneg_of_le' hfeas
  have hz : 0 ≤ (R - L) * Z := Int.mul_nonneg (by omega) hZ0
  have f1' : 0 ≤ M * L - R * Z - M * A + (R - L) * Z := Int.add_nonneg f1 hz
  have hl : 0 ≤ L * (M - Z) := Int.mul_nonneg hL (by omega)
  have f2 : 0 ≤ L * (M - Z) + M * A := Int.add_nonneg hl hMA
  have t1 : 0 ≤ (M * L - R * Z - M * A + (R - L) * Z) * (L * (M - Z) + M * A) :=
    Int.mul_nonneg f1' f2
  have t2 : 0 ≤ L * L * (M - Z) * Z :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hL hL) (by omega)) hZ0
  exact le_of_sub_nonneg'
    (nonneg_of_cert2 hM (by first | exact secant_truncated_cert M A Z L R | grind) t1 t2)

theorem coverage_cert (a N u q m k : Int) :
    m * (N * ((N - u) * (N - u)) - (N - q) * (N * N - 2 * a * u))
      = m * N * ((N - u) * (N - u)) - (m + k) * (N - q) * ((N - a) * (N - a))
        + (N - q) * (k * ((N - a) * (N - a)) - m * (2 * a * (N - u) - a * a)) := by
  grind

/-- With K = k / m, e = 1 - y = (N - q) / N, L = (N - u) / (N - a), r = a / (N - a):
if (1 + K) e <= L^2 and K >= 2 L r - r^2 and e >= 0 then
(1 - y) (1 - 2 j t) <= (1 - t)^2. -/
theorem coverage_bound (a N u q m k : Int) (hm : 0 < m) (hq : q ≤ N)
    (hK : m * (2 * a * (N - u) - a * a) ≤ k * ((N - a) * (N - a)))
    (hsec : (m + k) * (N - q) * ((N - a) * (N - a)) ≤ m * N * ((N - u) * (N - u))) :
    (N - q) * (N * N - 2 * a * u) ≤ N * ((N - u) * (N - u)) := by
  have t1 : 0 ≤ m * N * ((N - u) * (N - u)) - (m + k) * (N - q) * ((N - a) * (N - a)) :=
    sub_nonneg_of_le' hsec
  have t2 : 0 ≤ (N - q) * (k * ((N - a) * (N - a)) - m * (2 * a * (N - u) - a * a)) :=
    Int.mul_nonneg (by omega) (sub_nonneg_of_le' hK)
  exact le_of_sub_nonneg'
    (nonneg_of_cert2 hm (by first | exact coverage_cert a N u q m k | grind) t1 t2)

/-! ## Section 3: optimization over singleton success and target -/

theorem cert_low_target (a N u p q : Int) :
    (N * N - 2 * a * u) * (2 * a * (N * N - a * N - a * a) * (q - p) - N * (u - p) * (N * N - 3 * (a * a)))
      = (N * N - 2 * a * u) * ((N - 2 * a) * (N - a)) * (a * p - N * (u - p))
        + a * (2 * (N * N - a * N - a * a)) * (N * ((N - u) * (N - u)) - (N - q) * (N * N - 2 * a * u))
        + N * a * u * ((N - 2 * a) * (N - 2 * a)) * (N + a - 2 * u) := by
  grind

theorem cert_high_target (a N u p q : Int) :
    (N * N - 2 * a * u) * (2 * a * (N * N - a * N - a * a) * (q - p) - N * (u - p) * (N * N - 3 * (a * a)))
      = (N * N - 2 * a * u) * ((N - 2 * a) * (N + a)) * (a * (N - p) - N * (u - p))
        + a * (2 * (N * N - a * N - a * a)) * (N * ((N - u) * (N - u)) - (N - q) * (N * N - 2 * a * u))
        + N * N * a * (N - u) * (N - 2 * a) * (2 * u - N - a) := by
  grind

/-- Universal rare-purchase optimization.  For 0 < j < 1/2 and 0 <= t <= 1, if
t - x <= j x, t - x <= j (1 - x) and (1 - y) (1 - 2 j t) <= (1 - t)^2, then
(t - x) (1 - 3 j^2) <= 2 j (1 - j - j^2) (y - x).
The case split is on t <= (1 + j) / 2 versus t >= (1 + j) / 2. -/
theorem rare_purchase_optimization (a N u p q : Int)
    (ha : 0 < a) (h2 : 2 * a < N) (hu0 : 0 ≤ u) (hu1 : u ≤ N)
    (hx1 : N * (u - p) ≤ a * p)
    (hx2 : N * (u - p) ≤ a * (N - p))
    (hY : (N - q) * (N * N - 2 * a * u) ≤ N * ((N - u) * (N - u))) :
    N * (u - p) * (N * N - 3 * (a * a)) ≤ 2 * a * (N * N - a * N - a * a) * (q - p) := by
  have hP : 0 < N * N - 2 * a * u := one_sub_two_jt_pos a N u ha h2 hu1
  have hE : 0 < N * N - a * N - a * a := denom_E_pos a N ha h2
  have g1 : 0 ≤ a * p - N * (u - p) := sub_nonneg_of_le' hx1
  have g2 : 0 ≤ a * (N - p) - N * (u - p) := sub_nonneg_of_le' hx2
  have g3 : 0 ≤ N * ((N - u) * (N - u)) - (N - q) * (N * N - 2 * a * u) :=
    sub_nonneg_of_le' hY
  have t2 : 0 ≤ a * (2 * (N * N - a * N - a * a)) * (N * ((N - u) * (N - u)) - (N - q) * (N * N - 2 * a * u)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) g3
  by_cases hT : 2 * u ≤ N + a
  · have t1 : 0 ≤ (N * N - 2 * a * u) * ((N - 2 * a) * (N - a)) * (a * p - N * (u - p)) :=
      Int.mul_nonneg
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) g1
    have t3 : 0 ≤ N * a * u * ((N - 2 * a) * (N - 2 * a)) * (N + a - 2 * u) :=
      Int.mul_nonneg
        (Int.mul_nonneg
          (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hu0)
          (Int.mul_nonneg (by omega) (by omega)))
        (by omega)
    exact le_of_sub_nonneg'
      (nonneg_of_cert3 hP (by first | exact cert_low_target a N u p q | grind) t1 t2 t3)
  · have t1 : 0 ≤ (N * N - 2 * a * u) * ((N - 2 * a) * (N + a)) * (a * (N - p) - N * (u - p)) :=
      Int.mul_nonneg
        (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) g2
    have t3 : 0 ≤ N * N * a * (N - u) * (N - 2 * a) * (2 * u - N - a) :=
      Int.mul_nonneg
        (Int.mul_nonneg
          (Int.mul_nonneg
            (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
            (by omega))
          (by omega))
        (by omega)
    exact le_of_sub_nonneg'
      (nonneg_of_cert3 hP (by first | exact cert_high_target a N u p q | grind) t1 t2 t3)

/-- The source's regime 0 < j < 1/3: s = (t - x) / (y - x) <= F(j), cross-multiplied. -/
theorem rare_purchase_bound (a N u p q : Int)
    (ha : 0 < a) (h3 : 3 * a < N) (hu0 : 0 ≤ u) (hu1 : u ≤ N)
    (hx1 : N * (u - p) ≤ a * p)
    (hx2 : N * (u - p) ≤ a * (N - p))
    (hY : (N - q) * (N * N - 2 * a * u) ≤ N * ((N - u) * (N - u))) :
    N * (u - p) * (N * N - 3 * (a * a)) ≤ 2 * a * (N * N - a * N - a * a) * (q - p) :=
  rare_purchase_optimization a N u p q ha (by omega) hu0 hu1 hx1 hx2 hY

/-- At x = 1/2 and t = (1 + j) / 2 the slack of the optimized bound is exactly
proportional to the slack of the coverage bound: (1 - 2 j t) times the conclusion
slack equals 2 j (1 - j - j^2) times the hypothesis slack.  Hence equality holds
at y = Y(T) and the constant cannot be improved from these hypotheses. -/
theorem extremal_slack (a N u p q : Int) (hN : N = 2 * p) (ha : a = 2 * (u - p)) :
    (N * N - 2 * a * u) * (2 * a * (N * N - a * N - a * a) * (q - p) - N * (u - p) * (N * N - 3 * (a * a)))
      = a * (2 * (N * N - a * N - a * a)) * (N * ((N - u) * (N - u)) - (N - q) * (N * N - 2 * a * u)) := by
  subst hN
  subst ha
  grind

/-! ## Section 4: complementary bound j (2 - j) -/

theorem appending_cert_low (a N u p q : Int) :
    (N * N - a * p) * (a * (2 * N - a) * (q - p) - N * N * (u - p))
      = a * (2 * N - a) * ((q - p) * (N * N - a * p) - (N * u - a * p) * (N - p))
        + (N - a) * (N * (N - a) + a * p) * (a * p - N * (u - p))
        + N * (N - a) * a * p * (N - 2 * p) := by
  grind

theorem appending_cert_high (a N u p q : Int) :
    (N * N - a * p) * (a * (2 * N - a) * (q - p) - N * N * (u - p))
      = a * (2 * N - a) * ((q - p) * (N * N - a * p) - (N * u - a * p) * (N - p))
        + (N - a) * (N * (N - a) + a * p) * (a * (N - p) - N * (u - p))
        + (N - a) * a * (N - p) * (N - a) * (2 * p - N) := by
  grind

/-- For 0 < j <= 1 and 0 <= x < 1, if t - x <= j x, t - x <= j (1 - x) and the
appending inequality (t - j x) (1 - x) <= (y - x) (1 - j x) holds, then
t - x <= j (2 - j) (y - x).  The case split is on x <= 1/2 versus x >= 1/2. -/
theorem appending_optimization (a N u p q : Int)
    (ha : 0 < a) (haN : a ≤ N) (hp0 : 0 ≤ p) (hp1 : p < N)
    (hx1 : N * (u - p) ≤ a * p)
    (hx2 : N * (u - p) ≤ a * (N - p))
    (happ : (N * u - a * p) * (N - p) ≤ (q - p) * (N * N - a * p)) :
    N * N * (u - p) ≤ a * (2 * N - a) * (q - p) := by
  have hQ : 0 < N * N - a * p := by
    have e := split_Q a N p
    have p1 : 0 < N * (N - p) := Int.mul_pos (by omega) (by omega)
    have p2 : 0 ≤ (N - a) * p := Int.mul_nonneg (by omega) hp0
    omega
  have g1 : 0 ≤ a * p - N * (u - p) := sub_nonneg_of_le' hx1
  have g2 : 0 ≤ a * (N - p) - N * (u - p) := sub_nonneg_of_le' hx2
  have g4 : 0 ≤ (q - p) * (N * N - a * p) - (N * u - a * p) * (N - p) :=
    sub_nonneg_of_le' happ
  have c : 0 ≤ N * (N - a) + a * p :=
    Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) hp0)
  have t1 : 0 ≤ a * (2 * N - a) * ((q - p) * (N * N - a * p) - (N * u - a * p) * (N - p)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) g4
  by_cases hx : 2 * p ≤ N
  · have t2 : 0 ≤ (N - a) * (N * (N - a) + a * p) * (a * p - N * (u - p)) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) c) g1
    have t3 : 0 ≤ N * (N - a) * a * p * (N - 2 * p) :=
      Int.mul_nonneg
        (Int.mul_nonneg
          (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
          hp0)
        (by omega)
    exact le_of_sub_nonneg'
      (nonneg_of_cert3 hQ (by first | exact appending_cert_low a N u p q | grind) t1 t2 t3)
  · have t2 : 0 ≤ (N - a) * (N * (N - a) + a * p) * (a * (N - p) - N * (u - p)) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) c) g2
    have t3 : 0 ≤ (N - a) * a * (N - p) * (N - a) * (2 * p - N) :=
      Int.mul_nonneg
        (Int.mul_nonneg
          (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
          (by omega))
        (by omega)
    exact le_of_sub_nonneg'
      (nonneg_of_cert3 hQ (by first | exact appending_cert_high a N u p q | grind) t1 t2 t3)

/-! ## Sections 5 to 7: arithmetic used by the matching construction -/

/-- p h^2 + (1 - p) / 4 = p when p = 1 / (5 - 4 h^2) and h = hn / hd,
multiplied through by 4 (5 hd^2 - 4 hn^2) hd^2. -/
theorem mixture_identity (hn hd : Int) :
    4 * (hd * hd) * (hn * hn) + (5 * (hd * hd) - 4 * (hn * hn) - hd * hd) * (hd * hd)
      = 4 * (hd * hd) * (hd * hd) := by
  grind

/-- (1 - j) (1 - h) = (1 + j) / 2 for h = (1 - 3 j) / (2 (1 - j)): the A-state
success of the joint policy below one third, where c = 0. -/
theorem a_state_success (a N : Int) :
    (N - a) * (2 * (N - a) - (N - 3 * a)) * (2 * N) = (N + a) * (N * (2 * (N - a))) := by
  grind

theorem d_quarter_cert (a N : Int) :
    N * N - a * N - a * a - (N - a) * (N - a) = a * (N - 2 * a) := by
  grind

/-- d = (1 - j)^2 / (4 (1 - j - j^2)) <= 1/4 for 0 < j <= 1/2. -/
theorem d_le_quarter (a N : Int) (ha : 0 < a) (h2 : 2 * a ≤ N) :
    (N - a) * (N - a) ≤ N * N - a * N - a * a := by
  have hD : 0 ≤ a * (N - 2 * a) := Int.mul_nonneg (by omega) (by omega)
  exact le_of_sub_eq_nonneg (by first | exact d_quarter_cert a N | grind) hD

theorem x_pair_cert (n k : Int) :
    4 * n * (k * (k - 1)) - (4 * (k * k) * (n - 1) - n * n) = (n - 2 * k) * (n - 2 * k) := by
  grind

/-- Two distinct X actions with k of n rejected miss with probability
k (k - 1) / (n (n - 1)) >= (k / n)^2 - 1 / (4 (n - 1)), multiplied through by
4 n^2 (n - 1). -/
theorem x_pair_miss_bound (n k : Int) :
    4 * (k * k) * (n - 1) - n * n ≤ 4 * n * (k * (k - 1)) := by
  exact le_of_sub_eq_nonneg (by first | exact x_pair_cert n k | grind) (sq_nonneg_int (n - 2 * k))

end CompleteBinaryFrontier

/-!
# Finite policies and the universal upper bound

States W, actions A and an acceptability table acc.  No free observation is
modelled, which represents identical free observation laws.  A policy is a finite
lottery over deterministic plans, so private randomness is independent of the
state.  A paid plan asks an arbitrary noiseless binary question about the state.
Every inequality below is derived from explicit policies.  No minimax theorem and
no least favorable prior is used for the upper bound.  The final sections use explicit
finite priors only as certificates for lower bounds on purchase rates.
-/

namespace BinaryFrontierModel

/-! ## Model -/

/-- Indicator utility of an action in a state. -/
noncomputable def hit {W A : Type} (acc : W → A → Bool) (h : W) (a : A) : ℝ :=
  if acc h a then 1 else 0

/-- Nonnegative weights with total one. -/
def Lottery {I : Type} [Fintype I] (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Success at least v in every state without purchase. -/
def FreeGuarantee {W A : Type} (acc : W → A → Bool) (v : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (free : I → A),
    Lottery w ∧ ∀ h, v ≤ ∑ i, w i * hit acc h (free i)

/-- Success at least v in every state at full purchase. -/
def PaidGuarantee {W A : Type} (acc : W → A → Bool) (v : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (ask : I → W → Bool)
    (decode : I → Bool → A),
    Lottery w ∧ ∀ h, v ≤ ∑ i, w i * hit acc h (decode i (ask i h))

/-- An unrestricted joint policy with purchase probability q and success at
    least v in every state. -/
def JointGuarantee {W A : Type} (acc : W → A → Bool) (q v : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (buy : I → Bool) (ask : I → W → Bool)
    (free : I → A) (decode : I → Bool → A),
    Lottery w ∧ CalibrationDecision.mass w buy = q ∧
    ∀ h, v ≤ CalibrationDecision.success w buy ask free decode (hit acc h) h

/-- Refitting under question commitment.  The lottery lam over questions has a
    full-purchase decoder attaining y.  Both decoders may be refitted.  Purchase
    mass is dominated by question mass on every set of questions, which on a finite
    question set is the same as domination for each single question. -/
def RefitGuarantee {W A : Type} (acc : W → A → Bool) (y q v : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (buy : I → Bool) (ask : I → W → Bool)
    (free : I → A) (decode : I → Bool → A)
    (K : Type) (_ : Fintype K) (lam : K → ℝ) (full : K → W → Bool)
    (dec : K → Bool → A),
    Lottery w ∧ Lottery lam ∧
    (∀ h, y ≤ ∑ k, lam k * hit acc h (dec k (full k h))) ∧
    (∀ event : (W → Bool) → Bool,
      CalibrationDecision.mass w (fun i => buy i && event (ask i)) ≤
        CalibrationDecision.mass lam (fun k => event (full k))) ∧
    CalibrationDecision.mass w buy = q ∧
    ∀ h, v ≤ CalibrationDecision.success w buy ask free decode (hit acc h) h

/-- Both branches are separately minimax: the unpaid branch attains x and the
    paid branch attains y in every state. -/
def SeparateGuarantee {W A : Type} (acc : W → A → Bool) (x y q v : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (mu : I → ℝ) (free : I → A)
    (K : Type) (_ : Fintype K) (lam : K → ℝ) (ask : K → W → Bool)
    (dec : K → Bool → A),
    Lottery mu ∧ Lottery lam ∧
    (∀ h, x ≤ ∑ i, mu i * hit acc h (free i)) ∧
    (∀ h, y ≤ ∑ k, lam k * hit acc h (dec k (ask k h))) ∧
    0 ≤ q ∧ q ≤ 1 ∧
    ∀ h, v ≤ (1 - q) * (∑ i, mu i * hit acc h (free i)) +
      q * (∑ k, lam k * hit acc h (dec k (ask k h)))

/-- The value v is feasible and largest. -/
def GreatestValue (G : ℝ → Prop) (v : ℝ) : Prop :=
  G v ∧ ∀ r, G r → r ≤ v

/-- The rate q is feasible and smallest. -/
def LeastRate (G : ℝ → Prop) (q : ℝ) : Prop :=
  G q ∧ ∀ r, G r → q ≤ r

/-- The conjectured frontier. -/
noncomputable def frontier (j : ℝ) : ℝ :=
  if j < 1 / 3 then 2 * j * (1 - j - j * j) / (1 - 3 * j * j) else j * (2 - j)

/-! ## Real arithmetic helpers -/

theorem div_cancel_pos {a b : ℝ} (hb : 0 < b) : a / b * b = a := by
  have hne : b ≠ 0 := hb.ne'
  first
    | exact div_mul_cancel₀ a hne
    | rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    | simp [hne]

theorem ratio_le {a b c : ℝ} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  refine not_lt.mp (fun hlt => ?_)
  have k := mul_lt_mul_of_pos_right hlt hb
  rw [div_cancel_pos hb] at k
  exact absurd h (not_le.mpr k)

theorem ratio_le_ratio {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  refine ratio_le hb (not_lt.mp (fun hlt => ?_))
  have k := mul_lt_mul_of_pos_right hlt hd
  have e : c / d * b * d = c * b := by
    have f : c / d * d = c := div_cancel_pos hd
    rw [mul_right_comm, f]
  rw [e] at k
  exact absurd h (not_le.mpr k)

theorem real_cancel {P G : ℝ} (hP : 0 < P) (h : 0 ≤ P * G) : 0 ≤ G := by
  refine not_lt.mp (fun hG => ?_)
  have k := mul_neg_of_pos_of_neg hP hG
  exact absurd h (not_le.mpr k)

theorem exists_scale {m : ℝ} (hm : 0 < m) : ∃ c : ℝ, 0 ≤ c ∧ c * m = 1 :=
  ⟨1 / m, div_nonneg zero_le_one hm.le, div_cancel_pos hm⟩

theorem unscale {c m v x : ℝ} (hm : 0 < m) (hc : c * m = 1) (b : c * v ≤ x) :
    v ≤ m * x := by
  have b' := mul_le_mul_of_nonneg_left b hm.le
  have e : m * (c * v) = c * m * v := by first | linarith | grind
  rw [e, hc, one_mul] at b'
  exact b'

/-- Interior secant inequality for unnormalized branch failures. -/
theorem secant_low {X Z e q : ℝ} (X0 : 0 ≤ X) (Z0 : 0 ≤ Z) (Zq : Z ≤ q)
    (XZ : X + Z ≤ e) : X * X + (2 * e - q) * Z ≤ e * e := by
  have hX : X ≤ e - Z := by linarith
  have s := mul_self_le_mul_self X0 hX
  have m := mul_nonneg Z0 (sub_nonneg.mpr Zq)
  linarith [s, m]

/-- Truncated secant inequality for unnormalized branch failures. -/
theorem secant_high {X Z e : ℝ} (X0 : 0 ≤ X) (Z0 : 0 ≤ Z)
    (XZ : X + Z ≤ e) : X * X + e * Z ≤ e * e := by
  have hX : X ≤ e - Z := by linarith
  have hZ : 0 ≤ e - Z := by linarith
  have s := mul_self_le_mul_self X0 hX
  have m := mul_nonneg Z0 hZ
  linarith [s, m]

theorem append_scalar {X Y Z c e : ℝ} (X0 : 0 ≤ X) (Y1 : Y ≤ c) (c0 : 0 ≤ c)
    (XZ : X + Z ≤ e) : X * Y + c * Z ≤ c * e := by
  have a := mul_le_mul_of_nonneg_left Y1 X0
  have b := mul_le_mul_of_nonneg_left XZ c0
  linarith [a, b]

/-! ## Finite sums -/

theorem scale_sum {I : Type} [Fintype I] (c : ℝ) (w val : I → ℝ) :
    ∑ i, c * w i * val i = c * ∑ i, w i * val i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_assoc _ _ _

theorem miss_sum {I : Type} [Fintype I] (w val : I → ℝ) :
    ∑ i, w i * (1 - val i) = (∑ i, w i) - (∑ i, w i * val i) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  first | linarith | grind

theorem weighted_le {I : Type} [Fintype I] (w val : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hval : ∀ i, val i ≤ 1) : ∑ i, w i * val i ≤ ∑ i, w i := by
  apply Finset.sum_le_sum
  intro i _
  have a := mul_le_mul_of_nonneg_left (hval i) (hw i)
  linarith

/-- Two nonnegative weight families combine to a nonnegative family. -/
theorem elim_nonneg {I K : Type} (f : I → ℝ) (g : K → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ k, 0 ≤ g k) (s : Sum I K) : 0 ≤ Sum.elim f g s := by
  cases s
  · first | exact hf _ | simp [hf]
  · first | exact hg _ | simp [hg]

/-- Independent draws: a product of weighted sums is a sum over pairs. -/
theorem product_sum {I J : Type} [Fintype I] [Fintype J] (f : I → ℝ) (g : J → ℝ) :
    ∑ s : I × J, f s.1 * g s.2 = (∑ i, f i) * (∑ j, g j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  show ∑ j, f i * g j = f i * ∑ j, g j
  rw [Finset.mul_sum]

/-! ## Indicator utilities and lists of two actions -/

theorem hit_nonneg {W A : Type} (acc : W → A → Bool) (h : W) (a : A) :
    0 ≤ hit acc h a := by
  cases hh : acc h a <;> simp [hit, hh]

theorem hit_le_one {W A : Type} (acc : W → A → Bool) (h : W) (a : A) :
    hit acc h a ≤ 1 := by
  cases hh : acc h a <;> simp [hit, hh]

/-- The coverage question for a list of two actions attains its coverage. -/
theorem pair_hit {W A : Type} (acc : W → A → Bool) (h : W) (a b : A) :
    hit acc h (if acc h b then b else a) =
      1 - (1 - hit acc h a) * (1 - hit acc h b) := by
  cases ha : acc h a <;> cases hb : acc h b <;> simp [hit, ha, hb]

/-- A binary paid plan misses at least as often as the list of its two actions. -/
theorem list_miss_le {W A : Type} (acc : W → A → Bool) (h : W) (d : Bool → A)
    (r : Bool) :
    (1 - hit acc h (d false)) * (1 - hit acc h (d true)) ≤ 1 - hit acc h (d r) := by
  have a0 := hit_nonneg acc h (d false)
  have a1 := hit_le_one acc h (d false)
  have b0 := hit_nonneg acc h (d true)
  have b1 := hit_le_one acc h (d true)
  cases r
  · linarith [mul_nonneg (sub_nonneg.mpr a1) b0]
  · linarith [mul_nonneg a0 (sub_nonneg.mpr b1)]

theorem hit_le_add {W A : Type} (acc : W → A → Bool) (h : W) (d : Bool → A)
    (r : Bool) : hit acc h (d r) ≤ hit acc h (d false) + hit acc h (d true) := by
  have a0 := hit_nonneg acc h (d false)
  have b0 := hit_nonneg acc h (d true)
  cases r <;> linarith

/-! ## Unnormalized lotteries against the optimal values -/

theorem free_scaled {W A I : Type} [hI : Fintype I] (acc : W → A → Bool) {x : ℝ}
    (hx : ∀ r, FreeGuarantee acc r → r ≤ x) (w : I → ℝ) (free : I → A) (m v : ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = m) (hm : 0 < m)
    (hv : ∀ h, v ≤ ∑ i, w i * hit acc h (free i)) : v ≤ m * x := by
  obtain ⟨c, hc0, hc⟩ := exists_scale hm
  have g : FreeGuarantee acc (c * v) := by
    refine ⟨I, hI, fun i => c * w i, free,
      ⟨fun i => mul_nonneg hc0 (hw i), ?_⟩, ?_⟩
    · show ∑ i, c * w i = 1
      rw [← Finset.mul_sum, total, hc]
    · intro h
      have s := scale_sum c w (fun i => hit acc h (free i))
      exact le_trans (mul_le_mul_of_nonneg_left (hv h) hc0) (le_of_eq s.symm)
  exact unscale hm hc (hx _ g)

/-- A weighted family of two-action lists is a full-purchase policy after
    normalization, so its miss mass is at least (1 - y) times its total mass. -/
theorem paid_scaled {W A I : Type} [hI : Fintype I] (acc : W → A → Bool) {y : ℝ}
    (hy : ∀ r, PaidGuarantee acc r → r ≤ y) (w : I → ℝ) (fst snd : I → A) (m e : ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = m) (hm : 0 < m)
    (he : ∀ h, ∑ i, w i * ((1 - hit acc h (fst i)) * (1 - hit acc h (snd i))) ≤ e) :
    (1 - y) * m ≤ e := by
  obtain ⟨c, hc0, hc⟩ := exists_scale hm
  have g : PaidGuarantee acc (c * (m - e)) := by
    refine ⟨I, hI, fun i => c * w i, fun i h => acc h (snd i),
      fun i r => if r then snd i else fst i,
      ⟨fun i => mul_nonneg hc0 (hw i), ?_⟩, ?_⟩
    · show ∑ i, c * w i = 1
      rw [← Finset.mul_sum, total, hc]
    · intro h
      show c * (m - e) ≤
        ∑ i, c * w i * hit acc h (if acc h (snd i) then snd i else fst i)
      have s := scale_sum c w
        (fun i => hit acc h (if acc h (snd i) then snd i else fst i))
      have k : ∑ i, w i * hit acc h (if acc h (snd i) then snd i else fst i) =
          m - ∑ i, w i * ((1 - hit acc h (fst i)) * (1 - hit acc h (snd i))) := by
        rw [← total, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [pair_hit acc h (fst i) (snd i)]
        first | linarith | grind
      have l : m - e ≤
          ∑ i, w i * hit acc h (if acc h (snd i) then snd i else fst i) := by
        rw [k]
        linarith [he h]
      exact le_trans (mul_le_mul_of_nonneg_left l hc0) (le_of_eq s.symm)
  have b := unscale hm hc (hy _ g)
  linarith

/-- Mix independent pairs drawn from two singleton families with k times the
    original paid family.  The pairs are independent product draws. -/
theorem product_coverage {W A I J : Type} [Fintype I] [Fintype J]
    (acc : W → A → Bool) {y : ℝ} (hy : ∀ r, PaidGuarantee acc r → r ≤ y)
    (u p : I → ℝ) (v : J → ℝ) (ask : I → W → Bool) (free : I → A)
    (decode : I → Bool → A) (alt : J → A) (b c q k e : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i)
    (tu : ∑ i, u i = b) (tp : ∑ i, p i = q) (tv : ∑ i, v i = c)
    (hk : 0 ≤ k) (hm : 0 < b * c + k * q)
    (he : ∀ h, (∑ i, u i * (1 - hit acc h (free i))) *
        (∑ i, v i * (1 - hit acc h (alt i))) +
        k * (∑ i, p i * (1 - hit acc h (decode i (ask i h)))) ≤ e) :
    (1 - y) * (b * c + k * q) ≤ e := by
  refine paid_scaled (I := Sum (I × J) I) acc hy
    (Sum.elim (fun s : I × J => u s.1 * v s.2) (fun i : I => k * p i))
    (Sum.elim (fun s : I × J => free s.1) (fun i : I => decode i false))
    (Sum.elim (fun s : I × J => alt s.2) (fun i : I => decode i true))
    (b * c + k * q) e ?_ ?_ hm ?_
  · intro s
    refine elim_nonneg _ _ ?_ ?_ s
    · intro s
      show 0 ≤ u s.1 * v s.2
      exact mul_nonneg (hu s.1) (hv s.2)
    · intro i
      show 0 ≤ k * p i
      exact mul_nonneg hk (hp i)
  · rw [Fintype.sum_sum_type]
    show (∑ s : I × J, u s.1 * v s.2) + (∑ i : I, k * p i) = b * c + k * q
    rw [product_sum u v, tu, tv, ← tp, Finset.mul_sum]
  · intro h
    rw [Fintype.sum_sum_type]
    show (∑ s : I × J, u s.1 * v s.2 *
        ((1 - hit acc h (free s.1)) * (1 - hit acc h (alt s.2)))) +
      (∑ i : I, k * p i *
        ((1 - hit acc h (decode i false)) * (1 - hit acc h (decode i true)))) ≤ e
    have e1 : (∑ s : I × J, u s.1 * v s.2 *
        ((1 - hit acc h (free s.1)) * (1 - hit acc h (alt s.2)))) =
        (∑ i, u i * (1 - hit acc h (free i))) *
          (∑ i, v i * (1 - hit acc h (alt i))) := by
      have t := product_sum (fun i => u i * (1 - hit acc h (free i)))
        (fun j => v j * (1 - hit acc h (alt j)))
      refine Eq.trans ?_ t
      apply Finset.sum_congr rfl
      intro s _
      show u s.1 * v s.2 * ((1 - hit acc h (free s.1)) * (1 - hit acc h (alt s.2))) =
        (u s.1 * (1 - hit acc h (free s.1))) * (v s.2 * (1 - hit acc h (alt s.2)))
      first | exact mul_mul_mul_comm _ _ _ _ | linarith | grind
    have e2 : (∑ i : I, k * p i *
        ((1 - hit acc h (decode i false)) * (1 - hit acc h (decode i true)))) ≤
        k * (∑ i, p i * (1 - hit acc h (decode i (ask i h)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have l := mul_le_mul_of_nonneg_left (list_miss_le acc h (decode i) (ask i h))
        (mul_nonneg hk (hp i))
      exact le_trans l (le_of_eq (mul_assoc _ _ _))
    exact le_trans (add_le_add (le_of_eq e1) e2) (he h)

/-! ## Decomposition of a joint policy -/

theorem joint_split {W A : Type} {acc : W → A → Bool} {q v : ℝ}
    (hJ : JointGuarantee acc q v) :
    ∃ (I : Type) (_ : Fintype I) (u p : I → ℝ) (ask : I → W → Bool) (free : I → A)
      (decode : I → Bool → A),
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, u i = 1 - q ∧ ∑ i, p i = q ∧
      ∀ h, v ≤ (∑ i, u i * hit acc h (free i)) +
        (∑ i, p i * hit acc h (decode i (ask i h))) := by
  obtain ⟨I, hI, w, buy, ask, free, decode, ⟨hw, total⟩, hq, hv⟩ := hJ
  have hq' : ∑ i, (if buy i then w i else (0 : ℝ)) = q := hq
  refine ⟨I, hI, fun i => if buy i then (0 : ℝ) else w i,
    fun i => if buy i then w i else (0 : ℝ), ask, free, decode, ?_, ?_, ?_, hq', ?_⟩
  · intro i
    show 0 ≤ if buy i then (0 : ℝ) else w i
    cases hb : buy i <;> simp [hw i]
  · intro i
    show 0 ≤ if buy i then w i else (0 : ℝ)
    cases hb : buy i <;> simp [hw i]
  · show ∑ i, (if buy i then (0 : ℝ) else w i) = 1 - q
    have e : (∑ i, (if buy i then (0 : ℝ) else w i)) +
        (∑ i, (if buy i then w i else (0 : ℝ))) = ∑ i, w i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases hb : buy i <;> simp
    linarith
  · intro h
    have e := hv h
    rw [CalibrationDecision.split_success] at e
    exact e

theorem joint_rate_range {W A : Type} {acc : W → A → Bool} {q v : ℝ}
    (hJ : JointGuarantee acc q v) : 0 ≤ q ∧ q ≤ 1 := by
  obtain ⟨I, hI, u, p, ask, free, decode, hu, hp, tu, tp, _⟩ := joint_split hJ
  have a : 0 ≤ ∑ i, u i := Finset.sum_nonneg (fun i _ => hu i)
  have b : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => hp i)
  rw [tu] at a
  rw [tp] at b
  constructor <;> linarith

/-- Unnormalized branch failures of a joint policy in each state. -/
theorem joint_misses {W A : Type} {acc : W → A → Bool} {q t : ℝ}
    (hJ : JointGuarantee acc q t) :
    ∃ (I : Type) (_ : Fintype I) (u p : I → ℝ) (ask : I → W → Bool) (free : I → A)
      (decode : I → Bool → A),
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, u i = 1 - q ∧ ∑ i, p i = q ∧
      ∀ h, 0 ≤ (∑ i, u i * (1 - hit acc h (free i))) ∧
        0 ≤ (∑ i, p i * (1 - hit acc h (decode i (ask i h)))) ∧
        (∑ i, p i * (1 - hit acc h (decode i (ask i h)))) ≤ q ∧
        (∑ i, u i * (1 - hit acc h (free i))) +
          (∑ i, p i * (1 - hit acc h (decode i (ask i h)))) ≤ 1 - t := by
  obtain ⟨I, hI, u, p, ask, free, decode, hu, hp, tu, tp, hs⟩ := joint_split hJ
  refine ⟨I, hI, u, p, ask, free, decode, hu, hp, tu, tp, ?_⟩
  intro h
  have e1 : (∑ i, u i * (1 - hit acc h (free i))) =
      (∑ i, u i) - (∑ i, u i * hit acc h (free i)) :=
    miss_sum u (fun i => hit acc h (free i))
  have e2 : (∑ i, p i * (1 - hit acc h (decode i (ask i h)))) =
      (∑ i, p i) - (∑ i, p i * hit acc h (decode i (ask i h))) :=
    miss_sum p (fun i => hit acc h (decode i (ask i h)))
  have n1 : (∑ i, u i * hit acc h (free i)) ≤ ∑ i, u i :=
    weighted_le u (fun i => hit acc h (free i)) hu (fun i => hit_le_one acc h (free i))
  have n2 : (∑ i, p i * hit acc h (decode i (ask i h))) ≤ ∑ i, p i :=
    weighted_le p (fun i => hit acc h (decode i (ask i h))) hp
      (fun i => hit_le_one acc h (decode i (ask i h)))
  have n3 : 0 ≤ (∑ i, p i * hit acc h (decode i (ask i h))) :=
    Finset.sum_nonneg
      (fun i _ => mul_nonneg (hp i) (hit_nonneg acc h (decode i (ask i h))))
  have s := hs h
  rw [e1, e2, tu, tp]
  rw [tu] at n1
  rw [tp] at n2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## The four structural inequalities, derived from policies -/

/-- Play both paid endpoints as singletons: t <= (1 + q) x. -/
theorem singleton_double_bound {W A : Type} (acc : W → A → Bool) {x q t : ℝ}
    (hx : ∀ r, FreeGuarantee acc r → r ≤ x) (hJ : JointGuarantee acc q t) :
    t - x ≤ q * x := by
  obtain ⟨hq0, hq1⟩ := joint_rate_range hJ
  obtain ⟨I, hI, u, p, ask, free, decode, hu, hp, tu, tp, hs⟩ := joint_split hJ
  have r : t ≤ ((1 - q) + (q + q)) * x := by
    refine free_scaled (I := Sum I (Sum I I)) acc hx
      (Sum.elim u (Sum.elim p p))
      (Sum.elim free
        (Sum.elim (fun i : I => decode i false) (fun i : I => decode i true)))
      ((1 - q) + (q + q)) t ?_ ?_ ?_ ?_
    · intro s
      exact elim_nonneg u (Sum.elim p p) hu (elim_nonneg p p hp hp) s
    · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      show (∑ i, u i) + ((∑ i, p i) + (∑ i, p i)) = (1 - q) + (q + q)
      rw [tu, tp]
    · linarith
    · intro h
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      show t ≤ (∑ i, u i * hit acc h (free i)) +
        ((∑ i, p i * hit acc h (decode i false)) +
          (∑ i, p i * hit acc h (decode i true)))
      have l : (∑ i, p i * hit acc h (decode i (ask i h))) ≤
          (∑ i, p i * hit acc h (decode i false)) +
            (∑ i, p i * hit acc h (decode i true)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have a := mul_le_mul_of_nonneg_left
          (hit_le_add acc h (decode i) (ask i h)) (hp i)
        exact le_trans a (le_of_eq (mul_add _ _ _))
      linarith [hs h]
  linarith

/-- Bound paid success by one: t - q <= (1 - q) x. -/
theorem singleton_paid_bound {W A : Type} (acc : W → A → Bool) {x q t : ℝ}
    (hx : ∀ r, FreeGuarantee acc r → r ≤ x) (ht1 : t ≤ 1)
    (hJ : JointGuarantee acc q t) : t - x ≤ q * (1 - x) := by
  obtain ⟨hq0, hq1⟩ := joint_rate_range hJ
  obtain ⟨I, hI, u, p, ask, free, decode, hu, hp, tu, tp, hs⟩ := joint_split hJ
  by_cases hlt : q < 1
  · have r : t - q ≤ (1 - q) * x := by
      apply free_scaled acc hx u free (1 - q) (t - q) hu tu (sub_pos.mpr hlt)
      intro h
      have n : (∑ i, p i * hit acc h (decode i (ask i h))) ≤ ∑ i, p i :=
        weighted_le p (fun i => hit acc h (decode i (ask i h))) hp
          (fun i => hit_le_one acc h (decode i (ask i h)))
      rw [tp] at n
      linarith [hs h]
    linarith
  · have e : q = 1 := le_antisymm hq1 (not_lt.mp hlt)
    rw [e]
    linarith

/-- The coverage inequality of the rare-purchase regime, derived from a joint
    policy by independent duplication of its unpaid lottery and the secant bound. -/
theorem coverage_from_joint {W A : Type} (acc : W → A → Bool) {y q t : ℝ}
    (hy : ∀ r, PaidGuarantee acc r → r ≤ y) (hy1 : y ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (ht1 : t ≤ 1) (hJ : JointGuarantee acc q t) :
    (1 - y) * (1 - 2 * q * t) ≤ (1 - t) * (1 - t) := by
  obtain ⟨I, hI, u, p, ask, free, decode, hu, hp, tu, tp, hs⟩ := joint_misses hJ
  have b0 : 0 < 1 - q := sub_pos.mpr hq1
  have e0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  by_cases hcase : q ≤ 1 - t
  · have k0 : 0 ≤ 2 * (1 - t) - q := by linarith
    have cov := product_coverage acc hy u p u ask free decode free (1 - q) (1 - q) q
      (2 * (1 - t) - q) ((1 - t) * (1 - t)) hu hp hu tu tp tu k0
      (add_pos_of_pos_of_nonneg (mul_pos b0 b0) (mul_nonneg k0 hq0))
      (fun h => secant_low (hs h).1 (hs h).2.1 (hs h).2.2.1 (hs h).2.2.2)
    have r : (1 - y) * (1 - 2 * q * t) =
        (1 - y) * ((1 - q) * (1 - q) + (2 * (1 - t) - q) * q) := by
      first | linarith | grind
    rw [r]
    exact cov
  · have hlt : 1 - t < q := not_le.mp hcase
    have cov := product_coverage acc hy u p u ask free decode free (1 - q) (1 - q) q
      (1 - t) ((1 - t) * (1 - t)) hu hp hu tu tp tu e0
      (add_pos_of_pos_of_nonneg (mul_pos b0 b0) (mul_nonneg e0 hq0))
      (fun h => secant_high (hs h).1 (hs h).2.1 (hs h).2.2.2)
    have g : 0 ≤ (1 - y) * (q * (q - (1 - t))) :=
      mul_nonneg (sub_nonneg.mpr hy1) (mul_nonneg hq0 (sub_nonneg.mpr hlt.le))
    have r : (1 - y) * (1 - 2 * q * t) =
        (1 - y) * ((1 - q) * (1 - q) + (1 - t) * q) -
          (1 - y) * (q * (q - (1 - t))) := by
      first | linarith | grind
    rw [r]
    linarith

/-- The appending inequality, derived by pairing the unpaid lottery with an
    independent optimal singleton. -/
theorem appending_from_joint {W A : Type} (acc : W → A → Bool) {x y q t : ℝ}
    (hfree : FreeGuarantee acc x) (hy : ∀ r, PaidGuarantee acc r → r ≤ y)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hq1 : q ≤ 1)
    (hJ : JointGuarantee acc q t) :
    (1 - y) * (1 - q * x) ≤ (1 - x) * (1 - t) := by
  obtain ⟨I, hI, u, p, ask, free, decode, hu, hp, tu, tp, hs⟩ := joint_misses hJ
  obtain ⟨K, hK, nu, alt, ⟨hnu, tnu⟩, halt⟩ := hfree
  have c0 : 0 < 1 - x := sub_pos.mpr hx1
  have hm : 0 < (1 - q) * 1 + (1 - x) * q := by
    linarith [mul_nonneg (sub_nonneg.mpr hq1) hx0]
  have cond : ∀ h, (∑ i, u i * (1 - hit acc h (free i))) *
      (∑ i, nu i * (1 - hit acc h (alt i))) +
      (1 - x) * (∑ i, p i * (1 - hit acc h (decode i (ask i h)))) ≤
        (1 - x) * (1 - t) := by
    intro h
    have e1 : (∑ i, nu i * (1 - hit acc h (alt i))) =
        (∑ i, nu i) - (∑ i, nu i * hit acc h (alt i)) :=
      miss_sum nu (fun i => hit acc h (alt i))
    have Y1 : (∑ i, nu i * (1 - hit acc h (alt i))) ≤ 1 - x := by
      rw [e1, tnu]
      linarith [halt h]
    exact append_scalar (hs h).1 Y1 c0.le (hs h).2.2.2
  have cov := product_coverage acc hy u p nu ask free decode alt (1 - q) 1 q
    (1 - x) ((1 - x) * (1 - t)) hu hp hnu tu tp tnu c0.le hm cond
  have r : (1 - y) * (1 - q * x) = (1 - y) * ((1 - q) * 1 + (1 - x) * q) := by
    first | linarith | grind
  rw [r]
  exact cov

/-! ## Optimization over the reals -/

theorem real_low_cert (j t x y : ℝ) :
    (1 - 2 * j * t) *
      (2 * j * (1 - j - j * j) * (y - x) - (t - x) * (1 - 3 * j * j)) =
      (1 - 2 * j * t) * ((1 - 2 * j) * (1 - j)) * (j * x - (t - x)) +
      j * (2 * (1 - j - j * j)) *
        ((1 - t) * (1 - t) - (1 - y) * (1 - 2 * j * t)) +
      j * t * ((1 - 2 * j) * (1 - 2 * j)) * (1 + j - 2 * t) := by
  first | linarith | grind

theorem real_high_cert (j t x y : ℝ) :
    (1 - 2 * j * t) *
      (2 * j * (1 - j - j * j) * (y - x) - (t - x) * (1 - 3 * j * j)) =
      (1 - 2 * j * t) * ((1 - 2 * j) * (1 + j)) * (j * (1 - x) - (t - x)) +
      j * (2 * (1 - j - j * j)) *
        ((1 - t) * (1 - t) - (1 - y) * (1 - 2 * j * t)) +
      j * (1 - t) * (1 - 2 * j) * (2 * t - 1 - j) := by
  first | linarith | grind

theorem real_append_low_cert (j t x y : ℝ) :
    (1 - j * x) * (j * (2 - j) * (y - x) - (t - x)) =
      j * (2 - j) * ((1 - x) * (1 - t) - (1 - y) * (1 - j * x)) +
      (1 - j) * ((1 - j) + j * x) * (j * x - (t - x)) +
      (1 - j) * j * x * (1 - 2 * x) := by
  first | linarith | grind

theorem real_append_high_cert (j t x y : ℝ) :
    (1 - j * x) * (j * (2 - j) * (y - x) - (t - x)) =
      j * (2 - j) * ((1 - x) * (1 - t) - (1 - y) * (1 - j * x)) +
      (1 - j) * ((1 - j) + j * x) * (j * (1 - x) - (t - x)) +
      (1 - j) * j * (1 - x) * (1 - j) * (2 * x - 1) := by
  first | linarith | grind

/-- Real form of the rare-purchase optimization, with the same certificates as the
    integer statement at common denominator one. -/
theorem real_rare_optimization {j t x y : ℝ} (hj0 : 0 < j) (hj : j < 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx1 : t - x ≤ j * x) (hx2 : t - x ≤ j * (1 - x))
    (hY : (1 - y) * (1 - 2 * j * t) ≤ (1 - t) * (1 - t)) :
    (t - x) * (1 - 3 * j * j) ≤ 2 * j * (1 - j - j * j) * (y - x) := by
  have a1 : 0 < 1 - 2 * j := by linarith
  have a2 : 0 ≤ 1 - j := by linarith
  have a3 : 0 ≤ 1 + j := by linarith
  have a4 : 0 ≤ 1 - t := by linarith
  have hP : 0 < 1 - 2 * j * t := by
    linarith [mul_nonneg hj0.le a4]
  have hE : 0 < 1 - j - j * j := by
    linarith [mul_pos hj0 a1]
  have hE2 : 0 ≤ 2 * (1 - j - j * j) := by linarith
  have g1 : 0 ≤ j * x - (t - x) := sub_nonneg.mpr hx1
  have g2 : 0 ≤ j * (1 - x) - (t - x) := sub_nonneg.mpr hx2
  have g3 : 0 ≤ (1 - t) * (1 - t) - (1 - y) * (1 - 2 * j * t) := sub_nonneg.mpr hY
  have t2 : 0 ≤ j * (2 * (1 - j - j * j)) *
      ((1 - t) * (1 - t) - (1 - y) * (1 - 2 * j * t)) :=
    mul_nonneg (mul_nonneg hj0.le hE2) g3
  have main : 0 ≤ 2 * j * (1 - j - j * j) * (y - x) - (t - x) * (1 - 3 * j * j) := by
    apply real_cancel hP
    by_cases hT : 2 * t ≤ 1 + j
    · have b1 : 0 ≤ 1 + j - 2 * t := by linarith
      have t1 : 0 ≤ (1 - 2 * j * t) * ((1 - 2 * j) * (1 - j)) * (j * x - (t - x)) :=
        mul_nonneg (mul_nonneg hP.le (mul_nonneg a1.le a2)) g1
      have t3 : 0 ≤ j * t * ((1 - 2 * j) * (1 - 2 * j)) * (1 + j - 2 * t) :=
        mul_nonneg (mul_nonneg (mul_nonneg hj0.le ht0) (mul_nonneg a1.le a1.le)) b1
      have cert : (1 - 2 * j * t) *
          (2 * j * (1 - j - j * j) * (y - x) - (t - x) * (1 - 3 * j * j)) =
          (1 - 2 * j * t) * ((1 - 2 * j) * (1 - j)) * (j * x - (t - x)) +
          j * (2 * (1 - j - j * j)) *
            ((1 - t) * (1 - t) - (1 - y) * (1 - 2 * j * t)) +
          j * t * ((1 - 2 * j) * (1 - 2 * j)) * (1 + j - 2 * t) := by
        first | exact real_low_cert j t x y | linarith | grind
      rw [cert]
      exact add_nonneg (add_nonneg t1 t2) t3
    · have hT' : 1 + j < 2 * t := not_le.mp hT
      have b1 : 0 ≤ 2 * t - 1 - j := by linarith
      have t1 : 0 ≤ (1 - 2 * j * t) * ((1 - 2 * j) * (1 + j)) *
          (j * (1 - x) - (t - x)) :=
        mul_nonneg (mul_nonneg hP.le (mul_nonneg a1.le a3)) g2
      have t3 : 0 ≤ j * (1 - t) * (1 - 2 * j) * (2 * t - 1 - j) :=
        mul_nonneg (mul_nonneg (mul_nonneg hj0.le a4) a1.le) b1
      have cert : (1 - 2 * j * t) *
          (2 * j * (1 - j - j * j) * (y - x) - (t - x) * (1 - 3 * j * j)) =
          (1 - 2 * j * t) * ((1 - 2 * j) * (1 + j)) * (j * (1 - x) - (t - x)) +
          j * (2 * (1 - j - j * j)) *
            ((1 - t) * (1 - t) - (1 - y) * (1 - 2 * j * t)) +
          j * (1 - t) * (1 - 2 * j) * (2 * t - 1 - j) := by
        first | exact real_high_cert j t x y | linarith | grind
      rw [cert]
      exact add_nonneg (add_nonneg t1 t2) t3
  exact sub_nonneg.mp main

/-- Real form of the complementary optimization. -/
theorem real_appending_optimization {j t x y : ℝ} (hj0 : 0 < j) (hj1 : j ≤ 1)
    (hx0 : 0 ≤ x) (hxl : x < 1) (hx1 : t - x ≤ j * x) (hx2 : t - x ≤ j * (1 - x))
    (happ : (1 - y) * (1 - j * x) ≤ (1 - x) * (1 - t)) :
    t - x ≤ j * (2 - j) * (y - x) := by
  have a1 : 0 ≤ 1 - j := by linarith
  have a2 : 0 ≤ 2 - j := by linarith
  have a3 : 0 ≤ 1 - x := by linarith
  have hQ : 0 < 1 - j * x := by
    linarith [mul_nonneg hx0 a1]
  have c : 0 ≤ (1 - j) + j * x := add_nonneg a1 (mul_nonneg hj0.le hx0)
  have g1 : 0 ≤ j * x - (t - x) := sub_nonneg.mpr hx1
  have g2 : 0 ≤ j * (1 - x) - (t - x) := sub_nonneg.mpr hx2
  have g3 : 0 ≤ (1 - x) * (1 - t) - (1 - y) * (1 - j * x) := sub_nonneg.mpr happ
  have t1 : 0 ≤ j * (2 - j) * ((1 - x) * (1 - t) - (1 - y) * (1 - j * x)) :=
    mul_nonneg (mul_nonneg hj0.le a2) g3
  have main : 0 ≤ j * (2 - j) * (y - x) - (t - x) := by
    apply real_cancel hQ
    by_cases hx : 2 * x ≤ 1
    · have b1 : 0 ≤ 1 - 2 * x := by linarith
      have t2 : 0 ≤ (1 - j) * ((1 - j) + j * x) * (j * x - (t - x)) :=
        mul_nonneg (mul_nonneg a1 c) g1
      have t3 : 0 ≤ (1 - j) * j * x * (1 - 2 * x) :=
        mul_nonneg (mul_nonneg (mul_nonneg a1 hj0.le) hx0) b1
      have cert : (1 - j * x) * (j * (2 - j) * (y - x) - (t - x)) =
          j * (2 - j) * ((1 - x) * (1 - t) - (1 - y) * (1 - j * x)) +
          (1 - j) * ((1 - j) + j * x) * (j * x - (t - x)) +
          (1 - j) * j * x * (1 - 2 * x) := by
        first | exact real_append_low_cert j t x y | linarith | grind
      rw [cert]
      exact add_nonneg (add_nonneg t1 t2) t3
    · have hx' : 1 < 2 * x := not_le.mp hx
      have b1 : 0 ≤ 2 * x - 1 := by linarith
      have t2 : 0 ≤ (1 - j) * ((1 - j) + j * x) * (j * (1 - x) - (t - x)) :=
        mul_nonneg (mul_nonneg a1 c) g2
      have t3 : 0 ≤ (1 - j) * j * (1 - x) * (1 - j) * (2 * x - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1 hj0.le) a3) a1) b1
      have cert : (1 - j * x) * (j * (2 - j) * (y - x) - (t - x)) =
          j * (2 - j) * ((1 - x) * (1 - t) - (1 - y) * (1 - j * x)) +
          (1 - j) * ((1 - j) + j * x) * (j * (1 - x) - (t - x)) +
          (1 - j) * j * (1 - x) * (1 - j) * (2 * x - 1) := by
        first | exact real_append_high_cert j t x y | linarith | grind
      rw [cert]
      exact add_nonneg (add_nonneg t1 t2) t3
  exact sub_nonneg.mp main

/-! ## The frontier in its original form j / (1 - 2 d) -/

theorem excess_pos {j h : ℝ} (hj0 : 0 < j) (hj : j < 1 / 3)
    (hh : h * (2 * (1 - j)) = 1 - 3 * j) : 0 < 5 - 4 * h * h := by
  refine not_le.mp (fun hn => ?_)
  have a : 0 ≤ 1 - j := by linarith
  have hj3 : 0 < 1 - 3 * j := by linarith
  have hE : 0 < 1 - j - j * j := by
    linarith [mul_pos hj0 hj3]
  have k : (1 - j) * (1 - j) * (5 - 4 * h * h) =
      5 * ((1 - j) * (1 - j)) - (h * (2 * (1 - j))) * (h * (2 * (1 - j))) := by
    first | linarith | grind
  rw [hh] at k
  have n := mul_nonneg (mul_nonneg a a) (neg_nonneg.mpr hn)
  linarith [n, k, hE]

theorem frontier_cleared {j h d : ℝ} (hj0 : 0 < j) (hj : j < 1 / 3)
    (hh : h * (2 * (1 - j)) = 1 - 3 * j) (hd : d * (5 - 4 * h * h) = 1) :
    frontier j = j / (1 - 2 * d) := by
  have hj3 : 0 < 1 - 3 * j := by linarith
  have hE : 0 < 1 - j - j * j := by
    linarith [mul_pos hj0 hj3]
  have hD : 0 < 1 - 3 * j * j := by
    linarith [mul_pos hj0 hj3]
  have k : (1 - j) * (1 - j) * (d * (5 - 4 * h * h)) =
      d * (5 * ((1 - j) * (1 - j)) -
        (h * (2 * (1 - j))) * (h * (2 * (1 - j)))) := by
    first | linarith | grind
  rw [hd, hh] at k
  have k2 : (1 - 2 * d) * (2 * (1 - j - j * j)) = 1 - 3 * j * j := by
    linarith
  have hpos : 0 < 1 - 2 * d := by
    refine not_le.mp (fun hn => ?_)
    have hE2 : 0 ≤ 2 * (1 - j - j * j) := by linarith
    have n := mul_nonneg (neg_nonneg.mpr hn) hE2
    linarith [n, k2, hD]
  have k3 : 2 * j * (1 - j - j * j) * (1 - 2 * d) = j * (1 - 3 * j * j) := by
    rw [← k2]
    first | linarith | grind
  unfold frontier
  rw [if_pos hj]
  exact le_antisymm (ratio_le_ratio hD hpos (le_of_eq k3))
    (ratio_le_ratio hpos hD (le_of_eq k3.symm))

/-- With h = (1 - 3 j) / (2 (1 - j)) and d = 1 / (5 - 4 h^2), the frontier below
    one third is j / (1 - 2 d). -/
theorem frontier_original_form {j : ℝ} (hj0 : 0 < j) (hj : j < 1 / 3) :
    frontier j = j / (1 - 2 * (1 / (5 - 4 * ((1 - 3 * j) / (2 * (1 - j))) *
      ((1 - 3 * j) / (2 * (1 - j)))))) := by
  have ha : 0 < 2 * (1 - j) := by linarith
  have hh : (1 - 3 * j) / (2 * (1 - j)) * (2 * (1 - j)) = 1 - 3 * j :=
    div_cancel_pos ha
  exact frontier_cleared hj0 hj hh (div_cancel_pos (excess_pos hj0 hj hh))

/-! ## Comparison of the three purchase rates -/

theorem mass_false {I : Type} [Fintype I] (w : I → ℝ) :
    CalibrationDecision.mass w (fun _ => false) = 0 := by
  simp [CalibrationDecision.mass]

theorem mass_true {I : Type} [Fintype I] (w : I → ℝ) :
    CalibrationDecision.mass w (fun _ => true) = ∑ i, w i := by
  simp [CalibrationDecision.mass]

theorem mass_sum {I K : Type} [Fintype I] [Fintype K] (w1 : I → ℝ) (w2 : K → ℝ)
    (e : Sum I K → Bool) :
    CalibrationDecision.mass (Sum.elim w1 w2) e =
      CalibrationDecision.mass w1 (fun i => e (Sum.inl i)) +
      CalibrationDecision.mass w2 (fun k => e (Sum.inr k)) := by
  first
    | exact Fintype.sum_sum_type
        (fun s : Sum I K => if e s then Sum.elim w1 w2 s else (0 : ℝ))
    | exact Fintype.sum_sum_type _
    | simp [CalibrationDecision.mass, Fintype.sum_sum_type]

theorem ite_scale (b : Bool) {q l : ℝ} (hl : 0 ≤ l) (hq1 : q ≤ 1) :
    (if b then q * l else (0 : ℝ)) ≤ (if b then l else (0 : ℝ)) := by
  have m : q * l ≤ l := by
    linarith [mul_nonneg hl (sub_nonneg.mpr hq1)]
  cases b
  · simp
  · simpa using m

/-- Independent thinning never exceeds the available question mass. -/
theorem mass_scale_le {K : Type} [Fintype K] (lam : K → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    {q : ℝ} (hq1 : q ≤ 1) (e : K → Bool) :
    CalibrationDecision.mass (fun k => q * lam k) e ≤
      CalibrationDecision.mass lam e := by
  apply Finset.sum_le_sum
  intro k _
  exact ite_scale (e k) (hlam k) hq1

theorem success_sum {W A I K : Type} [Fintype I] [Fintype K] (w1 : I → ℝ)
    (w2 : K → ℝ) (free : I → A) (ask : K → W → Bool) (dec : K → Bool → A)
    (score : A → ℝ) (h : W) :
    CalibrationDecision.success (Sum.elim w1 w2)
      (Sum.elim (fun _ : I => false) (fun _ : K => true))
      (Sum.elim (fun (_ : I) (_ : W) => false) ask)
      (Sum.elim free (fun k : K => dec k true))
      (Sum.elim (fun (i : I) (_ : Bool) => free i) dec) score h =
      (∑ i, w1 i * score (free i)) + (∑ k, w2 k * score (dec k (ask k h))) := by
  first
    | exact Fintype.sum_sum_type _
    | simp [CalibrationDecision.success, CalibrationDecision.action,
        Fintype.sum_sum_type]

theorem refit_intro {W A I K : Type} [hI : Fintype I] [hK : Fintype K]
    (acc : W → A → Bool) (w : I → ℝ) (buy : I → Bool) (ask : I → W → Bool)
    (free : I → A) (decode : I → Bool → A) (lam : K → ℝ) (full : K → W → Bool)
    (dec : K → Bool → A) {y q v : ℝ} (hw : Lottery w) (hlam : Lottery lam)
    (hy : ∀ h, y ≤ ∑ k, lam k * hit acc h (dec k (full k h)))
    (hmass : ∀ event : (W → Bool) → Bool,
      CalibrationDecision.mass w (fun i => buy i && event (ask i)) ≤
        CalibrationDecision.mass lam (fun k => event (full k)))
    (hq : CalibrationDecision.mass w buy = q)
    (hv : ∀ h, v ≤ CalibrationDecision.success w buy ask free decode (hit acc h) h) :
    RefitGuarantee acc y q v :=
  ⟨I, hI, w, buy, ask, free, decode, K, hK, lam, full, dec, hw, hlam, hy, hmass,
    hq, hv⟩

/-- A separately minimax policy is a feasible refitted policy at the same rate. -/
theorem refit_of_separate {W A : Type} (acc : W → A → Bool) {x y q v : ℝ}
    (hS : SeparateGuarantee acc x y q v) : RefitGuarantee acc y q v := by
  obtain ⟨I, hI, mu, free, K, hK, lam, ask, dec, ⟨hmu, tmu⟩, ⟨hlam, tlam⟩, _, hdec,
    hq0, hq1, hv⟩ := hS
  refine refit_intro (I := Sum I K) (K := K) acc
    (Sum.elim (fun i : I => (1 - q) * mu i) (fun k : K => q * lam k))
    (Sum.elim (fun _ : I => false) (fun _ : K => true))
    (Sum.elim (fun (_ : I) (_ : W) => false) ask)
    (Sum.elim free (fun k : K => dec k true))
    (Sum.elim (fun (i : I) (_ : Bool) => free i) dec)
    lam ask dec ⟨?_, ?_⟩ ⟨hlam, tlam⟩ hdec ?_ ?_ ?_
  · intro s
    refine elim_nonneg _ _ ?_ ?_ s
    · intro i
      show 0 ≤ (1 - q) * mu i
      exact mul_nonneg (sub_nonneg.mpr hq1) (hmu i)
    · intro k
      show 0 ≤ q * lam k
      exact mul_nonneg hq0 (hlam k)
  · rw [Fintype.sum_sum_type]
    show (∑ i : I, (1 - q) * mu i) + (∑ k : K, q * lam k) = 1
    have e1 : (∑ i : I, (1 - q) * mu i) = 1 - q := by
      rw [← Finset.mul_sum, tmu, mul_one]
    have e2 : (∑ k : K, q * lam k) = q := by
      rw [← Finset.mul_sum, tlam, mul_one]
    linarith
  · intro event
    rw [mass_sum]
    show CalibrationDecision.mass (fun i : I => (1 - q) * mu i) (fun _ => false) +
      CalibrationDecision.mass (fun k : K => q * lam k) (fun k => event (ask k)) ≤
      CalibrationDecision.mass lam (fun k => event (ask k))
    rw [mass_false, zero_add]
    exact mass_scale_le lam hlam hq1 (fun k => event (ask k))
  · rw [mass_sum]
    show CalibrationDecision.mass (fun i : I => (1 - q) * mu i) (fun _ => false) +
      CalibrationDecision.mass (fun k : K => q * lam k) (fun _ => true) = q
    have e2 : CalibrationDecision.mass (fun k : K => q * lam k) (fun _ => true) = q := by
      rw [mass_true, ← Finset.mul_sum, tlam, mul_one]
    rw [mass_false, zero_add, e2]
  · intro h
    have s := success_sum (fun i : I => (1 - q) * mu i) (fun k : K => q * lam k)
      free ask dec (hit acc h) h
    have e1 : (∑ i, (1 - q) * mu i * hit acc h (free i)) =
        (1 - q) * (∑ i, mu i * hit acc h (free i)) :=
      scale_sum (1 - q) mu (fun i => hit acc h (free i))
    have e2 : (∑ k, q * lam k * hit acc h (dec k (ask k h))) =
        q * (∑ k, lam k * hit acc h (dec k (ask k h))) :=
      scale_sum q lam (fun k => hit acc h (dec k (ask k h)))
    have t : (1 - q) * (∑ i, mu i * hit acc h (free i)) +
        q * (∑ k, lam k * hit acc h (dec k (ask k h))) =
        (∑ i, (1 - q) * mu i * hit acc h (free i)) +
        (∑ k, q * lam k * hit acc h (dec k (ask k h))) := by
      rw [e1, e2]
    exact le_trans (hv h) (le_of_eq (t.trans s.symm))

/-- A refitted policy is in particular a joint policy. -/
theorem joint_of_refit {W A : Type} (acc : W → A → Bool) {y q v : ℝ}
    (hR : RefitGuarantee acc y q v) : JointGuarantee acc q v := by
  obtain ⟨I, hI, w, buy, ask, free, decode, K, hK, lam, full, dec, hw, _, _, _, hq,
    hv⟩ := hR
  exact ⟨I, hI, w, buy, ask, free, decode, hw, hq, hv⟩

theorem separate_of_ratio {W A : Type} (acc : W → A → Bool) {x y t s : ℝ}
    (hx : FreeGuarantee acc x) (hy : PaidGuarantee acc y) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hs : s * (y - x) = t - x) : SeparateGuarantee acc x y s t := by
  obtain ⟨I, hI, mu, free, hmu, hfree⟩ := hx
  obtain ⟨K, hK, lam, ask, dec, hlam, hdec⟩ := hy
  refine ⟨I, hI, mu, free, K, hK, lam, ask, dec, hmu, hlam, hfree, hdec, h0, h1, ?_⟩
  intro h
  have a := mul_le_mul_of_nonneg_left (hfree h) (sub_nonneg.mpr h1)
  have b := mul_le_mul_of_nonneg_left (hdec h) h0
  linarith

/-- Independent thinning attains the target at rate (t - x) / (y - x). -/
theorem separate_at_ratio {W A : Type} (acc : W → A → Bool) {x y t : ℝ}
    (hx : FreeGuarantee acc x) (hy : PaidGuarantee acc y) (hxt : x < t) (hty : t ≤ y) :
    SeparateGuarantee acc x y ((t - x) / (y - x)) t := by
  have hd : 0 < y - x := by linarith
  have hn : 0 ≤ t - x := by linarith
  have hl : t - x ≤ 1 * (y - x) := by linarith
  exact separate_of_ratio acc hx hy (div_nonneg hn hd.le) (ratio_le hd hl)
    (div_cancel_pos hd)

/-! ## Universal upper bound -/

theorem free_value_range {W A : Type} (acc : W → A → Bool) {x : ℝ}
    (hx : GreatestValue (FreeGuarantee acc) x) : 0 ≤ x ∧ Nonempty W := by
  obtain ⟨⟨I, hI, w, free, hw, _⟩, hbest⟩ := hx
  constructor
  · exact hbest 0 ⟨I, hI, w, free, hw, fun h => Finset.sum_nonneg
      (fun i _ => mul_nonneg (hw.1 i) (hit_nonneg acc h (free i)))⟩
  · by_cases hW : Nonempty W
    · exact hW
    · have k : x + 1 ≤ x :=
        hbest (x + 1) ⟨I, hI, w, free, hw, fun h => (hW ⟨h⟩).elim⟩
      exact absurd k (not_le.mpr (lt_add_one x))

theorem paid_le_one {W A : Type} (acc : W → A → Bool) {v : ℝ} (h : W)
    (hP : PaidGuarantee acc v) : v ≤ 1 := by
  obtain ⟨I, hI, w, ask, decode, ⟨hw, total⟩, hv⟩ := hP
  have l : (∑ i, w i * hit acc h (decode i (ask i h))) ≤ ∑ i, w i :=
    weighted_le w (fun i => hit acc h (decode i (ask i h))) hw
      (fun i => hit_le_one acc h (decode i (ask i h)))
  exact le_trans (hv h) (le_trans l (le_of_eq total))

/-- For every finite-lottery joint policy with rate j attaining t, the thinning
    rate is at most the frontier and at most j (2 - j). -/
theorem ratio_le_frontier {W A : Type} (acc : W → A → Bool) {x y t j : ℝ}
    (hx : GreatestValue (FreeGuarantee acc) x)
    (hy : GreatestValue (PaidGuarantee acc) y)
    (hxt : x < t) (hty : t ≤ y) (hJ : JointGuarantee acc j t) :
    (t - x) / (y - x) ≤ frontier j ∧ (t - x) / (y - x) ≤ j * (2 - j) := by
  obtain ⟨hx0, hW⟩ := free_value_range acc hx
  obtain ⟨h⟩ := hW
  have hy1 : y ≤ 1 := paid_le_one acc h hy.1
  have ht1 : t ≤ 1 := le_trans hty hy1
  have ht0 : 0 ≤ t := by linarith
  have hxl : x < 1 := by linarith
  obtain ⟨hj0, hj1⟩ := joint_rate_range hJ
  have s1 : t - x ≤ j * x := singleton_double_bound acc hx.2 hJ
  have s2 : t - x ≤ j * (1 - x) := singleton_paid_bound acc hx.2 ht1 hJ
  have jpos : 0 < j := by
    refine lt_of_le_of_ne hj0 (fun e => ?_)
    rw [← e, zero_mul] at s1
    linarith
  have hd : 0 < y - x := by linarith
  have app := appending_from_joint acc hx.1 hy.2 hx0 hxl hj1 hJ
  have comp : (t - x) / (y - x) ≤ j * (2 - j) :=
    ratio_le hd (real_appending_optimization jpos hj1 hx0 hxl s1 s2 app)
  refine ⟨?_, comp⟩
  unfold frontier
  by_cases hr : j < 1 / 3
  · rw [if_pos hr]
    have hlt1 : j < 1 := by linarith
    have hlt2 : j < 1 / 2 := by linarith
    have cov := coverage_from_joint acc hy.2 hy1 hj0 hlt1 ht1 hJ
    have hD : 0 < 1 - 3 * j * j := by
      have hr3 : 0 < 1 - 3 * j := by linarith
      linarith [mul_pos jpos hr3]
    exact ratio_le_ratio hd hD
      (real_rare_optimization jpos hlt2 ht0 ht1 s1 s2 cov)
  · rw [if_neg hr]
    exact comp

/-- Existence form: no attainment of the minimal rates is assumed. -/
theorem frontier_policy_exists {W A : Type} (acc : W → A → Bool) {x y t j : ℝ}
    (hx : GreatestValue (FreeGuarantee acc) x)
    (hy : GreatestValue (PaidGuarantee acc) y)
    (hxt : x < t) (hty : t ≤ y) (hJ : JointGuarantee acc j t) :
    ∃ q : ℝ, q ≤ frontier j ∧ SeparateGuarantee acc x y q t ∧
      RefitGuarantee acc y q t := by
  have hS := separate_at_ratio acc hx.1 hy.1 hxt hty
  exact ⟨(t - x) / (y - x), (ratio_le_frontier acc hx hy hxt hty hJ).1, hS,
    refit_of_separate acc hS⟩

/-- Universal upper half of the frontier theorem.  Here j, qR and qS are the least
    purchase rates of the unrestricted, refitted and separately minimax problems. -/
theorem universal_frontier_bound {W A : Type} (acc : W → A → Bool)
    {x y t j qR qS : ℝ}
    (hx : GreatestValue (FreeGuarantee acc) x)
    (hy : GreatestValue (PaidGuarantee acc) y)
    (hxt : x < t) (hty : t ≤ y)
    (hj : LeastRate (fun q => JointGuarantee acc q t) j)
    (hR : LeastRate (fun q => RefitGuarantee acc y q t) qR)
    (hS : LeastRate (fun q => SeparateGuarantee acc x y q t) qS) :
    j ≤ qR ∧ qR ≤ qS ∧ qS ≤ (t - x) / (y - x) ∧ qS ≤ frontier j := by
  have a : j ≤ qR := hj.2 qR (joint_of_refit acc hR.1)
  have b : qR ≤ qS := hR.2 qS (refit_of_separate acc hS.1)
  have c : qS ≤ (t - x) / (y - x) :=
    hS.2 ((t - x) / (y - x)) (separate_at_ratio acc hx.1 hy.1 hxt hty)
  have d := (ratio_le_frontier acc hx hy hxt hty hj.1).1
  exact ⟨a, b, c, le_trans c d⟩

/-- Uniform consequences: separate design costs at most twice the joint rate and
    at most one quarter more purchase probability. -/
theorem separate_overhead_bound {W A : Type} (acc : W → A → Bool) {x y t j qS : ℝ}
    (hx : GreatestValue (FreeGuarantee acc) x)
    (hy : GreatestValue (PaidGuarantee acc) y)
    (hxt : x < t) (hty : t ≤ y)
    (hj : LeastRate (fun q => JointGuarantee acc q t) j)
    (hS : LeastRate (fun q => SeparateGuarantee acc x y q t) qS) :
    qS ≤ 2 * j ∧ qS - j ≤ 1 / 4 := by
  have c : qS ≤ (t - x) / (y - x) :=
    hS.2 ((t - x) / (y - x)) (separate_at_ratio acc hx.1 hy.1 hxt hty)
  have d := (ratio_le_frontier acc hx hy hxt hty hj.1).2
  have b : qS ≤ j * (2 - j) := le_trans c d
  constructor
  · linarith [mul_self_nonneg j]
  · linarith [mul_self_nonneg (2 * j - 1)]

/-! ## Attainment at rate one

Two states requiring opposite actions attain the frontier at j = 1.  This also
shows that the hypotheses of the universal bound are satisfiable. -/

theorem free_intro {W A I : Type} [hI : Fintype I] (acc : W → A → Bool) (w : I → ℝ)
    (free : I → A) {v : ℝ} (hw : Lottery w)
    (hv : ∀ h, v ≤ ∑ i, w i * hit acc h (free i)) : FreeGuarantee acc v :=
  ⟨I, hI, w, free, hw, hv⟩

theorem paid_intro {W A I : Type} [hI : Fintype I] (acc : W → A → Bool) (w : I → ℝ)
    (ask : I → W → Bool) (decode : I → Bool → A) {v : ℝ} (hw : Lottery w)
    (hv : ∀ h, v ≤ ∑ i, w i * hit acc h (decode i (ask i h))) : PaidGuarantee acc v :=
  ⟨I, hI, w, ask, decode, hw, hv⟩

/-- An action is acceptable exactly when it names the state. -/
def twoState (h a : Bool) : Bool :=
  if a then h else (if h then false else true)

theorem two_state_column (a : Bool) :
    hit twoState true a + hit twoState false a = 1 := by
  cases a <;> simp [hit, twoState]

theorem two_state_row (h : Bool) :
    hit twoState h true + hit twoState h false = 1 := by
  cases h <;> simp [hit, twoState]

theorem two_state_diag (h : Bool) : hit twoState h h = 1 := by
  cases h <;> simp [hit, twoState]

theorem half_lottery : Lottery (fun _ : Bool => (1 / 2 : ℝ)) := by
  refine ⟨fun _ => ?_, ?_⟩
  · show (0 : ℝ) ≤ 1 / 2
    exact div_nonneg zero_le_one zero_le_two
  · rw [Fintype.sum_bool]
    show (1 / 2 : ℝ) + 1 / 2 = 1
    first
      | linarith
      | exact add_halves 1

/-- The optimal success without purchase is one half. -/
theorem two_state_free : GreatestValue (FreeGuarantee twoState) (1 / 2) := by
  refine ⟨free_intro twoState (fun _ : Bool => (1 / 2 : ℝ)) (fun i => i)
    half_lottery ?_, ?_⟩
  · intro h
    rw [Fintype.sum_bool]
    show (1 / 2 : ℝ) ≤ 1 / 2 * hit twoState h true + 1 / 2 * hit twoState h false
    linarith [two_state_row h]
  · intro r hr
    obtain ⟨I, hI, w, free, ⟨hw, total⟩, hv⟩ := hr
    have a := hv true
    have b := hv false
    have s : (∑ i, w i * hit twoState true (free i)) +
        (∑ i, w i * hit twoState false (free i)) = ∑ i, w i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_add, two_state_column (free i), mul_one]
    linarith

/-- The optimal success at full purchase is one. -/
theorem two_state_paid : GreatestValue (PaidGuarantee twoState) 1 := by
  refine ⟨paid_intro twoState (fun _ : Bool => (1 / 2 : ℝ)) (fun _ h => h)
    (fun _ r => r) half_lottery ?_, fun r hr => paid_le_one twoState true hr⟩
  intro h
  rw [Fintype.sum_bool]
  show (1 : ℝ) ≤ 1 / 2 * hit twoState h h + 1 / 2 * hit twoState h h
  linarith [two_state_diag h]

/-- At target one the joint, refitted and separately minimax rates of the two-state
    instance all equal one, which is the frontier value at one. -/
theorem endpoint_attained :
    GreatestValue (FreeGuarantee twoState) (1 / 2) ∧
    GreatestValue (PaidGuarantee twoState) 1 ∧
    LeastRate (fun q => JointGuarantee twoState q 1) 1 ∧
    LeastRate (fun q => RefitGuarantee twoState 1 q 1) 1 ∧
    LeastRate (fun q => SeparateGuarantee twoState (1 / 2) 1 q 1) 1 ∧
    frontier 1 = 1 := by
  have hS : SeparateGuarantee twoState (1 / 2) 1 1 1 :=
    separate_of_ratio twoState two_state_free.1 two_state_paid.1 zero_le_one
      (le_refl 1) (one_mul _)
  have hR : RefitGuarantee twoState 1 1 1 := refit_of_separate twoState hS
  have hJ : JointGuarantee twoState 1 1 := joint_of_refit twoState hR
  have least : ∀ r, JointGuarantee twoState r 1 → 1 ≤ r := by
    intro r hr
    have b := singleton_double_bound twoState two_state_free.2 hr
    linarith
  have hn : Not ((1 : ℝ) < 1 / 3) := by
    intro h
    linarith
  have f : frontier 1 = 1 := by
    unfold frontier
    rw [if_neg hn]
    linarith
  exact ⟨two_state_free, two_state_paid, ⟨hJ, least⟩,
    ⟨hR, fun r hr => least r (joint_of_refit twoState hr)⟩,
    ⟨hS, fun r hr => least r (joint_of_refit twoState (refit_of_separate twoState hr))⟩,
    f⟩

/-! ## Averages under a finite prior -/

/-- Coverage of a list of two actions in a state. -/
noncomputable def cover {W A : Type} (acc : W → A → Bool) (h : W) (a b : A) : ℝ :=
  1 - (1 - hit acc h a) * (1 - hit acc h b)

/-- Average of a state-dependent quantity under finite weights. -/
noncomputable def average {W : Type} [Fintype W] (P s : W → ℝ) : ℝ :=
  ∑ h, P h * s h

theorem paid_le_cover {W A : Type} (acc : W → A → Bool) (h : W) (d : Bool → A)
    (r : Bool) : hit acc h (d r) ≤ cover acc h (d false) (d true) := by
  have l := list_miss_le acc h d r
  unfold cover
  linarith

theorem cover_le_one {W A : Type} (acc : W → A → Bool) (h : W) (a b : A) :
    cover acc h a b ≤ 1 := by
  have m := mul_nonneg (sub_nonneg.mpr (hit_le_one acc h a))
    (sub_nonneg.mpr (hit_le_one acc h b))
  unfold cover
  linarith

theorem lottery_const {I : Type} [Fintype I] {w : I → ℝ} (hw : Lottery w) (c : ℝ) :
    ∑ i, w i * c = c := by
  rw [← Finset.sum_mul, hw.2, one_mul]

theorem average_mono {W : Type} [Fintype W] {P s r : W → ℝ} (hP : Lottery P)
    (hle : ∀ k, s k ≤ r k) : average P s ≤ average P r := by
  unfold average
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (hle k) (hP.1 k)

theorem average_congr {W : Type} [Fintype W] {P s r : W → ℝ}
    (he : ∀ k, s k = r k) : average P s = average P r := by
  unfold average
  apply Finset.sum_congr rfl
  intro k _
  rw [he k]

theorem le_average {W : Type} [Fintype W] {P s : W → ℝ} {v : ℝ} (hP : Lottery P)
    (hle : ∀ k, v ≤ s k) : v ≤ average P s := by
  have e : average P (fun _ : W => v) = v := lottery_const hP v
  have m : average P (fun _ : W => v) ≤ average P s := average_mono hP hle
  exact le_trans (le_of_eq e.symm) m

theorem average_le {W : Type} [Fintype W] {P s : W → ℝ} {v : ℝ} (hP : Lottery P)
    (hle : ∀ k, s k ≤ v) : average P s ≤ v := by
  have e : average P (fun _ : W => v) = v := lottery_const hP v
  have m : average P s ≤ average P (fun _ : W => v) := average_mono hP hle
  exact le_trans m (le_of_eq e)

/-- Exchange the state average with the average over private randomness. -/
theorem average_swap {W I : Type} [Fintype W] [Fintype I] (P : W → ℝ) (w : I → ℝ)
    (f : I → W → ℝ) :
    average P (fun h => ∑ i, w i * f i h) = ∑ i, w i * average P (f i) := by
  have e1 : (∑ h, P h * (∑ i, w i * f i h)) = ∑ h, ∑ i, P h * (w i * f i h) := by
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.mul_sum]
  have e2 : (∑ h, ∑ i, P h * (w i * f i h)) = ∑ i, ∑ h, P h * (w i * f i h) :=
    Finset.sum_comm
  have e3 : (∑ i, ∑ h, P h * (w i * f i h)) = ∑ i, w i * (∑ h, P h * f i h) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    exact mul_left_comm _ _ _
  exact e1.trans (e2.trans e3)

/-- If a lottery average reaches a cap, every positive-weight atom reaches it. -/
theorem tight_average {I : Type} [Fintype I] {w v : I → ℝ} {y : ℝ} (hw : Lottery w)
    (cap : ∀ i, v i ≤ y) (hy : y ≤ average w v) (i : I) (hi : 0 < w i) : v i = y := by
  refine le_antisymm (cap i) (not_lt.mp (fun hlt => ?_))
  have m : 0 < w i * (y - v i) := mul_pos hi (sub_pos.mpr hlt)
  have l : w i * v i < w i * y := by linarith [m]
  have s : (∑ k, w k * v k) < ∑ k, w k * y :=
    Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (cap k) (hw.1 k))
      ⟨i, Finset.mem_univ i, l⟩
  rw [lottery_const hw y] at s
  exact absurd hy (not_le.mpr s)

/-- Under positive weights, ordered functions with equal averages agree pointwise. -/
theorem average_tight {W : Type} [Fintype W] {R s r : W → ℝ} (hpos : ∀ h, 0 < R h)
    (hle : ∀ h, s h ≤ r h) (he : average R r ≤ average R s) (h : W) : s h = r h := by
  refine le_antisymm (hle h) (not_lt.mp (fun hlt => ?_))
  have m : 0 < R h * (r h - s h) := mul_pos (hpos h) (sub_pos.mpr hlt)
  have l : R h * s h < R h * r h := by linarith [m]
  have u : (∑ k, R k * s k) < ∑ k, R k * r k :=
    Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hle k) (hpos k).le)
      ⟨h, Finset.mem_univ h, l⟩
  exact absurd he (not_le.mpr u)

theorem average_paid_le_cover {W A : Type} [Fintype W] (acc : W → A → Bool)
    {P : W → ℝ} (hP : Lottery P) (d : Bool → A) (f : W → Bool) :
    average P (fun h => hit acc h (d (f h))) ≤
      average P (fun h => cover acc h (d false) (d true)) :=
  average_mono hP (fun h => paid_le_cover acc h d (f h))

/-! ## Weak duality for the policy classes -/

/-- The dual bound only needs caps on atoms of positive weight. -/
theorem supported_dual_bound {I : Type} [Fintype I] (w v : I → ℝ) (buy : I → Bool)
    (hw : Lottery w) (x z : ℝ)
    (cap : ∀ i, 0 < w i → v i ≤ if buy i then z else x) :
    ∑ i, w i * v i ≤ (1 - CalibrationDecision.mass w buy) * x +
      CalibrationDecision.mass w buy * z := by
  have bound : ∀ i, w i * v i ≤ w i * (if buy i then z else x) := by
    intro i
    by_cases hi : 0 < w i
    · exact mul_le_mul_of_nonneg_left (cap i hi) hi.le
    · have e : w i = 0 := le_antisymm (not_lt.mp hi) (hw.1 i)
      exact le_of_eq (by rw [e, zero_mul, zero_mul])
  have upper : (∑ i, w i * v i) ≤ ∑ i, w i * (if buy i then z else x) :=
    Finset.sum_le_sum (fun i _ => bound i)
  have d := CalibrationDecision.dual_bound w (fun i => if buy i then z else x) buy
    hw.1 hw.2 x z (fun i => le_refl _)
  exact le_trans upper d

/-- A prior bounding each singleton by x and each supported paid plan by z bounds
    the whole policy. -/
theorem policy_prior_bound {W A I : Type} [Fintype W] [Fintype I]
    (acc : W → A → Bool) {P : W → ℝ} (hP : Lottery P) (w : I → ℝ) (buy : I → Bool)
    (ask : I → W → Bool) (free : I → A) (decode : I → Bool → A) {x z v : ℝ}
    (hw : Lottery w) (hfree : ∀ a, average P (fun h => hit acc h a) ≤ x)
    (hpaid : ∀ i, 0 < w i → buy i = true →
      average P (fun h => hit acc h (decode i (ask i h))) ≤ z)
    (hv : ∀ h, v ≤ CalibrationDecision.success w buy ask free decode (hit acc h) h) :
    v ≤ (1 - CalibrationDecision.mass w buy) * x +
      CalibrationDecision.mass w buy * z := by
  have p : v ≤ average P (fun h => ∑ i, w i *
      hit acc h (CalibrationDecision.action buy ask free decode i h)) :=
    le_average hP hv
  have s := average_swap P w
    (fun i h => hit acc h (CalibrationDecision.action buy ask free decode i h))
  have cap : ∀ i, 0 < w i →
      average P (fun h => hit acc h
        (CalibrationDecision.action buy ask free decode i h)) ≤
        if buy i then z else x := by
    intro i hi
    by_cases hb : buy i = true
    · rw [if_pos hb]
      have e : average P (fun h => hit acc h
          (CalibrationDecision.action buy ask free decode i h)) =
          average P (fun h => hit acc h (decode i (ask i h))) := by
        apply average_congr
        intro h
        have a : CalibrationDecision.action buy ask free decode i h =
            decode i (ask i h) := by
          first
            | exact if_pos hb
            | simp [CalibrationDecision.action, hb]
        show hit acc h (CalibrationDecision.action buy ask free decode i h) =
          hit acc h (decode i (ask i h))
        rw [a]
      exact le_trans (le_of_eq e) (hpaid i hi hb)
    · rw [if_neg hb]
      have e : average P (fun h => hit acc h
          (CalibrationDecision.action buy ask free decode i h)) =
          average P (fun h => hit acc h (free i)) := by
        apply average_congr
        intro h
        have a : CalibrationDecision.action buy ask free decode i h = free i := by
          first
            | exact if_neg hb
            | simp [CalibrationDecision.action, hb]
        show hit acc h (CalibrationDecision.action buy ask free decode i h) =
          hit acc h (free i)
        rw [a]
      exact le_trans (le_of_eq e) (hfree (free i))
  have u := supported_dual_bound w
    (fun i => average P (fun h => hit acc h
      (CalibrationDecision.action buy ask free decode i h))) buy hw x z cap
  exact le_trans p (le_trans (le_of_eq s) u)

theorem free_prior_bound {W A : Type} [Fintype W] (acc : W → A → Bool) {P : W → ℝ}
    (hP : Lottery P) {x v : ℝ} (hfree : ∀ a, average P (fun h => hit acc h a) ≤ x)
    (hG : FreeGuarantee acc v) : v ≤ x := by
  obtain ⟨I, hI, w, free, hw, hv⟩ := hG
  have p : v ≤ average P (fun h => ∑ i, w i * hit acc h (free i)) := le_average hP hv
  have s := average_swap P w (fun i h => hit acc h (free i))
  have c : average w (fun i => average P (fun h => hit acc h (free i))) ≤ x :=
    average_le hw (fun i => hfree (free i))
  exact le_trans p (le_trans (le_of_eq s) c)

theorem paid_prior_bound {W A : Type} [Fintype W] (acc : W → A → Bool) {P : W → ℝ}
    (hP : Lottery P) {y v : ℝ}
    (hlist : ∀ a b, average P (fun h => cover acc h a b) ≤ y)
    (hG : PaidGuarantee acc v) : v ≤ y := by
  obtain ⟨I, hI, w, ask, decode, hw, hv⟩ := hG
  have p : v ≤ average P (fun h => ∑ i, w i * hit acc h (decode i (ask i h))) :=
    le_average hP hv
  have s := average_swap P w (fun i h => hit acc h (decode i (ask i h)))
  have c : average w (fun i => average P (fun h => hit acc h (decode i (ask i h)))) ≤ y :=
    average_le hw (fun i => le_trans (average_paid_le_cover acc hP (decode i) (ask i))
      (hlist (decode i false) (decode i true)))
  exact le_trans p (le_trans (le_of_eq s) c)

/-- Weak duality for unrestricted joint policies. -/
theorem joint_prior_bound {W A : Type} [Fintype W] (acc : W → A → Bool) {P : W → ℝ}
    (hP : Lottery P) {x z q v : ℝ}
    (hfree : ∀ a, average P (fun h => hit acc h a) ≤ x)
    (hlist : ∀ a b, average P (fun h => cover acc h a b) ≤ z)
    (hJ : JointGuarantee acc q v) : v ≤ (1 - q) * x + q * z := by
  obtain ⟨I, hI, w, buy, ask, free, decode, hw, hq, hv⟩ := hJ
  have paid : ∀ i, 0 < w i → buy i = true →
      average P (fun h => hit acc h (decode i (ask i h))) ≤ z := by
    intro i _ _
    exact le_trans (average_paid_le_cover acc hP (decode i) (ask i))
      (hlist (decode i false) (decode i true))
  have b := policy_prior_bound acc hP w buy ask free decode hw hfree paid hv
  rw [hq] at b
  exact b

/-! ## Questions supported by exact full-purchase optima -/

/-- The question f has positive weight in some full-purchase lottery attaining y. -/
def ExactQuestion {W A : Type} (acc : W → A → Bool) (y : ℝ) (f : W → Bool) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (lam : K → ℝ) (full : K → W → Bool)
    (dec : K → Bool → A) (k : K),
    Lottery lam ∧ (∀ h, y ≤ ∑ i, lam i * hit acc h (dec i (full i h))) ∧
    0 < lam k ∧ full k = f

/-- Forced partitions.  When a full-support prior certifies y, a supported question
    comes with a list of maximal prior coverage, and its answer realizes that
    coverage in every state. -/
theorem exact_question_forced {W A : Type} [Fintype W] (acc : W → A → Bool)
    {R : W → ℝ} {y : ℝ} (hR : Lottery R) (hpos : ∀ h, 0 < R h)
    (hlist : ∀ a b, average R (fun h => cover acc h a b) ≤ y) {f : W → Bool}
    (hf : ExactQuestion acc y f) :
    ∃ d : Bool → A, average R (fun h => cover acc h (d false) (d true)) = y ∧
      ∀ h, hit acc h (d (f h)) = cover acc h (d false) (d true) := by
  obtain ⟨K, hK, lam, full, dec, k, hlam, hy, hk, ek⟩ := hf
  have p : y ≤ average R (fun h => ∑ i, lam i * hit acc h (dec i (full i h))) :=
    le_average hR hy
  have s := average_swap R lam (fun i h => hit acc h (dec i (full i h)))
  have l : ∀ i, average R (fun h => hit acc h (dec i (full i h))) ≤ y := by
    intro i
    exact le_trans (average_paid_le_cover acc hR (dec i) (full i))
      (hlist (dec i false) (dec i true))
  have q : y ≤ average lam
      (fun i => average R (fun h => hit acc h (dec i (full i h)))) :=
    le_trans p (le_of_eq s)
  have t : average R (fun h => hit acc h (dec k (full k h))) = y :=
    tight_average hlam l q k hk
  have c : average R (fun h => cover acc h (dec k false) (dec k true)) = y :=
    le_antisymm (hlist (dec k false) (dec k true))
      (le_trans (le_of_eq t.symm) (average_paid_le_cover acc hR (dec k) (full k)))
  have pw := average_tight (s := fun h => hit acc h (dec k (full k h)))
    (r := fun h => cover acc h (dec k false) (dec k true)) hpos
    (fun h => paid_le_cover acc h (dec k) (full k h)) (le_of_eq (c.trans t.symm))
  refine ⟨dec k, c, ?_⟩
  intro h
  rw [← ek]
  exact pw h

theorem mass_nonpos {I : Type} [Fintype I] (w : I → ℝ) (e : I → Bool)
    (hle : ∀ i, e i = true → w i ≤ 0) : CalibrationDecision.mass w e ≤ 0 := by
  unfold CalibrationDecision.mass
  apply Finset.sum_nonpos
  intro i _
  by_cases he : e i = true
  · exact le_trans (le_of_eq (if_pos he)) (hle i he)
  · exact le_of_eq (if_neg he)

theorem mass_atom_le {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : I → Bool) (i : I) (he : e i = true) : w i ≤ CalibrationDecision.mass w e := by
  have n : ∀ k ∈ (Finset.univ : Finset I), 0 ≤ (if e k then w k else (0 : ℝ)) := by
    intro k _
    by_cases hk : e k = true
    · rw [if_pos hk]
      exact hw k
    · exact le_of_eq (if_neg hk).symm
  have s : (if e i then w i else (0 : ℝ)) ≤ ∑ k, (if e k then w k else (0 : ℝ)) :=
    Finset.single_le_sum n (Finset.mem_univ i)
  have t : (if e i then w i else (0 : ℝ)) = w i := if_pos he
  exact le_trans (le_of_eq t.symm) s

theorem both_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  subst ha
  subst hb
  rfl

/-- A Boolean event selecting exactly one question. -/
theorem question_event {Q : Type} (g : Q) :
    ∃ e : Q → Bool, ∀ f, (f = g → e f = true) ∧ (e f = true → f = g) := by
  have p : ∀ f : Q, ∃ b : Bool, (f = g → b = true) ∧ (b = true → f = g) := by
    intro f
    by_cases hf : f = g
    · exact ⟨true, ⟨fun _ => rfl, fun _ => hf⟩⟩
    · exact ⟨false, ⟨fun hg => absurd hg hf, fun hb => absurd hb (by simp)⟩⟩
  exact ⟨fun f => (p f).choose, fun f => (p f).choose_spec⟩

/-- Question-mass domination: a question purchased with positive weight has positive
    weight in the committed full-purchase lottery. -/
theorem purchased_question_supported {W I K : Type} [Fintype I] [Fintype K]
    (w : I → ℝ) (buy : I → Bool) (ask : I → W → Bool) (lam : K → ℝ)
    (full : K → W → Bool) (hw : ∀ i, 0 ≤ w i)
    (hmass : ∀ event : (W → Bool) → Bool,
      CalibrationDecision.mass w (fun i => buy i && event (ask i)) ≤
        CalibrationDecision.mass lam (fun k => event (full k)))
    (i : I) (hb : buy i = true) (hi : 0 < w i) :
    ∃ k, 0 < lam k ∧ full k = ask i := by
  obtain ⟨event, hev⟩ := question_event (ask i)
  refine Classical.byContradiction (fun hno => ?_)
  have m := hmass event
  have a : w i ≤ CalibrationDecision.mass w (fun l => buy l && event (ask l)) :=
    mass_atom_le w hw (fun l => buy l && event (ask l)) i
      (both_true hb ((hev (ask i)).1 rfl))
  have b : CalibrationDecision.mass lam (fun k => event (full k)) ≤ 0 :=
    mass_nonpos lam (fun k => event (full k))
      (fun k hk => not_lt.mp (fun hp => hno ⟨k, hp, (hev (full k)).2 hk⟩))
  exact absurd (lt_of_lt_of_le hi (le_trans a (le_trans m b))) (lt_irrefl 0)

/-- Weak duality under question commitment.  A cap z on every refitted decoder of
    every supported question bounds the refitted policy. -/
theorem refit_prior_bound {W A : Type} [Fintype W] (acc : W → A → Bool) {P : W → ℝ}
    (hP : Lottery P) {x y z q v : ℝ}
    (hfree : ∀ a, average P (fun h => hit acc h a) ≤ x)
    (hcap : ∀ f : W → Bool, ExactQuestion acc y f → ∀ e : Bool → A,
      average P (fun h => hit acc h (e (f h))) ≤ z)
    (hR : RefitGuarantee acc y q v) : v ≤ (1 - q) * x + q * z := by
  obtain ⟨I, hI, w, buy, ask, free, decode, K, hK, lam, full, dec, hw, hlam, hy,
    hmass, hq, hv⟩ := hR
  have paid : ∀ i, 0 < w i → buy i = true →
      average P (fun h => hit acc h (decode i (ask i h))) ≤ z := by
    intro i hi hb
    obtain ⟨k, hk, ek⟩ :=
      purchased_question_supported w buy ask lam full hw.1 hmass i hb hi
    exact hcap (ask i) ⟨K, hK, lam, full, dec, k, hlam, hy, hk, ek⟩ (decode i)
  have b := policy_prior_bound acc hP w buy ask free decode hw hfree paid hv
  rw [hq] at b
  exact b

/-! ## Exact rates of a certified instance

The certificate lists the finite averages that the A/B construction has to supply.
Its existence for 0 < j < 1 is not proved in this module. -/

/-- B is the prior on the half-coverage states and R the full-support mixture. -/
def Certificate {W A : Type} [Fintype W] (acc : W → A → Bool) (B R : W → ℝ)
    (j y : ℝ) : Prop :=
  Lottery B ∧ Lottery R ∧ (∀ h, 0 < R h) ∧
  FreeGuarantee acc (1 / 2) ∧
  (∀ a, average B (fun h => hit acc h a) ≤ 1 / 2) ∧
  PaidGuarantee acc y ∧
  (∀ a b, average R (fun h => cover acc h a b) ≤ y) ∧
  JointGuarantee acc j ((1 + j) / 2) ∧
  ∀ (f : W → Bool) (d : Bool → A),
    average R (fun h => cover acc h (d false) (d true)) = y →
    (∀ h, hit acc h (d (f h)) = cover acc h (d false) (d true)) →
    ∀ e : Bool → A, average B (fun h => hit acc h (e (f h))) ≤ y

/-- All five optima of a certified instance at target (1 + j) / 2.  The rate s is
    j / (2 y - 1), stated without division. -/
theorem certified_rates {W A : Type} [Fintype W] (acc : W → A → Bool) {B R : W → ℝ}
    {j y s : ℝ} (hj : 0 < j) (hy : 1 + j ≤ 2 * y) (hs : s * (2 * y - 1) = j)
    (hc : Certificate acc B R j y) :
    GreatestValue (FreeGuarantee acc) (1 / 2) ∧
    GreatestValue (PaidGuarantee acc) y ∧
    LeastRate (fun q => JointGuarantee acc q ((1 + j) / 2)) j ∧
    LeastRate (fun q => RefitGuarantee acc y q ((1 + j) / 2)) s ∧
    LeastRate (fun q => SeparateGuarantee acc (1 / 2) y q ((1 + j) / 2)) s := by
  obtain ⟨hB, hR, hpos, hF, hBx, hP, hRy, hJ, hdec⟩ := hc
  have hD : 0 < 2 * y - 1 := by linarith
  have s0 : 0 ≤ s := by
    apply real_cancel hD
    linarith
  have s1 : s ≤ 1 := by
    have c : 0 ≤ 1 - s := by
      apply real_cancel hD
      linarith
    linarith
  have free_opt : GreatestValue (FreeGuarantee acc) (1 / 2) :=
    ⟨hF, fun r hr => free_prior_bound acc hB hBx hr⟩
  have paid_opt : GreatestValue (PaidGuarantee acc) y :=
    ⟨hP, fun r hr => paid_prior_bound acc hR hRy hr⟩
  have joint_low : ∀ r, JointGuarantee acc r ((1 + j) / 2) → j ≤ r := by
    intro r hr
    have one : ∀ a b, average B (fun h => cover acc h a b) ≤ 1 := by
      intro a b
      exact average_le hB (fun h => cover_le_one acc h a b)
    have b := joint_prior_bound acc hB hBx one hr
    linarith
  have refit_low : ∀ r, RefitGuarantee acc y r ((1 + j) / 2) → s ≤ r := by
    intro r hr
    have cap : ∀ f : W → Bool, ExactQuestion acc y f → ∀ e : Bool → A,
        average B (fun h => hit acc h (e (f h))) ≤ y := by
      intro f hf e
      obtain ⟨d, hd, hh⟩ := exact_question_forced acc hR hpos hRy hf
      exact hdec f d hd hh e
    have b := refit_prior_bound acc hB hBx cap hr
    have c : 0 ≤ r - s := by
      apply real_cancel hD
      linarith
    linarith
  have sep : SeparateGuarantee acc (1 / 2) y s ((1 + j) / 2) :=
    separate_of_ratio acc hF hP s0 s1 (by linarith)
  have ref : RefitGuarantee acc y s ((1 + j) / 2) := refit_of_separate acc sep
  exact ⟨free_opt, paid_opt, ⟨hJ, joint_low⟩, ⟨ref, refit_low⟩,
    ⟨sep, fun r hr => refit_low r (refit_of_separate acc hr)⟩⟩

/-! ## The supremum statement and its reduction to certified instances -/

/-- Some finite instance with nonempty acceptable sets has least joint rate j and
    least refitted and separately minimax rates both equal to r. -/
def RealizedRates (j r : ℝ) : Prop :=
  ∃ (W A : Type) (_ : Fintype W) (_ : Fintype A) (acc : W → A → Bool) (x y t : ℝ),
    (∀ h, ∃ a, acc h a = true) ∧
    GreatestValue (FreeGuarantee acc) x ∧ GreatestValue (PaidGuarantee acc) y ∧
    x < t ∧ t ≤ y ∧
    LeastRate (fun q => JointGuarantee acc q t) j ∧
    LeastRate (fun q => RefitGuarantee acc y q t) r ∧
    LeastRate (fun q => SeparateGuarantee acc x y q t) r

/-- The frontier value is the supremum of the realized rates at joint rate j. -/
def SharpFrontier (j : ℝ) : Prop :=
  (∀ r, RealizedRates j r → r ≤ frontier j) ∧
  ∀ eps : ℝ, 0 < eps → ∃ r, RealizedRates j r ∧ frontier j - eps < r

/-- Some finite instance carries a certificate at joint rate j and paid value y. -/
def CertifiedInstance (j y : ℝ) : Prop :=
  ∃ (W A : Type) (_ : Fintype W) (_ : Fintype A) (acc : W → A → Bool) (B R : W → ℝ),
    (∀ h, ∃ a, acc h a = true) ∧ Certificate acc B R j y

theorem realized_le_frontier {j r : ℝ} (hr : RealizedRates j r) : r ≤ frontier j := by
  obtain ⟨W, A, hW, hA, acc, x, y, t, _, hx, hy, hxt, hty, hj, hR, hS⟩ := hr
  exact (universal_frontier_bound acc hx hy hxt hty hj hR hS).2.2.2

theorem realized_of_certificate {W A : Type} [hW : Fintype W] [hA : Fintype A]
    (acc : W → A → Bool) (hne : ∀ h, ∃ a, acc h a = true) {B R : W → ℝ}
    {j y s : ℝ} (hj : 0 < j) (hy : 1 + j ≤ 2 * y) (hs : s * (2 * y - 1) = j)
    (hc : Certificate acc B R j y) : RealizedRates j s := by
  obtain ⟨a, b, c, d, e⟩ := certified_rates acc hj hy hs hc
  have h1 : 1 / 2 < (1 + j) / 2 := by linarith
  have h2 : (1 + j) / 2 ≤ y := by linarith
  exact ⟨W, A, hW, hA, acc, 1 / 2, y, (1 + j) / 2, hne, a, b, h1, h2, c, d, e⟩

/-- Quantitative limit: s = j / (D + 2 eta) is within eps of c = j / D. -/
theorem rate_approaches {j D eta eps c s : ℝ} (hD : 0 < D) (heta : 0 < eta)
    (heps : 0 < eps) (hc : c * D = j) (hs : s * (D + 2 * eta) = j)
    (small : 2 * eta * c ≤ eps * D) : c - eps < s := by
  refine not_le.mp (fun hn => ?_)
  have hE : 0 ≤ D + 2 * eta := by linarith
  have a := mul_nonneg (sub_nonneg.mpr hn) hE
  have b := mul_pos heps heta
  linarith [a, b]

/-- Certified instances with paid value decreasing to 1 - d prove sharpness. -/
theorem sharp_of_certified {j d : ℝ} (hj : 0 < j) (hF : frontier j * (1 - 2 * d) = j)
    (hd : 2 * d ≤ 1 - j)
    (cert : ∀ del : ℝ, 0 < del →
      ∃ eta : ℝ, 0 < eta ∧ eta ≤ del ∧ CertifiedInstance j (1 - d + eta)) :
    SharpFrontier j := by
  refine ⟨fun r hr => realized_le_frontier hr, ?_⟩
  intro eps heps
  have hD : 0 < 1 - 2 * d := by linarith
  have F0 : 0 ≤ frontier j := by
    apply real_cancel hD
    linarith
  have hm : 0 < 2 * (frontier j + 1) := by linarith
  obtain ⟨eta, heta, hle, W, A, hW, hA, acc, B, R, hne, hc⟩ :=
    cert (eps * (1 - 2 * d) / (2 * (frontier j + 1))) (div_pos (mul_pos heps hD) hm)
  have k := mul_le_mul_of_nonneg_right hle hm.le
  rw [div_cancel_pos hm] at k
  have small : 2 * eta * frontier j ≤ eps * (1 - 2 * d) := by linarith
  have hE : 0 < 2 * (1 - d + eta) - 1 := by linarith
  have hy : 1 + j ≤ 2 * (1 - d + eta) := by linarith
  have hs : j / (2 * (1 - d + eta) - 1) * (2 * (1 - d + eta) - 1) = j :=
    div_cancel_pos hE
  have e : 1 - 2 * d + 2 * eta = 2 * (1 - d + eta) - 1 := by linarith
  have hs' : j / (2 * (1 - d + eta) - 1) * (1 - 2 * d + 2 * eta) = j := by
    rw [e]
    exact hs
  exact ⟨j / (2 * (1 - d + eta) - 1), realized_of_certificate acc hne hj hy hs hc,
    rate_approaches hD heta heps hF hs' small⟩

/-- The parameter d = 1 / (5 - 4 h^2) meets the numerical side conditions. -/
theorem rare_slack {j h d : ℝ} (hj0 : 0 < j) (hj : j < 1 / 3)
    (hh : h * (2 * (1 - j)) = 1 - 3 * j) (hd : d * (5 - 4 * h * h) = 1) :
    frontier j * (1 - 2 * d) = j ∧ 2 * d ≤ 1 - j := by
  have hj3 : 0 < 1 - 3 * j := by linarith
  have hE : 0 < 2 * (1 - j - j * j) := by
    linarith [mul_pos hj0 hj3]
  have k : (1 - j) * (1 - j) * (d * (5 - 4 * h * h)) =
      d * (5 * ((1 - j) * (1 - j)) -
        (h * (2 * (1 - j))) * (h * (2 * (1 - j)))) := by
    first | linarith | grind
  rw [hd, hh] at k
  have k2 : (1 - 2 * d) * (2 * (1 - j - j * j)) = 1 - 3 * j * j := by
    linarith
  have a1 : 0 ≤ 1 - 2 * j := by linarith
  have a2 : 0 ≤ 1 - j := by linarith
  have a3 : 0 ≤ 1 + j := by linarith
  have n : 0 ≤ (1 - 2 * j) * ((1 - j) * (1 + j)) := mul_nonneg a1 (mul_nonneg a2 a3)
  have b : 0 ≤ 1 - j - 2 * d := by
    apply real_cancel hE
    linarith [n, k2]
  have hpos : 0 < 1 - 2 * d := by linarith
  refine ⟨?_, by linarith⟩
  rw [frontier_cleared hj0 hj hh hd]
  exact div_cancel_pos hpos

/-- The parameter d = (1 - j) / (2 (2 - j)) plays the same role above one third. -/
theorem upper_slack {j d : ℝ} (hj : 1 / 3 ≤ j) (hj1 : j ≤ 1)
    (hd : d * (2 * (2 - j)) = 1 - j) :
    frontier j * (1 - 2 * d) = j ∧ 2 * d ≤ 1 - j := by
  have k : j * (d * (2 * (2 - j))) = j * (1 - j) := by rw [hd]
  have n : 0 ≤ (1 - j) * (1 - j) := mul_self_nonneg (1 - j)
  have h2 : 0 < 2 - j := by linarith
  have b : 0 ≤ 1 - j - 2 * d := by
    apply real_cancel h2
    linarith [n, hd]
  refine ⟨?_, by linarith⟩
  unfold frontier
  rw [if_neg (not_lt.mpr hj)]
  linarith [k]

theorem rare_sharp_of_certified {j h d : ℝ} (hj0 : 0 < j) (hj : j < 1 / 3)
    (hh : h * (2 * (1 - j)) = 1 - 3 * j) (hd : d * (5 - 4 * h * h) = 1)
    (cert : ∀ del : ℝ, 0 < del →
      ∃ eta : ℝ, 0 < eta ∧ eta ≤ del ∧ CertifiedInstance j (1 - d + eta)) :
    SharpFrontier j := by
  obtain ⟨a, b⟩ := rare_slack hj0 hj hh hd
  exact sharp_of_certified hj0 a b cert

theorem upper_sharp_of_certified {j d : ℝ} (hj : 1 / 3 ≤ j) (hj1 : j ≤ 1)
    (hd : d * (2 * (2 - j)) = 1 - j)
    (cert : ∀ del : ℝ, 0 < del →
      ∃ eta : ℝ, 0 < eta ∧ eta ≤ del ∧ CertifiedInstance j (1 - d + eta)) :
    SharpFrontier j := by
  obtain ⟨a, b⟩ := upper_slack hj hj1 hd
  have hj0 : 0 < j := by linarith
  exact sharp_of_certified hj0 a b cert

theorem two_state_nonempty (h : Bool) : ∃ a, twoState h a = true :=
  ⟨h, by cases h <;> simp [twoState]⟩

/-- Unconditional sharpness at joint rate one. -/
theorem endpoint_sharp : SharpFrontier 1 := by
  obtain ⟨hx, hy, hJ, hR, hS, f⟩ := endpoint_attained
  have hlt : (1 / 2 : ℝ) < 1 := by linarith
  have attained : RealizedRates 1 1 :=
    ⟨Bool, Bool, inferInstance, inferInstance, twoState, 1 / 2, 1, 1,
      two_state_nonempty, hx, hy, hlt, le_refl 1, hJ, hR, hS⟩
  refine ⟨fun r hr => realized_le_frontier hr, ?_⟩
  intro eps heps
  refine ⟨1, attained, ?_⟩
  rw [f]
  linarith

end BinaryFrontierModel

namespace BinaryFrontierModel

/-! ## Averages over a uniform permutation -/

/-- Equal weights on a finite type. -/
noncomputable def uni (S : Type) [Fintype S] : S → ℝ :=
  fun _ => 1 / (Fintype.card S : ℝ)

theorem card_real_pos (S : Type) [Fintype S] [Nonempty S] :
    (0 : ℝ) < (Fintype.card S : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem uni_lottery (S : Type) [Fintype S] [Nonempty S] : Lottery (uni S) := by
  have hc := card_real_pos S
  refine ⟨fun x => ?_, ?_⟩
  · show (0 : ℝ) ≤ 1 / (Fintype.card S : ℝ)
    exact le_of_lt (one_div_pos.mpr hc)
  · show ∑ _s : S, 1 / (Fintype.card S : ℝ) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hc)

theorem average_uni (S : Type) [Fintype S] (F : S → ℝ) :
    average (uni S) F = 1 / (Fintype.card S : ℝ) * ∑ s, F s := by
  show ∑ s : S, 1 / (Fintype.card S : ℝ) * F s =
    1 / (Fintype.card S : ℝ) * ∑ s, F s
  rw [Finset.mul_sum]

theorem average_scale {W : Type} [Fintype W] (P : W → ℝ) (c : ℝ) (F : W → ℝ) :
    average P (fun h => c * F h) = c * average P F := by
  show ∑ h, P h * (c * F h) = c * ∑ h, P h * F h
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun h _ => mul_left_comm (P h) c (F h))

theorem average_add {W : Type} [Fintype W] (P F G : W → ℝ) :
    average P (fun h => F h + G h) = average P F + average P G := by
  show ∑ h, P h * (F h + G h) = ∑ h, P h * F h + ∑ h, P h * G h
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun h _ => mul_add (P h) (F h) (G h))

theorem shrink {c b : ℝ} (hc : 0 < c) : 1 / c * (c * b) = b := by
  rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hc), one_mul]

/-- Reindexing of permutations by a fixed permutation of the arguments. -/
def precompose {n : ℕ} (t : Equiv (Fin n) (Fin n)) :
    Equiv (Equiv (Fin n) (Fin n)) (Equiv (Fin n) (Fin n)) :=
  Equiv.mk (fun s => Equiv.trans t s) (fun s => Equiv.trans (Equiv.symm t) s)
    (fun s => Equiv.ext (fun i => by simp)) (fun s => Equiv.ext (fun i => by simp))

theorem perm_reindex {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))]
    (t : Equiv (Fin n) (Fin n)) (F : Equiv (Fin n) (Fin n) → ℝ) :
    ∑ s : Equiv (Fin n) (Fin n), F (Equiv.trans t s) =
      ∑ s : Equiv (Fin n) (Fin n), F s :=
  Fintype.sum_equiv (precompose t) (fun s => F (Equiv.trans t s)) F (fun _ => rfl)

theorem perm_point {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (f : Fin n → ℝ)
    (i c : Fin n) :
    ∑ s : Equiv (Fin n) (Fin n), f (s c) = ∑ s : Equiv (Fin n) (Fin n), f (s i) := by
  have e := perm_reindex (Equiv.swap i c) (fun s => f (s c))
  refine e.symm.trans (Finset.sum_congr rfl (fun s _ => ?_))
  show f (s (Equiv.swap i c c)) = f (s i)
  rw [Equiv.swap_apply_right]

/-- Under a uniform permutation every index has a uniform image. -/
theorem perm_single {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (f : Fin n → ℝ)
    (i : Fin n) :
    (n : ℝ) * ∑ s : Equiv (Fin n) (Fin n), f (s i) =
      (Fintype.card (Equiv (Fin n) (Fin n)) : ℝ) * ∑ k, f k := by
  have a1 : ∑ c : Fin n, ∑ s : Equiv (Fin n) (Fin n), f (s c) =
      ∑ _c : Fin n, ∑ s : Equiv (Fin n) (Fin n), f (s i) :=
    Finset.sum_congr rfl (fun c _ => perm_point f i c)
  have a2 : ∑ _c : Fin n, ∑ s : Equiv (Fin n) (Fin n), f (s i) =
      (n : ℝ) * ∑ s : Equiv (Fin n) (Fin n), f (s i) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have b1 : ∑ c : Fin n, ∑ s : Equiv (Fin n) (Fin n), f (s c) =
      ∑ s : Equiv (Fin n) (Fin n), ∑ c : Fin n, f (s c) := Finset.sum_comm
  have b2 : ∑ s : Equiv (Fin n) (Fin n), ∑ c : Fin n, f (s c) =
      ∑ _s : Equiv (Fin n) (Fin n), ∑ k, f k :=
    Finset.sum_congr rfl (fun s _ => Equiv.sum_comp s f)
  have b3 : ∑ _s : Equiv (Fin n) (Fin n), ∑ k, f k =
      (Fintype.card (Equiv (Fin n) (Fin n)) : ℝ) * ∑ k, f k := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (a1.trans a2).symm.trans (b1.trans (b2.trans b3))

theorem spike_sum {n : ℕ} (i : Fin n) (a b : ℝ) :
    ∑ c : Fin n, (a + if c = i then b else 0) = (n : ℝ) * a + b := by
  simp [Finset.sum_add_distrib]

/-- Distinct indices of a uniform permutation, for an indicator f. -/
theorem perm_pair {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (f : Fin n → ℝ)
    (hf : ∀ k, f k * f k = f k) (i k : Fin n) (hik : ¬ i = k) :
    ((n : ℝ) - 1) * ∑ s : Equiv (Fin n) (Fin n), f (s i) * f (s k) =
      (∑ c, f c - 1) * ∑ s : Equiv (Fin n) (Fin n), f (s i) := by
  have same : ∀ c, ¬ c = i → ∑ s : Equiv (Fin n) (Fin n), f (s i) * f (s c) =
      ∑ s : Equiv (Fin n) (Fin n), f (s i) * f (s k) := by
    intro c hc
    have e := perm_reindex (Equiv.swap k c) (fun s => f (s i) * f (s c))
    refine e.symm.trans (Finset.sum_congr rfl (fun s _ => ?_))
    show f (s (Equiv.swap k c i)) * f (s (Equiv.swap k c c)) = f (s i) * f (s k)
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hik (Ne.symm hc)]
  have diag : ∑ s : Equiv (Fin n) (Fin n), f (s i) * f (s i) =
      ∑ s : Equiv (Fin n) (Fin n), f (s i) :=
    Finset.sum_congr rfl (fun s _ => hf (s i))
  have total : ∑ c : Fin n, ∑ s : Equiv (Fin n) (Fin n), f (s i) * f (s c) =
      (∑ c, f c) * ∑ s : Equiv (Fin n) (Fin n), f (s i) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.mul_sum, Equiv.sum_comp s f, mul_comm]
  have parts : ∑ c : Fin n, ∑ s : Equiv (Fin n) (Fin n), f (s i) * f (s c) =
      (n : ℝ) * (∑ s : Equiv (Fin n) (Fin n), f (s i) * f (s k)) +
        ((∑ s : Equiv (Fin n) (Fin n), f (s i)) -
          ∑ s : Equiv (Fin n) (Fin n), f (s i) * f (s k)) := by
    rw [← spike_sum i]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : c = i
    · rw [if_pos hc, hc, diag]
      linarith
    · rw [if_neg hc, same c hc, add_zero]
  linarith

theorem perm_average {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (hn : 0 < n)
    (f : Fin n → ℝ) (i : Fin n) {b : ℝ} (hb : ∑ k, f k = b * n) :
    average (uni (Equiv (Fin n) (Fin n))) (fun s => f (s i)) = b := by
  have : Nonempty (Equiv (Fin n) (Fin n)) := ⟨Equiv.refl _⟩
  have hr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have e := perm_single f i
  rw [hb] at e
  have e1 : ∑ s : Equiv (Fin n) (Fin n), f (s i) =
      (Fintype.card (Equiv (Fin n) (Fin n)) : ℝ) * b :=
    mul_left_cancel₀ (ne_of_gt hr) (by linarith)
  rw [average_uni]
  show 1 / (Fintype.card (Equiv (Fin n) (Fin n)) : ℝ) *
    ∑ s : Equiv (Fin n) (Fin n), f (s i) = b
  rw [e1]
  exact shrink (card_real_pos _)

theorem pair_algebra {u T S n b eta : ℝ} (hn : 2 ≤ n) (hS : u * S = b)
    (hT : (n - 1) * T = (b * n - 1) * S) (he : eta * n = 1) (he2 : eta ≤ 1 / 2) :
    b * b - eta / 2 ≤ u * T := by
  have key : (n - 1) * (u * T) = (b * n - 1) * b := by
    rw [mul_left_comm (n - 1) u T, hT, mul_left_comm u (b * n - 1) S, hS]
  have sq : 0 ≤ (2 * b - 1) * (2 * b - 1) := mul_self_nonneg _
  have g : 0 ≤ (n - 1) * (2 * (u * T) - 2 * (b * b) + eta) := by
    linarith
  have r := real_cancel (by linarith : (0 : ℝ) < n - 1) g
  linarith

/-- Two distinct indices are jointly rejected almost as often as independent ones. -/
theorem perm_pair_average {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (hn : 2 ≤ n)
    (f : Fin n → ℝ) (hf : ∀ k, f k * f k = f k) (i k : Fin n) (hik : ¬ i = k)
    {b eta : ℝ} (hb : ∑ c, f c = b * n) (he : eta * n = 1) (he2 : eta ≤ 1 / 2) :
    b * b - eta / 2 ≤
      average (uni (Equiv (Fin n) (Fin n))) (fun s => f (s i) * f (s k)) := by
  have two : ((2 : ℕ) : ℝ) = 2 := by simp
  have hr : (2 : ℝ) ≤ n := le_of_eq_of_le two.symm (Nat.cast_le.mpr hn)
  have a1 : 1 / (Fintype.card (Equiv (Fin n) (Fin n)) : ℝ) *
      ∑ s : Equiv (Fin n) (Fin n), f (s i) = b :=
    (average_uni (Equiv (Fin n) (Fin n)) (fun s => f (s i))).symm.trans
      (perm_average (by omega) f i hb)
  have p := perm_pair f hf i k hik
  rw [hb] at p
  rw [average_uni]
  exact pair_algebra hr a1 p he he2

theorem affine_average {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (hn : 0 < n)
    (f : Fin n → ℝ) (i k : Fin n) (c0 c1 c2 : ℝ) {b : ℝ} (hb : ∑ c, f c = b * n) :
    average (uni (Equiv (Fin n) (Fin n)))
      (fun s => c0 + (c1 * f (s i) + c2 * f (s k))) =
      c0 + (c1 * b + c2 * b) := by
  have : Nonempty (Equiv (Fin n) (Fin n)) := ⟨Equiv.refl _⟩
  have h0 : average (uni (Equiv (Fin n) (Fin n))) (fun _ => c0) = c0 :=
    lottery_const (uni_lottery (Equiv (Fin n) (Fin n))) c0
  have e1 := average_add (uni (Equiv (Fin n) (Fin n))) (fun _ => c0)
    (fun s => c1 * f (s i) + c2 * f (s k))
  have e2 := average_add (uni (Equiv (Fin n) (Fin n))) (fun s => c1 * f (s i))
    (fun s => c2 * f (s k))
  have e3 := average_scale (uni (Equiv (Fin n) (Fin n))) c1 (fun s => f (s i))
  have e4 := average_scale (uni (Equiv (Fin n) (Fin n))) c2 (fun s => f (s k))
  rw [e1, e2, e3, e4, perm_average hn f i hb, perm_average hn f k hb, h0]

/-! ## Threshold rejection -/

/-- Rejection indicator of a position against the threshold c. -/
noncomputable def rej {n : ℕ} (c : ℕ) (k : Fin n) : ℝ :=
  if k.val < c then 0 else 1

theorem rej_values {n : ℕ} (c : ℕ) (k : Fin n) : rej c k = 0 ∨ rej c k = 1 := by
  by_cases h : k.val < c
  · exact Or.inl (if_pos h)
  · exact Or.inr (if_neg h)

theorem rej_range {n : ℕ} (c : ℕ) (k : Fin n) : 0 ≤ rej c k ∧ rej c k ≤ 1 := by
  rcases rej_values c k with h | h
  · rw [h]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [h]
    exact ⟨zero_le_one, le_rfl⟩

theorem rej_idem {n : ℕ} (c : ℕ) (k : Fin n) : rej c k * rej c k = rej c k := by
  rcases rej_values c k with h | h
  · rw [h, mul_zero]
  · rw [h, mul_one]

theorem rej_range_sum (c n : ℕ) :
    Finset.sum (Finset.range n) (fun i => if i < c then (0 : ℝ) else 1) =
      if n ≤ c then 0 else (n : ℝ) - c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : n < c
    · rw [if_pos (by omega : n ≤ c), if_pos h1, if_pos (by omega : n + 1 ≤ c), add_zero]
    · rw [if_neg h1, if_neg (by omega : ¬ n + 1 ≤ c)]
      by_cases h2 : n ≤ c
      · have e : (n : ℝ) = c := Nat.cast_inj.mpr (by omega)
        rw [if_pos h2, Nat.cast_add, Nat.cast_one]
        linarith
      · rw [if_neg h2, Nat.cast_add, Nat.cast_one]
        linarith

theorem rej_sum {n c : ℕ} (hc : c ≤ n) : ∑ k : Fin n, rej c k = (n : ℝ) - c := by
  have e : ∑ k : Fin n, rej c k =
      Finset.sum (Finset.range n) (fun i => if i < c then (0 : ℝ) else 1) :=
    Fin.sum_univ_eq_sum_range (fun i => if i < c then (0 : ℝ) else 1) n
  rw [e, rej_range_sum]
  by_cases h : n ≤ c
  · have e1 : (n : ℝ) = c := Nat.cast_inj.mpr (Nat.le_antisymm h hc)
    rw [if_pos h]
    linarith
  · rw [if_neg h]

/-! ## The rare-purchase instance

A state is (t, o, p, s).  The bit t marks the A states, o orients the Z pairs, p
orients the single Y pair and s is a permutation of n positions.  The X action i is
accepted when s i lies below the type threshold, Y endpoints are accepted only on B
states, and the Z pair i is single when s i lies below m.  Sharing o and s across the
Z pairs is a simplification of the prose construction. -/

def thresh (K L : ℕ) (t : Bool) : ℕ := cond t K L

def accepts (n K L m : ℕ) (h : Bool × Bool × Bool × (Equiv (Fin n) (Fin n)))
    (a : Sum (Fin n) (Sum Bool (Fin n × Bool))) : Bool :=
  Sum.elim (fun i : Fin n => decide ((h.2.2.2 i).val < thresh K L h.1))
    (Sum.elim (fun b : Bool => cond h.1 false (decide (h.2.2.1 = b)))
      (fun q : Fin n × Bool =>
        decide ((h.2.2.2 q.1).val < m) && decide (h.2.1 = q.2))) a

theorem accept_x {n K L m : ℕ} (t o p : Bool) (s : Equiv (Fin n) (Fin n)) (i : Fin n) :
    hit (accepts n K L m) (t, o, p, s) (Sum.inl i) = 1 - rej (thresh K L t) (s i) := by
  show (if decide ((s i).val < thresh K L t) = true then (1 : ℝ) else 0) =
    1 - (if (s i).val < thresh K L t then (0 : ℝ) else 1)
  by_cases hk : (s i).val < thresh K L t <;> simp [hk]

theorem accept_y_empty {n K L m : ℕ} (o p b : Bool) (s : Equiv (Fin n) (Fin n)) :
    hit (accepts n K L m) (true, o, p, s) (Sum.inr (Sum.inl b)) = 0 := by
  show (if false = true then (1 : ℝ) else 0) = 0
  simp

theorem accept_y_single {n K L m : ℕ} (o p b : Bool) (s : Equiv (Fin n) (Fin n)) :
    hit (accepts n K L m) (false, o, p, s) (Sum.inr (Sum.inl b)) =
      if p = b then 1 else 0 := by
  show (if decide (p = b) = true then (1 : ℝ) else 0) = if p = b then 1 else 0
  cases p <;> cases b <;> simp

theorem accept_z {n K L m : ℕ} (t o p b : Bool) (s : Equiv (Fin n) (Fin n))
    (i : Fin n) :
    hit (accepts n K L m) (t, o, p, s) (Sum.inr (Sum.inr (i, b))) =
      if o = b then 1 - rej m (s i) else 0 := by
  show (if (decide ((s i).val < m) && decide (o = b)) = true then (1 : ℝ) else 0) =
    if o = b then 1 - (if (s i).val < m then (0 : ℝ) else 1) else 0
  by_cases hk : (s i).val < m <;> cases o <;> cases b <;> simp [hk]

/-- On a B state a fixed Y endpoint is accepted under exactly one Y orientation. -/
theorem y_flip {n K L m : ℕ} (o b : Bool) (s : Equiv (Fin n) (Fin n)) :
    hit (accepts n K L m) (false, o, true, s) (Sum.inr (Sum.inl b)) +
      hit (accepts n K L m) (false, o, false, s) (Sum.inr (Sum.inl b)) = 1 := by
  rw [accept_y_single, accept_y_single]
  cases b <;> simp

/-- A fixed Z endpoint is accepted under exactly one Z orientation when its pair is
    single and under none otherwise. -/
theorem z_flip {n K L m : ℕ} (t p b : Bool) (s : Equiv (Fin n) (Fin n)) (i : Fin n) :
    hit (accepts n K L m) (t, true, p, s) (Sum.inr (Sum.inr (i, b))) +
      hit (accepts n K L m) (t, false, p, s) (Sum.inr (Sum.inr (i, b))) =
      1 - rej m (s i) := by
  rw [accept_z, accept_z]
  cases b <;> simp

theorem witness_nonempty {n K L m : ℕ} (hn : 0 < n) (hK : 0 < K) (hL : 0 < L)
    (h : Bool × Bool × Bool × (Equiv (Fin n) (Fin n))) :
    ∃ a, accepts n K L m h a = true := by
  obtain ⟨t, o, p, s⟩ := h
  refine ⟨Sum.inl (s.symm ⟨0, hn⟩), ?_⟩
  show decide ((s (s.symm ⟨0, hn⟩)).val < thresh K L t) = true
  rw [Equiv.apply_symm_apply]
  cases t
  · exact decide_eq_true hL
  · exact decide_eq_true hK

/-! ## Feasible policies of the instance -/

theorem uniform_miss {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (s : Equiv (Fin n) (Fin n))
    {b : ℝ} (hb : ∑ k, f k = b * n) :
    ∑ i, uni (Fin n) i * (1 - f (s i)) = 1 - b := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have e0 : ∑ i, uni (Fin n) i * (1 - f (s i)) =
      (∑ i, uni (Fin n) i) - ∑ i, uni (Fin n) i * f (s i) :=
    miss_sum (uni (Fin n)) (fun i => f (s i))
  have e2 : ∑ i, uni (Fin n) i * f (s i) =
      1 / (Fintype.card (Fin n) : ℝ) * ∑ i, f (s i) :=
    average_uni (Fin n) (fun i => f (s i))
  have e1 : ∑ i, uni (Fin n) i * f (s i) = b := by
    rw [e2, Equiv.sum_comp s f, hb, Fintype.card_fin, mul_comm b]
    exact shrink (Nat.cast_pos.mpr hn)
  rw [e0, (uni_lottery (Fin n)).2, e1]

theorem uniform_x {n K L m : ℕ} (hn : 0 < n) (t o p : Bool) (s : Equiv (Fin n) (Fin n)) {g : ℝ}
    (hc : thresh K L t ≤ n) (hg : (n : ℝ) - (thresh K L t : ℕ) = g * n) :
    ∑ i, uni (Fin n) i * hit (accepts n K L m) (t, o, p, s) (Sum.inl i) = 1 - g := by
  have e : ∑ i, uni (Fin n) i * hit (accepts n K L m) (t, o, p, s) (Sum.inl i) =
      ∑ i, uni (Fin n) i * (1 - rej (thresh K L t) (s i)) :=
    Finset.sum_congr rfl (fun i _ => by rw [accept_x])
  exact e.trans (uniform_miss hn (rej (thresh K L t)) s ((rej_sum hc).trans hg))

theorem witness_free {n K L m : ℕ} (hn : 0 < n) {g : ℝ} (hg : g ≤ 1 / 2)
    (hK : K ≤ n) (hL : L ≤ n) (hA : (n : ℝ) - K = g * n)
    (hB : (n : ℝ) - L = 1 / 2 * n) : FreeGuarantee (accepts n K L m) (1 / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine free_intro (accepts n K L m) (uni (Fin n)) (fun i => Sum.inl i)
    (uni_lottery (Fin n)) (fun h => ?_)
  obtain ⟨t, o, p, s⟩ := h
  cases t
  · have l : (1 : ℝ) / 2 ≤ 1 - 1 / 2 := by linarith
    exact le_of_le_of_eq l
      (uniform_x (K := K) (L := L) (m := m) hn false o p s hL hB).symm
  · have l : (1 : ℝ) / 2 ≤ 1 - g := by linarith
    exact le_of_le_of_eq l
      (uniform_x (K := K) (L := L) (m := m) hn true o p s hK hA).symm

theorem witness_paid {n K L m : ℕ} (hn : 0 < n) (hm : m ≤ n) {y : ℝ}
    (hZ : (n : ℝ) - m = (1 - y) * n) : PaidGuarantee (accepts n K L m) y := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine paid_intro (accepts n K L m) (uni (Fin n)) (fun _ h => h.2.1)
    (fun i r => Sum.inr (Sum.inr (i, r))) (uni_lottery (Fin n)) (fun h => ?_)
  obtain ⟨t, o, p, s⟩ := h
  have e0 : ∑ i, uni (Fin n) i *
      hit (accepts n K L m) (t, o, p, s) (Sum.inr (Sum.inr (i, o))) =
      ∑ i, uni (Fin n) i * (1 - rej m (s i)) :=
    Finset.sum_congr rfl (fun i _ => by rw [accept_z, if_pos rfl])
  have e := e0.trans (uniform_miss hn (rej m) s ((rej_sum hm).trans hZ))
  have l : y ≤ 1 - (1 - y) := by linarith
  exact le_of_le_of_eq l e.symm

/-- Mixing a free lottery with an independent paid lottery is a joint policy. -/
theorem joint_intro {W A I K : Type} [hI : Fintype I] [hK : Fintype K]
    (acc : W → A → Bool) (mu : I → ℝ) (free : I → A) (lam : K → ℝ)
    (ask : K → W → Bool) (dec : K → Bool → A) {q v : ℝ} (hmu : Lottery mu)
    (hlam : Lottery lam) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hv : ∀ h, v ≤ (1 - q) * (∑ i, mu i * hit acc h (free i)) +
      q * (∑ k, lam k * hit acc h (dec k (ask k h)))) : JointGuarantee acc q v := by
  have hS : SeparateGuarantee acc 0 0 q v :=
    ⟨I, hI, mu, free, K, hK, lam, ask, dec, hmu, hlam,
      fun h => Finset.sum_nonneg
        (fun i _ => mul_nonneg (hmu.1 i) (hit_nonneg acc h _)),
      fun h => Finset.sum_nonneg
        (fun k _ => mul_nonneg (hlam.1 k) (hit_nonneg acc h _)),
      h0, h1, hv⟩
  exact joint_of_refit acc (refit_of_separate acc hS)

theorem unit_lottery : Lottery (fun _ : Unit => (1 : ℝ)) :=
  ⟨fun _ => zero_le_one, by simp⟩

/-- Uniform X when unpaid and the Y pair when paid attain (1 + j) / 2 everywhere. -/
theorem witness_joint {n K L m : ℕ} (hn : 0 < n) {j g : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1)
    (hg : g * (2 * (1 - j)) = 1 - 3 * j) (hK : K ≤ n) (hL : L ≤ n)
    (hA : (n : ℝ) - K = g * n) (hB : (n : ℝ) - L = 1 / 2 * n) :
    JointGuarantee (accepts n K L m) j ((1 + j) / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine joint_intro (accepts n K L m) (uni (Fin n)) (fun i => Sum.inl i)
    (fun _ : Unit => (1 : ℝ)) (fun _ h => h.2.2.1) (fun _ r => Sum.inr (Sum.inl r))
    (uni_lottery (Fin n)) unit_lottery hj0 hj1 (fun h => ?_)
  obtain ⟨t, o, p, s⟩ := h
  have e : ∑ _k : Unit, (1 : ℝ) *
      hit (accepts n K L m) (t, o, p, s) (Sum.inr (Sum.inl p)) =
      hit (accepts n K L m) (t, o, p, s) (Sum.inr (Sum.inl p)) :=
    lottery_const unit_lottery _
  show (1 + j) / 2 ≤ (1 - j) *
      (∑ i, uni (Fin n) i * hit (accepts n K L m) (t, o, p, s) (Sum.inl i)) +
    j * (∑ _k : Unit, (1 : ℝ) *
      hit (accepts n K L m) (t, o, p, s) (Sum.inr (Sum.inl p)))
  rw [e]
  cases t
  · rw [uniform_x (K := K) (L := L) (m := m) hn false o p s hL hB,
      accept_y_single, if_pos rfl]
    linarith
  · rw [uniform_x (K := K) (L := L) (m := m) hn true o p s hK hA, accept_y_empty]
    linarith

/-! ## Priors on the instance -/

noncomputable def typeWeight (a : ℝ) (t : Bool) : ℝ := cond t a (1 - a)

/-- Weight a on the A states and 1 - a on the B states, uniform within each type. -/
noncomputable def mix (n : ℕ) [Fintype (Equiv (Fin n) (Fin n))] (a : ℝ) :
    Bool × Bool × Bool × (Equiv (Fin n) (Fin n)) → ℝ :=
  fun h => typeWeight a h.1 * (1 / 4 * uni (Equiv (Fin n) (Fin n)) h.2.2.2)

/-- Average over the two orientation bits. -/
noncomputable def layer {n : ℕ}
    (F : Bool × Bool × Bool × (Equiv (Fin n) (Fin n)) → ℝ)
    (t : Bool) (s : Equiv (Fin n) (Fin n)) : ℝ :=
  (F (t, true, true, s) + F (t, true, false, s) +
    (F (t, false, true, s) + F (t, false, false, s))) / 4

theorem mix_average {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (a : ℝ)
    (F : Bool × Bool × Bool × (Equiv (Fin n) (Fin n)) → ℝ) :
    average (mix n a) F = a * average (uni (Equiv (Fin n) (Fin n))) (layer F true) +
      (1 - a) * average (uni (Equiv (Fin n) (Fin n))) (layer F false) := by
  have e : average (mix n a) F = ∑ t : Bool, ∑ o : Bool, ∑ p : Bool,
      ∑ s : Equiv (Fin n) (Fin n),
        typeWeight a t * (1 / 4 * uni (Equiv (Fin n) (Fin n)) s) * F (t, o, p, s) := by
    show ∑ h : Bool × Bool × Bool × (Equiv (Fin n) (Fin n)), mix n a h * F h = _
    simp only [Fintype.sum_prod_type]
    rfl
  have c : ∀ t : Bool, (∑ o : Bool, ∑ p : Bool, ∑ s : Equiv (Fin n) (Fin n),
        typeWeight a t * (1 / 4 * uni (Equiv (Fin n) (Fin n)) s) * F (t, o, p, s)) =
      typeWeight a t * average (uni (Equiv (Fin n) (Fin n))) (layer F t) := by
    intro t
    show _ = typeWeight a t *
      ∑ s : Equiv (Fin n) (Fin n), uni (Equiv (Fin n) (Fin n)) s * layer F t s
    simp only [Fintype.sum_bool]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    unfold layer
    linarith
  have w1 : typeWeight a true = a := rfl
  have w0 : typeWeight a false = 1 - a := rfl
  rw [e, Fintype.sum_bool, c true, c false, w1, w0]

theorem mix_zero {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))]
    (F : Bool × Bool × Bool × (Equiv (Fin n) (Fin n)) → ℝ) :
    average (mix n 0) F = average (uni (Equiv (Fin n) (Fin n))) (layer F false) := by
  rw [mix_average]
  linarith

theorem mix_lottery {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))] {a : ℝ} (h0 : 0 ≤ a)
    (h1 : a ≤ 1) : Lottery (mix n a) := by
  have : Nonempty (Equiv (Fin n) (Fin n)) := ⟨Equiv.refl _⟩
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨t, o, p, s⟩ := h
    have w : 0 ≤ typeWeight a t := by
      cases t
      · show (0 : ℝ) ≤ 1 - a
        linarith
      · exact h0
    show 0 ≤ typeWeight a t * (1 / 4 * uni (Equiv (Fin n) (Fin n)) s)
    exact mul_nonneg w
      (mul_nonneg (by linarith) ((uni_lottery (Equiv (Fin n) (Fin n))).1 s))
  · have one : ∀ t : Bool, average (uni (Equiv (Fin n) (Fin n)))
        (layer (fun _ => (1 : ℝ)) t) = 1 := by
      intro t
      have e1 : average (uni (Equiv (Fin n) (Fin n))) (layer (fun _ => (1 : ℝ)) t) =
          average (uni (Equiv (Fin n) (Fin n))) (fun _ => (1 : ℝ)) :=
        average_congr (fun s => by
          show ((1 : ℝ) + 1 + (1 + 1)) / 4 = 1
          linarith)
      exact e1.trans (lottery_const (uni_lottery (Equiv (Fin n) (Fin n))) 1)
    have e : ∑ h, mix n a h = average (mix n a) (fun _ => (1 : ℝ)) := by
      show ∑ h, mix n a h = ∑ h, mix n a h * 1
      exact Finset.sum_congr rfl (fun h _ => (mul_one _).symm)
    rw [e, mix_average, one true, one false]
    linarith

theorem mix_pos {n : ℕ} [Fintype (Equiv (Fin n) (Fin n))] {a : ℝ} (h0 : 0 < a)
    (h1 : a < 1) (h : Bool × Bool × Bool × (Equiv (Fin n) (Fin n))) :
    0 < mix n a h := by
  have : Nonempty (Equiv (Fin n) (Fin n)) := ⟨Equiv.refl _⟩
  obtain ⟨t, o, p, s⟩ := h
  have w : 0 < typeWeight a t := by
    cases t
    · show (0 : ℝ) < 1 - a
      linarith
    · exact h0
  have u : 0 < uni (Equiv (Fin n) (Fin n)) s := by
    show (0 : ℝ) < 1 / (Fintype.card (Equiv (Fin n) (Fin n)) : ℝ)
    exact one_div_pos.mpr (card_real_pos _)
  show 0 < typeWeight a t * (1 / 4 * uni (Equiv (Fin n) (Fin n)) s)
  exact mul_pos w (mul_pos (by linarith) u)

/-- Every singleton succeeds with probability at most one half on the B states. -/
theorem witness_singleton {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (hn : 0 < n)
    (hL : L ≤ n) (hB : (n : ℝ) - L = 1 / 2 * n)
    (a : Sum (Fin n) (Sum Bool (Fin n × Bool))) :
    average (mix n 0) (fun h => hit (accepts n K L m) h a) ≤ 1 / 2 := by
  have : Nonempty (Equiv (Fin n) (Fin n)) := ⟨Equiv.refl _⟩
  rw [mix_zero]
  rcases a with i | b | ⟨i, b⟩
  · have hb : ∑ c : Fin n, rej L c = 1 / 2 * n := (rej_sum hL).trans hB
    have e : average (uni (Equiv (Fin n) (Fin n)))
        (layer (fun h => hit (accepts n K L m) h (Sum.inl i)) false) =
        average (uni (Equiv (Fin n) (Fin n)))
          (fun s => 1 + ((-1) * rej L (s i) + 0 * rej L (s i))) :=
      average_congr (fun s => by
        have q : ∀ o p : Bool, hit (accepts n K L m) (false, o, p, s) (Sum.inl i) =
            1 - rej L (s i) := fun o p => accept_x false o p s i
        simp only [layer, q]
        linarith)
    rw [e, affine_average hn (rej L) i i 1 (-1) 0 hb]
    linarith
  · refine average_le (uni_lottery (Equiv (Fin n) (Fin n))) (fun s => ?_)
    have q1 := y_flip (K := K) (L := L) (m := m) true b s
    have q2 := y_flip (K := K) (L := L) (m := m) false b s
    simp only [layer]
    linarith
  · refine average_le (uni_lottery (Equiv (Fin n) (Fin n))) (fun s => ?_)
    have r := (rej_range m (s i)).1
    have q1 := z_flip (K := K) (L := L) (m := m) false true b s i
    have q2 := z_flip (K := K) (L := L) (m := m) false false b s i
    simp only [layer]
    linarith

/-! ## The refitting obstruction -/

theorem bool_self (b : Bool) : ¬ b = not b := by
  cases b <;> simp

theorem bool_flip (o b : Bool) : ¬ o = b → o = not b := by
  cases o <;> cases b <;> simp

/-- A question realizing the coverage of an oppositely oriented Z list reveals the
    orientation bit whenever the relevant pair is single. -/
theorem answer_forced {n K L m : ℕ}
    (f : Bool × Bool × Bool × (Equiv (Fin n) (Fin n)) → Bool)
    (d : Bool → Sum (Fin n) (Sum Bool (Fin n × Bool))) (i k : Fin n) (b : Bool)
    (hd0 : d false = Sum.inr (Sum.inr (i, b)))
    (hd1 : d true = Sum.inr (Sum.inr (k, not b)))
    (hf : ∀ h, hit (accepts n K L m) h (d (f h)) =
      cover (accepts n K L m) h (d false) (d true))
    (t o p : Bool) (s : Equiv (Fin n) (Fin n))
    (occ : rej m (s (if o = b then i else k)) = 0) :
    f (t, o, p, s) = if o = b then false else true := by
  have q := hf (t, o, p, s)
  unfold cover at q
  rw [hd0, hd1] at q
  by_cases hob : o = b
  · rw [if_pos hob] at occ ⊢
    have ne : ¬ o = not b := fun h => bool_self b (hob.symm.trans h)
    have z1 : hit (accepts n K L m) (t, o, p, s) (Sum.inr (Sum.inr (i, b))) = 1 := by
      rw [accept_z, if_pos hob, occ, sub_zero]
    have z2 : hit (accepts n K L m) (t, o, p, s) (Sum.inr (Sum.inr (k, not b))) = 0 := by
      rw [accept_z, if_neg ne]
    rw [z1, z2] at q
    cases hv : f (t, o, p, s) with
    | false => rfl
    | true =>
      rw [hv, hd1, z2] at q
      exfalso
      linarith
  · rw [if_neg hob] at occ ⊢
    have nb : o = not b := bool_flip o b hob
    have z1 : hit (accepts n K L m) (t, o, p, s) (Sum.inr (Sum.inr (i, b))) = 0 := by
      rw [accept_z, if_neg hob]
    have z2 : hit (accepts n K L m) (t, o, p, s) (Sum.inr (Sum.inr (k, not b))) = 1 := by
      rw [accept_z, if_pos nb, occ, sub_zero]
    rw [z1, z2] at q
    cases hv : f (t, o, p, s) with
    | true => rfl
    | false =>
      rw [hv, hd0, z1] at q
      exfalso
      linarith

/-- Flipping the Y orientation leaves a forced answer unchanged, so a Y decoder wins
    on only one of the two B states. -/
theorem y_decoder_layer {n K L m : ℕ}
    (f : Bool × Bool × Bool × (Equiv (Fin n) (Fin n)) → Bool)
    (d : Bool → Sum (Fin n) (Sum Bool (Fin n × Bool))) (i k : Fin n) (b : Bool)
    (hd0 : d false = Sum.inr (Sum.inr (i, b)))
    (hd1 : d true = Sum.inr (Sum.inr (k, not b)))
    (hf : ∀ h, hit (accepts n K L m) h (d (f h)) =
      cover (accepts n K L m) h (d false) (d true))
    (e : Bool → Bool) (o : Bool) (s : Equiv (Fin n) (Fin n)) :
    hit (accepts n K L m) (false, o, true, s)
        (Sum.inr (Sum.inl (e (f (false, o, true, s))))) +
      hit (accepts n K L m) (false, o, false, s)
        (Sum.inr (Sum.inl (e (f (false, o, false, s))))) ≤
      1 + rej m (s (if o = b then i else k)) := by
  rcases rej_values m (s (if o = b then i else k)) with h0 | h1
  · have c := y_flip (K := K) (L := L) (m := m) o
      (e (if o = b then false else true)) s
    rw [answer_forced f d i k b hd0 hd1 hf false o true s h0,
      answer_forced f d i k b hd0 hd1 hf false o false s h0, h0]
    linarith
  · have u1 := hit_le_one (accepts n K L m) (false, o, true, s)
      (Sum.inr (Sum.inl (e (f (false, o, true, s)))))
    have u2 := hit_le_one (accepts n K L m) (false, o, false, s)
      (Sum.inr (Sum.inl (e (f (false, o, false, s)))))
    rw [h1]
    linarith

/-- Any refitted decoder with Y range has B-average success at most 1 - y / 2. -/
theorem witness_y_decoder {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (hn : 0 < n)
    (hm : m ≤ n) {y : ℝ} (hZ : (n : ℝ) - m = (1 - y) * n)
    (f : Bool × Bool × Bool × (Equiv (Fin n) (Fin n)) → Bool)
    (d : Bool → Sum (Fin n) (Sum Bool (Fin n × Bool))) (i k : Fin n) (b : Bool)
    (hd0 : d false = Sum.inr (Sum.inr (i, b)))
    (hd1 : d true = Sum.inr (Sum.inr (k, not b)))
    (hf : ∀ h, hit (accepts n K L m) h (d (f h)) =
      cover (accepts n K L m) h (d false) (d true))
    (e : Bool → Bool) :
    average (mix n 0)
      (fun h => hit (accepts n K L m) h (Sum.inr (Sum.inl (e (f h))))) ≤
      1 - y / 2 := by
  have : Nonempty (Equiv (Fin n) (Fin n)) := ⟨Equiv.refl _⟩
  rw [mix_zero]
  have hb : ∑ c : Fin n, rej m c = (1 - y) * n := (rej_sum hm).trans hZ
  have a1 := affine_average hn (rej m) (if true = b then i else k)
    (if false = b then i else k) (1 / 2) (1 / 4) (1 / 4) hb
  have a2 : average (uni (Equiv (Fin n) (Fin n)))
      (layer (fun h => hit (accepts n K L m) h (Sum.inr (Sum.inl (e (f h))))) false) ≤
      average (uni (Equiv (Fin n) (Fin n)))
        (fun s => 1 / 2 + (1 / 4 * rej m (s (if true = b then i else k)) +
          1 / 4 * rej m (s (if false = b then i else k)))) :=
    average_mono (uni_lottery (Equiv (Fin n) (Fin n))) (fun s => by
      have q1 := y_decoder_layer f d i k b hd0 hd1 hf e true s
      have q2 := y_decoder_layer f d i k b hd0 hd1 hf e false s
      simp only [layer]
      linarith)
  exact le_trans a2 (le_of_eq (a1.trans (by linarith)))

/-- The certificate of the instance, reduced to three explicit statements about
    average coverage of two-action lists. -/
theorem witness_certificate_of_lists {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))]
    (hn : 0 < n) {j g r y : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1)
    (hg : g * (2 * (1 - j)) = 1 - 3 * j) (hg2 : g ≤ 1 / 2) (hr0 : 0 < r) (hr1 : r < 1)
    (hy : 2 / 3 ≤ y) (hK : K ≤ n) (hL : L ≤ n) (hm : m ≤ n)
    (hA : (n : ℝ) - K = g * n) (hB : (n : ℝ) - L = 1 / 2 * n)
    (hZ : (n : ℝ) - m = (1 - y) * n)
    (hlist : ∀ a b, average (mix n r) (fun h => cover (accepts n K L m) h a b) ≤ y)
    (hforce : ∀ a b, average (mix n r) (fun h => cover (accepts n K L m) h a b) = y →
      ∃ (i k : Fin n) (c : Bool),
        a = Sum.inr (Sum.inr (i, c)) ∧ b = Sum.inr (Sum.inr (k, not c)))
    (hhalf : ∀ a b : Sum (Fin n) (Sum Bool (Fin n × Bool)), (∀ c0 c1 : Bool,
        ¬ (a = Sum.inr (Sum.inl c0) ∧ b = Sum.inr (Sum.inl c1))) →
      average (mix n 0) (fun h => cover (accepts n K L m) h a b) ≤ y) :
    Certificate (accepts n K L m) (mix n 0) (mix n r) j y := by
  have lB : Lottery (mix n 0) := mix_lottery le_rfl zero_le_one
  unfold Certificate
  refine ⟨lB, mix_lottery (le_of_lt hr0) (le_of_lt hr1), mix_pos hr0 hr1,
    witness_free hn hg2 hK hL hA hB, witness_singleton hn hL hB,
    witness_paid hn hm hZ, hlist, witness_joint hn hj0 hj1 hg hK hL hA hB, ?_⟩
  intro f d hdy hf e
  obtain ⟨i, k, c, h0, h1⟩ := hforce _ _ hdy
  by_cases hY : ∃ c0 c1 : Bool,
      e false = Sum.inr (Sum.inl c0) ∧ e true = Sum.inr (Sum.inl c1)
  · obtain ⟨c0, c1, e0, e1⟩ := hY
    obtain ⟨u, hu⟩ : ∃ u : Bool → Bool, ∀ v, e v = Sum.inr (Sum.inl (u v)) := by
      refine ⟨fun v => cond v c1 c0, fun v => ?_⟩
      cases v
      · exact e0
      · exact e1
    have cap := witness_y_decoder hn hm hZ f d i k c h0 h1 hf u
    have same : average (mix n 0) (fun h => hit (accepts n K L m) h (e (f h))) =
        average (mix n 0)
          (fun h => hit (accepts n K L m) h (Sum.inr (Sum.inl (u (f h))))) :=
      average_congr (fun h => by rw [hu])
    rw [same]
    linarith
  · exact le_trans (average_paid_le_cover (accepts n K L m) lB e f)
      (hhalf _ _ (fun c0 c1 hh => hY ⟨c0, c1, hh.1, hh.2⟩))

/-! ## Joint misses of two-action lists -/

/-- Joint miss of a list of two actions in a state. -/
noncomputable def miss2 (n K L m : ℕ) (a b : Sum (Fin n) (Sum Bool (Fin n × Bool)))
    (h : Bool × Bool × Bool × (Equiv (Fin n) (Fin n))) : ℝ :=
  (1 - hit (accepts n K L m) h a) * (1 - hit (accepts n K L m) h b)

theorem miss2_comm {n K L m : ℕ} (a b : Sum (Fin n) (Sum Bool (Fin n × Bool))) :
    miss2 n K L m a b = miss2 n K L m b a :=
  funext (fun h => by
    unfold miss2
    exact mul_comm _ _)

theorem miss2_nonneg {n K L m : ℕ} (a b : Sum (Fin n) (Sum Bool (Fin n × Bool)))
    (h : Bool × Bool × Bool × (Equiv (Fin n) (Fin n))) : 0 ≤ miss2 n K L m a b h := by
  have ha := hit_le_one (accepts n K L m) h a
  have hb := hit_le_one (accepts n K L m) h b
  unfold miss2
  exact mul_nonneg (by linarith) (by linarith)

theorem average_compl {W : Type} [Fintype W] {P : W → ℝ} (hP : Lottery P)
    (F : W → ℝ) : average P (fun h => 1 - F h) = 1 - average P F := by
  have e := miss_sum P F
  rw [hP.2] at e
  exact e

theorem cover_average {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))] {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (a b : Sum (Fin n) (Sum Bool (Fin n × Bool))) :
    average (mix n r) (fun h => cover (accepts n K L m) h a b) =
      1 - average (mix n r) (miss2 n K L m a b) := by
  have e := average_compl (mix_lottery (n := n) h0 h1) (miss2 n K L m a b)
  exact e

/-- The orientation average may start from either Z orientation. -/
theorem layer_turn {n : ℕ}
    (F : Bool × Bool × Bool × (Equiv (Fin n) (Fin n)) → ℝ) (t c : Bool)
    (s : Equiv (Fin n) (Fin n)) :
    layer F t s = (F (t, c, true, s) + F (t, c, false, s) +
      (F (t, not c, true, s) + F (t, not c, false, s))) / 4 := by
  cases c
  · show (F (t, true, true, s) + F (t, true, false, s) +
      (F (t, false, true, s) + F (t, false, false, s))) / 4 =
      (F (t, false, true, s) + F (t, false, false, s) +
        (F (t, true, true, s) + F (t, true, false, s))) / 4
    linarith
  · exact rfl

theorem layer_miss_nonneg {n K L m : ℕ} (a b : Sum (Fin n) (Sum Bool (Fin n × Bool)))
    (t : Bool) (s : Equiv (Fin n) (Fin n)) : 0 ≤ layer (miss2 n K L m a b) t s := by
  have h1 := miss2_nonneg (K := K) (L := L) (m := m) a b (t, true, true, s)
  have h2 := miss2_nonneg (K := K) (L := L) (m := m) a b (t, true, false, s)
  have h3 := miss2_nonneg (K := K) (L := L) (m := m) a b (t, false, true, s)
  have h4 := miss2_nonneg (K := K) (L := L) (m := m) a b (t, false, false, s)
  simp only [layer]
  linarith

theorem miss_x {n K L m : ℕ} (t o p : Bool) (s : Equiv (Fin n) (Fin n)) (i : Fin n) :
    1 - hit (accepts n K L m) (t, o, p, s) (Sum.inl i) = rej (thresh K L t) (s i) := by
  rw [accept_x]
  linarith

/-- A fixed Y or Z endpoint is accepted under at most half of the orientations. -/
theorem orient_half {n K L m : ℕ} (t : Bool) (c : Sum Bool (Fin n × Bool))
    (s : Equiv (Fin n) (Fin n)) :
    hit (accepts n K L m) (t, true, true, s) (Sum.inr c) +
      hit (accepts n K L m) (t, true, false, s) (Sum.inr c) +
      (hit (accepts n K L m) (t, false, true, s) (Sum.inr c) +
        hit (accepts n K L m) (t, false, false, s) (Sum.inr c)) ≤ 2 := by
  rcases c with b | ⟨i, b⟩
  · cases t
    · have q1 := y_flip (K := K) (L := L) (m := m) true b s
      have q2 := y_flip (K := K) (L := L) (m := m) false b s
      linarith
    · rw [accept_y_empty, accept_y_empty, accept_y_empty, accept_y_empty]
      linarith
  · have r := (rej_range m (s i)).1
    have q1 := z_flip (K := K) (L := L) (m := m) t true b s i
    have q2 := z_flip (K := K) (L := L) (m := m) t false b s i
    linarith

/-- An X action with a Y or Z endpoint misses at least half as often as X alone.
    No independence between the X and Z occupancies is used. -/
theorem x_other_bound {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (hn : 0 < n)
    (t : Bool) (i : Fin n) (c : Sum Bool (Fin n × Bool)) {b : ℝ}
    (hb : ∑ k : Fin n, rej (thresh K L t) k = b * n) :
    b / 2 ≤ average (uni (Equiv (Fin n) (Fin n)))
      (layer (miss2 n K L m (Sum.inl i) (Sum.inr c)) t) := by
  have : Nonempty (Equiv (Fin n) (Fin n)) := ⟨Equiv.refl _⟩
  have e := affine_average hn (rej (thresh K L t)) i i 0 (1 / 2) 0 hb
  have l : average (uni (Equiv (Fin n) (Fin n)))
      (fun s => 0 + (1 / 2 * rej (thresh K L t) (s i) +
        0 * rej (thresh K L t) (s i))) ≤
      average (uni (Equiv (Fin n) (Fin n)))
        (layer (miss2 n K L m (Sum.inl i) (Sum.inr c)) t) :=
    average_mono (uni_lottery (Equiv (Fin n) (Fin n))) (fun s => by
      have h1 := orient_half (K := K) (L := L) (m := m) t c s
      have h0 := (rej_range (thresh K L t) (s i)).1
      have q := mul_nonneg h0 (sub_nonneg.mpr h1)
      simp only [layer, miss2, miss_x]
      linarith)
  have l2 := le_trans (le_of_eq e.symm) l
  linarith

theorem xx_layer {n K L m : ℕ} (t : Bool) (s : Equiv (Fin n) (Fin n)) (i k : Fin n) :
    layer (miss2 n K L m (Sum.inl i) (Sum.inl k)) t s =
      rej (thresh K L t) (s i) * rej (thresh K L t) (s k) := by
  simp only [layer, miss2, miss_x]
  linarith

/-- Two X actions, equal or distinct. -/
theorem xx_bound {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (hn : 2 ≤ n)
    (t : Bool) (i k : Fin n) {b eta : ℝ}
    (hb : ∑ c : Fin n, rej (thresh K L t) c = b * n) (he : eta * n = 1)
    (he2 : eta ≤ 1 / 2) (he0 : 0 ≤ eta) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    b * b - eta / 2 ≤ average (uni (Equiv (Fin n) (Fin n)))
      (layer (miss2 n K L m (Sum.inl i) (Sum.inl k)) t) := by
  have e : average (uni (Equiv (Fin n) (Fin n)))
      (layer (miss2 n K L m (Sum.inl i) (Sum.inl k)) t) =
      average (uni (Equiv (Fin n) (Fin n)))
        (fun s => rej (thresh K L t) (s i) * rej (thresh K L t) (s k)) :=
    average_congr (fun s => xx_layer t s i k)
  by_cases hik : i = k
  · have e2 : average (uni (Equiv (Fin n) (Fin n)))
        (fun s => rej (thresh K L t) (s i) * rej (thresh K L t) (s k)) =
        average (uni (Equiv (Fin n) (Fin n))) (fun s => rej (thresh K L t) (s i)) :=
      average_congr (fun s => by
        show rej (thresh K L t) (s i) * rej (thresh K L t) (s k) =
          rej (thresh K L t) (s i)
        rw [← hik]
        exact rej_idem (thresh K L t) (s i))
    have e3 := perm_average (by omega) (rej (thresh K L t)) i hb
    have e4 := e.trans (e2.trans e3)
    have q := mul_nonneg hb0 (by linarith : (0 : ℝ) ≤ 1 - b)
    linarith
  · exact le_of_le_of_eq (perm_pair_average hn (rej (thresh K L t))
      (rej_idem (thresh K L t)) i k hik hb he he2) e.symm

theorem z_const {n K L m : ℕ} (t o b : Bool) (s : Equiv (Fin n) (Fin n)) (i : Fin n) :
    hit (accepts n K L m) (t, o, true, s) (Sum.inr (Sum.inr (i, b))) =
      hit (accepts n K L m) (t, o, false, s) (Sum.inr (Sum.inr (i, b))) :=
  (accept_z t o true b s i).trans (accept_z t o false b s i).symm

theorem flip_product {a b c d : ℝ} (h : a + b = 1) (hc : c = d) :
    (1 - a) * (1 - c) + (1 - b) * (1 - d) = 1 - c := by
  have e : b = 1 - a := by linarith
  rw [← hc, e]
  linarith

/-- A Y endpoint with a Z endpoint misses under at least a quarter of orientations. -/
theorem yz_layer {n K L m : ℕ} (t b c : Bool) (s : Equiv (Fin n) (Fin n)) (i : Fin n) :
    (1 : ℝ) / 4 ≤
      layer (miss2 n K L m (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inr (i, c)))) t s := by
  have r := (rej_range m (s i)).1
  have z1 := z_flip (K := K) (L := L) (m := m) t true c s i
  have z2 := z_flip (K := K) (L := L) (m := m) t false c s i
  cases t
  · have q1 := flip_product (y_flip (K := K) (L := L) (m := m) true b s)
      (z_const (K := K) (L := L) (m := m) false true c s i)
    have q2 := flip_product (y_flip (K := K) (L := L) (m := m) false b s)
      (z_const (K := K) (L := L) (m := m) false false c s i)
    simp only [layer, miss2]
    linarith
  · simp only [layer, miss2, accept_y_empty]
    linarith

/-- Two Z endpoints with the same orientation both miss when Z is turned away. -/
theorem zz_same_layer {n K L m : ℕ} (t c : Bool) (s : Equiv (Fin n) (Fin n))
    (i k : Fin n) :
    (1 : ℝ) / 4 ≤ layer (miss2 n K L m (Sum.inr (Sum.inr (i, c)))
      (Sum.inr (Sum.inr (k, c)))) t s := by
  have hc : ¬ (not c) = c := fun h => bool_self c h.symm
  have e : ∀ p : Bool, miss2 n K L m (Sum.inr (Sum.inr (i, c)))
      (Sum.inr (Sum.inr (k, c))) (t, not c, p, s) = 1 := by
    intro p
    unfold miss2
    rw [accept_z, accept_z, if_neg hc, if_neg hc]
    linarith
  have e1 := e true
  have e2 := e false
  have b1 := miss2_nonneg (K := K) (L := L) (m := m) (Sum.inr (Sum.inr (i, c)))
    (Sum.inr (Sum.inr (k, c))) (t, c, true, s)
  have b2 := miss2_nonneg (K := K) (L := L) (m := m) (Sum.inr (Sum.inr (i, c)))
    (Sum.inr (Sum.inr (k, c))) (t, c, false, s)
  rw [layer_turn _ t c s]
  linarith

/-- Oppositely oriented Z endpoints miss exactly on the relevant empty pair. -/
theorem zz_flip_layer {n K L m : ℕ} (t c : Bool) (s : Equiv (Fin n) (Fin n))
    (i k : Fin n) :
    layer (miss2 n K L m (Sum.inr (Sum.inr (i, c)))
      (Sum.inr (Sum.inr (k, not c)))) t s =
      0 + (1 / 2 * rej m (s i) + 1 / 2 * rej m (s k)) := by
  have hc : ¬ (not c) = c := fun h => bool_self c h.symm
  have e1 : ∀ p : Bool, miss2 n K L m (Sum.inr (Sum.inr (i, c)))
      (Sum.inr (Sum.inr (k, not c))) (t, c, p, s) = rej m (s i) := by
    intro p
    unfold miss2
    rw [accept_z, accept_z, if_pos (rfl : c = c), if_neg (bool_self c)]
    linarith
  have e2 : ∀ p : Bool, miss2 n K L m (Sum.inr (Sum.inr (i, c)))
      (Sum.inr (Sum.inr (k, not c))) (t, not c, p, s) = rej m (s k) := by
    intro p
    unfold miss2
    rw [accept_z, accept_z, if_neg hc, if_pos (rfl : (not c) = (not c))]
    linarith
  rw [layer_turn _ t c s, e1 true, e1 false, e2 true, e2 false]
  linarith

theorem zz_flip_average {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (hn : 0 < n)
    (t c : Bool) (i k : Fin n) {b : ℝ} (hb : ∑ v : Fin n, rej m v = b * n) :
    average (uni (Equiv (Fin n) (Fin n)))
      (layer (miss2 n K L m (Sum.inr (Sum.inr (i, c)))
        (Sum.inr (Sum.inr (k, not c)))) t) = b := by
  have e : average (uni (Equiv (Fin n) (Fin n)))
      (layer (miss2 n K L m (Sum.inr (Sum.inr (i, c)))
        (Sum.inr (Sum.inr (k, not c)))) t) =
      average (uni (Equiv (Fin n) (Fin n)))
        (fun s => 0 + (1 / 2 * rej m (s i) + 1 / 2 * rej m (s k))) :=
    average_congr (fun s => zz_flip_layer t c s i k)
  have e2 := affine_average hn (rej m) i k 0 (1 / 2) (1 / 2) hb
  have e3 := e.trans e2
  linarith

/-- Two Y endpoints always miss on the A states. -/
theorem yy_average {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))] {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (c d : Bool) :
    r ≤ average (mix n r)
      (miss2 n K L m (Sum.inr (Sum.inl c)) (Sum.inr (Sum.inl d))) := by
  have : Nonempty (Equiv (Fin n) (Fin n)) := ⟨Equiv.refl _⟩
  have lu := uni_lottery (Equiv (Fin n) (Fin n))
  have a1 : (1 : ℝ) ≤ average (uni (Equiv (Fin n) (Fin n)))
      (layer (miss2 n K L m (Sum.inr (Sum.inl c)) (Sum.inr (Sum.inl d))) true) :=
    le_average lu (fun s => by
      simp only [layer, miss2, accept_y_empty]
      linarith)
  have b1 : (0 : ℝ) ≤ average (uni (Equiv (Fin n) (Fin n)))
      (layer (miss2 n K L m (Sum.inr (Sum.inl c)) (Sum.inr (Sum.inl d))) false) :=
    le_average lu (fun s => layer_miss_nonneg _ _ false s)
  have p1 := mul_nonneg h0 (sub_nonneg.mpr a1)
  have p2 := mul_nonneg (sub_nonneg.mpr h1) b1
  rw [mix_average]
  linarith

theorem flat_bound {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))] {eta v : ℝ}
    {a b : Sum (Fin n) (Sum Bool (Fin n × Bool))} (t : Bool) (he0 : 0 ≤ eta)
    (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2)
    (hs : ∀ s, (1 : ℝ) / 4 ≤ layer (miss2 n K L m a b) t s) :
    v * v - eta / 2 ≤ average (uni (Equiv (Fin n) (Fin n)))
      (layer (miss2 n K L m a b) t) := by
  have : Nonempty (Equiv (Fin n) (Fin n)) := ⟨Equiv.refl _⟩
  have l : (1 : ℝ) / 4 ≤ average (uni (Equiv (Fin n) (Fin n)))
      (layer (miss2 n K L m a b) t) :=
    le_average (uni_lottery (Equiv (Fin n) (Fin n))) hs
  have q := mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * v)
  linarith

/-- Exhaustive classification of two-action lists: opposite Z endpoints, two Y
    endpoints, or a joint miss of at least the squared X rejection rate minus eta / 2
    within each state type. -/
theorem list_class {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (hn : 2 ≤ n)
    {eta : ℝ} (he : eta * n = 1) (he0 : 0 ≤ eta) (he2 : eta ≤ 1 / 2)
    (a b : Sum (Fin n) (Sum Bool (Fin n × Bool))) :
    (∃ (i k : Fin n) (c : Bool),
      a = Sum.inr (Sum.inr (i, c)) ∧ b = Sum.inr (Sum.inr (k, not c))) ∨
    (∃ c0 c1 : Bool, a = Sum.inr (Sum.inl c0) ∧ b = Sum.inr (Sum.inl c1)) ∨
    (∀ (t : Bool) (v : ℝ), ∑ k : Fin n, rej (thresh K L t) k = v * n → 0 ≤ v →
      v ≤ 1 / 2 → v * v - eta / 2 ≤ average (uni (Equiv (Fin n) (Fin n)))
        (layer (miss2 n K L m a b) t)) := by
  have hn0 : 0 < n := by omega
  have half : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 → v * v ≤ v / 2 := by
    intro v h0 h1
    have q := mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * v)
    linarith
  rcases a with i | c | ⟨i, c⟩
  · rcases b with k | c
    · exact Or.inr (Or.inr (fun t v hv h0 h1 =>
        xx_bound hn t i k hv he he2 he0 h0 h1))
    · refine Or.inr (Or.inr (fun t v hv h0 h1 => ?_))
      have l := x_other_bound (m := m) hn0 t i c hv
      have q := half v h0 h1
      linarith
  · rcases b with k | d | ⟨k, d⟩
    · refine Or.inr (Or.inr (fun t v hv h0 h1 => ?_))
      have l := x_other_bound (m := m) hn0 t k (Sum.inl c) hv
      have q := half v h0 h1
      rw [miss2_comm]
      linarith
    · exact Or.inr (Or.inl ⟨c, d, rfl, rfl⟩)
    · exact Or.inr (Or.inr (fun t v _ h0 h1 =>
        flat_bound t he0 h0 h1 (fun s => yz_layer t c d s k)))
  · rcases b with k | d | ⟨k, d⟩
    · refine Or.inr (Or.inr (fun t v hv h0 h1 => ?_))
      have l := x_other_bound (m := m) hn0 t k (Sum.inr (i, c)) hv
      have q := half v h0 h1
      rw [miss2_comm]
      linarith
    · refine Or.inr (Or.inr (fun t v _ h0 h1 => ?_))
      rw [miss2_comm]
      exact flat_bound t he0 h0 h1 (fun s => yz_layer t d c s i)
    · by_cases hcd : c = d
      · rw [← hcd]
        exact Or.inr (Or.inr (fun t v _ h0 h1 =>
          flat_bound t he0 h0 h1 (fun s => zz_same_layer t c s i k)))
      · have e : d = not c := bool_flip d c (fun h => hcd h.symm)
        exact Or.inl ⟨i, k, c, rfl, by rw [e]⟩

/-- The mixture weight r solves r g^2 + (1 - r) / 4 = r. -/
theorem mixture_miss {r g eta A B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hid : r * (5 - 4 * g * g) = 1) (hA : g * g - eta / 2 ≤ A)
    (hB : 1 / 2 * (1 / 2) - eta / 2 ≤ B) : r - eta / 2 ≤ r * A + (1 - r) * B := by
  have a1 : 0 ≤ 2 * A - 2 * (g * g) + eta := by linarith
  have b1 : 0 ≤ 4 * B - 1 + 2 * eta := by linarith
  have p1 := mul_nonneg hr0 a1
  have p2 := mul_nonneg (sub_nonneg.mpr hr1) b1
  linarith

/-! ## Unconditional certificate for admissible sizes -/

/-- The concrete table certifies joint rate j and paid value 1 - r + eta. -/
theorem rare_certified {n K L m : ℕ} [Fintype (Equiv (Fin n) (Fin n))] (hn : 2 ≤ n)
    {j g r eta : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1)
    (hg : g * (2 * (1 - j)) = 1 - 3 * j) (hg0 : 0 ≤ g) (hg2 : g ≤ 1 / 2)
    (hid : r * (5 - 4 * g * g) = 1) (hr0 : 0 < r) (hr4 : r ≤ 1 / 4)
    (he : eta * n = 1) (he0 : 0 < eta) (he2 : eta ≤ 1 / 2)
    (hK0 : 0 < K) (hL0 : 0 < L) (hK : K ≤ n) (hL : L ≤ n) (hm : m ≤ n)
    (hA : (n : ℝ) - K = g * n) (hB : (n : ℝ) - L = 1 / 2 * n)
    (hZ : (n : ℝ) - m = (r - eta) * n) : CertifiedInstance j (1 - r + eta) := by
  have hn0 : 0 < n := by omega
  have hr1 : r ≤ 1 := by linarith
  have sA : ∑ k : Fin n, rej (thresh K L true) k = g * n := (rej_sum hK).trans hA
  have sB : ∑ k : Fin n, rej (thresh K L false) k = 1 / 2 * n := (rej_sum hL).trans hB
  have sZ : ∑ k : Fin n, rej m k = (r - eta) * n := (rej_sum hm).trans hZ
  have zR : ∀ (i k : Fin n) (c : Bool), average (mix n r)
      (miss2 n K L m (Sum.inr (Sum.inr (i, c))) (Sum.inr (Sum.inr (k, not c)))) =
      r - eta := by
    intro i k c
    rw [mix_average, zz_flip_average (K := K) (L := L) hn0 true c i k sZ,
      zz_flip_average (K := K) (L := L) hn0 false c i k sZ]
    linarith
  have cR : ∀ a b : Sum (Fin n) (Sum Bool (Fin n × Bool)),
      (∃ (i k : Fin n) (c : Bool),
        a = Sum.inr (Sum.inr (i, c)) ∧ b = Sum.inr (Sum.inr (k, not c))) ∨
      r - eta / 2 ≤ average (mix n r) (miss2 n K L m a b) := by
    intro a b
    rcases list_class (K := K) (L := L) (m := m) hn he (le_of_lt he0) he2 a b with
      hz | hy | ho
    · exact Or.inl hz
    · obtain ⟨c0, c1, ha, hb⟩ := hy
      have q := yy_average (n := n) (K := K) (L := L) (m := m) (le_of_lt hr0) hr1 c0 c1
      refine Or.inr ?_
      rw [ha, hb]
      linarith
    · refine Or.inr ?_
      rw [mix_average]
      exact mixture_miss (le_of_lt hr0) hr1 hid (ho true g sA hg0 hg2)
        (ho false (1 / 2) sB (by linarith) le_rfl)
  have cB : ∀ a b : Sum (Fin n) (Sum Bool (Fin n × Bool)), (∀ c0 c1 : Bool,
        ¬ (a = Sum.inr (Sum.inl c0) ∧ b = Sum.inr (Sum.inl c1))) →
      r - eta ≤ average (mix n 0) (miss2 n K L m a b) := by
    intro a b hno
    rw [mix_zero]
    rcases list_class (K := K) (L := L) (m := m) hn he (le_of_lt he0) he2 a b with
      hz | hy | ho
    · obtain ⟨i, k, c, ha, hb⟩ := hz
      have q := zz_flip_average (K := K) (L := L) hn0 false c i k sZ
      rw [ha, hb]
      exact le_of_eq q.symm
    · obtain ⟨c0, c1, ha, hb⟩ := hy
      exact False.elim (hno c0 c1 ⟨ha, hb⟩)
    · have q := ho false (1 / 2) sB (by linarith) le_rfl
      linarith
  have cert : Certificate (accepts n K L m) (mix n 0) (mix n r) j (1 - r + eta) := by
    refine witness_certificate_of_lists hn0 hj0 hj1 hg hg2 hr0 (by linarith)
      (by linarith) hK hL hm hA hB ?_ ?_ ?_ ?_
    · linarith
    · intro a b
      have e := cover_average (K := K) (L := L) (m := m) (le_of_lt hr0) hr1 a b
      rw [e]
      rcases cR a b with hz | ho
      · obtain ⟨i, k, c, ha, hb⟩ := hz
        have q := zR i k c
        rw [ha, hb]
        linarith
      · linarith
    · intro a b h
      have e := cover_average (K := K) (L := L) (m := m) (le_of_lt hr0) hr1 a b
      rw [e] at h
      rcases cR a b with hz | ho
      · exact hz
      · exfalso
        linarith
    · intro a b hno
      have e := cover_average (K := K) (L := L) (m := m) (r := 0) le_rfl zero_le_one a b
      have q := cB a b hno
      rw [e]
      linarith
  exact ⟨Bool × Bool × Bool × (Equiv (Fin n) (Fin n)),
    Sum (Fin n) (Sum Bool (Fin n × Bool)), inferInstance, inferInstance,
    accepts n K L m, mix n 0, mix n r, witness_nonempty hn0 hK0 hL0, cert⟩

/-! ## Admissible sizes -/

/-- Reals that are natural numbers. -/
def Whole (x : ℝ) : Prop := ∃ n : ℕ, (n : ℝ) = x

theorem whole_add {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x + y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨k, hk⟩ := hy
  exact ⟨n + k, by rw [Nat.cast_add, hn, hk]⟩

theorem whole_mul {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x * y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨k, hk⟩ := hy
  exact ⟨n * k, by rw [Nat.cast_mul, hn, hk]⟩

theorem whole_one : Whole 1 := ⟨1, by simp⟩

theorem whole_two : Whole 2 := ⟨2, by simp⟩

theorem whole_three : Whole 3 := ⟨3, by simp⟩

theorem whole_four : Whole 4 := ⟨4, by simp⟩

theorem whole_five : Whole 5 := ⟨5, by simp⟩

theorem whole_sixteen : Whole 16 := ⟨16, by simp⟩

theorem whole_ge_one {x : ℝ} (hx : Whole x) (h0 : 0 < x) : 1 ≤ x := by
  obtain ⟨n, hn⟩ := hx
  rw [← hn] at h0
  have h1 : 0 < n := Nat.cast_pos.mp h0
  have h2 : ((1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega : 1 ≤ n)
  rw [Nat.cast_one, hn] at h2
  exact h2

theorem size_x {nu ka g D E be w tau : ℝ} (hg : g * (2 * D) = be)
    (hw : 2 * D - be = w) (hnu : nu = 4 * (D * E * tau))
    (hka : ka = 2 * (E * tau * w)) : nu - ka = g * nu := by
  have e : (g * (2 * D)) * (2 * (E * tau)) = be * (2 * (E * tau)) := by rw [hg]
  rw [hnu, hka, ← hw]
  linarith

theorem size_z {nu mu r eta D E q tau : ℝ} (hr : r * (4 * E) = D * D)
    (hq : 4 * E - D * D = q) (hnu : nu = 4 * (D * E * tau))
    (hmu : mu = D * tau * q + 1) (he : eta * nu = 1) : nu - mu = (r - eta) * nu := by
  have e : (r * (4 * E)) * (D * tau) = (D * D) * (D * tau) := by rw [hr]
  have s : (r - eta) * nu = r * nu - 1 := by linarith
  rw [s, hnu, hmu, ← hq]
  linarith

/-- The closed forms g = be / (2 D) and r = D^2 / (4 E) solve the parameter equations. -/
theorem rare_params {j S D be E g r al : ℝ} (hS : 0 < S) (hD : 0 < D)
    (hSj : j * S = al) (h1 : S - al = D) (h2 : S - 3 * al = be)
    (h3 : 4 * E = 5 * (D * D) - be * be) (hg : g * (2 * D) = be)
    (hr : r * (4 * E) = D * D) :
    g * (2 * (1 - j)) = 1 - 3 * j ∧ r * (5 - 4 * g * g) = 1 := by
  refine ⟨?_, ?_⟩
  · have e1 : g * (j * S) = g * al := by rw [hSj]
    have e2 : g * (2 * D) = g * (2 * (S - al)) := by rw [h1]
    refine mul_left_cancel₀ (ne_of_gt hS) ?_
    linarith
  · have s : (g * (2 * D)) * (g * (2 * D)) = be * be := by rw [hg]
    have q1 : (D * D) * (5 - 4 * g * g) = 4 * E := by linarith
    have q2 : r * ((D * D) * (5 - 4 * g * g)) = r * (4 * E) := by rw [q1]
    refine mul_left_cancel₀ (ne_of_gt (mul_pos hD hD)) ?_
    linarith

/-- Arbitrarily large admissible sizes, hence certified instances with paid value
    decreasing to 1 - r. -/
theorem rare_instances {j g r D E be w q : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1)
    (hg : g * (2 * (1 - j)) = 1 - 3 * j) (hid : r * (5 - 4 * g * g) = 1)
    (hg0 : 0 ≤ g) (hg2 : g ≤ 1 / 2) (hr0 : 0 < r) (hr4 : r ≤ 1 / 4)
    (wD : Whole D) (wE : Whole E) (ww : Whole w) (wq : Whole q)
    (hD : 0 < D) (hE : 0 < E) (hw0 : 0 < w) (hw : 2 * D - be = w)
    (hq : 4 * E - D * D = q) (hgD : g * (2 * D) = be) (hrE : r * (4 * E) = D * D)
    (del : ℝ) (hdel : 0 < del) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ del ∧ CertifiedInstance j (1 - r + eta) := by
  obtain ⟨u, hu0, hu⟩ := exists_scale hdel
  obtain ⟨T, hT⟩ := exists_nat_gt u
  obtain ⟨tau, wT, hT0, hT1⟩ : ∃ tau : ℝ, Whole tau ∧ 0 < tau ∧ u < tau :=
    ⟨(T : ℝ), ⟨T, rfl⟩, lt_of_le_of_lt hu0 hT, hT⟩
  have hX : 0 < D * E * tau := mul_pos (mul_pos hD hE) hT0
  have wX : Whole (D * E * tau) := whole_mul (whole_mul wD wE) wT
  have X1 := whole_ge_one wX hX
  have DE1 := whole_ge_one (whole_mul wD wE) (mul_pos hD hE)
  have c1 := whole_ge_one (whole_mul (whole_mul wD wD) (whole_mul wD wT))
    (mul_pos (mul_pos hD hD) (mul_pos hD hT0))
  have c2 : D * tau * q = D * tau * (4 * E - D * D) := by rw [hq]
  have kp := mul_pos (mul_pos hE hT0) hw0
  obtain ⟨n, hn⟩ := whole_mul whole_four wX
  obtain ⟨K, hK⟩ := whole_mul whole_two (whole_mul (whole_mul wE wT) ww)
  obtain ⟨L, hL⟩ := whole_mul whole_two wX
  obtain ⟨m, hm⟩ := whole_add (whole_mul (whole_mul wD wT) wq) whole_one
  have n0 : (0 : ℝ) < n := by linarith
  have n2 : (2 : ℝ) ≤ n := by linarith
  have nT : tau ≤ n := by
    have p := mul_nonneg (le_of_lt hT0) (sub_nonneg.mpr DE1)
    linarith
  have two : ((2 : ℕ) : ℝ) = 2 := by simp
  have hn2 : 2 ≤ n := Nat.cast_le.mp (le_of_eq_of_le two n2)
  obtain ⟨eta, he0, he⟩ : ∃ eta : ℝ, 0 < eta ∧ eta * (n : ℝ) = 1 :=
    ⟨1 / (n : ℝ), one_div_pos.mpr n0, div_cancel_pos n0⟩
  have he2 : eta ≤ 1 / 2 := by
    have q0 : 0 ≤ (n : ℝ) * (1 - 2 * eta) := by linarith
    have q1 := real_cancel n0 q0
    linarith
  have hdl : eta ≤ del := by
    have p1 := mul_pos hdel (sub_pos.mpr hT1)
    have p2 := mul_nonneg (le_of_lt hdel) (sub_nonneg.mpr nT)
    have q0 : 0 ≤ (n : ℝ) * (del - eta) := by linarith
    have q1 := real_cancel n0 q0
    linarith
  have eA : (n : ℝ) - K = g * n := size_x hgD hw hn hK
  have eZ : (n : ℝ) - m = (r - eta) * n := size_z hrE hq hn hm he
  have eB : (n : ℝ) - L = 1 / 2 * n := by linarith
  have gn := mul_nonneg hg0 (le_of_lt n0)
  have rK : (K : ℝ) ≤ (n : ℝ) := by linarith
  have rL : (L : ℝ) ≤ (n : ℝ) := by linarith
  have rm : (m : ℝ) ≤ (n : ℝ) := by linarith
  have pK : (0 : ℝ) < (K : ℝ) := by linarith
  have pL : (0 : ℝ) < (L : ℝ) := by linarith
  have inst : Fintype (Equiv (Fin n) (Fin n)) :=
    Fintype.ofInjective (fun (s : Equiv (Fin n) (Fin n)) (i : Fin n) => s i)
      (fun a b h => Equiv.ext (fun i => congrFun h i))
  exact ⟨eta, he0, hdl, rare_certified hn2 hj0 hj1 hg hg0 hg2 hid hr0 hr4 he he0 he2
    (Nat.cast_pos.mp pK) (Nat.cast_pos.mp pL) (Nat.cast_le.mp rK) (Nat.cast_le.mp rL)
    (Nat.cast_le.mp rm) eA eB eZ⟩

/-- Parameters for j = al / (3 al + be) with natural al > 0 and be. -/
theorem lower_parameters {j al be : ℝ} (hj0 : 0 ≤ j) (hj1 : j ≤ 1) (wa : Whole al)
    (wb : Whole be) (ha : 0 < al) (hb : 0 ≤ be)
    (hS : j * (al + al + al + be) = al) :
    ∃ g r : ℝ, g * (2 * (1 - j)) = 1 - 3 * j ∧ r * (5 - 4 * g * g) = 1 ∧
      ∀ del : ℝ, 0 < del →
        ∃ eta : ℝ, 0 < eta ∧ eta ≤ del ∧ CertifiedInstance j (1 - r + eta) := by
  have aa := mul_pos ha ha
  have ab := mul_nonneg (le_of_lt ha) hb
  have bb := mul_nonneg hb hb
  obtain ⟨D, hDe⟩ : ∃ D : ℝ, D = 2 * al + be := ⟨_, rfl⟩
  obtain ⟨E, hEe⟩ : ∃ E : ℝ, E = 5 * (al * al) + 5 * (al * be) + be * be := ⟨_, rfl⟩
  have wD : Whole D := by
    rw [hDe]
    exact whole_add (whole_mul whole_two wa) wb
  have wE : Whole E := by
    rw [hEe]
    exact whole_add (whole_add (whole_mul whole_five (whole_mul wa wa))
      (whole_mul whole_five (whole_mul wa wb))) (whole_mul wb wb)
  have hD : 0 < D := by linarith
  have hE : 0 < E := by linarith
  have DD : D * D = 4 * (al * al) + 4 * (al * be) + be * be := by
    rw [hDe]
    linarith
  have ww : Whole (4 * al + be) := whole_add (whole_mul whole_four wa) wb
  have wq : Whole (16 * (al * al) + 16 * (al * be) + 3 * (be * be)) :=
    whole_add (whole_add (whole_mul whole_sixteen (whole_mul wa wa))
      (whole_mul whole_sixteen (whole_mul wa wb))) (whole_mul whole_three (whole_mul wb wb))
  have hw0 : 0 < 4 * al + be := by linarith
  have hw : 2 * D - be = 4 * al + be := by linarith
  have hq : 4 * E - D * D = 16 * (al * al) + 16 * (al * be) + 3 * (be * be) := by
    linarith
  have h2D : 0 < 2 * D := by linarith
  have h4E : 0 < 4 * E := by linarith
  obtain ⟨g, hgD⟩ : ∃ g : ℝ, g * (2 * D) = be := ⟨be / (2 * D), div_cancel_pos h2D⟩
  obtain ⟨r, hr0, hrE⟩ : ∃ r : ℝ, 0 < r ∧ r * (4 * E) = D * D :=
    ⟨D * D / (4 * E), div_pos (mul_pos hD hD) h4E, div_cancel_pos h4E⟩
  have h3 : 4 * E = 5 * (D * D) - be * be := by linarith
  have par := rare_params (S := al + al + al + be) (al := al) (by linarith) hD hS
    (by linarith) (by linarith) h3 hgD hrE
  have hg0 : 0 ≤ g := by
    have q0 : 0 ≤ (2 * D) * g := by linarith
    exact real_cancel h2D q0
  have hg2 : g ≤ 1 / 2 := by
    have q0 : 0 ≤ (2 * D) * (1 - 2 * g) := by linarith
    have q1 := real_cancel h2D q0
    linarith
  have hr4 : r ≤ 1 / 4 := by
    have q0 : 0 ≤ (4 * E) * (1 - 4 * r) := by linarith
    have q1 := real_cancel h4E q0
    linarith
  exact ⟨g, r, par.1, par.2, fun del hdel =>
    rare_instances hj0 hj1 par.1 par.2 hg0 hg2 hr0 hr4 wD wE ww wq hD hE hw0 hw hq
      hgD hrE del hdel⟩

/-- Every rational j = a / N with 0 < j <= 1/3 has the required certified instances. -/
theorem lower_certified {j : ℝ} (hj0 : 0 < j) (hj : j ≤ 1 / 3) (a N : ℕ) (hN : 0 < N)
    (hr : j * N = a) :
    ∃ g r : ℝ, g * (2 * (1 - j)) = 1 - 3 * j ∧ r * (5 - 4 * g * g) = 1 ∧
      ∀ del : ℝ, 0 < del →
        ∃ eta : ℝ, 0 < eta ∧ eta ≤ del ∧ CertifiedInstance j (1 - r + eta) := by
  have N0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have A0 : (0 : ℝ) < a := by
    rw [← hr]
    exact mul_pos hj0 N0
  have p := mul_nonneg (le_of_lt N0) (by linarith : (0 : ℝ) ≤ 1 - 3 * j)
  have c3 : ((a + a + a : ℕ) : ℝ) ≤ (N : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add]
    linarith
  have h3 : a + a + a ≤ N := Nat.cast_le.mp c3
  obtain ⟨b, hb⟩ : ∃ b : ℕ, N = a + a + a + b := ⟨N - (a + a + a), by omega⟩
  have cN : (N : ℝ) = (a : ℝ) + (a : ℝ) + (a : ℝ) + (b : ℝ) := by
    rw [hb, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  have hS : j * ((a : ℝ) + (a : ℝ) + (a : ℝ) + (b : ℝ)) = (a : ℝ) := by
    rw [← cN]
    exact hr
  exact lower_parameters (al := (a : ℝ)) (be := (b : ℝ)) (le_of_lt hj0) (by linarith)
    ⟨a, rfl⟩ ⟨b, rfl⟩ A0 (Nat.cast_nonneg b) hS

/-! ## Unconditional sharpness up to one third -/

/-- For every rational 0 < j < 1/3 the frontier value is the supremum of the rates
    realized by finite instances with least joint rate j. -/
theorem rare_frontier_sharp {j : ℝ} (hj0 : 0 < j) (hj : j < 1 / 3) (a N : ℕ)
    (hN : 0 < N) (hr : j * N = a) : SharpFrontier j := by
  obtain ⟨g, r, hg, hid, cert⟩ := lower_certified hj0 (le_of_lt hj) a N hN hr
  exact rare_sharp_of_certified hj0 hj hg hid cert

/-- The same construction with g = 0 also covers the transition point j = 1/3. -/
theorem lower_frontier_sharp {j : ℝ} (hj0 : 0 < j) (hj : j ≤ 1 / 3) (a N : ℕ)
    (hN : 0 < N) (hr : j * N = a) : SharpFrontier j := by
  by_cases h1 : j < 1 / 3
  · exact rare_frontier_sharp hj0 h1 a N hN hr
  · obtain ⟨g, r, hg, hid, cert⟩ := lower_certified hj0 hj a N hN hr
    have h2 : 1 / 3 ≤ j := not_lt.mp h1
    have h3 : 3 * j = 1 := by linarith
    have e1 : g * (3 * j) = g * 1 := by rw [h3]
    have g0 : g = 0 := by linarith
    have r5 : r * 5 = 1 := by
      rw [g0] at hid
      linarith
    have e2 : r * (3 * j) = r * 1 := by rw [h3]
    have hd : r * (2 * (2 - j)) = 1 - j := by linarith
    exact upper_sharp_of_certified h2 (by linarith) hd cert

/-! ## Separate suprema for the refitted and the separately minimax rates -/

/-- Some finite instance has least joint rate j and least refitted rate r. -/
def RefitRate (j r : ℝ) : Prop :=
  ∃ (W A : Type) (_ : Fintype W) (_ : Fintype A) (acc : W → A → Bool) (x y t : ℝ),
    (∀ h, ∃ a, acc h a = true) ∧
    GreatestValue (FreeGuarantee acc) x ∧ GreatestValue (PaidGuarantee acc) y ∧
    x < t ∧ t ≤ y ∧
    LeastRate (fun q => JointGuarantee acc q t) j ∧
    LeastRate (fun q => RefitGuarantee acc y q t) r

/-- Some finite instance has least joint rate j and least separately minimax rate r. -/
def SeparateRate (j r : ℝ) : Prop :=
  ∃ (W A : Type) (_ : Fintype W) (_ : Fintype A) (acc : W → A → Bool) (x y t : ℝ),
    (∀ h, ∃ a, acc h a = true) ∧
    GreatestValue (FreeGuarantee acc) x ∧ GreatestValue (PaidGuarantee acc) y ∧
    x < t ∧ t ≤ y ∧
    LeastRate (fun q => JointGuarantee acc q t) j ∧
    LeastRate (fun q => SeparateGuarantee acc x y q t) r

theorem refit_rate_le {j r : ℝ} (h : RefitRate j r) : r ≤ frontier j := by
  obtain ⟨W, A, hW, hA, acc, x, y, t, hne, hx, hy, hxt, hty, hj, hR⟩ := h
  obtain ⟨q, hq, hs, hr⟩ := frontier_policy_exists acc hx hy hxt hty hj.1
  exact le_trans (hR.2 q hr) hq

theorem separate_rate_le {j r : ℝ} (h : SeparateRate j r) : r ≤ frontier j := by
  obtain ⟨W, A, hW, hA, acc, x, y, t, hne, hx, hy, hxt, hty, hj, hS⟩ := h
  obtain ⟨q, hq, hs, hr⟩ := frontier_policy_exists acc hx hy hxt hty hj.1
  exact le_trans (hS.2 q hs) hq

/-- Sharpness gives the supremum of the refitted rate alone. -/
theorem refit_supremum {j : ℝ} (h : SharpFrontier j) :
    (∀ r, RefitRate j r → r ≤ frontier j) ∧
    ∀ eps : ℝ, 0 < eps → ∃ r, RefitRate j r ∧ frontier j - eps < r := by
  refine ⟨fun r hr => refit_rate_le hr, fun eps he => ?_⟩
  obtain ⟨r, hr, hlt⟩ := h.2 eps he
  obtain ⟨W, A, hW, hA, acc, x, y, t, hne, hx, hy, hxt, hty, hj, hR, hS⟩ := hr
  exact ⟨r, ⟨W, A, hW, hA, acc, x, y, t, hne, hx, hy, hxt, hty, hj, hR⟩, hlt⟩

/-- Sharpness gives the supremum of the separately minimax rate alone. -/
theorem separate_supremum {j : ℝ} (h : SharpFrontier j) :
    (∀ r, SeparateRate j r → r ≤ frontier j) ∧
    ∀ eps : ℝ, 0 < eps → ∃ r, SeparateRate j r ∧ frontier j - eps < r := by
  refine ⟨fun r hr => separate_rate_le hr, fun eps he => ?_⟩
  obtain ⟨r, hr, hlt⟩ := h.2 eps he
  obtain ⟨W, A, hW, hA, acc, x, y, t, hne, hx, hy, hxt, hty, hj, hR, hS⟩ := hr
  exact ⟨r, ⟨W, A, hW, hA, acc, x, y, t, hne, hx, hy, hxt, hty, hj, hS⟩, hlt⟩

/-- The conjectured sharp refitted purchase supremum j / (1 - 2 d) with
    h = (1 - 3 j) / (2 (1 - j)) and d = 1 / (5 - 4 h^2), for rational 0 < j < 1/3. -/
theorem rare_supremum_original_form {j : ℝ} (hj0 : 0 < j) (hj : j < 1 / 3) (a N : ℕ)
    (hN : 0 < N) (hr : j * N = a) :
    (∀ r, RefitRate j r →
      r ≤ j / (1 - 2 * (1 / (5 - 4 * ((1 - 3 * j) / (2 * (1 - j))) *
        ((1 - 3 * j) / (2 * (1 - j))))))) ∧
    ∀ eps : ℝ, 0 < eps → ∃ r, RefitRate j r ∧
      j / (1 - 2 * (1 / (5 - 4 * ((1 - 3 * j) / (2 * (1 - j))) *
        ((1 - 3 * j) / (2 * (1 - j)))))) - eps < r := by
  have h := refit_supremum (rare_frontier_sharp hj0 hj a N hN hr)
  rw [frontier_original_form hj0 hj] at h
  exact h

end BinaryFrontierModel
