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
Exact integer (cross-multiplied) arithmetic behind the interior two-group construction
and the feasibility repair of target `refit_detection_rate`.

Scaling: total mass `N = 100 * u`, `p = 70 * u`, `P_z = (70u, 28u - Z, 2u + Z)`,
`q = 5 * k`, `Q = (5k, 2k, 100u - 7k)`, `v = 70u - 5k`, `g = 28u - 2k`.
Prior weights per label: `A = qa + qb` on group A, `B = pa + pb` on group B.
The real-valued population model and its exact optimal values follow in the second half of
this namespace. The sampling experiment and the minimax lower bound over this family
follow at the close of the namespace. The matching upper bound is NOT formalized.
-/

namespace RefitDetection

/- Local versions of the two conditional rewrites. Inside this namespace they take precedence
   over the deprecated root names, whose warnings hid all later compiler messages. -/
theorem if_pos {c : Prop} {dec : Decidable c} (hc : c) {X : Type} {t e : X} :
    (if c then t else e) = t := by
  simp [hc]

theorem if_neg {c : Prop} {dec : Decidable c} (hc : ¬c) {X : Type} {t e : X} :
    (if c then t else e) = e := by
  simp [hc]

theorem tie_gap (pa qa pb qb Z : Int)
    (hpb : 5 * pb = 2 * pa - 5 * Z) (hqb : 5 * qb = 2 * qa) :
    pa * qb = pb * qa + Z * qa := by
  have h1 : 5 * pb * qa = 5 * (pb * qa) := Int.mul_assoc 5 pb qa
  have h2 : (2 * pa - 5 * Z) * qa = 2 * pa * qa - 5 * Z * qa := by
    rw [Int.sub_mul]
  have h3 : 2 * pa * qa = 2 * (pa * qa) := Int.mul_assoc 2 pa qa
  have h4 : 5 * Z * qa = 5 * (Z * qa) := Int.mul_assoc 5 Z qa
  have h5 : pa * (5 * qb) = 5 * (pa * qb) := Int.mul_left_comm pa 5 qb
  have h6 : pa * (2 * qa) = 2 * (pa * qa) := Int.mul_left_comm pa 2 qa
  have h7 : 5 * pb * qa = (2 * pa - 5 * Z) * qa := by rw [hpb]
  have h8 : pa * (5 * qb) = pa * (2 * qa) := by rw [hqb]
  omega

theorem tie_condition (pa qa pb qb Z : Int)
    (hpb : 5 * pb = 2 * pa - 5 * Z) (hqb : 5 * qb = 2 * qa)
    (hZ : 0 ≤ Z) (hq : 0 ≤ qa) : pb * qa ≤ pa * qb := by
  have h := tie_gap pa qa pb qb Z hpb hqb
  have h9 : 0 ≤ Z * qa := Int.mul_nonneg hZ hq
  omega

theorem source_tie (u k Z : Int) (hZ : 0 ≤ Z) (hk : 0 ≤ k) :
    70 * u * (2 * k) = (28 * u - Z) * (5 * k) + Z * (5 * k) ∧
    (28 * u - Z) * (5 * k) ≤ 70 * u * (2 * k) := by
  have h1 : 5 * (28 * u - Z) = 2 * (70 * u) - 5 * Z := by omega
  have h2 : 5 * (2 * k) = 2 * (5 * k) := by omega
  have hq : 0 ≤ 5 * k := by omega
  exact ⟨tie_gap (70 * u) (5 * k) (28 * u - Z) (2 * k) Z h1 h2,
    tie_condition (70 * u) (5 * k) (28 * u - Z) (2 * k) Z h1 h2 hZ hq⟩

theorem cross_cert (pa pb qa qb : Int) (h : pb * qa ≤ pa * qb) :
    (pa + pb) * qa ≤ (qa + qb) * pa ∧ (qa + qb) * pb ≤ (pa + pb) * qb := by
  have h1 : (pa + pb) * qa = pa * qa + pb * qa := Int.add_mul pa pb qa
  have h2 : (qa + qb) * pa = qa * pa + qb * pa := Int.add_mul qa qb pa
  have h3 : (qa + qb) * pb = qa * pb + qb * pb := Int.add_mul qa qb pb
  have h4 : (pa + pb) * qb = pa * qb + pb * qb := Int.add_mul pa pb qb
  have h5 : qa * pa = pa * qa := Int.mul_comm qa pa
  have h6 : qb * pa = pa * qb := Int.mul_comm qb pa
  have h7 : qa * pb = pb * qa := Int.mul_comm qa pb
  have h8 : qb * pb = pb * qb := Int.mul_comm qb pb
  constructor
  · omega
  · omega

theorem deficit_numerator (pa pb qa qb : Int) :
    (qa + qb) * pa - (pa + pb) * qa = pa * qb - pb * qa := by
  have h1 : (pa + pb) * qa = pa * qa + pb * qa := Int.add_mul pa pb qa
  have h2 : (qa + qb) * pa = qa * pa + qb * pa := Int.add_mul qa qb pa
  have h5 : qa * pa = pa * qa := Int.mul_comm qa pa
  have h6 : qb * pa = pa * qb := Int.mul_comm qb pa
  omega

theorem rest_favors_B (A B W : Int) (hAB : A ≤ B) (hW : 0 ≤ W) :
    A * (W - B) ≤ B * (W - A) := by
  have h1 : A * (W - B) = A * W - A * B := by rw [Int.mul_sub]
  have h2 : B * (W - A) = B * W - B * A := by rw [Int.mul_sub]
  have h3 : B * A = A * B := Int.mul_comm B A
  have h4 : A * W ≤ B * W := Int.mul_le_mul_of_nonneg_right hAB hW
  omega

theorem high_cell_favors_B (A B e : Int) (hAB : A ≤ B) (he : 0 ≤ e) :
    A * (B + e) ≤ B * (A + e) := by
  have h1 : A * (B + e) = A * B + A * e := Int.mul_add A B e
  have h2 : B * (A + e) = B * A + B * e := Int.mul_add B A e
  have h3 : B * A = A * B := Int.mul_comm B A
  have h4 : A * e ≤ B * e := Int.mul_le_mul_of_nonneg_right hAB he
  omega

theorem full_value (r s N pa qa A B : Int) (hT : r * (N - qa) = s * pa) :
    r * (A * pa + B * (N - qa)) = pa * (r * A + s * B) := by
  have h1 : r * (A * pa + B * (N - qa)) = r * (A * pa) + r * (B * (N - qa)) :=
    Int.mul_add r (A * pa) (B * (N - qa))
  have h2 : r * (B * (N - qa)) = B * (r * (N - qa)) := Int.mul_left_comm r B (N - qa)
  have h3 : B * (r * (N - qa)) = B * (s * pa) := by rw [hT]
  have h4 : pa * (r * A + s * B) = pa * (r * A) + pa * (s * B) :=
    Int.mul_add pa (r * A) (s * B)
  have h5 : pa * (r * A) = r * (pa * A) := Int.mul_left_comm pa r A
  have h6 : r * (A * pa) = r * (pa * A) := by rw [Int.mul_comm A pa]
  have h7 : pa * (s * B) = s * (pa * B) := Int.mul_left_comm pa s B
  have h8 : B * (s * pa) = s * (B * pa) := Int.mul_left_comm B s pa
  have h9 : s * (B * pa) = s * (pa * B) := by rw [Int.mul_comm B pa]
  omega

theorem high_deficit (r s N pa qa A B : Int) (hT : r * (N - qa) = s * pa) :
    pa * (r * A + s * B) = r * (B * N) + r * (A * pa - B * qa) := by
  have h0 := full_value r s N pa qa A B hT
  have e1 : B * (N - qa) = B * N - B * qa := by rw [Int.mul_sub]
  have e2 : A * pa + B * (N - qa) = B * N + (A * pa - B * qa) := by omega
  have e3 : r * (A * pa + B * (N - qa)) = r * (B * N + (A * pa - B * qa)) := by
    rw [e2]
  have e4 : r * (B * N + (A * pa - B * qa)) = r * (B * N) + r * (A * pa - B * qa) :=
    Int.mul_add r (B * N) (A * pa - B * qa)
  omega

theorem norm_eq (r s u k Z : Int) (hT : r * (100 * u - 5 * k) = s * (70 * u)) :
    r * (7 * k) + s * (98 * u - Z) = 140 * (r * u) - s * Z := by
  have h1 : r * (100 * u - 5 * k) = r * (100 * u) - r * (5 * k) := by rw [Int.mul_sub]
  have h2 : r * (100 * u) = 100 * (r * u) := Int.mul_left_comm r 100 u
  have h3 : r * (5 * k) = 5 * (r * k) := Int.mul_left_comm r 5 k
  have h4 : s * (70 * u) = 70 * (s * u) := Int.mul_left_comm s 70 u
  have h5 : r * (7 * k) = 7 * (r * k) := Int.mul_left_comm r 7 k
  have h6 : s * (98 * u - Z) = s * (98 * u) - s * Z := by rw [Int.mul_sub]
  have h7 : s * (98 * u) = 98 * (s * u) := Int.mul_left_comm s 98 u
  omega

theorem decoder_prob_le_one (r s u Z : Int) (hr : 0 ≤ r) (hsr : s ≤ r) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ 16 * u) : s * Z ≤ r * (16 * u) := by
  have h1 : s * Z ≤ r * Z := Int.mul_le_mul_of_nonneg_right hsr hZ0
  have h2 : r * Z ≤ r * (16 * u) := Int.mul_le_mul_of_nonneg_left hZ hr
  exact Int.le_trans h1 h2

theorem source_rows (u k Z : Int) :
    70 * u + (28 * u - Z) + (2 * u + Z) = 100 * u ∧
    5 * k + 2 * k + (100 * u - 7 * k) = 100 * u ∧
    (28 * u - Z) - 2 * k = (28 * u - 2 * k) - Z ∧
    5 * (28 * u - 2 * k) = 2 * (70 * u - 5 * k) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem source_margins (u k Z : Int) (hv : 5 * k ≤ 70 * u) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ 28 * u - 2 * k) :
    7 * k ≤ 98 * u - Z ∧ (28 * u - 2 * k) - Z ≤ 70 * u - 5 * k ∧
    0 ≤ (28 * u - 2 * k) - Z := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem v_range (r s : Int) (h : s = r ∨ (s + 1 = r ∧ 2 ≤ r)) (hr : 1 ≤ r) :
    5 * r ≤ 70 * s - 30 * r ∧ 70 * s - 30 * r ≤ 40 * r := by
  refine ⟨?_, ?_⟩ <;> omega

theorem paid_bounds (r s : Int) (hs0 : 0 ≤ s) (hs : s ≤ r) :
    r + s ≤ 2 * r ∧ 35 * (r + s) ≤ 100 * r := by
  refine ⟨?_, ?_⟩ <;> omega

theorem half_budget_accounting (H t N v w : Int) :
    t * (N + v + w) + (H - t) * (N + v) = H * (N + v) + t * w := by
  have h1 : t * (N + v + w) = t * (N + v) + t * w := Int.mul_add t (N + v) w
  have h2 : (H - t) * (N + v) = H * (N + v) - t * (N + v) := by rw [Int.sub_mul]
  omega

theorem z0_solves (q r s dl z : Int) :
    5 * (q * z) = 2 * (dl * (7 * r - 5 * (s * z))) ↔
      (5 * q + 10 * (s * dl)) * z = 14 * (r * dl) := by
  have h1 : dl * (7 * r - 5 * (s * z)) = dl * (7 * r) - dl * (5 * (s * z)) := by
    rw [Int.mul_sub]
  have h2 : dl * (7 * r) = 7 * (dl * r) := Int.mul_left_comm dl 7 r
  have h3 : dl * (5 * (s * z)) = 5 * (dl * (s * z)) := Int.mul_left_comm dl 5 (s * z)
  have h4 : dl * (s * z) = s * (dl * z) := Int.mul_left_comm dl s z
  have h5 : (5 * q + 10 * (s * dl)) * z = 5 * q * z + 10 * (s * dl) * z :=
    Int.add_mul (5 * q) (10 * (s * dl)) z
  have h6 : 5 * q * z = 5 * (q * z) := Int.mul_assoc 5 q z
  have h7 : 10 * (s * dl) * z = 10 * (s * dl * z) := Int.mul_assoc 10 (s * dl) z
  have h8 : s * dl * z = s * (dl * z) := Int.mul_assoc s dl z
  have h9 : r * dl = dl * r := Int.mul_comm r dl
  constructor
  · intro h
    omega
  · intro h
    omega

theorem deficit_ratio (r s z0 z1 : Int) (hs : 0 ≤ s) (h0 : 0 ≤ z0) (h01 : z0 ≤ z1) :
    z0 * z1 * (7 * r - 5 * (s * z1)) ≤ z0 * z1 * (7 * r - 5 * (s * z0)) := by
  have h1 : 0 ≤ z1 := by omega
  have hsz : s * z0 ≤ s * z1 := Int.mul_le_mul_of_nonneg_left h01 hs
  have hd : 7 * r - 5 * (s * z1) ≤ 7 * r - 5 * (s * z0) := by omega
  have hz : 0 ≤ z0 * z1 := Int.mul_nonneg h0 h1
  exact Int.mul_le_mul_of_nonneg_left hd hz

theorem separation_fraction (z0 h : Int) (hh : 0 ≤ h) :
    (z0 ≤ h → z0 + h ≤ 2 * h) ∧ (h ≤ z0 → h * (z0 + h) ≤ 2 * (z0 * h)) := by
  constructor
  · intro hz
    omega
  · intro hz
    have h1 : h * (z0 + h) = h * z0 + h * h := Int.mul_add h z0 h
    have h2 : h * z0 = z0 * h := Int.mul_comm h z0
    have h3 : h * h ≤ z0 * h := Int.mul_le_mul_of_nonneg_right hz hh
    omega

theorem perturbation_range (u g z0 h z1 : Int) (hz1 : z1 = z0 + h) (h0 : 0 ≤ z0)
    (hh : 0 ≤ h) (hz0 : 4 * z0 ≤ g) (hhg : 4 * h ≤ g) (hg : g ≤ 16 * u) :
    2 * z1 ≤ g ∧ g ≤ 2 * (g - z1) ∧ 20 * u ≤ 28 * u - z1 ∧ u ≤ (2 * u + z1) - u := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem two_point_numerics :
    (5 + 100 = 105) ∧ (105 * 8 < 1600) ∧ (8 * 2 = 4 * 4) ∧ ((4 - 1) * 8 = 3 * (4 * 2)) := by
  decide

theorem repair_budget (m N E : Int) (hm : m ≤ N) (hE : 0 ≤ E) :
    m * (N + 2 * E) ≤ N * (m + 2 * E) := by
  have hE2 : 0 ≤ 2 * E := by omega
  have h1 : m * (N + 2 * E) = m * N + m * (2 * E) := Int.mul_add m N (2 * E)
  have h2 : N * (m + 2 * E) = N * m + N * (2 * E) := Int.mul_add N m (2 * E)
  have h3 : m * N = N * m := Int.mul_comm m N
  have h4 : m * (2 * E) ≤ N * (2 * E) := Int.mul_le_mul_of_nonneg_right hm hE2
  omega

theorem repair_weight (m E : Int) (hE : 0 ≤ E) :
    2 * E * m ≤ 2 * E * (m + 2 * E) := by
  have hE2 : 0 ≤ 2 * E := by omega
  have hle : m ≤ m + 2 * E := by omega
  exact Int.mul_le_mul_of_nonneg_left hle hE2

/-!
Real-valued population model for the interior two-group family.

A policy is a finite family of plans indexed by an arbitrary finite type. An index may carry
the free symbol, the private seed and the question. Decoders are arbitrary stochastic kernels.
Labels with side = true form group A and share the row P, the others share the row Q.
-/

noncomputable def countA {Y : Type} [Fintype Y] (side : Y → Bool) : ℝ :=
  ∑ y, (if side y then (1 : ℝ) else 0)

noncomputable def countB {Y : Type} [Fintype Y] (side : Y → Bool) : ℝ :=
  ∑ y, (if side y then (0 : ℝ) else 1)

theorem side_sum {Y : Type} [Fintype Y] (side : Y → Bool) (A B : ℝ) :
    ∑ y, (if side y then A else B) = countA side * A + countB side * B := by
  unfold countA countB
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : side y = true
  · simp only [if_pos hy]
    linarith
  · simp only [if_neg hy]
    linarith

theorem balanced_ratio (r s : ℝ) (hs : 1 ≤ s) (h : r ≤ s + 1) : 3 * r < 7 * s := by
  linarith

noncomputable def groupMass {Y : Type} [Fintype Y] (side : Y → Bool) (d : Y → ℝ) : ℝ :=
  ∑ y, (if side y then d y else 0)

theorem groupMass_nonneg {Y : Type} [Fintype Y] (side : Y → Bool) (d : Y → ℝ)
    (hd : ∀ y, 0 ≤ d y) : 0 ≤ groupMass side d := by
  unfold groupMass
  apply Finset.sum_nonneg
  intro y _
  by_cases hy : side y = true
  · rw [if_pos hy]
    exact hd y
  · exact le_of_eq (if_neg hy).symm

theorem groupMass_le_one {Y : Type} [Fintype Y] (side : Y → Bool) (d : Y → ℝ)
    (hd : ∀ y, 0 ≤ d y) (total : ∑ y, d y = 1) : groupMass side d ≤ 1 := by
  have h : groupMass side d ≤ ∑ y, d y := by
    unfold groupMass
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : side y = true
    · exact le_of_eq (if_pos hy)
    · rw [if_neg hy]
      exact hd y
  exact le_of_le_of_eq h total

def IsDecoder {Y : Type} [Fintype Y] (d : Bool → Y → ℝ) : Prop :=
  (∀ k y, 0 ≤ d k y) ∧ ∀ k, ∑ y, d k y = 1

noncomputable def rowLaw {Y H : Type} (side : Y → Bool) (P Q : H → ℝ) (y : Y) (h : H) : ℝ :=
  if side y then P h else Q h

/-- Success of label y when question f is purchased and decoded by the kernel d. -/
noncomputable def cellSuccess {Y H : Type} [Fintype H] (L : Y → H → ℝ) (f : H → Bool)
    (d : Bool → Y → ℝ) (y : Y) : ℝ :=
  ∑ h, L y h * d (f h) y

/-- Unnormalized success contributed by purchased plans with masses x. -/
noncomputable def paid {I Y H : Type} [Fintype I] [Fintype H] (L : Y → H → ℝ) (x : I → ℝ)
    (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (y : Y) : ℝ :=
  ∑ i, x i * cellSuccess L (ask i) (d i) y

theorem weighted_cell {Y H : Type} [Fintype Y] [Fintype H] (side : Y → Bool) (P Q : H → ℝ)
    (A B : ℝ) (f : H → Bool) (d : Bool → Y → ℝ) (hd : ∀ k, ∑ y, d k y = 1) :
    ∑ y, (if side y then A else B) * cellSuccess (rowLaw side P Q) f d y =
      ∑ h, (B * Q h + groupMass side (d (f h)) * (A * P h - B * Q h)) := by
  have step : ∀ y, (if side y then A else B) * cellSuccess (rowLaw side P Q) f d y =
      ∑ h, (B * Q h * d (f h) y +
        (if side y then d (f h) y else 0) * (A * P h - B * Q h)) := by
    intro y
    unfold cellSuccess rowLaw
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hy : side y = true
    · simp only [if_pos hy]
      linarith
    · simp only [if_neg hy]
      linarith
  rw [Finset.sum_congr rfl (fun y _ => step y), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hd (f h)]
  unfold groupMass
  linarith

theorem indicator_sum {H : Type} [Fintype H] [DecidableEq H] (t : H) (x : ℝ) :
    ∑ h : H, (if h = t then x else 0) = x := by
  simp

/-- Prior-weighted success of an arbitrary question and stochastic decoder. -/
theorem weighted_any {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H] (side : Y → Bool)
    (P Q : H → ℝ) (A B : ℝ) (a : H) (f : H → Bool) (d : Bool → Y → ℝ) (hd : IsDecoder d)
    (hQ : ∑ h, Q h = 1) (rest : ∀ h, h ≠ a → A * P h ≤ B * Q h)
    (ha : B * Q a ≤ A * P a) :
    ∑ y, (if side y then A else B) * cellSuccess (rowLaw side P Q) f d y ≤
      B + (A * P a - B * Q a) := by
  have bound : ∀ h, B * Q h + groupMass side (d (f h)) * (A * P h - B * Q h) ≤
      B * Q h + (if h = a then A * P a - B * Q a else 0) := by
    intro h
    have g0 := groupMass_nonneg side (d (f h)) (hd.1 (f h))
    have g1 := groupMass_le_one side (d (f h)) (hd.1 (f h)) (hd.2 (f h))
    by_cases e : h = a
    · rw [if_pos e]
      rw [e] at g0 g1 ⊢
      linarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 ha)]
    · rw [if_neg e]
      linarith [mul_nonneg g0 (sub_nonneg.2 (rest h e))]
  have total : ∑ h, (B * Q h + (if h = a then A * P a - B * Q a else 0)) =
      B + (A * P a - B * Q a) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hQ, indicator_sum, mul_one]
  rw [weighted_cell side P Q A B f d hd.2]
  exact le_of_le_of_eq (Finset.sum_le_sum (fun h _ => bound h)) total

/-- A question that fails to separate a tied pair is worth only the group B weight. -/
theorem weighted_merged {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H] (side : Y → Bool)
    (P Q : H → ℝ) (A B : ℝ) (a b : H) (hab : a ≠ b) (f : H → Bool) (d : Bool → Y → ℝ)
    (hd : IsDecoder d) (hQ : ∑ h, Q h = 1) (merge : f a = f b)
    (rest : ∀ h, h ≠ a → h ≠ b → A * P h ≤ B * Q h)
    (tie : A * (P a + P b) = B * (Q a + Q b)) :
    ∑ y, (if side y then A else B) * cellSuccess (rowLaw side P Q) f d y ≤ B := by
  have bound : ∀ h, B * Q h + groupMass side (d (f h)) * (A * P h - B * Q h) ≤
      B * Q h + groupMass side (d (f a)) * ((if h = a then A * P a - B * Q a else 0) +
        (if h = b then A * P b - B * Q b else 0)) := by
    intro h
    by_cases ea : h = a
    · have eb : h ≠ b := fun e => hab (ea.symm.trans e)
      exact le_of_eq (by rw [if_pos ea, if_neg eb, ea, add_zero])
    · by_cases eb : h = b
      · exact le_of_eq (by rw [if_neg ea, if_pos eb, eb, zero_add, merge])
      · have g0 := groupMass_nonneg side (d (f h)) (hd.1 (f h))
        rw [if_neg ea, if_neg eb]
        linarith [mul_nonneg g0 (sub_nonneg.2 (rest h ea eb))]
  have pair : ∑ h, ((if h = a then A * P a - B * Q a else 0) +
      (if h = b then A * P b - B * Q b else 0)) = 0 := by
    rw [Finset.sum_add_distrib, indicator_sum, indicator_sum]
    linarith
  have total : ∑ h, (B * Q h + groupMass side (d (f a)) *
      ((if h = a then A * P a - B * Q a else 0) +
        (if h = b then A * P b - B * Q b else 0))) = B := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQ, pair, mul_one,
      mul_zero, add_zero]
  rw [weighted_cell side P Q A B f d hd.2]
  exact le_of_le_of_eq (Finset.sum_le_sum (fun h _ => bound h)) total

theorem weighted_paid {I Y H : Type} [Fintype I] [Fintype Y] [Fintype H] (L : Y → H → ℝ)
    (x : I → ℝ) (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (prior : Y → ℝ) :
    ∑ y, prior y * paid L x ask d y =
      ∑ i, x i * ∑ y, prior y * cellSuccess L (ask i) (d i) y := by
  unfold paid
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  linarith

theorem sum_paid {I Y H : Type} [Fintype I] [Fintype Y] [Fintype H] (L : Y → H → ℝ)
    (x : I → ℝ) (ask : I → H → Bool) (d : I → Bool → Y → ℝ) :
    ∑ y, paid L x ask d y = ∑ i, x i * ∑ y, cellSuccess L (ask i) (d i) y := by
  unfold paid
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

theorem prior_lower {Y : Type} [Fintype Y] (prior val : Y → ℝ) (h0 : ∀ y, 0 ≤ prior y)
    (h1 : ∑ y, prior y = 1) (x : ℝ) (hx : ∀ y, x ≤ val y) :
    x ≤ ∑ y, prior y * val y := by
  have h : ∑ y, prior y * x ≤ ∑ y, prior y * val y :=
    Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hx y) (h0 y))
  rw [← Finset.sum_mul, h1, one_mul] at h
  exact h

/-- High questions put a and b together opposite c. -/
def high {H : Type} (a b c : H) (f : H → Bool) : Bool :=
  decide (f a = f b ∧ f a ≠ f c)

theorem high_merge {H : Type} (a b c : H) (f : H → Bool) (h : high a b c f = true) :
    f a = f b := by
  have g : f a = f b ∧ f a ≠ f c := of_decide_eq_true h
  exact g.1

/-- A question that is not high and joins a with b also joins them with c. -/
theorem high_else {H : Type} (a b c : H) (f : H → Bool)
    (h : high a b c f = true → False) (e : f a = f b) : f a = f c := by
  by_cases g : f a = f c
  · exact g
  · have j : f a = f b ∧ f a ≠ f c := And.intro e g
    have k : high a b c f = true := decide_eq_true j
    exact False.elim (h k)

theorem ordinary_cases (G : Bool → ℝ) (h0 : ∀ k, 0 ≤ G k) (h1 : ∀ k, G k ≤ 1) (u v : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (x y t : Bool)
    (hn : x = y → x = t) :
    1 + G x * v + G y * u - G t * (v + u) ≤ 1 + v := by
  have hv : 0 ≤ v := le_trans hu huv
  have a1 := mul_nonneg (h0 true) hu
  have a2 := mul_nonneg (h0 false) hu
  have a3 := mul_nonneg (h0 true) hv
  have a4 := mul_nonneg (h0 false) hv
  have b1 := mul_nonneg (sub_nonneg.2 (h1 true)) hu
  have b2 := mul_nonneg (sub_nonneg.2 (h1 false)) hu
  have b3 := mul_nonneg (sub_nonneg.2 (h1 true)) hv
  have b4 := mul_nonneg (sub_nonneg.2 (h1 false)) hv
  cases x
  · cases y
    · cases t
      · linarith
      · exact absurd (hn rfl) (by decide)
    · cases t
      · linarith
      · linarith
  · cases y
    · cases t
      · linarith
      · linarith
    · cases t
      · exact absurd (hn rfl) (by decide)
      · linarith

/-- A row with value x at a, y at b, e at each extra symbol and the remainder at c. -/
noncomputable def row {H : Type} [Fintype H] [DecidableEq H] (a b c : H) (e x y : ℝ)
    (h : H) : ℝ :=
  e + (if h = a then x - e else 0) + (if h = b then y - e else 0) +
    (if h = c then (1 - x - y - ((Fintype.card H : ℝ) - 3) * e) - e else 0)

theorem row_sum {H : Type} [Fintype H] [DecidableEq H] (a b c : H) (e x y : ℝ) :
    ∑ h : H, row a b c e x y h = 1 := by
  unfold row
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    indicator_sum, indicator_sum, indicator_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  linarith

theorem row_a {H : Type} [Fintype H] [DecidableEq H] (a b c : H) (hab : a ≠ b) (hac : a ≠ c)
    (e x y : ℝ) : row a b c e x y a = x := by
  unfold row
  rw [if_pos (rfl : a = a), if_neg hab, if_neg hac]
  linarith

theorem row_b {H : Type} [Fintype H] [DecidableEq H] (a b c : H) (hab : a ≠ b) (hbc : b ≠ c)
    (e x y : ℝ) : row a b c e x y b = y := by
  unfold row
  rw [if_neg hab.symm, if_pos (rfl : b = b), if_neg hbc]
  linarith

theorem row_c {H : Type} [Fintype H] [DecidableEq H] (a b c : H) (hac : a ≠ c) (hbc : b ≠ c)
    (e x y : ℝ) :
    row a b c e x y c = 1 - x - y - ((Fintype.card H : ℝ) - 3) * e := by
  unfold row
  rw [if_neg hac.symm, if_neg hbc.symm, if_pos (rfl : c = c)]
  linarith

theorem row_other {H : Type} [Fintype H] [DecidableEq H] (a b c : H) (e x y : ℝ) (h : H)
    (ha : h ≠ a) (hb : h ≠ b) (hc : h ≠ c) : row a b c e x y h = e := by
  unfold row
  rw [if_neg ha, if_neg hb, if_neg hc]
  linarith

/-- Admissible parameters. Balanced halves of at least two labels satisfy the ratio
    condition by balanced_ratio. With three symbols the value e cancels from both rows. -/
structure Source (Y H : Type) [Fintype Y] [Fintype H] where
  side : Y → Bool
  a : H
  b : H
  c : H
  e : ℝ
  z : ℝ
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  e_pos : 0 < e
  extra : ((Fintype.card H : ℝ) - 3) * e ≤ 1 / 100
  s_pos : 0 < countB side
  s_le : countB side ≤ countA side
  ratio : 3 * countA side < 7 * countB side
  z_nonneg : 0 ≤ z
  z_lt : z < 2 / 5 * (7 / 10 - (1 - 7 / 10 * (countB side / countA side)))

noncomputable def Source.r {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := countA F.side
noncomputable def Source.s {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := countB F.side
noncomputable def Source.q {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := 1 - 7 / 10 * (F.s / F.r)
noncomputable def Source.v {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := 7 / 10 - F.q
noncomputable def Source.u {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := 2 / 5 * (7 / 10 - F.q) - F.z
noncomputable def Source.E {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := ((Fintype.card H : ℝ) - 3) * F.e
noncomputable def Source.k {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := Inv.inv (7 / 5 * F.r - F.s * F.z)
/-- Optimal full-review minimum class success. -/
noncomputable def Source.T {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := 7 / 10 * Inv.inv F.r
/-- Loss per unit of high-question mass, equal to q z / (1.4 r - s z). -/
noncomputable def Source.D {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := F.q * F.z * F.k
noncomputable def Source.A {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := 7 / 5 * F.q * F.k
noncomputable def Source.B {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ℝ := (49 / 50 - F.z) * F.k
noncomputable def Source.P {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (h : H) : ℝ :=
  row F.a F.b F.c F.e (7 / 10) (7 / 25 - F.z) h
noncomputable def Source.Q {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (h : H) : ℝ :=
  row F.a F.b F.c F.e F.q (2 / 5 * F.q) h
noncomputable def Source.law {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : Y → H → ℝ := rowLaw F.side F.P F.Q

theorem Source.P_sum {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ∑ h, F.P h = 1 :=
  row_sum F.a F.b F.c F.e (7 / 10) (7 / 25 - F.z)
theorem Source.Q_sum {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : ∑ h, F.Q h = 1 :=
  row_sum F.a F.b F.c F.e F.q (2 / 5 * F.q)
theorem Source.P_a {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : F.P F.a = 7 / 10 :=
  row_a F.a F.b F.c F.ab F.ac F.e _ _
theorem Source.Q_a {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : F.Q F.a = F.q :=
  row_a F.a F.b F.c F.ab F.ac F.e _ _
theorem Source.P_b {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : F.P F.b = 7 / 25 - F.z :=
  row_b F.a F.b F.c F.ab F.bc F.e _ _
theorem Source.Q_b {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : F.Q F.b = 2 / 5 * F.q :=
  row_b F.a F.b F.c F.ab F.bc F.e _ _
theorem Source.P_c {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) :
    F.P F.c = 1 - 7 / 10 - (7 / 25 - F.z) - F.E :=
  row_c F.a F.b F.c F.ac F.bc F.e _ _
theorem Source.Q_c {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : F.Q F.c = 1 - F.q - 2 / 5 * F.q - F.E :=
  row_c F.a F.b F.c F.ac F.bc F.e _ _
theorem Source.P_other {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (h : H) (ha : h ≠ F.a) (hb : h ≠ F.b)
    (hc : h ≠ F.c) : F.P h = F.e :=
  row_other F.a F.b F.c F.e _ _ h ha hb hc
theorem Source.Q_other {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (h : H) (ha : h ≠ F.a) (hb : h ≠ F.b)
    (hc : h ≠ F.c) : F.Q h = F.e :=
  row_other F.a F.b F.c F.e _ _ h ha hb hc

theorem Source.scalars {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) :
    0 < F.r ∧ F.r * F.q = F.r - 7 / 10 * F.s ∧ 3 / 10 ≤ F.q ∧ F.q < 7 / 10 ∧
      0 < F.k ∧ F.k * (7 / 5 * F.r - F.s * F.z) = 1 ∧ F.r * F.T = 7 / 10 := by
  have hs : 0 < F.s := F.s_pos
  have hsr : F.s ≤ F.r := F.s_le
  have hv : 3 * F.r < 7 * F.s := F.ratio
  have hr : 0 < F.r := lt_of_lt_of_le hs hsr
  have hr0 : F.r ≠ 0 := ne_of_gt hr
  have hq : F.r * F.q = F.r - 7 / 10 * F.s := by
    have e : F.r * (F.s / F.r) = F.s := by
      rw [div_eq_mul_inv, mul_comm F.s, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
    unfold Source.q
    linarith
  have q0 : 3 / 10 ≤ F.q := by
    refine not_lt.mp ?_
    intro hn
    have h1 := mul_pos hr (sub_pos.2 hn)
    linarith
  have q1 : F.q < 7 / 10 := by
    refine not_le.mp ?_
    intro hn
    have h1 := mul_le_mul_of_nonneg_left hn hr.le
    linarith
  have hz : F.z < 2 / 5 * (7 / 10 - F.q) := F.z_lt
  have hn : 0 < 7 / 5 * F.r - F.s * F.z := by
    have z1 : F.z ≤ 1 := by linarith
    have h1 := mul_le_mul_of_nonneg_left z1 hs.le
    linarith
  refine ⟨hr, hq, q0, q1, ?_, ?_, ?_⟩
  · unfold Source.k
    exact inv_pos.mpr hn
  · unfold Source.k
    exact inv_mul_cancel₀ (ne_of_gt hn)
  · have e : F.r * Inv.inv F.r = 1 := mul_inv_cancel₀ hr0
    unfold Source.T
    linarith

theorem Source.prior_facts {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) :
    F.r * F.A + F.s * F.B = 1 ∧ 0 ≤ F.A ∧ F.A ≤ F.B ∧
      F.A * (7 / 10) - F.B * F.q = F.D ∧ F.B + F.D = F.T ∧ 0 ≤ F.D := by
  have hr := F.scalars.1
  have hq := F.scalars.2.1
  have q0 := F.scalars.2.2.1
  have q1 := F.scalars.2.2.2.1
  have hk := F.scalars.2.2.2.2.1
  have hk1 := F.scalars.2.2.2.2.2.1
  have hT := F.scalars.2.2.2.2.2.2
  have hz : F.z < 2 / 5 * (7 / 10 - F.q) := F.z_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : F.r * F.A + F.s * F.B =
        F.k * (7 / 5 * (F.r * F.q) + F.s * (49 / 50 - F.z)) := by
      unfold Source.A Source.B
      linarith
    rw [hq] at e1
    linarith
  · unfold Source.A
    exact mul_nonneg (by linarith) hk.le
  · unfold Source.A Source.B
    exact mul_le_mul_of_nonneg_right (by linarith) hk.le
  · unfold Source.A Source.B Source.D
    linarith
  · have e1 : F.r * (F.B + F.D) =
        F.k * (49 / 50 * F.r - F.z * F.r + F.z * (F.r * F.q)) := by
      unfold Source.B Source.D
      linarith
    rw [hq] at e1
    have e : F.r * (F.B + F.D) = F.r * F.T := by
      rw [hT]
      linarith
    exact mul_left_cancel₀ (ne_of_gt hr) e
  · unfold Source.D
    exact mul_nonneg (mul_nonneg (by linarith) F.z_nonneg) hk.le

theorem Source.uv {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : 0 ≤ F.u ∧ F.u ≤ F.v ∧ 0 ≤ F.v := by
  have q1 := F.scalars.2.2.2.1
  have hz : F.z < 2 / 5 * (7 / 10 - F.q) := F.z_lt
  have hz0 := F.z_nonneg
  unfold Source.u Source.v
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Every joint class-conditional response probability is strictly positive. -/
theorem Source.law_pos {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (y : Y) (h : H) : 0 < F.law y h := by
  have q0 := F.scalars.2.2.1
  have q1 := F.scalars.2.2.2.1
  have hz : F.z < 2 / 5 * (7 / 10 - F.q) := F.z_lt
  have hz0 := F.z_nonneg
  have hE : F.E ≤ 1 / 100 := F.extra
  have he := F.e_pos
  have hP : 0 < F.P h := by
    by_cases ha : h = F.a
    · rw [ha, F.P_a]
      linarith
    · by_cases hb : h = F.b
      · rw [hb, F.P_b]
        linarith
      · by_cases hc : h = F.c
        · rw [hc, F.P_c]
          linarith
        · rw [F.P_other h ha hb hc]
          exact he
  have hQ : 0 < F.Q h := by
    by_cases ha : h = F.a
    · rw [ha, F.Q_a]
      linarith
    · by_cases hb : h = F.b
      · rw [hb, F.Q_b]
        linarith
      · by_cases hc : h = F.c
        · rw [hc, F.Q_c]
          linarith
        · rw [F.Q_other h ha hb hc]
          exact he
  unfold Source.law rowLaw
  by_cases hy : F.side y = true
  · rw [if_pos hy]
    exact hP
  · rw [if_neg hy]
    exact hQ

theorem cert_c (q z k E : ℝ) (hk : 0 ≤ k) (h1 : 0 ≤ 1 - E)
    (h2 : 0 ≤ 49 / 50 - z - 7 / 5 * q) :
    7 / 5 * q * k * (1 - 7 / 10 - (7 / 25 - z) - E) ≤
      (49 / 50 - z) * k * (1 - q - 2 / 5 * q - E) := by
  have h := mul_nonneg hk (mul_nonneg h1 h2)
  have e : (49 / 50 - z) * k * (1 - q - 2 / 5 * q - E) -
      7 / 5 * q * k * (1 - 7 / 10 - (7 / 25 - z) - E) =
      k * ((1 - E) * (49 / 50 - z - 7 / 5 * q)) := by linarith
  linarith

theorem Source.rest_B {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (h : H) (ha : h ≠ F.a) (hb : h ≠ F.b) :
    F.A * F.P h ≤ F.B * F.Q h := by
  have q0 := F.scalars.2.2.1
  have q1 := F.scalars.2.2.2.1
  have hk := F.scalars.2.2.2.2.1
  have hAB := F.prior_facts.2.2.1
  have hz : F.z < 2 / 5 * (7 / 10 - F.q) := F.z_lt
  have hE : F.E ≤ 1 / 100 := F.extra
  by_cases hc : h = F.c
  · rw [hc, F.P_c, F.Q_c]
    exact cert_c F.q F.z F.k F.E hk.le (by linarith) (by linarith)
  · rw [F.P_other h ha hb hc, F.Q_other h ha hb hc]
    exact mul_le_mul_of_nonneg_right hAB F.e_pos.le

/-- Full-review certificate for every question and stochastic decoder. -/
theorem Source.question_bound {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (f : H → Bool) (d : Bool → Y → ℝ)
    (hd : IsDecoder d) :
    ∑ y, (if F.side y then F.A else F.B) * cellSuccess F.law f d y ≤
      F.T - (if high F.a F.b F.c f then F.D else 0) := by
  have hDa := F.prior_facts.2.2.2.1
  have hBT := F.prior_facts.2.2.2.2.1
  have hD := F.prior_facts.2.2.2.2.2
  unfold Source.law
  by_cases hh : high F.a F.b F.c f = true
  · have tie : F.A * (F.P F.a + F.P F.b) = F.B * (F.Q F.a + F.Q F.b) := by
      rw [F.P_a, F.P_b, F.Q_a, F.Q_b]
      unfold Source.A Source.B
      linarith
    have h := weighted_merged F.side F.P F.Q F.A F.B F.a F.b F.ab f d hd F.Q_sum
      (high_merge F.a F.b F.c f hh) F.rest_B tie
    rw [if_pos hh]
    linarith
  · have rest : ∀ h, h ≠ F.a → F.A * F.P h ≤ F.B * F.Q h := by
      intro h ha
      by_cases hb : h = F.b
      · have e : F.B * (2 / 5 * F.q) - F.A * (7 / 25 - F.z) = F.D := by
          unfold Source.A Source.B Source.D
          linarith
        rw [hb, F.P_b, F.Q_b]
        linarith
      · exact F.rest_B h ha hb
    have first_symbol : F.B * F.Q F.a ≤ F.A * F.P F.a := by
      rw [F.P_a, F.Q_a]
      linarith
    have h := weighted_any F.side F.P F.Q F.A F.B F.a f d hd F.Q_sum rest first_symbol
    rw [F.P_a, F.Q_a] at h
    rw [if_neg hh]
    linarith

noncomputable def Source.highMass {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {I : Type} [Fintype I] (F : Source Y H) (w : I → ℝ)
    (ask : I → H → Bool) : ℝ :=
  ∑ i, (if high F.a F.b F.c (ask i) then w i else 0)

theorem Source.highMass_nonneg {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {I : Type} [Fintype I] (F : Source Y H) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ask : I → H → Bool) : 0 ≤ F.highMass w ask := by
  unfold Source.highMass
  apply Finset.sum_nonneg
  intro i _
  by_cases hh : high F.a F.b F.c (ask i) = true
  · rw [if_pos hh]
    exact hw i
  · exact le_of_eq (if_neg hh).symm

theorem Source.highMass_le {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {I : Type} [Fintype I] (F : Source Y H) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ask : I → H → Bool) : F.highMass w ask ≤ ∑ i, w i := by
  unfold Source.highMass
  apply Finset.sum_le_sum
  intro i _
  by_cases hh : high F.a F.b F.c (ask i) = true
  · exact le_of_eq (if_pos hh)
  · rw [if_neg hh]
    exact hw i

theorem Source.highMass_mono {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {I : Type} [Fintype I] (F : Source Y H) (x w : I → ℝ)
    (ask : I → H → Bool) (hxw : ∀ i, x i ≤ w i) :
    F.highMass x ask ≤ F.highMass w ask := by
  unfold Source.highMass
  apply Finset.sum_le_sum
  intro i _
  by_cases hh : high F.a F.b F.c (ask i) = true
  · rw [if_pos hh, if_pos hh]
    exact hxw i
  · have e1 : (if high F.a F.b F.c (ask i) then x i else 0) = 0 := if_neg hh
    have e2 : (if high F.a F.b F.c (ask i) then w i else 0) = 0 := if_neg hh
    exact le_of_eq (e1.trans e2.symm)

/-- Any full lottery loses at least D per unit of high-question mass. -/
theorem Source.full_upper {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {I : Type} [Fintype I] (F : Source Y H) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (ask : I → H → Bool)
    (d : I → Bool → Y → ℝ) (hd : ∀ i, IsDecoder (d i)) (x : ℝ)
    (hx : ∀ y, x ≤ paid F.law w ask d y) :
    x ≤ F.T - F.highMass w ask * F.D := by
  have hsum := F.prior_facts.1
  have hA := F.prior_facts.2.1
  have hAB := F.prior_facts.2.2.1
  have p1 : ∑ y, (if F.side y then F.A else F.B) = 1 := by
    rw [side_sum]
    exact hsum
  have p0 : ∀ y, 0 ≤ (if F.side y then F.A else F.B) := by
    intro y
    by_cases hy : F.side y = true
    · rw [if_pos hy]
      exact hA
    · rw [if_neg hy]
      exact le_trans hA hAB
  have lower : x ≤ ∑ y, (if F.side y then F.A else F.B) * paid F.law w ask d y :=
    prior_lower (fun y => if F.side y then F.A else F.B) (paid F.law w ask d) p0 p1 x hx
  have lower2 : x ≤ ∑ i, w i *
      ∑ y, (if F.side y then F.A else F.B) * cellSuccess F.law (ask i) (d i) y :=
    le_of_le_of_eq lower
      (weighted_paid F.law w ask d (fun y => if F.side y then F.A else F.B))
  have bound : ∀ i, w i *
      (∑ y, (if F.side y then F.A else F.B) * cellSuccess F.law (ask i) (d i) y) +
      (if high F.a F.b F.c (ask i) then w i else 0) * F.D ≤ w i * F.T := by
    intro i
    have h := mul_le_mul_of_nonneg_left (F.question_bound (ask i) (d i) (hd i)) (hw i)
    by_cases hh : high F.a F.b F.c (ask i) = true
    · rw [if_pos hh] at h ⊢
      linarith
    · rw [if_neg hh] at h ⊢
      linarith
  have up := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, total, one_mul] at up
  have up2 : (∑ i, w i *
      ∑ y, (if F.side y then F.A else F.B) * cellSuccess F.law (ask i) (d i) y) +
      F.highMass w ask * F.D ≤ F.T := up
  linarith

/-- Exact total class success of one purchased question. -/
theorem Source.sum_cell {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (f : H → Bool) (d : Bool → Y → ℝ)
    (hd : IsDecoder d) :
    ∑ y, cellSuccess F.law f d y =
      1 + groupMass F.side (d (f F.a)) * F.v + groupMass F.side (d (f F.b)) * F.u -
        groupMass F.side (d (f F.c)) * (F.v + F.u) := by
  have point : ∀ h, 1 * F.Q h + groupMass F.side (d (f h)) * (1 * F.P h - 1 * F.Q h) =
      F.Q h + ((if h = F.a then groupMass F.side (d (f F.a)) * F.v else 0) +
        (if h = F.b then groupMass F.side (d (f F.b)) * F.u else 0) +
        (if h = F.c then 0 - groupMass F.side (d (f F.c)) * (F.v + F.u) else 0)) := by
    intro h
    by_cases ha : h = F.a
    · rw [ha, if_pos (rfl : F.a = F.a), if_neg F.ab, if_neg F.ac, F.P_a, F.Q_a]
      unfold Source.v
      linarith
    · by_cases hb : h = F.b
      · rw [hb, if_neg F.ab.symm, if_pos (rfl : F.b = F.b), if_neg F.bc, F.P_b, F.Q_b]
        unfold Source.u
        linarith
      · by_cases hc : h = F.c
        · rw [hc, if_neg F.ac.symm, if_neg F.bc.symm, if_pos (rfl : F.c = F.c),
            F.P_c, F.Q_c]
          unfold Source.v Source.u
          linarith
        · rw [if_neg ha, if_neg hb, if_neg hc, F.P_other h ha hb hc,
            F.Q_other h ha hb hc]
          linarith
  have s1 : ∑ y, cellSuccess F.law f d y =
      ∑ y, (if F.side y then (1 : ℝ) else 1) *
        cellSuccess (rowLaw F.side F.P F.Q) f d y := by
        unfold Source.law
        apply Finset.sum_congr rfl
        intro y _
        rw [ite_self, one_mul]
  rw [s1, weighted_cell F.side F.P F.Q 1 1 f d hd.2,
    Finset.sum_congr rfl (fun h _ => point h), Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    indicator_sum, indicator_sum, indicator_sum, F.Q_sum]
  linarith

theorem Source.sum_cell_le {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (f : H → Bool) (d : Bool → Y → ℝ)
    (hd : IsDecoder d) :
    ∑ y, cellSuccess F.law f d y ≤
      1 + F.v + (if high F.a F.b F.c f then F.u else 0) := by
  have hu := F.uv.1
  have huv := F.uv.2.1
  have hv := F.uv.2.2
  rw [F.sum_cell f d hd]
  have h0 : ∀ k, 0 ≤ groupMass F.side (d k) :=
    fun k => groupMass_nonneg F.side (d k) (hd.1 k)
  have h1 : ∀ k, groupMass F.side (d k) ≤ 1 :=
    fun k => groupMass_le_one F.side (d k) (hd.1 k) (hd.2 k)
  by_cases hh : high F.a F.b F.c f = true
  · rw [if_pos hh]
    have p1 := mul_nonneg (sub_nonneg.2 (h1 (f F.a))) hv
    have p2 := mul_nonneg (sub_nonneg.2 (h1 (f F.b))) hu
    have p3 := mul_nonneg (h0 (f F.c)) (add_nonneg hv hu)
    linarith [p1, p2, p3]
  · rw [if_neg hh, add_zero]
    exact ordinary_cases (fun k => groupMass F.side (d k)) h0 h1 F.u F.v hu huv
      (f F.a) (f F.b) (f F.c) (high_else F.a F.b F.c f hh)

theorem Source.const_sum {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (x : ℝ) :
    ∑ _y : Y, x = (F.r + F.s) * x := by
  have h : ∑ _y : Y, x = ∑ y, (if F.side y then x else x) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [ite_self]
  rw [h, side_sum]
  unfold Source.r Source.s
  linarith

/-- Half-review upper bound over all questions, decoders and free guessing masses. -/
theorem Source.half_upper {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {I : Type} [Fintype I] (F : Source Y H) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (budget : ∑ i, x i ≤ 1 / 2) (ask : I → H → Bool)
    (d : I → Bool → Y → ℝ) (hd : ∀ i, IsDecoder (d i)) (free : Y → ℝ)
    (hfree : ∑ y, free y = 1 - ∑ i, x i) (val : ℝ)
    (hval : ∀ y, val ≤ free y + paid F.law x ask d y) :
    (F.r + F.s) * val ≤ 1 + F.v / 2 + F.u * F.highMass x ask := by
  have hv0 := F.uv.2.2
  have h1 : ∑ _y : Y, val ≤ ∑ y, (free y + paid F.law x ask d y) :=
    Finset.sum_le_sum (fun y _ => hval y)
  rw [F.const_sum val, Finset.sum_add_distrib, hfree, sum_paid] at h1
  have bound : ∀ i, x i * (∑ y, cellSuccess F.law (ask i) (d i) y) ≤
      x i * (1 + F.v) + F.u * (if high F.a F.b F.c (ask i) then x i else 0) := by
    intro i
    have h := mul_le_mul_of_nonneg_left (F.sum_cell_le (ask i) (d i) (hd i)) (hx i)
    by_cases hh : high F.a F.b F.c (ask i) = true
    · rw [if_pos hh] at h ⊢
      linarith
    · rw [if_neg hh] at h ⊢
      linarith
  have up := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at up
  have up2 : ∑ i, x i * (∑ y, cellSuccess F.law (ask i) (d i) y) ≤
      (∑ i, x i) * (1 + F.v) + F.u * F.highMass x ask := up
  have h2 := mul_nonneg (sub_nonneg.2 budget) hv0
  linarith [h1, up2, h2]

/-! Attaining policies. -/

def isoQ {H : Type} [DecidableEq H] (a h : H) : Bool := decide (h = a)

def pairQ {H : Type} [DecidableEq H] (a b h : H) : Bool := decide (Or (h = a) (h = b))

theorem iso_sum {H : Type} [Fintype H] [DecidableEq H] (a : H) (R : H → ℝ) :
    ∑ h, (if isoQ a h then R h else 0) = R a := by
  unfold isoQ
  simp

theorem pair_sum {H : Type} [Fintype H] [DecidableEq H] (a b : H) (hab : a ≠ b) (R : H → ℝ) :
    ∑ h, (if pairQ a b h then R h else 0) = R a + R b := by
  have point : ∀ h, (if pairQ a b h then R h else 0) =
      (if h = a then R a else 0) + (if h = b then R b else 0) := by
    intro h
    unfold pairQ
    by_cases ha : h = a
    · simp [ha, hab]
    · by_cases hb : h = b
      · simp [hb, hab.symm]
      · simp [ha, hb]
  rw [Finset.sum_congr rfl (fun h _ => point h), Finset.sum_add_distrib,
    indicator_sum, indicator_sum]

def pick {X : Type} (x y : X) (i : Bool) : X := cond i x y

theorem pick_true {X : Type} (x y : X) : pick x y true = x := rfl
theorem pick_false {X : Type} (x y : X) : pick x y false = y := rfl

theorem sum_two (f : Bool → ℝ) : ∑ i, f i = f true + f false := by
  simp

theorem paid_pick {Y H : Type} [Fintype H] (L : Y → H → ℝ) (x x' : ℝ) (f f' : H → Bool)
    (d : Bool → Bool → Y → ℝ) (y : Y) :
    paid L (pick x x') (pick f f') d y =
      x * cellSuccess L f (d true) y + x' * cellSuccess L f' (d false) y := by
  unfold paid
  rw [sum_two]
  simp only [pick_true, pick_false]

/-- On a positive answer choose group A with probability m, otherwise group B.
    On a negative answer choose group B. Guess uniformly within the chosen group. -/
noncomputable def Source.dec {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (m : ℝ) (k : Bool) (y : Y) : ℝ :=
  if k then (if F.side y then m * Inv.inv F.r else (1 - m) * Inv.inv F.s)
  else (if F.side y then 0 else Inv.inv F.s)

theorem Source.dec_ok {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    IsDecoder (F.dec m) := by
  have hr : 0 < F.r := F.scalars.1
  have hs : 0 < F.s := F.s_pos
  have jr := inv_pos.mpr hr
  have js := inv_pos.mpr hs
  unfold IsDecoder
  constructor
  · intro k y
    unfold Source.dec
    by_cases hk : k = true
    · rw [if_pos hk]
      by_cases hy : F.side y = true
      · rw [if_pos hy]
        exact mul_nonneg h0 jr.le
      · rw [if_neg hy]
        exact mul_nonneg (sub_nonneg.2 h1) js.le
    · rw [if_neg hk]
      by_cases hy : F.side y = true
      · exact le_of_eq (if_pos hy).symm
      · rw [if_neg hy]
        exact js.le
  · intro k
    cases k
    · have h : ∑ y, F.dec m false y = countA F.side * 0 + countB F.side * Inv.inv F.s := by
        rw [← side_sum]
        apply Finset.sum_congr rfl
        intro y _
        unfold Source.dec
        exact if_neg (by decide)
      have e : countB F.side * Inv.inv F.s = 1 := mul_inv_cancel₀ (ne_of_gt hs)
      rw [h, e, mul_zero, zero_add]
    · have h : ∑ y, F.dec m true y =
          countA F.side * (m * Inv.inv F.r) + countB F.side * ((1 - m) * Inv.inv F.s) := by
        rw [← side_sum]
        apply Finset.sum_congr rfl
        intro y _
        unfold Source.dec
        exact if_pos (rfl : true = true)
      have e1 : countA F.side * Inv.inv F.r = 1 := mul_inv_cancel₀ (ne_of_gt hr)
      have e2 : countB F.side * Inv.inv F.s = 1 := mul_inv_cancel₀ (ne_of_gt hs)
      have e3 : m * (countA F.side * Inv.inv F.r) +
          (1 - m) * (countB F.side * Inv.inv F.s) = 1 := by
        rw [e1, e2]
        linarith
      rw [h]
      linarith

theorem Source.cell_A {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (m : ℝ) (f : H → Bool) (y : Y)
    (hy : F.side y = true) :
    cellSuccess F.law f (F.dec m) y =
      m * Inv.inv F.r * ∑ h, (if f h then F.P h else 0) := by
  unfold cellSuccess Source.law rowLaw Source.dec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hf : f h = true
  · simp only [if_pos hy, if_pos hf]
    linarith
  · simp only [if_pos hy, if_neg hf]
    linarith

theorem Source.cell_B {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (m : ℝ) (f : H → Bool) (y : Y)
    (hy : F.side y ≠ true) :
    cellSuccess F.law f (F.dec m) y =
      Inv.inv F.s * (1 - m * ∑ h, (if f h then F.Q h else 0)) := by
  have point : ∀ h, F.law y h * F.dec m (f h) y =
      Inv.inv F.s * F.Q h + (0 - Inv.inv F.s * m) * (if f h then F.Q h else 0) := by
    intro h
    unfold Source.law rowLaw Source.dec
    by_cases hf : f h = true
    · simp only [if_neg hy, if_pos hf]
      linarith
    · simp only [if_neg hy, if_neg hf]
      linarith
  unfold cellSuccess
  rw [Finset.sum_congr rfl (fun h _ => point h), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, F.Q_sum]
  linarith

theorem Source.s_mul_T {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : F.s * F.T = 1 - F.q := by
  unfold Source.T Source.q
  rw [div_eq_mul_inv F.s F.r]
  linarith

theorem Source.iso_success {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (y : Y) :
    cellSuccess F.law (isoQ F.a) (F.dec 1) y = F.T := by
  have hs : 0 < F.s := F.s_pos
  by_cases hy : F.side y = true
  · rw [F.cell_A 1 _ y hy, iso_sum, F.P_a]
    unfold Source.T
    linarith
  · rw [F.cell_B 1 _ y hy, iso_sum, F.Q_a, one_mul, ← F.s_mul_T, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hs), one_mul]

theorem Source.pair_success {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (y : Y) :
    cellSuccess F.law (pairQ F.a F.b) (F.dec (F.r * F.k)) y = F.B := by
  have hr : 0 < F.r := F.scalars.1
  have hs : 0 < F.s := F.s_pos
  by_cases hy : F.side y = true
  · rw [F.cell_A _ _ y hy, pair_sum F.a F.b F.ab, F.P_a, F.P_b]
    have e1 : F.r * F.k * Inv.inv F.r * (7 / 10 + (7 / 25 - F.z)) =
        (F.r * Inv.inv F.r) * ((49 / 50 - F.z) * F.k) := by linarith
    unfold Source.B
    rw [e1, mul_inv_cancel₀ (ne_of_gt hr), one_mul]
  · have h := F.prior_facts.1
    have e : 1 - F.r * F.k * (F.q + 2 / 5 * F.q) = F.s * F.B := by
      unfold Source.A at h
      linarith
    rw [F.cell_B _ _ y hy, pair_sum F.a F.b F.ab, F.Q_a, F.Q_b, e, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hs), one_mul]

/-- Mean error at most the free Bayes error plus one point. Free guessing has total
    class success one here, so its mean success is 1 / (r + s). -/
def Source.Ceiling {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (S : Y → ℝ) : Prop :=
  1 - (F.r + F.s) / 100 ≤ ∑ y, S y

def Source.FullOK {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {I : Type} [Fintype I] (F : Source Y H) (w : I → ℝ)
    (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (val : ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, IsDecoder (d i)) ∧
    F.Ceiling (paid F.law w ask d) ∧ ∀ y, val ≤ paid F.law w ask d y

def Source.HalfOK {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {I : Type} [Fintype I] (F : Source Y H) (x : I → ℝ)
    (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (free : Y → ℝ) (val : ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2 ∧ (∀ i, IsDecoder (d i)) ∧ (∀ y, 0 ≤ free y) ∧
    ∑ y, free y = 1 - ∑ i, x i ∧ F.Ceiling (fun y => free y + paid F.law x ask d y) ∧
    ∀ y, val ≤ free y + paid F.law x ask d y

theorem Source.full_witness {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (val : ℝ)
    (hval : val ≤ F.T - t * F.D) :
    F.FullOK (pick t (1 - t)) (pick (pairQ F.a F.b) (isoQ F.a))
      (pick (F.dec (F.r * F.k)) (F.dec 1)) val := by
  have hr := F.scalars.1
  have q0 := F.scalars.2.2.1
  have q1 := F.scalars.2.2.2.1
  have hk := F.scalars.2.2.2.2.1
  have hk1 := F.scalars.2.2.2.2.2.1
  have hsum := F.prior_facts.1
  have hAB := F.prior_facts.2.2.1
  have hBT := F.prior_facts.2.2.2.2.1
  have hD := F.prior_facts.2.2.2.2.2
  have hs : 0 < F.s := F.s_pos
  have hsr : F.s ≤ F.r := F.s_le
  have hz : F.z < 2 / 5 * (7 / 10 - F.q) := F.z_lt
  have m0 : 0 ≤ F.r * F.k := mul_nonneg hr.le hk.le
  have m1 : F.r * F.k ≤ 1 := by
    have z1 : F.z ≤ 2 / 5 := by linarith
    have a1 := mul_le_mul_of_nonneg_left z1 hs.le
    have a2 : F.r ≤ 7 / 5 * F.r - F.s * F.z := by linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hk.le
    linarith
  have hp : ∀ y, paid F.law (pick t (1 - t)) (pick (pairQ F.a F.b) (isoQ F.a))
      (pick (F.dec (F.r * F.k)) (F.dec 1)) y = F.T - t * F.D := by
    intro y
    have e : F.B = F.T - F.D := by linarith
    rw [paid_pick, pick_true, pick_false, F.pair_success y, F.iso_success y, e]
    linarith
  have hB : F.B ≤ F.T - t * F.D := by
    linarith [mul_nonneg (sub_nonneg.2 h1) hD]
  have big : 1 ≤ (F.r + F.s) * (F.T - t * F.D) := by
    have b1 := mul_le_mul_of_nonneg_left hB (add_pos hr hs).le
    have b2 := mul_le_mul_of_nonneg_left hAB hr.le
    linarith
  unfold Source.FullOK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact sub_nonneg.2 h1
    · exact h0
  · rw [sum_two]
    simp only [pick_true, pick_false]
    linarith
  · intro i
    cases i
    · exact F.dec_ok 1 zero_le_one (le_refl 1)
    · exact F.dec_ok (F.r * F.k) m0 m1
  · unfold Source.Ceiling
    rw [Finset.sum_congr rfl (fun y _ => hp y), F.const_sum]
    linarith
  · intro y
    rw [hp y]
    exact hval

/-- Half-review value when high questions receive purchased mass t. -/
noncomputable def Source.V {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) : ℝ :=
  (1 + F.v / 2 + F.u * t) * Inv.inv (F.r + F.s)
noncomputable def Source.pA {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) : ℝ :=
  t * (Inv.inv F.r * (49 / 50 - F.z)) + (1 / 2 - t) * F.T
noncomputable def Source.pB {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) : ℝ :=
  t * (Inv.inv F.s * (1 - 7 / 5 * F.q)) + (1 / 2 - t) * F.T
/-- Free guessing mass that equalizes all class successes. -/
noncomputable def Source.fill {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) (y : Y) : ℝ :=
  if F.side y then F.V t - F.pA t else F.V t - F.pB t

theorem Source.V_mul {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) :
    (F.r + F.s) * F.V t = 1 + F.v / 2 + F.u * t := by
  have hs : 0 < F.s := F.s_pos
  have hK : 0 < F.r + F.s := add_pos F.scalars.1 hs
  have e : (F.r + F.s) * F.V t =
      (1 + F.v / 2 + F.u * t) * ((F.r + F.s) * Inv.inv (F.r + F.s)) := by
    unfold Source.V
    linarith
  rw [e, mul_inv_cancel₀ (ne_of_gt hK), mul_one]

theorem half_inv_aux (r s a R : ℝ) (h1 : r * a = 1) (h2 : (r + s) * R = 1)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hsr : s ≤ r) : a / 2 ≤ R := by
  have h3 := mul_nonneg (mul_nonneg ha hR) (sub_nonneg.2 hsr)
  have h4 : a * R * (r - s) = 2 * R * (r * a) - a * ((r + s) * R) := by linarith
  rw [h1, h2] at h4
  linarith

theorem Source.base_le {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) (h0 : 0 ≤ t) : Inv.inv F.r / 2 ≤ F.V t := by
  have hu := F.uv.1
  have hv := F.uv.2.2
  have hr : 0 < F.r := F.scalars.1
  have hs : 0 < F.s := F.s_pos
  have hK : 0 < F.r + F.s := add_pos hr hs
  have jK := inv_pos.mpr hK
  have h1 := half_inv_aux F.r F.s (Inv.inv F.r) (Inv.inv (F.r + F.s))
    (mul_inv_cancel₀ (ne_of_gt hr))
    (mul_inv_cancel₀ (ne_of_gt hK)) (inv_pos.mpr hr).le jK.le F.s_le
  have h2 : 1 ≤ 1 + F.v / 2 + F.u * t := by linarith [mul_nonneg hu h0]
  have h3 := mul_le_mul_of_nonneg_right h2 jK.le
  rw [one_mul] at h3
  exact le_trans h1 h3

theorem Source.pA_le {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    F.pA t ≤ F.V t := by
  have hr : 0 < F.r := F.scalars.1
  have b := F.base_le t h0
  have n : 0 ≤ 1 / 2 - (t * (49 / 50 - F.z) + (1 / 2 - t) * (7 / 10)) := by
    linarith [mul_nonneg h0 F.z_nonneg]
  have h := mul_nonneg (inv_pos.mpr hr).le n
  unfold Source.pA Source.T
  linarith [h, b]

theorem Source.pB_le {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    F.pB t ≤ F.V t := by
  have hr := F.scalars.1
  have q0 := F.scalars.2.2.1
  have hs : 0 < F.s := F.s_pos
  have b := F.base_le t h0
  have e : Inv.inv F.s * (1 - F.q) = F.T := by
    rw [← F.s_mul_T, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
  have qn : 0 ≤ F.q := by linarith
  have n := mul_nonneg (inv_pos.mpr hs).le qn
  have c : Inv.inv F.s * (1 - 7 / 5 * F.q) ≤ F.T := by linarith [n, e]
  have c2 := mul_le_mul_of_nonneg_left c h0
  have c3 : F.T = 7 / 10 * Inv.inv F.r := rfl
  have jr := inv_pos.mpr hr
  unfold Source.pB
  linarith [c2, c3, b, jr]

theorem Source.fill_total {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) :
    F.r * (F.V t - F.pA t) + F.s * (F.V t - F.pB t) = 1 - 1 / 2 := by
  have hr := F.scalars.1
  have hT := F.scalars.2.2.2.2.2.2
  have hs : 0 < F.s := F.s_pos
  have e2 : F.r * F.pA t = t * (49 / 50 - F.z) + (1 / 2 - t) * (7 / 10) := by
    have b : F.r * F.pA t =
        t * ((F.r * Inv.inv F.r) * (49 / 50 - F.z)) + (1 / 2 - t) * (F.r * F.T) := by
      unfold Source.pA
      linarith
    rw [b, mul_inv_cancel₀ (ne_of_gt hr), hT, one_mul]
  have e3 : F.s * F.pB t = t * (1 - 7 / 5 * F.q) + (1 / 2 - t) * (1 - F.q) := by
    have b : F.s * F.pB t =
        t * ((F.s * Inv.inv F.s) * (1 - 7 / 5 * F.q)) + (1 / 2 - t) * (F.s * F.T) := by
      unfold Source.pB
      linarith
    rw [b, mul_inv_cancel₀ (ne_of_gt hs), F.s_mul_T, one_mul]
  have e4 : F.r * (F.V t - F.pA t) + F.s * (F.V t - F.pB t) =
      (F.r + F.s) * F.V t - F.r * F.pA t - F.s * F.pB t := by linarith
  rw [e4, F.V_mul t, e2, e3]
  unfold Source.v Source.u
  linarith

theorem Source.half_paid {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) (y : Y) :
    paid F.law (pick t (1 / 2 - t)) (pick (pairQ F.a F.b) (isoQ F.a))
      (fun _ => F.dec 1) y = if F.side y then F.pA t else F.pB t := by
  have e : paid F.law (pick t (1 / 2 - t)) (pick (pairQ F.a F.b) (isoQ F.a))
      (fun _ => F.dec 1) y = t * cellSuccess F.law (pairQ F.a F.b) (F.dec 1) y +
        (1 / 2 - t) * cellSuccess F.law (isoQ F.a) (F.dec 1) y :=
    paid_pick F.law t (1 / 2 - t) (pairQ F.a F.b) (isoQ F.a) (fun _ => F.dec 1) y
  rw [e, F.iso_success y]
  by_cases hy : F.side y = true
  · rw [if_pos hy, F.cell_A 1 _ y hy, pair_sum F.a F.b F.ab, F.P_a, F.P_b]
    unfold Source.pA
    linarith
  · rw [if_neg hy, F.cell_B 1 _ y hy, pair_sum F.a F.b F.ab, F.Q_a, F.Q_b]
    unfold Source.pB
    linarith

theorem Source.half_witness {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    F.HalfOK (pick t (1 / 2 - t)) (pick (pairQ F.a F.b) (isoQ F.a)) (fun _ => F.dec 1)
      (F.fill t) (F.V t) := by
  have hu := F.uv.1
  have hv := F.uv.2.2
  have hr : 0 < F.r := F.scalars.1
  have hs : 0 < F.s := F.s_pos
  have tot : ∑ i, pick t (1 / 2 - t) i = 1 / 2 := by
    rw [sum_two]
    simp only [pick_true, pick_false]
    linarith
  have all : ∀ y, F.fill t y + paid F.law (pick t (1 / 2 - t))
      (pick (pairQ F.a F.b) (isoQ F.a)) (fun _ => F.dec 1) y = F.V t := by
    intro y
    rw [F.half_paid t y]
    unfold Source.fill
    by_cases hy : F.side y = true
    · simp only [if_pos hy]
      linarith
    · simp only [if_neg hy]
      linarith
  have sumV : ∑ y, (F.fill t y + paid F.law (pick t (1 / 2 - t))
      (pick (pairQ F.a F.b) (isoQ F.a)) (fun _ => F.dec 1) y) =
      1 + F.v / 2 + F.u * t := by
    rw [Finset.sum_congr rfl (fun y _ => all y), F.const_sum, F.V_mul t]
  unfold Source.HalfOK
  refine ⟨?_, le_of_eq tot, fun _ => F.dec_ok 1 zero_le_one (le_refl 1), ?_, ?_, ?_,
    fun y => le_of_eq (all y).symm⟩
  · intro i
    cases i
    · exact sub_nonneg.2 h1
    · exact h0
  · intro y
    have a1 := F.pA_le t h0 h1
    have a2 := F.pB_le t h0 h1
    unfold Source.fill
    by_cases hy : F.side y = true
    · rw [if_pos hy]
      exact sub_nonneg.2 a1
    · rw [if_neg hy]
      exact sub_nonneg.2 a2
  · rw [tot]
    unfold Source.fill
    rw [side_sum]
    exact F.fill_total t
  · have g : 1 - (F.r + F.s) / 100 ≤ ∑ y, (F.fill t y + paid F.law (pick t (1 / 2 - t))
        (pick (pairQ F.a F.b) (isoQ F.a)) (fun _ => F.dec 1) y) := by
      rw [sumV]
      linarith [mul_nonneg hu h0]
    exact g

/-! Exact population values. -/

def Source.FullFeasible {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (val : ℝ) : Prop :=
  Exists fun (I : Type) => Exists fun (_ : Fintype I) => Exists fun (w : I → ℝ) =>
    Exists fun (ask : I → H → Bool) => Exists fun (d : I → Bool → Y → ℝ) =>
      F.FullOK w ask d val

def Source.JointFeasible {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (val : ℝ) : Prop :=
  Exists fun (I : Type) => Exists fun (_ : Fintype I) => Exists fun (x : I → ℝ) =>
    Exists fun (ask : I → H → Bool) => Exists fun (d : I → Bool → Y → ℝ) =>
      Exists fun (free : Y → ℝ) => F.HalfOK x ask d free val

/-- Refitting thins a lottery that is within slack of the full-review optimum. The full
    and scarce decoders are chosen separately. -/
def Source.RefitFeasible {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (slack val : ℝ) : Prop :=
  Exists fun (I : Type) => Exists fun (_ : Fintype I) => Exists fun (w : I → ℝ) =>
    Exists fun (ask : I → H → Bool) => Exists fun (full : I → Bool → Y → ℝ) =>
      Exists fun (x : I → ℝ) => Exists fun (d : I → Bool → Y → ℝ) =>
        Exists fun (free : Y → ℝ) =>
          F.FullOK w ask full (F.T - slack) ∧ (∀ i, x i ≤ w i) ∧ F.HalfOK x ask d free val

def Source.fullSet {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : Set ℝ := setOf (fun val => F.FullFeasible val)
def Source.jointSet {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : Set ℝ := setOf (fun val => F.JointFeasible val)
def Source.refitSet {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (slack : ℝ) : Set ℝ :=
  setOf (fun val => F.RefitFeasible slack val)

theorem Source.full_greatest {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : IsGreatest F.fullSet F.T := by
  constructor
  · unfold Source.fullSet
    rw [Set.mem_setOf_eq]
    unfold Source.FullFeasible
    exact ⟨Bool, inferInstance, pick 0 (1 - 0), pick (pairQ F.a F.b) (isoQ F.a),
      pick (F.dec (F.r * F.k)) (F.dec 1),
      F.full_witness 0 (le_refl 0) zero_le_one F.T (by linarith)⟩
  · refine mem_upperBounds.mpr ?_
    intro val hv
    unfold Source.fullSet at hv
    rw [Set.mem_setOf_eq] at hv
    have hv2 : F.FullFeasible val := hv
    unfold Source.FullFeasible at hv2
    refine Exists.elim hv2 ?_
    intro I e1
    refine Exists.elim e1 ?_
    intro inst e2
    refine Exists.elim e2 ?_
    intro w e3
    refine Exists.elim e3 ?_
    intro ask e4
    refine Exists.elim e4 ?_
    intro d hfull
    have w0 := hfull.1
    have w1 := hfull.2.1
    have d0 := hfull.2.2.1
    have wS := hfull.2.2.2.2
    have h1 := F.full_upper w w0 w1 ask d d0 val wS
    have hD := F.prior_facts.2.2.2.2.2
    have h2 := mul_nonneg (F.highMass_nonneg w w0 ask) hD
    linarith

theorem Source.le_V {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (val m t : ℝ)
    (h : (F.r + F.s) * val ≤ 1 + F.v / 2 + F.u * m) (hm : m ≤ t) : val ≤ F.V t := by
  have hu := F.uv.1
  have hs : 0 < F.s := F.s_pos
  have hK : 0 < F.r + F.s := add_pos F.scalars.1 hs
  have h1 := mul_le_mul_of_nonneg_left hm hu
  have h2 : (F.r + F.s) * val ≤ (F.r + F.s) * F.V t := by
    rw [F.V_mul t]
    linarith
  refine not_lt.mp ?_
  intro hn
  have h3 := mul_pos hK (sub_pos.2 hn)
  linarith

theorem Source.joint_greatest {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) :
    IsGreatest F.jointSet (F.V (1 / 2)) := by
  constructor
  · unfold Source.jointSet
    rw [Set.mem_setOf_eq]
    unfold Source.JointFeasible
    exact ⟨Bool, inferInstance, pick (1 / 2) (1 / 2 - 1 / 2),
      pick (pairQ F.a F.b) (isoQ F.a), fun _ => F.dec 1, F.fill (1 / 2),
      F.half_witness (1 / 2) (by linarith) (le_refl _)⟩
  · refine mem_upperBounds.mpr ?_
    intro val hv
    unfold Source.jointSet at hv
    rw [Set.mem_setOf_eq] at hv
    have hv2 : F.JointFeasible val := hv
    unfold Source.JointFeasible at hv2
    refine Exists.elim hv2 ?_
    intro I e1
    refine Exists.elim e1 ?_
    intro inst e2
    refine Exists.elim e2 ?_
    intro x e3
    refine Exists.elim e3 ?_
    intro ask e4
    refine Exists.elim e4 ?_
    intro d e5
    refine Exists.elim e5 ?_
    intro free hhalf
    have x0 := hhalf.1
    have xb := hhalf.2.1
    have dd := hhalf.2.2.1
    have fs := hhalf.2.2.2.2.1
    have xS := hhalf.2.2.2.2.2.2
    have h1 := F.half_upper x x0 xb ask d dd free fs val xS
    have h2 := F.highMass_le x x0 ask
    exact F.le_V val (F.highMass x ask) (1 / 2) h1 (le_trans h2 xb)

/-- The refit optimum, for any t that is the largest eligible high-question mass. -/
theorem Source.refit_greatest {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (slack t : ℝ) (h0 : 0 ≤ t)
    (h1 : t ≤ 1 / 2) (ht : t * F.D ≤ slack)
    (cap : ∀ m : ℝ, m ≤ 1 / 2 → m * F.D ≤ slack → m ≤ t) :
    IsGreatest (F.refitSet slack) (F.V t) := by
  constructor
  · unfold Source.refitSet
    rw [Set.mem_setOf_eq]
    unfold Source.RefitFeasible
    refine ⟨Bool, inferInstance, pick t (1 - t), pick (pairQ F.a F.b) (isoQ F.a),
      pick (F.dec (F.r * F.k)) (F.dec 1), pick t (1 / 2 - t), fun _ => F.dec 1, F.fill t,
      F.full_witness t h0 (by linarith) (F.T - slack) (by linarith), ?_,
      F.half_witness t h0 h1⟩
    intro i
    cases i
    · have g : 1 / 2 - t ≤ 1 - t := by linarith
      exact g
    · exact le_refl t
  · refine mem_upperBounds.mpr ?_
    intro val hv
    unfold Source.refitSet at hv
    rw [Set.mem_setOf_eq] at hv
    have hv2 : F.RefitFeasible slack val := hv
    unfold Source.RefitFeasible at hv2
    refine Exists.elim hv2 ?_
    intro I e1
    refine Exists.elim e1 ?_
    intro inst e2
    refine Exists.elim e2 ?_
    intro w e3
    refine Exists.elim e3 ?_
    intro ask e4
    refine Exists.elim e4 ?_
    intro full e5
    refine Exists.elim e5 ?_
    intro x e6
    refine Exists.elim e6 ?_
    intro d e7
    refine Exists.elim e7 ?_
    intro free e8
    have hfull := e8.1
    have hxw := e8.2.1
    have hhalf := e8.2.2
    have w0 := hfull.1
    have w1 := hfull.2.1
    have d0 := hfull.2.2.1
    have wS := hfull.2.2.2.2
    have x0 := hhalf.1
    have xb := hhalf.2.1
    have dd := hhalf.2.2.1
    have fs := hhalf.2.2.2.2.1
    have xS := hhalf.2.2.2.2.2.2
    have hD := F.prior_facts.2.2.2.2.2
    have u1 := F.full_upper w w0 w1 ask full d0 (F.T - slack) wS
    have u2 := F.half_upper x x0 xb ask d dd free fs val xS
    have m1 := F.highMass_mono x w ask hxw
    have m2 := le_trans (F.highMass_le x x0 ask) xb
    have m3 := mul_le_mul_of_nonneg_right m1 hD
    have m4 : F.highMass x ask * F.D ≤ slack := by linarith
    exact F.le_V val (F.highMass x ask) t u2 (cap (F.highMass x ask) m2 m4)

/-- Refit worst-class error minus joint worst-class error. -/
noncomputable def Source.gap {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (slack : ℝ) : ℝ :=
  sSup F.jointSet - sSup (F.refitSet slack)

theorem Source.gap_at_tie {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (slack : ℝ) (hslack : 0 ≤ slack)
    (hz : F.z = 0) : F.gap slack = 0 := by
  have hD : F.D = 0 := by
    unfold Source.D
    rw [hz, mul_zero, zero_mul]
  have top : 1 / 2 * F.D ≤ slack := by
    rw [hD, mul_zero]
    exact hslack
  have g := F.refit_greatest slack (1 / 2) (by linarith) (le_refl _) top (fun m hm _ => hm)
  unfold Source.gap
  rw [F.joint_greatest.csSup_eq, g.csSup_eq, sub_self]

/-- Exact gap formula (g - z) / (2 K) times the positive part of 1 - 2 slack / D. -/
theorem Source.exact_gap {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (slack : ℝ) (hslack : 0 ≤ slack)
    (hz : 0 < F.z) :
    F.gap slack =
      F.u / 2 * Inv.inv (F.r + F.s) * max 0 (1 - 2 * (slack * Inv.inv F.D)) := by
  have q0 := F.scalars.2.2.1
  have hk := F.scalars.2.2.2.2.1
  have hD : 0 < F.D := by
    unfold Source.D
    exact mul_pos (mul_pos (by linarith) hz) hk
  have jD := inv_pos.mpr hD
  have back : slack * Inv.inv F.D * F.D = slack := by
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hD), mul_one]
  have g := F.refit_greatest slack (min (1 / 2) (slack * Inv.inv F.D))
    (le_min (by linarith) (mul_nonneg hslack jD.le)) (min_le_left _ _)
    (by
      have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (slack * Inv.inv F.D)) hD.le
      rw [back] at h
      exact h)
    (by
      intro m hm hmD
      have h := mul_le_mul_of_nonneg_right hmD jD.le
      rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hD), mul_one] at h
      exact le_min hm h)
  unfold Source.gap
  rw [F.joint_greatest.csSup_eq, g.csSup_eq]
  unfold Source.V
  by_cases h : 1 / 2 ≤ slack * Inv.inv F.D
  · have hm : max 0 (1 - 2 * (slack * Inv.inv F.D)) = 0 := max_eq_left (by linarith)
    rw [min_eq_left h, hm]
    linarith
  · have h2 : slack * Inv.inv F.D ≤ 1 / 2 := le_of_lt (not_le.mp h)
    have hm : max 0 (1 - 2 * (slack * Inv.inv F.D)) = 1 - 2 * (slack * Inv.inv F.D) :=
      max_eq_right (by linarith)
    rw [min_eq_right h2, hm]
    linarith

/-! Finite product experiments and a two-law bound for absolute loss. -/

/-- Joint probability of independent coordinates with coordinate laws p. -/
noncomputable def sampleWeight {I O : Type} [Fintype I] (p : I → O → ℝ) (x : I → O) : ℝ :=
  ∏ i, p i (x i)

/-- Expected absolute error of an estimator that sees one draw per coordinate. -/
noncomputable def risk {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    (p : I → O → ℝ) (est : (I → O) → ℝ) (target : ℝ) : ℝ :=
  ∑ x : I → O, sampleWeight p x * abs (est x - target)

theorem sum_prod {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (f : I → O → ℝ) : ∑ x : I → O, ∏ i, f i (x i) = ∏ i, ∑ o, f i o := by
  have h := Finset.prod_univ_sum (fun (_ : I) => (Finset.univ : Finset O)) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

theorem sampleWeight_sum {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (p : I → O → ℝ) (hp : ∀ i, ∑ o, p i o = 1) : ∑ x : I → O, sampleWeight p x = 1 := by
  unfold sampleWeight
  rw [sum_prod p]
  exact Finset.prod_eq_one (fun i _ => hp i)

theorem sampleWeight_nonneg {I O : Type} [Fintype I] (p : I → O → ℝ)
    (hp : ∀ i o, 0 ≤ p i o) (x : I → O) : 0 ≤ sampleWeight p x := by
  unfold sampleWeight
  exact Finset.prod_nonneg (fun i _ => hp i (x i))

theorem sampleWeight_mul {I O : Type} [Fintype I] (f g : I → O → ℝ) (x : I → O) :
    sampleWeight (fun i o => f i o * g i o) x = sampleWeight f x * sampleWeight g x := by
  unfold sampleWeight
  rw [Finset.prod_mul_distrib]

theorem tensor_step (p c x : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (ih : p * (1 - x * c) ≤ 1) : p * (1 + c) * (1 - (x + 1) * c) ≤ 1 := by
  have h := mul_nonneg hp (mul_nonneg (add_nonneg hx zero_le_one) (mul_nonneg hc hc))
  linarith

theorem pow_tensor (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (1 + c) ^ n * (1 - (n : ℝ) * c) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ (1 + c) ^ n := pow_nonneg (by linarith) n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have e : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    rw [pow_succ, e]
    exact tensor_step ((1 + c) ^ n) c (n : ℝ) hp hc hn ih

theorem tensor_finish (A x c : ℝ) (h1 : A * (1 - x * c) ≤ 1)
    (h2 : A * (x * c) ≤ A * (1 / 5)) : A ≤ 5 / 4 := by
  linarith

/-- Monotonicity of finite products of nonnegative reals. -/
theorem prod_upper {I : Type} [DecidableEq I] (f g : I → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ g i) (s : Finset I) : Finset.prod s f ≤ Finset.prod s g := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i t hi ih
    have ih2 : Finset.prod t f ≤ Finset.prod t g := ih
    have e1 : Finset.prod (insert i t) f = f i * Finset.prod t f := Finset.prod_insert hi
    have e2 : Finset.prod (insert i t) g = g i * Finset.prod t g := Finset.prod_insert hi
    have a0 : 0 ≤ Finset.prod t f := Finset.prod_nonneg (fun k _ => h0 k)
    have b1 := mul_le_mul_of_nonneg_right (h1 i) a0
    have b2 := mul_le_mul_of_nonneg_left ih2 (le_trans (h0 i) (h1 i))
    have total : Finset.prod (insert i t) f ≤ Finset.prod (insert i t) g := by
      rw [e1, e2]
      exact le_trans b1 b2
    exact total

theorem nat_cast_mono (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by
  exact Nat.cast_le.mpr h

theorem one_le_cast (n : ℕ) (h : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ) := by
  have t := nat_cast_mono 1 n h
  rw [Nat.cast_one] at t
  exact t

theorem nat_of_cast_eq (a b : ℕ) (h : (a : ℝ) = (b : ℝ)) : a = b := by
  exact Nat.cast_inj.mp h

/-- Tensorization of the second moment of the likelihood ratio. -/
theorem chi_tensor {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (p j : I → O → ℝ) (hj : ∀ i o, 0 ≤ j i o) (c : ℝ) (hc : 0 ≤ c)
    (chi : ∀ i, ∑ o, p i o * p i o * j i o ≤ 1 + c)
    (small : (Fintype.card I : ℝ) * c ≤ 1 / 5) :
    ∑ x : I → O, sampleWeight (fun i o => p i o * p i o * j i o) x ≤ 5 / 4 := by
  have h1 : ∑ x : I → O, sampleWeight (fun i o => p i o * p i o * j i o) x =
      ∏ i, ∑ o, p i o * p i o * j i o := by
    unfold sampleWeight
    exact sum_prod (fun i o => p i o * p i o * j i o)
  have h20 : ∀ i, 0 ≤ ∑ o, p i o * p i o * j i o := by
    intro i
    apply Finset.sum_nonneg
    intro o _
    exact mul_nonneg (mul_self_nonneg (p i o)) (hj i o)
  have h2 : ∏ i, ∑ o, p i o * p i o * j i o ≤ ∏ _i : I, (1 + c) :=
    prod_upper (fun i => ∑ o, p i o * p i o * j i o) (fun _ => 1 + c) h20 chi Finset.univ
  have h3 : ∏ _i : I, (1 + c) = (1 + c) ^ Fintype.card I := by
    rw [Finset.prod_const, Finset.card_univ]
  have h4 := pow_tensor c hc (Fintype.card I)
  have h5 : 0 ≤ (1 + c) ^ Fintype.card I := pow_nonneg (by linarith) _
  have h6 := mul_le_mul_of_nonneg_left small h5
  have h7 := tensor_finish ((1 + c) ^ Fintype.card I) (Fintype.card I : ℝ) c h4 h6
  exact le_trans (le_of_eq h1) (le_trans h2 (le_trans (le_of_eq h3) h7))

theorem overlap_point (P Q J a b t : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (hQJ : Q * J = 1) (hab : a ≤ b) :
    (2 * P - P * P * J - 1 / 4 * Q) * (b - a) ≤ P * abs (t - a) + Q * abs (t - b) := by
  have k1 := mul_nonneg hJ (mul_self_nonneg (2 * P - Q))
  have k2 := mul_nonneg hJ (mul_self_nonneg (P - Q))
  have e1 : J * ((2 * P - Q) * (2 * P - Q)) =
      4 * (P * P * J) - 4 * P * (Q * J) + Q * (Q * J) := by linarith
  have e2 : J * ((P - Q) * (P - Q)) = P * P * J - 2 * P * (Q * J) + Q * (Q * J) := by linarith
  rw [e1, hQJ] at k1
  rw [e2, hQJ] at k2
  have c1 : 2 * P - P * P * J - 1 / 4 * Q ≤ P := by linarith
  have c2 : 2 * P - P * P * J - 1 / 4 * Q ≤ Q := by linarith
  have s1 : t - a ≤ abs (t - a) := le_abs_self _
  have s2 : -abs (t - b) ≤ t - b := neg_abs_le _
  have n1 : 0 ≤ abs (t - a) := abs_nonneg _
  have n2 : 0 ≤ abs (t - b) := abs_nonneg _
  by_cases hm : 0 ≤ 2 * P - P * P * J - 1 / 4 * Q
  · have h1 := mul_le_mul_of_nonneg_right c1 n1
    have h2 := mul_le_mul_of_nonneg_right c2 n2
    have h3 : b - a ≤ abs (t - a) + abs (t - b) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hm
    linarith
  · have h5 : 2 * P - P * P * J - 1 / 4 * Q ≤ 0 := le_of_lt (not_le.mp hm)
    have h6 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 hab)
    have h7 := mul_nonneg hP n1
    have h8 := mul_nonneg hQ n2
    linarith

theorem overlap_sum {W : Type} [Fintype W] (P Q X U V : W → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (P1 : ∑ x, P x = 1) (Q1 : ∑ x, Q x = 1) (X1 : ∑ x, X x ≤ 5 / 4)
    (point : ∀ x, (2 * P x - X x - 1 / 4 * Q x) * d ≤ U x + V x) :
    1 / 2 * d ≤ ∑ x, U x + ∑ x, V x := by
  have total : ∑ x, (2 * P x - X x - 1 / 4 * Q x) * d ≤ ∑ x, (U x + V x) :=
    Finset.sum_le_sum (fun x _ => point x)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, P1, Q1, Finset.sum_add_distrib] at total
  have h := mul_nonneg (sub_nonneg.2 X1) hd
  linarith

/-- Two product laws that are close in likelihood-ratio second moment force absolute error
    comparable to the separation of their targets, for every estimator. -/
theorem two_point {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (p q : I → O → ℝ) (hp : ∀ i o, 0 ≤ p i o) (hq : ∀ i o, 0 < q i o)
    (p1 : ∀ i, ∑ o, p i o = 1) (q1 : ∀ i, ∑ o, q i o = 1) (c : ℝ) (hc : 0 ≤ c)
    (chi : ∀ i, ∑ o, p i o * p i o * Inv.inv (q i o) ≤ 1 + c)
    (small : (Fintype.card I : ℝ) * c ≤ 1 / 5) (a b : ℝ) (hab : a ≤ b)
    (est : (I → O) → ℝ) :
    1 / 2 * (b - a) ≤ risk p est a + risk q est b := by
  have S : ∑ x : I → O, sampleWeight (fun i o => p i o * p i o * Inv.inv (q i o)) x ≤ 5 / 4 :=
    chi_tensor p (fun i o => Inv.inv (q i o)) (fun i o => (inv_pos.mpr (hq i o)).le) c hc chi small
  have point : ∀ x : I → O,
      (2 * sampleWeight p x - sampleWeight (fun i o => p i o * p i o * Inv.inv (q i o)) x -
        1 / 4 * sampleWeight q x) * (b - a) ≤
      sampleWeight p x * abs (est x - a) + sampleWeight q x * abs (est x - b) := by
    intro x
    have h1 : sampleWeight (fun i o => p i o * p i o * Inv.inv (q i o)) x =
        sampleWeight (fun i o => p i o * p i o) x *
          sampleWeight (fun i o => Inv.inv (q i o)) x :=
      sampleWeight_mul (fun i o => p i o * p i o) (fun i o => Inv.inv (q i o)) x
    have h2 : sampleWeight (fun i o => p i o * p i o) x = sampleWeight p x * sampleWeight p x :=
      sampleWeight_mul p p x
    have h3 : sampleWeight (fun i o => q i o * Inv.inv (q i o)) x =
        sampleWeight q x * sampleWeight (fun i o => Inv.inv (q i o)) x :=
      sampleWeight_mul q (fun i o => Inv.inv (q i o)) x
    have h4 : sampleWeight (fun i o => q i o * Inv.inv (q i o)) x = 1 := by
      unfold sampleWeight
      exact Finset.prod_eq_one (fun i _ => mul_inv_cancel₀ (ne_of_gt (hq i (x i))))
    have w1 := sampleWeight_nonneg p hp x
    have w2 := sampleWeight_nonneg q (fun i o => (hq i o).le) x
    have w3 := sampleWeight_nonneg (fun i o => Inv.inv (q i o))
      (fun i o => (inv_pos.mpr (hq i o)).le) x
    have h := overlap_point (sampleWeight p x) (sampleWeight q x)
      (sampleWeight (fun i o => Inv.inv (q i o)) x) a b (est x) w1 w2 w3 (h3.symm.trans h4) hab
    rw [h1, h2]
    exact h
  unfold risk
  exact overlap_sum (sampleWeight p) (sampleWeight q)
    (sampleWeight (fun i o => p i o * p i o * Inv.inv (q i o)))
    (fun x => sampleWeight p x * abs (est x - a)) (fun x => sampleWeight q x * abs (est x - b))
    (b - a) (sub_nonneg.2 hab) (sampleWeight_sum p p1) (sampleWeight_sum q q1) S point

/-! Distance between two members of the interior family. -/

theorem chi_point (x y j B D : ℝ) (hy : y * j = 1) (hj : j ≤ B)
    (hd : (x - y) * (x - y) = D) : x * x * j ≤ 2 * x - y + B * D := by
  have hD : 0 ≤ D := le_of_le_of_eq (mul_self_nonneg (x - y)) hd
  have e : x * x * j = 2 * x * (y * j) - y * (y * j) + j * ((x - y) * (x - y)) := by linarith
  rw [hy, hd] at e
  have h := mul_le_mul_of_nonneg_right hj hD
  linarith

theorem same_point (x j : ℝ) (h : x * j = 1) : x * x * j ≤ 2 * x - x + (0 + 0) := by
  have e : x * x * j = x * (x * j) := by linarith
  rw [h] at e
  linarith

theorem inv_bound (y j B : ℝ) (hj : 0 ≤ j) (hy : y * j = 1) (h : 1 ≤ B * y) : j ≤ B := by
  have h1 := mul_le_mul_of_nonneg_left h hj
  have e : j * (B * y) = B * (y * j) := by linarith
  rw [hy] at e
  linarith

theorem diff_sq (x y0 y1 w : ℝ) :
    ((1 - x - y0 - w) - (1 - x - y1 - w)) * ((1 - x - y0 - w) - (1 - x - y1 - w)) =
      (y0 - y1) * (y0 - y1) := by
  linarith

/-- Moving probability between b and c changes the second moment only quadratically. -/
theorem chi_row {H : Type} [Fintype H] [DecidableEq H] (a b c : H) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (e x y0 y1 : ℝ) (he : 0 < e) (hx : 0 < x) (hb : 1 / 10 ≤ y1)
    (hc : 1 / 100 ≤ 1 - x - y1 - ((Fintype.card H : ℝ) - 3) * e) :
    ∑ h, row a b c e x y0 h * row a b c e x y0 h * Inv.inv (row a b c e x y1 h) ≤
      1 + 110 * ((y0 - y1) * (y0 - y1)) := by
  have yp : 0 < y1 := by linarith
  have cp : 0 < 1 - x - y1 - ((Fintype.card H : ℝ) - 3) * e := by linarith
  have point : ∀ h, row a b c e x y0 h * row a b c e x y0 h * Inv.inv (row a b c e x y1 h) ≤
      2 * row a b c e x y0 h - row a b c e x y1 h +
        ((if h = b then 10 * ((y0 - y1) * (y0 - y1)) else 0) +
          (if h = c then 100 * ((y0 - y1) * (y0 - y1)) else 0)) := by
    intro h
    by_cases ea : h = a
    · have n1 : h ≠ b := fun k => hab (ea.symm.trans k)
      have n2 : h ≠ c := fun k => hac (ea.symm.trans k)
      rw [if_neg n1, if_neg n2, ea, row_a a b c hab hac, row_a a b c hab hac]
      exact same_point x (Inv.inv x) (mul_inv_cancel₀ (ne_of_gt hx))
    · by_cases eb : h = b
      · have n2 : h ≠ c := fun k => hbc (eb.symm.trans k)
        rw [if_pos eb, if_neg n2, add_zero, eb, row_b a b c hab hbc, row_b a b c hab hbc]
        have i1 : y1 * Inv.inv y1 = 1 := mul_inv_cancel₀ (ne_of_gt yp)
        have i2 : Inv.inv y1 ≤ 10 :=
          inv_bound y1 (Inv.inv y1) 10 (inv_pos.mpr yp).le i1 (by linarith)
        exact chi_point y0 y1 (Inv.inv y1) 10 ((y0 - y1) * (y0 - y1)) i1 i2 rfl
      · by_cases ec : h = c
        · rw [if_neg eb, if_pos ec, zero_add, ec, row_c a b c hac hbc, row_c a b c hac hbc]
          have i1 : (1 - x - y1 - ((Fintype.card H : ℝ) - 3) * e) *
              Inv.inv (1 - x - y1 - ((Fintype.card H : ℝ) - 3) * e) = 1 :=
            mul_inv_cancel₀ (ne_of_gt cp)
          have i2 : Inv.inv (1 - x - y1 - ((Fintype.card H : ℝ) - 3) * e) ≤ 100 :=
            inv_bound _ _ 100 (inv_pos.mpr cp).le i1 (by linarith)
          exact chi_point (1 - x - y0 - ((Fintype.card H : ℝ) - 3) * e)
            (1 - x - y1 - ((Fintype.card H : ℝ) - 3) * e)
            (Inv.inv (1 - x - y1 - ((Fintype.card H : ℝ) - 3) * e)) 100
            ((y0 - y1) * (y0 - y1)) i1 i2
            (diff_sq x y0 y1 (((Fintype.card H : ℝ) - 3) * e))
        · rw [if_neg eb, if_neg ec, row_other a b c e x y0 h ea eb ec,
            row_other a b c e x y1 h ea eb ec]
          exact same_point e (Inv.inv e) (mul_inv_cancel₀ (ne_of_gt he))
  have total : ∑ h, (2 * row a b c e x y0 h - row a b c e x y1 h +
        ((if h = b then 10 * ((y0 - y1) * (y0 - y1)) else 0) +
          (if h = c then 100 * ((y0 - y1) * (y0 - y1)) else 0))) =
      1 + 110 * ((y0 - y1) * (y0 - y1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, row_sum, row_sum,
      Finset.sum_add_distrib, indicator_sum, indicator_sum]
    linarith
  exact le_of_le_of_eq (Finset.sum_le_sum (fun h _ => point h)) total

/-- The same family member with its tie-breaking parameter replaced by x. -/
noncomputable def Source.move {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 2 / 5 * F.v) : Source Y H :=
  Source.mk F.side F.a F.b F.c F.e x F.ab F.ac F.bc F.e_pos F.extra F.s_pos F.s_le F.ratio h0 h1

theorem Source.move_law_A {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 2 / 5 * F.v) (y : Y)
    (hy : F.side y = true) (h : H) :
    (F.move x h0 h1).law y h = row F.a F.b F.c F.e (7 / 10) (7 / 25 - x) h := by
  have e : rowLaw F.side (F.move x h0 h1).P (F.move x h0 h1).Q y h = (F.move x h0 h1).P h := by
    unfold rowLaw
    exact if_pos hy
  exact e

theorem Source.move_law_B {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 2 / 5 * F.v) (y : Y)
    (hy : F.side y ≠ true) (h : H) : (F.move x h0 h1).law y h = F.Q h := by
  have e : rowLaw F.side (F.move x h0 h1).P (F.move x h0 h1).Q y h = (F.move x h0 h1).Q h := by
    unfold rowLaw
    exact if_neg hy
  exact e

theorem Source.law_sum {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (y : Y) : ∑ h, F.law y h = 1 := by
  unfold Source.law rowLaw
  by_cases hy : F.side y = true
  · have e : ∑ h, (if F.side y then F.P h else F.Q h) = ∑ h, F.P h := by
      apply Finset.sum_congr rfl
      intro h _
      exact if_pos hy
    exact e.trans F.P_sum
  · have e : ∑ h, (if F.side y then F.P h else F.Q h) = ∑ h, F.Q h := by
      apply Finset.sum_congr rfl
      intro h _
      exact if_neg hy
    exact e.trans F.Q_sum

/-- Response probabilities are bounded below uniformly in the tie-breaking parameter. -/
theorem Source.law_lower {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (eta : ℝ) (h1 : eta ≤ 1 / 100) (h2 : eta ≤ F.e) (y : Y) (h : H) :
    eta ≤ F.law y h := by
  have q0 := F.scalars.2.2.1
  have q1 := F.scalars.2.2.2.1
  have hz : F.z < 2 / 5 * (7 / 10 - F.q) := F.z_lt
  have hz0 := F.z_nonneg
  have hE : F.E ≤ 1 / 100 := F.extra
  have hP : eta ≤ F.P h := by
    by_cases ha : h = F.a
    · rw [ha, F.P_a]
      linarith
    · by_cases hb : h = F.b
      · rw [hb, F.P_b]
        linarith
      · by_cases hc : h = F.c
        · rw [hc, F.P_c]
          linarith
        · rw [F.P_other h ha hb hc]
          exact h2
  have hQ : eta ≤ F.Q h := by
    by_cases ha : h = F.a
    · rw [ha, F.Q_a]
      linarith
    · by_cases hb : h = F.b
      · rw [hb, F.Q_b]
        linarith
      · by_cases hc : h = F.c
        · rw [hc, F.Q_c]
          linarith
        · rw [F.Q_other h ha hb hc]
          exact h2
  unfold Source.law rowLaw
  by_cases hy : F.side y = true
  · rw [if_pos hy]
    exact hP
  · rw [if_neg hy]
    exact hQ

theorem Source.chi_law {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (x0 x1 : ℝ) (a0 : 0 ≤ x0) (b0 : x0 < 2 / 5 * F.v)
    (a1 : 0 ≤ x1) (b1 : x1 < 2 / 5 * F.v) (y : Y) :
    ∑ h, (F.move x0 a0 b0).law y h * (F.move x0 a0 b0).law y h *
      Inv.inv ((F.move x1 a1 b1).law y h) ≤ 1 + 110 * ((x0 - x1) * (x0 - x1)) := by
  have q0 := F.scalars.2.2.1
  have vq : F.v = 7 / 10 - F.q := rfl
  have hE := F.extra
  by_cases hy : F.side y = true
  · have e : ∑ h, (F.move x0 a0 b0).law y h * (F.move x0 a0 b0).law y h *
        Inv.inv ((F.move x1 a1 b1).law y h) =
        ∑ h, row F.a F.b F.c F.e (7 / 10) (7 / 25 - x0) h *
          row F.a F.b F.c F.e (7 / 10) (7 / 25 - x0) h *
          Inv.inv (row F.a F.b F.c F.e (7 / 10) (7 / 25 - x1) h) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [F.move_law_A x0 a0 b0 y hy h, F.move_law_A x1 a1 b1 y hy h]
    have bound := chi_row F.a F.b F.c F.ab F.ac F.bc F.e (7 / 10) (7 / 25 - x0) (7 / 25 - x1)
      F.e_pos (by linarith) (by linarith) (by linarith)
    refine le_trans (le_of_eq e) (le_trans bound (le_of_eq ?_))
    linarith
  · have e : ∑ h, (F.move x0 a0 b0).law y h * (F.move x0 a0 b0).law y h *
        Inv.inv ((F.move x1 a1 b1).law y h) = ∑ h, F.Q h := by
      apply Finset.sum_congr rfl
      intro h _
      have hpos : 0 < F.Q h := by
        have w := F.law_pos y h
        unfold Source.law rowLaw at w
        rw [if_neg hy] at w
        exact w
      rw [F.move_law_B x0 a0 b0 y hy h, F.move_law_B x1 a1 b1 y hy h, mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hpos), mul_one]
    rw [e, F.Q_sum]
    linarith [mul_self_nonneg (x0 - x1)]

theorem Source.card_labels {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) : (Fintype.card Y : ℝ) = F.r + F.s := by
  have h := F.const_sum 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-! Separation of the gap at two nearby parameters. -/

/-- The factor min (1, 1 / (slack * root)), read as one when slack is zero. -/
noncomputable def rate (slack root : ℝ) : ℝ := Inv.inv (max 1 (slack * root))

theorem rate_pos (slack root : ℝ) : 0 < rate slack root := by
  unfold rate
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem rate_zero (root : ℝ) : rate 0 root = 1 := by
  unfold rate
  rw [zero_mul, max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), inv_one]

theorem rate_eq_min (slack root : ℝ) (h : 0 < slack * root) :
    rate slack root = min 1 (Inv.inv (slack * root)) := by
  have j := inv_pos.mpr h
  have e : slack * root * Inv.inv (slack * root) = 1 := mul_inv_cancel₀ (ne_of_gt h)
  unfold rate
  by_cases g : slack * root ≤ 1
  · have k := mul_le_mul_of_nonneg_right g j.le
    have l : 1 ≤ Inv.inv (slack * root) := by
      rw [e, one_mul] at k
      exact k
    rw [max_eq_left g, min_eq_left l, inv_one]
  · have g2 : 1 ≤ slack * root := le_of_lt (not_le.mp g)
    have k := mul_le_mul_of_nonneg_right g2 j.le
    have l : Inv.inv (slack * root) ≤ 1 := by
      rw [e, one_mul] at k
      exact k
    rw [max_eq_right g2, min_eq_right l]

/-- Real solution of D z = 2 slack, with its linear bound in slack. -/
theorem z_root (q r s dl : ℝ) (hq : 3 / 10 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hdl : 0 ≤ dl) :
    Exists fun (z : ℝ) =>
      0 ≤ z ∧ q * z = 2 * dl * (7 / 5 * r - s * z) ∧ z ≤ 10 * (r * dl) := by
  have sd := mul_nonneg hs hdl
  have rd := mul_nonneg hr hdl
  have N : 0 < q + 2 * (s * dl) := by linarith
  have j := inv_pos.mpr N
  have e : (q + 2 * (s * dl)) * Inv.inv (q + 2 * (s * dl)) = 1 := mul_inv_cancel₀ (ne_of_gt N)
  have zex : Exists fun (z : ℝ) =>
      0 ≤ z ∧ (q + 2 * (s * dl)) * z = 14 / 5 * (r * dl) := by
    refine ⟨14 / 5 * (r * dl) * Inv.inv (q + 2 * (s * dl)),
      mul_nonneg (mul_nonneg (by linarith) rd) j.le, ?_⟩
    have e1 : (q + 2 * (s * dl)) * (14 / 5 * (r * dl) * Inv.inv (q + 2 * (s * dl))) =
        14 / 5 * (r * dl) * ((q + 2 * (s * dl)) * Inv.inv (q + 2 * (s * dl))) :=
      mul_left_comm _ _ _
    rw [e1, e, mul_one]
  refine Exists.elim zex ?_
  intro z hz
  have z0 := hz.1
  have hb := hz.2
  have sdz := mul_nonneg sd z0
  have qz := mul_le_mul_of_nonneg_right hq z0
  refine ⟨z, z0, ?_, ?_⟩
  · linarith
  · linarith

theorem d_value (q r s dl z k : ℝ) (hk : k * (7 / 5 * r - s * z) = 1)
    (base : q * z = 2 * dl * (7 / 5 * r - s * z)) : 1 / 2 * (q * z * k) ≤ dl := by
  have e : 1 / 2 * (q * z * k) = dl := by
    rw [base]
    have e1 : 1 / 2 * (2 * dl * (7 / 5 * r - s * z) * k) =
        dl * (k * (7 / 5 * r - s * z)) := by linarith
    rw [e1, hk, mul_one]
  exact le_of_eq e

theorem ratio_bound (q r s dl z0 z1 k x : ℝ) (hq : 0 < q) (hs : 0 ≤ s) (hdl : 0 ≤ dl)
    (hz : z0 ≤ z1) (hk : k * (7 / 5 * r - s * z1) = 1) (hx : x * (q * z1 * k) = dl)
    (base : q * z0 = 2 * dl * (7 / 5 * r - s * z0)) : 2 * (x * z1) ≤ z0 := by
  have e1 : 2 * (x * (q * z1 * k)) * (7 / 5 * r - s * z1) =
      2 * (x * (q * z1)) * (k * (7 / 5 * r - s * z1)) := by linarith
  rw [hx, hk] at e1
  have e2 := mul_nonneg (mul_nonneg hdl hs) (sub_nonneg.2 hz)
  refine not_lt.mp ?_
  intro hn
  have e3 := mul_pos hq (sub_pos.2 hn)
  linarith

theorem rate_step (y z0 h a r dl root W jM jW : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (hroot : 0 < root) (hh : h * root = a) (z0n : 0 ≤ z0) (hz0 : z0 ≤ 10 * (r * dl))
    (hW1 : 1 ≤ W) (hW2 : dl * root ≤ W) (jM0 : 0 ≤ jM) (jW0 : 0 ≤ jW)
    (hM : (10 * r + a) * jM = 1) (hW : W * jW = 1) (hy : h ≤ y * (z0 + h)) :
    a * jM * jW ≤ y := by
  have b1 : a ≤ y * ((z0 + h) * root) := by
    have t := mul_le_mul_of_nonneg_right hy hroot.le
    linarith
  have b2 : (z0 + h) * root ≤ (10 * r + a) * W := by
    have t1 := mul_le_mul_of_nonneg_right hz0 hroot.le
    have t2 := mul_le_mul_of_nonneg_left hW2 hr
    have t3 := mul_le_mul_of_nonneg_left hW1 ha.le
    linarith
  have p : 0 < (z0 + h) * root := by
    have t := mul_nonneg z0n hroot.le
    linarith
  have y0 : 0 ≤ y := by
    refine not_lt.mp ?_
    intro hn
    have t := mul_pos (sub_pos.2 hn) p
    linarith
  have b3 := mul_le_mul_of_nonneg_left b2 y0
  have b4 : a ≤ y * ((10 * r + a) * W) := le_trans b1 b3
  have b5 := mul_le_mul_of_nonneg_right b4 (mul_nonneg jM0 jW0)
  have e : y * ((10 * r + a) * W) * (jM * jW) =
      y * (((10 * r + a) * jM) * (W * jW)) := by linarith
  rw [e, hM, hW] at b5
  linarith

theorem gap_combine (v u j t m : ℝ) (far : 1 / 5 * v ≤ u) (hu : 0 ≤ u) (hj : 0 ≤ j)
    (ht : 0 ≤ t) (hm : t ≤ m) : 1 / 10 * v * j * t ≤ u / 2 * j * m := by
  have h1 := mul_le_mul_of_nonneg_left hm (mul_nonneg hu hj)
  have h2 := mul_le_mul_of_nonneg_right far (mul_nonneg hj ht)
  linarith

theorem Source.gap_zero {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (slack : ℝ) (top : 1 / 2 * F.D ≤ slack) : F.gap slack = 0 := by
  have g := F.refit_greatest slack (1 / 2) (by linarith) (le_refl _) top (fun m hm _ => hm)
  unfold Source.gap
  rw [F.joint_greatest.csSup_eq, g.csSup_eq, sub_self]

/-- The gap at distance h beyond the tie threshold z0, read off the exact formula. -/
theorem Source.gap_lower {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (G : Source Y H) (slack z0 h a root : ℝ) (hsl : 0 ≤ slack) (z0n : 0 ≤ z0) (hh : 0 < h)
    (ha : 0 < a) (hz : G.z = z0 + h)
    (base : G.q * z0 = 2 * slack * (7 / 5 * G.r - G.s * z0))
    (z0le : z0 ≤ 10 * (G.r * slack)) (rpos : 0 < root) (hroot : h * root = a)
    (far : 1 / 5 * G.v ≤ G.u) :
    1 / 10 * G.v * Inv.inv (G.r + G.s) * (a * Inv.inv (10 * G.r + a) * rate slack root) ≤
      G.gap slack := by
  have hr := G.scalars.1
  have q0 := G.scalars.2.2.1
  have hk := G.scalars.2.2.2.2.1
  have hk1 := G.scalars.2.2.2.2.2.1
  have hs : 0 < G.s := G.s_pos
  have hu := G.uv.1
  have zp : 0 < G.z := by linarith
  have hD : 0 < G.D := by
    unfold Source.D
    exact mul_pos (mul_pos (by linarith) zp) hk
  have hx : slack * Inv.inv G.D * (G.q * G.z * G.k) = slack := by
    have e : slack * Inv.inv G.D * G.D = slack := by
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hD), mul_one]
    exact e
  have hb := ratio_bound G.q G.r G.s slack z0 G.z G.k (slack * Inv.inv G.D)
    (by linarith) hs.le hsl (by linarith) hk1 hx base
  have y1 : h ≤ (1 - 2 * (slack * Inv.inv G.D)) * (z0 + h) := by
    rw [hz] at hb
    linarith
  have M0 : 0 < 10 * G.r + a := by linarith
  have W1 : 1 ≤ max 1 (slack * root) := le_max_left _ _
  have W2 : slack * root ≤ max 1 (slack * root) := le_max_right _ _
  have W0 : 0 < max 1 (slack * root) := lt_of_lt_of_le zero_lt_one W1
  have y2 : a * Inv.inv (10 * G.r + a) * rate slack root ≤
      1 - 2 * (slack * Inv.inv G.D) := by
    unfold rate
    exact rate_step (1 - 2 * (slack * Inv.inv G.D)) z0 h a G.r slack root
      (max 1 (slack * root)) (Inv.inv (10 * G.r + a)) (Inv.inv (max 1 (slack * root)))
      ha hr.le rpos hroot z0n z0le W1 W2 (inv_pos.mpr M0).le (inv_pos.mpr W0).le
      (mul_inv_cancel₀ (ne_of_gt M0)) (mul_inv_cancel₀ (ne_of_gt W0)) y1
  have t0 : 0 ≤ a * Inv.inv (10 * G.r + a) * rate slack root :=
    mul_nonneg (mul_nonneg ha.le (inv_pos.mpr M0).le) (rate_pos slack root).le
  have y3 : a * Inv.inv (10 * G.r + a) * rate slack root ≤
      max 0 (1 - 2 * (slack * Inv.inv G.D)) := le_trans y2 (le_max_right _ _)
  rw [G.exact_gap slack hsl zp]
  exact gap_combine G.v G.u (Inv.inv (G.r + G.s))
    (a * Inv.inv (10 * G.r + a) * rate slack root)
    (max 0 (1 - 2 * (slack * Inv.inv G.D))) far hu (inv_pos.mpr (add_pos hr hs)).le t0 y3

/-! Minimax lower bound. -/

/-- Expected absolute error for the population gap when an estimator observes n independent
    responses from every class, independently across classes. -/
noncomputable def Source.sampleRisk {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H]
    [DecidableEq H] (F : Source Y H) (n : ℕ) (slack : ℝ)
    (est : (Prod Y (Fin n) → H) → ℝ) : ℝ :=
  risk (fun (i : Prod Y (Fin n)) => F.law i.1) est (F.gap slack)

theorem small_total (K N root z h a : ℝ) (hK : 0 ≤ K) (hN : N ≤ root * root)
    (hh : h * root = a) (ha : K * (a * a) ≤ 1 / 550) :
    K * N * (110 * ((z - (z + h)) * (z - (z + h)))) ≤ 1 / 5 := by
  have t := mul_le_mul_of_nonneg_left hN (mul_nonneg hK (mul_self_nonneg h))
  have e : K * (h * h) * (root * root) = K * ((h * root) * (h * root)) := by linarith
  rw [e, hh] at t
  linarith

theorem amp_facts (v K L : ℝ) (hv : 0 < v) (hv2 : v ≤ 2 / 5) (hK : 0 < K) (hL : 0 < L)
    (e : (1 + K) * L = 1) :
    0 < 1 / 10 * v * L ∧ 1 / 10 * v * L ≤ 1 / 10 * v ∧
      K * ((1 / 10 * v * L) * (1 / 10 * v * L)) ≤ 1 / 550 := by
  have kl := mul_pos hK hL
  have l1 : L ≤ 1 := by linarith
  have p := mul_le_mul_of_nonneg_left l1 kl.le
  have p2 : K * L * L ≤ 1 := by linarith
  have vv := mul_le_mul_of_nonneg_left hv2 hv.le
  have w := mul_le_mul_of_nonneg_right p2 (mul_self_nonneg v)
  have c0 : (0 : ℝ) < 1 / 10 := by linarith
  refine ⟨mul_pos (mul_pos c0 hv) hL, ?_, ?_⟩
  · have t := mul_le_mul_of_nonneg_left l1 (mul_nonneg c0.le hv.le)
    linarith
  · linarith

theorem final_combine (v K A R g0 g1 r0 r1 m : ℝ) (h0 : g0 = 0)
    (h1 : 1 / 10 * v * K * (A * R) ≤ g1) (tp : 1 / 2 * (g1 - g0) ≤ r0 + r1)
    (m0 : r0 ≤ m) (m1 : r1 ≤ m) : 1 / 40 * v * K * A * R ≤ m := by
  linarith

/-- Two family members, chosen before the estimator, that no estimator can separate. -/
theorem Source.two_point_core {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H]
    [DecidableEq H] (F : Source Y H) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1 / 10 * F.v)
    (ha2 : (F.r + F.s) * (a * a) ≤ 1 / 550) (n : ℕ) (root slack : ℝ) (hn : 1 ≤ n)
    (h0 : 0 ≤ root) (hroot : (n : ℝ) ≤ root * root) (hsl : 0 ≤ slack)
    (hsmall : slack * (100 * F.r) ≤ F.v) (eta : ℝ) (e1 : eta ≤ 1 / 100) (e2 : eta ≤ F.e) :
    Exists fun (F0 : Source Y H) => Exists fun (F1 : Source Y H) =>
      (∀ (y : Y) (h : H), eta ≤ F0.law y h) ∧ (∀ (y : Y) (h : H), eta ≤ F1.law y h) ∧
      ∀ est : (Prod Y (Fin n) → H) → ℝ,
        1 / 40 * F.v * Inv.inv (F.r + F.s) * (a * Inv.inv (10 * F.r + a)) * rate slack root ≤
          max (F0.sampleRisk n slack est) (F1.sampleRisk n slack est) := by
  have hr := F.scalars.1
  have q0 := F.scalars.2.2.1
  have hs : 0 < F.s := F.s_pos
  have hK : 0 < F.r + F.s := add_pos hr hs
  have n1 : (1 : ℝ) ≤ (n : ℝ) := one_le_cast n hn
  have root1 : 1 ≤ root := by
    refine not_lt.mp ?_
    intro hlt
    have t := mul_le_mul_of_nonneg_left hlt.le h0
    linarith
  have rpos : 0 < root := lt_of_lt_of_le zero_lt_one root1
  have hex : Exists fun (h : ℝ) => 0 < h ∧ h * root = a := by
    refine ⟨a * Inv.inv root, mul_pos ha (inv_pos.mpr rpos), ?_⟩
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt rpos), mul_one]
  have zex := z_root F.q F.r F.s slack q0 hr.le hs.le hsl
  refine Exists.elim hex ?_
  intro h hh
  refine Exists.elim zex ?_
  intro z0 hz0
  have hpos := hh.1
  have hmul := hh.2
  have z0n := hz0.1
  have base := hz0.2.1
  have z0le := hz0.2.2
  have hle : h ≤ a := by
    have t := mul_le_mul_of_nonneg_left root1 hpos.le
    linarith
  have vpos : 0 < F.v := by linarith
  have z0small : z0 ≤ 1 / 10 * F.v := by linarith
  have b0 : z0 < 2 / 5 * F.v := by linarith
  have a1 : 0 ≤ z0 + h := by linarith
  have b1 : z0 + h < 2 / 5 * F.v := by linarith
  have vq : F.v = 7 / 10 - F.q := rfl
  have far : 1 / 5 * F.v ≤ 2 / 5 * (7 / 10 - F.q) - (z0 + h) := by linarith
  have k0 : (F.move z0 z0n b0).k * (7 / 5 * F.r - F.s * z0) = 1 :=
    (F.move z0 z0n b0).scalars.2.2.2.2.2.1
  have g0 : (F.move z0 z0n b0).gap slack = 0 :=
    (F.move z0 z0n b0).gap_zero slack
      (d_value F.q F.r F.s slack z0 (F.move z0 z0n b0).k k0 base)
  have g1 : 1 / 10 * F.v * Inv.inv (F.r + F.s) *
      (a * Inv.inv (10 * F.r + a) * rate slack root) ≤ (F.move (z0 + h) a1 b1).gap slack :=
    (F.move (z0 + h) a1 b1).gap_lower slack z0 h a root hsl z0n hpos ha rfl base z0le rpos
      hmul far
  have M0 : 0 < 10 * F.r + a := by linarith
  have t0 : 0 ≤ 1 / 10 * F.v * Inv.inv (F.r + F.s) *
      (a * Inv.inv (10 * F.r + a) * rate slack root) :=
    mul_nonneg (mul_nonneg (by linarith) (inv_pos.mpr hK).le)
      (mul_nonneg (mul_nonneg ha.le (inv_pos.mpr M0).le) (rate_pos slack root).le)
  have hab : (F.move z0 z0n b0).gap slack ≤ (F.move (z0 + h) a1 b1).gap slack := by
    rw [g0]
    exact le_trans t0 g1
  have cardN : (Fintype.card (Prod Y (Fin n)) : ℝ) = (F.r + F.s) * (n : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, F.card_labels]
  have small : (Fintype.card (Prod Y (Fin n)) : ℝ) *
      (110 * ((z0 - (z0 + h)) * (z0 - (z0 + h)))) ≤ 1 / 5 := by
    rw [cardN]
    exact small_total (F.r + F.s) (n : ℝ) root z0 h a hK.le hroot hmul ha2
  have c0 : (0 : ℝ) ≤ 110 := by linarith
  have hc : 0 ≤ 110 * ((z0 - (z0 + h)) * (z0 - (z0 + h))) :=
    mul_nonneg c0 (mul_self_nonneg _)
  refine ⟨F.move z0 z0n b0, F.move (z0 + h) a1 b1,
    (F.move z0 z0n b0).law_lower eta e1 e2, (F.move (z0 + h) a1 b1).law_lower eta e1 e2, ?_⟩
  intro est
  have tp : 1 / 2 * ((F.move (z0 + h) a1 b1).gap slack - (F.move z0 z0n b0).gap slack) ≤
      (F.move z0 z0n b0).sampleRisk n slack est +
        (F.move (z0 + h) a1 b1).sampleRisk n slack est :=
    two_point (fun (i : Prod Y (Fin n)) => (F.move z0 z0n b0).law i.1)
      (fun (i : Prod Y (Fin n)) => (F.move (z0 + h) a1 b1).law i.1)
      (fun i o => ((F.move z0 z0n b0).law_pos i.1 o).le)
      (fun i o => (F.move (z0 + h) a1 b1).law_pos i.1 o)
      (fun i => (F.move z0 z0n b0).law_sum i.1)
      (fun i => (F.move (z0 + h) a1 b1).law_sum i.1)
      (110 * ((z0 - (z0 + h)) * (z0 - (z0 + h)))) hc
      (fun i => F.chi_law z0 (z0 + h) z0n b0 a1 b1 i.1) small
      ((F.move z0 z0n b0).gap slack) ((F.move (z0 + h) a1 b1).gap slack) hab est
  exact final_combine F.v (Inv.inv (F.r + F.s)) (a * Inv.inv (10 * F.r + a)) (rate slack root)
    _ _ _ _ _ g0 g1 tp (le_max_left _ _) (le_max_right _ _)

/-- Lower rate around a given family member. The positive numbers amp, slack0 and eta do not
    depend on n, on the slack or on the estimator. Taking root to be the square root of n
    gives the factor min (1, 1 / (slack * sqrt n)). -/
theorem Source.two_point_lower {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H]
    [DecidableEq H] (F : Source Y H) :
    Exists fun (amp : ℝ) => Exists fun (slack0 : ℝ) => Exists fun (eta : ℝ) =>
      0 < amp ∧ 0 < slack0 ∧ 0 < eta ∧
      ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → (n : ℝ) ≤ root * root →
        0 ≤ slack → slack ≤ slack0 →
        Exists fun (F0 : Source Y H) => Exists fun (F1 : Source Y H) =>
          (∀ (y : Y) (h : H), eta ≤ F0.law y h) ∧ (∀ (y : Y) (h : H), eta ≤ F1.law y h) ∧
          ∀ est : (Prod Y (Fin n) → H) → ℝ,
            amp * rate slack root ≤
              max (F0.sampleRisk n slack est) (F1.sampleRisk n slack est) := by
  have hr := F.scalars.1
  have q0 := F.scalars.2.2.1
  have q1 := F.scalars.2.2.2.1
  have hs : 0 < F.s := F.s_pos
  have hK : 0 < F.r + F.s := add_pos hr hs
  have vq : F.v = 7 / 10 - F.q := rfl
  have vpos : 0 < F.v := by linarith
  have v2 : F.v ≤ 2 / 5 := by linarith
  have L0 : 0 < 1 + (F.r + F.s) := by linarith
  have facts := amp_facts F.v (F.r + F.s) (Inv.inv (1 + (F.r + F.s))) vpos v2 hK
    (inv_pos.mpr L0) (mul_inv_cancel₀ (ne_of_gt L0))
  have aex : Exists fun (a : ℝ) =>
      0 < a ∧ a ≤ 1 / 10 * F.v ∧ (F.r + F.s) * (a * a) ≤ 1 / 550 :=
    ⟨1 / 10 * F.v * Inv.inv (1 + (F.r + F.s)), facts⟩
  refine Exists.elim aex ?_
  intro a ha
  have a0 := ha.1
  have M0 : 0 < 10 * F.r + a := by linarith
  have c1 : (0 : ℝ) < 1 / 40 := by linarith
  have c2 : (0 : ℝ) < 1 / 100 := by linarith
  refine ⟨1 / 40 * F.v * Inv.inv (F.r + F.s) * (a * Inv.inv (10 * F.r + a)),
    1 / 100 * F.v * Inv.inv F.r, min (1 / 100) F.e, ?_, ?_, ?_, ?_⟩
  · exact mul_pos (mul_pos (mul_pos c1 vpos) (inv_pos.mpr hK)) (mul_pos a0 (inv_pos.mpr M0))
  · exact mul_pos (mul_pos c2 vpos) (inv_pos.mpr hr)
  · exact lt_min c2 F.e_pos
  · intro n root slack hn h0 hroot hsl hsmall
    have w : 0 ≤ 100 * F.r := by linarith
    have t := mul_le_mul_of_nonneg_right hsmall w
    have e : 1 / 100 * F.v * Inv.inv F.r * (100 * F.r) = F.v * (F.r * Inv.inv F.r) := by
      linarith
    rw [e, mul_inv_cancel₀ (ne_of_gt hr), mul_one] at t
    exact F.two_point_core a a0 ha.2.1 ha.2.2 n root slack hn h0 hroot hsl t
      (min (1 / 100) F.e) (min_le_left _ _) (min_le_right _ _)

/-! Balanced family members for arbitrary finite label sets. -/

def mark {Y : Type} [DecidableEq Y] (side : Y → Bool) (y x : Y) : Bool :=
  if x = y then false else side x

theorem countB_mark {Y : Type} [Fintype Y] [DecidableEq Y] (side : Y → Bool) (y : Y)
    (hy : side y = true) : countB (mark side y) = countB side + 1 := by
  have point : ∀ x, (if mark side y x then (0 : ℝ) else 1) =
      (if side x then (0 : ℝ) else 1) + (if x = y then (1 : ℝ) else 0) := by
    intro x
    by_cases e : x = y
    · have m : mark side y x = false := by
        unfold mark
        exact if_pos e
      have k : side x = true := by
        rw [e]
        exact hy
      rw [m, k, if_pos e]
      simp
    · have m : mark side y x = side x := by
        unfold mark
        exact if_neg e
      rw [m, if_neg e, add_zero]
  unfold countB
  rw [Finset.sum_congr rfl (fun x _ => point x), Finset.sum_add_distrib, indicator_sum]

theorem exists_side {Y : Type} [Fintype Y] [DecidableEq Y] (m : ℕ) :
    m ≤ Fintype.card Y → Exists fun (side : Y → Bool) => countB side = (m : ℝ) := by
  induction m with
  | zero =>
    intro _
    have z : countB (fun (_ : Y) => true) = ((0 : ℕ) : ℝ) := by
      unfold countB
      simp
    exact ⟨fun _ => true, z⟩
  | succ m ih =>
    intro hm
    refine Exists.elim (ih (by omega)) ?_
    intro side hside
    by_cases h : Exists fun (y : Y) => side y = true
    · refine Exists.elim h ?_
      intro y hy
      have total := countB_mark side y hy
      have up : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      have goal : countB (mark side y) = ((m + 1 : ℕ) : ℝ) := by
        rw [total, hside, up]
      exact ⟨mark side y, goal⟩
    · have all : ∀ y, side y ≠ true := fun y hy => h ⟨y, hy⟩
      have t : countB side = ∑ _y : Y, (1 : ℝ) := by
        unfold countB
        apply Finset.sum_congr rfl
        intro y _
        exact if_neg (all y)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hside] at t
      have t2 : m = Fintype.card Y := nat_of_cast_eq m (Fintype.card Y) t
      exact False.elim (by omega)

theorem count_total {Y : Type} [Fintype Y] (side : Y → Bool) :
    countA side + countB side = (Fintype.card Y : ℝ) := by
  have h := side_sum side 1 1
  have e1 : ∑ y, (if side y then (1 : ℝ) else 1) = ∑ _y : Y, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [ite_self]
  rw [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

theorem width_pos (r s : ℝ) (hr : 0 < r) (h : 3 * r < 7 * s) :
    0 < 2 / 5 * (7 / 10 - (1 - 7 / 10 * (s / r))) := by
  have j := inv_pos.mpr hr
  have e : r * Inv.inv r = 1 := mul_inv_cancel₀ (ne_of_gt hr)
  have t := mul_pos j (sub_pos.2 h)
  rw [div_eq_mul_inv s r]
  linarith

/-- Every label set with at least two elements and every response set with three distinct
    symbols carries a member of the family whose group sizes differ by at most one. -/
theorem exists_source {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
    (labels : 2 ≤ Fintype.card Y) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (F : Source Y H) =>
      countB F.side ≤ countA F.side ∧ countA F.side ≤ countB F.side + 1 := by
  have mex : Exists fun (m : ℕ) =>
      1 ≤ m ∧ 2 * m ≤ Fintype.card Y ∧ Fintype.card Y ≤ 2 * m + 1 :=
    ⟨Fintype.card Y / 2, by omega, by omega, by omega⟩
  refine Exists.elim mex ?_
  intro m hm
  have k1 := hm.1
  have k2 := hm.2.1
  have k3 := hm.2.2
  have m1 : (1 : ℝ) ≤ (m : ℝ) := one_le_cast m k1
  have t2 := nat_cast_mono (m + m) (Fintype.card Y) (by omega)
  have t3 := nat_cast_mono (Fintype.card Y) (m + m + 1) (by omega)
  rw [Nat.cast_add] at t2
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at t3
  have m2 : 2 * (m : ℝ) ≤ (Fintype.card Y : ℝ) := by linarith
  have m3 : (Fintype.card Y : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
  have hcard : m ≤ Fintype.card Y := by omega
  refine Exists.elim (exists_side m hcard) ?_
  intro side hB
  have hT := count_total side
  have sp : 0 < countB side := by linarith
  have s1 : 1 ≤ countB side := by linarith
  have sr : countB side ≤ countA side := by linarith
  have rp : 0 < countA side := by linarith
  have rs : countA side ≤ countB side + 1 := by linarith
  have ra : 3 * countA side < 7 * countB side :=
    balanced_ratio (countA side) (countB side) s1 rs
  have N : 0 < (Fintype.card H : ℝ) := by
    have t : 0 < Fintype.card H := Fintype.card_pos_iff.mpr (Nonempty.intro a)
    have t1 : 1 ≤ Fintype.card H := by omega
    exact lt_of_lt_of_le zero_lt_one (one_le_cast (Fintype.card H) t1)
  have j := inv_pos.mpr N
  have je : (Fintype.card H : ℝ) * Inv.inv (Fintype.card H : ℝ) = 1 :=
    mul_inv_cancel₀ (ne_of_gt N)
  have c2 : (0 : ℝ) < 1 / 100 := by linarith
  have ep : 0 < 1 / 100 * Inv.inv (Fintype.card H : ℝ) := mul_pos c2 j
  have ex : ((Fintype.card H : ℝ) - 3) * (1 / 100 * Inv.inv (Fintype.card H : ℝ)) ≤
      1 / 100 := by linarith
  exact ⟨Source.mk side a b c (1 / 100 * Inv.inv (Fintype.card H : ℝ)) 0 ab ac bc ep ex sp sr
    ra (le_refl 0) (width_pos (countA side) (countB side) rp ra), sr, rs⟩

/-- Minimax lower bound for every fixed pair of alphabets with at least two labels and three
    distinct response symbols. The two laws are fixed before the estimator and all of their
    response probabilities are at least eta. -/
theorem minimax_lower {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
    (labels : 2 ≤ Fintype.card Y) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (amp : ℝ) => Exists fun (slack0 : ℝ) => Exists fun (eta : ℝ) =>
      0 < amp ∧ 0 < slack0 ∧ 0 < eta ∧
      ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → (n : ℝ) ≤ root * root →
        0 ≤ slack → slack ≤ slack0 →
        Exists fun (F0 : Source Y H) => Exists fun (F1 : Source Y H) =>
          (∀ (y : Y) (h : H), eta ≤ F0.law y h) ∧ (∀ (y : Y) (h : H), eta ≤ F1.law y h) ∧
          ∀ est : (Prod Y (Fin n) → H) → ℝ,
            amp * rate slack root ≤
              max (F0.sampleRisk n slack est) (F1.sampleRisk n slack est) := by
  refine Exists.elim (exists_source labels a b c ab ac bc) ?_
  intro F _
  exact F.two_point_lower

/-- At exact full-review optimality no estimator is uniformly consistent. -/
theorem zero_slack_lower {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
    (labels : 2 ≤ Fintype.card Y) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (amp : ℝ) => 0 < amp ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ est : (Prod Y (Fin n) → H) → ℝ,
        Exists fun (F : Source Y H) => amp ≤ F.sampleRisk n 0 est := by
  refine Exists.elim (minimax_lower labels a b c ab ac bc) ?_
  intro amp e1
  refine Exists.elim e1 ?_
  intro slack0 e2
  refine Exists.elim e2 ?_
  intro eta e3
  refine ⟨amp, e3.1, ?_⟩
  intro n hn est
  have n1 : (1 : ℝ) ≤ (n : ℝ) := one_le_cast n hn
  have n0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one n1
  have nn : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    have t := mul_le_mul_of_nonneg_left n1 n0
    linarith
  have e4 := e3.2.2.2 n (n : ℝ) 0 hn n0 nn (le_refl 0) e3.2.1.le
  refine Exists.elim e4 ?_
  intro F0 e5
  refine Exists.elim e5 ?_
  intro F1 e6
  have h := e6.2.2 est
  rw [rate_zero, mul_one] at h
  refine Or.elim (le_max_iff.mp h) ?_ ?_
  · intro k
    exact ⟨F0, k⟩
  · intro k
    exact ⟨F1, k⟩

/-! Auxiliary data independent of the responses: private seeds and observed free symbols. -/

/-- Averaging estimates cannot increase the expected absolute error. -/
theorem abs_average {S : Type} [Fintype S] (w f : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (w1 : ∑ s, w s = 1) (t : ℝ) :
    abs ((∑ s, w s * f s) - t) ≤ ∑ s, w s * abs (f s - t) := by
  have up : ∑ s, w s * (f s - t) ≤ ∑ s, w s * abs (f s - t) :=
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (le_abs_self (f s - t)) (hw s))
  have low : 0 ≤ ∑ s, (w s * (f s - t) + w s * abs (f s - t)) := by
    apply Finset.sum_nonneg
    intro s _
    have h1 : -abs (f s - t) ≤ f s - t := neg_abs_le _
    have h2 : 0 ≤ (f s - t) + abs (f s - t) := by linarith
    have h3 := mul_nonneg (hw s) h2
    linarith
  have point : ∀ s, w s * (f s - t) = w s * f s - w s * t := by
    intro s
    linarith
  have tail : ∑ s, w s * t = t := by
    rw [← Finset.sum_mul, w1, one_mul]
  have mid : ∑ s, w s * (f s - t) = (∑ s, w s * f s) - t := by
    rw [Finset.sum_congr rfl (fun s _ => point s), Finset.sum_sub_distrib, tail]
  rw [Finset.sum_add_distrib, mid] at low
  rw [mid] at up
  exact abs_le.mpr (And.intro (by linarith) up)

/-- Expected absolute error when the estimator also sees s with law w, drawn independently of
    the responses. The law w is the same under every response law. -/
noncomputable def auxRisk {S I O : Type} [Fintype S] [Fintype I] [DecidableEq I] [Fintype O]
    (w : S → ℝ) (p : I → O → ℝ) (est : S → (I → O) → ℝ) (target : ℝ) : ℝ :=
  ∑ s, w s * risk p (est s) target

/-- The averaged estimator is at least as good as the one that uses auxiliary data. -/
theorem average_risk_le {S I O : Type} [Fintype S] [Fintype I] [DecidableEq I] [Fintype O]
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (w1 : ∑ s, w s = 1) (p : I → O → ℝ)
    (hp : ∀ i o, 0 ≤ p i o) (est : S → (I → O) → ℝ) (target : ℝ) :
    risk p (fun x => ∑ s, w s * est s x) target ≤ auxRisk w p est target := by
  have swap : ∑ s, w s * (∑ x : I → O, sampleWeight p x * abs (est s x - target)) =
      ∑ x : I → O, sampleWeight p x * (∑ s, w s * abs (est s x - target)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro s _
    exact mul_left_comm _ _ _
  unfold auxRisk risk
  refine le_of_le_of_eq ?_ swap.symm
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    (abs_average w (fun s => est s x) hw w1 target) (sampleWeight_nonneg p hp x))

/-- Independent pairs of a free symbol and a response have the product of the two sample
    weights when the free symbol is independent of the label and of the response. -/
theorem joint_weight {I M H : Type} [Fintype I] (nu : M → ℝ) (L : I → H → ℝ) (u : I → M)
    (x : I → H) :
    sampleWeight (fun (i : I) (o : Prod M H) => nu o.1 * L i o.2)
      (fun i => Prod.mk (u i) (x i)) =
      sampleWeight (fun (_ : I) => nu) u * sampleWeight L x := by
  have e : sampleWeight (fun (i : I) (o : Prod M H) => nu o.1 * L i o.2)
      (fun i => Prod.mk (u i) (x i)) = ∏ i, (nu (u i) * L i (x i)) := rfl
  refine e.trans ?_
  unfold sampleWeight
  rw [Finset.prod_mul_distrib]

/-- The lower bound also holds for estimators that use any finite auxiliary data independent of
    the responses. This includes estimators with a finite private seed. -/
theorem minimax_lower_aux {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
    (labels : 2 ≤ Fintype.card Y) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (amp : ℝ) => Exists fun (slack0 : ℝ) => Exists fun (eta : ℝ) =>
      0 < amp ∧ 0 < slack0 ∧ 0 < eta ∧
      ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → (n : ℝ) ≤ root * root →
        0 ≤ slack → slack ≤ slack0 →
        Exists fun (F0 : Source Y H) => Exists fun (F1 : Source Y H) =>
          (∀ (y : Y) (h : H), eta ≤ F0.law y h) ∧ (∀ (y : Y) (h : H), eta ≤ F1.law y h) ∧
          ∀ (S : Type) [Fintype S] (w : S → ℝ), (∀ s, 0 ≤ w s) → ∑ s, w s = 1 →
            ∀ est : S → (Prod Y (Fin n) → H) → ℝ,
              amp * rate slack root ≤
                max (auxRisk w (fun (i : Prod Y (Fin n)) => F0.law i.1) est (F0.gap slack))
                  (auxRisk w (fun (i : Prod Y (Fin n)) => F1.law i.1) est (F1.gap slack)) := by
  refine Exists.elim (minimax_lower labels a b c ab ac bc) ?_
  intro amp e1
  refine Exists.elim e1 ?_
  intro slack0 e2
  refine Exists.elim e2 ?_
  intro eta e3
  refine ⟨amp, slack0, eta, e3.1, e3.2.1, e3.2.2.1, ?_⟩
  intro n root slack hn h0 hroot hsl hsmall
  refine Exists.elim (e3.2.2.2 n root slack hn h0 hroot hsl hsmall) ?_
  intro F0 e4
  refine Exists.elim e4 ?_
  intro F1 e5
  refine ⟨F0, F1, e5.1, e5.2.1, ?_⟩
  intro S inst w hw w1 est
  have h := e5.2.2 (fun x => ∑ s, w s * est s x)
  have k0 : F0.sampleRisk n slack (fun x => ∑ s, w s * est s x) ≤
      auxRisk w (fun (i : Prod Y (Fin n)) => F0.law i.1) est (F0.gap slack) :=
    average_risk_le w hw w1 (fun (i : Prod Y (Fin n)) => F0.law i.1)
      (fun i o => (F0.law_pos i.1 o).le) est (F0.gap slack)
  have k1 : F1.sampleRisk n slack (fun x => ∑ s, w s * est s x) ≤
      auxRisk w (fun (i : Prod Y (Fin n)) => F1.law i.1) est (F1.gap slack) :=
    average_risk_le w hw w1 (fun (i : Prod Y (Fin n)) => F1.law i.1)
      (fun i o => (F1.law_pos i.1 o).le) est (F1.gap slack)
  exact le_trans h (max_le_max k0 k1)

/-- Expected absolute error from n independent pairs (free symbol, response) per class. The free
    symbol has law nu and is independent of the label and response. By joint_weight the sample
    weights are those of the product experiment on pairs. -/
noncomputable def Source.pairRisk {Y H M : Type} [Fintype Y] [DecidableEq Y] [Fintype H]
    [DecidableEq H] [Fintype M] (F : Source Y H) (nu : M → ℝ) (n : ℕ) (slack : ℝ)
    (est : (Prod Y (Fin n) → M) → (Prod Y (Fin n) → H) → ℝ) : ℝ :=
  auxRisk (sampleWeight (fun (_ : Prod Y (Fin n)) => nu))
    (fun (i : Prod Y (Fin n)) => F.law i.1) est (F.gap slack)

/-- Lower bound when the estimator observes the free symbols together with the responses, for
    every finite free alphabet and every free-symbol law. -/
theorem minimax_lower_free {Y H M : Type} [Fintype Y] [DecidableEq Y] [Fintype H]
    [DecidableEq H] [Fintype M] [DecidableEq M]
    (labels : 2 ≤ Fintype.card Y) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m) (nu1 : ∑ m, nu m = 1) :
    Exists fun (amp : ℝ) => Exists fun (slack0 : ℝ) => Exists fun (eta : ℝ) =>
      0 < amp ∧ 0 < slack0 ∧ 0 < eta ∧
      ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → (n : ℝ) ≤ root * root →
        0 ≤ slack → slack ≤ slack0 →
        Exists fun (F0 : Source Y H) => Exists fun (F1 : Source Y H) =>
          (∀ (y : Y) (h : H), eta ≤ F0.law y h) ∧ (∀ (y : Y) (h : H), eta ≤ F1.law y h) ∧
          ∀ est : (Prod Y (Fin n) → M) → (Prod Y (Fin n) → H) → ℝ,
            amp * rate slack root ≤
              max (F0.pairRisk nu n slack est) (F1.pairRisk nu n slack est) := by
  refine Exists.elim (minimax_lower_aux labels a b c ab ac bc) ?_
  intro amp e1
  refine Exists.elim e1 ?_
  intro slack0 e2
  refine Exists.elim e2 ?_
  intro eta e3
  refine ⟨amp, slack0, eta, e3.1, e3.2.1, e3.2.2.1, ?_⟩
  intro n root slack hn h0 hroot hsl hsmall
  refine Exists.elim (e3.2.2.2 n root slack hn h0 hroot hsl hsmall) ?_
  intro F0 e4
  refine Exists.elim e4 ?_
  intro F1 e5
  refine ⟨F0, F1, e5.1, e5.2.1, ?_⟩
  intro est
  exact e5.2.2 (Prod Y (Fin n) → M) (sampleWeight (fun (_ : Prod Y (Fin n)) => nu))
    (sampleWeight_nonneg (fun (_ : Prod Y (Fin n)) => nu) (fun _ m => hnu m))
    (sampleWeight_sum (fun (_ : Prod Y (Fin n)) => nu) (fun _ => nu1)) est

end RefitDetection
namespace RefitDetection

/-! Conditional policies on pairs of a free symbol and a response, for arbitrary class laws.
    A policy is a point of a finite-dimensional polytope of unnormalized masses. -/

/-- Expectation of a test function under a law on pairs (free symbol, response). -/
noncomputable def pairMean {M H : Type} [Fintype M] [Fintype H] (p t : M → H → ℝ) : ℝ :=
  ∑ m, ∑ h, p m h * t m h

/-- Probability of output y at the observation (m, h). Here g is the unpaid output mass and
    e m f k is the output mass after question f is purchased and answered by k. -/
noncomputable def act {Y M H : Type} [Fintype H] [DecidableEq H] (g : M → Y → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (y : Y) (m : M) (h : H) : ℝ :=
  g m y + ∑ f : H → Bool, e m f (f h) y

/-- Success of class y under the class law P y. -/
noncomputable def condSuccess {Y M H : Type} [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (g : M → Y → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (y : Y) : ℝ :=
  pairMean (P y) (act g e y)

def IsLaw {Y M H : Type} [Fintype M] [Fintype H] (P : Y → M → H → ℝ) : Prop :=
  (∀ y m h, 0 ≤ P y m h) ∧ ∀ y, ∑ m, ∑ h, P y m h = 1

/-- A randomized rule that sees only the free symbol. -/
def IsFree {Y M : Type} [Fintype Y] (d : M → Y → ℝ) : Prop :=
  (∀ m y, 0 ≤ d m y) ∧ ∀ m, ∑ y, d m y = 1

/-- Mean error at most the free Bayes mean error plus one point. The comparison ranges over
    every free rule and is multiplied by the number of balanced classes. -/
def CondCeiling {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] (P : Y → M → H → ℝ)
    (S : Y → ℝ) : Prop :=
  ∀ d : M → Y → ℝ, IsFree d →
    (∑ y, pairMean (P y) (fun m _ => d m y)) - (Fintype.card Y : ℝ) / 100 ≤ ∑ y, S y

/-- Purchase masses x with answer-specific decoder masses e summing to them. -/
def Masses {Y M H : Type} [Fintype Y] (x : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) : Prop :=
  (∀ m f, 0 ≤ x m f) ∧ (∀ m f k y, 0 ≤ e m f k y) ∧ ∀ m f k, ∑ y, e m f k y = x m f

noncomputable def noFree {Y M : Type} (_m : M) (_y : Y) : ℝ := 0

def constFree {Y M : Type} (free : Y → ℝ) (_m : M) (y : Y) : ℝ := free y

/-- A policy that always buys one question, with worst class success at least val. -/
def CondFull {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (w : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (val : ℝ) : Prop :=
  Masses w e ∧ (∀ m, ∑ f : H → Bool, w m f = 1) ∧ CondCeiling P (condSuccess P noFree e) ∧
    ∀ y, val ≤ condSuccess P noFree e y

/-- A policy with expected expenditure at most one half under balanced classes. -/
def CondHalf {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (g : M → Y → ℝ) (val : ℝ) : Prop :=
  Masses x e ∧ (∀ m y, 0 ≤ g m y) ∧ (∀ m, ∑ y, g m y = 1 - ∑ f : H → Bool, x m f) ∧
    (∑ y, pairMean (P y) (fun m _ => ∑ f : H → Bool, x m f)) ≤ (Fintype.card Y : ℝ) * (1 / 2) ∧
    CondCeiling P (condSuccess P g e) ∧ ∀ y, val ≤ condSuccess P g e y

def CondFullFeasible {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (val : ℝ) : Prop :=
  Exists fun (w : M → (H → Bool) → ℝ) =>
    Exists fun (e : M → (H → Bool) → Bool → Y → ℝ) => CondFull P w e val

def condFullSet {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) : Set ℝ := Set.ofPred (fun val => CondFullFeasible P val)

def CondJointFeasible {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (val : ℝ) : Prop :=
  Exists fun (x : M → (H → Bool) → ℝ) =>
    Exists fun (e : M → (H → Bool) → Bool → Y → ℝ) =>
      Exists fun (g : M → Y → ℝ) => CondHalf P x e g val

def condJointSet {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) : Set ℝ := Set.ofPred (fun val => CondJointFeasible P val)

/-- The scarce purchases thin, question by question and at every free symbol, a full lottery
    within slack of the full-review optimum of the same law. -/
def CondRefitFeasible {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (slack val : ℝ) : Prop :=
  Exists fun (w : M → (H → Bool) → ℝ) =>
    Exists fun (full : M → (H → Bool) → Bool → Y → ℝ) =>
      Exists fun (x : M → (H → Bool) → ℝ) =>
        Exists fun (e : M → (H → Bool) → Bool → Y → ℝ) =>
          Exists fun (g : M → Y → ℝ) =>
            CondFull P w full (sSup (condFullSet P) - slack) ∧ (∀ m f, x m f ≤ w m f) ∧
              CondHalf P x e g val

def condRefitSet {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (slack : ℝ) : Set ℝ :=
  Set.ofPred (fun val => CondRefitFeasible P slack val)

/-- Population gap of an arbitrary family of class laws on pairs. -/
noncomputable def condGap {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (slack : ℝ) : ℝ :=
  sSup (condJointSet P) - sSup (condRefitSet P slack)

/-! Elementary facts. -/

theorem inv_left_one (x : ℝ) (hx : x ≠ 0) : Inv.inv x * x = 1 := by
  first
  | (rw [mul_comm, ← div_eq_mul_inv]; exact div_self hx)
  | simp [hx]

theorem inv_right_one (x : ℝ) (hx : x ≠ 0) : x * Inv.inv x = 1 := by
  rw [mul_comm]
  exact inv_left_one x hx

theorem coord_le_sum {Y : Type} [Fintype Y] [DecidableEq Y] (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y)
    (y : Y) : f y ≤ ∑ t, f t := by
  have point : ∀ t : Y, (if t = y then f y else 0) ≤ f t := by
    intro t
    exact Or.elim (Classical.em (t = y))
      (fun ht => le_of_eq (by rw [if_pos ht, ht]))
      (fun ht => by
        rw [if_neg ht]
        exact hf t)
  have s1 : f y = ∑ t : Y, (if t = y then f y else 0) := (indicator_sum y (f y)).symm
  have s2 : ∑ t : Y, (if t = y then f y else 0) ≤ ∑ t, f t :=
    Finset.sum_le_sum (fun t _ => point t)
  exact le_trans (le_of_eq s1) s2

theorem ite_zero_nonneg (c : Prop) [Decidable c] (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (if c then x else 0) :=
  Or.elim (Classical.em c)
    (fun h => by
      rw [if_pos h]
      exact hx)
    (fun h => le_of_eq (by rw [if_neg h]))

theorem ite_zero_mono (c : Prop) [Decidable c] (x y : ℝ) (hxy : x ≤ y) :
    (if c then x else 0) ≤ (if c then y else 0) :=
  Or.elim (Classical.em c)
    (fun h => by
      rw [if_pos h, if_pos h]
      exact hxy)
    (fun h => le_of_eq (by rw [if_neg h, if_neg h]))

theorem scale_half (c t : ℝ) (hc : 0 < c) : c * t ≤ c * (1 / 2) ↔ t ≤ 1 / 2 :=
  Iff.intro (fun h => by nlinarith [h, hc])
    (fun h => mul_le_mul_of_nonneg_left h (le_of_lt hc))

theorem weight_const {M : Type} [Fintype M] (nu : M → ℝ) (nu1 : ∑ m, nu m = 1) (c : ℝ) :
    ∑ m, nu m * c = c := by
  rw [← Finset.sum_mul, nu1, one_mul]

theorem sum_pair_index {A B : Type} [Fintype A] [Fintype B] (G : A → B → ℝ) :
    ∑ i : Prod A B, G i.1 i.2 = ∑ a, ∑ b, G a b := by
  first
  | exact Fintype.sum_prod_type' G
  | exact Fintype.sum_prod_type (fun i : Prod A B => G i.1 i.2)
  | rw [Fintype.sum_prod_type]

/-- Conditional decoder recovered from unnormalized masses, with a default at zero mass. -/
noncomputable def normDec {Y : Type} (d0 : Bool → Y → ℝ) (x : ℝ) (e : Bool → Y → ℝ)
    (k : Bool) (y : Y) : ℝ :=
  if x = 0 then d0 k y else Inv.inv x * e k y

theorem normDec_ok {Y : Type} [Fintype Y] (d0 : Bool → Y → ℝ) (x : ℝ) (e : Bool → Y → ℝ)
    (h0 : IsDecoder d0) (hx : 0 ≤ x) (he : ∀ k y, 0 ≤ e k y) (hs : ∀ k, ∑ y, e k y = x) :
    IsDecoder (normDec d0 x e) :=
  Or.elim (Classical.em (x = 0))
    (fun hx0 => by
      have same : normDec d0 x e = d0 := by
        refine funext (fun k => funext (fun y => ?_))
        unfold normDec
        rw [if_pos hx0]
      rw [same]
      exact h0)
    (fun hx0 => by
      have step : ∀ k y, normDec d0 x e k y = Inv.inv x * e k y := by
        intro k y
        unfold normDec
        rw [if_neg hx0]
      have p1 : ∀ k y, 0 ≤ normDec d0 x e k y := by
        intro k y
        rw [step k y]
        exact mul_nonneg (inv_nonneg.mpr hx) (he k y)
      have p2 : ∀ k, ∑ y, normDec d0 x e k y = 1 := by
        intro k
        have s1 : ∑ y, normDec d0 x e k y = ∑ y, Inv.inv x * e k y :=
          Finset.sum_congr rfl (fun y _ => step k y)
        have s2 : ∑ y, Inv.inv x * e k y = Inv.inv x * ∑ y, e k y := by rw [Finset.mul_sum]
        have s3 : Inv.inv x * ∑ y, e k y = Inv.inv x * x := by rw [hs k]
        have s4 : Inv.inv x * x = 1 := inv_left_one x hx0
        exact s1.trans (s2.trans (s3.trans s4))
      exact And.intro p1 p2)

theorem normDec_mul {Y : Type} [Fintype Y] [DecidableEq Y] (d0 : Bool → Y → ℝ) (x : ℝ)
    (e : Bool → Y → ℝ) (he : ∀ k y, 0 ≤ e k y) (hs : ∀ k, ∑ y, e k y = x) (k : Bool) (y : Y) :
    x * normDec d0 x e k y = e k y :=
  Or.elim (Classical.em (x = 0))
    (fun hx0 => by
      have up : e k y ≤ ∑ t, e k t := coord_le_sum (e k) (he k) y
      rw [hs k, hx0] at up
      have z : e k y = 0 := le_antisymm up (he k y)
      rw [z, hx0]
      exact zero_mul _)
    (fun hx0 => by
      have step : normDec d0 x e k y = Inv.inv x * e k y := by
        unfold normDec
        rw [if_neg hx0]
      have s1 : x * normDec d0 x e k y = (x * Inv.inv x) * e k y := by
        rw [step]
        exact (mul_assoc x (Inv.inv x) (e k y)).symm
      have s2 : (x * Inv.inv x) * e k y = e k y := by rw [inv_right_one x hx0, one_mul]
      exact s1.trans s2)

/-! Class laws with a free symbol independent of the label and the response. -/

noncomputable def prodLaw {Y M H : Type} (nu : M → ℝ) (L : Y → H → ℝ) (y : Y) (m : M)
    (h : H) : ℝ := nu m * L y h

theorem prod_mean {Y M H : Type} [Fintype M] [Fintype H] (nu : M → ℝ) (L : Y → H → ℝ) (y : Y)
    (t : M → H → ℝ) :
    pairMean (prodLaw nu L y) t = ∑ m, nu m * ∑ h, L y h * t m h := by
  have key : ∑ m : M, ∑ h : H, nu m * L y h * t m h =
      ∑ m : M, nu m * ∑ h : H, L y h * t m h := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun h _ => mul_assoc _ _ _)
  exact key

theorem const_mean {Y M H : Type} [Fintype M] [Fintype H] (nu : M → ℝ) (L : Y → H → ℝ) (y : Y)
    (hL : ∑ h, L y h = 1) (a : M → ℝ) :
    pairMean (prodLaw nu L y) (fun m _ => a m) = ∑ m, nu m * a m := by
  rw [prod_mean nu L y]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have key : nu m * ∑ h : H, L y h * a m = nu m * a m := by
    rw [weight_const (L y) hL (a m)]
  exact key

/-- Every free rule has total class success one, so the free Bayes accuracy is one over the
    number of classes. -/
theorem free_total {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] (nu : M → ℝ)
    (nu1 : ∑ m, nu m = 1) (L : Y → H → ℝ) (hL : ∀ y, ∑ h, L y h = 1) (d : M → Y → ℝ)
    (hd : ∀ m, ∑ y, d m y = 1) :
    ∑ y, pairMean (prodLaw nu L y) (fun m _ => d m y) = 1 := by
  have s1 : ∑ y, pairMean (prodLaw nu L y) (fun m _ => d m y) =
      ∑ y : Y, ∑ m : M, nu m * d m y :=
    Finset.sum_congr rfl (fun y _ => const_mean nu L y (hL y) (fun m => d m y))
  have s2 : ∑ y : Y, ∑ m : M, nu m * d m y = ∑ m : M, ∑ y : Y, nu m * d m y := by
    rw [Finset.sum_comm]
  have s3 : ∑ m : M, ∑ y : Y, nu m * d m y = ∑ m : M, nu m :=
    Finset.sum_congr rfl (fun m _ => by rw [← Finset.mul_sum, hd m, mul_one])
  exact s1.trans (s2.trans (s3.trans nu1))

theorem prod_success {Y M H : Type} [Fintype M] [Fintype H] [DecidableEq H] (nu : M → ℝ)
    (L : Y → H → ℝ) (g : M → Y → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (y : Y)
    (hL : ∑ h, L y h = 1) :
    condSuccess (prodLaw nu L) g e y =
      (∑ m, nu m * g m y) +
        ∑ m, nu m * ∑ h, L y h * ∑ f : H → Bool, e m f (f h) y := by
  have inner : ∀ m : M, ∑ h : H, L y h * act g e y m h =
      g m y + ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y := by
    intro m
    have unpaid : ∑ h : H, g m y * L y h = g m y := by
      rw [← Finset.mul_sum, hL, mul_one]
    have s1 : ∑ h : H, L y h * act g e y m h =
        ∑ h : H, (g m y * L y h + L y h * ∑ f : H → Bool, e m f (f h) y) :=
      Finset.sum_congr rfl (fun h _ => by
        unfold act
        rw [mul_add, mul_comm (L y h) (g m y)])
    have s2 : ∑ h : H, (g m y * L y h + L y h * ∑ f : H → Bool, e m f (f h) y) =
        (∑ h : H, g m y * L y h) + ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y := by
      rw [Finset.sum_add_distrib]
    have s3 : (∑ h : H, g m y * L y h) + ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y =
        g m y + ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y := by rw [unpaid]
    exact s1.trans (s2.trans s3)
  have s1 : condSuccess (prodLaw nu L) g e y =
      ∑ m : M, nu m * ∑ h : H, L y h * act g e y m h := prod_mean nu L y (act g e y)
  have s2 : ∑ m : M, nu m * ∑ h : H, L y h * act g e y m h =
      ∑ m : M, (nu m * g m y + nu m * ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y) :=
    Finset.sum_congr rfl (fun m _ => by
      rw [inner m]
      exact mul_add _ _ _)
  have s3 : ∑ m : M, (nu m * g m y + nu m * ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y) =
      (∑ m : M, nu m * g m y) +
        ∑ m : M, nu m * ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y := by
    rw [Finset.sum_add_distrib]
  exact s1.trans (s2.trans s3)

theorem prod_is_law {Y M H : Type} [Fintype M] [Fintype H] (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (L : Y → H → ℝ) (hL0 : ∀ y h, 0 ≤ L y h)
    (hL1 : ∀ y, ∑ h, L y h = 1) : IsLaw (prodLaw nu L) := by
  have p1 : ∀ (y : Y) (m : M) (h : H), 0 ≤ prodLaw nu L y m h := by
    intro y m h
    have key : 0 ≤ nu m * L y h := mul_nonneg (hnu m) (hL0 y h)
    exact key
  have p2 : ∀ y : Y, ∑ m : M, ∑ h : H, prodLaw nu L y m h = 1 := by
    intro y
    have s1 : ∑ m : M, ∑ h : H, prodLaw nu L y m h = ∑ m : M, nu m :=
      Finset.sum_congr rfl (fun m _ => by
        have key : ∑ h : H, nu m * L y h = nu m := by
          rw [← Finset.mul_sum, hL1 y, mul_one]
        exact key)
    exact s1.trans nu1
  exact And.intro p1 p2

theorem Source.ceiling_congr {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (F : Source Y H) (S1 S2 : Y → ℝ) (h : ∀ y, S1 y = S2 y) (hc : F.Ceiling S1) :
    F.Ceiling S2 := by
  have same : S1 = S2 := funext h
  rw [← same]
  exact hc

/-- The ceiling relative to the free Bayes rule reduces to the constant used by Ceiling. -/
theorem Source.prod_ceiling {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (F : Source Y H) (nu : M → ℝ) (nu1 : ∑ m, nu m = 1) (S : Y → ℝ) :
    CondCeiling (prodLaw nu F.law) S ↔ F.Ceiling S := by
  have ok := F.dec_ok 1 zero_le_one (le_refl 1)
  have b1 : ∀ (_m : M) (y : Y), 0 ≤ F.dec 1 true y := fun _ y => ok.1 true y
  have b2 : ∀ _m : M, ∑ y, F.dec 1 true y = 1 := fun _ => ok.2 true
  have base : IsFree (fun (_ : M) => F.dec 1 true) := And.intro b1 b2
  have gen : ∀ d : M → Y → ℝ, IsFree d →
      (∑ y, pairMean (prodLaw nu F.law y) (fun m _ => d m y)) - (Fintype.card Y : ℝ) / 100 =
        1 - (F.r + F.s) / 100 := by
    intro d hd
    rw [free_total nu nu1 F.law F.law_sum d hd.2, F.card_labels]
  unfold CondCeiling Source.Ceiling
  exact Iff.intro (fun h => le_trans (le_of_eq (gen _ base).symm) (h _ base))
    (fun h d hd => le_trans (le_of_eq (gen d hd)) h)

theorem Source.prod_budget {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (F : Source Y H) (nu : M → ℝ) (a : M → ℝ) :
    ((∑ y, pairMean (prodLaw nu F.law y) (fun m _ => a m)) ≤
      (Fintype.card Y : ℝ) * (1 / 2)) ↔ ∑ m, nu m * a m ≤ 1 / 2 := by
  have total : ∑ y, pairMean (prodLaw nu F.law y) (fun m _ => a m) =
      (F.r + F.s) * ∑ m, nu m * a m := by
    have s1 : ∑ y, pairMean (prodLaw nu F.law y) (fun m _ => a m) =
        ∑ _y : Y, ∑ m, nu m * a m :=
      Finset.sum_congr rfl (fun y _ => const_mean nu F.law y (F.law_sum y) a)
    have s2 : ∑ _y : Y, ∑ m, nu m * a m = (F.r + F.s) * ∑ m, nu m * a m :=
      F.const_sum (∑ m, nu m * a m)
    exact s1.trans s2
  have pos : 0 < F.r + F.s := by
    have hs : 0 < F.s := F.s_pos
    have hr : F.s ≤ F.r := F.s_le
    linarith
  rw [total, F.card_labels]
  exact scale_half (F.r + F.s) (∑ m, nu m * a m) pos

/-! From conditional masses to indexed plans. The index is a free symbol with a question. -/

noncomputable def idxMass {M H : Type} (nu : M → ℝ) (x : M → (H → Bool) → ℝ)
    (i : Prod M (H → Bool)) : ℝ := nu i.1 * x i.1 i.2

def idxAsk {M H : Type} (i : Prod M (H → Bool)) : H → Bool := i.2

noncomputable def idxDec {Y M H : Type} (d0 : Bool → Y → ℝ) (x : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (i : Prod M (H → Bool)) : Bool → Y → ℝ :=
  normDec d0 (x i.1 i.2) (e i.1 i.2)

noncomputable def idxFree {Y M : Type} [Fintype M] (nu : M → ℝ) (g : M → Y → ℝ) (y : Y) : ℝ :=
  ∑ m, nu m * g m y

theorem index_total {M H : Type} [Fintype M] [Fintype H] [DecidableEq H] (nu : M → ℝ)
    (x : M → (H → Bool) → ℝ) :
    ∑ i : Prod M (H → Bool), idxMass nu x i = ∑ m, nu m * ∑ f : H → Bool, x m f := by
  have s1 : ∑ i : Prod M (H → Bool), idxMass nu x i =
      ∑ m : M, ∑ f : H → Bool, nu m * x m f :=
    sum_pair_index (fun (m : M) (f : H → Bool) => nu m * x m f)
  have s2 : ∑ m : M, ∑ f : H → Bool, nu m * x m f =
      ∑ m : M, nu m * ∑ f : H → Bool, x m f :=
    Finset.sum_congr rfl (fun m _ => by rw [Finset.mul_sum])
  exact s1.trans s2

theorem index_paid {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (nu : M → ℝ) (L : Y → H → ℝ) (d0 : Bool → Y → ℝ)
    (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (he : ∀ m f k y, 0 ≤ e m f k y) (hs : ∀ m f k, ∑ y, e m f k y = x m f) (y : Y) :
    paid L (idxMass nu x) idxAsk (idxDec d0 x e) y =
      ∑ m, nu m * ∑ h, L y h * ∑ f : H → Bool, e m f (f h) y := by
  have cell : ∀ (m : M) (f : H → Bool),
      nu m * x m f * (∑ h : H, L y h * normDec d0 (x m f) (e m f) (f h) y) =
        nu m * ∑ h : H, L y h * e m f (f h) y := by
    intro m f
    have inner : x m f * (∑ h : H, L y h * normDec d0 (x m f) (e m f) (f h) y) =
        ∑ h : H, L y h * e m f (f h) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      have key := normDec_mul d0 (x m f) (e m f) (he m f) (hs m f) (f h) y
      have s1 : x m f * (L y h * normDec d0 (x m f) (e m f) (f h) y) =
          L y h * (x m f * normDec d0 (x m f) (e m f) (f h) y) := mul_left_comm _ _ _
      have s2 : L y h * (x m f * normDec d0 (x m f) (e m f) (f h) y) =
          L y h * e m f (f h) y := by rw [key]
      exact s1.trans s2
    rw [mul_assoc, inner]
  have swap : ∀ m : M, ∑ f : H → Bool, ∑ h : H, L y h * e m f (f h) y =
      ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y := by
    intro m
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.mul_sum]
  have s1 : paid L (idxMass nu x) idxAsk (idxDec d0 x e) y =
      ∑ i : Prod M (H → Bool), nu i.1 * x i.1 i.2 *
        (∑ h : H, L y h * normDec d0 (x i.1 i.2) (e i.1 i.2) (i.2 h) y) := rfl
  have s2 : ∑ i : Prod M (H → Bool), nu i.1 * x i.1 i.2 *
        (∑ h : H, L y h * normDec d0 (x i.1 i.2) (e i.1 i.2) (i.2 h) y) =
      ∑ m : M, ∑ f : H → Bool, nu m * x m f *
        (∑ h : H, L y h * normDec d0 (x m f) (e m f) (f h) y) :=
    sum_pair_index (fun (m : M) (f : H → Bool) => nu m * x m f *
      (∑ h : H, L y h * normDec d0 (x m f) (e m f) (f h) y))
  have s3 : ∀ m : M, ∑ f : H → Bool, nu m * x m f *
        (∑ h : H, L y h * normDec d0 (x m f) (e m f) (f h) y) =
      nu m * ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y := by
    intro m
    have t1 : ∑ f : H → Bool, nu m * x m f *
          (∑ h : H, L y h * normDec d0 (x m f) (e m f) (f h) y) =
        ∑ f : H → Bool, nu m * ∑ h : H, L y h * e m f (f h) y :=
      Finset.sum_congr rfl (fun f _ => cell m f)
    have t2 : ∑ f : H → Bool, nu m * ∑ h : H, L y h * e m f (f h) y =
        nu m * ∑ f : H → Bool, ∑ h : H, L y h * e m f (f h) y := by
      rw [Finset.mul_sum]
    have t3 : nu m * ∑ f : H → Bool, ∑ h : H, L y h * e m f (f h) y =
        nu m * ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y := by rw [swap m]
    exact t1.trans (t2.trans t3)
  have s4 : ∑ m : M, ∑ f : H → Bool, nu m * x m f *
        (∑ h : H, L y h * normDec d0 (x m f) (e m f) (f h) y) =
      ∑ m : M, nu m * ∑ h : H, L y h * ∑ f : H → Bool, e m f (f h) y :=
    Finset.sum_congr rfl (fun m _ => s3 m)
  exact s1.trans (s2.trans s4)

theorem cond_index {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (nu : M → ℝ) (L : Y → H → ℝ) (d0 : Bool → Y → ℝ) (g : M → Y → ℝ)
    (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (he : ∀ m f k y, 0 ≤ e m f k y) (hs : ∀ m f k, ∑ y, e m f k y = x m f) (y : Y)
    (hL : ∑ h, L y h = 1) :
    condSuccess (prodLaw nu L) g e y =
      idxFree nu g y + paid L (idxMass nu x) idxAsk (idxDec d0 x e) y := by
  rw [index_paid nu L d0 x e he hs y]
  exact prod_success nu L g e y hL

theorem cond_index_full {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (nu : M → ℝ) (L : Y → H → ℝ) (d0 : Bool → Y → ℝ)
    (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (he : ∀ m f k y, 0 ≤ e m f k y) (hs : ∀ m f k, ∑ y, e m f k y = x m f) (y : Y)
    (hL : ∑ h, L y h = 1) :
    condSuccess (prodLaw nu L) noFree e y =
      paid L (idxMass nu x) idxAsk (idxDec d0 x e) y := by
  have z : idxFree nu (noFree : M → Y → ℝ) y = 0 := by
    have key : ∑ m : M, nu m * (0 : ℝ) = 0 := by simp
    exact key
  rw [cond_index nu L d0 noFree x e he hs y hL, z, zero_add]

theorem Source.full_of_cond {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (w : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (val : ℝ) (h : CondFull (prodLaw nu F.law) w e val) :
    F.FullOK (idxMass nu w) idxAsk (idxDec (F.dec 1) w e) val := by
  have mass := h.1
  have same : ∀ y : Y, condSuccess (prodLaw nu F.law) noFree e y =
      paid F.law (idxMass nu w) idxAsk (idxDec (F.dec 1) w e) y :=
    fun y => cond_index_full nu F.law (F.dec 1) w e mass.2.1 mass.2.2 y (F.law_sum y)
  have q1 : ∀ i : Prod M (H → Bool), 0 ≤ idxMass nu w i := by
    intro i
    have key : 0 ≤ nu i.1 * w i.1 i.2 := mul_nonneg (hnu i.1) (mass.1 i.1 i.2)
    exact key
  have q2 : ∑ i : Prod M (H → Bool), idxMass nu w i = 1 := by
    rw [index_total]
    have s1 : ∑ m, nu m * ∑ f : H → Bool, w m f = ∑ m, nu m :=
      Finset.sum_congr rfl (fun m _ => by rw [h.2.1 m, mul_one])
    exact s1.trans nu1
  have q3 : ∀ i : Prod M (H → Bool), IsDecoder (idxDec (F.dec 1) w e i) := fun i =>
    normDec_ok (F.dec 1) (w i.1 i.2) (e i.1 i.2) (F.dec_ok 1 zero_le_one (le_refl 1))
      (mass.1 i.1 i.2) (mass.2.1 i.1 i.2) (mass.2.2 i.1 i.2)
  have q4 : F.Ceiling (paid F.law (idxMass nu w) idxAsk (idxDec (F.dec 1) w e)) :=
    F.ceiling_congr (condSuccess (prodLaw nu F.law) noFree e) _ same
      ((F.prod_ceiling nu nu1 (condSuccess (prodLaw nu F.law) noFree e)).mp h.2.2.1)
  have q5 : ∀ y : Y, val ≤ paid F.law (idxMass nu w) idxAsk (idxDec (F.dec 1) w e) y :=
    fun y => le_trans (h.2.2.2 y) (le_of_eq (same y))
  exact And.intro q1 (And.intro q2 (And.intro q3 (And.intro q4 q5)))

theorem Source.half_of_cond {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (g : M → Y → ℝ) (val : ℝ) (h : CondHalf (prodLaw nu F.law) x e g val) :
    F.HalfOK (idxMass nu x) idxAsk (idxDec (F.dec 1) x e) (idxFree nu g) val := by
  have mass := h.1
  have cost : ∑ m, nu m * ∑ f : H → Bool, x m f ≤ 1 / 2 :=
    (F.prod_budget nu (fun m => ∑ f : H → Bool, x m f)).mp h.2.2.2.1
  have same : ∀ y : Y, condSuccess (prodLaw nu F.law) g e y =
      idxFree nu g y + paid F.law (idxMass nu x) idxAsk (idxDec (F.dec 1) x e) y :=
    fun y => cond_index nu F.law (F.dec 1) g x e mass.2.1 mass.2.2 y (F.law_sum y)
  have q1 : ∀ i : Prod M (H → Bool), 0 ≤ idxMass nu x i := by
    intro i
    have key : 0 ≤ nu i.1 * x i.1 i.2 := mul_nonneg (hnu i.1) (mass.1 i.1 i.2)
    exact key
  have q2 : ∑ i : Prod M (H → Bool), idxMass nu x i ≤ 1 / 2 := by
    rw [index_total]
    exact cost
  have q3 : ∀ i : Prod M (H → Bool), IsDecoder (idxDec (F.dec 1) x e i) := fun i =>
    normDec_ok (F.dec 1) (x i.1 i.2) (e i.1 i.2) (F.dec_ok 1 zero_le_one (le_refl 1))
      (mass.1 i.1 i.2) (mass.2.1 i.1 i.2) (mass.2.2 i.1 i.2)
  have q4 : ∀ y : Y, 0 ≤ idxFree nu g y := by
    intro y
    unfold idxFree
    exact Finset.sum_nonneg (fun m _ => mul_nonneg (hnu m) (h.2.1 m y))
  have q5 : ∑ y, idxFree nu g y = 1 - ∑ i : Prod M (H → Bool), idxMass nu x i := by
    rw [index_total]
    have s1 : ∑ y, idxFree nu g y = ∑ y : Y, ∑ m : M, nu m * g m y := rfl
    have s2 : ∑ y : Y, ∑ m : M, nu m * g m y = ∑ m : M, ∑ y : Y, nu m * g m y := by
      rw [Finset.sum_comm]
    have s3 : ∑ m : M, ∑ y : Y, nu m * g m y =
        ∑ m : M, (nu m - nu m * ∑ f : H → Bool, x m f) :=
      Finset.sum_congr rfl (fun m _ => by
        rw [← Finset.mul_sum, h.2.2.1 m, mul_sub, mul_one])
    have s4 : ∑ m : M, (nu m - nu m * ∑ f : H → Bool, x m f) =
        (∑ m : M, nu m) - ∑ m : M, nu m * ∑ f : H → Bool, x m f := by
      rw [Finset.sum_sub_distrib]
    have s5 : (∑ m : M, nu m) - ∑ m : M, nu m * ∑ f : H → Bool, x m f =
        1 - ∑ m : M, nu m * ∑ f : H → Bool, x m f := by rw [nu1]
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
  have q6 : F.Ceiling (fun y => idxFree nu g y +
      paid F.law (idxMass nu x) idxAsk (idxDec (F.dec 1) x e) y) :=
    F.ceiling_congr (condSuccess (prodLaw nu F.law) g e) _ same
      ((F.prod_ceiling nu nu1 (condSuccess (prodLaw nu F.law) g e)).mp h.2.2.2.2.1)
  have q7 : ∀ y : Y, val ≤ idxFree nu g y +
      paid F.law (idxMass nu x) idxAsk (idxDec (F.dec 1) x e) y :=
    fun y => le_trans (h.2.2.2.2.2 y) (le_of_eq (same y))
  exact And.intro q1 (And.intro q2 (And.intro q3 (And.intro q4 (And.intro q5
    (And.intro q6 q7)))))

/-! From indexed plans to conditional masses. Coincident questions are merged and the same
    masses are used at every free symbol. -/

noncomputable def aggMass {I M H : Type} [Fintype I] [Fintype H] (w : I → ℝ)
    (ask : I → H → Bool) (_m : M) (f : H → Bool) : ℝ :=
  ∑ i, (if ask i = f then w i else 0)

noncomputable def aggDec {I Y M H : Type} [Fintype I] [Fintype H] (w : I → ℝ)
    (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (_m : M) (f : H → Bool) (k : Bool)
    (y : Y) : ℝ :=
  ∑ i, (if ask i = f then w i * d i k y else 0)

theorem agg_swap {I H : Type} [Fintype I] [Fintype H] [DecidableEq H] (ask : I → H → Bool)
    (G : I → (H → Bool) → ℝ) :
    ∑ f : H → Bool, ∑ i : I, (if ask i = f then G i f else 0) = ∑ i : I, G i (ask i) := by
  have single : ∀ i : I, ∑ f : H → Bool, (if ask i = f then G i f else 0) = G i (ask i) := by
    intro i
    have turn : ∀ f : H → Bool, (if ask i = f then G i f else 0) =
        (if f = ask i then G i (ask i) else 0) := by
      intro f
      exact Or.elim (Classical.em (ask i = f))
        (fun hf => by
          have hg : f = ask i := hf.symm
          rw [if_pos hf, if_pos hg, hf])
        (fun hf => by
          have hg : ¬(f = ask i) := fun q => hf q.symm
          rw [if_neg hf, if_neg hg])
    have s1 : ∑ f : H → Bool, (if ask i = f then G i f else 0) =
        ∑ f : H → Bool, (if f = ask i then G i (ask i) else 0) :=
      Finset.sum_congr rfl (fun f _ => turn f)
    have s2 : ∑ f : H → Bool, (if f = ask i then G i (ask i) else 0) = G i (ask i) :=
      indicator_sum (ask i) (G i (ask i))
    exact s1.trans s2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => single i)

theorem agg_total {I M H : Type} [Fintype I] [Fintype H] [DecidableEq H] (w : I → ℝ)
    (ask : I → H → Bool) (m : M) :
    ∑ f : H → Bool, aggMass w ask m f = ∑ i, w i :=
  agg_swap ask (fun i _ => w i)

theorem agg_act {I Y M H : Type} [Fintype I] [Fintype H] [DecidableEq H] (w : I → ℝ)
    (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (m : M) (y : Y) (h : H) :
    ∑ f : H → Bool, aggDec w ask d m f (f h) y = ∑ i, w i * d i (ask i h) y :=
  agg_swap ask (fun i f => w i * d i (f h) y)

theorem agg_mono {I M H : Type} [Fintype I] [Fintype H] (x w : I → ℝ) (ask : I → H → Bool)
    (hxw : ∀ i, x i ≤ w i) (m : M) (f : H → Bool) :
    aggMass x ask m f ≤ aggMass w ask m f := by
  unfold aggMass
  exact Finset.sum_le_sum (fun i _ => ite_zero_mono (ask i = f) (x i) (w i) (hxw i))

theorem agg_dec_sum {I Y M H : Type} [Fintype I] [Fintype Y] [Fintype H] (w : I → ℝ)
    (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (hd : ∀ i, IsDecoder (d i)) (m : M)
    (f : H → Bool) (k : Bool) :
    ∑ y, aggDec w ask d m f k y = aggMass w ask m f := by
  have point : ∀ i : I, ∑ y : Y, (if ask i = f then w i * d i k y else 0) =
      (if ask i = f then w i else 0) := by
    intro i
    exact Or.elim (Classical.em (ask i = f))
      (fun hf => by
        have s1 : ∑ y : Y, (if ask i = f then w i * d i k y else 0) =
            ∑ y : Y, w i * d i k y :=
          Finset.sum_congr rfl (fun y _ => by rw [if_pos hf])
        have s2 : ∑ y : Y, w i * d i k y = w i := by
          rw [← Finset.mul_sum, (hd i).2 k, mul_one]
        have s3 : w i = (if ask i = f then w i else 0) := by rw [if_pos hf]
        exact s1.trans (s2.trans s3))
      (fun hf => by
        have s1 : ∑ y : Y, (if ask i = f then w i * d i k y else 0) =
            ∑ _y : Y, (0 : ℝ) :=
          Finset.sum_congr rfl (fun y _ => by rw [if_neg hf])
        have s2 : ∑ _y : Y, (0 : ℝ) = 0 := by simp
        have s3 : (0 : ℝ) = (if ask i = f then w i else 0) := by rw [if_neg hf]
        exact s1.trans (s2.trans s3))
  have key : ∑ y : Y, ∑ i : I, (if ask i = f then w i * d i k y else 0) =
      ∑ i : I, (if ask i = f then w i else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => point i)
  exact key

theorem agg_masses {I Y M H : Type} [Fintype I] [Fintype Y] [Fintype H] (w : I → ℝ)
    (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, IsDecoder (d i)) :
    Masses (aggMass w ask : M → (H → Bool) → ℝ)
      (aggDec w ask d : M → (H → Bool) → Bool → Y → ℝ) := by
  have a1 : ∀ (m : M) (f : H → Bool), 0 ≤ aggMass w ask m f := by
    intro m f
    unfold aggMass
    exact Finset.sum_nonneg (fun i _ => ite_zero_nonneg (ask i = f) (w i) (hw i))
  have a2 : ∀ (m : M) (f : H → Bool) (k : Bool) (y : Y), 0 ≤ aggDec w ask d m f k y := by
    intro m f k y
    unfold aggDec
    exact Finset.sum_nonneg (fun i _ => ite_zero_nonneg (ask i = f) (w i * d i k y)
      (mul_nonneg (hw i) ((hd i).1 k y)))
  have a3 : ∀ (m : M) (f : H → Bool) (k : Bool),
      ∑ y, aggDec w ask d m f k y = aggMass w ask m f :=
    fun m f k => agg_dec_sum w ask d hd m f k
  exact And.intro a1 (And.intro a2 a3)

theorem agg_paid {I Y M H : Type} [Fintype I] [Fintype H] [DecidableEq H] (L : Y → H → ℝ)
    (w : I → ℝ) (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (m : M) (y : Y) :
    ∑ h : H, L y h * ∑ f : H → Bool, aggDec w ask d m f (f h) y = paid L w ask d y := by
  have s1 : ∑ h : H, L y h * ∑ f : H → Bool, aggDec w ask d m f (f h) y =
      ∑ h : H, ∑ i : I, w i * (L y h * d i (ask i h) y) :=
    Finset.sum_congr rfl (fun h _ => by
      rw [agg_act w ask d m y h, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _))
  have s2 : ∑ h : H, ∑ i : I, w i * (L y h * d i (ask i h) y) =
      ∑ i : I, ∑ h : H, w i * (L y h * d i (ask i h) y) := by rw [Finset.sum_comm]
  have s3 : ∑ i : I, ∑ h : H, w i * (L y h * d i (ask i h) y) =
      ∑ i : I, w i * cellSuccess L (ask i) (d i) y :=
    Finset.sum_congr rfl (fun i _ => by
      have key : ∑ h : H, w i * (L y h * d i (ask i h) y) =
          w i * ∑ h : H, L y h * d i (ask i h) y := by
        rw [Finset.mul_sum]
      exact key)
  have s4 : ∑ i : I, w i * cellSuccess L (ask i) (d i) y = paid L w ask d y := rfl
  exact s1.trans (s2.trans (s3.trans s4))

theorem agg_success {I Y M H : Type} [Fintype I] [Fintype M] [Fintype H] [DecidableEq H]
    (nu : M → ℝ) (nu1 : ∑ m, nu m = 1) (L : Y → H → ℝ) (w : I → ℝ) (ask : I → H → Bool)
    (d : I → Bool → Y → ℝ) (free : Y → ℝ) (y : Y) (hL : ∑ h, L y h = 1) :
    condSuccess (prodLaw nu L) (constFree free) (aggDec w ask d) y =
      free y + paid L w ask d y := by
  have a : ∑ m : M, nu m * free y = free y := weight_const nu nu1 (free y)
  have b : ∑ m : M, nu m * ∑ h : H, L y h * ∑ f : H → Bool, aggDec w ask d m f (f h) y =
      paid L w ask d y := by
    have s1 : ∑ m : M, nu m * ∑ h : H, L y h * ∑ f : H → Bool, aggDec w ask d m f (f h) y =
        ∑ m : M, nu m * paid L w ask d y :=
      Finset.sum_congr rfl (fun m _ => by rw [agg_paid L w ask d m y])
    have s2 : ∑ m : M, nu m * paid L w ask d y = paid L w ask d y :=
      weight_const nu nu1 (paid L w ask d y)
    exact s1.trans s2
  have s1 : condSuccess (prodLaw nu L) (constFree free) (aggDec w ask d) y =
      (∑ m : M, nu m * free y) +
        ∑ m : M, nu m * ∑ h : H, L y h * ∑ f : H → Bool, aggDec w ask d m f (f h) y :=
    prod_success nu L (constFree free) (aggDec w ask d) y hL
  have s2 : (∑ m : M, nu m * free y) +
        ∑ m : M, nu m * ∑ h : H, L y h * ∑ f : H → Bool, aggDec w ask d m f (f h) y =
      free y + paid L w ask d y := by rw [a, b]
  exact s1.trans s2

theorem Source.cond_of_full {I Y M H : Type} [Fintype I] [Fintype Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (nu1 : ∑ m, nu m = 1) (w : I → ℝ)
    (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (val : ℝ) (h : F.FullOK w ask d val) :
    CondFull (prodLaw nu F.law) (aggMass w ask) (aggDec w ask d) val := by
  have same : ∀ y : Y, condSuccess (prodLaw nu F.law) noFree (aggDec w ask d) y =
      paid F.law w ask d y := by
    intro y
    have s0 : condSuccess (prodLaw nu F.law) noFree (aggDec w ask d) y =
        0 + paid F.law w ask d y :=
      agg_success nu nu1 F.law w ask d (fun _ => 0) y (F.law_sum y)
    rw [s0, zero_add]
  have mass : Masses (aggMass w ask : M → (H → Bool) → ℝ)
      (aggDec w ask d : M → (H → Bool) → Bool → Y → ℝ) :=
    agg_masses w ask d h.1 h.2.2.1
  have total : ∀ m : M, ∑ f : H → Bool, aggMass w ask m f = 1 := by
    intro m
    rw [agg_total]
    exact h.2.1
  have ceil : CondCeiling (prodLaw nu F.law)
      (condSuccess (prodLaw nu F.law) noFree (aggDec w ask d)) :=
    (F.prod_ceiling nu nu1 (condSuccess (prodLaw nu F.law) noFree (aggDec w ask d))).mpr
      (F.ceiling_congr (paid F.law w ask d) _ (fun y => (same y).symm) h.2.2.2.1)
  have vals : ∀ y : Y, val ≤ condSuccess (prodLaw nu F.law) noFree (aggDec w ask d) y :=
    fun y => le_trans (h.2.2.2.2 y) (le_of_eq (same y).symm)
  exact And.intro mass (And.intro total (And.intro ceil vals))

theorem Source.cond_of_half {I Y M H : Type} [Fintype I] [Fintype Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (nu1 : ∑ m, nu m = 1) (x : I → ℝ)
    (ask : I → H → Bool) (d : I → Bool → Y → ℝ) (free : Y → ℝ) (val : ℝ)
    (h : F.HalfOK x ask d free val) :
    CondHalf (prodLaw nu F.law) (aggMass x ask) (aggDec x ask d) (constFree free) val := by
  have same : ∀ y : Y, condSuccess (prodLaw nu F.law) (constFree free) (aggDec x ask d) y =
      free y + paid F.law x ask d y :=
    fun y => agg_success nu nu1 F.law x ask d free y (F.law_sum y)
  have mass : Masses (aggMass x ask : M → (H → Bool) → ℝ)
      (aggDec x ask d : M → (H → Bool) → Bool → Y → ℝ) :=
    agg_masses x ask d h.1 h.2.2.1
  have free0 : ∀ (m : M) (y : Y), 0 ≤ constFree free m y := fun _ y => h.2.2.2.1 y
  have free1 : ∀ m : M, ∑ y, constFree free m y = 1 - ∑ f : H → Bool, aggMass x ask m f := by
    intro m
    rw [agg_total]
    exact h.2.2.2.2.1
  have spent : ∑ m : M, nu m * ∑ f : H → Bool, aggMass x ask m f ≤ 1 / 2 := by
    have s1 : ∑ m : M, nu m * ∑ f : H → Bool, aggMass x ask m f = ∑ m : M, nu m * ∑ i, x i :=
      Finset.sum_congr rfl (fun m _ => by rw [agg_total])
    have s2 : ∑ m : M, nu m * ∑ i, x i = ∑ i, x i := weight_const nu nu1 (∑ i, x i)
    have s3 : ∑ i, x i ≤ 1 / 2 := h.2.1
    exact le_trans (le_of_eq (s1.trans s2)) s3
  have cost : (∑ y, pairMean (prodLaw nu F.law y)
      (fun m _ => ∑ f : H → Bool, aggMass x ask m f)) ≤ (Fintype.card Y : ℝ) * (1 / 2) :=
    (F.prod_budget nu (fun m => ∑ f : H → Bool, aggMass x ask m f)).mpr spent
  have ceil : CondCeiling (prodLaw nu F.law)
      (condSuccess (prodLaw nu F.law) (constFree free) (aggDec x ask d)) :=
    (F.prod_ceiling nu nu1
      (condSuccess (prodLaw nu F.law) (constFree free) (aggDec x ask d))).mpr
      (F.ceiling_congr (fun y => free y + paid F.law x ask d y) _ (fun y => (same y).symm)
        h.2.2.2.2.2.1)
  have vals : ∀ y : Y,
      val ≤ condSuccess (prodLaw nu F.law) (constFree free) (aggDec x ask d) y :=
    fun y => le_trans (h.2.2.2.2.2.2 y) (le_of_eq (same y).symm)
  exact And.intro mass (And.intro free0 (And.intro free1 (And.intro cost
    (And.intro ceil vals))))

/-! Equality of the conditional and indexed feasible sets on the interior family. -/

theorem Source.full_intro {I Y H : Type} [inst : Fintype I] [Fintype Y] [Fintype H]
    [DecidableEq H] (F : Source Y H) (w : I → ℝ) (ask : I → H → Bool)
    (d : I → Bool → Y → ℝ) (val : ℝ) (h : F.FullOK w ask d val) : F.FullFeasible val := by
  unfold Source.FullFeasible
  exact Exists.intro I (Exists.intro inst (Exists.intro w (Exists.intro ask
    (Exists.intro d h))))

theorem Source.joint_intro {I Y H : Type} [inst : Fintype I] [Fintype Y] [Fintype H]
    [DecidableEq H] (F : Source Y H) (x : I → ℝ) (ask : I → H → Bool)
    (d : I → Bool → Y → ℝ) (free : Y → ℝ) (val : ℝ) (h : F.HalfOK x ask d free val) :
    F.JointFeasible val := by
  unfold Source.JointFeasible
  exact Exists.intro I (Exists.intro inst (Exists.intro x (Exists.intro ask
    (Exists.intro d (Exists.intro free h)))))

theorem Source.refit_intro {I Y H : Type} [inst : Fintype I] [Fintype Y] [Fintype H]
    [DecidableEq H] (F : Source Y H) (w : I → ℝ) (ask : I → H → Bool)
    (full : I → Bool → Y → ℝ) (x : I → ℝ) (d : I → Bool → Y → ℝ) (free : Y → ℝ)
    (slack val : ℝ) (h1 : F.FullOK w ask full (F.T - slack)) (h2 : ∀ i, x i ≤ w i)
    (h3 : F.HalfOK x ask d free val) : F.RefitFeasible slack val := by
  unfold Source.RefitFeasible
  exact Exists.intro I (Exists.intro inst (Exists.intro w (Exists.intro ask
    (Exists.intro full (Exists.intro x (Exists.intro d (Exists.intro free
      (And.intro h1 (And.intro h2 h3)))))))))

theorem Source.full_iff {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (val : ℝ) :
    CondFullFeasible (prodLaw nu F.law) val ↔ F.FullFeasible val := by
  have fwd : CondFullFeasible (prodLaw nu F.law) val → F.FullFeasible val := by
    intro h
    unfold CondFullFeasible at h
    refine Exists.elim h (fun w h1 => ?_)
    refine Exists.elim h1 (fun e h2 => ?_)
    exact F.full_intro (idxMass nu w) idxAsk (idxDec (F.dec 1) w e) val
      (F.full_of_cond nu hnu nu1 w e val h2)
  have bwd : F.FullFeasible val → CondFullFeasible (prodLaw nu F.law) val := by
    intro h
    unfold Source.FullFeasible at h
    unfold CondFullFeasible
    refine Exists.elim h (fun (I : Type) h1 => ?_)
    refine Exists.elim h1 (fun (inst : Fintype I) h2 => ?_)
    refine Exists.elim h2 (fun w h3 => ?_)
    refine Exists.elim h3 (fun ask h4 => ?_)
    refine Exists.elim h4 (fun d h5 => ?_)
    exact Exists.intro (aggMass w ask) (Exists.intro (aggDec w ask d)
      (F.cond_of_full nu nu1 w ask d val h5))
  exact Iff.intro fwd bwd

theorem Source.joint_iff {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (val : ℝ) :
    CondJointFeasible (prodLaw nu F.law) val ↔ F.JointFeasible val := by
  have fwd : CondJointFeasible (prodLaw nu F.law) val → F.JointFeasible val := by
    intro h
    unfold CondJointFeasible at h
    refine Exists.elim h (fun x h1 => ?_)
    refine Exists.elim h1 (fun e h2 => ?_)
    refine Exists.elim h2 (fun g h3 => ?_)
    exact F.joint_intro (idxMass nu x) idxAsk (idxDec (F.dec 1) x e) (idxFree nu g) val
      (F.half_of_cond nu hnu nu1 x e g val h3)
  have bwd : F.JointFeasible val → CondJointFeasible (prodLaw nu F.law) val := by
    intro h
    unfold Source.JointFeasible at h
    unfold CondJointFeasible
    refine Exists.elim h (fun (I : Type) h1 => ?_)
    refine Exists.elim h1 (fun (inst : Fintype I) h2 => ?_)
    refine Exists.elim h2 (fun x h3 => ?_)
    refine Exists.elim h3 (fun ask h4 => ?_)
    refine Exists.elim h4 (fun d h5 => ?_)
    refine Exists.elim h5 (fun free h6 => ?_)
    exact Exists.intro (aggMass x ask) (Exists.intro (aggDec x ask d)
      (Exists.intro (constFree free) (F.cond_of_half nu nu1 x ask d free val h6)))
  exact Iff.intro fwd bwd

theorem Source.cond_full_set {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) : condFullSet (prodLaw nu F.law) = F.fullSet := by
  have same : (fun val : ℝ => CondFullFeasible (prodLaw nu F.law) val) =
      (fun val : ℝ => F.FullFeasible val) :=
    funext (fun val => propext (F.full_iff nu hnu nu1 val))
  exact congrArg (fun q : ℝ → Prop => Set.ofPred q) same

theorem Source.cond_joint_set {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) : condJointSet (prodLaw nu F.law) = F.jointSet := by
  have same : (fun val : ℝ => CondJointFeasible (prodLaw nu F.law) val) =
      (fun val : ℝ => F.JointFeasible val) :=
    funext (fun val => propext (F.joint_iff nu hnu nu1 val))
  exact congrArg (fun q : ℝ → Prop => Set.ofPred q) same

/-- The conditional full-review optimum equals T. -/
theorem Source.cond_full_value {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M]
    [Fintype H] [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) : sSup (condFullSet (prodLaw nu F.law)) = F.T := by
  rw [F.cond_full_set nu hnu nu1]
  exact F.full_greatest.csSup_eq

theorem Source.refit_iff {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (slack val : ℝ) :
    CondRefitFeasible (prodLaw nu F.law) slack val ↔ F.RefitFeasible slack val := by
  have hT := F.cond_full_value nu hnu nu1
  have fwd : CondRefitFeasible (prodLaw nu F.law) slack val → F.RefitFeasible slack val := by
    intro h
    unfold CondRefitFeasible at h
    refine Exists.elim h (fun w h1 => ?_)
    refine Exists.elim h1 (fun full h2 => ?_)
    refine Exists.elim h2 (fun x h3 => ?_)
    refine Exists.elim h3 (fun e h4 => ?_)
    refine Exists.elim h4 (fun g h5 => ?_)
    have top := h5.1
    rw [hT] at top
    have thin : ∀ i : Prod M (H → Bool), idxMass nu x i ≤ idxMass nu w i := by
      intro i
      have key : nu i.1 * x i.1 i.2 ≤ nu i.1 * w i.1 i.2 :=
        mul_le_mul_of_nonneg_left (h5.2.1 i.1 i.2) (hnu i.1)
      exact key
    exact F.refit_intro (idxMass nu w) idxAsk (idxDec (F.dec 1) w full) (idxMass nu x)
      (idxDec (F.dec 1) x e) (idxFree nu g) slack val
      (F.full_of_cond nu hnu nu1 w full (F.T - slack) top) thin
      (F.half_of_cond nu hnu nu1 x e g val h5.2.2)
  have bwd : F.RefitFeasible slack val → CondRefitFeasible (prodLaw nu F.law) slack val := by
    intro h
    unfold Source.RefitFeasible at h
    unfold CondRefitFeasible
    refine Exists.elim h (fun (I : Type) h1 => ?_)
    refine Exists.elim h1 (fun (inst : Fintype I) h2 => ?_)
    refine Exists.elim h2 (fun w h3 => ?_)
    refine Exists.elim h3 (fun ask h4 => ?_)
    refine Exists.elim h4 (fun full h5 => ?_)
    refine Exists.elim h5 (fun x h6 => ?_)
    refine Exists.elim h6 (fun d h7 => ?_)
    refine Exists.elim h7 (fun free h8 => ?_)
    have top : CondFull (prodLaw nu F.law) (aggMass w ask) (aggDec w ask full)
        (sSup (condFullSet (prodLaw nu F.law)) - slack) := by
      rw [hT]
      exact F.cond_of_full nu nu1 w ask full (F.T - slack) h8.1
    have thin : ∀ (m : M) (f : H → Bool), aggMass x ask m f ≤ aggMass w ask m f :=
      fun m f => agg_mono x w ask h8.2.1 m f
    exact Exists.intro (aggMass w ask) (Exists.intro (aggDec w ask full)
      (Exists.intro (aggMass x ask) (Exists.intro (aggDec x ask d)
        (Exists.intro (constFree free) (And.intro top (And.intro thin
          (F.cond_of_half nu nu1 x ask d free val h8.2.2)))))))
  exact Iff.intro fwd bwd

theorem Source.cond_refit_set {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (slack : ℝ) :
    condRefitSet (prodLaw nu F.law) slack = F.refitSet slack := by
  have same : (fun val : ℝ => CondRefitFeasible (prodLaw nu F.law) slack val) =
      (fun val : ℝ => F.RefitFeasible slack val) :=
    funext (fun val => propext (F.refit_iff nu hnu nu1 slack val))
  exact congrArg (fun q : ℝ → Prop => Set.ofPred q) same

/-- The gap of the conditional model on pairs equals the gap of the indexed-plan model. -/
theorem Source.cond_gap_eq {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (slack : ℝ) :
    condGap (prodLaw nu F.law) slack = F.gap slack := by
  unfold condGap Source.gap
  rw [F.cond_joint_set nu hnu nu1, F.cond_refit_set nu hnu nu1 slack]

/-- Exact conditional population gap away from the tie. -/
theorem Source.cond_exact_gap {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (slack : ℝ) (hslack : 0 ≤ slack) (hz : 0 < F.z) :
    condGap (prodLaw nu F.law) slack =
      F.u / 2 * Inv.inv (F.r + F.s) * max 0 (1 - 2 * (slack * Inv.inv F.D)) := by
  rw [F.cond_gap_eq nu hnu nu1 slack]
  exact F.exact_gap slack hslack hz

/-- The conditional population gap vanishes at the tie. -/
theorem Source.cond_gap_tie {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (slack : ℝ) (hslack : 0 ≤ slack) (hz : F.z = 0) :
    condGap (prodLaw nu F.law) slack = 0 := by
  rw [F.cond_gap_eq nu hnu nu1 slack]
  exact F.gap_at_tie slack hslack hz

/-! The experiment with n independent pairs per class. -/

def pairEquiv (I M H : Type) : Equiv (Prod (I → M) (I → H)) (I → Prod M H) :=
  Equiv.mk (fun (u : Prod (I → M) (I → H)) (i : I) => Prod.mk (u.1 i) (u.2 i))
    (fun (x : I → Prod M H) => Prod.mk (fun i => (x i).1) (fun i => (x i).2))
    (fun _ => rfl) (fun _ => rfl)

theorem sum_pairs {I M H : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype H]
    (G : (I → Prod M H) → ℝ) :
    ∑ z : I → Prod M H, G z =
      ∑ u : I → M, ∑ x : I → H, G (fun i => Prod.mk (u i) (x i)) := by
  have a : ∑ s : Prod (I → M) (I → H), G (fun i => Prod.mk (s.1 i) (s.2 i)) =
      ∑ z : I → Prod M H, G z := by
    first
    | exact Equiv.sum_comp (pairEquiv I M H) G
    | exact Fintype.sum_equiv (pairEquiv I M H) _ _ (fun _ => rfl)
  have b : ∑ s : Prod (I → M) (I → H), G (fun i => Prod.mk (s.1 i) (s.2 i)) =
      ∑ u : I → M, ∑ x : I → H, G (fun i => Prod.mk (u i) (x i)) :=
    sum_pair_index (fun (u : I → M) (x : I → H) => G (fun i => Prod.mk (u i) (x i)))
  exact a.symm.trans b

theorem pair_risk {I M H : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype H]
    (nu : M → ℝ) (L : I → H → ℝ) (est : (I → Prod M H) → ℝ) (t : ℝ) :
    risk (fun (i : I) (o : Prod M H) => nu o.1 * L i o.2) est t =
      auxRisk (sampleWeight (fun (_ : I) => nu)) L
        (fun u x => est (fun i => Prod.mk (u i) (x i))) t := by
  have s1 : risk (fun (i : I) (o : Prod M H) => nu o.1 * L i o.2) est t =
      ∑ z : I → Prod M H,
        sampleWeight (fun (i : I) (o : Prod M H) => nu o.1 * L i o.2) z *
          abs (est z - t) := rfl
  have s2 : ∑ z : I → Prod M H,
        sampleWeight (fun (i : I) (o : Prod M H) => nu o.1 * L i o.2) z *
          abs (est z - t) =
      ∑ u : I → M, ∑ x : I → H,
        sampleWeight (fun (i : I) (o : Prod M H) => nu o.1 * L i o.2)
          (fun i => Prod.mk (u i) (x i)) *
          abs (est (fun i => Prod.mk (u i) (x i)) - t) :=
    sum_pairs (fun z => sampleWeight (fun (i : I) (o : Prod M H) => nu o.1 * L i o.2) z *
      abs (est z - t))
  have s3 : ∑ u : I → M, ∑ x : I → H,
        sampleWeight (fun (i : I) (o : Prod M H) => nu o.1 * L i o.2)
          (fun i => Prod.mk (u i) (x i)) *
          abs (est (fun i => Prod.mk (u i) (x i)) - t) =
      ∑ u : I → M, sampleWeight (fun (_ : I) => nu) u *
        ∑ x : I → H, sampleWeight L x * abs (est (fun i => Prod.mk (u i) (x i)) - t) :=
    Finset.sum_congr rfl (fun u _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [joint_weight nu L u x]
      exact mul_assoc _ _ _)
  have s4 : ∑ u : I → M, sampleWeight (fun (_ : I) => nu) u *
        ∑ x : I → H, sampleWeight L x * abs (est (fun i => Prod.mk (u i) (x i)) - t) =
      auxRisk (sampleWeight (fun (_ : I) => nu)) L
        (fun u x => est (fun i => Prod.mk (u i) (x i))) t := rfl
  exact s1.trans (s2.trans (s3.trans s4))

/-- Expected absolute error for the conditional population gap when an estimator sees n
    independent pairs from every class law, independently across classes. -/
noncomputable def condRisk {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (n : ℕ) (slack : ℝ)
    (est : (Prod Y (Fin n) → Prod M H) → ℝ) : ℝ :=
  risk (fun (i : Prod Y (Fin n)) (o : Prod M H) => P i.1 o.1 o.2) est (condGap P slack)

theorem Source.cond_risk_eq {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (n : ℕ) (slack : ℝ) (est : (Prod Y (Fin n) → Prod M H) → ℝ) :
    condRisk (prodLaw nu F.law) n slack est =
      F.pairRisk nu n slack (fun u x => est (fun i => Prod.mk (u i) (x i))) := by
  have same := F.cond_gap_eq nu hnu nu1 slack
  have key : risk (fun (i : Prod Y (Fin n)) (o : Prod M H) => nu o.1 * F.law i.1 o.2) est
        (condGap (prodLaw nu F.law) slack) =
      auxRisk (sampleWeight (fun (_ : Prod Y (Fin n)) => nu))
        (fun (i : Prod Y (Fin n)) => F.law i.1)
        (fun u x => est (fun i => Prod.mk (u i) (x i))) (F.gap slack) := by
    rw [same]
    exact pair_risk nu (fun (i : Prod Y (Fin n)) => F.law i.1) est (F.gap slack)
  exact key

noncomputable def unif (M : Type) [Fintype M] (_m : M) : ℝ := Inv.inv (Fintype.card M : ℝ)

theorem unif_pos (M : Type) [Fintype M] (frees : 1 ≤ Fintype.card M) (m : M) :
    0 < unif M m := by
  have h1 : (1 : ℝ) ≤ (Fintype.card M : ℝ) := one_le_cast _ frees
  have h0 : 0 < (Fintype.card M : ℝ) := by linarith
  have key : 0 < Inv.inv (Fintype.card M : ℝ) := inv_pos.mpr h0
  exact key

theorem unif_sum (M : Type) [Fintype M] (frees : 1 ≤ Fintype.card M) :
    ∑ m, unif M m = 1 := by
  have h1 : (1 : ℝ) ≤ (Fintype.card M : ℝ) := one_le_cast _ frees
  have h0 : (Fintype.card M : ℝ) ≠ 0 := by
    intro h
    linarith
  have key : ∑ _m : M, Inv.inv (Fintype.card M : ℝ) = 1 := by
    first
    | (rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact inv_right_one _ h0)
    | simp [h0]
  exact key

/-- Lower bound for the conditional population gap from n independent pairs per class. Both
    families of class laws are fixed before the estimator and every joint probability of a free
    symbol and a response is at least eta. The constants do not depend on n, on the slack or on
    the estimator. -/
theorem cond_minimax_lower {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (labels : 2 ≤ Fintype.card Y)
    (frees : 1 ≤ Fintype.card M) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (amp : ℝ) => Exists fun (slack0 : ℝ) => Exists fun (eta : ℝ) =>
      0 < amp ∧ 0 < slack0 ∧ 0 < eta ∧
      ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → (n : ℝ) ≤ root * root →
        0 ≤ slack → slack ≤ slack0 →
        Exists fun (P0 : Y → M → H → ℝ) => Exists fun (P1 : Y → M → H → ℝ) =>
          IsLaw P0 ∧ IsLaw P1 ∧ (∀ (y : Y) (m : M) (h : H), eta ≤ P0 y m h) ∧
          (∀ (y : Y) (m : M) (h : H), eta ≤ P1 y m h) ∧
          ∀ est : (Prod Y (Fin n) → Prod M H) → ℝ,
            amp * rate slack root ≤
              max (condRisk P0 n slack est) (condRisk P1 n slack est) := by
  have c1 : (1 : ℝ) ≤ (Fintype.card M : ℝ) := one_le_cast _ frees
  have cpos : 0 < (Fintype.card M : ℝ) := by linarith
  have ipos : 0 < Inv.inv (Fintype.card M : ℝ) := inv_pos.mpr cpos
  have hnu : ∀ m : M, 0 ≤ unif M m := fun m => le_of_lt (unif_pos M frees m)
  have tot : ∑ m, unif M m = 1 := unif_sum M frees
  have base := minimax_lower_free labels a b c ab ac bc (unif M) hnu tot
  refine Exists.elim base (fun amp h1 => ?_)
  refine Exists.elim h1 (fun slack0 h2 => ?_)
  refine Exists.elim h2 (fun eta h3 => ?_)
  refine Exists.intro amp (Exists.intro slack0
    (Exists.intro (Inv.inv (Fintype.card M : ℝ) * eta) ?_))
  refine And.intro h3.1 (And.intro h3.2.1 (And.intro (mul_pos ipos h3.2.2.1) ?_))
  intro n root slack hn hr hroot hs0 hs1
  have chosen := h3.2.2.2 n root slack hn hr hroot hs0 hs1
  refine Exists.elim chosen (fun F0 k0 => ?_)
  refine Exists.elim k0 (fun F1 k1 => ?_)
  have low : ∀ F : Source Y H, (∀ (y : Y) (h : H), eta ≤ F.law y h) →
      ∀ (y : Y) (m : M) (h : H),
        Inv.inv (Fintype.card M : ℝ) * eta ≤ prodLaw (unif M) F.law y m h := by
    intro F hF y m h
    have key : Inv.inv (Fintype.card M : ℝ) * eta ≤ Inv.inv (Fintype.card M : ℝ) * F.law y h :=
      mul_le_mul_of_nonneg_left (hF y h) (le_of_lt ipos)
    exact key
  have good : ∀ F : Source Y H, IsLaw (prodLaw (unif M) F.law) := fun F =>
    prod_is_law (unif M) hnu tot F.law (fun y h => le_of_lt (F.law_pos y h)) F.law_sum
  refine Exists.intro (prodLaw (unif M) F0.law) (Exists.intro (prodLaw (unif M) F1.law) ?_)
  refine And.intro (good F0) (And.intro (good F1) (And.intro (low F0 k1.1)
    (And.intro (low F1 k1.2.1) ?_)))
  intro est
  rw [F0.cond_risk_eq (unif M) hnu tot n slack est, F1.cond_risk_eq (unif M) hnu tot n slack est]
  exact k1.2.2 (fun u x => est (fun i => Prod.mk (u i) (x i)))

/-- At exact full-review optimality the conditional gap has no uniformly consistent
    estimator from pairs. -/
theorem cond_zero_slack_lower {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (labels : 2 ≤ Fintype.card Y)
    (frees : 1 ≤ Fintype.card M) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (amp : ℝ) => 0 < amp ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ est : (Prod Y (Fin n) → Prod M H) → ℝ,
        Exists fun (P : Y → M → H → ℝ) => IsLaw P ∧ amp ≤ condRisk P n 0 est := by
  refine Exists.elim (cond_minimax_lower labels frees a b c ab ac bc) (fun amp h1 => ?_)
  refine Exists.elim h1 (fun slack0 h2 => ?_)
  refine Exists.elim h2 (fun eta h3 => ?_)
  refine Exists.intro amp (And.intro h3.1 ?_)
  intro n hn est
  have n1 : (1 : ℝ) ≤ (n : ℝ) := one_le_cast n hn
  have n0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have sq : (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by nlinarith [n1]
  have chosen := h3.2.2.2 n (n : ℝ) 0 hn n0 sq (le_refl 0) (le_of_lt h3.2.1)
  refine Exists.elim chosen (fun P0 k0 => ?_)
  refine Exists.elim k0 (fun P1 k1 => ?_)
  have bound := k1.2.2.2.2 est
  rw [rate_zero, mul_one] at bound
  exact Or.elim (le_max_iff.mp bound)
    (fun h => Exists.intro P0 (And.intro k1.1 h))
    (fun h => Exists.intro P1 (And.intro k1.2.1 h))

/-! Transport of a fixed policy between two arbitrary families of class laws. This is the first
    step of the upper bound. The distance is the total absolute difference over all classes. -/

noncomputable def lawDist {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H]
    (P Q : Y → M → H → ℝ) : ℝ :=
  ∑ y, ∑ m, ∑ h, abs (P y m h - Q y m h)

theorem lawDist_nonneg {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H]
    (P Q : Y → M → H → ℝ) : 0 ≤ lawDist P Q := by
  unfold lawDist
  exact Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun m _ =>
    Finset.sum_nonneg (fun h _ => abs_nonneg (P y m h - Q y m h))))

theorem lawDist_comm {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H]
    (P Q : Y → M → H → ℝ) : lawDist P Q = lawDist Q P := by
  unfold lawDist
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun m _ =>
    Finset.sum_congr rfl (fun h _ => abs_sub_comm (P y m h) (Q y m h))))

theorem mean_point (p q t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    p * t ≤ q * t + abs (p - q) := by
  have up : p - q ≤ abs (p - q) := le_abs_self (p - q)
  have a0 : 0 ≤ abs (p - q) := abs_nonneg (p - q)
  have s1 : (p - q) * t ≤ abs (p - q) * t := mul_le_mul_of_nonneg_right up t0
  have s2 : abs (p - q) * t ≤ abs (p - q) * 1 := mul_le_mul_of_nonneg_left t1 a0
  have s3 : (p - q) * t = p * t - q * t := sub_mul p q t
  linarith

/-- Expectations of a test function with values in the unit interval differ by at most the
    absolute difference of the two laws. -/
theorem mean_transport {M H : Type} [Fintype M] [Fintype H] (p q t : M → H → ℝ)
    (t0 : ∀ m h, 0 ≤ t m h) (t1 : ∀ m h, t m h ≤ 1) :
    pairMean p t ≤ pairMean q t + ∑ m, ∑ h, abs (p m h - q m h) := by
  have inner : ∀ m : M, ∑ h : H, p m h * t m h ≤
      (∑ h : H, q m h * t m h) + ∑ h : H, abs (p m h - q m h) := by
    intro m
    have s1 : ∑ h : H, p m h * t m h ≤
        ∑ h : H, (q m h * t m h + abs (p m h - q m h)) :=
      Finset.sum_le_sum (fun h _ =>
        mean_point (p m h) (q m h) (t m h) (t0 m h) (t1 m h))
    have s2 : ∑ h : H, (q m h * t m h + abs (p m h - q m h)) =
        (∑ h : H, q m h * t m h) + ∑ h : H, abs (p m h - q m h) := by
      rw [Finset.sum_add_distrib]
    exact le_trans s1 (le_of_eq s2)
  have s1 : pairMean p t = ∑ m : M, ∑ h : H, p m h * t m h := rfl
  have s2 : ∑ m : M, ∑ h : H, p m h * t m h ≤
      ∑ m : M, ((∑ h : H, q m h * t m h) + ∑ h : H, abs (p m h - q m h)) :=
    Finset.sum_le_sum (fun m _ => inner m)
  have s3 : ∑ m : M, ((∑ h : H, q m h * t m h) + ∑ h : H, abs (p m h - q m h)) =
      (∑ m : M, ∑ h : H, q m h * t m h) + ∑ m : M, ∑ h : H, abs (p m h - q m h) := by
    rw [Finset.sum_add_distrib]
  have s4 : (∑ m : M, ∑ h : H, q m h * t m h) + ∑ m : M, ∑ h : H, abs (p m h - q m h) =
      pairMean q t + ∑ m : M, ∑ h : H, abs (p m h - q m h) := rfl
  exact le_trans (le_of_eq s1) (le_trans s2 (le_of_eq (s3.trans s4)))

theorem total_transport {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H]
    (P Q t : Y → M → H → ℝ) (t0 : ∀ y m h, 0 ≤ t y m h) (t1 : ∀ y m h, t y m h ≤ 1) :
    (∑ y, pairMean (P y) (t y)) ≤ (∑ y, pairMean (Q y) (t y)) + lawDist P Q := by
  have s1 : ∑ y : Y, pairMean (P y) (t y) ≤
      ∑ y : Y, (pairMean (Q y) (t y) + ∑ m : M, ∑ h : H, abs (P y m h - Q y m h)) :=
    Finset.sum_le_sum (fun y _ => mean_transport (P y) (Q y) (t y) (t0 y) (t1 y))
  have s2 : ∑ y : Y, (pairMean (Q y) (t y) + ∑ m : M, ∑ h : H, abs (P y m h - Q y m h)) =
      (∑ y : Y, pairMean (Q y) (t y)) +
        ∑ y : Y, ∑ m : M, ∑ h : H, abs (P y m h - Q y m h) := by
    rw [Finset.sum_add_distrib]
  have s3 : (∑ y : Y, pairMean (Q y) (t y)) +
        ∑ y : Y, ∑ m : M, ∑ h : H, abs (P y m h - Q y m h) =
      (∑ y : Y, pairMean (Q y) (t y)) + lawDist P Q := rfl
  exact le_trans s1 (le_of_eq (s2.trans s3))

theorem act_nonneg {Y M H : Type} [Fintype H] [DecidableEq H] (g : M → Y → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (hg : ∀ m y, 0 ≤ g m y)
    (he : ∀ m f k y, 0 ≤ e m f k y) (y : Y) (m : M) (h : H) : 0 ≤ act g e y m h := by
  unfold act
  exact add_nonneg (hg m y) (Finset.sum_nonneg (fun f _ => he m f (f h) y))

/-- The output probability of any label under a feasible policy is at most one. -/
theorem act_le_one {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
    (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ)
    (mass : Masses x e) (hg : ∀ m y, 0 ≤ g m y)
    (hs : ∀ m, ∑ y, g m y = 1 - ∑ f : H → Bool, x m f) (y : Y) (m : M) (h : H) :
    act g e y m h ≤ 1 := by
  have unpaid : g m y ≤ ∑ t, g m t := coord_le_sum (g m) (hg m) y
  have bought : ∑ f : H → Bool, e m f (f h) y ≤ ∑ f : H → Bool, x m f :=
    Finset.sum_le_sum (fun f _ =>
      le_trans (coord_le_sum (e m f (f h)) (mass.2.1 m f (f h)) y)
        (le_of_eq (mass.2.2 m f (f h))))
  have total : ∑ t, g m t = 1 - ∑ f : H → Bool, x m f := hs m
  unfold act
  linarith

/-- Every class success of a fixed policy moves by at most the distance of the laws. -/
theorem success_transport {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (P Q : Y → M → H → ℝ) (x : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (mass : Masses x e)
    (hg : ∀ m y, 0 ≤ g m y) (hs : ∀ m, ∑ y, g m y = 1 - ∑ f : H → Bool, x m f) (y : Y) :
    condSuccess P g e y ≤ condSuccess Q g e y + lawDist P Q := by
  have step : condSuccess P g e y ≤
      condSuccess Q g e y + ∑ m : M, ∑ h : H, abs (P y m h - Q y m h) :=
    mean_transport (P y) (Q y) (act g e y)
      (fun m h => act_nonneg g e hg mass.2.1 y m h)
      (fun m h => act_le_one x e g mass hg hs y m h)
  have pos : ∀ t : Y, 0 ≤ ∑ m : M, ∑ h : H, abs (P t m h - Q t m h) := fun t =>
    Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun h _ =>
      abs_nonneg (P t m h - Q t m h)))
  have part0 := coord_le_sum (fun (t : Y) => ∑ m : M, ∑ h : H, abs (P t m h - Q t m h)) pos y
  have part : ∑ m : M, ∑ h : H, abs (P y m h - Q y m h) ≤ lawDist P Q := part0
  linarith

/-- The mean ceiling survives a change of law up to twice the distance, simultaneously for all
    free rules. One distance pays for the policy and one for the free Bayes value. -/
theorem ceiling_transport {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (P Q : Y → M → H → ℝ) (x : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (mass : Masses x e)
    (hg : ∀ m y, 0 ≤ g m y) (hs : ∀ m, ∑ y, g m y = 1 - ∑ f : H → Bool, x m f)
    (hc : CondCeiling P (condSuccess P g e)) (d : M → Y → ℝ) (hd : IsFree d) :
    (∑ y, pairMean (Q y) (fun m _ => d m y)) - (Fintype.card Y : ℝ) / 100 -
      2 * lawDist P Q ≤ ∑ y, condSuccess Q g e y := by
  have turn : lawDist Q P = lawDist P Q := lawDist_comm Q P
  have d1 : ∀ (m : M) (y : Y), d m y ≤ 1 := fun m y =>
    le_trans (coord_le_sum (d m) (hd.1 m) y) (le_of_eq (hd.2 m))
  have a1 : (∑ y, pairMean (Q y) (fun m _ => d m y)) ≤
      (∑ y, pairMean (P y) (fun m _ => d m y)) + lawDist Q P :=
    total_transport Q P (fun (y : Y) (m : M) (_ : H) => d m y)
      (fun y m _ => hd.1 m y) (fun y m _ => d1 m y)
  have a2 : (∑ y, pairMean (P y) (fun m _ => d m y)) - (Fintype.card Y : ℝ) / 100 ≤
      ∑ y, condSuccess P g e y := hc d hd
  have a3 : (∑ y, condSuccess P g e y) ≤ (∑ y, condSuccess Q g e y) + lawDist P Q :=
    total_transport P Q (act g e) (fun y m h => act_nonneg g e hg mass.2.1 y m h)
      (fun y m h => act_le_one x e g mass hg hs y m h)
  linarith

/-- Expected expenditure, summed over classes, moves by at most the distance of the laws. -/
theorem spend_transport {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P Q : Y → M → H → ℝ) (x : M → (H → Bool) → ℝ) (x0 : ∀ m f, 0 ≤ x m f)
    (x1 : ∀ m, ∑ f : H → Bool, x m f ≤ 1) :
    (∑ y, pairMean (Q y) (fun m _ => ∑ f : H → Bool, x m f)) ≤
      (∑ y, pairMean (P y) (fun m _ => ∑ f : H → Bool, x m f)) + lawDist P Q := by
  have x2 : ∀ m : M, 0 ≤ ∑ f : H → Bool, x m f := fun m =>
    Finset.sum_nonneg (fun f _ => x0 m f)
  rw [lawDist_comm P Q]
  exact total_transport Q P (fun (_ : Y) (m : M) (_ : H) => ∑ f : H → Bool, x m f)
    (fun _ m _ => x2 m) (fun _ m _ => x1 m)

/-! Feasible values are at most one for every family of class laws. -/

theorem mean_le_one {Y M H : Type} [Fintype M] [Fintype H] (P : Y → M → H → ℝ)
    (hP : IsLaw P) (y : Y) (t : M → H → ℝ) (t1 : ∀ m h, t m h ≤ 1) :
    pairMean (P y) t ≤ 1 := by
  have s1 : pairMean (P y) t = ∑ m : M, ∑ h : H, P y m h * t m h := rfl
  have s2 : ∑ m : M, ∑ h : H, P y m h * t m h ≤ ∑ m : M, ∑ h : H, P y m h :=
    Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun h _ =>
      le_trans (mul_le_mul_of_nonneg_left (t1 m h) (hP.1 y m h))
        (le_of_eq (mul_one (P y m h)))))
  have s3 : ∑ m : M, ∑ h : H, P y m h = 1 := hP.2 y
  exact le_trans (le_of_eq s1) (le_trans s2 (le_of_eq s3))

theorem success_le_one {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (x : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (mass : Masses x e)
    (hg : ∀ m y, 0 ≤ g m y) (hs : ∀ m, ∑ y, g m y = 1 - ∑ f : H → Bool, x m f) (y : Y) :
    condSuccess P g e y ≤ 1 :=
  mean_le_one P hP y (act g e y) (fun m h => act_le_one x e g mass hg hs y m h)

/-- A full lottery leaves no unpaid mass, so the transport lemmas apply with noFree. -/
theorem noFree_total {Y M H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (w : M → (H → Bool) → ℝ) (hw : ∀ m, ∑ f : H → Bool, w m f = 1) (m : M) :
    ∑ y : Y, noFree m y = 1 - ∑ f : H → Bool, w m f := by
  have z : ∑ y : Y, noFree m y = 0 := Finset.sum_eq_zero (fun _ _ => rfl)
  have one : ∑ f : H → Bool, w m f = 1 := hw m
  linarith

theorem cond_half_le_one {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (x : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (val : ℝ)
    (h : CondHalf P x e g val) (y : Y) : val ≤ 1 :=
  le_trans (h.2.2.2.2.2 y) (success_le_one P hP x e g h.1 h.2.1 h.2.2.1 y)

theorem cond_full_le_one {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (w : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (val : ℝ) (h : CondFull P w e val) (y : Y) :
    val ≤ 1 :=
  le_trans (h.2.2.2 y) (success_le_one P hP w e noFree h.1 (fun _ _ => le_refl (0 : ℝ))
    (fun m => noFree_total w h.2.1 m) y)

end RefitDetection

namespace RefitDetection

/-! Convex combinations of policies. All feasibility repairs in the upper bound mix two
    policies, so class success has to be affine in the unnormalized masses. -/

noncomputable def mixFree {Y M : Type} (a b : ℝ) (g1 g2 : M → Y → ℝ) (m : M) (y : Y) : ℝ :=
  a * g1 m y + b * g2 m y

noncomputable def mixDec {Y M H : Type} (a b : ℝ) (e1 e2 : M → (H → Bool) → Bool → Y → ℝ)
    (m : M) (f : H → Bool) (k : Bool) (y : Y) : ℝ :=
  a * e1 m f k y + b * e2 m f k y

/-- Expectation is linear in the test function. -/
theorem mean_combine {M H : Type} [Fintype M] [Fintype H] (p s t : M → H → ℝ) (a b : ℝ) :
    pairMean p (fun m h => a * s m h + b * t m h) = a * pairMean p s + b * pairMean p t := by
  have point : ∀ (m : M) (h : H), p m h * (a * s m h + b * t m h) =
      a * (p m h * s m h) + b * (p m h * t m h) := by
    intro m h
    rw [mul_add, mul_left_comm (p m h) a (s m h), mul_left_comm (p m h) b (t m h)]
  have inner : ∀ m : M, ∑ h, p m h * (a * s m h + b * t m h) =
      a * (∑ h, p m h * s m h) + b * (∑ h, p m h * t m h) := by
    intro m
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => point m h)
  have outer : ∑ m, ∑ h, p m h * (a * s m h + b * t m h) =
      a * (∑ m, ∑ h, p m h * s m h) + b * (∑ m, ∑ h, p m h * t m h) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => inner m)
  exact outer

/-- Output probabilities of a mixed policy are mixed output probabilities. -/
theorem act_mix {Y M H : Type} [Fintype H] [DecidableEq H] (a b : ℝ) (g1 g2 : M → Y → ℝ)
    (e1 e2 : M → (H → Bool) → Bool → Y → ℝ) (y : Y) (m : M) (h : H) :
    act (mixFree a b g1 g2) (mixDec a b e1 e2) y m h =
      a * act g1 e1 y m h + b * act g2 e2 y m h := by
  have sums : ∑ f : H → Bool, (a * e1 m f (f h) y + b * e2 m f (f h) y) =
      a * (∑ f : H → Bool, e1 m f (f h) y) + b * (∑ f : H → Bool, e2 m f (f h) y) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have total : (a * g1 m y + b * g2 m y) +
      ∑ f : H → Bool, (a * e1 m f (f h) y + b * e2 m f (f h) y) =
      a * (g1 m y + ∑ f : H → Bool, e1 m f (f h) y) +
        b * (g2 m y + ∑ f : H → Bool, e2 m f (f h) y) := by
    rw [sums, mul_add a, mul_add b]
    exact add_add_add_comm _ _ _ _
  exact total

/-- Class success is affine under mixing of unpaid and paid output masses, for every family
    of class laws. -/
theorem success_mix {Y M H : Type} [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (a b : ℝ) (g1 g2 : M → Y → ℝ)
    (e1 e2 : M → (H → Bool) → Bool → Y → ℝ) (y : Y) :
    condSuccess P (mixFree a b g1 g2) (mixDec a b e1 e2) y =
      a * condSuccess P g1 e1 y + b * condSuccess P g2 e2 y := by
  have point : act (mixFree a b g1 g2) (mixDec a b e1 e2) y =
      fun (m : M) (h : H) => a * act g1 e1 y m h + b * act g2 e2 y m h :=
    funext (fun m => funext (fun h => act_mix a b g1 g2 e1 e2 y m h))
  have lin := mean_combine (P y) (act g1 e1 y) (act g2 e2 y) a b
  unfold condSuccess
  rw [point]
  exact lin

/-! Feasibility repair and stability of the population values for arbitrary class laws. The
    distance between two families of laws is the total absolute difference lawDist. -/

/-- A finite sum is linear in two summands. -/
theorem sum_combine {J : Type} [Fintype J] (a b : ℝ) (f g : J → ℝ) :
    ∑ j, (a * f j + b * g j) = a * (∑ j, f j) + b * (∑ j, g j) := by
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem total_combine {J : Type} [Fintype J] (a b : ℝ) (S S1 S2 : J → ℝ)
    (h : ∀ j, S j = a * S1 j + b * S2 j) :
    ∑ j, S j = a * (∑ j, S1 j) + b * (∑ j, S2 j) := by
  have s : ∑ j, S j = ∑ j, (a * S1 j + b * S2 j) := Finset.sum_congr rfl (fun j _ => h j)
  exact s.trans (sum_combine a b S1 S2)

theorem weight_split (a b t : ℝ) (hab : a + b = 1) : a * t + b * t = t := by
  rw [← add_mul, hab, one_mul]

theorem convex_le (a b t s1 s2 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : t ≤ s1) (h2 : t ≤ s2) : t ≤ a * s1 + b * s2 := by
  have k1 : a * t ≤ a * s1 := mul_le_mul_of_nonneg_left h1 ha
  have k2 : b * t ≤ b * s2 := mul_le_mul_of_nonneg_left h2 hb
  have k3 := weight_split a b t hab
  linarith

theorem convex_ge (a b t s1 s2 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : s1 ≤ t) (h2 : s2 ≤ t) : a * s1 + b * s2 ≤ t := by
  have k1 : a * s1 ≤ a * t := mul_le_mul_of_nonneg_left h1 ha
  have k2 : b * s2 ≤ b * t := mul_le_mul_of_nonneg_left h2 hb
  have k3 := weight_split a b t hab
  linarith

theorem mix_nonneg (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ a * x + b * y :=
  add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- Mixed purchase masses. -/
noncomputable def mixMass {M H : Type} (a b : ℝ) (x1 x2 : M → (H → Bool) → ℝ) (m : M)
    (f : H → Bool) : ℝ :=
  a * x1 m f + b * x2 m f

theorem masses_mix {Y M H : Type} [Fintype Y] (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x1 x2 : M → (H → Bool) → ℝ) (e1 e2 : M → (H → Bool) → Bool → Y → ℝ)
    (h1 : Masses x1 e1) (h2 : Masses x2 e2) :
    Masses (mixMass a b x1 x2) (mixDec a b e1 e2) := by
  have sums : ∀ (m : M) (f : H → Bool) (k : Bool),
      ∑ y, (a * e1 m f k y + b * e2 m f k y) = a * x1 m f + b * x2 m f := by
    intro m f k
    rw [sum_combine a b (e1 m f k) (e2 m f k), h1.2.2 m f k, h2.2.2 m f k]
  exact And.intro (fun m f => mix_nonneg a b _ _ ha hb (h1.1 m f) (h2.1 m f))
    (And.intro
      (fun m f k y => mix_nonneg a b _ _ ha hb (h1.2.1 m f k y) (h2.2.1 m f k y)) sums)

theorem mix_total_arith (a b s t : ℝ) (hab : a + b = 1) :
    a * (1 - s) + b * (1 - t) = 1 - (a * s + b * t) := by
  have hb : b = 1 - a := by linarith
  rw [hb]
  linarith

theorem free_mix_total {Y M H : Type} [Fintype Y] [Fintype H] [DecidableEq H] (a b : ℝ)
    (hab : a + b = 1) (x1 x2 : M → (H → Bool) → ℝ) (g1 g2 : M → Y → ℝ)
    (h1 : ∀ m, ∑ y, g1 m y = 1 - ∑ f : H → Bool, x1 m f)
    (h2 : ∀ m, ∑ y, g2 m y = 1 - ∑ f : H → Bool, x2 m f) (m : M) :
    ∑ y, mixFree a b g1 g2 m y = 1 - ∑ f : H → Bool, mixMass a b x1 x2 m f := by
  have left : ∑ y, mixFree a b g1 g2 m y = a * (∑ y, g1 m y) + b * (∑ y, g2 m y) :=
    sum_combine a b (g1 m) (g2 m)
  have right : ∑ f : H → Bool, mixMass a b x1 x2 m f =
      a * (∑ f : H → Bool, x1 m f) + b * (∑ f : H → Bool, x2 m f) :=
    sum_combine a b (x1 m) (x2 m)
  rw [left, right, h1 m, h2 m]
  exact mix_total_arith a b _ _ hab

theorem lottery_mix_total {M H : Type} [Fintype H] [DecidableEq H] (a b : ℝ)
    (hab : a + b = 1) (w1 w2 : M → (H → Bool) → ℝ)
    (h1 : ∀ m, ∑ f : H → Bool, w1 m f = 1) (h2 : ∀ m, ∑ f : H → Bool, w2 m f = 1) (m : M) :
    ∑ f : H → Bool, mixMass a b w1 w2 m f = 1 := by
  have s : ∑ f : H → Bool, mixMass a b w1 w2 m f =
      a * (∑ f : H → Bool, w1 m f) + b * (∑ f : H → Bool, w2 m f) :=
    sum_combine a b (w1 m) (w2 m)
  rw [s, h1 m, h2 m, mul_one, mul_one]
  exact hab

/-- Componentwise thinning survives mixing with common weights. -/
theorem dominate_mix {M H : Type} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x1 x2 w1 w2 : M → (H → Bool) → ℝ) (h1 : ∀ m f, x1 m f ≤ w1 m f)
    (h2 : ∀ m f, x2 m f ≤ w2 m f) (m : M) (f : H → Bool) :
    mixMass a b x1 x2 m f ≤ mixMass a b w1 w2 m f := by
  have s : a * x1 m f + b * x2 m f ≤ a * w1 m f + b * w2 m f :=
    add_le_add (mul_le_mul_of_nonneg_left (h1 m f) ha)
      (mul_le_mul_of_nonneg_left (h2 m f) hb)
  exact s

/-- Expected expenditure under the class law P y. -/
noncomputable def spendAt {Y M H : Type} [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (x : M → (H → Bool) → ℝ) (y : Y) : ℝ :=
  pairMean (P y) (fun m _ => ∑ f : H → Bool, x m f)

theorem spendAt_mix {Y M H : Type} [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (a b : ℝ) (x1 x2 : M → (H → Bool) → ℝ) (y : Y) :
    spendAt P (mixMass a b x1 x2) y = a * spendAt P x1 y + b * spendAt P x2 y := by
  have point : (fun (m : M) (_ : H) => ∑ f : H → Bool, mixMass a b x1 x2 m f) =
      fun (m : M) (_ : H) =>
        a * (∑ f : H → Bool, x1 m f) + b * (∑ f : H → Bool, x2 m f) :=
    funext (fun m => funext (fun _ => sum_combine a b (x1 m) (x2 m)))
  have lin := mean_combine (P y) (fun (m : M) (_ : H) => ∑ f : H → Bool, x1 m f)
    (fun (m : M) (_ : H) => ∑ f : H → Bool, x2 m f) a b
  exact (congrArg (pairMean (P y)) point).trans lin

theorem spend_mix {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (a b : ℝ) (x1 x2 : M → (H → Bool) → ℝ) :
    ∑ y, spendAt P (mixMass a b x1 x2) y =
      a * (∑ y, spendAt P x1 y) + b * (∑ y, spendAt P x2 y) :=
  total_combine a b (spendAt P (mixMass a b x1 x2)) (spendAt P x1) (spendAt P x2)
    (spendAt_mix P a b x1 x2)

theorem mix_noFree {Y M : Type} (a b : ℝ) :
    (mixFree a b noFree noFree : M → Y → ℝ) = noFree := by
  have s : a * (0 : ℝ) + b * 0 = 0 := by
    rw [mul_zero, mul_zero, add_zero]
  exact funext (fun _ => funext (fun _ => s))

theorem full_success_mix {Y M H : Type} [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (a b : ℝ) (e1 e2 : M → (H → Bool) → Bool → Y → ℝ) (y : Y) :
    condSuccess P noFree (mixDec a b e1 e2) y =
      a * condSuccess P noFree e1 y + b * condSuccess P noFree e2 y := by
  have z : (mixFree a b noFree noFree : M → Y → ℝ) = noFree := mix_noFree a b
  have s := success_mix P a b noFree noFree e1 e2 y
  rw [z] at s
  exact s

/-- The mean ceiling is a convex constraint. -/
theorem ceiling_combine {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H]
    (P : Y → M → H → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (S S1 S2 : Y → ℝ) (h : ∀ y, S y = a * S1 y + b * S2 y) (h1 : CondCeiling P S1)
    (h2 : CondCeiling P S2) : CondCeiling P S := by
  intro d hd
  exact le_trans (convex_le a b _ _ _ ha hb hab (h1 d hd) (h2 d hd))
    (le_of_eq (total_combine a b S S1 S2 h).symm)

/-- Mixtures of feasible full-review policies are feasible. -/
theorem cond_full_mix {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (w1 w2 : M → (H → Bool) → ℝ) (e1 e2 : M → (H → Bool) → Bool → Y → ℝ) (v1 v2 : ℝ)
    (h1 : CondFull P w1 e1 v1) (h2 : CondFull P w2 e2 v2) :
    CondFull P (mixMass a b w1 w2) (mixDec a b e1 e2) (a * v1 + b * v2) := by
  have sm := full_success_mix P a b e1 e2
  have ceil : CondCeiling P (condSuccess P noFree (mixDec a b e1 e2)) :=
    ceiling_combine P a b ha hb hab _ (condSuccess P noFree e1) (condSuccess P noFree e2) sm
      h1.2.2.1 h2.2.2.1
  have low : ∀ y : Y, a * v1 + b * v2 ≤ condSuccess P noFree (mixDec a b e1 e2) y := by
    intro y
    rw [sm y]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1.2.2.2 y) ha)
      (mul_le_mul_of_nonneg_left (h2.2.2.2 y) hb)
  exact And.intro (masses_mix a b ha hb w1 w2 e1 e2 h1.1 h2.1)
    (And.intro (lottery_mix_total a b hab w1 w2 h1.2.1 h2.2.1) (And.intro ceil low))

/-- Mixtures of feasible half-budget policies are feasible. -/
theorem cond_half_mix {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x1 x2 : M → (H → Bool) → ℝ) (e1 e2 : M → (H → Bool) → Bool → Y → ℝ)
    (g1 g2 : M → Y → ℝ) (v1 v2 : ℝ) (h1 : CondHalf P x1 e1 g1 v1)
    (h2 : CondHalf P x2 e2 g2 v2) :
    CondHalf P (mixMass a b x1 x2) (mixDec a b e1 e2) (mixFree a b g1 g2)
      (a * v1 + b * v2) := by
  have sm := success_mix P a b g1 g2 e1 e2
  have g0 : ∀ (m : M) (y : Y), 0 ≤ mixFree a b g1 g2 m y :=
    fun m y => mix_nonneg a b _ _ ha hb (h1.2.1 m y) (h2.2.1 m y)
  have budget : ∑ y, spendAt P (mixMass a b x1 x2) y ≤ (Fintype.card Y : ℝ) * (1 / 2) := by
    rw [spend_mix P a b x1 x2]
    exact convex_ge a b _ _ _ ha hb hab h1.2.2.2.1 h2.2.2.2.1
  have ceil : CondCeiling P (condSuccess P (mixFree a b g1 g2) (mixDec a b e1 e2)) :=
    ceiling_combine P a b ha hb hab _ (condSuccess P g1 e1) (condSuccess P g2 e2) sm
      h1.2.2.2.2.1 h2.2.2.2.2.1
  have low : ∀ y : Y, a * v1 + b * v2 ≤
      condSuccess P (mixFree a b g1 g2) (mixDec a b e1 e2) y := by
    intro y
    rw [sm y]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1.2.2.2.2.2 y) ha)
      (mul_le_mul_of_nonneg_left (h2.2.2.2.2.2 y) hb)
  exact And.intro (masses_mix a b ha hb x1 x2 e1 e2 h1.1 h2.1)
    (And.intro g0 (And.intro (free_mix_total a b hab x1 x2 g1 g2 h1.2.2.1 h2.2.2.1)
      (And.intro budget (And.intro ceil low))))

/-! A free Bayes rule for arbitrary class laws, obtained by maximizing the label marginal at
    every free symbol. -/

theorem exists_label {Y : Type} [Fintype Y] [Nonempty Y] (s : Y → ℝ) :
    Exists fun (t : Y) => ∀ y, s y ≤ s t :=
  Exists.elim (Finset.exists_max_image Finset.univ s Finset.univ_nonempty)
    (fun t ht => Exists.intro t (fun y => ht.2 y (Finset.mem_univ y)))

noncomputable def bestLabel {Y : Type} [Fintype Y] [Nonempty Y] (s : Y → ℝ) : Y :=
  Classical.choose (exists_label s)

theorem bestLabel_spec {Y : Type} [Fintype Y] [Nonempty Y] (s : Y → ℝ) (y : Y) :
    s y ≤ s (bestLabel s) :=
  Classical.choose_spec (exists_label s) y

noncomputable def bayes {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype H]
    (P : Y → M → H → ℝ) (m : M) (y : Y) : ℝ :=
  if y = bestLabel (fun t => ∑ h, P t m h) then 1 else 0

theorem bayes_free {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype H]
    (P : Y → M → H → ℝ) : IsFree (bayes P) :=
  And.intro
    (fun m y => ite_zero_nonneg (y = bestLabel (fun t => ∑ h, P t m h)) 1 zero_le_one)
    (fun m => indicator_sum (bestLabel (fun t => ∑ h, P t m h)) 1)

theorem label_max {Y : Type} [Fintype Y] [DecidableEq Y] (s d : Y → ℝ) (t : Y)
    (ht : ∀ y, s y ≤ s t) (d0 : ∀ y, 0 ≤ d y) (d1 : ∑ y, d y = 1) :
    ∑ y, s y * d y ≤ ∑ y, s y * (if y = t then (1 : ℝ) else 0) := by
  have up : ∑ y, s y * d y ≤ ∑ y, s t * d y :=
    Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (ht y) (d0 y))
  have tot : ∑ y, s t * d y = s t := by
    rw [← Finset.mul_sum, d1, mul_one]
  have pt : ∀ y : Y, s y * (if y = t then (1 : ℝ) else 0) = (if y = t then s t else 0) := by
    intro y
    exact Or.elim (Classical.em (y = t))
      (fun h => by rw [if_pos h, if_pos h, h, mul_one])
      (fun h => by rw [if_neg h, if_neg h, mul_zero])
  have same : ∑ y, s y * (if y = t then (1 : ℝ) else 0) = ∑ y, (if y = t then s t else 0) :=
    Finset.sum_congr rfl (fun y _ => pt y)
  have top : ∑ y, s y * (if y = t then (1 : ℝ) else 0) = s t :=
    same.trans (indicator_sum t (s t))
  exact le_trans up (le_of_eq (tot.trans top.symm))

theorem free_swap {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] (P : Y → M → H → ℝ)
    (d : M → Y → ℝ) :
    ∑ y, pairMean (P y) (fun m _ => d m y) = ∑ m, ∑ y, (∑ h, P y m h) * d m y := by
  have inner : ∀ (y : Y) (m : M), ∑ h, P y m h * d m y = (∑ h, P y m h) * d m y := by
    intro y m
    rw [Finset.sum_mul]
  have outer : ∑ y, ∑ m, ∑ h, P y m h * d m y = ∑ m, ∑ y, (∑ h, P y m h) * d m y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun y _ => inner y m))
  exact outer

/-- The rule bayes attains the largest total success among all free rules. -/
theorem bayes_best {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] (P : Y → M → H → ℝ) (d : M → Y → ℝ) (hd : IsFree d) :
    ∑ y, pairMean (P y) (fun m _ => d m y) ≤
      ∑ y, pairMean (P y) (fun m _ => bayes P m y) := by
  have step : ∀ m : M, ∑ y, (∑ h, P y m h) * d m y ≤
      ∑ y, (∑ h, P y m h) * bayes P m y := fun m =>
    label_max (fun y => ∑ h, P y m h) (d m) (bestLabel (fun t => ∑ h, P t m h))
      (bestLabel_spec (fun t => ∑ h, P t m h)) (hd.1 m) (hd.2 m)
  have total : ∑ m, ∑ y, (∑ h, P y m h) * d m y ≤
      ∑ m, ∑ y, (∑ h, P y m h) * bayes P m y :=
    Finset.sum_le_sum (fun m _ => step m)
  exact le_trans (le_of_eq (free_swap P d))
    (le_trans total (le_of_eq (free_swap P (bayes P)).symm))

/-- Success of class y under the free Bayes rule of the same family of laws. -/
noncomputable def bayesAt {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] (P : Y → M → H → ℝ) (y : Y) : ℝ :=
  pairMean (P y) (fun m _ => bayes P m y)

theorem bayesAt_nonneg {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] (P : Y → M → H → ℝ) (hP : IsLaw P) (y : Y) : 0 ≤ bayesAt P y := by
  have s : 0 ≤ ∑ m, ∑ h, P y m h * bayes P m y :=
    Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun h _ =>
      mul_nonneg (hP.1 y m h) ((bayes_free P).1 m y)))
  exact s

theorem card_one (Y : Type) [Fintype Y] [Nonempty Y] : (1 : ℝ) ≤ (Fintype.card Y : ℝ) :=
  one_le_cast (Fintype.card Y) (Nat.succ_le_of_lt Fintype.card_pos)

theorem bayes_ceiling {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] (P : Y → M → H → ℝ) (S : Y → ℝ) (hS : ∀ y, S y = bayesAt P y) :
    CondCeiling P S := by
  intro d hd
  have top : ∑ y, S y = ∑ y, bayesAt P y := Finset.sum_congr rfl (fun y _ => hS y)
  have best : ∑ y, pairMean (P y) (fun m _ => d m y) ≤ ∑ y, bayesAt P y := bayes_best P d hd
  have pos := card_one Y
  rw [top]
  linarith

/-! The free Bayes rule as a full policy that ignores its answer and as a scarce policy that
    buys nothing. -/

noncomputable def ignoreDec {Y M H : Type} (w : M → (H → Bool) → ℝ) (d : M → Y → ℝ) (m : M)
    (f : H → Bool) (_k : Bool) (y : Y) : ℝ :=
  w m f * d m y

theorem ignore_masses {Y M H : Type} [Fintype Y] (w : M → (H → Bool) → ℝ) (d : M → Y → ℝ)
    (w0 : ∀ m f, 0 ≤ w m f) (hd : IsFree d) : Masses w (ignoreDec w d) := by
  have s : ∀ (m : M) (f : H → Bool), ∑ y, w m f * d m y = w m f := by
    intro m f
    rw [← Finset.mul_sum, hd.2 m, mul_one]
  exact And.intro w0 (And.intro (fun m f _ y => mul_nonneg (w0 m f) (hd.1 m y))
    (fun m f _ => s m f))

theorem ignore_success {Y M H : Type} [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (w : M → (H → Bool) → ℝ) (d : M → Y → ℝ)
    (hw : ∀ m, ∑ f : H → Bool, w m f = 1) (y : Y) :
    condSuccess P noFree (ignoreDec w d) y = pairMean (P y) (fun m _ => d m y) := by
  have s : ∀ m : M, (0 : ℝ) + ∑ f : H → Bool, w m f * d m y = d m y := by
    intro m
    rw [zero_add, ← Finset.sum_mul, hw m, one_mul]
  have point : act noFree (ignoreDec w d) y = fun (m : M) (_ : H) => d m y :=
    funext (fun m => funext (fun _ => s m))
  exact congrArg (pairMean (P y)) point

theorem ignore_bayes {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (w : M → (H → Bool) → ℝ)
    (hw : ∀ m, ∑ f : H → Bool, w m f = 1) (y : Y) :
    condSuccess P noFree (ignoreDec w (bayes P)) y = bayesAt P y :=
  ignore_success P w (bayes P) hw y

/-- Every full lottery supports the free Bayes rule by ignoring the answer. -/
theorem bayes_full {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P)
    (w : M → (H → Bool) → ℝ) (w0 : ∀ m f, 0 ≤ w m f)
    (w1 : ∀ m, ∑ f : H → Bool, w m f = 1) :
    CondFull P w (ignoreDec w (bayes P)) 0 := by
  have s : ∀ y : Y, condSuccess P noFree (ignoreDec w (bayes P)) y = bayesAt P y :=
    ignore_bayes P w w1
  have low : ∀ y : Y, 0 ≤ condSuccess P noFree (ignoreDec w (bayes P)) y := by
    intro y
    rw [s y]
    exact bayesAt_nonneg P hP y
  exact And.intro (ignore_masses w (bayes P) w0 (bayes_free P))
    (And.intro w1 (And.intro (bayes_ceiling P _ s) low))

noncomputable def zeroMass {M H : Type} (_m : M) (_f : H → Bool) : ℝ := 0

noncomputable def zeroDec {Y M H : Type} (_m : M) (_f : H → Bool) (_k : Bool) (_y : Y) : ℝ := 0

theorem zero_masses {Y M H : Type} [Fintype Y] :
    Masses (zeroMass : M → (H → Bool) → ℝ) (zeroDec : M → (H → Bool) → Bool → Y → ℝ) := by
  have s : ∑ _y : Y, (0 : ℝ) = 0 := Finset.sum_const_zero
  exact And.intro (fun _ _ => le_refl (0 : ℝ))
    (And.intro (fun _ _ _ _ => le_refl (0 : ℝ)) (fun _ _ _ => s))

theorem zero_total {M H : Type} [Fintype H] [DecidableEq H] (m : M) :
    ∑ f : H → Bool, zeroMass m f = 0 := by
  have s : ∑ _f : H → Bool, (0 : ℝ) = 0 := Finset.sum_const_zero
  exact s

theorem mean_zero {M H : Type} [Fintype M] [Fintype H] (p : M → H → ℝ) :
    pairMean p (fun _ _ => 0) = 0 := by
  have s : ∑ m, ∑ h, p m h * (0 : ℝ) = 0 :=
    Finset.sum_eq_zero (fun m _ => Finset.sum_eq_zero (fun h _ => mul_zero (p m h)))
  exact s

theorem spend_zero {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) : ∑ y, spendAt P zeroMass y = 0 := by
  have point : (fun (m : M) (_ : H) => ∑ f : H → Bool, zeroMass m f) =
      fun (_ : M) (_ : H) => (0 : ℝ) :=
    funext (fun m => funext (fun _ => zero_total (H := H) m))
  have each : ∀ y : Y, spendAt P zeroMass y = 0 := fun y =>
    (congrArg (pairMean (P y)) point).trans (mean_zero (P y))
  exact Finset.sum_eq_zero (fun y _ => each y)

theorem scarce_bayes {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (y : Y) :
    condSuccess P (bayes P) zeroDec y = bayesAt P y := by
  have z : ∑ _f : H → Bool, (0 : ℝ) = 0 := Finset.sum_const_zero
  have s : ∀ m : M, bayes P m y + ∑ _f : H → Bool, (0 : ℝ) = bayes P m y := by
    intro m
    rw [z, add_zero]
  have point : act (bayes P) (zeroDec : M → (H → Bool) → Bool → Y → ℝ) y =
      fun (m : M) (_ : H) => bayes P m y :=
    funext (fun m => funext (fun _ => s m))
  exact congrArg (pairMean (P y)) point

theorem bayes_total {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (m : M) :
    ∑ y, bayes P m y = 1 - ∑ f : H → Bool, zeroMass m f := by
  rw [zero_total (H := H) m, sub_zero]
  exact (bayes_free P).2 m

/-- The free Bayes rule is a feasible half-budget policy with no purchases. -/
theorem bayes_half {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) :
    CondHalf P zeroMass zeroDec (bayes P) 0 := by
  have s : ∀ y : Y, condSuccess P (bayes P) zeroDec y = bayesAt P y := scarce_bayes P
  have low : ∀ y : Y, 0 ≤ condSuccess P (bayes P) zeroDec y := by
    intro y
    rw [s y]
    exact bayesAt_nonneg P hP y
  have budget : ∑ y, spendAt P zeroMass y ≤ (Fintype.card Y : ℝ) * (1 / 2) := by
    rw [spend_zero P]
    have k := card_one Y
    linarith
  exact And.intro zero_masses (And.intro (bayes_free P).1 (And.intro (bayes_total P)
    (And.intro budget (And.intro (bayes_ceiling P _ s) low))))

/-! Repair of a policy that is feasible for P into one that is feasible for Q. -/

theorem repair_success (a b S T val D : ℝ) (hb : 0 ≤ b) (hab : a + b = 1) (hS : S ≤ 1)
    (hT : 0 ≤ T) (hv : val - D ≤ S) : val - D - b ≤ a * S + b * T := by
  have k1 : b * S ≤ b * 1 := mul_le_mul_of_nonneg_left hS hb
  have k2 : 0 ≤ b * T := mul_nonneg hb hT
  have k3 := weight_split a b S hab
  rw [mul_one] at k1
  linarith

theorem ceiling_arith (a b V u D S : ℝ) (ha : 0 ≤ a) (hab : a + b = 1)
    (low : V - u - 2 * D ≤ S) (room : a * (2 * D) ≤ b * u) : V - u ≤ a * S + b * V := by
  have k1 : a * (V - u - 2 * D) ≤ a * S := mul_le_mul_of_nonneg_left low ha
  have e1 : a * (V - u - 2 * D) = a * V - a * u - a * (2 * D) := by linarith
  have k2 := weight_split a b V hab
  have k3 := weight_split a b u hab
  rw [e1] at k1
  linarith

theorem repair_ceiling {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] (Q : Y → M → H → ℝ) (S S1 : Y → ℝ) (D a b : ℝ) (ha : 0 ≤ a)
    (hab : a + b = 1) (h : ∀ y, S y = a * S1 y + b * bayesAt Q y)
    (low : (∑ y, bayesAt Q y) - (Fintype.card Y : ℝ) / 100 - 2 * D ≤ ∑ y, S1 y)
    (room : a * (2 * D) ≤ b * ((Fintype.card Y : ℝ) / 100)) : CondCeiling Q S := by
  intro d hd
  have t := total_combine a b S S1 (bayesAt Q) h
  have best : ∑ y, pairMean (Q y) (fun m _ => d m y) ≤ ∑ y, bayesAt Q y := bayes_best Q d hd
  have k := ceiling_arith a b (∑ y, bayesAt Q y) ((Fintype.card Y : ℝ) / 100) D (∑ y, S1 y)
    ha hab low room
  rw [t]
  linarith

theorem budget_arith (a b S D c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hc : 0 ≤ c)
    (hS : S ≤ c * (1 / 2) + D) (room : a * (2 * D) ≤ b * (c / 100)) :
    a * S + b * 0 ≤ c * (1 / 2) := by
  have k1 : a * S ≤ a * (c * (1 / 2) + D) := mul_le_mul_of_nonneg_left hS ha
  have e1 : a * (c * (1 / 2) + D) = 1 / 2 * (a * c) + a * D := by linarith
  have r1 : a * (2 * D) = 2 * (a * D) := by linarith
  have r2 : b * (c / 100) = 1 / 100 * (b * c) := by linarith
  have k2 := weight_split a b c hab
  have k3 : 0 ≤ b * c := mul_nonneg hb hc
  rw [e1] at k1
  rw [r1, r2] at room
  rw [mul_zero, add_zero]
  linarith

theorem noFree_nonneg {Y M : Type} (m : M) (y : Y) : 0 ≤ noFree m y :=
  le_refl (0 : ℝ)

/-- Mixing a transported full policy with the free Bayes rule of the new law restores the mean
    ceiling. Class success drops by at most the distance plus the mixing weight. -/
theorem full_repair {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hQ : IsLaw Q)
    (w : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (val : ℝ)
    (h : CondFull P w e val) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (room : a * (2 * lawDist P Q) ≤ b * ((Fintype.card Y : ℝ) / 100)) :
    CondFull Q (mixMass a b w w) (mixDec a b e (ignoreDec w (bayes Q)))
      (val - lawDist P Q - b) := by
  have g0 : ∀ (m : M) (y : Y), 0 ≤ noFree m y := fun m y => noFree_nonneg m y
  have gs : ∀ m : M, ∑ y : Y, noFree m y = 1 - ∑ f : H → Bool, w m f :=
    noFree_total w h.2.1
  have sm : ∀ y : Y, condSuccess Q noFree (mixDec a b e (ignoreDec w (bayes Q))) y =
      a * condSuccess Q noFree e y + b * bayesAt Q y := by
    intro y
    rw [full_success_mix Q a b e (ignoreDec w (bayes Q)) y, ignore_bayes Q w h.2.1 y]
  have low : (∑ y, bayesAt Q y) - (Fintype.card Y : ℝ) / 100 - 2 * lawDist P Q ≤
      ∑ y, condSuccess Q noFree e y :=
    ceiling_transport P Q w e noFree h.1 g0 gs h.2.2.1 (bayes Q) (bayes_free Q)
  have ceil : CondCeiling Q (condSuccess Q noFree (mixDec a b e (ignoreDec w (bayes Q)))) :=
    repair_ceiling Q _ (condSuccess Q noFree e) (lawDist P Q) a b ha hab sm low room
  have up : ∀ y : Y, val - lawDist P Q - b ≤
      condSuccess Q noFree (mixDec a b e (ignoreDec w (bayes Q))) y := by
    intro y
    have tr := success_transport P Q w e noFree h.1 g0 gs y
    have cap := success_le_one Q hQ w e noFree h.1 g0 gs y
    have base := h.2.2.2 y
    have diff : val - lawDist P Q ≤ condSuccess Q noFree e y := by linarith
    rw [sm y]
    exact repair_success a b _ _ val (lawDist P Q) hb hab cap (bayesAt_nonneg Q hQ y) diff
  exact And.intro (masses_mix a b ha hb w w e (ignoreDec w (bayes Q)) h.1
      (ignore_masses w (bayes Q) h.1.1 (bayes_free Q)))
    (And.intro (lottery_mix_total a b hab w w h.2.1 h.2.1) (And.intro ceil up))

/-- The same mixture restores the ceiling and the half budget of a transported scarce policy,
    because the free component buys nothing. -/
theorem half_repair {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hQ : IsLaw Q)
    (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (val : ℝ)
    (h : CondHalf P x e g val) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (room : a * (2 * lawDist P Q) ≤ b * ((Fintype.card Y : ℝ) / 100)) :
    CondHalf Q (mixMass a b x zeroMass) (mixDec a b e zeroDec) (mixFree a b g (bayes Q))
      (val - lawDist P Q - b) := by
  have x1 : ∀ m : M, ∑ f : H → Bool, x m f ≤ 1 := by
    intro m
    have gp : 0 ≤ ∑ y, g m y := Finset.sum_nonneg (fun y _ => h.2.1 m y)
    have gsum := h.2.2.1 m
    linarith
  have g0 : ∀ (m : M) (y : Y), 0 ≤ mixFree a b g (bayes Q) m y :=
    fun m y => mix_nonneg a b _ _ ha hb (h.2.1 m y) ((bayes_free Q).1 m y)
  have sm : ∀ y : Y, condSuccess Q (mixFree a b g (bayes Q)) (mixDec a b e zeroDec) y =
      a * condSuccess Q g e y + b * bayesAt Q y := by
    intro y
    rw [success_mix Q a b g (bayes Q) e zeroDec y, scarce_bayes Q y]
  have low : (∑ y, bayesAt Q y) - (Fintype.card Y : ℝ) / 100 - 2 * lawDist P Q ≤
      ∑ y, condSuccess Q g e y :=
    ceiling_transport P Q x e g h.1 h.2.1 h.2.2.1 h.2.2.2.2.1 (bayes Q) (bayes_free Q)
  have ceil : CondCeiling Q
      (condSuccess Q (mixFree a b g (bayes Q)) (mixDec a b e zeroDec)) :=
    repair_ceiling Q _ (condSuccess Q g e) (lawDist P Q) a b ha hab sm low room
  have budget : ∑ y, spendAt Q (mixMass a b x zeroMass) y ≤
      (Fintype.card Y : ℝ) * (1 / 2) := by
    have tr : ∑ y, spendAt Q x y ≤ (∑ y, spendAt P x y) + lawDist P Q :=
      spend_transport P Q x h.1.1 x1
    have base : ∑ y, spendAt P x y ≤ (Fintype.card Y : ℝ) * (1 / 2) := h.2.2.2.1
    have k := card_one Y
    have c0 : (0 : ℝ) ≤ (Fintype.card Y : ℝ) := by linarith
    have both : ∑ y, spendAt Q x y ≤ (Fintype.card Y : ℝ) * (1 / 2) + lawDist P Q := by
      linarith
    rw [spend_mix Q a b x zeroMass, spend_zero Q]
    exact budget_arith a b _ (lawDist P Q) (Fintype.card Y : ℝ) ha hb hab c0 both room
  have up : ∀ y : Y, val - lawDist P Q - b ≤
      condSuccess Q (mixFree a b g (bayes Q)) (mixDec a b e zeroDec) y := by
    intro y
    have tr := success_transport P Q x e g h.1 h.2.1 h.2.2.1 y
    have cap := success_le_one Q hQ x e g h.1 h.2.1 h.2.2.1 y
    have base := h.2.2.2.2.2 y
    have diff : val - lawDist P Q ≤ condSuccess Q g e y := by linarith
    rw [sm y]
    exact repair_success a b _ _ val (lawDist P Q) hb hab cap (bayesAt_nonneg Q hQ y) diff
  exact And.intro (masses_mix a b ha hb x zeroMass e zeroDec h.1 zero_masses)
    (And.intro g0 (And.intro
      (free_mix_total a b hab x zeroMass g (bayes Q) h.2.2.1 (bayes_total Q))
      (And.intro budget (And.intro ceil up))))

/-- Weights proportional to u and t. -/
theorem weight_pair (u t : ℝ) (hu : 0 < u) (ht : 0 ≤ t) :
    Exists fun (a : ℝ) => Exists fun (b : ℝ) =>
      0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * t = b * u := by
  have pos : 0 < u + t := by linarith
  have nz : u + t ≠ 0 := by
    intro z
    linarith
  have inv0 : 0 ≤ Inv.inv (u + t) := le_of_lt (inv_pos.mpr pos)
  have unit : (u + t) * Inv.inv (u + t) = 1 := inv_right_one (u + t) nz
  have s : u * Inv.inv (u + t) + t * Inv.inv (u + t) = 1 := by
    rw [← add_mul]
    exact unit
  have p : u * Inv.inv (u + t) * t = t * Inv.inv (u + t) * u := by
    rw [mul_comm (u * Inv.inv (u + t)) t, mul_comm u (Inv.inv (u + t)), ← mul_assoc]
  exact Exists.intro (u * Inv.inv (u + t)) (Exists.intro (t * Inv.inv (u + t))
    (And.intro (mul_nonneg (le_of_lt hu) inv0) (And.intro (mul_nonneg ht inv0)
      (And.intro s p))))

theorem repair_pick {Y M H : Type} [Fintype Y] [Nonempty Y] [Fintype M] [Fintype H]
    (P Q : Y → M → H → ℝ) :
    Exists fun (a : ℝ) => Exists fun (b : ℝ) =>
      0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
        a * (2 * lawDist P Q) = b * ((Fintype.card Y : ℝ) / 100) := by
  have k := card_one Y
  have hD := lawDist_nonneg P Q
  have hu : 0 < (Fintype.card Y : ℝ) / 100 := by linarith
  have ht : 0 ≤ 2 * lawDist P Q := by linarith
  exact weight_pair ((Fintype.card Y : ℝ) / 100) (2 * lawDist P Q) hu ht

theorem weight_small (a b D K : ℝ) (hb : 0 ≤ b) (hab : a + b = 1) (hD : 0 ≤ D) (hK : 1 ≤ K)
    (room : a * (2 * D) = b * (K / 100)) : b ≤ 200 * D := by
  have k1 : b * 1 ≤ b * K := mul_le_mul_of_nonneg_left hK hb
  have k2 : 0 ≤ b * D := mul_nonneg hb hD
  have k3 := weight_split a b D hab
  have r1 : a * (2 * D) = 2 * (a * D) := by linarith
  have r2 : b * (K / 100) = 1 / 100 * (b * K) := by linarith
  rw [r1, r2] at room
  rw [mul_one] at k1
  linarith

theorem cond_full_weaken {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (w : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (v v' : ℝ) (h : CondFull P w e v) (hv : v' ≤ v) : CondFull P w e v' :=
  And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (fun y => le_trans hv (h.2.2.2 y))))

theorem cond_half_weaken {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (g : M → Y → ℝ) (v v' : ℝ) (h : CondHalf P x e g v) (hv : v' ≤ v) :
    CondHalf P x e g v' :=
  And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1
    (And.intro h.2.2.2.2.1 (fun y => le_trans hv (h.2.2.2.2.2 y))))))

theorem full_mk {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (w : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (val : ℝ) (h : CondFull P w e val) : CondFullFeasible P val :=
  Exists.intro w (Exists.intro e h)

theorem joint_mk {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (g : M → Y → ℝ) (val : ℝ) (h : CondHalf P x e g val) : CondJointFeasible P val :=
  Exists.intro x (Exists.intro e (Exists.intro g h))

theorem refit_mk {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (slack : ℝ) (w : M → (H → Bool) → ℝ)
    (full : M → (H → Bool) → Bool → Y → ℝ) (x : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (val : ℝ)
    (h1 : CondFull P w full (sSup (condFullSet P) - slack)) (h2 : ∀ m f, x m f ≤ w m f)
    (h3 : CondHalf P x e g val) : CondRefitFeasible P slack val :=
  Exists.intro w (Exists.intro full (Exists.intro x (Exists.intro e (Exists.intro g
    (And.intro h1 (And.intro h2 h3))))))

/-! Nonempty and bounded value sets for every family of class laws. -/

noncomputable def evenMass {M H : Type} [Fintype H] [DecidableEq H] (_m : M)
    (f : H → Bool) : ℝ := unif (H → Bool) f

theorem full_free {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) :
    CondFullFeasible P 0 := by
  have c1 : 1 ≤ Fintype.card (H → Bool) := Nat.succ_le_of_lt Fintype.card_pos
  have e0 : ∀ (m : M) (f : H → Bool), 0 ≤ evenMass m f :=
    fun _ f => le_of_lt (unif_pos (H → Bool) c1 f)
  have e1 : ∀ m : M, ∑ f : H → Bool, evenMass m f = 1 := fun _ => unif_sum (H → Bool) c1
  exact full_mk P evenMass (ignoreDec evenMass (bayes P)) 0 (bayes_full P hP evenMass e0 e1)

theorem full_le_one {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (val : ℝ)
    (h : CondFullFeasible P val) : val ≤ 1 :=
  Exists.elim h (fun w h1 => Exists.elim h1 (fun e h2 =>
    cond_full_le_one P hP w e val h2 (Classical.arbitrary Y)))

theorem joint_le_one {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (val : ℝ)
    (h : CondJointFeasible P val) : val ≤ 1 :=
  Exists.elim h (fun x h1 => Exists.elim h1 (fun e h2 => Exists.elim h2 (fun g h3 =>
    cond_half_le_one P hP x e g val h3 (Classical.arbitrary Y))))

theorem refit_joint {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (slack val : ℝ) (h : CondRefitFeasible P slack val) :
    CondJointFeasible P val :=
  Exists.elim h (fun _ h1 => Exists.elim h1 (fun _ h2 => Exists.elim h2 (fun x h3 =>
    Exists.elim h3 (fun e h4 => Exists.elim h4 (fun g h5 =>
      joint_mk P x e g val h5.2.2)))))

theorem full_nonempty {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) :
    Set.Nonempty (condFullSet P) :=
  Exists.intro (0 : ℝ) (full_free P hP)

theorem joint_nonempty {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) :
    Set.Nonempty (condJointSet P) :=
  Exists.intro (0 : ℝ) (joint_mk P zeroMass zeroDec (bayes P) 0 (bayes_half P hP))

theorem full_bdd {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) :
    BddAbove (condFullSet P) := by
  refine Exists.intro (1 : ℝ) ?_
  intro v hv
  exact full_le_one P hP v hv

theorem joint_bdd {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) :
    BddAbove (condJointSet P) := by
  refine Exists.intro (1 : ℝ) ?_
  intro v hv
  exact joint_le_one P hP v hv

theorem refit_bdd {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ) :
    BddAbove (condRefitSet P slack) := by
  refine Exists.intro (1 : ℝ) ?_
  intro v hv
  exact joint_le_one P hP v (refit_joint P slack v hv)

theorem le_full {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (val : ℝ)
    (h : CondFullFeasible P val) : val ≤ sSup (condFullSet P) :=
  le_csSup (full_bdd P hP) h

theorem le_joint {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (val : ℝ)
    (h : CondJointFeasible P val) : val ≤ sSup (condJointSet P) :=
  le_csSup (joint_bdd P hP) h

theorem le_refit {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack val : ℝ)
    (h : CondRefitFeasible P slack val) : val ≤ sSup (condRefitSet P slack) :=
  le_csSup (refit_bdd P hP slack) h

/-- A full policy within half the slack of the full-review optimum. -/
theorem near_full {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 < slack) :
    Exists fun (v : ℝ) => CondFullFeasible P v ∧ sSup (condFullSet P) - slack / 2 ≤ v := by
  have below : sSup (condFullSet P) - slack / 2 < sSup (condFullSet P) := by linarith
  exact Exists.elim (exists_lt_of_lt_csSup (full_nonempty P hP) below)
    (fun v hv => Exists.intro v (And.intro hv.1 (le_of_lt hv.2)))

theorem refit_free {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 < slack) : CondRefitFeasible P slack 0 := by
  refine Exists.elim (near_full P hP slack hs) (fun v n => ?_)
  refine Exists.elim n.1 (fun w n1 => Exists.elim n1 (fun full n2 => ?_))
  have hle : sSup (condFullSet P) - slack ≤ v := by
    have k := n.2
    linarith
  exact refit_mk P slack w full zeroMass zeroDec (bayes P) 0
    (cond_full_weaken P w full v _ n2 hle) (fun m f => n2.1.1 m f) (bayes_half P hP)

theorem refit_nonempty {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 < slack) : Set.Nonempty (condRefitSet P slack) :=
  Exists.intro (0 : ℝ) (refit_free P hP slack hs)

/-- For positive slack the population gap of every family of class laws lies in the unit
    interval. -/
theorem cond_gap_range {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 < slack) : 0 ≤ condGap P slack ∧ condGap P slack ≤ 1 := by
  have r0 := le_refit P hP slack 0 (refit_free P hP slack hs)
  have rj : sSup (condRefitSet P slack) ≤ sSup (condJointSet P) :=
    csSup_le (refit_nonempty P hP slack hs)
      (fun v hv => le_joint P hP v (refit_joint P slack v hv))
  have j1 : sSup (condJointSet P) ≤ 1 :=
    csSup_le (joint_nonempty P hP) (fun v hv => joint_le_one P hP v hv)
  unfold condGap
  exact And.intro (by linarith) (by linarith)

/-! Stability of the three population values. -/

theorem full_transfer_at {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hQ : IsLaw Q)
    (w : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (val : ℝ)
    (h : CondFull P w e val) : CondFullFeasible Q (val - 201 * lawDist P Q) := by
  have hD := lawDist_nonneg P Q
  have hK := card_one Y
  refine Exists.elim (repair_pick P Q) (fun a r1 => Exists.elim r1 (fun b r => ?_))
  have small := weight_small a b (lawDist P Q) (Fintype.card Y : ℝ) r.2.1 r.2.2.1 hD hK
    r.2.2.2
  have rep := full_repair P Q hQ w e val h a b r.1 r.2.1 r.2.2.1 (le_of_eq r.2.2.2)
  have hle : val - 201 * lawDist P Q ≤ val - lawDist P Q - b := by linarith
  exact full_mk Q _ _ _ (cond_full_weaken Q _ _ _ _ rep hle)

theorem joint_transfer_at {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hQ : IsLaw Q)
    (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (val : ℝ)
    (h : CondHalf P x e g val) : CondJointFeasible Q (val - 201 * lawDist P Q) := by
  have hD := lawDist_nonneg P Q
  have hK := card_one Y
  refine Exists.elim (repair_pick P Q) (fun a r1 => Exists.elim r1 (fun b r => ?_))
  have small := weight_small a b (lawDist P Q) (Fintype.card Y : ℝ) r.2.1 r.2.2.1 hD hK
    r.2.2.2
  have rep := half_repair P Q hQ x e g val h a b r.1 r.2.1 r.2.2.1 (le_of_eq r.2.2.2)
  have hle : val - 201 * lawDist P Q ≤ val - lawDist P Q - b := by linarith
  exact joint_mk Q _ _ _ _ (cond_half_weaken Q _ _ _ _ _ rep hle)

theorem full_transfer {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hQ : IsLaw Q) (val : ℝ)
    (h : CondFullFeasible P val) : CondFullFeasible Q (val - 201 * lawDist P Q) :=
  Exists.elim h (fun w h1 => Exists.elim h1 (fun e h2 =>
    full_transfer_at P Q hQ w e val h2))

theorem joint_transfer {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hQ : IsLaw Q) (val : ℝ)
    (h : CondJointFeasible P val) : CondJointFeasible Q (val - 201 * lawDist P Q) :=
  Exists.elim h (fun x h1 => Exists.elim h1 (fun e h2 => Exists.elim h2 (fun g h3 =>
    joint_transfer_at P Q hQ x e g val h3)))

/-- The full-review optimum is Lipschitz in the class laws. -/
theorem full_stable {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hP : IsLaw P) (hQ : IsLaw Q) :
    sSup (condFullSet P) ≤ sSup (condFullSet Q) + 201 * lawDist P Q := by
  refine csSup_le (full_nonempty P hP) ?_
  intro v hv
  have k := le_full Q hQ (v - 201 * lawDist P Q) (full_transfer P Q hQ v hv)
  linarith

/-- The half-budget joint optimum is Lipschitz in the class laws. -/
theorem joint_stable {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hP : IsLaw P) (hQ : IsLaw Q) :
    sSup (condJointSet P) ≤ sSup (condJointSet Q) + 201 * lawDist P Q := by
  refine csSup_le (joint_nonempty P hP) ?_
  intro v hv
  have k := le_joint Q hQ (v - 201 * lawDist P Q) (joint_transfer P Q hQ v hv)
  linarith

theorem eligible_arith (c d F s t v : ℝ) (hd : 0 ≤ d) (hcd : c + d = 1)
    (room : c * (2 * t) = d * s) (hv : F - s / 2 ≤ v) :
    F - s ≤ c * (F - s - t) + d * v := by
  have k1 : d * (F - s / 2) ≤ d * v := mul_le_mul_of_nonneg_left hv hd
  have e1 : d * (F - s / 2) = d * F - 1 / 2 * (d * s) := by linarith
  have e2 : c * (F - s - t) = c * F - c * s - c * t := by linarith
  have e3 : c * (2 * t) = 2 * (c * t) := by linarith
  have k2 := weight_split c d F hcd
  have k3 := weight_split c d s hcd
  rw [e1] at k1
  rw [e3] at room
  rw [e2]
  linarith

theorem scarce_arith (c d v : ℝ) (hd : 0 ≤ d) (hcd : c + d = 1) (hv : v ≤ 1) :
    v - d ≤ c * v + d * 0 := by
  have k1 : d * v ≤ d * 1 := mul_le_mul_of_nonneg_left hv hd
  have k2 := weight_split c d v hcd
  rw [mul_one] at k1
  rw [mul_zero, add_zero]
  linarith

theorem weight_min (c d t s : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) (ht : 0 ≤ t)
    (hs : 0 < s) (room : c * (2 * t) = d * s) : d ≤ min 1 (2 * t * Inv.inv s) := by
  have nz : s ≠ 0 := by
    intro z
    linarith
  have unit : s * Inv.inv s = 1 := inv_right_one s nz
  have i0 : 0 ≤ Inv.inv s := le_of_lt (inv_pos.mpr hs)
  have k1 : d * s ≤ 2 * t := by
    have z : 0 ≤ d * t := mul_nonneg hd ht
    have k := weight_split c d t hcd
    have e : c * (2 * t) = 2 * (c * t) := by linarith
    rw [e] at room
    linarith
  have k2 : d * s * Inv.inv s ≤ 2 * t * Inv.inv s := mul_le_mul_of_nonneg_right k1 i0
  have k3 : d * s * Inv.inv s = d := by
    rw [mul_assoc, unit, mul_one]
  rw [k3] at k2
  have k4 : d ≤ 1 := by linarith
  exact le_min k4 k2

/-- Restoring eligibility. If the full lottery misses the eligibility threshold by t, mixing
    the whole pair with a near-optimal full policy and a scarce free policy restores it. The
    loss is at most min (1, 2 t / slack) and thinning is preserved. -/
theorem refit_restore {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (Q : Y → M → H → ℝ) (hQ : IsLaw Q) (slack t : ℝ)
    (hs : 0 < slack) (ht : 0 ≤ t) (w1 : M → (H → Bool) → ℝ)
    (full1 : M → (H → Bool) → Bool → Y → ℝ) (x1 : M → (H → Bool) → ℝ)
    (e1 : M → (H → Bool) → Bool → Y → ℝ) (g1 : M → Y → ℝ) (v : ℝ)
    (h1 : CondFull Q w1 full1 (sSup (condFullSet Q) - slack - t))
    (dom : ∀ m f, x1 m f ≤ w1 m f) (hh : CondHalf Q x1 e1 g1 v) :
    v ≤ sSup (condRefitSet Q slack) + min 1 (2 * t * Inv.inv slack) := by
  have v1 : v ≤ 1 := cond_half_le_one Q hQ x1 e1 g1 v hh (Classical.arbitrary Y)
  have t2 : 0 ≤ 2 * t := by linarith
  refine Exists.elim (near_full Q hQ slack hs) (fun v2 n => ?_)
  refine Exists.elim n.1 (fun w2 n1 => Exists.elim n1 (fun full2 n2 => ?_))
  refine Exists.elim (weight_pair slack (2 * t) hs t2)
    (fun c r1 => Exists.elim r1 (fun d r => ?_))
  have mf := cond_full_mix Q c d r.1 r.2.1 r.2.2.1 w1 w2 full1 full2 _ _ h1 n2
  have mh := cond_half_mix Q c d r.1 r.2.1 r.2.2.1 x1 zeroMass e1 zeroDec g1 (bayes Q) v 0 hh
    (bayes_half Q hQ)
  have reach := eligible_arith c d (sSup (condFullSet Q)) slack t v2 r.2.1 r.2.2.1 r.2.2.2 n.2
  have elig := cond_full_weaken Q _ _ _ _ mf reach
  have dom2 : ∀ (m : M) (f : H → Bool),
      mixMass c d x1 zeroMass m f ≤ mixMass c d w1 w2 m f :=
    dominate_mix c d r.1 r.2.1 x1 zeroMass w1 w2 dom (fun m f => n2.1.1 m f)
  have mem := le_refit Q hQ slack _ (refit_mk Q slack _ _ _ _ _ _ elig dom2 mh)
  have loss := scarce_arith c d v r.2.1 r.2.2.1 v1
  have wm := weight_min c d t slack r.1 r.2.1 r.2.2.1 ht hs r.2.2.2
  linarith

theorem refit_transfer_at {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hP : IsLaw P) (hQ : IsLaw Q)
    (slack : ℝ) (hs : 0 < slack) (w : M → (H → Bool) → ℝ)
    (full : M → (H → Bool) → Bool → Y → ℝ) (x : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (val : ℝ)
    (hfull : CondFull P w full (sSup (condFullSet P) - slack))
    (dom : ∀ m f, x m f ≤ w m f) (half : CondHalf P x e g val) :
    val ≤ sSup (condRefitSet Q slack) + 201 * lawDist P Q +
      min 1 (804 * lawDist P Q * Inv.inv slack) := by
  have hD := lawDist_nonneg P Q
  have hK := card_one Y
  refine Exists.elim (repair_pick P Q) (fun a r1 => Exists.elim r1 (fun b r => ?_))
  have small := weight_small a b (lawDist P Q) (Fintype.card Y : ℝ) r.2.1 r.2.2.1 hD hK
    r.2.2.2
  have rf := full_repair P Q hQ w full _ hfull a b r.1 r.2.1 r.2.2.1 (le_of_eq r.2.2.2)
  have rh := half_repair P Q hQ x e g val half a b r.1 r.2.1 r.2.2.1 (le_of_eq r.2.2.2)
  have near := full_stable Q P hQ hP
  rw [lawDist_comm Q P] at near
  have low : sSup (condFullSet Q) - slack - 402 * lawDist P Q ≤
      sSup (condFullSet P) - slack - lawDist P Q - b := by linarith
  have t0 : 0 ≤ 402 * lawDist P Q := by linarith
  have dom1 : ∀ (m : M) (f : H → Bool),
      mixMass a b x zeroMass m f ≤ mixMass a b w w m f :=
    dominate_mix a b r.1 r.2.1 x zeroMass w w dom (fun m f => hfull.1.1 m f)
  have res := refit_restore Q hQ slack (402 * lawDist P Q) hs t0 _ _ _ _ _ _
    (cond_full_weaken Q _ _ _ _ rf low) dom1 rh
  have scale : 2 * (402 * lawDist P Q) = 804 * lawDist P Q := by linarith
  rw [scale] at res
  linarith

theorem refit_transfer {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hP : IsLaw P) (hQ : IsLaw Q)
    (slack : ℝ) (hs : 0 < slack) (val : ℝ) (h : CondRefitFeasible P slack val) :
    val ≤ sSup (condRefitSet Q slack) + 201 * lawDist P Q +
      min 1 (804 * lawDist P Q * Inv.inv slack) :=
  Exists.elim h (fun w h1 => Exists.elim h1 (fun full h2 => Exists.elim h2 (fun x h3 =>
    Exists.elim h3 (fun e h4 => Exists.elim h4 (fun g h5 =>
      refit_transfer_at P Q hP hQ slack hs w full x e g val h5.1 h5.2.1 h5.2.2)))))

/-- Modulus of the refit optimum, with amplification by the inverse slack. -/
theorem refit_stable {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hP : IsLaw P) (hQ : IsLaw Q)
    (slack : ℝ) (hs : 0 < slack) :
    sSup (condRefitSet P slack) ≤ sSup (condRefitSet Q slack) + 201 * lawDist P Q +
      min 1 (804 * lawDist P Q * Inv.inv slack) := by
  refine csSup_le (refit_nonempty P hP slack hs) ?_
  intro v hv
  exact refit_transfer P Q hP hQ slack hs v hv

theorem gap_transport {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hP : IsLaw P) (hQ : IsLaw Q)
    (slack : ℝ) (hs : 0 < slack) :
    condGap P slack - condGap Q slack ≤
      402 * lawDist P Q + min 1 (804 * lawDist P Q * Inv.inv slack) := by
  have j := joint_stable P Q hP hQ
  have r := refit_stable Q P hQ hP slack hs
  rw [lawDist_comm Q P] at r
  unfold condGap
  linarith

/-- Two-sided modulus of the population gap over all families of class laws and every positive
    slack. This is the deterministic half of the plug-in upper bound. -/
theorem cond_gap_stable {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P Q : Y → M → H → ℝ) (hP : IsLaw P) (hQ : IsLaw Q)
    (slack : ℝ) (hs : 0 < slack) :
    abs (condGap P slack - condGap Q slack) ≤
      402 * lawDist P Q + min 1 (804 * lawDist P Q * Inv.inv slack) := by
  have up := gap_transport P Q hP hQ slack hs
  have down := gap_transport Q P hQ hP slack hs
  rw [lawDist_comm Q P] at down
  have low : -(402 * lawDist P Q + min 1 (804 * lawDist P Q * Inv.inv slack)) ≤
      condGap P slack - condGap Q slack := by linarith
  exact abs_le.mpr (And.intro low up)

end RefitDetection

namespace RefitDetection

/-! Statistical half of the upper bound. Empirical class laws are averages of cell indicators.
    Their expected distance from the truth is controlled through the second moment of centered
    sums of independent coordinates, and the deterministic modulus cond_gap_stable turns this
    into a uniform risk bound for the plug-in estimator. -/

theorem scale_left (a b c : ℝ) (ha : 0 ≤ a) (h : b ≤ c) : a * b ≤ a * c := by
  have d : 0 ≤ c - b := by linarith
  have e := mul_nonneg ha d
  linarith

theorem cancel_left (a x y : ℝ) (ha : 0 < a) (h : a * x ≤ a * y) : x ≤ y := by
  apply not_lt.mp
  intro g
  have d : 0 < x - y := by linarith
  have e := mul_pos ha d
  linarith

theorem one_le_prod (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x * y := by
  have a : 0 ≤ x - 1 := by linarith
  have b : 0 ≤ y - 1 := by linarith
  have e := mul_nonneg a b
  linarith

/-! Moments of independent coordinates with coordinate-dependent laws. -/

/-- The factor F at coordinate i and one elsewhere. -/
noncomputable def spot {I O : Type} [DecidableEq I] (i : I) (F : O → ℝ) (k : I) (o : O) : ℝ :=
  if k = i then F o else 1

theorem spot_same {I O : Type} [DecidableEq I] (i : I) (F : O → ℝ) (o : O) :
    spot i F i o = F o := by
  unfold spot
  exact if_pos rfl

theorem spot_other {I O : Type} [DecidableEq I] (i k : I) (F : O → ℝ) (o : O) (hk : k ≠ i) :
    spot i F k o = 1 := by
  unfold spot
  exact if_neg hk

theorem spot_weight {I O : Type} [Fintype I] [DecidableEq I] (i : I) (F : O → ℝ)
    (x : I → O) : sampleWeight (spot i F) x = F (x i) := by
  have s1 : sampleWeight (spot i F) x = ∏ k : I, spot i F k (x k) := rfl
  have s2 : ∏ k : I, spot i F k (x k) = spot i F i (x i) :=
    Finset.prod_eq_single i (fun k _ hk => spot_other i k F (x k) hk)
      (fun h => absurd (Finset.mem_univ i) h)
  exact s1.trans (s2.trans (spot_same i F (x i)))

/-- Marginal expectation of one coordinate. -/
theorem moment_one {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (p : I → O → ℝ) (hp : ∀ i, ∑ o, p i o = 1) (i : I) (F : O → ℝ) :
    ∑ x : I → O, sampleWeight p x * F (x i) = ∑ o : O, p i o * F o := by
  have h1 : ∀ x : I → O, sampleWeight p x * F (x i) =
      ∏ k : I, (p k (x k) * spot i F k (x k)) := by
    intro x
    have a := sampleWeight_mul p (spot i F) x
    rw [spot_weight i F x] at a
    exact a.symm
  have off : ∀ k : I, k ≠ i → ∑ o : O, p k o * spot i F k o = 1 := by
    intro k hk
    have e : ∑ o : O, p k o * spot i F k o = ∑ o : O, p k o :=
      Finset.sum_congr rfl (fun o _ => by rw [spot_other i k F o hk, mul_one])
    rw [e]
    exact hp k
  have h2 : ∏ k : I, ∑ o : O, p k o * spot i F k o = ∑ o : O, p i o * spot i F i o :=
    Finset.prod_eq_single i (fun k _ hk => off k hk)
      (fun h => absurd (Finset.mem_univ i) h)
  have s1 : ∑ x : I → O, sampleWeight p x * F (x i) =
      ∑ x : I → O, ∏ k : I, (p k (x k) * spot i F k (x k)) :=
    Finset.sum_congr rfl (fun x _ => h1 x)
  have s2 : ∑ x : I → O, ∏ k : I, (p k (x k) * spot i F k (x k)) =
      ∏ k : I, ∑ o : O, p k o * spot i F k o :=
    sum_prod (fun (k : I) (o : O) => p k o * spot i F k o)
  have s3 : ∑ o : O, p i o * spot i F i o = ∑ o : O, p i o * F o :=
    Finset.sum_congr rfl (fun o _ => by rw [spot_same i F o])
  exact s1.trans (s2.trans (h2.trans s3))

/-- Cross moments of distinct coordinates vanish when one factor is centered. -/
theorem moment_two {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (p : I → O → ℝ) (i j : I) (hij : i ≠ j) (F G : O → ℝ)
    (h0 : ∑ o : O, p i o * F o = 0) :
    ∑ x : I → O, sampleWeight p x * (F (x i) * G (x j)) = 0 := by
  have h1 : ∀ x : I → O, sampleWeight p x * (F (x i) * G (x j)) =
      ∏ k : I, (p k (x k) * (spot i F k (x k) * spot j G k (x k))) := by
    intro x
    have a := sampleWeight_mul p (fun (k : I) (o : O) => spot i F k o * spot j G k o) x
    have b := sampleWeight_mul (spot i F) (spot j G) x
    rw [spot_weight i F x, spot_weight j G x] at b
    rw [b] at a
    exact a.symm
  have h2 : ∑ o : O, p i o * (spot i F i o * spot j G i o) = 0 := by
    have e : ∑ o : O, p i o * (spot i F i o * spot j G i o) = ∑ o : O, p i o * F o :=
      Finset.sum_congr rfl (fun o _ => by
        rw [spot_same i F o, spot_other j i G o hij, mul_one])
    rw [e]
    exact h0
  have s1 : ∑ x : I → O, sampleWeight p x * (F (x i) * G (x j)) =
      ∑ x : I → O, ∏ k : I, (p k (x k) * (spot i F k (x k) * spot j G k (x k))) :=
    Finset.sum_congr rfl (fun x _ => h1 x)
  have s2 : ∑ x : I → O, ∏ k : I, (p k (x k) * (spot i F k (x k) * spot j G k (x k))) =
      ∏ k : I, ∑ o : O, p k o * (spot i F k o * spot j G k o) :=
    sum_prod (fun (k : I) (o : O) => p k o * (spot i F k o * spot j G k o))
  have s3 : ∏ k : I, ∑ o : O, p k o * (spot i F k o * spot j G k o) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h2
  exact s1.trans (s2.trans s3)

/-- Second moment of a sum of centered functions of independent coordinates. -/
theorem second_moment {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (p : I → O → ℝ) (hp : ∀ i, ∑ o, p i o = 1) (f : I → O → ℝ)
    (h0 : ∀ i, ∑ o, p i o * f i o = 0) :
    ∑ x : I → O, sampleWeight p x * ((∑ i : I, f i (x i)) * (∑ i : I, f i (x i))) =
      ∑ i : I, ∑ o : O, p i o * (f i o * f i o) := by
  have point : ∀ x : I → O,
      sampleWeight p x * ((∑ i : I, f i (x i)) * (∑ i : I, f i (x i))) =
        ∑ i : I, ∑ j : I, sampleWeight p x * (f i (x i) * f j (x j)) := by
    intro x
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
  have order : ∑ x : I → O, ∑ i : I, ∑ j : I, sampleWeight p x * (f i (x i) * f j (x j)) =
      ∑ i : I, ∑ j : I, ∑ x : I → O, sampleWeight p x * (f i (x i) * f j (x j)) := by
    have s1 : ∑ x : I → O, ∑ i : I, ∑ j : I, sampleWeight p x * (f i (x i) * f j (x j)) =
        ∑ i : I, ∑ x : I → O, ∑ j : I, sampleWeight p x * (f i (x i) * f j (x j)) :=
      Finset.sum_comm
    have s2 : ∑ i : I, ∑ x : I → O, ∑ j : I, sampleWeight p x * (f i (x i) * f j (x j)) =
        ∑ i : I, ∑ j : I, ∑ x : I → O, sampleWeight p x * (f i (x i) * f j (x j)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    exact s1.trans s2
  have diag : ∀ i : I, ∑ j : I, ∑ x : I → O, sampleWeight p x * (f i (x i) * f j (x j)) =
      ∑ o : O, p i o * (f i o * f i o) := by
    intro i
    have off : ∀ j : I, j ≠ i →
        ∑ x : I → O, sampleWeight p x * (f i (x i) * f j (x j)) = 0 := by
      intro j hj
      exact moment_two p i j (fun h => hj h.symm) (f i) (f j) (h0 i)
    have s1 : ∑ j : I, ∑ x : I → O, sampleWeight p x * (f i (x i) * f j (x j)) =
        ∑ x : I → O, sampleWeight p x * (f i (x i) * f i (x i)) :=
      Finset.sum_eq_single i (fun j _ hj => off j hj)
        (fun h => absurd (Finset.mem_univ i) h)
    have s2 : ∑ x : I → O, sampleWeight p x * (f i (x i) * f i (x i)) =
        ∑ o : O, p i o * (f i o * f i o) :=
      moment_one p hp i (fun o => f i o * f i o)
    exact s1.trans s2
  have s1 : ∑ x : I → O, sampleWeight p x * ((∑ i : I, f i (x i)) * (∑ i : I, f i (x i))) =
      ∑ x : I → O, ∑ i : I, ∑ j : I, sampleWeight p x * (f i (x i) * f j (x j)) :=
    Finset.sum_congr rfl (fun x _ => point x)
  have s3 : ∑ i : I, ∑ j : I, ∑ x : I → O, sampleWeight p x * (f i (x i) * f j (x j)) =
      ∑ i : I, ∑ o : O, p i o * (f i o * f i o) :=
    Finset.sum_congr rfl (fun i _ => diag i)
  exact s1.trans (order.trans s3)

/-! Elementary bounds for finite expectations. -/

theorem abs_square (r s : ℝ) : 2 * (r * abs s) ≤ s * s + r * r := by
  have a := mul_self_nonneg (abs s - r)
  have b := abs_mul_abs_self s
  linarith

/-- Mean absolute value from the second moment, in a form that needs no square root. -/
theorem mean_abs {W : Type} [Fintype W] (w S : W → ℝ) (hw : ∀ x, 0 ≤ w x)
    (w1 : ∑ x, w x = 1) (V r : ℝ) (hV : ∑ x, w x * (S x * S x) ≤ V) :
    2 * (r * ∑ x, w x * abs (S x)) ≤ V + r * r := by
  have pt : ∀ x : W, 2 * (r * (w x * abs (S x))) ≤
      1 * (w x * (S x * S x)) + (r * r) * w x := by
    intro x
    have a := scale_left (w x) (2 * (r * abs (S x))) (S x * S x + r * r) (hw x)
      (abs_square r (S x))
    linarith
  have total : ∑ x : W, 2 * (r * (w x * abs (S x))) ≤
      ∑ x : W, (1 * (w x * (S x * S x)) + (r * r) * w x) :=
    Finset.sum_le_sum (fun x _ => pt x)
  have lhsE : ∑ x : W, 2 * (r * (w x * abs (S x))) = 2 * (r * ∑ x, w x * abs (S x)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  have rhsE : ∑ x : W, (1 * (w x * (S x * S x)) + (r * r) * w x) =
      1 * (∑ x, w x * (S x * S x)) + (r * r) * (∑ x, w x) :=
    sum_combine 1 (r * r) (fun x => w x * (S x * S x)) w
  rw [w1] at rhsE
  linarith

theorem mean_le {W : Type} [Fintype W] (w g : W → ℝ) (hw : ∀ x, 0 ≤ w x)
    (w1 : ∑ x, w x = 1) (c : ℝ) (h : ∀ x, g x ≤ c) : ∑ x, w x * g x ≤ c := by
  have s1 : ∑ x, w x * g x ≤ ∑ x, w x * c :=
    Finset.sum_le_sum (fun x _ => scale_left (w x) (g x) c (hw x) (h x))
  exact le_trans s1 (le_of_eq (weight_const w w1 c))

theorem mean_scale {W : Type} [Fintype W] (w g d : W → ℝ) (hw : ∀ x, 0 ≤ w x) (c : ℝ)
    (h : ∀ x, g x ≤ c * d x) : ∑ x, w x * g x ≤ c * ∑ x, w x * d x := by
  have pt : ∀ x : W, w x * g x ≤ c * (w x * d x) := by
    intro x
    have a := scale_left (w x) (g x) (c * d x) (hw x) (h x)
    linarith
  have s1 : ∑ x, w x * g x ≤ ∑ x, c * (w x * d x) := Finset.sum_le_sum (fun x _ => pt x)
  have s2 : ∑ x, c * (w x * d x) = c * ∑ x, w x * d x := by rw [Finset.mul_sum]
  exact le_trans s1 (le_of_eq s2)

theorem mean_sum {W J : Type} [Fintype W] [Fintype J] (w : W → ℝ) (g : W → J → ℝ) (c : ℝ)
    (h : ∀ j, ∑ x, w x * g x j ≤ c) :
    ∑ x, w x * (∑ j, g x j) ≤ (Fintype.card J : ℝ) * c := by
  have s1 : ∑ x, w x * (∑ j, g x j) = ∑ x, ∑ j, w x * g x j :=
    Finset.sum_congr rfl (fun x _ => by rw [Finset.mul_sum])
  have s2 : ∑ x, ∑ j, w x * g x j = ∑ j, ∑ x, w x * g x j := Finset.sum_comm
  have s3 : ∑ j, ∑ x, w x * g x j ≤ ∑ _j : J, c := Finset.sum_le_sum (fun j _ => h j)
  have s4 : ∑ _j : J, c = (Fintype.card J : ℝ) * c := by simp
  exact le_trans (le_of_eq (s1.trans s2)) (le_trans s3 (le_of_eq s4))

theorem fin_const (n : ℕ) (c : ℝ) : ∑ _j : Fin n, c = (n : ℝ) * c := by
  simp

/-! Cell indicators. -/

noncomputable def flag {A : Type} [DecidableEq A] (a b : A) : ℝ := if a = b then 1 else 0

theorem flag_self {A : Type} [DecidableEq A] (a : A) : flag a a = 1 := by
  unfold flag
  exact if_pos rfl

theorem flag_ne {A : Type} [DecidableEq A] (a b : A) (h : a ≠ b) : flag a b = 0 := by
  unfold flag
  exact if_neg h

theorem flag_comm {A : Type} [DecidableEq A] (a b : A) : flag a b = flag b a := by
  cases Classical.em (a = b) with
  | inl h => rw [h]
  | inr h => rw [flag_ne a b h, flag_ne b a (fun e => h e.symm)]

theorem flag_range {A : Type} [DecidableEq A] (a b : A) : 0 ≤ flag a b ∧ flag a b ≤ 1 := by
  cases Classical.em (a = b) with
  | inl h =>
    rw [h, flag_self b]
    exact And.intro (by norm_num) (by norm_num)
  | inr h =>
    rw [flag_ne a b h]
    exact And.intro (by norm_num) (by norm_num)

theorem flag_pick {A : Type} [Fintype A] [DecidableEq A] (b : A) (G : A → ℝ) :
    ∑ a : A, flag a b * G a = G b := by
  have off : ∀ a : A, a ≠ b → flag a b * G a = 0 := by
    intro a ha
    rw [flag_ne a b ha, zero_mul]
  have s1 : ∑ a : A, flag a b * G a = flag b b * G b :=
    Finset.sum_eq_single b (fun a _ ha => off a ha)
      (fun h => absurd (Finset.mem_univ b) h)
  have s2 : flag b b * G b = G b := by rw [flag_self b, one_mul]
  exact s1.trans s2

theorem flag_sum {A : Type} [Fintype A] [DecidableEq A] (b : A) : ∑ a : A, flag a b = 1 := by
  have s1 : ∑ a : A, flag a b = ∑ a : A, flag a b * 1 :=
    Finset.sum_congr rfl (fun a _ => by rw [mul_one])
  have s2 : ∑ a : A, flag a b * 1 = 1 := flag_pick b (fun _ => (1 : ℝ))
  exact s1.trans s2

theorem flag_total {Y : Type} [Fintype Y] [DecidableEq Y] (n : ℕ) (y : Y) :
    ∑ i : Prod Y (Fin n), flag i.1 y = (n : ℝ) := by
  have inner : ∀ a : Y, ∑ _j : Fin n, flag a y = flag a y * (n : ℝ) := by
    intro a
    rw [fin_const n (flag a y)]
    exact mul_comm _ _
  have s1 : ∑ i : Prod Y (Fin n), flag i.1 y = ∑ a : Y, ∑ _j : Fin n, flag a y :=
    sum_pair_index (fun (a : Y) (_ : Fin n) => flag a y)
  have s2 : ∑ a : Y, ∑ _j : Fin n, flag a y = ∑ a : Y, flag a y * (n : ℝ) :=
    Finset.sum_congr rfl (fun a _ => inner a)
  have s3 : ∑ a : Y, flag a y * (n : ℝ) = (n : ℝ) := flag_pick y (fun _ => (n : ℝ))
  exact s1.trans (s2.trans s3)

/-- Indicator that an observed pair falls in the cell (m, h). -/
noncomputable def cellHit {M H : Type} [DecidableEq M] [DecidableEq H] (m : M) (h : H)
    (o : Prod M H) : ℝ := flag m o.1 * flag h o.2

theorem hit_range {M H : Type} [DecidableEq M] [DecidableEq H] (m : M) (h : H)
    (o : Prod M H) : 0 ≤ cellHit m h o ∧ cellHit m h o ≤ 1 := by
  have a := flag_range m o.1
  have b := flag_range h o.2
  have e := scale_left (flag m o.1) (flag h o.2) 1 a.1 b.2
  unfold cellHit
  exact And.intro (mul_nonneg a.1 b.1) (by linarith [a.2])

theorem hit_sum {M H : Type} [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (o : Prod M H) : ∑ m : M, ∑ h : H, cellHit m h o = 1 := by
  have inner : ∀ m : M, ∑ h : H, cellHit m h o = flag m o.1 := by
    intro m
    have s1 : ∑ h : H, cellHit m h o = ∑ h : H, flag m o.1 * flag h o.2 := rfl
    have s2 : ∑ h : H, flag m o.1 * flag h o.2 = flag m o.1 * ∑ h : H, flag h o.2 := by
      rw [Finset.mul_sum]
    have s3 : flag m o.1 * ∑ h : H, flag h o.2 = flag m o.1 := by
      rw [flag_sum o.2, mul_one]
    exact s1.trans (s2.trans s3)
  have t1 : ∑ m : M, ∑ h : H, cellHit m h o = ∑ m : M, flag m o.1 :=
    Finset.sum_congr rfl (fun m _ => inner m)
  exact t1.trans (flag_sum o.1)

theorem hit_mean {M H : Type} [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (q : M → H → ℝ) (m : M) (h : H) :
    ∑ o : Prod M H, q o.1 o.2 * cellHit m h o = q m h := by
  have inner : ∀ a : M, ∑ b : H, q a b * (flag m a * flag h b) = flag a m * q a h := by
    intro a
    have s1 : ∑ b : H, q a b * (flag m a * flag h b) =
        ∑ b : H, flag b h * (flag a m * q a b) :=
      Finset.sum_congr rfl (fun b _ => by
        rw [flag_comm m a, flag_comm h b]
        linarith)
    have s2 : ∑ b : H, flag b h * (flag a m * q a b) = flag a m * q a h :=
      flag_pick h (fun b => flag a m * q a b)
    exact s1.trans s2
  have t1 : ∑ o : Prod M H, q o.1 o.2 * cellHit m h o =
      ∑ a : M, ∑ b : H, q a b * (flag m a * flag h b) :=
    sum_pair_index (fun (a : M) (b : H) => q a b * (flag m a * flag h b))
  have t2 : ∑ a : M, ∑ b : H, q a b * (flag m a * flag h b) = ∑ a : M, flag a m * q a h :=
    Finset.sum_congr rfl (fun a _ => inner a)
  have t3 : ∑ a : M, flag a m * q a h = q m h := flag_pick m (fun a => q a h)
  exact t1.trans (t2.trans t3)

theorem law_total {Y M H : Type} [Fintype M] [Fintype H] (P : Y → M → H → ℝ) (hP : IsLaw P)
    (y : Y) : ∑ o : Prod M H, P y o.1 o.2 = 1 :=
  (sum_pair_index (P y)).trans (hP.2 y)

theorem law_le_one {Y M H : Type} [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (hP : IsLaw P) (y : Y) (m : M) (h : H) : P y m h ≤ 1 := by
  have total := law_total P hP y
  have mean := hit_mean (P y) m h
  have pt : ∀ o : Prod M H, P y o.1 o.2 * cellHit m h o ≤ P y o.1 o.2 := by
    intro o
    have e := scale_left (P y o.1 o.2) (cellHit m h o) 1 (hP.1 y o.1 o.2) (hit_range m h o).2
    linarith
  have bound : ∑ o : Prod M H, P y o.1 o.2 * cellHit m h o ≤ ∑ o : Prod M H, P y o.1 o.2 :=
    Finset.sum_le_sum (fun o _ => pt o)
  linarith

/-! Empirical class laws. -/

/-- Fraction of the n observations of class y that fall in the cell (m, h). -/
noncomputable def empLaw {Y M H : Type} [DecidableEq M] [DecidableEq H] (n : ℕ)
    (x : Prod Y (Fin n) → Prod M H) (y : Y) (m : M) (h : H) : ℝ :=
  Inv.inv (n : ℝ) * ∑ j : Fin n, cellHit m h (x (Prod.mk y j))

theorem emp_is_law {Y M H : Type} [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (n : ℕ) (hn : 1 ≤ n) (x : Prod Y (Fin n) → Prod M H) : IsLaw (empLaw n x) := by
  have n1 : (1 : ℝ) ≤ (n : ℝ) := one_le_cast n hn
  have n0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have cancel : Inv.inv (n : ℝ) * (n : ℝ) = 1 := inv_left_one (n : ℝ) (by
    intro z
    linarith)
  have nonneg : ∀ (y : Y) (m : M) (h : H), 0 ≤ empLaw n x y m h := by
    intro y m h
    unfold empLaw
    exact mul_nonneg (inv_nonneg.mpr n0)
      (Finset.sum_nonneg (fun j _ => (hit_range m h (x (Prod.mk y j))).1))
  have total : ∀ y : Y, ∑ m : M, ∑ h : H, empLaw n x y m h = 1 := by
    intro y
    have cols : ∑ m : M, ∑ h : H, ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) =
        (n : ℝ) * 1 := by
      have s1 : ∑ m : M, ∑ h : H, ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) =
          ∑ m : M, ∑ j : Fin n, ∑ h : H, cellHit m h (x (Prod.mk y j)) :=
        Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
      have s2 : ∑ m : M, ∑ j : Fin n, ∑ h : H, cellHit m h (x (Prod.mk y j)) =
          ∑ j : Fin n, ∑ m : M, ∑ h : H, cellHit m h (x (Prod.mk y j)) :=
        Finset.sum_comm
      have s3 : ∑ j : Fin n, ∑ m : M, ∑ h : H, cellHit m h (x (Prod.mk y j)) =
          ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_congr rfl (fun j _ => hit_sum (x (Prod.mk y j)))
      exact s1.trans (s2.trans (s3.trans (fin_const n 1)))
    have t1 : ∑ m : M, ∑ h : H, empLaw n x y m h =
        ∑ m : M, ∑ h : H, Inv.inv (n : ℝ) * ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) := rfl
    have t2 : ∑ m : M, ∑ h : H, Inv.inv (n : ℝ) * ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) =
        ∑ m : M, Inv.inv (n : ℝ) * ∑ h : H, ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) :=
      Finset.sum_congr rfl (fun m _ => by rw [Finset.mul_sum])
    have t3 : ∑ m : M, Inv.inv (n : ℝ) * ∑ h : H, ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) =
        Inv.inv (n : ℝ) * ∑ m : M, ∑ h : H, ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) := by
      rw [Finset.mul_sum]
    have t4 : Inv.inv (n : ℝ) * ∑ m : M, ∑ h : H, ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) =
        1 := by
      rw [cols, mul_one]
      exact cancel
    exact t1.trans (t2.trans (t3.trans t4))
  exact And.intro nonneg total

theorem emp_scale {Y M H : Type} [DecidableEq M] [DecidableEq H] (n : ℕ) (hn : 1 ≤ n)
    (x : Prod Y (Fin n) → Prod M H) (y : Y) (m : M) (h : H) :
    (n : ℝ) * empLaw n x y m h = ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) := by
  have n1 : (1 : ℝ) ≤ (n : ℝ) := one_le_cast n hn
  have cancel : (n : ℝ) * Inv.inv (n : ℝ) = 1 := inv_right_one (n : ℝ) (by
    intro z
    linarith)
  unfold empLaw
  have s1 : (n : ℝ) * (Inv.inv (n : ℝ) * ∑ j : Fin n, cellHit m h (x (Prod.mk y j))) =
      ((n : ℝ) * Inv.inv (n : ℝ)) * ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) :=
    (mul_assoc _ _ _).symm
  have s2 : ((n : ℝ) * Inv.inv (n : ℝ)) * ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) =
      ∑ j : Fin n, cellHit m h (x (Prod.mk y j)) := by
    rw [cancel, one_mul]
  exact s1.trans s2

/-- Joint law of one coordinate of the experiment with n pairs per class. -/
def pairLaw {Y M H : Type} (P : Y → M → H → ℝ) (n : ℕ) (i : Prod Y (Fin n))
    (o : Prod M H) : ℝ := P i.1 o.1 o.2

/-- Centered cell indicator, active only at the observations of class y. -/
noncomputable def dev {Y M H : Type} [DecidableEq Y] [DecidableEq M] [DecidableEq H]
    (P : Y → M → H → ℝ) (n : ℕ) (y : Y) (m : M) (h : H) (i : Prod Y (Fin n))
    (o : Prod M H) : ℝ :=
  flag i.1 y * (cellHit m h o - P i.1 m h)

theorem dev_center {Y M H : Type} [DecidableEq Y] [Fintype M] [DecidableEq M] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (n : ℕ) (y : Y) (m : M) (h : H)
    (i : Prod Y (Fin n)) :
    ∑ o : Prod M H, P i.1 o.1 o.2 * dev P n y m h i o = 0 := by
  have total := law_total P hP i.1
  have mean := hit_mean (P i.1) m h
  have pt : ∀ o : Prod M H, P i.1 o.1 o.2 * dev P n y m h i o =
      flag i.1 y * (P i.1 o.1 o.2 * cellHit m h o) +
        (-(flag i.1 y * P i.1 m h)) * P i.1 o.1 o.2 := by
    intro o
    unfold dev
    linarith
  have s1 : ∑ o : Prod M H, P i.1 o.1 o.2 * dev P n y m h i o =
      flag i.1 y * (∑ o : Prod M H, P i.1 o.1 o.2 * cellHit m h o) +
        (-(flag i.1 y * P i.1 m h)) * (∑ o : Prod M H, P i.1 o.1 o.2) :=
    total_combine (flag i.1 y) (-(flag i.1 y * P i.1 m h)) _ _ _ pt
  have s2 : flag i.1 y * (∑ o : Prod M H, P i.1 o.1 o.2 * cellHit m h o) +
        (-(flag i.1 y * P i.1 m h)) * (∑ o : Prod M H, P i.1 o.1 o.2) = 0 := by
    rw [mean, total]
    linarith
  exact s1.trans s2

theorem square_bound (f c p : ℝ) (f0 : 0 ≤ f) (f1 : f ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) : (f * (c - p)) * (f * (c - p)) ≤ f := by
  have a : 0 ≤ 1 - (c - p) := by linarith
  have b : 0 ≤ 1 + (c - p) := by linarith
  have s : (c - p) * (c - p) ≤ 1 := by
    have e := mul_nonneg a b
    linarith
  have g := scale_left f f 1 f0 f1
  have t := scale_left (f * f) ((c - p) * (c - p)) 1 (mul_nonneg f0 f0) s
  linarith

theorem dev_square {Y M H : Type} [DecidableEq Y] [Fintype M] [DecidableEq M] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (n : ℕ) (y : Y) (m : M) (h : H)
    (i : Prod Y (Fin n)) (o : Prod M H) :
    dev P n y m h i o * dev P n y m h i o ≤ flag i.1 y := by
  have a := flag_range i.1 y
  have b := hit_range m h o
  have p0 := hP.1 i.1 m h
  have p1 := law_le_one P hP i.1 m h
  unfold dev
  exact square_bound (flag i.1 y) (cellHit m h o) (P i.1 m h) a.1 a.2 b.1 b.2 p0 p1

/-- Total variance of the centered count, at most the number of observations of one class. -/
theorem dev_variance {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (n : ℕ) (y : Y) (m : M)
    (h : H) :
    ∑ i : Prod Y (Fin n), ∑ o : Prod M H,
      P i.1 o.1 o.2 * (dev P n y m h i o * dev P n y m h i o) ≤ (n : ℝ) := by
  have one : ∀ i : Prod Y (Fin n), ∑ o : Prod M H,
      P i.1 o.1 o.2 * (dev P n y m h i o * dev P n y m h i o) ≤ flag i.1 y := by
    intro i
    have s1 : ∑ o : Prod M H, P i.1 o.1 o.2 * (dev P n y m h i o * dev P n y m h i o) ≤
        ∑ o : Prod M H, P i.1 o.1 o.2 * flag i.1 y :=
      Finset.sum_le_sum (fun o _ => scale_left (P i.1 o.1 o.2)
        (dev P n y m h i o * dev P n y m h i o) (flag i.1 y) (hP.1 i.1 o.1 o.2)
        (dev_square P hP n y m h i o))
    have s2 : ∑ o : Prod M H, P i.1 o.1 o.2 * flag i.1 y = flag i.1 y :=
      weight_const (fun o : Prod M H => P i.1 o.1 o.2) (law_total P hP i.1) (flag i.1 y)
    exact le_trans s1 (le_of_eq s2)
  have t1 : ∑ i : Prod Y (Fin n), ∑ o : Prod M H,
      P i.1 o.1 o.2 * (dev P n y m h i o * dev P n y m h i o) ≤
        ∑ i : Prod Y (Fin n), flag i.1 y := Finset.sum_le_sum (fun i _ => one i)
  exact le_trans t1 (le_of_eq (flag_total n y))

/-- The centered count is n times the error of the empirical cell probability. -/
theorem dev_sum {Y M H : Type} [Fintype Y] [DecidableEq Y] [DecidableEq M] [DecidableEq H]
    (n : ℕ) (hn : 1 ≤ n) (P : Y → M → H → ℝ) (x : Prod Y (Fin n) → Prod M H) (y : Y) (m : M)
    (h : H) :
    ∑ i : Prod Y (Fin n), dev P n y m h i (x i) =
      (n : ℝ) * (empLaw n x y m h - P y m h) := by
  have inner : ∀ a : Y,
      ∑ j : Fin n, flag a y * (cellHit m h (x (Prod.mk a j)) - P a m h) =
        flag a y * ((∑ j : Fin n, cellHit m h (x (Prod.mk a j))) - (n : ℝ) * P a m h) := by
    intro a
    have pt : ∀ j : Fin n, flag a y * (cellHit m h (x (Prod.mk a j)) - P a m h) =
        flag a y * cellHit m h (x (Prod.mk a j)) + (-(flag a y * P a m h)) * 1 := by
      intro j
      linarith
    have e : ∑ j : Fin n, flag a y * (cellHit m h (x (Prod.mk a j)) - P a m h) =
        flag a y * (∑ j : Fin n, cellHit m h (x (Prod.mk a j))) +
          (-(flag a y * P a m h)) * (∑ _j : Fin n, (1 : ℝ)) :=
      total_combine (flag a y) (-(flag a y * P a m h)) _ _ (fun _ : Fin n => (1 : ℝ)) pt
    rw [fin_const n 1] at e
    linarith
  have s1 : ∑ i : Prod Y (Fin n), dev P n y m h i (x i) =
      ∑ a : Y, ∑ j : Fin n, flag a y * (cellHit m h (x (Prod.mk a j)) - P a m h) :=
    sum_pair_index (fun (a : Y) (j : Fin n) =>
      flag a y * (cellHit m h (x (Prod.mk a j)) - P a m h))
  have s2 : ∑ a : Y, ∑ j : Fin n, flag a y * (cellHit m h (x (Prod.mk a j)) - P a m h) =
      ∑ a : Y, flag a y *
        ((∑ j : Fin n, cellHit m h (x (Prod.mk a j))) - (n : ℝ) * P a m h) :=
    Finset.sum_congr rfl (fun a _ => inner a)
  have s3 : ∑ a : Y, flag a y *
        ((∑ j : Fin n, cellHit m h (x (Prod.mk a j))) - (n : ℝ) * P a m h) =
      (∑ j : Fin n, cellHit m h (x (Prod.mk y j))) - (n : ℝ) * P y m h :=
    flag_pick y (fun a =>
      (∑ j : Fin n, cellHit m h (x (Prod.mk a j))) - (n : ℝ) * P a m h)
  have s4 : (∑ j : Fin n, cellHit m h (x (Prod.mk y j))) - (n : ℝ) * P y m h =
      (n : ℝ) * (empLaw n x y m h - P y m h) := by
    have e := emp_scale n hn x y m h
    linarith
  exact s1.trans (s2.trans (s3.trans s4))

theorem error_arith (root n E : ℝ) (rpos : 0 < root) (hroot : root * root = n)
    (h : 2 * (root * (n * E)) ≤ n + root * root) : E ≤ Inv.inv root := by
  have cancel : root * Inv.inv root = 1 := inv_right_one root (by
    intro z
    linarith)
  have sq : 0 < root * root := mul_pos rpos rpos
  rw [← hroot] at h
  have one : root * E ≤ 1 := by
    apply cancel_left (root * root) (root * E) 1 sq
    linarith
  apply cancel_left root E (Inv.inv root) rpos
  rw [cancel]
  exact one

/-- Expected absolute error of one empirical cell probability. Here root is the square root
    of n. -/
theorem emp_error {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (n : ℕ) (hn : 1 ≤ n)
    (root : ℝ) (rpos : 0 < root) (hroot : root * root = (n : ℝ)) (y : Y) (m : M) (h : H) :
    ∑ x : Prod Y (Fin n) → Prod M H,
      sampleWeight (pairLaw P n) x * abs (empLaw n x y m h - P y m h) ≤ Inv.inv root := by
  have n0 : (0 : ℝ) ≤ (n : ℝ) := by
    have n1 := one_le_cast n hn
    linarith
  have second : ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x *
      ((∑ i : Prod Y (Fin n), dev P n y m h i (x i)) *
        (∑ i : Prod Y (Fin n), dev P n y m h i (x i))) ≤ (n : ℝ) :=
    le_trans (le_of_eq (second_moment (pairLaw P n) (fun i => law_total P hP i.1)
      (dev P n y m h) (fun i => dev_center P hP n y m h i)))
      (dev_variance P hP n y m h)
  have base : 2 * (root * ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x *
      abs (∑ i : Prod Y (Fin n), dev P n y m h i (x i))) ≤ (n : ℝ) + root * root :=
    mean_abs (sampleWeight (pairLaw P n))
      (fun x : Prod Y (Fin n) → Prod M H => ∑ i : Prod Y (Fin n), dev P n y m h i (x i))
      (fun x => sampleWeight_nonneg (pairLaw P n) (fun i o => hP.1 i.1 o.1 o.2) x)
      (sampleWeight_sum (pairLaw P n) (fun i => law_total P hP i.1)) (n : ℝ) root second
  have scale : ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x *
      abs (∑ i : Prod Y (Fin n), dev P n y m h i (x i)) =
      (n : ℝ) * ∑ x : Prod Y (Fin n) → Prod M H,
        sampleWeight (pairLaw P n) x * abs (empLaw n x y m h - P y m h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [dev_sum n hn P x y m h, abs_mul, abs_of_nonneg n0]
    linarith
  rw [scale] at base
  exact error_arith root (n : ℝ) _ rpos hroot base

/-- Number of joint cells of a class, a free symbol and a response. -/
noncomputable def cellCount (Y M H : Type) [Fintype Y] [Fintype M] [Fintype H] : ℝ :=
  (Fintype.card Y : ℝ) * ((Fintype.card M : ℝ) * (Fintype.card H : ℝ))

theorem cell_count_one (Y M H : Type) [Fintype Y] [Fintype M] [Fintype H] [Nonempty Y]
    [Nonempty M] [Nonempty H] : 1 ≤ cellCount Y M H := by
  have a := card_one Y
  have b := card_one M
  have c := card_one H
  have bc := one_le_prod (Fintype.card M : ℝ) (Fintype.card H : ℝ) b c
  unfold cellCount
  exact one_le_prod _ _ a bc

/-- Expected distance between the empirical class laws and the truth. -/
theorem emp_distance {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (n : ℕ) (hn : 1 ≤ n)
    (root : ℝ) (rpos : 0 < root) (hroot : root * root = (n : ℝ)) :
    ∑ x : Prod Y (Fin n) → Prod M H,
      sampleWeight (pairLaw P n) x * lawDist (empLaw n x) P ≤
        cellCount Y M H * Inv.inv root := by
  have lay1 : ∀ (y : Y) (m : M),
      ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x *
        (∑ h : H, abs (empLaw n x y m h - P y m h)) ≤
          (Fintype.card H : ℝ) * Inv.inv root :=
    fun y m => mean_sum (sampleWeight (pairLaw P n))
      (fun (x : Prod Y (Fin n) → Prod M H) (h : H) => abs (empLaw n x y m h - P y m h))
      (Inv.inv root) (fun h => emp_error P hP n hn root rpos hroot y m h)
  have lay2 : ∀ y : Y,
      ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x *
        (∑ m : M, ∑ h : H, abs (empLaw n x y m h - P y m h)) ≤
          (Fintype.card M : ℝ) * ((Fintype.card H : ℝ) * Inv.inv root) :=
    fun y => mean_sum (sampleWeight (pairLaw P n))
      (fun (x : Prod Y (Fin n) → Prod M H) (m : M) =>
        ∑ h : H, abs (empLaw n x y m h - P y m h))
      ((Fintype.card H : ℝ) * Inv.inv root) (fun m => lay1 y m)
  have lay3 : ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x *
        (∑ y : Y, ∑ m : M, ∑ h : H, abs (empLaw n x y m h - P y m h)) ≤
          (Fintype.card Y : ℝ) *
            ((Fintype.card M : ℝ) * ((Fintype.card H : ℝ) * Inv.inv root)) :=
    mean_sum (sampleWeight (pairLaw P n))
      (fun (x : Prod Y (Fin n) → Prod M H) (y : Y) =>
        ∑ m : M, ∑ h : H, abs (empLaw n x y m h - P y m h))
      ((Fintype.card M : ℝ) * ((Fintype.card H : ℝ) * Inv.inv root)) (fun y => lay2 y)
  have s1 : ∑ x : Prod Y (Fin n) → Prod M H,
        sampleWeight (pairLaw P n) x * lawDist (empLaw n x) P =
      ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x *
        (∑ y : Y, ∑ m : M, ∑ h : H, abs (empLaw n x y m h - P y m h)) := rfl
  have s2 : (Fintype.card Y : ℝ) *
        ((Fintype.card M : ℝ) * ((Fintype.card H : ℝ) * Inv.inv root)) =
      cellCount Y M H * Inv.inv root := by
    unfold cellCount
    linarith
  exact le_trans (le_of_eq s1) (le_trans lay3 (le_of_eq s2))

/-! The plug-in estimator and its uniform risk. -/

/-- Population gap of the empirical class laws. -/
noncomputable def plugIn {Y M H : Type} [Fintype Y] [Fintype M] [DecidableEq M] [Fintype H]
    [DecidableEq H] (n : ℕ) (slack : ℝ) (x : Prod Y (Fin n) → Prod M H) : ℝ :=
  condGap (empLaw n x) slack

theorem plugin_point {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (n : ℕ)
    (hn : 1 ≤ n) (x : Prod Y (Fin n) → Prod M H) (slack : ℝ) (hs : 0 < slack)
    (hs1 : slack ≤ 1) :
    abs (plugIn n slack x - condGap P slack) ≤ 1 ∧
      abs (plugIn n slack x - condGap P slack) ≤
        (1206 * Inv.inv slack) * lawDist (empLaw n x) P := by
  have hQ : IsLaw (empLaw n x) := emp_is_law n hn x
  have a := cond_gap_range (empLaw n x) hQ slack hs
  have b := cond_gap_range P hP slack hs
  have st := cond_gap_stable (empLaw n x) P hQ hP slack hs
  have d0 := lawDist_nonneg (empLaw n x) P
  have cancel : slack * Inv.inv slack = 1 := inv_right_one slack (by
    intro z
    linarith)
  have j1 : 1 ≤ Inv.inv slack := by
    apply cancel_left slack 1 (Inv.inv slack) hs
    rw [cancel]
    linarith
  have cap := min_le_right (1 : ℝ) (804 * lawDist (empLaw n x) P * Inv.inv slack)
  have grow := scale_left (lawDist (empLaw n x) P) 1 (Inv.inv slack) d0 j1
  unfold plugIn
  exact And.intro
    (abs_le.mpr (And.intro (by linarith [a.1, b.2]) (by linarith [a.2, b.1])))
    (by linarith)

/-- Uniform risk of the plug-in estimator over all families of class laws, for slack at most
    one. Here root is the square root of n. -/
theorem plugin_upper {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (n : ℕ)
    (hn : 1 ≤ n) (root : ℝ) (rpos : 0 < root) (hroot : root * root = (n : ℝ)) (slack : ℝ)
    (hs : 0 < slack) (hs1 : slack ≤ 1) (cells : 1 ≤ cellCount Y M H) :
    condRisk P n slack (plugIn n slack) ≤
      (1206 * cellCount Y M H) * min 1 (Inv.inv (slack * root)) := by
  have w0 : ∀ x : Prod Y (Fin n) → Prod M H, 0 ≤ sampleWeight (pairLaw P n) x :=
    fun x => sampleWeight_nonneg (pairLaw P n) (fun i o => hP.1 i.1 o.1 o.2) x
  have w1 : ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x = 1 :=
    sampleWeight_sum (pairLaw P n) (fun i => law_total P hP i.1)
  have form : condRisk P n slack (plugIn n slack) =
      ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x *
        abs (plugIn n slack x - condGap P slack) := rfl
  have one : ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x *
        abs (plugIn n slack x - condGap P slack) ≤ 1 :=
    mean_le (sampleWeight (pairLaw P n))
      (fun x : Prod Y (Fin n) → Prod M H => abs (plugIn n slack x - condGap P slack)) w0 w1 1
      (fun x => (plugin_point P hP n hn x slack hs hs1).1)
  have far : ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x *
        abs (plugIn n slack x - condGap P slack) ≤
      (1206 * Inv.inv slack) * ∑ x : Prod Y (Fin n) → Prod M H,
        sampleWeight (pairLaw P n) x * lawDist (empLaw n x) P :=
    mean_scale (sampleWeight (pairLaw P n))
      (fun x : Prod Y (Fin n) → Prod M H => abs (plugIn n slack x - condGap P slack))
      (fun x : Prod Y (Fin n) → Prod M H => lawDist (empLaw n x) P) w0 (1206 * Inv.inv slack)
      (fun x => (plugin_point P hP n hn x slack hs hs1).2)
  have avg := emp_distance P hP n hn root rpos hroot
  have j0 : 0 ≤ Inv.inv slack := inv_nonneg.mpr (le_of_lt hs)
  have k0 : 0 ≤ 1206 * Inv.inv slack := by linarith
  have near := scale_left (1206 * Inv.inv slack) _ _ k0 avg
  have expand : Inv.inv (slack * root) = Inv.inv slack * Inv.inv root := by
    rw [mul_inv]
  rw [form]
  cases le_total 1 (Inv.inv (slack * root)) with
  | inl g =>
    rw [min_eq_left g]
    linarith
  | inr g =>
    rw [min_eq_right g, expand]
    linarith

/-! Matching bounds. -/

/-- Matching minimax bounds for the conditional population gap from n independent pairs per
    class. The lower bound is attained by class laws whose joint probabilities are all at least
    eta. The upper bound is attained by the plug-in estimator, uniformly over every family of
    class laws. The constants depend only on the alphabets. The number root is the nonnegative
    square root of n, which exists by exists_root. -/
theorem cond_minimax_matching {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (labels : 2 ≤ Fintype.card Y)
    (frees : 1 ≤ Fintype.card M) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (lo : ℝ) => Exists fun (hi : ℝ) => Exists fun (slack0 : ℝ) =>
      Exists fun (eta : ℝ) =>
      0 < lo ∧ 0 < hi ∧ 0 < slack0 ∧ 0 < eta ∧
      ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → root * root = (n : ℝ) →
        0 < slack → slack ≤ slack0 →
        (∀ est : (Prod Y (Fin n) → Prod M H) → ℝ, Exists fun (P : Y → M → H → ℝ) =>
          IsLaw P ∧ (∀ (y : Y) (m : M) (h : H), eta ≤ P y m h) ∧
            lo * min 1 (Inv.inv (slack * root)) ≤ condRisk P n slack est) ∧
        (Exists fun (est : (Prod Y (Fin n) → Prod M H) → ℝ) =>
          ∀ P : Y → M → H → ℝ, IsLaw P →
            condRisk P n slack est ≤ hi * min 1 (Inv.inv (slack * root))) := by
  have hY : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  have hM : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have hH : Nonempty H := Nonempty.intro a
  have cells : 1 ≤ cellCount Y M H := cell_count_one Y M H
  have hi0 : 0 < 1206 * cellCount Y M H := by linarith
  have begin0 := cond_minimax_lower labels frees a b c ab ac bc
  cases begin0 with
  | intro lo h1 =>
    cases h1 with
    | intro s0 h2 =>
      cases h2 with
      | intro eta h3 =>
        have low := h3.2.2.2
        have main : ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → root * root = (n : ℝ) →
            0 < slack → slack ≤ min s0 1 →
            (∀ est : (Prod Y (Fin n) → Prod M H) → ℝ, Exists fun (P : Y → M → H → ℝ) =>
              IsLaw P ∧ (∀ (y : Y) (m : M) (h : H), eta ≤ P y m h) ∧
                lo * min 1 (Inv.inv (slack * root)) ≤ condRisk P n slack est) ∧
            (Exists fun (est : (Prod Y (Fin n) → Prod M H) → ℝ) =>
              ∀ P : Y → M → H → ℝ, IsLaw P →
                condRisk P n slack est ≤
                  (1206 * cellCount Y M H) * min 1 (Inv.inv (slack * root))) := by
          intro n root slack hn r0 hroot hs hs0
          have n1 : (1 : ℝ) ≤ (n : ℝ) := one_le_cast n hn
          have rpos : 0 < root := by
            apply not_le.mp
            intro r1
            have r2 : root = 0 := le_antisymm r1 r0
            rw [r2] at hroot
            linarith
          have pos : 0 < slack * root := mul_pos hs rpos
          have hs1 : slack ≤ s0 := le_trans hs0 (min_le_left s0 1)
          have hs2 : slack ≤ 1 := le_trans hs0 (min_le_right s0 1)
          have pair := low n root slack hn r0 (le_of_eq hroot.symm) (le_of_lt hs) hs1
          have below : ∀ est : (Prod Y (Fin n) → Prod M H) → ℝ,
              Exists fun (P : Y → M → H → ℝ) =>
                IsLaw P ∧ (∀ (y : Y) (m : M) (h : H), eta ≤ P y m h) ∧
                  lo * min 1 (Inv.inv (slack * root)) ≤ condRisk P n slack est := by
            intro est
            cases pair with
            | intro P0 q0 =>
              cases q0 with
              | intro P1 q =>
                have bound := q.2.2.2.2 est
                rw [rate_eq_min slack root pos] at bound
                cases le_total (condRisk P0 n slack est) (condRisk P1 n slack est) with
                | inl g =>
                  rw [max_eq_right g] at bound
                  exact Exists.intro P1 (And.intro q.2.1 (And.intro q.2.2.2.1 bound))
                | inr g =>
                  rw [max_eq_left g] at bound
                  exact Exists.intro P0 (And.intro q.1 (And.intro q.2.2.1 bound))
          have above : Exists fun (est : (Prod Y (Fin n) → Prod M H) → ℝ) =>
              ∀ P : Y → M → H → ℝ, IsLaw P →
                condRisk P n slack est ≤
                  (1206 * cellCount Y M H) * min 1 (Inv.inv (slack * root)) :=
            Exists.intro (plugIn n slack) (fun P hP =>
              plugin_upper P hP n hn root rpos hroot slack hs hs2 cells)
          exact And.intro below above
        exact Exists.intro lo (Exists.intro (1206 * cellCount Y M H)
          (Exists.intro (min s0 1) (Exists.intro eta
            (And.intro h3.1 (And.intro hi0 (And.intro (lt_min h3.2.1 zero_lt_one)
              (And.intro h3.2.2.1 main)))))))

/-! The minimax value as an infimum over estimators of the smallest uniform risk bound. -/

/-- Some estimator has risk at most c under every family of class laws. -/
def RiskBound (Y M H : Type) [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (n : ℕ) (slack c : ℝ) : Prop :=
  Exists fun (est : (Prod Y (Fin n) → Prod M H) → ℝ) =>
    ∀ P : Y → M → H → ℝ, IsLaw P → condRisk P n slack est ≤ c

/-- Infimum over estimators of the supremum over class laws of the expected absolute error. -/
noncomputable def minimaxRisk (Y M H : Type) [Fintype Y] [DecidableEq Y] [Fintype M]
    [Fintype H] [DecidableEq H] (n : ℕ) (slack : ℝ) : ℝ :=
  sInf (Set.ofPred (RiskBound Y M H n slack))

theorem inf_sandwich (p : ℝ → Prop) (r t : ℝ) (mem : p t) (low : ∀ c, p c → r ≤ c) :
    r ≤ sInf (Set.ofPred p) ∧ sInf (Set.ofPred p) ≤ t := by
  have hne : Set.Nonempty (Set.ofPred p) := Exists.intro t mem
  have bdd : BddBelow (Set.ofPred p) := Exists.intro r (fun c hc => low c hc)
  exact And.intro (le_csInf hne (fun c hc => low c hc)) (csInf_le bdd mem)

/-- The minimax risk for the refitting gap has order min (1, 1 / (slack * sqrt n)) when the
    slack is below a constant that depends only on the alphabets. -/
theorem minimax_rate {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (labels : 2 ≤ Fintype.card Y)
    (frees : 1 ≤ Fintype.card M) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (lo : ℝ) => Exists fun (hi : ℝ) => Exists fun (slack0 : ℝ) =>
      0 < lo ∧ 0 < hi ∧ 0 < slack0 ∧
      ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → root * root = (n : ℝ) →
        0 < slack → slack ≤ slack0 →
        lo * min 1 (Inv.inv (slack * root)) ≤ minimaxRisk Y M H n slack ∧
          minimaxRisk Y M H n slack ≤ hi * min 1 (Inv.inv (slack * root)) := by
  have base := cond_minimax_matching labels frees a b c ab ac bc
  cases base with
  | intro lo h1 =>
    cases h1 with
    | intro hi h2 =>
      cases h2 with
      | intro slack0 h3 =>
        cases h3 with
        | intro eta h4 =>
          have main : ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root →
              root * root = (n : ℝ) → 0 < slack → slack ≤ slack0 →
              lo * min 1 (Inv.inv (slack * root)) ≤ minimaxRisk Y M H n slack ∧
                minimaxRisk Y M H n slack ≤ hi * min 1 (Inv.inv (slack * root)) := by
            intro n root slack hn r0 hroot hs hs0
            have both := h4.2.2.2.2 n root slack hn r0 hroot hs hs0
            have low : ∀ t : ℝ, RiskBound Y M H n slack t →
                lo * min 1 (Inv.inv (slack * root)) ≤ t := by
              intro t ht
              unfold RiskBound at ht
              cases ht with
              | intro est he =>
                have found := both.1 est
                cases found with
                | intro P hq =>
                  exact le_trans hq.2.2 (he P hq.1)
            exact inf_sandwich (RiskBound Y M H n slack)
              (lo * min 1 (Inv.inv (slack * root))) (hi * min 1 (Inv.inv (slack * root)))
              both.2 low
          exact Exists.intro lo (Exists.intro hi (Exists.intro slack0
            (And.intro h4.1 (And.intro h4.2.1 (And.intro h4.2.2.1 main)))))

/-! Existence of the square root used in the rate, from completeness of the real line. -/

theorem exists_sup (p : ℝ → Prop) (t0 : ℝ) (h0 : p t0) (U : ℝ) (hU : ∀ t, p t → t ≤ U) :
    Exists fun (s : ℝ) => (∀ t, p t → t ≤ s) ∧ ∀ V : ℝ, (∀ t, p t → t ≤ V) → s ≤ V := by
  have hne : Set.Nonempty (Set.ofPred p) := Exists.intro t0 h0
  have bdd : BddAbove (Set.ofPred p) := Exists.intro U (fun t ht => hU t ht)
  exact Exists.intro (sSup (Set.ofPred p))
    (And.intro (fun t ht => le_csSup bdd ht)
      (fun V hV => csSup_le hne (fun t ht => hV t ht)))

theorem exists_step (den D : ℝ) (hd : 0 < den) (hD : 0 < D) :
    Exists fun (e : ℝ) => 0 < e ∧ e * den = D := by
  have cancel : Inv.inv den * den = 1 := inv_left_one den (by
    intro z
    linarith)
  have value : D * Inv.inv den * den = D := by
    rw [mul_assoc, cancel, mul_one]
  exact Exists.intro (D * Inv.inv den) (And.intro (mul_pos hD (inv_pos.mpr hd)) value)

theorem root_upper (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (h : t * t ≤ x) : t ≤ x + 1 := by
  apply not_lt.mp
  intro g
  have a : 0 ≤ t - 1 := by linarith
  have b := mul_nonneg ht a
  linarith

/-- Every nonnegative real has a nonnegative square root, so the quantifier over root in the
    matching theorems is never vacuous. -/
theorem exists_root (x : ℝ) (hx : 0 ≤ x) :
    Exists fun (r : ℝ) => 0 ≤ r ∧ r * r = x := by
  have start : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) * 0 ≤ x := And.intro (le_refl 0) (by linarith)
  have sup := exists_sup (fun t : ℝ => 0 ≤ t ∧ t * t ≤ x) 0 start (x + 1)
    (fun t ht => root_upper x t hx ht.1 ht.2)
  cases sup with
  | intro s hs =>
    have top : ∀ t : ℝ, 0 ≤ t → t * t ≤ x → t ≤ s :=
      fun t t0 t1 => hs.1 t (And.intro t0 t1)
    have least : ∀ V : ℝ, (∀ t : ℝ, 0 ≤ t → t * t ≤ x → t ≤ V) → s ≤ V :=
      fun V hV => hs.2 V (fun t ht => hV t ht.1 ht.2)
    have s0 : 0 ≤ s := top 0 start.1 start.2
    have den : 0 < 2 * s + 1 := by linarith
    have above : s * s ≤ x := by
      apply not_lt.mp
      intro g
      have gap : 0 < s * s - x := by linarith
      have step := exists_step (2 * s + 1) (s * s - x) den gap
      cases step with
      | intro e he =>
        have e0 := he.1
        have e1 := he.2
        have cap : s ≤ s - e := by
          apply least (s - e)
          intro t t0 tx
          apply not_lt.mp
          intro far
          have sq := mul_self_nonneg (s - t)
          have sc := scale_left (2 * s) (s - t) e (by linarith) (by linarith)
          linarith
        linarith
    have below : x ≤ s * s := by
      apply not_lt.mp
      intro g
      have gap : 0 < x - s * s := by linarith
      have den2 : 0 < 2 * s + 1 + (x - s * s) := by linarith
      have step := exists_step (2 * s + 1 + (x - s * s)) (x - s * s) den2 gap
      cases step with
      | intro e he =>
        have e0 := he.1
        have e1 := he.2
        have room : 0 ≤ 2 * s + (x - s * s) := by linarith
        have extra := mul_nonneg (le_of_lt e0) room
        have small : e ≤ x - s * s := by linarith
        have sc := scale_left e e (x - s * s) (le_of_lt e0) small
        have more : s + e ≤ s := top (s + e) (by linarith) (by linarith)
        linarith
    exact Exists.intro s (And.intro s0 (le_antisymm above below))

end RefitDetection

namespace RefitDetection

/-! Extinction of the gap. A scarce policy extends to a full lottery that dominates its
    purchases and reproduces its outputs. The gap therefore vanishes as soon as the slack covers
    the difference between the full and the joint optimum, in particular for slack at least one
    half. It also vanishes for every positive slack when one bit identifies the response. -/

theorem spike_sum {A : Type} [Fintype A] [DecidableEq A] (b : A) (F : A → ℝ) (c : ℝ) :
    ∑ a : A, (F a + flag a b * c) = (∑ a : A, F a) + c := by
  have h : ∑ a : A, flag a b * c = c := flag_pick b (fun _ => c)
  have s : ∑ a : A, (F a + flag a b * c) = (∑ a : A, F a) + ∑ a : A, flag a b * c := by
    rw [Finset.sum_add_distrib]
  rw [s, h]

/-- The question whose answer is the same at every response. -/
def trivialQ {H : Type} (_h : H) : Bool := true

/-- Purchase masses with the unpaid mass moved to the trivial question. -/
noncomputable def fillMass {Y M H : Type} [Fintype Y] [Fintype H]
    (x : M → (H → Bool) → ℝ) (g : M → Y → ℝ) (m : M) (f : H → Bool) : ℝ :=
  x m f + flag f trivialQ * ∑ y, g m y

/-- Decoder masses with the unpaid outputs attached to the trivial question. -/
noncomputable def fillDec {Y M H : Type} [Fintype H]
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (m : M) (f : H → Bool) (k : Bool)
    (y : Y) : ℝ :=
  e m f k y + flag f trivialQ * g m y

theorem fill_masses {Y M H : Type} [Fintype Y] [Fintype H] (x : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (mass : Masses x e)
    (hg : ∀ m y, 0 ≤ g m y) : Masses (fillMass x g) (fillDec e g) := by
  have h1 : ∀ (m : M) (f : H → Bool), 0 ≤ fillMass x g m f := by
    intro m f
    have a1 : 0 ≤ x m f := mass.1 m f
    have a2 : 0 ≤ ∑ y, g m y := Finset.sum_nonneg (fun y _ => hg m y)
    have a3 : 0 ≤ flag f trivialQ * ∑ y, g m y := mul_nonneg (flag_range f trivialQ).1 a2
    have a4 : 0 ≤ x m f + flag f trivialQ * ∑ y, g m y := add_nonneg a1 a3
    exact a4
  have h2 : ∀ (m : M) (f : H → Bool) (k : Bool) (y : Y), 0 ≤ fillDec e g m f k y := by
    intro m f k y
    have a1 : 0 ≤ e m f k y := mass.2.1 m f k y
    have a3 : 0 ≤ flag f trivialQ * g m y := mul_nonneg (flag_range f trivialQ).1 (hg m y)
    have a4 : 0 ≤ e m f k y + flag f trivialQ * g m y := add_nonneg a1 a3
    exact a4
  have h3 : ∀ (m : M) (f : H → Bool) (k : Bool),
      ∑ y, fillDec e g m f k y = fillMass x g m f := by
    intro m f k
    have b1 : ∑ y, (e m f k y + flag f trivialQ * g m y) =
        (∑ y, e m f k y) + ∑ y, flag f trivialQ * g m y := by
      rw [Finset.sum_add_distrib]
    have b2 : ∑ y, flag f trivialQ * g m y = flag f trivialQ * ∑ y, g m y := by
      rw [Finset.mul_sum]
    have b3 : ∑ y, e m f k y = x m f := mass.2.2 m f k
    have b4 : ∑ y, (e m f k y + flag f trivialQ * g m y) =
        x m f + flag f trivialQ * ∑ y, g m y := by
      rw [b1, b2, b3]
    exact b4
  exact And.intro h1 (And.intro h2 h3)

theorem fill_lottery {Y M H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (x : M → (H → Bool) → ℝ) (g : M → Y → ℝ)
    (hs : ∀ m, ∑ y, g m y = 1 - ∑ f : H → Bool, x m f) (m : M) :
    ∑ f : H → Bool, fillMass x g m f = 1 := by
  have h : ∑ f : H → Bool, (x m f + flag f trivialQ * ∑ y, g m y) =
      (∑ f : H → Bool, x m f) + ∑ y, g m y :=
    spike_sum (trivialQ : H → Bool) (x m) (∑ y, g m y)
  have h2 : ∑ y, g m y = 1 - ∑ f : H → Bool, x m f := hs m
  have h3 : ∑ f : H → Bool, (x m f + flag f trivialQ * ∑ y, g m y) = 1 := by
    rw [h, h2]
    linarith
  exact h3

theorem fill_dominates {Y M H : Type} [Fintype Y] [Fintype H] (x : M → (H → Bool) → ℝ)
    (g : M → Y → ℝ) (hg : ∀ m y, 0 ≤ g m y) (m : M) (f : H → Bool) :
    x m f ≤ fillMass x g m f := by
  have a2 : 0 ≤ ∑ y, g m y := Finset.sum_nonneg (fun y _ => hg m y)
  have a3 : 0 ≤ flag f trivialQ * ∑ y, g m y := mul_nonneg (flag_range f trivialQ).1 a2
  have a4 : x m f ≤ x m f + flag f trivialQ * ∑ y, g m y := by linarith
  exact a4

theorem fill_act {Y M H : Type} [Fintype H] [DecidableEq H]
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (y : Y) (m : M) (h : H) :
    act noFree (fillDec e g) y m h = act g e y m h := by
  have s : ∑ f : H → Bool, (e m f (f h) y + flag f trivialQ * g m y) =
      (∑ f : H → Bool, e m f (f h) y) + g m y :=
    spike_sum (trivialQ : H → Bool) (fun f => e m f (f h) y) (g m y)
  have l : act noFree (fillDec e g) y m h =
      0 + ∑ f : H → Bool, (e m f (f h) y + flag f trivialQ * g m y) := rfl
  have r : act g e y m h = g m y + ∑ f : H → Bool, e m f (f h) y := rfl
  rw [l, r, s]
  linarith

theorem fill_success {Y M H : Type} [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (y : Y) :
    condSuccess P noFree (fillDec e g) y = condSuccess P g e y := by
  have same : act noFree (fillDec e g) y = act g e y :=
    funext (fun (m : M) => funext (fun (h : H) => fill_act e g y m h))
  have c : pairMean (P y) (act noFree (fillDec e g) y) = pairMean (P y) (act g e y) := by
    rw [same]
  exact c

/-- Every scarce policy is the thinning of a full lottery with the same class successes. -/
theorem fill_full {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (g : M → Y → ℝ) (v : ℝ) (h : CondHalf P x e g v) :
    CondFull P (fillMass x g) (fillDec e g) v := by
  have same : condSuccess P noFree (fillDec e g) = condSuccess P g e :=
    funext (fun (y : Y) => fill_success P e g y)
  have c : CondCeiling P (condSuccess P noFree (fillDec e g)) := by
    rw [same]
    exact h.2.2.2.2.1
  have l : ∀ y, v ≤ condSuccess P noFree (fillDec e g) y := by
    intro y
    rw [fill_success P e g y]
    exact h.2.2.2.2.2 y
  exact And.intro (fill_masses x e g h.1 h.2.1)
    (And.intro (fill_lottery x g h.2.2.1) (And.intro c l))

/-- Using a full policy with probability one half and the free Bayes rule otherwise is a
    feasible half-budget policy. -/
theorem half_of_full {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P)
    (w : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (v : ℝ)
    (h : CondFull P w e v) :
    CondHalf P (mixMass (1 / 2) (1 / 2) w zeroMass) (mixDec (1 / 2) (1 / 2) e zeroDec)
      (mixFree (1 / 2) (1 / 2) noFree (bayes P)) (v / 2) := by
  have a0 : (0 : ℝ) ≤ 1 / 2 := by linarith
  have a1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by linarith
  have m1 : Masses (mixMass (1 / 2) (1 / 2) w zeroMass)
      (mixDec (1 / 2) (1 / 2) e zeroDec) :=
    masses_mix (1 / 2) (1 / 2) a0 a0 w zeroMass e zeroDec h.1 zero_masses
  have g0 : ∀ (m : M) (y : Y), 0 ≤ mixFree (1 / 2) (1 / 2) noFree (bayes P) m y := by
    intro m y
    exact mix_nonneg (1 / 2) (1 / 2) (noFree m y) (bayes P m y) a0 a0 (noFree_nonneg m y)
      ((bayes_free P).1 m y)
  have g1 : ∀ m : M, ∑ y, mixFree (1 / 2) (1 / 2) noFree (bayes P) m y =
      1 - ∑ f : H → Bool, mixMass (1 / 2) (1 / 2) w zeroMass m f := by
    intro m
    exact free_mix_total (1 / 2) (1 / 2) a1 w zeroMass noFree (bayes P)
      (fun t => noFree_total w h.2.1 t) (fun t => bayes_total P t) m
  have each : ∀ y : Y, spendAt P w y ≤ 1 := by
    intro y
    exact mean_le_one P hP y (fun m _ => ∑ f : H → Bool, w m f)
      (fun m _ => le_of_eq (h.2.1 m))
  have tot : ∑ y, spendAt P w y ≤ (Fintype.card Y : ℝ) := by
    have s1 : ∑ y, spendAt P w y ≤ ∑ _y : Y, (1 : ℝ) :=
      Finset.sum_le_sum (fun y _ => each y)
    have s2 : ∑ _y : Y, (1 : ℝ) = (Fintype.card Y : ℝ) := by simp
    exact le_trans s1 (le_of_eq s2)
  have bud : ∑ y, spendAt P (mixMass (1 / 2) (1 / 2) w zeroMass) y ≤
      (Fintype.card Y : ℝ) * (1 / 2) := by
    have s := spend_mix P (1 / 2) (1 / 2) w zeroMass
    have z := spend_zero P
    rw [s, z]
    linarith
  have suc : ∀ y, condSuccess P (mixFree (1 / 2) (1 / 2) noFree (bayes P))
      (mixDec (1 / 2) (1 / 2) e zeroDec) y =
      1 / 2 * condSuccess P noFree e y + 1 / 2 * condSuccess P (bayes P) zeroDec y := by
    intro y
    exact success_mix P (1 / 2) (1 / 2) noFree (bayes P) e zeroDec y
  have cb : CondCeiling P (condSuccess P (bayes P) zeroDec) :=
    bayes_ceiling P (condSuccess P (bayes P) zeroDec) (fun y => scarce_bayes P y)
  have ce : CondCeiling P (condSuccess P (mixFree (1 / 2) (1 / 2) noFree (bayes P))
      (mixDec (1 / 2) (1 / 2) e zeroDec)) :=
    ceiling_combine P (1 / 2) (1 / 2) a0 a0 a1
      (condSuccess P (mixFree (1 / 2) (1 / 2) noFree (bayes P))
        (mixDec (1 / 2) (1 / 2) e zeroDec))
      (condSuccess P noFree e) (condSuccess P (bayes P) zeroDec) suc h.2.2.1 cb
  have low : ∀ y, v / 2 ≤ condSuccess P (mixFree (1 / 2) (1 / 2) noFree (bayes P))
      (mixDec (1 / 2) (1 / 2) e zeroDec) y := by
    intro y
    have l1 : v ≤ condSuccess P noFree e y := h.2.2.2 y
    have l2 : 0 ≤ bayesAt P y := bayesAt_nonneg P hP y
    rw [suc y, scarce_bayes P y]
    linarith
  exact And.intro m1 (And.intro g0 (And.intro g1 (And.intro bud (And.intro ce low))))

/-- The joint half-budget optimum is at least half of the full-review optimum. -/
theorem full_le_twice {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) :
    sSup (condFullSet P) ≤ 2 * sSup (condJointSet P) := by
  apply csSup_le (full_nonempty P hP)
  intro v hv
  have hf : CondFullFeasible P v := hv
  unfold CondFullFeasible at hf
  cases hf with
  | intro w hw =>
    cases hw with
    | intro e he =>
      have j : v / 2 ≤ sSup (condJointSet P) :=
        le_joint P hP (v / 2) (joint_mk P (mixMass (1 / 2) (1 / 2) w zeroMass)
          (mixDec (1 / 2) (1 / 2) e zeroDec) (mixFree (1 / 2) (1 / 2) noFree (bayes P))
          (v / 2) (half_of_full P hP w e v he))
      linarith

theorem near_joint {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (eps : ℝ)
    (he : 0 < eps) :
    Exists fun (v : ℝ) => CondJointFeasible P v ∧ sSup (condJointSet P) - eps ≤ v := by
  apply Classical.byContradiction
  intro hn
  have top : sSup (condJointSet P) ≤ sSup (condJointSet P) - eps := by
    apply csSup_le (joint_nonempty P hP)
    intro v hv
    have hf : CondJointFeasible P v := hv
    cases le_total (sSup (condJointSet P) - eps) v with
    | inl h => exact False.elim (hn (Exists.intro v (And.intro hf h)))
    | inr h => exact h
  linarith

/-- A joint policy that misses eligibility by t can be refitted at loss min (1, 2 t / slack). -/
theorem joint_to_refit {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack t : ℝ)
    (hs : 0 < slack) (ht : 0 ≤ t) (v : ℝ) (h : CondJointFeasible P v)
    (near : sSup (condFullSet P) - slack - t ≤ v) :
    v ≤ sSup (condRefitSet P slack) + min 1 (2 * t * Inv.inv slack) := by
  unfold CondJointFeasible at h
  cases h with
  | intro x hx =>
    cases hx with
    | intro e he =>
      cases he with
      | intro g hg =>
        have full : CondFull P (fillMass x g) (fillDec e g)
            (sSup (condFullSet P) - slack - t) :=
          cond_full_weaken P (fillMass x g) (fillDec e g) v
            (sSup (condFullSet P) - slack - t) (fill_full P x e g v hg) near
        exact refit_restore P hP slack t hs ht (fillMass x g) (fillDec e g) x e g v full
          (fill_dominates x g hg.2.1) hg

theorem loss_arith (J R eps i v m : ℝ) (low : J - eps ≤ v) (step : v ≤ R + m)
    (cap : m ≤ 2 * eps * i) (tie : eps * (2 + 4 * i) = J - R) : J ≤ R := by
  have wide : eps * (2 + 4 * i) = 2 * eps + 2 * (2 * eps * i) := by linarith
  rw [wide] at tie
  linarith

/-- Refitting loses nothing once the slack covers the difference between the full and the joint
    optimum. Attainment of the optima is not needed. -/
theorem refit_lossless {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 < slack) (room : sSup (condFullSet P) - slack ≤ sSup (condJointSet P)) :
    sSup (condJointSet P) ≤ sSup (condRefitSet P slack) := by
  apply Classical.byContradiction
  intro hn
  have gt : sSup (condRefitSet P slack) < sSup (condJointSet P) := not_le.mp hn
  have ipos : 0 < Inv.inv slack := inv_pos.mpr hs
  have den : 0 < 2 + 4 * Inv.inv slack := by linarith
  have dif : 0 < sSup (condJointSet P) - sSup (condRefitSet P slack) := by linarith
  cases exists_step (2 + 4 * Inv.inv slack)
      (sSup (condJointSet P) - sSup (condRefitSet P slack)) den dif with
  | intro eps he =>
    have epos : 0 < eps := he.1
    have tie : eps * (2 + 4 * Inv.inv slack) =
        sSup (condJointSet P) - sSup (condRefitSet P slack) := he.2
    cases near_joint P hP eps epos with
    | intro v hv =>
      have low : sSup (condJointSet P) - eps ≤ v := hv.2
      have near : sSup (condFullSet P) - slack - eps ≤ v := by linarith
      have step : v ≤ sSup (condRefitSet P slack) + min 1 (2 * eps * Inv.inv slack) :=
        joint_to_refit P hP slack eps hs (le_of_lt epos) v hv.1 near
      have cap : min 1 (2 * eps * Inv.inv slack) ≤ 2 * eps * Inv.inv slack :=
        min_le_right 1 (2 * eps * Inv.inv slack)
      exact hn (loss_arith (sSup (condJointSet P)) (sSup (condRefitSet P slack)) eps
        (Inv.inv slack) v (min 1 (2 * eps * Inv.inv slack)) low step cap tie)

theorem gap_of_le {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 < slack) (up : sSup (condJointSet P) ≤ sSup (condRefitSet P slack)) :
    condGap P slack = 0 := by
  have low : 0 ≤ condGap P slack := (cond_gap_range P hP slack hs).1
  have val : condGap P slack = sSup (condJointSet P) - sSup (condRefitSet P slack) := rfl
  have top : condGap P slack ≤ 0 := by
    rw [val]
    linarith
  exact le_antisymm top low

/-- Law-specific extinction criterion for the refitting gap. -/
theorem gap_extinct {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 < slack) (room : sSup (condFullSet P) - slack ≤ sSup (condJointSet P)) :
    condGap P slack = 0 :=
  gap_of_le P hP slack hs (refit_lossless P hP slack hs room)

/-- For slack at least one half the gap vanishes for every family of class laws. -/
theorem gap_half_slack {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 1 / 2 ≤ slack) : condGap P slack = 0 := by
  have pos : 0 < slack := by linarith
  have twice : sSup (condFullSet P) ≤ 2 * sSup (condJointSet P) := full_le_twice P hP
  have one : sSup (condFullSet P) ≤ 1 := by
    apply csSup_le (full_nonempty P hP)
    intro v hv
    have hf : CondFullFeasible P v := hv
    exact full_le_one P hP v hf
  have room : sSup (condFullSet P) - slack ≤ sSup (condJointSet P) := by linarith
  exact gap_extinct P hP slack pos room

/-! Responses identified by one bit. Every purchase can then use the identifying question. -/

/-- All purchased mass moved to the question q. -/
noncomputable def bitMass {M H : Type} [Fintype H] [DecidableEq H] (q : H → Bool)
    (x : M → (H → Bool) → ℝ) (m : M) (f : H → Bool) : ℝ :=
  flag f q * ∑ t : H → Bool, x m t

/-- Decoder masses that recover the response from the answer to q and then imitate e. -/
noncomputable def bitDec {Y M H : Type} [Fintype H] [DecidableEq H] (q : H → Bool)
    (r : Bool → H) (e : M → (H → Bool) → Bool → Y → ℝ) (m : M) (f : H → Bool) (k : Bool)
    (y : Y) : ℝ :=
  flag f q * ∑ t : H → Bool, e m t (t (r k)) y

theorem bit_masses {Y M H : Type} [Fintype Y] [Fintype H] [DecidableEq H] (q : H → Bool)
    (r : Bool → H) (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ)
    (mass : Masses x e) : Masses (bitMass q x) (bitDec q r e) := by
  have h1 : ∀ (m : M) (f : H → Bool), 0 ≤ bitMass q x m f := by
    intro m f
    have a2 : 0 ≤ ∑ t : H → Bool, x m t := Finset.sum_nonneg (fun t _ => mass.1 m t)
    have a3 : 0 ≤ flag f q * ∑ t : H → Bool, x m t := mul_nonneg (flag_range f q).1 a2
    exact a3
  have h2 : ∀ (m : M) (f : H → Bool) (k : Bool) (y : Y), 0 ≤ bitDec q r e m f k y := by
    intro m f k y
    have a2 : 0 ≤ ∑ t : H → Bool, e m t (t (r k)) y :=
      Finset.sum_nonneg (fun t _ => mass.2.1 m t (t (r k)) y)
    have a3 : 0 ≤ flag f q * ∑ t : H → Bool, e m t (t (r k)) y :=
      mul_nonneg (flag_range f q).1 a2
    exact a3
  have h3 : ∀ (m : M) (f : H → Bool) (k : Bool),
      ∑ y, bitDec q r e m f k y = bitMass q x m f := by
    intro m f k
    have s1 : ∑ y, ∑ t : H → Bool, e m t (t (r k)) y =
        ∑ t : H → Bool, ∑ y, e m t (t (r k)) y := by
      exact Finset.sum_comm
    have s2 : ∑ t : H → Bool, ∑ y, e m t (t (r k)) y = ∑ t : H → Bool, x m t :=
      Finset.sum_congr rfl (fun t _ => mass.2.2 m t (t (r k)))
    have s3 : ∑ y, flag f q * ∑ t : H → Bool, e m t (t (r k)) y =
        flag f q * ∑ y, ∑ t : H → Bool, e m t (t (r k)) y := by
      rw [Finset.mul_sum]
    have s4 : ∑ y, flag f q * ∑ t : H → Bool, e m t (t (r k)) y =
        flag f q * ∑ t : H → Bool, x m t := by
      rw [s3, s1, s2]
    exact s4
  exact And.intro h1 (And.intro h2 h3)

theorem bit_total {M H : Type} [Fintype H] [DecidableEq H] (q : H → Bool)
    (x : M → (H → Bool) → ℝ) (m : M) :
    ∑ f : H → Bool, bitMass q x m f = ∑ f : H → Bool, x m f := by
  have h : ∑ f : H → Bool, flag f q * ∑ t : H → Bool, x m t = ∑ t : H → Bool, x m t :=
    flag_pick q (fun _ => ∑ t : H → Bool, x m t)
  exact h

theorem bit_act {Y M H : Type} [Fintype H] [DecidableEq H] (q : H → Bool) (r : Bool → H)
    (inv : ∀ h, r (q h) = h) (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (y : Y)
    (m : M) (h : H) : act g (bitDec q r e) y m h = act g e y m h := by
  have s : ∑ f : H → Bool, flag f q * ∑ t : H → Bool, e m t (t (r (f h))) y =
      ∑ t : H → Bool, e m t (t (r (q h))) y :=
    flag_pick q (fun f => ∑ t : H → Bool, e m t (t (r (f h))) y)
  have l : act g (bitDec q r e) y m h =
      g m y + ∑ f : H → Bool, flag f q * ∑ t : H → Bool, e m t (t (r (f h))) y := rfl
  have k : act g e y m h = g m y + ∑ t : H → Bool, e m t (t h) y := rfl
  rw [l, s, inv h, k]

theorem bit_success {Y M H : Type} [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (q : H → Bool) (r : Bool → H) (inv : ∀ h, r (q h) = h)
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (y : Y) :
    condSuccess P g (bitDec q r e) y = condSuccess P g e y := by
  have same : act g (bitDec q r e) y = act g e y :=
    funext (fun (m : M) => funext (fun (h : H) => bit_act q r inv e g y m h))
  have c : pairMean (P y) (act g (bitDec q r e) y) = pairMean (P y) (act g e y) := by
    rw [same]
  exact c

theorem bit_spend {Y M H : Type} [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (q : H → Bool) (x : M → (H → Bool) → ℝ) (y : Y) :
    spendAt P (bitMass q x) y = spendAt P x y := by
  have same : (fun (m : M) (_ : H) => ∑ f : H → Bool, bitMass q x m f) =
      (fun (m : M) (_ : H) => ∑ f : H → Bool, x m f) :=
    funext (fun (m : M) => funext (fun (_ : H) => bit_total q x m))
  have c : pairMean (P y) (fun (m : M) (_ : H) => ∑ f : H → Bool, bitMass q x m f) =
      pairMean (P y) (fun (m : M) (_ : H) => ∑ f : H → Bool, x m f) :=
    congrArg (pairMean (P y)) same
  exact c

theorem bit_full {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (q : H → Bool) (r : Bool → H) (inv : ∀ h, r (q h) = h)
    (w : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (v : ℝ)
    (h : CondFull P w e v) : CondFull P (bitMass q w) (bitDec q r e) v := by
  have same : condSuccess P noFree (bitDec q r e) = condSuccess P noFree e :=
    funext (fun (y : Y) => bit_success P q r inv e noFree y)
  have c : CondCeiling P (condSuccess P noFree (bitDec q r e)) := by
    rw [same]
    exact h.2.2.1
  have l : ∀ y, v ≤ condSuccess P noFree (bitDec q r e) y := by
    intro y
    rw [bit_success P q r inv e noFree y]
    exact h.2.2.2 y
  have t : ∀ m : M, ∑ f : H → Bool, bitMass q w m f = 1 := by
    intro m
    exact Eq.trans (bit_total q w m) (h.2.1 m)
  exact And.intro (bit_masses q r w e h.1) (And.intro t (And.intro c l))

theorem bit_half {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (q : H → Bool) (r : Bool → H) (inv : ∀ h, r (q h) = h)
    (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (v : ℝ)
    (h : CondHalf P x e g v) : CondHalf P (bitMass q x) (bitDec q r e) g v := by
  have same : condSuccess P g (bitDec q r e) = condSuccess P g e :=
    funext (fun (y : Y) => bit_success P q r inv e g y)
  have c : CondCeiling P (condSuccess P g (bitDec q r e)) := by
    rw [same]
    exact h.2.2.2.2.1
  have l : ∀ y, v ≤ condSuccess P g (bitDec q r e) y := by
    intro y
    rw [bit_success P q r inv e g y]
    exact h.2.2.2.2.2 y
  have t : ∀ m : M, ∑ y, g m y = 1 - ∑ f : H → Bool, bitMass q x m f := by
    intro m
    rw [bit_total q x m]
    exact h.2.2.1 m
  have old : ∑ y, spendAt P x y ≤ (Fintype.card Y : ℝ) * (1 / 2) := h.2.2.2.1
  have tot : ∑ y, spendAt P (bitMass q x) y = ∑ y, spendAt P x y :=
    Finset.sum_congr rfl (fun y _ => bit_spend P q x y)
  have bud : ∑ y, spendAt P (bitMass q x) y ≤ (Fintype.card Y : ℝ) * (1 / 2) :=
    le_trans (le_of_eq tot) old
  exact And.intro (bit_masses q r x e h.1)
    (And.intro h.2.1 (And.intro t (And.intro bud (And.intro c l))))

/-- If one question identifies the response, every joint policy is a feasible refit. -/
theorem bit_refit {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (q : H → Bool)
    (r : Bool → H) (inv : ∀ h, r (q h) = h) (slack : ℝ) (hs : 0 < slack) (v : ℝ)
    (h : CondJointFeasible P v) : CondRefitFeasible P slack v := by
  unfold CondJointFeasible at h
  cases h with
  | intro x hx =>
    cases hx with
    | intro e he =>
      cases he with
      | intro g hg =>
        cases near_full P hP slack hs with
        | intro v0 h0 =>
          have n0 : sSup (condFullSet P) - slack / 2 ≤ v0 := h0.2
          have hf : CondFullFeasible P v0 := h0.1
          unfold CondFullFeasible at hf
          cases hf with
          | intro w hw0 =>
            cases hw0 with
            | intro e0 hw =>
              have dom : ∀ (m : M) (f : H → Bool), bitMass q x m f ≤ bitMass q w m f := by
                intro m f
                have pos : 0 ≤ ∑ y, g m y := Finset.sum_nonneg (fun y _ => hg.2.1 m y)
                have t1 : ∑ y, g m y = 1 - ∑ t : H → Bool, x m t := hg.2.2.1 m
                have t2 : ∑ t : H → Bool, w m t = 1 := hw.2.1 m
                have t3 : ∑ t : H → Bool, x m t ≤ ∑ t : H → Bool, w m t := by linarith
                have t4 : flag f q * ∑ t : H → Bool, x m t ≤
                    flag f q * ∑ t : H → Bool, w m t :=
                  scale_left (flag f q) (∑ t : H → Bool, x m t) (∑ t : H → Bool, w m t)
                    (flag_range f q).1 t3
                exact t4
              have near : sSup (condFullSet P) - slack ≤ v0 := by linarith
              have full : CondFull P (bitMass q w) (bitDec q r e0)
                  (sSup (condFullSet P) - slack) :=
                cond_full_weaken P (bitMass q w) (bitDec q r e0) v0
                  (sSup (condFullSet P) - slack) (bit_full P q r inv w e0 v0 hw) near
              exact refit_mk P slack (bitMass q w) (bitDec q r e0) (bitMass q x)
                (bitDec q r e) g v full dom (bit_half P q r inv x e g v hg)

theorem gap_one_bit {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (q : H → Bool)
    (r : Bool → H) (inv : ∀ h, r (q h) = h) (slack : ℝ) (hs : 0 < slack) :
    condGap P slack = 0 := by
  have up : sSup (condJointSet P) ≤ sSup (condRefitSet P slack) := by
    apply csSup_le (joint_nonempty P hP)
    intro v hv
    have hj : CondJointFeasible P v := hv
    exact le_refit P hP slack v (bit_refit P hP q r inv slack hs v hj)
  exact gap_of_le P hP slack hs up

/-- With at most two response symbols the gap vanishes at every positive slack. The symbols a
    and b may coincide. -/
theorem gap_two_symbols {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (a b : H)
    (two : ∀ h : H, Or (h = a) (h = b)) (slack : ℝ) (hs : 0 < slack) :
    condGap P slack = 0 := by
  have inv : ∀ h : H, pick a b (isoQ a h) = h := by
    intro h
    cases Classical.em (h = a) with
    | inl ha =>
      have t : isoQ a h = true := decide_eq_true ha
      rw [t, pick_true]
      exact ha.symm
    | inr ha =>
      have t : isoQ a h = false := decide_eq_false ha
      rw [t, pick_false]
      cases two h with
      | inl h1 => exact False.elim (ha h1)
      | inr h1 => exact h1.symm
  exact gap_one_bit P hP (isoQ a) (pick a b) inv slack hs

/-! Consequences for estimation. -/

theorem risk_exact {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (n : ℕ) (slack : ℝ)
    (est : (Prod Y (Fin n) → Prod M H) → ℝ) (same : ∀ x, est x = condGap P slack) :
    condRisk P n slack est = 0 := by
  have z : ∀ x : Prod Y (Fin n) → Prod M H,
      sampleWeight (pairLaw P n) x * abs (est x - condGap P slack) = 0 := by
    intro x
    rw [same x, sub_self, abs_zero, mul_zero]
  have s : ∑ x : Prod Y (Fin n) → Prod M H,
      sampleWeight (pairLaw P n) x * abs (est x - condGap P slack) = 0 :=
    Finset.sum_eq_zero (fun x _ => z x)
  exact s

theorem cond_risk_nonneg {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (n : ℕ) (slack : ℝ)
    (est : (Prod Y (Fin n) → Prod M H) → ℝ) : 0 ≤ condRisk P n slack est := by
  have w : ∀ x : Prod Y (Fin n) → Prod M H, 0 ≤ sampleWeight (pairLaw P n) x := by
    intro x
    exact sampleWeight_nonneg (pairLaw P n) (fun i o => hP.1 i.1 o.1 o.2) x
  have s : 0 ≤ ∑ x : Prod Y (Fin n) → Prod M H,
      sampleWeight (pairLaw P n) x * abs (est x - condGap P slack) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (w x) (abs_nonneg (est x - condGap P slack)))
  exact s

/-- Uniform risk of the plug-in estimator at every positive slack. -/
theorem plugin_upper_all {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (n : ℕ)
    (hn : 1 ≤ n) (root : ℝ) (rpos : 0 < root) (hroot : root * root = (n : ℝ)) (slack : ℝ)
    (hs : 0 < slack) (cells : 1 ≤ cellCount Y M H) :
    condRisk P n slack (plugIn n slack) ≤
      (1206 * cellCount Y M H) * min 1 (Inv.inv (slack * root)) := by
  cases le_total slack 1 with
  | inl h => exact plugin_upper P hP n hn root rpos hroot slack hs h cells
  | inr h =>
    have half : 1 / 2 ≤ slack := by linarith
    have same : ∀ x : Prod Y (Fin n) → Prod M H, plugIn n slack x = condGap P slack := by
      intro x
      have t1 : plugIn n slack x = 0 :=
        gap_half_slack (empLaw n x) (emp_is_law n hn x) slack half
      have t2 : condGap P slack = 0 := gap_half_slack P hP slack half
      rw [t1, t2]
    have z : condRisk P n slack (plugIn n slack) = 0 :=
      risk_exact P n slack (plugIn n slack) same
    have p1 : 0 < slack * root := mul_pos hs rpos
    have p2 : 0 ≤ min 1 (Inv.inv (slack * root)) :=
      le_min zero_le_one (le_of_lt (inv_pos.mpr p1))
    have p3 : 0 ≤ 1206 * cellCount Y M H := by linarith
    rw [z]
    exact mul_nonneg p3 p2

theorem exists_law (Y M H : Type) [Fintype M] [Fintype H] (frees : 1 ≤ Fintype.card M)
    (resp : 1 ≤ Fintype.card H) : Exists fun (P : Y → M → H → ℝ) => IsLaw P := by
  have h : IsLaw (prodLaw (unif M) (fun (_ : Y) => unif H)) :=
    prod_is_law (unif M) (fun m => le_of_lt (unif_pos M frees m)) (unif_sum M frees)
      (fun (_ : Y) => unif H) (fun _ t => le_of_lt (unif_pos H resp t))
      (fun _ => unif_sum H resp)
  exact Exists.intro (prodLaw (unif M) (fun (_ : Y) => unif H)) h

theorem minimax_between {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (frees : 1 ≤ Fintype.card M) (resp : 1 ≤ Fintype.card H) (n : ℕ)
    (slack c : ℝ) (mem : RiskBound Y M H n slack c) :
    0 ≤ minimaxRisk Y M H n slack ∧ minimaxRisk Y M H n slack ≤ c := by
  have low : ∀ t : ℝ, RiskBound Y M H n slack t → 0 ≤ t := by
    intro t ht
    unfold RiskBound at ht
    cases ht with
    | intro est hest =>
      cases exists_law Y M H frees resp with
      | intro P hP =>
        exact le_trans (cond_risk_nonneg P hP n slack est) (hest P hP)
  exact inf_sandwich (RiskBound Y M H n slack) 0 c mem low

/-- If the gap vanishes for every family of class laws, so does the minimax risk. -/
theorem minimax_of_zero {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (frees : 1 ≤ Fintype.card M) (resp : 1 ≤ Fintype.card H) (n : ℕ)
    (slack : ℝ) (zero : ∀ P : Y → M → H → ℝ, IsLaw P → condGap P slack = 0) :
    minimaxRisk Y M H n slack = 0 := by
  have all : ∀ P : Y → M → H → ℝ, IsLaw P → condRisk P n slack (fun _ => 0) ≤ 0 := by
    intro P hP
    exact le_of_eq (risk_exact P n slack (fun _ => 0) (fun _ => (zero P hP).symm))
  have mem : RiskBound Y M H n slack 0 := Exists.intro (fun _ => 0) all
  have s := minimax_between frees resp n slack 0 mem
  exact le_antisymm s.2 s.1

/-- The estimation problem is trivial for slack at least one half, at every sample size. -/
theorem minimax_extinct {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (frees : 1 ≤ Fintype.card M) (resp : 1 ≤ Fintype.card H)
    (n : ℕ) (slack : ℝ) (hs : 1 / 2 ≤ slack) : minimaxRisk Y M H n slack = 0 :=
  minimax_of_zero frees resp n slack (fun P hP => gap_half_slack P hP slack hs)

/-- Three distinct responses are necessary for the lower bound. With at most two symbols the
    minimax risk is zero at every positive slack and every sample size. -/
theorem minimax_two_symbols {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype M] [Fintype H] [DecidableEq H] (frees : 1 ≤ Fintype.card M)
    (resp : 1 ≤ Fintype.card H) (a b : H) (two : ∀ h : H, Or (h = a) (h = b)) (n : ℕ)
    (slack : ℝ) (hs : 0 < slack) : minimaxRisk Y M H n slack = 0 :=
  minimax_of_zero frees resp n slack (fun P hP => gap_two_symbols P hP a b two slack hs)

/-- Rate over the whole range of positive slack. The upper bound holds at every positive slack,
    the matching lower bound below a constant that depends only on the alphabets, and the risk
    is exactly zero from one half onwards. -/
theorem minimax_rate_range {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (labels : 2 ≤ Fintype.card Y)
    (frees : 1 ≤ Fintype.card M) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (lo : ℝ) => Exists fun (hi : ℝ) => Exists fun (slack0 : ℝ) =>
      0 < lo ∧ 0 < hi ∧ 0 < slack0 ∧
      ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → root * root = (n : ℝ) →
        0 < slack →
        (slack ≤ slack0 →
          lo * min 1 (Inv.inv (slack * root)) ≤ minimaxRisk Y M H n slack) ∧
          minimaxRisk Y M H n slack ≤ hi * min 1 (Inv.inv (slack * root)) ∧
          (1 / 2 ≤ slack → minimaxRisk Y M H n slack = 0) := by
  have cY : 0 < Fintype.card Y := by omega
  have cM : 0 < Fintype.card M := by omega
  have hY : Nonempty Y := Fintype.card_pos_iff.mp cY
  have hM : Nonempty M := Fintype.card_pos_iff.mp cM
  have hH : Nonempty H := Nonempty.intro a
  have cH : 0 < Fintype.card H := Fintype.card_pos_iff.mpr hH
  have resp : 1 ≤ Fintype.card H := by omega
  have cells : 1 ≤ cellCount Y M H := cell_count_one Y M H
  have hipos : 0 < 1206 * cellCount Y M H := by linarith
  cases minimax_rate labels frees a b c ab ac bc with
  | intro lo h1 =>
    cases h1 with
    | intro hi h2 =>
      cases h2 with
      | intro slack0 h3 =>
        have main : ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root →
            root * root = (n : ℝ) → 0 < slack →
            (slack ≤ slack0 →
              lo * min 1 (Inv.inv (slack * root)) ≤ minimaxRisk Y M H n slack) ∧
              minimaxRisk Y M H n slack ≤
                (1206 * cellCount Y M H) * min 1 (Inv.inv (slack * root)) ∧
              (1 / 2 ≤ slack → minimaxRisk Y M H n slack = 0) := by
          intro n root slack hn r0 hr hs
          have n1 : (1 : ℝ) ≤ (n : ℝ) := one_le_cast n hn
          have rpos : 0 < root := by
            cases lt_or_eq_of_le r0 with
            | inl h => exact h
            | inr h =>
              rw [← h] at hr
              linarith
          have all : ∀ P : Y → M → H → ℝ, IsLaw P →
              condRisk P n slack (plugIn n slack) ≤
                (1206 * cellCount Y M H) * min 1 (Inv.inv (slack * root)) := by
            intro P hP
            exact plugin_upper_all P hP n hn root rpos hr slack hs cells
          have mem : RiskBound Y M H n slack
              ((1206 * cellCount Y M H) * min 1 (Inv.inv (slack * root))) :=
            Exists.intro (plugIn n slack) all
          have up := (minimax_between frees resp n slack
            ((1206 * cellCount Y M H) * min 1 (Inv.inv (slack * root))) mem).2
          exact And.intro (fun h => (h3.2.2.2 n root slack hn r0 hr hs h).1)
            (And.intro up (fun h => minimax_extinct frees resp n slack h))
        exact Exists.intro lo (Exists.intro (1206 * cellCount Y M H)
          (Exists.intro slack0
            (And.intro h3.1 (And.intro hipos (And.intro h3.2.2.1 main)))))

/-! Attainment of the population optima for arbitrary class laws. A pair of policies is a point
    of a compact box and every feasibility condition is closed. The three optima are therefore
    maxima, refitting is feasible at zero slack, and the minimax risk at zero slack is bounded
    below by a positive constant. -/

theorem cont_sum_on {Z J : Type} [TopologicalSpace Z] [DecidableEq J] (f : J → Z → ℝ)
    (h : ∀ j, Continuous (f j)) (s : Finset J) :
    Continuous (fun (z : Z) => Finset.sum s (fun j => f j z)) := by
  have base : Continuous (fun (z : Z) =>
      Finset.sum (EmptyCollection.emptyCollection : Finset J) (fun j => f j z)) := by
    have e : (fun (z : Z) =>
        Finset.sum (EmptyCollection.emptyCollection : Finset J) (fun j => f j z)) =
        (fun (_ : Z) => (0 : ℝ)) :=
      funext (fun (_ : Z) => Finset.sum_empty)
    rw [e]
    exact continuous_const
  have step : ∀ (a : J) (t : Finset J), Not (Membership.mem t a) →
      Continuous (fun (z : Z) => Finset.sum t (fun j => f j z)) →
      Continuous (fun (z : Z) => Finset.sum (insert a t) (fun j => f j z)) := by
    intro a t ha ih
    have e : (fun (z : Z) => Finset.sum (insert a t) (fun j => f j z)) =
        (fun (z : Z) => f a z + Finset.sum t (fun j => f j z)) :=
      funext (fun (_ : Z) => Finset.sum_insert ha)
    rw [e]
    exact Continuous.add (h a) ih
  exact Finset.induction_on s base step

theorem cont_sum {Z J : Type} [TopologicalSpace Z] [Fintype J] (f : J → Z → ℝ)
    (h : ∀ j, Continuous (f j)) : Continuous (fun (z : Z) => ∑ j, f j z) := by
  have dec : DecidableEq J := fun a b => Classical.propDecidable (a = b)
  exact cont_sum_on f h Finset.univ

/-- Expectations are continuous in the test function. -/
theorem cont_mean {Z M H : Type} [TopologicalSpace Z] [Fintype M] [Fintype H]
    (p : M → H → ℝ) (t : Z → M → H → ℝ)
    (h : ∀ (m : M) (k : H), Continuous (fun (z : Z) => t z m k)) :
    Continuous (fun (z : Z) => pairMean p (t z)) := by
  have inner : ∀ (m : M) (k : H), Continuous (fun (z : Z) => p m k * t z m k) := by
    intro m k
    have c : Continuous (fun (_ : Z) => p m k) := continuous_const
    exact Continuous.mul c (h m k)
  have mid : ∀ m : M, Continuous (fun (z : Z) => ∑ k, p m k * t z m k) := by
    intro m
    exact cont_sum (fun (k : H) (z : Z) => p m k * t z m k) (inner m)
  have s : Continuous (fun (z : Z) => ∑ m, ∑ k, p m k * t z m k) :=
    cont_sum (fun (m : M) (z : Z) => ∑ k, p m k * t z m k) mid
  exact s

/-- Class success is continuous in the unnormalized masses. -/
theorem cont_success {Z Y M H : Type} [TopologicalSpace Z] [Fintype M] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (g : Z → M → Y → ℝ)
    (e : Z → M → (H → Bool) → Bool → Y → ℝ)
    (hg : ∀ (m : M) (y : Y), Continuous (fun (z : Z) => g z m y))
    (he : ∀ (m : M) (f : H → Bool) (k : Bool) (y : Y),
      Continuous (fun (z : Z) => e z m f k y)) (y : Y) :
    Continuous (fun (z : Z) => condSuccess P (g z) (e z) y) := by
  have a : ∀ (m : M) (h : H), Continuous (fun (z : Z) => act (g z) (e z) y m h) := by
    intro m h
    have s : Continuous (fun (z : Z) => ∑ f : H → Bool, e z m f (f h) y) :=
      cont_sum (fun (f : H → Bool) (z : Z) => e z m f (f h) y) (fun f => he m f (f h) y)
    have t : Continuous (fun (z : Z) => g z m y + ∑ f : H → Bool, e z m f (f h) y) :=
      Continuous.add (hg m y) s
    exact t
  have c : Continuous (fun (z : Z) => pairMean (P y) (act (g z) (e z) y)) :=
    cont_mean (P y) (fun (z : Z) => act (g z) (e z) y) a
  exact c

theorem closed_le {Z : Type} [TopologicalSpace Z] (f g : Z → ℝ) (hf : Continuous f)
    (hg : Continuous g) : IsClosed (Set.ofPred (fun (z : Z) => f z ≤ g z)) :=
  isClosed_le hf hg

theorem closed_eq {Z : Type} [TopologicalSpace Z] (f g : Z → ℝ) (hf : Continuous f)
    (hg : Continuous g) : IsClosed (Set.ofPred (fun (z : Z) => f z = g z)) :=
  isClosed_eq hf hg

theorem closed_all {Z J : Type} [TopologicalSpace Z] (p : J → Z → Prop)
    (h : ∀ j, IsClosed (Set.ofPred (p j))) :
    IsClosed (Set.ofPred (fun (z : Z) => ∀ j, p j z)) := by
  have e : Set.ofPred (fun (z : Z) => ∀ j, p j z) =
      Set.iInter (fun (j : J) => Set.ofPred (p j)) := by
    apply Set.ext
    intro z
    have fwd : Membership.mem (Set.ofPred (fun (z : Z) => ∀ j, p j z)) z →
        Membership.mem (Set.iInter (fun (j : J) => Set.ofPred (p j))) z := by
      intro t
      have t2 : ∀ j, p j z := t
      exact Set.mem_iInter.mpr (fun j => t2 j)
    have bwd : Membership.mem (Set.iInter (fun (j : J) => Set.ofPred (p j))) z →
        Membership.mem (Set.ofPred (fun (z : Z) => ∀ j, p j z)) z := by
      intro t
      have t2 : ∀ j, Membership.mem (Set.ofPred (p j)) z := Set.mem_iInter.mp t
      exact t2
    exact Iff.intro fwd bwd
  rw [e]
  exact isClosed_iInter h

/-- A conjunction of two closed conditions is closed. It is closed_all over the two Booleans. -/
theorem closed_and {Z : Type} [TopologicalSpace Z] (p q : Z → Prop)
    (hp : IsClosed (Set.ofPred p)) (hq : IsClosed (Set.ofPred q)) :
    IsClosed (Set.ofPred (fun (z : Z) => p z ∧ q z)) := by
  have each : ∀ b : Bool, IsClosed (Set.ofPred (pick p q b)) := by
    intro b
    cases b with
    | false => exact hq
    | true => exact hp
  have all : IsClosed (Set.ofPred (fun (z : Z) => ∀ b : Bool, pick p q b z)) :=
    closed_all (fun (b : Bool) => pick p q b) each
  have e : (fun (z : Z) => p z ∧ q z) = (fun (z : Z) => ∀ b : Bool, pick p q b z) := by
    apply funext
    intro z
    apply propext
    have fwd : p z ∧ q z → ∀ b : Bool, pick p q b z := by
      intro h b
      cases b with
      | false => exact h.2
      | true => exact h.1
    have bwd : (∀ b : Bool, pick p q b z) → p z ∧ q z := by
      intro h
      have h1 : p z := h true
      have h2 : q z := h false
      exact And.intro h1 h2
    exact Iff.intro fwd bwd
  rw [e]
  exact all

/-- The safeguard against every free rule is one linear inequality, by optimality of the free
    Bayes rule. -/
theorem ceiling_iff {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] (P : Y → M → H → ℝ) (S : Y → ℝ) :
    CondCeiling P S ↔ (∑ y, bayesAt P y) - (Fintype.card Y : ℝ) / 100 ≤ ∑ y, S y := by
  have fwd : CondCeiling P S →
      (∑ y, bayesAt P y) - (Fintype.card Y : ℝ) / 100 ≤ ∑ y, S y := by
    intro h
    exact h (bayes P) (bayes_free P)
  have bwd : (∑ y, bayesAt P y) - (Fintype.card Y : ℝ) / 100 ≤ ∑ y, S y →
      CondCeiling P S := by
    intro h d hd
    have b : ∑ y, pairMean (P y) (fun m _ => d m y) ≤ ∑ y, bayesAt P y :=
      bayes_best P d hd
    linarith
  exact Iff.intro fwd bwd

theorem closed_ceiling {Z Y M H : Type} [TopologicalSpace Z] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype M] [Fintype H] (P : Y → M → H → ℝ) (S : Z → Y → ℝ)
    (hS : ∀ y : Y, Continuous (fun (z : Z) => S z y)) :
    IsClosed (Set.ofPred (fun (z : Z) => CondCeiling P (S z))) := by
  have e : (fun (z : Z) => CondCeiling P (S z)) = (fun (z : Z) =>
      (∑ y, bayesAt P y) - (Fintype.card Y : ℝ) / 100 ≤ ∑ y, S z y) :=
    funext (fun (z : Z) => propext (ceiling_iff P (S z)))
  rw [e]
  exact closed_le (fun _ => (∑ y, bayesAt P y) - (Fintype.card Y : ℝ) / 100)
    (fun z => ∑ y, S z y) continuous_const (cont_sum (fun (y : Y) (z : Z) => S z y) hS)

theorem closed_masses {Z Y M H : Type} [TopologicalSpace Z] [Fintype Y]
    (x : Z → M → (H → Bool) → ℝ) (e : Z → M → (H → Bool) → Bool → Y → ℝ)
    (hx : ∀ (m : M) (f : H → Bool), Continuous (fun (z : Z) => x z m f))
    (he : ∀ (m : M) (f : H → Bool) (k : Bool) (y : Y),
      Continuous (fun (z : Z) => e z m f k y)) :
    IsClosed (Set.ofPred (fun (z : Z) => Masses (x z) (e z))) := by
  have zero : Continuous (fun (_ : Z) => (0 : ℝ)) := continuous_const
  have h1 : IsClosed (Set.ofPred (fun (z : Z) =>
      ∀ (m : M) (f : H → Bool), 0 ≤ x z m f)) :=
    closed_all (fun (m : M) (z : Z) => ∀ f : H → Bool, 0 ≤ x z m f) (fun m =>
      closed_all (fun (f : H → Bool) (z : Z) => 0 ≤ x z m f) (fun f =>
        closed_le (fun _ => 0) (fun z => x z m f) zero (hx m f)))
  have h2 : IsClosed (Set.ofPred (fun (z : Z) =>
      ∀ (m : M) (f : H → Bool) (k : Bool) (y : Y), 0 ≤ e z m f k y)) :=
    closed_all (fun (m : M) (z : Z) =>
        ∀ (f : H → Bool) (k : Bool) (y : Y), 0 ≤ e z m f k y) (fun m =>
      closed_all (fun (f : H → Bool) (z : Z) =>
          ∀ (k : Bool) (y : Y), 0 ≤ e z m f k y) (fun f =>
        closed_all (fun (k : Bool) (z : Z) => ∀ y : Y, 0 ≤ e z m f k y) (fun k =>
          closed_all (fun (y : Y) (z : Z) => 0 ≤ e z m f k y) (fun y =>
            closed_le (fun _ => 0) (fun z => e z m f k y) zero (he m f k y)))))
  have h3 : IsClosed (Set.ofPred (fun (z : Z) =>
      ∀ (m : M) (f : H → Bool) (k : Bool), ∑ y, e z m f k y = x z m f)) :=
    closed_all (fun (m : M) (z : Z) =>
        ∀ (f : H → Bool) (k : Bool), ∑ y, e z m f k y = x z m f) (fun m =>
      closed_all (fun (f : H → Bool) (z : Z) =>
          ∀ k : Bool, ∑ y, e z m f k y = x z m f) (fun f =>
        closed_all (fun (k : Bool) (z : Z) => ∑ y, e z m f k y = x z m f) (fun k =>
          closed_eq (fun z => ∑ y, e z m f k y) (fun z => x z m f)
            (cont_sum (fun (y : Y) (z : Z) => e z m f k y) (he m f k)) (hx m f))))
  have h := closed_and _ _ h1 (closed_and _ _ h2 h3)
  exact h

/-- Feasibility of a full policy at a given level is a closed condition. -/
theorem closed_full {Z Y M H : Type} [TopologicalSpace Z] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype M] [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ)
    (w : Z → M → (H → Bool) → ℝ) (e : Z → M → (H → Bool) → Bool → Y → ℝ) (v : Z → ℝ)
    (hw : ∀ (m : M) (f : H → Bool), Continuous (fun (z : Z) => w z m f))
    (he : ∀ (m : M) (f : H → Bool) (k : Bool) (y : Y),
      Continuous (fun (z : Z) => e z m f k y)) (hv : Continuous v) :
    IsClosed (Set.ofPred (fun (z : Z) => CondFull P (w z) (e z) (v z))) := by
  have one : Continuous (fun (_ : Z) => (1 : ℝ)) := continuous_const
  have h1 : IsClosed (Set.ofPred (fun (z : Z) => Masses (w z) (e z))) :=
    closed_masses w e hw he
  have h2 : IsClosed (Set.ofPred (fun (z : Z) =>
      ∀ m : M, ∑ f : H → Bool, w z m f = 1)) :=
    closed_all (fun (m : M) (z : Z) => ∑ f : H → Bool, w z m f = 1) (fun m =>
      closed_eq (fun z => ∑ f : H → Bool, w z m f) (fun _ => 1)
        (cont_sum (fun (f : H → Bool) (z : Z) => w z m f) (hw m)) one)
  have suc : ∀ y : Y, Continuous (fun (z : Z) => condSuccess P noFree (e z) y) := by
    intro y
    have blank : ∀ (m : M) (t : Y), Continuous (fun (_ : Z) => noFree m t) := by
      intro m t
      exact continuous_const
    exact cont_success P (fun (_ : Z) => noFree) e blank he y
  have h3 : IsClosed (Set.ofPred (fun (z : Z) =>
      CondCeiling P (condSuccess P noFree (e z)))) :=
    closed_ceiling P (fun (z : Z) => condSuccess P noFree (e z)) suc
  have h4 : IsClosed (Set.ofPred (fun (z : Z) =>
      ∀ y : Y, v z ≤ condSuccess P noFree (e z) y)) :=
    closed_all (fun (y : Y) (z : Z) => v z ≤ condSuccess P noFree (e z) y) (fun y =>
      closed_le v (fun z => condSuccess P noFree (e z) y) hv (suc y))
  have h := closed_and _ _ h1 (closed_and _ _ h2 (closed_and _ _ h3 h4))
  exact h

/-- Feasibility of a half-budget policy at a given level is a closed condition. -/
theorem closed_half {Z Y M H : Type} [TopologicalSpace Z] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype M] [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ)
    (x : Z → M → (H → Bool) → ℝ) (e : Z → M → (H → Bool) → Bool → Y → ℝ)
    (g : Z → M → Y → ℝ) (v : Z → ℝ)
    (hx : ∀ (m : M) (f : H → Bool), Continuous (fun (z : Z) => x z m f))
    (he : ∀ (m : M) (f : H → Bool) (k : Bool) (y : Y),
      Continuous (fun (z : Z) => e z m f k y))
    (hg : ∀ (m : M) (y : Y), Continuous (fun (z : Z) => g z m y)) (hv : Continuous v) :
    IsClosed (Set.ofPred (fun (z : Z) => CondHalf P (x z) (e z) (g z) (v z))) := by
  have zero : Continuous (fun (_ : Z) => (0 : ℝ)) := continuous_const
  have one : Continuous (fun (_ : Z) => (1 : ℝ)) := continuous_const
  have tot : ∀ m : M, Continuous (fun (z : Z) => ∑ f : H → Bool, x z m f) := by
    intro m
    exact cont_sum (fun (f : H → Bool) (z : Z) => x z m f) (hx m)
  have h1 : IsClosed (Set.ofPred (fun (z : Z) => Masses (x z) (e z))) :=
    closed_masses x e hx he
  have h2 : IsClosed (Set.ofPred (fun (z : Z) => ∀ (m : M) (y : Y), 0 ≤ g z m y)) :=
    closed_all (fun (m : M) (z : Z) => ∀ y : Y, 0 ≤ g z m y) (fun m =>
      closed_all (fun (y : Y) (z : Z) => 0 ≤ g z m y) (fun y =>
        closed_le (fun _ => 0) (fun z => g z m y) zero (hg m y)))
  have h3 : IsClosed (Set.ofPred (fun (z : Z) =>
      ∀ m : M, ∑ y, g z m y = 1 - ∑ f : H → Bool, x z m f)) := by
    have each : ∀ m : M, IsClosed (Set.ofPred (fun (z : Z) =>
        ∑ y, g z m y = 1 - ∑ f : H → Bool, x z m f)) := by
      intro m
      have l : Continuous (fun (z : Z) => ∑ y, g z m y) :=
        cont_sum (fun (y : Y) (z : Z) => g z m y) (hg m)
      have r : Continuous (fun (z : Z) => 1 - ∑ f : H → Bool, x z m f) :=
        Continuous.sub one (tot m)
      exact closed_eq (fun z => ∑ y, g z m y) (fun z => 1 - ∑ f : H → Bool, x z m f) l r
    exact closed_all (fun (m : M) (z : Z) =>
      ∑ y, g z m y = 1 - ∑ f : H → Bool, x z m f) each
  have h4 : IsClosed (Set.ofPred (fun (z : Z) =>
      (∑ y, pairMean (P y) (fun m _ => ∑ f : H → Bool, x z m f)) ≤
        (Fintype.card Y : ℝ) * (1 / 2))) := by
    have each : ∀ y : Y, Continuous (fun (z : Z) =>
        pairMean (P y) (fun m _ => ∑ f : H → Bool, x z m f)) := by
      intro y
      exact cont_mean (P y) (fun (z : Z) (m : M) (_ : H) => ∑ f : H → Bool, x z m f)
        (fun m _ => tot m)
    have l : Continuous (fun (z : Z) =>
        ∑ y, pairMean (P y) (fun m _ => ∑ f : H → Bool, x z m f)) :=
      cont_sum (fun (y : Y) (z : Z) =>
        pairMean (P y) (fun m _ => ∑ f : H → Bool, x z m f)) each
    exact closed_le (fun z => ∑ y, pairMean (P y) (fun m _ => ∑ f : H → Bool, x z m f))
      (fun _ => (Fintype.card Y : ℝ) * (1 / 2)) l continuous_const
  have suc : ∀ y : Y, Continuous (fun (z : Z) => condSuccess P (g z) (e z) y) := by
    intro y
    exact cont_success P g e hg he y
  have h5 : IsClosed (Set.ofPred (fun (z : Z) =>
      CondCeiling P (condSuccess P (g z) (e z)))) :=
    closed_ceiling P (fun (z : Z) => condSuccess P (g z) (e z)) suc
  have h6 : IsClosed (Set.ofPred (fun (z : Z) =>
      ∀ y : Y, v z ≤ condSuccess P (g z) (e z) y)) :=
    closed_all (fun (y : Y) (z : Z) => v z ≤ condSuccess P (g z) (e z) y) (fun y =>
      closed_le v (fun z => condSuccess P (g z) (e z) y) hv (suc y))
  have h := closed_and _ _ h1 (closed_and _ _ h2 (closed_and _ _ h3
    (closed_and _ _ h4 (closed_and _ _ h5 h6))))
  exact h

/-! Maximizing one coordinate over a closed set in the unit box. -/

/-- A closed condition cuts a compact set down to a compact set. The set is described only by
    its members. -/
theorem compact_cut {Z : Type} [TopologicalSpace Z] (K : Set Z) (hK : IsCompact K)
    (Good : Z → Prop) (closed : IsClosed (Set.ofPred Good)) :
    Exists fun (C : Set Z) => IsCompact C ∧
      ∀ z : Z, Membership.mem C z ↔ Membership.mem K z ∧ Good z := by
  exact Exists.intro _ (And.intro (IsCompact.inter_right hK closed) (fun z => by
    first
    | exact Set.mem_inter_iff z K (Set.ofPred Good)
    | exact Iff.rfl
    | simp))

theorem compact_max {Z : Type} [TopologicalSpace Z] (K : Set Z) (hK : IsCompact K)
    (obj : Z → ℝ) (c : Continuous obj) (Good : Z → Prop)
    (closed : IsClosed (Set.ofPred Good)) (z0 : Z) (k0 : Membership.mem K z0) (h0 : Good z0) :
    Exists fun (z : Z) => Good z ∧ ∀ t : Z, Membership.mem K t → Good t → obj t ≤ obj z := by
  cases compact_cut K hK Good closed with
  | intro C hC =>
    have k2 : IsCompact C := hC.1
    have m0 : Membership.mem C z0 := (hC.2 z0).mpr (And.intro k0 h0)
    have ne : Set.Nonempty C := Exists.intro z0 m0
    cases IsCompact.exists_isMaxOn k2 ne (Continuous.continuousOn c) with
    | intro z hz =>
      have good : Good z := ((hC.2 z).mp hz.1).2
      have top := isMaxOn_iff.mp hz.2
      have all : ∀ t : Z, Membership.mem K t → Good t → obj t ≤ obj z := by
        intro t kt ht
        have mt : Membership.mem C t := (hC.2 t).mpr (And.intro kt ht)
        exact top t mt
      exact Exists.intro z (And.intro good all)

theorem box_max {J : Type} (Good : (J → ℝ) → Prop) (closed : IsClosed (Set.ofPred Good))
    (j0 : J) (z0 : J → ℝ) (h0 : Good z0) (b0 : ∀ j, 0 ≤ z0 j ∧ z0 j ≤ 1) :
    Exists fun (z : J → ℝ) => Good z ∧
      ∀ t : J → ℝ, Good t → (∀ j, 0 ≤ t j ∧ t j ≤ 1) → t j0 ≤ z j0 := by
  have k1 : IsCompact (Set.pi Set.univ (fun (_ : J) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun (_ : J) => isCompact_Icc)
  have mem : ∀ t : J → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) →
      Membership.mem (Set.pi Set.univ (fun (_ : J) => Set.Icc (0 : ℝ) 1)) t := by
    intro t hb
    exact Set.mem_univ_pi.mpr (fun j => Set.mem_Icc.mpr (hb j))
  have c : Continuous (fun (z : J → ℝ) => z j0) := continuous_apply j0
  cases compact_max (Set.pi Set.univ (fun (_ : J) => Set.Icc (0 : ℝ) 1)) k1
      (fun (z : J → ℝ) => z j0) c Good closed z0 (mem z0 b0) h0 with
  | intro z hz =>
    have all : ∀ t : J → ℝ, Good t → (∀ j, 0 ≤ t j ∧ t j ≤ 1) → t j0 ≤ z j0 := by
      intro t ht hb
      exact hz.2 t (mem t hb) ht
    exact Exists.intro z (And.intro hz.1 all)

/-- A supremum of levels is attained when the levels are one coordinate of a closed set whose
    nonnegative levels are realized in the unit box. -/
theorem level_attained {J : Type} (Good : (J → ℝ) → Prop)
    (closed : IsClosed (Set.ofPred Good)) (j0 : J) (p : ℝ → Prop)
    (down : ∀ z : J → ℝ, Good z → p (z j0))
    (up : ∀ v : ℝ, 0 ≤ v → p v → Exists fun (z : J → ℝ) =>
      Good z ∧ z j0 = v ∧ ∀ j, 0 ≤ z j ∧ z j ≤ 1) (h0 : p 0) :
    p (sSup (Set.ofPred p)) := by
  cases up 0 (le_refl 0) h0 with
  | intro z0 hz0 =>
    cases box_max Good closed j0 z0 hz0.1 hz0.2.2 with
    | intro z hz =>
      have base : z0 j0 ≤ z j0 := hz.2 z0 hz0.1 hz0.2.2
      have nn : 0 ≤ z j0 := by
        rw [hz0.2.1] at base
        exact base
      have good : p (z j0) := down z hz.1
      have top : ∀ v : ℝ, p v → v ≤ z j0 := by
        intro v hv
        cases le_total v 0 with
        | inl h => exact le_trans h nn
        | inr h =>
          cases up v h hv with
          | intro t ht =>
            have b : t j0 ≤ z j0 := hz.2 t ht.1 ht.2.2
            rw [ht.2.1] at b
            exact b
      have mem : Membership.mem (Set.ofPred p) (z j0) := good
      have ne : Set.Nonempty (Set.ofPred p) := Exists.intro (z j0) mem
      have a1 : sSup (Set.ofPred p) ≤ z j0 := by
        apply csSup_le ne
        intro v hv
        exact top v hv
      have ub : Membership.mem (upperBounds (Set.ofPred p)) (z j0) := by
        intro v hv
        exact top v hv
      have bdd : BddAbove (Set.ofPred p) := Exists.intro (z j0) ub
      have a2 : z j0 ≤ sSup (Set.ofPred p) := le_csSup bdd mem
      have e : sSup (Set.ofPred p) = z j0 := le_antisymm a1 a2
      rw [e]
      exact good

/-! Coordinates for a pair of policies. -/

/-- Index of one real coordinate, namely the level, a lottery mass, a decoder mass or an unpaid
    output mass. The Boolean tag is true for the full policy and false for the scarce one. -/
def Slot (Y M H : Type) : Type :=
  Sum Unit (Sum (Prod Bool (Prod M (H → Bool)))
    (Sum (Prod Bool (Prod M (Prod (H → Bool) (Prod Bool Y)))) (Prod M Y)))

def slotV (Y M H : Type) : Slot Y M H := Sum.inl Unit.unit

def slotL {Y M H : Type} (t : Bool) (m : M) (f : H → Bool) : Slot Y M H :=
  Sum.inr (Sum.inl (Prod.mk t (Prod.mk m f)))

def slotD {Y M H : Type} (t : Bool) (m : M) (f : H → Bool) (k : Bool) (y : Y) :
    Slot Y M H :=
  Sum.inr (Sum.inr (Sum.inl (Prod.mk t (Prod.mk m (Prod.mk f (Prod.mk k y))))))

def slotG {Y M H : Type} (m : M) (y : Y) : Slot Y M H :=
  Sum.inr (Sum.inr (Sum.inr (Prod.mk m y)))

def lotOf {Y M H : Type} (z : Slot Y M H → ℝ) (t : Bool) (m : M) (f : H → Bool) : ℝ :=
  z (slotL t m f)

def decOf {Y M H : Type} (z : Slot Y M H → ℝ) (t : Bool) (m : M) (f : H → Bool) (k : Bool)
    (y : Y) : ℝ :=
  z (slotD t m f k y)

def freeOf {Y M H : Type} (z : Slot Y M H → ℝ) (m : M) (y : Y) : ℝ := z (slotG m y)

/-- The point with prescribed level, lotteries, decoder masses and unpaid masses. -/
def pack {Y M H : Type} (v : ℝ) (w : Bool → M → (H → Bool) → ℝ)
    (e : Bool → M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) : Slot Y M H → ℝ :=
  Sum.elim (fun (_ : Unit) => v)
    (Sum.elim (fun (i : Prod Bool (Prod M (H → Bool))) => w i.1 i.2.1 i.2.2)
      (Sum.elim (fun (i : Prod Bool (Prod M (Prod (H → Bool) (Prod Bool Y)))) =>
        e i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) (fun (i : Prod M Y) => g i.1 i.2)))

theorem pack_box {Y M H : Type} (v : ℝ) (w : Bool → M → (H → Bool) → ℝ)
    (e : Bool → M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (hv : 0 ≤ v ∧ v ≤ 1)
    (hw : ∀ (t : Bool) (m : M) (f : H → Bool), 0 ≤ w t m f ∧ w t m f ≤ 1)
    (he : ∀ (t : Bool) (m : M) (f : H → Bool) (k : Bool) (y : Y),
      0 ≤ e t m f k y ∧ e t m f k y ≤ 1)
    (hg : ∀ (m : M) (y : Y), 0 ≤ g m y ∧ g m y ≤ 1) (j : Slot Y M H) :
    0 ≤ pack v w e g j ∧ pack v w e g j ≤ 1 := by
  cases j with
  | inl i => exact hv
  | inr j1 =>
    cases j1 with
    | inl i => exact hw i.1 i.2.1 i.2.2
    | inr j2 =>
      cases j2 with
      | inl i => exact he i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
      | inr i => exact hg i.1 i.2

theorem cont_lot {Y M H : Type} (t : Bool) (m : M) (f : H → Bool) :
    Continuous (fun (z : Slot Y M H → ℝ) => lotOf z t m f) := by
  have c : Continuous (fun (z : Slot Y M H → ℝ) => z (slotL t m f)) :=
    continuous_apply (slotL t m f)
  exact c

theorem cont_dec {Y M H : Type} (t : Bool) (m : M) (f : H → Bool) (k : Bool) (y : Y) :
    Continuous (fun (z : Slot Y M H → ℝ) => decOf z t m f k y) := by
  have c : Continuous (fun (z : Slot Y M H → ℝ) => z (slotD t m f k y)) :=
    continuous_apply (slotD t m f k y)
  exact c

theorem cont_free {Y M H : Type} (m : M) (y : Y) :
    Continuous (fun (z : Slot Y M H → ℝ) => freeOf z m y) := by
  have c : Continuous (fun (z : Slot Y M H → ℝ) => z (slotG m y)) :=
    continuous_apply (slotG m y)
  exact c

theorem cont_level (Y M H : Type) :
    Continuous (fun (z : Slot Y M H → ℝ) => z (slotV Y M H)) :=
  continuous_apply (slotV Y M H)

theorem masses_box {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
    (x : M → (H → Bool) → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (mass : Masses x e)
    (tot : ∀ m : M, ∑ f : H → Bool, x m f ≤ 1) :
    (∀ (m : M) (f : H → Bool), 0 ≤ x m f ∧ x m f ≤ 1) ∧
      ∀ (m : M) (f : H → Bool) (k : Bool) (y : Y), 0 ≤ e m f k y ∧ e m f k y ≤ 1 := by
  have h1 : ∀ (m : M) (f : H → Bool), 0 ≤ x m f ∧ x m f ≤ 1 := by
    intro m f
    have c : x m f ≤ ∑ t : H → Bool, x m t := coord_le_sum (x m) (mass.1 m) f
    exact And.intro (mass.1 m f) (le_trans c (tot m))
  have h2 : ∀ (m : M) (f : H → Bool) (k : Bool) (y : Y),
      0 ≤ e m f k y ∧ e m f k y ≤ 1 := by
    intro m f k y
    have c : e m f k y ≤ ∑ t, e m f k t := coord_le_sum (e m f k) (mass.2.1 m f k) y
    have s : ∑ t, e m f k t = x m f := mass.2.2 m f k
    rw [s] at c
    exact And.intro (mass.2.1 m f k y) (le_trans c (h1 m f).2)
  exact And.intro h1 h2

theorem half_box {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (P : Y → M → H → ℝ) (x : M → (H → Bool) → ℝ)
    (e : M → (H → Bool) → Bool → Y → ℝ) (g : M → Y → ℝ) (v : ℝ)
    (h : CondHalf P x e g v) :
    (∀ m : M, ∑ f : H → Bool, x m f ≤ 1) ∧
      ∀ (m : M) (y : Y), 0 ≤ g m y ∧ g m y ≤ 1 := by
  have a1 : ∀ m : M, ∑ f : H → Bool, x m f ≤ 1 := by
    intro m
    have p : 0 ≤ ∑ y, g m y := Finset.sum_nonneg (fun y _ => h.2.1 m y)
    have s : ∑ y, g m y = 1 - ∑ f : H → Bool, x m f := h.2.2.1 m
    linarith
  have a2 : ∀ (m : M) (y : Y), 0 ≤ g m y ∧ g m y ≤ 1 := by
    intro m y
    have c : g m y ≤ ∑ t, g m t := coord_le_sum (g m) (h.2.1 m) y
    have s : ∑ t, g m t = 1 - ∑ f : H → Bool, x m f := h.2.2.1 m
    have q : 0 ≤ ∑ f : H → Bool, x m f := Finset.sum_nonneg (fun f _ => h.1.1 m f)
    have t : g m y ≤ 1 := by linarith
    exact And.intro (h.2.1 m y) t
  exact And.intro a1 a2

def FullPoint {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (z : Slot Y M H → ℝ) : Prop :=
  CondFull P (lotOf z true) (decOf z true) (z (slotV Y M H))

def JointPoint {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (z : Slot Y M H → ℝ) : Prop :=
  CondHalf P (lotOf z false) (decOf z false) (freeOf z) (z (slotV Y M H))

/-- An eligible full policy at threshold c together with a scarce policy that it dominates. -/
def RefitPoint {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (P : Y → M → H → ℝ) (c : ℝ) (z : Slot Y M H → ℝ) : Prop :=
  CondFull P (lotOf z true) (decOf z true) c ∧
    (∀ (m : M) (f : H → Bool), lotOf z false m f ≤ lotOf z true m f) ∧ JointPoint P z

theorem closed_full_point {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) :
    IsClosed (Set.ofPred (FullPoint P)) := by
  have h : IsClosed (Set.ofPred (fun (z : Slot Y M H → ℝ) =>
      CondFull P (lotOf z true) (decOf z true) (z (slotV Y M H)))) :=
    closed_full P (fun (z : Slot Y M H → ℝ) => lotOf z true)
      (fun (z : Slot Y M H → ℝ) => decOf z true)
      (fun (z : Slot Y M H → ℝ) => z (slotV Y M H)) (cont_lot true) (cont_dec true)
      (cont_level Y M H)
  exact h

theorem closed_joint_point {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype M] [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) :
    IsClosed (Set.ofPred (JointPoint P)) := by
  have h : IsClosed (Set.ofPred (fun (z : Slot Y M H → ℝ) =>
      CondHalf P (lotOf z false) (decOf z false) (freeOf z) (z (slotV Y M H)))) :=
    closed_half P (fun (z : Slot Y M H → ℝ) => lotOf z false)
      (fun (z : Slot Y M H → ℝ) => decOf z false) (fun (z : Slot Y M H → ℝ) => freeOf z)
      (fun (z : Slot Y M H → ℝ) => z (slotV Y M H)) (cont_lot false) (cont_dec false)
      cont_free (cont_level Y M H)
  exact h

theorem closed_refit_point {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype M] [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (c : ℝ) :
    IsClosed (Set.ofPred (RefitPoint P c)) := by
  have h1 : IsClosed (Set.ofPred (fun (z : Slot Y M H → ℝ) =>
      CondFull P (lotOf z true) (decOf z true) c)) :=
    closed_full P (fun (z : Slot Y M H → ℝ) => lotOf z true)
      (fun (z : Slot Y M H → ℝ) => decOf z true) (fun (_ : Slot Y M H → ℝ) => c)
      (cont_lot true) (cont_dec true) continuous_const
  have h2 : IsClosed (Set.ofPred (fun (z : Slot Y M H → ℝ) =>
      ∀ (m : M) (f : H → Bool), lotOf z false m f ≤ lotOf z true m f)) :=
    closed_all (fun (m : M) (z : Slot Y M H → ℝ) =>
        ∀ f : H → Bool, lotOf z false m f ≤ lotOf z true m f) (fun m =>
      closed_all (fun (f : H → Bool) (z : Slot Y M H → ℝ) =>
          lotOf z false m f ≤ lotOf z true m f) (fun f =>
        closed_le (fun (z : Slot Y M H → ℝ) => lotOf z false m f)
          (fun (z : Slot Y M H → ℝ) => lotOf z true m f) (cont_lot false m f)
          (cont_lot true m f)))
  have h3 : IsClosed (Set.ofPred (fun (z : Slot Y M H → ℝ) => JointPoint P z)) :=
    closed_joint_point P
  have h := closed_and _ _ h1 (closed_and _ _ h2 h3)
  exact h

/-! The three optima are maxima. -/

/-- The full-review optimum is attained for every family of class laws. -/
theorem full_attained {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) :
    CondFullFeasible P (sSup (condFullSet P)) := by
  have up : ∀ v : ℝ, 0 ≤ v → CondFullFeasible P v →
      Exists fun (z : Slot Y M H → ℝ) =>
        FullPoint P z ∧ z (slotV Y M H) = v ∧ ∀ j, 0 ≤ z j ∧ z j ≤ 1 := by
    intro v v0 hv
    have v1 : v ≤ 1 := full_le_one P hP v hv
    unfold CondFullFeasible at hv
    cases hv with
    | intro w h1 =>
      cases h1 with
      | intro e h =>
        have bf := masses_box w e h.1 (fun m => le_of_eq (h.2.1 m))
        have bg : ∀ (m : M) (y : Y), 0 ≤ noFree m y ∧ noFree m y ≤ 1 := by
          intro m y
          have n : noFree m y = 0 := rfl
          rw [n]
          exact And.intro (le_refl 0) zero_le_one
        have good : FullPoint P (pack v (fun _ => w) (fun _ => e) noFree) := h
        have lev : pack v (fun _ => w) (fun _ => e) noFree (slotV Y M H) = v := rfl
        have box : ∀ j : Slot Y M H, 0 ≤ pack v (fun _ => w) (fun _ => e) noFree j ∧
            pack v (fun _ => w) (fun _ => e) noFree j ≤ 1 :=
          pack_box v (fun _ => w) (fun _ => e) noFree (And.intro v0 v1) (fun _ => bf.1)
            (fun _ => bf.2) bg
        exact Exists.intro (pack v (fun _ => w) (fun _ => e) noFree)
          (And.intro good (And.intro lev box))
  exact level_attained (FullPoint P) (closed_full_point P) (slotV Y M H)
    (fun val => CondFullFeasible P val)
    (fun z hz => full_mk P (lotOf z true) (decOf z true) (z (slotV Y M H)) hz) up
    (full_free P hP)

/-- The joint half-budget optimum is attained for every family of class laws. -/
theorem joint_attained {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) :
    CondJointFeasible P (sSup (condJointSet P)) := by
  have up : ∀ v : ℝ, 0 ≤ v → CondJointFeasible P v →
      Exists fun (z : Slot Y M H → ℝ) =>
        JointPoint P z ∧ z (slotV Y M H) = v ∧ ∀ j, 0 ≤ z j ∧ z j ≤ 1 := by
    intro v v0 hv
    have v1 : v ≤ 1 := joint_le_one P hP v hv
    unfold CondJointFeasible at hv
    cases hv with
    | intro x h1 =>
      cases h1 with
      | intro e h2 =>
        cases h2 with
        | intro g h =>
          have hb := half_box P x e g v h
          have bs := masses_box x e h.1 hb.1
          have good : JointPoint P (pack v (fun _ => x) (fun _ => e) g) := h
          have lev : pack v (fun _ => x) (fun _ => e) g (slotV Y M H) = v := rfl
          have box : ∀ j : Slot Y M H, 0 ≤ pack v (fun _ => x) (fun _ => e) g j ∧
              pack v (fun _ => x) (fun _ => e) g j ≤ 1 :=
            pack_box v (fun _ => x) (fun _ => e) g (And.intro v0 v1) (fun _ => bs.1)
              (fun _ => bs.2) hb.2
          exact Exists.intro (pack v (fun _ => x) (fun _ => e) g)
            (And.intro good (And.intro lev box))
  exact level_attained (JointPoint P) (closed_joint_point P) (slotV Y M H)
    (fun val => CondJointFeasible P val)
    (fun z hz => joint_mk P (lotOf z false) (decOf z false) (freeOf z)
      (z (slotV Y M H)) hz) up
    (joint_mk P zeroMass zeroDec (bayes P) 0 (bayes_half P hP))

/-- Refitting is feasible at every nonnegative slack, including exact full-review optimality. A
    full maximizer dominates the policy that buys nothing. -/
theorem refit_free_all {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 ≤ slack) : CondRefitFeasible P slack 0 := by
  have top : CondFullFeasible P (sSup (condFullSet P)) := full_attained P hP
  unfold CondFullFeasible at top
  cases top with
  | intro w h1 =>
    cases h1 with
    | intro e h =>
      have near : sSup (condFullSet P) - slack ≤ sSup (condFullSet P) := by linarith
      have full : CondFull P w e (sSup (condFullSet P) - slack) :=
        cond_full_weaken P w e (sSup (condFullSet P)) (sSup (condFullSet P) - slack) h near
      have dom : ∀ (m : M) (f : H → Bool), zeroMass m f ≤ w m f := by
        intro m f
        have n : 0 ≤ w m f := h.1.1 m f
        exact n
      exact refit_mk P slack w e zeroMass zeroDec (bayes P) 0 full dom (bayes_half P hP)

/-- The refit optimum is attained at every nonnegative slack for every family of class laws. -/
theorem refit_attained {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 ≤ slack) : CondRefitFeasible P slack (sSup (condRefitSet P slack)) := by
  have up : ∀ v : ℝ, 0 ≤ v → CondRefitFeasible P slack v →
      Exists fun (z : Slot Y M H → ℝ) =>
        RefitPoint P (sSup (condFullSet P) - slack) z ∧ z (slotV Y M H) = v ∧
          ∀ j, 0 ≤ z j ∧ z j ≤ 1 := by
    intro v v0 hv
    have v1 : v ≤ 1 := joint_le_one P hP v (refit_joint P slack v hv)
    unfold CondRefitFeasible at hv
    cases hv with
    | intro w h1 =>
      cases h1 with
      | intro full h2 =>
        cases h2 with
        | intro x h3 =>
          cases h3 with
          | intro e h4 =>
            cases h4 with
            | intro g h =>
              have bf := masses_box w full h.1.1 (fun m => le_of_eq (h.1.2.1 m))
              have hb := half_box P x e g v h.2.2
              have bs := masses_box x e h.2.2.1 hb.1
              have lots : ∀ (t : Bool) (m : M) (f : H → Bool),
                  0 ≤ pick w x t m f ∧ pick w x t m f ≤ 1 := by
                intro t
                cases t with
                | false => exact bs.1
                | true => exact bf.1
              have decs : ∀ (t : Bool) (m : M) (f : H → Bool) (k : Bool) (y : Y),
                  0 ≤ pick full e t m f k y ∧ pick full e t m f k y ≤ 1 := by
                intro t
                cases t with
                | false => exact bs.2
                | true => exact bf.2
              have good : RefitPoint P (sSup (condFullSet P) - slack)
                  (pack v (pick w x) (pick full e) g) := h
              have lev : pack v (pick w x) (pick full e) g (slotV Y M H) = v := rfl
              have box : ∀ j : Slot Y M H, 0 ≤ pack v (pick w x) (pick full e) g j ∧
                  pack v (pick w x) (pick full e) g j ≤ 1 :=
                pack_box v (pick w x) (pick full e) g (And.intro v0 v1) lots decs hb.2
              exact Exists.intro (pack v (pick w x) (pick full e) g)
                (And.intro good (And.intro lev box))
  exact level_attained (RefitPoint P (sSup (condFullSet P) - slack))
    (closed_refit_point P (sSup (condFullSet P) - slack)) (slotV Y M H)
    (fun val => CondRefitFeasible P slack val)
    (fun z hz => refit_mk P slack (lotOf z true) (decOf z true) (lotOf z false)
      (decOf z false) (freeOf z) (z (slotV Y M H)) hz.1 hz.2.1 hz.2.2) up
    (refit_free_all P hP slack hs)

/-! Consequences at zero slack. -/

/-- The gap lies in the unit interval at every nonnegative slack. -/
theorem gap_range_all {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 ≤ slack) : 0 ≤ condGap P slack ∧ condGap P slack ≤ 1 := by
  have val : condGap P slack = sSup (condJointSet P) - sSup (condRefitSet P slack) := rfl
  have j1 : sSup (condJointSet P) ≤ 1 :=
    joint_le_one P hP (sSup (condJointSet P)) (joint_attained P hP)
  have r0 : 0 ≤ sSup (condRefitSet P slack) :=
    le_refit P hP slack 0 (refit_free_all P hP slack hs)
  have rj : sSup (condRefitSet P slack) ≤ sSup (condJointSet P) :=
    le_joint P hP (sSup (condRefitSet P slack))
      (refit_joint P slack (sSup (condRefitSet P slack)) (refit_attained P hP slack hs))
  have a1 : 0 ≤ condGap P slack := by
    rw [val]
    linarith
  have a2 : condGap P slack ≤ 1 := by
    rw [val]
    linarith
  exact And.intro a1 a2

theorem gap_of_le_all {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 ≤ slack) (up : sSup (condJointSet P) ≤ sSup (condRefitSet P slack)) :
    condGap P slack = 0 := by
  have low : 0 ≤ condGap P slack := (gap_range_all P hP slack hs).1
  have val : condGap P slack = sSup (condJointSet P) - sSup (condRefitSet P slack) := rfl
  have top : condGap P slack ≤ 0 := by
    rw [val]
    linarith
  exact le_antisymm top low

/-- Extinction criterion at every nonnegative slack. At zero slack it says that the gap vanishes
    when the scarce optimum already equals the full-review optimum. -/
theorem gap_extinct_all {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (slack : ℝ)
    (hs : 0 ≤ slack) (room : sSup (condFullSet P) - slack ≤ sSup (condJointSet P)) :
    condGap P slack = 0 := by
  have eligible : CondRefitFeasible P slack (sSup (condJointSet P)) := by
    have top : CondJointFeasible P (sSup (condJointSet P)) := joint_attained P hP
    unfold CondJointFeasible at top
    cases top with
    | intro x h1 =>
      cases h1 with
      | intro e h2 =>
        cases h2 with
        | intro g hg =>
          have full : CondFull P (fillMass x g) (fillDec e g)
              (sSup (condFullSet P) - slack) :=
            cond_full_weaken P (fillMass x g) (fillDec e g) (sSup (condJointSet P))
              (sSup (condFullSet P) - slack)
              (fill_full P x e g (sSup (condJointSet P)) hg) room
          exact refit_mk P slack (fillMass x g) (fillDec e g) x e g (sSup (condJointSet P))
            full (fill_dominates x g hg.2.1) hg
  exact gap_of_le_all P hP slack hs
    (le_refit P hP slack (sSup (condJointSet P)) eligible)

/-- If one question identifies the response, every joint policy is a feasible refit even at zero
    slack. -/
theorem bit_refit_all {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (q : H → Bool)
    (r : Bool → H) (inv : ∀ h, r (q h) = h) (slack : ℝ) (hs : 0 ≤ slack) (v : ℝ)
    (h : CondJointFeasible P v) : CondRefitFeasible P slack v := by
  have top : CondFullFeasible P (sSup (condFullSet P)) := full_attained P hP
  unfold CondFullFeasible at top
  unfold CondJointFeasible at h
  cases h with
  | intro x hx =>
    cases hx with
    | intro e he =>
      cases he with
      | intro g hg =>
        cases top with
        | intro w hw0 =>
          cases hw0 with
          | intro e0 hw =>
            have dom : ∀ (m : M) (f : H → Bool), bitMass q x m f ≤ bitMass q w m f := by
              intro m f
              have pos : 0 ≤ ∑ y, g m y := Finset.sum_nonneg (fun y _ => hg.2.1 m y)
              have t1 : ∑ y, g m y = 1 - ∑ t : H → Bool, x m t := hg.2.2.1 m
              have t2 : ∑ t : H → Bool, w m t = 1 := hw.2.1 m
              have t3 : ∑ t : H → Bool, x m t ≤ ∑ t : H → Bool, w m t := by linarith
              have t4 : flag f q * ∑ t : H → Bool, x m t ≤
                  flag f q * ∑ t : H → Bool, w m t :=
                scale_left (flag f q) (∑ t : H → Bool, x m t) (∑ t : H → Bool, w m t)
                  (flag_range f q).1 t3
              exact t4
            have near : sSup (condFullSet P) - slack ≤ sSup (condFullSet P) := by linarith
            have full : CondFull P (bitMass q w) (bitDec q r e0)
                (sSup (condFullSet P) - slack) :=
              cond_full_weaken P (bitMass q w) (bitDec q r e0) (sSup (condFullSet P))
                (sSup (condFullSet P) - slack)
                (bit_full P q r inv w e0 (sSup (condFullSet P)) hw) near
            exact refit_mk P slack (bitMass q w) (bitDec q r e0) (bitMass q x)
              (bitDec q r e) g v full dom (bit_half P q r inv x e g v hg)

/-- With at most two response symbols the gap vanishes at every nonnegative slack. -/
theorem gap_two_symbols_all {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype M] [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (a b : H)
    (two : ∀ h : H, Or (h = a) (h = b)) (slack : ℝ) (hs : 0 ≤ slack) :
    condGap P slack = 0 := by
  have inv : ∀ h : H, pick a b (isoQ a h) = h := by
    intro h
    cases Classical.em (h = a) with
    | inl ha =>
      have t : isoQ a h = true := decide_eq_true ha
      rw [t, pick_true]
      exact ha.symm
    | inr ha =>
      have t : isoQ a h = false := decide_eq_false ha
      rw [t, pick_false]
      cases two h with
      | inl h1 => exact False.elim (ha h1)
      | inr h1 => exact h1.symm
  have keep : CondRefitFeasible P slack (sSup (condJointSet P)) :=
    bit_refit_all P hP (isoQ a) (pick a b) inv slack hs (sSup (condJointSet P))
      (joint_attained P hP)
  exact gap_of_le_all P hP slack hs (le_refit P hP slack (sSup (condJointSet P)) keep)

/-- With at most two response symbols the minimax risk is zero at every nonnegative slack. -/
theorem minimax_two_symbols_all {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype M] [Fintype H] [DecidableEq H] (frees : 1 ≤ Fintype.card M)
    (resp : 1 ≤ Fintype.card H) (a b : H) (two : ∀ h : H, Or (h = a) (h = b)) (n : ℕ)
    (slack : ℝ) (hs : 0 ≤ slack) : minimaxRisk Y M H n slack = 0 :=
  minimax_of_zero frees resp n slack
    (fun P hP => gap_two_symbols_all P hP a b two slack hs)

/-- The constant estimator zero has risk at most one at every nonnegative slack. -/
theorem zero_risk_le {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (n : ℕ)
    (slack : ℝ) (hs : 0 ≤ slack) : condRisk P n slack (fun _ => 0) ≤ 1 := by
  have w0 : ∀ x : Prod Y (Fin n) → Prod M H, 0 ≤ sampleWeight (pairLaw P n) x := by
    intro x
    exact sampleWeight_nonneg (pairLaw P n) (fun i o => hP.1 i.1 o.1 o.2) x
  have w1 : ∑ x : Prod Y (Fin n) → Prod M H, sampleWeight (pairLaw P n) x = 1 :=
    sampleWeight_sum (pairLaw P n) (fun i => law_total P hP i.1)
  have g : 0 ≤ condGap P slack ∧ condGap P slack ≤ 1 := gap_range_all P hP slack hs
  have t : abs (0 - condGap P slack) = condGap P slack := by
    rw [zero_sub, abs_neg]
    exact abs_of_nonneg g.1
  have b : ∀ _x : Prod Y (Fin n) → Prod M H, abs (0 - condGap P slack) ≤ 1 := by
    intro x
    rw [t]
    exact g.2
  have s : ∑ x : Prod Y (Fin n) → Prod M H,
      sampleWeight (pairLaw P n) x * abs (0 - condGap P slack) ≤ 1 :=
    mean_le (sampleWeight (pairLaw P n)) (fun _ => abs (0 - condGap P slack)) w0 w1 1 b
  exact s

/-- At exact full-review optimality the minimax risk is bounded below by a positive constant at
    every sample size, so the gap cannot be estimated uniformly consistently. -/
theorem minimax_zero_slack {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (labels : 2 ≤ Fintype.card Y)
    (frees : 1 ≤ Fintype.card M) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (amp : ℝ) => 0 < amp ∧
      ∀ n : ℕ, 1 ≤ n →
        amp ≤ minimaxRisk Y M H n 0 ∧ minimaxRisk Y M H n 0 ≤ 1 := by
  have cY : 0 < Fintype.card Y := by omega
  have hY : Nonempty Y := Fintype.card_pos_iff.mp cY
  cases cond_zero_slack_lower labels frees a b c ab ac bc with
  | intro amp hamp =>
    have all : ∀ n : ℕ, 1 ≤ n →
        amp ≤ minimaxRisk Y M H n 0 ∧ minimaxRisk Y M H n 0 ≤ 1 := by
      intro n hn
      have top : ∀ P : Y → M → H → ℝ, IsLaw P → condRisk P n 0 (fun _ => 0) ≤ 1 := by
        intro P hP
        exact zero_risk_le P hP n 0 (le_refl 0)
      have mem : RiskBound Y M H n 0 1 := Exists.intro (fun _ => 0) top
      have low : ∀ t : ℝ, RiskBound Y M H n 0 t → amp ≤ t := by
        intro t ht
        unfold RiskBound at ht
        cases ht with
        | intro est hest =>
          cases hamp.2 n hn est with
          | intro P hP => exact le_trans hP.2 (hest P hP.1)
      exact inf_sandwich (RiskBound Y M H n 0) amp 1 mem low
    exact Exists.intro amp (And.intro hamp.1 all)

/-- Size of the jump at zero slack. For a positive tie-breaking parameter z the gap equals
    u / (2 K), where u is the source parameter g - z. At z = 0 it is zero by cond_gap_tie. -/
theorem Source.cond_gap_jump {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M]
    [Fintype H] [DecidableEq H] (F : Source Y H) (nu : M → ℝ) (hnu : ∀ m, 0 ≤ nu m)
    (nu1 : ∑ m, nu m = 1) (hz : 0 < F.z) :
    condGap (prodLaw nu F.law) 0 = F.u / 2 * Inv.inv (F.r + F.s) := by
  have h : condGap (prodLaw nu F.law) 0 =
      F.u / 2 * Inv.inv (F.r + F.s) * max (0 : ℝ) (1 - 2 * (0 * Inv.inv F.D)) :=
    Source.cond_exact_gap F nu hnu nu1 0 (le_refl 0) hz
  have m : max (0 : ℝ) (1 - 2 * (0 * Inv.inv F.D)) = 1 := by
    rw [zero_mul, mul_zero, sub_zero]
    exact max_eq_right zero_le_one
  rw [m, mul_one] at h
  exact h

/-! Estimators with a finite private seed. -/

/-- Expected absolute error when the estimator also uses a private seed with law w. -/
noncomputable def seedRisk {S Y M H : Type} [Fintype S] [Fintype Y] [DecidableEq Y]
    [Fintype M] [Fintype H] [DecidableEq H] (w : S → ℝ) (P : Y → M → H → ℝ) (n : ℕ)
    (slack : ℝ) (est : S → (Prod Y (Fin n) → Prod M H) → ℝ) : ℝ :=
  ∑ s, w s * condRisk P n slack (est s)

/-- A uniform risk bound for an estimator with a finite private seed is at least the minimax risk
    over deterministic estimators. Finite randomization therefore cannot improve the rate. -/
theorem seed_no_gain {S Y M H : Type} [Fintype S] [Fintype Y] [DecidableEq Y] [Fintype M]
    [Fintype H] [DecidableEq H] (frees : 1 ≤ Fintype.card M) (resp : 1 ≤ Fintype.card H)
    (n : ℕ) (slack c : ℝ) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (w1 : ∑ s, w s = 1)
    (est : S → (Prod Y (Fin n) → Prod M H) → ℝ)
    (h : ∀ P : Y → M → H → ℝ, IsLaw P → seedRisk w P n slack est ≤ c) :
    minimaxRisk Y M H n slack ≤ c := by
  have all : ∀ P : Y → M → H → ℝ, IsLaw P →
      condRisk P n slack (fun x => ∑ s, w s * est s x) ≤ c := by
    intro P hP
    have a : condRisk P n slack (fun x => ∑ s, w s * est s x) ≤
        seedRisk w P n slack est :=
      average_risk_le w hw w1 (pairLaw P n) (fun i o => hP.1 i.1 o.1 o.2) est
        (condGap P slack)
    exact le_trans a (h P hP)
  have mem : RiskBound Y M H n slack c :=
    Exists.intro (fun x => ∑ s, w s * est s x) all
  exact (minimax_between frees resp n slack c mem).2

end RefitDetection

namespace RefitDetection

/-! Lower rate up to every endpoint at which some family of class laws has a positive gap. The
    argument interpolates between a strictly positive family with zero gap and a strictly
    positive family with positive gap, in a number of steps of order sqrt n. Neighbors on the
    path cannot be separated from n observations per class, so a uniform risk bound controls
    every increment of the gap. -/

/-- The population gap is nonincreasing in the slack, because a larger slack enlarges the set of
    eligible full lotteries. -/
theorem gap_antitone {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (P : Y → M → H → ℝ) (hP : IsLaw P) (s t : ℝ) (hs : 0 ≤ s)
    (hst : s ≤ t) : condGap P t ≤ condGap P s := by
  have hfeas : CondRefitFeasible P s (sSup (condRefitSet P s)) := refit_attained P hP s hs
  have hmove : CondRefitFeasible P t (sSup (condRefitSet P s)) := by
    refine Exists.elim hfeas (fun w h1 => ?_)
    refine Exists.elim h1 (fun full h2 => ?_)
    refine Exists.elim h2 (fun x h3 => ?_)
    refine Exists.elim h3 (fun e h4 => ?_)
    refine Exists.elim h4 (fun g h5 => ?_)
    have hle : sSup (condFullSet P) - t ≤ sSup (condFullSet P) - s := by linarith
    exact refit_mk P t w full x e g (sSup (condRefitSet P s))
      (cond_full_weaken P w full (sSup (condFullSet P) - s) (sSup (condFullSet P) - t) h5.1 hle)
      h5.2.1 h5.2.2
  have hup : sSup (condRefitSet P s) ≤ sSup (condRefitSet P t) :=
    le_refit P hP t (sSup (condRefitSet P s)) hmove
  unfold condGap
  linarith

/-! A strictly positive family with zero gap, taken from the interior source at the tie. -/

theorem zero_gap_of_tie {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (frees : 1 ≤ Fintype.card M) (G : Source Y H) (hz : G.z = 0) :
    IsLaw (prodLaw (unif M) G.law) ∧
      (∀ (y : Y) (m : M) (h : H), 0 < prodLaw (unif M) G.law y m h) ∧
      ∀ slack : ℝ, 0 ≤ slack → condGap (prodLaw (unif M) G.law) slack = 0 := by
  have nu0 : ∀ m : M, 0 ≤ unif M m := fun m => le_of_lt (unif_pos M frees m)
  have nu1 : ∑ m : M, unif M m = 1 := unif_sum M frees
  have h1 : IsLaw (prodLaw (unif M) G.law) :=
    prod_is_law (unif M) nu0 nu1 G.law (fun y h => le_of_lt (G.law_pos y h))
      (fun y => G.law_sum y)
  have h2 : ∀ (y : Y) (m : M) (h : H), 0 < prodLaw (unif M) G.law y m h :=
    fun y m h => mul_pos (unif_pos M frees m) (G.law_pos y h)
  have h3 : ∀ slack : ℝ, 0 ≤ slack → condGap (prodLaw (unif M) G.law) slack = 0 :=
    fun slack hs => Source.cond_gap_tie G (unif M) nu0 nu1 slack hs hz
  exact And.intro h1 (And.intro h2 h3)

/-- Some family with strictly positive joint probabilities has zero gap at every slack. -/
theorem exists_zero_gap {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [Fintype H]
    [DecidableEq H] (labels : 2 ≤ Fintype.card Y) (frees : 1 ≤ Fintype.card M) (a b c : H)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Exists fun (U : Y → M → H → ℝ) => IsLaw U ∧
      (∀ (y : Y) (m : M) (h : H), 0 < U y m h) ∧
      ∀ slack : ℝ, 0 ≤ slack → condGap U slack = 0 := by
  refine Exists.elim (exists_source labels a b c ab ac bc) (fun F _ => ?_)
  have hv : (0 : ℝ) < 2 / 5 * F.v := lt_of_le_of_lt F.z_nonneg F.z_lt
  have hz : (F.move 0 (le_refl 0) hv).z = 0 := rfl
  exact Exists.intro (prodLaw (unif M) (F.move 0 (le_refl 0) hv).law)
    (zero_gap_of_tie frees (F.move 0 (le_refl 0) hv) hz)

/-! Convex combinations of two families of class laws. -/

noncomputable def blend {Y M H : Type} (t : ℝ) (U W : Y → M → H → ℝ) (y : Y) (m : M)
    (h : H) : ℝ :=
  (1 - t) * U y m h + t * W y m h

theorem blend_is_law {Y M H : Type} [Fintype M] [Fintype H] (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (U W : Y → M → H → ℝ) (hU : IsLaw U) (hW : IsLaw W) : IsLaw (blend t U W) := by
  have t2 : 0 ≤ 1 - t := by linarith
  have pos : ∀ (y : Y) (m : M) (h : H), 0 ≤ blend t U W y m h :=
    fun y m h => add_nonneg (mul_nonneg t2 (hU.1 y m h)) (mul_nonneg t0 (hW.1 y m h))
  have tot : ∀ y : Y, ∑ m, ∑ h, blend t U W y m h = 1 := by
    intro y
    have inner : ∀ m : M, ∑ h, blend t U W y m h =
        (1 - t) * (∑ h, U y m h) + t * (∑ h, W y m h) :=
      fun m => total_combine (1 - t) t (fun h => blend t U W y m h) (fun h => U y m h)
        (fun h => W y m h) (fun _ => rfl)
    have outer : ∑ m, ∑ h, blend t U W y m h =
        (1 - t) * (∑ m, ∑ h, U y m h) + t * (∑ m, ∑ h, W y m h) :=
      total_combine (1 - t) t (fun m => ∑ h, blend t U W y m h) (fun m => ∑ h, U y m h)
        (fun m => ∑ h, W y m h) inner
    have uU : ∑ m, ∑ h, U y m h = 1 := hU.2 y
    have uW : ∑ m, ∑ h, W y m h = 1 := hW.2 y
    rw [outer, uU, uW]
    linarith
  exact And.intro pos tot

theorem blend_floor {Y M H : Type} (U V : Y → M → H → ℝ) (eta t : ℝ) (t0 : 0 ≤ t)
    (t1 : t ≤ 1) (lowU : ∀ (y : Y) (m : M) (h : H), eta ≤ U y m h)
    (lowV : ∀ (y : Y) (m : M) (h : H), eta ≤ V y m h) (y : Y) (m : M) (h : H) :
    eta ≤ blend t U V y m h := by
  have t2 : 0 ≤ 1 - t := by linarith
  have t3 : 1 - t + t = 1 := by linarith
  exact convex_le (1 - t) t eta (U y m h) (V y m h) t2 t0 t3 (lowU y m h) (lowV y m h)

theorem dist_scale {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] (c : ℝ)
    (P Q R S : Y → M → H → ℝ)
    (cell : ∀ (y : Y) (m : M) (h : H),
      abs (P y m h - Q y m h) = c * abs (R y m h - S y m h)) :
    lawDist P Q = c * lawDist R S := by
  unfold lawDist
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun h _ => cell y m h)

/-- A mixing weight that costs at most half of g. -/
theorem step_size (g K : ℝ) (hg : 0 < g) (hK : 0 ≤ K) :
    Exists fun (e : ℝ) => 0 < e ∧ e ≤ 1 ∧ 2 * (e * K) ≤ g := by
  have den : 0 < g + 2 * K := by linarith
  refine Exists.elim (exists_step (g + 2 * K) g den hg) (fun e he => ?_)
  have e0 : 0 < e := he.1
  have h1 : e * g + 2 * (e * K) = e * (g + 2 * K) := by linarith
  have h2 : e * g + 2 * (e * K) = g := h1.trans he.2
  have h3 : 0 ≤ e * K := mul_nonneg (le_of_lt e0) hK
  have h4 : 0 ≤ e * g := mul_nonneg (le_of_lt e0) (le_of_lt hg)
  have h5 : g * e = e * g := mul_comm g e
  have h6 : g * e ≤ g * 1 := by
    rw [h5, mul_one]
    linarith
  have h7 : 2 * (e * K) ≤ g := by linarith
  exact Exists.intro e (And.intro e0 (And.intro (cancel_left g e 1 hg h6) h7))

/-- A family with a positive gap can be moved into the interior while its gap stays positive. -/
theorem interior_witness {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [Fintype H] [DecidableEq H] (U W : Y → M → H → ℝ) (hU : IsLaw U) (hW : IsLaw W)
    (posU : ∀ (y : Y) (m : M) (h : H), 0 < U y m h) (top : ℝ) (ht : 0 < top)
    (gapW : 0 < condGap W top) :
    Exists fun (V : Y → M → H → ℝ) => IsLaw V ∧
      (∀ (y : Y) (m : M) (h : H), 0 < V y m h) ∧ 0 < condGap V top := by
  have L0 : 0 ≤ lawDist W U := lawDist_nonneg W U
  have i0 : 0 ≤ Inv.inv top := inv_nonneg.mpr (le_of_lt ht)
  have k0 : 0 ≤ 402 + 804 * Inv.inv top := by linarith
  have K0 : 0 ≤ (402 + 804 * Inv.inv top) * lawDist W U := mul_nonneg k0 L0
  refine Exists.elim (step_size (condGap W top)
    ((402 + 804 * Inv.inv top) * lawDist W U) gapW K0) (fun e he => ?_)
  have e0 : 0 < e := he.1
  have e1 : e ≤ 1 := he.2.1
  have small : 2 * (e * ((402 + 804 * Inv.inv top) * lawDist W U)) ≤ condGap W top := he.2.2
  have w0 : 0 ≤ 1 - e := by linarith
  have w1 : 1 - e ≤ 1 := by linarith
  have w2 : 0 < 1 - (1 - e) := by linarith
  have cell : ∀ (y : Y) (m : M) (h : H),
      abs (W y m h - blend (1 - e) U W y m h) = e * abs (W y m h - U y m h) := by
    intro y m h
    have h1 : W y m h - blend (1 - e) U W y m h = e * (W y m h - U y m h) := by
      unfold blend
      linarith
    rw [h1, abs_mul, abs_of_pos e0]
  have dist : lawDist W (blend (1 - e) U W) = e * lawDist W U :=
    dist_scale e W (blend (1 - e) U W) W U cell
  have lawV : IsLaw (blend (1 - e) U W) := blend_is_law (1 - e) w0 w1 U W hU hW
  have posV : ∀ (y : Y) (m : M) (h : H), 0 < blend (1 - e) U W y m h :=
    fun y m h => add_pos_of_pos_of_nonneg (mul_pos w2 (posU y m h))
      (mul_nonneg w0 (hW.1 y m h))
  have up := gap_transport W (blend (1 - e) U W) hW lawV top ht
  have mr : min 1 (804 * lawDist W (blend (1 - e) U W) * Inv.inv top) ≤
      804 * lawDist W (blend (1 - e) U W) * Inv.inv top := min_le_right _ _
  have up2 : condGap W top - condGap (blend (1 - e) U W) top ≤
      402 * lawDist W (blend (1 - e) U W) +
        804 * lawDist W (blend (1 - e) U W) * Inv.inv top := by linarith
  rw [dist] at up2
  have split : 402 * (e * lawDist W U) + 804 * (e * lawDist W U) * Inv.inv top =
      e * ((402 + 804 * Inv.inv top) * lawDist W U) := by linarith
  rw [split] at up2
  refine Exists.intro (blend (1 - e) U W) (And.intro lawV (And.intro posV ?_))
  linarith

/-! A common positive floor for finitely many probabilities. -/

theorem positive_floor {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) (h : ∀ j, 0 < f j) :
    Exists fun (eta : ℝ) => 0 < eta ∧ ∀ j, eta ≤ f j := by
  refine Exists.elim (exists_label (fun (j : J) => -(f j))) (fun t ht => ?_)
  have low : ∀ j, f t ≤ f j := by
    intro j
    have h1 : -(f j) ≤ -(f t) := ht j
    linarith
  exact Exists.intro (f t) (And.intro (h t) low)

theorem common_floor {Y M H : Type} [Fintype Y] [Nonempty Y] [Fintype M] [Nonempty M]
    [Fintype H] [Nonempty H] (U V : Y → M → H → ℝ)
    (posU : ∀ (y : Y) (m : M) (h : H), 0 < U y m h)
    (posV : ∀ (y : Y) (m : M) (h : H), 0 < V y m h) :
    Exists fun (eta : ℝ) => 0 < eta ∧ (∀ (y : Y) (m : M) (h : H), eta ≤ U y m h) ∧
      ∀ (y : Y) (m : M) (h : H), eta ≤ V y m h := by
  have pos : ∀ j : Prod Y (Prod M H),
      0 < min (U j.1 j.2.1 j.2.2) (V j.1 j.2.1 j.2.2) :=
    fun j => lt_min (posU j.1 j.2.1 j.2.2) (posV j.1 j.2.1 j.2.2)
  refine Exists.elim (positive_floor (fun (j : Prod Y (Prod M H)) =>
    min (U j.1 j.2.1 j.2.2) (V j.1 j.2.1 j.2.2)) pos) (fun eta he => ?_)
  have both : ∀ (y : Y) (m : M) (h : H), eta ≤ min (U y m h) (V y m h) :=
    fun y m h => he.2 (Prod.mk y (Prod.mk m h))
  exact Exists.intro eta (And.intro he.1 (And.intro
    (fun y m h => le_trans (both y m h) (min_le_left _ _))
    (fun y m h => le_trans (both y m h) (min_le_right _ _))))

/-! Second moment of the likelihood ratio between two points of the path. -/

theorem move_square (d w : ℝ) (h0 : -1 ≤ w) (h1 : w ≤ 1) : (d * w) * (d * w) ≤ d * d := by
  have a1 : 0 ≤ 1 - w := by linarith
  have a2 : 0 ≤ 1 + w := by linarith
  have h3 : 0 ≤ (d * d) * ((1 - w) * (1 + w)) :=
    mul_nonneg (mul_self_nonneg d) (mul_nonneg a1 a2)
  have h4 : (d * d) * ((1 - w) * (1 + w)) = d * d - (d * w) * (d * w) := by linarith
  rw [h4] at h3
  exact sub_nonneg.mp h3

theorem blend_point (x y j B E : ℝ) (hy : y * j = 1) (hj : j ≤ B) (hB : 0 ≤ B)
    (hd : (x - y) * (x - y) ≤ E) : x * x * j ≤ (2 * x + (-1) * y) + B * E := by
  have h1 : x * x * j ≤ 2 * x - y + B * ((x - y) * (x - y)) :=
    chi_point x y j B ((x - y) * (x - y)) hy hj rfl
  have h2 : B * ((x - y) * (x - y)) ≤ B * E := mul_le_mul_of_nonneg_left hd hB
  have h3 : 2 * x - y + B * ((x - y) * (x - y)) ≤ 2 * x - y + B * E := by linarith
  have h4 : 2 * x - y + B * E = (2 * x + (-1) * y) + B * E := by linarith
  exact le_trans h1 (le_trans h3 (le_of_eq h4))

theorem card_const {J : Type} [Fintype J] (c : ℝ) :
    ∑ _j : J, c = (Fintype.card J : ℝ) * c := by
  simp

theorem blend_chi {Y M H : Type} [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (U V : Y → M → H → ℝ) (hU : IsLaw U) (hV : IsLaw V) (eta : ℝ) (he : 0 < eta)
    (lowU : ∀ (y : Y) (m : M) (h : H), eta ≤ U y m h)
    (lowV : ∀ (y : Y) (m : M) (h : H), eta ≤ V y m h) (s t : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (y : Y) :
    ∑ o : Prod M H, blend s U V y o.1 o.2 * blend s U V y o.1 o.2 *
      Inv.inv (blend t U V y o.1 o.2) ≤
        1 + (Fintype.card (Prod M H) : ℝ) * (Inv.inv eta * ((s - t) * (s - t))) := by
  have B0 : 0 ≤ Inv.inv eta := inv_nonneg.mpr (le_of_lt he)
  have lawS : IsLaw (blend s U V) := blend_is_law s s0 s1 U V hU hV
  have lawT : IsLaw (blend t U V) := blend_is_law t t0 t1 U V hU hV
  have point : ∀ o : Prod M H, blend s U V y o.1 o.2 * blend s U V y o.1 o.2 *
      Inv.inv (blend t U V y o.1 o.2) ≤
        (2 * blend s U V y o.1 o.2 + (-1) * blend t U V y o.1 o.2) +
          Inv.inv eta * ((s - t) * (s - t)) := by
    intro o
    have low : eta ≤ blend t U V y o.1 o.2 :=
      blend_floor U V eta t t0 t1 lowU lowV y o.1 o.2
    have pos : 0 < blend t U V y o.1 o.2 := lt_of_lt_of_le he low
    have hj : blend t U V y o.1 o.2 * Inv.inv (blend t U V y o.1 o.2) = 1 :=
      inv_right_one (blend t U V y o.1 o.2) pos.ne'
    have j0 : 0 ≤ Inv.inv (blend t U V y o.1 o.2) := inv_nonneg.mpr (le_of_lt pos)
    have h1 : Inv.inv eta * eta ≤ Inv.inv eta * blend t U V y o.1 o.2 :=
      mul_le_mul_of_nonneg_left low B0
    have h2 : Inv.inv eta * eta = 1 := inv_left_one eta he.ne'
    have hb : 1 ≤ Inv.inv eta * blend t U V y o.1 o.2 := le_trans (le_of_eq h2.symm) h1
    have jB : Inv.inv (blend t U V y o.1 o.2) ≤ Inv.inv eta :=
      inv_bound (blend t U V y o.1 o.2) (Inv.inv (blend t U V y o.1 o.2)) (Inv.inv eta) j0 hj hb
    have hdiff : blend s U V y o.1 o.2 - blend t U V y o.1 o.2 =
        (s - t) * (V y o.1 o.2 - U y o.1 o.2) := by
      unfold blend
      linarith
    have u0 : 0 ≤ U y o.1 o.2 := hU.1 y o.1 o.2
    have v0 : 0 ≤ V y o.1 o.2 := hV.1 y o.1 o.2
    have u1 : U y o.1 o.2 ≤ 1 := law_le_one U hU y o.1 o.2
    have v1 : V y o.1 o.2 ≤ 1 := law_le_one V hV y o.1 o.2
    have d0 : -1 ≤ V y o.1 o.2 - U y o.1 o.2 := by linarith
    have d1 : V y o.1 o.2 - U y o.1 o.2 ≤ 1 := by linarith
    have hsq : (blend s U V y o.1 o.2 - blend t U V y o.1 o.2) *
        (blend s U V y o.1 o.2 - blend t U V y o.1 o.2) ≤ (s - t) * (s - t) := by
      rw [hdiff]
      exact move_square (s - t) (V y o.1 o.2 - U y o.1 o.2) d0 d1
    exact blend_point (blend s U V y o.1 o.2) (blend t U V y o.1 o.2)
      (Inv.inv (blend t U V y o.1 o.2)) (Inv.inv eta) ((s - t) * (s - t)) hj jB B0 hsq
  have sumS : ∑ o : Prod M H, blend s U V y o.1 o.2 = 1 := law_total (blend s U V) lawS y
  have sumT : ∑ o : Prod M H, blend t U V y o.1 o.2 = 1 := law_total (blend t U V) lawT y
  have comb : ∑ o : Prod M H, (2 * blend s U V y o.1 o.2 + (-1) * blend t U V y o.1 o.2) =
      2 * (∑ o : Prod M H, blend s U V y o.1 o.2) +
        (-1) * (∑ o : Prod M H, blend t U V y o.1 o.2) :=
    sum_combine 2 (-1) (fun (o : Prod M H) => blend s U V y o.1 o.2)
      (fun (o : Prod M H) => blend t U V y o.1 o.2)
  have flat : ∑ _o : Prod M H, Inv.inv eta * ((s - t) * (s - t)) =
      (Fintype.card (Prod M H) : ℝ) * (Inv.inv eta * ((s - t) * (s - t))) :=
    card_const (Inv.inv eta * ((s - t) * (s - t)))
  have step1 : ∑ o : Prod M H, blend s U V y o.1 o.2 * blend s U V y o.1 o.2 *
      Inv.inv (blend t U V y o.1 o.2) ≤
        ∑ o : Prod M H, ((2 * blend s U V y o.1 o.2 + (-1) * blend t U V y o.1 o.2) +
          Inv.inv eta * ((s - t) * (s - t))) :=
    Finset.sum_le_sum (fun o _ => point o)
  have step2 : ∑ o : Prod M H, ((2 * blend s U V y o.1 o.2 + (-1) * blend t U V y o.1 o.2) +
      Inv.inv eta * ((s - t) * (s - t))) =
        (∑ o : Prod M H, (2 * blend s U V y o.1 o.2 + (-1) * blend t U V y o.1 o.2)) +
          ∑ _o : Prod M H, Inv.inv eta * ((s - t) * (s - t)) := by
    rw [Finset.sum_add_distrib]
  rw [step2, comb, flat, sumS, sumT] at step1
  linarith

/-- One step of the path. A uniform risk bound controls the increase of the gap between two
    neighbors whose likelihood-ratio second moment is close to one. -/
theorem path_step {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] (U V : Y → M → H → ℝ) (hU : IsLaw U) (hV : IsLaw V)
    (eta : ℝ) (he : 0 < eta) (lowU : ∀ (y : Y) (m : M) (h : H), eta ≤ U y m h)
    (lowV : ∀ (y : Y) (m : M) (h : H), eta ≤ V y m h) (s t : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (n : ℕ) (slack bound : ℝ) (b0 : 0 ≤ bound)
    (small : (Fintype.card (Prod Y (Fin n)) : ℝ) *
      ((Fintype.card (Prod M H) : ℝ) * (Inv.inv eta * ((s - t) * (s - t)))) ≤ 1 / 5)
    (est : (Prod Y (Fin n) → Prod M H) → ℝ)
    (hr : ∀ P : Y → M → H → ℝ, IsLaw P → condRisk P n slack est ≤ bound) :
    condGap (blend t U V) slack ≤ condGap (blend s U V) slack + 4 * bound := by
  cases le_total (condGap (blend t U V) slack) (condGap (blend s U V) slack) with
  | inl h => linarith
  | inr h =>
    have lawS : IsLaw (blend s U V) := blend_is_law s s0 s1 U V hU hV
    have lawT : IsLaw (blend t U V) := blend_is_law t t0 t1 U V hU hV
    have B0 : 0 ≤ Inv.inv eta := inv_nonneg.mpr (le_of_lt he)
    have c0 : 0 ≤ (Fintype.card (Prod M H) : ℝ) * (Inv.inv eta * ((s - t) * (s - t))) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg B0 (mul_self_nonneg (s - t)))
    have two : 1 / 2 * (condGap (blend t U V) slack - condGap (blend s U V) slack) ≤
        condRisk (blend s U V) n slack est + condRisk (blend t U V) n slack est :=
      two_point (fun (i : Prod Y (Fin n)) (o : Prod M H) => blend s U V i.1 o.1 o.2)
        (fun (i : Prod Y (Fin n)) (o : Prod M H) => blend t U V i.1 o.1 o.2)
        (fun i o => lawS.1 i.1 o.1 o.2)
        (fun i o => lt_of_lt_of_le he (blend_floor U V eta t t0 t1 lowU lowV i.1 o.1 o.2))
        (fun i => law_total (blend s U V) lawS i.1)
        (fun i => law_total (blend t U V) lawT i.1)
        ((Fintype.card (Prod M H) : ℝ) * (Inv.inv eta * ((s - t) * (s - t)))) c0
        (fun i => blend_chi U V hU hV eta he lowU lowV s t s0 s1 t0 t1 i.1)
        small (condGap (blend s U V) slack) (condGap (blend t U V) slack) h est
    have r1 : condRisk (blend s U V) n slack est ≤ bound := hr (blend s U V) lawS
    have r2 : condRisk (blend t U V) n slack est ≤ bound := hr (blend t U V) lawT
    linarith

/-! Telescoping along the path. -/

theorem cast_next (k : ℕ) : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
  simp

theorem climb (G : ℕ → ℝ) (d : ℝ) (N : ℕ) (h : ∀ k : ℕ, k < N → G (k + 1) ≤ G k + d) :
    ∀ k : ℕ, k ≤ N → G k ≤ G 0 + (k : ℝ) * d := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have h1 : G k ≤ G 0 + (k : ℝ) * d := ih (by omega)
    have h2 : G (k + 1) ≤ G k + d := h k (by omega)
    rw [cast_next k]
    linarith

/-- A uniform risk bound controls the difference of the gaps at the two ends of a path with N
    equal steps. -/
theorem path_bound {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M]
    [Fintype H] [DecidableEq H] (U V : Y → M → H → ℝ) (hU : IsLaw U) (hV : IsLaw V)
    (eta : ℝ) (he : 0 < eta) (lowU : ∀ (y : Y) (m : M) (h : H), eta ≤ U y m h)
    (lowV : ∀ (y : Y) (m : M) (h : H), eta ≤ V y m h) (n N : ℕ) (i : ℝ) (i0 : 0 ≤ i)
    (hi : (N : ℝ) * i = 1) (slack bound : ℝ) (b0 : 0 ≤ bound)
    (small : (Fintype.card (Prod Y (Fin n)) : ℝ) *
      ((Fintype.card (Prod M H) : ℝ) * (Inv.inv eta * (i * i))) ≤ 1 / 5)
    (est : (Prod Y (Fin n) → Prod M H) → ℝ)
    (hr : ∀ P : Y → M → H → ℝ, IsLaw P → condRisk P n slack est ≤ bound) :
    condGap V slack ≤ condGap U slack + (N : ℝ) * (4 * bound) := by
  have inside : ∀ k : ℕ, k ≤ N → 0 ≤ (k : ℝ) * i ∧ (k : ℝ) * i ≤ 1 := by
    intro k hk
    have h1 : (k : ℝ) * i ≤ (N : ℝ) * i :=
      mul_le_mul_of_nonneg_right (nat_cast_mono k N hk) i0
    have h2 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    exact And.intro (mul_nonneg h2 i0) (le_trans h1 (le_of_eq hi))
  have move : ∀ k : ℕ, k < N →
      condGap (blend (((k + 1 : ℕ) : ℝ) * i) U V) slack ≤
        condGap (blend ((k : ℝ) * i) U V) slack + 4 * bound := by
    intro k hk
    have a1 := inside k (le_of_lt hk)
    have a2 := inside (k + 1) (Nat.succ_le_of_lt hk)
    have sq : ((k : ℝ) * i - ((k + 1 : ℕ) : ℝ) * i) *
        ((k : ℝ) * i - ((k + 1 : ℕ) : ℝ) * i) = i * i := by
      rw [cast_next k]
      linarith
    have small2 : (Fintype.card (Prod Y (Fin n)) : ℝ) *
        ((Fintype.card (Prod M H) : ℝ) * (Inv.inv eta *
          (((k : ℝ) * i - ((k + 1 : ℕ) : ℝ) * i) *
            ((k : ℝ) * i - ((k + 1 : ℕ) : ℝ) * i)))) ≤ 1 / 5 := by
      rw [sq]
      exact small
    exact path_step U V hU hV eta he lowU lowV ((k : ℝ) * i) (((k + 1 : ℕ) : ℝ) * i)
      a1.1 a1.2 a2.1 a2.2 n slack bound b0 small2 est hr
  have atStart : blend (((0 : ℕ) : ℝ) * i) U V = U := by
    refine funext (fun y => funext (fun m => funext (fun h => ?_)))
    have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
    unfold blend
    rw [h0]
    linarith
  have atEnd : blend ((N : ℝ) * i) U V = V := by
    refine funext (fun y => funext (fun m => funext (fun h => ?_)))
    unfold blend
    rw [hi]
    linarith
  have up : condGap (blend ((N : ℝ) * i) U V) slack ≤
      condGap (blend (((0 : ℕ) : ℝ) * i) U V) slack + (N : ℝ) * (4 * bound) :=
    climb (fun (k : ℕ) => condGap (blend ((k : ℝ) * i) U V) slack) (4 * bound) N move N
      (le_refl N)
  rw [atStart, atEnd] at up
  exact up

/-! The number of steps. An integer root replaces rounding of sqrt n. -/

theorem exists_nat_root (n : ℕ) :
    Exists fun (r : ℕ) => r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  induction n with
  | zero =>
    have h0 : (0 : ℕ) * 0 ≤ 0 ∧ (0 : ℕ) < (0 + 1) * (0 + 1) :=
      And.intro (by omega) (by omega)
    exact Exists.intro 0 h0
  | succ n ih =>
    refine Exists.elim ih (fun r hr => ?_)
    have h1 : r * r ≤ n := hr.1
    have h2 : n < (r + 1) * (r + 1) := hr.2
    cases Nat.lt_or_ge (n + 1) ((r + 1) * (r + 1)) with
    | inl hc => exact Exists.intro r (And.intro (le_trans h1 (Nat.le_succ n)) hc)
    | inr hc =>
      have h3 : (r + 1) * (r + 1) ≤ (r + 1) * (r + 1 + 1) :=
        Nat.mul_le_mul (Nat.le_refl (r + 1)) (Nat.le_succ (r + 1))
      have h5 : (r + 1 + 1) * (r + 1 + 1) = (r + 1) * (r + 1 + 1) + (r + 1 + 1) :=
        Nat.succ_mul (r + 1) (r + 1 + 1)
      have h6 : n + 1 ≤ (r + 1) * (r + 1 + 1) := le_trans (Nat.succ_le_of_lt h2) h3
      have h4 : n + 1 < (r + 1 + 1) * (r + 1 + 1) := by
        rw [h5]
        omega
      exact Exists.intro (r + 1) (And.intro hc h4)

theorem root_ge_one (root n : ℝ) (h0 : 0 ≤ root) (hroot : root * root = n) (hn : 1 ≤ n) :
    1 ≤ root := by
  cases le_total 1 root with
  | inl h => exact h
  | inr h =>
    have h1 : root * root ≤ root * 1 := mul_le_mul_of_nonneg_left h h0
    rw [hroot, mul_one] at h1
    exact le_trans hn h1

theorem root_compare (r root n : ℝ) (r0 : 0 ≤ r) (h0 : 0 ≤ root) (hroot : root * root = n)
    (hn : 1 ≤ n) (hr : r * r ≤ n) : r + 1 ≤ 2 * root := by
  have h1 : 1 ≤ root := root_ge_one root n h0 hroot hn
  have pos : 0 < r + root := by linarith
  have e1 : (r + root) * r = r * r + r * root := by linarith
  have e2 : (r + root) * root = n + r * root := by linarith
  have h2 : (r + root) * r ≤ (r + root) * root := by
    rw [e1, e2]
    linarith
  have h3 : r ≤ root := cancel_left (r + root) r root pos h2
  linarith

theorem path_small (K C B n q A i : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hq : n ≤ q * q) (hA1 : 1 ≤ A) (hA : 5 * (K * (C * B)) ≤ A) (hi : (A * q) * i = 1) :
    K * n * (C * (B * (i * i))) ≤ 1 / 5 := by
  have z0 : 0 ≤ K * (C * B) := mul_nonneg hK (mul_nonneg hC hB)
  have i2 : 0 ≤ i * i := mul_self_nonneg i
  have h1 : n * (i * i) ≤ (q * q) * (i * i) := mul_le_mul_of_nonneg_right hq i2
  have h2 : (K * (C * B)) * (n * (i * i)) ≤ (K * (C * B)) * ((q * q) * (i * i)) :=
    mul_le_mul_of_nonneg_left h1 z0
  have w0 : 0 ≤ (q * q) * (i * i) := mul_nonneg (mul_self_nonneg q) i2
  have a0 : 0 ≤ A := by linarith
  have h3 : A * 1 ≤ A * A := mul_le_mul_of_nonneg_left hA1 a0
  have h4 : 5 * (K * (C * B)) ≤ A * A := by linarith
  have h5 : (5 * (K * (C * B))) * ((q * q) * (i * i)) ≤ (A * A) * ((q * q) * (i * i)) :=
    mul_le_mul_of_nonneg_right h4 w0
  have h6 : (A * A) * ((q * q) * (i * i)) = ((A * q) * i) * ((A * q) * i) := by linarith
  have h7 : ((A * q) * i) * ((A * q) * i) = 1 := by
    rw [hi, mul_one]
  have h8 : (5 * (K * (C * B))) * ((q * q) * (i * i)) ≤ 1 :=
    le_trans h5 (le_of_eq (h6.trans h7))
  have h9 : (5 * (K * (C * B))) * ((q * q) * (i * i)) =
      5 * ((K * (C * B)) * ((q * q) * (i * i))) := by linarith
  have h10 : K * n * (C * (B * (i * i))) = (K * (C * B)) * (n * (i * i)) := by linarith
  rw [h9] at h8
  rw [h10]
  linarith

theorem path_finish (amp A q root c g j : ℝ) (A1 : 1 ≤ A) (c0 : 0 ≤ c) (hq : q ≤ 2 * root)
    (j0 : 0 ≤ j) (hj : root * j = 1) (ha : amp * (8 * A) = g) (h : g ≤ A * q * (4 * c)) :
    amp * j ≤ c := by
  have a0 : 0 ≤ A := by linarith
  have a8 : 0 < 8 * A := by linarith
  have c4 : 0 ≤ 4 * c := by linarith
  have h1 : (A * (4 * c)) * q ≤ (A * (4 * c)) * (2 * root) :=
    mul_le_mul_of_nonneg_left hq (mul_nonneg a0 c4)
  have e1 : (8 * A) * amp = amp * (8 * A) := by linarith
  have e2 : A * q * (4 * c) = (A * (4 * c)) * q := by linarith
  have e3 : (A * (4 * c)) * (2 * root) = (8 * A) * (root * c) := by linarith
  have h2 : (8 * A) * amp ≤ (8 * A) * (root * c) :=
    le_trans (le_of_eq (e1.trans ha))
      (le_trans h (le_trans (le_of_eq e2) (le_trans h1 (le_of_eq e3))))
  have h3 : amp ≤ root * c := cancel_left (8 * A) amp (root * c) a8 h2
  have h4 : amp * j ≤ (root * c) * j := mul_le_mul_of_nonneg_right h3 j0
  have h5 : (root * c) * j = (root * j) * c := by linarith
  rw [h5, hj, one_mul] at h4
  exact h4

/-- Root-n lower bound for the minimax risk at every slack up to top, from a strictly positive
    family with zero gap and a strictly positive family with positive gap at top. The amplitude
    does not depend on n or on the slack. -/
theorem positive_gap_lower {Y M H : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype M]
    [DecidableEq M] [Nonempty M] [Fintype H] [DecidableEq H] [Nonempty H]
    (U V : Y → M → H → ℝ) (hU : IsLaw U) (hV : IsLaw V)
    (posU : ∀ (y : Y) (m : M) (h : H), 0 < U y m h)
    (posV : ∀ (y : Y) (m : M) (h : H), 0 < V y m h) (top : ℝ)
    (zero : ∀ slack : ℝ, 0 ≤ slack → condGap U slack = 0) (gapV : 0 < condGap V top) :
    Exists fun (amp : ℝ) => 0 < amp ∧
      ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → root * root = (n : ℝ) →
        0 ≤ slack → slack ≤ top → amp * Inv.inv root ≤ minimaxRisk Y M H n slack := by
  refine Exists.elim (common_floor U V posU posV) (fun eta he => ?_)
  have K0 : (0 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.cast_nonneg _
  have C0 : (0 : ℝ) ≤ (Fintype.card (Prod M H) : ℝ) := Nat.cast_nonneg _
  have B0 : 0 ≤ Inv.inv eta := inv_nonneg.mpr (le_of_lt he.1)
  have z0 : 0 ≤ (Fintype.card Y : ℝ) * ((Fintype.card (Prod M H) : ℝ) * Inv.inv eta) :=
    mul_nonneg K0 (mul_nonneg C0 B0)
  refine Exists.elim (exists_nat_ge (1 + 5 * ((Fintype.card Y : ℝ) *
    ((Fintype.card (Prod M H) : ℝ) * Inv.inv eta)))) (fun A hA => ?_)
  have A1 : (1 : ℝ) ≤ (A : ℝ) := by linarith
  have A2 : 5 * ((Fintype.card Y : ℝ) * ((Fintype.card (Prod M H) : ℝ) * Inv.inv eta)) ≤
      (A : ℝ) := by linarith
  have A0 : (0 : ℝ) < (A : ℝ) := by linarith
  have A8 : (0 : ℝ) < 8 * (A : ℝ) := by linarith
  refine Exists.elim (exists_step (8 * (A : ℝ)) (condGap V top) A8 gapV) (fun amp ha => ?_)
  refine Exists.intro amp (And.intro ha.1 ?_)
  intro n root slack hn r0 hroot s0 st
  refine Exists.elim (exists_nat_root n) (fun r hr => ?_)
  have n1 : (1 : ℝ) ≤ (n : ℝ) := one_le_cast n hn
  have rc0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have rr : (r : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
    have h1 : ((r * r : ℕ) : ℝ) ≤ (n : ℝ) := nat_cast_mono (r * r) n hr.1
    have h2 : ((r * r : ℕ) : ℝ) = (r : ℝ) * (r : ℝ) := Nat.cast_mul r r
    exact le_trans (le_of_eq h2.symm) h1
  have qq : (n : ℝ) ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) := by
    have h1 : (n : ℝ) ≤ (((r + 1) * (r + 1) : ℕ) : ℝ) :=
      nat_cast_mono n ((r + 1) * (r + 1)) (le_of_lt hr.2)
    have h2 : (((r + 1) * (r + 1) : ℕ) : ℝ) = ((r : ℝ) + 1) * ((r : ℝ) + 1) := by
      rw [Nat.cast_mul, cast_next]
    exact le_trans h1 (le_of_eq h2)
  have root1 : 1 ≤ root := root_ge_one root (n : ℝ) r0 hroot n1
  have rpos : 0 < root := lt_of_lt_of_le zero_lt_one root1
  have comp : (r : ℝ) + 1 ≤ 2 * root :=
    root_compare (r : ℝ) root (n : ℝ) rc0 r0 hroot n1 rr
  have castN : ((A * (r + 1) : ℕ) : ℝ) = (A : ℝ) * ((r : ℝ) + 1) := by
    rw [Nat.cast_mul, cast_next]
  have q0 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have Np : 0 < (A : ℝ) * ((r : ℝ) + 1) := mul_pos A0 q0
  refine Exists.elim (exists_step ((A : ℝ) * ((r : ℝ) + 1)) 1 Np zero_lt_one)
    (fun i h4 => ?_)
  have hi : ((A : ℝ) * ((r : ℝ) + 1)) * i = 1 := (mul_comm _ _).trans h4.2
  have hN : ((A * (r + 1) : ℕ) : ℝ) * i = 1 := by
    rw [castN]
    exact hi
  have cardI : (Fintype.card (Prod Y (Fin n)) : ℝ) = (Fintype.card Y : ℝ) * (n : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have small : (Fintype.card (Prod Y (Fin n)) : ℝ) *
      ((Fintype.card (Prod M H) : ℝ) * (Inv.inv eta * (i * i))) ≤ 1 / 5 := by
    rw [cardI]
    exact path_small (Fintype.card Y : ℝ) (Fintype.card (Prod M H) : ℝ) (Inv.inv eta) (n : ℝ)
      ((r : ℝ) + 1) (A : ℝ) i K0 C0 B0 qq A1 A2 hi
  have low : ∀ c : ℝ, RiskBound Y M H n slack c → amp * Inv.inv root ≤ c := by
    intro c hc
    refine Exists.elim hc (fun est hest => ?_)
    have c0 : 0 ≤ c := le_trans (cond_risk_nonneg U hU n slack est) (hest U hU)
    have path : condGap V slack ≤ condGap U slack + ((A * (r + 1) : ℕ) : ℝ) * (4 * c) :=
      path_bound U V hU hV eta he.1 he.2.1 he.2.2 n (A * (r + 1)) i (le_of_lt h4.1) hN slack c
        c0 small est hest
    have mono : condGap V top ≤ condGap V slack := gap_antitone V hV slack top s0 st
    have zu : condGap U slack = 0 := zero slack s0
    rw [zu, castN, zero_add] at path
    have total : condGap V top ≤ (A : ℝ) * ((r : ℝ) + 1) * (4 * c) := le_trans mono path
    exact path_finish amp (A : ℝ) ((r : ℝ) + 1) root c (condGap V top) (Inv.inv root) A1 c0
      comp (inv_nonneg.mpr (le_of_lt rpos)) (inv_right_one root rpos.ne') ha.2 total
  have mem : RiskBound Y M H n slack 1 := by
    unfold RiskBound
    exact Exists.intro (fun _ => 0) (fun P hP => zero_risk_le P hP n slack s0)
  exact (inf_sandwich (RiskBound Y M H n slack) (amp * Inv.inv root) 1 mem low).1

/-! Matching rate up to a positive-gap endpoint. -/

theorem large_slack (amp s0 slack root J j m : ℝ) (amp0 : 0 ≤ amp) (s0n : 0 ≤ s0)
    (hs : s0 ≤ slack) (rpos : 0 < root) (J0 : 0 ≤ J) (hJ : (slack * root) * J = 1)
    (hj : root * j = 1) (hm : m ≤ J) : (amp * s0) * m ≤ amp * j := by
  have h1 : s0 * m ≤ s0 * J := mul_le_mul_of_nonneg_left hm s0n
  have h2 : s0 * J ≤ slack * J := mul_le_mul_of_nonneg_right hs J0
  have e1 : root * (slack * J) = (slack * root) * J := by linarith
  have h3 : root * (slack * J) ≤ root * j := le_of_eq (e1.trans (hJ.trans hj.symm))
  have h4 : slack * J ≤ j := cancel_left root (slack * J) j rpos h3
  have h5 : amp * (s0 * m) ≤ amp * j :=
    mul_le_mul_of_nonneg_left (le_trans h1 (le_trans h2 h4)) amp0
  have e2 : (amp * s0) * m = amp * (s0 * m) := by linarith
  exact le_trans (le_of_eq e2) h5

/-- The minimax risk has order min (1, 1 / (slack * sqrt n)) on the whole interval up to any
    endpoint at which some family of class laws has a positive gap. The constants may depend on
    the alphabets and on that endpoint, but not on n or on the slack. -/
theorem minimax_rate_endpoint {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (labels : 2 ≤ Fintype.card Y)
    (frees : 1 ≤ Fintype.card M) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (top : ℝ) (ht : 0 < top) (W : Y → M → H → ℝ) (hW : IsLaw W)
    (gapW : 0 < condGap W top) :
    Exists fun (lo : ℝ) => Exists fun (hi : ℝ) => 0 < lo ∧ 0 < hi ∧
      ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → root * root = (n : ℝ) →
        0 < slack → slack ≤ top →
        lo * min 1 (Inv.inv (slack * root)) ≤ minimaxRisk Y M H n slack ∧
          minimaxRisk Y M H n slack ≤ hi * min 1 (Inv.inv (slack * root)) := by
  have cY : 0 < Fintype.card Y := by omega
  have cM : 0 < Fintype.card M := by omega
  have neY : Nonempty Y := Fintype.card_pos_iff.mp cY
  have neM : Nonempty M := Fintype.card_pos_iff.mp cM
  have neH : Nonempty H := Nonempty.intro a
  have start : Exists fun (U : Y → M → H → ℝ) => IsLaw U ∧
      (∀ (y : Y) (m : M) (h : H), 0 < U y m h) ∧
      ∀ slack : ℝ, 0 ≤ slack → condGap U slack = 0 :=
    exists_zero_gap labels frees a b c ab ac bc
  refine Exists.elim start (fun U hU => ?_)
  refine Exists.elim (interior_witness U W hU.1 hW hU.2.1 top ht gapW) (fun V hV => ?_)
  refine Exists.elim (positive_gap_lower U V hU.1 hV.1 hU.2.1 hV.2.1 top hU.2.2 hV.2.2)
    (fun amp ha => ?_)
  refine Exists.elim (minimax_rate_range labels frees a b c ab ac bc)
    (fun lo h1 => ?_)
  refine Exists.elim h1 (fun hi h2 => ?_)
  refine Exists.elim h2 (fun slack0 h3 => ?_)
  have lo0 : 0 < lo := h3.1
  have hi0 : 0 < hi := h3.2.1
  have s00 : 0 < slack0 := h3.2.2.1
  have pp : 0 < amp * slack0 := mul_pos ha.1 s00
  refine Exists.intro (min lo (amp * slack0))
    (Exists.intro hi (And.intro (lt_min lo0 pp) (And.intro hi0 ?_)))
  intro n root slack hn r0 hroot hs st
  have base := h3.2.2.2 n root slack hn r0 hroot hs
  refine And.intro ?_ base.2.1
  have root1 : 1 ≤ root := root_ge_one root (n : ℝ) r0 hroot (one_le_cast n hn)
  have rpos : 0 < root := lt_of_lt_of_le zero_lt_one root1
  have sr : 0 < slack * root := mul_pos hs rpos
  have J0 : 0 ≤ Inv.inv (slack * root) := inv_nonneg.mpr (le_of_lt sr)
  have m0 : 0 ≤ min 1 (Inv.inv (slack * root)) := le_min zero_le_one J0
  cases le_total slack slack0 with
  | inl h =>
    have h5 : min lo (amp * slack0) * min 1 (Inv.inv (slack * root)) ≤
        lo * min 1 (Inv.inv (slack * root)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) m0
    exact le_trans h5 (base.1 h)
  | inr h =>
    have h5 : min lo (amp * slack0) * min 1 (Inv.inv (slack * root)) ≤
        (amp * slack0) * min 1 (Inv.inv (slack * root)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) m0
    have h6 : (amp * slack0) * min 1 (Inv.inv (slack * root)) ≤ amp * Inv.inv root :=
      large_slack amp slack0 slack root (Inv.inv (slack * root)) (Inv.inv root)
        (min 1 (Inv.inv (slack * root))) (le_of_lt ha.1) (le_of_lt s00) h rpos J0
        (inv_right_one (slack * root) sr.ne') (inv_right_one root rpos.ne') (min_le_right _ _)
    have h7 : amp * Inv.inv root ≤ minimaxRisk Y M H n slack :=
      ha.2 n root slack hn r0 hroot (le_of_lt hs) st
    exact le_trans h5 (le_trans h6 h7)

/-- Dichotomy at every positive slack level top. Either the minimax risk at top is zero at every
    sample size, or the matching rate holds on the whole interval of positive slack up to top. -/
theorem minimax_dichotomy {Y M H : Type} [Fintype Y] [DecidableEq Y] [Fintype M]
    [DecidableEq M] [Fintype H] [DecidableEq H] (labels : 2 ≤ Fintype.card Y)
    (frees : 1 ≤ Fintype.card M) (a b c : H) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (top : ℝ) (ht : 0 < top) :
    Or (∀ n : ℕ, minimaxRisk Y M H n top = 0)
      (Exists fun (lo : ℝ) => Exists fun (hi : ℝ) => 0 < lo ∧ 0 < hi ∧
        ∀ (n : ℕ) (root slack : ℝ), 1 ≤ n → 0 ≤ root → root * root = (n : ℝ) →
          0 < slack → slack ≤ top →
          lo * min 1 (Inv.inv (slack * root)) ≤ minimaxRisk Y M H n slack ∧
            minimaxRisk Y M H n slack ≤ hi * min 1 (Inv.inv (slack * root))) := by
  have cY : 0 < Fintype.card Y := by omega
  have neY : Nonempty Y := Fintype.card_pos_iff.mp cY
  have cH : 0 < Fintype.card H := Fintype.card_pos_iff.mpr (Nonempty.intro a)
  have resp : 1 ≤ Fintype.card H := by omega
  cases Classical.em (Exists fun (W : Y → M → H → ℝ) => IsLaw W ∧ 0 < condGap W top) with
  | inl hw =>
    refine Or.inr ?_
    refine Exists.elim hw (fun W h => ?_)
    exact minimax_rate_endpoint labels frees a b c ab ac bc top ht W h.1 h.2
  | inr hw =>
    refine Or.inl ?_
    intro n
    refine minimax_of_zero frees resp n top ?_
    intro P hP
    have up : ¬(0 < condGap P top) := fun hp => hw (Exists.intro P (And.intro hP hp))
    exact le_antisymm (not_lt.mp up) (gap_range_all P hP top (le_of_lt ht)).1

/-! Informative free symbols, first step. The outputs of an arbitrary conditional policy are
    projected onto two groups of labels. If every class law is dominated by a multiple of a
    two-label product law, the class successes of a group are controlled by the success of the
    projected policy in the two-label problem. The free symbol may depend on the label. -/

/-- Unpaid output mass of each group of labels. -/
noncomputable def groupFree {Y M : Type} [Fintype Y] (side : Y → Bool) (g : M → Y → ℝ)
    (m : M) (t : Bool) : ℝ :=
  ∑ y : Y, flag (side y) t * g m y

/-- Decoder mass of each group of labels. -/
noncomputable def groupDec {Y M H : Type} [Fintype Y] (side : Y → Bool)
    (e : M → (H → Bool) → Bool → Y → ℝ) (m : M) (f : H → Bool) (k : Bool) (t : Bool) : ℝ :=
  ∑ y : Y, flag (side y) t * e m f k y

theorem triple_swap {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] (K : Y → M → H → ℝ) :
    ∑ m : M, ∑ h : H, ∑ y : Y, K y m h = ∑ y : Y, ∑ m : M, ∑ h : H, K y m h := by
  have inner : ∑ m : M, ∑ h : H, ∑ y : Y, K y m h =
      ∑ m : M, ∑ y : Y, ∑ h : H, K y m h := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_comm]
  have outer : ∑ m : M, ∑ y : Y, ∑ h : H, K y m h =
      ∑ y : Y, ∑ m : M, ∑ h : H, K y m h := by
    rw [Finset.sum_comm]
  exact inner.trans outer

/-- Output probabilities of the projected policy are group sums of output probabilities. -/
theorem group_act {Y M H : Type} [Fintype Y] [Fintype H] [DecidableEq H] (side : Y → Bool)
    (g : M → Y → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (t : Bool) (m : M) (h : H) :
    act (groupFree side g) (groupDec side e) t m h =
      ∑ y : Y, flag (side y) t * act g e y m h := by
  have swap : ∑ f : H → Bool, ∑ y : Y, flag (side y) t * e m f (f h) y =
      ∑ y : Y, ∑ f : H → Bool, flag (side y) t * e m f (f h) y := by
    rw [Finset.sum_comm]
  have point : ∀ y : Y, flag (side y) t * act g e y m h =
      flag (side y) t * g m y + ∑ f : H → Bool, flag (side y) t * e m f (f h) y := by
    intro y
    unfold act
    rw [mul_add, Finset.mul_sum]
  have expand : ∑ y : Y, flag (side y) t * act g e y m h =
      ∑ y : Y, (flag (side y) t * g m y +
        ∑ f : H → Bool, flag (side y) t * e m f (f h) y) :=
    Finset.sum_congr rfl (fun y _ => point y)
  have split : ∑ y : Y, flag (side y) t * act g e y m h =
      (∑ y : Y, flag (side y) t * g m y) +
        ∑ y : Y, ∑ f : H → Bool, flag (side y) t * e m f (f h) y := by
    rw [expand, Finset.sum_add_distrib]
  have start : act (groupFree side g) (groupDec side e) t m h =
      (∑ y : Y, flag (side y) t * g m y) +
        ∑ f : H → Bool, ∑ y : Y, flag (side y) t * e m f (f h) y := rfl
  rw [start, swap, split]

/-- Projection inequality. If each class law is at most c times the two-label product law of its
    group, the total success of a group is at most c times the success of the projected policy. -/
theorem group_success_le {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (side : Y → Bool) (nu : M → ℝ) (L : Bool → H → ℝ) (c : Bool → ℝ) (P : Y → M → H → ℝ)
    (cap : ∀ (y : Y) (m : M) (h : H), P y m h ≤ c (side y) * prodLaw nu L (side y) m h)
    (g : M → Y → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (hg : ∀ m y, 0 ≤ g m y)
    (he : ∀ m f k y, 0 ≤ e m f k y) (t : Bool) :
    ∑ y : Y, flag (side y) t * condSuccess P g e y ≤
      c t * condSuccess (prodLaw nu L) (groupFree side g) (groupDec side e) t := by
  have point : ∀ (y : Y) (m : M) (h : H),
      flag (side y) t * (P y m h * act g e y m h) ≤
        c t * (prodLaw nu L t m h * (flag (side y) t * act g e y m h)) := by
    intro y m h
    have a0 : 0 ≤ act g e y m h := act_nonneg g e hg he y m h
    cases Classical.em (side y = t) with
    | inl hs =>
      have h1 : P y m h ≤ c t * prodLaw nu L t m h := by
        have h2 := cap y m h
        rw [hs] at h2
        exact h2
      have h3 : P y m h * act g e y m h ≤ (c t * prodLaw nu L t m h) * act g e y m h :=
        mul_le_mul_of_nonneg_right h1 a0
      have h4 : flag (side y) t = 1 := by
        rw [hs, flag_self]
      rw [h4]
      linarith
    | inr hs =>
      have h4 : flag (side y) t = 0 := flag_ne (side y) t hs
      rw [h4]
      simp
  have lhsSum : ∀ y : Y, flag (side y) t * condSuccess P g e y =
      ∑ m : M, ∑ h : H, flag (side y) t * (P y m h * act g e y m h) := by
    intro y
    have h0 : condSuccess P g e y = ∑ m : M, ∑ h : H, P y m h * act g e y m h := rfl
    rw [h0, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
  have cell : ∀ (m : M) (h : H),
      c t * (prodLaw nu L t m h * act (groupFree side g) (groupDec side e) t m h) =
        ∑ y : Y, c t * (prodLaw nu L t m h * (flag (side y) t * act g e y m h)) := by
    intro m h
    rw [group_act side g e t m h, Finset.mul_sum, Finset.mul_sum]
  have rhsSum : c t * condSuccess (prodLaw nu L) (groupFree side g) (groupDec side e) t =
      ∑ m : M, ∑ h : H, ∑ y : Y,
        c t * (prodLaw nu L t m h * (flag (side y) t * act g e y m h)) := by
    have h0 : condSuccess (prodLaw nu L) (groupFree side g) (groupDec side e) t =
        ∑ m : M, ∑ h : H,
          prodLaw nu L t m h * act (groupFree side g) (groupDec side e) t m h := rfl
    rw [h0, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun h _ => cell m h)
  have swap : ∑ m : M, ∑ h : H, ∑ y : Y,
      c t * (prodLaw nu L t m h * (flag (side y) t * act g e y m h)) =
        ∑ y : Y, ∑ m : M, ∑ h : H,
          c t * (prodLaw nu L t m h * (flag (side y) t * act g e y m h)) :=
    triple_swap (fun (y : Y) (m : M) (h : H) =>
      c t * (prodLaw nu L t m h * (flag (side y) t * act g e y m h)))
  have main : ∑ y : Y, flag (side y) t * condSuccess P g e y ≤
      ∑ y : Y, ∑ m : M, ∑ h : H,
        c t * (prodLaw nu L t m h * (flag (side y) t * act g e y m h)) := by
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [lhsSum y]
    exact Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun h _ => point y m h))
  exact le_trans main (le_of_eq (rhsSum.trans swap).symm)

/-- Scaled certificate. Suppose the law of each class is at most the size of its group times rho
    times the two-label product law. Then every worst-class level of a policy is at most rho
    times the success of the projected policy for either nonempty group. -/
theorem group_level {Y M H : Type} [Fintype Y] [Fintype M] [Fintype H] [DecidableEq H]
    (side : Y → Bool) (nu : M → ℝ) (L : Bool → H → ℝ) (rho : ℝ) (P : Y → M → H → ℝ)
    (cap : ∀ (y : Y) (m : M) (h : H), P y m h ≤
      ((∑ x : Y, flag (side x) (side y)) * rho) * prodLaw nu L (side y) m h)
    (g : M → Y → ℝ) (e : M → (H → Bool) → Bool → Y → ℝ) (hg : ∀ m y, 0 ≤ g m y)
    (he : ∀ m f k y, 0 ≤ e m f k y) (t : Bool) (size : 0 < ∑ x : Y, flag (side x) t)
    (val : ℝ) (hval : ∀ y, val ≤ condSuccess P g e y) :
    val ≤ rho * condSuccess (prodLaw nu L) (groupFree side g) (groupDec side e) t := by
  have up : ∑ y : Y, flag (side y) t * condSuccess P g e y ≤
      ((∑ x : Y, flag (side x) t) * rho) *
        condSuccess (prodLaw nu L) (groupFree side g) (groupDec side e) t :=
    group_success_le side nu L (fun (s : Bool) => (∑ x : Y, flag (side x) s) * rho) P cap g e
      hg he t
  have low : ∑ y : Y, flag (side y) t * val ≤
      ∑ y : Y, flag (side y) t * condSuccess P g e y :=
    Finset.sum_le_sum (fun y _ =>
      mul_le_mul_of_nonneg_left (hval y) (flag_range (side y) t).1)
  have pull : (∑ x : Y, flag (side x) t) * val = ∑ y : Y, flag (side y) t * val := by
    rw [Finset.sum_mul]
  have both : (∑ x : Y, flag (side x) t) * val ≤ (∑ x : Y, flag (side x) t) *
      (rho * condSuccess (prodLaw nu L) (groupFree side g) (groupDec side e) t) := by
    linarith
  exact cancel_left (∑ x : Y, flag (side x) t) val
    (rho * condSuccess (prodLaw nu L) (groupFree side g) (groupDec side e) t) size both

end RefitDetection
