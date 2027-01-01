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

/-! Upper envelopes for approximate separate design and approximate question
    commitment with one noiseless binary question. Mass, success and the
    paid/unpaid split come from the shared CalibrationDecision foundation. -/

namespace BinarySlack

/-- States S, actions A and a nonempty acceptable set in every state. Overlap is allowed. -/
structure Problem (S A : Type) where
  acc : S → A → Bool
  nonempty : ∀ s, ∃ a, acc s a = true

noncomputable def Problem.hit {S A : Type} (M : Problem S A) (s : S) (a : A) : ℝ :=
  if M.acc s a then 1 else 0

/-- A finite private lottery over deterministic plans. Every atom always acts. -/
structure Policy (S A I : Type) [Fintype I] where
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  buy : I → Bool
  ask : I → S → Bool
  free : I → A
  decode : I → Bool → A

noncomputable def Policy.fw {S A I : Type} [Fintype I] (P : Policy S A I) (i : I) : ℝ :=
  if P.buy i then 0 else P.w i

noncomputable def Policy.pw {S A I : Type} [Fintype I] (P : Policy S A I) (i : I) : ℝ :=
  if P.buy i then P.w i else 0

/-- Purchase probability. -/
noncomputable def Policy.cost {S A I : Type} [Fintype I] (P : Policy S A I) : ℝ :=
  CalibrationDecision.mass P.w P.buy

/-- Success probability in state s. -/
noncomputable def Policy.value {S A I : Type} [Fintype I] (P : Policy S A I) (M : Problem S A) (s : S) : ℝ :=
  CalibrationDecision.success P.w P.buy P.ask P.free P.decode (M.hit s) s

/-- Unnormalized success contribution of the unpaid branch. -/
noncomputable def Policy.unpaid {S A I : Type} [Fintype I] (P : Policy S A I) (M : Problem S A) (s : S) : ℝ :=
  ∑ i, P.fw i * M.hit s (P.free i)

/-- Unnormalized success contribution of the paid branch. -/
noncomputable def Policy.paid {S A I : Type} [Fintype I] (P : Policy S A I) (M : Problem S A) (s : S) : ℝ :=
  ∑ i, P.pw i * M.hit s (P.decode i (P.ask i s))

/-- Purchased mass of questions belonging to the event E. -/
noncomputable def Policy.purchased {S A I : Type} [Fintype I] (P : Policy S A I)
    (E : (S → Bool) → Bool) : ℝ :=
  CalibrationDecision.mass P.w (fun i => P.buy i && E (P.ask i))

def Policy.Unassisted {S A I : Type} [Fintype I] (P : Policy S A I) : Prop := ∀ i, P.buy i = false

def Policy.Compulsory {S A I : Type} [Fintype I] (P : Policy S A I) : Prop := ∀ i, P.buy i = true

def unassistedFloors {S A : Type} (M : Problem S A) : Set ℝ :=
  setOf (fun v : ℝ => ∃ I : Type, ∃ hI : Fintype I, ∃ P : Policy S A I,
    P.Unassisted ∧ ∀ s, v ≤ P.value M s)

def compulsoryFloors {S A : Type} (M : Problem S A) : Set ℝ :=
  setOf (fun v : ℝ => ∃ I : Type, ∃ hI : Fintype I, ∃ P : Policy S A I,
    P.Compulsory ∧ ∀ s, v ≤ P.value M s)

def jointRates {S A : Type} (M : Problem S A) (t : ℝ) : Set ℝ :=
  setOf (fun q : ℝ => ∃ I : Type, ∃ hI : Fintype I, ∃ P : Policy S A I,
    P.cost = q ∧ ∀ s, t ≤ P.value M s)

/-- Both branch floors are multiplied by the branch probability, so a null branch
    imposes no conditional requirement. -/
def separateRates {S A : Type} (M : Problem S A) (x y t η : ℝ) : Set ℝ :=
  setOf (fun q : ℝ => ∃ I : Type, ∃ hI : Fintype I, ∃ N : Policy S A I, N.cost = q ∧ (∀ s, t ≤ N.value M s) ∧
    (∀ s, (1 - q) * (x - η) ≤ N.unpaid M s) ∧ ∀ s, q * (y - η) ≤ N.paid M s)

/-- Decoders of N are unrestricted. Each purchased question mass is capped by the
    mass in a single compulsory lottery L that succeeds with probability y - η. -/
def refitRates {S A : Type} [Fintype S] (M : Problem S A) (y t η : ℝ) : Set ℝ :=
  setOf (fun q : ℝ => ∃ I : Type, ∃ hI : Fintype I, ∃ J : Type, ∃ hJ : Fintype J,
    ∃ N : Policy S A I, ∃ L : Policy S A J, N.cost = q ∧ (∀ s, t ≤ N.value M s) ∧ L.Compulsory ∧
    (∀ s, y - η ≤ L.value M s) ∧
    ∀ f : S → Bool, N.purchased (fun g => decide (g = f)) ≤
      L.purchased (fun g => decide (g = f)))

/-- x and y are the standalone optima, x < t ≤ y, and j is the minimum joint purchase. -/
structure Optima {S A : Type} (M : Problem S A) (x y t j : ℝ) : Prop where
  free : IsGreatest (unassistedFloors M) x
  paid : IsGreatest (compulsoryFloors M) y
  target_gt : x < t
  target_le : t ≤ y
  joint : IsLeast (jointRates M t) j

/-! Elementary real arithmetic. -/

theorem cancel_pos {a b c : ℝ} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  refine not_lt.mp (fun (hlt : b < a) => ?_)
  have hp : 0 < c * (a - b) := mul_pos hc (sub_pos.mpr hlt)
  linarith

theorem mul_div_self' {W : ℝ} (hW : 0 < W) (v : ℝ) : W * (v / W) = v := by
  have hne : W ≠ 0 := hW.ne'
  rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hne, mul_one]

theorem le_div_form {D q j : ℝ} (hD : 0 < D) (h : q * D ≤ 2 * j) : q ≤ 2 / D * j := by
  apply cancel_pos hD
  rw [← mul_assoc, mul_div_self' hD]
  linarith

theorem ratio_of_bound {q r j C : ℝ} (hj : 0 < j) (h1 : q ≤ r) (h2 : r ≤ C * j) :
    q / j ≤ C := by
  apply cancel_pos hj
  rw [mul_div_self' hj]
  exact h1.trans (h2.trans (mul_comm C j).le)

/-- The purchase-rate refinement s / j ≤ 2 - j in cleared form. -/
theorem rate_refinement {x A s j : ℝ} (hx1 : x < 1) (hA : 0 < A) (hj0 : 0 < j)
    (hj1 : j ≤ 1) (hjs : j ≤ s) (h1 : s * A ≤ j * x) (h2 : s * A ≤ j * (1 - x))
    (h3 : (1 - x) * (s - j) * A ≤ (1 - j) * (A - x * (1 - x))) :
    s ≤ (2 - j) * j := by
  have hx' : 0 < 1 - x := by linarith
  have hj' : 0 ≤ 1 - j := by linarith
  have a1 := mul_le_mul_of_nonneg_left h3 hj0.le
  have key : (1 - x) * ((s - j) * j) ≤ (1 - x) * ((1 - j) * (2 * j - s)) := by
    rcases le_total x (1 / 2) with hx | hx
    · have a2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hj' hx'.le)
      have e1 : (1 - x) * (s - j) * j ≤ (1 - j) * (j - s * (1 - x)) :=
        cancel_pos hA (by linarith)
      have hh : 0 ≤ 1 - 2 * x := by linarith
      have p := mul_nonneg (mul_nonneg hj' hj0.le) hh
      linarith
    · have hx0 : 0 ≤ x := by linarith
      have a2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hj' hx0)
      have e1 : (1 - x) * (s - j) * j ≤ (1 - j) * (j - s * x) :=
        cancel_pos hA (by linarith)
      have hh : 0 ≤ 2 * x - 1 := by linarith
      have hs : 0 ≤ s - j := by linarith
      have p := mul_nonneg (mul_nonneg hj' hs) hh
      linarith
  have k := cancel_pos hx' key
  linarith

/-! Basic facts about policies. -/

theorem hit_nonneg {S A : Type} (M : Problem S A) (s : S) (a : A) : 0 ≤ M.hit s a := by
  unfold Problem.hit
  cases M.acc s a <;> norm_num

theorem hit_le_one {S A : Type} (M : Problem S A) (s : S) (a : A) : M.hit s a ≤ 1 := by
  unfold Problem.hit
  cases M.acc s a <;> norm_num

theorem weighted_nonneg {J : Type} [Fintype J] (w v : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, 0 ≤ v i) : 0 ≤ ∑ i, w i * v i :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hv i))

theorem weighted_le {J : Type} [Fintype J] (w v : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, v i ≤ 1) : ∑ i, w i * v i ≤ ∑ i, w i := by
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h := mul_le_mul_of_nonneg_left (hv i) (hw i)
  linarith

theorem Policy.fw_nonneg {S A I : Type} [Fintype I] (P : Policy S A I) (i : I) : 0 ≤ P.fw i := by
  cases h : P.buy i <;> simp [Policy.fw, h, P.nonneg i]

theorem Policy.pw_nonneg {S A I : Type} [Fintype I] (P : Policy S A I) (i : I) : 0 ≤ P.pw i := by
  cases h : P.buy i <;> simp [Policy.pw, h, P.nonneg i]

theorem Policy.sum_pw {S A I : Type} [Fintype I] (P : Policy S A I) : ∑ i, P.pw i = P.cost := rfl

theorem Policy.sum_fw {S A I : Type} [Fintype I] (P : Policy S A I) : ∑ i, P.fw i = 1 - P.cost := by
  have h : ∑ i, (P.fw i + P.pw i) = ∑ i, P.w i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases hb : P.buy i <;> simp [Policy.fw, Policy.pw, hb]
  rw [Finset.sum_add_distrib, P.total] at h
  have hc : ∑ i, P.pw i = P.cost := rfl
  linarith

theorem Policy.cost_nonneg {S A I : Type} [Fintype I] (P : Policy S A I) : 0 ≤ P.cost := by
  have h : 0 ≤ ∑ i, P.pw i := Finset.sum_nonneg (fun i _ => P.pw_nonneg i)
  exact h

theorem Policy.cost_le_one {S A I : Type} [Fintype I] (P : Policy S A I) : P.cost ≤ 1 := by
  have h : 0 ≤ ∑ i, P.fw i := Finset.sum_nonneg (fun i _ => P.fw_nonneg i)
  rw [P.sum_fw] at h
  linarith

theorem Policy.value_split {S A I : Type} [Fintype I] (P : Policy S A I) (M : Problem S A) (s : S) :
    P.value M s = P.unpaid M s + P.paid M s := by
  have h := CalibrationDecision.split_success P.w P.buy P.ask P.free P.decode (M.hit s) s
  exact h

theorem Policy.unpaid_nonneg {S A I : Type} [Fintype I] (P : Policy S A I) (M : Problem S A) (s : S) :
    0 ≤ P.unpaid M s := by
  have h := weighted_nonneg P.fw (fun i => M.hit s (P.free i)) P.fw_nonneg
    (fun i => hit_nonneg M s (P.free i))
  exact h

theorem Policy.paid_nonneg {S A I : Type} [Fintype I] (P : Policy S A I) (M : Problem S A) (s : S) :
    0 ≤ P.paid M s := by
  have h := weighted_nonneg P.pw (fun i => M.hit s (P.decode i (P.ask i s))) P.pw_nonneg
    (fun i => hit_nonneg M s (P.decode i (P.ask i s)))
  exact h

theorem Policy.unpaid_le {S A I : Type} [Fintype I] (P : Policy S A I) (M : Problem S A) (s : S) :
    P.unpaid M s ≤ 1 - P.cost := by
  have h := weighted_le P.fw (fun i => M.hit s (P.free i)) P.fw_nonneg
    (fun i => hit_le_one M s (P.free i))
  have e := P.sum_fw
  have h' : P.unpaid M s ≤ ∑ i, P.fw i := h
  linarith

theorem Policy.paid_le {S A I : Type} [Fintype I] (P : Policy S A I) (M : Problem S A) (s : S) :
    P.paid M s ≤ P.cost := by
  have h := weighted_le P.pw (fun i => M.hit s (P.decode i (P.ask i s))) P.pw_nonneg
    (fun i => hit_le_one M s (P.decode i (P.ask i s)))
  exact h

theorem Policy.value_nonneg {S A I : Type} [Fintype I] (P : Policy S A I) (M : Problem S A) (s : S) :
    0 ≤ P.value M s := by
  have e := P.value_split M s
  have a := P.unpaid_nonneg M s
  have b := P.paid_nonneg M s
  linarith

theorem Policy.value_le_one {S A I : Type} [Fintype I] (P : Policy S A I) (M : Problem S A) (s : S) :
    P.value M s ≤ 1 := by
  have e := P.value_split M s
  have a := P.unpaid_le M s
  have b := P.paid_le M s
  linarith

theorem Policy.purchased_nonneg {S A I : Type} [Fintype I] (P : Policy S A I) (E : (S → Bool) → Bool) :
    0 ≤ P.purchased E := by
  show 0 ≤ ∑ i, (if (P.buy i && E (P.ask i)) then P.w i else 0)
  refine Finset.sum_nonneg (fun i _ => ?_)
  cases (P.buy i && E (P.ask i)) <;> simp [P.nonneg i]

theorem value_unassisted {S A I : Type} [Fintype I] (M : Problem S A) (P : Policy S A I)
    (h : P.Unassisted) (s : S) :
    P.value M s = ∑ i, P.w i * M.hit s (P.free i) := by
  unfold Policy.value CalibrationDecision.success
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hb : P.buy i = false := h i
  have e : CalibrationDecision.action P.buy P.ask P.free P.decode i s = P.free i := by
    simp [CalibrationDecision.action, hb]
  rw [e]

theorem value_compulsory {S A I : Type} [Fintype I] (M : Problem S A) (P : Policy S A I)
    (h : P.Compulsory) (s : S) :
    P.value M s = ∑ i, P.w i * M.hit s (P.decode i (P.ask i s)) := by
  unfold Policy.value CalibrationDecision.success
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hb : P.buy i = true := h i
  have e : CalibrationDecision.action P.buy P.ask P.free P.decode i s =
      P.decode i (P.ask i s) := by
    simp [CalibrationDecision.action, hb]
  rw [e]

theorem unassisted_pw {S A I : Type} [Fintype I] (P : Policy S A I) (h : P.Unassisted) (i : I) :
    P.pw i = 0 := by
  have hb : P.buy i = false := h i
  simp [Policy.pw, hb]

theorem compulsory_fw {S A I : Type} [Fintype I] (P : Policy S A I) (h : P.Compulsory) (i : I) :
    P.fw i = 0 := by
  have hb : P.buy i = true := h i
  simp [Policy.fw, hb]

theorem unassisted_cost {S A I : Type} [Fintype I] (P : Policy S A I) (h : P.Unassisted) : P.cost = 0 := by
  have h0 : ∑ i, P.pw i = 0 := Finset.sum_eq_zero (fun i _ => unassisted_pw P h i)
  exact h0

theorem compulsory_cost {S A I : Type} [Fintype I] (P : Policy S A I) (h : P.Compulsory) : P.cost = 1 := by
  have h0 : ∑ i, P.fw i = 0 := Finset.sum_eq_zero (fun i _ => compulsory_fw P h i)
  have h1 := P.sum_fw
  linarith

theorem unassisted_paid {S A I : Type} [Fintype I] (M : Problem S A) (P : Policy S A I)
    (h : P.Unassisted) (s : S) : P.paid M s = 0 := by
  show ∑ i, P.pw i * M.hit s (P.decode i (P.ask i s)) = 0
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [unassisted_pw P h i, zero_mul]

theorem compulsory_unpaid {S A I : Type} [Fintype I] (M : Problem S A) (P : Policy S A I)
    (h : P.Compulsory) (s : S) : P.unpaid M s = 0 := by
  show ∑ i, P.fw i * M.hit s (P.free i) = 0
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [compulsory_fw P h i, zero_mul]

theorem unassisted_unpaid {S A I : Type} [Fintype I] (M : Problem S A) (P : Policy S A I)
    (h : P.Unassisted) (s : S) : P.unpaid M s = P.value M s := by
  have e := P.value_split M s
  have e0 := unassisted_paid M P h s
  linarith

theorem compulsory_paid {S A I : Type} [Fintype I] (M : Problem S A) (P : Policy S A I)
    (h : P.Compulsory) (s : S) : P.paid M s = P.value M s := by
  have e := P.value_split M s
  have e0 := compulsory_unpaid M P h s
  linarith

theorem unassisted_purchased {S A I : Type} [Fintype I] (P : Policy S A I) (h : P.Unassisted)
    (E : (S → Bool) → Bool) : P.purchased E = 0 := by
  show ∑ i, (if (P.buy i && E (P.ask i)) then P.w i else 0) = 0
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hb : P.buy i = false := h i
  simp [hb]

/-! Normalized lotteries and optimality caps. -/

noncomputable def scaledPolicy {S A J : Type} [Fintype J] (w : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (b : Bool) (ask : J → S → Bool)
    (free : J → A) (decode : J → Bool → A) : Policy S A J :=
  Policy.mk (fun i => w i / (∑ k, w k))
    (fun i => div_nonneg (hw i) hpos.le)
    (by
      show ∑ i, w i / (∑ k, w k) = 1
      rw [← Finset.sum_div]
      exact div_self hpos.ne')
    (fun _ => b) ask free decode

theorem scaled_value_free {S A J : Type} [Fintype J] (M : Problem S A) (w : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (ask : J → S → Bool) (free : J → A)
    (decode : J → Bool → A) (s : S) :
    (scaledPolicy w hw hpos false ask free decode).value M s =
      (∑ i, w i * M.hit s (free i)) / (∑ i, w i) := by
  have e := value_unassisted M (scaledPolicy w hw hpos false ask free decode)
    (by intro i; rfl) s
  rw [e]
  show (∑ i : J, w i / (∑ k, w k) * M.hit s (free i)) =
    (∑ i, w i * M.hit s (free i)) / (∑ i, w i)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [div_mul_eq_mul_div]

theorem scaled_value_paid {S A J : Type} [Fintype J] (M : Problem S A) (w : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (ask : J → S → Bool) (free : J → A)
    (decode : J → Bool → A) (s : S) :
    (scaledPolicy w hw hpos true ask free decode).value M s =
      (∑ i, w i * M.hit s (decode i (ask i s))) / (∑ i, w i) := by
  have e := value_compulsory M (scaledPolicy w hw hpos true ask free decode)
    (by intro i; rfl) s
  rw [e]
  show (∑ i : J, w i / (∑ k, w k) * M.hit s (decode i (ask i s))) =
    (∑ i, w i * M.hit s (decode i (ask i s))) / (∑ i, w i)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [div_mul_eq_mul_div]

theorem div_mono_pos {a b W : ℝ} (hW : 0 < W) (h : a ≤ b) : a / W ≤ b / W := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hW.le)

/-- Any finite nonnegative action measure has floor at most its mass times x. -/
theorem free_cap {S A J : Type} [hS : Nonempty S] [hJ : Fintype J] (M : Problem S A) {x : ℝ}
    (hx : IsGreatest (unassistedFloors M) x) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (act : J → A) (v : ℝ) (hv : ∀ s, v ≤ ∑ i, w i * M.hit s (act i)) :
    v ≤ (∑ i, w i) * x := by
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  rcases hW.eq_or_lt with h0 | hpos
  · obtain ⟨s⟩ := hS
    have h1 := hv s
    have h2 : ∑ i, w i * M.hit s (act i) ≤ ∑ i, w i :=
      weighted_le w (fun i => M.hit s (act i)) hw (fun i => hit_le_one M s (act i))
    have h0' : ∑ i, w i = 0 := h0.symm
    have h3 : (∑ i, w i) * x = 0 := by rw [h0', zero_mul]
    linarith
  · have hmem : v / (∑ i, w i) ∈ unassistedFloors M := by
      show ∃ I : Type, ∃ hI : Fintype I, ∃ P : Policy S A I,
        P.Unassisted ∧ ∀ s, v / (∑ i, w i) ≤ P.value M s
      refine ⟨J, hJ, scaledPolicy w hw hpos false (fun _ _ => false) act (fun i _ => act i),
        ?_, ?_⟩
      · intro i
        rfl
      · intro s
        rw [scaled_value_free]
        exact div_mono_pos hpos (hv s)
    have hle : v / (∑ i, w i) ≤ x := hx.2 hmem
    exact (mul_div_self' hpos v).symm.le.trans
      (mul_le_mul_of_nonneg_left hle hpos.le)

/-- The corresponding cap for compulsory questions. -/
theorem paid_cap {S A J : Type} [hS : Nonempty S] [hJ : Fintype J] (M : Problem S A) {y : ℝ}
    (hy : IsGreatest (compulsoryFloors M) y) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ask : J → S → Bool) (decode : J → Bool → A) (v : ℝ)
    (hv : ∀ s, v ≤ ∑ i, w i * M.hit s (decode i (ask i s))) :
    v ≤ (∑ i, w i) * y := by
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  rcases hW.eq_or_lt with h0 | hpos
  · obtain ⟨s⟩ := hS
    have h1 := hv s
    have h2 : ∑ i, w i * M.hit s (decode i (ask i s)) ≤ ∑ i, w i :=
      weighted_le w (fun i => M.hit s (decode i (ask i s))) hw
        (fun i => hit_le_one M s (decode i (ask i s)))
    have h0' : ∑ i, w i = 0 := h0.symm
    have h3 : (∑ i, w i) * y = 0 := by rw [h0', zero_mul]
    linarith
  · have hmem : v / (∑ i, w i) ∈ compulsoryFloors M := by
      show ∃ I : Type, ∃ hI : Fintype I, ∃ P : Policy S A I,
        P.Compulsory ∧ ∀ s, v / (∑ i, w i) ≤ P.value M s
      refine ⟨J, hJ, scaledPolicy w hw hpos true ask (fun i => decode i true) decode, ?_, ?_⟩
      · intro i
        rfl
      · intro s
        rw [scaled_value_paid]
        exact div_mono_pos hpos (hv s)
    have hle : v / (∑ i, w i) ≤ y := hy.2 hmem
    exact (mul_div_self' hpos v).symm.le.trans
      (mul_le_mul_of_nonneg_left hle hpos.le)

theorem paid_cap2 {S A J K : Type} [Nonempty S] [Fintype J] [Fintype K]
    (M : Problem S A) {y : ℝ} (hy : IsGreatest (compulsoryFloors M) y)
    (w : J → ℝ) (v : K → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ k, 0 ≤ v k)
    (q1 : J → S → Bool) (d1 : J → Bool → A) (q2 : K → S → Bool) (d2 : K → Bool → A)
    (c : ℝ)
    (hc : ∀ s, c ≤ ∑ i, w i * M.hit s (d1 i (q1 i s)) +
      ∑ k, v k * M.hit s (d2 k (q2 k s))) :
    c ≤ (∑ i, w i + ∑ k, v k) * y := by
  have h := paid_cap M hy (Sum.elim w v)
    (by
      intro z
      rcases z with i | k
      · exact hw i
      · exact hv k)
    (Sum.elim q1 q2) (Sum.elim d1 d2) c
    (by
      intro s
      rw [Fintype.sum_sum_type]
      exact hc s)
  rw [Fintype.sum_sum_type] at h
  exact h

/-! Consequences of optimality for an arbitrary feasible policy. -/

/-- Splitting each paid plan into its two endpoints gives t ≤ (1 + cost) x. -/
theorem two_action {S A I : Type} [Nonempty S] [Fintype I] (M : Problem S A) {x t : ℝ}
    (hx : IsGreatest (unassistedFloors M) x) (P : Policy S A I)
    (hP : ∀ s, t ≤ P.value M s) : t ≤ (1 + P.cost) * x := by
  have hv : ∀ s, t ≤ ∑ i, P.fw i * M.hit s (P.free i) +
      (∑ i, P.pw i * M.hit s (P.decode i true) +
        ∑ i, P.pw i * M.hit s (P.decode i false)) := by
    intro s
    have h1 := hP s
    have h1' := P.value_split M s
    have h2 : P.paid M s ≤ ∑ i, P.pw i * M.hit s (P.decode i true) +
        ∑ i, P.pw i * M.hit s (P.decode i false) := by
      unfold Policy.paid
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have a := mul_nonneg (P.pw_nonneg i) (hit_nonneg M s (P.decode i true))
      have b := mul_nonneg (P.pw_nonneg i) (hit_nonneg M s (P.decode i false))
      cases hb : P.ask i s
      · linarith
      · linarith
    have h3 : P.unpaid M s = ∑ i, P.fw i * M.hit s (P.free i) := rfl
    linarith
  have cap := free_cap M hx (Sum.elim P.fw (Sum.elim P.pw P.pw))
    (by
      intro z
      rcases z with i | i | i
      · exact P.fw_nonneg i
      · exact P.pw_nonneg i
      · exact P.pw_nonneg i)
    (Sum.elim P.free (Sum.elim (fun i => P.decode i true) (fun i => P.decode i false))) t
    (by
      intro s
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      exact hv s)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at cap
  have cap' : t ≤ (∑ i, P.fw i + (∑ i, P.pw i + ∑ i, P.pw i)) * x := cap
  rw [P.sum_fw, P.sum_pw] at cap'
  linarith

/-- Keeping only unpaid atoms gives t - cost ≤ (1 - cost) x. -/
theorem unpaid_action {S A I : Type} [Nonempty S] [Fintype I] (M : Problem S A) {x t : ℝ}
    (hx : IsGreatest (unassistedFloors M) x) (P : Policy S A I)
    (hP : ∀ s, t ≤ P.value M s) : t - P.cost ≤ (1 - P.cost) * x := by
  have hv : ∀ s, t - P.cost ≤ ∑ i, P.fw i * M.hit s (P.free i) := by
    intro s
    have h1 := hP s
    have h1' := P.value_split M s
    have h2 := P.paid_le M s
    have h3 : P.unpaid M s = ∑ i, P.fw i * M.hit s (P.free i) := rfl
    linarith
  have cap := free_cap M hx P.fw P.fw_nonneg P.free (t - P.cost) hv
  rw [P.sum_fw] at cap
  exact cap

theorem prod_weights {J K : Type} [Fintype J] [Fintype K] (u : J → ℝ) (m : K → ℝ)
    (hm : ∑ k, m k = 1) : ∑ z : J × K, u z.1 * m z.2 = ∑ i, u i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show ∑ k, u i * m k = u i
  rw [← Finset.mul_sum, hm, mul_one]

/-- Ask whether the first action is acceptable and otherwise play an independent draw. -/
theorem upgrade_sum {S A J K : Type} [Fintype J] [Fintype K] (M : Problem S A)
    (u : J → ℝ) (m : K → ℝ) (hm : ∑ k, m k = 1) (a : J → A) (b : K → A) (s : S) :
    ∑ z : J × K, (u z.1 * m z.2) *
        M.hit s (if M.acc s (a z.1) then a z.1 else b z.2) =
      (∑ i, u i * M.hit s (a i)) +
        ((∑ i, u i) - ∑ i, u i * M.hit s (a i)) * (∑ k, m k * M.hit s (b k)) := by
  have inner : ∀ i, ∑ k, (u i * m k) * M.hit s (if M.acc s (a i) then a i else b k) =
      u i * M.hit s (a i) +
        (u i - u i * M.hit s (a i)) * (∑ k, m k * M.hit s (b k)) := by
    intro i
    by_cases h : M.acc s (a i) = true
    · have hh : M.hit s (a i) = 1 := by
        unfold Problem.hit
        exact if_pos h
      have e : ∀ k, (u i * m k) * M.hit s (if M.acc s (a i) then a i else b k) =
          u i * m k := by
        intro k
        rw [if_pos h, hh, mul_one]
      rw [Finset.sum_congr rfl (fun k _ => e k), ← Finset.mul_sum, hm, hh]
      linarith only
    · have hh : M.hit s (a i) = 0 := by
        unfold Problem.hit
        exact if_neg h
      have e : ∀ k, (u i * m k) * M.hit s (if M.acc s (a i) then a i else b k) =
          u i * (m k * M.hit s (b k)) := by
        intro k
        rw [if_neg h, mul_assoc]
      rw [Finset.sum_congr rfl (fun k _ => e k), ← Finset.mul_sum, hh]
      linarith only
  have h1 : ∑ z : J × K, (u z.1 * m z.2) *
        M.hit s (if M.acc s (a z.1) then a z.1 else b z.2) =
      ∑ i, ∑ k, (u i * m k) * M.hit s (if M.acc s (a i) then a i else b k) := by
    exact Fintype.sum_prod_type _
  have h2 : ∑ i, ∑ k, (u i * m k) * M.hit s (if M.acc s (a i) then a i else b k) =
      ∑ i, (u i * M.hit s (a i) +
        (u i - u i * M.hit s (a i)) * (∑ k, m k * M.hit s (b k))) :=
    Finset.sum_congr rfl (fun i _ => inner i)
  have h3 : ∑ i, (u i * M.hit s (a i) +
        (u i - u i * M.hit s (a i)) * (∑ k, m k * M.hit s (b k))) =
      (∑ i, u i * M.hit s (a i)) +
        ((∑ i, u i) - ∑ i, u i * M.hit s (a i)) * (∑ k, m k * M.hit s (b k)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  exact h1.trans (h2.trans h3)

/-- Primal form of the manuscript rate inequality. Unpaid atoms are upgraded by an
    optimal independent action and paid atoms are scaled by 1 - x. -/
theorem upgrade {S A I J : Type} [Nonempty S] [Fintype I] [Fintype J]
    (M : Problem S A) {x y t : ℝ}
    (hy : IsGreatest (compulsoryFloors M) y) (F : Policy S A J) (hF : F.Unassisted)
    (hFx : ∀ s, x ≤ F.value M s) (hx1 : x ≤ 1) (P : Policy S A I)
    (hP : ∀ s, t ≤ P.value M s) :
    (1 - x) * t + (1 - P.cost) * x ≤ ((1 - x) * P.cost + (1 - P.cost)) * y := by
  have hx1' : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hv : ∀ s, (1 - x) * t + (1 - P.cost) * x ≤
      ∑ i, ((1 - x) * P.pw i) * M.hit s (P.decode i (P.ask i s)) +
      ∑ z : I × J, (P.fw z.1 * F.w z.2) *
        M.hit s (if M.acc s (P.free z.1) then P.free z.1 else F.free z.2) := by
    intro s
    have e1 : ∑ i, ((1 - x) * P.pw i) * M.hit s (P.decode i (P.ask i s)) =
        (1 - x) * P.paid M s := by
      unfold Policy.paid
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
    have e2 := upgrade_sum M P.fw F.w F.total P.free F.free s
    have e3 := value_unassisted M F hF s
    have e4 : ∑ i, P.fw i * M.hit s (P.free i) = P.unpaid M s := rfl
    rw [e1, e2, P.sum_fw, ← e3, e4]
    have h1 := hP s
    rw [P.value_split M s] at h1
    have h2 := P.unpaid_le M s
    have h3 := hFx s
    have r1 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
    have r2 := mul_nonneg hx1' (sub_nonneg.mpr h1)
    linarith
  have cap := paid_cap2 M hy (fun i : I => (1 - x) * P.pw i)
    (fun z : I × J => P.fw z.1 * F.w z.2)
    (fun i => mul_nonneg hx1' (P.pw_nonneg i))
    (fun z => mul_nonneg (P.fw_nonneg z.1) (F.nonneg z.2))
    P.ask P.decode (fun z s => M.acc s (P.free z.1))
    (fun z b => if b then P.free z.1 else F.free z.2)
    ((1 - x) * t + (1 - P.cost) * x) hv
  have cap' : (1 - x) * t + (1 - P.cost) * x ≤
      (∑ i, (1 - x) * P.pw i + ∑ z : I × J, P.fw z.1 * F.w z.2) * y := cap
  rw [← Finset.mul_sum, P.sum_pw, prod_weights P.fw F.w F.total, P.sum_fw] at cap'
  exact cap'

/-! Mixtures of policies. -/

theorem sum_mix {I J : Type} [Fintype I] [Fintype J] (f : Sum I J → ℝ) (g : I → ℝ)
    (h : J → ℝ) (a b : ℝ) (hg : ∀ i, f (Sum.inl i) = a * g i)
    (hh : ∀ i, f (Sum.inr i) = b * h i) :
    ∑ z, f z = a * (∑ i, g i) + b * (∑ i, h i) := by
  have e1 : ∑ i, f (Sum.inl i) = a * (∑ i, g i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hg i)
  have e2 : ∑ i, f (Sum.inr i) = b * (∑ i, h i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hh i)
  rw [Fintype.sum_sum_type, e1, e2]

noncomputable def mix {S A I J : Type} [Fintype I] [Fintype J] (a : ℝ) (h0 : 0 ≤ a)
    (h1 : a ≤ 1) (P : Policy S A I) (Q : Policy S A J) : Policy S A (Sum I J) :=
  Policy.mk (Sum.elim (fun i => a * P.w i) (fun i => (1 - a) * Q.w i))
    (by
      intro z
      rcases z with i | i
      · exact mul_nonneg h0 (P.nonneg i)
      · exact mul_nonneg (sub_nonneg.mpr h1) (Q.nonneg i))
    (by
      have h := sum_mix (I := I) (J := J)
        (Sum.elim (fun i => a * P.w i) (fun i => (1 - a) * Q.w i)) P.w Q.w a (1 - a)
        (fun _ => rfl) (fun _ => rfl)
      rw [P.total, Q.total] at h
      have h' : a * 1 + (1 - a) * 1 = 1 := by linarith only
      exact h.trans h')
    (Sum.elim P.buy Q.buy) (Sum.elim P.ask Q.ask) (Sum.elim P.free Q.free)
    (Sum.elim P.decode Q.decode)

theorem mix_pw_inl {S A I J : Type} [Fintype I] [Fintype J] (a : ℝ) (h0 : 0 ≤ a)
    (h1 : a ≤ 1) (P : Policy S A I) (Q : Policy S A J) (i : I) :
    (mix a h0 h1 P Q).pw (Sum.inl i) = a * P.pw i := by
  show (if P.buy i then a * P.w i else 0) = a * (if P.buy i then P.w i else 0)
  cases P.buy i <;> simp

theorem mix_pw_inr {S A I J : Type} [Fintype I] [Fintype J] (a : ℝ) (h0 : 0 ≤ a)
    (h1 : a ≤ 1) (P : Policy S A I) (Q : Policy S A J) (i : J) :
    (mix a h0 h1 P Q).pw (Sum.inr i) = (1 - a) * Q.pw i := by
  show (if Q.buy i then (1 - a) * Q.w i else 0) =
    (1 - a) * (if Q.buy i then Q.w i else 0)
  cases Q.buy i <;> simp

theorem mix_fw_inl {S A I J : Type} [Fintype I] [Fintype J] (a : ℝ) (h0 : 0 ≤ a)
    (h1 : a ≤ 1) (P : Policy S A I) (Q : Policy S A J) (i : I) :
    (mix a h0 h1 P Q).fw (Sum.inl i) = a * P.fw i := by
  show (if P.buy i then 0 else a * P.w i) = a * (if P.buy i then 0 else P.w i)
  cases P.buy i <;> simp

theorem mix_fw_inr {S A I J : Type} [Fintype I] [Fintype J] (a : ℝ) (h0 : 0 ≤ a)
    (h1 : a ≤ 1) (P : Policy S A I) (Q : Policy S A J) (i : J) :
    (mix a h0 h1 P Q).fw (Sum.inr i) = (1 - a) * Q.fw i := by
  show (if Q.buy i then 0 else (1 - a) * Q.w i) =
    (1 - a) * (if Q.buy i then 0 else Q.w i)
  cases Q.buy i <;> simp

theorem cost_mix {S A I J : Type} [Fintype I] [Fintype J] (a : ℝ) (h0 : 0 ≤ a)
    (h1 : a ≤ 1) (P : Policy S A I) (Q : Policy S A J) :
    (mix a h0 h1 P Q).cost = a * P.cost + (1 - a) * Q.cost := by
  have h := sum_mix (I := I) (J := J) (mix a h0 h1 P Q).pw P.pw Q.pw a (1 - a)
    (fun i => mix_pw_inl a h0 h1 P Q i) (fun i => mix_pw_inr a h0 h1 P Q i)
  exact h

theorem unpaid_mix {S A I J : Type} [Fintype I] [Fintype J] (M : Problem S A) (a : ℝ)
    (h0 : 0 ≤ a) (h1 : a ≤ 1) (P : Policy S A I) (Q : Policy S A J) (s : S) :
    (mix a h0 h1 P Q).unpaid M s = a * P.unpaid M s + (1 - a) * Q.unpaid M s := by
  have h := sum_mix (I := I) (J := J)
    (fun z => (mix a h0 h1 P Q).fw z * M.hit s ((mix a h0 h1 P Q).free z))
    (fun i => P.fw i * M.hit s (P.free i)) (fun i => Q.fw i * M.hit s (Q.free i))
    a (1 - a)
    (fun i => by
      show (mix a h0 h1 P Q).fw (Sum.inl i) * M.hit s (P.free i) =
        a * (P.fw i * M.hit s (P.free i))
      rw [mix_fw_inl, mul_assoc])
    (fun i => by
      show (mix a h0 h1 P Q).fw (Sum.inr i) * M.hit s (Q.free i) =
        (1 - a) * (Q.fw i * M.hit s (Q.free i))
      rw [mix_fw_inr, mul_assoc])
  exact h

theorem paid_mix {S A I J : Type} [Fintype I] [Fintype J] (M : Problem S A) (a : ℝ)
    (h0 : 0 ≤ a) (h1 : a ≤ 1) (P : Policy S A I) (Q : Policy S A J) (s : S) :
    (mix a h0 h1 P Q).paid M s = a * P.paid M s + (1 - a) * Q.paid M s := by
  have h := sum_mix (I := I) (J := J)
    (fun z => (mix a h0 h1 P Q).pw z *
      M.hit s ((mix a h0 h1 P Q).decode z ((mix a h0 h1 P Q).ask z s)))
    (fun i => P.pw i * M.hit s (P.decode i (P.ask i s)))
    (fun i => Q.pw i * M.hit s (Q.decode i (Q.ask i s))) a (1 - a)
    (fun i => by
      show (mix a h0 h1 P Q).pw (Sum.inl i) *
          M.hit s (P.decode i (P.ask i s)) =
        a * (P.pw i * M.hit s (P.decode i (P.ask i s)))
      rw [mix_pw_inl, mul_assoc])
    (fun i => by
      show (mix a h0 h1 P Q).pw (Sum.inr i) *
          M.hit s (Q.decode i (Q.ask i s)) =
        (1 - a) * (Q.pw i * M.hit s (Q.decode i (Q.ask i s)))
      rw [mix_pw_inr, mul_assoc])
  exact h

theorem value_mix {S A I J : Type} [Fintype I] [Fintype J] (M : Problem S A) (a : ℝ)
    (h0 : 0 ≤ a) (h1 : a ≤ 1) (P : Policy S A I) (Q : Policy S A J) (s : S) :
    (mix a h0 h1 P Q).value M s = a * P.value M s + (1 - a) * Q.value M s := by
  have e := (mix a h0 h1 P Q).value_split M s
  have e1 := P.value_split M s
  have e2 := Q.value_split M s
  rw [e, e1, e2, unpaid_mix, paid_mix]
  linarith only

theorem purchased_mix {S A I J : Type} [Fintype I] [Fintype J] (a : ℝ) (h0 : 0 ≤ a)
    (h1 : a ≤ 1) (P : Policy S A I) (Q : Policy S A J) (E : (S → Bool) → Bool) :
    (mix a h0 h1 P Q).purchased E = a * P.purchased E + (1 - a) * Q.purchased E := by
  have h := sum_mix (I := I) (J := J)
    (fun z => if ((mix a h0 h1 P Q).buy z && E ((mix a h0 h1 P Q).ask z))
      then (mix a h0 h1 P Q).w z else 0)
    (fun i => if (P.buy i && E (P.ask i)) then P.w i else 0)
    (fun i => if (Q.buy i && E (Q.ask i)) then Q.w i else 0) a (1 - a)
    (fun i => by
      show (if (P.buy i && E (P.ask i)) then a * P.w i else 0) =
        a * (if (P.buy i && E (P.ask i)) then P.w i else 0)
      cases (P.buy i && E (P.ask i)) <;> simp)
    (fun i => by
      show (if (Q.buy i && E (Q.ask i)) then (1 - a) * Q.w i else 0) =
        (1 - a) * (if (Q.buy i && E (Q.ask i)) then Q.w i else 0)
      cases (Q.buy i && E (Q.ask i)) <;> simp)
  exact h

/-- Mix the joint plan with weight θ and the exact standalone mixture with weight 1 - θ. -/
theorem mixture_facts {S A I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (M : Problem S A) (P : Policy S A I) (F : Policy S A J) (G : Policy S A K)
    {x y t σ θ : ℝ} (hPt : ∀ s, t ≤ P.value M s)
    (hF : F.Unassisted) (hFx : ∀ s, x ≤ F.value M s)
    (hG : G.Compulsory) (hGy : ∀ s, y ≤ G.value M s)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hσ : σ * (y - x) = t - x) :
    (mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F)).cost = θ * P.cost + (1 - θ) * σ ∧
    (∀ s, t ≤ (mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F)).value M s) ∧
    (∀ s, θ * (t - P.cost) + (1 - θ) * ((1 - σ) * x) ≤
      (mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F)).unpaid M s) ∧
    (∀ s, (1 - θ) * (σ * y) ≤ (mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F)).paid M s) := by
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hσ' : 0 ≤ 1 - σ := sub_nonneg.mpr hσ1
  have cN : (mix σ hσ0 hσ1 G F).cost = σ := by
    rw [cost_mix, compulsory_cost G hG, unassisted_cost F hF]
    linarith only
  have uN : ∀ s, (1 - σ) * x ≤ (mix σ hσ0 hσ1 G F).unpaid M s := by
    intro s
    rw [unpaid_mix, compulsory_unpaid M G hG s, unassisted_unpaid M F hF s]
    have r := mul_le_mul_of_nonneg_left (hFx s) hσ'
    linarith
  have pN : ∀ s, σ * y ≤ (mix σ hσ0 hσ1 G F).paid M s := by
    intro s
    rw [paid_mix, compulsory_paid M G hG s, unassisted_paid M F hF s]
    have r := mul_le_mul_of_nonneg_left (hGy s) hσ0
    linarith
  have vN : ∀ s, t ≤ (mix σ hσ0 hσ1 G F).value M s := by
    intro s
    have e := (mix σ hσ0 hσ1 G F).value_split M s
    have r1 := uN s
    have r2 := pN s
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cost_mix, cN]
  · intro s
    rw [value_mix]
    have r1 := mul_le_mul_of_nonneg_left (hPt s) hθ0
    have r2 := mul_le_mul_of_nonneg_left (vN s) hθ'
    linarith
  · intro s
    rw [unpaid_mix]
    have d : t - P.cost ≤ P.unpaid M s := by
      have d1 := hPt s
      have d2 := P.value_split M s
      have d3 := P.paid_le M s
      linarith
    have r1 := mul_le_mul_of_nonneg_left d hθ0
    have r2 := mul_le_mul_of_nonneg_left (uN s) hθ'
    linarith
  · intro s
    rw [paid_mix]
    have r1 := mul_nonneg hθ0 (P.paid_nonneg M s)
    have r2 := mul_le_mul_of_nonneg_left (pN s) hθ'
    linarith

/-! Common inequalities at the optima. Here σ is the exact separate purchase rate. -/

theorem core {S A : Type} [hS : Nonempty S] (M : Problem S A) {x y t j : ℝ}
    (h : Optima M x y t j) :
    ∃ σ : ℝ, 0 < x ∧ x < 1 ∧ y ≤ 1 ∧ 0 < j ∧ j ≤ 1 ∧ 0 < σ ∧ σ ≤ 1 ∧ j ≤ σ ∧
      σ * (y - x) = t - x ∧ σ ≤ (2 - j) * j ∧ σ * (1 - x) ≤ j ∧
      2 * y * σ ≤ 3 * j := by
  obtain ⟨J, hJ, F, hF, hFx⟩ := h.free.1
  obtain ⟨K, hK, G, hG, hGy⟩ := h.paid.1
  obtain ⟨I, hI, P, hPc, hPt⟩ := h.joint.1
  have hxt := h.target_gt
  have hty := h.target_le
  have hy1 : y ≤ 1 := by
    obtain ⟨s0⟩ := hS
    exact (hGy s0).trans (G.value_le_one M s0)
  have hj0 : 0 ≤ j := by
    have r := P.cost_nonneg
    linarith
  have hj1 : j ≤ 1 := by
    have r := P.cost_le_one
    linarith
  have i1 := two_action M h.free P hPt
  rw [hPc] at i1
  have i2 := unpaid_action M h.free P hPt
  rw [hPc] at i2
  have hx0 : 0 < x := by
    refine not_le.mp (fun (hn' : x ≤ 0) => ?_)
    have r := mul_nonneg hj0 (neg_nonneg.mpr hn')
    linarith
  have hj : 0 < j := by
    refine not_le.mp (fun (hn : j ≤ 0) => ?_)
    have hz : j = 0 := le_antisymm hn hj0
    rw [hz] at i1
    linarith
  have hx1 : x < 1 := by linarith
  have i3 := upgrade M h.paid F hF hFx hx1.le P hPt
  rw [hPc] at i3
  have i4 := upgrade M h.paid F hF hFx hx1.le F hFx
  rw [unassisted_cost F hF] at i4
  have hA : 0 < y - x := by linarith
  have hx' : 0 < 1 - x := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ * (y - x) = t - x :=
    ⟨(t - x) / (y - x), by rw [mul_comm]; exact mul_div_self' hA _⟩
  have hσ0 : 0 < σ := by
    refine not_le.mp (fun (hn' : σ ≤ 0) => ?_)
    have r := mul_nonneg (neg_nonneg.mpr hn') hA.le
    linarith
  have hσ1 : σ ≤ 1 := cancel_pos hA (by linarith)
  have hmem : σ ∈ jointRates M t := by
    obtain ⟨m1, m2, _, _⟩ := mixture_facts M P F G hPt hF hFx hG hGy hσ0.le hσ1
      (le_refl (0 : ℝ)) zero_le_one hσ
    show ∃ U : Type, ∃ hU : Fintype U, ∃ N : Policy S A U,
      N.cost = σ ∧ ∀ s, t ≤ N.value M s
    refine ⟨_, _, _, ?_, m2⟩
    rw [m1]
    linarith only
  have hjσ : j ≤ σ := h.joint.2 hmem
  have h1 : σ * (y - x) ≤ j * x := by linarith
  have h2 : σ * (y - x) ≤ j * (1 - x) := by linarith
  have h3 : (1 - x) * (σ - j) * (y - x) ≤ (1 - j) * ((y - x) - x * (1 - x)) := by
    have e : x + σ * (y - x) = t := by linarith
    have e3 : (1 - x) * t = (1 - x) * (x + σ * (y - x)) := by rw [e]
    linarith
  have rate := rate_refinement hx1 hA hj hj1 hjσ h1 h2 h3
  have h4 : x * (1 - x) ≤ y - x := by linarith
  have p := mul_le_mul_of_nonneg_left h4 hσ0.le
  have h5 : σ * (1 - x) ≤ j := cancel_pos hx0 (by linarith)
  have h6 : σ * x ≤ j := cancel_pos hx' (by linarith)
  have h7 : 2 * y * σ ≤ 3 * j := by linarith
  exact ⟨σ, hx0, hx1, hy1, hj, hj1, hσ0, hσ1, hjσ, hσ, rate, h5, h7⟩

/-! Approximate separate optimization. -/

theorem separate_feasible {S A I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (M : Problem S A) (P : Policy S A I) (F : Policy S A J) (G : Policy S A K)
    {x y t j σ θ η q : ℝ} (hPc : P.cost = j) (hPt : ∀ s, t ≤ P.value M s)
    (hF : F.Unassisted) (hFx : ∀ s, x ≤ F.value M s)
    (hG : G.Compulsory) (hGy : ∀ s, y ≤ G.value M s)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hσ : σ * (y - x) = t - x) (hq : q = θ * j + (1 - θ) * σ)
    (hu : (1 - q) * (x - η) ≤ θ * (t - j) + (1 - θ) * ((1 - σ) * x))
    (hp : q * (y - η) ≤ (1 - θ) * (σ * y)) : q ∈ separateRates M x y t η := by
  rw [← hPc] at hq hu
  obtain ⟨m1, m2, m3, m4⟩ :=
    mixture_facts M P F G hPt hF hFx hG hGy hσ0 hσ1 hθ0 hθ1 hσ
  show ∃ U : Type, ∃ hU : Fintype U, ∃ N : Policy S A U, N.cost = q ∧ (∀ s, t ≤ N.value M s) ∧
    (∀ s, (1 - q) * (x - η) ≤ N.unpaid M s) ∧ ∀ s, q * (y - η) ≤ N.paid M s
  exact ⟨_, _, mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F), m1.trans hq.symm, m2,
    fun s => hu.trans (m3 s), fun s => hp.trans (m4 s)⟩

/-- The allocation giving the joint plan the fraction η / y of all purchases. Both
    branch floors and the sharp numerical envelope are checked. -/
theorem separate_numeric {x y t j σ η D : ℝ} (hx0 : 0 < x) (hxt : x < t) (hty : t ≤ y)
    (hy1 : y ≤ 1) (hj : 0 < j) (hσ : 0 < σ) (rate : σ ≤ (2 - j) * j)
    (h1 : σ * (1 - x) ≤ j) (h2 : 2 * y * σ ≤ 3 * j) (hη0 : 0 ≤ η)
    (hη : 256 * η ≤ 1) (hD : 3 * D = 3 + 4 * η) (hc : 2 * j < σ * D) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (1 - (θ * j + (1 - θ) * σ)) * (x - η) ≤
        θ * (t - j) + (1 - θ) * ((1 - σ) * x) ∧
      (θ * j + (1 - θ) * σ) * (y - η) ≤ (1 - θ) * (σ * y) ∧
      (θ * j + (1 - θ) * σ) * D ≤ 2 * j := by
  have hσD : 3 * (σ * D) = 3 * σ + 4 * (σ * η) := by
    have e : 3 * (σ * D) = σ * (3 * D) := by linarith only
    rw [e, hD]
    linarith only
  have p1 : 0 ≤ σ * (1 - 256 * η) := mul_nonneg hσ.le (by linarith)
  have a1 : 384 * j < 193 * σ := by linarith
  have a2 : 193 * j < 2 := by
    refine not_le.mp (fun (hn' : 2 ≤ 193 * j) => ?_)
    have p2 : 0 ≤ j * (193 * j - 2) := mul_nonneg hj.le (by linarith)
    linarith
  have p3 : 0 ≤ j * j := mul_nonneg hj.le hj.le
  have a3 : 193 * σ < 4 := by linarith
  have a4 : 191 < 384 * x := by
    refine not_le.mp (fun (hn' : 384 * x ≤ 191) => ?_)
    have p4 : 0 ≤ σ * (191 - 384 * x) := mul_nonneg hσ.le (by linarith)
    linarith
  have b : 2 * η ≤ y := by linarith
  have p5 : 0 ≤ σ * (1 - y) := mul_nonneg hσ.le (by linarith)
  have p6 : 0 ≤ y - η - σ - σ * y := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = η * σ + (y - η) * j := ⟨_, rfl⟩
  have p7 : 0 ≤ η * σ := mul_nonneg hη0 hσ.le
  have p8 : 0 < (y - η) * j := mul_pos (by linarith) hj
  have hTpos : 0 < T := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, T * θ = η * σ := ⟨η * σ / T, mul_div_self' hTpos _⟩
  have hθ' : T * (1 - θ) = (y - η) * j := by linarith
  have hθ0 : 0 ≤ θ := cancel_pos hTpos (by linarith)
  have hθ1 : θ ≤ 1 := cancel_pos hTpos (by linarith)
  have b0 : σ * j ≤ T - y * j * σ := by
    have p9 : 0 ≤ j * (y - η - σ - σ * y) := mul_nonneg hj.le p6
    linarith
  have b1 : θ * j ≤ η * (1 - (θ * j + (1 - θ) * σ)) := by
    apply cancel_pos hTpos
    have e : T * (η * (1 - (θ * j + (1 - θ) * σ))) = η * (T - y * j * σ) := by
      have e1 : T * (η * (1 - (θ * j + (1 - θ) * σ))) =
          η * (T - (T * θ) * j - (T * (1 - θ)) * σ) := by linarith only
      rw [e1, hθ, hθ']
      linarith only
    have e' : T * (θ * j) = η * (σ * j) := by
      have e2 : T * (θ * j) = (T * θ) * j := by linarith only
      rw [e2, hθ]
      linarith only
    rw [e, e']
    exact mul_le_mul_of_nonneg_left b0 hη0
  refine ⟨θ, hθ0, hθ1, ?_, ?_, ?_⟩
  · have q1 : 0 ≤ θ * (t - x) := mul_nonneg hθ0 (by linarith)
    have q2 : 0 ≤ θ * j * x := mul_nonneg (mul_nonneg hθ0 hj.le) hx0.le
    linarith
  · apply cancel_pos hTpos
    have g1 : T * ((θ * j + (1 - θ) * σ) * (y - η)) =
        ((T * θ) * j + (T * (1 - θ)) * σ) * (y - η) := by linarith only
    have g2 : T * ((1 - θ) * (σ * y)) = (T * (1 - θ)) * (σ * y) := by linarith only
    rw [g1, g2, hθ, hθ']
    apply le_of_eq
    linarith only
  · have hyD : 3 * (y * σ * D) = 3 * (y * σ) + 4 * (y * σ * η) := by
      have e : 3 * (y * σ * D) = y * σ * (3 * D) := by linarith only
      rw [e, hD]
      linarith only
    have k : y * σ * D ≤ 2 * T := by
      have p10 : 0 ≤ (y - 2 * η) * (2 * j - σ) :=
        mul_nonneg (by linarith) (by linarith)
      have p11 : 0 ≤ η * (3 * j - 2 * y * σ) := mul_nonneg hη0 (by linarith)
      linarith
    apply cancel_pos hTpos
    have g3 : T * ((θ * j + (1 - θ) * σ) * D) =
        ((T * θ) * j + (T * (1 - θ)) * σ) * D := by linarith only
    rw [g3, hθ, hθ']
    have k' := mul_le_mul_of_nonneg_right k hj.le
    linarith

/-- Every instance admits an η-approximate separate design within the stated envelope. -/
theorem separate_upper {S A : Type} [Nonempty S] (M : Problem S A) {x y t j η : ℝ}
    (h : Optima M x y t j) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 256) :
    ∃ q : ℝ, q ∈ separateRates M x y t η ∧ q ≤ 2 / (1 + 4 * η / 3) * j := by
  obtain ⟨σ, hx0, hx1, hy1, hj, hj1, hσ0, hσ1, hjσ, hσ, rate, b1, b2⟩ := core M h
  obtain ⟨J, hJ, F, hF, hFx⟩ := h.free.1
  obtain ⟨K, hK, G, hG, hGy⟩ := h.paid.1
  obtain ⟨I, hI, P, hPc, hPt⟩ := h.joint.1
  have hη' : 256 * η ≤ 1 := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + 4 * η / 3 := ⟨_, rfl⟩
  have hD3 : 3 * D = 3 + 4 * η := by
    linarith only [hD]
  have hDpos : 0 < D := by linarith
  rw [← hD]
  by_cases hc : σ * D ≤ 2 * j
  · have r1 : 0 ≤ (1 - σ) * η := mul_nonneg (by linarith) hη0
    have r2 : 0 ≤ σ * η := mul_nonneg hσ0.le hη0
    have hq : σ = 0 * j + (1 - 0) * σ := by linarith only
    have hu : (1 - σ) * (x - η) ≤ 0 * (t - j) + (1 - 0) * ((1 - σ) * x) := by linarith
    have hp : σ * (y - η) ≤ (1 - 0) * (σ * y) := by linarith
    exact ⟨σ, separate_feasible M P F G hPc hPt hF hFx hG hGy hσ0.le hσ1
      (le_refl (0 : ℝ)) zero_le_one hσ hq hu hp, le_div_form hDpos hc⟩
  · have hc' : 2 * j < σ * D := not_le.mp hc
    obtain ⟨θ, hθ0, hθ1, hu, hp, hb⟩ := separate_numeric hx0 h.target_gt h.target_le hy1
      hj hσ0 rate b1 b2 hη0 hη' hD3 hc'
    exact ⟨θ * j + (1 - θ) * σ, separate_feasible M P F G hPc hPt hF hFx hG hGy hσ0.le
      hσ1 hθ0 hθ1 hσ rfl hu hp, le_div_form hDpos hb⟩

/-- If q is the minimum approximate separate purchase, q / j is at most 2 / (1 + 4η/3). -/
theorem separate_ratio {S A : Type} [Nonempty S] (M : Problem S A) {x y t j η q : ℝ}
    (h : Optima M x y t j) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 256)
    (hq : IsLeast (separateRates M x y t η) q) : q / j ≤ 2 / (1 + 4 * η / 3) := by
  obtain ⟨σ, _, _, _, hj, _⟩ := core M h
  obtain ⟨r, hr, hb⟩ := separate_upper M h hη0 hη
  exact ratio_of_bound hj (hq.2 hr) hb

/-! Approximate question commitment with unrestricted decoder refitting. -/

/-- Conditional law of the joint plan given purchase. -/
noncomputable def Policy.paidLaw {S A I : Type} [Fintype I] (P : Policy S A I)
    (h : 0 < P.cost) : Policy S A I :=
  scaledPolicy P.pw P.pw_nonneg h true P.ask P.free P.decode

theorem paidLaw_purchased {S A I : Type} [Fintype I] (P : Policy S A I) (h : 0 < P.cost)
    (E : (S → Bool) → Bool) :
    (P.paidLaw h).purchased E = P.purchased E / P.cost := by
  show ∑ i : I, (if (true && E (P.ask i)) then P.pw i / (∑ k, P.pw k) else 0) =
    (∑ i : I, (if (P.buy i && E (P.ask i)) then P.w i else 0)) / (∑ k, P.pw k)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hpw : P.pw i = if P.buy i then P.w i else 0 := rfl
  rw [hpw]
  cases P.buy i <;> cases E (P.ask i) <;> simp

theorem refit_feasible {S A I J K : Type} [Fintype S] [Fintype I] [Fintype J] [Fintype K]
    (M : Problem S A) (P : Policy S A I) (F : Policy S A J) (G : Policy S A K)
    {x y t j σ θ η q : ℝ} (hPc : P.cost = j) (hPt : ∀ s, t ≤ P.value M s)
    (hF : F.Unassisted) (hFx : ∀ s, x ≤ F.value M s)
    (hG : G.Compulsory) (hGy : ∀ s, y ≤ G.value M s)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hσ : σ * (y - x) = t - x) (hj : 0 < j) (hcap : θ * j * y ≤ η)
    (hq : q = θ * j + (1 - θ) * σ) : q ∈ refitRates M y t η := by
  rw [← hPc] at hj hcap hq
  have hc1 := P.cost_le_one
  have ha0 : 0 ≤ θ * P.cost := mul_nonneg hθ0 hj.le
  have p := mul_nonneg hθ0 (sub_nonneg.mpr hc1)
  have ha1 : θ * P.cost ≤ 1 := by linarith
  obtain ⟨m1, m2, _, _⟩ :=
    mixture_facts M P F G hPt hF hFx hG hGy hσ0 hσ1 hθ0 hθ1 hσ
  have key : ∀ E : (S → Bool) → Bool,
      (mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F)).purchased E ≤
        (mix (θ * P.cost) ha0 ha1 (P.paidLaw hj) G).purchased E := by
    intro E
    have g0 := G.purchased_nonneg E
    have k : θ * P.cost * (P.purchased E / P.cost) = θ * P.purchased E := by
      rw [mul_assoc, mul_div_self' hj]
    have m : (1 - θ) * σ ≤ 1 - θ * P.cost := by
      have r := mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hσ1)
      linarith
    have n := mul_le_mul_of_nonneg_right m g0
    have eN : (mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F)).purchased E =
        θ * P.purchased E + (1 - θ) * (σ * G.purchased E + (1 - σ) * F.purchased E) := by
      rw [purchased_mix, purchased_mix]
    have eL : (mix (θ * P.cost) ha0 ha1 (P.paidLaw hj) G).purchased E =
        θ * P.purchased E + (1 - θ * P.cost) * G.purchased E := by
      rw [purchased_mix, paidLaw_purchased, k]
    rw [eN, eL, unassisted_purchased F hF E]
    linarith
  show ∃ U : Type, ∃ hU : Fintype U, ∃ V : Type, ∃ hV : Fintype V,
    ∃ N : Policy S A U, ∃ L : Policy S A V, N.cost = q ∧ (∀ s, t ≤ N.value M s) ∧ L.Compulsory ∧
    (∀ s, y - η ≤ L.value M s) ∧
    ∀ f : S → Bool, N.purchased (fun g => decide (g = f)) ≤
      L.purchased (fun g => decide (g = f))
  refine ⟨_, _, _, _, mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F),
    mix (θ * P.cost) ha0 ha1 (P.paidLaw hj) G, m1.trans hq.symm, m2, ?_, ?_,
    fun f => key _⟩
  · show ∀ i : Sum I K, Sum.elim (P.paidLaw hj).buy G.buy i = true
    intro z
    rcases z with i | i
    · exact rfl
    · exact hG i
  · intro s
    rw [value_mix]
    have c0 := mul_nonneg ha0 ((P.paidLaw hj).value_nonneg M s)
    have c1 := mul_le_mul_of_nonneg_left (hGy s) (sub_nonneg.mpr ha1)
    linarith

/-- The numerical choice θ = min(1, η/(j y)). The number e is a square root of η. -/
theorem refit_numeric {y j σ η e : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (hj : 0 < j)
    (hj1 : j ≤ 1) (rate : σ ≤ (2 - j) * j) (hη0 : 0 ≤ η) (hroot : e * e = η) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * j * y ≤ η ∧
      θ * j + (1 - θ) * σ ≤ (2 - 2 * e + η) * j := by
  by_cases hc : j * y ≤ η
  · refine ⟨1, zero_le_one, le_refl _, by linarith, ?_⟩
    have p := mul_nonneg hj.le (mul_self_nonneg (e - 1))
    have hr : j * η = j * (e * e) := by rw [hroot]
    linarith
  · have hc' : η < j * y := not_le.mp hc
    have hW : 0 < j * y := mul_pos hj hy0
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (j * y) * θ = η := ⟨η / (j * y), mul_div_self' hW _⟩
    have hθ0 : 0 ≤ θ := cancel_pos hW (by linarith)
    have hθ1 : θ ≤ 1 := cancel_pos hW (by linarith)
    have p1 : 0 ≤ (j * θ) * (1 - y) :=
      mul_nonneg (mul_nonneg hj.le hθ0) (sub_nonneg.mpr hy1)
    have a : 0 ≤ j * θ - η := by linarith
    have p2 : 0 ≤ (1 - j) * (j * θ - η) := mul_nonneg (sub_nonneg.mpr hj1) a
    have p3 : 0 ≤ (j - e) * (j - e) := mul_self_nonneg (j - e)
    have p4 := mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr hθ1)
    exact ⟨θ, hθ0, hθ1, by linarith, by linarith⟩

/-- Slack η ≥ j y already recovers the exact joint purchase rate. -/
theorem refit_exact {S A : Type} [Fintype S] [Nonempty S] (M : Problem S A)
    {x y t j η : ℝ} (h : Optima M x y t j) (hη : j * y ≤ η) :
    j ∈ refitRates M y t η := by
  obtain ⟨σ, hx0, hx1, hy1, hj, hj1, hσ0, hσ1, hjσ, hσ, rate, b1, b2⟩ := core M h
  obtain ⟨J, hJ, F, hF, hFx⟩ := h.free.1
  obtain ⟨K, hK, G, hG, hGy⟩ := h.paid.1
  obtain ⟨I, hI, P, hPc, hPt⟩ := h.joint.1
  have hcap : 1 * j * y ≤ η := by linarith
  have hq : j = 1 * j + (1 - 1) * σ := by linarith only
  exact refit_feasible M P F G hPc hPt hF hFx hG hGy hσ0.le hσ1 zero_le_one
    (le_refl (1 : ℝ)) hσ hj hcap hq

/-- For every nonnegative η with square root e, refitted commitment needs at most
    (2 - 2e + η) times the joint purchase rate. -/
theorem refit_upper {S A : Type} [Fintype S] [Nonempty S] (M : Problem S A)
    {x y t j η e : ℝ} (h : Optima M x y t j) (hη0 : 0 ≤ η) (_he : 0 ≤ e)
    (hroot : e * e = η) :
    ∃ q : ℝ, q ∈ refitRates M y t η ∧ q ≤ (2 - 2 * e + η) * j := by
  obtain ⟨σ, hx0, hx1, hy1, hj, hj1, hσ0, hσ1, hjσ, hσ, rate, b1, b2⟩ := core M h
  obtain ⟨J, hJ, F, hF, hFx⟩ := h.free.1
  obtain ⟨K, hK, G, hG, hGy⟩ := h.paid.1
  obtain ⟨I, hI, P, hPc, hPt⟩ := h.joint.1
  have hy0 : 0 < y := by
    have r1 := h.target_gt
    have r2 := h.target_le
    linarith
  obtain ⟨θ, hθ0, hθ1, hcap, hb⟩ := refit_numeric hy0 hy1 hj hj1 rate hη0 hroot
  exact ⟨θ * j + (1 - θ) * σ, refit_feasible M P F G hPc hPt hF hFx hG hGy hσ0.le hσ1
    hθ0 hθ1 hσ hj hcap rfl, hb⟩

/-- If q is the minimum refitted purchase, q / j is at most 2 - 2√η + η. -/
theorem refit_ratio {S A : Type} [Fintype S] [Nonempty S] (M : Problem S A)
    {x y t j η e q : ℝ} (h : Optima M x y t j) (hη0 : 0 ≤ η) (he : 0 ≤ e)
    (hroot : e * e = η) (hq : IsLeast (refitRates M y t η) q) :
    q / j ≤ 2 - 2 * e + η := by
  obtain ⟨σ, _, _, _, hj, _⟩ := core M h
  obtain ⟨r, hr, hb⟩ := refit_upper M h hη0 he hroot
  exact ratio_of_bound hj (hq.2 hr) hb

/-! Finite averages, used for the least favorable groups of states. -/

noncomputable def mean {U : Type} [Fintype U] (φ : U → ℝ) : ℝ :=
  (∑ u, φ u) / (Fintype.card U : ℝ)

theorem card_real_pos (U : Type) [Fintype U] [Nonempty U] : 0 < (Fintype.card U : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem mean_mono {U : Type} [Fintype U] [Nonempty U] {φ ψ : U → ℝ}
    (h : ∀ u, φ u ≤ ψ u) : mean φ ≤ mean ψ :=
  div_mono_pos (card_real_pos U) (Finset.sum_le_sum (fun u _ => h u))

theorem mean_const {U : Type} [Fintype U] [Nonempty U] (c : ℝ) :
    mean (fun _ : U => c) = c := by
  show (∑ _u : U, c) / (Fintype.card U : ℝ) = c
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  exact mul_div_self' (card_real_pos U) c

theorem mean_floor {U : Type} [Fintype U] [Nonempty U] {φ : U → ℝ} {c : ℝ}
    (h : ∀ u, c ≤ φ u) : c ≤ mean φ :=
  (mean_const (U := U) c).symm.le.trans (mean_mono h)

theorem mean_ceil {U : Type} [Fintype U] [Nonempty U] {φ : U → ℝ} {c : ℝ}
    (h : ∀ u, φ u ≤ c) : mean φ ≤ c :=
  (mean_mono h).trans (mean_const (U := U) c).le

theorem mean_add {U : Type} [Fintype U] (φ ψ : U → ℝ) :
    mean (fun u => φ u + ψ u) = mean φ + mean ψ := by
  show (∑ u, (φ u + ψ u)) / (Fintype.card U : ℝ) =
    (∑ u, φ u) / (Fintype.card U : ℝ) + (∑ u, ψ u) / (Fintype.card U : ℝ)
  rw [Finset.sum_add_distrib, add_div]

theorem mean_sum {U I : Type} [Fintype U] [Fintype I] (w : I → ℝ) (φ : I → U → ℝ) :
    mean (fun u => ∑ i, w i * φ i u) = ∑ i, w i * mean (φ i) := by
  show (∑ u, ∑ i, w i * φ i u) / (Fintype.card U : ℝ) =
    ∑ i, w i * ((∑ u, φ i u) / (Fintype.card U : ℝ))
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_sum, mul_div_assoc]

theorem mean_one_sub {U : Type} [Fintype U] [Nonempty U] (φ : U → ℝ) :
    mean (fun u => 1 - φ u) = 1 - mean φ := by
  have a : mean (fun u => (1 - φ u) + φ u) = mean (fun u => 1 - φ u) + mean φ :=
    mean_add (fun u => 1 - φ u) φ
  have b : (fun u => (1 - φ u) + φ u) = (fun _ : U => (1 : ℝ)) :=
    funext (fun u => sub_add_cancel 1 (φ u))
  rw [b, mean_const] at a
  linarith

theorem mean_prod {U V : Type} [Fintype U] [Fintype V] (φ : U → ℝ) (ψ : V → ℝ) :
    mean (fun p : U × V => φ p.1 * ψ p.2) = mean φ * mean ψ := by
  have e : ∑ p : U × V, φ p.1 * ψ p.2 = (∑ u, φ u) * (∑ v, ψ v) := by
    rw [Finset.sum_mul_sum]
    exact Fintype.sum_prod_type _
  show (∑ p : U × V, φ p.1 * ψ p.2) / (Fintype.card (U × V) : ℝ) =
    (∑ u, φ u) / (Fintype.card U : ℝ) * ((∑ v, ψ v) / (Fintype.card V : ℝ))
  rw [e, Fintype.card_prod, Nat.cast_mul, mul_div_mul_comm]

theorem mean_fst {U V : Type} [Fintype U] [Fintype V] [Nonempty V] (φ : U → ℝ) :
    mean (fun p : U × V => φ p.1) = mean φ := by
  have h : mean (fun p : U × V => φ p.1 * 1) = mean φ * mean (fun _ : V => (1 : ℝ)) :=
    mean_prod φ (fun _ : V => (1 : ℝ))
  rw [mean_const, mul_one] at h
  have e : (fun p : U × V => φ p.1 * 1) = (fun p : U × V => φ p.1) :=
    funext (fun p => mul_one (φ p.1))
  rw [e] at h
  exact h

theorem mean_snd {U V : Type} [Fintype U] [Fintype V] [Nonempty U] (ψ : V → ℝ) :
    mean (fun p : U × V => ψ p.2) = mean ψ := by
  have h : mean (fun p : U × V => 1 * ψ p.2) = mean (fun _ : U => (1 : ℝ)) * mean ψ :=
    mean_prod (fun _ : U => (1 : ℝ)) ψ
  rw [mean_const, one_mul] at h
  have e : (fun p : U × V => 1 * ψ p.2) = (fun p : U × V => ψ p.2) :=
    funext (fun p => one_mul (ψ p.2))
  rw [e] at h
  exact h

/-- Success of a pair of independent actions. -/
theorem uni_indep {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (φ : U → ℝ) (ψ : V → ℝ) :
    mean (fun p : U × V => 1 - (1 - φ p.1) * (1 - ψ p.2)) =
      1 - (1 - mean (fun p : U × V => φ p.1)) * (1 - mean (fun p : U × V => ψ p.2)) := by
  have a : mean (fun p : U × V => 1 - (1 - φ p.1) * (1 - ψ p.2)) =
      1 - mean (fun p : U × V => (1 - φ p.1) * (1 - ψ p.2)) :=
    mean_one_sub (fun p : U × V => (1 - φ p.1) * (1 - ψ p.2))
  have b : mean (fun p : U × V => (1 - φ p.1) * (1 - ψ p.2)) =
      mean (fun u => 1 - φ u) * mean (fun v => 1 - ψ v) :=
    mean_prod (fun u => 1 - φ u) (fun v => 1 - ψ v)
  rw [a, b, mean_one_sub φ, mean_one_sub ψ, mean_fst φ, mean_snd ψ]

theorem mean_two {R : Type} [Fintype R] (φ : Bool × R → ℝ) :
    mean φ = (mean (fun r => φ (true, r)) + mean (fun r => φ (false, r))) / 2 := by
  have e : ∑ p : Bool × R, φ p = ∑ r, φ (true, r) + ∑ r, φ (false, r) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have c : (Fintype.card (Bool × R) : ℝ) = (Fintype.card R : ℝ) * 2 := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_comm _ _
  show (∑ p : Bool × R, φ p) / (Fintype.card (Bool × R) : ℝ) =
    ((∑ r, φ (true, r)) / (Fintype.card R : ℝ) +
      (∑ r, φ (false, r)) / (Fintype.card R : ℝ)) / 2
  rw [e, c, ← add_div, div_div]

/-- Average success over a group of states of question f followed by decoder d. -/
noncomputable def avgHit {S A U : Type} [Fintype U] (M : Problem S A) (g : U → S)
    (f : S → Bool) (d : Bool → A) : ℝ :=
  mean (fun u => M.hit (g u) (d (f (g u))))

theorem avgHit_le_one {S A U : Type} [Fintype U] [Nonempty U] (M : Problem S A) (g : U → S)
    (f : S → Bool) (d : Bool → A) : avgHit M g f d ≤ 1 :=
  mean_ceil (fun u => hit_le_one M (g u) (d (f (g u))))

theorem avg_paid {S A I U : Type} [Fintype I] [Fintype U] [Nonempty U] (M : Problem S A)
    (P : Policy S A I) (g : U → S) {c : ℝ} (h : ∀ s, c ≤ P.paid M s) :
    c ≤ ∑ i, P.pw i * avgHit M g (P.ask i) (P.decode i) := by
  have e : mean (fun u => P.paid M (g u)) =
      ∑ i, P.pw i * avgHit M g (P.ask i) (P.decode i) :=
    mean_sum P.pw (fun i u => M.hit (g u) (P.decode i (P.ask i (g u))))
  have a : c ≤ mean (fun u => P.paid M (g u)) := mean_floor (fun u => h (g u))
  exact a.trans e.le

theorem avg_split {S A I U : Type} [Fintype I] [Fintype U] [Nonempty U] (M : Problem S A)
    (P : Policy S A I) (g : U → S) {t x : ℝ}
    (hfree : ∀ c, mean (fun u => M.hit (g u) c) ≤ x) (h : ∀ s, t ≤ P.value M s) :
    t ≤ (1 - P.cost) * x + ∑ i, P.pw i * avgHit M g (P.ask i) (P.decode i) := by
  have e1 : mean (fun u => P.unpaid M (g u)) =
      ∑ i, P.fw i * mean (fun u => M.hit (g u) (P.free i)) :=
    mean_sum P.fw (fun i u => M.hit (g u) (P.free i))
  have e2 : mean (fun u => P.paid M (g u)) =
      ∑ i, P.pw i * avgHit M g (P.ask i) (P.decode i) :=
    mean_sum P.pw (fun i u => M.hit (g u) (P.decode i (P.ask i (g u))))
  have e3 : mean (fun u => P.unpaid M (g u) + P.paid M (g u)) =
      mean (fun u => P.unpaid M (g u)) + mean (fun u => P.paid M (g u)) :=
    mean_add (fun u => P.unpaid M (g u)) (fun u => P.paid M (g u))
  have e4 : t ≤ mean (fun u => P.unpaid M (g u) + P.paid M (g u)) :=
    mean_floor (fun u => (h (g u)).trans (P.value_split M (g u)).le)
  have e5 : ∑ i, P.fw i * mean (fun u => M.hit (g u) (P.free i)) ≤ ∑ i, P.fw i * x :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hfree (P.free i)) (P.fw_nonneg i))
  rw [← Finset.sum_mul, P.sum_fw] at e5
  linarith

/-! Accounting for refitted decoders, question by question. -/

theorem regroup {S A I : Type} [Fintype S] [DecidableEq S] [Fintype I] (P : Policy S A I)
    (e : (S → Bool) → ℝ) :
    ∑ i, P.pw i * e (P.ask i) =
      ∑ f : S → Bool, P.purchased (fun g => decide (g = f)) * e f := by
  have h1 : ∀ f : S → Bool, P.purchased (fun g => decide (g = f)) * e f =
      ∑ i, (if P.ask i = f then P.pw i * e f else 0) := by
    intro f
    show (∑ i, (if (P.buy i && decide (P.ask i = f)) then P.w i else 0)) * e f =
      ∑ i, (if P.ask i = f then P.pw i * e f else 0)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hpw : P.pw i = if P.buy i then P.w i else 0 := rfl
    rw [hpw]
    by_cases hf : P.ask i = f
    · cases hb : P.buy i <;> simp [hf]
    · cases hb : P.buy i <;> simp [hf]
  rw [Finset.sum_congr rfl (fun f _ => h1 f), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  symm
  rw [Finset.sum_eq_single (P.ask i)]
  · exact if_pos rfl
  · intro f _ hf
    exact if_neg (Ne.symm hf)
  · intro hn
    exact absurd (Finset.mem_univ _) hn

theorem regroup_le {S A I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (N : Policy S A I) (L : Policy S A J)
    (hcap : ∀ f : S → Bool, N.purchased (fun g => decide (g = f)) ≤
      L.purchased (fun g => decide (g = f)))
    (e : (S → Bool) → ℝ) (he : ∀ f, 0 ≤ e f) :
    ∑ i, N.pw i * e (N.ask i) ≤ ∑ i, L.pw i * e (L.ask i) := by
  have key : ∀ _hS : DecidableEq S,
      ∑ i, N.pw i * e (N.ask i) ≤ ∑ i, L.pw i * e (L.ask i) := by
    intro hS
    rw [regroup N e, regroup L e]
    exact Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_right (hcap f) (he f))
  exact key (Classical.decEq S)

/-- Refitting gains at most the excess e(f) on question f, and that excess is paid for by
    the compulsory deficits of the committed lottery. -/
theorem refit_account {S A U V : Type} [Fintype S] [Fintype U] [Nonempty U] [Fintype V]
    [Nonempty V] (M : Problem S A) (a : U → S) (b : V → S) {z x t η q lam mu gam : ℝ}
    (e : (S → Bool) → ℝ) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam)
    (hfree : ∀ c, mean (fun v => M.hit (b v) c) ≤ x) (he : ∀ f, 0 ≤ e f)
    (heu : ∀ f d, avgHit M b f d ≤ z + e f)
    (hdec : ∀ f d, gam * e f ≤ lam * (z - avgHit M a f d) + mu * (z - avgHit M b f d))
    (hq : q ∈ refitRates M z t η) :
    gam * t ≤ gam * ((1 - q) * x + q * z) + (lam + mu) * η := by
  obtain ⟨I, hI, J, hJ, N, L, hNq, hNt, hLc, hLy, hcap⟩ := hq
  have n1 := avg_split M N b hfree hNt
  rw [hNq] at n1
  have n3 : ∑ i, N.pw i * avgHit M b (N.ask i) (N.decode i) ≤
      ∑ i, (N.pw i * z + N.pw i * e (N.ask i)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have r := mul_le_mul_of_nonneg_left (heu (N.ask i) (N.decode i)) (N.pw_nonneg i)
    linarith
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, N.sum_pw, hNq] at n3
  have n5 := regroup_le N L hcap e he
  have hL : ∀ s, z - η ≤ L.paid M s :=
    fun s => (hLy s).trans (compulsory_paid M L hLc s).symm.le
  have l1 := avg_paid M L a hL
  have l2 := avg_paid M L b hL
  have hc : ∑ i, L.pw i = 1 := (L.sum_pw).trans (compulsory_cost L hLc)
  have l3 : ∑ i, gam * (L.pw i * e (L.ask i)) ≤
      ∑ i, ((lam + mu) * z * L.pw i -
        lam * (L.pw i * avgHit M a (L.ask i) (L.decode i)) -
        mu * (L.pw i * avgHit M b (L.ask i) (L.decode i))) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have r := mul_le_mul_of_nonneg_left (hdec (L.ask i) (L.decode i)) (L.pw_nonneg i)
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hc] at l3
  have p1 := mul_le_mul_of_nonneg_left l1 hlam
  have p2 := mul_le_mul_of_nonneg_left l2 hmu
  have n6 : t ≤ (1 - q) * x + (q * z + ∑ i, L.pw i * e (L.ask i)) := by linarith
  have p3 := mul_le_mul_of_nonneg_left n6 hgam
  linarith

/-- Accounting for separate optimization. The two group averages of every paid plan
    trade off, and the compulsory floor limits how far the first group is sacrificed. -/
theorem separate_account {S A U V : Type} [Fintype U] [Nonempty U] [Fintype V]
    [Nonempty V] (M : Problem S A) (a : U → S) (b : V → S) {z x x' t η q : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hfree : ∀ c, mean (fun v => M.hit (b v) c) ≤ x)
    (hsep : ∀ f d, (1 - z) * avgHit M a f d + z * avgHit M b f d ≤ z)
    (hq : q ∈ separateRates M x' z t η) :
    z * t ≤ z * ((1 - q) * x) + q * (z * z + (1 - z) * η) := by
  obtain ⟨I, hI, N, hNq, hNt, _, hNp⟩ := hq
  have n1 := avg_split M N b hfree hNt
  rw [hNq] at n1
  have n2 := avg_paid M N a hNp
  have n3 : ∑ i, ((1 - z) * (N.pw i * avgHit M a (N.ask i) (N.decode i)) +
      z * (N.pw i * avgHit M b (N.ask i) (N.decode i))) ≤ ∑ i, N.pw i * z := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have r := mul_le_mul_of_nonneg_left (hsep (N.ask i) (N.decode i)) (N.pw_nonneg i)
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    N.sum_pw, hNq] at n3
  have p1 := mul_le_mul_of_nonneg_left n1 hz0
  have p2 := mul_le_mul_of_nonneg_left n2 (sub_nonneg.mpr hz1)
  linarith

/-! Exact statistics of a uniform permutation. -/

theorem perm_single {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    (n : ℝ) * ∑ π : Equiv.Perm (Fin n), g (π i) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ j, g j := by
  have sym : ∀ k : Fin n, ∑ π : Equiv.Perm (Fin n), g (π k) =
      ∑ π : Equiv.Perm (Fin n), g (π i) := by
    intro k
    have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i k))
      (fun π : Equiv.Perm (Fin n) => g (π i))
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl (fun π _ => ?_)
    show g (π k) = g (π (Equiv.swap i k i))
    rw [Equiv.swap_apply_left]
  have tot : ∑ k : Fin n, ∑ π : Equiv.Perm (Fin n), g (π k) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ j, g j := by
    rw [Finset.sum_comm]
    have e : ∀ π : Equiv.Perm (Fin n), ∑ k, g (π k) = ∑ j, g j :=
      fun π => Equiv.sum_comp π g
    rw [Finset.sum_congr rfl (fun π _ => e π), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun k _ => sym k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at tot
  exact tot

theorem mean_perm {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    (n : ℝ) * mean (fun π : Equiv.Perm (Fin n) => g (π i)) = ∑ j, g j := by
  show (n : ℝ) * ((∑ π : Equiv.Perm (Fin n), g (π i)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) = ∑ j, g j
  rw [← mul_div_assoc, perm_single g i, mul_div_assoc]
  exact mul_div_self' (card_real_pos (Equiv.Perm (Fin n))) _

theorem sum_one_special {n : ℕ} (F : Fin n → ℝ) (i : Fin n) {E P : ℝ} (h1 : F i = E)
    (h2 : ∀ k, k ≠ i → F k = P) : ∑ k, F k = (n : ℝ) * P + (E - P) := by
  have all : ∀ k, F k = P + (if k = i then E - P else 0) := by
    intro k
    by_cases hk : k = i
    · rw [if_pos hk, hk, h1]
      linarith only
    · rw [if_neg hk, h2 k hk, add_zero]
  have one : ∑ k : Fin n, (if k = i then E - P else 0) = E - P := by
    rw [Finset.sum_eq_single i]
    · exact if_pos rfl
    · intro k _ hk
      exact if_neg hk
    · intro hn
      exact absurd (Finset.mem_univ i) hn
  rw [Finset.sum_congr rfl (fun k _ => all k), Finset.sum_add_distrib, one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem perm_pair {n : ℕ} (r : Fin n → ℝ) (hr : ∀ j, r j * r j = r j) (i k : Fin n)
    (hk : k ≠ i) :
    ((n : ℝ) - 1) * ∑ π : Equiv.Perm (Fin n), r (π i) * r (π k) =
      ((∑ j, r j) - 1) * ∑ π : Equiv.Perm (Fin n), r (π i) := by
  have sym : ∀ l : Fin n, l ≠ i → ∑ π : Equiv.Perm (Fin n), r (π i) * r (π l) =
      ∑ π : Equiv.Perm (Fin n), r (π i) * r (π k) := by
    intro l hl
    have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap k l))
      (fun π : Equiv.Perm (Fin n) => r (π i) * r (π k))
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl (fun π _ => ?_)
    show r (π i) * r (π l) = r (π (Equiv.swap k l i)) * r (π (Equiv.swap k l k))
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hk) (Ne.symm hl)]
  have dia : ∑ π : Equiv.Perm (Fin n), r (π i) * r (π i) =
      ∑ π : Equiv.Perm (Fin n), r (π i) :=
    Finset.sum_congr rfl (fun π _ => hr (π i))
  have s1 := sum_one_special
    (fun l : Fin n => ∑ π : Equiv.Perm (Fin n), r (π i) * r (π l)) i dia sym
  have s2 : ∑ l : Fin n, ∑ π : Equiv.Perm (Fin n), r (π i) * r (π l) =
      (∑ π : Equiv.Perm (Fin n), r (π i)) * ∑ j, r j := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [← Finset.mul_sum]
    have e : ∑ l, r (π l) = ∑ j, r j := Equiv.sum_comp π r
    rw [e]
  have s3 := s1.symm.trans s2
  linarith

/-- Indicator of the first k positions. -/
noncomputable def gx {n : ℕ} (k : ℕ) (j : Fin n) : ℝ := if j.val < k then 1 else 0

theorem gx_reject {n : ℕ} (k : ℕ) (j : Fin n) :
    (1 - gx k j) * (1 - gx k j) = 1 - gx k j := by
  unfold gx
  by_cases h : j.val < k
  · rw [if_pos h]
    norm_num
  · rw [if_neg h]
    norm_num

theorem count_lt (k : ℕ) : ∀ n : ℕ, ∑ j ∈ Finset.range n, (if j < k then (1 : ℝ) else 0) =
    (if n ≤ k then (n : ℝ) else (k : ℝ)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_trichotomy n k with h | h | h
    · have a1 : n ≤ k := h.le
      have a2 : n + 1 ≤ k := h
      rw [if_pos a1, if_pos h, if_pos a2]
      exact (Nat.cast_succ n).symm
    · have a1 : n ≤ k := h.le
      have a2 : ¬ n < k := by omega
      have a3 : ¬ n + 1 ≤ k := by omega
      rw [if_pos a1, if_neg a2, if_neg a3, add_zero, h]
    · have a1 : ¬ n ≤ k := by omega
      have a2 : ¬ n < k := by omega
      have a3 : ¬ n + 1 ≤ k := by omega
      rw [if_neg a1, if_neg a2, if_neg a3, add_zero]

theorem sum_gx {n k : ℕ} (hk : k ≤ n) : ∑ j : Fin n, gx k j = (k : ℝ) := by
  have h1 : ∑ j : Fin n, gx k j =
      ∑ j ∈ Finset.range n, (if j < k then (1 : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < k then (1 : ℝ) else 0) n
  rw [h1, count_lt k n]
  by_cases h : n ≤ k
  · have e : n = k := le_antisymm h hk
    rw [if_pos h, e]
  · exact if_neg h

/-- Two distinct positions are both rejected with the hypergeometric probability. -/
theorem pair_reject {n k : ℕ} (hk : k ≤ n) (i l : Fin n) (hl : l ≠ i) :
    (n : ℝ) * ((n : ℝ) - 1) *
        mean (fun π : Equiv.Perm (Fin n) => (1 - gx k (π i)) * (1 - gx k (π l))) =
      ((n : ℝ) - k) * ((n : ℝ) - k - 1) := by
  have hR : ∑ j : Fin n, (1 - gx k j) = (n : ℝ) - k := by
    rw [Finset.sum_sub_distrib, sum_gx hk, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1 : ((n : ℝ) - 1) * ∑ π : Equiv.Perm (Fin n), (1 - gx k (π i)) * (1 - gx k (π l)) =
      ((∑ j : Fin n, (1 - gx k j)) - 1) * ∑ π : Equiv.Perm (Fin n), (1 - gx k (π i)) :=
    perm_pair (fun j : Fin n => 1 - gx k j) (fun j => gx_reject k j) i l hl
  have h2 : (n : ℝ) * ∑ π : Equiv.Perm (Fin n), (1 - gx k (π i)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ j : Fin n, (1 - gx k j) :=
    perm_single (fun j : Fin n => 1 - gx k j) i
  rw [hR] at h1 h2
  have h3 : (n : ℝ) * ((n : ℝ) - 1) *
      ∑ π : Equiv.Perm (Fin n), (1 - gx k (π i)) * (1 - gx k (π l)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (((n : ℝ) - k) * ((n : ℝ) - k - 1)) := by
    rw [mul_assoc, h1, mul_left_comm, h2]
    linarith only
  show (n : ℝ) * ((n : ℝ) - 1) *
    ((∑ π : Equiv.Perm (Fin n), (1 - gx k (π i)) * (1 - gx k (π l))) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) = _
  rw [← mul_div_assoc, h3, mul_div_assoc]
  exact mul_div_self' (card_real_pos (Equiv.Perm (Fin n))) _

theorem mean_X {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (n : ℝ) * mean (fun r : Equiv.Perm (Fin n) × (Equiv.Perm (Fin n) × Bool) =>
      gx k (r.1 i)) = k := by
  have h1 : mean (fun r : Equiv.Perm (Fin n) × (Equiv.Perm (Fin n) × Bool) =>
      gx k (r.1 i)) = mean (fun π : Equiv.Perm (Fin n) => gx k (π i)) :=
    mean_fst (fun π : Equiv.Perm (Fin n) => gx k (π i))
  rw [h1, mean_perm (gx k) i, sum_gx hk]

theorem mean_ite (b : Bool) : mean (fun w : Bool => if w = b then (1 : ℝ) else 0) = 1 / 2 := by
  show (∑ w : Bool, (if w = b then (1 : ℝ) else 0)) / (Fintype.card Bool : ℝ) = 1 / 2
  rw [Fintype.sum_bool, Fintype.card_bool]
  cases b <;> norm_num

theorem mean_Z {n k : ℕ} (hk : k ≤ n) (i : Fin n) (b : Bool) :
    (n : ℝ) * mean (fun r : Equiv.Perm (Fin n) × (Equiv.Perm (Fin n) × Bool) =>
      gx k (r.2.1 i) * (if r.2.2 = b then (1 : ℝ) else 0)) = k * (1 / 2) := by
  have h1 : mean (fun r : Equiv.Perm (Fin n) × (Equiv.Perm (Fin n) × Bool) =>
      gx k (r.2.1 i) * (if r.2.2 = b then (1 : ℝ) else 0)) =
      mean (fun q : Equiv.Perm (Fin n) × Bool =>
        gx k (q.1 i) * (if q.2 = b then (1 : ℝ) else 0)) :=
    mean_snd (fun q : Equiv.Perm (Fin n) × Bool =>
      gx k (q.1 i) * (if q.2 = b then (1 : ℝ) else 0))
  have h2 : mean (fun q : Equiv.Perm (Fin n) × Bool =>
      gx k (q.1 i) * (if q.2 = b then (1 : ℝ) else 0)) =
      mean (fun π : Equiv.Perm (Fin n) => gx k (π i)) *
        mean (fun w : Bool => if w = b then (1 : ℝ) else 0) :=
    mean_prod (fun π : Equiv.Perm (Fin n) => gx k (π i))
      (fun w : Bool => if w = b then (1 : ℝ) else 0)
  rw [h1, h2, mean_ite b, ← mul_assoc, mean_perm (gx k) i, sum_gx hk]

/-! The explicit instance. There are 4m actions X, two actions Y and 4m matched pairs Z.
    A state is (G, (π, (ρ, ζ))). The group G is none for A states and some y for B states.
    Exactly 2m+1 actions X are accepted on A and 2m on B, chosen by the permutation π.
    Action Y b is accepted exactly on some b. Exactly 3m+2 pairs Z are active, chosen by ρ,
    and the accepted endpoint of every active pair is ζ. -/

def famK (m : ℕ) : Option Bool → ℕ
  | none => 2 * m + 1
  | some _ => 2 * m

theorem famK_pos (m : ℕ) (h0 : 0 < m) (G : Option Bool) : 0 < famK m G := by
  cases G with
  | none =>
    show 0 < 2 * m + 1
    omega
  | some y =>
    show 0 < 2 * m
    omega

theorem famK_le (m : ℕ) (G : Option Bool) : famK m G ≤ 2 * m + 1 := by
  cases G with
  | none => exact le_refl _
  | some y =>
    show 2 * m ≤ 2 * m + 1
    omega

theorem famK_real_le (m : ℕ) (G : Option Bool) : (famK m G : ℝ) ≤ 2 * (m : ℝ) + 1 := by
  have h : ((famK m G : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (famK_le m G)
  have e : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by norm_num
  rw [e] at h
  exact h

theorem famK_real_ge (m : ℕ) (G : Option Bool) : 2 * (m : ℝ) ≤ (famK m G : ℝ) := by
  have h0 : 2 * m ≤ famK m G := by
    cases G with
    | none =>
      show 2 * m ≤ 2 * m + 1
      omega
    | some y => exact le_refl _
  have h : ((2 * m : ℕ) : ℝ) ≤ ((famK m G : ℕ) : ℝ) := Nat.cast_le.mpr h0
  have e : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by norm_num
  rw [e] at h
  exact h

theorem famK_some (m : ℕ) (y : Bool) : (famK m (some y) : ℝ) = 2 * (m : ℝ) := by
  show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ)
  norm_num

theorem famK_none (m : ℕ) : (famK m none : ℝ) = 2 * (m : ℝ) + 1 := by
  show ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1
  norm_num

def famAcc (m : ℕ)
    (s : Option Bool × (Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool))) :
    Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool)) → Bool
  | Sum.inl i => decide ((s.2.1 i).val < famK m s.1)
  | Sum.inr (Sum.inl b) => decide (s.1 = some b)
  | Sum.inr (Sum.inr p) =>
      decide ((s.2.2.1 p.1).val < 3 * m + 2) && decide (s.2.2.2 = p.2)

theorem famAcc_nonempty (m : ℕ) (h0 : 0 < m)
    (s : Option Bool × (Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool))) :
    ∃ a, famAcc m s a = true := by
  have hn : 0 < 4 * m := by omega
  refine ⟨Sum.inl (s.2.1.symm ⟨0, hn⟩), ?_⟩
  show decide ((s.2.1 (s.2.1.symm ⟨0, hn⟩)).val < famK m s.1) = true
  rw [Equiv.apply_symm_apply]
  exact decide_eq_true (famK_pos m h0 s.1)

def fam (m : ℕ) (h0 : 0 < m) :
    Problem (Option Bool × (Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool)))
      (Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) :=
  Problem.mk (famAcc m) (famAcc_nonempty m h0)

theorem ite_dec (P : Prop) [Decidable P] :
    (if decide P = true then (1 : ℝ) else 0) = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

theorem ite_and_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if (decide P && decide Q) = true then (1 : ℝ) else 0) =
      (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]

theorem fam_hit_X (m : ℕ) (h0 : 0 < m) (G : Option Bool)
    (r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool)) (i : Fin (4 * m)) :
    (fam m h0).hit (G, r) (Sum.inl i) = gx (famK m G) (r.1 i) :=
  ite_dec ((r.1 i).val < famK m G)

theorem fam_hit_Y (m : ℕ) (h0 : 0 < m) (G : Option Bool)
    (r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool)) (b : Bool) :
    (fam m h0).hit (G, r) (Sum.inr (Sum.inl b)) = if G = some b then (1 : ℝ) else 0 :=
  ite_dec (G = some b)

theorem fam_hit_Z (m : ℕ) (h0 : 0 < m) (G : Option Bool)
    (r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool))
    (p : Fin (4 * m) × Bool) :
    (fam m h0).hit (G, r) (Sum.inr (Sum.inr p)) =
      gx (3 * m + 2) (r.2.1 p.1) * (if r.2.2 = p.2 then (1 : ℝ) else 0) :=
  ite_and_mul ((r.2.1 p.1).val < 3 * m + 2) (r.2.2 = p.2)

/-- The small parameter 1/(4m). The compulsory optimum is 3/4 + 2 dl. -/
noncomputable def dl (m : ℕ) : ℝ := 1 / (4 * (m : ℝ))

theorem four_pos_real {m : ℕ} (h0 : 0 < m) : 0 < 4 * (m : ℝ) := by
  have h : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr h0
  linarith

theorem dl_eq {m : ℕ} (h0 : 0 < m) : 4 * (m : ℝ) * dl m = 1 :=
  mul_div_self' (four_pos_real h0) 1

theorem dl_nonneg {m : ℕ} (h0 : 0 < m) : 0 ≤ dl m := by
  apply cancel_pos (four_pos_real h0)
  rw [dl_eq h0]
  linarith

theorem two_le_real {m : ℕ} (hm : 2 ≤ m) : (2 : ℝ) ≤ (m : ℝ) := by
  have h : ((2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  rw [Nat.cast_ofNat] at h
  exact h

theorem dl_le {m : ℕ} (h0 : 0 < m) (hm : 2 ≤ m) : dl m ≤ 1 / 8 := by
  apply cancel_pos (four_pos_real h0)
  rw [dl_eq h0]
  have h := two_le_real hm
  linarith

theorem cast_four (m : ℕ) : ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by
  norm_num

noncomputable def cell (m : ℕ) (h0 : 0 < m) (G : Option Bool)
    (c : Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) : ℝ :=
  mean (fun r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool) =>
    (fam m h0).hit (G, r) c)

noncomputable def cell2 (m : ℕ) (h0 : 0 < m) (G : Option Bool)
    (c c' : Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) : ℝ :=
  mean (fun r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool) =>
    1 - (1 - (fam m h0).hit (G, r) c) * (1 - (fam m h0).hit (G, r) c'))

def isY {n : ℕ} : Sum (Fin n) (Sum Bool (Fin n × Bool)) → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr _) => false

theorem cell_X (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (G : Option Bool) (i : Fin (4 * m)) :
    4 * (m : ℝ) * cell m h0 G (Sum.inl i) = (famK m G : ℝ) := by
  have hk : famK m G ≤ 4 * m := by
    have h := famK_le m G
    omega
  have h := mean_X hk i
  rw [cast_four] at h
  unfold cell
  simp only [fam_hit_X]
  exact h

theorem cell_Y (m : ℕ) (h0 : 0 < m) (G : Option Bool) (b : Bool) :
    cell m h0 G (Sum.inr (Sum.inl b)) = if G = some b then (1 : ℝ) else 0 := by
  unfold cell
  simp only [fam_hit_Y]
  exact mean_const _

theorem cell_Z_le (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (G : Option Bool)
    (p : Fin (4 * m) × Bool) :
    cell m h0 G (Sum.inr (Sum.inr p)) ≤ 3 / 8 + dl m := by
  have hk : 3 * m + 2 ≤ 4 * m := by omega
  have h := mean_Z hk p.1 p.2
  rw [cast_four] at h
  have hc : ((3 * m + 2 : ℕ) : ℝ) = 3 * (m : ℝ) + 2 := by norm_num
  rw [hc] at h
  have h' : 4 * (m : ℝ) * cell m h0 G (Sum.inr (Sum.inr p)) =
      (3 * (m : ℝ) + 2) * (1 / 2) := by
    unfold cell
    simp only [fam_hit_Z]
    exact h
  apply cancel_pos (four_pos_real h0)
  rw [h']
  have e := dl_eq h0
  linarith

theorem cell_some_le (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (y : Bool)
    (c : Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) (hc : isY c = false) :
    cell m h0 (some y) c ≤ 1 / 2 := by
  rcases c with i | b | p
  · have h := cell_X m h0 hm (some y) i
    rw [famK_some] at h
    apply cancel_pos (four_pos_real h0)
    linarith
  · simp [isY] at hc
  · have h := cell_Z_le m h0 hm (some y) p
    have h' := dl_le h0 hm
    linarith

theorem cell_any_le (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (G : Option Bool)
    (c : Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) (hc : isY c = false) :
    cell m h0 G c ≤ 1 / 2 + dl m := by
  rcases c with i | b | p
  · have h := cell_X m h0 hm G i
    have h' := famK_real_le m G
    have e := dl_eq h0
    apply cancel_pos (four_pos_real h0)
    linarith
  · simp [isY] at hc
  · have h := cell_Z_le m h0 hm G p
    linarith

theorem cell2_comm (m : ℕ) (h0 : 0 < m) (G : Option Bool)
    (c c' : Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) :
    cell2 m h0 G c c' = cell2 m h0 G c' c := by
  unfold cell2
  refine congrArg mean (funext (fun r => ?_))
  exact congrArg (fun w : ℝ => 1 - w) (mul_comm _ _)

/-- Hypergeometric bound for two actions X. -/
theorem cell2_XX (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (G : Option Bool) (i l : Fin (4 * m)) :
    cell2 m h0 G (Sum.inl i) (Sum.inl l) ≤ 3 / 4 + 2 * dl m := by
  have hd := dl_nonneg h0
  by_cases hl : l = i
  · have e : cell2 m h0 G (Sum.inl i) (Sum.inl l) = cell m h0 G (Sum.inl i) := by
      unfold cell2 cell
      refine congrArg mean (funext (fun r => ?_))
      rw [hl, fam_hit_X, gx_reject]
      linarith only
    have h := cell_any_le m h0 hm G (Sum.inl i) rfl
    rw [e]
    linarith
  · have hk : famK m G ≤ 4 * m := by
      have h := famK_le m G
      omega
    have h := pair_reject hk i l hl
    rw [cast_four] at h
    have e : cell2 m h0 G (Sum.inl i) (Sum.inl l) =
        1 - mean (fun π : Equiv.Perm (Fin (4 * m)) =>
          (1 - gx (famK m G) (π i)) * (1 - gx (famK m G) (π l))) := by
      unfold cell2
      simp only [fam_hit_X]
      have e1 : mean (fun r : Equiv.Perm (Fin (4 * m)) ×
          (Equiv.Perm (Fin (4 * m)) × Bool) =>
          1 - (1 - gx (famK m G) (r.1 i)) * (1 - gx (famK m G) (r.1 l))) =
          mean (fun π : Equiv.Perm (Fin (4 * m)) =>
            1 - (1 - gx (famK m G) (π i)) * (1 - gx (famK m G) (π l))) :=
        mean_fst (fun π : Equiv.Perm (Fin (4 * m)) =>
          1 - (1 - gx (famK m G) (π i)) * (1 - gx (famK m G) (π l)))
      rw [e1]
      exact mean_one_sub (fun π : Equiv.Perm (Fin (4 * m)) =>
        (1 - gx (famK m G) (π i)) * (1 - gx (famK m G) (π l)))
    rw [e]
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = mean (fun π : Equiv.Perm (Fin (4 * m)) =>
      (1 - gx (famK m G) (π i)) * (1 - gx (famK m G) (π l))) := ⟨_, rfl⟩
    rw [← hP] at h ⊢
    have hr := two_le_real hm
    have hK := famK_real_le m G
    have hdl := dl_eq h0
    have k : 2 * (4 * (m : ℝ) - 1) * (4 * (m : ℝ) * dl m) = 2 * (4 * (m : ℝ) - 1) * 1 := by
      rw [hdl]
    have p1 : 0 ≤ (2 * (m : ℝ) + 1 - (famK m G : ℝ)) * (6 * (m : ℝ) - (famK m G : ℝ) - 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hc : 0 < 4 * (m : ℝ) * (4 * (m : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    apply cancel_pos hc
    linarith

theorem cell2_XZ (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (G : Option Bool) (i : Fin (4 * m))
    (p : Fin (4 * m) × Bool) :
    cell2 m h0 G (Sum.inl i) (Sum.inr (Sum.inr p)) ≤ 3 / 4 + 2 * dl m := by
  have e : cell2 m h0 G (Sum.inl i) (Sum.inr (Sum.inr p)) =
      1 - (1 - cell m h0 G (Sum.inl i)) * (1 - cell m h0 G (Sum.inr (Sum.inr p))) := by
    unfold cell2 cell
    simp only [fam_hit_X, fam_hit_Z]
    exact uni_indep (fun π : Equiv.Perm (Fin (4 * m)) => gx (famK m G) (π i))
      (fun q : Equiv.Perm (Fin (4 * m)) × Bool =>
        gx (3 * m + 2) (q.1 p.1) * (if q.2 = p.2 then (1 : ℝ) else 0))
  have h1 := cell_any_le m h0 hm G (Sum.inl i) rfl
  have h2 := cell_Z_le m h0 hm G p
  have hd := dl_nonneg h0
  have hd' := dl_le h0 hm
  rw [e]
  have q1 : 0 ≤ (1 / 2 + dl m - cell m h0 G (Sum.inl i)) *
      (1 - cell m h0 G (Sum.inr (Sum.inr p))) := mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (1 / 2 - dl m) * (1 / 2 - cell m h0 G (Sum.inr (Sum.inr p))) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

theorem cell2_sum (m : ℕ) (h0 : 0 < m) (G : Option Bool)
    (c c' : Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) :
    cell2 m h0 G c c' ≤ cell m h0 G c + cell m h0 G c' := by
  have e : mean (fun r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool) =>
      (fam m h0).hit (G, r) c + (fam m h0).hit (G, r) c') =
      cell m h0 G c + cell m h0 G c' :=
    mean_add (fun r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool) =>
      (fam m h0).hit (G, r) c) (fun r => (fam m h0).hit (G, r) c')
  rw [← e]
  unfold cell2
  refine mean_mono (fun r => ?_)
  have p := mul_nonneg (hit_nonneg (fam m h0) (G, r) c) (hit_nonneg (fam m h0) (G, r) c')
  linarith

/-- In every group, no pair of actions outside Y succeeds more often than 3/4 + 2 dl. -/
theorem cell2_le (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (G : Option Bool)
    (c c' : Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) (hc : isY c = false)
    (hc' : isY c' = false) : cell2 m h0 G c c' ≤ 3 / 4 + 2 * dl m := by
  rcases c with i | b | p
  · rcases c' with l | b' | p'
    · exact cell2_XX m h0 hm G i l
    · simp [isY] at hc'
    · exact cell2_XZ m h0 hm G i p'
  · simp [isY] at hc
  · rcases c' with l | b' | p'
    · rw [cell2_comm]
      exact cell2_XZ m h0 hm G l p
    · simp [isY] at hc'
    · have h := cell2_sum m h0 G (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inr p'))
      have h1 := cell_Z_le m h0 hm G p
      have h2 := cell_Z_le m h0 hm G p'
      linarith

/-! Averages of arbitrary questions and decoders on the two groups. -/

def grp {R : Type} (G : Option Bool) (r : R) : Option Bool × R := (G, r)

def grpB {R : Type} (v : Bool × R) : Option Bool × R := (some v.1, v.2)

theorem avg_two (m : ℕ) (h0 : 0 < m) : ∀ f d, avgHit (fam m h0) grpB f d =
    (avgHit (fam m h0) (grp (some true)) f d +
      avgHit (fam m h0) (grp (some false)) f d) / 2 := by
  intro f d
  exact mean_two (fun v : Bool × (Equiv.Perm (Fin (4 * m)) ×
    (Equiv.Perm (Fin (4 * m)) × Bool)) => (fam m h0).hit (grpB v) (d (f (grpB v))))

theorem hit_union {S A : Type} (M : Problem S A) (s : S) (d : Bool → A) (w : Bool) :
    M.hit s (d w) ≤ 1 - (1 - M.hit s (d true)) * (1 - M.hit s (d false)) := by
  cases w
  · have p := mul_nonneg (hit_nonneg M s (d true)) (sub_nonneg.mpr (hit_le_one M s (d false)))
    linarith
  · have p := mul_nonneg (hit_nonneg M s (d false)) (sub_nonneg.mpr (hit_le_one M s (d true)))
    linarith

theorem avg_le_cell2 (m : ℕ) (h0 : 0 < m) (G : Option Bool) : ∀ f d,
    avgHit (fam m h0) (grp G) f d ≤ cell2 m h0 G (d true) (d false) := by
  intro f d
  exact mean_mono (fun r => hit_union (fam m h0) (G, r) d (f (G, r)))

theorem bool_drop (φ : Bool → ℝ) (w v : Bool) (h : φ w = 0) (hn : 0 ≤ φ (not w)) :
    φ v ≤ φ (not w) := by
  cases w <;> cases v
  · exact h.le.trans hn
  · exact le_refl _
  · exact le_refl _
  · exact h.le.trans hn

/-- An output that is never accepted in a group can be dropped there. -/
theorem avg_drop (m : ℕ) (h0 : 0 < m) (G : Option Bool) (w b : Bool) (hb : G ≠ some b) :
    ∀ f (d : Bool → Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))),
      d w = Sum.inr (Sum.inl b) →
      avgHit (fam m h0) (grp G) f d ≤ cell m h0 G (d (not w)) := by
  intro f d hd
  refine mean_mono (fun r => ?_)
  have hz : (fam m h0).hit (G, r) (d w) = 0 := by
    rw [hd, fam_hit_Y]
    exact if_neg hb
  exact bool_drop (fun v => (fam m h0).hit (G, r) (d v)) w (f (G, r)) hz
    (hit_nonneg (fam m h0) (G, r) (d (not w)))

theorem one_Y (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (w b : Bool) :
    ∀ f (d : Bool → Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))),
    d w = Sum.inr (Sum.inl b) → isY (d (not w)) = false →
      avgHit (fam m h0) (grp none) f d ≤ 1 / 2 + dl m ∧
      avgHit (fam m h0) grpB f d ≤ 3 / 4 := by
  intro f d h1 h2
  refine ⟨?_, ?_⟩
  · have hn : (none : Option Bool) ≠ some b := by simp
    exact (avg_drop m h0 none w b hn f d h1).trans (cell_any_le m h0 hm none _ h2)
  · rw [avg_two]
    cases b
    · have hn : some true ≠ some false := by simp
      have a := (avg_drop m h0 (some true) w false hn f d h1).trans
        (cell_some_le m h0 hm true _ h2)
      have c := avgHit_le_one (fam m h0) (grp (some false)) f d
      linarith
    · have hn : some false ≠ some true := by simp
      have a := (avg_drop m h0 (some false) w true hn f d h1).trans
        (cell_some_le m h0 hm false _ h2)
      have c := avgHit_le_one (fam m h0) (grp (some true)) f d
      linarith

theorem isY_true {n : ℕ} (c : Sum (Fin n) (Sum Bool (Fin n × Bool))) (hc : isY c = true) :
    ∃ b, c = Sum.inr (Sum.inl b) := by
  rcases c with i | b | p
  · simp [isY] at hc
  · exact ⟨b, rfl⟩
  · simp [isY] at hc

noncomputable def bd {n : ℕ} (c : Sum (Fin n) (Sum Bool (Fin n × Bool))) : ℝ :=
  if isY c = true then 1 else 1 / 2

theorem bd_true {n : ℕ} (c : Sum (Fin n) (Sum Bool (Fin n × Bool))) (hc : isY c = true) :
    bd c = 1 := if_pos hc

theorem bd_false {n : ℕ} (c : Sum (Fin n) (Sum Bool (Fin n × Bool))) (hc : isY c = false) :
    bd c = 1 / 2 := by
  unfold bd
  exact if_neg (by simp [hc])

theorem cell_le_bd (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (y : Bool)
    (c : Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) :
    cell m h0 (some y) c ≤ bd c := by
  cases hc : isY c
  · rw [bd_false c hc]
    exact cell_some_le m h0 hm y c hc
  · rw [bd_true c hc]
    exact mean_ceil (fun r => hit_le_one (fam m h0) (some y, r) c)

/-- Classification of every question and decoder by the number of outputs in Y. -/
theorem fam_table (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) : ∀ f d,
    (avgHit (fam m h0) (grp none) f d ≤ 3 / 4 + 2 * dl m ∧
      avgHit (fam m h0) grpB f d ≤ 3 / 4 + 2 * dl m ∧ bd (d true) + bd (d false) = 1) ∨
    (avgHit (fam m h0) (grp none) f d ≤ 1 / 2 + dl m ∧
      avgHit (fam m h0) grpB f d ≤ 3 / 4 ∧ bd (d true) + bd (d false) = 3 / 2) ∨
    (avgHit (fam m h0) (grp none) f d ≤ 0 ∧ bd (d true) + bd (d false) = 2 ∧
      ∃ b1 b0, d true = Sum.inr (Sum.inl b1) ∧ d false = Sum.inr (Sum.inl b0)) := by
  intro f d
  cases h1 : isY (d true) <;> cases h2 : isY (d false)
  · refine Or.inl
      ⟨(avg_le_cell2 m h0 none f d).trans (cell2_le m h0 hm none _ _ h1 h2), ?_, ?_⟩
    · rw [avg_two]
      have a := (avg_le_cell2 m h0 (some true) f d).trans
        (cell2_le m h0 hm (some true) _ _ h1 h2)
      have b := (avg_le_cell2 m h0 (some false) f d).trans
        (cell2_le m h0 hm (some false) _ _ h1 h2)
      linarith
    · have k1 := bd_false _ h1
      have k2 := bd_false _ h2
      linarith
  · refine Or.inr (Or.inl ?_)
    obtain ⟨b, hb⟩ := isY_true _ h2
    obtain ⟨a1, a2⟩ := one_Y m h0 hm false b f d hb h1
    refine ⟨a1, a2, ?_⟩
    have k1 := bd_false _ h1
    have k2 := bd_true _ h2
    linarith
  · refine Or.inr (Or.inl ?_)
    obtain ⟨b, hb⟩ := isY_true _ h1
    obtain ⟨a1, a2⟩ := one_Y m h0 hm true b f d hb h2
    refine ⟨a1, a2, ?_⟩
    have k1 := bd_true _ h1
    have k2 := bd_false _ h2
    linarith
  · refine Or.inr (Or.inr ?_)
    obtain ⟨b1, hb1⟩ := isY_true _ h1
    obtain ⟨b0, hb0⟩ := isY_true _ h2
    refine ⟨?_, ?_, b1, b0, hb1, hb0⟩
    · have hn : (none : Option Bool) ≠ some b1 := by simp
      have a : avgHit (fam m h0) (grp none) f d ≤ cell m h0 none (d false) :=
        avg_drop m h0 none true b1 hn f d hb1
      have e : cell m h0 none (d false) = 0 := by
        rw [hb0]
        exact (cell_Y m h0 none b0).trans (if_neg (by simp))
      linarith
    · have k1 := bd_true _ h1
      have k2 := bd_true _ h2
      linarith

theorem fam_free (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m)
    (c : Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) :
    mean (fun v : Bool × (Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool)) =>
      (fam m h0).hit (grpB v) c) ≤ 1 / 2 := by
  have e : mean (fun v : Bool × (Equiv.Perm (Fin (4 * m)) ×
      (Equiv.Perm (Fin (4 * m)) × Bool)) => (fam m h0).hit (grpB v) c) =
      (cell m h0 (some true) c + cell m h0 (some false) c) / 2 :=
    mean_two (fun v : Bool × (Equiv.Perm (Fin (4 * m)) ×
      (Equiv.Perm (Fin (4 * m)) × Bool)) => (fam m h0).hit (grpB v) c)
  rw [e]
  cases hc : isY c
  · have a := cell_some_le m h0 hm true c hc
    have b := cell_some_le m h0 hm false c hc
    linarith
  · obtain ⟨b, hb⟩ := isY_true c hc
    rw [hb, cell_Y, cell_Y]
    cases b <;> norm_num

/-- Moving the input of a decoder to the aligned Y bit costs at most the failure
    probability of the aligned Y decoder. -/
theorem align (m : ℕ) (h0 : 0 < m) (y : Bool) (σ : Bool → Bool) (hσ : ∀ w, σ (σ w) = w) :
    ∀ f d, avgHit (fam m h0) (grp (some y)) f d +
      avgHit (fam m h0) (grp (some y)) f (fun w => Sum.inr (Sum.inl (σ w))) ≤
        1 + cell m h0 (some y) (d (σ y)) := by
  intro f d
  have p : ∀ r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool),
      (fam m h0).hit (some y, r) (d (f (some y, r))) +
        (fam m h0).hit (some y, r) (Sum.inr (Sum.inl (σ (f (some y, r))))) ≤
      1 + (fam m h0).hit (some y, r) (d (σ y)) := by
    intro r
    rw [fam_hit_Y]
    by_cases h : f (some y, r) = σ y
    · rw [h, hσ, if_pos rfl]
      linarith
    · have h' : ¬ (some y = some (σ (f (some y, r)))) := by
        intro hh
        apply h
        have h2 : y = σ (f (some y, r)) := Option.some.inj hh
        have h3 := congrArg σ h2
        rw [hσ] at h3
        exact h3.symm
      rw [if_neg h']
      have a := hit_le_one (fam m h0) (some y, r) (d (f (some y, r)))
      have b := hit_nonneg (fam m h0) (some y, r) (d (σ y))
      linarith
  have q := mean_mono p
  have e1 : mean (fun r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool) =>
      (fam m h0).hit (some y, r) (d (f (some y, r))) +
        (fam m h0).hit (some y, r) (Sum.inr (Sum.inl (σ (f (some y, r)))))) =
      avgHit (fam m h0) (grp (some y)) f d +
        avgHit (fam m h0) (grp (some y)) f (fun w => Sum.inr (Sum.inl (σ w))) :=
    mean_add (fun r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool) =>
      (fam m h0).hit (some y, r) (d (f (some y, r))))
      (fun r => (fam m h0).hit (some y, r) (Sum.inr (Sum.inl (σ (f (some y, r))))))
  have e2 : mean (fun r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool) =>
      1 + (fam m h0).hit (some y, r) (d (σ y))) =
      mean (fun _ : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool) =>
        (1 : ℝ)) + cell m h0 (some y) (d (σ y)) :=
    mean_add (fun _ : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool) =>
      (1 : ℝ)) (fun r => (fam m h0).hit (some y, r) (d (σ y)))
  rw [mean_const] at e2
  exact e1.symm.le.trans (q.trans e2.le)

theorem align_B (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (σ : Bool → Bool)
    (hσ : ∀ w, σ (σ w) = w)
    (hc : (σ true = true ∧ σ false = false) ∨ (σ true = false ∧ σ false = true)) :
    ∀ f d, avgHit (fam m h0) grpB f d +
      avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (σ w))) ≤
        1 + (bd (d true) + bd (d false)) / 2 := by
  intro f d
  rw [avg_two, avg_two]
  have a1 := align m h0 true σ hσ f d
  have a2 := align m h0 false σ hσ f d
  have b1 := cell_le_bd m h0 hm true (d (σ true))
  have b2 := cell_le_bd m h0 hm false (d (σ false))
  rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · rw [c1] at a1 b1
    rw [c2] at a2 b2
    linarith
  · rw [c1] at a1 b1
    rw [c2] at a2 b2
    linarith

/-- The universal decoder inequality a + b + u ≤ 3z for both orientations of Y. -/
theorem fam_decoder (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) (σ : Bool → Bool)
    (hσ : ∀ w, σ (σ w) = w)
    (hc : (σ true = true ∧ σ false = false) ∨ (σ true = false ∧ σ false = true)) :
    ∀ f d, avgHit (fam m h0) (grp none) f d + avgHit (fam m h0) grpB f d +
      avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (σ w))) ≤
        3 * (3 / 4 + 2 * dl m) := by
  intro f d
  have a := align_B m h0 hm σ hσ hc f d
  have hd := dl_nonneg h0
  rcases fam_table m h0 hm f d with ⟨t1, _, t3⟩ | ⟨t1, _, t3⟩ | ⟨t1, t3, _⟩
  · rw [t3] at a
    linarith
  · rw [t3] at a
    linarith
  · rw [t3] at a
    linarith

/-- A refitted decoder beats 3/4 + 2 dl on B only by naming the aligned Y action. -/
theorem fam_best (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) : ∀ f d,
    avgHit (fam m h0) grpB f d ≤ 3 / 4 + 2 * dl m ∨
    avgHit (fam m h0) grpB f d ≤
      avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (id w))) ∨
    avgHit (fam m h0) grpB f d ≤
      avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (not w))) := by
  intro f d
  have hd := dl_nonneg h0
  rcases fam_table m h0 hm f d with ⟨_, t2, _⟩ | ⟨_, t2, _⟩ | ⟨_, _, b1, b0, h1, h2⟩
  · exact Or.inl t2
  · exact Or.inl (by linarith)
  · have same : ∀ b : Bool, d true = Sum.inr (Sum.inl b) → d false = Sum.inr (Sum.inl b) →
        avgHit (fam m h0) grpB f d ≤ 3 / 4 + 2 * dl m := by
      intro b k1 k2
      have e : d = fun _ => Sum.inr (Sum.inl b) := by
        refine funext (fun w => ?_)
        cases w
        · exact k2
        · exact k1
      rw [e]
      have r : avgHit (fam m h0) grpB f (fun _ => Sum.inr (Sum.inl b)) ≤ 1 / 2 :=
        fam_free m h0 hm (Sum.inr (Sum.inl b))
      linarith
    cases b1 <;> cases b0
    · exact Or.inl (same false h1 h2)
    · refine Or.inr (Or.inr ?_)
      have e : d = fun w => Sum.inr (Sum.inl (not w)) := by
        refine funext (fun w => ?_)
        cases w
        · exact h2
        · exact h1
      exact (congrArg (fun k => avgHit (fam m h0) grpB f k) e).le
    · refine Or.inr (Or.inl ?_)
      have e : d = fun w => Sum.inr (Sum.inl (id w)) := by
        refine funext (fun w => ?_)
        cases w
        · exact h2
        · exact h1
      exact (congrArg (fun k => avgHit (fam m h0) grpB f k) e).le
    · exact Or.inl (same true h1 h2)

/-! Optimal values of the instance. -/

/-- Minimum joint purchase 1/(4m+1). -/
noncomputable def jm (m : ℕ) : ℝ := 1 / (4 * (m : ℝ) + 1)

theorem jm_eq {m : ℕ} (h0 : 0 < m) : (4 * (m : ℝ) + 1) * jm m = 1 := by
  have h := four_pos_real h0
  exact mul_div_self' (by linarith) 1

theorem jm_pos {m : ℕ} (h0 : 0 < m) : 0 < jm m := by
  have h := four_pos_real h0
  exact div_pos zero_lt_one (by linarith)

theorem jm_le {m : ℕ} (h0 : 0 < m) (hm : 2 ≤ m) : jm m ≤ 1 / 9 := by
  have h := two_le_real hm
  have hp : 0 < 4 * (m : ℝ) + 1 := by linarith
  apply cancel_pos hp
  rw [jm_eq h0]
  linarith

theorem uni_total {m : ℕ} (h0 : 0 < m) : ∑ _i : Fin (4 * m), dl m = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cast_four]
  exact dl_eq h0

/-- Uniform lottery over 4m plans. -/
noncomputable def uniPol {S A : Type} (m : ℕ) (h0 : 0 < m) (b : Bool)
    (ask : Fin (4 * m) → S → Bool) (free : Fin (4 * m) → A)
    (decode : Fin (4 * m) → Bool → A) : Policy S A (Fin (4 * m)) :=
  Policy.mk (fun _ => dl m) (fun _ => dl_nonneg h0) (uni_total h0) (fun _ => b) ask free decode

theorem uni_free {S A : Type} (m : ℕ) (h0 : 0 < m) (ask : Fin (4 * m) → S → Bool)
    (free : Fin (4 * m) → A) (decode : Fin (4 * m) → Bool → A) (M : Problem S A) (s : S) :
    (uniPol m h0 false ask free decode).value M s = ∑ i, dl m * M.hit s (free i) :=
  value_unassisted M (uniPol m h0 false ask free decode) (fun _ => rfl) s

theorem uni_paid {S A : Type} (m : ℕ) (h0 : 0 < m) (ask : Fin (4 * m) → S → Bool)
    (free : Fin (4 * m) → A) (decode : Fin (4 * m) → Bool → A) (M : Problem S A) (s : S) :
    (uniPol m h0 true ask free decode).value M s =
      ∑ i, dl m * M.hit s (decode i (ask i s)) :=
  value_compulsory M (uniPol m h0 true ask free decode) (fun _ => rfl) s

theorem fam_x_mem (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) :
    ∃ F : Policy (Option Bool × (Equiv.Perm (Fin (4 * m)) ×
        (Equiv.Perm (Fin (4 * m)) × Bool)))
        (Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) (Fin (4 * m)),
      F.Unassisted ∧ ∀ G r, F.value (fam m h0) (G, r) = dl m * (famK m G : ℝ) := by
  refine ⟨uniPol m h0 false (fun _ _ => false) (fun i => Sum.inl i) (fun i _ => Sum.inl i),
    fun _ => rfl, ?_⟩
  intro G r
  rw [uni_free]
  show ∑ i : Fin (4 * m), dl m * (fam m h0).hit (G, r) (Sum.inl i) = dl m * (famK m G : ℝ)
  simp only [fam_hit_X]
  rw [← Finset.mul_sum]
  have hk : famK m G ≤ 4 * m := by
    have h := famK_le m G
    omega
  have e : ∑ i : Fin (4 * m), gx (famK m G) (r.1 i) = ∑ j : Fin (4 * m), gx (famK m G) j :=
    Equiv.sum_comp r.1 (gx (famK m G))
  rw [e, sum_gx hk]

theorem fam_free_opt (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) :
    IsGreatest (unassistedFloors (fam m h0)) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hF, hv⟩ := fam_x_mem m h0 hm
    refine ⟨Fin (4 * m), _, F, hF, ?_⟩
    intro s
    obtain ⟨G, r⟩ := s
    rw [hv G r]
    have a := mul_le_mul_of_nonneg_left (famK_real_ge m G) (dl_nonneg h0)
    have e := dl_eq h0
    linarith
  · intro v hv
    obtain ⟨I, hI, P, hU, hP⟩ := hv
    have a := avg_split (fam m h0) P grpB (fam_free m h0 hm) hP
    have z : ∑ i, P.pw i * avgHit (fam m h0) grpB (P.ask i) (P.decode i) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [unassisted_pw P hU i, zero_mul])
    rw [z, unassisted_cost P hU] at a
    linarith

theorem fam_A_le (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) : ∀ f d,
    avgHit (fam m h0) (grp none) f d ≤ 3 / 4 + 2 * dl m := by
  intro f d
  have hd := dl_nonneg h0
  rcases fam_table m h0 hm f d with ⟨t1, _⟩ | ⟨t1, _⟩ | ⟨t1, _⟩
  · exact t1
  · linarith
  · linarith

theorem fam_paid_opt (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) :
    IsGreatest (compulsoryFloors (fam m h0)) (3 / 4 + 2 * dl m) := by
  refine ⟨?_, ?_⟩
  · refine ⟨Fin (4 * m), _,
      uniPol m h0 true (fun _ s => s.2.2.2) (fun i => Sum.inl i)
        (fun i w => Sum.inr (Sum.inr (i, w))), fun _ => rfl, ?_⟩
    intro s
    obtain ⟨G, r⟩ := s
    rw [uni_paid]
    show 3 / 4 + 2 * dl m ≤
      ∑ i : Fin (4 * m), dl m * (fam m h0).hit (G, r) (Sum.inr (Sum.inr (i, r.2.2)))
    have e1 : ∀ i : Fin (4 * m),
        dl m * (fam m h0).hit (G, r) (Sum.inr (Sum.inr (i, r.2.2))) =
          dl m * gx (3 * m + 2) (r.2.1 i) := by
      intro i
      have e0 : (fam m h0).hit (G, r) (Sum.inr (Sum.inr (i, r.2.2))) =
          gx (3 * m + 2) (r.2.1 i) * (if r.2.2 = r.2.2 then (1 : ℝ) else 0) :=
        fam_hit_Z m h0 G r (i, r.2.2)
      rw [e0, if_pos rfl, mul_one]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), ← Finset.mul_sum]
    have hk : 3 * m + 2 ≤ 4 * m := by omega
    have e : ∑ i : Fin (4 * m), gx (3 * m + 2) (r.2.1 i) =
        ∑ j : Fin (4 * m), gx (3 * m + 2) j := Equiv.sum_comp r.2.1 (gx (3 * m + 2))
    have hc : ((3 * m + 2 : ℕ) : ℝ) = 3 * (m : ℝ) + 2 := by norm_num
    rw [e, sum_gx hk, hc]
    have ed := dl_eq h0
    linarith
  · intro v hv
    obtain ⟨I, hI, P, hC, hP⟩ := hv
    have a := avg_paid (fam m h0) P (grp none)
      (fun s => (hP s).trans (compulsory_paid (fam m h0) P hC s).symm.le)
    have b : ∑ i, P.pw i * avgHit (fam m h0) (grp none) (P.ask i) (P.decode i) ≤
        ∑ i, P.pw i * (3 / 4 + 2 * dl m) :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (fam_A_le m h0 hm _ _) (P.pw_nonneg i))
    rw [← Finset.sum_mul, P.sum_pw, compulsory_cost P hC] at b
    linarith

/-- Ask for the Y bit and play it. -/
noncomputable def yPol (m : ℕ) :
    Policy (Option Bool × (Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool)))
      (Sum (Fin (4 * m)) (Sum Bool (Fin (4 * m) × Bool))) Unit :=
  Policy.mk (fun _ => 1) (fun _ => zero_le_one) (by simp) (fun _ => true)
    (fun _ s => decide (s.1 = some true)) (fun _ => Sum.inr (Sum.inl true))
    (fun _ w => Sum.inr (Sum.inl w))

theorem yPol_some (m : ℕ) (h0 : 0 < m) (y : Bool)
    (r : Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool)) :
    1 ≤ (yPol m).value (fam m h0) (some y, r) := by
  rw [value_compulsory (fam m h0) (yPol m) (fun _ => rfl) (some y, r)]
  show 1 ≤ ∑ _i : Unit, (1 : ℝ) *
    (fam m h0).hit (some y, r) (Sum.inr (Sum.inl (decide (some y = some true))))
  rw [fam_hit_Y]
  cases y <;> simp

theorem fam_joint_opt (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) :
    IsLeast (jointRates (fam m h0) ((1 + jm m) / 2)) (jm m) := by
  have j0 := jm_pos h0
  have j1 := jm_le h0 hm
  have ej := jm_eq h0
  have ed := dl_eq h0
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hF, hv⟩ := fam_x_mem m h0 hm
    have j2 : jm m ≤ 1 := by linarith
    refine ⟨_, _, mix (jm m) j0.le j2 (yPol m) F, ?_, ?_⟩
    · rw [cost_mix, compulsory_cost (yPol m) (fun _ => rfl), unassisted_cost F hF]
      linarith only
    · intro s
      obtain ⟨G, r⟩ := s
      rw [value_mix, hv G r]
      cases G with
      | none =>
        have a := mul_nonneg j0.le ((yPol m).value_nonneg (fam m h0) (none, r))
        rw [famK_none]
        have b : (1 - jm m) * (dl m * (2 * (m : ℝ) + 1)) = (1 + jm m) / 2 := by
          have b1 : dl m * (2 * (m : ℝ) + 1) = 1 / 2 + dl m := by linarith
          have b2 : 1 - jm m = 4 * (m : ℝ) * jm m := by linarith
          have b3 : (4 * (m : ℝ) * jm m) * dl m = jm m * (4 * (m : ℝ) * dl m) := by
            linarith only
          rw [ed] at b3
          have b4 : (1 - jm m) * dl m = jm m := by
            rw [b2, b3, mul_one]
          rw [b1]
          linarith
        linarith
      | some y =>
        have a := mul_le_mul_of_nonneg_left (yPol_some m h0 y r) j0.le
        rw [famK_some]
        have b1 : dl m * (2 * (m : ℝ)) = 1 / 2 := by linarith
        rw [b1]
        linarith
  · intro q hq
    obtain ⟨I, hI, P, hPq, hP⟩ := hq
    have a := avg_split (fam m h0) P grpB (fam_free m h0 hm) hP
    have b : ∑ i, P.pw i * avgHit (fam m h0) grpB (P.ask i) (P.decode i) ≤ ∑ i, P.pw i :=
      weighted_le P.pw _ P.pw_nonneg (fun i => avgHit_le_one _ _ _ _)
    rw [P.sum_pw] at b
    rw [hPq] at a b
    linarith

theorem fam_optima (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) :
    Optima (fam m h0) (1 / 2) (3 / 4 + 2 * dl m) ((1 + jm m) / 2) (jm m) := by
  have j0 := jm_pos h0
  have j1 := jm_le h0 hm
  have hd := dl_nonneg h0
  exact Optima.mk (fam_free_opt m h0 hm) (fam_paid_opt m h0 hm) (by linarith) (by linarith)
    (fam_joint_opt m h0 hm)

/-! Lower bounds on the instance. -/

theorem separate_nonneg {S A : Type} (M : Problem S A) {x y t η q : ℝ}
    (hq : q ∈ separateRates M x y t η) : 0 ≤ q := by
  obtain ⟨I, hI, N, hN, _⟩ := hq
  rw [← hN]
  exact N.cost_nonneg

theorem refit_nonneg {S A : Type} [Fintype S] (M : Problem S A) {y t η q : ℝ}
    (hq : q ∈ refitRates M y t η) : 0 ≤ q := by
  obtain ⟨I, hI, J, hJ, N, L, hN, _⟩ := hq
  rw [← hN]
  exact N.cost_nonneg

theorem fam_separate_lower (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) {η q : ℝ} (hη : 0 ≤ η)
    (hq : q ∈ separateRates (fam m h0) (1 / 2) (3 / 4 + 2 * dl m) ((1 + jm m) / 2) η) :
    2 * jm m ≤ q * (1 + 4 * η / 3 + 8 * dl m) := by
  have hd := dl_nonneg h0
  have hd' := dl_le h0 hm
  have hq0 := separate_nonneg (fam m h0) hq
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 3 / 4 + 2 * dl m := ⟨_, rfl⟩
  have hz0 : 3 / 4 ≤ z := by linarith
  have hz1 : z ≤ 1 := by linarith
  have hzn : 0 ≤ z := by linarith
  have hzp : 0 < z := by linarith
  have hsep : ∀ f d, (1 - z) * avgHit (fam m h0) (grp none) f d +
      z * avgHit (fam m h0) grpB f d ≤ z := by
    intro f d
    have g : avgHit (fam m h0) (grp none) f d ≤ z → avgHit (fam m h0) grpB f d ≤ z →
        (1 - z) * avgHit (fam m h0) (grp none) f d + z * avgHit (fam m h0) grpB f d ≤ z := by
      intro g1 g2
      have p1 := mul_le_mul_of_nonneg_left g1 (sub_nonneg.mpr hz1)
      have p2 := mul_le_mul_of_nonneg_left g2 hzn
      linarith
    rcases fam_table m h0 hm f d with ⟨t1, t2, _⟩ | ⟨t1, t2, _⟩ | ⟨t1, _⟩
    · exact g (by linarith) (by linarith)
    · exact g (by linarith) (by linarith)
    · have p1 := mul_le_mul_of_nonneg_left t1 (sub_nonneg.mpr hz1)
      have p2 := mul_le_mul_of_nonneg_left (avgHit_le_one (fam m h0) grpB f d) hzn
      linarith
  rw [← hz] at hq
  have a := separate_account (fam m h0) (grp none) grpB (by linarith) hz1
    (fam_free m h0 hm) hsep hq
  have p : 0 ≤ q * η * (4 * z - 3) := mul_nonneg (mul_nonneg hq0 hη) (by linarith)
  have e : 8 * dl m = 4 * z - 3 := by linarith
  rw [e]
  apply cancel_pos hzp
  linarith

/-- Largest gain over the compulsory optimum that refitting question f can reach on B. -/
noncomputable def famE (m : ℕ) (h0 : 0 < m)
    (f : Option Bool × (Equiv.Perm (Fin (4 * m)) × (Equiv.Perm (Fin (4 * m)) × Bool)) →
      Bool) : ℝ :=
  max 0 (max
    (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (id w))))
    (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (not w)))) -
      (3 / 4 + 2 * dl m))

theorem famE_nonneg (m : ℕ) (h0 : 0 < m) : ∀ f, 0 ≤ famE m h0 f := by
  intro f
  unfold famE
  exact le_max_left _ _

/-- Every refitted decoder on question f is covered by the excess famE. -/
theorem famE_refit (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) : ∀ f d,
    avgHit (fam m h0) grpB f d ≤ 3 / 4 + 2 * dl m + famE m h0 f := by
      intro f d
      unfold famE
      have r1 := le_max_left (0 : ℝ) (max
        (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (id w))))
        (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (not w)))) -
          (3 / 4 + 2 * dl m))
      have r2 := le_max_right (0 : ℝ) (max
        (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (id w))))
        (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (not w)))) -
          (3 / 4 + 2 * dl m))
      have r3 := le_max_left
        (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (id w))))
        (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (not w))))
      have r4 := le_max_right
        (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (id w))))
        (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (not w))))
      rcases fam_best m h0 hm f d with b | b | b
      · linarith
      · linarith
      · linarith

/-- The decoder inequality a + b + [u - z]₊ ≤ 2z for every question and compulsory decoder. -/
theorem famE_decoder (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) : ∀ f d,
    famE m h0 f ≤ (3 / 4 + 2 * dl m - avgHit (fam m h0) (grp none) f d) +
      (3 / 4 + 2 * dl m - avgHit (fam m h0) grpB f d) := by
      intro f d
      have hd := dl_nonneg h0
      have hid : ∀ w : Bool, id (id w) = w := fun _ => rfl
      have hnot : ∀ w : Bool, not (not w) = w := by
        intro w
        cases w <;> rfl
      have k1 := fam_decoder m h0 hm id hid (Or.inl ⟨rfl, rfl⟩) f d
      have k2 := fam_decoder m h0 hm not hnot (Or.inr ⟨rfl, rfl⟩) f d
      have k0 : avgHit (fam m h0) (grp none) f d + avgHit (fam m h0) grpB f d ≤
          2 * (3 / 4 + 2 * dl m) := by
        rcases fam_table m h0 hm f d with ⟨t1, t2, _⟩ | ⟨t1, t2, _⟩ | ⟨t1, _⟩
        · linarith
        · linarith
        · have t2 := avgHit_le_one (fam m h0) grpB f d
          linarith
      have k3 : max
          (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (id w))))
          (avgHit (fam m h0) grpB f (fun w => Sum.inr (Sum.inl (not w)))) ≤
          3 * (3 / 4 + 2 * dl m) - avgHit (fam m h0) (grp none) f d -
            avgHit (fam m h0) grpB f d := max_le (by linarith) (by linarith)
      unfold famE
      exact max_le (by linarith) (by linarith)

theorem fam_refit_lower (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) {η q : ℝ}
    (hq : q ∈ refitRates (fam m h0) (3 / 4 + 2 * dl m) ((1 + jm m) / 2) η) :
    2 * jm m - 8 * η ≤ q * (1 + 8 * dl m) := by
  have a := refit_account (fam m h0) (grp none) grpB (lam := 1) (mu := 1) (gam := 1)
    (famE m h0) zero_le_one zero_le_one zero_le_one (fam_free m h0 hm)
    (famE_nonneg m h0) (famE_refit m h0 hm)
    (fun f d => by
      have k := famE_decoder m h0 hm f d
      linarith) hq
  linarith

/-! The two envelopes over all finite instances. The minimum purchase is represented by
    the infimum of the feasible rates, so attainment is not assumed. -/

def separateRatios (η : ℝ) : Set ℝ :=
  setOf (fun v : ℝ => ∃ S : Type, ∃ A : Type, ∃ hS : Fintype S, ∃ hN : Nonempty S,
    ∃ hA : Fintype A, ∃ M : Problem S A, ∃ x y t j : ℝ, Optima M x y t j ∧
      v = sInf (separateRates M x y t η) / j)

def refitRatios (η : ℝ) : Set ℝ :=
  setOf (fun v : ℝ => ∃ S : Type, ∃ A : Type, ∃ hS : Fintype S, ∃ hN : Nonempty S,
    ∃ hA : Fintype A, ∃ M : Problem S A, ∃ x y t j : ℝ, Optima M x y t j ∧
      v = sInf (refitRates M y t η) / j)

theorem limit_dl {c D : ℝ} (hD : 0 < D)
    (h : ∀ m : ℕ, 0 < m → 2 ≤ m → 2 ≤ c * (D + 8 * dl m)) : 2 ≤ c * D := by
  refine not_lt.mp (fun (hlt : c * D < 2) => ?_)
  have hg : 0 < 2 - c * D := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, (2 - c * D) * Q = 2 * c :=
    ⟨2 * c / (2 - c * D), mul_div_self' hg _⟩
  obtain ⟨N, hN⟩ := exists_nat_gt Q
  have h0 : 0 < N + 2 := by omega
  have hm : 2 ≤ N + 2 := by omega
  have a := h (N + 2) h0 hm
  have e := dl_eq h0
  have hc : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by norm_num
  have b := mul_pos hg (sub_pos.mpr hN)
  have hp : 0 < ((N + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr h0
  have a' := mul_le_mul_of_nonneg_left a hp.le
  have k : ((N + 2 : ℕ) : ℝ) * (c * (D + 8 * dl (N + 2))) =
      ((N + 2 : ℕ) : ℝ) * (c * D) + 2 * c * (4 * ((N + 2 : ℕ) : ℝ) * dl (N + 2)) := by
    linarith only
  rw [k, e, hc] at a'
  linarith

/-- The exact envelope for approximate separate optimization. -/
theorem separate_sup {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 256) :
    IsLUB (separateRatios η) (2 / (1 + 4 * η / 3)) := by
  have hD : 0 < 1 + 4 * η / 3 := by linarith
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨S, A, hS, hN, hA, M, x, y, t, j, h, hv⟩ := hv
    obtain ⟨σ, _, _, _, hj, _⟩ := core M h
    obtain ⟨q, hq, hb⟩ := separate_upper M h hη0 hη
    have hbd : BddBelow (separateRates M x y t η) := ⟨0, fun p hp => separate_nonneg M hp⟩
    rw [hv]
    exact ratio_of_bound hj (csInf_le hbd hq) hb
  · intro c hc
    have key : 2 ≤ c * (1 + 4 * η / 3) := by
      apply limit_dl hD
      intro m h0 hm
      have h := fam_optima m h0 hm
      have hj := jm_pos h0
      have hd := dl_nonneg h0
      obtain ⟨q, hq, _⟩ := separate_upper (fam m h0) h hη0 hη
      have hE : 0 < 1 + 4 * η / 3 + 8 * dl m := by linarith
      have low : 2 * jm m / (1 + 4 * η / 3 + 8 * dl m) ≤
          sInf (separateRates (fam m h0) (1 / 2) (3 / 4 + 2 * dl m) ((1 + jm m) / 2) η) := by
        refine le_csInf ⟨q, hq⟩ (fun p hp => ?_)
        apply cancel_pos hE
        rw [mul_div_self' hE]
        have r := fam_separate_lower m h0 hm hη0 hp
        linarith
      have mem : sInf (separateRates (fam m h0) (1 / 2) (3 / 4 + 2 * dl m)
          ((1 + jm m) / 2) η) / jm m ≤ c :=
        hc ⟨_, _, inferInstance, inferInstance, inferInstance, fam m h0, _, _, _, _, h, rfl⟩
      have u1 := mul_le_mul_of_nonneg_left mem hj.le
      rw [mul_div_self' hj] at u1
      have u2 := mul_le_mul_of_nonneg_left (low.trans u1) hE.le
      rw [mul_div_self' hE] at u2
      apply cancel_pos hj
      linarith
    apply cancel_pos hD
    rw [mul_div_self' hD]
    linarith

theorem refit_ratio_upper {η e : ℝ} (hη0 : 0 ≤ η) (he : 0 ≤ e) (hroot : e * e = η) :
    ∀ v : ℝ, v ∈ refitRatios η → v ≤ 2 - 2 * e + η := by
  intro v hv
  obtain ⟨S, A, hS, hN, hA, M, x, y, t, j, h, hv⟩ := hv
  obtain ⟨σ, _, _, _, hj, _⟩ := core M h
  obtain ⟨q, hq, hb⟩ := refit_upper M h hη0 he hroot
  have hbd : BddBelow (refitRates M y t η) := ⟨0, fun p hp => refit_nonneg M hp⟩
  rw [hv]
  exact ratio_of_bound hj (csInf_le hbd hq) hb

/-- Any numerical lower bound on the instance gives a member of the ratio set. -/
theorem fam_refit_member (m : ℕ) (h0 : 0 < m) (hm : 2 ≤ m) {η e k : ℝ} (hη0 : 0 ≤ η)
    (he : 0 ≤ e) (hroot : e * e = η)
    (hk : ∀ q : ℝ, q ∈ refitRates (fam m h0) (3 / 4 + 2 * dl m) ((1 + jm m) / 2) η →
      k * jm m ≤ q) : ∃ v : ℝ, v ∈ refitRatios η ∧ k ≤ v := by
  have h := fam_optima m h0 hm
  have hj := jm_pos h0
  obtain ⟨q, hq, _⟩ := refit_upper (fam m h0) h hη0 he hroot
  refine ⟨sInf (refitRates (fam m h0) (3 / 4 + 2 * dl m) ((1 + jm m) / 2) η) / jm m,
    ⟨_, _, inferInstance, inferInstance, inferInstance, fam m h0, _, _, _, _, h, rfl⟩, ?_⟩
  have low : k * jm m ≤
      sInf (refitRates (fam m h0) (3 / 4 + 2 * dl m) ((1 + jm m) / 2) η) :=
    le_csInf ⟨q, hq⟩ hk
  apply cancel_pos hj
  rw [mul_div_self' hj]
  linarith

/-- For positive slack an instance with m of order 1/√η has ratio at least 2 - 32√η. -/
theorem refit_ratio_lower {e : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 16) :
    ∃ v : ℝ, v ∈ refitRatios (e * e) ∧ 2 - 32 * e ≤ v := by
  have hW : 0 < 4 * e := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, 4 * e * Q = 1 := ⟨1 / (4 * e), mul_div_self' hW _⟩
  have hQ0 : 0 ≤ Q := cancel_pos hW (by linarith)
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, Q ≤ (m : ℝ) ∧ (m : ℝ) < Q + 1 :=
    ⟨Nat.ceil Q, Nat.le_ceil _, Nat.ceil_lt_add_one hQ0⟩
  have b1 := mul_nonneg hW.le (sub_nonneg.mpr hm1)
  have b2 := mul_pos hW (sub_pos.mpr hm2)
  have a1 : 1 ≤ 4 * e * (m : ℝ) := by linarith
  have a2 : 4 * e * (m : ℝ) < 1 + 4 * e := by linarith
  have p0 : 0 ≤ (m : ℝ) * (1 / 16 - e) := mul_nonneg (Nat.cast_nonneg m) (by linarith)
  have hr : (2 : ℝ) ≤ (m : ℝ) := by linarith
  have hr' : ((2 : ℕ) : ℝ) ≤ (m : ℝ) := by
    rw [Nat.cast_ofNat]
    exact hr
  have hm : 2 ≤ m := Nat.cast_le.mp hr'
  have h0 : 0 < m := by omega
  refine fam_refit_member m h0 hm (mul_nonneg he.le he.le) he.le rfl (fun q hq => ?_)
  have k := fam_refit_lower m h0 hm hq
  have hq0 := refit_nonneg (fam m h0) hq
  have hj := jm_pos h0
  have d1 : dl m ≤ e := by
    apply cancel_pos (four_pos_real h0)
    rw [dl_eq h0]
    linarith
  have hE : 0 < 4 * (m : ℝ) + 1 := by linarith
  have d2 : e * e ≤ 2 * e * jm m := by
    apply cancel_pos hE
    have r1 : (4 * (m : ℝ) + 1) * (2 * e * jm m) = 2 * e * ((4 * (m : ℝ) + 1) * jm m) := by
      linarith only
    rw [r1, jm_eq h0]
    have r2 := mul_le_mul_of_nonneg_left a2.le he.le
    have r3 : 0 ≤ e * (1 / 16 - e) := mul_nonneg he.le (by linarith)
    linarith
  have d3 := mul_le_mul_of_nonneg_left d1 hq0
  have d4 : 0 ≤ e * e * jm m := mul_nonneg (mul_nonneg he.le he.le) hj.le
  have hE8 : 0 < 1 + 8 * e := by linarith
  apply cancel_pos hE8
  linarith

/-- Matching square-root order for refitted commitment, with η = e² and 0 ≤ e ≤ 1/16. -/
theorem refit_sup {η e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 16) (hroot : e * e = η) :
    2 - 32 * e ≤ sSup (refitRatios η) ∧ sSup (refitRatios η) ≤ 2 - 2 * e + η := by
  have hη0 : 0 ≤ η := by
    rw [← hroot]
    exact mul_nonneg he he
  have ub := refit_ratio_upper hη0 he hroot
  have hbd : BddAbove (refitRatios η) := ⟨2 - 2 * e + η, fun v hv => ub v hv⟩
  have low : 2 - 32 * e ≤ sSup (refitRatios η) := by
    rcases he.eq_or_lt with hz | hp
    · have hz' : e = 0 := hz.symm
      have hη' : η = 0 := by rw [← hroot, hz', mul_zero]
      have key : 2 ≤ sSup (refitRatios η) * 1 := by
        apply limit_dl zero_lt_one
        intro m h0 hm
        have hd := dl_nonneg h0
        have hE : 0 < 1 + 8 * dl m := by linarith
        obtain ⟨v, hv, hv'⟩ := fam_refit_member m h0 hm (k := 2 / (1 + 8 * dl m)) hη0 he hroot
          (by
            intro q hq
            have r := fam_refit_lower m h0 hm hq
            rw [hη'] at r
            apply cancel_pos hE
            rw [← mul_assoc, mul_div_self' hE]
            linarith)
        have w := mul_le_mul_of_nonneg_left (hv'.trans (le_csSup hbd hv)) hE.le
        rw [mul_div_self' hE] at w
        linarith
      linarith
    · obtain ⟨v, hv, hv'⟩ := refit_ratio_lower hp he1
      rw [hroot] at hv
      exact hv'.trans (le_csSup hbd hv)
  have hne : (refitRatios η).Nonempty := by
    have h0 : 0 < 2 := by omega
    obtain ⟨v, hv, _⟩ := fam_refit_member 2 h0 (le_refl 2) (k := 0) hη0 he hroot
      (by
        intro q hq
        have r := refit_nonneg (fam 2 h0) hq
        linarith)
    exact ⟨v, hv⟩
  exact ⟨low, csSup_le hne ub⟩

/-- The rational check at n = 16 and η = 1/544 on the explicit instance fam 4:
    j = 1/17 and every refitted rate is at least 7/102. -/
theorem refit_sixteen (h0 : 0 < (4 : ℕ)) :
    Optima (fam 4 h0) (1 / 2) (7 / 8) (9 / 17) (1 / 17) ∧
      ∀ q : ℝ, q ∈ refitRates (fam 4 h0) (7 / 8) (9 / 17) (1 / 544) → 7 / 102 ≤ q := by
  have hm : 2 ≤ (4 : ℕ) := by omega
  have hc : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have ed := dl_eq h0
  have ej := jm_eq h0
  rw [hc] at ed ej
  have d : dl 4 = 1 / 16 := by linarith
  have j : jm 4 = 1 / 17 := by linarith
  have ez : 3 / 4 + 2 * dl 4 = 7 / 8 := by linarith
  have et : (1 + jm 4) / 2 = 9 / 17 := by linarith
  have h := fam_optima 4 h0 hm
  rw [ez, et, j] at h
  refine ⟨h, fun q hq => ?_⟩
  rw [← ez, ← et] at hq
  have k := fam_refit_lower 4 h0 hm hq
  rw [d, j] at k
  linarith

end BinarySlack
/-! Informative free observations. A policy is a kernel: one private lottery over plans for
    every value of a finite free observation, with the same conditional purchase rate at
    every value. Independent draws across observations turn a kernel into one lottery over
    prediction-indexed questions O × S → Bool. The refitting mixture is then feasible for any
    state-dependent law and gives the ceiling (1 + η)² / (4η). When the law is the same in
    every state, the informative model reduces to the private-lottery model above. -/

namespace BinarySlack

/-- A finite free observation whose law may depend on the state. -/
structure FreeLaw (S O : Type) [Fintype O] where
  p : S → O → ℝ
  nonneg : ∀ s o, 0 ≤ p s o
  total : ∀ s, ∑ o, p s o = 1

theorem law_mono {S O : Type} [Fintype O] (W : FreeLaw S O) (s : S) {φ ψ : O → ℝ}
    (h : ∀ o, φ o ≤ ψ o) : ∑ o, W.p s o * φ o ≤ ∑ o, W.p s o * ψ o :=
  Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (h o) (W.nonneg s o))

theorem law_const {S O : Type} [Fintype O] (W : FreeLaw S O) (s : S) (c : ℝ) :
    ∑ o, W.p s o * c = c := by
  rw [← Finset.sum_mul, W.total s, one_mul]

theorem law_comb {S O : Type} [Fintype O] (W : FreeLaw S O) (s : S) (a b : ℝ)
    (φ ψ : O → ℝ) :
    ∑ o, W.p s o * (a * φ o + b * ψ o) =
      a * (∑ o, W.p s o * φ o) + b * (∑ o, W.p s o * ψ o) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun o _ => by linarith only)

theorem law_shift {S O : Type} [Fintype O] (W : FreeLaw S O) (s : S) (c : ℝ) (φ : O → ℝ) :
    ∑ o, W.p s o * (c + φ o) = c + (∑ o, W.p s o * φ o) := by
  have h1 : ∑ o, W.p s o * (c + φ o) =
      (∑ o, W.p s o * c) + (∑ o, W.p s o * φ o) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun o _ => mul_add _ _ _)
  rw [h1, law_const W s c]

theorem law_same {S O : Type} [Fintype O] (W : FreeLaw S O) {s s0 : S}
    (h : ∀ o, W.p s o = W.p s0 o) (φ : O → ℝ) :
    ∑ o, W.p s0 o * φ o = ∑ o, W.p s o * φ o :=
  Finset.sum_congr rfl (fun o _ => by rw [h o])

theorem law_nonempty {S O : Type} [Fintype O] (W : FreeLaw S O) (s : S) : Nonempty O := by
  have h : ∑ o, W.p s o ≠ 0 := by
    rw [W.total s]
    exact one_ne_zero
  obtain ⟨o, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨o⟩

/-- Success in state s of a prediction-dependent family of private lotteries. -/
noncomputable def kernelValue {S A O I : Type} [Fintype O] [Fintype I] (W : FreeLaw S O)
    (M : Problem S A) (K : O → Policy S A I) (s : S) : ℝ :=
  ∑ o, W.p s o * (K o).value M s

/-- The same decision problem with prediction-indexed actions, questions and decoders. -/
def liftProblem {S A : Type} (O : Type) (M : Problem S A) : Problem (O × S) (O → A) :=
  Problem.mk (fun z a => M.acc z.2 (a z.1)) (by
    intro z
    obtain ⟨a, ha⟩ := M.nonempty z.2
    exact ⟨fun _ => a, ha⟩)

/-- Success in state s of one lottery over prediction-indexed plans. -/
noncomputable def coupledValue {S A O I : Type} [Fintype O] [Fintype I] (W : FreeLaw S O)
    (M : Problem S A) (P : Policy (O × S) (O → A) I) (s : S) : ℝ :=
  ∑ o, W.p s o * P.value (liftProblem O M) (o, s)

def infoUnassisted {S A O : Type} [Fintype O] (W : FreeLaw S O) (M : Problem S A) : Set ℝ :=
  setOf (fun v : ℝ => ∃ I : Type, ∃ hI : Fintype I, ∃ K : O → Policy S A I,
    (∀ o, (K o).Unassisted) ∧ ∀ s, v ≤ kernelValue W M K s)

def infoCompulsory {S A O : Type} [Fintype O] (W : FreeLaw S O) (M : Problem S A) : Set ℝ :=
  setOf (fun v : ℝ => ∃ I : Type, ∃ hI : Fintype I, ∃ K : O → Policy S A I,
    (∀ o, (K o).Compulsory) ∧ ∀ s, v ≤ kernelValue W M K s)

/-- Joint design with the same conditional purchase rate q at every observation. -/
def infoJoint {S A O : Type} [Fintype O] (W : FreeLaw S O) (M : Problem S A) (t : ℝ) : Set ℝ :=
  setOf (fun q : ℝ => ∃ I : Type, ∃ hI : Fintype I, ∃ K : O → Policy S A I,
    (∀ o, (K o).cost = q) ∧ ∀ s, t ≤ kernelValue W M K s)

/-- Refitted commitment to one lottery over prediction-indexed questions. -/
def infoRefit {S A O : Type} [Fintype S] [Fintype O] (W : FreeLaw S O) (M : Problem S A)
    (y t η : ℝ) : Set ℝ :=
  setOf (fun q : ℝ => ∃ I : Type, ∃ hI : Fintype I, ∃ J : Type, ∃ hJ : Fintype J,
    ∃ N : Policy (O × S) (O → A) I, ∃ L : Policy (O × S) (O → A) J, N.cost = q ∧
    (∀ s, t ≤ coupledValue W M N s) ∧ L.Compulsory ∧
    (∀ s, y - η ≤ coupledValue W M L s) ∧
    ∀ f : O × S → Bool, N.purchased (fun g => decide (g = f)) ≤
      L.purchased (fun g => decide (g = f)))

structure InfoOptima {S A O : Type} [Fintype O] (W : FreeLaw S O) (M : Problem S A)
    (x y t j : ℝ) : Prop where
  free : IsGreatest (infoUnassisted W M) x
  paid : IsGreatest (infoCompulsory W M) y
  target_gt : x < t
  target_le : t ≤ y
  joint : IsLeast (infoJoint W M t) j

theorem kernel_nonneg {S A O I : Type} [Fintype O] [Fintype I] (W : FreeLaw S O)
    (M : Problem S A) (K : O → Policy S A I) (s : S) : 0 ≤ kernelValue W M K s := by
  have h := law_mono W s (φ := fun _ => (0 : ℝ)) (ψ := fun o => (K o).value M s)
    (fun o => (K o).value_nonneg M s)
  have h2 := law_const W s 0
  exact le_trans (le_of_eq h2.symm) h

theorem coupled_nonneg {S A O I : Type} [Fintype O] [Fintype I] (W : FreeLaw S O)
    (M : Problem S A) (P : Policy (O × S) (O → A) I) (s : S) : 0 ≤ coupledValue W M P s := by
  have h := law_mono W s (φ := fun _ => (0 : ℝ))
    (ψ := fun o => P.value (liftProblem O M) (o, s))
    (fun o => P.value_nonneg (liftProblem O M) (o, s))
  have h2 := law_const W s 0
  exact le_trans (le_of_eq h2.symm) h

theorem coupled_le_one {S A O I : Type} [Fintype O] [Fintype I] (W : FreeLaw S O)
    (M : Problem S A) (P : Policy (O × S) (O → A) I) (s : S) : coupledValue W M P s ≤ 1 := by
  have h := law_mono W s (φ := fun o => P.value (liftProblem O M) (o, s))
    (ψ := fun _ => (1 : ℝ)) (fun o => P.value_le_one (liftProblem O M) (o, s))
  have h2 := law_const W s 1
  exact le_trans h (le_of_eq h2)

theorem coupled_mix {S A O I J : Type} [Fintype O] [Fintype I] [Fintype J] (W : FreeLaw S O)
    (M : Problem S A) (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (P : Policy (O × S) (O → A) I) (Q : Policy (O × S) (O → A) J) (s : S) :
    coupledValue W M (mix a h0 h1 P Q) s =
      a * coupledValue W M P s + (1 - a) * coupledValue W M Q s := by
  have h := law_comb W s a (1 - a) (fun o => P.value (liftProblem O M) (o, s))
    (fun o => Q.value (liftProblem O M) (o, s))
  have e : coupledValue W M (mix a h0 h1 P Q) s =
      ∑ o, W.p s o * (a * P.value (liftProblem O M) (o, s) +
        (1 - a) * Q.value (liftProblem O M) (o, s)) := by
    rw [coupledValue]
    exact Finset.sum_congr rfl (fun o _ => by rw [value_mix])
  rw [e]
  exact h

theorem coupled_eq_kernel {S A O I J : Type} [Fintype O] [Fintype I] [Fintype J]
    (W : FreeLaw S O) (M : Problem S A) (C : Policy (O × S) (O → A) J)
    (K : O → Policy S A I)
    (h : ∀ o s, C.value (liftProblem O M) (o, s) = (K o).value M s) (s : S) :
    coupledValue W M C s = kernelValue W M K s := by
  rw [coupledValue, kernelValue]
  exact Finset.sum_congr rfl (fun o _ => by rw [h o s])

/-! Independent coupling of the conditional question choices. -/

/-- One coordinate of a product of finite probability weights. -/
theorem pi_marginal {O I : Type} [Fintype O] [DecidableEq O] [Fintype I] (u : O → I → ℝ)
    (hu : ∀ k, ∑ i, u k i = 1) (o : O) (φ : I → ℝ) :
    ∑ y : O → I, (∏ k, u k (y k)) * φ (y o) = ∑ i, u o i * φ i := by
  have h1 : ∀ y : O → I, (∏ k, u k (y k)) * φ (y o) =
      ∏ k, (u k (y k) * (if k = o then φ (y k) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib]
    simp
  have h2 : ∏ k, (∑ i, u k i * (if k = o then φ i else 1)) =
      ∑ y : O → I, ∏ k, (u k (y k) * (if k = o then φ (y k) else 1)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h3 : ∏ k, (∑ i, u k i * (if k = o then φ i else 1)) = ∑ i, u o i * φ i := by
    rw [Finset.prod_eq_single o]
    · simp
    · intro k _ hk
      simp [hk, hu k]
    · intro h
      exact absurd (Finset.mem_univ o) h
  exact ((Finset.sum_congr rfl (fun y _ => h1 y)).trans h2.symm).trans h3

/-- Nonnegative measures with a common mass q have a coupling of mass q, including q = 0. -/
theorem branch_coupling {O I : Type} [Fintype O] [DecidableEq O] [Fintype I] (o0 : O)
    (r : O → I → ℝ) (hr : ∀ o i, 0 ≤ r o i) {q : ℝ} (hq : ∀ o, ∑ i, r o i = q) :
    ∃ V : (O → I) → ℝ, (∀ y, 0 ≤ V y) ∧ (∑ y, V y = q) ∧
      ∀ (o : O) (φ : I → ℝ), ∑ y, V y * φ (y o) = ∑ i, r o i * φ i := by
  have hq0 : 0 ≤ q := by
    rw [← hq o0]
    exact Finset.sum_nonneg (fun i _ => hr o0 i)
  by_cases h : q = 0
  · have hz : ∀ o i, r o i = 0 := by
      intro o i
      have h1 : r o i ≤ ∑ k, r o k :=
        Finset.single_le_sum (fun k _ => hr o k) (Finset.mem_univ i)
      have h2 := hq o
      have h3 := hr o i
      linarith
    refine ⟨fun _ => 0, fun _ => le_refl (0 : ℝ), ?_, ?_⟩
    · simp [h]
    · intro o φ
      simp [hz]
  · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h)
    have hu : ∀ k, ∑ i, r k i / q = 1 := by
      intro k
      rw [← Finset.sum_div, hq k]
      exact div_self hqp.ne'
    have hm : ∀ (o : O) (φ : I → ℝ),
        ∑ y : O → I, (q * (∏ k, (r k (y k) / q))) * φ (y o) = ∑ i, r o i * φ i := by
      intro o φ
      have h1 := pi_marginal (fun k i => r k i / q) hu o φ
      have h2 : ∑ y : O → I, (q * (∏ k, (r k (y k) / q))) * φ (y o) =
          q * (∑ y : O → I, (∏ k, (r k (y k) / q)) * φ (y o)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun y _ => mul_assoc _ _ _)
      have h3 : q * (∑ i, r o i / q * φ i) = ∑ i, r o i * φ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← mul_assoc, BinarySlack.mul_div_self' hqp]
      exact h2.trans ((congrArg (fun v => q * v) h1).trans h3)
    refine ⟨fun y => q * (∏ k, (r k (y k) / q)), ?_, ?_, hm⟩
    · intro y
      exact mul_nonneg hq0 (Finset.prod_nonneg (fun k _ => div_nonneg (hr k (y k)) hq0))
    · have h1 := hm o0 (fun _ => 1)
      simp only [mul_one] at h1
      exact h1.trans (hq o0)

noncomputable def pureC {S A O I : Type} [Fintype O] [DecidableEq O] [Fintype I] (b : Bool)
    (K : O → Policy S A I) (V : (O → I) → ℝ) (h0 : ∀ y, 0 ≤ V y) (h1 : ∑ y, V y = 1) :
    Policy (O × S) (O → A) (O → I) :=
  Policy.mk V h0 h1 (fun _ => b) (fun y p => (K p.1).ask (y p.1) p.2)
    (fun y o => (K o).free (y o)) (fun y w o => (K o).decode (y o) w)

theorem coupling_unassisted {S A O I : Type} [Fintype O] [DecidableEq O] [Fintype I] (o0 : O)
    (M : Problem S A) (K : O → Policy S A I) (hK : ∀ o, (K o).Unassisted) :
    ∃ C : Policy (O × S) (O → A) (O → I), C.Unassisted ∧
      ∀ o s, C.value (liftProblem O M) (o, s) = (K o).value M s := by
  obtain ⟨V, h0, h1, hm⟩ := branch_coupling o0 (fun o i => (K o).w i)
    (fun o i => (K o).nonneg i) (fun o => (K o).total)
  have hU : (pureC false K V h0 h1).Unassisted := fun _ => rfl
  refine ⟨pureC false K V h0 h1, hU, ?_⟩
  intro o s
  rw [value_unassisted (liftProblem O M) (pureC false K V h0 h1) hU (o, s),
    value_unassisted M (K o) (hK o) s]
  exact hm o (fun i => M.hit s ((K o).free i))

theorem coupling_compulsory {S A O I : Type} [Fintype O] [DecidableEq O] [Fintype I] (o0 : O)
    (M : Problem S A) (K : O → Policy S A I) (hK : ∀ o, (K o).Compulsory) :
    ∃ C : Policy (O × S) (O → A) (O → I), C.Compulsory ∧
      ∀ o s, C.value (liftProblem O M) (o, s) = (K o).value M s := by
  obtain ⟨V, h0, h1, hm⟩ := branch_coupling o0 (fun o i => (K o).w i)
    (fun o i => (K o).nonneg i) (fun o => (K o).total)
  have hU : (pureC true K V h0 h1).Compulsory := fun _ => rfl
  refine ⟨pureC true K V h0 h1, hU, ?_⟩
  intro o s
  rw [value_compulsory (liftProblem O M) (pureC true K V h0 h1) hU (o, s),
    value_compulsory M (K o) (hK o) s]
  exact hm o (fun i => M.hit s ((K o).decode i ((K o).ask i s)))

/-- Paid and unpaid plans are coupled separately, so one purchase decision is shared by all
    observations. -/
noncomputable def jointC {S A O I : Type} [Fintype O] [DecidableEq O] [Fintype I]
    (K : O → Policy S A I) (V1 V0 : (O → I) → ℝ) (h1 : ∀ y, 0 ≤ V1 y) (h0 : ∀ y, 0 ≤ V0 y)
    (ht : (∑ y, V1 y) + (∑ y, V0 y) = 1) :
    Policy (O × S) (O → A) (Sum (O → I) (O → I)) :=
  Policy.mk (Sum.elim V1 V0)
    (by
      intro z
      rcases z with y | y
      · exact h1 y
      · exact h0 y)
    (by
      show ∑ z : Sum (O → I) (O → I), Sum.elim V1 V0 z = 1
      rw [Fintype.sum_sum_type]
      exact ht)
    (Sum.elim (fun _ => true) (fun _ => false))
    (Sum.elim (fun (y : O → I) (p : O × S) => (K p.1).ask (y p.1) p.2)
      (fun (y : O → I) (p : O × S) => (K p.1).ask (y p.1) p.2))
    (Sum.elim (fun (y : O → I) (o : O) => (K o).free (y o))
      (fun (y : O → I) (o : O) => (K o).free (y o)))
    (Sum.elim (fun (y : O → I) (w : Bool) (o : O) => (K o).decode (y o) w)
      (fun (y : O → I) (w : Bool) (o : O) => (K o).decode (y o) w))

theorem jointC_pw_inl {S A O I : Type} [Fintype O] [DecidableEq O] [Fintype I]
    (K : O → Policy S A I) (V1 V0 : (O → I) → ℝ) (h1 : ∀ y, 0 ≤ V1 y) (h0 : ∀ y, 0 ≤ V0 y)
    (ht : (∑ y, V1 y) + (∑ y, V0 y) = 1) (y : O → I) :
    (jointC K V1 V0 h1 h0 ht).pw (Sum.inl y) = V1 y := by
  have e : (if (true : Bool) = true then V1 y else (0 : ℝ)) = V1 y := by simp
  exact e

theorem jointC_pw_inr {S A O I : Type} [Fintype O] [DecidableEq O] [Fintype I]
    (K : O → Policy S A I) (V1 V0 : (O → I) → ℝ) (h1 : ∀ y, 0 ≤ V1 y) (h0 : ∀ y, 0 ≤ V0 y)
    (ht : (∑ y, V1 y) + (∑ y, V0 y) = 1) (y : O → I) :
    (jointC K V1 V0 h1 h0 ht).pw (Sum.inr y) = 0 := by
  have e : (if (false : Bool) = true then V0 y else (0 : ℝ)) = 0 := by simp
  exact e

theorem jointC_fw_inl {S A O I : Type} [Fintype O] [DecidableEq O] [Fintype I]
    (K : O → Policy S A I) (V1 V0 : (O → I) → ℝ) (h1 : ∀ y, 0 ≤ V1 y) (h0 : ∀ y, 0 ≤ V0 y)
    (ht : (∑ y, V1 y) + (∑ y, V0 y) = 1) (y : O → I) :
    (jointC K V1 V0 h1 h0 ht).fw (Sum.inl y) = 0 := by
  have e : (if (true : Bool) = true then (0 : ℝ) else V1 y) = 0 := by simp
  exact e

theorem jointC_fw_inr {S A O I : Type} [Fintype O] [DecidableEq O] [Fintype I]
    (K : O → Policy S A I) (V1 V0 : (O → I) → ℝ) (h1 : ∀ y, 0 ≤ V1 y) (h0 : ∀ y, 0 ≤ V0 y)
    (ht : (∑ y, V1 y) + (∑ y, V0 y) = 1) (y : O → I) :
    (jointC K V1 V0 h1 h0 ht).fw (Sum.inr y) = V0 y := by
  have e : (if (false : Bool) = true then (0 : ℝ) else V0 y) = V0 y := by simp
  exact e

/-- A kernel with constant conditional purchase rate q is one lottery over prediction-indexed
    plans with purchase probability q and the same conditional success everywhere. -/
theorem kernel_coupling {S A O I : Type} [Fintype O] [DecidableEq O] [Fintype I] (o0 : O)
    (M : Problem S A) (K : O → Policy S A I) {q : ℝ} (hq : ∀ o, (K o).cost = q) :
    ∃ C : Policy (O × S) (O → A) (Sum (O → I) (O → I)), C.cost = q ∧
      ∀ o s, C.value (liftProblem O M) (o, s) = (K o).value M s := by
  have hp : ∀ o, ∑ i, (K o).pw i = q := by
    intro o
    rw [Policy.sum_pw, hq o]
  have hf : ∀ o, ∑ i, (K o).fw i = 1 - q := by
    intro o
    rw [Policy.sum_fw, hq o]
  obtain ⟨V1, a1, b1, m1⟩ := branch_coupling o0 (fun o i => (K o).pw i)
    (fun o i => (K o).pw_nonneg i) hp
  obtain ⟨V0, a0, b0, m0⟩ := branch_coupling o0 (fun o i => (K o).fw i)
    (fun o i => (K o).fw_nonneg i) hf
  have ht : (∑ y, V1 y) + (∑ y, V0 y) = 1 := by
    rw [b1, b0]
    linarith only
  refine ⟨jointC K V1 V0 a1 a0 ht, ?_, ?_⟩
  · rw [← Policy.sum_pw (jointC K V1 V0 a1 a0 ht), Fintype.sum_sum_type]
    simp only [jointC_pw_inl, jointC_pw_inr, Finset.sum_const_zero, add_zero]
    exact b1
  · intro o s
    have hpaid : (jointC K V1 V0 a1 a0 ht).paid (liftProblem O M) (o, s) =
        (K o).paid M s := by
      rw [Policy.paid, Policy.paid, Fintype.sum_sum_type]
      simp only [jointC_pw_inl, jointC_pw_inr, zero_mul, Finset.sum_const_zero, add_zero]
      exact m1 o (fun i => M.hit s ((K o).decode i ((K o).ask i s)))
    have hfree : (jointC K V1 V0 a1 a0 ht).unpaid (liftProblem O M) (o, s) =
        (K o).unpaid M s := by
      rw [Policy.unpaid, Policy.unpaid, Fintype.sum_sum_type]
      simp only [jointC_fw_inl, jointC_fw_inr, zero_mul, Finset.sum_const_zero, zero_add]
      exact m0 o (fun i => M.hit s ((K o).free i))
    rw [Policy.value_split (jointC K V1 V0 a1 a0 ht) (liftProblem O M) (o, s),
      Policy.value_split (K o) M s, hpaid, hfree]

/-! Positivity of the joint purchase rate under an informative law. -/

noncomputable def freeOnly {S A I : Type} [Fintype I] (P : Policy S A I) : Policy S A I :=
  Policy.mk P.w P.nonneg P.total (fun _ => false) P.ask P.free P.decode

theorem fw_le_w {S A I : Type} [Fintype I] (P : Policy S A I) (i : I) : P.fw i ≤ P.w i := by
  by_cases h : P.buy i = true
  · have e : P.fw i = 0 := if_pos h
    exact le_trans (le_of_eq e) (P.nonneg i)
  · have e : P.fw i = P.w i := if_neg h
    exact le_of_eq e

theorem freeOnly_value {S A I : Type} [Fintype I] (M : Problem S A) (P : Policy S A I) (s : S) :
    P.value M s ≤ P.cost + (freeOnly P).value M s := by
  have h1 := P.value_split M s
  have h2 := P.paid_le M s
  have hU : (freeOnly P).Unassisted := fun _ => rfl
  have h3 : P.unpaid M s ≤ (freeOnly P).value M s := by
    rw [value_unassisted M (freeOnly P) hU s]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (fw_le_w P i) (hit_nonneg M s (P.free i)))
  linarith

theorem info_unpaid {S A O I : Type} [Fintype O] [hI : Fintype I] (W : FreeLaw S O)
    (M : Problem S A) (K : O → Policy S A I) {q t : ℝ} (hq : ∀ o, (K o).cost = q)
    (ht : ∀ s, t ≤ kernelValue W M K s) : t - q ∈ infoUnassisted W M := by
  refine ⟨I, hI, fun o => freeOnly (K o), fun o i => rfl, ?_⟩
  intro s
  have h0 : ∀ o, (K o).value M s ≤ q + (freeOnly (K o)).value M s := by
    intro o
    have h := freeOnly_value M (K o) s
    rw [hq o] at h
    exact h
  have h1 : ∑ o, W.p s o * (K o).value M s ≤
      ∑ o, W.p s o * (q + (freeOnly (K o)).value M s) := law_mono W s h0
  have h2 : ∑ o, W.p s o * (q + (freeOnly (K o)).value M s) =
      q + (∑ o, W.p s o * (freeOnly (K o)).value M s) :=
    law_shift W s q (fun o => (freeOnly (K o)).value M s)
  have h3 : t ≤ ∑ o, W.p s o * (K o).value M s := ht s
  show t - q ≤ ∑ o, W.p s o * (freeOnly (K o)).value M s
  linarith

theorem info_pos {S A O : Type} [Fintype O] (W : FreeLaw S O) (M : Problem S A)
    {x y t j : ℝ} (h : InfoOptima W M x y t j) : 0 < j := by
  obtain ⟨I, hI, K, hK, ht⟩ := h.joint.1
  have h1 := h.free.2 (info_unpaid W M K hK ht)
  have h2 := h.target_gt
  linarith

/-! The refitting mixture under an informative law. -/

theorem floor_numeric {x y t σ θ a b c : ℝ} (h1 : t ≤ a) (h2 : x ≤ b) (h3 : y ≤ c)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hσ : σ * (y - x) = t - x) :
    t ≤ θ * a + (1 - θ) * (σ * c + (1 - σ) * b) := by
  have a1 := mul_le_mul_of_nonneg_left h3 hσ0
  have a2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hσ1)
  have h4 : t ≤ σ * c + (1 - σ) * b := by linarith only [a1, a2, hσ]
  have a3 := mul_le_mul_of_nonneg_left h1 hθ0
  have a4 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hθ1)
  linarith only [a3, a4]

theorem commit_numeric {y η b u c : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hu : 0 ≤ u) (hc : y ≤ c)
    (hcap : b * y ≤ η) : y - η ≤ b * u + (1 - b) * c := by
  have h1 := mul_nonneg hb0 hu
  have h2 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hb1)
  linarith only [h1, h2, hcap]

theorem cap_numeric {θ σ j p g r : ℝ} (hr : j * r = p) (hg : 0 ≤ g)
    (hb : (1 - θ) * σ ≤ 1 - θ * j) :
    θ * p + (1 - θ) * (σ * g + (1 - σ) * 0) ≤ θ * j * r + (1 - θ * j) * g := by
  have h := mul_le_mul_of_nonneg_right hb hg
  rw [← hr]
  linarith only [h]

theorem info_refit_feasible {S A O I J H : Type} [Fintype S] [Fintype O] [Fintype I]
    [Fintype J] [Fintype H] (W : FreeLaw S O) (M : Problem S A)
    (P : Policy (O × S) (O → A) I) (F : Policy (O × S) (O → A) J)
    (G : Policy (O × S) (O → A) H) {x y t j σ θ η : ℝ} (hPc : P.cost = j)
    (hPt : ∀ s, t ≤ coupledValue W M P s) (hF : F.Unassisted)
    (hFx : ∀ s, x ≤ coupledValue W M F s) (hG : G.Compulsory)
    (hGy : ∀ s, y ≤ coupledValue W M G s) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hσ : σ * (y - x) = t - x) (hj : 0 < j) (hcap : θ * j * y ≤ η) :
    θ * j + (1 - θ) * σ ∈ infoRefit W M y t η := by
  have hcost : 0 < P.cost := by
    rw [hPc]
    exact hj
  have hj1 : j ≤ 1 := by
    rw [← hPc]
    exact P.cost_le_one
  have k1 := mul_nonneg hθ0 (sub_nonneg.mpr hj1)
  have k2 := mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hσ1)
  have hb0 : 0 ≤ θ * j := mul_nonneg hθ0 hj.le
  have hb1 : θ * j ≤ 1 := by linarith only [k1, hθ1]
  have hbσ : (1 - θ) * σ ≤ 1 - θ * j := by linarith only [k1, k2]
  have c1 : (mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F)).cost = θ * j + (1 - θ) * σ := by
    rw [cost_mix, cost_mix, hPc, compulsory_cost G hG, unassisted_cost F hF]
    linarith only
  have c2 : ∀ s, t ≤ coupledValue W M (mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F)) s := by
    intro s
    rw [coupled_mix, coupled_mix]
    exact floor_numeric (hPt s) (hFx s) (hGy s) hσ0 hσ1 hθ0 hθ1 hσ
  have c3 : (mix (θ * j) hb0 hb1 (P.paidLaw hcost) G).Compulsory := by
    intro z
    rcases z with i | i
    · rfl
    · exact hG i
  have c4 : ∀ s, y - η ≤ coupledValue W M (mix (θ * j) hb0 hb1 (P.paidLaw hcost) G) s := by
    intro s
    rw [coupled_mix]
    exact commit_numeric hb0 hb1 (coupled_nonneg W M (P.paidLaw hcost) s) (hGy s) hcap
  have c5 : ∀ E : (O × S → Bool) → Bool,
      (mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F)).purchased E ≤
        (mix (θ * j) hb0 hb1 (P.paidLaw hcost) G).purchased E := by
    intro E
    rw [purchased_mix, purchased_mix, purchased_mix, unassisted_purchased F hF,
      paidLaw_purchased P hcost, hPc]
    exact cap_numeric (BinarySlack.mul_div_self' hj (P.purchased E)) (G.purchased_nonneg E) hbσ
  exact ⟨Sum I (Sum H J), inferInstance, Sum I H, inferInstance,
    mix θ hθ0 hθ1 P (mix σ hσ0 hσ1 G F), mix (θ * j) hb0 hb1 (P.paidLaw hcost) G,
    c1, c2, c3, c4, fun f => c5 (fun g => decide (g = f))⟩

/-- The choice θ = min(1, η/(j y)) with only the trivial bound σ ≤ 1 on the separate rate. -/
theorem info_numeric {y j σ η : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (hj : 0 < j) (hj1 : j ≤ 1)
    (hσ1 : σ ≤ 1) (hη : 0 < η) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * j * y ≤ η ∧
      4 * η * (θ * j + (1 - θ) * σ) ≤ (1 + η) * (1 + η) * j := by
  by_cases h : j * y ≤ η
  · refine ⟨1, zero_le_one, le_refl 1, ?_, ?_⟩
    · linarith
    · have h1 := mul_nonneg hj.le (mul_self_nonneg (1 - η))
      linarith only [h1]
  · have h' : η < j * y := not_le.mp h
    have hjy : 0 < j * y := mul_pos hj hy0
    obtain ⟨θ, a0, a1, a2⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (j * y) * θ = η :=
      ⟨η / (j * y), div_nonneg hη.le hjy.le, le_trans (div_mono_pos hjy h'.le) (le_of_eq (div_self hjy.ne')),
        BinarySlack.mul_div_self' hjy η⟩
    have k1 := mul_nonneg (mul_nonneg a0 hj.le) (sub_nonneg.mpr hy1)
    have ha : η ≤ θ * j := by linarith only [k1, a2]
    have k2 := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr hσ1)
    have h1 : (1 - θ) * σ ≤ 1 - θ := by linarith only [k2]
    have b1 := mul_le_mul_of_nonneg_left h1 hj.le
    have b2 := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hj1)
    have h2 : j * (θ * j + (1 - θ) * σ) ≤ (1 + η) * j - η := by linarith only [b1, b2]
    have h4 : (0 : ℝ) ≤ 4 * η := by linarith
    have b3 := mul_le_mul_of_nonneg_left h2 h4
    have b4 := mul_self_nonneg ((1 + η) * j - 2 * η)
    refine ⟨θ, a0, a1, ?_, ?_⟩
    · linarith only [a2]
    · refine cancel_pos hj ?_
      linarith only [b3, b4]

theorem ceiling_form {q j η : ℝ} (hη : 0 < η)
    (h : 4 * η * q ≤ (1 + η) * (1 + η) * j) : q ≤ (1 + η) ^ 2 / (4 * η) * j := by
  have h4 : 0 < 4 * η := by linarith
  have h5 : 4 * η * ((1 + η) ^ 2 / (4 * η)) = (1 + η) ^ 2 :=
    BinarySlack.mul_div_self' h4 _
  have h6 : 4 * η * ((1 + η) ^ 2 / (4 * η) * j) = (1 + η) * (1 + η) * j := by
    rw [← mul_assoc, h5, pow_two]
  exact cancel_pos h4 (le_trans h (le_of_eq h6.symm))

/-- The informative-law control. For every state-dependent finite free observation, with
    prediction-dependent questions and constant conditional purchase rates, refitted
    commitment needs at most (1 + η)² / (4η) times the joint purchase rate. -/
theorem info_ceiling {S A O : Type} [Fintype S] [hS : Nonempty S] [Fintype O]
    (W : FreeLaw S O) (M : Problem S A) {x y t j η : ℝ} (h : InfoOptima W M x y t j)
    (hη : 0 < η) :
    ∃ q : ℝ, q ∈ infoRefit W M y t η ∧ q ≤ (1 + η) ^ 2 / (4 * η) * j := by
  have hD : DecidableEq O := Classical.decEq O
  obtain ⟨s0⟩ := hS
  obtain ⟨o0⟩ := law_nonempty W s0
  have hj : 0 < j := info_pos W M h
  obtain ⟨I1, hI1, K1, hK1, hx⟩ := h.free.1
  obtain ⟨I2, hI2, K2, hK2, hy⟩ := h.paid.1
  obtain ⟨I3, hI3, K3, hK3, ht⟩ := h.joint.1
  obtain ⟨F, hF, hFv⟩ := coupling_unassisted o0 M K1 hK1
  obtain ⟨G, hG, hGv⟩ := coupling_compulsory o0 M K2 hK2
  obtain ⟨P, hP, hPv⟩ := kernel_coupling o0 M K3 hK3
  have hFx : ∀ s, x ≤ coupledValue W M F s := by
    intro s
    exact le_trans (hx s) (le_of_eq (coupled_eq_kernel W M F K1 hFv s).symm)
  have hGy : ∀ s, y ≤ coupledValue W M G s := by
    intro s
    exact le_trans (hy s) (le_of_eq (coupled_eq_kernel W M G K2 hGv s).symm)
  have hPt : ∀ s, t ≤ coupledValue W M P s := by
    intro s
    exact le_trans (ht s) (le_of_eq (coupled_eq_kernel W M P K3 hPv s).symm)
  have hy1 : y ≤ 1 := le_trans (hGy s0) (coupled_le_one W M G s0)
  have hj1 : j ≤ 1 := by
    rw [← hP]
    exact P.cost_le_one
  have hx0 : 0 ≤ x := by
    have hm : (0 : ℝ) ∈ infoUnassisted W M :=
      ⟨I1, hI1, K1, hK1, fun s => kernel_nonneg W M K1 s⟩
    exact h.free.2 hm
  have h1 := h.target_gt
  have h2 := h.target_le
  have hy0 : 0 < y := by linarith
  have hA : 0 < y - x := by linarith
  obtain ⟨σ, hσ0, hσ1, hσ⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ σ * (y - x) = t - x :=
    ⟨(t - x) / (y - x), div_nonneg (by linarith) hA.le, le_trans (div_mono_pos hA (by linarith)) (le_of_eq (div_self hA.ne')),
      (mul_comm _ _).trans (BinarySlack.mul_div_self' hA (t - x))⟩
  obtain ⟨θ, hθ0, hθ1, hcap, hnum⟩ := info_numeric hy0 hy1 hj hj1 hσ1 hη
  exact ⟨θ * j + (1 - θ) * σ,
    info_refit_feasible W M P F G hP hPt hF hFx hG hGy hσ0 hσ1 hθ0 hθ1 hσ hj hcap,
    ceiling_form hη hnum⟩

theorem info_refit_nonneg {S A O : Type} [Fintype S] [Fintype O] (W : FreeLaw S O)
    (M : Problem S A) {y t η q : ℝ} (hq : q ∈ infoRefit W M y t η) : 0 ≤ q := by
  obtain ⟨I, hI, J, hJ, N, L, hN, hrest⟩ := hq
  rw [← hN]
  exact N.cost_nonneg

/-- The ceiling for the ratio of the infimal refitted rate to the joint rate. -/
theorem info_ratio {S A O : Type} [Fintype S] [Nonempty S] [Fintype O]
    (W : FreeLaw S O) (M : Problem S A) {x y t j η : ℝ} (h : InfoOptima W M x y t j)
    (hη : 0 < η) : sInf (infoRefit W M y t η) / j ≤ (1 + η) ^ 2 / (4 * η) := by
  obtain ⟨q, hq, hb⟩ := info_ceiling W M h hη
  have hl : BddBelow (infoRefit W M y t η) := ⟨0, fun r hr => info_refit_nonneg W M hr⟩
  exact ratio_of_bound (info_pos W M h) (csInf_le hl hq) hb

/-! Commitment to prediction-indexed questions implies commitment at every observation. -/

theorem and_ite (b c : Bool) (w : ℝ) :
    (if (b && c) then w else 0) = (if b then w else 0) * (if c then (1 : ℝ) else 0) := by
  cases b
  · simp
  · cases c
    · simp
    · simp

theorem ind_nonneg (c : Bool) : 0 ≤ (if c then (1 : ℝ) else 0) := by
  cases c
  · simp
  · simp

theorem purchased_sum {S A I : Type} [Fintype I] (P : Policy S A I) (E : (S → Bool) → Bool) :
    P.purchased E = ∑ i, P.pw i * (if E (P.ask i) then (1 : ℝ) else 0) := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact and_ite (P.buy i) (E (P.ask i)) (P.w i)

/-- Questionwise caps extend to every event of questions. -/
theorem cap_events {S A I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (N : Policy S A I) (L : Policy S A J)
    (hcap : ∀ f : S → Bool, N.purchased (fun g => decide (g = f)) ≤
      L.purchased (fun g => decide (g = f)))
    (E : (S → Bool) → Bool) : N.purchased E ≤ L.purchased E := by
  have h := regroup_le N L hcap (fun g => if E g then (1 : ℝ) else 0)
    (fun f => ind_nonneg (E f))
  rw [purchased_sum N E, purchased_sum L E]
  exact h

/-- The conditional policy at observation o. -/
noncomputable def slice {S A O I : Type} [Fintype I] (P : Policy (O × S) (O → A) I) (o : O) :
    Policy S A I :=
  Policy.mk P.w P.nonneg P.total P.buy (fun i s => P.ask i (o, s)) (fun i => P.free i o)
    (fun i b => P.decode i b o)

theorem slice_value {S A O I : Type} [Fintype I] (M : Problem S A)
    (P : Policy (O × S) (O → A) I) (o : O) (s : S) :
    (slice P o).value M s = P.value (liftProblem O M) (o, s) := by
  have h1 : (slice P o).unpaid M s = P.unpaid (liftProblem O M) (o, s) := rfl
  have h2 : (slice P o).paid M s = P.paid (liftProblem O M) (o, s) := rfl
  rw [Policy.value_split (slice P o) M s, Policy.value_split P (liftProblem O M) (o, s), h1, h2]

/-- Every feasible coupled rate is a constant conditional purchase rate, and the question caps
    hold at every observation. -/
theorem info_refit_slice {S A O : Type} [Fintype S] [Fintype O] (W : FreeLaw S O)
    (M : Problem S A) {y t η q : ℝ} (hq : q ∈ infoRefit W M y t η) :
    ∃ I : Type, ∃ hI : Fintype I, ∃ J : Type, ∃ hJ : Fintype J,
      ∃ N : O → Policy S A I, ∃ L : O → Policy S A J, (∀ o, (N o).cost = q) ∧
      (∀ s, t ≤ kernelValue W M N s) ∧ (∀ o, (L o).Compulsory) ∧
      (∀ s, y - η ≤ kernelValue W M L s) ∧
      ∀ (o : O) (E : (S → Bool) → Bool), (N o).purchased E ≤ (L o).purchased E := by
  obtain ⟨I, hI, J, hJ, N, L, hc, ht, hL, hy, hcap⟩ := hq
  have hN : ∀ s, coupledValue W M N s = kernelValue W M (slice N) s := fun s =>
    coupled_eq_kernel W M N (slice N) (fun o s => (slice_value M N o s).symm) s
  have hL' : ∀ s, coupledValue W M L s = kernelValue W M (slice L) s := fun s =>
    coupled_eq_kernel W M L (slice L) (fun o s => (slice_value M L o s).symm) s
  refine ⟨I, hI, J, hJ, slice N, slice L, fun o => hc, ?_, fun o i => hL i, ?_, ?_⟩
  · intro s
    exact le_trans (ht s) (le_of_eq (hN s))
  · intro s
    exact le_trans (hy s) (le_of_eq (hL' s))
  · intro o E
    exact cap_events N L hcap (fun g => E (fun s => g (o, s)))

/-! Identical free laws carry no information beyond private randomness. -/

theorem sum_flat {O I : Type} [Fintype O] [Fintype I] (r : O → ℝ) (g : O × I → ℝ)
    (u : O → I → ℝ) (h : ∀ o i, g (o, i) = r o * u o i) :
    ∑ z, g z = ∑ o, r o * (∑ i, u o i) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => h o i)

theorem scale_ite (c : Bool) (a b : ℝ) :
    (if c then a * b else 0) = a * (if c then b else 0) := by
  cases c
  · simp
  · simp

theorem scale_ite_free (c : Bool) (a b : ℝ) :
    (if c then 0 else a * b) = a * (if c then 0 else b) := by
  cases c
  · simp
  · simp

/-- Draw the observation privately and then follow its conditional lottery. -/
noncomputable def flatten {S A O I : Type} [Fintype O] [Fintype I] (r : O → ℝ)
    (h0 : ∀ o, 0 ≤ r o) (h1 : ∑ o, r o = 1) (K : O → Policy S A I) : Policy S A (O × I) :=
  Policy.mk (fun z => r z.1 * (K z.1).w z.2)
    (fun z => mul_nonneg (h0 z.1) ((K z.1).nonneg z.2))
    (by
      show ∑ z : O × I, r z.1 * (K z.1).w z.2 = 1
      have e := sum_flat r (fun z : O × I => r z.1 * (K z.1).w z.2)
        (fun o i => (K o).w i) (fun o i => rfl)
      have e2 : ∑ o, r o * (∑ i, (K o).w i) = ∑ o, r o :=
        Finset.sum_congr rfl (fun o _ => by rw [(K o).total, mul_one])
      exact e.trans (e2.trans h1))
    (fun z => (K z.1).buy z.2) (fun z => (K z.1).ask z.2) (fun z => (K z.1).free z.2)
    (fun z => (K z.1).decode z.2)

theorem flatten_cost {S A O I : Type} [Fintype O] [Fintype I] (r : O → ℝ)
    (h0 : ∀ o, 0 ≤ r o) (h1 : ∑ o, r o = 1) (K : O → Policy S A I) :
    (flatten r h0 h1 K).cost = ∑ o, r o * (K o).cost := by
  have e := sum_flat r (fun z => (flatten r h0 h1 K).pw z) (fun o i => (K o).pw i)
    (fun o i => scale_ite ((K o).buy i) (r o) ((K o).w i))
  have e3 : ∑ o, r o * (∑ i, (K o).pw i) = ∑ o, r o * (K o).cost :=
    Finset.sum_congr rfl (fun o _ => by rw [Policy.sum_pw])
  exact (Policy.sum_pw (flatten r h0 h1 K)).symm.trans (e.trans e3)

theorem flatten_unpaid {S A O I : Type} [Fintype O] [Fintype I] (r : O → ℝ)
    (h0 : ∀ o, 0 ≤ r o) (h1 : ∑ o, r o = 1) (K : O → Policy S A I) (M : Problem S A) (s : S) :
    (flatten r h0 h1 K).unpaid M s = ∑ o, r o * (K o).unpaid M s := by
  refine sum_flat r
    (fun z => (flatten r h0 h1 K).fw z * M.hit s ((flatten r h0 h1 K).free z))
    (fun o i => (K o).fw i * M.hit s ((K o).free i)) ?_
  intro o i
  have e : (flatten r h0 h1 K).fw (o, i) = r o * (K o).fw i :=
    scale_ite_free ((K o).buy i) (r o) ((K o).w i)
  show (flatten r h0 h1 K).fw (o, i) * M.hit s ((K o).free i) =
    r o * ((K o).fw i * M.hit s ((K o).free i))
  rw [e, mul_assoc]

theorem flatten_paid {S A O I : Type} [Fintype O] [Fintype I] (r : O → ℝ)
    (h0 : ∀ o, 0 ≤ r o) (h1 : ∑ o, r o = 1) (K : O → Policy S A I) (M : Problem S A) (s : S) :
    (flatten r h0 h1 K).paid M s = ∑ o, r o * (K o).paid M s := by
  refine sum_flat r
    (fun z => (flatten r h0 h1 K).pw z *
      M.hit s ((flatten r h0 h1 K).decode z ((flatten r h0 h1 K).ask z s)))
    (fun o i => (K o).pw i * M.hit s ((K o).decode i ((K o).ask i s))) ?_
  intro o i
  have e : (flatten r h0 h1 K).pw (o, i) = r o * (K o).pw i :=
    scale_ite ((K o).buy i) (r o) ((K o).w i)
  show (flatten r h0 h1 K).pw (o, i) * M.hit s ((K o).decode i ((K o).ask i s)) =
    r o * ((K o).pw i * M.hit s ((K o).decode i ((K o).ask i s)))
  rw [e, mul_assoc]

theorem flatten_value {S A O I : Type} [Fintype O] [Fintype I] (r : O → ℝ)
    (h0 : ∀ o, 0 ≤ r o) (h1 : ∑ o, r o = 1) (K : O → Policy S A I) (M : Problem S A) (s : S) :
    (flatten r h0 h1 K).value M s = ∑ o, r o * (K o).value M s := by
  rw [Policy.value_split (flatten r h0 h1 K) M s, flatten_unpaid, flatten_paid,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun o _ => by rw [Policy.value_split (K o) M s, mul_add])

theorem flatten_purchased {S A O I : Type} [Fintype O] [Fintype I] (r : O → ℝ)
    (h0 : ∀ o, 0 ≤ r o) (h1 : ∑ o, r o = 1) (K : O → Policy S A I)
    (E : (S → Bool) → Bool) :
    (flatten r h0 h1 K).purchased E = ∑ o, r o * (K o).purchased E := by
  refine sum_flat r
    (fun z => if ((flatten r h0 h1 K).buy z && E ((flatten r h0 h1 K).ask z)) then
      (flatten r h0 h1 K).w z else 0)
    (fun o i => if ((K o).buy i && E ((K o).ask i)) then (K o).w i else 0) ?_
  intro o i
  exact scale_ite ((K o).buy i && E ((K o).ask i)) (r o) ((K o).w i)

theorem flatten_law {S A O I : Type} [Fintype O] [Fintype I] (W : FreeLaw S O) (s0 : S)
    (hW : ∀ s o, W.p s o = W.p s0 o) (M : Problem S A) (K : O → Policy S A I) (s : S) :
    (flatten (W.p s0) (W.nonneg s0) (W.total s0) K).value M s = kernelValue W M K s :=
  (flatten_value (W.p s0) (W.nonneg s0) (W.total s0) K M s).trans
    (law_same W (hW s) (fun o => (K o).value M s))

theorem flatten_const_cost {S A O I : Type} [Fintype O] [Fintype I] (W : FreeLaw S O) (s0 : S)
    (K : O → Policy S A I) {q : ℝ} (hK : ∀ o, (K o).cost = q) :
    (flatten (W.p s0) (W.nonneg s0) (W.total s0) K).cost = q := by
  have e := flatten_cost (W.p s0) (W.nonneg s0) (W.total s0) K
  have e2 : ∑ o, W.p s0 o * (K o).cost = ∑ o, W.p s0 o * q :=
    Finset.sum_congr rfl (fun o _ => by rw [hK o])
  exact e.trans (e2.trans (law_const W s0 q))

/-- Under identical free laws every observation-dependent policy, even with varying purchase
    rates, is a private lottery with the same cost, branch contributions and question masses. -/
theorem identical_reduction {S A O I : Type} [Fintype O] [Fintype I] (W : FreeLaw S O) (s0 : S)
    (hW : ∀ s o, W.p s o = W.p s0 o) (M : Problem S A) (K : O → Policy S A I) :
    ∃ P : Policy S A (O × I), P.cost = ∑ o, W.p s0 o * (K o).cost ∧
      (∀ s, P.value M s = kernelValue W M K s) ∧
      (∀ s, P.unpaid M s = ∑ o, W.p s o * (K o).unpaid M s) ∧
      (∀ s, P.paid M s = ∑ o, W.p s o * (K o).paid M s) ∧
      ∀ E : (S → Bool) → Bool, P.purchased E = ∑ o, W.p s0 o * (K o).purchased E :=
  ⟨flatten (W.p s0) (W.nonneg s0) (W.total s0) K,
    flatten_cost (W.p s0) (W.nonneg s0) (W.total s0) K,
    fun s => flatten_law W s0 hW M K s,
    fun s => (flatten_unpaid (W.p s0) (W.nonneg s0) (W.total s0) K M s).trans
      (law_same W (hW s) (fun o => (K o).unpaid M s)),
    fun s => (flatten_paid (W.p s0) (W.nonneg s0) (W.total s0) K M s).trans
      (law_same W (hW s) (fun o => (K o).paid M s)),
    fun E => flatten_purchased (W.p s0) (W.nonneg s0) (W.total s0) K E⟩

theorem identical_unassisted {S A O : Type} [hS : Nonempty S] [Fintype O] (W : FreeLaw S O)
    (hW : ∀ s s' o, W.p s o = W.p s' o) (M : Problem S A) :
    infoUnassisted W M = unassistedFloors M := by
  obtain ⟨s0⟩ := hS
  refine Set.ext (fun v => Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨I, hI, K, hK, hv⟩ := h
    refine ⟨O × I, inferInstance, flatten (W.p s0) (W.nonneg s0) (W.total s0) K,
      fun z => hK z.1 z.2, ?_⟩
    intro s
    exact le_trans (hv s) (le_of_eq (flatten_law W s0 (fun s o => hW s s0 o) M K s).symm)
  · obtain ⟨I, hI, P, hP, hv⟩ := h
    refine ⟨I, hI, fun _ => P, fun _ => hP, ?_⟩
    intro s
    exact le_trans (hv s) (le_of_eq (law_const W s (P.value M s)).symm)

theorem identical_compulsory {S A O : Type} [hS : Nonempty S] [Fintype O] (W : FreeLaw S O)
    (hW : ∀ s s' o, W.p s o = W.p s' o) (M : Problem S A) :
    infoCompulsory W M = compulsoryFloors M := by
  obtain ⟨s0⟩ := hS
  refine Set.ext (fun v => Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨I, hI, K, hK, hv⟩ := h
    refine ⟨O × I, inferInstance, flatten (W.p s0) (W.nonneg s0) (W.total s0) K,
      fun z => hK z.1 z.2, ?_⟩
    intro s
    exact le_trans (hv s) (le_of_eq (flatten_law W s0 (fun s o => hW s s0 o) M K s).symm)
  · obtain ⟨I, hI, P, hP, hv⟩ := h
    refine ⟨I, hI, fun _ => P, fun _ => hP, ?_⟩
    intro s
    exact le_trans (hv s) (le_of_eq (law_const W s (P.value M s)).symm)

theorem identical_joint {S A O : Type} [hS : Nonempty S] [Fintype O] (W : FreeLaw S O)
    (hW : ∀ s s' o, W.p s o = W.p s' o) (M : Problem S A) (t : ℝ) :
    infoJoint W M t = jointRates M t := by
  obtain ⟨s0⟩ := hS
  refine Set.ext (fun q => Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨I, hI, K, hK, hv⟩ := h
    refine ⟨O × I, inferInstance, flatten (W.p s0) (W.nonneg s0) (W.total s0) K,
      flatten_const_cost W s0 K hK, ?_⟩
    intro s
    exact le_trans (hv s) (le_of_eq (flatten_law W s0 (fun s o => hW s s0 o) M K s).symm)
  · obtain ⟨I, hI, P, hP, hv⟩ := h
    refine ⟨I, hI, fun _ => P, fun _ => hP, ?_⟩
    intro s
    exact le_trans (hv s) (le_of_eq (law_const W s (P.value M s)).symm)

/-- Identical free laws give exactly the optima of the private-lottery model. -/
theorem identical_optima {S A O : Type} [Nonempty S] [Fintype O] (W : FreeLaw S O)
    (hW : ∀ s s' o, W.p s o = W.p s' o) (M : Problem S A) (x y t j : ℝ) :
    InfoOptima W M x y t j ↔ Optima M x y t j := by
  have e1 := identical_unassisted W hW M
  have e2 := identical_compulsory W hW M
  have e3 := identical_joint W hW M t
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · have a1 := h.free
    have a2 := h.paid
    have a3 := h.joint
    rw [e1] at a1
    rw [e2] at a2
    rw [e3] at a3
    exact Optima.mk a1 a2 h.target_gt h.target_le a3
  · have a1 := h.free
    have a2 := h.paid
    have a3 := h.joint
    rw [← e1] at a1
    rw [← e2] at a2
    rw [← e3] at a3
    exact InfoOptima.mk a1 a2 h.target_gt h.target_le a3

/-- Ignore the observation. -/
noncomputable def spread {S A I : Type} (O : Type) [Fintype I] (P : Policy S A I) :
    Policy (O × S) (O → A) I :=
  Policy.mk P.w P.nonneg P.total P.buy (fun i p => P.ask i p.2) (fun i _ => P.free i)
    (fun i b _ => P.decode i b)

theorem spread_value {S A O I : Type} [Fintype O] [Fintype I] (W : FreeLaw S O)
    (M : Problem S A) (P : Policy S A I) (s : S) :
    coupledValue W M (spread O P) s = P.value M s := by
  have h : ∀ o, (spread O P).value (liftProblem O M) (o, s) = P.value M s := by
    intro o
    have h1 : (spread O P).unpaid (liftProblem O M) (o, s) = P.unpaid M s := rfl
    have h2 : (spread O P).paid (liftProblem O M) (o, s) = P.paid M s := rfl
    rw [Policy.value_split (spread O P) (liftProblem O M) (o, s), Policy.value_split P M s,
      h1, h2]
  have h3 : coupledValue W M (spread O P) s = ∑ o, W.p s o * P.value M s := by
    rw [coupledValue]
    exact Finset.sum_congr rfl (fun o _ => by rw [h o])
  exact h3.trans (law_const W s (P.value M s))

/-- Identical free laws also give exactly the refitted rates of the private-lottery model. -/
theorem identical_refit {S A O : Type} [Fintype S] [hS : Nonempty S] [Fintype O]
    (W : FreeLaw S O) (hW : ∀ s s' o, W.p s o = W.p s' o) (M : Problem S A) (y t η : ℝ) :
    infoRefit W M y t η = refitRates M y t η := by
  obtain ⟨s0⟩ := hS
  refine Set.ext (fun q => Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨I, hI, J, hJ, N, L, hc, ht, hL, hy, hcap⟩ := info_refit_slice W M h
    refine ⟨O × I, inferInstance, O × J, inferInstance,
      flatten (W.p s0) (W.nonneg s0) (W.total s0) N,
      flatten (W.p s0) (W.nonneg s0) (W.total s0) L,
      flatten_const_cost W s0 N hc, ?_, fun z => hL z.1 z.2, ?_, ?_⟩
    · intro s
      exact le_trans (ht s) (le_of_eq (flatten_law W s0 (fun s o => hW s s0 o) M N s).symm)
    · intro s
      exact le_trans (hy s) (le_of_eq (flatten_law W s0 (fun s o => hW s s0 o) M L s).symm)
    · intro f
      have a := flatten_purchased (W.p s0) (W.nonneg s0) (W.total s0) N
        (fun g => decide (g = f))
      have b := flatten_purchased (W.p s0) (W.nonneg s0) (W.total s0) L
        (fun g => decide (g = f))
      have c := law_mono W s0 (φ := fun o => (N o).purchased (fun g => decide (g = f)))
        (ψ := fun o => (L o).purchased (fun g => decide (g = f)))
        (fun o => hcap o (fun g => decide (g = f)))
      exact le_trans (le_of_eq a) (le_trans c (le_of_eq b.symm))
  · obtain ⟨I, hI, J, hJ, N, L, hc, ht, hL, hy, hcap⟩ := h
    refine ⟨I, hI, J, hJ, spread O N, spread O L, hc, ?_, hL, ?_, ?_⟩
    · intro s
      exact le_trans (ht s) (le_of_eq (spread_value W M N s).symm)
    · intro s
      exact le_trans (hy s) (le_of_eq (spread_value W M L s).symm)
    · intro f
      exact cap_events N L hcap (fun g => decide ((fun p : O × S => g p.2) = f))

end BinarySlack
