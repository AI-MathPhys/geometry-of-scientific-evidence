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

/- Constant-rate review with unique labels and a noiseless bit.
   A rule is a stochastic kernel from the free observation to deterministic plans,
   so private randomness and dependence on the observation are both allowed.
   No indexed prior theorem is used. -/
namespace PriceCeiling

variable {H M K A : Type}

/-- A deterministic binary question together with its decoder. -/
abbrev Bit (H : Type) := (H → Bool) × (Bool → H)

def IsRule [Fintype K] (R : M → K → ℝ) : Prop :=
  (∀ m k, 0 ≤ R m k) ∧ ∀ m, ∑ k, R m k = 1

noncomputable def freeHit [DecidableEq H] (a h : H) : ℝ := if a = h then 1 else 0

noncomputable def bitHit [DecidableEq H] (b : Bit H) (h : H) : ℝ :=
  if b.2 (b.1 h) = h then 1 else 0

/-- Conditional success probability at observation m when the label is h. -/
noncomputable def inc [Fintype K] (hit : K → H → ℝ) (R : M → K → ℝ) (m : M) (h : H) : ℝ :=
  ∑ k, R m k * hit k h

/-- Success probability in state h with free law P h. -/
noncomputable def win [Fintype M] [Fintype K] (P : H → M → ℝ) (hit : K → H → ℝ)
    (R : M → K → ℝ) (h : H) : ℝ :=
  ∑ m, P h m * inc hit R m h

/-- v is the attained standalone minimax value. -/
def IsValue [Fintype M] [Fintype K] (P : H → M → ℝ) (hit : K → H → ℝ) (v : ℝ) : Prop :=
  (∃ R : M → K → ℝ, IsRule R ∧ ∀ h, v ≤ win P hit R h) ∧
  ∀ (R : M → K → ℝ) (u : ℝ), IsRule R → (∀ h, u ≤ win P hit R h) → u ≤ v

def Feasible [Fintype H] [DecidableEq H] [Fintype M] (P : H → M → ℝ) (t q : ℝ)
    (U : M → H → ℝ) (V : M → Bit H → ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ ∀ h, t ≤ (1 - q) * win P freeHit U h + q * win P bitHit V h

/-- j is the least purchase probability over all pairs of rules. -/
def IsJoint [Fintype H] [DecidableEq H] [Fintype M] (P : H → M → ℝ) (t j : ℝ) : Prop :=
  (∃ (U : M → H → ℝ) (V : M → Bit H → ℝ), IsRule U ∧ IsRule V ∧ Feasible P t j U V) ∧
  ∀ (U : M → H → ℝ) (V : M → Bit H → ℝ) (q : ℝ),
    IsRule U → IsRule V → Feasible P t q U V → j ≤ q

/-- s is the least purchase probability when both rules attain their standalone
    values x and y, with favorable tie breaking. -/
def IsSeparate [Fintype H] [DecidableEq H] [Fintype M] (P : H → M → ℝ)
    (x y t s : ℝ) : Prop :=
  (∃ (U : M → H → ℝ) (V : M → Bit H → ℝ), IsRule U ∧ IsRule V ∧
    (∀ h, x ≤ win P freeHit U h) ∧ (∀ h, y ≤ win P bitHit V h) ∧ Feasible P t s U V) ∧
  ∀ (U : M → H → ℝ) (V : M → Bit H → ℝ) (q : ℝ), IsRule U → IsRule V →
    (∀ h, x ≤ win P freeHit U h) → (∀ h, y ≤ win P bitHit V h) →
    Feasible P t q U V → s ≤ q

noncomputable def tv [Fintype M] (p q : M → ℝ) : ℝ := (∑ m, abs (p m - q m)) / 2

/- ### Plans -/

/- Local forms of two conditional lemmas whose library names are changing. -/
theorem if_pos {c : Prop} {_ : Decidable c} (hc : c) {α : Type} {t e : α} :
    (if c then t else e) = t := by
  simp [hc]

theorem if_neg {c : Prop} {_ : Decidable c} (hc : ¬c) {α : Type} {t e : α} :
    (if c then t else e) = e := by
  simp [hc]

/-- A lower bound for both branches bounds a conditional from below. -/
theorem ite_lower {p : Prop} [Decidable p] {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ if p then a else b := by
  by_cases h : p
  · rw [if_pos h]
    exact ha
  · rw [if_neg h]
    exact hb

/-- An upper bound for both branches bounds a conditional from above. -/
theorem ite_upper {p : Prop} [Decidable p] {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    (if p then a else b) ≤ c := by
  by_cases h : p
  · rw [if_pos h]
    exact ha
  · rw [if_neg h]
    exact hb

/- Cancellation over the reals, stated locally so that the argument order used
   below does not depend on the library version. -/
theorem le_of_mul_le_mul_right {a b c : ℝ} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  refine not_lt.mp (fun k => ?_)
  have p := mul_pos (sub_pos.mpr k) hc
  linarith

theorem le_of_mul_le_mul_left {a b c : ℝ} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  refine not_lt.mp (fun k => ?_)
  have p := mul_pos hc (sub_pos.mpr k)
  linarith

theorem lt_of_mul_lt_mul_right {a b c : ℝ} (h : a * c < b * c) (hc : 0 ≤ c) : a < b := by
  refine not_le.mp (fun k => ?_)
  have p := mul_nonneg (sub_nonneg.mpr k) hc
  linarith

theorem freeHit_nonneg [DecidableEq H] (a h : H) : 0 ≤ freeHit a h := by
  unfold freeHit
  exact ite_lower zero_le_one le_rfl

theorem freeHit_le_one [DecidableEq H] (a h : H) : freeHit a h ≤ 1 := by
  unfold freeHit
  exact ite_upper le_rfl zero_le_one

theorem bitHit_nonneg [DecidableEq H] (b : Bit H) (h : H) : 0 ≤ bitHit b h := by
  unfold bitHit
  exact ite_lower zero_le_one le_rfl

theorem bitHit_le_one [DecidableEq H] (b : Bit H) (h : H) : bitHit b h ≤ 1 := by
  unfold bitHit
  exact ite_upper le_rfl zero_le_one

/-- The bit that realizes a two-element list. -/
def pairBit [DecidableEq H] (a b : H) : Bit H :=
  (fun h => decide (h = a), fun c => if c then a else b)

theorem pairBit_hit [DecidableEq H] (a b h : H) :
    bitHit (pairBit a b) h = if h = a ∨ h = b then 1 else 0 := by
  unfold bitHit pairBit
  by_cases ha : h = a
  · simp [ha]
  · by_cases hb : h = b
    · subst hb
      simp [ha]
    · have hb' : ¬ b = h := fun e => hb e.symm
      simp [ha, hb, hb']

theorem pairBit_add [DecidableEq H] {a b : H} (hab : a ≠ b) (h : H) :
    bitHit (pairBit a b) h = freeHit a h + freeHit b h := by
  rw [pairBit_hit]
  unfold freeHit
  by_cases ha : h = a
  · subst ha
    simp [Ne.symm hab]
  · have ha' : ¬ a = h := fun e => ha e.symm
    by_cases hb : h = b
    · subst hb
      simp [ha']
    · have hb' : ¬ b = h := fun e => hb e.symm
      simp [ha, hb, ha', hb']

/-- One noiseless bit never covers more than its two decoded labels. -/
theorem bit_le [DecidableEq H] (b : Bit H) (h : H) :
    bitHit b h ≤ freeHit (b.2 true) h + freeHit (b.2 false) h := by
  have n1 := freeHit_nonneg (b.2 true) h
  have n2 := freeHit_nonneg (b.2 false) h
  by_cases c : b.1 h = true
  · have e : bitHit b h = freeHit (b.2 true) h := by
      unfold bitHit freeHit
      rw [c]
    linarith
  · have c' : b.1 h = false := by simpa using c
    have e : bitHit b h = freeHit (b.2 false) h := by
      unfold bitHit freeHit
      rw [c']
    linarith

theorem freeHit_perm [DecidableEq H] (π : Equiv.Perm H) (a h : H) :
    freeHit (π a) h = freeHit a (π.symm h) := by
  unfold freeHit
  by_cases e : π a = h
  · have e' : a = π.symm h := by rw [← e, Equiv.symm_apply_apply]
    rw [if_pos e, if_pos e']
  · have e' : ¬ a = π.symm h := fun k => e (by rw [k, Equiv.apply_symm_apply])
    rw [if_neg e, if_neg e']

theorem perm_hit [DecidableEq H] (π : Equiv.Perm H) (b : Bit H) (h : H) :
    bitHit b (π.symm h) ≤ bitHit (pairBit (π (b.2 true)) (π (b.2 false))) h := by
  rw [pairBit_hit]
  by_cases e : b.2 (b.1 (π.symm h)) = π.symm h
  · have e' : h = π (b.2 (b.1 (π.symm h))) := by rw [e, Equiv.apply_symm_apply]
    have hh : h = π (b.2 true) ∨ h = π (b.2 false) := by
      by_cases c : b.1 (π.symm h) = true
      · left
        rw [c] at e'
        exact e'
      · have c' : b.1 (π.symm h) = false := by simpa using c
        right
        rw [c'] at e'
        exact e'
    rw [if_pos hh]
    exact bitHit_le_one _ _
  · unfold bitHit
    rw [if_neg e]
    exact ite_lower zero_le_one le_rfl

/- ### Relabelling and mixing rules -/

noncomputable def push [Fintype A] [DecidableEq K] (R : M → A → ℝ) (f : A → K) (m : M) (k : K) : ℝ :=
  ∑ a, if f a = k then R m a else 0

theorem sum_push [Fintype A] [Fintype K] [DecidableEq K] (R : M → A → ℝ) (f : A → K)
    (g : K → ℝ) (m : M) : ∑ k, push R f m k * g k = ∑ a, R m a * g (f a) := by
  unfold push
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro k _ hk
    rw [if_neg (Ne.symm hk), zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ _) hk

theorem push_rule [Fintype A] [Fintype K] [DecidableEq K] {R : M → A → ℝ}
    (hR : IsRule R) (f : A → K) : IsRule (push R f) := by
  constructor
  · intro m k
    unfold push
    apply Finset.sum_nonneg
    intro a _
    exact ite_lower (hR.1 m a) le_rfl
  · intro m
    have h := sum_push R f (fun _ => (1 : ℝ)) m
    simp only [mul_one] at h
    rw [h]
    exact hR.2 m

theorem inc_push [Fintype A] [Fintype K] [DecidableEq K] (hit : K → H → ℝ)
    (R : M → A → ℝ) (f : A → K) (m : M) (h : H) :
    inc hit (push R f) m h = ∑ a, R m a * hit (f a) h :=
  sum_push R f (fun k => hit k h) m

theorem win_push [Fintype M] [Fintype A] [Fintype K] [DecidableEq K] (P : H → M → ℝ)
    (hit : K → H → ℝ) (R : M → A → ℝ) (f : A → K) (h : H) :
    win P hit (push R f) h = ∑ m, P h m * ∑ a, R m a * hit (f a) h := by
  unfold win
  apply Finset.sum_congr rfl
  intro m _
  rw [inc_push]

noncomputable def mix (a b c : ℝ) (R S T : M → K → ℝ) (m : M) (k : K) : ℝ :=
  a * R m k + b * S m k + c * T m k

theorem mix_rule [Fintype K] {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a + b + c = 1) {R S T : M → K → ℝ} (hR : IsRule R) (hS : IsRule S)
    (hT : IsRule T) : IsRule (mix a b c R S T) := by
  constructor
  · intro m k
    unfold mix
    have p1 := mul_nonneg ha (hR.1 m k)
    have p2 := mul_nonneg hb (hS.1 m k)
    have p3 := mul_nonneg hc (hT.1 m k)
    linarith
  · intro m
    unfold mix
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hR.2 m, hS.2 m, hT.2 m]
    linarith

theorem inc_mix [Fintype K] (hit : K → H → ℝ) (a b c : ℝ) (R S T : M → K → ℝ)
    (m : M) (h : H) : inc hit (mix a b c R S T) m h =
      a * inc hit R m h + b * inc hit S m h + c * inc hit T m h := by
  unfold inc mix
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  linarith

theorem win_mix [Fintype M] [Fintype K] (P : H → M → ℝ) (hit : K → H → ℝ) (a b c : ℝ)
    (R S T : M → K → ℝ) (h : H) : win P hit (mix a b c R S T) h =
      a * win P hit R h + b * win P hit S h + c * win P hit T h := by
  unfold win
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [inc_mix]
  linarith

theorem inc_bounds [Fintype K] {hit : K → H → ℝ} {R : M → K → ℝ} (hR : IsRule R)
    (h0 : ∀ k h, 0 ≤ hit k h) (h1 : ∀ k h, hit k h ≤ 1) (m : M) (h : H) :
    0 ≤ inc hit R m h ∧ inc hit R m h ≤ 1 := by
  unfold inc
  constructor
  · exact Finset.sum_nonneg (fun k _ => mul_nonneg (hR.1 m k) (h0 k h))
  · have hstep : ∑ k, R m k * hit k h ≤ ∑ k, R m k := by
      apply Finset.sum_le_sum
      intro k _
      exact le_trans (mul_le_mul_of_nonneg_left (h1 k h) (hR.1 m k)) (le_of_eq (mul_one _))
    exact le_trans hstep (le_of_eq (hR.2 m))

theorem sum_mix [Fintype M] (p F G : M → ℝ) (a b : ℝ) :
    ∑ m, p m * (a * F m + b * G m) =
      a * ∑ m, p m * F m + b * ∑ m, p m * G m := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  linarith

/- ### Total variation -/

theorem tv_nonneg [Fintype M] (p q : M → ℝ) : 0 ≤ tv p q := by
  unfold tv
  exact div_nonneg (Finset.sum_nonneg (fun m _ => abs_nonneg _)) (by linarith)

theorem tv_comm [Fintype M] (p q : M → ℝ) : tv p q = tv q p := by
  unfold tv
  rw [Finset.sum_congr rfl (fun m _ => abs_sub_comm (p m) (q m))]

theorem tv_shift [Fintype M] (p q r : M → ℝ) (hp : ∑ m, p m = 1) (hq : ∑ m, q m = 1)
    (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m ≤ 1) :
    ∑ m, p m * r m - tv p q ≤ ∑ m, q m * r m := by
  have key : ∀ m, p m * r m - q m * r m - (p m - q m) / 2 ≤ abs (p m - q m) / 2 := by
    intro m
    have hr : abs (r m - 1/2) ≤ 1/2 :=
      abs_le.mpr ⟨by linarith [h0 m], by linarith [h1 m]⟩
    have hm : (p m - q m) * (r m - 1/2) ≤ abs (p m - q m) * (1/2) := by
      have a1 := le_abs_self ((p m - q m) * (r m - 1/2))
      rw [abs_mul] at a1
      exact le_trans a1 (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
    linarith
  have total : ∑ m, (p m * r m - q m * r m - (p m - q m) / 2) ≤ ∑ m, abs (p m - q m) / 2 :=
    Finset.sum_le_sum (fun m _ => key m)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, hp, hq] at total
  unfold tv
  linarith

theorem transfer [Fintype M] (p q F G : M → ℝ) (a b : ℝ) (hp : ∑ m, p m = 1)
    (hq : ∑ m, q m = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hF : ∀ m, 0 ≤ F m ∧ F m ≤ 1) (hG : ∀ m, 0 ≤ G m ∧ G m ≤ 1) :
    a * ∑ m, p m * F m + b * ∑ m, p m * G m - tv p q ≤
      a * ∑ m, q m * F m + b * ∑ m, q m * G m := by
  have u : ∀ m, a * F m + b * G m ≤ 1 := by
    intro m
    have p1 := mul_le_mul_of_nonneg_left (hF m).2 ha
    have p2 := mul_le_mul_of_nonneg_left (hG m).2 hb
    linarith
  have l : ∀ m, 0 ≤ a * F m + b * G m := fun m =>
    add_nonneg (mul_nonneg ha (hF m).1) (mul_nonneg hb (hG m).1)
  have sh : ∑ m, p m * (a * F m + b * G m) - tv p q ≤
      ∑ m, q m * (a * F m + b * G m) :=
    tv_shift p q (fun m => a * F m + b * G m) hp hq l u
  rw [sum_mix p F G a b, sum_mix q F G a b] at sh
  exact sh

/- ### Standalone rules built from a joint policy -/

/-- An equality follows when its difference is a multiple of a known equality. -/
theorem eq_of_scaled {a b p q : ℝ} (k : ℝ) (h : p = q) (e : a - b = k * (p - q)) :
    a = b := by
  have z : a - b = 0 := by rw [e, h, sub_self, mul_zero]
  linarith

theorem alg1 {c j t u v a b : ℝ} (c0 : 0 ≤ c) (j0 : 0 ≤ j)
    (h : t ≤ (1 - j) * u + j * v) (hb : v ≤ a + b) :
    c * t ≤ c * (1 - j) * u + c * j * a + c * j * b := by
  have p1 := mul_le_mul_of_nonneg_left h c0
  have p2 := mul_le_mul_of_nonneg_left hb (mul_nonneg c0 j0)
  linarith

theorem alg2 {c j t d u v a b z : ℝ} (c0 : 0 ≤ c) (j0 : 0 ≤ j)
    (h1 : t ≤ (1 - j) * u + j * v) (h2 : t - d ≤ (1 - j) * a + j * b) (h3 : b ≤ z) :
    c * (2 * t - d) ≤ c * (1 - j) * (u + a) + c * j * v + c * j * z := by
  have p1 := mul_le_mul_of_nonneg_left h1 c0
  have p2 := mul_le_mul_of_nonneg_left h2 c0
  have p3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg c0 j0)
  linarith

theorem free_lower [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) {U : M → H → ℝ} {V : M → Bit H → ℝ} (hU : IsRule U) (hV : IsRule V)
    {x t j : ℝ} (hx : IsValue P freeHit x) (hf : Feasible P t j U V) :
    t ≤ x * (1 + j) := by
  obtain ⟨j0, j1, ht⟩ := hf
  have jp : 0 < 1 + j := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (1 + j) = 1 :=
    ⟨1 / (1 + j), ((div_eq_iff jp.ne').mp rfl).symm⟩
  have c0 : 0 ≤ c := le_of_mul_le_mul_right (by linarith : 0 * (1 + j) ≤ c * (1 + j)) jp
  have hr := mix_rule (mul_nonneg c0 (sub_nonneg.mpr j1)) (mul_nonneg c0 j0)
    (mul_nonneg c0 j0) (by linarith) hU
    (push_rule hV (fun b : Bit H => b.2 true)) (push_rule hV (fun b : Bit H => b.2 false))
  have hw : c * t ≤ x := by
    refine hx.2 _ _ hr ?_
    intro h
    have hb : win P bitHit V h ≤ win P freeHit (push V (fun b : Bit H => b.2 true)) h +
        win P freeHit (push V (fun b : Bit H => b.2 false)) h := by
      rw [win_push, win_push]
      unfold win inc
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro m _
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hP.1 h m)
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro b _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (bit_le b h) (hV.1 m b)
    rw [win_mix]
    exact alg1 c0 j0 (ht h) hb
  have p := mul_le_mul_of_nonneg_left hw jp.le
  have q : (1 + j) * (c * t) = t := eq_of_scaled t hc (by linarith)
  linarith

theorem bit_lower [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) {U : M → H → ℝ} {V : M → Bit H → ℝ} (hU : IsRule U) (hV : IsRule V)
    {y t j d : ℝ} (hy : IsValue P bitHit y) (hf : Feasible P t j U V)
    (π : Equiv.Perm H) (hπ : ∀ h, π h ≠ h) (hd : ∀ h, tv (P h) (P (π h)) ≤ d) :
    2 * t - d ≤ y * (1 + j) := by
  obtain ⟨j0, j1, ht⟩ := hf
  have jp : 0 < 1 + j := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (1 + j) = 1 :=
    ⟨1 / (1 + j), ((div_eq_iff jp.ne').mp rfl).symm⟩
  have c0 : 0 ≤ c := le_of_mul_le_mul_right (by linarith : 0 * (1 + j) ≤ c * (1 + j)) jp
  have hr := mix_rule (mul_nonneg c0 (sub_nonneg.mpr j1)) (mul_nonneg c0 j0)
    (mul_nonneg c0 j0) (by linarith)
    (push_rule hU (fun a : H => pairBit a (π a))) hV
    (push_rule hV (fun b : Bit H => pairBit (π (b.2 true)) (π (b.2 false))))
  have hw : c * (2 * t - d) ≤ y := by
    refine hy.2 _ _ hr ?_
    intro h
    have w1 : ∑ m, P h m * ∑ a, U m a * bitHit (pairBit a (π a)) h =
        win P freeHit U h + ∑ m, P h m * inc freeHit U m (π.symm h) := by
      unfold win inc
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      have hin : ∑ a, U m a * bitHit (pairBit a (π a)) h =
          ∑ a, (U m a * freeHit a h + U m a * freeHit a (π.symm h)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [pairBit_add (hπ a).symm, freeHit_perm π a h, mul_add]
      rw [← mul_add, ← Finset.sum_add_distrib, hin]
    have e1 : win P bitHit (push U (fun a : H => pairBit a (π a))) h =
        win P freeHit U h + ∑ m, P h m * inc freeHit U m (π.symm h) :=
      (win_push P bitHit U (fun a : H => pairBit a (π a)) h).trans w1
    have w3 : ∑ m, P h m * inc bitHit V m (π.symm h) ≤
        ∑ m, P h m * ∑ b, V m b * bitHit (pairBit (π (b.2 true)) (π (b.2 false))) h := by
      apply Finset.sum_le_sum
      intro m _
      refine mul_le_mul_of_nonneg_left ?_ (hP.1 h m)
      unfold inc
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (perm_hit π b h) (hV.1 m b)
    have e3 : ∑ m, P h m * inc bitHit V m (π.symm h) ≤
        win P bitHit (push V (fun b : Bit H => pairBit (π (b.2 true)) (π (b.2 false)))) h :=
      le_trans w3 (le_of_eq (win_push P bitHit V
        (fun b : Bit H => pairBit (π (b.2 true)) (π (b.2 false))) h).symm)
    have w2 : (1 - j) * win P freeHit U (π.symm h) + j * win P bitHit V (π.symm h)
        - tv (P (π.symm h)) (P h) ≤
        (1 - j) * (∑ m, P h m * inc freeHit U m (π.symm h)) +
          j * (∑ m, P h m * inc bitHit V m (π.symm h)) :=
      transfer (P (π.symm h)) (P h) (fun m => inc freeHit U m (π.symm h))
        (fun m => inc bitHit V m (π.symm h)) (1 - j) j (hP.2 _) (hP.2 _)
        (sub_nonneg.mpr j1) j0 (by linarith)
        (fun m => inc_bounds hU freeHit_nonneg freeHit_le_one m (π.symm h))
        (fun m => inc_bounds hV bitHit_nonneg bitHit_le_one m (π.symm h))
    have hd' := hd (π.symm h)
    rw [Equiv.apply_symm_apply] at hd'
    have tg := ht (π.symm h)
    have w4 : t - d ≤ (1 - j) * (∑ m, P h m * inc freeHit U m (π.symm h)) +
          j * (∑ m, P h m * inc bitHit V m (π.symm h)) := by linarith
    rw [win_mix, e1]
    exact alg2 c0 j0 (ht h) w4 e3
  have p := mul_le_mul_of_nonneg_left hw jp.le
  have q : (1 + j) * (c * (2 * t - d)) = 2 * t - d := by
    exact eq_of_scaled (2 * t - d) hc (by linarith)
  linarith

/-- Ratio and difference bounds for every fixed-point-free relabelling whose paired
    free laws are within d. Minimizing over relabellings gives the stated bound. -/
theorem tv_bound [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) {x y t j s d : ℝ} (hx : IsValue P freeHit x) (hy : IsValue P bitHit y)
    (xt : x < t) (ty : t ≤ y) (hj : IsJoint P t j) (hs : IsSeparate P x y t s)
    (π : Equiv.Perm H) (hπ : ∀ h, π h ≠ h) (hd : ∀ h, tv (P h) (P (π h)) ≤ d)
    (dt : d < t) : 0 < j ∧ s / j ≤ t / (t - d) ∧ s - j ≤ d / t := by
  obtain ⟨⟨U, V, hU, hV, hf⟩, _⟩ := hj
  have a1 := free_lower hP hU hV hx hf
  have b1 := bit_lower hP hU hV hy hf π hπ hd
  have j0 : 0 ≤ j := hf.1
  obtain ⟨⟨_, _, _, _, _, _, hsf⟩, hsmin⟩ := hs
  have s0 : 0 ≤ s := hsf.1
  have s1 : s ≤ 1 := hsf.2.1
  have d0 : 0 ≤ d := by
    rcases isEmpty_or_nonempty H with he | hne
    · have bad := hx.2 U (x + 1) hU (fun h => he.elim h)
      linarith
    · obtain ⟨h⟩ := hne
      exact le_trans (tv_nonneg _ _) (hd h)
  have yx : 0 < y - x := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q * (y - x) = t - x :=
    ⟨(t - x) / (y - x), ((div_eq_iff yx.ne').mp rfl).symm⟩
  have sq : s ≤ q := by
    obtain ⟨U0, hU0, hu⟩ := hx.1
    obtain ⟨V0, hV0, hv⟩ := hy.1
    have q0 : 0 ≤ q :=
      le_of_mul_le_mul_right (by linarith : 0 * (y - x) ≤ q * (y - x)) yx
    have q1 : q ≤ 1 :=
      le_of_mul_le_mul_right (by linarith : q * (y - x) ≤ 1 * (y - x)) yx
    refine hsmin U0 V0 q hU0 hV0 hu hv ⟨q0, q1, ?_⟩
    intro h
    have p1 := mul_le_mul_of_nonneg_left (hu h) (sub_nonneg.mpr q1)
    have p2 := mul_le_mul_of_nonneg_left (hv h) q0
    linarith
  have sep : s * (y - x) ≤ t - x := by
    have p := mul_le_mul_of_nonneg_right sq yx.le
    linarith
  have jp : 0 ≤ 1 + j := by linarith
  have key : s * (t - d) ≤ j * t := by
    have m1 := mul_le_mul_of_nonneg_left b1 s0
    have m2 := mul_le_mul_of_nonneg_right sep jp
    have m3 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr s1)
    linarith
  have jpos : 0 < j := by
    rcases lt_or_eq_of_le j0 with h | h
    · exact h
    · rw [← h] at a1
      linarith
  have t0 : 0 < t := by linarith
  refine ⟨jpos, ?_, ?_⟩
  · rw [div_le_div_iff₀ jpos (by linarith : 0 < t - d)]
    linarith
  · rw [le_div_iff₀ t0]
    have p := mul_le_mul_of_nonneg_right s1 d0
    linarith

/- Natural-number facts behind the cyclic shift and its inverse. -/
theorem shift_lt {N a : ℕ} (hN : 2 ≤ N) : (if a + 1 < N then a + 1 else 0) < N := by
  by_cases h : a + 1 < N
  · rw [if_pos h]
    exact h
  · rw [if_neg h]
    omega

theorem unshift_lt {N a : ℕ} (ha : a < N) : (if a = 0 then N - 1 else a - 1) < N := by
  by_cases h : a = 0
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

theorem unshift_shift {N a : ℕ} (ha : a < N) :
    (if (if a + 1 < N then a + 1 else 0) = 0 then N - 1
      else (if a + 1 < N then a + 1 else 0) - 1) = a := by
  by_cases h : a + 1 < N
  · have e : (if a + 1 < N then a + 1 else 0) = a + 1 := if_pos h
    have z : ¬ a + 1 = 0 := by omega
    rw [e]
    exact (if_neg z).trans (by omega)
  · have e : (if a + 1 < N then a + 1 else 0) = 0 := if_neg h
    rw [e]
    exact (if_pos (rfl : (0 : ℕ) = 0)).trans (by omega)

theorem shift_unshift {N a : ℕ} (ha : a < N) :
    (if (if a = 0 then N - 1 else a - 1) + 1 < N
      then (if a = 0 then N - 1 else a - 1) + 1 else 0) = a := by
  by_cases h : a = 0
  · have e : (if a = 0 then N - 1 else a - 1) = N - 1 := if_pos h
    have z : ¬ N - 1 + 1 < N := by omega
    rw [e]
    exact (if_neg z).trans (by omega)
  · have e : (if a = 0 then N - 1 else a - 1) = a - 1 := if_neg h
    have z : a - 1 + 1 < N := by omega
    rw [e]
    exact (if_pos z).trans (by omega)

/-- A cyclic shift, used as an explicit fixed-point-free permutation. -/
def shift (N : ℕ) (hN : 2 ≤ N) : Equiv.Perm (Fin N) :=
  ⟨fun i => ⟨if i.val + 1 < N then i.val + 1 else 0, shift_lt hN⟩,
  fun i => ⟨if i.val = 0 then N - 1 else i.val - 1, unshift_lt i.isLt⟩,
  fun i => Fin.ext (unshift_shift i.isLt),
  fun i => Fin.ext (shift_unshift i.isLt)⟩

theorem shift_ne (N : ℕ) (hN : 2 ≤ N) (i : Fin N) : shift N hN i ≠ i := by
  intro h
  have q := congrArg Fin.val h
  have hlt := i.isLt
  change (if i.val + 1 < N then i.val + 1 else 0) = i.val at q
  by_cases c : i.val + 1 < N
  · rw [if_pos c] at q
    omega
  · rw [if_neg c] at q
    omega

theorem exists_derangement [Fintype H] (hc : 2 ≤ Fintype.card H) :
    ∃ π : Equiv.Perm H, ∀ h, π h ≠ h := by
  refine ⟨((Fintype.equivFin H).trans (shift _ hc)).trans (Fintype.equivFin H).symm, ?_⟩
  intro h hh
  have q := congrArg (Fintype.equivFin H) hh
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at q
  exact shift_ne _ hc _ q

theorem diameter_bound [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) {x y t j s D : ℝ} (hx : IsValue P freeHit x) (hy : IsValue P bitHit y)
    (xt : x < t) (ty : t ≤ y) (hj : IsJoint P t j) (hs : IsSeparate P x y t s)
    (hc : 2 ≤ Fintype.card H) (hD : ∀ a b, tv (P a) (P b) ≤ D) (Dt : D < t) :
    0 < j ∧ s / j ≤ t / (t - D) ∧ s - j ≤ D / t := by
  obtain ⟨π, hπ⟩ := exists_derangement (H := H) hc
  exact tv_bound hP hx hy xt ty hj hs π hπ (fun h => hD h (π h)) Dt

/-- A strict gain from the bit forces at least two labels. -/
theorem two_labels [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) {x y : ℝ} (hx : IsValue P freeHit x) (hy : IsValue P bitHit y)
    (xy : x < y) : 2 ≤ Fintype.card H := by
  refine not_lt.mp (fun hc => ?_)
  have hs : ∀ a b : H, a = b := Fintype.card_le_one_iff.mp (by omega)
  obtain ⟨U, hU, _⟩ := hx.1
  obtain ⟨V, hV, hv⟩ := hy.1
  have up : y ≤ x := by
    refine hx.2 U y hU ?_
    intro h
    refine le_trans (hv h) ?_
    unfold win
    apply Finset.sum_le_sum
    intro m _
    refine mul_le_mul_of_nonneg_left ?_ (hP.1 h m)
    have one : inc freeHit U m h = 1 := by
      have e : ∀ k, U m k * freeHit k h = U m k := by
        intro k
        unfold freeHit
        rw [if_pos (hs k h), mul_one]
      unfold inc
      rw [Finset.sum_congr rfl (fun k _ => e k)]
      exact hU.2 m
    rw [one]
    exact (inc_bounds hV bitHit_nonneg bitHit_le_one m h).2
  linarith

/-- The diameter bound with the label count derived from x < t and t ≤ y. -/
theorem diameter_bound_gap [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) {x y t j s D : ℝ} (hx : IsValue P freeHit x) (hy : IsValue P bitHit y)
    (xt : x < t) (ty : t ≤ y) (hj : IsJoint P t j) (hs : IsSeparate P x y t s)
    (hD : ∀ a b, tv (P a) (P b) ≤ D) (Dt : D < t) :
    0 < j ∧ s / j ≤ t / (t - D) ∧ s - j ≤ D / t :=
  diameter_bound hP hx hy xt ty hj hs (two_labels hP hx hy (lt_of_lt_of_le xt ty)) hD Dt

/- ### Inclusion budgets -/

def Cap [Fintype H] (F : M → H → ℝ) (κ : ℝ) : Prop :=
  (∀ m h, 0 ≤ F m h ∧ F m h ≤ 1) ∧ ∀ m, ∑ h, F m h ≤ κ

theorem inc_free [Fintype H] [DecidableEq H] (R : M → H → ℝ) (m : M) (h : H) :
    inc freeHit R m h = R m h := by
  unfold inc freeHit
  rw [Finset.sum_eq_single h]
  · rw [if_pos rfl, mul_one]
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

theorem free_cap [Fintype H] [DecidableEq H] {R : M → H → ℝ} (hR : IsRule R) :
    Cap (inc freeHit R) 1 :=
  ⟨inc_bounds hR freeHit_nonneg freeHit_le_one, fun m =>
    le_of_eq ((Finset.sum_congr rfl (fun h _ => inc_free R m h)).trans (hR.2 m))⟩

theorem free_total [Fintype H] [DecidableEq H] (a : H) : ∑ h, freeHit a h = 1 := by
  unfold freeHit
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]

theorem bit_total [Fintype H] [DecidableEq H] (b : Bit H) : ∑ h, bitHit b h ≤ 2 := by
  have hstep : ∑ h, bitHit b h ≤ ∑ h, (freeHit (b.2 true) h + freeHit (b.2 false) h) :=
    Finset.sum_le_sum (fun h _ => bit_le b h)
  have t1 := free_total (b.2 true)
  have t2 := free_total (b.2 false)
  have htot : ∑ h, (freeHit (b.2 true) h + freeHit (b.2 false) h) = 2 := by
    rw [Finset.sum_add_distrib]
    linarith
  exact le_trans hstep (le_of_eq htot)

theorem bit_cap [Fintype H] [DecidableEq H] {V : M → Bit H → ℝ} (hV : IsRule V) :
    Cap (inc bitHit V) 2 := by
  refine ⟨inc_bounds hV bitHit_nonneg bitHit_le_one, ?_⟩
  intro m
  have hcomm : ∑ h, inc bitHit V m h = ∑ b, ∑ h, V m b * bitHit b h := by
    unfold inc
    exact Finset.sum_comm
  have hstep : ∑ b, ∑ h, V m b * bitHit b h ≤ ∑ b, V m b * 2 := by
    apply Finset.sum_le_sum
    intro b _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (bit_total b) (hV.1 m b)
  have hlast : ∑ b, V m b * 2 = 2 := by
    rw [← Finset.sum_mul, hV.2 m, one_mul]
  exact le_trans (le_of_eq hcomm) (le_trans hstep (le_of_eq hlast))

theorem cap_mix [Fintype H] {F G : M → H → ℝ} {κ μ q : ℝ} (hF : Cap F κ) (hG : Cap G μ)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    Cap (fun m h => (1 - q) * F m h + q * G m h) ((1 - q) * κ + q * μ) := by
  have r0 : 0 ≤ 1 - q := by linarith
  constructor
  · intro m h
    change 0 ≤ (1 - q) * F m h + q * G m h ∧ (1 - q) * F m h + q * G m h ≤ 1
    have p1 := mul_le_mul_of_nonneg_left (hF.1 m h).2 r0
    have p2 := mul_le_mul_of_nonneg_left (hG.1 m h).2 q0
    exact ⟨add_nonneg (mul_nonneg r0 (hF.1 m h).1) (mul_nonneg q0 (hG.1 m h).1),
      by linarith⟩
  · intro m
    change ∑ h, ((1 - q) * F m h + q * G m h) ≤ (1 - q) * κ + q * μ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hF.2 m) r0)
      (mul_le_mul_of_nonneg_left (hG.2 m) q0)

/- ### The finite family. (i,false) is state i and (i,true) is its partner.
    none is the shared symbol, some (i,false) is s_i and some (i,true) is z_i. -/

noncomputable def famLaw (N : ℕ) (e : ℝ) : Fin N × Bool → Option (Fin N × Bool) → ℝ
  | (_, false), none => 1/2
  | (i, false), some (k, false) => if k = i then 1/2 else 0
  | (_, false), some (_, true) => 0
  | (_, true), none => e
  | (i, true), some (k, false) => if k = i then 1/2 else 0
  | (i, true), some (k, true) => if k = i then 1/2 - e else 0

theorem sum_pair {N : ℕ} (G : Fin N × Bool → ℝ) :
    ∑ i : Fin N, (G (i, false) + G (i, true)) = ∑ h, G h := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  linarith

theorem sum_obs {N : ℕ} (G : Option (Fin N × Bool) → ℝ) :
    ∑ m, G m = G none + ∑ k : Fin N, ∑ b : Bool, G (some (k, b)) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]

theorem fam_ord (N : ℕ) (e : ℝ) (i : Fin N) (F : Option (Fin N × Bool) → ℝ) :
    ∑ m, famLaw N e (i, false) m * F m = 1/2 * F none + 1/2 * F (some (i, false)) := by
  have e0 : famLaw N e (i, false) none = 1/2 := rfl
  have e1 : ∀ k : Fin N,
      ∑ b : Bool, famLaw N e (i, false) (some (k, b)) * F (some (k, b)) =
        if k = i then 1/2 * F (some (i, false)) else 0 := by
    intro k
    rw [Fintype.sum_bool]
    change (0 : ℝ) * F (some (k, true)) +
      (if k = i then (1 : ℝ)/2 else 0) * F (some (k, false)) = _
    by_cases h : k = i
    · simp only [if_pos h]
      rw [h]
      linarith
    · simp only [if_neg h]
      linarith
  have whole : ∑ m, famLaw N e (i, false) m * F m =
      famLaw N e (i, false) none * F none + ∑ k : Fin N, ∑ b : Bool,
        famLaw N e (i, false) (some (k, b)) * F (some (k, b)) :=
    sum_obs (fun m => famLaw N e (i, false) m * F m)
  rw [whole, e0, Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_ite_eq',
    if_pos (Finset.mem_univ i)]

theorem fam_par (N : ℕ) (e : ℝ) (i : Fin N) (F : Option (Fin N × Bool) → ℝ) :
    ∑ m, famLaw N e (i, true) m * F m =
      e * F none + (1/2 * F (some (i, false)) + (1/2 - e) * F (some (i, true))) := by
  have e0 : famLaw N e (i, true) none = e := rfl
  have e1 : ∀ k : Fin N,
      ∑ b : Bool, famLaw N e (i, true) (some (k, b)) * F (some (k, b)) =
        if k = i then (1/2 * F (some (i, false)) + (1/2 - e) * F (some (i, true)))
          else 0 := by
    intro k
    rw [Fintype.sum_bool]
    change (if k = i then 1/2 - e else 0) * F (some (k, true)) +
      (if k = i then (1 : ℝ)/2 else 0) * F (some (k, false)) = _
    by_cases h : k = i
    · simp only [if_pos h]
      rw [h]
      linarith
    · simp only [if_neg h]
      linarith
  have whole : ∑ m, famLaw N e (i, true) m * F m =
      famLaw N e (i, true) none * F none + ∑ k : Fin N, ∑ b : Bool,
        famLaw N e (i, true) (some (k, b)) * F (some (k, b)) :=
    sum_obs (fun m => famLaw N e (i, true) m * F m)
  rw [whole, e0, Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_ite_eq',
    if_pos (Finset.mem_univ i)]

theorem fam_rule (N : ℕ) {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1/2) : IsRule (famLaw N e) := by
  constructor
  · intro g m
    rcases g with ⟨i, _ | _⟩
    · rcases m with _ | ⟨k, _ | _⟩
      · change (0 : ℝ) ≤ 1/2
        linarith
      · change (0 : ℝ) ≤ if k = i then (1 : ℝ)/2 else 0
        exact ite_lower (by linarith) le_rfl
      · change (0 : ℝ) ≤ 0
        exact le_rfl
    · rcases m with _ | ⟨k, _ | _⟩
      · change (0 : ℝ) ≤ e
        exact e0
      · change (0 : ℝ) ≤ if k = i then (1 : ℝ)/2 else 0
        exact ite_lower (by linarith) le_rfl
      · change (0 : ℝ) ≤ if k = i then 1/2 - e else 0
        exact ite_lower (by linarith) le_rfl
  · intro g
    rcases g with ⟨i, _ | _⟩
    · have h := fam_ord N e i (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      exact h.trans (by linarith)
    · have h := fam_par N e i (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      exact h.trans (by linarith)

theorem occ_ord (N : ℕ) (e : ℝ) (i : Fin N)
    (F : Option (Fin N × Bool) → Fin N × Bool → ℝ) :
    ∑ m, famLaw N e (i, false) m * F m (i, false) =
      1/2 * F none (i, false) + 1/2 * F (some (i, false)) (i, false) :=
  fam_ord N e i (fun m => F m (i, false))

theorem occ_par (N : ℕ) (e : ℝ) (i : Fin N)
    (F : Option (Fin N × Bool) → Fin N × Bool → ℝ) :
    ∑ m, famLaw N e (i, true) m * F m (i, true) =
      e * F none (i, true) + (1/2 * F (some (i, false)) (i, true) +
        (1/2 - e) * F (some (i, true)) (i, true)) :=
  fam_par N e i (fun m => F m (i, true))

theorem win_ord [Fintype K] (N : ℕ) (e : ℝ) (i : Fin N) (hit : K → Fin N × Bool → ℝ)
    (R : Option (Fin N × Bool) → K → ℝ) : win (famLaw N e) hit R (i, false) =
      1/2 * inc hit R none (i, false) + 1/2 * inc hit R (some (i, false)) (i, false) :=
  occ_ord N e i (inc hit R)

theorem win_par [Fintype K] (N : ℕ) (e : ℝ) (i : Fin N) (hit : K → Fin N × Bool → ℝ)
    (R : Option (Fin N × Bool) → K → ℝ) : win (famLaw N e) hit R (i, true) =
      e * inc hit R none (i, true) + (1/2 * inc hit R (some (i, false)) (i, true) +
        (1/2 - e) * inc hit R (some (i, true)) (i, true)) :=
  occ_par N e i (inc hit R)

theorem two_le {N : ℕ} (G : Fin N × Bool → ℝ) (h0 : ∀ h, 0 ≤ G h) (i : Fin N) :
    G (i, false) + G (i, true) ≤ ∑ h, G h := by
  rw [← sum_pair G]
  exact Finset.single_le_sum (f := fun k : Fin N => G (k, false) + G (k, true))
    (fun k _ => add_nonneg (h0 _) (h0 _)) (Finset.mem_univ i)

theorem sum_cap {N : ℕ} (T : Fin N → ℝ) (G : Fin N × Bool → ℝ) {κ a : ℝ}
    (hG : ∑ h, G h ≤ κ) (per : ∀ i, T i ≤ (G (i, false) + G (i, true)) / 2 + a) :
    ∑ i, T i ≤ κ / 2 + (N : ℝ) * a := by
  have h1 : ∑ i, T i ≤ ∑ i : Fin N, ((G (i, false) + G (i, true)) / 2 + a) :=
    Finset.sum_le_sum (fun i _ => per i)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, sum_pair G, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  linarith

theorem lower_sum {N : ℕ} {v : ℝ} {T : Fin N → ℝ} (h : ∀ i, v ≤ T i) :
    (N : ℝ) * v ≤ ∑ i, T i := by
  have h1 : ∑ _i : Fin N, v ≤ ∑ i, T i := Finset.sum_le_sum (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact h1

/-- Dual certificate from the uniform prior on all 2N states. -/
theorem dual_all {N : ℕ} {e κ : ℝ} (e1 : e ≤ 1/2)
    {F : Option (Fin N × Bool) → Fin N × Bool → ℝ} (hF : Cap F κ) :
    ∑ i : Fin N, (∑ m, famLaw N e (i, false) m * F m (i, false) +
      ∑ m, famLaw N e (i, true) m * F m (i, true)) ≤
      κ / 2 + (N : ℝ) * (κ / 2 + (1/2 - e)) := by
  have per : ∀ i : Fin N, (∑ m, famLaw N e (i, false) m * F m (i, false) +
      ∑ m, famLaw N e (i, true) m * F m (i, true)) ≤
      (F none (i, false) + F none (i, true)) / 2 + (κ / 2 + (1/2 - e)) := by
    intro i
    rw [occ_ord N e i F, occ_par N e i F]
    have r0 : 0 ≤ 1/2 - e := by linarith
    have h1 := mul_nonneg r0 (hF.1 none (i, true)).1
    have h2 := mul_le_mul_of_nonneg_left (hF.1 (some (i, true)) (i, true)).2 r0
    have h3 := two_le (F (some (i, false))) (fun h => (hF.1 (some (i, false)) h).1) i
    have h4 := hF.2 (some (i, false))
    linarith
  exact sum_cap _ (F none) (hF.2 none) per

/-- Dual certificate from the uniform prior on the N ordinary states. -/
theorem dual_ord {N : ℕ} (e : ℝ) {κ : ℝ}
    {F : Option (Fin N × Bool) → Fin N × Bool → ℝ} (hF : Cap F κ) :
    ∑ i : Fin N, ∑ m, famLaw N e (i, false) m * F m (i, false) ≤
      κ / 2 + (N : ℝ) * (1/2) := by
  have per : ∀ i : Fin N, ∑ m, famLaw N e (i, false) m * F m (i, false) ≤
      (F none (i, false) + F none (i, true)) / 2 + 1/2 := by
    intro i
    rw [occ_ord N e i F]
    have h1 := (hF.1 none (i, true)).1
    have h2 := (hF.1 (some (i, false)) (i, false)).2
    linarith
  exact sum_cap _ (F none) (hF.2 none) per

/- ### Primal rules -/

/-- Unassisted rule answering the partner with probability a at s_i. -/
noncomputable def freeRule (N : ℕ) (w a : ℝ) : Option (Fin N × Bool) → Fin N × Bool → ℝ
  | none, (_, false) => w
  | none, (_, true) => 0
  | some (i, false), (k, false) => if k = i then 1 - a else 0
  | some (i, false), (k, true) => if k = i then a else 0
  | some (_, true), (_, false) => 0
  | some (i, true), (k, true) => if k = i then 1 else 0

theorem freeRule_rule {N : ℕ} {w a : ℝ} (hw : (N : ℝ) * w = 1) (w0 : 0 ≤ w)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) : IsRule (freeRule N w a) := by
  constructor
  · intro m g
    rcases m with _ | ⟨i, _ | _⟩
    · rcases g with ⟨k, _ | _⟩
      · change (0 : ℝ) ≤ w
        exact w0
      · change (0 : ℝ) ≤ 0
        exact le_rfl
    · rcases g with ⟨k, _ | _⟩
      · change (0 : ℝ) ≤ if k = i then 1 - a else 0
        exact ite_lower (by linarith) le_rfl
      · change (0 : ℝ) ≤ if k = i then a else 0
        exact ite_lower a0 le_rfl
    · rcases g with ⟨k, _ | _⟩
      · change (0 : ℝ) ≤ 0
        exact le_rfl
      · change (0 : ℝ) ≤ if k = i then (1 : ℝ) else 0
        exact ite_lower zero_le_one le_rfl
  · intro m
    rcases m with _ | ⟨i, c⟩
    · refine (sum_pair (freeRule N w a none)).symm.trans ?_
      have h : ∀ k : Fin N, freeRule N w a none (k, false) +
          freeRule N w a none (k, true) = w := by
        intro k
        change w + 0 = w
        exact add_zero w
      rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hw]
    · refine (sum_pair (freeRule N w a (some (i, c)))).symm.trans ?_
      have h : ∀ k : Fin N, freeRule N w a (some (i, c)) (k, false) +
          freeRule N w a (some (i, c)) (k, true) = if k = i then (1 : ℝ) else 0 := by
        intro k
        cases c <;> by_cases hk : k = i <;> simp [freeRule, hk]
      rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_ite_eq',
        if_pos (Finset.mem_univ i)]

def plan {N : ℕ} (σ : Equiv.Perm (Fin N)) : Fin N × Bool → Bit (Fin N × Bool)
  | (i, false) => pairBit (i, false) (σ i, false)
  | (i, true) => pairBit (i, false) (i, true)

/-- At the shared symbol buy a uniform cyclic pair of ordinary labels, and at s_i or
    z_i ask which member of the pair i and its partner is correct. -/
noncomputable def bitRule (N : ℕ) (w : ℝ) (σ : Equiv.Perm (Fin N)) :
    Option (Fin N × Bool) → Bit (Fin N × Bool) → ℝ :=
  push (freeRule N w 1) (plan σ)

theorem bitRule_private {N : ℕ} {w : ℝ} (hw : (N : ℝ) * w = 1) (w0 : 0 ≤ w)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) (c b : Bool) :
    1 ≤ inc bitHit (bitRule N w σ) (some (i, c)) (i, b) := by
  have hr := freeRule_rule hw w0 zero_le_one (le_refl (1 : ℝ))
  have h : freeRule N w 1 (some (i, c)) (i, true) * bitHit (plan σ (i, true)) (i, b) ≤
      ∑ a, freeRule N w 1 (some (i, c)) a * bitHit (plan σ a) (i, b) :=
    Finset.single_le_sum
      (f := fun a => freeRule N w 1 (some (i, c)) a * bitHit (plan σ a) (i, b))
      (fun a _ => mul_nonneg (hr.1 _ a) (bitHit_nonneg _ _)) (Finset.mem_univ (i, true))
  have e1 : freeRule N w 1 (some (i, c)) (i, true) = 1 := by
    cases c <;> simp [freeRule]
  have e2 : bitHit (plan σ (i, true)) (i, b) = 1 := by
    change bitHit (pairBit (i, false) (i, true)) (i, b) = 1
    rw [pairBit_hit]
    cases b <;> simp
  rw [e1, e2, mul_one] at h
  exact le_trans h (le_of_eq (inc_push bitHit (freeRule N w 1) (plan σ) _ _).symm)

theorem bitRule_shared {N : ℕ} (w : ℝ) (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, σ i ≠ i)
    (i : Fin N) : inc bitHit (bitRule N w σ) none (i, false) = 2 * w := by
  have fh : ∀ k : Fin N,
      freeHit ((k, false) : Fin N × Bool) (i, false) = freeHit k i := by
    intro k
    by_cases hk : k = i
    · simp [freeHit, hk]
    · simp [freeHit, hk]
  have e : ∀ k : Fin N,
      freeRule N w 1 none (k, false) * bitHit (plan σ (k, false)) (i, false) +
        freeRule N w 1 none (k, true) * bitHit (plan σ (k, true)) (i, false) =
      w * (freeHit k i + freeHit (σ k) i) := by
    intro k
    have ne : ((k, false) : Fin N × Bool) ≠ (σ k, false) := by
      intro hh
      exact hσ k (congrArg Prod.fst hh).symm
    change w * bitHit (pairBit (k, false) (σ k, false)) (i, false) +
      (0 : ℝ) * bitHit (plan σ (k, true)) (i, false) =
        w * (freeHit k i + freeHit (σ k) i)
    rw [pairBit_add ne, zero_mul, add_zero, fh, fh]
  have col : ∑ k : Fin N, freeHit k i = 1 := by
    unfold freeHit
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  have col' : ∑ k : Fin N, freeHit (σ k) i = 1 :=
    (Equiv.sum_comp σ (fun k => freeHit k i)).trans col
  have s4 : ∑ k : Fin N, w * (freeHit k i + freeHit (σ k) i) = 2 * w := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, col, col']
    linarith
  refine (inc_push bitHit (freeRule N w 1) (plan σ) none (i, false)).trans ?_
  refine (sum_pair
    (fun a => freeRule N w 1 none a * bitHit (plan σ a) (i, false))).symm.trans ?_
  exact (Finset.sum_congr rfl (fun k _ => e k)).trans s4

/-- Exact standalone values and both exact purchase probabilities at target 1/2. -/
def Exact (N : ℕ) (e x y j s : ℝ) : Prop :=
  IsRule (famLaw N e) ∧ IsValue (famLaw N e) freeHit x ∧ IsValue (famLaw N e) bitHit y ∧
  x < 1/2 ∧ 1/2 ≤ y ∧ IsJoint (famLaw N e) (1/2) j ∧
  IsSeparate (famLaw N e) x y (1/2) s

/-- One assisted rule reaches 1/2 + w on ordinary states and 1 - e on partners,
    with w standing for 1/N. -/
theorem family_bit (N : ℕ) (hN : 2 ≤ N) (e w : ℝ) (hw : (N : ℝ) * w = 1)
    (w0 : 0 < w) (e0 : 0 < e) (e1 : e ≤ 1/2) :
    ∃ V : Option (Fin N × Bool) → Bit (Fin N × Bool) → ℝ, IsRule V ∧
      (∀ i : Fin N, 1/2 + w ≤ win (famLaw N e) bitHit V (i, false)) ∧
      ∀ i : Fin N, 1 - e ≤ win (famLaw N e) bitHit V (i, true) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin N), ∀ i, σ i ≠ i :=
    ⟨shift N hN, shift_ne N hN⟩
  have hV : IsRule (bitRule N w σ) :=
    push_rule (freeRule_rule hw w0.le zero_le_one (le_refl (1 : ℝ))) (plan σ)
  have vo : ∀ i : Fin N,
      1/2 + w ≤ win (famLaw N e) bitHit (bitRule N w σ) (i, false) := by
    intro i
    rw [win_ord, bitRule_shared w σ hσ i]
    have p := bitRule_private hw w0.le σ i false false
    linarith
  have vp : ∀ i : Fin N,
      1 - e ≤ win (famLaw N e) bitHit (bitRule N w σ) (i, true) := by
    intro i
    rw [win_par]
    have p1 := bitRule_private hw w0.le σ i false true
    have p2 := mul_le_mul_of_nonneg_left (bitRule_private hw w0.le σ i true true)
      (sub_nonneg.mpr e1)
    have p3 := mul_nonneg e0.le
      (inc_bounds hV bitHit_nonneg bitHit_le_one none (i, true)).1
    linarith
  exact ⟨_, hV, vo, vp⟩

/-- Success of the unassisted rules on both kinds of state. -/
theorem family_free (N : ℕ) (e w : ℝ) :
    (∀ (a : ℝ) (i : Fin N),
      win (famLaw N e) freeHit (freeRule N w a) (i, false) = w/2 + (1 - a)/2) ∧
    ∀ (a : ℝ) (i : Fin N),
      win (famLaw N e) freeHit (freeRule N w a) (i, true) = a/2 + (1/2 - e) := by
  constructor
  · intro a i
    have p1 : freeRule N w a none (i, false) = w := rfl
    have p2 : freeRule N w a (some (i, false)) (i, false) = 1 - a := by simp [freeRule]
    rw [win_ord, inc_free, inc_free, p1, p2]
    linarith
  · intro a i
    have p1 : freeRule N w a none (i, true) = 0 := rfl
    have p2 : freeRule N w a (some (i, false)) (i, true) = a := by simp [freeRule]
    have p3 : freeRule N w a (some (i, true)) (i, true) = 1 := by simp [freeRule]
    rw [win_par, inc_free, inc_free, inc_free, p1, p2, p3]
    linarith

theorem scale_down {n w : ℝ} (hw : n * w = 1) (w0 : 0 < w) (z r : ℝ)
    (h : n * z ≤ r) : z ≤ w * r := by
  have p := mul_le_mul_of_nonneg_left h w0.le
  have q : w * (n * z) = z := eq_of_scaled z hw (by linarith)
  linarith

/-- Exact standalone values, with w standing for 1/N. -/
theorem family_values (N : ℕ) (hN : 2 ≤ N) (e w x y : ℝ) (hw : (N : ℝ) * w = 1)
    (w0 : 0 < w) (h1 : w < 2 * e) (h2 : e + w ≤ 1/2) (hx : x = 1/2 - e/2 + w/4)
    (hy : y = 1/2 + w) :
    IsValue (famLaw N e) freeHit x ∧ IsValue (famLaw N e) bitHit y := by
  have e0 : 0 < e := by linarith
  have e1 : e ≤ 1/2 := by linarith
  obtain ⟨V0, hV, vo, vp⟩ := family_bit N hN e w hw w0 e0 e1
  obtain ⟨uo, up⟩ := family_free N e w
  have scale := scale_down hw w0
  have hU : IsRule (freeRule N w (e + w/2)) :=
    freeRule_rule hw w0.le (by linarith) (by linarith)
  have xlow : ∀ h, x ≤ win (famLaw N e) freeHit (freeRule N w (e + w/2)) h := by
    intro g
    rcases g with ⟨i, _ | _⟩
    · rw [uo]
      linarith
    · rw [up]
      linarith
  have ylow : ∀ h, y ≤ win (famLaw N e) bitHit V0 h := by
    intro g
    rcases g with ⟨i, _ | _⟩
    · linarith [vo i]
    · linarith [vp i]
  constructor
  · refine ⟨⟨_, hU, xlow⟩, ?_⟩
    intro R u hR hu
    have d := dual_all (N := N) e1 (free_cap hR)
    have l : (N : ℝ) * (u + u) ≤ ∑ i : Fin N,
        (win (famLaw N e) freeHit R (i, false) + win (famLaw N e) freeHit R (i, true)) :=
      lower_sum (fun i : Fin N => add_le_add (hu (i, false)) (hu (i, true)))
    have b : (N : ℝ) * (u + u) ≤ 1 / 2 + (N : ℝ) * (1 / 2 + (1/2 - e)) := le_trans l d
    have c := scale _ _ b
    have k : w * (1 / 2 + (N : ℝ) * (1 / 2 + (1/2 - e))) = w/2 + (1 - e) := by
      exact eq_of_scaled (1 - e) hw (by linarith)
    linarith
  · refine ⟨⟨_, hV, ylow⟩, ?_⟩
    intro R u hR hu
    have d := dual_ord (N := N) e (bit_cap hR)
    have l := lower_sum (fun i : Fin N => hu (i, false))
    have b : (N : ℝ) * u ≤ 2 / 2 + (N : ℝ) * (1/2) := le_trans l d
    have c := scale _ _ b
    have k : w * (2 / 2 + (N : ℝ) * (1/2)) = w + 1/2 := by
      exact eq_of_scaled (1/2) hw (by linarith)
    linarith

/-- The standalone-optimal assisted rule attains the joint rate once the unassisted rule
    alone is refitted. Here w stands for 1/N and 1/2 + w is the assisted value. -/
theorem family_refit (N : ℕ) (hN : 2 ≤ N) (e w j : ℝ) (hw : (N : ℝ) * w = 1)
    (w0 : 0 < w) (h1 : w < 2 * e) (h2 : e + w ≤ 1/2) (hj : j * (1 + w) = 2 * e - w) :
    ∃ (U : Option (Fin N × Bool) → Fin N × Bool → ℝ)
      (V : Option (Fin N × Bool) → Bit (Fin N × Bool) → ℝ), IsRule U ∧ IsRule V ∧
      (∀ h, 1/2 + w ≤ win (famLaw N e) bitHit V h) ∧ Feasible (famLaw N e) (1/2) j U V := by
  have e0 : 0 < e := by linarith
  have e1 : e ≤ 1/2 := by linarith
  have ew := mul_nonneg e0.le w0.le
  have hp : 0 < 1 + w := by linarith
  obtain ⟨V0, hV, vo, vp⟩ := family_bit N hN e w hw w0 e0 e1
  obtain ⟨uo, up⟩ := family_free N e w
  have j0 : 0 ≤ j :=
    le_of_mul_le_mul_right (by linarith : 0 * (1 + w) ≤ j * (1 + w)) hp
  have jlt : j < 1 :=
    lt_of_mul_lt_mul_right (by linarith : j * (1 + w) < 1 * (1 + w)) hp.le
  have j2 : j ≤ 2 * e :=
    le_of_mul_le_mul_right (by linarith : j * (1 + w) ≤ 2 * e * (1 + w)) hp
  have r0 : 0 < 1 - j := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a * (1 - j) = 2 * e - j :=
    ⟨(2 * e - j) / (1 - j), ((div_eq_iff r0.ne').mp rfl).symm⟩
  have a0 : 0 ≤ a :=
    le_of_mul_le_mul_right (by linarith : 0 * (1 - j) ≤ a * (1 - j)) r0
  have a1 : a ≤ 1 :=
    le_of_mul_le_mul_right (by linarith : a * (1 - j) ≤ 1 * (1 - j)) r0
  refine ⟨freeRule N w a, V0, freeRule_rule hw w0.le a0 a1, hV, ?_, j0, jlt.le, ?_⟩
  · intro g
    rcases g with ⟨i, _ | _⟩
    · exact vo i
    · linarith [vp i]
  · intro g
    rcases g with ⟨i, _ | _⟩
    · rw [uo]
      have p := mul_le_mul_of_nonneg_left (vo i) j0
      linarith
    · rw [up]
      have p := mul_le_mul_of_nonneg_left (vp i) j0
      linarith

/-- Exact joint purchase probability at target 1/2. -/
theorem family_joint (N : ℕ) (hN : 2 ≤ N) (e w j : ℝ) (hw : (N : ℝ) * w = 1)
    (w0 : 0 < w) (h1 : w < 2 * e) (h2 : e + w ≤ 1/2) (hj : j * (1 + w) = 2 * e - w) :
    IsJoint (famLaw N e) (1/2) j := by
  have e1 : e ≤ 1/2 := by linarith
  have hp : 0 < 1 + w := by linarith
  have scale := scale_down hw w0
  have hjoint : IsJoint (famLaw N e) (1/2) j := by
    constructor
    · obtain ⟨U, V, hU, hV, _, hf⟩ := family_refit N hN e w j hw w0 h1 h2 hj
      exact ⟨U, V, hU, hV, hf⟩
    · intro U V q hU' hV' hf
      obtain ⟨q0, q1, hq⟩ := hf
      have cap := cap_mix (free_cap hU') (bit_cap hV') q0 q1
      have d := dual_all (N := N) e1 cap
      have hq' : ∀ h, 1/2 ≤ ∑ m, famLaw N e h m *
          ((1 - q) * inc freeHit U m h + q * inc bitHit V m h) := fun h =>
        le_trans (hq h) (le_of_eq (sum_mix (famLaw N e h) (fun m => inc freeHit U m h)
          (fun m => inc bitHit V m h) (1 - q) q).symm)
      have l : (N : ℝ) * (1/2 + 1/2) ≤ ∑ i : Fin N,
          (∑ m, famLaw N e (i, false) m *
              ((1 - q) * inc freeHit U m (i, false) + q * inc bitHit V m (i, false)) +
            ∑ m, famLaw N e (i, true) m *
              ((1 - q) * inc freeHit U m (i, true) + q * inc bitHit V m (i, true))) :=
        lower_sum (fun i : Fin N => add_le_add (hq' (i, false)) (hq' (i, true)))
      have b : (N : ℝ) * (1/2 + 1/2) ≤ ((1 - q) * 1 + q * 2) / 2 +
          (N : ℝ) * (((1 - q) * 1 + q * 2) / 2 + (1/2 - e)) := le_trans l d
      have c := scale _ _ b
      have k : w * (((1 - q) * 1 + q * 2) / 2 +
          (N : ℝ) * (((1 - q) * 1 + q * 2) / 2 + (1/2 - e))) =
          w * (1 + q) / 2 + ((1 + q) / 2 + (1/2 - e)) := by
        exact eq_of_scaled ((1 + q) / 2 + (1/2 - e)) hw (by linarith)
      exact le_of_mul_le_mul_right (by linarith : j * (1 + w) ≤ q * (1 + w)) hp
  exact hjoint

/-- Exact purchase probability under separate minimax design at target 1/2. -/
theorem family_separate (N : ℕ) (hN : 2 ≤ N) (e w x y s : ℝ) (hw : (N : ℝ) * w = 1)
    (w0 : 0 < w) (h1 : w < 2 * e) (h2 : e + w ≤ 1/2) (hx : x = 1/2 - e/2 + w/4)
    (hy : y = 1/2 + w) (hs : s * (2 * e + 3 * w) = 2 * e - w) :
    IsSeparate (famLaw N e) x y (1/2) s := by
  have e1 : e ≤ 1/2 := by linarith
  have npos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega : 0 < N)
  have hp2 : 0 < 2 * e + 3 * w := by linarith
  obtain ⟨hvx, hvy⟩ := family_values N hN e w x y hw w0 h1 h2 hx hy
  obtain ⟨U0, hU, xlow⟩ := hvx.1
  obtain ⟨V0, hV, ylow⟩ := hvy.1
  have hsep : IsSeparate (famLaw N e) x y (1/2) s := by
    have s0 : 0 ≤ s := le_of_mul_le_mul_right
      (by linarith : 0 * (2 * e + 3 * w) ≤ s * (2 * e + 3 * w)) hp2
    have s1 : s ≤ 1 := le_of_mul_le_mul_right
      (by linarith : s * (2 * e + 3 * w) ≤ 1 * (2 * e + 3 * w)) hp2
    constructor
    · refine ⟨_, _, hU, hV, xlow, ylow, s0, s1, ?_⟩
      intro h
      have p1 := mul_le_mul_of_nonneg_left (xlow h) (sub_nonneg.mpr s1)
      have p2 := mul_le_mul_of_nonneg_left (ylow h) s0
      have k : (1 - s) * x + s * y = 1/2 := by
        rw [hx, hy]
        exact eq_of_scaled (1/4) hs (by linarith)
      linarith
    · intro U V q hU' hV' hx' hy' hf
      obtain ⟨q0, q1, hq⟩ := hf
      have d1 : ∑ i : Fin N, win (famLaw N e) freeHit U (i, false) +
          ∑ i : Fin N, win (famLaw N e) freeHit U (i, true) ≤
          1 / 2 + (N : ℝ) * (1 / 2 + (1/2 - e)) := by
        rw [← Finset.sum_add_distrib]
        exact dual_all (N := N) e1 (free_cap hU')
      have l1 : (N : ℝ) * x ≤ ∑ i : Fin N, win (famLaw N e) freeHit U (i, true) :=
        lower_sum (fun i : Fin N => hx' (i, true))
      have d2 : ∑ i : Fin N, win (famLaw N e) bitHit V (i, false) ≤
          2 / 2 + (N : ℝ) * (1/2) := dual_ord (N := N) e (bit_cap hV')
      have l2 : (N : ℝ) * (1/2) ≤ ∑ i : Fin N,
          ((1 - q) * win (famLaw N e) freeHit U (i, false) +
            q * win (famLaw N e) bitHit V (i, false)) :=
        lower_sum (fun i : Fin N => hq (i, false))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at l2
      have nx : (N : ℝ) * x = (N : ℝ)/2 - (N : ℝ) * e / 2 + 1/4 := by
        rw [hx]
        exact eq_of_scaled (1/4) hw (by linarith)
      have ny : (N : ℝ) * y = (N : ℝ)/2 + 1 := by
        rw [hy]
        exact eq_of_scaled 1 hw (by linarith)
      have su : ∑ i : Fin N, win (famLaw N e) freeHit U (i, false) ≤ (N : ℝ) * x := by
        linarith
      have sv : ∑ i : Fin N, win (famLaw N e) bitHit V (i, false) ≤ (N : ℝ) * y := by
        linarith
      have m1 := mul_le_mul_of_nonneg_left su (sub_nonneg.mpr q1)
      have m2 := mul_le_mul_of_nonneg_left sv q0
      have b : (N : ℝ) * (1/2) ≤ (N : ℝ) * ((1 - q) * x + q * y) := by linarith
      have c := le_of_mul_le_mul_left b npos
      rw [hx, hy] at c
      exact le_of_mul_le_mul_right
        (by linarith : s * (2 * e + 3 * w) ≤ q * (2 * e + 3 * w)) hp2
  exact hsep

/-- Matching primal and dual certificates, with w standing for 1/N. -/
theorem family_core (N : ℕ) (hN : 2 ≤ N) (e w x y j s : ℝ) (hw : (N : ℝ) * w = 1)
    (w0 : 0 < w) (h1 : w < 2 * e) (h2 : e + w ≤ 1/2) (hx : x = 1/2 - e/2 + w/4)
    (hy : y = 1/2 + w) (hj : j * (1 + w) = 2 * e - w)
    (hs : s * (2 * e + 3 * w) = 2 * e - w) : Exact N e x y j s := by
  have e0 : 0 < e := by linarith
  have e1 : e ≤ 1/2 := by linarith
  obtain ⟨hvx, hvy⟩ := family_values N hN e w x y hw w0 h1 h2 hx hy
  exact ⟨fam_rule N e0.le e1, hvx, hvy, by linarith, by linarith,
    family_joint N hN e w j hw w0 h1 h2 hj,
    family_separate N hN e w x y s hw w0 h1 h2 hx hy hs⟩

/-- Cancellation against a reciprocal, stated locally so that it does not depend
    on the library version. -/
theorem mul_one_div_cancel {n : ℝ} (h : n ≠ 0) : n * (1 / n) = 1 := by
  have r : 1 / n * n = 1 := ((div_eq_iff h).mp rfl).symm
  exact (mul_comm n (1 / n)).trans r

theorem j_form {n e w : ℝ} (n0 : 0 < n) (hw : n * w = 1) :
    (2 * n * e - 1) / (n + 1) * (1 + w) = 2 * e - w := by
  have h : n + 1 ≠ 0 := (by linarith : (0 : ℝ) < n + 1).ne'
  rw [div_mul_eq_mul_div, div_eq_iff h]
  exact eq_of_scaled (2 * e + 1) hw (by linarith)

theorem s_form {n e w : ℝ} (n0 : 0 < n) (e0 : 0 < e) (hw : n * w = 1) :
    (2 * n * e - 1) / (2 * n * e + 3) * (2 * e + 3 * w) = 2 * e - w := by
  have p := mul_pos n0 e0
  have h : 2 * n * e + 3 ≠ 0 := (by linarith : (0 : ℝ) < 2 * n * e + 3).ne'
  rw [div_mul_eq_mul_div, div_eq_iff h]
  exact eq_of_scaled (8 * e) hw (by linarith)

/-- The full stated range N ≥ 4 and 1/(2N) < e ≤ 1/2 - 1/N. -/
theorem family_exact (N : ℕ) (hN : 4 ≤ N) (e : ℝ) (h1 : 1 / (2 * (N : ℝ)) < e)
    (h2 : e ≤ 1/2 - 1 / (N : ℝ)) :
    Exact N e (1/2 - e/2 + 1 / (4 * (N : ℝ))) (1/2 + 1 / (N : ℝ))
      ((2 * (N : ℝ) * e - 1) / ((N : ℝ) + 1))
      ((2 * (N : ℝ) * e - 1) / (2 * (N : ℝ) * e + 3)) := by
  have npos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega : 0 < N)
  have hw : (N : ℝ) * (1 / (N : ℝ)) = 1 := mul_one_div_cancel npos.ne'
  have w0 : 0 < 1 / (N : ℝ) := one_div_pos.mpr npos
  have h1' : 1 / (N : ℝ) < 2 * e := by
    have q : 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) / 2 := by
      rw [div_div, mul_comm (N : ℝ) 2]
    rw [q] at h1
    linarith
  have e0 : 0 < e := by linarith
  exact family_core N (by omega) e (1 / (N : ℝ)) _ _ _ _ hw w0 h1' (by linarith)
    (by rw [div_div, mul_comm (N : ℝ) 4]) rfl (j_form npos hw) (s_form npos e0 hw)

/-- N = 20 and e = 1/10. The requested bounds 1/5 and 3/7 follow from exact values. -/
theorem family_twenty :
    Exact 20 (1/10) (37/80) (11/20) (1/7) (3/7) ∧ (1/7 : ℝ) ≤ 1/5 ∧
      (3/7 : ℝ) / (1/7) = 3 ∧ (3/7 : ℝ) - 1/7 = 2/7 := by
  have h20 : ((20 : ℕ) : ℝ) = 20 := by simp
  have hw : ((20 : ℕ) : ℝ) * (1/20) = 1 := by
    rw [h20]
    linarith
  refine ⟨family_core 20 (by omega) (1/10) (1/20) (37/80) (11/20) (1/7) (3/7)
    hw (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith), by linarith,
    (div_eq_iff (by linarith : (0 : ℝ) < 1/7).ne').mpr (by linarith), by linarith⟩

/-- Along N = k^2 and e = 1/k the ratio is at least k/5 and the difference is at
    least 1 - 4/k, always at target 1/2. -/
theorem family_unbounded (k : ℕ) (hk : 3 ≤ k) :
    ∃ x y j s : ℝ, Exact (k * k) (1 / (k : ℝ)) x y j s ∧ 0 < j ∧
      (k : ℝ) / 5 ≤ s / j ∧ 1 - 4 / (k : ℝ) ≤ s - j := by
  have kp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega : 0 < k)
  have h3 : ((3 : ℕ) : ℝ) = 3 := by simp
  have c3 : ((3 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have k3 : (3 : ℝ) ≤ k := le_trans (le_of_eq h3.symm) c3
  have hu : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel kp.ne'
  have u0 : 0 < 1 / (k : ℝ) := one_div_pos.mpr kp
  have k4 : 4 / (k : ℝ) = 4 * (1 / (k : ℝ)) := by rw [mul_one_div]
  rw [k4]
  obtain ⟨u, hd⟩ : ∃ u : ℝ, u = 1 / (k : ℝ) := ⟨_, rfl⟩
  rw [← hd] at hu u0 ⊢
  have u3 : u ≤ 1/3 := by
    have p := mul_le_mul_of_nonneg_right k3 u0.le
    linarith
  have uu : u * u ≤ u * (1/3) := mul_le_mul_of_nonneg_left u3 u0.le
  have uu0 : 0 < u * u := mul_pos u0 u0
  have uuu : 0 < u * (u * u) := mul_pos u0 uu0
  have hp : 0 < 1 + u * u := by linarith
  have hp2 : 0 < 2 * u + 3 * (u * u) := by linarith
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j * (1 + u * u) = 2 * u - u * u :=
    ⟨(2 * u - u * u) / (1 + u * u), ((div_eq_iff hp.ne').mp rfl).symm⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (2 * u + 3 * (u * u)) = 2 * u - u * u :=
    ⟨(2 * u - u * u) / (2 * u + 3 * (u * u)), ((div_eq_iff hp2.ne').mp rfl).symm⟩
  have hw : ((k * k : ℕ) : ℝ) * (u * u) = 1 := by
    rw [Nat.cast_mul]
    exact eq_of_scaled ((k : ℝ) * u + 1) hu (by linarith)
  have jpos : 0 < j :=
    lt_of_mul_lt_mul_right (by linarith : 0 * (1 + u * u) < j * (1 + u * u)) hp.le
  have ju : j ≤ 2 * u := le_of_mul_le_mul_right
    (by linarith : j * (1 + u * u) ≤ 2 * u * (1 + u * u)) hp
  have su : 1 - 2 * u ≤ s := le_of_mul_le_mul_right
    (by linarith : (1 - 2 * u) * (2 * u + 3 * (u * u)) ≤ s * (2 * u + 3 * (u * u))) hp2
  refine ⟨1/2 - u/2 + (u * u)/4, 1/2 + u * u, j, s,
    family_core (k * k) (le_trans (by omega : (2 : ℕ) ≤ 3 * 3) (Nat.mul_le_mul hk hk)) u (u * u) _ _ j s hw uu0 (by linarith)
      (by linarith) rfl rfl hj hs, jpos, ?_, by linarith⟩
  rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 5) jpos]
  have q1 : (k : ℝ) * j + (k : ℝ) * j * (u * u) = 2 - u := by
    have r1 : (k : ℝ) * j + (k : ℝ) * j * (u * u) = (k : ℝ) * (2 * u - u * u) :=
      eq_of_scaled (k : ℝ) hj (by linarith)
    have r2 : (k : ℝ) * (2 * u - u * u) = 2 - u := eq_of_scaled (2 - u) hu (by linarith)
    exact r1.trans r2
  have q2 := mul_nonneg (mul_nonneg kp.le jpos.le) uu0.le
  linarith

/- ### Total variation in the family and sharpness -/

theorem family_tv_pair (N : ℕ) {e : ℝ} (e1 : e ≤ 1/2) (i : Fin N) :
    tv (famLaw N e (i, false)) (famLaw N e (i, true)) = 1/2 - e := by
  have r0 : 0 ≤ 1/2 - e := by linarith
  have p : ∀ k : Fin N, ∑ b : Bool,
      abs (famLaw N e (i, false) (some (k, b)) - famLaw N e (i, true) (some (k, b))) =
        if k = i then 1/2 - e else 0 := by
    intro k
    rw [Fintype.sum_bool]
    change abs ((0 : ℝ) - (if k = i then 1/2 - e else 0)) +
      abs ((if k = i then (1 : ℝ)/2 else 0) - (if k = i then (1 : ℝ)/2 else 0)) = _
    rw [sub_self, abs_zero, add_zero, zero_sub, abs_neg]
    by_cases h : k = i
    · rw [if_pos h, abs_of_nonneg r0]
    · rw [if_neg h, abs_zero]
  have q : ∑ m, abs (famLaw N e (i, false) m - famLaw N e (i, true) m) =
      abs ((1 : ℝ)/2 - e) + ∑ k : Fin N, ∑ b : Bool,
        abs (famLaw N e (i, false) (some (k, b)) - famLaw N e (i, true) (some (k, b))) :=
    sum_obs (fun m => abs (famLaw N e (i, false) m - famLaw N e (i, true) m))
  unfold tv
  rw [q, Finset.sum_congr rfl (fun k _ => p k), Finset.sum_ite_eq',
    if_pos (Finset.mem_univ i), abs_of_nonneg r0]
  linarith

theorem swap_twice {N : ℕ} (h : Fin N × Bool) :
    ((h.1, Bool.not (Bool.not h.2)) : Fin N × Bool) = h := by
  rcases h with ⟨i, _ | _⟩ <;> rfl

def swapLabel (N : ℕ) : Equiv.Perm (Fin N × Bool) :=
  ⟨fun h => (h.1, Bool.not h.2), fun h => (h.1, Bool.not h.2),
    fun h => swap_twice h, fun h => swap_twice h⟩

/-- Partnering i with i' is fixed-point free and attains distance 1/2 - e. -/
theorem family_tv (N : ℕ) {e : ℝ} (e1 : e ≤ 1/2) :
    (∀ h, swapLabel N h ≠ h) ∧
    ∀ h, tv (famLaw N e h) (famLaw N e (swapLabel N h)) = 1/2 - e := by
  constructor
  · intro g
    rcases g with ⟨i, _ | _⟩
    · intro hh
      have q := congrArg Prod.snd hh
      change true = false at q
      exact absurd q (by simp)
    · intro hh
      have q := congrArg Prod.snd hh
      change false = true at q
      exact absurd q (by simp)
  · intro g
    rcases g with ⟨i, _ | _⟩
    · exact family_tv_pair N e1 i
    · exact (tv_comm (famLaw N e (i, true)) (famLaw N e (i, false))).trans
        (family_tv_pair N e1 i)

noncomputable def obsTest {N : ℕ} (i : Fin N) : Option (Fin N × Bool) → ℝ
  | none => 0
  | some (k, false) => if k = i then 1 else 0
  | some (_, true) => 0

theorem obsTest_bounds {N : ℕ} (i : Fin N) (m : Option (Fin N × Bool)) :
    0 ≤ obsTest i m ∧ obsTest i m ≤ 1 := by
  rcases m with _ | ⟨k, _ | _⟩
  · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
    exact ⟨le_rfl, zero_le_one⟩
  · change (0 : ℝ) ≤ (if k = i then (1 : ℝ) else 0) ∧
      (if k = i then (1 : ℝ) else 0) ≤ (1 : ℝ)
    exact ⟨ite_lower zero_le_one le_rfl, ite_upper le_rfl zero_le_one⟩
  · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
    exact ⟨le_rfl, zero_le_one⟩

/-- No fixed-point-free relabelling does better than 1/2 - e. -/
theorem family_perm_lower {N : ℕ} (hN : 0 < N) {e d : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1/2)
    (π : Equiv.Perm (Fin N × Bool)) (hπ : ∀ h, π h ≠ h)
    (hd : ∀ h, tv (famLaw N e h) (famLaw N e (π h)) ≤ d) : 1/2 - e ≤ d := by
  obtain ⟨i⟩ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hi := hd (i, false)
  have ne := hπ (i, false)
  obtain ⟨g, hg⟩ : ∃ g, g = π (i, false) := ⟨_, rfl⟩
  rw [← hg] at hi ne
  obtain ⟨k, b⟩ := g
  by_cases hk : k = i
  · rw [hk] at hi ne
    cases b
    · exact (ne rfl).elim
    · rw [family_tv_pair N e1 i] at hi
      exact hi
  · have hr := fam_rule N e0 e1
    have t0 : ∀ m, 0 ≤ obsTest i m := fun m => (obsTest_bounds i m).1
    have t1 : ∀ m, obsTest i m ≤ 1 := fun m => (obsTest_bounds i m).2
    have sh := tv_shift (famLaw N e (i, false)) (famLaw N e (k, b)) (obsTest i)
      (hr.2 _) (hr.2 _) t0 t1
    have v0 : obsTest i none = 0 := rfl
    have v1 : obsTest i (some (i, false)) = 1 := by simp [obsTest]
    have v2 : obsTest i (some (k, false)) = 0 := by simp [obsTest, hk]
    have v3 : obsTest i (some (k, true)) = 0 := rfl
    have z : ∑ m, famLaw N e (k, b) m * obsTest i m = 0 := by
      cases b
      · rw [fam_ord, v0, v2]
        linarith
      · rw [fam_par, v0, v2, v3]
        linarith
    rw [z, fam_ord, v0, v1] at sh
    linarith

/-- Quantitative sharpness at target 1/2 and d = 1/2 - e. With w = 1/N and e fixed,
    the lower bounds approach t/(t-d) = 1/(2e) and d/t = 1 - 2e. -/
theorem family_sharp {e w j s : ℝ} (w0 : 0 < w) (h1 : w < 2 * e)
    (hj : j * (1 + w) = 2 * e - w) (hs : s * (2 * e + 3 * w) = 2 * e - w) :
    1 / (2 * e + 3 * w) ≤ s / j ∧
    (1/2 - e) / (1/2) - 4 * w / (2 * e + 3 * w) ≤ s - j := by
  have hp : 0 < 1 + w := by linarith
  have hp2 : 0 < 2 * e + 3 * w := by linarith
  have ew := mul_nonneg (by linarith : 0 ≤ e) w0.le
  have jpos : 0 < j :=
    lt_of_mul_lt_mul_right (by linarith : 0 * (1 + w) < j * (1 + w)) hp.le
  have j2 : j ≤ 2 * e :=
    le_of_mul_le_mul_right (by linarith : j * (1 + w) ≤ 2 * e * (1 + w)) hp
  constructor
  · rw [div_le_div_iff₀ hp2 jpos]
    have p := mul_nonneg jpos.le w0.le
    linarith
  · have hz : 4 * w = 4 * w / (2 * e + 3 * w) * (2 * e + 3 * w) :=
      (div_eq_iff hp2.ne').mp rfl
    have hd : (1/2 - e) / (1/2) = 1 - 2 * e :=
      (div_eq_iff (by linarith : (0 : ℝ) < 1/2).ne').mpr (by linarith)
    rw [hd]
    obtain ⟨z, hdz⟩ : ∃ z : ℝ, z = 4 * w / (2 * e + 3 * w) := ⟨_, rfl⟩
    rw [← hdz] at hz ⊢
    have sz : 1 - z ≤ s := le_of_mul_le_mul_right
      (by linarith : (1 - z) * (2 * e + 3 * w) ≤ s * (2 * e + 3 * w)) hp2
    linarith

/-- The exact family meets both sharpness bounds with explicit error in 1/N. -/
theorem family_sharp_exact (N : ℕ) (hN : 4 ≤ N) (e : ℝ) (h1 : 1 / (2 * (N : ℝ)) < e)
    (h2 : e ≤ 1/2 - 1 / (N : ℝ)) :
    ∃ x y j s : ℝ, Exact N e x y j s ∧ 1 / (2 * e + 3 * (1 / (N : ℝ))) ≤ s / j ∧
      (1/2 - e) / (1/2) - 4 * (1 / (N : ℝ)) / (2 * e + 3 * (1 / (N : ℝ))) ≤ s - j := by
  have npos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega : 0 < N)
  have hw : (N : ℝ) * (1 / (N : ℝ)) = 1 := mul_one_div_cancel npos.ne'
  have w0 : 0 < 1 / (N : ℝ) := one_div_pos.mpr npos
  have q : 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) / 2 := by
    rw [div_div, mul_comm (N : ℝ) 2]
  have h3 : 1 / (N : ℝ) < 2 * e := by
    rw [q] at h1
    linarith
  have e0 : 0 < e := by linarith
  exact ⟨_, _, _, _, family_exact N hN e h1 h2,
    family_sharp w0 h3 (j_form npos hw) (s_form npos e0 hw)⟩

/- ### Distances between free laws as objects -/

/-- D is the largest total variation distance between two free laws. -/
def IsDiameter [Fintype M] (P : H → M → ℝ) (D : ℝ) : Prop :=
  (∀ a b, tv (P a) (P b) ≤ D) ∧ ∃ a b, tv (P a) (P b) = D

/-- d is the least worst-case distance over fixed-point-free relabellings. -/
def IsPermDist [Fintype M] (P : H → M → ℝ) (d : ℝ) : Prop :=
  (∃ π : Equiv.Perm H, (∀ h, π h ≠ h) ∧ ∀ h, tv (P h) (P (π h)) ≤ d) ∧
  ∀ (π : Equiv.Perm H) (c : ℝ), (∀ h, π h ≠ h) →
    (∀ h, tv (P h) (P (π h)) ≤ c) → d ≤ c

theorem perm_le_diameter [Fintype H] [Fintype M] {P : H → M → ℝ} {d D : ℝ}
    (hc : 2 ≤ Fintype.card H) (hd : IsPermDist P d) (hD : IsDiameter P D) : d ≤ D := by
  obtain ⟨π, hπ⟩ := exists_derangement (H := H) hc
  exact hd.2 π D hπ (fun h => hD.1 h (π h))

/-- The variation bound stated for the permutation distance itself. -/
theorem perm_bound [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) {x y t j s d : ℝ} (hx : IsValue P freeHit x) (hy : IsValue P bitHit y)
    (xt : x < t) (ty : t ≤ y) (hj : IsJoint P t j) (hs : IsSeparate P x y t s)
    (hd : IsPermDist P d) (dt : d < t) :
    0 < j ∧ s / j ≤ t / (t - d) ∧ s - j ≤ d / t := by
  obtain ⟨⟨π, hπ, hb⟩, _⟩ := hd
  exact tv_bound hP hx hy xt ty hj hs π hπ hb dt

theorem joint_le_separate [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    {x y t j s : ℝ} (hj : IsJoint P t j) (hs : IsSeparate P x y t s) : j ≤ s := by
  obtain ⟨⟨U, V, hU, hV, _, _, hf⟩, _⟩ := hs
  exact hj.2 U V s hU hV hf

/-- At permutation distance zero the two designs purchase equally often. -/
theorem zero_distance [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) {x y t j s : ℝ} (hx : IsValue P freeHit x) (hy : IsValue P bitHit y)
    (xt : x < t) (ty : t ≤ y) (hj : IsJoint P t j) (hs : IsSeparate P x y t s)
    (hd : IsPermDist P 0) (t0 : 0 < t) : s = j := by
  obtain ⟨_, _, h⟩ := perm_bound hP hx hy xt ty hj hs hd t0
  rw [zero_div] at h
  exact le_antisymm (by linarith) (joint_le_separate hj hs)

/-- A shortfall x < t forces a positive joint purchase probability. -/
theorem joint_pos [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ} (hP : IsRule P)
    {x t j : ℝ} (hx : IsValue P freeHit x) (xt : x < t) (hj : IsJoint P t j) : 0 < j := by
  obtain ⟨⟨U, V, hU, hV, hf⟩, _⟩ := hj
  have a1 := free_lower hP hU hV hx hf
  rcases lt_or_eq_of_le hf.1 with h | h
  · exact h
  · rw [← h] at a1
    linarith

/-- The absolute saving is strictly below one in every instance with x < t. -/
theorem saving_lt_one [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) {x y t j s : ℝ} (hx : IsValue P freeHit x) (xt : x < t)
    (hj : IsJoint P t j) (hs : IsSeparate P x y t s) : s - j < 1 := by
  have jpos := joint_pos hP hx xt hj
  obtain ⟨⟨_, _, _, _, _, _, hsf⟩, _⟩ := hs
  have s1 : s ≤ 1 := hsf.2.1
  linarith

theorem family_perm_dist {N : ℕ} (hN : 0 < N) {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1/2) :
    IsPermDist (famLaw N e) (1/2 - e) :=
  ⟨⟨swapLabel N, (family_tv N e1).1, fun h => le_of_eq ((family_tv N e1).2 h)⟩,
    fun π _ hπ hc => family_perm_lower hN e0 e1 π hπ hc⟩

/-- Two laws dominating a common submeasure of mass 1 - D are within D. -/
theorem tv_common [Fintype M] (p q g : M → ℝ) {D : ℝ} (hp : ∑ m, p m = 1)
    (hq : ∑ m, q m = 1) (hg : ∑ m, g m = 1 - D) (gp : ∀ m, g m ≤ p m)
    (gq : ∀ m, g m ≤ q m) : tv p q ≤ D := by
  have key : ∀ m, abs (p m - q m) ≤ p m + q m - 2 * g m := by
    intro m
    have h1 := gp m
    have h2 := gq m
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have total : ∑ m, abs (p m - q m) ≤ ∑ m, (p m + q m - 2 * g m) :=
    Finset.sum_le_sum (fun m _ => key m)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq, hg]
    at total
  unfold tv
  linarith

/- ### Deterministic rules -/

/-- The rule that uses one deterministic plan at each observation. -/
noncomputable def pointRule [DecidableEq K] (f : M → K) (m : M) (k : K) : ℝ :=
  if k = f m then 1 else 0

theorem pointRule_rule [Fintype K] [DecidableEq K] (f : M → K) : IsRule (pointRule f) := by
  constructor
  · intro m k
    unfold pointRule
    exact ite_lower zero_le_one le_rfl
  · intro m
    unfold pointRule
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ (f m))]

theorem inc_point [Fintype K] [DecidableEq K] (hit : K → H → ℝ) (f : M → K) (m : M) (h : H) :
    inc hit (pointRule f) m h = hit (f m) h := by
  unfold inc pointRule
  rw [Finset.sum_eq_single (f m)]
  · rw [if_pos rfl, one_mul]
  · intro k _ hk
    rw [if_neg hk, zero_mul]
  · intro hh
    exact absurd (Finset.mem_univ (f m)) hh

theorem win_point [Fintype M] [Fintype K] [DecidableEq K] (P : H → M → ℝ)
    (hit : K → H → ℝ) (f : M → K) (h : H) :
    win P hit (pointRule f) h = ∑ m, P h m * hit (f m) h := by
  unfold win
  apply Finset.sum_congr rfl
  intro m _
  rw [inc_point]

theorem freeHit_self [DecidableEq H] (a : H) : freeHit a a = 1 := by
  unfold freeHit
  exact if_pos rfl

theorem freeHit_ne [DecidableEq H] {a h : H} (hne : a ≠ h) : freeHit a h = 0 := by
  unfold freeHit
  exact if_neg hne

theorem pair_left [DecidableEq H] (a b : H) : bitHit (pairBit a b) a = 1 := by
  rw [pairBit_hit]
  exact if_pos (Or.inl rfl)

theorem pair_right [DecidableEq H] (a b : H) : bitHit (pairBit a b) b = 1 := by
  rw [pairBit_hit]
  exact if_pos (Or.inr rfl)

theorem fin_sum_one (N : ℕ) : ∑ _k : Fin N, (1 : ℝ) = (N : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem hits_zero [DecidableEq H] {N : ℕ} (g : Fin N → H) (h : H) (hg : ∀ k, g k ≠ h) :
    ∑ k : Fin N, freeHit (g k) h = 0 :=
  Finset.sum_eq_zero (fun k _ => freeHit_ne (hg k))

theorem hits_all [DecidableEq H] {N : ℕ} (a : H) :
    ∑ _k : Fin N, freeHit a a = (N : ℝ) := by
  rw [freeHit_self]
  exact fin_sum_one N

theorem hits_col {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    ∑ k : Fin N, freeHit (some (some (σ k)) : Option (Option (Fin N))) (some (some i)) = 1 := by
  have fh : ∀ k : Fin N,
      freeHit (some (some k) : Option (Option (Fin N))) (some (some i)) = freeHit k i := by
    intro k
    by_cases hk : k = i
    · simp [freeHit, hk]
    · simp [freeHit, hk]
  have col : ∑ k : Fin N, freeHit k i = 1 := by
    unfold freeHit
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun k _ => fh (σ k))]
  exact (Equiv.sum_comp σ (fun k => freeHit k i)).trans col

theorem quot_exists (a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ r : ℝ, r * c = a :=
  ⟨a / c, ((div_eq_iff hc.ne').mp rfl).symm⟩

/- ### Fixed diameter at or above the target.
   States and symbols share one index type. some (some i) is ordinary, some none is the
   label B with its private symbol, and none is the label C with its private symbol.
   The parameter l is the mass (1-t)/(N-1), w is 1/N and e is the deficit of B. -/

theorem lab_sum {N : ℕ} (G : Option (Option (Fin N)) → ℝ) :
    ∑ h, G h = G none + (G (some none) + ∑ i : Fin N, G (some (some i))) := by
  rw [Fintype.sum_option, Fintype.sum_option]

noncomputable def thrLaw (N : ℕ) (t e l w D : ℝ) :
    Option (Option (Fin N)) → Option (Option (Fin N)) → ℝ
  | none, none => D
  | none, some none => 0
  | none, some (some _) => w * (1 - D)
  | some none, none => 0
  | some none, some none => t - e
  | some none, some (some _) => w * (1 - t + e)
  | some (some _), none => 0
  | some (some _), some none => 0
  | some (some i), some (some k) => if k = i then t else l

theorem thr_c (N : ℕ) (t e l w D : ℝ) (F : Option (Option (Fin N)) → ℝ) :
    ∑ m, thrLaw N t e l w D none m * F m =
      D * F none + w * (1 - D) * ∑ k : Fin N, F (some (some k)) := by
  have whole : ∑ m, thrLaw N t e l w D none m * F m =
      D * F none + ((0 : ℝ) * F (some none) +
        ∑ k : Fin N, w * (1 - D) * F (some (some k))) :=
    lab_sum (fun m => thrLaw N t e l w D none m * F m)
  rw [whole, ← Finset.mul_sum]
  linarith

theorem thr_b (N : ℕ) (t e l w D : ℝ) (F : Option (Option (Fin N)) → ℝ) :
    ∑ m, thrLaw N t e l w D (some none) m * F m =
      (t - e) * F (some none) + w * (1 - t + e) * ∑ k : Fin N, F (some (some k)) := by
  have whole : ∑ m, thrLaw N t e l w D (some none) m * F m =
      (0 : ℝ) * F none + ((t - e) * F (some none) +
        ∑ k : Fin N, w * (1 - t + e) * F (some (some k))) :=
    lab_sum (fun m => thrLaw N t e l w D (some none) m * F m)
  rw [whole, ← Finset.mul_sum]
  linarith

theorem thr_a (N : ℕ) (t e l w D : ℝ) (i : Fin N) (F : Option (Option (Fin N)) → ℝ) :
    ∑ m, thrLaw N t e l w D (some (some i)) m * F m =
      (t - l) * F (some (some i)) + l * ∑ k : Fin N, F (some (some k)) := by
  have whole : ∑ m, thrLaw N t e l w D (some (some i)) m * F m =
      (0 : ℝ) * F none + ((0 : ℝ) * F (some none) +
        ∑ k : Fin N, (if k = i then t else l) * F (some (some k))) :=
    lab_sum (fun m => thrLaw N t e l w D (some (some i)) m * F m)
  have e1 : ∀ k : Fin N, (if k = i then t else l) * F (some (some k)) =
      (if k = i then (t - l) * F (some (some i)) else 0) + l * F (some (some k)) := by
    intro k
    by_cases h : k = i
    · simp only [if_pos h]
      rw [h]
      linarith
    · simp only [if_neg h]
      linarith
  have pull : ∑ k : Fin N, (if k = i then t else l) * F (some (some k)) =
      (t - l) * F (some (some i)) + l * ∑ k : Fin N, F (some (some k)) := by
    rw [Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_add_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ i), Finset.mul_sum]
  rw [whole, pull]
  linarith

theorem thr_rule (N : ℕ) {t e l w D : ℝ} (hw : (N : ℝ) * w = 1) (w0 : 0 ≤ w)
    (hl : l * ((N : ℝ) - 1) = 1 - t) (l0 : 0 ≤ l) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (e0 : 0 ≤ e) (et : e ≤ t) (D0 : 0 ≤ D) (D1 : D ≤ 1) :
    IsRule (thrLaw N t e l w D) := by
  constructor
  · intro g m
    have a1 : 0 ≤ w * (1 - D) := mul_nonneg w0 (by linarith)
    have a2 : 0 ≤ w * (1 - t + e) := mul_nonneg w0 (by linarith)
    have a3 : 0 ≤ t - e := by linarith
    rcases g with _ | _ | i <;> rcases m with _ | _ | k
    · exact D0
    · exact le_rfl
    · exact a1
    · exact le_rfl
    · exact a3
    · exact a2
    · exact le_rfl
    · exact le_rfl
    · change (0 : ℝ) ≤ if k = i then t else l
      exact ite_lower t0 l0
  · intro g
    rcases g with _ | g
    · have h := thr_c N t e l w D (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      rw [fin_sum_one] at h
      exact h.trans (eq_of_scaled (1 - D) hw (by linarith))
    · rcases g with _ | i
      · have h := thr_b N t e l w D (fun _ => (1 : ℝ))
        simp only [mul_one] at h
        rw [fin_sum_one] at h
        exact h.trans (eq_of_scaled (1 - t + e) hw (by linarith))
      · have h := thr_a N t e l w D i (fun _ => (1 : ℝ))
        simp only [mul_one] at h
        rw [fin_sum_one] at h
        exact h.trans (by linarith)

/-- Admissible parameters of the construction. -/
def Params (N : ℕ) (t e l w D : ℝ) : Prop :=
  (N : ℝ) * w = 1 ∧ 0 < w ∧ 0 < l ∧ l ≤ t ∧ l * ((N : ℝ) - 1) = 1 - t ∧ t < 1 ∧
  0 < e ∧ e ≤ t ∧ t ≤ D ∧ D ≤ 1 ∧ 2 ≤ N

theorem thr_is_rule {N : ℕ} {t e l w D : ℝ} (hp : Params N t e l w D) :
    IsRule (thrLaw N t e l w D) := by
  obtain ⟨hw, w0, l0, lt1, hl, t1, e0, et, tD, D1, _⟩ := hp
  have t0 : 0 < t := by linarith
  exact thr_rule N hw w0.le hl l0.le t0.le t1.le e0.le et (by linarith) D1

/- Distances in the construction. -/

noncomputable def thrCommon (N : ℕ) (w D : ℝ) : Option (Option (Fin N)) → ℝ
  | none => 0
  | some none => 0
  | some (some _) => w * (1 - D)

theorem thr_tv_le {N : ℕ} {t e l w D : ℝ} (hp : Params N t e l w D)
    (a b : Option (Option (Fin N))) :
    tv (thrLaw N t e l w D a) (thrLaw N t e l w D b) ≤ D := by
  have hr := thr_is_rule hp
  obtain ⟨hw, w0, l0, lt1, hl, t1, e0, et, tD, D1, _⟩ := hp
  have hg : ∑ m, thrCommon N w D m = 1 - D := by
    have h : ∑ m, thrCommon N w D m =
        (0 : ℝ) + ((0 : ℝ) + ∑ _k : Fin N, w * (1 - D)) := lab_sum (thrCommon N w D)
    rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact eq_of_scaled (1 - D) hw (by linarith)
  have vl : w * (1 - D) ≤ l := by
    have k1 : w * (l * ((N : ℝ) - 1)) = l - l * w := eq_of_scaled l hw (by linarith)
    rw [hl] at k1
    have k2 := mul_le_mul_of_nonneg_left (by linarith : 1 - D ≤ 1 - t) w0.le
    have k3 := mul_nonneg l0.le w0.le
    linarith
  have low : ∀ c m, thrCommon N w D m ≤ thrLaw N t e l w D c m := by
    intro c m
    rcases m with _ | _ | k
    · exact hr.1 c none
    · exact hr.1 c (some none)
    · rcases c with _ | _ | i
      · change w * (1 - D) ≤ w * (1 - D)
        exact le_rfl
      · change w * (1 - D) ≤ w * (1 - t + e)
        exact mul_le_mul_of_nonneg_left (by linarith) w0.le
      · change w * (1 - D) ≤ if k = i then t else l
        exact ite_lower (le_trans vl lt1) vl
  exact tv_common _ _ _ (hr.2 a) (hr.2 b) hg (low a) (low b)

/-- The private symbol of C puts it at distance exactly D from every other label. -/
theorem thr_tv_c {N : ℕ} {t e l w D : ℝ} (hp : Params N t e l w D)
    {b : Option (Option (Fin N))} (hb : b ≠ none) :
    tv (thrLaw N t e l w D none) (thrLaw N t e l w D b) = D := by
  have hr := thr_is_rule hp
  have up := thr_tv_le hp none b
  have s1 : ∑ m, thrLaw N t e l w D none m * freeHit m none = D :=
    inc_free (thrLaw N t e l w D) none none
  have s2 : ∑ m, thrLaw N t e l w D b m * freeHit m none = 0 := by
    rcases b with _ | b
    · exact absurd rfl hb
    · rcases b with _ | i
      · exact inc_free (thrLaw N t e l w D) (some none) none
      · exact inc_free (thrLaw N t e l w D) (some (some i)) none
  have sh : ∑ m, thrLaw N t e l w D none m * freeHit m none -
      tv (thrLaw N t e l w D none) (thrLaw N t e l w D b) ≤
        ∑ m, thrLaw N t e l w D b m * freeHit m none :=
    tv_shift (thrLaw N t e l w D none) (thrLaw N t e l w D b) (fun m => freeHit m none)
      (hr.2 none) (hr.2 b) (fun m => freeHit_nonneg m none) (fun m => freeHit_le_one m none)
  rw [s1, s2] at sh
  exact le_antisymm up (by linarith)

theorem thr_diameter {N : ℕ} {t e l w D : ℝ} (hp : Params N t e l w D) :
    IsDiameter (thrLaw N t e l w D) D := by
  have n4 : (some none : Option (Option (Fin N))) ≠ none := by simp
  exact ⟨thr_tv_le hp, none, some none, thr_tv_c hp n4⟩

theorem thr_perm {N : ℕ} {t e l w D : ℝ} (hp : Params N t e l w D) :
    IsPermDist (thrLaw N t e l w D) D := by
  constructor
  · have hc : 2 ≤ Fintype.card (Option (Option (Fin N))) := by
      rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin]
      omega
    obtain ⟨π, hπ⟩ := exists_derangement (H := Option (Option (Fin N))) hc
    exact ⟨π, hπ, fun h => thr_tv_le hp h (π h)⟩
  · intro π c hπ hd
    have h := hd none
    rw [thr_tv_c hp (hπ none)] at h
    exact h

/- Averages over the ordinary symbols. -/

theorem cap_rows {N : ℕ} {κ : ℝ}
    {F : Option (Option (Fin N)) → Option (Option (Fin N)) → ℝ} (hF : Cap F κ) :
    ∑ k : Fin N, F (some (some k)) none + (∑ k : Fin N, F (some (some k)) (some none) +
      ∑ k : Fin N, ∑ i : Fin N, F (some (some k)) (some (some i))) ≤ (N : ℝ) * κ := by
  have h : ∑ k : Fin N, (F (some (some k)) none + (F (some (some k)) (some none) +
      ∑ i : Fin N, F (some (some k)) (some (some i)))) ≤ ∑ _k : Fin N, κ := by
    apply Finset.sum_le_sum
    intro k _
    exact le_trans (le_of_eq (lab_sum (F (some (some k)))).symm) (hF.2 (some (some k)))
  have r : ∑ _k : Fin N, κ = (N : ℝ) * κ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, r] at h
  exact h

theorem thr_total (N : ℕ) (t e l w D : ℝ)
    (F : Option (Option (Fin N)) → Option (Option (Fin N)) → ℝ) :
    ∑ i : Fin N, ∑ m, thrLaw N t e l w D (some (some i)) m * F m (some (some i)) =
      (t - l) * ∑ i : Fin N, F (some (some i)) (some (some i)) +
        l * ∑ k : Fin N, ∑ i : Fin N, F (some (some k)) (some (some i)) := by
  have h1 : ∀ i : Fin N,
      ∑ m, thrLaw N t e l w D (some (some i)) m * F m (some (some i)) =
        (t - l) * F (some (some i)) (some (some i)) +
          l * ∑ k : Fin N, F (some (some k)) (some (some i)) :=
    fun i => thr_a N t e l w D i (fun m => F m (some (some i)))
  have comm : ∑ i : Fin N, ∑ k : Fin N, F (some (some k)) (some (some i)) =
      ∑ k : Fin N, ∑ i : Fin N, F (some (some k)) (some (some i)) := Finset.sum_comm
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, comm]

theorem avg_arith {n w t l κ G Q B C T : ℝ} (hw : n * w = 1) (w0 : 0 ≤ w) (l0 : 0 ≤ l)
    (lt1 : l ≤ t) (hT : T = (t - l) * G + l * Q) (g1 : G ≤ Q) (g2 : G ≤ n)
    (rows : C + (B + Q) ≤ n * κ) :
    w * T ≤ t * (κ - w * B - w * C) ∧ w * T ≤ (t - l) + l * (κ - w * B - w * C) := by
  have t0 : 0 ≤ t := le_trans l0 lt1
  constructor
  · have b1 : T ≤ t * (n * κ - C - B) := by
      have d1 := mul_le_mul_of_nonneg_left g1 (sub_nonneg.mpr lt1)
      have d2 := mul_le_mul_of_nonneg_left rows t0
      linarith
    have k1 : w * (t * (n * κ - C - B)) = t * (κ - w * B - w * C) :=
      eq_of_scaled (t * κ) hw (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left b1 w0) (le_of_eq k1)
  · have b2 : T ≤ (t - l) * n + l * (n * κ - C - B) := by
      have d1 := mul_le_mul_of_nonneg_left g2 (sub_nonneg.mpr lt1)
      have d2 := mul_le_mul_of_nonneg_left rows l0
      linarith
    have k2 : w * ((t - l) * n + l * (n * κ - C - B)) =
        (t - l) + l * (κ - w * B - w * C) :=
      eq_of_scaled ((t - l) + l * κ) hw (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left b2 w0) (le_of_eq k2)

/-- For an inclusion budget κ, p and g are the average probabilities of including B
    and C at an ordinary symbol. They control every success probability. -/
theorem thr_avg {N : ℕ} {t e l w D κ : ℝ} (hw : (N : ℝ) * w = 1) (w0 : 0 < w)
    (l0 : 0 ≤ l) (lt1 : l ≤ t) (et : e ≤ t) (D0 : 0 ≤ D)
    {F : Option (Option (Fin N)) → Option (Option (Fin N)) → ℝ} (hF : Cap F κ) :
    ∃ p g : ℝ, 0 ≤ p ∧ 0 ≤ g ∧
      w * ∑ i : Fin N, ∑ m, thrLaw N t e l w D (some (some i)) m * F m (some (some i)) ≤
        t * (κ - p - g) ∧
      w * ∑ i : Fin N, ∑ m, thrLaw N t e l w D (some (some i)) m * F m (some (some i)) ≤
        (t - l) + l * (κ - p - g) ∧
      ∑ m, thrLaw N t e l w D (some none) m * F m (some none) ≤
        (t - e) + (1 - t + e) * p ∧
      ∑ m, thrLaw N t e l w D none m * F m none ≤ D + (1 - D) * g := by
  have rows := cap_rows hF
  have total := thr_total N t e l w D F
  have diag : ∑ i : Fin N, F (some (some i)) (some (some i)) ≤
      ∑ k : Fin N, ∑ i : Fin N, F (some (some k)) (some (some i)) := by
    apply Finset.sum_le_sum
    intro k _
    exact Finset.single_le_sum (f := fun i : Fin N => F (some (some k)) (some (some i)))
      (fun i _ => (hF.1 (some (some k)) (some (some i))).1) (Finset.mem_univ k)
  have ones : ∑ i : Fin N, F (some (some i)) (some (some i)) ≤ ∑ _i : Fin N, (1 : ℝ) :=
    Finset.sum_le_sum (fun i _ => (hF.1 (some (some i)) (some (some i))).2)
  rw [fin_sum_one] at ones
  obtain ⟨h1, h2⟩ := avg_arith hw w0.le l0 lt1 total diag ones rows
  have sb : ∑ m, thrLaw N t e l w D (some none) m * F m (some none) =
      (t - e) * F (some none) (some none) +
        w * (1 - t + e) * ∑ k : Fin N, F (some (some k)) (some none) :=
    thr_b N t e l w D (fun m => F m (some none))
  have sc : ∑ m, thrLaw N t e l w D none m * F m none =
      D * F none none + w * (1 - D) * ∑ k : Fin N, F (some (some k)) none :=
    thr_c N t e l w D (fun m => F m none)
  have fb := mul_le_mul_of_nonneg_left (hF.1 (some none) (some none)).2 (sub_nonneg.mpr et)
  have fc := mul_le_mul_of_nonneg_left (hF.1 none none).2 D0
  have pb : 0 ≤ ∑ k : Fin N, F (some (some k)) (some none) :=
    Finset.sum_nonneg (fun k _ => (hF.1 (some (some k)) (some none)).1)
  have pc : 0 ≤ ∑ k : Fin N, F (some (some k)) none :=
    Finset.sum_nonneg (fun k _ => (hF.1 (some (some k)) none).1)
  refine ⟨w * ∑ k : Fin N, F (some (some k)) (some none),
    w * ∑ k : Fin N, F (some (some k)) none, mul_nonneg w0.le pb, mul_nonneg w0.le pc,
    h1, h2, ?_, ?_⟩
  · rw [sb]
    linarith
  · rw [sc]
    linarith

/- Rigidity of standalone optima. -/

/-- Every singleton rule reaching t(1-a) everywhere has average ordinary success at
    most t(1-a). -/
theorem thr_free_rigid {N : ℕ} {t e l w D a : ℝ} (hp : Params N t e l w D)
    (ha : a * (1 + e) = e) {U : Option (Option (Fin N)) → Option (Option (Fin N)) → ℝ}
    (hU : IsRule U) (hx : ∀ h, t * (1 - a) ≤ win (thrLaw N t e l w D) freeHit U h) :
    w * ∑ i : Fin N, win (thrLaw N t e l w D) freeHit U (some (some i)) ≤ t * (1 - a) := by
  obtain ⟨hw, w0, l0, lt1, _, t1, e0, et, tD, _, _⟩ := hp
  have t0 : 0 < t := by linarith
  obtain ⟨p, g, _, g0, h1, _, h3, _⟩ :=
    thr_avg (D := D) hw w0 l0.le lt1 et (by linarith) (free_cap hU)
  have h5 : t * (1 - a) ≤ (t - e) + (1 - t + e) * p := le_trans (hx (some none)) h3
  have b0 : 0 < 1 - t + e := by linarith
  have pa : a ≤ p := le_of_mul_le_mul_right
    (by linarith : a * (1 - t + e) ≤ p * (1 - t + e)) b0
  have h6 : t * (1 - p - g) ≤ t * (1 - a) :=
    mul_le_mul_of_nonneg_left (by linarith) t0.le
  exact le_trans h1 h6

/-- The matching statement for assisted rules at the balanced level t + lδ. -/
theorem thr_bit_rigid {N : ℕ} {t e l w D β γ δ : ℝ} (hp : Params N t e l w D)
    (hsum : β + γ + δ = 1) (hB : t - e + (1 - t + e) * β = t + l * δ)
    (hC : γ = 0 ∨ (0 < 1 - D ∧ t + l * δ = D + (1 - D) * γ))
    {V : Option (Option (Fin N)) → Bit (Option (Option (Fin N))) → ℝ} (hV : IsRule V)
    (hy : ∀ h, t + l * δ ≤ win (thrLaw N t e l w D) bitHit V h) :
    w * ∑ i : Fin N, win (thrLaw N t e l w D) bitHit V (some (some i)) ≤ t + l * δ := by
  obtain ⟨hw, w0, l0, lt1, _, t1, e0, et, tD, _, _⟩ := hp
  have t0 : 0 < t := by linarith
  obtain ⟨p, g, _, g0, _, h2, h3, h4⟩ :=
    thr_avg (D := D) hw w0 l0.le lt1 et (by linarith) (bit_cap hV)
  have h5 : t + l * δ ≤ (t - e) + (1 - t + e) * p := le_trans (hy (some none)) h3
  have h6 : t + l * δ ≤ D + (1 - D) * g := le_trans (hy none) h4
  have b0 : 0 < 1 - t + e := by linarith
  have pb : β ≤ p := le_of_mul_le_mul_right
    (by linarith : β * (1 - t + e) ≤ p * (1 - t + e)) b0
  have pg : γ ≤ g := by
    rcases hC with hz | hz
    · linarith
    · obtain ⟨c0, hc⟩ := hz
      exact le_of_mul_le_mul_right (by linarith : γ * (1 - D) ≤ g * (1 - D)) c0
  have h7 : l * (2 - p - g) ≤ l * (1 + δ) :=
    mul_le_mul_of_nonneg_left (by linarith) l0.le
  have h8 : (t - l) + l * (2 - p - g) ≤ t + l * δ := by linarith
  exact le_trans h2 h8

/- Explicit rules. -/

/-- Answer correctly at private symbols and use g at ordinary symbols. -/
def ans {N : ℕ} (g : Fin N → Option (Option (Fin N))) :
    Option (Option (Fin N)) → Option (Option (Fin N))
  | none => none
  | some none => some none
  | some (some k) => g k

/-- Ask for the observed ordinary label against g, and for B against C otherwise. -/
def askPair {N : ℕ} (g : Fin N → Option (Option (Fin N))) :
    Option (Option (Fin N)) → Bit (Option (Option (Fin N)))
  | none => pairBit none (some none)
  | some none => pairBit none (some none)
  | some (some k) => pairBit (some (some k)) (g k)

theorem ans_win (N : ℕ) (t e l w D : ℝ) (g : Fin N → Option (Option (Fin N))) :
    (∀ i : Fin N, win (thrLaw N t e l w D) freeHit (pointRule (ans g)) (some (some i)) =
      (t - l) * freeHit (g i) (some (some i)) +
        l * ∑ k : Fin N, freeHit (g k) (some (some i))) ∧
    win (thrLaw N t e l w D) freeHit (pointRule (ans g)) (some none) =
      (t - e) + w * (1 - t + e) * ∑ k : Fin N, freeHit (g k) (some none) ∧
    win (thrLaw N t e l w D) freeHit (pointRule (ans g)) none =
      D + w * (1 - D) * ∑ k : Fin N, freeHit (g k) none := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (win_point (thrLaw N t e l w D) freeHit (ans g) (some (some i))).trans
      (thr_a N t e l w D i (fun m => freeHit (ans g m) (some (some i))))
  · have h : win (thrLaw N t e l w D) freeHit (pointRule (ans g)) (some none) =
        (t - e) * freeHit (some none : Option (Option (Fin N))) (some none) +
          w * (1 - t + e) * ∑ k : Fin N, freeHit (g k) (some none) :=
      (win_point (thrLaw N t e l w D) freeHit (ans g) (some none)).trans
        (thr_b N t e l w D (fun m => freeHit (ans g m) (some none)))
    rw [h, freeHit_self, mul_one]
  · have h : win (thrLaw N t e l w D) freeHit (pointRule (ans g)) none =
        D * freeHit (none : Option (Option (Fin N))) none +
          w * (1 - D) * ∑ k : Fin N, freeHit (g k) none :=
      (win_point (thrLaw N t e l w D) freeHit (ans g) none).trans
        (thr_c N t e l w D (fun m => freeHit (ans g m) none))
    rw [h, freeHit_self, mul_one]

theorem pair_win (N : ℕ) (t e l w D : ℝ) (g : Fin N → Option (Option (Fin N)))
    (hg : ∀ k : Fin N, (some (some k) : Option (Option (Fin N))) ≠ g k) :
    (∀ i : Fin N, win (thrLaw N t e l w D) bitHit (pointRule (askPair g)) (some (some i)) =
      t + l * ∑ k : Fin N, freeHit (g k) (some (some i))) ∧
    win (thrLaw N t e l w D) bitHit (pointRule (askPair g)) (some none) =
      (t - e) + w * (1 - t + e) * ∑ k : Fin N, freeHit (g k) (some none) ∧
    win (thrLaw N t e l w D) bitHit (pointRule (askPair g)) none =
      D + w * (1 - D) * ∑ k : Fin N, freeHit (g k) none := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h : win (thrLaw N t e l w D) bitHit (pointRule (askPair g)) (some (some i)) =
        (t - l) * bitHit (pairBit (some (some i)) (g i)) (some (some i)) +
          l * ∑ k : Fin N, bitHit (pairBit (some (some k)) (g k)) (some (some i)) :=
      (win_point (thrLaw N t e l w D) bitHit (askPair g) (some (some i))).trans
        (thr_a N t e l w D i (fun m => bitHit (askPair g m) (some (some i))))
    have c : ∀ k : Fin N, bitHit (pairBit (some (some k)) (g k)) (some (some i)) =
        freeHit (some (some k)) (some (some i)) + freeHit (g k) (some (some i)) :=
      fun k => pairBit_add (hg k) (some (some i))
    have z : ∑ k : Fin N,
        freeHit (some (some k) : Option (Option (Fin N))) (some (some i)) = 1 :=
      hits_col (Equiv.refl (Fin N)) i
    rw [h, pair_left, Finset.sum_congr rfl (fun k _ => c k), Finset.sum_add_distrib, z]
    linarith
  · have h : win (thrLaw N t e l w D) bitHit (pointRule (askPair g)) (some none) =
        (t - e) * bitHit (pairBit (none : Option (Option (Fin N))) (some none)) (some none) +
          w * (1 - t + e) *
            ∑ k : Fin N, bitHit (pairBit (some (some k)) (g k)) (some none) :=
      (win_point (thrLaw N t e l w D) bitHit (askPair g) (some none)).trans
        (thr_b N t e l w D (fun m => bitHit (askPair g m) (some none)))
    have c : ∀ k : Fin N, bitHit (pairBit (some (some k)) (g k)) (some none) =
        freeHit (g k) (some none) := by
      intro k
      have ne : (some (some k) : Option (Option (Fin N))) ≠ some none := by simp
      rw [pairBit_add (hg k), freeHit_ne ne, zero_add]
    rw [h, pair_right, mul_one, Finset.sum_congr rfl (fun k _ => c k)]
  · have h : win (thrLaw N t e l w D) bitHit (pointRule (askPair g)) none =
        D * bitHit (pairBit (none : Option (Option (Fin N))) (some none)) none +
          w * (1 - D) * ∑ k : Fin N, bitHit (pairBit (some (some k)) (g k)) none :=
      (win_point (thrLaw N t e l w D) bitHit (askPair g) none).trans
        (thr_c N t e l w D (fun m => bitHit (askPair g m) none))
    have c : ∀ k : Fin N, bitHit (pairBit (some (some k)) (g k)) none =
        freeHit (g k) none := by
      intro k
      have ne : (some (some k) : Option (Option (Fin N))) ≠ none := by simp
      rw [pairBit_add (hg k), freeHit_ne ne, zero_add]
    rw [h, pair_left, mul_one, Finset.sum_congr rfl (fun k _ => c k)]

/-- Answer B with probability a at every ordinary symbol. -/
theorem thr_free_exists (N : ℕ) (t e l w D : ℝ) {a : ℝ} (hw : (N : ℝ) * w = 1)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    ∃ U : Option (Option (Fin N)) → Option (Option (Fin N)) → ℝ, IsRule U ∧
      (∀ i : Fin N, win (thrLaw N t e l w D) freeHit U (some (some i)) = t * (1 - a)) ∧
      win (thrLaw N t e l w D) freeHit U (some none) = (t - e) + (1 - t + e) * a ∧
      win (thrLaw N t e l w D) freeHit U none = D := by
  obtain ⟨f1, f2, f3⟩ := ans_win N t e l w D (fun k : Fin N => some (some k))
  obtain ⟨g1, g2, g3⟩ := ans_win N t e l w D (fun _ : Fin N => some none)
  have n1 : ∀ k : Fin N, (some (some k) : Option (Option (Fin N))) ≠ some none :=
    fun k => by simp
  have n2 : ∀ k : Fin N, (some (some k) : Option (Option (Fin N))) ≠ none :=
    fun k => by simp
  have n4 : (some none : Option (Option (Fin N))) ≠ none := by simp
  have zc : ∀ x h : Option (Option (Fin N)), x ≠ h → ∑ _k : Fin N, freeHit x h = 0 :=
    fun x h hh => hits_zero (fun _ : Fin N => x) h (fun _ => hh)
  have F1 : ∀ i : Fin N, win (thrLaw N t e l w D) freeHit
      (pointRule (ans (fun k : Fin N => some (some k)))) (some (some i)) = t := by
    intro i
    have z : ∑ k : Fin N,
        freeHit (some (some k) : Option (Option (Fin N))) (some (some i)) = 1 :=
      hits_col (Equiv.refl (Fin N)) i
    rw [f1 i, freeHit_self, z]
    linarith
  have F2 : win (thrLaw N t e l w D) freeHit
      (pointRule (ans (fun k : Fin N => some (some k)))) (some none) = t - e := by
    rw [f2, hits_zero _ _ n1]
    linarith
  have F3 : win (thrLaw N t e l w D) freeHit
      (pointRule (ans (fun k : Fin N => some (some k)))) none = D := by
    rw [f3, hits_zero _ _ n2]
    linarith
  have G1 : ∀ i : Fin N, win (thrLaw N t e l w D) freeHit
      (pointRule (ans (fun _ : Fin N => some none))) (some (some i)) = 0 := by
    intro i
    rw [g1 i, zc _ _ (Ne.symm (n1 i)), freeHit_ne (Ne.symm (n1 i))]
    linarith
  have G2 : win (thrLaw N t e l w D) freeHit
      (pointRule (ans (fun _ : Fin N => some none))) (some none) = 1 := by
    rw [g2, hits_all]
    exact eq_of_scaled (1 - t + e) hw (by linarith)
  have G3 : win (thrLaw N t e l w D) freeHit
      (pointRule (ans (fun _ : Fin N => some none))) none = D := by
    rw [g3, zc _ _ n4]
    linarith
  refine ⟨mix (1 - a) a 0 (pointRule (ans (fun k : Fin N => some (some k))))
    (pointRule (ans (fun _ : Fin N => some none)))
    (pointRule (ans (fun _ : Fin N => some none))),
    mix_rule (by linarith) a0 le_rfl (by linarith) (pointRule_rule _) (pointRule_rule _)
      (pointRule_rule _), ?_, ?_, ?_⟩
  · intro i
    rw [win_mix, F1, G1]
    linarith
  · rw [win_mix, F2, G2]
    linarith
  · rw [win_mix, F3, G3]
    linarith

/-- At ordinary symbol i pair the observed label with B, C or another ordinary label,
    with probabilities β, γ and δ. -/
theorem thr_bit_exists (N : ℕ) (hN : 2 ≤ N) (t e l w D : ℝ) {β γ δ : ℝ}
    (hw : (N : ℝ) * w = 1) (β0 : 0 ≤ β) (γ0 : 0 ≤ γ) (δ0 : 0 ≤ δ) (hsum : β + γ + δ = 1) :
    ∃ V : Option (Option (Fin N)) → Bit (Option (Option (Fin N))) → ℝ, IsRule V ∧
      (∀ i : Fin N, win (thrLaw N t e l w D) bitHit V (some (some i)) = t + l * δ) ∧
      win (thrLaw N t e l w D) bitHit V (some none) = (t - e) + (1 - t + e) * β ∧
      win (thrLaw N t e l w D) bitHit V none = D + (1 - D) * γ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin N), ∀ i, σ i ≠ i :=
    ⟨shift N hN, shift_ne N hN⟩
  have n1 : ∀ k : Fin N, (some (some k) : Option (Option (Fin N))) ≠ some none :=
    fun k => by simp
  have n2 : ∀ k : Fin N, (some (some k) : Option (Option (Fin N))) ≠ none :=
    fun k => by simp
  have n4 : (some none : Option (Option (Fin N))) ≠ none := by simp
  have n5 : ∀ k : Fin N,
      (some (some k) : Option (Option (Fin N))) ≠ some (some (σ k)) := by
    intro k hh
    have q : some k = some (σ k) := Option.some.inj hh
    exact hσ k (Option.some.inj q).symm
  have zc : ∀ x h : Option (Option (Fin N)), x ≠ h → ∑ _k : Fin N, freeHit x h = 0 :=
    fun x h hh => hits_zero (fun _ : Fin N => x) h (fun _ => hh)
  obtain ⟨b1, b2, b3⟩ := pair_win N t e l w D (fun _ : Fin N => some none) n1
  obtain ⟨c1, c2, c3⟩ := pair_win N t e l w D (fun _ : Fin N => none) n2
  obtain ⟨d1, d2, d3⟩ := pair_win N t e l w D (fun k : Fin N => some (some (σ k))) n5
  have B1 : ∀ i : Fin N, win (thrLaw N t e l w D) bitHit
      (pointRule (askPair (fun _ : Fin N => some none))) (some (some i)) = t := by
    intro i
    rw [b1 i, zc _ _ (Ne.symm (n1 i))]
    linarith
  have B2 : win (thrLaw N t e l w D) bitHit
      (pointRule (askPair (fun _ : Fin N => some none))) (some none) = 1 := by
    rw [b2, hits_all]
    exact eq_of_scaled (1 - t + e) hw (by linarith)
  have B3 : win (thrLaw N t e l w D) bitHit
      (pointRule (askPair (fun _ : Fin N => some none))) none = D := by
    rw [b3, zc _ _ n4]
    linarith
  have C1 : ∀ i : Fin N, win (thrLaw N t e l w D) bitHit
      (pointRule (askPair (fun _ : Fin N => none))) (some (some i)) = t := by
    intro i
    rw [c1 i, zc _ _ (Ne.symm (n2 i))]
    linarith
  have C2 : win (thrLaw N t e l w D) bitHit
      (pointRule (askPair (fun _ : Fin N => none))) (some none) = t - e := by
    rw [c2, zc _ _ (Ne.symm n4)]
    linarith
  have C3 : win (thrLaw N t e l w D) bitHit
      (pointRule (askPair (fun _ : Fin N => none))) none = 1 := by
    rw [c3, hits_all]
    exact eq_of_scaled (1 - D) hw (by linarith)
  have S1 : ∀ i : Fin N, win (thrLaw N t e l w D) bitHit
      (pointRule (askPair (fun k : Fin N => some (some (σ k))))) (some (some i)) = t + l := by
    intro i
    rw [d1 i, hits_col σ i]
    linarith
  have S2 : win (thrLaw N t e l w D) bitHit
      (pointRule (askPair (fun k : Fin N => some (some (σ k))))) (some none) = t - e := by
    rw [d2, hits_zero _ _ (fun k : Fin N => n1 (σ k))]
    linarith
  have S3 : win (thrLaw N t e l w D) bitHit
      (pointRule (askPair (fun k : Fin N => some (some (σ k))))) none = D := by
    rw [d3, hits_zero _ _ (fun k : Fin N => n2 (σ k))]
    linarith
  refine ⟨mix β γ δ (pointRule (askPair (fun _ : Fin N => some none)))
    (pointRule (askPair (fun _ : Fin N => none)))
    (pointRule (askPair (fun k : Fin N => some (some (σ k))))),
    mix_rule β0 γ0 δ0 hsum (pointRule_rule _) (pointRule_rule _) (pointRule_rule _),
    ?_, ?_, ?_⟩
  · intro i
    rw [win_mix, B1, C1, S1]
    exact eq_of_scaled t hsum (by linarith)
  · rw [win_mix, B2, C2, S2]
    exact eq_of_scaled (t - e) hsum (by linarith)
  · rw [win_mix, B3, C3, S3]
    exact eq_of_scaled D hsum (by linarith)

/-- Balanced assisted probabilities. C needs extra inclusion only when D is below
    the level attained by balancing the ordinary labels against B. -/
theorem balance {t e l b c D : ℝ} (l0 : 0 < l) (e0 : 0 ≤ e) (be : e ≤ b) (b0 : 0 < b)
    (c0 : 0 ≤ c) (tD : t ≤ D) (hb : t - e + b = 1) (hc : D + c = 1) :
    ∃ β γ δ : ℝ, 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ β + γ + δ = 1 ∧
      t - e + b * β = t + l * δ ∧ t + l * δ ≤ D + c * γ ∧
      (γ = 0 ∨ (0 < c ∧ t + l * δ = D + c * γ)) := by
  have s0 : 0 < b + l := by linarith
  obtain ⟨δ, hδ⟩ := quot_exists (b - e) s0
  have d0 : 0 ≤ δ :=
    le_of_mul_le_mul_right (by linarith : 0 * (b + l) ≤ δ * (b + l)) s0
  have d1 : δ ≤ 1 :=
    le_of_mul_le_mul_right (by linarith : δ * (b + l) ≤ 1 * (b + l)) s0
  by_cases h : t + l * δ ≤ D
  · exact ⟨1 - δ, 0, δ, by linarith, le_rfl, d0, by linarith, by linarith, by linarith,
      Or.inl rfl⟩
  · have h' : D < t + l * δ := not_le.mp h
    have bd := mul_nonneg b0.le d0
    have c1 : 0 < c := by linarith
    have bc := mul_pos b0 c1
    have lc := mul_pos l0 c1
    have lb := mul_pos l0 b0
    have S0 : 0 < b * c + l * c + l * b := by linarith
    obtain ⟨v, hv⟩ :=
      quot_exists (l * b * c + t * (b * c) + (t - e) * (l * c) + D * (l * b)) S0
    have vD : D ≤ v := by
      have m1 := mul_le_mul_of_nonneg_right h'.le s0.le
      have m2 : l * (δ * (b + l)) = l * (b - e) := by rw [hδ]
      have m3 : D * (b + l) ≤ t * (b + l) + l * (b - e) := by linarith
      have m4 := mul_le_mul_of_nonneg_left m3 c0
      exact le_of_mul_le_mul_right
        (by linarith : D * (b * c + l * c + l * b) ≤ v * (b * c + l * c + l * b)) S0
    obtain ⟨β, hβ⟩ := quot_exists (v - (t - e)) b0
    obtain ⟨γ, hγ⟩ := quot_exists (v - D) c1
    obtain ⟨η, hη⟩ := quot_exists (v - t) l0
    have β0 : 0 ≤ β := le_of_mul_le_mul_right (by linarith : 0 * b ≤ β * b) b0
    have γ0 : 0 ≤ γ := le_of_mul_le_mul_right (by linarith : 0 * c ≤ γ * c) c1
    have η0 : 0 ≤ η := le_of_mul_le_mul_right (by linarith : 0 * l ≤ η * l) l0
    have q1 : β * b * (l * c) = (v - (t - e)) * (l * c) := by rw [hβ]
    have q2 : γ * c * (l * b) = (v - D) * (l * b) := by rw [hγ]
    have q3 : η * l * (b * c) = (v - t) * (b * c) := by rw [hη]
    have P0 : 0 < l * b * c := mul_pos lb c1
    have total : β + γ + η = 1 := le_antisymm
      (le_of_mul_le_mul_right
        (by linarith : (β + γ + η) * (l * b * c) ≤ 1 * (l * b * c)) P0)
      (le_of_mul_le_mul_right
        (by linarith : 1 * (l * b * c) ≤ (β + γ + η) * (l * b * c)) P0)
    exact ⟨β, γ, η, β0, γ0, η0, total, by linarith, by linarith,
      Or.inr ⟨c1, by linarith⟩⟩

/- Exact values and purchase probabilities. -/

theorem thr_value_free {N : ℕ} {t e l w D a : ℝ} (hp : Params N t e l w D)
    (ha : a * (1 + e) = e) : IsValue (thrLaw N t e l w D) freeHit (t * (1 - a)) := by
  have hp' := hp
  obtain ⟨hw, w0, l0, lt1, _, t1, e0, et, tD, _, _⟩ := hp'
  have t0 : 0 < t := by linarith
  have q0 : 0 < 1 + e := by linarith
  have a0 : 0 ≤ a :=
    le_of_mul_le_mul_right (by linarith : 0 * (1 + e) ≤ a * (1 + e)) q0
  have a1 : a ≤ 1 :=
    le_of_mul_le_mul_right (by linarith : a * (1 + e) ≤ 1 * (1 + e)) q0
  constructor
  · obtain ⟨U, hU, u1, u2, u3⟩ := thr_free_exists N t e l w D hw a0 a1
    refine ⟨U, hU, ?_⟩
    intro g
    rcases g with _ | g
    · have p := mul_nonneg t0.le a0
      linarith
    · rcases g with _ | i
      · linarith
      · exact le_of_eq (u1 i).symm
  · intro R u hR hu
    refine not_lt.mp (fun hlt => ?_)
    have r := thr_free_rigid hp ha hR (fun h => le_trans hlt.le (hu h))
    have low : u ≤ w * ∑ i : Fin N, win (thrLaw N t e l w D) freeHit R (some (some i)) :=
      scale_down hw w0 _ _ (lower_sum (fun i : Fin N => hu (some (some i))))
    linarith

theorem thr_value_bit {N : ℕ} {t e l w D β γ δ : ℝ} (hp : Params N t e l w D)
    (β0 : 0 ≤ β) (γ0 : 0 ≤ γ) (δ0 : 0 ≤ δ) (hsum : β + γ + δ = 1)
    (hB : t - e + (1 - t + e) * β = t + l * δ) (hD : t + l * δ ≤ D + (1 - D) * γ)
    (hC : γ = 0 ∨ (0 < 1 - D ∧ t + l * δ = D + (1 - D) * γ)) :
    IsValue (thrLaw N t e l w D) bitHit (t + l * δ) := by
  have hp' := hp
  obtain ⟨hw, w0, _, _, _, _, _, _, _, _, hN⟩ := hp'
  constructor
  · obtain ⟨V, hV, v1, v2, v3⟩ := thr_bit_exists N hN t e l w D hw β0 γ0 δ0 hsum
    refine ⟨V, hV, ?_⟩
    intro g
    rcases g with _ | g
    · linarith
    · rcases g with _ | i
      · linarith
      · exact le_of_eq (v1 i).symm
  · intro R u hR hu
    refine not_lt.mp (fun hlt => ?_)
    have r := thr_bit_rigid hp hsum hB hC hR (fun h => le_trans hlt.le (hu h))
    have low : u ≤ w * ∑ i : Fin N, win (thrLaw N t e l w D) bitHit R (some (some i)) :=
      scale_down hw w0 _ _ (lower_sum (fun i : Fin N => hu (some (some i))))
    linarith

/-- The exact joint purchase probability is e/(1-t+e). -/
theorem thr_joint {N : ℕ} {t e l w D j : ℝ} (hp : Params N t e l w D)
    (hj : j * (1 - t + e) = e) : IsJoint (thrLaw N t e l w D) t j := by
  obtain ⟨hw, w0, l0, lt1, _, t1, e0, et, tD, _, hN⟩ := hp
  have t0 : 0 < t := by linarith
  have b0 : 0 < 1 - t + e := by linarith
  have j0 : 0 ≤ j := le_of_mul_le_mul_right
    (by linarith : 0 * (1 - t + e) ≤ j * (1 - t + e)) b0
  have j1 : j ≤ 1 := le_of_mul_le_mul_right
    (by linarith : j * (1 - t + e) ≤ 1 * (1 - t + e)) b0
  constructor
  · obtain ⟨U, hU, u1, u2, u3⟩ :=
      thr_free_exists N t e l w D hw (le_refl (0 : ℝ)) zero_le_one
    obtain ⟨V, hV, v1, v2, v3⟩ := thr_bit_exists N hN t e l w D (β := 1) (γ := 0) (δ := 0)
      hw zero_le_one (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (by linarith)
    refine ⟨U, V, hU, hV, j0, j1, ?_⟩
    intro g
    rcases g with _ | g
    · rw [u3, v3]
      linarith
    · rcases g with _ | i
      · rw [u2, v2]
        linarith
      · rw [u1 i, v1 i]
        linarith
  · intro U V q hU hV hf
    obtain ⟨q0, q1, hq⟩ := hf
    have cap := cap_mix (free_cap hU) (bit_cap hV) q0 q1
    obtain ⟨p, g, _, g0, h1, _, h3, _⟩ :=
      thr_avg (D := D) hw w0 l0.le lt1 et (by linarith) cap
    have hq' : ∀ h, t ≤ ∑ m, thrLaw N t e l w D h m *
        ((1 - q) * inc freeHit U m h + q * inc bitHit V m h) := fun h =>
      le_trans (hq h) (le_of_eq (sum_mix (thrLaw N t e l w D h)
        (fun m => inc freeHit U m h) (fun m => inc bitHit V m h) (1 - q) q).symm)
    have h5 : t ≤ (t - e) + (1 - t + e) * p := le_trans (hq' (some none)) h3
    have low : t ≤ w * ∑ i : Fin N, ∑ m, thrLaw N t e l w D (some (some i)) m *
        ((1 - q) * inc freeHit U m (some (some i)) +
          q * inc bitHit V m (some (some i))) :=
      scale_down hw w0 _ _ (lower_sum (fun i : Fin N => hq' (some (some i))))
    have h6 : t ≤ t * ((1 - q) * 1 + q * 2 - p - g) := le_trans low h1
    have h7 : 1 ≤ (1 - q) * 1 + q * 2 - p - g := le_of_mul_le_mul_left
      (by linarith : t * 1 ≤ t * ((1 - q) * 1 + q * 2 - p - g)) t0
    have h8 : j ≤ p := le_of_mul_le_mul_right
      (by linarith : j * (1 - t + e) ≤ p * (1 - t + e)) b0
    linarith

/-- The exact separate purchase probability is (t-x)/(y-x). -/
theorem thr_separate {N : ℕ} {t e l w D a β γ δ s : ℝ} (hp : Params N t e l w D)
    (ha : a * (1 + e) = e) (β0 : 0 ≤ β) (γ0 : 0 ≤ γ) (δ0 : 0 ≤ δ) (hsum : β + γ + δ = 1)
    (hB : t - e + (1 - t + e) * β = t + l * δ) (hD : t + l * δ ≤ D + (1 - D) * γ)
    (hC : γ = 0 ∨ (0 < 1 - D ∧ t + l * δ = D + (1 - D) * γ))
    (hs : s * (l * δ + t * a) = t * a) :
    IsSeparate (thrLaw N t e l w D) (t * (1 - a)) (t + l * δ) t s := by
  have vx := thr_value_free hp ha
  have vy := thr_value_bit hp β0 γ0 δ0 hsum hB hD hC
  have hp' := hp
  obtain ⟨hw, w0, l0, lt1, _, _, e0, _, _, _, _⟩ := hp'
  have t0 : 0 < t := by linarith
  have q0 : 0 ≤ 1 + e := by linarith
  have a0 : 0 < a :=
    lt_of_mul_lt_mul_right (by linarith : 0 * (1 + e) < a * (1 + e)) q0
  have ld := mul_nonneg l0.le δ0
  have ta := mul_pos t0 a0
  have z0 : 0 < l * δ + t * a := by linarith
  have s0 : 0 ≤ s := le_of_mul_le_mul_right
    (by linarith : 0 * (l * δ + t * a) ≤ s * (l * δ + t * a)) z0
  have s1 : s ≤ 1 := le_of_mul_le_mul_right
    (by linarith : s * (l * δ + t * a) ≤ 1 * (l * δ + t * a)) z0
  constructor
  · obtain ⟨U, hU, hu⟩ := vx.1
    obtain ⟨V, hV, hv⟩ := vy.1
    refine ⟨U, V, hU, hV, hu, hv, s0, s1, ?_⟩
    intro h
    have p1 := mul_le_mul_of_nonneg_left (hu h) (sub_nonneg.mpr s1)
    have p2 := mul_le_mul_of_nonneg_left (hv h) s0
    linarith
  · intro U V q hU hV hx hy hf
    obtain ⟨r0, r1, hq⟩ := hf
    have k1 := thr_free_rigid hp ha hU hx
    have k2 := thr_bit_rigid hp hsum hB hC hV hy
    have l2 : (N : ℝ) * t ≤ ∑ i : Fin N,
        ((1 - q) * win (thrLaw N t e l w D) freeHit U (some (some i)) +
          q * win (thrLaw N t e l w D) bitHit V (some (some i))) :=
      lower_sum (fun i : Fin N => hq (some (some i)))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at l2
    have c := scale_down hw w0 _ _ l2
    have m1 := mul_le_mul_of_nonneg_left k1 (sub_nonneg.mpr r1)
    have m2 := mul_le_mul_of_nonneg_left k2 r0
    exact le_of_mul_le_mul_right
      (by linarith : s * (l * δ + t * a) ≤ q * (l * δ + t * a)) z0

/-- Explicit rates when e = u and l = (1-t)u^2. -/
theorem thr_rates {t u a l δ s j K : ℝ} (t0 : 0 < t) (t1 : t < 1) (u0 : 0 < u) (u1 : u ≤ 1)
    (K1 : 1 ≤ K) (small : 3 * (u * K) ≤ t * (1 - t)) (hl : l = (1 - t) * (u * u))
    (ha : a * (1 + u) = u) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hj : j * (1 - t + u) = u)
    (hs : s * (l * δ + t * a) = t * a) :
    0 < j ∧ K ≤ s / j ∧ 1 - 1 / K ≤ s - j := by
  have v0 : 0 < 1 - t := by linarith
  have q0 : 0 < 1 + u := by linarith
  have T0 : 0 < t * (1 - t) := mul_pos t0 v0
  have K0 : 0 < K := by linarith
  have a0 : 0 < a :=
    lt_of_mul_lt_mul_right (by linarith : 0 * (1 + u) < a * (1 + u)) q0.le
  have l0 : 0 ≤ l := by
    rw [hl]
    exact mul_nonneg v0.le (mul_nonneg u0.le u0.le)
  have j0 : 0 < j := lt_of_mul_lt_mul_right
    (by linarith : 0 * (1 - t + u) < j * (1 - t + u)) (by linarith)
  have ld := mul_nonneg l0 δ0
  have z0 : 0 < l * δ + t * a := by
    have p := mul_pos t0 a0
    linarith
  have s1 : s ≤ 1 := by
    exact le_of_mul_le_mul_right
      (by linarith : s * (l * δ + t * a) ≤ 1 * (l * δ + t * a)) z0
  have r0 : 0 ≤ 1 - s := by linarith
  have sa : (1 - s) * (t * a) ≤ l := by
    have p1 := mul_nonneg r0 ld
    have p2 := mul_le_mul_of_nonneg_left δ1 l0
    linarith
  have m := mul_le_mul_of_nonneg_right sa q0.le
  have k : (1 - s) * (t * a) * (1 + u) = (1 - s) * t * u :=
    eq_of_scaled ((1 - s) * t) ha (by linarith)
  rw [hl] at m
  have st : (1 - s) * t ≤ (1 - t) * u * (1 + u) := le_of_mul_le_mul_right
    (by linarith : (1 - s) * t * u ≤ (1 - t) * u * (1 + u) * u) u0
  have s2 : (1 - s) * (t * (1 - t)) ≤ 2 * u := by
    have p1 := mul_nonneg (mul_nonneg r0 t0.le) t0.le
    have p2 := mul_le_mul_of_nonneg_left u1 u0.le
    have p3 := mul_nonneg t0.le (mul_nonneg u0.le q0.le)
    linarith
  have j2 : j * (t * (1 - t)) ≤ u := by
    have p1 := mul_nonneg (mul_nonneg j0.le u0.le) t0.le
    have p2 : t * (j * (1 - t + u)) = t * u := by rw [hj]
    have p3 := mul_le_mul_of_nonneg_right t1.le u0.le
    linarith
  have uk := mul_le_mul_of_nonneg_left K1 u0.le
  have kj : K * j ≤ s := by
    have p := mul_le_mul_of_nonneg_left j2 K0.le
    exact le_of_mul_le_mul_right
      (by linarith : K * j * (t * (1 - t)) ≤ s * (t * (1 - t))) T0
  have dk : (1 - s + j) * K ≤ 1 := by
    have p := mul_le_mul_of_nonneg_right
      (by linarith : (1 - s + j) * (t * (1 - t)) ≤ 3 * u) K0.le
    exact le_of_mul_le_mul_right
      (by linarith : (1 - s + j) * K * (t * (1 - t)) ≤ 1 * (t * (1 - t))) T0
  have f : 1 - s + j ≤ 1 / K := (le_div_iff₀ K0).mpr dk
  exact ⟨j0, (le_div_iff₀ j0).mpr kj, by linarith⟩

/-- Diameter control fails at and above the target. For every fixed 0 < t < 1 and every
    D in [t,1], including D = t, all sufficiently large instances with N = k^2 + 1
    ordinary labels and B deficit 1/k have diameter and permutation distance exactly D,
    ratio at least K and saving at least 1 - 1/K. All four optima are attained. -/
theorem threshold_unbounded {t D K : ℝ} (t0 : 0 < t) (t1 : t < 1) (tD : t ≤ D) (D1 : D ≤ 1)
    (K1 : 1 ≤ K) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      ∃ (P : Option (Option (Fin (k * k + 1))) → Option (Option (Fin (k * k + 1))) → ℝ)
        (x y j s : ℝ),
        IsRule P ∧ IsDiameter P D ∧ IsPermDist P D ∧ IsValue P freeHit x ∧
        IsValue P bitHit y ∧ x < t ∧ t ≤ y ∧ IsJoint P t j ∧ IsSeparate P x y t s ∧
        0 < j ∧ K ≤ s / j ∧ 1 - 1 / K ≤ s - j := by
  have T0 : 0 < t * (1 - t) := mul_pos t0 (sub_pos.mpr t1)
  obtain ⟨r, hr⟩ := quot_exists (3 * K) T0
  obtain ⟨k0, hk0⟩ := exists_nat_gt r
  refine ⟨k0, fun k hk => ?_⟩
  have kc : (k0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have kr : r ≤ (k : ℝ) := le_trans hk0.le kc
  have c1 := mul_le_mul_of_nonneg_right kr T0.le
  have c2 : 3 * K ≤ (k : ℝ) * (t * (1 - t)) := by linarith
  have kpos : (0 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right
    (by linarith : 0 * (t * (1 - t)) < (k : ℝ) * (t * (1 - t))) T0.le
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (k : ℝ) * u = 1 := ⟨1 / (k : ℝ), mul_one_div_cancel kpos.ne'⟩
  have u0 : 0 < u :=
    lt_of_mul_lt_mul_right (by linarith : 0 * (k : ℝ) < u * (k : ℝ)) kpos.le
  have small : 3 * (u * K) ≤ t * (1 - t) := by
    have p1 := mul_le_mul_of_nonneg_left c2 u0.le
    have p2 : u * ((k : ℝ) * (t * (1 - t))) = t * (1 - t) :=
      eq_of_scaled (t * (1 - t)) hu (by linarith)
    linarith
  have uK := mul_le_mul_of_nonneg_left K1 u0.le
  have tt := mul_nonneg t0.le t0.le
  have ut : u ≤ t := by linarith
  have u1 : u ≤ 1 := by linarith
  have hNr : ((k * k + 1 : ℕ) : ℝ) = (k : ℝ) * (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have Npos : (0 : ℝ) < ((k * k + 1 : ℕ) : ℝ) := by
    rw [hNr]
    have p := mul_pos kpos kpos
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, ((k * k + 1 : ℕ) : ℝ) * w = 1 :=
    ⟨1 / ((k * k + 1 : ℕ) : ℝ), mul_one_div_cancel Npos.ne'⟩
  have w0 : 0 < w := lt_of_mul_lt_mul_right
    (by linarith : 0 * ((k * k + 1 : ℕ) : ℝ) < w * ((k * k + 1 : ℕ) : ℝ)) Npos.le
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (1 - t) * (u * u) := ⟨_, rfl⟩
  have l0 : 0 < l := by
    rw [hl]
    exact mul_pos (sub_pos.mpr t1) (mul_pos u0 u0)
  have lt1 : l ≤ t := by
    have p1 := mul_le_mul_of_nonneg_left u1 u0.le
    have p2 := mul_nonneg t0.le (mul_nonneg u0.le u0.le)
    rw [hl]
    linarith
  have hlN : l * (((k * k + 1 : ℕ) : ℝ) - 1) = 1 - t := by
    rw [hNr, hl]
    exact eq_of_scaled ((1 - t) * ((k : ℝ) * u + 1)) hu (by linarith)
  have hN2 : 2 ≤ k * k + 1 := by
    have k1 : 0 < k := Nat.cast_pos.mp kpos
    have k2 : 0 < k * k := Nat.mul_pos k1 k1
    omega
  have hp : Params (k * k + 1) t u l w D :=
    ⟨hw, w0, l0, lt1, hlN, t1, u0, ut, tD, D1, hN2⟩
  have q0 : 0 < 1 + u := by linarith
  have b0 : 0 < 1 - t + u := by linarith
  obtain ⟨a, ha⟩ := quot_exists u q0
  have a0 : 0 < a :=
    lt_of_mul_lt_mul_right (by linarith : 0 * (1 + u) < a * (1 + u)) q0.le
  obtain ⟨β, γ, δ, β0, γ0, δ0, hsum, hB, hD, hC⟩ :=
    balance (t := t) (e := u) (l := l) (b := 1 - t + u) (c := 1 - D) (D := D) l0 u0.le
      (by linarith) b0 (by linarith) tD (by linarith) (by linarith)
  have δ1 : δ ≤ 1 := by linarith
  have ld := mul_nonneg l0.le δ0
  have ta := mul_pos t0 a0
  have z0 : 0 < l * δ + t * a := by linarith
  obtain ⟨j, hj⟩ := quot_exists u b0
  obtain ⟨s, hs⟩ := quot_exists (t * a) z0
  obtain ⟨j0, r1, r2⟩ := thr_rates t0 t1 u0 u1 K1 small hl ha δ0 δ1 hj hs
  exact ⟨thrLaw (k * k + 1) t u l w D, t * (1 - a), t + l * δ, j, s, thr_is_rule hp,
    thr_diameter hp, thr_perm hp, thr_value_free hp ha,
    thr_value_bit hp β0 γ0 δ0 hsum hB hD hC, by linarith, by linarith, thr_joint hp hj,
    thr_separate hp ha β0 γ0 δ0 hsum hB hD hC hs, j0, r1, r2⟩

/-- At each target 0 < t < 1 the supremum of the saving over all finite instances is one.
    By saving_lt_one it is not attained. -/
theorem saving_sup {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    IsLUB (setOf (fun r : ℝ => ∃ (H M : Type) (_ : Fintype H) (_ : DecidableEq H)
      (_ : Fintype M) (P : H → M → ℝ) (x y j s : ℝ), IsRule P ∧ IsValue P freeHit x ∧
      IsValue P bitHit y ∧ x < t ∧ t ≤ y ∧ IsJoint P t j ∧ IsSeparate P x y t s ∧
      r = s - j)) 1 := by
  constructor
  · intro r hr
    obtain ⟨H, M, _, _, _, P, x, y, j, s, hP, hx, _, xt, _, hj, hs, hr⟩ := hr
    have p := saving_lt_one hP hx xt hj hs
    linarith
  · intro b hb
    refine not_lt.mp (fun hlt => ?_)
    have g0 : 0 < 1 - b := by linarith
    obtain ⟨K, hK⟩ := quot_exists (2 - b) g0
    have K1 : 1 ≤ K :=
      le_of_mul_le_mul_right (by linarith : 1 * (1 - b) ≤ K * (1 - b)) g0
    obtain ⟨k, hk⟩ := threshold_unbounded t0 t1 le_rfl t1.le K1
    obtain ⟨P, x, y, j, s, hP, _, _, hx, hy, xt, ty, hj, hs, _, _, hr⟩ := hk k le_rfl
    have m : s - j ≤ b :=
      hb ⟨_, _, _, _, _, P, x, y, j, s, hP, hx, hy, xt, ty, hj, hs, rfl⟩
    have p := (le_div_iff₀ (by linarith : 0 < K)).mp (by linarith : 1 - b ≤ 1 / K)
    linarith

/- ### Attainment for every finite instance, by compactness of the rule sets -/

theorem closed_all {X I : Type} [TopologicalSpace X] {p : I → X → Prop}
    (hp : ∀ i, IsClosed (setOf (p i))) : IsClosed (setOf (fun x => ∀ i, p i x)) := by
  have e : setOf (fun x => ∀ i, p i x) = Set.iInter (fun i => setOf (p i)) := by
    apply Set.ext
    intro x
    constructor
    · intro h
      have h' : ∀ i, p i x := h
      exact Set.mem_iInter.mpr h'
    · intro h
      have h' := Set.mem_iInter.mp h
      exact h'
  rw [e]
  exact isClosed_iInter hp

theorem sum_cont {X I : Type} [TopologicalSpace X] [Fintype I] {f : I → X → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => ∑ i, f i x) := by
  have d : DecidableEq I := fun _ _ => Classical.propDecidable _
  have h : ∀ s : Finset I, Continuous (fun x => Finset.sum s (fun i => f i x)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.sum_empty]
      exact continuous_const
    · intro a r ha ih
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

theorem coord_cont (m : M) (k : K) : Continuous (fun R : M → K → ℝ => R m k) := by
  have h1 : Continuous (fun p : K → ℝ => p k) := continuous_apply k
  have h2 : Continuous (fun R : M → K → ℝ => R m) := continuous_apply m
  exact h1.comp h2

theorem win_cont [Fintype M] [Fintype K] (P : H → M → ℝ) (hit : K → H → ℝ) (h : H) :
    Continuous (fun R : M → K → ℝ => win P hit R h) := by
  change Continuous (fun R : M → K → ℝ => ∑ m, P h m * ∑ k, R m k * hit k h)
  exact sum_cont (fun m => continuous_const.mul
    (sum_cont (fun k => (coord_cont m k).mul continuous_const)))

theorem rules_compact [Fintype K] : IsCompact (setOf (fun R : M → K → ℝ => IsRule R)) := by
  have box : IsCompact (Set.pi Set.univ
      (fun _ : M => Set.pi Set.univ (fun _ : K => Set.Icc (0 : ℝ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have cl : IsClosed (setOf (fun R : M → K → ℝ => ∀ m, ∑ k, R m k = 1)) :=
    closed_all (fun m => isClosed_eq (sum_cont (fun k => coord_cont m k)) continuous_const)
  have tr : ∀ S : Set (M → K → ℝ), IsCompact S →
      (∀ R : M → K → ℝ, Membership.mem S R ↔ IsRule R) →
      IsCompact (setOf (fun R : M → K → ℝ => IsRule R)) := by
    intro S hS h
    have q : setOf (fun R : M → K → ℝ => IsRule R) = S := by
      apply Set.ext
      intro R
      exact (h R).symm
    rw [q]
    exact hS
  refine tr _ (box.inter_right cl) (fun R => ?_)
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    have b : ∀ m, Membership.mem (Set.univ : Set M) m → ∀ k,
        Membership.mem (Set.univ : Set K) k → 0 ≤ R m k ∧ R m k ≤ 1 := h1
    have d : ∀ m, ∑ k, R m k = 1 := h2
    exact ⟨fun m k => (b m (Set.mem_univ m) k (Set.mem_univ k)).1, d⟩
  · intro r
    have u : ∀ m k, R m k ≤ 1 := by
      intro m k
      have p := Finset.single_le_sum (f := R m) (fun a _ => r.1 m a) (Finset.mem_univ k)
      exact le_trans p (le_of_eq (r.2 m))
    have b : ∀ m, Membership.mem (Set.univ : Set M) m → ∀ k,
        Membership.mem (Set.univ : Set K) k → 0 ≤ R m k ∧ R m k ≤ 1 :=
      fun m _ k _ => ⟨r.1 m k, u m k⟩
    exact ⟨b, r.2⟩

/-- Closed constraints over a compact set of rules attain their least rate. -/
theorem least {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {C : ℝ × X → Prop} (hC : IsClosed (setOf C))
    (ne : ∃ (r : ℝ) (x : X), 0 ≤ r ∧ r ≤ 1 ∧ Membership.mem S x ∧ C (r, x)) :
    ∃ (r : ℝ) (x : X), (0 ≤ r ∧ r ≤ 1 ∧ Membership.mem S x ∧ C (r, x)) ∧
      ∀ (q : ℝ) (z : X), 0 ≤ q → q ≤ 1 → Membership.mem S z → C (q, z) → r ≤ q := by
  have box := ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).prod hS).inter_right hC
  obtain ⟨r, x, r0, r1, hx, hc⟩ := ne
  obtain ⟨⟨a, y⟩, ⟨⟨⟨a0, a1⟩, hy⟩, hd⟩, hm⟩ :=
    box.exists_isMinOn ⟨(r, x), ⟨⟨⟨r0, r1⟩, hx⟩, hc⟩⟩ continuous_fst.continuousOn
  refine ⟨a, y, ⟨a0, a1, hy, hd⟩, ?_⟩
  intro q z q0 q1 hz hq
  have k := isMinOn_iff.mp hm (q, z) ⟨⟨⟨q0, q1⟩, hz⟩, hq⟩
  exact k

theorem win_bounds [Fintype M] [Fintype K] {P : H → M → ℝ} (hP : IsRule P)
    {hit : K → H → ℝ} (h0 : ∀ k h, 0 ≤ hit k h) (h1 : ∀ k h, hit k h ≤ 1)
    {R : M → K → ℝ} (hR : IsRule R) (h : H) :
    0 ≤ win P hit R h ∧ win P hit R h ≤ 1 := by
  have b := inc_bounds (hit := inc hit R) hP (fun m g => (inc_bounds hR h0 h1 m g).1)
    (fun m g => (inc_bounds hR h0 h1 m g).2) h h
  exact b

/-- Every finite instance with a label and a plan has an attained minimax value. -/
theorem value_exists [Fintype M] [Fintype K] [DecidableEq K] {P : H → M → ℝ}
    (hP : IsRule P) {hit : K → H → ℝ} (h0 : ∀ k h, 0 ≤ hit k h)
    (h1 : ∀ k h, hit k h ≤ 1) (g : H) (a : K) : ∃ v : ℝ, IsValue P hit v := by
  have cl : IsClosed (setOf (fun z : ℝ × (M → K → ℝ) => ∀ h, 1 - z.1 ≤ win P hit z.2 h)) :=
    closed_all (fun h => isClosed_le (continuous_const.sub continuous_fst)
      ((win_cont P hit h).comp continuous_snd))
  have R0 : IsRule (pointRule (fun _ : M => a)) := pointRule_rule _
  have n0 : ∀ h, 1 - (1 : ℝ) ≤ win P hit (pointRule (fun _ : M => a)) h := by
    intro h
    have b := (win_bounds hP h0 h1 R0 h).1
    linarith
  obtain ⟨r, R, ⟨_, r1, hR, hr⟩, hm⟩ := least (rules_compact (M := M) (K := K)) cl
    ⟨1, pointRule (fun _ : M => a), zero_le_one, le_rfl, R0, n0⟩
  refine ⟨1 - r, ⟨R, hR, hr⟩, ?_⟩
  intro T u hT hu
  have u1 : u ≤ 1 := le_trans (hu g) (win_bounds hP h0 h1 hT g).2
  by_cases c : 0 ≤ u
  · have n : ∀ h, 1 - (1 - u) ≤ win P hit T h := by
      intro h
      have b := hu h
      linarith
    have p := hm (1 - u) T (by linarith) (by linarith) hT n
    linarith
  · have c' := not_le.mp c
    linarith

/-- Both least purchase probabilities are attained at every target t ≤ y. -/
theorem rates_exist [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ} {x y t : ℝ}
    (hx : IsValue P freeHit x) (hy : IsValue P bitHit y) (ty : t ≤ y) :
    (∃ j : ℝ, IsJoint P t j) ∧ ∃ s : ℝ, IsSeparate P x y t s := by
  obtain ⟨⟨U0, hU0, u0⟩, _⟩ := hx
  obtain ⟨⟨V0, hV0, v0⟩, _⟩ := hy
  have cU := rules_compact (M := M) (K := H)
  have cV := rules_compact (M := M) (K := Bit H)
  have cu : IsClosed (setOf (fun U : M → H → ℝ => ∀ h, x ≤ win P freeHit U h)) :=
    closed_all (fun h => isClosed_le continuous_const (win_cont P freeHit h))
  have cv : IsClosed (setOf (fun V : M → Bit H → ℝ => ∀ h, y ≤ win P bitHit V h)) :=
    closed_all (fun h => isClosed_le continuous_const (win_cont P bitHit h))
  have qz : Continuous (fun z : ℝ × ((M → H → ℝ) × (M → Bit H → ℝ)) => z.1) :=
    continuous_fst
  have qc : Continuous (fun z : ℝ × ((M → H → ℝ) × (M → Bit H → ℝ)) => 1 - z.1) :=
    continuous_const.sub qz
  have qu : Continuous (fun z : ℝ × ((M → H → ℝ) × (M → Bit H → ℝ)) => z.2.1) :=
    continuous_fst.comp continuous_snd
  have qv : Continuous (fun z : ℝ × ((M → H → ℝ) × (M → Bit H → ℝ)) => z.2.2) :=
    continuous_snd.comp continuous_snd
  have cz : ∀ h : H, Continuous (fun z : ℝ × ((M → H → ℝ) × (M → Bit H → ℝ)) =>
      (1 - z.1) * win P freeHit z.2.1 h + z.1 * win P bitHit z.2.2 h) := by
    intro h
    have wu : Continuous (fun z : ℝ × ((M → H → ℝ) × (M → Bit H → ℝ)) =>
        win P freeHit z.2.1 h) := (win_cont P freeHit h).comp qu
    have wv : Continuous (fun z : ℝ × ((M → H → ℝ) × (M → Bit H → ℝ)) =>
        win P bitHit z.2.2 h) := (win_cont P bitHit h).comp qv
    exact (qc.mul wu).add (qz.mul wv)
  have cl : IsClosed (setOf (fun z : ℝ × ((M → H → ℝ) × (M → Bit H → ℝ)) =>
      ∀ h, t ≤ (1 - z.1) * win P freeHit z.2.1 h + z.1 * win P bitHit z.2.2 h)) :=
    closed_all (fun h => isClosed_le continuous_const (cz h))
  have top : ∀ h, t ≤ (1 - (1 : ℝ)) * win P freeHit U0 h + 1 * win P bitHit V0 h := by
    intro h
    have b := v0 h
    linarith
  constructor
  · obtain ⟨j, ⟨U, V⟩, ⟨j0, j1, ⟨hU, hV⟩, hf⟩, hm⟩ := least (cU.prod cV) cl
      ⟨1, (U0, V0), zero_le_one, le_rfl, ⟨hU0, hV0⟩, top⟩
    exact ⟨j, ⟨U, V, hU, hV, j0, j1, hf⟩, fun U' V' q hU' hV' hq =>
      hm q (U', V') hq.1 hq.2.1 ⟨hU', hV'⟩ hq.2.2⟩
  · obtain ⟨s, ⟨U, V⟩, ⟨s0, s1, ⟨⟨hU, hu⟩, ⟨hV, hv⟩⟩, hf⟩, hm⟩ :=
      least ((cU.inter_right cu).prod (cV.inter_right cv)) cl
        ⟨1, (U0, V0), zero_le_one, le_rfl, ⟨⟨hU0, u0⟩, ⟨hV0, v0⟩⟩, top⟩
    exact ⟨s, ⟨U, V, hU, hV, hu, hv, s0, s1, hf⟩, fun U' V' q hU' hV' hu' hv' hq =>
      hm q (U', V') hq.1 hq.2.1 ⟨⟨hU', hu'⟩, ⟨hV', hv'⟩⟩ hq.2.2⟩

/-- The permutation distance and the diameter exist once there are two labels. -/
theorem distances_exist [Fintype H] [Fintype M] (P : H → M → ℝ)
    (hc : 2 ≤ Fintype.card H) :
    (∃ d : ℝ, IsPermDist P d) ∧ ∃ D : ℝ, IsDiameter P D := by
  obtain ⟨π0, h0⟩ := exists_derangement (H := H) hc
  obtain ⟨a⟩ : Nonempty H := Fintype.card_pos_iff.mp (by omega)
  have inj : Function.Injective (fun (π : Equiv.Perm H) (h : H) => π h) :=
    fun _ _ hq => Equiv.ext (fun h => congrFun hq h)
  have fin : Finite (Equiv.Perm H) := Finite.of_injective _ inj
  have ft : Fintype (Equiv.Perm H) := Fintype.ofFinite _
  have dp : DecidablePred (fun π : Equiv.Perm H => ∀ h, π h ≠ h) :=
    fun _ => Classical.propDecidable _
  constructor
  · have top : ∀ π : Equiv.Perm H, ∃ b, ∀ h,
        tv (P h) (P (π h)) ≤ tv (P b) (P (π b)) := by
      intro π
      obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ
        (fun h => tv (P h) (P (π h))) ⟨a, Finset.mem_univ a⟩
      exact ⟨b, fun h => hb h (Finset.mem_univ h)⟩
    obtain ⟨g, hg⟩ : ∃ g : Equiv.Perm H → H, ∀ (π : Equiv.Perm H) (h : H),
        tv (P h) (P (π h)) ≤ tv (P (g π)) (P (π (g π))) :=
      ⟨fun π => Classical.choose (top π), fun π => Classical.choose_spec (top π)⟩
    obtain ⟨π, hπ, hm⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun π : Equiv.Perm H => ∀ h, π h ≠ h))
      (fun π => tv (P (g π)) (P (π (g π))))
      ⟨π0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    exact ⟨tv (P (g π)) (P (π (g π))), ⟨π, (Finset.mem_filter.mp hπ).2, hg π⟩,
      fun τ c hτ hb => le_trans
        (hm τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩)) (hb (g τ))⟩
  · obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ
      (fun p : H × H => tv (P p.1) (P p.2)) ⟨(a, a), Finset.mem_univ _⟩
    exact ⟨tv (P p.1) (P p.2), fun b c => hp (b, c) (Finset.mem_univ _), p.1, p.2, rfl⟩

/-- End-to-end statement for every finite instance, with no attainment hypothesis. Both
    standalone values exist. At every target x < t ≤ y both purchase probabilities and
    both distances between free laws exist and satisfy the variation bounds. -/
theorem price_bound [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) (hn : Nonempty H) :
    ∃ x y : ℝ, IsValue P freeHit x ∧ IsValue P bitHit y ∧ ∀ t : ℝ, x < t → t ≤ y →
      ∃ j s d D : ℝ, IsJoint P t j ∧ IsSeparate P x y t s ∧ IsPermDist P d ∧
        IsDiameter P D ∧ d ≤ D ∧ 0 < j ∧ j ≤ s ∧ s - j < 1 ∧
        (d < t → s / j ≤ t / (t - d) ∧ s - j ≤ d / t) ∧
        (D < t → s / j ≤ t / (t - D) ∧ s - j ≤ D / t) := by
  obtain ⟨a⟩ := hn
  obtain ⟨x, hx⟩ : ∃ x : ℝ, IsValue P freeHit x :=
    value_exists hP freeHit_nonneg freeHit_le_one a a
  obtain ⟨y, hy⟩ : ∃ y : ℝ, IsValue P bitHit y :=
    value_exists hP bitHit_nonneg bitHit_le_one a (pairBit a a)
  refine ⟨x, y, hx, hy, fun t xt ty => ?_⟩
  obtain ⟨⟨j, hj⟩, ⟨s, hs⟩⟩ := rates_exist hx hy ty
  have hc := two_labels hP hx hy (lt_of_lt_of_le xt ty)
  obtain ⟨⟨d, hd⟩, ⟨D, hD⟩⟩ := distances_exist P hc
  exact ⟨j, s, d, D, hj, hs, hd, hD, perm_le_diameter hc hd hD, joint_pos hP hx xt hj,
    joint_le_separate hj hs, saving_lt_one hP hx xt hj hs,
    fun h => (perm_bound hP hx hy xt ty hj hs hd h).2,
    fun h => (diameter_bound hP hx hy xt ty hj hs hc hD.1 h).2⟩

end PriceCeiling

/- Extension: one fixed question for even N, randomized distinct pairs, and rigidity of
   the standalone optima. No indexed prior theorem is used. -/
namespace PriceCeiling

variable {H M : Type}

/- ### Randomized bits and randomized distinct pairs -/

/-- Success of a two-element list. -/
noncomputable def pairHit [DecidableEq H] (p : H × H) (h : H) : ℝ :=
  if h = p.1 ∨ h = p.2 then 1 else 0

theorem pairHit_nonneg [DecidableEq H] (p : H × H) (h : H) : 0 ≤ pairHit p h := by
  unfold pairHit
  exact ite_lower (by norm_num) (by norm_num)

/-- The two decoded labels, padded to a distinct pair when they coincide. -/
def pad [DecidableEq H] (π : Equiv.Perm H) (b : Bit H) : H × H :=
  if b.2 true = b.2 false then (b.2 true, π (b.2 true)) else (b.2 true, b.2 false)

theorem pad_ne [DecidableEq H] {π : Equiv.Perm H} (hπ : ∀ h, π h ≠ h) (b : Bit H) :
    (pad π b).1 ≠ (pad π b).2 := by
  by_cases c : b.2 true = b.2 false
  · have e : pad π b = (b.2 true, π (b.2 true)) := if_pos c
    rw [e]
    exact fun k => hπ (b.2 true) k.symm
  · have e : pad π b = (b.2 true, b.2 false) := if_neg c
    rw [e]
    exact c

theorem bit_mem (b : Bit H) (h : H) (k : b.2 (b.1 h) = h) :
    h = b.2 true ∨ h = b.2 false := by
  cases c : b.1 h with
  | true => rw [c] at k; exact Or.inl k.symm
  | false => rw [c] at k; exact Or.inr k.symm

theorem pad_mem [DecidableEq H] (π : Equiv.Perm H) (b : Bit H) (h : H)
    (g : h = b.2 true ∨ h = b.2 false) : h = (pad π b).1 ∨ h = (pad π b).2 := by
  by_cases c : b.2 true = b.2 false
  · have e : pad π b = (b.2 true, π (b.2 true)) := if_pos c
    rw [e]
    rcases g with k | k
    · exact Or.inl k
    · exact Or.inl (k.trans c.symm)
  · have e : pad π b = (b.2 true, b.2 false) := if_neg c
    rw [e]
    exact g

theorem pad_hit [DecidableEq H] (π : Equiv.Perm H) (b : Bit H) (h : H) :
    bitHit b h ≤ pairHit (pad π b) h := by
  by_cases k : b.2 (b.1 h) = h
  · have g := pad_mem π b h (bit_mem b h k)
    have e : pairHit (pad π b) h = 1 := if_pos g
    rw [e]
    exact bitHit_le_one b h
  · have e : bitHit b h = 0 := if_neg k
    rw [e]
    exact pairHit_nonneg (pad π b) h

theorem scale_le {a b c : ℝ} (h : b ≤ c) (a0 : 0 ≤ a) : a * b ≤ a * c := by
  nlinarith [mul_nonneg a0 (sub_nonneg.mpr h)]

/-- Every randomized bit is dominated, state by state and for every free law, by a
    randomized list of two distinct labels. -/
theorem pair_of_bit [Fintype H] [DecidableEq H] [Fintype M] (hc : 2 ≤ Fintype.card H)
    {V : M → Bit H → ℝ} (hV : IsRule V) :
    ∃ W : M → H × H → ℝ, IsRule W ∧ (∀ (m : M) (p : H × H), p.1 = p.2 → W m p = 0) ∧
      ∀ P : H → M → ℝ, IsRule P → ∀ h : H, win P bitHit V h ≤ win P pairHit W h := by
  obtain ⟨π, hπ⟩ := exists_derangement hc
  refine ⟨push V (pad π), push_rule hV (pad π), ?_, ?_⟩
  · intro m p hp
    have e : push V (pad π) m p = ∑ b, (if pad π b = p then V m b else 0) := rfl
    rw [e]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    exact if_neg (fun k => pad_ne hπ b (by rw [k]; exact hp))
  · intro P hP h
    have e1 : win P bitHit V h = ∑ m, P h m * ∑ b, V m b * bitHit b h := rfl
    have e2 : win P pairHit (push V (pad π)) h =
        ∑ m, P h m * ∑ b, V m b * pairHit (pad π b) h :=
      win_push P pairHit V (pad π) h
    rw [e1, e2]
    refine Finset.sum_le_sum (fun m _ => ?_)
    refine scale_le ?_ (hP.1 h m)
    refine Finset.sum_le_sum (fun b _ => ?_)
    exact scale_le (pad_hit π b h) (hV.1 m b)

/-- Every randomized pair is realized by a randomized bit with the same success. -/
theorem bit_of_pair [Fintype H] [DecidableEq H] [Fintype M] {W : M → H × H → ℝ}
    (hW : IsRule W) :
    ∃ V : M → Bit H → ℝ, IsRule V ∧
      ∀ (P : H → M → ℝ) (h : H), win P bitHit V h = win P pairHit W h := by
  refine ⟨push W (fun p : H × H => pairBit p.1 p.2),
    push_rule hW (fun p : H × H => pairBit p.1 p.2), fun P h => ?_⟩
  have e1 : win P bitHit (push W (fun p : H × H => pairBit p.1 p.2)) h =
      ∑ m, P h m * ∑ p : H × H, W m p * bitHit (pairBit p.1 p.2) h :=
    win_push P bitHit W (fun p : H × H => pairBit p.1 p.2) h
  have e2 : win P pairHit W h = ∑ m, P h m * ∑ p : H × H, W m p * pairHit p h := rfl
  rw [e1, e2]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have k : ∑ p : H × H, W m p * bitHit (pairBit p.1 p.2) h =
      ∑ p : H × H, W m p * pairHit p h :=
    Finset.sum_congr rfl (fun p _ =>
      congrArg (fun z => W m p * z) (pairBit_hit p.1 p.2 h))
  exact congrArg (fun z => P h m * z) k

/-- The assisted minimax value is the same for bits, for pairs and for distinct pairs. -/
theorem pair_value [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) (hc : 2 ≤ Fintype.card H) {y : ℝ} (hy : IsValue P bitHit y) :
    IsValue P pairHit y ∧ ∃ W : M → H × H → ℝ, IsRule W ∧
      (∀ (m : M) (p : H × H), p.1 = p.2 → W m p = 0) ∧ ∀ h, y ≤ win P pairHit W h := by
  obtain ⟨⟨V, hV, hv⟩, up⟩ := hy
  obtain ⟨W, hW, hd, dom⟩ := pair_of_bit hc hV
  have hw : ∀ h, y ≤ win P pairHit W h := fun h => le_trans (hv h) (dom P hP h)
  refine ⟨⟨⟨W, hW, hw⟩, fun R u hR hu => ?_⟩, W, hW, hd, hw⟩
  obtain ⟨V', hV', same⟩ := bit_of_pair hR
  exact up V' u hV' (fun h => by rw [same P h]; exact hu h)

/- ### Rigidity of the standalone optima in the finite family -/

/-- Nonnegative surpluses with no total surplus all vanish. -/
theorem sum_rigid {N : ℕ} {v : ℝ} {T : Fin N → ℝ} (h : ∀ i, v ≤ T i)
    (hs : ∑ i, T i ≤ (N : ℝ) * v) : ∀ i, T i = v := by
  intro i
  by_cases hne : T i = v
  · exact hne
  · have hlt : v < T i := lt_of_le_of_ne (h i) (fun k => hne k.symm)
    have a : (N : ℝ) * v ≤ ∑ _k : Fin N, v :=
      lower_sum (T := fun _ : Fin N => v) (fun _ => le_refl v)
    have b : ∑ _k : Fin N, v < ∑ k, T k :=
      Finset.sum_lt_sum (fun k _ => h k) ⟨i, Finset.mem_univ i, hlt⟩
    have z : False := by linarith
    exact z.elim

/-- Every standalone-optimal singleton rule has success exactly x in every state. -/
theorem free_rigid (N : ℕ) (e w x : ℝ) (hw : (N : ℝ) * w = 1) (e1 : e ≤ 1/2)
    (hx : x = 1/2 - e/2 + w/4) {U : Option (Fin N × Bool) → Fin N × Bool → ℝ}
    (hU : IsRule U) (hopt : ∀ h, x ≤ win (famLaw N e) freeHit U h) :
    ∀ h, win (famLaw N e) freeHit U h = x := by
  have c := dual_all (N := N) (e := e) e1 (free_cap hU)
  have cert : ∑ i : Fin N, (win (famLaw N e) freeHit U (i, false) +
      win (famLaw N e) freeHit U (i, true)) ≤
      (1 : ℝ) / 2 + (N : ℝ) * (1 / 2 + (1/2 - e)) := c
  have q : (N : ℝ) * (2 * x) = (1 : ℝ) / 2 + (N : ℝ) * (1 / 2 + (1/2 - e)) := by
    rw [hx]
    linarith
  have total : ∑ i : Fin N, (win (famLaw N e) freeHit U (i, false) +
      win (famLaw N e) freeHit U (i, true)) ≤ (N : ℝ) * (2 * x) :=
    le_trans cert (le_of_eq q.symm)
  have low : ∀ i : Fin N, 2 * x ≤ win (famLaw N e) freeHit U (i, false) +
      win (famLaw N e) freeHit U (i, true) := by
    intro i
    have a := hopt (i, false)
    have b := hopt (i, true)
    linarith
  have each : ∀ i : Fin N, win (famLaw N e) freeHit U (i, false) +
      win (famLaw N e) freeHit U (i, true) = 2 * x :=
    sum_rigid (v := 2 * x) (T := fun i : Fin N => win (famLaw N e) freeHit U (i, false) +
      win (famLaw N e) freeHit U (i, true)) low total
  intro h
  obtain ⟨i, b⟩ := h
  have a := hopt (i, false)
  have a' := hopt (i, true)
  have d := each i
  cases b
  · linarith
  · linarith

/-- Every assisted rule reaching y on the ordinary states has success exactly y there. -/
theorem bit_rigid (N : ℕ) (e w : ℝ) (hw : (N : ℝ) * w = 1)
    {V : Option (Fin N × Bool) → Bit (Fin N × Bool) → ℝ} (hV : IsRule V)
    (hopt : ∀ i : Fin N, 1/2 + w ≤ win (famLaw N e) bitHit V (i, false)) :
    ∀ i : Fin N, win (famLaw N e) bitHit V (i, false) = 1/2 + w := by
  have c := dual_ord (N := N) e (bit_cap hV)
  have cert : ∑ i : Fin N, win (famLaw N e) bitHit V (i, false) ≤
      (2 : ℝ) / 2 + (N : ℝ) * (1/2) := c
  have q : (N : ℝ) * (1/2 + w) = (2 : ℝ) / 2 + (N : ℝ) * (1/2) := by linarith
  have total : ∑ i : Fin N, win (famLaw N e) bitHit V (i, false) ≤
      (N : ℝ) * (1/2 + w) := le_trans cert (le_of_eq q.symm)
  exact sum_rigid (v := 1/2 + w)
    (T := fun i : Fin N => win (famLaw N e) bitHit V (i, false)) hopt total

/- ### Reciprocal forms -/

theorem half_form {n e v w : ℝ} (n0 : 0 < n) (hv : 2 * n * v = 1) (hw : n * w = 1)
    (h : v < e) : w < 2 * e := by
  have k : n * (2 * v - w) = 0 := by linarith
  rcases mul_eq_zero.mp k with z | z
  · exact absurd z n0.ne'
  · linarith

theorem quarter_form {n u w : ℝ} (n0 : 0 < n) (hu : 4 * n * u = 1) (hw : n * w = 1) :
    u = w / 4 := by
  have k : n * (4 * u - w) = 0 := by linarith
  rcases mul_eq_zero.mp k with z | z
  · exact absurd z n0.ne'
  · linarith

theorem range_forms {n e : ℝ} (n0 : 0 < n) (h1 : 1 / (2 * n) < e) :
    n * (1 / n) = 1 ∧ 0 < 1 / n ∧ 1 / n < 2 * e ∧ 1 / (4 * n) = 1 / n / 4 := by
  have n2 : 0 < 2 * n := by linarith
  have n4 : 0 < 4 * n := by linarith
  have hw : n * (1 / n) = 1 := mul_one_div_cancel n0.ne'
  have hv : 2 * n * (1 / (2 * n)) = 1 := mul_one_div_cancel n2.ne'
  have hu : 4 * n * (1 / (4 * n)) = 1 := mul_one_div_cancel n4.ne'
  exact ⟨hw, div_pos (by norm_num) n0, half_form n0 hv hw h1, quarter_form n0 hu hw⟩

/-- Rigidity on the full stated range. Every standalone-optimal singleton rule succeeds
    with probability exactly x in all 2N states, and every standalone-optimal assisted
    rule succeeds with probability exactly y in all N ordinary states. -/
theorem family_rigid (N : ℕ) (hN : 4 ≤ N) (e : ℝ) (h1 : 1 / (2 * (N : ℝ)) < e)
    (h2 : e ≤ 1/2 - 1 / (N : ℝ)) :
    (∀ U : Option (Fin N × Bool) → Fin N × Bool → ℝ, IsRule U →
      (∀ h, 1/2 - e/2 + 1 / (4 * (N : ℝ)) ≤ win (famLaw N e) freeHit U h) →
      ∀ h, win (famLaw N e) freeHit U h = 1/2 - e/2 + 1 / (4 * (N : ℝ))) ∧
    ∀ V : Option (Fin N × Bool) → Bit (Fin N × Bool) → ℝ, IsRule V →
      (∀ h, 1/2 + 1 / (N : ℝ) ≤ win (famLaw N e) bitHit V h) →
      ∀ i : Fin N, win (famLaw N e) bitHit V (i, false) = 1/2 + 1 / (N : ℝ) := by
  have n0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hw, w0, hl, hq⟩ := range_forms n0 h1
  have e1 : e ≤ 1/2 := by linarith
  have hx : 1/2 - e/2 + 1 / (4 * (N : ℝ)) = 1/2 - e/2 + 1 / (N : ℝ) / 4 := by rw [hq]
  refine ⟨fun U hU hopt => ?_, fun V hV hopt => ?_⟩
  · exact free_rigid N e (1 / (N : ℝ)) _ hw e1 hx hU hopt
  · exact bit_rigid N e (1 / (N : ℝ)) hw hV (fun i => hopt (i, false))

/- ### One fixed question for even N -/

/-- Every plan in the support of V asks the question Q, at every observation. Only the
    decoder may be randomized or depend on the observation. -/
def AsksOnly (Q : H → Bool) (V : M → Bit H → ℝ) : Prop :=
  ∀ (m : M) (b : Bit H), b.1 ≠ Q → V m b = 0

/-- Decode a pair that the question Q separates. -/
def splitBit (Q : H → Bool) (a b : H) : Bit H :=
  (Q, fun c => if Q a = c then a else b)

/-- A question separating a pair is as good for that pair as its own question. -/
theorem splitBit_hit [DecidableEq H] {Q : H → Bool} {a b : H} (hab : Q a ≠ Q b) (h : H) :
    bitHit (splitBit Q a b) h = bitHit (pairBit a b) h := by
  have e : bitHit (splitBit Q a b) h =
      (if (if Q a = Q h then a else b) = h then (1 : ℝ) else 0) := rfl
  rw [pairBit_hit a b h, e]
  by_cases h1 : h = a
  · have q : Q a = Q h := by rw [h1]
    have g1 : (if Q a = Q h then a else b) = h := by
      rw [if_pos q]
      exact h1.symm
    have g2 : h = a ∨ h = b := Or.inl h1
    rw [if_pos g1, if_pos g2]
  · by_cases h2 : h = b
    · have q : ¬ (Q a = Q h) := by
        rw [h2]
        exact hab
      have g1 : (if Q a = Q h then a else b) = h := by
        rw [if_neg q]
        exact h2.symm
      have g2 : h = a ∨ h = b := Or.inr h2
      rw [if_pos g1, if_pos g2]
    · have g1 : ¬ ((if Q a = Q h then a else b) = h) := by
        by_cases q : Q a = Q h
        · rw [if_pos q]
          exact fun k => h1 k.symm
        · rw [if_neg q]
          exact fun k => h2 k.symm
      have g2 : ¬ (h = a ∨ h = b) := fun k => k.elim h1 h2
      rw [if_neg g1, if_neg g2]

/-- The plans of bitRule with every question replaced by Q. -/
def askPlan {N : ℕ} (Q : Fin N × Bool → Bool) (σ : Equiv.Perm (Fin N)) :
    Fin N × Bool → Bit (Fin N × Bool)
  | (i, false) => splitBit Q (i, false) (σ i, false)
  | (i, true) => splitBit Q (i, false) (i, true)

theorem askPlan_ask {N : ℕ} (Q : Fin N × Bool → Bool) (σ : Equiv.Perm (Fin N))
    (a : Fin N × Bool) : (askPlan Q σ a).1 = Q := by
  obtain ⟨i, c⟩ := a
  cases c
  · rfl
  · rfl

theorem askPlan_hit {N : ℕ} {Q : Fin N × Bool → Bool} {σ : Equiv.Perm (Fin N)}
    (h1 : ∀ i, Q (i, false) ≠ Q (σ i, false)) (h2 : ∀ i, Q (i, false) ≠ Q (i, true))
    (a h : Fin N × Bool) : bitHit (askPlan Q σ a) h = bitHit (plan σ a) h := by
  obtain ⟨i, c⟩ := a
  cases c
  · have k := splitBit_hit (h1 i) h
    exact k
  · have k := splitBit_hit (h2 i) h
    exact k

/-- The assisted rule that always asks Q. -/
noncomputable def askRule (N : ℕ) (w : ℝ) (Q : Fin N × Bool → Bool)
    (σ : Equiv.Perm (Fin N)) : Option (Fin N × Bool) → Bit (Fin N × Bool) → ℝ :=
  push (freeRule N w 1) (askPlan Q σ)

theorem askRule_rule {N : ℕ} {w : ℝ} (hw : (N : ℝ) * w = 1) (w0 : 0 ≤ w)
    (Q : Fin N × Bool → Bool) (σ : Equiv.Perm (Fin N)) : IsRule (askRule N w Q σ) := by
  have r : IsRule (freeRule N w 1) := freeRule_rule hw w0 (by norm_num) (by norm_num)
  exact push_rule r (askPlan Q σ)

theorem askRule_only {N : ℕ} (w : ℝ) (Q : Fin N × Bool → Bool) (σ : Equiv.Perm (Fin N)) :
    AsksOnly Q (askRule N w Q σ) := by
  intro m b hb
  have e : askRule N w Q σ m b =
      ∑ a, (if askPlan Q σ a = b then freeRule N w 1 m a else 0) := rfl
  rw [e]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  exact if_neg (fun k => hb ((congrArg Prod.fst k).symm.trans (askPlan_ask Q σ a)))

/-- Fixing the question costs nothing in any state when it separates the pairs used. -/
theorem askRule_win {N : ℕ} (w : ℝ) {Q : Fin N × Bool → Bool} {σ : Equiv.Perm (Fin N)}
    (h1 : ∀ i, Q (i, false) ≠ Q (σ i, false)) (h2 : ∀ i, Q (i, false) ≠ Q (i, true))
    (P : Fin N × Bool → Option (Fin N × Bool) → ℝ) (h : Fin N × Bool) :
    win P bitHit (askRule N w Q σ) h = win P bitHit (bitRule N w σ) h := by
  have a1 : win P bitHit (askRule N w Q σ) h =
      ∑ m, P h m * ∑ a, freeRule N w 1 m a * bitHit (askPlan Q σ a) h :=
    win_push P bitHit (freeRule N w 1) (askPlan Q σ) h
  have a2 : win P bitHit (bitRule N w σ) h =
      ∑ m, P h m * ∑ a, freeRule N w 1 m a * bitHit (plan σ a) h :=
    win_push P bitHit (freeRule N w 1) (plan σ) h
  rw [a1, a2]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have k : ∑ a, freeRule N w 1 m a * bitHit (askPlan Q σ a) h =
      ∑ a, freeRule N w 1 m a * bitHit (plan σ a) h :=
    Finset.sum_congr rfl (fun a _ =>
      congrArg (fun z => freeRule N w 1 m a * z) (askPlan_hit h1 h2 a h))
  exact congrArg (fun z => P h m * z) k

theorem askRule_ord {N : ℕ} (e : ℝ) {w : ℝ} (hw : (N : ℝ) * w = 1) (w0 : 0 ≤ w)
    {Q : Fin N × Bool → Bool} {σ : Equiv.Perm (Fin N)}
    (h1 : ∀ i, Q (i, false) ≠ Q (σ i, false)) (h2 : ∀ i, Q (i, false) ≠ Q (i, true))
    (hσ : ∀ i, σ i ≠ i) (i : Fin N) :
    1/2 + w ≤ win (famLaw N e) bitHit (askRule N w Q σ) (i, false) := by
  have p := bitRule_private hw w0 σ i false false
  rw [askRule_win w h1 h2, win_ord, bitRule_shared w σ hσ i]
  linarith

theorem askRule_par {N : ℕ} {e w : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1/2)
    (hw : (N : ℝ) * w = 1) (w0 : 0 ≤ w)
    {Q : Fin N × Bool → Bool} {σ : Equiv.Perm (Fin N)}
    (h1 : ∀ i, Q (i, false) ≠ Q (σ i, false)) (h2 : ∀ i, Q (i, false) ≠ Q (i, true))
    (i : Fin N) : 1 - e ≤ win (famLaw N e) bitHit (askRule N w Q σ) (i, true) := by
  have r : IsRule (freeRule N w 1) := freeRule_rule hw w0 (by norm_num) (by norm_num)
  have rb : IsRule (bitRule N w σ) := push_rule r (plan σ)
  have z := inc_bounds rb (fun b h => bitHit_nonneg b h) (fun b h => bitHit_le_one b h)
    none (i, true)
  have p1 := bitRule_private hw w0 σ i false true
  have p2 := bitRule_private hw w0 σ i true true
  have a := mul_nonneg e0 z.1
  have b := mul_nonneg (sub_nonneg.mpr e1) (sub_nonneg.mpr p2)
  rw [askRule_win w h1 h2, win_par]
  linarith

/- The half partition of the ordinary labels and the swap of its two halves. -/

theorem bool_ne {p q : Prop} [Decidable p] [Decidable q] (h : (p ∧ ¬q) ∨ (¬p ∧ q)) :
    decide p ≠ decide q := by
  intro hd
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact hq (of_decide_eq_true (hd.symm.trans (decide_eq_true hp)))
  · exact hp (of_decide_eq_true (hd.trans (decide_eq_true hq)))

theorem flip_lt {m a : ℕ} (ha : a < m + m) :
    (if a < m then a + m else a - m) < m + m := by
  by_cases h : a < m
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

theorem flip_flip {m a : ℕ} (ha : a < m + m) :
    (if (if a < m then a + m else a - m) < m
      then (if a < m then a + m else a - m) + m
      else (if a < m then a + m else a - m) - m) = a := by
  by_cases h : a < m
  · have g : ¬ (a + m < m) := by omega
    rw [if_pos h, if_neg g]
    omega
  · have g : a - m < m := by omega
    rw [if_neg h, if_pos g]
    omega

def halfSwap (m : ℕ) : Equiv.Perm (Fin (m + m)) :=
  ⟨fun i => ⟨if i.val < m then i.val + m else i.val - m, flip_lt i.isLt⟩,
  fun i => ⟨if i.val < m then i.val + m else i.val - m, flip_lt i.isLt⟩,
  fun i => Fin.ext (flip_flip (m := m) (a := i.val) i.isLt),
  fun i => Fin.ext (flip_flip (m := m) (a := i.val) i.isLt)⟩

theorem halfSwap_val (m : ℕ) (i : Fin (m + m)) :
    (halfSwap m i).val = if i.val < m then i.val + m else i.val - m := rfl

/-- The fixed question. It reports the half of an ordinary label and places each partner
    opposite its ordinary label. -/
def halfAsk (m : ℕ) : Fin (m + m) × Bool → Bool
  | (i, false) => decide (i.val < m)
  | (i, true) => decide (m ≤ i.val)

theorem halfAsk_partner (m : ℕ) (i : Fin (m + m)) :
    halfAsk m (i, false) ≠ halfAsk m (i, true) := by
  have h : (i.val < m ∧ ¬ (m ≤ i.val)) ∨ (¬ (i.val < m) ∧ m ≤ i.val) := by
    by_cases hi : i.val < m
    · exact Or.inl ⟨hi, by omega⟩
    · exact Or.inr ⟨hi, by omega⟩
  have k := bool_ne h
  exact k

theorem halfAsk_swap (m : ℕ) (i : Fin (m + m)) :
    halfAsk m (i, false) ≠ halfAsk m (halfSwap m i, false) := by
  have h : (i.val < m ∧ ¬ ((halfSwap m i).val < m)) ∨
      (¬ (i.val < m) ∧ (halfSwap m i).val < m) := by
    have hlt := i.isLt
    rw [halfSwap_val]
    by_cases hi : i.val < m
    · rw [if_pos hi]
      exact Or.inl ⟨hi, by omega⟩
    · rw [if_neg hi]
      exact Or.inr ⟨hi, by omega⟩
  have k := bool_ne h
  exact k

theorem halfSwap_ne (m : ℕ) (i : Fin (m + m)) : halfSwap m i ≠ i := by
  intro h
  exact halfAsk_swap m i (by rw [h])

/-- The exact values and rates of the family, all attained while every purchase asks the
    single question Q. U0 is standalone optimal, U is the refitted unassisted rule, and
    the same assisted rule V serves both designs. The lower bounds inside Exact range
    over unrestricted questions, so restricting to Q changes neither rate. -/
def OneQuestion (N : ℕ) (Q : Fin N × Bool → Bool) (e x y j s : ℝ) : Prop :=
  Exact N e x y j s ∧
  ∃ (U0 U : Option (Fin N × Bool) → Fin N × Bool → ℝ)
    (V : Option (Fin N × Bool) → Bit (Fin N × Bool) → ℝ),
    IsRule U0 ∧ IsRule U ∧ IsRule V ∧ AsksOnly Q V ∧
    (∀ h, x ≤ win (famLaw N e) freeHit U0 h) ∧ (∀ h, y ≤ win (famLaw N e) bitHit V h) ∧
    Feasible (famLaw N e) (1/2) s U0 V ∧ Feasible (famLaw N e) (1/2) j U V

theorem mix_lower {q a b u v t : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (ha : a ≤ u) (hb : b ≤ v)
    (h : t ≤ (1 - q) * a + q * b) : t ≤ (1 - q) * u + q * v := by
  have h1 := scale_le ha (sub_nonneg.mpr q1)
  have h2 := scale_le hb q0
  linarith

/-- Matching certificates under the fixed half question, with w standing for 1/(2m). -/
theorem family_question_core (m : ℕ) (hN : 2 ≤ m + m) (e w x y j s : ℝ)
    (hw : ((m + m : ℕ) : ℝ) * w = 1) (w0 : 0 < w) (h1 : w < 2 * e) (h2 : e + w ≤ 1/2)
    (hx : x = 1/2 - e/2 + w/4) (hy : y = 1/2 + w) (hj : j * (1 + w) = 2 * e - w)
    (hs : s * (2 * e + 3 * w) = 2 * e - w) :
    OneQuestion (m + m) (halfAsk m) e x y j s := by
  have e0 : 0 ≤ e := by linarith
  have e1 : e ≤ 1/2 := by linarith
  have w1 : 0 ≤ w := le_of_lt w0
  have j0 : 0 ≤ j :=
    le_of_mul_le_mul_right (a := 0) (b := j) (c := 1 + w) (by linarith) (by linarith)
  have jl : j < 1 :=
    lt_of_mul_lt_mul_right (a := j) (b := 1) (c := 1 + w) (by linarith) (by linarith)
  have j1 : j ≤ 1 := le_of_lt jl
  have jw : 0 ≤ j * w := mul_nonneg j0 w1
  have c0 : 0 < 1 - j := by linarith
  obtain ⟨a, ha⟩ := quot_exists (2 * e - j) c0
  have a0 : 0 ≤ a :=
    le_of_mul_le_mul_right (a := 0) (b := a) (c := 1 - j) (by linarith) c0
  have a1 : a ≤ 1 :=
    le_of_mul_le_mul_right (a := a) (b := 1) (c := 1 - j) (by linarith) c0
  have d0 : 0 < 2 * e + 3 * w := by linarith
  have s0 : 0 ≤ s :=
    le_of_mul_le_mul_right (a := 0) (b := s) (c := 2 * e + 3 * w) (by linarith) d0
  have s1 : s ≤ 1 :=
    le_of_mul_le_mul_right (a := s) (b := 1) (c := 2 * e + 3 * w) (by linarith) d0
  have ro : IsRule (freeRule (m + m) w (e + w/2)) :=
    freeRule_rule hw w1 (by linarith) (by linarith)
  have ra : IsRule (freeRule (m + m) w a) := freeRule_rule hw w1 a0 a1
  have rv : IsRule (askRule (m + m) w (halfAsk m) (halfSwap m)) :=
    askRule_rule hw w1 (halfAsk m) (halfSwap m)
  have vo : ∀ i : Fin (m + m), 1/2 + w ≤ win (famLaw (m + m) e) bitHit
      (askRule (m + m) w (halfAsk m) (halfSwap m)) (i, false) :=
    fun i => askRule_ord e hw w1 (halfAsk_swap m) (halfAsk_partner m) (halfSwap_ne m) i
  have vp : ∀ i : Fin (m + m), 1 - e ≤ win (famLaw (m + m) e) bitHit
      (askRule (m + m) w (halfAsk m) (halfSwap m)) (i, true) :=
    fun i => askRule_par e0 e1 hw w1 (halfAsk_swap m) (halfAsk_partner m) i
  obtain ⟨fo, fp⟩ := family_free (m + m) e w
  have uo : ∀ h, x ≤ win (famLaw (m + m) e) freeHit
      (freeRule (m + m) w (e + w/2)) h := by
    intro h
    obtain ⟨i, b⟩ := h
    cases b
    · have k := fo (e + w/2) i
      linarith
    · have k := fp (e + w/2) i
      linarith
  have vy : ∀ h, y ≤ win (famLaw (m + m) e) bitHit
      (askRule (m + m) w (halfAsk m) (halfSwap m)) h := by
    intro h
    obtain ⟨i, b⟩ := h
    cases b
    · have k := vo i
      linarith
    · have k := vp i
      linarith
  have ms : 1/2 ≤ (1 - s) * x + s * y := by
    rw [hx, hy]
    linarith
  have mo : 1/2 ≤ (1 - j) * (w/2 + (1 - a)/2) + j * (1/2 + w) := by linarith
  have mq : 1/2 ≤ (1 - j) * (a/2 + (1/2 - e)) + j * (1 - e) := by linarith
  unfold OneQuestion
  refine ⟨family_core (m + m) hN e w x y j s hw w0 h1 h2 hx hy hj hs,
    freeRule (m + m) w (e + w/2), freeRule (m + m) w a,
    askRule (m + m) w (halfAsk m) (halfSwap m), ro, ra, rv,
    askRule_only w (halfAsk m) (halfSwap m), uo, vy, ?_, ?_⟩
  · unfold Feasible
    exact ⟨s0, s1, fun h => mix_lower s0 s1 (uo h) (vy h) ms⟩
  · unfold Feasible
    refine ⟨j0, j1, fun h => ?_⟩
    obtain ⟨i, b⟩ := h
    cases b
    · exact mix_lower j0 j1 (le_of_eq (fo a i).symm) (vo i) mo
    · exact mix_lower j0 j1 (le_of_eq (fp a i).symm) (vp i) mq

/-- For every even N = 2m ≥ 4 on the full stated range of e, one fixed noiseless binary
    question attains the assisted value and both exact purchase probabilities. The gap
    between the designs therefore does not come from choosing the question. -/
theorem family_question (m : ℕ) (hm : 2 ≤ m) (e : ℝ)
    (h1 : 1 / (2 * ((m + m : ℕ) : ℝ)) < e) (h2 : e ≤ 1/2 - 1 / ((m + m : ℕ) : ℝ)) :
    OneQuestion (m + m) (halfAsk m) e (1/2 - e/2 + 1 / (4 * ((m + m : ℕ) : ℝ)))
      (1/2 + 1 / ((m + m : ℕ) : ℝ))
      ((2 * ((m + m : ℕ) : ℝ) * e - 1) / (((m + m : ℕ) : ℝ) + 1))
      ((2 * ((m + m : ℕ) : ℝ) * e - 1) / (2 * ((m + m : ℕ) : ℝ) * e + 3)) := by
  have hN : 2 ≤ m + m := by omega
  have n0 : (0 : ℝ) < ((m + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hw, w0, hl, hq⟩ := range_forms n0 h1
  have e0 : 0 < e := by linarith
  have h3 : e + 1 / ((m + m : ℕ) : ℝ) ≤ 1/2 := by linarith
  have hx : 1/2 - e/2 + 1 / (4 * ((m + m : ℕ) : ℝ)) =
      1/2 - e/2 + 1 / ((m + m : ℕ) : ℝ) / 4 := by rw [hq]
  exact family_question_core m hN e (1 / ((m + m : ℕ) : ℝ)) _ _ _ _ hw w0 hl h3 hx rfl
    (j_form n0 hw) (s_form n0 e0 hw)

/-- The N = 20, e = 1/10 certificate with one fixed question. -/
theorem family_twenty_question :
    OneQuestion (10 + 10) (halfAsk 10) (1/10) (37/80) (11/20) (1/7) (3/7) :=
  family_question_core 10 (by norm_num) (1/10) (1/20) (37/80) (11/20) (1/7) (3/7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/- ### Purchase rates over randomized pairs of distinct labels -/

/-- A randomized list of two distinct labels at every observation. -/
def IsPairRule [Fintype H] (W : M → H × H → ℝ) : Prop :=
  IsRule W ∧ ∀ (m : M) (p : H × H), p.1 = p.2 → W m p = 0

def PairFeasible [Fintype H] [DecidableEq H] [Fintype M] (P : H → M → ℝ) (t q : ℝ)
    (U : M → H → ℝ) (W : M → H × H → ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ ∀ h, t ≤ (1 - q) * win P freeHit U h + q * win P pairHit W h

/-- The least joint purchase probability when the assisted rule lists a distinct pair. -/
def IsPairJoint [Fintype H] [DecidableEq H] [Fintype M] (P : H → M → ℝ) (t j : ℝ) : Prop :=
  (∃ (U : M → H → ℝ) (W : M → H × H → ℝ), IsRule U ∧ IsPairRule W ∧
    PairFeasible P t j U W) ∧
  ∀ (U : M → H → ℝ) (W : M → H × H → ℝ) (q : ℝ),
    IsRule U → IsPairRule W → PairFeasible P t q U W → j ≤ q

/-- The least separate purchase probability over distinct pairs, with favorable ties. -/
def IsPairSeparate [Fintype H] [DecidableEq H] [Fintype M] (P : H → M → ℝ)
    (x y t s : ℝ) : Prop :=
  (∃ (U : M → H → ℝ) (W : M → H × H → ℝ), IsRule U ∧ IsPairRule W ∧
    (∀ h, x ≤ win P freeHit U h) ∧ (∀ h, y ≤ win P pairHit W h) ∧
    PairFeasible P t s U W) ∧
  ∀ (U : M → H → ℝ) (W : M → H × H → ℝ) (q : ℝ), IsRule U → IsPairRule W →
    (∀ h, x ≤ win P freeHit U h) → (∀ h, y ≤ win P pairHit W h) →
    PairFeasible P t q U W → s ≤ q

theorem pair_feasible [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) (hc : 2 ≤ Fintype.card H) {t q : ℝ} {U : M → H → ℝ}
    {V : M → Bit H → ℝ} (hV : IsRule V) (hf : Feasible P t q U V) :
    ∃ W : M → H × H → ℝ, IsPairRule W ∧ PairFeasible P t q U W ∧
      ∀ h, win P bitHit V h ≤ win P pairHit W h := by
  obtain ⟨W, hW, hd, dom⟩ := pair_of_bit hc hV
  obtain ⟨q0, q1, hh⟩ := hf
  have up : ∀ h, win P bitHit V h ≤ win P pairHit W h := fun h => dom P hP h
  refine ⟨W, ⟨hW, hd⟩, ⟨q0, q1, fun h => ?_⟩, up⟩
  exact mix_lower q0 q1 (le_refl _) (up h) (hh h)

theorem bit_feasible [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    {t q : ℝ} {U : M → H → ℝ} {W : M → H × H → ℝ} (hW : IsRule W)
    (hf : PairFeasible P t q U W) :
    ∃ V : M → Bit H → ℝ, IsRule V ∧ Feasible P t q U V ∧
      ∀ h, win P bitHit V h = win P pairHit W h := by
  obtain ⟨V, hV, same⟩ := bit_of_pair hW
  obtain ⟨q0, q1, hh⟩ := hf
  have eq : ∀ h, win P bitHit V h = win P pairHit W h := fun h => same P h
  refine ⟨V, hV, ⟨q0, q1, fun h => ?_⟩, eq⟩
  rw [eq h]
  exact hh h

/-- Bits and distinct pairs have the same attained joint purchase probability. -/
theorem pair_joint [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) (hc : 2 ≤ Fintype.card H) {t j : ℝ} :
    IsJoint P t j ↔ IsPairJoint P t j := by
  constructor
  · intro hj
    obtain ⟨⟨U, V, hU, hV, hf⟩, low⟩ := hj
    obtain ⟨W, hW, hg, _⟩ := pair_feasible hP hc hV hf
    refine ⟨⟨U, W, hU, hW, hg⟩, fun U' W' q hU' hW' hq => ?_⟩
    obtain ⟨V', hV', hq', _⟩ := bit_feasible hW'.1 hq
    exact low U' V' q hU' hV' hq'
  · intro hj
    obtain ⟨⟨U, W, hU, hW, hg⟩, low⟩ := hj
    obtain ⟨V, hV, hf, _⟩ := bit_feasible hW.1 hg
    refine ⟨⟨U, V, hU, hV, hf⟩, fun U' V' q hU' hV' hq => ?_⟩
    obtain ⟨W', hW', hq', _⟩ := pair_feasible hP hc hV' hq
    exact low U' W' q hU' hW' hq'

/-- Bits and distinct pairs have the same attained separate purchase probability,
    including the favorable choice among standalone optima. -/
theorem pair_separate [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    (hP : IsRule P) (hc : 2 ≤ Fintype.card H) {x y t s : ℝ} :
    IsSeparate P x y t s ↔ IsPairSeparate P x y t s := by
  constructor
  · intro hs
    obtain ⟨⟨U, V, hU, hV, hx, hy, hf⟩, low⟩ := hs
    obtain ⟨W, hW, hg, up⟩ := pair_feasible hP hc hV hf
    refine ⟨⟨U, W, hU, hW, hx, fun h => le_trans (hy h) (up h), hg⟩,
      fun U' W' q hU' hW' hx' hy' hq => ?_⟩
    obtain ⟨V', hV', hq', same⟩ := bit_feasible hW'.1 hq
    exact low U' V' q hU' hV' hx' (fun h => by rw [same h]; exact hy' h) hq'
  · intro hs
    obtain ⟨⟨U, W, hU, hW, hx, hy, hg⟩, low⟩ := hs
    obtain ⟨V, hV, hf, same⟩ := bit_feasible hW.1 hg
    refine ⟨⟨U, V, hU, hV, hx, fun h => by rw [same h]; exact hy h, hf⟩,
      fun U' V' q hU' hV' hx' hy' hq => ?_⟩
    obtain ⟨W', hW', hq', up⟩ := pair_feasible hP hc hV' hq
    exact low U' W' q hU' hW' hx' (fun h => le_trans (hy' h) (up h)) hq'

/- ### Limits of real sequences -/

theorem quot_mul {a c : ℝ} (hc : c ≠ 0) : a / c * c = a := by
  have h : c * (1 / c) = 1 := mul_one_div_cancel hc
  have g : a / c = a * (1 / c) := by
    rw [div_eq_mul_inv a c, div_eq_mul_inv (1 : ℝ) c, one_mul]
  rw [g, mul_assoc, mul_comm (1 / c) c, h, mul_one]

theorem tends_low {f : ℕ → ℝ} {a : ℝ} (h : Filter.Tendsto f Filter.atTop (nhds a)) {r : ℝ}
    (r0 : 0 < r) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → a - r < f N := by
  have k := (tendsto_order.mp h).1 (a - r) (by linarith)
  exact Filter.eventually_atTop.mp k

theorem tends_high {f : ℕ → ℝ} {a : ℝ} (h : Filter.Tendsto f Filter.atTop (nhds a)) {r : ℝ}
    (r0 : 0 < r) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → f N < a + r := by
  have k := (tendsto_order.mp h).2 (a + r) (by linarith)
  exact Filter.eventually_atTop.mp k

theorem tends_of {f : ℕ → ℝ} {a : ℝ}
    (lo : ∀ r : ℝ, 0 < r → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → a - r < f N)
    (hi : ∀ r : ℝ, 0 < r → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → f N < a + r) :
    Filter.Tendsto f Filter.atTop (nhds a) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨N0, h⟩ := lo (a - b) (sub_pos.mpr hb)
    have g : ∀ N : ℕ, N0 ≤ N → b < f N := by
      intro N hN
      have k := h N hN
      linarith
    exact Filter.eventually_atTop.mpr ⟨N0, g⟩
  · obtain ⟨N0, h⟩ := hi (b - a) (sub_pos.mpr hb)
    have g : ∀ N : ℕ, N0 ≤ N → f N < b := by
      intro N hN
      have k := h N hN
      linarith
    exact Filter.eventually_atTop.mpr ⟨N0, g⟩

theorem tends_top {f : ℕ → ℝ} (h : ∀ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → K ≤ f N) :
    Filter.Tendsto f Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr (fun K => Filter.eventually_atTop.mpr (h K))

theorem top_ge {f : ℕ → ℝ} (h : Filter.Tendsto f Filter.atTop Filter.atTop) (K : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → K ≤ f N :=
  Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp h K)

theorem nat_scale {c : ℝ} (c0 : 0 < c) (B : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → B ≤ (N : ℝ) * c := by
  obtain ⟨r, hr⟩ := quot_exists B c0
  obtain ⟨N0, h0⟩ := exists_nat_ge r
  refine ⟨N0, fun N hN => ?_⟩
  have h1 : (N0 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have h2 : r ≤ (N : ℝ) := le_trans h0 h1
  have h3 := scale_le h2 (le_of_lt c0)
  linarith

/-- A vanishing positive denominator and a numerator tending to one. -/
theorem ratio_top {j s : ℕ → ℝ} (hj : Filter.Tendsto j Filter.atTop (nhds 0))
    (hs : Filter.Tendsto s Filter.atTop (nhds 1))
    (pos : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 0 < j N) :
    Filter.Tendsto (fun N => s N / j N) Filter.atTop Filter.atTop := by
  refine tends_top (fun K => ?_)
  have k0 : 0 ≤ K * K := mul_self_nonneg K
  have c0 : 0 < 2 * (K * K + 1) := by linarith
  obtain ⟨r, hr⟩ := quot_exists 1 c0
  have r0 : 0 < r :=
    lt_of_mul_lt_mul_right (a := 0) (b := r) (c := 2 * (K * K + 1)) (by linarith)
      (le_of_lt c0)
  obtain ⟨A, hA⟩ := pos
  obtain ⟨B, hB⟩ := tends_high hj r0
  obtain ⟨C, hC⟩ := tends_low hs (r := 1/2) (by norm_num)
  refine ⟨A + B + C, fun N hN => ?_⟩
  have h1 := hA N (by omega)
  have h2 := hB N (by omega)
  have h3 := hC N (by omega)
  have h4 : s N / j N * j N = s N := quot_mul h1.ne'
  have h5 := scale_le (a := K * K + 1) (b := j N) (c := r) (by linarith) (by linarith)
  have h6 : (K * K + 1) * j N ≤ s N := by linarith
  have h7 : K * K + 1 ≤ s N / j N :=
    le_of_mul_le_mul_right (a := K * K + 1) (b := s N / j N) (c := j N)
      (by rw [h4]; exact h6) h1
  have h8 : K ≤ K * K + 1 := by nlinarith [mul_self_nonneg (K - 1), mul_self_nonneg K]
  exact le_trans h8 h7

/-- Joint purchasing vanishes, separate purchasing tends to certainty, the ratio diverges
    and the absolute saving tends to one. -/
def PriceLimits (j s : ℕ → ℝ) : Prop :=
  Filter.Tendsto j Filter.atTop (nhds 0) ∧ Filter.Tendsto s Filter.atTop (nhds 1) ∧
  Filter.Tendsto (fun N => s N / j N) Filter.atTop Filter.atTop ∧
  Filter.Tendsto (fun N => s N - j N) Filter.atTop (nhds 1)

theorem price_limits_of {j s : ℕ → ℝ} (lj : Filter.Tendsto j Filter.atTop (nhds 0))
    (ls : Filter.Tendsto s Filter.atTop (nhds 1))
    (pos : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 0 < j N) : PriceLimits j s := by
  have ld : Filter.Tendsto (fun N => s N - j N) Filter.atTop (nhds (1 - 0)) := ls.sub lj
  rw [sub_zero] at ld
  exact ⟨lj, ls, ratio_top lj ls pos, ld⟩

/- ### Limits in the finite family -/

/-- The exact joint rate of the family with n ordinary labels. -/
noncomputable def jRate (n e : ℝ) : ℝ := (2 * n * e - 1) / (n + 1)

/-- The exact separate rate of the family with n ordinary labels. -/
noncomputable def sRate (n e : ℝ) : ℝ := (2 * n * e - 1) / (2 * n * e + 3)

theorem rate_forms {n e : ℝ} (n0 : 0 < n) (e0 : 0 < e) :
    jRate n e * (n + 1) = 2 * n * e - 1 ∧
      sRate n e * (2 * n * e + 3) = 2 * n * e - 1 := by
  have h1 : 0 < n + 1 := by linarith
  have p : 0 < n * e := mul_pos n0 e0
  have h2 : 0 < 2 * n * e + 3 := by linarith
  unfold jRate sRate
  exact ⟨quot_mul h1.ne', quot_mul h2.ne'⟩

theorem jRate_low {n e r : ℝ} (n0 : 0 < n) (e0 : 0 < e) (e1 : e ≤ 1/2) (r0 : 0 < r)
    (h : 2 ≤ n * r) : 2 * e - r < jRate n e := by
  have f := (rate_forms n0 e0).1
  exact lt_of_mul_lt_mul_right (a := 2 * e - r) (b := jRate n e) (c := n + 1)
    (by rw [f]; linarith) (by linarith)

theorem jRate_high {n e : ℝ} (n0 : 0 < n) (e0 : 0 < e) : jRate n e < 2 * e := by
  have f := (rate_forms n0 e0).1
  exact lt_of_mul_lt_mul_right (a := jRate n e) (b := 2 * e) (c := n + 1)
    (by rw [f]; linarith) (by linarith)

theorem jRate_pos {n e : ℝ} (n0 : 0 < n) (e0 : 0 < e) (h : 1 < 2 * n * e) :
    0 < jRate n e := by
  have f := (rate_forms n0 e0).1
  exact lt_of_mul_lt_mul_right (a := 0) (b := jRate n e) (c := n + 1)
    (by rw [f]; linarith) (by linarith)

theorem sRate_low {n e r : ℝ} (n0 : 0 < n) (e0 : 0 < e) (r0 : 0 < r)
    (h : 4 ≤ n * e * r) : 1 - r < sRate n e := by
  have f := (rate_forms n0 e0).2
  have p : 0 < n * e := mul_pos n0 e0
  exact lt_of_mul_lt_mul_right (a := 1 - r) (b := sRate n e) (c := 2 * n * e + 3)
    (by rw [f]; linarith) (by linarith)

theorem sRate_high {n e : ℝ} (n0 : 0 < n) (e0 : 0 < e) : sRate n e < 1 := by
  have f := (rate_forms n0 e0).2
  have p : 0 < n * e := mul_pos n0 e0
  exact lt_of_mul_lt_mul_right (a := sRate n e) (b := 1) (c := 2 * n * e + 3)
    (by rw [f]; linarith) (by linarith)

/-- Parameter conditions of the exact family, with w for 1/n and v for 1/(2n). -/
theorem range_of_gap {n e c g w v : ℝ} (n0 : 0 < n) (hw : n * w = 1) (hv : 2 * n * v = 1)
    (hg : c + 2 * g = 1/2) (a : e < c + g) (b : 1 ≤ n * e) (d : 1 ≤ n * g) :
    0 < e ∧ v < e ∧ e ≤ 1/2 - w ∧ e ≤ 1/2 := by
  have e0 : 0 < e :=
    lt_of_mul_lt_mul_right (a := 0) (b := e) (c := n) (by linarith) (le_of_lt n0)
  have w0 : 0 < w :=
    lt_of_mul_lt_mul_right (a := 0) (b := w) (c := n) (by linarith) (le_of_lt n0)
  have w1 : w ≤ g := le_of_mul_le_mul_left (a := w) (b := g) (c := n) (by linarith) n0
  have v1 : v < e :=
    lt_of_mul_lt_mul_right (a := v) (b := e) (c := 2 * n) (by linarith) (by linarith)
  exact ⟨e0, v1, by linarith, by linarith⟩

/-- Every parameter sequence with limit below 1/2 and N e(N) unbounded eventually lies in
    the range of the exact family. -/
theorem family_eventual {e : ℕ → ℝ} {c : ℝ} (c1 : c < 1/2)
    (he : Filter.Tendsto e Filter.atTop (nhds c))
    (hp : Filter.Tendsto (fun N : ℕ => (N : ℝ) * e N) Filter.atTop Filter.atTop) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 0 < (N : ℝ) ∧ 0 < e N ∧ e N ≤ 1/2 ∧
      1 < 2 * (N : ℝ) * e N ∧
      Exact N (e N) (1/2 - e N / 2 + 1 / (4 * (N : ℝ))) (1/2 + 1 / (N : ℝ))
        (jRate (N : ℝ) (e N)) (sRate (N : ℝ) (e N)) := by
  obtain ⟨g, hh⟩ := quot_exists (1/2 - c) (c := 2) (by norm_num)
  have hg : c + 2 * g = 1/2 := by linarith
  have g0 : 0 < g := by linarith
  obtain ⟨A, hA⟩ := tends_high he g0
  obtain ⟨B, hB⟩ := top_ge hp 1
  obtain ⟨C, hC⟩ := nat_scale g0 1
  refine ⟨A + B + C + 4, fun N hN => ?_⟩
  have h4 : 4 ≤ N := by omega
  have a := hA N (by omega)
  have b : 1 ≤ (N : ℝ) * e N := hB N (by omega)
  have d := hC N (by omega)
  have n0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have n2 : 0 < 2 * (N : ℝ) := by linarith
  have big : 1 < 2 * (N : ℝ) * e N := by linarith
  obtain ⟨e0, v1, w1, e1⟩ := range_of_gap (w := 1 / (N : ℝ)) (v := 1 / (2 * (N : ℝ))) n0
    (mul_one_div_cancel n0.ne') (mul_one_div_cancel n2.ne') hg a b d
  exact ⟨n0, e0, e1, big, family_exact N h4 (e N) v1 w1⟩

/-- Limits of both exact rates whenever e(N) tends to c and N e(N) is unbounded. -/
theorem family_limits {e : ℕ → ℝ} {c : ℝ} (c1 : c < 1/2)
    (he : Filter.Tendsto e Filter.atTop (nhds c))
    (hp : Filter.Tendsto (fun N : ℕ => (N : ℝ) * e N) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun N : ℕ => jRate (N : ℝ) (e N)) Filter.atTop (nhds (2 * c)) ∧
    Filter.Tendsto (fun N : ℕ => sRate (N : ℝ) (e N)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun N : ℕ => sRate (N : ℝ) (e N) - jRate (N : ℝ) (e N))
      Filter.atTop (nhds (1 - 2 * c)) := by
  obtain ⟨A, hA⟩ := family_eventual c1 he hp
  have lj : Filter.Tendsto (fun N : ℕ => jRate (N : ℝ) (e N)) Filter.atTop
      (nhds (2 * c)) := by
    refine tends_of (fun r r0 => ?_) (fun r r0 => ?_)
    · obtain ⟨B, hB⟩ := tends_low he (r := r/4) (by linarith)
      obtain ⟨C, hC⟩ := nat_scale (c := r/2) (by linarith) 2
      refine ⟨A + B + C, fun N hN => ?_⟩
      obtain ⟨n0, e0, e1, _, _⟩ := hA N (by omega)
      have b := hB N (by omega)
      have k := jRate_low (r := r/2) n0 e0 e1 (by linarith) (hC N (by omega))
      have g : 2 * c - r < jRate (N : ℝ) (e N) := by linarith
      exact g
    · obtain ⟨B, hB⟩ := tends_high he (r := r/2) (by linarith)
      refine ⟨A + B, fun N hN => ?_⟩
      obtain ⟨n0, e0, _, _, _⟩ := hA N (by omega)
      have b := hB N (by omega)
      have k := jRate_high n0 e0
      have g : jRate (N : ℝ) (e N) < 2 * c + r := by linarith
      exact g
  have ls : Filter.Tendsto (fun N : ℕ => sRate (N : ℝ) (e N)) Filter.atTop (nhds 1) := by
    refine tends_of (fun r r0 => ?_) (fun r r0 => ?_)
    · obtain ⟨q, hq⟩ := quot_exists 4 r0
      obtain ⟨B, hB⟩ := top_ge hp q
      refine ⟨A + B, fun N hN => ?_⟩
      obtain ⟨n0, e0, _, _, _⟩ := hA N (by omega)
      have b : q ≤ (N : ℝ) * e N := hB N (by omega)
      have z := scale_le b (le_of_lt r0)
      have big : 4 ≤ (N : ℝ) * e N * r := by linarith
      exact sRate_low n0 e0 r0 big
    · refine ⟨A, fun N hN => ?_⟩
      obtain ⟨n0, e0, _, _, _⟩ := hA N hN
      have k := sRate_high n0 e0
      have g : sRate (N : ℝ) (e N) < 1 + r := by linarith
      exact g
  exact ⟨lj, ls, ls.sub lj⟩

/-- The full vanishing-overlap regime at target 1/2. For every sequence with e(N) tending
    to zero and N e(N) unbounded, the instances are eventually exact, the joint rate
    vanishes, the separate rate tends to one, the ratio diverges and the saving tends
    to one. -/
theorem family_regime {e : ℕ → ℝ} (he : Filter.Tendsto e Filter.atTop (nhds 0))
    (hp : Filter.Tendsto (fun N : ℕ => (N : ℝ) * e N) Filter.atTop Filter.atTop) :
    (∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      Exact N (e N) (1/2 - e N / 2 + 1 / (4 * (N : ℝ))) (1/2 + 1 / (N : ℝ))
        (jRate (N : ℝ) (e N)) (sRate (N : ℝ) (e N))) ∧
    PriceLimits (fun N : ℕ => jRate (N : ℝ) (e N)) (fun N : ℕ => sRate (N : ℝ) (e N)) := by
  have c1 : (0 : ℝ) < 1/2 := by norm_num
  obtain ⟨A, hA⟩ := family_eventual c1 he hp
  obtain ⟨lj, ls, _⟩ := family_limits c1 he hp
  have z : 2 * (0 : ℝ) = 0 := by norm_num
  rw [z] at lj
  have pos : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 0 < jRate (N : ℝ) (e N) := by
    refine ⟨A, fun N hN => ?_⟩
    obtain ⟨n0, e0, _, h, _⟩ := hA N hN
    exact jRate_pos n0 e0 h
  exact ⟨⟨A, fun N hN => (hA N hN).2.2.2.2⟩, price_limits_of lj ls pos⟩

/- ### The sequence N^(-1/2), described as the positive solution of N u^2 = 1 -/

theorem cast_one_le {N : ℕ} (h : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ) := by
  have k : ((1 : ℕ) : ℝ) = 1 := by norm_num
  have g : ((1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h
  exact le_trans (le_of_eq k.symm) g

theorem cast_two_le {N : ℕ} (h : 2 ≤ N) : (2 : ℝ) ≤ (N : ℝ) := by
  have k : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have g : ((2 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h
  exact le_trans (le_of_eq k.symm) g

/-- Existence of the positive inverse square root, by minimizing over [0,1]. -/
theorem inv_root {n : ℝ} (hn : 1 ≤ n) : ∃ u : ℝ, 0 < u ∧ n * (u * u) = 1 := by
  have n0 : 0 < n := by linarith
  have k1 : Continuous (fun p : ℝ × Unit => p.1) := continuous_fst
  have k2 : Continuous (fun p : ℝ × Unit => p.1 * p.1) := k1.mul k1
  have k3 : Continuous (fun p : ℝ × Unit => n * (p.1 * p.1)) := continuous_const.mul k2
  have k0 : Continuous (fun _ : ℝ × Unit => (1 : ℝ)) := continuous_const
  have cl : IsClosed (setOf (fun p : ℝ × Unit => 1 ≤ n * (p.1 * p.1))) := isClosed_le k0 k3
  have start : 1 ≤ n * ((1 : ℝ) * 1) := by linarith
  obtain ⟨r, x, ⟨r0, r1, _, hr⟩, low⟩ := least (X := Unit) (S := Set.univ) isCompact_univ cl
    ⟨1, (), by norm_num, by norm_num, Set.mem_univ (), start⟩
  have hr' : 1 ≤ n * (r * r) := hr
  have rp : 0 < r := by
    by_cases c : 0 < r
    · exact c
    · have k : r = 0 := le_antisymm (not_lt.mp c) r0
      have h := hr'
      rw [k] at h
      have z : False := by linarith
      exact z.elim
  refine ⟨r, rp, ?_⟩
  by_cases c : n * (r * r) ≤ 1
  · exact le_antisymm c hr'
  · have c' : 1 < n * (r * r) := not_le.mp c
    obtain ⟨δ, hδ⟩ := quot_exists (n * (r * r) - 1) (c := 2 * n) (by linarith)
    have d0 : 0 < δ :=
      lt_of_mul_lt_mul_right (a := 0) (b := δ) (c := 2 * n) (by linarith) (by linarith)
    have rr := scale_le r1 r0
    have rr' : r * r ≤ r := by linarith
    have m1 := scale_le rr' (le_of_lt n0)
    have m2 : 0 < n * r := mul_pos n0 rp
    have d1 : δ ≤ r :=
      le_of_mul_le_mul_right (a := δ) (b := r) (c := 2 * n) (by linarith) (by linarith)
    have m3 := scale_le r1 (le_of_lt d0)
    have m4 := scale_le m3 (le_of_lt n0)
    have m5 : 0 ≤ n * (δ * δ) :=
      mul_nonneg (le_of_lt n0) (mul_nonneg (le_of_lt d0) (le_of_lt d0))
    have good : 1 ≤ n * ((r - δ) * (r - δ)) := by linarith
    have bad := low (r - δ) () (by linarith) (by linarith) (Set.mem_univ ()) good
    have z : False := by linarith
    exact z.elim

theorem root_seq : ∃ u : ℕ → ℝ,
    ∀ N : ℕ, 1 ≤ N → 0 < u N ∧ (N : ℝ) * (u N * u N) = 1 := by
  have h : ∀ N : ℕ, ∃ v : ℝ, 1 ≤ N → 0 < v ∧ (N : ℝ) * (v * v) = 1 := by
    intro N
    by_cases c : 1 ≤ N
    · obtain ⟨v, hv⟩ := inv_root (cast_one_le c)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun k => absurd k c⟩
  exact Classical.skolem.mp h

theorem root_limits {u : ℕ → ℝ}
    (hu : ∀ N : ℕ, 1 ≤ N → 0 < u N ∧ (N : ℝ) * (u N * u N) = 1) :
    Filter.Tendsto u Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun N : ℕ => (N : ℝ) * u N) Filter.atTop Filter.atTop := by
  constructor
  · refine tends_of (fun r r0 => ⟨1, fun N hN => ?_⟩) (fun r r0 => ?_)
    · have h1 := (hu N hN).1
      linarith
    · obtain ⟨A, hA⟩ := nat_scale (mul_pos r0 r0) 2
      refine ⟨A + 1, fun N hN => ?_⟩
      obtain ⟨u0, hh⟩ := hu N (by omega)
      have a := hA N (by omega)
      have n0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have g : u N < r := by
        by_cases c : u N < r
        · exact c
        · have c1 : r ≤ u N := not_lt.mp c
          have m1 := scale_le c1 (le_of_lt r0)
          have m2 := scale_le c1 (le_of_lt u0)
          have m3 : r * r ≤ u N * u N := by linarith
          have m4 := scale_le m3 (le_of_lt n0)
          have z : False := by linarith
          exact z.elim
      linarith
  · refine tends_top (fun K => ?_)
    obtain ⟨A, hA⟩ := nat_scale (c := 1) (by norm_num) (K * K + 1)
    refine ⟨A + 1, fun N hN => ?_⟩
    obtain ⟨u0, hh⟩ := hu N (by omega)
    have a := hA N (by omega)
    have n0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have m0 : 0 < (N : ℝ) * u N := mul_pos n0 u0
    have mm : (N : ℝ) * u N * ((N : ℝ) * u N) = (N : ℝ) := by
      have k : (N : ℝ) * u N * ((N : ℝ) * u N) =
          (N : ℝ) * ((N : ℝ) * (u N * u N)) := by linarith
      rw [k, hh, mul_one]
    have g : K ≤ (N : ℝ) * u N := by
      by_cases c : K ≤ (N : ℝ) * u N
      · exact c
      · have c1 : (N : ℝ) * u N < K := not_le.mp c
        have m1 := scale_le (le_of_lt c1) (le_of_lt m0)
        have m2 := scale_le (le_of_lt c1) (le_of_lt (lt_trans m0 c1))
        have z : False := by linarith
        exact z.elim
    exact g

/-- The full sequence e = N^(-1/2) at target 1/2. The hypothesis determines u(N) as the
    positive inverse square root of N, and root_seq shows that such a sequence exists. -/
theorem family_root {u : ℕ → ℝ}
    (hu : ∀ N : ℕ, 1 ≤ N → 0 < u N ∧ (N : ℝ) * (u N * u N) = 1) :
    (∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      Exact N (u N) (1/2 - u N / 2 + 1 / (4 * (N : ℝ))) (1/2 + 1 / (N : ℝ))
        (jRate (N : ℝ) (u N)) (sRate (N : ℝ) (u N))) ∧
    PriceLimits (fun N : ℕ => jRate (N : ℝ) (u N)) (fun N : ℕ => sRate (N : ℝ) (u N)) :=
  family_regime (root_limits hu).1 (root_limits hu).2

/- ### Sharpness limits at a fixed distance d -/

theorem ratio_cancel {R J S p m q : ℝ} (q0 : 0 < q) (h1 : J * m = q) (h2 : S * p = q)
    (h3 : R * J = S) : R * p = m := by
  have a : R * p * q = R * J * p * m := by
    rw [← h1]
    linarith
  have k : R * p * q = m * q := by
    rw [a, h3, h2]
    exact mul_comm q m
  exact le_antisymm (le_of_mul_le_mul_right (le_of_eq k) q0)
    (le_of_mul_le_mul_right (le_of_eq k.symm) q0)

theorem ratio_form {n e : ℝ} (n0 : 0 < n) (e0 : 0 < e) (h : 1 < 2 * n * e) :
    sRate n e / jRate n e * (2 * n * e + 3) = n + 1 := by
  obtain ⟨f1, f2⟩ := rate_forms n0 e0
  have j0 := jRate_pos n0 e0 h
  have q0 : 0 < 2 * n * e - 1 := by linarith
  have f3 : sRate n e / jRate n e * jRate n e = sRate n e := quot_mul j0.ne'
  exact ratio_cancel q0 f1 f2 f3

theorem ratio_low {n e r L R : ℝ} (n0 : 0 < n) (e0 : 0 < e) (r0 : 0 < r) (L1 : 1 ≤ L)
    (hL : L * e = 1/2) (f : R * (2 * n * e + 3) = n + 1) (b : 3 * L ≤ n * (e * r)) :
    L - r < R := by
  have p : 0 < n * e := mul_pos n0 e0
  have z : n * (L * e) = n * (1/2) := by rw [hL]
  exact lt_of_mul_lt_mul_right (a := L - r) (b := R) (c := 2 * n * e + 3)
    (by rw [f]; linarith) (by linarith)

theorem ratio_high {n e L R : ℝ} (n0 : 0 < n) (e0 : 0 < e) (L1 : 1 ≤ L)
    (hL : L * e = 1/2) (f : R * (2 * n * e + 3) = n + 1) : R < L := by
  have p : 0 < n * e := mul_pos n0 e0
  have z : n * (L * e) = n * (1/2) := by rw [hL]
  exact lt_of_mul_lt_mul_right (a := R) (b := L) (c := 2 * n * e + 3)
    (by rw [f]; linarith) (by linarith)

theorem ratio_fixed {e L : ℝ} (e0 : 0 < e) (e1 : e ≤ 1/2) (hL : L * e = 1/2) :
    Filter.Tendsto (fun N : ℕ => sRate (N : ℝ) e / jRate (N : ℝ) e) Filter.atTop
      (nhds L) := by
  have L1 : 1 ≤ L :=
    le_of_mul_le_mul_right (a := 1) (b := L) (c := e) (by linarith) e0
  obtain ⟨A, hA⟩ := nat_scale e0 2
  have form : ∀ N : ℕ, A + 1 ≤ N → 0 < (N : ℝ) ∧
      sRate (N : ℝ) e / jRate (N : ℝ) e * (2 * (N : ℝ) * e + 3) = (N : ℝ) + 1 := by
    intro N hN
    have n0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have a := hA N (by omega)
    have big : 1 < 2 * (N : ℝ) * e := by linarith
    exact ⟨n0, ratio_form n0 e0 big⟩
  refine tends_of (fun r r0 => ?_) (fun r r0 => ?_)
  · obtain ⟨B, hB⟩ := nat_scale (mul_pos e0 r0) (3 * L)
    refine ⟨A + 1 + B, fun N hN => ?_⟩
    obtain ⟨n0, f⟩ := form N (by omega)
    have b := hB N (by omega)
    exact ratio_low n0 e0 r0 L1 hL f b
  · refine ⟨A + 1, fun N hN => ?_⟩
    obtain ⟨n0, f⟩ := form N hN
    have k := ratio_high n0 e0 L1 hL f
    have g : L < L + r := by linarith
    exact lt_trans k g

theorem double_form {d z : ℝ} (h : z * (1/2) = d) : 1 - 2 * (1/2 - d) = z := by
  linarith

/-- Sharpness at target t = 1/2 for every fixed 0 < d < 1/2. The permutation distance is
    exactly d, the ratio tends to t/(t-d) and the saving tends to d/t. -/
theorem family_fixed {d : ℝ} (d0 : 0 < d) (d1 : d < 1/2) :
    (∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → IsPermDist (famLaw N (1/2 - d)) d ∧
      Exact N (1/2 - d) (1/2 - (1/2 - d) / 2 + 1 / (4 * (N : ℝ))) (1/2 + 1 / (N : ℝ))
        (jRate (N : ℝ) (1/2 - d)) (sRate (N : ℝ) (1/2 - d))) ∧
    Filter.Tendsto (fun N : ℕ => jRate (N : ℝ) (1/2 - d)) Filter.atTop
      (nhds (1 - 2 * d)) ∧
    Filter.Tendsto (fun N : ℕ => sRate (N : ℝ) (1/2 - d)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun N : ℕ => sRate (N : ℝ) (1/2 - d) / jRate (N : ℝ) (1/2 - d))
      Filter.atTop (nhds ((1/2) / (1/2 - d))) ∧
    Filter.Tendsto (fun N : ℕ => sRate (N : ℝ) (1/2 - d) - jRate (N : ℝ) (1/2 - d))
      Filter.atTop (nhds (d / (1/2))) := by
  have e0 : 0 < 1/2 - d := by linarith
  have e1 : 1/2 - d ≤ 1/2 := by linarith
  have e2 : 1/2 - d < 1/2 := by linarith
  have he : Filter.Tendsto (fun _ : ℕ => 1/2 - d) Filter.atTop (nhds (1/2 - d)) :=
    tendsto_const_nhds
  have hp : Filter.Tendsto (fun N : ℕ => (N : ℝ) * (1/2 - d)) Filter.atTop Filter.atTop :=
    tends_top (fun K => nat_scale e0 K)
  obtain ⟨A, hA⟩ := family_eventual (e := fun _ : ℕ => 1/2 - d) e2 he hp
  obtain ⟨lj, ls, ld⟩ := family_limits (e := fun _ : ℕ => 1/2 - d) e2 he hp
  have z1 : 2 * (1/2 - d) = 1 - 2 * d := by linarith
  have z2 : 1 - 2 * (1/2 - d) = d / (1/2) :=
    double_form (quot_mul (a := d) (c := 1/2) (by norm_num))
  rw [z2] at ld
  rw [z1] at lj
  have perm : ∀ N : ℕ, 0 < N → IsPermDist (famLaw N (1/2 - d)) d := by
    intro N hN
    have k : IsPermDist (famLaw N (1/2 - d)) (1/2 - (1/2 - d)) :=
      family_perm_dist hN (le_of_lt e0) e1
    have z : 1/2 - (1/2 - d) = d := by linarith
    rw [z] at k
    exact k
  have hL : (1/2) / (1/2 - d) * (1/2 - d) = 1/2 := quot_mul e0.ne'
  refine ⟨⟨A, fun N hN => ⟨perm N (Nat.cast_pos.mp (hA N hN).1), (hA N hN).2.2.2.2⟩⟩,
    lj, ls, ratio_fixed e0 e1 hL, ld⟩

/- ### The threshold construction along every large N with deficit N^(-1/2) -/

/-- Two rates controlled by a vanishing sequence. -/
theorem rate_limits {u j s : ℕ → ℝ} {c k : ℝ} {A : ℕ} (c0 : 0 < c) (k0 : 0 < k)
    (ul : Filter.Tendsto u Filter.atTop (nhds 0))
    (h : ∀ N : ℕ, A ≤ N → 0 < j N ∧ j N * c ≤ u N ∧ s N ≤ 1 ∧
      (1 - s N) * k ≤ 4 * u N) : PriceLimits j s := by
  have lj : Filter.Tendsto j Filter.atTop (nhds 0) := by
    refine tends_of (fun r r0 => ⟨A, fun N hN => ?_⟩) (fun r r0 => ?_)
    · have h1 := (h N hN).1
      linarith
    · obtain ⟨B, hB⟩ := tends_high ul (mul_pos r0 c0)
      refine ⟨A + B, fun N hN => ?_⟩
      have h1 := (h N (by omega)).2.1
      have b := hB N (by omega)
      have g : j N < r :=
        lt_of_mul_lt_mul_right (a := j N) (b := r) (c := c) (by linarith) (le_of_lt c0)
      linarith
  have ls : Filter.Tendsto s Filter.atTop (nhds 1) := by
    refine tends_of (fun r r0 => ?_) (fun r r0 => ⟨A, fun N hN => ?_⟩)
    · have r4 : 0 < r / 4 := by linarith
      obtain ⟨B, hB⟩ := tends_high ul (mul_pos r4 k0)
      refine ⟨A + B, fun N hN => ?_⟩
      have h1 := (h N (by omega)).2.2.2
      have b := hB N (by omega)
      have g : 1 - s N < r :=
        lt_of_mul_lt_mul_right (a := 1 - s N) (b := r) (c := k) (by linarith) (le_of_lt k0)
      linarith
    · have h1 := (h N hN).2.2.1
      linarith
  exact price_limits_of lj ls ⟨A, fun N hN => (h N hN).1⟩

/-- Explicit control of both rates once the off-diagonal mass l is at most 2u^2. -/
theorem thr_bounds {t u a l δ s j : ℝ} (t0 : 0 < t) (t1 : t < 1) (u0 : 0 < u) (u1 : u ≤ 1)
    (l0 : 0 ≤ l) (lu : l ≤ 2 * (u * u)) (ha : a * (1 + u) = u) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (hj : j * (1 - t + u) = u) (hs : s * (l * δ + t * a) = t * a) :
    0 < j ∧ j * (1 - t) ≤ u ∧ s ≤ 1 ∧ (1 - s) * t ≤ 4 * u := by
  have b0 : 0 < 1 - t + u := by linarith
  have c0 : 0 < 1 + u := by linarith
  have j0 : 0 < j :=
    lt_of_mul_lt_mul_right (a := 0) (b := j) (c := 1 - t + u) (by linarith) (le_of_lt b0)
  have ju : 0 ≤ j * u := mul_nonneg (le_of_lt j0) (le_of_lt u0)
  have a0 : 0 < a :=
    lt_of_mul_lt_mul_right (a := 0) (b := a) (c := 1 + u) (by linarith) (le_of_lt c0)
  have A0 : 0 < t * a := mul_pos t0 a0
  have B0 : 0 ≤ l * δ := mul_nonneg l0 δ0
  have B1 := scale_le δ1 l0
  have s1 : s ≤ 1 :=
    le_of_mul_le_mul_right (a := s) (b := 1) (c := l * δ + t * a) (by linarith) (by linarith)
  have z0 : 0 ≤ 1 - s := by linarith
  have m1 : 0 ≤ (1 - s) * (l * δ) := mul_nonneg z0 B0
  have m2 : (1 - s) * (t * a) ≤ 2 * (u * u) := by linarith
  have m3 := scale_le m2 (le_of_lt c0)
  have m4 : (1 + u) * ((1 - s) * (t * a)) = (1 - s) * t * u := by
    have k : (1 + u) * ((1 - s) * (t * a)) = (1 - s) * t * (a * (1 + u)) := by linarith
    rw [k, ha]
  have m5 := scale_le u1 (mul_nonneg (le_of_lt u0) (le_of_lt u0))
  rw [m4] at m3
  have m6 : (1 - s) * t ≤ 4 * u :=
    le_of_mul_le_mul_right (a := (1 - s) * t) (b := 4 * u) (c := u) (by linarith) u0
  exact ⟨j0, by linarith, s1, m6⟩

/-- The construction is valid for every N ≥ 2 with N u^2 = 1 and 2u ≤ t. -/
theorem thr_params {N : ℕ} {t u l w D : ℝ} (hN : 2 ≤ N) (t0 : 0 < t) (t1 : t < 1)
    (tD : t ≤ D) (D1 : D ≤ 1) (u0 : 0 < u) (ut : 2 * u ≤ t) (hu : (N : ℝ) * (u * u) = 1)
    (hw : (N : ℝ) * w = 1) (hl : l * ((N : ℝ) - 1) = 1 - t) :
    Params N t u l w D ∧ l ≤ 2 * (u * u) := by
  have n2 : (2 : ℝ) ≤ (N : ℝ) := cast_two_le hN
  have n0 : (0 : ℝ) < (N : ℝ) := by linarith
  have n1 : 0 < (N : ℝ) - 1 := by linarith
  have w0 : 0 < w :=
    lt_of_mul_lt_mul_right (a := 0) (b := w) (c := (N : ℝ)) (by linarith) (le_of_lt n0)
  have l0 : 0 < l :=
    lt_of_mul_lt_mul_right (a := 0) (b := l) (c := (N : ℝ) - 1) (by linarith) (le_of_lt n1)
  have u1 : u ≤ 1 := by linarith
  have uu := scale_le u1 (le_of_lt u0)
  have lu : l ≤ 2 * (u * u) :=
    le_of_mul_le_mul_right (a := l) (b := 2 * (u * u)) (c := (N : ℝ) - 1) (by linarith) n1
  have lt1 : l ≤ t := by linarith
  have ut1 : u ≤ t := by linarith
  exact ⟨⟨hw, w0, l0, lt1, hl, t1, u0, ut1, tD, D1, hN⟩, lu⟩

/-- All exact quantities of one threshold instance. The free laws are those of thrLaw. -/
def ThrCase (N : ℕ) (t u l w D x y j s : ℝ) : Prop :=
  IsRule (thrLaw N t u l w D) ∧ IsDiameter (thrLaw N t u l w D) D ∧
  IsPermDist (thrLaw N t u l w D) D ∧ IsValue (thrLaw N t u l w D) freeHit x ∧
  IsValue (thrLaw N t u l w D) bitHit y ∧ x < t ∧ t ≤ y ∧
  IsJoint (thrLaw N t u l w D) t j ∧ IsSeparate (thrLaw N t u l w D) x y t s

theorem thr_case {N : ℕ} {t u l w D : ℝ} (hp : Params N t u l w D) (t0 : 0 < t)
    (u1 : u ≤ 1) (lu : l ≤ 2 * (u * u)) :
    ∃ x y j s : ℝ, ThrCase N t u l w D x y j s ∧
      0 < j ∧ j * (1 - t) ≤ u ∧ s ≤ 1 ∧ (1 - s) * t ≤ 4 * u := by
  have hp' := hp
  obtain ⟨hw, w0, l0, lt1, hl, t1, u0, ut, tD, D1, hN⟩ := hp'
  have b0 : 0 < 1 - t + u := by linarith
  have c0 : 0 < 1 + u := by linarith
  obtain ⟨a, ha⟩ := quot_exists u c0
  obtain ⟨j, hj⟩ := quot_exists u b0
  obtain ⟨β, γ, δ, β0, γ0, δ0, hsum, hB, hD, hC⟩ :=
    balance (t := t) (e := u) (l := l) (b := 1 - t + u) (c := 1 - D) (D := D) l0
      (le_of_lt u0) (by linarith) b0 (by linarith) tD (by linarith) (by linarith)
  have a0 : 0 < a :=
    lt_of_mul_lt_mul_right (a := 0) (b := a) (c := 1 + u) (by linarith) (le_of_lt c0)
  have A0 : 0 < t * a := mul_pos t0 a0
  have B0 : 0 ≤ l * δ := mul_nonneg (le_of_lt l0) δ0
  have d0 : 0 < l * δ + t * a := by linarith
  obtain ⟨s, hs⟩ := quot_exists (t * a) d0
  have δ1 : δ ≤ 1 := by linarith
  have xt : t * (1 - a) < t := by linarith
  have ty : t ≤ t + l * δ := by linarith
  refine ⟨t * (1 - a), t + l * δ, j, s, ?_,
    thr_bounds t0 t1 u0 u1 (le_of_lt l0) lu ha δ0 δ1 hj hs⟩
  exact ⟨thr_is_rule hp, thr_diameter hp, thr_perm hp, thr_value_free hp ha,
    thr_value_bit hp β0 γ0 δ0 hsum hB hD hC, xt, ty, thr_joint hp hj,
    thr_separate hp ha β0 γ0 δ0 hsum hB hD hC hs⟩

/-- Diameter control fails along the full sequence. For every fixed 0 < t < 1 and D in
    [t,1], the thrLaw instances with N ordinary labels, off-diagonal mass (1-t)/(N-1) and
    B deficit N^(-1/2) are valid for every sufficiently large N. Both distances equal D,
    the joint rate vanishes, the separate rate tends to one, the ratio diverges and the
    saving tends to one. -/
theorem threshold_root {u : ℕ → ℝ}
    (hu : ∀ N : ℕ, 1 ≤ N → 0 < u N ∧ (N : ℝ) * (u N * u N) = 1)
    {t D : ℝ} (t0 : 0 < t) (t1 : t < 1) (tD : t ≤ D) (D1 : D ≤ 1) :
    ∃ x y j s : ℕ → ℝ,
      (∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        ThrCase N t (u N) ((1 - t) / ((N : ℝ) - 1)) (1 / (N : ℝ)) D
          (x N) (y N) (j N) (s N)) ∧
      PriceLimits j s := by
  have ul := (root_limits hu).1
  obtain ⟨A, hA⟩ := tends_high ul (r := t/2) (by linarith)
  have pick : ∀ N : ℕ, ∃ z : ℝ × ℝ × ℝ × ℝ, A + 2 ≤ N →
      ThrCase N t (u N) ((1 - t) / ((N : ℝ) - 1)) (1 / (N : ℝ)) D
        z.1 z.2.1 z.2.2.1 z.2.2.2 ∧
      0 < z.2.2.1 ∧ z.2.2.1 * (1 - t) ≤ u N ∧ z.2.2.2 ≤ 1 ∧
      (1 - z.2.2.2) * t ≤ 4 * u N := by
    intro N
    by_cases hN : A + 2 ≤ N
    · obtain ⟨u0, hh⟩ := hu N (by omega)
      have ua := hA N (by omega)
      have ut : 2 * u N ≤ t := by linarith
      have u1 : u N ≤ 1 := by linarith
      have h2 : 2 ≤ N := by omega
      have n2 : (2 : ℝ) ≤ (N : ℝ) := cast_two_le h2
      have n0 : (0 : ℝ) < (N : ℝ) := by linarith
      have n1 : 0 < (N : ℝ) - 1 := by linarith
      obtain ⟨hp, lu⟩ := thr_params (l := (1 - t) / ((N : ℝ) - 1)) (w := 1 / (N : ℝ))
        (D := D) h2 t0 t1 tD D1 u0 ut hh (mul_one_div_cancel n0.ne') (quot_mul n1.ne')
      obtain ⟨x, y, j, s, hc, hb⟩ := thr_case hp t0 u1 lu
      exact ⟨(x, y, j, s), fun _ => ⟨hc, hb⟩⟩
    · exact ⟨(0, 0, 0, 0), fun k => absurd k hN⟩
  obtain ⟨z, hz⟩ := Classical.skolem.mp pick
  have t2 : 0 < 1 - t := by linarith
  refine ⟨fun N => (z N).1, fun N => (z N).2.1, fun N => (z N).2.2.1,
    fun N => (z N).2.2.2, ⟨A + 2, fun N hN => (hz N hN).1⟩, ?_⟩
  exact rate_limits (A := A + 2) (c := 1 - t) (k := t) t2 t0 ul (fun N hN => (hz N hN).2)

end PriceCeiling

/- Extension: distance lower bound for every pair of distinct states of the finite family.
   No indexed prior theorem is used. -/
namespace PriceCeiling

/-- Any two distinct states of the family are at distance at least 1/2 - e. The partner
    pairs attain this value by family_tv_pair. States with different indices are
    separated by the private symbol of the first one. -/
theorem family_pair_lower {N : ℕ} {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1/2)
    {a b : Fin N × Bool} (hab : a ≠ b) :
    1/2 - e ≤ tv (famLaw N e a) (famLaw N e b) := by
  have hP : IsRule (famLaw N e) := fam_rule N e0 e1
  have mass : ∀ (i k : Fin N) (c : Bool),
      ∑ m, famLaw N e (k, c) m * obsTest i m = 1/2 * obsTest i (some (k, false)) := by
    intro i k c
    have z : obsTest i none = 0 := rfl
    have q : obsTest i (some (k, true)) = 0 := rfl
    cases c with
    | false =>
      have s := fam_ord N e k (obsTest i)
      rw [z] at s
      linarith
    | true =>
      have s := fam_par N e k (obsTest i)
      rw [z, q] at s
      linarith
  obtain ⟨i, c⟩ := a
  obtain ⟨k, d⟩ := b
  by_cases h : k = i
  · subst h
    cases c with
    | false =>
      cases d with
      | false => exact (hab rfl).elim
      | true => exact le_of_eq (family_tv_pair N e1 _).symm
    | true =>
      cases d with
      | false =>
        rw [tv_comm]
        exact le_of_eq (family_tv_pair N e1 _).symm
      | true => exact (hab rfl).elim
  · have s := tv_shift (famLaw N e (i, c)) (famLaw N e (k, d)) (obsTest i)
      (hP.2 (i, c)) (hP.2 (k, d)) (fun m => (obsTest_bounds i m).1)
      (fun m => (obsTest_bounds i m).2)
    have l := mass i i c
    have r := mass i k d
    have one : obsTest i (some (i, false)) = 1 := by
      change (if i = i then (1 : ℝ) else 0) = 1
      exact if_pos rfl
    have zero : obsTest i (some (k, false)) = 0 := by
      change (if k = i then (1 : ℝ) else 0) = 0
      exact if_neg h
    rw [one] at l
    rw [zero] at r
    linarith

/- ### Arbitrary observation spaces.
   The observation space M need not be finite. F is the class of bounded measurable
   functions of the observation and E h is the expectation in state h. Only the closure of
   F under constants, sums and products, and the linearity, monotonicity and normalization
   of E h are used. The integral of bounded measurable functions against any probability
   measure has these properties. Every tuple of optimal rules is recorded as one finite
   observation, which transfers the finite theorems. No indexed prior theorem is used. -/

variable {H M K A : Type}

/-- Closure properties of the bounded measurable functions on an observation space. -/
def IsObs (F : (M → ℝ) → Prop) : Prop :=
  (∀ c : ℝ, F (fun _ => c)) ∧
  (∀ f g : M → ℝ, F f → F g → F (fun m => f m + g m)) ∧
  ∀ f g : M → ℝ, F f → F g → F (fun m => f m * g m)

/-- A normalized, linear and monotone expectation on the class F. -/
def IsExp (F : (M → ℝ) → Prop) (E : (M → ℝ) → ℝ) : Prop :=
  E (fun _ => 1) = 1 ∧
  (∀ f g : M → ℝ, F f → F g → E (fun m => f m + g m) = E f + E g) ∧
  (∀ (c : ℝ) (f : M → ℝ), F f → E (fun m => c * f m) = c * E f) ∧
  ∀ f g : M → ℝ, F f → F g → (∀ m, f m ≤ g m) → E f ≤ E g

/-- A stochastic kernel whose coordinates lie in F. -/
def GRule [Fintype K] (F : (M → ℝ) → Prop) (R : M → K → ℝ) : Prop :=
  IsRule R ∧ ∀ k, F (fun m => R m k)

/-- Success probability in state h under the expectation E h. -/
noncomputable def gwin [Fintype K] (E : H → (M → ℝ) → ℝ) (hit : K → H → ℝ)
    (R : M → K → ℝ) (h : H) : ℝ :=
  E h (fun m => inc hit R m h)

/-- v is the attained standalone minimax value over rules in F. -/
def GValue [Fintype K] (F : (M → ℝ) → Prop) (E : H → (M → ℝ) → ℝ) (hit : K → H → ℝ)
    (v : ℝ) : Prop :=
  (∃ R : M → K → ℝ, GRule F R ∧ ∀ h, v ≤ gwin E hit R h) ∧
  ∀ (R : M → K → ℝ) (u : ℝ), GRule F R → (∀ h, u ≤ gwin E hit R h) → u ≤ v

def GFeasible [Fintype H] [DecidableEq H] (E : H → (M → ℝ) → ℝ) (t q : ℝ)
    (U : M → H → ℝ) (V : M → Bit H → ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ ∀ h, t ≤ (1 - q) * gwin E freeHit U h + q * gwin E bitHit V h

/-- The least joint purchase probability over rules in F. -/
def GJoint [Fintype H] [DecidableEq H] (F : (M → ℝ) → Prop) (E : H → (M → ℝ) → ℝ)
    (t j : ℝ) : Prop :=
  (∃ (U : M → H → ℝ) (V : M → Bit H → ℝ), GRule F U ∧ GRule F V ∧ GFeasible E t j U V) ∧
  ∀ (U : M → H → ℝ) (V : M → Bit H → ℝ) (q : ℝ),
    GRule F U → GRule F V → GFeasible E t q U V → j ≤ q

/-- The least separate purchase probability over rules in F, with favorable ties. -/
def GSeparate [Fintype H] [DecidableEq H] (F : (M → ℝ) → Prop) (E : H → (M → ℝ) → ℝ)
    (x y t s : ℝ) : Prop :=
  (∃ (U : M → H → ℝ) (V : M → Bit H → ℝ), GRule F U ∧ GRule F V ∧
    (∀ h, x ≤ gwin E freeHit U h) ∧ (∀ h, y ≤ gwin E bitHit V h) ∧ GFeasible E t s U V) ∧
  ∀ (U : M → H → ℝ) (V : M → Bit H → ℝ) (q : ℝ), GRule F U → GRule F V →
    (∀ h, x ≤ gwin E freeHit U h) → (∀ h, y ≤ gwin E bitHit V h) →
    GFeasible E t q U V → s ≤ q

/-- Total variation distance at most d, tested on all [0,1]-valued functions in F. -/
def Near (F : (M → ℝ) → Prop) (p q : (M → ℝ) → ℝ) (d : ℝ) : Prop :=
  ∀ f : M → ℝ, F f → (∀ m, 0 ≤ f m ∧ f m ≤ 1) → p f - q f ≤ d

/- Expectations of constants and finite sums. -/

theorem exp_const {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F) (hE : IsExp F E)
    (c : ℝ) : E (fun _ => c) = c := by
  have e : E (fun _ : M => c) = E (fun _ : M => c * 1) :=
    congrArg E (funext (fun _ => (mul_one c).symm))
  have k : E (fun _ : M => c * 1) = c * E (fun _ : M => 1) :=
    hE.2.2.1 c (fun _ => 1) (hF.1 1)
  rw [e, k, hE.1, mul_one]

theorem obs_sum {I : Type} {F : (M → ℝ) → Prop} (hF : IsObs F) (r : Finset I)
    (f : I → M → ℝ) (hf : ∀ i, F (f i)) : F (fun m => Finset.sum r (fun i => f i m)) := by
  have dec : DecidableEq I := fun x y => Classical.propDecidable (x = y)
  refine Finset.induction_on r ?_ ?_
  · simp only [Finset.sum_empty]
    exact hF.1 0
  · intro a q ha ih
    change F (fun m : M => Finset.sum (insert a q) (fun i => f i m))
    have e : (fun m : M => Finset.sum (insert a q) (fun i => f i m)) =
        (fun m : M => f a m + Finset.sum q (fun i => f i m)) :=
      funext (fun m => Finset.sum_insert ha)
    rw [e]
    exact hF.2.1 (f a) (fun m => Finset.sum q (fun i => f i m)) (hf a) ih

theorem exp_sum {I : Type} {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F)
    (hE : IsExp F E) (r : Finset I) (f : I → M → ℝ) (hf : ∀ i, F (f i)) :
    E (fun m => Finset.sum r (fun i => f i m)) = Finset.sum r (fun i => E (f i)) := by
  have dec : DecidableEq I := fun x y => Classical.propDecidable (x = y)
  refine Finset.induction_on r ?_ ?_
  · simp only [Finset.sum_empty]
    exact exp_const hF hE 0
  · intro a q ha ih
    change E (fun m : M => Finset.sum (insert a q) (fun i => f i m)) =
      Finset.sum (insert a q) (fun i => E (f i))
    have e : (fun m : M => Finset.sum (insert a q) (fun i => f i m)) =
        (fun m : M => f a m + Finset.sum q (fun i => f i m)) :=
      funext (fun m => Finset.sum_insert ha)
    have k : E (fun m : M => f a m + Finset.sum q (fun i => f i m)) =
        E (f a) + E (fun m : M => Finset.sum q (fun i => f i m)) :=
      hE.2.1 (f a) (fun m => Finset.sum q (fun i => f i m)) (hf a) (obs_sum hF q f hf)
    have g : E (fun m : M => Finset.sum q (fun i => f i m)) =
        Finset.sum q (fun i => E (f i)) := ih
    rw [e, k, g, Finset.sum_insert ha]

/- Composition of kernels and the finite experiment recorded by a rule. -/

/-- Draw a from R at the observation, then k from S at a. -/
noncomputable def chain [Fintype A] (R : M → A → ℝ) (S : A → K → ℝ) (m : M) (k : K) : ℝ :=
  ∑ a, R m a * S a k

/-- The free law of the finite observation a drawn from R. -/
def garble (E : H → (M → ℝ) → ℝ) (R : M → A → ℝ) (h : H) (a : A) : ℝ :=
  E h (fun m => R m a)

theorem inc_chain [Fintype A] [Fintype K] (hit : K → H → ℝ) (R : M → A → ℝ)
    (S : A → K → ℝ) (m : M) (h : H) :
    inc hit (chain R S) m h = ∑ a : A, inc hit S a h * R m a := by
  change ∑ k : K, (∑ a : A, R m a * S a k) * hit k h =
    ∑ a : A, (∑ k : K, S a k * hit k h) * R m a
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  linarith

theorem chain_assoc {B : Type} [Fintype A] [Fintype B] (R : M → A → ℝ) (S : A → B → ℝ)
    (T : B → K → ℝ) : chain (chain R S) T = chain R (chain S T) := by
  refine funext (fun m => funext (fun k => ?_))
  change ∑ b : B, (∑ a : A, R m a * S a b) * T b k =
    ∑ a : A, R m a * (∑ b : B, S a b * T b k)
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  linarith

theorem chain_is_rule [Fintype A] [Fintype K] {R : M → A → ℝ} {S : A → K → ℝ}
    (hR : IsRule R) (hS : IsRule S) : IsRule (chain R S) := by
  refine ⟨fun m k => ?_, fun m => ?_⟩
  · change 0 ≤ ∑ a : A, R m a * S a k
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hR.1 m a) (hS.1 a k))
  · change ∑ k : K, (∑ a : A, R m a * S a k) = 1
    rw [Finset.sum_comm]
    have s : ∑ a : A, (∑ k : K, R m a * S a k) = ∑ a : A, R m a :=
      Finset.sum_congr rfl (fun a _ => by rw [← Finset.mul_sum, hS.2 a, mul_one])
    exact s.trans (hR.2 m)

theorem chain_grule [Fintype A] [Fintype K] {F : (M → ℝ) → Prop} (hF : IsObs F)
    {R : M → A → ℝ} (hR : GRule F R) {S : A → K → ℝ} (hS : IsRule S) :
    GRule F (chain R S) :=
  ⟨chain_is_rule hR.1 hS, fun k => obs_sum hF Finset.univ (fun a m => R m a * S a k)
    (fun a => hF.2.2 (fun m => R m a) (fun _ => S a k) (hR.2 a) (hF.1 (S a k)))⟩

theorem garble_rule [Fintype A] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ} (hF : IsObs F)
    (hE : ∀ h, IsExp F (E h)) {R : M → A → ℝ} (hR : GRule F R) : IsRule (garble E R) := by
  refine ⟨fun h a => ?_, fun h => ?_⟩
  · have z := (hE h).2.2.2 (fun _ => 0) (fun m => R m a) (hF.1 0) (hR.2 a)
      (fun m => hR.1.1 m a)
    have c : E h (fun _ : M => 0) = 0 := exp_const hF (hE h) 0
    have g : 0 ≤ E h (fun m : M => R m a) := (le_of_eq c.symm).trans z
    exact g
  · have s : E h (fun m : M => ∑ a : A, R m a) = ∑ a : A, garble E R h a :=
      exp_sum hF (hE h) Finset.univ (fun a m => R m a) hR.2
    have o : E h (fun m : M => ∑ a : A, R m a) = E h (fun _ : M => 1) :=
      congrArg (E h) (funext (fun m => hR.1.2 m))
    exact s.symm.trans (o.trans (hE h).1)

/-- A rule applied to the recorded observation has the same success as its composition with
    the recording kernel. -/
theorem chain_win [Fintype A] [Fintype K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ}
    (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) (hit : K → H → ℝ) {R : M → A → ℝ}
    (hR : ∀ a, F (fun m => R m a)) (S : A → K → ℝ) (h : H) :
    gwin E hit (chain R S) h = win (garble E R) hit S h := by
  have e : (fun m : M => inc hit (chain R S) m h) =
      (fun m : M => ∑ a : A, inc hit S a h * R m a) :=
    funext (fun m => inc_chain hit R S m h)
  have c : ∀ a : A, F (fun m => inc hit S a h * R m a) := fun a =>
    hF.2.2 (fun _ => inc hit S a h) (fun m => R m a) (hF.1 (inc hit S a h)) (hR a)
  have s1 : gwin E hit (chain R S) h = E h (fun m : M => ∑ a : A, inc hit S a h * R m a) :=
    congrArg (E h) e
  have s2 : E h (fun m : M => ∑ a : A, inc hit S a h * R m a) =
      ∑ a : A, E h (fun m : M => inc hit S a h * R m a) :=
    exp_sum hF (hE h) Finset.univ (fun a m => inc hit S a h * R m a) c
  have s3 : ∑ a : A, E h (fun m : M => inc hit S a h * R m a) =
      ∑ a : A, garble E R h a * inc hit S a h :=
    Finset.sum_congr rfl (fun a _ =>
      ((hE h).2.2.1 (inc hit S a h) (fun m => R m a) (hR a)).trans (mul_comm _ _))
  have s4 : ∑ a : A, garble E R h a * inc hit S a h = win (garble E R) hit S h := rfl
  exact s1.trans (s2.trans (s3.trans s4))

/-- The indicator that the first mass is at least the second. -/
noncomputable def signWeight (p q : ℝ) : ℝ := if q ≤ p then 1 else 0

theorem signWeight_spec (p q : ℝ) : 0 ≤ signWeight p q ∧ signWeight p q ≤ 1 ∧
    abs (p - q) = 2 * (signWeight p q * p - signWeight p q * q) - (p - q) := by
  by_cases k : q ≤ p
  · have g : signWeight p q = 1 := by
      change (if q ≤ p then (1 : ℝ) else 0) = 1
      exact if_pos k
    rw [g, abs_of_nonneg (sub_nonneg.mpr k)]
    refine ⟨zero_le_one, le_rfl, ?_⟩
    linarith
  · have g : signWeight p q = 0 := by
      change (if q ≤ p then (1 : ℝ) else 0) = 0
      exact if_neg k
    rw [g, abs_of_nonpos (sub_nonpos.mpr (le_of_lt (not_le.mp k)))]
    refine ⟨le_rfl, zero_le_one, ?_⟩
    linarith

/-- Recording a finite observation cannot increase total variation distance. -/
theorem garble_tv [Fintype A] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ} (hF : IsObs F)
    (hE : ∀ h, IsExp F (E h)) {R : M → A → ℝ} (hR : GRule F R) {a b : H} {d : ℝ}
    (hd : Near F (E a) (E b) d) : tv (garble E R a) (garble E R b) ≤ d := by
  have hG : IsRule (garble E R) := garble_rule hF hE hR
  have pick : ∃ c : A → ℝ, ∀ i : A, 0 ≤ c i ∧ c i ≤ 1 ∧
      abs (garble E R a i - garble E R b i) =
        2 * (c i * garble E R a i - c i * garble E R b i) -
          (garble E R a i - garble E R b i) :=
    ⟨fun i => signWeight (garble E R a i) (garble E R b i),
      fun i => signWeight_spec (garble E R a i) (garble E R b i)⟩
  obtain ⟨c, p⟩ := pick
  have c0 : ∀ i : A, 0 ≤ c i := fun i => (p i).1
  have c1 : ∀ i : A, c i ≤ 1 := fun i => (p i).2.1
  have hc : ∀ i : A, abs (garble E R a i - garble E R b i) =
      2 * (c i * garble E R a i - c i * garble E R b i) -
        (garble E R a i - garble E R b i) := fun i => (p i).2.2
  have cm : ∀ i : A, F (fun m => c i * R m i) := fun i =>
    hF.2.2 (fun _ => c i) (fun m => R m i) (hF.1 (c i)) (hR.2 i)
  have val : ∀ h : H, E h (fun m => ∑ i : A, c i * R m i) =
      ∑ i : A, c i * garble E R h i := by
    intro h
    have s1 : E h (fun m : M => ∑ i : A, c i * R m i) =
        ∑ i : A, E h (fun m : M => c i * R m i) :=
      exp_sum hF (hE h) Finset.univ (fun i m => c i * R m i) cm
    have s2 : ∑ i : A, E h (fun m : M => c i * R m i) = ∑ i : A, c i * garble E R h i :=
      Finset.sum_congr rfl (fun i _ => (hE h).2.2.1 (c i) (fun m => R m i) (hR.2 i))
    exact s1.trans s2
  have low : ∀ m : M, 0 ≤ ∑ i : A, c i * R m i := fun m =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (c0 i) (hR.1.1 m i))
  have high : ∀ m : M, ∑ i : A, c i * R m i ≤ 1 := by
    intro m
    have s : ∑ i : A, c i * R m i ≤ ∑ i : A, R m i := Finset.sum_le_sum (fun i _ => by
      have k := scale_le (c1 i) (hR.1.1 m i)
      linarith)
    exact s.trans (le_of_eq (hR.1.2 m))
  have s : E a (fun m => ∑ i : A, c i * R m i) - E b (fun m => ∑ i : A, c i * R m i) ≤ d :=
    hd (fun m => ∑ i : A, c i * R m i)
      (obs_sum hF Finset.univ (fun i m => c i * R m i) cm) (fun m => ⟨low m, high m⟩)
  rw [val a, val b] at s
  have total : ∑ i : A, abs (garble E R a i - garble E R b i) =
      2 * (∑ i : A, c i * garble E R a i - ∑ i : A, c i * garble E R b i) -
        (∑ i : A, garble E R a i - ∑ i : A, garble E R b i) := by
    have t1 : ∑ i : A, abs (garble E R a i - garble E R b i) =
        ∑ i : A, (2 * (c i * garble E R a i - c i * garble E R b i) -
          (garble E R a i - garble E R b i)) := Finset.sum_congr rfl (fun i _ => hc i)
    rw [t1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
  change (∑ i : A, abs (garble E R a i - garble E R b i)) / 2 ≤ d
  rw [total, hG.2 a, hG.2 b]
  linarith

/- Recording two rules at once and reading either one back. -/

theorem point_sum [Fintype K] [DecidableEq K] (f : K → ℝ) (k : K) :
    ∑ v : K, f v * (if k = v then (1 : ℝ) else 0) = f k := by
  rw [Finset.sum_eq_single k]
  · have o : (if k = k then (1 : ℝ) else 0) = 1 := if_pos rfl
    rw [o, mul_one]
  · intro v _ hv
    have n : ¬ (k = v) := fun q => hv q.symm
    have z : (if k = v then (1 : ℝ) else 0) = 0 := if_neg n
    rw [z, mul_zero]
  · intro q
    exact (q (Finset.mem_univ k)).elim

theorem sum_both [Fintype A] [Fintype K] (f : A × K → ℝ) :
    ∑ p : A × K, f p = ∑ u : A, ∑ v : K, f (u, v) := by
  rw [Fintype.sum_prod_type]

/-- Independent draws from two rules at the same observation. -/
noncomputable def both (U : M → A → ℝ) (V : M → K → ℝ) (m : M) (p : A × K) : ℝ :=
  U m p.1 * V m p.2

theorem both_left [Fintype A] [DecidableEq A] [Fintype K] (U : M → A → ℝ) {V : M → K → ℝ}
    (hV : IsRule V) : chain (both U V) (pointRule (fun p : A × K => p.1)) = U := by
  refine funext (fun m => funext (fun k => ?_))
  have s0 : chain (both U V) (pointRule (fun p : A × K => p.1)) m k =
      ∑ p : A × K, U m p.1 * V m p.2 * (if k = p.1 then (1 : ℝ) else 0) := rfl
  have s1 : ∑ p : A × K, U m p.1 * V m p.2 * (if k = p.1 then (1 : ℝ) else 0) =
      ∑ u : A, ∑ v : K, U m u * V m v * (if k = u then (1 : ℝ) else 0) :=
    sum_both (fun p : A × K => U m p.1 * V m p.2 * (if k = p.1 then (1 : ℝ) else 0))
  have s2 : ∑ u : A, ∑ v : K, U m u * V m v * (if k = u then (1 : ℝ) else 0) =
      ∑ u : A, U m u * (if k = u then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl (fun u _ => by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hV.2 m, mul_one])
  have s3 : ∑ u : A, U m u * (if k = u then (1 : ℝ) else 0) = U m k := point_sum (U m) k
  exact s0.trans (s1.trans (s2.trans s3))

theorem both_right [Fintype A] [Fintype K] [DecidableEq K] {U : M → A → ℝ} (V : M → K → ℝ)
    (hU : IsRule U) : chain (both U V) (pointRule (fun p : A × K => p.2)) = V := by
  refine funext (fun m => funext (fun k => ?_))
  have s0 : chain (both U V) (pointRule (fun p : A × K => p.2)) m k =
      ∑ p : A × K, U m p.1 * V m p.2 * (if k = p.2 then (1 : ℝ) else 0) := rfl
  have s1 : ∑ p : A × K, U m p.1 * V m p.2 * (if k = p.2 then (1 : ℝ) else 0) =
      ∑ u : A, ∑ v : K, U m u * V m v * (if k = v then (1 : ℝ) else 0) :=
    sum_both (fun p : A × K => U m p.1 * V m p.2 * (if k = p.2 then (1 : ℝ) else 0))
  have s2 : ∑ u : A, ∑ v : K, U m u * V m v * (if k = v then (1 : ℝ) else 0) =
      ∑ u : A, U m u * V m k :=
    Finset.sum_congr rfl (fun u _ => point_sum (fun v => U m u * V m v) k)
  have s3 : ∑ u : A, U m u * V m k = V m k := by
    rw [← Finset.sum_mul, hU.2 m, one_mul]
  exact s0.trans (s1.trans (s2.trans s3))

theorem both_grule [Fintype A] [Fintype K] {F : (M → ℝ) → Prop} (hF : IsObs F)
    {U : M → A → ℝ} {V : M → K → ℝ} (hU : GRule F U) (hV : GRule F V) :
    GRule F (both U V) := by
  refine ⟨⟨fun m p => ?_, fun m => ?_⟩, fun p => ?_⟩
  · change 0 ≤ U m p.1 * V m p.2
    exact mul_nonneg (hU.1.1 m p.1) (hV.1.1 m p.2)
  · have s1 : ∑ p : A × K, both U V m p = ∑ u : A, ∑ v : K, U m u * V m v :=
      sum_both (fun p : A × K => U m p.1 * V m p.2)
    have s2 : ∑ u : A, ∑ v : K, U m u * V m v = ∑ u : A, U m u :=
      Finset.sum_congr rfl (fun u _ => by
        rw [← Finset.mul_sum, hV.1.2 m, mul_one])
    exact s1.trans (s2.trans (hU.1.2 m))
  · exact hF.2.2 (fun m => U m p.1) (fun m => V m p.2) (hU.2 p.1) (hV.2 p.2)

/-- The rule U can be recovered from the observation recorded by R. -/
def Reads [Fintype A] [Fintype K] (R : M → A → ℝ) (U : M → K → ℝ) : Prop :=
  ∃ S : A → K → ℝ, IsRule S ∧ chain R S = U

theorem reads_left [Fintype A] [DecidableEq A] [Fintype K] (U : M → A → ℝ) {V : M → K → ℝ}
    (hV : IsRule V) : Reads (both U V) U :=
  ⟨pointRule (fun p : A × K => p.1), pointRule_rule _, both_left U hV⟩

theorem reads_right [Fintype A] [Fintype K] [DecidableEq K] {U : M → A → ℝ}
    (V : M → K → ℝ) (hU : IsRule U) : Reads (both U V) V :=
  ⟨pointRule (fun p : A × K => p.2), pointRule_rule _, both_right V hU⟩

theorem reads_trans {B : Type} [Fintype A] [Fintype B] [Fintype K] {R : M → A → ℝ}
    {W : M → B → ℝ} {U : M → K → ℝ} (h1 : Reads R W) (h2 : Reads W U) : Reads R U := by
  obtain ⟨S, hS, eS⟩ := h1
  obtain ⟨T, hT, eT⟩ := h2
  refine ⟨chain S T, chain_is_rule hS hT, ?_⟩
  rw [← chain_assoc, eS, eT]

theorem reads_win [Fintype A] [Fintype K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ}
    (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {R : M → A → ℝ}
    (hR : ∀ a, F (fun m => R m a)) {U : M → K → ℝ} (r : Reads R U) (hit : K → H → ℝ) :
    ∃ S : A → K → ℝ, IsRule S ∧ ∀ h, win (garble E R) hit S h = gwin E hit U h := by
  obtain ⟨S, hS, e⟩ := r
  refine ⟨S, hS, fun h => ?_⟩
  rw [← e]
  exact (chain_win hF hE hit hR S h).symm

/- Exact transfer of values and purchase rates to the recorded experiment. -/

theorem garble_value [Fintype A] [Fintype K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ}
    (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {R : M → A → ℝ} (hR : GRule F R)
    {hit : K → H → ℝ} {v : ℝ} (hv : GValue F E hit v) {U : M → K → ℝ} (r : Reads R U)
    (hU : ∀ h, v ≤ gwin E hit U h) : IsValue (garble E R) hit v := by
  obtain ⟨S, hS, e⟩ := reads_win hF hE hR.2 r hit
  refine ⟨⟨S, hS, fun h => (hU h).trans (le_of_eq (e h).symm)⟩, ?_⟩
  intro T u hT low
  exact hv.2 (chain R T) u (chain_grule hF hR hT)
    (fun h => (low h).trans (le_of_eq (chain_win hF hE hit hR.2 T h).symm))

theorem garble_joint [Fintype H] [DecidableEq H] [Fintype A] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {R : M → A → ℝ}
    (hR : GRule F R) {t j : ℝ} (hj : GJoint F E t j) {U : M → H → ℝ} {V : M → Bit H → ℝ}
    (rU : Reads R U) (rV : Reads R V) (hf : GFeasible E t j U V) :
    IsJoint (garble E R) t j := by
  obtain ⟨S, hS, eS⟩ := reads_win hF hE hR.2 rU freeHit
  obtain ⟨T, hT, eT⟩ := reads_win hF hE hR.2 rV bitHit
  refine ⟨⟨S, T, hS, hT, hf.1, hf.2.1, fun h => ?_⟩, ?_⟩
  · rw [eS h, eT h]
    exact hf.2.2 h
  · intro S' T' q hS' hT' f
    refine hj.2 (chain R S') (chain R T') q (chain_grule hF hR hS') (chain_grule hF hR hT')
      ⟨f.1, f.2.1, fun h => ?_⟩
    rw [chain_win hF hE freeHit hR.2 S' h, chain_win hF hE bitHit hR.2 T' h]
    exact f.2.2 h

theorem garble_separate [Fintype H] [DecidableEq H] [Fintype A] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {R : M → A → ℝ}
    (hR : GRule F R) {x y t s : ℝ} (hs : GSeparate F E x y t s) {U : M → H → ℝ}
    {V : M → Bit H → ℝ} (rU : Reads R U) (rV : Reads R V)
    (hU : ∀ h, x ≤ gwin E freeHit U h) (hV : ∀ h, y ≤ gwin E bitHit V h)
    (hf : GFeasible E t s U V) : IsSeparate (garble E R) x y t s := by
  obtain ⟨S, hS, eS⟩ := reads_win hF hE hR.2 rU freeHit
  obtain ⟨T, hT, eT⟩ := reads_win hF hE hR.2 rV bitHit
  refine ⟨⟨S, T, hS, hT, fun h => ?_, fun h => ?_, hf.1, hf.2.1, fun h => ?_⟩, ?_⟩
  · rw [eS h]
    exact hU h
  · rw [eT h]
    exact hV h
  · rw [eS h, eT h]
    exact hf.2.2 h
  · intro S' T' q hS' hT' a b f
    refine hs.2 (chain R S') (chain R T') q (chain_grule hF hR hS') (chain_grule hF hR hT')
      (fun h => ?_) (fun h => ?_) ⟨f.1, f.2.1, fun h => ?_⟩
    · rw [chain_win hF hE freeHit hR.2 S' h]
      exact a h
    · rw [chain_win hF hE bitHit hR.2 T' h]
      exact b h
    · rw [chain_win hF hE freeHit hR.2 S' h, chain_win hF hE bitHit hR.2 T' h]
      exact f.2.2 h

/-- Reduction to a finite experiment. Whenever the four optima are attained on an arbitrary
    observation space, recording one draw from each optimal rule gives a finite observation
    with the same standalone values and the same purchase probabilities. No distance
    between free laws increases. -/
theorem finite_model [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {x y t j s : ℝ}
    (hx : GValue F E freeHit x) (hy : GValue F E bitHit y) (hj : GJoint F E t j)
    (hs : GSeparate F E x y t s) :
    ∃ R : M → (H × Bit H) × (H × Bit H) → ℝ, GRule F R ∧ IsRule (garble E R) ∧
      IsValue (garble E R) freeHit x ∧ IsValue (garble E R) bitHit y ∧
      IsJoint (garble E R) t j ∧ IsSeparate (garble E R) x y t s ∧
      ∀ (a b : H) (d : ℝ), Near F (E a) (E b) d →
        tv (garble E R a) (garble E R b) ≤ d := by
  have hj' := hj
  have hs' := hs
  obtain ⟨⟨U2, V2, hU2, hV2, f2⟩, up2⟩ := hj'
  obtain ⟨⟨U3, V3, hU3, hV3, u3, v3, f3⟩, up3⟩ := hs'
  have h2 : GRule F (both U2 V2) := both_grule hF hU2 hV2
  have h3 : GRule F (both U3 V3) := both_grule hF hU3 hV3
  have hR : GRule F (both (both U2 V2) (both U3 V3)) := both_grule hF h2 h3
  have l : Reads (both (both U2 V2) (both U3 V3)) (both U2 V2) :=
    reads_left (both U2 V2) h3.1
  have r : Reads (both (both U2 V2) (both U3 V3)) (both U3 V3) :=
    reads_right (both U3 V3) h2.1
  have a2 : Reads (both (both U2 V2) (both U3 V3)) U2 :=
    reads_trans l (reads_left U2 hV2.1)
  have b2 : Reads (both (both U2 V2) (both U3 V3)) V2 :=
    reads_trans l (reads_right V2 hU2.1)
  have a3 : Reads (both (both U2 V2) (both U3 V3)) U3 :=
    reads_trans r (reads_left U3 hV3.1)
  have b3 : Reads (both (both U2 V2) (both U3 V3)) V3 :=
    reads_trans r (reads_right V3 hU3.1)
  exact ⟨both (both U2 V2) (both U3 V3), hR, garble_rule hF hE hR,
    garble_value hF hE hR hx a3 u3, garble_value hF hE hR hy b3 v3,
    garble_joint hF hE hR hj a2 b2 f2, garble_separate hF hE hR hs a3 b3 u3 v3 f3,
    fun a b d hd => garble_tv hF hE hR hd⟩

/- ### Consequences on arbitrary observation spaces -/

/-- The variation bound for attained optima on an arbitrary observation space, for every
    fixed-point-free relabelling whose paired free laws are within d. -/
theorem general_bound [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {x y t j s d : ℝ}
    (hx : GValue F E freeHit x) (hy : GValue F E bitHit y) (xt : x < t) (ty : t ≤ y)
    (hj : GJoint F E t j) (hs : GSeparate F E x y t s) (π : Equiv.Perm H)
    (hπ : ∀ h, π h ≠ h) (hd : ∀ h, Near F (E h) (E (π h)) d) (dt : d < t) :
    0 < j ∧ s / j ≤ t / (t - d) ∧ s - j ≤ d / t := by
  obtain ⟨R, hR, hP, vx, vy, jj, ss, near⟩ := finite_model hF hE hx hy hj hs
  exact tv_bound hP vx vy xt ty jj ss π hπ (fun h => near h (π h) d (hd h)) dt

/-- The diameter form of the bound on an arbitrary observation space. -/
theorem general_diameter [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {x y t j s D : ℝ}
    (hx : GValue F E freeHit x) (hy : GValue F E bitHit y) (xt : x < t) (ty : t ≤ y)
    (hj : GJoint F E t j) (hs : GSeparate F E x y t s)
    (hD : ∀ a b, Near F (E a) (E b) D) (Dt : D < t) :
    0 < j ∧ s / j ≤ t / (t - D) ∧ s - j ≤ D / t := by
  obtain ⟨R, hR, hP, vx, vy, jj, ss, near⟩ := finite_model hF hE hx hy hj hs
  exact diameter_bound_gap hP vx vy xt ty jj ss (fun a b => near a b D (hD a b)) Dt

/-- Joint purchasing is positive, never exceeds separate purchasing, and the saving stays
    strictly below one on every observation space. -/
theorem general_order [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {x y t j s : ℝ}
    (hx : GValue F E freeHit x) (hy : GValue F E bitHit y) (xt : x < t)
    (hj : GJoint F E t j) (hs : GSeparate F E x y t s) :
    0 < j ∧ j ≤ s ∧ s - j < 1 := by
  obtain ⟨R, hR, hP, vx, vy, jj, ss, near⟩ := finite_model hF hE hx hy hj hs
  exact ⟨joint_pos hP vx xt jj, joint_le_separate jj ss, saving_lt_one hP vx xt jj ss⟩

/- ### The finite definitions are the case of all functions and finite sums -/

/-- Every real function of the observation. -/
def AllObs (_ : M → ℝ) : Prop := True

/-- Expectation under a finite free law. -/
noncomputable def finExp [Fintype M] (P : H → M → ℝ) (h : H) (f : M → ℝ) : ℝ :=
  ∑ m, P h m * f m

theorem all_obs : IsObs (AllObs (M := M)) :=
  ⟨fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

theorem fin_exp [Fintype M] {P : H → M → ℝ} (hP : IsRule P) (h : H) :
    IsExp (AllObs (M := M)) (finExp P h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∑ m : M, P h m * 1 = 1
    simp only [mul_one]
    exact hP.2 h
  · intro f g _ _
    change ∑ m : M, P h m * (f m + g m) = ∑ m : M, P h m * f m + ∑ m : M, P h m * g m
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => mul_add _ _ _)
  · intro c f _
    change ∑ m : M, P h m * (c * f m) = c * ∑ m : M, P h m * f m
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by linarith)
  · intro f g _ _ k
    change ∑ m : M, P h m * f m ≤ ∑ m : M, P h m * g m
    exact Finset.sum_le_sum (fun m _ => scale_le (k m) (hP.1 h m))

theorem fin_win [Fintype M] [Fintype K] (P : H → M → ℝ) (hit : K → H → ℝ)
    (R : M → K → ℝ) (h : H) : gwin (finExp P) hit R h = win P hit R h := rfl

theorem fin_value [Fintype M] [Fintype K] {P : H → M → ℝ} {hit : K → H → ℝ} {v : ℝ} :
    GValue (AllObs (M := M)) (finExp P) hit v ↔ IsValue P hit v := by
  refine ⟨?_, ?_⟩
  · intro hv
    obtain ⟨⟨R, hR, low⟩, up⟩ := hv
    exact ⟨⟨R, hR.1, low⟩, fun T u hT k => up T u ⟨hT, fun _ => trivial⟩ k⟩
  · intro hv
    obtain ⟨⟨R, hR, low⟩, up⟩ := hv
    exact ⟨⟨R, ⟨hR, fun _ => trivial⟩, low⟩, fun T u hT k => up T u hT.1 k⟩

theorem fin_joint [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ} {t j : ℝ} :
    GJoint (AllObs (M := M)) (finExp P) t j ↔ IsJoint P t j := by
  refine ⟨?_, ?_⟩
  · intro hj
    obtain ⟨⟨U, V, hU, hV, f⟩, up⟩ := hj
    exact ⟨⟨U, V, hU.1, hV.1, f⟩, fun U' V' q hU' hV' g =>
      up U' V' q ⟨hU', fun _ => trivial⟩ ⟨hV', fun _ => trivial⟩ g⟩
  · intro hj
    obtain ⟨⟨U, V, hU, hV, f⟩, up⟩ := hj
    exact ⟨⟨U, V, ⟨hU, fun _ => trivial⟩, ⟨hV, fun _ => trivial⟩, f⟩,
      fun U' V' q hU' hV' g => up U' V' q hU'.1 hV'.1 g⟩

theorem fin_separate [Fintype H] [DecidableEq H] [Fintype M] {P : H → M → ℝ}
    {x y t s : ℝ} :
    GSeparate (AllObs (M := M)) (finExp P) x y t s ↔ IsSeparate P x y t s := by
  refine ⟨?_, ?_⟩
  · intro hs
    obtain ⟨⟨U, V, hU, hV, u, v, f⟩, up⟩ := hs
    exact ⟨⟨U, V, hU.1, hV.1, u, v, f⟩, fun U' V' q hU' hV' u' v' g =>
      up U' V' q ⟨hU', fun _ => trivial⟩ ⟨hV', fun _ => trivial⟩ u' v' g⟩
  · intro hs
    obtain ⟨⟨U, V, hU, hV, u, v, f⟩, up⟩ := hs
    exact ⟨⟨U, V, ⟨hU, fun _ => trivial⟩, ⟨hV, fun _ => trivial⟩, u, v, f⟩,
      fun U' V' q hU' hV' u' v' g => up U' V' q hU'.1 hV'.1 u' v' g⟩

/-- On a finite observation space the tested distance is the usual total variation. -/
theorem fin_near [Fintype M] {P : H → M → ℝ} (hP : IsRule P) {a b : H} {d : ℝ} :
    Near (AllObs (M := M)) (finExp P a) (finExp P b) d ↔ tv (P a) (P b) ≤ d := by
  have dec : DecidableEq M := fun x y => Classical.propDecidable (x = y)
  refine ⟨?_, ?_⟩
  · intro k
    have hR : GRule (AllObs (M := M)) (pointRule (fun m : M => m)) :=
      ⟨pointRule_rule (fun m : M => m), fun _ => trivial⟩
    have e : garble (finExp P) (pointRule (fun m : M => m)) = P := by
      refine funext (fun h => funext (fun i => ?_))
      exact point_sum (P h) i
    have s := garble_tv all_obs (fin_exp hP) hR k
    rw [e] at s
    exact s
  · intro k f _ hf
    have s := tv_shift (P a) (P b) f (hP.2 a) (hP.2 b) (fun m => (hf m).1)
      (fun m => (hf m).2)
    change ∑ m : M, P a m * f m - ∑ m : M, P b m * f m ≤ d
    linarith

/-- At each target 0 < t < 1 the supremum of the saving over all instances with attained
    optima, on arbitrary observation spaces, is one. By general_order it is not attained. -/
theorem general_saving_sup {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    IsLUB (setOf (fun r : ℝ => ∃ (H M : Type) (_ : Fintype H) (_ : DecidableEq H)
      (F : (M → ℝ) → Prop) (E : H → (M → ℝ) → ℝ) (x y j s : ℝ), IsObs F ∧
      (∀ h, IsExp F (E h)) ∧ GValue F E freeHit x ∧ GValue F E bitHit y ∧ x < t ∧ t ≤ y ∧
      GJoint F E t j ∧ GSeparate F E x y t s ∧ r = s - j)) 1 := by
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨H, M, i1, i2, F, E, x, y, j, s, hF, hE, hx, hy, xt, ty, hj, hs, e⟩ := hr
    rw [e]
    exact le_of_lt (general_order hF hE hx hy xt hj hs).2.2
  · intro b hb
    refine (saving_sup t0 t1).2 ?_
    intro r hr
    obtain ⟨H, M, i1, i2, i3, P, x, y, j, s, hP, hx, hy, xt, ty, hj, hs, e⟩ := hr
    refine hb ?_
    exact ⟨H, M, i1, i2, AllObs, finExp P, x, y, j, s, all_obs, fin_exp hP,
      fin_value.mpr hx, fin_value.mpr hy, xt, ty, fin_joint.mpr hj, fin_separate.mpr hs, e⟩

/- ### Distinct pairs on arbitrary observation spaces -/

/-- Every randomized bit with coordinates in F is dominated, state by state and for every
    expectation on F, by a randomized list of two distinct labels with coordinates in F. -/
theorem general_pair_of_bit [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    (hF : IsObs F) (hc : 2 ≤ Fintype.card H) {V : M → Bit H → ℝ} (hV : GRule F V) :
    ∃ W : M → H × H → ℝ, GRule F W ∧
      (∀ (m : M) (p : H × H), p.1 = p.2 → W m p = 0) ∧
      ∀ E : H → (M → ℝ) → ℝ, (∀ h, IsExp F (E h)) →
        ∀ h : H, gwin E bitHit V h ≤ gwin E pairHit W h := by
  obtain ⟨π, hπ⟩ := exists_derangement hc
  have hS : IsRule (pointRule (pad π)) := pointRule_rule (pad π)
  have hW : GRule F (chain V (pointRule (pad π))) := chain_grule hF hV hS
  refine ⟨chain V (pointRule (pad π)), hW, fun m p hp => ?_, fun E hE h => ?_⟩
  · change ∑ b : Bit H, V m b * (if p = pad π b then (1 : ℝ) else 0) = 0
    refine Finset.sum_eq_zero (fun b _ => ?_)
    have n : ¬ (p = pad π b) := by
      intro q
      rw [q] at hp
      exact pad_ne hπ b hp
    have z : (if p = pad π b then (1 : ℝ) else 0) = 0 := if_neg n
    rw [z, mul_zero]
  · have fb : F (fun m => inc bitHit V m h) :=
      obs_sum hF Finset.univ (fun (b : Bit H) (m : M) => V m b * bitHit b h)
        (fun b => hF.2.2 (fun m => V m b) (fun _ => bitHit b h) (hV.2 b)
          (hF.1 (bitHit b h)))
    have fp : F (fun m => inc pairHit (chain V (pointRule (pad π))) m h) :=
      obs_sum hF Finset.univ
        (fun (p : H × H) (m : M) => chain V (pointRule (pad π)) m p * pairHit p h)
        (fun p => hF.2.2 (fun m => chain V (pointRule (pad π)) m p) (fun _ => pairHit p h)
          (hW.2 p) (hF.1 (pairHit p h)))
    have dom : ∀ m : M,
        inc bitHit V m h ≤ inc pairHit (chain V (pointRule (pad π))) m h := by
      intro m
      have e := inc_chain pairHit V (pointRule (pad π)) m h
      rw [e]
      change ∑ b : Bit H, V m b * bitHit b h ≤
        ∑ b : Bit H, inc pairHit (pointRule (pad π)) b h * V m b
      refine Finset.sum_le_sum (fun b _ => ?_)
      have t : V m b * bitHit b h ≤ V m b * pairHit (pad π b) h :=
        scale_le (pad_hit π b h) (hV.1.1 m b)
      have g : inc pairHit (pointRule (pad π)) b h = pairHit (pad π b) h :=
        inc_point pairHit (pad π) b h
      have k : inc pairHit (pointRule (pad π)) b h * V m b =
          V m b * pairHit (pad π b) h := by
        rw [g, mul_comm (pairHit (pad π b) h) (V m b)]
      exact t.trans (le_of_eq k.symm)
    exact (hE h).2.2.2 (fun m => inc bitHit V m h)
      (fun m => inc pairHit (chain V (pointRule (pad π))) m h) fb fp dom

/- ### Equivalence of bits and distinct pairs on arbitrary observation spaces.
   No indexed prior theorem is used. -/

/-- Every randomized pair with coordinates in F is realized by a randomized bit with
    coordinates in F and the same success in every state. -/
theorem general_bit_of_pair [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    (hF : IsObs F) {W : M → H × H → ℝ} (hW : GRule F W) :
    ∃ V : M → Bit H → ℝ, GRule F V ∧
      ∀ (E : H → (M → ℝ) → ℝ) (h : H), gwin E bitHit V h = gwin E pairHit W h := by
  have hS : IsRule (pointRule (fun r : H × H => pairBit r.1 r.2)) :=
    pointRule_rule (fun r : H × H => pairBit r.1 r.2)
  refine ⟨chain W (pointRule (fun r : H × H => pairBit r.1 r.2)),
    chain_grule hF hW hS, fun E h => ?_⟩
  have e : ∀ m : M,
      inc bitHit (chain W (pointRule (fun r : H × H => pairBit r.1 r.2))) m h =
        inc pairHit W m h := by
    intro m
    have c := inc_chain bitHit W (pointRule (fun r : H × H => pairBit r.1 r.2)) m h
    rw [c]
    change ∑ p : H × H,
        inc bitHit (pointRule (fun r : H × H => pairBit r.1 r.2)) p h * W m p =
      ∑ p : H × H, W m p * pairHit p h
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have g1 : inc bitHit (pointRule (fun r : H × H => pairBit r.1 r.2)) p h =
        bitHit (pairBit p.1 p.2) h :=
      inc_point bitHit (fun r : H × H => pairBit r.1 r.2) p h
    have g2 : bitHit (pairBit p.1 p.2) h = pairHit p h := pairBit_hit p.1 p.2 h
    have g : inc bitHit (pointRule (fun r : H × H => pairBit r.1 r.2)) p h * W m p =
        W m p * pairHit p h := by
      rw [g1, g2, mul_comm (pairHit p h) (W m p)]
    exact g
  have k : (fun m : M =>
      inc bitHit (chain W (pointRule (fun r : H × H => pairBit r.1 r.2))) m h) =
      (fun m : M => inc pairHit W m h) := funext e
  exact congrArg (E h) k

/-- A randomized list of two distinct labels with coordinates in F. -/
def GPairRule [Fintype H] (F : (M → ℝ) → Prop) (W : M → H × H → ℝ) : Prop :=
  GRule F W ∧ ∀ (m : M) (p : H × H), p.1 = p.2 → W m p = 0

/-- y is the attained assisted value over randomized distinct pairs in F. -/
def GPairValue [Fintype H] [DecidableEq H] (F : (M → ℝ) → Prop)
    (E : H → (M → ℝ) → ℝ) (y : ℝ) : Prop :=
  (∃ W : M → H × H → ℝ, GPairRule F W ∧ ∀ h, y ≤ gwin E pairHit W h) ∧
  ∀ (W : M → H × H → ℝ) (u : ℝ), GPairRule F W → (∀ h, u ≤ gwin E pairHit W h) → u ≤ y

def GPairFeasible [Fintype H] [DecidableEq H] (E : H → (M → ℝ) → ℝ) (t q : ℝ)
    (U : M → H → ℝ) (W : M → H × H → ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ ∀ h, t ≤ (1 - q) * gwin E freeHit U h + q * gwin E pairHit W h

/-- The least joint purchase probability when the assisted rule lists a distinct pair. -/
def GPairJoint [Fintype H] [DecidableEq H] (F : (M → ℝ) → Prop)
    (E : H → (M → ℝ) → ℝ) (t j : ℝ) : Prop :=
  (∃ (U : M → H → ℝ) (W : M → H × H → ℝ), GRule F U ∧ GPairRule F W ∧
    GPairFeasible E t j U W) ∧
  ∀ (U : M → H → ℝ) (W : M → H × H → ℝ) (q : ℝ),
    GRule F U → GPairRule F W → GPairFeasible E t q U W → j ≤ q

/-- The least separate purchase probability over distinct pairs, with favorable ties. -/
def GPairSeparate [Fintype H] [DecidableEq H] (F : (M → ℝ) → Prop)
    (E : H → (M → ℝ) → ℝ) (x y t s : ℝ) : Prop :=
  (∃ (U : M → H → ℝ) (W : M → H × H → ℝ), GRule F U ∧ GPairRule F W ∧
    (∀ h, x ≤ gwin E freeHit U h) ∧ (∀ h, y ≤ gwin E pairHit W h) ∧
    GPairFeasible E t s U W) ∧
  ∀ (U : M → H → ℝ) (W : M → H × H → ℝ) (q : ℝ), GRule F U → GPairRule F W →
    (∀ h, x ≤ gwin E freeHit U h) → (∀ h, y ≤ gwin E pairHit W h) →
    GPairFeasible E t q U W → s ≤ q

/-- On every observation space the attained assisted value is the same for bits, for
    arbitrary pairs and for distinct pairs. -/
theorem general_pair_value [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h))
    (hc : 2 ≤ Fintype.card H) {y : ℝ} :
    (GValue F E bitHit y ↔ GPairValue F E y) ∧
      (GValue F E pairHit y ↔ GPairValue F E y) := by
  have up : ∀ W : M → H × H → ℝ, GRule F W → ∃ W' : M → H × H → ℝ, GPairRule F W' ∧
      ∀ h, gwin E pairHit W h ≤ gwin E pairHit W' h := by
    intro W hW
    obtain ⟨V, hV, e⟩ := general_bit_of_pair hF hW
    obtain ⟨W', hW', d, k⟩ := general_pair_of_bit hF hc hV
    exact ⟨W', ⟨hW', d⟩, fun h => (le_of_eq (e E h).symm).trans (k E hE h)⟩
  refine ⟨⟨fun hy => ?_, fun hy => ?_⟩, ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨⟨V, hV, low⟩, best⟩ := hy
    obtain ⟨W, hW, d, k⟩ := general_pair_of_bit hF hc hV
    refine ⟨⟨W, ⟨hW, d⟩, fun h => (low h).trans (k E hE h)⟩, fun W' u hW' lo => ?_⟩
    obtain ⟨V', hV', e⟩ := general_bit_of_pair hF hW'.1
    exact best V' u hV' (fun h => (lo h).trans (le_of_eq (e E h).symm))
  · obtain ⟨⟨W, hW, low⟩, best⟩ := hy
    obtain ⟨V, hV, e⟩ := general_bit_of_pair hF hW.1
    refine ⟨⟨V, hV, fun h => (low h).trans (le_of_eq (e E h).symm)⟩,
      fun V' u hV' lo => ?_⟩
    obtain ⟨W', hW', d, k⟩ := general_pair_of_bit hF hc hV'
    exact best W' u ⟨hW', d⟩ (fun h => (lo h).trans (k E hE h))
  · obtain ⟨⟨W, hW, low⟩, best⟩ := hy
    obtain ⟨W', hW', k⟩ := up W hW
    exact ⟨⟨W', hW', fun h => (low h).trans (k h)⟩,
      fun W2 u h2 lo => best W2 u h2.1 lo⟩
  · obtain ⟨⟨W, hW, low⟩, best⟩ := hy
    refine ⟨⟨W, hW.1, low⟩, fun W2 u h2 lo => ?_⟩
    obtain ⟨W', hW', k⟩ := up W2 h2
    exact best W' u hW' (fun h => (lo h).trans (k h))

theorem general_pair_feasible [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h))
    (hc : 2 ≤ Fintype.card H) {t q : ℝ} {U : M → H → ℝ} {V : M → Bit H → ℝ}
    (hV : GRule F V) (hf : GFeasible E t q U V) :
    ∃ W : M → H × H → ℝ, GPairRule F W ∧ GPairFeasible E t q U W ∧
      ∀ h, gwin E bitHit V h ≤ gwin E pairHit W h := by
  obtain ⟨W, hW, d, k⟩ := general_pair_of_bit hF hc hV
  refine ⟨W, ⟨hW, d⟩, ⟨hf.1, hf.2.1, fun h => ?_⟩, fun h => k E hE h⟩
  exact mix_lower hf.1 hf.2.1 (le_refl (gwin E freeHit U h)) (k E hE h) (hf.2.2 h)

theorem general_bit_feasible [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) {t q : ℝ} {U : M → H → ℝ}
    {W : M → H × H → ℝ} (hW : GRule F W) (hf : GPairFeasible E t q U W) :
    ∃ V : M → Bit H → ℝ, GRule F V ∧ GFeasible E t q U V ∧
      ∀ h, gwin E bitHit V h = gwin E pairHit W h := by
  obtain ⟨V, hV, e⟩ := general_bit_of_pair hF hW
  refine ⟨V, hV, ⟨hf.1, hf.2.1, fun h => ?_⟩, fun h => e E h⟩
  exact mix_lower hf.1 hf.2.1 (le_refl (gwin E freeHit U h)) (le_of_eq (e E h).symm)
    (hf.2.2 h)

/-- Bits and distinct pairs have the same attained joint purchase probability on every
    observation space. -/
theorem general_pair_joint [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h))
    (hc : 2 ≤ Fintype.card H) {t j : ℝ} :
    GJoint F E t j ↔ GPairJoint F E t j := by
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · obtain ⟨⟨U, V, hU, hV, f⟩, low⟩ := hj
    obtain ⟨W, hW, g, _⟩ := general_pair_feasible hF hE hc hV f
    refine ⟨⟨U, W, hU, hW, g⟩, fun U' W' q hU' hW' f' => ?_⟩
    obtain ⟨V', hV', g', _⟩ := general_bit_feasible hF hW'.1 f'
    exact low U' V' q hU' hV' g'
  · obtain ⟨⟨U, W, hU, hW, f⟩, low⟩ := hj
    obtain ⟨V, hV, g, _⟩ := general_bit_feasible hF hW.1 f
    refine ⟨⟨U, V, hU, hV, g⟩, fun U' V' q hU' hV' f' => ?_⟩
    obtain ⟨W', hW', g', _⟩ := general_pair_feasible hF hE hc hV' f'
    exact low U' W' q hU' hW' g'

/-- Bits and distinct pairs have the same attained separate purchase probability on every
    observation space, including the favorable choice among standalone optima. -/
theorem general_pair_separate [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h))
    (hc : 2 ≤ Fintype.card H) {x y t s : ℝ} :
    GSeparate F E x y t s ↔ GPairSeparate F E x y t s := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨⟨U, V, hU, hV, u, v, f⟩, low⟩ := hs
    obtain ⟨W, hW, g, k⟩ := general_pair_feasible hF hE hc hV f
    refine ⟨⟨U, W, hU, hW, u, fun h => (v h).trans (k h), g⟩,
      fun U' W' q hU' hW' u' v' f' => ?_⟩
    obtain ⟨V', hV', g', e'⟩ := general_bit_feasible hF hW'.1 f'
    exact low U' V' q hU' hV' u' (fun h => (v' h).trans (le_of_eq (e' h).symm)) g'
  · obtain ⟨⟨U, W, hU, hW, u, v, f⟩, low⟩ := hs
    obtain ⟨V, hV, g, e⟩ := general_bit_feasible hF hW.1 f
    refine ⟨⟨U, V, hU, hV, u, fun h => (v h).trans (le_of_eq (e h).symm), g⟩,
      fun U' V' q hU' hV' u' v' f' => ?_⟩
    obtain ⟨W', hW', g', k'⟩ := general_pair_feasible hF hE hc hV' f'
    exact low U' W' q hU' hW' u' (fun h => (v' h).trans (k' h)) g'

/-- The order and variation bounds when the assisted rule is a randomized list of two
    distinct labels, for attained optima on an arbitrary observation space. -/
theorem general_pair_bound [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h))
    (hc : 2 ≤ Fintype.card H) {x y t j s d : ℝ} (hx : GValue F E freeHit x)
    (hy : GPairValue F E y) (xt : x < t) (ty : t ≤ y) (hj : GPairJoint F E t j)
    (hs : GPairSeparate F E x y t s) (π : Equiv.Perm H) (hπ : ∀ h, π h ≠ h)
    (hd : ∀ h, Near F (E h) (E (π h)) d) (dt : d < t) :
    0 < j ∧ j ≤ s ∧ s - j < 1 ∧ s / j ≤ t / (t - d) ∧ s - j ≤ d / t := by
  have vy : GValue F E bitHit y := (general_pair_value hF hE hc).1.mpr hy
  have jj : GJoint F E t j := (general_pair_joint hF hE hc).mpr hj
  have ss : GSeparate F E x y t s := (general_pair_separate hF hE hc).mpr hs
  have b := general_bound hF hE hx vy xt ty jj ss π hπ hd dt
  have o := general_order hF hE hx vy xt jj ss
  exact ⟨o.1, o.2.1, o.2.2, b.2.1, b.2.2⟩

end PriceCeiling

/- Extension: attainment of every optimum on an arbitrary observation space, from closure of
   the class of rules under bounded pointwise limits and bounded convergence of the state
   expectations. No indexed prior theorem is used. -/
namespace PriceCeiling

variable {H M K : Type}

/- ### Indicators and limits -/

theorem ind_exists (p : Prop) : ∃ r : ℝ, (p → r = 1) ∧ (¬p → r = 0) := by
  by_cases h : p
  · exact ⟨1, fun _ => rfl, fun k => absurd h k⟩
  · exact ⟨0, fun k => absurd k h, fun _ => rfl⟩

/-- Real indicator of a proposition, characterized by ind_true and ind_false. -/
noncomputable def ind (p : Prop) : ℝ := Classical.choose (ind_exists p)

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by
  exact (Classical.choose_spec (ind_exists p)).1 h

theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := by
  exact (Classical.choose_spec (ind_exists p)).2 h

theorem ind_bounds (p : Prop) : 0 ≤ ind p ∧ ind p ≤ 1 := by
  by_cases h : p
  · have a : ind p = 1 := ind_true h
    exact ⟨by linarith, by linarith⟩
  · have a : ind p = 0 := ind_false h
    exact ⟨by linarith, by linarith⟩

theorem ind_not (p : Prop) : ind (¬p) = 1 + (-1) * ind p := by
  by_cases h : p
  · have h2 : ¬¬p := fun k => k h
    have a : ind p = 1 := ind_true h
    have b : ind (¬p) = 0 := ind_false h2
    linarith
  · have a : ind p = 0 := ind_false h
    have b : ind (¬p) = 1 := ind_true h
    linarith

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases h : p
  · by_cases k : q
    · have a : p ∧ q := And.intro h k
      rw [ind_true h, ind_true k, ind_true a, mul_one]
    · have n : ¬(p ∧ q) := fun a => k a.2
      rw [ind_false k, ind_false n, mul_zero]
  · have n : ¬(p ∧ q) := fun a => h a.1
    rw [ind_false h, ind_false n, zero_mul]

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases k : p
  · have a : ind p = 1 := ind_true k
    have b : ind q = 1 := ind_true (h k)
    linarith
  · have a : ind p = 0 := ind_false k
    have b := (ind_bounds q).1
    linarith

theorem upto_succ (q : ℕ → Prop) (n : ℕ) :
    (∀ i : ℕ, i < n + 1 → q i) ↔ ((∀ i : ℕ, i < n → q i) ∧ q n) := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  · intro h i hi
    by_cases k : i = n
    · rw [k]
      exact h.2
    · exact h.1 i (by omega)

theorem ind_upto_succ (q : ℕ → Prop) (n : ℕ) :
    ind (∀ i : ℕ, i < n + 1 → q i) = ind (∀ i : ℕ, i < n → q i) * ind (q n) := by
  rw [← ind_and]
  exact congrArg ind (propext (upto_succ q n))

theorem tends_eventual {f : ℕ → ℝ} {a : ℝ}
    (h : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → f n = a) :
    Filter.Tendsto f Filter.atTop (nhds a) := by
  obtain ⟨N0, hN⟩ := h
  refine tends_of ?_ ?_
  · intro r r0
    refine ⟨N0, fun n hn => ?_⟩
    rw [hN n hn]
    linarith
  · intro r r0
    refine ⟨N0, fun n hn => ?_⟩
    rw [hN n hn]
    linarith

/-- An order bound follows by refuting the strict reverse. -/
theorem le_by {a b : ℝ} (h : b < a → False) : a ≤ b := not_lt.mp h

/-- A family of existence statements has a selecting function. -/
theorem selection {I X : Type} {r : I → X → Prop} (h : ∀ i, ∃ x, r i x) :
    ∃ f : I → X, ∀ i, r i (f i) :=
  ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

theorem tends_ge {f : ℕ → ℝ} {a c : ℝ} (h : Filter.Tendsto f Filter.atTop (nhds a))
    (hc : ∀ n, c ≤ f n) : c ≤ a := by
  refine le_by (fun k2 => ?_)
  obtain ⟨N0, hN⟩ := tends_high h (r := c - a) (by linarith)
  have h1 := hN N0 (le_refl N0)
  have h2 := hc N0
  linarith

theorem tends_sum {I : Type} [Fintype I] {f : ℕ → I → ℝ} {a : I → ℝ}
    (h : ∀ i, Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i, f n i) Filter.atTop (nhds (∑ i, a i)) := by
  have c : Continuous (fun x : I → ℝ => ∑ i, x i) :=
    sum_cont (f := fun (i : I) (x : I → ℝ) => x i) (fun i => continuous_apply i)
  have p : Filter.Tendsto f Filter.atTop (nhds a) := tendsto_pi_nhds.mpr h
  have q := (c.tendsto a).comp p
  exact q

theorem ind_upto_tends (q : ℕ → Prop) :
    Filter.Tendsto (fun n : ℕ => ind (∀ i : ℕ, i < n → q i)) Filter.atTop
      (nhds (ind (∀ i : ℕ, q i))) := by
  apply tends_eventual
  by_cases h : ∀ i : ℕ, q i
  · refine ⟨0, fun n _ => ?_⟩
    show ind (∀ i : ℕ, i < n → q i) = ind (∀ i : ℕ, q i)
    have h1 : ∀ i : ℕ, i < n → q i := fun i _ => h i
    rw [ind_true h, ind_true h1]
  · have h2 : ∃ i : ℕ, ¬ q i := by
      exact Classical.byContradiction (fun c =>
        h (fun i => Classical.byContradiction (fun k => c ⟨i, k⟩)))
    obtain ⟨j, hj⟩ := h2
    refine ⟨j + 1, fun n hn => ?_⟩
    show ind (∀ i : ℕ, i < n → q i) = ind (∀ i : ℕ, q i)
    have h1 : ¬ ∀ i : ℕ, i < n → q i := fun a => hj (a j (by omega))
    rw [ind_false h, ind_false h1]

/-- Least upper bounds, stated for predicates. -/
theorem lub_exists (p : ℝ → Prop) (a B : ℝ) (ha : p a) (hB : ∀ x, p x → x ≤ B) :
    ∃ c : ℝ, (∀ x, p x → x ≤ c) ∧ ∀ u : ℝ, (∀ x, p x → x ≤ u) → c ≤ u := by
  have h1 : (setOf p).Nonempty := ⟨a, ha⟩
  have h2 : BddAbove (setOf p) := ⟨B, fun x hx => hB x hx⟩
  have h3 : ∃ c, IsLUB (setOf p) c := ⟨_, isLUB_csSup h1 h2⟩
  obtain ⟨c, hc⟩ := h3
  exact ⟨c, fun x hx => hc.1 hx, fun u hu => hc.2 (fun x hx => hu x hx)⟩

/- ### Halving weights -/

noncomputable def halves (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem halves_zero : halves 0 = 1 := by
  unfold halves
  exact pow_zero _

/-- Induction on the natural numbers, stated for predicates. -/
theorem nat_ind {q : ℕ → Prop} (h0 : q 0) (h1 : ∀ n : ℕ, q n → q (n + 1)) (n : ℕ) : q n :=
  Nat.rec (motive := fun k => q k) h0 h1 n

theorem half_times (a : ℝ) : a * (1 / 2) = a / 2 := by
  linarith

theorem halves_succ (n : ℕ) : halves (n + 1) = halves n / 2 := by
  unfold halves
  rw [pow_succ]
  exact half_times _

theorem halves_pos (n : ℕ) : 0 < halves n := by
  refine nat_ind (q := fun n : ℕ => 0 < halves n) ?_ ?_ n
  · show 0 < halves 0
    rw [halves_zero]
    exact zero_lt_one
  · intro n ih
    have g : 0 < halves n := ih
    show 0 < halves (n + 1)
    rw [halves_succ]
    linarith

/-- The halving step without a quotient. -/
theorem halves_double (n : ℕ) : halves n = halves (n + 1) + halves (n + 1) := by
  have d := halves_succ n
  linarith

theorem cube_double (y : ℝ) : (y + y) * ((y + y) * (y + y)) = 8 * (y * (y * y)) := by
  linarith

theorem halves_add (N n : ℕ) : halves (N + n) = halves N * halves n := by
  refine nat_ind (q := fun n : ℕ => halves (N + n) = halves N * halves n) ?_ ?_ n
  · show halves (N + 0) = halves N * halves 0
    rw [Nat.add_zero, halves_zero, mul_one]
  · intro n ih
    have g : halves (N + n) = halves N * halves n := ih
    have h : halves (N + (n + 1)) = halves (N + n) / 2 := halves_succ (N + n)
    show halves (N + (n + 1)) = halves N * halves (n + 1)
    rw [h, g, halves_succ, mul_div_assoc]

theorem halves_scale (n : ℕ) : ((n : ℝ) + 1) * halves n ≤ 1 := by
  refine nat_ind (q := fun n : ℕ => ((n : ℝ) + 1) * halves n ≤ 1) ?_ ?_ n
  · have c : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
    show (((0 : ℕ) : ℝ) + 1) * halves 0 ≤ 1
    rw [halves_zero, c]
    linarith
  · intro n ih
    have g : ((n : ℝ) + 1) * halves n ≤ 1 := ih
    have c : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    have d : ((n : ℝ) + 1) * halves n =
        ((n : ℝ) + 1) * (halves (n + 1) + halves (n + 1)) := by
      rw [← halves_double n]
    have h1 := halves_pos (n + 1)
    have h2 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have h3 := mul_nonneg h2 h1.le
    show (((n + 1 : ℕ) : ℝ) + 1) * halves (n + 1) ≤ 1
    rw [c]
    linarith

theorem halves_small {r : ℝ} (r0 : 0 < r) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → halves n ≤ r := by
  obtain ⟨N0, hN⟩ := nat_scale r0 1
  refine ⟨N0, fun n hn => ?_⟩
  refine le_by (fun k2 => ?_)
  have h1 := hN n hn
  have h2 := halves_scale n
  have h3 := halves_pos n
  have h4 : (n : ℝ) * r ≤ (n : ℝ) * halves n := scale_le k2.le (Nat.cast_nonneg n)
  linarith

theorem le_of_halves {v : ℝ} (h : ∀ N : ℕ, 1 - 2 * halves N ≤ v) : 1 ≤ v := by
  refine le_by (fun k2 => ?_)
  obtain ⟨N, hN⟩ := halves_small (by linarith : 0 < (1 - v) / 4)
  have a := hN N (le_refl N)
  have b := h N
  linarith

/-- Steps bounded by the halving weights from some index onward force convergence. -/
theorem fast_limit {x : ℕ → ℝ} {N : ℕ}
    (h1 : ∀ i : ℕ, N ≤ i → x (i + 1) ≤ x i + halves i)
    (h2 : ∀ i : ℕ, N ≤ i → x i ≤ x (i + 1) + halves i) :
    ∃ l : ℝ, Filter.Tendsto x Filter.atTop (nhds l) := by
  have lo : ∀ i k : ℕ, N ≤ i →
      x i - 2 * halves i ≤ x (i + k) - 2 * halves (i + k) := by
    intro i k hi
    refine nat_ind (q := fun k : ℕ =>
      x i - 2 * halves i ≤ x (i + k) - 2 * halves (i + k)) ?_ ?_ k
    · exact le_refl _
    · intro k ih
      have g : x i - 2 * halves i ≤ x (i + k) - 2 * halves (i + k) := ih
      show x i - 2 * halves i ≤ x (i + (k + 1)) - 2 * halves (i + (k + 1))
      have a := h2 (i + k) (by omega)
      have b : halves (i + (k + 1)) = halves (i + k) / 2 := halves_succ (i + k)
      have c : x (i + (k + 1)) = x (i + k + 1) := rfl
      linarith
  have up : ∀ i k : ℕ, N ≤ i →
      x (i + k) + 2 * halves (i + k) ≤ x i + 2 * halves i := by
    intro i k hi
    refine nat_ind (q := fun k : ℕ =>
      x (i + k) + 2 * halves (i + k) ≤ x i + 2 * halves i) ?_ ?_ k
    · exact le_refl _
    · intro k ih
      have g : x (i + k) + 2 * halves (i + k) ≤ x i + 2 * halves i := ih
      show x (i + (k + 1)) + 2 * halves (i + (k + 1)) ≤ x i + 2 * halves i
      have a := h1 (i + k) (by omega)
      have b : halves (i + (k + 1)) = halves (i + k) / 2 := halves_succ (i + k)
      have c : x (i + (k + 1)) = x (i + k + 1) := rfl
      linarith
  have cross : ∀ i j : ℕ, N ≤ i → N ≤ j →
      x i - 2 * halves i ≤ x j + 2 * halves j := by
    intro i j hi hj
    have a := lo i j hi
    have b := up j i hj
    have c : j + i = i + j := Nat.add_comm j i
    rw [c] at b
    have d := halves_pos (i + j)
    linarith
  obtain ⟨l, l1, l2⟩ := lub_exists
    (fun v => ∃ i : ℕ, N ≤ i ∧ v = x i - 2 * halves i)
    (x N - 2 * halves N) (x N + 2 * halves N) ⟨N, le_refl N, rfl⟩ (by
      intro v hv
      obtain ⟨i, hi, e⟩ := hv
      rw [e]
      exact cross i N hi (le_refl N))
  have in1 : ∀ i : ℕ, N ≤ i → x i - 2 * halves i ≤ l :=
    fun i hi => l1 (x i - 2 * halves i) ⟨i, hi, rfl⟩
  have in2 : ∀ i : ℕ, N ≤ i → l ≤ x i + 2 * halves i := by
    intro i hi
    apply l2
    intro v hv
    obtain ⟨j, hj, e⟩ := hv
    rw [e]
    exact cross j i hj hi
  refine ⟨l, tends_of ?_ ?_⟩
  · intro r r0
    obtain ⟨N1, hN1⟩ := halves_small (by linarith : 0 < r / 4)
    refine ⟨N + N1, fun n hn => ?_⟩
    have a := hN1 n (by omega)
    have b := in2 n (by omega)
    linarith
  · intro r r0
    obtain ⟨N1, hN1⟩ := halves_small (by linarith : 0 < r / 4)
    refine ⟨N + N1, fun n hn => ?_⟩
    have a := hN1 n (by omega)
    have b := in1 n (by omega)
    linarith

/- ### Classes closed under bounded limits -/

/-- Order and limit closure of the bounded measurable functions. Comparison indicators stay
    in F, and so do pointwise limits of sequences with values in [0,1]. -/
def IsSigma (F : (M → ℝ) → Prop) : Prop :=
  (∀ f g : M → ℝ, F f → F g → F (fun m => ind (f m ≤ g m))) ∧
  ∀ (f : ℕ → M → ℝ) (g : M → ℝ), (∀ n, F (f n)) → (∀ n m, 0 ≤ f n m ∧ f n m ≤ 1) →
    (∀ m, Filter.Tendsto (fun n => f n m) Filter.atTop (nhds (g m))) → F g

/-- Bounded convergence for one expectation on F. -/
def IsSeqCont (F : (M → ℝ) → Prop) (E : (M → ℝ) → ℝ) : Prop :=
  ∀ (f : ℕ → M → ℝ) (g : M → ℝ), (∀ n, F (f n)) → (∀ n m, 0 ≤ f n m ∧ f n m ≤ 1) →
    (∀ m, Filter.Tendsto (fun n => f n m) Filter.atTop (nhds (g m))) →
    Filter.Tendsto (fun n => E (f n)) Filter.atTop (nhds (E g))

theorem obs_congr {F : (M → ℝ) → Prop} {f g : M → ℝ} (hf : F f) (h : ∀ m, g m = f m) :
    F g := by
  have e : g = f := funext h
  rw [e]
  exact hf

theorem obs_scale {F : (M → ℝ) → Prop} (hF : IsObs F) (a : ℝ) {f : M → ℝ} (hf : F f) :
    F (fun m => a * f m) :=
  hF.2.2 (fun _ => a) f (hF.1 a) hf

theorem obs_two {F : (M → ℝ) → Prop} (hF : IsObs F) (a b : ℝ) {f g : M → ℝ} (hf : F f)
    (hg : F g) : F (fun m => a * f m + b * g m) :=
  hF.2.1 (fun m => a * f m) (fun m => b * g m) (obs_scale hF a hf) (obs_scale hF b hg)

theorem exp_two {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F) (hE : IsExp F E)
    (a b : ℝ) {f g : M → ℝ} (hf : F f) (hg : F g) :
    E (fun m => a * f m + b * g m) = a * E f + b * E g := by
  have h1 : E (fun m => a * f m + b * g m) = E (fun m => a * f m) + E (fun m => b * g m) :=
    hE.2.1 (fun m => a * f m) (fun m => b * g m) (obs_scale hF a hf) (obs_scale hF b hg)
  have h2 : E (fun m => a * f m) = a * E f := hE.2.2.1 a f hf
  have h3 : E (fun m => b * g m) = b * E g := hE.2.2.1 b g hg
  rw [h1, h2, h3]

theorem exp_nonneg {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F) (hE : IsExp F E)
    {f : M → ℝ} (hf : F f) (h : ∀ m, 0 ≤ f m) : 0 ≤ E f := by
  have a : E (fun _ => (0 : ℝ)) ≤ E f := hE.2.2.2 (fun _ => 0) f (hF.1 0) hf h
  have b : E (fun _ => (0 : ℝ)) = 0 := exp_const hF hE 0
  linarith

theorem exp_le_one {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F) (hE : IsExp F E)
    {f : M → ℝ} (hf : F f) (h : ∀ m, f m ≤ 1) : E f ≤ 1 := by
  have a : E f ≤ E (fun _ => (1 : ℝ)) := hE.2.2.2 f (fun _ => 1) hf (hF.1 1) h
  have b : E (fun _ => (1 : ℝ)) = 1 := exp_const hF hE 1
  linarith

theorem obs_ind_not {F : (M → ℝ) → Prop} (hF : IsObs F) {p : M → Prop}
    (hp : F (fun m => ind (p m))) : F (fun m => ind (¬ p m)) := by
  have h1 : F (fun m => (1 : ℝ) + (-1) * ind (p m)) :=
    hF.2.1 (fun _ => 1) (fun m => (-1) * ind (p m)) (hF.1 1) (obs_scale hF (-1) hp)
  exact obs_congr h1 (fun m => ind_not (p m))

theorem obs_ind_upto {F : (M → ℝ) → Prop} (hF : IsObs F) {p : ℕ → M → Prop}
    (hp : ∀ i, F (fun m => ind (p i m))) (n : ℕ) :
    F (fun m => ind (∀ i : ℕ, i < n → p i m)) := by
  refine nat_ind (q := fun n : ℕ => F (fun m => ind (∀ i : ℕ, i < n → p i m))) ?_ ?_ n
  · show F (fun m => ind (∀ i : ℕ, i < 0 → p i m))
    refine obs_congr (hF.1 1) (fun m => ?_)
    have a : ∀ i : ℕ, i < 0 → p i m := fun i hi => absurd hi (Nat.not_lt_zero i)
    exact ind_true a
  · intro n ih
    have g : F (fun m => ind (∀ i : ℕ, i < n → p i m)) := ih
    show F (fun m => ind (∀ i : ℕ, i < n + 1 → p i m))
    refine obs_congr (hF.2.2 (fun m => ind (∀ i : ℕ, i < n → p i m))
      (fun m => ind (p n m)) g (hp n)) (fun m => ?_)
    exact ind_upto_succ (fun i => p i m) n

/-- Countable conjunctions of observable events are observable. -/
theorem obs_ind_all {F : (M → ℝ) → Prop} (hF : IsObs F) (hL : IsSigma F)
    {p : ℕ → M → Prop} (hp : ∀ i, F (fun m => ind (p i m))) :
    F (fun m => ind (∀ i : ℕ, p i m)) :=
  hL.2 (fun n m => ind (∀ i : ℕ, i < n → p i m)) (fun m => ind (∀ i : ℕ, p i m))
    (fun n => obs_ind_upto hF hp n) (fun _ _ => ind_bounds _)
    (fun m => ind_upto_tends (fun i => p i m))

theorem obs_ind_ex {F : (M → ℝ) → Prop} (hF : IsObs F) (hL : IsSigma F)
    {p : ℕ → M → Prop} (hp : ∀ i, F (fun m => ind (p i m))) :
    F (fun m => ind (∃ i : ℕ, p i m)) := by
  have h1 : F (fun m => ind (∀ i : ℕ, ¬ p i m)) :=
    obs_ind_all hF hL (p := fun i m => ¬ p i m) (fun i => obs_ind_not hF (hp i))
  have h2 : F (fun m => ind (¬ ∀ i : ℕ, ¬ p i m)) :=
    obs_ind_not hF (p := fun m => ∀ i : ℕ, ¬ p i m) h1
  refine obs_congr h2 (fun m => ?_)
  have k : (∃ i : ℕ, p i m) ↔ ¬ ∀ i : ℕ, ¬ p i m := by
    constructor
    · intro a b
      obtain ⟨i, hi⟩ := a
      exact b i hi
    · intro a
      exact Classical.byContradiction (fun c => a (fun i hi => c ⟨i, hi⟩))
  exact congrArg ind (propext k)

/- ### Null sets -/

/-- A small expectation makes a threshold event likely. -/
theorem tail_weight {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F) (hL : IsSigma F)
    (hE : IsExp F E) {D : M → ℝ} (hD : F D) (D0 : ∀ m, 0 ≤ D m) {z : ℝ} (z0 : 0 < z)
    (h : E D ≤ z * (z * z)) :
    F (fun m => ind (D m ≤ z * z)) ∧ 1 - z ≤ E (fun m => ind (D m ≤ z * z)) := by
  have h1 : F (fun m => ind (D m ≤ z * z)) := hL.1 D (fun _ => z * z) hD (hF.1 (z * z))
  refine ⟨h1, ?_⟩
  have zz : 0 < z * z := mul_pos z0 z0
  have h2 : ∀ m, z * z ≤ 1 * D m + (z * z) * ind (D m ≤ z * z) := by
    intro m
    by_cases k : D m ≤ z * z
    · rw [ind_true k]
      have d0 := D0 m
      linarith
    · rw [ind_false k]
      have d0 := not_le.mp k
      linarith
  have h3 : E (fun _ => z * z) ≤ E (fun m => 1 * D m + (z * z) * ind (D m ≤ z * z)) :=
    hE.2.2.2 _ _ (hF.1 (z * z)) (obs_two hF 1 (z * z) hD h1) h2
  have h4 : E (fun _ => z * z) = z * z := exp_const hF hE (z * z)
  have h5 : E (fun m => 1 * D m + (z * z) * ind (D m ≤ z * z)) =
      1 * E D + (z * z) * E (fun m => ind (D m ≤ z * z)) := exp_two hF hE 1 (z * z) hD h1
  rw [h4, h5] at h3
  have h6 : (z * z) * (1 - z) ≤ (z * z) * E (fun m => ind (D m ≤ z * z)) := by linarith
  exact le_of_mul_le_mul_left h6 zz

/-- Countable subadditivity for events whose failure weights are halving. -/
theorem all_weight {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F)
    (hE : IsExp F E) (hB : IsSeqCont F E) {p : ℕ → M → Prop} {b : ℝ}
    (hp : ∀ i, F (fun m => ind (p i m)))
    (hb : ∀ i, 1 - b * halves i ≤ E (fun m => ind (p i m))) (b0 : 0 ≤ b) :
    1 - 2 * b ≤ E (fun m => ind (∀ i : ℕ, p i m)) := by
  have st : ∀ n : ℕ, 1 - 2 * b * (1 - halves n) ≤
      E (fun m => ind (∀ i : ℕ, i < n → p i m)) := by
    intro n
    refine nat_ind (q := fun n : ℕ => 1 - 2 * b * (1 - halves n) ≤
      E (fun m => ind (∀ i : ℕ, i < n → p i m))) ?_ ?_ n
    · show 1 - 2 * b * (1 - halves 0) ≤ E (fun m => ind (∀ i : ℕ, i < 0 → p i m))
      have h : (fun m : M => ind (∀ i : ℕ, i < 0 → p i m)) = (fun _ : M => (1 : ℝ)) := by
        refine funext (fun m => ?_)
        have a : ∀ i : ℕ, i < 0 → p i m := fun i hi => absurd hi (Nat.not_lt_zero i)
        exact ind_true a
      have k : E (fun m : M => ind (∀ i : ℕ, i < 0 → p i m)) = 1 := by
        rw [h]
        exact exp_const hF hE 1
      rw [k, halves_zero]
      linarith
    · intro n ih
      have g0 : 1 - 2 * b * (1 - halves n) ≤
          E (fun m => ind (∀ i : ℕ, i < n → p i m)) := ih
      show 1 - 2 * b * (1 - halves (n + 1)) ≤
          E (fun m => ind (∀ i : ℕ, i < n + 1 → p i m))
      have q1 : E (fun m => 1 * ind (∀ i : ℕ, i < n → p i m) + 1 * ind (p n m)) =
          1 * E (fun m => ind (∀ i : ℕ, i < n → p i m)) + 1 * E (fun m => ind (p n m)) :=
        exp_two hF hE 1 1 (obs_ind_upto hF hp n) (hp n)
      have q2 : E (fun m => 1 * ind (∀ i : ℕ, i < n + 1 → p i m) + 1 * (1 : ℝ)) =
          1 * E (fun m => ind (∀ i : ℕ, i < n + 1 → p i m)) + 1 * E (fun _ => (1 : ℝ)) :=
        exp_two hF hE 1 1 (g := fun _ => (1 : ℝ)) (obs_ind_upto hF hp (n + 1)) (hF.1 1)
      have pw : ∀ m, 1 * ind (∀ i : ℕ, i < n → p i m) + 1 * ind (p n m) ≤
          1 * ind (∀ i : ℕ, i < n + 1 → p i m) + 1 * (1 : ℝ) := by
        intro m
        have e : ind (∀ i : ℕ, i < n + 1 → p i m) =
            ind (∀ i : ℕ, i < n → p i m) * ind (p n m) := ind_upto_succ (fun i => p i m) n
        rw [e]
        have x := ind_bounds (∀ i : ℕ, i < n → p i m)
        have y := ind_bounds (p n m)
        have w := mul_nonneg (sub_nonneg.mpr x.2) (sub_nonneg.mpr y.2)
        linarith
      have q3 : E (fun m => 1 * ind (∀ i : ℕ, i < n → p i m) + 1 * ind (p n m)) ≤
          E (fun m => 1 * ind (∀ i : ℕ, i < n + 1 → p i m) + 1 * (1 : ℝ)) :=
        hE.2.2.2 _ _ (obs_two hF 1 1 (obs_ind_upto hF hp n) (hp n))
          (obs_two hF 1 1 (g := fun _ => (1 : ℝ)) (obs_ind_upto hF hp (n + 1)) (hF.1 1)) pw
      have q4 : E (fun _ => (1 : ℝ)) = 1 := exp_const hF hE 1
      have q5 := hb n
      rw [q1, q2, q4] at q3
      have d2 : b * halves n = b * halves (n + 1) + b * halves (n + 1) := by
        rw [halves_double n]
        exact mul_add _ _ _
      linarith
  have lim : Filter.Tendsto (fun n : ℕ => E (fun m => ind (∀ i : ℕ, i < n → p i m)))
      Filter.atTop (nhds (E (fun m => ind (∀ i : ℕ, p i m)))) :=
    hB (fun n m => ind (∀ i : ℕ, i < n → p i m)) (fun m => ind (∀ i : ℕ, p i m))
      (fun n => obs_ind_upto hF hp n) (fun _ _ => ind_bounds _)
      (fun m => ind_upto_tends (fun i => p i m))
  refine tends_ge lim (fun n => ?_)
  show 1 - 2 * b ≤ E (fun m => ind (∀ i : ℕ, i < n → p i m))
  have a := st n
  have bz := mul_nonneg b0 (halves_pos n).le
  linarith

/-- From index N onward every step D is below its squared halving weight. -/
def Good (D : ℕ → M → ℝ) (N : ℕ) (m : M) : Prop :=
  ∀ i : ℕ, D (N + i) m ≤ halves (N + i) * halves (N + i)

theorem eventual_obs {F : (M → ℝ) → Prop} (hF : IsObs F) (hL : IsSigma F)
    {D : ℕ → M → ℝ} (hD : ∀ i, F (D i)) :
    (∀ N : ℕ, F (fun m => ind (Good D N m))) ∧ F (fun m => ind (∃ N : ℕ, Good D N m)) := by
  have h1 : ∀ i, F (fun m => ind (D i m ≤ halves i * halves i)) :=
    fun i => hL.1 (D i) (fun _ => halves i * halves i) (hD i) (hF.1 (halves i * halves i))
  have h2 : ∀ N : ℕ, F (fun m => ind (Good D N m)) := by
    intro N
    have q := obs_ind_all hF hL
      (p := fun i m => D (N + i) m ≤ halves (N + i) * halves (N + i)) (fun i => h1 (N + i))
    exact q
  exact ⟨h2, obs_ind_ex hF hL (p := fun N m => Good D N m) h2⟩

theorem eventual_weight {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F)
    (hL : IsSigma F) (hE : IsExp F E) (hB : IsSeqCont F E) {D : ℕ → M → ℝ}
    (hD : ∀ i, F (D i)) (D0 : ∀ i m, 0 ≤ D i m)
    (h : ∀ i, E (D i) ≤ halves i * (halves i * halves i)) :
    1 ≤ E (fun m => ind (∃ N : ℕ, Good D N m)) := by
  have o := eventual_obs hF hL hD
  have h1 : ∀ i, F (fun m => ind (D i m ≤ halves i * halves i)) ∧
      1 - halves i ≤ E (fun m => ind (D i m ≤ halves i * halves i)) :=
    fun i => tail_weight hF hL hE (hD i) (D0 i) (halves_pos i) (h i)
  have h2 : ∀ N : ℕ, 1 - 2 * halves N ≤ E (fun m => ind (Good D N m)) := by
    intro N
    have hb : ∀ i, 1 - halves N * halves i ≤
        E (fun m => ind (D (N + i) m ≤ halves (N + i) * halves (N + i))) := by
      intro i
      have e := halves_add N i
      have q := (h1 (N + i)).2
      rw [← e]
      exact q
    have q := all_weight hF hE hB
      (p := fun i m => D (N + i) m ≤ halves (N + i) * halves (N + i)) (b := halves N)
      (fun i => (h1 (N + i)).1) hb (halves_pos N).le
    exact q
  apply le_of_halves
  intro N
  have c : ∀ m, ind (Good D N m) ≤ ind (∃ N : ℕ, Good D N m) :=
    fun m => ind_mono (fun q => ⟨N, q⟩)
  exact le_trans (h2 N) (hE.2.2.2 _ _ (o.1 N) o.2 c)

/-- One observable event of full weight in every state, on which the steps are summable. -/
theorem good_event {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ} (hF : IsObs F)
    (hL : IsSigma F) (hE : ∀ h, IsExp F (E h)) (hB : ∀ h, IsSeqCont F (E h))
    {D : ℕ → M → ℝ} (hD : ∀ i, F (D i)) (D0 : ∀ i m, 0 ≤ D i m)
    (h : ∀ (i : ℕ) (a : H), E a (D i) ≤ halves i * (halves i * halves i)) :
    ∃ G : M → ℝ, F G ∧ (∀ m, 0 ≤ G m ∧ G m ≤ 1) ∧ (∀ a, 1 ≤ E a G) ∧
      ∀ m, G m = 0 ∨
        (G m = 1 ∧ ∃ N : ℕ, ∀ i : ℕ, N ≤ i → D i m ≤ halves i * halves i) := by
  have o := eventual_obs hF hL hD
  refine ⟨fun m => ind (∃ N : ℕ, Good D N m), o.2, fun m => ind_bounds _,
    fun a => eventual_weight hF hL (hE a) (hB a) hD D0 (fun i => h i a), fun m => ?_⟩
  by_cases k : ∃ N : ℕ, Good D N m
  · refine Or.inr ⟨ind_true k, ?_⟩
    obtain ⟨N, hN⟩ := k
    refine ⟨N, fun i hi => ?_⟩
    have e : N + (i - N) = i := by omega
    have q : D (N + (i - N)) m ≤ halves (N + (i - N)) * halves (N + (i - N)) := hN (i - N)
    rw [e] at q
    exact q
  · exact Or.inl (ind_false k)

/- ### Quadratic geometry of kernels -/

theorem rule_le_one [Fintype K] {R : M → K → ℝ} (hR : IsRule R) (m : M) (k : K) :
    R m k ≤ 1 := by
  have h : R m k ≤ ∑ j, R m j :=
    Finset.single_le_sum (f := fun j => R m j) (fun j _ => hR.1 m j) (Finset.mem_univ k)
  rw [hR.2 m] at h
  exact h

/-- Sum of squared coordinates of a kernel. -/
noncomputable def energy [Fintype K] (R : M → K → ℝ) (m : M) : ℝ := ∑ k, R m k * R m k

/-- The even mixture of two kernels. -/
noncomputable def middle (R S : M → K → ℝ) (m : M) (k : K) : ℝ :=
  1/2 * R m k + 1/2 * S m k

/-- Squared distance between two kernels at one observation. -/
noncomputable def gap [Fintype K] (R S : M → K → ℝ) (m : M) : ℝ :=
  ∑ k, (1 * R m k + (-1) * S m k) * (1 * R m k + (-1) * S m k)

theorem energy_nonneg [Fintype K] (R : M → K → ℝ) (m : M) : 0 ≤ energy R m := by
  unfold energy
  exact Finset.sum_nonneg (fun k _ => mul_self_nonneg (R m k))

theorem energy_le_one [Fintype K] {R : M → K → ℝ} (hR : IsRule R) (m : M) :
    energy R m ≤ 1 := by
  have p : ∀ k, R m k * R m k ≤ R m k := by
    intro k
    have a := hR.1 m k
    have b := rule_le_one hR m k
    have c := mul_nonneg a (sub_nonneg.mpr b)
    linarith
  have h : ∑ k, R m k * R m k ≤ ∑ k, R m k := Finset.sum_le_sum (fun k _ => p k)
  rw [hR.2 m] at h
  exact h

theorem gap_nonneg [Fintype K] (R S : M → K → ℝ) (m : M) : 0 ≤ gap R S m := by
  unfold gap
  exact Finset.sum_nonneg (fun k _ => mul_self_nonneg (1 * R m k + (-1) * S m k))

theorem energy_obs [Fintype K] {F : (M → ℝ) → Prop} (hF : IsObs F) {R : M → K → ℝ}
    (hR : ∀ k, F (fun m => R m k)) : F (energy R) := by
  have h := obs_sum hF Finset.univ (fun (k : K) (m : M) => R m k * R m k)
    (fun k => hF.2.2 (fun m => R m k) (fun m => R m k) (hR k) (hR k))
  exact h

theorem gap_obs [Fintype K] {F : (M → ℝ) → Prop} (hF : IsObs F) {R S : M → K → ℝ}
    (hR : ∀ k, F (fun m => R m k)) (hS : ∀ k, F (fun m => S m k)) : F (gap R S) := by
  have a : ∀ k, F (fun m => 1 * R m k + (-1) * S m k) :=
    fun k => obs_two hF 1 (-1) (hR k) (hS k)
  have h := obs_sum hF Finset.univ
    (fun (k : K) (m : M) => (1 * R m k + (-1) * S m k) * (1 * R m k + (-1) * S m k))
    (fun k => hF.2.2 (fun m => 1 * R m k + (-1) * S m k)
      (fun m => 1 * R m k + (-1) * S m k) (a k) (a k))
  exact h

theorem half_sum (a b : ℝ) : a + b = (1/2 * a + 1/2 * b) + (1/2 * a + 1/2 * b) := by
  linarith

/-- Parallelogram identity for two reals and their midpoint c. -/
theorem square_identity {a b c : ℝ} (h : a + b = c + c) :
    1 * ((1 * a + (-1) * b) * (1 * a + (-1) * b)) + 4 * (c * c) =
      2 * (a * a) + 2 * (b * b) := by
  have k : (a + b) * (a + b) = (c + c) * (c + c) := by
    rw [h]
  linarith

/-- Parallelogram identity at one observation. -/
theorem gap_identity [Fintype K] (R S : M → K → ℝ) (m : M) :
    1 * gap R S m + 4 * energy (middle R S) m = 2 * energy R m + 2 * energy S m := by
  unfold gap energy middle
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => square_identity (half_sum (R m k) (S m k)))

theorem energy_step [Fintype K] {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F)
    (hE : IsExp F E) {R S : M → K → ℝ} (hR : ∀ k, F (fun m => R m k))
    (hS : ∀ k, F (fun m => S m k)) :
    E (gap R S) =
      2 * E (energy R) + 2 * E (energy S) + (-4) * E (energy (middle R S)) := by
  have hm : ∀ k, F (fun m => middle R S m k) :=
    fun k => obs_two hF (1/2) (1/2) (hR k) (hS k)
  have a : E (fun m => 1 * gap R S m + 4 * energy (middle R S) m) =
      1 * E (gap R S) + 4 * E (energy (middle R S)) :=
    exp_two hF hE 1 4 (gap_obs hF hR hS) (energy_obs hF hm)
  have b : E (fun m => 2 * energy R m + 2 * energy S m) =
      2 * E (energy R) + 2 * E (energy S) :=
    exp_two hF hE 2 2 (energy_obs hF hR) (energy_obs hF hS)
  have c : (fun m => 1 * gap R S m + 4 * energy (middle R S) m) =
      (fun m => 2 * energy R m + 2 * energy S m) := funext (fun m => gap_identity R S m)
  rw [c, b] at a
  linarith

theorem energy_total [Fintype H] [Fintype K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ}
    (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {R S : M → K → ℝ}
    (hR : ∀ k, F (fun m => R m k)) (hS : ∀ k, F (fun m => S m k)) :
    ∑ h, E h (gap R S) = 2 * (∑ h, E h (energy R)) + 2 * (∑ h, E h (energy S)) +
      (-4) * (∑ h, E h (energy (middle R S))) := by
  have t : ∑ h, E h (gap R S) = ∑ h, (2 * E h (energy R) + 2 * E h (energy S) +
      (-4) * E h (energy (middle R S))) :=
    Finset.sum_congr rfl (fun h _ => energy_step hF (hE h) hR hS)
  rw [t, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- A small squared distance controls every coordinate. -/
theorem gap_step [Fintype K] {A B : M → K → ℝ} {m : M} {z : ℝ} (z0 : 0 ≤ z)
    (h : gap A B m ≤ z * z) (k : K) : B m k ≤ A m k + z ∧ A m k ≤ B m k + z := by
  have a : (1 * A m k + (-1) * B m k) * (1 * A m k + (-1) * B m k) ≤ gap A B m :=
    Finset.single_le_sum
      (f := fun j => (1 * A m j + (-1) * B m j) * (1 * A m j + (-1) * B m j))
      (fun j _ => mul_self_nonneg (1 * A m j + (-1) * B m j)) (Finset.mem_univ k)
  constructor
  · refine le_by (fun c1 => ?_)
    have c3 := mul_pos (by linarith : 0 < B m k - A m k - z)
      (by linarith : 0 < B m k - A m k + z)
    linarith
  · refine le_by (fun c1 => ?_)
    have c3 := mul_pos (by linarith : 0 < A m k - B m k - z)
      (by linarith : 0 < A m k - B m k + z)
    linarith

theorem middle_grule [Fintype K] {F : (M → ℝ) → Prop} (hF : IsObs F) {R S : M → K → ℝ}
    (hR : GRule F R) (hS : GRule F S) : GRule F (middle R S) := by
  refine ⟨⟨fun m k => ?_, fun m => ?_⟩, fun k => ?_⟩
  · have a := hR.1.1 m k
    have b := hS.1.1 m k
    show (0 : ℝ) ≤ 1/2 * R m k + 1/2 * S m k
    linarith
  · show ∑ k, (1/2 * R m k + 1/2 * S m k) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hR.1.2 m, hS.1.2 m]
    linarith
  · exact obs_two hF (1/2) (1/2) (hR.2 k) (hS.2 k)

theorem middle_garble {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ} (hF : IsObs F)
    (hE : ∀ h, IsExp F (E h)) {R S : M → K → ℝ} (hR : ∀ k, F (fun m => R m k))
    (hS : ∀ k, F (fun m => S m k)) (h : H) (k : K) :
    garble E (middle R S) h k = 1/2 * garble E R h k + 1/2 * garble E S h k :=
  exp_two hF (hE h) (1/2) (1/2) (f := fun m => R m k) (g := fun m => S m k) (hR k) (hS k)

/-- R is a rule in F whose plan probabilities are within r of L in every state. -/
def Close [Fintype K] (F : (M → ℝ) → Prop) (E : H → (M → ℝ) → ℝ) (L : H → K → ℝ) (r : ℝ)
    (R : M → K → ℝ) : Prop :=
  GRule F R ∧ ∀ h k, L h k - r ≤ garble E R h k ∧ garble E R h k ≤ L h k + r

theorem close_mono [Fintype K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ}
    {L : H → K → ℝ} {r v : ℝ} {R : M → K → ℝ} (h : Close F E L r R) (k : r ≤ v) :
    Close F E L v R := by
  refine ⟨h.1, fun a b => ?_⟩
  have q := h.2 a b
  constructor
  · linarith [q.1]
  · linarith [q.2]

theorem close_middle [Fintype K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ}
    (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {L : H → K → ℝ} {r : ℝ} {R S : M → K → ℝ}
    (hR : Close F E L r R) (hS : Close F E L r S) : Close F E L r (middle R S) := by
  refine ⟨middle_grule hF hR.1 hS.1, fun h k => ?_⟩
  rw [middle_garble hF hE (R := R) (S := S) hR.1.2 hS.1.2 h k]
  have a := hR.2 h k
  have b := hS.2 h k
  constructor
  · linarith [a.1, b.1]
  · linarith [a.2, b.2]

/-- The limiting infimum of a bounded functional over shrinking constraint sets. -/
theorem near_min {X : Type} (Q : X → ℝ) (S : ℝ → X → Prop) (B : ℝ)
    (h0 : ∀ r x, S r x → 0 ≤ Q x) (hB : ∀ r x, S r x → Q x ≤ B)
    (ne : ∀ r : ℝ, 0 < r → ∃ x, S r x) :
    ∃ c : ℝ, (∀ r : ℝ, 0 < r → ∃ u : ℝ, 0 < u ∧ ∀ x, S u x → c - r ≤ Q x) ∧
      ∀ u r : ℝ, 0 < u → 0 < r → ∃ x, S u x ∧ Q x ≤ c + r := by
  obtain ⟨c, c1, c2⟩ := lub_exists (fun a => ∃ u : ℝ, 0 < u ∧ ∀ x, S u x → a ≤ Q x) 0 B
    ⟨1, zero_lt_one, fun x hx => h0 1 x hx⟩ (by
      intro a ha
      obtain ⟨u, u0, hu⟩ := ha
      obtain ⟨x, hx⟩ := ne u u0
      exact le_trans (hu x hx) (hB u x hx))
  refine ⟨c, ?_, ?_⟩
  · intro r r0
    refine Classical.byContradiction (fun k => ?_)
    have k2 : c ≤ c - r := by
      apply c2
      intro a ha
      obtain ⟨u, u0, hu⟩ := ha
      refine le_by (fun z2 => ?_)
      exact k ⟨u, u0, fun x hx => le_trans z2.le (hu x hx)⟩
    linarith
  · intro u r u0 r0
    refine Classical.byContradiction (fun k => ?_)
    have k2 : c + r ≤ c := by
      apply c1
      refine ⟨u, u0, fun x hx => ?_⟩
      refine le_by (fun z => ?_)
      exact k ⟨x, hx, z.le⟩
    linarith

/-- Approximating kernels of nearly minimal energy are Cauchy in mean square. -/
theorem fast_kernels [Fintype H] [Fintype K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ}
    (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) {L : H → K → ℝ}
    (ap : ∀ r : ℝ, 0 < r → ∃ R : M → K → ℝ, Close F E L r R) :
    ∃ R : ℕ → M → K → ℝ, (∀ n, Close F E L (halves n) (R n)) ∧
      ∀ (n : ℕ) (h : H),
        E h (gap (R n) (R (n + 1))) ≤ halves n * (halves n * halves n) := by
  have b0 : ∀ (r : ℝ) (R : M → K → ℝ), Close F E L r R → 0 ≤ ∑ h, E h (energy R) := by
    intro r R hR
    exact Finset.sum_nonneg (fun h _ =>
      exp_nonneg hF (hE h) (energy_obs hF hR.1.2) (fun m => energy_nonneg R m))
  have b1 : ∀ (r : ℝ) (R : M → K → ℝ), Close F E L r R →
      ∑ h, E h (energy R) ≤ ∑ _h : H, (1 : ℝ) := by
    intro r R hR
    exact Finset.sum_le_sum (fun h _ =>
      exp_le_one hF (hE h) (energy_obs hF hR.1.2) (fun m => energy_le_one hR.1.1 m))
  obtain ⟨c, c1, c2⟩ := near_min (fun R : M → K → ℝ => ∑ h, E h (energy R))
    (Close F E L) (∑ _h : H, (1 : ℝ)) b0 b1 ap
  have e0 : ∀ n : ℕ, 0 < halves n * (halves n * halves n) / 8 := by
    intro n
    have z := halves_pos n
    have z2 := mul_pos z (mul_pos z z)
    linarith
  have d1 : ∀ n : ℕ, ∃ u : ℝ, 0 < u ∧ ∀ R : M → K → ℝ, Close F E L u R →
      c - halves n * (halves n * halves n) / 8 ≤ ∑ h, E h (energy R) :=
    fun n => c1 _ (e0 n)
  obtain ⟨u, hw⟩ := selection d1
  have u0 : ∀ n : ℕ, 0 < u n := fun n => (hw n).1
  have hu : ∀ (n : ℕ) (R : M → K → ℝ), Close F E L (u n) R →
      c - halves n * (halves n * halves n) / 8 ≤ ∑ h, E h (energy R) :=
    fun n => (hw n).2
  have w0 : ∀ n : ℕ, 0 < min (min (u n) (u (n - 1))) (halves n) :=
    fun n => lt_min (lt_min (u0 n) (u0 (n - 1))) (halves_pos n)
  have d2 : ∀ n : ℕ, ∃ R : M → K → ℝ,
      Close F E L (min (min (u n) (u (n - 1))) (halves n)) R ∧
        ∑ h, E h (energy R) ≤ c + halves n * (halves n * halves n) / 8 :=
    fun n => c2 _ _ (w0 n) (e0 n)
  obtain ⟨R, hp⟩ := selection d2
  have hR : ∀ n : ℕ, Close F E L (min (min (u n) (u (n - 1))) (halves n)) (R n) :=
    fun n => (hp n).1
  have hQ : ∀ n : ℕ,
      ∑ h, E h (energy (R n)) ≤ c + halves n * (halves n * halves n) / 8 :=
    fun n => (hp n).2
  refine ⟨R, fun n => close_mono (hR n) (min_le_right _ _), fun n h => ?_⟩
  have k1 : Close F E L (u n) (R n) :=
    close_mono (hR n) (le_trans (min_le_left _ _) (min_le_left _ _))
  have k2 : Close F E L (u n) (R (n + 1)) := by
    have b : min (min (u (n + 1)) (u (n + 1 - 1))) (halves (n + 1)) ≤ u n := by
      have d : n + 1 - 1 = n := by omega
      rw [d]
      exact le_trans (min_le_left _ _) (min_le_right _ _)
    exact close_mono (hR (n + 1)) b
  have k3 := hu n (middle (R n) (R (n + 1))) (close_middle hF hE k1 k2)
  have k4 := hQ n
  have k5 := hQ (n + 1)
  have k6 : halves n * (halves n * halves n) =
      8 * (halves (n + 1) * (halves (n + 1) * halves (n + 1))) := by
    rw [halves_double n]
    exact cube_double (halves (n + 1))
  have k7 := energy_total hF hE (R := R n) (S := R (n + 1)) k1.1.2 k2.1.2
  have k8 : E h (gap (R n) (R (n + 1))) ≤ ∑ a, E a (gap (R n) (R (n + 1))) :=
    Finset.single_le_sum (f := fun a => E a (gap (R n) (R (n + 1))))
      (fun a _ => exp_nonneg hF (hE a) (gap_obs hF k1.1.2 k2.1.2)
        (fun m => gap_nonneg (R n) (R (n + 1)) m)) (Finset.mem_univ h)
  have z := halves_pos n
  have z3 := mul_pos z (mul_pos z z)
  linarith

/- ### Repair on a null set and passage to the limit -/

/-- Use R with weight w and S otherwise. -/
noncomputable def blend (w : M → ℝ) (R S : M → K → ℝ) (m : M) (k : K) : ℝ :=
  w m * R m k + (1 + (-1) * w m) * S m k

theorem blend_grule [Fintype K] {F : (M → ℝ) → Prop} (hF : IsObs F) {w : M → ℝ} (hw : F w)
    (w0 : ∀ m, 0 ≤ w m ∧ w m ≤ 1) {R S : M → K → ℝ} (hR : GRule F R) (hS : GRule F S) :
    GRule F (blend w R S) := by
  have fc : F (fun m => 1 + (-1) * w m) :=
    hF.2.1 (fun _ => 1) (fun m => (-1) * w m) (hF.1 1) (obs_scale hF (-1) hw)
  refine ⟨⟨fun m k => ?_, fun m => ?_⟩, fun k => ?_⟩
  · have a := mul_nonneg (w0 m).1 (hR.1.1 m k)
    have b := mul_nonneg (by linarith [(w0 m).2] : 0 ≤ 1 + (-1) * w m) (hS.1.1 m k)
    show 0 ≤ w m * R m k + (1 + (-1) * w m) * S m k
    linarith
  · show ∑ k, (w m * R m k + (1 + (-1) * w m) * S m k) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hR.1.2 m, hS.1.2 m]
    linarith
  · show F (fun m => w m * R m k + (1 + (-1) * w m) * S m k)
    exact hF.2.1 (fun m => w m * R m k) (fun m => (1 + (-1) * w m) * S m k)
      (hF.2.2 w (fun m => R m k) hw (hR.2 k))
      (hF.2.2 (fun m => 1 + (-1) * w m) (fun m => S m k) fc (hS.2 k))

/-- Changing a rule outside an event of full weight changes no plan probability. -/
theorem blend_exp [Fintype K] {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F)
    (hE : IsExp F E) {G : M → ℝ} (hG : F G) (G0 : ∀ m, 0 ≤ G m ∧ G m ≤ 1) (h1 : 1 ≤ E G)
    {R S : M → K → ℝ} (hR : GRule F R) (hS : GRule F S) (k : K) :
    E (fun m => blend G R S m k) = E (fun m => R m k) := by
  have fc : F (fun m => 1 * (1 : ℝ) + (-1) * G m) :=
    obs_two hF 1 (-1) (f := fun _ => (1 : ℝ)) (g := G) (hF.1 1) hG
  have ec : E (fun m => 1 * (1 : ℝ) + (-1) * G m) =
      1 * E (fun _ => (1 : ℝ)) + (-1) * E G :=
    exp_two hF hE 1 (-1) (f := fun _ => (1 : ℝ)) (g := G) (hF.1 1) hG
  have e1 : E (fun _ => (1 : ℝ)) = 1 := exp_const hF hE 1
  have fb : F (fun m => blend G R S m k) := (blend_grule hF hG G0 hR hS).2 k
  have pa : ∀ m, blend G R S m k ≤ 1 * R m k + 1 * (1 * (1 : ℝ) + (-1) * G m) := by
    intro m
    show G m * R m k + (1 + (-1) * G m) * S m k ≤
      1 * R m k + 1 * (1 * (1 : ℝ) + (-1) * G m)
    have g := G0 m
    have r := hR.1.1 m k
    have s := rule_le_one hS.1 m k
    have t := mul_nonneg (by linarith [g.2] : 0 ≤ 1 - G m)
      (by linarith : 0 ≤ R m k + 1 - S m k)
    linarith
  have pb : ∀ m, R m k ≤ 1 * blend G R S m k + 1 * (1 * (1 : ℝ) + (-1) * G m) := by
    intro m
    show R m k ≤ 1 * (G m * R m k + (1 + (-1) * G m) * S m k) +
      1 * (1 * (1 : ℝ) + (-1) * G m)
    have g := G0 m
    have r := rule_le_one hR.1 m k
    have s := hS.1.1 m k
    have t := mul_nonneg (by linarith [g.2] : 0 ≤ 1 - G m)
      (by linarith : 0 ≤ S m k + 1 - R m k)
    linarith
  have a : E (fun m => blend G R S m k) ≤
      E (fun m => 1 * R m k + 1 * (1 * (1 : ℝ) + (-1) * G m)) :=
    hE.2.2.2 _ _ fb (obs_two hF 1 1 (hR.2 k) fc) pa
  have ea : E (fun m => 1 * R m k + 1 * (1 * (1 : ℝ) + (-1) * G m)) =
      1 * E (fun m => R m k) + 1 * E (fun m => 1 * (1 : ℝ) + (-1) * G m) :=
    exp_two hF hE 1 1 (hR.2 k) fc
  have b : E (fun m => R m k) ≤
      E (fun m => 1 * blend G R S m k + 1 * (1 * (1 : ℝ) + (-1) * G m)) :=
    hE.2.2.2 _ _ (hR.2 k) (obs_two hF 1 1 fb fc) pb
  have eb : E (fun m => 1 * blend G R S m k + 1 * (1 * (1 : ℝ) + (-1) * G m)) =
      1 * E (fun m => blend G R S m k) + 1 * E (fun m => 1 * (1 : ℝ) + (-1) * G m) :=
    exp_two hF hE 1 1 fb fc
  apply le_antisymm
  · linarith
  · linarith

/-- Every limit of attainable plan probabilities is attained by a rule in F. -/
theorem kernel_limit [Fintype H] [Fintype K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ}
    (hF : IsObs F) (hL : IsSigma F) (hE : ∀ h, IsExp F (E h))
    (hB : ∀ h, IsSeqCont F (E h)) {L : H → K → ℝ}
    (ap : ∀ r : ℝ, 0 < r → ∃ R : M → K → ℝ, Close F E L r R) :
    ∃ R : M → K → ℝ, GRule F R ∧ garble E R = L := by
  obtain ⟨R, hR, hg⟩ := fast_kernels hF hE ap
  have hD : ∀ i : ℕ, F (gap (R i) (R (i + 1))) :=
    fun i => gap_obs hF (hR i).1.2 (hR (i + 1)).1.2
  have D0 : ∀ (i : ℕ) (m : M), 0 ≤ gap (R i) (R (i + 1)) m :=
    fun i m => gap_nonneg (R i) (R (i + 1)) m
  obtain ⟨G, fG, G0, wG, cG⟩ :=
    good_event hF hL hE hB (D := fun i => gap (R i) (R (i + 1))) hD D0 hg
  have hT : ∀ n : ℕ, GRule F (blend G (R n) (R 0)) :=
    fun n => blend_grule hF fG G0 (hR n).1 (hR 0).1
  have lim : ∀ (m : M) (k : K), ∃ l : ℝ,
      Filter.Tendsto (fun n : ℕ => blend G (R n) (R 0) m k) Filter.atTop (nhds l) := by
    intro m k
    refine Or.elim (cG m) ?_ ?_
    · intro g
      refine ⟨R 0 m k, tends_eventual ⟨0, fun n _ => ?_⟩⟩
      show G m * R n m k + (1 + (-1) * G m) * R 0 m k = R 0 m k
      rw [g]
      linarith
    · intro z0
      obtain ⟨g, N, hN⟩ := z0
      have v : ∀ n : ℕ, blend G (R n) (R 0) m k = R n m k := by
        intro n
        show G m * R n m k + (1 + (-1) * G m) * R 0 m k = R n m k
        rw [g]
        linarith
      have st : ∀ i : ℕ, N ≤ i → R (i + 1) m k ≤ R i m k + halves i ∧
          R i m k ≤ R (i + 1) m k + halves i :=
        fun i hi => gap_step (halves_pos i).le (hN i hi) k
      have s1 : ∀ i : ℕ, N ≤ i → blend G (R (i + 1)) (R 0) m k ≤
          blend G (R i) (R 0) m k + halves i := by
        intro i hi
        rw [v (i + 1), v i]
        exact (st i hi).1
      have s2 : ∀ i : ℕ, N ≤ i → blend G (R i) (R 0) m k ≤
          blend G (R (i + 1)) (R 0) m k + halves i := by
        intro i hi
        rw [v (i + 1), v i]
        exact (st i hi).2
      exact fast_limit (x := fun n : ℕ => blend G (R n) (R 0) m k) (N := N) s1 s2
  have lim2 : ∀ m : M, ∃ g : K → ℝ, ∀ k : K,
      Filter.Tendsto (fun n : ℕ => blend G (R n) (R 0) m k) Filter.atTop (nhds (g k)) :=
    fun m => selection (r := fun (k : K) (v : ℝ) =>
      Filter.Tendsto (fun n : ℕ => blend G (R n) (R 0) m k) Filter.atTop (nhds v)) (lim m)
  obtain ⟨l, hl⟩ := selection lim2
  have bd : ∀ (k : K) (n : ℕ) (m : M),
      0 ≤ blend G (R n) (R 0) m k ∧ blend G (R n) (R 0) m k ≤ 1 :=
    fun k n m => ⟨(hT n).1.1 m k, rule_le_one (hT n).1 m k⟩
  refine ⟨l, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro m k
    exact tends_ge (hl m k) (fun n => (hT n).1.1 m k)
  · intro m
    have a : Filter.Tendsto (fun n : ℕ => ∑ k, blend G (R n) (R 0) m k) Filter.atTop
        (nhds (∑ k, l m k)) :=
      tends_sum (f := fun n k => blend G (R n) (R 0) m k) (a := fun k => l m k)
        (fun k => hl m k)
    have b : Filter.Tendsto (fun n : ℕ => ∑ k, blend G (R n) (R 0) m k) Filter.atTop
        (nhds 1) := tends_eventual ⟨0, fun n _ => (hT n).1.2 m⟩
    exact tendsto_nhds_unique a b
  · intro k
    exact hL.2 (fun n m => blend G (R n) (R 0) m k) (fun m => l m k) (fun n => (hT n).2 k)
      (bd k) (fun m => hl m k)
  · refine funext (fun h => funext (fun k => ?_))
    have a : Filter.Tendsto (fun n : ℕ => E h (fun m => blend G (R n) (R 0) m k))
        Filter.atTop (nhds (E h (fun m => l m k))) :=
      hB h (fun n m => blend G (R n) (R 0) m k) (fun m => l m k) (fun n => (hT n).2 k)
        (bd k) (fun m => hl m k)
    have e : ∀ n : ℕ, E h (fun m => blend G (R n) (R 0) m k) = garble E (R n) h k :=
      fun n => blend_exp hF (hE h) fG G0 (wG h) (hR n).1 (hR 0).1 k
    have b : Filter.Tendsto (fun n : ℕ => E h (fun m => blend G (R n) (R 0) m k))
        Filter.atTop (nhds (L h k)) := by
      refine tends_of ?_ ?_
      · intro r r0
        obtain ⟨N0, hN⟩ := halves_small (by linarith : 0 < r / 2)
        refine ⟨N0, fun n hn => ?_⟩
        show L h k - r < E h (fun m => blend G (R n) (R 0) m k)
        rw [e n]
        have q := (hR n).2 h k
        have z := hN n hn
        linarith [q.1]
      · intro r r0
        obtain ⟨N0, hN⟩ := halves_small (by linarith : 0 < r / 2)
        refine ⟨N0, fun n hn => ?_⟩
        show E h (fun m => blend G (R n) (R 0) m k) < L h k + r
        rw [e n]
        have q := (hR n).2 h k
        have z := hN n hn
        linarith [q.2]
    exact tendsto_nhds_unique a b

/- ### Compactness and attained optima -/

/-- G collects the plan probabilities of some rule in F, state by state. -/
def Attain [Fintype K] (F : (M → ℝ) → Prop) (E : H → (M → ℝ) → ℝ) (G : H → K → ℝ) : Prop :=
  ∃ R : M → K → ℝ, GRule F R ∧ garble E R = G

theorem attain_compact [Fintype H] [Fintype K] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hL : IsSigma F) (hE : ∀ h, IsExp F (E h))
    (hB : ∀ h, IsSeqCont F (E h)) :
    IsCompact (setOf (fun G : H → K → ℝ => Attain F E G)) := by
  have sub : ∀ G : H → K → ℝ, Attain F E G → IsRule G := by
    intro G hG
    obtain ⟨R, hR, e⟩ := hG
    rw [← e]
    exact garble_rule hF hE hR
  have cl : IsClosed (setOf (fun G : H → K → ℝ => Attain F E G)) := by
    apply isClosed_of_closure_subset
    intro G hG
    show Attain F E G
    refine kernel_limit hF hL hE hB ?_
    intro r r0
    have hc : Continuous (fun Z : H → K → ℝ =>
        ∑ h : H, ∑ k : K, (Z h k - G h k) * (Z h k - G h k)) := by
      refine sum_cont (f := fun (h : H) (Z : H → K → ℝ) =>
        ∑ k : K, (Z h k - G h k) * (Z h k - G h k)) (fun h => ?_)
      refine sum_cont (f := fun (k : K) (Z : H → K → ℝ) =>
        (Z h k - G h k) * (Z h k - G h k)) (fun k => ?_)
      have c : Continuous (fun Z : H → K → ℝ => Z h k - G h k) :=
        (coord_cont h k).sub continuous_const
      exact c.mul c
    have ho : IsOpen (setOf (fun Z : H → K → ℝ =>
        ∑ h : H, ∑ k : K, (Z h k - G h k) * (Z h k - G h k) < r * r)) :=
      isOpen_lt hc continuous_const
    have hz : ∑ h : H, ∑ k : K, (G h k - G h k) * (G h k - G h k) < r * r := by
      have z : ∑ h : H, ∑ k : K, (G h k - G h k) * (G h k - G h k) = 0 :=
        Finset.sum_eq_zero (fun h _ => Finset.sum_eq_zero (fun k _ => by
          rw [sub_self, mul_zero]))
      rw [z]
      exact mul_pos r0 r0
    obtain ⟨G2, hA, hB2⟩ := mem_closure_iff.mp hG _ ho hz
    have hA1 : ∑ h : H, ∑ k : K, (G2 h k - G h k) * (G2 h k - G h k) < r * r := hA
    have hA2 : Attain F E G2 := hB2
    obtain ⟨R, hR, e⟩ := hA2
    refine ⟨R, hR, fun h k => ?_⟩
    have b1 : (G2 h k - G h k) * (G2 h k - G h k) ≤
        ∑ j : K, (G2 h j - G h j) * (G2 h j - G h j) :=
      Finset.single_le_sum (f := fun j : K => (G2 h j - G h j) * (G2 h j - G h j))
        (fun j _ => mul_self_nonneg (G2 h j - G h j)) (Finset.mem_univ k)
    have b2 : ∑ j : K, (G2 h j - G h j) * (G2 h j - G h j) ≤
        ∑ a : H, ∑ j : K, (G2 a j - G a j) * (G2 a j - G a j) :=
      Finset.single_le_sum
        (f := fun a : H => ∑ j : K, (G2 a j - G a j) * (G2 a j - G a j))
        (fun a _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (G2 a j - G a j)))
        (Finset.mem_univ h)
    rw [e]
    constructor
    · refine le_by (fun c1 => ?_)
      have c3 := mul_pos (by linarith : 0 < G h k - G2 h k - r)
        (by linarith : 0 < G h k - G2 h k + r)
      linarith
    · refine le_by (fun c1 => ?_)
      have c3 := mul_pos (by linarith : 0 < G2 h k - G h k - r)
        (by linarith : 0 < G2 h k - G h k + r)
      linarith
  exact IsCompact.of_isClosed_subset (rules_compact (M := H) (K := K)) cl
    (fun G hG => sub G hG)

/-- Success depends on a rule only through its plan probabilities. -/
theorem gwin_inc [Fintype K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ} (hF : IsObs F)
    (hE : ∀ h, IsExp F (E h)) (hit : K → H → ℝ) {R : M → K → ℝ}
    (hR : ∀ k, F (fun m => R m k)) (h : H) :
    gwin E hit R h = inc hit (garble E R) h h := by
  have h1 : (fun m => inc hit R m h) = (fun m => ∑ k, hit k h * R m k) := by
    refine funext (fun m => ?_)
    show ∑ k, R m k * hit k h = ∑ k, hit k h * R m k
    exact Finset.sum_congr rfl (fun k _ => mul_comm (R m k) (hit k h))
  have h2 : E h (fun m => ∑ k, hit k h * R m k) = ∑ k, E h (fun m => hit k h * R m k) :=
    exp_sum hF (hE h) Finset.univ (fun (k : K) (m : M) => hit k h * R m k)
      (fun k => obs_scale hF (hit k h) (hR k))
  have h3 : ∀ k, E h (fun m => hit k h * R m k) = garble E R h k * hit k h := by
    intro k
    have h4 : E h (fun m => hit k h * R m k) = hit k h * E h (fun m => R m k) :=
      (hE h).2.2.1 (hit k h) (fun m => R m k) (hR k)
    rw [h4]
    exact mul_comm (hit k h) (E h (fun m => R m k))
  show E h (fun m => inc hit R m h) = ∑ k, garble E R h k * hit k h
  rw [h1, h2]
  exact Finset.sum_congr rfl (fun k _ => h3 k)

theorem gwin_bounds [Fintype K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ} (hF : IsObs F)
    (hE : ∀ h, IsExp F (E h)) {hit : K → H → ℝ} (h0 : ∀ k h, 0 ≤ hit k h)
    (h1 : ∀ k h, hit k h ≤ 1) {R : M → K → ℝ} (hR : GRule F R) (h : H) :
    0 ≤ gwin E hit R h ∧ gwin E hit R h ≤ 1 := by
  rw [gwin_inc hF hE hit hR.2 h]
  exact inc_bounds (garble_rule hF hE hR) h0 h1 h h

theorem inc_cont [Fintype K] (hit : K → H → ℝ) (h : H) :
    Continuous (fun G : H → K → ℝ => inc hit G h h) := by
  show Continuous (fun G : H → K → ℝ => ∑ k, G h k * hit k h)
  exact sum_cont (f := fun (k : K) (G : H → K → ℝ) => G h k * hit k h)
    (fun k => (coord_cont h k).mul continuous_const)

/-- The standalone minimax value is attained on every observation space of this kind. -/
theorem general_value [Fintype H] [Fintype K] [DecidableEq K] {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ}
    (hF : IsObs F) (hL : IsSigma F) (hE : ∀ h, IsExp F (E h))
    (hB : ∀ h, IsSeqCont F (E h)) {hit : K → H → ℝ} (h0 : ∀ k h, 0 ≤ hit k h)
    (h1 : ∀ k h, hit k h ≤ 1) (g : H) (a : K) : ∃ v : ℝ, GValue F E hit v := by
  have cp := attain_compact (K := K) hF hL hE hB
  have cl : IsClosed (setOf (fun z : ℝ × (H → K → ℝ) =>
      ∀ h, 1 - z.1 ≤ inc hit z.2 h h)) := by
    refine closed_all (fun h => ?_)
    have c1 : Continuous (fun z : ℝ × (H → K → ℝ) => 1 - z.1) :=
      continuous_const.sub continuous_fst
    have c2 : Continuous (fun z : ℝ × (H → K → ℝ) => inc hit z.2 h h) :=
      (inc_cont hit h).comp continuous_snd
    exact isClosed_le c1 c2
  have hR0 : GRule F (pointRule (fun _ : M => a)) :=
    ⟨pointRule_rule _, fun k => hF.1 (if k = a then 1 else 0)⟩
  have a0 : Attain F E (garble E (pointRule (fun _ : M => a))) := ⟨_, hR0, rfl⟩
  have s0 : ∀ h, 1 - (1 : ℝ) ≤ inc hit (garble E (pointRule (fun _ : M => a))) h h := by
    intro h
    have b := (inc_bounds (garble_rule hF hE hR0) h0 h1 h h).1
    linarith
  obtain ⟨r, G, ⟨r0, r1, hG, hC⟩, mn⟩ := least cp cl
    ⟨1, garble E (pointRule (fun _ : M => a)), zero_le_one, le_refl 1, a0, s0⟩
  have hG2 : Attain F E G := hG
  obtain ⟨R, hR, e⟩ := hG2
  have k1 : ∀ h, 1 - r ≤ inc hit G h h := hC
  refine ⟨1 - r, ⟨R, hR, fun h => ?_⟩, ?_⟩
  · rw [gwin_inc hF hE hit hR.2 h, e]
    exact k1 h
  · intro S u hS hu
    by_cases k : u ≤ 0
    · linarith
    · have u0 : 0 < u := not_le.mp k
      have b := (gwin_bounds hF hE h0 h1 hS g).2
      have b2 := hu g
      have a2 : Attain F E (garble E S) := ⟨S, hS, rfl⟩
      have c1 : ∀ h, 1 - (1 - u) ≤ inc hit (garble E S) h h := by
        intro h
        have q := hu h
        rw [gwin_inc hF hE hit hS.2 h] at q
        linarith
      have m1 := mn (1 - u) (garble E S) (by linarith) (by linarith) a2 c1
      linarith

/-- The least separate purchase probability is attained whenever some pair of rules
    satisfies the constraints. -/
theorem general_rate [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hL : IsSigma F) (hE : ∀ h, IsExp F (E h))
    (hB : ∀ h, IsSeqCont F (E h)) {x y t : ℝ}
    (ne : ∃ (U : M → H → ℝ) (V : M → Bit H → ℝ) (q : ℝ), GRule F U ∧ GRule F V ∧
      (∀ h, x ≤ gwin E freeHit U h) ∧ (∀ h, y ≤ gwin E bitHit V h) ∧
      GFeasible E t q U V) : ∃ s : ℝ, GSeparate F E x y t s := by
  have cp : IsCompact (setOf (fun p : (H → H → ℝ) × (H → Bit H → ℝ) =>
      Attain F E p.1 ∧ Attain F E p.2)) :=
    (attain_compact (K := H) hF hL hE hB).prod (attain_compact (K := Bit H) hF hL hE hB)
  have c1 : ∀ h, Continuous (fun z : ℝ × ((H → H → ℝ) × (H → Bit H → ℝ)) =>
      inc freeHit z.2.1 h h) :=
    fun h => (inc_cont freeHit h).comp (continuous_fst.comp continuous_snd)
  have c2 : ∀ h, Continuous (fun z : ℝ × ((H → H → ℝ) × (H → Bit H → ℝ)) =>
      inc bitHit z.2.2 h h) :=
    fun h => (inc_cont bitHit h).comp (continuous_snd.comp continuous_snd)
  have c3 : ∀ h, Continuous (fun z : ℝ × ((H → H → ℝ) × (H → Bit H → ℝ)) =>
      (1 - z.1) * inc freeHit z.2.1 h h + z.1 * inc bitHit z.2.2 h h) :=
    by
      intro h
      have u1 : Continuous (fun z : ℝ × ((H → H → ℝ) × (H → Bit H → ℝ)) => 1 - z.1) :=
        continuous_const.sub continuous_fst
      have u2 : Continuous (fun z : ℝ × ((H → H → ℝ) × (H → Bit H → ℝ)) => z.1) :=
        continuous_fst
      exact (u1.mul (c1 h)).add (u2.mul (c2 h))
  have k1 : IsClosed (setOf (fun z : ℝ × ((H → H → ℝ) × (H → Bit H → ℝ)) =>
      ∀ h, x ≤ inc freeHit z.2.1 h h)) :=
    closed_all (fun h => isClosed_le continuous_const (c1 h))
  have k2 : IsClosed (setOf (fun z : ℝ × ((H → H → ℝ) × (H → Bit H → ℝ)) =>
      ∀ h, y ≤ inc bitHit z.2.2 h h)) :=
    closed_all (fun h => isClosed_le continuous_const (c2 h))
  have k3 : IsClosed (setOf (fun z : ℝ × ((H → H → ℝ) × (H → Bit H → ℝ)) =>
      ∀ h, t ≤ (1 - z.1) * inc freeHit z.2.1 h h + z.1 * inc bitHit z.2.2 h h)) :=
    closed_all (fun h => isClosed_le continuous_const (c3 h))
  have cl : IsClosed (setOf (fun z : ℝ × ((H → H → ℝ) × (H → Bit H → ℝ)) =>
      (∀ h, x ≤ inc freeHit z.2.1 h h) ∧ (∀ h, y ≤ inc bitHit z.2.2 h h) ∧
      ∀ h, t ≤ (1 - z.1) * inc freeHit z.2.1 h h + z.1 * inc bitHit z.2.2 h h)) :=
    k1.inter (k2.inter k3)
  have carry : ∀ (U : M → H → ℝ) (V : M → Bit H → ℝ) (q : ℝ), GRule F U → GRule F V →
      (∀ h, x ≤ gwin E freeHit U h) → (∀ h, y ≤ gwin E bitHit V h) →
      (∀ h, t ≤ (1 - q) * gwin E freeHit U h + q * gwin E bitHit V h) →
      (∀ h, x ≤ inc freeHit (garble E U) h h) ∧ (∀ h, y ≤ inc bitHit (garble E V) h h) ∧
      ∀ h, t ≤ (1 - q) * inc freeHit (garble E U) h h +
        q * inc bitHit (garble E V) h h := by
    intro U V q hU hV a b c
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [← gwin_inc hF hE freeHit hU.2 h]
      exact a h
    · rw [← gwin_inc hF hE bitHit hV.2 h]
      exact b h
    · rw [← gwin_inc hF hE freeHit hU.2 h, ← gwin_inc hF hE bitHit hV.2 h]
      exact c h
  obtain ⟨U, V, q, hU, hV, ux, vy, q0, q1, f⟩ := ne
  have a0 : Attain F E (garble E U) ∧ Attain F E (garble E V) :=
    ⟨⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩⟩
  obtain ⟨s, G, ⟨s0, s1, hG, hC⟩, mn⟩ := least cp cl
    ⟨q, (garble E U, garble E V), q0, q1, a0, carry U V q hU hV ux vy f⟩
  have hG2 : Attain F E G.1 ∧ Attain F E G.2 := hG
  obtain ⟨⟨U1, hU1, eU⟩, ⟨V1, hV1, eV⟩⟩ := hG2
  have k : (∀ h, x ≤ inc freeHit G.1 h h) ∧ (∀ h, y ≤ inc bitHit G.2 h h) ∧
      ∀ h, t ≤ (1 - s) * inc freeHit G.1 h h + s * inc bitHit G.2 h h := hC
  refine ⟨s, ⟨U1, V1, hU1, hV1, fun h => ?_, fun h => ?_, s0, s1, fun h => ?_⟩, ?_⟩
  · rw [gwin_inc hF hE freeHit hU1.2 h, eU]
    exact k.1 h
  · rw [gwin_inc hF hE bitHit hV1.2 h, eV]
    exact k.2.1 h
  · rw [gwin_inc hF hE freeHit hU1.2 h, gwin_inc hF hE bitHit hV1.2 h, eU, eV]
    exact k.2.2 h
  · intro U2 V2 p hU2 hV2 a b c
    have a2 : Attain F E (garble E U2) ∧ Attain F E (garble E V2) :=
      ⟨⟨U2, hU2, rfl⟩, ⟨V2, hV2, rfl⟩⟩
    exact mn p (garble E U2, garble E V2) c.1 c.2.1 a2 (carry U2 V2 p hU2 hV2 a b c.2.2)

/-- Both least purchase probabilities are attained at every target t ≤ y. -/
theorem general_rates [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hL : IsSigma F) (hE : ∀ h, IsExp F (E h))
    (hB : ∀ h, IsSeqCont F (E h)) {x y t : ℝ} (hx : GValue F E freeHit x)
    (hy : GValue F E bitHit y) (ty : t ≤ y) :
    (∃ j : ℝ, GJoint F E t j) ∧ ∃ s : ℝ, GSeparate F E x y t s := by
  obtain ⟨⟨U, hU, ux⟩, _⟩ := hx
  obtain ⟨⟨V, hV, vy⟩, _⟩ := hy
  have f : GFeasible E t 1 U V := by
    refine ⟨zero_le_one, le_refl 1, fun h => ?_⟩
    have a := vy h
    show t ≤ (1 - 1) * gwin E freeHit U h + 1 * gwin E bitHit V h
    linarith
  have fn : ∀ W : M → H → ℝ, GRule F W → ∀ h, 0 ≤ gwin E freeHit W h :=
    fun W hW h => (gwin_bounds hF hE freeHit_nonneg freeHit_le_one hW h).1
  have bn : ∀ W : M → Bit H → ℝ, GRule F W → ∀ h, 0 ≤ gwin E bitHit W h :=
    fun W hW h => (gwin_bounds hF hE bitHit_nonneg bitHit_le_one hW h).1
  constructor
  · obtain ⟨s, hs⟩ := general_rate hF hL hE hB (x := 0) (y := 0) (t := t)
      ⟨U, V, 1, hU, hV, fn U hU, bn V hV, f⟩
    obtain ⟨⟨U1, V1, hU1, hV1, _, _, f1⟩, mn⟩ := hs
    exact ⟨s, ⟨U1, V1, hU1, hV1, f1⟩, fun U2 V2 q hU2 hV2 f2 =>
      mn U2 V2 q hU2 hV2 (fn U2 hU2) (bn V2 hV2) f2⟩
  · exact general_rate hF hL hE hB ⟨U, V, 1, hU, hV, ux, vy, f⟩

/- ### Distances between arbitrary free laws -/

/-- d is the exact distance between two expectations, the least bound over all tests. -/
def GDist (F : (M → ℝ) → Prop) (p q : (M → ℝ) → ℝ) (d : ℝ) : Prop :=
  Near F p q d ∧ ∀ c : ℝ, Near F p q c → d ≤ c

/-- d is the least worst-case distance over fixed-point-free relabellings. -/
def GPermDist (F : (M → ℝ) → Prop) (E : H → (M → ℝ) → ℝ) (d : ℝ) : Prop :=
  (∃ π : Equiv.Perm H, (∀ h, π h ≠ h) ∧ ∀ h, Near F (E h) (E (π h)) d) ∧
  ∀ (π : Equiv.Perm H) (c : ℝ), (∀ h, π h ≠ h) →
    (∀ h, Near F (E h) (E (π h)) c) → d ≤ c

/-- D is the largest distance between two free laws, attained by some pair of labels. -/
def GDiameter (F : (M → ℝ) → Prop) (E : H → (M → ℝ) → ℝ) (D : ℝ) : Prop :=
  (∀ a b, Near F (E a) (E b) D) ∧ ∃ a b, GDist F (E a) (E b) D

theorem near_mono {F : (M → ℝ) → Prop} {p q : (M → ℝ) → ℝ} {c d : ℝ} (h : Near F p q c)
    (k : c ≤ d) : Near F p q d :=
  fun f hf fb => le_trans (h f hf fb) k

theorem dist_exists {F : (M → ℝ) → Prop} {p q : (M → ℝ) → ℝ} (hF : IsObs F)
    (hp : IsExp F p) (hq : IsExp F q) : ∃ d : ℝ, GDist F p q d := by
  obtain ⟨d, d1, d2⟩ := lub_exists
    (fun v => ∃ f : M → ℝ, F f ∧ (∀ m, 0 ≤ f m ∧ f m ≤ 1) ∧ v = p f - q f)
    (p (fun _ => 0) - q (fun _ => 0)) 1
    ⟨fun _ => 0, hF.1 0, fun _ => ⟨le_refl _, zero_le_one⟩, rfl⟩ (by
      intro v hv
      obtain ⟨f, hf, fb, e⟩ := hv
      have a := exp_le_one hF hp hf (fun m => (fb m).2)
      have b := exp_nonneg hF hq hf (fun m => (fb m).1)
      rw [e]
      linarith)
  refine ⟨d, fun f hf fb => d1 (p f - q f) ⟨f, hf, fb, rfl⟩, fun c hc => ?_⟩
  apply d2
  intro v hv
  obtain ⟨f, hf, fb, e⟩ := hv
  rw [e]
  exact hc f hf fb

theorem worst_exists [Fintype H] (g : H) {F : (M → ℝ) → Prop} {E : H → (M → ℝ) → ℝ}
    (hF : IsObs F) (hE : ∀ h, IsExp F (E h)) (f : H → H) :
    ∃ w : ℝ, (∀ h, Near F (E h) (E (f h)) w) ∧
      ∀ c : ℝ, (∀ h, Near F (E h) (E (f h)) c) → w ≤ c := by
  have h1 : ∀ h, ∃ d : ℝ, GDist F (E h) (E (f h)) d :=
    fun h => dist_exists hF (hE h) (hE (f h))
  obtain ⟨d, hd⟩ := selection h1
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ d ⟨g, Finset.mem_univ g⟩
  exact ⟨d a, fun h => near_mono (hd h).1 (ha h (Finset.mem_univ h)),
    fun c hc => (hd a).2 c (hc a)⟩

/-- The permutation distance and the diameter exist for arbitrary free laws. -/
theorem general_distances [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hE : ∀ h, IsExp F (E h))
    (hc : 2 ≤ Fintype.card H) :
    (∃ d : ℝ, GPermDist F E d) ∧ ∃ D : ℝ, GDiameter F E D := by
  obtain ⟨π0, hπ0⟩ := exists_derangement hc
  have hn : Nonempty H := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨g⟩ := hn
  constructor
  · have pick : ∀ f : H → H, ∃ π : Equiv.Perm H, (∀ h, π h ≠ h) ∧
        ∀ ρ : Equiv.Perm H, (∀ h, ρ h ≠ h) → (∀ h, ρ h = f h) → ∀ h, π h = ρ h := by
      intro f
      by_cases k : ∃ ρ : Equiv.Perm H, (∀ h, ρ h ≠ h) ∧ ∀ h, ρ h = f h
      · obtain ⟨π1, a, b⟩ := k
        exact ⟨π1, a, fun ρ _ c h => (b h).trans (c h).symm⟩
      · exact ⟨π0, hπ0, fun ρ a b => (k ⟨ρ, a, b⟩).elim⟩
    obtain ⟨σ, hσ⟩ := selection pick
    have s1 : ∀ (f : H → H) (h : H), σ f h ≠ h := fun f => (hσ f).1
    have s2 : ∀ (f : H → H) (ρ : Equiv.Perm H), (∀ h, ρ h ≠ h) → (∀ h, ρ h = f h) →
        ∀ h, σ f h = ρ h := fun f => (hσ f).2
    have worst : ∀ f : H → H, ∃ w : ℝ, (∀ h, Near F (E h) (E (σ f h)) w) ∧
        ∀ c : ℝ, (∀ h, Near F (E h) (E (σ f h)) c) → w ≤ c :=
      fun f => worst_exists g hF hE (fun h => σ f h)
    obtain ⟨w, hw⟩ := selection worst
    have w1 : ∀ (f : H → H) (h : H), Near F (E h) (E (σ f h)) (w f) := fun f => (hw f).1
    have w2 : ∀ (f : H → H) (c : ℝ), (∀ h, Near F (E h) (E (σ f h)) c) → w f ≤ c :=
      fun f => (hw f).2
    obtain ⟨f0, _, hf⟩ := Finset.exists_min_image Finset.univ w
      ⟨fun h => h, Finset.mem_univ _⟩
    refine ⟨w f0, ⟨σ f0, s1 f0, w1 f0⟩, ?_⟩
    intro π c a b
    obtain ⟨f1, hf1⟩ : ∃ f1 : H → H, ∀ h, π h = f1 h := ⟨fun h => π h, fun h => rfl⟩
    have e := s2 f1 π a hf1
    have q0 : ∀ h, Near F (E h) (E (σ f1 h)) c := by
      intro h
      rw [e h]
      exact b h
    exact le_trans (hf f1 (Finset.mem_univ f1)) (w2 f1 c q0)
  · have dd : ∀ p : H × H, ∃ d : ℝ, GDist F (E p.1) (E p.2) d :=
      fun p => dist_exists hF (hE p.1) (hE p.2)
    obtain ⟨δ, hδ⟩ := selection dd
    obtain ⟨p0, _, hp⟩ := Finset.exists_max_image Finset.univ δ
      ⟨(g, g), Finset.mem_univ _⟩
    exact ⟨δ p0, fun a b => near_mono (hδ (a, b)).1 (hp (a, b) (Finset.mem_univ _)),
      p0.1, p0.2, hδ p0⟩

/-- On a finite observation space this is the permutation distance defined earlier. -/
theorem fin_perm_dist [Fintype M] {P : H → M → ℝ} (hP : IsRule P) {d : ℝ} :
    GPermDist (AllObs (M := M)) (finExp P) d ↔ IsPermDist P d := by
  constructor
  · intro h
    obtain ⟨⟨π, a, b⟩, c⟩ := h
    exact ⟨⟨π, a, fun h => (fin_near hP).mp (b h)⟩,
      fun ρ v p q => c ρ v p (fun h => (fin_near hP).mpr (q h))⟩
  · intro h
    obtain ⟨⟨π, a, b⟩, c⟩ := h
    exact ⟨⟨π, a, fun h => (fin_near hP).mpr (b h)⟩,
      fun ρ v p q => c ρ v p (fun h => (fin_near hP).mp (q h))⟩

/- ### The price bound with no attainment hypothesis -/

/-- End-to-end statement on every observation space whose class F is closed under
    comparisons and bounded limits and whose state expectations satisfy bounded
    convergence. Both standalone values exist. At every target x < t ≤ y both purchase
    probabilities and both distances between free laws exist and satisfy the ordering and
    variation bounds. -/
theorem general_price_bound [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hL : IsSigma F) (hE : ∀ h, IsExp F (E h))
    (hB : ∀ h, IsSeqCont F (E h)) (hn : Nonempty H) :
    ∃ x y : ℝ, GValue F E freeHit x ∧ GValue F E bitHit y ∧ ∀ t : ℝ, x < t → t ≤ y →
      ∃ j s d D : ℝ, GJoint F E t j ∧ GSeparate F E x y t s ∧ GPermDist F E d ∧
        GDiameter F E D ∧ d ≤ D ∧ 0 < j ∧ j ≤ s ∧ s - j < 1 ∧
        (d < t → s / j ≤ t / (t - d) ∧ s - j ≤ d / t) ∧
        (D < t → s / j ≤ t / (t - D) ∧ s - j ≤ D / t) := by
  obtain ⟨g⟩ := hn
  obtain ⟨x, hx⟩ := general_value (K := H) hF hL hE hB (hit := freeHit) freeHit_nonneg
    freeHit_le_one g g
  obtain ⟨y, hy⟩ := general_value (K := Bit H) hF hL hE hB (hit := bitHit) bitHit_nonneg
    bitHit_le_one g (pairBit g g)
  refine ⟨x, y, hx, hy, fun t xt ty => ?_⟩
  obtain ⟨⟨j, hj⟩, ⟨s, hs⟩⟩ := general_rates hF hL hE hB hx hy ty
  have hc : 2 ≤ Fintype.card H := by
    obtain ⟨R, _, hR, vx, vy, _⟩ := finite_model hF hE hx hy hj hs
    exact two_labels hR vx vy (lt_of_lt_of_le xt ty)
  obtain ⟨⟨d, hd⟩, ⟨D, hD⟩⟩ := general_distances hF hE hc
  obtain ⟨o1, o2, o3⟩ := general_order hF hE hx hy xt hj hs
  obtain ⟨π, p1, p2⟩ := hd.1
  have dD : d ≤ D := hd.2 π D p1 (fun h => hD.1 h (π h))
  refine ⟨j, s, d, D, hj, hs, hd, hD, dD, o1, o2, o3, fun dt => ?_, fun Dt => ?_⟩
  · exact (general_bound hF hE hx hy xt ty hj hs π p1 p2 dt).2
  · exact (general_diameter hF hE hx hy xt ty hj hs hD.1 Dt).2

/-- The same end-to-end statement when the assisted rule is a randomized list of two
    distinct labels. A target above the unassisted value forces two labels, so distinct
    pairs exist, and the assisted value and both purchase probabilities agree with those
    of unrestricted bits. -/
theorem general_pair_price_bound [Fintype H] [DecidableEq H] {F : (M → ℝ) → Prop}
    {E : H → (M → ℝ) → ℝ} (hF : IsObs F) (hL : IsSigma F) (hE : ∀ h, IsExp F (E h))
    (hB : ∀ h, IsSeqCont F (E h)) (hn : Nonempty H) :
    ∃ x y : ℝ, GValue F E freeHit x ∧ GValue F E bitHit y ∧ ∀ t : ℝ, x < t → t ≤ y →
      GPairValue F E y ∧ ∃ j s d D : ℝ, GPairJoint F E t j ∧ GPairSeparate F E x y t s ∧
        GPermDist F E d ∧ GDiameter F E D ∧ d ≤ D ∧ 0 < j ∧ j ≤ s ∧ s - j < 1 ∧
        (d < t → s / j ≤ t / (t - d) ∧ s - j ≤ d / t) ∧
        (D < t → s / j ≤ t / (t - D) ∧ s - j ≤ D / t) := by
  obtain ⟨x, y, hx, hy, hb⟩ := general_price_bound hF hL hE hB hn
  refine ⟨x, y, hx, hy, fun t xt ty => ?_⟩
  obtain ⟨j, s, d, D, hj, hs, rest⟩ := hb t xt ty
  have hc : 2 ≤ Fintype.card H := by
    obtain ⟨R, _, hR, vx, vy, _⟩ := finite_model hF hE hx hy hj hs
    exact two_labels hR vx vy (lt_of_lt_of_le xt ty)
  exact ⟨(general_pair_value hF hE hc).1.mp hy, j, s, d, D,
    (general_pair_joint hF hE hc).mp hj, (general_pair_separate hF hE hc).mp hs, rest⟩

/- The closure hypotheses hold for finite observations. -/

theorem all_sigma : IsSigma (AllObs (M := M)) :=
  ⟨fun _ _ _ _ => True.intro, fun _ _ _ _ _ => True.intro⟩

theorem fin_seq [Fintype M] (P : H → M → ℝ) (h : H) :
    IsSeqCont (AllObs (M := M)) (finExp P h) := by
  intro f g _ _ hg
  show Filter.Tendsto (fun n : ℕ => ∑ m, P h m * f n m) Filter.atTop
    (nhds (∑ m, P h m * g m))
  exact tends_sum (f := fun n m => P h m * f n m) (a := fun m => P h m * g m)
    (fun m => (hg m).const_mul (P h m))

end PriceCeiling

/- Extension: bounded measurable functions on a measurable space, described by their lower
   level sets, are closed under comparison indicators. No indexed prior theorem is used. -/
namespace PriceCeiling

variable {M : Type}

/- Local forms of the set builder and of its measurability criterion, whose library names
   are changing. -/

/-- The set of points satisfying p. -/
noncomputable abbrev setOf (p : M → Prop) : Set M := Set.ofPred p

theorem measurableSet_setOf [MeasurableSpace M] {p : M → Prop} :
    MeasurableSet (setOf p) ↔ Measurable p :=
  measurableSet_setOfPred

/-- Bounded real functions all of whose lower level sets are measurable. -/
def BMeas [MeasurableSpace M] (f : M → ℝ) : Prop :=
  (∃ B : ℝ, ∀ m, -B ≤ f m ∧ f m ≤ B) ∧
  ∀ c : ℝ, MeasurableSet (setOf (fun m => f m ≤ c))

theorem rat_countable : Countable Rat := by
  first
    | exact inferInstance
    | exact Function.Injective.countable (f := fun q : Rat => (q.num, q.den))
        (fun a b k => Rat.ext (congrArg Prod.fst k) (congrArg Prod.snd k))

/-- Measurability of an event passes along a pointwise equivalence. -/
theorem meas_of_iff [MeasurableSpace M] {p q : M → Prop} (h : ∀ m, p m ↔ q m)
    (hq : Measurable q) : MeasurableSet (setOf p) := by
  have e : p = q := funext (fun m => propext (h m))
  have k := congrArg (fun r : M → Prop => MeasurableSet (setOf r)) e
  exact Eq.mpr k (measurableSet_setOf.mpr hq)

/-- The event that one function is at most another is measurable, by separating the two
    values with a rational number. -/
theorem compare_measurable [MeasurableSpace M] {f g : M → ℝ}
    (hf : ∀ c : ℝ, MeasurableSet (setOf (fun m => f m ≤ c)))
    (hg : ∀ c : ℝ, MeasurableSet (setOf (fun m => g m ≤ c))) :
    MeasurableSet (setOf (fun m => f m ≤ g m)) := by
  have hc : Countable Rat := rat_countable
  have h0 : ∀ q : Rat, Measurable (fun m => g m ≤ (q : ℝ) → f m ≤ (q : ℝ)) :=
    fun q => Measurable.imp (measurableSet_setOf.mp (hg (q : ℝ)))
      (measurableSet_setOf.mp (hf (q : ℝ)))
  have h : Measurable (fun m => ∀ q : Rat, g m ≤ (q : ℝ) → f m ≤ (q : ℝ)) :=
    Measurable.forall h0
  have i : ∀ m, f m ≤ g m ↔ ∀ q : Rat, g m ≤ (q : ℝ) → f m ≤ (q : ℝ) := by
    intro m
    constructor
    · intro a q b
      exact le_trans a b
    · intro a
      apply le_by
      intro b
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn b
      have z : f m ≤ (q : ℝ) := a q (le_of_lt q1)
      linarith
  exact meas_of_iff i h

/-- The indicator of a measurable event is a bounded measurable function. -/
theorem ind_bmeas [MeasurableSpace M] {p : M → Prop} (hp : MeasurableSet (setOf p)) :
    BMeas (fun m => ind (p m)) := by
  constructor
  · refine ⟨1, fun m => ?_⟩
    have b := ind_bounds (p m)
    have b1 : -1 ≤ ind (p m) := by linarith [b.1]
    exact ⟨b1, b.2⟩
  · intro c
    have h : Measurable (fun m => 1 ≤ c ∨ (0 ≤ c ∧ ¬ p m)) :=
      Measurable.or measurable_const
        (Measurable.and measurable_const (Measurable.not (measurableSet_setOf.mp hp)))
    have i : ∀ m, ind (p m) ≤ c ↔ (1 ≤ c ∨ (0 ≤ c ∧ ¬ p m)) := by
      intro m
      by_cases k : p m
      · rw [ind_true k]
        constructor
        · intro a
          exact Or.inl a
        · intro a
          rcases a with a | a
          · exact a
          · exact absurd k a.2
      · rw [ind_false k]
        constructor
        · intro a
          exact Or.inr ⟨a, k⟩
        · intro a
          rcases a with a | a
          · linarith
          · exact a.1
    exact meas_of_iff i h

/-- Comparison indicators of bounded measurable functions are bounded measurable. This is
    the first closure property required by IsSigma. -/
theorem bmeas_compare [MeasurableSpace M] {f g : M → ℝ} (hf : BMeas f) (hg : BMeas g) :
    BMeas (fun m => ind (f m ≤ g m)) :=
  ind_bmeas (p := fun m => f m ≤ g m) (compare_measurable hf.2 hg.2)

/- ### Limits of bounded measurable functions -/

theorem tends_le {f : ℕ → ℝ} {a c : ℝ} (h : Filter.Tendsto f Filter.atTop (nhds a))
    (hc : ∀ n, f n ≤ c) : a ≤ c := by
  apply le_by
  intro b
  have r0 : 0 < a - c := by linarith
  obtain ⟨N, hN⟩ := tends_low h r0
  have z := hN N (le_refl N)
  have z1 := hc N
  linarith

/-- An upper bound on a limit is a countable condition on the sequence. -/
theorem limit_level {f : ℕ → ℝ} {a : ℝ} (h : Filter.Tendsto f Filter.atTop (nhds a))
    (c : ℝ) :
    a ≤ c ↔ ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ≤ c + halves k := by
  constructor
  · intro b k
    obtain ⟨N, hN⟩ := tends_high h (halves_pos k)
    refine ⟨N, fun n hn => ?_⟩
    have z := hN n hn
    linarith
  · intro b
    apply le_by
    intro d
    have r0 : 0 < (a - c) / 2 := by linarith
    obtain ⟨k, hk⟩ := halves_small r0
    have k1 := hk k (le_refl k)
    obtain ⟨N, hN⟩ := b k
    obtain ⟨L, hL⟩ := tends_low h r0
    have z1 := hN (N + L) (Nat.le_add_right N L)
    have z2 := hL (N + L) (Nat.le_add_left L N)
    linarith

/-- Pointwise limits of measurable functions with values in [0,1] are bounded measurable. -/
theorem bmeas_limit [MeasurableSpace M] (f : ℕ → M → ℝ) (g : M → ℝ)
    (hf : ∀ n, BMeas (f n)) (h01 : ∀ n m, 0 ≤ f n m ∧ f n m ≤ 1)
    (h : ∀ m, Filter.Tendsto (fun n => f n m) Filter.atTop (nhds (g m))) : BMeas g := by
  constructor
  · refine ⟨1, fun m => ?_⟩
    have a : 0 ≤ g m := tends_ge (h m) (fun n => (h01 n m).1)
    have b : g m ≤ 1 := tends_le (h m) (fun n => (h01 n m).2)
    have a1 : -1 ≤ g m := by linarith
    exact ⟨a1, b⟩
  · intro c
    have h1 : ∀ m, g m ≤ c ↔
        ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n m ≤ c + halves k :=
      fun m => limit_level (h m) c
    have s1 : ∀ k N n : ℕ, Measurable (fun m : M => N ≤ n → f n m ≤ c + halves k) :=
      fun k N n => Measurable.imp measurable_const
        (measurableSet_setOf.mp ((hf n).2 (c + halves k)))
    have s2 : ∀ k N : ℕ,
        Measurable (fun m : M => ∀ n : ℕ, N ≤ n → f n m ≤ c + halves k) :=
      fun k N => Measurable.forall (s1 k N)
    have s3 : ∀ k : ℕ,
        Measurable (fun m : M => ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n m ≤ c + halves k) :=
      fun k => Measurable.exists (s2 k)
    have s4 : Measurable (fun m : M =>
        ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n m ≤ c + halves k) :=
      Measurable.forall s3
    exact meas_of_iff h1 s4

/-- The bounded measurable functions on any measurable space satisfy IsSigma. -/
theorem bmeas_sigma [MeasurableSpace M] : IsSigma (BMeas (M := M)) := by
  constructor
  · intro f g hf hg
    exact bmeas_compare hf hg
  · intro f g hf h01 h
    exact bmeas_limit f g hf h01 h

/- ### Constants, sums and products -/

theorem const_level [MeasurableSpace M] (a c : ℝ) :
    MeasurableSet (setOf (fun _ : M => a ≤ c)) :=
  measurableSet_setOf.mpr measurable_const

theorem lower_level [MeasurableSpace M] {f : M → ℝ}
    (hf : ∀ c : ℝ, MeasurableSet (setOf (fun m => f m ≤ c))) (a : ℝ) :
    MeasurableSet (setOf (fun m => a ≤ f m)) :=
  compare_measurable (f := fun _ : M => a) (fun r => const_level a r) hf

theorem add_level [MeasurableSpace M] {f g : M → ℝ}
    (hf : ∀ c : ℝ, MeasurableSet (setOf (fun m => f m ≤ c)))
    (hg : ∀ c : ℝ, MeasurableSet (setOf (fun m => g m ≤ c))) (c : ℝ) :
    MeasurableSet (setOf (fun m => f m + g m ≤ c)) := by
  have h1 : ∀ d : ℝ, MeasurableSet (setOf (fun m => c - g m ≤ d)) := by
    intro d
    have i : ∀ m, c - g m ≤ d ↔ c - d ≤ g m := by
      intro m
      constructor
      · intro a
        linarith
      · intro a
        linarith
    have k : MeasurableSet (setOf (fun m => c - d ≤ g m)) := lower_level hg (c - d)
    exact meas_of_iff i (measurableSet_setOf.mp k)
  have i : ∀ m, f m + g m ≤ c ↔ f m ≤ c - g m := by
    intro m
    constructor
    · intro a
      linarith
    · intro a
      linarith
  have k : MeasurableSet (setOf (fun m => f m ≤ c - g m)) := compare_measurable hf h1
  exact meas_of_iff i (measurableSet_setOf.mp k)

/-- Positive reals have positive square roots, from the inverse root lemma. -/
theorem root_exists {c : ℝ} (c0 : 0 < c) : ∃ s : ℝ, 0 < s ∧ s * s = c := by
  rcases le_total 1 c with a | a
  · obtain ⟨u, u0, hu⟩ := inv_root a
    refine ⟨c * u, mul_pos c0 u0, ?_⟩
    have e : c * u * (c * u) = c * (c * (u * u)) := by first | linarith | grind
    rw [e, hu, mul_one]
  · obtain ⟨r, hr⟩ := quot_exists 1 c0
    have r1 : 1 ≤ r := by
      apply le_by
      intro b
      have z : 0 < (1 - r) * c := mul_pos (by linarith) c0
      have z1 : (1 - r) * c = c - r * c := by first | linarith | grind
      rw [z1, hr] at z
      linarith
    obtain ⟨u, u0, hu⟩ := inv_root r1
    have e1 : c * (r * (u * u)) = r * c * (u * u) := by first | linarith | grind
    rw [hu, hr, mul_one, one_mul] at e1
    exact ⟨u, u0, e1.symm⟩

theorem square_between {s x : ℝ} (s0 : 0 ≤ s) : x * x ≤ s * s ↔ (x ≤ s ∧ -s ≤ x) := by
  constructor
  · intro a
    constructor
    · apply le_by
      intro b
      have z : 0 < (x - s) * (x + s) := mul_pos (by linarith) (by linarith)
      have e : (x - s) * (x + s) = x * x - s * s := by first | linarith | grind
      rw [e] at z
      linarith
    · apply le_by
      intro b
      have z : 0 < (-s - x) * (s - x) := mul_pos (by linarith) (by linarith)
      have e : (-s - x) * (s - x) = x * x - s * s := by first | linarith | grind
      rw [e] at z
      linarith
  · intro a
    have z : 0 ≤ (s - x) * (x + s) :=
      mul_nonneg (by linarith [a.1]) (by linarith [a.2])
    have e : (s - x) * (x + s) = s * s - x * x := by first | linarith | grind
    rw [e] at z
    linarith

theorem square_level [MeasurableSpace M] {f : M → ℝ}
    (hf : ∀ c : ℝ, MeasurableSet (setOf (fun m => f m ≤ c))) (c : ℝ) :
    MeasurableSet (setOf (fun m => f m * f m ≤ c)) := by
  by_cases k : 0 ≤ c
  · have r : ∃ s : ℝ, 0 ≤ s ∧ s * s = c := by
      by_cases a : 0 < c
      · obtain ⟨s, s0, hs⟩ := root_exists a
        exact ⟨s, le_of_lt s0, hs⟩
      · have z : c ≤ 0 := le_by a
        have z0 : c = 0 := le_antisymm z k
        exact ⟨0, le_refl 0, Eq.trans (mul_zero (0 : ℝ)) z0.symm⟩
    obtain ⟨s, s0, hs⟩ := r
    have i : ∀ m, f m * f m ≤ c ↔ (f m ≤ s ∧ -s ≤ f m) := by
      intro m
      rw [← hs]
      exact square_between s0
    have k2 : MeasurableSet (setOf (fun m => -s ≤ f m)) := lower_level hf (-s)
    have h1 : Measurable (fun m : M => f m ≤ s ∧ -s ≤ f m) :=
      Measurable.and (measurableSet_setOf.mp (hf s)) (measurableSet_setOf.mp k2)
    exact meas_of_iff i h1
  · have i : ∀ m, f m * f m ≤ c ↔ False := by
      intro m
      constructor
      · intro a
        exact k (le_trans (mul_self_nonneg (f m)) a)
      · intro a
        exact False.elim a
    exact meas_of_iff i measurable_const

/-- Products reduce to squares by comparing (f+g)^2 with f^2 + g^2 + 2c. -/
theorem mul_level [MeasurableSpace M] {f g : M → ℝ}
    (hf : ∀ c : ℝ, MeasurableSet (setOf (fun m => f m ≤ c)))
    (hg : ∀ c : ℝ, MeasurableSet (setOf (fun m => g m ≤ c))) (c : ℝ) :
    MeasurableSet (setOf (fun m => f m * g m ≤ c)) := by
  have h1 : ∀ d : ℝ,
      MeasurableSet (setOf (fun m => (f m + g m) * (f m + g m) ≤ d)) :=
    fun d => square_level (f := fun m => f m + g m) (add_level hf hg) d
  have h2 : ∀ d : ℝ, MeasurableSet (setOf (fun m => f m * f m + g m * g m ≤ d)) :=
    fun d => add_level (f := fun m => f m * f m) (g := fun m => g m * g m)
      (square_level hf) (square_level hg) d
  have h3 : ∀ d : ℝ,
      MeasurableSet (setOf (fun m => f m * f m + g m * g m + 2 * c ≤ d)) :=
    fun d => add_level (f := fun m => f m * f m + g m * g m) (g := fun _ : M => 2 * c)
      h2 (fun r => const_level (2 * c) r) d
  have i : ∀ m, f m * g m ≤ c ↔
      (f m + g m) * (f m + g m) ≤ f m * f m + g m * g m + 2 * c := by
    intro m
    have e : (f m + g m) * (f m + g m) =
        f m * f m + g m * g m + 2 * (f m * g m) := by first | linarith | grind
    constructor
    · intro a
      linarith
    · intro a
      linarith
  have k : MeasurableSet (setOf (fun m =>
      (f m + g m) * (f m + g m) ≤ f m * f m + g m * g m + 2 * c)) :=
    compare_measurable h1 h3
  exact meas_of_iff i (measurableSet_setOf.mp k)

theorem prod_bounds {a b B D : ℝ} (ha : -B ≤ a ∧ a ≤ B) (hb : -D ≤ b ∧ b ≤ D) :
    -(B * D) ≤ a * b ∧ a * b ≤ B * D := by
  have a1 : 0 ≤ B - a := by linarith [ha.2]
  have a2 : 0 ≤ B + a := by linarith [ha.1]
  have b1 : 0 ≤ D - b := by linarith [hb.2]
  have b2 : 0 ≤ D + b := by linarith [hb.1]
  have z1 := mul_nonneg a1 b1
  have z2 := mul_nonneg a2 b2
  have z3 := mul_nonneg a1 b2
  have z4 := mul_nonneg a2 b1
  have e1 : (B - a) * (D - b) + (B + a) * (D + b) = 2 * (B * D) + 2 * (a * b) := by
    first | linarith | grind
  have e2 : (B - a) * (D + b) + (B + a) * (D - b) = 2 * (B * D) - 2 * (a * b) := by
    first | linarith | grind
  constructor
  · linarith
  · linarith

theorem bmeas_const [MeasurableSpace M] (a : ℝ) : BMeas (fun _ : M => a) := by
  constructor
  · rcases le_total 0 a with h | h
    · have h1 : -a ≤ a := by linarith
      exact ⟨a, fun _ => ⟨h1, le_refl a⟩⟩
    · have h1 : -(-a) ≤ a := by linarith
      have h2 : a ≤ -a := by linarith
      exact ⟨-a, fun _ => ⟨h1, h2⟩⟩
  · intro c
    exact const_level a c

theorem bmeas_add [MeasurableSpace M] {f g : M → ℝ} (hf : BMeas f) (hg : BMeas g) :
    BMeas (fun m => f m + g m) := by
  constructor
  · obtain ⟨B, hB⟩ := hf.1
    obtain ⟨D, hD⟩ := hg.1
    refine ⟨B + D, fun m => ?_⟩
    have b1 := hB m
    have b2 := hD m
    have z1 : -(B + D) ≤ f m + g m := by linarith [b1.1, b2.1]
    have z2 : f m + g m ≤ B + D := by linarith [b1.2, b2.2]
    exact ⟨z1, z2⟩
  · intro c
    exact add_level hf.2 hg.2 c

theorem bmeas_mul [MeasurableSpace M] {f g : M → ℝ} (hf : BMeas f) (hg : BMeas g) :
    BMeas (fun m => f m * g m) := by
  constructor
  · obtain ⟨B, hB⟩ := hf.1
    obtain ⟨D, hD⟩ := hg.1
    exact ⟨B * D, fun m => prod_bounds (hB m) (hD m)⟩
  · intro c
    exact mul_level hf.2 hg.2 c

/-- The bounded measurable functions on any measurable space satisfy IsObs. -/
theorem bmeas_obs [MeasurableSpace M] : IsObs (BMeas (M := M)) := by
  constructor
  · intro c
    exact bmeas_const c
  · constructor
    · intro f g hf hg
      exact bmeas_add hf hg
    · intro f g hf hg
      exact bmeas_mul hf hg

/-- An event has a bounded measurable indicator exactly when it is measurable. -/
theorem bmeas_event [MeasurableSpace M] {p : M → Prop} :
    BMeas (fun m => ind (p m)) ↔ MeasurableSet (setOf p) := by
  constructor
  · intro h
    have i : ∀ m, p m ↔ 1 ≤ ind (p m) := by
      intro m
      constructor
      · intro a
        exact le_of_eq (ind_true a).symm
      · intro a
        by_cases b : p m
        · exact b
        · have z := ind_false b
          have w : False := by linarith
          exact False.elim w
    have k : MeasurableSet (setOf (fun m => 1 ≤ ind (p m))) := lower_level h.2 1
    exact meas_of_iff i (measurableSet_setOf.mp k)
  · intro h
    exact ind_bmeas h

/- ### Distance between free laws tested on events only -/

theorem cast_step (n : ℕ) : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
  first
    | exact Nat.cast_succ n
    | simp

/-- The number of the first n positive integers that are at most y. -/
noncomputable def stair (n : ℕ) (y : ℝ) : ℝ :=
  Finset.sum (Finset.range n) (fun k : ℕ => ind ((k : ℝ) + 1 ≤ y))

theorem stair_succ (n : ℕ) (y : ℝ) :
    stair (n + 1) y = stair n y + ind ((n : ℝ) + 1 ≤ y) :=
  Finset.sum_range_succ (fun k : ℕ => ind ((k : ℝ) + 1 ≤ y)) n

/-- The staircase lies within one below y as long as y is at most n. -/
def StairOK (n : ℕ) : Prop :=
  ∀ y : ℝ, 0 ≤ y → stair n y ≤ y ∧ stair n y ≤ (n : ℝ) ∧
    (y ≤ (n : ℝ) → y - 1 ≤ stair n y) ∧ ((n : ℝ) ≤ y → (n : ℝ) ≤ stair n y)

theorem stair_start : StairOK 0 := by
  intro y y0
  have c0 : ((0 : ℕ) : ℝ) = 0 := by
    first
      | exact Nat.cast_zero
      | simp
  have s0 : stair 0 y = 0 := by
    first
      | exact Finset.sum_range_zero _
      | simp [stair]
  have a1 : stair 0 y ≤ y := by linarith
  have a2 : stair 0 y ≤ ((0 : ℕ) : ℝ) := by linarith
  have a3 : y ≤ ((0 : ℕ) : ℝ) → y - 1 ≤ stair 0 y := by
    intro b
    linarith
  have a4 : ((0 : ℕ) : ℝ) ≤ y → ((0 : ℕ) : ℝ) ≤ stair 0 y := by
    intro b
    linarith
  exact ⟨a1, a2, a3, a4⟩

theorem stair_step (n : ℕ) (h : StairOK n) : StairOK (n + 1) := by
  intro y y0
  have c1 := cast_step n
  have s1 := stair_succ n y
  obtain ⟨h1, h2, h3, h4⟩ := h y y0
  by_cases k : (n : ℝ) + 1 ≤ y
  · have i : ind ((n : ℝ) + 1 ≤ y) = 1 := ind_true k
    have k1 : (n : ℝ) ≤ y := by linarith
    have z : (n : ℝ) ≤ stair n y := h4 k1
    have a1 : stair (n + 1) y ≤ y := by linarith
    have a2 : stair (n + 1) y ≤ ((n + 1 : ℕ) : ℝ) := by linarith
    have a4 : ((n + 1 : ℕ) : ℝ) ≤ stair (n + 1) y := by linarith
    have a3 : y ≤ ((n + 1 : ℕ) : ℝ) → y - 1 ≤ stair (n + 1) y := by
      intro b
      linarith
    exact ⟨a1, a2, a3, fun _ => a4⟩
  · have i : ind ((n : ℝ) + 1 ≤ y) = 0 := ind_false k
    have k1 : y < (n : ℝ) + 1 := not_le.mp k
    have a1 : stair (n + 1) y ≤ y := by linarith
    have a2 : stair (n + 1) y ≤ ((n + 1 : ℕ) : ℝ) := by linarith
    have a3 : y - 1 ≤ stair (n + 1) y := by
      rcases le_total y (n : ℝ) with b | b
      · have z := h3 b
        linarith
      · have z := h4 b
        linarith
    have a4 : ((n + 1 : ℕ) : ℝ) ≤ y → ((n + 1 : ℕ) : ℝ) ≤ stair (n + 1) y := by
      intro b
      linarith
    exact ⟨a1, a2, fun _ => a3, a4⟩

theorem stair_ok (n : ℕ) : StairOK n :=
  nat_ind (q := StairOK) stair_start stair_step n

theorem stair_obs {F : (M → ℝ) → Prop} (hF : IsObs F) (hL : IsSigma F) {f : M → ℝ}
    (hf : F f) (n : ℕ) (a : ℝ) :
    (∀ k : ℕ, F (fun m => ind ((k : ℝ) + 1 ≤ a * f m))) ∧
      F (fun m => stair n (a * f m)) := by
  have h : ∀ k : ℕ, F (fun m => ind ((k : ℝ) + 1 ≤ a * f m)) :=
    fun k => hL.1 (fun _ => (k : ℝ) + 1) (fun m => a * f m) (hF.1 ((k : ℝ) + 1))
      (obs_scale hF a hf)
  have h2 : F (fun m => stair n (a * f m)) :=
    obs_sum hF (Finset.range n)
      (fun (k : ℕ) (m : M) => ind ((k : ℝ) + 1 ≤ a * f m)) h
  exact ⟨h, h2⟩

theorem stair_exp {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F) (hL : IsSigma F)
    (hE : IsExp F E) {f : M → ℝ} (hf : F f) (n : ℕ) (a : ℝ) :
    E (fun m => stair n (a * f m)) =
      Finset.sum (Finset.range n)
        (fun k : ℕ => E (fun m => ind ((k : ℝ) + 1 ≤ a * f m))) :=
  exp_sum hF hE (Finset.range n)
    (fun (k : ℕ) (m : M) => ind ((k : ℝ) + 1 ≤ a * f m)) (stair_obs hF hL hf n a).1

/-- The scaled expectation of a [0,1]-valued function is within one of its staircase. -/
theorem stair_squeeze {F : (M → ℝ) → Prop} {E : (M → ℝ) → ℝ} (hF : IsObs F)
    (hL : IsSigma F) (hE : IsExp F E) {f : M → ℝ} (hf : F f)
    (f01 : ∀ m, 0 ≤ f m ∧ f m ≤ 1) (n : ℕ) :
    E (fun m => stair n ((n : ℝ) * f m)) ≤ (n : ℝ) * E f ∧
      (n : ℝ) * E f ≤ E (fun m => stair n ((n : ℝ) * f m)) + 1 := by
  have n0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have b : ∀ m, stair n ((n : ℝ) * f m) ≤ (n : ℝ) * f m ∧
      (n : ℝ) * f m ≤ stair n ((n : ℝ) * f m) + 1 := by
    intro m
    have y0 : 0 ≤ (n : ℝ) * f m := mul_nonneg n0 (f01 m).1
    have y1 : (n : ℝ) * f m ≤ (n : ℝ) := by
      have z := scale_le (f01 m).2 n0
      linarith
    obtain ⟨h1, h2, h3, h4⟩ := stair_ok n ((n : ℝ) * f m) y0
    have h5 := h3 y1
    have h6 : (n : ℝ) * f m ≤ stair n ((n : ℝ) * f m) + 1 := by linarith
    exact ⟨h1, h6⟩
  have hs : F (fun m => stair n ((n : ℝ) * f m)) := (stair_obs hF hL hf n (n : ℝ)).2
  have hc : F (fun m => (n : ℝ) * f m) := obs_scale hF (n : ℝ) hf
  have h1 : F (fun _ : M => (1 : ℝ)) := hF.1 1
  have hs1 : F (fun m => stair n ((n : ℝ) * f m) + 1) :=
    hF.2.1 (fun m => stair n ((n : ℝ) * f m)) (fun _ => 1) hs h1
  have e1 : E (fun m => (n : ℝ) * f m) = (n : ℝ) * E f := hE.2.2.1 (n : ℝ) f hf
  have e2 : E (fun m => stair n ((n : ℝ) * f m) + 1) =
      E (fun m => stair n ((n : ℝ) * f m)) + E (fun _ => 1) :=
    hE.2.1 (fun m => stair n ((n : ℝ) * f m)) (fun _ => 1) hs h1
  have e3 : E (fun _ => 1) = 1 := hE.1
  have l1 : E (fun m => stair n ((n : ℝ) * f m)) ≤ E (fun m => (n : ℝ) * f m) :=
    hE.2.2.2 (fun m => stair n ((n : ℝ) * f m)) (fun m => (n : ℝ) * f m) hs hc
      (fun m => (b m).1)
  have l2 : E (fun m => (n : ℝ) * f m) ≤ E (fun m => stair n ((n : ℝ) * f m) + 1) :=
    hE.2.2.2 (fun m => (n : ℝ) * f m) (fun m => stair n ((n : ℝ) * f m) + 1) hc hs1
      (fun m => (b m).2)
  rw [e1] at l1 l2
  rw [e2, e3] at l2
  exact ⟨l1, l2⟩

theorem range_sum_le (u v : ℕ → ℝ) {d : ℝ} (h : ∀ k, u k - v k ≤ d) (n : ℕ) :
    Finset.sum (Finset.range n) u - Finset.sum (Finset.range n) v ≤ (n : ℝ) * d := by
  have h0 : Finset.sum (Finset.range 0) u - Finset.sum (Finset.range 0) v ≤
      ((0 : ℕ) : ℝ) * d := by
    have a : Finset.sum (Finset.range 0) u = 0 := Finset.sum_range_zero u
    have b : Finset.sum (Finset.range 0) v = 0 := Finset.sum_range_zero v
    have c : ((0 : ℕ) : ℝ) * d = 0 := by rw [Nat.cast_zero, zero_mul]
    first
      | linarith
      | simp
  have h1 : ∀ k : ℕ,
      Finset.sum (Finset.range k) u - Finset.sum (Finset.range k) v ≤ (k : ℝ) * d →
      Finset.sum (Finset.range (k + 1)) u - Finset.sum (Finset.range (k + 1)) v ≤
        ((k + 1 : ℕ) : ℝ) * d := by
    intro k a
    have e1 : Finset.sum (Finset.range (k + 1)) u = Finset.sum (Finset.range k) u + u k :=
      Finset.sum_range_succ u k
    have e2 : Finset.sum (Finset.range (k + 1)) v = Finset.sum (Finset.range k) v + v k :=
      Finset.sum_range_succ v k
    have c1 : ((k + 1 : ℕ) : ℝ) * d = (k : ℝ) * d + d := by
      rw [cast_step k]
      first | linarith | grind
    have z := h k
    rw [e1, e2, c1]
    linarith
  exact nat_ind (q := fun k : ℕ =>
    Finset.sum (Finset.range k) u - Finset.sum (Finset.range k) v ≤ (k : ℝ) * d) h0 h1 n

/-- Distance at most d, tested on observable events only. -/
def NearEvents (F : (M → ℝ) → Prop) (p q : (M → ℝ) → ℝ) (d : ℝ) : Prop :=
  ∀ P : M → Prop, F (fun m => ind (P m)) →
    p (fun m => ind (P m)) - q (fun m => ind (P m)) ≤ d

/-- Testing on events gives the same distance as testing on all [0,1]-valued functions.
    The converse direction averages n threshold events and lets n grow. -/
theorem near_events {F : (M → ℝ) → Prop} {p q : (M → ℝ) → ℝ} (hF : IsObs F)
    (hL : IsSigma F) (hp : IsExp F p) (hq : IsExp F q) {d : ℝ} :
    Near F p q d ↔ NearEvents F p q d := by
  constructor
  · intro h P hP
    exact h (fun m => ind (P m)) hP (fun m => ind_bounds (P m))
  · intro h f hf f01
    have step : ∀ n : ℕ, (n : ℝ) * (p f - q f) ≤ (n : ℝ) * d + 1 := by
      intro n
      have a1 := (stair_squeeze hF hL hp hf f01 n).2
      have a2 := (stair_squeeze hF hL hq hf f01 n).1
      have e1 := stair_exp hF hL hp hf n (n : ℝ)
      have e2 := stair_exp hF hL hq hf n (n : ℝ)
      have ob := (stair_obs hF hL hf n (n : ℝ)).1
      have t := range_sum_le (d := d)
        (fun k : ℕ => p (fun m => ind ((k : ℝ) + 1 ≤ (n : ℝ) * f m)))
        (fun k : ℕ => q (fun m => ind ((k : ℝ) + 1 ≤ (n : ℝ) * f m)))
        (fun k => h (fun m => (k : ℝ) + 1 ≤ (n : ℝ) * f m) (ob k)) n
      rw [← e1, ← e2] at t
      have e : (n : ℝ) * (p f - q f) = (n : ℝ) * p f - (n : ℝ) * q f := by
        first | linarith | grind
      rw [e]
      linarith
    apply le_by
    intro b
    have g0 : 0 < p f - q f - d := by linarith
    obtain ⟨N, hN⟩ := nat_scale g0 2
    have z1 := hN N (le_refl N)
    have z2 := step N
    have e : (N : ℝ) * (p f - q f - d) = (N : ℝ) * (p f - q f) - (N : ℝ) * d := by
      first | linarith | grind
    rw [e] at z1
    linarith

/-- For expectations on a measurable space the tested distance is the usual total variation
    bound over measurable events. -/
theorem bmeas_near [MeasurableSpace M] {p q : (M → ℝ) → ℝ}
    (hp : IsExp (BMeas (M := M)) p) (hq : IsExp (BMeas (M := M)) q) {d : ℝ} :
    Near (BMeas (M := M)) p q d ↔ ∀ P : M → Prop, MeasurableSet (setOf P) →
      p (fun m => ind (P m)) - q (fun m => ind (P m)) ≤ d := by
  have h : Near (BMeas (M := M)) p q d ↔ NearEvents (BMeas (M := M)) p q d :=
    near_events bmeas_obs bmeas_sigma hp hq
  constructor
  · intro a P hP
    exact h.mp a P (bmeas_event.mpr hP)
  · intro a
    apply h.mpr
    intro P hP
    exact a P (bmeas_event.mp hP)

/-- The price bound on an arbitrary measurable observation space. Rules range over all
    measurable kernels. The only remaining hypotheses are that each state expectation is
    normalized, linear and monotone and satisfies bounded convergence. -/
theorem measurable_price_bound {H : Type} [Fintype H] [DecidableEq H] [MeasurableSpace M]
    {E : H → (M → ℝ) → ℝ} (hE : ∀ h, IsExp (BMeas (M := M)) (E h))
    (hB : ∀ h, IsSeqCont (BMeas (M := M)) (E h)) (hn : Nonempty H) :
    ∃ x y : ℝ, GValue (BMeas (M := M)) E freeHit x ∧
      GValue (BMeas (M := M)) E bitHit y ∧ ∀ t : ℝ, x < t → t ≤ y →
      ∃ j s d D : ℝ, GJoint (BMeas (M := M)) E t j ∧
        GSeparate (BMeas (M := M)) E x y t s ∧ GPermDist (BMeas (M := M)) E d ∧
        GDiameter (BMeas (M := M)) E D ∧ d ≤ D ∧ 0 < j ∧ j ≤ s ∧ s - j < 1 ∧
        (d < t → s / j ≤ t / (t - d) ∧ s - j ≤ d / t) ∧
        (D < t → s / j ≤ t / (t - D) ∧ s - j ≤ D / t) :=
  general_price_bound bmeas_obs bmeas_sigma hE hB hn

/- ### Both distances between free laws in terms of measurable events -/

/-- On every measurable event the value under p exceeds the value under q by at most d. -/
def EventNear [MeasurableSpace M] (p q : (M → ℝ) → ℝ) (d : ℝ) : Prop :=
  ∀ P : M → Prop, MeasurableSet (setOf P) →
    p (fun m => ind (P m)) - q (fun m => ind (P m)) ≤ d

theorem event_near [MeasurableSpace M] {p q : (M → ℝ) → ℝ}
    (hp : IsExp (BMeas (M := M)) p) (hq : IsExp (BMeas (M := M)) q) {d : ℝ} :
    Near (BMeas (M := M)) p q d ↔ EventNear p q d :=
  bmeas_near hp hq

/-- The permutation distance is the least worst-case difference of event probabilities
    over fixed-point-free relabellings. -/
theorem event_perm_dist {H : Type} [MeasurableSpace M] {E : H → (M → ℝ) → ℝ}
    (hE : ∀ h, IsExp (BMeas (M := M)) (E h)) {d : ℝ} :
    GPermDist (BMeas (M := M)) E d ↔
      (∃ π : Equiv.Perm H, (∀ h, π h ≠ h) ∧ ∀ h, EventNear (E h) (E (π h)) d) ∧
      ∀ (π : Equiv.Perm H) (c : ℝ), (∀ h, π h ≠ h) →
        (∀ h, EventNear (E h) (E (π h)) c) → d ≤ c := by
  have n : ∀ (a b : H) (c : ℝ),
      Near (BMeas (M := M)) (E a) (E b) c ↔ EventNear (E a) (E b) c :=
    fun a b _ => event_near (hE a) (hE b)
  constructor
  · intro a
    obtain ⟨⟨π, h1, h2⟩, h3⟩ := a
    exact ⟨⟨π, h1, fun h => (n h (π h) d).mp (h2 h)⟩,
      fun σ c b1 b2 => h3 σ c b1 (fun h => (n h (σ h) c).mpr (b2 h))⟩
  · intro a
    obtain ⟨⟨π, h1, h2⟩, h3⟩ := a
    exact ⟨⟨π, h1, fun h => (n h (π h) d).mpr (h2 h)⟩,
      fun σ c b1 b2 => h3 σ c b1 (fun h => (n h (σ h) c).mp (b2 h))⟩

/-- The diameter is the largest difference of event probabilities between two states. -/
theorem event_diameter {H : Type} [MeasurableSpace M] {E : H → (M → ℝ) → ℝ}
    (hE : ∀ h, IsExp (BMeas (M := M)) (E h)) {D : ℝ} :
    GDiameter (BMeas (M := M)) E D ↔
      (∀ a b : H, EventNear (E a) (E b) D) ∧
      ∃ a b : H, EventNear (E a) (E b) D ∧
        ∀ c : ℝ, EventNear (E a) (E b) c → D ≤ c := by
  have n : ∀ (a b : H) (c : ℝ),
      Near (BMeas (M := M)) (E a) (E b) c ↔ EventNear (E a) (E b) c :=
    fun a b _ => event_near (hE a) (hE b)
  constructor
  · intro h
    obtain ⟨h1, a, b, h2, h3⟩ := h
    exact ⟨fun u v => (n u v D).mp (h1 u v), a, b, (n a b D).mp h2,
      fun c k => h3 c ((n a b c).mpr k)⟩
  · intro h
    obtain ⟨h1, a, b, h2, h3⟩ := h
    exact ⟨fun u v => (n u v D).mpr (h1 u v), a, b, (n a b D).mpr h2,
      fun c k => h3 c ((n a b c).mp k)⟩

/-- The price bound on a measurable observation space when the assisted rule is a
    measurable randomized list of two distinct labels. The hypotheses on the state
    expectations are those of measurable_price_bound. -/
theorem measurable_pair_price_bound {H : Type} [Fintype H] [DecidableEq H]
    [MeasurableSpace M] {E : H → (M → ℝ) → ℝ}
    (hE : ∀ h, IsExp (BMeas (M := M)) (E h))
    (hB : ∀ h, IsSeqCont (BMeas (M := M)) (E h)) (hn : Nonempty H) :
    ∃ x y : ℝ, GValue (BMeas (M := M)) E freeHit x ∧
      GValue (BMeas (M := M)) E bitHit y ∧ ∀ t : ℝ, x < t → t ≤ y →
      GPairValue (BMeas (M := M)) E y ∧ ∃ j s d D : ℝ,
        GPairJoint (BMeas (M := M)) E t j ∧ GPairSeparate (BMeas (M := M)) E x y t s ∧
        GPermDist (BMeas (M := M)) E d ∧ GDiameter (BMeas (M := M)) E D ∧
        d ≤ D ∧ 0 < j ∧ j ≤ s ∧ s - j < 1 ∧
        (d < t → s / j ≤ t / (t - d) ∧ s - j ≤ d / t) ∧
        (D < t → s / j ≤ t / (t - D) ∧ s - j ≤ D / t) :=
  general_pair_price_bound bmeas_obs bmeas_sigma hE hB hn

end PriceCeiling
