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

/-! Separate branch floors with slack: a universal purchase bound and an exact finite witness.
    No indexed prior theorem is used or adapted in this module. -/

namespace SeparateSlack

/-- A finite decision experiment. In state h the sample k has probability weight h k.
    The free observation is free h k and the paid observation is paid h k, so their
    joint law is arbitrary. Every state has an acceptable action. -/
structure Experiment (H W O Z A : Type) [Fintype W] where
  weight : H → W → ℝ
  weight_nonneg : ∀ h k, 0 ≤ weight h k
  weight_total : ∀ h, ∑ k, weight h k = 1
  free : H → W → O
  paid : H → W → Z
  ok : H → A → Bool
  solvable : ∀ h, ∃ a, ok h a = true

/-- Every joint law on a finite product of free and paid observations is an instance. -/
def Experiment.ofJointLaw {H O Z A : Type} [Fintype O] [Fintype Z]
    (P : H → O × Z → ℝ) (nonneg : ∀ h k, 0 ≤ P h k)
    (total : ∀ h, ∑ k, P h k = 1)
    (ok : H → A → Bool) (solvable : ∀ h, ∃ a, ok h a = true) :
    Experiment H (O × Z) O Z A :=
  Experiment.mk P nonneg total (fun _ k => k.1) (fun _ k => k.2) ok solvable

/-- A randomized rule gives a probability vector over actions at every input.
    Completion is compulsory because the probabilities sum to one. -/
def IsRule {X A : Type} [Fintype A] (d : X → A → ℝ) : Prop :=
  (∀ x a, 0 ≤ d x a) ∧ ∀ x, ∑ a, d x a = 1

/-- Probability that a randomized action is acceptable in state h. -/
noncomputable def hit {H A : Type} [Fintype A] (ok : H → A → Bool)
    (d : A → ℝ) (h : H) : ℝ :=
  ∑ a, if ok h a then d a else 0

/-- Statewise success of a rule using only the free observation. -/
noncomputable def unpaid {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) (f : O → A → ℝ) (h : H) : ℝ :=
  ∑ k, E.weight h k * hit E.ok (f (E.free h k)) h

/-- Statewise success of a rule using the retained free observation and the paid one. -/
noncomputable def bought {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) (g : O × Z → A → ℝ) (h : H) : ℝ :=
  ∑ k, E.weight h k * hit E.ok (g (E.free h k, E.paid h k)) h

def unpaidSet {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) : Set (H → ℝ) :=
  setOf (fun u : H → ℝ => ∃ f : O → A → ℝ, IsRule f ∧ ∀ h, u h = unpaid E f h)

def paidSet {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) : Set (H → ℝ) :=
  setOf (fun v : H → ℝ => ∃ g : O × Z → A → ℝ, IsRule g ∧ ∀ h, v h = bought E g h)

/-- Success levels guaranteed in every state. The greatest one is the minimax success. -/
def levels {H : Type} (U : Set (H → ℝ)) : Set ℝ :=
  setOf (fun c : ℝ => ∃ u : H → ℝ, u ∈ U ∧ ∀ h, c ≤ u h)

/-- Constant purchase rates that reach target t in every state. -/
def jointRates {H : Type} (U V : Set (H → ℝ)) (t : ℝ) : Set ℝ :=
  setOf (fun q : ℝ => 0 ≤ q ∧ q ≤ 1 ∧ ∃ u : H → ℝ, u ∈ U ∧ ∃ v : H → ℝ, v ∈ V ∧
    ∀ h, t ≤ (1 - q) * u h + q * v h)

/-- Rates that reach t when each branch also stays within η of its own optimum. -/
def slackRates {H : Type} (U V : Set (H → ℝ)) (x y t η : ℝ) : Set ℝ :=
  setOf (fun r : ℝ => 0 ≤ r ∧ r ≤ 1 ∧ ∃ u : H → ℝ, u ∈ U ∧ ∃ v : H → ℝ, v ∈ V ∧
    (∀ h, x - η ≤ u h) ∧ (∀ h, y - η ≤ v h) ∧
      ∀ h, t ≤ (1 - r) * u h + r * v h)

/-- An independent purchase coin with rate q yields the mixture used in jointRates. -/
theorem coin_success {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) (f : O → A → ℝ) (g : O × Z → A → ℝ)
    (q : ℝ) (h : H) :
    ∑ k, E.weight h k * ((1 - q) * hit E.ok (f (E.free h k)) h +
        q * hit E.ok (g (E.free h k, E.paid h k)) h) =
      (1 - q) * unpaid E f h + q * bought E g h := by
  unfold unpaid bought
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  linarith

theorem hit_nonneg {H A : Type} [Fintype A] (ok : H → A → Bool)
    (d : A → ℝ) (h : H) (hd : ∀ a, 0 ≤ d a) : 0 ≤ hit ok d h := by
  unfold hit
  apply Finset.sum_nonneg
  intro a _
  cases k : ok h a <;> simp [hd a]

theorem hit_le_one {H A : Type} [Fintype A] (ok : H → A → Bool)
    (d : A → ℝ) (h : H) (hd : ∀ a, 0 ≤ d a) (total : ∑ a, d a = 1) :
    hit ok d h ≤ 1 := by
  have bound : hit ok d h ≤ ∑ a, d a := by
    unfold hit
    apply Finset.sum_le_sum
    intro a _
    cases k : ok h a <;> simp [hd a]
  linarith

theorem hit_mix {H A : Type} [Fintype A] (ok : H → A → Bool) (b : ℝ)
    (d d' : A → ℝ) (h : H) :
    hit ok (fun a => (1 - b) * d a + b * d' a) h =
      (1 - b) * hit ok d h + b * hit ok d' h := by
  unfold hit
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  cases k : ok h a <;> simp

theorem average_bounds {W : Type} [Fintype W] (p c : W → ℝ)
    (hp : ∀ k, 0 ≤ p k) (total : ∑ k, p k = 1)
    (c0 : ∀ k, 0 ≤ c k) (c1 : ∀ k, c k ≤ 1) :
    0 ≤ ∑ k, p k * c k ∧ ∑ k, p k * c k ≤ 1 := by
  refine ⟨?_, ?_⟩
  · exact Finset.sum_nonneg (fun k _ => mul_nonneg (hp k) (c0 k))
  · have bound : ∑ k, p k * c k ≤ ∑ k, p k := by
      apply Finset.sum_le_sum
      intro k _
      have step := mul_le_mul_of_nonneg_left (c1 k) (hp k)
      linarith
    linarith

theorem unpaid_bounds {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) (u : H → ℝ) (hu : u ∈ unpaidSet E) (h : H) :
    0 ≤ u h ∧ u h ≤ 1 := by
  obtain ⟨f, hf, hfu⟩ := hu
  rw [hfu h]
  exact average_bounds (E.weight h) (fun k => hit E.ok (f (E.free h k)) h)
    (E.weight_nonneg h) (E.weight_total h)
    (fun k => hit_nonneg E.ok (f (E.free h k)) h (hf.1 (E.free h k)))
    (fun k => hit_le_one E.ok (f (E.free h k)) h (hf.1 (E.free h k)) (hf.2 (E.free h k)))

theorem paid_bounds {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) (v : H → ℝ) (hv : v ∈ paidSet E) (h : H) :
    0 ≤ v h ∧ v h ≤ 1 := by
  obtain ⟨g, hg, hgv⟩ := hv
  rw [hgv h]
  exact average_bounds (E.weight h)
    (fun k => hit E.ok (g (E.free h k, E.paid h k)) h)
    (E.weight_nonneg h) (E.weight_total h)
    (fun k => hit_nonneg E.ok (g (E.free h k, E.paid h k)) h
      (hg.1 (E.free h k, E.paid h k)))
    (fun k => hit_le_one E.ok (g (E.free h k, E.paid h k)) h
      (hg.1 (E.free h k, E.paid h k)) (hg.2 (E.free h k, E.paid h k)))

/-- Private randomization makes the attainable paid vectors convex. -/
theorem paid_mix {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) (v v' : H → ℝ)
    (hv : v ∈ paidSet E) (hv' : v' ∈ paidSet E)
    (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    (fun h => (1 - b) * v h + b * v' h) ∈ paidSet E := by
  obtain ⟨g, hg, hgv⟩ := hv
  obtain ⟨g', hg', hgv'⟩ := hv'
  refine ⟨fun x a => (1 - b) * g x a + b * g' x a, ⟨?_, ?_⟩, ?_⟩
  · intro x a
    have m1 := mul_nonneg (sub_nonneg.mpr b1) (hg.1 x a)
    have m2 := mul_nonneg b0 (hg'.1 x a)
    show 0 ≤ (1 - b) * g x a + b * g' x a
    linarith
  · intro x
    show ∑ a, ((1 - b) * g x a + b * g' x a) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg.2 x, hg'.2 x]
    linarith
  · intro h
    show (1 - b) * v h + b * v' h =
      bought E (fun x a => (1 - b) * g x a + b * g' x a) h
    rw [hgv h, hgv' h]
    unfold bought
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hit_mix E.ok b (g (E.free h k, E.paid h k)) (g' (E.free h k, E.paid h k)) h]
    linarith

theorem exists_quotient (a d : ℝ) (hd : d ≠ 0) : ∃ r : ℝ, r * d = a :=
  ⟨a / d, by
    first
      | exact div_mul_cancel₀ a hd
      | exact ((div_eq_iff hd).1 rfl).symm
      | simp [hd]⟩

/-- The threshold in the question: a small joint rate makes the joint unpaid rule eligible. -/
theorem joint_rule_eligible {x t η q u v : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (v1 : v ≤ 1) (hxt : x < t) (small : q * (1 - t) / (1 - q) ≤ η)
    (h : t ≤ (1 - q) * u + q * v) : x - η ≤ u := by
  have d : 0 < 1 - q := by linarith
  have s := (div_le_iff₀ d).1 small
  have a := mul_le_mul_of_nonneg_left v1 q0
  have k : (1 - q) * (t - η) ≤ (1 - q) * u := by linarith
  apply Classical.byContradiction
  intro neg
  have strict := mul_lt_mul_of_pos_left (not_le.mp neg) d
  have order := mul_lt_mul_of_pos_left hxt d
  linarith

/-- Always purchasing and using the paid optimum meets both floors and the target. -/
theorem one_mem_slack {H : Type} (U V : Set (H → ℝ)) {x y t η : ℝ} (hη : 0 < η)
    (hx : ∃ u : H → ℝ, u ∈ U ∧ ∀ h, x ≤ u h)
    (hy : ∃ v : H → ℝ, v ∈ V ∧ ∀ h, y ≤ v h) (hty : t ≤ y) :
    (1 : ℝ) ∈ slackRates U V x y t η := by
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨v, hv, hvy⟩ := hy
  refine ⟨zero_le_one, le_refl 1, u, hu, v, hv, ?_, ?_, ?_⟩
  · intro h
    linarith [hux h]
  · intro h
    linarith [hvy h]
  · intro h
    linarith [hux h, hvy h]

/-- Policy conversion. Every joint policy of rate q yields a floor-respecting policy whose
    rate r obeys both scaled bounds. If the joint unpaid rule is eligible, use
    b = η / y and r = q / (q + b * (1 - q)). Otherwise purchase always. -/
theorem transfer {H : Type} [Nonempty H] (U V : Set (H → ℝ))
    (hU : ∀ u : H → ℝ, u ∈ U → ∀ h, 0 ≤ u h)
    (hV : ∀ v : H → ℝ, v ∈ V → ∀ h, 0 ≤ v h ∧ v h ≤ 1)
    (mix : ∀ v : H → ℝ, v ∈ V → ∀ v' : H → ℝ, v' ∈ V → ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      (fun h => (1 - b) * v h + b * v' h) ∈ V)
    {x y t η q : ℝ} (hη : 0 < η)
    (hx : ∃ u : H → ℝ, u ∈ U ∧ ∀ h, x ≤ u h)
    (hy : ∃ v : H → ℝ, v ∈ V ∧ ∀ h, y ≤ v h)
    (hxt : x < t) (hty : t ≤ y) (hq : q ∈ jointRates U V t) :
    ∃ r : ℝ, r ∈ slackRates U V x y t η ∧
      r * η ≤ q * max y (1 - t + η) ∧ (η ≤ 1 → r * η ≤ q) := by
  have full := one_mem_slack U V hη hx hy hty
  obtain ⟨w, hw, hwy⟩ := hy
  obtain ⟨q0, q1, u, hu, v, hv, hmix⟩ := hq
  have h0 : H := Classical.arbitrary H
  have y1 : y ≤ 1 := le_trans (hwy h0) (hV w hw h0).2
  have t1 : t ≤ 1 := le_trans hty y1
  have my : y ≤ max y (1 - t + η) := le_max_left _ _
  have mt : 1 - t + η ≤ max y (1 - t + η) := le_max_right _ _
  by_cases eligible : ∀ h, x - η ≤ u h
  · by_cases small : y ≤ η
    · refine ⟨q, ⟨q0, q1, u, hu, v, hv, eligible, ?_, hmix⟩, ?_, ?_⟩
      · intro h
        have v0 := (hV v hv h).1
        linarith
      · have k : η ≤ max y (1 - t + η) := by linarith
        exact mul_le_mul_of_nonneg_left k q0
      · intro e1
        have k := mul_le_mul_of_nonneg_left e1 q0
        linarith
    · have big : η < y := not_le.mp small
      have ypos : 0 < y := lt_trans hη big
      have gap : 0 ≤ q * (y - η) := mul_nonneg q0 (by linarith)
      have qy0 : 0 ≤ q * y := mul_nonneg q0 (le_of_lt ypos)
      have rest : 0 ≤ η * (1 - q) := mul_nonneg (le_of_lt hη) (by linarith)
      have dpos : 0 < q * y + η * (1 - q) := by linarith
      obtain ⟨b, hb⟩ := exists_quotient η y ypos.ne'
      obtain ⟨r, hr⟩ := exists_quotient (q * y) (q * y + η * (1 - q)) dpos.ne'
      have b0 : 0 ≤ b := by
        apply Classical.byContradiction
        intro neg
        have k := mul_neg_of_neg_of_pos (not_le.mp neg) ypos
        linarith
      have b1 : b ≤ 1 := by
        apply Classical.byContradiction
        intro neg
        have k := mul_lt_mul_of_pos_right (not_le.mp neg) ypos
        linarith
      have r0 : 0 ≤ r := by
        apply Classical.byContradiction
        intro neg
        have k := mul_neg_of_neg_of_pos (not_le.mp neg) dpos
        linarith
      have r1 : r ≤ 1 := by
        apply Classical.byContradiction
        intro neg
        have k := mul_lt_mul_of_pos_right (not_le.mp neg) dpos
        linarith
      have step : r * η ≤ q * y := by
        have k := mul_nonneg r0 gap
        linarith
      refine ⟨r, ⟨r0, r1, u, hu, fun h => (1 - b) * w h + b * v h,
        mix w hw v hv b b0 b1, eligible, ?_, ?_⟩, ?_, ?_⟩
      · intro h
        show y - η ≤ (1 - b) * w h + b * v h
        have k1 := mul_le_mul_of_nonneg_left (hwy h) (sub_nonneg.mpr b1)
        have k2 := mul_nonneg b0 (hV v hv h).1
        linarith
      · intro h
        show t ≤ (1 - r) * u h + r * ((1 - b) * w h + b * v h)
        have key : (q * y + η * (1 - q)) *
            ((1 - r) * u h + r * ((1 - b) * w h + b * v h)) =
            η * ((1 - q) * u h + q * v h) + q * (y - η) * w h := by
          have e1 : r * (q * y + η * (1 - q)) * (-(u h) + (1 - b) * w h + b * v h) =
              q * y * (-(u h) + (1 - b) * w h + b * v h) := by
            rw [hr]
          have e2 : b * y * (q * v h - q * w h) = η * (q * v h - q * w h) := by
            rw [hb]
          linarith only [e1, e2]
        have k1 := mul_le_mul_of_nonneg_left (hmix h) (le_of_lt hη)
        have k2 := mul_le_mul_of_nonneg_left (le_trans hty (hwy h)) gap
        have lower : (q * y + η * (1 - q)) * t ≤
            η * ((1 - q) * u h + q * v h) + q * (y - η) * w h := by
          linarith only [k1, k2]
        have scaled : (q * y + η * (1 - q)) * t ≤ (q * y + η * (1 - q)) *
            ((1 - r) * u h + r * ((1 - b) * w h + b * v h)) := by
          rw [key]
          exact lower
        apply Classical.byContradiction
        intro neg
        have strict := mul_lt_mul_of_pos_left (not_le.mp neg) dpos
        linarith only [scaled, strict]
      · have k := mul_le_mul_of_nonneg_left my q0
        linarith
      · intro _
        have k := mul_le_mul_of_nonneg_left y1 q0
        linarith
  · obtain ⟨h1, hh1⟩ := not_forall.mp eligible
    have low : u h1 < x - η := not_le.mp hh1
    have u0 := hU u hu h1
    have v1 := (hV v hv h1).2
    have a1 := mul_le_mul_of_nonneg_left (le_of_lt low) (sub_nonneg.mpr q1)
    have a2 := mul_le_mul_of_nonneg_left (le_of_lt hxt) (sub_nonneg.mpr q1)
    have a3 := mul_le_mul_of_nonneg_left v1 q0
    have a4 := hmix h1
    have cost : η ≤ q * (1 - t + η) := by linarith
    refine ⟨1, full, ?_, ?_⟩
    · have k := mul_le_mul_of_nonneg_left mt q0
      linarith
    · intro _
      have c : 1 - t + η ≤ 1 := by linarith
      have k := mul_le_mul_of_nonneg_left c q0
      linarith

theorem scale_lower {S : Set ℝ} {a j K : ℝ} (hK : 0 < K) (hj : IsGLB S j)
    (h : ∀ q : ℝ, q ∈ S → a ≤ q * K) : a ≤ j * K := by
  have low : a / K ∈ lowerBounds S := by
    intro q hq
    exact (div_le_iff₀ hK).2 (h q hq)
  exact (div_le_iff₀ hK).1 (hj.2 low)

theorem ratio_bound {a j K η : ℝ} (hj : 0 < j) (hη : 0 < η)
    (h : a * η ≤ j * K) : a / j ≤ K / η := by
  rw [div_le_iff₀ hj]
  have s : a ≤ j * K / η := (le_div_iff₀ hη).2 h
  have e : j * K / η = K / η * j := by
    first
      | rw [mul_comm j K, mul_div_right_comm]
      | simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [← e]
  exact s

/-- Universal upper bound for finite experiments with arbitrary joint observation laws.
    x and y are the unpaid and paid minimax successes. The rates j and s are greatest
    lower bounds, so the statement covers minima through IsLeast.isGLB. -/
theorem separate_slack_law {H W O Z A : Type} [Fintype W] [Fintype A] [Nonempty H]
    (E : Experiment H W O Z A) {x y t η j s : ℝ} (hη : 0 < η)
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y)
    (hxt : x < t) (hty : t ≤ y)
    (hj : IsGLB (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsGLB (slackRates (unpaidSet E) (paidSet E) x y t η) s) :
    0 < j ∧ j ≤ s ∧ s ≤ 1 ∧ s / j ≤ max y (1 - t + η) / η ∧
      (η ≤ 1 → s / j ≤ 1 / η) := by
  have jpos : 0 < j := by
    have low : t - x ∈ lowerBounds (jointRates (unpaidSet E) (paidSet E) t) := by
      intro q hq
      obtain ⟨q0, q1, u, hu, v, hv, hmix⟩ := hq
      have lev : t - q ∈ levels (unpaidSet E) := by
        refine ⟨u, hu, ?_⟩
        intro h
        have u0 := (unpaid_bounds E u hu h).1
        have v1 := (paid_bounds E v hv h).2
        have a1 := mul_nonneg q0 u0
        have a2 := mul_le_mul_of_nonneg_left v1 q0
        have a3 := hmix h
        linarith
      have top : t - q ≤ x := hx.2 lev
      linarith
    have bound : t - x ≤ j := hj.2 low
    linarith
  have js : j ≤ s := by
    have low : j ∈ lowerBounds (slackRates (unpaidSet E) (paidSet E) x y t η) := by
      intro r hr
      obtain ⟨r0, r1, u, hu, v, hv, _, _, hmix⟩ := hr
      have mem : r ∈ jointRates (unpaidSet E) (paidSet E) t :=
        ⟨r0, r1, u, hu, v, hv, hmix⟩
      exact hj.1 mem
    exact hs.2 low
  have s1 : s ≤ 1 :=
    hs.1 (one_mem_slack (unpaidSet E) (paidSet E) hη hx.1 hy.1 hty)
  have t1 : t ≤ 1 := by
    obtain ⟨w, hw, hwy⟩ := hy.1
    have h0 : H := Classical.arbitrary H
    exact le_trans hty (le_trans (hwy h0) (paid_bounds E w hw h0).2)
  have move : ∀ q : ℝ, q ∈ jointRates (unpaidSet E) (paidSet E) t →
      s * η ≤ q * max y (1 - t + η) ∧ (η ≤ 1 → s * η ≤ q) := by
    intro q hq
    obtain ⟨r, hr, c1, c2⟩ := transfer (unpaidSet E) (paidSet E)
      (fun u hu h => (unpaid_bounds E u hu h).1)
      (fun v hv h => paid_bounds E v hv h)
      (fun v hv v' hv' b b0 b1 => paid_mix E v v' hv hv' b b0 b1)
      hη hx.1 hy.1 hxt hty hq
    have sr : s ≤ r := hs.1 hr
    have scaled := mul_le_mul_of_nonneg_right sr (le_of_lt hη)
    refine ⟨le_trans scaled c1, ?_⟩
    intro e1
    exact le_trans scaled (c2 e1)
  have base : 0 < 1 - t + η := by linarith
  have Kpos : 0 < max y (1 - t + η) := lt_of_lt_of_le base (le_max_right _ _)
  refine ⟨jpos, js, s1, ?_, ?_⟩
  · exact ratio_bound jpos hη (scale_lower Kpos hj (fun q hq => (move q hq).1))
  · intro e1
    have scaled : s * η ≤ j * 1 := by
      apply scale_lower zero_lt_one hj
      intro q hq
      have k := (move q hq).2 e1
      linarith
    exact ratio_bound jpos hη scaled

/-! The recorded family. The index type Fin M × Bool has N = 2 * M elements. -/

/-- The label (true, i) is A_i and the label (false, i) is B_i. -/
abbrev Label (M : ℕ) : Type := Bool × (Fin M × Bool)

/-- Each state requires its own label. -/
def same (M : ℕ) (h a : Label M) : Bool := decide (a = h)

/-- Sample some true is the shared index, some false the private identifier, none the null. -/
noncomputable def wt {I : Type} (e : ℝ) (h : Bool × I) (k : Option Bool) : ℝ :=
  k.elim (cond h.1 (1 / 2 : ℝ) e)
    (fun b => cond b (1 / 2 : ℝ) (cond h.1 (0 : ℝ) (1 / 2 - e)))

/-- some (true, i) is shared index i, some (false, i) is a private identifier. -/
def obs {I : Type} (h : Bool × I) (k : Option Bool) : Option (Bool × I) :=
  k.map (fun b => (b, h.2))

/-- A fixed noiseless bit. Paired labels get opposite bits and A labels split equally. -/
def bit {K : Type} (h : Bool × (K × Bool)) (_ : Option Bool) : Bool :=
  cond h.1 h.2.2 (!h.2.2)

theorem sum_three (F : Option Bool → ℝ) :
    ∑ k, F k = F none + (F (some true) + F (some false)) := by
  first
    | rw [Fintype.sum_option, Fintype.sum_bool]
    | simp [Fintype.sum_option]

theorem wt_nonneg {I : Type} (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) :
    ∀ (h : Bool × I) (k : Option Bool), 0 ≤ wt e h k := by
  intro h k
  obtain ⟨c, i⟩ := h
  have null : 0 ≤ wt e (c, i) none := by
    cases c
    · exact h0
    · show (0 : ℝ) ≤ 1 / 2
      linarith
  have named : ∀ b : Bool, 0 ≤ wt e (c, i) (some b) := by
    intro b
    cases c
    · cases b
      · show (0 : ℝ) ≤ 1 / 2 - e
        linarith
      · show (0 : ℝ) ≤ 1 / 2
        linarith
    · cases b
      · exact le_refl (0 : ℝ)
      · show (0 : ℝ) ≤ 1 / 2
        linarith
  cases k
  · exact null
  · exact named _

theorem wt_total {I : Type} (e : ℝ) : ∀ h : Bool × I, ∑ k, wt e h k = 1 := by
  intro h
  obtain ⟨c, i⟩ := h
  rw [sum_three]
  cases c
  · show e + (1 / 2 + (1 / 2 - e)) = 1
    linarith
  · show (1 : ℝ) / 2 + (1 / 2 + 0) = 1
    linarith

noncomputable def witness (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) :
    Experiment (Label M) (Option Bool) (Option (Label M)) Bool (Label M) :=
  Experiment.mk (wt e) (wt_nonneg e h0 h1) (wt_total e) obs bit (same M)
    (fun h => ⟨h, by simp [same]⟩)

theorem hit_same {M : ℕ} (d : Label M → ℝ) (h : Label M) :
    hit (same M) d h = d h := by
  first
    | simp [hit, same]
    | unfold hit same; simp

theorem unpaid_A (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2)
    (f : Option (Label M) → Label M → ℝ) (i : Fin M × Bool) :
    unpaid (witness M e h0 h1) f (true, i) =
      1 / 2 * f none (true, i) +
        (1 / 2 * f (some (true, i)) (true, i) + 0 * f (some (false, i)) (true, i)) := by
  have expand : unpaid (witness M e h0 h1) f (true, i) =
      1 / 2 * hit (same M) (f none) (true, i) +
        (1 / 2 * hit (same M) (f (some (true, i))) (true, i) +
          0 * hit (same M) (f (some (false, i))) (true, i)) :=
    sum_three (fun k => wt e (true, i) k *
      hit (same M) (f (obs (true, i) k)) (true, i))
  rw [expand]
  simp only [hit_same]

theorem unpaid_B (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2)
    (f : Option (Label M) → Label M → ℝ) (i : Fin M × Bool) :
    unpaid (witness M e h0 h1) f (false, i) =
      e * f none (false, i) +
        (1 / 2 * f (some (true, i)) (false, i) +
          (1 / 2 - e) * f (some (false, i)) (false, i)) := by
  have expand : unpaid (witness M e h0 h1) f (false, i) =
      e * hit (same M) (f none) (false, i) +
        (1 / 2 * hit (same M) (f (some (true, i))) (false, i) +
          (1 / 2 - e) * hit (same M) (f (some (false, i))) (false, i)) :=
    sum_three (fun k => wt e (false, i) k *
      hit (same M) (f (obs (false, i) k)) (false, i))
  rw [expand]
  simp only [hit_same]

theorem paid_A (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2)
    (g : Option (Label M) × Bool → Label M → ℝ) (i : Fin M × Bool) :
    bought (witness M e h0 h1) g (true, i) =
      1 / 2 * g (none, i.2) (true, i) +
        (1 / 2 * g (some (true, i), i.2) (true, i) +
          0 * g (some (false, i), i.2) (true, i)) := by
  have expand : bought (witness M e h0 h1) g (true, i) =
      1 / 2 * hit (same M) (g (none, i.2)) (true, i) +
        (1 / 2 * hit (same M) (g (some (true, i), i.2)) (true, i) +
          0 * hit (same M) (g (some (false, i), i.2)) (true, i)) :=
    sum_three (fun k => wt e (true, i) k *
      hit (same M) (g (obs (true, i) k, bit (true, i) k)) (true, i))
  rw [expand]
  simp only [hit_same]

theorem paid_B (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2)
    (g : Option (Label M) × Bool → Label M → ℝ) (i : Fin M × Bool) :
    bought (witness M e h0 h1) g (false, i) =
      e * g (none, !i.2) (false, i) +
        (1 / 2 * g (some (true, i), !i.2) (false, i) +
          (1 / 2 - e) * g (some (false, i), !i.2) (false, i)) := by
  have expand : bought (witness M e h0 h1) g (false, i) =
      e * hit (same M) (g (none, !i.2)) (false, i) +
        (1 / 2 * hit (same M) (g (some (true, i), !i.2)) (false, i) +
          (1 / 2 - e) * hit (same M) (g (some (false, i), !i.2)) (false, i)) :=
    sum_three (fun k => wt e (false, i) k *
      hit (same M) (g (obs (false, i) k, bit (false, i) k)) (false, i))
  rw [expand]
  simp only [hit_same]

theorem split_label {M : ℕ} (d : Label M → ℝ) :
    ∑ a, d a = ∑ i : Fin M × Bool, (d (true, i) + d (false, i)) := by
  first
    | rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
    | simp [Fintype.sum_prod_type, Finset.sum_add_distrib]

theorem const_sum (M : ℕ) (c : ℝ) :
    ∑ _i : Fin M × Bool, c = 2 * (M : ℝ) * c := by
  have size : ((Fintype.card (Fin M × Bool) : ℕ) : ℝ) = (M : ℝ) * 2 := by
    first
      | rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
          Nat.cast_two]
      | simp
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, size]
  linarith

theorem pair_le_one {M : ℕ} (d : Label M → ℝ) (d0 : ∀ a, 0 ≤ d a)
    (total : ∑ a, d a = 1) (i : Fin M × Bool) :
    d (true, i) + d (false, i) ≤ 1 := by
  have whole := split_label d
  have one : d (true, i) + d (false, i) ≤
      ∑ k : Fin M × Bool, (d (true, k) + d (false, k)) :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun k : Fin M × Bool => d (true, k) + d (false, k))
      (fun k _ => add_nonneg (d0 (true, k)) (d0 (false, k))) (Finset.mem_univ i)
  linarith

theorem bool_split (G : Bool → ℝ) (h : ∀ c, 0 ≤ G c) (c : Bool) :
    G c ≤ G true + G false := by
  cases c
  · linarith [h true]
  · linarith [h false]

theorem sum_floor (M : ℕ) (c : ℝ) (a : Fin M × Bool → ℝ) (h : ∀ i, c ≤ a i) :
    2 * (M : ℝ) * c ≤ ∑ i, a i := by
  have base : ∑ _i : Fin M × Bool, c ≤ ∑ i, a i :=
    Finset.sum_le_sum (fun i _ => h i)
  rw [const_sum M c] at base
  exact base

theorem sum_constraint (M : ℕ) (t q : ℝ) (a b : Fin M × Bool → ℝ)
    (h : ∀ i, t ≤ (1 - q) * a i + q * b i) :
    2 * (M : ℝ) * t ≤ (1 - q) * (∑ i, a i) + q * (∑ i, b i) := by
  have base : ∑ _i : Fin M × Bool, t ≤ ∑ i, ((1 - q) * a i + q * b i) :=
    Finset.sum_le_sum (fun i _ => h i)
  have parts : ∑ i, ((1 - q) * a i + q * b i) =
      (1 - q) * (∑ i, a i) + q * (∑ i, b i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [const_sum M t, parts] at base
  exact base

/-- Counting bound for the unpaid branch. -/
theorem unpaid_budget (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2)
    (u : Label M → ℝ) (hu : u ∈ unpaidSet (witness M e h0 h1)) :
    (∑ i : Fin M × Bool, u (true, i)) + (∑ i : Fin M × Bool, u (false, i)) ≤
      2 * (M : ℝ) * (1 - e) + 1 / 2 := by
  obtain ⟨f, hf, hfu⟩ := hu
  have bound : ∀ i : Fin M × Bool, u (true, i) + u (false, i) ≤
      1 / 2 * (f none (true, i) + f none (false, i)) + (1 - e) := by
    intro i
    rw [hfu (true, i), hfu (false, i), unpaid_A, unpaid_B]
    have p1 := pair_le_one (f (some (true, i))) (hf.1 (some (true, i)))
      (hf.2 (some (true, i))) i
    have p2 := pair_le_one (f (some (false, i))) (hf.1 (some (false, i)))
      (hf.2 (some (false, i))) i
    have n1 := hf.1 (some (false, i)) (true, i)
    have n2 := hf.1 none (false, i)
    have cap : f (some (false, i)) (false, i) ≤ 1 := by linarith
    have pos : (0 : ℝ) ≤ 1 / 2 - e := by linarith
    have c1 := mul_le_mul_of_nonneg_left cap pos
    have c2 := mul_le_mul_of_nonneg_right h1 n2
    linarith
  have step : ∑ i : Fin M × Bool, (u (true, i) + u (false, i)) ≤
      ∑ i : Fin M × Bool,
        (1 / 2 * (f none (true, i) + f none (false, i)) + (1 - e)) :=
    Finset.sum_le_sum (fun i _ => bound i)
  have groups : ∑ i : Fin M × Bool, (u (true, i) + u (false, i)) =
      (∑ i : Fin M × Bool, u (true, i)) + (∑ i : Fin M × Bool, u (false, i)) := by
    rw [Finset.sum_add_distrib]
  have value : ∑ i : Fin M × Bool,
        (1 / 2 * (f none (true, i) + f none (false, i)) + (1 - e)) =
      1 / 2 * (∑ a, f none a) + 2 * (M : ℝ) * (1 - e) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← split_label (f none),
      const_sum M (1 - e)]
  rw [groups, value, hf.2 none] at step
  linarith only [step]

/-- Probability used on the labels of index i at the null symbol, over both bit values. -/
noncomputable def nullMass {M : ℕ} (g : Option (Label M) × Bool → Label M → ℝ)
    (i : Fin M × Bool) : ℝ :=
  (g (none, true) (true, i) + g (none, true) (false, i)) +
    (g (none, false) (true, i) + g (none, false) (false, i))

theorem nullMass_total {M : ℕ} (g : Option (Label M) × Bool → Label M → ℝ)
    (hg : IsRule g) (c : ℝ) :
    ∑ i : Fin M × Bool, (1 / 2 * nullMass g i + c) = 1 + 2 * (M : ℝ) * c := by
  have two : ∑ i : Fin M × Bool, nullMass g i = 2 := by
    unfold nullMass
    rw [Finset.sum_add_distrib, ← split_label (g (none, true)),
      ← split_label (g (none, false))]
    linarith [hg.2 (none, true), hg.2 (none, false)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, two, const_sum M c]
  linarith

/-- Counting bounds for the paid branch: A states alone, then both groups. -/
theorem paid_budget (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2)
    (v : Label M → ℝ) (hv : v ∈ paidSet (witness M e h0 h1)) :
    (∑ i : Fin M × Bool, v (true, i)) ≤ 1 + 2 * (M : ℝ) * (1 / 2) ∧
    (∑ i : Fin M × Bool, v (true, i)) + (∑ i : Fin M × Bool, v (false, i)) ≤
      1 + 2 * (M : ℝ) * (3 / 2 - e) := by
  obtain ⟨g, hg, hgv⟩ := hv
  have capA : ∀ i : Fin M × Bool, v (true, i) ≤
      1 / 2 * (g (none, true) (true, i) + g (none, false) (true, i)) + 1 / 2 := by
    intro i
    rw [hgv (true, i), paid_A]
    have p := pair_le_one (g (some (true, i), i.2)) (hg.1 (some (true, i), i.2))
      (hg.2 (some (true, i), i.2)) i
    have n := hg.1 (some (true, i), i.2) (false, i)
    have s : g (none, i.2) (true, i) ≤
        g (none, true) (true, i) + g (none, false) (true, i) :=
      bool_split (fun c => g (none, c) (true, i)) (fun c => hg.1 (none, c) (true, i)) i.2
    linarith
  have capB : ∀ i : Fin M × Bool, v (false, i) ≤
      1 / 2 * (g (none, true) (false, i) + g (none, false) (false, i)) + (1 - e) := by
    intro i
    rw [hgv (false, i), paid_B]
    have p1 := pair_le_one (g (some (true, i), !i.2)) (hg.1 (some (true, i), !i.2))
      (hg.2 (some (true, i), !i.2)) i
    have n1 := hg.1 (some (true, i), !i.2) (true, i)
    have p2 := pair_le_one (g (some (false, i), !i.2)) (hg.1 (some (false, i), !i.2))
      (hg.2 (some (false, i), !i.2)) i
    have n2 := hg.1 (some (false, i), !i.2) (true, i)
    have cap : g (some (false, i), !i.2) (false, i) ≤ 1 := by linarith
    have pos : (0 : ℝ) ≤ 1 / 2 - e := by linarith
    have c1 := mul_le_mul_of_nonneg_left cap pos
    have c2 := mul_le_mul_of_nonneg_right h1 (hg.1 (none, !i.2) (false, i))
    have s : g (none, !i.2) (false, i) ≤
        g (none, true) (false, i) + g (none, false) (false, i) :=
      bool_split (fun c => g (none, c) (false, i))
        (fun c => hg.1 (none, c) (false, i)) (!i.2)
    linarith
  have boundA : ∀ i : Fin M × Bool, v (true, i) ≤ 1 / 2 * nullMass g i + 1 / 2 := by
    intro i
    unfold nullMass
    linarith [capA i, hg.1 (none, true) (false, i), hg.1 (none, false) (false, i)]
  have boundAB : ∀ i : Fin M × Bool, v (true, i) + v (false, i) ≤
      1 / 2 * nullMass g i + (3 / 2 - e) := by
    intro i
    unfold nullMass
    linarith [capA i, capB i]
  refine ⟨?_, ?_⟩
  · have step : ∑ i : Fin M × Bool, v (true, i) ≤
        ∑ i : Fin M × Bool, (1 / 2 * nullMass g i + 1 / 2) :=
      Finset.sum_le_sum (fun i _ => boundA i)
    rw [nullMass_total g hg (1 / 2)] at step
    exact step
  · have step : ∑ i : Fin M × Bool, (v (true, i) + v (false, i)) ≤
        ∑ i : Fin M × Bool, (1 / 2 * nullMass g i + (3 / 2 - e)) :=
      Finset.sum_le_sum (fun i _ => boundAB i)
    have groups : ∑ i : Fin M × Bool, (v (true, i) + v (false, i)) =
        (∑ i : Fin M × Bool, v (true, i)) + (∑ i : Fin M × Bool, v (false, i)) := by
      rw [Finset.sum_add_distrib]
    rw [groups, nullMass_total g hg (3 / 2 - e)] at step
    exact step

/-- Choose A_i with probability w and B_i otherwise. -/
noncomputable def point {M : ℕ} (i : Fin M × Bool) (w : ℝ) (a : Label M) : ℝ :=
  if a.2 = i then cond a.1 w (1 - w) else 0

/-- Spread the action over A labels with weights p. -/
noncomputable def spread {M : ℕ} (p : Fin M × Bool → ℝ) (a : Label M) : ℝ :=
  cond a.1 (p a.2) 0

theorem ite_sum {M : ℕ} (i : Fin M × Bool) (c : ℝ) :
    ∑ k : Fin M × Bool, (if k = i then c else 0) = c := by
  simp

theorem point_nonneg {M : ℕ} (i : Fin M × Bool) (w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    ∀ a : Label M, 0 ≤ point i w a := by
  intro a
  obtain ⟨c, k⟩ := a
  show (0 : ℝ) ≤ (if k = i then cond c w (1 - w) else 0)
  by_cases h : k = i
  · rw [if_pos h]
    cases c
    · show (0 : ℝ) ≤ 1 - w
      linarith
    · show (0 : ℝ) ≤ w
      exact w0
  · exact le_of_eq (if_neg h).symm

theorem point_total {M : ℕ} (i : Fin M × Bool) (w : ℝ) :
    ∑ a, point i w a = 1 := by
  rw [split_label (point i w)]
  show ∑ k : Fin M × Bool,
    ((if k = i then w else 0) + (if k = i then 1 - w else 0)) = 1
  rw [Finset.sum_add_distrib, ite_sum i w, ite_sum i (1 - w)]
  linarith

theorem point_A {M : ℕ} (i : Fin M × Bool) (w : ℝ) : point i w (true, i) = w := by
  show (if i = i then w else 0) = w
  exact if_pos rfl

theorem point_B {M : ℕ} (i : Fin M × Bool) (w : ℝ) :
    point i w (false, i) = 1 - w := by
  show (if i = i then 1 - w else 0) = 1 - w
  exact if_pos rfl

theorem spread_nonneg {M : ℕ} (p : Fin M × Bool → ℝ) (hp : ∀ k, 0 ≤ p k) :
    ∀ a : Label M, 0 ≤ spread p a := by
  intro a
  obtain ⟨c, k⟩ := a
  cases c
  · exact le_refl (0 : ℝ)
  · exact hp k

theorem spread_total {M : ℕ} (p : Fin M × Bool → ℝ) (hp : ∑ k, p k = 1) :
    ∑ a, spread p a = 1 := by
  rw [split_label (spread p)]
  show ∑ k : Fin M × Bool, (p k + 0) = 1
  simp only [add_zero]
  exact hp

theorem half_sum (M : ℕ) (β : ℝ) (z : Bool) :
    ∑ k : Fin M × Bool, (if k.2 = z then β else 0) = (M : ℝ) * β := by
  have inner : ∑ c : Bool, (if c = z then β else 0) = β := by
    rw [Fintype.sum_bool]
    cases z <;> simp
  have outer : ∑ _m : Fin M, ∑ c : Bool, (if c = z then β else 0) = (M : ℝ) * β := by
    first
      | rw [inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      | simp [inner]
  rw [Fintype.sum_prod_type]
  exact outer

theorem indicator_bounds (p : Prop) [Decidable p] :
    0 ≤ (if p then (1 : ℝ) else 0) ∧ (if p then (1 : ℝ) else 0) ≤ 1 := by
  by_cases h : p <;> simp [h]

theorem not_self (b : Bool) : Not ((!b) = b) := by
  cases b <;> simp

/-- Unpaid rule: w on A_i at shared index i, correct private decoding, uniform A at null. -/
noncomputable def freeRule (M : ℕ) (w α : ℝ) (x : Option (Label M)) : Label M → ℝ :=
  x.elim (spread (fun _ : Fin M × Bool => α))
    (fun a => point a.2 (cond a.1 w (0 : ℝ)))

theorem freeRule_isRule (M : ℕ) (w α : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (a0 : 0 ≤ α) (total : 2 * (M : ℝ) * α = 1) : IsRule (freeRule M w α) := by
  have named : ∀ b a : Label M, 0 ≤ freeRule M w α (some b) a := by
    intro b
    obtain ⟨c, i⟩ := b
    cases c
    · exact point_nonneg i 0 (le_refl 0) zero_le_one
    · exact point_nonneg i w w0 w1
  have namedTotal : ∀ b : Label M, ∑ a, freeRule M w α (some b) a = 1 := by
    intro b
    obtain ⟨c, i⟩ := b
    cases c
    · exact point_total i 0
    · exact point_total i w
  refine ⟨?_, ?_⟩
  · intro x
    cases x
    · exact spread_nonneg (fun _ : Fin M × Bool => α) (fun _ => a0)
    · exact named _
  · intro x
    cases x
    · exact spread_total (fun _ : Fin M × Bool => α) ((const_sum M α).trans total)
    · exact namedTotal _

/-- Paid rule: decode the pair at i and guess uniformly among compatible A labels at null. -/
noncomputable def paidRule (M : ℕ) (β : ℝ) (x : Option (Label M) × Bool) :
    Label M → ℝ :=
  x.1.elim (spread (fun k : Fin M × Bool => if k.2 = x.2 then β else 0))
    (fun a => point a.2 (cond a.1 (if x.2 = a.2.2 then (1 : ℝ) else 0) (0 : ℝ)))

theorem paidRule_isRule (M : ℕ) (β : ℝ) (b0 : 0 ≤ β) (total : (M : ℝ) * β = 1) :
    IsRule (paidRule M β) := by
  have weights : ∀ (z : Bool) (k : Fin M × Bool),
      (0 : ℝ) ≤ (if k.2 = z then β else 0) := by
    intro z k
    by_cases h : k.2 = z
    · rw [if_pos h]
      exact b0
    · exact le_of_eq (if_neg h).symm
  have named : ∀ (z : Bool) (b a : Label M), 0 ≤ paidRule M β (some b, z) a := by
    intro z b
    obtain ⟨c, i⟩ := b
    cases c
    · exact point_nonneg i 0 (le_refl 0) zero_le_one
    · exact point_nonneg i (if z = i.2 then 1 else 0)
        (indicator_bounds (z = i.2)).1 (indicator_bounds (z = i.2)).2
  have namedTotal : ∀ (z : Bool) (b : Label M),
      ∑ a, paidRule M β (some b, z) a = 1 := by
    intro z b
    obtain ⟨c, i⟩ := b
    cases c
    · exact point_total i 0
    · exact point_total i (if z = i.2 then 1 else 0)
  refine ⟨?_, ?_⟩
  · intro p
    obtain ⟨x, z⟩ := p
    cases x
    · exact spread_nonneg (fun k : Fin M × Bool => if k.2 = z then β else 0) (weights z)
    · exact named z _
  · intro p
    obtain ⟨x, z⟩ := p
    cases x
    · exact spread_total (fun k : Fin M × Bool => if k.2 = z then β else 0)
        ((half_sum M β z).trans total)
    · exact namedTotal z _

theorem freeRule_A (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) (w α : ℝ)
    (i : Fin M × Bool) :
    unpaid (witness M e h0 h1) (freeRule M w α) (true, i) = 1 / 2 * α + 1 / 2 * w := by
  rw [unpaid_A]
  have a1 : freeRule M w α none (true, i) = α := rfl
  have a2 : freeRule M w α (some (true, i)) (true, i) = w := point_A i w
  rw [a1, a2]
  linarith

theorem freeRule_B (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) (w α : ℝ)
    (i : Fin M × Bool) :
    unpaid (witness M e h0 h1) (freeRule M w α) (false, i) =
      1 / 2 * (1 - w) + (1 / 2 - e) := by
  rw [unpaid_B]
  have a1 : freeRule M w α none (false, i) = 0 := rfl
  have a2 : freeRule M w α (some (true, i)) (false, i) = 1 - w := point_B i w
  have a3 : freeRule M w α (some (false, i)) (false, i) = 1 - 0 := point_B i 0
  rw [a1, a2, a3]
  linarith

theorem paidRule_A (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) (β : ℝ)
    (i : Fin M × Bool) :
    bought (witness M e h0 h1) (paidRule M β) (true, i) = 1 / 2 * β + 1 / 2 := by
  rw [paid_A]
  have a1 : paidRule M β (none, i.2) (true, i) = β := by
    show (if i.2 = i.2 then β else 0) = β
    exact if_pos rfl
  have a2 : paidRule M β (some (true, i), i.2) (true, i) = 1 := by
    have h : point i (if i.2 = i.2 then (1 : ℝ) else 0) (true, i) =
        (if i.2 = i.2 then (1 : ℝ) else 0) := point_A i _
    exact h.trans (if_pos rfl)
  rw [a1, a2]
  linarith

theorem paidRule_B (M : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) (β : ℝ)
    (i : Fin M × Bool) :
    bought (witness M e h0 h1) (paidRule M β) (false, i) = 1 - e := by
  rw [paid_B]
  have a1 : paidRule M β (none, !i.2) (false, i) = 0 := rfl
  have a2 : paidRule M β (some (true, i), !i.2) (false, i) = 1 := by
    have h : point i (if (!i.2) = i.2 then (1 : ℝ) else 0) (false, i) =
        1 - (if (!i.2) = i.2 then (1 : ℝ) else 0) := point_B i _
    refine h.trans ?_
    rw [if_neg (not_self i.2), sub_zero]
  have a3 : paidRule M β (some (false, i), !i.2) (false, i) = 1 - 0 := point_B i 0
  rw [a1, a2, a3]
  linarith

theorem freeRule_mem (M : ℕ) (hM : (M : ℝ) = 2000)
    (h0 : (0 : ℝ) ≤ 1 / 40) (h1 : (1 / 40 : ℝ) ≤ 1 / 2)
    (w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    ∃ u : Label M → ℝ, u ∈ unpaidSet (witness M (1 / 40) h0 h1) ∧
      (∀ i : Fin M × Bool, u (true, i) = 1 / 8000 + w / 2) ∧
      (∀ i : Fin M × Bool, u (false, i) = 39 / 40 - w / 2) := by
  have total : 2 * (M : ℝ) * (1 / 4000) = 1 := by
    rw [hM]
    linarith
  have rule : IsRule (freeRule M w (1 / 4000)) :=
    freeRule_isRule M w (1 / 4000) w0 w1 (by linarith) total
  refine ⟨fun h => unpaid (witness M (1 / 40) h0 h1) (freeRule M w (1 / 4000)) h,
    ⟨freeRule M w (1 / 4000), rule, fun h => rfl⟩, ?_, ?_⟩
  · intro i
    have a := freeRule_A M (1 / 40) h0 h1 w (1 / 4000) i
    exact a.trans (by linarith)
  · intro i
    have a := freeRule_B M (1 / 40) h0 h1 w (1 / 4000) i
    exact a.trans (by linarith)

theorem paidRule_mem (M : ℕ) (hM : (M : ℝ) = 2000)
    (h0 : (0 : ℝ) ≤ 1 / 40) (h1 : (1 / 40 : ℝ) ≤ 1 / 2) :
    ∃ v : Label M → ℝ, v ∈ paidSet (witness M (1 / 40) h0 h1) ∧
      (∀ i : Fin M × Bool, v (true, i) = 2001 / 4000) ∧
      (∀ i : Fin M × Bool, v (false, i) = 39 / 40) := by
  have total : (M : ℝ) * (1 / 2000) = 1 := by
    rw [hM]
    linarith
  have rule : IsRule (paidRule M (1 / 2000)) :=
    paidRule_isRule M (1 / 2000) (by linarith) total
  refine ⟨fun h => bought (witness M (1 / 40) h0 h1) (paidRule M (1 / 2000)) h,
    ⟨paidRule M (1 / 2000), rule, fun h => rfl⟩, ?_, ?_⟩
  · intro i
    have a := paidRule_A M (1 / 40) h0 h1 (1 / 2000) i
    exact a.trans (by linarith)
  · intro i
    have a := paidRule_B M (1 / 40) h0 h1 (1 / 2000) i
    exact a.trans (by linarith)

/-- Exact optima and rates, with attainment and matching lower bounds. The size enters
    through its real value so that no finite sum is ever enumerated. -/
theorem witness_values (M : ℕ) (hM : (M : ℝ) = 2000)
    (h0 : (0 : ℝ) ≤ 1 / 40) (h1 : (1 / 40 : ℝ) ≤ 1 / 2) :
    IsGreatest (levels (unpaidSet (witness M (1 / 40) h0 h1))) (7801 / 16000) ∧
    IsGreatest (levels (paidSet (witness M (1 / 40) h0 h1))) (2001 / 4000) ∧
    IsLeast (jointRates (unpaidSet (witness M (1 / 40) h0 h1))
      (paidSet (witness M (1 / 40) h0 h1)) (1 / 2)) (199 / 4001) ∧
    IsLeast (slackRates (unpaidSet (witness M (1 / 40) h0 h1))
      (paidSet (witness M (1 / 40) h0 h1))
      (7801 / 16000) (2001 / 4000) (1 / 2) (1 / 100)) (39 / 43) := by
  obtain ⟨v, hv, vA, vB⟩ := paidRule_mem M hM h0 h1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu, uA, uB⟩ := freeRule_mem M hM h0 h1 (7799 / 8000)
      (by linarith) (by linarith)
    refine ⟨u, hu, ?_⟩
    intro h
    obtain ⟨c, i⟩ := h
    cases c
    · linarith [uB i]
    · linarith [uA i]
  · intro c hc
    obtain ⟨u, hu, hcu⟩ := hc
    have b := unpaid_budget M (1 / 40) h0 h1 u hu
    have sA : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, u (true, i) :=
      sum_floor M c (fun i => u (true, i)) (fun i => hcu (true, i))
    have sB : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, u (false, i) :=
      sum_floor M c (fun i => u (false, i)) (fun i => hcu (false, i))
    rw [hM] at b sA sB
    linarith
  · refine ⟨v, hv, ?_⟩
    intro h
    obtain ⟨c, i⟩ := h
    cases c
    · linarith [vB i]
    · linarith [vA i]
  · intro c hc
    obtain ⟨v', hv', hcv⟩ := hc
    have b := (paid_budget M (1 / 40) h0 h1 v' hv').1
    have sA : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, v' (true, i) :=
      sum_floor M c (fun i => v' (true, i)) (fun i => hcv (true, i))
    rw [hM] at b sA
    linarith
  · obtain ⟨u, hu, uA, uB⟩ := freeRule_mem M hM h0 h1 (76019 / 76040)
      (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, u, hu, v, hv, ?_⟩
    intro h
    obtain ⟨c, i⟩ := h
    cases c
    · linarith [uB i, vB i]
    · linarith [uA i, vA i]
  · intro q hq
    obtain ⟨q0, q1, u, hu, v', hv', hmix⟩ := hq
    have bu := unpaid_budget M (1 / 40) h0 h1 u hu
    have bv := (paid_budget M (1 / 40) h0 h1 v' hv').2
    have cA : 2 * (M : ℝ) * (1 / 2) ≤
        (1 - q) * (∑ i : Fin M × Bool, u (true, i)) +
          q * (∑ i : Fin M × Bool, v' (true, i)) :=
      sum_constraint M (1 / 2) q (fun i => u (true, i)) (fun i => v' (true, i))
        (fun i => hmix (true, i))
    have cB : 2 * (M : ℝ) * (1 / 2) ≤
        (1 - q) * (∑ i : Fin M × Bool, u (false, i)) +
          q * (∑ i : Fin M × Bool, v' (false, i)) :=
      sum_constraint M (1 / 2) q (fun i => u (false, i)) (fun i => v' (false, i))
        (fun i => hmix (false, i))
    rw [hM] at bu bv cA cB
    have mu := mul_le_mul_of_nonneg_left bu (sub_nonneg.mpr q1)
    have mv := mul_le_mul_of_nonneg_left bv q0
    linarith
  · obtain ⟨u, hu, uA, uB⟩ := freeRule_mem M hM h0 h1 (7959 / 8000)
      (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, u, hu, v, hv, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨c, i⟩ := h
      cases c
      · linarith [uB i]
      · linarith [uA i]
    · intro h
      obtain ⟨c, i⟩ := h
      cases c
      · linarith [vB i]
      · linarith [vA i]
    · intro h
      obtain ⟨c, i⟩ := h
      cases c
      · linarith [uB i, vB i]
      · linarith [uA i, vA i]
  · intro r hr
    obtain ⟨r0, r1, u, hu, v', hv', fu, _, hmix⟩ := hr
    have bu := unpaid_budget M (1 / 40) h0 h1 u hu
    have bv := (paid_budget M (1 / 40) h0 h1 v' hv').1
    have sB : 2 * (M : ℝ) * (7801 / 16000 - 1 / 100) ≤
        ∑ i : Fin M × Bool, u (false, i) :=
      sum_floor M (7801 / 16000 - 1 / 100) (fun i => u (false, i))
        (fun i => fu (false, i))
    have cA : 2 * (M : ℝ) * (1 / 2) ≤
        (1 - r) * (∑ i : Fin M × Bool, u (true, i)) +
          r * (∑ i : Fin M × Bool, v' (true, i)) :=
      sum_constraint M (1 / 2) r (fun i => u (true, i)) (fun i => v' (true, i))
        (fun i => hmix (true, i))
    rw [hM] at bu bv sB cA
    have cap : (∑ i : Fin M × Bool, u (true, i)) ≤ 7961 / 4 := by linarith
    have mu := mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr r1)
    have mv := mul_le_mul_of_nonneg_left bv r0
    linarith

theorem error_nonneg : (0 : ℝ) ≤ 1 / 40 := by linarith

theorem error_le_half : (1 / 40 : ℝ) ≤ 1 / 2 := by linarith

/-- The recorded parameters: N = 4000 indices, 8000 states, e = 1/40, t = 1/2, η = 1/100. -/
theorem recorded_family_values :
    (IsGreatest (levels (unpaidSet (witness 2000 (1 / 40) error_nonneg error_le_half)))
        (7801 / 16000) ∧
      IsGreatest (levels (paidSet (witness 2000 (1 / 40) error_nonneg error_le_half)))
        (2001 / 4000) ∧
      IsLeast (jointRates (unpaidSet (witness 2000 (1 / 40) error_nonneg error_le_half))
        (paidSet (witness 2000 (1 / 40) error_nonneg error_le_half)) (1 / 2))
        (199 / 4001) ∧
      IsLeast (slackRates (unpaidSet (witness 2000 (1 / 40) error_nonneg error_le_half))
        (paidSet (witness 2000 (1 / 40) error_nonneg error_le_half))
        (7801 / 16000) (2001 / 4000) (1 / 2) (1 / 100)) (39 / 43)) ∧
    (39 / 43 : ℝ) / (199 / 4001) = 156039 / 8557 :=
  ⟨witness_values 2000 (by simp) error_nonneg error_le_half, by
    have d : (0 : ℝ) < 199 / 4001 := by linarith
    exact (div_eq_iff d.ne').2 (by linarith)⟩

/-! Fixed-target bound and a sharp family with a noiseless paid bit.
    No indexed prior theorem is used or adapted in this part. -/

theorem positive_factor {r d : ℝ} (hd : 0 < d) (h : 0 < r * d) : 0 < r := by
  apply Classical.byContradiction
  intro neg
  have k := mul_le_mul_of_nonneg_right (not_lt.mp neg) (le_of_lt hd)
  linarith only [h, k]

theorem cancel_le {a b d : ℝ} (hd : 0 < d) (h : d * a ≤ d * b) : a ≤ b := by
  apply Classical.byContradiction
  intro neg
  have k := mul_lt_mul_of_pos_left (not_le.mp neg) hd
  linarith only [h, k]

theorem cancel_lt {a b d : ℝ} (hd : 0 < d) (h : d * a < d * b) : a < b := by
  apply Classical.byContradiction
  intro neg
  have k := mul_le_mul_of_nonneg_left (not_lt.mp neg) (le_of_lt hd)
  linarith only [h, k]

/-- Algebra behind the fixed-target bound. The split on η ≤ t * y avoids square roots. -/
theorem envelope {y t η m : ℝ} (hη : 0 < η) (hηt : η < t) (hty : t ≤ y) (y1 : y ≤ 1)
    (mt : t ≤ m) (mn : 1 - t + η ≤ m) :
    η * ((1 - t) * y) ≤ m * (y * (y - t) + η * (1 - y)) := by
  have ypos : 0 < y := by linarith
  have z0 : 0 ≤ y - t := by linarith
  have G0 : 0 ≤ y * (y - t) + η * (1 - y) :=
    add_nonneg (mul_nonneg (le_of_lt ypos) z0)
      (mul_nonneg (le_of_lt hη) (sub_nonneg.mpr y1))
  by_cases big : η ≤ t * y
  · have k1 := mul_le_mul_of_nonneg_right mt G0
    have k2 := mul_nonneg z0 (sub_nonneg.mpr big)
    linarith only [k1, k2]
  · have small : t * y < η := not_le.mp big
    have t1 : 0 ≤ 1 - t := by linarith
    have m0 : 0 ≤ m := by linarith
    have n0 : 0 ≤ 1 - t + η := by linarith
    have k1 := mul_nonneg (sub_nonneg.mpr y1) (le_of_lt (sub_pos.mpr small))
    have k2 := mul_nonneg m0 k1
    have k3 := mul_nonneg (le_of_lt (sub_pos.mpr hηt)) t1
    have k4 := mul_le_mul_of_nonneg_right hty n0
    have k5 := mul_le_mul_of_nonneg_left mn (le_of_lt ypos)
    have k6 : η ≤ y * m := by linarith only [k3, k4, k5]
    have k7 := mul_le_mul_of_nonneg_right k6 (mul_nonneg t1 (le_of_lt ypos))
    linarith only [k2, k7]

/-- Policy conversion with a purchase rate tuned to the target. With b = η / y and
    G = y * (y - t) + η * (1 - y), an eligible joint rule is converted at rate
    r = q * (1 - t) * y / (q * (1 - t) * y + (1 - q) * G). -/
theorem target_transfer {H : Type} [Nonempty H] (U V : Set (H → ℝ))
    (hV : ∀ v : H → ℝ, v ∈ V → ∀ h, 0 ≤ v h ∧ v h ≤ 1)
    (mix : ∀ v : H → ℝ, v ∈ V → ∀ v' : H → ℝ, v' ∈ V → ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      (fun h => (1 - b) * v h + b * v' h) ∈ V)
    {x y t η q m n : ℝ} (hη : 0 < η) (gap : 0 < y - η) (ht1 : t < 1) (m0 : 0 ≤ m)
    (env : n * ((1 - t) * y) ≤ m * (y * (y - t) + η * (1 - y)))
    (cost : Not (∀ u : H → ℝ, u ∈ U → ∀ h, x - η ≤ u h) →
      η ≤ q * (1 - t + η) → n ≤ q * m)
    (hx : ∃ u : H → ℝ, u ∈ U ∧ ∀ h, x ≤ u h)
    (hy : ∃ v : H → ℝ, v ∈ V ∧ ∀ h, y ≤ v h)
    (hxt : x < t) (hty : t ≤ y) (hq : q ∈ jointRates U V t) :
    ∃ r : ℝ, r ∈ slackRates U V x y t η ∧ r * n ≤ q * m := by
  have full := one_mem_slack U V hη hx hy hty
  obtain ⟨w, hw, hwy⟩ := hy
  obtain ⟨q0, q1, u, hu, v, hv, hmix⟩ := hq
  have h0 : H := Classical.arbitrary H
  have y1 : y ≤ 1 := le_trans (hwy h0) (hV w hw h0).2
  by_cases eligible : ∀ h, x - η ≤ u h
  · have ypos : 0 < y := by linarith only [hη, gap]
    have Gpos : 0 < y * (y - t) + η * (1 - y) := by
      have k1 := mul_nonneg (sub_nonneg.mpr hty) (le_of_lt gap)
      have k2 := mul_pos hη (sub_pos.mpr ht1)
      linarith only [k1, k2]
    have Pge : y * (y - t) + η * (1 - y) ≤
        q * ((1 - t) * y) + (1 - q) * (y * (y - t) + η * (1 - y)) := by
      have k := mul_nonneg q0 (mul_nonneg (le_of_lt gap) (sub_nonneg.mpr y1))
      linarith only [k]
    have Ppos : 0 < q * ((1 - t) * y) + (1 - q) * (y * (y - t) + η * (1 - y)) :=
      lt_of_lt_of_le Gpos Pge
    have num0 : 0 ≤ q * ((1 - t) * y) :=
      mul_nonneg q0 (mul_nonneg (le_of_lt (sub_pos.mpr ht1)) (le_of_lt ypos))
    have rest : 0 ≤ (1 - q) * (y * (y - t) + η * (1 - y)) :=
      mul_nonneg (sub_nonneg.mpr q1) (le_of_lt Gpos)
    obtain ⟨b, hb⟩ := exists_quotient η y ypos.ne'
    obtain ⟨r, hr⟩ := exists_quotient (q * ((1 - t) * y))
      (q * ((1 - t) * y) + (1 - q) * (y * (y - t) + η * (1 - y))) Ppos.ne'
    have b0 : 0 < b := positive_factor ypos (by rw [hb]; exact hη)
    have b1 : b ≤ 1 := cancel_le ypos (by linarith only [hb, gap])
    have r0 : 0 ≤ r := cancel_le Ppos (by linarith only [hr, num0])
    have r1 : r ≤ 1 := cancel_le Ppos (by linarith only [hr, rest])
    refine ⟨r, ⟨r0, r1, u, hu, fun h => (1 - b) * w h + b * v h,
      mix w hw v hv b (le_of_lt b0) b1, eligible, ?_, ?_⟩, ?_⟩
    · intro h
      show y - η ≤ (1 - b) * w h + b * v h
      have k1 := mul_le_mul_of_nonneg_left (hwy h) (sub_nonneg.mpr b1)
      have k2 := mul_nonneg (le_of_lt b0) (hV v hv h).1
      linarith only [k1, k2, hb]
    · intro h
      show t ≤ (1 - r) * u h + r * ((1 - b) * w h + b * v h)
      have cw : 0 ≤ q * ((1 - t) * (y - η)) :=
        mul_nonneg q0 (mul_nonneg (le_of_lt (sub_pos.mpr ht1)) (le_of_lt gap))
      have cv : 0 ≤ q * ((y - t) * (y - η)) :=
        mul_nonneg q0 (mul_nonneg (sub_nonneg.mpr hty) (le_of_lt gap))
      have e1 : r * (q * ((1 - t) * y) + (1 - q) * (y * (y - t) + η * (1 - y))) *
            (-(u h) + (1 - b) * w h + b * v h) =
          q * ((1 - t) * y) * (-(u h) + (1 - b) * w h + b * v h) := by
        rw [hr]
      have e2 : b * y * (q * (1 - t) * (v h - w h)) =
          η * (q * (1 - t) * (v h - w h)) := by
        rw [hb]
      have k1 := mul_le_mul_of_nonneg_left (hmix h) (le_of_lt Gpos)
      have k2 := mul_le_mul_of_nonneg_left (hwy h) cw
      have k3 := mul_le_mul_of_nonneg_left (hV v hv h).2 cv
      have scaled : (q * ((1 - t) * y) + (1 - q) * (y * (y - t) + η * (1 - y))) * t ≤
          (q * ((1 - t) * y) + (1 - q) * (y * (y - t) + η * (1 - y))) *
            ((1 - r) * u h + r * ((1 - b) * w h + b * v h)) := by
        linarith only [e1, e2, k1, k2, k3]
      exact cancel_le Ppos scaled
    · have k1 := mul_le_mul_of_nonneg_left Pge m0
      have k2 := mul_le_mul_of_nonneg_left (le_trans env k1) q0
      have e1 : r * (q * ((1 - t) * y) + (1 - q) * (y * (y - t) + η * (1 - y))) * n =
          q * ((1 - t) * y) * n := by
        rw [hr]
      exact cancel_le Ppos (by linarith only [k2, e1])
  · obtain ⟨h1, hh1⟩ := not_forall.mp eligible
    have low : u h1 < x - η := not_le.mp hh1
    have a1 := mul_le_mul_of_nonneg_left (le_of_lt low) (sub_nonneg.mpr q1)
    have a2 := mul_le_mul_of_nonneg_left (le_of_lt hxt) (sub_nonneg.mpr q1)
    have a3 := mul_le_mul_of_nonneg_left (hV v hv h1).2 q0
    have a4 := hmix h1
    have k := cost (fun all => eligible (all u hu)) (by linarith only [a1, a2, a3, a4])
    refine ⟨1, full, ?_⟩
    linarith only [k]

/-- Fixed-target upper bound. Unlike separate_slack_law it does not involve y. -/
theorem target_slack_law {H W O Z A : Type} [Fintype W] [Fintype A] [Nonempty H]
    (E : Experiment H W O Z A) {x y t η j s : ℝ}
    (hη : 0 < η) (hηt : η < t) (ht1 : t < 1)
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y)
    (hxt : x < t) (hty : t ≤ y)
    (hj : IsGLB (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsGLB (slackRates (unpaidSet E) (paidSet E) x y t η) s) :
    s / j ≤ max t (1 - t + η) / η := by
  have jpos : 0 < j := (separate_slack_law E hη hx hy hxt hty hj hs).1
  have Kpos : 0 < max t (1 - t + η) :=
    lt_of_lt_of_le (lt_trans hη hηt) (le_max_left _ _)
  have move : ∀ q : ℝ, q ∈ jointRates (unpaidSet E) (paidSet E) t →
      s * η ≤ q * max t (1 - t + η) := by
    intro q hq
    have q0 : 0 ≤ q := by
      obtain ⟨q0, _⟩ := hq
      exact q0
    have y1 : y ≤ 1 := by
      obtain ⟨w, hw, hwy⟩ := hy.1
      exact le_trans (hwy (Classical.arbitrary H)) (paid_bounds E w hw _).2
    obtain ⟨r, hr, cost⟩ := target_transfer (unpaidSet E) (paidSet E)
      (fun v hv h => paid_bounds E v hv h)
      (fun v hv v' hv' b b0 b1 => paid_mix E v v' hv hv' b b0 b1)
      hη (by linarith only [hηt, hty]) ht1 (le_of_lt Kpos)
      (envelope hη hηt hty y1 (le_max_left _ _) (le_max_right _ _))
      (fun _ k => le_trans k (mul_le_mul_of_nonneg_left (le_max_right _ _) q0))
      hx.1 hy.1 hxt hty hq
    have sr : s ≤ r := hs.1 hr
    exact le_trans (mul_le_mul_of_nonneg_right sr (le_of_lt hη)) cost
  exact ratio_bound jpos hη (scale_lower Kpos hj move)

/-- Upper bound for targets at or below the slack η = z * z. It rests on
    y * (y - t) + η * (1 - y) - y * (2 * z - η - t) = (y - z) * (y - z). -/
theorem low_slack_law {H W O Z A : Type} [Fintype W] [Fintype A] [Nonempty H]
    (E : Experiment H W O Z A) {x y t z j s : ℝ}
    (z0 : 0 < z) (z1 : z < 1) (htz : t ≤ z * z)
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y)
    (hxt : x < t) (hty : t ≤ y)
    (hj : IsGLB (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsGLB (slackRates (unpaidSet E) (paidSet E) x y t (z * z)) s) :
    s / j ≤ (1 - t) / (2 * z - z * z - t) := by
  have hη : 0 < z * z := mul_pos z0 z0
  have zz := mul_pos z0 (sub_pos.mpr z1)
  have Dpos : 0 < 2 * z - z * z - t := by linarith only [zz, htz]
  have ht1 : t < 1 := by linarith only [zz, htz, z1]
  have c0 : 0 ≤ 1 - t := le_of_lt (sub_pos.mpr ht1)
  have jpos : 0 < j := (separate_slack_law E hη hx hy hxt hty hj hs).1
  have floor : ∀ u : H → ℝ, u ∈ unpaidSet E → ∀ h, x - z * z ≤ u h := by
    intro u hu h
    linarith only [(unpaid_bounds E u hu h).1, hxt, htz]
  have move : ∀ q : ℝ, q ∈ jointRates (unpaidSet E) (paidSet E) t →
      s * (2 * z - z * z - t) ≤ q * (1 - t) := by
    intro q hq
    by_cases big : z * z < y
    · have env : (2 * z - z * z - t) * ((1 - t) * y) ≤
          (1 - t) * (y * (y - t) + z * z * (1 - y)) := by
        have k := mul_nonneg c0 (mul_self_nonneg (y - z))
        linarith only [k]
      obtain ⟨r, hr, cost⟩ := target_transfer (unpaidSet E) (paidSet E)
        (fun v hv h => paid_bounds E v hv h)
        (fun v hv v' hv' b b0 b1 => paid_mix E v v' hv hv' b b0 b1)
        hη (sub_pos.mpr big) ht1 c0 env (fun bad _ => (bad floor).elim)
        hx.1 hy.1 hxt hty hq
      exact le_trans (mul_le_mul_of_nonneg_right (hs.1 hr) (le_of_lt Dpos)) cost
    · obtain ⟨q0, q1, u, hu, v, hv, hmix⟩ := hq
      have paidFloor : ∀ h, y - z * z ≤ v h := by
        intro h
        linarith only [(paid_bounds E v hv h).1, not_lt.mp big]
      have sq : s ≤ q := hs.1 ⟨q0, q1, u, hu, v, hv, floor u hu, paidFloor, hmix⟩
      have k1 := mul_le_mul_of_nonneg_right sq (le_of_lt Dpos)
      have k2 := mul_nonneg q0 (mul_self_nonneg (1 - z))
      linarith only [k1, k2]
  exact ratio_bound jpos Dpos (scale_lower (sub_pos.mpr ht1) hj move)

/-- Penalties s / j realized by finite experiments at target t with branch slack η. -/
def ratios (t η : ℝ) : Set ℝ :=
  setOf (fun ρ : ℝ => ∃ (H W O Z A : Type) (_ : Fintype H) (_ : Fintype W)
    (_ : Fintype O) (_ : Fintype Z) (_ : Fintype A) (_ : Nonempty H)
    (E : Experiment H W O Z A) (x y j s : ℝ),
    IsGreatest (levels (unpaidSet E)) x ∧ IsGreatest (levels (paidSet E)) y ∧
      x < t ∧ t ≤ y ∧ IsGLB (jointRates (unpaidSet E) (paidSet E) t) j ∧
      IsGLB (slackRates (unpaidSet E) (paidSet E) x y t η) s ∧ ρ = s / j)

theorem ratio_mem {H W O Z A : Type} [fH : Fintype H] [fW : Fintype W] [fO : Fintype O]
    [fZ : Fintype Z] [fA : Fintype A] [nH : Nonempty H]
    (E : Experiment H W O Z A) {x y t η j s : ℝ}
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y)
    (hxt : x < t) (hty : t ≤ y)
    (hj : IsGLB (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsGLB (slackRates (unpaidSet E) (paidSet E) x y t η) s) :
    s / j ∈ ratios t η :=
  ⟨H, W, O, Z, A, fH, fW, fO, fZ, fA, nH, E, x, y, j, s, hx, hy, hxt, hty, hj, hs, rfl⟩

theorem glb_exists {S : Set ℝ} (low : ∀ q : ℝ, q ∈ S → 0 ≤ q) {a : ℝ} (ha : a ∈ S) :
    ∃ g : ℝ, IsGLB S g := by
  have ne : Set.Nonempty S := ⟨a, ha⟩
  have bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    intro q hq
    exact low q hq
  first
    | exact ⟨sInf S, isGLB_csInf ne bdd⟩
    | exact Real.exists_isGLB ne bdd
    | exact ⟨sInf S, Real.isGLB_sInf ne bdd⟩

/-- Both purchase infima exist once the branch optima are attained. Zero slack is allowed. -/
theorem rates_exist {H : Type} (U V : Set (H → ℝ)) {x y t η : ℝ} (hη : 0 ≤ η)
    (hx : ∃ u : H → ℝ, u ∈ U ∧ ∀ h, x ≤ u h)
    (hy : ∃ v : H → ℝ, v ∈ V ∧ ∀ h, y ≤ v h) (hty : t ≤ y) :
    (∃ j : ℝ, IsGLB (jointRates U V t) j) ∧
      ∃ s : ℝ, IsGLB (slackRates U V x y t η) s := by
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨v, hv, hvy⟩ := hy
  have single : (1 : ℝ) ∈ jointRates U V t := by
    refine ⟨zero_le_one, le_refl 1, u, hu, v, hv, ?_⟩
    intro h
    linarith [hvy h]
  have both : (1 : ℝ) ∈ slackRates U V x y t η := by
    refine ⟨zero_le_one, le_refl 1, u, hu, v, hv, ?_, ?_, ?_⟩
    · intro h
      linarith [hux h]
    · intro h
      linarith [hvy h]
    · intro h
      linarith [hvy h]
  refine ⟨glb_exists ?_ single, glb_exists ?_ both⟩
  · intro q hq
    obtain ⟨q0, _⟩ := hq
    exact q0
  · intro r hr
    obtain ⟨r0, _⟩ := hr
    exact r0

/-- Parameter region of the sharp family. -/
def Admissible (t h β : ℝ) : Prop :=
  0 ≤ h ∧ h ≤ t ∧ t ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1

/-- Sample none is the null symbol, some true the shared index, some false the private
    identifier. A states use 1 - t, h, t - h. B states use 0, 1 - β, β. -/
noncomputable def tightWt {I : Type} (t h β : ℝ) (s : Bool × I) (k : Option Bool) : ℝ :=
  k.elim (cond s.1 (1 - t) (0 : ℝ))
    (fun b => cond b (cond s.1 h (1 - β)) (cond s.1 (t - h) β))

/-- some (none, i) is shared index i, and some (some c, i) identifies the state (c, i). -/
def tightObs {I : Type} (s : Bool × I) (k : Option Bool) : Option (Option Bool × I) :=
  k.map (fun b => ((cond b none (some s.1) : Option Bool), s.2))

/-- The noiseless paid bit tells A states from B states. -/
def tightBit {I : Type} (s : Bool × I) (_ : Option Bool) : Bool := s.1

theorem tightWt_nonneg {I : Type} (t h β : ℝ) (hp : Admissible t h β) :
    ∀ (s : Bool × I) (k : Option Bool), 0 ≤ tightWt t h β s k := by
  obtain ⟨h0, ht, t1, b0, b1⟩ := hp
  intro s k
  obtain ⟨c, i⟩ := s
  have null : 0 ≤ tightWt t h β (c, i) none := by
    cases c
    · show (0 : ℝ) ≤ 0
      exact le_refl (0 : ℝ)
    · show (0 : ℝ) ≤ 1 - t
      linarith
  have named : ∀ b : Bool, 0 ≤ tightWt t h β (c, i) (some b) := by
    intro b
    cases c
    · cases b
      · show (0 : ℝ) ≤ β
        exact b0
      · show (0 : ℝ) ≤ 1 - β
        linarith
    · cases b
      · show (0 : ℝ) ≤ t - h
        linarith
      · show (0 : ℝ) ≤ h
        exact h0
  cases k
  · exact null
  · exact named _

theorem tightWt_total {I : Type} (t h β : ℝ) :
    ∀ s : Bool × I, ∑ k, tightWt t h β s k = 1 := by
  intro s
  obtain ⟨c, i⟩ := s
  rw [sum_three]
  cases c
  · show (0 : ℝ) + ((1 - β) + β) = 1
    linarith
  · show (1 - t) + (h + (t - h)) = 1
    linarith

noncomputable def tight (M : ℕ) (t h β : ℝ) (hp : Admissible t h β) :
    Experiment (Label M) (Option Bool) (Option (Option Bool × (Fin M × Bool))) Bool
      (Label M) :=
  Experiment.mk (tightWt t h β) (tightWt_nonneg t h β hp) (tightWt_total t h β)
    tightObs tightBit (same M) (fun s => ⟨s, by simp [same]⟩)

theorem tight_unpaid_A (M : ℕ) (t h β : ℝ) (hp : Admissible t h β)
    (f : Option (Option Bool × (Fin M × Bool)) → Label M → ℝ) (i : Fin M × Bool) :
    unpaid (tight M t h β hp) f (true, i) =
      (1 - t) * f none (true, i) +
        (h * f (some (none, i)) (true, i) +
          (t - h) * f (some (some true, i)) (true, i)) := by
  have expand : unpaid (tight M t h β hp) f (true, i) =
      (1 - t) * hit (same M) (f none) (true, i) +
        (h * hit (same M) (f (some (none, i))) (true, i) +
          (t - h) * hit (same M) (f (some (some true, i))) (true, i)) :=
    sum_three (fun k => tightWt t h β (true, i) k *
      hit (same M) (f (tightObs (true, i) k)) (true, i))
  rw [expand]
  simp only [hit_same]

theorem tight_unpaid_B (M : ℕ) (t h β : ℝ) (hp : Admissible t h β)
    (f : Option (Option Bool × (Fin M × Bool)) → Label M → ℝ) (i : Fin M × Bool) :
    unpaid (tight M t h β hp) f (false, i) =
      0 * f none (false, i) +
        ((1 - β) * f (some (none, i)) (false, i) +
          β * f (some (some false, i)) (false, i)) := by
  have expand : unpaid (tight M t h β hp) f (false, i) =
      0 * hit (same M) (f none) (false, i) +
        ((1 - β) * hit (same M) (f (some (none, i))) (false, i) +
          β * hit (same M) (f (some (some false, i))) (false, i)) :=
    sum_three (fun k => tightWt t h β (false, i) k *
      hit (same M) (f (tightObs (false, i) k)) (false, i))
  rw [expand]
  simp only [hit_same]

theorem tight_paid_A (M : ℕ) (t h β : ℝ) (hp : Admissible t h β)
    (g : Option (Option Bool × (Fin M × Bool)) × Bool → Label M → ℝ)
    (i : Fin M × Bool) :
    bought (tight M t h β hp) g (true, i) =
      (1 - t) * g (none, true) (true, i) +
        (h * g (some (none, i), true) (true, i) +
          (t - h) * g (some (some true, i), true) (true, i)) := by
  have expand : bought (tight M t h β hp) g (true, i) =
      (1 - t) * hit (same M) (g (none, true)) (true, i) +
        (h * hit (same M) (g (some (none, i), true)) (true, i) +
          (t - h) * hit (same M) (g (some (some true, i), true)) (true, i)) :=
    sum_three (fun k => tightWt t h β (true, i) k *
      hit (same M) (g (tightObs (true, i) k, tightBit (true, i) k)) (true, i))
  rw [expand]
  simp only [hit_same]

theorem tight_paid_B (M : ℕ) (t h β : ℝ) (hp : Admissible t h β)
    (g : Option (Option Bool × (Fin M × Bool)) × Bool → Label M → ℝ)
    (i : Fin M × Bool) :
    bought (tight M t h β hp) g (false, i) =
      0 * g (none, false) (false, i) +
        ((1 - β) * g (some (none, i), false) (false, i) +
          β * g (some (some false, i), false) (false, i)) := by
  have expand : bought (tight M t h β hp) g (false, i) =
      0 * hit (same M) (g (none, false)) (false, i) +
        ((1 - β) * hit (same M) (g (some (none, i), false)) (false, i) +
          β * hit (same M) (g (some (some false, i), false)) (false, i)) :=
    sum_three (fun k => tightWt t h β (false, i) k *
      hit (same M) (g (tightObs (false, i) k, tightBit (false, i) k)) (false, i))
  rw [expand]
  simp only [hit_same]

theorem rule_le_one {X A : Type} [Fintype A] {d : X → A → ℝ} (hd : IsRule d)
    (x : X) (a : A) : d x a ≤ 1 := by
  have one : d x a ≤ ∑ b, d x b :=
    Finset.single_le_sum (s := Finset.univ) (f := fun b : A => d x b)
      (fun b _ => hd.1 x b) (Finset.mem_univ a)
  have total := hd.2 x
  linarith only [one, total]

/-! Compactness of the rule sets gives attained branch optima for every experiment. -/

theorem coordinate {X A : Type} (x : X) (a : A) :
    Continuous (fun d : X → A → ℝ => d x a) :=
  (continuous_apply a).comp (continuous_apply x)

theorem sum_cont {T I : Type} [TopologicalSpace T] [Fintype I] (F : I → T → ℝ)
    (h : ∀ i, Continuous (F i)) : Continuous (fun d => ∑ i, F i d) := by
  first
    | exact continuous_finset_sum _ (fun i _ => h i)
    | exact continuous_finsetSum _ (fun i _ => h i)

theorem floor_closed {T I : Type} [TopologicalSpace T] (c : ℝ) (g : I → T → ℝ)
    (hg : ∀ i, Continuous (g i)) : IsClosed (setOf (fun d => ∀ i, c ≤ g i d)) := by
  have inter : IsClosed (Set.iInter (fun i : I => Set.preimage (g i) (Set.Ici c))) :=
    isClosed_iInter (fun i => by
      first
        | exact isClosed_Ici.preimage (hg i)
        | exact isClosed_le continuous_const (hg i))
  have e : Set.iInter (fun i : I => Set.preimage (g i) (Set.Ici c)) =
      setOf (fun d => ∀ i, c ≤ g i d) := by
    apply Set.ext
    intro d
    refine ⟨fun hd i => ?_, fun hd => Set.mem_iInter.mpr (fun i => hd i)⟩
    exact Set.mem_iInter.mp hd i
  rw [← e]
  exact inter

theorem compact_congr {T : Type} [TopologicalSpace T] {S R : Set T} (hS : IsCompact S)
    (h : ∀ u, u ∈ S ↔ u ∈ R) : IsCompact R := by
  rw [← Set.ext h]
  exact hS

theorem rules_compact (X A : Type) [Fintype A] :
    IsCompact (setOf (fun d : X → A → ℝ => IsRule d)) := by
  have box : IsCompact (Set.pi Set.univ (fun _ : X =>
      Set.pi Set.univ (fun _ : A => Set.Icc (0 : ℝ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have sums : ∀ x : X, Continuous (fun d : X → A → ℝ => ∑ a, d x a) := fun x =>
    sum_cont (fun (a : A) (d : X → A → ℝ) => d x a) (fun a => coordinate x a)
  have pos := floor_closed 0 (fun (p : X × A) (d : X → A → ℝ) => d p.1 p.2)
    (fun p => coordinate p.1 p.2)
  refine compact_congr (box.inter_right (pos.inter ((floor_closed 1 _ sums).inter
    (floor_closed (-1) _ (fun x => (sums x).neg))))) (fun d => ⟨?_, ?_⟩)
  · intro hd
    obtain ⟨_, p, s1, s2⟩ := hd
    show IsRule d
    exact ⟨fun x a => p (x, a),
      fun x => le_antisymm (neg_le_neg_iff.mp (s2 x)) (s1 x)⟩
  · intro hd
    have rule : IsRule d := hd
    exact ⟨fun x _ a _ => ⟨rule.1 x a, rule_le_one rule x a⟩,
      fun p => rule.1 p.1 p.2, fun x => le_of_eq (rule.2 x).symm,
      fun x => neg_le_neg_iff.mpr (le_of_eq (rule.2 x))⟩

theorem hit_cont {H X A : Type} [Fintype A] (ok : H → A → Bool) (x : X) (h : H) :
    Continuous (fun d : X → A → ℝ => hit ok (d x) h) := by
  have cell : ∀ (b : Bool) (a : A),
      Continuous (fun d : X → A → ℝ => if b then d x a else 0) := by
    intro b a
    cases b
    · exact (continuous_const : Continuous (fun _ : X → A → ℝ => (0 : ℝ))).congr
        (fun d => by simp)
    · exact (coordinate x a).congr (fun d => by simp)
  show Continuous (fun d : X → A → ℝ => ∑ a, if ok h a then d x a else 0)
  exact sum_cont (fun (a : A) (d : X → A → ℝ) => if ok h a then d x a else 0)
    (fun a => cell (ok h a) a)

/-- Success vectors of all randomized rules form a compact set. -/
theorem image_compact {H W X A : Type} [Fintype W] [Fintype A] (w : H → W → ℝ)
    (ok : H → A → Bool) (o : H → W → X) :
    IsCompact (setOf (fun u : H → ℝ => ∃ d : X → A → ℝ, IsRule d ∧
      ∀ h, u h = ∑ k, w h k * hit ok (d (o h k)) h)) := by
  have cont : Continuous (fun (d : X → A → ℝ) (h : H) =>
      ∑ k, w h k * hit ok (d (o h k)) h) := by
    refine continuous_pi (fun h => ?_)
    exact sum_cont (fun (k : W) (d : X → A → ℝ) => w h k * hit ok (d (o h k)) h)
      (fun k => continuous_const.mul (hit_cont ok (o h k) h))
  refine compact_congr ((rules_compact X A).image cont) (fun u => ⟨?_, ?_⟩)
  · intro hu
    obtain ⟨d, hd, e⟩ := hu
    exact ⟨d, hd, fun h => (congrFun e h).symm⟩
  · intro hu
    obtain ⟨d, hd, e⟩ := hu
    exact ⟨d, hd, (funext e).symm⟩

theorem level_exists {H : Type} [Nonempty H] {U : Set (H → ℝ)} (hU : IsCompact U)
    (ne : ∃ u : H → ℝ, u ∈ U) (bd : ∀ u : H → ℝ, u ∈ U → ∀ h, 0 ≤ u h ∧ u h ≤ 1) :
    ∃ x : ℝ, IsGreatest (levels U) x := by
  obtain ⟨u0, hu0⟩ := ne
  have unit : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have gaps : ∀ h : H, Continuous (fun d : ℝ × (H → ℝ) => d.2 h - d.1) := fun h =>
    ((continuous_apply h).comp continuous_snd).sub continuous_fst
  obtain ⟨d, hd, top⟩ :=
    ((unit.prod hU).inter_right (floor_closed 0 _ gaps)).exists_isMaxOn
      ⟨((0 : ℝ), u0), ⟨⟨le_refl 0, zero_le_one⟩, hu0⟩,
        fun h => sub_nonneg.mpr (bd u0 hu0 h).1⟩ continuous_fst.continuousOn
  refine ⟨d.1, ⟨d.2, hd.1.2, fun h => sub_nonneg.mp (hd.2 h)⟩, ?_⟩
  intro c hc
  obtain ⟨u, hu, hcu⟩ := hc
  by_cases c0 : 0 ≤ c
  · have c1 : c ≤ 1 := le_trans (hcu (Classical.arbitrary H)) (bd u hu _).2
    exact isMaxOn_iff.mp top (c, u)
      ⟨⟨⟨c0, c1⟩, hu⟩, fun h => sub_nonneg.mpr (hcu h)⟩
  · exact le_trans (le_of_lt (not_le.mp c0)) hd.1.1.1

theorem some_rule (X : Type) {A : Type} [Fintype A] (b : A) :
    ∃ d : X → A → ℝ, IsRule d := by
  have dec : DecidableEq A := Classical.decEq A
  refine ⟨fun _ a => if a = b then (1 : ℝ) else 0,
    ⟨fun _ a => (indicator_bounds (a = b)).1, fun _ => ?_⟩⟩
  simp

/-- Both minimax successes are attained in every experiment. -/
theorem optima_attained {H W O Z A : Type} [Fintype W] [Fintype A] [Nonempty H]
    (E : Experiment H W O Z A) :
    (∃ x : ℝ, IsGreatest (levels (unpaidSet E)) x) ∧
      ∃ y : ℝ, IsGreatest (levels (paidSet E)) y := by
  obtain ⟨a, _⟩ := E.solvable (Classical.arbitrary H)
  obtain ⟨f, hf⟩ := some_rule O a
  obtain ⟨g, hg⟩ := some_rule (O × Z) a
  have cU : IsCompact (unpaidSet E) := image_compact E.weight E.ok E.free
  have cV : IsCompact (paidSet E) :=
    image_compact E.weight E.ok (fun h k => (E.free h k, E.paid h k))
  exact ⟨level_exists cU ⟨fun h => unpaid E f h, f, hf, fun h => rfl⟩ (unpaid_bounds E),
    level_exists cV ⟨fun h => bought E g h, g, hg, fun h => rfl⟩ (paid_bounds E)⟩

theorem affine_sum (M : ℕ) (κ c : ℝ) (d : Label M → ℝ) (hd : ∑ a, d a = 1) :
    ∑ i : Fin M × Bool, (κ * (d (true, i) + d (false, i)) + c) =
      κ + 2 * (M : ℝ) * c := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← split_label d, hd, const_sum M c,
    mul_one]

/-- Weighted counting bound for unpaid rules in the sharp family. -/
theorem tight_unpaid_budget (M : ℕ) (t h β : ℝ) (hp : Admissible t h β)
    (u : Label M → ℝ) (hu : u ∈ unpaidSet (tight M t h β hp)) :
    (1 - β) * (∑ i : Fin M × Bool, u (true, i)) +
        h * (∑ i : Fin M × Bool, u (false, i)) ≤
      (1 - β) * (1 - t) + 2 * (M : ℝ) * ((1 - β) * t + h * β) := by
  obtain ⟨f, hf, hfu⟩ := hu
  have h0 : 0 ≤ h := hp.1
  have ht : 0 ≤ t - h := sub_nonneg.mpr hp.2.1
  have t1 : 0 ≤ 1 - t := sub_nonneg.mpr hp.2.2.1
  have b0 : 0 ≤ β := hp.2.2.2.1
  have c0 : 0 ≤ 1 - β := sub_nonneg.mpr hp.2.2.2.2
  have bound : ∀ i : Fin M × Bool, (1 - β) * u (true, i) + h * u (false, i) ≤
      (1 - β) * (1 - t) * (f none (true, i) + f none (false, i)) +
        ((1 - β) * t + h * β) := by
    intro i
    rw [hfu (true, i), hfu (false, i), tight_unpaid_A, tight_unpaid_B]
    have p1 := pair_le_one (f (some (none, i))) (hf.1 (some (none, i)))
      (hf.2 (some (none, i))) i
    have p2 := rule_le_one hf (some (some true, i)) (true, i)
    have p3 := rule_le_one hf (some (some false, i)) (false, i)
    have k1 := mul_le_mul_of_nonneg_left p1 (mul_nonneg c0 h0)
    have k2 := mul_le_mul_of_nonneg_left p2 (mul_nonneg c0 ht)
    have k3 := mul_le_mul_of_nonneg_left p3 (mul_nonneg h0 b0)
    have k4 := mul_nonneg (mul_nonneg c0 t1) (hf.1 none (false, i))
    linarith only [k1, k2, k3, k4]
  have step : ∑ i : Fin M × Bool, ((1 - β) * u (true, i) + h * u (false, i)) ≤
      ∑ i : Fin M × Bool,
        ((1 - β) * (1 - t) * (f none (true, i) + f none (false, i)) +
          ((1 - β) * t + h * β)) :=
    Finset.sum_le_sum (fun i _ => bound i)
  have groups : ∑ i : Fin M × Bool, ((1 - β) * u (true, i) + h * u (false, i)) =
      (1 - β) * (∑ i : Fin M × Bool, u (true, i)) +
        h * (∑ i : Fin M × Bool, u (false, i)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [groups, affine_sum M ((1 - β) * (1 - t)) ((1 - β) * t + h * β) (f none)
    (hf.2 none)] at step
  linarith only [step]

/-- Average paid success on A states is at most t + (1 - t) / N with N = 2 * M. -/
theorem tight_paid_budget (M : ℕ) (t h β : ℝ) (hp : Admissible t h β)
    (v : Label M → ℝ) (hv : v ∈ paidSet (tight M t h β hp)) :
    (∑ i : Fin M × Bool, v (true, i)) ≤ (1 - t) + 2 * (M : ℝ) * t := by
  obtain ⟨g, hg, hgv⟩ := hv
  have h0 : 0 ≤ h := hp.1
  have ht : 0 ≤ t - h := sub_nonneg.mpr hp.2.1
  have t1 : 0 ≤ 1 - t := sub_nonneg.mpr hp.2.2.1
  have bound : ∀ i : Fin M × Bool, v (true, i) ≤
      (1 - t) * (g (none, true) (true, i) + g (none, true) (false, i)) + t := by
    intro i
    rw [hgv (true, i), tight_paid_A]
    have p1 := rule_le_one hg (some (none, i), true) (true, i)
    have p2 := rule_le_one hg (some (some true, i), true) (true, i)
    have k1 := mul_le_mul_of_nonneg_left p1 h0
    have k2 := mul_le_mul_of_nonneg_left p2 ht
    have k3 := mul_nonneg t1 (hg.1 (none, true) (false, i))
    linarith only [k1, k2, k3]
  have step : ∑ i : Fin M × Bool, v (true, i) ≤
      ∑ i : Fin M × Bool,
        ((1 - t) * (g (none, true) (true, i) + g (none, true) (false, i)) + t) :=
    Finset.sum_le_sum (fun i _ => bound i)
  rw [affine_sum M (1 - t) t (g (none, true)) (hg.2 (none, true))] at step
  linarith only [step]

/-- Decode private identifiers, choose A_i with probability w at shared index i, and
    guess uniformly among A labels at the null symbol. -/
noncomputable def tightFree (M : ℕ) (w α : ℝ)
    (x : Option (Option Bool × (Fin M × Bool))) : Label M → ℝ :=
  x.elim (spread (fun _ : Fin M × Bool => α))
    (fun a => point a.2 (a.1.elim w (fun c => cond c (1 : ℝ) 0)))

/-- Use the paid bit to resolve every shared index. -/
noncomputable def tightPaid (M : ℕ) (α : ℝ)
    (x : Option (Option Bool × (Fin M × Bool)) × Bool) : Label M → ℝ :=
  tightFree M (cond x.2 (1 : ℝ) 0) α x.1

theorem tightFree_isRule (M : ℕ) (w α : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (a0 : 0 ≤ α) (total : 2 * (M : ℝ) * α = 1) : IsRule (tightFree M w α) := by
  have sure : ∀ (c : Bool) (i : Fin M × Bool),
      (∀ a : Label M, 0 ≤ tightFree M w α (some (some c, i)) a) ∧
        ∑ a, tightFree M w α (some (some c, i)) a = 1 := by
    intro c i
    cases c
    · exact ⟨point_nonneg i 0 (le_refl 0) zero_le_one, point_total i 0⟩
    · exact ⟨point_nonneg i 1 zero_le_one (le_refl 1), point_total i 1⟩
  have named : ∀ b : Option Bool × (Fin M × Bool),
      (∀ a : Label M, 0 ≤ tightFree M w α (some b) a) ∧
        ∑ a, tightFree M w α (some b) a = 1 := by
    intro b
    obtain ⟨c, i⟩ := b
    cases c
    · exact ⟨point_nonneg i w w0 w1, point_total i w⟩
    · exact sure _ i
  refine ⟨?_, ?_⟩
  · intro x
    cases x
    · exact spread_nonneg (fun _ : Fin M × Bool => α) (fun _ => a0)
    · exact (named _).1
  · intro x
    cases x
    · exact spread_total (fun _ : Fin M × Bool => α) ((const_sum M α).trans total)
    · exact (named _).2

theorem tightPaid_isRule (M : ℕ) (α : ℝ) (a0 : 0 ≤ α)
    (total : 2 * (M : ℝ) * α = 1) : IsRule (tightPaid M α) := by
  have base : ∀ b : Bool, IsRule (tightFree M (cond b (1 : ℝ) 0) α) := by
    intro b
    cases b
    · exact tightFree_isRule M 0 α (le_refl 0) zero_le_one a0 total
    · exact tightFree_isRule M 1 α zero_le_one (le_refl 1) a0 total
  exact ⟨fun p => (base p.2).1 p.1, fun p => (base p.2).2 p.1⟩

theorem tightFree_A (M : ℕ) (t h β : ℝ) (hp : Admissible t h β) (w α : ℝ)
    (i : Fin M × Bool) :
    unpaid (tight M t h β hp) (tightFree M w α) (true, i) =
      (1 - t) * α + h * w + (t - h) := by
  rw [tight_unpaid_A]
  have a1 : tightFree M w α none (true, i) = α := rfl
  have a2 : tightFree M w α (some (none, i)) (true, i) = w := point_A i w
  have a3 : tightFree M w α (some (some true, i)) (true, i) = 1 := point_A i 1
  rw [a1, a2, a3]
  linarith

theorem tightFree_B (M : ℕ) (t h β : ℝ) (hp : Admissible t h β) (w α : ℝ)
    (i : Fin M × Bool) :
    unpaid (tight M t h β hp) (tightFree M w α) (false, i) =
      (1 - β) * (1 - w) + β := by
  rw [tight_unpaid_B]
  have a1 : tightFree M w α none (false, i) = 0 := rfl
  have a2 : tightFree M w α (some (none, i)) (false, i) = 1 - w := point_B i w
  have a3 : tightFree M w α (some (some false, i)) (false, i) = 1 - 0 := point_B i 0
  rw [a1, a2, a3]
  linarith

theorem tightPaid_A (M : ℕ) (t h β : ℝ) (hp : Admissible t h β) (α : ℝ)
    (i : Fin M × Bool) :
    bought (tight M t h β hp) (tightPaid M α) (true, i) = (1 - t) * α + t := by
  rw [tight_paid_A]
  have a1 : tightPaid M α (none, true) (true, i) = α := rfl
  have a2 : tightPaid M α (some (none, i), true) (true, i) = 1 := point_A i 1
  have a3 : tightPaid M α (some (some true, i), true) (true, i) = 1 := point_A i 1
  rw [a1, a2, a3]
  linarith

theorem tightPaid_B (M : ℕ) (t h β : ℝ) (hp : Admissible t h β) (α : ℝ)
    (i : Fin M × Bool) :
    bought (tight M t h β hp) (tightPaid M α) (false, i) = 1 := by
  rw [tight_paid_B]
  have a1 : tightPaid M α (none, false) (false, i) = 0 := rfl
  have a2 : tightPaid M α (some (none, i), false) (false, i) = 1 - 0 := point_B i 0
  have a3 : tightPaid M α (some (some false, i), false) (false, i) = 1 - 0 :=
    point_B i 0
  rw [a1, a2, a3]
  linarith

/-- The unpaid optimum is attained and lies in the interval from t - h to t. -/
theorem tight_unpaid_optimum (M : ℕ) {t h β α : ℝ} (hp : Admissible t h β)
    (hpos : 0 < h) (b1 : β < 1) (room : β + h ≤ t) (a0 : 0 ≤ α)
    (total : 2 * (M : ℝ) * α = 1) (small : (1 - β) * (1 - t) * α < h * (t - β)) :
    ∃ x : ℝ, IsGreatest (levels (unpaidSet (tight M t h β hp))) x ∧
      t - h ≤ x ∧ x < t := by
  have t1 : t ≤ 1 := hp.2.2.1
  have s0 : 0 ≤ 1 - t := sub_nonneg.mpr t1
  have cpos : 0 < 1 - β := sub_pos.mpr b1
  have dpos : 0 < 1 - β + h := by linarith only [cpos, hpos]
  obtain ⟨x, hx⟩ := exists_quotient ((1 - β) * (t + (1 - t) * α) + h * β)
    (1 - β + h) dpos.ne'
  have low : t - h ≤ x := by
    have k1 := mul_nonneg (mul_nonneg (le_of_lt cpos) s0) a0
    have k2 := mul_nonneg (le_of_lt hpos) s0
    have k3 := mul_nonneg (le_of_lt hpos) (le_of_lt hpos)
    exact cancel_le dpos (by linarith only [hx, k1, k2, k3])
  have high : x < t := cancel_lt dpos (by linarith only [hx, small])
  obtain ⟨w, hw⟩ := exists_quotient (1 - x) (1 - β) cpos.ne'
  have w0 : 0 ≤ w := cancel_le cpos (by linarith only [hw, high, t1])
  have w1 : w ≤ 1 := cancel_le cpos (by linarith only [hw, low, room])
  have balance : (1 - t) * α + h * w + (t - h) = x := by
    have e : w * (1 - β) * h = (1 - x) * h := by
      rw [hw]
    have k : (1 - β) * ((1 - t) * α + h * w + (t - h)) = (1 - β) * x := by
      linarith only [hx, e]
    exact le_antisymm (cancel_le cpos (le_of_eq k)) (cancel_le cpos (le_of_eq k.symm))
  refine ⟨x, ⟨?_, ?_⟩, low, high⟩
  · refine ⟨fun s => unpaid (tight M t h β hp) (tightFree M w α) s,
      ⟨tightFree M w α, tightFree_isRule M w α w0 w1 a0 total, fun s => rfl⟩, ?_⟩
    intro s
    obtain ⟨c, i⟩ := s
    show x ≤ unpaid (tight M t h β hp) (tightFree M w α) (c, i)
    cases c
    · have a := tightFree_B M t h β hp w α i
      linarith only [a, hw]
    · have a := tightFree_A M t h β hp w α i
      linarith only [a, balance]
  · intro c hc
    obtain ⟨u, hu, hcu⟩ := hc
    have b := tight_unpaid_budget M t h β hp u hu
    have sA : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, u (true, i) :=
      sum_floor M c (fun i => u (true, i)) (fun i => hcu (true, i))
    have sB : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, u (false, i) :=
      sum_floor M c (fun i => u (false, i)) (fun i => hcu (false, i))
    have kA := mul_le_mul_of_nonneg_left sA (le_of_lt cpos)
    have kB := mul_le_mul_of_nonneg_left sB (le_of_lt hpos)
    have k : 2 * (M : ℝ) * ((1 - β + h) * c) ≤
        (1 - β) * (1 - t) + 2 * (M : ℝ) * ((1 - β) * t + h * β) := by
      linarith only [b, kA, kB]
    have k' := mul_le_mul_of_nonneg_left k a0
    have e1 : 2 * (M : ℝ) * α * ((1 - β + h) * c) = 1 * ((1 - β + h) * c) := by
      rw [total]
    have e2 : 2 * (M : ℝ) * α * ((1 - β) * t + h * β) =
        1 * ((1 - β) * t + h * β) := by
      rw [total]
    exact cancel_le dpos (by linarith only [k', e1, e2, hx])

/-- The paid optimum equals t + (1 - t) / N, with α standing for 1 / N. -/
theorem tight_paid_optimum (M : ℕ) {t h β α : ℝ} (hp : Admissible t h β)
    (a0 : 0 ≤ α) (a1 : α ≤ 1) (total : 2 * (M : ℝ) * α = 1) :
    IsGreatest (levels (paidSet (tight M t h β hp))) (t + (1 - t) * α) := by
  have t1 : t ≤ 1 := hp.2.2.1
  refine ⟨?_, ?_⟩
  · refine ⟨fun s => bought (tight M t h β hp) (tightPaid M α) s,
      ⟨tightPaid M α, tightPaid_isRule M α a0 total, fun s => rfl⟩, ?_⟩
    intro s
    obtain ⟨c, i⟩ := s
    show t + (1 - t) * α ≤ bought (tight M t h β hp) (tightPaid M α) (c, i)
    cases c
    · have a := tightPaid_B M t h β hp α i
      have k := mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr t1)
      linarith only [a, k]
    · have a := tightPaid_A M t h β hp α i
      linarith only [a]
  · intro c hc
    obtain ⟨v, hv, hcv⟩ := hc
    have b := tight_paid_budget M t h β hp v hv
    have sA : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, v (true, i) :=
      sum_floor M c (fun i => v (true, i)) (fun i => hcv (true, i))
    have k' := mul_le_mul_of_nonneg_left (le_trans sA b) a0
    have e1 : 2 * (M : ℝ) * α * c = 1 * c := by
      rw [total]
    have e2 : 2 * (M : ℝ) * α * t = 1 * t := by
      rw [total]
    linarith only [k', e1, e2]

/-- Joint design: answer A on shared indices for free and resolve them when paying.
    The rate (t - β) / (1 - β) reaches the target. -/
theorem tight_joint_rate (M : ℕ) {t h β α q : ℝ} (hp : Admissible t h β)
    (b1 : β < 1) (bt : β ≤ t) (a0 : 0 ≤ α) (total : 2 * (M : ℝ) * α = 1)
    (hq : q * (1 - β) = t - β) :
    q ∈ jointRates (unpaidSet (tight M t h β hp)) (paidSet (tight M t h β hp)) t := by
  have t1 : t ≤ 1 := hp.2.2.1
  have cpos : 0 < 1 - β := sub_pos.mpr b1
  have q0 : 0 ≤ q := cancel_le cpos (by linarith only [hq, bt])
  have q1 : q ≤ 1 := cancel_le cpos (by linarith only [hq, t1])
  have k := mul_nonneg (sub_nonneg.mpr t1) a0
  refine ⟨q0, q1, fun s => unpaid (tight M t h β hp) (tightFree M 1 α) s,
    ⟨tightFree M 1 α, tightFree_isRule M 1 α zero_le_one (le_refl 1) a0 total,
      fun s => rfl⟩,
    fun s => bought (tight M t h β hp) (tightPaid M α) s,
    ⟨tightPaid M α, tightPaid_isRule M α a0 total, fun s => rfl⟩, ?_⟩
  intro s
  obtain ⟨c, i⟩ := s
  show t ≤ (1 - q) * unpaid (tight M t h β hp) (tightFree M 1 α) (c, i) +
    q * bought (tight M t h β hp) (tightPaid M α) (c, i)
  cases c
  · rw [tightFree_B, tightPaid_B]
    linarith only [hq]
  · rw [tightFree_A, tightPaid_A]
    linarith only [k]

/-- Every floor-respecting rate r satisfies (1 - r) * N * h^2 ≤ (1 - β) * (1 - t). -/
theorem tight_slack_rate (M : ℕ) {t h β η x y r : ℝ} (hp : Admissible t h β)
    (reach : β + h ≤ x - η)
    (hr : r ∈ slackRates (unpaidSet (tight M t h β hp))
      (paidSet (tight M t h β hp)) x y t η) :
    2 * (M : ℝ) * (h * h) - (1 - β) * (1 - t) ≤ r * (2 * (M : ℝ) * (h * h)) := by
  have h0 : 0 ≤ h := hp.1
  have c0 : 0 ≤ 1 - β := sub_nonneg.mpr hp.2.2.2.2
  obtain ⟨r0, r1, u, hu, v, hv, fu, _, hmix⟩ := hr
  have bu := tight_unpaid_budget M t h β hp u hu
  have bv := tight_paid_budget M t h β hp v hv
  have sB : 2 * (M : ℝ) * (β + h) ≤ ∑ i : Fin M × Bool, u (false, i) :=
    sum_floor M (β + h) (fun i => u (false, i))
      (fun i => le_trans reach (fu (false, i)))
  have cA : 2 * (M : ℝ) * t ≤
      (1 - r) * (∑ i : Fin M × Bool, u (true, i)) +
        r * (∑ i : Fin M × Bool, v (true, i)) :=
    sum_constraint M t r (fun i => u (true, i)) (fun i => v (true, i))
      (fun i => hmix (true, i))
  have k1 := mul_le_mul_of_nonneg_left sB h0
  have cap : (1 - β) * (∑ i : Fin M × Bool, u (true, i)) ≤
      (1 - β) * (1 - t) + 2 * (M : ℝ) * ((1 - β) * t) - 2 * (M : ℝ) * (h * h) := by
    linarith only [bu, k1]
  have k2 := mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr r1)
  have k3 := mul_le_mul_of_nonneg_left bv (mul_nonneg r0 c0)
  have k4 := mul_le_mul_of_nonneg_left cA c0
  linarith only [k2, k3, k4]

theorem ratio_compare {Q c e g s j K D : ℝ} (jpos : 0 < j) (hK : 0 ≤ K)
    (Qpos : 0 < Q) (cpos : 0 < c) (lower : Q - c * e ≤ s * Q) (upper : j * c ≤ D)
    (margin : g ≤ c - K * D) (big : c * (c * e) < Q * g) : K < s / j := by
  apply Classical.byContradiction
  intro neg
  have k1 : s ≤ K * j := (div_le_iff₀ jpos).1 (not_lt.mp neg)
  have k2 := mul_le_mul_of_nonneg_right k1 (le_of_lt (mul_pos Qpos cpos))
  have k3 := mul_le_mul_of_nonneg_right lower (le_of_lt cpos)
  have k4 := mul_le_mul_of_nonneg_left upper (mul_nonneg hK (le_of_lt Qpos))
  have k5 := mul_le_mul_of_nonneg_left margin (le_of_lt Qpos)
  linarith only [big, k2, k3, k4, k5]

/-- Explicit choice of h first and then M. Zero slack is included. -/
theorem tight_ratio {t η K : ℝ} (hη : 0 ≤ η) (hηt : η < t) (ht1 : t < 1) (hK : 0 ≤ K)
    (gain : K * η < 1 - t + η) : ∃ ρ : ℝ, ρ ∈ ratios t η ∧ K < ρ := by
  have base : 0 < 1 - t + η - K * η := by linarith only [gain]
  have scale : 0 < 4 * (K + 1) := by linarith only [hK]
  obtain ⟨k, hk⟩ := exists_quotient (1 - t + η - K * η) (4 * (K + 1)) scale.ne'
  have kpos : 0 < k := positive_factor scale (by rw [hk]; exact base)
  obtain ⟨h, hpos, hsmall, hle⟩ : ∃ h : ℝ, 0 < h ∧ 4 * h ≤ t - η ∧ h ≤ k := by
    by_cases fits : 4 * k ≤ t - η
    · exact ⟨k, kpos, fits, le_refl k⟩
    · have over := not_le.mp fits
      exact ⟨(t - η) / 4, by linarith, by linarith, by linarith⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = t - η - 2 * h := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (1 - t + η - K * η) / 2 := ⟨_, rfl⟩
  have b0 : 0 ≤ β := by linarith only [hβ, hsmall, hpos]
  have b1 : β < 1 := by linarith only [hβ, ht1, hη, hpos]
  have gap : t - β = η + 2 * h := by linarith only [hβ]
  have cpos : 0 < 1 - β := sub_pos.mpr b1
  have gpos : 0 < g := by linarith only [hg, base]
  have hT : h ≤ t := by linarith only [hsmall, hpos, hη]
  have room : β + h ≤ t := by linarith only [hβ, hpos, hη]
  have bt : β ≤ t := by linarith only [hβ, hpos, hη]
  have s0 : 0 ≤ 1 - t := le_of_lt (sub_pos.mpr ht1)
  have hp : Admissible t h β := ⟨le_of_lt hpos, hT, le_of_lt ht1, b0, le_of_lt b1⟩
  have margin : g ≤ 1 - β - K * (η + 2 * h) := by
    have k1 := mul_le_mul_of_nonneg_left hle hK
    linarith only [k1, hk, kpos, hpos, hβ, hg]
  have below : g ≤ 1 - β := by
    have d0 : 0 ≤ η + 2 * h := by linarith only [hη, hpos]
    have k1 := mul_nonneg hK d0
    linarith only [k1, margin]
  have hh : 0 < h * h := mul_pos hpos hpos
  have hhg : 0 < h * h * g := mul_pos hh gpos
  have num : 0 ≤ (1 - β) * ((1 - β) * (1 - t)) :=
    mul_nonneg (le_of_lt cpos) (mul_nonneg (le_of_lt cpos) s0)
  obtain ⟨X, hX⟩ := exists_quotient ((1 - β) * ((1 - β) * (1 - t))) (h * h * g) hhg.ne'
  have X0 : 0 ≤ X := cancel_le hhg (by linarith only [hX, num])
  obtain ⟨M, hM⟩ := exists_nat_gt (X + 1)
  have M1 : 1 < (M : ℝ) := by linarith only [hM, X0]
  have Mpos : 0 < (M : ℝ) := by linarith only [M1]
  have size : 0 < 2 * (M : ℝ) := by linarith only [M1]
  have Qpos : 0 < 2 * (M : ℝ) * (h * h) := mul_pos size hh
  have big : (1 - β) * ((1 - β) * (1 - t)) < 2 * (M : ℝ) * (h * h) * g := by
    have k1 : X < (M : ℝ) := by linarith only [hM]
    have k2 := mul_lt_mul_of_pos_left k1 hhg
    have k3 := mul_pos hhg Mpos
    linarith only [hX, k2, k3]
  obtain ⟨α, hα⟩ := exists_quotient 1 (2 * (M : ℝ)) size.ne'
  have total : 2 * (M : ℝ) * α = 1 := by linarith only [hα]
  have a0 : 0 < α := positive_factor size (by rw [hα]; exact zero_lt_one)
  have a1 : α ≤ 1 := by
    have k1 := mul_pos a0 (sub_pos.mpr M1)
    linarith only [k1, total, a0]
  have window : (1 - β) * (1 - t) < 2 * (M : ℝ) * (h * h) := by
    have k1 := mul_le_mul_of_nonneg_left below (le_of_lt Qpos)
    exact cancel_lt cpos (by linarith only [big, k1])
  have small : (1 - β) * (1 - t) * α < h * (t - β) := by
    have k1 := mul_lt_mul_of_pos_left window a0
    have e1 : 2 * (M : ℝ) * α * (h * h) = 1 * (h * h) := by
      rw [total]
    have k2 := mul_nonneg (le_of_lt hpos) hη
    rw [gap]
    linarith only [k1, e1, k2, hh]
  obtain ⟨x, hx, low, high⟩ :=
    tight_unpaid_optimum M hp hpos b1 room (le_of_lt a0) total small
  have hy := tight_paid_optimum M hp (le_of_lt a0) a1 total
  have hty : t ≤ t + (1 - t) * α := by
    have k1 := mul_nonneg s0 (le_of_lt a0)
    linarith only [k1]
  obtain ⟨⟨j, hj⟩, s, hs⟩ := rates_exist (x := x) (y := t + (1 - t) * α) (t := t)
    (η := η) (unpaidSet (tight M t h β hp)) (paidSet (tight M t h β hp))
    hη hx.1 hy.1 hty
  obtain ⟨_, s', hs'⟩ := rates_exist (x := x) (y := t + (1 - t) * α) (t := t)
    (η := (1 : ℝ)) (unpaidSet (tight M t h β hp)) (paidSet (tight M t h β hp))
    zero_le_one hx.1 hy.1 hty
  have M0 : 0 < M := by
    first
      | exact Nat.cast_pos.mp Mpos
      | exact Nat.pos_of_ne_zero (fun z => by
          rw [z, Nat.cast_zero] at Mpos
          exact lt_irrefl (0 : ℝ) Mpos)
  have inhabited : Nonempty (Label M) := ⟨(true, (⟨0, M0⟩, true))⟩
  have jpos : 0 < j :=
    (separate_slack_law (tight M t h β hp) zero_lt_one hx hy high hty hj hs').1
  obtain ⟨q, hq⟩ := exists_quotient (t - β) (1 - β) cpos.ne'
  have jq : j ≤ q := hj.1 (tight_joint_rate M hp b1 bt (le_of_lt a0) total hq)
  have upper : j * (1 - β) ≤ η + 2 * h := by
    have k1 := mul_le_mul_of_nonneg_right jq (le_of_lt cpos)
    linarith only [k1, hq, gap]
  have reach : β + h ≤ x - η := by linarith only [low, hβ]
  have lower : 2 * (M : ℝ) * (h * h) - (1 - β) * (1 - t) ≤
      s * (2 * (M : ℝ) * (h * h)) :=
    scale_lower Qpos hs (fun r hr => tight_slack_rate M hp reach hr)
  exact ⟨s / j, ratio_mem (tight M t h β hp) hx hy high hty hj hs,
    ratio_compare jpos hK Qpos cpos lower upper margin big⟩

/-- Every constant K with K * η < 1 - t + η is exceeded by a finite experiment. -/
theorem tight_lower {t η K : ℝ} (hη : 0 ≤ η) (hηt : η < t) (ht1 : t < 1)
    (gain : K * η < 1 - t + η) : ∃ ρ : ℝ, ρ ∈ ratios t η ∧ K < ρ := by
  by_cases hK : 0 ≤ K
  · exact tight_ratio hη hηt ht1 hK gain
  · obtain ⟨ρ, mem, pos⟩ :=
      tight_ratio (K := 0) hη hηt ht1 (le_refl 0) (by linarith only [hη, ht1])
    exact ⟨ρ, mem, lt_trans (not_le.mp hK) pos⟩

/-- Exact fixed-target supremum on the range η < t ≤ (1 + η) / 2. -/
theorem fixed_target_supremum {t η : ℝ} (hη : 0 < η) (hηt : η < t) (ht1 : t < 1)
    (range : t ≤ 1 - t + η) : IsLUB (ratios t η) ((1 - t + η) / η) := by
  refine ⟨?_, ?_⟩
  · intro ρ hρ
    obtain ⟨H, W, O, Z, A, fH, fW, fO, fZ, fA, nH, E, x, y, j, s,
      hx, hy, hxt, hty, hj, hs, hval⟩ := hρ
    have bound := target_slack_law E hη hηt ht1 hx hy hxt hty hj hs
    rw [max_eq_right range] at bound
    rw [hval]
    exact bound
  · intro B hB
    apply Classical.byContradiction
    intro neg
    have gain : B * η < 1 - t + η := by
      apply Classical.byContradiction
      intro bad
      exact neg ((div_le_iff₀ hη).2 (not_lt.mp bad))
    obtain ⟨ρ, mem, above⟩ := tight_lower (le_of_lt hη) hηt ht1 gain
    have k : ρ ≤ B := hB mem
    linarith only [k, above]

/-- At target 1/2 the sharp penalty is 1 + 1 / (2 * η). -/
theorem half_target_supremum {η : ℝ} (hη : 0 < η) (small : η < 1 / 2) :
    IsLUB (ratios (1 / 2) η) (1 + 1 / (2 * η)) := by
  have two : 0 < 2 * η := by linarith
  have cancel : 1 / (2 * η) * (2 * η) = 1 := by
    first
      | exact div_mul_cancel₀ 1 two.ne'
      | exact ((div_eq_iff two.ne').1 rfl).symm
      | simp [two.ne']
  have expand : ∀ d : ℝ, d * (2 * η) = 1 → 1 - 1 / 2 + η = (1 + d) * η := by
    intro d hd
    linarith only [hd]
  have value : (1 - 1 / 2 + η) / η = 1 + 1 / (2 * η) :=
    (div_eq_iff hη.ne').2 (expand (1 / (2 * η)) cancel)
  rw [← value]
  exact fixed_target_supremum hη small (by linarith) (by linarith)

/-- The best constant that holds for every target and finite experiment is 1 / η. -/
theorem universal_supremum {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    IsLUB (setOf (fun ρ : ℝ => ∃ t : ℝ, ρ ∈ ratios t η)) (1 / η) := by
  refine ⟨?_, ?_⟩
  · intro ρ hρ
    obtain ⟨t, ht⟩ := hρ
    obtain ⟨H, W, O, Z, A, fH, fW, fO, fZ, fA, nH, E, x, y, j, s,
      hx, hy, hxt, hty, hj, hs, hval⟩ := ht
    rw [hval]
    exact (separate_slack_law E hη hx hy hxt hty hj hs).2.2.2.2 (le_of_lt hη1)
  · intro B hB
    apply Classical.byContradiction
    intro neg
    have gain : B * η < 1 := by
      apply Classical.byContradiction
      intro bad
      exact neg ((div_le_iff₀ hη).2 (not_lt.mp bad))
    obtain ⟨z, z0, z1, z2⟩ : ∃ z : ℝ, 0 < z ∧ z < 1 - η ∧ z < 1 - B * η := by
      by_cases order : 1 - η ≤ 1 - B * η
      · exact ⟨(1 - η) / 2, by linarith only [hη1], by linarith only [hη1],
          by linarith only [hη1, order]⟩
      · have other := not_le.mp order
        exact ⟨(1 - B * η) / 2, by linarith only [gain],
          by linarith only [gain, other], by linarith only [gain]⟩
    obtain ⟨ρ, mem, above⟩ := tight_lower (t := η + z) (η := η) (K := B) (le_of_lt hη)
      (by linarith only [z0]) (by linarith only [z1]) (by linarith only [z2])
    have member : ρ ∈ setOf (fun ρ : ℝ => ∃ t : ℝ, ρ ∈ ratios t η) := ⟨η + z, mem⟩
    have k : ρ ≤ B := hB member
    linarith only [k, above]

/-- Exact branch optimality has no finite penalty bound at any interior target. -/
theorem unbounded_without_slack {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    ∀ K : ℝ, ∃ ρ : ℝ, ρ ∈ ratios t 0 ∧ K < ρ := by
  intro K
  exact tight_lower (le_refl 0) t0 t1 (by linarith only [t1])

/-! Sharpness of the branch t / η of the fixed-target penalty, and of the penalty below the
    slack. No indexed prior theorem is used or adapted in this part. -/

theorem fin_sum (N : ℕ) (c : ℝ) : ∑ _i : Fin N, c = (N : ℝ) * c := by
  first
    | rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    | simp

theorem fin_floor (N : ℕ) (c : ℝ) (y : Fin N → ℝ) (h : ∀ i, c ≤ y i) :
    (N : ℝ) * c ≤ ∑ i, y i := by
  have base : ∑ _i : Fin N, c ≤ ∑ i, y i :=
    Finset.sum_le_sum (fun i _ => h i)
  rw [fin_sum N c] at base
  exact base

theorem fin_bound (N : ℕ) (κ c : ℝ) (y z : Fin N → ℝ) (h : ∀ i, y i ≤ κ * z i + c) :
    ∑ i, y i ≤ κ * (∑ i, z i) + (N : ℝ) * c := by
  have step : ∑ i, y i ≤ ∑ i, (κ * z i + c) :=
    Finset.sum_le_sum (fun i _ => h i)
  have value : ∑ i, (κ * z i + c) = κ * (∑ i, z i) + (N : ℝ) * c := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, fin_sum N c]
  exact le_trans step (le_of_eq value)

theorem fin_constraint (N : ℕ) (t q : ℝ) (y z : Fin N → ℝ)
    (h : ∀ i, t ≤ (1 - q) * y i + q * z i) :
    (N : ℝ) * t ≤ (1 - q) * (∑ i, y i) + q * (∑ i, z i) := by
  have base : ∑ _i : Fin N, t ≤ ∑ i, ((1 - q) * y i + q * z i) :=
    Finset.sum_le_sum (fun i _ => h i)
  have parts : ∑ i, ((1 - q) * y i + q * z i) =
      (1 - q) * (∑ i, y i) + q * (∑ i, z i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [fin_sum N t, parts] at base
  exact base

/-- Some index has a value no larger than the average cap. -/
theorem exists_low {N : ℕ} (l0 : Fin N) (C : ℝ) (m : Fin N → ℝ)
    (h : ∑ l, m l ≤ (N : ℝ) * C) : ∃ l, m l ≤ C := by
  apply Classical.byContradiction
  intro neg
  have above : ∀ l : Fin N, C < m l := fun l => not_le.mp (fun le => neg ⟨l, le⟩)
  have nn : ∀ l : Fin N, 0 ≤ m l + -C := by
    intro l
    linarith only [above l]
  have one : m l0 + -C ≤ ∑ l : Fin N, (m l + -C) :=
    Finset.single_le_sum (s := Finset.univ) (f := fun l : Fin N => m l + -C)
      (fun l _ => nn l) (Finset.mem_univ l0)
  rw [Finset.sum_add_distrib, fin_sum N (-C)] at one
  linarith only [one, h, above l0]

/-- When each state accepts exactly one action, success is the mass on that action. -/
theorem hit_point {H A : Type} [Fintype A] [DecidableEq A] (τ : H → A)
    (d : A → ℝ) (h : H) :
    hit (fun (s : H) (b : A) => decide (b = τ s)) d h = d (τ h) := by
  first
    | simp [hit]
    | unfold hit
      simp
    | unfold hit
      rw [Finset.sum_eq_single (τ h)]
      · simp
      · intro b _ ne
        simp [ne]
      · intro no
        exact absurd (Finset.mem_univ _) no

/-- The state (true, (l, i)) is A_li and (false, (l, i)) is copy i of B_l.
    The action (l, some i) names A_li and the action (l, none) names B_l. -/
def aim {N : ℕ} (s : Bool × (Fin N × Fin N)) : Fin N × Option (Fin N) :=
  (s.2.1, cond s.1 (some s.2.2) none)

def aimOk (N : ℕ) (s : Bool × (Fin N × Fin N)) (b : Fin N × Option (Fin N)) : Bool :=
  decide (b = aim s)

theorem hit_aim_A {N : ℕ} (d : Fin N × Option (Fin N) → ℝ) (l i : Fin N) :
    hit (aimOk N) d (true, (l, i)) = d (l, some i) :=
  hit_point (aim (N := N)) d (true, (l, i))

theorem hit_aim_B {N : ℕ} (d : Fin N × Option (Fin N) → ℝ) (l i : Fin N) :
    hit (aimOk N) d (false, (l, i)) = d (l, none) :=
  hit_point (aim (N := N)) d (false, (l, i))

theorem split_aim {N : ℕ} (d : Fin N × Option (Fin N) → ℝ) :
    ∑ b, d b = ∑ l : Fin N, (d (l, none) + ∑ i : Fin N, d (l, some i)) := by
  have rows : ∀ l : Fin N, ∑ o : Option (Fin N), d (l, o) =
      d (l, none) + ∑ i : Fin N, d (l, some i) := by
    intro l
    first
      | exact Fintype.sum_option (fun o => d (l, o))
      | rw [Fintype.sum_option]
      | simp [Fintype.sum_option]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun l _ => rows l)

theorem row_le_one {N : ℕ} (d : Fin N × Option (Fin N) → ℝ) (d0 : ∀ b, 0 ≤ d b)
    (total : ∑ b, d b = 1) (l : Fin N) :
    d (l, none) + (∑ i : Fin N, d (l, some i)) ≤ 1 := by
  have whole := split_aim d
  have one : d (l, none) + (∑ i : Fin N, d (l, some i)) ≤
      ∑ k : Fin N, (d (k, none) + ∑ i : Fin N, d (k, some i)) :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun k : Fin N => d (k, none) + ∑ i : Fin N, d (k, some i))
      (fun k _ => add_nonneg (d0 (k, none))
        (Finset.sum_nonneg (fun i _ => d0 (k, some i)))) (Finset.mem_univ l)
  linarith only [whole, one, total]

theorem cell_le_one {N : ℕ} (d : Fin N × Option (Fin N) → ℝ) (d0 : ∀ b, 0 ≤ d b)
    (total : ∑ b, d b = 1) (l i : Fin N) :
    d (l, none) + d (l, some i) ≤ 1 := by
  have row := row_le_one d d0 total l
  have one : d (l, some i) ≤ ∑ k : Fin N, d (l, some k) :=
    Finset.single_le_sum (s := Finset.univ) (f := fun k : Fin N => d (l, some k))
      (fun k _ => d0 (l, some k)) (Finset.mem_univ i)
  linarith only [row, one]

theorem column_le_one {N : ℕ} (d : Fin N × Option (Fin N) → ℝ) (d0 : ∀ b, 0 ≤ d b)
    (total : ∑ b, d b = 1) : ∑ l : Fin N, d (l, none) ≤ 1 := by
  have whole := split_aim d
  have cell : ∀ l : Fin N,
      d (l, none) ≤ d (l, none) + ∑ i : Fin N, d (l, some i) := by
    intro l
    have k : 0 ≤ ∑ i : Fin N, d (l, some i) :=
      Finset.sum_nonneg (fun i _ => d0 (l, some i))
    linarith only [k]
  have step : ∑ l : Fin N, d (l, none) ≤
      ∑ l : Fin N, (d (l, none) + ∑ i : Fin N, d (l, some i)) :=
    Finset.sum_le_sum (fun l _ => cell l)
  linarith only [whole, step, total]

/-- Parameter region of the second sharp family. -/
def Mixing (a p : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ p ∧ 0 ≤ p ∧ p ≤ 1

/-- Samples none and some true both show the shared symbol of row l. Only the paid
    observation tells them apart. Sample some false is a private identifier in A states and
    the common null symbol in B states. In the order none, some true, some false, A states
    use p - a, 1 - p, a and B states use 0, p, 1 - p. -/
noncomputable def steepWt {I : Type} (a p : ℝ) (s : Bool × I) (k : Option Bool) : ℝ :=
  k.elim (cond s.1 (p - a) (0 : ℝ))
    (fun b => cond b (cond s.1 (1 - p) p) (cond s.1 a (1 - p)))

/-- none is the null symbol, some (l, none) the shared symbol of row l, and
    some (l, some i) the private identifier of A_li. -/
def steepObs {I J : Type} (s : Bool × (I × J)) (k : Option Bool) : Option (I × Option J) :=
  k.elim (some (s.2.1, none)) (fun b =>
    cond b (some (s.2.1, none)) (cond s.1 (some (s.2.1, some s.2.2)) none))

/-- The paid observation is the sample and the column index. Sample none flags A. -/
def steepIndex {I J : Type} (s : Bool × (I × J)) (k : Option Bool) : Option Bool × J :=
  (k, s.2.2)

theorem steepWt_nonneg {I : Type} (a p : ℝ) (hp : Mixing a p) :
    ∀ (s : Bool × I) (k : Option Bool), 0 ≤ steepWt a p s k := by
  obtain ⟨a0, a1, p0, p1⟩ := hp
  intro s k
  obtain ⟨c, i⟩ := s
  have null : 0 ≤ steepWt a p (c, i) none := by
    cases c
    · show (0 : ℝ) ≤ 0
      exact le_refl (0 : ℝ)
    · show (0 : ℝ) ≤ p - a
      linarith only [a1]
  have named : ∀ b : Bool, 0 ≤ steepWt a p (c, i) (some b) := by
    intro b
    cases b
    · cases c
      · show (0 : ℝ) ≤ 1 - p
        linarith only [p1]
      · show (0 : ℝ) ≤ a
        exact a0
    · cases c
      · show (0 : ℝ) ≤ p
        exact p0
      · show (0 : ℝ) ≤ 1 - p
        linarith only [p1]
  cases k
  · exact null
  · exact named _

theorem steepWt_total {I : Type} (a p : ℝ) :
    ∀ s : Bool × I, ∑ k, steepWt a p s k = 1 := by
  intro s
  obtain ⟨c, i⟩ := s
  rw [sum_three]
  cases c
  · show (0 : ℝ) + (p + (1 - p)) = 1
    linarith
  · show (p - a) + ((1 - p) + a) = 1
    linarith

noncomputable def steep (N : ℕ) (a p : ℝ) (hp : Mixing a p) :
    Experiment (Bool × (Fin N × Fin N)) (Option Bool) (Option (Fin N × Option (Fin N)))
      (Option Bool × Fin N) (Fin N × Option (Fin N)) :=
  Experiment.mk (steepWt a p) (steepWt_nonneg a p hp) (steepWt_total a p)
    steepObs steepIndex (aimOk N) (fun s => ⟨aim s, by simp [aimOk]⟩)

theorem steep_unpaid_A (N : ℕ) (a p : ℝ) (hp : Mixing a p)
    (f : Option (Fin N × Option (Fin N)) → Fin N × Option (Fin N) → ℝ) (l i : Fin N) :
    unpaid (steep N a p hp) f (true, (l, i)) =
      (1 - a) * f (some (l, none)) (l, some i) +
        a * f (some (l, some i)) (l, some i) := by
  have expand : unpaid (steep N a p hp) f (true, (l, i)) =
      (p - a) * hit (aimOk N) (f (some (l, none))) (true, (l, i)) +
        ((1 - p) * hit (aimOk N) (f (some (l, none))) (true, (l, i)) +
          a * hit (aimOk N) (f (some (l, some i))) (true, (l, i))) :=
    sum_three (fun k => steepWt a p (true, (l, i)) k *
      hit (aimOk N) (f (steepObs (true, (l, i)) k)) (true, (l, i)))
  rw [expand]
  simp only [hit_aim_A]
  linarith

theorem steep_unpaid_B (N : ℕ) (a p : ℝ) (hp : Mixing a p)
    (f : Option (Fin N × Option (Fin N)) → Fin N × Option (Fin N) → ℝ) (l i : Fin N) :
    unpaid (steep N a p hp) f (false, (l, i)) =
      p * f (some (l, none)) (l, none) + (1 - p) * f none (l, none) := by
  have expand : unpaid (steep N a p hp) f (false, (l, i)) =
      0 * hit (aimOk N) (f (some (l, none))) (false, (l, i)) +
        (p * hit (aimOk N) (f (some (l, none))) (false, (l, i)) +
          (1 - p) * hit (aimOk N) (f none) (false, (l, i))) :=
    sum_three (fun k => steepWt a p (false, (l, i)) k *
      hit (aimOk N) (f (steepObs (false, (l, i)) k)) (false, (l, i)))
  rw [expand]
  simp only [hit_aim_B]
  linarith

theorem steep_paid_A (N : ℕ) (a p : ℝ) (hp : Mixing a p)
    (g : Option (Fin N × Option (Fin N)) × (Option Bool × Fin N) →
      Fin N × Option (Fin N) → ℝ) (l i : Fin N) :
    bought (steep N a p hp) g (true, (l, i)) =
      (p - a) * g (some (l, none), (none, i)) (l, some i) +
        ((1 - p) * g (some (l, none), (some true, i)) (l, some i) +
          a * g (some (l, some i), (some false, i)) (l, some i)) := by
  have expand : bought (steep N a p hp) g (true, (l, i)) =
      (p - a) * hit (aimOk N) (g (some (l, none), (none, i))) (true, (l, i)) +
        ((1 - p) * hit (aimOk N) (g (some (l, none), (some true, i))) (true, (l, i)) +
          a * hit (aimOk N) (g (some (l, some i), (some false, i))) (true, (l, i))) :=
    sum_three (fun k => steepWt a p (true, (l, i)) k *
      hit (aimOk N) (g (steepObs (true, (l, i)) k, steepIndex (true, (l, i)) k))
        (true, (l, i)))
  rw [expand]
  simp only [hit_aim_A]

theorem steep_paid_B (N : ℕ) (a p : ℝ) (hp : Mixing a p)
    (g : Option (Fin N × Option (Fin N)) × (Option Bool × Fin N) →
      Fin N × Option (Fin N) → ℝ) (l i : Fin N) :
    bought (steep N a p hp) g (false, (l, i)) =
      p * g (some (l, none), (some true, i)) (l, none) +
        (1 - p) * g (none, (some false, i)) (l, none) := by
  have expand : bought (steep N a p hp) g (false, (l, i)) =
      0 * hit (aimOk N) (g (some (l, none), (none, i))) (false, (l, i)) +
        (p * hit (aimOk N) (g (some (l, none), (some true, i))) (false, (l, i)) +
          (1 - p) * hit (aimOk N) (g (none, (some false, i))) (false, (l, i))) :=
    sum_three (fun k => steepWt a p (false, (l, i)) k *
      hit (aimOk N) (g (steepObs (false, (l, i)) k, steepIndex (false, (l, i)) k))
        (false, (l, i)))
  rw [expand]
  simp only [hit_aim_B]
  linarith

theorem steep_unpaid_row (N : ℕ) {a p : ℝ} (hp : Mixing a p)
    (f : Option (Fin N × Option (Fin N)) → Fin N × Option (Fin N) → ℝ)
    (hf : IsRule f) (l : Fin N) :
    (∑ i : Fin N, unpaid (steep N a p hp) f (true, (l, i))) ≤
      (1 - a) * (∑ i : Fin N, f (some (l, none)) (l, some i)) + (N : ℝ) * a := by
  have cell : ∀ i : Fin N, unpaid (steep N a p hp) f (true, (l, i)) ≤
      (1 - a) * f (some (l, none)) (l, some i) + a := by
    intro i
    rw [steep_unpaid_A]
    have k := mul_le_mul_of_nonneg_left
      (rule_le_one hf (some (l, some i)) (l, some i)) hp.1
    linarith only [k]
  exact fin_bound N (1 - a) a (fun i => unpaid (steep N a p hp) f (true, (l, i)))
    (fun i => f (some (l, none)) (l, some i)) cell

/-- Unpaid success summed over one row of A states. -/
theorem steep_unpaid_cap (N : ℕ) {a p : ℝ} (hp : Mixing a p)
    (u : Bool × (Fin N × Fin N) → ℝ) (hu : u ∈ unpaidSet (steep N a p hp)) (l : Fin N) :
    (∑ i : Fin N, u (true, (l, i))) ≤ (1 - a) + (N : ℝ) * a := by
  obtain ⟨f, hf, hfu⟩ := hu
  have c0 : 0 ≤ 1 - a := sub_nonneg.mpr (le_trans hp.2.1 hp.2.2.2)
  have move : (∑ i : Fin N, u (true, (l, i))) =
      ∑ i : Fin N, unpaid (steep N a p hp) f (true, (l, i)) :=
    Finset.sum_congr rfl (fun i _ => hfu (true, (l, i)))
  have bound := steep_unpaid_row N hp f hf l
  have row := row_le_one (f (some (l, none))) (hf.1 (some (l, none)))
    (hf.2 (some (l, none))) l
  have k1 := mul_le_mul_of_nonneg_left row c0
  have k2 := mul_nonneg c0 (hf.1 (some (l, none)) (l, none))
  linarith only [move, bound, k1, k2]

/-- Some row satisfies the weighted counting bound for the paid branch. -/
theorem steep_paid_cap (N : ℕ) (l0 : Fin N) {a p : ℝ} (hp : Mixing a p)
    (v : Bool × (Fin N × Fin N) → ℝ) (hv : v ∈ paidSet (steep N a p hp)) :
    ∃ l : Fin N, p * (∑ i : Fin N, v (true, (l, i))) +
        (1 - p) * (∑ i : Fin N, v (false, (l, i))) ≤
      (1 - p) * (1 - p) + (N : ℝ) * p := by
  obtain ⟨g, hg, hgv⟩ := hv
  have b0 : 0 ≤ p - a := sub_nonneg.mpr hp.2.1
  have p0 : 0 ≤ p := hp.2.2.1
  have d0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.2.2
  have swap : ∑ l : Fin N, ∑ i : Fin N, g (none, (some false, i)) (l, none) ≤
      (N : ℝ) * 1 := by
    have base : ∑ i : Fin N, ∑ l : Fin N, g (none, (some false, i)) (l, none) ≤
        ∑ _i : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => column_le_one (g (none, (some false, i)))
        (hg.1 (none, (some false, i))) (hg.2 (none, (some false, i))))
    rw [fin_sum N 1] at base
    rw [Finset.sum_comm]
    exact base
  obtain ⟨l, low⟩ : ∃ l : Fin N, ∑ i : Fin N, g (none, (some false, i)) (l, none) ≤ 1 :=
    exists_low l0 1 (fun l => ∑ i : Fin N, g (none, (some false, i)) (l, none)) swap
  have cell : ∀ i : Fin N,
      p * v (true, (l, i)) + (1 - p) * v (false, (l, i)) ≤
        (1 - p) * (1 - p) * g (none, (some false, i)) (l, none) + p := by
    intro i
    rw [hgv (true, (l, i)), hgv (false, (l, i)), steep_paid_A, steep_paid_B]
    have k0 := mul_le_mul_of_nonneg_left
      (rule_le_one hg (some (l, none), (none, i)) (l, some i)) (mul_nonneg p0 b0)
    have k1 := mul_le_mul_of_nonneg_left
      (rule_le_one hg (some (l, some i), (some false, i)) (l, some i))
      (mul_nonneg p0 hp.1)
    have k2 := mul_le_mul_of_nonneg_left
      (cell_le_one (g (some (l, none), (some true, i)))
        (hg.1 (some (l, none), (some true, i)))
        (hg.2 (some (l, none), (some true, i))) l i) (mul_nonneg p0 d0)
    linarith only [k0, k1, k2]
  have step : ∑ i : Fin N, (p * v (true, (l, i)) + (1 - p) * v (false, (l, i))) ≤
      (1 - p) * (1 - p) * (∑ i : Fin N, g (none, (some false, i)) (l, none)) +
        (N : ℝ) * p :=
    fin_bound N ((1 - p) * (1 - p)) p
      (fun i => p * v (true, (l, i)) + (1 - p) * v (false, (l, i)))
      (fun i => g (none, (some false, i)) (l, none)) cell
  have groups : ∑ i : Fin N, (p * v (true, (l, i)) + (1 - p) * v (false, (l, i))) =
      p * (∑ i : Fin N, v (true, (l, i))) +
        (1 - p) * (∑ i : Fin N, v (false, (l, i))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have k := mul_le_mul_of_nonneg_left low (mul_nonneg d0 d0)
  refine ⟨l, ?_⟩
  linarith only [step, groups, k]

/-- The deterministic choice of action b. -/
noncomputable def sure {A : Type} [DecidableEq A] (b a : A) : ℝ :=
  if a = b then 1 else 0

theorem sure_self {A : Type} [DecidableEq A] (b : A) : sure b b = 1 := by
  simp [sure]

theorem sure_rule {A : Type} [Fintype A] [DecidableEq A] (b : A) :
    (∀ a, 0 ≤ sure b a) ∧ ∑ a, sure b a = 1 :=
  ⟨fun a => (indicator_bounds (a = b)).1, by simp [sure]⟩

/-- Uniform guess among the B labels. -/
noncomputable def lastB {N : ℕ} (α : ℝ) (b : Fin N × Option (Fin N)) : ℝ :=
  b.2.elim α (fun _ => 0)

theorem lastB_nonneg {N : ℕ} (α : ℝ) (α0 : 0 ≤ α) :
    ∀ b : Fin N × Option (Fin N), 0 ≤ lastB α b := by
  intro b
  obtain ⟨k, o⟩ := b
  cases o
  · exact α0
  · exact le_refl (0 : ℝ)

theorem lastB_total {N : ℕ} (α : ℝ) (total : (N : ℝ) * α = 1) :
    ∑ b : Fin N × Option (Fin N), lastB α b = 1 := by
  have zero : ∑ _i : Fin N, (0 : ℝ) = 0 := by
    rw [fin_sum N 0, mul_zero]
  rw [split_aim (lastB α)]
  show ∑ _k : Fin N, (α + ∑ _i : Fin N, (0 : ℝ)) = 1
  rw [zero, add_zero, fin_sum N α]
  exact total

/-- Guess uniformly among the B labels at the null symbol, choose label m of row l at the
    shared symbol of that row, and decode private identifiers. -/
noncomputable def steepRule (N : ℕ) (α : ℝ) (m : Option (Fin N))
    (x : Option (Fin N × Option (Fin N))) : Fin N × Option (Fin N) → ℝ :=
  x.elim (lastB α) (fun y => sure (y.1, y.2.elim m some))

/-- Paid rule: follow the flag. Without a flag choose the indexed A label when c is true
    and the B label when c is false. -/
noncomputable def steepBuy (N : ℕ) (α : ℝ) (c : Bool)
    (x : Option (Fin N × Option (Fin N)) × (Option Bool × Fin N)) :
    Fin N × Option (Fin N) → ℝ :=
  steepRule N α (x.2.1.elim (some x.2.2) (fun _ => cond c (some x.2.2) none)) x.1

theorem steepRule_isRule (N : ℕ) (α : ℝ) (m : Option (Fin N)) (α0 : 0 ≤ α)
    (total : (N : ℝ) * α = 1) : IsRule (steepRule N α m) := by
  have named : ∀ y : Fin N × Option (Fin N),
      (∀ b, 0 ≤ steepRule N α m (some y) b) ∧
        ∑ b, steepRule N α m (some y) b = 1 :=
    fun y => sure_rule (y.1, y.2.elim m some)
  refine ⟨?_, ?_⟩
  · intro x
    cases x
    · exact lastB_nonneg α α0
    · exact (named _).1
  · intro x
    cases x
    · exact lastB_total α total
    · exact (named _).2

theorem steepBuy_isRule (N : ℕ) (α : ℝ) (c : Bool) (α0 : 0 ≤ α)
    (total : (N : ℝ) * α = 1) : IsRule (steepBuy N α c) := by
  have base : ∀ m : Option (Fin N), IsRule (steepRule N α m) :=
    fun m => steepRule_isRule N α m α0 total
  exact ⟨fun x => (base _).1 x.1, fun x => (base _).2 x.1⟩

/-- The paid branch guarantees p in every state: follow the flag and otherwise answer B. -/
theorem steep_paid_level (N : ℕ) {a p α : ℝ} (hp : Mixing a p) (α0 : 0 ≤ α)
    (total : (N : ℝ) * α = 1) : p ∈ levels (paidSet (steep N a p hp)) := by
  refine ⟨fun s => bought (steep N a p hp) (steepBuy N α false) s,
    ⟨steepBuy N α false, steepBuy_isRule N α false α0 total, fun s => rfl⟩, ?_⟩
  have one : ∀ b : Fin N × Option (Fin N), sure b b = 1 := fun b => sure_self b
  have buy := (steepBuy_isRule N α false α0 total).1
  have d0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.2.2
  intro s
  obtain ⟨c, l, i⟩ := s
  show p ≤ bought (steep N a p hp) (steepBuy N α false) (c, (l, i))
  cases c
  · have e : steepBuy N α false (some (l, none), (some true, i)) (l, none) = 1 :=
      one (l, none)
    have k := mul_nonneg d0 (buy (none, (some false, i)) (l, none))
    rw [steep_paid_B, e]
    linarith only [k]
  · have e1 : steepBuy N α false (some (l, none), (none, i)) (l, some i) = 1 :=
      one (l, some i)
    have e2 : steepBuy N α false (some (l, some i), (some false, i)) (l, some i) = 1 :=
      one (l, some i)
    have k := mul_nonneg d0 (buy (some (l, none), (some true, i)) (l, some i))
    rw [steep_paid_A, e1, e2]
    linarith only [k]

/-- Joint design: answer B on shared symbols for free and the indexed A when paying. -/
theorem steep_joint_rate (N : ℕ) {a p α t r : ℝ} (hp : Mixing a p)
    (α0 : 0 ≤ α) (total : (N : ℝ) * α = 1) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (hA : a + (1 - a) * r = t) (hB : t ≤ p * (1 - r)) :
    r ∈ jointRates (unpaidSet (steep N a p hp)) (paidSet (steep N a p hp)) t := by
  refine ⟨r0, r1, fun s => unpaid (steep N a p hp) (steepRule N α none) s,
    ⟨steepRule N α none, steepRule_isRule N α none α0 total, fun s => rfl⟩,
    fun s => bought (steep N a p hp) (steepBuy N α true) s,
    ⟨steepBuy N α true, steepBuy_isRule N α true α0 total, fun s => rfl⟩, ?_⟩
  have one : ∀ b : Fin N × Option (Fin N), sure b b = 1 := fun b => sure_self b
  have free := (steepRule_isRule N α none α0 total).1
  have buy := (steepBuy_isRule N α true α0 total).1
  have s0 : 0 ≤ 1 - r := sub_nonneg.mpr r1
  have d0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.2.2
  have c0 : 0 ≤ 1 - a := sub_nonneg.mpr (le_trans hp.2.1 hp.2.2.2)
  intro s
  obtain ⟨c, l, i⟩ := s
  show t ≤ (1 - r) * unpaid (steep N a p hp) (steepRule N α none) (c, (l, i)) +
    r * bought (steep N a p hp) (steepBuy N α true) (c, (l, i))
  cases c
  · have e : steepRule N α none (some (l, none)) (l, none) = 1 := one (l, none)
    have k1 := mul_nonneg s0 (mul_nonneg d0 (free none (l, none)))
    have k2 := mul_nonneg r0
      (mul_nonneg hp.2.2.1 (buy (some (l, none), (some true, i)) (l, none)))
    have k3 := mul_nonneg r0 (mul_nonneg d0 (buy (none, (some false, i)) (l, none)))
    rw [steep_unpaid_B, steep_paid_B, e]
    linarith only [hB, k1, k2, k3]
  · have e : steepRule N α none (some (l, some i)) (l, some i) = 1 := one (l, some i)
    have f1 : steepBuy N α true (some (l, none), (none, i)) (l, some i) = 1 :=
      one (l, some i)
    have f2 : steepBuy N α true (some (l, none), (some true, i)) (l, some i) = 1 :=
      one (l, some i)
    have f3 : steepBuy N α true (some (l, some i), (some false, i)) (l, some i) = 1 :=
      one (l, some i)
    have k := mul_nonneg s0 (mul_nonneg c0 (free (some (l, none)) (l, some i)))
    rw [steep_unpaid_A, steep_paid_A, e, f1, f2, f3]
    linarith only [hA, k]

/-- Every floor-respecting rate s satisfies
    p * (t - a) - 1 / N ≤ s * (p * (p - a) + (1 - p) * η). -/
theorem steep_slack_rate (N : ℕ) (l0 : Fin N) {a p α t η x y s : ℝ} (hp : Mixing a p)
    (α0 : 0 ≤ α) (total : (N : ℝ) * α = 1)
    (hs : s ∈ slackRates (unpaidSet (steep N a p hp)) (paidSet (steep N a p hp))
      x y t η) (hty : p ≤ y) :
    p * (t - a) - α ≤ s * (p * (p - a) + (1 - p) * η) := by
  have p0 : 0 ≤ p := hp.2.2.1
  have d0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.2.2
  obtain ⟨s0, s1, u, hu, v, hv, _, fv, hmix⟩ := hs
  obtain ⟨l, b⟩ := steep_paid_cap N l0 hp v hv
  have cu := steep_unpaid_cap N hp u hu l
  have sB : (N : ℝ) * (p - η) ≤ ∑ i : Fin N, v (false, (l, i)) :=
    fin_floor N (p - η) (fun i => v (false, (l, i))) 
      (fun i => le_trans (sub_le_sub_right hty η) (fv (false, (l, i))))
  have cA : (N : ℝ) * t ≤ (1 - s) * (∑ i : Fin N, u (true, (l, i))) +
      s * (∑ i : Fin N, v (true, (l, i))) :=
    fin_constraint N t s (fun i => u (true, (l, i))) (fun i => v (true, (l, i)))
      (fun i => hmix (true, (l, i)))
  have kB := mul_le_mul_of_nonneg_left sB d0
  have pV : p * (∑ i : Fin N, v (true, (l, i))) ≤
      (1 - p) * (1 - p) + (N : ℝ) * p - (1 - p) * ((N : ℝ) * (p - η)) := by
    linarith only [b, kB]
  have k1 := mul_le_mul_of_nonneg_left cu (mul_nonneg (sub_nonneg.mpr s1) p0)
  have k3 := mul_le_mul_of_nonneg_left pV s0
  have k4 := mul_le_mul_of_nonneg_left cA p0
  have k5 : p * ((N : ℝ) * t) ≤ (1 - s) * p * ((1 - a) + (N : ℝ) * a) +
      s * ((1 - p) * (1 - p) + (N : ℝ) * p - (1 - p) * ((N : ℝ) * (p - η))) := by
    linarith only [k1, k3, k4]
  have k6 := mul_le_mul_of_nonneg_left k5 α0
  have e : (N : ℝ) * α * (p * t - (1 - s) * (p * a) - s * (p * p + (1 - p) * η)) =
      1 * (p * t - (1 - s) * (p * a) - s * (p * p + (1 - p) * η)) := by
    rw [total]
  have m1 := mul_nonneg (mul_nonneg α0 (sub_nonneg.mpr s1))
    (add_nonneg d0 (mul_nonneg p0 hp.1))
  have m2 := mul_nonneg (mul_nonneg α0 s0) (add_nonneg p0 (mul_nonneg p0 d0))
  linarith only [k6, e, m1, m2]

/-- With paid level y between t and 1, every K below
    y * (1 - t) / (y * (y - t) + (1 - y) * η) is exceeded by a finite experiment.
    The free private mass is t - r. Choose r first and then N. -/
theorem mixed_lower {t η y K : ℝ} (hη : 0 < η) (t0 : 0 < t) (hty : t < y) (y1 : y < 1)
    (hK : 0 ≤ K) (gain : K * (y * (y - t) + (1 - y) * η) < y * (1 - t)) :
    ∃ ρ : ℝ, ρ ∈ ratios t η ∧ K < ρ := by
  have y0 : 0 < y := lt_trans t0 hty
  have s0 : 0 < 1 - t := sub_pos.mpr (lt_trans hty y1)
  have d0 : 0 < 1 - y := sub_pos.mpr y1
  have wpos := mul_pos s0 (sub_pos.mpr hty)
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = y * (1 - t) - K * (y * (y - t) + (1 - y) * η) :=
    ⟨_, rfl⟩
  have gpos : 0 < g := by linarith only [hg, gain]
  have g1 : g ≤ 1 := by
    have k1 := mul_nonneg hK (add_nonneg
      (mul_nonneg (le_of_lt y0) (sub_nonneg.mpr (le_of_lt hty)))
      (mul_nonneg (le_of_lt d0) (le_of_lt hη)))
    have k2 := mul_pos y0 t0
    linarith only [hg, k1, k2, y1]
  have scale : 0 < 4 * (K + 1) := by linarith only [hK]
  obtain ⟨k, hk⟩ := exists_quotient g (4 * (K + 1)) scale.ne'
  have kpos : 0 < k := positive_factor scale (by rw [hk]; exact gpos)
  obtain ⟨r, rpos, rt, ry, rk⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ t ∧ r ≤ (1 - t) * (y - t) ∧
      r ≤ k :=
    ⟨min t (min ((1 - t) * (y - t)) k), lt_min t0 (lt_min wpos kpos), min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have rg : r * (4 * (K + 1)) ≤ g := by
    have m := mul_le_mul_of_nonneg_right rk (le_of_lt scale)
    linarith only [m, hk]
  have rgpos : 0 < r * g := mul_pos rpos gpos
  have rgr := mul_le_mul_of_nonneg_left g1 (le_of_lt rpos)
  have four : (0 : ℝ) < 4 := by linarith
  obtain ⟨X, hX⟩ := exists_quotient 4 (r * g) rgpos.ne'
  have X0 : 0 < X := positive_factor rgpos (by rw [hX]; exact four)
  obtain ⟨N, hN⟩ := exists_nat_gt (X + 1)
  have N1 : 1 < (N : ℝ) := by linarith only [hN, X0]
  have Npos : 0 < (N : ℝ) := by linarith only [N1]
  obtain ⟨α, hα⟩ := exists_quotient 1 (N : ℝ) Npos.ne'
  have total : (N : ℝ) * α = 1 := by linarith only [hα]
  have α0 : 0 < α := positive_factor Npos (by rw [hα]; exact zero_lt_one)
  have tiny : 4 * α < r * g := by
    have k1 : X < (N : ℝ) := by linarith only [hN]
    have k2 := mul_lt_mul_of_pos_left k1 rgpos
    have k3 : 4 < r * g * (N : ℝ) := by linarith only [hX, k2]
    have k4 := mul_lt_mul_of_pos_left k3 α0
    have e : (N : ℝ) * α * (r * g) = 1 * (r * g) := by
      rw [total]
    linarith only [k4, e]
  have αr : α < r := by linarith only [tiny, rgr, α0]
  have a1 : 0 < 1 - (t - r) := by linarith only [s0, rpos]
  obtain ⟨q, hq⟩ := exists_quotient r (1 - (t - r)) a1.ne'
  have q0 : 0 < q := positive_factor a1 (by rw [hq]; exact rpos)
  have q1 : q ≤ 1 := cancel_le a1 (by linarith only [hq, s0])
  have hA : t - r + (1 - (t - r)) * q = t := by linarith only [hq]
  have hB : t ≤ y * (1 - q) := by
    have k1 := mul_nonneg (le_of_lt q0) (le_of_lt rpos)
    have k2 : q ≤ y - t := cancel_le s0 (by linarith only [hq, k1, ry])
    have k3 := mul_nonneg (le_of_lt d0) (le_of_lt q0)
    linarith only [k2, k3]
  have hp : Mixing (t - r) y :=
    ⟨sub_nonneg.mpr rt, by linarith only [hty, rpos], le_of_lt y0, le_of_lt y1⟩
  have N0 : 0 < N := by
    first
      | exact Nat.cast_pos.mp Npos
      | exact Nat.pos_of_ne_zero (fun z => by
          rw [z, Nat.cast_zero] at Npos
          exact lt_irrefl (0 : ℝ) Npos)
  have l0 : Fin N := ⟨0, N0⟩
  have inhabited : Nonempty (Bool × (Fin N × Fin N)) := ⟨(true, (l0, l0))⟩
  obtain ⟨⟨x, hx⟩, w, hw⟩ := optima_attained (steep N (t - r) y hp)
  have yw : y ≤ w := hw.2 (steep_paid_level N hp (le_of_lt α0) total)
  have tw : t ≤ w := le_trans (le_of_lt hty) yw
  have high : x < t := by
    obtain ⟨u, hu, hxu⟩ := hx.1
    have k1 := fin_floor N x (fun i => u (true, (l0, i)))
      (fun i => hxu (true, (l0, i)))
    have k2 := mul_le_mul_of_nonneg_left
      (le_trans k1 (steep_unpaid_cap N hp u hu l0)) (le_of_lt α0)
    have e : (N : ℝ) * α * (x - (t - r)) = 1 * (x - (t - r)) := by
      rw [total]
    have k3 := mul_nonneg (le_of_lt α0) (sub_nonneg.mpr rt)
    linarith only [k2, e, k3, αr]
  obtain ⟨⟨j, hj⟩, s, hs⟩ := rates_exist (x := x) (y := w) (t := t) (η := η)
    (unpaidSet (steep N (t - r) y hp)) (paidSet (steep N (t - r) y hp))
    (le_of_lt hη) hx.1 hw.1 tw
  have jpos : 0 < j :=
    (separate_slack_law (steep N (t - r) y hp) hη hx hw high tw hj hs).1
  have jq : j ≤ q := hj.1
    (steep_joint_rate N hp (le_of_lt α0) total (le_of_lt q0) q1 hA hB)
  have Qpos : 0 < y * (y - (t - r)) + (1 - y) * η :=
    add_pos (mul_pos y0 (by linarith only [hty, rpos])) (mul_pos d0 hη)
  have lower : y * (t - (t - r)) - α ≤ s * (y * (y - (t - r)) + (1 - y) * η) :=
    scale_lower Qpos hs
      (fun _ hr => steep_slack_rate N l0 hp (le_of_lt α0) total hr yw)
  refine ⟨s / j, ratio_mem (steep N (t - r) y hp) hx hw high tw hj hs, ?_⟩
  apply Classical.byContradiction
  intro neg
  have k1 : s ≤ K * j := (div_le_iff₀ jpos).1 (not_lt.mp neg)
  have k2 := le_trans k1 (mul_le_mul_of_nonneg_left jq hK)
  have k3 := le_trans lower (mul_le_mul_of_nonneg_right k2 (le_of_lt Qpos))
  have k4 := mul_le_mul_of_nonneg_right k3 (le_of_lt a1)
  have e1 : q * (1 - (t - r)) * (K * (y * (y - (t - r)) + (1 - y) * η)) =
      r * (K * (y * (y - (t - r)) + (1 - y) * η)) := by
    rw [hq]
  have e2 : r * g = r * (y * (1 - t) - K * (y * (y - t) + (1 - y) * η)) := by
    rw [hg]
  have sq := mul_nonneg (le_of_lt rpos) (le_of_lt rpos)
  have c1 := mul_nonneg (le_of_lt d0) (mul_nonneg hK sq)
  have c2 := mul_le_mul_of_nonneg_left rg (le_of_lt rpos)
  have c3 := mul_nonneg (le_of_lt α0) (sub_nonneg.mpr rt)
  have c4 := mul_nonneg (le_of_lt y0) sq
  linarith only [k4, e1, e2, c1, c2, c3, c4, sq, tiny, rgpos]

/-- Every constant K with K * η < t is exceeded by a finite experiment at target t.
    The paid level is taken slightly above t. -/
theorem steep_lower {t η K : ℝ} (hη : 0 < η) (t0 : 0 < t) (ht1 : t < 1) (hK : 0 ≤ K)
    (gain : K * η < t) : ∃ ρ : ℝ, ρ ∈ ratios t η ∧ K < ρ := by
  have s0 : 0 < 1 - t := sub_pos.mpr ht1
  have scale : 0 < K + 1 := by linarith only [hK]
  obtain ⟨e, he⟩ := exists_quotient ((1 - t) * (t - K * η)) (K + 1) scale.ne'
  have epos : 0 < e :=
    positive_factor scale (by rw [he]; exact mul_pos s0 (sub_pos.mpr gain))
  have ke := mul_nonneg hK (le_of_lt epos)
  have e1 : e < 1 - t := by
    have k1 := mul_nonneg (le_of_lt s0) (mul_nonneg hK (le_of_lt hη))
    have k2 := mul_pos s0 s0
    linarith only [he, ke, k1, k2]
  refine mixed_lower (y := t + e) hη t0 (by linarith only [epos])
    (by linarith only [e1]) hK ?_
  have p1 := mul_pos epos s0
  have p2 := mul_nonneg ke (le_of_lt (sub_pos.mpr e1))
  have p3 := mul_nonneg ke (le_of_lt hη)
  linarith only [he, epos, p1, p2, p3]

/-- Exact fixed-target supremum for every target above the slack. -/
theorem fixed_target_law {t η : ℝ} (hη : 0 < η) (hηt : η < t) (ht1 : t < 1) :
    IsLUB (ratios t η) (max t (1 - t + η) / η) := by
  refine ⟨?_, ?_⟩
  · intro ρ hρ
    obtain ⟨H, W, O, Z, A, fH, fW, fO, fZ, fA, nH, E, x, y, j, s,
      hx, hy, hxt, hty, hj, hs, hval⟩ := hρ
    rw [hval]
    exact target_slack_law E hη hηt ht1 hx hy hxt hty hj hs
  · intro B hB
    apply Classical.byContradiction
    intro neg
    have gain : B * η < max t (1 - t + η) := by
      apply Classical.byContradiction
      intro bad
      exact neg ((div_le_iff₀ hη).2 (not_lt.mp bad))
    have found : ∃ ρ : ℝ, ρ ∈ ratios t η ∧ B < ρ := by
      by_cases easy : B * η < 1 - t + η
      · exact tight_lower (le_of_lt hη) hηt ht1 easy
      · have hard := not_lt.mp easy
        have other : B * η < t := by
          apply Classical.byContradiction
          intro bad
          have top : max t (1 - t + η) ≤ B * η := max_le (not_lt.mp bad) hard
          linarith only [gain, top]
        have B0 : 0 ≤ B := by
          apply Classical.byContradiction
          intro negB
          have k := mul_neg_of_neg_of_pos (not_le.mp negB) hη
          linarith only [k, hard, hη, ht1]
        exact steep_lower hη (lt_trans hη hηt) ht1 B0 other
    obtain ⟨ρ, mem, above⟩ := found
    have k : ρ ≤ B := hB mem
    linarith only [k, above]

/-- Exact fixed-target supremum for every target at or below the slack η = z * z. -/
theorem low_target_law {t z : ℝ} (z0 : 0 < z) (z1 : z < 1) (t0 : 0 < t)
    (htz : t ≤ z * z) :
    IsLUB (ratios t (z * z)) ((1 - t) / (2 * z - z * z - t)) := by
  have zz := mul_pos z0 (sub_pos.mpr z1)
  have tz : t < z := by linarith only [zz, htz]
  have Dpos : 0 < 2 * z - z * z - t := by linarith only [zz, tz]
  have s0 : 0 < 1 - t := by linarith only [tz, z1]
  refine ⟨?_, ?_⟩
  · intro ρ hρ
    obtain ⟨H, W, O, Z, A, fH, fW, fO, fZ, fA, nH, E, x, y, j, s,
      hx, hy, hxt, hty, hj, hs, hval⟩ := hρ
    rw [hval]
    exact low_slack_law E z0 z1 htz hx hy hxt hty hj hs
  · intro B hB
    apply Classical.byContradiction
    intro neg
    have gain : B * (2 * z - z * z - t) < 1 - t := by
      apply Classical.byContradiction
      intro bad
      exact neg ((div_le_iff₀ Dpos).2 (not_lt.mp bad))
    have found : ∃ ρ : ℝ, ρ ∈ ratios t (z * z) ∧ B < ρ := by
      by_cases B0 : 0 ≤ B
      · have k := mul_lt_mul_of_pos_left gain z0
        exact mixed_lower (mul_pos z0 z0) t0 tz z1 B0 (by linarith only [k])
      · have k := mul_pos z0 s0
        obtain ⟨ρ, mem, pos⟩ := mixed_lower (K := 0) (mul_pos z0 z0) t0 tz z1
          (le_refl 0) (by linarith only [k])
        exact ⟨ρ, mem, lt_trans (not_le.mp B0) pos⟩
    obtain ⟨ρ, mem, above⟩ := found
    have k : ρ ≤ B := hB mem
    linarith only [k, above]

theorem square_root {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ z * z = η := by
  have found : ∃ z : ℝ, 0 ≤ z ∧ z * z = η := by
    first
      | exact ⟨Real.sqrt η, Real.sqrt_nonneg η, Real.mul_self_sqrt (le_of_lt h0)⟩
      | have cont : ContinuousOn (fun z : ℝ => z * z) (Set.Icc 0 1) :=
          (continuous_id.mul continuous_id).continuousOn
        have mem : η ∈ Set.Icc ((0 : ℝ) * 0) (1 * 1) :=
          ⟨by linarith only [h0], by linarith only [h1]⟩
        obtain ⟨z, hz, e⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) cont mem
        exact ⟨z, hz.1, e⟩
  obtain ⟨z, hz, e⟩ := found
  refine ⟨z, ?_, ?_, e⟩
  · apply Classical.byContradiction
    intro neg
    have k := mul_nonneg hz (sub_nonneg.mpr (not_lt.mp neg))
    linarith only [k, e, h0]
  · apply Classical.byContradiction
    intro neg
    have k1 := not_lt.mp neg
    have k2 := mul_nonneg hz (sub_nonneg.mpr k1)
    linarith only [k1, k2, e, h1]

/-- The exact penalty at every interior target and every slack in (0, 1). Below the slack
    z is the positive square root of η. -/
theorem interior_target_law {t η : ℝ} (t0 : 0 < t) (t1 : t < 1) (hη : 0 < η)
    (hη1 : η < 1) :
    (η < t → IsLUB (ratios t η) (max t (1 - t + η) / η)) ∧
      (t ≤ η → ∃ z : ℝ, 0 < z ∧ z * z = η ∧
        IsLUB (ratios t η) ((1 - t) / (2 * z - η - t))) := by
  refine ⟨fun h => fixed_target_law hη h t1, ?_⟩
  intro h
  obtain ⟨z, z0, z1, hz⟩ := square_root hη hη1
  have law := low_target_law z0 z1 t0 (le_trans h (le_of_eq hz.symm))
  rw [hz] at law
  exact ⟨z, z0, hz, law⟩

end SeparateSlack

/-! Purchase minima are attained, and the absolute saving has the sharp value 1 - η.
    No indexed prior theorem is used or adapted in this part. -/

namespace SeparateSlack

/-- Purchase rates that reach a target from compact success sets form a compact set. -/
theorem joint_compact {H : Type} {U V : Set (H → ℝ)} (hU : IsCompact U) (hV : IsCompact V)
    (t : ℝ) : IsCompact (jointRates U V t) := by
  have e0 : Continuous (fun p : ℝ × ((H → ℝ) × (H → ℝ)) => p.1) := continuous_fst
  have e1 : Continuous (fun p : ℝ × ((H → ℝ) × (H → ℝ)) => p.2.1) := by
    first
      | exact continuous_fst.comp continuous_snd
      | exact continuous_snd.fst
  have e2 : Continuous (fun p : ℝ × ((H → ℝ) × (H → ℝ)) => p.2.2) := by
    first
      | exact continuous_snd.comp continuous_snd
      | exact continuous_snd.snd
  have c : IsClosed (setOf (fun p : ℝ × ((H → ℝ) × (H → ℝ)) =>
      ∀ h : H, t ≤ (1 - p.1) * p.2.1 h + p.1 * p.2.2 h)) := by
    refine floor_closed t (fun (h : H) (p : ℝ × ((H → ℝ) × (H → ℝ))) =>
      (1 - p.1) * p.2.1 h + p.1 * p.2.2 h) ?_
    intro h
    have k0 : Continuous (fun p : ℝ × ((H → ℝ) × (H → ℝ)) => 1 - p.1) := by
      first
        | exact continuous_const.sub e0
        | exact Continuous.sub continuous_const e0
    have k1 : Continuous (fun p : ℝ × ((H → ℝ) × (H → ℝ)) => p.2.1 h) := by
      first
        | exact (continuous_apply h).comp e1
        | exact continuous_pi_iff.mp e1 h
    have k2 : Continuous (fun p : ℝ × ((H → ℝ) × (H → ℝ)) => p.2.2 h) := by
      first
        | exact (continuous_apply h).comp e2
        | exact continuous_pi_iff.mp e2 h
    exact (k0.mul k1).add (e0.mul k2)
  have box : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have k := box.prod (hU.prod hV)
  have im := (k.inter_right c).image e0
  refine compact_congr im ?_
  intro r
  constructor
  · intro w
    obtain ⟨p, ⟨⟨hr, hu, hv⟩, hp⟩, rfl⟩ := w
    exact ⟨hr.1, hr.2, p.2.1, hu, p.2.2, hv, hp⟩
  · intro w
    obtain ⟨r0, r1, u, hu, v, hv, hr⟩ := w
    exact ⟨(r, (u, v)), ⟨⟨⟨r0, r1⟩, hu, hv⟩, hr⟩, rfl⟩

/-- The branch floors are closed conditions, so floor-respecting rates are compact too. -/
theorem slack_compact {H : Type} {U V : Set (H → ℝ)} (hU : IsCompact U) (hV : IsCompact V)
    (x y t η : ℝ) : IsCompact (slackRates U V x y t η) := by
  have cut : ∀ c : ℝ, IsClosed (setOf (fun u : H → ℝ => ∀ h : H, c ≤ u h)) := fun c =>
    floor_closed c (fun (h : H) (u : H → ℝ) => u h) (fun h => continuous_apply h)
  refine compact_congr (joint_compact (hU.inter_right (cut (x - η)))
    (hV.inter_right (cut (y - η))) t) ?_
  intro r
  constructor
  · intro w
    obtain ⟨r0, r1, u, ⟨hu, fu⟩, v, ⟨hv, fv⟩, hr⟩ := w
    exact ⟨r0, r1, u, hu, v, hv, fu, fv, hr⟩
  · intro w
    obtain ⟨r0, r1, u, hu, v, hv, fu, fv, hr⟩ := w
    exact ⟨r0, r1, u, ⟨hu, fu⟩, v, ⟨hv, fv⟩, hr⟩

theorem least_exists {S : Set ℝ} (hS : IsCompact S) (ne : S.Nonempty) :
    ∃ m : ℝ, IsLeast S m := by
  first
    | exact hS.exists_isLeast ne
    | exact ⟨sInf S, hS.isLeast_sInf ne⟩

/-- Both minimal purchase rates are attained in every experiment. Zero slack is allowed. -/
theorem rates_attained {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) {x y t η : ℝ} (hη : 0 ≤ η)
    (hx : x ∈ levels (unpaidSet E)) (hy : y ∈ levels (paidSet E)) (hty : t ≤ y) :
    (∃ j : ℝ, IsLeast (jointRates (unpaidSet E) (paidSet E) t) j) ∧
      ∃ s : ℝ, IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s := by
  have cu : IsCompact (unpaidSet E) := image_compact E.weight E.ok E.free
  have cv : IsCompact (paidSet E) :=
    image_compact E.weight E.ok (fun h k => (E.free h k, E.paid h k))
  obtain ⟨u, hu, xu⟩ := hx
  obtain ⟨v, hv, yv⟩ := hy
  have full : ∀ h, t ≤ (1 - (1 : ℝ)) * u h + 1 * v h := by
    intro h
    have a := yv h
    linarith
  have fu : ∀ h, x - η ≤ u h := by
    intro h
    have a := xu h
    linarith
  have fv : ∀ h, y - η ≤ v h := by
    intro h
    have a := yv h
    linarith
  constructor
  · exact least_exists (joint_compact cu cv t)
      ⟨1, zero_le_one, le_refl 1, u, hu, v, hv, full⟩
  · exact least_exists (slack_compact cu cv x y t η)
      ⟨1, zero_le_one, le_refl 1, u, hu, v, hv, fu, fv, full⟩

theorem glb_least {S : Set ℝ} {g : ℝ} (h : ∃ m : ℝ, IsLeast S m) (hg : IsGLB S g) :
    IsLeast S g := by
  obtain ⟨m, hm⟩ := h
  have e : g = m := hg.unique hm.isGLB
  rw [e]
  exact hm

/-- The greatest lower bounds used in the earlier theorems are minima. -/
theorem infima_are_minima {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) {x y t η j s : ℝ} (hη : 0 ≤ η)
    (hx : x ∈ levels (unpaidSet E)) (hy : y ∈ levels (paidSet E)) (hty : t ≤ y)
    (hj : IsGLB (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsGLB (slackRates (unpaidSet E) (paidSet E) x y t η) s) :
    IsLeast (jointRates (unpaidSet E) (paidSet E) t) j ∧
      IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s := by
  obtain ⟨a, b⟩ := rates_attained E hη hx hy hty
  exact ⟨glb_least a hj, glb_least b hs⟩

theorem div_back (a d : ℝ) (hd : d ≠ 0) : a / d * d = a := by
  first
    | exact div_mul_cancel₀ a hd
    | rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one]

/-- The complementary case in the question: above the threshold the joint rate is large. -/
theorem complementary_threshold {t η q : ℝ} (hη : 0 < η) (t1 : t ≤ 1) (q1 : q < 1)
    (large : η < q * (1 - t) / (1 - q)) : η / (1 - t + η) < q := by
  have d0 : 0 < 1 - q := by linarith
  have D0 : 0 < 1 - t + η := by linarith
  have m := lt_of_lt_of_eq (mul_lt_mul_of_pos_right large d0)
    (div_back (q * (1 - t)) (1 - q) d0.ne')
  have e : (1 - t + η) * (η / (1 - t + η)) = η :=
    (mul_comm (1 - t + η) (η / (1 - t + η))).trans (div_back η (1 - t + η) D0.ne')
  refine cancel_lt D0 ?_
  rw [e]
  linarith

/-- For any joint policy with q < 1, either its unpaid rule meets the unpaid floor in every
    state or its purchase rate exceeds η / (1 - t + η). -/
theorem eligible_or_large {H : Type} {u v : H → ℝ} {x t η q : ℝ} (hη : 0 < η)
    (t1 : t ≤ 1) (q0 : 0 ≤ q) (q1 : q < 1) (v1 : ∀ h, v h ≤ 1) (hxt : x < t)
    (hq : ∀ h, t ≤ (1 - q) * u h + q * v h) :
    (∀ h, x - η ≤ u h) ∨ η / (1 - t + η) < q := by
  refine Or.elim (Classical.em (q * (1 - t) / (1 - q) ≤ η)) ?_ ?_
  · intro small
    exact Or.inl (fun h => joint_rule_eligible q0 q1 (v1 h) hxt small (hq h))
  · intro big
    exact Or.inr (complementary_threshold hη t1 q1 (not_le.mp big))

/-- Absolute savings s - j realized by finite experiments, with both minima attained. -/
def savings (t η : ℝ) : Set ℝ :=
  setOf (fun d : ℝ => ∃ (H W O Z A : Type) (_ : Fintype H) (_ : Fintype W)
    (_ : Fintype O) (_ : Fintype Z) (_ : Fintype A) (_ : Nonempty H)
    (E : Experiment H W O Z A) (x y j s : ℝ),
    IsGreatest (levels (unpaidSet E)) x ∧ IsGreatest (levels (paidSet E)) y ∧
      x < t ∧ t ≤ y ∧ IsLeast (jointRates (unpaidSet E) (paidSet E) t) j ∧
      IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s ∧ d = s - j)

theorem saving_mem {H W O Z A : Type} [fH : Fintype H] [fW : Fintype W] [fO : Fintype O]
    [fZ : Fintype Z] [fA : Fintype A] [nH : Nonempty H]
    (E : Experiment H W O Z A) {x y t η j s : ℝ}
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y)
    (hxt : x < t) (hty : t ≤ y)
    (hj : IsLeast (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s) :
    s - j ∈ savings t η :=
  ⟨H, W, O, Z, A, fH, fW, fO, fZ, fA, nH, E, x, y, j, s, hx, hy, hxt, hty, hj, hs, rfl⟩

/-- Joint design never saves more than 1 - η in absolute purchase rate. -/
theorem saving_bound {H W O Z A : Type} [Fintype W] [Fintype A] [Nonempty H]
    (E : Experiment H W O Z A) {x y t η j s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y)
    (hxt : x < t) (hty : t ≤ y)
    (hj : IsLeast (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s) :
    s - j ≤ 1 - η := by
  obtain ⟨j0, js, s1, r1, rest⟩ := separate_slack_law E hη hx hy hxt hty hj.isGLB hs.isGLB
  have b := mul_le_mul_of_nonneg_right (rest hη1) (mul_nonneg j0.le hη.le)
  have b2 : s / j * (j * η) = s * η := by
    rw [← mul_assoc, div_back s j j0.ne']
  have b3 : 1 / η * (j * η) = j := by
    rw [mul_comm j η, ← mul_assoc, div_back 1 η hη.ne', one_mul]
  have b4 : s * η ≤ j := le_of_eq_of_le b2.symm (le_of_le_of_eq b b3)
  have k : s * (1 - η) ≤ 1 * (1 - η) := mul_le_mul_of_nonneg_right s1 (by linarith)
  linarith

/-- Parameters of the deterministic-bit family for the absolute saving. The shared mass h
    is chosen first and the size M second, with α standing for 1 / (2 * M). -/
theorem saving_parameters {t η K : ℝ} (hη : 0 ≤ η) (hηt : η < t) (ht1 : t < 1)
    (hK : 0 ≤ K) (gain : K * (1 - t + η) < 1 - t) :
    ∃ (g h α : ℝ) (M : ℕ), g = 1 - t - K * (1 - t + η) ∧ 0 < g ∧ K ≤ 1 ∧ 0 < h ∧
      4 * h ≤ t - η ∧ 4 * h ≤ g ∧ 0 < α ∧ α ≤ 1 ∧ 0 < M ∧ 2 * (M : ℝ) * α = 1 ∧
      2 * α < h * h * g ∧ 2 * α < h * h := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 - t - K * (1 - t + η) := ⟨_, rfl⟩
  have g0 : 0 < g := by linarith
  have Kn : 0 ≤ K * (1 - t + η) := mul_nonneg hK (by linarith)
  have g1 : g ≤ 1 := by linarith
  have room : 0 < 1 - t + η := by linarith
  have K1 : K ≤ 1 := cancel_le room (by linarith)
  obtain ⟨h, h4⟩ : ∃ h : ℝ, 4 * h = min (t - η) g := ⟨min (t - η) g / 4, by linarith⟩
  have m0 : 0 < min (t - η) g := lt_min (by linarith) g0
  have m1 : min (t - η) g ≤ t - η := min_le_left _ _
  have m2 : min (t - η) g ≤ g := min_le_right _ _
  have h0 : 0 < h := by linarith
  have h1 : h ≤ 1 := by linarith
  have ht : 4 * h ≤ t - η := by linarith
  have hgap : 4 * h ≤ g := by linarith
  have hh0 : 0 < h * h := mul_pos h0 h0
  have hh1 : h * h ≤ 1 * 1 := mul_le_mul h1 h1 h0.le zero_le_one
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 2 * c = h * h * g := ⟨h * h * g / 2, by linarith⟩
  have hhg0 : 0 < h * h * g := mul_pos hh0 g0
  have hhg1 : h * h * g ≤ h * h * 1 := mul_le_mul_of_nonneg_left g1 hh0.le
  have c0 : 0 < c := by linarith
  have c1 : 2 * c ≤ h * h := by linarith
  obtain ⟨r, hr⟩ := exists_quotient 1 c c0.ne'
  obtain ⟨M, hM⟩ := exists_nat_gt r
  have r0 : 0 < r := positive_factor c0 (by linarith)
  have M0 : (0 : ℝ) < (M : ℝ) := lt_trans r0 hM
  have Mc : r * c < (M : ℝ) * c := mul_lt_mul_of_pos_right hM c0
  have two : 0 < 2 * (M : ℝ) := by linarith
  obtain ⟨α, hα⟩ := exists_quotient 1 (2 * (M : ℝ)) two.ne'
  have a0 : 0 < α := positive_factor two (by linarith)
  have total : 2 * (M : ℝ) * α = 1 := (mul_comm (2 * (M : ℝ)) α).trans hα
  have ac : α < c := cancel_lt two (by linarith)
  have a2 : 2 * α < h * h * g := by linarith
  have a3 : 2 * α < h * h := by linarith
  have a1 : α ≤ 1 := by linarith
  have Mn : 0 < M := by
    first
      | exact Nat.cast_pos.mp M0
      | exact Nat.pos_of_ne_zero (fun z => absurd M0 (by simp [z]))
  exact ⟨g, h, α, M, hg, g0, K1, h0, ht, hgap, a0, a1, Mn, total, a2, a3⟩

/-- At a fixed target above the slack, every K below (1 - t) / (1 - t + η) is exceeded by
    the absolute saving of a finite experiment with a noiseless paid bit. -/
theorem saving_lower {t η K : ℝ} (hη : 0 ≤ η) (hηt : η < t) (ht1 : t < 1) (hK : 0 ≤ K)
    (gain : K * (1 - t + η) < 1 - t) : ∃ d : ℝ, d ∈ savings t η ∧ K < d := by
  obtain ⟨g, h, α, M, hg, g0, K1, h0, ht, hgap, a0, a1, Mn, total, a2, a3⟩ :=
    saving_parameters hη hηt ht1 hK gain
  have hh0 : 0 < h * h := mul_pos h0 h0
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = t - η - 2 * h := ⟨_, rfl⟩
  have b0 : 0 ≤ β := by linarith
  have b1 : β < 1 := by linarith
  have D0 : 0 < 1 - β := by linarith
  have bt : β ≤ t := by linarith
  have room : β + h ≤ t := by linarith
  have hp : Admissible t h β := ⟨h0.le, by linarith, ht1.le, b0, b1.le⟩
  have T0 : 0 ≤ 1 - t := by linarith
  have P1 : (1 - β) * (1 - t) ≤ 1 := by
    have n := mul_nonneg b0 T0
    linarith
  have Pa : (1 - β) * (1 - t) * α ≤ 1 * α := mul_le_mul_of_nonneg_right P1 a0.le
  have small : (1 - β) * (1 - t) * α < h * (t - β) := by
    have e : h * β = h * (t - η - 2 * h) := by rw [hβ]
    have f : 0 ≤ h * η := mul_nonneg h0.le hη
    linarith
  obtain ⟨x, hx, x0, x1⟩ := tight_unpaid_optimum M hp h0 b1 room a0.le total small
  have hy := tight_paid_optimum M hp a0.le a1 total
  have hty : t ≤ t + (1 - t) * α := by
    have n := mul_nonneg T0 a0.le
    linarith
  obtain ⟨⟨j, hj⟩, s, hs⟩ := rates_attained (tight M t h β hp) hη hx.1 hy.1 hty
  have reach : β + h ≤ x - η := by linarith
  have sl := tight_slack_rate M hp reach hs.1
  obtain ⟨q, hq⟩ := exists_quotient (t - β) (1 - β) D0.ne'
  have jq : j ≤ q := hj.2 (tight_joint_rate M hp b1 bt a0.le total hq)
  have s1 : 1 - s < g / 2 := by
    have sm := mul_le_mul_of_nonneg_left sl a0.le
    have p1 : 2 * (M : ℝ) * α * (h * h) = 1 * (h * h) := by rw [total]
    have p2 : 2 * (M : ℝ) * α * (s * (h * h)) = 1 * (s * (h * h)) := by rw [total]
    refine cancel_lt hh0 ?_
    linarith
  have key : 0 < (s - j - K) * (1 - β) := by
    have u1 : j * (1 - β) ≤ q * (1 - β) := mul_le_mul_of_nonneg_right jq D0.le
    have u2 : (1 - s) * (1 - β) < g / 2 * (1 - β) := mul_lt_mul_of_pos_right s1 D0
    have u3 : g / 2 * (1 - β) ≤ g / 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have u4 : h * K ≤ h * 1 := mul_le_mul_of_nonneg_left K1 h0.le
    have e2 : K * β = K * (t - η - 2 * h) := by rw [hβ]
    linarith
  have inhabited : Nonempty (Label M) := ⟨(true, (⟨0, Mn⟩, true))⟩
  refine ⟨s - j, saving_mem (tight M t h β hp) hx hy x1 hty hj hs, ?_⟩
  have pos := positive_factor D0 key
  linarith

/-- The best universal bound on the absolute saving of joint design is 1 - η. -/
theorem saving_supremum {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    IsLUB (setOf (fun d : ℝ => ∃ t : ℝ, d ∈ savings t η)) (1 - η) := by
  constructor
  · intro d w
    obtain ⟨t, H, W, O, Z, A, fH, fW, fO, fZ, fA, nH, E, x, y, j, s, hx, hy, hxt, hty,
      hj, hs, rfl⟩ := w
    exact saving_bound E hη hη1.le hx hy hxt hty hj hs
  · intro c hc
    refine not_lt.mp ?_
    intro low
    obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = max c 0 := ⟨_, rfl⟩
    have K0 : 0 ≤ K := by
      rw [hKd]
      exact le_max_right _ _
    have Kc : c ≤ K := by
      rw [hKd]
      exact le_max_left _ _
    have Ke : K < 1 - η := by
      rw [hKd]
      exact max_lt low (by linarith)
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, 2 * δ = 1 - η - K := ⟨(1 - η - K) / 2, by linarith⟩
    have d0 : 0 < δ := by linarith
    have Kd : 0 ≤ K * δ := mul_nonneg K0 d0.le
    have gain : K * (1 - (η + δ) + η) < 1 - (η + δ) := by
      linarith
    have above : η < η + δ := by linarith
    have below : η + δ < 1 := by linarith
    obtain ⟨d, hd, big⟩ := saving_lower hη.le above below K0 gain
    have mem : d ∈ setOf (fun d : ℝ => ∃ t : ℝ, d ∈ savings t η) := ⟨η + δ, hd⟩
    have top : d ≤ c := hc mem
    linarith

/-- End-to-end form. Every finite experiment has attained branch optima, and at every target
    between them both purchase minima are attained and obey the ratio and saving bounds. -/
theorem attained_slack_law {H W O Z A : Type} [Fintype W] [Fintype A] [Nonempty H]
    (E : Experiment H W O Z A) :
    ∃ x y : ℝ, IsGreatest (levels (unpaidSet E)) x ∧ IsGreatest (levels (paidSet E)) y ∧
      ∀ t η : ℝ, 0 < η → x < t → t ≤ y →
        ∃ j s : ℝ, IsLeast (jointRates (unpaidSet E) (paidSet E) t) j ∧
          IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s ∧
          0 < j ∧ j ≤ s ∧ s ≤ 1 ∧ s / j ≤ max y (1 - t + η) / η ∧
          (η ≤ 1 → s / j ≤ 1 / η ∧ s - j ≤ 1 - η) := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := optima_attained E
  refine ⟨x, y, hx, hy, ?_⟩
  intro t η hη hxt hty
  obtain ⟨⟨j, hj⟩, s, hs⟩ := rates_attained E hη.le hx.1 hy.1 hty
  obtain ⟨j0, js, s1, r1, r2⟩ := separate_slack_law E hη hx hy hxt hty hj.isGLB hs.isGLB
  exact ⟨j, s, hj, hs, j0, js, s1, r1, fun small =>
    ⟨r2 small, saving_bound E hη small hx hy hxt hty hj hs⟩⟩

/-- With slack at least one the branch floors are vacuous and the two rates agree. -/
theorem slack_vacuous {H W O Z A : Type} [Fintype W] [Fintype A] [Nonempty H]
    (E : Experiment H W O Z A) {x y t η j s : ℝ} (hη : 1 ≤ η)
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y)
    (hj : IsGLB (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsGLB (slackRates (unpaidSet E) (paidSet E) x y t η) s) : s = j := by
  have inhabited : Nonempty H := inferInstance
  obtain ⟨h0⟩ := inhabited
  have x1 : x ≤ 1 := by
    obtain ⟨u, hu, xu⟩ := hx.1
    exact le_trans (xu h0) (unpaid_bounds E u hu h0).2
  have y1 : y ≤ 1 := by
    obtain ⟨v, hv, yv⟩ := hy.1
    exact le_trans (yv h0) (paid_bounds E v hv h0).2
  have into : ∀ q : ℝ, q ∈ jointRates (unpaidSet E) (paidSet E) t →
      q ∈ slackRates (unpaidSet E) (paidSet E) x y t η := by
    intro q w
    obtain ⟨q0, q1, u, hu, v, hv, hq⟩ := w
    refine ⟨q0, q1, u, hu, v, hv, ?_, ?_, hq⟩
    · intro h
      have a := (unpaid_bounds E u hu h).1
      linarith
    · intro h
      have a := (paid_bounds E v hv h).1
      linarith
  have back : ∀ q : ℝ, q ∈ slackRates (unpaidSet E) (paidSet E) x y t η →
      q ∈ jointRates (unpaidSet E) (paidSet E) t := by
    intro q w
    obtain ⟨q0, q1, u, hu, v, hv, fu, fv, hq⟩ := w
    exact ⟨q0, q1, u, hu, v, hv, hq⟩
  refine le_antisymm ?_ ?_
  · exact hj.2 (fun q hq => hs.1 (into q hq))
  · exact hs.2 (fun q hq => hj.1 (back q hq))

/-- At target one both rates equal one. -/
theorem full_target_rates {H W O Z A : Type} [Fintype W] [Fintype A] [Nonempty H]
    (E : Experiment H W O Z A) {x y η j s : ℝ} (hη : 0 < η)
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y)
    (hxt : x < 1) (hty : 1 ≤ y)
    (hj : IsGLB (jointRates (unpaidSet E) (paidSet E) 1) j)
    (hs : IsGLB (slackRates (unpaidSet E) (paidSet E) x y 1 η) s) : j = 1 ∧ s = 1 := by
  have low : ∀ q : ℝ, q ∈ jointRates (unpaidSet E) (paidSet E) 1 → 1 ≤ q := by
    intro q w
    obtain ⟨q0, q1, u, hu, v, hv, hq⟩ := w
    refine not_lt.mp ?_
    intro lt1
    have d0 : 0 < 1 - q := by linarith
    have sure1 : (1 : ℝ) ∈ levels (unpaidSet E) := by
      refine ⟨u, hu, ?_⟩
      intro h
      refine cancel_le d0 ?_
      have a := hq h
      have b := mul_le_mul_of_nonneg_left (paid_bounds E v hv h).2 q0
      linarith
    have top : 1 ≤ x := hx.2 sure1
    linarith
  have j1 : 1 ≤ j := hj.2 (fun q hq => low q hq)
  obtain ⟨j0, js, s1, rest⟩ := separate_slack_law E hη hx hy hxt hty hj hs
  constructor
  · linarith
  · linarith

/-- The same experiment with an uninformative paid observation. -/
def blind {H W O Z A : Type} [Fintype W] (E : Experiment H W O Z A) :
    Experiment H W O Bool A :=
  Experiment.mk E.weight E.weight_nonneg E.weight_total E.free (fun _ _ => true)
    E.ok E.solvable

/-- Private randomization makes the attainable unpaid vectors convex. Unpaid rules are the
    paid rules of the experiment whose paid observation is constant. -/
theorem unpaid_mix {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) (u u' : H → ℝ)
    (hu : u ∈ unpaidSet E) (hu' : u' ∈ unpaidSet E)
    (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    (fun h => (1 - b) * u h + b * u' h) ∈ unpaidSet E := by
  have lift : ∀ w : H → ℝ, w ∈ unpaidSet E → w ∈ paidSet (blind E) := by
    intro w hw
    obtain ⟨f, hf, ef⟩ := hw
    exact ⟨fun p => f p.1, ⟨fun p a => hf.1 p.1 a, fun p => hf.2 p.1⟩, ef⟩
  obtain ⟨g, hg, eg⟩ := paid_mix (blind E) u u' (lift u hu) (lift u' hu') b b0 b1
  exact ⟨fun o => g (o, true),
    ⟨fun o a => hg.1 (o, true) a, fun o => hg.2 (o, true)⟩, eg⟩

/-! Noiseless paid bits. A plan names a question from a library and one action for each value
    of the bit. The lottery over plans may depend on the free observation. When the library
    holds every function from states to Bool, the paid branch designs its bit freely.
    No indexed prior theorem is used or adapted in this part. -/

/-- The plan z asks question z.1 and answers z.2.1 on true and z.2.2 on false. -/
def bitOk {H A Q : Type} (ok : H → A → Bool) (ask : Q → H → Bool) (h : H)
    (z : Q × (A × A)) : Bool :=
  ok h (cond (ask z.1 h) z.2.1 z.2.2)

theorem cond_same {A : Type} (b : Bool) (a : A) : cond b a a = a := by
  first
    | exact Bool.cond_self b a
    | exact @Bool.rec (fun c => cond c a a = a) rfl rfl b
    | simp

theorem design_solvable {H A Q : Type} [Nonempty Q] (ok : H → A → Bool)
    (ask : Q → H → Bool) (sol : ∀ h, ∃ a, ok h a = true) :
    ∀ h, ∃ z : Q × (A × A), bitOk ok ask h z = true := by
  intro h
  obtain ⟨a, ha⟩ := sol h
  have inhabited : Nonempty Q := inferInstance
  obtain ⟨q0⟩ := inhabited
  have e : ok h (cond (ask q0 h) a a) = true := by
    rw [cond_same (ask q0 h) a]
    exact ha
  exact ⟨(q0, (a, a)), e⟩

/-- The paid branch with a library of noiseless binary questions. Its actions are plans, so
    unpaidSet (design E ask) is the set of paid success vectors. The free observation is
    retained, and the original paid observation of E is not used. -/
def design {H W O Z A Q : Type} [Fintype W] [Nonempty Q] (E : Experiment H W O Z A)
    (ask : Q → H → Bool) : Experiment H W O Z (Q × (A × A)) :=
  Experiment.mk E.weight E.weight_nonneg E.weight_total E.free E.paid (bitOk E.ok ask)
    (design_solvable E.ok ask E.solvable)

theorem part_nonneg (c : Prop) [Decidable c] {p : ℝ} (p0 : 0 ≤ p) :
    0 ≤ (if c then p else 0) :=
  Or.elim (Classical.em c) (fun e => le_of_le_of_eq p0 (if_pos e).symm)
    (fun e => le_of_le_of_eq (le_refl 0) (if_neg e).symm)

theorem keep_left (c : Prop) [Decidable c] (a b : ℝ) :
    (if c then a * b else 0) = a * (if c then b else 0) := by
  refine Or.elim (Classical.em c) ?_ ?_
  · intro e
    rw [if_pos e, if_pos e]
  · intro e
    rw [if_neg e, if_neg e, mul_zero]

theorem keep_right (c : Prop) [Decidable c] (a b : ℝ) :
    (if c then a * b else 0) = (if c then a else 0) * b := by
  refine Or.elim (Classical.em c) ?_ ?_
  · intro e
    rw [if_pos e, if_pos e]
  · intro e
    rw [if_neg e, if_neg e, zero_mul]

theorem point_mass {Q : Type} [Fintype Q] (q0 : Q) :
    ∃ w : Q → ℝ, (∀ q, 0 ≤ w q) ∧ ∑ q, w q = 1 ∧
      ∀ F : Q → ℝ, ∑ q, w q * F q = F q0 := by
  have dec : DecidableEq Q := fun a b => Classical.propDecidable (a = b)
  refine ⟨sure q0, (sure_rule q0).1, (sure_rule q0).2, ?_⟩
  intro F
  have a : ∀ q ∈ (Finset.univ : Finset Q), q ≠ q0 → sure q0 q * F q = 0 := by
    intro q _ n
    have z : sure q0 q = 0 := if_neg n
    rw [z, zero_mul]
  have b : Not (q0 ∈ (Finset.univ : Finset Q)) → sure q0 q0 * F q0 = 0 :=
    fun n => absurd (Finset.mem_univ q0) n
  have c : ∑ q, sure q0 q * F q = sure q0 q0 * F q0 := Finset.sum_eq_single q0 a b
  rw [c, sure_self, one_mul]

theorem prod_split {I J : Type} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, f (a, b) := by
  first
    | exact Fintype.sum_prod_type f
    | exact Fintype.sum_prod_type
    | rw [← Finset.univ_product_univ, Finset.sum_product]
    | simp [Fintype.sum_prod_type]

theorem pair_sum {I J : Type} [Fintype I] [Fintype J] (p : I → ℝ) (r : J → ℝ) :
    ∑ y : I × J, p y.1 * r y.2 = (∑ a, p a) * (∑ b, r b) := by
  have e : ∑ y : I × J, p y.1 * r y.2 = ∑ a, ∑ b, p a * r b :=
    prod_split (fun y : I × J => p y.1 * r y.2)
  rw [e, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum]

/-- Independent draws for the two values of the bit reproduce the rule used at that value. -/
theorem pair_hit {H A : Type} [Fintype A] (ok : H → A → Bool) (h : H)
    (g : Bool → A → ℝ) (tot : ∀ c, ∑ a, g c a = 1) (b : Bool) :
    ∑ y : A × A, (if ok h (cond b y.1 y.2) then g true y.1 * g false y.2 else 0) =
      hit ok (g b) h := by
  have yes : ∑ y : A × A, (if ok h y.1 then g true y.1 * g false y.2 else 0) =
      hit ok (g true) h := by
    have s1 : ∑ y : A × A, (if ok h y.1 then g true y.1 * g false y.2 else 0) =
        ∑ y : A × A, (if ok h y.1 then g true y.1 else 0) * g false y.2 :=
      Finset.sum_congr rfl
        (fun y _ => keep_right (ok h y.1 = true) (g true y.1) (g false y.2))
    have s2 : ∑ y : A × A, (if ok h y.1 then g true y.1 else 0) * g false y.2 =
        hit ok (g true) h * (∑ a, g false a) :=
      pair_sum (fun a => if ok h a then g true a else 0) (g false)
    rw [s1, s2, tot false, mul_one]
  have no : ∑ y : A × A, (if ok h y.2 then g true y.1 * g false y.2 else 0) =
      hit ok (g false) h := by
    have s1 : ∑ y : A × A, (if ok h y.2 then g true y.1 * g false y.2 else 0) =
        ∑ y : A × A, g true y.1 * (if ok h y.2 then g false y.2 else 0) :=
      Finset.sum_congr rfl
        (fun y _ => keep_left (ok h y.2 = true) (g true y.1) (g false y.2))
    have s2 : ∑ y : A × A, g true y.1 * (if ok h y.2 then g false y.2 else 0) =
        (∑ a, g true a) * hit ok (g false) h :=
      pair_sum (g true) (fun a => if ok h a then g false a else 0)
    rw [s1, s2, tot true, one_mul]
  exact @Bool.rec (fun c => ∑ y : A × A,
    (if ok h (cond c y.1 y.2) then g true y.1 * g false y.2 else 0) = hit ok (g c) h)
    no yes b

theorem plan_hit {H A Q : Type} [Fintype A] [Fintype Q] (ok : H → A → Bool)
    (ask : Q → H → Bool) (q0 : Q) (w : Q → ℝ)
    (ev : ∀ F : Q → ℝ, ∑ q, w q * F q = F q0)
    (g : Bool → A → ℝ) (tot : ∀ c, ∑ a, g c a = 1) (h : H) :
    hit (bitOk ok ask)
      (fun z : Q × (A × A) => w z.1 * (g true z.2.1 * g false z.2.2)) h =
      hit ok (g (ask q0 h)) h := by
  have e0 : hit (bitOk ok ask)
      (fun z : Q × (A × A) => w z.1 * (g true z.2.1 * g false z.2.2)) h =
      ∑ z : Q × (A × A), (if ok h (cond (ask z.1 h) z.2.1 z.2.2) then
        w z.1 * (g true z.2.1 * g false z.2.2) else 0) := rfl
  have e1 : ∑ z : Q × (A × A), (if ok h (cond (ask z.1 h) z.2.1 z.2.2) then
        w z.1 * (g true z.2.1 * g false z.2.2) else 0) =
      ∑ q : Q, ∑ y : A × A, (if ok h (cond (ask q h) y.1 y.2) then
        w q * (g true y.1 * g false y.2) else 0) :=
    prod_split (fun z : Q × (A × A) => if ok h (cond (ask z.1 h) z.2.1 z.2.2) then
        w z.1 * (g true z.2.1 * g false z.2.2) else 0)
  have e2 : ∀ q : Q, ∑ y : A × A, (if ok h (cond (ask q h) y.1 y.2) then
        w q * (g true y.1 * g false y.2) else 0) = w q * hit ok (g (ask q h)) h := by
    intro q
    rw [← pair_hit ok h g tot (ask q h), Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    exact keep_left (ok h (cond (ask q h) y.1 y.2) = true) (w q)
      (g true y.1 * g false y.2)
  have e3 : ∑ q : Q, ∑ y : A × A, (if ok h (cond (ask q h) y.1 y.2) then
        w q * (g true y.1 * g false y.2) else 0) =
      ∑ q : Q, w q * hit ok (g (ask q h)) h :=
    Finset.sum_congr rfl (fun q _ => e2 q)
  exact ((e0.trans e1).trans e3).trans (ev (fun q => hit ok (g (ask q h)) h))

theorem plan_total {Q A : Type} [Fintype Q] [Fintype A] (w : Q → ℝ) (p r : A → ℝ)
    (w1 : ∑ q, w q = 1) (p1 : ∑ a, p a = 1) (r1 : ∑ a, r a = 1) :
    ∑ z : Q × (A × A), w z.1 * (p z.2.1 * r z.2.2) = 1 := by
  have a : ∑ z : Q × (A × A), w z.1 * (p z.2.1 * r z.2.2) =
      (∑ q, w q) * (∑ y : A × A, p y.1 * r y.2) :=
    pair_sum w (fun y : A × A => p y.1 * r y.2)
  rw [a, pair_sum p r, w1, p1, r1, one_mul, one_mul]

noncomputable def planRule {O A Q : Type} (w : Q → ℝ) (g : O × Bool → A → ℝ) (o : O)
    (z : Q × (A × A)) : ℝ :=
  w z.1 * (g (o, true) z.2.1 * g (o, false) z.2.2)

/-- A library containing the fixed paid bit reaches every success vector of that bit. -/
theorem bit_covers {H W O A Q : Type} [Fintype W] [Fintype A] [Fintype Q] [Nonempty Q]
    (E : Experiment H W O Bool A) (ask : Q → H → Bool) (q0 : Q)
    (agree : ∀ h k, E.paid h k = ask q0 h) (v : H → ℝ) (hv : v ∈ paidSet E) :
    v ∈ unpaidSet (design E ask) := by
  obtain ⟨g, hg, eg⟩ := hv
  obtain ⟨w, w0, w1, ev⟩ := point_mass q0
  refine ⟨planRule w g, ⟨?_, ?_⟩, ?_⟩
  · intro o z
    exact mul_nonneg (w0 z.1)
      (mul_nonneg (hg.1 (o, true) z.2.1) (hg.1 (o, false) z.2.2))
  · intro o
    exact plan_total w (g (o, true)) (g (o, false)) w1 (hg.2 (o, true)) (hg.2 (o, false))
  · intro h
    have e : ∀ k : W, hit (bitOk E.ok ask) (planRule w g (E.free h k)) h =
        hit E.ok (g (E.free h k, E.paid h k)) h := by
      intro k
      have p := plan_hit E.ok ask q0 w ev (fun c => g (E.free h k, c))
        (fun c => hg.2 (E.free h k, c)) h
      rw [agree h k]
      exact p
    have s : bought E g h = unpaid (design E ask) (planRule w g) h :=
      Finset.sum_congr rfl
        (fun k _ => congrArg (fun c : ℝ => E.weight h k * c) (e k).symm)
    exact (eg h).trans s

theorem pick_bound {H A : Type} (ok : H → A → Bool) (h : H) (a a' : A) {p : ℝ}
    (p0 : 0 ≤ p) (b : Bool) :
    (if ok h (cond b a a') then p else 0) ≤
      (if ok h a then p else 0) + (if ok h a' then p else 0) :=
  bool_split (fun c => if ok h (cond c a a') then p else 0)
    (fun c => part_nonneg (ok h (cond c a a') = true) p0) b

theorem name_once {M : ℕ} (a : Label M) {p : ℝ} (p0 : 0 ≤ p) :
    ∑ i : Fin M × Bool, (if same M (true, i) a then p else 0) ≤ p := by
  have each : ∀ i : Fin M × Bool, (if same M (true, i) a then p else 0) ≤
      (if i = a.2 then p else 0) := by
    intro i
    refine Or.elim (Classical.em (same M (true, i) a = true)) ?_ ?_
    · intro e
      have k : a = (true, i) := by
        first
          | exact of_decide_eq_true e
          | simpa [same] using e
      have k2 : i = a.2 := (congrArg Prod.snd k).symm
      exact le_of_eq ((if_pos e).trans (if_pos k2).symm)
    · intro e
      exact le_of_eq_of_le (if_neg e) (part_nonneg (i = a.2) p0)
  exact le_trans (Finset.sum_le_sum (fun i _ => each i)) (le_of_eq (ite_sum a.2 p))

/-- Mass of plan z that can name A_i through either value of its bit. -/
noncomputable def named {M : ℕ} {Q : Type} (d : Q × (Label M × Label M) → ℝ)
    (i : Fin M × Bool) (z : Q × (Label M × Label M)) : ℝ :=
  (if same M (true, i) z.2.1 then d z else 0) + (if same M (true, i) z.2.2 then d z else 0)

/-- At one free observation a noiseless bit names at most two actions. The correct mass
    summed over the A labels is at most two for every lottery over questions and decoders. -/
theorem bit_names_two {M : ℕ} {Q : Type} [Fintype Q] (ask : Q → Label M → Bool)
    (d : Q × (Label M × Label M) → ℝ) (d0 : ∀ z, 0 ≤ d z) (total : ∑ z, d z = 1) :
    ∑ i : Fin M × Bool, hit (bitOk (same M) ask) d (true, i) ≤ 2 := by
  have each : ∀ i : Fin M × Bool,
      hit (bitOk (same M) ask) d (true, i) ≤ ∑ z, named d i z := by
    intro i
    have e : hit (bitOk (same M) ask) d (true, i) = ∑ z : Q × (Label M × Label M),
        (if same M (true, i) (cond (ask z.1 (true, i)) z.2.1 z.2.2) then d z else 0) := rfl
    rw [e]
    refine Finset.sum_le_sum ?_
    intro z _
    exact pick_bound (same M) (true, i) z.2.1 z.2.2 (d0 z) (ask z.1 (true, i))
  have inner : ∀ z : Q × (Label M × Label M),
      ∑ i : Fin M × Bool, named d i z ≤ 2 * d z := by
    intro z
    have e : ∑ i : Fin M × Bool, named d i z =
        (∑ i : Fin M × Bool, (if same M (true, i) z.2.1 then d z else 0)) +
          (∑ i : Fin M × Bool, (if same M (true, i) z.2.2 then d z else 0)) := by
      first
        | exact Finset.sum_add_distrib
        | exact Finset.sum_add_distrib _ _
        | simp only [named, Finset.sum_add_distrib]
    have a := name_once z.2.1 (d0 z)
    have b := name_once z.2.2 (d0 z)
    rw [e]
    linarith
  have s1 : ∑ i : Fin M × Bool, hit (bitOk (same M) ask) d (true, i) ≤
      ∑ i : Fin M × Bool, ∑ z, named d i z := Finset.sum_le_sum (fun i _ => each i)
  have s2 : ∑ i : Fin M × Bool, ∑ z, named d i z =
      ∑ z, ∑ i : Fin M × Bool, named d i z := by
    first
      | exact Finset.sum_comm
      | rw [Finset.sum_comm]
  have s3 : ∑ z, ∑ i : Fin M × Bool, named d i z ≤ ∑ z, 2 * d z :=
    Finset.sum_le_sum (fun z _ => inner z)
  have s4 : ∑ z, 2 * d z = 2 := by
    rw [← Finset.mul_sum, total, mul_one]
  exact le_trans s1 (le_trans (le_of_eq s2) (le_trans s3 (le_of_eq s4)))

/-- Counting bound for the sharp family under any library of noiseless questions. The null
    term is 2 * (1 - t), against 1 - t for the fixed group bit. -/
theorem design_cap (M : ℕ) {t h β : ℝ} (hp : Admissible t h β) {Q : Type} [Fintype Q]
    [Nonempty Q] (ask : Q → Label M → Bool) (v : Label M → ℝ)
    (hv : v ∈ unpaidSet (design (tight M t h β hp) ask)) :
    (∑ i : Fin M × Bool, v (true, i)) ≤ 2 * (1 - t) + 2 * (M : ℝ) * t := by
  obtain ⟨g, hg, eg⟩ := hv
  have conj : 0 ≤ h ∧ h ≤ t ∧ t ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 := hp
  obtain ⟨p0, p1, p2, p3, p4⟩ := conj
  have each : ∀ i : Fin M × Bool, v (true, i) ≤
      (1 - t) * hit (bitOk (same M) ask) (g none) (true, i) + t := by
    intro i
    have e0 : unpaid (design (tight M t h β hp) ask) g (true, i) =
        ∑ k : Option Bool, tightWt t h β (true, i) k *
          hit (bitOk (same M) ask) (g (tightObs (true, i) k)) (true, i) := rfl
    have e : v (true, i) = (1 - t) * hit (bitOk (same M) ask) (g none) (true, i) +
        (h * hit (bitOk (same M) ask) (g (some (none, i))) (true, i) +
          (t - h) * hit (bitOk (same M) ask) (g (some (some true, i))) (true, i)) :=
      ((eg (true, i)).trans e0).trans ((sum_three _).trans (by
        first
          | rfl
          | simp [tightWt, tightObs]))
    have a := hit_le_one (bitOk (same M) ask) (g (some (none, i))) (true, i)
      (hg.1 (some (none, i))) (hg.2 (some (none, i)))
    have b := hit_le_one (bitOk (same M) ask) (g (some (some true, i))) (true, i)
      (hg.1 (some (some true, i))) (hg.2 (some (some true, i)))
    have a2 := mul_le_mul_of_nonneg_left a p0
    have b2 := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr p1)
    linarith
  have total : ∑ i : Fin M × Bool, v (true, i) ≤
      ∑ i : Fin M × Bool, ((1 - t) * hit (bitOk (same M) ask) (g none) (true, i) + t) :=
    Finset.sum_le_sum (fun i _ => each i)
  have parts : ∑ i : Fin M × Bool,
      ((1 - t) * hit (bitOk (same M) ask) (g none) (true, i) + t) =
      (1 - t) * (∑ i : Fin M × Bool, hit (bitOk (same M) ask) (g none) (true, i)) +
        2 * (M : ℝ) * t := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, const_sum M t]
  have two := bit_names_two ask (g none) (hg.1 none) (hg.2 none)
  have m := mul_le_mul_of_nonneg_left two (sub_nonneg.mpr p2)
  linarith

theorem design_algebra {m t h β r a b c : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (h0 : 0 ≤ h)
    (t1 : t ≤ 1) (b1 : β ≤ 1)
    (hA : (1 - β) * a + h * b ≤ (1 - β) * (1 - t) + m * ((1 - β) * t + h * β))
    (hB : m * (β + h) ≤ b) (hC : m * t ≤ (1 - r) * a + r * c)
    (hD : c ≤ 2 * (1 - t) + m * t) :
    m * (h * h) - (1 - β) * (2 * (1 - t)) ≤ r * (m * (h * h)) := by
  have R0 : 0 ≤ 1 - r := by linarith
  have B0 : 0 ≤ 1 - β := by linarith
  have T0 : 0 ≤ 1 - t := by linarith
  have n1 := mul_le_mul_of_nonneg_left hC B0
  have n2 := mul_le_mul_of_nonneg_left hA R0
  have n3 := mul_le_mul_of_nonneg_left hB (mul_nonneg R0 h0)
  have n4 := mul_le_mul_of_nonneg_left hD (mul_nonneg r0 B0)
  have n5 := mul_nonneg R0 (mul_nonneg B0 T0)
  linarith

/-- Every floor-respecting rate r satisfies (1 - r) * N * h^2 ≤ 2 * (1 - β) * (1 - t) for
    any paid set obeying the doubled counting bound. -/
theorem tight_design_slack (M : ℕ) {t h β η x y r : ℝ} (hp : Admissible t h β)
    (V : Set (Label M → ℝ))
    (cap : ∀ v : Label M → ℝ, v ∈ V →
      (∑ i : Fin M × Bool, v (true, i)) ≤ 2 * (1 - t) + 2 * (M : ℝ) * t)
    (reach : β + h ≤ x - η)
    (hr : r ∈ slackRates (unpaidSet (tight M t h β hp)) V x y t η) :
    2 * (M : ℝ) * (h * h) - (1 - β) * (2 * (1 - t)) ≤ r * (2 * (M : ℝ) * (h * h)) := by
  obtain ⟨r0, r1, u, hu, v, hv, fu, fv, hc⟩ := hr
  have conj : 0 ≤ h ∧ h ≤ t ∧ t ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 := hp
  obtain ⟨p0, p1, p2, p3, p4⟩ := conj
  have hA := tight_unpaid_budget M t h β hp u hu
  have hB : 2 * (M : ℝ) * (β + h) ≤ ∑ i : Fin M × Bool, u (false, i) :=
    sum_floor M (β + h) (fun i => u (false, i)) (fun i => le_trans reach (fu (false, i)))
  have hC : 2 * (M : ℝ) * t ≤ (1 - r) * (∑ i : Fin M × Bool, u (true, i)) +
      r * (∑ i : Fin M × Bool, v (true, i)) :=
    sum_constraint M t r (fun i => u (true, i)) (fun i => v (true, i))
      (fun i => hc (true, i))
  exact design_algebra r0 r1 p0 p2 p4 hA hB hC (cap v hv)

/-- Both purchase minima are attained for any two compact success sets. -/
theorem compact_rates {H : Type} {U V : Set (H → ℝ)} (cU : IsCompact U) (cV : IsCompact V)
    {x y t η : ℝ} (hη : 0 ≤ η) (hx : x ∈ levels U) (hy : y ∈ levels V) (hty : t ≤ y) :
    (∃ j : ℝ, IsLeast (jointRates U V t) j) ∧
      ∃ s : ℝ, IsLeast (slackRates U V x y t η) s := by
  obtain ⟨u, hu, xu⟩ := hx
  obtain ⟨v, hv, yv⟩ := hy
  have full : ∀ h, t ≤ (1 - (1 : ℝ)) * u h + 1 * v h := by
    intro h
    have a := yv h
    linarith
  have fu : ∀ h, x - η ≤ u h := by
    intro h
    have a := xu h
    linarith
  have fv : ∀ h, y - η ≤ v h := by
    intro h
    have a := yv h
    linarith
  constructor
  · exact least_exists (joint_compact cU cV t)
      ⟨1, zero_le_one, le_refl 1, u, hu, v, hv, full⟩
  · exact least_exists (slack_compact cU cV x y t η)
      ⟨1, zero_le_one, le_refl 1, u, hu, v, hv, fu, fv, full⟩

theorem joint_positive {H : Type} {U V : Set (H → ℝ)} {x t j : ℝ}
    (hx : IsGreatest (levels U) x) (hxt : x < t) (hj : j ∈ jointRates U V t) : 0 < j := by
  obtain ⟨q0, q1, u, hu, v, hv, hq⟩ := hj
  refine lt_of_le_of_ne q0 ?_
  intro z
  have top : t ∈ levels U := by
    refine ⟨u, hu, ?_⟩
    intro h
    have a := hq h
    have e : (1 - j) * u h + j * v h = u h := by
      rw [← z, sub_zero, one_mul, zero_mul, add_zero]
    linarith
  have low : t ≤ x := hx.2 top
  linarith

/-- The number ρ is the penalty s / j for unpaid set U and paid set V at target t with
    branch slack η. Both optima and both purchase minima are attained. -/
def Penalty {H : Type} (U V : Set (H → ℝ)) (t η ρ : ℝ) : Prop :=
  ∃ x y j s : ℝ, IsGreatest (levels U) x ∧ IsGreatest (levels V) y ∧ x < t ∧ t ≤ y ∧
    IsLeast (jointRates U V t) j ∧ IsLeast (slackRates U V x y t η) s ∧ ρ = s / j

/-- Universal and fixed-target upper bounds for abstract success sets. -/
theorem pair_bound {H : Type} [Nonempty H] {U V : Set (H → ℝ)}
    (hU : ∀ u : H → ℝ, u ∈ U → ∀ h, 0 ≤ u h)
    (hV : ∀ v : H → ℝ, v ∈ V → ∀ h, 0 ≤ v h ∧ v h ≤ 1)
    (mix : ∀ v : H → ℝ, v ∈ V → ∀ v' : H → ℝ, v' ∈ V → ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      (fun h => (1 - b) * v h + b * v' h) ∈ V)
    {t η ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hP : Penalty U V t η ρ) :
    ρ ≤ 1 / η ∧ (η < t → t < 1 → ρ ≤ max t (1 - t + η) / η) := by
  obtain ⟨x, y, j, s, hx, hy, hxt, hty, hj, hs, rfl⟩ := hP
  have j0 : 0 < j := joint_positive hx hxt hj.1
  constructor
  · obtain ⟨r, hr, _, b⟩ := transfer U V hU hV mix hη hx.1 hy.1 hxt hty hj.1
    have a : s * η ≤ r * η := mul_le_mul_of_nonneg_right (hs.2 hr) hη.le
    have b1 := b hη1
    exact ratio_bound j0 hη (by linarith)
  · intro hηt ht1
    have y1 : y ≤ 1 := by
      have inhabited : Nonempty H := inferInstance
      obtain ⟨h0⟩ := inhabited
      obtain ⟨v, hv, yv⟩ := hy.1
      exact le_trans (yv h0) (hV v hv h0).2
    have t0 : 0 ≤ t := by linarith
    have m0 : 0 ≤ max t (1 - t + η) := le_trans t0 (le_max_left _ _)
    have gap : 0 < y - η := by linarith
    have env := envelope hη hηt hty y1 (le_max_left t (1 - t + η))
      (le_max_right t (1 - t + η))
    have cost : Not (∀ u : H → ℝ, u ∈ U → ∀ h, x - η ≤ u h) →
        η ≤ j * (1 - t + η) → η ≤ j * max t (1 - t + η) := fun _ big =>
      le_trans big (mul_le_mul_of_nonneg_left (le_max_right t (1 - t + η)) j0.le)
    obtain ⟨r, hr, b⟩ :=
      target_transfer U V hV mix hη gap ht1 m0 env cost hx.1 hy.1 hxt hty hj.1
    have a : s * η ≤ r * η := mul_le_mul_of_nonneg_right (hs.2 hr) hη.le
    exact ratio_bound j0 hη (le_trans a b)

/-- Upper bounds for any library of noiseless questions, including a freely designed bit. -/
theorem library_bound {H W O Z A Q : Type} [Fintype W] [Fintype A] [Fintype Q]
    [Nonempty H] [Nonempty Q] (E : Experiment H W O Z A) (ask : Q → H → Bool)
    {t η ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hP : Penalty (unpaidSet E) (unpaidSet (design E ask)) t η ρ) :
    ρ ≤ 1 / η ∧ (η < t → t < 1 → ρ ≤ max t (1 - t + η) / η) :=
  pair_bound (U := unpaidSet E) (V := unpaidSet (design E ask))
    (fun u hu h => (unpaid_bounds E u hu h).1)
    (fun v hv h => unpaid_bounds (design E ask) v hv h)
    (fun v hv v' hv' b b0 b1 => unpaid_mix (design E ask) v v' hv hv' b b0 b1)
    hη hη1 hP

/-- End-to-end law for a library of noiseless questions, with everything attained. -/
theorem library_slack_law {H W O Z A Q : Type} [Fintype W] [Fintype A] [Fintype Q]
    [Nonempty H] [Nonempty Q] (E : Experiment H W O Z A) (ask : Q → H → Bool) :
    ∃ x y : ℝ, IsGreatest (levels (unpaidSet E)) x ∧
      IsGreatest (levels (unpaidSet (design E ask))) y ∧
      ∀ t η : ℝ, 0 < η → η ≤ 1 → x < t → t ≤ y →
        ∃ ρ : ℝ, Penalty (unpaidSet E) (unpaidSet (design E ask)) t η ρ ∧
          ρ ≤ 1 / η ∧ (η < t → t < 1 → ρ ≤ max t (1 - t + η) / η) := by
  obtain ⟨x, hx⟩ := (optima_attained E).1
  obtain ⟨y, hy⟩ := (optima_attained (design E ask)).1
  have cU : IsCompact (unpaidSet E) := image_compact E.weight E.ok E.free
  have cV : IsCompact (unpaidSet (design E ask)) :=
    image_compact (design E ask).weight (design E ask).ok (design E ask).free
  refine ⟨x, y, hx, hy, ?_⟩
  intro t η hη hη1 hxt hty
  obtain ⟨⟨j, hj⟩, s, hs⟩ := compact_rates cU cV hη.le hx.1 hy.1 hty
  have hP : Penalty (unpaidSet E) (unpaidSet (design E ask)) t η (s / j) :=
    ⟨x, y, j, s, hx, hy, hxt, hty, hj, hs, rfl⟩
  exact ⟨s / j, hP, library_bound E ask hη hη1 hP⟩

/-- Parameters for the doubled counting bound. The shared mass h is chosen first and the
    size M second, with α standing for 1 / (2 * M). -/
theorem design_parameters {t η K : ℝ} (hη : 0 ≤ η) (hηt : η < t) (ht1 : t < 1)
    (hK : 0 ≤ K) (gain : K * η < 1 - t + η) :
    ∃ (g h α : ℝ) (M : ℕ), 2 * g = 1 - t + η - K * η ∧ 0 < g ∧ 0 < h ∧
      4 * h ≤ t - η ∧ 2 * (K * h) ≤ g ∧ 0 < α ∧ 0 < M ∧ 2 * (M : ℝ) * α = 1 ∧
      α < h * h ∧ 1 < (M : ℝ) * (h * h * g) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, 2 * g = 1 - t + η - K * η :=
    ⟨(1 - t + η - K * η) / 2, by linarith⟩
  have g0 : 0 < g := by linarith
  have Kn : 0 ≤ K * η := mul_nonneg hK hη
  have g1 : g ≤ 1 := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (t - η) g := ⟨_, rfl⟩
  have m0 : 0 < m := by
    rw [hm]
    exact lt_min (by linarith) g0
  have m1 : m ≤ t - η := by
    rw [hm]
    exact min_le_left _ _
  have m2 : m ≤ g := by
    rw [hm]
    exact min_le_right _ _
  have d0 : 0 < 4 * (K + 1) := by linarith
  obtain ⟨h, hh⟩ := exists_quotient m (4 * (K + 1)) d0.ne'
  have h0 : 0 < h := positive_factor d0 (lt_of_lt_of_eq m0 hh.symm)
  have Kh : 0 ≤ K * h := mul_nonneg hK h0.le
  have h4 : 4 * h ≤ t - η := by linarith
  have h5 : 2 * (K * h) ≤ g := by linarith
  have hh0 : 0 < h * h := mul_pos h0 h0
  have c0 : 0 < h * h * g := mul_pos hh0 g0
  obtain ⟨r, hr⟩ := exists_quotient 1 (h * h * g) c0.ne'
  obtain ⟨M, hM⟩ := exists_nat_gt r
  have r0 : 0 < r := positive_factor c0 (by linarith)
  have M0 : (0 : ℝ) < (M : ℝ) := lt_trans r0 hM
  have big : 1 < (M : ℝ) * (h * h * g) := by
    have a := mul_lt_mul_of_pos_right hM c0
    linarith
  have two : 0 < 2 * (M : ℝ) := by linarith
  obtain ⟨α, hα⟩ := exists_quotient 1 (2 * (M : ℝ)) two.ne'
  have a0 : 0 < α := positive_factor two (by linarith)
  have total : 2 * (M : ℝ) * α = 1 := (mul_comm (2 * (M : ℝ)) α).trans hα
  have a1 : α < h * h := by
    have b : h * h * g ≤ h * h * 1 := mul_le_mul_of_nonneg_left g1 hh0.le
    have c : (M : ℝ) * (h * h * g) ≤ (M : ℝ) * (h * h * 1) :=
      mul_le_mul_of_nonneg_left b M0.le
    exact cancel_lt two (by linarith)
  have Mn : 0 < M := by
    first
      | exact Nat.cast_pos.mp M0
      | exact Nat.pos_of_ne_zero (fun z => absurd M0 (by simp [z]))
  exact ⟨g, h, α, M, hg, g0, h0, h4, h5, a0, Mn, total, a1, big⟩

/-- One finite experiment exceeds K for every compact paid set that contains the fixed group
    bit and obeys the doubled counting bound. -/
theorem tight_design_lower {t η K : ℝ} (hη : 0 ≤ η) (hηt : η < t) (ht1 : t < 1)
    (hK : 0 ≤ K) (gain : K * η < 1 - t + η) :
    ∃ (M : ℕ) (h β : ℝ) (hp : Admissible t h β), 0 < M ∧
      ∀ V : Set (Label M → ℝ),
        (∀ v : Label M → ℝ, v ∈ paidSet (tight M t h β hp) → v ∈ V) →
        IsCompact V → (∃ y : ℝ, IsGreatest (levels V) y) →
        (∀ v : Label M → ℝ, v ∈ V →
          (∑ i : Fin M × Bool, v (true, i)) ≤ 2 * (1 - t) + 2 * (M : ℝ) * t) →
        ∃ ρ : ℝ, Penalty (unpaidSet (tight M t h β hp)) V t η ρ ∧ K < ρ := by
  obtain ⟨g, h, α, M, hg, g0, h0, h4, h5, a0, Mn, total, a1, big⟩ :=
    design_parameters hη hηt ht1 hK gain
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = t - η - 2 * h := ⟨_, rfl⟩
  have b0 : 0 ≤ β := by linarith
  have b1 : β < 1 := by linarith
  have D0 : 0 < 1 - β := by linarith
  have bt : β ≤ t := by linarith
  have room : β + h ≤ t := by linarith
  have hp : Admissible t h β := ⟨h0.le, by linarith, ht1.le, b0, b1.le⟩
  refine ⟨M, h, β, hp, Mn, ?_⟩
  intro V incl cV optV cap
  obtain ⟨y, hy⟩ := optV
  have hh0 : 0 < h * h := mul_pos h0 h0
  have T0 : 0 ≤ 1 - t := by linarith
  have P1 : (1 - β) * (1 - t) ≤ 1 := by
    have n := mul_nonneg b0 T0
    linarith
  have Pa : (1 - β) * (1 - t) * α ≤ 1 * α := mul_le_mul_of_nonneg_right P1 a0.le
  have small : (1 - β) * (1 - t) * α < h * (t - β) := by
    have e : h * β = h * (t - η - 2 * h) := by rw [hβ]
    have f : 0 ≤ h * η := mul_nonneg h0.le hη
    linarith
  obtain ⟨x, hx, x0, x1⟩ := tight_unpaid_optimum M hp h0 b1 room a0.le total small
  have h1 : h ≤ 1 := by linarith
  have hh1 : h * h ≤ 1 * 1 := mul_le_mul h1 h1 h0.le zero_le_one
  have a2 : α ≤ 1 := by linarith
  have hyp := tight_paid_optimum M hp a0.le a2 total
  have hty : t ≤ y := by
    obtain ⟨v, hv, yv⟩ := hyp.1
    have mem : t ∈ levels V := by
      refine ⟨v, incl v hv, ?_⟩
      intro i
      have a := yv i
      have n := mul_nonneg T0 a0.le
      linarith
    exact hy.2 mem
  have cU : IsCompact (unpaidSet (tight M t h β hp)) :=
    image_compact (tight M t h β hp).weight (tight M t h β hp).ok (tight M t h β hp).free
  obtain ⟨⟨j, hj⟩, s, hs⟩ := compact_rates cU cV hη hx.1 hy.1 hty
  have jpos : 0 < j := joint_positive hx x1 hj.1
  have reach : β + h ≤ x - η := by linarith
  have sl := tight_design_slack M hp V cap reach hs.1
  obtain ⟨q, hq⟩ := exists_quotient (t - β) (1 - β) D0.ne'
  have jq : j ≤ q := by
    have jm := tight_joint_rate M hp b1 bt a0.le total hq
    obtain ⟨q0, q1, u, hu, v, hv, hc⟩ := jm
    have mem : q ∈ jointRates (unpaidSet (tight M t h β hp)) V t :=
      ⟨q0, q1, u, hu, v, incl v hv, hc⟩
    exact hj.2 mem
  have upper : j * (1 - β) ≤ t - β := by
    have a := mul_le_mul_of_nonneg_right jq D0.le
    linarith
  have two : 0 < 2 * (M : ℝ) := positive_factor a0 (by linarith)
  have Qpos : 0 < 2 * (M : ℝ) * (h * h) := mul_pos two hh0
  have margin : g ≤ (1 - β) - K * (t - β) := by
    have e : K * β = K * (t - η - 2 * h) := by rw [hβ]
    linarith
  have size : (1 - β) * ((1 - β) * (2 * (1 - t))) < 2 * (M : ℝ) * (h * h) * g := by
    have P2 := mul_le_mul_of_nonneg_left P1 D0.le
    linarith
  refine ⟨s / j, ⟨x, y, j, s, hx, hy, x1, hty, hj, hs, rfl⟩, ?_⟩
  exact ratio_compare jpos hK Qpos D0 sl upper margin size

/-- The witness defeats every library of noiseless questions that contains the group bit. -/
theorem library_lower {t η K : ℝ} (hη : 0 ≤ η) (hηt : η < t) (ht1 : t < 1)
    (hK : 0 ≤ K) (gain : K * η < 1 - t + η) :
    ∃ (M : ℕ) (h β : ℝ) (hp : Admissible t h β), 0 < M ∧
      ∀ (Q : Type) [Fintype Q] [Nonempty Q] (ask : Q → Label M → Bool) (q0 : Q),
        (∀ s : Label M, ask q0 s = s.1) →
        ∃ ρ : ℝ, Penalty (unpaidSet (tight M t h β hp))
          (unpaidSet (design (tight M t h β hp) ask)) t η ρ ∧ K < ρ := by
  obtain ⟨M, h, β, hp, Mn, all⟩ := tight_design_lower hη hηt ht1 hK gain
  have inhabited : Nonempty (Label M) := ⟨(true, (⟨0, Mn⟩, true))⟩
  refine ⟨M, h, β, hp, Mn, ?_⟩
  intro Q fQ nQ ask q0 agree
  have cV : IsCompact (unpaidSet (design (tight M t h β hp) ask)) :=
    image_compact (design (tight M t h β hp) ask).weight
      (design (tight M t h β hp) ask).ok (design (tight M t h β hp) ask).free
  exact all (unpaidSet (design (tight M t h β hp) ask))
    (fun v hv => bit_covers (tight M t h β hp) ask q0 (fun s _ => (agree s).symm) v hv)
    cV (optima_attained (design (tight M t h β hp) ask)).1
    (fun v hv => design_cap M hp ask v hv)

/-- Penalties of finite experiments whose paid observation is a fixed noiseless bit. -/
def fixedBitRatios (t η : ℝ) : Set ℝ :=
  setOf (fun ρ : ℝ => ∃ (H W O A : Type) (_ : Fintype H) (_ : Fintype W)
    (_ : Fintype O) (_ : Fintype A) (_ : Nonempty H)
    (E : Experiment H W O Bool A) (c : H → Bool),
    (∀ h k, E.paid h k = c h) ∧ Penalty (unpaidSet E) (paidSet E) t η ρ)

/-- Penalties of finite experiments whose paid branch designs any noiseless bit, possibly at
    random and as a function of the free observation. -/
def freeBitRatios (t η : ℝ) : Set ℝ :=
  setOf (fun ρ : ℝ => ∃ (H W O Z A : Type) (_ : Fintype H) (_ : DecidableEq H)
    (_ : Fintype W) (_ : Fintype O) (_ : Fintype A) (_ : Nonempty H)
    (E : Experiment H W O Z A),
    Penalty (unpaidSet E) (unpaidSet (design E (fun c : H → Bool => c))) t η ρ)

theorem fixed_bit_mem {H W O A : Type} [fH : Fintype H] [fW : Fintype W]
    [fO : Fintype O] [fA : Fintype A] [nH : Nonempty H]
    (E : Experiment H W O Bool A) (c : H → Bool) (hc : ∀ h k, E.paid h k = c h)
    {t η ρ : ℝ} (hP : Penalty (unpaidSet E) (paidSet E) t η ρ) :
    ρ ∈ fixedBitRatios t η :=
  ⟨H, W, O, A, fH, fW, fO, fA, nH, E, c, hc, hP⟩

theorem free_bit_mem {H W O Z A : Type} [fH : Fintype H] [dH : DecidableEq H]
    [fW : Fintype W] [fO : Fintype O] [fA : Fintype A] [nH : Nonempty H]
    (E : Experiment H W O Z A) {t η ρ : ℝ}
    (hP : Penalty (unpaidSet E) (unpaidSet (design E (fun c : H → Bool => c))) t η ρ) :
    ρ ∈ freeBitRatios t η :=
  ⟨H, W, O, Z, A, fH, dH, fW, fO, fA, nH, E, hP⟩

theorem fixed_bit_upper {t η ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h : ρ ∈ fixedBitRatios t η) :
    ρ ≤ 1 / η ∧ (η < t → t < 1 → ρ ≤ max t (1 - t + η) / η) := by
  obtain ⟨H, W, O, A, fH, fW, fO, fA, nH, E, c, hc, hP⟩ := h
  exact pair_bound (U := unpaidSet E) (V := paidSet E)
    (fun u hu h => (unpaid_bounds E u hu h).1)
    (fun v hv h => paid_bounds E v hv h)
    (fun v hv v' hv' b b0 b1 => paid_mix E v v' hv hv' b b0 b1) hη hη1 hP

theorem free_bit_upper {t η ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h : ρ ∈ freeBitRatios t η) :
    ρ ≤ 1 / η ∧ (η < t → t < 1 → ρ ≤ max t (1 - t + η) / η) := by
  obtain ⟨H, W, O, Z, A, fH, dH, fW, fO, fA, nH, E, hP⟩ := h
  exact library_bound E (fun c : H → Bool => c) hη hη1 hP

theorem fixed_bit_lower {t η K : ℝ} (hη : 0 ≤ η) (hηt : η < t) (ht1 : t < 1)
    (hK : 0 ≤ K) (gain : K * η < 1 - t + η) :
    ∃ ρ : ℝ, ρ ∈ fixedBitRatios t η ∧ K < ρ := by
  obtain ⟨M, h, β, hp, Mn, all⟩ := tight_design_lower hη hηt ht1 hK gain
  have inhabited : Nonempty (Label M) := ⟨(true, (⟨0, Mn⟩, true))⟩
  have cV : IsCompact (paidSet (tight M t h β hp)) :=
    image_compact (tight M t h β hp).weight (tight M t h β hp).ok
      (fun s k => ((tight M t h β hp).free s k, (tight M t h β hp).paid s k))
  have cap : ∀ v : Label M → ℝ, v ∈ paidSet (tight M t h β hp) →
      (∑ i : Fin M × Bool, v (true, i)) ≤ 2 * (1 - t) + 2 * (M : ℝ) * t := by
    intro v hv
    have a := tight_paid_budget M t h β hp v hv
    linarith
  obtain ⟨ρ, hρ, big⟩ := all (paidSet (tight M t h β hp)) (fun v hv => hv) cV
    (optima_attained (tight M t h β hp)).2 cap
  exact ⟨ρ, fixed_bit_mem (tight M t h β hp) (fun s => s.1) (fun s k => rfl) hρ, big⟩

theorem free_bit_lower {t η K : ℝ} (hη : 0 ≤ η) (hηt : η < t) (ht1 : t < 1)
    (hK : 0 ≤ K) (gain : K * η < 1 - t + η) :
    ∃ ρ : ℝ, ρ ∈ freeBitRatios t η ∧ K < ρ := by
  obtain ⟨M, h, β, hp, Mn, all⟩ := library_lower hη hηt ht1 hK gain
  have inhabited : Nonempty (Label M) := ⟨(true, (⟨0, Mn⟩, true))⟩
  obtain ⟨ρ, hρ, big⟩ := all (Label M → Bool) (fun c : Label M → Bool => c)
    (fun s => s.1) (fun s => rfl)
  exact ⟨ρ, free_bit_mem (tight M t h β hp) hρ, big⟩

/-- Matching bounds turn into exact suprema at fixed targets and over all targets. -/
theorem sharp_supremum {R : ℝ → Set ℝ} {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (up : ∀ t ρ : ℝ, ρ ∈ R t →
      ρ ≤ 1 / η ∧ (η < t → t < 1 → ρ ≤ max t (1 - t + η) / η))
    (low : ∀ t K : ℝ, η < t → t < 1 → 0 ≤ K → K * η < 1 - t + η →
      ∃ ρ : ℝ, ρ ∈ R t ∧ K < ρ) :
    (∀ t : ℝ, η < t → t < 1 → t ≤ 1 - t + η → IsLUB (R t) ((1 - t + η) / η)) ∧
      IsLUB (setOf (fun ρ : ℝ => ∃ t : ℝ, ρ ∈ R t)) (1 / η) := by
  have cap : ∀ c a : ℝ, 0 < a → c < a / η → ∃ K : ℝ, 0 ≤ K ∧ c ≤ K ∧ K * η < a := by
    intro c a a0 lo
    refine ⟨max c 0, le_max_right _ _, le_max_left _ _, ?_⟩
    have k : max c 0 < a / η := max_lt lo (div_pos a0 hη)
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right k hη) (div_back a η hη.ne')
  constructor
  · intro t h1 h2 range
    constructor
    · intro ρ hρ
      have a := (up t ρ hρ).2 h1 h2
      have e : max t (1 - t + η) = 1 - t + η := max_eq_right range
      exact le_of_le_of_eq a (congrArg (fun c : ℝ => c / η) e)
    · intro c hc
      refine not_lt.mp ?_
      intro lo
      obtain ⟨K, K0, Kc, gain⟩ := cap c (1 - t + η) (by linarith) lo
      obtain ⟨ρ, hρ, big⟩ := low t K h1 h2 K0 gain
      have top : ρ ≤ c := hc hρ
      linarith
  · constructor
    · intro ρ w
      obtain ⟨t, hρ⟩ := w
      exact (up t ρ hρ).1
    · intro c hc
      refine not_lt.mp ?_
      intro lo
      obtain ⟨K, K0, Kc, gain⟩ := cap c 1 zero_lt_one lo
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, 2 * δ = min (1 - η) (1 - K * η) :=
        ⟨min (1 - η) (1 - K * η) / 2, by linarith⟩
      have m0 : 0 < min (1 - η) (1 - K * η) := lt_min (by linarith) (by linarith)
      have m1 : min (1 - η) (1 - K * η) ≤ 1 - η := min_le_left _ _
      have m2 : min (1 - η) (1 - K * η) ≤ 1 - K * η := min_le_right _ _
      have d0 : 0 < δ := by linarith
      have above : η < η + δ := by linarith
      have below : η + δ < 1 := by linarith
      have room : K * η < 1 - (η + δ) + η := by linarith
      obtain ⟨ρ, hρ, big⟩ := low (η + δ) K above below K0 room
      have mem : ρ ∈ setOf (fun ρ : ℝ => ∃ t : ℝ, ρ ∈ R t) := ⟨η + δ, hρ⟩
      have top : ρ ≤ c := hc mem
      linarith

/-- Restricting the paid channel to one fixed noiseless bit leaves the penalty (1-t+η)/η on
    η < t ≤ (1+η)/2 and the universal constant 1/η unchanged. -/
theorem fixed_bit_supremum {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    (∀ t : ℝ, η < t → t < 1 → t ≤ 1 - t + η →
      IsLUB (fixedBitRatios t η) ((1 - t + η) / η)) ∧
      IsLUB (setOf (fun ρ : ℝ => ∃ t : ℝ, ρ ∈ fixedBitRatios t η)) (1 / η) :=
  sharp_supremum (R := fun t => fixedBitRatios t η) hη hη1
    (fun _ _ h => fixed_bit_upper hη hη1.le h)
    (fun _ _ h1 h2 hK gain => fixed_bit_lower hη.le h1 h2 hK gain)

/-- The same suprema hold when the paid branch may design its noiseless bit freely. -/
theorem free_bit_supremum {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    (∀ t : ℝ, η < t → t < 1 → t ≤ 1 - t + η →
      IsLUB (freeBitRatios t η) ((1 - t + η) / η)) ∧
      IsLUB (setOf (fun ρ : ℝ => ∃ t : ℝ, ρ ∈ freeBitRatios t η)) (1 / η) :=
  sharp_supremum (R := fun t => freeBitRatios t η) hη hη1
    (fun _ _ h => free_bit_upper hη hη1.le h)
    (fun _ _ h1 h2 hK gain => free_bit_lower hη.le h1 h2 hK gain)

/-! The smaller recorded example: N = 20 indices, e = 1/10, t = 1/2 and zero slack. -/

theorem both_groups {M : ℕ} {P : Label M → Prop} (hA : ∀ i, P (true, i))
    (hB : ∀ i, P (false, i)) : ∀ s, P s := by
  intro s
  obtain ⟨c, i⟩ := s
  exact @Bool.rec (fun b => P (b, i)) (hB i) (hA i) c

theorem small_free (M : ℕ) (hM : (M : ℝ) = 10) (h0 : (0 : ℝ) ≤ 1 / 10)
    (h1 : (1 / 10 : ℝ) ≤ 1 / 2) (w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    ∃ u : Label M → ℝ, u ∈ unpaidSet (witness M (1 / 10) h0 h1) ∧
      (∀ i : Fin M × Bool, u (true, i) = 1 / 40 + 1 / 2 * w) ∧
      (∀ i : Fin M × Bool, u (false, i) = 9 / 10 - 1 / 2 * w) := by
  have rule : IsRule (freeRule M w (1 / 20)) :=
    freeRule_isRule M w (1 / 20) w0 w1 (by linarith) (by linarith)
  refine ⟨unpaid (witness M (1 / 10) h0 h1) (freeRule M w (1 / 20)),
    ⟨freeRule M w (1 / 20), rule, fun h => rfl⟩, ?_, ?_⟩
  · intro i
    exact (freeRule_A M (1 / 10) h0 h1 w (1 / 20) i).trans (by linarith)
  · intro i
    exact (freeRule_B M (1 / 10) h0 h1 w (1 / 20) i).trans (by linarith)

theorem small_paid (M : ℕ) (hM : (M : ℝ) = 10) (h0 : (0 : ℝ) ≤ 1 / 10)
    (h1 : (1 / 10 : ℝ) ≤ 1 / 2) :
    ∃ v : Label M → ℝ, v ∈ paidSet (witness M (1 / 10) h0 h1) ∧
      (∀ i : Fin M × Bool, v (true, i) = 11 / 20) ∧
      (∀ i : Fin M × Bool, v (false, i) = 9 / 10) := by
  have rule : IsRule (paidRule M (1 / 10)) :=
    paidRule_isRule M (1 / 10) (by linarith) (by linarith)
  refine ⟨bought (witness M (1 / 10) h0 h1) (paidRule M (1 / 10)),
    ⟨paidRule M (1 / 10), rule, fun h => rfl⟩, ?_, ?_⟩
  · intro i
    exact (paidRule_A M (1 / 10) h0 h1 (1 / 10) i).trans (by linarith)
  · intro i
    exact (paidRule_B M (1 / 10) h0 h1 (1 / 10) i).trans (by linarith)

/-- Exact attained optima and rates of the smaller example. -/
theorem small_values (M : ℕ) (hM : (M : ℝ) = 10) (h0 : (0 : ℝ) ≤ 1 / 10)
    (h1 : (1 / 10 : ℝ) ≤ 1 / 2) :
    IsGreatest (levels (unpaidSet (witness M (1 / 10) h0 h1))) (37 / 80) ∧
    IsGreatest (levels (paidSet (witness M (1 / 10) h0 h1))) (11 / 20) ∧
    IsLeast (jointRates (unpaidSet (witness M (1 / 10) h0 h1))
      (paidSet (witness M (1 / 10) h0 h1)) (1 / 2)) (1 / 7) ∧
    IsLeast (slackRates (unpaidSet (witness M (1 / 10) h0 h1))
      (paidSet (witness M (1 / 10) h0 h1)) (37 / 80) (11 / 20) (1 / 2) 0) (3 / 7) := by
  obtain ⟨v, hv, vA, vB⟩ := small_paid M hM h0 h1
  obtain ⟨u, hu, uA, uB⟩ :=
    small_free M hM h0 h1 (7 / 8) (by linarith) (by linarith)
  have uA2 : ∀ i : Fin M × Bool, u (true, i) = 37 / 80 :=
    fun i => (uA i).trans (by linarith)
  have uB2 : ∀ i : Fin M × Bool, u (false, i) = 37 / 80 :=
    fun i => (uB i).trans (by linarith)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨u, hu, both_groups (P := fun s => (37 / 80 : ℝ) ≤ u s) ?_ ?_⟩
    · intro i
      exact le_of_eq (uA2 i).symm
    · intro i
      exact le_of_eq (uB2 i).symm
  · intro c hc
    obtain ⟨u', hu', cu⟩ := hc
    have b := unpaid_budget M (1 / 10) h0 h1 u' hu'
    have fA : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, u' (true, i) :=
      sum_floor M c (fun i => u' (true, i)) (fun i => cu (true, i))
    have fB : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, u' (false, i) :=
      sum_floor M c (fun i => u' (false, i)) (fun i => cu (false, i))
    have e : (M : ℝ) * c = 10 * c := by rw [hM]
    linarith
  · refine ⟨v, hv, both_groups (P := fun s => (11 / 20 : ℝ) ≤ v s) ?_ ?_⟩
    · intro i
      exact le_of_eq (vA i).symm
    · intro i
      have a := vB i
      have b : (11 / 20 : ℝ) ≤ v (false, i) := by linarith
      exact b
  · intro c hc
    obtain ⟨v', hv', cv⟩ := hc
    have b := (paid_budget M (1 / 10) h0 h1 v' hv').1
    have fA : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, v' (true, i) :=
      sum_floor M c (fun i => v' (true, i)) (fun i => cv (true, i))
    have e : (M : ℝ) * c = 10 * c := by rw [hM]
    linarith
  · obtain ⟨u', hu', wA, wB⟩ :=
      small_free M hM h0 h1 (14 / 15) (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, u', hu', v, hv, both_groups
      (P := fun s => (1 / 2 : ℝ) ≤ (1 - 1 / 7) * u' s + 1 / 7 * v s) ?_ ?_⟩
    · intro i
      have a := wA i
      have b := vA i
      have c : (1 / 2 : ℝ) ≤ (1 - 1 / 7) * u' (true, i) + 1 / 7 * v (true, i) := by
        linarith
      exact c
    · intro i
      have a := wB i
      have b := vB i
      have c : (1 / 2 : ℝ) ≤ (1 - 1 / 7) * u' (false, i) + 1 / 7 * v (false, i) := by
        linarith
      exact c
  · intro q hq
    obtain ⟨q0, q1, u', hu', v', hv', hc⟩ := hq
    have b := unpaid_budget M (1 / 10) h0 h1 u' hu'
    have d := (paid_budget M (1 / 10) h0 h1 v' hv').2
    have cA : 2 * (M : ℝ) * (1 / 2) ≤ (1 - q) * (∑ i : Fin M × Bool, u' (true, i)) +
        q * (∑ i : Fin M × Bool, v' (true, i)) :=
      sum_constraint M (1 / 2) q (fun i => u' (true, i)) (fun i => v' (true, i))
        (fun i => hc (true, i))
    have cB : 2 * (M : ℝ) * (1 / 2) ≤ (1 - q) * (∑ i : Fin M × Bool, u' (false, i)) +
        q * (∑ i : Fin M × Bool, v' (false, i)) :=
      sum_constraint M (1 / 2) q (fun i => u' (false, i)) (fun i => v' (false, i))
        (fun i => hc (false, i))
    have b2 := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr q1)
    have d2 := mul_le_mul_of_nonneg_left d q0
    have e : (M : ℝ) * q = 10 * q := by rw [hM]
    linarith
  · refine ⟨by linarith, by linarith, u, hu, v, hv,
      both_groups (P := fun s => (37 / 80 : ℝ) - 0 ≤ u s) ?_ ?_,
      both_groups (P := fun s => (11 / 20 : ℝ) - 0 ≤ v s) ?_ ?_,
      both_groups (P := fun s => (1 / 2 : ℝ) ≤ (1 - 3 / 7) * u s + 3 / 7 * v s) ?_ ?_⟩
    · intro i
      have a := uA2 i
      have b : (37 / 80 : ℝ) - 0 ≤ u (true, i) := by linarith
      exact b
    · intro i
      have a := uB2 i
      have b : (37 / 80 : ℝ) - 0 ≤ u (false, i) := by linarith
      exact b
    · intro i
      have a := vA i
      have b : (11 / 20 : ℝ) - 0 ≤ v (true, i) := by linarith
      exact b
    · intro i
      have a := vB i
      have b : (11 / 20 : ℝ) - 0 ≤ v (false, i) := by linarith
      exact b
    · intro i
      have a := uA2 i
      have b := vA i
      have c : (1 / 2 : ℝ) ≤ (1 - 3 / 7) * u (true, i) + 3 / 7 * v (true, i) := by
        linarith
      exact c
    · intro i
      have a := uB2 i
      have b := vB i
      have c : (1 / 2 : ℝ) ≤ (1 - 3 / 7) * u (false, i) + 3 / 7 * v (false, i) := by
        linarith
      exact c
  · intro r hr
    obtain ⟨r0, r1, u', hu', v', hv', fu, fv, hc⟩ := hr
    have b := unpaid_budget M (1 / 10) h0 h1 u' hu'
    have d := (paid_budget M (1 / 10) h0 h1 v' hv').1
    have fB : 2 * (M : ℝ) * (37 / 80 - 0) ≤ ∑ i : Fin M × Bool, u' (false, i) :=
      sum_floor M (37 / 80 - 0) (fun i => u' (false, i)) (fun i => fu (false, i))
    have cA : 2 * (M : ℝ) * (1 / 2) ≤ (1 - r) * (∑ i : Fin M × Bool, u' (true, i)) +
        r * (∑ i : Fin M × Bool, v' (true, i)) :=
      sum_constraint M (1 / 2) r (fun i => u' (true, i)) (fun i => v' (true, i))
        (fun i => hc (true, i))
    have kA : ∑ i : Fin M × Bool, u' (true, i) ≤ 37 / 4 := by linarith
    have kV : ∑ i : Fin M × Bool, v' (true, i) ≤ 11 := by linarith
    have kA2 := mul_le_mul_of_nonneg_left kA (sub_nonneg.mpr r1)
    have kV2 := mul_le_mul_of_nonneg_left kV r0
    linarith

theorem tenth_nonneg : (0 : ℝ) ≤ 1 / 10 := by linarith

theorem tenth_le_half : (1 / 10 : ℝ) ≤ 1 / 2 := by linarith

/-- The recorded small parameters: 20 indices, 40 states, e = 1/10, t = 1/2 and η = 0. -/
theorem small_family_values :
    IsGreatest (levels (unpaidSet (witness 10 (1 / 10) tenth_nonneg tenth_le_half)))
      (37 / 80) ∧
    IsGreatest (levels (paidSet (witness 10 (1 / 10) tenth_nonneg tenth_le_half)))
      (11 / 20) ∧
    IsLeast (jointRates (unpaidSet (witness 10 (1 / 10) tenth_nonneg tenth_le_half))
      (paidSet (witness 10 (1 / 10) tenth_nonneg tenth_le_half)) (1 / 2)) (1 / 7) ∧
    IsLeast (slackRates (unpaidSet (witness 10 (1 / 10) tenth_nonneg tenth_le_half))
      (paidSet (witness 10 (1 / 10) tenth_nonneg tenth_le_half))
      (37 / 80) (11 / 20) (1 / 2) 0) (3 / 7) :=
  small_values 10 (by
    first
      | exact Nat.cast_ofNat
      | simp) tenth_nonneg tenth_le_half

end SeparateSlack


/-! Explicit form of the policy conversion.
    No indexed prior theorem is used or adapted in this part. -/

namespace SeparateSlack

/-- The conversion in the question with its vectors and rate displayed. The joint policy
    has unpaid vector u, paid vector v and rate q, and w is a paid vector with floor y.
    Below the threshold keep u, pay for (1 - b) * w + b * v with b = min 1 (η / y), and
    purchase at r = q / (q + b * (1 - q)). The clipping matters only when y < η. -/
theorem clipped_conversion {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) {x y t η q b r : ℝ} {u v w : H → ℝ}
    (hη : 0 < η) (y0 : 0 < y) (q0 : 0 < q) (q1 : q < 1)
    (hb : b = min 1 (η / y)) (hr : r = q / (q + b * (1 - q)))
    (hu : u ∈ unpaidSet E) (hv : v ∈ paidSet E) (hw : w ∈ paidSet E)
    (best : ∀ h, y ≤ w h) (hxt : x < t) (hty : t ≤ y)
    (small : q * (1 - t) / (1 - q) ≤ η)
    (hq : ∀ h, t ≤ (1 - q) * u h + q * v h) :
    (0 ≤ r ∧ r ≤ 1) ∧
      (fun h => (1 - b) * w h + b * v h) ∈ paidSet E ∧
      (∀ h, x - η ≤ u h) ∧
      (∀ h, y - η ≤ (1 - b) * w h + b * v h) ∧
      (∀ h, t ≤ (1 - r) * u h + r * ((1 - b) * w h + b * v h)) ∧
      r ∈ slackRates (unpaidSet E) (paidSet E) x y t η ∧ r * b ≤ q := by
  have b0 : 0 < b := by
    rw [hb]
    exact lt_min one_pos (div_pos hη y0)
  have b1 : b ≤ 1 := by
    rw [hb]
    exact min_le_left (1 : ℝ) (η / y)
  have b2 : b ≤ η / y := by
    rw [hb]
    exact min_le_right (1 : ℝ) (η / y)
  have b3 : b * y ≤ η := by
    have h1 : b * y ≤ η / y * y := mul_le_mul_of_nonneg_right b2 y0.le
    have h2 : η / y * y = η := div_back η y y0.ne'
    linarith
  have c0 : 0 ≤ 1 - b := by linarith
  have p0 : 0 ≤ 1 - q := by linarith
  have hs : 0 ≤ b * (1 - q) := mul_nonneg b0.le p0
  have hD : 0 < q + b * (1 - q) := by linarith
  have e0 : r * (q + b * (1 - q)) = q := by
    rw [hr]
    exact div_back q (q + b * (1 - q)) hD.ne'
  have r0 : 0 ≤ r := by
    rw [hr]
    exact div_nonneg q0.le hD.le
  have r1 : r ≤ 1 := by
    have h1 : (q + b * (1 - q)) * r ≤ (q + b * (1 - q)) * 1 := by
      linarith
    exact cancel_le hD h1
  have mem : (fun h => (1 - b) * w h + b * v h) ∈ paidSet E :=
    paid_mix E w v hw hv b b0.le b1
  have floorU : ∀ h, x - η ≤ u h := fun h =>
    joint_rule_eligible q0.le q1 (paid_bounds E v hv h).2 hxt small (hq h)
  have floorV : ∀ h, y - η ≤ (1 - b) * w h + b * v h := by
    intro h
    have h1 : (1 - b) * y ≤ (1 - b) * w h := mul_le_mul_of_nonneg_left (best h) c0
    have h2 : 0 ≤ b * v h := mul_nonneg b0.le (paid_bounds E v hv h).1
    linarith
  have reach : ∀ h, t ≤ (1 - r) * u h + r * ((1 - b) * w h + b * v h) := by
    intro h
    have h1 : b * t ≤ b * ((1 - q) * u h + q * v h) :=
      mul_le_mul_of_nonneg_left (hq h) b0.le
    have h2 : (q * (1 - b)) * t ≤ (q * (1 - b)) * w h :=
      mul_le_mul_of_nonneg_left (le_trans hty (best h)) (mul_nonneg q0.le c0)
    have h3 : (r * (q + b * (1 - q))) * ((1 - b) * w h + b * v h - u h) =
        q * ((1 - b) * w h + b * v h - u h) := by
      rw [e0]
    have h4 : (q + b * (1 - q)) * t ≤ (q + b * (1 - q)) *
        ((1 - r) * u h + r * ((1 - b) * w h + b * v h)) := by
      linarith
    exact cancel_le hD h4
  have cost : r * b ≤ q := by
    have h1 : 0 ≤ r * (q * (1 - b)) := mul_nonneg r0 (mul_nonneg q0.le c0)
    linarith
  have rate : r ∈ slackRates (unpaidSet E) (paidSet E) x y t η :=
    ⟨r0, r1, u, hu, (fun h => (1 - b) * w h + b * v h), mem, floorU, floorV, reach⟩
  exact ⟨⟨r0, r1⟩, mem, floorU, floorV, reach, rate, cost⟩

/-- The sharper conversion with its vectors and rate displayed, for any joint policy whose
    unpaid rule already meets the unpaid floor. No threshold on q is needed and both
    endpoints q = 0 and q = 1 are allowed. Keep u, pay for (1 - b) * w + b * v with
    b = min 1 (η / y), put D = y - t + b * (1 - y) and purchase at
    r = q * (1 - t) / (q * (1 - t) + (1 - q) * D). -/
theorem eligible_conversion {H W O Z A : Type} [Fintype W] [Fintype A] [nH : Nonempty H]
    (E : Experiment H W O Z A) {x y t η q b D r : ℝ} {u v w : H → ℝ}
    (hη : 0 < η) (y0 : 0 < y) (t1 : t < 1) (hty : t ≤ y) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hb : b = min 1 (η / y)) (hD : D = y - t + b * (1 - y))
    (hr : r = q * (1 - t) / (q * (1 - t) + (1 - q) * D))
    (hu : u ∈ unpaidSet E) (hv : v ∈ paidSet E) (hw : w ∈ paidSet E)
    (best : ∀ h, y ≤ w h) (floorU : ∀ h, x - η ≤ u h)
    (hq : ∀ h, t ≤ (1 - q) * u h + q * v h) :
    (0 ≤ r ∧ r ≤ 1) ∧
      (fun h => (1 - b) * w h + b * v h) ∈ paidSet E ∧
      (∀ h, y - η ≤ (1 - b) * w h + b * v h) ∧
      (∀ h, t ≤ (1 - r) * u h + r * ((1 - b) * w h + b * v h)) ∧
      r ∈ slackRates (unpaidSet E) (paidSet E) x y t η ∧
      0 < D ∧ r * D ≤ q * (1 - t) := by
  have b0 : 0 < b := by
    rw [hb]
    exact lt_min one_pos (div_pos hη y0)
  have b1 : b ≤ 1 := by
    rw [hb]
    exact min_le_left (1 : ℝ) (η / y)
  have b2 : b ≤ η / y := by
    rw [hb]
    exact min_le_right (1 : ℝ) (η / y)
  have b3 : b * y ≤ η := by
    have h1 : b * y ≤ η / y * y := mul_le_mul_of_nonneg_right b2 y0.le
    have h2 : η / y * y = η := div_back η y y0.ne'
    linarith only [h1, h2]
  have y1 : y ≤ 1 := nH.elim (fun h => le_trans (best h) (paid_bounds E w hw h).2)
  have c0 : 0 ≤ 1 - b := by linarith only [b1]
  have e0 : 0 < 1 - t := by linarith only [t1]
  have p0 : 0 ≤ 1 - q := by linarith only [q1]
  have bt : 0 < b * (1 - t) := mul_pos b0 e0
  have gapD : b * (1 - t) ≤ D := by
    have h1 : 0 ≤ (1 - b) * (y - t) := mul_nonneg c0 (sub_nonneg.mpr hty)
    linarith only [h1, hD]
  have D0 : 0 < D := lt_of_lt_of_le bt gapD
  have hS : 0 < q * (1 - t) + (1 - q) * D := by
    have h1 : 0 ≤ q * ((1 - b) * (1 - t)) := mul_nonneg q0 (mul_nonneg c0 e0.le)
    have h2 : 0 ≤ (1 - q) * (D - b * (1 - t)) := mul_nonneg p0 (sub_nonneg.mpr gapD)
    linarith only [h1, h2, bt]
  have rS : r * (q * (1 - t) + (1 - q) * D) = q * (1 - t) := by
    rw [hr]
    exact div_back (q * (1 - t)) (q * (1 - t) + (1 - q) * D) hS.ne'
  have r0 : 0 ≤ r := by
    rw [hr]
    exact div_nonneg (mul_nonneg q0 e0.le) hS.le
  have r1 : r ≤ 1 := by
    have h1 : 0 ≤ (1 - q) * D := mul_nonneg p0 D0.le
    have h2 : (q * (1 - t) + (1 - q) * D) * r ≤ (q * (1 - t) + (1 - q) * D) * 1 := by
      linarith only [rS, h1]
    exact cancel_le hS h2
  have mem : (fun h => (1 - b) * w h + b * v h) ∈ paidSet E :=
    paid_mix E w v hw hv b b0.le b1
  have floorV : ∀ h, y - η ≤ (1 - b) * w h + b * v h := by
    intro h
    have h1 : (1 - b) * y ≤ (1 - b) * w h := mul_le_mul_of_nonneg_left (best h) c0
    have h2 : 0 ≤ b * v h := mul_nonneg b0.le (paid_bounds E v hv h).1
    linarith only [h1, h2, b3]
  have reach : ∀ h, t ≤ (1 - r) * u h + r * ((1 - b) * w h + b * v h) := by
    intro h
    have k1 : D * t ≤ D * ((1 - q) * u h + q * v h) :=
      mul_le_mul_of_nonneg_left (hq h) D0.le
    have k2 : q * (1 - t) * (1 - b) * y ≤ q * (1 - t) * (1 - b) * w h :=
      mul_le_mul_of_nonneg_left (best h) (mul_nonneg (mul_nonneg q0 e0.le) c0)
    have k3 : 0 ≤ q * (D - b * (1 - t)) * (1 - v h) :=
      mul_nonneg (mul_nonneg q0 (sub_nonneg.mpr gapD))
        (sub_nonneg.mpr (paid_bounds E v hv h).2)
    have k4 : q * (1 - t) * D = q * (1 - t) * (y - t + b * (1 - y)) := by
      rw [hD]
    have base : (q * (1 - t) + (1 - q) * D) * t ≤
        (1 - q) * D * u h + q * (1 - t) * ((1 - b) * w h + b * v h) := by
      linarith only [k1, k2, k3, k4]
    have swap : r * (q * (1 - t) + (1 - q) * D) * ((1 - b) * w h + b * v h - u h) =
        q * (1 - t) * ((1 - b) * w h + b * v h - u h) := by
      rw [rS]
    have last : (q * (1 - t) + (1 - q) * D) * t ≤ (q * (1 - t) + (1 - q) * D) *
        ((1 - r) * u h + r * ((1 - b) * w h + b * v h)) := by
      linarith only [base, swap]
    exact cancel_le hS last
  have cost : r * D ≤ q * (1 - t) := by
    have h1 : 0 ≤ (1 - b) * (1 - y) := mul_nonneg c0 (sub_nonneg.mpr y1)
    have h2 : D ≤ 1 - t := by linarith only [h1, hD]
    have h3 : 0 ≤ r * (q * (1 - t - D)) :=
      mul_nonneg r0 (mul_nonneg q0 (sub_nonneg.mpr h2))
    linarith only [h3, rS]
  have rate : r ∈ slackRates (unpaidSet E) (paidSet E) x y t η :=
    ⟨r0, r1, u, hu, (fun h => (1 - b) * w h + b * v h), mem, floorU, floorV, reach⟩
  exact ⟨⟨r0, r1⟩, mem, floorV, reach, rate, D0, cost⟩

/- Inactive draft. The independent-index family below has not passed a build. It is kept as
   text only, and none of its statements is claimed as checked.

/-! The independent-index family of the fixed-target argument. Row l holds the states
    A_li = (l, some i) and one state B_l = (l, none). On B_l the paid index is uniform and
    independent of the free symbol. No indexed prior theorem is used or adapted here. -/

/-- States and actions. (l, some i) is A_li and (l, none) is B_l. -/
abbrev Cell (L M : ℕ) : Type := Fin L × Option (Fin M)

/-- Free symbols. none is the common null symbol, some (l, (true, none)) is c_l,
    some (l, (false, none)) is d_l and some (l, (true, some i)) identifies A_li. -/
abbrev CellSign (L M : ℕ) : Type := Option (Fin L × (Bool × Option (Fin M)))

/-- Each state requires its own label. -/
def cellOk (L M : ℕ) (h b : Cell L M) : Bool := decide (b = h)

theorem hit_cell {L M : ℕ} (d : Cell L M → ℝ) (h : Cell L M) :
    hit (cellOk L M) d h = d h := by
  first
    | exact hit_point (fun s : Cell L M => s) d h
    | simp [hit, cellOk]

theorem one_le_all {I : Type} [Fintype I] (F : I → ℝ) (h : ∀ i, 0 ≤ F i) (i : I) :
    F i ≤ ∑ k, F k :=
  Finset.single_le_sum (fun k _ => h k) (Finset.mem_univ i)

theorem split_cell {L M : ℕ} (d : Cell L M → ℝ) :
    ∑ b, d b = ∑ l : Fin L, (d (l, none) + ∑ i : Fin M, d (l, some i)) := by
  have h1 : ∑ b, d b = ∑ l : Fin L, ∑ m : Option (Fin M), d (l, m) := prod_split d
  rw [h1]
  apply Finset.sum_congr rfl
  intro l _
  first
    | exact Fintype.sum_option (fun m : Option (Fin M) => d (l, m))
    | exact Finset.sum_insertNone (fun m : Option (Fin M) => d (l, m)) Finset.univ
    | simp [Fintype.sum_option]

theorem cell_row {L M : ℕ} (d : Cell L M → ℝ) (d0 : ∀ b, 0 ≤ d b)
    (total : ∑ b, d b = 1) (l : Fin L) :
    d (l, none) + (∑ i : Fin M, d (l, some i)) ≤ 1 := by
  have h1 : d (l, none) + (∑ i : Fin M, d (l, some i)) ≤
      ∑ k : Fin L, (d (k, none) + ∑ i : Fin M, d (k, some i)) :=
    one_le_all (fun k : Fin L => d (k, none) + ∑ i : Fin M, d (k, some i))
      (fun k => add_nonneg (d0 (k, none)) (Finset.sum_nonneg (fun i _ => d0 (k, some i)))) l
  rw [split_cell] at total
  linarith

theorem cell_pair {L M : ℕ} (d : Cell L M → ℝ) (d0 : ∀ b, 0 ≤ d b)
    (total : ∑ b, d b = 1) (l : Fin L) (i : Fin M) :
    d (l, none) + d (l, some i) ≤ 1 := by
  have h1 := cell_row d d0 total l
  have h2 : d (l, some i) ≤ ∑ k : Fin M, d (l, some k) :=
    one_le_all (fun k : Fin M => d (l, some k)) (fun k => d0 (l, some k)) i
  linarith

theorem cell_column {L M : ℕ} (d : Cell L M → ℝ) (d0 : ∀ b, 0 ≤ d b)
    (total : ∑ b, d b = 1) : ∑ l : Fin L, d (l, none) ≤ 1 := by
  rw [split_cell] at total
  have h1 : ∑ l : Fin L, d (l, none) ≤
      ∑ l : Fin L, (d (l, none) + ∑ i : Fin M, d (l, some i)) := by
    apply Finset.sum_le_sum
    intro l _
    have h2 : 0 ≤ ∑ i : Fin M, d (l, some i) :=
      Finset.sum_nonneg (fun i _ => d0 (l, some i))
    linarith
  linarith

theorem uniform_const (M : ℕ) {α : ℝ} (hα : (M : ℝ) * α = 1) (C : ℝ) :
    ∑ _i : Fin M, α * C = C := by
  rw [fin_sum, ← mul_assoc, hα, one_mul]

theorem uniform_eq (M : ℕ) {α : ℝ} (hα : (M : ℝ) * α = 1) (C : ℝ) (F : Fin M → ℝ)
    (h : ∀ j, F j = α * C) : ∑ j, F j = C := by
  have h1 : ∑ j, F j = ∑ _j : Fin M, α * C := Finset.sum_congr rfl (fun j _ => h j)
  rw [h1]
  exact uniform_const M hα C

theorem weighted_floor (L : ℕ) {β : ℝ} (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1) (c : ℝ)
    (F : Fin L → ℝ) (h : ∀ l, c ≤ F l) : c ≤ ∑ l, β * F l := by
  have h1 : (L : ℝ) * (β * c) ≤ ∑ l, β * F l :=
    fin_floor L (β * c) (fun l => β * F l) (fun l => mul_le_mul_of_nonneg_left (h l) β0)
  have h2 : (L : ℝ) * (β * c) = c := by rw [← mul_assoc, hβ, one_mul]
  linarith

theorem fin_bound_two (N : ℕ) (κ κ' c : ℝ) (F z z' : Fin N → ℝ)
    (h : ∀ i, F i ≤ κ * z i + κ' * z' i + c) :
    ∑ i, F i ≤ κ * (∑ i, z i) + κ' * (∑ i, z' i) + (N : ℝ) * c := by
  have h1 : ∑ i, F i ≤ ∑ i, (κ * z i + κ' * z' i + c) :=
    Finset.sum_le_sum (fun i _ => h i)
  have h2 : ∑ i, (κ * z i + κ' * z' i + c) =
      κ * (∑ i, z i) + κ' * (∑ i, z' i) + (N : ℝ) * c := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, fin_sum, Finset.mul_sum,
      Finset.mul_sum]
  linarith

/-- Parameter region. a is the private mass, y the paid level and p the mass of d_l on B_l. -/
def Layered (a y p : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ y ∧ y ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1

/-- Law of the free sample. In the order none, some true, some false, states A_li use
    a, y - a, 1 - y and states B_l use 1 - p, 0, p. -/
noncomputable def indexLaw {J : Type} (a y p : ℝ) (m : Option J) (k : Option Bool) : ℝ :=
  Option.elim k (Option.elim m (1 - p) (fun _ => a))
    (fun c => cond c (Option.elim m (0 : ℝ) (fun _ => y - a))
      (Option.elim m p (fun _ => 1 - y)))

theorem indexLaw_nonneg {J : Type} {a y p : ℝ} (hp : Layered a y p) (m : Option J)
    (k : Option Bool) : 0 ≤ indexLaw a y p m k := by
  obtain ⟨a0, ay, y1, p0, p1⟩ := hp
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 0 ≤ y - a := by linarith
  have h3 : 0 ≤ 1 - y := by linarith
  cases m with
  | none =>
    cases k with
    | none => exact h1
    | some c =>
      cases c with
      | true => exact le_refl (0 : ℝ)
      | false => exact p0
  | some i =>
    cases k with
    | none => exact a0
    | some c =>
      cases c with
      | true => exact h2
      | false => exact h3

theorem indexLaw_total {J : Type} (a y p : ℝ) (m : Option J) :
    ∑ k, indexLaw a y p m k = 1 := by
  rw [sum_three]
  cases m with
  | none =>
    show (1 - p) + ((0 : ℝ) + p) = 1
    ring
  | some i =>
    show a + ((y - a) + (1 - y)) = 1
    ring

/-- The free symbol and the uniform index have an explicit product law. -/
theorem indexWt_total {J : Type} (M : ℕ) (a y p α : ℝ) (hα : (M : ℝ) * α = 1)
    (m : Option J) : ∑ k : Option Bool × Fin M, indexLaw a y p m k.1 * α = 1 := by
  have h1 : ∑ k : Option Bool × Fin M, indexLaw a y p m k.1 * α =
      (∑ k : Option Bool, indexLaw a y p m k) * (∑ _i : Fin M, α) :=
    pair_sum (fun k : Option Bool => indexLaw a y p m k) (fun _ : Fin M => α)
  rw [h1, indexLaw_total, fin_sum, hα, one_mul]

def indexFree {L M : ℕ} (h : Cell L M) (k : Option Bool × Fin M) : CellSign L M :=
  Option.elim k.1 (Option.elim h.2 none (fun i => some (h.1, (true, some i))))
    (fun c => some (h.1, (c, none)))

/-- The paid index is i on A_li and the independent sampled index on B_l. -/
def indexPaid {L M : ℕ} (h : Cell L M) (k : Option Bool × Fin M) : Fin M :=
  Option.elim h.2 k.2 (fun i => i)

noncomputable def indexed (L M : ℕ) (a y p α : ℝ) (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) :
    Experiment (Cell L M) (Option Bool × Fin M) (CellSign L M) (Fin M) (Cell L M) :=
  Experiment.mk (fun h k => indexLaw a y p h.2 k.1 * α)
    (fun h k => mul_nonneg (indexLaw_nonneg hp h.2 k.1) α0)
    (fun h => indexWt_total M a y p α hα h.2)
    indexFree indexPaid (cellOk L M) (fun h => ⟨h, by simp [cellOk]⟩)

theorem index_average {J : Type} (M : ℕ) (a y p α : ℝ) (m : Option J)
    (G : Option Bool → Fin M → ℝ) :
    ∑ k : Option Bool × Fin M, indexLaw a y p m k.1 * α * G k.1 k.2 =
      ∑ i : Fin M, α * (indexLaw a y p m none * G none i +
        (indexLaw a y p m (some true) * G (some true) i +
          indexLaw a y p m (some false) * G (some false) i)) := by
  have h1 : ∑ k : Option Bool × Fin M, indexLaw a y p m k.1 * α * G k.1 k.2 =
      ∑ c : Option Bool, ∑ i : Fin M, indexLaw a y p m c * α * G c i :=
    prod_split (fun k : Option Bool × Fin M => indexLaw a y p m k.1 * α * G k.1 k.2)
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_three]
  ring

theorem indexed_unpaid_sum (L M : ℕ) {a y p α : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (f : CellSign L M → Cell L M → ℝ) (h : Cell L M) :
    unpaid (indexed L M a y p α hp α0 hα) f h =
      ∑ k : Option Bool × Fin M, indexLaw a y p h.2 k.1 * α * f (indexFree h k) h := by
  unfold unpaid
  apply Finset.sum_congr rfl
  intro k _
  show indexLaw a y p h.2 k.1 * α * hit (cellOk L M) (f (indexFree h k)) h =
    indexLaw a y p h.2 k.1 * α * f (indexFree h k) h
  rw [hit_cell]

theorem indexed_paid_sum (L M : ℕ) {a y p α : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (g : CellSign L M × Fin M → Cell L M → ℝ) (h : Cell L M) :
    bought (indexed L M a y p α hp α0 hα) g h =
      ∑ k : Option Bool × Fin M,
        indexLaw a y p h.2 k.1 * α * g (indexFree h k, indexPaid h k) h := by
  unfold bought
  apply Finset.sum_congr rfl
  intro k _
  show indexLaw a y p h.2 k.1 * α *
      hit (cellOk L M) (g (indexFree h k, indexPaid h k)) h =
    indexLaw a y p h.2 k.1 * α * g (indexFree h k, indexPaid h k) h
  rw [hit_cell]

theorem indexed_unpaid_A (L M : ℕ) {a y p α : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (f : CellSign L M → Cell L M → ℝ) (l : Fin L) (i : Fin M) :
    unpaid (indexed L M a y p α hp α0 hα) f (l, some i) =
      a * f (some (l, (true, some i))) (l, some i) +
        ((y - a) * f (some (l, (true, none))) (l, some i) +
          (1 - y) * f (some (l, (false, none))) (l, some i)) := by
  rw [indexed_unpaid_sum]
  have h1 : ∑ k : Option Bool × Fin M, indexLaw a y p (some i) k.1 * α *
        f (indexFree (l, some i) k) (l, some i) =
      ∑ _j : Fin M, α * (a * f (some (l, (true, some i))) (l, some i) +
        ((y - a) * f (some (l, (true, none))) (l, some i) +
          (1 - y) * f (some (l, (false, none))) (l, some i))) :=
    index_average M a y p α (some i) (fun (c : Option Bool) (_ : Fin M) =>
      f (Option.elim c (some (l, (true, some i))) (fun b => some (l, (b, none))))
        (l, some i))
  exact h1.trans (uniform_const M hα _)

theorem indexed_unpaid_B (L M : ℕ) {a y p α : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (f : CellSign L M → Cell L M → ℝ) (l : Fin L) :
    unpaid (indexed L M a y p α hp α0 hα) f (l, none) =
      (1 - p) * f none (l, none) +
        (0 * f (some (l, (true, none))) (l, none) +
          p * f (some (l, (false, none))) (l, none)) := by
  rw [indexed_unpaid_sum]
  have h1 : ∑ k : Option Bool × Fin M, indexLaw a y p (none : Option (Fin M)) k.1 * α *
        f (indexFree (l, none) k) (l, none) =
      ∑ _j : Fin M, α * ((1 - p) * f none (l, none) +
        (0 * f (some (l, (true, none))) (l, none) +
          p * f (some (l, (false, none))) (l, none))) :=
    index_average M a y p α (none : Option (Fin M)) (fun (c : Option Bool) (_ : Fin M) =>
      f (Option.elim c none (fun b => some (l, (b, none)))) (l, none))
  exact h1.trans (uniform_const M hα _)

theorem indexed_paid_A (L M : ℕ) {a y p α : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (g : CellSign L M × Fin M → Cell L M → ℝ)
    (l : Fin L) (i : Fin M) :
    bought (indexed L M a y p α hp α0 hα) g (l, some i) =
      a * g (some (l, (true, some i)), i) (l, some i) +
        ((y - a) * g (some (l, (true, none)), i) (l, some i) +
          (1 - y) * g (some (l, (false, none)), i) (l, some i)) := by
  rw [indexed_paid_sum]
  have h1 : ∑ k : Option Bool × Fin M, indexLaw a y p (some i) k.1 * α *
        g (indexFree (l, some i) k, indexPaid (l, some i) k) (l, some i) =
      ∑ _j : Fin M, α * (a * g (some (l, (true, some i)), i) (l, some i) +
        ((y - a) * g (some (l, (true, none)), i) (l, some i) +
          (1 - y) * g (some (l, (false, none)), i) (l, some i))) :=
    index_average M a y p α (some i) (fun (c : Option Bool) (_ : Fin M) =>
      g (Option.elim c (some (l, (true, some i))) (fun b => some (l, (b, none))), i)
        (l, some i))
  exact h1.trans (uniform_const M hα _)

/-- On B states the decoder faces a uniform index independent of the free symbol. -/
theorem indexed_paid_B (L M : ℕ) {a y p α : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (g : CellSign L M × Fin M → Cell L M → ℝ) (l : Fin L) :
    bought (indexed L M a y p α hp α0 hα) g (l, none) =
      ∑ j : Fin M, α * ((1 - p) * g (none, j) (l, none) +
        (0 * g (some (l, (true, none)), j) (l, none) +
          p * g (some (l, (false, none)), j) (l, none))) := by
  rw [indexed_paid_sum]
  exact index_average M a y p α (none : Option (Fin M))
    (fun (c : Option Bool) (j : Fin M) =>
      g (Option.elim c none (fun b => some (l, (b, none))), j) (l, none))

/-- Average unpaid success over one row of A states is at most a + (1 - a) / M. -/
theorem indexed_unpaid_row (L M : ℕ) {a y p α : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (u : Cell L M → ℝ)
    (hu : u ∈ unpaidSet (indexed L M a y p α hp α0 hα)) (l : Fin L) :
    (∑ i : Fin M, α * u (l, some i)) ≤ a + (1 - a) * α := by
  have hq : Layered a y p := hp
  obtain ⟨a0, ay, y1, _, _⟩ := hq
  obtain ⟨f, hf, hfu⟩ := hu
  have c1 : 0 ≤ y - a := by linarith
  have c2 : 0 ≤ 1 - y := by linarith
  have names : ∀ o : CellSign L M, (∑ i : Fin M, f o (l, some i)) ≤ 1 := by
    intro o
    have h1 := cell_row (f o) (hf.1 o) (hf.2 o) l
    have h2 := hf.1 o (l, none)
    linarith
  have step : ∀ i : Fin M, α * u (l, some i) ≤
      α * (y - a) * f (some (l, (true, none))) (l, some i) +
        α * (1 - y) * f (some (l, (false, none))) (l, some i) + α * a := by
    intro i
    have h0 := (hfu (l, some i)).trans (indexed_unpaid_A L M hp α0 hα f l i)
    have h1 : a * f (some (l, (true, some i))) (l, some i) ≤ a * 1 :=
      mul_le_mul_of_nonneg_left (rule_le_one hf _ _) a0
    have h2 : u (l, some i) ≤ (y - a) * f (some (l, (true, none))) (l, some i) +
        (1 - y) * f (some (l, (false, none))) (l, some i) + a := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 α0
    linarith
  have h1 : (∑ i : Fin M, α * u (l, some i)) ≤
      α * (y - a) * (∑ i : Fin M, f (some (l, (true, none))) (l, some i)) +
        α * (1 - y) * (∑ i : Fin M, f (some (l, (false, none))) (l, some i)) +
          (M : ℝ) * (α * a) :=
    fin_bound_two M (α * (y - a)) (α * (1 - y)) (α * a)
      (fun i : Fin M => α * u (l, some i))
      (fun i : Fin M => f (some (l, (true, none))) (l, some i))
      (fun i : Fin M => f (some (l, (false, none))) (l, some i)) step
  have h2 : (M : ℝ) * (α * a) = a := by rw [← mul_assoc, hα, one_mul]
  have h3 := mul_le_mul_of_nonneg_left (names (some (l, (true, none)))) (mul_nonneg α0 c1)
  have h4 := mul_le_mul_of_nonneg_left (names (some (l, (false, none)))) (mul_nonneg α0 c2)
  linarith only [h1, h2, h3, h4]

theorem indexed_unpaid_level (L M : ℕ) {a y p α x : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (l : Fin L)
    (hx : x ∈ levels (unpaidSet (indexed L M a y p α hp α0 hα))) :
    x ≤ a + (1 - a) * α := by
  obtain ⟨u, hu, floor⟩ := hx
  have h1 := indexed_unpaid_row L M hp α0 hα u hu l
  have h2 : x ≤ ∑ i : Fin M, α * u (l, some i) :=
    weighted_floor M α0 hα x (fun i : Fin M => u (l, some i)) (fun i => floor (l, some i))
  linarith

/-- The allocation z: the average over l and i of the probability that the paid decoder
    answers A_li after seeing d_l and index i. Here α = 1 / M and β = 1 / L. -/
noncomputable def crossMass {L M : ℕ} (α β : ℝ)
    (g : CellSign L M × Fin M → Cell L M → ℝ) : ℝ :=
  ∑ l : Fin L, β * (∑ i : Fin M, α * g (some (l, (false, none)), i) (l, some i))

theorem crossMass_bounds {L M : ℕ} {α β : ℝ} (α0 : 0 ≤ α) (hα : (M : ℝ) * α = 1)
    (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1) (g : CellSign L M × Fin M → Cell L M → ℝ)
    (hg : IsRule g) : 0 ≤ crossMass α β g ∧ crossMass α β g ≤ 1 := by
  constructor
  · unfold crossMass
    exact Finset.sum_nonneg (fun l _ => mul_nonneg β0
      (Finset.sum_nonneg (fun i _ => mul_nonneg α0 (hg.1 _ _))))
  · have row : ∀ l : Fin L,
        (∑ i : Fin M, α * g (some (l, (false, none)), i) (l, some i)) ≤ 1 := by
      intro l
      have h1 : (∑ i : Fin M, α * g (some (l, (false, none)), i) (l, some i)) ≤
          ∑ _i : Fin M, α * (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (rule_le_one hg _ _) α0)
      have h2 : ∑ _i : Fin M, α * (1 : ℝ) = 1 := uniform_const M hα 1
      linarith
    have h1 : crossMass α β g ≤ ∑ _l : Fin L, β * (1 : ℝ) := by
      unfold crossMass
      exact Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (row l) β0)
    have h2 : ∑ _l : Fin L, β * (1 : ℝ) = 1 := uniform_const L hβ 1
    linarith

/-- Average paid success on A states is at most y + (1 - y) * z. -/
theorem indexed_paid_A_average (L M : ℕ) {a y p α β : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (g : CellSign L M × Fin M → Cell L M → ℝ) (hg : IsRule g) (v : Cell L M → ℝ)
    (hv : ∀ h, v h = bought (indexed L M a y p α hp α0 hα) g h) :
    (∑ l : Fin L, β * (∑ i : Fin M, α * v (l, some i))) ≤
      y + (1 - y) * crossMass α β g := by
  have hq : Layered a y p := hp
  obtain ⟨a0, ay, _, _, _⟩ := hq
  have c1 : 0 ≤ y - a := by linarith
  have one : ∀ (l : Fin L) (i : Fin M), α * v (l, some i) ≤
      (1 - y) * (α * g (some (l, (false, none)), i) (l, some i)) + α * y := by
    intro l i
    have h0 := (hv (l, some i)).trans (indexed_paid_A L M hp α0 hα g l i)
    have h1 : a * g (some (l, (true, some i)), i) (l, some i) ≤ a * 1 :=
      mul_le_mul_of_nonneg_left (rule_le_one hg _ _) a0
    have h2 : (y - a) * g (some (l, (true, none)), i) (l, some i) ≤ (y - a) * 1 :=
      mul_le_mul_of_nonneg_left (rule_le_one hg _ _) c1
    have h3 : v (l, some i) ≤
        (1 - y) * g (some (l, (false, none)), i) (l, some i) + y := by
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 α0
    linarith
  have row : ∀ l : Fin L, β * (∑ i : Fin M, α * v (l, some i)) ≤
      (1 - y) * (β * (∑ i : Fin M, α * g (some (l, (false, none)), i) (l, some i))) +
        β * y := by
    intro l
    have h1 : (∑ i : Fin M, α * v (l, some i)) ≤
        (1 - y) * (∑ i : Fin M, α * g (some (l, (false, none)), i) (l, some i)) +
          (M : ℝ) * (α * y) :=
      fin_bound M (1 - y) (α * y) (fun i : Fin M => α * v (l, some i))
        (fun i : Fin M => α * g (some (l, (false, none)), i) (l, some i)) (one l)
    have h2 : (M : ℝ) * (α * y) = y := by rw [← mul_assoc, hα, one_mul]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 β0
    linarith
  have h1 : (∑ l : Fin L, β * (∑ i : Fin M, α * v (l, some i))) ≤
      (1 - y) * crossMass α β g + (L : ℝ) * (β * y) :=
    fin_bound L (1 - y) (β * y)
      (fun l : Fin L => β * (∑ i : Fin M, α * v (l, some i)))
      (fun l : Fin L =>
        β * (∑ i : Fin M, α * g (some (l, (false, none)), i) (l, some i))) row
  have h2 : (L : ℝ) * (β * y) = y := by rw [← mul_assoc, hβ, one_mul]
  linarith

/-- Average paid success on B states is at most y - p * z, where y = p + (1 - p) / L. -/
theorem indexed_paid_B_average (L M : ℕ) {a y p α β : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (hy : p + (1 - p) * β = y)
    (g : CellSign L M × Fin M → Cell L M → ℝ) (hg : IsRule g) (v : Cell L M → ℝ)
    (hv : ∀ h, v h = bought (indexed L M a y p α hp α0 hα) g h) :
    (∑ l : Fin L, β * v (l, none)) ≤ y - p * crossMass α β g := by
  have hq : Layered a y p := hp
  obtain ⟨_, _, _, p0, p1⟩ := hq
  have c2 : 0 ≤ 1 - p := by linarith
  have row : ∀ l : Fin L, v (l, none) ≤
      (1 - p) * (∑ j : Fin M, α * g (none, j) (l, none)) +
        (-p) * (∑ j : Fin M, α * g (some (l, (false, none)), j) (l, some j)) + p := by
    intro l
    have step : ∀ j : Fin M,
        α * ((1 - p) * g (none, j) (l, none) +
          (0 * g (some (l, (true, none)), j) (l, none) +
            p * g (some (l, (false, none)), j) (l, none))) ≤
          (1 - p) * (α * g (none, j) (l, none)) +
            (-p) * (α * g (some (l, (false, none)), j) (l, some j)) + α * p := by
      intro j
      have h1 := cell_pair (g (some (l, (false, none)), j)) (hg.1 _) (hg.2 _) l j
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg α0 p0)
      linarith only [h2]
    have h1 : (∑ j : Fin M, α * ((1 - p) * g (none, j) (l, none) +
          (0 * g (some (l, (true, none)), j) (l, none) +
            p * g (some (l, (false, none)), j) (l, none)))) ≤
        (1 - p) * (∑ j : Fin M, α * g (none, j) (l, none)) +
          (-p) * (∑ j : Fin M, α * g (some (l, (false, none)), j) (l, some j)) +
            (M : ℝ) * (α * p) :=
      fin_bound_two M (1 - p) (-p) (α * p)
        (fun j : Fin M => α * ((1 - p) * g (none, j) (l, none) +
          (0 * g (some (l, (true, none)), j) (l, none) +
            p * g (some (l, (false, none)), j) (l, none))))
        (fun j : Fin M => α * g (none, j) (l, none))
        (fun j : Fin M => α * g (some (l, (false, none)), j) (l, some j)) step
    have h2 := (hv (l, none)).trans (indexed_paid_B L M hp α0 hα g l)
    have h3 : (M : ℝ) * (α * p) = p := by rw [← mul_assoc, hα, one_mul]
    have h4 := le_trans (le_of_eq h2) h1
    rw [h3] at h4
    exact h4
  have total : ∑ l : Fin L, (∑ j : Fin M, α * g (none, j) (l, none)) ≤ 1 := by
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin M, (∑ l : Fin L, α * g (none, j) (l, none)) ≤ α * 1 := by
      intro j
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (cell_column (g (none, j)) (hg.1 _) (hg.2 _)) α0
    have h2 : ∑ j : Fin M, (∑ l : Fin L, α * g (none, j) (l, none)) ≤
        ∑ _j : Fin M, α * (1 : ℝ) := Finset.sum_le_sum (fun j _ => h1 j)
    have h3 : ∑ _j : Fin M, α * (1 : ℝ) = 1 := uniform_const M hα 1
    linarith only [h2, h3]
  have step : ∀ l : Fin L, β * v (l, none) ≤
      (1 - p) * β * (∑ j : Fin M, α * g (none, j) (l, none)) +
        (-p) * (β * (∑ j : Fin M, α * g (some (l, (false, none)), j) (l, some j))) +
          β * p := by
    intro l
    have h1 := mul_le_mul_of_nonneg_left (row l) β0
    linarith only [h1]
  have h1 : (∑ l : Fin L, β * v (l, none)) ≤
      (1 - p) * β * (∑ l : Fin L, (∑ j : Fin M, α * g (none, j) (l, none))) +
        (-p) * crossMass α β g + (L : ℝ) * (β * p) :=
    fin_bound_two L ((1 - p) * β) (-p) (β * p) (fun l : Fin L => β * v (l, none))
      (fun l : Fin L => ∑ j : Fin M, α * g (none, j) (l, none))
      (fun l : Fin L =>
        β * (∑ j : Fin M, α * g (some (l, (false, none)), j) (l, some j))) step
  have h2 : (L : ℝ) * (β * p) = p := by rw [← mul_assoc, hβ, one_mul]
  have h3 := mul_le_mul_of_nonneg_left total (mul_nonneg c2 β0)
  linarith only [h1, h2, h3, hy]

/-! Decoders of the independent-index family. -/

theorem sure_other {A : Type} [DecidableEq A] {b a : A} (h : a ≠ b) : sure b a = 0 := by
  unfold sure
  exact if_neg h

theorem cell_ne {L M : ℕ} (l : Fin L) (i : Fin M) :
    ((l, some i) : Cell L M) ≠ (l, none) := by
  intro h
  have h1 := congrArg Prod.snd h
  exact Option.some_ne_none i h1

/-- Uniform guess among the B labels. -/
noncomputable def nullB {L M : ℕ} (β : ℝ) (b : Cell L M) : ℝ :=
  Option.elim b.2 β (fun _ => (0 : ℝ))

theorem nullB_nonneg {L M : ℕ} {β : ℝ} (β0 : 0 ≤ β) : ∀ b : Cell L M, 0 ≤ nullB β b := by
  intro b
  obtain ⟨l, o⟩ := b
  cases o with
  | none => exact β0
  | some i => exact le_refl (0 : ℝ)

theorem nullB_total {L M : ℕ} {β : ℝ} (hβ : (L : ℝ) * β = 1) :
    ∑ b : Cell L M, nullB β b = 1 := by
  rw [split_cell]
  have h1 : ∀ l : Fin L, nullB β ((l, none) : Cell L M) +
      (∑ i : Fin M, nullB β ((l, some i) : Cell L M)) = β * 1 := by
    intro l
    have h2 : ∑ i : Fin M, nullB β ((l, some i) : Cell L M) = 0 :=
      Finset.sum_eq_zero (fun i _ => (rfl : nullB β ((l, some i) : Cell L M) = 0))
    rw [h2]
    show β + 0 = β * 1
    ring
  have h3 : ∑ l : Fin L, (nullB β ((l, none) : Cell L M) +
      ∑ i : Fin M, nullB β ((l, some i) : Cell L M)) = ∑ _l : Fin L, β * (1 : ℝ) :=
    Finset.sum_congr rfl (fun l _ => h1 l)
  exact h3.trans (uniform_const L hβ 1)

/-- Decode private identifiers, choose label m c of row l at a shared symbol of kind c and
    guess uniformly among the B labels at the null symbol. -/
noncomputable def indexRule {L M : ℕ} (β : ℝ) (m : Bool → Option (Fin M))
    (x : CellSign L M) : Cell L M → ℝ :=
  Option.elim x (nullB β)
    (fun s => sure ((s.1, Option.elim s.2.2 (m s.2.1) some) : Cell L M))

/-- The paid version may let the choice at shared symbols depend on the paid index. -/
noncomputable def indexBuy {L M : ℕ} (β : ℝ) (m : Fin M → Bool → Option (Fin M))
    (x : CellSign L M × Fin M) : Cell L M → ℝ :=
  indexRule β (m x.2) x.1

theorem indexRule_isRule {L M : ℕ} {β : ℝ} (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (m : Bool → Option (Fin M)) : IsRule (indexRule (L := L) β m) := by
  constructor
  · intro x b
    cases x with
    | none => exact nullB_nonneg β0 b
    | some s =>
      exact (sure_rule ((s.1, Option.elim s.2.2 (m s.2.1) some) : Cell L M)).1 b
  · intro x
    cases x with
    | none => exact nullB_total hβ
    | some s =>
      exact (sure_rule ((s.1, Option.elim s.2.2 (m s.2.1) some) : Cell L M)).2

theorem indexBuy_isRule {L M : ℕ} {β : ℝ} (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (m : Fin M → Bool → Option (Fin M)) : IsRule (indexBuy (L := L) β m) :=
  ⟨fun x => (indexRule_isRule β0 hβ (m x.2)).1 x.1,
    fun x => (indexRule_isRule β0 hβ (m x.2)).2 x.1⟩

/-- Unpaid rule of the joint design: answer B_l on both shared symbols. -/
theorem indexed_free_mem (L M : ℕ) {a y p α β : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (hy : p + (1 - p) * β = y) :
    ∃ u : Cell L M → ℝ, u ∈ unpaidSet (indexed L M a y p α hp α0 hα) ∧
      (∀ (l : Fin L) (i : Fin M), u (l, some i) = a) ∧
      ∀ l : Fin L, u (l, none) = y := by
  have hf : IsRule (indexRule (L := L) β (fun _ : Bool => (none : Option (Fin M)))) :=
    indexRule_isRule β0 hβ (fun _ : Bool => (none : Option (Fin M)))
  refine ⟨unpaid (indexed L M a y p α hp α0 hα)
      (indexRule β (fun _ : Bool => (none : Option (Fin M)))),
    ⟨_, hf, fun _ => rfl⟩, ?_, ?_⟩
  · intro l i
    have z : sure ((l, none) : Cell L M) (l, some i) = 0 := sure_other (cell_ne l i)
    have h1 : indexRule β (fun _ : Bool => (none : Option (Fin M)))
        (some (l, (true, some i))) ((l, some i) : Cell L M) = 1 :=
      sure_self ((l, some i) : Cell L M)
    have h2 : ∀ c : Bool, indexRule β (fun _ : Bool => (none : Option (Fin M)))
        (some (l, (c, none))) ((l, some i) : Cell L M) = 0 := fun _ => z
    rw [indexed_unpaid_A, h1, h2 true, h2 false]
    ring
  · intro l
    have h1 : indexRule β (fun _ : Bool => (none : Option (Fin M)))
        none ((l, none) : Cell L M) = β := rfl
    have h2 : indexRule β (fun _ : Bool => (none : Option (Fin M)))
        (some (l, (false, none))) ((l, none) : Cell L M) = 1 :=
      sure_self ((l, none) : Cell L M)
    rw [indexed_unpaid_B, h1, h2]
    linarith

theorem indexed_buy_mem (L M : ℕ) {a y p α β : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (m : Fin M → Bool → Option (Fin M)) (qA qB : ℝ)
    (hA : ∀ (l : Fin L) (i : Fin M),
      (y - a) * sure ((l, m i true) : Cell L M) (l, some i) +
        (1 - y) * sure ((l, m i false) : Cell L M) (l, some i) = qA)
    (hB : ∀ (l : Fin L) (j : Fin M), sure ((l, m j false) : Cell L M) (l, none) = qB) :
    ∃ v : Cell L M → ℝ, v ∈ paidSet (indexed L M a y p α hp α0 hα) ∧
      (∀ (l : Fin L) (i : Fin M), v (l, some i) = a + qA) ∧
      ∀ l : Fin L, v (l, none) = (1 - p) * β + p * qB := by
  have hg : IsRule (indexBuy (L := L) β m) := indexBuy_isRule β0 hβ m
  refine ⟨bought (indexed L M a y p α hp α0 hα) (indexBuy β m),
    ⟨_, hg, fun _ => rfl⟩, ?_, ?_⟩
  · intro l i
    have h1 : indexBuy β m (some (l, (true, some i)), i) ((l, some i) : Cell L M) = 1 :=
      sure_self ((l, some i) : Cell L M)
    have h2 : indexBuy β m (some (l, (true, none)), i) ((l, some i) : Cell L M) =
        sure ((l, m i true) : Cell L M) (l, some i) := rfl
    have h3 : indexBuy β m (some (l, (false, none)), i) ((l, some i) : Cell L M) =
        sure ((l, m i false) : Cell L M) (l, some i) := rfl
    rw [indexed_paid_A, h1, h2, h3, hA l i, mul_one]
  · intro l
    rw [indexed_paid_B]
    have h1 : ∀ j : Fin M,
        α * ((1 - p) * indexBuy β m (none, j) ((l, none) : Cell L M) +
          (0 * indexBuy β m (some (l, (true, none)), j) ((l, none) : Cell L M) +
            p * indexBuy β m (some (l, (false, none)), j) ((l, none) : Cell L M))) =
          α * ((1 - p) * β + p * qB) := by
      intro j
      have h2 : indexBuy β m (none, j) ((l, none) : Cell L M) = β := rfl
      have h3 : indexBuy β m (some (l, (false, none)), j) ((l, none) : Cell L M) = qB :=
        hB l j
      rw [h2, h3]
      ring
    exact uniform_eq M hα ((1 - p) * β + p * qB) _ h1

/-- The simultaneous paid decoder: every state succeeds with probability exactly y. -/
theorem indexed_best_mem (L M : ℕ) {a y p α β : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (hy : p + (1 - p) * β = y) :
    ∃ v : Cell L M → ℝ, v ∈ paidSet (indexed L M a y p α hp α0 hα) ∧
      (∀ (l : Fin L) (i : Fin M), v (l, some i) = y) ∧
      ∀ l : Fin L, v (l, none) = y := by
  have h := indexed_buy_mem L M hp α0 hα β0 hβ
    (fun (j : Fin M) (c : Bool) => cond c (some j) none) (y - a) 1
    (by
      intro l i
      have h1 : sure ((l, some i) : Cell L M) (l, some i) = 1 :=
        sure_self ((l, some i) : Cell L M)
      have h2 : sure ((l, none) : Cell L M) (l, some i) = 0 := sure_other (cell_ne l i)
      show (y - a) * sure ((l, some i) : Cell L M) (l, some i) +
        (1 - y) * sure ((l, none) : Cell L M) (l, some i) = y - a
      rw [h1, h2]
      ring)
    (fun l _ => sure_self ((l, none) : Cell L M))
  obtain ⟨v, hv, vA, vB⟩ := h
  refine ⟨v, hv, ?_, ?_⟩
  · intro l i
    have h1 := vA l i
    linarith
  · intro l
    have h1 := vB l
    linarith

/-- Paid rule of the joint design: answer the indexed A label on both shared symbols. -/
theorem indexed_cross_mem (L M : ℕ) {a y p α β : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (hy : p + (1 - p) * β = y) :
    ∃ v : Cell L M → ℝ, v ∈ paidSet (indexed L M a y p α hp α0 hα) ∧
      (∀ (l : Fin L) (i : Fin M), v (l, some i) = 1) ∧
      ∀ l : Fin L, v (l, none) = y - p := by
  have h := indexed_buy_mem L M hp α0 hα β0 hβ
    (fun (j : Fin M) (_ : Bool) => some j) (1 - a) 0
    (by
      intro l i
      have h1 : sure ((l, some i) : Cell L M) (l, some i) = 1 :=
        sure_self ((l, some i) : Cell L M)
      show (y - a) * sure ((l, some i) : Cell L M) (l, some i) +
        (1 - y) * sure ((l, some i) : Cell L M) (l, some i) = 1 - a
      rw [h1]
      ring)
    (by
      intro l j
      have h1 : sure ((l, some j) : Cell L M) (l, none) = 0 :=
        sure_other (cell_ne l j).symm
      exact h1)
  obtain ⟨v, hv, vA, vB⟩ := h
  refine ⟨v, hv, ?_, ?_⟩
  · intro l i
    have h1 := vA l i
    linarith
  · intro l
    have h1 := vB l
    linarith

/-- The paid optimum of the independent-index family is exactly y = p + (1 - p) / L. -/
theorem indexed_paid_optimum (L M : ℕ) {a y p α β : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (hy : p + (1 - p) * β = y) :
    IsGreatest (levels (paidSet (indexed L M a y p α hp α0 hα))) y := by
  have hq : Layered a y p := hp
  obtain ⟨_, _, _, p0, _⟩ := hq
  obtain ⟨v, hv, vA, vB⟩ := indexed_best_mem L M hp α0 hα β0 hβ hy
  constructor
  · refine ⟨v, hv, ?_⟩
    intro h
    obtain ⟨l, o⟩ := h
    cases o with
    | none => exact le_of_eq (vB l).symm
    | some i => exact le_of_eq (vA l i).symm
  · intro c hc
    obtain ⟨w, hw, floor⟩ := hc
    obtain ⟨g, hg, hgw⟩ := hw
    have h1 := indexed_paid_B_average L M hp α0 hα β0 hβ hy g hg w hgw
    have h2 : c ≤ ∑ l : Fin L, β * w (l, none) :=
      weighted_floor L β0 hβ c (fun l : Fin L => w (l, none)) (fun l => floor (l, none))
    have h3 := mul_nonneg p0 (crossMass_bounds α0 hα β0 hβ g hg).1
    linarith

/-- The joint design reaches t at rate r = (t - a) / (1 - a) whenever r * p ≤ y - t. -/
theorem indexed_joint_rate (L M : ℕ) {a y p α β t r : ℝ} (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (hy : p + (1 - p) * β = y) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (hr : r * (1 - a) = t - a) (room : r * p ≤ y - t) :
    r ∈ jointRates (unpaidSet (indexed L M a y p α hp α0 hα))
      (paidSet (indexed L M a y p α hp α0 hα)) t := by
  obtain ⟨u, hu, uA, uB⟩ := indexed_free_mem L M hp α0 hα β0 hβ hy
  obtain ⟨v, hv, vA, vB⟩ := indexed_cross_mem L M hp α0 hα β0 hβ hy
  refine ⟨r0, r1, u, hu, v, hv, ?_⟩
  intro h
  obtain ⟨l, o⟩ := h
  cases o with
  | none =>
    rw [uB l, vB l]
    linarith
  | some i =>
    rw [uA l i, vA l i]
    linarith

/-- Every floor-respecting rate s satisfies
    t - aM ≤ s * (y + (1 - y) * min 1 (η / p) - aM) with aM = a + (1 - a) / M. -/
theorem indexed_slack_rate (L M : ℕ) {a y p α β t η x s : ℝ} (hp : Layered a y p)
    (α0 : 0 ≤ α) (hα : (M : ℝ) * α = 1) (β0 : 0 ≤ β) (hβ : (L : ℝ) * β = 1)
    (hy : p + (1 - p) * β = y) (p0 : 0 < p)
    (hs : s ∈ slackRates (unpaidSet (indexed L M a y p α hp α0 hα))
      (paidSet (indexed L M a y p α hp α0 hα)) x y t η) :
    t - (a + (1 - a) * α) ≤
      s * (y + (1 - y) * min (1 : ℝ) (η / p) - (a + (1 - a) * α)) := by
  have hq : Layered a y p := hp
  obtain ⟨_, _, y1, _, _⟩ := hq
  obtain ⟨s0, s1, u, hu, v, hv, _, floorV, reach⟩ := hs
  obtain ⟨g, hg, hgv⟩ := hv
  have y2 : 0 ≤ 1 - y := by linarith
  have s2 : 0 ≤ 1 - s := by linarith
  have zA := indexed_paid_A_average L M hp α0 hα β0 hβ g hg v hgv
  have zB := indexed_paid_B_average L M hp α0 hα β0 hβ hy g hg v hgv
  have floor : y - η ≤ ∑ l : Fin L, β * v (l, none) :=
    weighted_floor L β0 hβ (y - η) (fun l : Fin L => v (l, none))
      (fun l => floorV (l, none))
  have z1 := (crossMass_bounds α0 hα β0 hβ g hg).2
  have z2 : crossMass α β g ≤ η / p := by
    have h1 : η / p * p = η := div_back η p p0.ne'
    have h2 : p * crossMass α β g ≤ p * (η / p) := by
      linarith only [h1, zB, floor]
    exact cancel_le p0 h2
  have z3 : crossMass α β g ≤ min (1 : ℝ) (η / p) := le_min z1 z2
  have capU : (∑ l : Fin L, β * (∑ i : Fin M, α * u (l, some i))) ≤
      a + (1 - a) * α := by
    have h1 : (∑ l : Fin L, β * (∑ i : Fin M, α * u (l, some i))) ≤
        ∑ _l : Fin L, β * (a + (1 - a) * α) :=
      Finset.sum_le_sum (fun l _ =>
        mul_le_mul_of_nonneg_left (indexed_unpaid_row L M hp α0 hα u hu l) β0)
    have h2 : ∑ _l : Fin L, β * (a + (1 - a) * α) = a + (1 - a) * α :=
      uniform_const L hβ (a + (1 - a) * α)
    linarith only [h1, h2]
  have row : ∀ l : Fin L, t ≤ (1 - s) * (∑ i : Fin M, α * u (l, some i)) +
      s * (∑ i : Fin M, α * v (l, some i)) := by
    intro l
    have h1 : ∀ i : Fin M, α * t ≤
        (1 - s) * (α * u (l, some i)) + s * (α * v (l, some i)) := by
      intro i
      have h2 := mul_le_mul_of_nonneg_left (reach (l, some i)) α0
      linarith only [h2]
    have h3 : (M : ℝ) * (α * t) ≤ (1 - s) * (∑ i : Fin M, α * u (l, some i)) +
        s * (∑ i : Fin M, α * v (l, some i)) :=
      fin_constraint M (α * t) s (fun i : Fin M => α * u (l, some i))
        (fun i : Fin M => α * v (l, some i)) h1
    have h4 : (M : ℝ) * (α * t) = t := by rw [← mul_assoc, hα, one_mul]
    linarith only [h3, h4]
  have whole : t ≤ (1 - s) * (∑ l : Fin L, β * (∑ i : Fin M, α * u (l, some i))) +
      s * (∑ l : Fin L, β * (∑ i : Fin M, α * v (l, some i))) := by
    have h1 : ∀ l : Fin L, β * t ≤ (1 - s) * (β * (∑ i : Fin M, α * u (l, some i))) +
        s * (β * (∑ i : Fin M, α * v (l, some i))) := by
      intro l
      have h2 := mul_le_mul_of_nonneg_left (row l) β0
      linarith only [h2]
    have h3 : (L : ℝ) * (β * t) ≤
        (1 - s) * (∑ l : Fin L, β * (∑ i : Fin M, α * u (l, some i))) +
          s * (∑ l : Fin L, β * (∑ i : Fin M, α * v (l, some i))) :=
      fin_constraint L (β * t) s
        (fun l : Fin L => β * (∑ i : Fin M, α * u (l, some i)))
        (fun l : Fin L => β * (∑ i : Fin M, α * v (l, some i))) h1
    have h4 : (L : ℝ) * (β * t) = t := by rw [← mul_assoc, hβ, one_mul]
    linarith only [h3, h4]
  have e1 := mul_le_mul_of_nonneg_left capU s2
  have e2 := mul_le_mul_of_nonneg_left zA s0
  have e3 := mul_le_mul_of_nonneg_left z3 (mul_nonneg s0 y2)
  linarith only [whole, e1, e2, e3]

/-! Ordered choices of the parameters: first L, then a, then M. -/

theorem small_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (α : ℝ), 0 < N ∧ 0 < α ∧ (N : ℝ) * α = 1 ∧ α < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have h1 : 0 < 1 / ε := div_pos one_pos hε
  have h2 : (0 : ℝ) < (N : ℝ) := lt_trans h1 hN
  have h3 : 1 / (N : ℝ) * (N : ℝ) = 1 := div_back 1 (N : ℝ) h2.ne'
  have h4 : 1 / ε * ε = 1 := div_back 1 ε hε.ne'
  have h5 : 0 < 1 / (N : ℝ) := div_pos one_pos h2
  have h6 : (N : ℝ) * (1 / (N : ℝ)) = 1 := (mul_comm _ _).trans h3
  have h7 : 1 / ε * ε < (N : ℝ) * ε := mul_lt_mul_of_pos_right hN hε
  have h8 : (N : ℝ) * (1 / (N : ℝ)) < (N : ℝ) * ε := by
    rw [h6]
    rw [h4] at h7
    exact h7
  exact ⟨N, 1 / (N : ℝ), by exact_mod_cast h2, h5, h6, cancel_lt h2 h8⟩

theorem small_gap {A B g K : ℝ} (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) (hK : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ A ∧ δ ≤ B ∧ K * δ < g := by
  have k1 : 0 < K + 1 := by linarith
  obtain ⟨X, hX⟩ := exists_quotient g (K + 1) k1.ne'
  have X0 : 0 < X := positive_factor k1 (by rw [hX]; exact hg)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min A (min B X) := ⟨_, rfl⟩
  have h1 : 0 < δ := by
    rw [hδ]
    exact lt_min hA (lt_min hB X0)
  have h2 : δ ≤ A := by
    rw [hδ]
    exact min_le_left _ _
  have h3 : δ ≤ B := by
    rw [hδ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have h4 : δ ≤ X := by
    rw [hδ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have h5 := mul_le_mul_of_nonneg_left h4 hK
  exact ⟨δ, h1, h2, h3, by linarith⟩

theorem clip_scale {η p y : ℝ} (p0 : 0 < p) (py : p ≤ y) :
    p * min (1 : ℝ) (η / p) ≤ y * min (1 : ℝ) (η / y) := by
  have y0 : 0 < y := lt_of_lt_of_le p0 py
  have h1 : p * min (1 : ℝ) (η / p) ≤ p * 1 :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) p0.le
  have h2 : p * min (1 : ℝ) (η / p) ≤ p * (η / p) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) p0.le
  have h3 : p * (η / p) = η := (mul_comm _ _).trans (div_back η p p0.ne')
  have h4 : y * (η / y) = η := (mul_comm _ _).trans (div_back η y y0.ne')
  rcases le_total (1 : ℝ) (η / y) with h | h
  · have e : min (1 : ℝ) (η / y) = 1 := min_eq_left h
    rw [e]
    linarith
  · have e : min (1 : ℝ) (η / y) = η / y := min_eq_right h
    rw [e, h4]
    rw [h3] at h2
    exact h2

/-- A row count L with 1 / L below y * g, and the mass p solving p + (1 - p) / L = y. -/
theorem rows_choice {y g : ℝ} (y0 : 0 < y) (y1 : y < 1) (g0 : 0 < g) (g1 : g ≤ 1) :
    ∃ (L : ℕ) (β p : ℝ), 0 < L ∧ 0 ≤ β ∧ (L : ℝ) * β = 1 ∧ 0 < p ∧ p ≤ 1 ∧
      p + (1 - p) * β = y ∧ p ≤ y ∧ y - p ≤ β ∧ β < y * g := by
  obtain ⟨L, β, L0, β0, hβ, βs⟩ := small_weight (mul_pos y0 g0)
  have βy : β < y := by
    have h1 : y * g ≤ y * 1 := mul_le_mul_of_nonneg_left g1 y0.le
    linarith only [h1, βs]
  have β1 : 0 < 1 - β := by linarith only [βy, y1]
  obtain ⟨p, hp⟩ := exists_quotient (y - β) (1 - β) β1.ne'
  have p0 : 0 < p := positive_factor β1 (by rw [hp]; linarith only [βy])
  have p1 : p ≤ 1 := by
    have h1 : (1 - β) * p ≤ (1 - β) * 1 := by linarith only [hp, y1]
    exact cancel_le β1 h1
  have s0 : 0 ≤ (1 - p) * β := mul_nonneg (sub_nonneg.mpr p1) β0.le
  have s1 : 0 ≤ p * β := mul_nonneg p0.le β0.le
  have hy : p + (1 - p) * β = y := by linarith only [hp]
  have py : p ≤ y := by linarith only [hy, s0]
  have near : y - p ≤ β := by linarith only [hy, s1]
  exact ⟨L, β, p, L0, β0.le, hβ, p0, p1, hy, py, near, βs⟩

/-- Replacing the clipped slack ratio at y by the one at p keeps the strict gain. Here m and
    n stand for min 1 (η / y) and min 1 (η / p). -/
theorem rows_algebra {t y K p β m n : ℝ} (t0 : 0 ≤ t) (d0 : 0 ≤ y - t) (hK : 0 ≤ K)
    (y1 : 0 ≤ 1 - y) (py : 0 ≤ y - p) (near : y - p ≤ β) (scale : p * n ≤ y * m)
    (small : β < y * (1 - t - K * (y - t + (1 - y) * m))) :
    p * (K * (y - t + (1 - y) * n)) < p * (1 - t) := by
  have h2 : 0 ≤ K * (y - t) * (y - p) := mul_nonneg (mul_nonneg hK d0) py
  have h3 : K * (1 - y) * (p * n) ≤ K * (1 - y) * (y * m) :=
    mul_le_mul_of_nonneg_left scale (mul_nonneg hK y1)
  have h4 : 0 ≤ (y - p) * t := mul_nonneg py t0
  linarith only [h2, h3, h4, near, small]

/-- The private mass a is taken close enough to t. -/
theorem columns_private {t y c K : ℝ} (t0 : 0 < t) (hty : t < y) (y1 : y < 1)
    (hK : 0 ≤ K) (gain : K * (y - t + c) < 1 - t) :
    ∃ a : ℝ, 0 ≤ a ∧ a < t ∧ t - a ≤ (y - t) * (1 - t) ∧
      0 < 1 - a - K * (y + c - a) := by
  have d0 : 0 < y - t := sub_pos.mpr hty
  have e0 : 0 < 1 - t := by linarith only [hty, y1]
  have g0 : 0 < 1 - t - K * (y - t + c) := sub_pos.mpr gain
  obtain ⟨δ, δ0, δt, δy, δK⟩ := small_gap t0 (mul_pos d0 e0) g0 hK
  have h1 : 0 ≤ t - δ := by linarith only [δt]
  have h2 : t - δ < t := by linarith only [δ0]
  have h3 : t - (t - δ) ≤ (y - t) * (1 - t) := by linarith only [δy]
  have h4 : 0 < 1 - (t - δ) - K * (y + c - (t - δ)) := by linarith only [δ0, δK]
  exact ⟨t - δ, h1, h2, h3, h4⟩

/-- The joint rate r = (t - a) / (1 - a) and its room condition. -/
theorem columns_rate {t y a p : ℝ} (hat : a < t) (t1 : t < 1) (d0 : 0 ≤ y - t)
    (near : t - a ≤ (y - t) * (1 - t)) (p1 : p ≤ 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r * (1 - a) = t - a ∧ r * p ≤ y - t := by
  have a1 : 0 < 1 - a := by linarith only [hat, t1]
  have ta : 0 < t - a := sub_pos.mpr hat
  obtain ⟨r, hr⟩ := exists_quotient (t - a) (1 - a) a1.ne'
  have r0 : 0 < r := positive_factor a1 (by rw [hr]; exact ta)
  have r1 : r ≤ 1 := by
    have h1 : (1 - a) * r ≤ (1 - a) * 1 := by linarith only [hr, t1]
    exact cancel_le a1 h1
  have r2 : r ≤ y - t := by
    have h1 : 0 ≤ (y - t) * (t - a) := mul_nonneg d0 ta.le
    have h2 : (1 - a) * r ≤ (1 - a) * (y - t) := by linarith only [hr, near, h1]
    exact cancel_le a1 h2
  have room : r * p ≤ y - t := by
    have h1 : r * p ≤ r * 1 := mul_le_mul_of_nonneg_left p1 r0.le
    linarith only [h1, r2]
  exact ⟨r, r0.le, r1, hr, room⟩

/-- Once α = 1 / M is small, the unpaid cap stays below t and the strict gain survives.
    Here D stands for y + c. -/
theorem columns_size {t a α K D : ℝ} (a0 : 0 ≤ a) (a1 : 0 ≤ 1 - a) (ta : 0 ≤ t - a)
    (hK : 0 ≤ K) (α0 : 0 ≤ α) (kd : 0 ≤ K * (D - a))
    (small : α < (t - a) * (1 - a - K * (D - a))) :
    a + (1 - a) * α < t ∧
      K * ((t - a) * (D - (a + (1 - a) * α))) <
        (t - (a + (1 - a) * α)) * (1 - a) := by
  have f0 : 0 ≤ (1 - a) * α := mul_nonneg a1 α0
  have f1 : 0 ≤ a * α := mul_nonneg a0 α0
  have f2 : 0 ≤ a * ((1 - a) * α) := mul_nonneg a0 f0
  have f3 : 0 ≤ K * ((t - a) * ((1 - a) * α)) := mul_nonneg hK (mul_nonneg ta f0)
  have f4 : 0 ≤ (t - a) * (K * (D - a)) := mul_nonneg ta kd
  have f5 : 0 ≤ (t - a) * a := mul_nonneg ta a0
  constructor
  · linarith only [small, f1, f4, f5]
  · linarith only [small, f1, f2, f3]

/-- Choice of the number of rows L and of p with p + (1 - p) / L = y. -/
theorem index_rows {t η y K : ℝ} (hη : 0 < η) (t0 : 0 < t) (hty : t < y) (y1 : y < 1)
    (hK : 0 ≤ K) (gain : K * (y - t + (1 - y) * min (1 : ℝ) (η / y)) < 1 - t) :
    ∃ (L : ℕ) (β p : ℝ), 0 < L ∧ 0 ≤ β ∧ (L : ℝ) * β = 1 ∧ 0 < p ∧ p ≤ 1 ∧
      p + (1 - p) * β = y ∧
      K * (y - t + (1 - y) * min (1 : ℝ) (η / p)) < 1 - t := by
  have y0 : 0 < y := lt_trans t0 hty
  have y2 : 0 < 1 - y := sub_pos.mpr y1
  have d0 : 0 < y - t := sub_pos.mpr hty
  have m0 : 0 < min (1 : ℝ) (η / y) := lt_min one_pos (div_pos hη y0)
  have w0 : 0 ≤ y - t + (1 - y) * min (1 : ℝ) (η / y) :=
    add_nonneg d0.le (mul_nonneg y2.le m0.le)
  have g0 : 0 < 1 - t - K * (y - t + (1 - y) * min (1 : ℝ) (η / y)) := sub_pos.mpr gain
  have g1 : 1 - t - K * (y - t + (1 - y) * min (1 : ℝ) (η / y)) ≤ 1 := by
    have h1 := mul_nonneg hK w0
    linarith only [h1, t0]
  obtain ⟨L, β, p, L0, β0, hβ, p0, p1, hy, py, near, small⟩ := rows_choice y0 y1 g0 g1
  have scale : p * min (1 : ℝ) (η / p) ≤ y * min (1 : ℝ) (η / y) := clip_scale p0 py
  have h6 : p * (K * (y - t + (1 - y) * min (1 : ℝ) (η / p))) < p * (1 - t) :=
    rows_algebra t0.le d0.le hK y2.le (sub_nonneg.mpr py) near scale small
  exact ⟨L, β, p, L0, β0, hβ, p0, p1, hy, cancel_lt p0 h6⟩

/-- Choice of the private mass a close to t, and then of the number of columns M. -/
theorem index_columns {t y c p K : ℝ} (t0 : 0 < t) (hty : t < y) (y1 : y < 1)
    (hK : 0 ≤ K) (c0 : 0 ≤ c) (p1 : p ≤ 1) (gain : K * (y - t + c) < 1 - t) :
    ∃ (M : ℕ) (a α r : ℝ), 0 ≤ a ∧ a < t ∧ 0 ≤ α ∧ (M : ℝ) * α = 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
      r * (1 - a) = t - a ∧ r * p ≤ y - t ∧ a + (1 - a) * α < t ∧
      K * ((t - a) * (y + c - (a + (1 - a) * α))) <
        (t - (a + (1 - a) * α)) * (1 - a) := by
  have t1 : t < 1 := lt_trans hty y1
  obtain ⟨a, a0, hat, near, g1⟩ := columns_private t0 hty y1 hK gain
  have ta : 0 < t - a := sub_pos.mpr hat
  have a1 : 0 < 1 - a := by linarith only [hat, t1]
  obtain ⟨M, α, _, α0, hα, small⟩ := small_weight (mul_pos ta g1)
  obtain ⟨r, r0, r1, hr, room⟩ := columns_rate hat t1 (sub_nonneg.mpr hty.le) near p1
  have da : 0 ≤ y + c - a := by linarith only [hat, hty, c0]
  have kd : 0 ≤ K * (y + c - a) := mul_nonneg hK da
  obtain ⟨level, big⟩ := columns_size a0 a1.le ta.le hK α0.le kd small
  exact ⟨M, a, α, r, a0, hat, α0.le, hα, r0, r1, hr, room, level, big⟩

theorem index_compare {K j r s a t e D : ℝ} (hK : 0 ≤ K) (a1 : 0 < 1 - a) (D0 : 0 < D)
    (j0 : 0 < j) (hjr : j ≤ r) (hr : r * (1 - a) = t - a) (slack : t - e ≤ s * D)
    (big : K * ((t - a) * D) < (t - e) * (1 - a)) : K < s / j := by
  have h1 := mul_le_mul_of_nonneg_left hjr (mul_nonneg (mul_nonneg hK D0.le) a1.le)
  have h2 : K * D * (r * (1 - a)) = K * D * (t - a) := by rw [hr]
  have h3 := mul_le_mul_of_nonneg_left slack a1.le
  have h4 : (D * (1 - a)) * (K * j) < (D * (1 - a)) * s := by linarith
  have h5 : K * j < s := cancel_lt (mul_pos D0 a1) h4
  have h6 : s / j * j = s := div_back s j j0.ne'
  have h7 : j * K < j * (s / j) := by linarith
  exact cancel_lt j0 h7

/-- For every paid level y between t and 1, each K below
    (1 - t) / (y - t + (1 - y) * min 1 (η / y)) is exceeded by a finite member of the
    independent-index family whose paid optimum is exactly y. -/
theorem indexed_lower {t η y K : ℝ} (hη : 0 < η) (t0 : 0 < t) (hty : t < y) (y1 : y < 1)
    (hK : 0 ≤ K) (gain : K * (y - t + (1 - y) * min (1 : ℝ) (η / y)) < 1 - t) :
    ∃ (L M : ℕ) (a p α : ℝ) (hp : Layered a y p) (α0 : 0 ≤ α) (hα : (M : ℝ) * α = 1)
      (ρ : ℝ), 0 < L ∧
      IsGreatest (levels (paidSet (indexed L M a y p α hp α0 hα))) y ∧
      Penalty (unpaidSet (indexed L M a y p α hp α0 hα))
        (paidSet (indexed L M a y p α hp α0 hα)) t η ρ ∧ K < ρ := by
  obtain ⟨L, β, p, L0, β0, hβ, p0, p1, hy, gp⟩ := index_rows hη t0 hty y1 hK gain
  have m0 : 0 < min (1 : ℝ) (η / p) := lt_min one_pos (div_pos hη p0)
  have c0 : 0 ≤ (1 - y) * min (1 : ℝ) (η / p) := mul_nonneg (by linarith) m0.le
  obtain ⟨M, a, α, r, a0, hat, α0, hα, r0, r1, hr, room, level, big⟩ :=
    index_columns t0 hty y1 hK c0 p1 gp
  have hp : Layered a y p := ⟨a0, by linarith, y1.le, p0.le, p1⟩
  have ne : Nonempty (Cell L M) := ⟨(⟨0, L0⟩, none)⟩
  obtain ⟨⟨x, hx⟩, _⟩ := optima_attained (indexed L M a y p α hp α0 hα)
  have hw := indexed_paid_optimum L M hp α0 hα β0 hβ hy
  have hxt : x < t :=
    lt_of_le_of_lt (indexed_unpaid_level L M hp α0 hα ⟨0, L0⟩ hx.1) level
  obtain ⟨⟨j, hj⟩, ⟨s, hs⟩⟩ :=
    rates_attained (indexed L M a y p α hp α0 hα) hη.le hx.1 hw.1 hty.le
  have j0 : 0 < j := joint_positive hx hxt hj.1
  have hjr : j ≤ r := hj.2 (indexed_joint_rate L M hp α0 hα β0 hβ hy r0 r1 hr room)
  have slack := indexed_slack_rate L M hp α0 hα β0 hβ hy p0 hs.1
  have a1 : 0 < 1 - a := by linarith only [hat, hty, y1]
  have D0 : 0 < y + (1 - y) * min (1 : ℝ) (η / p) - (a + (1 - a) * α) := by
    linarith only [c0, level, hty]
  have gap : K < s / j := index_compare hK a1 D0 j0 hjr hr slack big
  exact ⟨L, M, a, p, α, hp, α0, hα, s / j, L0, hw,
    ⟨x, y, j, s, hx, hw, hxt, hty.le, hj, hs, rfl⟩, gap⟩

/-- Penalties realized by the independent-index family, with all optima attained. -/
def indexRatios (t η : ℝ) : Set ℝ :=
  setOf (fun ρ : ℝ => ∃ (L M : ℕ) (a y p α : ℝ) (hp : Layered a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1), 0 < L ∧
    Penalty (unpaidSet (indexed L M a y p α hp α0 hα))
      (paidSet (indexed L M a y p α hp α0 hα)) t η ρ)

theorem sup_of_witnesses {R : Set ℝ} {N D : ℝ} (hN : 0 < N) (hD : 0 < D)
    (up : ∀ ρ : ℝ, ρ ∈ R → ρ ≤ N / D)
    (low : ∀ K : ℝ, 0 ≤ K → K * D < N → ∃ ρ : ℝ, ρ ∈ R ∧ K < ρ) :
    IsLUB R (N / D) := by
  constructor
  · intro ρ hρ
    exact up ρ hρ
  · intro b hb
    obtain ⟨ρ0, h0, h1⟩ := low 0 (le_refl (0 : ℝ)) (by linarith)
    have b0 : 0 ≤ b := by
      have h2 : ρ0 ≤ b := hb h0
      linarith
    rcases lt_or_ge b (N / D) with h3 | h3
    · exfalso
      have h4 : N / D * D = N := div_back N D hD.ne'
      have h5 : b * D < N := by
        have h6 := mul_lt_mul_of_pos_right h3 hD
        linarith
      obtain ⟨ρ1, h7, h8⟩ := low b b0 h5
      have h9 : ρ1 ≤ b := hb h7
      linarith
    · exact h3

/-- At targets at or below the slack η = z * z the independent-index family alone attains
    the sharp envelope. The paid level is z itself. -/
theorem index_low_law {t z : ℝ} (z0 : 0 < z) (z1 : z < 1) (t0 : 0 < t)
    (htz : t ≤ z * z) :
    IsLUB (indexRatios t (z * z)) ((1 - t) / (2 * z - z * z - t)) := by
  have hzz : z * z < z := by
    have h1 := mul_lt_mul_of_pos_right z1 z0
    linarith
  have tz : t < z := lt_of_le_of_lt htz hzz
  have hN : 0 < 1 - t := by linarith
  have hD : 0 < 2 * z - z * z - t := by linarith
  apply sup_of_witnesses hN hD
  · intro ρ hρ
    obtain ⟨L, M, a, y, p, α, hp, α0, hα, L0, hP⟩ := hρ
    obtain ⟨x, w, j, s, hx, hw, hxt, hwt, hj, hs, e⟩ := hP
    have ne : Nonempty (Cell L M) := ⟨(⟨0, L0⟩, none)⟩
    rw [e]
    exact low_slack_law (indexed L M a y p α hp α0 hα) z0 z1 htz hx hw hxt hwt
      hj.isGLB hs.isGLB
  · intro K hK gain
    have h1 : min (1 : ℝ) (z * z / z) ≤ z := by
      have h2 : z * z / z * z = z * z := div_back (z * z) z z0.ne'
      have h3 : z * (z * z / z) ≤ z * z := le_of_eq ((mul_comm _ _).trans h2)
      exact le_trans (min_le_right _ _) (cancel_le z0 h3)
    have h4 : (1 - z) * min (1 : ℝ) (z * z / z) ≤ (1 - z) * z :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h5 : K * (z - t + (1 - z) * min (1 : ℝ) (z * z / z)) ≤
        K * (z - t + (1 - z) * z) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    have h6 : K * (z - t + (1 - z) * min (1 : ℝ) (z * z / z)) < 1 - t := by linarith
    obtain ⟨L, M, a, p, α, hp, α0, hα, ρ, L0, _, hP, hρ⟩ :=
      indexed_lower (mul_pos z0 z0) t0 tz z1 hK h6
    exact ⟨ρ, ⟨L, M, a, z, p, α, hp, α0, hα, L0, hP⟩, hρ⟩

/-- Letting the paid level decrease to t, the same family exceeds every K with K * η < t. -/
theorem index_high_lower {t η K : ℝ} (hη : 0 < η) (t0 : 0 < t) (t1 : t < 1) (hK : 0 ≤ K)
    (gain : K * η < t) : ∃ ρ : ℝ, ρ ∈ indexRatios t η ∧ K < ρ := by
  have c0 : 0 < 1 - t := by linarith
  obtain ⟨Q, hQ⟩ := exists_quotient η t t0.ne'
  have Q0 : 0 < Q := positive_factor t0 (by rw [hQ]; exact hη)
  have h1 : K * (Q * t) = K * η := by rw [hQ]
  have h2 : K * Q < 1 := by
    have h3 : t * (K * Q) < t * 1 := by linarith only [h1, gain]
    exact cancel_lt t0 h3
  have h4 : 0 < (1 - t) * (1 - K * Q) := mul_pos c0 (by linarith)
  obtain ⟨δ, δ0, δ1, _, δK⟩ := small_gap (half_pos c0) one_pos h4 hK
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = t + δ := ⟨_, rfl⟩
  have y0 : 0 < y := by linarith
  have y1 : y < 1 := by linarith
  have hty : t < y := by linarith
  have h7 : 0 ≤ Q * (y - t) := mul_nonneg Q0.le (by linarith)
  have h5 : min (1 : ℝ) (η / y) ≤ Q := by
    have h6 : y * (η / y) = η := (mul_comm _ _).trans (div_back η y y0.ne')
    have h8 : y * (η / y) ≤ y * Q := by
      rw [h6]
      linarith
    exact le_trans (min_le_right _ _) (cancel_le y0 h8)
  have h9 : (1 - y) * min (1 : ℝ) (η / y) ≤ (1 - y) * Q :=
    mul_le_mul_of_nonneg_left h5 (by linarith)
  have h11 : y - t + (1 - y) * min (1 : ℝ) (η / y) ≤ δ + (1 - t) * Q := by
    linarith only [h7, h9, hy]
  have h12 := mul_le_mul_of_nonneg_left h11 hK
  have h13 : K * (y - t + (1 - y) * min (1 : ℝ) (η / y)) < 1 - t := by
    linarith only [h12, δK]
  obtain ⟨L, M, a, p, α, hp, α0, hα, ρ, L0, _, hP, hρ⟩ :=
    indexed_lower hη t0 hty y1 hK h13
  exact ⟨ρ, ⟨L, M, a, y, p, α, hp, α0, hα, L0, hP⟩, hρ⟩

/-- On the range 1 - t + η ≤ t the independent-index family alone has supremum t / η. -/
theorem index_high_law {t η : ℝ} (hη : 0 < η) (t1 : t < 1) (range : 1 - t + η ≤ t) :
    IsLUB (indexRatios t η) (t / η) := by
  have hηt : η < t := by linarith
  have t0 : 0 < t := lt_trans hη hηt
  apply sup_of_witnesses t0 hη
  · intro ρ hρ
    obtain ⟨L, M, a, y, p, α, hp, α0, hα, L0, hP⟩ := hρ
    obtain ⟨x, w, j, s, hx, hw, hxt, hwt, hj, hs, e⟩ := hP
    have ne : Nonempty (Cell L M) := ⟨(⟨0, L0⟩, none)⟩
    have h1 := target_slack_law (indexed L M a y p α hp α0 hα) hη hηt t1 hx hw hxt hwt
      hj.isGLB hs.isGLB
    have h2 : max t (1 - t + η) = t := max_eq_left range
    rw [h2] at h1
    rw [e]
    exact h1
  · intro K hK gain
    exact index_high_lower hη t0 t1 hK gain

-/

end SeparateSlack


/-! Corollary of the explicit conversion at the attained minimum. The threshold form, the
    two cases of the question and the full target at zero slack follow. The remaining drafts are
    set aside as one block of text and are not compiled.
    No indexed prior theorem is used or adapted in this part. -/

namespace SeparateSlack

/-- The sharper ratio at the attained minima. If some optimal joint policy has an unpaid rule
    that meets the unpaid floor, then s / j is at most (1 - t) / D with
    D = y - t + b * (1 - y) and b = min 1 (η / y). -/
theorem eligible_minimum_ratio {H W O Z A : Type} [Fintype W] [Fintype A] [nH : Nonempty H]
    (E : Experiment H W O Z A) {x y t η b D j s : ℝ} {u v : H → ℝ}
    (hη : 0 < η) (t1 : t < 1)
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y) (hxt : x < t) (hty : t ≤ y)
    (hj : IsLeast (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s)
    (hb : b = min (1 : ℝ) (η / y)) (hD : D = y - t + b * (1 - y))
    (hu : u ∈ unpaidSet E) (hv : v ∈ paidSet E)
    (floorU : ∀ h, x - η ≤ u h)
    (hq : ∀ h, t ≤ (1 - j) * u h + j * v h) :
    0 < j ∧ 0 < D ∧ s / j ≤ (1 - t) / D := by
  have j0 : 0 < j := joint_positive hx hxt hj.1
  have x0 : 0 ≤ x := by
    have mem : (0 : ℝ) ∈ levels (unpaidSet E) :=
      ⟨u, hu, fun h => (unpaid_bounds E u hu h).1⟩
    exact hx.2 mem
  have y0 : 0 < y := by linarith only [x0, hxt, hty]
  have j1 : j ≤ 1 := by
    obtain ⟨_, q1, _⟩ := hj.1
    exact q1
  obtain ⟨w, hw, best⟩ := hy.1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = j * (1 - t) / (j * (1 - t) + (1 - j) * D) := ⟨_, rfl⟩
  obtain ⟨_, _, _, _, mem, D0, bound⟩ :=
    eligible_conversion E hη y0 t1 hty j0.le j1 hb hD hr hu hv hw best floorU hq
  have h1 : s ≤ r := hs.2 mem
  have h2 : s * D ≤ r * D := mul_le_mul_of_nonneg_right h1 D0.le
  exact ⟨j0, D0, ratio_bound j0 D0 (le_trans h2 bound)⟩

/-- Below the threshold in the question the sharper ratio holds with no eligibility premise. -/
theorem threshold_ratio {H W O Z A : Type} [Fintype W] [Fintype A] [nH : Nonempty H]
    (E : Experiment H W O Z A) {x y t η j s : ℝ} (hη : 0 < η) (t1 : t < 1)
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y) (hxt : x < t) (hty : t ≤ y)
    (hj : IsLeast (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s)
    (j1 : j < 1) (small : j * (1 - t) / (1 - j) ≤ η) :
    s / j ≤ (1 - t) / (y - t + min (1 : ℝ) (η / y) * (1 - y)) := by
  obtain ⟨q0, _, u, hu, v, hv, reach⟩ := hj.1
  have floorU : ∀ h, x - η ≤ u h := fun h =>
    joint_rule_eligible q0 j1 (paid_bounds E v hv h).2 hxt small (reach h)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min (1 : ℝ) (η / y) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = y - t + b * (1 - y) := ⟨_, rfl⟩
  obtain ⟨_, _, bound⟩ :=
    eligible_minimum_ratio E hη t1 hx hy hxt hty hj hs hb hD hu hv floorU reach
  rw [hD, hb] at bound
  exact bound

/-- The two cases of the question at the attained minima, with j = 1 included. Either the joint
    rate lies below the threshold and the sharper ratio holds, or the joint rate exceeds
    η / (1 - t + η) and the ratio is at most (1 - t + η) / η. -/
theorem threshold_dichotomy {H W O Z A : Type} [Fintype W] [Fintype A] [nH : Nonempty H]
    (E : Experiment H W O Z A) {x y t η j s : ℝ} (hη : 0 < η) (t1 : t < 1)
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y) (hxt : x < t) (hty : t ≤ y)
    (hj : IsLeast (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s) :
    (j < 1 ∧ j * (1 - t) / (1 - j) ≤ η ∧
        s / j ≤ (1 - t) / (y - t + min (1 : ℝ) (η / y) * (1 - y))) ∨
      (η / (1 - t + η) < j ∧ s / j ≤ (1 - t + η) / η) := by
  have j0 : 0 < j := joint_positive hx hxt hj.1
  have c0 : 0 < 1 - t + η := by linarith only [hη, t1]
  have s1 : s ≤ 1 := by
    obtain ⟨_, h1, _⟩ := hs.1
    exact h1
  have hlarge : η / (1 - t + η) < j → s / j ≤ (1 - t + η) / η := by
    intro h1
    have h2 : η / (1 - t + η) * (1 - t + η) < j * (1 - t + η) :=
      mul_lt_mul_of_pos_right h1 c0
    rw [div_back η (1 - t + η) c0.ne'] at h2
    have h3 : s * η ≤ 1 * η := mul_le_mul_of_nonneg_right s1 hη.le
    have h4 : s * η ≤ j * (1 - t + η) := by linarith only [h2, h3]
    exact ratio_bound j0 hη h4
  by_cases j1 : j < 1
  · by_cases small : j * (1 - t) / (1 - j) ≤ η
    · exact Or.inl ⟨j1, small, threshold_ratio E hη t1 hx hy hxt hty hj hs j1 small⟩
    · have h1 : η / (1 - t + η) < j :=
        complementary_threshold hη t1.le j1 (not_le.mp small)
      exact Or.inr ⟨h1, hlarge h1⟩
  · have h1 : η / (1 - t + η) < j := by
      have h2 : 1 ≤ j := not_lt.mp j1
      have h3 : (1 - t + η) * (η / (1 - t + η)) = η :=
        (mul_comm (1 - t + η) (η / (1 - t + η))).trans (div_back η (1 - t + η) c0.ne')
      have h4 : (1 - t + η) * 1 ≤ (1 - t + η) * j := mul_le_mul_of_nonneg_left h2 c0.le
      have h5 : (1 - t + η) * (η / (1 - t + η)) < (1 - t + η) * j := by
        rw [h3]
        linarith only [h4, t1]
      exact cancel_lt c0 h5
    exact Or.inr ⟨h1, hlarge h1⟩

/-- At target one both minimal purchase rates equal one for every slack, including zero. -/
theorem full_target_minima {H W O Z A : Type} [Fintype W] [Fintype A]
    (E : Experiment H W O Z A) {x y η : ℝ} (hη : 0 ≤ η)
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y) (hxt : x < 1) (hty : 1 ≤ y) :
    IsLeast (jointRates (unpaidSet E) (paidSet E) 1) 1 ∧
      IsLeast (slackRates (unpaidSet E) (paidSet E) x y 1 η) 1 := by
  have force : ∀ q : ℝ, q ∈ jointRates (unpaidSet E) (paidSet E) 1 → 1 ≤ q := by
    intro q hq
    obtain ⟨q0, q1, u, hu, v, hv, reach⟩ := hq
    have either : q < 1 ∨ 1 ≤ q := by
      by_cases big : (1 : ℝ) ≤ q
      · exact Or.inr big
      · exact Or.inl (not_le.mp big)
    rcases either with hlt | hge
    · exfalso
      have low : ∀ h, 1 ≤ u h := by
        intro h
        have h1 := reach h
        have h2 := (paid_bounds E v hv h).2
        have h3 := mul_le_mul_of_nonneg_left h2 q0
        have h4 : 0 < 1 - q := by linarith only [hlt]
        have h5 : (1 - q) * 1 ≤ (1 - q) * u h := by linarith only [h1, h3]
        exact cancel_le h4 h5
      have mem : (1 : ℝ) ∈ levels (unpaidSet E) := ⟨u, hu, low⟩
      have h6 : 1 ≤ x := hx.2 mem
      linarith only [h6, hxt]
    · exact hge
  have sub : ∀ r : ℝ, r ∈ slackRates (unpaidSet E) (paidSet E) x y 1 η →
      r ∈ jointRates (unpaidSet E) (paidSet E) 1 := by
    intro r hr
    obtain ⟨r0, r1, u, hu, v, hv, _, _, reach⟩ := hr
    exact ⟨r0, r1, u, hu, v, hv, reach⟩
  obtain ⟨u, hu, floorU⟩ := hx.1
  obtain ⟨v, hv, floorV⟩ := hy.1
  have pay : (1 : ℝ) ∈ slackRates (unpaidSet E) (paidSet E) x y 1 η := by
    refine ⟨zero_le_one, le_refl (1 : ℝ), u, hu, v, hv, ?_, ?_, ?_⟩
    · intro h
      have h1 := floorU h
      linarith only [h1, hη]
    · intro h
      have h1 := floorV h
      linarith only [h1, hη]
    · intro h
      have h1 := floorV h
      linarith only [h1, hty]
  refine ⟨⟨sub 1 pay, ?_⟩, ⟨pay, ?_⟩⟩
  · intro q hq
    exact force q hq
  · intro r hr
    exact force r (sub r hr)

/- Set aside. The text from here to the closing marker at the end of this part is not compiled.
   It drafts the symbolic rates of the numerical family, the absolute savings with a fixed
   noiseless bit and the independent-index family. None of its statements is claimed as checked.

/-- Symbolic joint rate of the numerical family at target 1/2. With N = 2 * M indices the
    attained minimum j solves j * (N + 1) = 2 * N * e - 1. The condition room says that the
    unpaid weight w = 1 - (1 + j) / (N * (1 - j)) is nonnegative. -/
theorem family_joint_rate (M : ℕ) {e j : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2)
    (M0 : 0 < (M : ℝ)) (j0 : 0 ≤ j)
    (hj : j * (2 * (M : ℝ) + 1) = 2 * (2 * (M : ℝ)) * e - 1)
    (room : 1 + j ≤ 2 * (M : ℝ) * (1 - j)) :
    IsLeast (jointRates (unpaidSet (witness M e h0 h1)) (paidSet (witness M e h0 h1))
      (1 / 2)) j := by
  have N0 : 0 < 2 * (M : ℝ) := by linarith only [M0]
  constructor
  · obtain ⟨α, hα⟩ := exists_quotient 1 (2 * (M : ℝ)) N0.ne'
    have α0 : 0 < α := positive_factor N0 (by rw [hα]; exact one_pos)
    have total : 2 * (M : ℝ) * α = 1 := (mul_comm _ _).trans hα
    have j1 : 0 < 1 - j := positive_factor N0 (by linarith only [room, j0])
    obtain ⟨w, hw⟩ := exists_quotient (1 - j - (1 + j) * α) (1 - j) j1.ne'
    have e1 : α * (1 + j) ≤ α * (2 * (M : ℝ) * (1 - j)) :=
      mul_le_mul_of_nonneg_left room α0.le
    have e2 : α * (2 * (M : ℝ) * (1 - j)) = 1 - j := by
      rw [← mul_assoc, hα, one_mul]
    have e3 : 0 ≤ (1 + j) * α := mul_nonneg (by linarith only [j0]) α0.le
    have w0 : 0 ≤ w := cancel_le j1 (by linarith only [e1, e2, hw])
    have w1 : w ≤ 1 := cancel_le j1 (by linarith only [e3, hw])
    have e4 : α * (j * (2 * (M : ℝ) + 1)) = α * (2 * (2 * (M : ℝ)) * e - 1) := by
      rw [hj]
    have e5 : α * (2 * (M : ℝ)) * j = 1 * j := by rw [hα]
    have e6 : α * (2 * (M : ℝ)) * e = 1 * e := by rw [hα]
    have free : IsRule (freeRule M w α) := freeRule_isRule M w α w0 w1 α0.le total
    have paid : IsRule (paidRule M (2 * α)) :=
      paidRule_isRule M (2 * α) (by linarith only [α0]) (by linarith only [total])
    refine ⟨j0, by linarith only [j1], unpaid (witness M e h0 h1) (freeRule M w α),
      ⟨freeRule M w α, free, fun _ => rfl⟩,
      bought (witness M e h0 h1) (paidRule M (2 * α)),
      ⟨paidRule M (2 * α), paid, fun _ => rfl⟩, ?_⟩
    intro s
    obtain ⟨c, i⟩ := s
    cases c with
    | true =>
      show 1 / 2 ≤ (1 - j) * unpaid (witness M e h0 h1) (freeRule M w α) (true, i) +
        j * bought (witness M e h0 h1) (paidRule M (2 * α)) (true, i)
      rw [freeRule_A, paidRule_A]
      linarith only [hw]
    | false =>
      show 1 / 2 ≤ (1 - j) * unpaid (witness M e h0 h1) (freeRule M w α) (false, i) +
        j * bought (witness M e h0 h1) (paidRule M (2 * α)) (false, i)
      rw [freeRule_B, paidRule_B]
      linarith only [hw, e4, e5, e6]
  · intro q hq
    obtain ⟨q0, q1, u, hu, v, hv, reach⟩ := hq
    have cA : 2 * (M : ℝ) * (1 / 2) ≤ (1 - q) * (∑ i : Fin M × Bool, u (true, i)) +
        q * (∑ i : Fin M × Bool, v (true, i)) :=
      sum_constraint M (1 / 2) q (fun i : Fin M × Bool => u (true, i))
        (fun i : Fin M × Bool => v (true, i)) (fun i => reach (true, i))
    have cB : 2 * (M : ℝ) * (1 / 2) ≤ (1 - q) * (∑ i : Fin M × Bool, u (false, i)) +
        q * (∑ i : Fin M × Bool, v (false, i)) :=
      sum_constraint M (1 / 2) q (fun i : Fin M × Bool => u (false, i))
        (fun i : Fin M × Bool => v (false, i)) (fun i => reach (false, i))
    have bu := mul_le_mul_of_nonneg_left (unpaid_budget M e h0 h1 u hu) (sub_nonneg.mpr q1)
    have bv := mul_le_mul_of_nonneg_left (paid_budget M e h0 h1 v hv).2 q0
    have pos : 0 < 2 * (M : ℝ) + 1 := by linarith only [M0]
    have key : (2 * (M : ℝ) + 1) * j ≤ (2 * (M : ℝ) + 1) * q := by
      linarith only [cA, cB, bu, bv, hj]
    exact cancel_le pos key

/-! Symbolic optima and rates of the numerical family. Throughout α stands for 1 / N with
    N = 2 * M, so 4 * x = 2 * (1 - e) + α says x = (1 - e + 1 / (2 * N)) / 2 and
    2 * y = 1 + 2 * α says y = 1 / 2 + 1 / N.
    No indexed prior theorem is used or adapted in this part. -/

/-- Unpaid vectors of the numerical family with a prescribed common level z on A states. -/
theorem family_free (M : ℕ) {e α z : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) (α0 : 0 < α)
    (total : 2 * (M : ℝ) * α = 1) (z0 : α ≤ 2 * z) (z1 : 2 * z ≤ 1 + α) :
    ∃ u : Label M → ℝ, u ∈ unpaidSet (witness M e h0 h1) ∧
      (∀ i : Fin M × Bool, u (true, i) = z) ∧
      ∀ i : Fin M × Bool, 2 * u (false, i) = 2 * (1 - e) + α - 2 * z := by
  have free : IsRule (freeRule M (2 * z - α) α) :=
    freeRule_isRule M (2 * z - α) α (by linarith only [z0]) (by linarith only [z1])
      α0.le total
  refine ⟨unpaid (witness M e h0 h1) (freeRule M (2 * z - α) α),
    ⟨freeRule M (2 * z - α) α, free, fun _ => rfl⟩, ?_, ?_⟩
  · intro i
    rw [freeRule_A]
    ring
  · intro i
    rw [freeRule_B]
    ring

/-- The paid vector with level y on A states and 1 - e on B states. -/
theorem family_paid (M : ℕ) {e α y : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) (α0 : 0 < α)
    (total : 2 * (M : ℝ) * α = 1) (hy : 2 * y = 1 + 2 * α) :
    ∃ v : Label M → ℝ, v ∈ paidSet (witness M e h0 h1) ∧
      (∀ i : Fin M × Bool, v (true, i) = y) ∧
      ∀ i : Fin M × Bool, v (false, i) = 1 - e := by
  have paid : IsRule (paidRule M (2 * α)) :=
    paidRule_isRule M (2 * α) (by linarith only [α0]) (by linarith only [total])
  refine ⟨bought (witness M e h0 h1) (paidRule M (2 * α)),
    ⟨paidRule M (2 * α), paid, fun _ => rfl⟩, ?_, ?_⟩
  · intro i
    rw [paidRule_A]
    linarith only [hy]
  · intro i
    exact paidRule_B M e h0 h1 (2 * α) i

/-- Symbolic attained optima of the numerical family. -/
theorem family_optima (M : ℕ) {e α x y : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) (α0 : 0 < α)
    (total : 2 * (M : ℝ) * α = 1) (room : α ≤ 1 / 2 - e)
    (hx : 4 * x = 2 * (1 - e) + α) (hy : 2 * y = 1 + 2 * α) :
    IsGreatest (levels (unpaidSet (witness M e h0 h1))) x ∧
      IsGreatest (levels (paidSet (witness M e h0 h1))) y := by
  have N0 : 0 < 2 * (M : ℝ) := positive_factor α0 (by rw [total]; exact one_pos)
  obtain ⟨u, hu, uA, uB⟩ := family_free M h0 h1 α0 total (z := x)
    (by linarith only [hx, room, h1]) (by linarith only [hx, h0, α0])
  obtain ⟨v, hv, vA, vB⟩ := family_paid M h0 h1 α0 total hy
  refine ⟨⟨⟨u, hu, ?_⟩, ?_⟩, ⟨⟨v, hv, ?_⟩, ?_⟩⟩
  · intro p
    obtain ⟨c, i⟩ := p
    cases c with
    | true => exact le_of_eq (uA i).symm
    | false =>
      have h2 := uB i
      linarith only [h2, hx]
  · intro c hc
    obtain ⟨f, hf, low⟩ := hc
    have sA : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, f (true, i) :=
      sum_floor M c (fun i : Fin M × Bool => f (true, i)) (fun i => low (true, i))
    have sB : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, f (false, i) :=
      sum_floor M c (fun i : Fin M × Bool => f (false, i)) (fun i => low (false, i))
    have cap := unpaid_budget M e h0 h1 f hf
    have hN : 2 * (M : ℝ) * (4 * x) = 2 * (M : ℝ) * (2 * (1 - e) + α) := by rw [hx]
    exact cancel_le N0 (by linarith only [sA, sB, cap, hN, total])
  · intro p
    obtain ⟨c, i⟩ := p
    cases c with
    | true => exact le_of_eq (vA i).symm
    | false =>
      have h2 := vB i
      linarith only [h2, hy, room]
  · intro c hc
    obtain ⟨g, hg, low⟩ := hc
    have sA : 2 * (M : ℝ) * c ≤ ∑ i : Fin M × Bool, g (true, i) :=
      sum_floor M c (fun i : Fin M × Bool => g (true, i)) (fun i => low (true, i))
    have cap := (paid_budget M e h0 h1 g hg).1
    have hN : 2 * (M : ℝ) * (2 * y) = 2 * (M : ℝ) * (1 + 2 * α) := by rw [hy]
    exact cancel_le N0 (by linarith only [sA, cap, hN, total])

/-- Symbolic floor-respecting rate of the numerical family at target 1 / 2. The attained
    minimum s solves s * (y - x - η) = 1 / 2 - x - η. The condition level keeps the A level
    x + η of the unpaid branch at or below the target. The condition other says that the B
    states meet the target at this rate. -/
theorem family_slack_rate (M : ℕ) {e α η x y s : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2)
    (α0 : 0 < α) (total : 2 * (M : ℝ) * α = 1) (room : α ≤ 1 / 2 - e)
    (hx : 4 * x = 2 * (1 - e) + α) (hy : 2 * y = 1 + 2 * α) (hη : 0 ≤ η)
    (level : x + η ≤ 1 / 2) (hs : s * (y - x - η) = 1 / 2 - x - η)
    (other : 1 / 2 ≤ (1 - s) * (x - η) + s * (1 - e)) :
    IsLeast (slackRates (unpaidSet (witness M e h0 h1)) (paidSet (witness M e h0 h1))
      x y (1 / 2) η) s := by
  have N0 : 0 < 2 * (M : ℝ) := positive_factor α0 (by rw [total]; exact one_pos)
  have d0 : 0 < y - x - η := by linarith only [hy, level, α0]
  have s0 : 0 ≤ s := cancel_le d0 (by linarith only [hs, level])
  have s1 : s ≤ 1 := cancel_le d0 (by linarith only [hs, hy, α0])
  constructor
  · obtain ⟨u, hu, uA, uB⟩ := family_free M h0 h1 α0 total (z := x + η)
      (by linarith only [hx, room, h1, hη]) (by linarith only [level, α0])
    obtain ⟨v, hv, vA, vB⟩ := family_paid M h0 h1 α0 total hy
    refine ⟨s0, s1, u, hu, v, hv, ?_, ?_, ?_⟩
    · intro p
      obtain ⟨c, i⟩ := p
      cases c with
      | true =>
        have h2 := uA i
        linarith only [h2, hη]
      | false =>
        have h2 := uB i
        linarith only [h2, hx]
    · intro p
      obtain ⟨c, i⟩ := p
      cases c with
      | true =>
        have h2 := vA i
        linarith only [h2, hη]
      | false =>
        have h2 := vB i
        linarith only [h2, hy, room, hη]
    · intro p
      obtain ⟨c, i⟩ := p
      cases c with
      | true =>
        show 1 / 2 ≤ (1 - s) * u (true, i) + s * v (true, i)
        rw [uA i, vA i]
        linarith only [hs]
      | false =>
        have h2 := uB i
        have h3 : u (false, i) = x - η := by linarith only [h2, hx]
        show 1 / 2 ≤ (1 - s) * u (false, i) + s * v (false, i)
        rw [h3, vB i]
        exact other
  · intro r hr
    obtain ⟨r0, r1, u, hu, v, hv, floorU, _, reach⟩ := hr
    have bottom : 2 * (M : ℝ) * (x - η) ≤ ∑ i : Fin M × Bool, u (false, i) :=
      sum_floor M (x - η) (fun i : Fin M × Bool => u (false, i))
        (fun i => floorU (false, i))
    have cA : 2 * (M : ℝ) * (1 / 2) ≤ (1 - r) * (∑ i : Fin M × Bool, u (true, i)) +
        r * (∑ i : Fin M × Bool, v (true, i)) :=
      sum_constraint M (1 / 2) r (fun i : Fin M × Bool => u (true, i))
        (fun i : Fin M × Bool => v (true, i)) (fun i => reach (true, i))
    have hNx : 2 * (M : ℝ) * (4 * x) = 2 * (M : ℝ) * (2 * (1 - e) + α) := by rw [hx]
    have hNy : 2 * (M : ℝ) * (2 * y) = 2 * (M : ℝ) * (1 + 2 * α) := by rw [hy]
    have b1 := unpaid_budget M e h0 h1 u hu
    have b2 := (paid_budget M e h0 h1 v hv).1
    have capU : (∑ i : Fin M × Bool, u (true, i)) ≤ 2 * (M : ℝ) * (x + η) := by
      linarith only [b1, bottom, hNx, total]
    have capV : (∑ i : Fin M × Bool, v (true, i)) ≤ 2 * (M : ℝ) * y := by
      linarith only [b2, hNy, total]
    have e1 := mul_le_mul_of_nonneg_left capU (sub_nonneg.mpr r1)
    have e2 := mul_le_mul_of_nonneg_left capV r0
    have key : 2 * (M : ℝ) * (1 / 2) ≤ 2 * (M : ℝ) * ((1 - r) * (x + η) + r * y) := by
      linarith only [cA, e1, e2]
    have low : 1 / 2 ≤ (1 - r) * (x + η) + r * y := cancel_le N0 key
    exact cancel_le d0 (by linarith only [low, hs])

/-- All four attained values of the numerical family in symbolic form. The joint rate solves
    j * (1 + 1 / N) = 2 * e - 1 / N. Nonnegativity of its unpaid weight follows from
    e ≤ 1 / 2, so no separate feasibility premise is needed for j. -/
theorem family_values (M : ℕ) {e α η x y j s : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2)
    (α0 : 0 < α) (total : 2 * (M : ℝ) * α = 1) (room : α ≤ 1 / 2 - e) (gain : α < 2 * e)
    (hx : 4 * x = 2 * (1 - e) + α) (hy : 2 * y = 1 + 2 * α)
    (hj : j * (1 + α) = 2 * e - α) (hη : 0 ≤ η) (level : x + η ≤ 1 / 2)
    (hs : s * (y - x - η) = 1 / 2 - x - η)
    (other : 1 / 2 ≤ (1 - s) * (x - η) + s * (1 - e)) :
    IsGreatest (levels (unpaidSet (witness M e h0 h1))) x ∧
      IsGreatest (levels (paidSet (witness M e h0 h1))) y ∧ x < 1 / 2 ∧ 1 / 2 < y ∧
      IsLeast (jointRates (unpaidSet (witness M e h0 h1)) (paidSet (witness M e h0 h1))
        (1 / 2)) j ∧
      IsLeast (slackRates (unpaidSet (witness M e h0 h1)) (paidSet (witness M e h0 h1))
        x y (1 / 2) η) s := by
  have N0 : 0 < 2 * (M : ℝ) := positive_factor α0 (by rw [total]; exact one_pos)
  have M0 : 0 < (M : ℝ) := by linarith only [N0]
  obtain ⟨gx, gy⟩ := family_optima M h0 h1 α0 total room hx hy
  have a1 : 0 < 1 + α := by linarith only [α0]
  have j0 : 0 ≤ j := cancel_le a1 (by linarith only [hj, gain])
  have e1 : 2 * (M : ℝ) * (j * (1 + α)) = 2 * (M : ℝ) * (2 * e - α) := by rw [hj]
  have e2 : 2 * (M : ℝ) * α * j = 1 * j := by rw [total]
  have jM : j * (2 * (M : ℝ) + 1) = 2 * (2 * (M : ℝ)) * e - 1 := by
    linarith only [e1, e2, total]
  have e3 : 0 ≤ 1 - j - (1 + j) * α := by linarith only [hj, h1]
  have e4 : 0 ≤ 2 * (M : ℝ) * (1 - j - (1 + j) * α) := mul_nonneg N0.le e3
  have weight : 1 + j ≤ 2 * (M : ℝ) * (1 - j) := by linarith only [e4, e2, total]
  exact ⟨gx, gy, by linarith only [hx, gain], by linarith only [hy, α0],
    family_joint_rate M h0 h1 M0 j0 jM weight,
    family_slack_rate M h0 h1 α0 total room hx hy hη level hs other⟩

/-! Absolute savings with a fixed noiseless bit. The restriction on the paid channel is part
    of the set, so the supremum 1 - η is reached by deterministic binary channels alone.
    No indexed prior theorem is used or adapted in this part. -/

/-- Absolute savings s - j of finite experiments whose paid observation is a fixed noiseless
    bit, with both optima and both purchase minima attained. -/
def fixedBitSavings (t η : ℝ) : Set ℝ :=
  setOf (fun d : ℝ => ∃ (H W O A : Type) (_ : Fintype H) (_ : Fintype W)
    (_ : Fintype O) (_ : Fintype A) (_ : Nonempty H)
    (E : Experiment H W O Bool A) (c : H → Bool) (x y j s : ℝ),
    (∀ h k, E.paid h k = c h) ∧ IsGreatest (levels (unpaidSet E)) x ∧
      IsGreatest (levels (paidSet E)) y ∧ x < t ∧ t ≤ y ∧
      IsLeast (jointRates (unpaidSet E) (paidSet E) t) j ∧
      IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s ∧ d = s - j)

theorem fixed_bit_saving_mem {H W O A : Type} [fH : Fintype H] [fW : Fintype W]
    [fO : Fintype O] [fA : Fintype A] [nH : Nonempty H]
    (E : Experiment H W O Bool A) (c : H → Bool) (hc : ∀ h k, E.paid h k = c h)
    {x y t η j s : ℝ}
    (hx : IsGreatest (levels (unpaidSet E)) x)
    (hy : IsGreatest (levels (paidSet E)) y)
    (hxt : x < t) (hty : t ≤ y)
    (hj : IsLeast (jointRates (unpaidSet E) (paidSet E) t) j)
    (hs : IsLeast (slackRates (unpaidSet E) (paidSet E) x y t η) s) :
    s - j ∈ fixedBitSavings t η :=
  ⟨H, W, O, A, fH, fW, fO, fA, nH, E, c, x, y, j, s, hc, hx, hy, hxt, hty, hj, hs, rfl⟩

theorem fixed_bit_saving_bound {t η d : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h : d ∈ fixedBitSavings t η) : d ≤ 1 - η := by
  obtain ⟨H, W, O, A, fH, fW, fO, fA, nH, E, c, x, y, j, s, _, hx, hy, hxt, hty, hj, hs,
    e⟩ := h
  rw [e]
  exact saving_bound E hη hη1 hx hy hxt hty hj hs

/-- At a fixed target above the slack, every K below (1 - t) / (1 - t + η) is exceeded by
    the absolute saving of a finite experiment with a fixed noiseless bit. The witness is
    the family tight with β = t - η - 2 * h. Zero slack is included. -/
theorem fixed_bit_saving_target {t η K : ℝ} (hη : 0 ≤ η) (hηt : η < t) (ht1 : t < 1)
    (hK : 0 ≤ K) (gain : K * (1 - t + η) < 1 - t) :
    ∃ d : ℝ, d ∈ fixedBitSavings t η ∧ K < d := by
  obtain ⟨g, h, α, M, hg, _, K1, hpos, h4, h5, α0, α1, M0, total, big, small⟩ :=
    saving_parameters hη hηt ht1 hK gain
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = t - η - 2 * h := ⟨_, rfl⟩
  have b0 : 0 ≤ β := by linarith only [hβ, h4, hpos]
  have b1 : β < 1 := by linarith only [hβ, hη, hpos, ht1]
  have p0 : 0 < 1 - β := by linarith only [b1]
  have e0 : 0 < 1 - t := by linarith only [ht1]
  have hh : 0 < h * h := mul_pos hpos hpos
  have ht : h ≤ t := by linarith only [h4, hη, hpos]
  have hp : Admissible t h β := ⟨hpos.le, ht, ht1.le, b0, b1.le⟩
  have room : β + h ≤ t := by linarith only [hβ, hη, hpos]
  have bt : β ≤ t := by linarith only [room, hpos]
  have c0 : 1 - β ≤ 1 := by linarith only [b0]
  have c1 : (1 - β) * (1 - t) ≤ 1 * (1 - t) := mul_le_mul_of_nonneg_right c0 e0.le
  have c2 : (1 - β) * (1 - t) ≤ 1 := by linarith only [c1, hη, hηt]
  have c3 : (1 - β) * (1 - t) * α ≤ 1 * α := mul_le_mul_of_nonneg_right c2 α0.le
  have c4 : h * (t - β) = h * η + 2 * (h * h) := by
    rw [hβ]
    ring
  have c5 : 0 ≤ h * η := mul_nonneg hpos.le hη
  have c6 : (1 - β) * (1 - t) * α < h * (t - β) := by
    linarith only [c3, c4, c5, small, hh]
  have inhabited : Nonempty (Label M) := ⟨(true, ((⟨0, M0⟩ : Fin M), true))⟩
  obtain ⟨x, hx, xl, xt⟩ := tight_unpaid_optimum M hp hpos b1 room α0.le total c6
  have hy := tight_paid_optimum M hp α0.le α1 total
  have c7 : 0 ≤ (1 - t) * α := mul_nonneg e0.le α0.le
  have ty : t ≤ t + (1 - t) * α := by linarith only [c7]
  obtain ⟨⟨j, hj⟩, ⟨s, hs⟩⟩ := rates_attained (tight M t h β hp) hη hx.1 hy.1 ty
  obtain ⟨q, hq⟩ := exists_quotient (t - β) (1 - β) p0.ne'
  have jq : j ≤ q := hj.2 (tight_joint_rate M hp b1 bt α0.le total hq)
  have reach : β + h ≤ x - η := by linarith only [hβ, xl]
  have sl := tight_slack_rate M hp reach hs.1
  obtain ⟨_, s1, _⟩ := hs.1
  have s2 : 0 ≤ 1 - s := by linarith only [s1]
  have m1 := mul_le_mul_of_nonneg_left sl α0.le
  have m2 : 2 * (M : ℝ) * α * (h * h) = 1 * (h * h) := by rw [total]
  have m3 : 2 * (M : ℝ) * α * (s * (h * h)) = 1 * (s * (h * h)) := by rw [total]
  have low : h * h * (2 * (1 - s)) < h * h * g := by
    linarith only [m1, m2, m3, c3, big]
  have s3 : 2 * (1 - s) < g := cancel_lt hh low
  have k1 : K * h ≤ 1 * h := mul_le_mul_of_nonneg_right K1 hpos.le
  have k2 : K * (1 - β) = K * (1 - t + η) + 2 * (K * h) := by
    rw [hβ]
    ring
  have k3 : (1 - β) * (1 - s) ≤ 1 * (1 - s) := mul_le_mul_of_nonneg_right c0 s2
  have k4 := mul_le_mul_of_nonneg_left jq p0.le
  have k5 : (1 - β) * K < (1 - β) * (s - j) := by
    linarith only [s3, k1, k2, k3, k4, hq, hg, h5]
  have gap : K < s - j := cancel_lt p0 k5
  exact ⟨s - j, fixed_bit_saving_mem (tight M t h β hp) (fun z : Label M => z.1)
    (fun _ _ => rfl) hx hy xt ty hj hs, gap⟩

/-- Every K below 1 - η is exceeded at some target slightly above the slack. -/
theorem fixed_bit_saving_lower {η K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K) (gain : K < 1 - η) :
    ∃ t d : ℝ, d ∈ fixedBitSavings t η ∧ K < d := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (1 - η - K) / 2 := ⟨_, rfl⟩
  have δ0 : 0 < δ := by linarith only [hδ, gain]
  have Kδ : 0 ≤ K * δ := mul_nonneg hK δ0.le
  have above : η < η + δ := by linarith only [δ0]
  have below : η + δ < 1 := by linarith only [hδ, gain, hK]
  have cost : K * (1 - (η + δ) + η) < 1 - (η + δ) := by linarith only [hδ, gain, Kδ]
  obtain ⟨d, hd, hKd⟩ := fixed_bit_saving_target hη above below hK cost
  exact ⟨η + δ, d, hd, hKd⟩

/-- The best universal bound on the absolute saving stays 1 - η when the paid channel is
    restricted to fixed noiseless bits. -/
theorem fixed_bit_saving_supremum {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    IsLUB (setOf (fun d : ℝ => ∃ t : ℝ, d ∈ fixedBitSavings t η)) (1 - η) := by
  constructor
  · intro d hd
    obtain ⟨t, ht⟩ := hd
    exact fixed_bit_saving_bound hη hη1.le ht
  · intro b hb
    have top : ∀ t d : ℝ, d ∈ fixedBitSavings t η → d ≤ b := by
      intro t d hd
      have mem : d ∈ setOf (fun d : ℝ => ∃ t : ℝ, d ∈ fixedBitSavings t η) := ⟨t, hd⟩
      exact hb mem
    have start : (0 : ℝ) < 1 - η := by linarith only [hη1]
    obtain ⟨t0, d0, m0, l0⟩ := fixed_bit_saving_lower hη.le (le_refl (0 : ℝ)) start
    have b0 : 0 ≤ b := by
      have h1 := top t0 d0 m0
      linarith only [h1, l0]
    rcases lt_or_ge b (1 - η) with low | high
    · exfalso
      obtain ⟨t1, d1, m1, l1⟩ := fixed_bit_saving_lower hη.le b0 low
      have h1 := top t1 d1 m1
      linarith only [h1, l1]
    · exact high

/-! First stage of the independent-index family in the fixed-target argument: the experiment
    and its four success formulas. Row l holds the states A_li = (l, some i) and one state
    B_l = (l, none). On B_l the paid index is uniform and independent of the free symbol.
    No indexed prior theorem is used or adapted in this part. -/

/-- States and actions. (l, some i) is A_li and (l, none) is B_l. -/
abbrev Slot (L M : ℕ) : Type := Fin L × Option (Fin M)

/-- Free symbols. none is the common null symbol, some (l, (true, none)) is c_l,
    some (l, (false, none)) is d_l and some (l, (true, some i)) identifies A_li. -/
abbrev SlotSign (L M : ℕ) : Type := Option (Fin L × (Bool × Option (Fin M)))

/-- Each state requires its own label. -/
def slotOk (L M : ℕ) (h b : Slot L M) : Bool := decide (b = h)

theorem hit_slot {L M : ℕ} (d : Slot L M → ℝ) (h : Slot L M) :
    hit (slotOk L M) d h = d h := by
  first
    | exact hit_point (fun s : Slot L M => s) d h
    | simp [hit, slotOk]

/-- Averaging a constant over the uniform index. -/
theorem even_const (M : ℕ) {α : ℝ} (hα : (M : ℝ) * α = 1) (C : ℝ) :
    ∑ _i : Fin M, α * C = C := by
  have h1 : ∑ _i : Fin M, α * C = (M : ℝ) * (α * C) := fin_sum M (α * C)
  have h2 : (M : ℝ) * (α * C) = (M : ℝ) * α * C := (mul_assoc _ _ _).symm
  rw [h1, h2, hα, one_mul]

/-- Parameter region. a is the private mass, y the intended paid level and p the mass of d_l
    on B_l. -/
def Layers (a y p : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ y ∧ y ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1

/-- Law of the free sample. In the order none, some true, some false, states A_li use
    a, y - a, 1 - y and states B_l use 1 - p, 0, p. -/
noncomputable def layerLaw {J : Type} (a y p : ℝ) (m : Option J) (k : Option Bool) : ℝ :=
  Option.elim k (Option.elim m (1 - p) (fun _ => a))
    (fun c => cond c (Option.elim m (0 : ℝ) (fun _ => y - a))
      (Option.elim m p (fun _ => 1 - y)))

theorem layerLaw_nonneg {J : Type} {a y p : ℝ} (hp : Layers a y p) (m : Option J)
    (k : Option Bool) : 0 ≤ layerLaw a y p m k := by
  obtain ⟨a0, ay, y1, p0, p1⟩ := hp
  have h1 : 0 ≤ 1 - p := by linarith only [p1]
  have h2 : 0 ≤ y - a := by linarith only [ay]
  have h3 : 0 ≤ 1 - y := by linarith only [y1]
  cases m with
  | none =>
    cases k with
    | none => exact h1
    | some c =>
      cases c with
      | true => exact le_refl (0 : ℝ)
      | false => exact p0
  | some i =>
    cases k with
    | none => exact a0
    | some c =>
      cases c with
      | true => exact h2
      | false => exact h3

theorem layerLaw_total {J : Type} (a y p : ℝ) (m : Option J) :
    ∑ k, layerLaw a y p m k = 1 := by
  rw [sum_three]
  cases m with
  | none =>
    change (1 - p) + ((0 : ℝ) + p) = 1
    ring
  | some i =>
    change a + ((y - a) + (1 - y)) = 1
    ring

/-- The free sample and the uniform index have an explicit product law of total mass one. -/
theorem layerWt_total {J : Type} (M : ℕ) (a y p α : ℝ) (hα : (M : ℝ) * α = 1)
    (m : Option J) : ∑ k : Option Bool × Fin M, layerLaw a y p m k.1 * α = 1 := by
  have h1 : ∑ k : Option Bool × Fin M, layerLaw a y p m k.1 * α =
      (∑ k : Option Bool, layerLaw a y p m k) * (∑ _i : Fin M, α) :=
    pair_sum (fun k : Option Bool => layerLaw a y p m k) (fun _ : Fin M => α)
  have h2 : ∑ _i : Fin M, α = (M : ℝ) * α := fin_sum M α
  rw [h1, h2, layerLaw_total, hα, one_mul]

def indepFree {L M : ℕ} (h : Slot L M) (k : Option Bool × Fin M) : SlotSign L M :=
  Option.elim k.1 (Option.elim h.2 none (fun i => some (h.1, (true, some i))))
    (fun c => some (h.1, (c, none)))

/-- The paid index is i on A_li and the independent sampled index on B_l. -/
def indepPaid {L M : ℕ} (h : Slot L M) (k : Option Bool × Fin M) : Fin M :=
  Option.elim h.2 k.2 (fun i => i)

/-- The independent-index experiment with L rows and M columns, where α stands for 1 / M. -/
noncomputable def indep (L M : ℕ) (a y p α : ℝ) (hp : Layers a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) :
    Experiment (Slot L M) (Option Bool × Fin M) (SlotSign L M) (Fin M) (Slot L M) :=
  Experiment.mk (fun h k => layerLaw a y p h.2 k.1 * α)
    (fun h k => mul_nonneg (layerLaw_nonneg hp h.2 k.1) α0)
    (fun h => layerWt_total M a y p α hα h.2)
    indepFree indepPaid (slotOk L M) (fun h => ⟨h, by simp [slotOk]⟩)

/-- Expectations under the product law, with the uniform index on the outside. -/
theorem layer_average {J : Type} (M : ℕ) (a y p α : ℝ) (m : Option J)
    (G : Option Bool → Fin M → ℝ) :
    ∑ k : Option Bool × Fin M, layerLaw a y p m k.1 * α * G k.1 k.2 =
      ∑ i : Fin M, α * (layerLaw a y p m none * G none i +
        (layerLaw a y p m (some true) * G (some true) i +
          layerLaw a y p m (some false) * G (some false) i)) := by
  have h1 : ∑ k : Option Bool × Fin M, layerLaw a y p m k.1 * α * G k.1 k.2 =
      ∑ c : Option Bool, ∑ i : Fin M, layerLaw a y p m c * α * G c i :=
    prod_split (fun k : Option Bool × Fin M => layerLaw a y p m k.1 * α * G k.1 k.2)
  have h2 : ∑ c : Option Bool, ∑ i : Fin M, layerLaw a y p m c * α * G c i =
      ∑ i : Fin M, ∑ c : Option Bool, layerLaw a y p m c * α * G c i := Finset.sum_comm
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_three]
  ring

theorem indep_unpaid_sum (L M : ℕ) {a y p α : ℝ} (hp : Layers a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (f : SlotSign L M → Slot L M → ℝ) (h : Slot L M) :
    unpaid (indep L M a y p α hp α0 hα) f h =
      ∑ k : Option Bool × Fin M, layerLaw a y p h.2 k.1 * α * f (indepFree h k) h := by
  unfold unpaid
  apply Finset.sum_congr rfl
  intro k _
  change layerLaw a y p h.2 k.1 * α * hit (slotOk L M) (f (indepFree h k)) h =
    layerLaw a y p h.2 k.1 * α * f (indepFree h k) h
  rw [hit_slot]

theorem indep_paid_sum (L M : ℕ) {a y p α : ℝ} (hp : Layers a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (g : SlotSign L M × Fin M → Slot L M → ℝ) (h : Slot L M) :
    bought (indep L M a y p α hp α0 hα) g h =
      ∑ k : Option Bool × Fin M,
        layerLaw a y p h.2 k.1 * α * g (indepFree h k, indepPaid h k) h := by
  unfold bought
  apply Finset.sum_congr rfl
  intro k _
  change layerLaw a y p h.2 k.1 * α *
      hit (slotOk L M) (g (indepFree h k, indepPaid h k)) h =
    layerLaw a y p h.2 k.1 * α * g (indepFree h k, indepPaid h k) h
  rw [hit_slot]

/-- Unpaid success on A_li. -/
theorem indep_unpaid_A (L M : ℕ) {a y p α : ℝ} (hp : Layers a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (f : SlotSign L M → Slot L M → ℝ) (l : Fin L) (i : Fin M) :
    unpaid (indep L M a y p α hp α0 hα) f (l, some i) =
      a * f (some (l, (true, some i))) (l, some i) +
        ((y - a) * f (some (l, (true, none))) (l, some i) +
          (1 - y) * f (some (l, (false, none))) (l, some i)) := by
  have h0 := indep_unpaid_sum L M hp α0 hα f (l, some i)
  have h1 : ∑ k : Option Bool × Fin M, layerLaw a y p (some i) k.1 * α *
        f (indepFree (l, some i) k) (l, some i) =
      ∑ _j : Fin M, α * (a * f (some (l, (true, some i))) (l, some i) +
        ((y - a) * f (some (l, (true, none))) (l, some i) +
          (1 - y) * f (some (l, (false, none))) (l, some i))) :=
    layer_average M a y p α (some i) (fun (c : Option Bool) (_ : Fin M) =>
      f (Option.elim c (some (l, (true, some i))) (fun b => some (l, (b, none))))
        (l, some i))
  exact (h0.trans h1).trans (even_const M hα _)

/-- Unpaid success on B_l. -/
theorem indep_unpaid_B (L M : ℕ) {a y p α : ℝ} (hp : Layers a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (f : SlotSign L M → Slot L M → ℝ) (l : Fin L) :
    unpaid (indep L M a y p α hp α0 hα) f (l, none) =
      (1 - p) * f none (l, none) +
        (0 * f (some (l, (true, none))) (l, none) +
          p * f (some (l, (false, none))) (l, none)) := by
  have h0 := indep_unpaid_sum L M hp α0 hα f (l, none)
  have h1 : ∑ k : Option Bool × Fin M, layerLaw a y p (none : Option (Fin M)) k.1 * α *
        f (indepFree (l, none) k) (l, none) =
      ∑ _j : Fin M, α * ((1 - p) * f none (l, none) +
        (0 * f (some (l, (true, none))) (l, none) +
          p * f (some (l, (false, none))) (l, none))) :=
    layer_average M a y p α (none : Option (Fin M)) (fun (c : Option Bool) (_ : Fin M) =>
      f (Option.elim c none (fun b => some (l, (b, none)))) (l, none))
  exact (h0.trans h1).trans (even_const M hα _)

/-- Paid success on A_li, where the paid observation reveals the column index i. -/
theorem indep_paid_A (L M : ℕ) {a y p α : ℝ} (hp : Layers a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (g : SlotSign L M × Fin M → Slot L M → ℝ)
    (l : Fin L) (i : Fin M) :
    bought (indep L M a y p α hp α0 hα) g (l, some i) =
      a * g (some (l, (true, some i)), i) (l, some i) +
        ((y - a) * g (some (l, (true, none)), i) (l, some i) +
          (1 - y) * g (some (l, (false, none)), i) (l, some i)) := by
  have h0 := indep_paid_sum L M hp α0 hα g (l, some i)
  have h1 : ∑ k : Option Bool × Fin M, layerLaw a y p (some i) k.1 * α *
        g (indepFree (l, some i) k, indepPaid (l, some i) k) (l, some i) =
      ∑ _j : Fin M, α * (a * g (some (l, (true, some i)), i) (l, some i) +
        ((y - a) * g (some (l, (true, none)), i) (l, some i) +
          (1 - y) * g (some (l, (false, none)), i) (l, some i))) :=
    layer_average M a y p α (some i) (fun (c : Option Bool) (_ : Fin M) =>
      g (Option.elim c (some (l, (true, some i))) (fun b => some (l, (b, none))), i)
        (l, some i))
  exact (h0.trans h1).trans (even_const M hα _)

/-- Paid success on B_l. The decoder faces a uniform index independent of the free symbol. -/
theorem indep_paid_B (L M : ℕ) {a y p α : ℝ} (hp : Layers a y p) (α0 : 0 ≤ α)
    (hα : (M : ℝ) * α = 1) (g : SlotSign L M × Fin M → Slot L M → ℝ) (l : Fin L) :
    bought (indep L M a y p α hp α0 hα) g (l, none) =
      ∑ j : Fin M, α * ((1 - p) * g (none, j) (l, none) +
        (0 * g (some (l, (true, none)), j) (l, none) +
          p * g (some (l, (false, none)), j) (l, none))) := by
  have h0 := indep_paid_sum L M hp α0 hα g (l, none)
  have h1 : ∑ k : Option Bool × Fin M, layerLaw a y p (none : Option (Fin M)) k.1 * α *
        g (indepFree (l, none) k, indepPaid (l, none) k) (l, none) =
      ∑ j : Fin M, α * ((1 - p) * g (none, j) (l, none) +
        (0 * g (some (l, (true, none)), j) (l, none) +
          p * g (some (l, (false, none)), j) (l, none))) :=
    layer_average M a y p α (none : Option (Fin M)) (fun (c : Option Bool) (j : Fin M) =>
      g (Option.elim c none (fun b => some (l, (b, none))), j) (l, none))
  exact h0.trans h1

/-! Second stage, unpaid side. The square case L = M = N is used from here on. It is enough
    for the intended limit, because p ≤ 1 lets the private mass a be fixed before N. The
    checked row bound row_le_one then applies without a rectangular version.
    No indexed prior theorem is used or adapted in this part. -/

/-- Unpaid success summed over one row of A states. Each free symbol names at most one label,
    so the two shared symbols contribute at most their total mass 1 - a. -/
theorem indep_unpaid_row (N : ℕ) {a y p α : ℝ} (hp : Layers a y p) (α0 : 0 ≤ α)
    (hα : (N : ℝ) * α = 1) (u : Slot N N → ℝ)
    (hu : u ∈ unpaidSet (indep N N a y p α hp α0 hα)) (l : Fin N) :
    (∑ i : Fin N, u (l, some i)) ≤ (1 - a) + (N : ℝ) * a := by
  obtain ⟨f, hf, hfu⟩ := hu
  have a0 : 0 ≤ a := hp.1
  have c1 : 0 ≤ y - a := sub_nonneg.mpr hp.2.1
  have c2 : 0 ≤ 1 - y := sub_nonneg.mpr hp.2.2.1
  have row : ∀ o : SlotSign N N, (∑ i : Fin N, f o (l, some i)) ≤ 1 := by
    intro o
    have h1 : f o (l, none) + (∑ i : Fin N, f o (l, some i)) ≤ 1 :=
      row_le_one (f o) (hf.1 o) (hf.2 o) l
    have h2 : 0 ≤ f o (l, none) := hf.1 o (l, none)
    linarith only [h1, h2]
  have step : ∀ i : Fin N, u (l, some i) ≤
      1 * ((y - a) * f (some (l, (true, none))) (l, some i) +
        (1 - y) * f (some (l, (false, none))) (l, some i)) + a := by
    intro i
    have h1 := (hfu (l, some i)).trans (indep_unpaid_A N N hp α0 hα f l i)
    have h2 : a * f (some (l, (true, some i))) (l, some i) ≤ a * 1 :=
      mul_le_mul_of_nonneg_left (rule_le_one hf (some (l, (true, some i))) (l, some i)) a0
    linarith only [h1, h2]
  have total : ∑ i : Fin N, ((y - a) * f (some (l, (true, none))) (l, some i) +
        (1 - y) * f (some (l, (false, none))) (l, some i)) =
      (y - a) * (∑ i : Fin N, f (some (l, (true, none))) (l, some i)) +
        (1 - y) * (∑ i : Fin N, f (some (l, (false, none))) (l, some i)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have h3 : (∑ i : Fin N, u (l, some i)) ≤
      1 * (∑ i : Fin N, ((y - a) * f (some (l, (true, none))) (l, some i) +
        (1 - y) * f (some (l, (false, none))) (l, some i))) + (N : ℝ) * a :=
    fin_bound N 1 a (fun i : Fin N => u (l, some i))
      (fun i : Fin N => (y - a) * f (some (l, (true, none))) (l, some i) +
        (1 - y) * f (some (l, (false, none))) (l, some i)) step
  have h4 := mul_le_mul_of_nonneg_left (row (some (l, (true, none)))) c1
  have h5 := mul_le_mul_of_nonneg_left (row (some (l, (false, none)))) c2
  linarith only [h3, total, h4, h5]

/-- Every guaranteed unpaid level is at most a + (1 - a) / N, with α standing for 1 / N. -/
theorem indep_unpaid_level (N : ℕ) (l0 : Fin N) {a y p α x : ℝ} (hp : Layers a y p)
    (α0 : 0 ≤ α) (hα : (N : ℝ) * α = 1)
    (hx : x ∈ levels (unpaidSet (indep N N a y p α hp α0 hα))) :
    x ≤ a + (1 - a) * α := by
  obtain ⟨u, hu, floorU⟩ := hx
  have h1 : (∑ i : Fin N, u (l0, some i)) ≤ (1 - a) + (N : ℝ) * a :=
    indep_unpaid_row N hp α0 hα u hu l0
  have h2 : (N : ℝ) * x ≤ ∑ i : Fin N, u (l0, some i) :=
    fin_floor N x (fun i : Fin N => u (l0, some i)) (fun i => floorU (l0, some i))
  have h3 : α * ((N : ℝ) * x) ≤ α * ((1 - a) + (N : ℝ) * a) :=
    mul_le_mul_of_nonneg_left (le_trans h2 h1) α0
  have e1 : (N : ℝ) * α * x = 1 * x := by rw [hα]
  have e2 : (N : ℝ) * α * a = 1 * a := by rw [hα]
  linarith only [h3, e1, e2]

-/

end SeparateSlack
