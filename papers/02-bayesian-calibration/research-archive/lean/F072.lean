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
# Sharp refit frontier j (2 - j)

Target: for rational 1/3 ≤ j ≤ 1 the supremum of the refitted purchase rate q_R over
finite binary instances with joint rate q_J = j equals j (2 - j). For j < 1 it is
approached and never attained.

JointRate and CommittedRate are the sets of feasible joint and refitted rates. Their
least elements are q_J and q_R. FrontierInstance records an instance with both optima.
frontier_witness and frontier_approached treat the lower half of the target for
1/3 ≤ j < 1. The upper half is derived from matching primal and dual certificates, whose
existence for every finite instance is not proved. Nonattainment is not proved. The
standalone value q_S is not defined.
-/

namespace SharpRefitFrontier

/-! ## Sections 4 and 5 over real weights: saturation, forced disclosure, refit cap

The declarations below work in the finite-weight decision model of
CalibrationDecision with a state-dependent Boolean acceptance relation
acc : H → A → Bool. The success indicator of action a in state h is
(if acc h a then 1 else 0), and a two-action range {a0, a1} covers h when
acc h a0 || acc h a1. An atom i freezes private randomness: it carries a
deterministic binary question ask i and a decoder decode i. Nothing below is
specific to the A/B construction, which enters only through hypotheses. -/

private theorem ind_le_one (p : Bool) : (if p then (1 : ℝ) else 0) ≤ 1 := by
  cases p <;> first | simp | norm_num

private theorem ind_and_le (p q : Bool) (hpq : (p && q) = false) :
    (if p then (1 : ℝ) else 0) + (if q then (1 : ℝ) else 0) ≤ 1 := by
  cases p <;> cases q
  · first | simp | norm_num
  · first | simp | norm_num
  · first | simp | norm_num
  · exact absurd hpq (by decide)

private theorem ind_inj (p q : Bool)
    (e : (if p then (1 : ℝ) else 0) = (if q then (1 : ℝ) else 0)) : p = q := by
  cases p <;> cases q
  · rfl
  · exact absurd e (by norm_num)
  · exact absurd e (by norm_num)
  · rfl

/-- If nonnegative terms sum to at most zero, each term vanishes. -/
private theorem term_zero_of_sum_nonpos {I : Type} [Fintype I] (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i ≤ 0) (a : I) : f a = 0 := by
  have h : f a ≤ ∑ i, f i :=
    Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ a)
  have h0 := hf a
  linarith

/-- A worst-state guarantee is at most any prior average. -/
private theorem le_prior_average {S : Type} [Fintype S] (r : S → ℝ)
    (hr : ∀ s, 0 ≤ r s) (rtotal : ∑ s, r s = 1) (g : S → ℝ) (t : ℝ)
    (ht : ∀ s, t ≤ g s) :
    t ≤ ∑ s, r s * g s := by
  have h1 : ∑ s, r s * t ≤ ∑ s, r s * g s :=
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (ht s) (hr s))
  have h2 : ∑ s, r s * t = t := by
    rw [← Finset.sum_mul, rtotal, one_mul]
  linarith

/-- The prior average of a mixture is the mixture of the prior averages. -/
private theorem sum_swap_weights {I S : Type} [Fintype I] [Fintype S]
    (w : I → ℝ) (r : S → ℝ) (v : I → S → ℝ) :
    ∑ s, r s * (∑ i, w i * v i s) = ∑ i, w i * (∑ s, r s * v i s) := by
  have e1 : ∑ s, r s * (∑ i, w i * v i s) = ∑ s, ∑ i, r s * (w i * v i s) := by
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
  have e2 : ∑ i, w i * (∑ s, r s * v i s) = ∑ i, ∑ s, r s * (w i * v i s) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    first | exact mul_left_comm (w i) (r s) (v i s) | linarith
  rw [e1, e2]
  first
    | exact Finset.sum_comm
    | rw [Finset.sum_comm]

/-- Weight-preserving pairing of states. If every state together with its image under a
bijection contributes at most m, the total contribution is at most half the total of m. -/
theorem flip_half {S : Type} [Fintype S] (σ : Equiv S S) (m f : S → ℝ)
    (hpair : ∀ s, f s + f (σ s) ≤ m s) :
    2 * (∑ s, f s) ≤ ∑ s, m s := by
  have e : ∑ s, f (σ s) = ∑ s, f s := by
    first
      | exact Equiv.sum_comp σ f
      | exact Fintype.sum_equiv σ (fun s => f (σ s)) f (fun _ => rfl)
  have h : ∑ s, (f s + f (σ s)) ≤ ∑ s, m s :=
    Finset.sum_le_sum (fun s _ => hpair s)
  rw [Finset.sum_add_distrib] at h
  linarith

/-- Saturation (Section 4, abstract form). Let r be a full-support prior under which
every atom's coverage cov i has average at most y, let the success v i of every atom be
bounded by its coverage in every state, and let the mixture w guarantee y in every
state. Then every atom of positive weight has prior coverage exactly y and realizes its
coverage in every state. -/
theorem saturation_core {I S : Type} [Fintype I] [Fintype S]
    (w : I → ℝ) (r : S → ℝ) (v cov : I → S → ℝ) (y : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ s, 0 < r s)
    (rtotal : ∑ s, r s = 1) (wtotal : ∑ i, w i = 1)
    (hle : ∀ i s, v i s ≤ cov i s)
    (hcap : ∀ i, ∑ s, r s * cov i s ≤ y)
    (hopt : ∀ s, y ≤ ∑ i, w i * v i s)
    (i : I) (hi : 0 < w i) :
    (∑ s, r s * cov i s = y) ∧ ∀ s, v i s = cov i s := by
  have hr0 : ∀ s, 0 ≤ r s := fun s => le_of_lt (hr s)
  have hA : y ≤ ∑ k, w k * (∑ s, r s * v k s) :=
    le_trans (le_prior_average r hr0 rtotal (fun s => ∑ k, w k * v k s) y hopt)
      (le_of_eq (sum_swap_weights w r v))
  have hB : ∀ k, ∑ s, r s * v k s ≤ ∑ s, r s * cov k s := fun k =>
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hle k s) (hr0 s))
  have hC1 : ∀ k, 0 ≤ w k * (y - (∑ s, r s * v k s)) := by
    intro k
    have h1 := hB k
    have h2 := hcap k
    exact mul_nonneg (hw k) (by linarith)
  have hC2 : (∑ k, w k * (y - (∑ s, r s * v k s)))
      + (∑ k, w k * (∑ s, r s * v k s)) = y := by
    have e : ∑ k, (w k * (y - (∑ s, r s * v k s)) + w k * (∑ s, r s * v k s))
        = ∑ k, w k * y := by
      apply Finset.sum_congr rfl
      intro k _
      first | linarith | rw [← mul_add, sub_add_cancel]
    have e2 : ∑ k, w k * y = y := by
      rw [← Finset.sum_mul, wtotal, one_mul]
    rw [Finset.sum_add_distrib] at e
    linarith
  have hsum : ∑ k, w k * (y - (∑ s, r s * v k s)) ≤ 0 := by linarith
  have hD : w i * (y - (∑ s, r s * v i s)) = 0 :=
    term_zero_of_sum_nonpos (fun k => w k * (y - (∑ s, r s * v k s))) hC1 hsum i
  have hE : (∑ s, r s * v i s) = y := by
    exact (mul_eq_zero.mp hD).elim (fun h => by linarith) (fun h => by linarith)
  have hF : (∑ s, r s * cov i s) = y := by
    have h1 := hB i
    have h2 := hcap i
    linarith
  apply And.intro hF
  have hG1 : ∀ s, 0 ≤ r s * (cov i s - v i s) := by
    intro s
    have h := hle i s
    exact mul_nonneg (hr0 s) (by linarith)
  have hG2 : ∑ s, (r s * (cov i s - v i s) + r s * v i s) = ∑ s, r s * cov i s := by
    apply Finset.sum_congr rfl
    intro s _
    first | linarith | rw [← mul_add, sub_add_cancel]
  rw [Finset.sum_add_distrib] at hG2
  have hG3 : ∑ s, r s * (cov i s - v i s) ≤ 0 := by linarith
  intro s
  have hz : r s * (cov i s - v i s) = 0 :=
    term_zero_of_sum_nonpos (fun s => r s * (cov i s - v i s)) hG1 hG3 s
  have hrs := hr s
  exact (mul_eq_zero.mp hz).elim (fun h => by linarith) (fun h => by linarith)

/-- Under full purchase every atom plays its decoded action. -/
theorem full_purchase_success {I H A : Type} [Fintype I] (w : I → ℝ)
    (ask : I → H → Bool) (free : I → A) (decode : I → Bool → A)
    (score : A → ℝ) (h : H) :
    CalibrationDecision.success w (fun _ => true) ask free decode score h
      = ∑ i, w i * score (decode i (ask i h)) := by
  first
    | rfl
    | simp [CalibrationDecision.success, CalibrationDecision.action]

/-- Saturation in the decision model (Section 4). Let r be a full-support prior under
which every two-action range has coverage at most y, and let a full-purchase lottery
guarantee y in every state. Then every atom of positive weight decodes into a range of
prior coverage exactly y, and in every state its answer selects an acceptable action of
that range whenever one exists. -/
theorem full_purchase_saturation {I H A : Type} [Fintype I] [Fintype H]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (r : H → ℝ) (hr : ∀ h, 0 < r h) (rtotal : ∑ h, r h = 1)
    (acc : H → A → Bool) (ask : I → H → Bool) (free : I → A)
    (decode : I → Bool → A) (y : ℝ)
    (hcap : ∀ a0 a1 : A,
      ∑ h, r h * (if (acc h a0 || acc h a1) then (1 : ℝ) else 0) ≤ y)
    (hopt : ∀ h, y ≤ CalibrationDecision.success w (fun _ => true) ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (i : I) (hi : 0 < w i) :
    (∑ h, r h * (if (acc h (decode i false) || acc h (decode i true)) then (1 : ℝ) else 0) = y)
      ∧ ∀ h, acc h (decode i (ask i h))
          = (acc h (decode i false) || acc h (decode i true)) := by
  have hle : ∀ k h, (if acc h (decode k (ask k h)) then (1 : ℝ) else 0)
      ≤ (if (acc h (decode k false) || acc h (decode k true)) then (1 : ℝ) else 0) := by
    intro k h
    cases hq : ask k h <;> cases h0 : acc h (decode k false) <;>
      cases h1 : acc h (decode k true) <;> first | simp | norm_num
  have hopt' : ∀ h, y ≤ ∑ k, w k * (if acc h (decode k (ask k h)) then (1 : ℝ) else 0) := by
    intro h
    exact le_trans (hopt h)
      (le_of_eq (full_purchase_success w ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h))
  have hs := saturation_core w r
    (fun k h => if acc h (decode k (ask k h)) then (1 : ℝ) else 0)
    (fun k h => if (acc h (decode k false) || acc h (decode k true)) then (1 : ℝ) else 0)
    y hw hr rtotal total hle (fun k => hcap (decode k false) (decode k true)) hopt' i hi
  apply And.intro hs.1
  intro h
  exact ind_inj (acc h (decode i (ask i h)))
    (acc h (decode i false) || acc h (decode i true)) (hs.2 h)

/-- Forced disclosure (Section 4). Under the hypotheses of full_purchase_saturation,
whenever exactly one endpoint of the range of a positive-weight atom is acceptable, the
answer bit of its question is the label of that endpoint. -/
theorem forced_disclosure {I H A : Type} [Fintype I] [Fintype H]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (r : H → ℝ) (hr : ∀ h, 0 < r h) (rtotal : ∑ h, r h = 1)
    (acc : H → A → Bool) (ask : I → H → Bool) (free : I → A)
    (decode : I → Bool → A) (y : ℝ)
    (hcap : ∀ a0 a1 : A,
      ∑ h, r h * (if (acc h a0 || acc h a1) then (1 : ℝ) else 0) ≤ y)
    (hopt : ∀ h, y ≤ CalibrationDecision.success w (fun _ => true) ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (i : I) (hi : 0 < w i) (h : H) (b : Bool)
    (hb : acc h (decode i b) = true) (hnb : acc h (decode i (!b)) = false) :
    ask i h = b := by
  have hsat := (full_purchase_saturation w hw total r hr rtotal acc ask free decode y
    hcap hopt i hi).2 h
  cases b
  · have h0 : acc h (decode i false) = true := hb
    have h1 : acc h (decode i true) = false := hnb
    cases hq : ask i h
    · rfl
    · exfalso
      first
        | simp [hq, h1, h0] at hsat
        | grind
  · have h1 : acc h (decode i true) = true := hb
    have h0 : acc h (decode i false) = false := hnb
    cases hq : ask i h
    · exfalso
      first
        | simp [hq, h0, h1] at hsat
        | grind
    · rfl

/-- Refit cap by a weight-preserving flip (Section 5). Let σ be a bijection of states
preserving the weight r and an event E. Suppose that on E the answer q is unchanged by
σ, while no action in the range of the decoder d is acceptable both at h and at σ h.
Then the decoder d applied to q succeeds with r-mass at most the total mass minus half
the mass of E. -/
theorem refit_flip_cap {H A : Type} [Fintype H] (r : H → ℝ) (hr : ∀ h, 0 ≤ r h)
    (σ : Equiv H H) (hσ : ∀ h, r (σ h) = r h)
    (E : H → Bool) (hE : ∀ h, E (σ h) = E h)
    (acc : H → A → Bool) (q : H → Bool)
    (hq : ∀ h, E h = true → q (σ h) = q h)
    (d : Bool → A)
    (hflip : ∀ h b, E h = true → (acc h (d b) && acc (σ h) (d b)) = false) :
    2 * (∑ h, r h * (if acc h (d (q h)) then (1 : ℝ) else 0))
      ≤ 2 * (∑ h, r h) - CalibrationDecision.mass r E := by
  have hpair : ∀ h,
      (if E h then (1 : ℝ) else 0) * (r h * (if acc h (d (q h)) then (1 : ℝ) else 0))
        + (if E (σ h) then (1 : ℝ) else 0)
            * (r (σ h) * (if acc (σ h) (d (q (σ h))) then (1 : ℝ) else 0))
        ≤ (if E h then (1 : ℝ) else 0) * r h := by
    intro h
    rw [hE h, hσ h]
    by_cases hEh : E h = true
    · rw [hq h hEh, if_pos hEh]
      have hf := ind_and_le (acc h (d (q h))) (acc (σ h) (d (q h))) (hflip h (q h) hEh)
      have hm := mul_le_mul_of_nonneg_left hf (hr h)
      linarith
    · rw [if_neg hEh]
      first | simp | linarith
  have hhalf : 2 * (∑ h, (if E h then (1 : ℝ) else 0)
        * (r h * (if acc h (d (q h)) then (1 : ℝ) else 0)))
      ≤ ∑ h, (if E h then (1 : ℝ) else 0) * r h :=
    flip_half σ (fun h => (if E h then (1 : ℝ) else 0) * r h)
      (fun h => (if E h then (1 : ℝ) else 0)
        * (r h * (if acc h (d (q h)) then (1 : ℝ) else 0))) hpair
  have hpt : ∀ h, r h * (if acc h (d (q h)) then (1 : ℝ) else 0)
        + (if E h then (1 : ℝ) else 0) * r h
      ≤ (if E h then (1 : ℝ) else 0) * (r h * (if acc h (d (q h)) then (1 : ℝ) else 0))
        + r h := by
    intro h
    have h1 := ind_le_one (acc h (d (q h)))
    have hm := mul_le_mul_of_nonneg_left h1 (hr h)
    by_cases hEh : E h = true
    · rw [if_pos hEh]
      linarith
    · rw [if_neg hEh]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun h _ => hpt h)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hmass : ∑ h, (if E h then (1 : ℝ) else 0) * r h = CalibrationDecision.mass r E := by
    unfold CalibrationDecision.mass
    apply Finset.sum_congr rfl
    intro h _
    by_cases hEh : E h = true
    · first | rw [if_pos hEh, if_pos hEh, one_mul] | simp [hEh]
    · first | rw [if_neg hEh, if_neg hEh, zero_mul] | simp [hEh]
  linarith

/-- Section 5 inequality 1 - y/2 < y in the model: if the weight r has total mass one
and the event E has mass yB > 2/3, the flipped decoder succeeds with mass below yB. -/
theorem refit_flip_cap_lt {H A : Type} [Fintype H] (r : H → ℝ) (hr : ∀ h, 0 ≤ r h)
    (σ : Equiv H H) (hσ : ∀ h, r (σ h) = r h)
    (E : H → Bool) (hE : ∀ h, E (σ h) = E h)
    (acc : H → A → Bool) (q : H → Bool)
    (hq : ∀ h, E h = true → q (σ h) = q h)
    (d : Bool → A)
    (hflip : ∀ h b, E h = true → (acc h (d b) && acc (σ h) (d b)) = false)
    (yB : ℝ) (htot : ∑ h, r h = 1)
    (hmassE : CalibrationDecision.mass r E = yB) (hy : 2 / 3 < yB) :
    ∑ h, r h * (if acc h (d (q h)) then (1 : ℝ) else 0) < yB := by
  have hc := refit_flip_cap r hr σ hσ E hE acc q hq d hflip
  linarith

/-- Section 5 for a supported question. Let atom i have positive weight in a
full-purchase optimum, in the sense of full_purchase_saturation for the full-support
prior r. Let rB be a second weight on states, E an event on which the range of atom i is
single, and σ a bijection preserving rB, E and the acceptance of the range of atom i,
such that on E no action in the range of the refitted decoder d is acceptable at both h
and σ h. Then d applied to the committed question ask i succeeds with rB-mass at most
the total mass minus half the mass of E. The original decoder decode i is discarded. -/
theorem refit_cap_of_disclosure {I H A : Type} [Fintype I] [Fintype H]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (r : H → ℝ) (hr : ∀ h, 0 < r h) (rtotal : ∑ h, r h = 1)
    (acc : H → A → Bool) (ask : I → H → Bool) (free : I → A)
    (decode : I → Bool → A) (y : ℝ)
    (hcap : ∀ a0 a1 : A,
      ∑ h, r h * (if (acc h a0 || acc h a1) then (1 : ℝ) else 0) ≤ y)
    (hopt : ∀ h, y ≤ CalibrationDecision.success w (fun _ => true) ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (i : I) (hi : 0 < w i)
    (rB : H → ℝ) (hrB : ∀ h, 0 ≤ rB h)
    (σ : Equiv H H) (hσ : ∀ h, rB (σ h) = rB h)
    (E : H → Bool) (hE : ∀ h, E (σ h) = E h)
    (hsingle : ∀ h, E h = true →
      ∃ b : Bool, acc h (decode i b) = true ∧ acc h (decode i (!b)) = false)
    (hfix : ∀ h b, acc (σ h) (decode i b) = acc h (decode i b))
    (d : Bool → A)
    (hflip : ∀ h b, E h = true → (acc h (d b) && acc (σ h) (d b)) = false) :
    2 * (∑ h, rB h * (if acc h (d (ask i h)) then (1 : ℝ) else 0))
      ≤ 2 * (∑ h, rB h) - CalibrationDecision.mass rB E := by
  have hq : ∀ h, E h = true → ask i (σ h) = ask i h := by
    intro h hEh
    apply Exists.elim (hsingle h hEh)
    intro b hbn
    have hb := hbn.1
    have hnb := hbn.2
    have e1 : ask i h = b :=
      forced_disclosure w hw total r hr rtotal acc ask free decode y hcap hopt i hi
        h b hb hnb
    have hb' : acc (σ h) (decode i b) = true := (hfix h b).trans hb
    have hnb' : acc (σ h) (decode i (!b)) = false := (hfix h (!b)).trans hnb
    have e2 : ask i (σ h) = b :=
      forced_disclosure w hw total r hr rtotal acc ask free decode y hcap hopt i hi
        (σ h) b hb' hnb'
    exact e2.trans e1.symm
  exact refit_flip_cap rB hrB σ hσ E hE acc (ask i) hq d hflip

/-- dual_bound with the cap required only at atoms of positive weight. -/
private theorem support_dual_bound {I : Type} [Fintype I] (w v : I → ℝ)
    (buy : I → Bool) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (x y : ℝ)
    (cap : ∀ i, 0 < w i → v i ≤ if buy i then y else x) :
    ∑ i, w i * v i ≤ (1 - CalibrationDecision.mass w buy) * x
      + CalibrationDecision.mass w buy * y := by
  have h1 : ∑ i, w i * v i ≤ ∑ i, w i * (if buy i then y else x) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : 0 < w i
    · exact mul_le_mul_of_nonneg_left (cap i hi) (hw i)
    · have h0 : w i = 0 := le_antisymm (not_lt.mp hi) (hw i)
      exact le_of_eq (by rw [h0, zero_mul, zero_mul])
  exact le_trans h1
    (CalibrationDecision.dual_bound w (fun i => if buy i then y else x) buy hw total x y
      (fun i => le_refl _))

/-- Lift of atomwise prior caps through arbitrary thinning (Section 5, last step).
Under a prior r, suppose every unpaid action succeeds with probability at most x and
every purchasing atom of positive weight, with its own question and decoder, with
probability at most y.
Then a policy guaranteeing t in every state satisfies t ≤ (1 - q) x + q y, where q is
its purchase mass. The purchase decision buy may depend on the atom in any way. -/
theorem prior_cap_purchase_bound {I H A : Type} [Fintype I] [Fintype H]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (r : H → ℝ) (hr : ∀ h, 0 ≤ r h) (rtotal : ∑ h, r h = 1)
    (acc : H → A → Bool) (buy : I → Bool) (ask : I → H → Bool) (free : I → A)
    (decode : I → Bool → A) (x y t : ℝ)
    (hfree : ∀ a : A, ∑ h, r h * (if acc h a then (1 : ℝ) else 0) ≤ x)
    (hpaid : ∀ i, 0 < w i → buy i = true →
      ∑ h, r h * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) ≤ y)
    (htarget : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h) :
    t ≤ (1 - CalibrationDecision.mass w buy) * x + CalibrationDecision.mass w buy * y := by
  have hstate : ∀ h, t ≤ ∑ i, w i *
      (if acc h (CalibrationDecision.action buy ask free decode i h) then (1 : ℝ) else 0) := by
    intro h
    first
      | exact htarget h
      | simpa [CalibrationDecision.success] using htarget h
  have h1 : t ≤ ∑ h, r h * (∑ i, w i *
      (if acc h (CalibrationDecision.action buy ask free decode i h) then (1 : ℝ) else 0)) :=
    le_prior_average r hr rtotal
      (fun h => ∑ i, w i *
        (if acc h (CalibrationDecision.action buy ask free decode i h) then (1 : ℝ) else 0))
      t hstate
  have h2 : t ≤ ∑ i, w i * (∑ h, r h *
      (if acc h (CalibrationDecision.action buy ask free decode i h) then (1 : ℝ) else 0)) :=
    le_trans h1 (le_of_eq (sum_swap_weights w r
      (fun i h =>
        if acc h (CalibrationDecision.action buy ask free decode i h) then (1 : ℝ) else 0)))
  have hatom : ∀ i, 0 < w i → (∑ h, r h *
      (if acc h (CalibrationDecision.action buy ask free decode i h) then (1 : ℝ) else 0))
      ≤ if buy i then y else x := by
    intro i hi
    by_cases hb : buy i = true
    · have e : ∀ h, CalibrationDecision.action buy ask free decode i h
          = decode i (ask i h) := by
        intro h
        first
          | exact if_pos hb
          | simp [CalibrationDecision.action, hb]
      have es : ∑ h, r h *
          (if acc h (CalibrationDecision.action buy ask free decode i h) then (1 : ℝ) else 0)
          = ∑ h, r h * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [e h]
      rw [if_pos hb]
      exact le_trans (le_of_eq es) (hpaid i hi hb)
    · have e : ∀ h, CalibrationDecision.action buy ask free decode i h = free i := by
        intro h
        first
          | exact if_neg hb
          | simp [CalibrationDecision.action, hb]
      have es : ∑ h, r h *
          (if acc h (CalibrationDecision.action buy ask free decode i h) then (1 : ℝ) else 0)
          = ∑ h, r h * (if acc h (free i) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [e h]
      rw [if_neg hb]
      exact le_trans (le_of_eq es) (hfree (free i))
  exact le_trans h2
    (support_dual_bound w
      (fun i => ∑ h, r h *
        (if acc h (CalibrationDecision.action buy ask free decode i h) then (1 : ℝ) else 0))
      buy hw total x y hatom)

/-- Purchase-rate form of prior_cap_purchase_bound: t - x ≤ q (y - x). For x < y this is
q ≥ (t - x) / (y - x). -/
theorem prior_cap_purchase_rate {I H A : Type} [Fintype I] [Fintype H]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (r : H → ℝ) (hr : ∀ h, 0 ≤ r h) (rtotal : ∑ h, r h = 1)
    (acc : H → A → Bool) (buy : I → Bool) (ask : I → H → Bool) (free : I → A)
    (decode : I → Bool → A) (x y t : ℝ)
    (hfree : ∀ a : A, ∑ h, r h * (if acc h a then (1 : ℝ) else 0) ≤ x)
    (hpaid : ∀ i, 0 < w i → buy i = true →
      ∑ h, r h * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) ≤ y)
    (htarget : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h) :
    t - x ≤ CalibrationDecision.mass w buy * (y - x) := by
  have hb := prior_cap_purchase_bound w hw total r hr rtotal acc buy ask free decode
    x y t hfree hpaid htarget
  linarith

/-! ## Section 1 over real weights: the universal bound in the decision model

The universal bound is derived here from actual finite policies. The least favorable singleton prior r1 and pair prior r2 are
supplied as dual certificates; their existence (minimax) is not proved here. -/

private theorem ind_nonneg (p : Bool) : (0 : ℝ) ≤ (if p then (1 : ℝ) else 0) := by
  cases p <;> norm_num

private theorem ind_or (p q : Bool) :
    (if (p || q) then (1 : ℝ) else 0)
      = (if p then (1 : ℝ) else 0)
        + (1 - (if p then (1 : ℝ) else 0)) * (if q then (1 : ℝ) else 0) := by
  cases p <;> cases q <;> norm_num

private theorem decode_le_cover {H A : Type} (acc : H → A → Bool) (d : Bool → A)
    (h : H) (b : Bool) :
    (if acc h (d b) then (1 : ℝ) else 0)
      ≤ (if (acc h (d false) || acc h (d true)) then (1 : ℝ) else 0) := by
  cases b <;> cases h0 : acc h (d false) <;> cases h1 : acc h (d true) <;> norm_num

private theorem decode_le_add {H A : Type} (acc : H → A → Bool) (d : Bool → A)
    (h : H) (b : Bool) :
    (if acc h (d b) then (1 : ℝ) else 0)
      ≤ (if acc h (d false) then (1 : ℝ) else 0)
        + (if acc h (d true) then (1 : ℝ) else 0) := by
  cases b <;> cases h0 : acc h (d false) <;> cases h1 : acc h (d true) <;> norm_num

/-- A mixture of values each at most y is at most y. -/
private theorem mixture_le {K : Type} [Fintype K] (m g : K → ℝ)
    (hm : ∀ k, 0 ≤ m k) (mtotal : ∑ k, m k = 1) (y : ℝ) (hg : ∀ k, g k ≤ y) :
    ∑ k, m k * g k ≤ y := by
  have h1 : ∑ k, m k * g k ≤ ∑ k, m k * y :=
    Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hg k) (hm k))
  have h2 : ∑ k, m k * y = y := by
    rw [← Finset.sum_mul, mtotal, one_mul]
  linarith

private theorem prior_affine {S : Type} [Fintype S] (r f : S → ℝ)
    (rtotal : ∑ s, r s = 1) (c x : ℝ) :
    ∑ s, r s * (f s * c + x) = (∑ s, r s * f s) * c + x := by
  have e : ∑ s, r s * (f s * c + x) = ∑ s, (r s * f s * c + r s * x) := by
    apply Finset.sum_congr rfl
    intro s _
    first | linarith | rw [mul_add, mul_assoc]
  have e1 : ∑ s, r s * f s * c = (∑ s, r s * f s) * c := by
    rw [Finset.sum_mul]
  have e2 : ∑ s, r s * x = x := by
    rw [← Finset.sum_mul, rtotal, one_mul]
  rw [e, Finset.sum_add_distrib, e1, e2]

private theorem append_expand {K : Type} [Fintype K] (m f g : K → ℝ) (c : ℝ)
    (mtotal : ∑ k, m k = 1) (hg : ∀ k, g k = c + (1 - c) * f k) :
    ∑ k, m k * g k = c + (1 - c) * (∑ k, m k * f k) := by
  have e1 : ∑ k, m k * g k = ∑ k, (m k * c + (1 - c) * (m k * f k)) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hg k]
    first | linarith | rw [mul_add, mul_left_comm]
  have e2 : ∑ k, m k * c = c := by
    rw [← Finset.sum_mul, mtotal, one_mul]
  have e3 : ∑ k, (1 - c) * (m k * f k) = (1 - c) * (∑ k, m k * f k) := by
    rw [Finset.mul_sum]
  rw [e1, Finset.sum_add_distrib, e2, e3]

private theorem real_cancel (p q c : ℝ) (hc : 0 < c) (h : p * c ≤ q * c) : p ≤ q := by
  by_cases hle : p ≤ q
  · exact hle
  · exfalso
    have h0 : 0 < p - q := by
      have h1 := not_le.mp hle
      linarith
    have h2 := mul_pos h0 hc
    linarith

private theorem exists_quotient (p c : ℝ) (hc : 0 < c) : ∃ z : ℝ, z * c = p := by
  have hne := hc.ne'
  have e : p / c * c = p := by
    first
      | exact div_mul_cancel₀ p hne
      | rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  exact ⟨p / c, e⟩

private theorem mass_unit {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (buy : I → Bool) :
    0 ≤ CalibrationDecision.mass w buy ∧ CalibrationDecision.mass w buy ≤ 1 := by
  have h0 : 0 ≤ CalibrationDecision.mass w buy := by
    unfold CalibrationDecision.mass
    apply Finset.sum_nonneg
    intro i _
    cases h : buy i <;> simp [h, hw i]
  have h1 : CalibrationDecision.mass w buy ≤ ∑ i, w i := by
    unfold CalibrationDecision.mass
    apply Finset.sum_le_sum
    intro i _
    cases h : buy i <;> simp [h, hw i]
  exact ⟨h0, by linarith⟩

/-- Appending inequality (Section 1). Under a prior r for which every two-action range
has coverage at most y, append to a fixed action a an independent draw from a lottery m
that guarantees x in every state. If z is the r-success of a, then z + (1 - z) x ≤ y. -/
theorem append_singleton_cap {K H A : Type} [Fintype K] [Fintype H]
    (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (mtotal : ∑ k, m k = 1) (pick : K → A)
    (r : H → ℝ) (hr : ∀ h, 0 ≤ r h) (rtotal : ∑ h, r h = 1)
    (acc : H → A → Bool) (x y : ℝ)
    (hx : ∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
    (hcap : ∀ a0 a1 : A,
      ∑ h, r h * (if (acc h a0 || acc h a1) then (1 : ℝ) else 0) ≤ y)
    (a : A) :
    (∑ h, r h * (if acc h a then (1 : ℝ) else 0)) * (1 - x) + x ≤ y := by
  have hpt : ∀ h, (if acc h a then (1 : ℝ) else 0) * (1 - x) + x
      ≤ ∑ k, m k * (if (acc h a || acc h (pick k)) then (1 : ℝ) else 0) := by
    intro h
    have e1 : ∑ k, m k * (if (acc h a || acc h (pick k)) then (1 : ℝ) else 0)
        = (if acc h a then (1 : ℝ) else 0)
          + (1 - (if acc h a then (1 : ℝ) else 0))
            * (∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0)) :=
      append_expand m (fun k => if acc h (pick k) then (1 : ℝ) else 0)
        (fun k => if (acc h a || acc h (pick k)) then (1 : ℝ) else 0)
        (if acc h a then (1 : ℝ) else 0) mtotal
        (fun k => ind_or (acc h a) (acc h (pick k)))
    have hA0 : 0 ≤ 1 - (if acc h a then (1 : ℝ) else 0) := by
      have hA := ind_le_one (acc h a)
      linarith
    have hs := mul_le_mul_of_nonneg_left (hx h) hA0
    rw [e1]
    linarith
  have h1 : ∑ h, r h * ((if acc h a then (1 : ℝ) else 0) * (1 - x) + x)
      ≤ ∑ h, r h * (∑ k, m k * (if (acc h a || acc h (pick k)) then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (hpt h) (hr h))
  have h2 : ∑ h, r h * ((if acc h a then (1 : ℝ) else 0) * (1 - x) + x)
      = (∑ h, r h * (if acc h a then (1 : ℝ) else 0)) * (1 - x) + x :=
    prior_affine r (fun h => if acc h a then (1 : ℝ) else 0) rtotal (1 - x) x
  have h3 : ∑ h, r h * (∑ k, m k * (if (acc h a || acc h (pick k)) then (1 : ℝ) else 0))
      = ∑ k, m k * (∑ h, r h * (if (acc h a || acc h (pick k)) then (1 : ℝ) else 0)) :=
    sum_swap_weights m r
      (fun k h => if (acc h a || acc h (pick k)) then (1 : ℝ) else 0)
  have h4 : ∑ k, m k * (∑ h, r h * (if (acc h a || acc h (pick k)) then (1 : ℝ) else 0))
      ≤ y :=
    mixture_le m
      (fun k => ∑ h, r h * (if (acc h a || acc h (pick k)) then (1 : ℝ) else 0))
      hm mtotal y (fun k => hcap a (pick k))
  exact le_trans (le_of_eq h2.symm) (le_trans h1 (le_trans (le_of_eq h3) h4))

/-- Singleton-prior bounds (Section 1): u ≤ j min(x, 1 - x). If under a prior r every
action succeeds with probability at most x, a policy with purchase mass j guaranteeing
t everywhere satisfies t - x ≤ j x and t - x ≤ j (1 - x). -/
theorem joint_singleton_prior_bounds {I H A : Type} [Fintype I] [Fintype H]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (r : H → ℝ) (hr : ∀ h, 0 ≤ r h) (rtotal : ∑ h, r h = 1)
    (acc : H → A → Bool) (buy : I → Bool) (ask : I → H → Bool) (free : I → A)
    (decode : I → Bool → A) (x t : ℝ)
    (hsingle : ∀ a : A, ∑ h, r h * (if acc h a then (1 : ℝ) else 0) ≤ x)
    (htarget : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h) :
    t - x ≤ CalibrationDecision.mass w buy * x
      ∧ t - x ≤ CalibrationDecision.mass w buy * (1 - x) := by
  have hadd : ∀ i, ∑ h, r h * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)
      ≤ 2 * x := by
    intro i
    have h1 : ∑ h, r h * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)
        ≤ ∑ h, (r h * (if acc h (decode i false) then (1 : ℝ) else 0)
          + r h * (if acc h (decode i true) then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro h _
      have hc := mul_le_mul_of_nonneg_left
        (decode_le_add acc (decode i) h (ask i h)) (hr h)
      linarith
    rw [Finset.sum_add_distrib] at h1
    have h2 := hsingle (decode i false)
    have h3 := hsingle (decode i true)
    linarith
  have hunit : ∀ i, ∑ h, r h * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)
      ≤ 1 := by
    intro i
    exact mixture_le r (fun h => if acc h (decode i (ask i h)) then (1 : ℝ) else 0)
      hr rtotal 1 (fun h => ind_le_one (acc h (decode i (ask i h))))
  have b1 := prior_cap_purchase_rate w hw total r hr rtotal acc buy ask free decode
    x (2 * x) t hsingle (fun i _ _ => hadd i) htarget
  have b2 := prior_cap_purchase_rate w hw total r hr rtotal acc buy ask free decode
    x 1 t hsingle (fun i _ _ => hunit i) htarget
  exact ⟨by linarith, b2⟩

/-- Algebraic core of the universal bound, with u = t - x and W = y - x. -/
theorem real_frontier_core (j x u W : ℝ) (hj0 : 0 ≤ j) (hj1 : j ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (h1 : u ≤ j * x) (h2 : u ≤ j * (1 - x))
    (h3 : (1 - x) * (u + (1 - j) * x) ≤ W * (1 - j * x)) :
    u ≤ j * (2 - j) * W := by
  have hja : 0 ≤ 1 - j := by linarith
  have hxa : 0 ≤ 1 - x := by linarith
  have hjx : 0 ≤ (1 - j) * x := mul_nonneg hja hx0
  have hD : 0 < 1 - j * x := by linarith
  have hc : 0 ≤ j * (2 - j) := mul_nonneg hj0 (by linarith)
  have hk : 0 ≤ (1 - j) * ((1 - j) + j * x) :=
    mul_nonneg hja (add_nonneg hja (mul_nonneg hj0 hx0))
  have hM := mul_le_mul_of_nonneg_left h3 hc
  have hF : u * (1 - j * x) ≤ j * (2 - j) * ((1 - x) * (u + (1 - j) * x)) := by
    by_cases hx : x ≤ 1 / 2
    · have p1 : 0 ≤ j * x * ((1 - j) * (1 - 2 * x)) :=
        mul_nonneg (mul_nonneg hj0 hx0) (mul_nonneg hja (by linarith))
      have p2 : 0 ≤ (j * x - u) * ((1 - j) * ((1 - j) + j * x)) :=
        mul_nonneg (by linarith) hk
      linarith
    · have hx2 := not_le.mp hx
      have p1 : 0 ≤ j * (1 - x) * ((1 - j) * (1 - j) * (2 * x - 1)) :=
        mul_nonneg (mul_nonneg hj0 hxa) (mul_nonneg (mul_nonneg hja hja) (by linarith))
      have p2 : 0 ≤ (j * (1 - x) - u) * ((1 - j) * ((1 - j) + j * x)) :=
        mul_nonneg (by linarith) hk
      linarith
  exact real_cancel u (j * (2 - j) * W) (1 - j * x) hD (by linarith)

private theorem real_cancel_lt (p q c : ℝ) (hc : 0 < c) (h : p * c < q * c) : p < q := by
  by_cases hlt : p < q
  · exact hlt
  · exfalso
    have h2 := mul_le_mul_of_nonneg_right (not_lt.mp hlt) (le_of_lt hc)
    linarith

/-- Equality in the universal bound forces x = 1/2 and u = j x when 0 < j < 1. -/
theorem real_frontier_eq (j x u W : ℝ) (hj0 : 0 < j) (hj1 : j < 1) (hx0 : 0 < x)
    (hx1 : x < 1) (h1 : u ≤ j * x) (h2 : u ≤ j * (1 - x))
    (h3 : (1 - x) * (u + (1 - j) * x) ≤ W * (1 - j * x))
    (heq : u = j * (2 - j) * W) : x = 1 / 2 ∧ u = j * x := by
  have hja : 0 < 1 - j := by linarith
  have hK : 0 < (1 - j) * ((1 - j) + j * x) :=
    mul_pos hja (add_pos hja (mul_pos hj0 hx0))
  have hM := mul_le_mul_of_nonneg_left h3
    (le_of_lt (mul_pos hj0 (by linarith : 0 < 2 - j)))
  have hE : u * (1 - j * x) = j * (2 - j) * (W * (1 - j * x)) := by
    rw [heq]
    first | exact mul_assoc _ _ _ | linarith
  have p2 : 0 ≤ (j * x - u) * ((1 - j) * ((1 - j) + j * x)) :=
    mul_nonneg (by linarith) (le_of_lt hK)
  have p3 : 0 ≤ (j * (1 - x) - u) * ((1 - j) * ((1 - j) + j * x)) :=
    mul_nonneg (by linarith) (le_of_lt hK)
  have hx : x = 1 / 2 := by
    apply le_antisymm
    · by_cases h : x ≤ 1 / 2
      · exact h
      · exfalso
        have h0 := not_le.mp h
        have p1 := mul_pos (mul_pos hj0 (by linarith : 0 < 1 - x))
          (mul_pos (mul_pos hja hja) (by linarith : 0 < 2 * x - 1))
        linarith
    · by_cases h : 1 / 2 ≤ x
      · exact h
      · exfalso
        have h0 := not_le.mp h
        have p1 := mul_pos (mul_pos hj0 hx0) (mul_pos hja (by linarith : 0 < 1 - 2 * x))
        linarith
  apply And.intro hx
  have p0 : j * x * ((1 - j) * (1 - 2 * x)) = 0 := by
    have h0 : 1 - 2 * x = 0 := by linarith
    rw [h0, mul_zero, mul_zero]
  have hz := real_cancel (j * x - u) 0 ((1 - j) * ((1 - j) + j * x)) hK (by linarith)
  exact le_antisymm h1 (by linarith)

/-- The singleton cap z = (y - x) / (1 - x) is strictly below y when x > 0 and y < 1. -/
theorem singleton_cap_lt (x y z : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy : y < 1)
    (hz : z * (1 - x) = y - x) : z < y := by
  have h := mul_pos hx0 (by linarith : 0 < 1 - y)
  exact real_cancel_lt z y (1 - x) (by linarith) (by linarith)

private theorem frontier_of_caps (j x y t z : ℝ) (hj0 : 0 ≤ j) (hj1 : j ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (h1 : t - x ≤ j * x) (h2 : t - x ≤ j * (1 - x))
    (hz : z * (1 - x) = y - x) (hb : t ≤ (1 - j) * z + j * y) :
    t - x ≤ j * (2 - j) * (y - x) := by
  have hxa : 0 ≤ 1 - x := by linarith
  have hm := mul_le_mul_of_nonneg_left hb hxa
  have hz2 : (1 - j) * (z * (1 - x)) = (1 - j) * (y - x) := by rw [hz]
  have h3 : (1 - x) * ((t - x) + (1 - j) * x) ≤ (y - x) * (1 - j * x) := by linarith
  exact real_frontier_core j x (t - x) (y - x) hj0 hj1 hx0 hx1 h1 h2 h3

/-- Universal bound in the decision model. Let the lottery m guarantee x with single
actions, let r1 be a prior bounding every single action by x, and let r2 be a prior
bounding every two-action range by y. Any policy of purchase mass j that guarantees t
in every state satisfies t - x ≤ j (2 - j) (y - x). -/
theorem model_universal_bound {I K H A : Type} [Fintype I] [Fintype K] [Fintype H]
    (acc : H → A → Bool)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A) (decode : I → Bool → A)
    (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (mtotal : ∑ k, m k = 1) (pick : K → A)
    (r1 : H → ℝ) (hr1 : ∀ h, 0 ≤ r1 h) (r1total : ∑ h, r1 h = 1)
    (r2 : H → ℝ) (hr2 : ∀ h, 0 ≤ r2 h) (r2total : ∑ h, r2 h = 1)
    (x y t : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hpick : ∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
    (hone : ∀ a : A, ∑ h, r1 h * (if acc h a then (1 : ℝ) else 0) ≤ x)
    (htwo : ∀ a0 a1 : A,
      ∑ h, r2 h * (if (acc h a0 || acc h a1) then (1 : ℝ) else 0) ≤ y)
    (htarget : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h) :
    t - x ≤ CalibrationDecision.mass w buy * (2 - CalibrationDecision.mass w buy)
      * (y - x) := by
  have hxpos : 0 < 1 - x := by linarith
  apply Exists.elim (exists_quotient (y - x) (1 - x) hxpos)
  intro z hz
  have hzcap : ∀ a : A, ∑ h, r2 h * (if acc h a then (1 : ℝ) else 0) ≤ z := by
    intro a
    have hap := append_singleton_cap m hm mtotal pick r2 hr2 r2total acc x y hpick htwo a
    exact real_cancel (∑ h, r2 h * (if acc h a then (1 : ℝ) else 0)) z (1 - x) hxpos
      (by linarith)
  have hpaid : ∀ i, buy i = true →
      ∑ h, r2 h * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) ≤ y := by
    intro i _
    have hc : ∑ h, r2 h * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)
        ≤ ∑ h, r2 h *
          (if (acc h (decode i false) || acc h (decode i true)) then (1 : ℝ) else 0) :=
      Finset.sum_le_sum (fun h _ =>
        mul_le_mul_of_nonneg_left (decode_le_cover acc (decode i) h (ask i h)) (hr2 h))
    exact le_trans hc (htwo (decode i false) (decode i true))
  have hb := prior_cap_purchase_bound w hw total r2 hr2 r2total acc buy ask free decode
    z y t hzcap (fun i _ => hpaid i) htarget
  have hs := joint_singleton_prior_bounds w hw total r1 hr1 r1total acc buy ask free
    decode x t hone htarget
  have hj := mass_unit w hw total buy
  exact frontier_of_caps (CalibrationDecision.mass w buy) x y t z hj.1 hj.2 hx0 hx1
    hs.1 hs.2 hz hb

/-! ## Independent mixing of a singleton lottery and a full-purchase lottery

With probability 1 - q play an atom of the singleton lottery without purchase, and
with probability q play an atom of the full-purchase lottery with its own question. -/

noncomputable def mixWeight {K L : Type} (q : ℝ) (m : K → ℝ) (n : L → ℝ) :
    Sum K L → ℝ :=
  Sum.elim (fun k => (1 - q) * m k) (fun l => q * n l)

noncomputable def mixBuy {K L : Type} : Sum K L → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

noncomputable def mixAsk {K L H : Type} (ask : L → H → Bool) : Sum K L → H → Bool :=
  Sum.elim (fun _ _ => false) ask

noncomputable def mixFree {K L A : Type} (pick : K → A) (free : L → A) : Sum K L → A :=
  Sum.elim pick free

noncomputable def mixDecode {K L A : Type} (pick : K → A) (dec : L → Bool → A) :
    Sum K L → Bool → A :=
  Sum.elim (fun k _ => pick k) dec

private theorem sum_elim_split {K L : Type} [Fintype K] [Fintype L]
    (f : K → ℝ) (g : L → ℝ) :
    ∑ i : Sum K L, Sum.elim f g i = (∑ k, f k) + ∑ l, g l := by
  first
    | exact Fintype.sum_sum_type (Sum.elim f g)
    | simp [Fintype.sum_sum_type]
    | simp

theorem mixWeight_nonneg {K L : Type} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (n : L → ℝ) (hn : ∀ l, 0 ≤ n l) (i : Sum K L) :
    0 ≤ mixWeight q m n i := by
  have hqa : 0 ≤ 1 - q := by linarith
  have h1 : ∀ k, 0 ≤ mixWeight q m n (Sum.inl k) := by
    intro k
    have e : mixWeight q m n (Sum.inl k) = (1 - q) * m k := rfl
    rw [e]
    exact mul_nonneg hqa (hm k)
  have h2 : ∀ l, 0 ≤ mixWeight q m n (Sum.inr l) := by
    intro l
    have e : mixWeight q m n (Sum.inr l) = q * n l := rfl
    rw [e]
    exact mul_nonneg hq0 (hn l)
  cases i
  · exact h1 _
  · exact h2 _

theorem mixWeight_total {K L : Type} [Fintype K] [Fintype L] (q : ℝ)
    (m : K → ℝ) (mtotal : ∑ k, m k = 1) (n : L → ℝ) (ntotal : ∑ l, n l = 1) :
    ∑ i : Sum K L, mixWeight q m n i = 1 := by
  have e1 : ∑ k, (1 - q) * m k = 1 - q := by
    rw [← Finset.mul_sum, mtotal, mul_one]
  have e2 : ∑ l, q * n l = q := by
    rw [← Finset.mul_sum, ntotal, mul_one]
  have e3 : ∑ i : Sum K L, mixWeight q m n i
      = (∑ k, (1 - q) * m k) + ∑ l, q * n l :=
    sum_elim_split (fun k => (1 - q) * m k) (fun l => q * n l)
  linarith

/-- The mixture purchases with probability exactly q. -/
theorem mix_purchase_rate {K L : Type} [Fintype K] [Fintype L] (q : ℝ)
    (m : K → ℝ) (n : L → ℝ) (ntotal : ∑ l, n l = 1) :
    CalibrationDecision.mass (mixWeight q m n) mixBuy = q := by
  have e : CalibrationDecision.mass (mixWeight q m n) mixBuy
      = ∑ i : Sum K L, Sum.elim (fun _ : K => (0 : ℝ)) (fun l : L => q * n l) i := by
    unfold CalibrationDecision.mass
    apply Finset.sum_congr rfl
    intro i _
    cases i
    · first | rfl | simp [mixWeight, mixBuy]
    · first | rfl | simp [mixWeight, mixBuy]
  have e1 : ∑ _k : K, (0 : ℝ) = 0 := Finset.sum_const_zero
  have e2 : ∑ l, q * n l = q := by
    rw [← Finset.mul_sum, ntotal, mul_one]
  rw [e, sum_elim_split, e1, e2, zero_add]

/-- Question commitment: every purchasing atom of positive weight in the mixture asks a
question of a positive-weight atom of the full-purchase lottery n. -/
theorem mix_question_support {K L H : Type} (q : ℝ) (m : K → ℝ) (n : L → ℝ)
    (hn : ∀ l, 0 ≤ n l) (ask : L → H → Bool) (i : Sum K L)
    (hb : mixBuy i = true) (hi : 0 < mixWeight q m n i) :
    ∃ l, 0 < n l ∧ mixAsk ask i = ask l := by
  have key : ∀ l, 0 < q * n l → 0 < n l := by
    intro l hl
    by_cases h0 : 0 < n l
    · exact h0
    · exfalso
      have h1 : n l = 0 := le_antisymm (not_lt.mp h0) (hn l)
      rw [h1, mul_zero] at hl
      exact lt_irrefl _ hl
  have h2 : ∀ l, 0 < mixWeight q m n (Sum.inr l) →
      ∃ l1, 0 < n l1 ∧ mixAsk (K := K) ask (Sum.inr l) = ask l1 :=
    fun l hl => ⟨l, key l hl, rfl⟩
  cases i
  · first
      | exact absurd hb Bool.false_ne_true
      | simp [mixBuy] at hb
  · exact h2 _ hi

/-- The mixture guarantees (1 - q) x + q y in any state in which its two components
guarantee x and y. -/
theorem mix_success {K L H A : Type} [Fintype K] [Fintype L] (acc : H → A → Bool)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : K → ℝ) (pick : K → A)
    (n : L → ℝ) (ask : L → H → Bool) (free : L → A) (dec : L → Bool → A)
    (x y : ℝ) (h : H)
    (hx : x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
    (hy : y ≤ CalibrationDecision.success n (fun _ => true) ask free dec
      (fun a => if acc h a then (1 : ℝ) else 0) h) :
    (1 - q) * x + q * y
      ≤ CalibrationDecision.success (mixWeight q m n) mixBuy (mixAsk ask)
        (mixFree pick free) (mixDecode pick dec)
        (fun a => if acc h a then (1 : ℝ) else 0) h := by
  have hqa : 0 ≤ 1 - q := by linarith
  have e : CalibrationDecision.success (mixWeight q m n) mixBuy (mixAsk ask)
        (mixFree pick free) (mixDecode pick dec)
        (fun a => if acc h a then (1 : ℝ) else 0) h
      = ∑ i : Sum K L, Sum.elim
          (fun k : K => (1 - q) * m k * (if acc h (pick k) then (1 : ℝ) else 0))
          (fun l : L => q * n l * (if acc h (dec l (ask l h)) then (1 : ℝ) else 0)) i := by
    unfold CalibrationDecision.success
    apply Finset.sum_congr rfl
    intro i _
    cases i
    · first | rfl | simp [mixWeight, mixBuy, mixFree, CalibrationDecision.action]
    · first | rfl | simp [mixWeight, mixBuy, mixAsk, mixDecode, CalibrationDecision.action]
  have s1 : ∑ k, (1 - q) * m k * (if acc h (pick k) then (1 : ℝ) else 0)
      = (1 - q) * (∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    first | exact mul_assoc _ _ _ | linarith
  have s2 : ∑ l, q * n l * (if acc h (dec l (ask l h)) then (1 : ℝ) else 0)
      = q * (∑ l, n l * (if acc h (dec l (ask l h)) then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    first | exact mul_assoc _ _ _ | linarith
  have hy2 : y ≤ ∑ l, n l * (if acc h (dec l (ask l h)) then (1 : ℝ) else 0) :=
    le_trans hy (le_of_eq (full_purchase_success n ask free dec
      (fun a => if acc h a then (1 : ℝ) else 0) h))
  have b1 := mul_le_mul_of_nonneg_left hx hqa
  have b2 := mul_le_mul_of_nonneg_left hy2 hq0
  rw [e, sum_elim_split, s1, s2]
  exact add_le_add b1 b2

/-- Universal upper half of the frontier, from policies to policies (Section 1). Given a
singleton lottery m guaranteeing x, a full-purchase lottery n guaranteeing y, matching
dual priors r1 and r2, and any joint policy of purchase mass j guaranteeing a target t
with x ≤ t ≤ y and x < y, there is a policy that asks only questions supported by n,
purchases with probability q ≤ j (2 - j) and guarantees t in every state. -/
theorem committed_refit_below_frontier {I K L H A : Type}
    [Fintype I] [Fintype K] [Fintype L] [Fintype H]
    (acc : H → A → Bool)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A) (decode : I → Bool → A)
    (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (mtotal : ∑ k, m k = 1) (pick : K → A)
    (n : L → ℝ) (hn : ∀ l, 0 ≤ n l) (ntotal : ∑ l, n l = 1)
    (askF : L → H → Bool) (freeF : L → A) (decF : L → Bool → A)
    (r1 : H → ℝ) (hr1 : ∀ h, 0 ≤ r1 h) (r1total : ∑ h, r1 h = 1)
    (r2 : H → ℝ) (hr2 : ∀ h, 0 ≤ r2 h) (r2total : ∑ h, r2 h = 1)
    (x y t : ℝ) (hxy : x < y) (hxt : x ≤ t) (hty : t ≤ y)
    (hpick : ∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
    (hfull : ∀ h, y ≤ CalibrationDecision.success n (fun _ => true) askF freeF decF
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hone : ∀ a : A, ∑ h, r1 h * (if acc h a then (1 : ℝ) else 0) ≤ x)
    (htwo : ∀ a0 a1 : A,
      ∑ h, r2 h * (if (acc h a0 || acc h a1) then (1 : ℝ) else 0) ≤ y)
    (htarget : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      q ≤ CalibrationDecision.mass w buy * (2 - CalibrationDecision.mass w buy) ∧
      (∀ i : Sum K L, 0 ≤ mixWeight q m n i) ∧
      (∑ i : Sum K L, mixWeight q m n i = 1) ∧
      CalibrationDecision.mass (mixWeight q m n) mixBuy = q ∧
      (∀ i : Sum K L, mixBuy i = true → 0 < mixWeight q m n i →
        ∃ l, 0 < n l ∧ mixAsk askF i = askF l) ∧
      (∀ h, t ≤ CalibrationDecision.success (mixWeight q m n) mixBuy (mixAsk askF)
        (mixFree pick freeF) (mixDecode pick decF)
        (fun a => if acc h a then (1 : ℝ) else 0) h) := by
  have hS : ∀ h, CalibrationDecision.success n (fun _ => true) askF freeF decF
      (fun a => if acc h a then (1 : ℝ) else 0) h ≤ 1 := by
    intro h
    have s1 : ∑ l, n l * (if acc h (decF l (askF l h)) then (1 : ℝ) else 0) ≤ 1 :=
      mixture_le n (fun l => if acc h (decF l (askF l h)) then (1 : ℝ) else 0)
        hn ntotal 1 (fun l => ind_le_one (acc h (decF l (askF l h))))
    exact le_trans (le_of_eq (full_purchase_success n askF freeF decF
      (fun a => if acc h a then (1 : ℝ) else 0) h)) s1
  have hy1 : y ≤ 1 :=
    le_trans
      (le_prior_average r1 hr1 r1total
        (fun h => CalibrationDecision.success n (fun _ => true) askF freeF decF
          (fun a => if acc h a then (1 : ℝ) else 0) h) y hfull)
      (mixture_le r1
        (fun h => CalibrationDecision.success n (fun _ => true) askF freeF decF
          (fun a => if acc h a then (1 : ℝ) else 0) h) hr1 r1total 1 hS)
  have hx1 : x < 1 := by linarith
  have hx0 : 0 ≤ x := by
    have h1 : ∑ k, m k * (∑ h, r1 h * (if acc h (pick k) then (1 : ℝ) else 0)) ≤ x :=
      mixture_le m (fun k => ∑ h, r1 h * (if acc h (pick k) then (1 : ℝ) else 0))
        hm mtotal x (fun k => hone (pick k))
    have h2 : 0 ≤ ∑ k, m k * (∑ h, r1 h * (if acc h (pick k) then (1 : ℝ) else 0)) :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (hm k)
        (Finset.sum_nonneg (fun h _ => mul_nonneg (hr1 h) (ind_nonneg (acc h (pick k))))))
    exact le_trans h2 h1
  have hU := model_universal_bound acc w hw total buy ask free decode m hm mtotal pick
    r1 hr1 r1total r2 hr2 r2total x y t hx0 hx1 hpick hone htwo htarget
  have hyx : 0 < y - x := by linarith
  apply Exists.elim (exists_quotient (t - x) (y - x) hyx)
  intro q hq
  have hq0 : 0 ≤ q := real_cancel 0 q (y - x) hyx (by linarith)
  have hq1 : q ≤ 1 := real_cancel q 1 (y - x) hyx (by linarith)
  have hq2 : q ≤ CalibrationDecision.mass w buy * (2 - CalibrationDecision.mass w buy) :=
    real_cancel q (CalibrationDecision.mass w buy * (2 - CalibrationDecision.mass w buy))
      (y - x) hyx (by linarith)
  have ht : t ≤ (1 - q) * x + q * y := by linarith
  exact ⟨q, hq0, hq1, hq2,
    fun i => mixWeight_nonneg q hq0 hq1 m hm n hn i,
    mixWeight_total q m mtotal n ntotal,
    mix_purchase_rate q m n ntotal,
    fun i hb hi => mix_question_support q m n hn askF i hb hi,
    fun h => le_trans ht (mix_success acc q hq0 hq1 m pick n askF freeF decF x y h
      (hpick h) (hfull h))⟩

/-! ## The refitted rate as an optimum over all committed policies

A question is supported when some finite full-purchase lottery that guarantees y asks
it with positive probability. A committed policy may combine questions supported by
different lotteries, redesign every decoder and thin purchases arbitrarily. -/

/-- The question g is asked with positive probability by some finite full-purchase
lottery that guarantees y in every state. -/
noncomputable def SupportedQuestion {H A : Type} (acc : H → A → Bool) (y : ℝ)
    (g : H → Bool) : Prop :=
  ∃ I : Type, ∃ instI : Fintype I, ∃ w : I → ℝ, ∃ ask : I → H → Bool,
    ∃ free : I → A, ∃ decode : I → Bool → A, ∃ i : I,
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ h, y ≤ CalibrationDecision.success w (fun _ => true) ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h) ∧
      0 < w i ∧ ask i = g

/-- The number q is the purchase rate of a finite policy that guarantees t in every
state and purchases only supported questions. -/
noncomputable def CommittedRate {H A : Type} (acc : H → A → Bool) (y t q : ℝ) : Prop :=
  ∃ J : Type, ∃ instJ : Fintype J, ∃ v : J → ℝ, ∃ buy : J → Bool,
    ∃ ask : J → H → Bool, ∃ free : J → A, ∃ decode : J → Bool → A,
      (∀ k, 0 ≤ v k) ∧ (∑ k, v k = 1) ∧
      (∀ k, buy k = true → 0 < v k → SupportedQuestion acc y (ask k)) ∧
      (∀ h, t ≤ CalibrationDecision.success v buy ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h) ∧
      CalibrationDecision.mass v buy = q

/-- Combinatorial property of an instance used in Section 5. Let e be a range of prior
coverage exactly y under r. Every refitted range d either has coverage at most y under
rB, or admits a bijection of states that preserves rB, an event E of rB-mass y and the
acceptance of e, such that on E the range e is single and no action of d is acceptable
both before and after the bijection. In the construction e is a designated Z pair, E is
the event that the state has type B and this pair is single, and the bijection reverses
the Y orientations of B states. -/
noncomputable def RangeDichotomy {H A : Type} [Fintype H] (r rB : H → ℝ)
    (acc : H → A → Bool) (y : ℝ) : Prop :=
  ∀ e : Bool → A,
    (∑ h, r h * (if (acc h (e false) || acc h (e true)) then (1 : ℝ) else 0) = y) →
    ∀ d : Bool → A,
      (∑ h, rB h * (if (acc h (d false) || acc h (d true)) then (1 : ℝ) else 0) ≤ y) ∨
      (∃ σ : Equiv H H, ∃ E : H → Bool,
        (∀ h, rB (σ h) = rB h) ∧ (∀ h, E (σ h) = E h) ∧
        (∀ h, E h = true →
          ∃ b : Bool, acc h (e b) = true ∧ acc h (e (!b)) = false) ∧
        (∀ h b, acc (σ h) (e b) = acc h (e b)) ∧
        (∀ h b, E h = true → (acc h (d b) && acc (σ h) (d b)) = false) ∧
        CalibrationDecision.mass rB E = y)

/-- Section 5 for every supported question and every refitted decoder. The lottery that
supports the question is arbitrary, so the bound holds over the union of the supports of
all full-purchase lotteries guaranteeing y. -/
theorem supported_refit_cap {H A : Type} [Fintype H]
    (r : H → ℝ) (hr : ∀ h, 0 < r h) (rtotal : ∑ h, r h = 1)
    (rB : H → ℝ) (hrB : ∀ h, 0 ≤ rB h) (rBtotal : ∑ h, rB h = 1)
    (acc : H → A → Bool) (y : ℝ) (hy : 2 / 3 ≤ y)
    (hcap : ∀ a0 a1 : A,
      ∑ h, r h * (if (acc h a0 || acc h a1) then (1 : ℝ) else 0) ≤ y)
    (hrange : RangeDichotomy r rB acc y)
    (g : H → Bool) (hg : SupportedQuestion acc y g) (d : Bool → A) :
    ∑ h, rB h * (if acc h (d (g h)) then (1 : ℝ) else 0) ≤ y := by
  unfold SupportedQuestion at hg
  unfold RangeDichotomy at hrange
  apply Exists.elim hg
  intro I h1
  apply Exists.elim h1
  intro instI h2
  apply Exists.elim h2
  intro w h3
  apply Exists.elim h3
  intro ask h4
  apply Exists.elim h4
  intro free h5
  apply Exists.elim h5
  intro decode h6
  apply Exists.elim h6
  intro i h7
  have hw : ∀ k, 0 ≤ w k := h7.1
  have total : ∑ k, w k = 1 := h7.2.1
  have hopt := h7.2.2.1
  have hi : 0 < w i := h7.2.2.2.1
  have hask : ask i = g := h7.2.2.2.2
  have hsat := full_purchase_saturation w hw total r hr rtotal acc ask free decode y
    hcap hopt i hi
  have hdich := hrange (decode i) hsat.1 d
  rw [← hask]
  apply Or.elim hdich
  · intro hcov
    have hc : ∑ h, rB h * (if acc h (d (ask i h)) then (1 : ℝ) else 0)
        ≤ ∑ h, rB h *
          (if (acc h (d false) || acc h (d true)) then (1 : ℝ) else 0) :=
      Finset.sum_le_sum (fun h _ =>
        mul_le_mul_of_nonneg_left (decode_le_cover acc d h (ask i h)) (hrB h))
    exact le_trans hc hcov
  · intro hex
    apply Exists.elim hex
    intro σ hs
    apply Exists.elim hs
    intro E hE
    have hc := refit_cap_of_disclosure w hw total r hr rtotal acc ask free decode y
      hcap hopt i hi rB hrB σ hE.1 E hE.2.1 hE.2.2.1 hE.2.2.2.1 d hE.2.2.2.2.1
    have hmE : CalibrationDecision.mass rB E = y := hE.2.2.2.2.2
    linarith

/-- Exact refitted rate on a certified instance. Let m guarantee x with single actions
and w guarantee y under full purchase. Let the full-support prior r bound every
two-action range by y, let the prior rB bound every single action by x, and let the
range dichotomy hold. Then the least purchase rate among all committed policies that
guarantee t exists and equals (t - x) / (y - x), stated without division. -/
theorem certified_refit_value {I K H A : Type} [Fintype I] [Fintype K] [Fintype H]
    (acc : H → A → Bool)
    (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (mtotal : ∑ k, m k = 1) (pick : K → A)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (ask : I → H → Bool) (free : I → A) (decode : I → Bool → A)
    (r : H → ℝ) (hr : ∀ h, 0 < r h) (rtotal : ∑ h, r h = 1)
    (rB : H → ℝ) (hrB : ∀ h, 0 ≤ rB h) (rBtotal : ∑ h, rB h = 1)
    (x y t : ℝ) (hy : 2 / 3 ≤ y) (hxy : x < y) (hxt : x ≤ t) (hty : t ≤ y)
    (hpick : ∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
    (hopt : ∀ h, y ≤ CalibrationDecision.success w (fun _ => true) ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hcap : ∀ a0 a1 : A,
      ∑ h, r h * (if (acc h a0 || acc h a1) then (1 : ℝ) else 0) ≤ y)
    (hone : ∀ a : A, ∑ h, rB h * (if acc h a then (1 : ℝ) else 0) ≤ x)
    (hrange : RangeDichotomy r rB acc y) :
    ∃ q0 : ℝ, q0 * (y - x) = t - x ∧ CommittedRate acc y t q0 ∧
      (∀ q : ℝ, CommittedRate acc y t q → q0 ≤ q) := by
  have hyx : 0 < y - x := by linarith
  apply Exists.elim (exists_quotient (t - x) (y - x) hyx)
  intro q0 hq
  have hq0 : 0 ≤ q0 := real_cancel 0 q0 (y - x) hyx (by linarith)
  have hq1 : q0 ≤ 1 := real_cancel q0 1 (y - x) hyx (by linarith)
  have ht : t ≤ (1 - q0) * x + q0 * y := by linarith
  have hsup : ∀ i : Sum K I, mixBuy i = true → 0 < mixWeight q0 m w i →
      SupportedQuestion acc y (mixAsk ask i) := by
    intro i hb hi
    apply Exists.elim (mix_question_support q0 m w hw ask i hb hi)
    intro l hl
    have hl1 : 0 < w l := hl.1
    have hl2 : mixAsk ask i = ask l := hl.2
    unfold SupportedQuestion
    exact ⟨I, inferInstance, w, ask, free, decode, l, hw, total, hopt, hl1, hl2.symm⟩
  have hattain : CommittedRate acc y t q0 := by
    unfold CommittedRate
    exact ⟨Sum K I, inferInstance, mixWeight q0 m w, mixBuy, mixAsk ask,
      mixFree pick free, mixDecode pick decode,
      fun i => mixWeight_nonneg q0 hq0 hq1 m hm w hw i,
      mixWeight_total q0 m mtotal w total,
      hsup,
      fun h => le_trans ht (mix_success acc q0 hq0 hq1 m pick w ask free decode x y h
        (hpick h) (hopt h)),
      mix_purchase_rate q0 m w total⟩
  have hlower : ∀ q : ℝ, CommittedRate acc y t q → q0 ≤ q := by
    intro q hqr
    unfold CommittedRate at hqr
    apply Exists.elim hqr
    intro J h1
    apply Exists.elim h1
    intro instJ h2
    apply Exists.elim h2
    intro v h3
    apply Exists.elim h3
    intro buy h4
    apply Exists.elim h4
    intro ask2 h5
    apply Exists.elim h5
    intro free2 h6
    apply Exists.elim h6
    intro dec2 h7
    have hv : ∀ k, 0 ≤ v k := h7.1
    have vtotal : ∑ k, v k = 1 := h7.2.1
    have hcommit : ∀ k, buy k = true → 0 < v k → SupportedQuestion acc y (ask2 k) :=
      h7.2.2.1
    have htarget := h7.2.2.2.1
    have hmass : CalibrationDecision.mass v buy = q := h7.2.2.2.2
    have hb := prior_cap_purchase_rate v hv vtotal rB hrB rBtotal acc buy ask2 free2 dec2
      x y t hone
      (fun k hk hbk => supported_refit_cap r hr rtotal rB hrB rBtotal acc y hy hcap hrange
        (ask2 k) (hcommit k hbk hk) (dec2 k)) htarget
    rw [hmass] at hb
    exact real_cancel q0 q (y - x) hyx (by linarith)
  exact ⟨q0, hq, hattain, hlower⟩

/-! ## A factored finite family discharging the range dichotomy

The state is ((c, (s, z)), (T, (v, o))). The bit T marks type A. The bits v and o are
the Y and Z orientations. The coordinates c, s, z index three balanced incidence
matrices f, gd, oc. The actions are X i, Y (g, l) and Z (q, l) with a label l.

* X i is accepted on A states always and on B states when f c i holds.
* Y (g, l) is accepted on B states when l = v, and on A states when l = false and
  gd s g holds.
* Z (q, l) is accepted when l = o and oc z q holds, in both types.

This is a variant of the written construction: one orientation bit serves all Y groups
and one serves all Z groups. The target quantifies over all finite instances, so the
variant is an admissible witness. -/

noncomputable def hit (b : Bool) : ℝ := if b then 1 else 0

noncomputable def lab (l v : Bool) : Bool := cond l v (!v)

noncomputable def quarter : ℝ := 1 / 4

private theorem quarter_four : 4 * quarter = 1 := by
  unfold quarter
  norm_num

private theorem quarter_pos : 0 < quarter := by
  unfold quarter
  norm_num

private theorem hit_le_one (b : Bool) : hit b ≤ 1 := by
  cases b <;> norm_num [hit]

/-! ### Boolean fiber computations -/

private theorem bXX (b : Bool) :
    (hit b + hit b) + (hit b + hit b) ≤ hit b * 4 + 0 := by
  cases b <;> norm_num [hit]

private theorem bDup (b : Bool) :
    (hit (b || b) + hit (b || b)) + (hit (b || b) + hit (b || b)) ≤ hit b * 4 + 0 := by
  cases b <;> norm_num [hit]

private theorem bXY (b l : Bool) :
    (hit (b || lab l true) + hit (b || lab l true))
      + (hit (b || lab l false) + hit (b || lab l false)) ≤ hit b * 2 + 2 := by
  cases b <;> cases l <;> norm_num [hit, lab]

private theorem bXZ (b l e : Bool) :
    (hit (b || (lab l true && e)) + hit (b || (lab l false && e)))
      + (hit (b || (lab l true && e)) + hit (b || (lab l false && e))) ≤ hit b * 2 + 2 := by
  cases b <;> cases l <;> cases e <;> norm_num [hit, lab]

private theorem bYZ (l m e : Bool) :
    (hit (lab l true || (lab m true && e)) + hit (lab l true || (lab m false && e)))
      + (hit (lab l false || (lab m true && e)) + hit (lab l false || (lab m false && e)))
      ≤ 3 := by
  cases l <;> cases m <;> cases e <;> norm_num [hit, lab]

private theorem bYY (l k : Bool) (hne : ¬ (k = (!l))) :
    (hit (lab l true || lab k true) + hit (lab l true || lab k true))
      + (hit (lab l false || lab k false) + hit (lab l false || lab k false)) ≤ 2 := by
  cases l <;> cases k <;> first | exact (hne rfl).elim | norm_num [hit, lab]

private theorem bZZ (l k e g : Bool) (hne : ¬ (k = (!l))) :
    (hit ((lab l true && e) || (lab k true && g))
        + hit ((lab l false && e) || (lab k false && g)))
      + (hit ((lab l true && e) || (lab k true && g))
        + hit ((lab l false && e) || (lab k false && g))) ≤ 2 := by
  cases l <;> cases k <;> first
    | exact (hne rfl).elim
    | cases e <;> cases g <;> norm_num [hit, lab]

private theorem bZZo (l k e g : Bool) (hl : k = (!l)) :
    (hit ((lab l true && e) || (lab k true && g))
        + hit ((lab l false && e) || (lab k false && g)))
      + (hit ((lab l true && e) || (lab k true && g))
        + hit ((lab l false && e) || (lab k false && g))) = hit e * 2 + hit g * 2 := by
  rw [hl]
  cases l <;> cases e <;> cases g <;> norm_num [hit, lab]

private theorem bYA {J : Type} (l k : Bool) (j0 j1 : J) (g : J → Bool) (hl : k = (!l)) :
    (hit (((!l) && g j0) || ((!k) && g j1)) + hit (((!l) && g j0) || ((!k) && g j1)))
      + (hit (((!l) && g j0) || ((!k) && g j1)) + hit (((!l) && g j0) || ((!k) && g j1)))
      ≤ hit (g (cond l j1 j0)) * 4 + 0 := by
  rw [hl]
  cases l <;> cases h0 : g j0 <;> cases h1 : g j1 <;> norm_num [hit, h0, h1]

private theorem bOpp (l k o e g : Bool) (hl : k = (!l)) :
    ((lab l o && e) && (lab k o && g)) = false := by
  rw [hl]
  cases l <;> cases o <;> cases e <;> cases g <;> rfl

private theorem bFlip (t l v e : Bool) (ht : t = false) :
    ((cond t e (lab l v)) && (cond t e (lab l (!v)))) = false := by
  rw [ht]
  cases l <;> cases v <;> rfl

private theorem bSplit (t p q : Bool) (h : ((!t) && (p || q)) = true)
    (hn : (p && q) = false) :
    t = false ∧ ((p = true ∧ q = false) ∨ (q = true ∧ p = false)) := by
  revert h hn
  cases t <;> cases p <;> cases q <;> decide

private theorem bMass (t c : Bool) (w q : ℝ) :
    (if ((!t) && c) then w * (cond t (0 : ℝ) (1 - 0) * q) else 0)
      = w * (cond t (0 : ℝ) (1 - 0) * q) * hit c := by
  cases t <;> cases c <;> norm_num [hit]

private theorem bMono (t b : Bool) : hit b ≤ hit (t || b) := by
  cases t <;> cases b <;> norm_num [hit]

private theorem bSelf (o e : Bool) : hit (lab o o && e) = hit e := by
  cases o <;> cases e <;> norm_num [hit, lab]

private theorem bXA (t b : Bool) (ht : t = true) : hit (t || b) = 1 := by
  rw [ht]
  cases b <;> norm_num [hit]

private theorem bAskB (t v e : Bool) (ht : t = false) :
    hit (cond t ((!(cond t false v)) && e) (lab (cond t false v) v)) = 1 := by
  rw [ht]
  cases v <;> cases e <;> norm_num [hit, lab]

private theorem bAskA (t v e : Bool) (ht : t = true) :
    hit (cond t ((!(cond t false v)) && e) (lab (cond t false v) v)) = hit e := by
  rw [ht]
  cases v <;> cases e <;> norm_num [hit, lab]

private theorem not_self_opp (l : Bool) : ¬ (l = (!l)) := by
  cases l <;> decide

/-! ### The two-type prior and its fibers -/

/-- Prior with mass p on type A, independent of the index k and of two fair bits. -/
noncomputable def typePrior {K : Type} (wt : K → ℝ) (p : ℝ)
    (h : K × (Bool × (Bool × Bool))) : ℝ :=
  wt h.1 * (cond h.2.1 p (1 - p) * quarter)

/-- Sum of F over the two orientation bits at fixed type and index. -/
noncomputable def fiberSum {K : Type} (F : K × (Bool × (Bool × Bool)) → ℝ) (T : Bool)
    (k : K) : ℝ :=
  (F (k, (T, (true, true))) + F (k, (T, (true, false))))
    + (F (k, (T, (false, true))) + F (k, (T, (false, false))))

private theorem sum_state {K : Type} [Fintype K] (F : K × (Bool × (Bool × Bool)) → ℝ) :
    ∑ h : K × (Bool × (Bool × Bool)), F h
      = ∑ k : K, (fiberSum F true k + fiberSum F false k) := by
  simp only [fiberSum, Fintype.sum_prod_type, Fintype.sum_bool]

theorem typePrior_sum {K : Type} [Fintype K] (wt : K → ℝ) (p : ℝ)
    (F : K × (Bool × (Bool × Bool)) → ℝ) :
    4 * (∑ h : K × (Bool × (Bool × Bool)), typePrior wt p h * F h)
      = p * (∑ k, wt k * fiberSum F true k)
        + (1 - p) * (∑ k, wt k * fiberSum F false k) := by
  have e1 : ∀ k, fiberSum (fun h => typePrior wt p h * F h) true k
      + fiberSum (fun h => typePrior wt p h * F h) false k
      = quarter * p * (wt k * fiberSum F true k)
        + quarter * (1 - p) * (wt k * fiberSum F false k) := by
    intro k
    have a1 : ∀ v o : Bool,
        typePrior wt p (k, (true, (v, o))) = wt k * (p * quarter) := fun _ _ => rfl
    have a2 : ∀ v o : Bool,
        typePrior wt p (k, (false, (v, o))) = wt k * ((1 - p) * quarter) := fun _ _ => rfl
    unfold fiberSum
    simp only [a1, a2]
    first | linarith | grind
  have e2 : ∑ k, (fiberSum (fun h => typePrior wt p h * F h) true k
      + fiberSum (fun h => typePrior wt p h * F h) false k)
      = ∑ k, (quarter * p * (wt k * fiberSum F true k)
        + quarter * (1 - p) * (wt k * fiberSum F false k)) :=
    Finset.sum_congr rfl (fun k _ => e1 k)
  have e3 : ∑ k, (quarter * p * (wt k * fiberSum F true k)
        + quarter * (1 - p) * (wt k * fiberSum F false k))
      = quarter * p * (∑ k, wt k * fiberSum F true k)
        + quarter * (1 - p) * (∑ k, wt k * fiberSum F false k) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have e4 : quarter * p * (∑ k, wt k * fiberSum F true k)
        + quarter * (1 - p) * (∑ k, wt k * fiberSum F false k)
      = quarter * (p * (∑ k, wt k * fiberSum F true k)
        + (1 - p) * (∑ k, wt k * fiberSum F false k)) := by
    first | linarith | grind
  have e : ∑ h : K × (Bool × (Bool × Bool)), typePrior wt p h * F h
      = quarter * (p * (∑ k, wt k * fiberSum F true k)
        + (1 - p) * (∑ k, wt k * fiberSum F false k)) :=
    (sum_state (fun h => typePrior wt p h * F h)).trans (e2.trans (e3.trans e4))
  rw [e, ← mul_assoc, quarter_four, one_mul]

private theorem typePrior_pos {K : Type} (wt : K → ℝ) (hwt : ∀ k, 0 < wt k) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (h : K × (Bool × (Bool × Bool))) :
    0 < typePrior wt p h := by
  have hc : ∀ b : Bool, 0 < cond b p (1 - p) := by
    intro b
    have h1 : 0 < 1 - p := by linarith
    cases b
    · exact h1
    · exact hp0
  unfold typePrior
  exact mul_pos (hwt h.1) (mul_pos (hc h.2.1) quarter_pos)

private theorem typePrior_nonneg {K : Type} (wt : K → ℝ) (hwt : ∀ k, 0 ≤ wt k) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : K × (Bool × (Bool × Bool))) :
    0 ≤ typePrior wt p h := by
  have hc : ∀ b : Bool, 0 ≤ cond b p (1 - p) := by
    intro b
    have h1 : 0 ≤ 1 - p := by linarith
    cases b
    · exact h1
    · exact hp0
  unfold typePrior
  exact mul_nonneg (hwt h.1) (mul_nonneg (hc h.2.1) (le_of_lt quarter_pos))

private theorem typePrior_total {K : Type} [Fintype K] (wt : K → ℝ)
    (wtotal : ∑ k, wt k = 1) (p : ℝ) :
    ∑ h : K × (Bool × (Bool × Bool)), typePrior wt p h = 1 := by
  have e1 : ∀ T : Bool, ∑ k, wt k
      * fiberSum (fun _ : K × (Bool × (Bool × Bool)) => (1 : ℝ)) T k = 4 := by
    intro T
    have e2 : ∀ k, wt k * fiberSum (fun _ : K × (Bool × (Bool × Bool)) => (1 : ℝ)) T k
        = wt k * 4 := by
      intro k
      unfold fiberSum
      norm_num
    rw [Finset.sum_congr rfl (fun k _ => e2 k), ← Finset.sum_mul, wtotal, one_mul]
  have e : 4 * (∑ h : K × (Bool × (Bool × Bool)), typePrior wt p h * (1 : ℝ))
      = p * (∑ k, wt k * fiberSum (fun _ : K × (Bool × (Bool × Bool)) => (1 : ℝ)) true k)
        + (1 - p) * (∑ k, wt k
          * fiberSum (fun _ : K × (Bool × (Bool × Bool)) => (1 : ℝ)) false k) :=
    typePrior_sum wt p (fun _ => (1 : ℝ))
  have e3 : ∑ h : K × (Bool × (Bool × Bool)), typePrior wt p h * (1 : ℝ)
      = ∑ h : K × (Bool × (Bool × Bool)), typePrior wt p h :=
    Finset.sum_congr rfl (fun h _ => mul_one _)
  rw [e1 true, e1 false] at e
  linarith

private theorem fiberSum_le_four {K : Type} (F : K × (Bool × (Bool × Bool)) → ℝ)
    (hF : ∀ h, F h ≤ 1) (T : Bool) (k : K) : fiberSum F T k ≤ 4 := by
  have h1 := hF (k, (T, (true, true)))
  have h2 := hF (k, (T, (true, false)))
  have h3 := hF (k, (T, (false, true)))
  have h4 := hF (k, (T, (false, false)))
  unfold fiberSum
  linarith

/-- Bound a prior average by a bound on its type-B fibers through one marginal. -/
private theorem prior_le_of_fiber {K C : Type} [Fintype K] [Fintype C] (W : K → ℝ)
    (hW : ∀ k, 0 ≤ W k) (Wtotal : ∑ k, W k = 1) (proj : K → C) (m : C → ℝ)
    (hmarg : ∀ F : C → ℝ, ∑ k, W k * F (proj k) = ∑ c, m c * F c)
    (F : K × (Bool × (Bool × Bool)) → ℝ) (hF : ∀ h, F h ≤ 1) (G : C → ℝ)
    (hG : ∀ k, fiberSum F false k ≤ G (proj k)) (s : ℝ)
    (hs : ∑ c, m c * G c ≤ 4 * s) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ h : K × (Bool × (Bool × Bool)), typePrior W p h * F h ≤ p + (1 - p) * s := by
  have h1 : ∑ k, W k * fiberSum F false k ≤ ∑ k, W k * G (proj k) :=
    Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hG k) (hW k))
  have h2 := hmarg G
  have h3 : ∑ k, W k * fiberSum F true k ≤ 4 :=
    mixture_le W (fiberSum F true) hW Wtotal 4 (fun k => fiberSum_le_four F hF true k)
  have h4 : ∑ k, W k * fiberSum F false k ≤ 4 * s := by linarith
  have e := typePrior_sum W p F
  have hp2 : 0 ≤ 1 - p := by linarith
  have m1 := mul_le_mul_of_nonneg_left h3 hp0
  have m2 := mul_le_mul_of_nonneg_left h4 hp2
  linarith

/-! ### Product weights and marginals -/

private theorem pair_fst {P R : Type} [Fintype P] [Fintype R] (m : P → ℝ) (n : R → ℝ)
    (hn : ∑ q, n q = 1) (F : P → ℝ) :
    ∑ k : P × R, m k.1 * n k.2 * F k.1 = ∑ c, m c * F c := by
  have e : ∀ c, ∑ q, m c * n q * F c = m c * F c := by
    intro c
    rw [← Finset.sum_mul, ← Finset.mul_sum, hn, mul_one]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun c _ => e c)

private theorem pair_snd {P R : Type} [Fintype P] [Fintype R] (m : P → ℝ) (n : R → ℝ)
    (hm : ∑ c, m c = 1) (F : R → ℝ) :
    ∑ k : P × R, m k.1 * n k.2 * F k.2 = ∑ q, n q * F q := by
  have e : ∀ c, ∑ q, m c * n q * F q = m c * (∑ q, n q * F q) := by
    intro c
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    exact mul_assoc _ _ _
  have e2 : ∑ c, m c * (∑ q, n q * F q) = ∑ q, n q * F q := by
    rw [← Finset.sum_mul, hm, one_mul]
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl (fun c _ => e c)).trans e2

private theorem pair_total {P R : Type} [Fintype P] [Fintype R] (m : P → ℝ) (n : R → ℝ)
    (hm : ∑ c, m c = 1) (hn : ∑ q, n q = 1) :
    ∑ k : P × R, m k.1 * n k.2 = 1 := by
  have e : ∑ k : P × R, m k.1 * n k.2 * (1 : ℝ) = ∑ c, m c * (1 : ℝ) :=
    pair_fst m n hn (fun _ => (1 : ℝ))
  simp only [mul_one] at e
  exact e.trans hm

noncomputable def tripleWeight {Cx Cy Cz : Type} (μ : Cx → ℝ) (κ : Cy → ℝ) (ζ : Cz → ℝ)
    (k : Cx × (Cy × Cz)) : ℝ :=
  μ k.1 * (κ k.2.1 * ζ k.2.2)

private theorem tripleWeight_pos {Cx Cy Cz : Type} (μ : Cx → ℝ) (κ : Cy → ℝ)
    (ζ : Cz → ℝ) (h1 : ∀ c, 0 < μ c) (h2 : ∀ c, 0 < κ c) (h3 : ∀ c, 0 < ζ c)
    (k : Cx × (Cy × Cz)) : 0 < tripleWeight μ κ ζ k := by
  unfold tripleWeight
  exact mul_pos (h1 k.1) (mul_pos (h2 k.2.1) (h3 k.2.2))

/-- The three index coordinates are independent with the stated marginals. -/
theorem tripleWeight_marginals {Cx Cy Cz : Type} [Fintype Cx] [Fintype Cy] [Fintype Cz]
    (μ : Cx → ℝ) (κ : Cy → ℝ) (ζ : Cz → ℝ) (hμ : ∑ c, μ c = 1) (hκ : ∑ c, κ c = 1)
    (hζ : ∑ c, ζ c = 1) :
    (∀ F : Cx → ℝ, ∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k * F k.1 = ∑ c, μ c * F c) ∧
    (∀ F : Cy → ℝ, ∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k * F k.2.1
      = ∑ c, κ c * F c) ∧
    (∀ F : Cz → ℝ, ∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k * F k.2.2
      = ∑ c, ζ c * F c) ∧
    (∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k = 1) := by
  have hq : ∑ q : Cy × Cz, κ q.1 * ζ q.2 = 1 := pair_total κ ζ hκ hζ
  unfold tripleWeight
  exact ⟨fun F => pair_fst μ (fun q : Cy × Cz => κ q.1 * ζ q.2) hq F,
    fun F => (pair_snd μ (fun q : Cy × Cz => κ q.1 * ζ q.2) hμ (fun q => F q.1)).trans
      (pair_fst κ ζ hζ F),
    fun F => (pair_snd μ (fun q : Cy × Cz => κ q.1 * ζ q.2) hμ (fun q => F q.2)).trans
      (pair_snd κ ζ hκ F),
    pair_total μ (fun q : Cy × Cz => κ q.1 * ζ q.2) hμ hq⟩

private theorem prior_two {S : Type} [Fintype S] (r f g : S → ℝ) :
    ∑ s, r s * (f s * 2 + g s * 2) = (∑ s, r s * f s) * 2 + (∑ s, r s * g s) * 2 := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  linarith

/-! ### The acceptance relation -/

/-- Weighted incidence matrix with all row and column averages equal to d. The row
weights are strictly positive. -/
noncomputable def BalancedDesign {C I : Type} [Fintype C] [Fintype I] (m : C → ℝ)
    (n : I → ℝ) (f : C → I → Bool) (d : ℝ) : Prop :=
  (∀ c, 0 < m c) ∧ (∑ c, m c = 1) ∧ (∀ i, 0 ≤ n i) ∧ (∑ i, n i = 1) ∧
    (∀ c, ∑ i, n i * hit (f c i) = d) ∧ (∀ i, ∑ c, m c * hit (f c i) = d)

noncomputable def factoredAcc {Cx Cy Cz I J Q : Type} (f : Cx → I → Bool)
    (gd : Cy → J → Bool) (oc : Cz → Q → Bool)
    (h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)))
    (a : Sum I (Sum (J × Bool) (Q × Bool))) : Bool :=
  Sum.elim (fun i : I => (h.2.1 || f h.1.1 i))
    (Sum.elim
      (fun u : J × Bool => cond h.2.1 ((!u.2) && gd h.1.2.1 u.1) (lab u.2 h.2.2.1))
      (fun z : Q × Bool => (lab z.2 h.2.2.2 && oc h.1.2.2 z.1))) a

noncomputable def covers {H A : Type} (acc : H → A → Bool) (a0 a1 : A) (h : H) : ℝ :=
  hit (acc h a0 || acc h a1)

noncomputable def LooseRange {K A : Type} [Fintype K] (W : K → ℝ)
    (acc : K × (Bool × (Bool × Bool)) → A → Bool) (s : ℝ) (a0 a1 : A) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    ∑ h : K × (Bool × (Bool × Bool)), typePrior W p h * covers acc a0 a1 h
      ≤ p + (1 - p) * s

private theorem loose_symm {K A : Type} [Fintype K] (W : K → ℝ)
    (acc : K × (Bool × (Bool × Bool)) → A → Bool) (s : ℝ) (a0 a1 : A)
    (hL : LooseRange W acc s a0 a1) : LooseRange W acc s a1 a0 := by
  unfold LooseRange at hL ⊢
  intro p hp0 hp1
  have e : ∑ h : K × (Bool × (Bool × Bool)), typePrior W p h * covers acc a1 a0 h
      = ∑ h : K × (Bool × (Bool × Bool)), typePrior W p h * covers acc a0 a1 h := by
    apply Finset.sum_congr rfl
    intro h _
    exact congrArg (fun b => typePrior W p h * hit b) (Bool.or_comm (acc h a1) (acc h a0))
  exact le_trans (le_of_eq e) (hL p hp0 hp1)

/-- Every range is loose, or an oppositely labelled Y range, or an oppositely labelled
Z range. -/
noncomputable def FactoredClass {K I J Q : Type} [Fintype K] (W : K → ℝ)
    (acc : K × (Bool × (Bool × Bool)) → Sum I (Sum (J × Bool) (Q × Bool)) → Bool)
    (s : ℝ) (a0 a1 : Sum I (Sum (J × Bool) (Q × Bool))) : Prop :=
  LooseRange W acc s a0 a1 ∨
    (∃ u0 : J × Bool, ∃ u1 : J × Bool,
      a0 = Sum.inr (Sum.inl u0) ∧ a1 = Sum.inr (Sum.inl u1) ∧ u1.2 = (!u0.2)) ∨
    (∃ z0 : Q × Bool, ∃ z1 : Q × Bool,
      a0 = Sum.inr (Sum.inr z0) ∧ a1 = Sum.inr (Sum.inr z1) ∧ z1.2 = (!z0.2))

private theorem act_cases {I J Q : Type}
    (P : Sum I (Sum (J × Bool) (Q × Bool)) → Prop)
    (hX : ∀ i, P (Sum.inl i)) (hY : ∀ u, P (Sum.inr (Sum.inl u)))
    (hZ : ∀ z, P (Sum.inr (Sum.inr z))) (a : Sum I (Sum (J × Bool) (Q × Bool))) : P a := by
  have h2 : ∀ b : Sum (J × Bool) (Q × Bool), P (Sum.inr b) := by
    intro b
    cases b
    · exact hY _
    · exact hZ _
  cases a
  · exact hX _
  · exact h2 _

/-- Classification of all two-action ranges of the factored instance. -/
theorem factored_classify {Cx Cy Cz I J Q : Type} [Fintype Cx] [Fintype Cy] [Fintype Cz]
    [Fintype I] [Fintype J] [Fintype Q] (μ : Cx → ℝ) (ν : I → ℝ) (f : Cx → I → Bool)
    (κ : Cy → ℝ) (η : J → ℝ) (gd : Cy → J → Bool) (ζ : Cz → ℝ) (ξ : Q → ℝ)
    (oc : Cz → Q → Bool) (c0 y : ℝ) (hx : BalancedDesign μ ν f (1 / 2))
    (hc : BalancedDesign κ η gd c0) (hz : BalancedDesign ζ ξ oc y)
    (δ : ℝ) (hδ : δ ≤ 1 / 4)
    (hpair : ∀ i i1 : I, i ≠ i1 → ∑ c, μ c * hit (f c i || f c i1) ≤ 1 - δ)
    (a0 a1 : Sum I (Sum (J × Bool) (Q × Bool))) :
    FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ) a0 a1 := by
  unfold BalancedDesign at hx hc hz
  have hm := tripleWeight_marginals μ κ ζ hx.2.1 hc.2.1 hz.2.1
  have hW : ∀ k : Cx × (Cy × Cz), 0 ≤ tripleWeight μ κ ζ k :=
    fun k => le_of_lt (tripleWeight_pos μ κ ζ hx.1 hc.1 hz.1 k)
  have hμn : ∀ c, 0 ≤ μ c := fun c => le_of_lt (hx.1 c)
  have loose : ∀ (b0 b1 : Sum I (Sum (J × Bool) (Q × Bool))) (G : Cx → ℝ),
      (∀ k : Cx × (Cy × Cz), fiberSum (covers (factoredAcc f gd oc) b0 b1) false k
        ≤ G k.1) →
      (∑ c, μ c * G c ≤ 4 * (1 - δ)) →
      LooseRange (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ) b0 b1 := by
    intro b0 b1 G hG hs
    unfold LooseRange
    intro p hp0 hp1
    exact prior_le_of_fiber (tripleWeight μ κ ζ) hW hm.2.2.2 (fun k => k.1) μ hm.1
      (covers (factoredAcc f gd oc) b0 b1) (fun h => hit_le_one _) G hG (1 - δ) hs p hp0 hp1
  have t2 : (2 : ℝ) ≤ 4 * (1 - δ) := by linarith
  have t3 : (3 : ℝ) ≤ 4 * (1 - δ) := by linarith
  have c2 : ∑ c, μ c * (2 : ℝ) ≤ 4 * (1 - δ) :=
    mixture_le μ (fun _ => (2 : ℝ)) hμn hx.2.1 (4 * (1 - δ)) (fun _ => t2)
  have c3 : ∑ c, μ c * (3 : ℝ) ≤ 4 * (1 - δ) :=
    mixture_le μ (fun _ => (3 : ℝ)) hμn hx.2.1 (4 * (1 - δ)) (fun _ => t3)
  have cX : ∀ i, ∑ c, μ c * (hit (f c i) * 2 + 2) ≤ 4 * (1 - δ) := by
    intro i
    have e : ∑ c, μ c * (hit (f c i) * 2 + 2) = (∑ c, μ c * hit (f c i)) * 2 + 2 :=
      prior_affine μ (fun c => hit (f c i)) hx.2.1 2 2
    have s := hx.2.2.2.2.2 i
    linarith
  have cXX : ∀ i i1 : I, LooseRange (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ)
      (Sum.inl i) (Sum.inl i1) := by
    intro i i1
    have hb : ∑ c, μ c * hit (f c i || f c i1) ≤ 1 - δ := by
      by_cases hi : i = i1
      · rw [← hi]
        have e : ∑ c, μ c * hit (f c i || f c i) = ∑ c, μ c * hit (f c i) :=
          Finset.sum_congr rfl (fun c _ =>
            congrArg (fun b => μ c * hit b) (Bool.or_self (f c i)))
        have s := hx.2.2.2.2.2 i
        linarith
      · exact hpair i i1 hi
    have e : ∑ c, μ c * (hit (f c i || f c i1) * 4 + 0)
        = (∑ c, μ c * hit (f c i || f c i1)) * 4 + 0 :=
      prior_affine μ (fun c => hit (f c i || f c i1)) hx.2.1 4 0
    have hs : ∑ c, μ c * (hit (f c i || f c i1) * 4 + 0) ≤ 4 * (1 - δ) := by linarith
    apply loose (Sum.inl i) (Sum.inl i1) (fun c => hit (f c i || f c i1) * 4 + 0) _ hs
    intro k
    unfold fiberSum
    exact bXX (f k.1 i || f k.1 i1)
  have cXY : ∀ (i : I) (u : J × Bool), LooseRange (tripleWeight μ κ ζ)
      (factoredAcc f gd oc) (1 - δ) (Sum.inl i) (Sum.inr (Sum.inl u)) := by
    intro i u
    apply loose (Sum.inl i) (Sum.inr (Sum.inl u)) (fun c => hit (f c i) * 2 + 2) _ (cX i)
    intro k
    unfold fiberSum
    exact bXY (f k.1 i) u.2
  have cXZ : ∀ (i : I) (z : Q × Bool), LooseRange (tripleWeight μ κ ζ)
      (factoredAcc f gd oc) (1 - δ) (Sum.inl i) (Sum.inr (Sum.inr z)) := by
    intro i z
    apply loose (Sum.inl i) (Sum.inr (Sum.inr z)) (fun c => hit (f c i) * 2 + 2) _ (cX i)
    intro k
    unfold fiberSum
    exact bXZ (f k.1 i) z.2 (oc k.2.2 z.1)
  have cYZ : ∀ (u : J × Bool) (z : Q × Bool), LooseRange (tripleWeight μ κ ζ)
      (factoredAcc f gd oc) (1 - δ) (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr z)) := by
    intro u z
    apply loose (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr z)) (fun _ => (3 : ℝ)) _ c3
    intro k
    unfold fiberSum
    exact bYZ u.2 z.2 (oc k.2.2 z.1)
  have cYY : ∀ u0 u1 : J × Bool, FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc)
      (1 - δ) (Sum.inr (Sum.inl u0)) (Sum.inr (Sum.inl u1)) := by
    intro u0 u1
    unfold FactoredClass
    by_cases hl : u1.2 = (!u0.2)
    · exact Or.inr (Or.inl ⟨u0, u1, rfl, rfl, hl⟩)
    · apply Or.inl
      apply loose (Sum.inr (Sum.inl u0)) (Sum.inr (Sum.inl u1)) (fun _ => (2 : ℝ)) _ c2
      intro k
      unfold fiberSum
      exact bYY u0.2 u1.2 hl
  have cZZ : ∀ z0 z1 : Q × Bool, FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc)
      (1 - δ) (Sum.inr (Sum.inr z0)) (Sum.inr (Sum.inr z1)) := by
    intro z0 z1
    unfold FactoredClass
    by_cases hl : z1.2 = (!z0.2)
    · exact Or.inr (Or.inr ⟨z0, z1, rfl, rfl, hl⟩)
    · apply Or.inl
      apply loose (Sum.inr (Sum.inr z0)) (Sum.inr (Sum.inr z1)) (fun _ => (2 : ℝ)) _ c2
      intro k
      unfold fiberSum
      exact bZZ z0.2 z1.2 (oc k.2.2 z0.1) (oc k.2.2 z1.1) hl
  have lift : ∀ b0 b1 : Sum I (Sum (J × Bool) (Q × Bool)),
      LooseRange (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ) b0 b1 →
      FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ) b0 b1 := by
    intro b0 b1 hL
    unfold FactoredClass
    exact Or.inl hL
  have hX : ∀ (i : I) (b : Sum I (Sum (J × Bool) (Q × Bool))),
      FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ) (Sum.inl i) b :=
    fun i b => act_cases
      (fun b => FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ)
        (Sum.inl i) b)
      (fun i1 => lift _ _ (cXX i i1)) (fun u => lift _ _ (cXY i u))
      (fun z => lift _ _ (cXZ i z)) b
  have hY : ∀ (u : J × Bool) (b : Sum I (Sum (J × Bool) (Q × Bool))),
      FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ)
        (Sum.inr (Sum.inl u)) b :=
    fun u b => act_cases
      (fun b => FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ)
        (Sum.inr (Sum.inl u)) b)
      (fun i => lift _ _ (loose_symm _ _ _ _ _ (cXY i u))) (fun u1 => cYY u u1)
      (fun z => lift _ _ (cYZ u z)) b
  have hZ : ∀ (z : Q × Bool) (b : Sum I (Sum (J × Bool) (Q × Bool))),
      FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ)
        (Sum.inr (Sum.inr z)) b :=
    fun z b => act_cases
      (fun b => FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ)
        (Sum.inr (Sum.inr z)) b)
      (fun i => lift _ _ (loose_symm _ _ _ _ _ (cXZ i z)))
      (fun u => lift _ _ (loose_symm _ _ _ _ _ (cYZ u z))) (fun z1 => cZZ z z1) b
  exact act_cases
    (fun a => FactoredClass (tripleWeight μ κ ζ) (factoredAcc f gd oc) (1 - δ) a a1)
    (fun i => hX i a1) (fun u => hY u a1) (fun z => hZ z a1) a0

/-- Every single action succeeds with probability at most 1/2 under the type-B prior. -/
private theorem factored_single {Cx Cy Cz I J Q : Type} [Fintype Cx] [Fintype Cy]
    [Fintype Cz] [Fintype I] [Fintype J] [Fintype Q] (μ : Cx → ℝ) (ν : I → ℝ)
    (f : Cx → I → Bool) (κ : Cy → ℝ) (η : J → ℝ) (gd : Cy → J → Bool) (ζ : Cz → ℝ)
    (ξ : Q → ℝ) (oc : Cz → Q → Bool) (c0 y : ℝ) (hx : BalancedDesign μ ν f (1 / 2))
    (hc : BalancedDesign κ η gd c0) (hz : BalancedDesign ζ ξ oc y)
    (a : Sum I (Sum (J × Bool) (Q × Bool))) :
    ∑ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
      typePrior (tripleWeight μ κ ζ) 0 h * hit (factoredAcc f gd oc h a) ≤ 1 / 2 := by
  unfold BalancedDesign at hx hc hz
  have hm := tripleWeight_marginals μ κ ζ hx.2.1 hc.2.1 hz.2.1
  have hW : ∀ k : Cx × (Cy × Cz), 0 ≤ tripleWeight μ κ ζ k :=
    fun k => le_of_lt (tripleWeight_pos μ κ ζ hx.1 hc.1 hz.1 k)
  have hμn : ∀ c, 0 ≤ μ c := fun c => le_of_lt (hx.1 c)
  have base : ∀ (b : Sum I (Sum (J × Bool) (Q × Bool))) (G : Cx → ℝ),
      (∀ k : Cx × (Cy × Cz), fiberSum (covers (factoredAcc f gd oc) b b) false k
        ≤ G k.1) →
      (∑ c, μ c * G c ≤ 4 * (1 / 2)) →
      ∑ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
        typePrior (tripleWeight μ κ ζ) 0 h * hit (factoredAcc f gd oc h b) ≤ 1 / 2 := by
    intro b G hG hs
    have h1 := prior_le_of_fiber (tripleWeight μ κ ζ) hW hm.2.2.2 (fun k => k.1) μ hm.1
      (covers (factoredAcc f gd oc) b b) (fun h => hit_le_one _) G hG (1 / 2) hs 0
      le_rfl zero_le_one
    have e : ∑ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
        typePrior (tripleWeight μ κ ζ) 0 h * covers (factoredAcc f gd oc) b b h
        = ∑ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
          typePrior (tripleWeight μ κ ζ) 0 h * hit (factoredAcc f gd oc h b) := by
      apply Finset.sum_congr rfl
      intro h _
      exact congrArg (fun q => typePrior (tripleWeight μ κ ζ) 0 h * hit q)
        (Bool.or_self (factoredAcc f gd oc h b))
    linarith
  have t2 : (2 : ℝ) ≤ 4 * (1 / 2) := by norm_num
  have c2 : ∑ c, μ c * (2 : ℝ) ≤ 4 * (1 / 2) :=
    mixture_le μ (fun _ => (2 : ℝ)) hμn hx.2.1 (4 * (1 / 2)) (fun _ => t2)
  apply act_cases (fun b => ∑ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
    typePrior (tripleWeight μ κ ζ) 0 h * hit (factoredAcc f gd oc h b) ≤ 1 / 2)
  · intro i
    have e : ∑ c, μ c * (hit (f c i) * 4 + 0) = (∑ c, μ c * hit (f c i)) * 4 + 0 :=
      prior_affine μ (fun c => hit (f c i)) hx.2.1 4 0
    have s := hx.2.2.2.2.2 i
    have hs : ∑ c, μ c * (hit (f c i) * 4 + 0) ≤ 4 * (1 / 2) := by linarith
    apply base (Sum.inl i) (fun c => hit (f c i) * 4 + 0) _ hs
    intro k
    unfold fiberSum
    exact bDup (f k.1 i)
  · intro u
    apply base (Sum.inr (Sum.inl u)) (fun _ => (2 : ℝ)) _ c2
    intro k
    unfold fiberSum
    exact bYY u.2 u.2 (not_self_opp u.2)
  · intro z
    apply base (Sum.inr (Sum.inr z)) (fun _ => (2 : ℝ)) _ c2
    intro k
    unfold fiberSum
    exact bZZ z.2 z.2 (oc k.2.2 z.1) (oc k.2.2 z.1) (not_self_opp z.2)

/-- An oppositely labelled Z range has coverage exactly y under every type mixture. -/
theorem factored_Z_value {Cx Cy Cz I J Q : Type} [Fintype Cx] [Fintype Cy] [Fintype Cz]
    [Fintype I] [Fintype J] [Fintype Q] (μ : Cx → ℝ) (ν : I → ℝ) (f : Cx → I → Bool)
    (κ : Cy → ℝ) (η : J → ℝ) (gd : Cy → J → Bool) (ζ : Cz → ℝ) (ξ : Q → ℝ)
    (oc : Cz → Q → Bool) (c0 y : ℝ) (hx : BalancedDesign μ ν f (1 / 2))
    (hc : BalancedDesign κ η gd c0) (hz : BalancedDesign ζ ξ oc y)
    (z0 z1 : Q × Bool) (hl : z1.2 = (!z0.2)) (p : ℝ) :
    ∑ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)), typePrior (tripleWeight μ κ ζ) p h
      * covers (factoredAcc f gd oc) (Sum.inr (Sum.inr z0)) (Sum.inr (Sum.inr z1)) h
      = y := by
  unfold BalancedDesign at hx hc hz
  have hm := tripleWeight_marginals μ κ ζ hx.2.1 hc.2.1 hz.2.1
  have hf : ∀ T : Bool, ∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k
      * fiberSum (covers (factoredAcc f gd oc) (Sum.inr (Sum.inr z0))
        (Sum.inr (Sum.inr z1))) T k = 4 * y := by
    intro T
    have e1 : ∀ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k
        * fiberSum (covers (factoredAcc f gd oc) (Sum.inr (Sum.inr z0))
          (Sum.inr (Sum.inr z1))) T k
        = tripleWeight μ κ ζ k
          * (hit (oc k.2.2 z0.1) * 2 + hit (oc k.2.2 z1.1) * 2) := by
      intro k
      unfold fiberSum
      exact congrArg (fun r => tripleWeight μ κ ζ k * r)
        (bZZo z0.2 z1.2 (oc k.2.2 z0.1) (oc k.2.2 z1.1) hl)
    have e2 : ∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k
          * (hit (oc k.2.2 z0.1) * 2 + hit (oc k.2.2 z1.1) * 2)
        = ∑ s, ζ s * (hit (oc s z0.1) * 2 + hit (oc s z1.1) * 2) :=
      hm.2.2.1 (fun s => hit (oc s z0.1) * 2 + hit (oc s z1.1) * 2)
    have e3 : ∑ s, ζ s * (hit (oc s z0.1) * 2 + hit (oc s z1.1) * 2)
        = (∑ s, ζ s * hit (oc s z0.1)) * 2 + (∑ s, ζ s * hit (oc s z1.1)) * 2 :=
      prior_two ζ (fun s => hit (oc s z0.1)) (fun s => hit (oc s z1.1))
    have h0 := hz.2.2.2.2.2 z0.1
    have h1 := hz.2.2.2.2.2 z1.1
    have e4 : (∑ s, ζ s * hit (oc s z0.1)) * 2 + (∑ s, ζ s * hit (oc s z1.1)) * 2
        = 4 * y := by linarith
    exact (Finset.sum_congr rfl (fun k _ => e1 k)).trans (e2.trans (e3.trans e4))
  have e := typePrior_sum (tripleWeight μ κ ζ) p
    (covers (factoredAcc f gd oc) (Sum.inr (Sum.inr z0)) (Sum.inr (Sum.inr z1)))
  rw [hf true, hf false] at e
  linarith

/-- An oppositely labelled Y range covers type B fully and type A with density c0. -/
theorem factored_Y_bound {Cx Cy Cz I J Q : Type} [Fintype Cx] [Fintype Cy] [Fintype Cz]
    [Fintype I] [Fintype J] [Fintype Q] (μ : Cx → ℝ) (ν : I → ℝ) (f : Cx → I → Bool)
    (κ : Cy → ℝ) (η : J → ℝ) (gd : Cy → J → Bool) (ζ : Cz → ℝ) (ξ : Q → ℝ)
    (oc : Cz → Q → Bool) (c0 y : ℝ) (hx : BalancedDesign μ ν f (1 / 2))
    (hc : BalancedDesign κ η gd c0) (hz : BalancedDesign ζ ξ oc y)
    (u0 u1 : J × Bool) (hl : u1.2 = (!u0.2)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)), typePrior (tripleWeight μ κ ζ) p h
      * covers (factoredAcc f gd oc) (Sum.inr (Sum.inl u0)) (Sum.inr (Sum.inl u1)) h
      ≤ p * c0 + (1 - p) := by
  unfold BalancedDesign at hx hc hz
  have hm := tripleWeight_marginals μ κ ζ hx.2.1 hc.2.1 hz.2.1
  have hW : ∀ k : Cx × (Cy × Cz), 0 ≤ tripleWeight μ κ ζ k :=
    fun k => le_of_lt (tripleWeight_pos μ κ ζ hx.1 hc.1 hz.1 k)
  have hpt : ∀ k : Cx × (Cy × Cz), fiberSum (covers (factoredAcc f gd oc)
      (Sum.inr (Sum.inl u0)) (Sum.inr (Sum.inl u1))) true k
      ≤ hit (gd k.2.1 (cond u0.2 u1.1 u0.1)) * 4 + 0 := by
    intro k
    unfold fiberSum
    exact bYA u0.2 u1.2 u0.1 u1.1 (gd k.2.1) hl
  have h1 : ∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k * fiberSum (covers
      (factoredAcc f gd oc) (Sum.inr (Sum.inl u0)) (Sum.inr (Sum.inl u1))) true k
      ≤ ∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k
        * (hit (gd k.2.1 (cond u0.2 u1.1 u0.1)) * 4 + 0) :=
    Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hpt k) (hW k))
  have h2 : ∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k
        * (hit (gd k.2.1 (cond u0.2 u1.1 u0.1)) * 4 + 0)
      = ∑ s, κ s * (hit (gd s (cond u0.2 u1.1 u0.1)) * 4 + 0) :=
    hm.2.1 (fun s => hit (gd s (cond u0.2 u1.1 u0.1)) * 4 + 0)
  have h3 : ∑ s, κ s * (hit (gd s (cond u0.2 u1.1 u0.1)) * 4 + 0)
      = (∑ s, κ s * hit (gd s (cond u0.2 u1.1 u0.1))) * 4 + 0 :=
    prior_affine κ (fun s => hit (gd s (cond u0.2 u1.1 u0.1))) hc.2.1 4 0
  have h4 := hc.2.2.2.2.2 (cond u0.2 u1.1 u0.1)
  have hA : ∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k * fiberSum (covers
      (factoredAcc f gd oc) (Sum.inr (Sum.inl u0)) (Sum.inr (Sum.inl u1))) true k
      ≤ 4 * c0 := by linarith
  have hB : ∑ k : Cx × (Cy × Cz), tripleWeight μ κ ζ k * fiberSum (covers
      (factoredAcc f gd oc) (Sum.inr (Sum.inl u0)) (Sum.inr (Sum.inl u1))) false k ≤ 4 :=
    mixture_le (tripleWeight μ κ ζ) (fiberSum (covers (factoredAcc f gd oc)
      (Sum.inr (Sum.inl u0)) (Sum.inr (Sum.inl u1))) false) hW hm.2.2.2 4
      (fun k => fiberSum_le_four _ (fun h => hit_le_one _) false k)
  have e := typePrior_sum (tripleWeight μ κ ζ) p
    (covers (factoredAcc f gd oc) (Sum.inr (Sum.inl u0)) (Sum.inr (Sum.inl u1)))
  have hp2 : 0 ≤ 1 - p := by linarith
  have m1 := mul_le_mul_of_nonneg_left hA hp0
  have m2 := mul_le_mul_of_nonneg_left hB hp2
  linarith

/-- Reversal of the Y orientation bit. -/
noncomputable def flipOrient (K : Type) :
    Equiv (K × (Bool × (Bool × Bool))) (K × (Bool × (Bool × Bool))) :=
  ⟨fun h => (h.1, (h.2.1, ((!h.2.2.1), h.2.2.2))),
    fun h => (h.1, (h.2.1, ((!h.2.2.1), h.2.2.2))),
    fun h => Prod.ext rfl (Prod.ext rfl (Prod.ext (Bool.not_not h.2.2.1) rfl)),
    fun h => Prod.ext rfl (Prod.ext rfl (Prod.ext (Bool.not_not h.2.2.1) rfl))⟩

/-- RangeDichotomy holds for the factored instance. -/
theorem factored_dichotomy {Cx Cy Cz I J Q : Type} [Fintype Cx] [Fintype Cy] [Fintype Cz]
    [Fintype I] [Fintype J] [Fintype Q] (μ : Cx → ℝ) (ν : I → ℝ) (f : Cx → I → Bool)
    (κ : Cy → ℝ) (η : J → ℝ) (gd : Cy → J → Bool) (ζ : Cz → ℝ) (ξ : Q → ℝ)
    (oc : Cz → Q → Bool) (c0 y : ℝ) (hx : BalancedDesign μ ν f (1 / 2))
    (hc : BalancedDesign κ η gd c0) (hz : BalancedDesign ζ ξ oc y)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hpair : ∀ i i1 : I, i ≠ i1 → ∑ c, μ c * hit (f c i || f c i1) ≤ 1 - δ)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hsepY : p * c0 + (1 - p) < y)
    (hsepX : p + (1 - p) * (1 - δ) < y) :
    RangeDichotomy (typePrior (tripleWeight μ κ ζ) p) (typePrior (tripleWeight μ κ ζ) 0)
      (factoredAcc f gd oc) y := by
  unfold RangeDichotomy
  intro e he d
  have he1 : ∑ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
      typePrior (tripleWeight μ κ ζ) p h
        * covers (factoredAcc f gd oc) (e false) (e true) h = y := he
  have hce := factored_classify μ ν f κ η gd ζ ξ oc c0 y hx hc hz δ hδ hpair
    (e false) (e true)
  have hcd := factored_classify μ ν f κ η gd ζ ξ oc c0 y hx hc hz δ hδ hpair
    (d false) (d true)
  unfold FactoredClass at hce hcd
  apply Or.elim hce
  · intro hL
    exfalso
    unfold LooseRange at hL
    have h1 := hL p (le_of_lt hp0) (le_of_lt hp1)
    linarith
  · intro hce2
    apply Or.elim hce2
    · intro hu
      exfalso
      apply Exists.elim hu
      intro u0 h3
      apply Exists.elim h3
      intro u1 h4
      have h1 := factored_Y_bound μ ν f κ η gd ζ ξ oc c0 y hx hc hz u0 u1 h4.2.2 p
        (le_of_lt hp0) (le_of_lt hp1)
      rw [← h4.1, ← h4.2.1] at h1
      linarith
    · intro hzz
      apply Exists.elim hzz
      intro z0 h3
      apply Exists.elim h3
      intro z1 h4
      apply Or.elim hcd
      · intro hL
        unfold LooseRange at hL
        have h1 := hL 0 le_rfl zero_le_one
        have h2 := mul_nonneg (le_of_lt hp0) hδ0
        have h5 : 0 + (1 - 0) * (1 - δ) ≤ y := by linarith
        exact Or.inl (le_trans h1 h5)
      · intro hcd2
        apply Or.elim hcd2
        · intro hu
          apply Exists.elim hu
          intro u0 h5
          apply Exists.elim h5
          intro u1 h6
          apply Or.inr
          have hE1 : ∀ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
              (factoredAcc f gd oc h (e false) && factoredAcc f gd oc h (e true))
                = false := by
            intro h
            rw [h4.1, h4.2.1]
            exact bOpp z0.2 z1.2 h.2.2.2 (oc h.1.2.2 z0.1) (oc h.1.2.2 z1.1) h4.2.2
          have hf0 : ∀ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
              factoredAcc f gd oc (flipOrient (Cx × (Cy × Cz)) h) (e false)
                = factoredAcc f gd oc h (e false) := by
            intro h
            rw [h4.1]
            exact rfl
          have hf1 : ∀ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
              factoredAcc f gd oc (flipOrient (Cx × (Cy × Cz)) h) (e true)
                = factoredAcc f gd oc h (e true) := by
            intro h
            rw [h4.2.1]
            exact rfl
          have hfix : ∀ (h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool))) (b : Bool),
              factoredAcc f gd oc (flipOrient (Cx × (Cy × Cz)) h) (e b)
                = factoredAcc f gd oc h (e b) := by
            intro h b
            cases b
            · exact hf0 h
            · exact hf1 h
          have hY : ∀ (h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool))) (b : Bool),
              h.2.1 = false → (factoredAcc f gd oc h (d b)
                && factoredAcc f gd oc (flipOrient (Cx × (Cy × Cz)) h) (d b)) = false := by
            intro h b ht
            cases b
            · rw [h6.1]
              exact bFlip h.2.1 u0.2 h.2.2.1 ((!u0.2) && gd h.1.2.1 u0.1) ht
            · rw [h6.2.1]
              exact bFlip h.2.1 u1.2 h.2.2.1 ((!u1.2) && gd h.1.2.1 u1.1) ht
          have hkey : ∀ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
              ((!h.2.1) && (factoredAcc f gd oc h (e false)
                || factoredAcc f gd oc h (e true))) = true →
              h.2.1 = false ∧ ((factoredAcc f gd oc h (e false) = true
                  ∧ factoredAcc f gd oc h (e true) = false)
                ∨ (factoredAcc f gd oc h (e true) = true
                  ∧ factoredAcc f gd oc h (e false) = false)) :=
            fun h hh => bSplit h.2.1 (factoredAcc f gd oc h (e false))
              (factoredAcc f gd oc h (e true)) hh (hE1 h)
          have hmass : CalibrationDecision.mass (typePrior (tripleWeight μ κ ζ) 0)
              (fun h => ((!h.2.1) && (factoredAcc f gd oc h (e false)
                || factoredAcc f gd oc h (e true)))) = y := by
            have v := factored_Z_value μ ν f κ η gd ζ ξ oc c0 y hx hc hz z0 z1 h4.2.2 0
            rw [← h4.1, ← h4.2.1] at v
            have m : CalibrationDecision.mass (typePrior (tripleWeight μ κ ζ) 0)
                (fun h => ((!h.2.1) && (factoredAcc f gd oc h (e false)
                  || factoredAcc f gd oc h (e true))))
                = ∑ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
                  typePrior (tripleWeight μ κ ζ) 0 h
                    * covers (factoredAcc f gd oc) (e false) (e true) h := by
              unfold CalibrationDecision.mass
              apply Finset.sum_congr rfl
              intro h _
              exact bMass h.2.1 (factoredAcc f gd oc h (e false)
                || factoredAcc f gd oc h (e true)) (tripleWeight μ κ ζ h.1) quarter
            exact m.trans v
          exact ⟨flipOrient (Cx × (Cy × Cz)),
            (fun h => ((!h.2.1) && (factoredAcc f gd oc h (e false)
              || factoredAcc f gd oc h (e true)))),
            fun _ => rfl,
            fun h => congrArg₂ (fun b0 b1 : Bool => ((!h.2.1) && (b0 || b1))) (hf0 h) (hf1 h),
            fun h hh => Or.elim (hkey h hh).2 (fun q => ⟨false, q.1, q.2⟩)
              (fun q => ⟨true, q.1, q.2⟩),
            hfix,
            fun h b hh => hY h b (hkey h hh).1,
            hmass⟩
        · intro hw
          apply Exists.elim hw
          intro w0 h5
          apply Exists.elim h5
          intro w1 h6
          have h1 := factored_Z_value μ ν f κ η gd ζ ξ oc c0 y hx hc hz w0 w1 h6.2.2 0
          rw [← h6.1, ← h6.2.1] at h1
          exact Or.inl (le_of_eq h1)

/-! ### Exact joint and refitted rates on the factored instance -/

/-- The number q is the purchase rate of a finite policy that guarantees t in every
state. Questions are unrestricted. -/
noncomputable def JointRate {H A : Type} (acc : H → A → Bool) (t q : ℝ) : Prop :=
  ∃ T : Type, ∃ instT : Fintype T, ∃ v : T → ℝ, ∃ buy : T → Bool,
    ∃ ask : T → H → Bool, ∃ free : T → A, ∃ decode : T → Bool → A,
      (∀ k, 0 ≤ v k) ∧ (∑ k, v k = 1) ∧
      (∀ h, t ≤ CalibrationDecision.success v buy ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h) ∧
      CalibrationDecision.mass v buy = q

/-- The number y is the optimal guarantee with full purchase. The second clause bounds
policies of every purchase rate. -/
noncomputable def FullValue {H A : Type} (acc : H → A → Bool) (y : ℝ) : Prop :=
  JointRate acc y 1 ∧ ∀ t q : ℝ, JointRate acc t q → t ≤ y

/-- A prior capping every two-action range by y caps the guarantee of every policy. -/
theorem value_cap {H A : Type} [Fintype H] (acc : H → A → Bool) (r : H → ℝ)
    (hr : ∀ h, 0 ≤ r h) (rtotal : ∑ h, r h = 1) (y : ℝ)
    (hcap : ∀ a0 a1 : A,
      ∑ h, r h * (if (acc h a0 || acc h a1) then (1 : ℝ) else 0) ≤ y)
    (t q : ℝ) (hq : JointRate acc t q) : t ≤ y := by
  unfold JointRate at hq
  apply Exists.elim hq
  intro T h1
  apply Exists.elim h1
  intro instT h2
  apply Exists.elim h2
  intro v h3
  apply Exists.elim h3
  intro buy h4
  apply Exists.elim h4
  intro ask h5
  apply Exists.elim h5
  intro free h6
  apply Exists.elim h6
  intro dec h7
  have hv : ∀ k, 0 ≤ v k := h7.1
  have hv1 : ∑ k, v k = 1 := h7.2.1
  have ht := h7.2.2.1
  have hd : ∀ (d : Bool → A) (b : H → Bool),
      ∑ h, r h * (if acc h (d (b h)) then (1 : ℝ) else 0) ≤ y :=
    fun d b => le_trans (Finset.sum_le_sum (fun h _ =>
      mul_le_mul_of_nonneg_left (decode_le_cover acc d h (b h)) (hr h)))
      (hcap (d false) (d true))
  have hb := prior_cap_purchase_bound v hv hv1 r hr rtotal acc buy ask free dec y y t
    (fun a => hd (fun _ => a) (fun _ => true)) (fun k _ _ => hd (dec k) (ask k)) ht
  linarith

/-- The full-purchase question: the Z orientation. -/
noncomputable def revealZ {Cx Cy Cz Q : Type} (_ : Q)
    (h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool))) : Bool := h.2.2.2

noncomputable def decodeZ {I J Q : Type} (z : Q) (b : Bool) :
    Sum I (Sum (J × Bool) (Q × Bool)) := Sum.inr (Sum.inr (z, b))

/-- The joint question: the Y orientation on B states and false on A states. -/
noncomputable def revealY {Cx Cy Cz J : Type} (_ : J)
    (h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool))) : Bool := cond h.2.1 false h.2.2.1

noncomputable def decodeY {I J Q : Type} (g : J) (b : Bool) :
    Sum I (Sum (J × Bool) (Q × Bool)) := Sum.inr (Sum.inl (g, b))

private theorem factored_pick {Cx Cy Cz I J Q : Type} [Fintype I] (ν : I → ℝ)
    (f : Cx → I → Bool) (gd : Cy → J → Bool) (oc : Cz → Q → Bool)
    (hν : ∀ i, 0 ≤ ν i) (hrow : ∀ c, ∑ i, ν i * hit (f c i) = 1 / 2)
    (h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool))) :
    1 / 2 ≤ ∑ i, ν i * (if factoredAcc f gd oc h (Sum.inl i) then (1 : ℝ) else 0) := by
  have e := hrow h.1.1
  have l : ∑ i, ν i * hit (f h.1.1 i) ≤ ∑ i, ν i * hit (h.2.1 || f h.1.1 i) :=
    Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (bMono h.2.1 (f h.1.1 i)) (hν i))
  exact le_trans (le_of_eq e.symm) l

/-- On the factored instance the least joint purchase rate at target (1 + j) / 2 is j. -/
theorem factored_joint_value {Cx Cy Cz I J Q : Type} [Fintype Cx] [Fintype Cy]
    [Fintype Cz] [Fintype I] [Fintype J] [Fintype Q] (μ : Cx → ℝ) (ν : I → ℝ)
    (f : Cx → I → Bool) (κ : Cy → ℝ) (η : J → ℝ) (gd : Cy → J → Bool) (ζ : Cz → ℝ)
    (ξ : Q → ℝ) (oc : Cz → Q → Bool) (c0 y : ℝ) (hx : BalancedDesign μ ν f (1 / 2))
    (hc : BalancedDesign κ η gd c0) (hz : BalancedDesign ζ ξ oc y)
    (j : ℝ) (hj0 : 0 ≤ j) (hj1 : j ≤ 1) (hjA : (1 + j) / 2 ≤ (1 - j) + j * c0) :
    JointRate (factoredAcc f gd oc) ((1 + j) / 2) j ∧
      (∀ q : ℝ, JointRate (factoredAcc f gd oc) ((1 + j) / 2) q → j ≤ q) := by
  have hone := factored_single μ ν f κ η gd ζ ξ oc c0 y hx hc hz
  unfold BalancedDesign at hx hc hz
  have hm := tripleWeight_marginals μ κ ζ hx.2.1 hc.2.1 hz.2.1
  have hW : ∀ k : Cx × (Cy × Cz), 0 ≤ tripleWeight μ κ ζ k :=
    fun k => le_of_lt (tripleWeight_pos μ κ ζ hx.1 hc.1 hz.1 k)
  have hrB := typePrior_nonneg (tripleWeight μ κ ζ) hW 0 le_rfl zero_le_one
  have hrBt := typePrior_total (tripleWeight μ κ ζ) hm.2.2.2 0
  have hsucc : ∀ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
      (1 + j) / 2 ≤ CalibrationDecision.success (mixWeight j ν η) mixBuy (mixAsk revealY)
        (mixFree Sum.inl (fun g => decodeY g true)) (mixDecode Sum.inl decodeY)
        (fun a => if factoredAcc f gd oc h a then (1 : ℝ) else 0) h := by
    intro h
    have g1 := full_purchase_success η revealY (fun g => decodeY g true) decodeY
      (fun a => if factoredAcc f gd oc h a then (1 : ℝ) else 0) h
    cases ht : h.2.1
    · have s1 : ∑ g, η g * hit (factoredAcc f gd oc h (decodeY g (revealY g h))) = 1 :=
        (Finset.sum_congr rfl (fun g _ => (congrArg (fun r => η g * r)
          (bAskB h.2.1 h.2.2.1 (gd h.1.2.1 g) ht)).trans (mul_one (η g)))).trans
          hc.2.2.2.1
      have b := mix_success (factoredAcc f gd oc) j hj0 hj1 ν Sum.inl η revealY
        (fun g => decodeY g true) decodeY (1 / 2) 1 h
        (factored_pick ν f gd oc hx.2.2.1 hx.2.2.2.2.1 h) (le_of_eq (g1.trans s1).symm)
      have b0 : (1 + j) / 2 ≤ (1 - j) * (1 / 2) + j * 1 := by linarith
      exact le_trans b0 b
    · have s1 : ∑ g, η g * hit (factoredAcc f gd oc h (decodeY g (revealY g h))) = c0 :=
        (Finset.sum_congr rfl (fun g _ => congrArg (fun r => η g * r)
          (bAskA h.2.1 h.2.2.1 (gd h.1.2.1 g) ht))).trans (hc.2.2.2.2.1 h.1.2.1)
      have s2 : ∑ i, ν i * hit (factoredAcc f gd oc h (Sum.inl i)) = 1 :=
        (Finset.sum_congr rfl (fun i _ => (congrArg (fun r => ν i * r)
          (bXA h.2.1 (f h.1.1 i) ht)).trans (mul_one (ν i)))).trans hx.2.2.2.1
      have b := mix_success (factoredAcc f gd oc) j hj0 hj1 ν Sum.inl η revealY
        (fun g => decodeY g true) decodeY 1 c0 h (le_of_eq s2.symm)
        (le_of_eq (g1.trans s1).symm)
      have b0 : (1 + j) / 2 ≤ (1 - j) * 1 + j * c0 := by linarith
      exact le_trans b0 b
  have hattain : JointRate (factoredAcc f gd oc) ((1 + j) / 2) j := by
    unfold JointRate
    exact ⟨Sum I J, inferInstance, mixWeight j ν η, mixBuy, mixAsk revealY,
      mixFree Sum.inl (fun g => decodeY g true), mixDecode Sum.inl decodeY,
      fun i => mixWeight_nonneg j hj0 hj1 ν hx.2.2.1 η hc.2.2.1 i,
      mixWeight_total j ν hx.2.2.2.1 η hc.2.2.2.1, hsucc,
      mix_purchase_rate j ν η hc.2.2.2.1⟩
  apply And.intro hattain
  intro q hq
  unfold JointRate at hq
  apply Exists.elim hq
  intro T h1
  apply Exists.elim h1
  intro instT h2
  apply Exists.elim h2
  intro v h3
  apply Exists.elim h3
  intro buy h4
  apply Exists.elim h4
  intro ask h5
  apply Exists.elim h5
  intro free h6
  apply Exists.elim h6
  intro dec h7
  have hb := prior_cap_purchase_rate v h7.1 h7.2.1 (typePrior (tripleWeight μ κ ζ) 0)
    hrB hrBt (factoredAcc f gd oc) buy ask free dec (1 / 2) 1 ((1 + j) / 2) hone
    (fun k _ _ => mixture_le (typePrior (tripleWeight μ κ ζ) 0)
      (fun h => if factoredAcc f gd oc h (dec k (ask k h)) then (1 : ℝ) else 0)
      hrB hrBt 1 (fun h => ind_le_one (factoredAcc f gd oc h (dec k (ask k h)))))
    h7.2.2.1
  rw [h7.2.2.2] at hb
  linarith

/-- Exact refitted rate on the factored instance, over all committed policies. The
certificates of certified_refit_value, including RangeDichotomy, are proved here from
the balance conditions and the two separation inequalities. -/
theorem factored_refit_value {Cx Cy Cz I J Q : Type} [Fintype Cx] [Fintype Cy]
    [Fintype Cz] [Fintype I] [Fintype J] [Fintype Q] (μ : Cx → ℝ) (ν : I → ℝ)
    (f : Cx → I → Bool) (κ : Cy → ℝ) (η : J → ℝ) (gd : Cy → J → Bool) (ζ : Cz → ℝ)
    (ξ : Q → ℝ) (oc : Cz → Q → Bool) (c0 y : ℝ) (hx : BalancedDesign μ ν f (1 / 2))
    (hc : BalancedDesign κ η gd c0) (hz : BalancedDesign ζ ξ oc y)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hpair : ∀ i i1 : I, i ≠ i1 → ∑ c, μ c * hit (f c i || f c i1) ≤ 1 - δ)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hsepY : p * c0 + (1 - p) < y)
    (hsepX : p + (1 - p) * (1 - δ) < y) (hy : 2 / 3 ≤ y)
    (t : ℝ) (hxt : 1 / 2 ≤ t) (hty : t ≤ y) :
    FullValue (factoredAcc f gd oc) y ∧
    ∃ q0 : ℝ, q0 * (y - 1 / 2) = t - 1 / 2 ∧
      CommittedRate (factoredAcc f gd oc) y t q0 ∧
      (∀ q : ℝ, CommittedRate (factoredAcc f gd oc) y t q → q0 ≤ q) := by
  have hone := factored_single μ ν f κ η gd ζ ξ oc c0 y hx hc hz
  have hrange := factored_dichotomy μ ν f κ η gd ζ ξ oc c0 y hx hc hz δ hδ0 hδ hpair
    p hp0 hp1 hsepY hsepX
  have hcap : ∀ a0 a1 : Sum I (Sum (J × Bool) (Q × Bool)),
      ∑ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
        typePrior (tripleWeight μ κ ζ) p h * covers (factoredAcc f gd oc) a0 a1 h ≤ y := by
    intro a0 a1
    have hcl := factored_classify μ ν f κ η gd ζ ξ oc c0 y hx hc hz δ hδ hpair a0 a1
    unfold FactoredClass at hcl
    apply Or.elim hcl
    · intro hL
      unfold LooseRange at hL
      exact le_trans (hL p (le_of_lt hp0) (le_of_lt hp1)) (le_of_lt hsepX)
    · intro hcl2
      apply Or.elim hcl2
      · intro hu
        apply Exists.elim hu
        intro u0 h3
        apply Exists.elim h3
        intro u1 h4
        rw [h4.1, h4.2.1]
        exact le_trans (factored_Y_bound μ ν f κ η gd ζ ξ oc c0 y hx hc hz u0 u1 h4.2.2 p
          (le_of_lt hp0) (le_of_lt hp1)) (le_of_lt hsepY)
      · intro hzz
        apply Exists.elim hzz
        intro z0 h3
        apply Exists.elim h3
        intro z1 h4
        rw [h4.1, h4.2.1]
        exact le_of_eq (factored_Z_value μ ν f κ η gd ζ ξ oc c0 y hx hc hz z0 z1 h4.2.2 p)
  unfold BalancedDesign at hx hc hz
  have hm := tripleWeight_marginals μ κ ζ hx.2.1 hc.2.1 hz.2.1
  have hWp := tripleWeight_pos μ κ ζ hx.1 hc.1 hz.1
  have hW : ∀ k : Cx × (Cy × Cz), 0 ≤ tripleWeight μ κ ζ k := fun k => le_of_lt (hWp k)
  have hopt : ∀ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
      y ≤ CalibrationDecision.success ξ (fun _ => true) revealZ (fun z => decodeZ z true)
        decodeZ (fun a => if factoredAcc f gd oc h a then (1 : ℝ) else 0) h := by
    intro h
    have g1 := full_purchase_success ξ revealZ (fun z => decodeZ z true) decodeZ
      (fun a => if factoredAcc f gd oc h a then (1 : ℝ) else 0) h
    have s1 : ∑ z, ξ z * hit (factoredAcc f gd oc h (decodeZ z (revealZ z h))) = y :=
      (Finset.sum_congr rfl (fun z _ => congrArg (fun r => ξ z * r)
        (bSelf h.2.2.2 (oc h.1.2.2 z)))).trans (hz.2.2.2.2.1 h.1.2.2)
    exact le_of_eq (g1.trans s1).symm
  have hxy : 1 / 2 < y := by linarith
  have hjr : JointRate (factoredAcc f gd oc) y 1 := by
    unfold JointRate
    exact ⟨Q, inferInstance, ξ, fun _ => true, revealZ, fun z => decodeZ z true, decodeZ,
      hz.2.2.1, hz.2.2.2.1, hopt,
      by simpa [CalibrationDecision.mass] using hz.2.2.2.1⟩
  have hfv : FullValue (factoredAcc f gd oc) y := by
    unfold FullValue
    exact ⟨hjr, value_cap (factoredAcc f gd oc) (typePrior (tripleWeight μ κ ζ) p)
      (typePrior_nonneg (tripleWeight μ κ ζ) hW p (le_of_lt hp0) (le_of_lt hp1))
      (typePrior_total (tripleWeight μ κ ζ) hm.2.2.2 p) y hcap⟩
  apply And.intro hfv
  exact certified_refit_value (factoredAcc f gd oc) ν hx.2.2.1 hx.2.2.2.1 Sum.inl
    ξ hz.2.2.1 hz.2.2.2.1 revealZ (fun z => decodeZ z true) decodeZ
    (typePrior (tripleWeight μ κ ζ) p)
    (typePrior_pos (tripleWeight μ κ ζ) hWp p hp0 hp1)
    (typePrior_total (tripleWeight μ κ ζ) hm.2.2.2 p)
    (typePrior (tripleWeight μ κ ζ) 0)
    (typePrior_nonneg (tripleWeight μ κ ζ) hW 0 le_rfl zero_le_one)
    (typePrior_total (tripleWeight μ κ ζ) hm.2.2.2 0)
    (1 / 2) y t hy hxy hxt hty
    (factored_pick ν f gd oc hx.2.2.1 hx.2.2.2.2.1) hopt hcap hone hrange

/-- Joint and refitted optima together. At target (1 + j) / 2 the least joint rate is j
and the least committed rate q0 satisfies q0 (y - 1/2) = j / 2. -/
theorem factored_frontier_instance {Cx Cy Cz I J Q : Type} [Fintype Cx] [Fintype Cy]
    [Fintype Cz] [Fintype I] [Fintype J] [Fintype Q] (μ : Cx → ℝ) (ν : I → ℝ)
    (f : Cx → I → Bool) (κ : Cy → ℝ) (η : J → ℝ) (gd : Cy → J → Bool) (ζ : Cz → ℝ)
    (ξ : Q → ℝ) (oc : Cz → Q → Bool) (c0 y : ℝ) (hx : BalancedDesign μ ν f (1 / 2))
    (hc : BalancedDesign κ η gd c0) (hz : BalancedDesign ζ ξ oc y)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hpair : ∀ i i1 : I, i ≠ i1 → ∑ c, μ c * hit (f c i || f c i1) ≤ 1 - δ)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hsepY : p * c0 + (1 - p) < y)
    (hsepX : p + (1 - p) * (1 - δ) < y) (hy : 2 / 3 ≤ y)
    (j : ℝ) (hj0 : 0 ≤ j) (hj1 : j ≤ 1) (hjA : (1 + j) / 2 ≤ (1 - j) + j * c0)
    (hty : (1 + j) / 2 ≤ y) :
    (JointRate (factoredAcc f gd oc) ((1 + j) / 2) j ∧
      (∀ q : ℝ, JointRate (factoredAcc f gd oc) ((1 + j) / 2) q → j ≤ q)) ∧
    (FullValue (factoredAcc f gd oc) y ∧
      ∃ q0 : ℝ, q0 * (y - 1 / 2) = (1 + j) / 2 - 1 / 2 ∧
      CommittedRate (factoredAcc f gd oc) y ((1 + j) / 2) q0 ∧
      (∀ q : ℝ, CommittedRate (factoredAcc f gd oc) y ((1 + j) / 2) q → q0 ≤ q)) := by
  have hxt : 1 / 2 ≤ (1 + j) / 2 := by linarith
  exact ⟨factored_joint_value μ ν f κ η gd ζ ξ oc c0 y hx hc hz j hj0 hj1 hjA,
    factored_refit_value μ ν f κ η gd ζ ξ oc c0 y hx hc hz δ hδ0 hδ hpair p hp0 hp1
      hsepY hsepX hy ((1 + j) / 2) hxt hty⟩

/-! ## Balanced designs and the unconditional witness

The rows of a design are all incidence vectors with exactly L successes among L + M
columns, uniformly weighted. Permuting columns preserves the set of rows. -/

private theorem unif_weight (S : Type) [Fintype S] (hS : 0 < Fintype.card S) :
    ∃ w : ℝ, 0 < w ∧ (∑ _s : S, w = 1) ∧ w * (Fintype.card S : ℝ) = 1 := by
  have h : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr hS
  apply Exists.elim (exists_quotient 1 (Fintype.card S : ℝ) h)
  intro w hw
  have h0 : 0 < w := real_cancel_lt 0 w (Fintype.card S : ℝ) h (by linarith)
  have e1 : ∑ _s : S, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact hw
  exact ⟨w, h0, e1, hw⟩

private theorem avg_const {S : Type} [Fintype S] (w c : ℝ) (hw : ∑ _s : S, w = 1)
    (F : S → ℝ) (hF : ∀ s, F s = c) : ∑ s, w * F s = c := by
  have e : ∀ s, w * F s = w * c := fun s => by rw [hF s]
  rw [Finset.sum_congr rfl (fun s _ => e s), ← Finset.sum_mul, hw, one_mul]

private theorem slice_perm {I : Type} [Fintype I] [DecidableEq I] (r : ℝ)
    (pm : Equiv I I) (F : (I → Bool) → ℝ) :
    ∑ g : Subtype (fun g : I → Bool => ∑ i, hit (g i) = r), F (fun x => g.1 (pm x))
      = ∑ g : Subtype (fun g : I → Bool => ∑ i, hit (g i) = r), F g.1 := by
  have h : ∀ (τ : Equiv I I) (g : Subtype (fun g : I → Bool => ∑ i, hit (g i) = r)),
      ∑ i, hit (g.1 (τ i)) = r :=
    fun τ g => (Equiv.sum_comp τ (fun x => hit (g.1 x))).trans g.2
  exact Fintype.sum_equiv
    (⟨fun g => ⟨fun x => g.1 (pm x), h pm g⟩,
      fun g => ⟨fun x => g.1 (pm.symm x), h pm.symm g⟩,
      fun g => Subtype.ext (funext fun x => congrArg g.1 (pm.apply_symm_apply x)),
      fun g => Subtype.ext (funext fun x => congrArg g.1 (pm.symm_apply_apply x))⟩ :
      Equiv (Subtype (fun g : I → Bool => ∑ i, hit (g i) = r))
        (Subtype (fun g : I → Bool => ∑ i, hit (g i) = r)))
    (fun g => F (fun x => g.1 (pm x))) (fun g => F g.1) (fun _ => rfl)

/-- Column and pair averages of a permutation-invariant family of rows of sum r. -/
private theorem design_core {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (val : S → I → Bool) (r v w : ℝ) (hv0 : 0 < v) (hv : ∑ _i : I, v = 1)
    (hw0 : 0 < w) (hw : ∑ _s : S, w = 1) (hr : ∀ s, ∑ i, hit (val s i) = r)
    (hsym : ∀ (pm : Equiv I I) (F : (I → Bool) → ℝ),
      ∑ s, F (fun x => val s (pm x)) = ∑ s, F (val s)) :
    BalancedDesign (fun _ : S => w) (fun _ : I => v) val (v * r) ∧
      ∀ i i1 : I, i ≠ i1 →
        (∑ s, w * hit (val s i || val s i1)) * (1 - v) = v * r * (2 - v * r - v) := by
  have row : ∀ s, ∑ i, v * hit (val s i) = v * r :=
    fun s => by rw [← Finset.mul_sum, hr s]
  have col : ∀ i, ∑ s, w * hit (val s i) = v * r := by
    intro i
    have sym : ∀ i1, ∑ s, w * hit (val s i1) = ∑ s, w * hit (val s i) := by
      intro i1
      have h := hsym (Equiv.swap i i1) (fun g => w * hit (g i))
      simpa only [Equiv.swap_apply_left] using h
    have e : ∑ s, w * (∑ i1, v * hit (val s i1)) = ∑ i1, v * (∑ s, w * hit (val s i1)) :=
      sum_swap_weights (fun _ : I => v) (fun _ : S => w) (fun i1 s => hit (val s i1))
    exact (avg_const v _ hv (fun i1 => ∑ s, w * hit (val s i1)) sym).symm.trans
      (e.symm.trans (avg_const w (v * r) hw (fun s => ∑ i1, v * hit (val s i1)) row))
  have hbal : BalancedDesign (fun _ : S => w) (fun _ : I => v) val (v * r) := by
    unfold BalancedDesign
    exact ⟨fun _ => hw0, hw, fun _ => le_of_lt hv0, hv, row, col⟩
  apply And.intro hbal
  intro i i1 hne
  have hex : ∃ β : ℝ, ∑ s, w * hit (val s i || val s i1) = β := ⟨_, rfl⟩
  apply Exists.elim hex
  intro β hβ
  have sym : ∀ i2, i2 ≠ i → ∑ s, w * hit (val s i || val s i2) = β := by
    intro i2 h2
    have h := hsym (Equiv.swap i1 i2) (fun g => w * hit (g i || g i1))
    rw [← hβ]
    simpa only [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne (Ne.symm h2)] using h
  have diag : ∑ s, w * hit (val s i || val s i) = v * r := by
    rw [← col i]
    exact Finset.sum_congr rfl (fun s _ => by rw [Bool.or_self])
  have inner : ∀ s, w * (∑ i2, v * hit (val s i || val s i2))
      = w * (hit (val s i) * (1 - v * r) + v * r) := by
    intro s
    have e : ∑ i2, v * hit (val s i || val s i2)
        = hit (val s i) + (1 - hit (val s i)) * (∑ i2, v * hit (val s i2)) :=
      append_expand (fun _ : I => v) (fun i2 => hit (val s i2))
        (fun i2 => hit (val s i || val s i2)) (hit (val s i)) hv
        (fun i2 => ind_or (val s i) (val s i2))
    rw [e, row s]
    first | linarith | grind
  have tot : ∑ i2, v * (∑ s, w * hit (val s i || val s i2))
      = v * r * (1 - v * r) + v * r := by
    have e : ∑ s, w * (∑ i2, v * hit (val s i || val s i2))
        = ∑ i2, v * (∑ s, w * hit (val s i || val s i2)) :=
      sum_swap_weights (fun _ : I => v) (fun _ : S => w)
        (fun i2 s => hit (val s i || val s i2))
    have e2 : ∑ s, w * (hit (val s i) * (1 - v * r) + v * r)
        = (∑ s, w * hit (val s i)) * (1 - v * r) + v * r :=
      prior_affine (fun _ : S => w) (fun s => hit (val s i)) hw (1 - v * r) (v * r)
    rw [← e, Finset.sum_congr rfl (fun s _ => inner s), e2, col i]
  have z : ∀ i2, i2 ≠ i →
      v * ((∑ s, w * hit (val s i || val s i2)) * 1 + (0 - β)) = 0 := by
    intro i2 h2
    rw [sym i2 h2]
    first | linarith | grind
  have off : ∑ i2, v * ((∑ s, w * hit (val s i || val s i2)) * 1 + (0 - β))
      = v * ((∑ s, w * hit (val s i || val s i)) * 1 + (0 - β)) :=
    Finset.sum_eq_single i (fun i2 _ h2 => z i2 h2)
      (fun h => absurd (Finset.mem_univ i) h)
  have aff : ∑ i2, v * ((∑ s, w * hit (val s i || val s i2)) * 1 + (0 - β))
      = (∑ i2, v * (∑ s, w * hit (val s i || val s i2))) * 1 + (0 - β) :=
    prior_affine (fun _ : I => v) (fun i2 => ∑ s, w * hit (val s i || val s i2)) hv 1
      (0 - β)
  rw [off, diag, tot] at aff
  rw [hβ]
  linarith

private theorem pair_rescale (β d v N : ℝ) (hv : v * N = 1)
    (h : β * (1 - v) = d * (2 - d - v)) : β * (N - 1) = d * ((2 - d) * N - 1) := by
  have h1 : β * (1 - v) * N = d * (2 - d - v) * N := by rw [h]
  have h2 : β * (v * N) = β * 1 := by rw [hv]
  have h3 : d * (v * N) = d * 1 := by rw [hv]
  linarith

/-- Balanced designs exist at every density L / (L + M). Distinct columns have the exact
joint coverage of sampling without replacement. -/
theorem balanced_design (L M : ℕ) (hLM : 0 < L + M) (d : ℝ)
    (hd : d * ((L : ℝ) + M) = L) :
    ∃ C : Type, ∃ instC : Fintype C, ∃ m : C → ℝ, ∃ n : Sum (Fin L) (Fin M) → ℝ,
      ∃ f : C → Sum (Fin L) (Fin M) → Bool, BalancedDesign m n f d ∧
        ∀ i i1 : Sum (Fin L) (Fin M), i ≠ i1 →
          (∑ c, m c * hit (f c i || f c i1)) * ((L : ℝ) + M - 1)
            = d * ((2 - d) * ((L : ℝ) + M) - 1) := by
  have g0 : ∑ i : Sum (Fin L) (Fin M), hit (Sum.elim (fun _ => true) (fun _ => false) i)
      = (L : ℝ) := by
    have e : ∀ i : Sum (Fin L) (Fin M), hit (Sum.elim (fun _ => true) (fun _ => false) i)
        = Sum.elim (fun _ : Fin L => (1 : ℝ)) (fun _ : Fin M => (0 : ℝ)) i := by
      intro i
      cases i <;> simp [hit]
    rw [Finset.sum_congr rfl (fun i _ => e i), sum_elim_split]
    simp
  have hcI : Fintype.card (Sum (Fin L) (Fin M)) = L + M := by simp
  have hcP : 0 < Fintype.card (Sum (Fin L) (Fin M)) := by
    rw [hcI]
    exact hLM
  apply Exists.elim (unif_weight (Sum (Fin L) (Fin M)) hcP)
  intro v hvv
  have hv0 : 0 < v := hvv.1
  have hv1 : ∑ _s : Sum (Fin L) (Fin M), v = 1 := hvv.2.1
  have hvN := hvv.2.2
  rw [hcI, Nat.cast_add] at hvN
  have hcS : 0 < Fintype.card (Subtype (fun g : Sum (Fin L) (Fin M) → Bool =>
      ∑ i, hit (g i) = (L : ℝ))) :=
    Fintype.card_pos_iff.mpr ⟨⟨Sum.elim (fun _ => true) (fun _ => false), g0⟩⟩
  apply Exists.elim (unif_weight (Subtype (fun g : Sum (Fin L) (Fin M) → Bool =>
    ∑ i, hit (g i) = (L : ℝ))) hcS)
  intro w hww
  have hw0 : 0 < w := hww.1
  have hw1 := hww.2.1
  have hvL : v * (L : ℝ) = d := by
    have h1 : v * (d * ((L : ℝ) + M)) = v * L := by rw [hd]
    have h2 : d * (v * ((L : ℝ) + M)) = d * 1 := by rw [hvN]
    linarith
  have core := design_core
    (S := Subtype (fun g : Sum (Fin L) (Fin M) → Bool => ∑ i, hit (g i) = (L : ℝ)))
    Subtype.val (L : ℝ) v w hv0 hv1 hw0 hw1 (fun g => g.2) (slice_perm (L : ℝ))
  rw [hvL] at core
  exact ⟨Subtype (fun g : Sum (Fin L) (Fin M) → Bool => ∑ i, hit (g i) = (L : ℝ)),
    inferInstance,
    fun _ => w, fun _ => v, Subtype.val, core.1,
    fun i i1 hne => pair_rescale _ d v ((L : ℝ) + M) hvN (core.2 i i1 hne)⟩

/-- Scalar conditions of the construction. Here D = (1 - j) / (2 (2 - j)), the type-A
prior mass is 1 - 4 D = j / (2 - j), the full value is 1 - D ρ with ρ = Q / (Q + 1), and
δ is the joint miss probability of two X actions among 2 (Q + 1). -/
theorem frontier_scalars (j c D ρ δ Q : ℝ) (hj0 : 0 < j) (hj1 : j < 1) (hQ : 1 ≤ Q)
    (hc : 2 * (j * c) = 3 * j - 1) (hD : D * (2 * (2 - j)) = 1 - j)
    (hρ : ρ * (Q + 1) = Q) (hδ : δ * (2 * (2 * Q + 1)) = Q) :
    0 < 1 - 4 * D ∧ 1 - 4 * D < 1 ∧
      (1 - 4 * D) * c + (1 - (1 - 4 * D)) < 1 - D * ρ ∧
      (1 - 4 * D) + (1 - (1 - 4 * D)) * (1 - δ) < 1 - D * ρ ∧ 2 / 3 ≤ 1 - D * ρ ∧
      (1 + j) / 2 ≤ (1 - j) + j * c ∧ (1 + j) / 2 ≤ 1 - D * ρ ∧ 0 ≤ δ ∧ δ ≤ 1 / 4 := by
  have hj2 : 0 < 2 - j := by linarith
  have hJ : 0 < 2 * (2 - j) := by linarith
  have hD0 : 0 < D := real_cancel_lt 0 D (2 * (2 - j)) hJ (by linarith)
  have hD4 : D < 1 / 4 := real_cancel_lt D (1 / 4) (2 * (2 - j)) hJ (by linarith)
  have hρ1 : ρ < 1 := real_cancel_lt ρ 1 (Q + 1) (by linarith) (by linarith)
  have hQ1 : 0 < 2 * (2 * Q + 1) := by linarith
  have hδ0 : 0 < δ := real_cancel_lt 0 δ (2 * (2 * Q + 1)) hQ1 (by linarith)
  have hδ1 : δ < 1 / 4 := real_cancel_lt δ (1 / 4) (2 * (2 * Q + 1)) hQ1 (by linarith)
  have hρδ : ρ < 4 * δ := real_cancel_lt ρ (4 * δ) (Q + 1) (by linarith) (by linarith)
  have h1 := mul_pos hD0 (by linarith : 0 < 1 - ρ)
  have h2 := mul_pos hD0 (by linarith : 0 < 4 * δ - ρ)
  have hDc : c * (D * (2 * (2 - j))) = c * (1 - j) := by rw [hD]
  have hY : ((1 - 4 * D) * c + (1 - (1 - 4 * D))) * (2 - j) = (1 - D) * (2 - j) := by
    linarith
  have hY1 : (1 - 4 * D) * c + (1 - (1 - 4 * D)) = 1 - D := mul_right_cancel₀ hj2.ne' hY
  have hs := mul_pos (by linarith : 0 < 1 - j) (by linarith : 0 < 1 - j)
  have ht : (1 + j) / 2 ≤ 1 - D :=
    real_cancel ((1 + j) / 2) (1 - D) (2 - j) hj2 (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, le_of_lt hδ0, le_of_lt hδ1⟩

/-- A finite instance with optimal full-purchase guarantee y ≥ t on which, at target t,
the least joint rate is j and the least refitted rate over all committed policies is q0. -/
noncomputable def FrontierInstance (t j q0 : ℝ) : Prop :=
  ∃ H : Type, ∃ instH : Fintype H, ∃ A : Type, ∃ instA : Fintype A,
    ∃ acc : H → A → Bool, ∃ y : ℝ, t ≤ y ∧ FullValue acc y ∧
      (JointRate acc t j ∧ ∀ q : ℝ, JointRate acc t q → j ≤ q) ∧
      CommittedRate acc y t q0 ∧ ∀ q : ℝ, CommittedRate acc y t q → q0 ≤ q

/-- Unconditional witness for j = a / b in [1/3, 1). With n = 2 (q + 1) the refitted
optimum is j (2 - j) / (1 + 2 (1 - j) / n). -/
theorem frontier_witness (a b q : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 * a)
    (hq : 0 < q) (j : ℝ) (hj : j * b = a) :
    ∃ q0 : ℝ, FrontierInstance ((1 + j) / 2) j q0 ∧
      q0 * ((q : ℝ) + 1 + (1 - j)) = j * (2 - j) * ((q : ℝ) + 1) := by
  have hes0 : ∃ e : ℕ, ∃ s : ℕ, b = a + e ∧ a + a = e + s :=
    ⟨b - a, 3 * a - b, by omega, by omega⟩
  apply Exists.elim hes0
  intro e he0
  apply Exists.elim he0
  intro s hs0
  have hbe : b = a + e := hs0.1
  have hes : a + a = e + s := hs0.2
  have hB : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have haB : (a : ℝ) < b := Nat.cast_lt.mpr hab
  have hb1 : (b : ℝ) = a + e := by
    rw [hbe, Nat.cast_add]
  have hs1 : 2 * (a : ℝ) = e + s := by
    have h : ((a + a : ℕ) : ℝ) = ((e + s : ℕ) : ℝ) := by rw [hes]
    rw [Nat.cast_add, Nat.cast_add] at h
    linarith
  have hQ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hj0 : 0 < j := real_cancel_lt 0 j b hB (by linarith)
  have hj1 : j < 1 := real_cancel_lt j 1 b hB (by linarith)
  have hE : (e : ℝ) = (1 - j) * b := by linarith
  have hse0 : 0 < (s : ℝ) + e := by linarith
  have hj20 : 0 < 2 * (2 - j) := by linarith
  have hq10 : 0 < (q : ℝ) + 1 := by linarith
  have hq20 : 0 < 2 * (2 * (q : ℝ) + 1) := by linarith
  apply Exists.elim (exists_quotient (s : ℝ) ((s : ℝ) + e) hse0)
  intro c hc1
  apply Exists.elim (exists_quotient (1 - j) (2 * (2 - j)) hj20)
  intro D hD
  apply Exists.elim (exists_quotient (q : ℝ) ((q : ℝ) + 1) hq10)
  intro ρ hρ
  apply Exists.elim (exists_quotient (q : ℝ) (2 * (2 * (q : ℝ) + 1)) hq20)
  intro δ hδ
  have hc : 2 * (j * c) = 3 * j - 1 := by
    have h1 : c * (j * b) = c * a := by rw [hj]
    have h2 : c * (2 * (a : ℝ)) = c * (e + s) := by rw [hs1]
    have h3 : 2 * (j * c) * (b : ℝ) = (3 * j - 1) * b := by linarith
    exact mul_right_cancel₀ hB.ne' h3
  have hT : D * ρ * (2 * (2 - j) * ((q : ℝ) + 1)) = (1 - j) * q := by
    have h : D * ρ * (2 * (2 - j) * ((q : ℝ) + 1))
        = D * (2 * (2 - j)) * (ρ * ((q : ℝ) + 1)) := by
      first | exact mul_mul_mul_comm _ _ _ _ | linarith
    rw [h, hD, hρ]
  have hTb : (b : ℝ) * (D * ρ * (2 * (2 - j) * ((q : ℝ) + 1))) = b * ((1 - j) * q) := by
    rw [hT]
  have hL : ((2 * (a * (q + 1)) + e * (3 * q + 4) : ℕ) : ℝ)
      = 2 * (j * b * ((q : ℝ) + 1)) + (1 - j) * b * (3 * (q : ℝ) + 4) := by
    rw [hj, ← hE]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hM : ((e * q : ℕ) : ℝ) = (1 - j) * b * q := by rw [← hE, Nat.cast_mul]
  have hy : (1 - D * ρ) * (((2 * (a * (q + 1)) + e * (3 * q + 4) : ℕ) : ℝ)
      + ((e * q : ℕ) : ℝ)) = ((2 * (a * (q + 1)) + e * (3 * q + 4) : ℕ) : ℝ) := by
    rw [hL, hM]
    linarith
  have h2q : 0 < q + 1 + (q + 1) := by omega
  have hse1 : 0 < s + e := by omega
  have hLz : 0 < 2 * (a * (q + 1)) + e * (3 * q + 4) + e * q :=
    Nat.add_pos_left (Nat.add_pos_left
      (Nat.mul_pos (by omega) (Nat.mul_pos ha (by omega))) _) _
  have hhalf : (1 / 2 : ℝ) * (((q + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ))
      = ((q + 1 : ℕ) : ℝ) := by
    first | linarith | grind
  apply Exists.elim (balanced_design (q + 1) (q + 1) h2q (1 / 2) hhalf)
  intro Cx x1
  apply Exists.elim x1
  intro iX x2
  apply Exists.elim x2
  intro μ x3
  apply Exists.elim x3
  intro ν x4
  apply Exists.elim x4
  intro f x5
  have hx := x5.1
  have hxp := x5.2
  apply Exists.elim (balanced_design s e hse1 c hc1)
  intro Cy y1
  apply Exists.elim y1
  intro iY y2
  apply Exists.elim y2
  intro κ y3
  apply Exists.elim y3
  intro η y4
  apply Exists.elim y4
  intro gd y5
  have hcd := y5.1
  apply Exists.elim (balanced_design (2 * (a * (q + 1)) + e * (3 * q + 4)) (e * q) hLz
    (1 - D * ρ) hy)
  intro Cz z1
  apply Exists.elim z1
  intro iZ z2
  apply Exists.elim z2
  intro ζ z3
  apply Exists.elim z3
  intro ξ z4
  apply Exists.elim z4
  intro oc z5
  have hz := z5.1
  have hsc := frontier_scalars j c D ρ δ q hj0 hj1 hQ hc hD hρ hδ
  have hp0 := hsc.1
  have hp1 := hsc.2.1
  have hsY := hsc.2.2.1
  have hsX := hsc.2.2.2.1
  have hy23 := hsc.2.2.2.2.1
  have hjA := hsc.2.2.2.2.2.1
  have hty := hsc.2.2.2.2.2.2.1
  have hδ0 := hsc.2.2.2.2.2.2.2.1
  have hδ1 := hsc.2.2.2.2.2.2.2.2
  have hk : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := Nat.cast_succ q
  have hpair : ∀ i i1 : Sum (Fin (q + 1)) (Fin (q + 1)), i ≠ i1 →
      ∑ k, μ k * hit (f k i || f k i1) ≤ 1 - δ := by
    intro i i1 hne
    have h := hxp i i1 hne
    rw [hk] at h
    exact real_cancel _ _ (2 * (q : ℝ) + 1) (by linarith) (by linarith)
  have hfr := factored_frontier_instance μ ν f κ η gd ζ ξ oc c
    (1 - D * ρ) hx hcd hz δ hδ0 hδ1 hpair (1 - 4 * D) hp0 hp1 hsY hsX hy23 j
    (le_of_lt hj0) (le_of_lt hj1) hjA hty
  have hJ := hfr.1
  have hV := hfr.2.1
  apply Exists.elim hfr.2.2
  intro q0 hqR
  have hq0 := hqR.1
  have hR := hqR.2
  have hI : FrontierInstance ((1 + j) / 2) j q0 := by
    unfold FrontierInstance
    exact ⟨(Cx × (Cy × Cz)) × (Bool × (Bool × Bool)), inferInstance, _, inferInstance,
      factoredAcc f gd oc, 1 - D * ρ, hty, hV, hJ, hR⟩
  have h1 : q0 * (D * ρ * (2 * (2 - j) * ((q : ℝ) + 1))) = q0 * ((1 - j) * q) := by
    rw [hT]
  have h2 : q0 * (1 - D * ρ - 1 / 2) * (2 * (2 - j) * ((q : ℝ) + 1))
      = ((1 + j) / 2 - 1 / 2) * (2 * (2 - j) * ((q : ℝ) + 1)) := by rw [hq0]
  exact ⟨q0, hI, by linarith⟩

/-- Sharpness at fixed j = a / b in [1/3, 1) and fixed target (1 + j) / 2: realized
refitted optima lie below j (2 - j) and come within every ε > 0 of it. -/
theorem frontier_approached (a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 * a)
    (j : ℝ) (hj : j * b = a) (ε : ℝ) (hε : 0 < ε) :
    ∃ q0 : ℝ, FrontierInstance ((1 + j) / 2) j q0 ∧ j * (2 - j) - ε < q0 ∧
      q0 < j * (2 - j) := by
  have hB : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have haB : (a : ℝ) < b := Nat.cast_lt.mpr hab
  have hj0 : 0 < j := real_cancel_lt 0 j b hB (by linarith)
  have hj1 : j < 1 := real_cancel_lt j 1 b hB (by linarith)
  apply Exists.elim (exists_quotient 1 ε hε)
  intro z hz
  apply Exists.elim (exists_nat_gt z)
  intro q hq
  apply Exists.elim (frontier_witness a b (q + 1) ha hab hb (Nat.succ_pos q) j hj)
  intro q0 hw
  have hI := hw.1
  have hr := hw.2
  have hk : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := Nat.cast_succ q
  rw [hk] at hr
  have hq1 := mul_lt_mul_of_pos_right hq hε
  have hqn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hF : 0 < j * (2 - j) := mul_pos hj0 (by linarith)
  have h1 := mul_pos hF (by linarith : 0 < 1 - j)
  have h2 := mul_pos hF hj0
  have h3 := mul_pos (by linarith : 0 < 1 - j) (by linarith : 0 < 1 - j)
  have h4 := mul_pos hε (by linarith : 0 < 3 - j)
  have hN : 0 < (q : ℝ) + 1 + 1 + (1 - j) := by linarith
  exact ⟨q0, hI,
    real_cancel_lt (j * (2 - j) - ε) q0 ((q : ℝ) + 1 + 1 + (1 - j)) hN (by linarith),
    real_cancel_lt q0 (j * (2 - j)) ((q : ℝ) + 1 + 1 + (1 - j)) hN (by linarith)⟩

/-- j = 1/2 and n = 20: a realized instance with refitted optimum 5/7. -/
theorem example_half_twenty : FrontierInstance ((1 + 1 / 2) / 2) (1 / 2) (5 / 7) := by
  have hw := frontier_witness 1 2 9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (1 / 2) (by norm_num)
  apply Exists.elim hw
  intro q0 hqI
  have hI := hqI.1
  have hr := hqI.2
  have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
  have h : q0 = 5 / 7 := by
    rw [h9] at hr
    linarith
  rw [h] at hI
  exact hI

end SharpRefitFrontier
namespace SharpRefitFrontier

/-! ## Appending bound from feasible policies, without dual priors

A singleton lottery is appended independently to the unpaid branch of an arbitrary joint
policy. On an unpaid atom the question asks whether its own action is acceptable. Paid
atoms are kept with weight scaled by 1 - x. -/

/-- An unnormalized full-purchase lottery of total mass c > 0 that collects s in every
state shows s ≤ y c, where y is the optimal full-purchase guarantee. -/
theorem full_value_unnormalized {I H A : Type} [instI : Fintype I] (acc : H → A → Bool)
    (y s c : ℝ) (hy : FullValue acc y) (hc : 0 < c)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = c)
    (ask : I → H → Bool) (free : I → A) (decode : I → Bool → A)
    (hs : ∀ h, s ≤ ∑ i, w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)) :
    s ≤ y * c := by
  have key : ∀ e : ℝ, e * c = 1 → 0 ≤ e → s ≤ y * c := by
    intro e he he0
    have hw1 : ∀ i, 0 ≤ w i * e := fun i => mul_nonneg (hw i) he0
    have htot : ∑ i, w i * e = 1 := by
      rw [← Finset.sum_mul, total, mul_comm]
      exact he
    have hgoal : ∀ h : H, s * e ≤ CalibrationDecision.success (fun i => w i * e)
        (fun _ => true) ask free decode (fun a => if acc h a then (1 : ℝ) else 0) h := by
      intro h
      have e1 : ∑ i, w i * e * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)
          = (∑ i, w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)) * e := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => mul_right_comm _ _ _)
      rw [full_purchase_success]
      exact le_trans (mul_le_mul_of_nonneg_right (hs h) he0) (le_of_eq e1.symm)
    have hrate : JointRate acc (s * e)
        (CalibrationDecision.mass (fun i => w i * e) (fun _ => true)) :=
      ⟨I, instI, fun i => w i * e, fun _ => true, ask, free, decode, hw1, htot, hgoal, rfl⟩
    have hle : s * e ≤ y := hy.2 (s * e) _ hrate
    have hmul : s * e * c ≤ y * c := mul_le_mul_of_nonneg_right hle (le_of_lt hc)
    have hs1 : s * e * c = s := by rw [mul_assoc, he, mul_one]
    linarith
  exact key _ (inv_mul_cancel₀ hc.ne') (inv_nonneg.mpr (le_of_lt hc))

private theorem apv_le (p : Bool) : (if p then (1 : ℝ) else 0) ≤ 1 := by
  cases p <;> simp

private theorem apv_ind {H A : Type} (acc : H → A → Bool) (h : H) (f g : A) :
    (if acc h (cond (acc h f) f g) then (1 : ℝ) else 0)
      = (if acc h f then (1 : ℝ) else 0)
        + (1 - (if acc h f then (1 : ℝ) else 0)) * (if acc h g then (1 : ℝ) else 0) := by
  cases hf : acc h f <;> simp [hf]

private theorem apv_scale (x : ℝ) (hx1 : x ≤ 1) (b : Bool) : 0 ≤ cond b (1 - x) 1 := by
  cases b
  exact (zero_le_one : (0 : ℝ) ≤ 1)
  exact (sub_nonneg.mpr hx1 : (0 : ℝ) ≤ 1 - x)

private theorem apv_paid {K : Type} [Fintype K] (m : K → ℝ) (mtotal : ∑ k, m k = 1)
    (x c s : ℝ) :
    (1 - x) * (c * s) + (c - c) * x ≤ ∑ k, c * (1 - x) * m k * s := by
  have e1 : ∑ k, c * (1 - x) * m k * s = (∑ k, m k) * (c * (1 - x) * s) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by linarith)
  rw [e1, mtotal]
  linarith

private theorem apv_real {K : Type} [Fintype K] (m g : K → ℝ) (mtotal : ∑ k, m k = 1)
    (x c s : ℝ) (hc : 0 ≤ c) (hs : s ≤ 1) (hx : x ≤ ∑ k, m k * g k) :
    (1 - x) * (c * s) + (c - 0) * x ≤ ∑ k, c * 1 * m k * (s + (1 - s) * g k) := by
  have e1 : ∑ k, c * 1 * m k * (s + (1 - s) * g k)
      = (∑ k, m k) * (c * s) + (∑ k, m k * g k) * (c * (1 - s)) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by linarith)
  have hs0 : 0 ≤ 1 - s := by linarith
  have e2 : x * (c * (1 - s)) ≤ (∑ k, m k * g k) * (c * (1 - s)) :=
    mul_le_mul_of_nonneg_right hx (mul_nonneg hc hs0)
  rw [e1, mtotal]
  linarith

private theorem apv_unpaid {K H A : Type} [Fintype K] (acc : H → A → Bool) (h : H)
    (m : K → ℝ) (mtotal : ∑ k, m k = 1) (pick : K → A) (f : A) (x c : ℝ) (hc : 0 ≤ c)
    (hx : x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0)) :
    (1 - x) * (c * (if acc h f then (1 : ℝ) else 0)) + (c - 0) * x
      ≤ ∑ k, c * 1 * m k * (if acc h (cond (acc h f) f (pick k)) then (1 : ℝ) else 0) := by
  have e1 : ∑ k, c * 1 * m k * (if acc h (cond (acc h f) f (pick k)) then (1 : ℝ) else 0)
      = ∑ k, c * 1 * m k * ((if acc h f then (1 : ℝ) else 0)
        + (1 - (if acc h f then (1 : ℝ) else 0))
          * (if acc h (pick k) then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl
      (fun k _ => congrArg (fun z : ℝ => c * 1 * m k * z) (apv_ind acc h f (pick k)))
  rw [e1]
  exact apv_real m (fun k => if acc h (pick k) then (1 : ℝ) else 0) mtotal x c
    (if acc h f then (1 : ℝ) else 0) hc (apv_le (acc h f)) hx

/-- Contribution of one joint atom of weight c after appending the singleton lottery. -/
private theorem apv_atom {K H A : Type} [Fintype K] (acc : H → A → Bool) (h : H)
    (m : K → ℝ) (mtotal : ∑ k, m k = 1) (pick : K → A) (x c : ℝ) (hc : 0 ≤ c)
    (hx : x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
    (b a : Bool) (d : Bool → A) (f : A) :
    (1 - x) * (c * (if acc h (if b then d a else f) then (1 : ℝ) else 0))
        + (c - (if b then c else 0)) * x
      ≤ ∑ k, c * cond b (1 - x) 1 * m k *
          (if acc h (cond b (d (cond b a (acc h f)))
            (cond (cond b a (acc h f)) f (pick k))) then (1 : ℝ) else 0) := by
  cases b
  exact apv_unpaid acc h m mtotal pick f x c hc hx
  exact apv_paid m mtotal x c (if acc h (d a) then (1 : ℝ) else 0)

private theorem apv_total {K : Type} [Fintype K] (m : K → ℝ) (mtotal : ∑ k, m k = 1)
    (x c : ℝ) (b : Bool) :
    ∑ k, c * cond b (1 - x) 1 * m k = c - (if b then c else 0) * x := by
  rw [← Finset.mul_sum, mtotal]
  cases b
  exact (by linarith : c * 1 * 1 = c - 0 * x)
  exact (by linarith : c * (1 - x) * 1 = c - c * x)

private theorem apv_mass_sum {I : Type} [Fintype I] (w b : I → ℝ) (x : ℝ) :
    ∑ i, (w i - b i * x) = (∑ i, w i) - (∑ i, b i) * x := by
  rw [Finset.sum_sub_distrib, Finset.sum_mul]

private theorem apv_sum {I : Type} [Fintype I] (w s b : I → ℝ) (x t j : ℝ) (hx1 : x ≤ 1)
    (hw1 : ∑ i, w i = 1) (hb : ∑ i, b i = j) (ht : t ≤ ∑ i, w i * s i) :
    (1 - x) * t + (1 - j) * x
      ≤ ∑ i, ((1 - x) * (w i * s i) + (w i - b i) * x) := by
  have e1 : ∑ i, ((1 - x) * (w i * s i) + (w i - b i) * x)
      = (1 - x) * (∑ i, w i * s i) + ((∑ i, w i) - ∑ i, b i) * x := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]
  have e2 : (1 - x) * t ≤ (1 - x) * (∑ i, w i * s i) :=
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hx1)
  rw [e1, hw1, hb]
  linarith

private theorem apv_policy {I K H A : Type} [Fintype I] [Fintype K] (acc : H → A → Bool)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A) (decode : I → Bool → A)
    (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (mtotal : ∑ k, m k = 1) (pick : K → A)
    (x y t j : ℝ) (hx1 : x ≤ 1) (hpos : 0 < 1 - j * x)
    (hpick : ∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
    (htarget : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hmass : CalibrationDecision.mass w buy = j) (hy : FullValue acc y) :
    (1 - x) * t + (1 - j) * x ≤ y * (1 - j * x) := by
  have hM : ∑ i, (if buy i then w i else 0) = j := hmass
  have hW : ∀ u : I × K, 0 ≤ w u.1 * cond (buy u.1) (1 - x) 1 * m u.2 :=
    fun u => mul_nonneg (mul_nonneg (hw u.1) (apv_scale x hx1 (buy u.1))) (hm u.2)
  have htot : ∑ u : I × K, w u.1 * cond (buy u.1) (1 - x) 1 * m u.2 = 1 - j * x := by
    have e1 : ∑ i, ∑ k, w i * cond (buy i) (1 - x) 1 * m k
        = ∑ i, (w i - (if buy i then w i else 0) * x) :=
      Finset.sum_congr rfl (fun i _ => apv_total m mtotal x (w i) (buy i))
    have e2 : ∑ i, (w i - (if buy i then w i else 0) * x)
        = (∑ i, w i) - (∑ i, (if buy i then w i else 0)) * x :=
      apv_mass_sum w (fun i => if buy i then w i else 0) x
    rw [Fintype.sum_prod_type]
    refine e1.trans (e2.trans ?_)
    rw [total, hM]
  have hsucc : ∀ h : H, (1 - x) * t + (1 - j) * x
      ≤ ∑ u : I × K, w u.1 * cond (buy u.1) (1 - x) 1 * m u.2 *
        (if acc h (cond (buy u.1)
          (decode u.1 (cond (buy u.1) (ask u.1 h) (acc h (free u.1))))
          (cond (cond (buy u.1) (ask u.1 h) (acc h (free u.1))) (free u.1) (pick u.2)))
          then (1 : ℝ) else 0) := by
    intro h
    have hS : t ≤ ∑ i, w i *
        (if acc h (if buy i then decode i (ask i h) else free i) then (1 : ℝ) else 0) :=
      htarget h
    have g1 : ∑ i, ((1 - x) * (w i *
          (if acc h (if buy i then decode i (ask i h) else free i) then (1 : ℝ) else 0))
          + (w i - (if buy i then w i else 0)) * x)
        ≤ ∑ i, ∑ k, w i * cond (buy i) (1 - x) 1 * m k *
          (if acc h (cond (buy i)
            (decode i (cond (buy i) (ask i h) (acc h (free i))))
            (cond (cond (buy i) (ask i h) (acc h (free i))) (free i) (pick k)))
            then (1 : ℝ) else 0) :=
      Finset.sum_le_sum (fun i _ => apv_atom acc h m mtotal pick x (w i) (hw i) (hpick h)
        (buy i) (ask i h) (decode i) (free i))
    have g2 := apv_sum w
      (fun i => if acc h (if buy i then decode i (ask i h) else free i) then (1 : ℝ) else 0)
      (fun i => if buy i then w i else 0) x t j hx1 total hM hS
    rw [Fintype.sum_prod_type]
    exact le_trans g2 g1
  exact full_value_unnormalized acc y ((1 - x) * t + (1 - j) * x) (1 - j * x) hy hpos
    (fun u : I × K => w u.1 * cond (buy u.1) (1 - x) 1 * m u.2) hW htot
    (fun u h => cond (buy u.1) (ask u.1 h) (acc h (free u.1))) (fun u => free u.1)
    (fun u b => cond (buy u.1) (decode u.1 b) (cond b (free u.1) (pick u.2))) hsucc

/-- Appending inequality from feasible policies. If a singleton lottery guarantees x and
some policy of purchase rate j guarantees t, then the optimal full-purchase guarantee y
satisfies (1 - x) t + (1 - j) x ≤ y (1 - j x). No prior is assumed. -/
theorem append_full_value {K H A : Type} [Fintype K] (acc : H → A → Bool)
    (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (mtotal : ∑ k, m k = 1) (pick : K → A)
    (x y t j : ℝ) (hx1 : x ≤ 1) (hpos : 0 < 1 - j * x)
    (hpick : ∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
    (hy : FullValue acc y) (hj : JointRate acc t j) :
    (1 - x) * t + (1 - j) * x ≤ y * (1 - j * x) := by
  exact Exists.elim hj (fun T h1 => Exists.elim h1 (fun instT h2 =>
    Exists.elim h2 (fun w h3 => Exists.elim h3 (fun buy h4 =>
    Exists.elim h4 (fun ask h5 => Exists.elim h5 (fun free h6 =>
    Exists.elim h6 (fun decode h7 =>
      apv_policy acc w h7.1 h7.2.1 buy ask free decode m hm mtotal pick x y t j
        hx1 hpos hpick h7.2.2.1 h7.2.2.2 hy)))))))

/-- Universal bound without dual priors. The singleton lottery only has to guarantee an x
with t - x ≤ j x and t - x ≤ j (1 - x). -/
theorem feasible_frontier_bound {K H A : Type} [Fintype K] (acc : H → A → Bool)
    (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (mtotal : ∑ k, m k = 1) (pick : K → A)
    (x y t j : ℝ) (hj0 : 0 ≤ j) (hj1 : j ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (h1 : t - x ≤ j * x) (h2 : t - x ≤ j * (1 - x))
    (hpick : ∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
    (hy : FullValue acc y) (hj : JointRate acc t j) :
    t - x ≤ j * (2 - j) * (y - x) := by
  have hjx : j * x ≤ 1 * x := mul_le_mul_of_nonneg_right hj1 hx0
  have hpos : 0 < 1 - j * x := by linarith
  have h3 : (1 - x) * t + (1 - j) * x ≤ y * (1 - j * x) :=
    append_full_value acc m hm mtotal pick x y t j (le_of_lt hx1) hpos hpick hy hj
  have h4 : (1 - x) * ((t - x) + (1 - j) * x) ≤ (y - x) * (1 - j * x) := by linarith
  exact real_frontier_core j x (t - x) (y - x) hj0 hj1 hx0 hx1 h1 h2 h4

/-! ## Singleton lotteries extracted from a joint policy

Both scalar hypotheses of feasible_frontier_bound are derived here from the joint policy.
One lottery keeps every unpaid atom and plays both decoder outputs of every paid atom. The
other keeps the unpaid atoms only. The better of the two satisfies both inequalities. -/

/-- The number x is guaranteed in every state by a finite lottery over single actions. -/
noncomputable def SingletonRate {H A : Type} (acc : H → A → Bool) (x : ℝ) : Prop :=
  ∃ K : Type, ∃ instK : Fintype K, ∃ m : K → ℝ, ∃ pick : K → A,
    (∀ k, 0 ≤ m k) ∧ (∑ k, m k = 1) ∧
    (∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))

private theorem sx_joint_elim {H A : Type} (acc : H → A → Bool) (t j : ℝ) (P : Prop)
    (hj : JointRate acc t j)
    (k : ∀ (T : Type) (instT : Fintype T) (w : T → ℝ) (buy : T → Bool)
      (ask : T → H → Bool) (free : T → A) (decode : T → Bool → A),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      (∀ h, t ≤ CalibrationDecision.success w buy ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h) →
      CalibrationDecision.mass w buy = j → P) : P :=
  Exists.elim hj (fun T h1 => Exists.elim h1 (fun instT h2 =>
    Exists.elim h2 (fun w h3 => Exists.elim h3 (fun buy h4 =>
    Exists.elim h4 (fun ask h5 => Exists.elim h5 (fun free h6 =>
    Exists.elim h6 (fun decode h7 =>
      k T instT w buy ask free decode h7.1 h7.2.1 h7.2.2.1 h7.2.2.2)))))))

private theorem sx_ind_nonneg (p : Bool) : (0 : ℝ) ≤ (if p then (1 : ℝ) else 0) := by
  cases p <;> simp

private theorem sx_sum_bool (g : Bool → ℝ) : ∑ b : Bool, g b = g true + g false := by
  first
    | exact Fintype.sum_bool g
    | simp

private theorem sx_quotient (p c : ℝ) (hc : 0 < c) : ∃ z : ℝ, z * c = p := by
  have key : ∀ e : ℝ, e * c = 1 → ∃ z : ℝ, z * c = p := by
    intro e he
    exact ⟨p * e, by rw [mul_assoc, he, mul_one]⟩
  exact key _ (inv_mul_cancel₀ hc.ne')

private theorem sx_cancel (p q c : ℝ) (hc : 0 < c) (h : p * c ≤ q * c) : p ≤ q :=
  Classical.byContradiction (fun hn =>
    absurd h (not_le.mpr (mul_lt_mul_of_pos_right (not_le.mp hn) hc)))

private theorem sx_sel_nonneg (c : ℝ) (hc : 0 ≤ c) (b : Bool) :
    0 ≤ (if b then c else 0) := by
  cases b
  exact le_refl (0 : ℝ)
  exact hc

private theorem sx_sel_le (c : ℝ) (hc : 0 ≤ c) (b : Bool) :
    (if b then c else 0) ≤ c := by
  cases b
  exact hc
  exact le_refl c

private theorem sx_mass_unit {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (buy : I → Bool) (q : ℝ)
    (hq : CalibrationDecision.mass w buy = q) : 0 ≤ q ∧ q ≤ 1 := by
  have h0 : 0 ≤ ∑ i, (if buy i then w i else 0) :=
    Finset.sum_nonneg (fun i _ => sx_sel_nonneg (w i) (hw i) (buy i))
  have h1 : ∑ i, (if buy i then w i else 0) ≤ ∑ i, w i :=
    Finset.sum_le_sum (fun i _ => sx_sel_le (w i) (hw i) (buy i))
  rw [← hq]
  exact ⟨h0, le_trans h1 (le_of_eq total)⟩

/-- Every feasible purchase rate lies in the unit interval. -/
theorem joint_rate_unit {H A : Type} (acc : H → A → Bool) (t j : ℝ)
    (hj : JointRate acc t j) : 0 ≤ j ∧ j ≤ 1 :=
  sx_joint_elim acc t j (0 ≤ j ∧ j ≤ 1) hj
    (fun T instT w buy ask free decode hw total ht hm =>
      sx_mass_unit w hw total buy j hm)

private theorem sx_success_le_one {I H A : Type} [Fintype I] (acc : H → A → Bool) (h : H)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A) (decode : I → Bool → A) :
    CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h ≤ 1 := by
  have h1 : ∑ i, w i *
      (if acc h (if buy i then decode i (ask i h) else free i) then (1 : ℝ) else 0)
      ≤ ∑ i, w i * 1 :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (apv_le _) (hw i))
  have h2 : ∑ i, w i * 1 = 1 := by
    rw [← Finset.sum_mul, total, mul_one]
  exact le_trans h1 (le_of_eq h2)

/-- The optimal full-purchase guarantee is at most one. An empty state space is excluded
because it admits no optimal guarantee. -/
theorem full_value_le_one {H A : Type} (acc : H → A → Bool) (y : ℝ)
    (hy : FullValue acc y) : y ≤ 1 := by
  refine sx_joint_elim acc y 1 (y ≤ 1) hy.1 ?_
  intro T instT w buy ask free decode hw total ht hm
  refine Classical.byContradiction (fun hcon => ?_)
  have hno : ∀ h : H, False := fun h =>
    hcon (le_trans (ht h) (sx_success_le_one acc h w hw total buy ask free decode))
  have hbig : JointRate acc (y + 1) 1 :=
    ⟨T, instT, w, buy, ask, free, decode, hw, total, fun h => (hno h).elim, hm⟩
  have hle : y + 1 ≤ y := hy.2 (y + 1) 1 hbig
  linarith

/-- An unnormalized singleton lottery of mass c > 0 collecting s = x c guarantees x. -/
private theorem sx_normalize {K H A : Type} [instK : Fintype K] (acc : H → A → Bool)
    (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (pick : K → A) (c s x : ℝ) (hc : 0 < c)
    (total : ∑ k, m k = c) (hx : x * c = s)
    (hs : ∀ h, s ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0)) :
    SingletonRate acc x := by
  refine Exists.elim (sx_quotient 1 c hc) (fun e hec => ?_)
  have he : c * e = 1 := (mul_comm c e).trans hec
  have he0 : 0 ≤ e := sx_cancel 0 e c hc (by linarith)
  have hm1 : ∀ k, 0 ≤ m k * e := fun k => mul_nonneg (hm k) he0
  have htot : ∑ k, m k * e = 1 := by
    rw [← Finset.sum_mul, total]
    exact he
  have hg : ∀ h, x ≤ ∑ k, m k * e * (if acc h (pick k) then (1 : ℝ) else 0) := by
    intro h
    have e1 : ∑ k, m k * e * (if acc h (pick k) then (1 : ℝ) else 0)
        = (∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0)) * e := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _ => mul_right_comm _ _ _)
    have e2 : x = s * e := by rw [← hx, mul_assoc, he, mul_one]
    have e3 : s * e ≤ (∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0)) * e :=
      mul_le_mul_of_nonneg_right (hs h) he0
    exact le_trans (le_of_eq e2) (le_trans e3 (le_of_eq e1.symm))
  exact ⟨K, instK, fun k => m k * e, pick, hm1, htot, hg⟩

private theorem sx_cond_nonneg (c : ℝ) (hc : 0 ≤ c) (e b : Bool) :
    0 ≤ cond e c (if b then c else 0) := by
  cases e
  exact sx_sel_nonneg c hc b
  exact hc

private theorem sx_double_atom {A : Type} (g : A → Bool) (c : ℝ) (hc : 0 ≤ c)
    (b a : Bool) (d : Bool → A) (f : A) :
    c * (if g (if b then d a else f) then (1 : ℝ) else 0)
      ≤ c * (if g (if b then d false else f) then (1 : ℝ) else 0)
        + (if b then c else 0) * (if g (d true) then (1 : ℝ) else 0) := by
  have h0 : 0 ≤ c * (if g (d false) then (1 : ℝ) else 0) :=
    mul_nonneg hc (sx_ind_nonneg (g (d false)))
  have h1 : 0 ≤ c * (if g (d true) then (1 : ℝ) else 0) :=
    mul_nonneg hc (sx_ind_nonneg (g (d true)))
  cases b
  exact (by linarith : c * (if g f then (1 : ℝ) else 0)
    ≤ c * (if g f then (1 : ℝ) else 0) + 0 * (if g (d true) then (1 : ℝ) else 0))
  cases a
  exact (by linarith : c * (if g (d false) then (1 : ℝ) else 0)
    ≤ c * (if g (d false) then (1 : ℝ) else 0) + c * (if g (d true) then (1 : ℝ) else 0))
  exact (by linarith : c * (if g (d true) then (1 : ℝ) else 0)
    ≤ c * (if g (d false) then (1 : ℝ) else 0) + c * (if g (d true) then (1 : ℝ) else 0))

private theorem sx_double_fiber {A : Type} (g : A → Bool) (c : ℝ) (hc : 0 ≤ c)
    (b a : Bool) (d : Bool → A) (f : A) :
    c * (if g (if b then d a else f) then (1 : ℝ) else 0)
      ≤ ∑ e : Bool, cond e c (if b then c else 0) *
          (if g (cond e (if b then d false else f) (d true)) then (1 : ℝ) else 0) := by
  have e1 := sx_sum_bool (fun e => cond e c (if b then c else 0) *
    (if g (cond e (if b then d false else f) (d true)) then (1 : ℝ) else 0))
  exact le_trans (sx_double_atom g c hc b a d f) (le_of_eq e1.symm)

/-- Playing both decoder outputs of every paid atom guarantees t / (1 + j). -/
private theorem sx_double {I H A : Type} [Fintype I] (acc : H → A → Bool)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A) (decode : I → Bool → A)
    (t j x : ℝ) (hj0 : 0 ≤ j) (hx : x * (1 + j) = t)
    (htarget : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hmass : CalibrationDecision.mass w buy = j) : SingletonRate acc x := by
  have hM : ∑ i, (if buy i then w i else 0) = j := hmass
  have hc : 0 < 1 + j := by linarith
  have hW : ∀ u : I × Bool, 0 ≤ cond u.2 (w u.1) (if buy u.1 then w u.1 else 0) :=
    fun u => sx_cond_nonneg (w u.1) (hw u.1) u.2 (buy u.1)
  have htot : ∑ u : I × Bool, cond u.2 (w u.1) (if buy u.1 then w u.1 else 0) = 1 + j := by
    have e1 : ∑ i, ∑ b : Bool, cond b (w i) (if buy i then w i else 0)
        = ∑ i, (w i + (if buy i then w i else 0)) :=
      Finset.sum_congr rfl
        (fun i _ => sx_sum_bool (fun b => cond b (w i) (if buy i then w i else 0)))
    rw [Fintype.sum_prod_type]
    refine e1.trans ?_
    rw [Finset.sum_add_distrib, total, hM]
  have hs : ∀ h, t ≤ ∑ u : I × Bool, cond u.2 (w u.1) (if buy u.1 then w u.1 else 0) *
      (if acc h (cond u.2 (if buy u.1 then decode u.1 false else free u.1)
        (decode u.1 true)) then (1 : ℝ) else 0) := by
    intro h
    have hS : t ≤ ∑ i, w i *
        (if acc h (if buy i then decode i (ask i h) else free i) then (1 : ℝ) else 0) :=
      htarget h
    have g1 : ∑ i, w i *
          (if acc h (if buy i then decode i (ask i h) else free i) then (1 : ℝ) else 0)
        ≤ ∑ i, ∑ b : Bool, cond b (w i) (if buy i then w i else 0) *
          (if acc h (cond b (if buy i then decode i false else free i)
            (decode i true)) then (1 : ℝ) else 0) :=
      Finset.sum_le_sum (fun i _ =>
        sx_double_fiber (acc h) (w i) (hw i) (buy i) (ask i h) (decode i) (free i))
    rw [Fintype.sum_prod_type]
    exact le_trans hS g1
  exact sx_normalize acc
    (fun u : I × Bool => cond u.2 (w u.1) (if buy u.1 then w u.1 else 0)) hW
    (fun u : I × Bool => cond u.2 (if buy u.1 then decode u.1 false else free u.1)
      (decode u.1 true)) (1 + j) t x hc htot hx hs

private theorem sx_unpaid_nonneg (c : ℝ) (b : Bool) (hc : 0 ≤ c) :
    0 ≤ c - (if b then c else 0) := by
  cases b
  exact (by linarith : (0 : ℝ) ≤ c - 0)
  exact (by linarith : (0 : ℝ) ≤ c - c)

private theorem sx_unpaid_atom {A : Type} (g : A → Bool) (c : ℝ) (hc : 0 ≤ c)
    (b a : Bool) (d : Bool → A) (f : A) :
    c * (if g (if b then d a else f) then (1 : ℝ) else 0)
      ≤ (c - (if b then c else 0)) * (if g f then (1 : ℝ) else 0)
        + (if b then c else 0) := by
  have h1 : c * (if g (d a) then (1 : ℝ) else 0) ≤ c * 1 :=
    mul_le_mul_of_nonneg_left (apv_le (g (d a))) hc
  cases b
  exact (by linarith : c * (if g f then (1 : ℝ) else 0)
    ≤ (c - 0) * (if g f then (1 : ℝ) else 0) + 0)
  exact (by linarith : c * (if g (d a) then (1 : ℝ) else 0)
    ≤ (c - c) * (if g f then (1 : ℝ) else 0) + c)

/-- The normalized unpaid atoms guarantee (t - j) / (1 - j). -/
private theorem sx_unpaid {I H A : Type} [Fintype I] (acc : H → A → Bool)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A) (decode : I → Bool → A)
    (t j x : ℝ) (hj1 : j < 1) (hx : x * (1 - j) = t - j)
    (htarget : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hmass : CalibrationDecision.mass w buy = j) : SingletonRate acc x := by
  have hM : ∑ i, (if buy i then w i else 0) = j := hmass
  have hc : 0 < 1 - j := by linarith
  have hW : ∀ i, 0 ≤ w i - (if buy i then w i else 0) :=
    fun i => sx_unpaid_nonneg (w i) (buy i) (hw i)
  have htot : ∑ i, (w i - (if buy i then w i else 0)) = 1 - j := by
    rw [Finset.sum_sub_distrib, total, hM]
  have hs : ∀ h, t - j ≤ ∑ i, (w i - (if buy i then w i else 0)) *
      (if acc h (free i) then (1 : ℝ) else 0) := by
    intro h
    have hS : t ≤ ∑ i, w i *
        (if acc h (if buy i then decode i (ask i h) else free i) then (1 : ℝ) else 0) :=
      htarget h
    have g1 : ∑ i, w i *
          (if acc h (if buy i then decode i (ask i h) else free i) then (1 : ℝ) else 0)
        ≤ ∑ i, ((w i - (if buy i then w i else 0)) *
          (if acc h (free i) then (1 : ℝ) else 0) + (if buy i then w i else 0)) :=
      Finset.sum_le_sum (fun i _ =>
        sx_unpaid_atom (acc h) (w i) (hw i) (buy i) (ask i h) (decode i) (free i))
    have g2 : ∑ i, ((w i - (if buy i then w i else 0)) *
          (if acc h (free i) then (1 : ℝ) else 0) + (if buy i then w i else 0))
        = (∑ i, (w i - (if buy i then w i else 0)) *
          (if acc h (free i) then (1 : ℝ) else 0)) + j := by
      rw [Finset.sum_add_distrib, hM]
    have g3 : t ≤ (∑ i, (w i - (if buy i then w i else 0)) *
        (if acc h (free i) then (1 : ℝ) else 0)) + j :=
      le_trans hS (le_trans g1 (le_of_eq g2))
    linarith
  exact sx_normalize acc (fun i => w i - (if buy i then w i else 0)) hW free
    (1 - j) (t - j) x hc htot hx hs

private theorem sx_rate_double {H A : Type} (acc : H → A → Bool) (t j x : ℝ)
    (hj0 : 0 ≤ j) (hx : x * (1 + j) = t) (hj : JointRate acc t j) : SingletonRate acc x :=
  sx_joint_elim acc t j (SingletonRate acc x) hj
    (fun T instT w buy ask free decode hw total ht hm =>
      sx_double acc w hw total buy ask free decode t j x hj0 hx ht hm)

private theorem sx_rate_unpaid {H A : Type} (acc : H → A → Bool) (t j x : ℝ)
    (hj1 : j < 1) (hx : x * (1 - j) = t - j) (hj : JointRate acc t j) :
    SingletonRate acc x :=
  sx_joint_elim acc t j (SingletonRate acc x) hj
    (fun T instT w buy ask free decode hw total ht hm =>
      sx_unpaid acc w hw total buy ask free decode t j x hj1 hx ht hm)

/-- Singleton extraction. A policy of purchase rate j guaranteeing t ≤ 1 yields a singleton
lottery whose guarantee x satisfies t - x ≤ j x and t - x ≤ j (1 - x). -/
theorem singleton_extraction {H A : Type} (acc : H → A → Bool) (t j : ℝ) (hj0 : 0 ≤ j)
    (hj1 : j ≤ 1) (ht : t ≤ 1) (hj : JointRate acc t j) :
    ∃ x : ℝ, SingletonRate acc x ∧ t - x ≤ j * x ∧ t - x ≤ j * (1 - x) := by
  have hc : 0 < 1 + j := by linarith
  refine Exists.elim (sx_quotient t (1 + j) hc) (fun x1 h1 => ?_)
  have s1 : SingletonRate acc x1 := sx_rate_double acc t j x1 hj0 h1 hj
  have caseA : j < 1 →
      ∃ x : ℝ, SingletonRate acc x ∧ t - x ≤ j * x ∧ t - x ≤ j * (1 - x) := by
    intro hlt
    have hd : 0 < 1 - j := by linarith
    refine Exists.elim (sx_quotient (t - j) (1 - j) hd) (fun x2 h2 => ?_)
    have s2 : SingletonRate acc x2 := sx_rate_unpaid acc t j x2 hlt h2 hj
    have up : x1 ≤ x2 →
        ∃ x : ℝ, SingletonRate acc x ∧ t - x ≤ j * x ∧ t - x ≤ j * (1 - x) := by
      intro h12
      have h3 : x1 * (1 + j) ≤ x2 * (1 + j) :=
        mul_le_mul_of_nonneg_right h12 (le_of_lt hc)
      exact ⟨x2, s2, by linarith, by linarith⟩
    have down : x2 ≤ x1 →
        ∃ x : ℝ, SingletonRate acc x ∧ t - x ≤ j * x ∧ t - x ≤ j * (1 - x) := by
      intro h21
      have h3 : x2 * (1 - j) ≤ x1 * (1 - j) :=
        mul_le_mul_of_nonneg_right h21 (le_of_lt hd)
      exact ⟨x1, s1, by linarith, by linarith⟩
    exact Or.elim (le_total x1 x2) up down
  have caseB : j = 1 →
      ∃ x : ℝ, SingletonRate acc x ∧ t - x ≤ j * x ∧ t - x ≤ j * (1 - x) := by
    intro heq
    have h3 : t - x1 ≤ j * (1 - x1) := by
      rw [heq]
      linarith
    exact ⟨x1, s1, by linarith, h3⟩
  exact Or.elim (lt_or_eq_of_le hj1) caseA caseB

/-! ## Thinning an optimal full-purchase lottery -/

private theorem sx_flag_atom {A : Type} (g : A → Bool) (c : ℝ) (hc : 0 ≤ c) (b : Bool)
    (d f : A) :
    c * (if g (if b then d else f) then (1 : ℝ) else 0)
      ≤ c * (if g d then (1 : ℝ) else 0) + (c - (if b then c else 0)) := by
  have h1 : c * (if g f then (1 : ℝ) else 0) ≤ c * 1 :=
    mul_le_mul_of_nonneg_left (apv_le (g f)) hc
  have h0 : 0 ≤ c * (if g d then (1 : ℝ) else 0) := mul_nonneg hc (sx_ind_nonneg (g d))
  cases b
  exact (by linarith : c * (if g f then (1 : ℝ) else 0)
    ≤ c * (if g d then (1 : ℝ) else 0) + (c - 0))
  exact (by linarith : c * (if g d then (1 : ℝ) else 0)
    ≤ c * (if g d then (1 : ℝ) else 0) + (c - c))

/-- A policy of purchase mass one keeps its guarantee when every atom purchases. -/
private theorem sx_full_lottery {I H A : Type} [Fintype I] (acc : H → A → Bool)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (buy : I → Bool) (ask : I → H → Bool) (free : I → A) (decode : I → Bool → A) (y : ℝ)
    (ht : ∀ h, y ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hm : CalibrationDecision.mass w buy = 1) (h : H) :
    y ≤ CalibrationDecision.success w (fun _ => true) ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h := by
  have hM : ∑ i, (if buy i then w i else 0) = 1 := hm
  have hS : y ≤ ∑ i, w i *
      (if acc h (if buy i then decode i (ask i h) else free i) then (1 : ℝ) else 0) := ht h
  have g1 : ∑ i, w i *
        (if acc h (if buy i then decode i (ask i h) else free i) then (1 : ℝ) else 0)
      ≤ ∑ i, (w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)
        + (w i - (if buy i then w i else 0))) :=
    Finset.sum_le_sum (fun i _ =>
      sx_flag_atom (acc h) (w i) (hw i) (buy i) (decode i (ask i h)) (free i))
  have g2 : ∑ i, (w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)
        + (w i - (if buy i then w i else 0)))
      = (∑ i, w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)) + (1 - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, total, hM]
  have g3 : y ≤ (∑ i, w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0))
      + (1 - 1) := le_trans hS (le_trans g1 (le_of_eq g2))
  have g4 : y ≤ ∑ i, w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) := by
    linarith
  rw [full_purchase_success]
  exact g4

/-- Independent thinning of one full-purchase lottery is a committed policy. -/
private theorem sx_thin_policy {K L H A : Type} [Fintype K] [instL : Fintype L]
    (acc : H → A → Bool)
    (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (mtotal : ∑ k, m k = 1) (pick : K → A)
    (n : L → ℝ) (hn : ∀ l, 0 ≤ n l) (ntotal : ∑ l, n l = 1)
    (askF : L → H → Bool) (freeF : L → A) (decF : L → Bool → A)
    (x y t q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q * (y - x) = t - x)
    (hpick : ∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
    (hfull : ∀ h, y ≤ CalibrationDecision.success n (fun _ => true) askF freeF decF
      (fun a => if acc h a then (1 : ℝ) else 0) h) :
    CommittedRate acc y t q := by
  have hsup : ∀ i : Sum K L, mixBuy i = true → 0 < mixWeight q m n i →
      SupportedQuestion acc y (mixAsk askF i) := by
    intro i hb hi
    refine Exists.elim (mix_question_support q m n hn askF i hb hi) (fun l hl => ?_)
    exact ⟨L, instL, n, askF, freeF, decF, l, hn, ntotal, hfull, hl.1, hl.2.symm⟩
  have e : t = (1 - q) * x + q * y := by linarith
  have hs : ∀ h, t ≤ CalibrationDecision.success (mixWeight q m n) mixBuy (mixAsk askF)
      (mixFree pick freeF) (mixDecode pick decF)
      (fun a => if acc h a then (1 : ℝ) else 0) h := by
    intro h
    have h1 := mix_success acc q hq0 hq1 m pick n askF freeF decF x y h (hpick h) (hfull h)
    exact le_trans (le_of_eq e) h1
  exact ⟨Sum K L, inferInstance, mixWeight q m n, mixBuy, mixAsk askF, mixFree pick freeF,
    mixDecode pick decF, mixWeight_nonneg q hq0 hq1 m hm n hn,
    mixWeight_total q m mtotal n ntotal, hsup, hs, mix_purchase_rate q m n ntotal⟩

private theorem sx_thin_rate {H A : Type} (acc : H → A → Bool) (x y t q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q * (y - x) = t - x) (hs : SingletonRate acc x)
    (hy : JointRate acc y 1) : CommittedRate acc y t q :=
  sx_joint_elim acc y 1 (CommittedRate acc y t q) hy
    (fun L instL n buy askF freeF decF hn ntotal hfull hm1 =>
      Exists.elim hs (fun K h1 => Exists.elim h1 (fun instK h2 =>
        Exists.elim h2 (fun m h3 => Exists.elim h3 (fun pick h4 =>
          sx_thin_policy acc m h4.1 h4.2.1 pick n hn ntotal askF freeF decF x y t q
            hq0 hq1 hq h4.2.2
            (sx_full_lottery acc n hn ntotal buy askF freeF decF y hfull hm1))))))

private theorem sx_zero_policy {K H A : Type} [instK : Fintype K] (acc : H → A → Bool)
    (y t x : ℝ) (m : K → ℝ) (hm : ∀ k, 0 ≤ m k) (mtotal : ∑ k, m k = 1) (pick : K → A)
    (htx : t ≤ x)
    (hpick : ∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0)) :
    CommittedRate acc y t 0 := by
  have hno : ∀ k : K, false = true → 0 < m k →
      SupportedQuestion acc y (fun _ : H => false) := by
    intro k hb hk
    cases hb
  have hz : CalibrationDecision.mass m (fun _ : K => false) = 0 := by
    first
      | exact Finset.sum_eq_zero (fun k _ => rfl)
      | simp [CalibrationDecision.mass]
  exact ⟨K, instK, m, fun _ => false, fun _ _ => false, pick, fun k _ => pick k, hm, mtotal,
    hno, fun h => le_trans htx (hpick h), hz⟩

private theorem sx_zero_rate {H A : Type} (acc : H → A → Bool) (y t x : ℝ) (htx : t ≤ x)
    (hs : SingletonRate acc x) : CommittedRate acc y t 0 :=
  Exists.elim hs (fun K h1 => Exists.elim h1 (fun instK h2 =>
    Exists.elim h2 (fun m h3 => Exists.elim h3 (fun pick h4 =>
      sx_zero_policy acc y t x m h4.1 h4.2.1 pick htx h4.2.2))))

private theorem sx_rate_frontier {H A : Type} (acc : H → A → Bool) (x y t j : ℝ)
    (hj0 : 0 ≤ j) (hj1 : j ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (b1 : t - x ≤ j * x) (b2 : t - x ≤ j * (1 - x)) (hs : SingletonRate acc x)
    (hy : FullValue acc y) (hj : JointRate acc t j) :
    t - x ≤ j * (2 - j) * (y - x) :=
  Exists.elim hs (fun K h1 => Exists.elim h1 (fun instK h2 =>
    Exists.elim h2 (fun m h3 => Exists.elim h3 (fun pick h4 =>
      feasible_frontier_bound acc m h4.1 h4.2.1 pick x y t j hj0 hj1 hx0 hx1 b1 b2
        h4.2.2 hy hj))))

/-- Universal upper bound for policies. Whenever the optimal full-purchase guarantee y
exists and some policy of purchase rate j guarantees t, a committed policy guarantees t at
a purchase rate of at most j (2 - j). It thins one optimal full-purchase lottery. No prior,
no finiteness of the state space and no restriction on t is assumed. -/
theorem committed_rate_upper_bound {H A : Type} (acc : H → A → Bool) (y t j : ℝ)
    (hy : FullValue acc y) (hj : JointRate acc t j) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ j * (2 - j) ∧ CommittedRate acc y t q := by
  have hu : 0 ≤ j ∧ j ≤ 1 := joint_rate_unit acc t j hj
  have hj0 : 0 ≤ j := hu.1
  have hj1 : j ≤ 1 := hu.2
  have hy1 : y ≤ 1 := full_value_le_one acc y hy
  have hty : t ≤ y := hy.2 t j hj
  have hj2 : 0 ≤ 2 - j := by linarith
  have hQ : 0 ≤ j * (2 - j) := mul_nonneg hj0 hj2
  refine Exists.elim (singleton_extraction acc t j hj0 hj1 (le_trans hty hy1) hj)
    (fun x hx => ?_)
  have caseA : t ≤ x → ∃ q : ℝ, 0 ≤ q ∧ q ≤ j * (2 - j) ∧ CommittedRate acc y t q :=
    fun htx => ⟨0, le_refl 0, hQ, sx_zero_rate acc y t x htx hx.1⟩
  have caseB : x < t → ∃ q : ℝ, 0 ≤ q ∧ q ≤ j * (2 - j) ∧ CommittedRate acc y t q := by
    intro hxt
    have b1 : t - x ≤ j * x := hx.2.1
    have b2 : t - x ≤ j * (1 - x) := hx.2.2
    have hx0 : 0 ≤ x := by
      refine Classical.byContradiction (fun hn => ?_)
      have h1 : x < 0 := not_le.mp hn
      have h2 : j * x ≤ j * 0 := mul_le_mul_of_nonneg_left (le_of_lt h1) hj0
      linarith
    have hx1 : x < 1 := by linarith
    have hd : 0 < y - x := by linarith
    have h3 : t - x ≤ j * (2 - j) * (y - x) :=
      sx_rate_frontier acc x y t j hj0 hj1 hx0 hx1 b1 b2 hx.1 hy hj
    refine Exists.elim (sx_quotient (t - x) (y - x) hd) (fun q hq => ?_)
    have q0 : 0 ≤ q := sx_cancel 0 q (y - x) hd (by linarith)
    have q1 : q ≤ 1 := sx_cancel q 1 (y - x) hd (by linarith)
    have q2 : q ≤ j * (2 - j) :=
      sx_cancel q (j * (2 - j)) (y - x) hd (le_trans (le_of_eq hq) h3)
    exact ⟨q, q0, q2, sx_thin_rate acc x y t q q0 q1 hq hx.1 hy.1⟩
  exact Or.elim (Classical.em (t ≤ x)) caseA (fun hn => caseB (not_le.mp hn))

/-- Every committed policy is a joint policy, so the refitted rate is at least the joint
rate. -/
theorem committed_to_joint {H A : Type} (acc : H → A → Bool) (y t q : ℝ)
    (h : CommittedRate acc y t q) : JointRate acc t q :=
  Exists.elim h (fun J h1 => Exists.elim h1 (fun instJ h2 =>
    Exists.elim h2 (fun v h3 => Exists.elim h3 (fun buy h4 =>
    Exists.elim h4 (fun ask h5 => Exists.elim h5 (fun free h6 =>
    Exists.elim h6 (fun decode h7 =>
      ⟨J, instJ, v, buy, ask, free, decode, h7.1, h7.2.1, h7.2.2.2.1, h7.2.2.2.2⟩)))))))

/-- Upper half of the frontier. On every finite instance, at every target t, the least
refitted rate is at most j (2 - j), where j is the least joint rate. -/
theorem frontier_instance_le (t j q0 : ℝ) (h : FrontierInstance t j q0) :
    q0 ≤ j * (2 - j) := by
  refine Exists.elim h (fun H h1 => Exists.elim h1 (fun instH h2 =>
    Exists.elim h2 (fun A h3 => Exists.elim h3 (fun instA h4 =>
    Exists.elim h4 (fun acc h5 => Exists.elim h5 (fun y h6 => ?_))))))
  refine Exists.elim (committed_rate_upper_bound acc y t j h6.2.1 h6.2.2.1.1)
    (fun q hq => ?_)
  exact le_trans (h6.2.2.2.2 q hq.2.2) hq.2.1

/-! ## The endpoint j = 1

Two states require opposite actions. The relation lab h a holds exactly when a = h. -/

private theorem sx_full_mass {I : Type} [Fintype I] (w : I → ℝ) (total : ∑ i, w i = 1) :
    CalibrationDecision.mass w (fun _ => true) = 1 := by
  have h2 : ∑ i, (if (true : Bool) then w i else 0) = ∑ i, w i :=
    Finset.sum_congr rfl (fun i _ => if_pos rfl)
  first
    | exact h2.trans total
    | simp [CalibrationDecision.mass, total]

private theorem sx_sure {I H A : Type} [Fintype I] (acc : H → A → Bool)
    (w : I → ℝ) (total : ∑ i, w i = 1) (ask : I → H → Bool) (free : I → A)
    (decode : I → Bool → A) (h : H) (hsure : ∀ i, acc h (decode i (ask i h)) = true) :
    1 ≤ CalibrationDecision.success w (fun _ => true) ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h := by
  have h1 : ∀ i, w i = w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) :=
    fun i => by simp [hsure i]
  have h2 : ∑ i, w i = ∑ i, w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl (fun i _ => h1 i)
  rw [full_purchase_success]
  exact le_of_eq (total.symm.trans h2)

private theorem sx_sure_joint {I H A : Type} [instI : Fintype I] (acc : H → A → Bool)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (ask : I → H → Bool)
    (free : I → A) (decode : I → Bool → A)
    (hsure : ∀ i h, acc h (decode i (ask i h)) = true) : JointRate acc 1 1 :=
  ⟨I, instI, w, fun _ => true, ask, free, decode, hw, total,
    fun h => sx_sure acc w total ask free decode h (fun i => hsure i h),
    sx_full_mass w total⟩

private theorem sx_sure_committed {I H A : Type} [instI : Fintype I] (acc : H → A → Bool)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (ask : I → H → Bool)
    (free : I → A) (decode : I → Bool → A)
    (hsure : ∀ i h, acc h (decode i (ask i h)) = true) : CommittedRate acc 1 1 1 := by
  have hs : ∀ h, 1 ≤ CalibrationDecision.success w (fun _ => true) ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h :=
    fun h => sx_sure acc w total ask free decode h (fun i => hsure i h)
  have hsup : ∀ k : I, true = true → 0 < w k → SupportedQuestion acc 1 (ask k) :=
    fun k _ hk => ⟨I, instI, w, ask, free, decode, k, hw, total, hs, hk, rfl⟩
  exact ⟨I, instI, w, fun _ => true, ask, free, decode, hw, total, hsup, hs,
    sx_full_mass w total⟩

private theorem sx_lab_single (a : Bool) :
    ∑ h : Bool, (1 / 2 : ℝ) * (if lab h a then (1 : ℝ) else 0) ≤ 1 / 2 := by
  have e := sx_sum_bool (fun h => (1 / 2 : ℝ) * (if lab h a then (1 : ℝ) else 0))
  have e2 : (1 / 2 : ℝ) * (if lab true a then (1 : ℝ) else 0)
      + (1 / 2 : ℝ) * (if lab false a then (1 : ℝ) else 0) ≤ 1 / 2 := by
    cases a <;> norm_num [lab]
  exact le_trans (le_of_eq e) e2

private theorem sx_half_le (g : Bool → Bool) :
    ∑ h : Bool, (1 / 2 : ℝ) * (if g h then (1 : ℝ) else 0) ≤ 1 := by
  have e := sx_sum_bool (fun h => (1 / 2 : ℝ) * (if g h then (1 : ℝ) else 0))
  have a1 : (if g true then (1 : ℝ) else 0) ≤ 1 := apv_le (g true)
  have a2 : (if g false then (1 : ℝ) else 0) ≤ 1 := apv_le (g false)
  have e2 : (1 / 2 : ℝ) * (if g true then (1 : ℝ) else 0)
      + (1 / 2 : ℝ) * (if g false then (1 : ℝ) else 0) ≤ 1 := by linarith
  exact le_trans (le_of_eq e) e2

private theorem sx_lab_lower (q : ℝ) (hq : JointRate lab 1 q) : 1 ≤ q := by
  refine sx_joint_elim lab 1 q (1 ≤ q) hq ?_
  intro T instT w buy ask free decode hw total ht hm
  have r0 : ∀ _h : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have r1 : ∑ _h : Bool, (1 / 2 : ℝ) = 1 :=
    (sx_sum_bool (fun _ => (1 / 2 : ℝ))).trans (by norm_num)
  have h1 := prior_cap_purchase_rate w hw total (fun _ : Bool => (1 / 2 : ℝ)) r0 r1 lab
    buy ask free decode (1 / 2) 1 1 sx_lab_single
    (fun i _ _ => sx_half_le (fun h => lab h (decode i (ask i h)))) ht
  rw [hm] at h1
  linarith

/-- The endpoint j = 1: at target one, both optimal rates equal one. -/
theorem endpoint_frontier_instance : FrontierInstance 1 1 1 := by
  have u0 : ∀ _i : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have u1 : ∑ _i : Unit, (1 : ℝ) = 1 := by simp
  have hsure : ∀ (_i : Unit) (h : Bool), lab h h = true := by
    intro i h
    cases h <;> rfl
  have hJ : JointRate lab 1 1 :=
    sx_sure_joint lab (fun _ : Unit => (1 : ℝ)) u0 u1 (fun _ h => h) (fun _ => true)
      (fun _ b => b) hsure
  have hC : CommittedRate lab 1 1 1 :=
    sx_sure_committed lab (fun _ : Unit => (1 : ℝ)) u0 u1 (fun _ h => h) (fun _ => true)
      (fun _ b => b) hsure
  have hcap : ∀ t q : ℝ, JointRate lab t q → t ≤ 1 := fun t q hq =>
    sx_joint_elim lab t q (t ≤ 1) hq
      (fun T instT w buy ask free decode hw total ht hm =>
        le_trans (ht true) (sx_success_le_one lab true w hw total buy ask free decode))
  have hF : FullValue lab 1 := ⟨hJ, hcap⟩
  exact ⟨Bool, inferInstance, Bool, inferInstance, lab, 1, le_refl 1, hF,
    ⟨hJ, sx_lab_lower⟩, hC,
    fun q hq => sx_lab_lower q (committed_to_joint lab 1 1 q hq)⟩

/-! ## The sharp frontier -/

/-- Sharp refit frontier. For every rational j = a / b in [1/3, 1], j (2 - j) is the least
upper bound of the optimal refitted rates over finite instances with least joint rate j.
The first clause bounds every instance at every target. The second shows that no smaller
bound holds, already among instances at the single target (1 + j) / 2. -/
theorem sharp_refit_frontier (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 3 * a)
    (j : ℝ) (hj : j * b = a) :
    (∀ t q0 : ℝ, FrontierInstance t j q0 → q0 ≤ j * (2 - j)) ∧
    (∀ c : ℝ, (∀ q0 : ℝ, FrontierInstance ((1 + j) / 2) j q0 → q0 ≤ c) →
      j * (2 - j) ≤ c) := by
  refine ⟨fun t q0 h => frontier_instance_le t j q0 h, fun c hc => ?_⟩
  have caseA : a < b → j * (2 - j) ≤ c := by
    intro hlt
    refine Classical.byContradiction (fun hn => ?_)
    have hcl : c < j * (2 - j) := not_le.mp hn
    have hε : 0 < j * (2 - j) - c := by linarith
    refine Exists.elim (frontier_approached a b ha hlt hb j hj (j * (2 - j) - c) hε)
      (fun q0 h => ?_)
    have h1 : q0 ≤ c := hc q0 h.1
    have h2 : j * (2 - j) - (j * (2 - j) - c) < q0 := h.2.1
    linarith
  have caseB : a = b → j * (2 - j) ≤ c := by
    intro heq
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le ha hab)
    have hj2 : j * (b : ℝ) = 1 * (b : ℝ) := by rw [hj, heq, one_mul]
    have hj1 : j = 1 :=
      le_antisymm (sx_cancel j 1 (b : ℝ) hbpos (le_of_eq hj2))
        (sx_cancel 1 j (b : ℝ) hbpos (le_of_eq hj2.symm))
    have hE : FrontierInstance ((1 + j) / 2) j 1 := by
      have e : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
      rw [hj1, e]
      exact endpoint_frontier_instance
    have h1 : (1 : ℝ) ≤ c := hc 1 hE
    rw [hj1]
    linarith
  exact Or.elim (lt_or_eq_of_le hab) caseA caseB

/-- At joint rate 1/2 the sharp supremum of the refitted rate is 3/4. The sharp ratio is
therefore 3/2 and the sharp absolute saving is 1/4. -/
theorem sharp_half_rate :
    (∀ t q0 : ℝ, FrontierInstance t (1 / 2) q0 → q0 ≤ 3 / 4) ∧
    (∀ c : ℝ, (∀ q0 : ℝ, FrontierInstance ((1 + 1 / 2) / 2) (1 / 2) q0 → q0 ≤ c) →
      3 / 4 ≤ c) := by
  have h := sharp_refit_frontier 1 2 (by norm_num) (by norm_num) (by norm_num) (1 / 2)
    (by norm_num)
  have e : (1 / 2 : ℝ) * (2 - 1 / 2) = 3 / 4 := by norm_num
  exact ⟨fun t q0 hq => le_trans (h.1 t q0 hq) (le_of_eq e),
    fun c hc => le_trans (le_of_eq e.symm) (h.2 c hc)⟩

end SharpRefitFrontier

namespace SharpRefitFrontier

/-! ## Nonattainment for 0 < j < 1

Equality in the universal bound forces the singleton guarantee 1/2 and the target
(1 + j) / 2. The unpaid lottery is then paired with an independent copy of itself. Repeated
draws of one atom waste an action, so a small multiple e of the original policy can be
removed from the diagonal and from the paid atoms. The remaining full-purchase lottery
beats the optimal guarantee y, a contradiction. The argument is primal: it uses neither
dual priors nor finiteness of the state space. -/

/-- Evaluation of a conditional whose condition holds. Inside this namespace the name takes
precedence over the deprecated root lemma, so all later uses resolve here. -/
private theorem if_pos {c : Prop} {inst : Decidable c} (hc : c) {α : Type} {t e : α} :
    (if c then t else e) = t := by
  simp [hc]

/-- Evaluation of a conditional whose condition fails, with the same precedence. -/
private theorem if_neg {c : Prop} {inst : Decidable c} (hc : ¬c) {α : Type} {t e : α} :
    (if c then t else e) = e := by
  simp [hc]

private theorem na_ind_nonneg (p : Bool) : (0 : ℝ) ≤ (if p then (1 : ℝ) else 0) := by
  by_cases hp : p = true
  · rw [if_pos hp]
    exact zero_le_one
  · exact le_of_eq (if_neg hp).symm

private theorem na_ind_le_one (p : Bool) : (if p then (1 : ℝ) else 0) ≤ 1 := by
  by_cases hp : p = true
  · exact le_of_eq (if_pos hp)
  · rw [if_neg hp]
    exact zero_le_one

private theorem na_ind_idem (p : Bool) :
    (if p then (1 : ℝ) else 0) * (if p then (1 : ℝ) else 0)
      = (if p then (1 : ℝ) else 0) := by
  by_cases hp : p = true
  · rw [if_pos hp, mul_one]
  · rw [if_neg hp, mul_zero]

private theorem na_cover {H A : Type} (acc : H → A → Bool) (h : H) (f g : A) :
    (if acc h (cond (acc h f) f g) then (1 : ℝ) else 0)
      = (if acc h f then (1 : ℝ) else 0)
        + (1 - (if acc h f then (1 : ℝ) else 0)) * (if acc h g then (1 : ℝ) else 0) := by
  cases hf : acc h f with
  | false => simp [hf]
  | true => simp [hf]

private theorem na_unpaid_nonneg (c : ℝ) (hc : 0 ≤ c) (b : Bool) :
    0 ≤ (if b then (0 : ℝ) else c) := by
  by_cases hb : b = true
  · have h1 : (if b then (0 : ℝ) else c) = 0 := if_pos hb
    exact le_of_eq h1.symm
  · have h1 : (if b then (0 : ℝ) else c) = c := if_neg hb
    rw [h1]
    exact hc

private theorem na_paid_nonneg (c : ℝ) (hc : 0 ≤ c) (b : Bool) :
    0 ≤ (if b then c else 0) := by
  by_cases hb : b = true
  · have h1 : (if b then c else 0) = c := if_pos hb
    rw [h1]
    exact hc
  · have h1 : (if b then c else 0) = 0 := if_neg hb
    exact le_of_eq h1.symm

private theorem na_sel_add (c : ℝ) (b : Bool) :
    (if b then (0 : ℝ) else c) + (if b then c else 0) = c := by
  by_cases hb : b = true
  · rw [if_pos hb, if_pos hb, zero_add]
  · rw [if_neg hb, if_neg hb, add_zero]

private theorem na_split_atom (c : ℝ) (hc : 0 ≤ c) (b : Bool) (F P : ℝ) (hF : F ≤ 1)
    (hP : 0 ≤ P) :
    (if b then (0 : ℝ) else c) * F + (if b then c else 0) * P + (if b then c else 0)
      ≤ c * P + c := by
  by_cases hb : b = true
  · rw [if_pos hb, if_pos hb]
    linarith
  · rw [if_neg hb, if_neg hb]
    have h1 := mul_le_mul_of_nonneg_left hF hc
    have h2 := mul_nonneg hc hP
    linarith

private theorem na_unpaid_total {I : Type} [Fintype I] (w : I → ℝ) (total : ∑ i, w i = 1)
    (buy : I → Bool) (j : ℝ) (hmass : CalibrationDecision.mass w buy = j) :
    ∑ i, (if buy i then (0 : ℝ) else w i) = 1 - j := by
  have h1 : ∑ i, (if buy i then w i else 0) = j := hmass
  have h2 : ∑ i, ((if buy i then (0 : ℝ) else w i) + (if buy i then w i else 0))
      = ∑ i, w i := by
    apply Finset.sum_congr rfl
    intro i _
    exact na_sel_add (w i) (buy i)
  rw [Finset.sum_add_distrib] at h2
  linarith

private theorem na_le_total {T : Type} [Fintype T] (w F : T → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ i, F i ≤ 1) : ∑ i, w i * F i ≤ ∑ i, w i := by
  apply Finset.sum_le_sum
  intro i _
  have h1 := mul_le_mul_of_nonneg_left (hF i) (hw i)
  linarith

private theorem na_quot (p c : ℝ) (hc : 0 < c) : ∃ q : ℝ, q * c = p := by
  have h : c ≠ 0 := hc.ne'
  refine ⟨p / c, ?_⟩
  simp [h]

/-! ### Elimination of finite policies -/

private theorem na_joint_elim {H A : Type} (acc : H → A → Bool) (t j : ℝ) (P : Prop)
    (hj : JointRate acc t j)
    (k : ∀ (T : Type) (instT : Fintype T) (w : T → ℝ) (buy : T → Bool)
      (ask : T → H → Bool) (free : T → A) (decode : T → Bool → A),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      (∀ h, t ≤ CalibrationDecision.success w buy ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h) →
      CalibrationDecision.mass w buy = j → P) : P :=
  Exists.elim hj (fun T h1 => Exists.elim h1 (fun instT h2 => Exists.elim h2 (fun w h3 =>
    Exists.elim h3 (fun buy h4 => Exists.elim h4 (fun ask h5 => Exists.elim h5 (fun free h6 =>
      Exists.elim h6 (fun decode h7 =>
        k T instT w buy ask free decode h7.1 h7.2.1 h7.2.2.1 h7.2.2.2)))))))

private theorem na_singleton_elim {H A : Type} (acc : H → A → Bool) (x : ℝ) (P : Prop)
    (hs : SingletonRate acc x)
    (k : ∀ (K : Type) (instK : Fintype K) (m : K → ℝ) (pick : K → A),
      (∀ i, 0 ≤ m i) → (∑ i, m i = 1) →
      (∀ h, x ≤ ∑ i, m i * (if acc h (pick i) then (1 : ℝ) else 0)) → P) : P :=
  Exists.elim hs (fun K h1 => Exists.elim h1 (fun instK h2 => Exists.elim h2 (fun m h3 =>
    Exists.elim h3 (fun pick h4 => k K instK m pick h4.1 h4.2.1 h4.2.2))))

/-! ### Sums over independent pairs with a reduced diagonal -/

private theorem na_delta {T : Type} [Fintype T] [DecidableEq T] (i : T) (e : ℝ)
    (g : T → ℝ) : ∑ k, (if k = i then e else 0) * g k = e * g i := by
  have h1 : ∑ k, (if k = i then e else 0) * g k = (if i = i then e else 0) * g i := by
    apply Finset.sum_eq_single i
    · intro k _ hk
      rw [if_neg hk, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h1, if_pos (Eq.refl i)]

private theorem na_sum2 {T : Type} [Fintype T] (f g : T → ℝ) (a b : ℝ) :
    ∑ k, (a * f k + b * g k) = a * (∑ k, f k) + b * (∑ k, g k) := by
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

private theorem na_sum3 {T : Type} [Fintype T] (f g r : T → ℝ) (a b c : ℝ) :
    ∑ k, (a * f k + b * g k + c * r k)
      = a * (∑ k, f k) + b * (∑ k, g k) + c * (∑ k, r k) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]

private theorem na_inner {T : Type} [Fintype T] [DecidableEq T] (u F : T → ℝ) (e m : ℝ)
    (hu : ∑ k, u k = m) (hF : ∀ k, F k * F k = F k) (i : T) :
    ∑ k, u i * (u k - (if k = i then e else 0)) * (F i + (1 - F i) * F k)
      = u i * (m * F i + (1 - F i) * (∑ k, u k * F k) - e * F i) := by
  have h1 : ∑ k, u i * (u k - (if k = i then e else 0)) * (F i + (1 - F i) * F k)
      = ∑ k, ((u i * F i) * u k + (u i * (1 - F i)) * (u k * F k)
        + (0 - u i) * ((if k = i then e else 0) * (F i + (1 - F i) * F k))) := by
    apply Finset.sum_congr rfl
    intro k _
    linarith
  have h2 : ∑ k, ((u i * F i) * u k + (u i * (1 - F i)) * (u k * F k)
        + (0 - u i) * ((if k = i then e else 0) * (F i + (1 - F i) * F k)))
      = (u i * F i) * (∑ k, u k) + (u i * (1 - F i)) * (∑ k, u k * F k)
        + (0 - u i) * (∑ k, (if k = i then e else 0) * (F i + (1 - F i) * F k)) :=
    na_sum3 u (fun k => u k * F k)
      (fun k => (if k = i then e else 0) * (F i + (1 - F i) * F k)) (u i * F i)
      (u i * (1 - F i)) (0 - u i)
  have h3 : ∑ k, (if k = i then e else 0) * (F i + (1 - F i) * F k)
      = e * (F i + (1 - F i) * F i) := na_delta i e (fun k => F i + (1 - F i) * F k)
  rw [h1, h2, h3, hu]
  have h4 : u i * e * (F i * F i) = u i * e * F i := by
    rw [hF i]
  linarith [h4]

private theorem na_pair_value {T : Type} [Fintype T] [DecidableEq T] (u F : T → ℝ)
    (e m U : ℝ) (hu : ∑ k, u k = m) (hF : ∀ k, F k * F k = F k)
    (hU : ∑ k, u k * F k = U) :
    ∑ i, ∑ k, u i * (u k - (if k = i then e else 0)) * (F i + (1 - F i) * F k)
      = 2 * m * U - U * U - e * U := by
  have h1 : ∑ i, ∑ k, u i * (u k - (if k = i then e else 0)) * (F i + (1 - F i) * F k)
      = ∑ i, ((m - U - e) * (u i * F i) + U * u i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [na_inner u F e m hu hF i, hU]
    linarith
  have h2 : ∑ i, ((m - U - e) * (u i * F i) + U * u i)
      = (m - U - e) * (∑ i, u i * F i) + U * (∑ i, u i) :=
    na_sum2 (fun i => u i * F i) u (m - U - e) U
  rw [h1, h2, hU, hu]
  linarith

private theorem na_pair_total {T : Type} [Fintype T] [DecidableEq T] (u : T → ℝ)
    (e m : ℝ) (hu : ∑ k, u k = m) :
    ∑ i, ∑ k, u i * (u k - (if k = i then e else 0)) = m * (m - e) := by
  have hrow : ∀ i, ∑ k, u i * (u k - (if k = i then e else 0)) = (m - e) * u i := by
    intro i
    have h1 : ∑ k, u i * (u k - (if k = i then e else 0))
        = ∑ k, (u i * u k + (0 - u i) * ((if k = i then e else 0) * (1 : ℝ))) := by
      apply Finset.sum_congr rfl
      intro k _
      linarith
    have h2 : ∑ k, (u i * u k + (0 - u i) * ((if k = i then e else 0) * (1 : ℝ)))
        = u i * (∑ k, u k) + (0 - u i) * (∑ k, (if k = i then e else 0) * (1 : ℝ)) :=
      na_sum2 u (fun k => (if k = i then e else 0) * (1 : ℝ)) (u i) (0 - u i)
    have h3 : ∑ k, (if k = i then e else 0) * (1 : ℝ) = e * 1 :=
      na_delta i e (fun _ => (1 : ℝ))
    rw [h1, h2, h3, hu]
    linarith
  have h4 : ∑ i, ∑ k, u i * (u k - (if k = i then e else 0)) = ∑ i, (m - e) * u i := by
    apply Finset.sum_congr rfl
    intro i _
    exact hrow i
  have h5 : ∑ i, (m - e) * u i = (m - e) * (∑ i, u i) := by
    rw [Finset.mul_sum]
  rw [h4, h5, hu]
  linarith

private theorem na_split {T : Type} [Fintype T] (G : Sum (T × T) T → ℝ) :
    ∑ a : Sum (T × T) T, G a
      = (∑ i : T, ∑ k : T, G (Sum.inl (i, k))) + ∑ i : T, G (Sum.inr i) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]

/-! ### The perturbed pair lottery

Atoms are ordered pairs of unpaid atoms and single paid atoms. A pair asks whether its first
action is acceptable and otherwise plays its second action. -/

noncomputable def dupWeight {T : Type} [DecidableEq T] (u b : T → ℝ) (e c : ℝ) :
    Sum (T × T) T → ℝ :=
  Sum.elim (fun z : T × T => u z.1 * (u z.2 - (if z.2 = z.1 then e else 0)))
    (fun i : T => b i * c)

noncomputable def dupAsk {T H A : Type} (acc : H → A → Bool) (free : T → A)
    (ask : T → H → Bool) : Sum (T × T) T → H → Bool :=
  Sum.elim (fun (z : T × T) (h : H) => acc h (free z.1)) ask

noncomputable def dupFree {T A : Type} (free : T → A) : Sum (T × T) T → A :=
  Sum.elim (fun z : T × T => free z.1) free

noncomputable def dupDecode {T A : Type} (free : T → A) (decode : T → Bool → A) :
    Sum (T × T) T → Bool → A :=
  Sum.elim (fun (z : T × T) (a : Bool) => cond a (free z.1) (free z.2)) decode

private theorem na_weight_nonneg {T : Type} [DecidableEq T] (u : T → ℝ) (e : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hsupp : ∀ i, u i = 0 ∨ e ≤ u i) (i k : T) :
    0 ≤ u i * (u k - (if k = i then e else 0)) := by
  by_cases hk : k = i
  · have h1 : u k - (if k = i then e else 0) = u i - e := by
      rw [if_pos hk, hk]
    rw [h1]
    refine Or.elim (hsupp i) (fun h0 => ?_) (fun h2 => ?_)
    · have h3 : u i * (u i - e) = 0 := by
        rw [h0, zero_mul]
      exact le_of_eq h3.symm
    · exact mul_nonneg (hu i) (by linarith)
  · rw [if_neg hk, sub_zero]
    exact mul_nonneg (hu i) (hu k)

/-- Success of the perturbed pair lottery in one state. -/
private theorem na_state {T H A : Type} [Fintype T] [DecidableEq T] (acc : H → A → Bool)
    (h : H) (u b : T → ℝ) (ask : T → H → Bool) (free : T → A) (decode : T → Bool → A)
    (e c m U V : ℝ) (hu : ∑ k, u k = m)
    (hU : ∑ i, u i * (if acc h (free i) then (1 : ℝ) else 0) = U)
    (hV : ∑ i, b i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) = V) :
    ∑ a : Sum (T × T) T, dupWeight u b e c a *
        (if acc h (dupDecode free decode a (dupAsk acc free ask a h)) then (1 : ℝ) else 0)
      = (2 * m * U - U * U - e * U) + c * V := by
  have hl : ∀ i k : T, dupWeight u b e c (Sum.inl (i, k)) *
        (if acc h (dupDecode free decode (Sum.inl (i, k))
          (dupAsk acc free ask (Sum.inl (i, k)) h)) then (1 : ℝ) else 0)
      = u i * (u k - (if k = i then e else 0)) *
        ((if acc h (free i) then (1 : ℝ) else 0)
          + (1 - (if acc h (free i) then (1 : ℝ) else 0))
            * (if acc h (free k) then (1 : ℝ) else 0)) := by
    intro i k
    have hw1 : dupWeight u b e c (Sum.inl (i, k))
        = u i * (u k - (if k = i then e else 0)) := rfl
    have hd1 : dupDecode free decode (Sum.inl (i, k))
          (dupAsk acc free ask (Sum.inl (i, k)) h)
        = cond (acc h (free i)) (free i) (free k) := rfl
    rw [hw1, hd1, na_cover acc h (free i) (free k)]
  have h1 : ∑ i : T, ∑ k : T, dupWeight u b e c (Sum.inl (i, k)) *
        (if acc h (dupDecode free decode (Sum.inl (i, k))
          (dupAsk acc free ask (Sum.inl (i, k)) h)) then (1 : ℝ) else 0)
      = 2 * m * U - U * U - e * U := by
    have h3 := na_pair_value u (fun i => if acc h (free i) then (1 : ℝ) else 0) e m U hu
      (fun i => na_ind_idem (acc h (free i))) hU
    refine Eq.trans ?_ h3
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    exact hl i k
  have h2 : ∑ i : T, dupWeight u b e c (Sum.inr i) *
        (if acc h (dupDecode free decode (Sum.inr i)
          (dupAsk acc free ask (Sum.inr i) h)) then (1 : ℝ) else 0)
      = c * V := by
    rw [← hV, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hw2 : dupWeight u b e c (Sum.inr i) = b i * c := rfl
    have hd2 : dupDecode free decode (Sum.inr i) (dupAsk acc free ask (Sum.inr i) h)
        = decode i (ask i h) := rfl
    rw [hw2, hd2]
    linarith
  rw [na_split, h1, h2]

private theorem na_scalar (m U V t e : ℝ) (hc : 0 ≤ m / 2 - e) (ht : t ≤ U + V)
    (hl : m / 2 ≤ U) (hr : U ≤ m) :
    (m / 2 - e) * t + m * m / 2 ≤ (2 * m * U - U * U - e * U) + (m / 2 - e) * V := by
  have h1 := mul_nonneg hc (sub_nonneg.mpr ht)
  have h2 := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  linarith [h1, h2]

/-- Comparison of the perturbed pair lottery with the optimal full-purchase guarantee. -/
private theorem na_perturbed {T H A : Type} [Fintype T] [DecidableEq T]
    (acc : H → A → Bool) (y : ℝ) (hy : FullValue acc y) (u b : T → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, 0 ≤ b i) (ask : T → H → Bool) (free : T → A)
    (decode : T → Bool → A) (j e : ℝ) (hj1 : j < 1) (he : 2 * e ≤ 1 - j)
    (hsupp : ∀ i, u i = 0 ∨ e ≤ u i) (utotal : ∑ i, u i = 1 - j) (btotal : ∑ i, b i = j)
    (htarget : ∀ h, (1 + j) / 2
      ≤ (∑ i, u i * (if acc h (free i) then (1 : ℝ) else 0))
        + ∑ i, b i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)) :
    ((1 - j) / 2 - e) * ((1 + j) / 2) + (1 - j) * (1 - j) / 2
      ≤ y * ((1 - j) * (1 - j / 2) - e) := by
  have hc : 0 ≤ (1 - j) / 2 - e := by linarith
  have hsq : 0 < (1 - j) * (1 - j) := mul_pos (by linarith) (by linarith)
  have hpos : 0 < (1 - j) * (1 - j / 2) - e := by linarith [hsq, he]
  have hweight : ∀ a : Sum (T × T) T, 0 ≤ dupWeight u b e ((1 - j) / 2 - e) a := by
    intro a
    cases a with
    | inl z =>
      have h5 : 0 ≤ u z.1 * (u z.2 - (if z.2 = z.1 then e else 0)) :=
        na_weight_nonneg u e hu hsupp z.1 z.2
      exact h5
    | inr i =>
      have h5 : 0 ≤ b i * ((1 - j) / 2 - e) := mul_nonneg (hb i) hc
      exact h5
  have htotal : ∑ a : Sum (T × T) T, dupWeight u b e ((1 - j) / 2 - e) a
      = (1 - j) * (1 - j / 2) - e := by
    have h1 : ∑ i : T, ∑ k : T, dupWeight u b e ((1 - j) / 2 - e) (Sum.inl (i, k))
        = (1 - j) * ((1 - j) - e) := na_pair_total u e (1 - j) utotal
    have h2 : ∑ i : T, dupWeight u b e ((1 - j) / 2 - e) (Sum.inr i)
        = j * ((1 - j) / 2 - e) := by
      have h3 : ∑ i : T, b i * ((1 - j) / 2 - e) = (∑ i, b i) * ((1 - j) / 2 - e) := by
        rw [Finset.sum_mul]
      have h4 : ∑ i : T, dupWeight u b e ((1 - j) / 2 - e) (Sum.inr i)
          = ∑ i : T, b i * ((1 - j) / 2 - e) := rfl
      rw [h4, h3, btotal]
    rw [na_split, h1, h2]
    linarith
  have hstate : ∀ h : H,
      ((1 - j) / 2 - e) * ((1 + j) / 2) + (1 - j) * (1 - j) / 2
        ≤ ∑ a : Sum (T × T) T, dupWeight u b e ((1 - j) / 2 - e) a *
          (if acc h (dupDecode free decode a (dupAsk acc free ask a h))
            then (1 : ℝ) else 0) := by
    intro h
    refine Exists.elim (⟨_, rfl⟩ : ∃ U : ℝ,
      ∑ i, u i * (if acc h (free i) then (1 : ℝ) else 0) = U) (fun U hU => ?_)
    refine Exists.elim (⟨_, rfl⟩ : ∃ V : ℝ,
      ∑ i, b i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) = V) (fun V hV => ?_)
    have h1 := htarget h
    rw [hU, hV] at h1
    have h3 : ∑ i, u i * (if acc h (free i) then (1 : ℝ) else 0) ≤ ∑ i, u i :=
      na_le_total u (fun i => if acc h (free i) then (1 : ℝ) else 0) hu
        (fun i => na_ind_le_one (acc h (free i)))
    have h4 : ∑ i, b i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) ≤ ∑ i, b i :=
      na_le_total b (fun i => if acc h (decode i (ask i h)) then (1 : ℝ) else 0) hb
        (fun i => na_ind_le_one (acc h (decode i (ask i h))))
    rw [hU, utotal] at h3
    rw [hV, btotal] at h4
    have h5 : (1 - j) / 2 ≤ U := by linarith
    rw [na_state acc h u b ask free decode e ((1 - j) / 2 - e) (1 - j) U V utotal hU hV]
    exact na_scalar (1 - j) U V ((1 + j) / 2) e hc h1 h5 h3
  exact full_value_unnormalized acc y _ _ hy hpos (dupWeight u b e ((1 - j) / 2 - e))
    hweight htotal (dupAsk acc free ask) (dupFree free) (dupDecode free decode) hstate

private theorem na_fill_pos (r : ℝ) (hr : 0 ≤ r) :
    0 < (if r = 0 then (1 : ℝ) else r) := by
  by_cases h : r = 0
  · rw [if_pos h]
    exact zero_lt_one
  · rw [if_neg h]
    exact lt_of_le_of_ne hr (fun h0 => h h0.symm)

/-- A positive number below m / 2 and below every nonzero weight of a finite lottery. -/
private theorem na_floor {T : Type} [Fintype T] (u : T → ℝ) (hu : ∀ i, 0 ≤ u i) (m : ℝ)
    (hm : 0 < m) : ∃ e : ℝ, 0 < e ∧ 2 * e ≤ m ∧ ∀ i, u i = 0 ∨ e ≤ u i := by
  by_cases hT : Nonempty T
  · have hne : (Finset.univ : Finset T).Nonempty :=
      Nonempty.elim hT (fun a => ⟨a, Finset.mem_univ a⟩)
    refine Exists.elim (Finset.exists_min_image (Finset.univ : Finset T)
      (fun i => if u i = 0 then (1 : ℝ) else u i) hne) (fun i0 hi0 => ?_)
    have hmin := hi0.2
    have hpos : 0 < (if u i0 = 0 then (1 : ℝ) else u i0) := na_fill_pos (u i0) (hu i0)
    have hle : ∀ i, u i = 0 ∨ (if u i0 = 0 then (1 : ℝ) else u i0) ≤ u i := by
      intro i
      by_cases h : u i = 0
      · exact Or.inl h
      · have h1 : (if u i0 = 0 then (1 : ℝ) else u i0)
            ≤ (if u i = 0 then (1 : ℝ) else u i) := hmin i (Finset.mem_univ i)
        have h2 : (if u i = 0 then (1 : ℝ) else u i) = u i := if_neg h
        exact Or.inr (le_trans h1 (le_of_eq h2))
    refine Exists.elim (⟨_, hpos, hle⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, u i = 0 ∨ c ≤ u i)
      (fun c hcc => ?_)
    have hc0 := hcc.1
    have hc := hcc.2
    refine ⟨min c (m / 2), lt_min hc0 (by linarith), ?_, ?_⟩
    · have h2 := min_le_right c (m / 2)
      linarith
    · intro i
      refine Or.elim (hc i) (fun h => ?_) (fun h => ?_)
      · exact Or.inl h
      · exact Or.inr (le_trans (min_le_left c (m / 2)) h)
  · exact ⟨m / 2, by linarith, by linarith, fun i => absurd (Nonempty.intro i) hT⟩

/-- Surplus from repeated draws. If a policy of purchase rate j < 1 guarantees (1 + j) / 2,
then for some e > 0 a full-purchase lottery of mass (1 - j) (1 - j / 2) - e collects at
least ((1 - j) / 2 - e) (1 + j) / 2 + (1 - j) ^ 2 / 2 in every state, which bounds the
optimal full-purchase guarantee y from below. -/
theorem duplicate_surplus {H A : Type} (acc : H → A → Bool) (y j : ℝ) (hj1 : j < 1)
    (hy : FullValue acc y) (hj : JointRate acc ((1 + j) / 2) j) :
    ∃ e : ℝ, 0 < e ∧
      ((1 - j) / 2 - e) * ((1 + j) / 2) + (1 - j) * (1 - j) / 2
        ≤ y * ((1 - j) * (1 - j / 2) - e) := by
  refine na_joint_elim acc ((1 + j) / 2) j _ hj
    (fun T instT w buy ask free decode hw total htar hmass => ?_)
  have instD : DecidableEq T := fun a b => Classical.propDecidable (a = b)
  have hu : ∀ i, 0 ≤ (if buy i then (0 : ℝ) else w i) :=
    fun i => na_unpaid_nonneg (w i) (hw i) (buy i)
  have hb : ∀ i, 0 ≤ (if buy i then w i else 0) :=
    fun i => na_paid_nonneg (w i) (hw i) (buy i)
  have utotal : ∑ i, (if buy i then (0 : ℝ) else w i) = 1 - j :=
    na_unpaid_total w total buy j hmass
  have btotal : ∑ i, (if buy i then w i else 0) = j := hmass
  have hsplit : ∀ h, (1 + j) / 2
      ≤ (∑ i, (if buy i then (0 : ℝ) else w i) * (if acc h (free i) then (1 : ℝ) else 0))
        + ∑ i, (if buy i then w i else 0)
          * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) := by
    intro h
    have h1 := htar h
    rw [CalibrationDecision.split_success] at h1
    exact h1
  refine Exists.elim
    (na_floor (fun i => if buy i then (0 : ℝ) else w i) hu (1 - j) (by linarith))
    (fun e hee => ?_)
  have he0 := hee.1
  have he := hee.2.1
  have hsupp := hee.2.2
  exact ⟨e, he0, na_perturbed acc y hy (fun i => if buy i then (0 : ℝ) else w i)
    (fun i => if buy i then w i else 0) hu hb ask free decode j e hj1 he hsupp utotal btotal
    hsplit⟩

/-! ### Thinning one optimal lottery -/

private theorem na_full {I H A : Type} [Fintype I] (acc : H → A → Bool) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (buy : I → Bool) (ask : I → H → Bool)
    (free : I → A) (decode : I → Bool → A)
    (hmass : CalibrationDecision.mass w buy = 1) (h : H) :
    CalibrationDecision.success w buy ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h
      ≤ CalibrationDecision.success w (fun _ => true) ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h := by
  have h1 : CalibrationDecision.success w buy ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h
      = (∑ i, (if buy i then (0 : ℝ) else w i) * (if acc h (free i) then (1 : ℝ) else 0))
        + ∑ i, (if buy i then w i else 0)
          * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) :=
    CalibrationDecision.split_success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h
  have h2 : CalibrationDecision.success w (fun _ => true) ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h
      = ∑ i, w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) :=
    full_purchase_success w ask free decode (fun a => if acc h a then (1 : ℝ) else 0) h
  have h3 : ∑ i, (if buy i then w i else 0) = 1 := hmass
  have h4 : ∑ i, ((if buy i then (0 : ℝ) else w i) * (if acc h (free i) then (1 : ℝ) else 0)
        + (if buy i then w i else 0) * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0)
        + (if buy i then w i else 0))
      ≤ ∑ i, (w i * (if acc h (decode i (ask i h)) then (1 : ℝ) else 0) + w i) := by
    apply Finset.sum_le_sum
    intro i _
    exact na_split_atom (w i) (hw i) (buy i) _ _ (na_ind_le_one (acc h (free i)))
      (na_ind_nonneg (acc h (decode i (ask i h))))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h4
  rw [h1, h2]
  linarith

private theorem na_committed_intro {J H A : Type} [instJ : Fintype J] (acc : H → A → Bool)
    (y t q : ℝ) (v : J → ℝ) (buy : J → Bool) (ask : J → H → Bool) (free : J → A)
    (decode : J → Bool → A) (hv : ∀ k, 0 ≤ v k) (vtotal : ∑ k, v k = 1)
    (hs : ∀ k, buy k = true → 0 < v k → SupportedQuestion acc y (ask k))
    (ht : ∀ h, t ≤ CalibrationDecision.success v buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hq : CalibrationDecision.mass v buy = q) : CommittedRate acc y t q :=
  ⟨J, instJ, v, buy, ask, free, decode, hv, vtotal, hs, ht, hq⟩

private theorem na_singleton_mono {H A : Type} (acc : H → A → Bool) (x t : ℝ) (htx : t ≤ x)
    (hs : SingletonRate acc x) : SingletonRate acc t := by
  refine na_singleton_elim acc x _ hs (fun K instK m pick hm mtotal hpick => ?_)
  exact ⟨K, instK, m, pick, hm, mtotal, fun h => le_trans htx (hpick h)⟩

private theorem na_thin {H A : Type} (acc : H → A → Bool) (x y t q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hq : q * (y - x) = t - x) (hs : SingletonRate acc x)
    (hy : JointRate acc y 1) : CommittedRate acc y t q := by
  refine na_singleton_elim acc x _ hs (fun K instK m pick hm mtotal hpick => ?_)
  refine na_joint_elim acc y 1 _ hy
    (fun L instL n buy ask free decode hn ntotal hfull hmass => ?_)
  have hall : ∀ h, y ≤ CalibrationDecision.success n (fun _ => true) ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h :=
    fun h => le_trans (hfull h) (na_full acc n hn ntotal buy ask free decode hmass h)
  have hsup : ∀ k : Sum K L, mixBuy k = true → 0 < mixWeight q m n k →
      SupportedQuestion acc y (mixAsk ask k) := by
    intro k hb hk
    refine Exists.elim (mix_question_support q m n hn ask k hb hk) (fun l hl => ?_)
    exact ⟨L, instL, n, ask, free, decode, l, hn, ntotal, hall, hl.1, hl.2.symm⟩
  have htar : ∀ h, t ≤ CalibrationDecision.success (mixWeight q m n) mixBuy (mixAsk ask)
      (mixFree pick free) (mixDecode pick decode)
      (fun a => if acc h a then (1 : ℝ) else 0) h := by
    intro h
    have h1 := mix_success acc q hq0 hq1 m pick n ask free decode x y h (hpick h) (hall h)
    have h2 : (1 - q) * x + q * y = t := by linarith [hq]
    rw [h2] at h1
    exact h1
  exact na_committed_intro acc y t q (mixWeight q m n) mixBuy (mixAsk ask)
    (mixFree pick free) (mixDecode pick decode)
    (fun k => mixWeight_nonneg q hq0 hq1 m hm n hn k) (mixWeight_total q m mtotal n ntotal)
    hsup htar (mix_purchase_rate q m n ntotal)

private theorem na_append {H A : Type} (acc : H → A → Bool) (x y t j : ℝ) (hx1 : x ≤ 1)
    (hpos : 0 < 1 - j * x) (hs : SingletonRate acc x) (hy : FullValue acc y)
    (hj : JointRate acc t j) : (1 - x) * t + (1 - j) * x ≤ y * (1 - j * x) := by
  refine na_singleton_elim acc x _ hs (fun K instK m pick hm mtotal hpick => ?_)
  exact append_full_value acc m hm mtotal pick x y t j hx1 hpos hpick hy hj

/-- If no independent mixture purchases at a rate below j (2 - j), the target and the optimal
full-purchase guarantee are determined by j. -/
private theorem na_equality {H A : Type} (acc : H → A → Bool) (y t j : ℝ) (hj0 : 0 < j)
    (hj1 : j < 1) (hy : FullValue acc y) (hj : JointRate acc t j)
    (hmin : ∀ x q : ℝ, 0 ≤ q → q ≤ 1 → q * (y - x) = t - x → SingletonRate acc x →
      j * (2 - j) ≤ q) :
    t = (1 + j) / 2 ∧ (2 - j) * (y - 1 / 2) = 1 / 2 := by
  have hy1 : y ≤ 1 := full_value_le_one acc y hy
  have hty : t ≤ y := hy.2 t j hj
  refine Exists.elim
    (singleton_extraction acc t j (le_of_lt hj0) (le_of_lt hj1) (le_trans hty hy1) hj)
    (fun x hxx => ?_)
  have hs := hxx.1
  have h1 := hxx.2.1
  have h2 := hxx.2.2
  have hc0 : 0 < j * (2 - j) := mul_pos hj0 (by linarith)
  have hxt : x < t := by
    refine not_le.mp (fun hn => ?_)
    have hz : (0 : ℝ) * (y - t) = t - t := by linarith
    have h3 := hmin t 0 (le_refl 0) zero_le_one hz (na_singleton_mono acc x t hn hs)
    linarith
  have hyx : 0 < y - x := by linarith
  have hx0 : 0 < x := by
    refine not_le.mp (fun hn => ?_)
    have h3 := mul_nonneg (le_of_lt hj0) (neg_nonneg.mpr hn)
    linarith [h3, h1, hxt]
  have hx1 : x < 1 := by
    refine not_le.mp (fun hn => ?_)
    have h3 := mul_nonneg (le_of_lt hj0) (sub_nonneg.mpr hn)
    linarith [h3, h2, hxt]
  have hpos : 0 < 1 - j * x := by
    have h3 := mul_pos hj0 (sub_pos.mpr hx1)
    linarith [h3, hj1]
  have h4 := na_append acc x y t j (le_of_lt hx1) hpos hs hy hj
  have h5 : (1 - x) * ((t - x) + (1 - j) * x) ≤ (y - x) * (1 - j * x) := by
    linarith [h4]
  have h6 : t - x ≤ j * (2 - j) * (y - x) :=
    real_frontier_core j x (t - x) (y - x) (le_of_lt hj0) (le_of_lt hj1) (le_of_lt hx0) hx1
      h1 h2 h5
  refine Exists.elim (na_quot (t - x) (y - x) hyx) (fun q hq => ?_)
  have hq0 : 0 ≤ q := by
    refine not_lt.mp (fun hn => ?_)
    have h3 := mul_pos (neg_pos.mpr hn) hyx
    linarith [h3, hq, hxt]
  have hq1 : q ≤ 1 := by
    refine not_lt.mp (fun hn => ?_)
    have h3 := mul_pos (sub_pos.mpr hn) hyx
    linarith [h3, hq, hty]
  have h7 := hmin x q hq0 hq1 hq hs
  have h8 : j * (2 - j) * (y - x) ≤ t - x := by
    have h9 := mul_le_mul_of_nonneg_right h7 (le_of_lt hyx)
    linarith
  have h10 : t - x = j * (2 - j) * (y - x) := le_antisymm h6 h8
  have hE := real_frontier_eq j x (t - x) (y - x) hj0 hj1 hx0 hx1 h1 h2 h5 h10
  have hxh := hE.1
  have huj := hE.2
  rw [hxh] at huj h10
  refine ⟨?_, ?_⟩
  · linarith
  · have h11 : j * ((2 - j) * (y - 1 / 2)) = j * (1 / 2) := by
      linarith [huj, h10]
    exact mul_left_cancel₀ hj0.ne' h11

/-- Strict bound for independent mixtures. For 0 < j < 1, whenever the optimal full-purchase
guarantee y exists and some policy of purchase rate j guarantees t, there are a singleton
guarantee x and a rate q strictly below j (2 - j) with (1 - q) x + q y = t. -/
theorem mixture_rate_strict {H A : Type} (acc : H → A → Bool) (y t j : ℝ) (hj0 : 0 < j)
    (hj1 : j < 1) (hy : FullValue acc y) (hj : JointRate acc t j) :
    ∃ x q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q < j * (2 - j) ∧ q * (y - x) = t - x ∧
      SingletonRate acc x := by
  refine Classical.byContradiction (fun hno => ?_)
  have hmin : ∀ x q : ℝ, 0 ≤ q → q ≤ 1 → q * (y - x) = t - x → SingletonRate acc x →
      j * (2 - j) ≤ q := by
    intro x q hq0 hq1 hq hs
    refine not_lt.mp (fun hlt => ?_)
    exact hno ⟨x, q, hq0, hq1, hlt, hq, hs⟩
  have hE := na_equality acc y t j hj0 hj1 hy hj hmin
  have ht := hE.1
  have hyv := hE.2
  rw [ht] at hj
  refine Exists.elim (duplicate_surplus acc y j hj1 hy hj) (fun e hee => ?_)
  have he0 := hee.1
  have he := hee.2
  have hsq : 0 < (1 - j) * (1 - j) := mul_pos (by linarith) (by linarith)
  have hj2 : 0 ≤ 2 - j := by linarith
  have hgap : (1 + j) / 2 < y := by
    refine not_le.mp (fun hn => ?_)
    have h3 := mul_nonneg (sub_nonneg.mpr hn) hj2
    linarith [h3, hyv, hsq]
  have h4 := mul_pos he0 (sub_pos.mpr hgap)
  have h5 : y * ((1 - j) * (1 - j / 2) - e)
      = ((1 - j) / 2 - e) * ((1 + j) / 2) + (1 - j) * (1 - j) / 2
        - e * (y - (1 + j) / 2) := by
    have h6 : (1 - j) / 2 * ((2 - j) * (y - 1 / 2)) = (1 - j) / 2 * (1 / 2) := by
      rw [hyv]
    linarith [h6]
  rw [h5] at he
  linarith

/-- Strict universal bound. For 0 < j < 1, whenever the optimal full-purchase guarantee y
exists and some policy of purchase rate j guarantees t, a committed policy guarantees t at a
rate strictly below j (2 - j). -/
theorem committed_rate_strict {H A : Type} (acc : H → A → Bool) (y t j : ℝ) (hj0 : 0 < j)
    (hj1 : j < 1) (hy : FullValue acc y) (hj : JointRate acc t j) :
    ∃ q : ℝ, 0 ≤ q ∧ q < j * (2 - j) ∧ CommittedRate acc y t q := by
  refine Exists.elim (mixture_rate_strict acc y t j hj0 hj1 hy hj) (fun x hx => ?_)
  refine Exists.elim hx (fun q hq => ?_)
  exact ⟨q, hq.1, hq.2.2.1,
    na_thin acc x y t q hq.1 hq.2.1 hq.2.2.2.1 hq.2.2.2.2 hy.1⟩

/-- Nonattainment. On every finite instance with least joint rate 0 < j < 1, at every target,
the least refitted rate is strictly below j (2 - j). -/
theorem frontier_instance_lt (t j q0 : ℝ) (hj0 : 0 < j) (hj1 : j < 1)
    (h : FrontierInstance t j q0) : q0 < j * (2 - j) := by
  refine Exists.elim h (fun H h1 => Exists.elim h1 (fun instH h2 => Exists.elim h2 (fun A h3 =>
    Exists.elim h3 (fun instA h4 => Exists.elim h4 (fun acc h5 => Exists.elim h5 (fun y h6 =>
      ?_))))))
  refine Exists.elim (committed_rate_strict acc y t j hj0 hj1 h6.2.1 h6.2.2.1.1)
    (fun q hq => ?_)
  exact lt_of_le_of_lt (h6.2.2.2.2 q hq.2.2) hq.2.1

/-- For every rational j = a / b in [1/3, 1), j (2 - j) is the least upper bound of the
optimal refitted rates over finite instances with least joint rate j, and no instance at any
target attains it. -/
theorem sharp_refit_frontier_unattained (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 3 * a) (j : ℝ) (hj : j * b = a) :
    (∀ t q0 : ℝ, FrontierInstance t j q0 → q0 < j * (2 - j)) ∧
    (∀ c : ℝ, (∀ q0 : ℝ, FrontierInstance ((1 + j) / 2) j q0 → q0 ≤ c) →
      j * (2 - j) ≤ c) := by
  have ha1 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hab1 : (a : ℝ) < b := Nat.cast_lt.mpr hab
  have hb1 : (0 : ℝ) < b := lt_trans ha1 hab1
  have hj0 : 0 < j := by
    refine not_le.mp (fun hn => ?_)
    have h1 := mul_nonneg (neg_nonneg.mpr hn) (le_of_lt hb1)
    linarith [h1, hj, ha1]
  have hj1 : j < 1 := by
    refine not_le.mp (fun hn => ?_)
    have h1 := mul_nonneg (sub_nonneg.mpr hn) (le_of_lt hb1)
    linarith [h1, hj, hab1]
  exact ⟨fun t q0 h => frontier_instance_lt t j q0 hj0 hj1 h,
    (sharp_refit_frontier a b ha (le_of_lt hab) hb j hj).2⟩

/-- On (0, 1] the value j (2 - j) is an optimal refitted rate exactly at j = 1. -/
theorem frontier_attained_iff (j : ℝ) (hj0 : 0 < j) (hj1 : j ≤ 1) :
    Iff (∃ t : ℝ, FrontierInstance t j (j * (2 - j))) (j = 1) := by
  refine ⟨?_, ?_⟩
  · intro hex
    refine Exists.elim hex (fun t h => ?_)
    refine Or.elim (lt_or_eq_of_le hj1) (fun hlt => ?_) (fun heq => ?_)
    · exact absurd (frontier_instance_lt t j (j * (2 - j)) hj0 hlt h)
        (lt_irrefl (j * (2 - j)))
    · exact heq
  · intro heq
    have h1 : j * (2 - j) = 1 := by
      rw [heq]
      linarith
    refine ⟨1, ?_⟩
    rw [h1, heq]
    exact endpoint_frontier_instance

/-! ## Refitting a single full-purchase lottery, and the standalone mixture

CommittedRate may redistribute mass over the questions of all optimal lotteries. RefitRate
keeps one full-purchase lottery and its question law, thins its purchases and replaces both
decoders. StandaloneRate mixes a singleton lottery independently with a full-purchase rule.
The feasible sets are nested: standalone, single-lottery refit, committed. -/

/-- The number q is the purchase rate of a refit of one full-purchase lottery. An atom i
carries a question ask i, the original decoder full i, the purchase decision buy i, the
unpaid action free i and the replacement decoder decode i. The original policy guarantees y
under full purchase. The refitted policy guarantees t. -/
noncomputable def RefitRate {H A : Type} (acc : H → A → Bool) (y t q : ℝ) : Prop :=
  ∃ I : Type, ∃ instI : Fintype I, ∃ w : I → ℝ, ∃ ask : I → H → Bool,
    ∃ full : I → Bool → A, ∃ buy : I → Bool, ∃ free : I → A, ∃ decode : I → Bool → A,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ h, y ≤ CalibrationDecision.success w (fun _ => true) ask free full
        (fun a => if acc h a then (1 : ℝ) else 0) h) ∧
      (∀ h, t ≤ CalibrationDecision.success w buy ask free decode
        (fun a => if acc h a then (1 : ℝ) else 0) h) ∧
      CalibrationDecision.mass w buy = q

/-- The number q is a rate at which independent mixing of a singleton lottery with guarantee
x and a full-purchase rule with guarantee y certifies the target t. -/
noncomputable def StandaloneRate {H A : Type} (acc : H → A → Bool) (y t q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ ∃ x : ℝ, SingletonRate acc x ∧ t ≤ (1 - q) * x + q * y

/-- Refitting one lottery is a special case of the committed comparator. -/
theorem refit_to_committed {H A : Type} (acc : H → A → Bool) (y t q : ℝ)
    (h : RefitRate acc y t q) : CommittedRate acc y t q := by
  refine Exists.elim h (fun I h1 => Exists.elim h1 (fun instI h2 => Exists.elim h2 (fun w h3 =>
    Exists.elim h3 (fun ask h4 => Exists.elim h4 (fun full h5 => Exists.elim h5 (fun buy h6 =>
      Exists.elim h6 (fun free h7 => Exists.elim h7 (fun decode h8 => ?_))))))))
  have hw := h8.1
  have total := h8.2.1
  have hfull := h8.2.2.1
  have hsup : ∀ k, buy k = true → 0 < w k → SupportedQuestion acc y (ask k) := by
    intro k _ hk
    exact ⟨I, instI, w, ask, free, full, k, hw, total, hfull, hk, rfl⟩
  exact na_committed_intro acc y t q w buy ask free decode hw total hsup h8.2.2.2.1
    h8.2.2.2.2

/-! ### Independent thinning of one lottery

An unpaid atom is a pair of a singleton atom and a full-purchase atom. A paid atom is a
full-purchase atom. The question law is that of the original lottery in both branches. -/

noncomputable def thinWeight {K L : Type} (q : ℝ) (m : K → ℝ) (n : L → ℝ) :
    Sum (K × L) L → ℝ :=
  Sum.elim (fun z : K × L => (1 - q) * (m z.1 * n z.2)) (fun l : L => q * n l)

noncomputable def thinBuy {K L : Type} : Sum (K × L) L → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

noncomputable def thinAsk {K L H : Type} (ask : L → H → Bool) :
    Sum (K × L) L → H → Bool :=
  Sum.elim (fun z : K × L => ask z.2) ask

noncomputable def thinFree {K L A : Type} (pick : K → A) (free : L → A) :
    Sum (K × L) L → A :=
  Sum.elim (fun z : K × L => pick z.1) free

noncomputable def thinDecode {K L A : Type} (decode : L → Bool → A) :
    Sum (K × L) L → Bool → A :=
  Sum.elim (fun z : K × L => decode z.2) decode

private theorem rt_const {K : Type} [Fintype K] (m : K → ℝ) (mtotal : ∑ k, m k = 1)
    (V : ℝ) : ∑ k, m k * V = V := by
  have h1 : ∑ k, m k * V = (∑ k, m k) * V := by
    rw [Finset.sum_mul]
  rw [h1, mtotal, one_mul]

private theorem rt_fst {K L : Type} [Fintype K] [Fintype L] (c : ℝ) (m P : K → ℝ)
    (n : L → ℝ) (ntotal : ∑ l, n l = 1) :
    ∑ k, ∑ l, c * (m k * n l) * P k = c * (∑ k, m k * P k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h1 : ∑ l, c * (m k * n l) * P k = (c * (m k * P k)) * (∑ l, n l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    linarith
  rw [h1, ntotal, mul_one]

private theorem rt_snd {K L : Type} [Fintype K] [Fintype L] (c : ℝ) (m : K → ℝ)
    (mtotal : ∑ k, m k = 1) (n S : L → ℝ) :
    ∑ k, ∑ l, c * (m k * n l) * S l = c * (∑ l, n l * S l) := by
  have h1 : ∀ k, ∑ l, c * (m k * n l) * S l = m k * (c * (∑ l, n l * S l)) := by
    intro k
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    linarith
  have h2 : ∑ k, ∑ l, c * (m k * n l) * S l = ∑ k, m k * (c * (∑ l, n l * S l)) := by
    apply Finset.sum_congr rfl
    intro k _
    exact h1 k
  exact Eq.trans h2 (rt_const m mtotal (c * (∑ l, n l * S l)))

private theorem rt_split {K L : Type} [Fintype K] [Fintype L] (G : Sum (K × L) L → ℝ) :
    ∑ a : Sum (K × L) L, G a
      = (∑ k : K, ∑ l : L, G (Sum.inl (k, l))) + ∑ l : L, G (Sum.inr l) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]

private theorem rt_sum {K L : Type} [Fintype K] [Fintype L] (q : ℝ) (m : K → ℝ) (n : L → ℝ)
    (G : Sum (K × L) L → ℝ) (U : K → L → ℝ) (S : L → ℝ) (V : ℝ)
    (hl : ∀ k l, G (Sum.inl (k, l)) = (1 - q) * (m k * n l) * U k l)
    (hr : ∀ l, G (Sum.inr l) = q * n l * S l)
    (hV : ∑ k, ∑ l, (1 - q) * (m k * n l) * U k l = V) :
    ∑ a : Sum (K × L) L, G a = V + q * (∑ l, n l * S l) := by
  have h1 : ∑ k : K, ∑ l : L, G (Sum.inl (k, l)) = V := by
    refine Eq.trans ?_ hV
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    exact hl k l
  have h2 : ∑ l : L, G (Sum.inr l) = q * (∑ l, n l * S l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact Eq.trans (hr l) (mul_assoc q (n l) (S l))
  rw [rt_split G, h1, h2]

private theorem rt_full_sum {K L : Type} [Fintype K] [Fintype L] (q : ℝ) (m : K → ℝ)
    (mtotal : ∑ k, m k = 1) (n S : L → ℝ) (G : Sum (K × L) L → ℝ)
    (hl : ∀ k l, G (Sum.inl (k, l)) = (1 - q) * (m k * n l) * S l)
    (hr : ∀ l, G (Sum.inr l) = q * n l * S l) :
    ∑ a : Sum (K × L) L, G a = ∑ l, n l * S l := by
  have h : ∑ a : Sum (K × L) L, G a
      = (1 - q) * (∑ l, n l * S l) + q * (∑ l, n l * S l) :=
    rt_sum q m n G (fun _ l => S l) S ((1 - q) * (∑ l, n l * S l)) hl hr
      (rt_snd (1 - q) m mtotal n S)
  rw [h]
  linarith

private theorem rt_refit_sum {K L : Type} [Fintype K] [Fintype L] (q : ℝ) (m : K → ℝ)
    (n : L → ℝ) (ntotal : ∑ l, n l = 1) (P : K → ℝ) (S : L → ℝ)
    (G : Sum (K × L) L → ℝ)
    (hl : ∀ k l, G (Sum.inl (k, l)) = (1 - q) * (m k * n l) * P k)
    (hr : ∀ l, G (Sum.inr l) = q * n l * S l) :
    ∑ a : Sum (K × L) L, G a = (1 - q) * (∑ k, m k * P k) + q * (∑ l, n l * S l) :=
  rt_sum q m n G (fun k _ => P k) S ((1 - q) * (∑ k, m k * P k)) hl hr
    (rt_fst (1 - q) m P n ntotal)

private theorem rt_sel_false (b : Bool) (c : ℝ) (hb : b = false) :
    (if b then c else 0) = 0 := by
  simp [hb]

private theorem rt_sel_true (b : Bool) (c : ℝ) (hb : b = true) :
    (if b then c else 0) = c := by
  simp [hb]

private theorem rt_action_free {I H A : Type} (buy : I → Bool) (ask : I → H → Bool)
    (free : I → A) (decode : I → Bool → A) (i : I) (h : H) (hb : buy i = false) :
    CalibrationDecision.action buy ask free decode i h = free i := by
  simp [CalibrationDecision.action, hb]

private theorem rt_action_paid {I H A : Type} (buy : I → Bool) (ask : I → H → Bool)
    (free : I → A) (decode : I → Bool → A) (i : I) (h : H) (hb : buy i = true) :
    CalibrationDecision.action buy ask free decode i h = decode i (ask i h) := by
  simp [CalibrationDecision.action, hb]

private theorem rt_total {K L : Type} [Fintype K] [Fintype L] (q : ℝ) (m : K → ℝ)
    (mtotal : ∑ k, m k = 1) (n : L → ℝ) (ntotal : ∑ l, n l = 1) :
    ∑ a : Sum (K × L) L, thinWeight q m n a = 1 := by
  have h1 : ∑ a : Sum (K × L) L, thinWeight q m n a = ∑ l, n l * (1 : ℝ) :=
    rt_full_sum q m mtotal n (fun _ => (1 : ℝ)) (thinWeight q m n)
      (fun k l => (mul_one ((1 - q) * (m k * n l))).symm) (fun l => (mul_one (q * n l)).symm)
  exact Eq.trans h1 (rt_const n ntotal 1)

private theorem rt_mass {K L : Type} [Fintype K] [Fintype L] (q : ℝ) (m : K → ℝ)
    (mtotal : ∑ k, m k = 1) (n : L → ℝ) (ntotal : ∑ l, n l = 1) :
    CalibrationDecision.mass (thinWeight q m n) thinBuy = q := by
  have hl : ∀ (k : K) (l : L), (if thinBuy (Sum.inl (k, l) : Sum (K × L) L) then
      thinWeight q m n (Sum.inl (k, l)) else 0) = (1 - q) * (m k * n l) * (0 : ℝ) :=
    fun k l => Eq.trans
      (rt_sel_false (thinBuy (Sum.inl (k, l) : Sum (K × L) L))
        (thinWeight q m n (Sum.inl (k, l))) rfl)
      (mul_zero ((1 - q) * (m k * n l))).symm
  have hr : ∀ l : L, (if thinBuy (Sum.inr l : Sum (K × L) L) then
      thinWeight q m n (Sum.inr l) else 0) = q * n l * (1 : ℝ) :=
    fun l => Eq.trans
      (rt_sel_true (thinBuy (Sum.inr l : Sum (K × L) L))
        (thinWeight q m n (Sum.inr l)) rfl)
      (mul_one (q * n l)).symm
  have h1 : CalibrationDecision.mass (thinWeight q m n) thinBuy
      = (1 - q) * (∑ k, m k * (0 : ℝ)) + q * (∑ l, n l * (1 : ℝ)) :=
    rt_refit_sum q m n ntotal (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      (fun a : Sum (K × L) L => if thinBuy a then thinWeight q m n a else 0) hl hr
  rw [h1, rt_const m mtotal 0, rt_const n ntotal 1]
  linarith

/-- Under full purchase with the original decoder the thinned lottery has the success of the
original lottery in every state. -/
private theorem rt_full {K L H A : Type} [Fintype K] [Fintype L] (acc : H → A → Bool) (h : H)
    (q : ℝ) (m : K → ℝ) (mtotal : ∑ k, m k = 1) (pick : K → A) (n : L → ℝ)
    (ask : L → H → Bool) (free : L → A) (decode : L → Bool → A) :
    CalibrationDecision.success (thinWeight q m n) (fun _ => true) (thinAsk ask)
        (thinFree pick free) (thinDecode decode) (fun a => if acc h a then (1 : ℝ) else 0) h
      = ∑ l, n l * (if acc h (decode l (ask l h)) then (1 : ℝ) else 0) := by
  have h2 : ∑ a : Sum (K × L) L, thinWeight q m n a *
        (if acc h (thinDecode decode a (thinAsk ask a h)) then (1 : ℝ) else 0)
      = ∑ l, n l * (if acc h (decode l (ask l h)) then (1 : ℝ) else 0) :=
    rt_full_sum q m mtotal n (fun l => if acc h (decode l (ask l h)) then (1 : ℝ) else 0)
      (fun a : Sum (K × L) L => thinWeight q m n a *
        (if acc h (thinDecode decode a (thinAsk ask a h)) then (1 : ℝ) else 0))
      (fun _ _ => rfl) (fun _ => rfl)
  exact Eq.trans (full_purchase_success (thinWeight q m n) (thinAsk ask) (thinFree pick free)
    (thinDecode decode) (fun a => if acc h a then (1 : ℝ) else 0) h) h2

/-- Success of the thinned policy in one state. -/
private theorem rt_refit {K L H A : Type} [Fintype K] [Fintype L] (acc : H → A → Bool)
    (h : H) (q : ℝ) (m : K → ℝ) (pick : K → A) (n : L → ℝ) (ntotal : ∑ l, n l = 1)
    (ask : L → H → Bool) (free : L → A) (decode : L → Bool → A) :
    CalibrationDecision.success (thinWeight q m n) thinBuy (thinAsk ask)
        (thinFree pick free) (thinDecode decode) (fun a => if acc h a then (1 : ℝ) else 0) h
      = (1 - q) * (∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0))
        + q * (∑ l, n l * (if acc h (decode l (ask l h)) then (1 : ℝ) else 0)) := by
  have hl : ∀ (k : K) (l : L), thinWeight q m n (Sum.inl (k, l)) *
        (if acc h (CalibrationDecision.action thinBuy (thinAsk ask) (thinFree pick free)
          (thinDecode decode) (Sum.inl (k, l)) h) then (1 : ℝ) else 0)
      = (1 - q) * (m k * n l) * (if acc h (pick k) then (1 : ℝ) else 0) := by
    intro k l
    have ha : CalibrationDecision.action thinBuy (thinAsk ask) (thinFree pick free)
        (thinDecode decode) (Sum.inl (k, l)) h = pick k :=
      rt_action_free thinBuy (thinAsk ask) (thinFree pick free) (thinDecode decode)
        (Sum.inl (k, l)) h rfl
    have hw : thinWeight q m n (Sum.inl (k, l)) = (1 - q) * (m k * n l) := rfl
    rw [ha, hw]
  have hr : ∀ l : L, thinWeight q m n (Sum.inr l) *
        (if acc h (CalibrationDecision.action thinBuy (thinAsk ask) (thinFree pick free)
          (thinDecode decode) (Sum.inr l) h) then (1 : ℝ) else 0)
      = q * n l * (if acc h (decode l (ask l h)) then (1 : ℝ) else 0) := by
    intro l
    have ha : CalibrationDecision.action thinBuy (thinAsk ask) (thinFree pick free)
        (thinDecode decode) (Sum.inr l) h = decode l (ask l h) :=
      rt_action_paid thinBuy (thinAsk ask) (thinFree pick free) (thinDecode decode)
        (Sum.inr l) h rfl
    have hw : thinWeight q m n (Sum.inr l) = q * n l := rfl
    rw [ha, hw]
  exact rt_refit_sum q m n ntotal (fun k => if acc h (pick k) then (1 : ℝ) else 0)
    (fun l => if acc h (decode l (ask l h)) then (1 : ℝ) else 0)
    (fun a : Sum (K × L) L => thinWeight q m n a *
      (if acc h (CalibrationDecision.action thinBuy (thinAsk ask) (thinFree pick free)
        (thinDecode decode) a h) then (1 : ℝ) else 0)) hl hr

private theorem rt_refit_intro {I H A : Type} [instI : Fintype I] (acc : H → A → Bool)
    (y t q : ℝ) (w : I → ℝ) (ask : I → H → Bool) (full : I → Bool → A) (buy : I → Bool)
    (free : I → A) (decode : I → Bool → A) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (hfull : ∀ h, y ≤ CalibrationDecision.success w (fun _ => true) ask free full
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (htar : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hq : CalibrationDecision.mass w buy = q) : RefitRate acc y t q :=
  ⟨I, instI, w, ask, full, buy, free, decode, hw, total, hfull, htar, hq⟩

/-- Every standalone mixture is realized by independent thinning of one full-purchase
lottery that guarantees y. -/
theorem standalone_to_refit {H A : Type} (acc : H → A → Bool) (y t q : ℝ)
    (hy : JointRate acc y 1) (hst : StandaloneRate acc y t q) : RefitRate acc y t q := by
  have hq0 := hst.1
  have hq1 := hst.2.1
  refine Exists.elim hst.2.2 (fun x hx => ?_)
  have ht := hx.2
  refine na_singleton_elim acc x _ hx.1 (fun K instK m pick hm mtotal hpick => ?_)
  refine na_joint_elim acc y 1 _ hy
    (fun L instL n buy ask free decode hn ntotal hfull hmass => ?_)
  have hall : ∀ s : H,
      y ≤ ∑ l, n l * (if acc s (decode l (ask l s)) then (1 : ℝ) else 0) := by
    intro s
    have h1 := le_trans (hfull s) (na_full acc n hn ntotal buy ask free decode hmass s)
    exact le_trans h1 (le_of_eq (full_purchase_success n ask free decode
      (fun a => if acc s a then (1 : ℝ) else 0) s))
  have hweight : ∀ a : Sum (K × L) L, 0 ≤ thinWeight q m n a := by
    intro a
    cases a with
    | inl z =>
      have h5 : 0 ≤ (1 - q) * (m z.1 * n z.2) :=
        mul_nonneg (sub_nonneg.mpr hq1) (mul_nonneg (hm z.1) (hn z.2))
      exact h5
    | inr l =>
      have h5 : 0 ≤ q * n l := mul_nonneg hq0 (hn l)
      exact h5
  have hF : ∀ s : H, y ≤ CalibrationDecision.success (thinWeight q m n) (fun _ => true)
      (thinAsk ask) (thinFree pick free) (thinDecode decode)
      (fun a => if acc s a then (1 : ℝ) else 0) s := by
    intro s
    exact le_trans (hall s)
      (le_of_eq (rt_full acc s q m mtotal pick n ask free decode).symm)
  have hT : ∀ s : H, t ≤ CalibrationDecision.success (thinWeight q m n) thinBuy
      (thinAsk ask) (thinFree pick free) (thinDecode decode)
      (fun a => if acc s a then (1 : ℝ) else 0) s := by
    intro s
    refine le_trans ?_ (le_of_eq (rt_refit acc s q m pick n ntotal ask free decode).symm)
    have h1 := mul_le_mul_of_nonneg_left (hpick s) (sub_nonneg.mpr hq1)
    have h2 := mul_le_mul_of_nonneg_left (hall s) hq0
    linarith [ht, h1, h2]
  exact rt_refit_intro acc y t q (thinWeight q m n) (thinAsk ask) (thinDecode decode) thinBuy
    (thinFree pick free) (thinDecode decode) hweight (rt_total q m mtotal n ntotal) hF hT
    (rt_mass q m mtotal n ntotal)

/-- Strict universal bound for the standalone comparator. -/
theorem standalone_rate_strict {H A : Type} (acc : H → A → Bool) (y t j : ℝ) (hj0 : 0 < j)
    (hj1 : j < 1) (hy : FullValue acc y) (hj : JointRate acc t j) :
    ∃ q : ℝ, 0 ≤ q ∧ q < j * (2 - j) ∧ StandaloneRate acc y t q := by
  refine Exists.elim (mixture_rate_strict acc y t j hj0 hj1 hy hj) (fun x hx => ?_)
  refine Exists.elim hx (fun q hq => ?_)
  have h1 := hq.2.2.2.1
  have hst : StandaloneRate acc y t q :=
    ⟨hq.1, hq.2.1, x, hq.2.2.2.2, by linarith [h1]⟩
  exact ⟨q, hq.1, hq.2.2.1, hst⟩

/-- Strict universal bound for refits of a single optimal lottery. -/
theorem refit_rate_strict {H A : Type} (acc : H → A → Bool) (y t j : ℝ) (hj0 : 0 < j)
    (hj1 : j < 1) (hy : FullValue acc y) (hj : JointRate acc t j) :
    ∃ q : ℝ, 0 ≤ q ∧ q < j * (2 - j) ∧ RefitRate acc y t q := by
  refine Exists.elim (standalone_rate_strict acc y t j hj0 hj1 hy hj) (fun q hq => ?_)
  exact ⟨q, hq.1, hq.2.1, standalone_to_refit acc y t q hy.1 hq.2.2⟩

/-- The least standalone rate. If x is the optimal singleton guarantee and x ≤ t ≤ y with
x < y, the least standalone rate is (t - x) / (y - x), stated without division. -/
theorem standalone_value {H A : Type} (acc : H → A → Bool) (x y t q0 : ℝ)
    (hs : SingletonRate acc x) (hmax : ∀ z : ℝ, SingletonRate acc z → z ≤ x)
    (hxy : x < y) (hxt : x ≤ t) (hty : t ≤ y) (hq : q0 * (y - x) = t - x) :
    StandaloneRate acc y t q0 ∧ ∀ q : ℝ, StandaloneRate acc y t q → q0 ≤ q := by
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hq0 : 0 ≤ q0 := by
    refine not_lt.mp (fun hn => ?_)
    have h3 := mul_pos (neg_pos.mpr hn) hyx
    linarith [h3, hq, hxt]
  have hq1 : q0 ≤ 1 := by
    refine not_lt.mp (fun hn => ?_)
    have h3 := mul_pos (sub_pos.mpr hn) hyx
    linarith [h3, hq, hty]
  have hst : StandaloneRate acc y t q0 := ⟨hq0, hq1, x, hs, by linarith [hq]⟩
  refine ⟨hst, ?_⟩
  intro q h
  refine Exists.elim h.2.2 (fun z hz => ?_)
  refine not_lt.mp (fun hn => ?_)
  have h1 := mul_le_mul_of_nonneg_left (hmax z hz.1) (sub_nonneg.mpr h.2.1)
  have h2 := mul_pos (sub_pos.mpr hn) hyx
  have h3 := hz.2
  linarith [h1, h2, h3, hq]

/-! ### Instances on which all three comparators have the same optimum -/

/-- A finite instance with least joint rate j at target t on which q0 is a standalone rate
and no committed policy has a smaller rate. Since the comparators are nested, q0 is the
least rate of each of them on this one instance. -/
noncomputable def CommonInstance (t j q0 : ℝ) : Prop :=
  ∃ H : Type, ∃ instH : Fintype H, ∃ A : Type, ∃ instA : Fintype A,
    ∃ acc : H → A → Bool, ∃ y : ℝ, t ≤ y ∧ FullValue acc y ∧
      (JointRate acc t j ∧ ∀ q : ℝ, JointRate acc t q → j ≤ q) ∧
      StandaloneRate acc y t q0 ∧ ∀ q : ℝ, CommittedRate acc y t q → q0 ≤ q

/-- A finite instance with least joint rate j at target t and least rate q0 for the
comparator R. The choice R = CommittedRate gives FrontierInstance. -/
noncomputable def ComparatorInstance
    (R : ∀ (H A : Type), (H → A → Bool) → ℝ → ℝ → ℝ → Prop) (t j q0 : ℝ) : Prop :=
  ∃ H : Type, ∃ instH : Fintype H, ∃ A : Type, ∃ instA : Fintype A,
    ∃ acc : H → A → Bool, ∃ y : ℝ, t ≤ y ∧ FullValue acc y ∧
      (JointRate acc t j ∧ ∀ q : ℝ, JointRate acc t q → j ≤ q) ∧
      R H A acc y t q0 ∧ ∀ q : ℝ, R H A acc y t q → q0 ≤ q

/-- Nonattainment for every comparator that admits the standalone mixtures. -/
theorem comparator_instance_lt (R : ∀ (H A : Type), (H → A → Bool) → ℝ → ℝ → ℝ → Prop)
    (hlow : ∀ (H A : Type) (acc : H → A → Bool) (y t q : ℝ), JointRate acc y 1 →
      StandaloneRate acc y t q → R H A acc y t q)
    (t j q0 : ℝ) (hj0 : 0 < j) (hj1 : j < 1) (h : ComparatorInstance R t j q0) :
    q0 < j * (2 - j) := by
  refine Exists.elim h (fun H h1 => Exists.elim h1 (fun instH h2 => Exists.elim h2 (fun A h3 =>
    Exists.elim h3 (fun instA h4 => Exists.elim h4 (fun acc h5 => Exists.elim h5 (fun y h6 =>
      ?_))))))
  refine Exists.elim (standalone_rate_strict acc y t j hj0 hj1 h6.2.1 h6.2.2.1.1)
    (fun q hq => ?_)
  exact lt_of_le_of_lt (h6.2.2.2.2 q (hlow H A acc y t q h6.2.1.1 hq.2.2)) hq.2.1

/-- On a common instance, q0 is the least rate of every comparator between the standalone
and the committed one. -/
theorem common_to_comparator (R : ∀ (H A : Type), (H → A → Bool) → ℝ → ℝ → ℝ → Prop)
    (hlow : ∀ (H A : Type) (acc : H → A → Bool) (y t q : ℝ), JointRate acc y 1 →
      StandaloneRate acc y t q → R H A acc y t q)
    (hhigh : ∀ (H A : Type) (acc : H → A → Bool) (y t q : ℝ), JointRate acc y 1 →
      R H A acc y t q → CommittedRate acc y t q)
    (t j q0 : ℝ) (h : CommonInstance t j q0) : ComparatorInstance R t j q0 := by
  refine Exists.elim h (fun H h1 => Exists.elim h1 (fun instH h2 => Exists.elim h2 (fun A h3 =>
    Exists.elim h3 (fun instA h4 => Exists.elim h4 (fun acc h5 => Exists.elim h5 (fun y h6 =>
      ?_))))))
  have hfull : JointRate acc y 1 := h6.2.1.1
  exact ⟨H, instH, A, instA, acc, y, h6.1, h6.2.1, h6.2.2.1,
    hlow H A acc y t q0 hfull h6.2.2.2.1,
    fun q hq => h6.2.2.2.2 q (hhigh H A acc y t q hfull hq)⟩

/-! ### The witness family -/

private theorem rt_or (s b : Bool) : hit b ≤ (if (s || b) then (1 : ℝ) else 0) := by
  by_cases hb : b = true
  · have h1 : (if (s || b) then (1 : ℝ) else 0) = 1 := if_pos (by simp [hb])
    rw [h1]
    exact na_ind_le_one b
  · have h1 : hit b = 0 := if_neg hb
    rw [h1]
    exact na_ind_nonneg (s || b)

/-- Uniform sampling of X actions guarantees 1/2 on the factored instance. -/
private theorem rt_singleton {Cx Cy Cz I J Q : Type} [Fintype Cx] [instI : Fintype I]
    (μ : Cx → ℝ) (ν : I → ℝ) (f : Cx → I → Bool) (gd : Cy → J → Bool) (oc : Cz → Q → Bool)
    (hx : BalancedDesign μ ν f (1 / 2)) : SingletonRate (factoredAcc f gd oc) (1 / 2) := by
  have hcov : ∀ h : (Cx × (Cy × Cz)) × (Bool × (Bool × Bool)),
      (1 / 2 : ℝ) ≤ ∑ i, ν i *
        (if factoredAcc f gd oc h (Sum.inl i) then (1 : ℝ) else 0) := by
    intro h
    have h1 : ∑ i, ν i * hit (f h.1.1 i) = 1 / 2 := hx.2.2.2.2.1 h.1.1
    refine le_trans (le_of_eq h1.symm) ?_
    apply Finset.sum_le_sum
    intro i _
    have h2 : hit (f h.1.1 i)
        ≤ (if factoredAcc f gd oc h (Sum.inl i) then (1 : ℝ) else 0) :=
      rt_or h.2.1 (f h.1.1 i)
    exact mul_le_mul_of_nonneg_left h2 (hx.2.2.1 i)
  exact ⟨I, instI, ν, fun i => Sum.inl i, hx.2.2.1, hx.2.2.2.1, hcov⟩

private theorem rt_common_intro {H A : Type} [instH : Fintype H] [instA : Fintype A]
    (acc : H → A → Bool) (y j q0 : ℝ) (hty : (1 + j) / 2 ≤ y) (hy : FullValue acc y)
    (hjr : JointRate acc ((1 + j) / 2) j ∧
      ∀ q : ℝ, JointRate acc ((1 + j) / 2) q → j ≤ q)
    (hs : SingletonRate acc (1 / 2)) (hq : q0 * (y - 1 / 2) = (1 + j) / 2 - 1 / 2)
    (hC : CommittedRate acc y ((1 + j) / 2) q0)
    (hmin : ∀ q : ℝ, CommittedRate acc y ((1 + j) / 2) q → q0 ≤ q) :
    CommonInstance ((1 + j) / 2) j q0 := by
  have hu := joint_rate_unit acc ((1 + j) / 2) q0
    (committed_to_joint acc y ((1 + j) / 2) q0 hC)
  have hst : StandaloneRate acc y ((1 + j) / 2) q0 :=
    ⟨hu.1, hu.2, 1 / 2, hs, by linarith [hq]⟩
  exact ⟨H, instH, A, instA, acc, y, hty, hy, hjr, hst, hmin⟩

private theorem rt_design (L M : ℕ) (hLM : 0 < L + M) (d : ℝ)
    (hd : d * ((L : ℝ) + M) = L) (P : Prop)
    (k : ∀ (C : Type) (instC : Fintype C) (I : Type) (instI : Fintype I) (m : C → ℝ)
      (n : I → ℝ) (f : C → I → Bool), BalancedDesign m n f d →
      (∀ i i1 : I, i ≠ i1 → (∑ c, m c * hit (f c i || f c i1)) * ((L : ℝ) + M - 1)
        = d * ((2 - d) * ((L : ℝ) + M) - 1)) → P) : P := by
  refine Exists.elim (balanced_design L M hLM d hd) (fun C h1 => Exists.elim h1
    (fun instC h2 => Exists.elim h2 (fun m h3 => Exists.elim h3 (fun n h4 =>
      Exists.elim h4 (fun f h5 => ?_)))))
  exact k C instC (Sum (Fin L) (Fin M)) inferInstance m n f h5.1 h5.2

private theorem rt_half (z : ℝ) : 1 / 2 * (z + z) = z := by
  linarith

private theorem rt_pair_scalar (β Q δ z : ℝ) (hQ : 0 < 2 * Q + 1) (hz : z = Q + 1)
    (hδ : δ * (2 * (2 * Q + 1)) = Q)
    (h : β * (z + z - 1) = 1 / 2 * ((2 - 1 / 2) * (z + z) - 1)) : β ≤ 1 - δ := by
  rw [hz] at h
  refine not_lt.mp (fun hn => ?_)
  have h1 := mul_pos (sub_pos.mpr hn) hQ
  linarith [h1, h, hδ]

private theorem rt_y_scalar (a b L M j c : ℝ) (hj : j * b = a) (hL : a + a + a = b + L)
    (hM : b = a + M) (hc : 2 * (j * c) = 3 * j - 1) : c * (L + M) = L := by
  have h1 : L + M = 2 * a := by linarith
  have h2 : (2 * (j * c)) * b = (3 * j - 1) * b := by rw [hc]
  have h3 : c * (j * b) = c * a := by rw [hj]
  rw [h1]
  linarith [h2, h3, hj, hL]

private theorem rt_z_scalar (a b M j D ρ Q : ℝ) (hj : j * b = a) (hM : b = a + M)
    (hD : D * (2 * (2 - j)) = 1 - j) (hρ : ρ * (Q + 1) = Q) :
    (1 - D * ρ) * ((b + b + M) * Q + (b + b + M + M) + M * Q)
      = (b + b + M) * Q + (b + b + M + M) := by
  have e1 : D * (2 * (2 - j)) * b = (1 - j) * b := by rw [hD]
  have e2 : D * (j * b) = D * a := by rw [hj]
  have e3 : D * b = D * (a + M) := by rw [← hM]
  have w2 : D * (2 * (b + M)) = M := by linarith [e1, e2, e3, hj, hM]
  have w1 : D * (ρ * (Q + 1)) = D * Q := by rw [hρ]
  have w3 : (2 * (b + M)) * (D * (ρ * (Q + 1))) = (2 * (b + M)) * (D * Q) := by rw [w1]
  have w4 : (D * (2 * (b + M))) * Q = M * Q := by rw [w2]
  linarith [w3, w4]

private theorem rt_rate_scalar (j D ρ Q q0 : ℝ) (hD : D * (2 * (2 - j)) = 1 - j)
    (hρ : ρ * (Q + 1) = Q) (h : q0 * (1 - D * ρ - 1 / 2) = (1 + j) / 2 - 1 / 2) :
    q0 * (Q + 1 + (1 - j)) = j * (2 - j) * (Q + 1) := by
  have h1 : (D * (2 * (2 - j))) * (ρ * (Q + 1)) = (1 - j) * Q := by rw [hD, hρ]
  have h2 : q0 * ((D * (2 * (2 - j))) * (ρ * (Q + 1))) = q0 * ((1 - j) * Q) := by rw [h1]
  have h3 : (q0 * (1 - D * ρ - 1 / 2)) * (2 * (2 - j) * (Q + 1))
      = ((1 + j) / 2 - 1 / 2) * (2 * (2 - j) * (Q + 1)) := by rw [h]
  linarith [h2, h3]

private theorem rt_unit (a b : ℕ) (ha : 0 < a) (hab : a < b) (j : ℝ) (hj : j * b = a) :
    0 < j ∧ j < 1 := by
  have ha1 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hab1 : (a : ℝ) < b := Nat.cast_lt.mpr hab
  have hb1 : (0 : ℝ) < b := lt_trans ha1 hab1
  refine ⟨?_, ?_⟩
  · refine not_le.mp (fun hn => ?_)
    have h1 := mul_nonneg (neg_nonneg.mpr hn) (le_of_lt hb1)
    linarith [h1, hj, ha1]
  · refine not_le.mp (fun hn => ?_)
    have h1 := mul_nonneg (sub_nonneg.mpr hn) (le_of_lt hb1)
    linarith [h1, hj, hab1]

/-- For j = a / b in [1/3, 1) and n = 2 (q + 1), one finite instance has least joint rate j
at target (1 + j) / 2, and the standalone, single-lottery and committed optima all equal
j (2 - j) / (1 + 2 (1 - j) / n). -/
theorem common_witness (a b q : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 * a)
    (hq : 0 < q) (j : ℝ) (hj : j * b = a) :
    ∃ q0 : ℝ, CommonInstance ((1 + j) / 2) j q0 ∧
      q0 * ((q : ℝ) + 1 + (1 - j)) = j * (2 - j) * ((q : ℝ) + 1) := by
  have hju := rt_unit a b ha hab j hj
  have hj0 := hju.1
  have hj1 := hju.2
  have hq1 : 1 ≤ q := by omega
  have hQ : (1 : ℝ) ≤ (q : ℝ) := by
    have h : ((1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq1
    rw [Nat.cast_one] at h
    exact h
  refine Exists.elim (⟨3 * a - b, by omega⟩ : ∃ L : ℕ, a + a + a = b + L) (fun L hL => ?_)
  refine Exists.elim (⟨b - a, by omega⟩ : ∃ M : ℕ, b = a + M) (fun M hM => ?_)
  have rL : (a : ℝ) + a + a = b + L := by
    have h : ((a + a + a : ℕ) : ℝ) = ((b + L : ℕ) : ℝ) := by rw [hL]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at h
    exact h
  have rM : (b : ℝ) = a + M := by
    have h : (b : ℝ) = ((a + M : ℕ) : ℝ) := by rw [← hM]
    rw [Nat.cast_add] at h
    exact h
  refine Exists.elim (na_quot (3 * j - 1) (2 * j) (by linarith)) (fun c hc => ?_)
  refine Exists.elim (na_quot (1 - j) (2 * (2 - j)) (by linarith)) (fun D hD => ?_)
  refine Exists.elim (na_quot (q : ℝ) ((q : ℝ) + 1) (by linarith)) (fun ρ hρ => ?_)
  refine Exists.elim (na_quot (q : ℝ) (2 * (2 * (q : ℝ) + 1)) (by linarith))
    (fun δ hδ => ?_)
  have hc2 : 2 * (j * c) = 3 * j - 1 := by linarith
  have hS := frontier_scalars j c D ρ δ (q : ℝ) hj0 hj1 hQ hc2 hD hρ hδ
  have hpos : ∀ u v : ℕ, 0 < u + (b + b + M + M) + v := by
    intro u v
    omega
  have hLM : 0 < L + M := by omega
  have z1 : (((b + b + M) * q + (b + b + M + M) : ℕ) : ℝ)
      = ((b : ℝ) + b + M) * q + ((b : ℝ) + b + M + M) := by simp
  have z2 : ((M * q : ℕ) : ℝ) = (M : ℝ) * q := by simp
  have hz1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by simp
  have hz : (1 - D * ρ) * ((((b + b + M) * q + (b + b + M + M) : ℕ) : ℝ)
      + ((M * q : ℕ) : ℝ)) = (((b + b + M) * q + (b + b + M + M) : ℕ) : ℝ) := by
    rw [z1, z2]
    exact rt_z_scalar (a : ℝ) (b : ℝ) (M : ℝ) j D ρ (q : ℝ) hj rM hD hρ
  refine rt_design (q + 1) (q + 1) (by omega) (1 / 2) (rt_half _) _
    (fun Cx iCx I iI μ ν f hx hxp => ?_)
  refine rt_design L M hLM c
    (rt_y_scalar (a : ℝ) (b : ℝ) (L : ℝ) (M : ℝ) j c hj rL rM hc2) _
    (fun Cy iCy J iJ κ η gd hcd _ => ?_)
  refine rt_design ((b + b + M) * q + (b + b + M + M)) (M * q)
    (hpos ((b + b + M) * q) (M * q)) (1 - D * ρ) hz _
    (fun Cz iCz Q iQ ζ ξ oc hzd _ => ?_)
  have hpair : ∀ i i1 : I, i ≠ i1 → ∑ s, μ s * hit (f s i || f s i1) ≤ 1 - δ := by
    intro i i1 hne
    exact rt_pair_scalar _ (q : ℝ) δ ((q + 1 : ℕ) : ℝ) (by linarith) hz1 hδ (hxp i i1 hne)
  have hF := factored_frontier_instance μ ν f κ η gd ζ ξ oc c (1 - D * ρ) hx hcd hzd δ
    hS.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2 hpair (1 - 4 * D) hS.1 hS.2.1 hS.2.2.1
    hS.2.2.2.1 hS.2.2.2.2.1 j (le_of_lt hj0) (le_of_lt hj1) hS.2.2.2.2.2.1
    hS.2.2.2.2.2.2.1
  refine Exists.elim hF.2.2 (fun q0 hq0 => ?_)
  have hcommon : CommonInstance ((1 + j) / 2) j q0 :=
    rt_common_intro (factoredAcc f gd oc) (1 - D * ρ) j q0 hS.2.2.2.2.2.2.1 hF.2.1 hF.1
      (rt_singleton μ ν f gd oc hx) hq0.1 hq0.2.1 hq0.2.2
  exact ⟨q0, hcommon, rt_rate_scalar j D ρ (q : ℝ) q0 hD hρ hq0.1⟩

/-- The common optima come within every ε > 0 of j (2 - j) at fixed j and fixed target. -/
theorem common_approached (a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 * a)
    (j : ℝ) (hj : j * b = a) (ε : ℝ) (hε : 0 < ε) :
    ∃ q0 : ℝ, CommonInstance ((1 + j) / 2) j q0 ∧ j * (2 - j) - ε < q0 := by
  have hju := rt_unit a b ha hab j hj
  have hj1 := hju.2
  refine Exists.elim (na_quot 1 ε hε) (fun r hr => ?_)
  refine Exists.elim (exists_nat_gt r) (fun q hq => ?_)
  have hr0 : 0 < r := by
    refine not_le.mp (fun hn => ?_)
    have h1 := mul_nonneg (neg_nonneg.mpr hn) (le_of_lt hε)
    linarith [h1, hr]
  have hq0 : 0 < q := Nat.cast_pos.mp (lt_trans hr0 hq)
  refine Exists.elim (common_witness a b q ha hab hb hq0 j hj) (fun q0 hw => ?_)
  refine ⟨q0, hw.1, ?_⟩
  refine not_le.mp (fun hn => ?_)
  have h2 := hw.2
  have hN : 0 < (q : ℝ) + 1 + (1 - j) := by linarith
  have h3 := mul_le_mul_of_nonneg_right hn (le_of_lt hN)
  have h4 := mul_pos (sub_pos.mpr hq) hε
  have h5 := mul_pos hε (sub_pos.mpr hj1)
  have hs1 : j * (2 - j) ≤ 1 := by
    have h7 := mul_nonneg (le_of_lt (sub_pos.mpr hj1)) (le_of_lt (sub_pos.mpr hj1))
    linarith [h7]
  have h6 := mul_le_mul_of_nonneg_right hs1 (le_of_lt (sub_pos.mpr hj1))
  linarith [h2, h3, h4, h5, h6, hr, hε, hju.1]

/-- Sharp frontier for every comparator R between the standalone mixture and the committed
policies. For rational j = a / b in [1/3, 1), j (2 - j) is the least upper bound of the
optimal R-rates over finite instances with least joint rate j, and it is never attained. -/
theorem sandwiched_frontier (R : ∀ (H A : Type), (H → A → Bool) → ℝ → ℝ → ℝ → Prop)
    (hlow : ∀ (H A : Type) (acc : H → A → Bool) (y t q : ℝ), JointRate acc y 1 →
      StandaloneRate acc y t q → R H A acc y t q)
    (hhigh : ∀ (H A : Type) (acc : H → A → Bool) (y t q : ℝ), JointRate acc y 1 →
      R H A acc y t q → CommittedRate acc y t q)
    (a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 * a) (j : ℝ) (hj : j * b = a) :
    (∀ t q0 : ℝ, ComparatorInstance R t j q0 → q0 < j * (2 - j)) ∧
    (∀ c : ℝ, (∀ q0 : ℝ, ComparatorInstance R ((1 + j) / 2) j q0 → q0 ≤ c) →
      j * (2 - j) ≤ c) := by
  have hju := rt_unit a b ha hab j hj
  refine ⟨fun t q0 h => comparator_instance_lt R hlow t j q0 hju.1 hju.2 h, ?_⟩
  intro c hc
  refine not_lt.mp (fun hn => ?_)
  refine Exists.elim (common_approached a b ha hab hb j hj (j * (2 - j) - c)
    (sub_pos.mpr hn)) (fun q0 hq => ?_)
  have h1 := hc q0 (common_to_comparator R hlow hhigh ((1 + j) / 2) j q0 hq.1)
  have h2 := hq.2
  linarith

/-- Sharp frontier for refitting a single optimal full-purchase lottery. -/
theorem single_lottery_frontier (a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 * a)
    (j : ℝ) (hj : j * b = a) :
    (∀ t q0 : ℝ, ComparatorInstance (fun _ _ acc y s q => RefitRate acc y s q) t j q0 →
      q0 < j * (2 - j)) ∧
    (∀ c : ℝ, (∀ q0 : ℝ, ComparatorInstance (fun _ _ acc y s q => RefitRate acc y s q)
      ((1 + j) / 2) j q0 → q0 ≤ c) → j * (2 - j) ≤ c) :=
  sandwiched_frontier (fun _ _ acc y s q => RefitRate acc y s q)
    (fun _ _ acc y t q hy h => standalone_to_refit acc y t q hy h)
    (fun _ _ acc y t q _ h => refit_to_committed acc y t q h) a b ha hab hb j hj

/-- Sharp frontier for the standalone mixture. -/
theorem standalone_frontier (a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 * a)
    (j : ℝ) (hj : j * b = a) :
    (∀ t q0 : ℝ, ComparatorInstance (fun _ _ acc y s q => StandaloneRate acc y s q) t j q0 →
      q0 < j * (2 - j)) ∧
    (∀ c : ℝ, (∀ q0 : ℝ, ComparatorInstance (fun _ _ acc y s q => StandaloneRate acc y s q)
      ((1 + j) / 2) j q0 → q0 ≤ c) → j * (2 - j) ≤ c) :=
  sandwiched_frontier (fun _ _ acc y s q => StandaloneRate acc y s q)
    (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ acc y t q hy h =>
      refit_to_committed acc y t q (standalone_to_refit acc y t q hy h)) a b ha hab hb j hj

end SharpRefitFrontier

namespace SharpRefitFrontier

/-! ## Existence of the optima on finite instances

The optimal rates are premises of FrontierInstance and ComparatorInstance. Here they are
proved to exist. A randomized policy with an arbitrary finite atom set is aggregated into
weights over the finite type of deterministic plans. A plan is a tuple (purchase flag,
question, unpaid action, decoder, original decoder). Thresholds approached by probability
vectors over a finite type are attained. This is proved one coordinate at a time from the
least upper bound property of the reals. -/

private theorem cp_sup (P : ℝ → Prop) (a b : ℝ) (ha : P a) (hb : ∀ x, P x → x ≤ b) :
    ∃ s : ℝ, (∀ x, P x → x ≤ s) ∧ ∀ c : ℝ, (∀ x, P x → x ≤ c) → s ≤ c := by
  have hbd : BddAbove (setOf P) := ⟨b, fun z hz => hb z hz⟩
  have hne : Set.Nonempty (setOf P) := ⟨a, ha⟩
  exact ⟨sSup (setOf P), fun x hx => le_csSup hbd hx,
    fun c hc => csSup_le hne (fun z hz => hc z hz)⟩

private theorem cp_quot (p c : ℝ) (hc : 0 < c) :
    ∃ z : ℝ, z * c = p ∧ (0 < p → 0 < z) := by
  have hne : c ≠ 0 := hc.ne'
  exact ⟨p / c, div_mul_cancel₀ p hne, fun hp => div_pos hp hc⟩

private theorem cp_eps (a b N : ℝ) (hN : 0 ≤ N)
    (h : ∀ e : ℝ, 0 < e → a ≤ b + e * N) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := not_le.mp hab
    have hd : 0 < a - b := by linarith
    have hN1 : 0 < N + 1 := by linarith
    obtain ⟨e, he, hpos⟩ := cp_quot (a - b) (N + 1) hN1
    have hepos : 0 < e := hpos hd
    have h1 := h e hepos
    have h2 : e * N + e = a - b := by
      linarith [he]
    linarith

/-- One coordinate of a family of approximate solutions has a cluster value. -/
private theorem cp_coord {W : Type} (F : ℝ → W → Prop) (g : W → ℝ)
    (mono : ∀ (e d : ℝ) (w : W), e ≤ d → F e w → F d w)
    (ex : ∀ e : ℝ, 0 < e → ∃ w, F e w)
    (h0 : ∀ (e : ℝ) (w : W), F e w → 0 ≤ g w)
    (h1 : ∀ (e : ℝ) (w : W), F e w → g w ≤ 1) :
    ∃ s : ℝ, ∀ e : ℝ, 0 < e → ∃ w, F e w ∧ s - e ≤ g w ∧ g w ≤ s + e := by
  have hzero : ∀ d : ℝ, 0 < d → ∃ w, F d w ∧ 0 ≤ g w := by
    intro d hd
    obtain ⟨w, hw⟩ := ex d hd
    exact ⟨w, hw, h0 d w hw⟩
  have hbound : ∀ x : ℝ, (∀ d : ℝ, 0 < d → ∃ w, F d w ∧ x ≤ g w) → x ≤ 1 := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := hx 1 zero_lt_one
    exact le_trans hxw (h1 1 w hw)
  obtain ⟨s, hub, hlub⟩ := cp_sup
    (fun x => ∀ d : ℝ, 0 < d → ∃ w, F d w ∧ x ≤ g w) 0 1 hzero hbound
  refine ⟨s, fun e he => Classical.byContradiction (fun hno => ?_)⟩
  have hall : ∀ x : ℝ, (∀ d : ℝ, 0 < d → ∃ w, F d w ∧ x ≤ g w) → x ≤ s - e := by
    intro x hx
    by_cases hle : x ≤ s - e
    · exact hle
    · have hlt : s - e < x := not_le.mp hle
      have hbig : ∀ d : ℝ, 0 < d → ∃ w, F d w ∧ s + e ≤ g w := by
        intro d hd
        obtain ⟨w, hw, hxw⟩ := hx (min d e) (lt_min hd he)
        by_cases hc : s + e ≤ g w
        · exact ⟨w, mono (min d e) d w (min_le_left d e) hw, hc⟩
        · have hlow : s - e ≤ g w := by linarith
          exact False.elim (hno ⟨w, mono (min d e) e w (min_le_right d e) hw,
            hlow, le_of_lt (not_le.mp hc)⟩)
      have hup : s + e ≤ s := hub (s + e) hbig
      linarith
  have hlast : s ≤ s - e := hlub (s - e) hall
  linarith

private theorem cp_extend {T : Type} (idx : T → ℕ) (n : ℕ) (s : ℝ) (z : T → ℝ) :
    ∃ y : T → ℝ, (∀ i, idx i = n → y i = s) ∧ ∀ i, ¬ (idx i = n) → y i = z i :=
  ⟨fun i => if idx i = n then s else z i, fun i hi => by simp [hi],
    fun i hi => by simp [hi]⟩

/-- Approximate solutions in the unit cube have a common cluster point on the first n
coordinates. -/
private theorem cp_cluster {T : Type} (idx : T → ℕ)
    (inj : ∀ i k : T, idx i = idx k → i = k) (F : ℝ → (T → ℝ) → Prop)
    (mono : ∀ (e d : ℝ) (w : T → ℝ), e ≤ d → F e w → F d w)
    (ex : ∀ e : ℝ, 0 < e → ∃ w, F e w)
    (h0 : ∀ (e : ℝ) (w : T → ℝ) (i : T), F e w → 0 ≤ w i)
    (h1 : ∀ (e : ℝ) (w : T → ℝ) (i : T), F e w → w i ≤ 1) (n : ℕ) :
    ∃ z : T → ℝ, ∀ e : ℝ, 0 < e →
      ∃ w, F e w ∧ ∀ i, idx i < n → z i - e ≤ w i ∧ w i ≤ z i + e := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun e he => ?_⟩
    obtain ⟨w, hw⟩ := ex e he
    exact ⟨w, hw, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    by_cases hex : ∃ a, idx a = n
    · obtain ⟨a, ha⟩ := hex
      have hm : ∀ (e d : ℝ) (w : T → ℝ), e ≤ d →
          (F e w ∧ ∀ i, idx i < n → z i - e ≤ w i ∧ w i ≤ z i + e) →
          (F d w ∧ ∀ i, idx i < n → z i - d ≤ w i ∧ w i ≤ z i + d) := by
        intro e d w hed hw
        refine ⟨mono e d w hed hw.1, fun i hi => ?_⟩
        have h2 := hw.2 i hi
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      obtain ⟨s, hs⟩ := cp_coord
        (fun (e : ℝ) (w : T → ℝ) =>
          F e w ∧ ∀ i, idx i < n → z i - e ≤ w i ∧ w i ≤ z i + e)
        (fun w : T → ℝ => w a) hm hz
        (fun e w hw => h0 e w a hw.1) (fun e w hw => h1 e w a hw.1)
      obtain ⟨y, hy1, hy2⟩ := cp_extend idx n s z
      refine ⟨y, fun e he => ?_⟩
      obtain ⟨w, hw, hl, hr⟩ := hs e he
      refine ⟨w, hw.1, fun i hi => ?_⟩
      by_cases hin : idx i = n
      · have hia : i = a := inj i a (hin.trans ha.symm)
        rw [hy1 i hin, hia]
        exact ⟨hl, hr⟩
      · have hlt : idx i < n := by omega
        rw [hy2 i hin]
        exact hw.2 i hlt
    · refine ⟨z, fun e he => ?_⟩
      obtain ⟨w, hw, hc⟩ := hz e he
      refine ⟨w, hw, fun i hi => ?_⟩
      have hne : ¬ (idx i = n) := fun h => hex ⟨i, h⟩
      have hlt : idx i < n := by omega
      exact hc i hlt

/-! ### Probability vectors over a finite plan type -/

/-- The vector w is a probability vector over P that vanishes on Z and whose mean score
meets the threshold b s for every index s. -/
noncomputable def PlanLottery {P S : Type} [Fintype P] (c : S → P → ℝ) (b : S → ℝ)
    (Z : P → Prop) (w : P → ℝ) : Prop :=
  (∀ p, 0 ≤ w p) ∧ (∑ p, w p = 1) ∧ (∀ p, Z p → w p = 0) ∧
    ∀ s, b s ≤ ∑ p, w p * c s p

private theorem cp_le_one {P : Type} [Fintype P] (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    (total : ∑ p, w p = 1) (i : P) : w i ≤ 1 := by
  have h : w i ≤ ∑ p, w p :=
    Finset.single_le_sum (fun p _ => hw p) (Finset.mem_univ i)
  linarith

private theorem cp_sum_le {P : Type} [Fintype P] (w z c : P → ℝ) (e : ℝ) (he : 0 ≤ e)
    (c0 : ∀ p, 0 ≤ c p) (c1 : ∀ p, c p ≤ 1) (h : ∀ p, w p ≤ z p + e) :
    ∑ p, w p * c p ≤ (∑ p, z p * c p) + e * (∑ _p : P, (1 : ℝ)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun p _ => ?_)
  have h1 : 0 ≤ (z p + e - w p) * c p := mul_nonneg (by linarith [h p]) (c0 p)
  have h2 : 0 ≤ e * (1 - c p) := mul_nonneg he (by linarith [c1 p])
  linarith [h1, h2]

private theorem cp_total_le {P : Type} [Fintype P] (w z : P → ℝ) (e : ℝ)
    (h : ∀ p, w p ≤ z p + e) :
    ∑ p, w p ≤ (∑ p, z p) + e * (∑ _p : P, (1 : ℝ)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun p _ => ?_)
  linarith [h p]

private theorem cp_compl {P : Type} [Fintype P] (v k : P → ℝ) (total : ∑ p, v p = 1) :
    ∑ p, v p * (1 - k p) = 1 - (∑ p, v p * k p) := by
  have h : ∑ p, v p * (1 - k p) = ∑ p, (v p - v p * k p) :=
    Finset.sum_congr rfl (fun p _ => by linarith)
  rw [h, Finset.sum_sub_distrib, total]

/-- Thresholds approached by probability vectors over a finite type are attained. -/
private theorem cp_closed {P S : Type} [Fintype P] (c : S → P → ℝ) (b : S → ℝ)
    (Z : P → Prop) (c0 : ∀ s p, 0 ≤ c s p) (c1 : ∀ s p, c s p ≤ 1)
    (ex : ∀ e : ℝ, 0 < e → ∃ w : P → ℝ, PlanLottery c (fun s => b s - e) Z w) :
    ∃ w : P → ℝ, PlanLottery c b Z w := by
  have hinj : ∀ i k : P,
      (Fintype.equivFin P i).val = (Fintype.equivFin P k).val → i = k := by
    intro i k hik
    exact (Fintype.equivFin P).injective (Fin.ext hik)
  have hmono : ∀ (e d : ℝ) (w : P → ℝ), e ≤ d →
      PlanLottery c (fun s => b s - e) Z w → PlanLottery c (fun s => b s - d) Z w := by
    intro e d w hed hw
    obtain ⟨g0, g1, g2, g3⟩ := hw
    refine ⟨g0, g1, g2, fun s => ?_⟩
    have h4 : b s - e ≤ ∑ p, w p * c s p := g3 s
    have h5 : b s - d ≤ ∑ p, w p * c s p := by linarith
    exact h5
  have hlow : ∀ (e : ℝ) (w : P → ℝ) (i : P),
      PlanLottery c (fun s => b s - e) Z w → 0 ≤ w i := by
    intro e w i hw
    exact hw.1 i
  have hhigh : ∀ (e : ℝ) (w : P → ℝ) (i : P),
      PlanLottery c (fun s => b s - e) Z w → w i ≤ 1 := by
    intro e w i hw
    exact cp_le_one w hw.1 hw.2.1 i
  obtain ⟨z, hz⟩ := cp_cluster (fun p : P => (Fintype.equivFin P p).val) hinj
    (fun (e : ℝ) (w : P → ℝ) => PlanLottery c (fun s => b s - e) Z w) hmono ex hlow hhigh
    (Fintype.card P)
  have hN : (0 : ℝ) ≤ ∑ _p : P, (1 : ℝ) := Finset.sum_nonneg (fun _ _ => zero_le_one)
  have hz2 : ∀ e : ℝ, 0 < e → ∃ w : P → ℝ, PlanLottery c (fun s => b s - e) Z w ∧
      (∀ p, z p ≤ w p + e) ∧ ∀ p, w p ≤ z p + e := by
    intro e he
    obtain ⟨w, hw, hc⟩ := hz e he
    refine ⟨w, hw, fun p => ?_, fun p => ?_⟩
    · have h := (hc p (Fintype.equivFin P p).isLt).1
      linarith
    · exact (hc p (Fintype.equivFin P p).isLt).2
  have hpos : ∀ p, 0 ≤ z p := by
    intro p
    refine cp_eps 0 (z p) 1 zero_le_one (fun e he => ?_)
    obtain ⟨w, hw, _, hr⟩ := hz2 e he
    have h1 : 0 ≤ w p := hw.1 p
    have h2 := hr p
    linarith
  have hup : ∑ p, z p ≤ 1 := by
    refine cp_eps _ _ (∑ _p : P, (1 : ℝ)) hN (fun e he => ?_)
    obtain ⟨w, hw, hl, _⟩ := hz2 e he
    have h1 : ∑ p, w p = 1 := hw.2.1
    have h2 := cp_total_le z w e hl
    linarith
  have hdown : 1 ≤ ∑ p, z p := by
    refine cp_eps _ _ (∑ _p : P, (1 : ℝ)) hN (fun e he => ?_)
    obtain ⟨w, hw, _, hr⟩ := hz2 e he
    have h1 : ∑ p, w p = 1 := hw.2.1
    have h2 := cp_total_le w z e hr
    linarith
  refine ⟨z, hpos, le_antisymm hup hdown, fun p hp => ?_, fun s => ?_⟩
  · refine le_antisymm (cp_eps (z p) 0 1 zero_le_one (fun e he => ?_)) (hpos p)
    obtain ⟨w, hw, hl, _⟩ := hz2 e he
    have h1 : w p = 0 := hw.2.2.1 p hp
    have h2 := hl p
    linarith
  · refine cp_eps (b s) _ ((∑ _p : P, (1 : ℝ)) + 1) (by linarith) (fun e he => ?_)
    obtain ⟨w, hw, _, hr⟩ := hz2 e he
    have h1 : b s - e ≤ ∑ p, w p * c s p := hw.2.2.2 s
    have h2 := cp_sum_le w z (c s) e (le_of_lt he) (c0 s) (c1 s) hr
    have h3 : e * ((∑ _p : P, (1 : ℝ)) + 1) = e * (∑ _p : P, (1 : ℝ)) + e := by linarith
    linarith

/-- A linear cost attains its minimum over the feasible probability vectors. -/
private theorem cp_least {P S : Type} [Fintype P] (c : S → P → ℝ) (b : S → ℝ)
    (Z : P → Prop) (c0 : ∀ s p, 0 ≤ c s p) (c1 : ∀ s p, c s p ≤ 1) (k : P → ℝ)
    (k0 : ∀ p, 0 ≤ k p) (k1 : ∀ p, k p ≤ 1) (hne : ∃ w : P → ℝ, PlanLottery c b Z w) :
    ∃ w : P → ℝ, PlanLottery c b Z w ∧
      ∀ v : P → ℝ, PlanLottery c b Z v → ∑ p, w p * k p ≤ ∑ p, v p * k p := by
  obtain ⟨w0, hw0⟩ := hne
  have hbound : ∀ x : ℝ,
      (∃ v : P → ℝ, PlanLottery c b Z v ∧ x = ∑ p, v p * (1 - k p)) → x ≤ 1 := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := hx
    have h1 : ∑ p, v p = 1 := hv.2.1
    have h2 : ∑ p, v p * (1 - k p) ≤ ∑ p, v p :=
      Finset.sum_le_sum (fun p _ => by linarith [mul_nonneg (hv.1 p) (k0 p)])
    linarith
  obtain ⟨m, hub, hlub⟩ := cp_sup
    (fun x => ∃ v : P → ℝ, PlanLottery c b Z v ∧ x = ∑ p, v p * (1 - k p))
    (∑ p, w0 p * (1 - k p)) 1 ⟨w0, hw0, rfl⟩ hbound
  have hclose : ∀ e : ℝ, 0 < e → ∃ v : P → ℝ, PlanLottery c b Z v ∧
      m - e ≤ ∑ p, v p * (1 - k p) := by
    intro e he
    refine Classical.byContradiction (fun hno => ?_)
    have hall : m ≤ m - e := by
      refine hlub (m - e) (fun x hx => ?_)
      obtain ⟨v, hv, hxv⟩ := hx
      by_cases hle : x ≤ m - e
      · exact hle
      · have hlt : m - e < x := not_le.mp hle
        have hge : m - e ≤ ∑ p, v p * (1 - k p) := by linarith
        exact False.elim (hno ⟨v, hv, hge⟩)
    linarith
  have hext : ∃ w : P → ℝ,
      PlanLottery (Sum.elim c (fun (_ : Unit) (p : P) => 1 - k p))
        (Sum.elim b (fun _ : Unit => m)) Z w := by
    refine cp_closed _ _ Z ?_ ?_ ?_
    · intro s p
      rcases s with s | u
      · exact c0 s p
      · have h : 0 ≤ 1 - k p := by linarith [k1 p]
        exact h
    · intro s p
      rcases s with s | u
      · exact c1 s p
      · have h : 1 - k p ≤ 1 := by linarith [k0 p]
        exact h
    · intro e he
      obtain ⟨v, hv, hm⟩ := hclose e he
      refine ⟨v, hv.1, hv.2.1, hv.2.2.1, fun s => ?_⟩
      rcases s with s | u
      · have h1 : b s ≤ ∑ p, v p * c s p := hv.2.2.2 s
        have h : b s - e ≤ ∑ p, v p * c s p := by linarith
        exact h
      · exact hm
  obtain ⟨w, hw⟩ := hext
  have hm : m ≤ ∑ p, w p * (1 - k p) := hw.2.2.2 (Sum.inr Unit.unit)
  refine ⟨w, ⟨hw.1, hw.2.1, hw.2.2.1, fun s => hw.2.2.2 (Sum.inl s)⟩, fun v hv => ?_⟩
  have h1 : ∑ p, v p * (1 - k p) ≤ m :=
    hub (∑ p, v p * (1 - k p)) ⟨v, hv, rfl⟩
  have h2 := cp_compl w k hw.2.1
  have h3 := cp_compl v k hv.2.1
  linarith

/-- The best uniform threshold over probability vectors is attained. -/
private theorem cp_value {P S : Type} [Fintype P] (c : S → P → ℝ) (Z : P → Prop)
    (c0 : ∀ s p, 0 ≤ c s p) (c1 : ∀ s p, c s p ≤ 1) (s0 : S)
    (hne : ∃ w : P → ℝ, PlanLottery c (fun _ => 0) Z w) :
    ∃ y : ℝ, (∃ w : P → ℝ, PlanLottery c (fun _ => y) Z w) ∧
      ∀ (t : ℝ) (v : P → ℝ), PlanLottery c (fun _ => t) Z v → t ≤ y := by
  have hbound : ∀ x : ℝ, (∃ v : P → ℝ, PlanLottery c (fun _ => x) Z v) → x ≤ 1 := by
    intro x hx
    obtain ⟨v, hv⟩ := hx
    have h1 : ∑ p, v p = 1 := hv.2.1
    have h2 : x ≤ ∑ p, v p * c s0 p := hv.2.2.2 s0
    have h3 : ∑ p, v p * c s0 p ≤ ∑ p, v p :=
      Finset.sum_le_sum (fun p _ => by
        linarith [mul_nonneg (hv.1 p) (sub_nonneg.mpr (c1 s0 p))])
    linarith
  obtain ⟨y, hub, hlub⟩ := cp_sup
    (fun x => ∃ v : P → ℝ, PlanLottery c (fun _ => x) Z v) 0 1 hne hbound
  refine ⟨y, cp_closed c (fun _ => y) Z c0 c1 (fun e he => ?_),
    fun t v hv => hub t ⟨v, hv⟩⟩
  refine Classical.byContradiction (fun hno => ?_)
  have hall : y ≤ y - e := by
    refine hlub (y - e) (fun x hx => ?_)
    obtain ⟨v, hv⟩ := hx
    by_cases hle : x ≤ y - e
    · exact hle
    · have hlt : y - e < x := not_le.mp hle
      refine False.elim (hno ⟨v, hv.1, hv.2.1, hv.2.2.1, fun s => ?_⟩)
      have h4 : x ≤ ∑ p, v p * c s p := hv.2.2.2 s
      have h5 : y - e ≤ ∑ p, v p * c s p := by linarith
      exact h5
  linarith

/-! ### Aggregation of atoms with the same plan -/

private theorem cp_ite_nonneg (q : Prop) (d : Decidable q) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (if q then x else 0) := by
  by_cases h : q
  · simp [h, hx]
  · simp [h]

private theorem cp_ite_le_one (q : Prop) (d : Decidable q) :
    (if q then (1 : ℝ) else 0) ≤ 1 := by
  by_cases h : q
  · simp [h]
  · simp [h]

private theorem cp_delta {P : Type} [Fintype P] (dP : DecidableEq P) (a : P) (x : ℝ)
    (g : P → ℝ) : ∑ p, (if p = a then x else 0) * g p = x * g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro p _ hp
    simp [hp]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private theorem cp_push {I P : Type} [Fintype I] [Fintype P] (dP : DecidableEq P)
    (pl : I → P) (v : I → ℝ) (g : P → ℝ) :
    ∑ p, (∑ i, (if p = pl i then v i else 0)) * g p = ∑ i, v i * g (pl i) := by
  have h1 : ∑ p, (∑ i, (if p = pl i then v i else 0)) * g p
      = ∑ p, ∑ i, (if p = pl i then v i else 0) * g p :=
    Finset.sum_congr rfl (fun p _ => by rw [Finset.sum_mul])
  have h2 : ∑ p, ∑ i, (if p = pl i then v i else 0) * g p
      = ∑ i, ∑ p, (if p = pl i then v i else 0) * g p := Finset.sum_comm
  rw [h1, h2]
  exact Finset.sum_congr rfl (fun i _ => cp_delta dP (pl i) (v i) g)

/-- A lottery over arbitrary atoms aggregates to plan weights with the same mean of every
plan function. -/
private theorem cp_transport {I P S : Type} [Fintype I] [Fintype P] (dP : DecidableEq P)
    (pl : I → P) (c : S → P → ℝ) (b : S → ℝ) (Z : P → Prop) (k : P → ℝ) (v : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (total : ∑ i, v i = 1) (hZ : ∀ i, 0 < v i → ¬ Z (pl i))
    (hs : ∀ s, b s ≤ ∑ i, v i * c s (pl i)) :
    ∃ w : P → ℝ, PlanLottery c b Z w ∧ ∑ p, w p * k p = ∑ i, v i * k (pl i) := by
  have hex : ∃ W : P → ℝ, ∀ p, W p = ∑ i, (if p = pl i then v i else 0) :=
    ⟨fun p => ∑ i, (if p = pl i then v i else 0), fun _ => rfl⟩
  obtain ⟨W, hW⟩ := hex
  have key : ∀ g : P → ℝ, ∑ p, W p * g p = ∑ i, v i * g (pl i) := by
    intro g
    rw [← cp_push dP pl v g]
    exact Finset.sum_congr rfl (fun p _ => by rw [hW p])
  refine ⟨W, ⟨fun p => ?_, ?_, fun p hp => ?_, fun s => ?_⟩, key k⟩
  · rw [hW p]
    exact Finset.sum_nonneg (fun i _ => cp_ite_nonneg _ _ (v i) (hv i))
  · have h := key (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans total
  · rw [hW p]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hpi : p = pl i
    · have hvi : v i = 0 := by
        by_cases h0 : 0 < v i
        · rw [hpi] at hp
          exact absurd hp (hZ i h0)
        · exact le_antisymm (not_lt.mp h0) (hv i)
      simp [hvi]
    · simp [hpi]
  · rw [key (c s)]
    exact hs s

/-! ### Deterministic plans -/

/-- Success of the deterministic plan p in state h. -/
noncomputable def planScore {H A : Type} (acc : H → A → Bool) (h : H)
    (p : Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) : ℝ :=
  if acc h (if p.1 then p.2.2.2.1 (p.2.1 h) else p.2.2.1) then 1 else 0

/-- Success in state h of the original full-purchase decoder carried by the plan p. -/
noncomputable def planFull {H A : Type} (acc : H → A → Bool) (h : H)
    (p : Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) : ℝ :=
  if acc h (p.2.2.2.2 (p.2.1 h)) then 1 else 0

/-- Purchase indicator of the plan p. -/
noncomputable def planCost {H A : Type}
    (p : Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) : ℝ :=
  if p.1 then 1 else 0

/-- The plan p purchases a question that no optimal full-purchase lottery supports. -/
noncomputable def UnsupportedPurchase {H A : Type} (acc : H → A → Bool) (y : ℝ)
    (p : Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) : Prop :=
  p.1 = true ∧ ¬ SupportedQuestion acc y p.2.1

/-- The number q is the least element of the set R of feasible rates. -/
noncomputable def LeastRate (R : ℝ → Prop) (q : ℝ) : Prop :=
  R q ∧ ∀ r : ℝ, R r → q ≤ r

private theorem cp_score_nonneg {H A : Type} (acc : H → A → Bool) (h : H)
    (p : Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) :
    0 ≤ planScore acc h p :=
  cp_ite_nonneg _ _ 1 zero_le_one

private theorem cp_score_le_one {H A : Type} (acc : H → A → Bool) (h : H)
    (p : Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) :
    planScore acc h p ≤ 1 :=
  cp_ite_le_one _ _

private theorem cp_full_nonneg {H A : Type} (acc : H → A → Bool) (h : H)
    (p : Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) :
    0 ≤ planFull acc h p :=
  cp_ite_nonneg _ _ 1 zero_le_one

private theorem cp_full_le_one {H A : Type} (acc : H → A → Bool) (h : H)
    (p : Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) :
    planFull acc h p ≤ 1 :=
  cp_ite_le_one _ _

private theorem cp_cost_nonneg {H A : Type}
    (p : Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) :
    0 ≤ planCost p :=
  cp_ite_nonneg _ _ 1 zero_le_one

private theorem cp_cost_le_one {H A : Type}
    (p : Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) :
    planCost p ≤ 1 :=
  cp_ite_le_one _ _

private theorem cp_sel (b : Bool) (x : ℝ) :
    (if b then x else 0) = x * (if b then (1 : ℝ) else 0) := by
  cases b
  · simp
  · simp

private theorem cp_mass {I : Type} [Fintype I] (w : I → ℝ) (buy : I → Bool) :
    CalibrationDecision.mass w buy = ∑ i, w i * (if buy i then (1 : ℝ) else 0) :=
  Finset.sum_congr rfl (fun i _ => cp_sel (buy i) (w i))

private theorem cp_full_mass {I : Type} [Fintype I] (w : I → ℝ) (total : ∑ i, w i = 1) :
    CalibrationDecision.mass w (fun _ => true) = 1 := by
  have h : CalibrationDecision.mass w (fun _ => true) = ∑ i, w i :=
    Finset.sum_congr rfl (fun i _ => by simp)
  exact h.trans total

private theorem cp_joint_intro {I H A : Type} [instI : Fintype I] (acc : H → A → Bool)
    (t q : ℝ) (w : I → ℝ) (buy : I → Bool) (ask : I → H → Bool) (free : I → A)
    (decode : I → Bool → A) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (ht : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hq : CalibrationDecision.mass w buy = q) : JointRate acc t q :=
  ⟨I, instI, w, buy, ask, free, decode, hw, total, ht, hq⟩

private theorem cp_committed_intro {I H A : Type} [instI : Fintype I]
    (acc : H → A → Bool) (y t q : ℝ) (w : I → ℝ) (buy : I → Bool) (ask : I → H → Bool)
    (free : I → A) (decode : I → Bool → A) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (hs : ∀ i, buy i = true → 0 < w i → SupportedQuestion acc y (ask i))
    (ht : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hq : CalibrationDecision.mass w buy = q) : CommittedRate acc y t q :=
  ⟨I, instI, w, buy, ask, free, decode, hw, total, hs, ht, hq⟩

private theorem cp_refit_intro {I H A : Type} [instI : Fintype I] (acc : H → A → Bool)
    (y t q : ℝ) (w : I → ℝ) (ask : I → H → Bool) (full : I → Bool → A) (buy : I → Bool)
    (free : I → A) (decode : I → Bool → A) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (hfull : ∀ h, y ≤ CalibrationDecision.success w (fun _ => true) ask free full
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (ht : ∀ h, t ≤ CalibrationDecision.success w buy ask free decode
      (fun a => if acc h a then (1 : ℝ) else 0) h)
    (hq : CalibrationDecision.mass w buy = q) : RefitRate acc y t q :=
  ⟨I, instI, w, ask, full, buy, free, decode, hw, total, hfull, ht, hq⟩

private theorem cp_single_intro {K H A : Type} [instK : Fintype K] (acc : H → A → Bool)
    (x : ℝ) (m : K → ℝ) (pick : K → A) (hm : ∀ k, 0 ≤ m k) (total : ∑ k, m k = 1)
    (hs : ∀ h, x ≤ ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0)) :
    SingletonRate acc x :=
  ⟨K, instK, m, pick, hm, total, hs⟩

/-! ### Policies and plan weights in both directions -/

private theorem cp_joint_plan {H A : Type} [Fintype H] [Fintype A] (dH : DecidableEq H)
    (acc : H → A → Bool) (t q : ℝ) (hq : JointRate acc t q) :
    ∃ w : (Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) → ℝ,
      PlanLottery (planScore acc) (fun _ => t) (fun _ => False) w ∧
        ∑ p, w p * planCost p = q := by
  obtain ⟨T, instT, v, buy, ask, free, decode, hv, total, ht, hm⟩ := hq
  have hs : ∀ h, t ≤ ∑ i, v i * planScore acc h
      (buy i, (ask i, (free i, (decode i, decode i)))) := ht
  obtain ⟨w, hw, hc⟩ := cp_transport (Classical.decEq _)
    (fun i : T => (buy i, (ask i, (free i, (decode i, decode i)))))
    (planScore acc) (fun _ => t) (fun _ => False) planCost v hv total
    (fun i _ hf => hf) hs
  exact ⟨w, hw, hc.trans ((cp_mass v buy).symm.trans hm)⟩

private theorem cp_joint_back {H A : Type} [Fintype H] [Fintype A] (dH : DecidableEq H)
    (acc : H → A → Bool) (t : ℝ)
    (w : (Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) → ℝ)
    (hw : PlanLottery (planScore acc) (fun _ => t) (fun _ => False) w) :
    JointRate acc t (∑ p, w p * planCost p) := by
  have ht : ∀ h, t ≤ ∑ p, w p * planScore acc h p := hw.2.2.2
  exact cp_joint_intro acc t _ w (fun p => p.1) (fun p => p.2.1) (fun p => p.2.2.1)
    (fun p => p.2.2.2.1) hw.1 hw.2.1 ht (cp_mass w (fun p => p.1))

private theorem cp_committed_plan {H A : Type} [Fintype H] [Fintype A]
    (dH : DecidableEq H) (acc : H → A → Bool) (y t q : ℝ)
    (hq : CommittedRate acc y t q) :
    ∃ w : (Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) → ℝ,
      PlanLottery (planScore acc) (fun _ => t) (UnsupportedPurchase acc y) w ∧
        ∑ p, w p * planCost p = q := by
  obtain ⟨T, instT, v, buy, ask, free, decode, hv, total, hsup, ht, hm⟩ := hq
  have hs : ∀ h, t ≤ ∑ i, v i * planScore acc h
      (buy i, (ask i, (free i, (decode i, decode i)))) := ht
  obtain ⟨w, hw, hc⟩ := cp_transport (Classical.decEq _)
    (fun i : T => (buy i, (ask i, (free i, (decode i, decode i)))))
    (planScore acc) (fun _ => t) (UnsupportedPurchase acc y) planCost v hv total
    (fun i hi hz => hz.2 (hsup i hz.1 hi)) hs
  exact ⟨w, hw, hc.trans ((cp_mass v buy).symm.trans hm)⟩

private theorem cp_committed_back {H A : Type} [Fintype H] [Fintype A]
    (dH : DecidableEq H) (acc : H → A → Bool) (y t : ℝ)
    (w : (Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) → ℝ)
    (hw : PlanLottery (planScore acc) (fun _ => t) (UnsupportedPurchase acc y) w) :
    CommittedRate acc y t (∑ p, w p * planCost p) := by
  have ht : ∀ h, t ≤ ∑ p, w p * planScore acc h p := hw.2.2.2
  refine cp_committed_intro acc y t _ w (fun p => p.1) (fun p => p.2.1)
    (fun p => p.2.2.1) (fun p => p.2.2.2.1) hw.1 hw.2.1 (fun p hb hp => ?_) ht
    (cp_mass w (fun p => p.1))
  refine Classical.byContradiction (fun hns => ?_)
  have h0 : w p = 0 := hw.2.2.1 p ⟨hb, hns⟩
  linarith

private theorem cp_refit_plan {H A : Type} [Fintype H] [Fintype A] (dH : DecidableEq H)
    (acc : H → A → Bool) (y t q : ℝ) (hq : RefitRate acc y t q) :
    ∃ w : (Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) → ℝ,
      PlanLottery (Sum.elim (planScore acc) (planFull acc))
        (Sum.elim (fun _ : H => t) (fun _ : H => y)) (fun _ => False) w ∧
        ∑ p, w p * planCost p = q := by
  obtain ⟨T, instT, v, ask, full, buy, free, decode, hv, total, hfull, ht, hm⟩ := hq
  have hs1 : ∀ h, t ≤ ∑ i, v i * planScore acc h
      (buy i, (ask i, (free i, (decode i, full i)))) := ht
  have hs2 : ∀ h, y ≤ ∑ i, v i * planFull acc h
      (buy i, (ask i, (free i, (decode i, full i)))) := by
    intro h
    have h1 := hfull h
    rw [full_purchase_success] at h1
    exact h1
  obtain ⟨w, hw, hc⟩ := cp_transport (Classical.decEq _)
    (fun i : T => (buy i, (ask i, (free i, (decode i, full i)))))
    (Sum.elim (planScore acc) (planFull acc))
    (Sum.elim (fun _ : H => t) (fun _ : H => y)) (fun _ => False) planCost v hv total
    (fun i _ hf => hf) (by
      intro s
      rcases s with h | h
      · exact hs1 h
      · exact hs2 h)
  exact ⟨w, hw, hc.trans ((cp_mass v buy).symm.trans hm)⟩

private theorem cp_refit_back {H A : Type} [Fintype H] [Fintype A] (dH : DecidableEq H)
    (acc : H → A → Bool) (y t : ℝ)
    (w : (Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) → ℝ)
    (hw : PlanLottery (Sum.elim (planScore acc) (planFull acc))
      (Sum.elim (fun _ : H => t) (fun _ : H => y)) (fun _ => False) w) :
    RefitRate acc y t (∑ p, w p * planCost p) := by
  have ht : ∀ h, t ≤ ∑ p, w p * planScore acc h p := fun h => hw.2.2.2 (Sum.inl h)
  have hy : ∀ h, y ≤ ∑ p, w p * planFull acc h p := fun h => hw.2.2.2 (Sum.inr h)
  refine cp_refit_intro acc y t _ w (fun p => p.2.1) (fun p => p.2.2.2.2) (fun p => p.1)
    (fun p => p.2.2.1) (fun p => p.2.2.2.1) hw.1 hw.2.1 (fun h => ?_) ht
    (cp_mass w (fun p => p.1))
  rw [full_purchase_success]
  exact hy h

/-- Finite-plan representation of joint policies. Policies over arbitrary finite atom sets
and probability vectors over deterministic plans have the same guarantees and rates. -/
theorem joint_plan_representation {H A : Type} [Fintype H] [Fintype A]
    [dH : DecidableEq H] (acc : H → A → Bool) (t q : ℝ) :
    Iff (JointRate acc t q)
      (∃ w : (Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) → ℝ,
        PlanLottery (planScore acc) (fun _ => t) (fun _ => False) w ∧
          ∑ p, w p * planCost p = q) := by
  refine Iff.intro (fun h => cp_joint_plan dH acc t q h) (fun h => ?_)
  obtain ⟨w, hw, hc⟩ := h
  rw [← hc]
  exact cp_joint_back dH acc t w hw

/-- Finite-plan representation of committed policies. The support restriction becomes the
requirement that no weight lies on an unsupported purchase. -/
theorem committed_plan_representation {H A : Type} [Fintype H] [Fintype A]
    [dH : DecidableEq H] (acc : H → A → Bool) (y t q : ℝ) :
    Iff (CommittedRate acc y t q)
      (∃ w : (Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) → ℝ,
        PlanLottery (planScore acc) (fun _ => t) (UnsupportedPurchase acc y) w ∧
          ∑ p, w p * planCost p = q) := by
  refine Iff.intro (fun h => cp_committed_plan dH acc y t q h) (fun h => ?_)
  obtain ⟨w, hw, hc⟩ := h
  rw [← hc]
  exact cp_committed_back dH acc y t w hw

/-- Finite-plan representation of refits of one full-purchase lottery. The plan carries the
original decoder, so the question law of the original lottery is preserved. -/
theorem refit_plan_representation {H A : Type} [Fintype H] [Fintype A]
    [dH : DecidableEq H] (acc : H → A → Bool) (y t q : ℝ) :
    Iff (RefitRate acc y t q)
      (∃ w : (Bool × ((H → Bool) × (A × ((Bool → A) × (Bool → A))))) → ℝ,
        PlanLottery (Sum.elim (planScore acc) (planFull acc))
          (Sum.elim (fun _ : H => t) (fun _ : H => y)) (fun _ => False) w ∧
          ∑ p, w p * planCost p = q) := by
  refine Iff.intro (fun h => cp_refit_plan dH acc y t q h) (fun h => ?_)
  obtain ⟨w, hw, hc⟩ := h
  rw [← hc]
  exact cp_refit_back dH acc y t w hw

/-! ### Existence of the least rates -/

private theorem cp_joint_least {H A : Type} [Fintype H] [Fintype A] (dH : DecidableEq H)
    (acc : H → A → Bool) (t q1 : ℝ) (h1 : JointRate acc t q1) :
    ∃ j : ℝ, LeastRate (JointRate acc t) j := by
  obtain ⟨w1, hw1, _⟩ := cp_joint_plan dH acc t q1 h1
  obtain ⟨w, hw, hmin⟩ := cp_least (planScore acc) (fun _ => t) (fun _ => False)
    (cp_score_nonneg acc) (cp_score_le_one acc) planCost cp_cost_nonneg cp_cost_le_one
    ⟨w1, hw1⟩
  refine ⟨∑ p, w p * planCost p, cp_joint_back dH acc t w hw, fun q hq => ?_⟩
  obtain ⟨v, hv, hc⟩ := cp_joint_plan dH acc t q hq
  exact le_trans (hmin v hv) (le_of_eq hc)

private theorem cp_committed_least {H A : Type} [Fintype H] [Fintype A]
    (dH : DecidableEq H) (acc : H → A → Bool) (y t q1 : ℝ)
    (h1 : CommittedRate acc y t q1) :
    ∃ q0 : ℝ, LeastRate (CommittedRate acc y t) q0 := by
  obtain ⟨w1, hw1, _⟩ := cp_committed_plan dH acc y t q1 h1
  obtain ⟨w, hw, hmin⟩ := cp_least (planScore acc) (fun _ => t)
    (UnsupportedPurchase acc y) (cp_score_nonneg acc) (cp_score_le_one acc) planCost
    cp_cost_nonneg cp_cost_le_one ⟨w1, hw1⟩
  refine ⟨∑ p, w p * planCost p, cp_committed_back dH acc y t w hw, fun q hq => ?_⟩
  obtain ⟨v, hv, hc⟩ := cp_committed_plan dH acc y t q hq
  exact le_trans (hmin v hv) (le_of_eq hc)

private theorem cp_refit_least {H A : Type} [Fintype H] [Fintype A] (dH : DecidableEq H)
    (acc : H → A → Bool) (y t q1 : ℝ) (h1 : RefitRate acc y t q1) :
    ∃ q0 : ℝ, LeastRate (RefitRate acc y t) q0 := by
  obtain ⟨w1, hw1, _⟩ := cp_refit_plan dH acc y t q1 h1
  obtain ⟨w, hw, hmin⟩ := cp_least (Sum.elim (planScore acc) (planFull acc))
    (Sum.elim (fun _ : H => t) (fun _ : H => y)) (fun _ => False)
    (by
      intro s p
      rcases s with h | h
      · exact cp_score_nonneg acc h p
      · exact cp_full_nonneg acc h p)
    (by
      intro s p
      rcases s with h | h
      · exact cp_score_le_one acc h p
      · exact cp_full_le_one acc h p)
    planCost cp_cost_nonneg cp_cost_le_one ⟨w1, hw1⟩
  refine ⟨∑ p, w p * planCost p, cp_refit_back dH acc y t w hw, fun q hq => ?_⟩
  obtain ⟨v, hv, hc⟩ := cp_refit_plan dH acc y t q hq
  exact le_trans (hmin v hv) (le_of_eq hc)

/-- On a finite instance every feasible target has a least joint rate. -/
theorem exists_least_joint_rate {H A : Type} [Fintype H] [Fintype A] (acc : H → A → Bool)
    (t q1 : ℝ) (h1 : JointRate acc t q1) : ∃ j : ℝ, LeastRate (JointRate acc t) j :=
  cp_joint_least (Classical.decEq H) acc t q1 h1

/-- On a finite instance every feasible target has a least committed rate, over the union
of the question supports of all full-purchase lotteries guaranteeing y. -/
theorem exists_least_committed_rate {H A : Type} [Fintype H] [Fintype A]
    (acc : H → A → Bool) (y t q1 : ℝ) (h1 : CommittedRate acc y t q1) :
    ∃ q0 : ℝ, LeastRate (CommittedRate acc y t) q0 :=
  cp_committed_least (Classical.decEq H) acc y t q1 h1

/-- On a finite instance every feasible target has a least single-lottery refitted rate. The
full-purchase lottery being refitted is optimized as well. -/
theorem exists_least_refit_rate {H A : Type} [Fintype H] [Fintype A] (acc : H → A → Bool)
    (y t q1 : ℝ) (h1 : RefitRate acc y t q1) :
    ∃ q0 : ℝ, LeastRate (RefitRate acc y t) q0 :=
  cp_refit_least (Classical.decEq H) acc y t q1 h1

/-! ### Existence of the optimal guarantees -/

private theorem cp_single_zero {H A : Type} (acc : H → A → Bool) (a0 : A) :
    SingletonRate acc 0 :=
  cp_single_intro acc 0 (fun _ : Unit => (1 : ℝ)) (fun _ => a0) (fun _ => zero_le_one)
    (by simp)
    (fun h => Finset.sum_nonneg (fun k _ => mul_nonneg zero_le_one
      (cp_ite_nonneg _ _ 1 zero_le_one)))

private theorem cp_single_plan {H A : Type} [Fintype A] (acc : H → A → Bool) (x : ℝ)
    (hx : SingletonRate acc x) :
    ∃ w : A → ℝ, PlanLottery (fun (h : H) (a : A) => if acc h a then (1 : ℝ) else 0)
      (fun _ => x) (fun _ => False) w := by
  obtain ⟨K, instK, m, pick, hm, total, hs⟩ := hx
  obtain ⟨w, hw, _⟩ := cp_transport (Classical.decEq A) pick
    (fun (h : H) (a : A) => if acc h a then (1 : ℝ) else 0) (fun _ => x) (fun _ => False)
    (fun _ => 0) m hm total (fun i _ hf => hf) hs
  exact ⟨w, hw⟩

private theorem cp_single_joint {H A : Type} (acc : H → A → Bool) (x : ℝ)
    (hx : SingletonRate acc x) : JointRate acc x 0 := by
  obtain ⟨K, instK, m, pick, hm, total, hs⟩ := hx
  refine cp_joint_intro acc x 0 m (fun _ => false) (fun _ _ => false) pick
    (fun k _ => pick k) hm total (fun h => ?_) ?_
  · have h1 : CalibrationDecision.success m (fun _ => false) (fun _ _ => false) pick
        (fun k _ => pick k) (fun a => if acc h a then (1 : ℝ) else 0) h
        = ∑ k, m k * (if acc h (pick k) then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun k _ => by simp [CalibrationDecision.action])
    exact le_trans (hs h) (le_of_eq h1.symm)
  · exact Finset.sum_eq_zero (fun k _ => by simp)

/-- The optimal guarantee of a lottery over single actions exists. -/
theorem exists_singleton_value {H A : Type} [Fintype A] (acc : H → A → Bool) (h0 : H)
    (a0 : A) : ∃ x : ℝ, SingletonRate acc x ∧ ∀ z : ℝ, SingletonRate acc z → z ≤ x := by
  obtain ⟨w0, hw0⟩ := cp_single_plan acc 0 (cp_single_zero acc a0)
  obtain ⟨x, hx, hmax⟩ := cp_value
    (fun (h : H) (a : A) => if acc h a then (1 : ℝ) else 0) (fun _ => False)
    (fun h a => cp_ite_nonneg _ _ 1 zero_le_one) (fun h a => cp_ite_le_one _ _) h0
    ⟨w0, hw0⟩
  obtain ⟨w, hw⟩ := hx
  refine ⟨x, cp_single_intro acc x w (fun a => a) hw.1 hw.2.1 hw.2.2.2, fun z hz => ?_⟩
  obtain ⟨v, hv⟩ := cp_single_plan acc z hz
  exact hmax z v hv

private theorem cp_full_exists {H A : Type} [Fintype H] [Fintype A] (dH : DecidableEq H)
    (acc : H → A → Bool) (h0 : H) (a0 : A) : ∃ y : ℝ, FullValue acc y := by
  obtain ⟨w0, hw0, _⟩ := cp_joint_plan dH acc 0 0
    (cp_single_joint acc 0 (cp_single_zero acc a0))
  obtain ⟨y, hy, hmax⟩ := cp_value (planScore acc) (fun _ => False) (cp_score_nonneg acc)
    (cp_score_le_one acc) h0 ⟨w0, hw0⟩
  obtain ⟨w, hw⟩ := hy
  have ht : ∀ h, y ≤ ∑ p, w p * planScore acc h p := hw.2.2.2
  refine ⟨y, cp_joint_intro acc y 1 w (fun _ => true) (fun p => p.2.1) (fun p => p.2.2.1)
    (fun p b => if p.1 then p.2.2.2.1 b else p.2.2.1) hw.1 hw.2.1 (fun h => ?_)
    (cp_full_mass w hw.2.1), fun t q hq => ?_⟩
  · rw [full_purchase_success]
    exact ht h
  · obtain ⟨v, hv, _⟩ := cp_joint_plan dH acc t q hq
    exact hmax t v hv

/-- Every finite instance with a state and an action has an optimal full-purchase
guarantee. Unpaid plans are simulated by constant decoders. -/
theorem exists_full_value {H A : Type} [Fintype H] [Fintype A] (acc : H → A → Bool)
    (h0 : H) (a0 : A) : ∃ y : ℝ, FullValue acc y :=
  cp_full_exists (Classical.decEq H) acc h0 a0

/-- The least standalone rate exists at every target up to the full-purchase guarantee. -/
theorem exists_least_standalone_rate {H A : Type} [Fintype A] (acc : H → A → Bool)
    (h0 : H) (a0 : A) (y t : ℝ) (hty : t ≤ y) :
    ∃ q0 : ℝ, LeastRate (StandaloneRate acc y t) q0 := by
  obtain ⟨x, hs, hmax⟩ := exists_singleton_value acc h0 a0
  by_cases htx : t ≤ x
  · have hz : StandaloneRate acc y t 0 :=
      ⟨le_refl 0, zero_le_one, x, hs, by linarith⟩
    exact ⟨0, hz, fun q hq => hq.1⟩
  · have hxt : x < t := not_le.mp htx
    have hxy : x < y := lt_of_lt_of_le hxt hty
    have hd : 0 < y - x := by linarith
    obtain ⟨q0, hq0, _⟩ := cp_quot (t - x) (y - x) hd
    have h := standalone_value acc x y t q0 hs hmax hxy (le_of_lt hxt) hty hq0
    exact ⟨q0, h.1, h.2⟩

/-! ### The universal bound without optimality premises -/

/-- Universal half of the frontier with no existence premise. Every finite instance with a
state and an action has an optimal full-purchase guarantee y. At every target t ≤ y the
least joint, committed, single-lottery and standalone rates exist, they are nested, and the
largest of them is at most j (2 - j), strictly when 0 < j < 1. -/
theorem finite_instance_optima {H A : Type} [Fintype H] [Fintype A] (acc : H → A → Bool)
    (h0 : H) (a0 : A) :
    ∃ y : ℝ, FullValue acc y ∧ ∀ t : ℝ, t ≤ y →
      ∃ j : ℝ, ∃ qc : ℝ, ∃ qr : ℝ, ∃ qs : ℝ,
        LeastRate (JointRate acc t) j ∧ LeastRate (CommittedRate acc y t) qc ∧
        LeastRate (RefitRate acc y t) qr ∧ LeastRate (StandaloneRate acc y t) qs ∧
        j ≤ qc ∧ qc ≤ qr ∧ qr ≤ qs ∧ qs ≤ j * (2 - j) ∧
        (0 < j → j < 1 → qs < j * (2 - j)) := by
  obtain ⟨y, hy⟩ := exists_full_value acc h0 a0
  refine ⟨y, hy, fun t hty => ?_⟩
  obtain ⟨x, hs, _⟩ := exists_singleton_value acc h0 a0
  have s1 : StandaloneRate acc y t 1 := ⟨zero_le_one, le_refl 1, x, hs, by linarith⟩
  have r1 : RefitRate acc y t 1 := standalone_to_refit acc y t 1 hy.1 s1
  have c1 : CommittedRate acc y t 1 := refit_to_committed acc y t 1 r1
  have j1 : JointRate acc t 1 := committed_to_joint acc y t 1 c1
  obtain ⟨j, hj⟩ := exists_least_joint_rate acc t 1 j1
  obtain ⟨qc, hqc⟩ := exists_least_committed_rate acc y t 1 c1
  obtain ⟨qr, hqr⟩ := exists_least_refit_rate acc y t 1 r1
  obtain ⟨qs, hqs⟩ := exists_least_standalone_rate acc h0 a0 y t hty
  have hunit := joint_rate_unit acc t j hj.1
  have hstrict : 0 < j → j < 1 → qs < j * (2 - j) := by
    intro hj0 hj1
    obtain ⟨q, _, hlt, hq⟩ := standalone_rate_strict acc y t j hj0 hj1 hy hj.1
    exact lt_of_le_of_lt (hqs.2 q hq) hlt
  have hupper : qs ≤ j * (2 - j) := by
    by_cases hj0 : 0 < j
    · by_cases hj1 : j < 1
      · exact le_of_lt (hstrict hj0 hj1)
      · have hone : j = 1 := le_antisymm hunit.2 (not_lt.mp hj1)
        have hle : qs ≤ 1 := hqs.1.2.1
        rw [hone]
        linarith
    · have hzero : j = 0 := le_antisymm (not_lt.mp hj0) hunit.1
      have h00 : JointRate acc t j := hj.1
      rw [hzero] at h00
      have ht1 : t ≤ 1 := le_trans hty (full_value_le_one acc y hy)
      obtain ⟨z, hz, hz1, _⟩ :=
        singleton_extraction acc t 0 (le_refl 0) zero_le_one ht1 h00
      have s0 : StandaloneRate acc y t 0 :=
        ⟨le_refl 0, zero_le_one, z, hz, by linarith⟩
      have hle : qs ≤ 0 := hqs.2 0 s0
      rw [hzero]
      linarith
  exact ⟨j, qc, qr, qs, hj, hqc, hqr, hqs,
    hj.2 qc (committed_to_joint acc y t qc hqc.1),
    hqc.2 qr (refit_to_committed acc y t qr hqr.1),
    hqr.2 qs (standalone_to_refit acc y t qs hy.1 hqs.1), hupper, hstrict⟩

/-! ### The endpoint j = 1 for every comparator -/

/-- At target one a finite instance has all optimal rates equal to one. -/
theorem endpoint_common_instance : CommonInstance 1 1 1 := by
  obtain ⟨H, instH, A, instA, acc, y, hty, hy, hj, _, hmin⟩ := endpoint_frontier_instance
  obtain ⟨x, hs, _, _⟩ :=
    singleton_extraction acc 1 1 zero_le_one (le_refl 1) (le_refl 1) hj.1
  have s1 : StandaloneRate acc y 1 1 := ⟨zero_le_one, le_refl 1, x, hs, by linarith⟩
  exact ⟨H, instH, A, instA, acc, y, hty, hy, hj, s1, hmin⟩

/-- At j = 1 the value j (2 - j) = 1 is the attained maximum of the optimal rates for every
comparator between the standalone mixture and the committed policies. -/
theorem endpoint_comparators (R : ∀ (H A : Type), (H → A → Bool) → ℝ → ℝ → ℝ → Prop)
    (hlow : ∀ (H A : Type) (acc : H → A → Bool) (y t q : ℝ), JointRate acc y 1 →
      StandaloneRate acc y t q → R H A acc y t q)
    (hhigh : ∀ (H A : Type) (acc : H → A → Bool) (y t q : ℝ), JointRate acc y 1 →
      R H A acc y t q → CommittedRate acc y t q) :
    ComparatorInstance R 1 1 1 ∧
      ∀ t q0 : ℝ, ComparatorInstance R t 1 q0 → q0 ≤ 1 := by
  refine ⟨common_to_comparator R hlow hhigh 1 1 1 endpoint_common_instance,
    fun t q0 h => ?_⟩
  obtain ⟨H, instH, A, instA, acc, y, hty, hy, hj, _, hmin⟩ := h
  obtain ⟨x, hs, _, _⟩ := singleton_extraction acc t 1 zero_le_one (le_refl 1)
    (le_trans hty (full_value_le_one acc y hy)) hj.1
  have s1 : StandaloneRate acc y t 1 := ⟨zero_le_one, le_refl 1, x, hs, by linarith⟩
  exact hmin 1 (hlow H A acc y t 1 hy.1 s1)

/-! ### Admissible targets x < t ≤ y -/

private theorem cp_single_mono {H A : Type} (acc : H → A → Bool) (x t : ℝ) (htx : t ≤ x)
    (hs : SingletonRate acc x) : SingletonRate acc t := by
  obtain ⟨K, instK, m, pick, hm, total, h⟩ := hs
  exact cp_single_intro acc t m pick hm total (fun s => le_trans htx (h s))

/-- The least joint rate is positive exactly when the target exceeds the optimal singleton
guarantee x. -/
theorem joint_rate_pos_iff {H A : Type} (acc : H → A → Bool) (x t j : ℝ)
    (hs : SingletonRate acc x) (hmax : ∀ z : ℝ, SingletonRate acc z → z ≤ x) (ht : t ≤ 1)
    (hj : LeastRate (JointRate acc t) j) : Iff (0 < j) (x < t) := by
  have hunit := joint_rate_unit acc t j hj.1
  refine Iff.intro (fun hj0 => ?_) (fun hxt => ?_)
  · refine not_le.mp (fun htx => ?_)
    have h0 : JointRate acc t 0 := cp_single_joint acc t (cp_single_mono acc x t htx hs)
    have h1 : j ≤ 0 := hj.2 0 h0
    linarith
  · refine not_le.mp (fun hle => ?_)
    have hzero : j = 0 := le_antisymm hle hunit.1
    have h00 : JointRate acc t j := hj.1
    rw [hzero] at h00
    obtain ⟨z, hz, hz1, _⟩ :=
      singleton_extraction acc t 0 (le_refl 0) zero_le_one ht h00
    have hzx : z ≤ x := hmax z hz
    linarith

/-- Universal half of the frontier on the admissible range. Every finite instance with a
state and an action has an optimal singleton guarantee x and an optimal full-purchase
guarantee y. For x < t ≤ y the least joint rate j is positive, the least standalone rate is
(t - x) / (y - x), stated without division, and it is at most j (2 - j), strictly when
j < 1. The least single-lottery and committed rates lie between j and that rate. -/
theorem admissible_instance_optima {H A : Type} [Fintype H] [Fintype A]
    (acc : H → A → Bool) (h0 : H) (a0 : A) :
    ∃ x : ℝ, ∃ y : ℝ, (SingletonRate acc x ∧ ∀ z : ℝ, SingletonRate acc z → z ≤ x) ∧
      FullValue acc y ∧ ∀ t : ℝ, x < t → t ≤ y →
      ∃ j : ℝ, ∃ qc : ℝ, ∃ qr : ℝ, ∃ qs : ℝ, 0 < j ∧
        LeastRate (JointRate acc t) j ∧ LeastRate (CommittedRate acc y t) qc ∧
        LeastRate (RefitRate acc y t) qr ∧ LeastRate (StandaloneRate acc y t) qs ∧
        j ≤ qc ∧ qc ≤ qr ∧ qr ≤ qs ∧ qs * (y - x) = t - x ∧ qs ≤ j * (2 - j) ∧
        (j < 1 → qs < j * (2 - j)) := by
  obtain ⟨x, hs, hmax⟩ := exists_singleton_value acc h0 a0
  obtain ⟨y, hy, hall⟩ := finite_instance_optima acc h0 a0
  refine ⟨x, y, ⟨hs, hmax⟩, hy, fun t hxt hty => ?_⟩
  obtain ⟨j, qc, qr, qs, hj, hqc, hqr, hqs, h1, h2, h3, h4, h5⟩ := hall t hty
  have ht1 : t ≤ 1 := le_trans hty (full_value_le_one acc y hy)
  have hj0 : 0 < j := (joint_rate_pos_iff acc x t j hs hmax ht1 hj).mpr hxt
  have hxy : x < y := lt_of_lt_of_le hxt hty
  have hd : 0 < y - x := by linarith
  obtain ⟨q, hq, _⟩ := cp_quot (t - x) (y - x) hd
  have hv := standalone_value acc x y t q hs hmax hxy (le_of_lt hxt) hty hq
  have hqe : qs = q := le_antisymm (hqs.2 q hv.1) (hv.2 qs hqs.1)
  have hval : qs * (y - x) = t - x := by
    rw [hqe]
    exact hq
  exact ⟨j, qc, qr, qs, hj0, hj, hqc, hqr, hqs, h1, h2, h3, hval, h4,
    fun hj1 => h5 hj0 hj1⟩

/-! ### Ratio and absolute saving at half joint purchase -/

/-- At joint rate 1/2 the absolute saving q0 - 1/2 has least upper bound 1/4 and the ratio
of q0 to 1/2 has least upper bound 3/2. Neither bound is attained. The ratio is stated
without division. -/
theorem half_rate_saving_ratio :
    (∀ t q0 : ℝ, FrontierInstance t (1 / 2) q0 →
      q0 - 1 / 2 < 1 / 4 ∧ q0 < 3 / 2 * (1 / 2)) ∧
    (∀ c : ℝ, (∀ q0 : ℝ, FrontierInstance ((1 + 1 / 2) / 2) (1 / 2) q0 →
      q0 - 1 / 2 ≤ c) → 1 / 4 ≤ c) ∧
    (∀ c : ℝ, (∀ q0 : ℝ, FrontierInstance ((1 + 1 / 2) / 2) (1 / 2) q0 →
      q0 ≤ c * (1 / 2)) → 3 / 2 ≤ c) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by linarith
  have hone : (1 / 2 : ℝ) < 1 := by linarith
  refine ⟨fun t q0 h => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have h1 := frontier_instance_lt t (1 / 2) q0 hhalf hone h
    exact ⟨by linarith, by linarith⟩
  · have h1 := sharp_half_rate.2 (c + 1 / 2) (fun q0 h => by linarith [hc q0 h])
    linarith
  · have h1 := sharp_half_rate.2 (c * (1 / 2)) hc
    linarith

end SharpRefitFrontier
