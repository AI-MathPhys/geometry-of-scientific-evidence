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
Reduced-form certificate for the fixed-bit compatibility separation.

Eight labels L0..L3, R0..R3; a deterministic binary partition is eight bits.
The exhaustive certificate below drives the real-valued policy bounds.
-/

namespace FixedBit

/- Local forms of the two conditional rewriting rules. Inside this namespace they take precedence
over the deprecated root names, whose warnings filled the compiler output of the last build. -/
theorem if_pos {c : Prop} {inst : Decidable c} (hc : c) {A : Type} {x y : A} :
    (if c then x else y) = x := by
  simp [hc]

theorem if_neg {c : Prop} {inst : Decidable c} (hc : ¬ c) {A : Type} {x y : A} :
    (if c then x else y) = y := by
  simp [hc]

/-- Indicator that an edge is uncut (both endpoints receive the same bit). -/
def unc (a b : Bool) : Nat := if a = b then 1 else 0

/-- Number of uncut cross edges {L_i,R_i}, {L_i,R_(i+1)}. -/
def C (l0 l1 l2 l3 r0 r1 r2 r3 : Bool) : Nat :=
  unc l0 r0 + unc l0 r1 + unc l1 r1 + unc l1 r2 + unc l2 r2 + unc l2 r3 + unc l3 r3 + unc l3 r0

/-- Number of uncut cycle edges {G_i,G_(i+1)}. -/
def D (l0 l1 l2 l3 r0 r1 r2 r3 : Bool) : Nat :=
  unc l0 l1 + unc l1 l2 + unc l2 l3 + unc l3 l0 + unc r0 r1 + unc r1 r2 + unc r2 r3 + unc r3 r0

/-- Section 3: triangle bound, parity of C, full-review bound 20/160 = 1/8, and
every partition with 160 * (full-review mean bound) <= 21 (hence every partition
within 0.01 of 1/8, since 0.135 * 160 = 21.6) has C = 4 and D = 0. -/
theorem certificate (l0 l1 l2 l3 r0 r1 r2 r3 : Bool) :
    8 ≤ 2 * C l0 l1 l2 l3 r0 r1 r2 r3 + D l0 l1 l2 l3 r0 r1 r2 r3 ∧
    C l0 l1 l2 l3 r0 r1 r2 r3 % 2 = 0 ∧
    20 ≤ 5 * C l0 l1 l2 l3 r0 r1 r2 r3 + 3 * D l0 l1 l2 l3 r0 r1 r2 r3 ∧
    (22 ≤ 5 * C l0 l1 l2 l3 r0 r1 r2 r3 + 3 * D l0 l1 l2 l3 r0 r1 r2 r3 ∨
      (C l0 l1 l2 l3 r0 r1 r2 r3 = 4 ∧ D l0 l1 l2 l3 r0 r1 r2 r3 = 0)) := by
  cases l0 <;> cases l1 <;> cases l2 <;> cases l3 <;>
    cases r0 <;> cases r1 <;> cases r2 <;> cases r3 <;> decide

/-- The parity partition is eligible: four uncut cross edges, no uncut cycle edge. -/
theorem parity_eligible :
    C false true false true false true false true = 4 ∧
    D false true false true false true false true = 0 := by decide

/-! ## End-to-end eight-class model

Real-valued probability model with H = Y. The policy class has one label partition fixed
across observations, observation-dependent review probabilities in [0,1], and arbitrary
randomized free and paid decoders with compulsory completion. -/

/-- Observation `e` is compatible with exactly the two labels `u e` and `v e`, which
produce it with joint masses `a e` and `b e`. -/
structure PairLaw (H O : Type) where
  u : O → H
  v : O → H
  a : O → ℝ
  b : O → ℝ
  distinct : ∀ e, u e ≠ v e
  a_pos : ∀ e, 0 < a e
  b_pos : ∀ e, 0 < b e

/-- One fixed binary partition `bit`, routing `route`, and two normalized decoders. -/
structure Policy (H O : Type) [Fintype H] where
  bit : H → Bool
  route : O → ℝ
  free : O → H → ℝ
  paid : O → Bool → H → ℝ
  route_nonneg : ∀ e, 0 ≤ route e
  route_le : ∀ e, route e ≤ 1
  free_nonneg : ∀ e h, 0 ≤ free e h
  free_sum : ∀ e, ∑ h, free e h = 1
  paid_nonneg : ∀ e z h, 0 ≤ paid e z h
  paid_sum : ∀ e z, ∑ h, paid e z h = 1

/-- Joint mass of label `h` and observation `e`. -/
noncomputable def PairLaw.joint {H O : Type} [DecidableEq H] (L : PairLaw H O)
    (h : H) (e : O) : ℝ :=
  (if h = L.u e then L.a e else 0) + (if h = L.v e then L.b e else 0)

noncomputable def PairLaw.prior {H O : Type} [DecidableEq H] [Fintype O] (L : PairLaw H O)
    (h : H) : ℝ :=
  ∑ e, L.joint h e

/-- Probability of returning the true label `h` after observation `e`. -/
noncomputable def Policy.hit {H O : Type} [Fintype H] (p : Policy H O) (e : O) (h : H) : ℝ :=
  (1 - p.route e) * p.free e h + p.route e * p.paid e (p.bit h) h

noncomputable def missMass {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    (L : PairLaw H O) (p : Policy H O) (h : H) : ℝ :=
  ∑ e, L.joint h e * (1 - p.hit e h)

noncomputable def classErr {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    (L : PairLaw H O) (p : Policy H O) (h : H) : ℝ :=
  missMass L p h / L.prior h

noncomputable def meanErr {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    (L : PairLaw H O) (p : Policy H O) : ℝ :=
  ∑ h, missMass L p h

noncomputable def reviewRate {H O : Type} [Fintype H] [Fintype O]
    (L : PairLaw H O) (p : Policy H O) : ℝ :=
  ∑ e, (L.a e + L.b e) * p.route e

theorem pick_sum {H : Type} [Fintype H] [DecidableEq H] (c : H) (K : ℝ) :
    ∑ h, (if h = c then K else 0) = K := by
  simp

theorem miss_eq {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    (L : PairLaw H O) (p : Policy H O) (h : H) :
    missMass L p h =
      ∑ e, ((if h = L.u e then L.a e * (1 - p.hit e (L.u e)) else 0) +
        (if h = L.v e then L.b e * (1 - p.hit e (L.v e)) else 0)) := by
  unfold missMass
  apply Finset.sum_congr rfl
  intro e _
  show ((if h = L.u e then L.a e else 0) + (if h = L.v e then L.b e else 0)) *
    (1 - p.hit e h) = _
  have l1 : (if h = L.u e then L.a e else 0) * (1 - p.hit e h) =
      if h = L.u e then L.a e * (1 - p.hit e (L.u e)) else 0 := by
    by_cases hh : h = L.u e
    · rw [if_pos hh, if_pos hh, ← hh]
    · rw [if_neg hh, if_neg hh, zero_mul]
  have l2 : (if h = L.v e then L.b e else 0) * (1 - p.hit e h) =
      if h = L.v e then L.b e * (1 - p.hit e (L.v e)) else 0 := by
    by_cases hh : h = L.v e
    · rw [if_pos hh, if_pos hh, ← hh]
    · rw [if_neg hh, if_neg hh, zero_mul]
  rw [add_mul, l1, l2]

theorem mean_eq {H O : Type} [Fintype H] [DecidableEq H] [Fintype O]
    (L : PairLaw H O) (p : Policy H O) :
    meanErr L p =
      ∑ e, (L.a e * (1 - p.hit e (L.u e)) + L.b e * (1 - p.hit e (L.v e))) := by
  unfold meanErr
  rw [Finset.sum_congr rfl (fun h _ => miss_eq L p h), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib, pick_sum, pick_sum]

/-- Two distinct labels share at most unit decoding mass. -/
theorem pair_mass {H : Type} [Fintype H] [DecidableEq H] (f : H → ℝ) (hf : ∀ h, 0 ≤ f h)
    (hs : ∑ h, f h = 1) {i j : H} (hij : i ≠ j) : f i + f j ≤ 1 := by
  have hb : ∀ h : H, (if h = i then f i else 0) + (if h = j then f j else 0) ≤ f h := by
    intro h
    by_cases h1 : h = i
    · have h2 : ¬ h = j := fun h3 => hij (h1.symm.trans h3)
      rw [if_pos h1, if_neg h2, add_zero]
      exact le_of_eq (congrArg f h1.symm)
    · rw [if_neg h1, zero_add]
      by_cases h2 : h = j
      · rw [if_pos h2]
        exact le_of_eq (congrArg f h2.symm)
      · rw [if_neg h2]
        exact hf h
  have e : ∑ h : H, ((if h = i then f i else 0) + (if h = j then f j else 0)) = f i + f j := by
    rw [Finset.sum_add_distrib, pick_sum, pick_sum]
  have hle : ∑ h : H, ((if h = i then f i else 0) + (if h = j then f j else 0)) ≤ ∑ h, f h :=
    Finset.sum_le_sum (fun h _ => hb h)
  rw [e, hs] at hle
  exact hle

theorem edge_weigh (m a b x y : ℝ) (hm : 0 ≤ m) (ha : m ≤ a) (hb : m ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) : m ≤ a * (1 - x) + b * (1 - y) := by
  have e : a * (1 - x) + b * (1 - y) - m =
      (a - m) * (1 - x) + (b - m) * (1 - y) + m * (1 - (x + y)) := by
    first | linarith | grind
  refine sub_nonneg.mp ?_
  show 0 ≤ a * (1 - x) + b * (1 - y) - m
  rw [e]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (by linarith))
    (mul_nonneg (sub_nonneg.mpr hb) (by linarith))) (mul_nonneg hm (by linarith))

theorem edge_mix (a b r fu fv gu gv m c : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (hF : m ≤ a * (1 - fu) + b * (1 - fv)) (hG : c ≤ a * (1 - gu) + b * (1 - gv)) :
    (1 - r) * m + r * c ≤
      a * (1 - ((1 - r) * fu + r * gu)) + b * (1 - ((1 - r) * fv + r * gv)) := by
  have e : a * (1 - ((1 - r) * fu + r * gu)) + b * (1 - ((1 - r) * fv + r * gv)) -
      ((1 - r) * m + r * c) =
      (1 - r) * (a * (1 - fu) + b * (1 - fv) - m) +
        r * (a * (1 - gu) + b * (1 - gv) - c) := by
    first | linarith | grind
  refine sub_nonneg.mp ?_
  show 0 ≤ a * (1 - ((1 - r) * fu + r * gu)) + b * (1 - ((1 - r) * fv + r * gv)) -
      ((1 - r) * m + r * c)
  rw [e]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr hF))
    (mul_nonneg r0 (sub_nonneg.mpr hG))

/-- Central per-observation inequality: whatever the randomized decoders do, the error mass
is at least the smaller endpoint mass times one minus the informative review rate. -/
theorem edge_bound {H O : Type} [Fintype H] [DecidableEq H] (L : PairLaw H O)
    (p : Policy H O) (e : O) (m : ℝ) (hm : 0 ≤ m) (ha : m ≤ L.a e) (hb : m ≤ L.b e) :
    m * (1 - p.route e * (1 - ((unc (p.bit (L.u e)) (p.bit (L.v e)) : ℕ) : ℝ))) ≤
      L.a e * (1 - p.hit e (L.u e)) + L.b e * (1 - p.hit e (L.v e)) := by
  have r0 := p.route_nonneg e
  have r1 := p.route_le e
  have hF := edge_weigh m (L.a e) (L.b e) (p.free e (L.u e)) (p.free e (L.v e)) hm ha hb
    (p.free_nonneg e _) (p.free_nonneg e _)
    (pair_mass (p.free e) (p.free_nonneg e) (p.free_sum e) (L.distinct e))
  have gu := p.paid_nonneg e (p.bit (L.u e)) (L.u e)
  have gv := p.paid_nonneg e (p.bit (L.v e)) (L.v e)
  have su := pair_mass (p.paid e (p.bit (L.u e))) (p.paid_nonneg e _) (p.paid_sum e _)
    (L.distinct e)
  by_cases hc : p.bit (L.u e) = p.bit (L.v e)
  · have hv : p.paid e (p.bit (L.u e)) (L.v e) = p.paid e (p.bit (L.v e)) (L.v e) := by
      rw [hc]
    rw [hv] at su
    have hG := edge_weigh m (L.a e) (L.b e) (p.paid e (p.bit (L.u e)) (L.u e))
      (p.paid e (p.bit (L.v e)) (L.v e)) hm ha hb gu gv su
    have h : (1 - p.route e) * m + p.route e * m ≤
        L.a e * (1 - p.hit e (L.u e)) + L.b e * (1 - p.hit e (L.v e)) :=
      edge_mix (L.a e) (L.b e) (p.route e) (p.free e (L.u e)) (p.free e (L.v e))
        (p.paid e (p.bit (L.u e)) (L.u e)) (p.paid e (p.bit (L.v e)) (L.v e)) m m r0 r1 hF hG
    have hU : unc (p.bit (L.u e)) (p.bit (L.v e)) = 1 := by
      unfold unc
      rw [if_pos hc]
    have e3 : m * (1 - p.route e * (1 - 1)) = (1 - p.route e) * m + p.route e * m := by
      first | linarith | grind
    have e4 : ((unc (p.bit (L.u e)) (p.bit (L.v e)) : ℕ) : ℝ) = 1 := by
      simp [hU]
    rw [e4, e3]
    exact h
  · have sv := pair_mass (p.paid e (p.bit (L.v e))) (p.paid_nonneg e _) (p.paid_sum e _)
      (L.distinct e)
    have nu := p.paid_nonneg e (p.bit (L.u e)) (L.v e)
    have nv := p.paid_nonneg e (p.bit (L.v e)) (L.u e)
    have hG : (0 : ℝ) ≤ L.a e * (1 - p.paid e (p.bit (L.u e)) (L.u e)) +
        L.b e * (1 - p.paid e (p.bit (L.v e)) (L.v e)) :=
      add_nonneg (mul_nonneg (le_of_lt (L.a_pos e)) (by linarith))
        (mul_nonneg (le_of_lt (L.b_pos e)) (by linarith))
    have h : (1 - p.route e) * m + p.route e * 0 ≤
        L.a e * (1 - p.hit e (L.u e)) + L.b e * (1 - p.hit e (L.v e)) :=
      edge_mix (L.a e) (L.b e) (p.route e) (p.free e (L.u e)) (p.free e (L.v e))
        (p.paid e (p.bit (L.u e)) (L.u e)) (p.paid e (p.bit (L.v e)) (L.v e)) m 0 r0 r1 hF hG
    have hU : unc (p.bit (L.u e)) (p.bit (L.v e)) = 0 := by
      unfold unc
      rw [if_neg hc]
    have e3 : m * (1 - p.route e * (1 - 0)) = (1 - p.route e) * m + p.route e * 0 := by
      first | linarith | grind
    have e4 : ((unc (p.bit (L.u e)) (p.bit (L.v e)) : ℕ) : ℝ) = 0 := by
      simp [hU]
    rw [e4, e3]
    exact h

theorem mean_lower {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] (L : PairLaw H O)
    (p : Policy H O) (m : O → ℝ) (hm : ∀ e, 0 ≤ m e) (ha : ∀ e, m e ≤ L.a e)
    (hb : ∀ e, m e ≤ L.b e) :
    ∑ e, m e * (1 - p.route e * (1 - ((unc (p.bit (L.u e)) (p.bit (L.v e)) : ℕ) : ℝ))) ≤
      meanErr L p := by
  rw [mean_eq]
  exact Finset.sum_le_sum (fun e _ => edge_bound L p e (m e) (hm e) (ha e) (hb e))

/-- Worst-class error dominates mean error. -/
theorem mean_le_worst {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] (L : PairLaw H O)
    (p : Policy H O) (t : ℝ) (hpos : ∀ h, 0 < L.prior h) (htot : ∑ h, L.prior h = 1)
    (ht : ∀ h, classErr L p h ≤ t) : meanErr L p ≤ t := by
  have hb : ∀ h, missMass L p h ≤ t * L.prior h := by
    intro h
    have h1 := ht h
    unfold classErr at h1
    have hp := hpos h
    first | exact (div_le_iff₀ hp).mp h1 | grind
  have e : ∑ h, t * L.prior h = t := by
    rw [← Finset.mul_sum, htot, mul_one]
  have hsum : ∑ h, missMass L p h ≤ ∑ h, t * L.prior h :=
    Finset.sum_le_sum (fun h _ => hb h)
  rw [e] at hsum
  exact hsum

/-! ### Decoders supported on the two compatible labels -/

noncomputable def pairDec {H : Type} [DecidableEq H] (i j : H) (x : ℝ) (h : H) : ℝ :=
  (if h = i then x else 0) + (if h = j then 1 - x else 0)

theorem pick_nonneg (c : Prop) [Decidable c] (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (if c then x else 0) := by
  by_cases hc : c <;> simp [hc, hx]

theorem pairDec_nonneg {H : Type} [DecidableEq H] (i j : H) (x : ℝ) (h0 : 0 ≤ x)
    (h1 : x ≤ 1) (h : H) : 0 ≤ pairDec i j x h := by
  unfold pairDec
  exact add_nonneg (pick_nonneg _ _ h0) (pick_nonneg _ _ (sub_nonneg.mpr h1))

theorem pairDec_sum {H : Type} [Fintype H] [DecidableEq H] (i j : H) (x : ℝ) :
    ∑ h, pairDec i j x h = 1 := by
  unfold pairDec
  rw [Finset.sum_add_distrib, pick_sum, pick_sum]
  first | linarith | grind

theorem pairDec_left {H : Type} [DecidableEq H] (i j : H) (x : ℝ) (hij : i ≠ j) :
    pairDec i j x i = x := by
  unfold pairDec
  rw [if_pos (rfl : i = i), if_neg hij, add_zero]

theorem pairDec_right {H : Type} [DecidableEq H] (i j : H) (x : ℝ) (hij : i ≠ j) :
    pairDec i j x j = 1 - x := by
  unfold pairDec
  rw [if_neg (Ne.symm hij), if_pos (rfl : j = j), zero_add]

theorem param_bounds (c d : Prop) [Decidable c] [Decidable d] (x : ℝ) (h0 : 0 ≤ x)
    (h1 : x ≤ 1) :
    0 ≤ (if c then x else if d then (1 : ℝ) else 0) ∧
      (if c then x else if d then (1 : ℝ) else 0) ≤ 1 := by
  by_cases hc : c
  · rw [if_pos hc]
    exact ⟨h0, h1⟩
  · rw [if_neg hc]
    by_cases hd : d
    · rw [if_pos hd]
      exact ⟨zero_le_one, le_refl 1⟩
    · rw [if_neg hd]
      exact ⟨le_refl 0, zero_le_one⟩

/-- Guess `u e` with probability `x e` whenever the bit is absent or uninformative, and
decode perfectly when the bit separates the two labels. -/
noncomputable def bayesPolicy {H O : Type} [Fintype H] [DecidableEq H] (L : PairLaw H O)
    (s : H → Bool) (r x : O → ℝ) (r0 : ∀ e, 0 ≤ r e) (r1 : ∀ e, r e ≤ 1)
    (x0 : ∀ e, 0 ≤ x e) (x1 : ∀ e, x e ≤ 1) : Policy H O :=
  ⟨s, r, fun e => pairDec (L.u e) (L.v e) (x e),
    fun e z => pairDec (L.u e) (L.v e)
      (if s (L.u e) = s (L.v e) then x e else if z = s (L.u e) then (1 : ℝ) else 0),
    r0, r1,
    fun e h => pairDec_nonneg (L.u e) (L.v e) _ (x0 e) (x1 e) h,
    fun e => pairDec_sum (L.u e) (L.v e) _,
    fun e z h => pairDec_nonneg (L.u e) (L.v e) _
      (param_bounds (s (L.u e) = s (L.v e)) (z = s (L.u e)) (x e) (x0 e) (x1 e)).1
      (param_bounds (s (L.u e) = s (L.v e)) (z = s (L.u e)) (x e) (x0 e) (x1 e)).2 h,
    fun e z => pairDec_sum (L.u e) (L.v e) _⟩

theorem bayes_left {H O : Type} [Fintype H] [DecidableEq H] (L : PairLaw H O)
    (s : H → Bool) (r x : O → ℝ) (r0 : ∀ e, 0 ≤ r e) (r1 : ∀ e, r e ≤ 1)
    (x0 : ∀ e, 0 ≤ x e) (x1 : ∀ e, x e ≤ 1) (e : O) :
    1 - (bayesPolicy L s r x r0 r1 x0 x1).hit e (L.u e) =
      (1 - x e) * (if s (L.u e) = s (L.v e) then (1 : ℝ) else 1 - r e) := by
  have h : (bayesPolicy L s r x r0 r1 x0 x1).hit e (L.u e) =
      (1 - r e) * pairDec (L.u e) (L.v e) (x e) (L.u e) +
        r e * pairDec (L.u e) (L.v e)
          (if s (L.u e) = s (L.v e) then x e else
            if s (L.u e) = s (L.u e) then (1 : ℝ) else 0) (L.u e) := rfl
  rw [h, pairDec_left _ _ _ (L.distinct e), pairDec_left _ _ _ (L.distinct e)]
  by_cases hc : s (L.u e) = s (L.v e)
  · rw [if_pos hc, if_pos hc]
    first | linarith | grind
  · rw [if_neg hc, if_neg hc, if_pos (rfl : s (L.u e) = s (L.u e))]
    first | linarith | grind

theorem bayes_right {H O : Type} [Fintype H] [DecidableEq H] (L : PairLaw H O)
    (s : H → Bool) (r x : O → ℝ) (r0 : ∀ e, 0 ≤ r e) (r1 : ∀ e, r e ≤ 1)
    (x0 : ∀ e, 0 ≤ x e) (x1 : ∀ e, x e ≤ 1) (e : O) :
    1 - (bayesPolicy L s r x r0 r1 x0 x1).hit e (L.v e) =
      x e * (if s (L.u e) = s (L.v e) then (1 : ℝ) else 1 - r e) := by
  have h : (bayesPolicy L s r x r0 r1 x0 x1).hit e (L.v e) =
      (1 - r e) * pairDec (L.u e) (L.v e) (x e) (L.v e) +
        r e * pairDec (L.u e) (L.v e)
          (if s (L.u e) = s (L.v e) then x e else
            if s (L.v e) = s (L.u e) then (1 : ℝ) else 0) (L.v e) := rfl
  rw [h, pairDec_right _ _ _ (L.distinct e), pairDec_right _ _ _ (L.distinct e)]
  by_cases hc : s (L.u e) = s (L.v e)
  · rw [if_pos hc, if_pos hc]
    first | linarith | grind
  · have hc' : ¬ s (L.v e) = s (L.u e) := fun h' => hc h'.symm
    rw [if_neg hc, if_neg hc', if_neg hc]
    first | linarith | grind

theorem pick_cast (c : Prop) [Decidable c] (m : ℕ) (K : ℝ) :
    (if c then (m : ℝ) / K else 0) = ((if c then m else 0 : ℕ) : ℝ) / K := by
  by_cases hc : c <;> simp [hc]

/-- Convert a class sum with rational entries into a natural-number table. -/
theorem table_sum {H O : Type} [Fintype O] [DecidableEq H] (u v : O → H) (f g : O → ℝ)
    (m n : O → ℕ) (K : ℝ) (hf : ∀ e, f e = (m e : ℝ) / K) (hg : ∀ e, g e = (n e : ℝ) / K)
    (h : H) (T : ℕ)
    (hT : ∑ e, ((if h = u e then m e else 0) + (if h = v e then n e else 0)) = T) :
    ∑ e, ((if h = u e then f e else 0) + (if h = v e then g e else 0)) = (T : ℝ) / K := by
  rw [← hT, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  show (if h = u e then f e else 0) + (if h = v e then g e else 0) =
    (((if h = u e then m e else 0) + (if h = v e then n e else 0) : ℕ) : ℝ) / K
  rw [hf e, hg e, pick_cast (h = u e) (m e) K, pick_cast (h = v e) (n e) K, Nat.cast_add,
    add_div]

/-! ### The eight-class law

Labels 0..3 are L0..L3 and labels 4..7 are R0..R3. Observation `(false, i)` is the cross edge
and `(true, i)` the cycle edge, in the order used by `C` and `D`. -/

def eightU (e : Bool × Fin 8) : Fin 8 :=
  if e.1 then e.2 else ⟨e.2.val / 2, by
    have h := e.2.isLt
    omega⟩

def eightV (e : Bool × Fin 8) : Fin 8 :=
  if e.1 then ⟨4 * (e.2.val / 4) + (e.2.val + 1) % 4, by
    have h := e.2.isLt
    omega⟩
  else ⟨4 + ((e.2.val + 1) / 2) % 4, by
    have h := e.2.isLt
    omega⟩

/-- Endpoint masses in units of 1/160: cycle observations carry 7 and 3, cross observations
carry 5 and 5. -/
def rowA (e : Bool × Fin 8) : ℕ := if e.1 then 7 else 5

def rowB (e : Bool × Fin 8) : ℕ := if e.1 then 3 else 5

noncomputable def eightA (e : Bool × Fin 8) : ℝ := (rowA e : ℝ) / 160

noncomputable def eightB (e : Bool × Fin 8) : ℝ := (rowB e : ℝ) / 160

theorem rowA_cycle (e : Bool × Fin 8) (h : e.1 = true) : (rowA e : ℝ) = 7 := by
  simp [rowA, h]

theorem rowA_cross (e : Bool × Fin 8) (h : ¬ e.1 = true) : (rowA e : ℝ) = 5 := by
  simp [rowA, h]

theorem rowB_cycle (e : Bool × Fin 8) (h : e.1 = true) : (rowB e : ℝ) = 3 := by
  simp [rowB, h]

theorem rowB_cross (e : Bool × Fin 8) (h : ¬ e.1 = true) : (rowB e : ℝ) = 5 := by
  simp [rowB, h]

/-- Check a statement about eight labels or edges one index at a time. -/
theorem forall8 (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i := by
  intro i
  have hi := i.isLt
  by_cases c0 : i.val = 0
  · have e : i = 0 := Fin.ext c0
    rw [e]
    exact h0
  by_cases c1 : i.val = 1
  · have e : i = 1 := Fin.ext c1
    rw [e]
    exact h1
  by_cases c2 : i.val = 2
  · have e : i = 2 := Fin.ext c2
    rw [e]
    exact h2
  by_cases c3 : i.val = 3
  · have e : i = 3 := Fin.ext c3
    rw [e]
    exact h3
  by_cases c4 : i.val = 4
  · have e : i = 4 := Fin.ext c4
    rw [e]
    exact h4
  by_cases c5 : i.val = 5
  · have e : i = 5 := Fin.ext c5
    rw [e]
    exact h5
  by_cases c6 : i.val = 6
  · have e : i = 6 := Fin.ext c6
    rw [e]
    exact h6
  have c7 : i.val = 7 := by omega
  have e : i = 7 := Fin.ext c7
  rw [e]
  exact h7

theorem cross_distinct : ∀ i : Fin 8, eightU (false, i) ≠ eightV (false, i) :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem cycle_distinct : ∀ i : Fin 8, eightU (true, i) ≠ eightV (true, i) :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem eight_distinct : ∀ e, eightU e ≠ eightV e := by
  intro e
  obtain ⟨k, i⟩ := e
  cases k
  · exact cross_distinct i
  · exact cycle_distinct i

theorem eightA_pos : ∀ e, 0 < eightA e := by
  intro e
  unfold eightA
  by_cases h : e.1 = true
  · have a := rowA_cycle e h
    linarith
  · have a := rowA_cross e h
    linarith

theorem eightB_pos : ∀ e, 0 < eightB e := by
  intro e
  unfold eightB
  by_cases h : e.1 = true
  · have b := rowB_cycle e h
    linarith
  · have b := rowB_cross e h
    linarith

noncomputable def eightLaw : PairLaw (Fin 8) (Bool × Fin 8) :=
  ⟨eightU, eightV, eightA, eightB, eight_distinct, eightA_pos, eightB_pos⟩

/-- Every observation has marginal probability 1/16. -/
theorem eight_marg : ∀ e, eightA e + eightB e = 1 / 16 := by
  intro e
  unfold eightA eightB
  by_cases h : e.1 = true
  · have a := rowA_cycle e h
    have b := rowB_cycle e h
    linarith
  · have a := rowA_cross e h
    have b := rowB_cross e h
    linarith

theorem rowA_eq : ∀ e, eightA e = (rowA e : ℝ) / 160 := by
  intro e
  rfl

theorem rowB_eq : ∀ e, eightB e = (rowB e : ℝ) / 160 := by
  intro e
  rfl

theorem sum8 {M : Type} [AddCommMonoid M] (f : Fin 8 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  first
    | exact Fin.sum_univ_eight f
    | exact (rfl : ∑ i, f i =
        f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0)))))))).trans
          (by simp only [add_zero, add_assoc])

theorem const8 (c : ℝ) : (∑ _i : Fin 8, c) = 8 * c := by
  rw [sum8]
  first | linarith | grind

theorem lin8 (c d : ℝ) (f : Fin 8 → ℝ) :
    (∑ i, (c - f i * d)) = 8 * c - (∑ i, f i) * d := by
  rw [Finset.sum_sub_distrib, const8, ← Finset.sum_mul]

theorem sum_kind {M : Type} [AddCommMonoid M] (F : Bool × Fin 8 → M) :
    (∑ e, F e) = (∑ i, F (false, i)) + (∑ i, F (true, i)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  exact add_comm _ _

/-- Explicit sixteen-term form of a natural-number sum over observations. -/
def sum16 (f : Bool × Fin 8 → ℕ) : ℕ :=
  (f (false, 0) + f (false, 1) + f (false, 2) + f (false, 3) +
    f (false, 4) + f (false, 5) + f (false, 6) + f (false, 7)) +
  (f (true, 0) + f (true, 1) + f (true, 2) + f (true, 3) +
    f (true, 4) + f (true, 5) + f (true, 6) + f (true, 7))

theorem sum16_eq (f : Bool × Fin 8 → ℕ) : ∑ e, f e = sum16 f := by
  have h := sum_kind f
  rw [sum8, sum8] at h
  exact h

theorem row_table : ∀ h : Fin 8, ∑ e : Bool × Fin 8,
    ((if h = eightU e then rowA e else 0) + (if h = eightV e then rowB e else 0)) = 20 := by
  intro h
  refine (sum16_eq _).trans ?_
  revert h
  exact forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The label prior is uniform, so the conditional rows are normalized. -/
theorem eight_prior (h : Fin 8) : eightLaw.prior h = 1 / 8 := by
  have t := table_sum eightU eightV eightA eightB rowA rowB 160 rowA_eq rowB_eq h 20 (row_table h)
  have e : eightLaw.prior h = ((20 : ℕ) : ℝ) / 160 := t
  have c : ((20 : ℕ) : ℝ) = 20 := by simp
  rw [e, c]
  linarith

theorem eight_mean_le (p : Policy (Fin 8) (Bool × Fin 8)) (t : ℝ)
    (ht : ∀ h, classErr eightLaw p h ≤ t) : meanErr eightLaw p ≤ t := by
  have hpos : ∀ h, 0 < eightLaw.prior h := by
    intro h
    rw [eight_prior]
    linarith
  have htot : ∑ h, eightLaw.prior h = 1 := by
    rw [Finset.sum_congr rfl (fun h _ => eight_prior h), const8]
    linarith
  exact mean_le_worst eightLaw p t hpos htot ht

/-! ### Lower bounds for every real-valued policy -/

/-- The smaller endpoint mass of each observation. -/
noncomputable def eightMin (e : Bool × Fin 8) : ℝ := (rowB e : ℝ) / 160

theorem eightMin_nonneg : ∀ e, 0 ≤ eightMin e := by
  intro e
  have h : (0 : ℝ) ≤ (rowB e : ℝ) := Nat.cast_nonneg _
  unfold eightMin
  linarith

theorem eightMin_le_a : ∀ e, eightMin e ≤ eightA e := by
  intro e
  unfold eightMin eightA
  by_cases h : e.1 = true
  · have a := rowA_cycle e h
    have b := rowB_cycle e h
    linarith
  · have a := rowA_cross e h
    have b := rowB_cross e h
    linarith

theorem eightMin_le_b : ∀ e, eightMin e ≤ eightB e := by
  intro e
  exact le_refl (eightB e)

theorem eightMin_cross (i : Fin 8) : eightMin (false, i) = 1 / 32 := by
  have b : (rowB (false, i) : ℝ) = 5 := rowB_cross (false, i) (by simp)
  unfold eightMin
  linarith

theorem eightMin_cycle (i : Fin 8) : eightMin (true, i) = 3 / 160 := by
  have b : (rowB (true, i) : ℝ) = 3 := rowB_cycle (true, i) rfl
  unfold eightMin
  linarith

noncomputable def crossSame (s : Fin 8 → Bool) (i : Fin 8) : ℝ :=
  ((unc (s (eightU (false, i))) (s (eightV (false, i))) : ℕ) : ℝ)

noncomputable def cycleSame (s : Fin 8 → Bool) (i : Fin 8) : ℝ :=
  ((unc (s (eightU (true, i))) (s (eightV (true, i))) : ℕ) : ℝ)

def crossTotal (s : Fin 8 → Bool) : ℕ :=
  C (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)

def cycleTotal (s : Fin 8 → Bool) : ℕ :=
  D (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)

theorem unc_le_one (x y : Bool) : unc x y ≤ 1 := by
  cases x <;> cases y <;> decide

theorem crossSame_nonneg (s : Fin 8 → Bool) (i : Fin 8) : 0 ≤ crossSame s i := by
  unfold crossSame
  exact Nat.cast_nonneg _

theorem cycleSame_nonneg (s : Fin 8 → Bool) (i : Fin 8) : 0 ≤ cycleSame s i := by
  unfold cycleSame
  exact Nat.cast_nonneg _

theorem crossSame_le (s : Fin 8 → Bool) (i : Fin 8) : crossSame s i ≤ 1 := by
  unfold crossSame
  have h : ((unc (s (eightU (false, i))) (s (eightV (false, i))) : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (unc_le_one _ _)
  rw [Nat.cast_one] at h
  exact h

theorem crossSame_sum (s : Fin 8 → Bool) : (∑ i, crossSame s i) = (crossTotal s : ℝ) := by
  have h : ∑ i : Fin 8, unc (s (eightU (false, i))) (s (eightV (false, i))) =
      crossTotal s := by
    rw [sum8]
    first
      | rfl
      | simp [crossTotal, C, eightU, eightV]
  unfold crossSame
  rw [← Nat.cast_sum, h]

theorem cycleSame_sum (s : Fin 8 → Bool) : (∑ i, cycleSame s i) = (cycleTotal s : ℝ) := by
  have h : ∑ i : Fin 8, unc (s (eightU (true, i))) (s (eightV (true, i))) =
      cycleTotal s := by
    rw [sum8]
    first
      | rfl
      | simp [cycleTotal, D, eightU, eightV]
  unfold cycleSame
  rw [← Nat.cast_sum, h]

theorem total_cert (s : Fin 8 → Bool) :
    20 ≤ 5 * crossTotal s + 3 * cycleTotal s ∧
      (5 * crossTotal s + 3 * cycleTotal s ≤ 21 → crossTotal s = 4) := by
  have h := certificate (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
  unfold crossTotal cycleTotal
  constructor
  · omega
  · intro h21
    omega

theorem total_cert_real (s : Fin 8 → Bool) :
    (20 : ℝ) ≤ 5 * (crossTotal s : ℝ) + 3 * (cycleTotal s : ℝ) := by
  have h : ((20 : ℕ) : ℝ) ≤ ((5 * crossTotal s + 3 * cycleTotal s : ℕ) : ℝ) :=
    Nat.cast_le.mpr (total_cert s).1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith

theorem eight_mean (p : Policy (Fin 8) (Bool × Fin 8)) :
    (∑ i : Fin 8, (1 / 32 : ℝ) * (1 - p.route (false, i) * (1 - crossSame p.bit i))) +
      (∑ i : Fin 8, (3 / 160 : ℝ) * (1 - p.route (true, i) * (1 - cycleSame p.bit i))) ≤
      meanErr eightLaw p := by
  have h := mean_lower eightLaw p eightMin eightMin_nonneg eightMin_le_a eightMin_le_b
  rw [sum_kind] at h
  have h1 : ∀ i : Fin 8, (1 / 32 : ℝ) * (1 - p.route (false, i) * (1 - crossSame p.bit i)) =
      eightMin (false, i) * (1 - p.route (false, i) * (1 - crossSame p.bit i)) := by
    intro i
    rw [eightMin_cross]
  have h2 : ∀ i : Fin 8, (3 / 160 : ℝ) * (1 - p.route (true, i) * (1 - cycleSame p.bit i)) =
      eightMin (true, i) * (1 - p.route (true, i) * (1 - cycleSame p.bit i)) := by
    intro i
    rw [eightMin_cycle]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl (fun i _ => h2 i)]
  exact h

theorem eight_rate_split (p : Policy (Fin 8) (Bool × Fin 8)) :
    reviewRate eightLaw p =
      ((∑ i : Fin 8, p.route (false, i)) + (∑ i : Fin 8, p.route (true, i))) / 16 := by
  have h : ∀ e, (eightLaw.a e + eightLaw.b e) * p.route e = p.route e / 16 := by
    intro e
    have hm : eightLaw.a e + eightLaw.b e = 1 / 16 := eight_marg e
    rw [hm]
    first | linarith | grind
  unfold reviewRate
  rw [Finset.sum_congr rfl (fun e _ => h e), ← Finset.sum_div, sum_kind]

theorem term_joint (m r U : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1 / 32) (hr : 0 ≤ r) (hU : 0 ≤ U) :
    m - r * (1 / 32) ≤ m * (1 - r * (1 - U)) := by
  have e : m * (1 - r * (1 - U)) - (m - r * (1 / 32)) =
      r * (1 / 32 - m) + m * (r * U) := by
    first | linarith | grind
  refine sub_nonneg.mp ?_
  show 0 ≤ m * (1 - r * (1 - U)) - (m - r * (1 / 32))
  rw [e]
  exact add_nonneg (mul_nonneg hr (sub_nonneg.mpr hm')) (mul_nonneg hm (mul_nonneg hr hU))

theorem term_cross (r U : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hU : 0 ≤ U) (hU' : U ≤ 1) :
    1 / 32 - r * (3 / 160) - (1 / 80 - U * (1 / 80)) ≤ 1 / 32 * (1 - r * (1 - U)) := by
  have e : 1 / 32 * (1 - r * (1 - U)) - (1 / 32 - r * (3 / 160) - (1 / 80 - U * (1 / 80))) =
      1 / 80 * ((1 - U) * (1 - r)) + 3 / 160 * (r * U) := by
    first | linarith | grind
  refine sub_nonneg.mp ?_
  show 0 ≤ 1 / 32 * (1 - r * (1 - U)) - (1 / 32 - r * (3 / 160) - (1 / 80 - U * (1 / 80)))
  rw [e]
  exact add_nonneg
    (mul_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hU') (sub_nonneg.mpr hr')))
    (mul_nonneg (by linarith) (mul_nonneg hr hU))

theorem term_cycle (r U : ℝ) (hr : 0 ≤ r) (hU : 0 ≤ U) :
    3 / 160 - r * (3 / 160) ≤ 3 / 160 * (1 - r * (1 - U)) := by
  have e : 3 / 160 * (1 - r * (1 - U)) - (3 / 160 - r * (3 / 160)) =
      3 / 160 * (r * U) := by
    first | linarith | grind
  refine sub_nonneg.mp ?_
  show 0 ≤ 3 / 160 * (1 - r * (1 - U)) - (3 / 160 - r * (3 / 160))
  rw [e]
  exact mul_nonneg (by linarith) (mul_nonneg hr hU)

/-- Any partition, any routing, any randomized decoders: mean error is at least
2/5 minus half the review rate. -/
theorem eight_joint_bound (p : Policy (Fin 8) (Bool × Fin 8)) :
    2 / 5 - reviewRate eightLaw p / 2 ≤ meanErr eightLaw p := by
  have h := eight_mean p
  have hr := eight_rate_split p
  have h1 : (∑ i : Fin 8, ((1 / 32 : ℝ) - p.route (false, i) * (1 / 32))) ≤
      ∑ i : Fin 8, (1 / 32 : ℝ) * (1 - p.route (false, i) * (1 - crossSame p.bit i)) :=
    Finset.sum_le_sum (fun i _ => term_joint (1 / 32) (p.route (false, i))
      (crossSame p.bit i) (by linarith) (by linarith) (p.route_nonneg _)
      (crossSame_nonneg p.bit i))
  have h2 : (∑ i : Fin 8, ((3 / 160 : ℝ) - p.route (true, i) * (1 / 32))) ≤
      ∑ i : Fin 8, (3 / 160 : ℝ) * (1 - p.route (true, i) * (1 - cycleSame p.bit i)) :=
    Finset.sum_le_sum (fun i _ => term_joint (3 / 160) (p.route (true, i))
      (cycleSame p.bit i) (by linarith) (by linarith) (p.route_nonneg _)
      (cycleSame_nonneg p.bit i))
  have e1 : (∑ i : Fin 8, ((1 / 32 : ℝ) - p.route (false, i) * (1 / 32))) =
      8 * (1 / 32) - (∑ i : Fin 8, p.route (false, i)) * (1 / 32) :=
    lin8 (1 / 32) (1 / 32) (fun i => p.route (false, i))
  have e2 : (∑ i : Fin 8, ((3 / 160 : ℝ) - p.route (true, i) * (1 / 32))) =
      8 * (3 / 160) - (∑ i : Fin 8, p.route (true, i)) * (1 / 32) :=
    lin8 (3 / 160) (1 / 32) (fun i => p.route (true, i))
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- Retaining the number of uncut cross edges as a variable, mean error is at least
3/10 + C/80 minus 3/10 of the review rate. -/
theorem eight_cross_bound (p : Policy (Fin 8) (Bool × Fin 8)) :
    3 / 10 + (crossTotal p.bit : ℝ) / 80 - 3 / 10 * reviewRate eightLaw p ≤
      meanErr eightLaw p := by
  have h := eight_mean p
  have hr := eight_rate_split p
  have h1 : (∑ i : Fin 8, ((1 / 32 : ℝ) - p.route (false, i) * (3 / 160) -
      (1 / 80 - crossSame p.bit i * (1 / 80)))) ≤
      ∑ i : Fin 8, (1 / 32 : ℝ) * (1 - p.route (false, i) * (1 - crossSame p.bit i)) :=
    Finset.sum_le_sum (fun i _ => term_cross (p.route (false, i)) (crossSame p.bit i)
      (p.route_nonneg _) (p.route_le _) (crossSame_nonneg p.bit i) (crossSame_le p.bit i))
  have h2 : (∑ i : Fin 8, ((3 / 160 : ℝ) - p.route (true, i) * (3 / 160))) ≤
      ∑ i : Fin 8, (3 / 160 : ℝ) * (1 - p.route (true, i) * (1 - cycleSame p.bit i)) :=
    Finset.sum_le_sum (fun i _ => term_cycle (p.route (true, i)) (cycleSame p.bit i)
      (p.route_nonneg _) (cycleSame_nonneg p.bit i))
  have a1 : (∑ i : Fin 8, ((1 / 32 : ℝ) - p.route (false, i) * (3 / 160))) =
      8 * (1 / 32) - (∑ i : Fin 8, p.route (false, i)) * (3 / 160) :=
    lin8 (1 / 32) (3 / 160) (fun i => p.route (false, i))
  have a2 : (∑ i : Fin 8, ((1 / 80 : ℝ) - crossSame p.bit i * (1 / 80))) =
      8 * (1 / 80) - (∑ i : Fin 8, crossSame p.bit i) * (1 / 80) :=
    lin8 (1 / 80) (1 / 80) (crossSame p.bit)
  have e2 : (∑ i : Fin 8, ((3 / 160 : ℝ) - p.route (true, i) * (3 / 160))) =
      8 * (3 / 160) - (∑ i : Fin 8, p.route (true, i)) * (3 / 160) :=
    lin8 (3 / 160) (3 / 160) (fun i => p.route (true, i))
  rw [Finset.sum_sub_distrib, a1, a2, crossSame_sum] at h1
  rw [e2] at h2
  linarith

/-- If exactly four cross edges are uncut, mean error is at least 7/20 minus 3/10 of the
review rate. -/
theorem eight_refit_bound (p : Policy (Fin 8) (Bool × Fin 8)) (h4 : crossTotal p.bit = 4) :
    7 / 20 - 3 / 10 * reviewRate eightLaw p ≤ meanErr eightLaw p := by
  have h := eight_cross_bound p
  have hC : (crossTotal p.bit : ℝ) = 4 := by simp [h4]
  linarith

/-- Constant review rate q: the free and full-review mean bounds are mixed with weights
1 - q and q. The cases q = 0, 1/2, 1 are free, constant-half and full review. -/
theorem eight_const_bound (p : Policy (Fin 8) (Bool × Fin 8)) (q : ℝ)
    (hr : ∀ e, p.route e = q) :
    (1 - q) * (2 / 5) +
      q * ((5 * (crossTotal p.bit : ℝ) + 3 * (cycleTotal p.bit : ℝ)) / 160) ≤
      meanErr eightLaw p := by
  have h := eight_mean p
  have e1 : (∑ i : Fin 8, (1 / 32 : ℝ) * (1 - p.route (false, i) * (1 - crossSame p.bit i))) =
      8 * ((1 - q) * (1 / 32)) - (∑ i : Fin 8, crossSame p.bit i) * (-(q * (1 / 32))) := by
    rw [← lin8 ((1 - q) * (1 / 32)) (-(q * (1 / 32))) (crossSame p.bit)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hr]
    first | linarith | grind
  have e2 : (∑ i : Fin 8, (3 / 160 : ℝ) * (1 - p.route (true, i) * (1 - cycleSame p.bit i))) =
      8 * ((1 - q) * (3 / 160)) - (∑ i : Fin 8, cycleSame p.bit i) * (-(q * (3 / 160))) := by
    rw [← lin8 ((1 - q) * (3 / 160)) (-(q * (3 / 160))) (cycleSame p.bit)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hr]
    first | linarith | grind
  rw [e1, e2, crossSame_sum, cycleSame_sum] at h
  have e3 : (1 - q) * (2 / 5) +
      q * ((5 * (crossTotal p.bit : ℝ) + 3 * (cycleTotal p.bit : ℝ)) / 160) =
      8 * ((1 - q) * (1 / 32)) - (crossTotal p.bit : ℝ) * (-(q * (1 / 32))) +
        (8 * ((1 - q) * (3 / 160)) - (cycleTotal p.bit : ℝ) * (-(q * (3 / 160)))) := by
    first | linarith | grind
  rw [e3]
  exact h

/-! ### Explicit policies

Review rates are `1 - sk e / 6`. Class errors are checked in units of 1/240. -/

/-- Twice the probability of guessing the first endpoint: certain on cycle observations and
fair on cross observations. -/
def guessTwice (e : Bool × Fin 8) : ℕ := if e.1 then 2 else 1

theorem guess_cycle (e : Bool × Fin 8) (h : e.1 = true) : (guessTwice e : ℝ) = 2 := by
  simp [guessTwice, h]

theorem guess_cross (e : Bool × Fin 8) (h : ¬ e.1 = true) : (guessTwice e : ℝ) = 1 := by
  simp [guessTwice, h]

noncomputable def eightX (e : Bool × Fin 8) : ℝ := (guessTwice e : ℝ) / 2

theorem eightX_nonneg : ∀ e, 0 ≤ eightX e := by
  intro e
  have h : (0 : ℝ) ≤ (guessTwice e : ℝ) := Nat.cast_nonneg _
  unfold eightX
  linarith

theorem eightX_le : ∀ e, eightX e ≤ 1 := by
  intro e
  unfold eightX
  by_cases h : e.1 = true
  · have g := guess_cycle e h
    linarith
  · have g := guess_cross e h
    linarith

noncomputable def skipRoute (sk : Bool × Fin 8 → ℕ) (e : Bool × Fin 8) : ℝ :=
  1 - (sk e : ℝ) / 6

theorem skip_nonneg (sk : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6) (e : Bool × Fin 8) :
    0 ≤ skipRoute sk e := by
  have k : (sk e : ℝ) ≤ ((6 : ℕ) : ℝ) := Nat.cast_le.mpr (hs e)
  have c : ((6 : ℕ) : ℝ) = 6 := by simp
  unfold skipRoute
  linarith

theorem skip_le (sk : Bool × Fin 8 → ℕ) (e : Bool × Fin 8) : skipRoute sk e ≤ 1 := by
  have h : (0 : ℝ) ≤ (sk e : ℝ) := Nat.cast_nonneg _
  unfold skipRoute
  linarith

noncomputable def eightPolicy (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ)
    (hs : ∀ e, sk e ≤ 6) : Policy (Fin 8) (Bool × Fin 8) :=
  bayesPolicy eightLaw s (skipRoute sk) eightX (skip_nonneg sk hs) (skip_le sk)
    eightX_nonneg eightX_le

theorem eight_route (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6)
    (e : Bool × Fin 8) : (eightPolicy s sk hs).route e = 1 - (sk e : ℝ) / 6 := rfl

def skipWeight (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ) (e : Bool × Fin 8) : ℕ :=
  if s (eightU e) = s (eightV e) then 6 else sk e

theorem weight_eq (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ) (e : Bool × Fin 8) :
    (if s (eightU e) = s (eightV e) then (1 : ℝ) else 1 - skipRoute sk e) =
      (skipWeight s sk e : ℝ) / 6 := by
  unfold skipWeight skipRoute
  by_cases hc : s (eightU e) = s (eightV e)
  · have c : ((6 : ℕ) : ℝ) = 6 := by simp
    rw [if_pos hc, if_pos hc]
    linarith
  · rw [if_neg hc, if_neg hc]
    linarith

def chargeA (e : Bool × Fin 8) : ℕ := if e.1 then 0 else 5

def chargeB (e : Bool × Fin 8) : ℕ := if e.1 then 6 else 5

theorem chargeA_eq : ∀ e, eightA e * (1 - eightX e) = (chargeA e : ℝ) / 320 := by
  intro e
  unfold eightA eightX
  by_cases h : e.1 = true
  · have c : (chargeA e : ℝ) = 0 := by simp [chargeA, h]
    rw [rowA_cycle e h, guess_cycle e h, c]
    first | linarith | grind
  · have c : (chargeA e : ℝ) = 5 := by simp [chargeA, h]
    rw [rowA_cross e h, guess_cross e h, c]
    first | linarith | grind

theorem chargeB_eq : ∀ e, eightB e * eightX e = (chargeB e : ℝ) / 320 := by
  intro e
  unfold eightB eightX
  by_cases h : e.1 = true
  · have c : (chargeB e : ℝ) = 6 := by simp [chargeB, h]
    rw [rowB_cycle e h, guess_cycle e h, c]
    first | linarith | grind
  · have c : (chargeB e : ℝ) = 5 := by simp [chargeB, h]
    rw [rowB_cross e h, guess_cross e h, c]
    first | linarith | grind

theorem eight_missU (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6)
    (e : Bool × Fin 8) :
    eightA e * (1 - (eightPolicy s sk hs).hit e (eightU e)) =
      ((skipWeight s sk e * chargeA e : ℕ) : ℝ) / 1920 := by
  have h : 1 - (eightPolicy s sk hs).hit e (eightU e) = (1 - eightX e) *
      (if s (eightU e) = s (eightV e) then (1 : ℝ) else 1 - skipRoute sk e) :=
    bayes_left eightLaw s (skipRoute sk) eightX (skip_nonneg sk hs) (skip_le sk)
      eightX_nonneg eightX_le e
  rw [h, weight_eq s sk e]
  have c := chargeA_eq e
  have k : eightA e * ((1 - eightX e) * ((skipWeight s sk e : ℝ) / 6)) =
      (eightA e * (1 - eightX e)) * ((skipWeight s sk e : ℝ) / 6) := (mul_assoc _ _ _).symm
  rw [k, c, Nat.cast_mul]
  first | linarith | grind

theorem eight_missV (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6)
    (e : Bool × Fin 8) :
    eightB e * (1 - (eightPolicy s sk hs).hit e (eightV e)) =
      ((skipWeight s sk e * chargeB e : ℕ) : ℝ) / 1920 := by
  have h : 1 - (eightPolicy s sk hs).hit e (eightV e) = eightX e *
      (if s (eightU e) = s (eightV e) then (1 : ℝ) else 1 - skipRoute sk e) :=
    bayes_right eightLaw s (skipRoute sk) eightX (skip_nonneg sk hs) (skip_le sk)
      eightX_nonneg eightX_le e
  rw [h, weight_eq s sk e]
  have c := chargeB_eq e
  have k : eightB e * (eightX e * ((skipWeight s sk e : ℝ) / 6)) =
      (eightB e * eightX e) * ((skipWeight s sk e : ℝ) / 6) := (mul_assoc _ _ _).symm
  rw [k, c, Nat.cast_mul]
  first | linarith | grind

def classTable (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ) (h : Fin 8) : ℕ :=
  sum16 (fun e => (if h = eightU e then skipWeight s sk e * chargeA e else 0) +
    (if h = eightV e then skipWeight s sk e * chargeB e else 0))

theorem eight_class (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6)
    (h : Fin 8) (T : ℕ) (hT : classTable s sk h = T) :
    classErr eightLaw (eightPolicy s sk hs) h = (T : ℝ) / 240 := by
  have hT2 : ∑ e : Bool × Fin 8,
      ((if h = eightU e then skipWeight s sk e * chargeA e else 0) +
        (if h = eightV e then skipWeight s sk e * chargeB e else 0)) = T :=
    (sum16_eq _).trans hT
  have t := table_sum eightU eightV
    (fun e => eightA e * (1 - (eightPolicy s sk hs).hit e (eightU e)))
    (fun e => eightB e * (1 - (eightPolicy s sk hs).hit e (eightV e)))
    (fun e => skipWeight s sk e * chargeA e) (fun e => skipWeight s sk e * chargeB e)
    1920 (eight_missU s sk hs) (eight_missV s sk hs) h T hT2
  have m : missMass eightLaw (eightPolicy s sk hs) h = (T : ℝ) / 1920 :=
    (miss_eq eightLaw (eightPolicy s sk hs) h).trans t
  have hne : (1 / 8 : ℝ) ≠ 0 := by
    intro hz
    linarith
  unfold classErr
  rw [m, eight_prior]
  first | exact (div_eq_iff hne).mpr (by linarith) | grind

theorem eight_rate (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6)
    (S : ℕ) (hS : ∑ e, sk e = S) :
    reviewRate eightLaw (eightPolicy s sk hs) = 1 - (S : ℝ) / 96 := by
  have h : ∀ e, (eightLaw.a e + eightLaw.b e) * (eightPolicy s sk hs).route e =
      1 / 16 - (sk e : ℝ) / 96 := by
    intro e
    have hm : eightLaw.a e + eightLaw.b e = 1 / 16 := eight_marg e
    rw [hm, eight_route]
    first | linarith | grind
  have e1 : (∑ e : Bool × Fin 8, ((1 / 16 : ℝ) - (sk e : ℝ) / 96)) =
      (∑ _e : Bool × Fin 8, (1 / 16 : ℝ)) - (∑ e : Bool × Fin 8, (sk e : ℝ)) / 96 := by
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  have hc : (∑ _e : Bool × Fin 8, (1 / 16 : ℝ)) = 1 := by
    rw [sum_kind, const8]
    linarith
  unfold reviewRate
  rw [Finset.sum_congr rfl (fun e _ => h e), e1, hc, ← hS, Nat.cast_sum]

/-- The policy reaches worst-class error `t` and keeps mean error at most the free Bayes
mean error 2/5. -/
def Meets (p : Policy (Fin 8) (Bool × Fin 8)) (t : ℝ) : Prop :=
  (∀ h, classErr eightLaw p h ≤ t) ∧ meanErr eightLaw p ≤ 2 / 5

theorem meets_mono (p : Policy (Fin 8) (Bool × Fin 8)) (t t' : ℝ) (h : Meets p t)
    (ht : t ≤ t') : Meets p t' :=
  ⟨fun k => le_trans (h.1 k) ht, h.2⟩

theorem eight_meets (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6)
    (T : ℕ) (K t : ℝ) (hK : (T : ℝ) = K) (hT : ∀ h, classTable s sk h = T) (hT' : T ≤ 96)
    (hr : K / 240 = t) : Meets (eightPolicy s sk hs) t := by
  have ht : (T : ℝ) / 240 = t := by
    rw [hK]
    exact hr
  have hc : ∀ h, classErr eightLaw (eightPolicy s sk hs) h ≤ t := by
    intro h
    exact le_of_eq ((eight_class s sk hs h T (hT h)).trans ht)
  have k96 : (T : ℝ) ≤ ((96 : ℕ) : ℝ) := Nat.cast_le.mpr hT'
  have c96 : ((96 : ℕ) : ℝ) = 96 := by simp
  have hm := eight_mean_le (eightPolicy s sk hs) t hc
  refine ⟨hc, ?_⟩
  linarith

def parityBits (h : Fin 8) : Bool := decide (h.val % 2 = 1)

def sideBits (h : Fin 8) : Bool := decide (4 ≤ h.val)

def skipFull (_ : Bool × Fin 8) : ℕ := 0

def skipHalf (_ : Bool × Fin 8) : ℕ := 3

def skipFree (_ : Bool × Fin 8) : ℕ := 6

def skipJoint (e : Bool × Fin 8) : ℕ := if e.1 then 6 else 0

def skipRefit (c : ℕ) (e : Bool × Fin 8) : ℕ :=
  if e.1 then c else if e.2.val % 2 = 1 then 0 else 6

theorem ite_le_six (c : Prop) [Decidable c] (a b : ℕ) (ha : a ≤ 6) (hb : b ≤ 6) :
    (if c then a else b) ≤ 6 := by
  by_cases h : c
  · rw [if_pos h]
    exact ha
  · rw [if_neg h]
    exact hb

theorem skipFull_le : ∀ e, skipFull e ≤ 6 := by
  intro e
  unfold skipFull
  omega

theorem skipHalf_le : ∀ e, skipHalf e ≤ 6 := by
  intro e
  unfold skipHalf
  omega

theorem skipFree_le : ∀ e, skipFree e ≤ 6 := by
  intro e
  unfold skipFree
  omega

theorem skipJoint_le : ∀ e, skipJoint e ≤ 6 := by
  intro e
  unfold skipJoint
  exact ite_le_six _ _ _ (by omega) (by omega)

theorem skipRefit_le : ∀ e, skipRefit 3 e ≤ 6 := by
  intro e
  unfold skipRefit
  exact ite_le_six _ _ _ (by omega) (ite_le_six _ _ _ (by omega) (by omega))

theorem skipBuy_le : ∀ e, skipRefit 1 e ≤ 6 := by
  intro e
  unfold skipRefit
  exact ite_le_six _ _ _ (by omega) (ite_le_six _ _ _ (by omega) (by omega))

theorem full_table : ∀ h, classTable parityBits skipFull h = 30 :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem half_table : ∀ h, classTable parityBits skipHalf h = 63 :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem free_table : ∀ h, classTable parityBits skipFree h = 96 :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem joint_table : ∀ h, classTable sideBits skipJoint h = 36 :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem refit_table : ∀ h, classTable parityBits (skipRefit 3) h = 48 :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem buy_table : ∀ h, classTable parityBits (skipRefit 1) h = 36 :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem joint_skip_sum : ∑ e : Bool × Fin 8, skipJoint e = 48 :=
  (sum16_eq _).trans (by decide)

theorem refit_skip_sum : ∑ e : Bool × Fin 8, skipRefit 3 e = 48 :=
  (sum16_eq _).trans (by decide)

theorem buy_skip_sum : ∑ e : Bool × Fin 8, skipRefit 1 e = 32 :=
  (sum16_eq _).trans (by decide)

theorem full_meets : Meets (eightPolicy parityBits skipFull skipFull_le) (1 / 8) :=
  eight_meets _ _ _ 30 30 (1 / 8) (by simp) full_table (by omega) (by linarith)

theorem half_meets : Meets (eightPolicy parityBits skipHalf skipHalf_le) (21 / 80) :=
  eight_meets _ _ _ 63 63 (21 / 80) (by simp) half_table (by omega) (by linarith)

theorem free_meets : Meets (eightPolicy parityBits skipFree skipFree_le) (2 / 5) :=
  eight_meets _ _ _ 96 96 (2 / 5) (by simp) free_table (by omega) (by linarith)

theorem joint_meets : Meets (eightPolicy sideBits skipJoint skipJoint_le) (3 / 20) :=
  eight_meets _ _ _ 36 36 (3 / 20) (by simp) joint_table (by omega) (by linarith)

theorem refit_meets : Meets (eightPolicy parityBits (skipRefit 3) skipRefit_le) (1 / 5) :=
  eight_meets _ _ _ 48 48 (1 / 5) (by simp) refit_table (by omega) (by linarith)

theorem buy_meets : Meets (eightPolicy parityBits (skipRefit 1) skipBuy_le) (3 / 20) :=
  eight_meets _ _ _ 36 36 (3 / 20) (by simp) buy_table (by omega) (by linarith)

theorem full_route : ∀ e, (eightPolicy parityBits skipFull skipFull_le).route e = 1 := by
  intro e
  have c : (skipFull e : ℝ) = 0 := by simp [skipFull]
  rw [eight_route]
  linarith

theorem half_route : ∀ e, (eightPolicy parityBits skipHalf skipHalf_le).route e = 1 / 2 := by
  intro e
  have c : (skipHalf e : ℝ) = 3 := by simp [skipHalf]
  rw [eight_route]
  linarith

theorem free_route : ∀ e, (eightPolicy parityBits skipFree skipFree_le).route e = 0 := by
  intro e
  have c : (skipFree e : ℝ) = 6 := by simp [skipFree]
  rw [eight_route]
  linarith

theorem joint_rate :
    reviewRate eightLaw (eightPolicy sideBits skipJoint skipJoint_le) = 1 / 2 := by
  have c : ((48 : ℕ) : ℝ) = 48 := by simp
  rw [eight_rate sideBits skipJoint skipJoint_le 48 joint_skip_sum]
  linarith

theorem refit_rate :
    reviewRate eightLaw (eightPolicy parityBits (skipRefit 3) skipRefit_le) = 1 / 2 := by
  have c : ((48 : ℕ) : ℝ) = 48 := by simp
  rw [eight_rate parityBits (skipRefit 3) skipRefit_le 48 refit_skip_sum]
  linarith

theorem buy_rate :
    reviewRate eightLaw (eightPolicy parityBits (skipRefit 1) skipBuy_le) = 2 / 3 := by
  have c : ((32 : ℕ) : ℝ) = 32 := by simp
  rw [eight_rate parityBits (skipRefit 1) skipBuy_le 32 buy_skip_sum]
  linarith

/-! ### Optimal values and the separation -/

/-- Mean errors achievable without review. -/
def freeMeans : Set ℝ :=
  setOf (fun m : ℝ => ∃ p : Policy (Fin 8) (Bool × Fin 8),
    (∀ e, p.route e = 0) ∧ meanErr eightLaw p = m)

/-- Worst-class levels achievable by safeguarded full review. -/
def fullLevels : Set ℝ :=
  setOf (fun t : ℝ => ∃ p : Policy (Fin 8) (Bool × Fin 8),
    (∀ e, p.route e = 1) ∧ Meets p t)

/-- The optimized (infimal) full-review level of partition `s` is within 1/100 of `v`. -/
def Eligible (v : ℝ) (s : Fin 8 → Bool) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ p : Policy (Fin 8) (Bool × Fin 8),
    p.bit = s ∧ (∀ e, p.route e = 1) ∧ Meets p (v + 1 / 100 + d)

/-- Joint design: any partition, routing and decoders within half review. -/
def jointLevels : Set ℝ :=
  setOf (fun t : ℝ => ∃ p : Policy (Fin 8) (Bool × Fin 8),
    reviewRate eightLaw p ≤ 1 / 2 ∧ Meets p t)

/-- Adaptive refitting: any near-optimal partition, with routing and decoders redesigned. -/
def refitLevels (v : ℝ) : Set ℝ :=
  setOf (fun t : ℝ => ∃ p : Policy (Fin 8) (Bool × Fin 8),
    Eligible v p.bit ∧ reviewRate eightLaw p ≤ 1 / 2 ∧ Meets p t)

/-- Constant-half joint design: any partition and decoders, review rate 1/2 everywhere. -/
def halfLevels : Set ℝ :=
  setOf (fun t : ℝ => ∃ p : Policy (Fin 8) (Bool × Fin 8),
    (∀ e, p.route e = 1 / 2) ∧ Meets p t)

theorem free_bayes : IsLeast freeMeans (2 / 5) := by
  refine ⟨⟨eightPolicy parityBits skipFree skipFree_le, free_route, ?_⟩, ?_⟩
  · apply le_antisymm
    · exact free_meets.2
    · have h := eight_const_bound (eightPolicy parityBits skipFree skipFree_le) 0 free_route
      linarith
  · intro m hmem
    obtain ⟨p, hr, hm⟩ := hmem
    have h := eight_const_bound p 0 hr
    linarith

theorem full_optimum : IsLeast fullLevels (1 / 8) := by
  refine ⟨⟨eightPolicy parityBits skipFull skipFull_le, full_route, full_meets⟩, ?_⟩
  intro t hmem
  obtain ⟨p, hr, hm⟩ := hmem
  have h1 := eight_const_bound p 1 hr
  have h2 := eight_mean_le p t hm.1
  have h3 := total_cert_real p.bit
  linarith

theorem parity_near_optimal : Eligible (1 / 8) parityBits := by
  intro d hd
  refine ⟨eightPolicy parityBits skipFull skipFull_le, rfl, full_route, ?_⟩
  exact meets_mono _ (1 / 8) _ full_meets (by linarith)

/-- Every partition within one percentage point of full-review optimality leaves exactly
four cross edges uncut. -/
theorem eligible_cross (s : Fin 8 → Bool) (h : Eligible (1 / 8) s) : crossTotal s = 4 := by
  obtain ⟨p, hb, hr, hm⟩ := h (1 / 500) (by linarith)
  have h1 := eight_const_bound p 1 hr
  have h2 := eight_mean_le p _ hm.1
  rw [hb] at h1
  have h4 : 5 * (crossTotal s : ℝ) + 3 * (cycleTotal s : ℝ) < 22 := by linarith
  have h5r : ((5 * crossTotal s + 3 * cycleTotal s : ℕ) : ℝ) < ((22 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact h4
  have h5 : 5 * crossTotal s + 3 * cycleTotal s < 22 := Nat.cast_lt.mp h5r
  exact (total_cert s).2 (by omega)

theorem joint_optimum : IsLeast jointLevels (3 / 20) := by
  refine ⟨⟨eightPolicy sideBits skipJoint skipJoint_le, le_of_eq joint_rate, joint_meets⟩, ?_⟩
  intro t hmem
  obtain ⟨p, hb, hm⟩ := hmem
  have h1 := eight_joint_bound p
  have h2 := eight_mean_le p t hm.1
  linarith

theorem refit_optimum : IsLeast (refitLevels (1 / 8)) (1 / 5) := by
  refine ⟨⟨eightPolicy parityBits (skipRefit 3) skipRefit_le, parity_near_optimal,
    le_of_eq refit_rate, refit_meets⟩, ?_⟩
  intro t hmem
  obtain ⟨p, he, hb, hm⟩ := hmem
  have h1 := eight_refit_bound p (eligible_cross p.bit he)
  have h2 := eight_mean_le p t hm.1
  linarith

theorem half_optimum : IsLeast halfLevels (21 / 80) := by
  refine ⟨⟨eightPolicy parityBits skipHalf skipHalf_le, half_route, half_meets⟩, ?_⟩
  intro t hmem
  obtain ⟨p, hr, hm⟩ := hmem
  have h1 := eight_const_bound p (1 / 2) hr
  have h2 := eight_mean_le p t hm.1
  have h3 := total_cert_real p.bit
  linarith

/-- Final separation for the rational eight-class instance. The free Bayes mean error is 2/5
and every level set enforces it as a ceiling. The full-review optimum is 1/8. At half review
the joint optimum 3/20 beats adaptive refitting over every partition within 1/100 of
full-review optimality (1/5) and constant-half joint design (21/80), each by at least 1/100. -/
theorem fixed_bit_separation :
    IsLeast freeMeans (2 / 5) ∧ IsLeast fullLevels (1 / 8) ∧
    IsLeast jointLevels (3 / 20) ∧ IsLeast (refitLevels (1 / 8)) (1 / 5) ∧
    IsLeast halfLevels (21 / 80) ∧
    (3 / 20 : ℝ) + 1 / 100 ≤ 1 / 5 ∧ (3 / 20 : ℝ) + 1 / 100 ≤ 21 / 80 :=
  ⟨free_bayes, full_optimum, joint_optimum, refit_optimum, half_optimum,
    by linarith, by linarith⟩

/-- Exact purchase penalty at worst-class error 3/20: joint design needs review rate 1/2,
eligible adaptive refitting needs 2/3, a factor of 4/3. -/
theorem purchase_penalty :
    IsLeast (setOf (fun c : ℝ => ∃ p : Policy (Fin 8) (Bool × Fin 8),
      reviewRate eightLaw p = c ∧ Meets p (3 / 20))) (1 / 2) ∧
    IsLeast (setOf (fun c : ℝ => ∃ p : Policy (Fin 8) (Bool × Fin 8),
      Eligible (1 / 8) p.bit ∧ reviewRate eightLaw p = c ∧ Meets p (3 / 20))) (2 / 3) := by
  constructor
  · refine ⟨⟨eightPolicy sideBits skipJoint skipJoint_le, joint_rate, joint_meets⟩, ?_⟩
    intro c hmem
    obtain ⟨p, hc, hm⟩ := hmem
    have h1 := eight_joint_bound p
    have h2 := eight_mean_le p _ hm.1
    linarith
  · refine ⟨⟨eightPolicy parityBits (skipRefit 1) skipBuy_le, parity_near_optimal,
      buy_rate, buy_meets⟩, ?_⟩
    intro c hmem
    obtain ⟨p, he, hc, hm⟩ := hmem
    have h1 := eight_refit_bound p (eligible_cross p.bit he)
    have h2 := eight_mean_le p _ hm.1
    linarith

/-! ### One global partition drawn independently of the observation

A lottery has finitely many components. Its weights do not depend on the observation, and each
component commits to one deterministic partition. Class errors, mean errors and review rates are
averaged over the components before the worst class is taken. -/

theorem triangle_total (s : Fin 8 → Bool) : 8 ≤ 2 * crossTotal s + cycleTotal s := by
  have h := certificate (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
  unfold crossTotal cycleTotal
  omega

theorem triangle_real (s : Fin 8 → Bool) :
    (8 : ℝ) ≤ 2 * (crossTotal s : ℝ) + (cycleTotal s : ℝ) := by
  have h : ((8 : ℕ) : ℝ) ≤ ((2 * crossTotal s + cycleTotal s : ℕ) : ℝ) :=
    Nat.cast_le.mpr (triangle_total s)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith

/-- Full review of any partition leaves mean error at least 1/8. -/
theorem full_floor (p : Policy (Fin 8) (Bool × Fin 8)) (hr : ∀ e, p.route e = 1) :
    1 / 8 ≤ meanErr eightLaw p := by
  have h1 := eight_const_bound p 1 hr
  have h3 := total_cert_real p.bit
  linarith

/-- Tradeoff inside one lottery component. A partition that keeps more cross edges cut is
cheaper at limited review and worse at full review, at a fixed exchange rate of two. -/
theorem lottery_component (f g : Policy (Fin 8) (Bool × Fin 8)) (hb : f.bit = g.bit)
    (hf : ∀ e, f.route e = 1) :
    3 / 5 - 3 / 10 * reviewRate eightLaw g - 2 * meanErr eightLaw f ≤ meanErr eightLaw g := by
  have h1 := eight_const_bound f 1 hf
  have h2 := eight_cross_bound g
  have h3 := triangle_real g.bit
  rw [hb] at h1
  linarith

/-- With uniform priors the mean error is the plain average of the class errors. -/
theorem eight_mean_avg (p : Policy (Fin 8) (Bool × Fin 8)) :
    meanErr eightLaw p = ∑ h, classErr eightLaw p h / 8 := by
  unfold meanErr
  apply Finset.sum_congr rfl
  intro h _
  have hne : (1 / 8 : ℝ) ≠ 0 := by
    intro hz
    linarith
  have k : missMass eightLaw p h / (1 / 8) = 8 * missMass eightLaw p h := by
    first | exact (div_eq_iff hne).mpr (by linarith) | grind
  unfold classErr
  rw [eight_prior, k]
  linarith

/-- The averaged mean error of a lottery is at most its averaged worst-class error. -/
theorem lottery_mean_le {I : Type} [Fintype I] (w : I → ℝ)
    (P : I → Policy (Fin 8) (Bool × Fin 8)) (t : ℝ)
    (ht : ∀ h, (∑ i, w i * classErr eightLaw (P i) h) ≤ t) :
    (∑ i, w i * meanErr eightLaw (P i)) ≤ t := by
  have e1 : ∀ i, w i * meanErr eightLaw (P i) =
      ∑ h, w i * classErr eightLaw (P i) h / 8 := by
    intro i
    rw [eight_mean_avg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    exact (mul_div_assoc _ _ _).symm
  have e2 : (∑ i, w i * meanErr eightLaw (P i)) =
      ∑ h, (∑ i, w i * classErr eightLaw (P i) h) / 8 := by
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    exact (Finset.sum_div _ _ _).symm
  have k : ∀ h : Fin 8, (∑ i, w i * classErr eightLaw (P i) h) / 8 ≤ t / 8 := by
    intro h
    have q := ht h
    linarith
  have h1 : (∑ h : Fin 8, (∑ i, w i * classErr eightLaw (P i) h) / 8) ≤
      ∑ _h : Fin 8, t / 8 :=
    Finset.sum_le_sum (fun h _ => k h)
  rw [const8 (t / 8)] at h1
  rw [e2]
  linarith

/-- Averaged tradeoff between the full-review and budgeted policies of any lottery. -/
theorem lottery_lower {I : Type} [Fintype I] (w : I → ℝ)
    (F P : I → Policy (Fin 8) (Bool × Fin 8)) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hb : ∀ i, (F i).bit = (P i).bit) (hr : ∀ i e, (F i).route e = 1) :
    3 / 5 - 3 / 10 * (∑ i, w i * reviewRate eightLaw (P i)) -
      2 * (∑ i, w i * meanErr eightLaw (F i)) ≤ ∑ i, w i * meanErr eightLaw (P i) := by
  have hi : ∀ i, w i * (3 / 5 : ℝ) ≤ w i * meanErr eightLaw (P i) +
      (3 / 10 * (w i * reviewRate eightLaw (P i)) + 2 * (w i * meanErr eightLaw (F i))) := by
    intro i
    have h := mul_le_mul_of_nonneg_left (lottery_component (F i) (P i) (hb i) (hr i)) (hw i)
    first | linarith | grind
  have h : (∑ i, w i * (3 / 5 : ℝ)) ≤ ∑ i, (w i * meanErr eightLaw (P i) +
      (3 / 10 * (w i * reviewRate eightLaw (P i)) + 2 * (w i * meanErr eightLaw (F i)))) :=
    Finset.sum_le_sum (fun i _ => hi i)
  have e0 : (∑ i, w i * (3 / 5 : ℝ)) = 3 / 5 := by
    rw [← Finset.sum_mul, hs, one_mul]
  have e1 : (∑ i, (w i * meanErr eightLaw (P i) +
      (3 / 10 * (w i * reviewRate eightLaw (P i)) + 2 * (w i * meanErr eightLaw (F i))))) =
      (∑ i, w i * meanErr eightLaw (P i)) +
        (3 / 10 * (∑ i, w i * reviewRate eightLaw (P i)) +
          2 * (∑ i, w i * meanErr eightLaw (F i))) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [e0, e1] at h
  linarith

/-- The lottery reaches averaged worst-class error `t` and keeps its averaged mean error at most
the free Bayes mean error 2/5. -/
def LotteryMeets {I : Type} [Fintype I] (w : I → ℝ)
    (P : I → Policy (Fin 8) (Bool × Fin 8)) (t : ℝ) : Prop :=
  (∀ h, (∑ i, w i * classErr eightLaw (P i) h) ≤ t) ∧
    (∑ i, w i * meanErr eightLaw (P i)) ≤ 2 / 5

/-- The optimized (infimal) combined full-review level of the partition lottery `(w, s)` is
within `eta` of `v`. No single component has to be near-optimal. -/
def LotteryEligible {I : Type} [Fintype I] (v : ℝ) (w : I → ℝ) (s : I → Fin 8 → Bool)
    (eta : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ F : I → Policy (Fin 8) (Bool × Fin 8),
    (∀ i, (F i).bit = s i) ∧ (∀ i e, (F i).route e = 1) ∧ LotteryMeets w F (v + eta + d)

/-- Worst-class levels achievable by safeguarded full review with a partition lottery. -/
def lotteryFullLevels : Set ℝ :=
  setOf (fun t : ℝ => ∃ (I : Type) (_ : Fintype I) (w : I → ℝ)
    (F : I → Policy (Fin 8) (Bool × Fin 8)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i e, (F i).route e = 1) ∧ LotteryMeets w F t)

/-- Lottery refitting: any eligible partition lottery, with routing and randomized decoders
redesigned in every component under the aggregate half-review budget. -/
def lotteryLevels (v eta : ℝ) : Set ℝ :=
  setOf (fun t : ℝ => ∃ (I : Type) (_ : Fintype I) (w : I → ℝ)
    (P : I → Policy (Fin 8) (Bool × Fin 8)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ LotteryEligible v w (fun i => (P i).bit) eta ∧
      (∑ i, w i * reviewRate eightLaw (P i)) ≤ 1 / 2 ∧ LotteryMeets w P t)

/-- A pair indexed by `Bool`, used for two-component lotteries. -/
def twoPoint {A : Type} (x y : A) (i : Bool) : A := if i then x else y

theorem twoPoint_true {A : Type} (x y : A) : twoPoint x y true = x := by
  first
    | rfl
    | simp [twoPoint]

theorem twoPoint_false {A : Type} (x y : A) : twoPoint x y false = y := by
  first
    | rfl
    | simp [twoPoint]

theorem twoPoint_sum (a b : ℝ) (P Q : Policy (Fin 8) (Bool × Fin 8))
    (f : Policy (Fin 8) (Bool × Fin 8) → ℝ) :
    (∑ i, twoPoint a b i * f (twoPoint P Q i)) = a * f P + b * f Q := by
  rw [Fintype.sum_bool, twoPoint_true, twoPoint_true, twoPoint_false, twoPoint_false]

theorem twoPoint_total (a b : ℝ) (h : a + b = 1) : ∑ i, twoPoint a b i = 1 := by
  rw [Fintype.sum_bool, twoPoint_true, twoPoint_false]
  exact h

theorem twoPoint_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ i, 0 ≤ twoPoint a b i := by
  intro i
  cases i
  · rw [twoPoint_false]
    exact hb
  · rw [twoPoint_true]
    exact ha

theorem twoPoint_bit (P Q P' Q' : Policy (Fin 8) (Bool × Fin 8)) (h1 : P.bit = P'.bit)
    (h2 : Q.bit = Q'.bit) : ∀ i, (twoPoint P Q i).bit = (twoPoint P' Q' i).bit := by
  intro i
  cases i
  · rw [twoPoint_false, twoPoint_false]
    exact h2
  · rw [twoPoint_true, twoPoint_true]
    exact h1

theorem twoPoint_route (P Q : Policy (Fin 8) (Bool × Fin 8)) (h1 : ∀ e, P.route e = 1)
    (h2 : ∀ e, Q.route e = 1) : ∀ i e, (twoPoint P Q i).route e = 1 := by
  intro i e
  cases i
  · rw [twoPoint_false]
    exact h2 e
  · rw [twoPoint_true]
    exact h1 e

theorem twoPoint_meets (a b : ℝ) (P Q : Policy (Fin 8) (Bool × Fin 8)) (x y t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hP : Meets P x) (hQ : Meets Q y)
    (ht : a * x + b * y ≤ t) : LotteryMeets (twoPoint a b) (twoPoint P Q) t := by
  refine ⟨?_, ?_⟩
  · intro h
    have e : (∑ i, twoPoint a b i * classErr eightLaw (twoPoint P Q i) h) =
        a * classErr eightLaw P h + b * classErr eightLaw Q h :=
      twoPoint_sum a b P Q (fun p => classErr eightLaw p h)
    have h1 := mul_le_mul_of_nonneg_left (hP.1 h) ha
    have h2 := mul_le_mul_of_nonneg_left (hQ.1 h) hb
    have k : a * classErr eightLaw P h + b * classErr eightLaw Q h ≤ t := by linarith
    exact le_trans (le_of_eq e) k
  · have e : (∑ i, twoPoint a b i * meanErr eightLaw (twoPoint P Q i)) =
        a * meanErr eightLaw P + b * meanErr eightLaw Q :=
      twoPoint_sum a b P Q (fun p => meanErr eightLaw p)
    have h1 := mul_le_mul_of_nonneg_left hP.2 ha
    have h2 := mul_le_mul_of_nonneg_left hQ.2 hb
    have k : a * meanErr eightLaw P + b * meanErr eightLaw Q ≤ 2 / 5 := by linarith
    exact le_trans (le_of_eq e) k

theorem twoPoint_rate (a b : ℝ) (P Q : Policy (Fin 8) (Bool × Fin 8)) (hab : a + b = 1)
    (hP : reviewRate eightLaw P = 1 / 2) (hQ : reviewRate eightLaw Q = 1 / 2) :
    (∑ i, twoPoint a b i * reviewRate eightLaw (twoPoint P Q i)) ≤ 1 / 2 := by
  have e : (∑ i, twoPoint a b i * reviewRate eightLaw (twoPoint P Q i)) =
      a * reviewRate eightLaw P + b * reviewRate eightLaw Q :=
    twoPoint_sum a b P Q (fun p => reviewRate eightLaw p)
  rw [hP, hQ] at e
  linarith

theorem eight_bit (s : Fin 8 → Bool) (sk : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6) :
    (eightPolicy s sk hs).bit = s := rfl

theorem side_full_table : ∀ h, classTable sideBits skipFull h = 36 :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Under full review the L-versus-R partition has error 3/20 in every class. -/
theorem side_full_meets : Meets (eightPolicy sideBits skipFull skipFull_le) (3 / 20) :=
  eight_meets _ _ _ 36 36 (3 / 20) (by simp) side_full_table (by omega) (by linarith)

theorem side_full_route : ∀ e, (eightPolicy sideBits skipFull skipFull_le).route e = 1 := by
  intro e
  have c : (skipFull e : ℝ) = 0 := by simp [skipFull]
  rw [eight_route]
  linarith

/-- Drawing the partition at random does not improve the full-review optimum. -/
theorem lottery_full_optimum : IsLeast lotteryFullLevels (1 / 8) := by
  refine ⟨?_, ?_⟩
  · have pa : (0 : ℝ) ≤ 0 := le_refl 0
    have pb : (0 : ℝ) ≤ 1 := zero_le_one
    have pab : (0 : ℝ) + 1 = 1 := by linarith
    have hm : LotteryMeets (twoPoint (0 : ℝ) 1)
        (twoPoint (eightPolicy parityBits skipFull skipFull_le)
          (eightPolicy parityBits skipFull skipFull_le)) (1 / 8) :=
      twoPoint_meets 0 1 (eightPolicy parityBits skipFull skipFull_le)
        (eightPolicy parityBits skipFull skipFull_le) (1 / 8) (1 / 8) (1 / 8) pa pb pab
        full_meets full_meets (by linarith)
    exact ⟨Bool, inferInstance, twoPoint (0 : ℝ) 1,
      twoPoint (eightPolicy parityBits skipFull skipFull_le)
        (eightPolicy parityBits skipFull skipFull_le),
      twoPoint_nonneg 0 1 pa pb, twoPoint_total 0 1 pab,
      twoPoint_route (eightPolicy parityBits skipFull skipFull_le)
        (eightPolicy parityBits skipFull skipFull_le) full_route full_route, hm⟩
  · intro t hmem
    obtain ⟨I, hI, w, F, hw, hs, hr, hm⟩ := hmem
    have h1 := lottery_mean_le w F t hm.1
    have h2 : (∑ i, w i * (1 / 8 : ℝ)) ≤ ∑ i, w i * meanErr eightLaw (F i) :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (full_floor (F i) (hr i)) (hw i))
    have h3 : (∑ i, w i * (1 / 8 : ℝ)) = 1 / 8 := by
      rw [← Finset.sum_mul, hs, one_mul]
    rw [h3] at h2
    linarith

/-- Exact half-review value of lottery refitting for every full-review slack `eta` in
[0, 1/40]. The optimum mixes the parity partition with weight 1 - 40 * eta and the L-versus-R
partition with weight 40 * eta. -/
theorem lottery_optimum (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1 / 40) :
    IsLeast (lotteryLevels (1 / 8) eta) (1 / 5 - 2 * eta) := by
  have pa : 0 ≤ 40 * eta := by linarith
  have pb : 0 ≤ 1 - 40 * eta := by linarith
  have pab : 40 * eta + (1 - 40 * eta) = 1 := by linarith
  refine ⟨?_, ?_⟩
  · have he : LotteryEligible (1 / 8) (twoPoint (40 * eta) (1 - 40 * eta))
        (fun i => (twoPoint (eightPolicy sideBits skipJoint skipJoint_le)
          (eightPolicy parityBits (skipRefit 3) skipRefit_le) i).bit) eta := by
      intro d hd
      have bits := twoPoint_bit (eightPolicy sideBits skipFull skipFull_le)
        (eightPolicy parityBits skipFull skipFull_le)
        (eightPolicy sideBits skipJoint skipJoint_le)
        (eightPolicy parityBits (skipRefit 3) skipRefit_le)
        ((eight_bit sideBits skipFull skipFull_le).trans
          (eight_bit sideBits skipJoint skipJoint_le).symm)
        ((eight_bit parityBits skipFull skipFull_le).trans
          (eight_bit parityBits (skipRefit 3) skipRefit_le).symm)
      have routes := twoPoint_route (eightPolicy sideBits skipFull skipFull_le)
        (eightPolicy parityBits skipFull skipFull_le) side_full_route full_route
      have bound : 40 * eta * (3 / 20) + (1 - 40 * eta) * (1 / 8) ≤ 1 / 8 + eta + d := by
        linarith
      have meets := twoPoint_meets (40 * eta) (1 - 40 * eta)
        (eightPolicy sideBits skipFull skipFull_le)
        (eightPolicy parityBits skipFull skipFull_le) (3 / 20) (1 / 8) (1 / 8 + eta + d)
        pa pb pab side_full_meets full_meets bound
      exact ⟨twoPoint (eightPolicy sideBits skipFull skipFull_le)
        (eightPolicy parityBits skipFull skipFull_le), bits, routes, meets⟩
    have hr := twoPoint_rate (40 * eta) (1 - 40 * eta)
      (eightPolicy sideBits skipJoint skipJoint_le)
      (eightPolicy parityBits (skipRefit 3) skipRefit_le) pab joint_rate refit_rate
    have bound : 40 * eta * (3 / 20) + (1 - 40 * eta) * (1 / 5) ≤ 1 / 5 - 2 * eta := by
      linarith
    have hm := twoPoint_meets (40 * eta) (1 - 40 * eta)
      (eightPolicy sideBits skipJoint skipJoint_le)
      (eightPolicy parityBits (skipRefit 3) skipRefit_le) (3 / 20) (1 / 5) (1 / 5 - 2 * eta)
      pa pb pab joint_meets refit_meets bound
    exact ⟨Bool, inferInstance, twoPoint (40 * eta) (1 - 40 * eta),
      twoPoint (eightPolicy sideBits skipJoint skipJoint_le)
        (eightPolicy parityBits (skipRefit 3) skipRefit_le),
      twoPoint_nonneg (40 * eta) (1 - 40 * eta) pa pb,
      twoPoint_total (40 * eta) (1 - 40 * eta) pab, he, hr, hm⟩
  · intro t hmem
    obtain ⟨I, hI, w, P, hw, hs, he, hb, hm⟩ := hmem
    by_cases hlt : 1 / 5 - 2 * eta ≤ t
    · exact hlt
    · have hgt : t < 1 / 5 - 2 * eta := not_le.mp hlt
      obtain ⟨F, fb, fr, fm⟩ := he ((1 / 5 - 2 * eta - t) / 4) (by linarith)
      have a := lottery_lower w F P hw hs fb fr
      have b := lottery_mean_le w F _ fm.1
      have c := lottery_mean_le w P t hm.1
      linarith

/-- One percentage point of combined full-review slack gives lottery refitting 0.18. -/
theorem lottery_one_point : IsLeast (lotteryLevels (1 / 8) (1 / 100)) (9 / 50) := by
  have h := lottery_optimum (1 / 100) (by linarith) (by linarith)
  have e : (1 / 5 - 2 * (1 / 100) : ℝ) = 9 / 50 := by linarith
  rw [e] at h
  exact h

/-- The separation survives the stronger rival that draws one global partition independently of
the observation. Its exact value is 1/5 - 2 * eta for every slack in [0, 1/40], and at one
percentage point of slack it remains three points above the joint optimum. -/
theorem lottery_separation :
    IsLeast lotteryFullLevels (1 / 8) ∧
    (∀ eta : ℝ, 0 ≤ eta → eta ≤ 1 / 40 →
      IsLeast (lotteryLevels (1 / 8) eta) (1 / 5 - 2 * eta)) ∧
    IsLeast jointLevels (3 / 20) ∧
    IsLeast (lotteryLevels (1 / 8) (1 / 100)) (9 / 50) ∧
    (3 / 20 : ℝ) + 3 / 100 ≤ 9 / 50 :=
  ⟨lottery_full_optimum, lottery_optimum, joint_optimum, lottery_one_point, by linarith⟩

/-- The two minimum purchase rates of `purchase_penalty` differ by the exact factor 4/3. -/
theorem purchase_factor (c c' : ℝ)
    (h : IsLeast (setOf (fun c : ℝ => ∃ p : Policy (Fin 8) (Bool × Fin 8),
      reviewRate eightLaw p = c ∧ Meets p (3 / 20))) c)
    (h' : IsLeast (setOf (fun c : ℝ => ∃ p : Policy (Fin 8) (Bool × Fin 8),
      Eligible (1 / 8) p.bit ∧ reviewRate eightLaw p = c ∧ Meets p (3 / 20))) c') :
    c' = 4 / 3 * c := by
  have a : c = 1 / 2 := by
    first
      | exact h.unique purchase_penalty.1
      | exact le_antisymm (h.2 purchase_penalty.1.1) (purchase_penalty.1.2 h.1)
  have b : c' = 2 / 3 := by
    first
      | exact h'.unique purchase_penalty.2
      | exact le_antisymm (h'.2 purchase_penalty.2.1) (purchase_penalty.2.2 h'.1)
  linarith

/-! ## Ten classes: a strictly binding mean-accuracy safeguard

The eight old labels keep their conditional laws and receive total prior 9/20. Two new labels,
`Sum.inr true` (majority) and `Sum.inr false` (minority), share the single new observation `none`
with joint masses 143/270 and 11/540. Mean error and expenditure use these population masses. -/

theorem sum_opt (f : Option (Bool × Fin 8) → ℝ) :
    ∑ o, f o = f none + ∑ e, f (some e) := by
  first
    | exact Fintype.sum_option f
    | exact Finset.sum_insertNone f Finset.univ
    | simp

theorem sum_lab (f : Sum (Fin 8) Bool → ℝ) :
    ∑ h, f h = (∑ i, f (Sum.inl i)) + (f (Sum.inr true) + f (Sum.inr false)) := by
  have k : ∑ h, f h = (∑ i, f (Sum.inl i)) + ∑ b, f (Sum.inr b) := by
    first
      | exact Fintype.sum_sum_type f
      | simp
  rw [k, Fintype.sum_bool]

def tenU (o : Option (Bool × Fin 8)) : Sum (Fin 8) Bool :=
  match o with
  | none => Sum.inr true
  | some e => Sum.inl (eightU e)

def tenV (o : Option (Bool × Fin 8)) : Sum (Fin 8) Bool :=
  match o with
  | none => Sum.inr false
  | some e => Sum.inl (eightV e)

noncomputable def tenA (o : Option (Bool × Fin 8)) : ℝ :=
  match o with
  | none => 143 / 270
  | some e => 9 / 20 * eightA e

noncomputable def tenB (o : Option (Bool × Fin 8)) : ℝ :=
  match o with
  | none => 11 / 540
  | some e => 9 / 20 * eightB e

theorem ten_pair_distinct : (Sum.inr true : Sum (Fin 8) Bool) ≠ Sum.inr false := by
  intro h
  have k : true = false := Sum.inr.inj h
  exact absurd k (by decide)

theorem ten_distinct : ∀ o, tenU o ≠ tenV o := by
  intro o
  cases o with
  | none => exact ten_pair_distinct
  | some e =>
    intro h
    have k : (Sum.inl (eightU e) : Sum (Fin 8) Bool) = Sum.inl (eightV e) := h
    exact eight_distinct e (Sum.inl.inj k)

theorem tenA_pos : ∀ o, 0 < tenA o := by
  intro o
  cases o with
  | none =>
    show (0 : ℝ) < 143 / 270
    linarith
  | some e =>
    have h := eightA_pos e
    show (0 : ℝ) < 9 / 20 * eightA e
    linarith

theorem tenB_pos : ∀ o, 0 < tenB o := by
  intro o
  cases o with
  | none =>
    show (0 : ℝ) < 11 / 540
    linarith
  | some e =>
    have h := eightB_pos e
    show (0 : ℝ) < 9 / 20 * eightB e
    linarith

noncomputable def tenLaw : PairLaw (Sum (Fin 8) Bool) (Option (Bool × Fin 8)) :=
  ⟨tenU, tenV, tenA, tenB, ten_distinct, tenA_pos, tenB_pos⟩

/-! ### Joint masses, priors and class errors -/

theorem ten_mass_old (h : Fin 8) (e : Bool × Fin 8) :
    tenLaw.joint (Sum.inl h) (some e) = 9 / 20 * eightLaw.joint h e := by
  have k : ∀ (x : Fin 8) (K : ℝ),
      (if (Sum.inl h : Sum (Fin 8) Bool) = Sum.inl x then 9 / 20 * K else 0) =
        9 / 20 * (if h = x then K else 0) := by
    intro x K
    by_cases c : h = x
    · have c' : (Sum.inl h : Sum (Fin 8) Bool) = Sum.inl x := congrArg Sum.inl c
      rw [if_pos c, if_pos c']
    · have c' : ¬ (Sum.inl h : Sum (Fin 8) Bool) = Sum.inl x := fun q => c (Sum.inl.inj q)
      rw [if_neg c, if_neg c', mul_zero]
  have e1 := k (eightU e) (eightA e)
  have e2 := k (eightV e) (eightB e)
  first
    | show (if (Sum.inl h : Sum (Fin 8) Bool) = Sum.inl (eightU e) then 9 / 20 * eightA e else 0) +
        (if (Sum.inl h : Sum (Fin 8) Bool) = Sum.inl (eightV e) then 9 / 20 * eightB e else 0) =
        9 / 20 * ((if h = eightU e then eightA e else 0) + (if h = eightV e then eightB e else 0))
      rw [e1, e2, mul_add]
    | simp [PairLaw.joint, tenLaw, eightLaw, tenU, tenV, tenA, tenB, mul_add]

theorem ten_mass_none (h : Fin 8) : tenLaw.joint (Sum.inl h) none = 0 := by
  have n : ∀ b : Bool, ¬ (Sum.inl h : Sum (Fin 8) Bool) = Sum.inr b := by
    intro b q
    cases q
  first
    | show (if (Sum.inl h : Sum (Fin 8) Bool) = Sum.inr true then (143 / 270 : ℝ) else 0) +
        (if (Sum.inl h : Sum (Fin 8) Bool) = Sum.inr false then (11 / 540 : ℝ) else 0) = 0
      rw [if_neg (n true), if_neg (n false), add_zero]
    | simp [PairLaw.joint, tenLaw, tenU, tenV]

theorem ten_mass_new (b : Bool) (e : Bool × Fin 8) :
    tenLaw.joint (Sum.inr b) (some e) = 0 := by
  have n : ∀ x : Fin 8, ¬ (Sum.inr b : Sum (Fin 8) Bool) = Sum.inl x := by
    intro x q
    cases q
  first
    | show (if (Sum.inr b : Sum (Fin 8) Bool) = Sum.inl (eightU e) then 9 / 20 * eightA e else 0) +
        (if (Sum.inr b : Sum (Fin 8) Bool) = Sum.inl (eightV e) then 9 / 20 * eightB e else 0) = 0
      rw [if_neg (n (eightU e)), if_neg (n (eightV e)), add_zero]
    | simp [PairLaw.joint, tenLaw, tenU, tenV]

theorem ten_mass_major : tenLaw.joint (Sum.inr true) none = 143 / 270 := by
  first
    | show (if (Sum.inr true : Sum (Fin 8) Bool) = Sum.inr true then (143 / 270 : ℝ) else 0) +
        (if (Sum.inr true : Sum (Fin 8) Bool) = Sum.inr false then (11 / 540 : ℝ) else 0) =
          143 / 270
      rw [if_pos (rfl : (Sum.inr true : Sum (Fin 8) Bool) = Sum.inr true),
        if_neg ten_pair_distinct, add_zero]
    | simp [PairLaw.joint, tenLaw, tenU, tenV, tenA, tenB]

theorem ten_mass_minor : tenLaw.joint (Sum.inr false) none = 11 / 540 := by
  first
    | show (if (Sum.inr false : Sum (Fin 8) Bool) = Sum.inr true then (143 / 270 : ℝ) else 0) +
        (if (Sum.inr false : Sum (Fin 8) Bool) = Sum.inr false then (11 / 540 : ℝ) else 0) =
          11 / 540
      rw [if_neg (Ne.symm ten_pair_distinct),
        if_pos (rfl : (Sum.inr false : Sum (Fin 8) Bool) = Sum.inr false), zero_add]
    | simp [PairLaw.joint, tenLaw, tenU, tenV, tenA, tenB]

theorem ten_prior_old (h : Fin 8) : tenLaw.prior (Sum.inl h) = 9 / 160 := by
  have s : tenLaw.prior (Sum.inl h) = tenLaw.joint (Sum.inl h) none +
      ∑ e : Bool × Fin 8, tenLaw.joint (Sum.inl h) (some e) :=
    sum_opt (fun o => tenLaw.joint (Sum.inl h) o)
  have k : (∑ e : Bool × Fin 8, tenLaw.joint (Sum.inl h) (some e)) =
      9 / 20 * eightLaw.prior h := by
    unfold PairLaw.prior
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => ten_mass_old h e)
  rw [s, k, ten_mass_none, eight_prior]
  linarith

theorem ten_prior_new (b : Bool) :
    tenLaw.prior (Sum.inr b) = tenLaw.joint (Sum.inr b) none := by
  have s : tenLaw.prior (Sum.inr b) = tenLaw.joint (Sum.inr b) none +
      ∑ e : Bool × Fin 8, tenLaw.joint (Sum.inr b) (some e) :=
    sum_opt (fun o => tenLaw.joint (Sum.inr b) o)
  have z : (∑ e : Bool × Fin 8, tenLaw.joint (Sum.inr b) (some e)) = 0 :=
    Finset.sum_eq_zero (fun e _ => ten_mass_new b e)
  rw [s, z, add_zero]

theorem ten_prior_major : tenLaw.prior (Sum.inr true) = 143 / 270 := by
  rw [ten_prior_new, ten_mass_major]

theorem ten_prior_minor : tenLaw.prior (Sum.inr false) = 11 / 540 := by
  rw [ten_prior_new, ten_mass_minor]

/-- The ten-class masses form a probability law. -/
theorem ten_total : ∑ h, tenLaw.prior h = 1 := by
  have s : (∑ h, tenLaw.prior h) = (∑ i : Fin 8, tenLaw.prior (Sum.inl i)) +
      (tenLaw.prior (Sum.inr true) + tenLaw.prior (Sum.inr false)) :=
    sum_lab (fun h => tenLaw.prior h)
  have e : (∑ i : Fin 8, tenLaw.prior (Sum.inl i)) = 8 * (9 / 160) := by
    rw [Finset.sum_congr rfl (fun i _ => ten_prior_old i), const8]
  rw [s, e, ten_prior_major, ten_prior_minor]
  linarith

theorem ten_miss_old (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (h : Fin 8) :
    missMass tenLaw p (Sum.inl h) =
      9 / 20 * (∑ e : Bool × Fin 8, eightLaw.joint h e * (1 - p.hit (some e) (Sum.inl h))) := by
  have s : missMass tenLaw p (Sum.inl h) =
      tenLaw.joint (Sum.inl h) none * (1 - p.hit none (Sum.inl h)) +
        ∑ e : Bool × Fin 8, tenLaw.joint (Sum.inl h) (some e) *
          (1 - p.hit (some e) (Sum.inl h)) :=
    sum_opt (fun o => tenLaw.joint (Sum.inl h) o * (1 - p.hit o (Sum.inl h)))
  rw [s, ten_mass_none, zero_mul, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [ten_mass_old, mul_assoc]

theorem ten_miss_new (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (b : Bool) :
    missMass tenLaw p (Sum.inr b) =
      tenLaw.joint (Sum.inr b) none * (1 - p.hit none (Sum.inr b)) := by
  have s : missMass tenLaw p (Sum.inr b) =
      tenLaw.joint (Sum.inr b) none * (1 - p.hit none (Sum.inr b)) +
        ∑ e : Bool × Fin 8, tenLaw.joint (Sum.inr b) (some e) *
          (1 - p.hit (some e) (Sum.inr b)) :=
    sum_opt (fun o => tenLaw.joint (Sum.inr b) o * (1 - p.hit o (Sum.inr b)))
  have z : (∑ e : Bool × Fin 8, tenLaw.joint (Sum.inr b) (some e) *
      (1 - p.hit (some e) (Sum.inr b))) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [ten_mass_new, zero_mul]
  rw [s, z, add_zero]

theorem eight_class_mass (q : Policy (Fin 8) (Bool × Fin 8)) (h : Fin 8) :
    classErr eightLaw q h = 8 * missMass eightLaw q h := by
  have hne : (1 / 8 : ℝ) ≠ 0 := by
    intro hz
    linarith
  unfold classErr
  rw [eight_prior]
  first | exact (div_eq_iff hne).mpr (by linarith) | grind

theorem ten_class_mass (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (h : Fin 8) :
    classErr tenLaw p (Sum.inl h) = 160 / 9 * missMass tenLaw p (Sum.inl h) := by
  have hne : (9 / 160 : ℝ) ≠ 0 := by
    intro hz
    linarith
  unfold classErr
  rw [ten_prior_old]
  first | exact (div_eq_iff hne).mpr (by linarith) | grind

theorem ten_class_major (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) :
    classErr tenLaw p (Sum.inr true) = 1 - p.hit none (Sum.inr true) := by
  have hne : (143 / 270 : ℝ) ≠ 0 := by
    intro hz
    linarith
  unfold classErr
  rw [ten_miss_new, ten_mass_major, ten_prior_major]
  first | exact (div_eq_iff hne).mpr (by linarith) | grind

theorem ten_class_minor (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) :
    classErr tenLaw p (Sum.inr false) = 1 - p.hit none (Sum.inr false) := by
  have hne : (11 / 540 : ℝ) ≠ 0 := by
    intro hz
    linarith
  unfold classErr
  rw [ten_miss_new, ten_mass_minor, ten_prior_minor]
  first | exact (div_eq_iff hne).mpr (by linarith) | grind

theorem ten_mean_split (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) :
    meanErr tenLaw p = (∑ i : Fin 8, missMass tenLaw p (Sum.inl i)) +
      (143 / 270 * (1 - p.hit none (Sum.inr true)) +
        11 / 540 * (1 - p.hit none (Sum.inr false))) := by
  have s : meanErr tenLaw p = (∑ i : Fin 8, missMass tenLaw p (Sum.inl i)) +
      (missMass tenLaw p (Sum.inr true) + missMass tenLaw p (Sum.inr false)) :=
    sum_lab (fun h => missMass tenLaw p h)
  rw [s, ten_miss_new p true, ten_miss_new p false, ten_mass_major, ten_mass_minor]

theorem ten_rate_sum (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) :
    reviewRate tenLaw p = 11 / 20 * p.route none +
      9 / 20 * (∑ e : Bool × Fin 8, (eightLaw.a e + eightLaw.b e) * p.route (some e)) := by
  have s : reviewRate tenLaw p = (tenLaw.a none + tenLaw.b none) * p.route none +
      ∑ e : Bool × Fin 8, (tenLaw.a (some e) + tenLaw.b (some e)) * p.route (some e) :=
    sum_opt (fun o => (tenLaw.a o + tenLaw.b o) * p.route o)
  have z : tenLaw.a none + tenLaw.b none = 11 / 20 := by
    first
      | show (143 / 270 : ℝ) + 11 / 540 = 11 / 20
        linarith
      | norm_num [tenLaw, tenA, tenB]
  have k : (∑ e : Bool × Fin 8, (tenLaw.a (some e) + tenLaw.b (some e)) * p.route (some e)) =
      9 / 20 * (∑ e : Bool × Fin 8, (eightLaw.a e + eightLaw.b e) * p.route (some e)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    show (9 / 20 * eightA e + 9 / 20 * eightB e) * p.route (some e) =
      9 / 20 * ((eightA e + eightB e) * p.route (some e))
    first | linarith | grind
  rw [s, z, k]

/-! ### Restriction of an arbitrary ten-class policy to the old labels

Decoder mass on the two new labels is moved onto one old label. This never lowers the probability
of a correct old decision, so every eight-class lower bound transfers. -/

noncomputable def foldDec (f : Sum (Fin 8) Bool → ℝ) (h : Fin 8) : ℝ :=
  f (Sum.inl h) + (if h = 0 then f (Sum.inr true) + f (Sum.inr false) else 0)

theorem foldDec_ge (f : Sum (Fin 8) Bool → ℝ) (hf : ∀ h, 0 ≤ f h) (h : Fin 8) :
    f (Sum.inl h) ≤ foldDec f h := by
  have k := pick_nonneg (h = 0) (f (Sum.inr true) + f (Sum.inr false))
    (add_nonneg (hf (Sum.inr true)) (hf (Sum.inr false)))
  unfold foldDec
  linarith

theorem foldDec_nonneg (f : Sum (Fin 8) Bool → ℝ) (hf : ∀ h, 0 ≤ f h) (h : Fin 8) :
    0 ≤ foldDec f h :=
  le_trans (hf (Sum.inl h)) (foldDec_ge f hf h)

theorem foldDec_sum (f : Sum (Fin 8) Bool → ℝ) (hs : ∑ h, f h = 1) :
    ∑ h, foldDec f h = 1 := by
  have e1 : (∑ h : Fin 8, foldDec f h) = (∑ h : Fin 8, f (Sum.inl h)) +
      ∑ h : Fin 8, (if h = 0 then f (Sum.inr true) + f (Sum.inr false) else 0) := by
    unfold foldDec
    rw [Finset.sum_add_distrib]
  have e2 : (∑ h : Fin 8, (if h = 0 then f (Sum.inr true) + f (Sum.inr false) else 0)) =
      f (Sum.inr true) + f (Sum.inr false) := pick_sum 0 _
  rw [e1, e2, ← sum_lab f]
  exact hs

noncomputable def foldPolicy (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) :
    Policy (Fin 8) (Bool × Fin 8) :=
  ⟨fun h => p.bit (Sum.inl h), fun e => p.route (some e),
    fun e => foldDec (p.free (some e)), fun e z => foldDec (p.paid (some e) z),
    fun e => p.route_nonneg (some e), fun e => p.route_le (some e),
    fun e h => foldDec_nonneg (p.free (some e)) (p.free_nonneg (some e)) h,
    fun e => foldDec_sum (p.free (some e)) (p.free_sum (some e)),
    fun e z h => foldDec_nonneg (p.paid (some e) z) (p.paid_nonneg (some e) z) h,
    fun e z => foldDec_sum (p.paid (some e) z) (p.paid_sum (some e) z)⟩

theorem fold_bit (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) :
    (foldPolicy p).bit = fun h => p.bit (Sum.inl h) := rfl

theorem fold_route (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)))
    (e : Bool × Fin 8) : (foldPolicy p).route e = p.route (some e) := rfl

theorem fold_hit (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)))
    (e : Bool × Fin 8) (h : Fin 8) :
    p.hit (some e) (Sum.inl h) ≤ (foldPolicy p).hit e h := by
  have a := mul_le_mul_of_nonneg_left
    (foldDec_ge (p.free (some e)) (p.free_nonneg (some e)) h)
    (sub_nonneg.mpr (p.route_le (some e)))
  have b := mul_le_mul_of_nonneg_left
    (foldDec_ge (p.paid (some e) (p.bit (Sum.inl h)))
      (p.paid_nonneg (some e) (p.bit (Sum.inl h))) h)
    (p.route_nonneg (some e))
  first
    | exact add_le_add a b
    | unfold Policy.hit
      exact add_le_add a b
    | unfold Policy.hit foldPolicy
      exact add_le_add a b

theorem eight_joint_nonneg (h : Fin 8) (e : Bool × Fin 8) : 0 ≤ eightLaw.joint h e := by
  unfold PairLaw.joint
  exact add_nonneg (pick_nonneg _ _ (le_of_lt (eightLaw.a_pos e)))
    (pick_nonneg _ _ (le_of_lt (eightLaw.b_pos e)))

theorem fold_miss (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (h : Fin 8) :
    9 / 20 * missMass eightLaw (foldPolicy p) h ≤ missMass tenLaw p (Sum.inl h) := by
  have k : missMass eightLaw (foldPolicy p) h ≤
      ∑ e : Bool × Fin 8, eightLaw.joint h e * (1 - p.hit (some e) (Sum.inl h)) := by
    unfold missMass
    apply Finset.sum_le_sum
    intro e _
    have q := fold_hit p e h
    have q' : 1 - (foldPolicy p).hit e h ≤ 1 - p.hit (some e) (Sum.inl h) := by linarith
    exact mul_le_mul_of_nonneg_left q' (eight_joint_nonneg h e)
  rw [ten_miss_old]
  linarith

theorem fold_class (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (h : Fin 8) :
    classErr eightLaw (foldPolicy p) h ≤ classErr tenLaw p (Sum.inl h) := by
  have k := fold_miss p h
  rw [eight_class_mass, ten_class_mass]
  linarith

/-- The old group's mean error is at most any worst-class level of the ten-class policy. -/
theorem ten_level (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (t : ℝ)
    (ht : ∀ h, classErr tenLaw p h ≤ t) : meanErr eightLaw (foldPolicy p) ≤ t :=
  eight_mean_le (foldPolicy p) t (fun h => le_trans (fold_class p h) (ht (Sum.inl h)))

/-- Weighted error decomposition for arbitrary ten-label decoders. -/
theorem ten_mean_lower (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) :
    9 / 20 * meanErr eightLaw (foldPolicy p) +
      (143 / 270 * (1 - p.hit none (Sum.inr true)) +
        11 / 540 * (1 - p.hit none (Sum.inr false))) ≤ meanErr tenLaw p := by
  have k : 9 / 20 * meanErr eightLaw (foldPolicy p) ≤
      ∑ i : Fin 8, missMass tenLaw p (Sum.inl i) := by
    unfold meanErr
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => fold_miss p i)
  rw [ten_mean_split]
  linarith

/-- Weighted expenditure decomposition. -/
theorem ten_fold_rate (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) :
    reviewRate tenLaw p =
      11 / 20 * p.route none + 9 / 20 * reviewRate eightLaw (foldPolicy p) := by
  have k : reviewRate eightLaw (foldPolicy p) =
      ∑ e : Bool × Fin 8, (eightLaw.a e + eightLaw.b e) * p.route (some e) := by
    unfold reviewRate
    apply Finset.sum_congr rfl
    intro e _
    rw [fold_route]
  rw [ten_rate_sum, k]

/-! ### The new pair -/

/-- The two new class errors sum to at least the probability of no review. -/
theorem ten_pair_bound (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) :
    1 - p.route none ≤
      (1 - p.hit none (Sum.inr true)) + (1 - p.hit none (Sum.inr false)) := by
  have f := pair_mass (p.free none) (p.free_nonneg none) (p.free_sum none) ten_pair_distinct
  have g1 := pair_mass (p.paid none (p.bit (Sum.inr true)))
    (p.paid_nonneg none (p.bit (Sum.inr true))) (p.paid_sum none (p.bit (Sum.inr true)))
    ten_pair_distinct
  have g2 := pair_mass (p.paid none (p.bit (Sum.inr false)))
    (p.paid_nonneg none (p.bit (Sum.inr false))) (p.paid_sum none (p.bit (Sum.inr false)))
    ten_pair_distinct
  have n1 := p.paid_nonneg none (p.bit (Sum.inr true)) (Sum.inr false)
  have n2 := p.paid_nonneg none (p.bit (Sum.inr false)) (Sum.inr true)
  have hF : (1 : ℝ) ≤ 1 * (1 - p.free none (Sum.inr true)) +
      1 * (1 - p.free none (Sum.inr false)) := by linarith
  have hG : (0 : ℝ) ≤ 1 * (1 - p.paid none (p.bit (Sum.inr true)) (Sum.inr true)) +
      1 * (1 - p.paid none (p.bit (Sum.inr false)) (Sum.inr false)) := by linarith
  have h : (1 - p.route none) * 1 + p.route none * 0 ≤
      1 * (1 - p.hit none (Sum.inr true)) + 1 * (1 - p.hit none (Sum.inr false)) :=
    edge_mix 1 1 (p.route none) (p.free none (Sum.inr true)) (p.free none (Sum.inr false))
      (p.paid none (p.bit (Sum.inr true)) (Sum.inr true))
      (p.paid none (p.bit (Sum.inr false)) (Sum.inr false)) 1 0
      (p.route_nonneg none) (p.route_le none) hF hG
  linarith

/-- If the partition does not separate the new pair, review cannot help it at all. -/
theorem ten_pair_same (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)))
    (hb : p.bit (Sum.inr true) = p.bit (Sum.inr false)) :
    1 ≤ (1 - p.hit none (Sum.inr true)) + (1 - p.hit none (Sum.inr false)) := by
  have f := pair_mass (p.free none) (p.free_nonneg none) (p.free_sum none) ten_pair_distinct
  have g := pair_mass (p.paid none (p.bit (Sum.inr true)))
    (p.paid_nonneg none (p.bit (Sum.inr true))) (p.paid_sum none (p.bit (Sum.inr true)))
    ten_pair_distinct
  have hv : p.paid none (p.bit (Sum.inr true)) (Sum.inr false) =
      p.paid none (p.bit (Sum.inr false)) (Sum.inr false) := by
    rw [hb]
  rw [hv] at g
  have hF : (1 : ℝ) ≤ 1 * (1 - p.free none (Sum.inr true)) +
      1 * (1 - p.free none (Sum.inr false)) := by linarith
  have hG : (1 : ℝ) ≤ 1 * (1 - p.paid none (p.bit (Sum.inr true)) (Sum.inr true)) +
      1 * (1 - p.paid none (p.bit (Sum.inr false)) (Sum.inr false)) := by linarith
  have h : (1 - p.route none) * 1 + p.route none * 1 ≤
      1 * (1 - p.hit none (Sum.inr true)) + 1 * (1 - p.hit none (Sum.inr false)) :=
    edge_mix 1 1 (p.route none) (p.free none (Sum.inr true)) (p.free none (Sum.inr false))
      (p.paid none (p.bit (Sum.inr true)) (Sum.inr true))
      (p.paid none (p.bit (Sum.inr false)) (Sum.inr false)) 1 1
      (p.route_nonneg none) (p.route_le none) hF hG
  linarith

theorem ten_major_nonneg (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) :
    0 ≤ 1 - p.hit none (Sum.inr true) := by
  have f := pair_mass (p.free none) (p.free_nonneg none) (p.free_sum none) ten_pair_distinct
  have f' := p.free_nonneg none (Sum.inr false)
  have g := pair_mass (p.paid none (p.bit (Sum.inr true)))
    (p.paid_nonneg none (p.bit (Sum.inr true))) (p.paid_sum none (p.bit (Sum.inr true)))
    ten_pair_distinct
  have g' := p.paid_nonneg none (p.bit (Sum.inr true)) (Sum.inr false)
  have hF : (0 : ℝ) ≤ 1 * (1 - p.free none (Sum.inr true)) +
      0 * (1 - p.free none (Sum.inr false)) := by linarith
  have hG : (0 : ℝ) ≤ 1 * (1 - p.paid none (p.bit (Sum.inr true)) (Sum.inr true)) +
      0 * (1 - p.paid none (p.bit (Sum.inr false)) (Sum.inr false)) := by linarith
  have h : (1 - p.route none) * 0 + p.route none * 0 ≤
      1 * (1 - p.hit none (Sum.inr true)) + 0 * (1 - p.hit none (Sum.inr false)) :=
    edge_mix 1 0 (p.route none) (p.free none (Sum.inr true)) (p.free none (Sum.inr false))
      (p.paid none (p.bit (Sum.inr true)) (Sum.inr true))
      (p.paid none (p.bit (Sum.inr false)) (Sum.inr false)) 0 0
      (p.route_nonneg none) (p.route_le none) hF hG
  linarith

/-! ### Mixing the routes of two eight-class policies with common decoders -/

theorem bayes_hit {H O : Type} [Fintype H] [DecidableEq H] (L : PairLaw H O)
    (s : H → Bool) (r x : O → ℝ) (r0 : ∀ e, 0 ≤ r e) (r1 : ∀ e, r e ≤ 1)
    (x0 : ∀ e, 0 ≤ x e) (x1 : ∀ e, x e ≤ 1) (e : O) (h : H) :
    (bayesPolicy L s r x r0 r1 x0 x1).hit e h =
      (1 - r e) * pairDec (L.u e) (L.v e) (x e) h +
        r e * pairDec (L.u e) (L.v e)
          (if s (L.u e) = s (L.v e) then x e else
            if s h = s (L.u e) then (1 : ℝ) else 0) h := rfl

theorem blend_id (a r r' F G : ℝ) :
    (1 - (a * r + (1 - a) * r')) * F + (a * r + (1 - a) * r') * G =
      a * ((1 - r) * F + r * G) + (1 - a) * ((1 - r') * F + r' * G) := by
  first | linarith | grind

noncomputable def mixRoute (sk sk' : Bool × Fin 8 → ℕ) (a : ℝ) (e : Bool × Fin 8) : ℝ :=
  a * skipRoute sk e + (1 - a) * skipRoute sk' e

theorem mixRoute_nonneg (sk sk' : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6)
    (hs' : ∀ e, sk' e ≤ 6) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (e : Bool × Fin 8) :
    0 ≤ mixRoute sk sk' a e := by
  unfold mixRoute
  exact add_nonneg (mul_nonneg a0 (skip_nonneg sk hs e))
    (mul_nonneg (sub_nonneg.mpr a1) (skip_nonneg sk' hs' e))

theorem mixRoute_le (sk sk' : Bool × Fin 8 → ℕ) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (e : Bool × Fin 8) : mixRoute sk sk' a e ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left (skip_le sk e) a0
  have h2 := mul_le_mul_of_nonneg_left (skip_le sk' e) (sub_nonneg.mpr a1)
  unfold mixRoute
  linarith

noncomputable def eightBlend (s : Fin 8 → Bool) (sk sk' : Bool × Fin 8 → ℕ)
    (hs : ∀ e, sk e ≤ 6) (hs' : ∀ e, sk' e ≤ 6) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    Policy (Fin 8) (Bool × Fin 8) :=
  bayesPolicy eightLaw s (mixRoute sk sk' a) eightX (mixRoute_nonneg sk sk' hs hs' a a0 a1)
    (mixRoute_le sk sk' a a0 a1) eightX_nonneg eightX_le

theorem blend_hit (s : Fin 8 → Bool) (sk sk' : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6)
    (hs' : ∀ e, sk' e ≤ 6) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (e : Bool × Fin 8) (h : Fin 8) :
    (eightBlend s sk sk' hs hs' a a0 a1).hit e h =
      a * (eightPolicy s sk hs).hit e h + (1 - a) * (eightPolicy s sk' hs').hit e h := by
  have h1 := bayes_hit eightLaw s (mixRoute sk sk' a) eightX
    (mixRoute_nonneg sk sk' hs hs' a a0 a1) (mixRoute_le sk sk' a a0 a1)
    eightX_nonneg eightX_le e h
  have h2 := bayes_hit eightLaw s (skipRoute sk) eightX (skip_nonneg sk hs) (skip_le sk)
    eightX_nonneg eightX_le e h
  have h3 := bayes_hit eightLaw s (skipRoute sk') eightX (skip_nonneg sk' hs') (skip_le sk')
    eightX_nonneg eightX_le e h
  unfold eightBlend eightPolicy
  rw [h1, h2, h3]
  unfold mixRoute
  exact blend_id a (skipRoute sk e) (skipRoute sk' e) _ _

theorem blend_route (s : Fin 8 → Bool) (sk sk' : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6)
    (hs' : ∀ e, sk' e ≤ 6) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (e : Bool × Fin 8) :
    (eightBlend s sk sk' hs hs' a a0 a1).route e =
      a * (eightPolicy s sk hs).route e + (1 - a) * (eightPolicy s sk' hs').route e := by
  have h0 : (eightBlend s sk sk' hs hs' a a0 a1).route e = mixRoute sk sk' a e := rfl
  have h1 : (eightPolicy s sk hs).route e = skipRoute sk e := rfl
  have h2 : (eightPolicy s sk' hs').route e = skipRoute sk' e := rfl
  first
    | rfl
    | rw [h0, h1, h2, mixRoute]

theorem mix_miss (W P Q : Policy (Fin 8) (Bool × Fin 8)) (a : ℝ)
    (hW : ∀ e h, W.hit e h = a * P.hit e h + (1 - a) * Q.hit e h) (h : Fin 8) :
    missMass eightLaw W h =
      a * missMass eightLaw P h + (1 - a) * missMass eightLaw Q h := by
  unfold missMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [hW e h]
  first | linarith | grind

theorem mix_class (W P Q : Policy (Fin 8) (Bool × Fin 8)) (a : ℝ)
    (hW : ∀ e h, W.hit e h = a * P.hit e h + (1 - a) * Q.hit e h) (h : Fin 8) :
    classErr eightLaw W h =
      a * classErr eightLaw P h + (1 - a) * classErr eightLaw Q h := by
  rw [eight_class_mass W h, eight_class_mass P h, eight_class_mass Q h, mix_miss W P Q a hW h]
  first | linarith | grind

theorem mix_rate (W P Q : Policy (Fin 8) (Bool × Fin 8)) (a : ℝ)
    (hW : ∀ e, W.route e = a * P.route e + (1 - a) * Q.route e) :
    reviewRate eightLaw W =
      a * reviewRate eightLaw P + (1 - a) * reviewRate eightLaw Q := by
  unfold reviewRate
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [hW e]
  first | linarith | grind

/-- Class errors and expenditure of a route mixture are the mixed class errors and expenditure. -/
theorem blend_build (s : Fin 8 → Bool) (sk sk' : Bool × Fin 8 → ℕ) (hs : ∀ e, sk e ≤ 6)
    (hs' : ∀ e, sk' e ≤ 6) (a x y : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (hP : Meets (eightPolicy s sk hs) x) (hQ : Meets (eightPolicy s sk' hs') y) :
    ∃ W : Policy (Fin 8) (Bool × Fin 8), (W.bit = s ∧ ∀ e, W.route e =
        a * (eightPolicy s sk hs).route e + (1 - a) * (eightPolicy s sk' hs').route e) ∧
      reviewRate eightLaw W = a * reviewRate eightLaw (eightPolicy s sk hs) +
        (1 - a) * reviewRate eightLaw (eightPolicy s sk' hs') ∧
      ∀ h, classErr eightLaw W h ≤ a * x + (1 - a) * y := by
  refine ⟨eightBlend s sk sk' hs hs' a a0 a1,
    ⟨rfl, blend_route s sk sk' hs hs' a a0 a1⟩, ?_, ?_⟩
  · exact mix_rate (eightBlend s sk sk' hs hs' a a0 a1) (eightPolicy s sk hs)
      (eightPolicy s sk' hs') a (blend_route s sk sk' hs hs' a a0 a1)
  · intro h
    have e := mix_class (eightBlend s sk sk' hs hs' a a0 a1) (eightPolicy s sk hs)
      (eightPolicy s sk' hs') a (blend_hit s sk sk' hs hs' a a0 a1) h
    have h1 := mul_le_mul_of_nonneg_left (hP.1 h) a0
    have h2 := mul_le_mul_of_nonneg_left (hQ.1 h) (sub_nonneg.mpr a1)
    rw [e]
    exact add_le_add h1 h2

theorem skipHold_le : ∀ e, skipRefit 6 e ≤ 6 := by
  intro e
  unfold skipRefit
  exact ite_le_six _ _ _ (by omega) (ite_le_six _ _ _ (by omega) (by omega))

theorem side_free_table : ∀ h, classTable sideBits skipFree h = 96 :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem hold_table : ∀ h, classTable parityBits (skipRefit 6) h = 66 :=
  forall8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem free_skip_sum : ∑ e : Bool × Fin 8, skipFree e = 96 :=
  (sum16_eq _).trans (by decide)

theorem hold_skip_sum : ∑ e : Bool × Fin 8, skipRefit 6 e = 72 :=
  (sum16_eq _).trans (by decide)

theorem side_free_meets : Meets (eightPolicy sideBits skipFree skipFree_le) (2 / 5) :=
  eight_meets _ _ _ 96 96 (2 / 5) (by simp) side_free_table (by omega) (by linarith)

/-- Parity partition reviewing only the cut cross edges. -/
theorem hold_meets : Meets (eightPolicy parityBits (skipRefit 6) skipHold_le) (11 / 40) :=
  eight_meets _ _ _ 66 66 (11 / 40) (by simp) hold_table (by omega) (by linarith)

theorem side_free_rate :
    reviewRate eightLaw (eightPolicy sideBits skipFree skipFree_le) = 0 := by
  have c : ((96 : ℕ) : ℝ) = 96 := by simp
  rw [eight_rate sideBits skipFree skipFree_le 96 free_skip_sum]
  linarith

theorem hold_rate :
    reviewRate eightLaw (eightPolicy parityBits (skipRefit 6) skipHold_le) = 1 / 4 := by
  have c : ((72 : ℕ) : ℝ) = 72 := by simp
  rw [eight_rate parityBits (skipRefit 6) skipHold_le 72 hold_skip_sum]
  linarith

/-! ### Extending an eight-class policy to ten classes

The new labels receive opposite bits. The new observation is reviewed with probability `q`, and
an unreviewed case is assigned to the majority label with probability `y`. -/

def tenBit (s : Fin 8 → Bool) (h : Sum (Fin 8) Bool) : Bool :=
  match h with
  | Sum.inl i => s i
  | Sum.inr b => b

noncomputable def tenRoute (r : Bool × Fin 8 → ℝ) (q : ℝ) (o : Option (Bool × Fin 8)) : ℝ :=
  match o with
  | none => q
  | some e => r e

noncomputable def tenDec (f : Bool × Fin 8 → Fin 8 → ℝ) (y : ℝ) (o : Option (Bool × Fin 8))
    (h : Sum (Fin 8) Bool) : ℝ :=
  match o, h with
  | none, Sum.inl _ => 0
  | none, Sum.inr true => y
  | none, Sum.inr false => 1 - y
  | some e, Sum.inl i => f e i
  | some _, Sum.inr _ => 0

noncomputable def bitVal (z : Bool) : ℝ :=
  match z with
  | true => 1
  | false => 0

theorem bitVal_nonneg (z : Bool) : 0 ≤ bitVal z := by
  cases z
  · show (0 : ℝ) ≤ 0
    linarith
  · show (0 : ℝ) ≤ 1
    linarith

theorem bitVal_le (z : Bool) : bitVal z ≤ 1 := by
  cases z
  · show (0 : ℝ) ≤ 1
    linarith
  · show (1 : ℝ) ≤ 1
    linarith

theorem tenRoute_nonneg (r : Bool × Fin 8 → ℝ) (q : ℝ) (hr : ∀ e, 0 ≤ r e) (q0 : 0 ≤ q) :
    ∀ o, 0 ≤ tenRoute r q o := by
  intro o
  cases o with
  | none => exact q0
  | some e => exact hr e

theorem tenRoute_le (r : Bool × Fin 8 → ℝ) (q : ℝ) (hr : ∀ e, r e ≤ 1) (q1 : q ≤ 1) :
    ∀ o, tenRoute r q o ≤ 1 := by
  intro o
  cases o with
  | none => exact q1
  | some e => exact hr e

theorem tenDec_nonneg (f : Bool × Fin 8 → Fin 8 → ℝ) (y : ℝ) (hf : ∀ e i, 0 ≤ f e i)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) : ∀ o h, 0 ≤ tenDec f y o h := by
  intro o h
  cases o with
  | none =>
    cases h with
    | inl i =>
      show (0 : ℝ) ≤ 0
      linarith
    | inr b =>
      cases b
      · show (0 : ℝ) ≤ 1 - y
        linarith
      · show (0 : ℝ) ≤ y
        exact y0
  | some e =>
    cases h with
    | inl i => exact hf e i
    | inr b =>
      show (0 : ℝ) ≤ 0
      linarith

theorem tenDec_sum (f : Bool × Fin 8 → Fin 8 → ℝ) (y : ℝ) (hf : ∀ e, ∑ i, f e i = 1) :
    ∀ o, ∑ h, tenDec f y o h = 1 := by
  intro o
  have s : (∑ h, tenDec f y o h) = (∑ i : Fin 8, tenDec f y o (Sum.inl i)) +
      (tenDec f y o (Sum.inr true) + tenDec f y o (Sum.inr false)) := sum_lab (tenDec f y o)
  rw [s]
  cases o with
  | none =>
    have z : (∑ i : Fin 8, tenDec f y none (Sum.inl i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => rfl)
    have a : tenDec f y none (Sum.inr true) = y := rfl
    have b : tenDec f y none (Sum.inr false) = 1 - y := rfl
    rw [z, a, b]
    linarith
  | some e =>
    have z : (∑ i : Fin 8, tenDec f y (some e) (Sum.inl i)) = 1 := hf e
    have a : tenDec f y (some e) (Sum.inr true) = 0 := rfl
    have b : tenDec f y (some e) (Sum.inr false) = 0 := rfl
    rw [z, a, b]
    linarith

noncomputable def tenPolicy (P : Policy (Fin 8) (Bool × Fin 8)) (q y : ℝ) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)) :=
  ⟨tenBit P.bit, tenRoute P.route q, tenDec P.free y,
    fun o z => tenDec (fun e => P.paid e z) (bitVal z) o,
    tenRoute_nonneg P.route q P.route_nonneg q0,
    tenRoute_le P.route q P.route_le q1,
    tenDec_nonneg P.free y P.free_nonneg y0 y1,
    tenDec_sum P.free y P.free_sum,
    fun o z h => tenDec_nonneg (fun e => P.paid e z) (bitVal z)
      (fun e i => P.paid_nonneg e z i) (bitVal_nonneg z) (bitVal_le z) o h,
    fun o z => tenDec_sum (fun e => P.paid e z) (bitVal z) (fun e => P.paid_sum e z) o⟩

theorem ten_hit_old (P : Policy (Fin 8) (Bool × Fin 8)) (q y : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (e : Bool × Fin 8) (h : Fin 8) :
    (tenPolicy P q y q0 q1 y0 y1).hit (some e) (Sum.inl h) = P.hit e h := by
  first
    | rfl
    | simp [Policy.hit, tenPolicy, tenRoute, tenDec, tenBit]

theorem ten_hit_major (P : Policy (Fin 8) (Bool × Fin 8)) (q y : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    (tenPolicy P q y q0 q1 y0 y1).hit none (Sum.inr true) = (1 - q) * y + q * 1 := by
  first
    | rfl
    | simp [Policy.hit, tenPolicy, tenRoute, tenDec, tenBit, bitVal]

theorem ten_hit_minor (P : Policy (Fin 8) (Bool × Fin 8)) (q y : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    (tenPolicy P q y q0 q1 y0 y1).hit none (Sum.inr false) =
      (1 - q) * (1 - y) + q * (1 - 0) := by
  first
    | rfl
    | simp [Policy.hit, tenPolicy, tenRoute, tenDec, tenBit, bitVal]

theorem ten_ext_miss (P : Policy (Fin 8) (Bool × Fin 8)) (q y : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (h : Fin 8) :
    missMass tenLaw (tenPolicy P q y q0 q1 y0 y1) (Sum.inl h) =
      9 / 20 * missMass eightLaw P h := by
  have k : (∑ e : Bool × Fin 8, eightLaw.joint h e *
      (1 - (tenPolicy P q y q0 q1 y0 y1).hit (some e) (Sum.inl h))) =
      missMass eightLaw P h := by
    unfold missMass
    apply Finset.sum_congr rfl
    intro e _
    rw [ten_hit_old]
  rw [ten_miss_old, k]

theorem ten_ext_class (P : Policy (Fin 8) (Bool × Fin 8)) (q y m t : ℝ) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (hP : ∀ h, classErr eightLaw P h ≤ m) (hm : m ≤ t)
    (h1 : (1 - q) * (1 - y) ≤ t) (h2 : (1 - q) * y ≤ t) :
    ∀ h, classErr tenLaw (tenPolicy P q y q0 q1 y0 y1) h ≤ t := by
  intro h
  cases h with
  | inl i =>
    have e := eight_class_mass P i
    have b := hP i
    rw [ten_class_mass, ten_ext_miss]
    linarith
  | inr b =>
    cases b
    · rw [ten_class_minor, ten_hit_minor]
      linarith
    · rw [ten_class_major, ten_hit_major]
      linarith

theorem ten_ext_mean (P : Policy (Fin 8) (Bool × Fin 8)) (q y m : ℝ) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (hP : ∀ h, classErr eightLaw P h ≤ m) :
    meanErr tenLaw (tenPolicy P q y q0 q1 y0 y1) ≤
      9 / 20 * m + (143 / 270 * ((1 - q) * (1 - y)) + 11 / 540 * ((1 - q) * y)) := by
  have k : (∑ i : Fin 8, missMass tenLaw (tenPolicy P q y q0 q1 y0 y1) (Sum.inl i)) =
      9 / 20 * meanErr eightLaw P := by
    unfold meanErr
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ten_ext_miss P q y q0 q1 y0 y1 i)
  have b := eight_mean_le P m hP
  rw [ten_mean_split, k, ten_hit_major, ten_hit_minor]
  linarith

theorem ten_ext_rate (P : Policy (Fin 8) (Bool × Fin 8)) (q y : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    reviewRate tenLaw (tenPolicy P q y q0 q1 y0 y1) =
      11 / 20 * q + 9 / 20 * reviewRate eightLaw P := by
  have k : (∑ e : Bool × Fin 8, (eightLaw.a e + eightLaw.b e) *
      (tenPolicy P q y q0 q1 y0 y1).route (some e)) = reviewRate eightLaw P := rfl
  have n : (tenPolicy P q y q0 q1 y0 y1).route none = q := rfl
  rw [ten_rate_sum, k, n]

/-- Everything needed about an extended policy, stated as an existence result. -/
theorem ten_build (P : Policy (Fin 8) (Bool × Fin 8)) (q y m t : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (hP : ∀ h, classErr eightLaw P h ≤ m) (hm : m ≤ t)
    (h1 : (1 - q) * (1 - y) ≤ t) (h2 : (1 - q) * y ≤ t) :
    ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
      p.bit = tenBit P.bit ∧ p.route none = q ∧ (∀ e, p.route (some e) = P.route e) ∧
      reviewRate tenLaw p = 11 / 20 * q + 9 / 20 * reviewRate eightLaw P ∧
      (∀ h, classErr tenLaw p h ≤ t) ∧
      meanErr tenLaw p ≤
        9 / 20 * m + (143 / 270 * ((1 - q) * (1 - y)) + 11 / 540 * ((1 - q) * y)) :=
  ⟨tenPolicy P q y q0 q1 y0 y1, rfl, rfl, fun _ => rfl,
    ten_ext_rate P q y q0 q1 y0 y1,
    ten_ext_class P q y m t q0 q1 y0 y1 hP hm h1 h2,
    ten_ext_mean P q y m q0 q1 y0 y1 hP⟩

theorem ten_route_all (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (c : ℝ)
    (hn : p.route none = c) (hs : ∀ e, p.route (some e) = c) : ∀ o, p.route o = c := by
  intro o
  cases o with
  | none => exact hn
  | some e => exact hs e

/-! ### Ten-class level sets -/

/-- Worst-class error at most `t` and mean error at most the free Bayes mean error 541/2700. -/
def TenMeets (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (t : ℝ) : Prop :=
  (∀ h, classErr tenLaw p h ≤ t) ∧ meanErr tenLaw p ≤ 541 / 2700

def tenFreeMeans : Set ℝ :=
  setOf (fun m : ℝ => ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
    (∀ o, p.route o = 0) ∧ meanErr tenLaw p = m)

def tenFullLevels : Set ℝ :=
  setOf (fun t : ℝ => ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
    (∀ o, p.route o = 1) ∧ TenMeets p t)

/-- The optimized safeguarded full-review level of partition `s` is within 1/100 of `v`. -/
def TenEligible (v : ℝ) (s : Sum (Fin 8) Bool → Bool) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
    p.bit = s ∧ (∀ o, p.route o = 1) ∧ TenMeets p (v + 1 / 100 + d)

/-- Joint design within half review, with the mean-accuracy safeguard. -/
def tenJointLevels : Set ℝ :=
  setOf (fun t : ℝ => ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
    reviewRate tenLaw p ≤ 1 / 2 ∧ TenMeets p t)

/-- Joint design within half review when the mean-accuracy safeguard is dropped. -/
def tenOpenLevels : Set ℝ :=
  setOf (fun t : ℝ => ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
    reviewRate tenLaw p ≤ 1 / 2 ∧ ∀ h, classErr tenLaw p h ≤ t)

/-- Safeguarded adaptive refitting over every eligible partition. -/
def tenRefitLevels (v : ℝ) : Set ℝ :=
  setOf (fun t : ℝ => ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
    TenEligible v p.bit ∧ reviewRate tenLaw p ≤ 1 / 2 ∧ TenMeets p t)

/-- Safeguarded constant-half joint design. -/
def tenHalfLevels : Set ℝ :=
  setOf (fun t : ℝ => ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
    (∀ o, p.route o = 1 / 2) ∧ TenMeets p t)

/-! ### Free and full review, and the eligible partitions -/

theorem ten_free_lower (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)))
    (hr : ∀ o, p.route o = 0) : 541 / 2700 ≤ meanErr tenLaw p := by
  have h1 := eight_const_bound (foldPolicy p) 0
    (fun e => (fold_route p e).trans (hr (some e)))
  have h2 := ten_mean_lower p
  have h3 := ten_pair_bound p
  have h4 := ten_major_nonneg p
  rw [hr none] at h3
  linarith

/-- The free Bayes mean error of the ten-class law is 541/2700. -/
theorem ten_free_bayes : IsLeast tenFreeMeans (541 / 2700) := by
  obtain ⟨p, hbit, hn, hs, hspend, hclass, hm⟩ := ten_build (eightPolicy parityBits skipFree skipFree_le)
    0 1 (2 / 5) 1 (by linarith) (by linarith) (by linarith) (by linarith) free_meets.1
    (by linarith) (by linarith) (by linarith)
  have hall := ten_route_all p 0 hn (fun e => (hs e).trans (free_route e))
  have hup : meanErr tenLaw p ≤ 541 / 2700 := by linarith
  refine ⟨⟨p, hall, le_antisymm hup (ten_free_lower p hall)⟩, ?_⟩
  intro m hmem
  obtain ⟨p', hr, he⟩ := hmem
  have h := ten_free_lower p' hr
  linarith

theorem ten_full_exists :
    ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
      p.bit = tenBit parityBits ∧ (∀ o, p.route o = 1) ∧ TenMeets p (1 / 8) := by
  obtain ⟨p, hb, hn, hs, hspend, ht, hm⟩ := ten_build (eightPolicy parityBits skipFull skipFull_le)
    1 1 (1 / 8) (1 / 8) (by linarith) (by linarith) (by linarith) (by linarith) full_meets.1
    (by linarith) (by linarith) (by linarith)
  have hall := ten_route_all p 1 hn (fun e => (hs e).trans (full_route e))
  have hup : meanErr tenLaw p ≤ 541 / 2700 := by linarith
  exact ⟨p, hb.trans (congrArg tenBit (eight_bit parityBits skipFull skipFull_le)), hall,
    ⟨ht, hup⟩⟩

theorem ten_full_optimum : IsLeast tenFullLevels (1 / 8) := by
  obtain ⟨p, hbit, hr, hm⟩ := ten_full_exists
  refine ⟨⟨p, hr, hm⟩, ?_⟩
  intro t hmem
  obtain ⟨p', hr', hm'⟩ := hmem
  have h1 := full_floor (foldPolicy p') (fun e => (fold_route p' e).trans (hr' (some e)))
  have h2 := ten_level p' t hm'.1
  linarith

theorem ten_parity_near : TenEligible (1 / 8) (tenBit parityBits) := by
  intro d hd
  obtain ⟨p, hb, hr, hm⟩ := ten_full_exists
  exact ⟨p, hb, hr, ⟨fun h => le_trans (hm.1 h) (by linarith), hm.2⟩⟩

/-- A full-review policy with worst-class error below 11/80 leaves exactly four cross edges and
no cycle edge uncut. -/
theorem full_restrict (q : Policy (Fin 8) (Bool × Fin 8)) (t : ℝ) (hr : ∀ e, q.route e = 1)
    (ht : ∀ h, classErr eightLaw q h ≤ t) (hlt : t < 11 / 80) :
    crossTotal q.bit = 4 ∧ cycleTotal q.bit = 0 := by
  have h1 := eight_const_bound q 1 hr
  have h2 := eight_mean_le q t ht
  have h4 : 5 * (crossTotal q.bit : ℝ) + 3 * (cycleTotal q.bit : ℝ) < 22 := by linarith
  have h5r : ((5 * crossTotal q.bit + 3 * cycleTotal q.bit : ℕ) : ℝ) < ((22 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact h4
  have h5 : 5 * crossTotal q.bit + 3 * cycleTotal q.bit < 22 := Nat.cast_lt.mp h5r
  have h := certificate (q.bit 0) (q.bit 1) (q.bit 2) (q.bit 3) (q.bit 4) (q.bit 5)
    (q.bit 6) (q.bit 7)
  unfold crossTotal cycleTotal at h5 ⊢
  constructor
  · omega
  · omega

/-- Every eligible ten-class partition separates the new pair and restricts to an eight-class
partition with four uncut cross edges and no uncut cycle edge. -/
theorem ten_eligible_restrict (s : Sum (Fin 8) Bool → Bool) (h : TenEligible (1 / 8) s) :
    crossTotal (fun i => s (Sum.inl i)) = 4 ∧ cycleTotal (fun i => s (Sum.inl i)) = 0 ∧
      s (Sum.inr true) ≠ s (Sum.inr false) := by
  obtain ⟨p, hb, hr, hm⟩ := h (1 / 500) (by linarith)
  have ht : ∀ i, classErr eightLaw (foldPolicy p) i ≤ 1 / 8 + 1 / 100 + 1 / 500 :=
    fun i => le_trans (fold_class p i) (hm.1 (Sum.inl i))
  have hf := full_restrict (foldPolicy p) (1 / 8 + 1 / 100 + 1 / 500)
    (fun e => (fold_route p e).trans (hr (some e))) ht (by linarith)
  have hs : (foldPolicy p).bit = fun i => s (Sum.inl i) :=
    (fold_bit p).trans (funext (fun i => congrFun hb (Sum.inl i)))
  rw [hs] at hf
  refine ⟨hf.1, hf.2, ?_⟩
  intro hc
  have hc' : p.bit (Sum.inr true) = p.bit (Sum.inr false) :=
    (congrFun hb (Sum.inr true)).trans (hc.trans (congrFun hb (Sum.inr false)).symm)
  have h1 := ten_pair_same p hc'
  have h2 := hm.1 (Sum.inr true)
  have h3 := hm.1 (Sum.inr false)
  rw [ten_class_major] at h2
  rw [ten_class_minor] at h3
  linarith

/-! ### Lower bounds for arbitrary real-valued ten-class policies -/

theorem ten_joint_lower (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (t : ℝ)
    (hb : reviewRate tenLaw p ≤ 1 / 2) (hm : TenMeets p t) : 21 / 100 ≤ t := by
  have h1 := eight_joint_bound (foldPolicy p)
  have h2 := ten_level p t hm.1
  have h3 := ten_pair_bound p
  have h4 := hm.1 (Sum.inr false)
  rw [ten_class_minor] at h4
  have h5 := ten_mean_lower p
  have h6 := hm.2
  rw [ten_fold_rate] at hb
  linarith

theorem ten_open_lower (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (t : ℝ)
    (hb : reviewRate tenLaw p ≤ 1 / 2) (hc : ∀ h, classErr tenLaw p h ≤ t) :
    41 / 200 ≤ t := by
  have h1 := eight_joint_bound (foldPolicy p)
  have h2 := ten_level p t hc
  have h3 := ten_pair_bound p
  have h4 := hc (Sum.inr false)
  have h5 := hc (Sum.inr true)
  rw [ten_class_minor] at h4
  rw [ten_class_major] at h5
  rw [ten_fold_rate] at hb
  linarith

theorem ten_refit_lower (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (t : ℝ)
    (he : TenEligible (1 / 8) p.bit) (hb : reviewRate tenLaw p ≤ 1 / 2) (hm : TenMeets p t) :
    477 / 2030 ≤ t := by
  have hx : crossTotal (foldPolicy p).bit = 4 := by
    rw [fold_bit]
    exact (ten_eligible_restrict p.bit he).1
  have h1 := eight_refit_bound (foldPolicy p) hx
  have h2 := ten_level p t hm.1
  have h3 := ten_pair_bound p
  have h4 := hm.1 (Sum.inr false)
  rw [ten_class_minor] at h4
  have h5 := ten_mean_lower p
  have h6 := hm.2
  rw [ten_fold_rate] at hb
  linarith

theorem ten_half_lower (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (t : ℝ)
    (hr : ∀ o, p.route o = 1 / 2) (hm : TenMeets p t) : 7887 / 22000 ≤ t := by
  have h1 := eight_const_bound (foldPolicy p) (1 / 2)
    (fun e => (fold_route p e).trans (hr (some e)))
  have h2 := total_cert_real (foldPolicy p).bit
  have h3 := ten_pair_bound p
  rw [hr none] at h3
  have h4 := hm.1 (Sum.inr false)
  rw [ten_class_minor] at h4
  have h5 := ten_mean_lower p
  have h6 := hm.2
  linarith

/-! ### Exchange rate and exact profiles at the half-review optima -/

/-- Mean error, expenditure and worst-class error trade off at fixed rates. -/
theorem ten_tradeoff (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (t : ℝ)
    (hc : ∀ h, classErr tenLaw p h ≤ t) :
    2366 ≤ 2700 * meanErr tenLaw p + 2600 * reviewRate tenLaw p + 2500 * t := by
  have h1 := eight_joint_bound (foldPolicy p)
  have h2 := ten_level p t hc
  have h3 := ten_pair_bound p
  have h4 := hc (Sum.inr false)
  rw [ten_class_minor] at h4
  have h5 := ten_mean_lower p
  have h6 := ten_fold_rate p
  linarith

/-- Eight values bounded by `t` whose average reaches `t` all reach `t`. -/
theorem level_sharp (f : Fin 8 → ℝ) (t : ℝ) (hf : ∀ i, f i ≤ t)
    (hs : t ≤ ∑ i, f i / 8) : ∀ i, t ≤ f i := by
  have k : (∑ i, f i / 8) = f 0 / 8 + f 1 / 8 + f 2 / 8 + f 3 / 8 + f 4 / 8 + f 5 / 8 +
      f 6 / 8 + f 7 / 8 := sum8 (fun i => f i / 8)
  have a0 := hf 0
  have a1 := hf 1
  have a2 := hf 2
  have a3 := hf 3
  have a4 := hf 4
  have a5 := hf 5
  have a6 := hf 6
  have a7 := hf 7
  exact forall8 _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

theorem ten_old_sharp (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (t : ℝ)
    (hc : ∀ h, classErr tenLaw p h ≤ t) (k : t ≤ meanErr eightLaw (foldPolicy p)) :
    ∀ i : Fin 8, classErr tenLaw p (Sum.inl i) = t := by
  have s := level_sharp (classErr eightLaw (foldPolicy p)) t
    (fun i => le_trans (fold_class p i) (hc (Sum.inl i)))
    (le_trans k (le_of_eq (eight_mean_avg (foldPolicy p))))
  exact fun i => le_antisymm (hc (Sum.inl i)) (le_trans (s i) (fold_class p i))

/-- Every safeguarded half-review policy at the optimum 21/100 spends exactly 1/2, has mean
error exactly 541/2700 and has the same class-conditional error profile. -/
theorem ten_joint_rigid (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)))
    (hb : reviewRate tenLaw p ≤ 1 / 2) (hm : TenMeets p (21 / 100)) :
    reviewRate tenLaw p = 1 / 2 ∧ meanErr tenLaw p = 541 / 2700 ∧ p.route none = 329 / 550 ∧
      (∀ i : Fin 8, classErr tenLaw p (Sum.inl i) = 21 / 100) ∧
      classErr tenLaw p (Sum.inr true) = 211 / 1100 ∧
      classErr tenLaw p (Sum.inr false) = 21 / 100 := by
  have h0 := ten_tradeoff p (21 / 100) hm.1
  have h1 := eight_joint_bound (foldPolicy p)
  have h2 := ten_level p (21 / 100) hm.1
  have h3 := ten_pair_bound p
  have h4 := hm.1 (Sum.inr false)
  rw [ten_class_minor] at h4
  have h5 := ten_mean_lower p
  have h6 := hm.2
  have h7 := ten_fold_rate p
  have k : 21 / 100 ≤ meanErr eightLaw (foldPolicy p) := by linarith
  exact ⟨by linarith, by linarith, by linarith, ten_old_sharp p (21 / 100) hm.1 k,
    (ten_class_major p).trans (by linarith), (ten_class_minor p).trans (by linarith)⟩

/-- Without the safeguard, every half-review policy at the optimum 41/200 spends exactly 1/2
and equalizes all ten class errors, so its mean error is 41/200. -/
theorem ten_open_rigid (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)))
    (hb : reviewRate tenLaw p ≤ 1 / 2) (hc : ∀ h, classErr tenLaw p h ≤ 41 / 200) :
    reviewRate tenLaw p = 1 / 2 ∧ meanErr tenLaw p = 41 / 200 ∧ p.route none = 59 / 100 ∧
      ∀ h, classErr tenLaw p h = 41 / 200 := by
  have h1 := eight_joint_bound (foldPolicy p)
  have h2 := ten_level p (41 / 200) hc
  have h3 := ten_pair_bound p
  have h4 := hc (Sum.inr false)
  have h5 := hc (Sum.inr true)
  rw [ten_class_minor] at h4
  rw [ten_class_major] at h5
  have h6 := ten_mean_lower p
  have h7 := ten_fold_rate p
  have k : 41 / 200 ≤ meanErr eightLaw (foldPolicy p) := by linarith
  have pos : ∀ h, 0 < tenLaw.prior h := by
    intro h
    cases h with
    | inl i =>
      rw [ten_prior_old]
      linarith
    | inr b =>
      cases b
      · rw [ten_prior_minor]
        linarith
      · rw [ten_prior_major]
        linarith
  have h8 := mean_le_worst tenLaw p (41 / 200) pos ten_total hc
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  intro h
  cases h with
  | inl i => exact ten_old_sharp p (41 / 200) hc k i
  | inr b =>
    cases b
    · rw [ten_class_minor]
      linarith
    · rw [ten_class_major]
      linarith

/-- L-versus-R partition with opposite bits on the new pair, reviewing each cross observation
with probability `a` and no cycle observation. -/
def SideRouted (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (a : ℝ) : Prop :=
  p.bit = tenBit sideBits ∧
    ∀ i : Fin 8, p.route (some (false, i)) = a ∧ p.route (some (true, i)) = 0

theorem side_routed (W : Policy (Fin 8) (Bool × Fin 8))
    (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (a : ℝ)
    (hW : W.bit = sideBits ∧ ∀ e, W.route e =
      a * (eightPolicy sideBits skipJoint skipJoint_le).route e +
        (1 - a) * (eightPolicy sideBits skipFree skipFree_le).route e)
    (hb : p.bit = tenBit W.bit) (hs : ∀ e, p.route (some e) = W.route e) :
    SideRouted p a := by
  have z : ∀ e, (eightPolicy sideBits skipFree skipFree_le).route e = 0 := by
    intro e
    have c : (skipFree e : ℝ) = 6 := by simp [skipFree]
    rw [eight_route]
    linarith
  refine ⟨hb.trans (congrArg tenBit hW.1), fun i => ?_⟩
  constructor
  · have c : (skipJoint (false, i) : ℝ) = 0 := by simp [skipJoint]
    have r : (eightPolicy sideBits skipJoint skipJoint_le).route (false, i) = 1 := by
      rw [eight_route]
      linarith
    rw [hs, hW.2, r, z]
    simp
  · have c : (skipJoint (true, i) : ℝ) = 6 := by simp [skipJoint]
    have r : (eightPolicy sideBits skipJoint skipJoint_le).route (true, i) = 0 := by
      rw [eight_route]
      linarith
    rw [hs, hW.2, r, z]
    simp

/-! ### Attaining policies -/

/-- L-versus-R partition, cross-review probability 19/25, new-pair review probability 329/550
and unreviewed majority guess 231/442. -/
theorem ten_joint_exists :
    ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
      SideRouted p (19 / 25) ∧
      reviewRate tenLaw p ≤ 1 / 2 ∧ TenMeets p (21 / 100) := by
  obtain ⟨W, hWb, hW, hc⟩ := blend_build sideBits skipJoint skipFree skipJoint_le skipFree_le
    (19 / 25) (3 / 20) (2 / 5) (by linarith) (by linarith) joint_meets side_free_meets
  rw [joint_rate, side_free_rate] at hW
  have hc' : ∀ h, classErr eightLaw W h ≤ 21 / 100 := fun h => le_trans (hc h) (by linarith)
  obtain ⟨p, hbit, hn, hs, hr, ht, hm⟩ := ten_build W (329 / 550) (231 / 442) (21 / 100) (21 / 100)
    (by linarith) (by linarith) (by linarith) (by linarith) hc' (by linarith)
    (by linarith) (by linarith)
  rw [hW] at hr
  have hrate : reviewRate tenLaw p ≤ 1 / 2 := by linarith
  have hup : meanErr tenLaw p ≤ 541 / 2700 := by linarith
  exact ⟨p, side_routed W p (19 / 25) hWb hbit hs, hrate, ⟨ht, hup⟩⟩

/-- Without the safeguard: cross-review probability 39/50, new-pair review probability 59/100
and a fair unreviewed guess. -/
theorem ten_open_exists :
    ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
      SideRouted p (39 / 50) ∧
      reviewRate tenLaw p ≤ 1 / 2 ∧ ∀ h, classErr tenLaw p h ≤ 41 / 200 := by
  obtain ⟨W, hWb, hW, hc⟩ := blend_build sideBits skipJoint skipFree skipJoint_le skipFree_le
    (39 / 50) (3 / 20) (2 / 5) (by linarith) (by linarith) joint_meets side_free_meets
  rw [joint_rate, side_free_rate] at hW
  have hc' : ∀ h, classErr eightLaw W h ≤ 41 / 200 := fun h => le_trans (hc h) (by linarith)
  obtain ⟨p, hbit, hn, hs, hr, ht, hm⟩ := ten_build W (59 / 100) (1 / 2) (41 / 200) (41 / 200)
    (by linarith) (by linarith) (by linarith) (by linarith) hc' (by linarith)
    (by linarith) (by linarith)
  rw [hW] at hr
  have hrate : reviewRate tenLaw p ≤ 1 / 2 := by linarith
  exact ⟨p, side_routed W p (39 / 50) hWb hbit hs, hrate, ht⟩

/-- Parity partition reviewing every cut cross edge and each cycle edge with probability
325/1218, new-pair review probability 2659/4466 and unreviewed majority guess 5247/9035. -/
theorem ten_refit_exists :
    ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
      p.bit = tenBit parityBits ∧ reviewRate tenLaw p ≤ 1 / 2 ∧ TenMeets p (477 / 2030) := by
  obtain ⟨W, hWb, hW, hc⟩ := blend_build parityBits (skipRefit 3) (skipRefit 6) skipRefit_le
    skipHold_le (325 / 609) (1 / 5) (11 / 40) (by linarith) (by linarith) refit_meets hold_meets
  rw [refit_rate, hold_rate] at hW
  have hc' : ∀ h, classErr eightLaw W h ≤ 477 / 2030 := fun h => le_trans (hc h) (by linarith)
  obtain ⟨p, hb, hn, hs, hr, ht, hm⟩ := ten_build W (2659 / 4466) (5247 / 9035) (477 / 2030)
    (477 / 2030) (by linarith) (by linarith) (by linarith) (by linarith) hc' (by linarith)
    (by linarith) (by linarith)
  rw [hW] at hr
  have hrate : reviewRate tenLaw p ≤ 1 / 2 := by linarith
  have hup : meanErr tenLaw p ≤ 541 / 2700 := by linarith
  exact ⟨p, hb.trans (congrArg tenBit hWb.1), hrate, ⟨ht, hup⟩⟩

theorem ten_half_exists :
    ∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)),
      (∀ o, p.route o = 1 / 2) ∧ TenMeets p (7887 / 22000) := by
  obtain ⟨p, hbit, hn, hs, hspend, ht, hm⟩ := ten_build (eightPolicy parityBits skipHalf skipHalf_le)
    (1 / 2) (7887 / 11000) (21 / 80) (7887 / 22000) (by linarith) (by linarith) (by linarith)
    (by linarith) half_meets.1 (by linarith) (by linarith) (by linarith)
  have hall := ten_route_all p (1 / 2) hn (fun e => (hs e).trans (half_route e))
  have hup : meanErr tenLaw p ≤ 541 / 2700 := by linarith
  exact ⟨p, hall, ⟨ht, hup⟩⟩

/-! ### Exact ten-class values and strict binding -/

theorem ten_joint_optimum : IsLeast tenJointLevels (21 / 100) := by
  obtain ⟨p, hside, hb, hm⟩ := ten_joint_exists
  refine ⟨⟨p, hb, hm⟩, ?_⟩
  intro t hmem
  obtain ⟨p', hb', hm'⟩ := hmem
  exact ten_joint_lower p' t hb' hm'

theorem ten_open_optimum : IsLeast tenOpenLevels (41 / 200) := by
  obtain ⟨p, hside, hb, hc⟩ := ten_open_exists
  refine ⟨⟨p, hb, hc⟩, ?_⟩
  intro t hmem
  obtain ⟨p', hb', hc'⟩ := hmem
  exact ten_open_lower p' t hb' hc'

theorem ten_refit_optimum : IsLeast (tenRefitLevels (1 / 8)) (477 / 2030) := by
  obtain ⟨p, hbit, hb, hm⟩ := ten_refit_exists
  have he : TenEligible (1 / 8) p.bit := by
    rw [hbit]
    exact ten_parity_near
  refine ⟨⟨p, he, hb, hm⟩, ?_⟩
  intro t hmem
  obtain ⟨p', he', hb', hm'⟩ := hmem
  exact ten_refit_lower p' t he' hb' hm'

theorem ten_half_optimum : IsLeast tenHalfLevels (7887 / 22000) := by
  obtain ⟨p, hr, hm⟩ := ten_half_exists
  refine ⟨⟨p, hr, hm⟩, ?_⟩
  intro t hmem
  obtain ⟨p', hr', hm'⟩ := hmem
  exact ten_half_lower p' t hr' hm'

/-- Strict binding: any half-review policy with worst-class error below 21/100 has mean error
strictly above the free Bayes mean error. -/
theorem ten_binding (p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8))) (t : ℝ)
    (hb : reviewRate tenLaw p ≤ 1 / 2) (hc : ∀ h, classErr tenLaw p h ≤ t)
    (hlt : t < 21 / 100) : 541 / 2700 < meanErr tenLaw p := by
  by_cases h : 541 / 2700 < meanErr tenLaw p
  · exact h
  · have h' := ten_joint_lower p t hb ⟨hc, not_lt.mp h⟩
    exact absurd hlt (not_lt.mpr h')

/-- The two stated ten-class witnesses with their exact partition, routing, expenditure, mean
error and class-conditional errors. The safeguard holds with equality at the first one. -/
theorem ten_exact_profiles :
    (∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)), SideRouted p (19 / 25) ∧
      reviewRate tenLaw p = 1 / 2 ∧ meanErr tenLaw p = 541 / 2700 ∧ p.route none = 329 / 550 ∧
      (∀ i : Fin 8, classErr tenLaw p (Sum.inl i) = 21 / 100) ∧
      classErr tenLaw p (Sum.inr true) = 211 / 1100 ∧
      classErr tenLaw p (Sum.inr false) = 21 / 100) ∧
    (∃ p : Policy (Sum (Fin 8) Bool) (Option (Bool × Fin 8)), SideRouted p (39 / 50) ∧
      reviewRate tenLaw p = 1 / 2 ∧ meanErr tenLaw p = 41 / 200 ∧ p.route none = 59 / 100 ∧
      ∀ h, classErr tenLaw p h = 41 / 200) := by
  constructor
  · obtain ⟨p, hs, hb, hm⟩ := ten_joint_exists
    exact ⟨p, hs, ten_joint_rigid p hb hm⟩
  · obtain ⟨p, hs, hb, hc⟩ := ten_open_exists
    exact ⟨p, hs, ten_open_rigid p hb hc⟩

/-- Final ten-class separation with a strictly binding mean-accuracy safeguard. The law is
normalized, its free Bayes mean error is 541/2700 and its full-review optimum is 1/8. At half
review the safeguarded joint optimum is 21/100, against 41/200 when the safeguard is dropped.
Safeguarded adaptive refitting over every eligible partition has exact value 477/2030 and
safeguarded constant-half joint design has exact value 7887/22000. -/
theorem ten_class_separation :
    (∑ h, tenLaw.prior h = 1) ∧
    IsLeast tenFreeMeans (541 / 2700) ∧ IsLeast tenFullLevels (1 / 8) ∧
    IsLeast tenJointLevels (21 / 100) ∧ IsLeast tenOpenLevels (41 / 200) ∧
    IsLeast (tenRefitLevels (1 / 8)) (477 / 2030) ∧ IsLeast tenHalfLevels (7887 / 22000) ∧
    (41 / 200 : ℝ) < 21 / 100 ∧
    (21 / 100 : ℝ) + 29 / 2600 ≤ 477 / 2030 ∧ (21 / 100 : ℝ) + 1 / 100 ≤ 477 / 2030 ∧
    (21 / 100 : ℝ) + 4 / 100 ≤ 7887 / 22000 :=
  ⟨ten_total, ten_free_bayes, ten_full_optimum, ten_joint_optimum, ten_open_optimum,
    ten_refit_optimum, ten_half_optimum, by linarith, by linarith, by linarith, by linarith⟩

end FixedBit