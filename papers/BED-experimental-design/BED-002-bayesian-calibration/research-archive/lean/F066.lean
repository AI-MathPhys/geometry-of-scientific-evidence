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
# refit_only_price: partial formalisation

Pointwise, averaging and arithmetic lemmas for the family n = 5 s + 1, e = s / n. The namespace
`RefitWitness` below defines the complete s = 1 game and proves its exact purchase rates. The
game-level statement for general s is not formalised.
-/

namespace RefitOnlyPrice

/-! ## Part 1. Pointwise layer (arbitrary state type W and action type A) -/

/-- Success indicator of the deterministic binary question `Q` with decoder `d` in state `w`.
The acceptability relation `acc` is the indicator utility with tolerance zero. -/
def success {W A : Type} (acc : W → A → Bool) (Q : W → Bool) (d : Bool → A) (w : W) : Bool :=
  acc w (d (Q w))

/-- Hit indicator of the two-action list `{a, b}` in state `w`. -/
def hit {W A : Type} (acc : W → A → Bool) (a b : A) (w : W) : Bool :=
  acc w a || acc w b

/-- The decoder sending answer `false` to `a` and answer `true` to `b`. -/
def dec2 {A : Type} (a b : A) : Bool → A
  | false => a
  | true => b

theorem bor_left (a b : Bool) (h : a = true) : (a || b) = true := by
  subst h
  rfl

theorem bor_right (a b : Bool) (h : b = true) : (a || b) = true := by
  subst h
  cases a <;> rfl

/-- List reduction: once all state-independent randomness is frozen, success of a binary
question with a decoder is bounded by the hit indicator of the list of the two decoded
actions. -/
theorem success_le_hit {W A : Type} (acc : W → A → Bool) (Q : W → Bool) (d : Bool → A)
    (w : W) (h : success acc Q d w = true) : hit acc (d false) (d true) w = true := by
  have key : ∀ q : Bool, acc w (d q) = true →
      (acc w (d false) || acc w (d true)) = true := by
    intro q hq
    cases q with
    | false => exact bor_left _ _ hq
    | true => exact bor_right _ _ hq
  exact key (Q w) h

/-- Converse: every two-action list attains its hit indicator in every state by a suitable
deterministic binary question (all deterministic questions are allowed). -/
theorem hit_attained {W A : Type} (acc : W → A → Bool) (a b : A) :
    ∃ (Q : W → Bool) (d : Bool → A),
      d false = a ∧ d true = b ∧ ∀ w, success acc Q d w = hit acc a b w := by
  refine ⟨fun w => !(acc w a), dec2 a b, rfl, rfl, ?_⟩
  intro w
  show acc w (dec2 a b (!(acc w a))) = (acc w a || acc w b)
  cases h : acc w a with
  | false => rfl
  | true => exact h

/-- Forced answers: if the decoder succeeds in a state where exactly one of its two decoded
actions is acceptable, then the answer identifies the acceptable endpoint. This is a
property of the question partition and does not depend on labels. -/
theorem answer_identifies_endpoint {W A : Type} (acc : W → A → Bool) (Q : W → Bool)
    (d : Bool → A) (w : W)
    (hs : success acc Q d w = true)
    (hsingle : acc w (d false) ≠ acc w (d true)) :
    Q w = acc w (d true) := by
  have key : ∀ q : Bool, acc w (d q) = true → q = acc w (d true) := by
    intro q hq
    cases q with
    | false =>
      cases ht : acc w (d true) with
      | false => rfl
      | true => exact absurd (hq.trans ht.symm) hsingle
    | true => exact hq.symm
  exact key (Q w) hs

/-- Orbit pairing behind the refitting obstruction. Let `d` be a witnessing decoder whose
decoded pair is single in `w`, and let `w'` be a state with the same acceptability on that
pair on which `d` also succeeds (for instance `w` with one designated Y pair flipped).
Then the answers agree, and for any refitted decoder `d'` whose two decoded actions both
change acceptability between `w` and `w'`, exactly one of the two states is a success. -/
theorem refit_flip {W A : Type} (acc : W → A → Bool) (Q : W → Bool) (d d' : Bool → A)
    (w w' : W)
    (hs : success acc Q d w = true) (hs' : success acc Q d w' = true)
    (hsingle : acc w (d false) ≠ acc w (d true))
    (hf : acc w' (d false) = acc w (d false)) (ht : acc w' (d true) = acc w (d true))
    (hflip : ∀ q : Bool, acc w' (d' q) = !(acc w (d' q))) :
    Q w' = Q w ∧ success acc Q d' w' = !(success acc Q d' w) := by
  have h1 : Q w = acc w (d true) := answer_identifies_endpoint acc Q d w hs hsingle
  have hsingle' : acc w' (d false) ≠ acc w' (d true) :=
    fun h => hsingle (hf.symm.trans (h.trans ht))
  have h2 : Q w' = acc w' (d true) := answer_identifies_endpoint acc Q d w' hs' hsingle'
  have hQ : Q w' = Q w := h2.trans (ht.trans h1.symm)
  refine ⟨hQ, ?_⟩
  show acc w' (d' (Q w')) = !(acc w (d' (Q w)))
  rw [hQ]
  exact hflip (Q w)

/-!
## Part 2. The witness s = 1 (n = 6, e = 1/6, 24 actions)

Coefficients are average successes under L and H in units of 1/360. Masses are natural numbers
and `S` is guaranteed success times total mass. Priors: R = (L + H) / 2, D = (5 L + H) / 6.
-/

/-- The s = 1 table agrees with the family formulas of Part 3 (units 1/72 rescaled by 5),
with the cross-X miss counts 20 and 2 out of 60 lists, and with the X-and-Y miss
probabilities 7/24 and 24/144. -/
theorem s1_table_consistency :
    5 * (24 * 1 + 6) = 150 ∧ 5 * (48 * 1 + 6) = 270 ∧
    5 * (30 * 1 + 6) = 180 ∧ 5 * (18 * 1 + 6) = 120 ∧
    5 * (48 * 1 + 12) = 300 ∧
    5 * (60 * 1 + 12) = 360 ∧ 5 * (36 * 1 + 12) = 240 ∧
    5 * (36 * 1 + 6) = 210 ∧
    5 * (45 * 1 + 9) = 270 ∧
    5 * (28 * 1 + 6) = 170 ∧ 5 * (42 * 1 + 9) = 255 ∧
    60 * 240 = 360 * (60 - 20) ∧ 60 * 348 = 360 * (60 - 2) ∧
    24 * 255 = 360 * (24 - 7) ∧ 144 * 300 = 360 * (144 - 24) := by
  decide

/-- Unassisted dual bound (prior D): no lottery over singletons guarantees more than x. -/
theorem s1_unassisted_dual (aX aY S : Nat)
    (hL : S ≤ 150 * aX + 180 * aY)
    (hH : S ≤ 270 * aX + 120 * aY) :
    S ≤ 170 * (aX + aY) := by
  omega

/-- Unassisted primal: X with mass 1 and Y with mass 2 give exactly x in both state types. -/
theorem s1_unassisted_primal :
    170 * (1 + 2) = 150 * 1 + 180 * 2 ∧ 170 * (1 + 2) = 270 * 1 + 120 * 2 := by
  decide

/-- Full-purchase dual bound (prior R): no mixture of decoded lists guarantees more than y. -/
theorem s1_full_dual (bX bY pX pY cX cY cXY S : Nat)
    (hL : S ≤ 150 * bX + 180 * bY + 300 * pX + 360 * pY + 240 * cX + 270 * cY + 255 * cXY)
    (hH : S ≤ 270 * bX + 120 * bY + 300 * pX + 240 * pY + 348 * cX + 270 * cY + 300 * cXY) :
    S ≤ 300 * (bX + bY + pX + pY + cX + cY + cXY) := by
  omega

/-- Class-level description of the full-purchase optimal face: a mixture guaranteeing y
puts all of its mass on designated X pairs. -/
theorem s1_face (bX bY pX pY cX cY cXY S : Nat)
    (hL : S ≤ 150 * bX + 180 * bY + 300 * pX + 360 * pY + 240 * cX + 270 * cY + 255 * cXY)
    (hH : S ≤ 270 * bX + 120 * bY + 300 * pX + 240 * pY + 348 * cX + 270 * cY + 300 * cXY)
    (hopt : 300 * (bX + bY + pX + pY + cX + cY + cXY) ≤ S) :
    bX = 0 ∧ bY = 0 ∧ pY = 0 ∧ cX = 0 ∧ cY = 0 ∧ cXY = 0 := by
  first
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | omega

/-- Joint dual bound (prior R): reaching the target t requires purchase mass at least half
of the total mass. Masses `aX aY` do not purchase, all other masses purchase. -/
theorem s1_joint_dual (aX aY bX bY pX pY cX cY cXY S : Nat)
    (hL : S ≤ 150 * aX + 180 * aY + 150 * bX + 180 * bY + 300 * pX + 360 * pY
            + 240 * cX + 270 * cY + 255 * cXY)
    (hH : S ≤ 270 * aX + 120 * aY + 270 * bX + 120 * bY + 300 * pX + 240 * pY
            + 348 * cX + 270 * cY + 300 * cXY)
    (ht : 255 * (aX + aY + bX + bY + pX + pY + cX + cY + cXY) ≤ S) :
    aX + aY + bX + bY + pX + pY + cX + cY + cXY
      ≤ 2 * (bX + bY + pX + pY + cX + cY + cXY) := by
  omega

/-- Joint primal: an X singleton without purchase and a designated Y pair with purchase,
one unit of mass each, give exactly t in both state types. Hence q_J = 1/2. -/
theorem s1_joint_primal :
    255 * (1 + 1) = 150 * 1 + 360 * 1 ∧ 255 * (1 + 1) = 270 * 1 + 240 * 1 := by
  decide

/-- Restricted dual bound (prior D): on the optimal question face a refitted designated
Y pair has L-average at most 210 instead of 360 (mass `rY`). Reaching t then requires a
purchase fraction of at least 17/26. -/
theorem s1_restricted_dual (aX aY bX bY pX rY cX cY cXY S : Nat)
    (hL : S ≤ 150 * aX + 180 * aY + 150 * bX + 180 * bY + 300 * pX + 210 * rY
            + 240 * cX + 270 * cY + 255 * cXY)
    (hH : S ≤ 270 * aX + 120 * aY + 270 * bX + 120 * bY + 300 * pX + 240 * rY
            + 348 * cX + 270 * cY + 300 * cXY)
    (ht : 255 * (aX + aY + bX + bY + pX + rY + cX + cY + cXY) ≤ S) :
    17 * (aX + aY + bX + bY + pX + rY + cX + cY + cXY)
      ≤ 26 * (bX + bY + pX + rY + cX + cY + cXY) := by
  omega

/-- Restricted primal: unassisted masses 3 and 6 together with designated X pairs of mass
17 give exactly t in both state types at purchase fraction 17/26. -/
theorem s1_restricted_primal :
    255 * (3 + 6 + 17) = 150 * 3 + 180 * 6 + 300 * 17 ∧
    255 * (3 + 6 + 17) = 270 * 3 + 120 * 6 + 300 * 17 ∧
    17 * (3 + 6 + 17) = 26 * 17 ∧
    26 < 2 * 17 := by
  decide

/-- Strict separation at s = 1: a restricted design with purchase fraction at most one half
that reaches t has zero mass. -/
theorem s1_restricted_half_impossible (aX aY bX bY pX rY cX cY cXY S : Nat)
    (hL : S ≤ 150 * aX + 180 * aY + 150 * bX + 180 * bY + 300 * pX + 210 * rY
            + 240 * cX + 270 * cY + 255 * cXY)
    (hH : S ≤ 270 * aX + 120 * aY + 270 * bX + 120 * bY + 300 * pX + 240 * rY
            + 348 * cX + 270 * cY + 300 * cXY)
    (ht : 255 * (aX + aY + bX + bY + pX + rY + cX + cY + cXY) ≤ S)
    (hhalf : bX + bY + pX + rY + cX + cY + cXY ≤ aX + aY) :
    aX + aY + bX + bY + pX + rY + cX + cY + cXY = 0 := by
  omega

/-!
## Part 3. The family (s arbitrary, n = 5 s + 1, e = s / n)

Numerators in units of 1/(12 n), in the order L, H:

* X singleton: 24 s + 6 and 48 s + 6
* Y singleton: 30 s + 6 and 18 s + 6
* designated X pair: 48 s + 12 and 48 s + 12
* designated Y pair: 60 s + 12 and 36 s + 12
* two Y actions from different pairs: at most 45 s + 9 in both types
* refitted designated Y pair on a face question: at most 36 s + 6 and at most 36 s + 12
* x = 28 s + 6, y = 48 s + 12, t = 42 s + 9, (1 + e) / 2 = 36 s + 6
-/

theorem mul_affine (m c s d : Nat) : m * (c * s + d) = c * (m * s) + d * m := by
  have e1 : m * (c * s + d) = m * (c * s) + m * d := Nat.mul_add _ _ _
  have e2 : m * (c * s) = c * (m * s) := Nat.mul_left_comm _ _ _
  have e3 : m * d = d * m := Nat.mul_comm _ _
  rw [e1, e2, e3]

theorem affine_mul_s (a b s : Nat) : (a * s + b) * s = a * (s * s) + b * s := by
  have e1 : (a * s + b) * s = a * s * s + b * s := Nat.add_mul _ _ _
  have e2 : a * s * s = a * (s * s) := Nat.mul_assoc _ _ _
  rw [e1, e2]

theorem affine_mul_affine (a b c d s : Nat) :
    (a * s + b) * (c * s + d) = c * (a * (s * s) + b * s) + d * (a * s + b) := by
  have e1 : (a * s + b) * (c * s + d) = c * ((a * s + b) * s) + d * (a * s + b) :=
    mul_affine (a * s + b) c s d
  have e2 : (a * s + b) * s = a * (s * s) + b * s := affine_mul_s a b s
  rw [e1, e2]

theorem affine_mul_lin (a b c s : Nat) :
    (a * s + b) * (c * s) = c * (a * (s * s) + b * s) := by
  have e1 : (a * s + b) * (c * s) = c * ((a * s + b) * s) := Nat.mul_left_comm _ _ _
  have e2 : (a * s + b) * s = a * (s * s) + b * s := affine_mul_s a b s
  rw [e1, e2]

/-- The table above is the source's list of probabilities multiplied by 12 n. In order:
(1 - e)/2, (1 + 3 e)/2, 1/2, (1 - 2 e)/2, y = 1 - e, 1, 1 - 2 e, x = (3 - e)/6,
t = (3 - e)/4, (1 + e)/2 and 3/4. -/
theorem fam_table (s n : Nat) (hn : n = 5 * s + 1) :
    (24 * s + 6) + 6 * s = 6 * n ∧
    48 * s + 6 = 6 * (n + 3 * s) ∧
    30 * s + 6 = 6 * n ∧
    (18 * s + 6) + 12 * s = 6 * n ∧
    (48 * s + 12) + 12 * s = 12 * n ∧
    60 * s + 12 = 12 * n ∧
    (36 * s + 12) + 24 * s = 12 * n ∧
    (28 * s + 6) + 2 * s = 6 * n ∧
    (42 * s + 9) + 3 * s = 9 * n ∧
    36 * s + 6 = 6 * (n + s) ∧
    45 * s + 9 = 9 * n := by
  first
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | omega

/-- The factors n + s, n - 3 s and n + 2 s used for an X action paired with a Y action. -/
theorem fam_XY_factors (s n : Nat) (hn : n = 5 * s + 1) :
    n + s = 6 * s + 1 ∧ (2 * s + 1) + 3 * s = n ∧ n + 2 * s = 7 * s + 1 := by
  first
    | (refine ⟨?_, ?_, ?_⟩ <;> omega)
    | omega

/-- Unassisted optimum. Under D both singleton types average exactly x, and the lottery
with X at probability 1/3 and Y at probability 2/3 gives exactly x in both state types. -/
theorem fam_unassisted (s : Nat) :
    5 * (24 * s + 6) + (48 * s + 6) = 6 * (28 * s + 6) ∧
    5 * (30 * s + 6) + (18 * s + 6) = 6 * (28 * s + 6) ∧
    1 * (24 * s + 6) + 2 * (30 * s + 6) = 3 * (28 * s + 6) ∧
    1 * (48 * s + 6) + 2 * (18 * s + 6) = 3 * (28 * s + 6) := by
  first
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    | omega

/-- Prior R. Singletons and cross-Y lists are strictly below y, both kinds of designated
pair average exactly y, and the H-coverage of a designated Y pair is strictly below y. -/
theorem fam_full_purchase (s : Nat) (hs : 1 ≤ s) :
    (24 * s + 6) + (48 * s + 6) < 2 * (48 * s + 12) ∧
    (30 * s + 6) + (18 * s + 6) < 2 * (48 * s + 12) ∧
    (48 * s + 12) + (48 * s + 12) = 2 * (48 * s + 12) ∧
    (60 * s + 12) + (36 * s + 12) = 2 * (48 * s + 12) ∧
    (45 * s + 9) + (45 * s + 9) < 2 * (48 * s + 12) ∧
    36 * s + 12 < 48 * s + 12 := by
  first
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | omega

/-- Prior D. Singletons average x < y, a designated X pair averages y, cross-Y lists are
below y, but the unrestricted coverage of a designated Y pair EXCEEDS y (third conjunct).
The refitting obstruction is therefore indispensable for the restricted dual bound. -/
theorem fam_D_bounds (s : Nat) (hs : 1 ≤ s) :
    28 * s + 6 < 48 * s + 12 ∧
    5 * (48 * s + 12) + (48 * s + 12) = 6 * (48 * s + 12) ∧
    6 * (48 * s + 12) < 5 * (60 * s + 12) + (36 * s + 12) ∧
    5 * (45 * s + 9) + (45 * s + 9) < 6 * (48 * s + 12) := by
  first
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    | omega

/-- Counting for two X actions from different designated pairs. The numbers of unordered
pairs of rejected X actions are C(6 s + 1, 2) = 18 s^2 + 3 s in type L and
C(2 s + 1, 2) = 2 s^2 + s in type H (subtract the s rejected designated pairs to get the
miss counts 18 s^2 + 2 s and 2 s^2). The number of lists is C(2 n, 2) - n = 2 n (n - 1),
and 2 n (n - 1) = 10 s n, so that e times the number of lists is 10 s^2. -/
theorem fam_crossX_counts (s : Nat) :
    (6 * s + 1) * (6 * s) = 2 * (18 * (s * s) + 3 * s) ∧
    (2 * s + 1) * (2 * s) = 2 * (2 * (s * s) + s) ∧
    (10 * s + 2) * (10 * s + 1) = 2 * ((5 * s + 1) + 2 * ((5 * s + 1) * (5 * s))) ∧
    2 * ((5 * s + 1) * (5 * s)) = 10 * (s * (5 * s + 1)) := by
  have h1 := affine_mul_lin 6 1 6 s
  have h2 := affine_mul_lin 2 1 2 s
  have h3 := affine_mul_affine 10 2 10 1 s
  have h4 := affine_mul_lin 5 1 5 s
  have h5 := mul_affine s 5 s 1
  first
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    | omega

/-- Two X actions from different designated pairs, miss counts against e times the number
of lists (10 s^2): the R-average miss exceeds e, the D-average miss exceeds e, and the
R-average miss equals e + 1/(10 n), stated as 20 s^2 + 2 s = 2 s (10 s + 1). -/
theorem fam_crossX_dual (s : Nat) (hs : 1 ≤ s) :
    2 * (10 * (s * s)) < (18 * (s * s) + 2 * s) + 2 * (s * s) ∧
    6 * (10 * (s * s)) < 5 * (18 * (s * s) + 2 * s) + 2 * (s * s) ∧
    (18 * (s * s) + 2 * s) + 2 * (s * s) = 2 * (s * (10 * s + 1)) := by
  have h := mul_affine s 10 s 1
  first
    | (refine ⟨?_, ?_, ?_⟩ <;> omega)
    | omega

/-- One X and one Y action. With miss probabilities (n + s)/(4 n) in L and
(n - 3 s)(n + 2 s)/(4 n^2) in H, multiplied by 4 n^2: the R-average miss exceeds e and the
D-average miss exceeds e. -/
theorem fam_XY (s : Nat) :
    8 * (s * (5 * s + 1)) < (6 * s + 1) * (5 * s + 1) + (2 * s + 1) * (7 * s + 1) ∧
    24 * (s * (5 * s + 1))
      < 5 * ((6 * s + 1) * (5 * s + 1)) + (2 * s + 1) * (7 * s + 1) := by
  have h1 := affine_mul_affine 6 1 5 1 s
  have h2 := affine_mul_affine 2 1 7 1 s
  have h3 := mul_affine s 5 s 1
  first
    | (refine ⟨?_, ?_⟩ <;> omega)
    | omega

/-- Arithmetic of the refitting obstruction. y/2 + (1 - y) = (1 + e)/2, this L-bound and
the H-bound 1 - 2 e are strictly below y, and so is their D-average. -/
theorem fam_refit_bound (s : Nat) (hs : 1 ≤ s) :
    2 * (36 * s + 6) + 2 * (48 * s + 12) = (48 * s + 12) + 2 * (60 * s + 12) ∧
    36 * s + 6 < 48 * s + 12 ∧
    36 * s + 12 < 48 * s + 12 ∧
    5 * (36 * s + 6) + (36 * s + 12) < 6 * (48 * s + 12) := by
  first
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    | omega

/-- x < t < y, the R-bound (1 - q)(1 + e)/2 + q y equals t at q = 1/2, and the joint primal
design (X singleton unpurchased, designated Y pair purchased, half each) gives t in both
state types. -/
theorem fam_targets (s : Nat) :
    28 * s + 6 < 42 * s + 9 ∧
    42 * s + 9 < 48 * s + 12 ∧
    (36 * s + 6) + (48 * s + 12) = 2 * (42 * s + 9) ∧
    (24 * s + 6) + (60 * s + 12) = 2 * (42 * s + 9) ∧
    (48 * s + 6) + (36 * s + 12) = 2 * (42 * s + 9) := by
  first
    | (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega)
    | omega

/-- Joint dual bound for every s. If non-purchase mass `A` earns at most (1 + e)/2 and
purchase mass `B` at most y on R-average, reaching t forces A <= B, that is a purchase
fraction of at least 1/2. -/
theorem fam_joint_dual (s A B : Nat)
    (h : (A + B) * (42 * s + 9) ≤ A * (36 * s + 6) + B * (48 * s + 12)) :
    A ≤ B := by
  have d1 : (A + B) * (42 * s + 9) = A * (42 * s + 9) + B * (42 * s + 9) :=
    Nat.add_mul _ _ _
  have a1 := mul_affine A 42 s 9
  have a2 := mul_affine B 42 s 9
  have a3 := mul_affine A 36 s 6
  have a4 := mul_affine B 48 s 12
  by_cases hlt : B < A
  · have hm : B * s ≤ A * s := Nat.mul_le_mul (Nat.le_of_lt hlt) (Nat.le_refl s)
    omega
  · omega

/-- Restricted dual bound for every s. If non-purchase mass `A` earns at most x and
purchase mass `B` at most y on D-average, reaching t forces a purchase fraction of at
least (14 s + 3) / (2 (10 s + 3)). -/
theorem fam_restricted_dual (s A B : Nat)
    (h : (A + B) * (42 * s + 9) ≤ A * (28 * s + 6) + B * (48 * s + 12)) :
    (A + B) * (14 * s + 3) ≤ B * (20 * s + 6) := by
  have d1 : (A + B) * (42 * s + 9) = A * (42 * s + 9) + B * (42 * s + 9) :=
    Nat.add_mul _ _ _
  have d2 : (A + B) * (14 * s + 3) = A * (14 * s + 3) + B * (14 * s + 3) :=
    Nat.add_mul _ _ _
  have a1 := mul_affine A 42 s 9
  have a2 := mul_affine B 42 s 9
  have a3 := mul_affine A 28 s 6
  have a4 := mul_affine B 48 s 12
  have a5 := mul_affine A 14 s 3
  have a6 := mul_affine B 14 s 3
  have a7 := mul_affine B 20 s 6
  omega

/-- Restricted primal for every s. Unassisted masses 2 s + 1 (X) and 4 s + 2 (Y) together
with designated X pairs of mass 14 s + 3 have total mass 20 s + 6 and give exactly t in
both state types. The purchase fraction is (14 s + 3) / (20 s + 6). -/
theorem fam_restricted_primal (s : Nat) :
    (2 * s + 1) + (4 * s + 2) + (14 * s + 3) = 20 * s + 6 ∧
    (2 * s + 1) * (24 * s + 6) + (4 * s + 2) * (30 * s + 6) + (14 * s + 3) * (48 * s + 12)
      = (20 * s + 6) * (42 * s + 9) ∧
    (2 * s + 1) * (48 * s + 6) + (4 * s + 2) * (18 * s + 6) + (14 * s + 3) * (48 * s + 12)
      = (20 * s + 6) * (42 * s + 9) := by
  have p1 := affine_mul_affine 2 1 24 6 s
  have p2 := affine_mul_affine 4 2 30 6 s
  have p3 := affine_mul_affine 14 3 48 12 s
  have p4 := affine_mul_affine 20 6 42 9 s
  have p5 := affine_mul_affine 2 1 48 6 s
  have p6 := affine_mul_affine 4 2 18 6 s
  first
    | (refine ⟨?_, ?_, ?_⟩ <;> omega)
    | omega

/-- Strict separation for every s >= 1: under the restricted bounds, a design with purchase
fraction at most one half that reaches t has zero mass. -/
theorem fam_restricted_half_impossible (s A B : Nat) (hs : 1 ≤ s)
    (h : (A + B) * (42 * s + 9) ≤ A * (28 * s + 6) + B * (48 * s + 12))
    (hhalf : B ≤ A) : A + B = 0 := by
  have hb := fam_restricted_dual s A B h
  have d2 : (A + B) * (14 * s + 3) = A * (14 * s + 3) + B * (14 * s + 3) :=
    Nat.add_mul _ _ _
  have a5 := mul_affine A 14 s 3
  have a6 := mul_affine B 14 s 3
  have a7 := mul_affine B 20 s 6
  have hm : B * s ≤ A * s := Nat.mul_le_mul hhalf (Nat.le_refl s)
  have hB : B * 1 ≤ B * s := Nat.mul_le_mul (Nat.le_refl B) hs
  omega

/-- q_R = (14 s + 3) / (20 s + 6) exceeds 1/2, and q_R / q_J = (14 s + 3) / (10 s + 3)
satisfies 7/5 - q_R / q_J = 6 / (5 (10 s + 3)) > 0. -/
theorem fam_ratio (s : Nat) (hs : 1 ≤ s) :
    20 * s + 6 < 2 * (14 * s + 3) ∧ 5 * (14 * s + 3) + 6 = 7 * (10 * s + 3) := by
  first
    | (refine ⟨?_, ?_⟩ <;> omega)
    | omega

/-- The gap 6 / (5 (10 s + 3)) is below 1/m as soon as s >= m, so the ratio tends to 7/5. -/
theorem fam_ratio_limit (m s : Nat) (hm : m ≤ s) : 6 * m < 5 * (10 * s + 3) := by
  omega

/-- At s = 1 the restricted purchase rate is 17/26. -/
theorem fam_at_one : 14 * 1 + 3 = 17 ∧ 20 * 1 + 6 = 26 := by
  decide

/-!
## Part 4. Finite averaging layer and the refitting obstruction

Distributions and lotteries are lists with repetitions. A state is written `(u, b)`, where `b`
is the orientation of one designated Y pair.
-/

/-- Indicator of a Boolean as a natural number. -/
def bit : Bool → Nat
  | false => 0
  | true => 1

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  cases b <;> first | decide | exact Nat.le_refl 1 | exact Nat.zero_le 1

theorem bit_mono (a b : Bool) (h : a = true → b = true) : bit a ≤ bit b := by
  cases a with
  | false => exact Nat.zero_le (bit b)
  | true =>
    have hb : b = true := h rfl
    subst hb
    exact Nat.le_refl (bit true)

theorem bit_reflect (a b : Bool) (h : bit b ≤ bit a) (hb : b = true) : a = true := by
  subst hb
  cases a with
  | false => exact absurd h (by decide)
  | true => rfl

theorem bit_eq_zero_of_not (b : Bool) (h : ¬ b = true) : bit b = 0 := by
  cases b with
  | false => rfl
  | true => exact absurd (Eq.refl true) h

theorem bit_not (b : Bool) : bit (!b) + bit b = 1 := by
  cases b <;> first | rfl | decide

theorem mem_head {T : Type} (a : T) (l : List T) : a ∈ a :: l := by
  first
    | exact List.Mem.head l
    | simp

theorem mem_tail {T : Type} (a b : T) (l : List T) (h : a ∈ l) : a ∈ b :: l := by
  first
    | exact List.Mem.tail b h
    | simp [h]

theorem mem_nil_elim {T : Type} (a : T) (h : a ∈ ([] : List T)) : False := by
  first
    | cases h
    | simp at h

theorem mem_cons_inv {T : Type} (a b : T) (l : List T) (h : a ∈ b :: l) : a = b ∨ a ∈ l := by
  first
    | exact List.mem_cons.mp h
    | simpa using h

/-- Number of entries of the state list `l` (with multiplicity) on which the event `p` holds.
Divided by the length of `l` this is the probability of `p` under the uniform distribution. -/
def cnt {W : Type} (p : W → Bool) : List W → Nat
  | [] => 0
  | w :: l => bit (p w) + cnt p l

/-- Monotonicity of counts under pointwise implication on the support. -/
theorem cnt_mono {W : Type} (p q : W → Bool) (l : List W) :
    (∀ w : W, w ∈ l → p w = true → q w = true) → cnt p l ≤ cnt q l := by
  induction l with
  | nil =>
    intro _
    show (0 : Nat) ≤ 0
    exact Nat.le_refl 0
  | cons a l ih =>
    intro h
    have h0 : bit (p a) ≤ bit (q a) := bit_mono (p a) (q a) (h a (mem_head a l))
    have h1 : cnt p l ≤ cnt q l := ih (fun w hw => h w (mem_tail w a l hw))
    show bit (p a) + cnt p l ≤ bit (q a) + cnt q l
    omega

/-- Finiteness and positive probability of every state: if `p` implies `q` on the support
and the count of `q` does not exceed the count of `p`, then `q` implies `p` on every state of
the support. -/
theorem cnt_tight {W : Type} (p q : W → Bool) (l : List W) :
    (∀ w : W, w ∈ l → p w = true → q w = true) → cnt q l ≤ cnt p l →
    ∀ w : W, w ∈ l → q w = true → p w = true := by
  induction l with
  | nil =>
    intro _ _ w hw _
    exact False.elim (mem_nil_elim w hw)
  | cons a l ih =>
    intro h hc w hw hq
    have h0 : bit (p a) ≤ bit (q a) := bit_mono (p a) (q a) (h a (mem_head a l))
    have hl : ∀ v : W, v ∈ l → p v = true → q v = true :=
      fun v hv => h v (mem_tail v a l hv)
    have h1 : cnt p l ≤ cnt q l := cnt_mono p q l hl
    have hc' : bit (q a) + cnt q l ≤ bit (p a) + cnt p l := hc
    have e0 : bit (q a) ≤ bit (p a) := by omega
    have e1 : cnt q l ≤ cnt p l := by omega
    cases mem_cons_inv w a l hw with
    | inl hwa =>
      have hqa : q a = true := (congrArg q hwa).symm.trans hq
      have hpa : p a = true := bit_reflect (p a) (q a) e0 hqa
      exact (congrArg p hwa).trans hpa
    | inr hmem => exact ih hl e1 w hmem hq

/-- Integrated list reduction: over any finite list of states, the number of successes of a
deterministic realisation is at most the number of hits of its decoded list. -/
theorem success_count_le_hit {W A : Type} (acc : W → A → Bool) (Q : W → Bool) (d : Bool → A)
    (l : List W) : cnt (success acc Q d) l ≤ cnt (hit acc (d false) (d true)) l :=
  cnt_mono (success acc Q d) (hit acc (d false) (d true)) l
    (fun w _ h => success_le_hit acc Q d w h)

/-- A realisation whose success count reaches the hit count of its decoded list succeeds on
every listed state where that list hits. -/
theorem face_forces_success {W A : Type} (acc : W → A → Bool) (Q : W → Bool) (d : Bool → A)
    (l : List W)
    (hopt : cnt (hit acc (d false) (d true)) l ≤ cnt (success acc Q d) l) :
    ∀ w : W, w ∈ l → hit acc (d false) (d true) w = true → success acc Q d w = true :=
  cnt_tight (success acc Q d) (hit acc (d false) (d true)) l
    (fun w _ h => success_le_hit acc Q d w h) hopt

/-- Sum of `c i` over the list `l`. With `l` a lottery (repetitions are masses) and `c i` the
success numerator of realisation `i`, this is the lottery's success numerator times its
total mass. -/
def total {I : Type} (c : I → Nat) : List I → Nat
  | [] => 0
  | i :: l => c i + total c l

theorem total_le {I : Type} (c : I → Nat) (y : Nat) (l : List I) :
    (∀ i : I, i ∈ l → c i ≤ y) → total c l ≤ y * l.length := by
  induction l with
  | nil =>
    intro _
    exact Nat.zero_le _
  | cons a l ih =>
    intro hb
    have h0 : c a ≤ y := hb a (mem_head a l)
    have h1 : total c l ≤ y * l.length := ih (fun j hj => hb j (mem_tail j a l hj))
    have e1 : y * (l.length + 1) = y * l.length + y * 1 := Nat.mul_add _ _ _
    show c a + total c l ≤ y * (l.length + 1)
    omega

/-- Weighted equality lemma: if every realisation in the lottery is worth at most `y` and the
lottery average is at least `y`, then every realisation in the support is worth exactly `y`. -/
theorem total_tight {I : Type} (c : I → Nat) (y : Nat) (l : List I) :
    (∀ i : I, i ∈ l → c i ≤ y) → y * l.length ≤ total c l → ∀ i : I, i ∈ l → c i = y := by
  induction l with
  | nil =>
    intro _ _ i hi
    exact False.elim (mem_nil_elim i hi)
  | cons a l ih =>
    intro hb ht i hi
    have h0 : c a ≤ y := hb a (mem_head a l)
    have hl : ∀ j : I, j ∈ l → c j ≤ y := fun j hj => hb j (mem_tail j a l hj)
    have h1 : total c l ≤ y * l.length := total_le c y l hl
    have e1 : y * (l.length + 1) = y * l.length + y * 1 := Nat.mul_add _ _ _
    have ht' : y * (l.length + 1) ≤ c a + total c l := ht
    have ea : c a = y := by omega
    have et : y * l.length ≤ total c l := by omega
    cases mem_cons_inv i a l hi with
    | inl hia => exact (congrArg c hia).trans ea
    | inr hmem => exact ih hl et i hmem

theorem total_add {I : Type} (f g : I → Nat) (l : List I) :
    total (fun i : I => f i + g i) l = total f l + total g l := by
  induction l with
  | nil =>
    show (0 : Nat) = 0 + 0
    rfl
  | cons a l ih =>
    show (f a + g a) + total (fun i : I => f i + g i) l
      = (f a + total f l) + (g a + total g l)
    omega

/-- If realisations have R-average at most `y`, R-tight ones have H-average at most `y`, and the
lottery guarantees `y` under L and H, then each supported realisation averages exactly `y`. -/
theorem lottery_tight {I : Type} (cL cH : I → Nat) (y : Nat) (l : List I)
    (hR : ∀ i : I, i ∈ l → cL i + cH i ≤ 2 * y)
    (hcls : ∀ i : I, i ∈ l → cL i + cH i = 2 * y → cH i ≤ y)
    (hL : y * l.length ≤ total cL l)
    (hH : y * l.length ≤ total cH l) :
    ∀ i : I, i ∈ l → cL i = y ∧ cH i = y := by
  have hadd : total (fun i : I => cL i + cH i) l = total cL l + total cH l :=
    total_add cL cH l
  have e : 2 * y * l.length = 2 * (y * l.length) := Nat.mul_assoc _ _ _
  have hRL : 2 * y * l.length ≤ total (fun i : I => cL i + cH i) l := by omega
  have hsum : ∀ i : I, i ∈ l → cL i + cH i = 2 * y :=
    total_tight (fun i : I => cL i + cH i) (2 * y) l hR hRL
  have hHb : ∀ i : I, i ∈ l → cH i ≤ y := fun i hi => hcls i hi (hsum i hi)
  have hHt : ∀ i : I, i ∈ l → cH i = y := total_tight cH y l hHb hH
  intro i hi
  have h1 : cL i + cH i = 2 * y := hsum i hi
  have h2 : cH i = y := hHt i hi
  exact ⟨by omega, h2⟩

/-- Tightness on L states for every supported realisation. `Qs i` and `ds i` are the question
and decoder of realisation `i`, `Ls` lists the L states, and `K` is the common L-coverage
count of the decoded lists. If the lottery's L-average success reaches `K`, then every
realisation in the support succeeds on every L state where its decoded list hits. -/
theorem lottery_L_tight {W A I : Type} (acc : W → A → Bool) (Qs : I → W → Bool)
    (ds : I → Bool → A) (Ls : List W) (K : Nat) (l : List I)
    (hcov : ∀ i : I, i ∈ l → cnt (hit acc (ds i false) (ds i true)) Ls ≤ K)
    (hopt : K * l.length ≤ total (fun i : I => cnt (success acc (Qs i) (ds i)) Ls) l) :
    ∀ i : I, i ∈ l → ∀ w : W, w ∈ Ls →
      hit acc (ds i false) (ds i true) w = true → success acc (Qs i) (ds i) w = true := by
  have hb : ∀ i : I, i ∈ l → cnt (success acc (Qs i) (ds i)) Ls ≤ K :=
    fun i hi => Nat.le_trans (success_count_le_hit acc (Qs i) (ds i) Ls) (hcov i hi)
  have ht : ∀ i : I, i ∈ l → cnt (success acc (Qs i) (ds i)) Ls = K :=
    total_tight (fun i : I => cnt (success acc (Qs i) (ds i)) Ls) K l hb hopt
  intro i hi
  have h1 : cnt (success acc (Qs i) (ds i)) Ls = K := ht i hi
  have h2 : cnt (hit acc (ds i false) (ds i true)) Ls ≤ K := hcov i hi
  have h3 : cnt (hit acc (ds i false) (ds i true)) Ls
      ≤ cnt (success acc (Qs i) (ds i)) Ls := by
    omega
  exact face_forces_success acc (Qs i) (ds i) Ls h3

/-- Indicator that exactly one of the actions `a`, `b` is acceptable in state `w`. -/
def single {W A : Type} (acc : W → A → Bool) (a b : A) (w : W) : Bool :=
  (acc w a && !(acc w b)) || (!(acc w a) && acc w b)

theorem single_ne {W A : Type} (acc : W → A → Bool) (a b : A) (w : W)
    (h : single acc a b w = true) : acc w a ≠ acc w b := by
  have key : ∀ x y : Bool, ((x && !y) || (!x && y)) = true → x ≠ y := by
    intro x y hxy
    cases x with
    | false =>
      cases y with
      | false => exact absurd hxy (by decide)
      | true => decide
    | true =>
      cases y with
      | false => decide
      | true => exact absurd hxy (by decide)
  exact key (acc w a) (acc w b) h

theorem single_hit {W A : Type} (acc : W → A → Bool) (a b : A) (w : W)
    (h : single acc a b w = true) : hit acc a b w = true := by
  have key : ∀ x y : Bool, ((x && !y) || (!x && y)) = true → (x || y) = true := by
    intro x y hxy
    cases x with
    | false =>
      cases y with
      | false => exact absurd hxy (by decide)
      | true => rfl
    | true =>
      cases y with
      | false => rfl
      | true => rfl
  exact key (acc w a) (acc w b) h

theorem single_congr {W A : Type} (acc : W → A → Bool) (a b : A) (w w' : W)
    (ha : acc w' a = acc w a) (hb : acc w' b = acc w b) :
    single acc a b w' = single acc a b w := by
  have key : ∀ x y x' y' : Bool, x' = x → y' = y →
      ((x' && !y') || (!x' && y')) = ((x && !y) || (!x && y)) := by
    intro x y x' y' h1 h2
    subst h1
    subst h2
    rfl
  exact key (acc w a) (acc w b) (acc w' a) (acc w' b) ha hb

/-- The state list obtained by attaching both orientations of the distinguished Y pair to
every entry of `us`. -/
def both {U : Type} : List U → List (U × Bool)
  | [] => []
  | u :: us => (u, false) :: (u, true) :: both us

theorem both_length {U : Type} (us : List U) : (both us).length = 2 * us.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    show (both us).length + 1 + 1 = 2 * (us.length + 1)
    omega

/-- Refitting obstruction, counted: S successes of `d'` and T tight states satisfy
2 S + T <= 4 * us.length, so `d'` succeeds with probability at most 1 - y / 2. -/
theorem refit_half {U A : Type} (acc : U × Bool → A → Bool) (Q : U × Bool → Bool)
    (d d' : Bool → A) (us : List U) :
    (∀ w : U × Bool, w ∈ both us →
      single acc (d false) (d true) w = true → success acc Q d w = true) →
    (∀ u : U, u ∈ us → ∀ q : Bool, acc (u, true) (d q) = acc (u, false) (d q)) →
    (∀ u : U, u ∈ us → ∀ q : Bool, acc (u, true) (d' q) = !(acc (u, false) (d' q))) →
    2 * cnt (success acc Q d') (both us) + cnt (single acc (d false) (d true)) (both us)
      ≤ 4 * us.length := by
  induction us with
  | nil =>
    intro _ _ _
    show (2 * 0 + 0 : Nat) ≤ 4 * 0
    decide
  | cons u us ih =>
    intro hface hX hY
    have hface' : ∀ w : U × Bool, w ∈ (u, false) :: (u, true) :: both us →
        single acc (d false) (d true) w = true → success acc Q d w = true := hface
    have m0 : (u, false) ∈ (u, false) :: (u, true) :: both us := mem_head _ _
    have m1 : (u, true) ∈ (u, false) :: (u, true) :: both us :=
      mem_tail _ _ _ (mem_head _ _)
    have hu : u ∈ u :: us := mem_head u us
    have hXu : ∀ q : Bool, acc (u, true) (d q) = acc (u, false) (d q) := hX u hu
    have hYu : ∀ q : Bool, acc (u, true) (d' q) = !(acc (u, false) (d' q)) := hY u hu
    have ih' : 2 * cnt (success acc Q d') (both us)
        + cnt (single acc (d false) (d true)) (both us) ≤ 4 * us.length :=
      ih (fun w hw => hface' w (mem_tail _ _ _ (mem_tail _ _ _ hw)))
        (fun v hv => hX v (mem_tail v u us hv))
        (fun v hv => hY v (mem_tail v u us hv))
    have hs0 : bit (success acc Q d' (u, false)) ≤ 1 := bit_le_one _
    have hs1 : bit (success acc Q d' (u, true)) ≤ 1 := bit_le_one _
    have hg0 : bit (single acc (d false) (d true) (u, false)) ≤ 1 := bit_le_one _
    have hsg : single acc (d false) (d true) (u, true)
        = single acc (d false) (d true) (u, false) :=
      single_congr acc (d false) (d true) (u, false) (u, true) (hXu false) (hXu true)
    have hg1 : bit (single acc (d false) (d true) (u, true))
        = bit (single acc (d false) (d true) (u, false)) := congrArg bit hsg
    show 2 * (bit (success acc Q d' (u, false))
          + (bit (success acc Q d' (u, true)) + cnt (success acc Q d') (both us)))
        + (bit (single acc (d false) (d true) (u, false))
          + (bit (single acc (d false) (d true) (u, true))
            + cnt (single acc (d false) (d true)) (both us)))
        ≤ 4 * (us.length + 1)
    by_cases ht : single acc (d false) (d true) (u, false) = true
    · have hne : acc (u, false) (d false) ≠ acc (u, false) (d true) :=
        single_ne acc (d false) (d true) (u, false) ht
      have hsf : success acc Q d (u, false) = true := hface' (u, false) m0 ht
      have hst : success acc Q d (u, true) = true := hface' (u, true) m1 (hsg.trans ht)
      have hfl : success acc Q d' (u, true) = !(success acc Q d' (u, false)) :=
        (refit_flip acc Q d d' (u, false) (u, true) hsf hst hne (hXu false) (hXu true) hYu).2
      have e1 : bit (success acc Q d' (u, true)) = bit (!(success acc Q d' (u, false))) :=
        congrArg bit hfl
      have e2 : bit (!(success acc Q d' (u, false))) + bit (success acc Q d' (u, false)) = 1 :=
        bit_not _
      omega
    · have hz : bit (single acc (d false) (d true) (u, false)) = 0 :=
        bit_eq_zero_of_not _ ht
      omega

/-- `refit_half` for every supported question of an L-tight lottery. -/
theorem optimal_face_refit {U A I : Type} (acc : U × Bool → A → Bool)
    (Qs : I → U × Bool → Bool) (ds : I → Bool → A) (us : List U) (K : Nat) (l : List I)
    (hcov : ∀ i : I, i ∈ l → cnt (hit acc (ds i false) (ds i true)) (both us) ≤ K)
    (hopt : K * l.length ≤ total (fun i : I => cnt (success acc (Qs i) (ds i)) (both us)) l)
    (i : I) (hi : i ∈ l) (d' : Bool → A)
    (hX : ∀ u : U, u ∈ us → ∀ q : Bool, acc (u, true) (ds i q) = acc (u, false) (ds i q))
    (hY : ∀ u : U, u ∈ us → ∀ q : Bool, acc (u, true) (d' q) = !(acc (u, false) (d' q))) :
    2 * cnt (success acc (Qs i) d') (both us)
      + cnt (single acc (ds i false) (ds i true)) (both us) ≤ 2 * (both us).length := by
  have hface := lottery_L_tight acc Qs ds (both us) K l hcov hopt i hi
  have h := refit_half acc (Qs i) (ds i) d' us
    (fun w hw hs => hface w hw (single_hit acc (ds i false) (ds i true) w hs)) hX hY
  have hlen := both_length us
  omega

/-- Unit conversion for the family, in units of 1/(12 n) with 12 n = 60 s + 12. If
2 S + T is at most 2 N and the tight fraction T / N equals y = (48 s + 12) / (12 n), then
S / N is at most (36 s + 6) / (12 n) = (1 + e) / 2. -/
theorem refit_units (s S T N : Nat) (key : 2 * S + T ≤ 2 * N)
    (hT : T * (60 * s + 12) = N * (48 * s + 12)) :
    S * (60 * s + 12) ≤ N * (36 * s + 6) := by
  have a1 := mul_affine S 60 s 12
  have a2 := mul_affine T 60 s 12
  have a3 := mul_affine N 48 s 12
  have a4 := mul_affine N 36 s 6
  have m1 : (2 * S + T) * s ≤ 2 * N * s := Nat.mul_le_mul key (Nat.le_refl s)
  have m2 : (2 * S + T) * s = 2 * S * s + T * s := Nat.add_mul _ _ _
  have m3 : 2 * S * s = 2 * (S * s) := Nat.mul_assoc _ _ _
  have m4 : 2 * N * s = 2 * (N * s) := Nat.mul_assoc _ _ _
  omega

/-- Family form of the refitted L-coefficient. If the decoded pair of realisation `i` is
single with probability y = (48 s + 12) / (60 s + 12) under L (`hy`), then every refitted
decoder `d'` into the designated Y pair of the flipped orientation has L-average success at
most (36 s + 6) / (60 s + 12) on the question `Qs i`. This is the L-bound assumed in
`fam_refit_bound`. -/
theorem fam_face_refit {U A I : Type} (acc : U × Bool → A → Bool)
    (Qs : I → U × Bool → Bool) (ds : I → Bool → A) (us : List U) (K : Nat) (l : List I)
    (hcov : ∀ i : I, i ∈ l → cnt (hit acc (ds i false) (ds i true)) (both us) ≤ K)
    (hopt : K * l.length ≤ total (fun i : I => cnt (success acc (Qs i) (ds i)) (both us)) l)
    (i : I) (hi : i ∈ l) (d' : Bool → A)
    (hX : ∀ u : U, u ∈ us → ∀ q : Bool, acc (u, true) (ds i q) = acc (u, false) (ds i q))
    (hY : ∀ u : U, u ∈ us → ∀ q : Bool, acc (u, true) (d' q) = !(acc (u, false) (d' q)))
    (s : Nat)
    (hy : cnt (single acc (ds i false) (ds i true)) (both us) * (60 * s + 12)
        = (both us).length * (48 * s + 12)) :
    cnt (success acc (Qs i) d') (both us) * (60 * s + 12)
      ≤ (both us).length * (36 * s + 6) := by
  have h := optimal_face_refit acc Qs ds us K l hcov hopt i hi d' hX hY
  exact refit_units s _ _ _ h hy

/-- The coefficient 210/360 of `rY` in `s1_restricted_dual`, derived instead of assumed. If
the decoded pair of realisation `i` is single with probability 300/360 under L, then on the
question `Qs i` every refitted designated-Y-pair decoder has L-average at most 210/360. -/
theorem s1_face_refit {U A I : Type} (acc : U × Bool → A → Bool)
    (Qs : I → U × Bool → Bool) (ds : I → Bool → A) (us : List U) (K : Nat) (l : List I)
    (hcov : ∀ i : I, i ∈ l → cnt (hit acc (ds i false) (ds i true)) (both us) ≤ K)
    (hopt : K * l.length ≤ total (fun i : I => cnt (success acc (Qs i) (ds i)) (both us)) l)
    (i : I) (hi : i ∈ l) (d' : Bool → A)
    (hX : ∀ u : U, u ∈ us → ∀ q : Bool, acc (u, true) (ds i q) = acc (u, false) (ds i q))
    (hY : ∀ u : U, u ∈ us → ∀ q : Bool, acc (u, true) (d' q) = !(acc (u, false) (d' q)))
    (hy : 360 * cnt (single acc (ds i false) (ds i true)) (both us)
        = 300 * (both us).length) :
    360 * cnt (success acc (Qs i) d') (both us) ≤ 210 * (both us).length := by
  have h := optimal_face_refit acc Qs ds us K l hcov hopt i hi d' hX hY
  omega

/-- The family ratio (14 s + 3) / (10 s + 3) converges to 7/5 in the reals. -/
theorem fam_ratio_tendsto :
    Filter.Tendsto (fun s : ℕ => (14 * (s : ℝ) + 3) / (10 * (s : ℝ) + 3)) Filter.atTop
      (nhds (7 / 5)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun s hs => ?_⟩
  have hs' : (N : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have h1 : 1 < (s : ℝ) * ε := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hs')
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hp : (0 : ℝ) < 10 * (s : ℝ) + 3 := by linarith
  have lo : 7 / 5 - ε < (14 * (s : ℝ) + 3) / (10 * (s : ℝ) + 3) := by
    rw [lt_div_iff₀ hp]
    first
      | linarith
      | (simp only [sub_mul, mul_add]; linarith)
  have hi : (14 * (s : ℝ) + 3) / (10 * (s : ℝ) + 3) ≤ 7 / 5 := by
    rw [div_le_iff₀ hp]
    linarith
  rw [Real.dist_eq]
  first
    | exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    | exact abs_lt.mpr ⟨by linarith, by linarith⟩

end RefitOnlyPrice

/-!
# The s = 1 witness as a game

Actions are (group, pair, endpoint), with group `false` for X and `true` for Y. The states are
all acceptability patterns with the prescribed pair occupancies. Lotteries have real weights on
an arbitrary finite index type.

Primal bounds hold in every state by counting pairs. Dual bounds use priors supported on 24
states of type L and 36 states of type H. The X orientations of the L states come from the
symmetric conference matrix of order 6, which gives every cross-pair X list the same miss count.
-/

namespace RefitWitness

abbrev Act : Type := Bool × Fin 6 × Bool

abbrev State : Type := Act → Bool

def pt (b : Bool) : ℕ := cond b 1 0

/-- Number of acceptable endpoints of pair `i` in group `g`. -/
def occ (h : State) (g : Bool) (i : Fin 6) : ℕ :=
  pt (h (g, i, false)) + pt (h (g, i, true))

/-- Number of pairs of group `g` with exactly `k` acceptable endpoints. -/
def num (h : State) (g : Bool) (k : ℕ) : ℕ :=
  ∑ i : Fin 6, pt (decide (occ h g i = k))

/-- Type L: one empty and five single X pairs, six single Y pairs. -/
abbrev IsL (h : State) : Prop :=
  num h false 0 = 1 ∧ num h false 1 = 5 ∧ num h false 2 = 0 ∧
    num h true 0 = 0 ∧ num h true 1 = 6 ∧ num h true 2 = 0

/-- Type H: one empty, one single and four double X pairs, two empty and four single Y pairs. -/
abbrev IsH (h : State) : Prop :=
  num h false 0 = 1 ∧ num h false 1 = 1 ∧ num h false 2 = 4 ∧
    num h true 0 = 2 ∧ num h true 1 = 4 ∧ num h true 2 = 0

/-- Every state satisfying either specification. -/
abbrev World : Type := Subtype (fun h : State => IsL h ∨ IsH h)

/-! ## Elementary Boolean facts -/

theorem pt_mono : ∀ a b : Bool, (a = true → b = true) → pt a ≤ pt b := by decide

theorem pt_le : ∀ a : Bool, pt a ≤ 1 := by decide

theorem pt_split : ∀ x : Bool, pt (decide (x = true)) + pt (decide (x = false)) = 1 := by
  decide

theorem pt_eq : ∀ a b : Bool, pt a = pt b → b = true → a = true := by decide

theorem xor_cancel : ∀ b p q : Bool, Bool.xor b p = Bool.xor b q → p = q := by decide

theorem occ_key : ∀ a b : Bool,
    pt a + pt b = pt (decide (pt a + pt b = 1)) + 2 * pt (decide (pt a + pt b = 2)) := by
  decide

theorem hit_key : ∀ a b : Bool,
    pt (a || b) = pt (decide (pt a + pt b = 1)) + pt (decide (pt a + pt b = 2)) := by
  decide

theorem ask_hit (f : Bool → Bool) : f (f true) = (f false || f true) := by
  cases h1 : f true with
  | false => cases f false <;> rfl
  | true => exact h1.trans (by cases f false <;> rfl)

/-! ## Counting in an arbitrary state -/

theorem occ_sum (h : State) (g : Bool) :
    ∑ i : Fin 6, occ h g i = num h g 1 + 2 * num h g 2 := by
  unfold num
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact occ_key (h (g, i, false)) (h (g, i, true))

theorem hit_sum (h : State) (g : Bool) :
    ∑ i : Fin 6, pt (h (g, i, false) || h (g, i, true)) = num h g 1 + num h g 2 := by
  unfold num
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact hit_key (h (g, i, false)) (h (g, i, true))

theorem counts (h : World) :
    ((∑ i : Fin 6, occ h.1 false i) = 5 ∧ (∑ i : Fin 6, occ h.1 true i) = 6 ∧
      (∑ i : Fin 6, pt (h.1 (false, i, false) || h.1 (false, i, true))) = 5 ∧
      (∑ i : Fin 6, pt (h.1 (true, i, false) || h.1 (true, i, true))) = 6) ∨
    ((∑ i : Fin 6, occ h.1 false i) = 9 ∧ (∑ i : Fin 6, occ h.1 true i) = 4 ∧
      (∑ i : Fin 6, pt (h.1 (false, i, false) || h.1 (false, i, true))) = 5 ∧
      (∑ i : Fin 6, pt (h.1 (true, i, false) || h.1 (true, i, true))) = 4) := by
  have a := occ_sum h.1 false
  have b := occ_sum h.1 true
  have c := hit_sum h.1 false
  have d := hit_sum h.1 true
  rcases h.2 with hL | hH
  · obtain ⟨_, l1, l2, _, m1, m2⟩ := hL
    refine Or.inl ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · obtain ⟨_, l1, l2, _, m1, m2⟩ := hH
    refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Policies -/

/-- A lottery with real weights over deterministic plans. Atom `i` carries the purchase bit, the
binary question, the unpaid action and the decoder. -/
abbrev Policy (I : Type) [Fintype I] : Type :=
  Subtype (fun w : I → ℝ => (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ×
    (I → Bool) × (I → World → Bool) × (I → Act) × (I → Bool → Act)

/-- Weights of the atoms. -/
def Policy.w {I : Type} [Fintype I] (p : Policy I) : I → ℝ := p.1.1

theorem Policy.nonneg {I : Type} [Fintype I] (p : Policy I) : ∀ i, 0 ≤ p.w i := p.1.2.1

theorem Policy.total {I : Type} [Fintype I] (p : Policy I) : ∑ i, p.w i = 1 := p.1.2.2

/-- Purchase bit of each atom. -/
def Policy.buy {I : Type} [Fintype I] (p : Policy I) : I → Bool := p.2.1

/-- Binary question of each atom. -/
def Policy.ask {I : Type} [Fintype I] (p : Policy I) : I → World → Bool := p.2.2.1

/-- Unpaid action of each atom. -/
def Policy.free {I : Type} [Fintype I] (p : Policy I) : I → Act := p.2.2.2.1

/-- Decoder of each atom. -/
def Policy.dec {I : Type} [Fintype I] (p : Policy I) : I → Bool → Act := p.2.2.2.2

noncomputable def util (h : World) (a : Act) : ℝ := ((pt (h.1 a) : ℕ) : ℝ)

/-- Success probability in state `h`. -/
noncomputable def Policy.value {I : Type} [Fintype I] (p : Policy I) (h : World) : ℝ :=
  CalibrationDecision.success p.w p.buy p.ask p.free p.dec (util h) h

/-- Purchase probability. -/
noncomputable def Policy.rate {I : Type} [Fintype I] (p : Policy I) : ℝ :=
  CalibrationDecision.mass p.w p.buy

/-- Success probability in state `h` when every atom purchases and decodes with `d`. -/
noncomputable def Policy.fullValue {I : Type} [Fintype I] (p : Policy I)
    (d : I → Bool → Act) (h : World) : ℝ :=
  ∑ i, p.w i * util h (d i (p.ask i h))

def Reaches {I : Type} [Fintype I] (p : Policy I) (t : ℝ) : Prop :=
  ∀ h : World, t ≤ p.value h

/-- `v` is guaranteed in every state by some full-purchase design. -/
def FullFeasible (v : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : Policy J), ∀ h : World, v ≤ p.fullValue p.dec h

/-- The question lottery of `p` is minimax optimal under full purchase for some decoder `d`. The
decoder used by `p` itself is unrelated to `d`, and the purchase bit may depend on the atom. -/
def OnFace {I : Type} [Fintype I] (p : Policy I) : Prop :=
  ∃ d : I → Bool → Act, ∀ v : ℝ, FullFeasible v → ∀ h : World, v ≤ p.fullValue d h

/-- `q` is the purchase rate of some unrestricted design that reaches `t` in every state. -/
def JointRate (t q : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Policy I), Reaches p t ∧ p.rate = q

/-- `q` is the purchase rate of some design that reaches `t` in every state and whose question
lottery lies on the full-purchase optimal face. -/
def FaceRate (t q : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Policy I), OnFace p ∧ Reaches p t ∧ p.rate = q

/-! ## Primal designs -/

abbrev Idx : Type := Fin 6 × Bool × Bool × Bool

theorem idx_sum (f : Idx → ℝ) :
    ∑ k : Idx, f k = ∑ i : Fin 6,
      (f (i, true, true, true) + f (i, true, true, false)
        + (f (i, true, false, true) + f (i, true, false, false))
        + (f (i, false, true, true) + f (i, false, true, false)
          + (f (i, false, false, true) + f (i, false, false, false)))) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]

noncomputable def mixW (α β γ : ℝ) (k : Idx) : ℝ :=
  cond k.2.1 (γ / 24) (cond k.2.2.1 (β / 12) (α / 12))

theorem mixW_nonneg (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (k : Idx) :
    0 ≤ mixW α β γ k := by
  have a1 : 0 ≤ α / 12 := by linarith
  have b1 : 0 ≤ β / 12 := by linarith
  have c1 : 0 ≤ γ / 24 := by linarith
  rcases k with ⟨i, z, g, b⟩
  cases z
  · cases g
    · exact a1
    · exact b1
  · exact c1

theorem mixW_total (α β γ : ℝ) (hs : α + β + γ = 1) : ∑ k : Idx, mixW α β γ k = 1 := by
  have e : (∑ _i : Fin 6, ((1 : ℝ) / 6)) = 1 := by
    first
      | (rw [Fin.sum_univ_six]; norm_num)
      | norm_num
  refine (idx_sum _).trans ((Finset.sum_congr rfl ?_).trans e)
  intro i _
  show γ / 24 + γ / 24 + (γ / 24 + γ / 24) + (β / 12 + β / 12 + (α / 12 + α / 12)) = 1 / 6
  linarith

/-- Uniform unpaid X singleton with mass `α`, uniform unpaid Y singleton with mass `β`, and a
purchased uniform designated pair of group `r` with mass `γ`. Every atom carries the question
about its pair in group `r`, so purchase thins the uniform pair lottery independently. -/
noncomputable def mix (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : α + β + γ = 1) (r : Bool) : Policy Idx :=
  ⟨⟨mixW α β γ, mixW_nonneg α β γ hα hβ hγ, mixW_total α β γ hs⟩,
    fun k => k.2.1,
    fun k h => h.1 (r, k.1, true),
    fun k => (k.2.2.1, k.1, k.2.2.2),
    fun k q => (r, k.1, q)⟩

theorem util_ask (h : World) (r : Bool) (i : Fin 6) :
    util h (r, i, h.1 (r, i, true))
      = ((pt (h.1 (r, i, false) || h.1 (r, i, true)) : ℕ) : ℝ) := by
  exact congrArg (fun y : Bool => ((pt y : ℕ) : ℝ)) (ask_hit (fun y => h.1 (r, i, y)))

theorem occ_cast (h : World) (g : Bool) (i : Fin 6) :
    ((occ h.1 g i : ℕ) : ℝ) = util h (g, i, false) + util h (g, i, true) := by
  unfold occ util
  exact Nat.cast_add _ _

theorem lin_shuffle (p q1 q0 r1 r0 : ℝ) :
    p + p + (p + p) + (q1 + q0 + (r1 + r0))
      = r0 + r1 + (q0 + q1) + (p + p + (p + p)) := by
  linarith

/-- The action of an atom as a Boolean conditional on its purchase bit. -/
theorem action_cond {I H A : Type} (buy : I → Bool) (ask : I → H → Bool)
    (free : I → A) (decode : I → Bool → A) (i : I) (h : H) :
    CalibrationDecision.action buy ask free decode i h
      = cond (buy i) (decode i (ask i h)) (free i) := by
  first
    | (cases hb : buy i <;> simp [CalibrationDecision.action, hb])
    | (unfold CalibrationDecision.action; cases buy i <;> rfl)

theorem if_as_cond (b : Bool) (x : ℝ) :
    (if b then x else (0 : ℝ)) = cond b x (0 : ℝ) := by
  first
    | (cases b <;> simp)
    | (cases b <;> rfl)

/-- The value as an explicit finite sum. The two definitions are unfolded one at a time, so that
later unification only has to compare two finite sums. -/
theorem value_sum {I : Type} [Fintype I] (p : Policy I) (h : World) :
    p.value h = ∑ i, p.w i *
      util h (cond (p.buy i) (p.dec i (p.ask i h)) (p.free i)) := by
  have e1 : p.value h
      = CalibrationDecision.success p.w p.buy p.ask p.free p.dec (util h) h := rfl
  have e2 : CalibrationDecision.success p.w p.buy p.ask p.free p.dec (util h) h
      = ∑ i, p.w i *
        util h (CalibrationDecision.action p.buy p.ask p.free p.dec i h) := rfl
  refine e1.trans (e2.trans (Finset.sum_congr rfl ?_))
  intro i _
  exact congrArg (fun a : Act => p.w i * util h a)
    (action_cond p.buy p.ask p.free p.dec i h)

/-- The purchase rate as an explicit finite sum. -/
theorem rate_sum {I : Type} [Fintype I] (p : Policy I) :
    p.rate = ∑ i, cond (p.buy i) (p.w i) (0 : ℝ) := by
  have e1 : p.rate = CalibrationDecision.mass p.w p.buy := rfl
  have e2 : CalibrationDecision.mass p.w p.buy
      = ∑ i, (if p.buy i then p.w i else (0 : ℝ)) := rfl
  refine e1.trans (e2.trans (Finset.sum_congr rfl ?_))
  intro i _
  exact if_as_cond (p.buy i) (p.w i)

theorem mix_value (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : α + β + γ = 1) (r : Bool) (h : World) :
    (mix α β γ hα hβ hγ hs r).value h =
      α / 12 * ((∑ i : Fin 6, occ h.1 false i : ℕ) : ℝ)
        + β / 12 * ((∑ i : Fin 6, occ h.1 true i : ℕ) : ℝ)
        + γ / 6 * ((∑ i : Fin 6, pt (h.1 (r, i, false) || h.1 (r, i, true)) : ℕ) : ℝ) := by
  rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [value_sum (mix α β γ hα hβ hγ hs r) h]
  refine (idx_sum _).trans (Finset.sum_congr rfl ?_)
  intro i _
  show γ / 24 * util h (r, i, h.1 (r, i, true)) + γ / 24 * util h (r, i, h.1 (r, i, true))
      + (γ / 24 * util h (r, i, h.1 (r, i, true)) + γ / 24 * util h (r, i, h.1 (r, i, true)))
      + (β / 12 * util h (true, i, true) + β / 12 * util h (true, i, false)
        + (α / 12 * util h (false, i, true) + α / 12 * util h (false, i, false)))
    = α / 12 * ((occ h.1 false i : ℕ) : ℝ) + β / 12 * ((occ h.1 true i : ℕ) : ℝ)
      + γ / 6 * ((pt (h.1 (r, i, false) || h.1 (r, i, true)) : ℕ) : ℝ)
  rw [util_ask h r i, occ_cast h false i, occ_cast h true i]
  have hg : γ / 6 = γ / 24 + γ / 24 + (γ / 24 + γ / 24) := by linarith
  rw [hg]
  simp only [mul_add, add_mul]
  first
    | exact lin_shuffle _ _ _ _ _
    | linarith

theorem mix_full (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : α + β + γ = 1) (r : Bool) (h : World) :
    (mix α β γ hα hβ hγ hs r).fullValue (mix α β γ hα hβ hγ hs r).dec h =
      1 / 6 * ((∑ i : Fin 6, pt (h.1 (r, i, false) || h.1 (r, i, true)) : ℕ) : ℝ) := by
  rw [Nat.cast_sum, Finset.mul_sum]
  refine (idx_sum _).trans (Finset.sum_congr rfl ?_)
  intro i _
  show γ / 24 * util h (r, i, h.1 (r, i, true)) + γ / 24 * util h (r, i, h.1 (r, i, true))
      + (γ / 24 * util h (r, i, h.1 (r, i, true)) + γ / 24 * util h (r, i, h.1 (r, i, true)))
      + (β / 12 * util h (r, i, h.1 (r, i, true)) + β / 12 * util h (r, i, h.1 (r, i, true))
        + (α / 12 * util h (r, i, h.1 (r, i, true))
          + α / 12 * util h (r, i, h.1 (r, i, true))))
    = 1 / 6 * ((pt (h.1 (r, i, false) || h.1 (r, i, true)) : ℕ) : ℝ)
  rw [util_ask h r i]
  have e : γ / 24 + γ / 24 + (γ / 24 + γ / 24)
      + (β / 12 + β / 12 + (α / 12 + α / 12)) = 1 / 6 := by linarith
  first
    | (rw [← e]; simp only [add_mul])
    | (rw [← e]; linarith)

theorem mix_rate (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : α + β + γ = 1) (r : Bool) : (mix α β γ hα hβ hγ hs r).rate = γ := by
  rw [rate_sum (mix α β γ hα hβ hγ hs r)]
  have e : (∑ _i : Fin 6, (γ / 6)) = γ := by
    first
      | (rw [Fin.sum_univ_six]; linarith)
      | (rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; linarith)
      | (norm_num; linarith)
      | norm_num
  refine (idx_sum _).trans ((Finset.sum_congr rfl ?_).trans e)
  intro i _
  show γ / 24 + γ / 24 + (γ / 24 + γ / 24) + ((0 : ℝ) + 0 + (0 + 0)) = γ / 6
  linarith

noncomputable def jointPolicy : Policy Idx :=
  mix (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) true

noncomputable def facePolicy : Policy Idx :=
  mix (3 / 26) (6 / 26) (17 / 26) (by norm_num) (by norm_num) (by norm_num) (by norm_num) false

theorem joint_reaches : Reaches jointPolicy (17 / 24) := by
  show ∀ h : World, (17 / 24 : ℝ) ≤ jointPolicy.value h
  intro h
  refine le_of_le_of_eq ?_ (mix_value _ _ _ _ _ _ _ true h).symm
  rcases counts h with ⟨a, b, _, d⟩ | ⟨a, b, _, d⟩
  · rw [a, b, d] <;> norm_num
  · rw [a, b, d] <;> norm_num

theorem face_reaches : Reaches facePolicy (17 / 24) := by
  show ∀ h : World, (17 / 24 : ℝ) ≤ facePolicy.value h
  intro h
  refine le_of_le_of_eq ?_ (mix_value _ _ _ _ _ _ _ false h).symm
  rcases counts h with ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩
  · rw [a, b, c] <;> norm_num
  · rw [a, b, c] <;> norm_num

theorem face_full (h : World) : facePolicy.fullValue facePolicy.dec h = 5 / 6 := by
  refine (mix_full _ _ _ _ _ _ _ false h).trans ?_
  rcases counts h with ⟨_, _, c, _⟩ | ⟨_, _, c, _⟩
  · rw [c] <;> norm_num
  · rw [c] <;> norm_num

theorem full_feasible : FullFeasible (5 / 6) :=
  ⟨Idx, inferInstance, facePolicy, fun h => le_of_eq (face_full h).symm⟩

/-! ## Dual states -/

/-- Signs of the symmetric conference matrix of order 6 (Paley, modulus 5, index 5 at infinity). -/
def cm (e i : ℕ) : Bool :=
  Nat.beq e 5 || (Nat.beq i 5 ||
    (Nat.beq (Nat.mod (Nat.sub (Nat.add e 5) i) 5) 1 ||
      Nat.beq (Nat.mod (Nat.sub (Nat.add e 5) i) 5) 4))

/-- L state: X pair `e` is empty, the other X pairs follow row `e` with sign `s`, and every Y
pair has acceptable endpoint `c`. -/
def lst (e : Fin 6) (s c : Bool) : State := fun a =>
  cond a.1 (decide (a.2.2 = c))
    ((!(decide (a.2.1 = e))) && (decide (a.2.2 = Bool.xor (cm e.val a.2.1.val) s)))

/-- H state: X pair `e` is empty, X pair `e + k + 1` is single with endpoint `o`, the other X
pairs are double, the Y pairs congruent to `k` modulo 3 are empty and the others have
endpoint `o`. -/
def hst (e : Fin 6) (k : Fin 3) (o : Bool) : State := fun a =>
  cond a.1 ((!(decide (Nat.mod a.2.1.val 3 = k.val))) && (decide (a.2.2 = o)))
    ((!(decide (a.2.1 = e))) &&
      ((!(decide (a.2.1.val = Nat.mod (e.val + k.val + 1) 6))) || (decide (a.2.2 = o))))

/-- Number of pair indices where `f` takes the value `k`. -/
def level (f : Fin 6 → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin 6, pt (decide (f i = k))

theorem num_level (h : State) (g : Bool) (f : Fin 6 → ℕ) (hf : ∀ i, occ h g i = f i)
    (k : ℕ) : num h g k = level f k := by
  unfold num level
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun n : ℕ => pt (decide (n = k))) (hf i)

/-- Occupancy of X pair `i` in an L state with empty pair `e`. -/
def occLX (e i : Fin 6) : ℕ := cond (decide (i = e)) 0 1

/-- Occupancy of X pair `i` in an H state with parameters `e` and `k`. -/
def occHX (e : Fin 6) (k : Fin 3) (i : Fin 6) : ℕ :=
  cond (decide (i = e)) 0 (cond (decide (i.val = Nat.mod (e.val + k.val + 1) 6)) 1 2)

/-- Occupancy of Y pair `i` in an H state with parameter `k`. -/
def occHY (k : Fin 3) (i : Fin 6) : ℕ := cond (decide (Nat.mod i.val 3 = k.val)) 0 1

theorem occ_key1 : ∀ a u : Bool,
    pt ((!a) && decide (false = u)) + pt ((!a) && decide (true = u)) = cond a 0 1 := by
  decide

theorem occ_key2 : ∀ c : Bool, pt (decide (false = c)) + pt (decide (true = c)) = 1 := by
  decide

theorem occ_key3 : ∀ a b o : Bool,
    pt ((!a) && ((!b) || decide (false = o))) + pt ((!a) && ((!b) || decide (true = o)))
      = cond a 0 (cond b 1 2) := by
  decide

theorem tab_lx : ∀ e : Fin 6,
    level (occLX e) 0 = 1 ∧ level (occLX e) 1 = 5 ∧ level (occLX e) 2 = 0 := by
  decide

theorem tab_ly : level (fun _ => 1) 0 = 0 ∧ level (fun _ => 1) 1 = 6 ∧
    level (fun _ => 1) 2 = 0 := by
  decide

theorem tab_hx0 : ∀ (e : Fin 6) (k : Fin 3), level (occHX e k) 0 = 1 := by
  decide

theorem tab_hx1 : ∀ (e : Fin 6) (k : Fin 3), level (occHX e k) 1 = 1 := by
  decide

theorem tab_hx2 : ∀ (e : Fin 6) (k : Fin 3), level (occHX e k) 2 = 4 := by
  decide

theorem tab_hy : ∀ k : Fin 3,
    level (occHY k) 0 = 2 ∧ level (occHY k) 1 = 4 ∧ level (occHY k) 2 = 0 := by
  decide

theorem lst_ok : ∀ (e : Fin 6) (s c : Bool), IsL (lst e s c) := by
  intro e s c
  have hX := num_level (lst e s c) false (occLX e)
    (fun i => occ_key1 (decide (i = e)) (Bool.xor (cm e.val i.val) s))
  have hY := num_level (lst e s c) true (fun _ => 1) (fun _ => occ_key2 c)
  have t := tab_lx e
  have u := tab_ly
  exact ⟨(hX 0).trans t.1, (hX 1).trans t.2.1, (hX 2).trans t.2.2,
    (hY 0).trans u.1, (hY 1).trans u.2.1, (hY 2).trans u.2.2⟩

theorem hst_ok : ∀ (e : Fin 6) (k : Fin 3) (o : Bool), IsH (hst e k o) := by
  intro e k o
  have hX := num_level (hst e k o) false (occHX e k)
    (fun i => occ_key3 (decide (i = e))
      (decide (i.val = Nat.mod (e.val + k.val + 1) 6)) o)
  have hY := num_level (hst e k o) true (occHY k)
    (fun i => occ_key1 (decide (Nat.mod i.val 3 = k.val)) o)
  have u := tab_hy k
  exact ⟨(hX 0).trans (tab_hx0 e k), (hX 1).trans (tab_hx1 e k), (hX 2).trans (tab_hx2 e k),
    (hY 0).trans u.1, (hY 1).trans u.2.1, (hY 2).trans u.2.2⟩

def LW (e : Fin 6) (s c : Bool) : World := ⟨lst e s c, Or.inl (lst_ok e s c)⟩

def HW (e : Fin 6) (k : Fin 3) (o : Bool) : World := ⟨hst e k o, Or.inr (hst_ok e k o)⟩

def one (a : Act) (h : World) : Bool := h.1 a

def two (a b : Act) (h : World) : Bool := h.1 a || h.1 b

/-- Success indicator of question `Q` with decoder `d`. -/
def asked (Q : World → Bool) (d : Bool → Act) (h : World) : Bool := h.1 (d (Q h))

/-- Count over the 24 L states. -/
def cL (F : World → Bool) : ℕ :=
  ∑ e : Fin 6, ∑ s : Bool, ∑ c : Bool, pt (F (LW e s c))

/-- Count over the 36 H states. -/
def cH (F : World → Bool) : ℕ :=
  ∑ e : Fin 6, ∑ k : Fin 3, ∑ o : Bool, pt (F (HW e k o))

/-- Prior R = (L + H) / 2 in units of 1/144. -/
def cR (F : World → Bool) : ℕ := 3 * cL F + 2 * cH F

/-- Prior D = (5 L + H) / 6 in units of 1/432. -/
def cD (F : World → Bool) : ℕ := 15 * cL F + 2 * cH F

/-! ## Row counting

Small Boolean tables and sums over pair indices replace enumeration over all dual states. -/

theorem pt_or : ∀ a b : Bool, pt (a || b) ≤ pt a + pt b := by decide

theorem or_miss : ∀ a b : Bool, a = false → b = false → (a || b) = false := by decide

theorem and_miss : ∀ a u : Bool, a = true → ((!a) && u) = false := by decide

theorem flip_miss : ∀ a b y : Bool, b = true →
    ((!a) && ((!b) || decide (y = (!y)))) = false := by
  decide

theorem ypair_miss : ∀ a y : Bool, ((!a) && decide (y = (!y))) = false := by decide

theorem not_flip : ∀ x y : Bool, ¬(y = (!x)) → y = x := by decide

theorem full_key : ∀ a x w : Bool, a = false →
    (((!a) && decide (x = w)) || ((!a) && decide ((!x) = w))) = true := by
  decide

theorem end_key : ∀ a y w : Bool, ((!a) && decide (y = w)) = true → y = w := by decide

theorem two_self (a : Act) : two a a = one a := by
  apply funext
  intro h
  show (h.1 a || h.1 a) = h.1 a
  cases h.1 a <;> rfl

theorem pair_le (G : Bool → Bool) : (∑ o : Bool, pt (G o)) ≤ 2 := by
  rw [Fintype.sum_bool]
  have a1 := pt_le (G true)
  have a2 := pt_le (G false)
  omega

theorem pair_miss (G : Bool → Bool) (o : Bool) (h : G o = false) :
    (∑ b : Bool, pt (G b)) ≤ 1 := by
  rw [Fintype.sum_bool]
  have a1 := pt_le (G true)
  have a2 := pt_le (G false)
  have z : pt (G o) = 0 := congrArg pt h
  cases o <;> omega

theorem tab_two : (∑ _k : Fin 3, (2 : ℕ)) = 6 := by decide

theorem tab_three : (∑ _k : Fin 3, (1 : ℕ)) = 3 := by decide

theorem tab_five : ∀ k0 : Fin 3, (∑ k : Fin 3, (if k = k0 then (1 : ℕ) else 2)) = 5 := by
  decide

theorem tab_35 : ∀ i : Fin 6, (∑ e : Fin 6, (if e = i then (5 : ℕ) else 6)) = 35 := by
  decide

theorem tab_30 : ∀ i : Fin 6, (∑ e : Fin 6, (if e = i then (0 : ℕ) else 6)) = 30 := by
  decide

theorem tab_33 : ∀ i : Fin 6, (∑ e : Fin 6, (if e = i then (3 : ℕ) else 6)) = 33 := by
  decide

theorem tab_20 : ∀ i : Fin 6, (∑ e : Fin 6, (if e = i then (0 : ℕ) else 4)) = 20 := by
  decide

theorem tab_24 : (∑ _e : Fin 6, (4 : ℕ)) = 24 := by decide

theorem tab_12 : (∑ _e : Fin 6, (2 : ℕ)) = 12 := by decide

theorem cL_rows (F : World → Bool) (f : Fin 6 → ℕ) (n : ℕ) (hn : (∑ e : Fin 6, f e) = n)
    (h : ∀ e : Fin 6, (∑ s : Bool, ∑ c : Bool, pt (F (LW e s c))) ≤ f e) : cL F ≤ n := by
  unfold cL
  exact le_of_le_of_eq (Finset.sum_le_sum (fun e _ => h e)) hn

theorem rowL (F : World → Bool) (e : Fin 6) :
    (∑ s : Bool, ∑ c : Bool, pt (F (LW e s c))) ≤ 4 := by
  rw [Fintype.sum_bool]
  have a1 : (∑ c : Bool, pt (F (LW e true c))) ≤ 2 := pair_le (fun c => F (LW e true c))
  have a2 : (∑ c : Bool, pt (F (LW e false c))) ≤ 2 := pair_le (fun c => F (LW e false c))
  omega

theorem cL_le (F : World → Bool) : cL F ≤ 24 :=
  cL_rows F (fun _ => 4) 24 tab_24 (fun e => rowL F e)

theorem rowH (F : World → Bool) (e : Fin 6) :
    (∑ k : Fin 3, ∑ o : Bool, pt (F (HW e k o))) ≤ 6 := by
  have row : ∀ k : Fin 3, (∑ o : Bool, pt (F (HW e k o))) ≤ 2 :=
    fun k => pair_le (fun o => F (HW e k o))
  exact le_of_le_of_eq (Finset.sum_le_sum (fun k _ => row k)) tab_two

theorem rowL_none (F : World → Bool) (e : Fin 6) (h : ∀ s c : Bool, F (LW e s c) = false) :
    (∑ s : Bool, ∑ c : Bool, pt (F (LW e s c))) ≤ 0 := by
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro c _
  exact congrArg pt (h s c)

theorem rowH_none (F : World → Bool) (e : Fin 6)
    (h : ∀ (k : Fin 3) (o : Bool), F (HW e k o) = false) :
    (∑ k : Fin 3, ∑ o : Bool, pt (F (HW e k o))) ≤ 0 := by
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro o _
  exact congrArg pt (h k o)

theorem rowH_one (F : World → Bool) (e : Fin 6) (k0 : Fin 3) (o : Bool)
    (h : F (HW e k0 o) = false) :
    (∑ k : Fin 3, ∑ b : Bool, pt (F (HW e k b))) ≤ 5 := by
  have row : ∀ k : Fin 3,
      (∑ b : Bool, pt (F (HW e k b))) ≤ (if k = k0 then (1 : ℕ) else 2) := by
    intro k
    by_cases hk : k = k0
    · rw [if_pos hk, hk]
      exact pair_miss (fun b => F (HW e k0 b)) o h
    · rw [if_neg hk]
      exact pair_le (fun b => F (HW e k b))
  exact le_of_le_of_eq (Finset.sum_le_sum (fun k _ => row k)) (tab_five k0)

theorem rowH_half (F : World → Bool) (e : Fin 6) (o : Bool)
    (h : ∀ k : Fin 3, F (HW e k o) = false) :
    (∑ k : Fin 3, ∑ b : Bool, pt (F (HW e k b))) ≤ 3 := by
  have row : ∀ k : Fin 3, (∑ b : Bool, pt (F (HW e k b))) ≤ 1 :=
    fun k => pair_miss (fun b => F (HW e k b)) o (h k)
  exact le_of_le_of_eq (Finset.sum_le_sum (fun k _ => row k)) tab_three

/-- Bound on the L count when row `i` contributes at most `m`. -/
theorem cL_row (F : World → Bool) (i : Fin 6) (m n : ℕ)
    (hn : (∑ e : Fin 6, (if e = i then m else 4)) = n)
    (h : (∑ s : Bool, ∑ c : Bool, pt (F (LW i s c))) ≤ m) : cL F ≤ n := by
  have row : ∀ e : Fin 6,
      (∑ s : Bool, ∑ c : Bool, pt (F (LW e s c))) ≤ (if e = i then m else 4) := by
    intro e
    by_cases he : e = i
    · rw [if_pos he, he]
      exact h
    · rw [if_neg he]
      exact rowL F e
  unfold cL
  exact le_of_le_of_eq (Finset.sum_le_sum (fun e _ => row e)) hn

/-- Bound on the H count when row `i` contributes at most `m`. -/
theorem cH_row (F : World → Bool) (i : Fin 6) (m n : ℕ)
    (hn : (∑ e : Fin 6, (if e = i then m else 6)) = n)
    (h : (∑ k : Fin 3, ∑ o : Bool, pt (F (HW i k o))) ≤ m) : cH F ≤ n := by
  have row : ∀ e : Fin 6,
      (∑ k : Fin 3, ∑ o : Bool, pt (F (HW e k o))) ≤ (if e = i then m else 6) := by
    intro e
    by_cases he : e = i
    · rw [if_pos he, he]
      exact h
    · rw [if_neg he]
      exact rowH F e
  unfold cH
  exact le_of_le_of_eq (Finset.sum_le_sum (fun e _ => row e)) hn

/-! ### Rejected actions in the dual states -/

theorem lst_none (i : Fin 6) (s c x : Bool) : lst i s c (false, i, x) = false := by
  show ((!(decide (i = i))) && (decide (x = Bool.xor (cm i.val i.val) s))) = false
  exact and_miss (decide (i = i)) _ (decide_eq_true rfl)

theorem hst_none (i : Fin 6) (k : Fin 3) (o x : Bool) : hst i k o (false, i, x) = false := by
  show ((!(decide (i = i))) &&
    ((!(decide (i.val = Nat.mod (i.val + k.val + 1) 6))) || (decide (x = o)))) = false
  exact and_miss (decide (i = i)) _ (decide_eq_true rfl)

theorem hst_flip (e : Fin 6) (k : Fin 3) (y : Bool) (j : Fin 6)
    (hj : j.val = Nat.mod (e.val + k.val + 1) 6) : hst e k (!y) (false, j, y) = false := by
  show ((!(decide (j = e))) &&
    ((!(decide (j.val = Nat.mod (e.val + k.val + 1) 6))) || (decide (y = (!y))))) = false
  exact flip_miss (decide (j = e)) (decide (j.val = Nat.mod (e.val + k.val + 1) 6)) y
    (decide_eq_true hj)

theorem hst_yflip (e : Fin 6) (k : Fin 3) (j : Fin 6) (y : Bool) :
    hst e k (!y) (true, j, y) = false :=
  ypair_miss (decide (Nat.mod j.val 3 = k.val)) y

/-! ### Two X actions -/

theorem same_L (i : Fin 6) (x y : Bool) : cL (two (false, i, x) (false, i, y)) ≤ 20 :=
  cL_row (two (false, i, x) (false, i, y)) i 0 20 (tab_20 i)
    (rowL_none (two (false, i, x) (false, i, y)) i (fun s c =>
      or_miss (lst i s c (false, i, x)) (lst i s c (false, i, y))
        (lst_none i s c x) (lst_none i s c y)))

theorem same_H (i : Fin 6) (x y : Bool) : cH (two (false, i, x) (false, i, y)) ≤ 30 :=
  cH_row (two (false, i, x) (false, i, y)) i 0 30 (tab_30 i)
    (rowH_none (two (false, i, x) (false, i, y)) i (fun k o =>
      or_miss (hst i k o (false, i, x)) (hst i k o (false, i, y))
        (hst_none i k o x) (hst_none i k o y)))

theorem tab_near : ∀ i j : Fin 6, i ≠ j →
    (∃ k : Fin 3, j.val = Nat.mod (i.val + k.val + 1) 6) ∨
      (∃ k : Fin 3, i.val = Nat.mod (j.val + k.val + 1) 6) := by
  decide

/-- Two X actions from different pairs are both rejected in some dual H state. -/
theorem cross_H (i j : Fin 6) (x y : Bool) (hij : i ≠ j) :
    cH (two (false, i, x) (false, j, y)) ≤ 35 := by
  rcases tab_near i j hij with h | h
  · obtain ⟨k, hk⟩ := h
    exact cH_row (two (false, i, x) (false, j, y)) i 5 35 (tab_35 i)
      (rowH_one (two (false, i, x) (false, j, y)) i k (!y)
        (or_miss (hst i k (!y) (false, i, x)) (hst i k (!y) (false, j, y))
          (hst_none i k (!y) x) (hst_flip i k y j hk)))
  · obtain ⟨k, hk⟩ := h
    exact cH_row (two (false, i, x) (false, j, y)) j 5 35 (tab_35 j)
      (rowH_one (two (false, i, x) (false, j, y)) j k (!x)
        (or_miss (hst j k (!x) (false, i, x)) (hst j k (!x) (false, j, y))
          (hst_flip j k x i hk) (hst_none j k (!x) y)))

/-- Row count for two X actions. `a` and `b` say that the respective pair is empty and `p` that
the two actions need different signs. -/
def rowXX (a b p : Bool) : ℕ := cond a (cond b 0 2) (cond b 2 (cond p 4 2))

theorem lxx_key : ∀ a b u v x y : Bool,
    (∑ s : Bool, ∑ _c : Bool, pt (((!a) && decide (x = Bool.xor u s)) ||
      ((!b) && decide (y = Bool.xor v s))))
      = rowXX a b (Bool.xor (Bool.xor u v) (Bool.xor x y)) := by
  decide

theorem tab_xx_t : ∀ i j : Fin 6, i ≠ j →
    (∑ e : Fin 6, rowXX (decide (i = e)) (decide (j = e))
      (Bool.xor (Bool.xor (cm e.val i.val) (cm e.val j.val)) true)) = 16 := by
  decide

theorem tab_xx_f : ∀ i j : Fin 6, i ≠ j →
    (∑ e : Fin 6, rowXX (decide (i = e)) (decide (j = e))
      (Bool.xor (Bool.xor (cm e.val i.val) (cm e.val j.val)) false)) = 16 := by
  decide

/-- Orthogonality of the conference matrix, as a row count. -/
theorem tab_xx (i j : Fin 6) (h : i ≠ j) (p : Bool) :
    (∑ e : Fin 6, rowXX (decide (i = e)) (decide (j = e))
      (Bool.xor (Bool.xor (cm e.val i.val) (cm e.val j.val)) p)) = 16 := by
  cases p
  · exact tab_xx_f i j h
  · exact tab_xx_t i j h

theorem cross_L (i j : Fin 6) (x y : Bool) (hij : i ≠ j) :
    cL (two (false, i, x) (false, j, y)) ≤ 16 := by
  refine cL_rows (two (false, i, x) (false, j, y))
    (fun e => rowXX (decide (i = e)) (decide (j = e))
      (Bool.xor (Bool.xor (cm e.val i.val) (cm e.val j.val)) (Bool.xor x y)))
    16 (tab_xx i j hij (Bool.xor x y)) ?_
  intro e
  exact le_of_eq (lxx_key (decide (i = e)) (decide (j = e)) (cm e.val i.val) (cm e.val j.val) x y)

/-! ### Singletons -/

theorem lx_key : ∀ a u x : Bool,
    (∑ s : Bool, ∑ _c : Bool, pt ((!a) && decide (x = Bool.xor u s))) = cond a 0 2 := by
  decide

theorem tab_lx10 : ∀ i : Fin 6, (∑ e : Fin 6, cond (decide (i = e)) (0 : ℕ) 2) = 10 := by
  decide

theorem cL_X (i : Fin 6) (x : Bool) : cL (one (false, i, x)) ≤ 10 := by
  refine cL_rows (one (false, i, x)) (fun e => cond (decide (i = e)) (0 : ℕ) 2)
    10 (tab_lx10 i) ?_
  intro e
  exact le_of_eq (lx_key (decide (i = e)) (cm e.val i.val) x)

theorem hx_key : ∀ a b x : Bool,
    (∑ o : Bool, pt ((!a) && ((!b) || decide (x = o)))) = cond a 0 (cond b 1 2) := by
  decide

theorem tab_hx27 : ∀ i : Fin 6, (∑ e : Fin 6, ∑ k : Fin 3, occHX e k i) = 27 := by
  decide

theorem cH_X (i : Fin 6) (x : Bool) : cH (one (false, i, x)) ≤ 27 := by
  have row : ∀ (e : Fin 6) (k : Fin 3),
      (∑ o : Bool, pt (one (false, i, x) (HW e k o))) ≤ occHX e k i :=
    fun e k => le_of_eq (hx_key (decide (i = e))
      (decide (i.val = Nat.mod (e.val + k.val + 1) 6)) x)
  unfold cH
  exact le_of_le_of_eq
    (Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun k _ => row e k))) (tab_hx27 i)

theorem ly_key : ∀ y : Bool, (∑ _s : Bool, ∑ c : Bool, pt (decide (y = c))) = 2 := by
  decide

theorem cL_Y (i : Fin 6) (y : Bool) : cL (one (true, i, y)) ≤ 12 := by
  refine cL_rows (one (true, i, y)) (fun _ => 2) 12 tab_12 ?_
  intro e
  exact le_of_eq (ly_key y)

theorem hy_key : ∀ a y : Bool,
    (∑ o : Bool, pt ((!a) && decide (y = o))) = cond a 0 1 := by
  decide

theorem tab_hy12 : ∀ i : Fin 6, (∑ _e : Fin 6, ∑ k : Fin 3, occHY k i) = 12 := by
  decide

theorem cH_Y (i : Fin 6) (y : Bool) : cH (one (true, i, y)) ≤ 12 := by
  have row : ∀ (e : Fin 6) (k : Fin 3),
      (∑ o : Bool, pt (one (true, i, y) (HW e k o))) ≤ occHY k i :=
    fun e k => le_of_eq (hy_key (decide (Nat.mod i.val 3 = k.val)) y)
  unfold cH
  exact le_of_le_of_eq
    (Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun k _ => row e k))) (tab_hy12 i)

/-! ### Lists containing a Y action -/

theorem lxy_key : ∀ a u x y : Bool,
    (∑ s : Bool, ∑ c : Bool, pt (((!a) && decide (x = Bool.xor u s)) || decide (y = c)))
      = cond a 2 3 := by
  decide

theorem tab_lxy : ∀ i : Fin 6, (∑ e : Fin 6, cond (decide (i = e)) (2 : ℕ) 3) = 17 := by
  decide

theorem cL_XY (i : Fin 6) (x : Bool) (j : Fin 6) (y : Bool) :
    cL (two (false, i, x) (true, j, y)) ≤ 17 := by
  refine cL_rows (two (false, i, x) (true, j, y)) (fun e => cond (decide (i = e)) (2 : ℕ) 3)
    17 (tab_lxy i) ?_
  intro e
  exact le_of_eq (lxy_key (decide (i = e)) (cm e.val i.val) x y)

theorem cH_XY (i : Fin 6) (x : Bool) (j : Fin 6) (y : Bool) :
    cH (two (false, i, x) (true, j, y)) ≤ 33 :=
  cH_row (two (false, i, x) (true, j, y)) i 3 33 (tab_33 i)
    (rowH_half (two (false, i, x) (true, j, y)) i (!y) (fun k =>
      or_miss (hst i k (!y) (false, i, x)) (hst i k (!y) (true, j, y))
        (hst_none i k (!y) x) (hst_yflip i k j y)))

theorem cH_sub (a b : Act) : cH (two a b) ≤ cH (one a) + cH (one b) := by
  unfold cH
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro o _
  exact pt_or (one a (HW e k o)) (one b (HW e k o))

theorem cH_YY (i : Fin 6) (x : Bool) (j : Fin 6) (y : Bool) :
    cH (two (true, i, x) (true, j, y)) ≤ 24 := by
  have a := cH_sub (true, i, x) (true, j, y)
  have b := cH_Y i x
  have c := cH_Y j y
  omega

/-! ## Coverage table -/

theorem single_caps : ∀ (g : Bool) (i : Fin 6) (b : Bool),
    cR (one (g, i, b)) ≤ 84 ∧ cD (one (g, i, b)) ≤ 204 := by
  intro g i b
  cases g
  · have hL := cL_X i b
    have hH := cH_X i b
    unfold cR cD
    exact ⟨by omega, by omega⟩
  · have hL := cL_Y i b
    have hH := cH_Y i b
    unfold cR cD
    exact ⟨by omega, by omega⟩

theorem pair_XX : ∀ (i : Fin 6) (x : Bool) (j : Fin 6) (y : Bool),
    cR (two (false, i, x) (false, j, y)) ≤ 120 ∧
    cD (two (false, i, x) (false, j, y)) ≤ 360 ∧
    (cR (two (false, i, x) (false, j, y)) = 120 →
      cH (two (false, i, x) (false, j, y)) ≤ 30 ∧ i = j ∧ y = !x) := by
  intro i x j y
  by_cases hij : i = j
  · rw [← hij]
    have hL := same_L i x y
    have hH := same_H i x y
    by_cases hxy : y = (!x)
    · refine ⟨?_, ?_, fun _ => ⟨hH, rfl, hxy⟩⟩
      · unfold cR
        omega
      · unfold cD
        omega
    · have hyx : y = x := not_flip x y hxy
      have hs : cL (two (false, i, x) (false, i, y)) ≤ 10 := by
        rw [hyx, two_self]
        exact cL_X i x
      have hR : cR (two (false, i, x) (false, i, y)) ≤ 90 := by
        unfold cR
        omega
      have hD : cD (two (false, i, x) (false, i, y)) ≤ 360 := by
        unfold cD
        omega
      exact ⟨by omega, hD, fun hc => absurd hc (by omega)⟩
  · have hL := cross_L i j x y hij
    have hH := cross_H i j x y hij
    have hR : cR (two (false, i, x) (false, j, y)) ≤ 118 := by
      unfold cR
      omega
    have hD : cD (two (false, i, x) (false, j, y)) ≤ 360 := by
      unfold cD
      omega
    exact ⟨by omega, hD, fun hc => absurd hc (by omega)⟩

theorem pair_XY : ∀ (i : Fin 6) (x : Bool) (j : Fin 6) (y : Bool),
    cR (two (false, i, x) (true, j, y)) < 120 ∧
    cD (two (false, i, x) (true, j, y)) ≤ 360 := by
  intro i x j y
  have hL := cL_XY i x j y
  have hH := cH_XY i x j y
  unfold cR cD
  exact ⟨by omega, by omega⟩

theorem pair_YY : ∀ (i : Fin 6) (x : Bool) (j : Fin 6) (y : Bool),
    cR (two (true, i, x) (true, j, y)) ≤ 120 ∧
    cH (two (true, i, x) (true, j, y)) ≤ 24 := by
  intro i x j y
  have hL := cL_le (two (true, i, x) (true, j, y))
  have hH := cH_YY i x j y
  have hR : cR (two (true, i, x) (true, j, y)) ≤ 120 := by
    unfold cR
    omega
  exact ⟨hR, hH⟩

theorem lstX_hit : ∀ (e j : Fin 6) (s c x : Bool), e ≠ j →
    (lst e s c (false, j, x) || lst e s c (false, j, !x)) = true := by
  intro e j s c x h
  show (((!(decide (j = e))) && (decide (x = Bool.xor (cm e.val j.val) s))) ||
    ((!(decide (j = e))) && (decide ((!x) = Bool.xor (cm e.val j.val) s)))) = true
  exact full_key (decide (j = e)) x (Bool.xor (cm e.val j.val) s)
    (decide_eq_false (fun hj => h hj.symm))

theorem lstX_end : ∀ (e j : Fin 6) (s c y : Bool), lst e s c (false, j, y) = true →
    y = Bool.xor (cm e.val j.val) s := by
  intro e j s c y h
  exact end_key (decide (j = e)) y (Bool.xor (cm e.val j.val) s) h

theorem tot14 : ∀ j : Fin 6,
    (∑ e : Fin 6, ∑ _s : Bool, (if e = j then (2 : ℕ) else 1)) = 14 := by
  decide

theorem two_comm (a b : Act) : two a b = two b a := by
  apply funext
  intro h
  show (h.1 a || h.1 b) = (h.1 b || h.1 a)
  cases h.1 a <;> cases h.1 b <;> rfl

theorem single_cap (a : Act) : cR (one a) ≤ 84 ∧ cD (one a) ≤ 204 := by
  obtain ⟨g, i, b⟩ := a
  exact single_caps g i b

theorem list_R (a b : Act) : cR (two a b) ≤ 120 := by
  obtain ⟨g, i, x⟩ := a
  obtain ⟨g', j, y⟩ := b
  cases g
  · cases g'
    · exact (pair_XX i x j y).1
    · exact le_of_lt (pair_XY i x j y).1
  · cases g'
    · rw [two_comm]
      exact le_of_lt (pair_XY j y i x).1
    · exact (pair_YY i x j y).1

theorem list_D (a b : Act) (h : ¬(a.1 = true ∧ b.1 = true)) : cD (two a b) ≤ 360 := by
  obtain ⟨g, i, x⟩ := a
  obtain ⟨g', j, y⟩ := b
  cases g
  · cases g'
    · exact (pair_XX i x j y).2.1
    · exact (pair_XY i x j y).2
  · cases g'
    · rw [two_comm]
      exact (pair_XY j y i x).2
    · exact (h ⟨rfl, rfl⟩).elim

theorem list_Y (a b : Act) (ha : a.1 = true) (hb : b.1 = true) : cH (two a b) ≤ 24 := by
  obtain ⟨g, i, x⟩ := a
  obtain ⟨g', j, y⟩ := b
  cases g
  · exact absurd ha Bool.false_ne_true
  · cases g'
    · exact absurd hb Bool.false_ne_true
    · exact (pair_YY i x j y).2

/-- Classification of R-tight lists: H-coverage is at most y, with equality only for a
designated X pair. -/
theorem list_tight (a b : Act) (h : cR (two a b) = 120) :
    cH (two a b) ≤ 30 ∧
      (cH (two a b) = 30 → ∃ (j : Fin 6) (x : Bool), a = (false, j, x) ∧ b = (false, j, !x)) := by
  obtain ⟨g, i, x⟩ := a
  obtain ⟨g', j, y⟩ := b
  cases g
  · cases g'
    · obtain ⟨t1, t2, t3⟩ := (pair_XX i x j y).2.2 h
      exact ⟨t1, fun _ => ⟨i, x, rfl, by rw [t2, t3]⟩⟩
    · exact absurd h (ne_of_lt (pair_XY i x j y).1)
  · cases g'
    · rw [two_comm] at h
      exact absurd h (ne_of_lt (pair_XY j y i x).1)
    · have t := (pair_YY i x j y).2
      exact ⟨by omega, fun hh => absurd hh (by omega)⟩

/-! ## Monotonicity and tightness of counts -/

theorem cL_mono (F G : World → Bool) (h : ∀ w : World, F w = true → G w = true) :
    cL F ≤ cL G := by
  unfold cL
  exact Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun s _ =>
    Finset.sum_le_sum (fun c _ => pt_mono _ _ (h _))))

theorem cH_mono (F G : World → Bool) (h : ∀ w : World, F w = true → G w = true) :
    cH F ≤ cH G := by
  unfold cH
  exact Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun k _ =>
    Finset.sum_le_sum (fun o _ => pt_mono _ _ (h _))))

theorem cR_mono (F G : World → Bool) (h : ∀ w : World, F w = true → G w = true) :
    cR F ≤ cR G := by
  have a := cL_mono F G h
  have b := cH_mono F G h
  unfold cR
  omega

theorem cD_mono (F G : World → Bool) (h : ∀ w : World, F w = true → G w = true) :
    cD F ≤ cD G := by
  have a := cL_mono F G h
  have b := cH_mono F G h
  unfold cD
  omega

theorem cL_eq (F : World → Bool) :
    cL F = ∑ j : Fin 6 × Bool × Bool, pt (F (LW j.1 j.2.1 j.2.2)) := by
  simp only [cL, Fintype.sum_prod_type]

theorem cH_eq (F : World → Bool) :
    cH F = ∑ j : Fin 6 × Fin 3 × Bool, pt (F (HW j.1 j.2.1 j.2.2)) := by
  simp only [cH, Fintype.sum_prod_type]

theorem cL_tight (F G : World → Bool) (h : ∀ w : World, F w = true → G w = true)
    (hc : cL G ≤ cL F) (e : Fin 6) (s c : Bool) (hG : G (LW e s c) = true) :
    F (LW e s c) = true := by
  have hle : ∀ j : Fin 6 × Bool × Bool, j ∈ (Finset.univ : Finset (Fin 6 × Bool × Bool)) →
      pt (F (LW j.1 j.2.1 j.2.2)) ≤ pt (G (LW j.1 j.2.1 j.2.2)) :=
    fun j _ => pt_mono _ _ (h _)
  have heq : ∑ j : Fin 6 × Bool × Bool, pt (F (LW j.1 j.2.1 j.2.2))
      = ∑ j : Fin 6 × Bool × Bool, pt (G (LW j.1 j.2.1 j.2.2)) :=
    (cL_eq F).symm.trans ((le_antisymm (cL_mono F G h) hc).trans (cL_eq G))
  have hpt := (Finset.sum_eq_sum_iff_of_le hle).mp heq (e, s, c) (Finset.mem_univ _)
  exact pt_eq (F (LW e s c)) (G (LW e s c)) hpt hG

theorem ask_two (Q : World → Bool) (d : Bool → Act) :
    ∀ h : World, asked Q d h = true → two (d false) (d true) h = true :=
  fun h hs => RefitOnlyPrice.success_le_hit (fun (w : World) (a : Act) => w.1 a) Q d h hs

theorem asked_R (Q : World → Bool) (d : Bool → Act) : cR (asked Q d) ≤ 120 :=
  le_trans (cR_mono (asked Q d) (two (d false) (d true)) (ask_two Q d)) (list_R _ _)

/-! ## Averaging real-weight lotteries over the dual states -/

theorem prior_avg {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (F : I → World → Bool)
    (t n : ℝ) (W : J → World) (hn : (Fintype.card J : ℝ) = n)
    (ht : ∀ h : World, t ≤ ∑ i, w i * ((pt (F i h) : ℕ) : ℝ)) :
    n * t ≤ ∑ i, w i * ((∑ j : J, pt (F i (W j)) : ℕ) : ℝ) := by
  have e1 : n * t = (∑ _j : J, t) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
  have e2 : (∑ _j : J, t) ≤ (∑ j : J, ∑ i, w i * ((pt (F i (W j)) : ℕ) : ℝ)) :=
    Finset.sum_le_sum (fun j _ => ht (W j))
  have e3 : (∑ j : J, ∑ i, w i * ((pt (F i (W j)) : ℕ) : ℝ))
      = (∑ i, ∑ j : J, w i * ((pt (F i (W j)) : ℕ) : ℝ)) := Finset.sum_comm
  have e4 : (∑ i, ∑ j : J, w i * ((pt (F i (W j)) : ℕ) : ℝ))
      = (∑ i, w i * ((∑ j : J, pt (F i (W j)) : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_sum, Finset.mul_sum]
  exact le_of_eq_of_le e1 (le_of_le_of_eq e2 (e3.trans e4))

theorem card_L : (Fintype.card (Fin 6 × Bool × Bool) : ℝ) = 24 := by
  have h : Fintype.card (Fin 6 × Bool × Bool) = 24 := by
    first
      | rfl
      | decide
      | simp
  exact (congrArg (fun n : ℕ => (n : ℝ)) h).trans (by norm_num)

theorem card_H : (Fintype.card (Fin 6 × Fin 3 × Bool) : ℝ) = 36 := by
  have h : Fintype.card (Fin 6 × Fin 3 × Bool) = 36 := by
    first
      | rfl
      | decide
      | simp
  exact (congrArg (fun n : ℕ => (n : ℝ)) h).trans (by norm_num)

theorem prior_L {I : Type} [Fintype I] (w : I → ℝ) (F : I → World → Bool) (t : ℝ)
    (ht : ∀ h : World, t ≤ ∑ i, w i * ((pt (F i h) : ℕ) : ℝ)) :
    24 * t ≤ ∑ i, w i * ((cL (F i) : ℕ) : ℝ) := by
  have a := prior_avg w F t 24 (fun j : Fin 6 × Bool × Bool => LW j.1 j.2.1 j.2.2) card_L ht
  refine le_of_le_of_eq a (Finset.sum_congr rfl ?_)
  intro i _
  exact congrArg (fun n : ℕ => w i * (n : ℝ)) (cL_eq (F i)).symm

theorem prior_H {I : Type} [Fintype I] (w : I → ℝ) (F : I → World → Bool) (t : ℝ)
    (ht : ∀ h : World, t ≤ ∑ i, w i * ((pt (F i h) : ℕ) : ℝ)) :
    36 * t ≤ ∑ i, w i * ((cH (F i) : ℕ) : ℝ) := by
  have a := prior_avg w F t 36 (fun j : Fin 6 × Fin 3 × Bool => HW j.1 j.2.1 j.2.2) card_H ht
  refine le_of_le_of_eq a (Finset.sum_congr rfl ?_)
  intro i _
  exact congrArg (fun n : ℕ => w i * (n : ℝ)) (cH_eq (F i)).symm

theorem prior_comb {I : Type} [Fintype I] (w : I → ℝ) (F : I → World → Bool) (t : ℝ)
    (ht : ∀ h : World, t ≤ ∑ i, w i * ((pt (F i h) : ℕ) : ℝ)) (a b : ℕ) :
    (a : ℝ) * (24 * t) + (b : ℝ) * (36 * t)
      ≤ ∑ i, w i * ((a * cL (F i) + b * cH (F i) : ℕ) : ℝ) := by
  have hL := prior_L w F t ht
  have hH := prior_H w F t ht
  have e : ∑ i, w i * ((a * cL (F i) + b * cH (F i) : ℕ) : ℝ)
      = (a : ℝ) * ∑ i, w i * ((cL (F i) : ℕ) : ℝ)
        + (b : ℝ) * ∑ i, w i * ((cH (F i) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mul_add,
      mul_left_comm (w i) (a : ℝ) ((cL (F i) : ℕ) : ℝ),
      mul_left_comm (w i) (b : ℝ) ((cH (F i) : ℕ) : ℝ)]
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg a))
    (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg b))

theorem prior_R {I : Type} [Fintype I] (w : I → ℝ) (F : I → World → Bool) (t : ℝ)
    (ht : ∀ h : World, t ≤ ∑ i, w i * ((pt (F i h) : ℕ) : ℝ)) :
    144 * t ≤ ∑ i, w i * ((cR (F i) : ℕ) : ℝ) := by
  have h := prior_comb w F t ht 3 2
  have e : ((3 : ℕ) : ℝ) * (24 * t) + ((2 : ℕ) : ℝ) * (36 * t) = 144 * t := by
    first
      | (simp only [Nat.cast_ofNat]; linarith)
      | (norm_num; linarith)
      | linarith
  exact le_of_eq_of_le e.symm h

theorem prior_D {I : Type} [Fintype I] (w : I → ℝ) (F : I → World → Bool) (t : ℝ)
    (ht : ∀ h : World, t ≤ ∑ i, w i * ((pt (F i h) : ℕ) : ℝ)) :
    432 * t ≤ ∑ i, w i * ((cD (F i) : ℕ) : ℝ) := by
  have h := prior_comb w F t ht 15 2
  have e : ((15 : ℕ) : ℝ) * (24 * t) + ((2 : ℕ) : ℝ) * (36 * t) = 432 * t := by
    first
      | (simp only [Nat.cast_ofNat]; linarith)
      | (norm_num; linarith)
      | linarith
  exact le_of_eq_of_le e.symm h

theorem natcap (n m : ℕ) (r : ℝ) (hr : (m : ℝ) = r) (h : n ≤ m) : (n : ℝ) ≤ r := by
  have h' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
  exact le_of_le_of_eq h' hr

theorem cast_back (n m : ℕ) (r : ℝ) (hr : (m : ℝ) = r) (h : (n : ℝ) = r) : n = m := by
  have e : (n : ℝ) = (m : ℝ) := h.trans hr.symm
  first
    | exact Nat.cast_injective e
    | exact Nat.cast_inj.mp e

theorem cap_cast (b : Bool) (n Y X : ℕ) (y x : ℝ) (hy : (Y : ℝ) = y) (hx : (X : ℝ) = x)
    (h1 : b = true → n ≤ Y) (h0 : b = false → n ≤ X) :
    (n : ℝ) ≤ if b then y else x := by
  cases b
  · show (n : ℝ) ≤ x
    exact natcap n X x hx (h0 rfl)
  · show (n : ℝ) ≤ y
    exact natcap n Y y hy (h1 rfl)

theorem avg_le {I : Type} [Fintype I] (w v : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (y : ℝ) (cap : ∀ i, v i ≤ y) : ∑ i, w i * v i ≤ y := by
  have h : (∑ i, w i * v i) ≤ (∑ i, w i * y) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cap i) (hw i))
  have e : (∑ i, w i * y) = y := by
    rw [← Finset.sum_mul, total, one_mul]
  exact le_of_le_of_eq h e

/-- The shared dual bound with caps required only on atoms of positive weight. -/
theorem support_dual {I : Type} [Fintype I] (w v : I → ℝ) (buy : I → Bool)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (x y : ℝ)
    (cap : ∀ i, 0 < w i → v i ≤ if buy i then y else x) :
    ∑ i, w i * v i ≤ (1 - CalibrationDecision.mass w buy) * x
      + CalibrationDecision.mass w buy * y := by
  have bound : ∀ i, w i * v i ≤ w i * x + (if buy i then w i else 0) * (y - x) := by
    intro i
    have hi : w i * v i ≤ w i * (if buy i then y else x) := by
      by_cases h0 : 0 < w i
      · exact mul_le_mul_of_nonneg_left (cap i h0) (hw i)
      · have hz : w i = 0 := le_antisymm (not_lt.mp h0) (hw i)
        exact le_of_eq (by rw [hz, zero_mul, zero_mul])
    cases h : buy i <;> simp [h] at hi ⊢ <;> linarith
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, total] at upper
  unfold CalibrationDecision.mass
  linarith

/-- Support tightness for real weights. -/
theorem weighted_tight {I : Type} [Fintype I] (w v : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (y : ℝ) (cap : ∀ i, 0 < w i → v i ≤ y)
    (low : y ≤ ∑ i, w i * v i) : ∀ i, 0 < w i → v i = y := by
  have nn : ∀ i : I, i ∈ (Finset.univ : Finset I) → 0 ≤ w i * (y - v i) := by
    intro i _
    rcases (hw i).eq_or_lt with h0 | h0
    · exact le_of_eq (by rw [← h0, zero_mul])
    · exact mul_nonneg h0.le (sub_nonneg.mpr (cap i h0))
  have e : ∑ i, w i * (y - v i) = y - ∑ i, w i * v i := by
    have e1 : ∀ i, w i * (y - v i) = w i * y - w i * v i := fun i => mul_sub _ _ _
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, ← Finset.sum_mul,
      total, one_mul]
  have sz : ∑ i, w i * (y - v i) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg nn)
    rw [e]
    linarith
  intro i hi
  have z := (Finset.sum_eq_zero_iff_of_nonneg nn).mp sz i (Finset.mem_univ i)
  rcases mul_eq_zero.mp z with h | h
  · exact absurd h hi.ne'
  · linarith

/-! ## The optimal face and the refitting obstruction -/

theorem full_upper (v : ℝ) (hv : FullFeasible v) : v ≤ 5 / 6 := by
  obtain ⟨J, inst, p, hp⟩ := hv
  have hv' : ∀ h : World,
      v ≤ ∑ i, p.w i * ((pt (asked (p.ask i) (p.dec i) h) : ℕ) : ℝ) := hp
  have hR : 144 * v ≤ ∑ i, p.w i * ((cR (asked (p.ask i) (p.dec i)) : ℕ) : ℝ) :=
    prior_R p.w (fun i => asked (p.ask i) (p.dec i)) v hv'
  have u : ∑ i, p.w i * ((cR (asked (p.ask i) (p.dec i)) : ℕ) : ℝ) ≤ 120 :=
    avg_le p.w (fun i => ((cR (asked (p.ask i) (p.dec i)) : ℕ) : ℝ)) p.nonneg p.total 120
      (fun i => natcap _ 120 120 (by norm_num) (asked_R (p.ask i) (p.dec i)))
  linarith

theorem face_onFace : OnFace facePolicy :=
  ⟨facePolicy.dec, fun v hv h => le_trans (full_upper v hv) (le_of_eq (face_full h).symm)⟩

/-- Every positively weighted question of a full-purchase optimum has a designated X witness:
its optimal decoder ranges over one X pair and succeeds on every dual L state in which that
pair is nonempty. -/
theorem face_support {I : Type} [Fintype I] (p : Policy I) (d : I → Bool → Act)
    (hd : ∀ h : World, (5 / 6 : ℝ) ≤ p.fullValue d h) (i : I) (hi : 0 < p.w i) :
    ∃ (j : Fin 6) (x : Bool), d i false = (false, j, x) ∧ d i true = (false, j, !x) ∧
      ∀ (e : Fin 6) (s c : Bool), e ≠ j →
        (LW e s c).1 (d i (p.ask i (LW e s c))) = true := by
  have hv : ∀ h : World,
      (5 / 6 : ℝ) ≤ ∑ k, p.w k * ((pt (asked (p.ask k) (d k) h) : ℕ) : ℝ) := hd
  have hR : 144 * (5 / 6 : ℝ) ≤ ∑ k, p.w k * ((cR (asked (p.ask k) (d k)) : ℕ) : ℝ) :=
    prior_R p.w (fun k => asked (p.ask k) (d k)) (5 / 6) hv
  have hH : 36 * (5 / 6 : ℝ) ≤ ∑ k, p.w k * ((cH (asked (p.ask k) (d k)) : ℕ) : ℝ) :=
    prior_H p.w (fun k => asked (p.ask k) (d k)) (5 / 6) hv
  have hR' : (120 : ℝ) ≤ ∑ k, p.w k * ((cR (asked (p.ask k) (d k)) : ℕ) : ℝ) := by linarith
  have hH' : (30 : ℝ) ≤ ∑ k, p.w k * ((cH (asked (p.ask k) (d k)) : ℕ) : ℝ) := by linarith
  have tR := weighted_tight p.w (fun k => ((cR (asked (p.ask k) (d k)) : ℕ) : ℝ))
    p.nonneg p.total 120
    (fun k _ => natcap _ 120 120 (by norm_num) (asked_R (p.ask k) (d k))) hR'
  have tightR : ∀ k, 0 < p.w k → cR (asked (p.ask k) (d k)) = 120 := by
    intro k hk
    have t : ((cR (asked (p.ask k) (d k)) : ℕ) : ℝ) = 120 := tR k hk
    exact cast_back _ 120 120 (by norm_num) t
  have listR : ∀ k, 0 < p.w k → cR (two (d k false) (d k true)) = 120 := by
    intro k hk
    have t := tightR k hk
    have m := cR_mono (asked (p.ask k) (d k)) (two (d k false) (d k true))
      (ask_two (p.ask k) (d k))
    have l := list_R (d k false) (d k true)
    omega
  have capH : ∀ k, 0 < p.w k → cH (asked (p.ask k) (d k)) ≤ 30 := by
    intro k hk
    exact le_trans (cH_mono (asked (p.ask k) (d k)) (two (d k false) (d k true))
      (ask_two (p.ask k) (d k))) (list_tight _ _ (listR k hk)).1
  have tH := weighted_tight p.w (fun k => ((cH (asked (p.ask k) (d k)) : ℕ) : ℝ))
    p.nonneg p.total 30 (fun k hk => natcap _ 30 30 (by norm_num) (capH k hk)) hH'
  have cH30 : cH (asked (p.ask i) (d i)) = 30 := by
    have t : ((cH (asked (p.ask i) (d i)) : ℕ) : ℝ) = 30 := tH i hi
    exact cast_back _ 30 30 (by norm_num) t
  have T := list_tight (d i false) (d i true) (listR i hi)
  have m := cH_mono (asked (p.ask i) (d i)) (two (d i false) (d i true))
    (ask_two (p.ask i) (d i))
  have two30 : cH (two (d i false) (d i true)) = 30 := by
    have T1 := T.1
    omega
  obtain ⟨j, x, h0, h1⟩ := T.2 two30
  have hle : cL (two (d i false) (d i true)) ≤ cL (asked (p.ask i) (d i)) := by
    have t1 := tightR i hi
    have t2 := listR i hi
    unfold cR at t1 t2
    omega
  refine ⟨j, x, h0, h1, ?_⟩
  intro e s c hne
  have hit : two (d i false) (d i true) (LW e s c) = true := by
    rw [h0, h1]
    exact lstX_hit e j s c x hne
  exact cL_tight (asked (p.ask i) (d i)) (two (d i false) (d i true))
    (ask_two (p.ask i) (d i)) hle e s c hit

theorem lstY (e : Fin 6) (s c : Bool) (a : Act) (h : a.1 = true) :
    (LW e s c).1 a = decide (a.2.2 = c) := by
  obtain ⟨g, i, y⟩ := a
  cases g
  · exact absurd h Bool.false_ne_true
  · rfl

/-- Refitting obstruction: on a question with a designated X witness, any decoder into the Y
group succeeds on at most 14 of the 24 dual L states. -/
theorem refit_cap (Q : World → Bool) (d d' : Bool → Act) (j : Fin 6) (x : Bool)
    (h0 : d false = (false, j, x)) (h1 : d true = (false, j, !x))
    (hf : ∀ (e : Fin 6) (s c : Bool), e ≠ j → (LW e s c).1 (d (Q (LW e s c))) = true)
    (hY0 : (d' false).1 = true) (hY1 : (d' true).1 = true) :
    cL (asked Q d') ≤ 14 := by
  have hY : ∀ q : Bool, (d' q).1 = true := by
    intro q
    cases q
    · exact hY0
    · exact hY1
  have key : ∀ q : Bool, d q = (false, j, Bool.xor x q) := by
    intro q
    cases q
    · exact h0.trans (by cases x <;> rfl)
    · exact h1.trans (by cases x <;> rfl)
  have inner : ∀ (e : Fin 6) (s : Bool),
      ∑ c : Bool, pt (asked Q d' (LW e s c)) ≤ if e = j then (2 : ℕ) else 1 := by
    intro e s
    rw [Fintype.sum_bool]
    by_cases hej : e = j
    · rw [if_pos hej]
      have a1 := pt_le (asked Q d' (LW e s true))
      have a2 := pt_le (asked Q d' (LW e s false))
      omega
    · rw [if_neg hej]
      have hq : ∀ c : Bool,
          Bool.xor x (Q (LW e s c)) = Bool.xor (cm e.val j.val) s := by
        intro c
        have h := hf e s c hej
        rw [key] at h
        exact lstX_end e j s c (Bool.xor x (Q (LW e s c))) h
      have hQ : Q (LW e s true) = Q (LW e s false) :=
        xor_cancel x _ _ ((hq true).trans (hq false).symm)
      have t1 : asked Q d' (LW e s true)
          = decide ((d' (Q (LW e s false))).2.2 = true) := by
        show (LW e s true).1 (d' (Q (LW e s true)))
          = decide ((d' (Q (LW e s false))).2.2 = true)
        rw [hQ]
        exact lstY e s true (d' (Q (LW e s false))) (hY _)
      have t2 : asked Q d' (LW e s false)
          = decide ((d' (Q (LW e s false))).2.2 = false) :=
        lstY e s false (d' (Q (LW e s false))) (hY _)
      rw [t1, t2]
      exact le_of_eq (pt_split _)
  unfold cL
  exact le_of_le_of_eq
    (Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun s _ => inner e s))) (tot14 j)

/-- D-cap for every supported question and every refitted decoder. -/
theorem face_D {I : Type} [Fintype I] (p : Policy I) (d : I → Bool → Act)
    (hd : ∀ h : World, (5 / 6 : ℝ) ≤ p.fullValue d h) (i : I) (hi : 0 < p.w i)
    (d' : Bool → Act) : cD (asked (p.ask i) d') ≤ 360 := by
  obtain ⟨j, x, h0, h1, hf⟩ := face_support p d hd i hi
  by_cases hY : (d' false).1 = true ∧ (d' true).1 = true
  · have a := refit_cap (p.ask i) (d i) d' j x h0 h1 hf hY.1 hY.2
    have b := le_trans (cH_mono (asked (p.ask i) d') (two (d' false) (d' true))
      (ask_two (p.ask i) d')) (list_Y _ _ hY.1 hY.2)
    unfold cD
    omega
  · exact le_trans (cD_mono (asked (p.ask i) d') (two (d' false) (d' true))
      (ask_two (p.ask i) d')) (list_D _ _ hY)

/-! ## Exact purchase rates -/

/-- Success indicator of atom `i`, including its purchase decision. -/
def Policy.hitAt {I : Type} [Fintype I] (p : Policy I) (i : I) (h : World) : Bool :=
  h.1 (CalibrationDecision.action p.buy p.ask p.free p.dec i h)

theorem hitAt_free {I : Type} [Fintype I] (p : Policy I) (i : I) (hb : p.buy i = false) :
    p.hitAt i = one (p.free i) := by
  apply funext
  intro h
  show h.1 (CalibrationDecision.action p.buy p.ask p.free p.dec i h) = h.1 (p.free i)
  first
    | simp [CalibrationDecision.action, hb]
    | exact congrArg h.1 (if_neg (by simp [hb]))

theorem hitAt_paid {I : Type} [Fintype I] (p : Policy I) (i : I) (hb : p.buy i = true) :
    p.hitAt i = asked (p.ask i) (p.dec i) := by
  apply funext
  intro h
  show h.1 (CalibrationDecision.action p.buy p.ask p.free p.dec i h)
    = h.1 (p.dec i (p.ask i h))
  first
    | simp [CalibrationDecision.action, hb]
    | exact congrArg h.1 (if_pos hb)

theorem joint_lower {I : Type} [Fintype I] (p : Policy I) (hp : Reaches p (17 / 24)) :
    1 / 2 ≤ p.rate := by
  have hR : 144 * (17 / 24 : ℝ) ≤ ∑ i, p.w i * ((cR (p.hitAt i) : ℕ) : ℝ) :=
    prior_R p.w p.hitAt (17 / 24) hp
  have u : ∑ i, p.w i * ((cR (p.hitAt i) : ℕ) : ℝ)
      ≤ (1 - p.rate) * 84 + p.rate * 120 := by
    refine support_dual p.w (fun i => ((cR (p.hitAt i) : ℕ) : ℝ)) p.buy p.nonneg p.total
      84 120 ?_
    intro i _
    refine cap_cast (p.buy i) (cR (p.hitAt i)) 120 84 120 84 (by norm_num) (by norm_num) ?_ ?_
    · intro hb
      rw [hitAt_paid p i hb]
      exact asked_R (p.ask i) (p.dec i)
    · intro hb
      rw [hitAt_free p i hb]
      exact (single_cap (p.free i)).1
  linarith

theorem face_lower {I : Type} [Fintype I] (p : Policy I) (hf : OnFace p)
    (hp : Reaches p (17 / 24)) : 17 / 26 ≤ p.rate := by
  obtain ⟨d, hd⟩ := hf
  have hd' : ∀ h : World, (5 / 6 : ℝ) ≤ p.fullValue d h := hd (5 / 6) full_feasible
  have hD : 432 * (17 / 24 : ℝ) ≤ ∑ i, p.w i * ((cD (p.hitAt i) : ℕ) : ℝ) :=
    prior_D p.w p.hitAt (17 / 24) hp
  have u : ∑ i, p.w i * ((cD (p.hitAt i) : ℕ) : ℝ)
      ≤ (1 - p.rate) * 204 + p.rate * 360 := by
    refine support_dual p.w (fun i => ((cD (p.hitAt i) : ℕ) : ℝ)) p.buy p.nonneg p.total
      204 360 ?_
    intro i hi
    refine cap_cast (p.buy i) (cD (p.hitAt i)) 360 204 360 204 (by norm_num) (by norm_num) ?_ ?_
    · intro hb
      rw [hitAt_paid p i hb]
      exact face_D p d hd' i hi (p.dec i)
    · intro hb
      rw [hitAt_free p i hb]
      exact (single_cap (p.free i)).2
  linarith

theorem joint_rate : jointPolicy.rate = 1 / 2 := mix_rate _ _ _ _ _ _ _ _

theorem face_rate : facePolicy.rate = 17 / 26 := mix_rate _ _ _ _ _ _ _ _

/-- The 24-action witness. The full-purchase minimax value is 5/6. At target 17/24 the least
joint purchase probability is 1/2. Over all lotteries whose questions lie on the full-purchase
optimal face, with atom-dependent thinning and unrestricted refitting of the decoder and the
unpaid action, the least purchase probability is 17/26. -/
theorem refit_only_price_witness :
    (FullFeasible (5 / 6) ∧ ∀ v : ℝ, FullFeasible v → v ≤ 5 / 6) ∧
    (JointRate (17 / 24) (1 / 2) ∧ ∀ q : ℝ, JointRate (17 / 24) q → 1 / 2 ≤ q) ∧
    (FaceRate (17 / 24) (17 / 26) ∧ ∀ q : ℝ, FaceRate (17 / 24) q → 17 / 26 ≤ q) := by
  refine ⟨⟨full_feasible, fun v hv => full_upper v hv⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨Idx, inferInstance, jointPolicy, joint_reaches, joint_rate⟩
  · intro q hq
    obtain ⟨I, inst, p, hp, e⟩ := hq
    exact le_of_le_of_eq (joint_lower p hp) e
  · exact ⟨Idx, inferInstance, facePolicy, face_onFace, face_reaches, face_rate⟩
  · intro q hq
    obtain ⟨I, inst, p, hf, hp, e⟩ := hq
    exact le_of_le_of_eq (face_lower p hf hp) e

/-- Universal implementability at the joint rate fails: every face-restricted design reaching
the target purchases with probability strictly above one half. -/
theorem face_exceeds_half (q : ℝ) (hq : FaceRate (17 / 24) q) : 1 / 2 < q := by
  have h := refit_only_price_witness.2.2.2 q hq
  linarith

/-- The universal extension conjecture is false: some purchase rate attainable by a joint design
is not attainable by any design on the full-purchase optimal face. -/
theorem universal_implementability_fails :
    ¬ (∀ q : ℝ, JointRate (17 / 24) q → FaceRate (17 / 24) q) := by
  intro h
  have a := face_exceeds_half (1 / 2) (h (1 / 2) refit_only_price_witness.2.1.1)
  linarith

/-! ## Unassisted optimum -/

noncomputable def freePolicy : Policy Idx :=
  mix (1 / 3) (2 / 3) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) false

/-- `v` is guaranteed in every state by some design that never purchases. -/
def FreeFeasible (v : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Policy I), p.rate = 0 ∧ Reaches p v

theorem free_rate : freePolicy.rate = 0 := mix_rate _ _ _ _ _ _ _ _

theorem free_reaches : Reaches freePolicy (17 / 36) := by
  show ∀ h : World, (17 / 36 : ℝ) ≤ freePolicy.value h
  intro h
  refine le_of_le_of_eq ?_ (mix_value _ _ _ _ _ _ _ false h).symm
  rcases counts h with ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩
  · rw [a, b, c] <;> norm_num
  · rw [a, b, c] <;> norm_num

theorem free_upper {I : Type} [Fintype I] (p : Policy I) (v : ℝ) (h0 : p.rate = 0)
    (hp : Reaches p v) : v ≤ 17 / 36 := by
  have hD : 432 * v ≤ ∑ i, p.w i * ((cD (p.hitAt i) : ℕ) : ℝ) := prior_D p.w p.hitAt v hp
  have u : ∑ i, p.w i * ((cD (p.hitAt i) : ℕ) : ℝ)
      ≤ (1 - p.rate) * 204 + p.rate * 600 := by
    refine support_dual p.w (fun i => ((cD (p.hitAt i) : ℕ) : ℝ)) p.buy p.nonneg p.total
      204 600 ?_
    intro i _
    refine cap_cast (p.buy i) (cD (p.hitAt i)) 600 204 600 204 (by norm_num) (by norm_num) ?_ ?_
    · intro hb
      rw [hitAt_paid p i hb]
      have a := asked_R (p.ask i) (p.dec i)
      unfold cR at a
      unfold cD
      omega
    · intro hb
      rw [hitAt_free p i hb]
      exact (single_cap (p.free i)).2
  rw [h0] at u
  linarith

/-- Without purchase the minimax success is exactly 17/36. -/
theorem unassisted_optimum :
    FreeFeasible (17 / 36) ∧ ∀ v : ℝ, FreeFeasible v → v ≤ 17 / 36 := by
  refine ⟨⟨Idx, inferInstance, freePolicy, free_rate, free_reaches⟩, fun v hv => ?_⟩
  obtain ⟨I, inst, p, h0, hp⟩ := hv
  exact free_upper p v h0 hp

/-! ## Arbitrary shared randomness -/

/-- Probability of a Boolean event. -/
noncomputable def prob {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (S : Ω → Bool) : ℝ :=
  (μ (setOf (fun a => S a = true))).toReal

/-- Event probabilities of a finite-valued random element are weighted sums over its law. -/
theorem law_weights {Ω P : Type} [MeasurableSpace Ω] [Fintype P] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → P)
    (hf : ∀ x : P, MeasurableSet (setOf (fun a => f a = x))) (S : P → Bool) :
    prob μ (fun a => S (f a))
      = ∑ x, (μ (setOf (fun a => f a = x))).toReal * ((pt (S x) : ℕ) : ℝ) := by
  have fib : ∀ x : P,
      setOf (fun a => f a = x) = Set.preimage f (Singleton.singleton x : Set P) := by
    intro x
    apply Set.ext
    intro a
    first
      | exact Iff.rfl
      | simp
  have hf' : ∀ x : P, MeasurableSet (Set.preimage f (Singleton.singleton x : Set P)) := by
    intro x
    rw [← fib x]
    exact hf x
  have k : ∀ T : Finset P,
      Finset.sum T (fun x => μ (Set.preimage f (Singleton.singleton x : Set P)))
        = μ (Set.preimage f (T : Set P)) := by
    intro T
    first
      | exact MeasureTheory.sum_measure_preimage_singleton T (fun x _ => hf' x)
      | rw [← MeasureTheory.measure_biUnion_finset (Set.pairwiseDisjoint_fiber f (T : Set P))
          (fun x _ => hf' x), Finset.set_biUnion_preimage_singleton]
  have r : ∀ T : Finset P,
      (Finset.sum T (fun x => μ (Set.preimage f (Singleton.singleton x : Set P)))).toReal
        = Finset.sum T
          (fun x => (μ (Set.preimage f (Singleton.singleton x : Set P))).toReal) :=
    fun T => ENNReal.toReal_sum (fun x _ => MeasureTheory.measure_ne_top μ _)
  have e : setOf (fun a => S (f a) = true)
      = Set.preimage f
        ((Finset.filter (fun x : P => S x = true) Finset.univ : Finset P) : Set P) := by
    apply Set.ext
    intro a
    have q : a ∈ setOf (fun b => S (f b) = true) ↔ S (f a) = true := by
      first
        | exact Iff.rfl
        | simp [setOf]
    refine q.trans ?_
    simp
  have g : (μ (setOf (fun a => S (f a) = true))).toReal
      = Finset.sum (Finset.filter (fun x : P => S x = true) Finset.univ)
        (fun x => (μ (Set.preimage f (Singleton.singleton x : Set P))).toReal) := by
    rw [e, ← k (Finset.filter (fun x : P => S x = true) Finset.univ), r]
  rw [Finset.sum_filter] at g
  have pw : ∀ x : P,
      (if S x = true then (μ (Set.preimage f (Singleton.singleton x : Set P))).toReal
        else (0 : ℝ))
      = (μ (setOf (fun a => f a = x))).toReal * ((pt (S x) : ℕ) : ℝ) := by
    intro x
    rw [← fib x]
    cases S x <;> simp [pt]
  have g0 : prob μ (fun a => S (f a)) = (μ (setOf (fun a => S (f a) = true))).toReal := rfl
  exact g0.trans (g.trans (Finset.sum_congr rfl (fun x _ => pw x)))

theorem law_total {Ω P : Type} [MeasurableSpace Ω] [Fintype P] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → P)
    (hf : ∀ x : P, MeasurableSet (setOf (fun a => f a = x))) :
    ∑ x, (μ (setOf (fun a => f a = x))).toReal = 1 := by
  have u : setOf (fun _ : Ω => true = true) = Set.univ := by
    apply Set.ext
    intro a
    have q : a ∈ setOf (fun _ : Ω => true = true) ↔ true = true := by
      first
        | exact Iff.rfl
        | simp [setOf]
    exact ⟨fun _ => Set.mem_univ a, fun _ => q.mpr rfl⟩
  have h1 : (μ (setOf (fun _ : Ω => true = true))).toReal = 1 := by
    first
      | rw [u, MeasureTheory.measure_univ, ENNReal.toReal_one]
      | simp
  have p1 : ((pt true : ℕ) : ℝ) = 1 := by
    first
      | exact Nat.cast_one
      | simp [pt]
  have e : ∀ x : P, (μ (setOf (fun a => f a = x))).toReal
      = (μ (setOf (fun a => f a = x))).toReal * ((pt true : ℕ) : ℝ) := by
    intro x
    rw [p1, mul_one]
  have h : prob μ (fun _ : Ω => true)
      = ∑ x, (μ (setOf (fun a => f a = x))).toReal * ((pt true : ℕ) : ℝ) :=
    law_weights μ f hf (fun _ => true)
  have h2 : prob μ (fun _ : Ω => true) = 1 := h1
  exact Eq.trans (Finset.sum_congr rfl (fun x _ => e x)) (h.symm.trans h2)

/-- Reduction to a finite lottery. It preserves the purchase rate, every statewise success with
the decoder `dec`, every full-purchase success with a second decoder `d`, and the probability of
every event about the question. -/
theorem law_policy {Ω P : Type} [MeasurableSpace Ω] [Fintype P] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → P)
    (hf : ∀ x : P, MeasurableSet (setOf (fun a => f a = x)))
    (buy : P → Bool) (ask : P → World → Bool)
    (free : P → Act) (dec d : P → Bool → Act) :
    ∃ p : Policy P, p.rate = prob μ (fun a => buy (f a)) ∧
      (∀ h : World, p.value h =
        prob μ (fun a => h.1 (cond (buy (f a)) (dec (f a) (ask (f a) h)) (free (f a))))) ∧
      (∀ h : World, p.fullValue d h = prob μ (fun a => h.1 (d (f a) (ask (f a) h)))) ∧
      ∀ E : (World → Bool) → Bool, CalibrationDecision.mass p.w (fun i => E (p.ask i))
        = prob μ (fun a => E (ask (f a))) := by
  have m : ∀ S : P → Bool,
      CalibrationDecision.mass (fun x : P => (μ (setOf (fun a => f a = x))).toReal) S
        = prob μ (fun a => S (f a)) := by
    intro S
    have pw : ∀ x : P,
        (if S x then (μ (setOf (fun a => f a = x))).toReal else (0 : ℝ))
        = (μ (setOf (fun a => f a = x))).toReal * ((pt (S x) : ℕ) : ℝ) := by
      intro x
      cases S x <;> simp [pt]
    have e1 : CalibrationDecision.mass
          (fun x : P => (μ (setOf (fun a => f a = x))).toReal) S
        = ∑ x : P, (if S x then (μ (setOf (fun a => f a = x))).toReal else (0 : ℝ)) := rfl
    refine e1.trans (Eq.trans (Finset.sum_congr rfl ?_) (law_weights μ f hf S).symm)
    intro x _
    exact pw x
  refine ⟨⟨⟨fun x => (μ (setOf (fun a => f a = x))).toReal, fun _ => ENNReal.toReal_nonneg,
    law_total μ f hf⟩, buy, ask, free, dec⟩, ?_, ?_, ?_, ?_⟩
  · exact m buy
  · intro h
    refine Eq.trans (value_sum _ h) ?_
    exact (law_weights μ f hf
      (fun x => h.1 (cond (buy x) (dec x (ask x h)) (free x)))).symm
  · intro h
    exact (law_weights μ f hf (fun x => h.1 (d x (ask x h)))).symm
  · intro E
    exact m (fun x => E (ask x))

/-- The full-purchase bound with an arbitrary decoder in place of the policy's own. -/
theorem full_upper_any {I : Type} [Fintype I] (p : Policy I) (d : I → Bool → Act) (v : ℝ)
    (hv : ∀ h : World, v ≤ p.fullValue d h) : v ≤ 5 / 6 := by
  have hv' : ∀ h : World,
      v ≤ ∑ i, p.w i * ((pt (asked (p.ask i) (d i) h) : ℕ) : ℝ) := hv
  have hR : 144 * v ≤ ∑ i, p.w i * ((cR (asked (p.ask i) (d i)) : ℕ) : ℝ) :=
    prior_R p.w (fun i => asked (p.ask i) (d i)) v hv'
  have u : ∑ i, p.w i * ((cR (asked (p.ask i) (d i)) : ℕ) : ℝ) ≤ 120 :=
    avg_le p.w (fun i => ((cR (asked (p.ask i) (d i)) : ℕ) : ℝ)) p.nonneg p.total 120
      (fun i => natcap _ 120 120 (by norm_num) (asked_R (p.ask i) (d i)))
  linarith

/-- Purchase bit, question, unpaid action, decoder, and a decoder witnessing optimality of the
question under full purchase. -/
abbrev Plan : Type := Bool × (World → Bool) × Act × (Bool → Act) × (Bool → Act)

def planWins (x : Plan) (h : World) : Bool :=
  h.1 (cond x.1 (x.2.2.2.1 (x.2.1 h)) x.2.2.1)

def planFull (x : Plan) (h : World) : Bool := h.1 (x.2.2.2.2 (x.2.1 h))

/-- The three bounds hold for a random plan on any probability space, with arbitrary dependence
between its components: full-purchase value at most 5/6, joint purchase probability at least 1/2,
and at least 17/26 when the question lottery is full-purchase optimal. -/
theorem arbitrary_randomness_bounds {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → Plan)
    (hf : ∀ x : Plan, MeasurableSet (setOf (fun a => f a = x))) :
    (∀ v : ℝ, (∀ h : World, v ≤ prob μ (fun a => planFull (f a) h)) → v ≤ 5 / 6) ∧
    ((∀ h : World, (17 / 24 : ℝ) ≤ prob μ (fun a => planWins (f a) h)) →
      1 / 2 ≤ prob μ (fun a => (f a).1) ∧
      ((∀ h : World, (5 / 6 : ℝ) ≤ prob μ (fun a => planFull (f a) h)) →
        17 / 26 ≤ prob μ (fun a => (f a).1))) := by
  have inst : Fintype Plan := Fintype.ofFinite Plan
  obtain ⟨p, hr, hv, hd, _⟩ := law_policy μ f hf (fun x => x.1) (fun x => x.2.1)
    (fun x => x.2.2.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2)
  have hr' : p.rate = prob μ (fun a => (f a).1) := hr
  have hw' : ∀ h : World, p.value h = prob μ (fun a => planWins (f a) h) := hv
  have hd' : ∀ h : World, p.fullValue (fun x => x.2.2.2.2) h
      = prob μ (fun a => planFull (f a) h) := hd
  refine ⟨?_, ?_⟩
  · intro v hv1
    exact full_upper_any p (fun x => x.2.2.2.2) v
      (fun h => le_of_le_of_eq (hv1 h) (hd' h).symm)
  · intro hw
    have hp : ∀ h : World, (17 / 24 : ℝ) ≤ p.value h :=
      fun h => le_of_le_of_eq (hw h) (hw' h).symm
    refine ⟨le_of_le_of_eq (joint_lower p hp) hr', ?_⟩
    intro ho
    have hface : OnFace p :=
      ⟨fun x => x.2.2.2.2, fun v hv1 h =>
        le_trans (full_upper v hv1) (le_of_le_of_eq (ho h) (hd' h).symm)⟩
    exact le_of_le_of_eq (face_lower p hface hp) hr'

end RefitWitness
/-!
# The family of games for arbitrary s: exact coverage under the uniform priors

There are two groups of `n = 5 s + 1` designated pairs. The L and H classes contain every state with
the prescribed occupancy counts. Pair swaps and endpoint flips are bijections of each class, so
double counting gives exact coverage probabilities under the uniform law on each class.
-/

namespace RefitFamily

abbrev Act (n : ℕ) : Type := Bool × Fin n × Bool

abbrev State (n : ℕ) : Type := Act n → Bool

/-- Number of acceptable endpoints of pair `i` in group `g`. -/
def occ {n : ℕ} (h : State n) (g : Bool) (i : Fin n) : ℕ :=
  RefitWitness.pt (h (g, i, false)) + RefitWitness.pt (h (g, i, true))

/-- Number of pairs of group `g` with exactly `k` acceptable endpoints. -/
def num {n : ℕ} (h : State n) (g : Bool) (k : ℕ) : ℕ :=
  ∑ i : Fin n, RefitWitness.pt (decide (occ h g i = k))

/-- Group `g` has `z g` empty, `o g` single and `d g` double pairs. -/
abbrev Has {n : ℕ} (z o d : Bool → ℕ) (h : State n) : Prop :=
  ∀ g : Bool, num h g 0 = z g ∧ num h g 1 = o g ∧ num h g 2 = d g

/-- Type L: `s` empty and `4 s + 1` single X pairs, and `n` single Y pairs. -/
abbrev IsL (s : ℕ) : State (5 * s + 1) → Prop :=
  Has (fun g => cond g 0 s) (fun g => cond g (5 * s + 1) (4 * s + 1)) (fun _ => 0)

/-- Type H: `s` empty, one single and `4 s` double X pairs, `2 s` empty and `3 s + 1` single Y
pairs. -/
abbrev IsH (s : ℕ) : State (5 * s + 1) → Prop :=
  Has (fun g => cond g (2 * s) s) (fun g => cond g (3 * s + 1) 1) (fun g => cond g 0 (4 * s))

/-- Rejection indicator. -/
def rj (b : Bool) : ℕ := RefitWitness.pt (!b)

/-- Number of rejected endpoints of pair `i` in group `g`. -/
def rej {n : ℕ} (h : State n) (g : Bool) (i : Fin n) : ℕ :=
  rj (h (g, i, false)) + rj (h (g, i, true))

/-! ## Boolean tables -/

theorem rej_key : ∀ a b : Bool, rj a + rj b =
    2 * RefitWitness.pt (decide (RefitWitness.pt a + RefitWitness.pt b = 0))
      + RefitWitness.pt (decide (RefitWitness.pt a + RefitWitness.pt b = 1)) := by
  intro a b
  cases a <;> cases b <;> decide

theorem rej_sq_key : ∀ a b : Bool, (rj a + rj b) * (rj a + rj b) =
    4 * RefitWitness.pt (decide (RefitWitness.pt a + RefitWitness.pt b = 0))
      + RefitWitness.pt (decide (RefitWitness.pt a + RefitWitness.pt b = 1)) := by
  intro a b
  cases a <;> cases b <;> decide

theorem rej_prod : ∀ a b : Bool,
    2 * (rj a * rj b) + (rj a + rj b) = (rj a + rj b) * (rj a + rj b) := by
  intro a b
  cases a <;> cases b <;> decide

theorem rj_sq : ∀ a : Bool, rj a * rj a = rj a := by
  intro a
  cases a <;> decide

theorem cov_key : ∀ a b : Bool, RefitWitness.pt (a || b) + rj a * rj b = 1 := by
  intro a b
  cases a <;> cases b <;> decide

theorem xor_twice : ∀ a b : Bool, Bool.xor (Bool.xor a b) b = a := by
  intro a b
  cases a <;> cases b <;> rfl

theorem xor_ff : ∀ a : Bool, Bool.xor a false = a := by
  intro a
  cases a <;> rfl

theorem flip_eq : ∀ x y : Bool, ¬(y = x) → y = !x := by decide

/-! ## Rejection totals in one state -/

theorem rej_sum {n : ℕ} (h : State n) (g : Bool) :
    ∑ i : Fin n, rej h g i = 2 * num h g 0 + num h g 1 := by
  unfold num
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => rej_key (h (g, i, false)) (h (g, i, true)))

theorem rej_sq_sum {n : ℕ} (h : State n) (g : Bool) :
    ∑ i : Fin n, rej h g i * rej h g i = 4 * num h g 0 + num h g 1 := by
  unfold num
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => rej_sq_key (h (g, i, false)) (h (g, i, true)))

/-! ## Relabellings -/

theorem pick_yes {c : Prop} {dc : Decidable c} (h : c) {α : Type} {a b : α} :
    (if c then a else b) = a := by
  simp [h]

theorem pick_no {c : Prop} {dc : Decidable c} (h : ¬c) {α : Type} {a b : α} :
    (if c then a else b) = b := by
  simp [h]

/-- A sum supported at one index. -/
theorem spot {n : ℕ} (i : Fin n) (c : ℕ) :
    ∑ k : Fin n, (if k = i then c else 0) = c := by
  simp

/-- Transposition of two pair indices. -/
def sw {n : ℕ} (i j k : Fin n) : Fin n := if k = i then j else if k = j then i else k

theorem sw_left {n : ℕ} (i j : Fin n) : sw i j i = j := by
  unfold sw
  exact pick_yes rfl

theorem sw_other {n : ℕ} (i j k : Fin n) (h1 : ¬k = i) (h2 : ¬k = j) : sw i j k = k := by
  unfold sw
  exact Eq.trans (pick_no h1) (pick_no h2)

theorem sw_sw {n : ℕ} (i j k : Fin n) : sw i j (sw i j k) = k := by
  by_cases h1 : k = i
  · rw [h1, sw_left]
    by_cases h2 : j = i
    · exact (congrArg (fun q => sw i q q) h2).trans (sw_left i i)
    · unfold sw
      exact Eq.trans (pick_no h2) (pick_yes rfl)
  · by_cases h2 : k = j
    · have e : sw i j k = i := by
        unfold sw
        exact Eq.trans (pick_no h1) (pick_yes h2)
      rw [e, sw_left]
      exact h2.symm
    · rw [sw_other i j k h1 h2, sw_other i j k h1 h2]

def swE {n : ℕ} (i j : Fin n) : Equiv (Fin n) (Fin n) :=
  ⟨sw i j, sw i j, sw_sw i j, sw_sw i j⟩

/-- Swap pairs `I g` and `J g` in each group `g`. -/
def swapA {n : ℕ} (I J : Bool → Fin n) (a : Act n) : Act n :=
  (a.1, sw (I a.1) (J a.1) a.2.1, a.2.2)

/-- Exchange the endpoints of every pair marked by `δ`. -/
def flipA {n : ℕ} (δ : Bool → Fin n → Bool) (a : Act n) : Act n :=
  (a.1, a.2.1, Bool.xor a.2.2 (δ a.1 a.2.1))

theorem swapA_inv {n : ℕ} (I J : Bool → Fin n) (a : Act n) :
    swapA I J (swapA I J a) = a := by
  obtain ⟨p, k, b⟩ := a
  exact congrArg (fun z : Fin n => ((p, z, b) : Act n)) (sw_sw (I p) (J p) k)

theorem flipA_inv {n : ℕ} (δ : Bool → Fin n → Bool) (a : Act n) :
    flipA δ (flipA δ a) = a := by
  obtain ⟨p, k, b⟩ := a
  exact congrArg (fun z : Bool => ((p, k, z) : Act n)) (xor_twice b (δ p k))

def relabel {n : ℕ} (σ : Act n → Act n) (h : State n) : State n := fun a => h (σ a)

/-- `σ` is an involution of the actions that preserves the state class `P`. -/
abbrev Keeps {n : ℕ} (P : State n → Prop) (σ : Act n → Act n) : Prop :=
  (∀ a, σ (σ a) = a) ∧ ∀ h, P h → P (relabel σ h)

theorem relabel_twice {n : ℕ} (σ : Act n → Act n) (hσ : ∀ a, σ (σ a) = a) (h : State n) :
    relabel σ (relabel σ h) = h := by
  have e : ∀ a : Act n, relabel σ (relabel σ h) a = h a := fun a => congrArg h (hσ a)
  exact funext e

def keepEquiv {n : ℕ} {P : State n → Prop} {σ : Act n → Act n} (hs : Keeps P σ) :
    Equiv (Subtype P) (Subtype P) :=
  ⟨fun x => ⟨relabel σ x.1, hs.2 x.1 x.2⟩, fun x => ⟨relabel σ x.1, hs.2 x.1 x.2⟩,
    fun x => Subtype.ext (relabel_twice σ hs.1 x.1),
    fun x => Subtype.ext (relabel_twice σ hs.1 x.1)⟩

theorem sum_keep {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)] {σ : Act n → Act n}
    (hs : Keeps P σ) (F : State n → ℕ) :
    ∑ x : Subtype P, F (relabel σ x.1) = ∑ x : Subtype P, F x.1 :=
  Equiv.sum_comp (keepEquiv hs) (fun x => F x.1)

theorem rej_swap {n : ℕ} (I J : Bool → Fin n) (h : State n) (g : Bool) (k : Fin n) :
    rej (relabel (swapA I J) h) g k = rej h g (sw (I g) (J g) k) := rfl

theorem num_swap {n : ℕ} (I J : Bool → Fin n) (h : State n) (g : Bool) (k : ℕ) :
    num (relabel (swapA I J) h) g k = num h g k := by
  unfold num
  exact Equiv.sum_comp (swE (I g) (J g)) (fun i => RefitWitness.pt (decide (occ h g i = k)))

theorem occ_flip {n : ℕ} (δ : Bool → Fin n → Bool) (h : State n) (g : Bool) (i : Fin n) :
    occ (relabel (flipA δ) h) g i = occ h g i := by
  show RefitWitness.pt (h (g, i, Bool.xor false (δ g i)))
      + RefitWitness.pt (h (g, i, Bool.xor true (δ g i)))
    = RefitWitness.pt (h (g, i, false)) + RefitWitness.pt (h (g, i, true))
  cases δ g i
  · rfl
  · exact Nat.add_comm _ _

theorem num_flip {n : ℕ} (δ : Bool → Fin n → Bool) (h : State n) (g : Bool) (k : ℕ) :
    num (relabel (flipA δ) h) g k = num h g k := by
  unfold num
  exact Finset.sum_congr rfl (fun i _ => by rw [occ_flip])

theorem keep_swap {n : ℕ} (z o d : Bool → ℕ) (I J : Bool → Fin n) :
    Keeps (Has z o d) (swapA I J) :=
  ⟨swapA_inv I J, fun h hh g => ⟨(num_swap I J h g 0).trans (hh g).1,
    (num_swap I J h g 1).trans (hh g).2.1, (num_swap I J h g 2).trans (hh g).2.2⟩⟩

theorem keep_flip {n : ℕ} (z o d : Bool → ℕ) (δ : Bool → Fin n → Bool) :
    Keeps (Has z o d) (flipA δ) :=
  ⟨flipA_inv δ, fun h hh g => ⟨(num_flip δ h g 0).trans (hh g).1,
    (num_flip δ h g 1).trans (hh g).2.1, (num_flip δ h g 2).trans (hh g).2.2⟩⟩

/-- The class `P` is closed under swaps and flips, and every state in it has rejection total `r g`
and total squared pair rejection `q g` in group `g`. -/
abbrev Reg {n : ℕ} (P : State n → Prop) (r q : Bool → ℕ) : Prop :=
  (∀ I J : Bool → Fin n, Keeps P (swapA I J)) ∧
  (∀ δ : Bool → Fin n → Bool, Keeps P (flipA δ)) ∧
  ∀ (x : Subtype P) (g : Bool), ∑ k : Fin n, rej x.1 g k = r g ∧
    ∑ k : Fin n, rej x.1 g k * rej x.1 g k = q g

theorem regL (s : ℕ) : Reg (IsL s) (fun g => cond g (5 * s + 1) (6 * s + 1))
    (fun g => cond g (5 * s + 1) (8 * s + 1)) := by
  refine ⟨fun I J => keep_swap _ _ _ I J, fun δ => keep_flip _ _ _ δ, fun x g => ?_⟩
  have h1 := rej_sum x.1 g
  have h2 := rej_sq_sum x.1 g
  have h0 := x.2 g
  cases g
  · have a : num x.1 false 0 = s := h0.1
    have b : num x.1 false 1 = 4 * s + 1 := h0.2.1
    rw [a, b] at h1 h2
    exact ⟨h1.trans (by show 2 * s + (4 * s + 1) = 6 * s + 1; omega),
      h2.trans (by show 4 * s + (4 * s + 1) = 8 * s + 1; omega)⟩
  · have a : num x.1 true 0 = 0 := h0.1
    have b : num x.1 true 1 = 5 * s + 1 := h0.2.1
    rw [a, b] at h1 h2
    exact ⟨h1.trans (by show 2 * 0 + (5 * s + 1) = 5 * s + 1; omega),
      h2.trans (by show 4 * 0 + (5 * s + 1) = 5 * s + 1; omega)⟩

theorem regH (s : ℕ) : Reg (IsH s) (fun g => cond g (7 * s + 1) (2 * s + 1))
    (fun g => cond g (11 * s + 1) (4 * s + 1)) := by
  refine ⟨fun I J => keep_swap _ _ _ I J, fun δ => keep_flip _ _ _ δ, fun x g => ?_⟩
  have h1 := rej_sum x.1 g
  have h2 := rej_sq_sum x.1 g
  have h0 := x.2 g
  cases g
  · have a : num x.1 false 0 = s := h0.1
    have b : num x.1 false 1 = 1 := h0.2.1
    rw [a, b] at h1 h2
    exact ⟨h1.trans (by show 2 * s + 1 = 2 * s + 1; omega),
      h2.trans (by show 4 * s + 1 = 4 * s + 1; omega)⟩
  · have a : num x.1 true 0 = 2 * s := h0.1
    have b : num x.1 true 1 = 3 * s + 1 := h0.2.1
    rw [a, b] at h1 h2
    exact ⟨h1.trans (by show 2 * (2 * s) + (3 * s + 1) = 7 * s + 1; omega),
      h2.trans (by show 4 * (2 * s) + (3 * s + 1) = 11 * s + 1; omega)⟩

/-! ## Both classes are nonempty -/

theorem below (n m : ℕ) (hm : m ≤ n) :
    ∑ i : Fin n, RefitWitness.pt (decide (i.val < m)) = m := by
  have key : ∀ k : ℕ, ∑ i ∈ Finset.range k, RefitWitness.pt (decide (i < m)) = min k m := by
    intro k
    induction k with
    | zero =>
      exact (Finset.sum_range_zero _).trans (by omega)
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : k < m
      · rw [decide_eq_true hk]
        show min k m + 1 = min (k + 1) m
        omega
      · rw [decide_eq_false hk]
        show min k m + 0 = min (k + 1) m
        omega
  have hcv : ∑ i : Fin n, RefitWitness.pt (decide (i.val < m))
      = ∑ i ∈ Finset.range n, RefitWitness.pt (decide (i < m)) := by
    first
      | exact Fin.sum_univ_eq_sum_range (fun i => RefitWitness.pt (decide (i < m))) n
      | exact (Finset.sum_range (fun i => RefitWitness.pt (decide (i < m)))).symm
  exact hcv.trans ((key n).trans (by omega))

/-- Pairs below `u` are empty, pairs from `u` up to `v` are single, the others are double. -/
def mkS {n : ℕ} (u v : Bool → ℕ) : State n := fun a =>
  cond (decide (a.2.1.val < u a.1)) false (cond (decide (a.2.1.val < v a.1)) a.2.2 true)

def thr (p q : Bool) : ℕ :=
  RefitWitness.pt (cond p false (cond q false true))
    + RefitWitness.pt (cond p false (cond q true true))

theorem thr_zero : ∀ p q : Bool,
    RefitWitness.pt (decide (thr p q = 0)) = RefitWitness.pt p := by
  intro p q
  cases p <;> cases q <;> decide

theorem thr_one : ∀ p q : Bool, (p = true → q = true) →
    RefitWitness.pt (decide (thr p q = 1)) + RefitWitness.pt p = RefitWitness.pt q := by
  intro p q
  cases p <;> cases q <;> decide

theorem thr_two : ∀ p q : Bool, (p = true → q = true) →
    RefitWitness.pt (decide (thr p q = 2)) + RefitWitness.pt q = 1 := by
  intro p q
  cases p <;> cases q <;> decide

theorem mk_has {n : ℕ} (z o d : Bool → ℕ) (h : ∀ g, z g + o g + d g = n) :
    Has z o d (mkS z (fun g => z g + o g) : State n) := by
  intro g
  have hg := h g
  have b0 : ∑ i : Fin n, RefitWitness.pt (decide (i.val < z g)) = z g :=
    below n (z g) (by omega)
  have b1 : ∑ i : Fin n, RefitWitness.pt (decide (i.val < z g + o g)) = z g + o g :=
    below n (z g + o g) (by omega)
  have imp : ∀ i : Fin n, decide (i.val < z g) = true → decide (i.val < z g + o g) = true :=
    fun i hi => decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hi) (Nat.le_add_right _ _))
  have e0 : num (mkS z (fun g => z g + o g) : State n) g 0
      = ∑ i : Fin n, RefitWitness.pt (decide (i.val < z g)) := by
    unfold num
    exact Finset.sum_congr rfl
      (fun i _ => thr_zero (decide (i.val < z g)) (decide (i.val < z g + o g)))
  have e1 : num (mkS z (fun g => z g + o g) : State n) g 1
      + ∑ i : Fin n, RefitWitness.pt (decide (i.val < z g))
      = ∑ i : Fin n, RefitWitness.pt (decide (i.val < z g + o g)) := by
    unfold num
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ =>
      thr_one (decide (i.val < z g)) (decide (i.val < z g + o g)) (imp i))
  have e2 : num (mkS z (fun g => z g + o g) : State n) g 2
      + ∑ i : Fin n, RefitWitness.pt (decide (i.val < z g + o g)) = n := by
    unfold num
    rw [← Finset.sum_add_distrib]
    have t1 : ∑ i : Fin n, (RefitWitness.pt
            (decide (occ (mkS z (fun g => z g + o g) : State n) g i = 2))
            + RefitWitness.pt (decide (i.val < z g + o g)))
        = ∑ _i : Fin n, (1 : ℕ) := Finset.sum_congr rfl (fun i _ =>
          thr_two (decide (i.val < z g)) (decide (i.val < z g + o g)) (imp i))
    have t2 : (∑ _i : Fin n, (1 : ℕ)) = n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one]
    exact t1.trans t2
  rw [b0] at e0 e1
  rw [b1] at e1 e2
  exact ⟨e0, by omega, by omega⟩

theorem mk_state (n : ℕ) (z o d : Bool → ℕ) (h : ∀ g, z g + o g + d g = n) :
    Nonempty (Subtype (Has z o d : State n → Prop)) :=
  ⟨⟨mkS z (fun g => z g + o g), mk_has z o d h⟩⟩

theorem nonempty_L (s : ℕ) : Nonempty (Subtype (IsL s)) :=
  mk_state (5 * s + 1) (fun g => cond g 0 s)
    (fun g => cond g (5 * s + 1) (4 * s + 1)) (fun _ => 0) (fun g => by
      cases g
      · show s + (4 * s + 1) + 0 = 5 * s + 1
        omega
      · show 0 + (5 * s + 1) + 0 = 5 * s + 1
        omega)

theorem nonempty_H (s : ℕ) : Nonempty (Subtype (IsH s)) :=
  mk_state (5 * s + 1) (fun g => cond g (2 * s) s)
    (fun g => cond g (3 * s + 1) 1) (fun g => cond g 0 (4 * s)) (fun g => by
      cases g
      · show s + 1 + 4 * s = 5 * s + 1
        omega
      · show 2 * s + (3 * s + 1) + 0 = 5 * s + 1
        omega)

/-! ## Double counting over pairs -/

theorem const_sum {n : ℕ} (S : Fin n → ℕ) (i : Fin n) (hS : ∀ j, S j = S i) :
    ∑ k : Fin n, S k = n * S i := by
  have t1 : ∑ k : Fin n, S k = ∑ _k : Fin n, S i := Finset.sum_congr rfl (fun k _ => hS k)
  have t2 : ∑ _k : Fin n, S i = n * S i := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact t1.trans t2

theorem split_sum {n : ℕ} (S : Fin n → ℕ) (i j : Fin n) (hS : ∀ k, ¬k = i → S k = S j) :
    ∑ k : Fin n, S k + S j = S i + n * S j := by
  have h1 : ∑ k : Fin n, (S k + (if k = i then S j else 0))
      = ∑ k : Fin n, (S j + (if k = i then S i else 0)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k = i
    · rw [pick_yes hk, pick_yes hk, hk]
      omega
    · rw [pick_no hk, pick_no hk, hS k hk]
  simp only [Finset.sum_add_distrib, spot,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

theorem pair_count {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)]
    (hS : ∀ I J : Bool → Fin n, Keeps P (swapA I J)) (f : ℕ → ℕ) (g : Bool) (r : ℕ)
    (hr : ∀ x : Subtype P, ∑ k : Fin n, f (rej x.1 g k) = r) (i : Fin n) :
    n * ∑ x : Subtype P, f (rej x.1 g i) = Fintype.card (Subtype P) * r := by
  have h1 : ∀ j : Fin n,
      ∑ x : Subtype P, f (rej x.1 g j) = ∑ x : Subtype P, f (rej x.1 g i) := by
    intro j
    have t1 : ∑ x : Subtype P, f (rej x.1 g j)
        = ∑ x : Subtype P, f (rej (relabel (swapA (fun _ => i) (fun _ => j)) x.1) g i) :=
      Finset.sum_congr rfl (fun x _ => congrArg f
        (((rej_swap (fun _ => i) (fun _ => j) x.1 g i).trans
          (congrArg (rej x.1 g) (sw_left i j))).symm))
    have t2 : ∑ x : Subtype P, f (rej (relabel (swapA (fun _ => i) (fun _ => j)) x.1) g i)
        = ∑ x : Subtype P, f (rej x.1 g i) :=
      sum_keep (hS (fun _ => i) (fun _ => j)) (fun h => f (rej h g i))
    exact t1.trans t2
  have t1 : n * ∑ x : Subtype P, f (rej x.1 g i)
      = ∑ k : Fin n, ∑ x : Subtype P, f (rej x.1 g k) :=
    (const_sum (fun k => ∑ x : Subtype P, f (rej x.1 g k)) i h1).symm
  have t2 : ∑ k : Fin n, ∑ x : Subtype P, f (rej x.1 g k)
      = ∑ x : Subtype P, ∑ k : Fin n, f (rej x.1 g k) := Finset.sum_comm
  have t3 : ∑ x : Subtype P, ∑ k : Fin n, f (rej x.1 g k) = ∑ _x : Subtype P, r :=
    Finset.sum_congr rfl (fun x _ => hr x)
  have t4 : ∑ _x : Subtype P, r = Fintype.card (Subtype P) * r := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact t1.trans (t2.trans (t3.trans t4))

theorem prod_swap {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)]
    (hS : ∀ I J : Bool → Fin n, Keeps P (swapA I J)) (I J : Bool → Fin n) (g g' : Bool)
    (i j i' j' : Fin n) (h1 : sw (I g) (J g) i = i') (h2 : sw (I g') (J g') j = j') :
    ∑ x : Subtype P, rej x.1 g i' * rej x.1 g' j'
      = ∑ x : Subtype P, rej x.1 g i * rej x.1 g' j := by
  have t1 : ∑ x : Subtype P, rej x.1 g i' * rej x.1 g' j'
      = ∑ x : Subtype P, rej (relabel (swapA I J) x.1) g i
          * rej (relabel (swapA I J) x.1) g' j :=
    Finset.sum_congr rfl (fun x _ => by
      rw [rej_swap I J x.1 g i, rej_swap I J x.1 g' j, h1, h2])
  have t2 : ∑ x : Subtype P, rej (relabel (swapA I J) x.1) g i
          * rej (relabel (swapA I J) x.1) g' j
      = ∑ x : Subtype P, rej x.1 g i * rej x.1 g' j :=
    sum_keep (hS I J) (fun h => rej h g i * rej h g' j)
  exact t1.trans t2

theorem prod_sum {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)] (g g' : Bool) (r : ℕ)
    (hr : ∀ x : Subtype P, ∑ k : Fin n, rej x.1 g' k = r) (i : Fin n) :
    ∑ k : Fin n, ∑ x : Subtype P, rej x.1 g i * rej x.1 g' k
      = r * ∑ x : Subtype P, rej x.1 g i := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.mul_sum, hr x]
  exact Nat.mul_comm _ _

theorem same_count {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)]
    (hS : ∀ I J : Bool → Fin n, Keeps P (swapA I J)) (g : Bool) (r : ℕ)
    (hr : ∀ x : Subtype P, ∑ k : Fin n, rej x.1 g k = r) (i j : Fin n) (hij : ¬j = i) :
    ∑ x : Subtype P, rej x.1 g i * rej x.1 g i
        + n * ∑ x : Subtype P, rej x.1 g i * rej x.1 g j
      = ∑ x : Subtype P, rej x.1 g i * rej x.1 g j
        + r * ∑ x : Subtype P, rej x.1 g i := by
  have h : ∑ k : Fin n, ∑ x : Subtype P, rej x.1 g i * rej x.1 g k
        + ∑ x : Subtype P, rej x.1 g i * rej x.1 g j
      = ∑ x : Subtype P, rej x.1 g i * rej x.1 g i
        + n * ∑ x : Subtype P, rej x.1 g i * rej x.1 g j :=
    split_sum (fun k => ∑ x : Subtype P, rej x.1 g i * rej x.1 g k) i j (fun k hk =>
      prod_swap hS (fun _ => j) (fun _ => k) g g i j i k
        (sw_other j k i (fun e => hij e.symm) (fun e => hk e.symm)) (sw_left j k))
  have hT := prod_sum g g r hr i
  omega

theorem cross_count {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)]
    (hS : ∀ I J : Bool → Fin n, Keeps P (swapA I J)) (r : ℕ)
    (hr : ∀ x : Subtype P, ∑ k : Fin n, rej x.1 true k = r) (i j : Fin n) :
    n * ∑ x : Subtype P, rej x.1 false i * rej x.1 true j
      = r * ∑ x : Subtype P, rej x.1 false i := by
  have h : ∑ k : Fin n, ∑ x : Subtype P, rej x.1 false i * rej x.1 true k
      = n * ∑ x : Subtype P, rej x.1 false i * rej x.1 true j :=
    const_sum (fun k => ∑ x : Subtype P, rej x.1 false i * rej x.1 true k) j (fun k =>
      prod_swap hS (fun q => cond q j i) (fun q => cond q k i) false true i j i k
        (sw_left i i) (sw_left j k))
  exact h.symm.trans (prod_sum false true r hr i)

/-! ## Endpoint flips -/

/-- Marks the single pair `i` of group `g`. -/
def fl {n : ℕ} (g : Bool) (i : Fin n) (p : Bool) (k : Fin n) : Bool :=
  decide ((p, k) = (g, i))

theorem fl_hit {n : ℕ} (h : State n) (g : Bool) (i : Fin n) :
    relabel (flipA (fl g i)) h (g, i, false) = h (g, i, true) := by
  have e : decide ((g, i) = (g, i)) = true := decide_eq_true rfl
  exact congrArg (fun z => h (g, i, Bool.xor false z)) e

theorem fl_miss {n : ℕ} (h : State n) (g : Bool) (i : Fin n) (g' : Bool) (j : Fin n)
    (hne : (g', j) ≠ (g, i)) (c : Bool) :
    relabel (flipA (fl g i)) h (g', j, c) = h (g', j, c) := by
  have e : decide ((g', j) = (g, i)) = false := decide_eq_false hne
  exact (congrArg (fun z => h (g', j, Bool.xor c z)) e).trans
    (congrArg (fun z => h (g', j, z)) (xor_ff c))

theorem rej_miss {n : ℕ} (h : State n) (g : Bool) (i : Fin n) (g' : Bool) (j : Fin n)
    (hne : (g', j) ≠ (g, i)) : rej (relabel (flipA (fl g i)) h) g' j = rej h g' j := by
  unfold rej
  rw [fl_miss h g i g' j hne false, fl_miss h g i g' j hne true]

theorem end_half {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)]
    {δ : Bool → Fin n → Bool} (hs : Keeps P (flipA δ)) (T : State n → Bool → ℕ)
    (hT : ∀ h, T h true = T (relabel (flipA δ) h) false) (b : Bool) :
    2 * ∑ x : Subtype P, T x.1 b = ∑ x : Subtype P, (T x.1 false + T x.1 true) := by
  have h1 : ∑ x : Subtype P, T x.1 true = ∑ x : Subtype P, T x.1 false := by
    have t1 : ∑ x : Subtype P, T x.1 true
        = ∑ x : Subtype P, T (relabel (flipA δ) x.1) false :=
      Finset.sum_congr rfl (fun x _ => hT x.1)
    have t2 : ∑ x : Subtype P, T (relabel (flipA δ) x.1) false
        = ∑ x : Subtype P, T x.1 false := sum_keep hs (fun h => T h false)
    exact t1.trans t2
  rw [Finset.sum_add_distrib]
  cases b
  · omega
  · omega

theorem single_half {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)]
    (hF : ∀ δ : Bool → Fin n → Bool, Keeps P (flipA δ)) (g : Bool) (i : Fin n) (b : Bool) :
    2 * ∑ x : Subtype P, rj (x.1 (g, i, b)) = ∑ x : Subtype P, rej x.1 g i :=
  end_half (hF (fl g i)) (fun h q => rj (h (g, i, q)))
    (fun h => (congrArg rj (fl_hit h g i)).symm) b

theorem cross_half {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)]
    (hF : ∀ δ : Bool → Fin n → Bool, Keeps P (flipA δ)) (g g' : Bool) (i j : Fin n)
    (hne : (g', j) ≠ (g, i)) (b c : Bool) :
    4 * ∑ x : Subtype P, rj (x.1 (g, i, b)) * rj (x.1 (g', j, c))
      = ∑ x : Subtype P, rej x.1 g i * rej x.1 g' j := by
  have h1 : 2 * ∑ x : Subtype P, rj (x.1 (g, i, b)) * rj (x.1 (g', j, c))
      = ∑ x : Subtype P, (rj (x.1 (g, i, false)) * rj (x.1 (g', j, c))
          + rj (x.1 (g, i, true)) * rj (x.1 (g', j, c))) :=
    end_half (hF (fl g i)) (fun h q => rj (h (g, i, q)) * rj (h (g', j, c)))
      (fun h => by
        show rj (h (g, i, true)) * rj (h (g', j, c))
          = rj (relabel (flipA (fl g i)) h (g, i, false))
            * rj (relabel (flipA (fl g i)) h (g', j, c))
        rw [fl_hit h g i, fl_miss h g i g' j hne c]) b
  have h2 : 2 * ∑ x : Subtype P, rej x.1 g i * rj (x.1 (g', j, c))
      = ∑ x : Subtype P, (rej x.1 g i * rj (x.1 (g', j, false))
          + rej x.1 g i * rj (x.1 (g', j, true))) :=
    end_half (hF (fl g' j)) (fun h q => rej h g i * rj (h (g', j, q)))
      (fun h => by
        show rej h g i * rj (h (g', j, true))
          = rej (relabel (flipA (fl g' j)) h) g i
            * rj (relabel (flipA (fl g' j)) h (g', j, false))
        rw [fl_hit h g' j, rej_miss h g' j g i (Ne.symm hne)]) c
  have e1 : ∑ x : Subtype P, (rj (x.1 (g, i, false)) * rj (x.1 (g', j, c))
          + rj (x.1 (g, i, true)) * rj (x.1 (g', j, c)))
      = ∑ x : Subtype P, rej x.1 g i * rj (x.1 (g', j, c)) :=
    Finset.sum_congr rfl (fun x _ => (Nat.add_mul _ _ _).symm)
  have e2 : ∑ x : Subtype P, (rej x.1 g i * rj (x.1 (g', j, false))
          + rej x.1 g i * rj (x.1 (g', j, true)))
      = ∑ x : Subtype P, rej x.1 g i * rej x.1 g' j :=
    Finset.sum_congr rfl (fun x _ => (Nat.mul_add _ _ _).symm)
  omega

/-! ## Elementary product identities -/

theorem nat_scale (a b c d s : ℕ) (h : a * b * c = d) :
    a * (b * s) * (c * s) = d * (s * s) := by
  rw [← h, ← Nat.mul_assoc a b s, Nat.mul_assoc (a * b) s (c * s), Nat.mul_left_comm s c s,
    ← Nat.mul_assoc (a * b) c (s * s)]

theorem nat_scale_cross (a n c d s : ℕ) (h : a * c = d) :
    a * n * (c * s) = d * (s * n) := by
  rw [← h, Nat.mul_assoc a n (c * s), Nat.mul_left_comm n c s, Nat.mul_comm n s,
    ← Nat.mul_assoc a c (s * n)]

/-- Squares of the four rejection totals, split into the pair-square total and the ordered
cross-pair count. -/
theorem square_split (s : ℕ) :
    (6 * s + 1) * (6 * s + 1) = (8 * s + 1) + (36 * (s * s) + 4 * s) ∧
    (2 * s + 1) * (2 * s + 1) = (4 * s + 1) + 4 * (s * s) ∧
    (5 * s + 1) * (5 * s + 1) = (5 * s + 1) + (25 * (s * s) + 5 * s) ∧
    (7 * s + 1) * (7 * s + 1) = (11 * s + 1) + (49 * (s * s) + 3 * s) :=
  ⟨(RefitOnlyPrice.affine_mul_affine 6 1 6 1 s).trans (by omega),
    (RefitOnlyPrice.affine_mul_affine 2 1 2 1 s).trans (by omega),
    (RefitOnlyPrice.affine_mul_affine 5 1 5 1 s).trans (by omega),
    (RefitOnlyPrice.affine_mul_affine 7 1 7 1 s).trans (by omega)⟩

theorem real_sum (u n a b : ℝ) : u * (n * (a + b)) = u * n * a + u * n * b := by
  rw [mul_add n a b, mul_add u (n * a) (n * b), mul_assoc u n a, mul_assoc u n b]

theorem real_wsum (u n a b : ℝ) :
    u * (n * (5 * a + b)) = 5 * (u * n * a) + u * n * b := by
  rw [real_sum u n (5 * a) b, mul_left_comm (u * n) 5 a]

theorem real_three (a b : ℝ) : a * (3 + b) = 3 * a + b * a := by
  rw [mul_add a 3 b, mul_comm a 3, mul_comm a b]

/-! ## Natural-number eliminations -/

theorem arith_pair (n M A B N r w : ℕ) (h1 : 2 * M + A = B) (h2 : n * A = N * r)
    (h3 : n * B = N * (r + 2 * w)) : n * M = N * w := by
  have e1 : n * (2 * M + A) = 2 * (n * M) + n * A := by
    rw [Nat.mul_add n (2 * M) A, Nat.mul_left_comm n 2 M]
  have e2 : N * (r + 2 * w) = N * r + 2 * (N * w) := by
    rw [Nat.mul_add N r (2 * w), Nat.mul_left_comm N 2 w]
  rw [h1] at e1
  omega

theorem arith_same (m M A B K N r q c : ℕ) (h1 : B + (m + 1) * K = K + r * A)
    (h2 : (m + 1) * A = N * r) (h3 : (m + 1) * B = N * q) (h4 : 4 * M = K)
    (h5 : r * r = q + c) : 4 * m * (m + 1) * M = N * c := by
  have t : (m + 1) * K = m * K + K := by
    rw [Nat.add_mul m 1 K, Nat.one_mul K]
  have e0 : B + m * K = r * A := by omega
  have e1 : (m + 1) * (B + m * K) = (m + 1) * (r * A) := by rw [e0]
  have e2 : (m + 1) * (B + m * K) = (m + 1) * B + (m + 1) * m * K := by
    rw [Nat.mul_add (m + 1) B (m * K), ← Nat.mul_assoc (m + 1) m K]
  have e3 : (m + 1) * (r * A) = r * ((m + 1) * A) := Nat.mul_left_comm (m + 1) r A
  have e4 : r * (N * r) = N * (r * r) := Nat.mul_left_comm r N r
  have e5 : N * (q + c) = N * q + N * c := Nat.mul_add N q c
  have e6 : 4 * m * (m + 1) * M = (m + 1) * m * (4 * M) := by
    rw [Nat.mul_assoc 4 m (m + 1), Nat.mul_comm m (m + 1),
      Nat.mul_assoc 4 ((m + 1) * m) M, Nat.mul_left_comm ((m + 1) * m) 4 M]
  rw [h2, e4, h5, e5] at e3
  have e7 : (m + 1) * m * K = N * c := by omega
  rw [e6, h4]
  exact e7

theorem arith_cross (n M A K N rX rY : ℕ) (h1 : n * K = rY * A) (h2 : n * A = N * rX)
    (h4 : 4 * M = K) : 4 * n * n * M = N * (rX * rY) := by
  have t1 : 4 * n * n * M = n * (n * (4 * M)) := by
    rw [Nat.mul_assoc (4 * n) n M, Nat.mul_assoc 4 n (n * M), Nat.mul_left_comm n 4 M,
      Nat.mul_left_comm n 4 (n * M)]
  have t2 : n * (n * (4 * M)) = n * (rY * A) := by rw [h4, h1]
  have t3 : n * (rY * A) = rY * (n * A) := Nat.mul_left_comm n rY A
  have t4 : rY * (n * A) = N * (rX * rY) := by
    rw [h2, Nat.mul_left_comm rY N rX, Nat.mul_comm rY rX]
  exact t1.trans (t2.trans (t3.trans t4))

/-! ## Casts from natural numbers to reals -/

theorem cast_add_eq (a b c : ℕ) (h : a + b = c) : (a : ℝ) + (b : ℝ) = (c : ℝ) := by
  have h1 : ((a + b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := Nat.cast_add a b
  rw [← h1, h]

theorem cast_mul_eq (a b c d : ℕ) (h : a * b = c * d) :
    (a : ℝ) * (b : ℝ) = (c : ℝ) * (d : ℝ) := by
  have h1 : ((a * b : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := Nat.cast_mul a b
  have h2 : ((c * d : ℕ) : ℝ) = (c : ℝ) * (d : ℝ) := Nat.cast_mul c d
  rw [← h1, ← h2, h]

theorem cast_lt_eq (a b : ℕ) (x y : ℝ) (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) (h : a < b) :
    x < y := by
  rw [← hx, ← hy]
  exact Nat.cast_lt.mpr h

theorem cast_eq_eq (a b : ℕ) (x y : ℝ) (hx : (a : ℝ) = x) (hy : (b : ℝ) = y) (h : a = b) :
    x = y := by
  rw [← hx, ← hy, h]

theorem cast_unit (u s : ℕ) :
    ((u * (5 * s + 1) : ℕ) : ℝ) = (u : ℝ) * (5 * (s : ℝ) + 1) := by norm_num

theorem cast_two_n (s : ℕ) :
    ((2 * (5 * s + 1) : ℕ) : ℝ) = 2 * (5 * (s : ℝ) + 1) := by norm_num

theorem n_pos (s : ℕ) : (0 : ℝ) < 5 * (s : ℝ) + 1 := by
  have h : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  linarith

/-! ## Probabilities under the uniform law on a class -/

/-- Probability that both listed actions are rejected. -/
noncomputable def miss {n : ℕ} (P : State n → Prop) [Fintype (Subtype P)] (a b : Act n) : ℝ :=
  ((∑ x : Subtype P, rj (x.1 a) * rj (x.1 b) : ℕ) : ℝ) / (Fintype.card (Subtype P) : ℝ)

/-- Probability that the list of the two actions contains an acceptable one. -/
noncomputable def cover {n : ℕ} (P : State n → Prop) [Fintype (Subtype P)] (a b : Act n) : ℝ :=
  ((∑ x : Subtype P, RefitWitness.pt (x.1 a || x.1 b) : ℕ) : ℝ)
    / (Fintype.card (Subtype P) : ℝ)

theorem miss_comm {n : ℕ} (P : State n → Prop) [Fintype (Subtype P)] (a b : Act n) :
    miss P a b = miss P b a := by
  have h : ∑ x : Subtype P, rj (x.1 a) * rj (x.1 b)
      = ∑ x : Subtype P, rj (x.1 b) * rj (x.1 a) :=
    Finset.sum_congr rfl (fun x _ => Nat.mul_comm _ _)
  unfold miss
  rw [h]

theorem cover_eq {n : ℕ} (P : State n → Prop) [Fintype (Subtype P)] [Nonempty (Subtype P)]
    (a b : Act n) : cover P a b = 1 - miss P a b := by
  have hN : (Fintype.card (Subtype P) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : ∑ x : Subtype P, RefitWitness.pt (x.1 a || x.1 b)
      + ∑ x : Subtype P, rj (x.1 a) * rj (x.1 b) = Fintype.card (Subtype P) := by
    rw [← Finset.sum_add_distrib]
    have t1 : ∑ x : Subtype P, (RefitWitness.pt (x.1 a || x.1 b) + rj (x.1 a) * rj (x.1 b))
        = ∑ _x : Subtype P, (1 : ℕ) :=
      Finset.sum_congr rfl (fun x _ => cov_key (x.1 a) (x.1 b))
    have t2 : (∑ _x : Subtype P, (1 : ℕ)) = Fintype.card (Subtype P) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one]
    exact t1.trans t2
  have h' : ((∑ x : Subtype P, RefitWitness.pt (x.1 a || x.1 b) : ℕ) : ℝ)
      + ((∑ x : Subtype P, rj (x.1 a) * rj (x.1 b) : ℕ) : ℝ)
      = (Fintype.card (Subtype P) : ℝ) :=
    cast_add_eq _ _ _ h
  unfold cover miss
  rw [eq_sub_iff_add_eq, ← add_div, h', div_self hN]

theorem to_prob {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)] [Nonempty (Subtype P)]
    (a b : Act n) (c r : ℕ)
    (h : c * ∑ x : Subtype P, rj (x.1 a) * rj (x.1 b) = Fintype.card (Subtype P) * r) :
    (c : ℝ) * miss P a b = (r : ℝ) := by
  have hN : (Fintype.card (Subtype P) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h' : (c : ℝ) * ((∑ x : Subtype P, rj (x.1 a) * rj (x.1 b) : ℕ) : ℝ)
      = (Fintype.card (Subtype P) : ℝ) * (r : ℝ) :=
    cast_mul_eq _ _ _ _ h
  unfold miss
  rw [← mul_div_assoc, h', div_eq_iff hN]
  exact mul_comm _ _

theorem count_one {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)] {r q : Bool → ℕ}
    (hG : Reg P r q) (g : Bool) (i : Fin n) :
    n * ∑ x : Subtype P, rej x.1 g i = Fintype.card (Subtype P) * r g :=
  pair_count hG.1 (fun m => m) g (r g) (fun x => (hG.2.2 x g).1) i

theorem count_sq {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)] {r q : Bool → ℕ}
    (hG : Reg P r q) (g : Bool) (i : Fin n) :
    n * ∑ x : Subtype P, rej x.1 g i * rej x.1 g i = Fintype.card (Subtype P) * q g :=
  pair_count hG.1 (fun m => m * m) g (q g) (fun x => (hG.2.2 x g).2) i

/-- One action. -/
theorem miss_single {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)] [Nonempty (Subtype P)]
    {r q : Bool → ℕ} (hG : Reg P r q) (g : Bool) (i : Fin n) (b : Bool) :
    ((2 * n : ℕ) : ℝ) * miss P (g, i, b) (g, i, b) = ((r g : ℕ) : ℝ) := by
  refine to_prob (g, i, b) (g, i, b) (2 * n) (r g) ?_
  have h1 := single_half hG.2.1 g i b
  have h2 := count_one hG g i
  have h3 : ∑ x : Subtype P, rj (x.1 (g, i, b)) * rj (x.1 (g, i, b))
      = ∑ x : Subtype P, rj (x.1 (g, i, b)) :=
    Finset.sum_congr rfl (fun x _ => rj_sq _)
  rw [h3, ← h2, ← h1]
  exact (Nat.mul_assoc 2 n _).trans (Nat.mul_left_comm 2 n _)

/-- The two endpoints of one designated pair. -/
theorem miss_pair {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)] [Nonempty (Subtype P)]
    {r q : Bool → ℕ} (hG : Reg P r q) (w : ℕ) (g : Bool) (hw : q g = r g + 2 * w)
    (i : Fin n) : (n : ℝ) * miss P (g, i, false) (g, i, true) = (w : ℝ) := by
  refine to_prob (g, i, false) (g, i, true) n w ?_
  have h2 := count_one hG g i
  have h3 := count_sq hG g i
  have h1 : 2 * ∑ x : Subtype P, rj (x.1 (g, i, false)) * rj (x.1 (g, i, true))
      + ∑ x : Subtype P, rej x.1 g i = ∑ x : Subtype P, rej x.1 g i * rej x.1 g i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl
      (fun x _ => rej_prod (x.1 (g, i, false)) (x.1 (g, i, true)))
  rw [hw] at h3
  exact arith_pair _ _ _ _ _ _ _ h1 h2 h3

theorem miss_desig {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)] [Nonempty (Subtype P)]
    {r q : Bool → ℕ} (hG : Reg P r q) (w : ℕ) (g : Bool) (hw : q g = r g + 2 * w)
    (i : Fin n) (x : Bool) : (n : ℝ) * miss P (g, i, x) (g, i, !x) = (w : ℝ) := by
  cases x
  · exact miss_pair hG w g hw i
  · rw [miss_comm P]
    exact miss_pair hG w g hw i

/-- Two actions from different designated pairs of the same group. -/
theorem miss_same {m : ℕ} {P : State (m + 1) → Prop} [Fintype (Subtype P)]
    [Nonempty (Subtype P)] {r q : Bool → ℕ} (hG : Reg P r q) (g : Bool) (c : ℕ)
    (hc : r g * r g = q g + c) (i j : Fin (m + 1)) (hij : ¬j = i) (b b' : Bool) :
    ((4 * m * (m + 1) : ℕ) : ℝ) * miss P (g, i, b) (g, j, b') = (c : ℝ) := by
  refine to_prob (g, i, b) (g, j, b') (4 * m * (m + 1)) c ?_
  have hne : (g, j) ≠ (g, i) := fun e => hij (congrArg Prod.snd e)
  exact arith_same m _ _ _ _ _ (r g) (q g) c
    (same_count hG.1 g (r g) (fun x => (hG.2.2 x g).1) i j hij)
    (count_one hG g i) (count_sq hG g i) (cross_half hG.2.1 g g i j hne b b') hc

/-- One X action and one Y action. -/
theorem miss_cross {n : ℕ} {P : State n → Prop} [Fintype (Subtype P)] [Nonempty (Subtype P)]
    {r q : Bool → ℕ} (hG : Reg P r q) (i j : Fin n) (b b' : Bool) :
    ((4 * n * n : ℕ) : ℝ) * miss P (false, i, b) (true, j, b')
      = ((r false * r true : ℕ) : ℝ) := by
  refine to_prob (false, i, b) (true, j, b') (4 * n * n) (r false * r true) ?_
  have hne : (true, j) ≠ (false, i) := by
    intro e
    have e' : (true : Bool) = false := congrArg Prod.fst e
    exact absurd e' (by decide)
  exact arith_cross n _ _ _ _ (r false) (r true)
    (cross_count hG.1 (r true) (fun x => (hG.2.2 x true).1) i j)
    (count_one hG false i) (cross_half hG.2.1 false true i j hne b b')

/-! ## Strict list bounds for the family -/

theorem strict_nat (s u cL cH : ℕ) (mL mH : ℝ)
    (hL : ((u * (5 * s + 1) : ℕ) : ℝ) * mL = (cL : ℝ))
    (hH : ((u * (5 * s + 1) : ℕ) : ℝ) * mH = (cH : ℝ))
    (h1 : u * (2 * s) < cL + cH) (h2 : u * (6 * s) < 5 * cL + cH) :
    2 * (s : ℝ) < (5 * (s : ℝ) + 1) * (mL + mH) ∧
      6 * (s : ℝ) < (5 * (s : ℝ) + 1) * (5 * mL + mH) := by
  have hu : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  have g1 : (u : ℝ) * (2 * (s : ℝ)) < (cL : ℝ) + (cH : ℝ) :=
    cast_lt_eq (u * (2 * s)) (cL + cH) _ _ (by norm_num) (by norm_num) h1
  have g2 : (u : ℝ) * (6 * (s : ℝ)) < 5 * (cL : ℝ) + (cH : ℝ) :=
    cast_lt_eq (u * (6 * s)) (5 * cL + cH) _ _ (by norm_num) (by norm_num) h2
  rw [cast_unit u s] at hL hH
  refine ⟨?_, ?_⟩
  · refine not_le.mp (fun hc => ?_)
    have h3 := mul_le_mul_of_nonneg_left hc hu
    have k : (u : ℝ) * ((5 * (s : ℝ) + 1) * (mL + mH)) = (cL : ℝ) + (cH : ℝ) := by
      rw [← hL, ← hH]
      exact real_sum _ _ _ _
    rw [k] at h3
    exact absurd g1 (not_lt.mpr h3)
  · refine not_le.mp (fun hc => ?_)
    have h3 := mul_le_mul_of_nonneg_left hc hu
    have k : (u : ℝ) * ((5 * (s : ℝ) + 1) * (5 * mL + mH)) = 5 * (cL : ℝ) + (cH : ℝ) := by
      rw [← hL, ← hH]
      exact real_wsum _ _ _ _
    rw [k] at h3
    exact absurd g2 (not_lt.mpr h3)

theorem same_num (s : ℕ) (hs : 1 ≤ s) :
    4 * (5 * s) * (2 * s) < (36 * (s * s) + 4 * s) + 4 * (s * s) ∧
    4 * (5 * s) * (6 * s) < 5 * (36 * (s * s) + 4 * s) + 4 * (s * s) ∧
    4 * (5 * s) * (2 * s) < (25 * (s * s) + 5 * s) + (49 * (s * s) + 3 * s) ∧
    4 * (5 * s) * (6 * s) < 5 * (25 * (s * s) + 5 * s) + (49 * (s * s) + 3 * s) := by
  have e1 : 4 * (5 * s) * (2 * s) = 40 * (s * s) := nat_scale 4 5 2 40 s rfl
  have e2 : 4 * (5 * s) * (6 * s) = 120 * (s * s) := nat_scale 4 5 6 120 s rfl
  have key : ∀ X : ℕ,
      40 * X < (36 * X + 4 * s) + 4 * X ∧
      120 * X < 5 * (36 * X + 4 * s) + 4 * X ∧
      40 * X < (25 * X + 5 * s) + (49 * X + 3 * s) ∧
      120 * X < 5 * (25 * X + 5 * s) + (49 * X + 3 * s) :=
    fun X => ⟨by omega, by omega, by omega, by omega⟩
  rw [e1, e2]
  exact key (s * s)

/-- Lists inside one group, other than the two endpoints of one pair. -/
theorem strict_same (s : ℕ) (hs : 1 ≤ s) (g : Bool) (i j : Fin (5 * s + 1)) (x y : Bool)
    (hab : j = i → y = (!x) → False) :
    2 * (s : ℝ) < (5 * (s : ℝ) + 1)
        * (miss (IsL s) (g, i, x) (g, j, y) + miss (IsH s) (g, i, x) (g, j, y)) ∧
      6 * (s : ℝ) < (5 * (s : ℝ) + 1)
        * (5 * miss (IsL s) (g, i, x) (g, j, y) + miss (IsH s) (g, i, x) (g, j, y)) := by
  have hL0 : Nonempty (Subtype (IsL s)) := nonempty_L s
  have hH0 : Nonempty (Subtype (IsH s)) := nonempty_H s
  have hn := same_num s hs
  by_cases hij : j = i
  · have hy : y = x := by
      by_cases hne : y = x
      · exact hne
      · exact False.elim (hab hij (flip_eq x y hne))
    rw [hij, hy]
    cases g
    · exact strict_nat s 2 (6 * s + 1) (2 * s + 1) _ _ (miss_single (regL s) false i x)
        (miss_single (regH s) false i x) (by omega) (by omega)
    · exact strict_nat s 2 (5 * s + 1) (7 * s + 1) _ _ (miss_single (regL s) true i x)
        (miss_single (regH s) true i x) (by omega) (by omega)
  · cases g
    · exact strict_nat s (4 * (5 * s)) (36 * (s * s) + 4 * s) (4 * (s * s)) _ _
        (miss_same (regL s) false (36 * (s * s) + 4 * s) (by
          show (6 * s + 1) * (6 * s + 1) = (8 * s + 1) + (36 * (s * s) + 4 * s)
          exact (square_split s).1) i j hij x y)
        (miss_same (regH s) false (4 * (s * s)) (by
          show (2 * s + 1) * (2 * s + 1) = (4 * s + 1) + 4 * (s * s)
          exact (square_split s).2.1) i j hij x y) hn.1 hn.2.1
    · exact strict_nat s (4 * (5 * s)) (25 * (s * s) + 5 * s) (49 * (s * s) + 3 * s) _ _
        (miss_same (regL s) true (25 * (s * s) + 5 * s) (by
          show (5 * s + 1) * (5 * s + 1) = (5 * s + 1) + (25 * (s * s) + 5 * s)
          exact (square_split s).2.2.1) i j hij x y)
        (miss_same (regH s) true (49 * (s * s) + 3 * s) (by
          show (7 * s + 1) * (7 * s + 1) = (11 * s + 1) + (49 * (s * s) + 3 * s)
          exact (square_split s).2.2.2) i j hij x y) hn.2.2.1 hn.2.2.2

/-- Lists with one X action and one Y action. -/
theorem strict_cross (s : ℕ) (i j : Fin (5 * s + 1)) (x y : Bool) :
    2 * (s : ℝ) < (5 * (s : ℝ) + 1)
        * (miss (IsL s) (false, i, x) (true, j, y) + miss (IsH s) (false, i, x) (true, j, y)) ∧
      6 * (s : ℝ) < (5 * (s : ℝ) + 1)
        * (5 * miss (IsL s) (false, i, x) (true, j, y)
          + miss (IsH s) (false, i, x) (true, j, y)) := by
  have hL0 : Nonempty (Subtype (IsL s)) := nonempty_L s
  have hH0 : Nonempty (Subtype (IsH s)) := nonempty_H s
  have h := RefitOnlyPrice.fam_XY s
  have e1 : 4 * (5 * s + 1) * (2 * s) = 8 * (s * (5 * s + 1)) :=
    nat_scale_cross 4 (5 * s + 1) 2 8 s rfl
  have e2 : 4 * (5 * s + 1) * (6 * s) = 24 * (s * (5 * s + 1)) :=
    nat_scale_cross 4 (5 * s + 1) 6 24 s rfl
  exact strict_nat s (4 * (5 * s + 1)) ((6 * s + 1) * (5 * s + 1))
    ((2 * s + 1) * (7 * s + 1)) _ _ (miss_cross (regL s) i j x y)
    (miss_cross (regH s) i j x y) (by rw [e1]; exact h.1) (by rw [e2]; exact h.2)

/-- Every list other than the two endpoints of one designated pair misses strictly more than `e`
on average, under both adversarial priors. -/
theorem list_strict (s : ℕ) (hs : 1 ≤ s) (a b : Act (5 * s + 1))
    (hab : ∀ (g : Bool) (i : Fin (5 * s + 1)) (x : Bool), a = (g, i, x) → b ≠ (g, i, !x)) :
    2 * (s : ℝ) < (5 * (s : ℝ) + 1) * (miss (IsL s) a b + miss (IsH s) a b) ∧
      6 * (s : ℝ) < (5 * (s : ℝ) + 1) * (5 * miss (IsL s) a b + miss (IsH s) a b) := by
  obtain ⟨g, i, x⟩ := a
  obtain ⟨g', j, y⟩ := b
  cases g
  · cases g'
    · exact strict_same s hs false i j x y
        (fun e1 e2 => hab false i x rfl (by rw [e1, e2]))
    · exact strict_cross s i j x y
  · cases g'
    · rw [miss_comm (IsL s) (true, i, x) (false, j, y),
        miss_comm (IsH s) (true, i, x) (false, j, y)]
      exact strict_cross s j i y x
    · exact strict_same s hs true i j x y
        (fun e1 e2 => hab true i x rfl (by rw [e1, e2]))

/-! ## The uniform coverage theorems -/

theorem frac_lt (n t v k : ℝ) (hn : 0 < n) (h : k * t < n * v) : k * (t / n) < v := by
  have hne : n ≠ 0 := hn.ne'
  have d : t / n * n = t := (eq_div_iff hne).mp rfl
  have e : n * (k * (t / n)) = k * t := by
    have t1 : n * (k * (t / n)) = k * (t / n * n) := by
      rw [mul_left_comm n k (t / n), mul_comm n (t / n)]
    have t2 : k * (t / n * n) = k * t := by rw [d]
    exact t1.trans t2
  refine not_le.mp (fun hc => ?_)
  have h3 := mul_le_mul_of_nonneg_left hc (le_of_lt hn)
  rw [e] at h3
  exact absurd h (not_lt.mpr h3)

theorem avg_arith (E mL mH : ℝ) (h1 : 2 * E < mL + mH) (h2 : 6 * E < 5 * mL + mH) :
    ((1 - mL) + (1 - mH)) / 2 < 1 - E ∧ (5 * (1 - mL) + (1 - mH)) / 6 < 1 - E := by
  exact ⟨by linarith, by linarith⟩

/-- Coverage for every `s ≥ 1`, with `e = s / (5 s + 1)` and the uniform laws on all L states and
on all H states. A designated X pair hits with probability `1 - e` in both types. A designated Y
pair hits with probabilities `1` and `1 - 2 e`. Every other list of at most two actions averages
strictly below `1 - e` under both `(L + H) / 2` and `(5 L + H) / 6`. -/
theorem uniform_coverage (s : ℕ) (hs : 1 ≤ s) :
    (∀ (i : Fin (5 * s + 1)) (x : Bool),
      cover (IsL s) (false, i, x) (false, i, !x) = 1 - (s : ℝ) / (5 * (s : ℝ) + 1) ∧
      cover (IsH s) (false, i, x) (false, i, !x) = 1 - (s : ℝ) / (5 * (s : ℝ) + 1)) ∧
    (∀ (i : Fin (5 * s + 1)) (x : Bool),
      cover (IsL s) (true, i, x) (true, i, !x) = 1 ∧
      cover (IsH s) (true, i, x) (true, i, !x)
        = 1 - 2 * ((s : ℝ) / (5 * (s : ℝ) + 1))) ∧
    ∀ a b : Act (5 * s + 1),
      (∀ (g : Bool) (i : Fin (5 * s + 1)) (x : Bool), a = (g, i, x) → b ≠ (g, i, !x)) →
      (cover (IsL s) a b + cover (IsH s) a b) / 2 < 1 - (s : ℝ) / (5 * (s : ℝ) + 1) ∧
      (5 * cover (IsL s) a b + cover (IsH s) a b) / 6 < 1 - (s : ℝ) / (5 * (s : ℝ) + 1) := by
  have hL0 : Nonempty (Subtype (IsL s)) := nonempty_L s
  have hH0 : Nonempty (Subtype (IsH s)) := nonempty_H s
  have hn : (0 : ℝ) < 5 * (s : ℝ) + 1 := n_pos s
  have hc : ((5 * s + 1 : ℕ) : ℝ) = 5 * (s : ℝ) + 1 := by norm_num
  have key : ∀ m w : ℝ, (5 * (s : ℝ) + 1) * m = w → m = w / (5 * (s : ℝ) + 1) :=
    fun m w h => (eq_div_iff hn.ne').mpr ((mul_comm _ _).trans h)
  refine ⟨fun i x => ⟨?_, ?_⟩, fun i x => ⟨?_, ?_⟩, fun a b hab => ?_⟩
  · have h := miss_desig (regL s) s false
      (by show 8 * s + 1 = (6 * s + 1) + 2 * s; omega) i x
    rw [hc] at h
    rw [cover_eq (IsL s), key _ _ h]
  · have h := miss_desig (regH s) s false
      (by show 4 * s + 1 = (2 * s + 1) + 2 * s; omega) i x
    rw [hc] at h
    rw [cover_eq (IsH s), key _ _ h]
  · have h := miss_desig (regL s) 0 true
      (by show 5 * s + 1 = (5 * s + 1) + 2 * 0; omega) i x
    rw [hc, Nat.cast_zero] at h
    rw [cover_eq (IsL s), key _ _ h, zero_div, sub_zero]
  · have h := miss_desig (regH s) (2 * s) true
      (by show 11 * s + 1 = (7 * s + 1) + 2 * (2 * s); omega) i x
    have h2 : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by norm_num
    rw [hc, h2] at h
    rw [cover_eq (IsH s), key _ _ h, mul_div_assoc]
  · have h := list_strict s hs a b hab
    have a1 := frac_lt (5 * (s : ℝ) + 1) (s : ℝ)
      (miss (IsL s) a b + miss (IsH s) a b) 2 hn h.1
    have a2 := frac_lt (5 * (s : ℝ) + 1) (s : ℝ)
      (5 * miss (IsL s) a b + miss (IsH s) a b) 6 hn h.2
    rw [cover_eq (IsL s) a b, cover_eq (IsH s) a b]
    exact avg_arith _ _ _ a1 a2

theorem sing_arith (s cL cH : ℕ) (mL mH : ℝ)
    (hL : ((2 * (5 * s + 1) : ℕ) : ℝ) * mL = (cL : ℝ))
    (hH : ((2 * (5 * s + 1) : ℕ) : ℝ) * mH = (cH : ℝ)) (hc : 5 * cL + cH = 32 * s + 6) :
    5 * mL + mH = 3 + (s : ℝ) / (5 * (s : ℝ) + 1) := by
  have hn : (0 : ℝ) < 5 * (s : ℝ) + 1 := n_pos s
  have hne : (5 * (s : ℝ) + 1) ≠ 0 := hn.ne'
  have hc' : 5 * (cL : ℝ) + (cH : ℝ) = 32 * (s : ℝ) + 6 :=
    cast_eq_eq (5 * cL + cH) (32 * s + 6) _ _ (by norm_num) (by norm_num) hc
  have d : (s : ℝ) / (5 * (s : ℝ) + 1) * (5 * (s : ℝ) + 1) = (s : ℝ) :=
    (eq_div_iff hne).mp rfl
  rw [cast_two_n s] at hL hH
  have e1 : (5 * (s : ℝ) + 1) * (3 + (s : ℝ) / (5 * (s : ℝ) + 1))
      = 3 * (5 * (s : ℝ) + 1) + (s : ℝ) / (5 * (s : ℝ) + 1) * (5 * (s : ℝ) + 1) :=
    real_three _ _
  have e : (5 * (s : ℝ) + 1) * (5 * mL + mH)
      = (5 * (s : ℝ) + 1) * (3 + (s : ℝ) / (5 * (s : ℝ) + 1)) := by
    rw [e1, d]
    linarith
  exact mul_left_cancel₀ hne e

theorem sing_avg (E mL mH : ℝ) (h : 5 * mL + mH = 3 + E) :
    (5 * (1 - mL) + (1 - mH)) / 6 = (3 - E) / 6 := by
  have h' : 5 * (1 - mL) + (1 - mH) = 3 - E := by linarith
  rw [h']

/-- Under the prior `(5 L + H) / 6` every single action succeeds with probability exactly
`(3 - e) / 6`, the unassisted dual value of the family. -/
theorem uniform_singleton (s : ℕ) (a : Act (5 * s + 1)) :
    (5 * cover (IsL s) a a + cover (IsH s) a a) / 6
      = (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 6 := by
  have hL0 : Nonempty (Subtype (IsL s)) := nonempty_L s
  have hH0 : Nonempty (Subtype (IsH s)) := nonempty_H s
  obtain ⟨g, i, b⟩ := a
  rw [cover_eq (IsL s), cover_eq (IsH s)]
  cases g
  · exact sing_avg _ _ _ (sing_arith s (6 * s + 1) (2 * s + 1) _ _
      (miss_single (regL s) false i b) (miss_single (regH s) false i b) (by omega))
  · exact sing_avg _ _ _ (sing_arith s (5 * s + 1) (7 * s + 1) _ _
      (miss_single (regL s) true i b) (miss_single (regH s) true i b) (by omega))

end RefitFamily

/-!
## Refitting on the family: the L-side count

Reversing every Y endpoint is an involution of the L class that fixes all X actions and negates the
acceptability of every Y action. Pairing each L state with its image bounds every refitted decoder
into the Y group.
-/

namespace RefitFamily

/-- Marks every Y pair, so that `flipA markY` reverses all Y endpoints and fixes all X actions. -/
def markY {n : ℕ} (g : Bool) (_i : Fin n) : Bool := g

/-- If group `g` has no pair of occupancy `k`, then a given pair does not have occupancy `k`. -/
theorem occ_ne {n : ℕ} (h : State n) (g : Bool) (k : ℕ) (h0 : num h g k = 0) (i : Fin n) :
    occ h g i ≠ k := by
  intro hk
  have h1 : RefitWitness.pt (decide (occ h g i = k)) = 1 :=
    (congrArg RefitWitness.pt (decide_eq_true hk)).trans rfl
  have h3 : ∑ j : Fin n, RefitWitness.pt (decide (occ h g j = k)) = 0 := h0
  have h4 : RefitWitness.pt (decide (occ h g i = k))
      ≤ ∑ j : Fin n, RefitWitness.pt (decide (occ h g j = k)) :=
    Finset.single_le_sum (f := fun j : Fin n => RefitWitness.pt (decide (occ h g j = k)))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Without double pairs, the two endpoints of a pair are never both acceptable. -/
theorem no_double {n : ℕ} (h : State n) (g : Bool) (h2 : num h g 2 = 0) (i : Fin n) (u : Bool) :
    (h (g, i, u) && h (g, i, !u)) = false := by
  have tab : ∀ a b : Bool, RefitWitness.pt a + RefitWitness.pt b ≠ 2 →
      (a && b) = false ∧ (b && a) = false := by decide
  have k := tab (h (g, i, false)) (h (g, i, true)) (occ_ne h g 2 h2 i)
  cases u
  · exact k.1
  · exact k.2

/-- Reversing the Y endpoints fixes every X action. -/
theorem flipX_fix {n : ℕ} (h : State n) (i : Fin n) (b : Bool) :
    relabel (flipA markY) h (false, i, b) = h (false, i, b) := by
  cases b <;> rfl

/-- On an L state, reversing the Y endpoints negates the acceptability of every Y action. -/
theorem flipY_L (s : ℕ) (h : State (5 * s + 1)) (hL : IsL s h) (a : Act (5 * s + 1))
    (ha : a.1 = true) : relabel (flipA markY) h a = !(h a) := by
  have tab : ∀ a b : Bool, RefitWitness.pt a + RefitWitness.pt b ≠ 0 →
      RefitWitness.pt a + RefitWitness.pt b ≠ 2 → b = (!a) ∧ a = (!b) := by decide
  rcases a with ⟨g, j, y⟩
  have hg : g = true := ha
  subst hg
  have k := tab (h (true, j, false)) (h (true, j, true))
    (occ_ne h true 0 (hL true).1 j) (occ_ne h true 2 (hL true).2.2 j)
  cases y
  · exact k.1
  · exact k.2

/-- One orbit. `A` is the acceptability of the witnessing pair, `B` that of the refitted actions in
the first state, and `a`, `a'` are the answers in the two states. -/
theorem orbit_key (A B : Bool → Bool) (a a' : Bool) (h1 : (A false && A true) = false)
    (h2 : (A false || A true) = true → A a = true)
    (h3 : (A false || A true) = true → A a' = true) :
    RefitWitness.pt (B a) + RefitWitness.pt (!(B a'))
      + RefitWitness.pt (A false || A true) ≤ 2 := by
  cases hc : (A false || A true) with
  | false =>
    have k1 := RefitWitness.pt_le (B a)
    have k2 := RefitWitness.pt_le (!(B a'))
    have k3 : RefitWitness.pt false = 0 := rfl
    omega
  | true =>
    have k2 := h2 hc
    have k3 := h3 hc
    have e : a = a' := by
      cases a <;> cases a'
      · rfl
      · rw [k2, k3] at h1
        exact absurd h1 (by decide)
      · rw [k3, k2] at h1
        exact absurd h1 (by decide)
      · rfl
    have tab : ∀ b : Bool, RefitWitness.pt b + RefitWitness.pt (!b) = 1 := by decide
    have k5 := tab (B a')
    have k6 : RefitWitness.pt true = 1 := rfl
    rw [e]
    omega

/-- Orbit pairing summed over a finite state type. -/
theorem refit_orbit {T : Type} [Fintype T] (τ : Equiv T T) (A B : T → Bool → Bool)
    (Q : T → Bool) (hA : ∀ (x : T) (q : Bool), A (τ x) q = A x q)
    (hB : ∀ (x : T) (q : Bool), B (τ x) q = !(B x q))
    (hs : ∀ x : T, (A x false && A x true) = false)
    (hf : ∀ x : T, (A x false || A x true) = true → A x (Q x) = true) :
    2 * ∑ x : T, RefitWitness.pt (B x (Q x))
        + ∑ x : T, RefitWitness.pt (A x false || A x true) ≤ 2 * Fintype.card T := by
  have hp : ∀ x : T, RefitWitness.pt (B x (Q x)) + RefitWitness.pt (B (τ x) (Q (τ x)))
      + RefitWitness.pt (A x false || A x true) ≤ 2 := by
    intro x
    rw [hB x (Q (τ x))]
    refine orbit_key (A x) (B x) (Q x) (Q (τ x)) (hs x) (hf x) ?_
    intro hx
    have h2 := hf (τ x) (by rw [hA x false, hA x true]; exact hx)
    rw [hA x (Q (τ x))] at h2
    exact h2
  have hsum : ∑ x : T, (RefitWitness.pt (B x (Q x)) + RefitWitness.pt (B (τ x) (Q (τ x)))
      + RefitWitness.pt (A x false || A x true)) ≤ ∑ _x : T, (2 : ℕ) :=
    Finset.sum_le_sum (fun x _ => hp x)
  have e1 : ∑ x : T, RefitWitness.pt (B (τ x) (Q (τ x)))
      = ∑ x : T, RefitWitness.pt (B x (Q x)) := by
    first
      | exact Equiv.sum_comp τ (fun x : T => RefitWitness.pt (B x (Q x)))
      | exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
  have e2 : ∑ _x : T, (2 : ℕ) = Fintype.card T * 2 := by
    first
      | rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      | simp
  have e3 : ∑ x : T, (RefitWitness.pt (B x (Q x)) + RefitWitness.pt (B (τ x) (Q (τ x)))
      + RefitWitness.pt (A x false || A x true))
      = ∑ x : T, RefitWitness.pt (B x (Q x)) + ∑ x : T, RefitWitness.pt (B (τ x) (Q (τ x)))
        + ∑ x : T, RefitWitness.pt (A x false || A x true) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [e3, e1, e2] at hsum
  omega

/-- Refitting obstruction for every `s`, counted over all L states. Suppose a question has a
witnessing decoder `d` that ranges over one designated X pair and succeeds on every L state where
that pair is nonempty. Then for every decoder `d'` into the Y group, twice the number of its
successes plus the number of L states hit by the X pair is at most twice the number of L states. -/
theorem refit_L_count (s : ℕ) (Q : Subtype (IsL s) → Bool) (d d' : Bool → Act (5 * s + 1))
    (i : Fin (5 * s + 1)) (u : Bool) (h0 : d false = (false, i, u))
    (h1 : d true = (false, i, !u))
    (hf : ∀ x : Subtype (IsL s),
      (x.1 (d false) || x.1 (d true)) = true → x.1 (d (Q x)) = true)
    (hY : ∀ q : Bool, (d' q).1 = true) :
    2 * ∑ x : Subtype (IsL s), RefitWitness.pt (x.1 (d' (Q x)))
        + ∑ x : Subtype (IsL s), RefitWitness.pt (x.1 (d false) || x.1 (d true))
      ≤ 2 * Fintype.card (Subtype (IsL s)) := by
  have hk : Keeps (IsL s) (flipA markY) := (regL s).2.1 markY
  refine refit_orbit (keepEquiv hk) (fun (x : Subtype (IsL s)) (q : Bool) => x.1 (d q))
    (fun (x : Subtype (IsL s)) (q : Bool) => x.1 (d' q)) Q ?_ ?_ ?_ hf
  · intro x q
    have key : relabel (flipA markY) x.1 (d q) = x.1 (d q) := by
      cases q
      · rw [h0]
        exact flipX_fix x.1 i u
      · rw [h1]
        exact flipX_fix x.1 i (!u)
    exact key
  · intro x q
    have key : relabel (flipA markY) x.1 (d' q) = !(x.1 (d' q)) :=
      flipY_L s x.1 x.2 (d' q) (hY q)
    exact key
  · intro x
    have key : (x.1 (d false) && x.1 (d true)) = false := by
      rw [h0, h1]
      exact no_double x.1 false (x.2 false).2.2 i u
    exact key

/-- Real form of `refit_L_count` for every `s ≥ 1`. On a question with a designated X witness, every
refitted decoder into the Y group succeeds with probability at most `(1 + e) / 2` under the uniform
law on all L states, where `e = s / (5 s + 1)`. -/
theorem refit_L_avg (s : ℕ) (hs : 1 ≤ s) (Q : Subtype (IsL s) → Bool)
    (d d' : Bool → Act (5 * s + 1)) (i : Fin (5 * s + 1)) (u : Bool)
    (h0 : d false = (false, i, u)) (h1 : d true = (false, i, !u))
    (hf : ∀ x : Subtype (IsL s),
      (x.1 (d false) || x.1 (d true)) = true → x.1 (d (Q x)) = true)
    (hY : ∀ q : Bool, (d' q).1 = true) :
    ((∑ x : Subtype (IsL s), RefitWitness.pt (x.1 (d' (Q x))) : ℕ) : ℝ)
        / (Fintype.card (Subtype (IsL s)) : ℝ)
      ≤ (1 + (s : ℝ) / (5 * (s : ℝ) + 1)) / 2 := by
  have aux : ∀ (S C N : ℕ) (E : ℝ), 0 < N → 2 * S + C ≤ 2 * N →
      (C : ℝ) / (N : ℝ) = 1 - E → (S : ℝ) / (N : ℝ) ≤ (1 + E) / 2 := by
    intro S C N E hN h hC
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have n1 : S + S + C ≤ N + N := by omega
    have c1 : (S : ℝ) + (S : ℝ) = ((S + S : ℕ) : ℝ) := cast_add_eq S S (S + S) rfl
    have c2 : ((S + S : ℕ) : ℝ) + (C : ℝ) = ((S + S + C : ℕ) : ℝ) :=
      cast_add_eq (S + S) C (S + S + C) rfl
    have c3 : (N : ℝ) + (N : ℝ) = ((N + N : ℕ) : ℝ) := cast_add_eq N N (N + N) rfl
    have c4 : ((S + S + C : ℕ) : ℝ) ≤ (N : ℝ) + (N : ℝ) :=
      RefitWitness.natcap (S + S + C) (N + N) ((N : ℝ) + (N : ℝ)) c3.symm n1
    have h' : 2 * (S : ℝ) + (C : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hC' : (C : ℝ) = (1 - E) * (N : ℝ) := (div_eq_iff (ne_of_gt hN')).mp hC
    have k1 : 2 * (S : ℝ) ≤ (1 + E) * (N : ℝ) := by
      have e1 : (1 - E) * (N : ℝ) = (N : ℝ) - E * (N : ℝ) := by rw [sub_mul, one_mul]
      have e2 : (1 + E) * (N : ℝ) = (N : ℝ) + E * (N : ℝ) := by rw [add_mul, one_mul]
      rw [e1] at hC'
      rw [e2]
      linarith
    have k2 : (S : ℝ) ≤ (1 + E) / 2 * (N : ℝ) := by
      have e : (1 + E) / 2 * (N : ℝ) = ((1 + E) * (N : ℝ)) / 2 := by
        first
          | exact div_mul_eq_mul_div _ _ _
          | linarith
      rw [e]
      linarith
    exact (div_le_iff₀ hN').mpr k2
  have hN : 0 < Fintype.card (Subtype (IsL s)) :=
    Fintype.card_pos_iff.mpr (nonempty_L s)
  have hc := refit_L_count s Q d d' i u h0 h1 hf hY
  have k : cover (IsL s) (d false) (d true) = 1 - (s : ℝ) / (5 * (s : ℝ) + 1) := by
    rw [h0, h1]
    exact ((uniform_coverage s hs).1 i u).1
  have k' : ((∑ x : Subtype (IsL s), RefitWitness.pt (x.1 (d false) || x.1 (d true)) : ℕ) : ℝ)
      / (Fintype.card (Subtype (IsL s)) : ℝ) = 1 - (s : ℝ) / (5 * (s : ℝ) + 1) := k
  exact aux _ _ _ _ hN hc k'

/-! ## Real division helpers -/

theorem frac_le (a b c : ℝ) (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have e : a = a / c * c := (div_eq_iff (ne_of_gt hc)).mp rfl
  have h2 : a / c * c ≤ b * c := le_trans (le_of_eq e.symm) h
  first
    | exact le_of_mul_le_mul_right h2 hc
    | exact (div_le_iff₀ hc).mpr h

theorem le_frac (a b c : ℝ) (hc : 0 < c) (h : c * a ≤ b) : a ≤ b / c := by
  have e : b = b / c * c := (div_eq_iff (ne_of_gt hc)).mp rfl
  have h1 : a * c ≤ b := le_trans (le_of_eq (mul_comm a c)) h
  have h2 : a * c ≤ b / c * c := le_trans h1 (le_of_eq e)
  first
    | exact le_of_mul_le_mul_right h2 hc
    | exact (le_div_iff₀ hc).mpr h1

theorem frac_inj (a b c : ℝ) (hc : 0 < c) (h : a / c = b / c) : a = b := by
  have e1 : a = a / c * c := (div_eq_iff (ne_of_gt hc)).mp rfl
  have e2 : b = b / c * c := (div_eq_iff (ne_of_gt hc)).mp rfl
  have e3 : a / c * c = b / c * c := congrArg (fun r : ℝ => r * c) h
  exact e1.trans (e3.trans e2.symm)

theorem frac_mono (a b c : ℝ) (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  first
    | exact div_le_div_of_nonneg_right h hc
    | rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc)

theorem unit_pos (s : ℕ) (hs : 1 ≤ s) : (0 : ℝ) < (s : ℝ) / (5 * (s : ℝ) + 1) :=
  div_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)) (n_pos s)

theorem unit_le (s : ℕ) : (s : ℝ) / (5 * (s : ℝ) + 1) ≤ 1 / 5 := by
  refine frac_le _ _ _ (n_pos s) ?_
  linarith

theorem half_mix (a b c : ℝ) : a * ((b + c) / 2) = (a * b + a * c) / 2 := by
  first
    | linarith
    | rw [← mul_add, mul_div_assoc]

theorem six_mix (a b c : ℝ) : a * ((5 * b + c) / 6) = (5 * (a * b) + a * c) / 6 := by
  first
    | linarith
    | rw [mul_left_comm (5 : ℝ) a b, ← mul_add, mul_div_assoc]

/-! ## Average success of a question on a state class -/

/-- Success probability of question `Q` with decoder `d` under the uniform law on the class `P`. -/
noncomputable def askAvg {n : ℕ} (P : State n → Prop) [Fintype (Subtype P)]
    (Q : Subtype P → Bool) (d : Bool → Act n) : ℝ :=
  ((∑ x : Subtype P, RefitWitness.pt (x.1 (d (Q x))) : ℕ) : ℝ)
    / (Fintype.card (Subtype P) : ℝ)

theorem win_le_hit {n : ℕ} (h : State n) (d : Bool → Act n) (q : Bool) :
    RefitWitness.pt (h (d q)) ≤ RefitWitness.pt (h (d false) || h (d true)) := by
  cases q
  · exact RefitWitness.pt_mono _ _ (fun hq => RefitOnlyPrice.bor_left _ _ hq)
  · exact RefitWitness.pt_mono _ _ (fun hq => RefitOnlyPrice.bor_right _ _ hq)

/-- List reduction for class averages. -/
theorem ask_le_cover {n : ℕ} (P : State n → Prop) [Fintype (Subtype P)]
    (Q : Subtype P → Bool) (d : Bool → Act n) :
    askAvg P Q d ≤ cover P (d false) (d true) := by
  have h : ∑ x : Subtype P, RefitWitness.pt (x.1 (d (Q x)))
      ≤ ∑ x : Subtype P, RefitWitness.pt (x.1 (d false) || x.1 (d true)) :=
    Finset.sum_le_sum (fun x _ => win_le_hit x.1 d (Q x))
  have h' : ((∑ x : Subtype P, RefitWitness.pt (x.1 (d (Q x))) : ℕ) : ℝ)
      ≤ ((∑ x : Subtype P, RefitWitness.pt (x.1 (d false) || x.1 (d true)) : ℕ) : ℝ) :=
    RefitWitness.natcap _ _ _ rfl h
  have hfin : ((∑ x : Subtype P, RefitWitness.pt (x.1 (d (Q x))) : ℕ) : ℝ)
        / (Fintype.card (Subtype P) : ℝ)
      ≤ ((∑ x : Subtype P, RefitWitness.pt (x.1 (d false) || x.1 (d true)) : ℕ) : ℝ)
        / (Fintype.card (Subtype P) : ℝ) :=
    frac_mono _ _ _ h' (Nat.cast_nonneg _)
  exact hfin

/-- A question whose average reaches the coverage of its decoded list succeeds on every state of
the class where that list hits. -/
theorem ask_tight {n : ℕ} (P : State n → Prop) [Fintype (Subtype P)] [Nonempty (Subtype P)]
    (Q : Subtype P → Bool) (d : Bool → Act n)
    (h : askAvg P Q d = cover P (d false) (d true)) (x : Subtype P)
    (hx : (x.1 (d false) || x.1 (d true)) = true) : x.1 (d (Q x)) = true := by
  have hN : (0 : ℝ) < (Fintype.card (Subtype P) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h' : ((∑ y : Subtype P, RefitWitness.pt (y.1 (d (Q y))) : ℕ) : ℝ)
        / (Fintype.card (Subtype P) : ℝ)
      = ((∑ y : Subtype P, RefitWitness.pt (y.1 (d false) || y.1 (d true)) : ℕ) : ℝ)
        / (Fintype.card (Subtype P) : ℝ) := h
  have hr : ((∑ y : Subtype P, RefitWitness.pt (y.1 (d (Q y))) : ℕ) : ℝ)
      = ((∑ y : Subtype P, RefitWitness.pt (y.1 (d false) || y.1 (d true)) : ℕ) : ℝ) :=
    frac_inj _ _ _ hN h'
  have hn : ∑ y : Subtype P, RefitWitness.pt (y.1 (d (Q y)))
      = ∑ y : Subtype P, RefitWitness.pt (y.1 (d false) || y.1 (d true)) :=
    RefitWitness.cast_back _ _ _ rfl hr
  have tab : ∀ a b : Bool, a = false → b = true →
      RefitWitness.pt a < RefitWitness.pt b := by decide
  cases hF : x.1 (d (Q x)) with
  | true => rfl
  | false =>
    have hlt : ∑ y : Subtype P, RefitWitness.pt (y.1 (d (Q y)))
        < ∑ y : Subtype P, RefitWitness.pt (y.1 (d false) || y.1 (d true)) :=
      Finset.sum_lt_sum (fun y _ => win_le_hit y.1 d (Q y))
        ⟨x, Finset.mem_univ x, tab _ _ hF hx⟩
    exact absurd hn (Nat.ne_of_lt hlt)

/-- A statewise guarantee of a real-weight lottery passes to the uniform average on a class. -/
theorem class_avg {n : ℕ} (P : State n → Prop) [Fintype (Subtype P)] [Nonempty (Subtype P)]
    {I : Type} [Fintype I] (w : I → ℝ) (Q : I → Subtype P → Bool) (d : I → Bool → Act n)
    (t : ℝ)
    (ht : ∀ x : Subtype P,
      t ≤ ∑ i, w i * ((RefitWitness.pt (x.1 (d i (Q i x))) : ℕ) : ℝ)) :
    t ≤ ∑ i, w i * askAvg P (Q i) (d i) := by
  have hN : (0 : ℝ) < (Fintype.card (Subtype P) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ∑ _x : Subtype P, t
      ≤ ∑ x : Subtype P, ∑ i, w i * ((RefitWitness.pt (x.1 (d i (Q i x))) : ℕ) : ℝ) :=
    Finset.sum_le_sum (fun x _ => ht x)
  have h2 : ∑ _x : Subtype P, t = (Fintype.card (Subtype P) : ℝ) * t := by
    first
      | rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      | simp
  have h3 : ∑ x : Subtype P, ∑ i, w i * ((RefitWitness.pt (x.1 (d i (Q i x))) : ℕ) : ℝ)
      = ∑ i, w i * ((∑ x : Subtype P, RefitWitness.pt (x.1 (d i (Q i x))) : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.cast_sum, Finset.mul_sum]
  have h4 : ∀ (S : I → ℝ) (c : ℝ), ∑ i, w i * (S i / c) = (∑ i, w i * S i) / c := by
    intro S c
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => (mul_div_assoc _ _ _).symm)
  have h5 : ∑ i, w i * askAvg P (Q i) (d i)
      = (∑ i, w i * ((∑ x : Subtype P, RefitWitness.pt (x.1 (d i (Q i x))) : ℕ) : ℝ))
        / (Fintype.card (Subtype P) : ℝ) :=
    h4 (fun i => ((∑ x : Subtype P, RefitWitness.pt (x.1 (d i (Q i x))) : ℕ) : ℝ))
      (Fintype.card (Subtype P) : ℝ)
  have h6 : (Fintype.card (Subtype P) : ℝ) * t
      ≤ ∑ i, w i * ((∑ x : Subtype P, RefitWitness.pt (x.1 (d i (Q i x))) : ℕ) : ℝ) :=
    le_trans (le_of_eq h2.symm) (le_trans h1 (le_of_eq h3))
  exact le_trans (le_frac _ _ _ hN h6) (le_of_eq h5.symm)

/-! ## Caps under the two adversarial priors -/

/-- An unpaid action averages at most `(3 - e) / 6` under the prior `(5 L + H) / 6`. -/
theorem single_D (s : ℕ) (QL : Subtype (IsL s) → Bool) (QH : Subtype (IsH s) → Bool)
    (a : Act (5 * s + 1)) :
    (5 * askAvg (IsL s) QL (fun _ : Bool => a) + askAvg (IsH s) QH (fun _ : Bool => a)) / 6
      ≤ (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 6 := by
  have a1 : askAvg (IsL s) QL (fun _ : Bool => a) ≤ cover (IsL s) a a :=
    ask_le_cover (IsL s) QL (fun _ : Bool => a)
  have a2 : askAvg (IsH s) QH (fun _ : Bool => a) ≤ cover (IsH s) a a :=
    ask_le_cover (IsH s) QH (fun _ : Bool => a)
  have ar : ∀ A B C D T : ℝ, A ≤ C → B ≤ D → (5 * C + D) / 6 = T → (5 * A + B) / 6 ≤ T := by
    intro A B C D T h1 h2 h3
    linarith
  exact ar _ _ _ _ _ a1 a2 (uniform_singleton s a)

/-- Every list is a designated X pair, or has the coverage of a designated Y pair, or averages
strictly below `1 - e` under `(L + H) / 2`. -/
theorem list_cases (s : ℕ) (hs : 1 ≤ s) (a b : Act (5 * s + 1)) :
    ((∃ (j : Fin (5 * s + 1)) (u : Bool), a = (false, j, u) ∧ b = (false, j, !u)) ∧
      cover (IsL s) a b = 1 - (s : ℝ) / (5 * (s : ℝ) + 1) ∧
      cover (IsH s) a b = 1 - (s : ℝ) / (5 * (s : ℝ) + 1)) ∨
    (cover (IsL s) a b = 1 ∧
      cover (IsH s) a b = 1 - 2 * ((s : ℝ) / (5 * (s : ℝ) + 1))) ∨
    (cover (IsL s) a b + cover (IsH s) a b) / 2 < 1 - (s : ℝ) / (5 * (s : ℝ) + 1) := by
  by_cases hp : ∃ (g : Bool) (j : Fin (5 * s + 1)) (u : Bool),
      a = (g, j, u) ∧ b = (g, j, !u)
  · rcases hp with ⟨g, j, u, ha, hb⟩
    cases g with
    | false =>
      refine Or.inl ⟨⟨j, u, ha, hb⟩, ?_⟩
      rw [ha, hb]
      exact (uniform_coverage s hs).1 j u
    | true =>
      refine Or.inr (Or.inl ?_)
      rw [ha, hb]
      exact (uniform_coverage s hs).2.1 j u
  · exact Or.inr (Or.inr ((uniform_coverage s hs).2.2 a b
      (fun g j u ha hb => hp ⟨g, j, u, ha, hb⟩)).1)

/-- Full-purchase dual bound for one question: its average under `(L + H) / 2` is at most
`1 - e` for every decoder. -/
theorem full_R_cap (s : ℕ) (hs : 1 ≤ s) (QL : Subtype (IsL s) → Bool)
    (QH : Subtype (IsH s) → Bool) (d : Bool → Act (5 * s + 1)) :
    (askAvg (IsL s) QL d + askAvg (IsH s) QH d) / 2 ≤ 1 - (s : ℝ) / (5 * (s : ℝ) + 1) := by
  have a1 := ask_le_cover (IsL s) QL d
  have a2 := ask_le_cover (IsH s) QH d
  rcases list_cases s hs (d false) (d true) with ⟨_, c1, c2⟩ | ⟨c1, c2⟩ | c
  · have ar : ∀ A B C D E : ℝ, A ≤ C → B ≤ D → C = 1 - E → D = 1 - E →
        (A + B) / 2 ≤ 1 - E := by
      intro A B C D E h1 h2 h3 h4
      linarith
    exact ar _ _ _ _ _ a1 a2 c1 c2
  · have ar : ∀ A B C D E : ℝ, A ≤ C → B ≤ D → C = 1 → D = 1 - 2 * E →
        (A + B) / 2 ≤ 1 - E := by
      intro A B C D E h1 h2 h3 h4
      linarith
    exact ar _ _ _ _ _ a1 a2 c1 c2
  · have ar : ∀ A B C D E : ℝ, A ≤ C → B ≤ D → (C + D) / 2 < 1 - E →
        (A + B) / 2 ≤ 1 - E := by
      intro A B C D E h1 h2 h3
      linarith
    exact ar _ _ _ _ _ a1 a2 c

/-- Tight questions under `(L + H) / 2` have H-average at most `1 - e`, with equality only when
the decoder ranges over a designated X pair and attains its L-coverage. -/
theorem full_tight (s : ℕ) (hs : 1 ≤ s) (QL : Subtype (IsL s) → Bool)
    (QH : Subtype (IsH s) → Bool) (d : Bool → Act (5 * s + 1))
    (hR : (askAvg (IsL s) QL d + askAvg (IsH s) QH d) / 2
      = 1 - (s : ℝ) / (5 * (s : ℝ) + 1)) :
    askAvg (IsH s) QH d ≤ 1 - (s : ℝ) / (5 * (s : ℝ) + 1) ∧
      (askAvg (IsH s) QH d = 1 - (s : ℝ) / (5 * (s : ℝ) + 1) →
        (∃ (j : Fin (5 * s + 1)) (u : Bool),
          d false = (false, j, u) ∧ d true = (false, j, !u)) ∧
        askAvg (IsL s) QL d = cover (IsL s) (d false) (d true)) := by
  have hE := unit_pos s hs
  have a1 := ask_le_cover (IsL s) QL d
  have a2 := ask_le_cover (IsH s) QH d
  rcases list_cases s hs (d false) (d true) with ⟨hX, c1, c2⟩ | ⟨c1, c2⟩ | c
  · refine ⟨le_trans a2 (le_of_eq c2), fun hH => ⟨hX, ?_⟩⟩
    have ar : ∀ A B C E : ℝ, (A + B) / 2 = 1 - E → B = 1 - E → C = 1 - E → A = C := by
      intro A B C E h1 h2 h3
      linarith
    exact ar _ _ _ _ hR hH c1
  · have ar : ∀ B D E : ℝ, 0 < E → B ≤ D → D = 1 - 2 * E → B < 1 - E := by
      intro B D E h1 h2 h3
      linarith
    have hlt := ar _ _ _ hE a2 c2
    exact ⟨le_of_lt hlt, fun hH => absurd hH (ne_of_lt hlt)⟩
  · have ar : ∀ A B C D E : ℝ, A ≤ C → B ≤ D → (C + D) / 2 < 1 - E →
        (A + B) / 2 < 1 - E := by
      intro A B C D E h1 h2 h3
      linarith
    have hlt := ar _ _ _ _ _ a1 a2 c
    exact absurd hR (ne_of_lt hlt)

/-- Refitting obstruction for every `s ≥ 1`. On a question with a designated X witness, every
refitted decoder averages at most `1 - e` under the prior `(5 L + H) / 6`. -/
theorem refit_D_cap (s : ℕ) (hs : 1 ≤ s) (QL : Subtype (IsL s) → Bool)
    (QH : Subtype (IsH s) → Bool) (d d' : Bool → Act (5 * s + 1)) (i : Fin (5 * s + 1))
    (u : Bool) (h0 : d false = (false, i, u)) (h1 : d true = (false, i, !u))
    (hf : ∀ x : Subtype (IsL s),
      (x.1 (d false) || x.1 (d true)) = true → x.1 (d (QL x)) = true) :
    (5 * askAvg (IsL s) QL d' + askAvg (IsH s) QH d') / 6
      ≤ 1 - (s : ℝ) / (5 * (s : ℝ) + 1) := by
  have hE := unit_le s
  have a1 := ask_le_cover (IsL s) QL d'
  have a2 := ask_le_cover (IsH s) QH d'
  by_cases hp : ∃ (g : Bool) (j : Fin (5 * s + 1)) (x : Bool),
      d' false = (g, j, x) ∧ d' true = (g, j, !x)
  · rcases hp with ⟨g, j, x, ha, hb⟩
    rw [ha, hb] at a1 a2
    cases g with
    | false =>
      have c := (uniform_coverage s hs).1 j x
      have ar : ∀ A B C D E : ℝ, A ≤ C → B ≤ D → C = 1 - E → D = 1 - E →
          (5 * A + B) / 6 ≤ 1 - E := by
        intro A B C D E k1 k2 k3 k4
        linarith
      exact ar _ _ _ _ _ a1 a2 c.1 c.2
    | true =>
      have c := (uniform_coverage s hs).2.1 j x
      have hY : ∀ q : Bool, (d' q).1 = true := by
        intro q
        cases q
        · exact (congrArg Prod.fst ha).trans rfl
        · exact (congrArg Prod.fst hb).trans rfl
      have hR : askAvg (IsL s) QL d' ≤ (1 + (s : ℝ) / (5 * (s : ℝ) + 1)) / 2 :=
        refit_L_avg s hs QL d d' i u h0 h1 hf hY
      have ar : ∀ A B D E : ℝ, E ≤ 1 / 5 → A ≤ (1 + E) / 2 → B ≤ D → D = 1 - 2 * E →
          (5 * A + B) / 6 ≤ 1 - E := by
        intro A B D E k1 k2 k3 k4
        linarith
      exact ar _ _ _ _ hE hR a2 c.2
  · have c := (uniform_coverage s hs).2.2 (d' false) (d' true)
      (fun g j x ha hb => hp ⟨g, j, x, ha, hb⟩)
    have ar : ∀ A B C D E : ℝ, A ≤ C → B ≤ D → (5 * C + D) / 6 < 1 - E →
        (5 * A + B) / 6 ≤ 1 - E := by
      intro A B C D E k1 k2 k3
      linarith
    exact ar _ _ _ _ _ a1 a2 c.2

/-! ## The optimal face and the restricted purchase bound -/

/-- Optimal face for every `s ≥ 1`. If a real-weight question lottery with decoders `d` guarantees
`1 - e` under full purchase in every L state and every H state, then each question of positive
weight has a designated X witness that succeeds on every L state where its pair is nonempty. -/
theorem family_face_witness (s : ℕ) (hs : 1 ≤ s) {I : Type} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (QL : I → Subtype (IsL s) → Bool) (QH : I → Subtype (IsH s) → Bool)
    (d : I → Bool → Act (5 * s + 1))
    (fL : ∀ x : Subtype (IsL s), 1 - (s : ℝ) / (5 * (s : ℝ) + 1)
      ≤ ∑ i, w i * ((RefitWitness.pt (x.1 (d i (QL i x))) : ℕ) : ℝ))
    (fH : ∀ x : Subtype (IsH s), 1 - (s : ℝ) / (5 * (s : ℝ) + 1)
      ≤ ∑ i, w i * ((RefitWitness.pt (x.1 (d i (QH i x))) : ℕ) : ℝ))
    (i : I) (hi : 0 < w i) :
    ∃ (j : Fin (5 * s + 1)) (u : Bool),
      d i false = (false, j, u) ∧ d i true = (false, j, !u) ∧
      ∀ x : Subtype (IsL s),
        (x.1 (d i false) || x.1 (d i true)) = true → x.1 (d i (QL i x)) = true := by
  have iL : Nonempty (Subtype (IsL s)) := nonempty_L s
  have iH : Nonempty (Subtype (IsH s)) := nonempty_H s
  have mL : 1 - (s : ℝ) / (5 * (s : ℝ) + 1)
      ≤ ∑ k, w k * askAvg (IsL s) (QL k) (d k) := class_avg (IsL s) w QL d _ fL
  have mH : 1 - (s : ℝ) / (5 * (s : ℝ) + 1)
      ≤ ∑ k, w k * askAvg (IsH s) (QH k) (d k) := class_avg (IsH s) w QH d _ fH
  have half : ∀ A B t : ℝ, t ≤ A → t ≤ B → t ≤ (A + B) / 2 := by
    intro A B t h1 h2
    linarith
  have sp : ∀ u v : I → ℝ, ∑ k, w k * ((u k + v k) / 2)
      = ((∑ k, w k * u k) + (∑ k, w k * v k)) / 2 := by
    intro u v
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => half_mix (w k) (u k) (v k))
  have mR : 1 - (s : ℝ) / (5 * (s : ℝ) + 1)
      ≤ ∑ k, w k * ((askAvg (IsL s) (QL k) (d k) + askAvg (IsH s) (QH k) (d k)) / 2) :=
    le_trans (half _ _ _ mL mH)
      (le_of_eq (sp (fun k => askAvg (IsL s) (QL k) (d k))
        (fun k => askAvg (IsH s) (QH k) (d k))).symm)
  have tR : ∀ k : I, 0 < w k →
      (askAvg (IsL s) (QL k) (d k) + askAvg (IsH s) (QH k) (d k)) / 2
        = 1 - (s : ℝ) / (5 * (s : ℝ) + 1) :=
    RefitWitness.weighted_tight w
      (fun k => (askAvg (IsL s) (QL k) (d k) + askAvg (IsH s) (QH k) (d k)) / 2)
      hw total (1 - (s : ℝ) / (5 * (s : ℝ) + 1))
      (fun k _ => full_R_cap s hs (QL k) (QH k) (d k)) mR
  have tH : ∀ k : I, 0 < w k →
      askAvg (IsH s) (QH k) (d k) = 1 - (s : ℝ) / (5 * (s : ℝ) + 1) :=
    RefitWitness.weighted_tight w (fun k => askAvg (IsH s) (QH k) (d k))
      hw total (1 - (s : ℝ) / (5 * (s : ℝ) + 1))
      (fun k hk => (full_tight s hs (QL k) (QH k) (d k) (tR k hk)).1) mH
  rcases (full_tight s hs (QL i) (QH i) (d i) (tR i hi)).2 (tH i hi) with
    ⟨⟨j, u, ha, hb⟩, heq⟩
  exact ⟨j, u, ha, hb, fun x hx => ask_tight (IsL s) (QL i) (d i) heq x hx⟩

/-- Solving the restricted dual inequality for the purchase rate. -/
theorem rate_arith (s : ℕ) (q : ℝ)
    (h : (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ (1 - q) * ((3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 6)
        + q * (1 - (s : ℝ) / (5 * (s : ℝ) + 1))) :
    (14 * (s : ℝ) + 3) / (20 * (s : ℝ) + 6) ≤ q := by
  have aux : ∀ E t r : ℝ, 0 < 5 * t + 1 → t = E * (5 * t + 1) →
      (3 - E) / 4 ≤ (1 - r) * ((3 - E) / 6) + r * (1 - E) →
      14 * t + 3 ≤ r * (20 * t + 6) := by
    intro E t r hN hE hr
    have e1 : (1 - r) * ((3 - E) / 6) + r * (1 - E) - (3 - E) / 4
        = (2 * r * (3 - 5 * E) - (3 - E)) / 12 := by
      first
        | linarith
        | grind
    have h1 : 0 ≤ 2 * r * (3 - 5 * E) - (3 - E) := by linarith
    have h2 : 0 ≤ (2 * r * (3 - 5 * E) - (3 - E)) * (5 * t + 1) :=
      mul_nonneg h1 (le_of_lt hN)
    have e2 : (2 * r * (3 - 5 * E) - (3 - E)) * (5 * t + 1)
        = r * (2 * (3 * (5 * t + 1) - 5 * (E * (5 * t + 1))))
          - (3 * (5 * t + 1) - E * (5 * t + 1)) := by
      first
        | linarith
        | grind
    rw [e2, ← hE] at h2
    have e3 : r * (2 * (3 * (5 * t + 1) - 5 * t)) - (3 * (5 * t + 1) - t)
        = r * (20 * t + 6) - (14 * t + 3) := by
      first
        | linarith
        | grind
    rw [e3] at h2
    linarith
  have hE : (s : ℝ) = (s : ℝ) / (5 * (s : ℝ) + 1) * (5 * (s : ℝ) + 1) :=
    (div_eq_iff (ne_of_gt (n_pos s))).mp rfl
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hpos : (0 : ℝ) < 20 * (s : ℝ) + 6 := by linarith
  exact frac_le _ _ _ hpos
    (aux ((s : ℝ) / (5 * (s : ℝ) + 1)) (s : ℝ) q (n_pos s) hE h)

/-- Restricted purchase bound for every `s ≥ 1`. The question lottery is optimal under full purchase
for the decoders `d`. The policy may use any purchase bits, unpaid actions `free` and refitted
decoders `dec`. If it reaches `(3 - e) / 4` in every L state and every H state, its purchase
probability is at least `(14 s + 3) / (20 s + 6)`. -/
theorem family_restricted_lower (s : ℕ) (hs : 1 ≤ s) {I : Type} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (buy : I → Bool)
    (QL : I → Subtype (IsL s) → Bool) (QH : I → Subtype (IsH s) → Bool)
    (free : I → Act (5 * s + 1)) (d dec : I → Bool → Act (5 * s + 1))
    (fL : ∀ x : Subtype (IsL s), 1 - (s : ℝ) / (5 * (s : ℝ) + 1)
      ≤ ∑ i, w i * ((RefitWitness.pt (x.1 (d i (QL i x))) : ℕ) : ℝ))
    (fH : ∀ x : Subtype (IsH s), 1 - (s : ℝ) / (5 * (s : ℝ) + 1)
      ≤ ∑ i, w i * ((RefitWitness.pt (x.1 (d i (QH i x))) : ℕ) : ℝ))
    (rL : ∀ x : Subtype (IsL s), (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ ∑ i, w i *
        ((RefitWitness.pt (x.1 (cond (buy i) (dec i (QL i x)) (free i))) : ℕ) : ℝ))
    (rH : ∀ x : Subtype (IsH s), (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ ∑ i, w i *
        ((RefitWitness.pt (x.1 (cond (buy i) (dec i (QH i x)) (free i))) : ℕ) : ℝ)) :
    (14 * (s : ℝ) + 3) / (20 * (s : ℝ) + 6) ≤ CalibrationDecision.mass w buy := by
  have iL : Nonempty (Subtype (IsL s)) := nonempty_L s
  have iH : Nonempty (Subtype (IsH s)) := nonempty_H s
  have mL : (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ ∑ k, w k * askAvg (IsL s) (QL k)
        (fun q : Bool => cond (buy k) (dec k q) (free k)) :=
    class_avg (IsL s) w QL (fun (k : I) (q : Bool) => cond (buy k) (dec k q) (free k)) _ rL
  have mH : (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ ∑ k, w k * askAvg (IsH s) (QH k)
        (fun q : Bool => cond (buy k) (dec k q) (free k)) :=
    class_avg (IsH s) w QH (fun (k : I) (q : Bool) => cond (buy k) (dec k q) (free k)) _ rH
  have mix : ∀ A B t : ℝ, t ≤ A → t ≤ B → t ≤ (5 * A + B) / 6 := by
    intro A B t h1 h2
    linarith
  have sp : ∀ u v : I → ℝ, ∑ k, w k * ((5 * u k + v k) / 6)
      = (5 * (∑ k, w k * u k) + (∑ k, w k * v k)) / 6 := by
    intro u v
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => six_mix (w k) (u k) (v k))
  have mD : (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ ∑ k, w k * ((5 * askAvg (IsL s) (QL k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))
          + askAvg (IsH s) (QH k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))) / 6) :=
    le_trans (mix _ _ _ mL mH)
      (le_of_eq (sp
        (fun k => askAvg (IsL s) (QL k) (fun q : Bool => cond (buy k) (dec k q) (free k)))
        (fun k => askAvg (IsH s) (QH k)
          (fun q : Bool => cond (buy k) (dec k q) (free k)))).symm)
  have sel : ∀ (b : Bool) (f : Bool → Act (5 * s + 1)) (a : Act (5 * s + 1)),
      (b = true → (fun q : Bool => cond b (f q) a) = f) ∧
        (b = false → (fun q : Bool => cond b (f q) a) = (fun _ : Bool => a)) := by
    intro b f a
    cases b
    · exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
    · exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  have pick : ∀ (b : Bool) (v y x : ℝ), (b = true → v ≤ y) → (b = false → v ≤ x) →
      v ≤ if b then y else x := by
    intro b v y x h1 h0
    cases b
    · first
        | exact h0 rfl
        | rw [pick_no (by decide : ¬(false = true))]
          exact h0 rfl
    · first
        | exact h1 rfl
        | rw [pick_yes (rfl : true = true)]
          exact h1 rfl
  have cap : ∀ k : I, 0 < w k →
      (5 * askAvg (IsL s) (QL k) (fun q : Bool => cond (buy k) (dec k q) (free k))
          + askAvg (IsH s) (QH k) (fun q : Bool => cond (buy k) (dec k q) (free k))) / 6
        ≤ if buy k then 1 - (s : ℝ) / (5 * (s : ℝ) + 1)
          else (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 6 := by
    intro k hk
    refine pick (buy k) _ _ _ ?_ ?_
    · intro hb
      have e : (fun q : Bool => cond (buy k) (dec k q) (free k)) = dec k :=
        (sel (buy k) (dec k) (free k)).1 hb
      rw [e]
      rcases family_face_witness s hs w hw total QL QH d fL fH k hk with
        ⟨j, u, h0, h1, hf⟩
      exact refit_D_cap s hs (QL k) (QH k) (d k) (dec k) j u h0 h1 hf
    · intro hb
      have e : (fun q : Bool => cond (buy k) (dec k q) (free k)) = (fun _ : Bool => free k) :=
        (sel (buy k) (dec k) (free k)).2 hb
      rw [e]
      exact single_D s (QL k) (QH k) (free k)
  have q1 : ∑ k, w k * ((5 * askAvg (IsL s) (QL k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))
          + askAvg (IsH s) (QH k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))) / 6)
      ≤ (1 - CalibrationDecision.mass w buy) * ((3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 6)
        + CalibrationDecision.mass w buy * (1 - (s : ℝ) / (5 * (s : ℝ) + 1)) :=
    RefitWitness.support_dual w
      (fun k => (5 * askAvg (IsL s) (QL k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))
          + askAvg (IsH s) (QH k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))) / 6)
      buy hw total _ _ cap
  exact rate_arith s _ (le_trans mD q1)

/-! ## The joint purchase bound -/

/-- Two rejection totals adding up to at least `8 s + 2` bound the average success of a single
action under `(L + H) / 2`. -/
theorem sing_R_arith (s cL cH : ℕ) (mL mH : ℝ)
    (hL : ((2 * (5 * s + 1) : ℕ) : ℝ) * mL = (cL : ℝ))
    (hH : ((2 * (5 * s + 1) : ℕ) : ℝ) * mH = (cH : ℝ)) (hc : 8 * s + 2 ≤ cL + cH) :
    ((1 - mL) + (1 - mH)) / 2 ≤ (1 + (s : ℝ) / (5 * (s : ℝ) + 1)) / 2 := by
  have c1 : ((8 * s + 2 : ℕ) : ℝ) ≤ (cL : ℝ) + (cH : ℝ) :=
    RefitWitness.natcap (8 * s + 2) (cL + cH) ((cL : ℝ) + (cH : ℝ))
      (cast_add_eq cL cH (cL + cH) rfl).symm hc
  have c2 : ((8 * s + 2 : ℕ) : ℝ) = 8 * (s : ℝ) + 2 := by
    first
      | simp
      | norm_num
  rw [cast_two_n s] at hL hH
  rw [c2] at c1
  have aux : ∀ t a b u v : ℝ, 2 * (5 * t + 1) * a = u → 2 * (5 * t + 1) * b = v →
      8 * t + 2 ≤ u + v → (5 * t + 1) * (1 - a - b) ≤ t := by
    intro t a b u v h1 h2 h3
    have e : (5 * t + 1) * (1 - a - b)
        = (5 * t + 1) - (2 * (5 * t + 1) * a + 2 * (5 * t + 1) * b) / 2 := by
      first
        | linarith
        | grind
    rw [e, h1, h2]
    linarith
  have k : 1 - mL - mH ≤ (s : ℝ) / (5 * (s : ℝ) + 1) :=
    le_frac _ _ _ (n_pos s) (aux (s : ℝ) mL mH (cL : ℝ) (cH : ℝ) hL hH c1)
  have wrap : ∀ A B E : ℝ, 1 - A - B ≤ E → ((1 - A) + (1 - B)) / 2 ≤ (1 + E) / 2 := by
    intro A B E h
    linarith
  exact wrap _ _ _ k

/-- Under the prior `(L + H) / 2` every single action succeeds with probability at most
`(1 + e) / 2`. -/
theorem uniform_single_R (s : ℕ) (a : Act (5 * s + 1)) :
    (cover (IsL s) a a + cover (IsH s) a a) / 2
      ≤ (1 + (s : ℝ) / (5 * (s : ℝ) + 1)) / 2 := by
  have iL : Nonempty (Subtype (IsL s)) := nonempty_L s
  have iH : Nonempty (Subtype (IsH s)) := nonempty_H s
  have hc : ∀ g : Bool, 8 * s + 2
      ≤ cond g (5 * s + 1) (6 * s + 1) + cond g (7 * s + 1) (2 * s + 1) := by
    intro g
    cases g
    · have key : 8 * s + 2 ≤ (6 * s + 1) + (2 * s + 1) := by omega
      exact key
    · have key : 8 * s + 2 ≤ (5 * s + 1) + (7 * s + 1) := by omega
      exact key
  rw [cover_eq (IsL s) a a, cover_eq (IsH s) a a]
  rcases a with ⟨g, i, b⟩
  have mL := miss_single (regL s) g i b
  have mH := miss_single (regH s) g i b
  exact sing_R_arith s _ _ _ _ mL mH (hc g)

/-- An unpaid action averages at most `(1 + e) / 2` under the prior `(L + H) / 2`. -/
theorem single_R (s : ℕ) (QL : Subtype (IsL s) → Bool) (QH : Subtype (IsH s) → Bool)
    (a : Act (5 * s + 1)) :
    (askAvg (IsL s) QL (fun _ : Bool => a) + askAvg (IsH s) QH (fun _ : Bool => a)) / 2
      ≤ (1 + (s : ℝ) / (5 * (s : ℝ) + 1)) / 2 := by
  have a1 : askAvg (IsL s) QL (fun _ : Bool => a) ≤ cover (IsL s) a a :=
    ask_le_cover (IsL s) QL (fun _ : Bool => a)
  have a2 : askAvg (IsH s) QH (fun _ : Bool => a) ≤ cover (IsH s) a a :=
    ask_le_cover (IsH s) QH (fun _ : Bool => a)
  have ar : ∀ A B C D T : ℝ, A ≤ C → B ≤ D → (C + D) / 2 ≤ T → (A + B) / 2 ≤ T := by
    intro A B C D T h1 h2 h3
    linarith
  exact ar _ _ _ _ _ a1 a2 (uniform_single_R s a)

/-- Solving the joint dual inequality for the purchase rate. -/
theorem joint_arith (E q : ℝ) (hE : E ≤ 1 / 5)
    (h : (3 - E) / 4 ≤ (1 - q) * ((1 + E) / 2) + q * (1 - E)) : 1 / 2 ≤ q := by
  refine not_lt.mp (fun hq => ?_)
  have h1 : 0 < 1 - 2 * q := by linarith
  have h2 : 0 < 1 - 3 * E := by linarith
  have h3 : 0 < (1 - 2 * q) * (1 - 3 * E) := mul_pos h1 h2
  have e : (1 - q) * ((1 + E) / 2) + q * (1 - E) - (3 - E) / 4
      = -((1 - 2 * q) * (1 - 3 * E)) / 4 := by
    first
      | linarith
      | grind
  linarith

/-- Joint purchase bound for every `s ≥ 1`. The question lottery, purchase bits, unpaid actions and
decoders are unrestricted. A policy that reaches `(3 - e) / 4` in every L state and every H state
purchases with probability at least one half. -/
theorem family_joint_lower (s : ℕ) (hs : 1 ≤ s) {I : Type} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (buy : I → Bool)
    (QL : I → Subtype (IsL s) → Bool) (QH : I → Subtype (IsH s) → Bool)
    (free : I → Act (5 * s + 1)) (dec : I → Bool → Act (5 * s + 1))
    (rL : ∀ x : Subtype (IsL s), (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ ∑ i, w i *
        ((RefitWitness.pt (x.1 (cond (buy i) (dec i (QL i x)) (free i))) : ℕ) : ℝ))
    (rH : ∀ x : Subtype (IsH s), (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ ∑ i, w i *
        ((RefitWitness.pt (x.1 (cond (buy i) (dec i (QH i x)) (free i))) : ℕ) : ℝ)) :
    1 / 2 ≤ CalibrationDecision.mass w buy := by
  have iL : Nonempty (Subtype (IsL s)) := nonempty_L s
  have iH : Nonempty (Subtype (IsH s)) := nonempty_H s
  have mL : (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ ∑ k, w k * askAvg (IsL s) (QL k)
        (fun q : Bool => cond (buy k) (dec k q) (free k)) :=
    class_avg (IsL s) w QL (fun (k : I) (q : Bool) => cond (buy k) (dec k q) (free k)) _ rL
  have mH : (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ ∑ k, w k * askAvg (IsH s) (QH k)
        (fun q : Bool => cond (buy k) (dec k q) (free k)) :=
    class_avg (IsH s) w QH (fun (k : I) (q : Bool) => cond (buy k) (dec k q) (free k)) _ rH
  have half : ∀ A B t : ℝ, t ≤ A → t ≤ B → t ≤ (A + B) / 2 := by
    intro A B t h1 h2
    linarith
  have sp : ∀ u v : I → ℝ, ∑ k, w k * ((u k + v k) / 2)
      = ((∑ k, w k * u k) + (∑ k, w k * v k)) / 2 := by
    intro u v
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ => half_mix (w k) (u k) (v k))
  have mR : (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4
      ≤ ∑ k, w k * ((askAvg (IsL s) (QL k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))
          + askAvg (IsH s) (QH k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))) / 2) :=
    le_trans (half _ _ _ mL mH)
      (le_of_eq (sp
        (fun k => askAvg (IsL s) (QL k) (fun q : Bool => cond (buy k) (dec k q) (free k)))
        (fun k => askAvg (IsH s) (QH k)
          (fun q : Bool => cond (buy k) (dec k q) (free k)))).symm)
  have sel : ∀ (b : Bool) (f : Bool → Act (5 * s + 1)) (a : Act (5 * s + 1)),
      (b = true → (fun q : Bool => cond b (f q) a) = f) ∧
        (b = false → (fun q : Bool => cond b (f q) a) = (fun _ : Bool => a)) := by
    intro b f a
    cases b
    · exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
    · exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  have pick : ∀ (b : Bool) (v y x : ℝ), (b = true → v ≤ y) → (b = false → v ≤ x) →
      v ≤ if b then y else x := by
    intro b v y x h1 h0
    cases b
    · first
        | exact h0 rfl
        | rw [pick_no (by decide : ¬(false = true))]
          exact h0 rfl
    · first
        | exact h1 rfl
        | rw [pick_yes (rfl : true = true)]
          exact h1 rfl
  have cap : ∀ k : I, 0 < w k →
      (askAvg (IsL s) (QL k) (fun q : Bool => cond (buy k) (dec k q) (free k))
          + askAvg (IsH s) (QH k) (fun q : Bool => cond (buy k) (dec k q) (free k))) / 2
        ≤ if buy k then 1 - (s : ℝ) / (5 * (s : ℝ) + 1)
          else (1 + (s : ℝ) / (5 * (s : ℝ) + 1)) / 2 := by
    intro k _
    refine pick (buy k) _ _ _ ?_ ?_
    · intro hb
      have e : (fun q : Bool => cond (buy k) (dec k q) (free k)) = dec k :=
        (sel (buy k) (dec k) (free k)).1 hb
      rw [e]
      exact full_R_cap s hs (QL k) (QH k) (dec k)
    · intro hb
      have e : (fun q : Bool => cond (buy k) (dec k q) (free k)) = (fun _ : Bool => free k) :=
        (sel (buy k) (dec k) (free k)).2 hb
      rw [e]
      exact single_R s (QL k) (QH k) (free k)
  have q1 : ∑ k, w k * ((askAvg (IsL s) (QL k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))
          + askAvg (IsH s) (QH k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))) / 2)
      ≤ (1 - CalibrationDecision.mass w buy) * ((1 + (s : ℝ) / (5 * (s : ℝ) + 1)) / 2)
        + CalibrationDecision.mass w buy * (1 - (s : ℝ) / (5 * (s : ℝ) + 1)) :=
    RefitWitness.support_dual w
      (fun k => (askAvg (IsL s) (QL k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))
          + askAvg (IsH s) (QH k)
            (fun q : Bool => cond (buy k) (dec k q) (free k))) / 2)
      buy hw total _ _ cap
  exact joint_arith ((s : ℝ) / (5 * (s : ℝ) + 1)) _ (unit_le s) (le_trans mR q1)

end RefitFamily

/-!
# Exact optima of the family

The game for every s contains all L states and all H states. Lotteries have real weights on an
arbitrary finite type. Uniform mixtures attain the dual bounds, so the purchase rates 1/2 and
(14 s + 3) / (20 s + 6) are exact minima, and their limits are 1/2 and 7/10.
-/

namespace RefitFamily

/-! ## States, policies and rates -/

/-- Every state of type L or type H. -/
abbrev World (s : ℕ) : Type :=
  Subtype (fun h : State (5 * s + 1) => IsL s h ∨ IsH s h)

/-- An L state as a state of the game. -/
abbrev inL (s : ℕ) (x : Subtype (IsL s)) : World s := ⟨x.1, Or.inl x.2⟩

/-- An H state as a state of the game. -/
abbrev inH (s : ℕ) (x : Subtype (IsH s)) : World s := ⟨x.1, Or.inr x.2⟩

/-- A lottery with real weights over deterministic plans. The components are the weights, the
purchase bits, the binary questions, the unpaid actions and the decoders. -/
abbrev Policy (s : ℕ) (I : Type) [Fintype I] : Type :=
  Subtype (fun w : I → ℝ => (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ×
    (I → Bool) × (I → World s → Bool) × (I → Act (5 * s + 1)) × (I → Bool → Act (5 * s + 1))

/-- Success probability in state `x`. -/
noncomputable def value {s : ℕ} {I : Type} [Fintype I] (p : Policy s I) (x : World s) : ℝ :=
  ∑ i, p.1.1 i * ((RefitWitness.pt
    (x.1 (cond (p.2.1 i) (p.2.2.2.2 i (p.2.2.1 i x)) (p.2.2.2.1 i))) : ℕ) : ℝ)

/-- Success probability in state `x` when every atom purchases and decodes with `d`. -/
noncomputable def full {s : ℕ} {I : Type} [Fintype I] (p : Policy s I)
    (d : I → Bool → Act (5 * s + 1)) (x : World s) : ℝ :=
  ∑ i, p.1.1 i * ((RefitWitness.pt (x.1 (d i (p.2.2.1 i x))) : ℕ) : ℝ)

/-- Purchase probability. -/
noncomputable def rate {s : ℕ} {I : Type} [Fintype I] (p : Policy s I) : ℝ :=
  CalibrationDecision.mass p.1.1 p.2.1

theorem policy_nonneg {s : ℕ} {I : Type} [Fintype I] (p : Policy s I) : ∀ i, 0 ≤ p.1.1 i :=
  p.1.2.1

theorem policy_total {s : ℕ} {I : Type} [Fintype I] (p : Policy s I) : ∑ i, p.1.1 i = 1 :=
  p.1.2.2

def Reaches {s : ℕ} {I : Type} [Fintype I] (p : Policy s I) (t : ℝ) : Prop :=
  ∀ x : World s, t ≤ value p x

/-- `v` is guaranteed in every state by some full-purchase design. -/
def FullFeasible (s : ℕ) (v : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : Policy s J), ∀ x : World s, v ≤ full p p.2.2.2.2 x

/-- `v` is guaranteed in every state by some design that never purchases. -/
def FreeFeasible (s : ℕ) (v : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : Policy s J), rate p = 0 ∧ Reaches p v

/-- The question lottery of `p` is minimax optimal under full purchase for some decoder `d`, which
is unrelated to the decoder used by `p`. -/
def OnFace {s : ℕ} {I : Type} [Fintype I] (p : Policy s I) : Prop :=
  ∃ d : I → Bool → Act (5 * s + 1),
    ∀ v : ℝ, FullFeasible s v → ∀ x : World s, v ≤ full p d x

/-- `q` is the purchase rate of some unrestricted design that reaches `t`. -/
def JointRate (s : ℕ) (t q : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Policy s I), Reaches p t ∧ rate p = q

/-- `q` is the purchase rate of some design on the optimal face that reaches `t`. -/
def FaceRate (s : ℕ) (t q : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Policy s I), OnFace p ∧ Reaches p t ∧ rate p = q

/-- The full-purchase value `1 - e`. -/
noncomputable def topVal (s : ℕ) : ℝ := 1 - (s : ℝ) / (5 * (s : ℝ) + 1)

/-- The unassisted value `(3 - e) / 6`. -/
noncomputable def freeVal (s : ℕ) : ℝ := (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 6

/-- The target `(3 - e) / 4`. -/
noncomputable def target (s : ℕ) : ℝ := (3 - (s : ℝ) / (5 * (s : ℝ) + 1)) / 4

/-- The restricted purchase rate. -/
noncomputable def qR (s : ℕ) : ℝ := (14 * (s : ℝ) + 3) / (20 * (s : ℝ) + 6)

theorem le_to {a b c : ℝ} (h : a ≤ b) (e : b = c) : a ≤ c := by
  rw [← e]
  exact h

/-! ## Counts in one state -/

theorem occ_total {n : ℕ} (h : State n) (g : Bool) :
    ∑ i : Fin n, occ h g i = num h g 1 + 2 * num h g 2 := by
  have e : ∀ i : Fin n, occ h g i = RefitWitness.pt (decide (occ h g i = 1))
      + 2 * RefitWitness.pt (decide (occ h g i = 2)) :=
    fun i => RefitWitness.occ_key (h (g, i, false)) (h (g, i, true))
  unfold num
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => e i)

theorem hit_total {n : ℕ} (h : State n) (g : Bool) :
    ∑ i : Fin n, RefitWitness.pt (h (g, i, false) || h (g, i, true))
      = num h g 1 + num h g 2 := by
  have e : ∀ i : Fin n, RefitWitness.pt (h (g, i, false) || h (g, i, true))
      = RefitWitness.pt (decide (occ h g i = 1)) + RefitWitness.pt (decide (occ h g i = 2)) :=
    fun i => RefitWitness.hit_key (h (g, i, false)) (h (g, i, true))
  unfold num
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => e i)

/-- Acceptable endpoints and nonempty pairs of each group, in the order X endpoints, Y endpoints,
nonempty X pairs, nonempty Y pairs. -/
theorem class_counts (s : ℕ) (x : World s) :
    ((∑ i : Fin (5 * s + 1), occ x.1 false i) = 4 * s + 1 ∧
      (∑ i : Fin (5 * s + 1), occ x.1 true i) = 5 * s + 1 ∧
      (∑ i : Fin (5 * s + 1),
        RefitWitness.pt (x.1 (false, i, false) || x.1 (false, i, true))) = 4 * s + 1 ∧
      (∑ i : Fin (5 * s + 1),
        RefitWitness.pt (x.1 (true, i, false) || x.1 (true, i, true))) = 5 * s + 1) ∨
    ((∑ i : Fin (5 * s + 1), occ x.1 false i) = 8 * s + 1 ∧
      (∑ i : Fin (5 * s + 1), occ x.1 true i) = 3 * s + 1 ∧
      (∑ i : Fin (5 * s + 1),
        RefitWitness.pt (x.1 (false, i, false) || x.1 (false, i, true))) = 4 * s + 1 ∧
      (∑ i : Fin (5 * s + 1),
        RefitWitness.pt (x.1 (true, i, false) || x.1 (true, i, true))) = 3 * s + 1) := by
  have a1 := occ_total x.1 false
  have a2 := occ_total x.1 true
  have b1 := hit_total x.1 false
  have b2 := hit_total x.1 true
  rcases x.2 with hx | hx
  · have c1 : num x.1 false 1 = 4 * s + 1 := (hx false).2.1
    have c2 : num x.1 false 2 = 0 := (hx false).2.2
    have c3 : num x.1 true 1 = 5 * s + 1 := (hx true).2.1
    have c4 : num x.1 true 2 = 0 := (hx true).2.2
    exact Or.inl ⟨a1.trans (by omega), a2.trans (by omega), b1.trans (by omega),
      b2.trans (by omega)⟩
  · have c1 : num x.1 false 1 = 1 := (hx false).2.1
    have c2 : num x.1 false 2 = 4 * s := (hx false).2.2
    have c3 : num x.1 true 1 = 3 * s + 1 := (hx true).2.1
    have c4 : num x.1 true 2 = 0 := (hx true).2.2
    exact Or.inr ⟨a1.trans (by omega), a2.trans (by omega), b1.trans (by omega),
      b2.trans (by omega)⟩

theorem cast_four (s : ℕ) :
    ((4 * s + 1 : ℕ) : ℝ) = 4 * (s : ℝ) + 1 ∧ ((5 * s + 1 : ℕ) : ℝ) = 5 * (s : ℝ) + 1 ∧
    ((8 * s + 1 : ℕ) : ℝ) = 8 * (s : ℝ) + 1 ∧ ((3 * s + 1 : ℕ) : ℝ) = 3 * (s : ℝ) + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (simp <;> linarith) | (norm_num <;> linarith)

/-! ## Uniform mixtures -/

/-- Atoms of the mixtures: a pair index, a purchase bit, a group and an endpoint. -/
abbrev Idx (n : ℕ) : Type := Fin n × Bool × Bool × Bool

theorem fin_const (n : ℕ) (c : ℝ) : ∑ _i : Fin n, c = (n : ℝ) * c := by
  first
    | rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    | (simp <;> linarith)

/-- Sum over the atoms, collected by pair index. -/
theorem idx_collect {n : ℕ} (f : Idx n → ℝ) (c : Fin n → ℝ)
    (h : ∀ i : Fin n, f (i, true, true, true) + f (i, true, true, false)
        + (f (i, true, false, true) + f (i, true, false, false))
        + (f (i, false, true, true) + f (i, false, true, false)
          + (f (i, false, false, true) + f (i, false, false, false))) = c i) :
    ∑ k : Idx n, f k = ∑ i : Fin n, c i := by
  have e : ∑ k : Idx n, f k = ∑ i : Fin n, (f (i, true, true, true) + f (i, true, true, false)
        + (f (i, true, false, true) + f (i, true, false, false))
        + (f (i, false, true, true) + f (i, false, true, false)
          + (f (i, false, false, true) + f (i, false, false, false)))) := by
    first
      | simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      | simp [Fintype.sum_prod_type]
  exact e.trans (Finset.sum_congr rfl (fun i _ => h i))

/-- Weight `G` on each purchasing atom, `B` on each unpaid Y atom and `A` on each unpaid X atom. -/
noncomputable def mixW {n : ℕ} (A B G : ℝ) (k : Idx n) : ℝ :=
  cond k.2.1 G (cond k.2.2.1 B A)

theorem mixW_nonneg {n : ℕ} (A B G : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) (k : Idx n) :
    0 ≤ mixW A B G k := by
  obtain ⟨i, a, b, c⟩ := k
  cases a
  · cases b
    · exact hA
    · exact hB
  · exact hG

theorem mixW_atom {n : ℕ} (A B G : ℝ) (i : Fin n) :
    mixW A B G (i, true, true, true) + mixW A B G (i, true, true, false)
        + (mixW A B G (i, true, false, true) + mixW A B G (i, true, false, false))
        + (mixW A B G (i, false, true, true) + mixW A B G (i, false, true, false)
          + (mixW A B G (i, false, false, true) + mixW A B G (i, false, false, false)))
      = 4 * G + 2 * B + 2 * A := by
  have e : G + G + (G + G) + (B + B + (A + A)) = 4 * G + 2 * B + 2 * A := by linarith
  exact e

theorem mixW_sum {n : ℕ} (A B G : ℝ) :
    ∑ k : Idx n, mixW A B G k = (n : ℝ) * (4 * G + 2 * B + 2 * A) :=
  (idx_collect (mixW A B G) (fun _ => 4 * G + 2 * B + 2 * A)
    (fun i => mixW_atom A B G i)).trans (fin_const n (4 * G + 2 * B + 2 * A))

theorem mixW_total {n : ℕ} (A B G : ℝ) (h : (n : ℝ) * (4 * G + 2 * B + 2 * A) = 1) :
    ∑ k : Idx n, mixW A B G k = 1 :=
  (mixW_sum A B G).trans h

/-- Success contribution of an atom in state `h`. Purchasing atoms ask which endpoint of their pair
in group `r` is acceptable. -/
noncomputable def mixT {n : ℕ} (A B G : ℝ) (r : Bool) (h : State n) (k : Idx n) : ℝ :=
  mixW A B G k * ((RefitWitness.pt
    (h (cond k.2.1 (r, k.1, h (r, k.1, true)) (k.2.2.1, k.1, k.2.2.2))) : ℕ) : ℝ)

/-- Success contribution of an atom under full purchase. -/
noncomputable def mixF {n : ℕ} (A B G : ℝ) (r : Bool) (h : State n) (k : Idx n) : ℝ :=
  mixW A B G k * ((RefitWitness.pt (h (r, k.1, h (r, k.1, true))) : ℕ) : ℝ)

theorem mix_shuffle (A B G t b1 b0 a1 a0 : ℝ) :
    G * t + G * t + (G * t + G * t) + (B * b1 + B * b0 + (A * a1 + A * a0))
      = A * (a0 + a1) + B * (b0 + b1) + 4 * G * t := by
  first | linarith | grind

theorem mix_shuffle_full (A B G t : ℝ) :
    G * t + G * t + (G * t + G * t) + (B * t + B * t + (A * t + A * t))
      = (4 * G + 2 * B + 2 * A) * t := by
  first | linarith | grind

theorem mixT_atom {n : ℕ} (A B G : ℝ) (r : Bool) (h : State n) (i : Fin n) :
    mixT A B G r h (i, true, true, true) + mixT A B G r h (i, true, true, false)
        + (mixT A B G r h (i, true, false, true) + mixT A B G r h (i, true, false, false))
        + (mixT A B G r h (i, false, true, true) + mixT A B G r h (i, false, true, false)
          + (mixT A B G r h (i, false, false, true) + mixT A B G r h (i, false, false, false)))
      = A * ((occ h false i : ℕ) : ℝ) + B * ((occ h true i : ℕ) : ℝ)
        + 4 * G * ((RefitWitness.pt (h (r, i, false) || h (r, i, true)) : ℕ) : ℝ) := by
  have hr : h (r, i, h (r, i, true)) = (h (r, i, false) || h (r, i, true)) :=
    RefitWitness.ask_hit (fun b => h (r, i, b))
  have p1 : ∀ u v : Bool, mixT A B G r h (i, true, u, v)
      = G * ((RefitWitness.pt (h (r, i, false) || h (r, i, true)) : ℕ) : ℝ) := fun _ _ =>
    congrArg (fun t : Bool => G * ((RefitWitness.pt t : ℕ) : ℝ)) hr
  have p2 : ∀ v : Bool, mixT A B G r h (i, false, true, v)
      = B * ((RefitWitness.pt (h (true, i, v)) : ℕ) : ℝ) := fun _ => rfl
  have p3 : ∀ v : Bool, mixT A B G r h (i, false, false, v)
      = A * ((RefitWitness.pt (h (false, i, v)) : ℕ) : ℝ) := fun _ => rfl
  have o1 : ((occ h false i : ℕ) : ℝ) = ((RefitWitness.pt (h (false, i, false)) : ℕ) : ℝ)
      + ((RefitWitness.pt (h (false, i, true)) : ℕ) : ℝ) :=
    Nat.cast_add (RefitWitness.pt (h (false, i, false))) (RefitWitness.pt (h (false, i, true)))
  have o2 : ((occ h true i : ℕ) : ℝ) = ((RefitWitness.pt (h (true, i, false)) : ℕ) : ℝ)
      + ((RefitWitness.pt (h (true, i, true)) : ℕ) : ℝ) :=
    Nat.cast_add (RefitWitness.pt (h (true, i, false))) (RefitWitness.pt (h (true, i, true)))
  rw [p1, p1, p1, p1, p2, p2, p3, p3, o1, o2]
  exact mix_shuffle A B G _ _ _ _ _

theorem mixT_sum {n : ℕ} (A B G : ℝ) (r : Bool) (h : State n) :
    ∑ k : Idx n, mixT A B G r h k =
      A * ((∑ i : Fin n, occ h false i : ℕ) : ℝ) + B * ((∑ i : Fin n, occ h true i : ℕ) : ℝ)
        + 4 * G * ((∑ i : Fin n,
            RefitWitness.pt (h (r, i, false) || h (r, i, true)) : ℕ) : ℝ) := by
  refine (idx_collect (mixT A B G r h) _ (mixT_atom A B G r h)).trans ?_
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Nat.cast_sum]

theorem mixF_atom {n : ℕ} (A B G : ℝ) (r : Bool) (h : State n) (i : Fin n) :
    mixF A B G r h (i, true, true, true) + mixF A B G r h (i, true, true, false)
        + (mixF A B G r h (i, true, false, true) + mixF A B G r h (i, true, false, false))
        + (mixF A B G r h (i, false, true, true) + mixF A B G r h (i, false, true, false)
          + (mixF A B G r h (i, false, false, true) + mixF A B G r h (i, false, false, false)))
      = (4 * G + 2 * B + 2 * A)
        * ((RefitWitness.pt (h (r, i, false) || h (r, i, true)) : ℕ) : ℝ) := by
  have hr : h (r, i, h (r, i, true)) = (h (r, i, false) || h (r, i, true)) :=
    RefitWitness.ask_hit (fun b => h (r, i, b))
  have p1 : ∀ u v : Bool, mixF A B G r h (i, true, u, v)
      = G * ((RefitWitness.pt (h (r, i, false) || h (r, i, true)) : ℕ) : ℝ) := fun _ _ =>
    congrArg (fun t : Bool => G * ((RefitWitness.pt t : ℕ) : ℝ)) hr
  have p2 : ∀ v : Bool, mixF A B G r h (i, false, true, v)
      = B * ((RefitWitness.pt (h (r, i, false) || h (r, i, true)) : ℕ) : ℝ) := fun _ =>
    congrArg (fun t : Bool => B * ((RefitWitness.pt t : ℕ) : ℝ)) hr
  have p3 : ∀ v : Bool, mixF A B G r h (i, false, false, v)
      = A * ((RefitWitness.pt (h (r, i, false) || h (r, i, true)) : ℕ) : ℝ) := fun _ =>
    congrArg (fun t : Bool => A * ((RefitWitness.pt t : ℕ) : ℝ)) hr
  rw [p1, p1, p1, p1, p2, p2, p3, p3]
  exact mix_shuffle_full A B G _

theorem mixF_sum {n : ℕ} (A B G : ℝ) (r : Bool) (h : State n) :
    ∑ k : Idx n, mixF A B G r h k = (4 * G + 2 * B + 2 * A)
      * ((∑ i : Fin n, RefitWitness.pt (h (r, i, false) || h (r, i, true)) : ℕ) : ℝ) := by
  refine (idx_collect (mixF A B G r h) _ (mixF_atom A B G r h)).trans ?_
  simp only [Finset.mul_sum, Nat.cast_sum]

theorem mix_mass {n : ℕ} (A B G : ℝ) :
    CalibrationDecision.mass (mixW A B G : Idx n → ℝ) (fun k => k.2.1) = (n : ℝ) * (4 * G) := by
  have e : CalibrationDecision.mass (mixW A B G : Idx n → ℝ) (fun k => k.2.1)
      = ∑ k : Idx n, mixW 0 0 G k := by
    unfold CalibrationDecision.mass
    refine Finset.sum_congr rfl (fun k _ => ?_)
    obtain ⟨i, a, b, c⟩ := k
    cases a
    · cases b
      · simp [mixW]
      · simp [mixW]
    · simp [mixW]
  rw [e, mixW_sum]
  linarith

/-- Uniform unpaid singletons together with a purchased uniform designated pair of group `r`. Every
atom carries the question about its pair in group `r`. -/
noncomputable def mix (s : ℕ) (A B G : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (h : ((5 * s + 1 : ℕ) : ℝ) * (4 * G + 2 * B + 2 * A) = 1) (r : Bool) :
    Policy s (Idx (5 * s + 1)) :=
  ⟨⟨mixW A B G, mixW_nonneg A B G hA hB hG, mixW_total A B G h⟩,
    fun k => k.2.1,
    fun k x => x.1 (r, k.1, true),
    fun k => (k.2.2.1, k.1, k.2.2.2),
    fun k q => (r, k.1, q)⟩

theorem mix_value (s : ℕ) (A B G : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (h : ((5 * s + 1 : ℕ) : ℝ) * (4 * G + 2 * B + 2 * A) = 1) (r : Bool) (x : World s) :
    value (mix s A B G hA hB hG h r) x =
      A * ((∑ i : Fin (5 * s + 1), occ x.1 false i : ℕ) : ℝ)
        + B * ((∑ i : Fin (5 * s + 1), occ x.1 true i : ℕ) : ℝ)
        + 4 * G * ((∑ i : Fin (5 * s + 1),
            RefitWitness.pt (x.1 (r, i, false) || x.1 (r, i, true)) : ℕ) : ℝ) := by
  have e : value (mix s A B G hA hB hG h r) x
      = ∑ k : Idx (5 * s + 1), mixT A B G r x.1 k := rfl
  exact e.trans (mixT_sum A B G r x.1)

theorem mix_full (s : ℕ) (A B G : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (h : ((5 * s + 1 : ℕ) : ℝ) * (4 * G + 2 * B + 2 * A) = 1) (r : Bool) (x : World s) :
    full (mix s A B G hA hB hG h r) (mix s A B G hA hB hG h r).2.2.2.2 x =
      (4 * G + 2 * B + 2 * A) * ((∑ i : Fin (5 * s + 1),
        RefitWitness.pt (x.1 (r, i, false) || x.1 (r, i, true)) : ℕ) : ℝ) := by
  have e : full (mix s A B G hA hB hG h r) (mix s A B G hA hB hG h r).2.2.2.2 x
      = ∑ k : Idx (5 * s + 1), mixF A B G r x.1 k := rfl
  exact e.trans (mixF_sum A B G r x.1)

theorem mix_rate (s : ℕ) (A B G : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (h : ((5 * s + 1 : ℕ) : ℝ) * (4 * G + 2 * B + 2 * A) = 1) (r : Bool) :
    rate (mix s A B G hA hB hG h r) = ((5 * s + 1 : ℕ) : ℝ) * (4 * G) :=
  mix_mass A B G

/-! ## Units -/

/-- The common unit `1 / (24 n)` of the mixture weights. -/
noncomputable def wu (s : ℕ) : ℝ := 1 / (24 * (5 * (s : ℝ) + 1))

theorem wu_pos (s : ℕ) : 0 < wu s := by
  have h := n_pos s
  have k : (0 : ℝ) < 24 * (5 * (s : ℝ) + 1) := by linarith
  have r : 0 < 1 / (24 * (5 * (s : ℝ) + 1)) := div_pos zero_lt_one k
  exact r

theorem wu_mul (s : ℕ) : 24 * (5 * (s : ℝ) + 1) * wu s = 1 := by
  have h := n_pos s
  have k : 24 * (5 * (s : ℝ) + 1) ≠ 0 := by
    intro h0
    linarith
  have e : 1 / (24 * (5 * (s : ℝ) + 1)) = wu s := rfl
  have r : 1 = wu s * (24 * (5 * (s : ℝ) + 1)) := (div_eq_iff k).mp e
  exact (mul_comm (24 * (5 * (s : ℝ) + 1)) (wu s)).trans r.symm

theorem wu_ratio (s : ℕ) : (s : ℝ) / (5 * (s : ℝ) + 1) = 24 * wu s * (s : ℝ) := by
  have h := n_pos s
  have k : 5 * (s : ℝ) + 1 ≠ 0 := by
    intro h0
    linarith
  have e : (s : ℝ) * (24 * (5 * (s : ℝ) + 1) * wu s) = (s : ℝ) * 1 := by rw [wu_mul s]
  exact (div_eq_iff k).mpr (by first | linarith | grind)

theorem freeVal_units (s : ℕ) : freeVal s = 4 * wu s * (14 * (s : ℝ) + 3) := by
  have h := wu_mul s
  unfold freeVal
  rw [wu_ratio s]
  first | linarith | grind

theorem topVal_units (s : ℕ) : topVal s = 24 * wu s * (4 * (s : ℝ) + 1) := by
  have h := wu_mul s
  unfold topVal
  rw [wu_ratio s]
  first | linarith | grind

theorem target_units (s : ℕ) : target s = 6 * wu s * (14 * (s : ℝ) + 3) := by
  have h := wu_mul s
  unfold target
  rw [wu_ratio s]
  first | linarith | grind

theorem qR_mul (s : ℕ) : qR s * (20 * (s : ℝ) + 6) = 14 * (s : ℝ) + 3 := by
  have h := n_pos s
  have k : 20 * (s : ℝ) + 6 ≠ 0 := by
    intro h0
    linarith
  have e : (14 * (s : ℝ) + 3) / (20 * (s : ℝ) + 6) = qR s := rfl
  have e2 : 14 * (s : ℝ) + 3 = qR s * (20 * (s : ℝ) + 6) := (div_eq_iff k).mp e
  exact e2.symm

theorem qR_nonneg (s : ℕ) : 0 ≤ qR s := by
  have h : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have ha : (0 : ℝ) ≤ 14 * (s : ℝ) + 3 := by linarith
  have hb : (0 : ℝ) ≤ 20 * (s : ℝ) + 6 := by linarith
  exact div_nonneg ha hb

theorem qR_le_one (s : ℕ) : qR s ≤ 1 := by
  have h : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hc : (0 : ℝ) < 20 * (s : ℝ) + 6 := by linarith
  have ha : 14 * (s : ℝ) + 3 ≤ 1 * (20 * (s : ℝ) + 6) := by linarith
  exact frac_le (14 * (s : ℝ) + 3) 1 (20 * (s : ℝ) + 6) hc ha

theorem qR_half (s : ℕ) (hs : 1 ≤ s) : 1 / 2 < qR s := by
  have h1 : (0 : ℝ) < (s : ℝ) := cast_lt_eq 0 s 0 (s : ℝ) Nat.cast_zero rfl (by omega)
  have h2 := qR_mul s
  have hc : (0 : ℝ) ≤ 20 * (s : ℝ) + 6 := by linarith
  by_cases hn : 1 / 2 < qR s
  · exact hn
  · have h3 : qR s ≤ 1 / 2 := not_lt.mp hn
    have h4 := mul_le_mul_of_nonneg_right h3 hc
    linarith

/-! ## The two families of designs -/

theorem slack_nonneg (s : ℕ) (c : ℝ) (h1 : c ≤ 1) : 0 ≤ wu s - c * wu s := by
  have h := mul_le_mul_of_nonneg_right h1 (le_of_lt (wu_pos s))
  linarith

theorem face_norm (s : ℕ) (g : ℝ) :
    ((5 * s + 1 : ℕ) : ℝ) * (4 * (6 * g) + 2 * (8 * (wu s - g)) + 2 * (4 * (wu s - g))) = 1 := by
  have h := wu_mul s
  rw [(cast_four s).2.1]
  first | linarith | grind

theorem joint_norm (s : ℕ) :
    ((5 * s + 1 : ℕ) : ℝ) * (4 * (3 * wu s) + 2 * 0 + 2 * (6 * wu s)) = 1 := by
  have h := wu_mul s
  rw [(cast_four s).2.1]
  first | linarith | grind

/-- Purchase a uniform designated X pair with probability `c`. Otherwise use the unassisted optimum,
a uniform X action with probability 1/3 and a uniform Y action with probability 2/3. -/
noncomputable def faceMix (s : ℕ) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Policy s (Idx (5 * s + 1)) :=
  mix s (4 * (wu s - c * wu s)) (8 * (wu s - c * wu s)) (6 * (c * wu s))
    (mul_nonneg (by norm_num) (slack_nonneg s c h1))
    (mul_nonneg (by norm_num) (slack_nonneg s c h1))
    (mul_nonneg (by norm_num) (mul_nonneg h0 (le_of_lt (wu_pos s))))
    (face_norm s (c * wu s)) false

/-- Purchase a uniform designated Y pair with probability 1/2 and otherwise use a uniform X
action. -/
noncomputable def jointMix (s : ℕ) : Policy s (Idx (5 * s + 1)) :=
  mix s (6 * wu s) 0 (3 * wu s) (mul_nonneg (by norm_num) (le_of_lt (wu_pos s))) (le_refl 0)
    (mul_nonneg (by norm_num) (le_of_lt (wu_pos s))) (joint_norm s) true

theorem face_alg (S w c : ℝ) :
    4 * (w - c * w) * (4 * S + 1) + 8 * (w - c * w) * (5 * S + 1)
        + 4 * (6 * (c * w)) * (4 * S + 1)
      = (1 - c) * (4 * w * (14 * S + 3)) + c * (24 * w * (4 * S + 1)) ∧
    4 * (w - c * w) * (8 * S + 1) + 8 * (w - c * w) * (3 * S + 1)
        + 4 * (6 * (c * w)) * (4 * S + 1)
      = (1 - c) * (4 * w * (14 * S + 3)) + c * (24 * w * (4 * S + 1)) := by
  refine ⟨?_, ?_⟩
  · first | linarith | grind
  · first | linarith | grind

/-- The face designs interpolate between the unassisted and the full-purchase value in every
state. -/
theorem faceMix_value (s : ℕ) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (x : World s) :
    value (faceMix s c h0 h1) x = (1 - c) * freeVal s + c * topVal s := by
  have c4 := (cast_four s).1
  have c5 := (cast_four s).2.1
  have c8 := (cast_four s).2.2.1
  have c3 := (cast_four s).2.2.2
  have al := face_alg (s : ℝ) (wu s) c
  refine (mix_value s _ _ _ _ _ _ _ false x).trans ?_
  rw [freeVal_units s, topVal_units s]
  rcases class_counts s x with hx | hx
  · rw [hx.1, hx.2.1, hx.2.2.1, c4, c5]
    exact al.1
  · rw [hx.1, hx.2.1, hx.2.2.1, c8, c3, c4]
    exact al.2

theorem faceMix_full (s : ℕ) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (x : World s) :
    full (faceMix s c h0 h1) (faceMix s c h0 h1).2.2.2.2 x = topVal s := by
  have c4 := (cast_four s).1
  have k : (∑ i : Fin (5 * s + 1),
      RefitWitness.pt (x.1 (false, i, false) || x.1 (false, i, true))) = 4 * s + 1 := by
    rcases class_counts s x with hx | hx
    · exact hx.2.2.1
    · exact hx.2.2.1
  refine (mix_full s _ _ _ _ _ _ _ false x).trans ?_
  rw [topVal_units s, k, c4]
  first | linarith | grind

theorem faceMix_rate (s : ℕ) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    rate (faceMix s c h0 h1) = c := by
  have h := wu_mul s
  have k : c * (24 * (5 * (s : ℝ) + 1) * wu s) = c * 1 := by rw [h]
  refine (mix_rate s _ _ _ _ _ _ _ false).trans ?_
  rw [(cast_four s).2.1]
  first | linarith | grind

theorem free_reaches (s : ℕ) : Reaches (faceMix s 0 (le_refl 0) zero_le_one) (freeVal s) := by
  intro x
  have h := faceMix_value s 0 (le_refl 0) zero_le_one x
  rw [h]
  linarith

theorem face_level (s : ℕ) : (1 - qR s) * freeVal s + qR s * topVal s = target s := by
  have h := qR_mul s
  have k : wu s * (qR s * (20 * (s : ℝ) + 6)) = wu s * (14 * (s : ℝ) + 3) := by rw [h]
  rw [freeVal_units s, topVal_units s, target_units s]
  first | linarith | grind

theorem faceMix_target (s : ℕ) :
    Reaches (faceMix s (qR s) (qR_nonneg s) (qR_le_one s)) (target s) := fun x =>
  le_of_eq ((faceMix_value s (qR s) (qR_nonneg s) (qR_le_one s) x).trans (face_level s)).symm

theorem jointMix_value (s : ℕ) (x : World s) : value (jointMix s) x = target s := by
  have c4 := (cast_four s).1
  have c5 := (cast_four s).2.1
  have c8 := (cast_four s).2.2.1
  have c3 := (cast_four s).2.2.2
  refine (mix_value s _ _ _ _ _ _ _ true x).trans ?_
  rw [target_units s]
  rcases class_counts s x with hx | hx
  · rw [hx.1, hx.2.1, hx.2.2.2, c4, c5]
    first | linarith | grind
  · rw [hx.1, hx.2.1, hx.2.2.2, c8, c3]
    first | linarith | grind

theorem jointMix_reaches (s : ℕ) : Reaches (jointMix s) (target s) := fun x =>
  le_of_eq (jointMix_value s x).symm

theorem jointMix_rate (s : ℕ) : rate (jointMix s) = 1 / 2 := by
  have h := wu_mul s
  refine (mix_rate s _ _ _ _ _ _ _ true).trans ?_
  rw [(cast_four s).2.1]
  first | linarith | grind

/-- The value `1 - e` is attained under full purchase. -/
theorem top_feasible (s : ℕ) : FullFeasible s (topVal s) :=
  ⟨Idx (5 * s + 1), inferInstance, faceMix s 0 (le_refl 0) zero_le_one,
    fun x => le_of_eq (faceMix_full s 0 (le_refl 0) zero_le_one x).symm⟩

/-! ## Averaging a policy over the two classes -/

theorem mass_pt {I : Type} [Fintype I] (w : I → ℝ) (buy : I → Bool) :
    CalibrationDecision.mass w buy = ∑ i, w i * ((RefitWitness.pt (buy i) : ℕ) : ℝ) := by
  unfold CalibrationDecision.mass
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases buy i <;> simp [RefitWitness.pt]

/-- At purchase rate zero no atom of positive weight purchases. -/
theorem unpaid_of_zero {I : Type} [Fintype I] (w : I → ℝ) (buy : I → Bool)
    (hw : ∀ i, 0 ≤ w i) (h0 : CalibrationDecision.mass w buy = 0) (i : I) (hi : 0 < w i) :
    ¬ buy i = true := by
  intro hb
  have hn : ∀ j : I, 0 ≤ w j * ((RefitWitness.pt (buy j) : ℕ) : ℝ) :=
    fun j => mul_nonneg (hw j) (Nat.cast_nonneg _)
  have key : ∀ f : I → ℝ, (∀ j, 0 ≤ f j) → f i ≤ ∑ j, f j :=
    fun f hf => Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  have hle : w i * ((RefitWitness.pt (buy i) : ℕ) : ℝ)
      ≤ ∑ j, w j * ((RefitWitness.pt (buy j) : ℕ) : ℝ) :=
    key (fun j => w j * ((RefitWitness.pt (buy j) : ℕ) : ℝ)) hn
  have one : ((RefitWitness.pt true : ℕ) : ℝ) = 1 := by simp [RefitWitness.pt]
  rw [← mass_pt w buy, h0, hb, one] at hle
  linarith

theorem half_sum {I : Type} [Fintype I] (w a b : I → ℝ) :
    ∑ i, w i * ((a i + b i) / 2) = ((∑ i, w i * a i) + ∑ i, w i * b i) / 2 := by
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => half_mix (w i) (a i) (b i))

theorem six_sum {I : Type} [Fintype I] (w a b : I → ℝ) :
    ∑ i, w i * ((5 * a i + b i) / 6) = (5 * (∑ i, w i * a i) + ∑ i, w i * b i) / 6 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => six_mix (w i) (a i) (b i))

theorem half_cap {I : Type} [Fintype I] (w a b : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (v y : ℝ) (hL : v ≤ ∑ i, w i * a i) (hH : v ≤ ∑ i, w i * b i)
    (cap : ∀ i, (a i + b i) / 2 ≤ y) : v ≤ y := by
  have h1 : ∑ i, w i * ((a i + b i) / 2) ≤ y :=
    RefitWitness.avg_le w (fun i => (a i + b i) / 2) hw total y cap
  rw [half_sum w a b] at h1
  linarith

theorem six_dual {I : Type} [Fintype I] (w a b : I → ℝ) (buy : I → Bool) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (t x y : ℝ) (hL : t ≤ ∑ i, w i * a i) (hH : t ≤ ∑ i, w i * b i)
    (cap : ∀ i, 0 < w i → (5 * a i + b i) / 6 ≤ if buy i then y else x) :
    t ≤ (1 - CalibrationDecision.mass w buy) * x + CalibrationDecision.mass w buy * y := by
  have h1 : ∑ i, w i * ((5 * a i + b i) / 6)
      ≤ (1 - CalibrationDecision.mass w buy) * x + CalibrationDecision.mass w buy * y :=
    RefitWitness.support_dual w (fun i => (5 * a i + b i) / 6) buy hw total x y cap
  rw [six_sum w a b] at h1
  linarith

/-- Action rule of atom `i`: its decoder when it purchases and its unpaid action otherwise. -/
def act {s : ℕ} {I : Type} [Fintype I] (p : Policy s I) (i : I) (q : Bool) : Act (5 * s + 1) :=
  cond (p.2.1 i) (p.2.2.2.2 i q) (p.2.2.2.1 i)

/-- Average success of atom `i` over the L states. -/
noncomputable def avgL {s : ℕ} {I : Type} [Fintype I] (p : Policy s I) (i : I) : ℝ :=
  askAvg (IsL s) (fun x => p.2.2.1 i (inL s x)) (act p i)

/-- Average success of atom `i` over the H states. -/
noncomputable def avgH {s : ℕ} {I : Type} [Fintype I] (p : Policy s I) (i : I) : ℝ :=
  askAvg (IsH s) (fun x => p.2.2.1 i (inH s x)) (act p i)

theorem act_free {s : ℕ} {I : Type} [Fintype I] (p : Policy s I) (i : I)
    (hb : p.2.1 i = false) : act p i = fun _ => p.2.2.2.1 i :=
  funext (fun q => congrArg (fun b : Bool => cond b (p.2.2.2.2 i q) (p.2.2.2.1 i)) hb)

/-- Dual bound for a policy under the prior `(5 L + H) / 6`. -/
theorem policy_dual (s : ℕ) {I : Type} [Fintype I] (p : Policy s I) (t x y : ℝ)
    (hp : Reaches p t)
    (cap : ∀ i, 0 < p.1.1 i → (5 * avgL p i + avgH p i) / 6 ≤ if p.2.1 i then y else x) :
    t ≤ (1 - rate p) * x + rate p * y := by
  have nL := nonempty_L s
  have nH := nonempty_H s
  have hL : t ≤ ∑ i, p.1.1 i * avgL p i :=
    class_avg (IsL s) p.1.1 (fun i z => p.2.2.1 i (inL s z)) (act p) t (fun z => hp (inL s z))
  have hH : t ≤ ∑ i, p.1.1 i * avgH p i :=
    class_avg (IsH s) p.1.1 (fun i z => p.2.2.1 i (inH s z)) (act p) t (fun z => hp (inH s z))
  exact six_dual p.1.1 (avgL p) (avgH p) p.2.1 (policy_nonneg p) (policy_total p) t x y hL hH cap

theorem atom_free (s : ℕ) {I : Type} [Fintype I] (p : Policy s I) (i : I)
    (hb : p.2.1 i = false) : (5 * avgL p i + avgH p i) / 6 ≤ freeVal s := by
  have e := act_free p i hb
  unfold avgL avgH
  rw [e]
  exact single_D s (fun x => p.2.2.1 i (inL s x)) (fun x => p.2.2.1 i (inH s x)) (p.2.2.2.1 i)

/-! ## Game-level upper and lower bounds -/

/-- No question lottery with any decoder guarantees more than `1 - e`. -/
theorem game_full_upper (s : ℕ) (hs : 1 ≤ s) {I : Type} [Fintype I] (p : Policy s I)
    (d : I → Bool → Act (5 * s + 1)) (v : ℝ) (hv : ∀ x : World s, v ≤ full p d x) :
    v ≤ topVal s := by
  have nL := nonempty_L s
  have nH := nonempty_H s
  have hL : v ≤ ∑ i, p.1.1 i * askAvg (IsL s) (fun x => p.2.2.1 i (inL s x)) (d i) :=
    class_avg (IsL s) p.1.1 (fun i x => p.2.2.1 i (inL s x)) d v (fun x => hv (inL s x))
  have hH : v ≤ ∑ i, p.1.1 i * askAvg (IsH s) (fun x => p.2.2.1 i (inH s x)) (d i) :=
    class_avg (IsH s) p.1.1 (fun i x => p.2.2.1 i (inH s x)) d v (fun x => hv (inH s x))
  exact half_cap p.1.1 (fun i => askAvg (IsL s) (fun x => p.2.2.1 i (inL s x)) (d i))
    (fun i => askAvg (IsH s) (fun x => p.2.2.1 i (inH s x)) (d i))
    (policy_nonneg p) (policy_total p) v (topVal s) hL hH
    (fun i => full_R_cap s hs (fun x => p.2.2.1 i (inL s x)) (fun x => p.2.2.1 i (inH s x)) (d i))

theorem full_opt (s : ℕ) (hs : 1 ≤ s) (v : ℝ) (hv : FullFeasible s v) : v ≤ topVal s := by
  obtain ⟨J, hJ, p, hp⟩ := hv
  exact game_full_upper s hs p p.2.2.2.2 v hp

/-- Without purchase no policy guarantees more than `(3 - e) / 6`. -/
theorem game_free_upper (s : ℕ) {I : Type} [Fintype I] (p : Policy s I) (v : ℝ)
    (h0 : rate p = 0) (hp : Reaches p v) : v ≤ freeVal s := by
  have cap : ∀ i, 0 < p.1.1 i →
      (5 * avgL p i + avgH p i) / 6 ≤ if p.2.1 i then (0 : ℝ) else freeVal s := by
    intro i hi
    have hb := unpaid_of_zero p.1.1 p.2.1 (policy_nonneg p) h0 i hi
    rw [if_neg hb]
    exact atom_free s p i (flip_eq true (p.2.1 i) hb)
  have h := policy_dual s p v (freeVal s) 0 hp cap
  rw [h0] at h
  linarith

theorem game_joint_lower (s : ℕ) (hs : 1 ≤ s) {I : Type} [Fintype I] (p : Policy s I)
    (hp : Reaches p (target s)) : 1 / 2 ≤ rate p :=
  family_joint_lower s hs p.1.1 (policy_nonneg p) (policy_total p) p.2.1
    (fun i x => p.2.2.1 i (inL s x)) (fun i x => p.2.2.1 i (inH s x)) p.2.2.2.1 p.2.2.2.2
    (fun x => hp (inL s x)) (fun x => hp (inH s x))

/-- `Q` has positive weight in some question lottery that is optimal under full purchase. -/
def FaceQuestion (s : ℕ) (Q : World s → Bool) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : Policy s J) (d : J → Bool → Act (5 * s + 1)) (j : J),
    (∀ x : World s, topVal s ≤ full p d x) ∧ 0 < p.1.1 j ∧ p.2.2.1 j = Q

/-- Every decoder on a question from the union of the optimal supports averages at most `1 - e`
under the prior `(5 L + H) / 6`. -/
theorem question_D (s : ℕ) (hs : 1 ≤ s) (Q : World s → Bool) (hQ : FaceQuestion s Q)
    (d' : Bool → Act (5 * s + 1)) :
    (5 * askAvg (IsL s) (fun x => Q (inL s x)) d'
      + askAvg (IsH s) (fun x => Q (inH s x)) d') / 6 ≤ topVal s := by
  obtain ⟨J, hJ, p, d, j, hf, hj, hq⟩ := hQ
  rw [← hq]
  obtain ⟨i, u, h0, h1, h2⟩ := family_face_witness s hs p.1.1 (policy_nonneg p) (policy_total p)
    (fun i x => p.2.2.1 i (inL s x)) (fun i x => p.2.2.1 i (inH s x)) d
    (fun x => hf (inL s x)) (fun x => hf (inH s x)) j hj
  exact refit_D_cap s hs (fun x => p.2.2.1 j (inL s x)) (fun x => p.2.2.1 j (inH s x)) (d j) d'
    i u h0 h1 h2

/-- The restricted bound survives arbitrary redistribution. It suffices that every purchased
question of positive weight belongs to the support of some optimal question lottery, where the
lottery may differ between questions. -/
theorem redistribution_lower (s : ℕ) (hs : 1 ≤ s) {I : Type} [Fintype I] (p : Policy s I)
    (hq : ∀ i, 0 < p.1.1 i → p.2.1 i = true → FaceQuestion s (p.2.2.1 i))
    (hp : Reaches p (target s)) : qR s ≤ rate p := by
  have cap : ∀ i, 0 < p.1.1 i →
      (5 * avgL p i + avgH p i) / 6 ≤ if p.2.1 i then topVal s else freeVal s := by
    intro i hi
    by_cases hb : p.2.1 i = true
    · rw [if_pos hb]
      exact question_D s hs (p.2.2.1 i) (hq i hi hb) (act p i)
    · rw [if_neg hb]
      exact atom_free s p i (flip_eq true (p.2.1 i) hb)
  have h := policy_dual s p (target s) (freeVal s) (topVal s) hp cap
  exact rate_arith s (rate p) h

/-- A question lottery is on the optimal face exactly when some decoder guarantees `1 - e`. -/
theorem face_iff (s : ℕ) (hs : 1 ≤ s) {I : Type} [Fintype I] (p : Policy s I) :
    Iff (OnFace p)
      (∃ d : I → Bool → Act (5 * s + 1), ∀ x : World s, topVal s ≤ full p d x) := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨d, hd⟩ := h
    exact ⟨d, hd (topVal s) (top_feasible s)⟩
  · intro h
    obtain ⟨d, hd⟩ := h
    refine ⟨d, ?_⟩
    intro v hv x
    exact le_trans (full_opt s hs v hv) (hd x)

theorem game_face_lower (s : ℕ) (hs : 1 ≤ s) {I : Type} [Fintype I] (p : Policy s I)
    (hf : OnFace p) (hp : Reaches p (target s)) : qR s ≤ rate p := by
  obtain ⟨d, hd⟩ := (face_iff s hs p).mp hf
  exact redistribution_lower s hs p
    (fun i hi _ => ⟨I, inferInstance, p, d, i, hd, hi, rfl⟩) hp

theorem faceMix_onFace (s : ℕ) (hs : 1 ≤ s) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    OnFace (faceMix s c h0 h1) :=
  (face_iff s hs (faceMix s c h0 h1)).mpr
    ⟨(faceMix s c h0 h1).2.2.2.2, fun x => le_of_eq (faceMix_full s c h0 h1 x).symm⟩

/-! ## Exact optima, strict separation and limits -/

/-- Exact optima for every `s ≥ 1`, with `e = s / (5 s + 1)`. The unassisted value is `(3 - e) / 6`
and the full-purchase value is `1 - e`. At target `(3 - e) / 4` the least joint purchase
probability is 1/2, and the least purchase probability on the full-purchase optimal face is
`(14 s + 3) / (20 s + 6)`, which exceeds 1/2. -/
theorem family_optima (s : ℕ) (hs : 1 ≤ s) :
    (FreeFeasible s (freeVal s) ∧ ∀ v : ℝ, FreeFeasible s v → v ≤ freeVal s) ∧
    (FullFeasible s (topVal s) ∧ ∀ v : ℝ, FullFeasible s v → v ≤ topVal s) ∧
    (JointRate s (target s) (1 / 2) ∧ ∀ q : ℝ, JointRate s (target s) q → 1 / 2 ≤ q) ∧
    (FaceRate s (target s) (qR s) ∧ ∀ q : ℝ, FaceRate s (target s) q → qR s ≤ q) ∧
    1 / 2 < qR s := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, qR_half s hs⟩
  · exact ⟨Idx (5 * s + 1), inferInstance, faceMix s 0 (le_refl 0) zero_le_one,
      faceMix_rate s 0 (le_refl 0) zero_le_one, free_reaches s⟩
  · intro v hv
    obtain ⟨I, hI, p, h0, hp⟩ := hv
    exact game_free_upper s p v h0 hp
  · exact top_feasible s
  · intro v hv
    exact full_opt s hs v hv
  · exact ⟨Idx (5 * s + 1), inferInstance, jointMix s, jointMix_reaches s, jointMix_rate s⟩
  · intro q hq
    obtain ⟨I, hI, p, hp, e⟩ := hq
    exact le_to (game_joint_lower s hs p hp) e
  · exact ⟨Idx (5 * s + 1), inferInstance, faceMix s (qR s) (qR_nonneg s) (qR_le_one s),
      faceMix_onFace s hs (qR s) (qR_nonneg s) (qR_le_one s), faceMix_target s,
      faceMix_rate s (qR s) (qR_nonneg s) (qR_le_one s)⟩
  · intro q hq
    obtain ⟨I, hI, p, hf, hp, e⟩ := hq
    exact le_to (game_face_lower s hs p hf hp) e

/-- For every `s ≥ 1` face-restricted designs purchase strictly more than one half, so the joint
rate is not implementable on the optimal face. -/
theorem family_separation (s : ℕ) (hs : 1 ≤ s) :
    (∀ q : ℝ, FaceRate s (target s) q → 1 / 2 < q) ∧
    ¬ (∀ q : ℝ, JointRate s (target s) q → FaceRate s (target s) q) := by
  have sep : ∀ q : ℝ, FaceRate s (target s) q → 1 / 2 < q := fun q hq =>
    lt_of_lt_of_le (qR_half s hs) ((family_optima s hs).2.2.2.1.2 q hq)
  refine ⟨sep, ?_⟩
  intro h
  have hj := (family_optima s hs).2.2.1.1
  exact absurd (sep (1 / 2) (h (1 / 2) hj)) (lt_irrefl _)

/-- The least joint purchase rate at the target. -/
noncomputable def minJoint (s : ℕ) : ℝ := sInf (setOf (JointRate s (target s)))

/-- The least purchase rate at the target over the optimal face. -/
noncomputable def minFace (s : ℕ) : ℝ := sInf (setOf (FaceRate s (target s)))

theorem min_rates (s : ℕ) (hs : 1 ≤ s) : minJoint s = 1 / 2 ∧ minFace s = qR s := by
  have o := family_optima s hs
  have a : IsLeast (setOf (JointRate s (target s))) (1 / 2) :=
    ⟨o.2.2.1.1, fun q hq => o.2.2.1.2 q hq⟩
  have b : IsLeast (setOf (FaceRate s (target s))) (qR s) :=
    ⟨o.2.2.2.1.1, fun q hq => o.2.2.2.1.2 q hq⟩
  exact ⟨a.csInf_eq, b.csInf_eq⟩

theorem ratio_alg (a b r q : ℝ) (hb : 0 < b) (h1 : r * b = a) (h2 : q * (2 * b) = a) :
    q = r * (1 / 2) := by
  have hb0 : b ≠ 0 := by
    intro h0
    linarith
  have e : q * b = r * (1 / 2) * b := by
    first | linarith | grind
  exact mul_right_cancel₀ hb0 e

theorem qR_half_ratio (s : ℕ) :
    qR s = (14 * (s : ℝ) + 3) / (10 * (s : ℝ) + 3) * (1 / 2) := by
  have h := n_pos s
  have hb : (0 : ℝ) < 10 * (s : ℝ) + 3 := by linarith
  have k : 10 * (s : ℝ) + 3 ≠ 0 := by
    intro h0
    linarith
  have e : 14 * (s : ℝ) + 3
      = (14 * (s : ℝ) + 3) / (10 * (s : ℝ) + 3) * (10 * (s : ℝ) + 3) := (div_eq_iff k).mp rfl
  have g : qR s * (2 * (10 * (s : ℝ) + 3)) = 14 * (s : ℝ) + 3 := by
    have m := qR_mul s
    linarith
  exact ratio_alg (14 * (s : ℝ) + 3) (10 * (s : ℝ) + 3)
    ((14 * (s : ℝ) + 3) / (10 * (s : ℝ) + 3)) (qR s) hb e.symm g

theorem qR_ratio (s : ℕ) :
    qR s / (1 / 2) = (14 * (s : ℝ) + 3) / (10 * (s : ℝ) + 3) := by
  have k : (1 / 2 : ℝ) ≠ 0 := by norm_num
  exact (div_eq_iff k).mpr (qR_half_ratio s)

theorem qR_tendsto : Filter.Tendsto qR Filter.atTop (nhds (7 / 10)) := by
  have t := Filter.Tendsto.mul_const (1 / 2 : ℝ) RefitOnlyPrice.fam_ratio_tendsto
  have e : qR = fun s : ℕ => (14 * (s : ℝ) + 3) / (10 * (s : ℝ) + 3) * (1 / 2) :=
    funext qR_half_ratio
  have c : (7 / 10 : ℝ) = 7 / 5 * (1 / 2) := by norm_num
  rw [e, c]
  exact t

theorem qR_ratio_tendsto :
    Filter.Tendsto (fun s : ℕ => qR s / (1 / 2)) Filter.atTop (nhds (7 / 5)) := by
  have e : (fun s : ℕ => qR s / (1 / 2))
      = fun s : ℕ => (14 * (s : ℝ) + 3) / (10 * (s : ℝ) + 3) := funext qR_ratio
  rw [e]
  exact RefitOnlyPrice.fam_ratio_tendsto

/-- The least face-restricted purchase rates tend to 7/10, and their ratios to the least joint
rates tend to 7/5. -/
theorem family_rate_limits :
    Filter.Tendsto minFace Filter.atTop (nhds (7 / 10)) ∧
    Filter.Tendsto (fun s : ℕ => minFace s / minJoint s) Filter.atTop (nhds (7 / 5)) := by
  refine ⟨Filter.Tendsto.congr' ?_ qR_tendsto, Filter.Tendsto.congr' ?_ qR_ratio_tendsto⟩
  · exact (Filter.eventually_ge_atTop 1).mono (fun s hs => (min_rates s hs).2.symm)
  · refine (Filter.eventually_ge_atTop 1).mono (fun s hs => ?_)
    have e := min_rates s hs
    have g : qR s / (1 / 2) = minFace s / minJoint s := by rw [e.1, e.2]
    exact g

/-! ## Arbitrary shared randomness -/

/-- Reduction of a random plan with finitely many values to a finite lottery. It preserves the
purchase rate, every statewise success and every full-purchase success with a second decoder. -/
theorem family_law_policy {Ω P : Type} [MeasurableSpace Ω] [Fintype P]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → P)
    (hf : ∀ y : P, MeasurableSet (setOf (fun a => f a = y))) (s : ℕ)
    (buy : P → Bool) (ask : P → World s → Bool) (free : P → Act (5 * s + 1))
    (dec d : P → Bool → Act (5 * s + 1)) :
    ∃ p : Policy s P, rate p = RefitWitness.prob μ (fun a => buy (f a)) ∧
      (∀ x : World s, value p x = RefitWitness.prob μ
        (fun a => x.1 (cond (buy (f a)) (dec (f a) (ask (f a) x)) (free (f a))))) ∧
      ∀ x : World s, full p d x
        = RefitWitness.prob μ (fun a => x.1 (d (f a) (ask (f a) x))) := by
  refine ⟨⟨⟨fun y => (μ (setOf (fun a => f a = y))).toReal, fun _ => ENNReal.toReal_nonneg,
    RefitWitness.law_total μ f hf⟩, buy, ask, free, dec⟩, ?_, ?_, ?_⟩
  · exact (mass_pt (fun y => (μ (setOf (fun a => f a = y))).toReal) buy).trans
      (RefitWitness.law_weights μ f hf buy).symm
  · exact fun x => (RefitWitness.law_weights μ f hf
      (fun y => x.1 (cond (buy y) (dec y (ask y x)) (free y)))).symm
  · exact fun x => (RefitWitness.law_weights μ f hf (fun y => x.1 (d y (ask y x)))).symm

/-- The three family bounds on any probability space, for plan components that are functions of one
random element with finitely many values. -/
theorem family_randomness (s : ℕ) (hs : 1 ≤ s) {Ω P : Type} [MeasurableSpace Ω] [Fintype P]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → P)
    (hf : ∀ y : P, MeasurableSet (setOf (fun a => f a = y)))
    (buy : P → Bool) (ask : P → World s → Bool) (free : P → Act (5 * s + 1))
    (dec d : P → Bool → Act (5 * s + 1)) :
    (∀ v : ℝ, (∀ x : World s,
        v ≤ RefitWitness.prob μ (fun a => x.1 (d (f a) (ask (f a) x)))) → v ≤ topVal s) ∧
    ((∀ x : World s, target s ≤ RefitWitness.prob μ
        (fun a => x.1 (cond (buy (f a)) (dec (f a) (ask (f a) x)) (free (f a))))) →
      1 / 2 ≤ RefitWitness.prob μ (fun a => buy (f a)) ∧
      ((∀ x : World s,
          topVal s ≤ RefitWitness.prob μ (fun a => x.1 (d (f a) (ask (f a) x)))) →
        qR s ≤ RefitWitness.prob μ (fun a => buy (f a)))) := by
  obtain ⟨p, hr, hv, hd⟩ := family_law_policy μ f hf s buy ask free dec d
  refine ⟨fun v h => ?_, fun h => ?_⟩
  · exact game_full_upper s hs p d v (fun x => le_to (h x) (hd x).symm)
  · have hp : Reaches p (target s) := fun x => le_to (h x) (hv x).symm
    refine ⟨le_to (game_joint_lower s hs p hp) hr, fun hface => ?_⟩
    have hq : ∀ i, 0 < p.1.1 i → p.2.1 i = true → FaceQuestion s (p.2.2.1 i) := fun i hi _ =>
      ⟨P, inferInstance, p, d, i, fun x => le_to (hface x) (hd x).symm, hi, rfl⟩
    exact le_to (redistribution_lower s hs p hq hp) hr

/-- Purchase bit, question, unpaid action, decoder, and a decoder witnessing optimality of the
question under full purchase. -/
abbrev Plan (s : ℕ) : Type :=
  Bool × (World s → Bool) × Act (5 * s + 1) × (Bool → Act (5 * s + 1)) × (Bool → Act (5 * s + 1))

/-- The family bounds for a random plan with arbitrary dependence between its components. -/
theorem family_plan_randomness (s : ℕ) (hs : 1 ≤ s) {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → Plan s)
    (hf : ∀ y : Plan s, MeasurableSet (setOf (fun a => f a = y))) :
    (∀ v : ℝ, (∀ x : World s,
        v ≤ RefitWitness.prob μ (fun a => x.1 ((f a).2.2.2.2 ((f a).2.1 x)))) → v ≤ topVal s) ∧
    ((∀ x : World s, target s ≤ RefitWitness.prob μ
        (fun a => x.1 (cond (f a).1 ((f a).2.2.2.1 ((f a).2.1 x)) (f a).2.2.1))) →
      1 / 2 ≤ RefitWitness.prob μ (fun a => (f a).1) ∧
      ((∀ x : World s,
          topVal s ≤ RefitWitness.prob μ (fun a => x.1 ((f a).2.2.2.2 ((f a).2.1 x)))) →
        qR s ≤ RefitWitness.prob μ (fun a => (f a).1))) := by
  have iP : Fintype (Plan s) := Fintype.ofFinite (Plan s)
  exact family_randomness s hs μ f hf (fun y : Plan s => y.1) (fun y : Plan s => y.2.1)
    (fun y : Plan s => y.2.2.1) (fun y : Plan s => y.2.2.2.1) (fun y : Plan s => y.2.2.2.2)

end RefitFamily

/-!
# The smallest member of the family

At s = 1 the attained optima of the general game are 1/2 and 17/26, the values of the 24-action
witness. The limit 7/5 of the commitment ratio over the family is `family_rate_limits`.
-/

namespace RefitFamily

/-- The 24-action member of the family has the values stated for the rational witness. -/
theorem family_at_one :
    freeVal 1 = 17 / 36 ∧ topVal 1 = 5 / 6 ∧ target 1 = 17 / 24 ∧
      minJoint 1 = 1 / 2 ∧ minFace 1 = 17 / 26 := by
  have h := min_rates 1 (le_refl 1)
  have c : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  have h1 : freeVal 1 = 17 / 36 := by
    unfold freeVal
    rw [c]
    norm_num
  have h2 : topVal 1 = 5 / 6 := by
    unfold topVal
    rw [c]
    norm_num
  have h3 : target 1 = 17 / 24 := by
    unfold target
    rw [c]
    norm_num
  have h4 : qR 1 = 17 / 26 := by
    unfold qR
    rw [c]
    norm_num
  exact ⟨h1, h2, h3, h.1, Eq.trans h.2 h4⟩

end RefitFamily
