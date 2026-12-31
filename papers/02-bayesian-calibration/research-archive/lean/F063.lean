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
# noisy_refit_transition (partial formalization, Lean 4 with Std only)

Scope. This module proves the deterministic and exact-arithmetic cores of the
written derivation. Parts 1 to 5 are pointwise or scaled-integer
statements. Part 6 adds a finite weighted model (natural-number weights, coupled
private coins) and proves refit sufficiency and the classwise noise bound in it.
Part 7 uses real weights and defines C(b), F and R_delta(b) as infima. Part 6 states
the equality of achievable levels instead.

Scaling convention. A probability or rate x is represented by the integer
N * x for a common positive denominator N. A product of two such quantities
is therefore scaled by N * N.
-/

namespace NoisyRefit

/-- Local positive-branch rule for conditionals, independent of library renaming. -/
theorem if_pos {c : Prop} {inst : Decidable c} (hc : c) {β : Type} {t e : β} :
    (if c then t else e) = t := by
  first
    | simp [hc]
    | exact ite_eq_left hc

/-- Local negative-branch rule for conditionals, independent of library renaming. -/
theorem if_neg {c : Prop} {inst : Decidable c} (hc : ¬ c) {β : Type} {t e : β} :
    (if c then t else e) = e := by
  first
    | simp [hc]
    | exact ite_eq_right hc

/-! ## Part 1. Recolouring core of the compatibility theorem (Sections 2 and 4) -/

theorem bool_ne_of_true_false {x y : Bool} (hx : x = true) (hy : y = false) : x ≠ y := by
  rw [hx, hy]
  decide

/-- Two edges always form a bipartite graph: one binary colouring separates both
pairs of distinct labels. -/
theorem exists_common_coloring {α : Type} [DecidableEq α] (a b c d : α)
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ f : α → Bool, f a ≠ f b ∧ f c ≠ f d := by
  by_cases hca : c = a
  · have h1 : decide (a = a) = true := decide_eq_true rfl
    have h2 : decide (b = a) = false := decide_eq_false (fun h => hab h.symm)
    have h3 : decide (c = a) = true := decide_eq_true hca
    have h4 : decide (d = a) = false :=
      decide_eq_false (fun h => hcd (hca.trans h.symm))
    exact ⟨fun x => decide (x = a), bool_ne_of_true_false h1 h2,
      bool_ne_of_true_false h3 h4⟩
  · by_cases hcb : c = b
    · have h1 : decide (a = b) = false := decide_eq_false hab
      have h2 : decide (b = b) = true := decide_eq_true rfl
      have h3 : decide (c = b) = true := decide_eq_true hcb
      have h4 : decide (d = b) = false :=
        decide_eq_false (fun h => hcd (hcb.trans h.symm))
      exact ⟨fun x => decide (x = b), Ne.symm (bool_ne_of_true_false h2 h1),
        bool_ne_of_true_false h3 h4⟩
    · by_cases hda : d = a
      · have h1 : decide (a = a) = true := decide_eq_true rfl
        have h2 : decide (b = a) = false := decide_eq_false (fun h => hab h.symm)
        have h3 : decide (c = a) = false := decide_eq_false hca
        have h4 : decide (d = a) = true := decide_eq_true hda
        exact ⟨fun x => decide (x = a), bool_ne_of_true_false h1 h2,
          Ne.symm (bool_ne_of_true_false h4 h3)⟩
      · by_cases hdb : d = b
        · have h1 : decide (a = b) = false := decide_eq_false hab
          have h2 : decide (b = b) = true := decide_eq_true rfl
          have h3 : decide (c = b) = false := decide_eq_false hcb
          have h4 : decide (d = b) = true := decide_eq_true hdb
          exact ⟨fun x => decide (x = b), Ne.symm (bool_ne_of_true_false h2 h1),
            Ne.symm (bool_ne_of_true_false h4 h3)⟩
        · have h1 : decide (a = a ∨ a = c) = true := decide_eq_true (Or.inl rfl)
          have h2 : decide (b = a ∨ b = c) = false :=
            decide_eq_false (fun h => h.elim (fun e => hab e.symm) (fun e => hcb e.symm))
          have h3 : decide (c = a ∨ c = c) = true := decide_eq_true (Or.inr rfl)
          have h4 : decide (d = a ∨ d = c) = false :=
            decide_eq_false (fun h => h.elim (fun e => hda e) (fun e => hcd e.symm))
          exact ⟨fun x => decide (x = a ∨ x = c), bool_ne_of_true_false h1 h2,
            bool_ne_of_true_false h3 h4⟩

/-- Version with possibly degenerate (singleton) decoder ranges: singleton ranges
impose no constraint. -/
theorem exists_weak_coloring {α : Type} [DecidableEq α] (p₁ q₁ p₂ q₂ : α) :
    ∃ c : α → Bool, (p₁ ≠ q₁ → c p₁ ≠ c q₁) ∧ (p₂ ≠ q₂ → c p₂ ≠ c q₂) := by
  by_cases h1 : p₁ = q₁
  · by_cases h2 : p₂ = q₂
    · exact ⟨fun _ => true, fun h => absurd h1 h, fun h => absurd h2 h⟩
    · obtain ⟨c, _, hc⟩ := exists_common_coloring p₂ q₂ p₂ q₂ h2 h2
      exact ⟨c, fun h => absurd h1 h, fun _ => hc⟩
  · by_cases h2 : p₂ = q₂
    · obtain ⟨c, hc, _⟩ := exists_common_coloring p₁ q₁ p₁ q₁ h1 h1
      exact ⟨c, fun _ => hc, fun h => absurd h2 h⟩
    · obtain ⟨c, hc1, hc2⟩ := exists_common_coloring p₁ q₁ p₂ q₂ h1 h2
      exact ⟨c, fun _ => hc1, fun _ => hc2⟩

/-- Redesigned decoder for the common colouring `c` and a decoder range `{p, q}`:
return the endpoint whose colour matches the colour of the response `r`. -/
def recolor {α : Type} (c : α → Bool) (p q : α) (r : α) : α :=
  if c r = c p then p else q

theorem recolor_left {α : Type} (c : α → Bool) (p q : α) : recolor c p q p = p := by
  show (if c p = c p then p else q) = p
  exact if_pos rfl

theorem recolor_right {α : Type} (c : α → Bool) (p q : α)
    (hsep : p ≠ q → c p ≠ c q) : recolor c p q q = q := by
  show (if c q = c p then p else q) = q
  by_cases hc : c q = c p
  · rw [if_pos hc]
    exact Classical.byContradiction (fun hpq => hsep hpq hc.symm)
  · rw [if_neg hc]

/-- If the response equals a label in the decoder range and the colouring separates
the range (when it has two elements), the redesigned decoder returns that label. -/
theorem recolor_correct {α : Type} (c : α → Bool) (p q y : α)
    (hsep : p ≠ q → c p ≠ c q) (hy : y = p ∨ y = q) :
    recolor c p q y = y := by
  cases hy with
  | inl h =>
    rw [h]
    exact recolor_left c p q
  | inr h =>
    rw [h]
    exact recolor_right c p q hsep

theorem range_two {α : Type} (g : Bool → α) (b : Bool) :
    g b = g true ∨ g b = g false := by
  cases b with
  | false => exact Or.inr rfl
  | true => exact Or.inl rfl

/-- Pointwise form of the noiseless compatibility theorem (Section 2, H = Y).
For any realized full-review pair (question f₁, decoder g₁) and scarce pair
(f₂, g₂) there is one common binary question c such that the redesigned
decoders are correct on every label on which the original pair was correct. -/
theorem compatibility_pointwise {α : Type} [DecidableEq α]
    (f₁ f₂ : α → Bool) (g₁ g₂ : Bool → α) :
    ∃ c : α → Bool,
      (∀ y : α, g₁ (f₁ y) = y → recolor c (g₁ true) (g₁ false) y = y) ∧
      (∀ y : α, g₂ (f₂ y) = y → recolor c (g₂ true) (g₂ false) y = y) := by
  obtain ⟨c, h₁, h₂⟩ := exists_weak_coloring (g₁ true) (g₁ false) (g₂ true) (g₂ false)
  refine ⟨c, ?_, ?_⟩
  · intro y hy
    exact recolor_correct c (g₁ true) (g₁ false) y h₁
      ((range_two g₁ (f₁ y)).elim (fun h => Or.inl (hy.symm.trans h))
        (fun h => Or.inr (hy.symm.trans h)))
  · intro y hy
    exact recolor_correct c (g₂ true) (g₂ false) y h₂
      ((range_two g₂ (f₂ y)).elim (fun h => Or.inl (hy.symm.trans h))
        (fun h => Or.inr (hy.symm.trans h)))

/-- Pointwise form of the recolouring step of Section 4: with a noisy response r,
on the event r = y every originally correct decision stays correct. -/
theorem noisy_recoloring_pointwise {α : Type} [DecidableEq α]
    (f₁ f₂ : α → Bool) (g₁ g₂ : Bool → α) :
    ∃ c : α → Bool,
      (∀ y r : α, r = y → g₁ (f₁ r) = y → recolor c (g₁ true) (g₁ false) r = y) ∧
      (∀ y r : α, r = y → g₂ (f₂ r) = y → recolor c (g₂ true) (g₂ false) r = y) := by
  obtain ⟨c, h₁, h₂⟩ := compatibility_pointwise f₁ f₂ g₁ g₂
  refine ⟨c, ?_, ?_⟩
  · intro y r hr hy
    subst hr
    exact h₁ _ hy
  · intro y r hr hy
    subst hr
    exact h₂ _ hy

/-! ## Part 2. One-bit obstructions used in the eight-class example (Section 3) -/

/-- A question that does not separate two noiseless labels cannot identify both.
This is the source of the inequality l ≤ 1 + p. -/
theorem nonseparating_at_most_one {α : Type} (f : α → Bool) (g : Bool → α) (b₁ b₂ : α)
    (hb : b₁ ≠ b₂) (hf : f b₁ = f b₂) : ¬ (g (f b₁) = b₁ ∧ g (f b₂) = b₂) :=
  fun h => hb (h.1.symm.trans ((congrArg g hf).trans h.2))

theorem bool_third (x y z : Bool) : x = y ∨ z = x ∨ z = y := by
  cases x <;> cases y <;> cases z <;> decide

/-- If a question separates b₁ and b₂ and the noiseless label a₂ is decoded
correctly, then one of the responses b₁, b₂ is decoded as a₂. -/
theorem separating_question_costs_noise {α : Type} (f : α → Bool) (g : Bool → α)
    (a₂ b₁ b₂ : α) (hsep : f b₁ ≠ f b₂) (h₂ : g (f a₂) = a₂) :
    g (f b₁) = a₂ ∨ g (f b₂) = a₂ := by
  cases bool_third (f b₁) (f b₂) (f a₂) with
  | inl h => exact absurd h hsep
  | inr h =>
    cases h with
    | inl e => exact Or.inl ((congrArg g e.symm).trans h₂)
    | inr e => exact Or.inr ((congrArg g e.symm).trans h₂)

/-- Consequently one of the two erroneous responses of the noisy label a₁ is not
decoded as a₁: half of its response noise is lost. -/
theorem separating_question_loses_half_noise {α : Type} (f : α → Bool) (g : Bool → α)
    (a₁ a₂ b₁ b₂ : α) (ha : a₁ ≠ a₂) (hsep : f b₁ ≠ f b₂) (h₂ : g (f a₂) = a₂) :
    g (f b₁) ≠ a₁ ∨ g (f b₂) ≠ a₁ :=
  (separating_question_costs_noise f g a₂ b₁ b₂ hsep h₂).elim
    (fun h => Or.inl (fun h' => ha (h'.symm.trans h)))
    (fun h => Or.inr (fun h' => ha (h'.symm.trans h)))

/-! ## Part 3. The explicit questions of the eight-class example -/

inductive Label where
  | A1 | A2 | A3 | A4 | B1 | B2 | B3 | B4
  deriving DecidableEq

/-- Support of the response H given the true label, for any noise level 0 < ε. -/
def responses : Label → List Label
  | Label.A1 => [Label.A1, Label.B1, Label.B2]
  | Label.A3 => [Label.A3, Label.B3, Label.B4]
  | y => [y]

def pairDecoder (x y : Label) : Bool → Label
  | true => x
  | false => y

/-- Question putting the whole response support of A1 on one side. -/
def sideA1 : Label → Bool
  | Label.A1 => true
  | Label.B1 => true
  | Label.B2 => true
  | _ => false

/-- Question putting the whole response support of A3 on one side. -/
def sideA3 : Label → Bool
  | Label.A3 => true
  | Label.B3 => true
  | Label.B4 => true
  | _ => false

def sideA2 : Label → Bool
  | Label.A2 => true
  | _ => false

/-- Slack construction at a₁: A1 with B1 against A2 with B2. -/
def slackA1 : Label → Bool
  | Label.A1 => true
  | Label.B1 => true
  | _ => false

/-- Slack construction at a₂: A3 with B3 against A4 with B4. -/
def slackA3 : Label → Bool
  | Label.A3 => true
  | Label.B3 => true
  | _ => false

/-- At h the odd-indexed pair {A1, A3} is identified on every possible response. -/
theorem h_odd_pair_identified :
    (∀ r ∈ responses Label.A1, pairDecoder Label.A1 Label.A3 (sideA1 r) = Label.A1) ∧
    (∀ r ∈ responses Label.A3, pairDecoder Label.A1 Label.A3 (sideA1 r) = Label.A3) := by
  decide

/-- At h the even-indexed pair {A2, A4} is identified. -/
theorem h_even_pair_identified :
    (∀ r ∈ responses Label.A2, pairDecoder Label.A2 Label.A4 (sideA2 r) = Label.A2) ∧
    (∀ r ∈ responses Label.A4, pairDecoder Label.A2 Label.A4 (sideA2 r) = Label.A4) := by
  decide

/-- Exact full review at a₁: both A labels decoded on all responses, by a question
that does not separate B1 from B2. -/
theorem a1_full_question :
    (∀ r ∈ responses Label.A1, pairDecoder Label.A1 Label.A2 (sideA1 r) = Label.A1) ∧
    (∀ r ∈ responses Label.A2, pairDecoder Label.A1 Label.A2 (sideA1 r) = Label.A2) ∧
    sideA1 Label.B1 = sideA1 Label.B2 := by
  decide

theorem a2_full_question :
    (∀ r ∈ responses Label.A3, pairDecoder Label.A3 Label.A4 (sideA3 r) = Label.A3) ∧
    (∀ r ∈ responses Label.A4, pairDecoder Label.A3 Label.A4 (sideA3 r) = Label.A4) ∧
    sideA3 Label.B3 = sideA3 Label.B4 := by
  decide

/-- Slack construction at a₁: the question separates B1 and B2, the scarce decoder
identifies both B labels, the full decoder identifies A2 and identifies A1 on the
responses A1 and B1 but not on B2. -/
theorem a1_slack_question :
    slackA1 Label.B1 ≠ slackA1 Label.B2 ∧
    pairDecoder Label.B1 Label.B2 (slackA1 Label.B1) = Label.B1 ∧
    pairDecoder Label.B1 Label.B2 (slackA1 Label.B2) = Label.B2 ∧
    pairDecoder Label.A1 Label.A2 (slackA1 Label.A2) = Label.A2 ∧
    pairDecoder Label.A1 Label.A2 (slackA1 Label.A1) = Label.A1 ∧
    pairDecoder Label.A1 Label.A2 (slackA1 Label.B1) = Label.A1 ∧
    pairDecoder Label.A1 Label.A2 (slackA1 Label.B2) = Label.A2 := by
  decide

theorem a2_slack_question :
    slackA3 Label.B3 ≠ slackA3 Label.B4 ∧
    pairDecoder Label.B3 Label.B4 (slackA3 Label.B3) = Label.B3 ∧
    pairDecoder Label.B3 Label.B4 (slackA3 Label.B4) = Label.B4 ∧
    pairDecoder Label.A3 Label.A4 (slackA3 Label.A4) = Label.A4 ∧
    pairDecoder Label.A3 Label.A4 (slackA3 Label.A3) = Label.A3 ∧
    pairDecoder Label.A3 Label.A4 (slackA3 Label.B3) = Label.A3 ∧
    pairDecoder Label.A3 Label.A4 (slackA3 Label.B4) = Label.A4 := by
  decide

/-! ## Part 4. Exact arithmetic of the eight-class example (scaled integers) -/

/-- Full review: average A success is at most 81/160. Here S is the summed
conditional A success at the a observations (S ≤ 2). -/
theorem full_review_A_bound (N S Abar : Int)
    (hS : S ≤ 2 * N) (hA : 160 * Abar ≤ 79 * N + S) :
    160 * Abar ≤ 81 * N := by
  omega

/-- Eligibility bound. W stands for N * ε * λ, where λ is the average mass of
B-separating questions at the a observations, D for N * δ, m for the worst-class
success of the eligible decoder. Conclusion: ε * λ ≤ 320 * δ. -/
theorem full_review_slack_bound (N S Abar m D W : Int)
    (hA : 160 * Abar ≤ 79 * N + S)
    (hS : 2 * S ≤ 4 * N - W)
    (hm : m ≤ Abar)
    (helig : 81 * N - 160 * D ≤ 160 * m) :
    W ≤ 320 * D := by
  omega

/-- Half-budget upper bound: minimum class success M satisfies
560 M ≤ 246 + 6 p. -/
theorem half_budget_upper_bound (N U V R K L P A B M : Int)
    (hbudget : 79 * U + 66 * V + 15 * R ≤ 80 * N)
    (hslots : K + L ≤ N + R)
    (hsepB : L ≤ N + P)
    (hthin : P ≤ R)
    (hA : 320 * A ≤ 79 * (N + U) + 2 * K)
    (hB : 240 * B ≤ 66 * (N + V) + 21 * L)
    (hMA : M ≤ A) (hMB : M ≤ B) :
    560 * M ≤ 246 * N + 6 * P := by
  omega

/-- Without the eligibility restriction (p ≤ 1): success at most 9/20. -/
theorem unrestricted_half_budget_bound (N U V R K L P A B M : Int)
    (hbudget : 79 * U + 66 * V + 15 * R ≤ 80 * N)
    (hslots : K + L ≤ N + R)
    (hsepB : L ≤ N + P)
    (hthin : P ≤ R)
    (hA : 320 * A ≤ 79 * (N + U) + 2 * K)
    (hB : 240 * B ≤ 66 * (N + V) + 21 * L)
    (hMA : M ≤ A) (hMB : M ≤ B)
    (hP : P ≤ N) :
    20 * M ≤ 9 * N := by
  omega

/-- Exact refitting (no B-separating mass available, p ≤ 0): success at most 123/280. -/
theorem exact_refit_half_budget_bound (N U V R K L P A B M : Int)
    (hbudget : 79 * U + 66 * V + 15 * R ≤ 80 * N)
    (hslots : K + L ≤ N + R)
    (hsepB : L ≤ N + P)
    (hthin : P ≤ R)
    (hA : 320 * A ≤ 79 * (N + U) + 2 * K)
    (hB : 240 * B ≤ 66 * (N + V) + 21 * L)
    (hMA : M ≤ A) (hMB : M ≤ B)
    (hP : P ≤ 0) :
    280 * M ≤ 123 * N := by
  omega

/-- Refit with slack: purchased separating mass P is bounded by the lottery mass
Lam, which is bounded by T = N * min(1, 320 δ / ε). -/
theorem slack_refit_half_budget_bound (N U V R K L P A B M Lam T : Int)
    (hbudget : 79 * U + 66 * V + 15 * R ≤ 80 * N)
    (hslots : K + L ≤ N + R)
    (hsepB : L ≤ N + P)
    (hthin : P ≤ R)
    (hA : 320 * A ≤ 79 * (N + U) + 2 * K)
    (hB : 240 * B ≤ 66 * (N + V) + 21 * L)
    (hMA : M ≤ A) (hMB : M ≤ B)
    (hlot : P ≤ Lam) (hLam : Lam ≤ T) :
    560 * M ≤ 246 * N + 6 * T := by
  omega

/-- Unrestricted attaining policy r = 1, u = 65/79, v = 0 (cross-multiplied):
budget exhausted, A success (79 + 65)/320 = 9/20, B success 14/80 + 22/80 = 9/20. -/
theorem unrestricted_policy_arithmetic :
    (79 * 65 + 66 * 0 + 15 * 79 : Int) = 80 * 79 ∧
    ((79 + 65) * 20 : Int) = 9 * 320 ∧
    ((14 + 22) * 20 : Int) = 9 * 80 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Exact-refit attaining policy r = 0, u = 431/553, v = 43/154 (cross-multiplied):
budget exhausted, A success (79/320)(1 + u) = 123/280,
B success 7/80 + (22/80)(1 + v) = 123/280. -/
theorem exact_refit_policy_arithmetic :
    (79 * 431 * 154 + 66 * 43 * 553 : Int) = 80 * (553 * 154) ∧
    (79 * (553 + 431) * 280 : Int) = 123 * (320 * 553) ∧
    ((7 * 154 + 22 * (154 + 43)) * 280 : Int) = 123 * (80 * 154) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Slack construction at h. Qo, Qe are the lottery masses of the odd-indexed and
even-indexed A pairs (1/2 + ε/316 and 1/2 - ε/316), e = N * ε, and So, Se are the
full-review successes of odd and even A labels. All equal 81/160 - ε/320. -/
theorem slack_construction_arithmetic (N e Qo Qe So Se : Int)
    (hQo : 632 * Qo = 316 * N + 2 * e)
    (hQe : 632 * Qe = 316 * N - 2 * e)
    (hSo : 160 * So = 158 * Qo + 2 * N - e)
    (hSe : 160 * Se = 158 * Qe + 2 * N) :
    320 * So = 162 * N - e ∧ 320 * Se = 162 * N - e ∧ Qo + Qe = N := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Both pair masses of the slack lottery cover the scarce mass u/2 = 65/158. -/
theorem slack_construction_thinning (N e Qo Qe : Int)
    (hN : 0 ≤ N) (he0 : 0 ≤ e) (he1 : e ≤ N)
    (hQo : 632 * Qo = 316 * N + 2 * e)
    (hQe : 632 * Qe = 316 * N - 2 * e) :
    65 * N ≤ 158 * Qo ∧ 65 * N ≤ 158 * Qe := by
  refine ⟨?_, ?_⟩ <;> omega

/-- Gap formula. Sc is the unrestricted success 9/20; Sr is the success of the
mixture with weight T/N on the slack construction (252/560) and the rest on the
exact-refit construction (246/560). The gap is (3/280)(1 - T/N). -/
theorem gap_formula (N T Sc Sr : Int)
    (hc : 20 * Sc = 9 * N)
    (hr : 560 * Sr = 252 * T + 246 * (N - T)) :
    280 * (Sc - Sr) = 3 * (N - T) := by
  omega

/-- Free baseline accuracy 195/640 and its comparison with the class successes
123/280, 9/20 and 81/160 minus at most 1/320 of the attaining policies. -/
theorem mean_safeguard_arithmetic :
    (79 + 28 + 88 : Int) = 195 ∧
    (195 * 280 : Int) < 123 * 640 ∧
    (195 * 20 : Int) < 9 * 640 ∧
    (195 * 320 : Int) < (162 - 1) * 640 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Part 5. Safeguard repair algebra (Section 4)

Mixing weights are mu : eps (unnormalized), i.e. theta = eps / (mu + eps). -/

/-- Mean error after the repair: if the recoloured rule has mean error at most
G + eps and the free rule at most G - mu, the mixture has mean error at most G. -/
theorem safeguard_mean (G eps mu E1 E0 : Int) (hmu : 0 ≤ mu) (heps : 0 ≤ eps)
    (h1 : E1 ≤ G + eps) (h0 : E0 ≤ G - mu) :
    mu * E1 + eps * E0 ≤ (mu + eps) * G := by
  have h0' : E0 + mu ≤ G := by omega
  have a1 : mu * E1 ≤ mu * (G + eps) := Int.mul_le_mul_of_nonneg_left h1 hmu
  have a0 : eps * (E0 + mu) ≤ eps * G := Int.mul_le_mul_of_nonneg_left h0' heps
  rw [Int.mul_add mu G eps] at a1
  rw [Int.mul_add eps E0 mu, Int.mul_comm eps mu] at a0
  rw [Int.add_mul mu eps G]
  omega

/-- Classwise error after the repair: with d = mu + T0 - T, the mixture error is
at most T + eps * d / (mu + eps) = T + L(T). -/
theorem safeguard_worst (T T0 eps mu d e1 e0 : Int) (hmu : 0 ≤ mu) (heps : 0 ≤ eps)
    (hd : d + T = mu + T0) (h1 : e1 ≤ T + eps) (h0 : e0 ≤ T0) :
    mu * e1 + eps * e0 ≤ (mu + eps) * T + eps * d := by
  have a1 : mu * e1 ≤ mu * (T + eps) := Int.mul_le_mul_of_nonneg_left h1 hmu
  have a0 : eps * e0 ≤ eps * T0 := Int.mul_le_mul_of_nonneg_left h0 heps
  have a2 : eps * (d + T) = eps * (mu + T0) := by rw [hd]
  rw [Int.mul_add mu T eps] at a1
  rw [Int.mul_add eps d T, Int.mul_add eps mu T0, Int.mul_comm eps mu] at a2
  rw [Int.add_mul mu eps T]
  omega

/-! ## Part 6. Finite weighted model with coupled private coins (Sections 2 and 4)

Weights are natural numbers, i.e. probabilities times a common denominator. For a
label y, `obs y` lists weighted (observation, response) pairs, so the dependence
between M and H given Y is arbitrary. `coin` is the law of the private coins. It
does not depend on the instance and is shared by the coupled full-review and
scarce policies. A policy is a family of deterministic plans indexed by the
observation and the coin. -/

/-- Weighted sum of `v` over a finite list of (weight, point) pairs. -/
def wsum {β : Type} (v : β → Nat) : List (Prod Nat β) → Nat
  | List.nil => 0
  | List.cons wx t => wx.1 * v wx.2 + wsum v t

theorem wsum_le {β : Type} (v v' : β → Nat) (h : ∀ x : β, v x ≤ v' x) :
    ∀ l : List (Prod Nat β), wsum v l ≤ wsum v' l
  | List.nil => Nat.le_refl 0
  | List.cons wx t => by
    show wx.1 * v wx.2 + wsum v t ≤ wx.1 * v' wx.2 + wsum v' t
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl wx.1) (h wx.2)) (wsum_le v v' h t)

theorem wsum_add {β : Type} (v u : β → Nat) :
    ∀ l : List (Prod Nat β), wsum (fun x => v x + u x) l = wsum v l + wsum u l
  | List.nil => (Nat.add_zero 0).symm
  | List.cons wx t => by
    show wx.1 * (v wx.2 + u wx.2) + wsum (fun x => v x + u x) t
      = (wx.1 * v wx.2 + wsum v t) + (wx.1 * u wx.2 + wsum u t)
    have ih : wsum (fun x => v x + u x) t = wsum v t + wsum u t := wsum_add v u t
    have hm : wx.1 * (v wx.2 + u wx.2) = wx.1 * v wx.2 + wx.1 * u wx.2 := by
      rw [Nat.mul_add]
    omega

/-- Additive perturbation passes through a weighted sum. -/
theorem wsum_le_add {β : Type} (s s' e : β → Nat) (h : ∀ x : β, s x ≤ s' x + e x)
    (l : List (Prod Nat β)) : wsum s l ≤ wsum s' l + wsum e l :=
  Nat.le_trans (wsum_le s (fun x => s' x + e x) h l) (Nat.le_of_eq (wsum_add s' e l))

/-- Indicator of a decidable event. -/
def indicator (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem indicator_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    indicator p ≤ indicator q := by
  show (if p then 1 else 0 : Nat) ≤ (if q then 1 else 0 : Nat)
  by_cases hp : p
  · have e1 : (if p then 1 else 0 : Nat) = 1 := if_pos hp
    have e2 : (if q then 1 else 0 : Nat) = 1 := if_pos (h hp)
    exact Nat.le_of_eq (e1.trans e2.symm)
  · have e1 : (if p then 1 else 0 : Nat) = 0 := if_neg hp
    exact Nat.le_trans (Nat.le_of_eq e1) (Nat.zero_le _)

theorem indicator_le_one {p : Prop} [Decidable p] : indicator p ≤ 1 := by
  show (if p then 1 else 0 : Nat) ≤ 1
  by_cases hp : p
  · have e1 : (if p then 1 else 0 : Nat) = 1 := if_pos hp
    exact Nat.le_of_eq e1
  · have e1 : (if p then 1 else 0 : Nat) = 0 := if_neg hp
    exact Nat.le_trans (Nat.le_of_eq e1) (Nat.zero_le 1)

theorem indicator_true {p : Prop} [Decidable p] (hp : p) : indicator p = 1 := by
  show (if p then 1 else 0 : Nat) = 1
  exact if_pos hp

/-- Decision of a deterministic plan on the response `r`: purchase flag, question,
reviewed decoder and free output. A full-review plan always purchases. -/
def planOut {α : Type} : Bool → (α → Bool) → (Bool → α) → α → α → α
  | true, f, g, _, r => g (f r)
  | false, _, _, o, _ => o

/-- The redesigned decoder as a function of the purchased bit only. -/
def recolorDec {α : Type} (c : α → Bool) (p q : α) (b : Bool) : α :=
  if b = c p then p else q

theorem recolorDec_eq {α : Type} (c : α → Bool) (p q r : α) :
    recolorDec c p q (c r) = recolor c p q r := rfl

/-- Full-review plan: on the event r = y a correct decision stays correct after
replacing the question by a colouring that separates the decoder range. -/
theorem full_recolor_noisy {α : Type} (c : α → Bool) (f : α → Bool) (g : Bool → α)
    (r y : α) (hsep : g true ≠ g false → c (g true) ≠ c (g false))
    (hr : r = y) (hy : g (f r) = y) :
    recolorDec c (g true) (g false) (c r) = y := by
  have hmem : r = g true ∨ r = g false :=
    (range_two g (f r)).elim (fun h => Or.inl ((hr.trans hy.symm).trans h))
      (fun h => Or.inr ((hr.trans hy.symm).trans h))
  have key : recolor c (g true) (g false) r = r :=
    recolor_correct c (g true) (g false) r hsep hmem
  exact ((recolorDec_eq c (g true) (g false) r).trans key).trans hr

/-- Scarce plan: unassisted decisions are retained, purchased ones are recoloured. -/
theorem plan_recolor_noisy {α : Type} (c : α → Bool) (b : Bool) (f : α → Bool)
    (g : Bool → α) (o r y : α)
    (hsep : g true ≠ g false → c (g true) ≠ c (g false))
    (hr : r = y) (hy : planOut b f g o r = y) :
    planOut b c (recolorDec c (g true) (g false)) o r = y := by
  cases b with
  | false =>
    show o = y
    exact hy
  | true =>
    have hy' : g (f r) = y := hy
    show recolorDec c (g true) (g false) (c r) = y
    exact full_recolor_noisy c f g r y hsep hr hy'

/-- One common question at every observation and coin, separating the decoder
ranges of both coupled policies. -/
theorem exists_coupled_question {α M W : Type} [DecidableEq α]
    (g1 g2 : M → W → Bool → α) :
    ∃ c : M → W → α → Bool, ∀ (m : M) (w : W),
      (g1 m w true ≠ g1 m w false → c m w (g1 m w true) ≠ c m w (g1 m w false)) ∧
      (g2 m w true ≠ g2 m w false → c m w (g2 m w true) ≠ c m w (g2 m w false)) := by
  refine ⟨fun m w => Classical.choose
    (exists_weak_coloring (g1 m w true) (g1 m w false) (g2 m w true) (g2 m w false)), ?_⟩
  intro m w
  exact Classical.choose_spec
    (exists_weak_coloring (g1 m w true) (g1 m w false) (g2 m w true) (g2 m w false))

/-- Unnormalized success mass of class `y`: `out m w r` is the decision at
observation m, coin w and response r. -/
def classSuccess {α M W : Type} [DecidableEq α] (obs : α → List (Prod Nat (Prod M α)))
    (coin : List (Prod Nat W)) (out : M → W → α → α) (y : α) : Nat :=
  wsum (fun (mh : Prod M α) => wsum (fun (w : W) => indicator (out mh.1 w mh.2 = y)) coin)
    (obs y)

/-- Unnormalized mass of the event H ≠ Y given Y = y, in the same units. -/
def noiseMass {α M W : Type} [DecidableEq α] (obs : α → List (Prod Nat (Prod M α)))
    (coin : List (Prod Nat W)) (y : α) : Nat :=
  wsum (fun (mh : Prod M α) => wsum (fun (_ : W) => indicator (¬ mh.2 = y)) coin) (obs y)

/-- Integration of a pointwise implication valid on the event H = Y: the class
success can drop by at most the mass of H ≠ Y, for arbitrary dependence between
M and H given Y. -/
theorem classSuccess_le_add_noise {α M W : Type} [DecidableEq α]
    (obs : α → List (Prod Nat (Prod M α))) (coin : List (Prod Nat W))
    (out out' : M → W → α → α)
    (H : ∀ (m : M) (w : W) (r y : α), r = y → out m w r = y → out' m w r = y) (y : α) :
    classSuccess obs coin out y ≤ classSuccess obs coin out' y + noiseMass obs coin y := by
  have hpt : ∀ (mh : Prod M α) (w : W),
      indicator (out mh.1 w mh.2 = y)
        ≤ indicator (out' mh.1 w mh.2 = y) + indicator (¬ mh.2 = y) := by
    intro mh w
    by_cases hr : mh.2 = y
    · exact Nat.le_trans (indicator_le (H mh.1 w mh.2 y hr)) (Nat.le_add_right _ _)
    · have h1 : indicator (out mh.1 w mh.2 = y) ≤ 1 := indicator_le_one
      have h2 : indicator (¬ mh.2 = y) = 1 := indicator_true hr
      omega
  have hinner : ∀ mh : Prod M α,
      wsum (fun (w : W) => indicator (out mh.1 w mh.2 = y)) coin
        ≤ wsum (fun (w : W) => indicator (out' mh.1 w mh.2 = y)) coin
          + wsum (fun (_ : W) => indicator (¬ mh.2 = y)) coin := by
    intro mh
    exact wsum_le_add (fun (w : W) => indicator (out mh.1 w mh.2 = y))
      (fun (w : W) => indicator (out' mh.1 w mh.2 = y))
      (fun (_ : W) => indicator (¬ mh.2 = y)) (fun w => hpt mh w) coin
  exact wsum_le_add
    (fun (mh : Prod M α) => wsum (fun (w : W) => indicator (out mh.1 w mh.2 = y)) coin)
    (fun (mh : Prod M α) => wsum (fun (w : W) => indicator (out' mh.1 w mh.2 = y)) coin)
    (fun (mh : Prod M α) => wsum (fun (_ : W) => indicator (¬ mh.2 = y)) coin)
    hinner (obs y)

/-- Coupled recolouring (Sections 2 and 4). For any full-review policy (f1, g1) and
scarce policy (buy, f2, g2, o2) on a common coin space there is one question c per
observation and coin, with redesigned decoders d1, d2, such that both policies
lose at most the noise mass in every class. The scarce policy keeps its purchase
flags and free outputs, and its purchased question is the full-review question. -/
theorem coupled_refit_classwise {α M W : Type} [DecidableEq α]
    (obs : α → List (Prod Nat (Prod M α))) (coin : List (Prod Nat W))
    (f1 : M → W → α → Bool) (g1 : M → W → Bool → α)
    (buy : M → W → Bool) (f2 : M → W → α → Bool) (g2 : M → W → Bool → α)
    (o2 : M → W → α) :
    ∃ c : M → W → α → Bool, ∃ d1 d2 : M → W → Bool → α,
      (∀ y : α, classSuccess obs coin (fun m w r => g1 m w (f1 m w r)) y
          ≤ classSuccess obs coin (fun m w r => d1 m w (c m w r)) y
            + noiseMass obs coin y) ∧
      (∀ y : α,
        classSuccess obs coin
            (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r) y
          ≤ classSuccess obs coin
              (fun m w r => planOut (buy m w) (c m w) (d2 m w) (o2 m w) r) y
            + noiseMass obs coin y) := by
  obtain ⟨c, hc⟩ := exists_coupled_question g1 g2
  refine ⟨c, fun m w => recolorDec (c m w) (g1 m w true) (g1 m w false),
    fun m w => recolorDec (c m w) (g2 m w true) (g2 m w false), ?_, ?_⟩
  · intro y
    exact classSuccess_le_add_noise obs coin
      (fun m w r => g1 m w (f1 m w r))
      (fun m w r => recolorDec (c m w) (g1 m w true) (g1 m w false) (c m w r))
      (fun m w r y' hr hy =>
        full_recolor_noisy (c m w) (f1 m w) (g1 m w) r y' (hc m w).1 hr hy) y
  · intro y
    exact classSuccess_le_add_noise obs coin
      (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r)
      (fun m w r => planOut (buy m w) (c m w)
        (recolorDec (c m w) (g2 m w true) (g2 m w false)) (o2 m w) r)
      (fun m w r y' hr hy =>
        plan_recolor_noisy (c m w) (buy m w) (f2 m w) (g2 m w) (o2 m w) r y'
          (hc m w).2 hr hy) y

/-- Noiseless case (H = Y almost surely): every class success weakly improves. -/
theorem coupled_refit_noiseless {α M W : Type} [DecidableEq α]
    (obs : α → List (Prod Nat (Prod M α))) (coin : List (Prod Nat W))
    (hnoise : ∀ y : α, noiseMass obs coin y = 0)
    (f1 : M → W → α → Bool) (g1 : M → W → Bool → α)
    (buy : M → W → Bool) (f2 : M → W → α → Bool) (g2 : M → W → Bool → α)
    (o2 : M → W → α) :
    ∃ c : M → W → α → Bool, ∃ d1 d2 : M → W → Bool → α,
      (∀ y : α, classSuccess obs coin (fun m w r => g1 m w (f1 m w r)) y
          ≤ classSuccess obs coin (fun m w r => d1 m w (c m w r)) y) ∧
      (∀ y : α,
        classSuccess obs coin
            (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r) y
          ≤ classSuccess obs coin
              (fun m w r => planOut (buy m w) (c m w) (d2 m w) (o2 m w) r) y) := by
  obtain ⟨c, d1, d2, h1, h2⟩ := coupled_refit_classwise obs coin f1 g1 buy f2 g2 o2
  refine ⟨c, d1, d2, ?_, ?_⟩
  · intro y
    have h := h1 y
    have h0 := hnoise y
    omega
  · intro y
    have h := h2 y
    have h0 := hnoise y
    omega

/-- Section 4, recolouring step: if the noise mass of class y is at most E y, both
recoloured policies lose at most E y in class y, and at most the weighted mean of
E in weighted mean success, for any class weights `cls`. -/
theorem coupled_refit_noise_bound {α M W : Type} [DecidableEq α]
    (obs : α → List (Prod Nat (Prod M α))) (coin : List (Prod Nat W))
    (E : α → Nat) (hE : ∀ y : α, noiseMass obs coin y ≤ E y)
    (cls : List (Prod Nat α))
    (f1 : M → W → α → Bool) (g1 : M → W → Bool → α)
    (buy : M → W → Bool) (f2 : M → W → α → Bool) (g2 : M → W → Bool → α)
    (o2 : M → W → α) :
    ∃ c : M → W → α → Bool, ∃ d1 d2 : M → W → Bool → α,
      (∀ y : α, classSuccess obs coin (fun m w r => g1 m w (f1 m w r)) y
          ≤ classSuccess obs coin (fun m w r => d1 m w (c m w r)) y + E y) ∧
      (∀ y : α,
        classSuccess obs coin
            (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r) y
          ≤ classSuccess obs coin
              (fun m w r => planOut (buy m w) (c m w) (d2 m w) (o2 m w) r) y + E y) ∧
      wsum (classSuccess obs coin (fun m w r => g1 m w (f1 m w r))) cls
        ≤ wsum (classSuccess obs coin (fun m w r => d1 m w (c m w r))) cls + wsum E cls ∧
      wsum (classSuccess obs coin
          (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r)) cls
        ≤ wsum (classSuccess obs coin
            (fun m w r => planOut (buy m w) (c m w) (d2 m w) (o2 m w) r)) cls
          + wsum E cls := by
  obtain ⟨c, d1, d2, h1, h2⟩ := coupled_refit_classwise obs coin f1 g1 buy f2 g2 o2
  have k1 : ∀ y : α, classSuccess obs coin (fun m w r => g1 m w (f1 m w r)) y
      ≤ classSuccess obs coin (fun m w r => d1 m w (c m w r)) y + E y := by
    intro y
    have h := h1 y
    have h0 := hE y
    omega
  have k2 : ∀ y : α,
      classSuccess obs coin
          (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r) y
        ≤ classSuccess obs coin
            (fun m w r => planOut (buy m w) (c m w) (d2 m w) (o2 m w) r) y + E y := by
    intro y
    have h := h2 y
    have h0 := hE y
    omega
  exact ⟨c, d1, d2, k1, k2,
    wsum_le_add (classSuccess obs coin (fun m w r => g1 m w (f1 m w r)))
      (classSuccess obs coin (fun m w r => d1 m w (c m w r))) E k1 cls,
    wsum_le_add
      (classSuccess obs coin
        (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r))
      (classSuccess obs coin
        (fun m w r => planOut (buy m w) (c m w) (d2 m w) (o2 m w) r)) E k2 cls⟩

/-- Thinning. At every observation the purchased mass of any set `S` of questions
is dominated by the mass of `S` under the common full-review question lottery. -/
theorem purchased_mass_dominated {α M W : Type} (coin : List (Prod Nat W))
    (buy : M → W → Bool) (c : M → W → α → Bool) (S : (α → Bool) → Bool) (m : M) :
    wsum (fun (w : W) => indicator (buy m w = true ∧ S (c m w) = true)) coin
      ≤ wsum (fun (w : W) => indicator (S (c m w) = true)) coin :=
  wsum_le (fun (w : W) => indicator (buy m w = true ∧ S (c m w) = true))
    (fun (w : W) => indicator (S (c m w) = true))
    (fun (w : W) =>
      indicator_le (fun (h : buy m w = true ∧ S (c m w) = true) => h.2)) coin

/-- A worst-class success floor is preserved when class successes increase. -/
theorem worst_constraint_mono {α : Type} (thr : α → Nat) (s s' : α → Nat)
    (hss : ∀ y : α, s y ≤ s' y) (hs : ∀ y : α, thr y ≤ s y) : ∀ y : α, thr y ≤ s' y :=
  fun y => Nat.le_trans (hs y) (hss y)

/-- A weighted mean success floor (mean-error ceiling) is preserved as well. -/
theorem mean_constraint_mono {α : Type} (cls : List (Prod Nat α)) (G : Nat) (s s' : α → Nat)
    (hss : ∀ y : α, s y ≤ s' y) (hs : G ≤ wsum s cls) : G ≤ wsum s' cls :=
  Nat.le_trans hs (wsum_le s s' hss cls)

/-- Noiseless refit sufficiency in the finite coupled model. `Elig` and `Target`
are arbitrary constraints on the class-success vector that survive weak
increases, `Budget` is an arbitrary constraint on the purchase rule. If some
full-review policy is eligible, a target is achievable by a scarce policy iff it
is achievable by a refitted pair: an eligible full-review policy with question c
and a scarce policy purchasing that same question on a sub-event. -/
theorem noiseless_refit_sufficiency {α M W : Type} [DecidableEq α]
    (obs : α → List (Prod Nat (Prod M α))) (coin : List (Prod Nat W))
    (hnoise : ∀ y : α, noiseMass obs coin y = 0)
    (Elig Target : (α → Nat) → Prop)
    (hE : ∀ s s' : α → Nat, (∀ y : α, s y ≤ s' y) → Elig s → Elig s')
    (hT : ∀ s s' : α → Nat, (∀ y : α, s y ≤ s' y) → Target s → Target s')
    (Budget : (M → W → Bool) → Prop)
    (hfull : ∃ f1 : M → W → α → Bool, ∃ g1 : M → W → Bool → α,
      Elig (classSuccess obs coin (fun m w r => g1 m w (f1 m w r)))) :
    Iff
      (∃ buy : M → W → Bool, ∃ f2 : M → W → α → Bool, ∃ g2 : M → W → Bool → α,
        ∃ o2 : M → W → α,
        Budget buy ∧
        Target (classSuccess obs coin
          (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r)))
      (∃ c : M → W → α → Bool, ∃ d1 : M → W → Bool → α, ∃ buy : M → W → Bool,
        ∃ d2 : M → W → Bool → α, ∃ o2 : M → W → α,
        Elig (classSuccess obs coin (fun m w r => d1 m w (c m w r))) ∧
        Budget buy ∧
        Target (classSuccess obs coin
          (fun m w r => planOut (buy m w) (c m w) (d2 m w) (o2 m w) r))) := by
  refine Iff.intro ?_ ?_
  · intro hs
    obtain ⟨f1, g1, hfull'⟩ := hfull
    obtain ⟨buy, f2, g2, o2, hb, ht⟩ := hs
    obtain ⟨c, d1, d2, h1, h2⟩ :=
      coupled_refit_noiseless obs coin hnoise f1 g1 buy f2 g2 o2
    exact ⟨c, d1, buy, d2, o2,
      hE (classSuccess obs coin (fun m w r => g1 m w (f1 m w r)))
        (classSuccess obs coin (fun m w r => d1 m w (c m w r))) h1 hfull',
      hb,
      hT (classSuccess obs coin
          (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r))
        (classSuccess obs coin
          (fun m w r => planOut (buy m w) (c m w) (d2 m w) (o2 m w) r)) h2 ht⟩
  · intro hr
    obtain ⟨c, _, buy, d2, o2, _, hb, ht⟩ := hr
    exact ⟨buy, c, d2, o2, hb, ht⟩

/-- Concrete form of noiseless refit sufficiency: classwise success floors thrF
(eligibility) and thrT (target), a common weighted mean floor G with class weights
`cls`, and an expected purchase budget B under the observation marginal `marg`. -/
theorem noiseless_refit_levels {α M W : Type} [DecidableEq α]
    (obs : α → List (Prod Nat (Prod M α))) (coin : List (Prod Nat W))
    (hnoise : ∀ y : α, noiseMass obs coin y = 0)
    (cls : List (Prod Nat α)) (G : Nat) (thrF thrT : α → Nat)
    (marg : List (Prod Nat M)) (B : Nat)
    (hfull : ∃ f1 : M → W → α → Bool, ∃ g1 : M → W → Bool → α,
      (∀ y : α, thrF y ≤ classSuccess obs coin (fun m w r => g1 m w (f1 m w r)) y) ∧
      G ≤ wsum (classSuccess obs coin (fun m w r => g1 m w (f1 m w r))) cls) :
    Iff
      (∃ buy : M → W → Bool, ∃ f2 : M → W → α → Bool, ∃ g2 : M → W → Bool → α,
        ∃ o2 : M → W → α,
        wsum (fun (m : M) => wsum (fun (w : W) => indicator (buy m w = true)) coin) marg
          ≤ B ∧
        ((∀ y : α, thrT y ≤ classSuccess obs coin
            (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r) y) ∧
          G ≤ wsum (classSuccess obs coin
            (fun m w r => planOut (buy m w) (f2 m w) (g2 m w) (o2 m w) r)) cls))
      (∃ c : M → W → α → Bool, ∃ d1 : M → W → Bool → α, ∃ buy : M → W → Bool,
        ∃ d2 : M → W → Bool → α, ∃ o2 : M → W → α,
        ((∀ y : α, thrF y ≤ classSuccess obs coin (fun m w r => d1 m w (c m w r)) y) ∧
          G ≤ wsum (classSuccess obs coin (fun m w r => d1 m w (c m w r))) cls) ∧
        wsum (fun (m : M) => wsum (fun (w : W) => indicator (buy m w = true)) coin) marg
          ≤ B ∧
        ((∀ y : α, thrT y ≤ classSuccess obs coin
            (fun m w r => planOut (buy m w) (c m w) (d2 m w) (o2 m w) r) y) ∧
          G ≤ wsum (classSuccess obs coin
            (fun m w r => planOut (buy m w) (c m w) (d2 m w) (o2 m w) r)) cls)) := by
  have hE : ∀ s s' : α → Nat, (∀ y : α, s y ≤ s' y) →
      ((∀ y : α, thrF y ≤ s y) ∧ G ≤ wsum s cls) →
      ((∀ y : α, thrF y ≤ s' y) ∧ G ≤ wsum s' cls) := by
    intro s s' hss hs
    exact ⟨worst_constraint_mono thrF s s' hss hs.1,
      mean_constraint_mono cls G s s' hss hs.2⟩
  have hT : ∀ s s' : α → Nat, (∀ y : α, s y ≤ s' y) →
      ((∀ y : α, thrT y ≤ s y) ∧ G ≤ wsum s cls) →
      ((∀ y : α, thrT y ≤ s' y) ∧ G ≤ wsum s' cls) := by
    intro s s' hss hs
    exact ⟨worst_constraint_mono thrT s s' hss hs.1,
      mean_constraint_mono cls G s s' hss hs.2⟩
  exact noiseless_refit_sufficiency obs coin hnoise
    (fun (s : α → Nat) => (∀ y : α, thrF y ≤ s y) ∧ G ≤ wsum s cls)
    (fun (s : α → Nat) => (∀ y : α, thrT y ≤ s y) ∧ G ≤ wsum s cls)
    hE hT
    (fun (buy : M → W → Bool) =>
      wsum (fun (m : M) => wsum (fun (w : W) => indicator (buy m w = true)) coin) marg ≤ B)
    hfull

/-! ## Part 7. Real-weight model, optimal values and refit theorems (Sections 2 and 4)

A deterministic plan is a triple (purchase flag, binary question, decoder). An
unpurchased plan feeds the constant bit `false` to its decoder, so its decision is
uninformed. A randomized policy is an observation-dependent probability vector
over plans, which includes randomized questions and randomized decoders. A
full-review policy is a probability vector over (question, decoder) pairs. -/

/-- Expected cost of observation-dependent weights. -/
noncomputable def expectCost {M K : Type} [Fintype M] [Fintype K] (p c : M → K → ℝ) : ℝ :=
  ∑ m, ∑ k, p m k * c m k

/-- Observation-dependent probability vectors. -/
def IsLottery {M K : Type} [Fintype K] (p : M → K → ℝ) : Prop :=
  (∀ m k, 0 ≤ p m k) ∧ ∀ m, ∑ k, p m k = 1

/-- Image of a lottery under a map of atoms. -/
noncomputable def pushLaw {M X K : Type} [Fintype X] [DecidableEq K]
    (w : M → X → ℝ) (t : X → K) (m : M) (k : K) : ℝ :=
  ∑ x, if t x = k then w m x else 0

/-- Mixture with weight `a` on the second lottery. -/
noncomputable def mixLaw {M K : Type} (a : ℝ) (p q : M → K → ℝ) (m : M) (k : K) : ℝ :=
  (1 - a) * p m k + a * q m k

/-- Independent coupling of the private coins of two policies at each observation. -/
noncomputable def prodLaw {M A B : Type} (p : M → A → ℝ) (q : M → B → ℝ)
    (m : M) (x : Prod A B) : ℝ :=
  p m x.1 * q m x.2

theorem pushLaw_sum {M X K : Type} [Fintype X] [Fintype K] [DecidableEq K]
    (w : M → X → ℝ) (t : X → K) (m : M) (c : K → ℝ) :
    ∑ k, pushLaw w t m k * c k = ∑ x, w m x * c (t x) := by
  have h : ∀ k, pushLaw w t m k * c k = ∑ x, (if t x = k then w m x * c k else 0) := by
    intro k
    unfold pushLaw
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : t x = k <;> simp [hx]
  have e : (∑ k, pushLaw w t m k * c k) =
      ∑ k, ∑ x, (if t x = k then w m x * c k else 0) :=
    Finset.sum_congr rfl (fun k _ => h k)
  rw [e, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have g : (∑ k, (if t x = k then w m x * c k else 0)) =
      (if t x = t x then w m x * c (t x) else 0) :=
    Finset.sum_eq_single (t x) (fun k _ hk => if_neg (fun e' => hk e'.symm))
      (fun hn => absurd (Finset.mem_univ (t x)) hn)
  exact g.trans (if_pos rfl)

theorem pushLaw_lottery {M X K : Type} [Fintype X] [Fintype K] [DecidableEq K]
    {w : M → X → ℝ} (hw : IsLottery w) (t : X → K) : IsLottery (pushLaw w t) := by
  refine ⟨?_, ?_⟩
  · intro m k
    unfold pushLaw
    apply Finset.sum_nonneg
    intro x _
    by_cases hx : t x = k
    · rw [if_pos hx]
      exact hw.1 m x
    · exact le_of_eq (if_neg hx).symm
  · intro m
    have h := pushLaw_sum w t m (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    exact h.trans (hw.2 m)

theorem mixLaw_sum {M K : Type} [Fintype K] (a : ℝ) (p q : M → K → ℝ) (m : M)
    (c : K → ℝ) :
    ∑ k, mixLaw a p q m k * c k =
      (1 - a) * (∑ k, p m k * c k) + a * (∑ k, q m k * c k) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold mixLaw
  linarith

theorem mixLaw_lottery {M K : Type} [Fintype K] {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1)
    {p q : M → K → ℝ} (hp : IsLottery p) (hq : IsLottery q) :
    IsLottery (mixLaw a p q) := by
  refine ⟨?_, ?_⟩
  · intro m k
    unfold mixLaw
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hp.1 m k)) (mul_nonneg h0 (hq.1 m k))
  · intro m
    have h := mixLaw_sum a p q m (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h, hp.2 m, hq.2 m]
    linarith

theorem prodLaw_fst {M A B : Type} [Fintype A] [Fintype B] (p : M → A → ℝ)
    (q : M → B → ℝ) (hq : IsLottery q) (m : M) (c : A → ℝ) :
    ∑ x : Prod A B, prodLaw p q m x * c x.1 = ∑ a, p m a * c a := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have h : ∀ b : B, prodLaw p q m (Prod.mk a b) * c a = q m b * (p m a * c a) := by
    intro b
    show p m a * q m b * c a = q m b * (p m a * c a)
    linarith
  have e : (∑ b, prodLaw p q m (Prod.mk a b) * c a) = ∑ b, q m b * (p m a * c a) :=
    Finset.sum_congr rfl (fun b _ => h b)
  refine e.trans ?_
  rw [← Finset.sum_mul, hq.2 m, one_mul]

theorem prodLaw_snd {M A B : Type} [Fintype A] [Fintype B] (p : M → A → ℝ)
    (q : M → B → ℝ) (hp : IsLottery p) (m : M) (c : B → ℝ) :
    ∑ x : Prod A B, prodLaw p q m x * c x.2 = ∑ b, q m b * c b := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have h : ∀ a : A, prodLaw p q m (Prod.mk a b) * c b = p m a * (q m b * c b) := by
    intro a
    show p m a * q m b * c b = p m a * (q m b * c b)
    linarith
  have e : (∑ a, prodLaw p q m (Prod.mk a b) * c b) = ∑ a, p m a * (q m b * c b) :=
    Finset.sum_congr rfl (fun a _ => h a)
  refine e.trans ?_
  rw [← Finset.sum_mul, hp.2 m, one_mul]

theorem prodLaw_lottery {M A B : Type} [Fintype A] [Fintype B] (p : M → A → ℝ)
    (q : M → B → ℝ) (hp : IsLottery p) (hq : IsLottery q) : IsLottery (prodLaw p q) := by
  refine ⟨?_, ?_⟩
  · intro m x
    show 0 ≤ p m x.1 * q m x.2
    exact mul_nonneg (hp.1 m x.1) (hq.1 m x.2)
  · intro m
    have h := prodLaw_fst p q hq m (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    exact h.trans (hp.2 m)

theorem expect_push {M X K : Type} [Fintype M] [Fintype X] [Fintype K] [DecidableEq K]
    (w : M → X → ℝ) (t : X → K) (c : M → K → ℝ) :
    expectCost (pushLaw w t) c = expectCost w (fun m x => c m (t x)) := by
  unfold expectCost
  apply Finset.sum_congr rfl
  intro m _
  exact pushLaw_sum w t m (c m)

theorem expect_mix {M K : Type} [Fintype M] [Fintype K] (a : ℝ) (p q c : M → K → ℝ) :
    expectCost (mixLaw a p q) c = (1 - a) * expectCost p c + a * expectCost q c := by
  have h : ∀ m, ∑ k, mixLaw a p q m k * c m k =
      (1 - a) * (∑ k, p m k * c m k) + a * (∑ k, q m k * c m k) :=
    fun m => mixLaw_sum a p q m (c m)
  unfold expectCost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun m _ => h m)

theorem expect_mono {M K : Type} [Fintype M] [Fintype K] {p c d : M → K → ℝ}
    (hp : ∀ m k, 0 ≤ p m k) (h : ∀ m k, c m k ≤ d m k) :
    expectCost p c ≤ expectCost p d := by
  unfold expectCost
  apply Finset.sum_le_sum
  intro m _
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (h m k) (hp m k)

theorem expect_add_const {M K : Type} [Fintype M] [Fintype K] (p : M → K → ℝ)
    (hp : IsLottery p) (c : M → K → ℝ) (n : M → ℝ) :
    expectCost p (fun m k => c m k + n m) = expectCost p c + ∑ m, n m := by
  unfold expectCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have e : (∑ k, p m k * (c m k + n m)) = ∑ k, (p m k * c m k + p m k * n m) :=
    Finset.sum_congr rfl (fun k _ => mul_add _ _ _)
  refine e.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.2 m, one_mul]

theorem expect_fst {M A B : Type} [Fintype M] [Fintype A] [Fintype B] (p : M → A → ℝ)
    (q : M → B → ℝ) (hq : IsLottery q) (c : M → A → ℝ) :
    expectCost (prodLaw p q) (fun m x => c m x.1) = expectCost p c := by
  unfold expectCost
  apply Finset.sum_congr rfl
  intro m _
  exact prodLaw_fst p q hq m (c m)

theorem expect_snd {M A B : Type} [Fintype M] [Fintype A] [Fintype B] (p : M → A → ℝ)
    (q : M → B → ℝ) (hp : IsLottery p) (c : M → B → ℝ) :
    expectCost (prodLaw p q) (fun m x => c m x.2) = expectCost q c := by
  unfold expectCost
  apply Finset.sum_congr rfl
  intro m _
  exact prodLaw_snd p q hp m (c m)

theorem mixPush_sum {M X K : Type} [Fintype X] [Fintype K] [DecidableEq K]
    (w : M → X → ℝ) (t t' : X → K) (a : ℝ) (m : M) (c : K → ℝ) :
    ∑ k, mixLaw a (pushLaw w t) (pushLaw w t') m k * c k =
      (1 - a) * (∑ x, w m x * c (t x)) + a * (∑ x, w m x * c (t' x)) := by
  rw [mixLaw_sum, pushLaw_sum, pushLaw_sum]

/-- A cost that both atom maps preserve is unaffected by the mixture. -/
theorem mixPush_same {M X K : Type} [Fintype X] [Fintype K] [DecidableEq K]
    (w : M → X → ℝ) (t t' : X → K) (a : ℝ) (m : M) (c : K → ℝ) (d : X → ℝ)
    (h : ∀ x, c (t x) = d x) (h' : ∀ x, c (t' x) = d x) :
    ∑ k, mixLaw a (pushLaw w t) (pushLaw w t') m k * c k = ∑ x, w m x * d x := by
  have e : (∑ x, w m x * c (t x)) = ∑ x, w m x * d x :=
    Finset.sum_congr rfl (fun x _ => by rw [h x])
  have e' : (∑ x, w m x * c (t' x)) = ∑ x, w m x * d x :=
    Finset.sum_congr rfl (fun x _ => by rw [h' x])
  rw [mixPush_sum, e, e']
  linarith

theorem expectMix_same {M X K : Type} [Fintype M] [Fintype X] [Fintype K] [DecidableEq K]
    (w : M → X → ℝ) (t t' : X → K) (a : ℝ) (C : M → K → ℝ) (D : M → X → ℝ)
    (h : ∀ m x, C m (t x) = D m x) (h' : ∀ m x, C m (t' x) = D m x) :
    expectCost (mixLaw a (pushLaw w t) (pushLaw w t')) C = expectCost w D := by
  unfold expectCost
  apply Finset.sum_congr rfl
  intro m _
  exact mixPush_same w t t' a m (C m) (D m) (h m) (h' m)

/-- Cost of a mixture whose first component loses at most `n m` at observation m. -/
theorem repair_bound {M X K : Type} [Fintype M] [Fintype X] [Fintype K] [DecidableEq K]
    (w : M → X → ℝ) (hw : IsLottery w) (t t' : X → K) (a : ℝ) (ha1 : a ≤ 1)
    (C : M → K → ℝ) (base unpaid : M → X → ℝ) (n : M → ℝ)
    (h : ∀ m x, C m (t x) ≤ base m x + n m) (h' : ∀ m x, C m (t' x) = unpaid m x) :
    expectCost (mixLaw a (pushLaw w t) (pushLaw w t')) C ≤
      (1 - a) * (expectCost w base + ∑ m, n m) + a * expectCost w unpaid := by
  rw [expect_mix, expect_push, expect_push]
  have u : expectCost w (fun m x => C m (t x)) ≤ expectCost w base + ∑ m, n m := by
    rw [← expect_add_const w hw base n]
    exact expect_mono hw.1 h
  have v : expectCost w (fun m x => C m (t' x)) = expectCost w unpaid := by
    have e : (fun m x => C m (t' x)) = unpaid :=
      funext (fun m => funext (fun x => h' m x))
    exact congrArg (expectCost w) e
  rw [v]
  exact add_le_add (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr ha1)) (le_refl _)

/-- A finite instance. `law y` is the joint conditional law of (M, H) given Y = y, so
their dependence is arbitrary. `classPrior` determines the purchase budget, `cls` the
mean-error weights and `ceiling` the common mean safeguard. -/
structure Problem (α M : Type) [Fintype α] [Fintype M] where
  classPrior : α → ℝ
  law : α → M → α → ℝ
  cls : α → ℝ
  ceiling : ℝ
  prior_pos : ∀ y, 0 < classPrior y
  prior_sum : ∑ y, classPrior y = 1
  law_nonneg : ∀ y m h, 0 ≤ law y m h
  law_sum : ∀ y, ∑ m, ∑ h, law y m h = 1
  cls_pos : ∀ y, 0 < cls y
  cls_sum : ∑ y, cls y = 1

/-- Zero-one loss of decision `a` when the unique correct label is `y`. -/
noncomputable def miss {α : Type} [DecidableEq α] (a y : α) : ℝ := if a = y then 0 else 1

theorem miss_eq_zero {α : Type} [DecidableEq α] {a y : α} (h : a = y) : miss a y = 0 := by
  unfold miss
  exact if_pos h

theorem miss_eq_one {α : Type} [DecidableEq α] {a y : α} (h : ¬ a = y) : miss a y = 1 := by
  unfold miss
  exact if_neg h

theorem miss_nonneg {α : Type} [DecidableEq α] (a y : α) : 0 ≤ miss a y := by
  by_cases h : a = y
  · exact le_of_eq (miss_eq_zero h).symm
  · exact le_trans zero_le_one (le_of_eq (miss_eq_one h).symm)

theorem miss_le_one {α : Type} [DecidableEq α] (a y : α) : miss a y ≤ 1 := by
  by_cases h : a = y
  · exact le_trans (le_of_eq (miss_eq_zero h)) zero_le_one
  · exact le_of_eq (miss_eq_one h)

theorem miss_transfer {α : Type} [DecidableEq α] {a b r y : α}
    (H : r = y → a = y → b = y) : miss b y ≤ miss a y + miss r y := by
  by_cases h1 : r = y
  · by_cases h2 : a = y
    · have e1 := miss_eq_zero (H h1 h2)
      have e2 := miss_nonneg a y
      have e3 := miss_nonneg r y
      linarith
    · have e1 := miss_le_one b y
      have e2 := miss_eq_one h2
      have e3 := miss_nonneg r y
      linarith
  · have e1 := miss_le_one b y
    have e2 := miss_nonneg a y
    have e3 := miss_eq_one h1
    linarith

/-- Decision of a plan. Without purchase the decoder sees the constant bit `false`. -/
def planAct {α : Type} (i : Prod Bool (Prod (α → Bool) (Bool → α))) (h : α) : α :=
  i.2.2 (i.1 && i.2.1 h)

/-- Unnormalized class-y loss of a plan at observation m. -/
noncomputable def planLoss {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (y : α) (m : M) (i : Prod Bool (Prod (α → Bool) (Bool → α))) : ℝ :=
  ∑ h, P.law y m h * miss (planAct i h) y

/-- Unnormalized class-y loss of the uninformed decision `o` at observation m. -/
noncomputable def freeLoss {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (y : α) (m : M) (o : α) : ℝ :=
  ∑ h, P.law y m h * miss o y

/-- Contribution of observation m to the response error of class y. -/
noncomputable def noiseAt {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (y : α) (m : M) : ℝ :=
  ∑ h, P.law y m h * miss h y

/-- Classwise response error P(H ≠ Y | Y = y). -/
noncomputable def noiseRate {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (y : α) : ℝ :=
  ∑ m, noiseAt P y m

/-- Marginal probability of observation m. -/
noncomputable def obsMass {α M : Type} [Fintype α] [Fintype M] (P : Problem α M) (m : M) : ℝ :=
  ∑ y, P.classPrior y * (∑ h, P.law y m h)

/-- Class-y error of a randomized policy. -/
noncomputable def classErr {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ) (y : α) : ℝ :=
  expectCost p (planLoss P y)

/-- Class-y error of a full-review policy, which always purchases. -/
noncomputable def fullErr {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (u : M → Prod (α → Bool) (Bool → α) → ℝ) (y : α) : ℝ :=
  expectCost u (fun m d => planLoss P y m (Prod.mk true d))

/-- Class-y error of a randomized free rule. -/
noncomputable def freeErr {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (r : M → α → ℝ) (y : α) : ℝ :=
  expectCost r (freeLoss P y)

/-- Weighted mean of a classwise error vector. -/
noncomputable def wmean {α M : Type} [Fintype α] [Fintype M] (P : Problem α M)
    (e : α → ℝ) : ℝ :=
  ∑ y, P.cls y * e y

/-- Expected purchase rate. -/
noncomputable def buyRate {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ) : ℝ :=
  expectCost p (fun m i => obsMass P m * (if i.1 = true then (1 : ℝ) else 0))

/-- Purchased mass x(m, f) of question f at observation m. -/
noncomputable def askMass {α M : Type} [Fintype α] [DecidableEq α]
    (p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ) (m : M) (f : α → Bool) : ℝ :=
  ∑ i, p m i * (if i.1 = true ∧ i.2.1 = f then (1 : ℝ) else 0)

/-- Question lottery of a full-review policy: the mass of question f given m. -/
noncomputable def fullAsk {α M : Type} [Fintype α] [DecidableEq α]
    (u : M → Prod (α → Bool) (Bool → α) → ℝ) (m : M) (f : α → Bool) : ℝ :=
  ∑ d, u m d * (if d.1 = f then (1 : ℝ) else 0)

/-- Policy p respects budget b and the mean ceiling and has worst-class error at most T. -/
def Attains {α M : Type} [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M) (b : ℝ)
    (p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ) (T : ℝ) : Prop :=
  IsLottery p ∧ buyRate P p ≤ b ∧ wmean P (classErr P p) ≤ P.ceiling ∧
    ∀ y, classErr P p y ≤ T

/-- C(b), the optimal worst-class error at expected budget b. F is C(1). -/
noncomputable def optRisk {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (b : ℝ) : ℝ :=
  sInf (setOf (fun T : ℝ => ∃ p, Attains P b p T))

/-- Full-review policies with worst-class error at most F + δ under the same ceiling. -/
def Eligible {α M : Type} [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M) (δ : ℝ)
    (u : M → Prod (α → Bool) (Bool → α) → ℝ) : Prop :=
  IsLottery u ∧ wmean P (fullErr P u) ≤ P.ceiling ∧ ∀ y, fullErr P u y ≤ optRisk P 1 + δ

/-- A refitted policy: its purchased question masses are dominated by the question
lottery of some eligible full-review policy, and its decoders are redesigned freely. -/
def RefitAttains {α M : Type} [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M)
    (δ b : ℝ) (p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ) (T : ℝ) : Prop :=
  Attains P b p T ∧ ∃ u, Eligible P δ u ∧ ∀ m f, askMass p m f ≤ fullAsk u m f

/-- The refit value at slack δ and budget b. -/
noncomputable def refitRisk {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (δ b : ℝ) : ℝ :=
  sInf (setOf (fun T : ℝ => ∃ p, RefitAttains P δ b p T))

theorem problem_nonempty {α M : Type} [Fintype α] [Fintype M] (P : Problem α M) :
    Nonempty α := by
  refine Classical.byContradiction (fun h => ?_)
  have s : (∑ y, P.classPrior y) = 0 :=
    Finset.sum_eq_zero (fun y _ => absurd (Nonempty.intro y) h)
  rw [P.prior_sum] at s
  exact one_ne_zero s

theorem planLoss_nonneg {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (y : α) (m : M) (i : Prod Bool (Prod (α → Bool) (Bool → α))) :
    0 ≤ planLoss P y m i := by
  unfold planLoss
  apply Finset.sum_nonneg
  intro h _
  exact mul_nonneg (P.law_nonneg y m h) (miss_nonneg _ _)

theorem planLoss_le_mass {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (y : α) (m : M) (i : Prod Bool (Prod (α → Bool) (Bool → α))) :
    planLoss P y m i ≤ ∑ h, P.law y m h := by
  unfold planLoss
  apply Finset.sum_le_sum
  intro h _
  have k := mul_le_mul_of_nonneg_left (miss_le_one (planAct i h) y) (P.law_nonneg y m h)
  rw [mul_one] at k
  exact k

theorem classErr_nonneg {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ)
    (hp : IsLottery p) (y : α) : 0 ≤ classErr P p y := by
  unfold classErr expectCost
  apply Finset.sum_nonneg
  intro m _
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hp.1 m i) (planLoss_nonneg P y m i)

theorem classErr_le_one {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ)
    (hp : IsLottery p) (y : α) : classErr P p y ≤ 1 := by
  have s : expectCost p (planLoss P y) ≤ ∑ m, ∑ h, P.law y m h := by
    unfold expectCost
    apply Finset.sum_le_sum
    intro m _
    have t : ∑ i, p m i * planLoss P y m i ≤ ∑ i, p m i * (∑ h, P.law y m h) :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (planLoss_le_mass P y m i) (hp.1 m i))
    rw [← Finset.sum_mul, hp.2 m, one_mul] at t
    exact t
  rw [P.law_sum y] at s
  exact s

/-- If a replacement plan stays correct on the event H = Y, its loss increases by at
most the response-error mass at that observation. -/
theorem planLoss_le {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (y : α) (m : M) (i i' : Prod Bool (Prod (α → Bool) (Bool → α)))
    (H : ∀ h, h = y → planAct i h = y → planAct i' h = y) :
    planLoss P y m i' ≤ planLoss P y m i + noiseAt P y m := by
  unfold planLoss noiseAt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h _
  have k := mul_le_mul_of_nonneg_left (miss_transfer (H h)) (P.law_nonneg y m h)
  exact le_trans k (le_of_eq (mul_add _ _ _))

/-- Recoloured full-review decision for a plan. -/
def recolorFull {α : Type} (c : α → Bool) (i : Prod Bool (Prod (α → Bool) (Bool → α))) :
    Prod (α → Bool) (Bool → α) :=
  Prod.mk c (recolorDec c (i.2.2 true) (i.2.2 false))

/-- Recoloured scarce plan. The purchase flag and unpaid decisions are retained. -/
def recolorPlan {α : Type} (c : α → Bool) (j : Prod Bool (Prod (α → Bool) (Bool → α))) :
    Prod Bool (Prod (α → Bool) (Bool → α)) :=
  Prod.mk j.1 (Prod.mk c (cond j.1 (recolorDec c (j.2.2 true) (j.2.2 false)) j.2.2))

theorem recolorFull_act {α : Type} (c : α → Bool)
    (i : Prod Bool (Prod (α → Bool) (Bool → α))) (r y : α)
    (hsep : i.2.2 true ≠ i.2.2 false → c (i.2.2 true) ≠ c (i.2.2 false))
    (hr : r = y) (hy : planAct i r = y) :
    planAct (Prod.mk true (recolorFull c i)) r = y := by
  show recolorDec c (i.2.2 true) (i.2.2 false) (c r) = y
  exact full_recolor_noisy c (fun h => i.1 && i.2.1 h) i.2.2 r y hsep hr hy

theorem recolorPlan_act {α : Type} (c : α → Bool)
    (j : Prod Bool (Prod (α → Bool) (Bool → α))) (r y : α)
    (hsep : j.2.2 true ≠ j.2.2 false → c (j.2.2 true) ≠ c (j.2.2 false))
    (hr : r = y) (hy : planAct j r = y) :
    planAct (recolorPlan c j) r = y := by
  obtain ⟨b, f, g⟩ := j
  cases b with
  | false =>
    have hy' : g false = y := hy
    show g false = y
    exact hy'
  | true =>
    show recolorDec c (g true) (g false) (c r) = y
    exact full_recolor_noisy c f g r y hsep hr hy

/-- Atom maps on the coupled coin (full plan, scarce plan, free decision). -/
def mapFull {α : Type}
    (c : Prod Bool (Prod (α → Bool) (Bool → α)) →
      Prod Bool (Prod (α → Bool) (Bool → α)) → α → Bool)
    (x : Prod (Prod Bool (Prod (α → Bool) (Bool → α)))
      (Prod (Prod Bool (Prod (α → Bool) (Bool → α))) α)) :
    Prod (α → Bool) (Bool → α) :=
  recolorFull (c x.1 x.2.1) x.1

def mapFullFree {α : Type}
    (c : Prod Bool (Prod (α → Bool) (Bool → α)) →
      Prod Bool (Prod (α → Bool) (Bool → α)) → α → Bool)
    (x : Prod (Prod Bool (Prod (α → Bool) (Bool → α)))
      (Prod (Prod Bool (Prod (α → Bool) (Bool → α))) α)) :
    Prod (α → Bool) (Bool → α) :=
  Prod.mk (c x.1 x.2.1) (fun _ => x.2.2)

def mapPlan {α : Type}
    (c : Prod Bool (Prod (α → Bool) (Bool → α)) →
      Prod Bool (Prod (α → Bool) (Bool → α)) → α → Bool)
    (x : Prod (Prod Bool (Prod (α → Bool) (Bool → α)))
      (Prod (Prod Bool (Prod (α → Bool) (Bool → α))) α)) :
    Prod Bool (Prod (α → Bool) (Bool → α)) :=
  recolorPlan (c x.1 x.2.1) x.2.1

def mapPlanFree {α : Type}
    (c : Prod Bool (Prod (α → Bool) (Bool → α)) →
      Prod Bool (Prod (α → Bool) (Bool → α)) → α → Bool)
    (x : Prod (Prod Bool (Prod (α → Bool) (Bool → α)))
      (Prod (Prod Bool (Prod (α → Bool) (Bool → α))) α)) :
    Prod Bool (Prod (α → Bool) (Bool → α)) :=
  Prod.mk x.2.1.1 (Prod.mk (c x.1 x.2.1) (fun _ => x.2.2))

theorem ind_and_le (A B : Prop) [Decidable A] [Decidable B] :
    (if A ∧ B then (1 : ℝ) else 0) ≤ (if B then (1 : ℝ) else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

/-- Thinning: the purchased mass of every question is at most its full-review mass,
whatever the two repair weights. -/
theorem repair_thinning {α M : Type} [Fintype α] [DecidableEq α]
    (w : M → Prod (Prod Bool (Prod (α → Bool) (Bool → α)))
      (Prod (Prod Bool (Prod (α → Bool) (Bool → α))) α) → ℝ)
    (hw : IsLottery w)
    (c : Prod Bool (Prod (α → Bool) (Bool → α)) →
      Prod Bool (Prod (α → Bool) (Bool → α)) → α → Bool)
    (a s : ℝ) (m : M) (f : α → Bool) :
    askMass (mixLaw s (pushLaw w (mapPlan c)) (pushLaw w (mapPlanFree c))) m f ≤
      fullAsk (mixLaw a (pushLaw w (mapFull c)) (pushLaw w (mapFullFree c))) m f := by
  have e1 : askMass (mixLaw s (pushLaw w (mapPlan c)) (pushLaw w (mapPlanFree c))) m f =
      ∑ x, w m x * (if x.2.1.1 = true ∧ c x.1 x.2.1 = f then (1 : ℝ) else 0) :=
    mixPush_same w (mapPlan c) (mapPlanFree c) s m
      (fun i => if i.1 = true ∧ i.2.1 = f then (1 : ℝ) else 0)
      (fun x => if x.2.1.1 = true ∧ c x.1 x.2.1 = f then (1 : ℝ) else 0)
      (fun _ => rfl) (fun _ => rfl)
  have e2 : fullAsk (mixLaw a (pushLaw w (mapFull c)) (pushLaw w (mapFullFree c))) m f =
      ∑ x, w m x * (if c x.1 x.2.1 = f then (1 : ℝ) else 0) :=
    mixPush_same w (mapFull c) (mapFullFree c) a m
      (fun d => if d.1 = f then (1 : ℝ) else 0)
      (fun x => if c x.1 x.2.1 = f then (1 : ℝ) else 0)
      (fun _ => rfl) (fun _ => rfl)
  rw [e1, e2]
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (ind_and_le (x.2.1.1 = true) (c x.1 x.2.1 = f)) (hw.1 m x)

/-- Coupling, recolouring and safeguard mixing for two separately randomized policies.
The scarce policy keeps its purchase rate, its questions are thinned from the
full-review lottery, and each branch loses at most the classwise response error
before mixing with the free rule. -/
theorem coupled_repair {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (p q : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ)
    (r : M → α → ℝ) (hp : IsLottery p) (hq : IsLottery q) (hr : IsLottery r)
    (a s : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ u : M → Prod (α → Bool) (Bool → α) → ℝ,
      ∃ v : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ,
      IsLottery u ∧ IsLottery v ∧ (∀ m f, askMass v m f ≤ fullAsk u m f) ∧
      buyRate P v = buyRate P q ∧
      (∀ y, fullErr P u y ≤
        (1 - a) * (classErr P p y + noiseRate P y) + a * freeErr P r y) ∧
      (∀ y, classErr P v y ≤
        (1 - s) * (classErr P q y + noiseRate P y) + s * freeErr P r y) := by
  obtain ⟨c, hc⟩ : ∃ c : Prod Bool (Prod (α → Bool) (Bool → α)) →
      Prod Bool (Prod (α → Bool) (Bool → α)) → α → Bool,
      ∀ (i j : Prod Bool (Prod (α → Bool) (Bool → α))),
        (i.2.2 true ≠ i.2.2 false → c i j (i.2.2 true) ≠ c i j (i.2.2 false)) ∧
        (j.2.2 true ≠ j.2.2 false → c i j (j.2.2 true) ≠ c i j (j.2.2 false)) :=
    exists_coupled_question
      (fun (i : Prod Bool (Prod (α → Bool) (Bool → α)))
        (_ : Prod Bool (Prod (α → Bool) (Bool → α))) => i.2.2)
      (fun (_ : Prod Bool (Prod (α → Bool) (Bool → α)))
        (j : Prod Bool (Prod (α → Bool) (Bool → α))) => j.2.2)
  have hw : IsLottery (prodLaw p (prodLaw q r)) :=
    prodLaw_lottery p (prodLaw q r) hp (prodLaw_lottery q r hq hr)
  refine ⟨mixLaw a (pushLaw (prodLaw p (prodLaw q r)) (mapFull c))
      (pushLaw (prodLaw p (prodLaw q r)) (mapFullFree c)),
    mixLaw s (pushLaw (prodLaw p (prodLaw q r)) (mapPlan c))
      (pushLaw (prodLaw p (prodLaw q r)) (mapPlanFree c)),
    mixLaw_lottery ha0 ha1 (pushLaw_lottery hw _) (pushLaw_lottery hw _),
    mixLaw_lottery hs0 hs1 (pushLaw_lottery hw _) (pushLaw_lottery hw _), ?_, ?_, ?_, ?_⟩
  · intro m f
    exact repair_thinning (prodLaw p (prodLaw q r)) hw c a s m f
  · have e2 : expectCost (prodLaw p (prodLaw q r))
        (fun m x => obsMass P m * (if x.2.1.1 = true then (1 : ℝ) else 0)) = buyRate P q :=
      (expect_snd p (prodLaw q r) hp
        (fun m z => obsMass P m * (if z.1.1 = true then (1 : ℝ) else 0))).trans
        (expect_fst q r hr (fun m j => obsMass P m * (if j.1 = true then (1 : ℝ) else 0)))
    exact (expectMix_same (prodLaw p (prodLaw q r)) (mapPlan c) (mapPlanFree c) s
      (fun m i => obsMass P m * (if i.1 = true then (1 : ℝ) else 0))
      (fun m x => obsMass P m * (if x.2.1.1 = true then (1 : ℝ) else 0))
      (fun _ _ => rfl) (fun _ _ => rfl)).trans e2
  · intro y
    have k := repair_bound (prodLaw p (prodLaw q r)) hw (mapFull c) (mapFullFree c) a ha1
      (fun m d => planLoss P y m (Prod.mk true d))
      (fun m x => planLoss P y m x.1) (fun m x => freeLoss P y m x.2.2) (noiseAt P y)
      (fun m x => planLoss_le P y m x.1 (Prod.mk true (mapFull c x))
        (fun h hh hy => recolorFull_act (c x.1 x.2.1) x.1 h y (hc x.1 x.2.1).1 hh hy))
      (fun _ _ => rfl)
    have e1 : expectCost (prodLaw p (prodLaw q r)) (fun m x => planLoss P y m x.1) =
        classErr P p y :=
      expect_fst p (prodLaw q r) (prodLaw_lottery q r hq hr) (planLoss P y)
    have e3 : expectCost (prodLaw p (prodLaw q r)) (fun m x => freeLoss P y m x.2.2) =
        freeErr P r y :=
      (expect_snd p (prodLaw q r) hp (fun m z => freeLoss P y m z.2)).trans
        (expect_snd q r hq (freeLoss P y))
    rw [e1, e3] at k
    exact k
  · intro y
    have k := repair_bound (prodLaw p (prodLaw q r)) hw (mapPlan c) (mapPlanFree c) s hs1
      (planLoss P y)
      (fun m x => planLoss P y m x.2.1) (fun m x => freeLoss P y m x.2.2) (noiseAt P y)
      (fun m x => planLoss_le P y m x.2.1 (mapPlan c x)
        (fun h hh hy => recolorPlan_act (c x.1 x.2.1) x.2.1 h y (hc x.1 x.2.1).2 hh hy))
      (fun _ _ => rfl)
    have e1 : expectCost (prodLaw p (prodLaw q r)) (fun m x => planLoss P y m x.2.1) =
        classErr P q y :=
      (expect_snd p (prodLaw q r) hp (fun m z => planLoss P y m z.1)).trans
        (expect_fst q r hr (planLoss P y))
    have e3 : expectCost (prodLaw p (prodLaw q r)) (fun m x => freeLoss P y m x.2.2) =
        freeErr P r y :=
      (expect_snd p (prodLaw q r) hp (fun m z => freeLoss P y m z.2)).trans
        (expect_snd q r hq (freeLoss P y))
    rw [e1, e3] at k
    exact k

/-! ### Attainment of the optimal values by compactness -/

theorem closed_forall {J X : Type} [TopologicalSpace X] {A : J → X → Prop}
    (h : ∀ i, IsClosed (setOf (A i))) : IsClosed (setOf (fun x => ∀ i, A i x)) := by
  have e : setOf (fun x => ∀ i, A i x) = Set.iInter (fun i => setOf (A i)) := by
    apply Set.ext
    intro x
    refine Iff.intro ?_ ?_
    · intro hx
      have hx' : ∀ i, A i x := hx
      exact Set.mem_iInter.mpr (fun i => hx' i)
    · intro hx
      show ∀ i, A i x
      intro i
      exact Set.mem_iInter.mp hx i
  rw [e]
  exact isClosed_iInter h

theorem closed_and {X : Type} [TopologicalSpace X] {A B : X → Prop}
    (h1 : IsClosed (setOf A)) (h2 : IsClosed (setOf B)) :
    IsClosed (setOf (fun x => A x ∧ B x)) :=
  h1.inter h2

/-- Finite sums of continuous real functions are continuous. -/
theorem continuous_sum_real {J X : Type} [TopologicalSpace X] (s : Finset J)
    (f : J → X → ℝ) (h : ∀ j, Continuous (f j)) :
    Continuous (fun x => Finset.sum s (fun j => f j x)) := by
  have z : Continuous (fun (_ : X) => (0 : ℝ)) := continuous_const
  have k : Continuous (Finset.sum s f) := by
    refine Finset.sum_induction f (fun (g : X → ℝ) => Continuous g) ?_ ?_ ?_
    · intro a b ha hb
      have ha' : Continuous a := ha
      have hb' : Continuous b := hb
      exact ha'.add hb'
    · exact z
    · intro j _
      exact h j
  have e : Finset.sum s f = fun x => Finset.sum s (fun j => f j x) :=
    funext (fun x => Finset.sum_apply x s f)
  rw [e] at k
  exact k

theorem lottery_le_one {M K : Type} [Fintype K] {p : M → K → ℝ} (hp : IsLottery p)
    (m : M) (k : K) : p m k ≤ 1 := by
  have h : p m k ≤ ∑ j, p m j :=
    Finset.single_le_sum (fun j _ => hp.1 m j) (Finset.mem_univ k)
  rw [hp.2 m] at h
  exact h

/-- Generic linear feasibility at level T for lotteries. -/
def LevelSet {M K Y : Type} [Fintype M] [Fintype K] [Fintype Y]
    (cost : Y → M → K → ℝ) (buy : M → K → ℝ) (cls : Y → ℝ) (b G : ℝ)
    (p : M → K → ℝ) (T : ℝ) : Prop :=
  IsLottery p ∧ expectCost p buy ≤ b ∧ (∑ y, cls y * expectCost p (cost y)) ≤ G ∧
    ∀ y, expectCost p (cost y) ≤ T

def levelRegion {M K Y : Type} [Fintype M] [Fintype K] [Fintype Y]
    (cost : Y → M → K → ℝ) (buy : M → K → ℝ) (cls : Y → ℝ) (b G : ℝ) :
    Set (Prod (M → K → ℝ) ℝ) :=
  setOf (fun z => LevelSet cost buy cls b G z.1 z.2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1)

theorem levelRegion_closed {M K Y : Type} [Fintype M] [Fintype K] [Fintype Y]
    (cost : Y → M → K → ℝ) (buy : M → K → ℝ) (cls : Y → ℝ) (b G : ℝ) :
    IsClosed (levelRegion cost buy cls b G) := by
  have coord : ∀ (m : M) (k : K),
      Continuous (fun z : Prod (M → K → ℝ) ℝ => z.1 m k) := by
    intro m k
    have h1 : Continuous (fun (p : M → K → ℝ) => p m) := continuous_apply m
    have h2 : Continuous (fun (q : K → ℝ) => q k) := continuous_apply k
    have h3 : Continuous (fun (z : Prod (M → K → ℝ) ℝ) => z.1) := continuous_fst
    have h4 : Continuous (fun (z : Prod (M → K → ℝ) ℝ) => z.1 m) := h1.comp h3
    exact h2.comp h4
  have lin : ∀ c : M → K → ℝ,
      Continuous (fun z : Prod (M → K → ℝ) ℝ => expectCost z.1 c) := by
    intro c
    have row : ∀ m : M, Continuous (fun (z : Prod (M → K → ℝ) ℝ) =>
        Finset.sum Finset.univ (fun (k : K) => z.1 m k * c m k)) := by
      intro m
      exact continuous_sum_real Finset.univ
        (fun (k : K) (z : Prod (M → K → ℝ) ℝ) => z.1 m k * c m k)
        (fun k => Continuous.mul (coord m k) continuous_const)
    exact continuous_sum_real Finset.univ
      (fun (m : M) (z : Prod (M → K → ℝ) ℝ) =>
        Finset.sum Finset.univ (fun (k : K) => z.1 m k * c m k)) row
  have rowSum : ∀ m : M,
      Continuous (fun z : Prod (M → K → ℝ) ℝ => ∑ k, z.1 m k) := by
    intro m
    exact continuous_sum_real Finset.univ
      (fun (k : K) (z : Prod (M → K → ℝ) ℝ) => z.1 m k) (fun k => coord m k)
  have avg : Continuous (fun z : Prod (M → K → ℝ) ℝ =>
      ∑ y, cls y * expectCost z.1 (cost y)) := by
    exact continuous_sum_real Finset.univ
      (fun (y : Y) (z : Prod (M → K → ℝ) ℝ) => cls y * expectCost z.1 (cost y))
      (fun y => Continuous.mul continuous_const (lin (cost y)))
  have a1 : IsClosed (setOf (fun z : Prod (M → K → ℝ) ℝ => ∀ m k, 0 ≤ z.1 m k)) :=
    closed_forall (fun m => closed_forall (fun k => isClosed_le continuous_const (coord m k)))
  have a2 : IsClosed (setOf (fun z : Prod (M → K → ℝ) ℝ => ∀ m, ∑ k, z.1 m k = 1)) :=
    closed_forall (fun m => isClosed_eq (rowSum m) continuous_const)
  have a3 : IsClosed (setOf (fun z : Prod (M → K → ℝ) ℝ => expectCost z.1 buy ≤ b)) :=
    isClosed_le (lin buy) continuous_const
  have a4 : IsClosed (setOf (fun z : Prod (M → K → ℝ) ℝ =>
      (∑ y, cls y * expectCost z.1 (cost y)) ≤ G)) :=
    isClosed_le avg continuous_const
  have a5 : IsClosed (setOf (fun z : Prod (M → K → ℝ) ℝ =>
      ∀ y, expectCost z.1 (cost y) ≤ z.2)) :=
    closed_forall (fun y => isClosed_le (lin (cost y)) continuous_snd)
  have a6 : IsClosed (setOf (fun z : Prod (M → K → ℝ) ℝ => 0 ≤ z.2)) :=
    isClosed_le continuous_const continuous_snd
  have a7 : IsClosed (setOf (fun z : Prod (M → K → ℝ) ℝ => z.2 ≤ 1)) :=
    isClosed_le continuous_snd continuous_const
  have l1 : IsClosed (setOf (fun z : Prod (M → K → ℝ) ℝ => IsLottery z.1)) :=
    closed_and a1 a2
  have l2 : IsClosed (setOf (fun z : Prod (M → K → ℝ) ℝ =>
      LevelSet cost buy cls b G z.1 z.2)) :=
    closed_and l1 (closed_and a3 (closed_and a4 a5))
  exact closed_and l2 (closed_and a6 a7)

/-- The least feasible level is attained. -/
theorem lottery_min {M K Y : Type} [Fintype M] [Fintype K] [Fintype Y]
    (cost : Y → M → K → ℝ) (buy : M → K → ℝ) (cls : Y → ℝ) (b G : ℝ)
    (lo : ∀ p T, LevelSet cost buy cls b G p T → 0 ≤ T)
    (hi : ∀ p T, LevelSet cost buy cls b G p T → LevelSet cost buy cls b G p 1)
    (hf : ∃ p, ∃ T, LevelSet cost buy cls b G p T) :
    ∃ p, ∃ T, LevelSet cost buy cls b G p T ∧
      ∀ p' T', LevelSet cost buy cls b G p' T' → T ≤ T' := by
  have hA : IsCompact (Set.pi Set.univ
      (fun (_ : M) => Set.pi Set.univ (fun (_ : K) => Set.Icc (0 : ℝ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hB : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hS : IsCompact (levelRegion cost buy cls b G) := by
    refine IsCompact.of_isClosed_subset (hA.prod hB) (levelRegion_closed cost buy cls b G) ?_
    intro z hz
    have hz' : LevelSet cost buy cls b G z.1 z.2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := hz
    refine Set.mem_prod.mpr ⟨?_, Set.mem_Icc.mpr hz'.2⟩
    refine Set.mem_univ_pi.mpr (fun m => Set.mem_univ_pi.mpr (fun k => ?_))
    exact Set.mem_Icc.mpr ⟨hz'.1.1.1 m k, lottery_le_one hz'.1.1 m k⟩
  obtain ⟨p0, T0, h0⟩ := hf
  have h1 : LevelSet cost buy cls b G p0 1 := hi p0 T0 h0
  have hne : Set.Nonempty (levelRegion cost buy cls b G) := by
    refine ⟨Prod.mk p0 (1 : ℝ), ?_⟩
    show LevelSet cost buy cls b G p0 1 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
    exact ⟨h1, zero_le_one, le_refl 1⟩
  have hcont : ContinuousOn (fun (w : Prod (M → K → ℝ) ℝ) => w.2)
      (levelRegion cost buy cls b G) := Continuous.continuousOn continuous_snd
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hcont
  have hz' : LevelSet cost buy cls b G z.1 z.2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := hz
  refine ⟨z.1, z.2, hz'.1, ?_⟩
  intro p' T' h'
  by_cases hT : T' ≤ 1
  · have hm : LevelSet cost buy cls b G p' T' ∧ 0 ≤ T' ∧ T' ≤ 1 :=
      ⟨h', lo p' T' h', hT⟩
    exact isMinOn_iff.mp hmin (Prod.mk p' T') hm
  · exact le_trans hz'.2.2 (le_of_lt (not_le.mp hT))

/-- C(b) is attained and is a lower bound on every feasible worst-class error. -/
theorem optRisk_attained {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (b : ℝ) (hf : ∃ p, ∃ T, Attains P b p T) :
    (∃ p, Attains P b p (optRisk P b)) ∧ ∀ p T, Attains P b p T → optRisk P b ≤ T := by
  obtain ⟨y0⟩ := problem_nonempty P
  obtain ⟨p, T, h, hmin⟩ := lottery_min (planLoss P)
    (fun m i => obsMass P m * (if i.1 = true then (1 : ℝ) else 0)) P.cls b P.ceiling
    (fun p T h => le_trans (classErr_nonneg P p h.1 y0) (h.2.2.2 y0))
    (fun p T h => ⟨h.1, h.2.1, h.2.2.1, fun y => classErr_le_one P p h.1 y⟩) hf
  have h' : Attains P b p T := h
  have hmin' : ∀ p' T', Attains P b p' T' → T ≤ T' := hmin
  have hl : IsLeast (setOf (fun T : ℝ => ∃ p, Attains P b p T)) T := by
    refine ⟨⟨p, h'⟩, ?_⟩
    intro T' ht
    obtain ⟨p', hp'⟩ := ht
    exact hmin' p' T' hp'
  have e : optRisk P b = T := hl.csInf_eq
  rw [e]
  exact ⟨⟨p, h'⟩, hmin'⟩

theorem optRisk_nonneg {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (b : ℝ) (hf : ∃ p, ∃ T, Attains P b p T) : 0 ≤ optRisk P b := by
  obtain ⟨y0⟩ := problem_nonempty P
  obtain ⟨p, hp⟩ := (optRisk_attained P b hf).1
  exact le_trans (classErr_nonneg P p hp.1 y0) (hp.2.2.2 y0)

/-- Policy inclusion gives the lower bound, and any refitted policy the upper bound. -/
theorem refitRisk_sandwich {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (δ b U : ℝ) (h : ∃ p, RefitAttains P δ b p U) :
    optRisk P b ≤ refitRisk P δ b ∧ refitRisk P δ b ≤ U := by
  have hlow : ∀ T, (∃ p, RefitAttains P δ b p T) → optRisk P b ≤ T := by
    intro T hT
    obtain ⟨p', hp'⟩ := hT
    exact (optRisk_attained P b ⟨p', ⟨T, hp'.1⟩⟩).2 p' T hp'.1
  have hne : Set.Nonempty (setOf (fun T : ℝ => ∃ p, RefitAttains P δ b p T)) := ⟨U, h⟩
  have hbd : BddBelow (setOf (fun T : ℝ => ∃ p, RefitAttains P δ b p T)) := by
    refine ⟨optRisk P b, ?_⟩
    intro T hT
    exact hlow T hT
  refine ⟨?_, ?_⟩
  · unfold refitRisk
    exact le_csInf hne (fun T hT => hlow T hT)
  · unfold refitRisk
    exact csInf_le hbd h

theorem wmean_repair {α M : Type} [Fintype α] [Fintype M] (P : Problem α M) (a ε : ℝ)
    (e e1 e0 : α → ℝ) (h : ∀ y, e y ≤ (1 - a) * (e1 y + ε) + a * e0 y) :
    wmean P e ≤ (1 - a) * (wmean P e1 + ε) + a * wmean P e0 := by
  have t : ∀ y, P.cls y * ((1 - a) * (e1 y + ε) + a * e0 y) =
      (1 - a) * (P.cls y * e1 y) + (P.cls y * ((1 - a) * ε) + a * (P.cls y * e0 y)) := by
    intro y
    linarith
  have u : (∑ y, P.cls y * ((1 - a) * (e1 y + ε) + a * e0 y)) =
      ∑ y, ((1 - a) * (P.cls y * e1 y) +
        (P.cls y * ((1 - a) * ε) + a * (P.cls y * e0 y))) :=
    Finset.sum_congr rfl (fun y _ => t y)
  have s : (∑ y, P.cls y * ((1 - a) * (e1 y + ε) + a * e0 y)) =
      (1 - a) * (wmean P e1 + ε) + a * wmean P e0 := by
    rw [u, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_mul, P.cls_sum]
    unfold wmean
    linarith
  refine le_trans ?_ (le_of_eq s)
  unfold wmean
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_left (h y) (le_of_lt (P.cls_pos y))

/-- Construction of a refitted policy from two optimizers, with separate repair
weights a and s for the full-review and scarce decoders. -/
theorem refit_construct {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (b δ ε U T0 a s : ℝ)
    (p q : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ)
    (r : M → α → ℝ) (hr : IsLottery r)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hnoise : ∀ y, noiseRate P y ≤ ε)
    (hp : Attains P 1 p (optRisk P 1)) (hq : Attains P b q (optRisk P b))
    (ta : ∀ y, a * freeErr P r y ≤ a * T0) (ts : ∀ y, s * freeErr P r y ≤ s * T0)
    (ma : (1 - a) * (wmean P (classErr P p) + ε) + a * wmean P (freeErr P r) ≤ P.ceiling)
    (ms : (1 - s) * (wmean P (classErr P q) + ε) + s * wmean P (freeErr P r) ≤ P.ceiling)
    (wa : (1 - a) * (optRisk P 1 + ε) + a * T0 ≤ optRisk P 1 + δ)
    (ws : (1 - s) * (optRisk P b + ε) + s * T0 ≤ U) :
    ∃ v, RefitAttains P δ b v U := by
  obtain ⟨u, v, hu, hv, thin, buy, eu, ev⟩ :=
    coupled_repair P p q r hp.1 hq.1 hr a s ha0 ha1 hs0 hs1
  have eu' : ∀ y, fullErr P u y ≤ (1 - a) * (classErr P p y + ε) + a * freeErr P r y := by
    intro y
    have k := mul_le_mul_of_nonneg_left (hnoise y) (sub_nonneg.mpr ha1)
    have l := eu y
    linarith
  have ev' : ∀ y, classErr P v y ≤ (1 - s) * (classErr P q y + ε) + s * freeErr P r y := by
    intro y
    have k := mul_le_mul_of_nonneg_left (hnoise y) (sub_nonneg.mpr hs1)
    have l := ev y
    linarith
  have au : ∀ y, fullErr P u y ≤ optRisk P 1 + δ := by
    intro y
    have k := mul_le_mul_of_nonneg_left (hp.2.2.2 y) (sub_nonneg.mpr ha1)
    have l := eu' y
    have t := ta y
    linarith
  have av : ∀ y, classErr P v y ≤ U := by
    intro y
    have k := mul_le_mul_of_nonneg_left (hq.2.2.2 y) (sub_nonneg.mpr hs1)
    have l := ev' y
    have t := ts y
    linarith
  have gu : wmean P (fullErr P u) ≤ P.ceiling :=
    le_trans (wmean_repair P a ε (fullErr P u) (classErr P p) (freeErr P r) eu') ma
  have gv : wmean P (classErr P v) ≤ P.ceiling :=
    le_trans (wmean_repair P s ε (classErr P v) (classErr P q) (freeErr P r) ev') ms
  have bv : buyRate P v ≤ b := by
    rw [buy]
    exact hq.2.1
  exact ⟨v, ⟨⟨hv, ⟨bv, ⟨gv, av⟩⟩⟩, ⟨u, ⟨⟨hu, ⟨gu, au⟩⟩, thin⟩⟩⟩⟩

/-- Section 4, margin regime. If both optimizers have mean-error margin ε and δ ≥ ε,
the refit gap lies in [0, ε]. -/
theorem refit_continuity_margin {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (b δ ε : ℝ) (hδ : ε ≤ δ) (hnoise : ∀ y, noiseRate P y ≤ ε)
    (p q : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ)
    (hp : Attains P 1 p (optRisk P 1)) (hq : Attains P b q (optRisk P b))
    (gp : wmean P (classErr P p) ≤ P.ceiling - ε)
    (gq : wmean P (classErr P q) ≤ P.ceiling - ε) :
    (∃ v, RefitAttains P δ b v (optRisk P b + ε)) ∧
      0 ≤ refitRisk P δ b - optRisk P b ∧ refitRisk P δ b - optRisk P b ≤ ε := by
  have h : ∃ v, RefitAttains P δ b v (optRisk P b + ε) := by
    refine refit_construct P b δ ε (optRisk P b + ε) 0 0 0 p q
      (pushLaw p (fun i => i.2.2 true)) (pushLaw_lottery hp.1 _)
      (le_refl 0) zero_le_one (le_refl 0) zero_le_one hnoise hp hq ?_ ?_ ?_ ?_ ?_ ?_
    · intro y
      simp
    · intro y
      simp
    · linarith
    · linarith
    · linarith
    · linarith
  have k := refitRisk_sandwich P δ b (optRisk P b + ε) h
  have k1 := k.1
  have k2 := k.2
  refine ⟨h, ?_, ?_⟩
  · linarith
  · linarith

/-- Section 2. With H = Y almost surely, R_0(b) = C(b) for every feasible instance and
budget, and the common value is attained by a refitted policy. -/
theorem noiseless_refit_value {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (b : ℝ) (hb : b ≤ 1)
    (hclean : ∀ y m h, h ≠ y → P.law y m h = 0)
    (hf : ∃ p, ∃ T, Attains P b p T) :
    (∃ v, RefitAttains P 0 b v (optRisk P b)) ∧ refitRisk P 0 b = optRisk P b := by
  have hn : ∀ y, noiseRate P y ≤ 0 := by
    intro y
    apply le_of_eq
    unfold noiseRate noiseAt
    apply Finset.sum_eq_zero
    intro m _
    apply Finset.sum_eq_zero
    intro h _
    by_cases e : h = y
    · rw [miss_eq_zero e, mul_zero]
    · rw [hclean y m h e, zero_mul]
  obtain ⟨p0, T0, h0⟩ := hf
  have hf1 : ∃ p, ∃ T, Attains P 1 p T :=
    ⟨p0, ⟨T0, ⟨h0.1, ⟨le_trans h0.2.1 hb, h0.2.2⟩⟩⟩⟩
  obtain ⟨p, hp⟩ := (optRisk_attained P 1 hf1).1
  obtain ⟨q, hq⟩ := (optRisk_attained P b ⟨p0, ⟨T0, h0⟩⟩).1
  have gp : wmean P (classErr P p) ≤ P.ceiling - 0 := by
    rw [sub_zero]
    exact hp.2.2.1
  have gq : wmean P (classErr P q) ≤ P.ceiling - 0 := by
    rw [sub_zero]
    exact hq.2.2.1
  have k := refit_continuity_margin P b 0 0 (le_refl 0) hn p q hp hq gp gq
  refine ⟨?_, ?_⟩
  · have e := k.1
    rw [add_zero] at e
    exact e
  · have k1 := k.2.1
    have k2 := k.2.2
    linarith

/-- The plan that never purchases and returns `o`. -/
def freePlan {α : Type} (o : α) : Prod Bool (Prod (α → Bool) (Bool → α)) :=
  Prod.mk false (Prod.mk (fun _ => false) (fun _ => o))

theorem free_feasible {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (b : ℝ) (hb : 0 ≤ b) (r : M → α → ℝ) (hr : IsLottery r)
    (hmean : wmean P (freeErr P r) ≤ P.ceiling) : ∃ p, ∃ T, Attains P b p T := by
  have hl : IsLottery (pushLaw r freePlan) := pushLaw_lottery hr _
  have herr : ∀ y, classErr P (pushLaw r freePlan) y = freeErr P r y := by
    intro y
    exact expect_push r freePlan (planLoss P y)
  have hbuy : buyRate P (pushLaw r freePlan) = 0 := by
    have e : buyRate P (pushLaw r freePlan) = expectCost r (fun m o =>
        obsMass P m * (if (freePlan o).1 = true then (1 : ℝ) else 0)) :=
      expect_push r freePlan
        (fun m i => obsMass P m * (if i.1 = true then (1 : ℝ) else 0))
    rw [e]
    unfold expectCost
    apply Finset.sum_eq_zero
    intro m _
    apply Finset.sum_eq_zero
    intro o _
    simp [freePlan]
  refine ⟨pushLaw r freePlan, ⟨1, ⟨hl, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩
  · rw [hbuy]
    exact hb
  · have e : classErr P (pushLaw r freePlan) = freeErr P r := funext herr
    rw [e]
    exact hmean
  · intro y
    exact classErr_le_one P _ hl y

/-- The repair cost L(T) = ε (μ + T0 - T) / (μ + ε). -/
noncomputable def repairCost (ε μ T0 T : ℝ) : ℝ := ε * (μ + T0 - T) / (μ + ε)

theorem repair_weight {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 < μ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * (μ + ε) = ε ∧
      ∀ T0 T : ℝ, repairCost ε μ T0 T = t * (μ + T0 - T) := by
  have hpos : 0 < μ + ε := by linarith
  have hne : μ + ε ≠ 0 := hpos.ne'
  have hm : ε / (μ + ε) * (μ + ε) = ε := by
    have h1 : ε = ε / (μ + ε) * (μ + ε) := (div_eq_iff hne).mp rfl
    exact h1.symm
  have hone : ε / (μ + ε) ≤ 1 := by
    refine Classical.byContradiction (fun hh => ?_)
    have hlt : 1 < ε / (μ + ε) := not_le.mp hh
    have hmul := mul_lt_mul_of_pos_right hlt hpos
    rw [hm, one_mul] at hmul
    linarith
  refine ⟨ε / (μ + ε), div_nonneg hε (le_of_lt hpos), hone, hm, ?_⟩
  intro T0 T
  unfold repairCost
  rw [div_mul_eq_mul_div]

theorem repair_mean {t ε μ G X Y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (tm : t * (μ + ε) = ε) (hX : X ≤ G) (hY : Y ≤ G - μ) :
    (1 - t) * (X + ε) + t * Y ≤ G := by
  have k1 := mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr t1)
  have k2 := mul_le_mul_of_nonneg_left hY t0
  linarith

theorem repairCost_uniform {ε μ T0 T : ℝ} (hε : 0 ≤ ε) (hμ : 0 < μ) (hT0 : T0 ≤ 1)
    (hT : 0 ≤ T) : repairCost ε μ T0 T ≤ ε * (1 + 1 / μ) := by
  obtain ⟨t, t0, _, tm, tc⟩ := repair_weight hε hμ
  obtain ⟨d, dm, de⟩ : ∃ d : ℝ, d * μ = ε ∧ ε * (1 + 1 / μ) = ε + d := by
    refine ⟨ε / μ, ?_, ?_⟩
    · have h1 : ε = ε / μ * μ := (div_eq_iff hμ.ne').mp rfl
      exact h1.symm
    · rw [mul_add, mul_one, mul_one_div]
  rw [tc, de]
  have z : 0 ≤ t * ε := mul_nonneg t0 hε
  have u : t ≤ d := by
    refine Classical.byContradiction (fun hh => ?_)
    have hlt : d < t := not_le.mp hh
    have hmul := mul_lt_mul_of_pos_right hlt hμ
    linarith
  have hdiff : T0 - T ≤ 1 := by linarith
  have w := mul_le_mul_of_nonneg_left hdiff t0
  linarith

/-- Section 4, binding safeguard. A free rule with mean margin μ > 0 repairs both
branches without enlarging the ceiling. For δ ≥ L(F) the refit gap is at most
L(C(b)), which is at most ε (1 + 1/μ). -/
theorem refit_continuity_safeguard {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (b δ ε μ T0 : ℝ) (hb : 0 ≤ b) (hε : 0 ≤ ε) (hμ : 0 < μ)
    (hnoise : ∀ y, noiseRate P y ≤ ε) (r : M → α → ℝ) (hr : IsLottery r)
    (hmean : wmean P (freeErr P r) ≤ P.ceiling - μ)
    (hworst : ∀ y, freeErr P r y ≤ T0) (hT0 : T0 ≤ 1)
    (hδ : repairCost ε μ T0 (optRisk P 1) ≤ δ) :
    0 ≤ refitRisk P δ b - optRisk P b ∧
      refitRisk P δ b - optRisk P b ≤ repairCost ε μ T0 (optRisk P b) ∧
      repairCost ε μ T0 (optRisk P b) ≤ ε * (1 + 1 / μ) := by
  have hg : wmean P (freeErr P r) ≤ P.ceiling := by linarith
  have hfb := free_feasible P b hb r hr hg
  have hf1 := free_feasible P 1 zero_le_one r hr hg
  obtain ⟨p, hp⟩ := (optRisk_attained P 1 hf1).1
  obtain ⟨q, hq⟩ := (optRisk_attained P b hfb).1
  obtain ⟨t, t0, t1, tm, tc⟩ := repair_weight hε hμ
  have tf : ∀ y, t * freeErr P r y ≤ t * T0 :=
    fun y => mul_le_mul_of_nonneg_left (hworst y) t0
  have level : ∀ T : ℝ, (1 - t) * (T + ε) + t * T0 = T + repairCost ε μ T0 T := by
    intro T
    rw [tc]
    linarith
  have wa : (1 - t) * (optRisk P 1 + ε) + t * T0 ≤ optRisk P 1 + δ := by
    rw [level]
    linarith
  have h : ∃ v, RefitAttains P δ b v (optRisk P b + repairCost ε μ T0 (optRisk P b)) :=
    refit_construct P b δ ε (optRisk P b + repairCost ε μ T0 (optRisk P b)) T0 t t p q r hr
      t0 t1 t0 t1 hnoise hp hq tf tf (repair_mean t0 t1 tm hp.2.2.1 hmean)
      (repair_mean t0 t1 tm hq.2.2.1 hmean) wa (le_of_eq (level (optRisk P b)))
  have k := refitRisk_sandwich P δ b (optRisk P b + repairCost ε μ T0 (optRisk P b)) h
  have k1 := k.1
  have k2 := k.2
  refine ⟨?_, ?_, repairCost_uniform hε hμ hT0 (optRisk_nonneg P b hfb)⟩
  · linarith
  · linarith

/-- Section 4, mixed regime. If the full-review optimizer has mean margin ε, slack
δ ≥ ε suffices while only the scarce decoder uses the safeguard repair. -/
theorem refit_continuity_mixed {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (b δ ε μ T0 : ℝ) (hb : 0 ≤ b) (hε : 0 ≤ ε) (hμ : 0 < μ)
    (hnoise : ∀ y, noiseRate P y ≤ ε) (r : M → α → ℝ) (hr : IsLottery r)
    (hmean : wmean P (freeErr P r) ≤ P.ceiling - μ)
    (hworst : ∀ y, freeErr P r y ≤ T0)
    (p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ)
    (hp : Attains P 1 p (optRisk P 1))
    (gp : wmean P (classErr P p) ≤ P.ceiling - ε) (hδ : ε ≤ δ) :
    0 ≤ refitRisk P δ b - optRisk P b ∧
      refitRisk P δ b - optRisk P b ≤ repairCost ε μ T0 (optRisk P b) := by
  have hg : wmean P (freeErr P r) ≤ P.ceiling := by linarith
  have hfb := free_feasible P b hb r hr hg
  obtain ⟨q, hq⟩ := (optRisk_attained P b hfb).1
  obtain ⟨t, t0, t1, tm, tc⟩ := repair_weight hε hμ
  have tf : ∀ y, t * freeErr P r y ≤ t * T0 :=
    fun y => mul_le_mul_of_nonneg_left (hworst y) t0
  have zf : ∀ y, 0 * freeErr P r y ≤ 0 * T0 := by
    intro y
    simp
  have level : (1 - t) * (optRisk P b + ε) + t * T0 =
      optRisk P b + repairCost ε μ T0 (optRisk P b) := by
    rw [tc]
    linarith
  have ma : (1 - 0) * (wmean P (classErr P p) + ε) + 0 * wmean P (freeErr P r) ≤
      P.ceiling := by
    linarith
  have wa : (1 - 0) * (optRisk P 1 + ε) + 0 * T0 ≤ optRisk P 1 + δ := by
    linarith
  have h : ∃ v, RefitAttains P δ b v (optRisk P b + repairCost ε μ T0 (optRisk P b)) :=
    refit_construct P b δ ε (optRisk P b + repairCost ε μ T0 (optRisk P b)) T0 0 t p q r hr
      (le_refl 0) zero_le_one t0 t1 hnoise hp hq zf tf ma
      (repair_mean t0 t1 tm hq.2.2.1 hmean) wa (le_of_eq level)
  have k := refitRisk_sandwich P δ b (optRisk P b + repairCost ε μ T0 (optRisk P b)) h
  have k1 := k.1
  have k2 := k.2
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

/-- Uniform continuity at fixed safeguard margin: slack ε (1 + 1/μ) always suffices for
a gap of at most ε (1 + 1/μ), whatever the instance and budget. -/
theorem refit_continuity_uniform {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (b δ ε μ T0 : ℝ) (hb : 0 ≤ b) (hε : 0 ≤ ε) (hμ : 0 < μ)
    (hnoise : ∀ y, noiseRate P y ≤ ε) (r : M → α → ℝ) (hr : IsLottery r)
    (hmean : wmean P (freeErr P r) ≤ P.ceiling - μ)
    (hworst : ∀ y, freeErr P r y ≤ T0) (hT0 : T0 ≤ 1)
    (hδ : ε * (1 + 1 / μ) ≤ δ) :
    0 ≤ refitRisk P δ b - optRisk P b ∧
      refitRisk P δ b - optRisk P b ≤ ε * (1 + 1 / μ) := by
  have hg : wmean P (freeErr P r) ≤ P.ceiling := by linarith
  have h1 : repairCost ε μ T0 (optRisk P 1) ≤ ε * (1 + 1 / μ) :=
    repairCost_uniform hε hμ hT0
      (optRisk_nonneg P 1 (free_feasible P 1 zero_le_one r hr hg))
  have k := refit_continuity_safeguard P b δ ε μ T0 hb hε hμ hnoise r hr hmean hworst hT0
    (le_trans h1 hδ)
  exact ⟨k.1, le_trans k.2.1 k.2.2⟩

/-! ## Part 8. The eight-class instance and bounds for arbitrary policies (Section 3)

Labels are triples (kind, pair, position). Kind `true` gives the A labels, position
`true` the odd ones, so (true, g, true) is the noisy A label of pair g. Observation
`none` is h, `some (inl g)` is a_g and `some (inr j)` is c_j. -/

/-- Conditional average of an atom cost at observation m. -/
noncomputable def avgL {M K : Type} [Fintype K] (p : M → K → ℝ) (m : M) (c : K → ℝ) : ℝ :=
  ∑ k, p m k * c k

/-- A linear inequality valid for every deterministic plan holds on average. -/
theorem avg_six {M K : Type} [Fintype K] {p : M → K → ℝ} (hp : IsLottery p) (m : M)
    (c x1 x2 x3 x4 x5 x6 : ℝ) (f1 f2 f3 f4 f5 f6 : K → ℝ)
    (h : ∀ k, c ≤ x1 * f1 k + x2 * f2 k + x3 * f3 k + x4 * f4 k + x5 * f5 k + x6 * f6 k) :
    c ≤ x1 * avgL p m f1 + x2 * avgL p m f2 + x3 * avgL p m f3 + x4 * avgL p m f4 +
      x5 * avgL p m f5 + x6 * avgL p m f6 := by
  have k : ∑ i, p m i * c ≤ ∑ i, (x1 * (p m i * f1 i) + x2 * (p m i * f2 i) +
      x3 * (p m i * f3 i) + x4 * (p m i * f4 i) + x5 * (p m i * f5 i) +
      x6 * (p m i * f6 i)) := by
    apply Finset.sum_le_sum
    intro i _
    have t := mul_le_mul_of_nonneg_left (h i) (hp.1 m i)
    linarith
  rw [← Finset.sum_mul, hp.2 m, one_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at k
  exact k

theorem avg_range {M K : Type} [Fintype K] {p : M → K → ℝ} (hp : IsLottery p) (m : M)
    (f : K → ℝ) (h : ∀ k, 0 ≤ f k ∧ f k ≤ 1) : 0 ≤ avgL p m f ∧ avgL p m f ≤ 1 := by
  have a := avg_six hp m 0 1 0 0 0 0 0 f f f f f f (fun k => by
    have t := (h k).1
    linarith)
  have b := avg_six hp m (-1) (-1) 0 0 0 0 0 f f f f f f (fun k => by
    have t := (h k).2
    linarith)
  exact ⟨by linarith, by linarith⟩

theorem sum_ite_mul {K : Type} [Fintype K] [DecidableEq K] (a : K) (v : ℝ) (c : K → ℝ) :
    ∑ k, (if k = a then v else 0) * c k = v * c a := by
  have g : (∑ k, (if k = a then v else 0) * c k) = (if a = a then v else 0) * c a :=
    Finset.sum_eq_single a (fun k _ hk => by simp [hk])
      (fun hn => absurd (Finset.mem_univ a) hn)
  exact g.trans (by simp)

theorem ite_nonneg_real {c : Prop} [Decidable c] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (if c then a else b) := by
  by_cases h : c <;> simp [h, ha, hb]

theorem sum_labels (F : Prod Bool (Prod Bool Bool) → ℝ) :
    ∑ y, F y = F ⟨true, true, true⟩ + F ⟨true, true, false⟩ + F ⟨true, false, true⟩ +
      F ⟨true, false, false⟩ + F ⟨false, true, true⟩ + F ⟨false, true, false⟩ +
      F ⟨false, false, true⟩ + F ⟨false, false, false⟩ := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  linarith

theorem sum_obs (F : Option (Sum Bool (Prod Bool Bool)) → ℝ) :
    ∑ m, F m = F none + F (some (Sum.inl true)) + F (some (Sum.inl false)) +
      F (some (Sum.inr ⟨true, true⟩)) + F (some (Sum.inr ⟨true, false⟩)) +
      F (some (Sum.inr ⟨false, true⟩)) + F (some (Sum.inr ⟨false, false⟩)) := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_bool]
  linarith

/-- Probability of each of the two erroneous responses: ε/2 for odd A labels, else 0. -/
noncomputable def noiseHalf (ε : ℝ) (y : Prod Bool (Prod Bool Bool)) : ℝ :=
  if y.1 = true ∧ y.2.2 = true then ε / 2 else 0

/-- Response channel: an odd A label of pair g answers either B label of pair g with
probability ε/2 each. Every other label answers itself. -/
noncomputable def channel (ε : ℝ) (y h : Prod Bool (Prod Bool Bool)) : ℝ :=
  (if h = y then 1 - 2 * noiseHalf ε y else 0) +
    (if h = ⟨false, y.2.1, true⟩ then noiseHalf ε y else 0) +
    (if h = ⟨false, y.2.1, false⟩ then noiseHalf ε y else 0)

/-- Free observation laws of the eight-class example. -/
noncomputable def obsLaw (y : Prod Bool (Prod Bool Bool)) :
    Option (Sum Bool (Prod Bool Bool)) → ℝ
  | none => if y.1 = true then 79 / 80 else 0
  | some (Sum.inl g) => if y.2.1 = g then (if y.1 = true then 1 / 80 else 14 / 80) else 0
  | some (Sum.inr j) => if y.1 = true ∨ y.2 = j then 0 else 22 / 80

/-- Marginal observation probabilities under the uniform prior. -/
noncomputable def obsWt : Option (Sum Bool (Prod Bool Bool)) → ℝ
  | none => 79 / 160
  | some (Sum.inl _) => 3 / 64
  | some (Sum.inr _) => 33 / 320

theorem noiseHalf_bounds {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (y : Prod Bool (Prod Bool Bool)) :
    0 ≤ noiseHalf ε y ∧ 0 ≤ 1 - 2 * noiseHalf ε y := by
  unfold noiseHalf
  by_cases h : y.1 = true ∧ y.2.2 = true
  · rw [if_pos h]
    exact ⟨by linarith, by linarith⟩
  · rw [if_neg h]
    exact ⟨le_refl 0, by norm_num⟩

theorem channel_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (y h : Prod Bool (Prod Bool Bool)) : 0 ≤ channel ε y h := by
  have b := noiseHalf_bounds h0 h1 y
  unfold channel
  exact add_nonneg (add_nonneg (ite_nonneg_real b.2 (le_refl 0))
    (ite_nonneg_real b.1 (le_refl 0))) (ite_nonneg_real b.1 (le_refl 0))

theorem obsLaw_nonneg (y : Prod Bool (Prod Bool Bool))
    (m : Option (Sum Bool (Prod Bool Bool))) : 0 ≤ obsLaw y m := by
  cases m with
  | none =>
    first
      | (simp only [obsLaw]; exact ite_nonneg_real (by norm_num) (le_refl 0))
      | (unfold obsLaw; split <;> norm_num)
  | some m =>
    cases m with
    | inl g =>
      first
        | (simp only [obsLaw]; exact ite_nonneg_real (ite_nonneg_real (by norm_num) (by norm_num)) (le_refl 0))
        | (unfold obsLaw; split <;> norm_num <;> split <;> norm_num)
    | inr j =>
      first
        | (simp only [obsLaw]; exact ite_nonneg_real (le_refl 0) (by norm_num))
        | (unfold obsLaw; split <;> norm_num)

theorem channel_sum (ε : ℝ) (y : Prod Bool (Prod Bool Bool))
    (c : Prod Bool (Prod Bool Bool) → ℝ) :
    ∑ h, channel ε y h * c h = (1 - 2 * noiseHalf ε y) * c y +
      noiseHalf ε y * c ⟨false, y.2.1, true⟩ + noiseHalf ε y * c ⟨false, y.2.1, false⟩ := by
  have t : ∀ h, channel ε y h * c h =
      (if h = y then 1 - 2 * noiseHalf ε y else 0) * c h +
        (if h = ⟨false, y.2.1, true⟩ then noiseHalf ε y else 0) * c h +
        (if h = ⟨false, y.2.1, false⟩ then noiseHalf ε y else 0) * c h := by
    intro h
    unfold channel
    first
      | rw [add_mul, add_mul]
      | linarith
  first
    | rw [Finset.sum_congr rfl (fun h _ => t h), Finset.sum_add_distrib,
        Finset.sum_add_distrib, sum_ite_mul, sum_ite_mul, sum_ite_mul]
    | simp only [channel, add_mul, Finset.sum_add_distrib, sum_ite_mul]

theorem obs_row (ε : ℝ) (y : Prod Bool (Prod Bool Bool))
    (m : Option (Sum Bool (Prod Bool Bool))) :
    ∑ h, obsLaw y m * channel ε y h = obsLaw y m := by
  have k := channel_sum ε y (fun _ => (1 : ℝ))
  simp only [mul_one] at k
  rw [← Finset.mul_sum, k]
  linarith

theorem law_total (ε : ℝ) (y : Prod Bool (Prod Bool Bool)) :
    ∑ m, ∑ h, obsLaw y m * channel ε y h = 1 := by
  have e : (∑ m, ∑ h, obsLaw y m * channel ε y h) = ∑ m, obsLaw y m :=
    Finset.sum_congr rfl (fun m _ => obs_row ε y m)
  rw [e, sum_obs]
  obtain ⟨a, g, k⟩ := y
  first
    | (cases a <;> cases g <;> cases k <;> norm_num [obsLaw] <;> linarith)
    | (cases a <;> cases g <;> cases k <;> simp [obsLaw] <;> norm_num)

theorem eighth_sum : ∑ _y : Prod Bool (Prod Bool Bool), (1 / 8 : ℝ) = 1 := by
  first
    | (rw [sum_labels]; norm_num)
    | norm_num [Fintype.card_prod, Fintype.card_bool]

/-- The eight-class instance with uniform prior and mean weights. The ceiling is the
written raw error 445/640 plus one percentage point. -/
noncomputable def eightClass (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Problem (Prod Bool (Prod Bool Bool)) (Option (Sum Bool (Prod Bool Bool))) :=
  ⟨(fun _ => 1 / 8), (fun y m h => obsLaw y m * channel ε y h), (fun _ => 1 / 8),
    (445 / 640 + 1 / 100), (fun _ => by norm_num), eighth_sum,
    (fun y m h => mul_nonneg (obsLaw_nonneg y m) (channel_nonneg h0 h1 y h)),
    (law_total ε), (fun _ => by norm_num), eighth_sum⟩

theorem eight_law {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Prod Bool (Prod Bool Bool))
    (m : Option (Sum Bool (Prod Bool Bool))) (h : Prod Bool (Prod Bool Bool)) :
    (eightClass ε h0 h1).law y m h = obsLaw y m * channel ε y h := rfl

theorem eight_prior {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Prod Bool (Prod Bool Bool)) :
    (eightClass ε h0 h1).classPrior y = 1 / 8 := rfl

/-- Loss of a plan on class y conditional on the observation. The channel does not
depend on the observation given the class. -/
noncomputable def qLoss (ε : ℝ) (y : Prod Bool (Prod Bool Bool))
    (i : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)))) : ℝ :=
  (1 - 2 * noiseHalf ε y) * miss (planAct i y) y +
    noiseHalf ε y * miss (planAct i ⟨false, y.2.1, true⟩) y +
    noiseHalf ε y * miss (planAct i ⟨false, y.2.1, false⟩) y

/-- Purchase indicator of a plan. -/
noncomputable def paid {α : Type} (i : Prod Bool (Prod (α → Bool) (Bool → α))) : ℝ :=
  if i.1 = true then 1 else 0

theorem eight_law_sum {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Prod Bool (Prod Bool Bool))
    (m : Option (Sum Bool (Prod Bool Bool))) (c : Prod Bool (Prod Bool Bool) → ℝ) :
    ∑ h, (eightClass ε h0 h1).law y m h * c h =
      obsLaw y m * ((1 - 2 * noiseHalf ε y) * c y +
        noiseHalf ε y * c ⟨false, y.2.1, true⟩ +
        noiseHalf ε y * c ⟨false, y.2.1, false⟩) := by
  have t : (∑ h, (eightClass ε h0 h1).law y m h * c h) =
      ∑ h, obsLaw y m * (channel ε y h * c h) := by
    apply Finset.sum_congr rfl
    intro h _
    rw [eight_law h0 h1 y m h, mul_assoc]
  rw [t, ← Finset.mul_sum, channel_sum ε y c]

/-- Classwise response error of the instance: twice `noiseHalf`, that is ε on the odd
A labels and zero on every other label. -/
theorem eight_noiseRate {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (y : Prod Bool (Prod Bool Bool)) :
    noiseRate (eightClass ε h0 h1) y = 2 * noiseHalf ε y := by
  have hin : (1 - 2 * noiseHalf ε y) * miss y y +
      noiseHalf ε y * miss (⟨false, y.2.1, true⟩ : Prod Bool (Prod Bool Bool)) y +
      noiseHalf ε y * miss (⟨false, y.2.1, false⟩ : Prod Bool (Prod Bool Bool)) y =
      2 * noiseHalf ε y := by
    have z : miss y y = 0 := miss_eq_zero rfl
    by_cases h : y.1 = true
    · have n : ∀ k : Bool,
          miss (⟨false, y.2.1, k⟩ : Prod Bool (Prod Bool Bool)) y = 1 := by
        intro k
        apply miss_eq_one
        intro e
        have e1 : false = y.1 := congrArg Prod.fst e
        have e2 : false = true := e1.trans h
        exact absurd e2 (by decide)
      rw [z, n true, n false]
      linarith
    · have w : noiseHalf ε y = 0 := by
        have k : ¬ (y.1 = true ∧ y.2.2 = true) := fun e => h e.1
        unfold noiseHalf
        exact if_neg k
      rw [w, z]
      linarith
  have t : noiseRate (eightClass ε h0 h1) y =
      ∑ m, obsLaw y m * (2 * noiseHalf ε y) := by
    unfold noiseRate noiseAt
    apply Finset.sum_congr rfl
    intro m _
    have k : (∑ h : Prod Bool (Prod Bool Bool),
        (eightClass ε h0 h1).law y m h * miss h y) =
        obsLaw y m * ((1 - 2 * noiseHalf ε y) * miss y y +
          noiseHalf ε y * miss (⟨false, y.2.1, true⟩ : Prod Bool (Prod Bool Bool)) y +
          noiseHalf ε y * miss (⟨false, y.2.1, false⟩ : Prod Bool (Prod Bool Bool)) y) :=
      eight_law_sum h0 h1 y m (fun h => miss h y)
    rw [hin] at k
    exact k
  have e : (∑ m, ∑ h, obsLaw y m * channel ε y h) = ∑ m, obsLaw y m :=
    Finset.sum_congr rfl (fun m _ => obs_row ε y m)
  have s : (∑ m, obsLaw y m) = 1 := e.symm.trans (law_total ε y)
  rw [t, ← Finset.sum_mul, s, one_mul]

theorem eight_planLoss {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Prod Bool (Prod Bool Bool))
    (m : Option (Sum Bool (Prod Bool Bool)))
    (i : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)))) :
    planLoss (eightClass ε h0 h1) y m i = obsLaw y m * qLoss ε y i := by
  unfold planLoss qLoss
  exact eight_law_sum h0 h1 y m (fun h => miss (planAct i h) y)

theorem eight_obsMass {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (m : Option (Sum Bool (Prod Bool Bool))) :
    obsMass (eightClass ε h0 h1) m = obsWt m := by
  have e : obsMass (eightClass ε h0 h1) m = ∑ y, 1 / 8 * obsLaw y m := by
    unfold obsMass
    apply Finset.sum_congr rfl
    intro y _
    have t : (∑ h, (eightClass ε h0 h1).law y m h) = obsLaw y m := obs_row ε y m
    rw [t, eight_prior h0 h1 y]
  rw [e, sum_labels]
  cases m with
  | none => norm_num [obsLaw, obsWt]
  | some m =>
    cases m with
    | inl g => cases g <;> norm_num [obsLaw, obsWt]
    | inr j =>
      obtain ⟨j, k⟩ := j
      cases j <;> cases k <;> norm_num [obsLaw, obsWt]

theorem eight_classErr {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (p) (y) :
    classErr (eightClass ε h0 h1) p y = ∑ m, obsLaw y m * avgL p m (qLoss ε y) := by
  unfold classErr expectCost avgL
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eight_planLoss h0 h1 y m i]
  first
    | exact mul_left_comm (p m i) (obsLaw y m) (qLoss ε y i)
    | linarith

theorem eight_buyRate {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (p) :
    buyRate (eightClass ε h0 h1) p = ∑ m, obsWt m * avgL p m paid := by
  have t : ∀ m : Option (Sum Bool (Prod Bool Bool)),
      (∑ i, p m i * (obsMass (eightClass ε h0 h1) m * paid i)) =
        obsWt m * ∑ i, p m i * paid i := by
    intro m
    rw [eight_obsMass h0 h1 m, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm (p m i) (obsWt m) (paid i)
  unfold buyRate expectCost avgL
  exact Finset.sum_congr rfl (fun m _ => t m)

theorem expand_A (g k : Bool) (D : Option (Sum Bool (Prod Bool Bool)) → ℝ) :
    ∑ m, obsLaw ⟨true, g, k⟩ m * D m =
      79 / 80 * D none + 1 / 80 * D (some (Sum.inl g)) := by
  rw [sum_obs]
  first
    | (cases g <;> norm_num [obsLaw] <;> linarith)
    | (cases g <;> cases k <;> simp [obsLaw] <;> linarith)

theorem expand_B (g k : Bool) (D : Option (Sum Bool (Prod Bool Bool)) → ℝ) :
    ∑ m, obsLaw ⟨false, g, k⟩ m * D m = 14 / 80 * D (some (Sum.inl g)) + 22 / 80 *
      (D (some (Sum.inr ⟨true, true⟩)) + D (some (Sum.inr ⟨true, false⟩)) +
        D (some (Sum.inr ⟨false, true⟩)) + D (some (Sum.inr ⟨false, false⟩)) -
        D (some (Sum.inr ⟨g, k⟩))) := by
  rw [sum_obs]
  first
    | (cases g <;> cases k <;> norm_num [obsLaw] <;> linarith)
    | (cases g <;> cases k <;> simp [obsLaw] <;> linarith)

theorem err_A {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (p) (g k : Bool) :
    classErr (eightClass ε h0 h1) p ⟨true, g, k⟩ =
      79 / 80 * avgL p none (qLoss ε ⟨true, g, k⟩) +
        1 / 80 * avgL p (some (Sum.inl g)) (qLoss ε ⟨true, g, k⟩) :=
  (eight_classErr h0 h1 p ⟨true, g, k⟩).trans
    (expand_A g k (fun m => avgL p m (qLoss ε ⟨true, g, k⟩)))

theorem err_B {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (p) (g k : Bool) :
    classErr (eightClass ε h0 h1) p ⟨false, g, k⟩ =
      14 / 80 * avgL p (some (Sum.inl g)) (qLoss ε ⟨false, g, k⟩) + 22 / 80 *
        (avgL p (some (Sum.inr ⟨true, true⟩)) (qLoss ε ⟨false, g, k⟩) +
          avgL p (some (Sum.inr ⟨true, false⟩)) (qLoss ε ⟨false, g, k⟩) +
          avgL p (some (Sum.inr ⟨false, true⟩)) (qLoss ε ⟨false, g, k⟩) +
          avgL p (some (Sum.inr ⟨false, false⟩)) (qLoss ε ⟨false, g, k⟩) -
          avgL p (some (Sum.inr ⟨g, k⟩)) (qLoss ε ⟨false, g, k⟩)) :=
  (eight_classErr h0 h1 p ⟨false, g, k⟩).trans
    (expand_B g k (fun m => avgL p m (qLoss ε ⟨false, g, k⟩)))

/-! ### Decoder slots of a deterministic plan -/

theorem miss_two {α : Type} [DecidableEq α] (v : α) {a b : α} (h : a ≠ b) :
    1 ≤ miss v a + miss v b := by
  by_cases e : v = a
  · have k : miss v b = 1 := miss_eq_one (fun e' => h (e.symm.trans e'))
    have n := miss_nonneg v a
    linarith
  · have k := miss_eq_one e
    have n := miss_nonneg v b
    linarith

theorem miss_three {α : Type} [DecidableEq α] (v : α) {a b c : α}
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) : 2 ≤ miss v a + miss v b + miss v c := by
  by_cases e : v = a
  · have k : miss v b = 1 := miss_eq_one (fun e' => h.1 (e.symm.trans e'))
    have l : miss v c = 1 := miss_eq_one (fun e' => h.2.1 (e.symm.trans e'))
    have n := miss_nonneg v a
    linarith
  · have k := miss_eq_one e
    have l := miss_two v h.2.2
    linarith

theorem miss_four {α : Type} [DecidableEq α] (v : α) {a b c d : α}
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    3 ≤ miss v a + miss v b + miss v c + miss v d := by
  by_cases e : v = a
  · have k : miss v b = 1 := miss_eq_one (fun e' => h.1 (e.symm.trans e'))
    have l : miss v c = 1 := miss_eq_one (fun e' => h.2.1 (e.symm.trans e'))
    have q : miss v d = 1 := miss_eq_one (fun e' => h.2.2.1 (e.symm.trans e'))
    have n := miss_nonneg v a
    linarith
  · have k := miss_eq_one e
    have l := miss_three v h.2.2.2
    linarith

theorem miss_two_slots {α : Type} [DecidableEq α]
    (i : Prod Bool (Prod (α → Bool) (Bool → α))) (h y : α) :
    miss (i.2.2 true) y + miss (i.2.2 false) y - 1 ≤ miss (planAct i h) y := by
  have e : planAct i h = i.2.2 true ∨ planAct i h = i.2.2 false :=
    range_two i.2.2 (i.1 && i.2.1 h)
  have a := miss_le_one (i.2.2 true) y
  have b := miss_le_one (i.2.2 false) y
  cases e with
  | inl e =>
    rw [e]
    linarith
  | inr e =>
    rw [e]
    linarith

theorem paid_cases {α : Type} (i : Prod Bool (Prod (α → Bool) (Bool → α))) :
    (i.1 = true ∧ paid i = 1) ∨ (i.1 = false ∧ paid i = 0) := by
  unfold paid
  by_cases h : i.1 = true
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨by simpa using h, if_neg h⟩

theorem paid_range {α : Type} (i : Prod Bool (Prod (α → Bool) (Bool → α))) :
    0 ≤ paid i ∧ paid i ≤ 1 := by
  cases paid_cases i with
  | inl e => exact ⟨by linarith [e.2], by linarith [e.2]⟩
  | inr e => exact ⟨by linarith [e.2], by linarith [e.2]⟩

theorem qLoss_ge {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Prod Bool (Prod Bool Bool))
    (i : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)))) (c : ℝ)
    (h : ∀ r, c ≤ miss (planAct i r) y) : c ≤ qLoss ε y i := by
  have b := noiseHalf_bounds h0 h1 y
  have k1 := mul_le_mul_of_nonneg_left (h y) b.2
  have k2 := mul_le_mul_of_nonneg_left (h ⟨false, y.2.1, true⟩) b.1
  have k3 := mul_le_mul_of_nonneg_left (h ⟨false, y.2.1, false⟩) b.1
  unfold qLoss
  linarith

theorem qLoss_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y) (i) : 0 ≤ qLoss ε y i :=
  qLoss_ge h0 h1 y i 0 (fun r => miss_nonneg (planAct i r) y)

theorem slot_free {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Prod Bool (Prod Bool Bool))
    (i : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)))) (hb : i.1 = false) :
    miss (i.2.2 false) y ≤ qLoss ε y i := by
  apply qLoss_ge h0 h1 y i
  intro r
  have e : planAct i r = i.2.2 false :=
    congrArg i.2.2 (by simp [hb] : (i.1 && i.2.1 r) = false)
  exact le_of_eq (congrArg (fun z => miss z y) e.symm)

theorem qLoss_clean (ε : ℝ) (y : Prod Bool (Prod Bool Bool))
    (i : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)))) (h : noiseHalf ε y = 0) :
    qLoss ε y i = miss (planAct i y) y := by
  unfold qLoss
  rw [h]
  linarith

theorem slots_three {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (a b c : Prod Bool (Prod Bool Bool))
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (i) :
    2 ≤ qLoss ε a i + qLoss ε b i + qLoss ε c i + paid i := by
  have t := miss_three (i.2.2 true) h
  have f := miss_three (i.2.2 false) h
  cases paid_cases i with
  | inl e =>
    have s : ∀ y, miss (i.2.2 true) y + miss (i.2.2 false) y - 1 ≤ qLoss ε y i := fun y =>
      qLoss_ge h0 h1 y i _ (fun r => miss_two_slots i r y)
    linarith [s a, s b, s c, e.2]
  | inr e =>
    have s : ∀ y, miss (i.2.2 false) y ≤ qLoss ε y i := fun y =>
      slot_free h0 h1 y i e.1
    linarith [s a, s b, s c, e.2]

theorem slots_four {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (a b c d : Prod Bool (Prod Bool Bool))
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) (i) :
    3 ≤ qLoss ε a i + qLoss ε b i + qLoss ε c i + qLoss ε d i + paid i := by
  have t := miss_four (i.2.2 true) h
  have f := miss_four (i.2.2 false) h
  cases paid_cases i with
  | inl e =>
    have s : ∀ y, miss (i.2.2 true) y + miss (i.2.2 false) y - 1 ≤ qLoss ε y i := fun y =>
      qLoss_ge h0 h1 y i _ (fun r => miss_two_slots i r y)
    linarith [s a, s b, s c, s d, e.2]
  | inr e =>
    have s : ∀ y, miss (i.2.2 false) y ≤ qLoss ε y i := fun y =>
      slot_free h0 h1 y i e.1
    linarith [s a, s b, s c, s d, e.2]

/-- Indicator that a question separates the two B labels of pair g. -/
noncomputable def splitB (g : Bool) (f : Prod Bool (Prod Bool Bool) → Bool) : ℝ :=
  if f ⟨false, g, true⟩ = f ⟨false, g, false⟩ then 0 else 1

/-- Indicator of a purchased question separating the two B labels of pair g. -/
noncomputable def sepPaid (g : Bool)
    (i : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)))) : ℝ :=
  paid i * splitB g i.2.1

theorem splitB_zero {g : Bool} {f : Prod Bool (Prod Bool Bool) → Bool}
    (h : f ⟨false, g, true⟩ = f ⟨false, g, false⟩) : splitB g f = 0 := by
  unfold splitB
  exact if_pos h

theorem splitB_one {g : Bool} {f : Prod Bool (Prod Bool Bool) → Bool}
    (h : ¬ f ⟨false, g, true⟩ = f ⟨false, g, false⟩) : splitB g f = 1 := by
  unfold splitB
  exact if_neg h

theorem splitB_range (g : Bool) (f : Prod Bool (Prod Bool Bool) → Bool) :
    0 ≤ splitB g f ∧ splitB g f ≤ 1 := by
  unfold splitB
  by_cases h : f ⟨false, g, true⟩ = f ⟨false, g, false⟩ <;> simp [h]

theorem sepPaid_range (g : Bool) (i) : 0 ≤ sepPaid g i ∧ sepPaid g i ≤ 1 := by
  have s := splitB_range g i.2.1
  unfold sepPaid
  cases paid_cases i with
  | inl e =>
    rw [e.2, one_mul]
    exact s
  | inr e =>
    rw [e.2, zero_mul]
    exact ⟨le_refl 0, zero_le_one⟩

/-- Dual inequality at a_g: only a purchased question separating the B labels can beat
the price of review. This contains l ≤ 1 + p and the slot count k + l ≤ 1 + r. -/
theorem a_half {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (g : Bool) (i) :
    50 ≤ 4 * qLoss ε ⟨true, g, true⟩ i + 4 * qLoss ε ⟨true, g, false⟩ i +
      42 * qLoss ε ⟨false, g, true⟩ i + 42 * qLoss ε ⟨false, g, false⟩ i +
      30 * paid i + 12 * sepPaid g i := by
  have s := slots_four h0 h1 ⟨true, g, true⟩ ⟨true, g, false⟩ ⟨false, g, true⟩
    ⟨false, g, false⟩ (by simp) i
  have n1 := qLoss_nonneg h0 h1 ⟨true, g, true⟩ i
  have n2 := qLoss_nonneg h0 h1 ⟨true, g, false⟩ i
  have n3 := qLoss_nonneg h0 h1 ⟨false, g, true⟩ i
  have n4 := qLoss_nonneg h0 h1 ⟨false, g, false⟩ i
  have hne : (⟨false, g, true⟩ : Prod Bool (Prod Bool Bool)) ≠ ⟨false, g, false⟩ := by simp
  have sd : sepPaid g i = paid i * splitB g i.2.1 := rfl
  cases paid_cases i with
  | inr e =>
    have k := miss_two (i.2.2 false) hne
    have l1 := slot_free h0 h1 ⟨false, g, true⟩ i e.1
    have l2 := slot_free h0 h1 ⟨false, g, false⟩ i e.1
    rw [e.2] at s
    rw [sd, e.2]
    linarith
  | inl e =>
    rw [e.2] at s
    by_cases hs : i.2.1 ⟨false, g, true⟩ = i.2.1 ⟨false, g, false⟩
    · have z : splitB g i.2.1 = 0 := splitB_zero hs
      have k := miss_two (planAct i ⟨false, g, true⟩) hne
      have l1 := qLoss_clean ε ⟨false, g, true⟩ i (by simp [noiseHalf])
      have l2 := qLoss_clean ε ⟨false, g, false⟩ i (by simp [noiseHalf])
      have same : planAct i ⟨false, g, false⟩ = planAct i ⟨false, g, true⟩ :=
        congrArg (fun b => i.2.2 (i.1 && b)) hs.symm
      rw [same] at l2
      rw [sd, z, e.2]
      linarith
    · have z : splitB g i.2.1 = 1 := splitB_one hs
      rw [sd, z, e.2]
      linarith

/-- Quantitative noise loss at a_g, including plans that decode the even A label
incorrectly: a purchased B-separating question costs at least ε/2 in summed A loss. -/
theorem a_full {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (g : Bool) (i) :
    ε / 2 * sepPaid g i ≤ qLoss ε ⟨true, g, true⟩ i + qLoss ε ⟨true, g, false⟩ i := by
  have n1 := qLoss_nonneg h0 h1 ⟨true, g, true⟩ i
  have n2 := qLoss_nonneg h0 h1 ⟨true, g, false⟩ i
  have sd : sepPaid g i = paid i * splitB g i.2.1 := rfl
  cases paid_cases i with
  | inr e =>
    rw [sd, e.2]
    linarith
  | inl e =>
    by_cases hs : i.2.1 ⟨false, g, true⟩ = i.2.1 ⟨false, g, false⟩
    · have z : splitB g i.2.1 = 0 := splitB_zero hs
      rw [sd, z, e.2]
      linarith
    · have z : splitB g i.2.1 = 1 := splitB_one hs
      rw [sd, z, e.2]
      by_cases hA : planAct i ⟨true, g, false⟩ = ⟨true, g, false⟩
      · have act : ∀ r, planAct i r = i.2.2 (i.2.1 r) := fun r =>
          congrArg i.2.2 (by simp [e.1] : (i.1 && i.2.1 r) = i.2.1 r)
        have key : 1 ≤ miss (planAct i ⟨false, g, true⟩) ⟨true, g, true⟩ +
            miss (planAct i ⟨false, g, false⟩) ⟨true, g, true⟩ := by
          have m1 := miss_nonneg (planAct i ⟨false, g, true⟩) ⟨true, g, true⟩
          have m2 := miss_nonneg (planAct i ⟨false, g, false⟩) ⟨true, g, true⟩
          cases bool_third (i.2.1 ⟨false, g, true⟩) (i.2.1 ⟨false, g, false⟩)
              (i.2.1 ⟨true, g, false⟩) with
          | inl h => exact absurd h hs
          | inr h =>
            cases h with
            | inl h =>
              have q : planAct i ⟨false, g, true⟩ = ⟨true, g, false⟩ :=
                (act _).trans ((congrArg i.2.2 h.symm).trans ((act _).symm.trans hA))
              have m : miss (planAct i ⟨false, g, true⟩) ⟨true, g, true⟩ = 1 :=
                miss_eq_one (by
                  rw [q]
                  simp)
              linarith
            | inr h =>
              have q : planAct i ⟨false, g, false⟩ = ⟨true, g, false⟩ :=
                (act _).trans ((congrArg i.2.2 h.symm).trans ((act _).symm.trans hA))
              have m : miss (planAct i ⟨false, g, false⟩) ⟨true, g, true⟩ = 1 :=
                miss_eq_one (by
                  rw [q]
                  simp)
              linarith
        have b := noiseHalf_bounds h0 h1 ⟨true, g, true⟩
        have k0 := mul_nonneg b.2 (miss_nonneg (planAct i ⟨true, g, true⟩) ⟨true, g, true⟩)
        have k1 := mul_le_mul_of_nonneg_left key b.1
        have e1 : noiseHalf ε ⟨true, g, true⟩ = ε / 2 := by simp [noiseHalf]
        have ex : qLoss ε ⟨true, g, true⟩ i =
            (1 - 2 * noiseHalf ε ⟨true, g, true⟩) *
              miss (planAct i ⟨true, g, true⟩) ⟨true, g, true⟩ +
            noiseHalf ε ⟨true, g, true⟩ *
              miss (planAct i ⟨false, g, true⟩) ⟨true, g, true⟩ +
            noiseHalf ε ⟨true, g, true⟩ *
              miss (planAct i ⟨false, g, false⟩) ⟨true, g, true⟩ := rfl
        linarith
      · have l := qLoss_clean ε ⟨true, g, false⟩ i (by simp [noiseHalf])
        have m := miss_eq_one hA
        linarith

/-! ### Bounds for arbitrary randomized policies -/

/-- Error bound for any policy on the instance, whatever its budget. S is the summed
purchased mass of B-separating questions at the two a observations. -/
theorem review_lower {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {T : ℝ}
    {p : Option (Sum Bool (Prod Bool Bool)) →
      Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
        (Bool → Prod Bool (Prod Bool Bool))) → ℝ}
    (hp : IsLottery p) (hT : ∀ y, classErr (eightClass ε h0 h1) p y ≤ T) :
    316 + ε * (avgL p (some (Sum.inl true)) (sepPaid true) +
      avgL p (some (Sum.inl false)) (sepPaid false)) ≤ 640 * T := by
  have a := fun (g k : Bool) =>
    le_trans (le_of_eq (err_A h0 h1 p g k).symm) (hT ⟨true, g, k⟩)
  have s := avg_six hp none 3 1 1 1 1 1 0 (qLoss ε ⟨true, true, true⟩)
    (qLoss ε ⟨true, true, false⟩) (qLoss ε ⟨true, false, true⟩)
    (qLoss ε ⟨true, false, false⟩) paid paid (fun i => by
      have k := slots_four h0 h1 ⟨true, true, true⟩ ⟨true, true, false⟩
        ⟨true, false, true⟩ ⟨true, false, false⟩ (by decide) i
      linarith)
  have b := (avg_range hp none paid paid_range).2
  have c := fun (g : Bool) => avg_six hp (some (Sum.inl g)) 0 1 1 (-(ε / 2)) 0 0 0
    (qLoss ε ⟨true, g, true⟩) (qLoss ε ⟨true, g, false⟩) (sepPaid g) paid paid paid
    (fun i => by
      have k := a_full h0 h1 g i
      linarith)
  linarith [a true true, a true false, a false true, a false false, c true, c false]

/-- Half-budget bound for any policy: the policy-level form of 560 M ≤ 246 + 6 p. -/
theorem half_lower {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {p} {T : ℝ}
    (h : Attains (eightClass ε h0 h1) (1 / 2) p T) :
    1256 ≤ 2240 * T + 12 * (avgL p (some (Sum.inl true)) (sepPaid true) +
      avgL p (some (Sum.inl false)) (sepPaid false)) := by
  obtain ⟨hp, hb, _, hT⟩ := h
  rw [eight_buyRate h0 h1, sum_obs] at hb
  simp only [obsWt] at hb
  have a := fun (g k : Bool) =>
    le_trans (le_of_eq (err_A h0 h1 p g k).symm) (hT ⟨true, g, k⟩)
  have b := fun (g k : Bool) =>
    le_trans (le_of_eq (err_B h0 h1 p g k).symm) (hT ⟨false, g, k⟩)
  have s := avg_six hp none 3 1 1 1 1 1 0 (qLoss ε ⟨true, true, true⟩)
    (qLoss ε ⟨true, true, false⟩) (qLoss ε ⟨true, false, true⟩)
    (qLoss ε ⟨true, false, false⟩) paid paid (fun i => by
      have k := slots_four h0 h1 ⟨true, true, true⟩ ⟨true, true, false⟩
        ⟨true, false, true⟩ ⟨true, false, false⟩ (by decide) i
      linarith)
  have d := fun (g : Bool) => avg_six hp (some (Sum.inl g)) 50 4 4 42 42 30 12
    (qLoss ε ⟨true, g, true⟩) (qLoss ε ⟨true, g, false⟩) (qLoss ε ⟨false, g, true⟩)
    (qLoss ε ⟨false, g, false⟩) paid (sepPaid g) (a_half h0 h1 g)
  have c := fun (m : Option (Sum Bool (Prod Bool Bool)))
      (x y z : Prod Bool (Prod Bool Bool)) (hn : x ≠ y ∧ x ≠ z ∧ y ≠ z) =>
    avg_six hp m 2 1 1 1 1 0 0 (qLoss ε x) (qLoss ε y) (qLoss ε z) paid paid paid
      (fun i => by
        have k := slots_three h0 h1 x y z hn i
        linarith)
  have c1 := c (some (Sum.inr ⟨true, true⟩)) ⟨false, true, false⟩ ⟨false, false, true⟩
    ⟨false, false, false⟩ (by decide)
  have c2 := c (some (Sum.inr ⟨true, false⟩)) ⟨false, true, true⟩ ⟨false, false, true⟩
    ⟨false, false, false⟩ (by decide)
  have c3 := c (some (Sum.inr ⟨false, true⟩)) ⟨false, true, true⟩ ⟨false, true, false⟩
    ⟨false, false, false⟩ (by decide)
  have c4 := c (some (Sum.inr ⟨false, false⟩)) ⟨false, true, true⟩ ⟨false, true, false⟩
    ⟨false, false, true⟩ (by decide)
  have eA : 79 * (avgL p none (qLoss ε ⟨true, true, true⟩) +
        avgL p none (qLoss ε ⟨true, true, false⟩) +
        avgL p none (qLoss ε ⟨true, false, true⟩) +
        avgL p none (qLoss ε ⟨true, false, false⟩)) +
      (avgL p (some (Sum.inl true)) (qLoss ε ⟨true, true, true⟩) +
        avgL p (some (Sum.inl true)) (qLoss ε ⟨true, true, false⟩) +
        avgL p (some (Sum.inl false)) (qLoss ε ⟨true, false, true⟩) +
        avgL p (some (Sum.inl false)) (qLoss ε ⟨true, false, false⟩)) ≤ 320 * T := by
    linarith [a true true, a true false, a false true, a false false]
  have eB : 14 * (avgL p (some (Sum.inl true)) (qLoss ε ⟨false, true, true⟩) +
        avgL p (some (Sum.inl true)) (qLoss ε ⟨false, true, false⟩) +
        avgL p (some (Sum.inl false)) (qLoss ε ⟨false, false, true⟩) +
        avgL p (some (Sum.inl false)) (qLoss ε ⟨false, false, false⟩)) + 176 -
      22 * (avgL p (some (Sum.inr ⟨true, true⟩)) paid +
        avgL p (some (Sum.inr ⟨true, false⟩)) paid +
        avgL p (some (Sum.inr ⟨false, true⟩)) paid +
        avgL p (some (Sum.inr ⟨false, false⟩)) paid) ≤ 320 * T := by
    linarith [b true true, b true false, b false true, b false false, c1, c2, c3, c4]
  linarith [eA, eB, s, d true, d false, hb]

/-- No policy, at any budget, has worst-class error below 79/160 on the instance. -/
theorem full_budget_floor {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {b : ℝ} {p} {T : ℝ}
    (h : Attains (eightClass ε h0 h1) b p T) : 79 / 160 ≤ T := by
  have k := review_lower h0 h1 h.1 h.2.2.2
  have s1 := (avg_range h.1 (some (Sum.inl true)) (sepPaid true) (sepPaid_range true)).1
  have s2 := (avg_range h.1 (some (Sum.inl false)) (sepPaid false) (sepPaid_range false)).1
  have s := mul_nonneg h0 (add_nonneg s1 s2)
  linarith

/-- No half-budget policy has worst-class error below 11/20 on the instance. -/
theorem half_budget_floor {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {p} {T : ℝ}
    (h : Attains (eightClass ε h0 h1) (1 / 2) p T) : 11 / 20 ≤ T := by
  have k := half_lower h0 h1 h
  have s1 := (avg_range h.1 (some (Sum.inl true)) (sepPaid true) (sepPaid_range true)).2
  have s2 := (avg_range h.1 (some (Sum.inl false)) (sepPaid false) (sepPaid_range false)).2
  linarith

/-- A full-review policy viewed as a policy that always purchases. -/
noncomputable def asPlan {α M : Type} [Fintype α] [DecidableEq α]
    (u : M → Prod (α → Bool) (Bool → α) → ℝ) :
    M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ :=
  pushLaw u (Prod.mk true)

theorem asPlan_lottery {α M : Type} [Fintype α] [DecidableEq α]
    {u : M → Prod (α → Bool) (Bool → α) → ℝ} (hu : IsLottery u) : IsLottery (asPlan u) :=
  pushLaw_lottery hu (Prod.mk true)

theorem asPlan_err {α M : Type} [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M)
    (u : M → Prod (α → Bool) (Bool → α) → ℝ) (y : α) :
    classErr P (asPlan u) y = fullErr P u y :=
  expect_push u (Prod.mk true) (planLoss P y)

/-- Question-wise thinning bounds the purchased mass of B-separating questions by
their mass under the full-review lottery (p ≤ λ). -/
theorem sep_thin {M : Type}
    {p : M → Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ}
    {u : M → Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)) → ℝ}
    (m : M) (g : Bool) (h : ∀ f, askMass p m f ≤ fullAsk u m f) :
    avgL p m (sepPaid g) ≤ avgL (asPlan u) m (sepPaid g) := by
  have e1 : ∀ f, askMass p m f =
      pushLaw (fun m i => p m i * paid i) (fun i => i.2.1) m f := by
    intro f
    unfold askMass pushLaw paid
    apply Finset.sum_congr rfl
    intro i _
    by_cases a : i.1 = true <;> by_cases b : i.2.1 = f <;> simp [a, b]
  have e2 : ∀ f, fullAsk u m f = pushLaw u (fun d => d.1) m f := by
    intro f
    unfold fullAsk pushLaw
    apply Finset.sum_congr rfl
    intro d _
    by_cases b : d.1 = f <;> simp [b]
  have k : ∑ f, askMass p m f * splitB g f ≤ ∑ f, fullAsk u m f * splitB g f :=
    Finset.sum_le_sum (fun f _ =>
      mul_le_mul_of_nonneg_right (h f) (splitB_range g f).1)
  have k1 : (∑ f, askMass p m f * splitB g f) = ∑ i, p m i * paid i * splitB g i.2.1 := by
    refine Eq.trans ?_
      (pushLaw_sum (fun m i => p m i * paid i) (fun i => i.2.1) m (splitB g))
    apply Finset.sum_congr rfl
    intro f _
    rw [e1 f]
  have k2 : (∑ f, fullAsk u m f * splitB g f) = ∑ d, u m d * splitB g d.1 := by
    refine Eq.trans ?_ (pushLaw_sum u (fun d => d.1) m (splitB g))
    apply Finset.sum_congr rfl
    intro f _
    rw [e2 f]
  rw [k1, k2] at k
  have l1 : avgL p m (sepPaid g) = ∑ i, p m i * paid i * splitB g i.2.1 := by
    unfold avgL sepPaid
    apply Finset.sum_congr rfl
    intro i _
    first
      | exact (mul_assoc (p m i) (paid i) (splitB g i.2.1)).symm
      | linarith
  have l2 : avgL (asPlan u) m (sepPaid g) = ∑ d, u m d * splitB g d.1 := by
    unfold avgL asPlan
    rw [pushLaw_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp [sepPaid, paid]
  rw [l1, l2]
  exact k

/-- Lower bound on every refitted half-budget policy at slack δ, in terms of the
optimal full-review value. At F = 79/160 it reads
1256 ε ≤ 2240 ε T + 7680 δ, the slack-dependent side of the gap formula. -/
theorem refit_half_lower {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {δ T : ℝ} {p}
    (h : RefitAttains (eightClass ε h0 h1) δ (1 / 2) p T) :
    1256 * ε ≤ 2240 * (ε * T) +
      12 * (640 * (optRisk (eightClass ε h0 h1) 1 + δ) - 316) := by
  obtain ⟨ha, u, he, thin⟩ := h
  have k := half_lower h0 h1 ha
  have q := review_lower (T := optRisk (eightClass ε h0 h1) 1 + δ) h0 h1
    (asPlan_lottery he.1) (fun y =>
      le_trans (le_of_eq (asPlan_err (eightClass ε h0 h1) u y)) (he.2.2 y))
  have s1 := sep_thin (p := p) (u := u) (some (Sum.inl true)) true
    (thin (some (Sum.inl true)))
  have s2 := sep_thin (p := p) (u := u) (some (Sum.inl false)) false
    (thin (some (Sum.inl false)))
  have k' := mul_le_mul_of_nonneg_left k h0
  have s' := mul_le_mul_of_nonneg_left (add_le_add s1 s2) h0
  linarith

end NoisyRefit
namespace NoisyRefit

/-! ## Part 9. The full-review optimum of the eight-class instance (Section 3)

At h a fair coin selects the odd or the even A pair, at a_g both A labels of pair g are
identified, and at c_j both B labels of the pair not containing j are identified. -/

/-- Image of a lottery over named plans, where the naming may depend on the observation. -/
noncomputable def obsPush {M X K : Type} [Fintype X] [DecidableEq K]
    (w : M → X → ℝ) (t : M → X → K) (m : M) (k : K) : ℝ :=
  pushLaw w (t m) m k

theorem obsPush_lottery {M X K : Type} [Fintype X] [Fintype K] [DecidableEq K]
    {w : M → X → ℝ} (hw : IsLottery w) (t : M → X → K) : IsLottery (obsPush w t) := by
  refine ⟨fun m k => ?_, fun m => ?_⟩
  · exact (pushLaw_lottery hw (t m)).1 m k
  · exact (pushLaw_lottery hw (t m)).2 m

theorem obsPush_avg {M X K : Type} [Fintype X] [Fintype K] [DecidableEq K]
    (w : M → X → ℝ) (t : M → X → K) (m : M) (c : K → ℝ) :
    avgL (obsPush w t) m c = ∑ x, w m x * c (t m x) := by
  exact pushLaw_sum w (t m) m c

theorem sum_bool_real (f : Bool → ℝ) : ∑ b, f b = f true + f false := by
  first
    | exact Fintype.sum_bool f
    | simp

/-- Question asking whether the response lies in the response support of label a. -/
def supportAsk (a h : Prod Bool (Prod Bool Bool)) : Bool :=
  decide (h = a) || (a.1 && a.2.2 && (!h.1) && decide (h.2.1 = a.2.1))

/-- Purchased plan that asks for the support of a and answers a or b. -/
def pairPlan (a b : Prod Bool (Prod Bool Bool)) :
    Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) :=
  Prod.mk true (Prod.mk (supportAsk a) (fun s => cond s a b))

/-- Full-review plan at each observation and coin. -/
def fullPlan : Option (Sum Bool (Prod Bool Bool)) → Bool →
    Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)))
  | none, b => pairPlan ⟨true, true, b⟩ ⟨true, false, b⟩
  | some (Sum.inl g), _ => pairPlan ⟨true, g, true⟩ ⟨true, g, false⟩
  | some (Sum.inr j), _ => pairPlan ⟨false, (!j.1), true⟩ ⟨false, (!j.1), false⟩

/-- A plan that is correct on every possible response of class y has zero loss there. -/
theorem qLoss_zero (ε : ℝ) (y : Prod Bool (Prod Bool Bool))
    (i : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))))
    (h : planAct i y = y)
    (hn : (y.1 = true ∧ y.2.2 = true) →
      planAct i ⟨false, y.2.1, true⟩ = y ∧ planAct i ⟨false, y.2.1, false⟩ = y) :
    qLoss ε y i = 0 := by
  unfold qLoss
  rw [miss_eq_zero h]
  by_cases hc : y.1 = true ∧ y.2.2 = true
  · rw [miss_eq_zero (hn hc).1, miss_eq_zero (hn hc).2]
    simp only [mul_zero, add_zero]
  · have hz : noiseHalf ε y = 0 := by
      unfold noiseHalf
      exact if_neg hc
    rw [hz]
    simp only [mul_zero, zero_mul, add_zero]

theorem qLoss_le_one {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Prod Bool (Prod Bool Bool))
    (i : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)))) : qLoss ε y i ≤ 1 := by
  have hb := noiseHalf_bounds h0 h1 y
  have e1 := mul_le_mul_of_nonneg_left (miss_le_one (planAct i y) y) hb.2
  have e2 := mul_le_mul_of_nonneg_left
    (miss_le_one (planAct i ⟨false, y.2.1, true⟩) y) hb.1
  have e3 := mul_le_mul_of_nonneg_left
    (miss_le_one (planAct i ⟨false, y.2.1, false⟩) y) hb.1
  unfold qLoss
  linarith

theorem full_zero_h (ε : ℝ) (g k : Bool) :
    qLoss ε ⟨true, g, k⟩ (fullPlan none k) = 0 := by
  refine qLoss_zero ε _ _ ?_ ?_
  · cases g <;> cases k <;>
      first | decide | simp [planAct, fullPlan, pairPlan, supportAsk]
  · cases g <;> cases k <;>
      first | decide | simp [planAct, fullPlan, pairPlan, supportAsk]

theorem full_zero_a (ε : ℝ) (g k b : Bool) :
    qLoss ε ⟨true, g, k⟩ (fullPlan (some (Sum.inl g)) b) = 0 := by
  refine qLoss_zero ε _ _ ?_ ?_
  · cases g <;> cases k <;> cases b <;>
      first | decide | simp [planAct, fullPlan, pairPlan, supportAsk]
  · cases g <;> cases k <;> cases b <;>
      first | decide | simp [planAct, fullPlan, pairPlan, supportAsk]

theorem full_zero_c (ε : ℝ) (g k b s : Bool) :
    qLoss ε ⟨false, g, k⟩ (fullPlan (some (Sum.inr ⟨(!g), s⟩)) b) = 0 := by
  refine qLoss_zero ε _ _ ?_ ?_
  · cases g <;> cases k <;> cases b <;> cases s <;>
      first | decide | simp [planAct, fullPlan, pairPlan, supportAsk]
  · cases g <;> cases k <;> cases b <;> cases s <;>
      first | decide | simp [planAct, fullPlan, pairPlan, supportAsk]

/-- The full-review policy: a fair private coin over the named plans. -/
noncomputable def fullPolicy : Option (Sum Bool (Prod Bool Bool)) →
    Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ :=
  obsPush (fun _ (_ : Bool) => 1 / 2) fullPlan

theorem fullPolicy_lottery : IsLottery fullPolicy := by
  have hw : IsLottery
      (fun (_ : Option (Sum Bool (Prod Bool Bool))) (_ : Bool) => (1 / 2 : ℝ)) := by
    refine ⟨fun _ _ => by norm_num, fun _ => ?_⟩
    rw [sum_bool_real]
    norm_num
  exact obsPush_lottery hw fullPlan

theorem fullPolicy_avg (m : Option (Sum Bool (Prod Bool Bool)))
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL fullPolicy m c = 1 / 2 * c (fullPlan m true) + 1 / 2 * c (fullPlan m false) := by
  have h := obsPush_avg
    (fun (_ : Option (Sum Bool (Prod Bool Bool))) (_ : Bool) => (1 / 2 : ℝ)) fullPlan m c
  rw [sum_bool_real] at h
  exact h

theorem full_err_A {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (g k : Bool) :
    classErr (eightClass ε h0 h1) fullPolicy ⟨true, g, k⟩ ≤ 79 / 160 := by
  have e0 := fullPolicy_avg none (qLoss ε ⟨true, g, k⟩)
  have e1 := fullPolicy_avg (some (Sum.inl g)) (qLoss ε ⟨true, g, k⟩)
  have z1 := full_zero_a ε g k true
  have z2 := full_zero_a ε g k false
  have z := full_zero_h ε g k
  rw [err_A]
  cases k
  · have u := qLoss_le_one h0 h1 ⟨true, g, false⟩ (fullPlan none true)
    linarith
  · have u := qLoss_le_one h0 h1 ⟨true, g, true⟩ (fullPlan none false)
    linarith

theorem full_err_B {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (g k : Bool) :
    classErr (eightClass ε h0 h1) fullPolicy ⟨false, g, k⟩ ≤ 9 / 20 := by
  have hr : ∀ m, avgL fullPolicy m (qLoss ε ⟨false, g, k⟩) ≤ 1 := fun m =>
    (avg_range fullPolicy_lottery m (qLoss ε ⟨false, g, k⟩)
      (fun i => ⟨qLoss_nonneg h0 h1 _ i, qLoss_le_one h0 h1 _ i⟩)).2
  have hz : ∀ s : Bool,
      avgL fullPolicy (some (Sum.inr ⟨(!g), s⟩)) (qLoss ε ⟨false, g, k⟩) = 0 := by
    intro s
    have a1 := fullPolicy_avg (some (Sum.inr ⟨(!g), s⟩)) (qLoss ε ⟨false, g, k⟩)
    have a2 := full_zero_c ε g k true s
    have a3 := full_zero_c ε g k false s
    linarith
  have ra := hr (some (Sum.inl g))
  rw [err_B]
  cases g
  · have z1 : avgL fullPolicy (some (Sum.inr ⟨true, true⟩))
        (qLoss ε ⟨false, false, k⟩) = 0 := hz true
    have z2 : avgL fullPolicy (some (Sum.inr ⟨true, false⟩))
        (qLoss ε ⟨false, false, k⟩) = 0 := hz false
    have r1 := hr (some (Sum.inr ⟨false, true⟩))
    have r2 := hr (some (Sum.inr ⟨false, false⟩))
    cases k <;> linarith
  · have z1 : avgL fullPolicy (some (Sum.inr ⟨false, true⟩))
        (qLoss ε ⟨false, true, k⟩) = 0 := hz true
    have z2 : avgL fullPolicy (some (Sum.inr ⟨false, false⟩))
        (qLoss ε ⟨false, true, k⟩) = 0 := hz false
    have r1 := hr (some (Sum.inr ⟨true, true⟩))
    have r2 := hr (some (Sum.inr ⟨true, false⟩))
    cases k <;> linarith

/-- A uniform classwise bound also bounds the weighted mean error. -/
theorem wmean_le {α M : Type} [Fintype α] [Fintype M] (P : Problem α M) {e : α → ℝ}
    {T : ℝ} (h : ∀ y, e y ≤ T) : wmean P e ≤ T := by
  have h1 : wmean P e ≤ ∑ y, P.cls y * T := by
    unfold wmean
    exact Finset.sum_le_sum
      (fun y _ => mul_le_mul_of_nonneg_left (h y) (le_of_lt (P.cls_pos y)))
  rw [← Finset.sum_mul, P.cls_sum, one_mul] at h1
  exact h1

/-- The policy is feasible at budget one under the unchanged mean ceiling and has
worst-class error at most 79/160. -/
theorem full_attains {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Attains (eightClass ε h0 h1) 1 fullPolicy (79 / 160) := by
  have he : ∀ y, classErr (eightClass ε h0 h1) fullPolicy y ≤ 79 / 160 := by
    intro y
    obtain ⟨a, g, k⟩ := y
    cases a
    · have hB := full_err_B h0 h1 g k
      linarith
    · exact full_err_A h0 h1 g k
  refine ⟨fullPolicy_lottery, ?_, ?_, he⟩
  · have r : ∀ m, avgL fullPolicy m paid ≤ 1 := fun m =>
      (avg_range fullPolicy_lottery m paid paid_range).2
    have r0 := r none
    have r1 := r (some (Sum.inl true))
    have r2 := r (some (Sum.inl false))
    have r3 := r (some (Sum.inr ⟨true, true⟩))
    have r4 := r (some (Sum.inr ⟨true, false⟩))
    have r5 := r (some (Sum.inr ⟨false, true⟩))
    have r6 := r (some (Sum.inr ⟨false, false⟩))
    rw [eight_buyRate, sum_obs]
    simp only [obsWt]
    linarith
  · have hm := wmean_le (eightClass ε h0 h1) he
    have hc : (eightClass ε h0 h1).ceiling = 445 / 640 + 1 / 100 := by
      first
        | rfl
        | simp [eightClass]
    rw [hc]
    linarith

/-- F = C(1) = 79/160 on the eight-class instance, for every noise level in [0, 1]. -/
theorem full_review_value {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    optRisk (eightClass ε h0 h1) 1 = 79 / 160 := by
  have ha := full_attains h0 h1
  obtain ⟨⟨q, hq⟩, hmin⟩ :=
    optRisk_attained (eightClass ε h0 h1) 1 ⟨fullPolicy, 79 / 160, ha⟩
  exact le_antisymm (hmin _ _ ha) (full_budget_floor h0 h1 hq)

/-! ## Part 10. Half-budget optimum and the gap at zero slack (Section 3)

One family of policies covers both half-budget witnesses. At h each of the two A pairs is
reviewed with mass x1 and each A label is guessed with mass x2. At a_g the B pair is
reviewed with mass y1 and each B label is guessed with mass y2. At c_j the B pair not
containing j is reviewed with mass z1 and each of the three possible B labels is guessed
with mass 4 * z2. -/

theorem scaled_le {a q : ℝ} (ha : 0 ≤ a) (hq : q ≤ 1) : a * q ≤ a := by
  have h := mul_le_mul_of_nonneg_left hq ha
  linarith

theorem scaled_zero {a q : ℝ} (hq : q = 0) : a * q = 0 := by
  rw [hq, mul_zero]

theorem free_flag {α : Type} (o : α) : ¬ (freePlan o).1 = true := by
  intro h
  have e : false = true := h
  exact absurd e (by decide)

theorem paid_free {α : Type} (o : α) : paid (freePlan o) = 0 := by
  unfold paid
  exact if_neg (free_flag o)

theorem paid_pair (a b : Prod Bool (Prod Bool Bool)) : paid (pairPlan a b) = 1 := by
  have h : (pairPlan a b).1 = true := rfl
  unfold paid
  exact if_pos h

theorem paid_full_h (b : Bool) : paid (fullPlan none b) = 1 :=
  paid_pair ⟨true, true, b⟩ ⟨true, false, b⟩

theorem paid_full_c (j : Prod Bool Bool) (b : Bool) :
    paid (fullPlan (some (Sum.inr j)) b) = 1 :=
  paid_pair ⟨false, (!j.1), true⟩ ⟨false, (!j.1), false⟩

theorem free_zero (ε : ℝ) (y : Prod Bool (Prod Bool Bool)) :
    qLoss ε y (freePlan y) = 0 :=
  qLoss_zero ε y (freePlan y) rfl (fun _ => ⟨rfl, rfl⟩)

theorem pair_zero_B (ε : ℝ) (g k : Bool) :
    qLoss ε ⟨false, g, k⟩ (pairPlan ⟨false, g, true⟩ ⟨false, g, false⟩) = 0 := by
  refine qLoss_zero ε _ _ ?_ ?_
  · cases g <;> cases k <;>
      first | decide | simp [planAct, pairPlan, supportAsk]
  · cases g <;> cases k <;>
      first | decide | simp [planAct, pairPlan, supportAsk]

/-- Private coin of the half-budget family. -/
noncomputable def halfWt (x1 x2 y1 y2 z1 z2 : ℝ) :
    Option (Sum Bool (Prod Bool Bool)) → Option (Sum Bool (Prod Bool Bool)) → ℝ
  | none, none => 0
  | none, some (Sum.inl _) => x1
  | none, some (Sum.inr _) => x2
  | some (Sum.inl _), none => y1
  | some (Sum.inl _), some (Sum.inl _) => y2
  | some (Sum.inl _), some (Sum.inr _) => 0
  | some (Sum.inr _), none => z1
  | some (Sum.inr _), some (Sum.inl _) => 4 * z2
  | some (Sum.inr _), some (Sum.inr _) => z2

/-- Named plans of the half-budget family. Reviewed plans at h and c_j are full-review plans. -/
def halfPlan : Option (Sum Bool (Prod Bool Bool)) → Option (Sum Bool (Prod Bool Bool)) →
    Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)))
  | none, none => freePlan ⟨true, true, true⟩
  | none, some (Sum.inl b) => fullPlan none b
  | none, some (Sum.inr j) => freePlan (Prod.mk true j)
  | some (Sum.inl g), none => pairPlan ⟨false, g, true⟩ ⟨false, g, false⟩
  | some (Sum.inl g), some (Sum.inl b) => freePlan ⟨false, g, b⟩
  | some (Sum.inl _), some (Sum.inr _) => freePlan ⟨true, true, true⟩
  | some (Sum.inr j), none => fullPlan (some (Sum.inr j)) true
  | some (Sum.inr j), some (Sum.inl b) => freePlan ⟨false, (!j.1), b⟩
  | some (Sum.inr j), some (Sum.inr _) => freePlan ⟨false, j.1, (!j.2)⟩

noncomputable def halfPolicy (x1 x2 y1 y2 z1 z2 : ℝ) :
    Option (Sum Bool (Prod Bool Bool)) →
    Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ :=
  obsPush (halfWt x1 x2 y1 y2 z1 z2) halfPlan

theorem halfWt_nonneg {x1 x2 y1 y2 z1 z2 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) :
    ∀ m k, 0 ≤ halfWt x1 x2 y1 y2 z1 z2 m k
  | none, none => le_refl _
  | none, some (Sum.inl _) => hx1
  | none, some (Sum.inr _) => hx2
  | some (Sum.inl _), none => hy1
  | some (Sum.inl _), some (Sum.inl _) => hy2
  | some (Sum.inl _), some (Sum.inr _) => le_refl _
  | some (Sum.inr _), none => hz1
  | some (Sum.inr _), some (Sum.inl _) => by
    simp only [halfWt]
    linarith
  | some (Sum.inr _), some (Sum.inr _) => hz2

theorem halfWt_sum {x1 x2 y1 y2 z1 z2 : ℝ} (hx : 2 * x1 + 4 * x2 = 1)
    (hy : y1 + 2 * y2 = 1) (hz : z1 + 12 * z2 = 1) :
    ∀ m, ∑ k, halfWt x1 x2 y1 y2 z1 z2 m k = 1
  | none => by
    rw [sum_obs]
    simp only [halfWt]
    linarith
  | some (Sum.inl _) => by
    rw [sum_obs]
    simp only [halfWt]
    linarith
  | some (Sum.inr _) => by
    rw [sum_obs]
    simp only [halfWt]
    linarith

theorem halfPolicy_lottery {x1 x2 y1 y2 z1 z2 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2)
    (hx : 2 * x1 + 4 * x2 = 1) (hy : y1 + 2 * y2 = 1) (hz : z1 + 12 * z2 = 1) :
    IsLottery (halfPolicy x1 x2 y1 y2 z1 z2) := by
  have hw : IsLottery (halfWt x1 x2 y1 y2 z1 z2) :=
    ⟨halfWt_nonneg hx1 hx2 hy1 hy2 hz1 hz2, halfWt_sum hx hy hz⟩
  exact obsPush_lottery hw halfPlan

theorem half_avg_h (x1 x2 y1 y2 z1 z2 : ℝ)
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (halfPolicy x1 x2 y1 y2 z1 z2) none c =
      x1 * (c (fullPlan none true) + c (fullPlan none false)) +
        x2 * (c (freePlan ⟨true, true, true⟩) + c (freePlan ⟨true, true, false⟩) +
          c (freePlan ⟨true, false, true⟩) + c (freePlan ⟨true, false, false⟩)) := by
  have h : avgL (halfPolicy x1 x2 y1 y2 z1 z2) none c =
      ∑ k, halfWt x1 x2 y1 y2 z1 z2 none k * c (halfPlan none k) :=
    obsPush_avg (halfWt x1 x2 y1 y2 z1 z2) halfPlan none c
  rw [sum_obs] at h
  simp only [halfWt, halfPlan] at h
  linarith

theorem half_avg_a (x1 x2 y1 y2 z1 z2 : ℝ) (g : Bool)
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (halfPolicy x1 x2 y1 y2 z1 z2) (some (Sum.inl g)) c =
      y1 * c (pairPlan ⟨false, g, true⟩ ⟨false, g, false⟩) +
        y2 * (c (freePlan ⟨false, g, true⟩) + c (freePlan ⟨false, g, false⟩)) := by
  have h : avgL (halfPolicy x1 x2 y1 y2 z1 z2) (some (Sum.inl g)) c =
      ∑ k, halfWt x1 x2 y1 y2 z1 z2 (some (Sum.inl g)) k *
        c (halfPlan (some (Sum.inl g)) k) :=
    obsPush_avg (halfWt x1 x2 y1 y2 z1 z2) halfPlan (some (Sum.inl g)) c
  rw [sum_obs] at h
  simp only [halfWt, halfPlan] at h
  linarith

/-- Average at c_j with j = (a, b). The complements are passed as variables so that
concrete instances contain no unevaluated negation. -/
theorem half_avg_c (x1 x2 y1 y2 z1 z2 : ℝ) (a b a' b' : Bool)
    (ha : a' = (!a)) (hb : b' = (!b))
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (halfPolicy x1 x2 y1 y2 z1 z2) (some (Sum.inr ⟨a, b⟩)) c =
      z1 * c (fullPlan (some (Sum.inr ⟨a, b⟩)) true) +
        4 * z2 * (c (freePlan ⟨false, a', true⟩) + c (freePlan ⟨false, a', false⟩)) +
        4 * z2 * c (freePlan ⟨false, a, b'⟩) := by
  rw [ha, hb]
  have h : avgL (halfPolicy x1 x2 y1 y2 z1 z2) (some (Sum.inr ⟨a, b⟩)) c =
      ∑ k, halfWt x1 x2 y1 y2 z1 z2 (some (Sum.inr ⟨a, b⟩)) k *
        c (halfPlan (some (Sum.inr ⟨a, b⟩)) k) :=
    obsPush_avg (halfWt x1 x2 y1 y2 z1 z2) halfPlan (some (Sum.inr ⟨a, b⟩)) c
  rw [sum_obs] at h
  simp only [halfWt, halfPlan] at h
  linarith

/-! ### Class errors and purchase rate of the family -/

theorem half_h_A {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x1 x2 y1 y2 z1 z2 : ℝ)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (g k : Bool) :
    avgL (halfPolicy x1 x2 y1 y2 z1 z2) none (qLoss ε ⟨true, g, k⟩) ≤ x1 + 3 * x2 := by
  have e := half_avg_h x1 x2 y1 y2 z1 z2 (qLoss ε ⟨true, g, k⟩)
  have bp : ∀ b : Bool, x1 * qLoss ε ⟨true, g, k⟩ (fullPlan none b) ≤ x1 :=
    fun b => scaled_le hx1 (qLoss_le_one h0 h1 _ _)
  have bf : ∀ o : Prod Bool (Prod Bool Bool),
      x2 * qLoss ε ⟨true, g, k⟩ (freePlan o) ≤ x2 :=
    fun o => scaled_le hx2 (qLoss_le_one h0 h1 _ _)
  have zp : x1 * qLoss ε ⟨true, g, k⟩ (fullPlan none k) = 0 :=
    scaled_zero (full_zero_h ε g k)
  have zf : x2 * qLoss ε ⟨true, g, k⟩ (freePlan ⟨true, g, k⟩) = 0 :=
    scaled_zero (free_zero ε ⟨true, g, k⟩)
  have p1 := bp true
  have p2 := bp false
  have f1 := bf ⟨true, true, true⟩
  have f2 := bf ⟨true, true, false⟩
  have f3 := bf ⟨true, false, true⟩
  have f4 := bf ⟨true, false, false⟩
  cases g <;> cases k <;> linarith

theorem half_a_B {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x1 x2 y1 y2 z1 z2 : ℝ)
    (hy2 : 0 ≤ y2) (g k : Bool) :
    avgL (halfPolicy x1 x2 y1 y2 z1 z2) (some (Sum.inl g)) (qLoss ε ⟨false, g, k⟩) ≤ y2 := by
  have e := half_avg_a x1 x2 y1 y2 z1 z2 g (qLoss ε ⟨false, g, k⟩)
  have zp : y1 * qLoss ε ⟨false, g, k⟩ (pairPlan ⟨false, g, true⟩ ⟨false, g, false⟩) = 0 :=
    scaled_zero (pair_zero_B ε g k)
  have zf : y2 * qLoss ε ⟨false, g, k⟩ (freePlan ⟨false, g, k⟩) = 0 :=
    scaled_zero (free_zero ε ⟨false, g, k⟩)
  have f1 : y2 * qLoss ε ⟨false, g, k⟩ (freePlan ⟨false, g, true⟩) ≤ y2 :=
    scaled_le hy2 (qLoss_le_one h0 h1 _ _)
  have f2 : y2 * qLoss ε ⟨false, g, k⟩ (freePlan ⟨false, g, false⟩) ≤ y2 :=
    scaled_le hy2 (qLoss_le_one h0 h1 _ _)
  cases k <;> linarith

/-- B label (g, k) at the observation indexed by the other label of its own pair. -/
theorem half_c_same {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x1 x2 y1 y2 z1 z2 : ℝ)
    (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (g k g' k' : Bool) (hg : g' = (!g)) (hk : k = (!k')) :
    avgL (halfPolicy x1 x2 y1 y2 z1 z2) (some (Sum.inr ⟨g, k'⟩)) (qLoss ε ⟨false, g, k⟩) ≤
      z1 + 8 * z2 := by
  have e := half_avg_c x1 x2 y1 y2 z1 z2 g k' g' k hg hk (qLoss ε ⟨false, g, k⟩)
  have p1 : z1 * qLoss ε ⟨false, g, k⟩ (fullPlan (some (Sum.inr ⟨g, k'⟩)) true) ≤ z1 :=
    scaled_le hz1 (qLoss_le_one h0 h1 _ _)
  have f1 : z2 * qLoss ε ⟨false, g, k⟩ (freePlan ⟨false, g', true⟩) ≤ z2 :=
    scaled_le hz2 (qLoss_le_one h0 h1 _ _)
  have f2 : z2 * qLoss ε ⟨false, g, k⟩ (freePlan ⟨false, g', false⟩) ≤ z2 :=
    scaled_le hz2 (qLoss_le_one h0 h1 _ _)
  have zf : z2 * qLoss ε ⟨false, g, k⟩ (freePlan ⟨false, g, k⟩) = 0 :=
    scaled_zero (free_zero ε ⟨false, g, k⟩)
  linarith

/-- B label (g, k) at the observations indexed by the other pair. -/
theorem half_c_other {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x1 x2 y1 y2 z1 z2 : ℝ)
    (hz2 : 0 ≤ z2) (g k g' t t' : Bool) (hg : g' = (!g)) (hg2 : g = (!g'))
    (ht : t' = (!t)) :
    avgL (halfPolicy x1 x2 y1 y2 z1 z2) (some (Sum.inr ⟨g', t⟩)) (qLoss ε ⟨false, g, k⟩) ≤
      8 * z2 := by
  have e := half_avg_c x1 x2 y1 y2 z1 z2 g' t g t' hg2 ht (qLoss ε ⟨false, g, k⟩)
  have hq : qLoss ε ⟨false, g, k⟩ (fullPlan (some (Sum.inr ⟨g', t⟩)) true) = 0 := by
    rw [hg]
    exact full_zero_c ε g k true t
  have zp : z1 * qLoss ε ⟨false, g, k⟩ (fullPlan (some (Sum.inr ⟨g', t⟩)) true) = 0 :=
    scaled_zero hq
  have zf : z2 * qLoss ε ⟨false, g, k⟩ (freePlan ⟨false, g, k⟩) = 0 :=
    scaled_zero (free_zero ε ⟨false, g, k⟩)
  have f1 : z2 * qLoss ε ⟨false, g, k⟩ (freePlan ⟨false, g, true⟩) ≤ z2 :=
    scaled_le hz2 (qLoss_le_one h0 h1 _ _)
  have f2 : z2 * qLoss ε ⟨false, g, k⟩ (freePlan ⟨false, g, false⟩) ≤ z2 :=
    scaled_le hz2 (qLoss_le_one h0 h1 _ _)
  have f3 : z2 * qLoss ε ⟨false, g, k⟩ (freePlan ⟨false, g', t'⟩) ≤ z2 :=
    scaled_le hz2 (qLoss_le_one h0 h1 _ _)
  cases k <;> linarith

theorem half_err_A {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x1 x2 y1 y2 z1 z2 : ℝ)
    (hl : IsLottery (halfPolicy x1 x2 y1 y2 z1 z2))
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (g k : Bool) :
    classErr (eightClass ε h0 h1) (halfPolicy x1 x2 y1 y2 z1 z2) ⟨true, g, k⟩ ≤
      79 / 80 * (x1 + 3 * x2) + 1 / 80 := by
  have e := half_h_A h0 h1 x1 x2 y1 y2 z1 z2 hx1 hx2 g k
  have r := (avg_range hl (some (Sum.inl g)) (qLoss ε ⟨true, g, k⟩)
    (fun i => ⟨qLoss_nonneg h0 h1 _ i, qLoss_le_one h0 h1 _ i⟩)).2
  rw [err_A]
  linarith

theorem half_err_B {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x1 x2 y1 y2 z1 z2 : ℝ)
    (hy2 : 0 ≤ y2) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (g k : Bool) :
    classErr (eightClass ε h0 h1) (halfPolicy x1 x2 y1 y2 z1 z2) ⟨false, g, k⟩ ≤
      14 / 80 * y2 + 22 / 80 * (z1 + 24 * z2) := by
  have ra := half_a_B h0 h1 x1 x2 y1 y2 z1 z2 hy2 g k
  rw [err_B]
  cases g
  · have o1 := half_c_other h0 h1 x1 x2 y1 y2 z1 z2 hz2 false k true true false rfl rfl rfl
    have o2 := half_c_other h0 h1 x1 x2 y1 y2 z1 z2 hz2 false k true false true rfl rfl rfl
    cases k
    · have d := half_c_same h0 h1 x1 x2 y1 y2 z1 z2 hz1 hz2 false false true true rfl rfl
      linarith
    · have d := half_c_same h0 h1 x1 x2 y1 y2 z1 z2 hz1 hz2 false true true false rfl rfl
      linarith
  · have o1 := half_c_other h0 h1 x1 x2 y1 y2 z1 z2 hz2 true k false true false rfl rfl rfl
    have o2 := half_c_other h0 h1 x1 x2 y1 y2 z1 z2 hz2 true k false false true rfl rfl rfl
    cases k
    · have d := half_c_same h0 h1 x1 x2 y1 y2 z1 z2 hz1 hz2 true false false true rfl rfl
      linarith
    · have d := half_c_same h0 h1 x1 x2 y1 y2 z1 z2 hz1 hz2 true true false false rfl rfl
      linarith

theorem half_pay_h (x1 x2 y1 y2 z1 z2 : ℝ) :
    avgL (halfPolicy x1 x2 y1 y2 z1 z2) none paid = 2 * x1 := by
  have e := half_avg_h x1 x2 y1 y2 z1 z2 paid
  simp only [paid_full_h, paid_free] at e
  linarith

theorem half_pay_a (x1 x2 y1 y2 z1 z2 : ℝ) (g : Bool) :
    avgL (halfPolicy x1 x2 y1 y2 z1 z2) (some (Sum.inl g)) paid = y1 := by
  have e := half_avg_a x1 x2 y1 y2 z1 z2 g paid
  simp only [paid_pair, paid_free] at e
  linarith

theorem half_pay_c (x1 x2 y1 y2 z1 z2 : ℝ) (a b : Bool) :
    avgL (halfPolicy x1 x2 y1 y2 z1 z2) (some (Sum.inr ⟨a, b⟩)) paid = z1 := by
  have e := half_avg_c x1 x2 y1 y2 z1 z2 a b (!a) (!b) rfl rfl paid
  simp only [paid_full_c, paid_free] at e
  linarith

theorem half_buy {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x1 x2 y1 y2 z1 z2 : ℝ) :
    buyRate (eightClass ε h0 h1) (halfPolicy x1 x2 y1 y2 z1 z2) =
      79 / 80 * x1 + 3 / 32 * y1 + 33 / 80 * z1 := by
  have r0 := half_pay_h x1 x2 y1 y2 z1 z2
  have r1 := half_pay_a x1 x2 y1 y2 z1 z2 true
  have r2 := half_pay_a x1 x2 y1 y2 z1 z2 false
  have r3 := half_pay_c x1 x2 y1 y2 z1 z2 true true
  have r4 := half_pay_c x1 x2 y1 y2 z1 z2 true false
  have r5 := half_pay_c x1 x2 y1 y2 z1 z2 false true
  have r6 := half_pay_c x1 x2 y1 y2 z1 z2 false false
  rw [eight_buyRate, sum_obs]
  simp only [obsWt]
  linarith

/-- Feasibility of the family under the unchanged mean ceiling. -/
theorem half_attains {ε b T x1 x2 y1 y2 z1 z2 : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hz1 : 0 ≤ z1)
    (hz2 : 0 ≤ z2) (hx : 2 * x1 + 4 * x2 = 1) (hy : y1 + 2 * y2 = 1)
    (hz : z1 + 12 * z2 = 1)
    (hb : 79 / 80 * x1 + 3 / 32 * y1 + 33 / 80 * z1 ≤ b)
    (hA : 79 / 80 * (x1 + 3 * x2) + 1 / 80 ≤ T)
    (hB : 14 / 80 * y2 + 22 / 80 * (z1 + 24 * z2) ≤ T) (hT : T ≤ 7 / 10) :
    Attains (eightClass ε h0 h1) b (halfPolicy x1 x2 y1 y2 z1 z2) T := by
  have hl : IsLottery (halfPolicy x1 x2 y1 y2 z1 z2) :=
    halfPolicy_lottery hx1 hx2 hy1 hy2 hz1 hz2 hx hy hz
  have he : ∀ y, classErr (eightClass ε h0 h1) (halfPolicy x1 x2 y1 y2 z1 z2) y ≤ T := by
    intro y
    obtain ⟨a, g, k⟩ := y
    cases a
    · exact le_trans (half_err_B h0 h1 x1 x2 y1 y2 z1 z2 hy2 hz1 hz2 g k) hB
    · exact le_trans (half_err_A h0 h1 x1 x2 y1 y2 z1 z2 hl hx1 hx2 g k) hA
  refine ⟨hl, ?_, ?_, he⟩
  · rw [half_buy]
    exact hb
  · have hm := wmean_le (eightClass ε h0 h1) he
    have hc : (eightClass ε h0 h1).ceiling = 445 / 640 + 1 / 100 := by
      first
        | rfl
        | simp [eightClass]
    rw [hc]
    linarith

/-- Unrestricted half-budget policy with every class error at most 11/20. -/
theorem unrestricted_half_attains {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Attains (eightClass ε h0 h1) (1 / 2)
      (halfPolicy (65 / 158) (7 / 158) 1 0 0 (1 / 12)) (11 / 20) := by
  refine half_attains h0 h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- C(1/2) = 11/20 on the eight-class instance, for every noise level in [0, 1]. -/
theorem half_review_value {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    optRisk (eightClass ε h0 h1) (1 / 2) = 11 / 20 := by
  have ha := unrestricted_half_attains h0 h1
  obtain ⟨⟨q, hq⟩, hmin⟩ :=
    optRisk_attained (eightClass ε h0 h1) (1 / 2) ⟨_, _, ha⟩
  exact le_antisymm (hmin _ _ ha) (half_budget_floor h0 h1 hq)

/-! ### The full-review optimizer as a question lottery -/

/-- Full-review optimizer of Part 9 as a law over (question, decoder) pairs. -/
noncomputable def fullReview : Option (Sum Bool (Prod Bool Bool)) →
    Prod (Prod Bool (Prod Bool Bool) → Bool) (Bool → Prod Bool (Prod Bool Bool)) → ℝ :=
  obsPush (fun _ (_ : Bool) => 1 / 2) (fun m b => (fullPlan m b).2)

theorem fullReview_lottery : IsLottery fullReview := by
  have hw : IsLottery
      (fun (_ : Option (Sum Bool (Prod Bool Bool))) (_ : Bool) => (1 / 2 : ℝ)) := by
    refine ⟨fun _ _ => by norm_num, fun _ => ?_⟩
    rw [sum_bool_real]
    norm_num
  exact obsPush_lottery hw (fun m b => (fullPlan m b).2)

theorem full_flag : ∀ (m : Option (Sum Bool (Prod Bool Bool))) (b : Bool),
    Prod.mk true (fullPlan m b).2 = fullPlan m b
  | none, _ => rfl
  | some (Sum.inl _), _ => rfl
  | some (Sum.inr _), _ => rfl

theorem fullReview_avg (m : Option (Sum Bool (Prod Bool Bool)))
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (asPlan fullReview) m c = avgL fullPolicy m c := by
  have a1 : avgL (asPlan fullReview) m c = ∑ d, fullReview m d * c (Prod.mk true d) :=
    pushLaw_sum fullReview (Prod.mk true) m c
  have a2 : ∑ d, fullReview m d * c (Prod.mk true d) =
      ∑ b : Bool, (1 / 2 : ℝ) * c (Prod.mk true (fullPlan m b).2) :=
    obsPush_avg (fun (_ : Option (Sum Bool (Prod Bool Bool))) (_ : Bool) => (1 / 2 : ℝ))
      (fun m b => (fullPlan m b).2) m (fun d => c (Prod.mk true d))
  have a3 := fullPolicy_avg m c
  have hb := full_flag m
  rw [sum_bool_real, hb true, hb false] at a2
  exact (a1.trans a2).trans a3.symm

theorem fullReview_err {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Prod Bool (Prod Bool Bool)) :
    fullErr (eightClass ε h0 h1) fullReview y =
      classErr (eightClass ε h0 h1) fullPolicy y := by
  have e1 := eight_classErr h0 h1 (asPlan fullReview) y
  have e2 := eight_classErr h0 h1 fullPolicy y
  have e3 : ∑ m, obsLaw y m * avgL (asPlan fullReview) m (qLoss ε y) =
      ∑ m, obsLaw y m * avgL fullPolicy m (qLoss ε y) :=
    Finset.sum_congr rfl (fun m _ => by rw [fullReview_avg m (qLoss ε y)])
  rw [← asPlan_err, e1, e2, e3]

/-- The full-review optimizer is eligible at every nonnegative slack. -/
theorem full_eligible {ε δ : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hd : 0 ≤ δ) :
    Eligible (eightClass ε h0 h1) δ fullReview := by
  have ha := full_attains h0 h1
  have hf : fullErr (eightClass ε h0 h1) fullReview =
      classErr (eightClass ε h0 h1) fullPolicy :=
    funext (fun y => fullReview_err h0 h1 y)
  refine ⟨fullReview_lottery, ?_, ?_⟩
  · rw [hf]
    exact ha.2.2.1
  · intro y
    have hy := ha.2.2.2 y
    rw [hf, full_review_value h0 h1]
    linarith

/-! ### Question-wise thinning -/

/-- Indicator that a plan purchases question f. -/
noncomputable def askInd {α : Type} [Fintype α] [DecidableEq α] (f : α → Bool)
    (i : Prod Bool (Prod (α → Bool) (Bool → α))) : ℝ :=
  if i.1 = true ∧ i.2.1 = f then (1 : ℝ) else 0

theorem askInd_nonneg {α : Type} [Fintype α] [DecidableEq α] (f : α → Bool)
    (i : Prod Bool (Prod (α → Bool) (Bool → α))) : 0 ≤ askInd f i := by
  unfold askInd
  exact ite_nonneg_real (by norm_num) (by norm_num)

theorem askInd_free {α : Type} [Fintype α] [DecidableEq α] (f : α → Bool) (o : α) :
    askInd f (freePlan o) = 0 := by
  unfold askInd
  exact if_neg (fun h => free_flag o h.1)

theorem askInd_true {α : Type} [Fintype α] [DecidableEq α] (f : α → Bool)
    (d : Prod (α → Bool) (Bool → α)) :
    askInd f (Prod.mk true d) = if d.1 = f then (1 : ℝ) else 0 := by
  by_cases h : d.1 = f
  · have a1 : askInd f (Prod.mk true d) = 1 := by
      unfold askInd
      exact if_pos ⟨rfl, h⟩
    have a2 : (if d.1 = f then (1 : ℝ) else 0) = 1 := if_pos h
    rw [a1, a2]
  · have a1 : askInd f (Prod.mk true d) = 0 := by
      unfold askInd
      exact if_neg (fun hc => h hc.2)
    have a2 : (if d.1 = f then (1 : ℝ) else 0) = 0 := if_neg h
    rw [a1, a2]

theorem askMass_avg {α M : Type} [Fintype α] [DecidableEq α]
    (p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ) (m : M) (f : α → Bool) :
    askMass p m f = avgL p m (askInd f) := rfl

theorem fullAsk_avg {α M : Type} [Fintype α] [DecidableEq α]
    (u : M → Prod (α → Bool) (Bool → α) → ℝ) (m : M) (f : α → Bool) :
    fullAsk u m f = avgL (asPlan u) m (askInd f) := by
  have h : avgL (asPlan u) m (askInd f) = ∑ d, u m d * askInd f (Prod.mk true d) :=
    pushLaw_sum u (Prod.mk true) m (askInd f)
  have h2 : ∑ d, u m d * askInd f (Prod.mk true d) = fullAsk u m f := by
    unfold fullAsk
    exact Finset.sum_congr rfl (fun d _ => by rw [askInd_true])
  exact (h.trans h2).symm

/-- Without review at the a observations, the purchased questions of the family are thinned
from the full-review optimizer. -/
theorem half_thin (x1 x2 y1 y2 z1 z2 : ℝ) (hx : x1 ≤ 1 / 2) (hy : y1 = 0)
    (hz : z1 ≤ 1 / 2) (f : Prod Bool (Prod Bool Bool) → Bool) :
    ∀ m, avgL (halfPolicy x1 x2 y1 y2 z1 z2) m (askInd f) ≤ avgL fullPolicy m (askInd f)
  | none => by
    have e := half_avg_h x1 x2 y1 y2 z1 z2 (askInd f)
    have e2 := fullPolicy_avg none (askInd f)
    simp only [askInd_free] at e
    have n1 := mul_le_mul_of_nonneg_right hx (askInd_nonneg f (fullPlan none true))
    have n2 := mul_le_mul_of_nonneg_right hx (askInd_nonneg f (fullPlan none false))
    linarith
  | some (Sum.inl g) => by
    have e := half_avg_a x1 x2 y1 y2 z1 z2 g (askInd f)
    have e2 := fullPolicy_avg (some (Sum.inl g)) (askInd f)
    simp only [askInd_free] at e
    have n0 : y1 * askInd f (pairPlan ⟨false, g, true⟩ ⟨false, g, false⟩) = 0 := by
      rw [hy, zero_mul]
    have n1 := askInd_nonneg f (fullPlan (some (Sum.inl g)) true)
    have n2 := askInd_nonneg f (fullPlan (some (Sum.inl g)) false)
    linarith
  | some (Sum.inr ⟨a, b⟩) => by
    have e := half_avg_c x1 x2 y1 y2 z1 z2 a b (!a) (!b) rfl rfl (askInd f)
    have e2 := fullPolicy_avg (some (Sum.inr ⟨a, b⟩)) (askInd f)
    simp only [askInd_free] at e
    have n1 := mul_le_mul_of_nonneg_right hz
      (askInd_nonneg f (fullPlan (some (Sum.inr ⟨a, b⟩)) true))
    have n2 := askInd_nonneg f (fullPlan (some (Sum.inr ⟨a, b⟩)) false)
    linarith

/-! ### Exact refitting and the gap at zero slack -/

/-- Refitted half-budget policy at zero slack with every class error at most 157/280. -/
theorem exact_refit_attains {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    RefitAttains (eightClass ε h0 h1) 0 (1 / 2)
      (halfPolicy (431 / 1106) (61 / 1106) 0 (1 / 2) (43 / 154) (37 / 616)) (157 / 280) := by
  refine ⟨?_, fullReview, full_eligible h0 h1 (le_refl 0), ?_⟩
  · refine half_attains h0 h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · intro m f
    rw [askMass_avg, fullAsk_avg, fullReview_avg]
    exact half_thin (431 / 1106) (61 / 1106) 0 (1 / 2) (43 / 154) (37 / 616)
      (by norm_num) rfl (by norm_num) f m

/-- Slack-dependent lower bound with the full-review optimum evaluated. -/
theorem refit_floor {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {δ T : ℝ} {p}
    (h : RefitAttains (eightClass ε h0 h1) δ (1 / 2) p T) :
    1256 * ε ≤ 2240 * (ε * T) + 7680 * δ := by
  have k := refit_half_lower h0 h1 h
  rw [full_review_value h0 h1] at k
  linarith

theorem exact_refit_floor {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hpos : 0 < ε) {T : ℝ} {p}
    (h : RefitAttains (eightClass ε h0 h1) 0 (1 / 2) p T) : 157 / 280 ≤ T := by
  have k := refit_floor h0 h1 h
  by_cases ht : 157 / 280 ≤ T
  · exact ht
  · have hn := not_le.mp ht
    have hs : 0 < 157 - 280 * T := by linarith
    have hm := mul_pos hpos hs
    linarith

/-- R_0(1/2) = 157/280 for every positive noise level. -/
theorem exact_refit_value {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hpos : 0 < ε) :
    refitRisk (eightClass ε h0 h1) 0 (1 / 2) = 157 / 280 := by
  have hm : ∃ p, RefitAttains (eightClass ε h0 h1) 0 (1 / 2) p (157 / 280) :=
    ⟨_, exact_refit_attains h0 h1⟩
  have hu := (refitRisk_sandwich (eightClass ε h0 h1) 0 (1 / 2) (157 / 280) hm).2
  refine le_antisymm hu ?_
  unfold refitRisk
  refine le_csInf ⟨157 / 280, hm⟩ ?_
  intro T hT
  have hT2 : ∃ p, RefitAttains (eightClass ε h0 h1) 0 (1 / 2) p T := hT
  obtain ⟨p, hp⟩ := hT2
  exact exact_refit_floor h0 h1 hpos hp

/-- Under exact full-review optimality the half-budget refit gap is 3/280 for every
positive noise level. -/
theorem positive_noise_gap {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hpos : 0 < ε) :
    refitRisk (eightClass ε h0 h1) 0 (1 / 2) - optRisk (eightClass ε h0 h1) (1 / 2) =
      3 / 280 := by
  rw [exact_refit_value h0 h1 hpos, half_review_value h0 h1]
  norm_num

theorem noiseHalf_le {ε : ℝ} (h0 : 0 ≤ ε) (y : Prod Bool (Prod Bool Bool)) :
    2 * noiseHalf ε y ≤ ε := by
  by_cases hc : y.1 = true ∧ y.2.2 = true
  · have e : noiseHalf ε y = ε / 2 := by
      unfold noiseHalf
      exact if_pos hc
    linarith
  · have e : noiseHalf ε y = 0 := by
      unfold noiseHalf
      exact if_neg hc
    linarith

/-- The same instance without response noise has no refit gap. -/
theorem zero_noise_gap (h0 : (0 : ℝ) ≤ 0) (h1 : (0 : ℝ) ≤ 1) :
    refitRisk (eightClass 0 h0 h1) 0 (1 / 2) - optRisk (eightClass 0 h0 h1) (1 / 2) = 0 := by
  have hz : ∀ y : Prod Bool (Prod Bool Bool), noiseHalf 0 y = 0 := by
    intro y
    have a := noiseHalf_le h0 y
    have b := (noiseHalf_bounds h0 h1 y).1
    linarith
  have hclean : ∀ y m h, h ≠ y → (eightClass 0 h0 h1).law y m h = 0 := by
    intro y m h hne
    rw [eight_law]
    have hc : channel 0 y h = 0 := by
      simp [channel, hz, hne]
    rw [hc, mul_zero]
  have hv := (noiseless_refit_value (eightClass 0 h0 h1) (1 / 2) (by norm_num) hclean
    ⟨_, _, unrestricted_half_attains h0 h1⟩).2
  rw [hv, sub_self]

/-- Arbitrarily small classwise response noise leaves a refit gap of 3/280 within one
family whose free observation laws, prior and mean ceiling are fixed. -/
theorem noisy_refit_discontinuity (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, ∃ h0 : 0 ≤ ε, ∃ h1 : ε ≤ 1,
      (∀ y, noiseRate (eightClass ε h0 h1) y ≤ η) ∧
      refitRisk (eightClass ε h0 h1) 0 (1 / 2) - optRisk (eightClass ε h0 h1) (1 / 2) =
        3 / 280 := by
  have hpos : 0 < min η 1 := lt_min hη zero_lt_one
  have h0 : 0 ≤ min η 1 := le_of_lt hpos
  have h1 : min η 1 ≤ 1 := min_le_right η 1
  refine ⟨min η 1, h0, h1, ?_, positive_noise_gap h0 h1 hpos⟩
  intro y
  have hl := min_le_left η 1
  have hb := noiseHalf_le h0 y
  rw [eight_noiseRate]
  linarith

/-! ## Part 11. The slack endpoint of the eight-class instance (Section 3)

At a_g the common question asks for the position of the response, which puts each A label
together with the correspondingly indexed B label. The same question serves a full decoder
that returns A labels and a scarce decoder that returns B labels. -/

/-- Position bit of a response. -/
def posAsk (h : Prod Bool (Prod Bool Bool)) : Bool := h.2.2

/-- Reviewed plan that asks for the position and returns the label of kind a and pair g. -/
def posPlan (a g : Bool) :
    Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) :=
  Prod.mk true (Prod.mk posAsk (fun b => Prod.mk a (Prod.mk g b)))

/-- A plan that is correct on the response y and on the first erroneous response loses at
most half of the response error. -/
theorem qLoss_half {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (y : Prod Bool (Prod Bool Bool))
    (i : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))))
    (h : planAct i y = y) (ht : planAct i ⟨false, y.2.1, true⟩ = y) :
    2 * qLoss ε y i ≤ ε := by
  have b := (noiseHalf_bounds h0 h1 y).1
  have c := noiseHalf_le h0 y
  have d := mul_le_mul_of_nonneg_left
    (miss_le_one (planAct i ⟨false, y.2.1, false⟩) y) b
  unfold qLoss
  rw [miss_eq_zero h, miss_eq_zero ht]
  linarith

theorem pos_odd_A {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (g : Bool) :
    2 * qLoss ε ⟨true, g, true⟩ (posPlan true g) ≤ ε := by
  refine qLoss_half h0 h1 _ _ ?_ ?_
  · cases g <;>
      first | rfl | decide | simp [planAct, posPlan, posAsk]
  · cases g <;>
      first | rfl | decide | simp [planAct, posPlan, posAsk]

theorem pos_even_A (ε : ℝ) (g : Bool) :
    qLoss ε ⟨true, g, false⟩ (posPlan true g) = 0 := by
  refine qLoss_zero ε _ _ ?_ ?_
  · cases g <;>
      first | decide | simp [planAct, posPlan, posAsk]
  · cases g <;>
      first | decide | simp [planAct, posPlan, posAsk]

theorem pos_zero_B (ε : ℝ) (g k : Bool) :
    qLoss ε ⟨false, g, k⟩ (posPlan false g) = 0 := by
  refine qLoss_zero ε _ _ ?_ ?_
  · cases g <;> cases k <;>
      first | decide | simp [planAct, posPlan, posAsk]
  · cases g <;> cases k <;>
      first | decide | simp [planAct, posPlan, posAsk]

theorem paid_position (a g : Bool) : paid (posPlan a g) = 1 := by
  have h : (posPlan a g).1 = true := rfl
  unfold paid
  exact if_pos h

/-- The full and the scarce plan at a_g purchase the same question. -/
theorem askInd_position (f : Prod Bool (Prod Bool Bool) → Bool) (g : Bool) :
    askInd f (posPlan false g) = askInd f (posPlan true g) := by
  first
    | rfl
    | simp [askInd, posPlan]

/-- Named full-review plans of the slack construction. -/
def slackPlan : Option (Sum Bool (Prod Bool Bool)) → Bool →
    Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool)))
  | none, b => fullPlan none b
  | some (Sum.inl g), _ => posPlan true g
  | some (Sum.inr j), b => fullPlan (some (Sum.inr j)) b

/-- Private coin: at h the odd A pair has mass x and the even A pair has mass y. -/
noncomputable def slackWt (x y : ℝ) : Option (Sum Bool (Prod Bool Bool)) → Bool → ℝ
  | none, true => x
  | none, false => y
  | some _, _ => 1 / 2

/-- Full-review policy of the slack construction as a law over (question, decoder) pairs. -/
noncomputable def slackReview (x y : ℝ) : Option (Sum Bool (Prod Bool Bool)) →
    Prod (Prod Bool (Prod Bool Bool) → Bool) (Bool → Prod Bool (Prod Bool Bool)) → ℝ :=
  obsPush (slackWt x y) (fun m b => (slackPlan m b).2)

theorem slackWt_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ m b, 0 ≤ slackWt x y m b
  | none, true => hx
  | none, false => hy
  | some _, _ => by
    simp only [slackWt]
    norm_num

theorem slackWt_sum {x y : ℝ} (hxy : x + y = 1) : ∀ m, ∑ b, slackWt x y m b = 1
  | none => by
    rw [sum_bool_real]
    simp only [slackWt]
    linarith
  | some _ => by
    rw [sum_bool_real]
    simp only [slackWt]
    norm_num

theorem slackReview_lottery {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = 1) :
    IsLottery (slackReview x y) := by
  have hw : IsLottery (slackWt x y) := ⟨slackWt_nonneg hx hy, slackWt_sum hxy⟩
  exact obsPush_lottery hw (fun m b => (slackPlan m b).2)

theorem slack_flag : ∀ (m : Option (Sum Bool (Prod Bool Bool))) (b : Bool),
    Prod.mk true (slackPlan m b).2 = slackPlan m b
  | none, _ => rfl
  | some (Sum.inl _), _ => rfl
  | some (Sum.inr _), _ => rfl

theorem slackReview_avg (x y : ℝ) (m : Option (Sum Bool (Prod Bool Bool)))
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (asPlan (slackReview x y)) m c =
      slackWt x y m true * c (slackPlan m true) +
        slackWt x y m false * c (slackPlan m false) := by
  have a1 : avgL (asPlan (slackReview x y)) m c =
      ∑ d, slackReview x y m d * c (Prod.mk true d) :=
    pushLaw_sum (slackReview x y) (Prod.mk true) m c
  have a2 : ∑ d, slackReview x y m d * c (Prod.mk true d) =
      ∑ b : Bool, slackWt x y m b * c (Prod.mk true (slackPlan m b).2) :=
    obsPush_avg (slackWt x y) (fun m b => (slackPlan m b).2) m
      (fun d => c (Prod.mk true d))
  have hb := slack_flag m
  rw [sum_bool_real, hb true, hb false] at a2
  exact a1.trans a2

theorem slack_avg_h (x y : ℝ)
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (asPlan (slackReview x y)) none c =
      x * c (fullPlan none true) + y * c (fullPlan none false) := by
  have h := slackReview_avg x y none c
  simp only [slackWt, slackPlan] at h
  linarith

theorem slack_avg_a (x y : ℝ) (g : Bool)
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (asPlan (slackReview x y)) (some (Sum.inl g)) c = c (posPlan true g) := by
  have h := slackReview_avg x y (some (Sum.inl g)) c
  simp only [slackWt, slackPlan] at h
  linarith

theorem slack_avg_c (x y : ℝ) (j : Prod Bool Bool)
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (asPlan (slackReview x y)) (some (Sum.inr j)) c =
      1 / 2 * c (fullPlan (some (Sum.inr j)) true) +
        1 / 2 * c (fullPlan (some (Sum.inr j)) false) := by
  have h := slackReview_avg x y (some (Sum.inr j)) c
  simp only [slackWt, slackPlan] at h
  linarith

theorem slack_err_A {ε T x y : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hodd : 79 / 80 * y + ε / 160 ≤ T) (heven : 79 / 80 * x ≤ T) (g k : Bool) :
    classErr (eightClass ε h0 h1) (asPlan (slackReview x y)) ⟨true, g, k⟩ ≤ T := by
  have e0 := slack_avg_h x y (qLoss ε ⟨true, g, k⟩)
  have e1 := slack_avg_a x y g (qLoss ε ⟨true, g, k⟩)
  rw [err_A]
  cases k
  · have z : y * qLoss ε ⟨true, g, false⟩ (fullPlan none false) = 0 :=
      scaled_zero (full_zero_h ε g false)
    have u : x * qLoss ε ⟨true, g, false⟩ (fullPlan none true) ≤ x :=
      scaled_le hx (qLoss_le_one h0 h1 _ _)
    have w := pos_even_A ε g
    linarith
  · have z : x * qLoss ε ⟨true, g, true⟩ (fullPlan none true) = 0 :=
      scaled_zero (full_zero_h ε g true)
    have u : y * qLoss ε ⟨true, g, true⟩ (fullPlan none false) ≤ y :=
      scaled_le hy (qLoss_le_one h0 h1 _ _)
    have w := pos_odd_A h0 h1 g
    linarith

theorem slack_err_B {ε x y : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y = 1) (g k : Bool) :
    classErr (eightClass ε h0 h1) (asPlan (slackReview x y)) ⟨false, g, k⟩ ≤ 9 / 20 := by
  have hl : IsLottery (asPlan (slackReview x y)) :=
    asPlan_lottery (slackReview_lottery hx hy hxy)
  have hr : ∀ m, avgL (asPlan (slackReview x y)) m (qLoss ε ⟨false, g, k⟩) ≤ 1 := fun m =>
    (avg_range hl m (qLoss ε ⟨false, g, k⟩)
      (fun i => ⟨qLoss_nonneg h0 h1 _ i, qLoss_le_one h0 h1 _ i⟩)).2
  have hz : ∀ s : Bool,
      avgL (asPlan (slackReview x y)) (some (Sum.inr ⟨(!g), s⟩))
        (qLoss ε ⟨false, g, k⟩) = 0 := by
    intro s
    have a1 := slack_avg_c x y ⟨(!g), s⟩ (qLoss ε ⟨false, g, k⟩)
    have a2 := full_zero_c ε g k true s
    have a3 := full_zero_c ε g k false s
    linarith
  have ra := hr (some (Sum.inl g))
  rw [err_B]
  cases g
  · have z1 : avgL (asPlan (slackReview x y)) (some (Sum.inr ⟨true, true⟩))
        (qLoss ε ⟨false, false, k⟩) = 0 := hz true
    have z2 : avgL (asPlan (slackReview x y)) (some (Sum.inr ⟨true, false⟩))
        (qLoss ε ⟨false, false, k⟩) = 0 := hz false
    have r1 := hr (some (Sum.inr ⟨false, true⟩))
    have r2 := hr (some (Sum.inr ⟨false, false⟩))
    cases k <;> linarith
  · have z1 : avgL (asPlan (slackReview x y)) (some (Sum.inr ⟨false, true⟩))
        (qLoss ε ⟨false, true, k⟩) = 0 := hz true
    have z2 : avgL (asPlan (slackReview x y)) (some (Sum.inr ⟨false, false⟩))
        (qLoss ε ⟨false, true, k⟩) = 0 := hz false
    have r1 := hr (some (Sum.inr ⟨true, true⟩))
    have r2 := hr (some (Sum.inr ⟨true, false⟩))
    cases k <;> linarith

/-- Eligibility of the slack construction reduces to linear inequalities in its weights. -/
theorem slackReview_eligible {ε δ T x y : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : x + y = 1) (hodd : 79 / 80 * y + ε / 160 ≤ T)
    (heven : 79 / 80 * x ≤ T) (hB : 9 / 20 ≤ T) (hT : T ≤ 7 / 10)
    (hd : T ≤ 79 / 160 + δ) :
    Eligible (eightClass ε h0 h1) δ (slackReview x y) := by
  have he : ∀ v, fullErr (eightClass ε h0 h1) (slackReview x y) v ≤ T := by
    intro v
    rw [← asPlan_err]
    obtain ⟨a, g, k⟩ := v
    cases a
    · exact le_trans (slack_err_B h0 h1 hx hy hxy g k) hB
    · exact slack_err_A h0 h1 hx hy hodd heven g k
  refine ⟨slackReview_lottery hx hy hxy, ?_, ?_⟩
  · have hm : wmean (eightClass ε h0 h1)
        (fullErr (eightClass ε h0 h1) (slackReview x y)) ≤ T :=
      wmean_le (eightClass ε h0 h1) he
    have hc : (eightClass ε h0 h1).ceiling = 445 / 640 + 1 / 100 := by
      first
        | rfl
        | simp [eightClass]
    rw [hc]
    linarith
  · intro v
    have hv := he v
    rw [full_review_value h0 h1]
    linarith

/-- Half-budget policy of the slack construction. It agrees with the unrestricted family at
h and at every c_j, and asks the position question at a_g. -/
noncomputable def slackHalf (x1 x2 z1 z2 : ℝ) :
    Option (Sum Bool (Prod Bool Bool)) →
    Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ
  | none => halfPolicy x1 x2 1 0 z1 z2 none
  | some (Sum.inl g) => fun i => if i = posPlan false g then 1 else 0
  | some (Sum.inr j) => halfPolicy x1 x2 1 0 z1 z2 (some (Sum.inr j))

theorem slackHalf_avg_h (x1 x2 z1 z2 : ℝ)
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (slackHalf x1 x2 z1 z2) none c = avgL (halfPolicy x1 x2 1 0 z1 z2) none c := by
  first
    | rfl
    | simp only [avgL, slackHalf]

theorem slackHalf_avg_a (x1 x2 z1 z2 : ℝ) (g : Bool)
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (slackHalf x1 x2 z1 z2) (some (Sum.inl g)) c = c (posPlan false g) := by
  have h : avgL (slackHalf x1 x2 z1 z2) (some (Sum.inl g)) c = 1 * c (posPlan false g) :=
    sum_ite_mul (posPlan false g) 1 c
  rw [one_mul] at h
  exact h

theorem slackHalf_avg_c (x1 x2 z1 z2 : ℝ) (j : Prod Bool Bool)
    (c : Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
      (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    avgL (slackHalf x1 x2 z1 z2) (some (Sum.inr j)) c =
      avgL (halfPolicy x1 x2 1 0 z1 z2) (some (Sum.inr j)) c := by
  first
    | rfl
    | simp only [avgL, slackHalf]

theorem slackHalf_nonneg {x1 x2 z1 z2 : ℝ}
    (hl : IsLottery (halfPolicy x1 x2 1 0 z1 z2)) :
    ∀ m i, 0 ≤ slackHalf x1 x2 z1 z2 m i
  | none, i => hl.1 none i
  | some (Sum.inl g), i => by
    have h : 0 ≤ (if i = posPlan false g then (1 : ℝ) else 0) :=
      ite_nonneg_real (by norm_num) (by norm_num)
    exact h
  | some (Sum.inr j), i => hl.1 (some (Sum.inr j)) i

theorem slackHalf_sum {x1 x2 z1 z2 : ℝ}
    (hl : IsLottery (halfPolicy x1 x2 1 0 z1 z2)) :
    ∀ m, ∑ i, slackHalf x1 x2 z1 z2 m i = 1
  | none => hl.2 none
  | some (Sum.inl g) => by
    have h := sum_ite_mul (posPlan false g) (1 : ℝ) (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    exact h
  | some (Sum.inr j) => hl.2 (some (Sum.inr j))

theorem slackHalf_lottery {x1 x2 z1 z2 : ℝ}
    (hl : IsLottery (halfPolicy x1 x2 1 0 z1 z2)) : IsLottery (slackHalf x1 x2 z1 z2) :=
  ⟨slackHalf_nonneg hl, slackHalf_sum hl⟩

theorem slackHalf_err_A {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x1 x2 z1 z2 : ℝ)
    (hl : IsLottery (slackHalf x1 x2 z1 z2)) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (g k : Bool) :
    classErr (eightClass ε h0 h1) (slackHalf x1 x2 z1 z2) ⟨true, g, k⟩ ≤
      79 / 80 * (x1 + 3 * x2) + 1 / 80 := by
  have e := half_h_A h0 h1 x1 x2 1 0 z1 z2 hx1 hx2 g k
  have e2 := slackHalf_avg_h x1 x2 z1 z2 (qLoss ε ⟨true, g, k⟩)
  have r := (avg_range hl (some (Sum.inl g)) (qLoss ε ⟨true, g, k⟩)
    (fun i => ⟨qLoss_nonneg h0 h1 _ i, qLoss_le_one h0 h1 _ i⟩)).2
  rw [err_A]
  linarith

theorem slackHalf_err_B {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x1 x2 z1 z2 : ℝ)
    (hq : IsLottery (halfPolicy x1 x2 1 0 z1 z2)) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2)
    (g k : Bool) :
    classErr (eightClass ε h0 h1) (slackHalf x1 x2 z1 z2) ⟨false, g, k⟩ ≤
      22 / 80 * (z1 + 24 * z2) := by
  have b := half_err_B h0 h1 x1 x2 1 0 z1 z2 (le_refl (0 : ℝ)) hz1 hz2 g k
  have b2 := err_B h0 h1 (halfPolicy x1 x2 1 0 z1 z2) g k
  have n := (avg_range hq (some (Sum.inl g)) (qLoss ε ⟨false, g, k⟩)
    (fun i => ⟨qLoss_nonneg h0 h1 _ i, qLoss_le_one h0 h1 _ i⟩)).1
  have a := slackHalf_avg_a x1 x2 z1 z2 g (qLoss ε ⟨false, g, k⟩)
  have z := pos_zero_B ε g k
  have c1 := slackHalf_avg_c x1 x2 z1 z2 ⟨true, true⟩ (qLoss ε ⟨false, g, k⟩)
  have c2 := slackHalf_avg_c x1 x2 z1 z2 ⟨true, false⟩ (qLoss ε ⟨false, g, k⟩)
  have c3 := slackHalf_avg_c x1 x2 z1 z2 ⟨false, true⟩ (qLoss ε ⟨false, g, k⟩)
  have c4 := slackHalf_avg_c x1 x2 z1 z2 ⟨false, false⟩ (qLoss ε ⟨false, g, k⟩)
  have c5 := slackHalf_avg_c x1 x2 z1 z2 ⟨g, k⟩ (qLoss ε ⟨false, g, k⟩)
  rw [err_B]
  linarith

theorem slackHalf_buy {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x1 x2 z1 z2 : ℝ) :
    buyRate (eightClass ε h0 h1) (slackHalf x1 x2 z1 z2) =
      79 / 80 * x1 + 3 / 32 + 33 / 80 * z1 := by
  have r0 := slackHalf_avg_h x1 x2 z1 z2 paid
  have s0 := half_pay_h x1 x2 1 0 z1 z2
  have r1 := slackHalf_avg_a x1 x2 z1 z2 true paid
  have r2 := slackHalf_avg_a x1 x2 z1 z2 false paid
  have p1 := paid_position false true
  have p2 := paid_position false false
  have r3 := slackHalf_avg_c x1 x2 z1 z2 ⟨true, true⟩ paid
  have r4 := slackHalf_avg_c x1 x2 z1 z2 ⟨true, false⟩ paid
  have r5 := slackHalf_avg_c x1 x2 z1 z2 ⟨false, true⟩ paid
  have r6 := slackHalf_avg_c x1 x2 z1 z2 ⟨false, false⟩ paid
  have s3 := half_pay_c x1 x2 1 0 z1 z2 true true
  have s4 := half_pay_c x1 x2 1 0 z1 z2 true false
  have s5 := half_pay_c x1 x2 1 0 z1 z2 false true
  have s6 := half_pay_c x1 x2 1 0 z1 z2 false false
  rw [eight_buyRate, sum_obs]
  simp only [obsWt]
  linarith

theorem slackHalf_attains {ε b T x1 x2 z1 z2 : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2)
    (hx : 2 * x1 + 4 * x2 = 1) (hz : z1 + 12 * z2 = 1)
    (hb : 79 / 80 * x1 + 3 / 32 + 33 / 80 * z1 ≤ b)
    (hA : 79 / 80 * (x1 + 3 * x2) + 1 / 80 ≤ T)
    (hB : 22 / 80 * (z1 + 24 * z2) ≤ T) (hT : T ≤ 7 / 10) :
    Attains (eightClass ε h0 h1) b (slackHalf x1 x2 z1 z2) T := by
  have hq : IsLottery (halfPolicy x1 x2 1 0 z1 z2) :=
    halfPolicy_lottery hx1 hx2 (by norm_num) (by norm_num) hz1 hz2 hx (by norm_num) hz
  have hl : IsLottery (slackHalf x1 x2 z1 z2) := slackHalf_lottery hq
  have he : ∀ y, classErr (eightClass ε h0 h1) (slackHalf x1 x2 z1 z2) y ≤ T := by
    intro y
    obtain ⟨a, g, k⟩ := y
    cases a
    · exact le_trans (slackHalf_err_B h0 h1 x1 x2 z1 z2 hq hz1 hz2 g k) hB
    · exact le_trans (slackHalf_err_A h0 h1 x1 x2 z1 z2 hl hx1 hx2 g k) hA
  refine ⟨hl, ?_, ?_, he⟩
  · rw [slackHalf_buy]
    exact hb
  · have hm := wmean_le (eightClass ε h0 h1) he
    have hc : (eightClass ε h0 h1).ceiling = 445 / 640 + 1 / 100 := by
      first
        | rfl
        | simp [eightClass]
    rw [hc]
    linarith

/-- Question-wise thinning of the scarce policy from the slack full-review lottery. -/
theorem slack_thin (x1 x2 z1 z2 x y : ℝ) (hx : x1 ≤ x) (hy : x1 ≤ y)
    (hz : z1 ≤ 1 / 2) (f : Prod Bool (Prod Bool Bool) → Bool) :
    ∀ m, avgL (slackHalf x1 x2 z1 z2) m (askInd f) ≤
      avgL (asPlan (slackReview x y)) m (askInd f)
  | none => by
    have e := half_avg_h x1 x2 1 0 z1 z2 (askInd f)
    have e1 := slackHalf_avg_h x1 x2 z1 z2 (askInd f)
    have e2 := slack_avg_h x y (askInd f)
    simp only [askInd_free] at e
    have n1 := mul_le_mul_of_nonneg_right hx (askInd_nonneg f (fullPlan none true))
    have n2 := mul_le_mul_of_nonneg_right hy (askInd_nonneg f (fullPlan none false))
    linarith
  | some (Sum.inl g) => by
    have e1 := slackHalf_avg_a x1 x2 z1 z2 g (askInd f)
    have e2 := slack_avg_a x y g (askInd f)
    have e3 := askInd_position f g
    linarith
  | some (Sum.inr ⟨a, b⟩) => by
    have e := half_avg_c x1 x2 1 0 z1 z2 a b (!a) (!b) rfl rfl (askInd f)
    have e1 := slackHalf_avg_c x1 x2 z1 z2 ⟨a, b⟩ (askInd f)
    have e2 := slack_avg_c x y ⟨a, b⟩ (askInd f)
    simp only [askInd_free] at e
    have n1 := mul_le_mul_of_nonneg_right hz
      (askInd_nonneg f (fullPlan (some (Sum.inr ⟨a, b⟩)) true))
    have n2 := askInd_nonneg f (fullPlan (some (Sum.inr ⟨a, b⟩)) false)
    linarith

/-- At slack ε/320 the unrestricted half-budget value 11/20 is attained by refitting. -/
theorem slack_endpoint_attains {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    RefitAttains (eightClass ε h0 h1) (ε / 320) (1 / 2)
      (slackHalf (65 / 158) (7 / 158) 0 (1 / 12)) (11 / 20) := by
  refine ⟨?_, slackReview (1 / 2 + ε / 316) (1 / 2 - ε / 316), ?_, ?_⟩
  · refine slackHalf_attains h0 h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine slackReview_eligible (T := 79 / 160 + ε / 320) h0 h1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  · intro m f
    rw [askMass_avg, fullAsk_avg]
    exact slack_thin (65 / 158) (7 / 158) 0 (1 / 12) (1 / 2 + ε / 316) (1 / 2 - ε / 316)
      (by linarith) (by linarith) (by norm_num) f m

/-! ## Part 12. Mixtures of refitted pairs and the exact slack curve (Section 3) -/

theorem mix_le {t a b A B : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ha : a ≤ A) (hb : b ≤ B) :
    (1 - t) * a + t * b ≤ (1 - t) * A + t * B := by
  have s : 0 ≤ 1 - t := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_left ha s) (mul_le_mul_of_nonneg_left hb t0)

theorem mix_le_same {t a b G : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ha : a ≤ G) (hb : b ≤ G) :
    (1 - t) * a + t * b ≤ G := by
  have h := mix_le t0 t1 ha hb
  linarith

theorem buyRate_mix {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (t : ℝ) (p q : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ) :
    buyRate P (mixLaw t p q) = (1 - t) * buyRate P p + t * buyRate P q := by
  unfold buyRate
  exact expect_mix t p q _

theorem classErr_mix {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (t : ℝ) (p q : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ)
    (y : α) :
    classErr P (mixLaw t p q) y = (1 - t) * classErr P p y + t * classErr P q y := by
  unfold classErr
  exact expect_mix t p q _

theorem fullErr_mix {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (t : ℝ) (u v : M → Prod (α → Bool) (Bool → α) → ℝ) (y : α) :
    fullErr P (mixLaw t u v) y = (1 - t) * fullErr P u y + t * fullErr P v y := by
  unfold fullErr
  exact expect_mix t u v _

theorem askMass_mix {α M : Type} [Fintype α] [DecidableEq α] (t : ℝ)
    (p q : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ) (m : M) (f : α → Bool) :
    askMass (mixLaw t p q) m f = (1 - t) * askMass p m f + t * askMass q m f := by
  unfold askMass
  exact mixLaw_sum t p q m _

theorem fullAsk_mix {α M : Type} [Fintype α] [DecidableEq α] (t : ℝ)
    (u v : M → Prod (α → Bool) (Bool → α) → ℝ) (m : M) (f : α → Bool) :
    fullAsk (mixLaw t u v) m f = (1 - t) * fullAsk u m f + t * fullAsk v m f := by
  unfold fullAsk
  exact mixLaw_sum t u v m _

/-- Refitted pairs are closed under mixing. Slack and error level interpolate linearly,
while the budget and the mean ceiling are unchanged. -/
theorem refit_mix {α M : Type} [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M)
    {δ0 δ1 b T0 T1 t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {p q : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ}
    (hp : RefitAttains P δ0 b p T0) (hq : RefitAttains P δ1 b q T1) :
    RefitAttains P ((1 - t) * δ0 + t * δ1) b (mixLaw t p q) ((1 - t) * T0 + t * T1) := by
  obtain ⟨⟨lp, bp, gp, kp⟩, u, ⟨lu, gu, ku⟩, au⟩ := hp
  obtain ⟨⟨lq, bq, gq, kq⟩, v, ⟨lv, gv, kv⟩, av⟩ := hq
  refine ⟨⟨mixLaw_lottery t0 t1 lp lq, ?_, ?_, ?_⟩, mixLaw t u v,
    ⟨mixLaw_lottery t0 t1 lu lv, ?_, ?_⟩, ?_⟩
  · have e := buyRate_mix P t p q
    have k := mix_le_same t0 t1 bp bq
    linarith
  · have w1 : ∀ y, classErr P (mixLaw t p q) y ≤
        (1 - t) * (classErr P p y + 0) + t * classErr P q y := by
      intro y
      have e := classErr_mix P t p q y
      linarith
    have w := wmean_repair P t 0 (classErr P (mixLaw t p q)) (classErr P p)
      (classErr P q) w1
    have k := mix_le_same t0 t1 gp gq
    linarith
  · intro y
    have e := classErr_mix P t p q y
    have k := mix_le t0 t1 (kp y) (kq y)
    linarith
  · have w1 : ∀ y, fullErr P (mixLaw t u v) y ≤
        (1 - t) * (fullErr P u y + 0) + t * fullErr P v y := by
      intro y
      have e := fullErr_mix P t u v y
      linarith
    have w := wmean_repair P t 0 (fullErr P (mixLaw t u v)) (fullErr P u)
      (fullErr P v) w1
    have k := mix_le_same t0 t1 gu gv
    linarith
  · intro y
    have e := fullErr_mix P t u v y
    have k := mix_le t0 t1 (ku y) (kv y)
    linarith
  · intro m f
    have e1 := askMass_mix t p q m f
    have e2 := fullAsk_mix t u v m f
    have k := mix_le t0 t1 (au m f) (av m f)
    linarith

theorem refit_slack_mono {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    {P : Problem α M} {δ δ' b T : ℝ}
    {p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ} (hd : δ ≤ δ')
    (h : RefitAttains P δ b p T) : RefitAttains P δ' b p T := by
  obtain ⟨ha, u, ⟨lu, gu, ku⟩, au⟩ := h
  refine ⟨ha, u, ⟨lu, gu, ?_⟩, au⟩
  intro y
  have k := ku y
  linarith

/-- An attained level that bounds every refitted policy is the refit value. -/
theorem refit_value_of_bounds {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) {δ b V : ℝ} (hm : ∃ p, RefitAttains P δ b p V)
    (hf : ∀ p T, RefitAttains P δ b p T → V ≤ T) : refitRisk P δ b = V := by
  have hu := (refitRisk_sandwich P δ b V hm).2
  refine le_antisymm hu ?_
  unfold refitRisk
  refine le_csInf ⟨V, hm⟩ ?_
  intro T hT
  have hT2 : ∃ p, RefitAttains P δ b p T := hT
  obtain ⟨p, hp⟩ := hT2
  exact hf p T hp

/-- Interpolation between the exact-refit pair and the slack endpoint. -/
theorem slack_curve_attains {ε δ t : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (t0 : 0 ≤ t)
    (t1 : t ≤ 1) (hd : t * ε ≤ 320 * δ) :
    ∃ p, RefitAttains (eightClass ε h0 h1) δ (1 / 2) p (157 / 280 - 3 / 280 * t) := by
  have m := refit_mix (eightClass ε h0 h1) t0 t1 (exact_refit_attains h0 h1)
    (slack_endpoint_attains h0 h1)
  have e : (1 - t) * (157 / 280) + t * (11 / 20) = 157 / 280 - 3 / 280 * t := by
    linarith
  rw [e] at m
  exact ⟨_, refit_slack_mono (by linarith) m⟩

/-- Matching lower bound for every refitted half-budget policy. -/
theorem slack_curve_floor {ε δ t T : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hpos : 0 < ε)
    (ht : 320 * δ ≤ t * ε) {p}
    (h : RefitAttains (eightClass ε h0 h1) δ (1 / 2) p T) :
    157 / 280 - 3 / 280 * t ≤ T := by
  have k := refit_floor h0 h1 h
  by_cases hc : 157 / 280 - 3 / 280 * t ≤ T
  · exact hc
  · have hn := not_le.mp hc
    have hs : 0 < 157 - 3 * t - 280 * T := by linarith
    have hm := mul_pos hpos hs
    linarith

theorem slack_value_below {ε δ t : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hpos : 0 < ε)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : t * ε = 320 * δ) :
    refitRisk (eightClass ε h0 h1) δ (1 / 2) = 157 / 280 - 3 / 280 * t := by
  refine refit_value_of_bounds (eightClass ε h0 h1) ?_ ?_
  · exact slack_curve_attains h0 h1 t0 t1 (le_of_eq ht)
  · intro p T h
    exact slack_curve_floor h0 h1 hpos (le_of_eq ht.symm) h

/-- Once the slack reaches ε/320 the refit value equals the unrestricted optimum. -/
theorem slack_value_above {ε δ : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hs : ε ≤ 320 * δ) :
    refitRisk (eightClass ε h0 h1) δ (1 / 2) = 11 / 20 := by
  refine refit_value_of_bounds (eightClass ε h0 h1) ?_ ?_
  · exact ⟨_, refit_slack_mono (by linarith) (slack_endpoint_attains h0 h1)⟩
  · intro p T h
    exact half_budget_floor h0 h1 h.1

theorem slack_weight_range {ε δ t : ℝ} (hpos : 0 < ε) (hd : 0 ≤ δ) (hs : 320 * δ ≤ ε)
    (ht : t * ε = 320 * δ) : 0 ≤ t ∧ t ≤ 1 := by
  refine ⟨?_, ?_⟩
  · by_cases hc : 0 ≤ t
    · exact hc
    · have hn := not_le.mp hc
      have hq : 0 < 0 - t := by linarith
      have hm := mul_pos hpos hq
      linarith
  · by_cases hc : t ≤ 1
    · exact hc
    · have hn := not_le.mp hc
      have hq : 0 < t - 1 := by linarith
      have hm := mul_pos hpos hq
      linarith

/-- Exact slack curve: for every positive noise level and every nonnegative slack the
half-budget refit gap is (3/280) max(0, 1 - 320 δ / ε). -/
theorem slack_curve_value {ε δ : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hpos : 0 < ε)
    (hd : 0 ≤ δ) :
    refitRisk (eightClass ε h0 h1) δ (1 / 2) - optRisk (eightClass ε h0 h1) (1 / 2) =
      3 / 280 * max (0 : ℝ) (1 - 320 * δ / ε) := by
  have hne : ε ≠ 0 := ne_of_gt hpos
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 320 * δ / ε := ⟨_, rfl⟩
  have hm : t * ε = 320 * δ := by
    rw [ht]
    first
      | exact div_mul_cancel₀ (320 * δ) hne
      | rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
      | simp [hne]
  rw [← ht, half_review_value h0 h1]
  by_cases hs : 320 * δ ≤ ε
  · have hr := slack_weight_range hpos hd hs hm
    have hr2 := hr.2
    have hv := slack_value_below h0 h1 hpos hr.1 hr.2 hm
    have hmax : max (0 : ℝ) (1 - t) = 1 - t := max_eq_right (by linarith)
    rw [hv, hmax]
    linarith
  · have hl := not_le.mp hs
    have hv := slack_value_above h0 h1 (le_of_lt hl)
    have hone : 1 ≤ t := by
      by_cases hc : 1 ≤ t
      · exact hc
      · have hn := not_le.mp hc
        have hq : 0 < 1 - t := by linarith
        have hk := mul_pos hpos hq
        linarith
    have hmax : max (0 : ℝ) (1 - t) = 0 := max_eq_left (by linarith)
    rw [hv, hmax]
    norm_num

/-! ## Part 13. The free baseline behind the mean ceiling (Section 3) -/

/-- Loss of the free decision o on class y. -/
noncomputable def outMiss (y o : Prod Bool (Prod Bool Bool)) : ℝ := miss o y

theorem eight_freeErr {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (r : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool) → ℝ)
    (y : Prod Bool (Prod Bool Bool)) :
    freeErr (eightClass ε h0 h1) r y = ∑ m, obsLaw y m * avgL r m (outMiss y) := by
  unfold freeErr expectCost
  refine Finset.sum_congr rfl (fun m _ => ?_)
  unfold avgL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  have s : freeLoss (eightClass ε h0 h1) y m o =
      obsLaw y m * ((1 - 2 * noiseHalf ε y) * miss o y +
        noiseHalf ε y * miss o y + noiseHalf ε y * miss o y) :=
    eight_law_sum h0 h1 y m (fun _ => miss o y)
  have e : freeLoss (eightClass ε h0 h1) y m o = obsLaw y m * miss o y := by
    linarith
  rw [e]
  exact mul_left_comm _ _ _

theorem free_err_A {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (r : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool) → ℝ)
    (g k : Bool) :
    freeErr (eightClass ε h0 h1) r ⟨true, g, k⟩ =
      79 / 80 * avgL r none (outMiss ⟨true, g, k⟩) +
        1 / 80 * avgL r (some (Sum.inl g)) (outMiss ⟨true, g, k⟩) := by
  have e := eight_freeErr h0 h1 r ⟨true, g, k⟩
  have x := expand_A g k (fun m => avgL r m (outMiss ⟨true, g, k⟩))
  exact e.trans x

theorem free_err_B {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (r : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool) → ℝ)
    (g k : Bool) :
    freeErr (eightClass ε h0 h1) r ⟨false, g, k⟩ =
      14 / 80 * avgL r (some (Sum.inl g)) (outMiss ⟨false, g, k⟩) + 22 / 80 *
        (avgL r (some (Sum.inr ⟨true, true⟩)) (outMiss ⟨false, g, k⟩) +
          avgL r (some (Sum.inr ⟨true, false⟩)) (outMiss ⟨false, g, k⟩) +
          avgL r (some (Sum.inr ⟨false, true⟩)) (outMiss ⟨false, g, k⟩) +
          avgL r (some (Sum.inr ⟨false, false⟩)) (outMiss ⟨false, g, k⟩) -
          avgL r (some (Sum.inr ⟨g, k⟩)) (outMiss ⟨false, g, k⟩)) := by
  have e := eight_freeErr h0 h1 r ⟨false, g, k⟩
  have x := expand_B g k (fun m => avgL r m (outMiss ⟨false, g, k⟩))
  exact e.trans x

/-- Mean error of a free rule, grouped by observation, in units of 1/640. -/
theorem free_mean {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (r : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool) → ℝ) :
    640 * wmean (eightClass ε h0 h1) (freeErr (eightClass ε h0 h1) r) =
      79 * (avgL r none (outMiss ⟨true, true, true⟩) +
        avgL r none (outMiss ⟨true, true, false⟩) +
        avgL r none (outMiss ⟨true, false, true⟩) +
        avgL r none (outMiss ⟨true, false, false⟩)) +
      (avgL r (some (Sum.inl true)) (outMiss ⟨true, true, true⟩) +
        avgL r (some (Sum.inl true)) (outMiss ⟨true, true, false⟩)) +
      14 * (avgL r (some (Sum.inl true)) (outMiss ⟨false, true, true⟩) +
        avgL r (some (Sum.inl true)) (outMiss ⟨false, true, false⟩)) +
      (avgL r (some (Sum.inl false)) (outMiss ⟨true, false, true⟩) +
        avgL r (some (Sum.inl false)) (outMiss ⟨true, false, false⟩)) +
      14 * (avgL r (some (Sum.inl false)) (outMiss ⟨false, false, true⟩) +
        avgL r (some (Sum.inl false)) (outMiss ⟨false, false, false⟩)) +
      22 * (avgL r (some (Sum.inr ⟨true, true⟩)) (outMiss ⟨false, true, false⟩) +
        avgL r (some (Sum.inr ⟨true, true⟩)) (outMiss ⟨false, false, true⟩) +
        avgL r (some (Sum.inr ⟨true, true⟩)) (outMiss ⟨false, false, false⟩)) +
      22 * (avgL r (some (Sum.inr ⟨true, false⟩)) (outMiss ⟨false, true, true⟩) +
        avgL r (some (Sum.inr ⟨true, false⟩)) (outMiss ⟨false, false, true⟩) +
        avgL r (some (Sum.inr ⟨true, false⟩)) (outMiss ⟨false, false, false⟩)) +
      22 * (avgL r (some (Sum.inr ⟨false, true⟩)) (outMiss ⟨false, true, true⟩) +
        avgL r (some (Sum.inr ⟨false, true⟩)) (outMiss ⟨false, true, false⟩) +
        avgL r (some (Sum.inr ⟨false, true⟩)) (outMiss ⟨false, false, false⟩)) +
      22 * (avgL r (some (Sum.inr ⟨false, false⟩)) (outMiss ⟨false, true, true⟩) +
        avgL r (some (Sum.inr ⟨false, false⟩)) (outMiss ⟨false, true, false⟩) +
        avgL r (some (Sum.inr ⟨false, false⟩)) (outMiss ⟨false, false, true⟩)) := by
  have hw : wmean (eightClass ε h0 h1) (freeErr (eightClass ε h0 h1) r) =
      ∑ y, (1 / 8 : ℝ) * freeErr (eightClass ε h0 h1) r y := by
    unfold wmean
    refine Finset.sum_congr rfl (fun y _ => ?_)
    first
      | rfl
      | simp [eightClass]
  rw [sum_labels] at hw
  have a1 := free_err_A h0 h1 r true true
  have a2 := free_err_A h0 h1 r true false
  have a3 := free_err_A h0 h1 r false true
  have a4 := free_err_A h0 h1 r false false
  have b1 := free_err_B h0 h1 r true true
  have b2 := free_err_B h0 h1 r true false
  have b3 := free_err_B h0 h1 r false true
  have b4 := free_err_B h0 h1 r false false
  linarith

theorem avg_miss_two
    {r : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool) → ℝ}
    (hr : IsLottery r) (m : Option (Sum Bool (Prod Bool Bool)))
    (a b : Prod Bool (Prod Bool Bool)) (h : a ≠ b) :
    1 ≤ avgL r m (outMiss a) + avgL r m (outMiss b) := by
  have k := avg_six hr m 1 1 1 0 0 0 0 (outMiss a) (outMiss b) (outMiss a) (outMiss a)
    (outMiss a) (outMiss a) (fun o => by
      have e := miss_two o h
      unfold outMiss
      linarith)
  linarith

theorem avg_miss_three
    {r : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool) → ℝ}
    (hr : IsLottery r) (m : Option (Sum Bool (Prod Bool Bool)))
    (a b c : Prod Bool (Prod Bool Bool)) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    2 ≤ avgL r m (outMiss a) + avgL r m (outMiss b) + avgL r m (outMiss c) := by
  have k := avg_six hr m 2 1 1 1 0 0 0 (outMiss a) (outMiss b) (outMiss c) (outMiss a)
    (outMiss a) (outMiss a) (fun o => by
      have e := miss_three o h
      unfold outMiss
      linarith)
  linarith

theorem avg_miss_four
    {r : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool) → ℝ}
    (hr : IsLottery r) (m : Option (Sum Bool (Prod Bool Bool)))
    (a b c d : Prod Bool (Prod Bool Bool))
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    3 ≤ avgL r m (outMiss a) + avgL r m (outMiss b) + avgL r m (outMiss c) +
      avgL r m (outMiss d) := by
  have k := avg_six hr m 3 1 1 1 1 0 0 (outMiss a) (outMiss b) (outMiss c) (outMiss d)
    (outMiss a) (outMiss a) (fun o => by
      have e := miss_four o h
      unfold outMiss
      linarith)
  linarith

/-- No free rule has mean error below 445/640, that is mean accuracy above 195/640. -/
theorem free_floor {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {r : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool) → ℝ}
    (hr : IsLottery r) :
    445 / 640 ≤ wmean (eightClass ε h0 h1) (freeErr (eightClass ε h0 h1) r) := by
  have w := free_mean h0 h1 r
  have b0 := avg_miss_four hr none ⟨true, true, true⟩ ⟨true, true, false⟩
    ⟨true, false, true⟩ ⟨true, false, false⟩ (by decide)
  have b1 := avg_miss_four hr (some (Sum.inl true)) ⟨true, true, true⟩ ⟨true, true, false⟩
    ⟨false, true, true⟩ ⟨false, true, false⟩ (by decide)
  have b2 := avg_miss_two hr (some (Sum.inl true)) ⟨false, true, true⟩
    ⟨false, true, false⟩ (by decide)
  have b3 := avg_miss_four hr (some (Sum.inl false)) ⟨true, false, true⟩
    ⟨true, false, false⟩ ⟨false, false, true⟩ ⟨false, false, false⟩ (by decide)
  have b4 := avg_miss_two hr (some (Sum.inl false)) ⟨false, false, true⟩
    ⟨false, false, false⟩ (by decide)
  have c1 := avg_miss_three hr (some (Sum.inr ⟨true, true⟩)) ⟨false, true, false⟩
    ⟨false, false, true⟩ ⟨false, false, false⟩ (by decide)
  have c2 := avg_miss_three hr (some (Sum.inr ⟨true, false⟩)) ⟨false, true, true⟩
    ⟨false, false, true⟩ ⟨false, false, false⟩ (by decide)
  have c3 := avg_miss_three hr (some (Sum.inr ⟨false, true⟩)) ⟨false, true, true⟩
    ⟨false, true, false⟩ ⟨false, false, false⟩ (by decide)
  have c4 := avg_miss_three hr (some (Sum.inr ⟨false, false⟩)) ⟨false, true, true⟩
    ⟨false, true, false⟩ ⟨false, false, true⟩ (by decide)
  linarith

/-- A free rule attaining the best mean accuracy. -/
def freeRule : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool)
  | none => ⟨true, true, true⟩
  | some (Sum.inl g) => ⟨false, g, true⟩
  | some (Sum.inr j) => ⟨false, (!j.1), true⟩

noncomputable def freeLaw (m : Option (Sum Bool (Prod Bool Bool)))
    (o : Prod Bool (Prod Bool Bool)) : ℝ :=
  if o = freeRule m then 1 else 0

theorem freeLaw_avg (m : Option (Sum Bool (Prod Bool Bool)))
    (c : Prod Bool (Prod Bool Bool) → ℝ) : avgL freeLaw m c = c (freeRule m) := by
  have h : avgL freeLaw m c = 1 * c (freeRule m) := sum_ite_mul (freeRule m) 1 c
  rw [one_mul] at h
  exact h

theorem freeLaw_lottery : IsLottery freeLaw := by
  refine ⟨fun m o => ?_, fun m => ?_⟩
  · unfold freeLaw
    exact ite_nonneg_real (by norm_num) (by norm_num)
  · have h := sum_ite_mul (freeRule m) (1 : ℝ) (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    exact h

theorem freeLaw_mean {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    wmean (eightClass ε h0 h1) (freeErr (eightClass ε h0 h1) freeLaw) = 445 / 640 := by
  have w := free_mean h0 h1 freeLaw
  have lo := free_floor h0 h1 freeLaw_lottery
  have le : ∀ m y, avgL freeLaw m (outMiss y) ≤ 1 := fun m y =>
    (avg_range freeLaw_lottery m (outMiss y)
      (fun o => ⟨miss_nonneg o y, miss_le_one o y⟩)).2
  have hz : ∀ m, avgL freeLaw m (outMiss (freeRule m)) = 0 := by
    intro m
    have e : miss (freeRule m) (freeRule m) = 0 := miss_eq_zero rfl
    exact (freeLaw_avg m (outMiss (freeRule m))).trans e
  have z0 : avgL freeLaw none (outMiss ⟨true, true, true⟩) = 0 := hz none
  have z1 : avgL freeLaw (some (Sum.inl true)) (outMiss ⟨false, true, true⟩) = 0 :=
    hz (some (Sum.inl true))
  have z2 : avgL freeLaw (some (Sum.inl false)) (outMiss ⟨false, false, true⟩) = 0 :=
    hz (some (Sum.inl false))
  have z3 : avgL freeLaw (some (Sum.inr ⟨true, true⟩)) (outMiss ⟨false, false, true⟩) = 0 :=
    hz (some (Sum.inr ⟨true, true⟩))
  have z4 : avgL freeLaw (some (Sum.inr ⟨true, false⟩)) (outMiss ⟨false, false, true⟩) = 0 :=
    hz (some (Sum.inr ⟨true, false⟩))
  have z5 : avgL freeLaw (some (Sum.inr ⟨false, true⟩)) (outMiss ⟨false, true, true⟩) = 0 :=
    hz (some (Sum.inr ⟨false, true⟩))
  have z6 : avgL freeLaw (some (Sum.inr ⟨false, false⟩)) (outMiss ⟨false, true, true⟩) = 0 :=
    hz (some (Sum.inr ⟨false, false⟩))
  have u1 := le none ⟨true, true, false⟩
  have u2 := le none ⟨true, false, true⟩
  have u3 := le none ⟨true, false, false⟩
  have u4 := le (some (Sum.inl true)) ⟨true, true, true⟩
  have u5 := le (some (Sum.inl true)) ⟨true, true, false⟩
  have u6 := le (some (Sum.inl true)) ⟨false, true, false⟩
  have u7 := le (some (Sum.inl false)) ⟨true, false, true⟩
  have u8 := le (some (Sum.inl false)) ⟨true, false, false⟩
  have u9 := le (some (Sum.inl false)) ⟨false, false, false⟩
  have v1 := le (some (Sum.inr ⟨true, true⟩)) ⟨false, true, false⟩
  have v2 := le (some (Sum.inr ⟨true, true⟩)) ⟨false, false, false⟩
  have v3 := le (some (Sum.inr ⟨true, false⟩)) ⟨false, true, true⟩
  have v4 := le (some (Sum.inr ⟨true, false⟩)) ⟨false, false, false⟩
  have v5 := le (some (Sum.inr ⟨false, true⟩)) ⟨false, true, false⟩
  have v6 := le (some (Sum.inr ⟨false, true⟩)) ⟨false, false, false⟩
  have v7 := le (some (Sum.inr ⟨false, false⟩)) ⟨false, true, false⟩
  have v8 := le (some (Sum.inr ⟨false, false⟩)) ⟨false, false, true⟩
  refine le_antisymm ?_ lo
  linarith

/-- The ceiling of the instance is the least free mean error plus one percentage point. -/
theorem free_baseline {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (∃ r : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool) → ℝ,
      IsLottery r ∧
        wmean (eightClass ε h0 h1) (freeErr (eightClass ε h0 h1) r) = 445 / 640) ∧
    (∀ r : Option (Sum Bool (Prod Bool Bool)) → Prod Bool (Prod Bool Bool) → ℝ,
      IsLottery r →
        445 / 640 ≤ wmean (eightClass ε h0 h1) (freeErr (eightClass ε h0 h1) r)) ∧
    (eightClass ε h0 h1).ceiling = 445 / 640 + 1 / 100 := by
  refine ⟨⟨freeLaw, freeLaw_lottery, freeLaw_mean h0 h1⟩, ?_, ?_⟩
  · intro r hr
    exact free_floor h0 h1 hr
  · first
      | rfl
      | simp [eightClass]

/-! ## Part 14. Summary theorem -/

/-- The noisy refit transition. First, exact refitting is sufficient for every feasible
noiseless instance. Second, on the eight-class instance with classwise response error at
most ε the half-budget gap is (3/280) max(0, 1 - 320 δ / ε), although half review is
strictly worse than full review. Third, slack covering the noise bounds the gap by ε when
both optimizers have mean margin ε. Fourth, a strictly feasible free rule gives the
repaired bound under the unchanged mean ceiling. -/
theorem noisy_refit_transition :
    (∀ (α M : Type) [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M) (b : ℝ),
      b ≤ 1 → (∀ y m h, h ≠ y → P.law y m h = 0) → (∃ p, ∃ T, Attains P b p T) →
      refitRisk P 0 b = optRisk P b) ∧
    (∀ (ε δ : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1), 0 < ε → 0 ≤ δ →
      (∀ y, noiseRate (eightClass ε h0 h1) y ≤ ε) ∧
      optRisk (eightClass ε h0 h1) 1 = 79 / 160 ∧
      optRisk (eightClass ε h0 h1) (1 / 2) = 11 / 20 ∧
      refitRisk (eightClass ε h0 h1) δ (1 / 2) - optRisk (eightClass ε h0 h1) (1 / 2) =
        3 / 280 * max (0 : ℝ) (1 - 320 * δ / ε)) ∧
    (∀ (α M : Type) [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M)
      (b δ ε : ℝ), ε ≤ δ → (∀ y, noiseRate P y ≤ ε) →
      (∃ p, Attains P 1 p (optRisk P 1) ∧ wmean P (classErr P p) ≤ P.ceiling - ε) →
      (∃ q, Attains P b q (optRisk P b) ∧ wmean P (classErr P q) ≤ P.ceiling - ε) →
      0 ≤ refitRisk P δ b - optRisk P b ∧ refitRisk P δ b - optRisk P b ≤ ε) ∧
    (∀ (α M : Type) [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M)
      (b δ ε μ T0 : ℝ) (r : M → α → ℝ), 0 ≤ b → 0 ≤ ε → 0 < μ →
      (∀ y, noiseRate P y ≤ ε) → IsLottery r →
      wmean P (freeErr P r) ≤ P.ceiling - μ → (∀ y, freeErr P r y ≤ T0) → T0 ≤ 1 →
      repairCost ε μ T0 (optRisk P 1) ≤ δ →
      0 ≤ refitRisk P δ b - optRisk P b ∧
        refitRisk P δ b - optRisk P b ≤ repairCost ε μ T0 (optRisk P b) ∧
        repairCost ε μ T0 (optRisk P b) ≤ ε * (1 + 1 / μ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α M _ _ _ P b hb hc hf
    exact (noiseless_refit_value P b hb hc hf).2
  · intro ε δ h0 h1 hpos hd
    refine ⟨?_, full_review_value h0 h1, half_review_value h0 h1,
      slack_curve_value h0 h1 hpos hd⟩
    intro y
    have hb := noiseHalf_le h0 y
    rw [eight_noiseRate]
    exact hb
  · intro α M _ _ _ P b δ ε hd hn hp hq
    obtain ⟨p, hp1, hp2⟩ := hp
    obtain ⟨q, hq1, hq2⟩ := hq
    exact (refit_continuity_margin P b δ ε hd hn p q hp1 hq1 hp2 hq2).2
  · intro α M _ _ _ P b δ ε μ T0 r hb he hm hn hr hg hw ht hd
    exact refit_continuity_safeguard P b δ ε μ T0 hb he hm hn r hr hg hw ht hd

end NoisyRefit

namespace NoisyRefit

/-! ## Part 15. Always-purchasing policies and the budget-one optimum -/

/-- Always-purchasing version of a plan. A skipped purchase becomes a purchased question
whose answer the decoder ignores. -/
def toFull {α : Type} (i : Prod Bool (Prod (α → Bool) (Bool → α))) :
    Prod (α → Bool) (Bool → α) :=
  Prod.mk i.2.1 (fun s => i.2.2 (i.1 && s))

theorem toFull_act {α : Type} (i : Prod Bool (Prod (α → Bool) (Bool → α))) (h : α) :
    planAct (Prod.mk true (toFull i)) h = planAct i h := rfl

theorem toFull_loss {α M : Type} [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M)
    (y : α) (m : M) (i : Prod Bool (Prod (α → Bool) (Bool → α))) :
    planLoss P y m (Prod.mk true (toFull i)) = planLoss P y m i := by
  unfold planLoss
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [toFull_act i h]

theorem toFull_err {α M : Type} [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M)
    (p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ) (y : α) :
    fullErr P (pushLaw p toFull) y = classErr P p y := by
  have e : fullErr P (pushLaw p toFull) y =
      expectCost p (fun m i => planLoss P y m (Prod.mk true (toFull i))) :=
    expect_push p toFull (fun m d => planLoss P y m (Prod.mk true d))
  have g : (fun (m : M) (i : Prod Bool (Prod (α → Bool) (Bool → α))) =>
      planLoss P y m (Prod.mk true (toFull i))) = planLoss P y :=
    funext (fun m => funext (fun i => toFull_loss P y m i))
  exact e.trans (congrArg (expectCost p) g)

theorem expect_zero {M K : Type} [Fintype M] [Fintype K] (p : M → K → ℝ) :
    expectCost p (fun _ _ => (0 : ℝ)) = 0 := by
  simp [expectCost]

theorem obsMass_nonneg {α M : Type} [Fintype α] [Fintype M] (P : Problem α M) (m : M) :
    0 ≤ obsMass P m := by
  unfold obsMass
  exact Finset.sum_nonneg (fun y _ => mul_nonneg (P.prior_pos y).le
    (Finset.sum_nonneg (fun h _ => P.law_nonneg y m h)))

theorem obsMass_sum {α M : Type} [Fintype α] [Fintype M] (P : Problem α M) :
    ∑ m, obsMass P m = 1 := by
  have e : ∑ m, obsMass P m = ∑ y, P.classPrior y * (∑ m, ∑ h, P.law y m h) := by
    unfold obsMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
  have g : ∀ y, P.classPrior y * (∑ m, ∑ h, P.law y m h) = P.classPrior y := by
    intro y
    rw [P.law_sum y, mul_one]
  have k : ∑ y, P.classPrior y * (∑ m, ∑ h, P.law y m h) = ∑ y, P.classPrior y :=
    Finset.sum_congr rfl (fun y _ => g y)
  rw [e, k]
  exact P.prior_sum

theorem buyRate_le_one {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) {p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ}
    (hp : IsLottery p) : buyRate P p ≤ 1 := by
  have e : expectCost p (fun m _ => (0 : ℝ) + obsMass P m) =
      expectCost p (fun _ _ => (0 : ℝ)) + ∑ m, obsMass P m :=
    expect_add_const p hp (fun _ _ => (0 : ℝ)) (obsMass P)
  have z := expect_zero p
  have h1 : buyRate P p ≤ expectCost p (fun m _ => (0 : ℝ) + obsMass P m) := by
    unfold buyRate
    refine expect_mono hp.1 ?_
    intro m i
    show obsMass P m * paid i ≤ 0 + obsMass P m
    have k0 := mul_le_mul_of_nonneg_left (paid_range i).2 (obsMass_nonneg P m)
    linarith
  have s := obsMass_sum P
  linarith

/-- At budget one the option to skip purchases is irrelevant: a level is feasible iff an
always-purchasing policy reaches it under the same mean ceiling. -/
theorem full_review_equivalence {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (T : ℝ) :
    Iff (∃ p, Attains P 1 p T)
      (∃ u : M → Prod (α → Bool) (Bool → α) → ℝ,
        IsLottery u ∧ wmean P (fullErr P u) ≤ P.ceiling ∧ ∀ y, fullErr P u y ≤ T) := by
  constructor
  · intro h
    obtain ⟨p, hp, _, hm, hy⟩ := h
    have e : fullErr P (pushLaw p toFull) = classErr P p := funext (toFull_err P p)
    refine ⟨pushLaw p toFull, pushLaw_lottery hp toFull, ?_, ?_⟩
    · rw [e]
      exact hm
    · intro y
      rw [toFull_err P p y]
      exact hy y
  · intro h
    obtain ⟨u, hu, hm, hy⟩ := h
    have e : classErr P (asPlan u) = fullErr P u := funext (asPlan_err P u)
    refine ⟨asPlan u, asPlan_lottery hu, buyRate_le_one P (asPlan_lottery hu), ?_, ?_⟩
    · rw [e]
      exact hm
    · intro y
      rw [asPlan_err P u y]
      exact hy y

/-- F = C(1) is attained by an always-purchasing policy and is the least worst-class error
of such policies. -/
theorem full_review_optimum {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (hf : ∃ p, ∃ T, Attains P 1 p T) :
    (∃ u : M → Prod (α → Bool) (Bool → α) → ℝ,
      IsLottery u ∧ wmean P (fullErr P u) ≤ P.ceiling ∧
        ∀ y, fullErr P u y ≤ optRisk P 1) ∧
    ∀ (u : M → Prod (α → Bool) (Bool → α) → ℝ) (T : ℝ), IsLottery u →
      wmean P (fullErr P u) ≤ P.ceiling → (∀ y, fullErr P u y ≤ T) → optRisk P 1 ≤ T := by
  have h := optRisk_attained P 1 hf
  refine ⟨(full_review_equivalence P (optRisk P 1)).mp h.1, ?_⟩
  intro u T hu hm hy
  obtain ⟨p, hp⟩ := (full_review_equivalence P T).mpr ⟨u, hu, hm, hy⟩
  exact h.2 p T hp

/-! ## Part 16. Attainment of the refit value on every feasible instance -/

theorem exists_recip {a : ℝ} (h : 0 < a) : ∃ s : ℝ, 0 < s ∧ s * a = 1 := by
  have hne : a ≠ 0 := h.ne'
  have hs : 1 / a * a = 1 := by
    simp [hne]
  exact ⟨1 / a, div_pos zero_lt_one h, hs⟩

theorem expect_scale {M K : Type} [Fintype M] [Fintype K] (p c : M → K → ℝ) (r : ℝ) :
    expectCost p (fun m k => r * c m k) = r * expectCost p c := by
  simp only [expectCost, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact mul_left_comm (p m k) r (c m k)

theorem expect_abs_bound {M K : Type} [Fintype M] [Fintype K] {p : M → K → ℝ}
    (hp : IsLottery p) (c : M → K → ℝ) :
    expectCost p c ≤ ∑ m, ∑ k, abs (c m k) := by
  have h : ∀ m k, p m k * c m k ≤ abs (c m k) := by
    intro m k
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (c m k)) (hp.1 m k)
    have h2 := mul_le_mul_of_nonneg_right (lottery_le_one hp m k) (abs_nonneg (c m k))
    linarith
  unfold expectCost
  exact Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun k _ => h m k))

theorem expect_weighted {M K Y : Type} [Fintype M] [Fintype K] [Fintype Y]
    (p : M → K → ℝ) (a : Y → ℝ) (c : Y → M → K → ℝ) :
    expectCost p (fun m k => ∑ y, a y * c y m k) = ∑ y, a y * expectCost p (c y) := by
  have h : ∑ y, a y * expectCost p (c y) =
      expectCost p (fun m k => ∑ y, a y * c y m k) := by
    simp only [expectCost, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    exact mul_left_comm (a y) (p m k) (c y m k)
  exact h.symm

/-- Case split on an optional index. -/
theorem option_cases {Y : Type} {Q : Option Y → Prop} (h0 : Q none)
    (h1 : ∀ y, Q (some y)) : ∀ y, Q y
  | none => h0
  | some y => h1 y

/-- Rescaled violation of the linear constraint y, with one extra null constraint. -/
noncomputable def gapCost {M K Y : Type} (cost : Y → M → K → ℝ) (d r : Y → ℝ) (e : M → ℝ) :
    Option Y → M → K → ℝ
  | none => fun _ _ => 0
  | some y => fun m k => r y * cost y m k + (0 - r y * d y) * e m

theorem gapCost_none {M K Y : Type} [Fintype M] [Fintype K] (cost : Y → M → K → ℝ)
    (d r : Y → ℝ) (e : M → ℝ) (p : M → K → ℝ) :
    expectCost p (gapCost cost d r e none) = 0 :=
  expect_zero p

theorem gapCost_some {M K Y : Type} [Fintype M] [Fintype K] (cost : Y → M → K → ℝ)
    (d r : Y → ℝ) (e : M → ℝ) (he : ∑ m, e m = 1) {p : M → K → ℝ} (hp : IsLottery p)
    (y : Y) :
    expectCost p (gapCost cost d r e (some y)) = r y * (expectCost p (cost y) - d y) := by
  have s : ∑ m, (0 - r y * d y) * e m = 0 - r y * d y := by
    have s0 : (0 - r y * d y) * (∑ m, e m) = ∑ m, (0 - r y * d y) * e m := by
      rw [Finset.mul_sum]
    rw [he, mul_one] at s0
    exact s0.symm
  have h : expectCost p (gapCost cost d r e (some y)) =
      expectCost p (fun m k => r y * cost y m k) + ∑ m, (0 - r y * d y) * e m :=
    expect_add_const p hp (fun m k => r y * cost y m k) (fun m => (0 - r y * d y) * e m)
  rw [h, s, expect_scale p (cost y) (r y)]
  linarith

/-- A finite system of weak linear inequalities that lotteries satisfy up to every positive
tolerance is satisfied exactly by some lottery. -/
theorem lottery_exact {M K Y : Type} [Fintype M] [Fintype K] [Fintype Y]
    (cost : Y → M → K → ℝ) (d : Y → ℝ) (e : M → ℝ) (he : ∑ m, e m = 1)
    (h : ∀ η : ℝ, 0 < η → ∃ p : M → K → ℝ, IsLottery p ∧
      ∀ y, expectCost p (cost y) ≤ d y + η) :
    ∃ p : M → K → ℝ, IsLottery p ∧ ∀ y, expectCost p (cost y) ≤ d y := by
  have hr : ∀ y, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ p : M → K → ℝ, IsLottery p → r * (expectCost p (cost y) - d y) ≤ 1 := by
    intro y
    have hbound : ∃ B : ℝ, 1 ≤ B ∧
        ∀ p : M → K → ℝ, IsLottery p → expectCost p (cost y) - d y ≤ B := by
      have hS : 0 ≤ ∑ m, ∑ k, abs (cost y m k) :=
        Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun k _ => abs_nonneg _))
      have hd := abs_nonneg (d y)
      have hd2 := neg_abs_le (d y)
      refine ⟨1 + abs (d y) + ∑ m, ∑ k, abs (cost y m k), by linarith, ?_⟩
      intro p hp
      have hp1 := expect_abs_bound hp (cost y)
      linarith
    obtain ⟨B, hB1, hBE⟩ := hbound
    have hB : 0 < B := by linarith
    obtain ⟨s, s0, sB⟩ := exists_recip hB
    refine ⟨s, s0, ?_, ?_⟩
    · have k1 := mul_le_mul_of_nonneg_left hB1 s0.le
      linarith
    · intro p hp
      have k1 := mul_le_mul_of_nonneg_left (hBE p hp) s0.le
      linarith
  have hrf : ∃ r : Y → ℝ, ∀ y, 0 < r y ∧ r y ≤ 1 ∧
      ∀ p : M → K → ℝ, IsLottery p → r y * (expectCost p (cost y) - d y) ≤ 1 :=
    ⟨fun y => Classical.choose (hr y), fun y => Classical.choose_spec (hr y)⟩
  obtain ⟨r, hr2⟩ := hrf
  have r0 : ∀ y, 0 < r y := fun y => (hr2 y).1
  have r1 : ∀ y, r y ≤ 1 := fun y => (hr2 y).2.1
  have rb : ∀ y, ∀ p : M → K → ℝ, IsLottery p →
      r y * (expectCost p (cost y) - d y) ≤ 1 := fun y => (hr2 y).2.2
  have zs : ∀ p : M → K → ℝ,
      ∑ y : Option Y, (0 : ℝ) * expectCost p (gapCost cost d r e y) = 0 := by
    intro p
    simp
  have mk : ∀ (p : M → K → ℝ) (T : ℝ), IsLottery p → 0 ≤ T →
      (∀ y, r y * (expectCost p (cost y) - d y) ≤ T) →
      LevelSet (gapCost cost d r e) (fun _ _ => (0 : ℝ)) (fun _ => (0 : ℝ)) 0 0 p T := by
    intro p T hp hT hy
    refine ⟨hp, le_of_eq (expect_zero p), le_of_eq (zs p), option_cases ?_ ?_⟩
    · show expectCost p (gapCost cost d r e none) ≤ T
      rw [gapCost_none]
      exact hT
    · intro y
      show expectCost p (gapCost cost d r e (some y)) ≤ T
      rw [gapCost_some cost d r e he hp y]
      exact hy y
  have ap : ∀ η : ℝ, 0 < η → ∃ p : M → K → ℝ,
      LevelSet (gapCost cost d r e) (fun _ _ => (0 : ℝ)) (fun _ => (0 : ℝ)) 0 0 p η := by
    intro η hη
    obtain ⟨p, hp, hy⟩ := h η hη
    refine ⟨p, mk p η hp hη.le ?_⟩
    intro y
    have k1 : expectCost p (cost y) - d y ≤ η := by
      have k0 := hy y
      linarith
    have k2 := mul_le_mul_of_nonneg_left k1 (r0 y).le
    have k3 := mul_le_mul_of_nonneg_right (r1 y) hη.le
    linarith
  obtain ⟨p, T, hL, hmin⟩ := lottery_min (gapCost cost d r e) (fun _ _ => (0 : ℝ))
    (fun _ => (0 : ℝ)) 0 0
    (by
      intro p T hL
      have k1 : expectCost p (gapCost cost d r e none) ≤ T := hL.2.2.2 none
      rw [gapCost_none] at k1
      exact k1)
    (by
      intro p T hL
      exact mk p 1 hL.1 (by norm_num) (fun y => rb y p hL.1))
    (by
      obtain ⟨p, hp⟩ := ap 1 (by norm_num)
      exact ⟨p, 1, hp⟩)
  have hT : T ≤ 0 := by
    refine not_lt.mp (fun (hpos : 0 < T) => ?_)
    obtain ⟨q, hq⟩ := ap (T / 2) (by linarith)
    have k1 := hmin q (T / 2) hq
    linarith
  refine ⟨p, hL.1, ?_⟩
  intro y
  have k1 : expectCost p (gapCost cost d r e (some y)) ≤ T := hL.2.2.2 (some y)
  rw [gapCost_some cost d r e he hL.1 y] at k1
  refine not_lt.mp (fun (hc : d y < expectCost p (cost y)) => ?_)
  have hpos : 0 < expectCost p (cost y) - d y := by
    linarith
  have k2 := mul_pos (r0 y) hpos
  linarith

theorem wmean_expect {α M X : Type} [Fintype α] [Fintype M] [Fintype X] (P : Problem α M)
    (w : M → X → ℝ) (c : α → M → X → ℝ) {e : α → ℝ}
    (h : ∀ y, e y = expectCost w (c y)) :
    wmean P e = expectCost w (fun m x => ∑ y, P.cls y * c y m x) := by
  rw [expect_weighted w P.cls c]
  unfold wmean
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [h y]

/-- A cost concentrated at one observation. -/
theorem expect_at {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] (w : M → K → ℝ)
    (n : M) (c : K → ℝ) :
    expectCost w (fun m k => (if m = n then (1 : ℝ) else 0) * c k) = avgL w n c := by
  have h : ∑ m, (if m = n then (1 : ℝ) else 0) * avgL w m c = 1 * avgL w n c :=
    sum_ite_mul n (1 : ℝ) (fun m => avgL w m c)
  have e : expectCost w (fun m k => (if m = n then (1 : ℝ) else 0) * c k) =
      ∑ m, (if m = n then (1 : ℝ) else 0) * avgL w m c := by
    simp only [expectCost, avgL, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact mul_left_comm _ _ _
  rw [e, h, one_mul]

theorem avg_sub {M K : Type} [Fintype K] (w : M → K → ℝ) (m : M) (c d : K → ℝ) :
    avgL w m (fun k => c k - d k) = avgL w m c - avgL w m d := by
  simp only [avgL, mul_sub, Finset.sum_sub_distrib]

/-- Linear costs describing a refitted pair on a joint law of a scarce plan and a
full-review pair: budget, the two mean errors, the class errors and thinning. -/
noncomputable def pairCost {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    [DecidableEq M] (P : Problem α M) :
    Sum (Option Bool) (Sum (Prod Bool α) (Prod M (α → Bool))) → M →
      Prod (Prod Bool (Prod (α → Bool) (Bool → α))) (Prod (α → Bool) (Bool → α)) → ℝ
  | Sum.inl none => fun m x => obsMass P m * (if x.1.1 = true then (1 : ℝ) else 0)
  | Sum.inl (some true) => fun m x => ∑ y, P.cls y * planLoss P y m x.1
  | Sum.inl (some false) => fun m x => ∑ y, P.cls y * planLoss P y m (Prod.mk true x.2)
  | Sum.inr (Sum.inl ⟨true, y⟩) => fun m x => planLoss P y m x.1
  | Sum.inr (Sum.inl ⟨false, y⟩) => fun m x => planLoss P y m (Prod.mk true x.2)
  | Sum.inr (Sum.inr ⟨n, f⟩) => fun m x => (if m = n then (1 : ℝ) else 0) *
      (askInd f x.1 - askInd f (Prod.mk true x.2))

/-- Right-hand sides of the constraints, at scarce error level V. -/
noncomputable def pairLevel {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (δ b V : ℝ) :
    Sum (Option Bool) (Sum (Prod Bool α) (Prod M (α → Bool))) → ℝ
  | Sum.inl none => b
  | Sum.inl (some _) => P.ceiling
  | Sum.inr (Sum.inl ⟨true, _⟩) => V
  | Sum.inr (Sum.inl ⟨false, _⟩) => optRisk P 1 + δ
  | Sum.inr (Sum.inr _) => 0

/-- Case split on the index of a constraint. -/
theorem pair_cases {α M : Type}
    {Q : Sum (Option Bool) (Sum (Prod Bool α) (Prod M (α → Bool))) → Prop}
    (h1 : Q (Sum.inl none)) (h2 : Q (Sum.inl (some true)))
    (h3 : Q (Sum.inl (some false)))
    (h4 : ∀ y, Q (Sum.inr (Sum.inl (Prod.mk true y))))
    (h5 : ∀ y, Q (Sum.inr (Sum.inl (Prod.mk false y))))
    (h6 : ∀ n f, Q (Sum.inr (Sum.inr (Prod.mk n f)))) : ∀ i, Q i
  | Sum.inl none => h1
  | Sum.inl (some true) => h2
  | Sum.inl (some false) => h3
  | Sum.inr (Sum.inl ⟨true, y⟩) => h4 y
  | Sum.inr (Sum.inl ⟨false, y⟩) => h5 y
  | Sum.inr (Sum.inr ⟨n, f⟩) => h6 n f

theorem pairLevel_mono {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) {δ b T V η : ℝ} (hη : 0 ≤ η) (h : T ≤ V + η) :
    ∀ i : Sum (Option Bool) (Sum (Prod Bool α) (Prod M (α → Bool))),
      pairLevel P δ b T i ≤ pairLevel P δ b V i + η
  | Sum.inl none => by
    show b ≤ b + η
    linarith
  | Sum.inl (some _) => by
    show P.ceiling ≤ P.ceiling + η
    linarith
  | Sum.inr (Sum.inl ⟨true, _⟩) => by
    show T ≤ V + η
    exact h
  | Sum.inr (Sum.inl ⟨false, _⟩) => by
    show optRisk P 1 + δ ≤ optRisk P 1 + δ + η
    linarith
  | Sum.inr (Sum.inr _) => by
    show (0 : ℝ) ≤ 0 + η
    linarith

theorem joint_ask {α M : Type} [Fintype α] [DecidableEq α] [Fintype M] [DecidableEq M]
    (w : M → Prod (Prod Bool (Prod (α → Bool) (Bool → α)))
      (Prod (α → Bool) (Bool → α)) → ℝ)
    (n : M) (f : α → Bool) :
    expectCost w (fun m x => (if m = n then (1 : ℝ) else 0) *
        (askInd f x.1 - askInd f (Prod.mk true x.2))) =
      avgL w n (fun x => askInd f x.1) - avgL w n (fun x => askInd f (Prod.mk true x.2)) := by
  have h2 : expectCost w (fun m x => (if m = n then (1 : ℝ) else 0) *
        (askInd f x.1 - askInd f (Prod.mk true x.2))) =
      avgL w n (fun x => askInd f x.1 - askInd f (Prod.mk true x.2)) :=
    expect_at w n (fun x => askInd f x.1 - askInd f (Prod.mk true x.2))
  have h3 : avgL w n (fun x => askInd f x.1 - askInd f (Prod.mk true x.2)) =
      avgL w n (fun x => askInd f x.1) - avgL w n (fun x => askInd f (Prod.mk true x.2)) :=
    avg_sub w n (fun x => askInd f x.1) (fun x => askInd f (Prod.mk true x.2))
  exact h2.trans h3

/-- The marginals of a joint law satisfying the constraints form a refitted pair. -/
theorem pair_constraints {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    [DecidableEq M] (P : Problem α M) {δ b V : ℝ}
    {w : M → Prod (Prod Bool (Prod (α → Bool) (Bool → α)))
      (Prod (α → Bool) (Bool → α)) → ℝ}
    (hw : IsLottery w)
    (h : ∀ i, expectCost w (pairCost P i) ≤ pairLevel P δ b V i) :
    RefitAttains P δ b (pushLaw w Prod.fst) V := by
  have c1 : ∀ y, classErr P (pushLaw w Prod.fst) y =
      expectCost w (fun m x => planLoss P y m x.1) :=
    fun y => expect_push w Prod.fst (planLoss P y)
  have c2 : ∀ y, fullErr P (pushLaw w Prod.snd) y =
      expectCost w (fun m x => planLoss P y m (Prod.mk true x.2)) :=
    fun y => expect_push w Prod.snd (fun m d => planLoss P y m (Prod.mk true d))
  have m1 : wmean P (classErr P (pushLaw w Prod.fst)) =
      expectCost w (fun m x => ∑ y, P.cls y * planLoss P y m x.1) :=
    wmean_expect P w (fun y m x => planLoss P y m x.1) c1
  have m2 : wmean P (fullErr P (pushLaw w Prod.snd)) =
      expectCost w (fun m x => ∑ y, P.cls y * planLoss P y m (Prod.mk true x.2)) :=
    wmean_expect P w (fun y m x => planLoss P y m (Prod.mk true x.2)) c2
  have e : buyRate P (pushLaw w Prod.fst) =
      expectCost w (fun m x => obsMass P m * (if x.1.1 = true then (1 : ℝ) else 0)) :=
    expect_push w Prod.fst (fun m i => obsMass P m * (if i.1 = true then (1 : ℝ) else 0))
  have a1 : ∀ (m : M) (f : α → Bool), askMass (pushLaw w Prod.fst) m f =
      avgL w m (fun x => askInd f x.1) := by
    intro m f
    rw [askMass_avg]
    exact pushLaw_sum w Prod.fst m (askInd f)
  have a2 : ∀ (m : M) (f : α → Bool), fullAsk (pushLaw w Prod.snd) m f =
      avgL w m (fun x => askInd f (Prod.mk true x.2)) := by
    intro m f
    rw [fullAsk_avg]
    have e1 : avgL (asPlan (pushLaw w Prod.snd)) m (askInd f) =
        ∑ d, pushLaw w Prod.snd m d * askInd f (Prod.mk true d) :=
      pushLaw_sum (pushLaw w Prod.snd) (Prod.mk true) m (askInd f)
    rw [e1]
    exact pushLaw_sum w Prod.snd m (fun d => askInd f (Prod.mk true d))
  refine ⟨⟨pushLaw_lottery hw Prod.fst, ?_, ?_, ?_⟩, pushLaw w Prod.snd,
    ⟨pushLaw_lottery hw Prod.snd, ?_, ?_⟩, ?_⟩
  · rw [e]
    exact h (Sum.inl none)
  · rw [m1]
    exact h (Sum.inl (some true))
  · intro y
    rw [c1 y]
    exact h (Sum.inr (Sum.inl (Prod.mk true y)))
  · rw [m2]
    exact h (Sum.inl (some false))
  · intro y
    rw [c2 y]
    exact h (Sum.inr (Sum.inl (Prod.mk false y)))
  · intro n f
    have k1 : expectCost w (fun m x => (if m = n then (1 : ℝ) else 0) *
        (askInd f x.1 - askInd f (Prod.mk true x.2))) ≤ 0 :=
      h (Sum.inr (Sum.inr (Prod.mk n f)))
    rw [joint_ask w n f] at k1
    rw [a1 n f, a2 n f]
    linarith

/-- Independent coupling of a refitted policy and its eligible full-review policy. -/
theorem pair_of_refit {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    [DecidableEq M] (P : Problem α M) {δ b T : ℝ}
    {p : M → Prod Bool (Prod (α → Bool) (Bool → α)) → ℝ} (h : RefitAttains P δ b p T) :
    ∃ w : M → Prod (Prod Bool (Prod (α → Bool) (Bool → α)))
      (Prod (α → Bool) (Bool → α)) → ℝ,
      IsLottery w ∧ ∀ i, expectCost w (pairCost P i) ≤ pairLevel P δ b T i := by
  obtain ⟨⟨hp, hb, hm, hy⟩, u, ⟨hu, gm, gy⟩, ht⟩ := h
  have c1 : ∀ y, classErr P p y =
      expectCost (prodLaw p u) (fun m x => planLoss P y m x.1) :=
    fun y => (expect_fst p u hu (planLoss P y)).symm
  have c2 : ∀ y, fullErr P u y =
      expectCost (prodLaw p u) (fun m x => planLoss P y m (Prod.mk true x.2)) :=
    fun y => (expect_snd p u hp (fun m d => planLoss P y m (Prod.mk true d))).symm
  have m1 : wmean P (classErr P p) =
      expectCost (prodLaw p u) (fun m x => ∑ y, P.cls y * planLoss P y m x.1) :=
    wmean_expect P (prodLaw p u) (fun y m x => planLoss P y m x.1) c1
  have m2 : wmean P (fullErr P u) =
      expectCost (prodLaw p u)
        (fun m x => ∑ y, P.cls y * planLoss P y m (Prod.mk true x.2)) :=
    wmean_expect P (prodLaw p u) (fun y m x => planLoss P y m (Prod.mk true x.2)) c2
  have e : buyRate P p = expectCost (prodLaw p u)
      (fun m x => obsMass P m * (if x.1.1 = true then (1 : ℝ) else 0)) :=
    (expect_fst p u hu
      (fun m i => obsMass P m * (if i.1 = true then (1 : ℝ) else 0))).symm
  have a1 : ∀ (m : M) (f : α → Bool),
      avgL (prodLaw p u) m (fun x => askInd f x.1) = askMass p m f := by
    intro m f
    rw [askMass_avg]
    exact prodLaw_fst p u hu m (askInd f)
  have a2 : ∀ (m : M) (f : α → Bool),
      avgL (prodLaw p u) m (fun x => askInd f (Prod.mk true x.2)) = fullAsk u m f := by
    intro m f
    rw [fullAsk_avg]
    have e1 : avgL (asPlan u) m (askInd f) = ∑ d, u m d * askInd f (Prod.mk true d) :=
      pushLaw_sum u (Prod.mk true) m (askInd f)
    rw [e1]
    exact prodLaw_snd p u hp m (fun d => askInd f (Prod.mk true d))
  refine ⟨prodLaw p u, prodLaw_lottery p u hp hu, pair_cases ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact (le_of_eq e.symm).trans hb
  · exact (le_of_eq m1.symm).trans hm
  · exact (le_of_eq m2.symm).trans gm
  · intro y
    exact (le_of_eq (c1 y).symm).trans (hy y)
  · intro y
    exact (le_of_eq (c2 y).symm).trans (gy y)
  · intro n f
    have k1 := joint_ask (prodLaw p u) n f
    rw [a1 n f, a2 n f] at k1
    have k2 := ht n f
    have k3 : expectCost (prodLaw p u) (fun m x => (if m = n then (1 : ℝ) else 0) *
        (askInd f x.1 - askInd f (Prod.mk true x.2))) ≤ 0 := by
      rw [k1]
      linarith
    exact k3

/-- The refit infimum is attained on every instance with a nonempty refit feasible set, for
every slack and budget, and it bounds every refitted policy from below. -/
theorem refit_attained {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) (δ b : ℝ) (hf : ∃ p, ∃ T, RefitAttains P δ b p T) :
    (∃ p, RefitAttains P δ b p (refitRisk P δ b)) ∧
      ∀ p T, RefitAttains P δ b p T → refitRisk P δ b ≤ T := by
  have instM : DecidableEq M := fun a b => Classical.propDecidable (a = b)
  obtain ⟨y0⟩ := problem_nonempty P
  refine ⟨?_, fun p T h => (refitRisk_sandwich P δ b T ⟨p, h⟩).2⟩
  obtain ⟨p0, T0, h0⟩ := hf
  have approx : ∀ η : ℝ, 0 < η →
      ∃ p, ∃ T, RefitAttains P δ b p T ∧ T ≤ refitRisk P δ b + η := by
    intro η hη
    refine Classical.byContradiction (fun hno => ?_)
    have hle : refitRisk P δ b + η ≤
        sInf (setOf (fun T : ℝ => ∃ p, RefitAttains P δ b p T)) := by
      refine le_csInf ?_ ?_
      · have m0 : ∃ p, RefitAttains P δ b p T0 := ⟨p0, h0⟩
        exact ⟨T0, m0⟩
      · intro T hT
        have hT2 : ∃ p, RefitAttains P δ b p T := hT
        obtain ⟨p, hp⟩ := hT2
        exact not_lt.mp (fun (hc : T < refitRisk P δ b + η) => hno ⟨p, T, hp, hc.le⟩)
    have heq : refitRisk P δ b =
        sInf (setOf (fun T : ℝ => ∃ p, RefitAttains P δ b p T)) := rfl
    linarith
  have near : ∀ η : ℝ, 0 < η →
      ∃ w : M → Prod (Prod Bool (Prod (α → Bool) (Bool → α)))
        (Prod (α → Bool) (Bool → α)) → ℝ,
        IsLottery w ∧ ∀ i, expectCost w (pairCost P i) ≤
          pairLevel P δ b (refitRisk P δ b) i + η := by
    intro η hη
    obtain ⟨p, T, hp, hT⟩ := approx η hη
    obtain ⟨w, hw, hi⟩ := pair_of_refit P hp
    exact ⟨w, hw, fun i => (hi i).trans (pairLevel_mono P hη.le hT i)⟩
  obtain ⟨w, hw, hc⟩ := lottery_exact (pairCost P) (pairLevel P δ b (refitRisk P δ b))
    (fun m => ∑ h, P.law y0 m h) (P.law_sum y0) near
  exact ⟨_, pair_constraints P hw hc⟩

/-! ## Part 17. Equalized class errors of all optimizers in the eight-class instance -/

/-- Case split over the eight labels. -/
theorem label_cases {Q : Prod Bool (Prod Bool Bool) → Prop}
    (h1 : Q ⟨true, true, true⟩) (h2 : Q ⟨true, true, false⟩)
    (h3 : Q ⟨true, false, true⟩) (h4 : Q ⟨true, false, false⟩)
    (h5 : Q ⟨false, true, true⟩) (h6 : Q ⟨false, true, false⟩)
    (h7 : Q ⟨false, false, true⟩) (h8 : Q ⟨false, false, false⟩) : ∀ y, Q y
  | ⟨true, true, true⟩ => h1
  | ⟨true, true, false⟩ => h2
  | ⟨true, false, true⟩ => h3
  | ⟨true, false, false⟩ => h4
  | ⟨false, true, true⟩ => h5
  | ⟨false, true, false⟩ => h6
  | ⟨false, false, true⟩ => h7
  | ⟨false, false, false⟩ => h8

/-- Case split over pair and position. -/
theorem bool_pair_cases {Q : Bool → Bool → Prop} (h1 : Q true true) (h2 : Q true false)
    (h3 : Q false true) (h4 : Q false false) : ∀ g k, Q g k
  | true, true => h1
  | true, false => h2
  | false, true => h3
  | false, false => h4

/-- Four numbers bounded by T whose sum is at least 4 T are all at least T. -/
theorem tight_four {T a1 a2 a3 a4 : ℝ} (h : 4 * T ≤ a1 + a2 + a3 + a4)
    (b1 : a1 ≤ T) (b2 : a2 ≤ T) (b3 : a3 ≤ T) (b4 : a4 ≤ T) :
    T ≤ a1 ∧ T ≤ a2 ∧ T ≤ a3 ∧ T ≤ a4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

/-- Weighted version for the dual weights 160 and 120 of the eight classes. -/
theorem tight_eight {T a1 a2 a3 a4 a5 a6 a7 a8 : ℝ}
    (h : 1120 * T ≤ 160 * (a1 + a2 + a3 + a4) + 120 * (a5 + a6 + a7 + a8))
    (b1 : a1 ≤ T) (b2 : a2 ≤ T) (b3 : a3 ≤ T) (b4 : a4 ≤ T)
    (b5 : a5 ≤ T) (b6 : a6 ≤ T) (b7 : a7 ≤ T) (b8 : a8 ≤ T) :
    (T ≤ a1 ∧ T ≤ a2 ∧ T ≤ a3 ∧ T ≤ a4) ∧ T ≤ a5 ∧ T ≤ a6 ∧ T ≤ a7 ∧ T ≤ a8 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

theorem avg_slots_three {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {p : Option (Sum Bool (Prod Bool Bool)) →
      Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
        (Bool → Prod Bool (Prod Bool Bool))) → ℝ}
    (hp : IsLottery p) (m : Option (Sum Bool (Prod Bool Bool)))
    (a b c : Prod Bool (Prod Bool Bool)) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    2 ≤ avgL p m (qLoss ε a) + avgL p m (qLoss ε b) + avgL p m (qLoss ε c) +
      avgL p m paid := by
  have k := avg_six hp m 2 1 1 1 1 0 0 (qLoss ε a) (qLoss ε b) (qLoss ε c) paid paid paid
    (by
      intro i
      have s := slots_three h0 h1 a b c h i
      linarith)
  linarith

theorem avg_slots_four {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {p : Option (Sum Bool (Prod Bool Bool)) →
      Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
        (Bool → Prod Bool (Prod Bool Bool))) → ℝ}
    (hp : IsLottery p) (m : Option (Sum Bool (Prod Bool Bool)))
    (a b c d : Prod Bool (Prod Bool Bool))
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    3 ≤ avgL p m (qLoss ε a) + avgL p m (qLoss ε b) + avgL p m (qLoss ε c) +
      avgL p m (qLoss ε d) + avgL p m paid := by
  have k := avg_six hp m 3 1 1 1 1 1 0 (qLoss ε a) (qLoss ε b) (qLoss ε c) (qLoss ε d)
    paid paid
    (by
      intro i
      have s := slots_four h0 h1 a b c d h i
      linarith)
  linarith

theorem avg_a_half {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {p : Option (Sum Bool (Prod Bool Bool)) →
      Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
        (Bool → Prod Bool (Prod Bool Bool))) → ℝ}
    (hp : IsLottery p) (m : Option (Sum Bool (Prod Bool Bool))) (g : Bool) :
    50 ≤ 4 * avgL p m (qLoss ε ⟨true, g, true⟩) + 4 * avgL p m (qLoss ε ⟨true, g, false⟩) +
      42 * avgL p m (qLoss ε ⟨false, g, true⟩) + 42 * avgL p m (qLoss ε ⟨false, g, false⟩) +
      30 * avgL p m paid + 12 * avgL p m (sepPaid g) :=
  avg_six hp m 50 4 4 42 42 30 12 (qLoss ε ⟨true, g, true⟩) (qLoss ε ⟨true, g, false⟩)
    (qLoss ε ⟨false, g, true⟩) (qLoss ε ⟨false, g, false⟩) paid (sepPaid g) (a_half h0 h1 g)

theorem avg_a_full {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {p : Option (Sum Bool (Prod Bool Bool)) →
      Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
        (Bool → Prod Bool (Prod Bool Bool))) → ℝ}
    (hp : IsLottery p) (m : Option (Sum Bool (Prod Bool Bool))) (g : Bool) :
    ε / 2 * avgL p m (sepPaid g) ≤
      avgL p m (qLoss ε ⟨true, g, true⟩) + avgL p m (qLoss ε ⟨true, g, false⟩) := by
  have k := avg_six hp m 0 1 1 (0 - ε / 2) 0 0 0 (qLoss ε ⟨true, g, true⟩)
    (qLoss ε ⟨true, g, false⟩) (sepPaid g) paid paid paid
    (by
      intro i
      have s := a_full h0 h1 g i
      linarith)
  linarith

theorem eight_buy_expand {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (p : Option (Sum Bool (Prod Bool Bool)) →
      Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
        (Bool → Prod Bool (Prod Bool Bool))) → ℝ) :
    buyRate (eightClass ε h0 h1) p = 79 / 160 * avgL p none paid +
      3 / 64 * (avgL p (some (Sum.inl true)) paid + avgL p (some (Sum.inl false)) paid) +
      33 / 320 * (avgL p (some (Sum.inr ⟨true, true⟩)) paid +
        avgL p (some (Sum.inr ⟨true, false⟩)) paid +
        avgL p (some (Sum.inr ⟨false, true⟩)) paid +
        avgL p (some (Sum.inr ⟨false, false⟩)) paid) := by
  have e := eight_buyRate h0 h1 p
  have s : ∑ m, obsWt m * avgL p m paid =
      obsWt none * avgL p none paid +
        obsWt (some (Sum.inl true)) * avgL p (some (Sum.inl true)) paid +
        obsWt (some (Sum.inl false)) * avgL p (some (Sum.inl false)) paid +
        obsWt (some (Sum.inr ⟨true, true⟩)) * avgL p (some (Sum.inr ⟨true, true⟩)) paid +
        obsWt (some (Sum.inr ⟨true, false⟩)) * avgL p (some (Sum.inr ⟨true, false⟩)) paid +
        obsWt (some (Sum.inr ⟨false, true⟩)) * avgL p (some (Sum.inr ⟨false, true⟩)) paid +
        obsWt (some (Sum.inr ⟨false, false⟩)) *
          avgL p (some (Sum.inr ⟨false, false⟩)) paid :=
    sum_obs (fun m => obsWt m * avgL p m paid)
  rw [e, s]
  simp only [obsWt]
  linarith

/-- Dual inequality for half-budget policies, with positive weight on every class error. -/
theorem half_dual {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {p : Option (Sum Bool (Prod Bool Bool)) →
      Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
        (Bool → Prod Bool (Prod Bool Bool))) → ℝ}
    (hp : IsLottery p) (hb : buyRate (eightClass ε h0 h1) p ≤ 1 / 2) :
    628 ≤ 160 * (classErr (eightClass ε h0 h1) p ⟨true, true, true⟩ +
        classErr (eightClass ε h0 h1) p ⟨true, true, false⟩ +
        classErr (eightClass ε h0 h1) p ⟨true, false, true⟩ +
        classErr (eightClass ε h0 h1) p ⟨true, false, false⟩) +
      120 * (classErr (eightClass ε h0 h1) p ⟨false, true, true⟩ +
        classErr (eightClass ε h0 h1) p ⟨false, true, false⟩ +
        classErr (eightClass ε h0 h1) p ⟨false, false, true⟩ +
        classErr (eightClass ε h0 h1) p ⟨false, false, false⟩) +
      6 * (avgL p (some (Sum.inl true)) (sepPaid true) +
        avgL p (some (Sum.inl false)) (sepPaid false)) := by
  have eb := eight_buy_expand h0 h1 p
  have hh := avg_slots_four h0 h1 hp none ⟨true, true, true⟩ ⟨true, true, false⟩
    ⟨true, false, true⟩ ⟨true, false, false⟩ (by decide)
  have a1 := avg_a_half h0 h1 hp (some (Sum.inl true)) true
  have a2 := avg_a_half h0 h1 hp (some (Sum.inl false)) false
  have c1 := avg_slots_three h0 h1 hp (some (Sum.inr ⟨true, true⟩)) ⟨false, true, false⟩
    ⟨false, false, true⟩ ⟨false, false, false⟩ (by decide)
  have c2 := avg_slots_three h0 h1 hp (some (Sum.inr ⟨true, false⟩)) ⟨false, true, true⟩
    ⟨false, false, true⟩ ⟨false, false, false⟩ (by decide)
  have c3 := avg_slots_three h0 h1 hp (some (Sum.inr ⟨false, true⟩)) ⟨false, true, true⟩
    ⟨false, true, false⟩ ⟨false, false, false⟩ (by decide)
  have c4 := avg_slots_three h0 h1 hp (some (Sum.inr ⟨false, false⟩)) ⟨false, true, true⟩
    ⟨false, true, false⟩ ⟨false, false, true⟩ (by decide)
  have eA1 := err_A h0 h1 p true true
  have eA2 := err_A h0 h1 p true false
  have eA3 := err_A h0 h1 p false true
  have eA4 := err_A h0 h1 p false false
  have eB1 := err_B h0 h1 p true true
  have eB2 := err_B h0 h1 p true false
  have eB3 := err_B h0 h1 p false true
  have eB4 := err_B h0 h1 p false false
  linarith

/-- When the dual inequality is tight at level T, every class error equals T. -/
theorem half_equalized {ε T : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {p : Option (Sum Bool (Prod Bool Bool)) →
      Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
        (Bool → Prod Bool (Prod Bool Bool))) → ℝ}
    (hp : IsLottery p) (hb : buyRate (eightClass ε h0 h1) p ≤ 1 / 2)
    (hT : ∀ y, classErr (eightClass ε h0 h1) p y ≤ T)
    (hs : 1120 * T + 6 * (avgL p (some (Sum.inl true)) (sepPaid true) +
      avgL p (some (Sum.inl false)) (sepPaid false)) ≤ 628) :
    ∀ y, classErr (eightClass ε h0 h1) p y = T := by
  have d := half_dual h0 h1 hp hb
  have low : 1120 * T ≤ 160 * (classErr (eightClass ε h0 h1) p ⟨true, true, true⟩ +
        classErr (eightClass ε h0 h1) p ⟨true, true, false⟩ +
        classErr (eightClass ε h0 h1) p ⟨true, false, true⟩ +
        classErr (eightClass ε h0 h1) p ⟨true, false, false⟩) +
      120 * (classErr (eightClass ε h0 h1) p ⟨false, true, true⟩ +
        classErr (eightClass ε h0 h1) p ⟨false, true, false⟩ +
        classErr (eightClass ε h0 h1) p ⟨false, false, true⟩ +
        classErr (eightClass ε h0 h1) p ⟨false, false, false⟩) := by
    linarith
  obtain ⟨⟨c1, c2, c3, c4⟩, c5, c6, c7, c8⟩ := tight_eight low
    (hT ⟨true, true, true⟩) (hT ⟨true, true, false⟩)
    (hT ⟨true, false, true⟩) (hT ⟨true, false, false⟩)
    (hT ⟨false, true, true⟩) (hT ⟨false, true, false⟩)
    (hT ⟨false, false, true⟩) (hT ⟨false, false, false⟩)
  refine label_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le_antisymm (hT ⟨true, true, true⟩) c1
  · exact le_antisymm (hT ⟨true, true, false⟩) c2
  · exact le_antisymm (hT ⟨true, false, true⟩) c3
  · exact le_antisymm (hT ⟨true, false, false⟩) c4
  · exact le_antisymm (hT ⟨false, true, true⟩) c5
  · exact le_antisymm (hT ⟨false, true, false⟩) c6
  · exact le_antisymm (hT ⟨false, false, true⟩) c7
  · exact le_antisymm (hT ⟨false, false, false⟩) c8

/-- Every optimal half-budget policy has all eight class errors equal to 11/20. -/
theorem half_optimizer_equalized {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {p}
    (h : Attains (eightClass ε h0 h1) (1 / 2) p (11 / 20)) :
    ∀ y, classErr (eightClass ε h0 h1) p y = 11 / 20 := by
  have s1 := (avg_range h.1 (some (Sum.inl true)) (sepPaid true) (sepPaid_range true)).2
  have s2 := (avg_range h.1 (some (Sum.inl false)) (sepPaid false) (sepPaid_range false)).2
  refine half_equalized h0 h1 h.1 h.2.1 h.2.2.2 ?_
  linarith

/-- Dual inequality for the four A class errors at any budget. -/
theorem review_dual {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {p : Option (Sum Bool (Prod Bool Bool)) →
      Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
        (Bool → Prod Bool (Prod Bool Bool))) → ℝ}
    (hp : IsLottery p) :
    316 + ε * (avgL p (some (Sum.inl true)) (sepPaid true) +
        avgL p (some (Sum.inl false)) (sepPaid false)) ≤
      160 * (classErr (eightClass ε h0 h1) p ⟨true, true, true⟩ +
        classErr (eightClass ε h0 h1) p ⟨true, true, false⟩ +
        classErr (eightClass ε h0 h1) p ⟨true, false, true⟩ +
        classErr (eightClass ε h0 h1) p ⟨true, false, false⟩) := by
  have hh := avg_slots_four h0 h1 hp none ⟨true, true, true⟩ ⟨true, true, false⟩
    ⟨true, false, true⟩ ⟨true, false, false⟩ (by decide)
  have u := (avg_range hp none paid paid_range).2
  have n1 := avg_a_full h0 h1 hp (some (Sum.inl true)) true
  have n2 := avg_a_full h0 h1 hp (some (Sum.inl false)) false
  have eA1 := err_A h0 h1 p true true
  have eA2 := err_A h0 h1 p true false
  have eA3 := err_A h0 h1 p false true
  have eA4 := err_A h0 h1 p false false
  linarith

theorem review_A_equalized {ε T : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {p : Option (Sum Bool (Prod Bool Bool)) →
      Prod Bool (Prod (Prod Bool (Prod Bool Bool) → Bool)
        (Bool → Prod Bool (Prod Bool Bool))) → ℝ}
    (hp : IsLottery p) (hT : ∀ y, classErr (eightClass ε h0 h1) p y ≤ T)
    (hs : 640 * T ≤ 316 + ε * (avgL p (some (Sum.inl true)) (sepPaid true) +
      avgL p (some (Sum.inl false)) (sepPaid false))) (g k : Bool) :
    classErr (eightClass ε h0 h1) p ⟨true, g, k⟩ = T := by
  have d := review_dual h0 h1 hp
  have low : 4 * T ≤ classErr (eightClass ε h0 h1) p ⟨true, true, true⟩ +
      classErr (eightClass ε h0 h1) p ⟨true, true, false⟩ +
      classErr (eightClass ε h0 h1) p ⟨true, false, true⟩ +
      classErr (eightClass ε h0 h1) p ⟨true, false, false⟩ := by
    linarith
  obtain ⟨c1, c2, c3, c4⟩ := tight_four low
    (hT ⟨true, true, true⟩) (hT ⟨true, true, false⟩)
    (hT ⟨true, false, true⟩) (hT ⟨true, false, false⟩)
  have key : ∀ i j : Bool, classErr (eightClass ε h0 h1) p ⟨true, i, j⟩ = T := by
    refine bool_pair_cases ?_ ?_ ?_ ?_
    · exact le_antisymm (hT ⟨true, true, true⟩) c1
    · exact le_antisymm (hT ⟨true, true, false⟩) c2
    · exact le_antisymm (hT ⟨true, false, true⟩) c3
    · exact le_antisymm (hT ⟨true, false, false⟩) c4
  exact key g k

/-- Every policy attaining the full-review optimum has all A class errors equal to 79/160. -/
theorem full_optimizer_equalized {ε b : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {p}
    (h : Attains (eightClass ε h0 h1) b p (79 / 160)) (g k : Bool) :
    classErr (eightClass ε h0 h1) p ⟨true, g, k⟩ = 79 / 160 := by
  have s1 := (avg_range h.1 (some (Sum.inl true)) (sepPaid true) (sepPaid_range true)).1
  have s2 := (avg_range h.1 (some (Sum.inl false)) (sepPaid false) (sepPaid_range false)).1
  have n := mul_nonneg h0 (add_nonneg s1 s2)
  refine review_A_equalized h0 h1 h.1 h.2.2.2 ?_ g k
  linarith

theorem slack_weight_exists {ε : ℝ} (hpos : 0 < ε) (δ : ℝ) :
    ∃ t : ℝ, t * ε = 320 * δ := by
  obtain ⟨s, _, hs⟩ := exists_recip hpos
  refine ⟨320 * δ * s, ?_⟩
  rw [mul_assoc, hs, mul_one]

/-- Cancellation of a positive factor, stated for real variables so that no elaboration step
unfolds a finite sum over concrete plans. -/
theorem le_of_scaled {a x y : ℝ} (ha : 0 < a) (h : a * x ≤ a * y) : x ≤ y := by
  refine not_lt.mp (fun (hc : y < x) => ?_)
  have k1 : 0 < x - y := by
    linarith
  have k2 := mul_pos ha k1
  linarith

/-- Along the whole slack curve every optimal refitted half-budget policy equalizes all
eight class errors at the refit value. -/
theorem refit_optimizer_equalized {ε δ : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hpos : 0 < ε)
    (hd : 0 ≤ δ) {p}
    (h : RefitAttains (eightClass ε h0 h1) δ (1 / 2) p
      (refitRisk (eightClass ε h0 h1) δ (1 / 2))) :
    ∀ y, classErr (eightClass ε h0 h1) p y =
      refitRisk (eightClass ε h0 h1) δ (1 / 2) := by
  refine Or.elim (le_total ε (320 * δ)) ?_ ?_
  · intro hs
    have v := slack_value_above h0 h1 hs
    rw [v] at h
    rw [v]
    exact half_optimizer_equalized h0 h1 h.1
  · intro hs
    obtain ⟨t, ht⟩ := slack_weight_exists hpos δ
    obtain ⟨t0, t1⟩ := slack_weight_range hpos hd hs ht
    have v := slack_value_below h0 h1 hpos t0 t1 ht
    rw [v] at h
    rw [v]
    obtain ⟨hA, u, hu, hq⟩ := h
    have F := full_review_value h0 h1
    have hT : ∀ y, classErr (eightClass ε h0 h1) (asPlan u) y ≤
        optRisk (eightClass ε h0 h1) 1 + δ := by
      intro y
      rw [asPlan_err]
      exact hu.2.2 y
    have r := review_lower h0 h1 (asPlan_lottery hu.1) hT
    rw [F] at r
    have q1 : avgL p (some (Sum.inl true)) (sepPaid true) ≤
        avgL (asPlan u) (some (Sum.inl true)) (sepPaid true) :=
      sep_thin (some (Sum.inl true)) true (hq (some (Sum.inl true)))
    have q2 : avgL p (some (Sum.inl false)) (sepPaid false) ≤
        avgL (asPlan u) (some (Sum.inl false)) (sepPaid false) :=
      sep_thin (some (Sum.inl false)) false (hq (some (Sum.inl false)))
    have k1 := mul_le_mul_of_nonneg_left (add_le_add q1 q2) h0
    have k2 : ε * (avgL p (some (Sum.inl true)) (sepPaid true) +
        avgL p (some (Sum.inl false)) (sepPaid false)) ≤ ε * (2 * t) := by
      linarith
    have k3 : avgL p (some (Sum.inl true)) (sepPaid true) +
        avgL p (some (Sum.inl false)) (sepPaid false) ≤ 2 * t := by
      exact le_of_scaled hpos k2
    refine half_equalized h0 h1 hA.1 hA.2.1 hA.2.2.2 ?_
    linarith

/-- The position question at a_g is purchased and separates the two B labels. -/
theorem sep_position (a g : Bool) : sepPaid g (posPlan a g) = 1 := by
  have e1 := paid_position a g
  have e2 : splitB g (posPlan a g).2.1 = 1 := by
    refine splitB_one ?_
    intro h
    have k : true = false := h
    exact absurd k (by decide)
  unfold sepPaid
  rw [e1, e2, one_mul]

/-- The slack full-review lottery equalizes the four A class errors at 79/160 + ε/320. -/
theorem slack_review_equalized {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (g k : Bool) :
    fullErr (eightClass ε h0 h1) (slackReview (1 / 2 + ε / 316) (1 / 2 - ε / 316))
      ⟨true, g, k⟩ = 79 / 160 + ε / 320 := by
  have el : Eligible (eightClass ε h0 h1) (ε / 320)
      (slackReview (1 / 2 + ε / 316) (1 / 2 - ε / 316)) :=
    slackReview_eligible h0 h1 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (le_refl (79 / 160 + ε / 320))
  have F := full_review_value h0 h1
  have hT : ∀ y, classErr (eightClass ε h0 h1)
      (asPlan (slackReview (1 / 2 + ε / 316) (1 / 2 - ε / 316))) y ≤
        79 / 160 + ε / 320 := by
    intro y
    have k1 := el.2.2 y
    rw [F] at k1
    rw [asPlan_err]
    exact k1
  have s1 : avgL (asPlan (slackReview (1 / 2 + ε / 316) (1 / 2 - ε / 316)))
      (some (Sum.inl true)) (sepPaid true) = 1 := by
    rw [slack_avg_a]
    exact sep_position true true
  have s2 : avgL (asPlan (slackReview (1 / 2 + ε / 316) (1 / 2 - ε / 316)))
      (some (Sum.inl false)) (sepPaid false) = 1 := by
    rw [slack_avg_a]
    exact sep_position true false
  refine (asPlan_err (eightClass ε h0 h1)
    (slackReview (1 / 2 + ε / 316) (1 / 2 - ε / 316)) ⟨true, g, k⟩).symm.trans ?_
  refine review_A_equalized h0 h1 (asPlan_lottery el.1) hT ?_ g k
  rw [s1, s2]
  linarith

/-- The four B class errors of the exact full-review policy sum to at least 9/5. -/
theorem full_policy_B_sum {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    4 * (9 / 20) ≤ classErr (eightClass ε h0 h1) fullPolicy ⟨false, true, true⟩ +
      classErr (eightClass ε h0 h1) fullPolicy ⟨false, true, false⟩ +
      classErr (eightClass ε h0 h1) fullPolicy ⟨false, false, true⟩ +
      classErr (eightClass ε h0 h1) fullPolicy ⟨false, false, false⟩ := by
  have z : ∀ a s : Bool,
      avgL fullPolicy (some (Sum.inl a)) (qLoss ε ⟨true, a, s⟩) = 0 := by
    intro a s
    rw [fullPolicy_avg, full_zero_a ε a s true, full_zero_a ε a s false]
    norm_num
  have hl := fullPolicy_lottery
  have u1 := (avg_range hl (some (Sum.inl true)) paid paid_range).2
  have u2 := (avg_range hl (some (Sum.inl false)) paid paid_range).2
  have v1 := (avg_range hl (some (Sum.inr ⟨true, true⟩)) paid paid_range).2
  have v2 := (avg_range hl (some (Sum.inr ⟨true, false⟩)) paid paid_range).2
  have v3 := (avg_range hl (some (Sum.inr ⟨false, true⟩)) paid paid_range).2
  have v4 := (avg_range hl (some (Sum.inr ⟨false, false⟩)) paid paid_range).2
  have a1 := avg_slots_four h0 h1 hl (some (Sum.inl true)) ⟨true, true, true⟩
    ⟨true, true, false⟩ ⟨false, true, true⟩ ⟨false, true, false⟩ (by decide)
  have a2 := avg_slots_four h0 h1 hl (some (Sum.inl false)) ⟨true, false, true⟩
    ⟨true, false, false⟩ ⟨false, false, true⟩ ⟨false, false, false⟩ (by decide)
  have z1 := z true true
  have z2 := z true false
  have z3 := z false true
  have z4 := z false false
  have c1 := avg_slots_three h0 h1 hl (some (Sum.inr ⟨true, true⟩)) ⟨false, true, false⟩
    ⟨false, false, true⟩ ⟨false, false, false⟩ (by decide)
  have c2 := avg_slots_three h0 h1 hl (some (Sum.inr ⟨true, false⟩)) ⟨false, true, true⟩
    ⟨false, false, true⟩ ⟨false, false, false⟩ (by decide)
  have c3 := avg_slots_three h0 h1 hl (some (Sum.inr ⟨false, true⟩)) ⟨false, true, true⟩
    ⟨false, true, false⟩ ⟨false, false, false⟩ (by decide)
  have c4 := avg_slots_three h0 h1 hl (some (Sum.inr ⟨false, false⟩)) ⟨false, true, true⟩
    ⟨false, true, false⟩ ⟨false, false, true⟩ (by decide)
  have eB1 := err_B h0 h1 fullPolicy true true
  have eB2 := err_B h0 h1 fullPolicy true false
  have eB3 := err_B h0 h1 fullPolicy false true
  have eB4 := err_B h0 h1 fullPolicy false false
  linarith

/-- Under the exact full-review policy every B class has error 36/80 = 9/20. -/
theorem full_policy_B {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (g k : Bool) :
    classErr (eightClass ε h0 h1) fullPolicy ⟨false, g, k⟩ = 9 / 20 := by
  obtain ⟨c1, c2, c3, c4⟩ := tight_four (full_policy_B_sum h0 h1)
    (full_err_B h0 h1 true true) (full_err_B h0 h1 true false)
    (full_err_B h0 h1 false true) (full_err_B h0 h1 false false)
  have key : ∀ i j : Bool,
      classErr (eightClass ε h0 h1) fullPolicy ⟨false, i, j⟩ = 9 / 20 := by
    refine bool_pair_cases ?_ ?_ ?_ ?_
    · exact le_antisymm (full_err_B h0 h1 true true) c1
    · exact le_antisymm (full_err_B h0 h1 true false) c2
    · exact le_antisymm (full_err_B h0 h1 false true) c3
    · exact le_antisymm (full_err_B h0 h1 false false) c4
  exact key g k

/-- Exact class errors of the named policies of the written construction. -/
theorem policy_equalization {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (∀ y, classErr (eightClass ε h0 h1)
      (halfPolicy (65 / 158) (7 / 158) 1 0 0 (1 / 12)) y = 11 / 20) ∧
    (∀ y, classErr (eightClass ε h0 h1)
      (slackHalf (65 / 158) (7 / 158) 0 (1 / 12)) y = 11 / 20) ∧
    (0 < ε → ∀ y, classErr (eightClass ε h0 h1)
      (halfPolicy (431 / 1106) (61 / 1106) 0 (1 / 2) (43 / 154) (37 / 616)) y =
        157 / 280) ∧
    (∀ g k : Bool, classErr (eightClass ε h0 h1) fullPolicy ⟨true, g, k⟩ = 79 / 160) ∧
    (∀ g k : Bool, classErr (eightClass ε h0 h1) fullPolicy ⟨false, g, k⟩ = 9 / 20) ∧
    (∀ g k : Bool, fullErr (eightClass ε h0 h1)
      (slackReview (1 / 2 + ε / 316) (1 / 2 - ε / 316)) ⟨true, g, k⟩ =
        79 / 160 + ε / 320) := by
  refine ⟨half_optimizer_equalized h0 h1 (unrestricted_half_attains h0 h1),
    half_optimizer_equalized h0 h1 (slack_endpoint_attains h0 h1).1, ?_,
    full_optimizer_equalized h0 h1 (full_attains h0 h1), full_policy_B h0 h1,
    slack_review_equalized h0 h1⟩
  intro hpos
  have v := exact_refit_value h0 h1 hpos
  have h : RefitAttains (eightClass ε h0 h1) 0 (1 / 2)
      (halfPolicy (431 / 1106) (61 / 1106) 0 (1 / 2) (43 / 154) (37 / 616))
      (refitRisk (eightClass ε h0 h1) 0 (1 / 2)) := by
    rw [v]
    exact exact_refit_attains h0 h1
  have k := refit_optimizer_equalized h0 h1 hpos (le_refl (0 : ℝ)) h
  rw [v] at k
  exact k

/-! ## Part 18. The zero-excess mean safeguard -/

/-- A refitted pair with small slack meets the stricter ceiling 445/640, the least mean error
of a free rule, in both the scarce and the full-review decoder. -/
theorem zero_excess_pair {ε δ' δ b T : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hs : δ' ≤ 1 / 320)
    (hd : δ' ≤ δ) (hT : T ≤ 445 / 640) {p}
    (h : RefitAttains (eightClass ε h0 h1) δ' b p T) :
    ∃ u, RefitAttains (eightClass ε h0 h1) δ b p T ∧ Eligible (eightClass ε h0 h1) δ u ∧
      (∀ m f, askMass p m f ≤ fullAsk u m f) ∧
      wmean (eightClass ε h0 h1) (classErr (eightClass ε h0 h1) p) ≤ 445 / 640 ∧
      wmean (eightClass ε h0 h1) (fullErr (eightClass ε h0 h1) u) ≤ 445 / 640 := by
  have h' := refit_slack_mono hd h
  obtain ⟨hA, u, hu, ht⟩ := h
  have F := full_review_value h0 h1
  refine ⟨u, h', ⟨hu.1, hu.2.1, ?_⟩, ht, ?_, ?_⟩
  · intro y
    have k1 := hu.2.2 y
    linarith
  · exact (wmean_le (eightClass ε h0 h1) hA.2.2.2).trans hT
  · refine (wmean_le (eightClass ε h0 h1) hu.2.2).trans ?_
    rw [F]
    linarith

/-- The full-review optimizer, the unrestricted half-budget optimizer and, at every slack, an
optimal refitted pair satisfy the mean safeguard without any excess over the best free rule. -/
theorem zero_excess_safeguard {ε δ : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hpos : 0 < ε)
    (hd : 0 ≤ δ) :
    wmean (eightClass ε h0 h1) (classErr (eightClass ε h0 h1) fullPolicy) ≤ 445 / 640 ∧
    wmean (eightClass ε h0 h1) (classErr (eightClass ε h0 h1)
      (halfPolicy (65 / 158) (7 / 158) 1 0 0 (1 / 12))) ≤ 445 / 640 ∧
    ∃ p, ∃ u, RefitAttains (eightClass ε h0 h1) δ (1 / 2) p
        (refitRisk (eightClass ε h0 h1) δ (1 / 2)) ∧
      Eligible (eightClass ε h0 h1) δ u ∧
      (∀ m f, askMass p m f ≤ fullAsk u m f) ∧
      wmean (eightClass ε h0 h1) (classErr (eightClass ε h0 h1) p) ≤ 445 / 640 ∧
      wmean (eightClass ε h0 h1) (fullErr (eightClass ε h0 h1) u) ≤ 445 / 640 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (wmean_le (eightClass ε h0 h1) (full_attains h0 h1).2.2.2).trans (by norm_num)
  · exact (wmean_le (eightClass ε h0 h1) (unrestricted_half_attains h0 h1).2.2.2).trans
      (by norm_num)
  · refine Or.elim (le_total ε (320 * δ)) ?_ ?_
    · intro hs
      rw [slack_value_above h0 h1 hs]
      exact ⟨_, zero_excess_pair h0 h1 (by linarith) (by linarith) (by norm_num)
        (slack_endpoint_attains h0 h1)⟩
    · intro hs
      obtain ⟨t, ht⟩ := slack_weight_exists hpos δ
      obtain ⟨t0, t1⟩ := slack_weight_range hpos hd hs ht
      rw [slack_value_below h0 h1 hpos t0 t1 ht]
      obtain ⟨p, hp⟩ := slack_curve_attains h0 h1 t0 t1 (le_of_eq ht)
      exact ⟨p, zero_excess_pair h0 h1 (by linarith) (le_refl δ) (by linarith) hp⟩

/-! ## Part 19. Uniform convergence at fixed safeguard margin -/

theorem freeErr_le_one {α M : Type} [Fintype α] [DecidableEq α] [Fintype M]
    (P : Problem α M) {r : M → α → ℝ} (hr : IsLottery r) (y : α) : freeErr P r y ≤ 1 := by
  have e : expectCost r (fun m _ => (0 : ℝ) + ∑ h, P.law y m h) =
      expectCost r (fun _ _ => (0 : ℝ)) + ∑ m, ∑ h, P.law y m h :=
    expect_add_const r hr (fun _ _ => (0 : ℝ)) (fun m => ∑ h, P.law y m h)
  have z := expect_zero r
  have s := P.law_sum y
  have k : freeErr P r y ≤ expectCost r (fun m _ => (0 : ℝ) + ∑ h, P.law y m h) := by
    unfold freeErr
    refine expect_mono hr.1 ?_
    intro m o
    show freeLoss P y m o ≤ 0 + ∑ h, P.law y m h
    rw [zero_add]
    unfold freeLoss
    refine Finset.sum_le_sum (fun h _ => ?_)
    have k1 := mul_le_mul_of_nonneg_left (miss_le_one o y) (P.law_nonneg y m h)
    linarith
  linarith

/-- Uniform convergence. For a fixed safeguard margin μ and tolerance η there is one noise
radius, namely η / (1 + 1/μ), that works for all instances and budgets: slack η then gives a
refit gap of at most η. -/
theorem refit_uniform_limit (μ η : ℝ) (hμ : 0 < μ) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ * (1 + 1 / μ) = η ∧
      ∀ (α M : Type) [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M)
        (b δ : ℝ) (r : M → α → ℝ), 0 ≤ b → η ≤ δ → (∀ y, noiseRate P y ≤ ρ) →
        IsLottery r → wmean P (freeErr P r) ≤ P.ceiling - μ →
        0 ≤ refitRisk P δ b - optRisk P b ∧ refitRisk P δ b - optRisk P b ≤ η := by
  have hc : 0 < 1 + 1 / μ := by
    have h1 : 0 < 1 / μ := div_pos zero_lt_one hμ
    exact add_pos zero_lt_one h1
  obtain ⟨s, s0, hs⟩ := exists_recip hc
  have he : η * s * (1 + 1 / μ) = η := by
    rw [mul_assoc, hs, mul_one]
  refine ⟨η * s, mul_pos hη s0, he, ?_⟩
  intro α M _ _ _ P b δ r hb hδ hn hr hm
  have h := refit_continuity_uniform P b δ (η * s) μ 1 hb (mul_pos hη s0).le hμ hn r hr hm
    (freeErr_le_one P hr) (le_refl 1) (by
      rw [he]
      exact hδ)
  rw [he] at h
  exact h

/-! ## Part 20. Summary of the attained and uniform statements -/

/-- Companion of `noisy_refit_transition`. First, the budget-one optimum is the optimum of
always-purchasing policies on every instance. Second, the refit value is attained whenever
the refit problem is feasible. Third, on the eight-class instance an optimal refitted pair
meets the zero-excess mean ceiling at every slack, and every optimal refitted policy has
equal class errors. Fourth, the refit gap vanishes uniformly at fixed safeguard margin. -/
theorem noisy_refit_transition_attained :
    (∀ (α M : Type) [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M) (T : ℝ),
      Iff (∃ p, Attains P 1 p T)
        (∃ u : M → Prod (α → Bool) (Bool → α) → ℝ,
          IsLottery u ∧ wmean P (fullErr P u) ≤ P.ceiling ∧ ∀ y, fullErr P u y ≤ T)) ∧
    (∀ (α M : Type) [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M) (δ b : ℝ),
      (∃ p, ∃ T, RefitAttains P δ b p T) →
      (∃ p, RefitAttains P δ b p (refitRisk P δ b)) ∧
        ∀ p T, RefitAttains P δ b p T → refitRisk P δ b ≤ T) ∧
    (∀ (ε δ : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1), 0 < ε → 0 ≤ δ →
      (∃ p, ∃ u, RefitAttains (eightClass ε h0 h1) δ (1 / 2) p
          (refitRisk (eightClass ε h0 h1) δ (1 / 2)) ∧
        Eligible (eightClass ε h0 h1) δ u ∧
        (∀ m f, askMass p m f ≤ fullAsk u m f) ∧
        wmean (eightClass ε h0 h1) (classErr (eightClass ε h0 h1) p) ≤ 445 / 640 ∧
        wmean (eightClass ε h0 h1) (fullErr (eightClass ε h0 h1) u) ≤ 445 / 640) ∧
      (∀ p, RefitAttains (eightClass ε h0 h1) δ (1 / 2) p
          (refitRisk (eightClass ε h0 h1) δ (1 / 2)) →
        ∀ y, classErr (eightClass ε h0 h1) p y =
          refitRisk (eightClass ε h0 h1) δ (1 / 2))) ∧
    (∀ (μ η : ℝ), 0 < μ → 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ρ * (1 + 1 / μ) = η ∧
      ∀ (α M : Type) [Fintype α] [DecidableEq α] [Fintype M] (P : Problem α M)
        (b δ : ℝ) (r : M → α → ℝ), 0 ≤ b → η ≤ δ → (∀ y, noiseRate P y ≤ ρ) →
        IsLottery r → wmean P (freeErr P r) ≤ P.ceiling - μ →
        0 ≤ refitRisk P δ b - optRisk P b ∧ refitRisk P δ b - optRisk P b ≤ η) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α M _ _ _ P T
    exact full_review_equivalence P T
  · intro α M _ _ _ P δ b hf
    exact refit_attained P δ b hf
  · intro ε δ h0 h1 hpos hd
    exact ⟨(zero_excess_safeguard h0 h1 hpos hd).2.2,
      fun p hp => refit_optimizer_equalized h0 h1 hpos hd hp⟩
  · intro μ η hμ hη
    exact refit_uniform_limit μ η hμ hη

end NoisyRefit
