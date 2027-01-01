import Std

/- Two deterministic binary decoders can share a replacement question at a
   fixed observation. Randomizing over realizations, preserving the lottery
   masses and proving the risk guarantees are separate obligations. -/
namespace NoisyRefit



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
  exact ite_eq_left rfl

theorem recolor_right {α : Type} (c : α → Bool) (p q : α)
    (hsep : p ≠ q → c p ≠ c q) : recolor c p q q = q := by
  show (if c q = c p then p else q) = q
  by_cases hc : c q = c p
  · rw [ite_eq_left hc]
    exact Classical.byContradiction (fun hpq => hsep hpq hc.symm)
  · rw [ite_eq_right hc]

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

/-- Pointwise form of the noiseless compatibility theorem when the response equals the label.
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

/-- Pointwise form of the recolouring step. With a noisy response r,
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

end NoisyRefit

#print axioms NoisyRefit.exists_common_coloring
#print axioms NoisyRefit.compatibility_pointwise
#print axioms NoisyRefit.noisy_recoloring_pointwise
