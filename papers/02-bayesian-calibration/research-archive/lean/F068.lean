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

/-! First experiment of the question-commitment result.
    A policy is a finite lottery over deterministic plans. A plan fixes a question,
    a purchase decision, an unpaid action and a decoder at every observation.
    The lower bounds average over 12 A states and all 12 B states. This is only a
    proof device. The state space itself is the full one. -/
namespace QuestionCommitment

abbrev Face := Subtype (fun K : Finset (Fin 6) => K.card = 4)
abbrev Act := Sum Bool (Fin 6 × Bool)
/-- An A state is a bit, a four-element set K and a function on K. -/
abbrev Loc := Bool × Sigma (fun K : Face => (Subtype (fun j : Fin 6 => j ∈ K.1) → Bool))
abbrev St := Sum Loc (Fin 6 × Bool)
abbrev Obs := Option (Fin 6 × Bool)
abbrev DA := Bool × Fin 3 × Bool

/-- Local form of the conditional rule. Inside this namespace it is used in place of
    the deprecated library name. -/
theorem if_pos {c : Prop} {inst : Decidable c} (hc : c) {α : Type} {x y : α} :
    (if c then x else y) = x := by
  simp [hc]

theorem if_neg {c : Prop} {inst : Decidable c} (hc : ¬ c) {α : Type} {x y : α} :
    (if c then x else y) = y := by
  simp [hc]

/-- Acceptance. inl b is the action y_b and inr (j,c) is the action z_{j,c}. -/
def acc : Act → St → Bool
  | Sum.inl b, Sum.inl a => decide (a.1 = b)
  | Sum.inr z, Sum.inl a =>
      dite (z.1 ∈ a.2.1.1) (fun h => decide (a.2.2 ⟨z.1, h⟩ = z.2)) (fun _ => false)
  | Sum.inl _, Sum.inr _ => false
  | Sum.inr z, Sum.inr n => decide (z = n)

def hit (x : Act) (s : St) : ℕ := if acc x s then 1 else 0

theorem hit_le_one (x : Act) (s : St) : hit x s ≤ 1 := by
  unfold hit
  split <;> omega

/-- Free observation. none is the blank and some n is the exact name of B state n. -/
noncomputable def freeLaw : St → Obs → ℝ
  | Sum.inl _, none => 1
  | Sum.inl _, some _ => 0
  | Sum.inr _, none => 2 / 5
  | Sum.inr n, some m => if m = n then 3 / 5 else 0

theorem law_A (a : Loc)
    (f : Obs → ℝ) : ∑ m, freeLaw (Sum.inl a) m * f m = f none := by
  rw [Fintype.sum_option]
  simp [freeLaw]

theorem law_B (n : Fin 6 × Bool) (f : Obs → ℝ) :
    ∑ m, freeLaw (Sum.inr n) m * f m = 2 / 5 * f none + 3 / 5 * f (some n) := by
  rw [Fintype.sum_option, Finset.sum_eq_single n]
  · simp [freeLaw]
  · intro m _ hm
    simp [freeLaw, hm]
  · intro h
    exact absurd (Finset.mem_univ n) h

/-! ### Finite averaging design -/

def pairLo (k : Fin 3) : Fin 6 := ⟨2 * k.val, by
  have h := k.isLt
  omega⟩

def pairHi (k : Fin 3) : Fin 6 := ⟨2 * k.val + 1, by
  have h := k.isLt
  omega⟩

theorem face_card (k : Fin 3) :
    (Finset.erase (Finset.erase Finset.univ (pairLo k)) (pairHi k)).card = 4 := by
  have hne : pairHi k ≠ pairLo k := by
    intro h
    have h1 : (pairHi k).val = (pairLo k).val := congrArg Fin.val h
    have e1 : (pairHi k).val = 2 * k.val + 1 := rfl
    have e2 : (pairLo k).val = 2 * k.val := rfl
    omega
  have hm : pairHi k ∈ Finset.erase Finset.univ (pairLo k) :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have h1 := Finset.card_erase_of_mem (Finset.mem_univ (pairLo k))
  have h2 := Finset.card_erase_of_mem hm
  have h3 : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
  omega

/-- The four indices outside the pair 2k, 2k+1. -/
def face (k : Fin 3) : Face :=
  ⟨Finset.erase (Finset.erase Finset.univ (pairLo k)) (pairHi k), face_card k⟩

theorem mem_face (k : Fin 3) (j : Fin 6) : j ∈ (face k).1 ↔ j.val / 2 ≠ k.val := by
  have e : (face k).1 = Finset.erase (Finset.erase Finset.univ (pairLo k)) (pairHi k) := rfl
  have e1 : (pairHi k).val = 2 * k.val + 1 := rfl
  have e2 : (pairLo k).val = 2 * k.val := rfl
  rw [e, Finset.mem_erase, Finset.mem_erase]
  constructor
  · intro h hk
    have h1 : j.val ≠ (pairHi k).val := fun h' => h.1 (Fin.ext h')
    have h2 : j.val ≠ (pairLo k).val := fun h' => h.2.1 (Fin.ext h')
    omega
  · intro h
    refine ⟨?_, ?_, Finset.mem_univ j⟩
    · intro h'
      have h1 : j.val = (pairHi k).val := congrArg Fin.val h'
      omega
    · intro h'
      have h1 : j.val = (pairLo k).val := congrArg Fin.val h'
      omega

def inFace (j : Fin 6) (k : Fin 3) : ℕ := if j ∈ (face k).1 then 1 else 0

/-- Every index lies in exactly two of the three design faces. -/
theorem inFace_sum (j : Fin 6) : inFace j 0 + inFace j 1 + inFace j 2 = 2 := by
  have hj := j.isLt
  have v : ∀ (k : Fin 3) (n : ℕ), k.val = n →
      (j.val / 2 = n ∧ inFace j k = 0) ∨ (j.val / 2 ≠ n ∧ inFace j k = 1) := by
    intro k n hk
    have m := mem_face k j
    unfold inFace
    by_cases h : j ∈ (face k).1
    · right
      rw [if_pos h]
      have h' := m.mp h
      rw [hk] at h'
      exact ⟨h', rfl⟩
    · left
      rw [if_neg h]
      refine ⟨?_, rfl⟩
      by_cases h2 : j.val / 2 = k.val
      · exact h2.trans hk
      · exact absurd (m.mpr h2) h
  have v0 := v 0 0 rfl
  have v1 := v 1 1 rfl
  have v2 := v 2 2 rfl
  omega

def dA (a : DA) : St := Sum.inl (a.1, ⟨face a.2.1, fun _ => a.2.2⟩)

def turn (o β : Bool) : Bool := if o then (if β then false else true) else β

theorem cardDA : (∑ _a : DA, (1 : ℕ)) ≤ 12 := by simp

theorem card12 : (∑ _n : Fin 6 × Bool, (1 : ℕ)) ≤ 12 := by simp

theorem hit_y : ∀ (c : Bool) (a : DA),
    hit (Sum.inl c) (dA a) = if a.1 = c then 1 else 0 := by
  intro c a
  obtain ⟨b, k, e⟩ := a
  cases b <;> cases c <;> simp [hit, acc, dA]

theorem hit_zA (z : Fin 6 × Bool) (a : DA) :
    hit (Sum.inr z) (dA a) = if a.2.2 = z.2 then inFace z.1 a.2.1 else 0 := by
  obtain ⟨j, c⟩ := z
  obtain ⟨b, k, e⟩ := a
  by_cases h : j ∈ (face k).1 <;> by_cases he : e = c <;>
    simp [hit, acc, dA, inFace, h, he]

theorem yA_all (b : Bool) : (∑ a : DA, hit (Sum.inl b) (dA a)) ≤ 6 := by
  simp only [hit_y, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]
  cases b <;> simp

theorem yA_half (b c : Bool) :
    (∑ a : DA, if a.1 = c then hit (Sum.inl b) (dA a) else 0) ≤ 6 := by
  simp only [hit_y, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]
  cases b <;> cases c <;> simp

theorem zA_all (z : Fin 6 × Bool) : (∑ a : DA, hit (Sum.inr z) (dA a)) = 4 := by
  obtain ⟨j, e⟩ := z
  have h := inFace_sum j
  simp only [hit_zA, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]
  cases e <;> simp <;> omega

theorem zA_half (z : Fin 6 × Bool) (c : Bool) :
    (∑ a : DA, if a.1 = c then hit (Sum.inr z) (dA a) else 0) = 2 := by
  obtain ⟨j, e⟩ := z
  have h := inFace_sum j
  simp only [hit_zA, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]
  cases c <;> cases e <;> simp <;> omega

theorem yB_none (b : Bool) :
    (∑ n : Fin 6 × Bool, hit (Sum.inl b) (Sum.inr n)) = 0 := by
  apply Finset.sum_eq_zero
  intro n _
  simp [hit, acc]

theorem zB_one (z : Fin 6 × Bool) :
    (∑ n : Fin 6 × Bool, hit (Sum.inr z) (Sum.inr n)) = 1 := by
  rw [Finset.sum_eq_single z]
  · simp [hit, acc]
  · intro n _ hn
    have h : z ≠ n := Ne.symm hn
    simp [hit, acc, h]
  · intro h
    exact absurd (Finset.mem_univ z) h

theorem cover0 : ∀ x : Act,
    (∑ a : DA, hit x (dA a)) + 2 * (∑ n : Fin 6 × Bool, hit x (Sum.inr n)) ≤ 6 ∧
      (∑ n : Fin 6 × Bool, hit x (Sum.inr n)) ≤ 1 := by
  intro x
  rcases x with b | z
  · have h1 := yA_all b
    have h2 := yB_none b
    exact ⟨by omega, by omega⟩
  · have h1 := zA_all z
    have h2 := zB_one z
    exact ⟨by omega, by omega⟩

theorem cover : ∀ (x : Act) (c : Bool),
    (∑ a : DA, if a.1 = c then hit x (dA a) else 0) +
      4 * (∑ n : Fin 6 × Bool, hit x (Sum.inr n)) ≤ 6 := by
  intro x c
  rcases x with b | z
  · have h1 := yA_half b c
    have h2 := yB_none b
    omega
  · have h1 := zA_half z c
    have h2 := zB_one z
    omega

theorem turn_of_ne (b c : Bool) (h : ¬ c = b) : c = turn true b := by
  cases b <;> cases c
  · exact (h rfl).elim
  · rfl
  · rfl
  · exact (h rfl).elim

theorem max_split (b : Bool) (x : Act) (a : DA) :
    max (hit (Sum.inl b) (dA a)) (hit x (dA a)) ≤
      hit (Sum.inl b) (dA a) + (if a.1 = turn true b then hit x (dA a) else 0) := by
  have h := hit_le_one x (dA a)
  rw [hit_y]
  by_cases hb : a.1 = b
  · rw [if_pos hb]
    exact max_le (Nat.le_add_right _ _) (le_trans h (Nat.le_add_right _ _))
  · have hc : a.1 = turn true b := turn_of_ne b a.1 hb
    rw [if_neg hb, if_pos hc]
    exact max_le (Nat.zero_le _) (Nat.le_add_left _ _)

theorem pair_same (b : Bool) :
    (∑ a : DA, max (hit (Sum.inl b) (dA a)) (hit (Sum.inl b) (dA a))) ≤ 8 := by
  have h := yA_all b
  simp only [max_self]
  omega

theorem pair_mixed (b : Bool) (z : Fin 6 × Bool) :
    (∑ a : DA, max (hit (Sum.inl b) (dA a)) (hit (Sum.inr z) (dA a))) ≤ 8 := by
  have h1 : (∑ a : DA, max (hit (Sum.inl b) (dA a)) (hit (Sum.inr z) (dA a))) ≤
      ∑ a : DA, (hit (Sum.inl b) (dA a) +
        (if a.1 = turn true b then hit (Sum.inr z) (dA a) else 0)) :=
    Finset.sum_le_sum (fun a _ => max_split b (Sum.inr z) a)
  rw [Finset.sum_add_distrib] at h1
  have h2 := yA_all b
  have h3 := zA_half z (turn true b)
  omega

theorem pair_endpoints (z y : Fin 6 × Bool) :
    (∑ a : DA, max (hit (Sum.inr z) (dA a)) (hit (Sum.inr y) (dA a))) ≤ 8 := by
  have h1 : (∑ a : DA, max (hit (Sum.inr z) (dA a)) (hit (Sum.inr y) (dA a))) ≤
      ∑ a : DA, (hit (Sum.inr z) (dA a) + hit (Sum.inr y) (dA a)) :=
    Finset.sum_le_sum (fun a _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  rw [Finset.sum_add_distrib] at h1
  have h2 := zA_all z
  have h3 := zA_all y
  omega

theorem refit_check : ∀ r1 r0 : Act,
    (∑ a : DA, max (hit r1 (dA a)) (hit r0 (dA a))) ≤ 8 ∨
      ∃ o : Bool, r1 = Sum.inl (turn o true) ∧ r0 = Sum.inl (turn o false) := by
  intro r1 r0
  rcases r1 with b | z
  · rcases r0 with c | y
    · cases b <;> cases c
      · exact Or.inl (pair_same false)
      · exact Or.inr ⟨true, rfl, rfl⟩
      · exact Or.inr ⟨false, rfl, rfl⟩
      · exact Or.inl (pair_same true)
    · exact Or.inl (pair_mixed b y)
  · rcases r0 with c | y
    · have h := pair_mixed c z
      have e : (∑ a : DA, max (hit (Sum.inr z) (dA a)) (hit (Sum.inl c) (dA a))) =
          ∑ a : DA, max (hit (Sum.inl c) (dA a)) (hit (Sum.inr z) (dA a)) :=
        Finset.sum_congr rfl (fun a _ => max_comm _ _)
      left
      rw [e]
      exact h
    · exact Or.inl (pair_endpoints z y)

theorem route (b o β : Bool) (f : Bool → ℕ) (hf : ∀ x, f x ≤ 1) :
    f β + (if b = turn o β then 1 else 0) ≤
      1 + ((if b = turn o true then f true else 0) +
        (if b = turn o false then f false else 0)) := by
  have h1 := hf true
  have h0 := hf false
  cases b <;> cases o <;> cases β <;> simp [turn] <;> omega

theorem bit_cover {T : Type} [Fintype T] (g : T → St) (Q : St → Bool) (r : Bool → Act) :
    (∑ t, hit (r (Q (g t))) (g t)) ≤
      (∑ t, hit (r true) (g t)) + (∑ t, hit (r false) (g t)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  cases Q (g t)
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

/-- Number of design A states served by reading the answer as b, up to the flip o. -/
def yhit (Q : St → Bool) (o : Bool) : ℕ :=
  ∑ a : DA, hit (Sum.inl (turn o (Q (dA a)))) (dA a)

/-- Truncated excess of the best y refit over two thirds, scaled by 12. -/
def gain (Q : St → Bool) : ℕ := max (yhit Q true) (yhit Q false) - 8

theorem gain_le (Q : St → Bool) : gain Q ≤ 4 := by
  have hy : ∀ o, yhit Q o ≤ 12 := by
    intro o
    unfold yhit
    exact le_trans (Finset.sum_le_sum (fun a _ => hit_le_one _ _)) cardDA
  have h := max_le (hy true) (hy false)
  unfold gain
  omega

theorem core (Q : St → Bool) (r : Bool → Act) (o : Bool) :
    (∑ a : DA, hit (r (Q (dA a))) (dA a)) +
      4 * (∑ n : Fin 6 × Bool, hit (r (Q (Sum.inr n))) (Sum.inr n)) + yhit Q o ≤ 24 := by
  have A : ∑ a : DA, (hit (r (Q (dA a))) (dA a) +
        hit (Sum.inl (turn o (Q (dA a)))) (dA a)) ≤
      ∑ a : DA, (1 + ((if a.1 = turn o true then hit (r true) (dA a) else 0) +
        (if a.1 = turn o false then hit (r false) (dA a) else 0))) := by
    apply Finset.sum_le_sum
    intro a _
    rw [hit_y]
    exact route a.1 o (Q (dA a)) (fun x => hit (r x) (dA a)) (fun x => hit_le_one _ _)
  have B := bit_cover (T := Fin 6 × Bool) Sum.inr Q r
  have h1 := cover (r true) (turn o true)
  have h0 := cover (r false) (turn o false)
  have hd := cardDA
  simp only [Finset.sum_add_distrib] at A
  unfold yhit
  omega

/-- Scaled form of a + 4 d ≤ 4/3 - g for every question and blank decoder. -/
theorem commit_bound (Q : St → Bool) (r : Bool → Act) :
    (∑ a : DA, hit (r (Q (dA a))) (dA a)) +
      4 * (∑ n : Fin 6 × Bool, hit (r (Q (Sum.inr n))) (Sum.inr n)) + gain Q ≤ 16 := by
  have A := bit_cover dA Q r
  have B := bit_cover (T := Fin 6 × Bool) Sum.inr Q r
  have c1 := cover0 (r true)
  have c0 := cover0 (r false)
  have k1 := core Q r true
  have k0 := core Q r false
  unfold gain
  rcases le_total (yhit Q true) (yhit Q false) with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

/-- Every replacement decoder is limited by two thirds plus the gain. -/
theorem refit_le (Q : St → Bool) (r : Bool → Act) :
    (∑ a : DA, hit (r (Q (dA a))) (dA a)) ≤ 8 + gain Q := by
  rcases refit_check (r true) (r false) with h | ⟨o, h1, h0⟩
  · have H : ∑ a : DA, hit (r (Q (dA a))) (dA a) ≤
        ∑ a : DA, max (hit (r true) (dA a)) (hit (r false) (dA a)) := by
      apply Finset.sum_le_sum
      intro a _
      cases Q (dA a)
      · exact le_max_right _ _
      · exact le_max_left _ _
    exact le_trans (le_trans H h) (Nat.le_add_right _ _)
  · have H : ∑ a : DA, hit (r (Q (dA a))) (dA a) = yhit Q o := by
      unfold yhit
      apply Finset.sum_congr rfl
      intro a _
      cases Q (dA a)
      · rw [h0]
      · rw [h1]
    have M : yhit Q o ≤ max (yhit Q true) (yhit Q false) := by
      cases o
      · exact le_max_right _ _
      · exact le_max_left _ _
    rw [H]
    unfold gain
    omega

/-! ### Policies -/

structure Policy (I : Type) [Fintype I] where
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  ask : I → Obs → St → Bool
  buy : I → Obs → Bool
  free : I → Obs → Act
  decode : I → Obs → Bool → Act

variable {I J : Type} [Fintype I] [Fintype J]

def Policy.out (P : Policy I) (i : I) (m : Obs) (s : St) : Act :=
  if P.buy i m then P.decode i m (P.ask i m s) else P.free i m

/-- Statewise probability of an acceptable action. -/
noncomputable def Policy.value (P : Policy I) (s : St) : ℝ :=
  ∑ i, P.w i * ∑ m, freeLaw s m * (hit (P.out i m s) s : ℝ)

/-- Statewise purchase probability. -/
noncomputable def Policy.cost (P : Policy I) (s : St) : ℝ :=
  ∑ i, P.w i * ∑ m, freeLaw s m * (if P.buy i m then (1 : ℝ) else 0)

/-- The sampled question does not depend on the observation. -/
def Policy.Early (P : Policy I) : Prop := ∃ q : I → St → Bool, ∀ i m, P.ask i m = q i

def Policy.Compulsory (P : Policy I) : Prop := ∀ i m, P.buy i m = true

noncomputable def Policy.paidWeight (P : Policy I) (m : Obs) (i : I) : ℝ :=
  if P.buy i m then P.w i else 0

theorem paidWeight_nonneg (P : Policy I) (m : Obs) (i : I) : 0 ≤ P.paidWeight m i := by
  unfold Policy.paidWeight
  split
  · exact P.nonneg i
  · exact le_refl 0

/-- Total weight of the atoms whose label is x. -/
noncomputable def qmass {K X : Type} [Fintype K] (v : K → ℝ) (f : K → X) (x : X) : ℝ :=
  ∑ k, @ite ℝ (f k = x) (Classical.propDecidable (f k = x)) (v k) 0

/-- Sampled and purchased mass of each question is capped by the lottery of P. -/
def Policy.CapRefit (R : Policy J) (P : Policy I) : Prop :=
  ∀ (m : Obs) (Q : St → Bool),
    qmass (R.paidWeight m) (fun j => R.ask j m) Q ≤ qmass P.w (fun i => P.ask i m) Q

/-- Every purchased question lies in the support of the lottery of P. -/
def Policy.SuppRefit (R : Policy J) (P : Policy I) : Prop :=
  ∀ (m : Obs) (Q : St → Bool),
    0 < qmass (R.paidWeight m) (fun j => R.ask j m) Q →
      0 < qmass P.w (fun i => P.ask i m) Q

theorem qmass_nonneg {K X : Type} [Fintype K] (v : K → ℝ) (hv : ∀ k, 0 ≤ v k)
    (f : K → X) (x : X) : 0 ≤ qmass v f x := by
  unfold qmass
  apply Finset.sum_nonneg
  intro k _
  split
  · exact hv k
  · exact le_refl 0

theorem fiber {K X : Type} [Fintype K] [Fintype X] (v : K → ℝ) (f : K → X) (g : X → ℝ) :
    ∑ k, v k * g (f k) = ∑ x, g x * qmass v f x := by
  unfold qmass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (f k)]
  · rw [if_pos rfl, mul_comm]
  · intro x _ hx
    rw [if_neg (Ne.symm hx), mul_zero]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem cap_transfer {X : Type} [Fintype X] (u : J → ℝ) (w : I → ℝ)
    (p : J → X) (q : I → X) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, qmass u p x ≤ qmass w q x) :
    ∑ j, u j * g (p j) ≤ ∑ i, w i * g (q i) := by
  rw [fiber u p g, fiber w q g]
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hg x))

theorem support_transfer {X : Type} [Fintype X] (u : J → ℝ) (hu : ∀ j, 0 ≤ u j)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (p : J → X) (q : I → X) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) (h : ∀ x, 0 < qmass u p x → 0 < qmass w q x)
    (hz : ∑ i, w i * g (q i) ≤ 0) : ∑ j, u j * g (p j) ≤ 0 := by
  rw [fiber u p g]
  rw [fiber w q g] at hz
  apply Finset.sum_nonpos
  intro x _
  rcases (hg x).eq_or_lt with h0 | h0
  · exact le_of_eq (by rw [← h0, zero_mul])
  · rcases (qmass_nonneg u hu p x).eq_or_lt with h1 | h1
    · exact le_of_eq (by rw [← h1, mul_zero])
    · exfalso
      have h2 := mul_pos h0 (h x h1)
      have h3 : g x * qmass w q x ≤ ∑ y, g y * qmass w q y :=
        Finset.single_le_sum (f := fun y => g y * qmass w q y)
          (fun y _ => mul_nonneg (hg y) (qmass_nonneg w hw q y)) (Finset.mem_univ x)
      linarith

theorem mix_le (w f : I → ℝ) (c : ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (h : ∀ i, f i ≤ c) : ∑ i, w i * f i ≤ c := by
  have h1 : ∑ i, w i * f i ≤ ∑ i, w i * c :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
  rw [← Finset.sum_mul, total, one_mul] at h1
  exact h1

/-! ### Averages over the design -/

theorem value_A (P : Policy I) (a : Loc) :
    P.value (Sum.inl a) =
      ∑ i, P.w i * (hit (P.out i none (Sum.inl a)) (Sum.inl a) : ℝ) := by
  unfold Policy.value
  apply Finset.sum_congr rfl
  intro i _
  rw [law_A]

theorem value_dA (P : Policy I) (a : DA) :
    P.value (dA a) = ∑ i, P.w i * (hit (P.out i none (dA a)) (dA a) : ℝ) :=
  value_A P _

theorem value_B (P : Policy I) (n : Fin 6 × Bool) :
    P.value (Sum.inr n) =
      ∑ i, P.w i * (2 / 5 * (hit (P.out i none (Sum.inr n)) (Sum.inr n) : ℝ) +
        3 / 5 * (hit (P.out i (some n) (Sum.inr n)) (Sum.inr n) : ℝ)) := by
  unfold Policy.value
  apply Finset.sum_congr rfl
  intro i _
  rw [law_B]

theorem cost_A (R : Policy I) (a : Loc) :
    R.cost (Sum.inl a) = ∑ i, R.paidWeight none i := by
  unfold Policy.cost Policy.paidWeight
  apply Finset.sum_congr rfl
  intro i _
  rw [law_A]
  by_cases hb : R.buy i none = true
  · rw [if_pos hb, if_pos hb, mul_one]
  · rw [if_neg hb, if_neg hb, mul_zero]

theorem paid_le (R : Policy I) (c : ℝ) (hc : ∀ s, R.cost s ≤ c) :
    ∑ i, R.paidWeight none i ≤ c := by
  have h := hc (Sum.inl (false, ⟨face 0, fun _ => false⟩))
  rw [cost_A] at h
  exact h

noncomputable def Policy.sA (P : Policy I) (i : I) : ℝ :=
  ∑ a : DA, (hit (P.out i none (dA a)) (dA a) : ℝ)

noncomputable def Policy.sB (P : Policy I) (i : I) : ℝ :=
  ∑ n : Fin 6 × Bool, (2 / 5 * (hit (P.out i none (Sum.inr n)) (Sum.inr n) : ℝ) +
    3 / 5 * (hit (P.out i (some n) (Sum.inr n)) (Sum.inr n) : ℝ))

theorem sum_A (P : Policy I) : ∑ a : DA, P.value (dA a) = ∑ i, P.w i * P.sA i := by
  simp only [value_dA, Policy.sA, Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_B (P : Policy I) :
    ∑ n : Fin 6 × Bool, P.value (Sum.inr n) = ∑ i, P.w i * P.sB i := by
  simp only [value_B, Policy.sB, Finset.mul_sum]
  exact Finset.sum_comm

theorem constDA (c : ℝ) : ∑ _a : DA, c = 12 * c := by
  have h : (Finset.univ : Finset DA).card = 12 := by simp
  rw [Finset.sum_const, h]
  norm_num

theorem constB (c : ℝ) : ∑ _n : Fin 6 × Bool, c = 12 * c := by
  have h : (Finset.univ : Finset (Fin 6 × Bool)).card = 12 := by simp
  rw [Finset.sum_const, h]
  norm_num

theorem plan_bound (P : Policy I) (hP : P.Compulsory) (i : I) :
    P.sA i + 10 * P.sB i + (gain (P.ask i none) : ℝ) ≤ 88 := by
  have ho : ∀ s, P.out i none s = P.decode i none (P.ask i none s) := by
    intro s
    unfold Policy.out
    exact if_pos (hP i none)
  have h := commit_bound (P.ask i none) (P.decode i none)
  have hN : ∑ n : Fin 6 × Bool, hit (P.out i (some n) (Sum.inr n)) (Sum.inr n) ≤ 12 :=
    le_trans (Finset.sum_le_sum (fun n _ => hit_le_one _ _)) card12
  have hR := (Nat.cast_le (α := ℝ)).mpr h
  have hNR := (Nat.cast_le (α := ℝ)).mpr hN
  push_cast at hR hNR
  unfold Policy.sA Policy.sB
  simp only [ho]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- Near-optimal compulsory lotteries carry little refitting gain. -/
theorem gain_mass_le (P : Policy I) (hP : P.Compulsory) (ε : ℝ)
    (h : ∀ s, 2 / 3 - ε ≤ P.value s) :
    ∑ i, P.w i * (gain (P.ask i none) : ℝ) ≤ 132 * ε := by
  have hA : ∑ _a : DA, (2 / 3 - ε) ≤ ∑ a : DA, P.value (dA a) :=
    Finset.sum_le_sum (fun a _ => h (dA a))
  have hB : ∑ _n : Fin 6 × Bool, (2 / 3 - ε) ≤ ∑ n : Fin 6 × Bool, P.value (Sum.inr n) :=
    Finset.sum_le_sum (fun n _ => h (Sum.inr n))
  rw [constDA, sum_A] at hA
  rw [constB, sum_B] at hB
  have key : ∑ i, P.w i * (P.sA i + 10 * P.sB i + (gain (P.ask i none) : ℝ)) ≤ 88 :=
    mix_le P.w (fun i => P.sA i + 10 * P.sB i + (gain (P.ask i none) : ℝ)) 88
      P.nonneg P.total (fun i => plan_bound P hP i)
  have hexp : ∑ i, P.w i * (P.sA i + 10 * P.sB i + (gain (P.ask i none) : ℝ)) =
      (∑ i, P.w i * P.sA i) + 10 * (∑ i, P.w i * P.sB i) +
        (∑ i, P.w i * (gain (P.ask i none) : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linarith
  rw [hexp] at key
  linarith

theorem compulsory_le (P : Policy I) (hP : P.Compulsory) (t : ℝ)
    (h : ∀ s, t ≤ P.value s) : t ≤ 2 / 3 := by
  have g := gain_mass_le P hP (2 / 3 - t) (fun s => by
    have hs := h s
    linarith)
  have g0 : 0 ≤ ∑ i, P.w i * (gain (P.ask i none) : ℝ) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (P.nonneg i) (Nat.cast_nonneg _))
  linarith

theorem plan_refit (R : Policy I) (i : I) :
    R.sA i ≤ 6 + (if R.buy i none then (1 : ℝ) else 0) *
      (2 + (gain (R.ask i none) : ℝ)) := by
  by_cases hb : R.buy i none = true
  · have ho : ∀ s, R.out i none s = R.decode i none (R.ask i none s) := by
      intro s
      unfold Policy.out
      exact if_pos hb
    have hR := (Nat.cast_le (α := ℝ)).mpr (refit_le (R.ask i none) (R.decode i none))
    push_cast at hR
    rw [if_pos hb]
    unfold Policy.sA
    simp only [ho]
    linarith
  · have ho : ∀ s, R.out i none s = R.free i none := by
      intro s
      unfold Policy.out
      exact if_neg hb
    have h := (cover0 (R.free i none)).1
    have h' : ∑ a : DA, hit (R.free i none) (dA a) ≤ 6 := by omega
    have hR := (Nat.cast_le (α := ℝ)).mpr h'
    push_cast at hR
    rw [if_neg hb]
    unfold Policy.sA
    simp only [ho]
    linarith

theorem refit_avg (R : Policy I) (t : ℝ) (h : ∀ s, t ≤ R.value s) :
    12 * t ≤ 6 + 2 * (∑ i, R.paidWeight none i) +
      (∑ i, R.paidWeight none i * (gain (R.ask i none) : ℝ)) := by
  have hA : ∑ _a : DA, t ≤ ∑ a : DA, R.value (dA a) :=
    Finset.sum_le_sum (fun a _ => h (dA a))
  rw [constDA, sum_A] at hA
  have hle : ∑ i, R.w i * R.sA i ≤
      ∑ i, (R.w i * 6 + 2 * R.paidWeight none i +
        R.paidWeight none i * (gain (R.ask i none) : ℝ)) := by
    apply Finset.sum_le_sum
    intro i _
    have h1 := mul_le_mul_of_nonneg_left (plan_refit R i) (R.nonneg i)
    unfold Policy.paidWeight
    by_cases hb : R.buy i none = true
    · rw [if_pos hb] at h1
      rw [if_pos hb]
      linarith
    · rw [if_neg hb] at h1
      rw [if_neg hb]
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, R.total,
    ← Finset.mul_sum] at hle
  linarith

/-! ### Cost lower bounds at target 3/5 -/

theorem joint_cost_ge (R : Policy J) (hR : ∀ s, 3 / 5 ≤ R.value s) (c : ℝ)
    (hc : ∀ s, R.cost s ≤ c) : 1 / 5 ≤ c := by
  have h := refit_avg R (3 / 5) hR
  have hg : ∑ i, R.paidWeight none i * (gain (R.ask i none) : ℝ) ≤
      ∑ i, R.paidWeight none i * 4 := by
    apply Finset.sum_le_sum
    intro i _
    have h4 := (Nat.cast_le (α := ℝ)).mpr (gain_le (R.ask i none))
    push_cast at h4
    exact mul_le_mul_of_nonneg_left h4 (paidWeight_nonneg R none i)
  rw [← Finset.sum_mul] at hg
  have hp := paid_le R c hc
  linarith

/-- Lower half of the capped slack frontier, in the adaptive model. -/
theorem capped_cost_ge (P : Policy I) (hP : P.Compulsory) (ε : ℝ)
    (he : ∀ s, 2 / 3 - ε ≤ P.value s) (R : Policy J) (hcap : R.CapRefit P)
    (hR : ∀ s, 3 / 5 ≤ R.value s) (c : ℝ) (hc : ∀ s, R.cost s ≤ c) :
    max (1 / 5 : ℝ) (3 / 5 - 66 * ε) ≤ c := by
  have g := gain_mass_le P hP ε he
  have ht : ∑ j, R.paidWeight none j * (gain (R.ask j none) : ℝ) ≤
      ∑ i, P.w i * (gain (P.ask i none) : ℝ) :=
    cap_transfer (R.paidWeight none) P.w (fun j => R.ask j none) (fun i => P.ask i none)
      (fun Q => (gain Q : ℝ)) (fun Q => Nat.cast_nonneg _) (hcap none)
  have h := refit_avg R (3 / 5) hR
  have hp := paid_le R c hc
  exact max_le (joint_cost_ge R hR c hc) (by linarith)

/-- Support refitting of an exactly optimal compulsory lottery costs at least 3/5. -/
theorem support_cost_ge (P : Policy I) (hP : P.Compulsory)
    (he : ∀ s, 2 / 3 ≤ P.value s) (R : Policy J) (hs : R.SuppRefit P)
    (hR : ∀ s, 3 / 5 ≤ R.value s) (c : ℝ) (hc : ∀ s, R.cost s ≤ c) : 3 / 5 ≤ c := by
  have g := gain_mass_le P hP 0 (fun s => by
    have h1 := he s
    linarith)
  have hz : ∑ i, P.w i * (gain (P.ask i none) : ℝ) ≤ 0 := by linarith
  have ht : ∑ j, R.paidWeight none j * (gain (R.ask j none) : ℝ) ≤ 0 :=
    support_transfer (R.paidWeight none) (paidWeight_nonneg R none) P.w P.nonneg
      (fun j => R.ask j none) (fun i => P.ask i none)
      (fun Q => (gain Q : ℝ)) (fun Q => Nat.cast_nonneg _) (hs none) hz
  have h := refit_avg R (3 / 5) hR
  have hp := paid_le R c hc
  linarith

/-! ### Attainment of the compulsory optimum by one early lottery -/

def matched (i : Fin 6) : St → Bool
  | Sum.inl a => dite (i ∈ a.2.1.1) (fun h => a.2.2 ⟨i, h⟩) (fun _ => false)
  | Sum.inr n => n.2

theorem hit_matched (i : Fin 6) (a : Loc) :
    hit (Sum.inr (i, matched i (Sum.inl a))) (Sum.inl a) =
      if i ∈ a.2.1.1 then 1 else 0 := by
  by_cases h : i ∈ a.2.1.1
  · simp [hit, acc, matched, h]
  · simp [hit, acc, h]

/-- Output x on a blank and follow an exact name otherwise. -/
def follow (x : Act) : Obs → Act
  | none => x
  | some n => Sum.inr n

noncomputable def best : Policy (Fin 6) :=
  Policy.mk (fun _ => 1 / 6) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_six])
    (fun i _ => matched i) (fun _ _ => true) (fun _ _ => Sum.inl false)
    (fun i m β => follow (Sum.inr (i, β)) m)

theorem best_early : best.Early := ⟨matched, fun _ _ => rfl⟩

theorem best_compulsory : best.Compulsory := fun _ _ => rfl

theorem best_value (s : St) : best.value s = 2 / 3 := by
  rcases s with a | n
  · have e : best.value (Sum.inl a) =
        ∑ i : Fin 6, (1 / 6 : ℝ) * (if i ∈ a.2.1.1 then 1 else 0) := by
      rw [value_A]
      apply Finset.sum_congr rfl
      intro i _
      refine (?_ : (1 / 6 : ℝ) *
        ((hit (Sum.inr (i, matched i (Sum.inl a))) (Sum.inl a) : ℕ) : ℝ) = _)
      rw [hit_matched]
      by_cases hi : i ∈ a.2.1.1 <;> simp [hi]
    have hK : a.2.1.1.card = 4 := a.2.1.2
    have hs : ∑ i : Fin 6, (if i ∈ a.2.1.1 then (1 : ℝ) else 0) = 4 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hK]
      norm_num
    rw [e, ← Finset.mul_sum, hs]
    norm_num
  · obtain ⟨j, c⟩ := n
    have e : best.value (Sum.inr (j, c)) =
        ∑ i : Fin 6, (1 / 6 : ℝ) * (2 / 5 * (if i = j then 1 else 0) + 3 / 5) := by
      rw [value_B]
      apply Finset.sum_congr rfl
      intro i _
      refine (?_ : (1 / 6 : ℝ) *
        (2 / 5 * ((hit (Sum.inr (i, c)) (Sum.inr (j, c)) : ℕ) : ℝ) +
          3 / 5 * ((hit (Sum.inr (j, c)) (Sum.inr (j, c)) : ℕ) : ℝ)) = _)
      by_cases hi : i = j <;> simp [hit, acc, hi] <;> norm_num
    have h1 : ∑ i : Fin 6, (if i = j then (1 : ℝ) else 0) = 1 := by simp
    have h2 : ∑ _i : Fin 6, (3 / 5 : ℝ) = 18 / 5 := by norm_num [Fin.sum_univ_six]
    rw [e, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    norm_num

/-- F = 2/3 in both sampling models, over finite plan lotteries. -/
theorem compulsory_optimum :
    (∃ P : Policy (Fin 6), P.Early ∧ P.Compulsory ∧ ∀ s, P.value s = 2 / 3) ∧
      ∀ (I : Type) [Fintype I] (P : Policy I), P.Compulsory →
        ∀ t : ℝ, (∀ s, t ≤ P.value s) → t ≤ 2 / 3 := by
  refine ⟨⟨best, best_early, best_compulsory, best_value⟩, ?_⟩
  intro I _ P hP t h
  exact compulsory_le P hP t h

/-! ### Elementary facts used for attainment -/

theorem const_sum (w f : I → ℝ) (c : ℝ) (total : ∑ i, w i = 1) (h : ∀ i, f i = c) :
    ∑ i, w i * f i = c := by
  have e : ∑ i, w i * f i = ∑ i, w i * c := by
    apply Finset.sum_congr rfl
    intro i _
    rw [h i]
  rw [e, ← Finset.sum_mul, total, one_mul]

theorem cost_le_one (P : Policy I) (s : St) : P.cost s ≤ 1 := by
  unfold Policy.cost
  refine mix_le P.w (fun i => ∑ m, freeLaw s m * (if P.buy i m then (1 : ℝ) else 0)) 1
    P.nonneg P.total ?_
  intro i
  refine (?_ : ∑ m, freeLaw s m * (if P.buy i m then (1 : ℝ) else 0) ≤ 1)
  rcases s with a | n
  · rw [law_A]
    split <;> norm_num
  · rw [law_B]
    split <;> split <;> norm_num

/-- Following exact names already gives every B state success 3/5. -/
theorem names_value (P : Policy I) (n : Fin 6 × Bool)
    (h : ∀ i, P.out i (some n) (Sum.inr n) = Sum.inr n) :
    3 / 5 ≤ P.value (Sum.inr n) := by
  have e : hit (Sum.inr n) (Sum.inr n) = 1 := by simp [hit, acc]
  have hle : ∑ i, P.w i * (3 / 5) ≤
      ∑ i, P.w i * (2 / 5 * (hit (P.out i none (Sum.inr n)) (Sum.inr n) : ℝ) +
        3 / 5 * (hit (P.out i (some n) (Sum.inr n)) (Sum.inr n) : ℝ)) := by
    apply Finset.sum_le_sum
    intro i _
    refine mul_le_mul_of_nonneg_left ?_ (P.nonneg i)
    have h0 : (0 : ℝ) ≤ (hit (P.out i none (Sum.inr n)) (Sum.inr n) : ℝ) :=
      Nat.cast_nonneg _
    rw [h i, e, Nat.cast_one]
    linarith
  rw [← Finset.sum_mul, P.total, one_mul] at hle
  rw [value_B]
  exact hle

theorem qmass_mono {K X : Type} [Fintype K] (v w : K → ℝ) (f : K → X) (x : X)
    (h : ∀ k, v k ≤ w k) : qmass v f x ≤ qmass w f x := by
  unfold qmass
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : f k = x
  · rw [if_pos hk, if_pos hk]
    exact h k
  · exact le_of_eq (by rw [if_neg hk, if_neg hk])

theorem qmass_zero {K X : Type} [Fintype K] (v : K → ℝ) (f : K → X) (x : X)
    (h : ∀ k, v k = 0) : qmass v f x = 0 := by
  unfold qmass
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : f k = x
  · rw [if_pos hk]
    exact h k
  · exact if_neg hk

theorem qmass_absent {K X : Type} [Fintype K] (v : K → ℝ) (f : K → X) (x : X)
    (h : ∀ k, f k ≠ x) : qmass v f x = 0 := by
  unfold qmass
  apply Finset.sum_eq_zero
  intro k _
  exact if_neg (h k)

theorem qmass_pos {K X : Type} [Fintype K] (v : K → ℝ) (hv : ∀ k, 0 ≤ v k)
    (f : K → X) (k : K) (hk : 0 < v k) : 0 < qmass v f (f k) := by
  unfold qmass
  apply Finset.sum_pos'
  · intro j _
    split
    · exact hv j
    · exact le_refl 0
  · refine ⟨k, Finset.mem_univ k, ?_⟩
    rw [if_pos rfl]
    exact hk

theorem qmass_sum {K L X : Type} [Fintype K] [Fintype L] (v : Sum K L → ℝ)
    (f : Sum K L → X) (x : X) :
    qmass v f x = qmass (fun k => v (Sum.inl k)) (fun k => f (Sum.inl k)) x +
      qmass (fun l => v (Sum.inr l)) (fun l => f (Sum.inr l)) x := by
  unfold qmass
  exact Fintype.sum_sum_type _

theorem paidWeight_le (P : Policy I) (m : Obs) (i : I) : P.paidWeight m i ≤ P.w i := by
  unfold Policy.paidWeight
  split
  · exact le_refl _
  · exact P.nonneg i

/-- Every sampled question, purchased or not, lies in the support of the lottery of P. -/
def Policy.Sampled (R : Policy J) (P : Policy I) : Prop :=
  ∀ (m : Obs) (Q : St → Bool),
    0 < qmass R.w (fun j => R.ask j m) Q → 0 < qmass P.w (fun i => P.ask i m) Q

theorem sampled_supp (R : Policy J) (P : Policy I) (h : R.Sampled P) : R.SuppRefit P := by
  intro m Q hq
  have hle := qmass_mono (R.paidWeight m) R.w (fun j => R.ask j m) Q
    (fun j => paidWeight_le R m j)
  exact h m Q (lt_of_lt_of_le hq hle)

theorem sampled_of_match (R : Policy J) (P : Policy I) (hw : ∀ i, 0 < P.w i)
    (h : ∀ m j, ∃ i, R.ask j m = P.ask i m) : R.Sampled P := by
  intro m Q hq
  by_cases hz : ∃ j, R.ask j m = Q
  · obtain ⟨j, hj⟩ := hz
    obtain ⟨i, hi⟩ := h m j
    have hp := qmass_pos P.w P.nonneg (fun k => P.ask k m) i (hw i)
    rw [← hj, hi]
    exact hp
  · exfalso
    rw [qmass_absent R.w (fun j => R.ask j m) Q (fun j hj => hz ⟨j, hj⟩)] at hq
    exact lt_irrefl 0 hq

/-! ### Mixtures of two policies -/

theorem mix_nonneg (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy I) (R : Policy J)
    (k : Sum I J) :
    0 ≤ Sum.elim (fun i => θ * P.w i) (fun j => (1 - θ) * R.w j) k := by
  rcases k with i | j
  · have h : 0 ≤ θ * P.w i := mul_nonneg h0 (P.nonneg i)
    simpa only [Sum.elim_inl] using h
  · have h : 0 ≤ (1 - θ) * R.w j := mul_nonneg (sub_nonneg.mpr h1) (R.nonneg j)
    simpa only [Sum.elim_inr] using h

theorem mix_total (θ : ℝ) (P : Policy I) (R : Policy J) :
    ∑ k : Sum I J, Sum.elim (fun i => θ * P.w i) (fun j => (1 - θ) * R.w j) k = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.mul_sum, ← Finset.mul_sum, P.total, R.total]
  linarith

/-- Follow P with probability θ and R otherwise, using private randomness. -/
noncomputable def mix (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy I) (R : Policy J) :
    Policy (Sum I J) :=
  Policy.mk (Sum.elim (fun i => θ * P.w i) (fun j => (1 - θ) * R.w j))
    (mix_nonneg θ h0 h1 P R) (mix_total θ P R) (Sum.elim P.ask R.ask)
    (Sum.elim P.buy R.buy) (Sum.elim P.free R.free) (Sum.elim P.decode R.decode)

theorem mix_value (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy I) (R : Policy J) (s : St) :
    (mix θ h0 h1 P R).value s = θ * P.value s + (1 - θ) * R.value s := by
  unfold Policy.value
  rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    exact mul_assoc θ (P.w i) _
  · apply Finset.sum_congr rfl
    intro j _
    exact mul_assoc (1 - θ) (R.w j) _

theorem mix_cost (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy I) (R : Policy J) (s : St) :
    (mix θ h0 h1 P R).cost s = θ * P.cost s + (1 - θ) * R.cost s := by
  unfold Policy.cost
  rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    exact mul_assoc θ (P.w i) _
  · apply Finset.sum_congr rfl
    intro j _
    exact mul_assoc (1 - θ) (R.w j) _

theorem mix_early (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy I) (R : Policy J)
    (hP : P.Early) (hR : R.Early) : (mix θ h0 h1 P R).Early := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨r, hr⟩ := hR
  refine ⟨Sum.elim p r, ?_⟩
  intro k m
  rcases k with i | j
  · exact hp i m
  · exact hr j m

/-- Mixing a capped refit with an unpaid policy keeps the cap. -/
theorem mix_cap {L : Type} [Fintype L] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (P : Policy I) (R : Policy J) (T : Policy L) (hP : P.CapRefit T)
    (hR : ∀ j m, R.buy j m = false) : (mix θ h0 h1 P R).CapRefit T := by
  intro m Q
  have hl : qmass (fun i => (mix θ h0 h1 P R).paidWeight m (Sum.inl i))
      (fun i => P.ask i m) Q ≤ qmass (P.paidWeight m) (fun i => P.ask i m) Q := by
    apply qmass_mono
    intro i
    refine (?_ : (if P.buy i m then θ * P.w i else 0) ≤ (if P.buy i m then P.w i else 0))
    by_cases hb : P.buy i m = true
    · rw [if_pos hb, if_pos hb]
      have hm := mul_le_mul_of_nonneg_right h1 (P.nonneg i)
      linarith
    · exact le_of_eq (by rw [if_neg hb, if_neg hb])
  have hr : qmass (fun j => (mix θ h0 h1 P R).paidWeight m (Sum.inr j))
      (fun j => R.ask j m) Q = 0 := by
    apply qmass_zero
    intro j
    refine (?_ : (if R.buy j m then (1 - θ) * R.w j else 0) = 0)
    simp [hR j m]
  have ht : qmass ((mix θ h0 h1 P R).paidWeight m)
      (fun k => (mix θ h0 h1 P R).ask k m) Q =
      qmass (fun i => (mix θ h0 h1 P R).paidWeight m (Sum.inl i)) (fun i => P.ask i m) Q +
        qmass (fun j => (mix θ h0 h1 P R).paidWeight m (Sum.inr j)) (fun j => R.ask j m) Q :=
    qmass_sum _ _ Q
  rw [ht, hr, add_zero]
  exact le_trans hl (hP m Q)

/-! ### Building blocks -/

/-- Never purchase. Guess y with a fair coin on a blank and follow names. The
    unused question is a matched one, so it stays in the support of best. -/
noncomputable def fair : Policy Bool :=
  Policy.mk (fun _ => 1 / 2) (fun _ => by norm_num)
    (by
      rw [Fintype.sum_bool]
      norm_num)
    (fun _ _ => matched 0) (fun _ _ => false) (fun b m => follow (Sum.inl b) m)
    (fun _ _ _ => Sum.inl false)

theorem fair_early : fair.Early := ⟨fun _ => matched 0, fun _ _ => rfl⟩

theorem fair_value_A (a : Loc) : fair.value (Sum.inl a) = 1 / 2 := by
  rw [value_A, Fintype.sum_bool]
  refine (?_ : (1 / 2 : ℝ) * ((hit (Sum.inl true) (Sum.inl a) : ℕ) : ℝ) +
    1 / 2 * ((hit (Sum.inl false) (Sum.inl a) : ℕ) : ℝ) = 1 / 2)
  obtain ⟨b, e⟩ := a
  cases b <;> simp [hit, acc]

theorem fair_cost (s : St) : fair.cost s = 0 := by
  have hb : ∀ i m, fair.buy i m = false := fun _ _ => rfl
  simp [Policy.cost, hb]

/-- Purchase from a fixed question lottery exactly on blanks and follow names. -/
noncomputable def blankBuy (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (tot : ∑ i, u i = 1)
    (quest : I → St → Bool) (dec : I → Bool → Act) : Policy I :=
  Policy.mk u hu tot (fun i _ => quest i) (fun _ m => Option.isNone m)
    (fun _ m => follow (Sum.inl false) m) (fun i _ β => dec i β)

def baseBit : St → Bool
  | Sum.inl a => a.1
  | Sum.inr _ => false

noncomputable def bitBuy : Policy Unit :=
  blankBuy (fun _ => 1) (fun _ => zero_le_one) (by simp) (fun _ => baseBit)
    (fun _ β => Sum.inl β)

theorem bitBuy_early : bitBuy.Early := ⟨fun _ => baseBit, fun _ _ => rfl⟩

theorem bitBuy_value_A (a : Loc) : bitBuy.value (Sum.inl a) = 1 := by
  rw [value_A]
  refine const_sum bitBuy.w
    (fun i => ((hit (bitBuy.out i none (Sum.inl a)) (Sum.inl a) : ℕ) : ℝ)) 1 bitBuy.total ?_
  intro i
  refine (?_ : ((hit (Sum.inl a.1) (Sum.inl a) : ℕ) : ℝ) = 1)
  simp [hit, acc]

/-- The optimal matched lottery, purchased only on blanks. -/
noncomputable def matchedBuy : Policy (Fin 6) :=
  blankBuy best.w best.nonneg best.total matched (fun i β => Sum.inr (i, β))

theorem matchedBuy_early : matchedBuy.Early := ⟨matched, fun _ _ => rfl⟩

theorem matchedBuy_value_A (a : Loc) : matchedBuy.value (Sum.inl a) = 2 / 3 := by
  have h := best_value (Sum.inl a)
  rw [value_A] at h
  rw [value_A]
  exact h

theorem matchedBuy_cap : matchedBuy.CapRefit best := by
  intro m Q
  exact qmass_mono (matchedBuy.paidWeight m) matchedBuy.w (fun i => matchedBuy.ask i m) Q
    (fun i => paidWeight_le matchedBuy m i)

/-! ### Exact values and costs in the first experiment -/

theorem unpaid_le (P : Policy I) (hP : ∀ i m, P.buy i m = false) (t : ℝ)
    (h : ∀ s, t ≤ P.value s) : t ≤ 1 / 2 := by
  have e : ∀ i, P.paidWeight none i = 0 := by
    intro i
    simp [Policy.paidWeight, hP i none]
  have h1 := refit_avg P t h
  simp only [e, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at h1
  linarith

/-- x = 1/2 in both sampling models, over finite plan lotteries. -/
theorem unpaid_optimum :
    (∃ P : Policy Bool, P.Early ∧ (∀ i m, P.buy i m = false) ∧ ∀ s, 1 / 2 ≤ P.value s) ∧
      ∀ (I : Type) [Fintype I] (P : Policy I), (∀ i m, P.buy i m = false) →
        ∀ t : ℝ, (∀ s, t ≤ P.value s) → t ≤ 1 / 2 := by
  refine ⟨⟨fair, fair_early, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro s
    rcases s with a | n
    · exact le_of_eq (fair_value_A a).symm
    · have h := names_value fair n (fun _ => rfl)
      linarith
  · intro I _ P hP t h
    exact unpaid_le P hP t h

/-- Buying the y bit on one fifth of blanks reaches 3/5. -/
theorem joint_attained : ∃ R : Policy (Sum Unit Bool),
    R.Early ∧ (∀ s, 3 / 5 ≤ R.value s) ∧ ∀ s, R.cost s ≤ 1 / 5 := by
  refine ⟨mix (1 / 5) (by norm_num) (by norm_num) bitBuy fair, ?_, ?_, ?_⟩
  · exact mix_early _ _ _ bitBuy fair bitBuy_early fair_early
  · intro s
    rw [mix_value]
    rcases s with a | n
    · have h1 := bitBuy_value_A a
      have h2 := fair_value_A a
      linarith
    · have h1 := names_value bitBuy n (fun _ => rfl)
      have h2 := names_value fair n (fun _ => rfl)
      linarith
  · intro s
    rw [mix_cost]
    have h1 := cost_le_one bitBuy s
    have h2 := fair_cost s
    linarith

/-- Buying the matched lottery on three fifths of blanks reaches 3/5. -/
theorem capped_attained : ∃ R : Policy (Sum (Fin 6) Bool),
    R.Early ∧ R.CapRefit best ∧ R.Sampled best ∧
      (∀ s, 3 / 5 ≤ R.value s) ∧ ∀ s, R.cost s ≤ 3 / 5 := by
  refine ⟨mix (3 / 5) (by norm_num) (by norm_num) matchedBuy fair, ?_, ?_, ?_, ?_, ?_⟩
  · exact mix_early _ _ _ matchedBuy fair matchedBuy_early fair_early
  · exact mix_cap _ _ _ matchedBuy fair best matchedBuy_cap (fun _ _ => rfl)
  · refine sampled_of_match _ _ ?_ ?_
    · intro i
      refine (?_ : (0 : ℝ) < 1 / 6)
      norm_num
    · intro m j
      rcases j with i | b
      · exact ⟨i, rfl⟩
      · exact ⟨0, rfl⟩
  · intro s
    rw [mix_value]
    rcases s with a | n
    · have h1 := matchedBuy_value_A a
      have h2 := fair_value_A a
      linarith
    · have h1 := names_value matchedBuy n (fun _ => rfl)
      have h2 := names_value fair n (fun _ => rfl)
      linarith
  · intro s
    rw [mix_cost]
    have h1 := cost_le_one matchedBuy s
    have h2 := fair_cost s
    linarith

/-- Some policy has value at least t and cost at most c. A true first argument
    selects the early model and a false one the adaptive model. -/
def JointCost (early : Prop) (t c : ℝ) : Prop :=
  ∃ J : Type, ∃ _ : Fintype J, ∃ R : Policy J,
    (early → R.Early) ∧ (∀ s, t ≤ R.value s) ∧ ∀ s, R.cost s ≤ c

/-- Some capped refit of some compulsory lottery with value at least 2/3 - ε
    has value at least t and cost at most c. -/
def CapCost (early : Prop) (t ε c : ℝ) : Prop :=
  ∃ I : Type, ∃ J : Type, ∃ _ : Fintype I, ∃ _ : Fintype J, ∃ P : Policy I, ∃ R : Policy J,
    P.Compulsory ∧ (early → P.Early ∧ R.Early) ∧ (∀ s, 2 / 3 - ε ≤ P.value s) ∧
      R.CapRefit P ∧ (∀ s, t ≤ R.value s) ∧ ∀ s, R.cost s ≤ c

/-- The same for redistribution over the support, applied to all sampled questions. -/
def SuppCost (early : Prop) (t ε c : ℝ) : Prop :=
  ∃ I : Type, ∃ J : Type, ∃ _ : Fintype I, ∃ _ : Fintype J, ∃ P : Policy I, ∃ R : Policy J,
    P.Compulsory ∧ (early → P.Early ∧ R.Early) ∧ (∀ s, 2 / 3 - ε ≤ P.value s) ∧
      R.Sampled P ∧ (∀ s, t ≤ R.value s) ∧ ∀ s, R.cost s ≤ c

/-- At target 3/5 the unrestricted minimum cost is 1/5, while both exactly eligible
    refits have minimum cost 3/5. This holds in the early and adaptive models. -/
theorem first_costs (early : Prop) :
    (JointCost early (3 / 5) (1 / 5) ∧
      ∀ c, JointCost early (3 / 5) c → 1 / 5 ≤ c) ∧
    (CapCost early (3 / 5) 0 (3 / 5) ∧
      ∀ c, CapCost early (3 / 5) 0 c → 3 / 5 ≤ c) ∧
    (SuppCost early (3 / 5) 0 (3 / 5) ∧
      ∀ c, SuppCost early (3 / 5) 0 c → 3 / 5 ≤ c) := by
  have hb : ∀ s, 2 / 3 - 0 ≤ best.value s := by
    intro s
    have h := best_value s
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨R, hE, hV, hC⟩ := joint_attained
    exact ⟨_, _, R, fun _ => hE, hV, hC⟩
  · intro c h
    obtain ⟨J, inst, R, _, hV, hC⟩ := h
    exact joint_cost_ge R hV c hC
  · obtain ⟨R, hE, hcap, _, hV, hC⟩ := capped_attained
    exact ⟨_, _, _, _, best, R, best_compulsory, fun _ => ⟨best_early, hE⟩, hb, hcap, hV, hC⟩
  · intro c h
    obtain ⟨I, J, instI, instJ, P, R, hP, _, hv, hcap, hV, hC⟩ := h
    have h1 := le_trans (le_max_right (1 / 5 : ℝ) (3 / 5 - 66 * 0))
      (capped_cost_ge P hP 0 hv R hcap hV c hC)
    linarith
  · obtain ⟨R, hE, _, hsam, hV, hC⟩ := capped_attained
    exact ⟨_, _, _, _, best, R, best_compulsory, fun _ => ⟨best_early, hE⟩, hb, hsam, hV, hC⟩
  · intro c h
    obtain ⟨I, J, instI, instJ, P, R, hP, _, hv, hsam, hV, hC⟩ := h
    have hv2 : ∀ s, 2 / 3 ≤ P.value s := by
      intro s
      have h1 := hv s
      linarith
    exact support_cost_ge P hP hv2 R (sampled_supp R P hsam) hV c hC

/-! ### Exact slack frontier in the first experiment -/

theorem qmass_scale {K X : Type} [Fintype K] (a : ℝ) (v w : K → ℝ) (f : K → X) (x : X)
    (h : ∀ k, v k = a * w k) : qmass v f x = a * qmass w f x := by
  unfold qmass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : f k = x
  · rw [if_pos hk, if_pos hk]
    exact h k
  · rw [if_neg hk, if_neg hk, mul_zero]

/-- Question masses are linear under mixtures. -/
theorem mix_qmass (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy I) (R : Policy J)
    (m : Obs) (Q : St → Bool) :
    qmass (mix θ h0 h1 P R).w (fun k => (mix θ h0 h1 P R).ask k m) Q =
      θ * qmass P.w (fun i => P.ask i m) Q +
        (1 - θ) * qmass R.w (fun j => R.ask j m) Q := by
  have hl : qmass (fun i => (mix θ h0 h1 P R).w (Sum.inl i)) (fun i => P.ask i m) Q =
      θ * qmass P.w (fun i => P.ask i m) Q :=
    qmass_scale θ (fun i => (mix θ h0 h1 P R).w (Sum.inl i)) P.w (fun i => P.ask i m) Q
      (fun _ => rfl)
  have hr : qmass (fun j => (mix θ h0 h1 P R).w (Sum.inr j)) (fun j => R.ask j m) Q =
      (1 - θ) * qmass R.w (fun j => R.ask j m) Q :=
    qmass_scale (1 - θ) (fun j => (mix θ h0 h1 P R).w (Sum.inr j)) R.w (fun j => R.ask j m) Q
      (fun _ => rfl)
  have ht : qmass (mix θ h0 h1 P R).w (fun k => (mix θ h0 h1 P R).ask k m) Q =
      qmass (fun i => (mix θ h0 h1 P R).w (Sum.inl i)) (fun i => P.ask i m) Q +
        qmass (fun j => (mix θ h0 h1 P R).w (Sum.inr j)) (fun j => R.ask j m) Q :=
    qmass_sum _ _ Q
  rw [ht, hl, hr]

/-- Purchased question masses are linear under mixtures. -/
theorem mix_paid (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy I) (R : Policy J)
    (m : Obs) (Q : St → Bool) :
    qmass ((mix θ h0 h1 P R).paidWeight m) (fun k => (mix θ h0 h1 P R).ask k m) Q =
      θ * qmass (P.paidWeight m) (fun i => P.ask i m) Q +
        (1 - θ) * qmass (R.paidWeight m) (fun j => R.ask j m) Q := by
  have hl : qmass (fun i => (mix θ h0 h1 P R).paidWeight m (Sum.inl i))
      (fun i => P.ask i m) Q = θ * qmass (P.paidWeight m) (fun i => P.ask i m) Q := by
    apply qmass_scale
    intro i
    refine (?_ : (if P.buy i m then θ * P.w i else 0) =
      θ * (if P.buy i m then P.w i else 0))
    by_cases hb : P.buy i m = true
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb, mul_zero]
  have hr : qmass (fun j => (mix θ h0 h1 P R).paidWeight m (Sum.inr j))
      (fun j => R.ask j m) Q = (1 - θ) * qmass (R.paidWeight m) (fun j => R.ask j m) Q := by
    apply qmass_scale
    intro j
    refine (?_ : (if R.buy j m then (1 - θ) * R.w j else 0) =
      (1 - θ) * (if R.buy j m then R.w j else 0))
    by_cases hb : R.buy j m = true
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb, mul_zero]
  have ht : qmass ((mix θ h0 h1 P R).paidWeight m)
      (fun k => (mix θ h0 h1 P R).ask k m) Q =
      qmass (fun i => (mix θ h0 h1 P R).paidWeight m (Sum.inl i)) (fun i => P.ask i m) Q +
        qmass (fun j => (mix θ h0 h1 P R).paidWeight m (Sum.inr j)) (fun j => R.ask j m) Q :=
    qmass_sum _ _ Q
  rw [ht, hl, hr]

/-- Simultaneous mixtures of two compulsory and refitted pairs keep the cap. -/
theorem mix_cap_pair {K L : Type} [Fintype K] [Fintype L] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (R : Policy I) (T : Policy J) (P : Policy K) (S : Policy L)
    (hR : R.CapRefit P) (hT : T.CapRefit S) :
    (mix θ h0 h1 R T).CapRefit (mix θ h0 h1 P S) := by
  intro m Q
  have h2 : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  have e1 := mix_paid θ h0 h1 R T m Q
  have e2 := mix_qmass θ h0 h1 P S m Q
  have a1 := mul_le_mul_of_nonneg_left (hR m Q) h0
  have a2 := mul_le_mul_of_nonneg_left (hT m Q) h2
  exact le_trans (le_of_eq e1) (le_trans (add_le_add a1 a2) (le_of_eq e2.symm))

theorem mix_compulsory (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy I) (R : Policy J)
    (hP : P.Compulsory) (hR : R.Compulsory) : (mix θ h0 h1 P R).Compulsory := by
  intro k m
  rcases k with i | j
  · exact hP i m
  · exact hR j m

/-- Positive weight on P keeps every question of P in the support of the mixture. -/
theorem sampled_mix {K L : Type} [Fintype K] [Fintype L] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hθ : 0 < θ) (R : Policy I) (P : Policy K) (S : Policy L) (h : R.Sampled P) :
    R.Sampled (mix θ h0 h1 P S) := by
  intro m Q hq
  have h2 : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  have e := mix_qmass θ h0 h1 P S m Q
  have a1 := mul_pos hθ (h m Q hq)
  have a2 := mul_nonneg h2 (qmass_nonneg S.w S.nonneg (fun l => S.ask l m) Q)
  exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg a1 a2) (le_of_eq e.symm)

theorem turn_turn (f b : Bool) : turn f (turn f b) = b := by
  cases f <;> cases b <;> rfl

/-- The y bit under a known flip on A states, with the usual endpoint bit on B states. -/
def flipBit (f : Bool) : St → Bool
  | Sum.inl a => turn f a.1
  | Sum.inr n => n.2

/-- Over a fair flip, exactly one of the two endpoints of an active pair is accepted. -/
theorem flip_hit (i : Fin 6) (a : Loc) (b : Bool) :
    hit (Sum.inr (i, turn true b)) (Sum.inl a) +
      hit (Sum.inr (i, turn false b)) (Sum.inl a) = if i ∈ a.2.1.1 then 1 else 0 := by
  by_cases h : i ∈ a.2.1.1
  · have k : ∀ c : Bool, hit (Sum.inr (i, c)) (Sum.inl a) =
        if a.2.2 ⟨i, h⟩ = c then 1 else 0 := by
      intro c
      simp [hit, acc, h]
    rw [k, k, if_pos h]
    have t : ∀ e c : Bool, (if e = turn true c then (1 : ℕ) else 0) +
        (if e = turn false c then (1 : ℕ) else 0) = 1 := by
      intro e c
      cases e <;> cases c <;> simp [turn]
    exact t (a.2.2 ⟨i, h⟩) b
  · simp [hit, acc, h]

theorem flip_hit_real (i : Fin 6) (a : Loc) (b : Bool) :
    ((hit (Sum.inr (i, turn true b)) (Sum.inl a) : ℕ) : ℝ) +
      ((hit (Sum.inr (i, turn false b)) (Sum.inl a) : ℕ) : ℝ) =
        (if i ∈ a.2.1.1 then (1 : ℝ) else 0) := by
  rw [← Nat.cast_add, flip_hit]
  by_cases hi : i ∈ a.2.1.1 <;> simp [hi]

/-- Always purchase a flipped y question and read the y action on blanks. -/
noncomputable def yread : Policy Bool :=
  Policy.mk (fun _ => 1 / 2) (fun _ => by norm_num)
    (by
      rw [Fintype.sum_bool]
      norm_num)
    (fun f _ => flipBit f) (fun _ _ => true) (fun _ _ => Sum.inl false)
    (fun f m β => follow (Sum.inl (turn f β)) m)

/-- Always purchase a flipped y question and read an endpoint of a uniform pair on blanks,
    without undoing the flip. -/
noncomputable def zread : Policy (Bool × Fin 6) :=
  Policy.mk (fun _ => 1 / 12) (fun _ => by norm_num)
    (by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num [Fin.sum_univ_six])
    (fun k _ => flipBit k.1) (fun _ _ => true) (fun _ _ => Sum.inl false)
    (fun k m β => follow (Sum.inr (k.2, β)) m)

theorem yread_early : yread.Early := ⟨flipBit, fun _ _ => rfl⟩

theorem zread_early : zread.Early := ⟨fun k => flipBit k.1, fun _ _ => rfl⟩

theorem yread_compulsory : yread.Compulsory := fun _ _ => rfl

theorem zread_compulsory : zread.Compulsory := fun _ _ => rfl

theorem yread_value_A (a : Loc) : yread.value (Sum.inl a) = 1 := by
  rw [value_A]
  refine const_sum yread.w
    (fun f => ((hit (yread.out f none (Sum.inl a)) (Sum.inl a) : ℕ) : ℝ)) 1 yread.total ?_
  intro f
  refine (?_ : ((hit (Sum.inl (turn f (turn f a.1))) (Sum.inl a) : ℕ) : ℝ) = 1)
  rw [turn_turn]
  simp [hit, acc]

theorem zread_value_A (a : Loc) : zread.value (Sum.inl a) = 1 / 3 := by
  have e : zread.value (Sum.inl a) =
      ∑ i : Fin 6, (1 / 12 : ℝ) * (if i ∈ a.2.1.1 then (1 : ℝ) else 0) := by
    rw [value_A, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    refine (?_ : (1 / 12 : ℝ) *
      ((hit (Sum.inr (i, turn true a.1)) (Sum.inl a) : ℕ) : ℝ) +
        1 / 12 * ((hit (Sum.inr (i, turn false a.1)) (Sum.inl a) : ℕ) : ℝ) = _)
    have h := flip_hit_real i a a.1
    rw [← mul_add, h]
  have hK : a.2.1.1.card = 4 := a.2.1.2
  have hs : ∑ i : Fin 6, (if i ∈ a.2.1.1 then (1 : ℝ) else 0) = 4 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hK]
    norm_num
  rw [e, ← Finset.mul_sum, hs]
  norm_num

theorem zread_value_B (n : Fin 6 × Bool) : zread.value (Sum.inr n) = 2 / 3 := by
  obtain ⟨j, c⟩ := n
  have d : ∀ x : ℝ, 1 / 12 * x + 1 / 12 * x = 1 / 6 * x := by
    intro x
    linarith
  have e : zread.value (Sum.inr (j, c)) =
      ∑ i : Fin 6, (1 / 6 : ℝ) * (2 / 5 * (if i = j then 1 else 0) + 3 / 5) := by
    rw [value_B, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    refine (?_ : (1 / 12 : ℝ) *
      (2 / 5 * ((hit (Sum.inr (i, c)) (Sum.inr (j, c)) : ℕ) : ℝ) +
        3 / 5 * ((hit (Sum.inr (j, c)) (Sum.inr (j, c)) : ℕ) : ℝ)) +
      1 / 12 * (2 / 5 * ((hit (Sum.inr (i, c)) (Sum.inr (j, c)) : ℕ) : ℝ) +
        3 / 5 * ((hit (Sum.inr (j, c)) (Sum.inr (j, c)) : ℕ) : ℝ)) = _)
    rw [d]
    by_cases hi : i = j <;> simp [hit, acc, hi] <;> norm_num
  have h1 : ∑ i : Fin 6, (if i = j then (1 : ℝ) else 0) = 1 := by simp
  have h2 : ∑ _i : Fin 6, (3 / 5 : ℝ) = 18 / 5 := by norm_num [Fin.sum_univ_six]
  rw [e, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  norm_num

/-- Both flipped lotteries put the same mass on every question. -/
theorem zread_mass (m : Obs) (Q : St → Bool) :
    qmass zread.w (fun k => zread.ask k m) Q = qmass yread.w (fun k => yread.ask k m) Q := by
  have h : ∀ f : Bool,
      (∑ _i : Fin 6, @ite ℝ (flipBit f = Q) (Classical.propDecidable (flipBit f = Q))
        (1 / 12) 0) =
      @ite ℝ (flipBit f = Q) (Classical.propDecidable (flipBit f = Q)) (1 / 2) 0 := by
    intro f
    by_cases hf : flipBit f = Q
    · rw [if_pos hf, if_pos hf]
      norm_num [Fin.sum_univ_six]
    · rw [if_neg hf, if_neg hf]
      simp
  unfold qmass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  exact h f

/-- The flipped component reads y with probability 5/11 and an endpoint otherwise. -/
noncomputable def flipLottery : Policy (Sum Bool (Bool × Fin 6)) :=
  mix (5 / 11) (by norm_num) (by norm_num) yread zread

/-- Compulsory lottery with mass 1/5 on the flipped component. -/
noncomputable def slackLottery : Policy (Sum (Fin 6) (Sum Bool (Bool × Fin 6))) :=
  mix (4 / 5) (by norm_num) (by norm_num) best flipLottery

theorem flipLottery_early : flipLottery.Early :=
  mix_early (5 / 11) _ _ yread zread yread_early zread_early

theorem slackLottery_early : slackLottery.Early :=
  mix_early (4 / 5) _ _ best flipLottery best_early flipLottery_early

theorem flipLottery_compulsory : flipLottery.Compulsory :=
  mix_compulsory (5 / 11) _ _ yread zread
    yread_compulsory zread_compulsory

theorem slackLottery_compulsory : slackLottery.Compulsory :=
  mix_compulsory (4 / 5) _ _ best flipLottery
    best_compulsory flipLottery_compulsory

theorem flip_value (s : St) : 7 / 11 ≤ flipLottery.value s := by
  have e : flipLottery.value s = 5 / 11 * yread.value s + (1 - 5 / 11) * zread.value s :=
    mix_value (5 / 11) _ _ yread zread s
  rcases s with a | n
  · have h1 := yread_value_A a
    have h2 := zread_value_A a
    linarith
  · have h1 := names_value yread n (fun _ => rfl)
    have h2 := zread_value_B n
    linarith

/-- The slack lottery loses at most 1/165 of the compulsory optimum in every state. -/
theorem slack_value (s : St) : 109 / 165 ≤ slackLottery.value s := by
  have e : slackLottery.value s = 4 / 5 * best.value s + (1 - 4 / 5) * flipLottery.value s :=
    mix_value (4 / 5) _ _ best flipLottery s
  have h1 := best_value s
  have h2 := flip_value s
  linarith

/-- Purchase the flipped y question only on blanks and undo the flip. -/
noncomputable def yBuy : Policy Bool :=
  blankBuy yread.w yread.nonneg yread.total flipBit (fun f β => Sum.inl (turn f β))

theorem yBuy_early : yBuy.Early := ⟨flipBit, fun _ _ => rfl⟩

theorem yBuy_value_A (a : Loc) : yBuy.value (Sum.inl a) = 1 := by
  have h := yread_value_A a
  rw [value_A] at h
  rw [value_A]
  exact h

theorem yBuy_cap : yBuy.CapRefit yread := by
  intro m Q
  exact qmass_mono (yBuy.paidWeight m) yBuy.w (fun i => yBuy.ask i m) Q
    (fun i => paidWeight_le yBuy m i)

/-- Refit of the slack lottery that purchases just its flipped component on blanks. -/
noncomputable def slackRefit : Policy (Sum Bool Bool) :=
  mix (1 / 5) (by norm_num) (by norm_num) yBuy fair

theorem slackRefit_early : slackRefit.Early :=
  mix_early (1 / 5) _ _ yBuy fair yBuy_early fair_early

theorem slackRefit_value (s : St) : 3 / 5 ≤ slackRefit.value s := by
  have e : slackRefit.value s = 1 / 5 * yBuy.value s + (1 - 1 / 5) * fair.value s :=
    mix_value (1 / 5) _ _ yBuy fair s
  rcases s with a | n
  · have h1 := yBuy_value_A a
    have h2 := fair_value_A a
    linarith
  · have h1 := names_value yBuy n (fun _ => rfl)
    have h2 := names_value fair n (fun _ => rfl)
    linarith

theorem slackRefit_cost (s : St) : slackRefit.cost s ≤ 1 / 5 := by
  have e : slackRefit.cost s = 1 / 5 * yBuy.cost s + (1 - 1 / 5) * fair.cost s :=
    mix_cost (1 / 5) _ _ yBuy fair s
  have h1 := cost_le_one yBuy s
  have h2 := fair_cost s
  linarith

theorem slackRefit_cap : slackRefit.CapRefit slackLottery := by
  intro m Q
  have e1 : qmass (slackRefit.paidWeight m) (fun j => slackRefit.ask j m) Q =
      1 / 5 * qmass (yBuy.paidWeight m) (fun i => yBuy.ask i m) Q +
        (1 - 1 / 5) * qmass (fair.paidWeight m) (fun j => fair.ask j m) Q :=
    mix_paid (1 / 5) _ _ yBuy fair m Q
  have e2 : qmass slackLottery.w (fun i => slackLottery.ask i m) Q =
      4 / 5 * qmass best.w (fun i => best.ask i m) Q +
        (1 - 4 / 5) * qmass flipLottery.w (fun j => flipLottery.ask j m) Q :=
    mix_qmass (4 / 5) _ _ best flipLottery m Q
  have e3 : qmass flipLottery.w (fun j => flipLottery.ask j m) Q =
      5 / 11 * qmass yread.w (fun k => yread.ask k m) Q +
        (1 - 5 / 11) * qmass zread.w (fun k => zread.ask k m) Q :=
    mix_qmass (5 / 11) _ _ yread zread m Q
  have e4 := zread_mass m Q
  have e5 : qmass (fair.paidWeight m) (fun j => fair.ask j m) Q = 0 := by
    apply qmass_zero
    intro k
    have hb : fair.buy k m = false := rfl
    simp [Policy.paidWeight, hb]
  have b : 0 ≤ qmass best.w (fun i => best.ask i m) Q :=
    qmass_nonneg best.w best.nonneg (fun i => best.ask i m) Q
  have p : qmass (yBuy.paidWeight m) (fun i => yBuy.ask i m) Q ≤
      qmass yread.w (fun k => yread.ask k m) Q := yBuy_cap m Q
  refine le_trans (le_of_eq e1) (le_trans ?_ (le_of_eq e2.symm))
  rw [e5, e3, e4]
  linarith

theorem slackRefit_sampled : slackRefit.Sampled slackLottery := by
  refine sampled_of_match _ _ ?_ ?_
  · intro k
    rcases k with i | f | p
    · refine (?_ : (0 : ℝ) < 4 / 5 * (1 / 6))
      norm_num
    · refine (?_ : (0 : ℝ) < (1 - 4 / 5) * (5 / 11 * (1 / 2)))
      norm_num
    · refine (?_ : (0 : ℝ) < (1 - 4 / 5) * ((1 - 5 / 11) * (1 / 12)))
      norm_num
  · intro m j
    rcases j with f | b
    · exact ⟨Sum.inr (Sum.inl f), rfl⟩
    · exact ⟨Sum.inl 0, rfl⟩

/-- Mixing the slack lottery into the optimum with weight θ costs θ/165 of value. -/
theorem tilted_value (θ ε : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (he : θ ≤ 165 * ε) (s : St) :
    2 / 3 - ε ≤ (mix θ h0 h1 slackLottery best).value s := by
  have a := mul_le_mul_of_nonneg_left (slack_value s) h0
  rw [mix_value, best_value]
  linarith

/-- Paired mixtures reach every point of the capped frontier. -/
theorem slack_pair (early : Prop) (θ ε c : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (he : θ ≤ 165 * ε) (hc : 3 / 5 - 2 / 5 * θ ≤ c) : CapCost early (3 / 5) ε c := by
  obtain ⟨R, hE, hcap, _, hV, hC⟩ := capped_attained
  have h2 : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  have hval : ∀ s, 3 / 5 ≤ (mix θ h0 h1 slackRefit R).value s := by
    intro s
    have a := mul_le_mul_of_nonneg_left (slackRefit_value s) h0
    have b := mul_le_mul_of_nonneg_left (hV s) h2
    rw [mix_value]
    linarith
  have hcost : ∀ s, (mix θ h0 h1 slackRefit R).cost s ≤ c := by
    intro s
    have a := mul_le_mul_of_nonneg_left (slackRefit_cost s) h0
    have b := mul_le_mul_of_nonneg_left (hC s) h2
    rw [mix_cost]
    linarith
  exact ⟨_, _, _, _, mix θ h0 h1 slackLottery best, mix θ h0 h1 slackRefit R,
    mix_compulsory θ h0 h1 slackLottery best slackLottery_compulsory best_compulsory,
    fun _ => ⟨mix_early θ h0 h1 slackLottery best slackLottery_early best_early,
      mix_early θ h0 h1 slackRefit R slackRefit_early hE⟩,
    tilted_value θ ε h0 h1 he,
    mix_cap_pair θ h0 h1 slackRefit R slackLottery best slackRefit_cap hcap, hval, hcost⟩

/-- Any positive tolerance lets a support refit reach the unrestricted cost. -/
theorem support_pair (early : Prop) (ε : ℝ) (hε : 0 < ε) :
    SuppCost early (3 / 5) ε (1 / 5) := by
  have ex : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ 165 * ε := by
    refine ⟨min 1 (165 * ε), lt_min zero_lt_one ?_, min_le_left _ _, min_le_right _ _⟩
    linarith
  obtain ⟨θ, hθ, h1, he⟩ := ex
  have h0 : 0 ≤ θ := le_of_lt hθ
  exact ⟨_, _, _, _, mix θ h0 h1 slackLottery best, slackRefit,
    mix_compulsory θ h0 h1 slackLottery best slackLottery_compulsory best_compulsory,
    fun _ => ⟨mix_early θ h0 h1 slackLottery best slackLottery_early best_early,
      slackRefit_early⟩,
    tilted_value θ ε h0 h1 he,
    sampled_mix θ h0 h1 hθ slackRefit slackLottery best slackRefit_sampled,
    slackRefit_value, slackRefit_cost⟩

/-- Exact capped frontier at target 3/5, attained at every tolerance in both models. -/
theorem capped_frontier (early : Prop) (ε : ℝ) (hε : 0 ≤ ε) :
    IsLeast (setOf (fun c : ℝ => CapCost early (3 / 5) ε c)) (max (1 / 5 : ℝ) (3 / 5 - 66 * ε)) := by
  refine ⟨?_, ?_⟩
  · refine (?_ : CapCost early (3 / 5) ε (max (1 / 5 : ℝ) (3 / 5 - 66 * ε)))
    rcases le_total (165 * ε) 1 with h | h
    · have k0 : 0 ≤ 165 * ε := by linarith
      have k : 3 / 5 - 2 / 5 * (165 * ε) ≤ 3 / 5 - 66 * ε := by linarith
      exact slack_pair early (165 * ε) ε _ k0 h (le_refl _) (le_trans k (le_max_right _ _))
    · have k : (3 / 5 : ℝ) - 2 / 5 * 1 ≤ 1 / 5 := by norm_num
      exact slack_pair early 1 ε _ zero_le_one (le_refl _) h (le_trans k (le_max_left _ _))
  · intro c hc
    have h : CapCost early (3 / 5) ε c := hc
    obtain ⟨I, J, instI, instJ, P, R, hP, _, hv, hcap, hV, hC⟩ := h
    exact capped_cost_ge P hP ε hv R hcap hV c hC

theorem joint_least (early : Prop) :
    IsLeast (setOf (fun c : ℝ => JointCost early (3 / 5) c)) (1 / 5) := by
  refine ⟨(first_costs early).1.1, ?_⟩
  intro c hc
  exact (first_costs early).1.2 c hc

theorem support_zero (early : Prop) :
    IsLeast (setOf (fun c : ℝ => SuppCost early (3 / 5) 0 c)) (3 / 5) := by
  refine ⟨(first_costs early).2.2.1, ?_⟩
  intro c hc
  exact (first_costs early).2.2.2 c hc

theorem support_positive (early : Prop) (ε : ℝ) (hε : 0 < ε) :
    IsLeast (setOf (fun c : ℝ => SuppCost early (3 / 5) ε c)) (1 / 5) := by
  refine ⟨support_pair early ε hε, ?_⟩
  intro c hc
  have h : SuppCost early (3 / 5) ε c := hc
  obtain ⟨I, J, instI, instJ, P, R, _, _, _, _, hV, hC⟩ := h
  exact joint_cost_ge R hV c hC

/-- Infimum cost of unrestricted joint design at target 3/5. -/
noncomputable def qJ (early : Prop) : ℝ := sInf (setOf (fun c : ℝ => JointCost early (3 / 5) c))

/-- Infimum cost of a capped refit at target 3/5 and tolerance ε. -/
noncomputable def qC (early : Prop) (ε : ℝ) : ℝ := sInf (setOf (fun c : ℝ => CapCost early (3 / 5) ε c))

/-- Infimum cost of a support refit at target 3/5 and tolerance ε. -/
noncomputable def qS (early : Prop) (ε : ℝ) : ℝ := sInf (setOf (fun c : ℝ => SuppCost early (3 / 5) ε c))

/-- Smallest tolerance at which the capped penalty vanishes, as an infimum. -/
noncomputable def slackC (early : Prop) : ℝ :=
  sInf (setOf (fun ε : ℝ => 0 ≤ ε ∧ qC early ε = qJ early))

/-- Smallest tolerance at which the support penalty vanishes, as an infimum. -/
noncomputable def slackS (early : Prop) : ℝ :=
  sInf (setOf (fun ε : ℝ => 0 ≤ ε ∧ qS early ε = qJ early))

theorem qJ_eq (early : Prop) : qJ early = 1 / 5 := by
  unfold qJ
  exact (joint_least early).csInf_eq

theorem qC_eq (early : Prop) (ε : ℝ) (hε : 0 ≤ ε) :
    qC early ε = max (1 / 5 : ℝ) (3 / 5 - 66 * ε) := by
  unfold qC
  exact (capped_frontier early ε hε).csInf_eq

theorem qS_zero (early : Prop) : qS early 0 = 3 / 5 := by
  unfold qS
  exact (support_zero early).csInf_eq

theorem qS_pos (early : Prop) (ε : ℝ) (hε : 0 < ε) : qS early ε = 1 / 5 := by
  unfold qS
  exact (support_positive early ε hε).csInf_eq

/-- Ratio 3 and difference 2/5 for both refits at zero tolerance. -/
theorem first_penalty (early : Prop) :
    qC early 0 / qJ early = 3 ∧ qS early 0 / qJ early = 3 ∧
      qC early 0 - qJ early = 2 / 5 ∧ qS early 0 - qJ early = 2 / 5 := by
  have k : (1 / 5 : ℝ) ≤ 3 / 5 - 66 * 0 := by norm_num
  have k2 : (3 / 5 : ℝ) - 66 * 0 = 3 / 5 := by norm_num
  have hC : qC early 0 = 3 / 5 :=
    (qC_eq early 0 (le_refl 0)).trans ((max_eq_right k).trans k2)
  have hS := qS_zero early
  have hJ := qJ_eq early
  rw [hC, hS, hJ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The capped threshold is 1/165 and is attained. -/
theorem capped_threshold (early : Prop) :
    IsLeast (setOf (fun ε : ℝ => 0 ≤ ε ∧ qC early ε = qJ early)) (1 / 165) := by
  have hJ := qJ_eq early
  have k0 : (0 : ℝ) ≤ 1 / 165 := by norm_num
  have k1 : (3 / 5 : ℝ) - 66 * (1 / 165) ≤ 1 / 5 := by norm_num
  refine ⟨?_, ?_⟩
  · refine (?_ : (0 : ℝ) ≤ 1 / 165 ∧ qC early (1 / 165) = qJ early)
    exact ⟨k0, (qC_eq early (1 / 165) k0).trans ((max_eq_left k1).trans hJ.symm)⟩
  · intro ε h
    have h' : 0 ≤ ε ∧ qC early ε = qJ early := h
    have e : max (1 / 5 : ℝ) (3 / 5 - 66 * ε) = 1 / 5 :=
      (qC_eq early ε h'.1).symm.trans (h'.2.trans hJ)
    have k := le_trans (le_max_right (1 / 5 : ℝ) (3 / 5 - 66 * ε)) (le_of_eq e)
    have r : (1 / 165 : ℝ) ≤ ε := by linarith
    exact r

theorem slackC_eq (early : Prop) : slackC early = 1 / 165 := by
  unfold slackC
  exact (capped_threshold early).csInf_eq

/-- The support threshold is 0 and is not attained. -/
theorem support_threshold (early : Prop) :
    IsGLB (setOf (fun ε : ℝ => 0 ≤ ε ∧ qS early ε = qJ early)) 0 ∧ ¬ (qS early 0 = qJ early) := by
  have hJ := qJ_eq early
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ε h
    have h' : 0 ≤ ε ∧ qS early ε = qJ early := h
    exact h'.1
  · intro b hb
    refine not_lt.mp ?_
    intro hb0
    have h2 : 0 < b / 2 := by linarith
    have hm : b / 2 ∈ setOf (fun ε : ℝ => 0 ≤ ε ∧ qS early ε = qJ early) := by
      refine (?_ : 0 ≤ b / 2 ∧ qS early (b / 2) = qJ early)
      exact ⟨le_of_lt h2, (qS_pos early (b / 2) h2).trans hJ.symm⟩
    have hle : b ≤ b / 2 := hb hm
    linarith
  · intro h
    rw [qS_zero early, hJ] at h
    norm_num at h

theorem slackS_eq (early : Prop) : slackS early = 0 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hm : (1 : ℝ) ∈ setOf (fun ε : ℝ => 0 ≤ ε ∧ qS early ε = qJ early) := by
    refine (?_ : (0 : ℝ) ≤ 1 ∧ qS early 1 = qJ early)
    exact ⟨le_of_lt h1, (qS_pos early 1 h1).trans (qJ_eq early).symm⟩
  unfold slackS
  exact (support_threshold early).1.csInf_eq ⟨1, hm⟩

/-! ### Eligible blank questions in the first experiment
    Endpoint exposure counts replace any enumeration of the 480 A states. -/

/-- Number of the two decoder outputs that are accepted at a state. -/
def expo (r : Bool → Act) (s : St) : ℕ := hit (r true) s + hit (r false) s

theorem hit_le_expo (r : Bool → Act) (s : St) (β : Bool) : hit (r β) s ≤ expo r s := by
  unfold expo
  cases β
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

theorem expo_total (r : Bool → Act) :
    (∑ n : Fin 6 × Bool, expo r (Sum.inr n)) ≤ 2 := by
  have h1 := (cover0 (r true)).2
  have h0 := (cover0 (r false)).2
  unfold expo
  rw [Finset.sum_add_distrib]
  omega

theorem expo_total_real (r : Bool → Act) :
    ∑ n : Fin 6 × Bool, (expo r (Sum.inr n) : ℝ) ≤ 2 := by
  have h := (Nat.cast_le (α := ℝ)).mpr (expo_total r)
  push_cast at h
  linarith

/-- Equality of totals under a pointwise bound forces pointwise equality. -/
theorem sum_tight {K : Type} [Fintype K] (f g : K → ℝ) (h : ∀ k, f k ≤ g k)
    (hs : ∑ k, g k ≤ ∑ k, f k) (k : K) : f k = g k := by
  have one : g k - f k ≤ ∑ j, (g j - f j) :=
    Finset.single_le_sum (f := fun j => g j - f j)
      (fun j _ => sub_nonneg.mpr (h j)) (Finset.mem_univ k)
  have e : ∑ j, g j = (∑ j, f j) + ∑ j, (g j - f j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    linarith
  have hk := h k
  linarith

/-- Equality of weighted averages forces equality at every positive-weight atom. -/
theorem tight (w f g : I → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i)
    (hs : ∑ i, w i * g i ≤ ∑ i, w i * f i) (i : I) (hi : 0 < w i) : f i = g i := by
  have e := sum_tight (fun k => w k * f k) (fun k => w k * g k)
    (fun k => mul_le_mul_of_nonneg_left (h k) (hw k)) hs i
  have e' : w i * f i = w i * g i := e
  refine le_antisymm (h i) ?_
  refine not_lt.mp ?_
  intro hlt
  have d : 0 < g i - f i := by linarith
  have p := mul_pos hi d
  linarith

theorem out_compulsory (P : Policy I) (hP : P.Compulsory) (i : I) (m : Obs) (s : St) :
    P.out i m s = P.decode i m (P.ask i m s) := by
  unfold Policy.out
  exact if_pos (hP i m)

/-- An optimal compulsory policy names each endpoint on a blank with probability 1/6. -/
theorem blank_B (P : Policy I) (n : Fin 6 × Bool) (h : 2 / 3 ≤ P.value (Sum.inr n)) :
    1 / 6 ≤ ∑ i, P.w i * (hit (P.out i none (Sum.inr n)) (Sum.inr n) : ℝ) := by
  rw [value_B] at h
  have hle : ∑ i, P.w i * (2 / 5 * (hit (P.out i none (Sum.inr n)) (Sum.inr n) : ℝ) +
        3 / 5 * (hit (P.out i (some n) (Sum.inr n)) (Sum.inr n) : ℝ)) ≤
      ∑ i, (2 / 5 * (P.w i * (hit (P.out i none (Sum.inr n)) (Sum.inr n) : ℝ)) +
        P.w i * (3 / 5)) := by
    apply Finset.sum_le_sum
    intro i _
    have h1 := (Nat.cast_le (α := ℝ)).mpr
      (hit_le_one (P.out i (some n) (Sum.inr n)) (Sum.inr n))
    rw [Nat.cast_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (P.nonneg i)
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P.total, one_mul] at hle
  linarith

theorem exposure_ge (P : Policy I) (hP : P.Compulsory) (n : Fin 6 × Bool)
    (h : 2 / 3 ≤ P.value (Sum.inr n)) :
    1 / 6 ≤ ∑ i, P.w i * (expo (P.decode i none) (Sum.inr n) : ℝ) := by
  refine le_trans (blank_B P n h) ?_
  apply Finset.sum_le_sum
  intro i _
  refine mul_le_mul_of_nonneg_left ?_ (P.nonneg i)
  rw [out_compulsory P hP i none (Sum.inr n)]
  exact (Nat.cast_le (α := ℝ)).mpr
    (hit_le_expo (P.decode i none) (Sum.inr n) (P.ask i none (Sum.inr n)))

theorem exposure_swap (P : Policy I) :
    ∑ n : Fin 6 × Bool, ∑ i, P.w i * (expo (P.decode i none) (Sum.inr n) : ℝ) =
      ∑ i, P.w i * ∑ n : Fin 6 × Bool, (expo (P.decode i none) (Sum.inr n) : ℝ) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem exposure_sum (P : Policy I) :
    ∑ n : Fin 6 × Bool, ∑ i, P.w i * (expo (P.decode i none) (Sum.inr n) : ℝ) ≤ 2 := by
  rw [exposure_swap P]
  exact mix_le P.w (fun i => ∑ n : Fin 6 × Bool, (expo (P.decode i none) (Sum.inr n) : ℝ)) 2
    P.nonneg P.total (fun i => expo_total_real (P.decode i none))

/-- Twelve lower bounds of 1/6 meet a total of two output positions. -/
theorem exposure_eq (P : Policy I) (hP : P.Compulsory) (he : ∀ s, 2 / 3 ≤ P.value s)
    (n : Fin 6 × Bool) :
    ∑ i, P.w i * (expo (P.decode i none) (Sum.inr n) : ℝ) = 1 / 6 := by
  have lo : ∀ k : Fin 6 × Bool,
      1 / 6 ≤ ∑ i, P.w i * (expo (P.decode i none) (Sum.inr k) : ℝ) :=
    fun k => exposure_ge P hP k (he (Sum.inr k))
  have up := exposure_sum P
  have hs : ∑ k : Fin 6 × Bool, ∑ i, P.w i * (expo (P.decode i none) (Sum.inr k) : ℝ) ≤
      ∑ _k : Fin 6 × Bool, (1 / 6 : ℝ) := by
    have c := constB (1 / 6)
    linarith
  exact (sum_tight (fun _ : Fin 6 × Bool => (1 / 6 : ℝ))
    (fun k : Fin 6 × Bool => ∑ i, P.w i * (expo (P.decode i none) (Sum.inr k) : ℝ))
    lo hs n).symm

theorem plan_total (P : Policy I) (hP : P.Compulsory) (he : ∀ s, 2 / 3 ≤ P.value s)
    (i : I) (hi : 0 < P.w i) :
    ∑ n : Fin 6 × Bool, (expo (P.decode i none) (Sum.inr n) : ℝ) = 2 := by
  have h1 : ∑ k, P.w k * (2 : ℝ) = 2 := by
    rw [← Finset.sum_mul, P.total, one_mul]
  have h2 : ∑ n : Fin 6 × Bool, ∑ k, P.w k * (expo (P.decode k none) (Sum.inr n) : ℝ) =
      ∑ _n : Fin 6 × Bool, (1 / 6 : ℝ) :=
    Finset.sum_congr rfl (fun n _ => exposure_eq P hP he n)
  rw [exposure_swap P, constB] at h2
  have hs : ∑ k, P.w k * (2 : ℝ) ≤
      ∑ k, P.w k * ∑ n : Fin 6 × Bool, (expo (P.decode k none) (Sum.inr n) : ℝ) := by
    linarith
  exact tight P.w (fun k => ∑ n : Fin 6 × Bool, (expo (P.decode k none) (Sum.inr n) : ℝ))
    (fun _ => 2) P.nonneg (fun k => expo_total_real (P.decode k none)) hs i hi

theorem act_cases (x : Act) :
    (∃ b : Bool, x = Sum.inl b) ∨ ∃ z : Fin 6 × Bool, x = Sum.inr z := by
  rcases x with b | z
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr ⟨z, rfl⟩

theorem endpoint_outputs (r : Bool → Act)
    (h : ∑ n : Fin 6 × Bool, (expo r (Sum.inr n) : ℝ) = 2) :
    ∃ z y : Fin 6 × Bool, r true = Sum.inr z ∧ r false = Sum.inr y := by
  have hc : ((∑ n : Fin 6 × Bool, expo r (Sum.inr n) : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hN : ∑ n : Fin 6 × Bool, expo r (Sum.inr n) = 2 := Nat.cast_inj.mp hc
  have h1 := (cover0 (r true)).2
  have h0 := (cover0 (r false)).2
  unfold expo at hN
  rw [Finset.sum_add_distrib] at hN
  rcases act_cases (r true) with ⟨b, e1⟩ | ⟨z, e1⟩
  · exfalso
    rw [e1, yB_none] at hN
    omega
  · rcases act_cases (r false) with ⟨c, e0⟩ | ⟨y, e0⟩
    · exfalso
      rw [e0, yB_none] at hN
      omega
    · exact ⟨z, y, e1, e0⟩

/-- Every positive-weight plan decodes blanks to two endpoint actions. -/
theorem plan_outputs (P : Policy I) (hP : P.Compulsory) (he : ∀ s, 2 / 3 ≤ P.value s)
    (i : I) (hi : 0 < P.w i) :
    ∃ z y : Fin 6 × Bool, P.decode i none true = Sum.inr z ∧
      P.decode i none false = Sum.inr y :=
  endpoint_outputs (P.decode i none) (plan_total P hP he i hi)

theorem endpoint_split (z : Fin 6 × Bool) (a : Loc) :
    ∑ n : Fin 6 × Bool, (hit (Sum.inr n) (Sum.inl a) : ℝ) *
      (hit (Sum.inr z) (Sum.inr n) : ℝ) = (hit (Sum.inr z) (Sum.inl a) : ℝ) := by
  rw [Finset.sum_eq_single z]
  · have h : hit (Sum.inr z) (Sum.inr z) = 1 := by simp [hit, acc]
    rw [h, Nat.cast_one, mul_one]
  · intro n _ hn
    have hne : z ≠ n := Ne.symm hn
    have h : hit (Sum.inr z) (Sum.inr n) = 0 := by simp [hit, acc, hne]
    rw [h, Nat.cast_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ z) h

/-- Exposure at an A state is the exposure of its acceptable endpoints. -/
theorem expo_split (r : Bool → Act) (z y : Fin 6 × Bool) (hz : r true = Sum.inr z)
    (hy : r false = Sum.inr y) (a : Loc) :
    (expo r (Sum.inl a) : ℝ) =
      ∑ n : Fin 6 × Bool, (hit (Sum.inr n) (Sum.inl a) : ℝ) * (expo r (Sum.inr n) : ℝ) := by
  have h1 := endpoint_split z a
  have h2 := endpoint_split y a
  unfold expo
  rw [hz, hy]
  simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
  linarith

/-- Each A state accepts exactly four endpoints. -/
theorem degree_A (a : Loc) :
    ∑ n : Fin 6 × Bool, (hit (Sum.inr n) (Sum.inl a) : ℝ) = 4 := by
  have hK : a.2.1.1.card = 4 := a.2.1.2
  have hs : ∑ i : Fin 6, (if i ∈ a.2.1.1 then (1 : ℝ) else 0) = 4 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hK]
    norm_num
  refine Eq.trans ?_ hs
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  exact flip_hit_real i a false

theorem exposure_A (P : Policy I) (hP : P.Compulsory) (he : ∀ s, 2 / 3 ≤ P.value s)
    (a : Loc) :
    ∑ i, P.w i * (expo (P.decode i none) (Sum.inl a) : ℝ) = 2 / 3 := by
  have e1 : ∀ i, P.w i * (expo (P.decode i none) (Sum.inl a) : ℝ) =
      ∑ n : Fin 6 × Bool, (hit (Sum.inr n) (Sum.inl a) : ℝ) *
        (P.w i * (expo (P.decode i none) (Sum.inr n) : ℝ)) := by
    intro i
    rcases (P.nonneg i).eq_or_lt with h0 | h0
    · have hw : P.w i = 0 := h0.symm
      simp [hw]
    · obtain ⟨z, y, hz, hy⟩ := plan_outputs P hP he i h0
      rw [expo_split (P.decode i none) z y hz hy a, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      exact mul_left_comm _ _ _
  have e2 : ∑ i, P.w i * (expo (P.decode i none) (Sum.inl a) : ℝ) =
      ∑ n : Fin 6 × Bool, (hit (Sum.inr n) (Sum.inl a) : ℝ) *
        ∑ i, P.w i * (expo (P.decode i none) (Sum.inr n) : ℝ) := by
    refine (Finset.sum_congr rfl (fun i _ => e1 i)).trans ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have e3 : ∑ n : Fin 6 × Bool, (hit (Sum.inr n) (Sum.inl a) : ℝ) *
        ∑ i, P.w i * (expo (P.decode i none) (Sum.inr n) : ℝ) =
      ∑ n : Fin 6 × Bool, (hit (Sum.inr n) (Sum.inl a) : ℝ) * (1 / 6) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [exposure_eq P hP he n]
  have e4 : ∑ n : Fin 6 × Bool, (hit (Sum.inr n) (Sum.inl a) : ℝ) * (1 / 6) =
      4 * (1 / 6) := by
    rw [← Finset.sum_mul, degree_A a]
  rw [e2, e3, e4]
  norm_num

/-- On a blank, every positive-weight plan succeeds as often as its outputs are accepted. -/
theorem plan_tight (P : Policy I) (hP : P.Compulsory) (he : ∀ s, 2 / 3 ≤ P.value s)
    (i : I) (hi : 0 < P.w i) (s : St) :
    hit (P.decode i none (P.ask i none s)) s = expo (P.decode i none) s := by
  have hs : ∑ k, P.w k * (expo (P.decode k none) s : ℝ) ≤
      ∑ k, P.w k * (hit (P.decode k none (P.ask k none s)) s : ℝ) := by
    rcases s with a | n
    · have h1 := he (Sum.inl a)
      have h2 := exposure_A P hP he a
      rw [value_A] at h1
      simp only [out_compulsory P hP] at h1
      linarith
    · have h1 := blank_B P n (he (Sum.inr n))
      have h2 := exposure_eq P hP he n
      simp only [out_compulsory P hP] at h1
      linarith
  have h : (hit (P.decode i none (P.ask i none s)) s : ℝ) =
      (expo (P.decode i none) s : ℝ) :=
    tight P.w (fun k => (hit (P.decode k none (P.ask k none s)) s : ℝ))
      (fun k => (expo (P.decode k none) s : ℝ)) P.nonneg
      (fun k => (Nat.cast_le (α := ℝ)).mpr
        (hit_le_expo (P.decode k none) s (P.ask k none s)))
      hs i hi
  exact Nat.cast_inj.mp h

/-! Structure of a plan for which success equals exposure at every state. -/

/-- Q reports the endpoint bit of pair j up to the flip o, on every A state whose set
    contains j and on both B states of pair j. Other states are unrestricted. -/
def Oriented (j : Fin 6) (o : Bool) (Q : St → Bool) : Prop :=
  (∀ (a : Loc) (h : j ∈ a.2.1.1), Q (Sum.inl a) = turn o (a.2.2 ⟨j, h⟩)) ∧
    ∀ c : Bool, Q (Sum.inr (j, c)) = turn o c

/-- Q is a matched question for pair j with some common flip. -/
def MatchedTo (j : Fin 6) (Q : St → Bool) : Prop := ∃ o : Bool, Oriented j o Q

theorem common_face (i j : Fin 6) :
    ∃ k : Fin 3, i ∈ (face k).1 ∧ j ∈ (face k).1 := by
  have h : ∀ (n : ℕ) (_ : n < 3), i.val / 2 ≠ n → j.val / 2 ≠ n →
      ∃ k : Fin 3, i ∈ (face k).1 ∧ j ∈ (face k).1 := by
    intro n hn h1 h2
    exact ⟨⟨n, hn⟩, (mem_face ⟨n, hn⟩ i).mpr h1, (mem_face ⟨n, hn⟩ j).mpr h2⟩
  by_cases a0 : i.val / 2 = 0 ∨ j.val / 2 = 0
  · by_cases a1 : i.val / 2 = 1 ∨ j.val / 2 = 1
    · exact h 2 (by omega) (by omega) (by omega)
    · exact h 1 (by omega) (by omega) (by omega)
  · exact h 0 (by omega) (by omega) (by omega)

/-- An A state on face k whose endpoint bit is c at index j and d elsewhere. -/
def pairState (k : Fin 3) (j : Fin 6) (c d : Bool) : Loc :=
  (false, ⟨face k, fun x => if x.1 = j then c else d⟩)

theorem hit_active (j : Fin 6) (c : Bool) (a : Loc) (h : j ∈ a.2.1.1) :
    hit (Sum.inr (j, c)) (Sum.inl a) = if a.2.2 ⟨j, h⟩ = c then 1 else 0 := by
  simp [hit, acc, h]

theorem hit_active_eq (j : Fin 6) (c : Bool) (a : Loc) (h : j ∈ a.2.1.1)
    (hv : a.2.2 ⟨j, h⟩ = c) : hit (Sum.inr (j, c)) (Sum.inl a) = 1 := by
  rw [hit_active j c a h]
  exact if_pos hv

theorem hit_inactive (j : Fin 6) (c : Bool) (a : Loc) (h : ¬ j ∈ a.2.1.1) :
    hit (Sum.inr (j, c)) (Sum.inl a) = 0 := by
  simp [hit, acc, h]

theorem hit_end (j : Fin 6) (c b : Bool) :
    hit (Sum.inr (j, c)) (Sum.inr (j, b)) = if c = b then 1 else 0 := by
  cases c <;> cases b <;> simp [hit, acc]

theorem hit_other (j i : Fin 6) (c b : Bool) (h : ¬ j = i) :
    hit (Sum.inr (j, c)) (Sum.inr (i, b)) = 0 := by
  simp [hit, acc, h]

theorem turn_false (d : Bool) : turn d false = d := by
  cases d <;> rfl

theorem turn_true (d : Bool) : turn d true = turn true d := by
  cases d <;> rfl

theorem turn_ne (o : Bool) : ¬ turn o true = turn o false := by
  cases o <;> simp [turn]

theorem turn_cover (e o : Bool) : (if e = turn o true then (1 : ℕ) else 0) +
    (if e = turn o false then (1 : ℕ) else 0) = 1 := by
  cases e <;> cases o <;> simp [turn]

theorem turn_cover_end (o b : Bool) : (if turn o true = b then (1 : ℕ) else 0) +
    (if turn o false = b then (1 : ℕ) else 0) = 1 := by
  cases o <;> cases b <;> simp [turn]

theorem expo_active (r : Bool → Act) (j : Fin 6) (o : Bool)
    (hr : ∀ β : Bool, r β = Sum.inr (j, turn o β)) (a : Loc) (ha : j ∈ a.2.1.1) :
    expo r (Sum.inl a) = 1 := by
  unfold expo
  rw [hr true, hr false, hit_active j (turn o true) a ha, hit_active j (turn o false) a ha]
  exact turn_cover (a.2.2 ⟨j, ha⟩) o

theorem expo_end (r : Bool → Act) (j : Fin 6) (o : Bool)
    (hr : ∀ β : Bool, r β = Sum.inr (j, turn o β)) (b : Bool) :
    expo r (Sum.inr (j, b)) = 1 := by
  unfold expo
  rw [hr true, hr false, hit_end j (turn o true) b, hit_end j (turn o false) b]
  exact turn_cover_end o b

theorem expo_absent (r : Bool → Act) (k j : Fin 6) (o : Bool)
    (hr : ∀ β : Bool, r β = Sum.inr (k, turn o β)) (hk : ¬ k = j) (b : Bool) :
    expo r (Sum.inr (j, b)) = 0 := by
  have h1 := hit_other k j (turn o true) b hk
  have h0 := hit_other k j (turn o false) b hk
  unfold expo
  rw [hr true, hr false]
  omega

/-- Endpoints with different indices are both accepted at some A state, which is wasteful. -/
theorem pair_index (r : Bool → Act) (Q : St → Bool) (j i : Fin 6) (c d : Bool)
    (hz : r true = Sum.inr (j, c)) (hy : r false = Sum.inr (i, d))
    (h : ∀ s, hit (r (Q s)) s = expo r s) : i = j := by
  by_cases hij : i = j
  · exact hij
  · exfalso
    obtain ⟨k, hj, hi⟩ := common_face j i
    have v1 : (if j = j then c else d) = c := if_pos rfl
    have v2 : (if i = j then c else d) = d := if_neg hij
    have e1 : hit (Sum.inr (j, c)) (Sum.inl (pairState k j c d)) = 1 :=
      hit_active_eq j c (pairState k j c d) hj v1
    have e2 : hit (Sum.inr (i, d)) (Sum.inl (pairState k j c d)) = 1 :=
      hit_active_eq i d (pairState k j c d) hi v2
    have t := h (Sum.inl (pairState k j c d))
    have u := hit_le_one (r (Q (Sum.inl (pairState k j c d)))) (Sum.inl (pairState k j c d))
    unfold expo at t
    rw [hz, hy, e1, e2] at t
    omega

theorem tight_matched (r : Bool → Act) (Q : St → Bool) (z y : Fin 6 × Bool)
    (hz : r true = Sum.inr z) (hy : r false = Sum.inr y)
    (h : ∀ s, hit (r (Q s)) s = expo r s) :
    ∃ (j : Fin 6) (o : Bool), (∀ β : Bool, r β = Sum.inr (j, turn o β)) ∧
      Oriented j o Q := by
  obtain ⟨j, c⟩ := z
  obtain ⟨i, d⟩ := y
  have hij : i = j := pair_index r Q j i c d hz hy h
  rw [hij] at hy
  have hcd : c = turn true d := by
    refine turn_of_ne d c ?_
    intro hc
    have e : hit (Sum.inr (j, c)) (Sum.inr (j, c)) = 1 := by simp [hit, acc]
    have t := h (Sum.inr (j, c))
    have u := hit_le_one (r (Q (Sum.inr (j, c)))) (Sum.inr (j, c))
    unfold expo at t
    rw [hz, hy, ← hc, e] at t
    omega
  have hr : ∀ β : Bool, r β = Sum.inr (j, turn d β) := by
    intro β
    cases β
    · rw [turn_false]
      exact hy
    · rw [turn_true, ← hcd]
      exact hz
  have ho : Oriented j d Q := by
    refine ⟨?_, ?_⟩
    · intro a ha
      have t := h (Sum.inl a)
      rw [expo_active r j d hr a ha, hr (Q (Sum.inl a)),
        hit_active j (turn d (Q (Sum.inl a))) a ha] at t
      have e : a.2.2 ⟨j, ha⟩ = turn d (Q (Sum.inl a)) := by
        by_cases k : a.2.2 ⟨j, ha⟩ = turn d (Q (Sum.inl a))
        · exact k
        · exfalso
          rw [if_neg k] at t
          omega
      rw [e, turn_turn]
    · intro b
      have t := h (Sum.inr (j, b))
      rw [expo_end r j d hr b, hr (Q (Sum.inr (j, b))),
        hit_end j (turn d (Q (Sum.inr (j, b)))) b] at t
      have e : turn d (Q (Sum.inr (j, b))) = b := by
        by_cases k : turn d (Q (Sum.inr (j, b))) = b
        · exact k
        · exfalso
          rw [if_neg k] at t
          omega
      have e' := congrArg (turn d) e
      rw [turn_turn] at e'
      exact e'
  exact ⟨j, d, hr, ho⟩

/-- Every positive-weight plan of an optimal compulsory policy asks a matched question on
    the blank and decodes it with the same flip. -/
theorem plan_matched (P : Policy I) (hP : P.Compulsory) (he : ∀ s, 2 / 3 ≤ P.value s)
    (i : I) (hi : 0 < P.w i) :
    ∃ (j : Fin 6) (o : Bool), (∀ β : Bool, P.decode i none β = Sum.inr (j, turn o β)) ∧
      Oriented j o (P.ask i none) := by
  obtain ⟨z, y, hz, hy⟩ := plan_outputs P hP he i hi
  exact tight_matched (P.decode i none) (P.ask i none) z y hz hy (plan_tight P hP he i hi)

/-- A question is matched to at most one pair. -/
theorem oriented_unique (Q : St → Bool) (j i : Fin 6) (o p : Bool)
    (hj : Oriented j o Q) (hi : Oriented i p Q) : i = j := by
  by_cases hij : i = j
  · exact hij
  · exfalso
    obtain ⟨k, mj, mi⟩ := common_face j i
    have key : ∀ c d : Bool, turn o c = turn p d := by
      intro c d
      have v1 : (if j = j then c else d) = c := if_pos rfl
      have v2 : (if i = j then c else d) = d := if_neg hij
      have h1 : Q (Sum.inl (pairState k j c d)) = turn o c :=
        (hj.1 (pairState k j c d) mj).trans (congrArg (turn o) v1)
      have h2 : Q (Sum.inl (pairState k j c d)) = turn p d :=
        (hi.1 (pairState k j c d) mi).trans (congrArg (turn p) v2)
      exact h1.symm.trans h2
    exact turn_ne o ((key true false).trans (key false false).symm)

/-- Total weight of the plans whose blank question is matched to pair j. -/
noncomputable def pairMass (P : Policy I) (j : Fin 6) : ℝ :=
  ∑ i, @ite ℝ (MatchedTo j (P.ask i none))
    (Classical.propDecidable (MatchedTo j (P.ask i none))) (P.w i) 0

theorem pair_mass (P : Policy I) (hP : P.Compulsory) (he : ∀ s, 2 / 3 ≤ P.value s)
    (j : Fin 6) : pairMass P j = 1 / 6 := by
  unfold pairMass
  refine Eq.trans ?_ (exposure_eq P hP he (j, true))
  apply Finset.sum_congr rfl
  intro i _
  rcases (P.nonneg i).eq_or_lt with h0 | h0
  · have hw : P.w i = 0 := h0.symm
    simp [hw]
  · obtain ⟨k, o, hr, ho⟩ := plan_matched P hP he i h0
    by_cases hk : k = j
    · rw [hk] at hr ho
      have hm : MatchedTo j (P.ask i none) := ⟨o, ho⟩
      rw [if_pos hm, expo_end (P.decode i none) j o hr true, Nat.cast_one, mul_one]
    · have hn : ¬ MatchedTo j (P.ask i none) := by
        intro hm
        obtain ⟨p, hp⟩ := hm
        exact hk (oriented_unique (P.ask i none) j k p o hp ho)
      rw [if_neg hn, expo_absent (P.decode i none) k j o hr hk true, Nat.cast_zero, mul_zero]

theorem qmass_witness {K X : Type} [Fintype K] (v : K → ℝ) (hv : ∀ k, 0 ≤ v k)
    (f : K → X) (x : X) (h : 0 < qmass v f x) : ∃ k, f k = x ∧ 0 < v k := by
  by_cases hn : ∃ k, f k = x ∧ 0 < v k
  · exact hn
  · exfalso
    have hz : qmass v f x = 0 := by
      unfold qmass
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : f k = x
      · rw [if_pos hk]
        rcases (hv k).eq_or_lt with h0 | h0
        · exact h0.symm
        · exact (hn ⟨k, hk, h0⟩).elim
      · exact if_neg hk
    rw [hz] at h
    exact lt_irrefl 0 h

theorem eligible_matched (P : Policy I) (hP : P.Compulsory) (he : ∀ s, 2 / 3 ≤ P.value s)
    (Q : St → Bool) (hQ : 0 < qmass P.w (fun i => P.ask i none) Q) :
    ∃ j : Fin 6, MatchedTo j Q := by
  obtain ⟨i, hi, hw⟩ := qmass_witness P.w P.nonneg (fun i => P.ask i none) Q hQ
  obtain ⟨j, o, _, ho⟩ := plan_matched P hP he i hw
  have hi' : P.ask i none = Q := hi
  rw [hi'] at ho
  exact ⟨j, o, ho⟩

/-- Structure of every exactly optimal compulsory lottery on the blank. -/
theorem eligible_lottery (P : Policy I) (hP : P.Compulsory)
    (he : ∀ s, 2 / 3 ≤ P.value s) :
    (∀ Q : St → Bool, 0 < qmass P.w (fun i => P.ask i none) Q →
      ∃ j : Fin 6, MatchedTo j Q) ∧ ∀ j : Fin 6, pairMass P j = 1 / 6 :=
  ⟨fun Q hQ => eligible_matched P hP he Q hQ, fun j => pair_mass P hP he j⟩

/-! Converse. Any matched question can take its position in the uniform lottery. -/

theorem oriented_hit (j : Fin 6) (o : Bool) (Q : St → Bool) (h : Oriented j o Q) (s : St) :
    hit (Sum.inr (j, turn o (Q s))) s = hit (Sum.inr (j, matched j s)) s := by
  rcases s with a | n
  · by_cases ha : j ∈ a.2.1.1
    · have e : matched j (Sum.inl a) = a.2.2 ⟨j, ha⟩ := by simp [matched, ha]
      rw [h.1 a ha, turn_turn, e]
    · exact (hit_inactive j (turn o (Q (Sum.inl a))) a ha).trans
        (hit_inactive j (matched j (Sum.inl a)) a ha).symm
  · obtain ⟨i, c⟩ := n
    by_cases hi : i = j
    · have m : matched j (Sum.inr (j, c)) = c := rfl
      rw [hi, h.2 c, turn_turn, m]
    · have hne : ¬ j = i := fun e => hi e.symm
      exact (hit_other j i (turn o (Q (Sum.inr (i, c)))) c hne).trans
        (hit_other j i (matched j (Sum.inr (i, c))) c hne).symm

/-- The uniform optimal lottery with the question of pair j replaced by Q. -/
noncomputable def swapped (j : Fin 6) (o : Bool) (Q : St → Bool) : Policy (Fin 6) :=
  Policy.mk best.w best.nonneg best.total (fun i _ => if i = j then Q else matched i)
    (fun _ _ => true) (fun _ _ => Sum.inl false)
    (fun i m β => follow (Sum.inr (i, if i = j then turn o β else β)) m)

theorem swapped_early (j : Fin 6) (o : Bool) (Q : St → Bool) : (swapped j o Q).Early :=
  ⟨fun i => if i = j then Q else matched i, fun _ _ => rfl⟩

theorem swapped_compulsory (j : Fin 6) (o : Bool) (Q : St → Bool) :
    (swapped j o Q).Compulsory := fun _ _ => rfl

theorem swapped_hit (j : Fin 6) (o : Bool) (Q : St → Bool) (h : Oriented j o Q)
    (i : Fin 6) (m : Obs) (s : St) :
    hit ((swapped j o Q).out i m s) s = hit (best.out i m s) s := by
  rcases m with _ | n
  · refine (?_ : hit (Sum.inr (i, if i = j then turn o ((if i = j then Q else matched i) s)
        else (if i = j then Q else matched i) s)) s = hit (Sum.inr (i, matched i s)) s)
    by_cases hi : i = j
    · rw [if_pos hi, if_pos hi, hi]
      exact oriented_hit j o Q h s
    · rw [if_neg hi, if_neg hi]
  · exact (rfl : hit (Sum.inr n) s = hit (Sum.inr n) s)

theorem swapped_value (j : Fin 6) (o : Bool) (Q : St → Bool) (h : Oriented j o Q) (s : St) :
    (swapped j o Q).value s = 2 / 3 := by
  refine Eq.trans ?_ (best_value s)
  unfold Policy.value
  apply Finset.sum_congr rfl
  intro i _
  have e : ∑ m, freeLaw s m * (hit ((swapped j o Q).out i m s) s : ℝ) =
      ∑ m, freeLaw s m * (hit (best.out i m s) s : ℝ) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [swapped_hit j o Q h i m s]
  exact congrArg (fun x : ℝ => best.w i * x) e

theorem swapped_mass (j : Fin 6) (o : Bool) (Q : St → Bool) :
    0 < qmass (swapped j o Q).w (fun k => (swapped j o Q).ask k none) Q := by
  have hq : (swapped j o Q).ask j none = Q := by
    refine (?_ : (if j = j then Q else matched j) = Q)
    exact if_pos rfl
  have hw : 0 < (swapped j o Q).w j := by
    refine (?_ : (0 : ℝ) < 1 / 6)
    norm_num
  have hp : 0 < qmass (swapped j o Q).w (fun k => (swapped j o Q).ask k none)
      ((swapped j o Q).ask j none) :=
    qmass_pos (swapped j o Q).w (swapped j o Q).nonneg
      (fun k => (swapped j o Q).ask k none) j hw
  rw [hq] at hp
  exact hp

/-- Q has positive probability on the blank under some exactly optimal compulsory lottery.
    A true first argument selects the early model and a false one the adaptive model. -/
def EligibleBlank (early : Prop) (Q : St → Bool) : Prop :=
  ∃ I : Type, ∃ _ : Fintype I, ∃ P : Policy I,
    P.Compulsory ∧ (early → P.Early) ∧ (∀ s, 2 / 3 ≤ P.value s) ∧
      0 < qmass P.w (fun i => P.ask i none) Q

/-- Exact characterization of eligible blank questions, identical in both sampling models. -/
theorem eligible_blank_iff (early : Prop) (Q : St → Bool) :
    EligibleBlank early Q ↔ ∃ j : Fin 6, MatchedTo j Q := by
  constructor
  · intro h
    obtain ⟨I, inst, P, hP, _, he, hQ⟩ := h
    exact eligible_matched P hP he Q hQ
  · intro h
    obtain ⟨j, o, ho⟩ := h
    exact ⟨_, _, swapped j o Q, swapped_compulsory j o Q, fun _ => swapped_early j o Q,
      fun s => le_of_eq (swapped_value j o Q ho s).symm, swapped_mass j o Q⟩

end QuestionCommitment
/-! ### General finite experiments
    States, actions and observations range over arbitrary finite types and the observation law
    is an explicit kernel. A policy is a finite lottery over complete deterministic plans.
    Pushing any such lottery forward to the finite type of plans preserves every statewise
    success, purchase probability and question mass. Compactness of the resulting simplex
    gives attainment of x, F and the three costs, for both sampling models. -/
namespace FiniteCommitment

/-- acc u s says that action u is acceptable at s, and law s is the free observation law. -/
structure Experiment (S U M : Type) [Fintype M] where
  acc : U → S → Bool
  acceptable : ∀ s, ∃ u, acc u s = true
  law : S → M → ℝ
  nonneg : ∀ s m, 0 ≤ law s m
  total : ∀ s, ∑ m, law s m = 1

/-- At each observation a plan fixes a question, a purchase decision, an unpaid action and
    a decoder for the purchased answer. -/
abbrev Plan (S U M : Type) := M → (S → Bool) × Bool × U × (Bool → U)

structure Policy (S U M I : Type) [Fintype I] where
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  plan : I → Plan S U M

variable {S U M I J : Type}

def planOut (p : Plan S U M) (m : M) (s : S) : U :=
  if (p m).2.1 then (p m).2.2.2 ((p m).1 s) else (p m).2.2.1

noncomputable def planValue [Fintype M] (E : Experiment S U M) (s : S) (p : Plan S U M) : ℝ :=
  ∑ m, E.law s m * (if E.acc (planOut p m s) s then (1 : ℝ) else 0)

noncomputable def planCost [Fintype M] (E : Experiment S U M) (s : S) (p : Plan S U M) : ℝ :=
  ∑ m, E.law s m * (if (p m).2.1 then (1 : ℝ) else 0)

/-- Indicator that a plan samples question Q at observation m. -/
noncomputable def asksOne (m : M) (Q : S → Bool) (p : Plan S U M) : ℝ :=
  @ite ℝ ((p m).1 = Q) (Classical.propDecidable ((p m).1 = Q)) 1 0

/-- Indicator that a plan samples and purchases question Q at observation m. -/
noncomputable def paysOne (m : M) (Q : S → Bool) (p : Plan S U M) : ℝ :=
  if (p m).2.1 then asksOne m Q p else 0

noncomputable def Policy.mean [Fintype I] (P : Policy S U M I) (g : Plan S U M → ℝ) : ℝ :=
  ∑ i, P.w i * g (P.plan i)

/-- Statewise probability of an acceptable action. -/
noncomputable def Policy.value [Fintype M] [Fintype I] (P : Policy S U M I)
    (E : Experiment S U M) (s : S) : ℝ := P.mean (planValue E s)

/-- Statewise purchase probability. -/
noncomputable def Policy.cost [Fintype M] [Fintype I] (P : Policy S U M I)
    (E : Experiment S U M) (s : S) : ℝ := P.mean (planCost E s)

noncomputable def Policy.asked [Fintype I] (P : Policy S U M I) (m : M) (Q : S → Bool) : ℝ :=
  P.mean (asksOne m Q)

noncomputable def Policy.paid [Fintype I] (P : Policy S U M I) (m : M) (Q : S → Bool) : ℝ :=
  P.mean (paysOne m Q)

/-- Every positive-weight plan belongs to the class C. -/
def Policy.On [Fintype I] (P : Policy S U M I) (C : Plan S U M → Prop) : Prop :=
  ∀ i, 0 < P.w i → C (P.plan i)

/-- The sampled question does not depend on the observation. -/
def SingleQuestion (p : Plan S U M) : Prop := ∃ q : S → Bool, ∀ m, (p m).1 = q

/-- A true first argument selects the early model and a false one the adaptive model. -/
def Timing (early : Prop) (p : Plan S U M) : Prop := early → SingleQuestion p

/-- Plans that never purchase. -/
def Idle (early : Prop) (p : Plan S U M) : Prop :=
  Timing early p ∧ ∀ m, (p m).2.1 = false

/-- Plans that always purchase. -/
def Forced (early : Prop) (p : Plan S U M) : Prop :=
  Timing early p ∧ ∀ m, (p m).2.1 = true

/-! Elementary bounds -/

theorem ind_bounds (c : Bool) :
    0 ≤ (if c then (1 : ℝ) else 0) ∧ (if c then (1 : ℝ) else 0) ≤ 1 := by
  cases c
  · simp
  · simp

theorem avg_bounds [Fintype M] (E : Experiment S U M) (s : S) (f : M → ℝ)
    (h : ∀ m, 0 ≤ f m ∧ f m ≤ 1) :
    0 ≤ ∑ m, E.law s m * f m ∧ ∑ m, E.law s m * f m ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun m _ => mul_nonneg (E.nonneg s m) (h m).1)
  · have h2 : ∑ m, E.law s m * f m ≤ ∑ m, E.law s m :=
      Finset.sum_le_sum (fun m _ => mul_le_of_le_one_right (E.nonneg s m) (h m).2)
    exact le_trans h2 (le_of_eq (E.total s))

theorem planValue_bounds [Fintype M] (E : Experiment S U M) (s : S) (p : Plan S U M) :
    0 ≤ planValue E s p ∧ planValue E s p ≤ 1 := by
  unfold planValue
  exact avg_bounds E s _ (fun m => ind_bounds _)

theorem planCost_bounds [Fintype M] (E : Experiment S U M) (s : S) (p : Plan S U M) :
    0 ≤ planCost E s p ∧ planCost E s p ≤ 1 := by
  unfold planCost
  exact avg_bounds E s _ (fun m => ind_bounds _)

theorem mean_bounds [Fintype I] (P : Policy S U M I) (g : Plan S U M → ℝ)
    (h : ∀ p, 0 ≤ g p ∧ g p ≤ 1) : 0 ≤ P.mean g ∧ P.mean g ≤ 1 := by
  unfold Policy.mean
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (P.nonneg i) (h (P.plan i)).1)
  · have h2 : ∑ i, P.w i * g (P.plan i) ≤ ∑ i, P.w i :=
      Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (P.nonneg i) (h (P.plan i)).2)
    exact le_trans h2 (le_of_eq P.total)

theorem value_bounds [Fintype M] [Fintype I] (P : Policy S U M I) (E : Experiment S U M)
    (s : S) : 0 ≤ P.value E s ∧ P.value E s ≤ 1 :=
  mean_bounds P (planValue E s) (planValue_bounds E s)

theorem cost_bounds [Fintype M] [Fintype I] (P : Policy S U M I) (E : Experiment S U M)
    (s : S) : 0 ≤ P.cost E s ∧ P.cost E s ≤ 1 :=
  mean_bounds P (planCost E s) (planCost_bounds E s)

theorem mean_mono [Fintype I] (P : Policy S U M I) (f g : Plan S U M → ℝ)
    (h : ∀ p, f p ≤ g p) : P.mean f ≤ P.mean g := by
  unfold Policy.mean
  exact Finset.sum_le_sum
    (fun i _ => mul_le_mul_of_nonneg_left (h (P.plan i)) (P.nonneg i))

theorem mean_congr [Fintype I] (P : Policy S U M I) (f g : Plan S U M → ℝ)
    (h : ∀ i, 0 < P.w i → f (P.plan i) = g (P.plan i)) : P.mean f = P.mean g := by
  unfold Policy.mean
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases lt_or_eq_of_le (P.nonneg i) with hi | hi
  · rw [h i hi]
  · rw [← hi, zero_mul, zero_mul]

theorem mean_zero [Fintype I] (P : Policy S U M I) (g : Plan S U M → ℝ)
    (h : ∀ i, 0 < P.w i → g (P.plan i) = 0) : P.mean g = 0 := by
  have h2 : P.mean g = P.mean (fun _ => (0 : ℝ)) := mean_congr P g (fun _ => 0) h
  rw [h2]
  unfold Policy.mean
  simp

theorem asksOne_self (m : M) (p : Plan S U M) : asksOne m (p m).1 p = 1 := by
  simp [asksOne]

theorem asksOne_ne (m : M) (Q : S → Bool) (p : Plan S U M) (h : ¬ (p m).1 = Q) :
    asksOne m Q p = 0 := by
  simp [asksOne, h]

theorem asksOne_nonneg (m : M) (Q : S → Bool) (p : Plan S U M) : 0 ≤ asksOne m Q p := by
  by_cases h : (p m).1 = Q
  · rw [← h, asksOne_self]
    exact zero_le_one
  · rw [asksOne_ne m Q p h]

theorem paysOne_self (m : M) (p : Plan S U M) (hb : (p m).2.1 = true) :
    paysOne m (p m).1 p = 1 := by
  simp [paysOne, asksOne_self, hb]

theorem paysOne_nonneg (m : M) (Q : S → Bool) (p : Plan S U M) : 0 ≤ paysOne m Q p := by
  unfold paysOne
  split
  · exact asksOne_nonneg m Q p
  · exact le_refl 0

theorem paysOne_le (m : M) (Q : S → Bool) (p : Plan S U M) :
    paysOne m Q p ≤ asksOne m Q p := by
  unfold paysOne
  split
  · exact le_refl _
  · exact asksOne_nonneg m Q p

theorem asked_nonneg [Fintype I] (P : Policy S U M I) (m : M) (Q : S → Bool) :
    0 ≤ P.asked m Q := by
  unfold Policy.asked Policy.mean
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (P.nonneg i) (asksOne_nonneg m Q (P.plan i)))

theorem asked_pos [Fintype I] (P : Policy S U M I) (m : M) (i : I) (hi : 0 < P.w i) :
    0 < P.asked m (P.plan i m).1 := by
  have hs : P.w i * asksOne m (P.plan i m).1 (P.plan i) ≤ P.asked m (P.plan i m).1 :=
    Finset.single_le_sum (f := fun j => P.w j * asksOne m (P.plan i m).1 (P.plan j))
      (fun j _ => mul_nonneg (P.nonneg j) (asksOne_nonneg m _ (P.plan j)))
      (Finset.mem_univ i)
  rw [asksOne_self m (P.plan i), mul_one] at hs
  exact lt_of_lt_of_le hi hs

theorem paid_pos [Fintype I] (P : Policy S U M I) (m : M) (i : I) (hi : 0 < P.w i)
    (hb : (P.plan i m).2.1 = true) : 0 < P.paid m (P.plan i m).1 := by
  have hs : P.w i * paysOne m (P.plan i m).1 (P.plan i) ≤ P.paid m (P.plan i m).1 :=
    Finset.single_le_sum (f := fun j => P.w j * paysOne m (P.plan i m).1 (P.plan j))
      (fun j _ => mul_nonneg (P.nonneg j) (paysOne_nonneg m _ (P.plan j)))
      (Finset.mem_univ i)
  rw [paysOne_self m (P.plan i) hb, mul_one] at hs
  exact lt_of_lt_of_le hi hs

theorem asked_witness [Fintype I] (P : Policy S U M I) (m : M) (Q : S → Bool)
    (h : 0 < P.asked m Q) : ∃ i, 0 < P.w i ∧ (P.plan i m).1 = Q := by
  refine Classical.byContradiction (fun hn => ?_)
  have hz : P.asked m Q = 0 := by
    unfold Policy.asked
    refine mean_zero P (asksOne m Q) (fun i hi => ?_)
    exact asksOne_ne m Q (P.plan i) (fun hq => hn ⟨i, hi, hq⟩)
  rw [hz] at h
  exact absurd h (lt_irrefl 0)

theorem atom_exists [Fintype I] (P : Policy S U M I) : ∃ i, 0 < P.w i := by
  refine Classical.byContradiction (fun hn => ?_)
  have hz : ∑ i, P.w i = 0 := Finset.sum_eq_zero
    (fun i _ => le_antisymm (not_lt.mp (fun hi => hn ⟨i, hi⟩)) (P.nonneg i))
  rw [P.total] at hz
  exact one_ne_zero hz

theorem obs_nonempty [Fintype M] (E : Experiment S U M) (s : S) : Nonempty M := by
  refine Classical.byContradiction (fun hn => ?_)
  have hz : ∑ m, E.law s m = 0 :=
    Finset.sum_eq_zero (fun m _ => False.elim (hn ⟨m⟩))
  rw [E.total s] at hz
  exact one_ne_zero hz

/-! Reduction to lotteries on the finite type of plans -/

theorem canon_total [Fintype I] [Fintype (Plan S U M)] (P : Policy S U M I) :
    ∑ p : Plan S U M, QuestionCommitment.qmass P.w P.plan p = 1 := by
  have h := QuestionCommitment.fiber P.w P.plan (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul] at h
  exact h.symm.trans P.total

/-- Push the private seed forward to the plan that it selects. -/
noncomputable def canon [Fintype I] [Fintype (Plan S U M)] (P : Policy S U M I) :
    Policy S U M (Plan S U M) :=
  Policy.mk (fun p => QuestionCommitment.qmass P.w P.plan p)
    (fun p => QuestionCommitment.qmass_nonneg P.w P.nonneg P.plan p)
    (canon_total P) (fun p => p)

/-- Every plan statistic has the same mean under a lottery and its canonical form. -/
theorem canon_mean [Fintype I] [Fintype (Plan S U M)] (P : Policy S U M I)
    (g : Plan S U M → ℝ) : (canon P).mean g = P.mean g := by
  have h := QuestionCommitment.fiber P.w P.plan g
  unfold Policy.mean
  rw [h]
  exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)

theorem canon_value [Fintype M] [Fintype I] [Fintype (Plan S U M)] (P : Policy S U M I)
    (E : Experiment S U M) (s : S) : (canon P).value E s = P.value E s :=
  canon_mean P (planValue E s)

theorem canon_cost [Fintype M] [Fintype I] [Fintype (Plan S U M)] (P : Policy S U M I)
    (E : Experiment S U M) (s : S) : (canon P).cost E s = P.cost E s :=
  canon_mean P (planCost E s)

theorem canon_asked [Fintype I] [Fintype (Plan S U M)] (P : Policy S U M I) (m : M)
    (Q : S → Bool) : (canon P).asked m Q = P.asked m Q :=
  canon_mean P (asksOne m Q)

theorem canon_paid [Fintype I] [Fintype (Plan S U M)] (P : Policy S U M I) (m : M)
    (Q : S → Bool) : (canon P).paid m Q = P.paid m Q :=
  canon_mean P (paysOne m Q)

theorem canon_on [Fintype I] [Fintype (Plan S U M)] (P : Policy S U M I)
    (C : Plan S U M → Prop) (h : P.On C) : (canon P).On C := by
  intro p hp
  obtain ⟨i, hi, hw⟩ := QuestionCommitment.qmass_witness P.w P.nonneg P.plan p hp
  have hc : C (P.plan i) := h i hw
  rw [hi] at hc
  exact hc

/-! Closed conditions on coordinates and attainment of a coordinate minimum -/

def ClosedPred {V : Type} (A : (V → ℝ) → Prop) : Prop :=
  ∃ T : Set (V → ℝ), IsClosed T ∧ ∀ z, z ∈ T ↔ A z

theorem coord_cont {V : Type} (v : V) : Continuous (fun z : V → ℝ => z v) :=
  continuous_apply v

/-- Finite sums of continuous functions are continuous, by induction on the index set. -/
theorem finset_cont {V K : Type} (f : K → (V → ℝ) → ℝ) (h : ∀ k, Continuous (f k))
    (T : Finset K) : Continuous (fun z : V → ℝ => Finset.sum T (fun k => f k z)) := by
  have dK : DecidableEq K := fun a b => Classical.propDecidable (a = b)
  refine Finset.induction_on T ?_ ?_
  · simp only [Finset.sum_empty]
    exact continuous_const
  · intro a A ha hA
    simp only [Finset.sum_insert ha]
    exact (h a).add hA

theorem sum_cont {V K : Type} [Fintype K] (e : K → V) :
    Continuous (fun z : V → ℝ => ∑ k, z (e k)) :=
  finset_cont (fun (k : K) (z : V → ℝ) => z (e k)) (fun k => coord_cont (e k)) Finset.univ

theorem linear_cont {V K : Type} [Fintype K] (e : K → V) (g : K → ℝ) :
    Continuous (fun z : V → ℝ => ∑ k, z (e k) * g k) :=
  finset_cont (fun (k : K) (z : V → ℝ) => z (e k) * g k)
    (fun k => (coord_cont (e k)).mul continuous_const) Finset.univ

theorem closed_le {V : Type} (f g : (V → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ClosedPred (fun z => f z ≤ g z) := by
  refine ⟨Set.preimage (fun z => g z - f z) (Set.Ici 0),
    isClosed_Ici.preimage (hg.sub hf), ?_⟩
  intro z
  rw [Set.mem_preimage, Set.mem_Ici]
  exact sub_nonneg

theorem closed_and {V : Type} (A B : (V → ℝ) → Prop) (hA : ClosedPred A)
    (hB : ClosedPred B) : ClosedPred (fun z => A z ∧ B z) := by
  obtain ⟨T, hT, e⟩ := hA
  obtain ⟨K, hK, f⟩ := hB
  have hc : ∀ b : Bool, IsClosed (cond b T K) := by
    intro b
    cases b
    · exact hK
    · exact hT
  refine ⟨Set.iInter (fun b : Bool => cond b T K), isClosed_iInter hc,
    fun z => Iff.intro ?_ ?_⟩
  · intro hz
    have h : ∀ b : Bool, z ∈ cond b T K := Set.mem_iInter.mp hz
    exact ⟨(e z).mp (h true), (f z).mp (h false)⟩
  · intro hz
    have hz2 : A z ∧ B z := hz
    refine Set.mem_iInter.mpr (fun b => ?_)
    cases b
    · exact (f z).mpr hz2.2
    · exact (e z).mpr hz2.1

theorem closed_all {V L : Type} (A : L → (V → ℝ) → Prop) (h : ∀ j, ClosedPred (A j)) :
    ClosedPred (fun z => ∀ j, A j z) := by
  have h2 : ∀ j, ∃ T : Set (V → ℝ), IsClosed T ∧ ∀ z, z ∈ T ↔ A j z := h
  refine ⟨Set.iInter (fun j => Classical.choose (h2 j)),
    isClosed_iInter (fun j => (Classical.choose_spec (h2 j)).1), fun z => Iff.intro ?_ ?_⟩
  · intro hz j
    exact ((Classical.choose_spec (h2 j)).2 z).mp (Set.mem_iInter.mp hz j)
  · intro hz
    exact Set.mem_iInter.mpr
      (fun j => ((Classical.choose_spec (h2 j)).2 z).mpr (hz j))

theorem closed_eq {V : Type} (f g : (V → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ClosedPred (fun z => f z = g z) := by
  obtain ⟨T, hT, e⟩ := closed_and _ _ (closed_le f g hf hg) (closed_le g f hg hf)
  refine ⟨T, hT, fun z => Iff.intro ?_ ?_⟩
  · intro hz
    have h := (e z).mp hz
    exact le_antisymm h.1 h.2
  · intro hz
    have h : f z = g z := hz
    exact (e z).mpr ⟨le_of_eq h, le_of_eq h.symm⟩

theorem closed_support {V : Type} (v : V) (c : Prop) :
    ClosedPred (fun z : V → ℝ => 0 < z v → c) := by
  by_cases hc : c
  · refine ⟨Set.univ, isClosed_univ, fun z => Iff.intro ?_ ?_⟩
    · intro _ _
      exact hc
    · intro _
      exact Set.mem_univ z
  · obtain ⟨T, hT, e⟩ := closed_le (fun z : V → ℝ => z v) (fun _ => 0)
      (coord_cont v) continuous_const
    refine ⟨T, hT, fun z => Iff.intro ?_ ?_⟩
    · intro hz hp
      have h : z v ≤ 0 := (e z).mp hz
      exact absurd hp (not_lt.mpr h)
    · intro hz
      have h : z v ≤ 0 := not_lt.mp (fun hp => hc (hz hp))
      exact (e z).mpr h

/-- A feasible closed system in the unit cube attains the minimum of each coordinate. -/
theorem coordinate_min {V : Type} (A : (V → ℝ) → Prop) (hA : ClosedPred A)
    (hbox : ∀ z, A z → ∀ u, 0 ≤ z u ∧ z u ≤ 1) (z0 : V → ℝ) (h0 : A z0) (v : V) :
    ∃ z, A z ∧ ∀ y, A y → z v ≤ y v := by
  obtain ⟨T, hT, e⟩ := hA
  have hcube : IsCompact (Set.pi Set.univ (fun _ : V => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hcomp : IsCompact T := hcube.of_isClosed_subset hT
    (fun z hz => Set.mem_univ_pi.mpr (fun u => Set.mem_Icc.mpr (hbox z ((e z).mp hz) u)))
  obtain ⟨z, hz, hm⟩ :=
    hcomp.exists_isMinOn ⟨z0, (e z0).mpr h0⟩ (coord_cont v).continuousOn
  exact ⟨z, (e z).mp hz, fun y hy => isMinOn_iff.mp hm y ((e y).mpr hy)⟩

/-- Coordinate none is an objective in the unit interval. The other coordinates are one
    lottery on K for each block b, supported in the class C b. -/
def Base {B K : Type} [Fintype K] (C : B → K → Prop) (z : Option (B × K) → ℝ) : Prop :=
  (0 ≤ z none ∧ z none ≤ 1) ∧
    ∀ b, ((∀ k, 0 ≤ z (some (b, k))) ∧ ∑ k, z (some (b, k)) = 1) ∧
      ∀ k, 0 < z (some (b, k)) → C b k

theorem base_closed {B K : Type} [Fintype K] (C : B → K → Prop) :
    ClosedPred (fun z : Option (B × K) → ℝ => Base C z) := by
  unfold Base
  refine closed_and _ _ ?_ ?_
  · refine closed_and _ _ ?_ ?_
    · exact closed_le _ _ continuous_const (coord_cont none)
    · exact closed_le _ _ (coord_cont none) continuous_const
  · refine closed_all _ (fun b => ?_)
    refine closed_and _ _ ?_ ?_
    · refine closed_and _ _ ?_ ?_
      · refine closed_all _ (fun k => ?_)
        exact closed_le _ _ continuous_const (coord_cont (some (b, k)))
      · exact closed_eq _ _ (sum_cont (fun k : K => some (b, k))) continuous_const
    · refine closed_all _ (fun k => ?_)
      exact closed_support (some (b, k)) (C b k)

theorem base_box {B K : Type} [Fintype K] (C : B → K → Prop) (z : Option (B × K) → ℝ)
    (h : Base C z) : ∀ u, 0 ≤ z u ∧ z u ≤ 1 := by
  intro u
  rcases u with _ | x
  · exact h.1
  · obtain ⟨b, k⟩ := x
    have hb := (h.2 b).1
    have hs : z (some (b, k)) ≤ ∑ j, z (some (b, j)) :=
      Finset.single_le_sum (f := fun j => z (some (b, j))) (fun j _ => hb.1 j)
        (Finset.mem_univ k)
    rw [hb.2] at hs
    exact ⟨hb.1 k, hs⟩

theorem lottery_min {B K : Type} [Fintype K] (C : B → K → Prop)
    (D : (Option (B × K) → ℝ) → Prop) (hD : ClosedPred D) (z0 : Option (B × K) → ℝ)
    (h0 : Base C z0 ∧ D z0) :
    ∃ z, (Base C z ∧ D z) ∧ ∀ y, Base C y → D y → z none ≤ y none := by
  obtain ⟨z, hz, hm⟩ := coordinate_min (fun z => Base C z ∧ D z)
    (closed_and _ _ (base_closed C) hD) (fun z hz => base_box C z hz.1) z0 h0 none
  exact ⟨z, hz, fun y hy hd => hm y ⟨hy, hd⟩⟩

noncomputable def encode {B K : Type} (d : ℝ) (w : B → K → ℝ) : Option (B × K) → ℝ
  | none => d
  | some x => w x.1 x.2

theorem encode_base {B K : Type} [Fintype K] (C : B → K → Prop) (d : ℝ) (h0 : 0 ≤ d)
    (h1 : d ≤ 1) (w : B → K → ℝ) (hw : ∀ b, (∀ k, 0 ≤ w b k) ∧ ∑ k, w b k = 1)
    (hC : ∀ b k, 0 < w b k → C b k) : Base C (encode d w) :=
  ⟨⟨h0, h1⟩, fun b => ⟨hw b, fun k hk => hC b k hk⟩⟩

theorem unit_base [Fintype I] [Fintype (Plan S U M)] (C : Plan S U M → Prop) (d : ℝ)
    (h0 : 0 ≤ d) (h1 : d ≤ 1) (P : Policy S U M I) (hP : P.On C) :
    Base (fun _ : Unit => C) (encode d (fun _ : Unit => (canon P).w)) :=
  encode_base (fun _ : Unit => C) d h0 h1 (fun _ : Unit => (canon P).w)
    (fun _ => ⟨(canon P).nonneg, (canon P).total⟩) (fun _ p hp => canon_on P C hP p hp)

noncomputable def decodePolicy [Fintype (Plan S U M)] {B : Type}
    (C : B → Plan S U M → Prop) (z : Option (B × Plan S U M) → ℝ) (h : Base C z) (b : B) :
    Policy S U M (Plan S U M) :=
  Policy.mk (fun p => z (some (b, p))) (h.2 b).1.1 (h.2 b).1.2 (fun p => p)

theorem decode_on [Fintype (Plan S U M)] {B : Type} (C : B → Plan S U M → Prop)
    (z : Option (B × Plan S U M) → ℝ) (h : Base C z) (b : B) :
    (decodePolicy C z h b).On (C b) :=
  fun p hp => (h.2 b).2 p hp

noncomputable def single (p : Plan S U M) : Policy S U M Unit :=
  Policy.mk (fun _ => 1) (fun _ => zero_le_one) (by simp) (fun _ => p)

theorem single_on (C : Plan S U M → Prop) (p : Plan S U M) (h : C p) : (single p).On C :=
  fun _ _ => h

/-! Attainment of optimal values and of the unrestricted minimum cost -/

/-- Some lottery in the class C has success at least t at every state. -/
def ValueAt [Fintype M] (E : Experiment S U M) (C : Plan S U M → Prop) (t : ℝ) : Prop :=
  ∃ X : Type, ∃ _ : Fintype X, ∃ P : Policy S U M X, P.On C ∧ ∀ s, t ≤ P.value E s

/-- Some lottery in the class C has success at least t and purchase rate at most c. -/
def JointCost [Fintype M] (E : Experiment S U M) (C : Plan S U M → Prop) (t c : ℝ) : Prop :=
  ∃ X : Type, ∃ _ : Fintype X, ∃ P : Policy S U M X,
    P.On C ∧ (∀ s, t ≤ P.value E s) ∧ ∀ s, P.cost E s ≤ c

theorem value_greatest [Fintype M] [fp : Fintype (Plan S U M)] (E : Experiment S U M)
    (C : Plan S U M → Prop) (p0 : Plan S U M) (hp0 : C p0) (s0 : S) :
    ∃ x : ℝ, ValueAt E C x ∧ ∀ t, ValueAt E C t → t ≤ x := by
  have hD : ClosedPred (fun z : Option (Unit × Plan S U M) → ℝ =>
      ∀ s, 1 - z none ≤ ∑ p : Plan S U M, z (some ((), p)) * planValue E s p) := by
    refine closed_all _ (fun s => ?_)
    refine closed_le _ _ ?_ ?_
    · exact continuous_const.sub (coord_cont none)
    · exact linear_cont (fun p : Plan S U M => some ((), p)) (planValue E s)
  obtain ⟨z, hz, hm⟩ := lottery_min (fun _ : Unit => C) _ hD
    (encode 1 (fun _ : Unit => (canon (single p0)).w)) (by
      refine ⟨unit_base C 1 zero_le_one le_rfl (single p0) (single_on C p0 hp0), ?_⟩
      intro s
      have h : (1 : ℝ) - 1 ≤ (canon (single p0)).value E s := by
        have h2 := (value_bounds (canon (single p0)) E s).1
        linarith
      exact h)
  refine ⟨1 - z none, ⟨Plan S U M, fp, decodePolicy _ z hz.1 (),
    fun p hp => decode_on _ z hz.1 () p hp, hz.2⟩, ?_⟩
  intro t ht
  obtain ⟨X, fx, P, hP, hv⟩ := ht
  have hz1 : z none ≤ 1 := hz.1.1.2
  have hone : t ≤ 1 := le_trans (hv s0) (value_bounds P E s0).2
  rcases le_total t 0 with h0 | h0
  · linarith
  · have hy : z none ≤ 1 - t := hm (encode (1 - t) (fun _ : Unit => (canon P).w))
      (unit_base C (1 - t) (by linarith) (by linarith) P hP) (by
        intro s
        have h : (1 : ℝ) - (1 - t) ≤ (canon P).value E s := by
          rw [canon_value]
          have h2 := hv s
          linarith
        exact h)
    linarith

theorem joint_least [Fintype M] [fp : Fintype (Plan S U M)] (E : Experiment S U M)
    (C : Plan S U M → Prop) (t : ℝ) (s0 : S) (hf : ∃ c, JointCost E C t c) :
    ∃ c : ℝ, JointCost E C t c ∧ ∀ d, JointCost E C t d → c ≤ d := by
  have hD : ClosedPred (fun z : Option (Unit × Plan S U M) → ℝ =>
      (∀ s, t ≤ ∑ p : Plan S U M, z (some ((), p)) * planValue E s p) ∧
        ∀ s, ∑ p : Plan S U M, z (some ((), p)) * planCost E s p ≤ z none) := by
    refine closed_and _ _ ?_ ?_
    · refine closed_all _ (fun s => ?_)
      refine closed_le _ _ ?_ ?_
      · exact continuous_const
      · exact linear_cont (fun p : Plan S U M => some ((), p)) (planValue E s)
    · refine closed_all _ (fun s => ?_)
      refine closed_le _ _ ?_ ?_
      · exact linear_cont (fun p : Plan S U M => some ((), p)) (planCost E s)
      · exact coord_cont none
  obtain ⟨c0, X, fx, P0, hP0, hv0, hc0⟩ := hf
  obtain ⟨z, hz, hm⟩ := lottery_min (fun _ : Unit => C) _ hD
    (encode 1 (fun _ : Unit => (canon P0).w)) (by
      refine ⟨unit_base C 1 zero_le_one le_rfl P0 hP0, ?_⟩
      refine ⟨fun s => ?_, fun s => ?_⟩
      · have h : t ≤ (canon P0).value E s := by
          rw [canon_value]
          exact hv0 s
        exact h
      · have h : (canon P0).cost E s ≤ 1 := (cost_bounds (canon P0) E s).2
        exact h)
  refine ⟨z none, ⟨Plan S U M, fp, decodePolicy _ z hz.1 (),
    fun p hp => decode_on _ z hz.1 () p hp, hz.2.1, hz.2.2⟩, ?_⟩
  intro d hd
  obtain ⟨Y, fy, P, hP, hv, hc⟩ := hd
  rcases le_total d 1 with h1 | h1
  · have h0 : 0 ≤ d := le_trans (cost_bounds P E s0).1 (hc s0)
    exact hm (encode d (fun _ : Unit => (canon P).w)) (unit_base C d h0 h1 P hP) (by
      refine ⟨fun s => ?_, fun s => ?_⟩
      · have h : t ≤ (canon P).value E s := by
          rw [canon_value]
          exact hv s
        exact h
      · have h : (canon P).cost E s ≤ d := by
          rw [canon_cost]
          exact hc s
        exact h)
  · exact le_trans hz.1.1.2 h1

/-! Capped refits -/

/-- A compulsory lottery with success at least v at every state. With v = F - ε this is
    ε-eligibility. -/
def Eligible [Fintype M] [Fintype I] (E : Experiment S U M) (early : Prop) (v : ℝ)
    (P : Policy S U M I) : Prop := P.On (Forced early) ∧ ∀ s, v ≤ P.value E s

/-- Purchased question masses are capped by one eligible lottery. -/
def CapCost [Fintype M] (E : Experiment S U M) (early : Prop) (v t c : ℝ) : Prop :=
  ∃ X : Type, ∃ Y : Type, ∃ _ : Fintype X, ∃ _ : Fintype Y,
    ∃ P : Policy S U M X, ∃ R : Policy S U M Y,
      Eligible E early v P ∧ R.On (Timing early) ∧ (∀ m Q, R.paid m Q ≤ P.asked m Q) ∧
        (∀ s, t ≤ R.value E s) ∧ ∀ s, R.cost E s ≤ c

/-- Every sampled question lies in the support of one eligible lottery. -/
def SuppCost [Fintype M] (E : Experiment S U M) (early : Prop) (v t c : ℝ) : Prop :=
  ∃ X : Type, ∃ Y : Type, ∃ _ : Fintype X, ∃ _ : Fintype Y,
    ∃ P : Policy S U M X, ∃ R : Policy S U M Y,
      Eligible E early v P ∧ R.On (Timing early) ∧
        (∀ m Q, 0 < R.asked m Q → 0 < P.asked m Q) ∧
        (∀ s, t ≤ R.value E s) ∧ ∀ s, R.cost E s ≤ c

noncomputable def pairPolicy [Fintype I] [Fintype J] [Fintype (Plan S U M)]
    (P : Policy S U M I) (R : Policy S U M J) : Bool → Policy S U M (Plan S U M)
  | true => canon P
  | false => canon R

def capClass (early : Prop) (b : Bool) (p : Plan S U M) : Prop :=
  cond b (Forced early p) (Timing early p)

theorem pair_base [Fintype I] [Fintype J] [Fintype (Plan S U M)] (early : Prop) (d : ℝ)
    (h0 : 0 ≤ d) (h1 : d ≤ 1) (P : Policy S U M I) (R : Policy S U M J)
    (hP : P.On (Forced early)) (hR : R.On (Timing early)) :
    Base (capClass (S := S) (U := U) (M := M) early)
      (encode d (fun b : Bool => (pairPolicy P R b).w)) := by
  refine encode_base (capClass (S := S) (U := U) (M := M) early) d h0 h1
    (fun b : Bool => (pairPolicy P R b).w)
    (fun b => ⟨(pairPolicy P R b).nonneg, (pairPolicy P R b).total⟩) ?_
  intro b p hp
  cases b
  · exact canon_on R (Timing early) hR p hp
  · exact canon_on P (Forced early) hP p hp

/-- Block true is the compulsory lottery and block false is its refit. -/
def CapSys [Fintype M] [Fintype (Plan S U M)] (E : Experiment S U M) (v t : ℝ)
    (z : Option (Bool × Plan S U M) → ℝ) : Prop :=
  (∀ s, v ≤ ∑ p : Plan S U M, z (some (true, p)) * planValue E s p) ∧
    (∀ (m : M) (Q : S → Bool), ∑ p : Plan S U M, z (some (false, p)) * paysOne m Q p ≤
      ∑ p : Plan S U M, z (some (true, p)) * asksOne m Q p) ∧
    (∀ s, t ≤ ∑ p : Plan S U M, z (some (false, p)) * planValue E s p) ∧
      ∀ s, ∑ p : Plan S U M, z (some (false, p)) * planCost E s p ≤ z none

theorem capSys_closed [Fintype M] [Fintype (Plan S U M)] (E : Experiment S U M) (v t : ℝ) :
    ClosedPred (fun z : Option (Bool × Plan S U M) → ℝ => CapSys E v t z) := by
  unfold CapSys
  refine closed_and _ _ ?_ ?_
  · refine closed_all _ (fun s => ?_)
    refine closed_le _ _ ?_ ?_
    · exact continuous_const
    · exact linear_cont (fun p : Plan S U M => some (true, p)) (planValue E s)
  · refine closed_and _ _ ?_ ?_
    · refine closed_all _ (fun m => ?_)
      refine closed_all _ (fun Q => ?_)
      refine closed_le _ _ ?_ ?_
      · exact linear_cont (fun p : Plan S U M => some (false, p)) (paysOne m Q)
      · exact linear_cont (fun p : Plan S U M => some (true, p)) (asksOne m Q)
    · refine closed_and _ _ ?_ ?_
      · refine closed_all _ (fun s => ?_)
        refine closed_le _ _ ?_ ?_
        · exact continuous_const
        · exact linear_cont (fun p : Plan S U M => some (false, p)) (planValue E s)
      · refine closed_all _ (fun s => ?_)
        refine closed_le _ _ ?_ ?_
        · exact linear_cont (fun p : Plan S U M => some (false, p)) (planCost E s)
        · exact coord_cont none

theorem capSys_encode [Fintype M] [Fintype I] [Fintype J] [Fintype (Plan S U M)]
    (E : Experiment S U M) (v t d : ℝ) (P : Policy S U M I) (R : Policy S U M J)
    (hv : ∀ s, v ≤ P.value E s) (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q)
    (ht : ∀ s, t ≤ R.value E s) (hc : ∀ s, R.cost E s ≤ d) :
    CapSys E v t (encode d (fun b : Bool => (pairPolicy P R b).w)) := by
  refine ⟨fun s => ?_, fun m Q => ?_, fun s => ?_, fun s => ?_⟩
  · have h : v ≤ (canon P).value E s := by
      rw [canon_value]
      exact hv s
    exact h
  · have h : (canon R).paid m Q ≤ (canon P).asked m Q := by
      rw [canon_paid, canon_asked]
      exact hcap m Q
    exact h
  · have h : t ≤ (canon R).value E s := by
      rw [canon_value]
      exact ht s
    exact h
  · have h : (canon R).cost E s ≤ d := by
      rw [canon_cost]
      exact hc s
    exact h

/-- The capped infimum is attained, jointly over eligible lotteries and refits. -/
theorem capped_least [Fintype M] [fp : Fintype (Plan S U M)] (E : Experiment S U M)
    (early : Prop) (v t : ℝ) (s0 : S) (hf : ∃ c, CapCost E early v t c) :
    ∃ c : ℝ, CapCost E early v t c ∧ ∀ d, CapCost E early v t d → c ≤ d := by
  obtain ⟨c0, X, Y, fx, fy, P0, R0, hP0, hR0, hcap0, hv0, hc0⟩ := hf
  obtain ⟨z, hz, hm⟩ := lottery_min (capClass (S := S) (U := U) (M := M) early) _
    (capSys_closed E v t) (encode 1 (fun b : Bool => (pairPolicy P0 R0 b).w))
    ⟨pair_base early 1 zero_le_one le_rfl P0 R0 hP0.1 hR0,
      capSys_encode E v t 1 P0 R0 hP0.2 hcap0 hv0 (fun s => (cost_bounds R0 E s).2)⟩
  refine ⟨z none, ⟨Plan S U M, Plan S U M, fp, fp, decodePolicy _ z hz.1 true,
    decodePolicy _ z hz.1 false, ⟨fun p hp => decode_on _ z hz.1 true p hp, hz.2.1⟩,
    fun p hp => decode_on _ z hz.1 false p hp, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩, ?_⟩
  intro d hd
  obtain ⟨X1, Y1, gx, gy, P, R, hP, hR, hcap, hv, hc⟩ := hd
  rcases le_total d 1 with h1 | h1
  · have h0 : 0 ≤ d := le_trans (cost_bounds R E s0).1 (hc s0)
    exact hm (encode d (fun b : Bool => (pairPolicy P R b).w))
      (pair_base early d h0 h1 P R hP.1 hR) (capSys_encode E v t d P R hP.2 hcap hv hc)
  · exact le_trans hz.1.1.2 h1

/-! Compound lotteries and a common eligible support -/

theorem compound_total {N K : Type} [Fintype N] [Fintype K] (ν : N → ℝ)
    (h1 : ∑ n, ν n = 1) (W : N → Policy S U M K) :
    ∑ x : N × K, ν x.1 * (W x.1).w x.2 = 1 := by
  have h : ∀ n, ∑ k, ν n * (W n).w k = ν n := by
    intro n
    rw [← Finset.mul_sum, (W n).total, mul_one]
  have h2 : ∑ x : N × K, ν x.1 * (W x.1).w x.2 = ∑ n, ∑ k, ν n * (W n).w k := by
    simp only [Fintype.sum_prod_type]
  have h3 : ∑ n, ∑ k, ν n * (W n).w k = ∑ n, ν n :=
    Finset.sum_congr rfl (fun n _ => h n)
  exact h2.trans (h3.trans h1)

/-- Draw n from ν and then follow W n. -/
noncomputable def compound {N K : Type} [Fintype N] [Fintype K] (ν : N → ℝ)
    (h0 : ∀ n, 0 ≤ ν n) (h1 : ∑ n, ν n = 1) (W : N → Policy S U M K) :
    Policy S U M (N × K) :=
  Policy.mk (fun x => ν x.1 * (W x.1).w x.2)
    (fun x => mul_nonneg (h0 x.1) ((W x.1).nonneg x.2)) (compound_total ν h1 W)
    (fun x => (W x.1).plan x.2)

theorem compound_mean {N K : Type} [Fintype N] [Fintype K] (ν : N → ℝ)
    (h0 : ∀ n, 0 ≤ ν n) (h1 : ∑ n, ν n = 1) (W : N → Policy S U M K)
    (g : Plan S U M → ℝ) :
    (compound ν h0 h1 W).mean g = ∑ n, ν n * (W n).mean g := by
  have a1 : (compound ν h0 h1 W).mean g =
      ∑ x : N × K, ν x.1 * (W x.1).w x.2 * g ((W x.1).plan x.2) := rfl
  have a2 : ∑ x : N × K, ν x.1 * (W x.1).w x.2 * g ((W x.1).plan x.2) =
      ∑ n, ∑ k, ν n * (W n).w k * g ((W n).plan k) := by
    simp only [Fintype.sum_prod_type]
  have a3 : ∑ n, ∑ k, ν n * (W n).w k * g ((W n).plan k) =
      ∑ n, ν n * (W n).mean g := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold Policy.mean
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => mul_assoc _ _ _)
  exact a1.trans (a2.trans a3)

theorem compound_on {N K : Type} [Fintype N] [Fintype K] (ν : N → ℝ)
    (h0 : ∀ n, 0 ≤ ν n) (h1 : ∑ n, ν n = 1) (W : N → Policy S U M K)
    (C : Plan S U M → Prop) (h : ∀ n, (W n).On C) : (compound ν h0 h1 W).On C := by
  intro x hx
  have hx2 : 0 < ν x.1 * (W x.1).w x.2 := hx
  refine h x.1 x.2 ?_
  rcases lt_or_eq_of_le ((W x.1).nonneg x.2) with hw | hw
  · exact hw
  · rw [← hw, mul_zero] at hx2
    exact absurd hx2 (lt_irrefl 0)

theorem compound_eligible [Fintype M] {N K : Type} [Fintype N] [Fintype K]
    (E : Experiment S U M) (early : Prop) (v : ℝ) (ν : N → ℝ) (h0 : ∀ n, 0 ≤ ν n)
    (h1 : ∑ n, ν n = 1) (W : N → Policy S U M K) (h : ∀ n, Eligible E early v (W n)) :
    Eligible E early v (compound ν h0 h1 W) := by
  refine ⟨compound_on ν h0 h1 W (Forced early) (fun n => (h n).1), fun s => ?_⟩
  show v ≤ (compound ν h0 h1 W).mean (planValue E s)
  rw [compound_mean]
  have a1 : v = ∑ n, ν n * v := by rw [← Finset.sum_mul, h1, one_mul]
  have a2 : ∑ n, ν n * v ≤ ∑ n, ν n * (W n).mean (planValue E s) :=
    Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left ((h n).2 s) (h0 n))
  exact le_trans (le_of_eq a1) a2

theorem compound_asked_pos {N K : Type} [Fintype N] [Fintype K] (ν : N → ℝ)
    (h0 : ∀ n, 0 ≤ ν n) (h1 : ∑ n, ν n = 1) (W : N → Policy S U M K) (n : N) (m : M)
    (Q : S → Bool) (hn : 0 < ν n) (hq : 0 < (W n).asked m Q) :
    0 < (compound ν h0 h1 W).asked m Q := by
  have hs : ν n * (W n).mean (asksOne m Q) ≤ ∑ k, ν k * (W k).mean (asksOne m Q) :=
    Finset.single_le_sum (f := fun k => ν k * (W k).mean (asksOne m Q))
      (fun k _ => mul_nonneg (h0 k) (asked_nonneg (W k) m Q)) (Finset.mem_univ n)
  rw [← compound_mean ν h0 h1 W (asksOne m Q)] at hs
  exact lt_of_lt_of_le (mul_pos hn hq) hs

theorem uniform_total {N : Type} [Fintype N] [Nonempty N] :
    ∑ _n : N, (1 / (Fintype.card N : ℝ)) = 1 := by
  have h : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel h

theorem canon_eligible [Fintype M] [Fintype I] [Fintype (Plan S U M)]
    (E : Experiment S U M) (early : Prop) (v : ℝ) (P : Policy S U M I)
    (hP : Eligible E early v P) : Eligible E early v (canon P) := by
  refine ⟨canon_on P (Forced early) hP.1, fun s => ?_⟩
  rw [canon_value]
  exact hP.2 s

/-- Q has positive probability at m under some eligible lottery. -/
def EligibleAsk [Fintype M] (E : Experiment S U M) (early : Prop) (v : ℝ) (m : M)
    (Q : S → Bool) : Prop :=
  ∃ X : Type, ∃ _ : Fintype X, ∃ P : Policy S U M X, Eligible E early v P ∧ 0 < P.asked m Q

/-- One eligible lottery realizes every eligible question-observation entry at once. -/
theorem common_support [Fintype M] [Fintype (S → Bool)] [Fintype (Plan S U M)]
    (E : Experiment S U M) (early : Prop) (v : ℝ) (s0 : S)
    (h : ∃ X : Type, ∃ _ : Fintype X, ∃ P : Policy S U M X, Eligible E early v P) :
    ∃ X : Type, ∃ _ : Fintype X, ∃ P : Policy S U M X, Eligible E early v P ∧
      ∀ m Q, EligibleAsk E early v m Q → 0 < P.asked m Q := by
  have hne : Nonempty (M × (S → Bool)) := by
    obtain ⟨m⟩ := obs_nonempty E s0
    exact ⟨(m, fun _ => false)⟩
  have hW : ∀ e : M × (S → Bool), ∃ W : Policy S U M (Plan S U M),
      Eligible E early v W ∧ (EligibleAsk E early v e.1 e.2 → 0 < W.asked e.1 e.2) := by
    intro e
    by_cases he : EligibleAsk E early v e.1 e.2
    · obtain ⟨X, fx, P, hP, hq⟩ := he
      refine ⟨canon P, canon_eligible E early v P hP, fun _ => ?_⟩
      rw [canon_asked]
      exact hq
    · obtain ⟨X, fx, P, hP⟩ := h
      exact ⟨canon P, canon_eligible E early v P hP, fun hh => absurd hh he⟩
  refine ⟨_, _, compound (fun _ => 1 / (Fintype.card (M × (S → Bool)) : ℝ))
    (fun _ => one_div_nonneg.mpr (Nat.cast_nonneg _)) uniform_total
    (fun e => Classical.choose (hW e)),
    compound_eligible E early v _ _ _ _ (fun e => (Classical.choose_spec (hW e)).1), ?_⟩
  intro m Q hQ
  refine compound_asked_pos _ _ _ _ (m, Q) m Q ?_ ?_
  · exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  · exact (Classical.choose_spec (hW (m, Q))).2 hQ

def SuppClass [Fintype M] (E : Experiment S U M) (early : Prop) (v : ℝ)
    (p : Plan S U M) : Prop :=
  Timing early p ∧ ∀ m, EligibleAsk E early v m (p m).1

/-- Support refitting is unrestricted design over the union of eligible supports. -/
theorem support_as_joint [Fintype M] [Fintype (S → Bool)] [Fintype (Plan S U M)]
    (E : Experiment S U M) (early : Prop) (v t c : ℝ) (s0 : S)
    (h : ∃ X : Type, ∃ _ : Fintype X, ∃ P : Policy S U M X, Eligible E early v P) :
    SuppCost E early v t c ↔ JointCost E (SuppClass E early v) t c := by
  constructor
  · intro hs
    obtain ⟨X, Y, fx, fy, P, R, hP, hR, hq, hv, hc⟩ := hs
    exact ⟨Y, fy, R, fun i hi => ⟨hR i hi, fun m =>
      ⟨X, fx, P, hP, hq m _ (asked_pos R m i hi)⟩⟩, hv, hc⟩
  · intro hs
    obtain ⟨Y, fy, R, hR, hv, hc⟩ := hs
    obtain ⟨X, fx, P, hP, hq⟩ := common_support E early v s0 h
    refine ⟨X, Y, fx, fy, P, R, hP, fun i hi => (hR i hi).1, ?_, hv, hc⟩
    intro m Q hQ
    obtain ⟨i, hi, hi2⟩ := asked_witness R m Q hQ
    have hm : EligibleAsk E early v m (R.plan i m).1 := (hR i hi).2 m
    rw [hi2] at hm
    exact hq m Q hm

/-- The support infimum is attained for each fixed tolerance. -/
theorem support_least [Fintype M] [Fintype (S → Bool)] [Fintype (Plan S U M)]
    (E : Experiment S U M) (early : Prop) (v t : ℝ) (s0 : S)
    (hf : ∃ c, SuppCost E early v t c) :
    ∃ c : ℝ, SuppCost E early v t c ∧ ∀ d, SuppCost E early v t d → c ≤ d := by
  have he : ∃ X : Type, ∃ _ : Fintype X, ∃ P : Policy S U M X, Eligible E early v P := by
    obtain ⟨c, X, Y, fx, fy, P, R, hP, hrest⟩ := hf
    exact ⟨X, fx, P, hP⟩
  obtain ⟨c0, hc0⟩ := hf
  obtain ⟨c, hc, hmin⟩ := joint_least E (SuppClass E early v) t s0
    ⟨c0, (support_as_joint E early v t c0 s0 he).mp hc0⟩
  exact ⟨c, (support_as_joint E early v t c s0 he).mpr hc,
    fun d hd => hmin d ((support_as_joint E early v t d s0 he).mp hd)⟩

/-! Cost ordering -/

noncomputable def Policy.map [Fintype I] (P : Policy S U M I)
    (φ : Plan S U M → Plan S U M) : Policy S U M I :=
  Policy.mk P.w P.nonneg P.total (fun i => φ (P.plan i))

theorem map_on [Fintype I] (P : Policy S U M I) (φ : Plan S U M → Plan S U M)
    (C D : Plan S U M → Prop) (h : P.On C) (hφ : ∀ p, C p → D (φ p)) : (P.map φ).On D :=
  fun i hi => hφ (P.plan i) (h i hi)

/-- Never purchase, and use a fixed decoder output wherever p would have purchased. -/
def skipPlan (p : Plan S U M) : Plan S U M :=
  fun m => ((p m).1, false, (if (p m).2.1 then (p m).2.2.2 false else (p m).2.2.1),
    (p m).2.2.2)

theorem skip_idle (early : Prop) (p : Plan S U M) (h : Timing early p) :
    Idle early (skipPlan p) := by
  refine ⟨fun he => ?_, fun m => rfl⟩
  obtain ⟨q, hq⟩ := h he
  exact ⟨q, fun m => hq m⟩

theorem skip_value [Fintype M] (E : Experiment S U M) (s : S) (p : Plan S U M) :
    planValue E s p ≤ planValue E s (skipPlan p) + planCost E s p := by
  unfold planValue planCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun m _ => ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (E.nonneg s m)
  by_cases h : (p m).2.1 = true
  · have h1 := ind_bounds (E.acc (planOut p m s) s)
    have h2 := ind_bounds (E.acc (planOut (skipPlan p) m s) s)
    have h3 : (if (p m).2.1 then (1 : ℝ) else 0) = 1 := by simp [h]
    rw [h3]
    linarith [h1.2, h2.1]
  · have e : planOut (skipPlan p) m s = planOut p m s := by
      simp [planOut, skipPlan, h]
    rw [e]
    have h3 := (ind_bounds (p m).2.1).1
    linarith

theorem skip_value_le [Fintype M] [Fintype I] (P : Policy S U M I) (E : Experiment S U M)
    (s : S) : P.value E s ≤ (P.map skipPlan).value E s + P.cost E s := by
  show P.mean (planValue E s) ≤
    P.mean (fun p => planValue E s (skipPlan p)) + P.mean (planCost E s)
  unfold Policy.mean
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (skip_value E s (P.plan i)) (P.nonneg i)

/-- Any policy reaching t purchases with probability at least t - x at some state. -/
theorem joint_gap [Fintype M] (E : Experiment S U M) (early : Prop) (x t c : ℝ)
    (hx : ∀ r, ValueAt E (Idle early) r → r ≤ x) (h : JointCost E (Timing early) t c) :
    t - x ≤ c := by
  obtain ⟨X, fx, P, hP, hv, hc⟩ := h
  have hr : ValueAt E (Idle early) (t - c) := by
    refine ⟨X, fx, P.map skipPlan,
      map_on P skipPlan (Timing early) (Idle early) hP (skip_idle early), fun s => ?_⟩
    have h1 := skip_value_le P E s
    have h2 := hv s
    have h3 := hc s
    linarith
  have h4 := hx (t - c) hr
  linarith

theorem joint_of_supp [Fintype M] (E : Experiment S U M) (early : Prop) (v t c : ℝ)
    (h : SuppCost E early v t c) : JointCost E (Timing early) t c := by
  obtain ⟨X, Y, fx, fy, P, R, hP, hR, hq, hv, hc⟩ := h
  exact ⟨Y, fy, R, hR, hv, hc⟩

/-- Replace questions outside the support of P by a supported default question. -/
noncomputable def repair [Fintype I] (P : Policy S U M I) (d : M → S → Bool)
    (p : Plan S U M) : Plan S U M :=
  fun m => (@ite (S → Bool) (0 < P.asked m (p m).1)
    (Classical.propDecidable (0 < P.asked m (p m).1)) (p m).1 (d m), (p m).2)

theorem repair_yes [Fintype I] (P : Policy S U M I) (d : M → S → Bool) (p : Plan S U M)
    (m : M) (h : 0 < P.asked m (p m).1) : (repair P d p m).1 = (p m).1 := by
  simp [repair, h]

theorem repair_no [Fintype I] (P : Policy S U M I) (d : M → S → Bool) (p : Plan S U M)
    (m : M) (h : ¬ 0 < P.asked m (p m).1) : (repair P d p m).1 = d m := by
  simp [repair, h]

theorem repair_supported [Fintype I] (P : Policy S U M I) (d : M → S → Bool)
    (p : Plan S U M) (m : M) (hd : ∀ m, 0 < P.asked m (d m)) :
    0 < P.asked m (repair P d p m).1 := by
  by_cases h : 0 < P.asked m (p m).1
  · rw [repair_yes P d p m h]
    exact h
  · rw [repair_no P d p m h]
    exact hd m

theorem repair_out [Fintype I] (P : Policy S U M I) (d : M → S → Bool) (p : Plan S U M)
    (m : M) (s : S) (h : (p m).2.1 = true → 0 < P.asked m (p m).1) :
    planOut (repair P d p) m s = planOut p m s := by
  have e : (repair P d p m).2 = (p m).2 := rfl
  unfold planOut
  by_cases hb : (p m).2.1 = true
  · rw [repair_yes P d p m (h hb), e]
  · rw [e]
    simp [hb]

theorem repair_cost [Fintype M] [Fintype I] (P : Policy S U M I) (d : M → S → Bool)
    (E : Experiment S U M) (s : S) (p : Plan S U M) :
    planCost E s (repair P d p) = planCost E s p := by
  unfold planCost
  exact Finset.sum_congr rfl (fun m _ => rfl)

/-- Unpurchased questions of a capped refit can be moved into the eligible support without
    changing any statewise performance, so support refits cost no more. -/
theorem supp_of_cap [Fintype M] (E : Experiment S U M) (early : Prop) (v t c : ℝ) (s0 : S)
    (h : CapCost E early v t c) : SuppCost E early v t c := by
  obtain ⟨X, Y, fx, fy, P, R, hP, hR, hcap, hv, hc⟩ := h
  obtain ⟨i0, hi0⟩ := atom_exists P
  obtain ⟨m0⟩ := obs_nonempty E s0
  have hdef : ∃ d : M → S → Bool,
      (∀ m, 0 < P.asked m (d m)) ∧ (early → ∀ m, d m = d m0) := by
    refine ⟨fun m => (P.plan i0 m).1, fun m => asked_pos P m i0 hi0, fun he m => ?_⟩
    obtain ⟨q, hq⟩ := (hP.1 i0 hi0).1 he
    show (P.plan i0 m).1 = (P.plan i0 m0).1
    rw [hq m, hq m0]
  obtain ⟨d, hd, hd2⟩ := hdef
  have hask : early → ∀ m Q, P.asked m Q = P.asked m0 Q := by
    intro he m Q
    show P.mean (asksOne m Q) = P.mean (asksOne m0 Q)
    refine mean_congr P _ _ (fun i hi => ?_)
    obtain ⟨q, hq⟩ := (hP.1 i hi).1 he
    unfold asksOne
    rw [hq m, hq m0]
  have hpaid : ∀ i, 0 < R.w i → ∀ m, (R.plan i m).2.1 = true →
      0 < P.asked m (R.plan i m).1 := by
    intro i hi m hb
    exact lt_of_lt_of_le (paid_pos R m i hi hb) (hcap m (R.plan i m).1)
  have hval : ∀ s, (R.map (repair P d)).value E s = R.value E s := by
    intro s
    show R.mean (fun p => planValue E s (repair P d p)) = R.mean (planValue E s)
    refine mean_congr R _ _ (fun i hi => ?_)
    show planValue E s (repair P d (R.plan i)) = planValue E s (R.plan i)
    unfold planValue
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [repair_out P d (R.plan i) m s (hpaid i hi m)]
  have hcost : ∀ s, (R.map (repair P d)).cost E s = R.cost E s := by
    intro s
    show R.mean (fun p => planCost E s (repair P d p)) = R.mean (planCost E s)
    exact mean_congr R _ _ (fun i _ => repair_cost P d E s (R.plan i))
  refine ⟨X, Y, fx, fy, P, R.map (repair P d), hP, ?_, ?_, ?_, ?_⟩
  · intro i hi he
    obtain ⟨q, hq⟩ := hR i hi he
    refine ⟨(repair P d (R.plan i) m0).1, fun m => ?_⟩
    show (repair P d (R.plan i) m).1 = (repair P d (R.plan i) m0).1
    by_cases h0 : 0 < P.asked m0 (R.plan i m0).1
    · have h1 : 0 < P.asked m (R.plan i m).1 := by
        rw [hask he m, hq m, ← hq m0]
        exact h0
      rw [repair_yes P d (R.plan i) m h1, repair_yes P d (R.plan i) m0 h0, hq m, hq m0]
    · have h1 : ¬ 0 < P.asked m (R.plan i m).1 := by
        rw [hask he m, hq m, ← hq m0]
        exact h0
      rw [repair_no P d (R.plan i) m h1, repair_no P d (R.plan i) m0 h0]
      exact hd2 he m
  · intro m Q hQ
    obtain ⟨i, hi, hq⟩ := asked_witness (R.map (repair P d)) m Q hQ
    have hs := repair_supported P d (R.plan i) m hd
    have hq2 : (repair P d (R.plan i) m).1 = Q := hq
    rw [hq2] at hs
    exact hs
  · intro s
    rw [hval s]
    exact hv s
  · intro s
    rw [hcost s]
    exact hc s

/-! Interpolation between compulsory and unpaid optima -/

noncomputable def coin (θ : ℝ) : Bool → ℝ
  | true => θ
  | false => 1 - θ

theorem coin_nonneg (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ∀ b, 0 ≤ coin θ b := by
  intro b
  cases b
  · exact sub_nonneg.mpr h1
  · exact h0

theorem coin_total (θ : ℝ) : ∑ b, coin θ b = 1 := by
  rw [Fintype.sum_bool]
  show θ + (1 - θ) = 1
  linarith

/-- Follow P with probability θ and A otherwise. -/
noncomputable def blend [Fintype I] [Fintype J] [Fintype (Plan S U M)] (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy S U M I) (A : Policy S U M J) :
    Policy S U M (Bool × Plan S U M) :=
  compound (coin θ) (coin_nonneg θ h0 h1) (coin_total θ) (pairPolicy P A)

theorem blend_mean [Fintype I] [Fintype J] [Fintype (Plan S U M)] (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy S U M I) (A : Policy S U M J)
    (g : Plan S U M → ℝ) :
    (blend θ h0 h1 P A).mean g = θ * P.mean g + (1 - θ) * A.mean g := by
  unfold blend
  rw [compound_mean, Fintype.sum_bool]
  show θ * (canon P).mean g + (1 - θ) * (canon A).mean g =
    θ * P.mean g + (1 - θ) * A.mean g
  rw [canon_mean P g, canon_mean A g]

theorem blend_on [Fintype I] [Fintype J] [Fintype (Plan S U M)] (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (P : Policy S U M I) (A : Policy S U M J)
    (C : Plan S U M → Prop) (hP : P.On C) (hA : A.On C) : (blend θ h0 h1 P A).On C := by
  refine compound_on _ _ _ _ C (fun b => ?_)
  cases b
  · exact canon_on A C hA
  · exact canon_on P C hP

theorem idle_cost [Fintype M] [Fintype I] (early : Prop) (P : Policy S U M I)
    (E : Experiment S U M) (h : P.On (Idle early)) (s : S) : P.mean (planCost E s) = 0 := by
  refine mean_zero P (planCost E s) (fun i hi => ?_)
  unfold planCost
  refine Finset.sum_eq_zero (fun m _ => ?_)
  have hb : (P.plan i m).2.1 = false := (h i hi).2 m
  simp [hb]

theorem idle_paid [Fintype I] (early : Prop) (P : Policy S U M I)
    (h : P.On (Idle early)) (m : M) (Q : S → Bool) : P.mean (paysOne m Q) = 0 := by
  refine mean_zero P (paysOne m Q) (fun i hi => ?_)
  have hb : (P.plan i m).2.1 = false := (h i hi).2 m
  simp [paysOne, hb]

theorem cap_mix [Fintype M] [Fintype (Plan S U M)] (E : Experiment S U M) (early : Prop)
    (x F t v θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hx : ValueAt E (Idle early) x)
    (hF : ValueAt E (Forced early) F) (hv : v ≤ F) (ht : t ≤ θ * F + (1 - θ) * x) :
    CapCost E early v t θ := by
  obtain ⟨X, fx, A, hA, hAv⟩ := hx
  obtain ⟨Y, fy, P, hP, hPv⟩ := hF
  refine ⟨Y, _, fy, _, P, blend θ h0 h1 P A, ⟨hP, fun s => le_trans hv (hPv s)⟩,
    ?_, ?_, ?_, ?_⟩
  · exact blend_on θ h0 h1 P A (Timing early) (fun i hi => (hP i hi).1)
      (fun i hi => (hA i hi).1)
  · intro m Q
    show (blend θ h0 h1 P A).mean (paysOne m Q) ≤ P.mean (asksOne m Q)
    have h2 := idle_paid early A hA m Q
    have h3 : P.mean (paysOne m Q) ≤ P.mean (asksOne m Q) :=
      mean_mono P _ _ (paysOne_le m Q)
    have h4 : 0 ≤ P.mean (paysOne m Q) := by
      unfold Policy.mean
      exact Finset.sum_nonneg
        (fun i _ => mul_nonneg (P.nonneg i) (paysOne_nonneg m Q (P.plan i)))
    have h5 : θ * P.mean (paysOne m Q) ≤ P.mean (paysOne m Q) :=
      mul_le_of_le_one_left h4 h1
    rw [blend_mean, h2, mul_zero, add_zero]
    exact le_trans h5 h3
  · intro s
    show t ≤ (blend θ h0 h1 P A).mean (planValue E s)
    have a1 : F ≤ P.mean (planValue E s) := hPv s
    have a2 : x ≤ A.mean (planValue E s) := hAv s
    have a3 := mul_le_mul_of_nonneg_left a1 h0
    have a4 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.mpr h1)
    rw [blend_mean]
    linarith
  · intro s
    show (blend θ h0 h1 P A).mean (planCost E s) ≤ θ
    have a1 : P.mean (planCost E s) ≤ 1 := (cost_bounds P E s).2
    rw [blend_mean, idle_cost early A E hA s, mul_zero, add_zero]
    exact mul_le_of_le_one_right h0 a1

theorem cap_interpolation [Fintype M] [Fintype (Plan S U M)] (E : Experiment S U M)
    (early : Prop) (x F t v : ℝ) (hx : ValueAt E (Idle early) x)
    (hF : ValueAt E (Forced early) F) (hxt : x < t) (htF : t ≤ F) (hv : v ≤ F) :
    CapCost E early v t ((t - x) / (F - x)) := by
  have hgap : 0 < F - x := by linarith
  have h0 : 0 ≤ (t - x) / (F - x) := div_nonneg (by linarith) (le_of_lt hgap)
  have h1 : (t - x) / (F - x) ≤ 1 := (div_le_one hgap).mpr (by linarith)
  have hm : t - x = (t - x) / (F - x) * (F - x) := (div_eq_iff hgap.ne').mp rfl
  have e : ∀ θ : ℝ, θ * F + (1 - θ) * x = θ * (F - x) + x := by
    intro θ
    linarith
  refine cap_mix E early x F t v ((t - x) / (F - x)) h0 h1 hx hF hv ?_
  rw [e, ← hm]
  linarith

/-- General attainment and interpolation, in both sampling models. The values x and F are
    attained. For x < t ≤ F and every tolerance ε ≥ 0 all three minimum costs are attained,
    with 0 < t - x ≤ qJ ≤ qS ≤ qC ≤ (t - x) / (F - x). Both refit ratios are at most
    1 / (F - x). -/
theorem general_costs [Fintype S] [DecidableEq S] [Nonempty S] [Fintype U] [Fintype M]
    [DecidableEq M] (E : Experiment S U M) (early : Prop) :
    ∃ x F : ℝ,
      (ValueAt E (Idle early) x ∧ ∀ r, ValueAt E (Idle early) r → r ≤ x) ∧
      (ValueAt E (Forced early) F ∧ ∀ r, ValueAt E (Forced early) r → r ≤ F) ∧
      ∀ t ε : ℝ, x < t → t ≤ F → 0 ≤ ε → ∃ qJ qS qC : ℝ,
        (JointCost E (Timing early) t qJ ∧
          ∀ c, JointCost E (Timing early) t c → qJ ≤ c) ∧
        (SuppCost E early (F - ε) t qS ∧
          ∀ c, SuppCost E early (F - ε) t c → qS ≤ c) ∧
        (CapCost E early (F - ε) t qC ∧
          ∀ c, CapCost E early (F - ε) t c → qC ≤ c) ∧
        0 < t - x ∧ t - x ≤ qJ ∧ qJ ≤ qS ∧ qS ≤ qC ∧ qC ≤ (t - x) / (F - x) ∧
        qS / qJ ≤ 1 / (F - x) ∧ qC / qJ ≤ 1 / (F - x) := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  obtain ⟨u0, hu0⟩ := E.acceptable s0
  obtain ⟨x, hx, hxm⟩ := value_greatest E (Idle early)
    (fun _ => ((fun _ => false), false, u0, (fun _ => u0)))
    ⟨fun _ => ⟨fun _ => false, fun _ => rfl⟩, fun _ => rfl⟩ s0
  obtain ⟨F, hF, hFm⟩ := value_greatest E (Forced early)
    (fun _ => ((fun _ => false), true, u0, (fun _ => u0)))
    ⟨fun _ => ⟨fun _ => false, fun _ => rfl⟩, fun _ => rfl⟩ s0
  refine ⟨x, F, ⟨hx, hxm⟩, ⟨hF, hFm⟩, ?_⟩
  intro t ε hxt htF hε
  have hup := cap_interpolation E early x F t (F - ε) hx hF hxt htF (by linarith)
  obtain ⟨qC, hC, hCm⟩ := capped_least E early (F - ε) t s0 ⟨_, hup⟩
  have hSC := supp_of_cap E early (F - ε) t qC s0 hC
  obtain ⟨qS, hS, hSm⟩ := support_least E early (F - ε) t s0 ⟨_, hSC⟩
  have hJS := joint_of_supp E early (F - ε) t qS hS
  obtain ⟨qJ, hJ, hJm⟩ := joint_least E (Timing early) t s0 ⟨_, hJS⟩
  have h1 : 0 < t - x := by linarith
  have h2 : t - x ≤ qJ := joint_gap E early x t qJ hxm hJ
  have h3 : qJ ≤ qS := hJm qS hJS
  have h4 : qS ≤ qC := hSm qC hSC
  have h5 : qC ≤ (t - x) / (F - x) := hCm _ hup
  have h6 : 0 < F - x := by linarith
  have h7 : 0 < qJ := lt_of_lt_of_le h1 h2
  have h8 : (t - x) / (F - x) ≤ 1 / (F - x) * qJ := by
    have e : (t - x) / (F - x) = 1 / (F - x) * (t - x) := by
      rw [one_div, div_eq_mul_inv]
      exact mul_comm _ _
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (le_of_lt (one_div_pos.mpr h6))
  exact ⟨qJ, qS, qC, ⟨hJ, hJm⟩, ⟨hS, hSm⟩, ⟨hC, hCm⟩, h1, h2, h3, h4, h5,
    (div_le_iff₀ h7).mpr (le_trans h4 (le_trans h5 h8)),
    (div_le_iff₀ h7).mpr (le_trans h5 h8)⟩

/-! Positive tolerance -/

/-- Always purchase, and ignore the answer wherever p would not have purchased. -/
def forcePlan (p : Plan S U M) : Plan S U M :=
  fun m => ((p m).1, true, (p m).2.2.1,
    (if (p m).2.1 then (p m).2.2.2 else (fun _ => (p m).2.2.1)))

theorem force_forced (early : Prop) (p : Plan S U M) (h : Timing early p) :
    Forced early (forcePlan p) := by
  refine ⟨fun he => ?_, fun m => rfl⟩
  obtain ⟨q, hq⟩ := h he
  exact ⟨q, fun m => hq m⟩

theorem force_out (p : Plan S U M) (m : M) (s : S) :
    planOut (forcePlan p) m s = planOut p m s := by
  by_cases h : (p m).2.1 = true
  · simp [planOut, forcePlan, h]
  · simp [planOut, forcePlan, h]

theorem force_asks (m : M) (Q : S → Bool) (p : Plan S U M) :
    asksOne m Q (forcePlan p) = asksOne m Q p := rfl

/-- A policy with value at least t becomes compulsory by buying and ignoring the answer on
    skipped branches. It is therefore a capped refit of itself at eligibility level v ≤ t. -/
theorem cap_of_joint [Fintype M] (E : Experiment S U M) (early : Prop) (v t c : ℝ)
    (hvt : v ≤ t) (h : JointCost E (Timing early) t c) : CapCost E early v t c := by
  obtain ⟨X, fx, R, hR, hv, hc⟩ := h
  have hval : ∀ s, (R.map forcePlan).value E s = R.value E s := by
    intro s
    show R.mean (fun p => planValue E s (forcePlan p)) = R.mean (planValue E s)
    refine mean_congr R _ _ (fun i _ => ?_)
    show planValue E s (forcePlan (R.plan i)) = planValue E s (R.plan i)
    unfold planValue
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [force_out (R.plan i) m s]
  refine ⟨X, X, fx, fx, R.map forcePlan, R,
    ⟨map_on R forcePlan (Timing early) (Forced early) hR (force_forced early),
      fun s => ?_⟩, hR, fun m Q => ?_, hv, hc⟩
  · rw [hval s]
    exact le_trans hvt (hv s)
  · show R.mean (paysOne m Q) ≤ R.mean (fun p => asksOne m Q (forcePlan p))
    exact mean_mono R _ _
      (fun p => le_trans (paysOne_le m Q p) (le_of_eq (force_asks m Q p).symm))

/-- Some early compulsory lottery samples every question at every observation. -/
theorem full_support [fq : Fintype (S → Bool)] (early : Prop) (u : U) :
    ∃ X : Type, ∃ _ : Fintype X, ∃ W : Policy S U M X, W.On (Forced early) ∧
      ∀ (m : M) (Q : S → Bool), 0 < W.asked m Q := by
  have hne : Nonempty (S → Bool) := ⟨fun _ => false⟩
  have hw : 0 < 1 / (Fintype.card (S → Bool) : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨S → Bool, fq, Policy.mk (fun _ => 1 / (Fintype.card (S → Bool) : ℝ))
    (fun _ => le_of_lt hw) uniform_total (fun Q _ => (Q, true, u, (fun _ => u))),
    fun Q _ => ⟨fun _ => ⟨Q, fun _ => rfl⟩, fun _ => rfl⟩, fun m Q => ?_⟩
  refine asked_pos _ m Q ?_
  exact hw

/-- At positive tolerance a small full-support component makes every question eligible, so a
    support refit can follow any policy. -/
theorem supp_of_joint [Fintype M] [Fintype (S → Bool)] [Fintype (Plan S U M)]
    (E : Experiment S U M) (early : Prop) (F t c ε : ℝ) (s0 : S) (hε : 0 < ε)
    (hF : ValueAt E (Forced early) F) (h : JointCost E (Timing early) t c) :
    SuppCost E early (F - ε) t c := by
  obtain ⟨u0, hu0⟩ := E.acceptable s0
  obtain ⟨X, fx, P, hP, hPv⟩ := hF
  obtain ⟨Y, fy, R, hR, hv, hc⟩ := h
  obtain ⟨Z, fz, W, hW, hq⟩ := full_support (S := S) (M := M) early u0
  have hex : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ ε :=
    ⟨min ε 1, lt_min hε zero_lt_one, min_le_right ε 1, min_le_left ε 1⟩
  obtain ⟨θ, h0, h1, h2⟩ := hex
  have hF1 : F ≤ 1 := le_trans (hPv s0) (value_bounds P E s0).2
  refine ⟨_, Y, _, fy, blend θ (le_of_lt h0) h1 W P, R, ⟨?_, fun s => ?_⟩, hR,
    fun m Q _ => ?_, hv, hc⟩
  · exact blend_on θ (le_of_lt h0) h1 W P (Forced early) hW hP
  · show F - ε ≤ (blend θ (le_of_lt h0) h1 W P).mean (planValue E s)
    have a1 : F ≤ P.mean (planValue E s) := hPv s
    have a2 : 0 ≤ W.mean (planValue E s) := (value_bounds W E s).1
    have a3 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr h1)
    have a4 := mul_nonneg (le_of_lt h0) a2
    have a5 : θ * F ≤ θ := mul_le_of_le_one_right (le_of_lt h0) hF1
    rw [blend_mean]
    linarith
  · show 0 < (blend θ (le_of_lt h0) h1 W P).mean (asksOne m Q)
    have b1 : 0 < W.mean (asksOne m Q) := hq m Q
    have b2 : 0 ≤ P.mean (asksOne m Q) := asked_nonneg P m Q
    have b3 := mul_pos h0 b1
    have b4 := mul_nonneg (sub_nonneg.mpr h1) b2
    rw [blend_mean]
    linarith

/-- Effect of a positive tolerance, in both sampling models. For x < t ≤ F and every ε > 0
    the minimum support cost equals the unrestricted minimum. The capped minimum equals it
    once ε ≥ F - t, and the capped ratio never exceeds max 1 (1 / ε). -/
theorem positive_tolerance [Fintype S] [DecidableEq S] [Nonempty S] [Fintype U]
    [Fintype M] [DecidableEq M] (E : Experiment S U M) (early : Prop) :
    ∃ x F : ℝ,
      (ValueAt E (Idle early) x ∧ ∀ r, ValueAt E (Idle early) r → r ≤ x) ∧
      (ValueAt E (Forced early) F ∧ ∀ r, ValueAt E (Forced early) r → r ≤ F) ∧
      ∀ t ε : ℝ, x < t → t ≤ F → 0 < ε → ∃ qJ qC : ℝ,
        (JointCost E (Timing early) t qJ ∧
          ∀ c, JointCost E (Timing early) t c → qJ ≤ c) ∧
        (SuppCost E early (F - ε) t qJ ∧
          ∀ c, SuppCost E early (F - ε) t c → qJ ≤ c) ∧
        (CapCost E early (F - ε) t qC ∧
          ∀ c, CapCost E early (F - ε) t c → qC ≤ c) ∧
        (F - t ≤ ε → qC = qJ) ∧ qC / qJ ≤ max (1 : ℝ) (1 / ε) := by
  obtain ⟨x, F, hx, hF, hall⟩ := general_costs E early
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  refine ⟨x, F, hx, hF, ?_⟩
  intro t ε hxt htF hε
  obtain ⟨qJ, qS, qC, hJ, hS, hC, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hall t ε hxt htF (le_of_lt hε)
  have hpos : 0 < qJ := lt_of_lt_of_le h1 h2
  have hSJ : SuppCost E early (F - ε) t qJ :=
    supp_of_joint E early F t qJ ε s0 hε hF.1 hJ.1
  have hcap : F - t ≤ ε → qC = qJ := by
    intro he
    have hv : F - ε ≤ t := by linarith
    exact le_antisymm (hC.2 qJ (cap_of_joint E early (F - ε) t qJ hv hJ.1))
      (le_trans h3 h4)
  refine ⟨qJ, qC, hJ, ⟨hSJ, fun c hc => le_trans h3 (hS.2 c hc)⟩, hC, hcap, ?_⟩
  rcases le_total (F - t) ε with he | he
  · have a1 : qC / qJ ≤ 1 := (div_le_one hpos).mpr (le_of_eq (hcap he))
    exact le_trans a1 (le_max_left (1 : ℝ) (1 / ε))
  · have h8 : ε ≤ F - x := by linarith
    have h9 : 0 < F - x := by linarith
    have a1 : 1 / ε * ε = 1 :=
      (mul_comm (1 / ε) ε).trans (mul_one_div_cancel hε.ne')
    have a2 := mul_le_mul_of_nonneg_left h8 (le_of_lt (one_div_pos.mpr hε))
    rw [a1] at a2
    have a3 : 1 / (F - x) ≤ 1 / ε := (div_le_iff₀ h9).mpr a2
    exact le_trans h7 (le_trans a3 (le_max_right (1 : ℝ) (1 / ε)))

end FiniteCommitment

/-! ### Sampling form of capped refits and general tolerance thresholds
    Capped refits are defined by purchased-mass inequalities. The construction below draws the
    complete question profile from the eligible lottery itself, thins purchases, and keeps
    every statewise success and purchase probability. General thresholds are then infima. -/
namespace FiniteCommitment

variable {S U M I J : Type}

theorem ratio_le_one (a b : ℝ) (h : a ≤ b) (hb : 0 ≤ b) : a * Inv.inv b ≤ 1 := by
  by_cases h0 : b = 0
  · rw [h0, inv_zero, mul_zero]
    exact zero_le_one
  · exact le_trans (mul_le_mul_of_nonneg_right h (inv_nonneg.2 hb))
      (le_of_eq (mul_inv_cancel₀ h0))

theorem mul_shuffle (a b c d e : ℝ) :
    a * (b * (c * d) * e) = a * c * (d * (b * e)) := by
  rw [mul_assoc b, mul_assoc c, mul_left_comm b c, mul_left_comm b d, mul_assoc a c]

theorem pays_bought (m : M) (Q : S → Bool) (p : Plan S U M) (hb : (p m).2.1 = true) :
    paysOne m Q p = asksOne m Q p := by
  unfold paysOne
  exact QuestionCommitment.if_pos hb

theorem pays_free (m : M) (Q : S → Bool) (p : Plan S U M) (hb : ¬ (p m).2.1 = true) :
    paysOne m Q p = 0 := by
  unfold paysOne
  exact QuestionCommitment.if_neg hb

/-- Indicator that a plan skips the purchase at observation m. -/
noncomputable def skipOne (m : M) (p : Plan S U M) : ℝ :=
  if (p m).2.1 then (0 : ℝ) else 1

theorem skipOne_bought (m : M) (p : Plan S U M) (hb : (p m).2.1 = true) :
    skipOne m p = 0 := by
  unfold skipOne
  exact QuestionCommitment.if_pos hb

theorem skipOne_free (m : M) (p : Plan S U M) (hb : ¬ (p m).2.1 = true) :
    skipOne m p = 1 := by
  unfold skipOne
  exact QuestionCommitment.if_neg hb

theorem skipOne_nonneg (m : M) (p : Plan S U M) : 0 ≤ skipOne m p := by
  by_cases hb : (p m).2.1 = true
  · exact le_of_eq (skipOne_bought m p hb).symm
  · exact le_trans zero_le_one (le_of_eq (skipOne_free m p hb).symm)

/-- Probability of skipping the purchase at observation m. -/
noncomputable def Policy.skipped [Fintype I] (P : Policy S U M I) (m : M) : ℝ :=
  P.mean (skipOne m)

theorem skipped_nonneg [Fintype I] (P : Policy S U M I) (m : M) : 0 ≤ P.skipped m := by
  have h0 : P.skipped m = ∑ i, P.w i * skipOne m (P.plan i) := rfl
  rw [h0]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (P.nonneg i) (skipOne_nonneg m (P.plan i)))

theorem skipped_pos [Fintype I] (P : Policy S U M I) (m : M) (i : I) (hi : 0 < P.w i)
    (hb : ¬ (P.plan i m).2.1 = true) : 0 < P.skipped m := by
  have h0 : P.skipped m = ∑ k, P.w k * skipOne m (P.plan k) := rfl
  have h1 : P.w i * skipOne m (P.plan i) ≤ ∑ k, P.w k * skipOne m (P.plan k) :=
    Finset.single_le_sum (f := fun k => P.w k * skipOne m (P.plan k))
      (fun k _ => mul_nonneg (P.nonneg k) (skipOne_nonneg m (P.plan k))) (Finset.mem_univ i)
  rw [skipOne_free m (P.plan i) hb, mul_one] at h1
  rw [h0]
  exact lt_of_lt_of_le hi h1

/-! Matching the purchased questions of a refit with the lottery that caps them -/

theorem match_term [Fintype I] (P : Policy S U M I) (m : M) (p : Plan S U M)
    (h : (S → Bool) → ℝ) (i : I) :
    asksOne m (P.plan i m).1 p * Inv.inv (P.asked m (P.plan i m).1) * h (P.plan i m).1 =
      asksOne m (p m).1 (P.plan i) * (Inv.inv (P.asked m (p m).1) * h (p m).1) := by
  by_cases e : (P.plan i m).1 = (p m).1
  · have h1 : asksOne m (P.plan i m).1 p = 1 := by
      rw [e]
      exact asksOne_self m p
    have h2 : asksOne m (p m).1 (P.plan i) = 1 := by
      rw [← e]
      exact asksOne_self m (P.plan i)
    rw [h1, h2, e]
    simp only [one_mul]
  · have h1 : asksOne m (P.plan i m).1 p = 0 := asksOne_ne m _ p (fun q => e q.symm)
    have h2 : asksOne m (p m).1 (P.plan i) = 0 := asksOne_ne m _ (P.plan i) e
    rw [h1, h2]
    simp only [zero_mul]

theorem match_sum [Fintype I] (P : Policy S U M I) (m : M) (p : Plan S U M)
    (h : (S → Bool) → ℝ) (hp : 0 < P.asked m (p m).1) :
    ∑ i, P.w i * (asksOne m (P.plan i m).1 p * Inv.inv (P.asked m (P.plan i m).1) *
      h (P.plan i m).1) = h (p m).1 := by
  have h1 : ∀ i, P.w i * (asksOne m (P.plan i m).1 p * Inv.inv (P.asked m (P.plan i m).1) *
      h (P.plan i m).1) =
      (P.w i * asksOne m (p m).1 (P.plan i)) * (Inv.inv (P.asked m (p m).1) * h (p m).1) := by
    intro i
    rw [match_term P m p h i]
    exact (mul_assoc _ _ _).symm
  have h2 : ∑ i, P.w i * asksOne m (p m).1 (P.plan i) = P.asked m (p m).1 := rfl
  refine (Finset.sum_congr rfl (fun i _ => h1 i)).trans ?_
  rw [← Finset.sum_mul, h2, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp), one_mul]

/-- Averaging the conditional purchase probabilities over the capping lottery returns the
    total purchase probability of the refit. -/
theorem paid_ratio_sum [Fintype I] [Fintype J] (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (m : M) :
    ∑ i, P.w i * (R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1)) =
      ∑ j, R.w j * (if (R.plan j m).2.1 then (1 : ℝ) else 0) := by
  have h1 : ∀ i, P.w i * (R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1)) =
      ∑ j, R.w j * (P.w i * (paysOne m (P.plan i m).1 (R.plan j) *
        Inv.inv (P.asked m (P.plan i m).1))) := by
    intro i
    have h0 : R.paid m (P.plan i m).1 =
        ∑ j, R.w j * paysOne m (P.plan i m).1 (R.plan j) := rfl
    rw [h0, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_assoc (R.w j)]
    exact mul_left_comm _ _ _
  refine (Finset.sum_congr rfl (fun i _ => h1 i)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.mul_sum]
  by_cases hj : 0 < R.w j
  · by_cases hb : (R.plan j m).2.1 = true
    · have hpos : 0 < P.asked m (R.plan j m).1 :=
        lt_of_lt_of_le (paid_pos R m j hj hb) (hcap m _)
      have h4 : ∀ i, P.w i * (paysOne m (P.plan i m).1 (R.plan j) *
          Inv.inv (P.asked m (P.plan i m).1)) =
          P.w i * (asksOne m (P.plan i m).1 (R.plan j) *
            Inv.inv (P.asked m (P.plan i m).1) * (1 : ℝ)) := by
        intro i
        rw [pays_bought m _ (R.plan j) hb, mul_one]
      have h5 : ∑ i, P.w i * (paysOne m (P.plan i m).1 (R.plan j) *
          Inv.inv (P.asked m (P.plan i m).1)) = 1 :=
        (Finset.sum_congr rfl (fun i _ => h4 i)).trans
          (match_sum P m (R.plan j) (fun _ => (1 : ℝ)) hpos)
      rw [h5, QuestionCommitment.if_pos hb]
    · have h6 : ∑ i, P.w i * (paysOne m (P.plan i m).1 (R.plan j) *
          Inv.inv (P.asked m (P.plan i m).1)) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [pays_free m _ (R.plan j) hb, zero_mul, mul_zero]
      rw [h6, QuestionCommitment.if_neg hb]
  · have hz : R.w j = 0 := le_antisymm (not_lt.1 hj) (R.nonneg j)
    simp only [hz, zero_mul]

/-- The residual probability left after thinning is the skipping probability of the refit. -/
theorem residual_sum [Fintype I] [Fintype J] (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (m : M) :
    ∑ i, P.w i * (1 - R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1)) =
      R.skipped m := by
  have h1 := paid_ratio_sum P R hcap m
  have h2 : ∑ i, P.w i * (1 - R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1)) =
      (∑ i, P.w i) -
        ∑ i, P.w i * (R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_sub, mul_one]
  have h3 : R.skipped m =
      (∑ j, R.w j) - ∑ j, R.w j * (if (R.plan j m).2.1 then (1 : ℝ) else 0) := by
    have h0 : R.skipped m = ∑ j, R.w j * skipOne m (R.plan j) := rfl
    rw [h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hb : (R.plan j m).2.1 = true
    · rw [skipOne_bought m (R.plan j) hb, QuestionCommitment.if_pos hb, mul_zero, mul_one,
        sub_self]
    · rw [skipOne_free m (R.plan j) hb, QuestionCommitment.if_neg hb, mul_zero, mul_one,
        sub_zero]
  rw [h2, h3, h1, P.total, R.total]

theorem residual_zero [Fintype I] [Fintype J] (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (m : M) (i : I) (hi : 0 < P.w i)
    (hr : R.skipped m = 0) :
    1 - R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1) = 0 := by
  have hy : ∀ k, 0 ≤ 1 - R.paid m (P.plan k m).1 * Inv.inv (P.asked m (P.plan k m).1) :=
    fun k => sub_nonneg.2 (ratio_le_one _ _ (hcap m _) (asked_nonneg P m _))
  have h1 : P.w i * (1 - R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1)) ≤
      ∑ k, P.w k * (1 - R.paid m (P.plan k m).1 * Inv.inv (P.asked m (P.plan k m).1)) :=
    Finset.single_le_sum
      (f := fun k => P.w k *
        (1 - R.paid m (P.plan k m).1 * Inv.inv (P.asked m (P.plan k m).1)))
      (fun k _ => mul_nonneg (P.nonneg k) (hy k)) (Finset.mem_univ i)
  rw [residual_sum P R hcap m, hr] at h1
  refine Classical.byContradiction (fun hne => ?_)
  have h2 : 0 < 1 - R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1) :=
    lt_of_le_of_ne (hy i) (fun e => hne e.symm)
  exact absurd h1 (not_le.2 (mul_pos hi h2))

/-- Conditional choice of a refit atom j at observation m, given that the capping lottery
    sampled Q. Purchasing atoms must match Q and receive their mass divided by the mass of Q.
    The residual probability follows the conditional law of the skipping atoms. -/
noncomputable def kern [Fintype I] [Fintype J] (P : Policy S U M I) (R : Policy S U M J)
    (m : M) (Q : S → Bool) (j : J) : ℝ :=
  R.w j * (if (R.plan j m).2.1 then asksOne m Q (R.plan j) * Inv.inv (P.asked m Q)
    else (1 - R.paid m Q * Inv.inv (P.asked m Q)) * Inv.inv (R.skipped m))

theorem kern_nonneg [Fintype I] [Fintype J] (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (m : M) (Q : S → Bool) (j : J) :
    0 ≤ kern P R m Q j := by
  have h1 : 0 ≤ Inv.inv (P.asked m Q) := inv_nonneg.2 (asked_nonneg P m Q)
  have h2 : R.paid m Q * Inv.inv (P.asked m Q) ≤ 1 :=
    ratio_le_one _ _ (hcap m Q) (asked_nonneg P m Q)
  have h3 : 0 ≤ Inv.inv (R.skipped m) := inv_nonneg.2 (skipped_nonneg R m)
  unfold kern
  refine mul_nonneg (R.nonneg j) ?_
  by_cases hb : (R.plan j m).2.1 = true
  · rw [QuestionCommitment.if_pos hb]
    exact mul_nonneg (asksOne_nonneg m Q (R.plan j)) h1
  · rw [QuestionCommitment.if_neg hb]
    exact mul_nonneg (sub_nonneg.2 h2) h3

/-- The conditional choice is a probability distribution at every sampled question. Full
    purchase is covered because the residual then vanishes. -/
theorem kern_total [Fintype I] [Fintype J] (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (i : I) (hi : 0 < P.w i) (m : M) :
    ∑ j, kern P R m (P.plan i m).1 j = 1 := by
  have h1 : ∀ j, kern P R m (P.plan i m).1 j =
      R.w j * paysOne m (P.plan i m).1 (R.plan j) * Inv.inv (P.asked m (P.plan i m).1) +
        R.w j * skipOne m (R.plan j) *
          ((1 - R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1)) *
            Inv.inv (R.skipped m)) := by
    intro j
    unfold kern
    by_cases hb : (R.plan j m).2.1 = true
    · rw [QuestionCommitment.if_pos hb, pays_bought m _ (R.plan j) hb,
        skipOne_bought m (R.plan j) hb, mul_zero, zero_mul, add_zero, mul_assoc]
    · rw [QuestionCommitment.if_neg hb, pays_free m _ (R.plan j) hb,
        skipOne_free m (R.plan j) hb, mul_zero, zero_mul, zero_add, mul_one]
  have h2 : ∑ j, R.w j * paysOne m (P.plan i m).1 (R.plan j) =
      R.paid m (P.plan i m).1 := rfl
  have h3 : ∑ j, R.w j * skipOne m (R.plan j) = R.skipped m := rfl
  refine (Finset.sum_congr rfl (fun j _ => h1 j)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h2, h3]
  by_cases hr : R.skipped m = 0
  · have hx := residual_zero P R hcap m i hi hr
    rw [hx, zero_mul, mul_zero, add_zero]
    exact (sub_eq_zero.1 hx).symm
  · have h5 : R.skipped m *
        ((1 - R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1)) *
          Inv.inv (R.skipped m)) =
        1 - R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1) := by
      rw [mul_left_comm, mul_inv_cancel₀ hr, mul_one]
    rw [h5]
    linarith

/-- Drawing the question from P and then a refit atom from the conditional choice reproduces
    every statistic of R that ignores unpurchased questions. -/
theorem kern_avg [Fintype I] [Fintype J] (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (m : M)
    (g : (S → Bool) → Bool × U × (Bool → U) → ℝ)
    (hg : ∀ Q Q' l, ¬ l.1 = true → g Q l = g Q' l) :
    ∑ i, P.w i * ∑ j, kern P R m (P.plan i m).1 j * g (P.plan i m).1 (R.plan j m).2 =
      ∑ j, R.w j * g (R.plan j m).1 (R.plan j m).2 := by
  have h1 : ∀ i, P.w i * ∑ j, kern P R m (P.plan i m).1 j *
      g (P.plan i m).1 (R.plan j m).2 =
      ∑ j, P.w i * (kern P R m (P.plan i m).1 j * g (P.plan i m).1 (R.plan j m).2) := by
    intro i
    rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl (fun i _ => h1 i)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : 0 < R.w j
  · by_cases hb : (R.plan j m).2.1 = true
    · have hpos : 0 < P.asked m (R.plan j m).1 :=
        lt_of_lt_of_le (paid_pos R m j hj hb) (hcap m _)
      have h2 : ∀ i, P.w i * (kern P R m (P.plan i m).1 j *
          g (P.plan i m).1 (R.plan j m).2) =
          R.w j * (P.w i * (asksOne m (P.plan i m).1 (R.plan j) *
            Inv.inv (P.asked m (P.plan i m).1) * g (P.plan i m).1 (R.plan j m).2)) := by
        intro i
        unfold kern
        rw [QuestionCommitment.if_pos hb, mul_assoc (R.w j)]
        exact mul_left_comm _ _ _
      have h3 : ∑ i, P.w i * (asksOne m (P.plan i m).1 (R.plan j) *
          Inv.inv (P.asked m (P.plan i m).1) * g (P.plan i m).1 (R.plan j m).2) =
          g (R.plan j m).1 (R.plan j m).2 :=
        match_sum P m (R.plan j) (fun Q => g Q (R.plan j m).2) hpos
      refine (Finset.sum_congr rfl (fun i _ => h2 i)).trans ?_
      rw [← Finset.mul_sum, h3]
    · have hs : 0 < R.skipped m := skipped_pos R m j hj hb
      have h2 : ∀ i, P.w i * (kern P R m (P.plan i m).1 j *
          g (P.plan i m).1 (R.plan j m).2) =
          (P.w i * (1 - R.paid m (P.plan i m).1 * Inv.inv (P.asked m (P.plan i m).1))) *
            (Inv.inv (R.skipped m) * (R.w j * g (R.plan j m).1 (R.plan j m).2)) := by
        intro i
        unfold kern
        rw [QuestionCommitment.if_neg hb,
          hg (P.plan i m).1 (R.plan j m).1 (R.plan j m).2 hb]
        exact mul_shuffle _ _ _ _ _
      refine (Finset.sum_congr rfl (fun i _ => h2 i)).trans ?_
      rw [← Finset.sum_mul, residual_sum P R hcap m, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hs), one_mul]
  · have hz : R.w j = 0 := le_antisymm (not_lt.1 hj) (R.nonneg j)
    rw [hz, zero_mul]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    unfold kern
    simp only [hz, zero_mul, mul_zero]

/-! Independent conditional choices across observations -/

theorem prod_sum_all [Fintype M] [DecidableEq M] [Fintype J] (a : M → J → ℝ) :
    ∏ m, ∑ j, a m j = ∑ y : M → J, ∏ m, a m (y m) := by
  simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem pi_marginal [Fintype M] [DecidableEq M] [Fintype J] (a : M → J → ℝ)
    (h1 : ∀ m, ∑ j, a m j = 1) (m0 : M) (f : J → ℝ) :
    ∑ y : M → J, (∏ m, a m (y m)) * f (y m0) = ∑ j, a m0 j * f j := by
  have e0 : m0 = m0 := rfl
  have h2 : ∀ y : M → J, (∏ m, a m (y m)) * f (y m0) =
      ∏ m, (a m (y m) * (if m = m0 then f (y m) else (1 : ℝ))) := by
    intro y
    have h4 : ∀ m : M, m ∈ (Finset.univ : Finset M) → m ≠ m0 →
        (if m = m0 then f (y m) else (1 : ℝ)) = 1 :=
      fun m _ hm => QuestionCommitment.if_neg hm
    have h5 : ∏ m, (if m = m0 then f (y m) else (1 : ℝ)) =
        (if m0 = m0 then f (y m0) else (1 : ℝ)) :=
      Finset.prod_eq_single m0 h4 (fun h => absurd (Finset.mem_univ m0) h)
    have h3 : ∏ m, (if m = m0 then f (y m) else (1 : ℝ)) = f (y m0) := by
      rw [h5, QuestionCommitment.if_pos e0]
    rw [Finset.prod_mul_distrib, h3]
  have h6 : ∀ m : M, m ∈ (Finset.univ : Finset M) → m ≠ m0 →
      ∑ j, a m j * (if m = m0 then f j else (1 : ℝ)) = 1 := by
    intro m _ hm
    have h7 : ∀ j, a m j * (if m = m0 then f j else (1 : ℝ)) = a m j := by
      intro j
      rw [QuestionCommitment.if_neg hm, mul_one]
    exact (Finset.sum_congr rfl (fun j _ => h7 j)).trans (h1 m)
  have h8 : ∏ m, ∑ j, a m j * (if m = m0 then f j else (1 : ℝ)) =
      ∑ j, a m0 j * (if m0 = m0 then f j else (1 : ℝ)) :=
    Finset.prod_eq_single m0 h6 (fun h => absurd (Finset.mem_univ m0) h)
  have h9 : ∏ m, ∑ j, a m j * (if m = m0 then f j else (1 : ℝ)) =
      ∑ y : M → J, ∏ m, (a m (y m) * (if m = m0 then f (y m) else (1 : ℝ))) :=
    prod_sum_all (fun m j => a m j * (if m = m0 then f j else (1 : ℝ)))
  have h10 : ∀ j, a m0 j * (if m0 = m0 then f j else (1 : ℝ)) = a m0 j * f j := by
    intro j
    rw [QuestionCommitment.if_pos e0]
  exact (Finset.sum_congr rfl (fun y _ => h2 y)).trans
    (h9.symm.trans (h8.trans (Finset.sum_congr rfl (fun j _ => h10 j))))

/-- Draw an atom of P, then draw refit atoms independently across observations. -/
noncomputable def coupledWeight [Fintype M] [Fintype I] [Fintype J] (P : Policy S U M I)
    (R : Policy S U M J) (x : I × (M → J)) : ℝ :=
  P.w x.1 * ∏ m, kern P R m (P.plan x.1 m).1 (x.2 m)

theorem coupledWeight_nonneg [Fintype M] [Fintype I] [Fintype J] (P : Policy S U M I)
    (R : Policy S U M J) (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (x : I × (M → J)) :
    0 ≤ coupledWeight P R x := by
  unfold coupledWeight
  exact mul_nonneg (P.nonneg x.1)
    (Finset.prod_nonneg (fun m _ => kern_nonneg P R hcap m _ _))

/-- The atom of P keeps its own weight after the conditional choices are summed out. -/
theorem coupled_row [Fintype M] [DecidableEq M] [Fintype I] [Fintype J]
    (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (i : I) :
    ∑ y : M → J, coupledWeight P R (i, y) = P.w i := by
  have h3 : ∑ y : M → J, coupledWeight P R (i, y) =
      ∑ y : M → J, P.w i * ∏ m, kern P R m (P.plan i m).1 (y m) := rfl
  have h4 : ∏ m, ∑ j, kern P R m (P.plan i m).1 j =
      ∑ y : M → J, ∏ m, kern P R m (P.plan i m).1 (y m) :=
    prod_sum_all (fun m j => kern P R m (P.plan i m).1 j)
  rw [h3, ← Finset.mul_sum, ← h4]
  by_cases hi : 0 < P.w i
  · have h5 : ∏ m, ∑ j, kern P R m (P.plan i m).1 j = 1 :=
      Finset.prod_eq_one (fun m _ => kern_total P R hcap i hi m)
    rw [h5, mul_one]
  · have hz : P.w i = 0 := le_antisymm (not_lt.1 hi) (P.nonneg i)
    rw [hz, zero_mul]

theorem coupled_total [Fintype M] [DecidableEq M] [Fintype I] [Fintype J]
    (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) :
    ∑ x : I × (M → J), coupledWeight P R x = 1 := by
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl (fun i _ => coupled_row P R hcap i)).trans P.total

/-- Sample questions from P itself and take purchase decisions, decoders and unpaid actions
    from the conditionally chosen atoms of R. -/
noncomputable def coupled [Fintype M] [DecidableEq M] [Fintype I] [Fintype J]
    (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) : Policy S U M (I × (M → J)) :=
  Policy.mk (coupledWeight P R) (coupledWeight_nonneg P R hcap) (coupled_total P R hcap)
    (fun x m => ((P.plan x.1 m).1, (R.plan (x.2 m) m).2))

/-- Statistics at one observation that ignore unpurchased questions agree with those of R. -/
theorem coupled_local [Fintype M] [DecidableEq M] [Fintype I] [Fintype J]
    (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (m : M)
    (g : (S → Bool) → Bool × U × (Bool → U) → ℝ)
    (hg : ∀ Q Q' l, ¬ l.1 = true → g Q l = g Q' l) :
    (coupled P R hcap).mean (fun p => g (p m).1 (p m).2) =
      R.mean (fun p => g (p m).1 (p m).2) := by
  have h0 : (coupled P R hcap).mean (fun p => g (p m).1 (p m).2) =
      ∑ x : I × (M → J), coupledWeight P R x *
        g (P.plan x.1 m).1 (R.plan (x.2 m) m).2 := rfl
  have h1 : ∀ i, ∑ y : M → J, coupledWeight P R (i, y) *
      g (P.plan i m).1 (R.plan (y m) m).2 =
      P.w i * ∑ j, kern P R m (P.plan i m).1 j * g (P.plan i m).1 (R.plan j m).2 := by
    intro i
    have hw : ∀ y : M → J, coupledWeight P R (i, y) =
        P.w i * ∏ k, kern P R k (P.plan i k).1 (y k) := fun y => rfl
    by_cases hi : 0 < P.w i
    · have h2 : ∑ y : M → J, (∏ k, kern P R k (P.plan i k).1 (y k)) *
          g (P.plan i m).1 (R.plan (y m) m).2 =
          ∑ j, kern P R m (P.plan i m).1 j * g (P.plan i m).1 (R.plan j m).2 :=
        pi_marginal (fun k j => kern P R k (P.plan i k).1 j)
          (fun k => kern_total P R hcap i hi k) m
          (fun j => g (P.plan i m).1 (R.plan j m).2)
      have h3 : ∀ y : M → J, coupledWeight P R (i, y) *
          g (P.plan i m).1 (R.plan (y m) m).2 =
          P.w i * ((∏ k, kern P R k (P.plan i k).1 (y k)) *
            g (P.plan i m).1 (R.plan (y m) m).2) := by
        intro y
        rw [hw y]
        exact mul_assoc _ _ _
      refine (Finset.sum_congr rfl (fun y _ => h3 y)).trans ?_
      rw [← Finset.mul_sum, h2]
    · have hz : P.w i = 0 := le_antisymm (not_lt.1 hi) (P.nonneg i)
      rw [hz, zero_mul]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      rw [hw y, hz, zero_mul, zero_mul]
  rw [h0, Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl (fun i _ => h1 i)).trans (kern_avg P R hcap m g hg)

/-- R draws its complete question profile, jointly over observations, from the lottery of P. -/
def SameDraw [Fintype I] [Fintype J] (R : Policy S U M J) (P : Policy S U M I) : Prop :=
  ∀ g : (M → S → Bool) → ℝ,
    R.mean (fun p => g (fun m => (p m).1)) = P.mean (fun p => g (fun m => (p m).1))

theorem same_asked [Fintype I] [Fintype J] (R : Policy S U M J) (P : Policy S U M I)
    (h : SameDraw R P) (m : M) (Q : S → Bool) : R.asked m Q = P.asked m Q :=
  h (fun q => @ite ℝ (q m = Q) (Classical.propDecidable (q m = Q)) 1 0)

theorem coupled_draw [Fintype M] [DecidableEq M] [Fintype I] [Fintype J]
    (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) : SameDraw (coupled P R hcap) P := by
  intro g
  have h0 : (coupled P R hcap).mean (fun p => g (fun m => (p m).1)) =
      ∑ x : I × (M → J), coupledWeight P R x * g (fun m => (P.plan x.1 m).1) := rfl
  have h1 : ∀ i, ∑ y : M → J, coupledWeight P R (i, y) * g (fun m => (P.plan i m).1) =
      P.w i * g (fun m => (P.plan i m).1) := by
    intro i
    rw [← Finset.sum_mul, coupled_row P R hcap i]
  have h2 : P.mean (fun p => g (fun m => (p m).1)) =
      ∑ i, P.w i * g (fun m => (P.plan i m).1) := rfl
  rw [h0, h2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => h1 i)

theorem coupled_on [Fintype M] [DecidableEq M] [Fintype I] [Fintype J] (early : Prop)
    (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (hP : P.On (Timing early)) :
    (coupled P R hcap).On (Timing early) := by
  intro x hx e
  have hx1 : 0 < P.w x.1 * ∏ m, kern P R m (P.plan x.1 m).1 (x.2 m) := hx
  have hi : 0 < P.w x.1 := by
    refine Classical.byContradiction (fun hn => ?_)
    have hz : P.w x.1 = 0 := le_antisymm (not_lt.1 hn) (P.nonneg x.1)
    rw [hz, zero_mul] at hx1
    exact lt_irrefl 0 hx1
  have h1 : Timing early (P.plan x.1) := hP x.1 hi
  have h2 : SingleQuestion (P.plan x.1) := h1 e
  obtain ⟨q, hq⟩ := h2
  exact ⟨q, fun m => hq m⟩

/-! Statewise performance as a sum of statistics at single observations -/

theorem mean_obs [Fintype M] [Fintype I] (P : Policy S U M I) (c : M → ℝ)
    (g : M → Plan S U M → ℝ) :
    P.mean (fun p => ∑ m, c m * g m p) = ∑ m, c m * P.mean (g m) := by
  have h0 : P.mean (fun p => ∑ m, c m * g m p) =
      ∑ i, P.w i * ∑ m, c m * g m (P.plan i) := rfl
  have h1 : ∀ i, P.w i * ∑ m, c m * g m (P.plan i) =
      ∑ m, c m * (P.w i * g m (P.plan i)) := by
    intro i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => mul_left_comm _ _ _)
  have h2 : ∀ m, ∑ i, c m * (P.w i * g m (P.plan i)) = c m * P.mean (g m) := by
    intro m
    have h3 : c m * P.mean (g m) = c m * ∑ i, P.w i * g m (P.plan i) := rfl
    rw [h3, Finset.mul_sum]
  rw [h0]
  refine (Finset.sum_congr rfl (fun i _ => h1 i)).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun m _ => h2 m)

noncomputable def hitStat [Fintype M] (E : Experiment S U M) (s : S) (Q : S → Bool)
    (l : Bool × U × (Bool → U)) : ℝ :=
  if E.acc (if l.1 then l.2.2 (Q s) else l.2.1) s then (1 : ℝ) else 0

theorem hitStat_free [Fintype M] (E : Experiment S U M) (s : S) (Q Q' : S → Bool)
    (l : Bool × U × (Bool → U)) (hl : ¬ l.1 = true) :
    hitStat E s Q l = hitStat E s Q' l := by
  have h : ∀ T : S → Bool,
      hitStat E s T l = (if E.acc l.2.1 s then (1 : ℝ) else 0) := by
    intro T
    unfold hitStat
    rw [QuestionCommitment.if_neg hl]
  exact (h Q).trans (h Q').symm

theorem value_obs [Fintype M] [Fintype I] (P : Policy S U M I) (E : Experiment S U M)
    (s : S) : P.value E s =
      ∑ m, E.law s m * P.mean (fun p => hitStat E s (p m).1 (p m).2) :=
  mean_obs P (fun m => E.law s m) (fun m p => hitStat E s (p m).1 (p m).2)

noncomputable def buyStat (_Q : S → Bool) (l : Bool × U × (Bool → U)) : ℝ :=
  if l.1 then (1 : ℝ) else 0

theorem cost_obs [Fintype M] [Fintype I] (P : Policy S U M I) (E : Experiment S U M)
    (s : S) : P.cost E s =
      ∑ m, E.law s m * P.mean (fun p => buyStat (p m).1 (p m).2) :=
  mean_obs P (fun m => E.law s m) (fun m p => buyStat (p m).1 (p m).2)

noncomputable def payStat (Q T : S → Bool) (l : Bool × U × (Bool → U)) : ℝ :=
  if l.1 then @ite ℝ (T = Q) (Classical.propDecidable (T = Q)) 1 0 else 0

theorem payStat_free (Q T T' : S → Bool) (l : Bool × U × (Bool → U))
    (hl : ¬ l.1 = true) : payStat Q T l = payStat Q T' l := by
  have h : ∀ V : S → Bool, payStat Q V l = 0 := by
    intro V
    unfold payStat
    exact QuestionCommitment.if_neg hl
  exact (h T).trans (h T').symm

theorem coupled_value [Fintype M] [DecidableEq M] [Fintype I] [Fintype J]
    (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (E : Experiment S U M) (s : S) :
    (coupled P R hcap).value E s = R.value E s := by
  rw [value_obs (coupled P R hcap) E s, value_obs R E s]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [coupled_local P R hcap m (hitStat E s) (hitStat_free E s)]

theorem coupled_cost [Fintype M] [DecidableEq M] [Fintype I] [Fintype J]
    (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (E : Experiment S U M) (s : S) :
    (coupled P R hcap).cost E s = R.cost E s := by
  rw [cost_obs (coupled P R hcap) E s, cost_obs R E s]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [coupled_local P R hcap m buyStat (fun _ _ _ _ => rfl)]

theorem coupled_paid [Fintype M] [DecidableEq M] [Fintype I] [Fintype J]
    (P : Policy S U M I) (R : Policy S U M J)
    (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) (m : M) (Q : S → Bool) :
    (coupled P R hcap).paid m Q = R.paid m Q :=
  coupled_local P R hcap m (payStat Q) (payStat_free Q)

/-- Coupling for capped refits. If the purchased masses of R are capped by the lottery of P,
    some policy samples its questions from the lottery of P itself, in the same sampling
    model, and has the purchased masses, statewise success and statewise cost of R. -/
theorem capped_coupling [Fintype M] [DecidableEq M] [Fintype I] [Fintype J]
    (E : Experiment S U M) (early : Prop) (P : Policy S U M I) (R : Policy S U M J)
    (hP : P.On (Timing early)) (hcap : ∀ m Q, R.paid m Q ≤ P.asked m Q) :
    ∃ T : Policy S U M (I × (M → J)), T.On (Timing early) ∧ SameDraw T P ∧
      (∀ m Q, T.asked m Q = P.asked m Q) ∧ (∀ m Q, T.paid m Q = R.paid m Q) ∧
      (∀ s, T.value E s = R.value E s) ∧ ∀ s, T.cost E s = R.cost E s :=
  ⟨coupled P R hcap, coupled_on early P R hcap hP, coupled_draw P R hcap,
    fun m Q => same_asked _ P (coupled_draw P R hcap) m Q,
    fun m Q => coupled_paid P R hcap m Q,
    fun s => coupled_value P R hcap E s, fun s => coupled_cost P R hcap E s⟩

/-- Capped refitting in sampling form. The refit draws its questions from one eligible lottery
    and may only decide when to purchase them and how to act. -/
def DrawCost [Fintype M] (E : Experiment S U M) (early : Prop) (v t c : ℝ) : Prop :=
  ∃ X : Type, ∃ Y : Type, ∃ _ : Fintype X, ∃ _ : Fintype Y,
    ∃ P : Policy S U M X, ∃ R : Policy S U M Y,
      Eligible E early v P ∧ R.On (Timing early) ∧ SameDraw R P ∧
        (∀ s, t ≤ R.value E s) ∧ ∀ s, R.cost E s ≤ c

/-- The sampling form and the mass inequalities define the same capped problem. -/
theorem draw_iff_cap [Fintype M] [DecidableEq M] (E : Experiment S U M) (early : Prop)
    (v t c : ℝ) : DrawCost E early v t c ↔ CapCost E early v t c := by
  constructor
  · intro h
    obtain ⟨X, Y, fX, fY, P, R, hP, hR, hD, hv, hc⟩ := h
    refine ⟨X, Y, fX, fY, P, R, hP, hR, fun m Q => ?_, hv, hc⟩
    rw [← same_asked R P hD m Q]
    exact mean_mono R (paysOne m Q) (asksOne m Q) (fun p => paysOne_le m Q p)
  · intro h
    obtain ⟨X, Y, fX, fY, P, R, hP, hR, hcap, hv, hc⟩ := h
    have hP1 : ∀ i, 0 < P.w i → Forced early (P.plan i) := hP.1
    have hT : P.On (Timing early) := fun i hi => (hP1 i hi).1
    obtain ⟨T, hT1, hT2, _, _, hT3, hT4⟩ := capped_coupling E early P R hT hcap
    refine ⟨X, X × (M → Y), fX, inferInstance, P, T, hP, hT1, hT2, fun s => ?_,
      fun s => ?_⟩
    · rw [hT3 s]
      exact hv s
    · rw [hT4 s]
      exact hc s

/-! General infimum costs and tolerance thresholds -/

/-- Infimum cost of unrestricted design at value t. -/
noncomputable def jointInf [Fintype M] (E : Experiment S U M) (early : Prop) (t : ℝ) : ℝ :=
  sInf (setOf (fun c : ℝ => JointCost E (Timing early) t c))

/-- Infimum cost of a capped refit at tolerance ε. -/
noncomputable def capInf [Fintype M] (E : Experiment S U M) (early : Prop)
    (F t ε : ℝ) : ℝ :=
  sInf (setOf (fun c : ℝ => CapCost E early (F - ε) t c))

/-- Infimum cost of a support refit at tolerance ε. -/
noncomputable def suppInf [Fintype M] (E : Experiment S U M) (early : Prop)
    (F t ε : ℝ) : ℝ :=
  sInf (setOf (fun c : ℝ => SuppCost E early (F - ε) t c))

/-- The capped penalty vanishes at tolerance ε. -/
def CapSlack [Fintype M] (E : Experiment S U M) (early : Prop) (F t ε : ℝ) : Prop :=
  0 ≤ ε ∧ capInf E early F t ε = jointInf E early t

/-- The support penalty vanishes at tolerance ε. -/
def SuppSlack [Fintype M] (E : Experiment S U M) (early : Prop) (F t ε : ℝ) : Prop :=
  0 ≤ ε ∧ suppInf E early F t ε = jointInf E early t

noncomputable def capThreshold [Fintype M] (E : Experiment S U M) (early : Prop)
    (F t : ℝ) : ℝ := sInf (setOf (fun ε : ℝ => CapSlack E early F t ε))

noncomputable def suppThreshold [Fintype M] (E : Experiment S U M) (early : Prop)
    (F t : ℝ) : ℝ := sInf (setOf (fun ε : ℝ => SuppSlack E early F t ε))

/-- The infimum capped cost is unchanged when refits must sample the eligible lottery. -/
theorem draw_inf [Fintype M] [DecidableEq M] (E : Experiment S U M) (early : Prop)
    (F t ε : ℝ) :
    sInf (setOf (fun c : ℝ => DrawCost E early (F - ε) t c)) = capInf E early F t ε := by
  have h : setOf (fun c : ℝ => DrawCost E early (F - ε) t c) =
      setOf (fun c : ℝ => CapCost E early (F - ε) t c) :=
    Set.ext (fun c => draw_iff_cap E early (F - ε) t c)
  unfold capInf
  rw [h]

theorem least_inf (A : ℝ → Prop) (a : ℝ) (h1 : A a) (h2 : ∀ c, A c → a ≤ c) :
    sInf (setOf (fun c : ℝ => A c)) = a := by
  have h : IsLeast (setOf (fun c : ℝ => A c)) a := And.intro h1 (fun c hc => h2 c hc)
  exact h.csInf_eq

/-- An optimal compulsory lottery is a capped refit of itself. -/
theorem cap_feasible [Fintype M] (E : Experiment S U M) (early : Prop) (F t ε : ℝ)
    (hF : ValueAt E (Forced early) F) (htF : t ≤ F) (hε : 0 ≤ ε) :
    CapCost E early (F - ε) t 1 := by
  obtain ⟨X, fX, P, hP, hv⟩ := hF
  have hP1 : ∀ i, 0 < P.w i → Forced early (P.plan i) := hP
  refine ⟨X, X, fX, fX, P, P, ⟨hP, fun s => ?_⟩, fun i hi => (hP1 i hi).1,
    fun m Q => ?_, fun s => ?_, fun s => ?_⟩
  · have h := hv s
    linarith
  · exact mean_mono P (paysOne m Q) (asksOne m Q) (fun p => paysOne_le m Q p)
  · exact le_trans htF (hv s)
  · exact (cost_bounds P E s).2

/-- The capped penalty vanishes exactly when the unrestricted minimum cost q is feasible. -/
theorem cap_slack_iff [Fintype M] [fp : Fintype (Plan S U M)] (E : Experiment S U M)
    (early : Prop) (F t q ε : ℝ) (s0 : S) (hF : ValueAt E (Forced early) F) (htF : t ≤ F)
    (hq : JointCost E (Timing early) t q)
    (hmin : ∀ c, JointCost E (Timing early) t c → q ≤ c) :
    CapSlack E early F t ε ↔ 0 ≤ ε ∧ CapCost E early (F - ε) t q := by
  have hJ : jointInf E early t = q :=
    least_inf (fun c => JointCost E (Timing early) t c) q hq hmin
  have hlow : ∀ c, CapCost E early (F - ε) t c → q ≤ c := fun c hc =>
    hmin c (joint_of_supp E early (F - ε) t c (supp_of_cap E early (F - ε) t c s0 hc))
  constructor
  · intro h
    have he : 0 ≤ ε := h.1
    have h2 : capInf E early F t ε = jointInf E early t := h.2
    obtain ⟨a, ha, hamin⟩ := capped_least E early (F - ε) t s0
      ⟨1, cap_feasible E early F t ε hF htF he⟩
    have hC : capInf E early F t ε = a :=
      least_inf (fun c => CapCost E early (F - ε) t c) a ha hamin
    have haq : a = q := hC.symm.trans (h2.trans hJ)
    refine ⟨he, ?_⟩
    rw [← haq]
    exact ha
  · intro h
    have hC : capInf E early F t ε = q :=
      least_inf (fun c => CapCost E early (F - ε) t c) q h.2 hlow
    exact ⟨h.1, hC.trans hJ.symm⟩

/-- Closed system for the smallest tolerance. Coordinate none is the tolerance, block true is
    the compulsory lottery and block false is a refit of cost at most q. -/
def SlackSys [Fintype M] [Fintype (Plan S U M)] (E : Experiment S U M) (F t q : ℝ)
    (z : Option (Bool × Plan S U M) → ℝ) : Prop :=
  (∀ s, F ≤ (∑ p : Plan S U M, z (some (true, p)) * planValue E s p) + z none) ∧
    (∀ (m : M) (Q : S → Bool), ∑ p : Plan S U M, z (some (false, p)) * paysOne m Q p ≤
      ∑ p : Plan S U M, z (some (true, p)) * asksOne m Q p) ∧
    (∀ s, t ≤ ∑ p : Plan S U M, z (some (false, p)) * planValue E s p) ∧
      ∀ s, ∑ p : Plan S U M, z (some (false, p)) * planCost E s p ≤ q

theorem slackSys_closed [Fintype M] [Fintype (Plan S U M)] (E : Experiment S U M)
    (F t q : ℝ) :
    ClosedPred (fun z : Option (Bool × Plan S U M) → ℝ => SlackSys E F t q z) := by
  have h1 : ∀ s : S, ClosedPred (fun z : Option (Bool × Plan S U M) → ℝ =>
      F ≤ (∑ p : Plan S U M, z (some (true, p)) * planValue E s p) + z none) := fun s =>
    closed_le _ _ continuous_const
      (Continuous.add (linear_cont (fun p : Plan S U M => some (true, p)) (planValue E s))
        (coord_cont (none : Option (Bool × Plan S U M))))
  have h2 : ∀ (m : M) (Q : S → Bool),
      ClosedPred (fun z : Option (Bool × Plan S U M) → ℝ =>
        ∑ p : Plan S U M, z (some (false, p)) * paysOne m Q p ≤
          ∑ p : Plan S U M, z (some (true, p)) * asksOne m Q p) := fun m Q =>
    closed_le _ _ (linear_cont (fun p : Plan S U M => some (false, p)) (paysOne m Q))
      (linear_cont (fun p : Plan S U M => some (true, p)) (asksOne m Q))
  have h3 : ∀ s : S, ClosedPred (fun z : Option (Bool × Plan S U M) → ℝ =>
      t ≤ ∑ p : Plan S U M, z (some (false, p)) * planValue E s p) := fun s =>
    closed_le _ _ continuous_const
      (linear_cont (fun p : Plan S U M => some (false, p)) (planValue E s))
  have h4 : ∀ s : S, ClosedPred (fun z : Option (Bool × Plan S U M) → ℝ =>
      ∑ p : Plan S U M, z (some (false, p)) * planCost E s p ≤ q) := fun s =>
    closed_le _ _ (linear_cont (fun p : Plan S U M => some (false, p)) (planCost E s))
      continuous_const
  exact closed_and _ _ (closed_all _ h1)
    (closed_and _ _ (closed_all _ (fun m => closed_all _ (h2 m)))
      (closed_and _ _ (closed_all _ h3) (closed_all _ h4)))

theorem slack_point [Fintype M] [fp : Fintype (Plan S U M)] (E : Experiment S U M)
    (early : Prop) (F t q ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hc : CapCost E early (F - ε) t q) :
    ∃ z : Option (Bool × Plan S U M) → ℝ,
      (Base (capClass (S := S) (U := U) (M := M) early) z ∧ SlackSys E F t q z) ∧
        z none = ε := by
  obtain ⟨X, Y, fX, fY, P, R, hP, hR, hcap, hval, hcost⟩ := hc
  obtain ⟨k1, k2, k3, k4⟩ := capSys_encode E (F - ε) t q P R hP.2 hcap hval hcost
  refine ⟨encode ε (fun b : Bool => (pairPolicy P R b).w),
    ⟨pair_base early ε h0 h1 P R hP.1 hR, fun s => ?_, k2, k3, k4⟩, rfl⟩
  have k5 : F - ε ≤ ∑ p : Plan S U M,
      encode ε (fun b : Bool => (pairPolicy P R b).w) (some (true, p)) *
        planValue E s p := k1 s
  have k6 : encode ε (fun b : Bool => (pairPolicy P R b).w) none = ε := rfl
  rw [k6]
  linarith

theorem slack_decode [Fintype M] [fp : Fintype (Plan S U M)] (E : Experiment S U M)
    (early : Prop) (F t q : ℝ) (z : Option (Bool × Plan S U M) → ℝ)
    (hB : Base (capClass (S := S) (U := U) (M := M) early) z) (hz : SlackSys E F t q z) :
    CapCost E early (F - z none) t q := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hT : (decodePolicy (capClass (S := S) (U := U) (M := M) early) z hB true).On
      (Forced early) :=
    decode_on (capClass (S := S) (U := U) (M := M) early) z hB true
  have hR : (decodePolicy (capClass (S := S) (U := U) (M := M) early) z hB false).On
      (Timing early) :=
    decode_on (capClass (S := S) (U := U) (M := M) early) z hB false
  refine ⟨Plan S U M, Plan S U M, fp, fp,
    decodePolicy (capClass (S := S) (U := U) (M := M) early) z hB true,
    decodePolicy (capClass (S := S) (U := U) (M := M) early) z hB false,
    ⟨hT, fun s => ?_⟩, hR, h2, h3, h4⟩
  have h5 : F ≤ (decodePolicy (capClass (S := S) (U := U) (M := M) early) z hB true).value
      E s + z none := h1 s
  linarith

theorem slack_min [Fintype M] [fp : Fintype (Plan S U M)] (E : Experiment S U M)
    (early : Prop) (F t q ε0 : ℝ) (h0 : 0 ≤ ε0) (h1 : ε0 ≤ 1)
    (hc : CapCost E early (F - ε0) t q) :
    ∃ a : ℝ, (0 ≤ a ∧ CapCost E early (F - a) t q) ∧
      ∀ ε, 0 ≤ ε → ε ≤ 1 → CapCost E early (F - ε) t q → a ≤ ε := by
  obtain ⟨z0, hz0, _⟩ := slack_point E early F t q ε0 h0 h1 hc
  obtain ⟨z, hz, hmin⟩ := lottery_min (capClass (S := S) (U := U) (M := M) early)
    (fun z => SlackSys E F t q z) (slackSys_closed E F t q) z0 hz0
  have hB : Base (capClass (S := S) (U := U) (M := M) early) z := hz.1
  have hpos : 0 ≤ z none := hB.1.1
  refine ⟨z none, ⟨hpos, slack_decode E early F t q z hB hz.2⟩, fun ε he0 he1 hce => ?_⟩
  obtain ⟨y, hy, hye⟩ := slack_point E early F t q ε he0 he1 hce
  exact le_trans (hmin y hy.1 hy.2) (le_of_eq hye)

/-- The capped threshold is attained in every finite experiment and is at most F - t. -/
theorem cap_threshold [Fintype M] [fp : Fintype (Plan S U M)] (E : Experiment S U M)
    (early : Prop) (x F t : ℝ) (s0 : S) (hx : ValueAt E (Idle early) x)
    (hxmax : ∀ r, ValueAt E (Idle early) r → r ≤ x) (hF : ValueAt E (Forced early) F)
    (hxt : x < t) (htF : t ≤ F) :
    ∃ a : ℝ, IsLeast (setOf (fun ε : ℝ => CapSlack E early F t ε)) a ∧ a ≤ F - t := by
  have hx0 : 0 ≤ x := by
    obtain ⟨X, fX, P, hP, _⟩ := hx
    exact hxmax 0 ⟨X, fX, P, hP, fun s => (value_bounds P E s).1⟩
  have hF1 : F ≤ 1 := by
    obtain ⟨X, fX, P, _, hv⟩ := hF
    exact le_trans (hv s0) (value_bounds P E s0).2
  have ht0 : 0 ≤ t := by linarith
  have hfeas : JointCost E (Timing early) t 1 :=
    joint_of_supp E early (F - 0) t 1
      (supp_of_cap E early (F - 0) t 1 s0 (cap_feasible E early F t 0 hF htF (le_refl 0)))
  obtain ⟨q, hq, hqmin⟩ := joint_least E (Timing early) t s0 ⟨1, hfeas⟩
  have hinit : CapCost E early (F - (F - t)) t q :=
    cap_of_joint E early (F - (F - t)) t q (by linarith) hq
  have hd0 : 0 ≤ F - t := by linarith
  have hd1 : F - t ≤ 1 := by linarith
  obtain ⟨a, ha, hamin⟩ := slack_min E early F t q (F - t) hd0 hd1 hinit
  have ha1 : a ≤ F - t := hamin (F - t) hd0 hd1 hinit
  have hiff : ∀ ε, CapSlack E early F t ε ↔ 0 ≤ ε ∧ CapCost E early (F - ε) t q :=
    fun ε => cap_slack_iff E early F t q ε s0 hF htF hq hqmin
  have hmem : CapSlack E early F t a := (hiff a).2 ha
  have hlow : ∀ ε, CapSlack E early F t ε → a ≤ ε := by
    intro ε he
    have h := (hiff ε).1 he
    by_cases h1 : ε ≤ 1
    · exact hamin ε h.1 h1 h.2
    · have h2 : 1 < ε := not_le.1 h1
      linarith
  exact ⟨a, And.intro hmem (fun ε he => hlow ε he), ha1⟩

/-- Any positive tolerance removes the support penalty. -/
theorem supp_inf_pos [Fintype M] [Fintype (S → Bool)] [Fintype (Plan S U M)]
    (E : Experiment S U M) (early : Prop) (F t ε : ℝ) (s0 : S) (hε : 0 < ε)
    (hF : ValueAt E (Forced early) F) : suppInf E early F t ε = jointInf E early t := by
  have h : setOf (fun c : ℝ => SuppCost E early (F - ε) t c) =
      setOf (fun c : ℝ => JointCost E (Timing early) t c) :=
    Set.ext (fun c => Iff.intro (joint_of_supp E early (F - ε) t c)
      (supp_of_joint E early F t c ε s0 hε hF))
  unfold suppInf jointInf
  rw [h]

theorem supp_glb [Fintype M] [Fintype (S → Bool)] [Fintype (Plan S U M)]
    (E : Experiment S U M) (early : Prop) (F t : ℝ) (s0 : S)
    (hF : ValueAt E (Forced early) F) :
    IsGLB (setOf (fun ε : ℝ => SuppSlack E early F t ε)) 0 := by
  constructor
  · intro ε hε
    have h : SuppSlack E early F t ε := hε
    exact h.1
  · intro b hb
    refine Classical.byContradiction (fun hn => ?_)
    have hb0 : 0 < b := not_le.1 hn
    have hb2 : 0 < b / 2 := by linarith
    have h0 : SuppSlack E early F t (b / 2) :=
      ⟨le_of_lt hb2, supp_inf_pos E early F t (b / 2) s0 hb2 hF⟩
    have hmem : (b / 2) ∈ setOf (fun ε : ℝ => SuppSlack E early F t ε) := h0
    have h : b ≤ b / 2 := hb hmem
    linarith

theorem supp_threshold_zero [Fintype M] [Fintype (S → Bool)] [Fintype (Plan S U M)]
    (E : Experiment S U M) (early : Prop) (F t : ℝ) (s0 : S)
    (hF : ValueAt E (Forced early) F) : suppThreshold E early F t = 0 := by
  have h1 : SuppSlack E early F t 1 :=
    ⟨zero_le_one, supp_inf_pos E early F t 1 s0 zero_lt_one hF⟩
  exact (supp_glb E early F t s0 hF).csInf_eq ⟨1, h1⟩

/-- The support threshold is attained exactly when there is no penalty at zero tolerance. -/
theorem supp_attained_iff [Fintype M] [Fintype (S → Bool)] [Fintype (Plan S U M)]
    (E : Experiment S U M) (early : Prop) (F t : ℝ) (s0 : S)
    (hF : ValueAt E (Forced early) F) :
    (∃ a : ℝ, IsLeast (setOf (fun ε : ℝ => SuppSlack E early F t ε)) a) ↔
      suppInf E early F t 0 = jointInf E early t := by
  have hG := supp_glb E early F t s0 hF
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    have h0 : a = 0 := ha.isGLB.unique hG
    have h1 : SuppSlack E early F t a := ha.1
    rw [h0] at h1
    exact h1.2
  · intro h
    have h0 : SuppSlack E early F t 0 := ⟨le_refl 0, h⟩
    exact ⟨0, And.intro h0 hG.1⟩

/-- General thresholds in both sampling models. For x < t ≤ F the capped threshold is attained
    and at most F - t. The support threshold is zero, and it is attained if and only if the
    exact support cost already equals the unrestricted cost. -/
theorem general_thresholds [Fintype S] [DecidableEq S] [Nonempty S] [Fintype U]
    [Fintype M] [DecidableEq M] (E : Experiment S U M) (early : Prop) :
    ∃ x F : ℝ,
      (ValueAt E (Idle early) x ∧ ∀ r, ValueAt E (Idle early) r → r ≤ x) ∧
      (ValueAt E (Forced early) F ∧ ∀ r, ValueAt E (Forced early) r → r ≤ F) ∧
      ∀ t : ℝ, x < t → t ≤ F →
        (IsLeast (setOf (fun ε : ℝ => CapSlack E early F t ε)) (capThreshold E early F t) ∧
          capThreshold E early F t ≤ F - t) ∧
        (IsGLB (setOf (fun ε : ℝ => SuppSlack E early F t ε)) 0 ∧
          suppThreshold E early F t = 0) ∧
        ((∃ a : ℝ, IsLeast (setOf (fun ε : ℝ => SuppSlack E early F t ε)) a) ↔
          suppInf E early F t 0 = jointInf E early t) := by
  obtain ⟨x, F, hx, hF, _⟩ := general_costs E early
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  refine ⟨x, F, hx, hF, fun t hxt htF => ?_⟩
  obtain ⟨a, ha, haF⟩ := cap_threshold E early x F t s0 hx.1 hx.2 hF.1 hxt htF
  have hT : capThreshold E early F t = a := ha.csInf_eq
  rw [hT]
  exact ⟨⟨ha, haF⟩,
    ⟨supp_glb E early F t s0 hF.1, supp_threshold_zero E early F t s0 hF.1⟩,
    supp_attained_iff E early F t s0 hF.1⟩

end FiniteCommitment

/-! ### Independent revelation of the complete state
    With probability r the modified experiment shows the complete state on a separate branch.
    Otherwise it runs the original experiment. Restricting a plan to the original observations
    and extending a plan by a correct action on revelations match the two problems exactly,
    for optimal values, joint design, both refits and every tolerance. -/
namespace FiniteCommitment

variable {S U M N I J : Type}

/-- A property that holds on original observations and on revelations holds everywhere. -/
theorem sum_cases (A : Sum M S → Prop) (h1 : ∀ m : M, A (Sum.inl m))
    (h2 : ∀ z : S, A (Sum.inr z)) : ∀ x : Sum M S, A x
  | Sum.inl m => h1 m
  | Sum.inr z => h2 z

/-- Observation law of the modified experiment. The observation Sum.inr z reveals state z. -/
noncomputable def revealLaw [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ) (s : S) :
    Sum M S → ℝ
  | Sum.inl m => (1 - r) * E.law s m
  | Sum.inr z => if z = s then r else 0

theorem reveal_sum [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (s : S) (f : Sum M S → ℝ) :
    ∑ x : Sum M S, revealLaw E r s x * f x =
      (1 - r) * (∑ m : M, E.law s m * f (Sum.inl m)) + r * f (Sum.inr s) := by
  have h1 : ∑ m : M, revealLaw E r s (Sum.inl m) * f (Sum.inl m) =
      (1 - r) * (∑ m : M, E.law s m * f (Sum.inl m)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    change (1 - r) * E.law s m * f (Sum.inl m) = (1 - r) * (E.law s m * f (Sum.inl m))
    exact mul_assoc (1 - r) (E.law s m) (f (Sum.inl m))
  have hz : ∀ z : S, revealLaw E r s (Sum.inr z) * f (Sum.inr z) =
      (if z = s then r * f (Sum.inr s) else 0) := by
    intro z
    change (if z = s then r else 0) * f (Sum.inr z) =
      (if z = s then r * f (Sum.inr s) else 0)
    by_cases h : z = s
    simp [h]
    simp [h]
  have h2 : ∑ z : S, revealLaw E r s (Sum.inr z) * f (Sum.inr z) = r * f (Sum.inr s) := by
    have h3 : ∑ z : S, revealLaw E r s (Sum.inr z) * f (Sum.inr z) =
        ∑ z : S, (if z = s then r * f (Sum.inr s) else 0) :=
      Finset.sum_congr rfl (fun z _ => hz z)
    rw [h3]
    simp
  rw [Fintype.sum_sum_type, h1, h2]

theorem reveal_nonneg [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (s : S) (x : Sum M S) : 0 ≤ revealLaw E r s x := by
  have hk : 0 ≤ 1 - r := by linarith
  have hleft : ∀ m : M, 0 ≤ revealLaw E r s (Sum.inl m) := by
    intro m
    change 0 ≤ (1 - r) * E.law s m
    exact mul_nonneg hk (E.nonneg s m)
  have hright : ∀ z : S, 0 ≤ revealLaw E r s (Sum.inr z) := by
    intro z
    change (0 : ℝ) ≤ (if z = s then r else 0)
    by_cases h : z = s
    simp [h, h0]
    simp [h]
  exact sum_cases (fun y : Sum M S => 0 ≤ revealLaw E r s y) hleft hright x

theorem reveal_total [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (s : S) : ∑ x : Sum M S, revealLaw E r s x = 1 := by
  have h := reveal_sum E r s (fun _ => 1)
  have ht := E.total s
  simp only [mul_one] at h
  rw [h, ht]
  linarith

/-- The modified experiment. States, actions and acceptance are unchanged. -/
noncomputable def revealed [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M)
    (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Experiment S U (Sum M S) :=
  Experiment.mk E.acc E.acceptable (revealLaw E r)
    (fun s x => reveal_nonneg E r h0 h1 s x) (fun s => reveal_total E r s)

/-- A correct action at each state. -/
noncomputable def rightAct [Fintype M] (E : Experiment S U M) (s : S) : U :=
  Classical.choose (E.acceptable s)

theorem rightAct_acc [Fintype M] (E : Experiment S U M) (s : S) :
    E.acc (rightAct E s) s = true := Classical.choose_spec (E.acceptable s)

/-! Restriction and extension of plans -/

/-- Keep only the behaviour at the original observations. -/
def restrictPlan (p : Plan S U (Sum M S)) : Plan S U M := fun m => p (Sum.inl m)

/-- Return act z when state z is revealed. The flag b says whether an ignored answer is
    purchased there. The question on revelations is the one planned at m0, so a plan with a
    single question keeps a single question. -/
def extendPlan (act : S → U) (m0 : M) (b : Bool) (p : Plan S U M) : Plan S U (Sum M S)
  | Sum.inl m => p m
  | Sum.inr z => ((p m0).1, b, act z, fun _ => act z)

theorem restrict_extend (act : S → U) (m0 : M) (b : Bool) (p : Plan S U M) :
    restrictPlan (extendPlan act m0 b p) = p := rfl

theorem restrict_timing (early : Prop) (p : Plan S U (Sum M S)) (h : Timing early p) :
    Timing early (restrictPlan p) := by
  intro he
  obtain ⟨q, hq⟩ := h he
  exact ⟨q, fun m => hq (Sum.inl m)⟩

theorem extend_timing (early : Prop) (act : S → U) (m0 : M) (b : Bool) (p : Plan S U M)
    (h : Timing early p) : Timing early (extendPlan act m0 b p) := by
  intro he
  obtain ⟨q, hq⟩ := h he
  have hx : ∀ x : Sum M S, (extendPlan act m0 b p x).1 = q :=
    sum_cases (fun x : Sum M S => (extendPlan act m0 b p x).1 = q)
      (fun m => hq m) (fun _ => hq m0)
  exact ⟨q, hx⟩

theorem restrict_idle (early : Prop) (p : Plan S U (Sum M S)) (h : Idle early p) :
    Idle early (restrictPlan p) :=
  ⟨restrict_timing early p h.1, fun m => h.2 (Sum.inl m)⟩

theorem restrict_forced (early : Prop) (p : Plan S U (Sum M S)) (h : Forced early p) :
    Forced early (restrictPlan p) :=
  ⟨restrict_timing early p h.1, fun m => h.2 (Sum.inl m)⟩

theorem extend_idle (early : Prop) (act : S → U) (m0 : M) (p : Plan S U M)
    (h : Idle early p) : Idle early (extendPlan act m0 false p) := by
  have hb : ∀ x : Sum M S, (extendPlan act m0 false p x).2.1 = false :=
    sum_cases (fun x : Sum M S => (extendPlan act m0 false p x).2.1 = false)
      (fun m => h.2 m) (fun _ => rfl)
  exact ⟨extend_timing early act m0 false p h.1, hb⟩

/-- Compulsory plans extend by purchasing on revelations and ignoring the answer. -/
theorem extend_forced (early : Prop) (act : S → U) (m0 : M) (p : Plan S U M)
    (h : Forced early p) : Forced early (extendPlan act m0 true p) := by
  have hb : ∀ x : Sum M S, (extendPlan act m0 true p x).2.1 = true :=
    sum_cases (fun x : Sum M S => (extendPlan act m0 true p x).2.1 = true)
      (fun m => h.2 m) (fun _ => rfl)
  exact ⟨extend_timing early act m0 true p h.1, hb⟩

/-- An extended plan returns the prescribed action on a revelation, purchased or not. -/
theorem extend_out (act : S → U) (m0 : M) (p : Plan S U M) (s : S) :
    ∀ b : Bool, planOut (extendPlan act m0 b p) (Sum.inr s) s = act s
  | true => rfl
  | false => rfl

/-! Performance of single plans -/

theorem reveal_value [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (s : S) (p : Plan S U (Sum M S)) :
    planValue (revealed E r h0 h1) s p =
      (1 - r) * planValue E s (restrictPlan p) +
        r * (if E.acc (planOut p (Sum.inr s) s) s then (1 : ℝ) else 0) := by
  have h := reveal_sum E r s (fun x => if E.acc (planOut p x s) s then (1 : ℝ) else 0)
  exact h

theorem reveal_cost [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (s : S) (p : Plan S U (Sum M S)) :
    planCost (revealed E r h0 h1) s p =
      (1 - r) * planCost E s (restrictPlan p) +
        r * (if (p (Sum.inr s)).2.1 then (1 : ℝ) else 0) := by
  have h := reveal_sum E r s (fun x => if (p x).2.1 then (1 : ℝ) else 0)
  exact h

theorem restrict_value [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (s : S) (p : Plan S U (Sum M S)) :
    planValue (revealed E r h0 h1) s p ≤ (1 - r) * planValue E s (restrictPlan p) + r := by
  have h := reveal_value E r h0 h1 s p
  have hb := (ind_bounds (E.acc (planOut p (Sum.inr s) s) s)).2
  have hm := mul_le_mul_of_nonneg_left hb h0
  linarith

theorem restrict_cost [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (s : S) (p : Plan S U (Sum M S)) :
    (1 - r) * planCost E s (restrictPlan p) ≤ planCost (revealed E r h0 h1) s p := by
  have h := reveal_cost E r h0 h1 s p
  have hb := (ind_bounds ((p (Sum.inr s)).2.1)).1
  have hm := mul_nonneg h0 hb
  linarith

theorem extend_value [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (act : S → U) (hact : ∀ s, E.acc (act s) s = true) (m0 : M)
    (b : Bool) (s : S) (p : Plan S U M) :
    planValue (revealed E r h0 h1) s (extendPlan act m0 b p) =
      (1 - r) * planValue E s p + r := by
  have hout := extend_out act m0 p s b
  have h := reveal_value E r h0 h1 s (extendPlan act m0 b p)
  rw [hout, hact s, restrict_extend] at h
  rw [h]
  simp

theorem extend_cost [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (act : S → U) (m0 : M) (b : Bool) (s : S) (p : Plan S U M) :
    planCost (revealed E r h0 h1) s (extendPlan act m0 b p) =
      (1 - r) * planCost E s p + r * (if b then (1 : ℝ) else 0) := by
  have h := reveal_cost E r h0 h1 s (extendPlan act m0 b p)
  exact h

/-! Restriction and extension of lotteries -/

/-- Apply a plan transformation between possibly different observation alphabets. -/
noncomputable def Policy.carry [Fintype I] (P : Policy S U M I)
    (φ : Plan S U M → Plan S U N) : Policy S U N I :=
  Policy.mk P.w P.nonneg P.total (fun i => φ (P.plan i))

theorem carry_on [Fintype I] (P : Policy S U M I) (φ : Plan S U M → Plan S U N)
    (C : Plan S U M → Prop) (D : Plan S U N → Prop) (h : P.On C)
    (hφ : ∀ p, C p → D (φ p)) : (P.carry φ).On D := by
  intro i hi
  exact hφ (P.plan i) (h i hi)

theorem mean_affine [Fintype I] (P : Policy S U M I) (g : Plan S U M → ℝ) (a b : ℝ) :
    P.mean (fun p => a * g p + b) = a * P.mean g + b := by
  change ∑ i, P.w i * (a * g (P.plan i) + b) = a * (∑ i, P.w i * g (P.plan i)) + b
  have h1 : ∀ i, P.w i * (a * g (P.plan i) + b) =
      a * (P.w i * g (P.plan i)) + b * P.w i := by
    intro i
    linarith
  have h2 : ∑ i, P.w i * (a * g (P.plan i) + b) =
      ∑ i, (a * (P.w i * g (P.plan i)) + b * P.w i) :=
    Finset.sum_congr rfl (fun i _ => h1 i)
  have h3 : ∑ i, a * (P.w i * g (P.plan i)) = a * (∑ i, P.w i * g (P.plan i)) := by
    rw [Finset.mul_sum]
  have h4 : ∑ i, b * P.w i = b * (∑ i, P.w i) := by
    rw [Finset.mul_sum]
  rw [h2, Finset.sum_add_distrib, h3, h4, P.total, mul_one]

noncomputable def restricted [Fintype I] (P : Policy S U (Sum M S) I) : Policy S U M I :=
  P.carry restrictPlan

noncomputable def extended [Fintype I] (act : S → U) (m0 : M) (b : Bool)
    (P : Policy S U M I) : Policy S U (Sum M S) I :=
  P.carry (extendPlan act m0 b)

theorem restricted_timing [Fintype I] (early : Prop) (P : Policy S U (Sum M S) I)
    (h : P.On (Timing early)) : (restricted P).On (Timing early) :=
  carry_on P restrictPlan (Timing early) (Timing early) h
    (fun p hp => restrict_timing early p hp)

theorem extended_timing [Fintype I] (early : Prop) (act : S → U) (m0 : M) (b : Bool)
    (P : Policy S U M I) (h : P.On (Timing early)) :
    (extended act m0 b P).On (Timing early) :=
  carry_on P (extendPlan act m0 b) (Timing early) (Timing early) h
    (fun p hp => extend_timing early act m0 b p hp)

theorem restricted_asked [Fintype I] (P : Policy S U (Sum M S) I) (m : M) (Q : S → Bool) :
    (restricted P).asked m Q = P.asked (Sum.inl m) Q := rfl

theorem restricted_paid [Fintype I] (P : Policy S U (Sum M S) I) (m : M) (Q : S → Bool) :
    (restricted P).paid m Q = P.paid (Sum.inl m) Q := rfl

theorem extended_asked_inl [Fintype I] (act : S → U) (m0 : M) (b : Bool)
    (P : Policy S U M I) (m : M) (Q : S → Bool) :
    (extended act m0 b P).asked (Sum.inl m) Q = P.asked m Q := rfl

theorem extended_asked_inr [Fintype I] (act : S → U) (m0 : M) (b : Bool)
    (P : Policy S U M I) (z : S) (Q : S → Bool) :
    (extended act m0 b P).asked (Sum.inr z) Q = P.asked m0 Q := rfl

theorem extended_paid_inl [Fintype I] (act : S → U) (m0 : M) (b : Bool)
    (P : Policy S U M I) (m : M) (Q : S → Bool) :
    (extended act m0 b P).paid (Sum.inl m) Q = P.paid m Q := rfl

theorem extend_pays_free (act : S → U) (m0 : M) (z : S) (Q : S → Bool) (p : Plan S U M) :
    paysOne (Sum.inr z) Q (extendPlan act m0 false p) = 0 := by
  have hf : ¬ (false = true) := by simp
  exact pays_free (Sum.inr z) Q (extendPlan act m0 false p) hf

theorem extended_paid_inr [Fintype I] (act : S → U) (m0 : M) (P : Policy S U M I) (z : S)
    (Q : S → Bool) : (extended act m0 false P).paid (Sum.inr z) Q = 0 :=
  mean_zero (extended act m0 false P) (paysOne (Sum.inr z) Q)
    (fun i _ => extend_pays_free act m0 z Q (P.plan i))

theorem restricted_value [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (P : Policy S U (Sum M S) I)
    (s : S) :
    P.value (revealed E r h0 h1) s ≤ (1 - r) * (restricted P).value E s + r := by
  have h := mean_mono P (planValue (revealed E r h0 h1) s)
    (fun p => (1 - r) * planValue E s (restrictPlan p) + r)
    (fun p => restrict_value E r h0 h1 s p)
  have ha := mean_affine P (fun p => planValue E s (restrictPlan p)) (1 - r) r
  exact le_trans h (le_of_eq ha)

theorem restricted_cost [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (P : Policy S U (Sum M S) I)
    (s : S) :
    (1 - r) * (restricted P).cost E s ≤ P.cost (revealed E r h0 h1) s := by
  have h := mean_mono P (fun p => (1 - r) * planCost E s (restrictPlan p) + 0)
    (planCost (revealed E r h0 h1) s)
    (fun p => le_trans (le_of_eq (add_zero _)) (restrict_cost E r h0 h1 s p))
  have ha := mean_affine P (fun p => planCost E s (restrictPlan p)) (1 - r) 0
  have hb : (1 - r) * (restricted P).cost E s + 0 ≤ P.cost (revealed E r h0 h1) s :=
    le_trans (le_of_eq ha.symm) h
  linarith

theorem extended_value [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (act : S → U)
    (hact : ∀ s, E.acc (act s) s = true) (m0 : M) (b : Bool) (P : Policy S U M I) (s : S) :
    (extended act m0 b P).value (revealed E r h0 h1) s = (1 - r) * P.value E s + r := by
  have h := mean_congr P
    (fun p => planValue (revealed E r h0 h1) s (extendPlan act m0 b p))
    (fun p => (1 - r) * planValue E s p + r)
    (fun i _ => extend_value E r h0 h1 act hact m0 b s (P.plan i))
  have ha := mean_affine P (planValue E s) (1 - r) r
  exact Eq.trans h ha

theorem extended_cost [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (act : S → U) (m0 : M)
    (b : Bool) (P : Policy S U M I) (s : S) :
    (extended act m0 b P).cost (revealed E r h0 h1) s =
      (1 - r) * P.cost E s + r * (if b then (1 : ℝ) else 0) := by
  have h := mean_congr P
    (fun p => planCost (revealed E r h0 h1) s (extendPlan act m0 b p))
    (fun p => (1 - r) * planCost E s p + r * (if b then (1 : ℝ) else 0))
    (fun i _ => extend_cost E r h0 h1 act m0 b s (P.plan i))
  have ha := mean_affine P (planCost E s) (1 - r) (r * (if b then (1 : ℝ) else 0))
  exact Eq.trans h ha

/-- Extension without purchase on revelations scales the purchase rate by 1 - r. -/
theorem extended_free_cost [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (act : S → U) (m0 : M)
    (P : Policy S U M I) (s : S) :
    (extended act m0 false P).cost (revealed E r h0 h1) s = (1 - r) * P.cost E s := by
  have h := extended_cost E r h0 h1 act m0 false P s
  rw [h]
  simp

/-! Statewise transfer of targets and budgets -/

theorem scale_le (k a b : ℝ) (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  apply not_lt.mp
  intro hlt
  have hp := mul_pos hk (sub_pos.mpr hlt)
  linarith

theorem undo_scale (k d : ℝ) (hk : 0 < k) : k * (Inv.inv k * d) = d := by
  rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

theorem extended_value_ge [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (m0 : M) (b : Bool)
    (P : Policy S U M I) (t : ℝ) (s : S) (h : t ≤ P.value E s) :
    r + (1 - r) * t ≤ (extended (rightAct E) m0 b P).value (revealed E r h0 h1) s := by
  have hk : 0 ≤ 1 - r := by linarith
  have h2 := extended_value E r h0 h1 (rightAct E) (rightAct_acc E) m0 b P s
  have h3 := mul_le_mul_of_nonneg_left h hk
  linarith

theorem extended_cost_le [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (m0 : M)
    (P : Policy S U M I) (c : ℝ) (s : S) (h : P.cost E s ≤ c) :
    (extended (rightAct E) m0 false P).cost (revealed E r h0 h1) s ≤ (1 - r) * c := by
  have hk : 0 ≤ 1 - r := by linarith
  have h2 := extended_free_cost E r h0 h1 (rightAct E) m0 P s
  have h3 := mul_le_mul_of_nonneg_left h hk
  linarith

theorem restricted_value_ge [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1)
    (P : Policy S U (Sum M S) I) (t : ℝ) (s : S)
    (h : r + (1 - r) * t ≤ P.value (revealed E r h0 h1) s) : t ≤ (restricted P).value E s := by
  have hk : 0 < 1 - r := by linarith
  have h2 := restricted_value E r h0 h1 P s
  have h3 : (1 - r) * t ≤ (1 - r) * (restricted P).value E s := by linarith
  exact scale_le (1 - r) t ((restricted P).value E s) hk h3

theorem restricted_cost_le [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1)
    (P : Policy S U (Sum M S) I) (c : ℝ) (s : S)
    (h : P.cost (revealed E r h0 h1) s ≤ (1 - r) * c) : (restricted P).cost E s ≤ c := by
  have hk : 0 < 1 - r := by linarith
  have h2 := restricted_cost E r h0 h1 P s
  exact scale_le (1 - r) ((restricted P).cost E s) c hk (le_trans h2 h)

/-! Exact equivalence of the feasible sets -/

theorem reveal_value_iff [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (m0 : M) (b : Bool) (C : Plan S U M → Prop)
    (D : Plan S U (Sum M S) → Prop) (hdown : ∀ p, D p → C (restrictPlan p))
    (hup : ∀ p, C p → D (extendPlan (rightAct E) m0 b p)) (v : ℝ) :
    ValueAt (revealed E r h0 h1) D (r + (1 - r) * v) ↔ ValueAt E C v := by
  have ha : ValueAt (revealed E r h0 h1) D (r + (1 - r) * v) → ValueAt E C v := by
    intro h
    obtain ⟨X, fX, P, hP, hv⟩ := h
    exact ⟨X, fX, restricted P, carry_on P restrictPlan D C hP hdown,
      fun s => restricted_value_ge E r h0 h1 hr P v s (hv s)⟩
  have hb : ValueAt E C v → ValueAt (revealed E r h0 h1) D (r + (1 - r) * v) := by
    intro h
    obtain ⟨X, fX, P, hP, hv⟩ := h
    exact ⟨X, fX, extended (rightAct E) m0 b P,
      carry_on P (extendPlan (rightAct E) m0 b) C D hP hup,
      fun s => extended_value_ge E r h0 h1 m0 b P v s (hv s)⟩
  exact Iff.intro ha hb

/-- A greatest value x becomes r + (1 - r) x and stays attained. -/
theorem reveal_greatest [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (m0 : M) (b : Bool) (C : Plan S U M → Prop)
    (D : Plan S U (Sum M S) → Prop) (hdown : ∀ p, D p → C (restrictPlan p))
    (hup : ∀ p, C p → D (extendPlan (rightAct E) m0 b p)) (x : ℝ)
    (hx : ValueAt E C x ∧ ∀ v, ValueAt E C v → v ≤ x) :
    ValueAt (revealed E r h0 h1) D (r + (1 - r) * x) ∧
      ∀ v, ValueAt (revealed E r h0 h1) D v → v ≤ r + (1 - r) * x := by
  have hiff := reveal_value_iff E r h0 h1 hr m0 b C D hdown hup
  have hk : 0 < 1 - r := by linarith
  have hb : ∀ v, ValueAt (revealed E r h0 h1) D v → v ≤ r + (1 - r) * x := by
    intro v hv
    have he := undo_scale (1 - r) (v - r) hk
    have hv' : r + (1 - r) * (Inv.inv (1 - r) * (v - r)) = v := by
      rw [he]
      linarith
    have hw : ValueAt E C (Inv.inv (1 - r) * (v - r)) := by
      apply (hiff (Inv.inv (1 - r) * (v - r))).mp
      rw [hv']
      exact hv
    have h2 := hx.2 (Inv.inv (1 - r) * (v - r)) hw
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hk)
    rw [he] at h3
    linarith
  exact ⟨(hiff x).mpr hx.1, hb⟩

theorem eligible_down [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (early : Prop)
    (v : ℝ) (P : Policy S U (Sum M S) I)
    (h : Eligible (revealed E r h0 h1) early (r + (1 - r) * v) P) :
    Eligible E early v (restricted P) :=
  ⟨carry_on P restrictPlan (Forced early) (Forced early) h.1
      (fun p hp => restrict_forced early p hp),
    fun s => restricted_value_ge E r h0 h1 hr P v s (h.2 s)⟩

theorem eligible_up [Fintype S] [Fintype M] [DecidableEq S] [Fintype I]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (m0 : M) (early : Prop)
    (v : ℝ) (P : Policy S U M I) (h : Eligible E early v P) :
    Eligible (revealed E r h0 h1) early (r + (1 - r) * v)
      (extended (rightAct E) m0 true P) :=
  ⟨carry_on P (extendPlan (rightAct E) m0 true) (Forced early) (Forced early) h.1
      (fun p hp => extend_forced early (rightAct E) m0 p hp),
    fun s => extended_value_ge E r h0 h1 m0 true P v s (h.2 s)⟩

theorem reveal_joint_iff [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (m0 : M) (early : Prop) (t c : ℝ) :
    JointCost (revealed E r h0 h1) (Timing early) (r + (1 - r) * t) ((1 - r) * c) ↔
      JointCost E (Timing early) t c := by
  have ha : JointCost (revealed E r h0 h1) (Timing early) (r + (1 - r) * t) ((1 - r) * c) →
      JointCost E (Timing early) t c := by
    intro h
    obtain ⟨X, fX, P, hP, hv, hc⟩ := h
    exact ⟨X, fX, restricted P, restricted_timing early P hP,
      fun s => restricted_value_ge E r h0 h1 hr P t s (hv s),
      fun s => restricted_cost_le E r h0 h1 hr P c s (hc s)⟩
  have hb : JointCost E (Timing early) t c →
      JointCost (revealed E r h0 h1) (Timing early) (r + (1 - r) * t) ((1 - r) * c) := by
    intro h
    obtain ⟨X, fX, P, hP, hv, hc⟩ := h
    exact ⟨X, fX, extended (rightAct E) m0 false P,
      extended_timing early (rightAct E) m0 false P hP,
      fun s => extended_value_ge E r h0 h1 m0 false P t s (hv s),
      fun s => extended_cost_le E r h0 h1 m0 P c s (hc s)⟩
  exact Iff.intro ha hb

/-- Capped refits project in both directions. The eligible lottery purchases on revelations
    and its refit does not. -/
theorem reveal_cap_iff [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (m0 : M) (early : Prop) (v t c : ℝ) :
    CapCost (revealed E r h0 h1) early (r + (1 - r) * v) (r + (1 - r) * t) ((1 - r) * c) ↔
      CapCost E early v t c := by
  have ha : CapCost (revealed E r h0 h1) early (r + (1 - r) * v) (r + (1 - r) * t)
      ((1 - r) * c) → CapCost E early v t c := by
    intro h
    obtain ⟨X, Y, fX, fY, P, R, hP, hR, hcap, hv, hc⟩ := h
    have hcap' : ∀ (m : M) (Q : S → Bool),
        (restricted R).paid m Q ≤ (restricted P).asked m Q := by
      intro m Q
      rw [restricted_paid, restricted_asked]
      exact hcap (Sum.inl m) Q
    exact ⟨X, Y, fX, fY, restricted P, restricted R, eligible_down E r h0 h1 hr early v P hP,
      restricted_timing early R hR, hcap',
      fun s => restricted_value_ge E r h0 h1 hr R t s (hv s),
      fun s => restricted_cost_le E r h0 h1 hr R c s (hc s)⟩
  have hb : CapCost E early v t c → CapCost (revealed E r h0 h1) early (r + (1 - r) * v)
      (r + (1 - r) * t) ((1 - r) * c) := by
    intro h
    obtain ⟨X, Y, fX, fY, P, R, hP, hR, hcap, hv, hc⟩ := h
    have hleft : ∀ (m : M) (Q : S → Bool),
        (extended (rightAct E) m0 false R).paid (Sum.inl m) Q ≤
          (extended (rightAct E) m0 true P).asked (Sum.inl m) Q := by
      intro m Q
      rw [extended_paid_inl, extended_asked_inl]
      exact hcap m Q
    have hright : ∀ (z : S) (Q : S → Bool),
        (extended (rightAct E) m0 false R).paid (Sum.inr z) Q ≤
          (extended (rightAct E) m0 true P).asked (Sum.inr z) Q := by
      intro z Q
      rw [extended_paid_inr]
      exact asked_nonneg (extended (rightAct E) m0 true P) (Sum.inr z) Q
    have hcap' : ∀ (x : Sum M S) (Q : S → Bool),
        (extended (rightAct E) m0 false R).paid x Q ≤
          (extended (rightAct E) m0 true P).asked x Q :=
      sum_cases (fun x : Sum M S => ∀ Q : S → Bool,
        (extended (rightAct E) m0 false R).paid x Q ≤
          (extended (rightAct E) m0 true P).asked x Q) hleft hright
    exact ⟨X, Y, fX, fY, extended (rightAct E) m0 true P, extended (rightAct E) m0 false R,
      eligible_up E r h0 h1 m0 early v P hP,
      extended_timing early (rightAct E) m0 false R hR, hcap',
      fun s => extended_value_ge E r h0 h1 m0 false R t s (hv s),
      fun s => extended_cost_le E r h0 h1 m0 R c s (hc s)⟩
  exact Iff.intro ha hb

/-- Support refits project in both directions. -/
theorem reveal_supp_iff [Fintype S] [Fintype M] [DecidableEq S] (E : Experiment S U M) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (m0 : M) (early : Prop) (v t c : ℝ) :
    SuppCost (revealed E r h0 h1) early (r + (1 - r) * v) (r + (1 - r) * t) ((1 - r) * c) ↔
      SuppCost E early v t c := by
  have ha : SuppCost (revealed E r h0 h1) early (r + (1 - r) * v) (r + (1 - r) * t)
      ((1 - r) * c) → SuppCost E early v t c := by
    intro h
    obtain ⟨X, Y, fX, fY, P, R, hP, hR, hs, hv, hc⟩ := h
    have hs' : ∀ (m : M) (Q : S → Bool),
        0 < (restricted R).asked m Q → 0 < (restricted P).asked m Q := by
      intro m Q
      rw [restricted_asked, restricted_asked]
      exact hs (Sum.inl m) Q
    exact ⟨X, Y, fX, fY, restricted P, restricted R, eligible_down E r h0 h1 hr early v P hP,
      restricted_timing early R hR, hs',
      fun s => restricted_value_ge E r h0 h1 hr R t s (hv s),
      fun s => restricted_cost_le E r h0 h1 hr R c s (hc s)⟩
  have hb : SuppCost E early v t c → SuppCost (revealed E r h0 h1) early (r + (1 - r) * v)
      (r + (1 - r) * t) ((1 - r) * c) := by
    intro h
    obtain ⟨X, Y, fX, fY, P, R, hP, hR, hs, hv, hc⟩ := h
    have hleft : ∀ (m : M) (Q : S → Bool),
        0 < (extended (rightAct E) m0 false R).asked (Sum.inl m) Q →
          0 < (extended (rightAct E) m0 true P).asked (Sum.inl m) Q := by
      intro m Q
      rw [extended_asked_inl, extended_asked_inl]
      exact hs m Q
    have hright : ∀ (z : S) (Q : S → Bool),
        0 < (extended (rightAct E) m0 false R).asked (Sum.inr z) Q →
          0 < (extended (rightAct E) m0 true P).asked (Sum.inr z) Q := by
      intro z Q
      rw [extended_asked_inr, extended_asked_inr]
      exact hs m0 Q
    have hs' : ∀ (x : Sum M S) (Q : S → Bool),
        0 < (extended (rightAct E) m0 false R).asked x Q →
          0 < (extended (rightAct E) m0 true P).asked x Q :=
      sum_cases (fun x : Sum M S => ∀ Q : S → Bool,
        0 < (extended (rightAct E) m0 false R).asked x Q →
          0 < (extended (rightAct E) m0 true P).asked x Q) hleft hright
    exact ⟨X, Y, fX, fY, extended (rightAct E) m0 true P, extended (rightAct E) m0 false R,
      eligible_up E r h0 h1 m0 early v P hP,
      extended_timing early (rightAct E) m0 false R hR, hs',
      fun s => extended_value_ge E r h0 h1 m0 false R t s (hv s),
      fun s => extended_cost_le E r h0 h1 m0 R c s (hc s)⟩
  exact Iff.intro ha hb

/-! Scaling of attained infima -/

theorem scaled_least (A B : ℝ → Prop) (k a : ℝ) (hk : 0 < k) (h : ∀ c, B (k * c) ↔ A c)
    (h1 : A a) (h2 : ∀ c, A c → a ≤ c) : B (k * a) ∧ ∀ d, B d → k * a ≤ d := by
  have hb : ∀ d, B d → k * a ≤ d := by
    intro d hd
    have he := undo_scale k d hk
    have ha : A (Inv.inv k * d) := by
      apply (h (Inv.inv k * d)).mp
      rw [he]
      exact hd
    have hle := mul_le_mul_of_nonneg_left (h2 (Inv.inv k * d) ha) (le_of_lt hk)
    rw [he] at hle
    exact hle
  exact ⟨(h a).mpr h1, hb⟩

theorem scaled_inf (A B : ℝ → Prop) (k : ℝ) (hk : 0 < k) (h : ∀ c, B (k * c) ↔ A c)
    (hl : ∃ a, A a ∧ ∀ c, A c → a ≤ c) :
    sInf (setOf (fun d : ℝ => B d)) = k * sInf (setOf (fun c : ℝ => A c)) := by
  obtain ⟨a, h1, h2⟩ := hl
  have hb := scaled_least A B k a hk h h1 h2
  have e1 := least_inf A a h1 h2
  have e2 := least_inf B (k * a) hb.1 hb.2
  rw [e2, e1]

theorem reveal_joint_inf [Fintype S] [DecidableEq S] [Fintype U] [Fintype M] [DecidableEq M]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (early : Prop)
    (F t : ℝ) (s0 : S) (hF : ValueAt E (Forced early) F) (htF : t ≤ F) :
    jointInf (revealed E r h0 h1) early (r + (1 - r) * t) = (1 - r) * jointInf E early t := by
  have hk : 0 < 1 - r := by linarith
  obtain ⟨m0⟩ := obs_nonempty E s0
  have hcap := cap_feasible E early F t 0 hF htF (le_refl 0)
  have hsup := supp_of_cap E early (F - 0) t 1 s0 hcap
  have hjoint := joint_of_supp E early (F - 0) t 1 hsup
  exact scaled_inf (fun c => JointCost E (Timing early) t c)
    (fun d => JointCost (revealed E r h0 h1) (Timing early) (r + (1 - r) * t) d) (1 - r) hk
    (fun c => reveal_joint_iff E r h0 h1 hr m0 early t c)
    (joint_least E (Timing early) t s0 ⟨1, hjoint⟩)

theorem reveal_cap_inf [Fintype S] [DecidableEq S] [Fintype U] [Fintype M] [DecidableEq M]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (early : Prop)
    (F t ε : ℝ) (s0 : S) (hF : ValueAt E (Forced early) F) (htF : t ≤ F) (hε : 0 ≤ ε) :
    capInf (revealed E r h0 h1) early (r + (1 - r) * F) (r + (1 - r) * t) ((1 - r) * ε) =
      (1 - r) * capInf E early F t ε := by
  have hk : 0 < 1 - r := by linarith
  obtain ⟨m0⟩ := obs_nonempty E s0
  have hcap := cap_feasible E early F t ε hF htF hε
  have he : r + (1 - r) * F - (1 - r) * ε = r + (1 - r) * (F - ε) := by linarith
  have hiff : ∀ c : ℝ, CapCost (revealed E r h0 h1) early (r + (1 - r) * F - (1 - r) * ε)
      (r + (1 - r) * t) ((1 - r) * c) ↔ CapCost E early (F - ε) t c := by
    intro c
    rw [he]
    exact reveal_cap_iff E r h0 h1 hr m0 early (F - ε) t c
  exact scaled_inf (fun c => CapCost E early (F - ε) t c)
    (fun d => CapCost (revealed E r h0 h1) early (r + (1 - r) * F - (1 - r) * ε)
      (r + (1 - r) * t) d) (1 - r) hk hiff (capped_least E early (F - ε) t s0 ⟨1, hcap⟩)

theorem reveal_supp_inf [Fintype S] [DecidableEq S] [Fintype U] [Fintype M] [DecidableEq M]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (early : Prop)
    (F t ε : ℝ) (s0 : S) (hF : ValueAt E (Forced early) F) (htF : t ≤ F) (hε : 0 ≤ ε) :
    suppInf (revealed E r h0 h1) early (r + (1 - r) * F) (r + (1 - r) * t) ((1 - r) * ε) =
      (1 - r) * suppInf E early F t ε := by
  have hk : 0 < 1 - r := by linarith
  obtain ⟨m0⟩ := obs_nonempty E s0
  have hcap := cap_feasible E early F t ε hF htF hε
  have hsup := supp_of_cap E early (F - ε) t 1 s0 hcap
  have he : r + (1 - r) * F - (1 - r) * ε = r + (1 - r) * (F - ε) := by linarith
  have hiff : ∀ c : ℝ, SuppCost (revealed E r h0 h1) early (r + (1 - r) * F - (1 - r) * ε)
      (r + (1 - r) * t) ((1 - r) * c) ↔ SuppCost E early (F - ε) t c := by
    intro c
    rw [he]
    exact reveal_supp_iff E r h0 h1 hr m0 early (F - ε) t c
  exact scaled_inf (fun c => SuppCost E early (F - ε) t c)
    (fun d => SuppCost (revealed E r h0 h1) early (r + (1 - r) * F - (1 - r) * ε)
      (r + (1 - r) * t) d) (1 - r) hk hiff (support_least E early (F - ε) t s0 ⟨1, hsup⟩)

/-- Tolerance ε in the modified experiment corresponds to tolerance ε / (1 - r). -/
theorem reveal_costs_at [Fintype S] [DecidableEq S] [Fintype U] [Fintype M] [DecidableEq M]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (early : Prop)
    (F t ε : ℝ) (s0 : S) (hF : ValueAt E (Forced early) F) (htF : t ≤ F) (hε : 0 ≤ ε) :
    capInf (revealed E r h0 h1) early (r + (1 - r) * F) (r + (1 - r) * t) ε =
        (1 - r) * capInf E early F t (ε / (1 - r)) ∧
      suppInf (revealed E r h0 h1) early (r + (1 - r) * F) (r + (1 - r) * t) ε =
        (1 - r) * suppInf E early F t (ε / (1 - r)) := by
  have hk : 0 < 1 - r := by linarith
  have he : (1 - r) * (ε / (1 - r)) = ε := by
    rw [div_eq_mul_inv, mul_comm ε]
    exact undo_scale (1 - r) ε hk
  have hd : 0 ≤ ε / (1 - r) := div_nonneg hε (le_of_lt hk)
  have hc := reveal_cap_inf E r h0 h1 hr early F t (ε / (1 - r)) s0 hF htF hd
  have hs := reveal_supp_inf E r h0 h1 hr early F t (ε / (1 - r)) s0 hF htF hd
  rw [he] at hc
  rw [he] at hs
  exact ⟨hc, hs⟩

theorem reveal_slack_iff [Fintype S] [DecidableEq S] [Fintype U] [Fintype M] [DecidableEq M]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (early : Prop)
    (F t ε : ℝ) (s0 : S) (hF : ValueAt E (Forced early) F) (htF : t ≤ F) :
    CapSlack (revealed E r h0 h1) early (r + (1 - r) * F) (r + (1 - r) * t) ((1 - r) * ε) ↔
      CapSlack E early F t ε := by
  have hk : 0 < 1 - r := by linarith
  have hj := reveal_joint_inf E r h0 h1 hr early F t s0 hF htF
  have ha : CapSlack (revealed E r h0 h1) early (r + (1 - r) * F) (r + (1 - r) * t)
      ((1 - r) * ε) → CapSlack E early F t ε := by
    intro h
    have h2 : (1 - r) * 0 ≤ (1 - r) * ε := by
      rw [mul_zero]
      exact h.1
    have h3 : 0 ≤ ε := scale_le (1 - r) 0 ε hk h2
    have hc := reveal_cap_inf E r h0 h1 hr early F t ε s0 hF htF h3
    have h4 : capInf (revealed E r h0 h1) early (r + (1 - r) * F) (r + (1 - r) * t)
        ((1 - r) * ε) = jointInf (revealed E r h0 h1) early (r + (1 - r) * t) := h.2
    rw [hc, hj] at h4
    exact ⟨h3, mul_left_cancel₀ hk.ne' h4⟩
  have hb : CapSlack E early F t ε → CapSlack (revealed E r h0 h1) early (r + (1 - r) * F)
      (r + (1 - r) * t) ((1 - r) * ε) := by
    intro h
    have hc := reveal_cap_inf E r h0 h1 hr early F t ε s0 hF htF h.1
    have h5 : capInf E early F t ε = jointInf E early t := h.2
    have h4 : capInf (revealed E r h0 h1) early (r + (1 - r) * F) (r + (1 - r) * t)
        ((1 - r) * ε) = jointInf (revealed E r h0 h1) early (r + (1 - r) * t) := by
      rw [hc, hj, h5]
    exact ⟨mul_nonneg (le_of_lt hk) h.1, h4⟩
  exact Iff.intro ha hb

/-- The capped tolerance threshold scales by 1 - r. -/
theorem reveal_threshold [Fintype S] [DecidableEq S] [Fintype U] [Fintype M] [DecidableEq M]
    (E : Experiment S U M) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : r < 1) (early : Prop)
    (x F t : ℝ) (s0 : S) (hx : ValueAt E (Idle early) x)
    (hxmax : ∀ v, ValueAt E (Idle early) v → v ≤ x) (hF : ValueAt E (Forced early) F)
    (hxt : x < t) (htF : t ≤ F) :
    capThreshold (revealed E r h0 h1) early (r + (1 - r) * F) (r + (1 - r) * t) =
      (1 - r) * capThreshold E early F t := by
  have hk : 0 < 1 - r := by linarith
  obtain ⟨a, ha, _⟩ := cap_threshold E early x F t s0 hx hxmax hF hxt htF
  exact scaled_inf (fun ε => CapSlack E early F t ε)
    (fun ε => CapSlack (revealed E r h0 h1) early (r + (1 - r) * F) (r + (1 - r) * t) ε)
    (1 - r) hk (fun ε => reveal_slack_iff E r h0 h1 hr early F t ε s0 hF htF)
    ⟨a, ha.1, fun ε hε => mem_lowerBounds.mp ha.2 ε hε⟩

/-! Transfer to a prescribed target -/

theorem weight_facts (t u r : ℝ) (h : 0 < 1 - t) (hu : u < 1) (hq : r * (1 - t) = u - t) :
    r < 1 ∧ r + (1 - r) * t = u ∧ (1 - r) * (1 - t) = 1 - u := by
  have hp1 : r < 1 := by
    apply not_le.mp
    intro hge
    have hp := mul_nonneg (sub_nonneg.mpr hge) (le_of_lt h)
    linarith
  have h2 : r + (1 - r) * t = u := by linarith
  have h3 : (1 - r) * (1 - t) = 1 - u := by linarith
  exact ⟨hp1, h2, h3⟩

/-- Revelation probability that moves target t to target u. -/
theorem target_weight (t u : ℝ) (htu : t ≤ u) (hu : u < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ r = (u - t) / (1 - t) ∧ r + (1 - r) * t = u ∧
      1 - r = (1 - u) / (1 - t) := by
  have h : 0 < 1 - t := by linarith
  have hne : 1 - t ≠ 0 := h.ne'
  have hq : (u - t) / (1 - t) * (1 - t) = u - t := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have hn : 0 ≤ u - t := by linarith
  have h0 : 0 ≤ (u - t) / (1 - t) := div_nonneg hn (le_of_lt h)
  have hf := weight_facts t u ((u - t) / (1 - t)) h hu hq
  exact ⟨(u - t) / (1 - t), h0, hf.1, rfl, hf.2.1, (eq_div_iff hne).mpr hf.2.2⟩

/-- Transfer to any fixed target u with t ≤ u < 1, in both sampling models. An independent
    revelation of the state with probability r = (u - t) / (1 - t) moves target t to u. Both
    optimal values stay attained and u lies between them. The three infimum costs scale by
    1 - r, with tolerance ε corresponding to ε / (1 - r). Exact refit ratios are preserved and
    the capped threshold scales by 1 - r. -/
theorem fixed_target_transfer [Fintype S] [DecidableEq S] [Fintype U] [Fintype M]
    [DecidableEq M] (E : Experiment S U M) (early : Prop) (x F t u : ℝ) (s0 : S)
    (hx : ValueAt E (Idle early) x ∧ ∀ v, ValueAt E (Idle early) v → v ≤ x)
    (hF : ValueAt E (Forced early) F ∧ ∀ v, ValueAt E (Forced early) v → v ≤ F)
    (hxt : x < t) (htF : t ≤ F) (htu : t ≤ u) (hu : u < 1) :
    ∃ r : ℝ, ∃ h0 : 0 ≤ r, ∃ h1 : r ≤ 1, ∃ y H : ℝ,
      (r = (u - t) / (1 - t) ∧ 1 - r = (1 - u) / (1 - t) ∧ 0 < 1 - r ∧
        y = r + (1 - r) * x ∧ H = r + (1 - r) * F ∧ y < u ∧ u ≤ H) ∧
      (ValueAt (revealed E r h0 h1) (Idle early) y ∧
        ∀ v, ValueAt (revealed E r h0 h1) (Idle early) v → v ≤ y) ∧
      (ValueAt (revealed E r h0 h1) (Forced early) H ∧
        ∀ v, ValueAt (revealed E r h0 h1) (Forced early) v → v ≤ H) ∧
      jointInf (revealed E r h0 h1) early u = (1 - r) * jointInf E early t ∧
      (∀ ε : ℝ, 0 ≤ ε →
        capInf (revealed E r h0 h1) early H u ε =
            (1 - r) * capInf E early F t (ε / (1 - r)) ∧
          suppInf (revealed E r h0 h1) early H u ε =
            (1 - r) * suppInf E early F t (ε / (1 - r))) ∧
      capInf (revealed E r h0 h1) early H u 0 / jointInf (revealed E r h0 h1) early u =
        capInf E early F t 0 / jointInf E early t ∧
      suppInf (revealed E r h0 h1) early H u 0 / jointInf (revealed E r h0 h1) early u =
        suppInf E early F t 0 / jointInf E early t ∧
      capThreshold (revealed E r h0 h1) early H u = (1 - r) * capThreshold E early F t := by
  obtain ⟨r, h0, hr, hdef, he, hk⟩ := target_weight t u htu hu
  have h1 : r ≤ 1 := le_of_lt hr
  have hpos : 0 < 1 - r := by linarith
  obtain ⟨m0⟩ := obs_nonempty E s0
  have hgx := reveal_greatest E r h0 h1 hr m0 false (Idle early) (Idle early)
    (fun p hp => restrict_idle early p hp)
    (fun p hp => extend_idle early (rightAct E) m0 p hp) x hx
  have hgF := reveal_greatest E r h0 h1 hr m0 true (Forced early) (Forced early)
    (fun p hp => restrict_forced early p hp)
    (fun p hp => extend_forced early (rightAct E) m0 p hp) F hF
  have hlt := mul_lt_mul_of_pos_left hxt hpos
  have hle := mul_le_mul_of_nonneg_left htF (le_of_lt hpos)
  have hy : r + (1 - r) * x < u := by linarith
  have hH : u ≤ r + (1 - r) * F := by linarith
  have hj := reveal_joint_inf E r h0 h1 hr early F t s0 hF.1 htF
  rw [he] at hj
  have hc : ∀ ε : ℝ, 0 ≤ ε →
      capInf (revealed E r h0 h1) early (r + (1 - r) * F) u ε =
          (1 - r) * capInf E early F t (ε / (1 - r)) ∧
        suppInf (revealed E r h0 h1) early (r + (1 - r) * F) u ε =
          (1 - r) * suppInf E early F t (ε / (1 - r)) := by
    intro ε hε
    have h := reveal_costs_at E r h0 h1 hr early F t ε s0 hF.1 htF hε
    rw [he] at h
    exact h
  have hz := hc 0 (le_refl 0)
  rw [zero_div] at hz
  have hrc : capInf (revealed E r h0 h1) early (r + (1 - r) * F) u 0 /
      jointInf (revealed E r h0 h1) early u = capInf E early F t 0 / jointInf E early t := by
    rw [hz.1, hj]
    exact mul_div_mul_left _ _ hpos.ne'
  have hrs : suppInf (revealed E r h0 h1) early (r + (1 - r) * F) u 0 /
      jointInf (revealed E r h0 h1) early u = suppInf E early F t 0 / jointInf E early t := by
    rw [hz.2, hj]
    exact mul_div_mul_left _ _ hpos.ne'
  have hth := reveal_threshold E r h0 h1 hr early x F t s0 hx.1 hx.2 hF.1 hxt htF
  rw [he] at hth
  exact ⟨r, h0, h1, r + (1 - r) * x, r + (1 - r) * F,
    ⟨hdef, hk, hpos, rfl, rfl, hy, hH⟩, hgx, hgF, hj, hc, hrc, hrs, hth⟩

end FiniteCommitment

/-! ### Block family: experiments and compulsory optimum
    N disjoint copies of the first experiment, with block blanks, unindexed A descriptions,
    indexed B names and one common B symbol. The compulsory optimum is found for every
    N at least 6 and every law with name probability p(14 - 11p + 3b)/(6 - p), 0 ≤ b ≤ 1.
    The two laws of the paper are b = 0 and b = (1 - p)/3. -/
namespace BlockCommitment

abbrev BSt (N : ℕ) := Fin N × QuestionCommitment.St
abbrev BAct (N : ℕ) := Fin N × QuestionCommitment.Act
/-- Block blank, local A description, common B symbol (none) or indexed B name. -/
abbrev BObs (N : ℕ) :=
  Sum (Fin N) (Sum QuestionCommitment.Loc (Option (Fin N × (Fin 6 × Bool))))

/-- Blank probability p and name probability h. -/
structure Weights where
  p : ℝ
  h : ℝ
  p_nonneg : 0 ≤ p
  h_nonneg : 0 ≤ h
  total_le : p + h ≤ 1

variable {N : ℕ}

/-! Elementary sums -/

noncomputable def dl {K : Type} [DecidableEq K] (k0 k : K) : ℝ := if k = k0 then 1 else 0

theorem dl_eq {K : Type} [DecidableEq K] {k0 k : K} (h : k = k0) : dl k0 k = 1 := by
  simp [dl, h]

theorem dl_self {K : Type} [DecidableEq K] (k : K) : dl k k = 1 := dl_eq rfl

theorem dl_ne {K : Type} [DecidableEq K] {k0 k : K} (h : ¬ k = k0) : dl k0 k = 0 := by
  simp [dl, h]

theorem dl_sum {K : Type} [Fintype K] [DecidableEq K] (k0 : K) : ∑ k : K, dl k0 k = 1 := by
  have h : ∑ k : K, dl k0 k = dl k0 k0 :=
    Finset.sum_eq_single k0 (fun k _ hk => dl_ne hk)
      (fun h => absurd (Finset.mem_univ k0) h)
  exact h.trans (dl_self k0)

theorem point_sum {K : Type} [Fintype K] [DecidableEq K] (k0 : K) (c : ℝ) (f : K → ℝ) :
    ∑ k : K, (if k = k0 then c else 0) * f k = c * f k0 := by
  have h : ∑ k : K, (if k = k0 then c else 0) * f k = (if k0 = k0 then c else 0) * f k0 :=
    Finset.sum_eq_single k0 (fun k _ hk => by simp [hk])
      (fun h => absurd (Finset.mem_univ k0) h)
  exact h.trans (by simp)

theorem sum_two {K : Type} [Fintype K] (a b : ℝ) (f g : K → ℝ) :
    ∑ k : K, (a * f k + b * g k) = a * (∑ k : K, f k) + b * ∑ k : K, g k := by
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem sum_three {K : Type} [Fintype K] (a b c : ℝ) (f g e : K → ℝ) :
    ∑ k : K, (a * f k + b * g k + c * e k) =
      a * (∑ k : K, f k) + b * (∑ k : K, g k) + c * ∑ k : K, e k := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]

theorem const_fin (c : ℝ) : ∑ _i : Fin N, c = (N : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem row_sum (f : Fin N → ℝ) (c : ℝ) (h : ∀ i, f i ≤ c) :
    (∑ i : Fin N, f i) ≤ (N : ℝ) * c := by
  have h1 : (∑ i : Fin N, f i) ≤ ∑ _i : Fin N, c := Finset.sum_le_sum (fun i _ => h i)
  exact h1.trans (le_of_eq (const_fin c))

theorem grid_sum {K : Type} [Fintype K] (F : Fin N × K → ℝ) :
    ∑ k : Fin N × K, F k = ∑ i : Fin N, ∑ y : K, F (i, y) := by
  rw [Fintype.sum_prod_type]

theorem grid_swap {K : Type} [Fintype K] (F : Fin N × K → ℝ) :
    ∑ k : Fin N × K, F k = ∑ y : K, ∑ i : Fin N, F (i, y) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem grid_const {K : Type} [Fintype K] (hK : ∀ c : ℝ, ∑ _k : K, c = 12 * c) (v : ℝ) :
    ∑ _k : Fin N × K, v = 12 * (N : ℝ) * v := by
  have h1 : ∑ _k : Fin N × K, v = ∑ _i : Fin N, ∑ _y : K, v :=
    grid_sum (fun _ : Fin N × K => v)
  have h2 : ∑ _i : Fin N, ∑ _y : K, v = ∑ _i : Fin N, 12 * v :=
    Finset.sum_congr rfl (fun _ _ => hK v)
  have h3 : ∑ _i : Fin N, 12 * v = (N : ℝ) * (12 * v) := const_fin (12 * v)
  linarith

/-! Casts and small algebraic facts -/

theorem real_sum {K : Type} [Fintype K] (f : K → ℕ) :
    (((∑ k : K, f k) : ℕ) : ℝ) = ∑ k : K, (f k : ℝ) := by
  rw [Nat.cast_sum]

/-- A bound on a finite sum of counts passes to the real sum. -/
theorem real_total {K : Type} [Fintype K] (f : K → ℕ) (c : ℕ) (d : ℝ) (hd : (c : ℝ) = d)
    (h : (∑ k : K, f k) ≤ c) : (∑ k : K, (f k : ℝ)) ≤ d := by
  have h1 : (((∑ k : K, f k) : ℕ) : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr h
  exact (le_of_eq (real_sum f).symm).trans (h1.trans (le_of_eq hd))

theorem real_weigh (a b : ℕ) (h : a + 2 * b ≤ 12) : (a : ℝ) + 2 * (b : ℝ) ≤ 12 := by
  have h0 : a + (b + b) ≤ 12 := by omega
  have h1 : ((a + (b + b) : ℕ) : ℝ) ≤ ((12 : ℕ) : ℝ) := Nat.cast_le.mpr h0
  have e1 : ((a + (b + b) : ℕ) : ℝ) = (a : ℝ) + ((b + b : ℕ) : ℝ) := Nat.cast_add a (b + b)
  have e2 : ((b + b : ℕ) : ℝ) = (b : ℝ) + (b : ℝ) := Nat.cast_add b b
  have e3 : ((12 : ℕ) : ℝ) = 12 := by norm_num
  linarith

/-- The weighted count bound passes to real sums. -/
theorem real_pair {K L : Type} [Fintype K] [Fintype L] (f : K → ℕ) (g : L → ℕ)
    (h : (∑ k : K, f k) + 2 * (∑ l : L, g l) ≤ 12) :
    (∑ k : K, (f k : ℝ)) + 2 * (∑ l : L, (g l : ℝ)) ≤ 12 := by
  have h1 := real_weigh (∑ k : K, f k) (∑ l : L, g l) h
  rw [real_sum f, real_sum g] at h1
  exact h1

theorem real_one {a : ℕ} (h : a = 1) : (a : ℝ) = 1 := by
  simp [h]

theorem real_zero {a : ℕ} (h : a = 0) : (a : ℝ) = 0 := by
  simp [h]

theorem real_six (hN : 6 ≤ N) : (6 : ℝ) ≤ (N : ℝ) := by
  have h : ((6 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have e : ((6 : ℕ) : ℝ) = 6 := by norm_num
  linarith

/-- One of two nonnegative scores is at most their sum. -/
theorem route_bit {X : Type} (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) (r : Bool → X) :
    ∀ b : Bool, g (r b) ≤ g (r true) + g (r false)
  | true => by
      have h := hg (r false)
      linarith
  | false => by
      have h := hg (r true)
      linarith

theorem ratio_mul (x b : ℝ) (hb : 0 < b) : x / b * b = x := by
  have h1 : x / b = x * Inv.inv b := div_eq_mul_inv x b
  have h2 : b * (Inv.inv b * x) = x := FiniteCommitment.undo_scale b x hb
  have h3 : x * Inv.inv b * b = b * (Inv.inv b * x) :=
    (mul_comm (x * Inv.inv b) b).trans
      (congrArg (fun y : ℝ => b * y) (mul_comm x (Inv.inv b)))
  rw [h1]
  exact h3.trans h2

/-! The experiment -/

/-- An action is acceptable only in the block of the state. -/
def bacc (u : BAct N) (s : BSt N) : Bool :=
  decide (u.1 = s.1) && QuestionCommitment.acc u.2 s.2

theorem bacc_ok : ∀ s : BSt N, ∃ u : BAct N, bacc u s = true
  | (i, Sum.inl a) =>
      Exists.intro (i, Sum.inl a.1) (by simp [bacc, QuestionCommitment.acc])
  | (i, Sum.inr n) =>
      Exists.intro (i, Sum.inr n) (by simp [bacc, QuestionCommitment.acc])

noncomputable def lawA (w : Weights) (i : Fin N) (a : QuestionCommitment.Loc) : BObs N → ℝ
  | Sum.inl j => if j = i then w.p else 0
  | Sum.inr (Sum.inl c) => if c = a then 1 - w.p else 0
  | Sum.inr (Sum.inr _) => 0

noncomputable def lawB (w : Weights) (i : Fin N) (n : Fin 6 × Bool) : BObs N → ℝ
  | Sum.inl j => if j = i then w.p else 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr none) => 1 - w.p - w.h
  | Sum.inr (Sum.inr (some m)) => if m = (i, n) then w.h else 0

theorem lawA_sum (w : Weights) (i : Fin N) (a : QuestionCommitment.Loc) (f : BObs N → ℝ) :
    ∑ m : BObs N, lawA w i a m * f m =
      w.p * f (Sum.inl i) + (1 - w.p) * f (Sum.inr (Sum.inl a)) := by
  have e1 : ∑ j : Fin N, lawA w i a (Sum.inl j) * f (Sum.inl j) = w.p * f (Sum.inl i) :=
    point_sum i w.p (fun j => f (Sum.inl j))
  have e2 : ∑ c : QuestionCommitment.Loc,
      lawA w i a (Sum.inr (Sum.inl c)) * f (Sum.inr (Sum.inl c)) =
        (1 - w.p) * f (Sum.inr (Sum.inl a)) :=
    point_sum a (1 - w.p) (fun c => f (Sum.inr (Sum.inl c)))
  have e3 : ∑ o : Option (Fin N × (Fin 6 × Bool)),
      lawA w i a (Sum.inr (Sum.inr o)) * f (Sum.inr (Sum.inr o)) = 0 :=
    Finset.sum_eq_zero (fun o _ => by
      show (0 : ℝ) * f (Sum.inr (Sum.inr o)) = 0
      exact zero_mul _)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, e1, e2, e3]
  linarith

theorem lawB_sum (w : Weights) (i : Fin N) (n : Fin 6 × Bool) (f : BObs N → ℝ) :
    ∑ m : BObs N, lawB w i n m * f m =
      w.p * f (Sum.inl i) + w.h * f (Sum.inr (Sum.inr (some (i, n)))) +
        (1 - w.p - w.h) * f (Sum.inr (Sum.inr none)) := by
  have e1 : ∑ j : Fin N, lawB w i n (Sum.inl j) * f (Sum.inl j) = w.p * f (Sum.inl i) :=
    point_sum i w.p (fun j => f (Sum.inl j))
  have e2 : ∑ c : QuestionCommitment.Loc,
      lawB w i n (Sum.inr (Sum.inl c)) * f (Sum.inr (Sum.inl c)) = 0 :=
    Finset.sum_eq_zero (fun c _ => by
      show (0 : ℝ) * f (Sum.inr (Sum.inl c)) = 0
      exact zero_mul _)
  have e3 : ∑ m : Fin N × (Fin 6 × Bool),
      lawB w i n (Sum.inr (Sum.inr (some m))) * f (Sum.inr (Sum.inr (some m))) =
        w.h * f (Sum.inr (Sum.inr (some (i, n)))) :=
    point_sum (i, n) w.h (fun m => f (Sum.inr (Sum.inr (some m))))
  have e4 : lawB w i n (Sum.inr (Sum.inr none)) = 1 - w.p - w.h := rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option, e1, e2, e3, e4]
  linarith

theorem lawA_nonneg (w : Weights) (i : Fin N) (a : QuestionCommitment.Loc) :
    ∀ m : BObs N, 0 ≤ lawA w i a m
  | Sum.inl j => by
      have hp := w.p_nonneg
      show (0 : ℝ) ≤ if j = i then w.p else 0
      split
      · exact hp
      · exact le_refl _
  | Sum.inr (Sum.inl c) => by
      have hp := w.h_nonneg
      have ht := w.total_le
      show (0 : ℝ) ≤ if c = a then 1 - w.p else 0
      split
      · linarith
      · exact le_refl _
  | Sum.inr (Sum.inr _) => le_refl (0 : ℝ)

theorem lawB_nonneg (w : Weights) (i : Fin N) (n : Fin 6 × Bool) :
    ∀ m : BObs N, 0 ≤ lawB w i n m
  | Sum.inl j => by
      have hp := w.p_nonneg
      show (0 : ℝ) ≤ if j = i then w.p else 0
      split
      · exact hp
      · exact le_refl _
  | Sum.inr (Sum.inl _) => le_refl (0 : ℝ)
  | Sum.inr (Sum.inr none) => by
      have ht := w.total_le
      show (0 : ℝ) ≤ 1 - w.p - w.h
      linarith
  | Sum.inr (Sum.inr (some m)) => by
      have hp := w.h_nonneg
      show (0 : ℝ) ≤ if m = (i, n) then w.h else 0
      split
      · exact hp
      · exact le_refl _

theorem lawA_total (w : Weights) (i : Fin N) (a : QuestionCommitment.Loc) :
    ∑ m : BObs N, lawA w i a m = 1 := by
  have h : ∑ m : BObs N, lawA w i a m * (1 : ℝ) = w.p * 1 + (1 - w.p) * 1 :=
    lawA_sum w i a (fun _ => (1 : ℝ))
  have e : ∑ m : BObs N, lawA w i a m = ∑ m : BObs N, lawA w i a m * (1 : ℝ) :=
    Finset.sum_congr rfl (fun m _ => (mul_one _).symm)
  exact e.trans (h.trans (by linarith))

theorem lawB_total (w : Weights) (i : Fin N) (n : Fin 6 × Bool) :
    ∑ m : BObs N, lawB w i n m = 1 := by
  have h : ∑ m : BObs N, lawB w i n m * (1 : ℝ) =
      w.p * 1 + w.h * 1 + (1 - w.p - w.h) * 1 := lawB_sum w i n (fun _ => (1 : ℝ))
  have e : ∑ m : BObs N, lawB w i n m = ∑ m : BObs N, lawB w i n m * (1 : ℝ) :=
    Finset.sum_congr rfl (fun m _ => (mul_one _).symm)
  exact e.trans (h.trans (by linarith))

noncomputable def blockLaw (w : Weights) : BSt N → BObs N → ℝ
  | (i, Sum.inl a) => lawA w i a
  | (i, Sum.inr n) => lawB w i n

theorem blockLaw_nonneg (w : Weights) : ∀ (s : BSt N) (m : BObs N), 0 ≤ blockLaw w s m
  | (i, Sum.inl a), m => lawA_nonneg w i a m
  | (i, Sum.inr n), m => lawB_nonneg w i n m

theorem blockLaw_total (w : Weights) : ∀ s : BSt N, ∑ m : BObs N, blockLaw w s m = 1
  | (i, Sum.inl a) => lawA_total w i a
  | (i, Sum.inr n) => lawB_total w i n

/-- The block experiment with blank probability w.p and name probability w.h. -/
noncomputable def blockExp (N : ℕ) (w : Weights) :
    FiniteCommitment.Experiment (BSt N) (BAct N) (BObs N) :=
  FiniteCommitment.Experiment.mk bacc bacc_ok (blockLaw w) (blockLaw_nonneg w)
    (blockLaw_total w)

/-! Scores of single actions -/

noncomputable def score (u : BAct N) (s : BSt N) : ℝ := if bacc u s then (1 : ℝ) else 0

theorem score_nonneg (u : BAct N) (s : BSt N) : 0 ≤ score u s :=
  (FiniteCommitment.ind_bounds (bacc u s)).1

theorem score_le_one (u : BAct N) (s : BSt N) : score u s ≤ 1 :=
  (FiniteCommitment.ind_bounds (bacc u s)).2

theorem score_zero (u : BAct N) (i : Fin N) (s : QuestionCommitment.St) (h : ¬ u.1 = i) :
    score u (i, s) = 0 := by
  unfold score bacc
  simp [h]

theorem score_off (j i : Fin N) (x : QuestionCommitment.Act) (s : QuestionCommitment.St)
    (h : ¬ j = i) : score (j, x) (i, s) = 0 := score_zero (j, x) i s h

theorem score_in (i : Fin N) (x : QuestionCommitment.Act) (s : QuestionCommitment.St) :
    score (i, x) (i, s) = (QuestionCommitment.hit x s : ℝ) := by
  unfold score bacc QuestionCommitment.hit
  by_cases h : QuestionCommitment.acc x s = true
  · simp [h]
  · simp [h]

/-- Out-of-block outputs never beat the same local action inside the block. -/
theorem score_le (u : BAct N) (i : Fin N) (s : QuestionCommitment.St) :
    score u (i, s) ≤ (QuestionCommitment.hit u.2 s : ℝ) := by
  by_cases h : u.1 = i
  · subst h
    exact le_of_eq (score_in u.1 u.2 s)
  · rw [score_zero u i s h]
    exact Nat.cast_nonneg _

theorem score_point (u : BAct N) (i : Fin N) (s : QuestionCommitment.St) :
    score u (i, s) ≤ dl u.1 i := by
  by_cases h : i = u.1
  · rw [dl_eq h]
    exact score_le_one u (i, s)
  · rw [dl_ne h]
    exact le_of_eq (score_zero u i s (fun hh => h hh.symm))

/-- One action serves a fixed local state in at most one block. -/
theorem column_le (u : BAct N) (s : QuestionCommitment.St) :
    (∑ i : Fin N, score u (i, s)) ≤ 1 := by
  have h : (∑ i : Fin N, score u (i, s)) ≤ ∑ i : Fin N, dl u.1 i :=
    Finset.sum_le_sum (fun i _ => score_point u i s)
  exact h.trans (le_of_eq (dl_sum u.1))

theorem ends_row (u : BAct N) (i : Fin N) :
    (∑ n : Fin 6 × Bool, score u (i, Sum.inr n)) ≤ dl u.1 i := by
  by_cases h : i = u.1
  · have c := (QuestionCommitment.cover0 u.2).2
    have c1 : (∑ n : Fin 6 × Bool, (QuestionCommitment.hit u.2 (Sum.inr n) : ℝ)) ≤ 1 :=
      real_total (fun n : Fin 6 × Bool => QuestionCommitment.hit u.2 (Sum.inr n)) 1 1
        Nat.cast_one c
    have c2 : (∑ n : Fin 6 × Bool, score u (i, Sum.inr n)) ≤
        ∑ n : Fin 6 × Bool, (QuestionCommitment.hit u.2 (Sum.inr n) : ℝ) :=
      Finset.sum_le_sum (fun n _ => score_le u i (Sum.inr n))
    rw [dl_eq h]
    exact c2.trans c1
  · rw [dl_ne h]
    exact le_of_eq (Finset.sum_eq_zero
      (fun n _ => score_zero u i (Sum.inr n) (fun hh => h hh.symm)))

/-- One action names at most one of the 12N endpoints. -/
theorem ends_le (u : BAct N) :
    (∑ k : Fin N × (Fin 6 × Bool), score u (k.1, Sum.inr k.2)) ≤ 1 := by
  have h1 : (∑ k : Fin N × (Fin 6 × Bool), score u (k.1, Sum.inr k.2)) =
      ∑ i : Fin N, ∑ n : Fin 6 × Bool, score u (i, Sum.inr n) :=
    grid_sum (fun k : Fin N × (Fin 6 × Bool) => score u (k.1, Sum.inr k.2))
  have h2 : (∑ i : Fin N, ∑ n : Fin 6 × Bool, score u (i, Sum.inr n)) ≤
      ∑ i : Fin N, dl u.1 i := Finset.sum_le_sum (fun i _ => ends_row u i)
  have h3 : ∑ i : Fin N, dl u.1 i = 1 := dl_sum u.1
  linarith

/-- A binary answer reaches at most the total coverage of its two outputs. -/
theorem route_sum {T X : Type} [Fintype T] (f : X → T → ℝ) (hf : ∀ x t, 0 ≤ f x t)
    (r : Bool → X) (q : T → Bool) :
    (∑ t : T, f (r (q t)) t) ≤ (∑ t : T, f (r true) t) + ∑ t : T, f (r false) t := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun t _ =>
    route_bit (fun x : X => f x t) (fun x => hf x t) r (q t))

/-! Performance of one plan, observation by observation -/

noncomputable def got (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N)) (m : BObs N)
    (s : BSt N) : ℝ := score (FiniteCommitment.planOut pl m s) s

theorem plan_A (w : Weights) (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N))
    (i : Fin N) (a : QuestionCommitment.Loc) :
    FiniteCommitment.planValue (blockExp N w) (i, Sum.inl a) pl =
      w.p * got pl (Sum.inl i) (i, Sum.inl a) +
        (1 - w.p) * got pl (Sum.inr (Sum.inl a)) (i, Sum.inl a) :=
  lawA_sum w i a (fun m => got pl m (i, Sum.inl a))

theorem plan_B (w : Weights) (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N))
    (i : Fin N) (n : Fin 6 × Bool) :
    FiniteCommitment.planValue (blockExp N w) (i, Sum.inr n) pl =
      w.p * got pl (Sum.inl i) (i, Sum.inr n) +
        w.h * got pl (Sum.inr (Sum.inr (some (i, n)))) (i, Sum.inr n) +
        (1 - w.p - w.h) * got pl (Sum.inr (Sum.inr none)) (i, Sum.inr n) :=
  lawB_sum w i n (fun m => got pl m (i, Sum.inr n))

theorem got_forced (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N))
    (hf : ∀ m, (pl m).2.1 = true) (m : BObs N) (s : BSt N) :
    got pl m s = score ((pl m).2.2.2 ((pl m).1 s)) s := by
  have h : FiniteCommitment.planOut pl m s = (pl m).2.2.2 ((pl m).1 s) := by
    unfold FiniteCommitment.planOut
    simp [hf m]
  unfold got
  rw [h]

def dLoc (a : QuestionCommitment.DA) : QuestionCommitment.Loc :=
  (a.1, ⟨QuestionCommitment.face a.2.1, fun _ => a.2.2⟩)

noncomputable def blankA (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N))
    (i : Fin N) : ℝ :=
  ∑ a : QuestionCommitment.DA, got pl (Sum.inl i) (i, Sum.inl (dLoc a))

noncomputable def blankB (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N))
    (i : Fin N) : ℝ :=
  ∑ n : Fin 6 × Bool, got pl (Sum.inl i) (i, Sum.inr n)

noncomputable def descr (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N))
    (a : QuestionCommitment.DA) : ℝ :=
  ∑ i : Fin N, got pl (Sum.inr (Sum.inl (dLoc a))) (i, Sum.inl (dLoc a))

noncomputable def named (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N)) : ℝ :=
  ∑ k : Fin N × (Fin 6 × Bool),
    got pl (Sum.inr (Sum.inr (some (k.1, k.2)))) (k.1, Sum.inr k.2)

noncomputable def shared (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N)) : ℝ :=
  ∑ k : Fin N × (Fin 6 × Bool), got pl (Sum.inr (Sum.inr none)) (k.1, Sum.inr k.2)

/-- Total success over blocks and design A states. -/
noncomputable def sumA (w : Weights) (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N)) :
    ℝ :=
  ∑ k : Fin N × QuestionCommitment.DA,
    FiniteCommitment.planValue (blockExp N w) (k.1, Sum.inl (dLoc k.2)) pl

/-- Total success over blocks and B states. -/
noncomputable def sumB (w : Weights) (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N)) :
    ℝ :=
  ∑ k : Fin N × (Fin 6 × Bool),
    FiniteCommitment.planValue (blockExp N w) (k.1, Sum.inr k.2) pl

theorem group_A (w : Weights) (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N)) :
    sumA w pl = w.p * (∑ i : Fin N, blankA pl i) +
      (1 - w.p) * ∑ a : QuestionCommitment.DA, descr pl a := by
  have h1 : sumA w pl = ∑ k : Fin N × QuestionCommitment.DA,
      (w.p * got pl (Sum.inl k.1) (k.1, Sum.inl (dLoc k.2)) +
        (1 - w.p) * got pl (Sum.inr (Sum.inl (dLoc k.2))) (k.1, Sum.inl (dLoc k.2))) := by
    unfold sumA
    exact Finset.sum_congr rfl (fun k _ => plan_A w pl k.1 (dLoc k.2))
  have h2 : ∑ k : Fin N × QuestionCommitment.DA,
      got pl (Sum.inl k.1) (k.1, Sum.inl (dLoc k.2)) = ∑ i : Fin N, blankA pl i :=
    grid_sum (fun k : Fin N × QuestionCommitment.DA =>
      got pl (Sum.inl k.1) (k.1, Sum.inl (dLoc k.2)))
  have h3 : ∑ k : Fin N × QuestionCommitment.DA,
      got pl (Sum.inr (Sum.inl (dLoc k.2))) (k.1, Sum.inl (dLoc k.2)) =
        ∑ a : QuestionCommitment.DA, descr pl a :=
    grid_swap (fun k : Fin N × QuestionCommitment.DA =>
      got pl (Sum.inr (Sum.inl (dLoc k.2))) (k.1, Sum.inl (dLoc k.2)))
  have h4 : ∑ k : Fin N × QuestionCommitment.DA,
      (w.p * got pl (Sum.inl k.1) (k.1, Sum.inl (dLoc k.2)) +
        (1 - w.p) * got pl (Sum.inr (Sum.inl (dLoc k.2))) (k.1, Sum.inl (dLoc k.2))) =
      w.p * (∑ k : Fin N × QuestionCommitment.DA,
        got pl (Sum.inl k.1) (k.1, Sum.inl (dLoc k.2))) +
      (1 - w.p) * ∑ k : Fin N × QuestionCommitment.DA,
        got pl (Sum.inr (Sum.inl (dLoc k.2))) (k.1, Sum.inl (dLoc k.2)) :=
    sum_two w.p (1 - w.p)
      (fun k : Fin N × QuestionCommitment.DA =>
        got pl (Sum.inl k.1) (k.1, Sum.inl (dLoc k.2)))
      (fun k : Fin N × QuestionCommitment.DA =>
        got pl (Sum.inr (Sum.inl (dLoc k.2))) (k.1, Sum.inl (dLoc k.2)))
  rw [h1, h4, h2, h3]

theorem group_B (w : Weights) (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N)) :
    sumB w pl = w.p * (∑ i : Fin N, blankB pl i) + w.h * named pl +
      (1 - w.p - w.h) * shared pl := by
  have h1 : sumB w pl = ∑ k : Fin N × (Fin 6 × Bool),
      (w.p * got pl (Sum.inl k.1) (k.1, Sum.inr k.2) +
        w.h * got pl (Sum.inr (Sum.inr (some (k.1, k.2)))) (k.1, Sum.inr k.2) +
        (1 - w.p - w.h) * got pl (Sum.inr (Sum.inr none)) (k.1, Sum.inr k.2)) := by
    unfold sumB
    exact Finset.sum_congr rfl (fun k _ => plan_B w pl k.1 k.2)
  have h2 : ∑ k : Fin N × (Fin 6 × Bool), got pl (Sum.inl k.1) (k.1, Sum.inr k.2) =
      ∑ i : Fin N, blankB pl i :=
    grid_sum (fun k : Fin N × (Fin 6 × Bool) => got pl (Sum.inl k.1) (k.1, Sum.inr k.2))
  have h4 : ∑ k : Fin N × (Fin 6 × Bool),
      (w.p * got pl (Sum.inl k.1) (k.1, Sum.inr k.2) +
        w.h * got pl (Sum.inr (Sum.inr (some (k.1, k.2)))) (k.1, Sum.inr k.2) +
        (1 - w.p - w.h) * got pl (Sum.inr (Sum.inr none)) (k.1, Sum.inr k.2)) =
      w.p * (∑ k : Fin N × (Fin 6 × Bool), got pl (Sum.inl k.1) (k.1, Sum.inr k.2)) +
        w.h * named pl + (1 - w.p - w.h) * shared pl :=
    sum_three w.p w.h (1 - w.p - w.h)
      (fun k : Fin N × (Fin 6 × Bool) => got pl (Sum.inl k.1) (k.1, Sum.inr k.2))
      (fun k : Fin N × (Fin 6 × Bool) =>
        got pl (Sum.inr (Sum.inr (some (k.1, k.2)))) (k.1, Sum.inr k.2))
      (fun k : Fin N × (Fin 6 × Bool) =>
        got pl (Sum.inr (Sum.inr none)) (k.1, Sum.inr k.2))
  rw [h1, h4, h2]

/-! Bounds for compulsory plans -/

/-- Scaled form of a + 2 d ≤ 1 and d ≤ 1/6 for every local question and decoder. -/
theorem local_core (Q : QuestionCommitment.St → Bool) (r : Bool → QuestionCommitment.Act) :
    (∑ a : QuestionCommitment.DA,
        QuestionCommitment.hit (r (Q (QuestionCommitment.dA a))) (QuestionCommitment.dA a)) +
      2 * (∑ n : Fin 6 × Bool, QuestionCommitment.hit (r (Q (Sum.inr n))) (Sum.inr n)) ≤ 12 ∧
    (∑ n : Fin 6 × Bool, QuestionCommitment.hit (r (Q (Sum.inr n))) (Sum.inr n)) ≤ 2 := by
  have h1 := QuestionCommitment.bit_cover QuestionCommitment.dA Q r
  have h2 : (∑ n : Fin 6 × Bool, QuestionCommitment.hit (r (Q (Sum.inr n))) (Sum.inr n)) ≤
      (∑ n : Fin 6 × Bool, QuestionCommitment.hit (r true) (Sum.inr n)) +
        (∑ n : Fin 6 × Bool, QuestionCommitment.hit (r false) (Sum.inr n)) :=
    QuestionCommitment.bit_cover (fun n : Fin 6 × Bool => Sum.inr n) Q r
  have h3 := (QuestionCommitment.cover0 (r true)).1
  have h4 := (QuestionCommitment.cover0 (r true)).2
  have h5 := (QuestionCommitment.cover0 (r false)).1
  have h6 := (QuestionCommitment.cover0 (r false)).2
  constructor
  · omega
  · omega

theorem local_core_real (Q : QuestionCommitment.St → Bool)
    (r : Bool → QuestionCommitment.Act) :
    (∑ a : QuestionCommitment.DA,
        (QuestionCommitment.hit (r (Q (QuestionCommitment.dA a)))
          (QuestionCommitment.dA a) : ℝ)) +
      2 * (∑ n : Fin 6 × Bool,
        (QuestionCommitment.hit (r (Q (Sum.inr n))) (Sum.inr n) : ℝ)) ≤ 12 ∧
    (∑ n : Fin 6 × Bool,
      (QuestionCommitment.hit (r (Q (Sum.inr n))) (Sum.inr n) : ℝ)) ≤ 2 := by
  have h := local_core Q r
  constructor
  · exact real_pair
      (fun a : QuestionCommitment.DA =>
        QuestionCommitment.hit (r (Q (QuestionCommitment.dA a))) (QuestionCommitment.dA a))
      (fun n : Fin 6 × Bool => QuestionCommitment.hit (r (Q (Sum.inr n))) (Sum.inr n)) h.1
  · exact real_total
      (fun n : Fin 6 × Bool => QuestionCommitment.hit (r (Q (Sum.inr n))) (Sum.inr n)) 2 2
      (by norm_num) h.2

theorem blank_row_aux (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N)) (i : Fin N)
    (Q : QuestionCommitment.St → Bool) (r : Bool → QuestionCommitment.Act)
    (hs : ∀ s, got pl (Sum.inl i) (i, s) ≤ (QuestionCommitment.hit (r (Q s)) s : ℝ)) :
    blankA pl i + 2 * blankB pl i ≤ 12 ∧ blankB pl i ≤ 2 := by
  have h1 := (local_core_real Q r).1
  have h2 := (local_core_real Q r).2
  have hA : blankA pl i ≤ ∑ a : QuestionCommitment.DA,
      (QuestionCommitment.hit (r (Q (QuestionCommitment.dA a)))
        (QuestionCommitment.dA a) : ℝ) := by
    unfold blankA
    exact Finset.sum_le_sum (fun a _ => hs (QuestionCommitment.dA a))
  have hB : blankB pl i ≤ ∑ n : Fin 6 × Bool,
      (QuestionCommitment.hit (r (Q (Sum.inr n))) (Sum.inr n) : ℝ) := by
    unfold blankB
    exact Finset.sum_le_sum (fun n _ => hs (Sum.inr n))
  constructor
  · linarith
  · linarith

theorem blank_row (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N))
    (hf : ∀ m, (pl m).2.1 = true) (i : Fin N) :
    blankA pl i + 2 * blankB pl i ≤ 12 ∧ blankB pl i ≤ 2 :=
  blank_row_aux pl i (fun s => (pl (Sum.inl i)).1 (i, s))
    (fun b => ((pl (Sum.inl i)).2.2.2 b).2) (fun s => by
      rw [got_forced pl hf]
      exact score_le _ i s)

theorem column_two (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N))
    (hf : ∀ m, (pl m).2.1 = true) (m : BObs N) (s : QuestionCommitment.St) :
    (∑ i : Fin N, got pl m (i, s)) ≤ 2 := by
  have h1 : ∑ i : Fin N, got pl m (i, s) =
      ∑ i : Fin N, score ((pl m).2.2.2 ((pl m).1 (i, s))) (i, s) :=
    Finset.sum_congr rfl (fun i _ => got_forced pl hf m (i, s))
  have h2 : (∑ i : Fin N, score ((pl m).2.2.2 ((pl m).1 (i, s))) (i, s)) ≤
      (∑ i : Fin N, score ((pl m).2.2.2 true) (i, s)) +
        ∑ i : Fin N, score ((pl m).2.2.2 false) (i, s) :=
    route_sum (fun (u : BAct N) (i : Fin N) => score u (i, s))
      (fun u i => score_nonneg u (i, s)) (pl m).2.2.2 (fun i => (pl m).1 (i, s))
  have h3 := column_le ((pl m).2.2.2 true) s
  have h4 := column_le ((pl m).2.2.2 false) s
  linarith

theorem shared_two (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N))
    (hf : ∀ m, (pl m).2.1 = true) : shared pl ≤ 2 := by
  have h1 : shared pl = ∑ k : Fin N × (Fin 6 × Bool),
      score ((pl (Sum.inr (Sum.inr none))).2.2.2
        ((pl (Sum.inr (Sum.inr none))).1 (k.1, Sum.inr k.2))) (k.1, Sum.inr k.2) := by
    unfold shared
    exact Finset.sum_congr rfl (fun k _ => got_forced pl hf _ _)
  have h2 : (∑ k : Fin N × (Fin 6 × Bool),
      score ((pl (Sum.inr (Sum.inr none))).2.2.2
        ((pl (Sum.inr (Sum.inr none))).1 (k.1, Sum.inr k.2))) (k.1, Sum.inr k.2)) ≤
      (∑ k : Fin N × (Fin 6 × Bool),
        score ((pl (Sum.inr (Sum.inr none))).2.2.2 true) (k.1, Sum.inr k.2)) +
      ∑ k : Fin N × (Fin 6 × Bool),
        score ((pl (Sum.inr (Sum.inr none))).2.2.2 false) (k.1, Sum.inr k.2) :=
    route_sum (fun (u : BAct N) (k : Fin N × (Fin 6 × Bool)) => score u (k.1, Sum.inr k.2))
      (fun u k => score_nonneg u (k.1, Sum.inr k.2)) (pl (Sum.inr (Sum.inr none))).2.2.2
      (fun k => (pl (Sum.inr (Sum.inr none))).1 (k.1, Sum.inr k.2))
  have h3 := ends_le ((pl (Sum.inr (Sum.inr none))).2.2.2 true)
  have h4 := ends_le ((pl (Sum.inr (Sum.inr none))).2.2.2 false)
  linarith

theorem named_le (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N)) :
    named pl ≤ 12 * (N : ℝ) := by
  have h : named pl ≤ ∑ _k : Fin N × (Fin 6 × Bool), (1 : ℝ) := by
    unfold named
    exact Finset.sum_le_sum (fun k _ => score_le_one _ _)
  have e : ∑ _k : Fin N × (Fin 6 × Bool), (1 : ℝ) = 12 * (N : ℝ) * 1 :=
    grid_const QuestionCommitment.constB 1
  linarith

/-- Weighted success of every compulsory plan, uniformly in the number of blocks. -/
theorem forced_plan (w : Weights) (pl : FiniteCommitment.Plan (BSt N) (BAct N) (BObs N))
    (hf : ∀ m, (pl m).2.1 = true) :
    sumA w pl + 2 * sumB w pl ≤ w.p * ((N : ℝ) * 12) + (1 - w.p) * 24 +
      2 * (w.h * (12 * (N : ℝ))) + 2 * ((1 - w.p - w.h) * 2) := by
  have hp := w.p_nonneg
  have hh := w.h_nonneg
  have ht := w.total_le
  have b1 : (∑ i : Fin N, (blankA pl i + 2 * blankB pl i)) ≤ (N : ℝ) * 12 :=
    row_sum (fun i => blankA pl i + 2 * blankB pl i) 12 (fun i => (blank_row pl hf i).1)
  have e1 : ∑ i : Fin N, (blankA pl i + 2 * blankB pl i) =
      (∑ i : Fin N, blankA pl i) + 2 * ∑ i : Fin N, blankB pl i := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [e1] at b1
  have b2 : (∑ a : QuestionCommitment.DA, descr pl a) ≤
      ∑ _a : QuestionCommitment.DA, (2 : ℝ) :=
    Finset.sum_le_sum (fun a _ => column_two pl hf (Sum.inr (Sum.inl (dLoc a)))
      (Sum.inl (dLoc a)))
  have e2 : ∑ _a : QuestionCommitment.DA, (2 : ℝ) = 12 * 2 := QuestionCommitment.constDA 2
  have b2' : (∑ a : QuestionCommitment.DA, descr pl a) ≤ 24 := by linarith
  have b3 := named_le pl
  have b4 := shared_two pl hf
  have q1 : 0 ≤ 1 - w.p := by linarith
  have q2 : 0 ≤ 1 - w.p - w.h := by linarith
  have m1 := mul_le_mul_of_nonneg_left b1 hp
  have m2 := mul_le_mul_of_nonneg_left b2' q1
  have m3 := mul_le_mul_of_nonneg_left b3 hh
  have m4 := mul_le_mul_of_nonneg_left b4 q2
  rw [group_A, group_B]
  linarith

/-! From plans to lotteries -/

theorem mean_sum {S U M I K : Type} [Fintype I] [Fintype K]
    (P : FiniteCommitment.Policy S U M I) (f : K → FiniteCommitment.Plan S U M → ℝ) :
    P.mean (fun pl => ∑ k : K, f k pl) = ∑ k : K, P.mean (f k) := by
  simp only [FiniteCommitment.Policy.mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_two {S U M I : Type} [Fintype I] (P : FiniteCommitment.Policy S U M I)
    (f g : FiniteCommitment.Plan S U M → ℝ) (c : ℝ) :
    P.mean (fun pl => f pl + c * g pl) = P.mean f + c * P.mean g := by
  simp only [FiniteCommitment.Policy.mean, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by linarith)

theorem mean_on_le {S U M I : Type} [Fintype I] (P : FiniteCommitment.Policy S U M I)
    (C : FiniteCommitment.Plan S U M → Prop) (hP : P.On C)
    (g : FiniteCommitment.Plan S U M → ℝ) (B : ℝ) (h : ∀ p, C p → g p ≤ B) :
    P.mean g ≤ B := by
  have e : (∑ i : I, P.w i * g (P.plan i)) ≤ ∑ i : I, P.w i * B := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : 0 < P.w i
    · exact mul_le_mul_of_nonneg_left (h _ (hP i hi)) (P.nonneg i)
    · have hz : P.w i = 0 := le_antisymm (not_lt.mp hi) (P.nonneg i)
      simp [hz]
  have t : ∑ i : I, P.w i * B = B := by
    rw [← Finset.sum_mul, P.total, one_mul]
  exact le_of_le_of_eq e t

theorem mean_group {S U M I K : Type} [Fintype M] [Fintype I] [Fintype K]
    (hK : ∀ c : ℝ, ∑ _k : K, c = 12 * c) (P : FiniteCommitment.Policy S U M I)
    (E : FiniteCommitment.Experiment S U M) (g : Fin N × K → S) (v : ℝ)
    (hv : ∀ s, v ≤ P.value E s) :
    12 * (N : ℝ) * v ≤
      P.mean (fun pl => ∑ k : Fin N × K, FiniteCommitment.planValue E (g k) pl) := by
  have h1 : (∑ _k : Fin N × K, v) ≤ ∑ k : Fin N × K, P.value E (g k) :=
    Finset.sum_le_sum (fun k _ => hv (g k))
  have h2 : P.mean (fun pl => ∑ k : Fin N × K, FiniteCommitment.planValue E (g k) pl) =
      ∑ k : Fin N × K, P.value E (g k) :=
    mean_sum P (fun k => FiniteCommitment.planValue E (g k))
  have h3 : ∑ _k : Fin N × K, v = 12 * (N : ℝ) * v := grid_const hK v
  rw [h2]
  linarith

/-- Upper bound for every compulsory lottery, in both sampling models. -/
theorem forced_upper (w : Weights) (hN : (N : ℝ) * w.p = 1) (early : Prop) (v : ℝ)
    (h : FiniteCommitment.ValueAt (blockExp N w) (FiniteCommitment.Forced early) v) :
    3 * v ≤ w.p + 2 * w.p * (1 - w.p) + 2 * w.h + w.p * (1 - w.p - w.h) / 3 := by
  rcases h with ⟨X, fX, P, hP, hv⟩
  have hA : 12 * (N : ℝ) * v ≤ P.mean (sumA w) :=
    mean_group QuestionCommitment.constDA P (blockExp N w)
      (fun k => (k.1, Sum.inl (dLoc k.2))) v hv
  have hB : 12 * (N : ℝ) * v ≤ P.mean (sumB w) :=
    mean_group QuestionCommitment.constB P (blockExp N w) (fun k => (k.1, Sum.inr k.2)) v hv
  have e : P.mean (fun pl => sumA w pl + 2 * sumB w pl) =
      P.mean (sumA w) + 2 * P.mean (sumB w) := mean_two P (sumA w) (sumB w) 2
  have hm : P.mean (fun pl => sumA w pl + 2 * sumB w pl) ≤
      w.p * ((N : ℝ) * 12) + (1 - w.p) * 24 + 2 * (w.h * (12 * (N : ℝ))) +
        2 * ((1 - w.p - w.h) * 2) :=
    mean_on_le P (FiniteCommitment.Forced early) hP _ _
      (fun pl hpl => forced_plan w pl hpl.2)
  have tot : 36 * (N : ℝ) * v ≤
      w.p * ((N : ℝ) * 12) + (1 - w.p) * 24 + 2 * (w.h * (12 * (N : ℝ))) +
        2 * ((1 - w.p - w.h) * 2) := by linarith
  have m := mul_le_mul_of_nonneg_left tot w.p_nonneg
  have e1 : (N : ℝ) * w.p * v = v := by rw [hN, one_mul]
  have e2 : (N : ℝ) * w.p * w.p = w.p := by rw [hN, one_mul]
  have e3 : (N : ℝ) * w.p * w.h = w.h := by rw [hN, one_mul]
  linarith

/-! The attaining early lottery
    An index is a component flag, a pair and a block I. The base bit is complemented in
    block σ I, where σ is a permutation of the blocks without fixed points. -/

abbrev Idx (N : ℕ) := Bool × Fin 6 × Fin N

def base : Bool → Fin 6 → QuestionCommitment.St → Bool
  | true, _, Sum.inl a => a.1
  | true, _, Sum.inr n => n.2
  | false, j, s => QuestionCommitment.matched j s

theorem base_B : ∀ (b : Bool) (j : Fin 6) (n : Fin 6 × Bool), base b j (Sum.inr n) = n.2
  | true, _, _ => rfl
  | false, _, _ => rfl

def loc : Bool → Fin 6 → Bool → QuestionCommitment.Act
  | true, _, c => Sum.inl c
  | false, j, c => Sum.inr (j, c)

def askQ (σ : Equiv.Perm (Fin N)) (x : Idx N) (s : BSt N) : Bool :=
  QuestionCommitment.turn (decide (s.1 = σ x.2.2)) (base x.1 x.2.1 s.2)

def mixPlan (σ : Equiv.Perm (Fin N)) (x : Idx N) :
    BObs N → (BSt N → Bool) × Bool × BAct N × (Bool → BAct N)
  | Sum.inl i => (askQ σ x, true, (i, Sum.inl false),
      fun c => (i, loc x.1 x.2.1 (QuestionCommitment.turn (decide (i = σ x.2.2)) c)))
  | Sum.inr (Sum.inl a) => (askQ σ x, true, (x.2.2, Sum.inl false),
      fun c => (if c = base x.1 x.2.1 (Sum.inl a) then x.2.2 else σ x.2.2, Sum.inl a.1))
  | Sum.inr (Sum.inr none) => (askQ σ x, true, (x.2.2, Sum.inl false),
      fun c => (x.2.2, Sum.inr (x.2.1, c)))
  | Sum.inr (Sum.inr (some m)) => (askQ σ x, true, (m.1, Sum.inl false),
      fun _ => (m.1, Sum.inr m.2))

theorem mix_ask (σ : Equiv.Perm (Fin N)) (x : Idx N) :
    ∀ m : BObs N, (mixPlan σ x m).1 = askQ σ x
  | Sum.inl _ => rfl
  | Sum.inr (Sum.inl _) => rfl
  | Sum.inr (Sum.inr none) => rfl
  | Sum.inr (Sum.inr (some _)) => rfl

theorem mix_buy (σ : Equiv.Perm (Fin N)) (x : Idx N) :
    ∀ m : BObs N, (mixPlan σ x m).2.1 = true
  | Sum.inl _ => rfl
  | Sum.inr (Sum.inl _) => rfl
  | Sum.inr (Sum.inr none) => rfl
  | Sum.inr (Sum.inr (some _)) => rfl

theorem mix_forced (early : Prop) (σ : Equiv.Perm (Fin N)) (x : Idx N) :
    FiniteCommitment.Forced early (mixPlan σ x) := by
  unfold FiniteCommitment.Forced FiniteCommitment.Timing FiniteCommitment.SingleQuestion
  exact And.intro (fun _ => Exists.intro (askQ σ x) (mix_ask σ x)) (mix_buy σ x)

theorem blank_out (σ : Equiv.Perm (Fin N)) (x : Idx N) (i : Fin N)
    (s : QuestionCommitment.St) :
    FiniteCommitment.planOut (mixPlan σ x) (Sum.inl i) (i, s) =
      (i, loc x.1 x.2.1 (base x.1 x.2.1 s)) := by
  show ((i, loc x.1 x.2.1 (QuestionCommitment.turn (decide (i = σ x.2.2))
    (QuestionCommitment.turn (decide (i = σ x.2.2)) (base x.1 x.2.1 s)))) : BAct N) = _
  rw [QuestionCommitment.turn_turn]

theorem desc_out (σ : Equiv.Perm (Fin N)) (x : Idx N) (i : Fin N)
    (a : QuestionCommitment.Loc) :
    FiniteCommitment.planOut (mixPlan σ x) (Sum.inr (Sum.inl a)) (i, Sum.inl a) =
      (if QuestionCommitment.turn (decide (i = σ x.2.2)) (base x.1 x.2.1 (Sum.inl a)) =
        base x.1 x.2.1 (Sum.inl a) then x.2.2 else σ x.2.2, Sum.inl a.1) := rfl

theorem shared_out (σ : Equiv.Perm (Fin N)) (x : Idx N) (i : Fin N) (n : Fin 6 × Bool) :
    FiniteCommitment.planOut (mixPlan σ x) (Sum.inr (Sum.inr none)) (i, Sum.inr n) =
      (x.2.2, Sum.inr (x.2.1, QuestionCommitment.turn (decide (i = σ x.2.2)) n.2)) := by
  have h := base_B x.1 x.2.1 n
  show ((x.2.2, Sum.inr (x.2.1, QuestionCommitment.turn (decide (i = σ x.2.2))
    (base x.1 x.2.1 (Sum.inr n)))) : BAct N) = _
  rw [h]

theorem name_out (σ : Equiv.Perm (Fin N)) (x : Idx N) (i : Fin N) (n : Fin 6 × Bool) :
    FiniteCommitment.planOut (mixPlan σ x) (Sum.inr (Sum.inr (some (i, n))))
      (i, Sum.inr n) = (i, Sum.inr n) := rfl

/-- On a local description the lottery serves exactly the blocks I and J. -/
theorem pick_score (i I J : Fin N) (hIJ : ¬ I = J) (b0 : Bool) (a : QuestionCommitment.Loc) :
    score (if QuestionCommitment.turn (decide (i = J)) b0 = b0 then I else J, Sum.inl a.1)
      (i, Sum.inl a) = dl i J + dl i I := by
  have k1 : QuestionCommitment.hit (Sum.inl a.1) (Sum.inl a) = 1 := by
    simp [QuestionCommitment.hit, QuestionCommitment.acc]
  have k2 : score (i, Sum.inl a.1) (i, Sum.inl a) = 1 := by
    rw [score_in]
    exact real_one k1
  have q0 := dl_self i
  by_cases h : i = J
  · have d : decide (i = J) = true := decide_eq_true h
    have e : (if QuestionCommitment.turn (decide (i = J)) b0 = b0 then I else J) = J := by
      rw [d]
      cases b0
      · rfl
      · rfl
    have hI : ¬ I = i := fun hh => hIJ (hh.trans h)
    have q2 := dl_ne hI
    rw [e, ← h]
    linarith
  · have d : decide (i = J) = false := decide_eq_false h
    have e : (if QuestionCommitment.turn (decide (i = J)) b0 = b0 then I else J) = I := by
      rw [d]
      cases b0
      · rfl
      · rfl
    have hJ : ¬ J = i := fun hh => h hh.symm
    have q1 := dl_ne hJ
    rw [e]
    by_cases hi : I = i
    · rw [hi]
      linarith
    · have q2 := dl_ne hi
      have q3 := score_off I i (Sum.inl a.1) (Sum.inl a) hi
      linarith

theorem end_hit (j : Fin 6) (n : Fin 6 × Bool) :
    (QuestionCommitment.hit (Sum.inr (j, n.2)) (Sum.inr n) : ℝ) = dl n.1 j := by
  rcases n with ⟨k, c⟩
  show (QuestionCommitment.hit (Sum.inr (j, c)) (Sum.inr (k, c)) : ℝ) = dl k j
  by_cases h : j = k
  · have h1 : QuestionCommitment.hit (Sum.inr (j, c)) (Sum.inr (k, c)) = 1 := by
      rw [h]
      exact (QuestionCommitment.hit_end k c c).trans (by simp)
    rw [dl_eq h]
    exact real_one h1
  · have h0 := QuestionCommitment.hit_other j k c c h
    rw [dl_ne h]
    exact real_zero h0

theorem shared_score (i I J : Fin N) (hIJ : ¬ I = J) (j : Fin 6) (n : Fin 6 × Bool) :
    score (I, Sum.inr (j, QuestionCommitment.turn (decide (i = J)) n.2)) (i, Sum.inr n) =
      dl n.1 j * dl i I := by
  by_cases hi : I = i
  · have d : decide (i = J) = false := decide_eq_false (fun hh => hIJ (hi.trans hh))
    have t : QuestionCommitment.turn false n.2 = n.2 := rfl
    rw [d, t, hi, score_in, end_hit, dl_self i, mul_one]
  · rw [score_off I i _ _ hi, dl_ne hi, mul_zero]

noncomputable def gA (a : QuestionCommitment.Loc) : Bool → Fin 6 → ℝ
  | true, _ => 1
  | false, j => if j ∈ a.2.1.1 then (1 : ℝ) else 0

noncomputable def gB (n : Fin 6 × Bool) : Bool → Fin 6 → ℝ
  | true, _ => 0
  | false, j => dl n.1 j

theorem loc_A (a : QuestionCommitment.Loc) : ∀ (b : Bool) (j : Fin 6),
    (QuestionCommitment.hit (loc b j (base b j (Sum.inl a))) (Sum.inl a) : ℝ) = gA a b j
  | true, j => by
      have h : QuestionCommitment.hit (Sum.inl a.1) (Sum.inl a) = 1 := by
        simp [QuestionCommitment.hit, QuestionCommitment.acc]
      show (QuestionCommitment.hit (Sum.inl a.1) (Sum.inl a) : ℝ) = 1
      exact real_one h
  | false, j => by
      have h := QuestionCommitment.hit_matched j a
      show (QuestionCommitment.hit (Sum.inr (j, QuestionCommitment.matched j (Sum.inl a)))
        (Sum.inl a) : ℝ) = if j ∈ a.2.1.1 then (1 : ℝ) else 0
      rw [h]
      by_cases hj : j ∈ a.2.1.1
      · simp [hj]
      · simp [hj]

theorem loc_B (n : Fin 6 × Bool) : ∀ (b : Bool) (j : Fin 6),
    (QuestionCommitment.hit (loc b j (base b j (Sum.inr n))) (Sum.inr n) : ℝ) = gB n b j
  | true, j => by
      have h : QuestionCommitment.hit (Sum.inl n.2) (Sum.inr n) = 0 := by
        simp [QuestionCommitment.hit, QuestionCommitment.acc]
      show (QuestionCommitment.hit (Sum.inl n.2) (Sum.inr n) : ℝ) = 0
      exact real_zero h
  | false, j => end_hit j n

theorem mix_plan_A (w : Weights) (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, ¬ i = σ i) (x : Idx N)
    (i : Fin N) (a : QuestionCommitment.Loc) :
    FiniteCommitment.planValue (blockExp N w) (i, Sum.inl a) (mixPlan σ x) =
      w.p * gA a x.1 x.2.1 + (1 - w.p) * (dl i (σ x.2.2) + dl i x.2.2) := by
  have h1 : got (mixPlan σ x) (Sum.inl i) (i, Sum.inl a) = gA a x.1 x.2.1 := by
    unfold got
    rw [blank_out, score_in, loc_A]
  have h2 : got (mixPlan σ x) (Sum.inr (Sum.inl a)) (i, Sum.inl a) =
      dl i (σ x.2.2) + dl i x.2.2 := by
    unfold got
    rw [desc_out]
    exact pick_score i x.2.2 (σ x.2.2) (hσ x.2.2) (base x.1 x.2.1 (Sum.inl a)) a
  rw [plan_A, h1, h2]

theorem mix_plan_B (w : Weights) (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, ¬ i = σ i) (x : Idx N)
    (i : Fin N) (n : Fin 6 × Bool) :
    FiniteCommitment.planValue (blockExp N w) (i, Sum.inr n) (mixPlan σ x) =
      (w.p * gB n x.1 x.2.1 + w.h) + ((1 - w.p - w.h) * dl n.1 x.2.1) * dl i x.2.2 := by
  have h1 : got (mixPlan σ x) (Sum.inl i) (i, Sum.inr n) = gB n x.1 x.2.1 := by
    unfold got
    rw [blank_out, score_in, loc_B]
  have h2 : got (mixPlan σ x) (Sum.inr (Sum.inr (some (i, n)))) (i, Sum.inr n) = 1 := by
    have k : QuestionCommitment.hit (Sum.inr n) (Sum.inr n) = 1 := by
      simp [QuestionCommitment.hit, QuestionCommitment.acc]
    unfold got
    rw [name_out, score_in]
    exact real_one k
  have h3 : got (mixPlan σ x) (Sum.inr (Sum.inr none)) (i, Sum.inr n) =
      dl n.1 x.2.1 * dl i x.2.2 := by
    unfold got
    rw [shared_out]
    exact shared_score i x.2.2 (σ x.2.2) (hσ x.2.2) x.2.1 n
  rw [plan_B, h1, h2, h3]
  linarith

/-! Averages over the lottery -/

theorem inner_sum (q p c d S : ℝ) (g : Fin N → ℝ) (hN : (N : ℝ) * p = 1)
    (hS : ∑ I : Fin N, g I = S) :
    ∑ I : Fin N, (q * p) * (c + d * g I) = q * (c + p * d * S) := by
  have h1 : ∑ I : Fin N, (q * p) * (c + d * g I) =
      ∑ I : Fin N, (q * p * c * 1 + q * p * d * g I) :=
    Finset.sum_congr rfl (fun I _ => by linarith)
  have h2 : ∑ I : Fin N, (q * p * c * 1 + q * p * d * g I) =
      q * p * c * (∑ _I : Fin N, (1 : ℝ)) + q * p * d * ∑ I : Fin N, g I :=
    sum_two (q * p * c) (q * p * d) (fun _ : Fin N => (1 : ℝ)) g
  have h3 : ∑ _I : Fin N, (1 : ℝ) = (N : ℝ) := (const_fin 1).trans (mul_one _)
  have h4 : (N : ℝ) * p * (q * c) = q * c := by rw [hN, one_mul]
  rw [h1, h2, h3, hS]
  linarith

theorem lottery_sum (β p : ℝ) (hN : (N : ℝ) * p = 1) (c d : Bool → Fin 6 → ℝ)
    (g : Fin N → ℝ) (S : ℝ) (hS : ∑ I : Fin N, g I = S) :
    ∑ x : Idx N, (FiniteCommitment.coin β x.1 * (1 / 6) * p) *
        (c x.1 x.2.1 + d x.1 x.2.1 * g x.2.2) =
      ∑ b : Bool, ∑ j : Fin 6,
        FiniteCommitment.coin β b * (1 / 6) * (c b j + p * d b j * S) := by
  have e : ∀ b : Bool, ∑ y : Fin 6 × Fin N, (FiniteCommitment.coin β b * (1 / 6) * p) *
      (c b y.1 + d b y.1 * g y.2) =
        ∑ j : Fin 6, FiniteCommitment.coin β b * (1 / 6) * (c b j + p * d b j * S) := by
    intro b
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun j _ =>
      inner_sum (FiniteCommitment.coin β b * (1 / 6)) p (c b j) (d b j) S g hN hS)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun b _ => e b)

theorem six_sum (κ A1 A0 U : ℝ) (u f : Fin 6 → ℝ) (hU : ∑ j : Fin 6, u j = U)
    (hf : ∀ j, f j = A1 * u j + A0) :
    ∑ j : Fin 6, κ * (1 / 6) * f j = κ * (1 / 6) * (A1 * U + 6 * A0) := by
  subst hU
  simp only [Fin.sum_univ_six, hf]
  linarith

theorem mix_total (β p : ℝ) (hN : (N : ℝ) * p = 1) :
    ∑ x : Idx N, FiniteCommitment.coin β x.1 * (1 / 6) * p = 1 := by
  have z : ∑ _I : Fin N, (0 : ℝ) = 0 := Finset.sum_const_zero
  have h : ∑ x : Idx N, (FiniteCommitment.coin β x.1 * (1 / 6) * p) * ((1 : ℝ) + 0 * 0) =
      ∑ b : Bool, ∑ _j : Fin 6,
        FiniteCommitment.coin β b * (1 / 6) * ((1 : ℝ) + p * 0 * 0) :=
    lottery_sum β p hN (fun _ _ => 1) (fun _ _ => 0) (fun _ : Fin N => 0) 0 z
  have e : ∑ x : Idx N, FiniteCommitment.coin β x.1 * (1 / 6) * p =
      ∑ x : Idx N, (FiniteCommitment.coin β x.1 * (1 / 6) * p) * ((1 : ℝ) + 0 * 0) :=
    Finset.sum_congr rfl (fun x _ => by linarith)
  have c1 : FiniteCommitment.coin β true = β := rfl
  have c2 : FiniteCommitment.coin β false = 1 - β := rfl
  have f : ∑ b : Bool, ∑ _j : Fin 6,
      FiniteCommitment.coin β b * (1 / 6) * ((1 : ℝ) + p * 0 * 0) = 1 := by
    simp only [Fintype.sum_bool, Fin.sum_univ_six, c1, c2]
    linarith
  exact e.trans (h.trans f)

/-- Early compulsory lottery with mass β on the y component. -/
noncomputable def mixLottery (β : ℝ) (w : Weights) (σ : Equiv.Perm (Fin N)) (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hN : (N : ℝ) * w.p = 1) :
    FiniteCommitment.Policy (BSt N) (BAct N) (BObs N) (Idx N) :=
  FiniteCommitment.Policy.mk (fun x => FiniteCommitment.coin β x.1 * (1 / 6) * w.p)
    (fun x => mul_nonneg (mul_nonneg (FiniteCommitment.coin_nonneg β h0 h1 x.1)
      (by norm_num)) w.p_nonneg)
    (mix_total β w.p hN) (mixPlan σ)

theorem gA_true (a : QuestionCommitment.Loc) : ∑ j : Fin 6, gA a true j = 6 := by
  have h1 : ∑ j : Fin 6, gA a true j = ∑ _j : Fin 6, (1 : ℝ) :=
    Finset.sum_congr rfl (fun _ _ => rfl)
  exact h1.trans (by norm_num [Fin.sum_univ_six])

theorem gA_false (a : QuestionCommitment.Loc) : ∑ j : Fin 6, gA a false j = 4 := by
  have h := QuestionCommitment.degree_A a
  rw [Fintype.sum_prod_type] at h
  have e : ∀ j : Fin 6, gA a false j =
      ∑ c : Bool, (QuestionCommitment.hit (Sum.inr (j, c)) (Sum.inl a) : ℝ) := by
    intro j
    rw [Fintype.sum_bool]
    exact (QuestionCommitment.flip_hit_real j a false).symm
  exact (Finset.sum_congr rfl (fun j _ => e j)).trans h

theorem block_pair (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    ∑ I : Fin N, (dl i (σ I) + dl i I) = 2 := by
  have h1 : ∑ I : Fin N, dl i (σ I) = 1 := (Equiv.sum_comp σ (dl i)).trans (dl_sum i)
  have h2 : ∑ I : Fin N, dl i I = 1 := dl_sum i
  have h3 : ∑ I : Fin N, (dl i (σ I) + dl i I) =
      (∑ I : Fin N, dl i (σ I)) + ∑ I : Fin N, dl i I := Finset.sum_add_distrib
  linarith

theorem mix_value_A (β : ℝ) (w : Weights) (σ : Equiv.Perm (Fin N)) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hN : (N : ℝ) * w.p = 1) (hσ : ∀ i, ¬ i = σ i) (i : Fin N)
    (a : QuestionCommitment.Loc) :
    (mixLottery β w σ h0 h1 hN).value (blockExp N w) (i, Sum.inl a) =
      w.p * (2 / 3 + β / 3) + (1 - w.p) * (2 * w.p) := by
  have s1 : (mixLottery β w σ h0 h1 hN).value (blockExp N w) (i, Sum.inl a) =
      ∑ x : Idx N, (FiniteCommitment.coin β x.1 * (1 / 6) * w.p) *
        (w.p * gA a x.1 x.2.1 + (1 - w.p) * (dl i (σ x.2.2) + dl i x.2.2)) := by
    show ∑ x : Idx N, (FiniteCommitment.coin β x.1 * (1 / 6) * w.p) *
      FiniteCommitment.planValue (blockExp N w) (i, Sum.inl a) (mixPlan σ x) = _
    exact Finset.sum_congr rfl (fun x _ => by rw [mix_plan_A w σ hσ x i a])
  have s2 : ∑ x : Idx N, (FiniteCommitment.coin β x.1 * (1 / 6) * w.p) *
      (w.p * gA a x.1 x.2.1 + (1 - w.p) * (dl i (σ x.2.2) + dl i x.2.2)) =
      ∑ b : Bool, ∑ j : Fin 6, FiniteCommitment.coin β b * (1 / 6) *
        (w.p * gA a b j + w.p * (1 - w.p) * 2) :=
    lottery_sum β w.p hN (fun b j => w.p * gA a b j) (fun _ _ => 1 - w.p)
      (fun I => dl i (σ I) + dl i I) 2 (block_pair σ i)
  have t1 : ∑ j : Fin 6, FiniteCommitment.coin β true * (1 / 6) *
      (w.p * gA a true j + w.p * (1 - w.p) * 2) =
      FiniteCommitment.coin β true * (1 / 6) * (w.p * 6 + 6 * (w.p * (1 - w.p) * 2)) :=
    six_sum _ w.p (w.p * (1 - w.p) * 2) 6 (gA a true)
      (fun j => w.p * gA a true j + w.p * (1 - w.p) * 2) (gA_true a) (fun _ => rfl)
  have t2 : ∑ j : Fin 6, FiniteCommitment.coin β false * (1 / 6) *
      (w.p * gA a false j + w.p * (1 - w.p) * 2) =
      FiniteCommitment.coin β false * (1 / 6) * (w.p * 4 + 6 * (w.p * (1 - w.p) * 2)) :=
    six_sum _ w.p (w.p * (1 - w.p) * 2) 4 (gA a false)
      (fun j => w.p * gA a false j + w.p * (1 - w.p) * 2) (gA_false a) (fun _ => rfl)
  have c1 : FiniteCommitment.coin β true = β := rfl
  have c2 : FiniteCommitment.coin β false = 1 - β := rfl
  rw [s1, s2, Fintype.sum_bool, t1, t2, c1, c2]
  linarith

theorem mix_value_B (β : ℝ) (w : Weights) (σ : Equiv.Perm (Fin N)) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hN : (N : ℝ) * w.p = 1) (hσ : ∀ i, ¬ i = σ i) (i : Fin N) (n : Fin 6 × Bool) :
    (mixLottery β w σ h0 h1 hN).value (blockExp N w) (i, Sum.inr n) =
      w.p * (1 - β) / 6 + w.h + (1 - w.p - w.h) * w.p / 6 := by
  have s1 : (mixLottery β w σ h0 h1 hN).value (blockExp N w) (i, Sum.inr n) =
      ∑ x : Idx N, (FiniteCommitment.coin β x.1 * (1 / 6) * w.p) *
        ((w.p * gB n x.1 x.2.1 + w.h) +
          ((1 - w.p - w.h) * dl n.1 x.2.1) * dl i x.2.2) := by
    show ∑ x : Idx N, (FiniteCommitment.coin β x.1 * (1 / 6) * w.p) *
      FiniteCommitment.planValue (blockExp N w) (i, Sum.inr n) (mixPlan σ x) = _
    exact Finset.sum_congr rfl (fun x _ => by rw [mix_plan_B w σ hσ x i n])
  have s2 : ∑ x : Idx N, (FiniteCommitment.coin β x.1 * (1 / 6) * w.p) *
      ((w.p * gB n x.1 x.2.1 + w.h) + ((1 - w.p - w.h) * dl n.1 x.2.1) * dl i x.2.2) =
      ∑ b : Bool, ∑ j : Fin 6, FiniteCommitment.coin β b * (1 / 6) *
        ((w.p * gB n b j + w.h) + w.p * ((1 - w.p - w.h) * dl n.1 j) * 1) :=
    lottery_sum β w.p hN (fun b j => w.p * gB n b j + w.h)
      (fun _ j => (1 - w.p - w.h) * dl n.1 j) (dl i) 1 (dl_sum i)
  have t1 : ∑ j : Fin 6, FiniteCommitment.coin β true * (1 / 6) *
      ((w.p * gB n true j + w.h) + w.p * ((1 - w.p - w.h) * dl n.1 j) * 1) =
      FiniteCommitment.coin β true * (1 / 6) * (w.p * (1 - w.p - w.h) * 1 + 6 * w.h) :=
    six_sum _ (w.p * (1 - w.p - w.h)) w.h 1 (dl n.1)
      (fun j => (w.p * gB n true j + w.h) + w.p * ((1 - w.p - w.h) * dl n.1 j) * 1)
      (dl_sum n.1) (fun j => by
        have g0 : gB n true j = 0 := rfl
        show (w.p * gB n true j + w.h) + w.p * ((1 - w.p - w.h) * dl n.1 j) * 1 =
          w.p * (1 - w.p - w.h) * dl n.1 j + w.h
        rw [g0]
        linarith)
  have t2 : ∑ j : Fin 6, FiniteCommitment.coin β false * (1 / 6) *
      ((w.p * gB n false j + w.h) + w.p * ((1 - w.p - w.h) * dl n.1 j) * 1) =
      FiniteCommitment.coin β false * (1 / 6) *
        ((w.p + w.p * (1 - w.p - w.h)) * 1 + 6 * w.h) :=
    six_sum _ (w.p + w.p * (1 - w.p - w.h)) w.h 1 (dl n.1)
      (fun j => (w.p * gB n false j + w.h) + w.p * ((1 - w.p - w.h) * dl n.1 j) * 1)
      (dl_sum n.1) (fun j => by
        have g0 : gB n false j = dl n.1 j := rfl
        show (w.p * gB n false j + w.h) + w.p * ((1 - w.p - w.h) * dl n.1 j) * 1 =
          (w.p + w.p * (1 - w.p - w.h)) * dl n.1 j + w.h
        rw [g0]
        linarith)
  have c1 : FiniteCommitment.coin β true = β := rfl
  have c2 : FiniteCommitment.coin β false = 1 - β := rfl
  rw [s1, s2, Fintype.sum_bool, t1, t2, c1, c2]
  linarith

/-! The compulsory optimum -/

theorem shift_exists (hN : 2 ≤ N) : ∃ σ : Equiv.Perm (Fin N), ∀ i, ¬ i = σ i := by
  have hex : ∃ n : ℕ, N = n + 2 := Exists.intro (N - 2) (by omega)
  rcases hex with ⟨n, hn⟩
  subst hn
  have h : ∀ i : Fin (n + 2), ¬ i = (Equiv.addRight (1 : Fin (n + 2))) i := by
    intro i hi
    have h2 : i = i + 1 := hi
    exact Fin.zero_ne_one (add_left_cancel ((add_zero i).trans h2))
  exact Exists.intro (Equiv.addRight (1 : Fin (n + 2))) h

/-- Optimal compulsory value at y mass β. -/
noncomputable def optV (p β : ℝ) : ℝ := 2 * p / 3 + 2 * p * (1 - p) + p * β / 3

theorem mix_value_ge (β : ℝ) (w : Weights) (σ : Equiv.Perm (Fin N)) (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hN : (N : ℝ) * w.p = 1) (hσ : ∀ i, ¬ i = σ i)
    (hr : w.h * (6 - w.p) = w.p * (14 - 11 * w.p + 3 * β)) :
    ∀ s : BSt N, optV w.p β ≤ (mixLottery β w σ h0 h1 hN).value (blockExp N w) s
  | (i, Sum.inl a) => by
      rw [mix_value_A β w σ h0 h1 hN hσ i a]
      unfold optV
      linarith
  | (i, Sum.inr n) => by
      rw [mix_value_B β w σ h0 h1 hN hσ i n]
      unfold optV
      linarith

/-- Greatest compulsory value for every number of blocks, attained by one early lottery and
    optimal among adaptive lotteries. -/
theorem block_forced (w : Weights) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (hN2 : 2 ≤ N)
    (hN : (N : ℝ) * w.p = 1) (hr : w.h * (6 - w.p) = w.p * (14 - 11 * w.p + 3 * β))
    (early : Prop) :
    FiniteCommitment.ValueAt (blockExp N w) (FiniteCommitment.Forced early) (optV w.p β) ∧
      ∀ v, FiniteCommitment.ValueAt (blockExp N w) (FiniteCommitment.Forced early) v →
        v ≤ optV w.p β := by
  constructor
  · rcases shift_exists hN2 with ⟨σ, hσ⟩
    unfold FiniteCommitment.ValueAt
    exact ⟨Idx N, inferInstance, mixLottery β w σ h0 h1 hN,
      fun x _ => mix_forced early σ x, mix_value_ge β w σ h0 h1 hN hσ hr⟩
  · intro v hv
    have h := forced_upper w hN early v hv
    unfold optV
    linarith

/-! The two laws of the paper -/

noncomputable def rate (p β : ℝ) : ℝ := p * (14 - 11 * p + 3 * β) / (6 - p)

noncomputable def hStar (p : ℝ) : ℝ := p * (14 - 11 * p) / (6 - p)

noncomputable def hZero (p : ℝ) : ℝ := p * (15 - 12 * p) / (6 - p)

theorem rate_mul (p β : ℝ) (hp : p ≤ 1 / 6) :
    rate p β * (6 - p) = p * (14 - 11 * p + 3 * β) := by
  have h6 : 0 < 6 - p := by linarith
  unfold rate
  exact ratio_mul (p * (14 - 11 * p + 3 * β)) (6 - p) h6

theorem rate_nonneg (p β : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 6) (h0 : 0 ≤ β) :
    0 ≤ rate p β := by
  unfold rate
  exact div_nonneg (mul_nonneg hp0 (by linarith)) (by linarith)

theorem rate_total (p β : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 6) (h1 : β ≤ 1) :
    p + rate p β ≤ 1 := by
  apply not_lt.mp
  intro hc1
  have hc2 : 0 < p + rate p β - 1 := by linarith
  have h6 : 0 < 6 - p := by linarith
  have m1 := mul_pos hc2 h6
  have m2 := mul_nonneg hp0 hp0
  have m3 := mul_le_mul_of_nonneg_left h1 hp0
  have m4 := rate_mul p β hp
  linarith

noncomputable def famW (p β : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 6) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    Weights :=
  Weights.mk p (rate p β) hp0 (rate_nonneg p β hp0 hp h0) (rate_total p β hp0 hp h1)

theorem block_rate (hN : 6 ≤ N) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (early : Prop) :
    ∃ w : Weights, w.p = 1 / (N : ℝ) ∧ w.h = rate (1 / (N : ℝ)) β ∧
      FiniteCommitment.ValueAt (blockExp N w) (FiniteCommitment.Forced early)
        (optV (1 / (N : ℝ)) β) ∧
      ∀ v, FiniteCommitment.ValueAt (blockExp N w) (FiniteCommitment.Forced early) v →
        v ≤ optV (1 / (N : ℝ)) β := by
  have hNr : (6 : ℝ) ≤ (N : ℝ) := real_six hN
  have hpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hp0 : 0 ≤ 1 / (N : ℝ) := le_of_lt (one_div_pos.mpr hpos)
  have hp1 : 1 / (N : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hNr
  have hNp : (N : ℝ) * (1 / (N : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hpos)
  have hN2 : 2 ≤ N := by omega
  have hb := block_forced (N := N) (famW (1 / (N : ℝ)) β hp0 hp1 h0 h1) β h0 h1 hN2 hNp
    (rate_mul (1 / (N : ℝ)) β hp1) early
  exact Exists.intro (famW (1 / (N : ℝ)) β hp0 hp1 h0 h1)
    (And.intro rfl (And.intro rfl hb))

theorem rate_star (p : ℝ) : rate p 0 = hStar p := by
  have h : 14 - 11 * p + 3 * 0 = 14 - 11 * p := by linarith
  unfold rate hStar
  rw [h]

theorem rate_zero (p : ℝ) : rate p ((1 - p) / 3) = hZero p := by
  have h : 14 - 11 * p + 3 * ((1 - p) / 3) = 15 - 12 * p := by linarith
  unfold rate hZero
  rw [h]

theorem optV_star (p : ℝ) : optV p 0 = 2 * p / 3 + 2 * p * (1 - p) := by
  unfold optV
  linarith

theorem optV_zero (p : ℝ) :
    optV p ((1 - p) / 3) = 2 * p / 3 + 2 * p * (1 - p) + p * (1 - p) / 9 := by
  unfold optV
  linarith

/-- Repaired law h*. The compulsory optimum is 2p/3 + 2p(1 - p) for every N ≥ 6. -/
theorem block_star (hN : 6 ≤ N) (early : Prop) :
    ∃ w : Weights, w.p = 1 / (N : ℝ) ∧ w.h = hStar (1 / (N : ℝ)) ∧
      FiniteCommitment.ValueAt (blockExp N w) (FiniteCommitment.Forced early)
        (2 * (1 / (N : ℝ)) / 3 + 2 * (1 / (N : ℝ)) * (1 - 1 / (N : ℝ))) ∧
      ∀ v, FiniteCommitment.ValueAt (blockExp N w) (FiniteCommitment.Forced early) v →
        v ≤ 2 * (1 / (N : ℝ)) / 3 + 2 * (1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) := by
  have h := block_rate hN 0 (le_refl 0) zero_le_one early
  rw [rate_star, optV_star] at h
  exact h

/-- Printed law h₀. The compulsory optimum exceeds 2p/3 + 2p(1 - p) by p(1 - p)/9. -/
theorem block_zero (hN : 6 ≤ N) (early : Prop) :
    ∃ w : Weights, w.p = 1 / (N : ℝ) ∧ w.h = hZero (1 / (N : ℝ)) ∧
      FiniteCommitment.ValueAt (blockExp N w) (FiniteCommitment.Forced early)
        (2 * (1 / (N : ℝ)) / 3 + 2 * (1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) +
          1 / (N : ℝ) * (1 - 1 / (N : ℝ)) / 9) ∧
      ∀ v, FiniteCommitment.ValueAt (blockExp N w) (FiniteCommitment.Forced early) v →
        v ≤ 2 * (1 / (N : ℝ)) / 3 + 2 * (1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) +
          1 / (N : ℝ) * (1 - 1 / (N : ℝ)) / 9 := by
  have hNr : (6 : ℝ) ≤ (N : ℝ) := real_six hN
  have hpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hp0 : 0 < 1 / (N : ℝ) := one_div_pos.mpr hpos
  have hp1 : 1 / (N : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hNr
  have b0 : 0 ≤ (1 - 1 / (N : ℝ)) / 3 := by linarith
  have b1 : (1 - 1 / (N : ℝ)) / 3 ≤ 1 := by linarith
  have h := block_rate hN ((1 - 1 / (N : ℝ)) / 3) b0 b1 early
  rw [rate_zero, optV_zero] at h
  exact h

/-- Evaluations at six blocks. -/
theorem six_blocks : hStar (1 / 6) = 73 / 210 ∧ hZero (1 / 6) = 13 / 35 ∧
    optV (1 / 6) 0 = 7 / 18 ∧ optV (1 / 6) ((1 - 1 / 6) / 3) = 131 / 324 := by
  unfold hStar hZero optV
  norm_num

end BlockCommitment
