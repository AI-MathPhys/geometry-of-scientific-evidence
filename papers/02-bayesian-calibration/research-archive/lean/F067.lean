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

/-! Binary advice with one freely designed noiseless question.

The module states the model with one representative per complementary class of
questions and proves, for every finite admissible instance,
  * x is at least 2t/3 and at least 2t-1,
  * y is strictly larger than 2t(2-t)/(3-t), hence y > 3/5 at t = 1/2,
  * for every nonnegative slack the refitted thinning rate lies in [1/2, 3/4).
No indexed external theorem is used. -/

namespace BinaryAdvice

/-- Rule for a true condition, stated locally because the library name is deprecated. -/
theorem if_pos {c : Prop} {h : Decidable c} (hc : c) {S : Type} {t e : S} :
    (if c then t else e) = t := by
  simp [hc]

/-- Rule for a false condition, stated locally because the library name is deprecated. -/
theorem if_neg {c : Prop} {h : Decidable c} (hc : Not c) {S : Type} {t e : S} :
    (if c then t else e) = e := by
  simp [hc]

/-- Probability vectors on a finite type. -/
def Simplex {S : Type} [Fintype S] (u : S → ℝ) : Prop :=
  (∀ s, 0 ≤ u s) ∧ (∑ s, u s) = 1

/-- The mass u(D). -/
noncomputable def hit {A : Type} (u : A → ℝ) (D : Finset A) : ℝ :=
  ∑ a ∈ D, u a

/-- Exactly one member of every complementary pair of questions belongs to F. -/
def Represents {Ω : Type} (F : Finset (Ω → Bool)) : Prop :=
  ∀ f : Ω → Bool, f ∈ F ↔ Not ((fun ω => not (f ω)) ∈ F)

/-- A paid decoder gives an action law for each question in F and each answer. -/
def Decoder {Ω A : Type} [Fintype A] (F : Finset (Ω → Bool))
    (v : (Ω → Bool) → Bool → A → ℝ) : Prop :=
  ∀ f ∈ F, ∀ b, Simplex (v f b)

/-- A full question lottery on F. Values outside F are never used. -/
def Lottery {Ω : Type} (F : Finset (Ω → Bool)) (l : (Ω → Bool) → ℝ) : Prop :=
  (∀ f ∈ F, 0 ≤ l f) ∧ (∑ f ∈ F, l f) = 1

/-- Unnormalized paid success. -/
noncomputable def paid {Ω A : Type} (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (p : (Ω → Bool) → ℝ) (v : (Ω → Bool) → Bool → A → ℝ) (ω : Ω) : ℝ :=
  ∑ f ∈ F, p f * hit (v f (f ω)) (C ω)

/-- The success functional H of the source. -/
noncomputable def joint {Ω A : Type} (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (p : (Ω → Bool) → ℝ) (u : A → ℝ) (v : (Ω → Bool) → Bool → A → ℝ) (ω : Ω) : ℝ :=
  (1 - ∑ f ∈ F, p f) * hit u (C ω) + paid F C p v ω

/-- Guarantees available without purchase. Its greatest element is x. -/
def FreeSet {Ω A : Type} [Fintype A] (C : Ω → Finset A) : Set ℝ :=
  setOf (fun s : ℝ => ∃ u : A → ℝ, Simplex u ∧ ∀ ω, s ≤ hit u (C ω))

/-- Guarantees available with certain purchase. Its greatest element is y. -/
def PaidSet {Ω A : Type} [Fintype A] (F : Finset (Ω → Bool)) (C : Ω → Finset A) : Set ℝ :=
  setOf (fun s : ℝ => ∃ (l : (Ω → Bool) → ℝ) (v : (Ω → Bool) → Bool → A → ℝ),
    Lottery F l ∧ Decoder F v ∧ ∀ ω, s ≤ paid F C l v ω)

/-- Purchase rates of jointly designed policies. Its least element is q_J. -/
def JointSet {Ω A : Type} [Fintype A] (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (t : ℝ) : Set ℝ :=
  setOf (fun q : ℝ => ∃ (p : (Ω → Bool) → ℝ) (u : A → ℝ) (v : (Ω → Bool) → Bool → A → ℝ),
    (∀ f ∈ F, 0 ≤ p f) ∧ ((∑ f ∈ F, p f) ≤ 1) ∧ Simplex u ∧ Decoder F v ∧
    (∀ ω, t ≤ joint F C p u v ω) ∧ q = ∑ f ∈ F, p f)

/-- Eligibility at slack η through a separate witnessing decoder. -/
def Eligible {Ω A : Type} [Fintype A] (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (y η : ℝ) (l : (Ω → Bool) → ℝ) : Prop :=
  Lottery F l ∧ ∃ w : (Ω → Bool) → Bool → A → ℝ,
    Decoder F w ∧ ∀ ω, y - η ≤ paid F C l w ω

/-- Purchase rates after questionwise thinning and unrestricted refitting.
    Its least element is q_R. -/
def ThinnedSet {Ω A : Type} [Fintype A] (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (t y η : ℝ) : Set ℝ :=
  setOf (fun q : ℝ => ∃ (l p : (Ω → Bool) → ℝ) (u : A → ℝ) (v : (Ω → Bool) → Bool → A → ℝ),
    Eligible F C y η l ∧ (∀ f ∈ F, 0 ≤ p f ∧ p f ≤ l f) ∧ Simplex u ∧ Decoder F v ∧
    (∀ ω, t ≤ joint F C p u v ω) ∧ q = ∑ f ∈ F, p f)

/-- Admissible finite instances, with x and y the attained extrema. -/
structure Admissible {Ω A : Type} [Fintype Ω] [Fintype A] (F : Finset (Ω → Bool))
    (C : Ω → Finset A) (t x y : ℝ) : Prop where
  states : Nonempty Ω
  questions : Represents F
  acceptable : ∀ ω, (C ω).Nonempty
  target_nonneg : 0 ≤ t
  target_le_one : t ≤ 1
  free : IsGreatest (FreeSet C) x
  full : IsGreatest (PaidSet F C) y
  below : x < t
  above : t ≤ y
  rate : IsLeast (JointSet F C t) (1 / 2)

/-! Elementary facts about finite laws. -/

theorem hit_eq {A : Type} [Fintype A] [DecidableEq A] (u : A → ℝ) (D : Finset A) :
    hit u D = ∑ a, if a ∈ D then u a else 0 := by
  have h : (Finset.univ.filter (fun a => a ∈ D)) = D := by
    refine Finset.ext ?_
    intro a
    simp
  unfold hit
  have e : (∑ a ∈ Finset.univ.filter (fun a => a ∈ D), u a) =
      (∑ a, if a ∈ D then u a else 0) := Finset.sum_filter _ _
  rw [h] at e
  exact e

theorem hit_nonneg {A : Type} [Fintype A] {u : A → ℝ} (hu : Simplex u) (D : Finset A) :
    0 ≤ hit u D := by
  unfold hit
  exact Finset.sum_nonneg (fun a _ => hu.1 a)

theorem hit_le_one {A : Type} [Fintype A] {u : A → ℝ} (hu : Simplex u) (D : Finset A) :
    hit u D ≤ 1 := by
  unfold hit
  have h : (∑ a ∈ D, u a) ≤ ∑ a, u a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) (fun a _ _ => hu.1 a)
  exact le_trans h (le_of_eq hu.2)

theorem hit_mix {A : Type} (c d : ℝ) (u w : A → ℝ) (D : Finset A) :
    hit (fun a => c * u a + d * w a) D = c * hit u D + d * hit w D := by
  unfold hit
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Point mass at a. -/
noncomputable def point {A : Type} [DecidableEq A] (a j : A) : ℝ :=
  if j = a then 1 else 0

theorem point_same {A : Type} [DecidableEq A] (a : A) : point a a = 1 := by
  simp [point]

theorem point_ne {A : Type} [DecidableEq A] {a j : A} (h : Not (j = a)) : point a j = 0 := by
  simp [point, h]

theorem hit_point {A : Type} [DecidableEq A] {a : A} {D : Finset A} (h : a ∈ D) :
    hit (point a) D = 1 := by
  have e : (∑ j ∈ D, point a j) = point a a :=
    Finset.sum_eq_single a (fun j _ hj => point_ne hj) (fun hn => absurd h hn)
  unfold hit
  rw [e, point_same]

theorem point_simplex {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    Simplex (point a) := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = a
    · rw [h, point_same]
      exact zero_le_one
    · exact le_of_eq (point_ne h).symm
  · exact hit_point (Finset.mem_univ a)

/-! Unnormalized full plans. They add linearly, so questions that coincide up to
complement are merged automatically. -/

/-- A plan of total question mass m whose score dominates φ in every state. -/
def Plan {Ω A : Type} [Fintype A] (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (m : ℝ) (φ : Ω → ℝ) : Prop :=
  ∃ (l : (Ω → Bool) → ℝ) (V : (Ω → Bool) → Bool → A → ℝ),
    (∀ f ∈ F, ∀ b a, 0 ≤ V f b a) ∧ (∀ f ∈ F, ∀ b, (∑ a, V f b a) = l f) ∧
    ((∑ f ∈ F, l f) = m) ∧ ∀ ω, φ ω ≤ ∑ f ∈ F, hit (V f (f ω)) (C ω)

theorem plan_mono {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A}
    {m : ℝ} {φ ψ : Ω → ℝ} (h : Plan F C m φ) (hψ : ∀ ω, ψ ω ≤ φ ω) : Plan F C m ψ := by
  obtain ⟨l, V, hV, hl, hm, hφ⟩ := h
  exact ⟨l, V, hV, hl, hm, fun ω => le_trans (hψ ω) (hφ ω)⟩

theorem plan_zero {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A} :
    Plan F C 0 (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ _ _ => 0, ?_, ?_, ?_, ?_⟩
  · intro f _ b a
    exact le_rfl
  · intro f _ b
    simp
  · simp
  · intro ω
    simp [hit]

theorem plan_add {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A}
    {m n : ℝ} {φ ψ : Ω → ℝ} (h : Plan F C m φ) (k : Plan F C n ψ) :
    Plan F C (m + n) (fun ω => φ ω + ψ ω) := by
  obtain ⟨l, V, hV, hl, hm, hφ⟩ := h
  obtain ⟨l', V', hV', hl', hm', hψ⟩ := k
  refine ⟨fun f => l f + l' f, fun f b a => V f b a + V' f b a, ?_, ?_, ?_, ?_⟩
  · intro f hf b a
    exact add_nonneg (hV f hf b a) (hV' f hf b a)
  · intro f hf b
    show (∑ a, (V f b a + V' f b a)) = l f + l' f
    rw [Finset.sum_add_distrib, hl f hf b, hl' f hf b]
  · show (∑ f ∈ F, (l f + l' f)) = m + n
    rw [Finset.sum_add_distrib, hm, hm']
  · intro ω
    have e : (∑ f ∈ F, hit (fun a => V f (f ω) a + V' f (f ω) a) (C ω)) =
        (∑ f ∈ F, hit (V f (f ω)) (C ω)) + (∑ f ∈ F, hit (V' f (f ω)) (C ω)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      unfold hit
      rw [Finset.sum_add_distrib]
    show φ ω + ψ ω ≤ ∑ f ∈ F, hit (fun a => V f (f ω) a + V' f (f ω) a) (C ω)
    rw [e]
    exact add_le_add (hφ ω) (hψ ω)

theorem plan_smul {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A}
    {m k : ℝ} {φ : Ω → ℝ} (hk : 0 ≤ k) (h : Plan F C m φ) :
    Plan F C (k * m) (fun ω => k * φ ω) := by
  obtain ⟨l, V, hV, hl, hm, hφ⟩ := h
  refine ⟨fun f => k * l f, fun f b a => k * V f b a, ?_, ?_, ?_, ?_⟩
  · intro f hf b a
    exact mul_nonneg hk (hV f hf b a)
  · intro f hf b
    show (∑ a, k * V f b a) = k * l f
    rw [← Finset.mul_sum, hl f hf b]
  · show (∑ f ∈ F, k * l f) = k * m
    rw [← Finset.mul_sum, hm]
  · intro ω
    have e : (∑ f ∈ F, hit (fun a => k * V f (f ω) a) (C ω)) =
        k * ∑ f ∈ F, hit (V f (f ω)) (C ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      unfold hit
      rw [Finset.mul_sum]
    show k * φ ω ≤ ∑ f ∈ F, hit (fun a => k * V f (f ω) a) (C ω)
    rw [e]
    exact mul_le_mul_of_nonneg_left (hφ ω) hk

theorem plan_sum {Ω A ι : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A}
    (s : Finset ι) (m : ι → ℝ) (φ : ι → Ω → ℝ)
    (h : ∀ i ∈ s, Plan F C (m i) (φ i)) :
    Plan F C (∑ i ∈ s, m i) (fun ω => ∑ i ∈ s, φ i ω) := by
  have dec : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
  have key : ∀ z : Finset ι, (∀ i ∈ z, Plan F C (m i) (φ i)) →
      Plan F C (∑ i ∈ z, m i) (fun ω => ∑ i ∈ z, φ i ω) := by
    intro z
    refine Finset.induction_on z ?_ ?_
    · intro _
      simp only [Finset.sum_empty]
      exact plan_zero
    · intro i w hi ih hw
      have h1 : Plan F C (m i) (φ i) := hw i (Finset.mem_insert_self i w)
      have h2 : Plan F C (∑ j ∈ w, m j) (fun ω => ∑ j ∈ w, φ j ω) :=
        ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
      simp only [Finset.sum_insert hi]
      exact plan_add h1 h2
  exact key s h

/-- Any single question, in either orientation, is available through F. -/
theorem plan_single {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} (hF : Represents F)
    (C : Ω → Finset A) (g : Ω → Bool) (d : Bool → A → ℝ) (hd : ∀ b, Simplex (d b)) :
    Plan F C 1 (fun ω => hit (d (g ω)) (C ω)) := by
  have dec : DecidableEq (Ω → Bool) := fun a b => Classical.propDecidable (a = b)
  have core : ∀ (g' : Ω → Bool) (d' : Bool → A → ℝ), g' ∈ F → (∀ b, Simplex (d' b)) →
      Plan F C 1 (fun ω => hit (d' (g' ω)) (C ω)) := by
    intro g' d' hg' hd'
    refine ⟨fun f => if f = g' then 1 else 0,
      fun f b a => if f = g' then d' b a else 0, ?_, ?_, ?_, ?_⟩
    · intro f _ b a
      show 0 ≤ (if f = g' then d' b a else 0)
      by_cases hfg : f = g'
      · exact le_trans ((hd' b).1 a) (le_of_eq (if_pos hfg).symm)
      · exact le_of_eq (if_neg hfg).symm
    · intro f _ b
      show (∑ a, (if f = g' then d' b a else 0)) = if f = g' then 1 else 0
      by_cases hfg : f = g'
      · simp only [if_pos hfg]
        exact (hd' b).2
      · simp [hfg]
    · have e : (∑ f ∈ F, (if f = g' then (1 : ℝ) else 0)) =
          (if g' = g' then (1 : ℝ) else 0) :=
        Finset.sum_eq_single g' (fun f _ hf => if_neg hf) (fun hn => absurd hg' hn)
      exact e.trans (if_pos rfl)
    · intro ω
      have e : (∑ f ∈ F, hit (fun a => if f = g' then d' (f ω) a else 0) (C ω)) =
          hit (d' (g' ω)) (C ω) := by
        rw [Finset.sum_eq_single g']
        · simp
        · intro f _ hf
          simp [hit, hf]
        · intro hn
          exact absurd hg' hn
      exact e.ge
  by_cases hg : g ∈ F
  · exact core g d hg hd
  · have hg' : (fun ω => not (g ω)) ∈ F := by
      refine Classical.byContradiction (fun hn => ?_)
      exact hg ((hF g).2 hn)
    have h := core (fun ω => not (g ω)) (fun b => d (not b)) hg' (fun b => hd (not b))
    simpa using h

theorem plan_paid {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A}
    {p : (Ω → Bool) → ℝ} {v : (Ω → Bool) → Bool → A → ℝ}
    (hp : ∀ f ∈ F, 0 ≤ p f) (hv : Decoder F v) :
    Plan F C (∑ f ∈ F, p f) (paid F C p v) := by
  refine ⟨p, fun f b a => p f * v f b a, ?_, ?_, rfl, ?_⟩
  · intro f hf b a
    exact mul_nonneg (hp f hf) ((hv f hf b).1 a)
  · intro f hf b
    show (∑ a, p f * v f b a) = p f
    rw [← Finset.mul_sum, (hv f hf b).2, mul_one]
  · intro ω
    apply le_of_eq
    unfold paid
    apply Finset.sum_congr rfl
    intro f _
    show p f * hit (v f (f ω)) (C ω) = hit (fun a => p f * v f (f ω) a) (C ω)
    unfold hit
    rw [Finset.mul_sum]

/-- Every unnormalized plan of mass one is a genuine lottery and decoder on F. -/
theorem plan_realize {Ω A : Type} [Fintype A] [DecidableEq A] {F : Finset (Ω → Bool)}
    {C : Ω → Finset A} {φ : Ω → ℝ} (a₀ : A) (h : Plan F C 1 φ) :
    ∃ (l : (Ω → Bool) → ℝ) (v : (Ω → Bool) → Bool → A → ℝ),
      Lottery F l ∧ Decoder F v ∧ ∀ ω, φ ω ≤ paid F C l v ω := by
  obtain ⟨l, V, hV, hl, hm, hφ⟩ := h
  have hl0 : ∀ f ∈ F, 0 ≤ l f := by
    intro f hf
    rw [← hl f hf true]
    exact Finset.sum_nonneg (fun a _ => hV f hf true a)
  refine ⟨l, fun f b => if l f = 0 then point a₀ else fun a => V f b a / l f,
    ⟨hl0, hm⟩, ?_, ?_⟩
  · intro f hf b
    show Simplex (if l f = 0 then point a₀ else fun a => V f b a / l f)
    by_cases h0 : l f = 0
    · rw [if_pos h0]
      exact point_simplex a₀
    · rw [if_neg h0]
      refine ⟨fun a => div_nonneg (hV f hf b a) (hl0 f hf), ?_⟩
      show (∑ a, V f b a / l f) = 1
      rw [← Finset.sum_div, hl f hf b]
      exact div_self h0
  · intro ω
    refine le_trans (hφ ω) (le_of_eq ?_)
    unfold paid
    apply Finset.sum_congr rfl
    intro f hf
    show hit (V f (f ω)) (C ω) =
      l f * hit (if l f = 0 then point a₀ else fun a => V f (f ω) a / l f) (C ω)
    by_cases h0 : l f = 0
    · have hs : (∑ a, V f (f ω) a) = 0 := (hl f hf (f ω)).trans h0
      have hz : ∀ a, V f (f ω) a = 0 := fun a =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hV f hf (f ω) a)).1 hs a
          (Finset.mem_univ a)
      rw [h0, zero_mul]
      unfold hit
      exact Finset.sum_eq_zero (fun a _ => hz a)
    · rw [if_neg h0]
      unfold hit
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have hi : l f * Inv.inv (l f) = 1 := mul_inv_cancel₀ h0
      show V f (f ω) a = l f * (V f (f ω) a / l f)
      rw [div_eq_mul_inv, mul_left_comm, hi, mul_one]

/-! Asking whether a random proposed action is acceptable. -/

theorem plan_follow {Ω A : Type} [Fintype A] [DecidableEq A] {F : Finset (Ω → Bool)}
    (hF : Represents F) (C : Ω → Finset A) (μ : A → ℝ) (hμ : Simplex μ)
    (r : A → A → ℝ) (hr : ∀ a, Simplex (r a)) :
    Plan F C 1 (fun ω => ∑ a, μ a * (if a ∈ C ω then (1 : ℝ) else hit (r a) (C ω))) := by
  have h : ∀ a ∈ (Finset.univ : Finset A),
      Plan F C (μ a * 1)
        (fun ω => μ a * (if a ∈ C ω then (1 : ℝ) else hit (r a) (C ω))) := by
    intro a _
    have hd : ∀ b : Bool, Simplex (if b then point a else r a) := by
      intro b
      cases b
      · simpa using hr a
      · simpa using point_simplex a
    have hs := plan_single hF C (fun ω => decide (a ∈ C ω))
      (fun b => if b then point a else r a) hd
    have hs' : Plan F C 1 (fun ω => if a ∈ C ω then (1 : ℝ) else hit (r a) (C ω)) := by
      refine plan_mono hs ?_
      intro ω
      by_cases ha : a ∈ C ω
      · simp [ha, hit_point ha]
      · simp [ha]
    exact plan_smul (hμ.1 a) hs'
  have hsum : Plan F C (∑ a, μ a * 1)
      (fun ω => ∑ a, μ a * (if a ∈ C ω then (1 : ℝ) else hit (r a) (C ω))) :=
    plan_sum Finset.univ (fun a => μ a * 1)
      (fun a ω => μ a * (if a ∈ C ω then (1 : ℝ) else hit (r a) (C ω))) h
  have hone : (∑ a, μ a * 1) = 1 := by
    simp only [mul_one]
    exact hμ.2
  rw [hone] at hsum
  exact hsum

theorem follow_value {A : Type} [Fintype A] [DecidableEq A] {μ : A → ℝ} (hμ : Simplex μ)
    (D : Finset A) (k : ℝ) :
    (∑ a, μ a * (if a ∈ D then (1 : ℝ) else k)) = hit μ D + (1 - hit μ D) * k := by
  have e : ∀ a, μ a * (if a ∈ D then (1 : ℝ) else k) =
      k * μ a + (1 - k) * (if a ∈ D then μ a else 0) := by
    intro a
    by_cases ha : a ∈ D
    · simp only [if_pos ha]
      linarith
    · simp only [if_neg ha]
      linarith
  rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hμ.2, ← hit_eq μ D]
  linarith

theorem hybrid_plan {Ω A : Type} [Fintype A] [DecidableEq A] {F : Finset (Ω → Bool)}
    (hF : Represents F) (C : Ω → Finset A) {μ u : A → ℝ} (hμ : Simplex μ)
    (hu : Simplex u) :
    Plan F C 1 (fun ω => hit μ (C ω) + (1 - hit μ (C ω)) * hit u (C ω)) :=
  plan_mono (plan_follow hF C μ hμ (fun _ => u) (fun _ => hu))
    (fun ω => le_of_eq (follow_value hμ (C ω) (hit u (C ω))).symm)

/-- Second draw from u in which a repeat of a is replaced by a uniform action. -/
noncomputable def redraw {A : Type} [Fintype A] [DecidableEq A] (u : A → ℝ) (a j : A) : ℝ :=
  u j + u a * (Inv.inv (Fintype.card A : ℝ) - point a j)

theorem inv_card_pos {A : Type} [Fintype A] (a : A) : 0 < Inv.inv (Fintype.card A : ℝ) :=
  inv_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

theorem redraw_simplex {A : Type} [Fintype A] [DecidableEq A] {u : A → ℝ}
    (hu : Simplex u) (a : A) : Simplex (redraw u a) := by
  have hc := inv_card_pos a
  have hcne : Ne (Fintype.card A : ℝ) 0 :=
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨a⟩).ne'
  refine ⟨fun j => ?_, ?_⟩
  · have hj0 := hu.1 j
    have ha0 := mul_nonneg (hu.1 a) hc.le
    unfold redraw
    by_cases hj : j = a
    · rw [hj, point_same]
      have e : ∀ w z : ℝ, w + w * (z - 1) = w * z := by
        intro w z
        linarith
      rw [e]
      exact ha0
    · rw [point_ne hj, sub_zero]
      exact add_nonneg hj0 ha0
  · have hs : (∑ j, point a j) = 1 := hit_point (Finset.mem_univ a)
    have hcst : (∑ _j : A, Inv.inv (Fintype.card A : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcne
    show (∑ j, (u j + u a * (Inv.inv (Fintype.card A : ℝ) - point a j))) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hu.2, hcst, hs]
    linarith

theorem redraw_off {A : Type} [Fintype A] [DecidableEq A] (u : A → ℝ) {a j : A}
    {D : Finset A} (ha : Not (a ∈ D)) (hj : j ∈ D) :
    redraw u a j = u j + u a * Inv.inv (Fintype.card A : ℝ) := by
  have hne : Not (j = a) := by
    intro h
    rw [h] at hj
    exact ha hj
  unfold redraw
  rw [point_ne hne, sub_zero]

theorem hit_redraw_ge {A : Type} [Fintype A] [DecidableEq A] {u : A → ℝ}
    (hu : Simplex u) {a : A} {D : Finset A} (ha : Not (a ∈ D)) :
    hit u D ≤ hit (redraw u a) D := by
  unfold hit
  apply Finset.sum_le_sum
  intro j hj
  rw [redraw_off u ha hj]
  have h := mul_nonneg (hu.1 a) (inv_card_pos a).le
  linarith

theorem hit_redraw_gt {A : Type} [Fintype A] [DecidableEq A] {u : A → ℝ}
    {a : A} {D : Finset A} (ha : Not (a ∈ D)) (hD : D.Nonempty) (hpos : 0 < u a) :
    hit u D < hit (redraw u a) D := by
  unfold hit
  apply Finset.sum_lt_sum_of_nonempty hD
  intro j hj
  rw [redraw_off u ha hj]
  have h := mul_pos hpos (inv_card_pos a)
  linarith

/-- Two draws cover 1-h^2, with a strict gain whenever h is positive. -/
theorem redraw_gain {A : Type} [Fintype A] [DecidableEq A] {u : A → ℝ} (hu : Simplex u)
    {D : Finset A} (hD : D.Nonempty) :
    (hit u D + (1 - hit u D) * hit u D ≤
        ∑ a, u a * (if a ∈ D then (1 : ℝ) else hit (redraw u a) D)) ∧
      (hit u D < 1 → hit u D + (1 - hit u D) * hit u D <
        ∑ a, u a * (if a ∈ D then (1 : ℝ) else hit (redraw u a) D)) := by
  have weak : ∀ a ∈ (Finset.univ : Finset A),
      u a * (if a ∈ D then (1 : ℝ) else hit u D) ≤
        u a * (if a ∈ D then (1 : ℝ) else hit (redraw u a) D) := by
    intro a _
    by_cases ha : a ∈ D
    · exact le_of_eq (by rw [if_pos ha, if_pos ha])
    · rw [if_neg ha, if_neg ha]
      exact mul_le_mul_of_nonneg_left (hit_redraw_ge hu ha) (hu.1 a)
  have e := follow_value hu D (hit u D)
  refine ⟨?_, ?_⟩
  · rw [← e]
    exact Finset.sum_le_sum weak
  · intro h1
    rw [← e]
    refine Finset.sum_lt_sum weak ?_
    refine Classical.byContradiction (fun hn => ?_)
    have hall : ∀ a, Not (a ∈ D) → u a = 0 := by
      intro a ha
      refine Classical.byContradiction (fun h0 => ?_)
      have hpos : 0 < u a := lt_of_le_of_ne (hu.1 a) (Ne.symm h0)
      apply hn
      refine ⟨a, Finset.mem_univ a, ?_⟩
      show u a * (if a ∈ D then (1 : ℝ) else hit u D) <
        u a * (if a ∈ D then (1 : ℝ) else hit (redraw u a) D)
      rw [if_neg ha, if_neg ha]
      have h := mul_pos hpos (sub_pos.2 (hit_redraw_gt ha hD hpos))
      linarith
    have hone : hit u D = 1 := by
      have e1 : (∑ a, (if a ∈ D then u a else 0)) = ∑ a, u a := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a ∈ D
        · rw [if_pos ha]
        · rw [if_neg ha, hall a ha]
      exact (hit_eq u D).trans (e1.trans hu.2)
    linarith

theorem independent_plan {Ω A : Type} [Fintype A] [DecidableEq A] {F : Finset (Ω → Bool)}
    (hF : Represents F) {C : Ω → Finset A} (hC : ∀ ω, (C ω).Nonempty) {u : A → ℝ}
    (hu : Simplex u) :
    ∃ S : Ω → ℝ, Plan F C 1 S ∧ ∀ ω,
      (hit u (C ω) + (1 - hit u (C ω)) * hit u (C ω) ≤ S ω) ∧
      (hit u (C ω) < 1 → hit u (C ω) + (1 - hit u (C ω)) * hit u (C ω) < S ω) :=
  ⟨fun ω => ∑ a, u a * (if a ∈ C ω then (1 : ℝ) else hit (redraw u a) (C ω)),
    plan_follow hF C u hu (redraw u) (fun a => redraw_simplex hu a),
    fun ω => redraw_gain hu (hC ω)⟩

/-! The action marginal of the paid part of a rate one half optimum. -/

noncomputable def marginal {Ω A : Type} (F : Finset (Ω → Bool)) (p : (Ω → Bool) → ℝ)
    (v : (Ω → Bool) → Bool → A → ℝ) (a : A) : ℝ :=
  ∑ f ∈ F, p f * (v f true a + v f false a)

theorem hit_marginal {Ω A : Type} (F : Finset (Ω → Bool)) (p : (Ω → Bool) → ℝ)
    (v : (Ω → Bool) → Bool → A → ℝ) (D : Finset A) :
    hit (marginal F p v) D = ∑ f ∈ F, p f * (hit (v f true) D + hit (v f false) D) := by
  unfold hit marginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]

theorem marginal_simplex {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)}
    {p : (Ω → Bool) → ℝ} {v : (Ω → Bool) → Bool → A → ℝ}
    (hp : ∀ f ∈ F, 0 ≤ p f) (hv : Decoder F v) (hq : (1 / 2 : ℝ) = ∑ f ∈ F, p f) :
    Simplex (marginal F p v) := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold marginal
    exact Finset.sum_nonneg (fun f hf => mul_nonneg (hp f hf)
      (add_nonneg ((hv f hf true).1 a) ((hv f hf false).1 a)))
  · have h : (∑ a, marginal F p v a) =
        ∑ f ∈ F, p f * ((∑ a, v f true a) + (∑ a, v f false a)) :=
      hit_marginal F p v Finset.univ
    have k : (∑ f ∈ F, p f * ((∑ a, v f true a) + (∑ a, v f false a))) =
        ∑ f ∈ F, p f * 2 := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [(hv f hf true).2, (hv f hf false).2, one_add_one_eq_two]
    rw [h, k, ← Finset.sum_mul]
    linarith

theorem paid_le_marginal {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)}
    {C : Ω → Finset A} {p : (Ω → Bool) → ℝ} {v : (Ω → Bool) → Bool → A → ℝ}
    (hp : ∀ f ∈ F, 0 ≤ p f) (hv : Decoder F v) (ω : Ω) :
    paid F C p v ω ≤ hit (marginal F p v) (C ω) := by
  rw [hit_marginal]
  unfold paid
  apply Finset.sum_le_sum
  intro f hf
  refine mul_le_mul_of_nonneg_left ?_ (hp f hf)
  have h1 := hit_nonneg (hv f hf true) (C ω)
  have h2 := hit_nonneg (hv f hf false) (C ω)
  cases hb : f ω <;> linarith

theorem paid_le_mass {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)}
    {C : Ω → Finset A} {p : (Ω → Bool) → ℝ} {v : (Ω → Bool) → Bool → A → ℝ}
    (hp : ∀ f ∈ F, 0 ≤ p f) (hv : Decoder F v) (ω : Ω) :
    paid F C p v ω ≤ ∑ f ∈ F, p f := by
  unfold paid
  apply Finset.sum_le_sum
  intro f hf
  have h := mul_le_mul_of_nonneg_left (hit_le_one (hv f hf (f ω)) (C ω)) (hp f hf)
  linarith

theorem half_score {Ω A : Type} {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t : ℝ}
    {p : (Ω → Bool) → ℝ} {u : A → ℝ} {v : (Ω → Bool) → Bool → A → ℝ}
    (hq : (1 / 2 : ℝ) = ∑ f ∈ F, p f) (hs : ∀ ω, t ≤ joint F C p u v ω) (ω : Ω) :
    t ≤ 1 / 2 * hit u (C ω) + paid F C p v ω := by
  have h := hs ω
  unfold joint at h
  rw [← hq] at h
  linarith

/-! Bounds forced by a joint rate of one half. -/

theorem free_bounds {Ω A : Type} [Fintype Ω] [Fintype A] {F : Finset (Ω → Bool)}
    {C : Ω → Finset A} {t x y : ℝ} (adm : Admissible F C t x y) :
    2 * t / 3 ≤ x ∧ 2 * t - 1 ≤ x := by
  obtain ⟨p, u, v, hp, _hle, hu, hv, hs, hq⟩ := adm.rate.1
  have hB := half_score hq hs
  have hm : Simplex (marginal F p v) := marginal_simplex hp hv hq
  refine ⟨?_, ?_⟩
  · have hmem : 2 * t / 3 ∈ FreeSet C := by
      refine ⟨fun a => 1 / 3 * u a + 2 / 3 * marginal F p v a, ⟨fun a => ?_, ?_⟩, ?_⟩
      · have h1 := hu.1 a
        have h2 := hm.1 a
        show 0 ≤ 1 / 3 * u a + 2 / 3 * marginal F p v a
        linarith
      · show (∑ a, (1 / 3 * u a + 2 / 3 * marginal F p v a)) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu.2, hm.2]
        linarith
      · intro ω
        have e := hit_mix (1 / 3) (2 / 3) u (marginal F p v) (C ω)
        have h1 := hB ω
        have h2 : paid F C p v ω ≤ hit (marginal F p v) (C ω) := paid_le_marginal hp hv ω
        show 2 * t / 3 ≤ hit (fun a => 1 / 3 * u a + 2 / 3 * marginal F p v a) (C ω)
        rw [e]
        linarith
    exact mem_upperBounds.1 adm.free.2 _ hmem
  · have hmem : 2 * t - 1 ∈ FreeSet C := by
      refine ⟨u, hu, ?_⟩
      intro ω
      have h1 := hB ω
      have h2 : paid F C p v ω ≤ ∑ f ∈ F, p f := paid_le_mass hp hv ω
      rw [← hq] at h2
      linarith
    exact mem_upperBounds.1 adm.free.2 _ hmem

/-- Mixing in a second score removes finitely many ties. -/
theorem finite_gap {Ω : Type} [Fintype Ω] [Nonempty Ω] (S T : Ω → ℝ) {g : ℝ}
    (hg : 0 ≤ g) (hT : ∀ ω, 0 ≤ T ω) (weak : ∀ ω, g ≤ S ω)
    (strict : ∀ ω, Or (g < S ω) (g < T ω)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ G : ℝ, g < G ∧ ∀ ω, G ≤ (1 - ε) * S ω + ε * T ω := by
  have near : ∀ ω, ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e →
      g < (1 - ε) * S ω + ε * T ω := by
    intro ω
    refine Or.elim (strict ω) (fun h => ?_) (fun h => ?_)
    · have hS : 0 < S ω + 1 := by linarith
      refine ⟨(S ω - g) * Inv.inv (S ω + 1), mul_pos (sub_pos.2 h) (inv_pos.2 hS), ?_⟩
      intro ε hε hle
      have hi : (S ω + 1) * Inv.inv (S ω + 1) = 1 := mul_inv_cancel₀ hS.ne'
      have h1 : ε * (S ω + 1) ≤ S ω - g := by
        have h2 := mul_le_mul_of_nonneg_right hle hS.le
        have e : (S ω - g) * Inv.inv (S ω + 1) * (S ω + 1) =
            (S ω - g) * ((S ω + 1) * Inv.inv (S ω + 1)) := by
          rw [mul_assoc, mul_comm (Inv.inv (S ω + 1))]
        rw [e, hi, mul_one] at h2
        exact h2
      have h3 := mul_nonneg hε.le (hT ω)
      linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro ε hε hle
      have h1 := mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 (weak ω))
      have h2 := mul_pos hε (sub_pos.2 h)
      linarith
  obtain ⟨e, hsk⟩ : ∃ e : Ω → ℝ, ∀ ω, 0 < e ω ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e ω →
      g < (1 - ε) * S ω + ε * T ω :=
    ⟨fun ω => Classical.choose (near ω), fun ω => Classical.choose_spec (near ω)⟩
  have he : ∀ ω, 0 < e ω := fun ω => (hsk ω).1
  have hgood : ∀ ω, ∀ ε : ℝ, 0 < ε → ε ≤ e ω →
      g < (1 - ε) * S ω + ε * T ω := fun ω => (hsk ω).2
  obtain ⟨ω₀, _hω₀, h₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset Ω) e Finset.univ_nonempty
  have hε : 0 < min (e ω₀) 1 := lt_min (he ω₀) zero_lt_one
  have hall : ∀ ω, g < (1 - min (e ω₀) 1) * S ω + min (e ω₀) 1 * T ω := fun ω =>
    hgood ω _ hε (le_trans (min_le_left _ _) (h₀ ω (Finset.mem_univ ω)))
  obtain ⟨ω₁, _hω₁, h₁⟩ := Finset.exists_min_image (Finset.univ : Finset Ω)
    (fun ω => (1 - min (e ω₀) 1) * S ω + min (e ω₀) 1 * T ω) Finset.univ_nonempty
  exact ⟨min (e ω₀) 1, hε, min_le_right _ _,
    (1 - min (e ω₀) 1) * S ω₁ + min (e ω₀) 1 * T ω₁, hall ω₁,
    fun ω => h₁ ω (Finset.mem_univ ω)⟩

/-- Unnormalized score of the three component design. -/
theorem design_algebra {t U M B : ℝ} (ht : t ≤ 1) (hU1 : U ≤ 1)
    (hB : t ≤ 1 / 2 * U + B) (hM : B ≤ M) :
    8 * t - 4 * (t * t) ≤
      (U + (1 - U) * U) + (2 * (M + (1 - M) * U) + 2 * (3 - 2 * t) * B) := by
  have h1 : 0 ≤ (1 - U) * (M - B) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (8 - 2 * U - 4 * t) * (B - t + 1 / 2 * U) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Every admissible instance has a full lottery with guarantee strictly above
    2t(2-t)/(3-t). -/
theorem exists_paid_guarantee {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y : ℝ}
    (adm : Admissible F C t x y) :
    ∃ G : ℝ, G ∈ PaidSet F C ∧ 2 * t * (2 - t) < G * (3 - t) := by
  obtain ⟨p, u, v, hp, _hle, hu, hv, hs, hq⟩ := adm.rate.1
  have hΩ : Nonempty Ω := adm.states
  obtain ⟨ω₀⟩ := adm.states
  obtain ⟨a₀, _ha₀⟩ := adm.acceptable ω₀
  have ht0 : 0 ≤ t := adm.target_nonneg
  have ht1 : t < 1 := by
    have h1 := (free_bounds adm).2
    have h2 := adm.below
    linarith
  have hW : 0 < 6 - 2 * t := by linarith
  have hB := half_score hq hs
  have hm : Simplex (marginal F p v) := marginal_simplex hp hv hq
  obtain ⟨S₁, P₁, hS₁⟩ := independent_plan adm.questions adm.acceptable hu
  have P₂ := hybrid_plan adm.questions C hm hu
  have P₃ : Plan F C (∑ f ∈ F, p f) (paid F C p v) := plan_paid hp hv
  have P₄ : Plan F C 1 (fun ω => hit u (C ω)) :=
    plan_single adm.questions C (fun _ => true) (fun _ => u) (fun _ => hu)
  have h2nn : (0 : ℝ) ≤ 2 := zero_le_two
  have h3nn : 0 ≤ 2 * (3 - 2 * t) := by linarith
  have Q₂ : Plan F C (2 * 1) (fun ω => 2 * (hit (marginal F p v) (C ω) +
      (1 - hit (marginal F p v) (C ω)) * hit u (C ω))) := plan_smul h2nn P₂
  have Q₃ : Plan F C (2 * (3 - 2 * t) * ∑ f ∈ F, p f)
      (fun ω => 2 * (3 - 2 * t) * paid F C p v ω) := plan_smul h3nn P₃
  obtain ⟨S, P, base⟩ : ∃ S : Ω → ℝ,
      Plan F C (1 + (2 * 1 + 2 * (3 - 2 * t) * ∑ f ∈ F, p f)) S ∧
      ∀ ω, (8 * t - 4 * (t * t) ≤ S ω) ∧
        (hit u (C ω) < 1 → 8 * t - 4 * (t * t) < S ω) := by
    refine ⟨fun ω => S₁ ω + (2 * (hit (marginal F p v) (C ω) +
      (1 - hit (marginal F p v) (C ω)) * hit u (C ω)) +
      2 * (3 - 2 * t) * paid F C p v ω), plan_add P₁ (plan_add Q₂ Q₃), fun ω => ?_⟩
    have h1 := hS₁ ω
    have h0 : paid F C p v ω ≤ hit (marginal F p v) (C ω) := paid_le_marginal hp hv ω
    have h2 := design_algebra ht1.le (hit_le_one hu (C ω)) (hB ω) h0
    refine ⟨?_, fun h => ?_⟩
    · have h3 := h1.1
      show 8 * t - 4 * (t * t) ≤ S₁ ω + (2 * (hit (marginal F p v) (C ω) +
        (1 - hit (marginal F p v) (C ω)) * hit u (C ω)) +
        2 * (3 - 2 * t) * paid F C p v ω)
      linarith
    · have h3 := h1.2 h
      show 8 * t - 4 * (t * t) < S₁ ω + (2 * (hit (marginal F p v) (C ω) +
        (1 - hit (marginal F p v) (C ω)) * hit u (C ω)) +
        2 * (3 - 2 * t) * paid F C p v ω)
      linarith
  obtain ⟨k, hk0, hk1⟩ : ∃ k : ℝ, 0 < k ∧ (6 - 2 * t) * k = 1 :=
    ⟨Inv.inv (6 - 2 * t), inv_pos.2 hW, mul_inv_cancel₀ hW.ne'⟩
  have hg0 : 0 ≤ k * (8 * t - 4 * (t * t)) := by
    refine mul_nonneg hk0.le ?_
    have h := mul_nonneg ht0 (sub_nonneg.2 ht1.le)
    linarith
  have hg1 : k * (8 * t - 4 * (t * t)) < 1 := by
    have h3 : 0 < 3 - 2 * t := by linarith
    have h := mul_pos hk0 (mul_pos (sub_pos.2 ht1) h3)
    have e : k * (8 * t - 4 * (t * t)) =
        (6 - 2 * t) * k - 2 * (k * ((1 - t) * (3 - 2 * t))) := by linarith
    rw [e, hk1]
    linarith
  have hstrict : ∀ ω, Or (k * (8 * t - 4 * (t * t)) < k * S ω)
      (k * (8 * t - 4 * (t * t)) < hit u (C ω)) := by
    intro ω
    by_cases h : hit u (C ω) < 1
    · refine Or.inl ?_
      have h' := mul_pos hk0 (sub_pos.2 ((base ω).2 h))
      linarith
    · refine Or.inr ?_
      have h' := not_lt.1 h
      linarith
  obtain ⟨ε, hε0, hε1, G, hG, hGS⟩ :=
    finite_gap (fun ω => k * S ω) (fun ω => hit u (C ω)) hg0
      (fun ω => hit_nonneg hu (C ω))
      (fun ω => mul_le_mul_of_nonneg_left (base ω).1 hk0.le) hstrict
  have hplan : Plan F C
      ((1 - ε) * (k * (1 + (2 * 1 + 2 * (3 - 2 * t) * ∑ f ∈ F, p f))) + ε * 1)
      (fun ω => (1 - ε) * (k * S ω) + ε * hit u (C ω)) :=
    plan_add (plan_smul (sub_nonneg.2 hε1) (plan_smul hk0.le P)) (plan_smul hε0.le P₄)
  have hmass :
      (1 - ε) * (k * (1 + (2 * 1 + 2 * (3 - 2 * t) * ∑ f ∈ F, p f))) + ε * 1 = 1 := by
    rw [← hq]
    have e : k * (1 + (2 * 1 + 2 * (3 - 2 * t) * (1 / 2))) = (6 - 2 * t) * k := by linarith
    rw [e, hk1]
    linarith
  rw [hmass] at hplan
  have hfull : Plan F C 1 (fun _ => G) := plan_mono hplan hGS
  obtain ⟨l, w, hl, hw, hscore⟩ := plan_realize a₀ hfull
  have hmem : G ∈ PaidSet F C := ⟨l, w, hl, hw, hscore⟩
  refine ⟨G, hmem, ?_⟩
  have h := mul_pos (sub_pos.2 hG) hW
  have e : (G - k * (8 * t - 4 * (t * t))) * (6 - 2 * t) =
      2 * (G * (3 - t)) - (8 * t - 4 * (t * t)) * ((6 - 2 * t) * k) := by linarith
  rw [e, hk1] at h
  linarith

/-- Universal strict lower bound on the full purchase value. -/
theorem paid_value_gt {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y : ℝ}
    (adm : Admissible F C t x y) : 2 * t * (2 - t) / (3 - t) < y := by
  obtain ⟨G, hG, hlt⟩ := exists_paid_guarantee adm
  have hGy : G ≤ y := mem_upperBounds.1 adm.full.2 _ hG
  have h3 : 0 < 3 - t := by
    have h := adm.target_le_one
    linarith
  rw [div_lt_iff₀ h3]
  exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hGy h3.le)

/-- First sentence of proposition (4). -/
theorem half_target_value_gt {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {x y : ℝ}
    (adm : Admissible F C (1 / 2) x y) : 3 / 5 < y := by
  obtain ⟨G, hG, hlt⟩ := exists_paid_guarantee adm
  have hGy : G ≤ y := mem_upperBounds.1 adm.full.2 _ hG
  linarith

theorem rate_algebra {t x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : 2 * t / 3 ≤ x)
    (h2 : 2 * t - 1 ≤ x) (hG : 2 * t * (2 - t) < y * (3 - t)) : 4 * t < 3 * y + x := by
  refine Classical.byContradiction (fun hn => ?_)
  have hn' : 3 * y + x ≤ 4 * t := not_lt.1 hn
  have P1 : 0 ≤ (3 - t) * (4 * t - (3 * y + x)) :=
    mul_nonneg (by linarith) (by linarith)
  refine Or.elim (le_total t (3 / 4)) (fun h => ?_) (fun h => ?_)
  · have P2 : 0 ≤ (3 - t) * (x - 2 * t / 3) := mul_nonneg (by linarith) (by linarith)
    have P3 : 0 ≤ t * (3 - 4 * t) := mul_nonneg ht0 (by linarith)
    linarith
  · have P2 : 0 ≤ (3 - t) * (x - (2 * t - 1)) := mul_nonneg (by linarith) (by linarith)
    have P3 : 0 ≤ (4 * t - 3) * (1 - t) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- Equivalent to (t-x)/(y-x) < 3/4. -/
theorem rate_gap {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y : ℝ}
    (adm : Admissible F C t x y) : 4 * t < 3 * y + x := by
  obtain ⟨G, hG, hlt⟩ := exists_paid_guarantee adm
  have hGy : G ≤ y := mem_upperBounds.1 adm.full.2 _ hG
  have h3 : 0 ≤ 3 - t := by
    have h := adm.target_le_one
    linarith
  have hb := free_bounds adm
  exact rate_algebra adm.target_nonneg adm.target_le_one hb.1 hb.2
    (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hGy h3))

/-- Thinning cannot beat the joint optimum. -/
theorem thinned_ge_half {Ω A : Type} [Fintype Ω] [Fintype A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y η q : ℝ}
    (adm : Admissible F C t x y) (h : q ∈ ThinnedSet F C t y η) : 1 / 2 ≤ q := by
  obtain ⟨l, p, u, v, he, hp, hu, hv, hs, hq⟩ := h
  have hsum : (∑ f ∈ F, p f) ≤ 1 := by
    have h1 : (∑ f ∈ F, p f) ≤ ∑ f ∈ F, l f :=
      Finset.sum_le_sum (fun f hf => (hp f hf).2)
    exact le_trans h1 (le_of_eq he.1.2)
  have hmem : q ∈ JointSet F C t :=
    ⟨p, u, v, fun f hf => (hp f hf).1, hsum, hu, hv, hs, hq⟩
  exact mem_lowerBounds.1 adm.rate.2 _ hmem

/-- Proportional thinning of a full optimum buys with probability below 3/4. -/
theorem thinned_exists_lt {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y η : ℝ}
    (adm : Admissible F C t x y) (hη : 0 ≤ η) :
    ∃ q : ℝ, q ∈ ThinnedSet F C t y η ∧ q < 3 / 4 := by
  obtain ⟨u, hu, hux⟩ := adm.free.1
  obtain ⟨l, v, hl, hv, hvy⟩ := adm.full.1
  have hb := adm.below
  have ha := adm.above
  have key := rate_gap adm
  have hxy : 0 < y - x := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (y - x) = t - x :=
    ⟨(t - x) * Inv.inv (y - x), by rw [mul_assoc, inv_mul_cancel₀ hxy.ne', mul_one]⟩
  have hs0 : 0 ≤ s := by
    refine Classical.byContradiction (fun h => ?_)
    have h' := mul_pos (neg_pos.2 (not_le.1 h)) hxy
    linarith
  have hs1 : s ≤ 1 := by
    refine Classical.byContradiction (fun h => ?_)
    have h' := mul_pos (sub_pos.2 (not_le.1 h)) hxy
    linarith
  have hs34 : s < 3 / 4 := by
    refine Classical.byContradiction (fun h => ?_)
    have h' := mul_nonneg (sub_nonneg.2 (not_lt.1 h)) hxy.le
    linarith
  have hsum : (∑ f ∈ F, s * l f) = s := by
    rw [← Finset.mul_sum, hl.2, mul_one]
  have hscore : ∀ ω, paid F C (fun f => s * l f) v ω = s * paid F C l v ω := by
    intro ω
    unfold paid
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    exact mul_assoc s (l f) (hit (v f (f ω)) (C ω))
  refine ⟨s, ⟨l, fun f => s * l f, u, v, ⟨hl, v, hv, ?_⟩, ?_, hu, hv, ?_, hsum.symm⟩, hs34⟩
  · intro ω
    have h := hvy ω
    linarith
  · intro f hf
    have h0 := hl.1 f hf
    refine ⟨mul_nonneg hs0 h0, ?_⟩
    show s * l f ≤ l f
    have h1 := mul_nonneg (sub_nonneg.2 hs1) h0
    linarith
  · intro ω
    show t ≤ (1 - ∑ f ∈ F, s * l f) * hit u (C ω) + paid F C (fun f => s * l f) v ω
    rw [hsum, hscore ω]
    have h1 := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 (hux ω))
    have h2 := mul_nonneg hs0 (sub_nonneg.2 (hvy ω))
    linarith

/-- For every admissible instance and every nonnegative slack, q_R is in [1/2, 3/4).
    At zero slack this is the upper bound and the finite nonattainment of 3/4. -/
theorem thinned_rate_bounds {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y η q : ℝ}
    (adm : Admissible F C t x y) (hη : 0 ≤ η)
    (hq : IsLeast (ThinnedSet F C t y η) q) : 1 / 2 ≤ q ∧ q < 3 / 4 := by
  refine ⟨thinned_ge_half adm hq.1, ?_⟩
  obtain ⟨q', hq', hlt⟩ := thinned_exists_lt adm hη
  exact lt_of_le_of_lt (mem_lowerBounds.1 hq.2 _ hq') hlt

/-! Reusing purchased questions.

Valid says that V is an unnormalized decoder whose question marginal is l. Duo carries
one question lottery with two decoders, the eligibility witness and the refit. This
gives the upper half of the frontier. The square root in the source is represented by
its nonnegative root r with r^2 = (7η/2)(1+14η/3). -/

/-- Unnormalized action masses with question marginal l for both answers. -/
def Valid {Ω A : Type} [Fintype A] (F : Finset (Ω → Bool)) (l : (Ω → Bool) → ℝ)
    (V : (Ω → Bool) → Bool → A → ℝ) : Prop :=
  (∀ f ∈ F, ∀ b a, 0 ≤ V f b a) ∧ ∀ f ∈ F, ∀ b, (∑ a, V f b a) = l f

/-- Unnormalized success of a family of action masses. -/
noncomputable def tally {Ω A : Type} (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (V : (Ω → Bool) → Bool → A → ℝ) (ω : Ω) : ℝ :=
  ∑ f ∈ F, hit (V f (f ω)) (C ω)

theorem valid_nonneg {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)}
    {l : (Ω → Bool) → ℝ} {V : (Ω → Bool) → Bool → A → ℝ} (h : Valid F l V) :
    ∀ f ∈ F, 0 ≤ l f := by
  intro f hf
  rw [← h.2 f hf true]
  exact Finset.sum_nonneg (fun a _ => h.1 f hf true a)

theorem valid_add {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)}
    {l k : (Ω → Bool) → ℝ} {V W : (Ω → Bool) → Bool → A → ℝ}
    (h : Valid F l V) (h' : Valid F k W) :
    Valid F (fun f => l f + k f) (fun f b a => V f b a + W f b a) := by
  refine ⟨?_, ?_⟩
  · intro f hf b a
    exact add_nonneg (h.1 f hf b a) (h'.1 f hf b a)
  · intro f hf b
    show (∑ a, (V f b a + W f b a)) = l f + k f
    rw [Finset.sum_add_distrib, h.2 f hf b, h'.2 f hf b]

theorem valid_smul {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)}
    {l : (Ω → Bool) → ℝ} {V : (Ω → Bool) → Bool → A → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : Valid F l V) :
    Valid F (fun f => c * l f) (fun f b a => c * V f b a) := by
  refine ⟨?_, ?_⟩
  · intro f hf b a
    exact mul_nonneg hc (h.1 f hf b a)
  · intro f hf b
    show (∑ a, c * V f b a) = c * l f
    rw [← Finset.mul_sum, h.2 f hf b]

theorem valid_mix {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)}
    {l : (Ω → Bool) → ℝ} {V W : (Ω → Bool) → Bool → A → ℝ} {c : ℝ} (h0 : 0 ≤ c)
    (h1 : c ≤ 1) (h : Valid F l V) (h' : Valid F l W) :
    Valid F l (fun f b a => (1 - c) * V f b a + c * W f b a) := by
  refine ⟨?_, ?_⟩
  · intro f hf b a
    exact add_nonneg (mul_nonneg (sub_nonneg.2 h1) (h.1 f hf b a))
      (mul_nonneg h0 (h'.1 f hf b a))
  · intro f hf b
    show (∑ a, ((1 - c) * V f b a + c * W f b a)) = l f
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.2 f hf b,
      h'.2 f hf b]
    linarith

/-- Ignoring the answer and playing u. -/
theorem valid_const {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)}
    {l : (Ω → Bool) → ℝ} {u : A → ℝ} (hl : ∀ f ∈ F, 0 ≤ l f) (hu : Simplex u) :
    Valid F l (fun f _ a => l f * u a) := by
  refine ⟨?_, ?_⟩
  · intro f hf b a
    exact mul_nonneg (hl f hf) (hu.1 a)
  · intro f hf b
    show (∑ a, l f * u a) = l f
    rw [← Finset.mul_sum, hu.2, mul_one]

theorem valid_paid {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)}
    {l : (Ω → Bool) → ℝ} {v : (Ω → Bool) → Bool → A → ℝ} (hl : ∀ f ∈ F, 0 ≤ l f)
    (hv : Decoder F v) : Valid F l (fun f b a => l f * v f b a) := by
  refine ⟨?_, ?_⟩
  · intro f hf b a
    exact mul_nonneg (hl f hf) ((hv f hf b).1 a)
  · intro f hf b
    show (∑ a, l f * v f b a) = l f
    rw [← Finset.mul_sum, (hv f hf b).2, mul_one]

theorem tally_add {Ω A : Type} (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (V W : (Ω → Bool) → Bool → A → ℝ) (ω : Ω) :
    tally F C (fun f b a => V f b a + W f b a) ω = tally F C V ω + tally F C W ω := by
  show (∑ f ∈ F, hit (fun a => V f (f ω) a + W f (f ω) a) (C ω)) =
    (∑ f ∈ F, hit (V f (f ω)) (C ω)) + (∑ f ∈ F, hit (W f (f ω)) (C ω))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  unfold hit
  rw [Finset.sum_add_distrib]

theorem tally_smul {Ω A : Type} (F : Finset (Ω → Bool)) (C : Ω → Finset A) (c : ℝ)
    (V : (Ω → Bool) → Bool → A → ℝ) (ω : Ω) :
    tally F C (fun f b a => c * V f b a) ω = c * tally F C V ω := by
  show (∑ f ∈ F, hit (fun a => c * V f (f ω) a) (C ω)) =
    c * ∑ f ∈ F, hit (V f (f ω)) (C ω)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  unfold hit
  rw [Finset.mul_sum]

theorem tally_mix {Ω A : Type} (F : Finset (Ω → Bool)) (C : Ω → Finset A) (c d : ℝ)
    (V W : (Ω → Bool) → Bool → A → ℝ) (ω : Ω) :
    tally F C (fun f b a => c * V f b a + d * W f b a) ω =
      c * tally F C V ω + d * tally F C W ω := by
  rw [← tally_smul F C c V ω, ← tally_smul F C d W ω]
  exact tally_add F C (fun f b a => c * V f b a) (fun f b a => d * W f b a) ω

theorem tally_const {Ω A : Type} (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (l : (Ω → Bool) → ℝ) (u : A → ℝ) (ω : Ω) :
    tally F C (fun f _ a => l f * u a) ω = (∑ f ∈ F, l f) * hit u (C ω) := by
  show (∑ f ∈ F, hit (fun a => l f * u a) (C ω)) = (∑ f ∈ F, l f) * hit u (C ω)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  unfold hit
  rw [Finset.mul_sum]

theorem tally_paid {Ω A : Type} (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (l : (Ω → Bool) → ℝ) (v : (Ω → Bool) → Bool → A → ℝ) (ω : Ω) :
    tally F C (fun f b a => l f * v f b a) ω = paid F C l v ω := by
  unfold tally paid
  apply Finset.sum_congr rfl
  intro f _
  show hit (fun a => l f * v f (f ω) a) (C ω) = l f * hit (v f (f ω)) (C ω)
  unfold hit
  rw [Finset.mul_sum]

/-- Conditional decoders recover an unnormalized family without changing l. -/
theorem valid_realize {Ω A : Type} [Fintype A] [DecidableEq A] {F : Finset (Ω → Bool)}
    {l : (Ω → Bool) → ℝ} {V : (Ω → Bool) → Bool → A → ℝ} (a₀ : A) (h : Valid F l V)
    (C : Ω → Finset A) :
    ∃ v : (Ω → Bool) → Bool → A → ℝ,
      Decoder F v ∧ ∀ ω, tally F C V ω = paid F C l v ω := by
  have hl0 := valid_nonneg h
  refine ⟨fun f b => if l f = 0 then point a₀ else fun a => V f b a / l f, ?_, ?_⟩
  · intro f hf b
    show Simplex (if l f = 0 then point a₀ else fun a => V f b a / l f)
    by_cases h0 : l f = 0
    · rw [if_pos h0]
      exact point_simplex a₀
    · rw [if_neg h0]
      refine ⟨fun a => div_nonneg (h.1 f hf b a) (hl0 f hf), ?_⟩
      show (∑ a, V f b a / l f) = 1
      rw [← Finset.sum_div, h.2 f hf b]
      exact div_self h0
  · intro ω
    unfold tally paid
    apply Finset.sum_congr rfl
    intro f hf
    show hit (V f (f ω)) (C ω) =
      l f * hit (if l f = 0 then point a₀ else fun a => V f (f ω) a / l f) (C ω)
    by_cases h0 : l f = 0
    · have hs : (∑ a, V f (f ω) a) = 0 := (h.2 f hf (f ω)).trans h0
      have hz : ∀ a, V f (f ω) a = 0 := fun a =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => h.1 f hf (f ω) a)).1 hs a
          (Finset.mem_univ a)
      rw [h0, zero_mul]
      unfold hit
      exact Finset.sum_eq_zero (fun a _ => hz a)
    · rw [if_neg h0]
      unfold hit
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have hi : l f * Inv.inv (l f) = 1 := mul_inv_cancel₀ h0
      show V f (f ω) a = l f * (V f (f ω) a / l f)
      rw [div_eq_mul_inv, mul_left_comm, hi, mul_one]

/-- One question lottery of mass m with two decoders of scores at least φ and ψ. -/
def Duo {Ω A : Type} [Fintype A] (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (m : ℝ) (φ ψ : Ω → ℝ) : Prop :=
  ∃ (l : (Ω → Bool) → ℝ) (V R : (Ω → Bool) → Bool → A → ℝ),
    Valid F l V ∧ Valid F l R ∧ ((∑ f ∈ F, l f) = m) ∧
    (∀ ω, φ ω ≤ tally F C V ω) ∧ ∀ ω, ψ ω ≤ tally F C R ω

theorem duo_mono {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A}
    {m : ℝ} {φ ψ φ' ψ' : Ω → ℝ} (h : Duo F C m φ ψ) (h1 : ∀ ω, φ' ω ≤ φ ω)
    (h2 : ∀ ω, ψ' ω ≤ ψ ω) : Duo F C m φ' ψ' := by
  obtain ⟨l, V, R, hV, hR, hm, hφ, hψ⟩ := h
  exact ⟨l, V, R, hV, hR, hm, fun ω => le_trans (h1 ω) (hφ ω),
    fun ω => le_trans (h2 ω) (hψ ω)⟩

theorem duo_of_plan {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A}
    {m : ℝ} {φ : Ω → ℝ} (h : Plan F C m φ) : Duo F C m φ φ := by
  obtain ⟨l, V, hV, hl, hm, hφ⟩ := h
  exact ⟨l, V, V, ⟨hV, hl⟩, ⟨hV, hl⟩, hm, hφ, hφ⟩

theorem duo_add {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A}
    {m n : ℝ} {φ ψ φ' ψ' : Ω → ℝ} (h : Duo F C m φ ψ) (k : Duo F C n φ' ψ') :
    Duo F C (m + n) (fun ω => φ ω + φ' ω) (fun ω => ψ ω + ψ' ω) := by
  obtain ⟨l, V, R, hV, hR, hm, hφ, hψ⟩ := h
  obtain ⟨l', V', R', hV', hR', hm', hφ', hψ'⟩ := k
  refine ⟨fun f => l f + l' f, fun f b a => V f b a + V' f b a,
    fun f b a => R f b a + R' f b a, valid_add hV hV', valid_add hR hR', ?_, ?_, ?_⟩
  · show (∑ f ∈ F, (l f + l' f)) = m + n
    rw [Finset.sum_add_distrib, hm, hm']
  · intro ω
    exact le_trans (add_le_add (hφ ω) (hφ' ω)) (le_of_eq (tally_add F C V V' ω).symm)
  · intro ω
    exact le_trans (add_le_add (hψ ω) (hψ' ω)) (le_of_eq (tally_add F C R R' ω).symm)

theorem duo_smul {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A}
    {m c : ℝ} {φ ψ : Ω → ℝ} (hc : 0 ≤ c) (h : Duo F C m φ ψ) :
    Duo F C (c * m) (fun ω => c * φ ω) (fun ω => c * ψ ω) := by
  obtain ⟨l, V, R, hV, hR, hm, hφ, hψ⟩ := h
  refine ⟨fun f => c * l f, fun f b a => c * V f b a, fun f b a => c * R f b a,
    valid_smul hc hV, valid_smul hc hR, ?_, ?_, ?_⟩
  · show (∑ f ∈ F, c * l f) = c * m
    rw [← Finset.mul_sum, hm]
  · intro ω
    exact le_trans (mul_le_mul_of_nonneg_left (hφ ω) hc)
      (le_of_eq (tally_smul F C c V ω).symm)
  · intro ω
    exact le_trans (mul_le_mul_of_nonneg_left (hψ ω) hc)
      (le_of_eq (tally_smul F C c R ω).symm)

theorem duo_sum {Ω A ι : Type} [Fintype A] {F : Finset (Ω → Bool)} {C : Ω → Finset A}
    (s : Finset ι) (m : ι → ℝ) (φ ψ : ι → Ω → ℝ)
    (h : ∀ i ∈ s, Duo F C (m i) (φ i) (ψ i)) :
    Duo F C (∑ i ∈ s, m i) (fun ω => ∑ i ∈ s, φ i ω) (fun ω => ∑ i ∈ s, ψ i ω) := by
  have dec : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
  have key : ∀ z : Finset ι, (∀ i ∈ z, Duo F C (m i) (φ i) (ψ i)) →
      Duo F C (∑ i ∈ z, m i) (fun ω => ∑ i ∈ z, φ i ω)
        (fun ω => ∑ i ∈ z, ψ i ω) := by
    intro z
    refine Finset.induction_on z ?_ ?_
    · intro _
      simp only [Finset.sum_empty]
      exact duo_of_plan plan_zero
    · intro i w hi ih hw
      have h1 : Duo F C (m i) (φ i) (ψ i) := hw i (Finset.mem_insert_self i w)
      have h2 : Duo F C (∑ j ∈ w, m j) (fun ω => ∑ j ∈ w, φ j ω)
          (fun ω => ∑ j ∈ w, ψ j ω) :=
        ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
      simp only [Finset.sum_insert hi]
      exact duo_add h1 h2
  exact key s h

/-- A single question in either orientation with two decoders. -/
theorem duo_single {Ω A : Type} [Fintype A] {F : Finset (Ω → Bool)} (hF : Represents F)
    (C : Ω → Finset A) (g : Ω → Bool) (d w : Bool → A → ℝ) (hd : ∀ b, Simplex (d b))
    (hw : ∀ b, Simplex (w b)) :
    Duo F C 1 (fun ω => hit (d (g ω)) (C ω)) (fun ω => hit (w (g ω)) (C ω)) := by
  have dec : DecidableEq (Ω → Bool) := fun a b => Classical.propDecidable (a = b)
  have hval : ∀ (g' : Ω → Bool) (d' : Bool → A → ℝ), (∀ b, Simplex (d' b)) →
      Valid F (fun f => if f = g' then 1 else 0)
        (fun f b a => if f = g' then d' b a else 0) := by
    intro g' d' hd'
    refine ⟨?_, ?_⟩
    · intro f _ b a
      show 0 ≤ (if f = g' then d' b a else 0)
      by_cases hfg : f = g'
      · exact le_trans ((hd' b).1 a) (le_of_eq (if_pos hfg).symm)
      · exact le_of_eq (if_neg hfg).symm
    · intro f _ b
      show (∑ a, (if f = g' then d' b a else 0)) = if f = g' then 1 else 0
      by_cases hfg : f = g'
      · simp only [if_pos hfg]
        exact (hd' b).2
      · simp [hfg]
  have htal : ∀ (g' : Ω → Bool) (d' : Bool → A → ℝ), g' ∈ F → ∀ ω,
      hit (d' (g' ω)) (C ω) ≤
        tally F C (fun f b a => if f = g' then d' b a else 0) ω := by
    intro g' d' hg' ω
    have e : (∑ f ∈ F, hit (fun a => if f = g' then d' (f ω) a else 0) (C ω)) =
        hit (d' (g' ω)) (C ω) := by
      rw [Finset.sum_eq_single g']
      · simp
      · intro f _ hf
        simp [hit, hf]
      · intro hn
        exact absurd hg' hn
    exact e.ge
  have hsum : ∀ g' ∈ F, (∑ f ∈ F, (if f = g' then (1 : ℝ) else 0)) = 1 := by
    intro g' hg'
    have e : (∑ f ∈ F, (if f = g' then (1 : ℝ) else 0)) =
        (if g' = g' then (1 : ℝ) else 0) :=
      Finset.sum_eq_single g' (fun f _ hf => if_neg hf) (fun hn => absurd hg' hn)
    exact e.trans (if_pos rfl)
  have core : ∀ (g' : Ω → Bool) (d' w' : Bool → A → ℝ), g' ∈ F →
      (∀ b, Simplex (d' b)) → (∀ b, Simplex (w' b)) →
      Duo F C 1 (fun ω => hit (d' (g' ω)) (C ω)) (fun ω => hit (w' (g' ω)) (C ω)) := by
    intro g' d' w' hg' hd' hw'
    exact ⟨fun f => if f = g' then 1 else 0,
      fun f b a => if f = g' then d' b a else 0,
      fun f b a => if f = g' then w' b a else 0, hval g' d' hd', hval g' w' hw',
      hsum g' hg', htal g' d' hg', htal g' w' hg'⟩
  by_cases hg : g ∈ F
  · exact core g d w hg hd hw
  · have hg' : (fun ω => not (g ω)) ∈ F := by
      refine Classical.byContradiction (fun hn => ?_)
      exact hg ((hF g).2 hn)
    have h := core (fun ω => not (g ω)) (fun b => d (not b)) (fun b => w (not b)) hg'
      (fun b => hd (not b)) (fun b => hw (not b))
    simpa using h

/-- Ask whether a draw from μ is acceptable, with fallback u or w on no. -/
theorem duo_follow {Ω A : Type} [Fintype A] [DecidableEq A] {F : Finset (Ω → Bool)}
    (hF : Represents F) (C : Ω → Finset A) (μ : A → ℝ) (hμ : Simplex μ)
    (u w : A → ℝ) (hu : Simplex u) (hw : Simplex w) :
    Duo F C 1 (fun ω => hit μ (C ω) + (1 - hit μ (C ω)) * hit u (C ω))
      (fun ω => hit μ (C ω) + (1 - hit μ (C ω)) * hit w (C ω)) := by
  have h : ∀ a ∈ (Finset.univ : Finset A),
      Duo F C (μ a * 1)
        (fun ω => μ a * (if a ∈ C ω then (1 : ℝ) else hit u (C ω)))
        (fun ω => μ a * (if a ∈ C ω then (1 : ℝ) else hit w (C ω))) := by
    intro a _
    have hd : ∀ z : A → ℝ, Simplex z → ∀ b : Bool,
        Simplex (if b then point a else z) := by
      intro z hz b
      cases b
      · simpa using hz
      · simpa using point_simplex a
    have hs := duo_single hF C (fun ω => decide (a ∈ C ω))
      (fun b => if b then point a else u) (fun b => if b then point a else w)
      (hd u hu) (hd w hw)
    have hp : ∀ (z : A → ℝ) (ω : Ω), (if a ∈ C ω then (1 : ℝ) else hit z (C ω)) ≤
        hit (if decide (a ∈ C ω) then point a else z) (C ω) := by
      intro z ω
      by_cases ha : a ∈ C ω
      · simp [ha, hit_point ha]
      · simp [ha]
    have hs' : Duo F C 1 (fun ω => if a ∈ C ω then (1 : ℝ) else hit u (C ω))
        (fun ω => if a ∈ C ω then (1 : ℝ) else hit w (C ω)) :=
      duo_mono hs (hp u) (hp w)
    exact duo_smul (hμ.1 a) hs'
  have hsum : Duo F C (∑ a, μ a * 1)
      (fun ω => ∑ a, μ a * (if a ∈ C ω then (1 : ℝ) else hit u (C ω)))
      (fun ω => ∑ a, μ a * (if a ∈ C ω then (1 : ℝ) else hit w (C ω))) :=
    duo_sum Finset.univ (fun a => μ a * 1)
      (fun a ω => μ a * (if a ∈ C ω then (1 : ℝ) else hit u (C ω)))
      (fun a ω => μ a * (if a ∈ C ω then (1 : ℝ) else hit w (C ω))) h
  have hone : (∑ a, μ a * 1) = 1 := by
    simp only [mul_one]
    exact hμ.2
  rw [hone] at hsum
  exact duo_mono hsum
    (fun ω => le_of_eq (follow_value hμ (C ω) (hit u (C ω))).symm)
    (fun ω => le_of_eq (follow_value hμ (C ω) (hit w (C ω))).symm)

/-- The hybrid component. Its witness falls back to u, while its refit falls back to
    the other paid endpoint and recovers twice the unnormalized paid success. -/
theorem refit_component {Ω A : Type} [Fintype A] [DecidableEq A] {F : Finset (Ω → Bool)}
    (hF : Represents F) (C : Ω → Finset A) {p : (Ω → Bool) → ℝ} {u : A → ℝ}
    {v : (Ω → Bool) → Bool → A → ℝ} (hp : ∀ f ∈ F, 0 ≤ p f) (hu : Simplex u)
    (hv : Decoder F v) (hq : (1 / 2 : ℝ) = ∑ f ∈ F, p f) :
    Duo F C 1 (fun ω => hit (marginal F p v) (C ω) +
        (1 - hit (marginal F p v) (C ω)) * hit u (C ω))
      (fun ω => 2 * paid F C p v ω) := by
  have h : ∀ f ∈ F, Duo F C (p f * (1 + 1))
      (fun ω => p f * ((hit (v f true) (C ω) +
          (1 - hit (v f true) (C ω)) * hit u (C ω)) +
        (hit (v f false) (C ω) + (1 - hit (v f false) (C ω)) * hit u (C ω))))
      (fun ω => p f * ((hit (v f true) (C ω) +
          (1 - hit (v f true) (C ω)) * hit (v f false) (C ω)) +
        (hit (v f false) (C ω) +
          (1 - hit (v f false) (C ω)) * hit (v f true) (C ω)))) := by
    intro f hf
    have h1 := duo_follow hF C (v f true) (hv f hf true) u (v f false) hu (hv f hf false)
    have h2 := duo_follow hF C (v f false) (hv f hf false) u (v f true) hu (hv f hf true)
    exact duo_smul (hp f hf) (duo_add h1 h2)
  have hsum : Duo F C (∑ f ∈ F, p f * (1 + 1))
      (fun ω => ∑ f ∈ F, p f * ((hit (v f true) (C ω) +
          (1 - hit (v f true) (C ω)) * hit u (C ω)) +
        (hit (v f false) (C ω) + (1 - hit (v f false) (C ω)) * hit u (C ω))))
      (fun ω => ∑ f ∈ F, p f * ((hit (v f true) (C ω) +
          (1 - hit (v f true) (C ω)) * hit (v f false) (C ω)) +
        (hit (v f false) (C ω) +
          (1 - hit (v f false) (C ω)) * hit (v f true) (C ω)))) :=
    duo_sum F (fun f => p f * (1 + 1))
      (fun f ω => p f * ((hit (v f true) (C ω) +
          (1 - hit (v f true) (C ω)) * hit u (C ω)) +
        (hit (v f false) (C ω) + (1 - hit (v f false) (C ω)) * hit u (C ω))))
      (fun f ω => p f * ((hit (v f true) (C ω) +
          (1 - hit (v f true) (C ω)) * hit (v f false) (C ω)) +
        (hit (v f false) (C ω) +
          (1 - hit (v f false) (C ω)) * hit (v f true) (C ω)))) h
  have hone : (∑ f ∈ F, p f * (1 + 1)) = 1 := by
    rw [← Finset.sum_mul, ← hq]
    linarith
  rw [hone] at hsum
  refine duo_mono hsum ?_ ?_
  · intro ω
    have e : (∑ f ∈ F, p f * ((hit (v f true) (C ω) +
          (1 - hit (v f true) (C ω)) * hit u (C ω)) +
        (hit (v f false) (C ω) + (1 - hit (v f false) (C ω)) * hit u (C ω)))) =
        (1 - hit u (C ω)) *
          (∑ f ∈ F, p f * (hit (v f true) (C ω) + hit (v f false) (C ω))) +
        2 * hit u (C ω) * (∑ f ∈ F, p f) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      linarith
    show hit (marginal F p v) (C ω) + (1 - hit (marginal F p v) (C ω)) * hit u (C ω) ≤
      ∑ f ∈ F, p f * ((hit (v f true) (C ω) +
          (1 - hit (v f true) (C ω)) * hit u (C ω)) +
        (hit (v f false) (C ω) + (1 - hit (v f false) (C ω)) * hit u (C ω)))
    rw [e, hit_marginal F p v (C ω), ← hq]
    linarith
  · intro ω
    show 2 * paid F C p v ω ≤ ∑ f ∈ F, p f * ((hit (v f true) (C ω) +
          (1 - hit (v f true) (C ω)) * hit (v f false) (C ω)) +
        (hit (v f false) (C ω) +
          (1 - hit (v f false) (C ω)) * hit (v f true) (C ω)))
    unfold paid
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f hf
    have h1 := hit_nonneg (hv f hf true) (C ω)
    have h2 := hit_nonneg (hv f hf false) (C ω)
    have h3 := hit_le_one (hv f hf true) (C ω)
    have h4 := hit_le_one (hv f hf false) (C ω)
    have k1 := mul_nonneg h1 (sub_nonneg.2 h4)
    have k2 := mul_nonneg h2 (sub_nonneg.2 h3)
    have key : 2 * hit (v f (f ω)) (C ω) ≤ (hit (v f true) (C ω) +
          (1 - hit (v f true) (C ω)) * hit (v f false) (C ω)) +
        (hit (v f false) (C ω) +
          (1 - hit (v f false) (C ω)) * hit (v f true) (C ω)) := by
      cases hb : f ω <;> linarith
    have e1 : 2 * (p f * hit (v f (f ω)) (C ω)) = p f * (2 * hit (v f (f ω)) (C ω)) := by
      linarith
    exact le_trans (le_of_eq e1) (mul_le_mul_of_nonneg_left key (hp f hf))

/-- The strict three component design, unnormalized to total mass 6-2t. The part lR has
    mass 5-2t and can be refitted to the paid decoder of a rate one half optimum. -/
theorem exists_design {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y : ℝ}
    (adm : Admissible F C t x y) :
    ∃ (N : ℝ) (u : A → ℝ) (B : Ω → ℝ) (l₁ lR : (Ω → Bool) → ℝ)
      (V R : (Ω → Bool) → Bool → A → ℝ),
      8 * t - 4 * (t * t) < N ∧ Simplex u ∧ (∀ ω, t ≤ 1 / 2 * hit u (C ω) + B ω) ∧
      (∀ f ∈ F, 0 ≤ l₁ f) ∧ (∀ f ∈ F, 0 ≤ lR f) ∧ ((∑ f ∈ F, l₁ f) = 1) ∧
      ((∑ f ∈ F, lR f) = 5 - 2 * t) ∧ Valid F (fun f => l₁ f + lR f) V ∧
      Valid F lR R ∧ (∀ ω, N ≤ tally F C V ω) ∧
      ∀ ω, 2 * (5 - 2 * t) * B ω ≤ tally F C R ω := by
  obtain ⟨p, u, v, hp, _hle, hu, hv, hs, hq⟩ := adm.rate.1
  have hΩ : Nonempty Ω := adm.states
  have ht0 : 0 ≤ t := adm.target_nonneg
  have ht1 : t < 1 := by
    have h1 := (free_bounds adm).2
    have h2 := adm.below
    linarith
  have hW : 0 < 6 - 2 * t := by linarith
  have h3 : 0 < 3 - 2 * t := by linarith
  have h2nn : (0 : ℝ) ≤ 2 := zero_le_two
  have h3nn : 0 ≤ 2 * (3 - 2 * t) := by linarith
  have hB := half_score hq hs
  obtain ⟨S₁, P₁, hS₁⟩ := independent_plan adm.questions adm.acceptable hu
  obtain ⟨l₁, V₁, hV₁, hl₁, hm₁, hφ₁⟩ := P₁
  have hVa : Valid F l₁ V₁ := ⟨hV₁, hl₁⟩
  have D₂ := refit_component adm.questions C hp hu hv hq
  have D₃ : Duo F C (∑ f ∈ F, p f) (paid F C p v) (paid F C p v) :=
    duo_of_plan (plan_paid hp hv)
  have Q₂ : Duo F C (2 * 1) (fun ω => 2 * (hit (marginal F p v) (C ω) +
      (1 - hit (marginal F p v) (C ω)) * hit u (C ω)))
      (fun ω => 2 * (2 * paid F C p v ω)) := duo_smul h2nn D₂
  have Q₃ : Duo F C (2 * (3 - 2 * t) * ∑ f ∈ F, p f)
      (fun ω => 2 * (3 - 2 * t) * paid F C p v ω)
      (fun ω => 2 * (3 - 2 * t) * paid F C p v ω) := duo_smul h3nn D₃
  obtain ⟨lR, V₂, R, hV₂, hR, hmR, hφ₂, hψ⟩ := duo_add Q₂ Q₃
  have hRm : (∑ f ∈ F, lR f) = 5 - 2 * t := by
    rw [hmR, ← hq]
    linarith
  have hmass : (∑ f ∈ F, (l₁ f + lR f)) = 6 - 2 * t := by
    rw [Finset.sum_add_distrib, hm₁, hRm]
    linarith
  have h₁ := valid_nonneg hVa
  have h₂ := valid_nonneg hV₂
  have hL0 : ∀ f ∈ F, 0 ≤ l₁ f + lR f := fun f hf => add_nonneg (h₁ f hf) (h₂ f hf)
  have hVs : Valid F (fun f => l₁ f + lR f) (fun f b a => V₁ f b a + V₂ f b a) :=
    valid_add hVa hV₂
  have base : ∀ ω, (8 * t - 4 * (t * t) ≤ tally F C V₁ ω + tally F C V₂ ω) ∧
      (hit u (C ω) < 1 → 8 * t - 4 * (t * t) < tally F C V₁ ω + tally F C V₂ ω) := by
    intro ω
    have k1 := hS₁ ω
    have k0 : paid F C p v ω ≤ hit (marginal F p v) (C ω) := paid_le_marginal hp hv ω
    have k2 := design_algebra ht1.le (hit_le_one hu (C ω)) (hB ω) k0
    have k3 : S₁ ω ≤ tally F C V₁ ω := hφ₁ ω
    have k4 : 2 * (hit (marginal F p v) (C ω) +
        (1 - hit (marginal F p v) (C ω)) * hit u (C ω)) +
        2 * (3 - 2 * t) * paid F C p v ω ≤ tally F C V₂ ω := hφ₂ ω
    refine ⟨?_, fun h => ?_⟩
    · have k5 := k1.1
      linarith
    · have k5 := k1.2 h
      linarith
  have hg0 : 0 ≤ 8 * t - 4 * (t * t) := by
    have h := mul_nonneg ht0 (sub_nonneg.2 ht1.le)
    linarith
  have hstrict : ∀ ω, Or (8 * t - 4 * (t * t) < tally F C V₁ ω + tally F C V₂ ω)
      (8 * t - 4 * (t * t) < (6 - 2 * t) * hit u (C ω)) := by
    intro ω
    by_cases h : hit u (C ω) < 1
    · exact Or.inl ((base ω).2 h)
    · refine Or.inr ?_
      have k1 := mul_nonneg hW.le (sub_nonneg.2 (not_lt.1 h))
      have k2 := mul_pos (sub_pos.2 ht1) h3
      linarith
  obtain ⟨ε, hε0, hε1, G, hG, hGS⟩ :=
    finite_gap (fun ω => tally F C V₁ ω + tally F C V₂ ω)
      (fun ω => (6 - 2 * t) * hit u (C ω)) hg0
      (fun ω => mul_nonneg hW.le (hit_nonneg hu (C ω))) (fun ω => (base ω).1) hstrict
  refine ⟨G, u, paid F C p v, l₁, lR,
    fun f b a => (1 - ε) * (V₁ f b a + V₂ f b a) + ε * ((l₁ f + lR f) * u a), R,
    hG, hu, hB, h₁, h₂, hm₁, hRm, ?_, hR, ?_, ?_⟩
  · exact valid_mix hε0.le hε1 hVs (valid_const hL0 hu)
  · intro ω
    have e1 := tally_mix F C (1 - ε) ε (fun f b a => V₁ f b a + V₂ f b a)
      (fun f _ a => (l₁ f + lR f) * u a) ω
    have e2 := tally_add F C V₁ V₂ ω
    have e3 : tally F C (fun f _ a => (l₁ f + lR f) * u a) ω =
        (6 - 2 * t) * hit u (C ω) := by
      rw [← hmass]
      exact tally_const F C (fun f => l₁ f + lR f) u ω
    rw [e2, e3] at e1
    exact le_trans (hGS ω) (le_of_eq e1.symm)
  · intro ω
    have h : 2 * (2 * paid F C p v ω) + 2 * (3 - 2 * t) * paid F C p v ω ≤
        tally F C R ω := hψ ω
    linarith

/-- Normalize two unpaid components, including the case of zero unpaid mass. -/
theorem mix_unpaid {A : Type} [Fintype A] {u z : A → ℝ} (hu : Simplex u)
    (hz : Simplex z) {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) :
    ∃ w : A → ℝ, Simplex w ∧
      ∀ D : Finset A, (m + k) * hit w D = m * hit u D + k * hit z D := by
  by_cases h0 : m + k = 0
  · have h1 : m = 0 := by linarith
    have h2 : k = 0 := by linarith
    refine ⟨u, hu, ?_⟩
    intro D
    rw [h1, h2]
    linarith
  · obtain ⟨i, hn, hi⟩ : ∃ i : ℝ, 0 ≤ i ∧ (m + k) * i = 1 :=
      ⟨Inv.inv (m + k), inv_nonneg.2 (add_nonneg hm hk), mul_inv_cancel₀ h0⟩
    refine ⟨fun a => i * m * u a + i * k * z a, ⟨fun a => ?_, ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg (mul_nonneg hn hm) (hu.1 a))
        (mul_nonneg (mul_nonneg hn hk) (hz.1 a))
    · show (∑ a, (i * m * u a + i * k * z a)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu.2, hz.2]
      have e1 : i * m * 1 + i * k * 1 = (m + k) * i := by linarith
      exact e1.trans hi
    · intro D
      have e := hit_mix (i * m) (i * k) u z D
      have e1 : (m + k) * (i * m * hit u D + i * k * hit z D) =
          ((m + k) * i) * (m * hit u D + k * hit z D) := by linarith
      show (m + k) * hit (fun a => i * m * u a + i * k * z a) D =
        m * hit u D + k * hit z D
      rw [e, e1, hi, one_mul]

/-- Mixing the design with a full optimum gives an eligible lottery, and buying only
    the reusable part and a thinned part of the optimum meets the target. -/
theorem exists_reuse {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y : ℝ}
    (adm : Admissible F C t x y) :
    ∃ N : ℝ, 8 * t - 4 * (t * t) < N ∧ ∀ c s η : ℝ, 0 ≤ c →
      2 * (c * (5 - 2 * t)) ≤ 1 → c * ((6 - 2 * t) * y - N) ≤ η → 0 ≤ s → s ≤ 1 →
      s * (y - x) = t - x →
      c * (5 - 2 * t) + (1 - 2 * (c * (5 - 2 * t))) * s ∈ ThinnedSet F C t y η := by
  have id1 : ∀ c t : ℝ, c * (1 + (5 - 2 * t)) + (1 - c * (6 - 2 * t)) * 1 = 1 := by
    intro c t
    linarith
  have id2 : ∀ c a y n : ℝ, (1 - c * a) * y = y - c * (a * y - n) - c * n := by
    intro c a y n
    linarith
  have id3 : ∀ m s : ℝ, 1 - (m + (1 - 2 * m) * s) = m + (1 - 2 * m) * (1 - s) := by
    intro m s
    linarith
  have id4 : ∀ c a b : ℝ, 2 * (c * a) * b = c * (2 * a * b) := by
    intro c a b
    linarith
  have id5 : ∀ s x y : ℝ, (1 - s) * x + s * y = x + s * (y - x) := by
    intro s x y
    linarith
  have id6 : ∀ a s x y : ℝ, a * (1 - s) * x + a * s * y = a * ((1 - s) * x + s * y) := by
    intro a s x y
    linarith
  have id7 : ∀ x t : ℝ, x + (t - x) = t := by
    intro x t
    linarith
  obtain ⟨N, u, B, l₁, lR, V, R, hN, hu, hB, h₁, h₂, hm₁, hmR, hV, hR, hVN, hRB⟩ :=
    exists_design adm
  obtain ⟨z, hz, hzx⟩ := adm.free.1
  obtain ⟨l, v, hl, hv, hvy⟩ := adm.full.1
  obtain ⟨ω₀⟩ := adm.states
  obtain ⟨a₀, _ha₀⟩ := adm.acceptable ω₀
  have ht1 : t ≤ 1 := adm.target_le_one
  refine ⟨N, hN, ?_⟩
  intro c s η hc hhalf hloss hs0 hs1 hs
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = c * (5 - 2 * t) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = (1 - 2 * (c * (5 - 2 * t))) * s := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (1 - 2 * (c * (5 - 2 * t))) * (1 - s) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 - c * (6 - 2 * t) := ⟨_, rfl⟩
  have h52 : 0 ≤ 5 - 2 * t := by linarith
  have h42 : 0 ≤ 4 - 2 * t := by linarith
  have hr0 : 0 ≤ 1 - 2 * (c * (5 - 2 * t)) := sub_nonneg.2 hhalf
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact mul_nonneg hc h52
  have hj0 : 0 ≤ j := by
    rw [hj]
    exact mul_nonneg hr0 hs0
  have hk0 : 0 ≤ k := by
    rw [hk]
    exact mul_nonneg hr0 (sub_nonneg.2 hs1)
  have hje : j ≤ e := by
    have a1 := mul_nonneg hr0 (sub_nonneg.2 hs1)
    have a2 := mul_nonneg hc h42
    rw [hj, he]
    linarith
  have he0 : 0 ≤ e := le_trans hj0 hje
  have hVL : Valid F (fun f => c * (l₁ f + lR f) + e * l f)
      (fun f b a => c * V f b a + e * (l f * v f b a)) :=
    valid_add (valid_smul hc hV) (valid_smul he0 (valid_paid hl.1 hv))
  have hVP : Valid F (fun f => c * lR f + j * l f)
      (fun f b a => c * R f b a + j * (l f * v f b a)) :=
    valid_add (valid_smul hc hR) (valid_smul hj0 (valid_paid hl.1 hv))
  obtain ⟨w', hw', hwt⟩ := valid_realize a₀ hVL C
  obtain ⟨v', hv', hvt⟩ := valid_realize a₀ hVP C
  obtain ⟨w, hw, hwD⟩ := mix_unpaid hu hz hm0 hk0
  have hLsum : (∑ f ∈ F, (c * (l₁ f + lR f) + e * l f)) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, hm₁, hmR, hl.2, he]
    exact id1 c t
  have hPsum : (∑ f ∈ F, (c * lR f + j * l f)) = c * (5 - 2 * t) + j := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmR, hl.2, mul_one]
  have hqeq : c * (5 - 2 * t) + (1 - 2 * (c * (5 - 2 * t))) * s =
      ∑ f ∈ F, (c * lR f + j * l f) := by
    rw [hPsum, hj]
  refine ⟨fun f => c * (l₁ f + lR f) + e * l f, fun f => c * lR f + j * l f, w, v',
    ⟨⟨valid_nonneg hVL, hLsum⟩, w', hw', ?_⟩, ?_, hw, hv', ?_, hqeq⟩
  · intro ω
    have h4 : paid F C (fun f => c * (l₁ f + lR f) + e * l f) w' ω =
        c * tally F C V ω + e * paid F C l v ω := by
      rw [← hwt ω, ← tally_paid F C l v ω]
      exact tally_mix F C c e V (fun f b a => l f * v f b a) ω
    show y - η ≤ paid F C (fun f => c * (l₁ f + lR f) + e * l f) w' ω
    rw [h4]
    have b1 := mul_le_mul_of_nonneg_left (hVN ω) hc
    have b2 := mul_le_mul_of_nonneg_left (hvy ω) he0
    have b3 : e * y = y - c * ((6 - 2 * t) * y - N) - c * N := by
      rw [he]
      exact id2 c (6 - 2 * t) y N
    linarith
  · intro f hf
    have a0 := hl.1 f hf
    have a1 := h₁ f hf
    have a2 := h₂ f hf
    refine ⟨add_nonneg (mul_nonneg hc a2) (mul_nonneg hj0 a0), ?_⟩
    show c * lR f + j * l f ≤ c * (l₁ f + lR f) + e * l f
    have b1 := mul_nonneg hc a1
    have b2 := mul_le_mul_of_nonneg_right hje a0
    linarith
  · intro ω
    have h3 : 1 - ∑ f ∈ F, (c * lR f + j * l f) = m + k := by
      rw [hPsum, hm, hj, hk]
      exact id3 (c * (5 - 2 * t)) s
    have h4 : paid F C (fun f => c * lR f + j * l f) v' ω =
        c * tally F C R ω + j * paid F C l v ω := by
      rw [← hvt ω, ← tally_paid F C l v ω]
      exact tally_mix F C c j R (fun f b a => l f * v f b a) ω
    show t ≤ (1 - ∑ f ∈ F, (c * lR f + j * l f)) * hit w (C ω) +
      paid F C (fun f => c * lR f + j * l f) v' ω
    rw [h3, hwD (C ω), h4]
    have c0 := mul_le_mul_of_nonneg_left (hRB ω) hc
    have c1 : 2 * m * B ω ≤ c * tally F C R ω := by
      have e1 : 2 * m * B ω = c * (2 * (5 - 2 * t) * B ω) := by
        rw [hm]
        exact id4 c (5 - 2 * t) (B ω)
      exact le_trans (le_of_eq e1) c0
    have c2 := mul_le_mul_of_nonneg_left (hB ω) hm0
    have c3 := mul_le_mul_of_nonneg_left (hzx ω) hk0
    have c4 := mul_le_mul_of_nonneg_left (hvy ω) hj0
    have h5 : (1 - s) * x + s * y = t := by
      have e1 : (1 - s) * x + s * y = x + s * (y - x) := id5 s x y
      rw [e1, hs]
      exact id7 x t
    have c5 : k * x + j * y = (1 - 2 * m) * t := by
      rw [hk, hj, hm]
      have e1 : (1 - 2 * (c * (5 - 2 * t))) * (1 - s) * x +
          (1 - 2 * (c * (5 - 2 * t))) * s * y =
          (1 - 2 * (c * (5 - 2 * t))) * ((1 - s) * x + s * y) :=
        id6 (1 - 2 * (c * (5 - 2 * t))) s x y
      rw [e1, h5]
    linarith

theorem le_of_scaled {a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 12 * (b - a) = p + 84 * q) : a ≤ b := by
  linarith

/-- Stability inequality. In the source notation this is D ≤ 3(3/4-s)/(7s). -/
theorem stability_algebra {t x y s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : 2 * t / 3 ≤ x) (h2 : 2 * t - 1 ≤ x) (hs1 : s ≤ 3 / 4)
    (hs : s * (y - x) = t - x) :
    7 * s * ((6 - 2 * t) * y - (8 * t - 4 * (t * t))) ≤
      3 * (5 - 2 * t) * (3 / 4 - s) := by
  have hy : s * y = t - (1 - s) * x := by
    linarith
  have e0 : 7 * s * ((6 - 2 * t) * y - (8 * t - 4 * (t * t))) =
      7 * ((6 - 2 * t) * (s * y) - s * (8 * t - 4 * (t * t))) := by linarith
  rw [e0, hy]
  have w1 : 0 ≤ 6 - 2 * t := by linarith
  have w2 : 0 ≤ 1 - s := by linarith
  have w3 : 0 ≤ 3 / 4 - s := by linarith
  refine Or.elim (le_total t (3 / 4)) (fun h => ?_) (fun h => ?_)
  · have a1 : 0 ≤ 3 - 4 * t := by linarith
    have a2 : 0 ≤ 60 - 56 * t := by linarith
    have a3 : 0 ≤ 28 * t := by linarith
    have a4 : 0 ≤ x - 2 * t / 3 := by linarith
    have P1 : 0 ≤ (3 - 4 * t) * ((60 - 56 * t) * (3 / 4 - s) + 28 * t) :=
      mul_nonneg a1 (add_nonneg (mul_nonneg a2 w3) a3)
    have P2 : 0 ≤ (6 - 2 * t) * (1 - s) * (x - 2 * t / 3) :=
      mul_nonneg (mul_nonneg w1 w2) a4
    exact le_of_scaled P1 P2 (by linarith)
  · have a1 : 0 ≤ 4 * t - 3 := by linarith
    have a2 : 0 ≤ 36 * (3 / 4 - s) + 14 * (1 - t) := by linarith
    have a4 : 0 ≤ x - (2 * t - 1) := by linarith
    have a5 : 0 ≤ 3 * (4 * t - 3) := by linarith
    have P1 : 0 ≤ 3 * (4 * t - 3) * (36 * (3 / 4 - s) + 14 * (1 - t)) :=
      mul_nonneg a5 a2
    have P2 : 0 ≤ (6 - 2 * t) * (1 - s) * (x - (2 * t - 1)) :=
      mul_nonneg (mul_nonneg w1 w2) a4
    exact le_of_scaled P1 P2 (by linarith)

theorem pos_mul_cancel {a b : ℝ} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := by
  by_cases hb : 0 ≤ b
  · exact hb
  · have h1 := mul_pos ha (neg_pos.2 (not_le.1 hb))
    rw [mul_neg] at h1
    linarith

theorem three_term {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : 3 * a + b + 3 * c = 0) : False := by
  linarith

/-- Optimization over the distance 3/4-s, with r the root in the frontier. -/
theorem frontier_algebra {s m η r : ℝ} (hη : 0 ≤ η) (hs : 1 / 2 < s) (hs1 : s < 3 / 4)
    (hr : 6 * (r * r) = 21 * η + 98 * (η * η)) (hm : 7 * s * η < 3 * (3 / 4 - s) * m) :
    m + (1 - 2 * m) * s < 3 / 4 + 14 * η / 3 - r := by
  have ha : 0 < 1 + 14 * η / 3 := by linarith
  have e0 : (21 * η + 98 * (η * η) - 6 * (r * r)) / 24 = 0 := by
    rw [hr, sub_self, zero_div]
  have e1 : (1 + 14 * η / 3) *
      ((1 + 14 * η / 3) * ((3 / 4 - s) * (3 / 4 - s)) - r * (3 / 4 - s) + 7 * η / 8) =
      ((1 + 14 * η / 3) * (3 / 4 - s) - r / 2) * ((1 + 14 * η / 3) * (3 / 4 - s) - r / 2) +
        (21 * η + 98 * (η * η) - 6 * (r * r)) / 24 := by linarith
  have h1 : 0 ≤ (1 + 14 * η / 3) *
      ((1 + 14 * η / 3) * ((3 / 4 - s) * (3 / 4 - s)) - r * (3 / 4 - s) + 7 * η / 8) := by
    rw [e1, e0, add_zero]
    exact mul_self_nonneg _
  have h2 := pos_mul_cancel ha h1
  by_cases h : m + (1 - 2 * m) * s < 3 / 4 + 14 * η / 3 - r
  · exact h
  · have b1 : 0 < 2 * s - 1 := by linarith
    have b2 : 0 ≤ 3 / 4 - s := by linarith
    have P1 : 0 < (2 * s - 1) * (3 * (3 / 4 - s) * m - 7 * s * η) :=
      mul_pos b1 (sub_pos.2 hm)
    have P2 : 0 ≤ (3 / 4 - s) * (m + (1 - 2 * m) * s - (3 / 4 + 14 * η / 3 - r)) :=
      mul_nonneg b2 (sub_nonneg.2 (not_lt.1 h))
    exact (three_term P2 P1 h2 (by linarith)).elim

theorem root_lt {η r : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 10000)
    (hr : 6 * (r * r) = 21 * η + 98 * (η * η)) : r < 1 / 4 := by
  have h10 : 10000 * η ≤ 1 := by linarith
  have h2 := mul_nonneg hη0 (sub_nonneg.2 h10)
  by_cases h : r < 1 / 4
  · exact h
  · have h3 : 0 ≤ 4 * r - 1 := by
      have h4 := not_lt.1 h
      linarith
    have h5 := mul_nonneg h3 h3
    linarith

theorem rate_exists {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y : ℝ}
    (adm : Admissible F C t x y) :
    ∃ s : ℝ, s * (y - x) = t - x ∧ 0 ≤ s ∧ s < 3 / 4 := by
  have hb := adm.below
  have ha := adm.above
  have key := rate_gap adm
  have hxy : 0 < y - x := by linarith
  have htx : 0 ≤ t - x := by linarith
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s * (y - x) = t - x ∧ 0 ≤ s :=
    ⟨(t - x) * Inv.inv (y - x), by rw [mul_assoc, inv_mul_cancel₀ hxy.ne', mul_one],
      mul_nonneg htx (inv_nonneg.2 hxy.le)⟩
  refine ⟨s, hs, hs0, ?_⟩
  by_cases h : s < 3 / 4
  · exact h
  · have h' := mul_nonneg (sub_nonneg.2 (not_lt.1 h)) hxy.le
    rw [sub_mul, hs] at h'
    linarith

/-- For positive slack at most 10^(-4), some eligible thinned policy buys with
    probability strictly below the frontier T(η). -/
theorem frontier_exists_lt {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y η r : ℝ}
    (adm : Admissible F C t x y) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10000)
    (hr : r * r = 7 * η / 2 * (1 + 14 * η / 3)) :
    ∃ q : ℝ, q ∈ ThinnedSet F C t y η ∧ q < 3 / 4 + 14 * η / 3 - r := by
  have id1 : ∀ a i : ℝ, 1 / 2 * i * a = 1 / 2 * (a * i) := by
    intro a i
    linarith
  have id2 : ∀ a i z : ℝ, 1 / 2 * i * (2 * a * z) = a * i * z := by
    intro a i z
    linarith
  have id3 : ∀ a i z : ℝ, 2 * (z * i * a) = 2 * a * z * i := by
    intro a i z
    linarith
  have id4 : ∀ a i z : ℝ, z * i * a = z * (a * i) := by
    intro a i z
    linarith
  have id5 : ∀ m s : ℝ, (1 - 2 * m) * (1 / 2 - s) = 1 / 2 - (m + (1 - 2 * m) * s) := by
    intro m s
    linarith
  have id6 : ∀ s a b n : ℝ, 7 * s * (n - b) = 7 * s * (a - b) - 7 * s * (a - n) := by
    intro s a b n
    linarith
  have id7 : ∀ a b s i z : ℝ, (3 * a * (3 / 4 - s) - 7 * s * b) * (z * i) =
      3 * (3 / 4 - s) * (z * i * a) - 7 * s * z * (b * i) := by
    intro a b s i z
    linarith
  obtain ⟨s, hs, hs0, hs34⟩ := rate_exists adm
  obtain ⟨N, hN, reuse⟩ := exists_reuse adm
  have hb := free_bounds adm
  have ht0 : 0 ≤ t := adm.target_nonneg
  have ht1 : t ≤ 1 := adm.target_le_one
  have h5 : 0 < 5 - 2 * t := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hr6 : 6 * (r * r) = 21 * η + 98 * (η * η) := by
    rw [hr]
    linarith
  have hr4 := root_lt hη0.le hη1 hr6
  have hT : 1 / 2 < 3 / 4 + 14 * η / 3 - r := by linarith
  by_cases hcase : (6 - 2 * t) * y - N ≤ 2 * (5 - 2 * t) * η
  · obtain ⟨i, hi0, hi⟩ : ∃ i : ℝ, 0 < i ∧ (5 - 2 * t) * i = 1 :=
      ⟨Inv.inv (5 - 2 * t), inv_pos.2 h5, mul_inv_cancel₀ h5.ne'⟩
    have hc0 : 0 ≤ 1 / 2 * i := by linarith
    have e1 : 1 / 2 * i * (5 - 2 * t) = 1 / 2 := by
      have e0 : 1 / 2 * i * (5 - 2 * t) = 1 / 2 * ((5 - 2 * t) * i) := id1 (5 - 2 * t) i
      rw [e0, hi, mul_one]
    have hhalf : 2 * (1 / 2 * i * (5 - 2 * t)) ≤ 1 := by
      rw [e1]
      linarith
    have hloss : 1 / 2 * i * ((6 - 2 * t) * y - N) ≤ η := by
      have a1 : 1 / 2 * i * ((6 - 2 * t) * y - N) ≤ 1 / 2 * i * (2 * (5 - 2 * t) * η) :=
        mul_le_mul_of_nonneg_left hcase hc0
      have a2 : 1 / 2 * i * (2 * (5 - 2 * t) * η) = ((5 - 2 * t) * i) * η :=
        id2 (5 - 2 * t) i η
      have a3 : ((5 - 2 * t) * i) * η = η := by rw [hi, one_mul]
      exact le_trans a1 (le_of_eq (a2.trans a3))
    have hmem := reuse (1 / 2 * i) s η hc0 hhalf hloss hs0 hs1 hs
    have e2 : 1 / 2 * i * (5 - 2 * t) + (1 - 2 * (1 / 2 * i * (5 - 2 * t))) * s =
        1 / 2 := by
      rw [e1]
      linarith
    rw [e2] at hmem
    exact ⟨1 / 2, hmem, hT⟩
  · have hE : 2 * (5 - 2 * t) * η < (6 - 2 * t) * y - N := not_le.1 hcase
    have h10 : 0 < 2 * (5 - 2 * t) := by linarith
    have hE0 : 0 < (6 - 2 * t) * y - N := lt_trans (mul_pos h10 hη0) hE
    obtain ⟨i, hi0, hi⟩ : ∃ i : ℝ, 0 < i ∧ ((6 - 2 * t) * y - N) * i = 1 :=
      ⟨Inv.inv ((6 - 2 * t) * y - N), inv_pos.2 hE0, mul_inv_cancel₀ hE0.ne'⟩
    have hc0 : 0 < η * i := mul_pos hη0 hi0
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = η * i * (5 - 2 * t) := ⟨_, rfl⟩
    have hhalf : 2 * m ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hE.le hi0.le
      rw [hi] at h
      have e1 : 2 * m = 2 * (5 - 2 * t) * η * i := by
        rw [hm]
        exact id3 (5 - 2 * t) i η
      exact le_trans (le_of_eq e1) h
    have hloss : η * i * ((6 - 2 * t) * y - N) ≤ η := by
      apply le_of_eq
      have e1 : η * i * ((6 - 2 * t) * y - N) = η * (((6 - 2 * t) * y - N) * i) :=
        id4 ((6 - 2 * t) * y - N) i η
      rw [e1, hi, mul_one]
    have hmem : m + (1 - 2 * m) * s ∈ ThinnedSet F C t y η := by
      rw [hm] at hhalf
      rw [hm]
      exact reuse (η * i) s η hc0.le hhalf hloss hs0 hs1 hs
    refine ⟨m + (1 - 2 * m) * s, hmem, ?_⟩
    by_cases hhs : s ≤ 1 / 2
    · have h := mul_nonneg (sub_nonneg.2 hhalf) (sub_nonneg.2 hhs)
      have e : (1 - 2 * m) * (1 / 2 - s) = 1 / 2 - (m + (1 - 2 * m) * s) := id5 m s
      rw [e] at h
      exact lt_of_le_of_lt (sub_nonneg.1 h) hT
    · have hs2 : 1 / 2 < s := not_le.1 hhs
      have h7 : 0 < 7 * s := by linarith
      have st := stability_algebra ht0 ht1 hb.1 hb.2 hs34.le hs
      have hlt : 7 * s * ((6 - 2 * t) * y - N) < 3 * (5 - 2 * t) * (3 / 4 - s) := by
        refine lt_of_lt_of_le ?_ st
        have h := mul_pos h7 (sub_pos.2 hN)
        have e : 7 * s * (N - (8 * t - 4 * (t * t))) =
            7 * s * ((6 - 2 * t) * y - (8 * t - 4 * (t * t))) -
              7 * s * ((6 - 2 * t) * y - N) :=
          id6 s ((6 - 2 * t) * y) (8 * t - 4 * (t * t)) N
        rw [e] at h
        exact sub_pos.1 h
      have h := mul_pos (sub_pos.2 hlt) hc0
      have e3 : (3 * (5 - 2 * t) * (3 / 4 - s) - 7 * s * ((6 - 2 * t) * y - N)) *
          (η * i) = 3 * (3 / 4 - s) * (η * i * (5 - 2 * t)) -
            7 * s * η * (((6 - 2 * t) * y - N) * i) :=
        id7 (5 - 2 * t) ((6 - 2 * t) * y - N) s i η
      rw [e3, hi, mul_one, ← hm] at h
      exact frontier_algebra hη0.le hs2 hs34 hr6 (sub_pos.1 h)

/-- Upper half of proposition (2) with finite nonattainment. For every finite admissible
    instance and 0 ≤ η ≤ 10^(-4), the refitted rate is strictly below
    T(η) = 3/4 + 14η/3 - r, where r is the nonnegative root of (7η/2)(1+14η/3). -/
theorem frontier_upper_bound {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y η r q : ℝ}
    (adm : Admissible F C t x y) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 10000) (_hr0 : 0 ≤ r)
    (hr : r * r = 7 * η / 2 * (1 + 14 * η / 3))
    (hq : IsLeast (ThinnedSet F C t y η) q) :
    1 / 2 ≤ q ∧ q < 3 / 4 + 14 * η / 3 - r := by
  refine ⟨thinned_ge_half adm hq.1, ?_⟩
  by_cases h : 0 < η
  · obtain ⟨q', hq', hlt⟩ := frontier_exists_lt adm h hη1 hr
    exact lt_of_le_of_lt (mem_lowerBounds.1 hq.2 _ hq') hlt
  · have h0 : η = 0 := le_antisymm (not_lt.1 h) hη0
    have hb := (thinned_rate_bounds adm hη0 hq).2
    have hr1 : r ≤ 0 := by
      by_cases h3 : r ≤ 0
      · exact h3
      · have h4 := mul_pos (not_le.1 h3) (not_le.1 h3)
        have e : r * r = 0 := by
          rw [hr, h0]
          simp
        rw [e] at h4
        exact absurd h4 (lt_irrefl 0)
    linarith

theorem root_compare {a b : ℝ} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  refine not_lt.1 (fun hn => ?_)
  have h1 := mul_pos (sub_pos.2 hn) (lt_of_le_of_lt hb hn)
  have h2 := mul_nonneg (sub_pos.2 hn).le hb
  linarith

/-- Analytic part of proposition (3). Here r is the root in T(η) = 3/4 + 14η/3 - r and
    b is the nonnegative root of 7η/2. The expansion 3/4 - b + 14η/3 exceeds T(η) by a
    nonnegative error of at most (7/3)ηb, which is of order η^(3/2). -/
theorem frontier_expansion {η r b : ℝ} (hη : 0 ≤ η) (hr0 : 0 ≤ r) (hb0 : 0 ≤ b)
    (hr : r * r = 7 * η / 2 * (1 + 14 * η / 3)) (hb : b * b = 7 * η / 2) :
    0 ≤ (3 / 4 - b + 14 * η / 3) - (3 / 4 + 14 * η / 3 - r) ∧
      (3 / 4 - b + 14 * η / 3) - (3 / 4 + 14 * η / 3 - r) ≤ 7 / 3 * η * b := by
  have h1 : b ≤ r := by
    refine root_compare hr0 ?_
    rw [hr, hb]
    have h := mul_nonneg hη hη
    linarith
  have h2 : r ≤ b * (1 + 7 * η / 3) := by
    have h0 : 0 ≤ 1 + 7 * η / 3 := by linarith
    refine root_compare (mul_nonneg hb0 h0) ?_
    have e : b * (1 + 7 * η / 3) * (b * (1 + 7 * η / 3)) =
        b * b * ((1 + 7 * η / 3) * (1 + 7 * η / 3)) := by linarith
    rw [e, hr, hb]
    have h := mul_nonneg hη (mul_nonneg hη hη)
    linarith
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

/-! Finite certificates. A prior on states bounds every unpaid law by its best single
action and every paid decoder by its best pair of actions. Conversely every lottery
over pairs is realized by membership questions. -/

/-- Some member of the pair a, b is acceptable. -/
noncomputable def cover {A : Type} [DecidableEq A] (a b : A) (D : Finset A) : ℝ :=
  if a ∈ D then 1 else if b ∈ D then 1 else 0

theorem cover_left {A : Type} [DecidableEq A] {a b : A} {D : Finset A} (h : a ∈ D) :
    cover a b D = 1 := by
  unfold cover
  rw [if_pos h]

theorem cover_right {A : Type} [DecidableEq A] {a b : A} {D : Finset A} (h : b ∈ D) :
    cover a b D = 1 := by
  unfold cover
  by_cases ha : a ∈ D
  · rw [if_pos ha]
  · rw [if_neg ha, if_pos h]

theorem cover_nonneg {A : Type} [DecidableEq A] (a b : A) (D : Finset A) :
    0 ≤ cover a b D := by
  by_cases ha : a ∈ D
  · rw [cover_left ha]
    exact zero_le_one
  · by_cases hb : b ∈ D
    · rw [cover_right hb]
      exact zero_le_one
    · unfold cover
      rw [if_neg ha, if_neg hb]

theorem cover_le_add {A : Type} [DecidableEq A] (a b : A) (D : Finset A) :
    cover a b D ≤ (if a ∈ D then (1 : ℝ) else 0) + (if b ∈ D then (1 : ℝ) else 0) := by
  unfold cover
  by_cases ha : a ∈ D
  · rw [if_pos ha, if_pos ha]
    by_cases hb : b ∈ D
    · rw [if_pos hb]
      linarith
    · rw [if_neg hb]
      linarith
  · rw [if_neg ha, if_neg ha]
    exact le_of_eq (zero_add _).symm

theorem hit_ind {A : Type} [Fintype A] [DecidableEq A] (u : A → ℝ) (D : Finset A) :
    hit u D = ∑ a, u a * (if a ∈ D then (1 : ℝ) else 0) := by
  rw [hit_eq]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ D
  · rw [if_pos ha, if_pos ha, mul_one]
  · rw [if_neg ha, if_neg ha, mul_zero]

theorem cover_sum {A : Type} [Fintype A] [DecidableEq A] {u : A → ℝ} (hu : Simplex u)
    (a : A) (D : Finset A) :
    (if a ∈ D then (1 : ℝ) else hit u D) = ∑ b, u b * cover a b D := by
  by_cases ha : a ∈ D
  · have h : ∀ b, cover a b D = 1 := fun b => cover_left ha
    rw [if_pos ha]
    simp only [h, mul_one]
    exact hu.2.symm
  · have h : ∀ b, cover a b D = if b ∈ D then (1 : ℝ) else 0 := fun b => if_neg ha
    rw [if_neg ha]
    simp only [h]
    exact hit_ind u D

theorem avg_le {I J : Type} [Fintype I] [Fintype J] {u : J → ℝ} (hu : Simplex u)
    (P : I → ℝ) (g : J → I → ℝ) {K : ℝ} (cap : ∀ j, (∑ i, P i * g j i) ≤ K) :
    (∑ i, P i * ∑ j, u j * g j i) ≤ K := by
  have e : (∑ i, P i * ∑ j, u j * g j i) = ∑ j, u j * ∑ i, P i * g j i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _
  have h : (∑ j, u j * ∑ i, P i * g j i) ≤ ∑ j, u j * K :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (cap j) (hu.1 j))
  have h2 : (∑ j, u j * K) = K := by
    rw [← Finset.sum_mul, hu.2, one_mul]
  exact le_trans (le_of_eq e) (le_trans h (le_of_eq h2))

theorem const_avg {I : Type} [Fintype I] {P g : I → ℝ} {s : ℝ} (hP : Simplex P)
    (h : ∀ i, s ≤ g i) : s ≤ ∑ i, P i * g i := by
  have h1 : (∑ i, P i * s) ≤ ∑ i, P i * g i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hP.1 i))
  have h2 : (∑ i, P i * s) = s := by
    rw [← Finset.sum_mul, hP.2, one_mul]
  exact le_trans (le_of_eq h2.symm) h1

theorem hit_avg_le {Ω A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
    {C : Ω → Finset A} {P : I → ℝ} {u : A → ℝ} (hu : Simplex u) (e : I → Ω) {K : ℝ}
    (cap : ∀ a, (∑ i, P i * (if a ∈ C (e i) then (1 : ℝ) else 0)) ≤ K) :
    (∑ i, P i * hit u (C (e i))) ≤ K := by
  have h := avg_le hu P (fun a i => if a ∈ C (e i) then (1 : ℝ) else 0) cap
  have k : (∑ i, P i * hit u (C (e i))) =
      ∑ i, P i * ∑ a, u a * (if a ∈ C (e i) then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hit_ind u (C (e i))]
  exact le_trans (le_of_eq k) h

/-- A randomized binary decoder is bounded by the coverage of a pair drawn from its two
    answer laws, for every question and every prior. -/
theorem paid_avg_le {Ω A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {P : I → ℝ} {l : (Ω → Bool) → ℝ}
    {v : (Ω → Bool) → Bool → A → ℝ} (hP : ∀ i, 0 ≤ P i) (hl : ∀ f ∈ F, 0 ≤ l f)
    (hv : Decoder F v) (e : I → Ω) {K : ℝ}
    (cap : ∀ a b, (∑ i, P i * cover a b (C (e i))) ≤ K) :
    (∑ i, P i * paid F C l v (e i)) ≤ (∑ f ∈ F, l f) * K := by
  have h : ∀ f ∈ F, (∑ i, P i * hit (v f (f (e i))) (C (e i))) ≤ K := by
    intro f hf
    have h1 : (∑ i, P i * ∑ a, v f true a *
        (if a ∈ C (e i) then (1 : ℝ) else hit (v f false) (C (e i)))) ≤ K := by
      refine avg_le (hv f hf true) P
        (fun a i => if a ∈ C (e i) then (1 : ℝ) else hit (v f false) (C (e i))) ?_
      intro a
      have h2 := avg_le (hv f hf false) P (fun b i => cover a b (C (e i))) (cap a)
      have k : (∑ i, P i * (if a ∈ C (e i) then (1 : ℝ) else hit (v f false) (C (e i)))) =
          ∑ i, P i * ∑ b, v f false b * cover a b (C (e i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [cover_sum (hv f hf false) a (C (e i))]
      exact le_trans (le_of_eq k) h2
    have h3 : ∀ i ∈ (Finset.univ : Finset I), P i * hit (v f (f (e i))) (C (e i)) ≤
        P i * ∑ a, v f true a *
          (if a ∈ C (e i) then (1 : ℝ) else hit (v f false) (C (e i))) := by
      intro i _
      refine mul_le_mul_of_nonneg_left ?_ (hP i)
      rw [follow_value (hv f hf true) (C (e i)) (hit (v f false) (C (e i)))]
      have a1 := hit_nonneg (hv f hf true) (C (e i))
      have a2 := hit_nonneg (hv f hf false) (C (e i))
      have a3 := hit_le_one (hv f hf true) (C (e i))
      have a4 := hit_le_one (hv f hf false) (C (e i))
      have k1 := mul_nonneg a1 (sub_nonneg.2 a4)
      have k2 := mul_nonneg a2 (sub_nonneg.2 a3)
      cases hb : f (e i) <;> linarith
    exact le_trans (Finset.sum_le_sum h3) h1
  have k : (∑ i, P i * paid F C l v (e i)) =
      ∑ f ∈ F, l f * ∑ i, P i * hit (v f (f (e i))) (C (e i)) := by
    unfold paid
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _
  rw [k, Finset.sum_mul]
  exact Finset.sum_le_sum (fun f hf => mul_le_mul_of_nonneg_left (h f hf) (hl f hf))

theorem free_dual {Ω A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
    {C : Ω → Finset A} {P : I → ℝ} (hP : Simplex P) (e : I → Ω) {K s : ℝ}
    (cap : ∀ a, (∑ i, P i * (if a ∈ C (e i) then (1 : ℝ) else 0)) ≤ K)
    (hs : s ∈ FreeSet C) : s ≤ K := by
  obtain ⟨u, hu, h⟩ := hs
  have h1 : s ≤ ∑ i, P i * hit u (C (e i)) :=
    const_avg (g := fun i => hit u (C (e i))) hP (fun i => h (e i))
  exact le_trans h1 (hit_avg_le hu e cap)

theorem paid_dual {Ω A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {P : I → ℝ} (hP : Simplex P)
    (e : I → Ω) {K s : ℝ} (cap : ∀ a b, (∑ i, P i * cover a b (C (e i))) ≤ K)
    (hs : s ∈ PaidSet F C) : s ≤ K := by
  obtain ⟨l, v, hl, hv, h⟩ := hs
  have h1 : s ≤ ∑ i, P i * paid F C l v (e i) :=
    const_avg (g := fun i => paid F C l v (e i)) hP (fun i => h (e i))
  have h2 := paid_avg_le hP.1 hl.1 hv e cap
  rw [hl.2, one_mul] at h2
  exact le_trans h1 h2

/-- Lower certificate for the joint purchase rate. -/
theorem joint_dual {Ω A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {P : I → ℝ} (hP : Simplex P)
    (e : I → Ω) {K L t q : ℝ}
    (cap1 : ∀ a, (∑ i, P i * (if a ∈ C (e i) then (1 : ℝ) else 0)) ≤ K)
    (cap2 : ∀ a b, (∑ i, P i * cover a b (C (e i))) ≤ L)
    (hq : q ∈ JointSet F C t) : t ≤ (1 - q) * K + q * L := by
  obtain ⟨p, u, v, hp, hle, hu, hv, hs, hsum⟩ := hq
  have h1 : t ≤ ∑ i, P i * joint F C p u v (e i) :=
    const_avg (g := fun i => joint F C p u v (e i)) hP (fun i => hs (e i))
  have k : (∑ i, P i * joint F C p u v (e i)) =
      (1 - ∑ f ∈ F, p f) * (∑ i, P i * hit u (C (e i))) +
        ∑ i, P i * paid F C p v (e i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold joint
    linarith
  have h2 := mul_le_mul_of_nonneg_left (hit_avg_le (P := P) hu e cap1) (sub_nonneg.2 hle)
  have h3 := paid_avg_le hP.1 hp hv e cap2
  rw [k] at h1
  rw [hsum]
  exact le_trans h1 (add_le_add h2 h3)

theorem union_cap {A I : Type} [DecidableEq A] [Fintype I] {P : I → ℝ}
    (hP : ∀ i, 0 ≤ P i) (D : I → Finset A) {K : ℝ}
    (cap : ∀ a, (∑ i, P i * (if a ∈ D i then (1 : ℝ) else 0)) ≤ K) :
    ∀ a b, (∑ i, P i * cover a b (D i)) ≤ K + K := by
  intro a b
  have h : (∑ i, P i * cover a b (D i)) ≤
      ∑ i, (P i * (if a ∈ D i then (1 : ℝ) else 0) +
        P i * (if b ∈ D i then (1 : ℝ) else 0)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 := mul_le_mul_of_nonneg_left (cover_le_add a b (D i)) (hP i)
    rw [mul_add] at h1
    exact h1
  rw [Finset.sum_add_distrib] at h
  exact le_trans h (add_le_add (cap a) (cap b))

theorem plan_cover {Ω A : Type} [Fintype A] [DecidableEq A] {F : Finset (Ω → Bool)}
    (hF : Represents F) (C : Ω → Finset A) (a b : A) :
    Plan F C 1 (fun ω => cover a b (C ω)) := by
  have hd : ∀ c : Bool, Simplex (if c then point a else point b) := by
    intro c
    cases c
    · simpa using point_simplex b
    · simpa using point_simplex a
  refine plan_mono (plan_single hF C (fun ω => decide (a ∈ C ω))
    (fun c => if c then point a else point b) hd) ?_
  intro ω
  by_cases ha : a ∈ C ω
  · simp [cover, ha, hit_point ha]
  · by_cases hb : b ∈ C ω
    · simp [cover, ha, hb, hit_point hb]
    · have h := hit_nonneg (point_simplex b) (C ω)
      simpa [cover, ha, hb] using h

/-- Every finite lottery over pairs of actions is a full question lottery. -/
theorem plan_pairs {Ω A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
    {F : Finset (Ω → Bool)} (hF : Represents F) (C : Ω → Finset A) {w : I → ℝ}
    (hw : Simplex w) (a b : I → A) :
    Plan F C 1 (fun ω => ∑ i, w i * cover (a i) (b i) (C ω)) := by
  have h : ∀ i ∈ (Finset.univ : Finset I),
      Plan F C (w i * 1) (fun ω => w i * cover (a i) (b i) (C ω)) :=
    fun i _ => plan_smul (hw.1 i) (plan_cover hF C (a i) (b i))
  have hsum : Plan F C (∑ i, w i * 1) (fun ω => ∑ i, w i * cover (a i) (b i) (C ω)) :=
    plan_sum Finset.univ (fun i => w i * 1)
      (fun i ω => w i * cover (a i) (b i) (C ω)) h
  have hone : (∑ i, w i * 1) = 1 := by
    simp only [mul_one]
    exact hw.2
  rw [hone] at hsum
  exact hsum

/-- Every finite lottery over actions is an unpaid law. -/
theorem lottery_law {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] {w : I → ℝ}
    (hw : Simplex w) (g : I → A) :
    ∃ u : A → ℝ, Simplex u ∧
      ∀ D : Finset A, hit u D = ∑ i, w i * (if g i ∈ D then (1 : ℝ) else 0) := by
  have hp : ∀ (a : A) (D : Finset A),
      (∑ j ∈ D, point a j) = if a ∈ D then (1 : ℝ) else 0 := by
    intro a D
    by_cases h : a ∈ D
    · rw [if_pos h]
      exact hit_point h
    · rw [if_neg h]
      refine Finset.sum_eq_zero (fun j hj => point_ne ?_)
      intro hja
      rw [hja] at hj
      exact h hj
  have hh : ∀ D : Finset A, hit (fun a => ∑ i, w i * point (g i) a) D =
      ∑ i, w i * (if g i ∈ D then (1 : ℝ) else 0) := by
    intro D
    show (∑ a ∈ D, ∑ i, w i * point (g i) a) =
      ∑ i, w i * (if g i ∈ D then (1 : ℝ) else 0)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hp (g i) D, Finset.mul_sum]
  refine ⟨fun a => ∑ i, w i * point (g i) a, ⟨fun a => ?_, ?_⟩, hh⟩
  · exact Finset.sum_nonneg
      (fun i _ => mul_nonneg (hw.1 i) ((point_simplex (g i)).1 a))
  · have h2 : (∑ i, w i * (if g i ∈ (Finset.univ : Finset A) then (1 : ℝ) else 0)) = 1 := by
      refine Eq.trans ?_ hw.2
      apply Finset.sum_congr rfl
      intro i _
      rw [if_pos (Finset.mem_univ (g i)), mul_one]
    exact (hh Finset.univ).trans h2

/-- Representative sets of questions exist on every finite nonempty state space. -/
theorem represents_exists {Ω : Type} [Fintype Ω] (ω₀ : Ω) :
    ∃ F : Finset (Ω → Bool), Represents F := by
  have dec : DecidableEq Ω := fun a b => Classical.propDecidable (a = b)
  refine ⟨Finset.univ.filter (fun f => f ω₀ = true), ?_⟩
  intro f
  simp

/-! The family J(n) with n = 3k. The n X actions are labelled by Fin 3 and Fin k, which
only names them, since every subset of the prescribed size occurs. The Y action (p,b) is
endpoint b of the designated pair p. A state is an accepted X set together with, for each
pair, either no accepted endpoint or exactly one. With j selected pairs, h = j/3. -/

/-- Number of selected Y pairs. -/
def picked (T : Fin 3 → Option Bool) : ℕ :=
  ((Finset.univ : Finset (Fin 3)).filter (fun i => (T i).isSome = true)).card

/-- At most two pairs are selected and exactly (1-h)n X actions are accepted. -/
def JGood (k : ℕ) (z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool)) : Prop :=
  picked z.2 ≤ 2 ∧ z.1.card + picked z.2 * k = 3 * k

def jAcc {k : ℕ} (z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool))
    (a : Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) : Bool :=
  Sum.elim (fun x : Prod (Fin 3) (Fin k) => decide (x ∈ z.1))
    (fun y : Prod (Fin 3) Bool => decide (z.2 y.1 = some y.2)) a

def jSet {k : ℕ} (z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool)) :
    Finset (Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) :=
  (Finset.univ : Finset (Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool))).filter
    (fun a => jAcc z a = true)

/-- Acceptable sets of J(3k). -/
def jC (k : ℕ) (ω : Subtype (JGood k)) :
    Finset (Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) :=
  jSet ω.1

theorem jx_mem {k : ℕ} (z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool))
    (x : Prod (Fin 3) (Fin k)) : Sum.inl x ∈ jSet z ↔ x ∈ z.1 := by
  have h : Sum.inl x ∈ jSet z ↔
      Sum.inl x ∈ (Finset.univ : Finset (Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool))) ∧
        jAcc z (Sum.inl x) = true := by
    unfold jSet
    exact Finset.mem_filter
  refine ⟨fun h1 => ?_, fun h1 => h.2 ⟨Finset.mem_univ _, ?_⟩⟩
  · have h2 : decide (x ∈ z.1) = true := (h.1 h1).2
    exact of_decide_eq_true h2
  · show decide (x ∈ z.1) = true
    exact decide_eq_true h1

theorem jy_mem {k : ℕ} (z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool))
    (y : Prod (Fin 3) Bool) : Sum.inr y ∈ jSet z ↔ z.2 y.1 = some y.2 := by
  have h : Sum.inr y ∈ jSet z ↔
      Sum.inr y ∈ (Finset.univ : Finset (Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool))) ∧
        jAcc z (Sum.inr y) = true := by
    unfold jSet
    exact Finset.mem_filter
  refine ⟨fun h1 => ?_, fun h1 => h.2 ⟨Finset.mem_univ _, ?_⟩⟩
  · have h2 : decide (z.2 y.1 = some y.2) = true := (h.1 h1).2
    exact of_decide_eq_true h2
  · show decide (z.2 y.1 = some y.2) = true
    exact decide_eq_true h1

/-- At most two of the three designated pairs are selected, as a real inequality. -/
theorem picked_le {k : ℕ}
    {z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool)} (hz : JGood k z) :
    (picked z.2 : ℝ) ≤ 2 := by
  have two : ((2 : ℕ) : ℝ) = 2 := by simp
  have h : ((picked z.2 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) := Nat.cast_le.2 hz.1
  exact le_trans h (le_of_eq two)

theorem j_card (k : ℕ) :
    Fintype.card (Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) = 3 * k + 6 := by
  simp

theorem j_finite (k : ℕ) : Finite (Subtype (JGood k)) := inferInstance

/-- Block c of the X actions. -/
def block (k : ℕ) (c : Fin 3) : Finset (Prod (Fin 3) (Fin k)) :=
  (Finset.univ : Finset (Fin k)).image (fun r => Prod.mk c r)

theorem block_mem (k : ℕ) (c : Fin 3) (x : Prod (Fin 3) (Fin k)) :
    x ∈ block k c ↔ x.1 = c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, _hr, hx⟩ := Finset.mem_image.1 h
    exact (congrArg Prod.fst hx).symm
  · exact Finset.mem_image.2 ⟨x.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩

theorem block_card (k : ℕ) (c : Fin 3) : (block k c).card = k := by
  have hinj : Function.Injective (fun r : Fin k => Prod.mk c r) :=
    fun a b h => congrArg Prod.snd h
  unfold block
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Every pair except c is selected, with common orientation o. -/
def lone (c : Fin 3) (o : Bool) (i : Fin 3) : Option Bool :=
  if i = c then none else some o

theorem picked_two : ∀ (c : Fin 3) (o : Bool), picked (lone c o) = 2 := by
  decide

theorem last_good (k : ℕ) (c : Fin 3) (o : Bool) :
    JGood k (Prod.mk (block k c) (lone c o)) := by
  refine ⟨le_of_eq (picked_two c o), ?_⟩
  show (block k c).card + picked (lone c o) * k = 3 * k
  rw [block_card, picked_two]
  omega

/-- Six states of the last layer. Their uniform prior accepts each action with
    probability one third. -/
def jLast (k : ℕ) (i : Prod (Fin 3) Bool) : Subtype (JGood k) :=
  ⟨Prod.mk (block k i.1) (lone i.1 i.2), last_good k i.1 i.2⟩

theorem sum_three (x : ℝ) : (∑ _c : Fin 3, x) = 3 * x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem third_law : Simplex (fun _ : Fin 3 => (1 / 3 : ℝ)) := by
  refine ⟨fun _ => ?_, ?_⟩
  · show (0 : ℝ) ≤ 1 / 3
    linarith
  · show (∑ _c : Fin 3, (1 / 3 : ℝ)) = 1
    rw [sum_three]
    linarith

theorem six_law : Simplex (fun _ : Prod (Fin 3) Bool => (1 / 6 : ℝ)) := by
  refine ⟨fun _ => ?_, ?_⟩
  · show (0 : ℝ) ≤ 1 / 6
    linarith
  · have b : (∑ _o : Bool, (1 / 6 : ℝ)) = 1 / 3 := by
      rw [Fintype.sum_bool]
      linarith
    show (∑ _i : Prod (Fin 3) Bool, (1 / 6 : ℝ)) = 1
    rw [Fintype.sum_prod_type]
    show (∑ _c : Fin 3, ∑ _o : Bool, (1 / 6 : ℝ)) = 1
    rw [b, sum_three]
    linarith

theorem six_x (c : Fin 3) :
    (∑ i : Prod (Fin 3) Bool, (1 / 6 : ℝ) * (if c = i.1 then (1 : ℝ) else 0)) ≤ 1 / 3 := by
  have e : ∀ d : Fin 3, (∑ _o : Bool, (1 / 6 : ℝ) * (if c = d then (1 : ℝ) else 0)) =
      if c = d then (1 / 3 : ℝ) else 0 := by
    intro d
    rw [Fintype.sum_bool]
    by_cases h : c = d
    · simp only [if_pos h]
      linarith
    · simp only [if_neg h]
      linarith
  have a2 : (∑ d : Fin 3, (if c = d then (1 / 3 : ℝ) else 0)) = 1 / 3 := by
    simp
  rw [Fintype.sum_prod_type]
  show (∑ d : Fin 3, ∑ _o : Bool, (1 / 6 : ℝ) * (if c = d then (1 : ℝ) else 0)) ≤ 1 / 3
  rw [Finset.sum_congr rfl (fun d _ => e d)]
  exact le_of_eq a2

theorem six_y (p : Fin 3) (b : Bool) :
    (∑ i : Prod (Fin 3) Bool,
      (1 / 6 : ℝ) * (if lone i.1 i.2 p = some b then (1 : ℝ) else 0)) ≤ 1 / 3 := by
  have e : ∀ d : Fin 3,
      (∑ o : Bool, (1 / 6 : ℝ) * (if lone d o p = some b then (1 : ℝ) else 0)) =
        1 / 6 - (if p = d then (1 / 6 : ℝ) else 0) := by
    intro d
    rw [Fintype.sum_bool]
    by_cases h : p = d
    · have h1 : ∀ o : Bool, lone d o p = none := fun o => if_pos h
      rw [h1 true, h1 false, if_pos h]
      simp
    · have h1 : ∀ o : Bool, lone d o p = some o := fun o => if_neg h
      rw [h1 true, h1 false, if_neg h]
      cases b
      · simp
      · simp
  have a2 : (∑ d : Fin 3, (if p = d then (1 / 6 : ℝ) else 0)) = 1 / 6 := by
    simp
  rw [Fintype.sum_prod_type]
  show (∑ d : Fin 3, ∑ o : Bool,
    (1 / 6 : ℝ) * (if lone d o p = some b then (1 : ℝ) else 0)) ≤ 1 / 3
  rw [Finset.sum_congr rfl (fun d _ => e d), Finset.sum_sub_distrib, sum_three, a2]
  linarith

theorem last_cap (k : ℕ) (a : Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) :
    (∑ i : Prod (Fin 3) Bool,
      (1 / 6 : ℝ) * (if a ∈ jC k (jLast k i) then (1 : ℝ) else 0)) ≤ 1 / 3 := by
  cases a
  · rename_i x
    have e : ∀ i : Prod (Fin 3) Bool,
        (if Sum.inl x ∈ jC k (jLast k i) then (1 : ℝ) else 0) =
          if x.1 = i.1 then (1 : ℝ) else 0 := by
      intro i
      have m : Sum.inl x ∈ jC k (jLast k i) ↔ x.1 = i.1 :=
        (jx_mem (jLast k i).1 x).trans (block_mem k i.1 x)
      by_cases h : x.1 = i.1
      · rw [if_pos h, if_pos (m.2 h)]
      · have n : Not (Sum.inl x ∈ jC k (jLast k i)) := fun h' => h (m.1 h')
        rw [if_neg h, if_neg n]
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) (six_x x.1)
    rw [e i]
  · rename_i y
    have e : ∀ i : Prod (Fin 3) Bool,
        (if Sum.inr y ∈ jC k (jLast k i) then (1 : ℝ) else 0) =
          if lone i.1 i.2 y.1 = some y.2 then (1 : ℝ) else 0 := by
      intro i
      have m : Sum.inr y ∈ jC k (jLast k i) ↔ lone i.1 i.2 y.1 = some y.2 :=
        jy_mem (jLast k i).1 y
      by_cases h : lone i.1 i.2 y.1 = some y.2
      · rw [if_pos h, if_pos (m.2 h)]
      · have n : Not (Sum.inr y ∈ jC k (jLast k i)) := fun h' => h (m.1 h')
        rw [if_neg h, if_neg n]
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) (six_y y.1 y.2)
    rw [e i]

theorem x_count {k : ℕ} (z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool)) :
    (∑ x : Prod (Fin 3) (Fin k), (if Sum.inl x ∈ jSet z then (1 : ℝ) else 0)) =
      (z.1.card : ℝ) := by
  have e : ∀ x : Prod (Fin 3) (Fin k), (if Sum.inl x ∈ jSet z then (1 : ℝ) else 0) =
      if x ∈ z.1 then (1 : ℝ) else 0 := by
    intro x
    by_cases h : x ∈ z.1
    · rw [if_pos h, if_pos ((jx_mem z x).2 h)]
    · have n : Not (Sum.inl x ∈ jSet z) := fun h' => h ((jx_mem z x).1 h')
      rw [if_neg h, if_neg n]
  refine (Finset.sum_congr rfl (fun x _ => e x)).trans
    ((hit_eq (fun _ => (1 : ℝ)) z.1).symm.trans ?_)
  unfold hit
  simp

/-- Uniform play on X succeeds with probability 1-h. -/
theorem x_law {k : ℕ} (hk : 0 < k) :
    ∃ u : Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool) → ℝ, Simplex u ∧
      ∀ z, JGood k z → hit u (jSet z) = 1 - (picked z.2 : ℝ) / 3 := by
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have h3K : 0 < 3 * (k : ℝ) := by linarith
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ 3 * (k : ℝ) * r = 1 :=
    ⟨Inv.inv (3 * (k : ℝ)), inv_pos.2 h3K, mul_inv_cancel₀ h3K.ne'⟩
  have hw : Simplex (fun _ : Prod (Fin 3) (Fin k) => r) := by
    refine ⟨fun _ => hr0.le, ?_⟩
    show (∑ _x : Prod (Fin 3) (Fin k), r) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact hr
  obtain ⟨u, hu, hh⟩ := lottery_law hw
    (fun x => (Sum.inl x : Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)))
  refine ⟨u, hu, ?_⟩
  intro z hz
  have h1 : (∑ x : Prod (Fin 3) (Fin k), r * (if Sum.inl x ∈ jSet z then (1 : ℝ) else 0)) =
      r * (z.1.card : ℝ) := by
    rw [← Finset.mul_sum, x_count z]
  have h0 : hit u (jSet z) = r * (z.1.card : ℝ) := (hh (jSet z)).trans h1
  have h : (z.1.card : ℝ) + (picked z.2 : ℝ) * (k : ℝ) = 3 * (k : ℝ) := by
    have three : ((3 : ℕ) : ℝ) = 3 := by simp
    have h' : ((z.1.card + picked z.2 * k : ℕ) : ℝ) = ((3 * k : ℕ) : ℝ) := by
      rw [hz.2]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, three] at h'
    exact h'
  have h3 : r * ((z.1.card : ℝ) + (picked z.2 : ℝ) * (k : ℝ)) = r * (3 * (k : ℝ)) := by
    rw [h]
  have h4 : (picked z.2 : ℝ) * (3 * (k : ℝ) * r) = (picked z.2 : ℝ) := by
    rw [hr, mul_one]
  rw [h0]
  linarith

theorem y_count {k : ℕ} (z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool)) :
    (∑ p : Fin 3, (1 / 3 : ℝ) *
      cover (Sum.inr (Prod.mk p true)) (Sum.inr (Prod.mk p false)) (jSet z)) =
      (picked z.2 : ℝ) / 3 := by
  have key : ∀ q : Option Bool, Not (q = some true) → Not (q = some false) →
      Not (q.isSome = true) := by
    intro q h1 h2 h
    cases q
    · simp at h
    · rename_i b
      cases b
      · exact h2 rfl
      · exact h1 rfl
  have e : ∀ p : Fin 3,
      cover (Sum.inr (Prod.mk p true)) (Sum.inr (Prod.mk p false)) (jSet z) =
        if (z.2 p).isSome = true then (1 : ℝ) else 0 := by
    intro p
    have m1 : Sum.inr (Prod.mk p true) ∈ jSet z ↔ z.2 p = some true :=
      jy_mem z (Prod.mk p true)
    have m2 : Sum.inr (Prod.mk p false) ∈ jSet z ↔ z.2 p = some false :=
      jy_mem z (Prod.mk p false)
    by_cases h1 : z.2 p = some true
    · have h3 : (z.2 p).isSome = true := by simp [h1]
      rw [cover_left (m1.2 h1), if_pos h3]
    · by_cases h2 : z.2 p = some false
      · have h3 : (z.2 p).isSome = true := by simp [h2]
        rw [cover_right (m2.2 h2), if_pos h3]
      · have n1 : Not (Sum.inr (Prod.mk p true) ∈ jSet z) := fun h => h1 (m1.1 h)
        have n2 : Not (Sum.inr (Prod.mk p false) ∈ jSet z) := fun h => h2 (m2.1 h)
        unfold cover
        rw [if_neg n1, if_neg n2, if_neg (key (z.2 p) h1 h2)]
  have s : (∑ p : Fin 3, (if (z.2 p).isSome = true then (1 : ℝ) else 0)) =
      (picked z.2 : ℝ) := by
    have a1 : (∑ _p ∈ (Finset.univ : Finset (Fin 3)).filter
        (fun i => (z.2 i).isSome = true), (1 : ℝ)) =
        (∑ p : Fin 3, (if (z.2 p).isSome = true then (1 : ℝ) else 0)) :=
      Finset.sum_filter _ _
    unfold picked
    rw [← a1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Finset.mul_sum, Finset.sum_congr rfl (fun p _ => e p), s]
  linarith

/-- Uniform coverage of the designated Y pairs succeeds with probability h. -/
theorem y_plan {k : ℕ} {F : Finset (Subtype (JGood k) → Bool)} (hF : Represents F) :
    Plan F (jC k) 1 (fun ω => (picked ω.1.2 : ℝ) / 3) := by
  refine plan_mono (plan_pairs hF (jC k) third_law (fun p => Sum.inr (Prod.mk p true))
    (fun p => Sum.inr (Prod.mk p false))) ?_
  intro ω
  exact le_of_eq (y_count ω.1).symm

/-- x(J(n)) = 1/3 for every n = 3k with k positive. -/
theorem j_free {k : ℕ} (hk : 0 < k) : IsGreatest (FreeSet (jC k)) (1 / 3) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu, hx⟩ := x_law hk
    refine ⟨u, hu, ?_⟩
    intro ω
    have h2 : (picked ω.1.2 : ℝ) ≤ 2 := by
      exact picked_le ω.2
    show (1 / 3 : ℝ) ≤ hit u (jSet ω.1)
    rw [hx ω.1 ω.2]
    linarith
  · exact mem_upperBounds.2
      (fun s hs => free_dual six_law (jLast k) (last_cap k) hs)

/-- q_J(J(n)) = 1/2 at target 1/2 for every n = 3k with k positive. -/
theorem j_rate {k : ℕ} (hk : 0 < k) {F : Finset (Subtype (JGood k) → Bool)}
    (hF : Represents F) : IsLeast (JointSet F (jC k) (1 / 2)) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu, hx⟩ := x_law hk
    obtain ⟨l, v, hl, hv, hs⟩ :=
      plan_realize (Sum.inr (Prod.mk (0 : Fin 3) true) :
        Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) (y_plan hF)
    have hsum : (∑ f ∈ F, 1 / 2 * l f) = 1 / 2 := by
      rw [← Finset.mul_sum, hl.2, mul_one]
    have hscore : ∀ ω, paid F (jC k) (fun f => 1 / 2 * l f) v ω =
        1 / 2 * paid F (jC k) l v ω := by
      intro ω
      unfold paid
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      exact mul_assoc (1 / 2 : ℝ) (l f) (hit (v f (f ω)) (jC k ω))
    refine ⟨fun f => 1 / 2 * l f, u, v, ?_, ?_, hu, hv, ?_, hsum.symm⟩
    · intro f hf
      have h := hl.1 f hf
      show 0 ≤ 1 / 2 * l f
      linarith
    · show (∑ f ∈ F, 1 / 2 * l f) ≤ 1
      rw [hsum]
      linarith
    · intro ω
      have h1 : (picked ω.1.2 : ℝ) / 3 ≤ paid F (jC k) l v ω := hs ω
      have h2 : hit u (jC k ω) = 1 - (picked ω.1.2 : ℝ) / 3 := hx ω.1 ω.2
      show 1 / 2 ≤ (1 - ∑ f ∈ F, 1 / 2 * l f) * hit u (jC k ω) +
        paid F (jC k) (fun f => 1 / 2 * l f) v ω
      rw [hsum, hscore ω, h2]
      linarith
  · refine mem_lowerBounds.2 (fun q hq => ?_)
    have h := joint_dual six_law (jLast k) (last_cap k)
      (union_cap six_law.1 (fun i => jC k (jLast k i)) (last_cap k)) hq
    linarith

/-- Every full purchase guarantee in J(3k) is at most 2/3. -/
theorem j_paid_le {k : ℕ} {F : Finset (Subtype (JGood k) → Bool)} {s : ℝ}
    (hs : s ∈ PaidSet F (jC k)) : s ≤ 2 / 3 := by
  have h := paid_dual six_law (jLast k)
    (union_cap six_law.1 (fun i => jC k (jLast k i)) (last_cap k)) hs
  linarith

theorem j_half {k : ℕ} (hk : 0 < k) {F : Finset (Subtype (JGood k) → Bool)}
    (hF : Represents F) : (1 / 2 : ℝ) ∈ PaidSet F (jC k) := by
  obtain ⟨u, hu, hx⟩ := x_law hk
  have P1 : Plan F (jC k) 1 (fun ω => hit u (jC k ω)) :=
    plan_single hF (jC k) (fun _ => true) (fun _ => u) (fun _ => hu)
  have P2 : Plan F (jC k) 1 (fun ω => (picked ω.1.2 : ℝ) / 3) := y_plan hF
  have hnn : (0 : ℝ) ≤ 1 / 2 := by linarith
  have P : Plan F (jC k) (1 / 2 * 1 + 1 / 2 * 1)
      (fun ω => 1 / 2 * hit u (jC k ω) + 1 / 2 * ((picked ω.1.2 : ℝ) / 3)) :=
    plan_add (plan_smul hnn P1) (plan_smul hnn P2)
  have e : (1 / 2 * 1 + 1 / 2 * 1 : ℝ) = 1 := by linarith
  rw [e] at P
  have Q : Plan F (jC k) 1 (fun _ => 1 / 2) := by
    refine plan_mono P ?_
    intro ω
    have h : hit u (jC k ω) = 1 - (picked ω.1.2 : ℝ) / 3 := hx ω.1 ω.2
    show (1 / 2 : ℝ) ≤ 1 / 2 * hit u (jC k ω) + 1 / 2 * ((picked ω.1.2 : ℝ) / 3)
    rw [h]
    linarith
  obtain ⟨l, v, hl, hv, hs⟩ := plan_realize (Sum.inr (Prod.mk (0 : Fin 3) true) :
    Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) Q
  exact ⟨l, v, hl, hv, hs⟩

theorem j_acceptable {k : ℕ} (hk : 0 < k) (ω : Subtype (JGood k)) :
    (jC k ω).Nonempty := by
  obtain ⟨u, _hu, hx⟩ := x_law hk
  refine Classical.byContradiction (fun hn => ?_)
  have h0 : hit u (jC k ω) = 0 := by
    unfold hit
    exact Finset.sum_eq_zero (fun a ha => (hn ⟨a, ha⟩).elim)
  have h1 : hit u (jC k ω) = 1 - (picked ω.1.2 : ℝ) / 3 := hx ω.1 ω.2
  have h2 : (picked ω.1.2 : ℝ) ≤ 2 := by
    exact picked_le ω.2
  rw [h0] at h1
  linarith

/-- J(3k) is admissible at t = 1/2 with x = 1/3, whatever its attained value y. -/
theorem j_admissible {k : ℕ} (hk : 0 < k) [Fintype (Subtype (JGood k))]
    {F : Finset (Subtype (JGood k) → Bool)} (hF : Represents F) {y : ℝ}
    (hy : IsGreatest (PaidSet F (jC k)) y) : Admissible F (jC k) (1 / 2) (1 / 3) y :=
  ⟨⟨jLast k (Prod.mk 0 true)⟩, hF, j_acceptable hk, by linarith, by linarith, j_free hk,
    hy, by linarith, mem_upperBounds.1 hy.2 _ (j_half hk hF), j_rate hk hF⟩

/-- Proposition (5) except for the upper bound 3/5 + 1/(5(n-1)) when n > 3. -/
theorem j_family {k : ℕ} (hk : 0 < k) [Fintype (Subtype (JGood k))]
    {F : Finset (Subtype (JGood k) → Bool)} (hF : Represents F) {y : ℝ}
    (hy : IsGreatest (PaidSet F (jC k)) y) :
    Fintype.card (Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) = 3 * k + 6 ∧
      Admissible F (jC k) (1 / 2) (1 / 3) y ∧ 3 / 5 < y ∧ y ≤ 2 / 3 :=
  ⟨j_card k, j_admissible hk hF hy, half_target_value_gt (j_admissible hk hF hy),
    j_paid_le hy.1⟩

/-- For n = 3 the uniform lottery over distinct X pairs guarantees 2/3. -/
theorem x_pairs {F : Finset (Subtype (JGood 1) → Bool)} (hF : Represents F) :
    Plan F (jC 1) 1 (fun _ => 2 / 3) := by
  have tri : ∀ p q : Fin 3, Or (p = q) (Or (p + 1 = q) (p = q + 1)) := by
    decide
  refine plan_mono (plan_pairs hF (jC 1) third_law
    (fun p => Sum.inl (Prod.mk p (0 : Fin 1)))
    (fun p => Sum.inl (Prod.mk (p + 1) (0 : Fin 1)))) ?_
  intro ω
  have h1 : 0 < ω.1.1.card := by
    have a := ω.2.1
    have b := ω.2.2
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h1
  have mem : ∀ q : Fin 3, q = x.1 → Sum.inl (Prod.mk q (0 : Fin 1)) ∈ jC 1 ω := by
    intro q hq
    have e : Prod.mk q (0 : Fin 1) = x := Prod.ext hq (Subsingleton.elim _ _)
    refine (jx_mem ω.1 (Prod.mk q (0 : Fin 1))).2 ?_
    rw [e]
    exact hx
  have low : ∀ p ∈ (Finset.univ : Finset (Fin 3)),
      1 / 3 - (if p = x.1 + 1 then (1 / 3 : ℝ) else 0) ≤
        (1 / 3 : ℝ) * cover (Sum.inl (Prod.mk p (0 : Fin 1)))
          (Sum.inl (Prod.mk (p + 1) (0 : Fin 1))) (jC 1 ω) := by
    intro p _
    by_cases h : p = x.1 + 1
    · rw [if_pos h]
      have c := cover_nonneg (Sum.inl (Prod.mk p (0 : Fin 1)))
        (Sum.inl (Prod.mk (p + 1) (0 : Fin 1))) (jC 1 ω)
      linarith
    · rw [if_neg h]
      have c : cover (Sum.inl (Prod.mk p (0 : Fin 1)))
          (Sum.inl (Prod.mk (p + 1) (0 : Fin 1))) (jC 1 ω) = 1 :=
        Or.elim (tri p x.1) (fun h2 => cover_left (mem p h2))
          (fun h2 => Or.elim h2 (fun h3 => cover_right (mem (p + 1) h3))
            (fun h3 => (h h3).elim))
      rw [c]
      linarith
  have s : (∑ p : Fin 3, (1 / 3 - (if p = x.1 + 1 then (1 / 3 : ℝ) else 0))) ≤
      ∑ p : Fin 3, (1 / 3 : ℝ) * cover (Sum.inl (Prod.mk p (0 : Fin 1)))
        (Sum.inl (Prod.mk (p + 1) (0 : Fin 1))) (jC 1 ω) := Finset.sum_le_sum low
  have a2 : (∑ p : Fin 3, (if p = x.1 + 1 then (1 / 3 : ℝ) else 0)) = 1 / 3 := by
    simp
  rw [Finset.sum_sub_distrib, sum_three (1 / 3), a2] at s
  have t : (2 / 3 : ℝ) ≤ 3 * (1 / 3) - 1 / 3 := by linarith
  exact le_trans t s

/-- y(J(3)) = 2/3, attained. -/
theorem j_three {F : Finset (Subtype (JGood 1) → Bool)} (hF : Represents F) :
    IsGreatest (PaidSet F (jC 1)) (2 / 3) := by
  refine ⟨?_, mem_upperBounds.2 (fun s hs => j_paid_le hs)⟩
  obtain ⟨l, v, hl, hv, hs⟩ :=
    plan_realize (Sum.inr (Prod.mk (0 : Fin 3) true) :
      Sum (Prod (Fin 3) (Fin 1)) (Prod (Fin 3) Bool)) (x_pairs hF)
  exact ⟨l, v, hl, hv, hs⟩

/-- J(3) is an admissible instance with t = 1/2, x = 1/3, y = 2/3 and q_J = 1/2. -/
theorem j_three_admissible [Fintype (Subtype (JGood 1))]
    {F : Finset (Subtype (JGood 1) → Bool)} (hF : Represents F) :
    Admissible F (jC 1) (1 / 2) (1 / 3) (2 / 3) :=
  j_admissible (k := 1) (by omega) hF (j_three hF)

end BinaryAdvice
namespace BinaryAdvice

/-- The k-subsets missing both x and y are the k-subsets of the remaining elements. -/
theorem miss_card {S : Type} [Fintype S] [DecidableEq S] (k : ℕ) (x y : S) :
    ((Finset.powersetCard k (Finset.univ : Finset S)).filter
      (fun s => Not (x ∈ s) ∧ Not (y ∈ s))).card =
      Nat.choose (((Finset.univ : Finset S).erase x).erase y).card k := by
  have e : (Finset.powersetCard k (Finset.univ : Finset S)).filter
      (fun s => Not (x ∈ s) ∧ Not (y ∈ s)) =
      Finset.powersetCard k (((Finset.univ : Finset S).erase x).erase y) := by
    refine Finset.ext (fun s => ?_)
    constructor
    · intro hs
      have h1 := Finset.mem_filter.mp hs
      have h2 := Finset.mem_powersetCard.mp h1.1
      refine Finset.mem_powersetCard.mpr ⟨?_, h2.2⟩
      intro a ha
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ a⟩⟩
      · intro hb
        rw [hb] at ha
        exact h1.2.2 ha
      · intro hb
        rw [hb] at ha
        exact h1.2.1 ha
    · intro hs
      have h2 := Finset.mem_powersetCard.mp hs
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, h2.2⟩, ?_, ?_⟩
      · intro hx
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp (h2.1 hx)).2).1 rfl
      · intro hy
        exact (Finset.mem_erase.mp (h2.1 hy)).1 rfl
  rw [e, Finset.card_powersetCard]

/-- For a uniform k-subset of a set of size 3k, two distinct elements are covered with
    probability (5k-1)/(3(3k-1)). The statement is cleared of denominators. -/
theorem third_cover {S : Type} [Fintype S] [DecidableEq S] {k : ℕ} (hk : 0 < k)
    (hS : Fintype.card S = 3 * k) {x y : S} (h : Not (y = x)) :
    (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), cover x y s) *
        (3 * (3 * (k : ℝ) - 1)) =
      (Nat.choose (3 * k) k : ℝ) * (5 * (k : ℝ) - 1) := by
  have c1 : (((Finset.univ : Finset S).erase x).erase y).card + 1 =
      ((Finset.univ : Finset S).erase x).card :=
    Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h, Finset.mem_univ y⟩)
  have c2 : ((Finset.univ : Finset S).erase x).card + 1 = 3 * k := by
    rw [Finset.card_erase_add_one (Finset.mem_univ x), Finset.card_univ, hS]
  have m1 := miss_card k x y
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (((Finset.univ : Finset S).erase x).erase y).card = M :=
    ⟨_, rfl⟩
  rw [hM] at c1 m1
  have hN : 3 * k = M + 1 + 1 := by omega
  have hN2 : M + 2 = 3 * k := by omega
  have h1 : Nat.choose M k * (M + 1) = Nat.choose (M + 1) k * (M + 1 - k) :=
    Nat.choose_mul_succ_eq M k
  have h2 : Nat.choose (M + 1) k * (M + 1 + 1) =
      Nat.choose (M + 1 + 1) k * (M + 1 + 1 - k) :=
    Nat.choose_mul_succ_eq (M + 1) k
  rw [← hN] at h2
  have e2 : 3 * k - k = 2 * k := by omega
  rw [e2] at h2
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℕ, M + 1 - k = r ∧ r + 1 = 2 * k :=
    ⟨M + 1 - k, rfl, by omega⟩
  rw [hr] at h1
  have k0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have g1 : (Nat.choose M k : ℝ) * ((M : ℝ) + 1) =
      (Nat.choose (M + 1) k : ℝ) * (r : ℝ) := by
    have g := congrArg (fun n : ℕ => (n : ℝ)) h1
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using g
  have g2 : (Nat.choose (M + 1) k : ℝ) * (3 * (k : ℝ)) =
      (Nat.choose (3 * k) k : ℝ) * (2 * (k : ℝ)) := by
    have g := congrArg (fun n : ℕ => (n : ℝ)) h2
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using g
  have g3 : (r : ℝ) + 1 = 2 * (k : ℝ) := by
    have g := congrArg (fun n : ℕ => (n : ℝ)) hr2
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using g
  have g4 : (M : ℝ) + 2 = 3 * (k : ℝ) := by
    have g := congrArg (fun n : ℕ => (n : ℝ)) hN2
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using g
  have p : ∀ s : Finset S, cover x y s +
      (if Not (x ∈ s) ∧ Not (y ∈ s) then (1 : ℝ) else 0) = 1 := by
    intro s
    unfold cover
    by_cases hx : x ∈ s
    · simp [hx]
    · by_cases hy : y ∈ s
      · simp [hx, hy]
      · simp [hx, hy]
  have q : (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S),
      (if Not (x ∈ s) ∧ Not (y ∈ s) then (1 : ℝ) else 0)) = (Nat.choose M k : ℝ) := by
    rw [Finset.sum_boole]
    exact congrArg (fun n : ℕ => (n : ℝ)) m1
  have g5 : (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), cover x y s) +
      (Nat.choose M k : ℝ) = (Nat.choose (3 * k) k : ℝ) := by
    have a1 : (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), (cover x y s +
        (if Not (x ∈ s) ∧ Not (y ∈ s) then (1 : ℝ) else 0))) =
        (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), cover x y s) +
          (Nat.choose M k : ℝ) := by
      rw [Finset.sum_add_distrib, q]
    have a2 : (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), (cover x y s +
        (if Not (x ∈ s) ∧ Not (y ∈ s) then (1 : ℝ) else 0))) =
        ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset S), (1 : ℝ) :=
      Finset.sum_congr rfl (fun s _ => p s)
    have a3 : (∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset S), (1 : ℝ)) =
        (Nat.choose (3 * k) k : ℝ) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, hS,
        nsmul_eq_mul, mul_one]
    exact a1.symm.trans (a2.trans a3)
  have g6 : (Nat.choose (M + 1) k : ℝ) * 3 = (Nat.choose (3 * k) k : ℝ) * 2 := by
    have z : (k : ℝ) * ((Nat.choose (M + 1) k : ℝ) * 3 -
        (Nat.choose (3 * k) k : ℝ) * 2) = 0 := by linarith
    rcases mul_eq_zero.mp z with z | z
    · linarith
    · linarith
  have g7 : (Nat.choose M k : ℝ) * (3 * (k : ℝ) - 1) =
      (Nat.choose (M + 1) k : ℝ) * (2 * (k : ℝ) - 1) := by
    have u : (M : ℝ) + 1 = 3 * (k : ℝ) - 1 := by linarith
    have w : (r : ℝ) = 2 * (k : ℝ) - 1 := by linarith
    rw [u, w] at g1
    exact g1
  have g8 : (Nat.choose M k : ℝ) * (3 * (k : ℝ) - 1) * 3 =
      (Nat.choose (3 * k) k : ℝ) * 2 * (2 * (k : ℝ) - 1) := by
    rw [g7, ← g6]
    linarith
  have g9 : (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), cover x y s) =
      (Nat.choose (3 * k) k : ℝ) - (Nat.choose M k : ℝ) := by linarith
  rw [g9]
  linarith [g8]

/-- A uniform k-subset of a set of size 3k contains a given element with probability 1/3. -/
theorem third_single {S : Type} [Fintype S] [DecidableEq S] {k : ℕ} (hk : 0 < k)
    (hS : Fintype.card S = 3 * k) (x : S) :
    (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), cover x x s) * 3 =
      (Nat.choose (3 * k) k : ℝ) := by
  have c1 : ((Finset.univ : Finset S).erase x).erase x = (Finset.univ : Finset S).erase x := by
    refine Finset.ext (fun a => ?_)
    constructor
    · intro g
      exact (Finset.mem_erase.mp g).2
    · intro g
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp g).1, g⟩
  have c2 : ((Finset.univ : Finset S).erase x).card + 1 = 3 * k := by
    rw [Finset.card_erase_add_one (Finset.mem_univ x), Finset.card_univ, hS]
  have m1 := miss_card k x x
  rw [c1] at m1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ((Finset.univ : Finset S).erase x).card = M := ⟨_, rfl⟩
  rw [hM] at c2 m1
  have h1 : Nat.choose M k * (M + 1) = Nat.choose (M + 1) k * (M + 1 - k) :=
    Nat.choose_mul_succ_eq M k
  have e2 : 3 * k - k = 2 * k := by omega
  rw [c2, e2] at h1
  have k0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have g2 : (Nat.choose M k : ℝ) * (3 * (k : ℝ)) =
      (Nat.choose (3 * k) k : ℝ) * (2 * (k : ℝ)) := by
    have g := congrArg (fun n : ℕ => (n : ℝ)) h1
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using g
  have p : ∀ s : Finset S, cover x x s +
      (if Not (x ∈ s) ∧ Not (x ∈ s) then (1 : ℝ) else 0) = 1 := by
    intro s
    unfold cover
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx]
  have q : (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S),
      (if Not (x ∈ s) ∧ Not (x ∈ s) then (1 : ℝ) else 0)) = (Nat.choose M k : ℝ) := by
    rw [Finset.sum_boole]
    exact congrArg (fun n : ℕ => (n : ℝ)) m1
  have g5 : (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), cover x x s) +
      (Nat.choose M k : ℝ) = (Nat.choose (3 * k) k : ℝ) := by
    have a1 : (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), (cover x x s +
        (if Not (x ∈ s) ∧ Not (x ∈ s) then (1 : ℝ) else 0))) =
        (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), cover x x s) +
          (Nat.choose M k : ℝ) := by
      rw [Finset.sum_add_distrib, q]
    have a2 : (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset S), (cover x x s +
        (if Not (x ∈ s) ∧ Not (x ∈ s) then (1 : ℝ) else 0))) =
        ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset S), (1 : ℝ) :=
      Finset.sum_congr rfl (fun s _ => p s)
    have a3 : (∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset S), (1 : ℝ)) =
        (Nat.choose (3 * k) k : ℝ) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, hS,
        nsmul_eq_mul, mul_one]
    exact a1.symm.trans (a2.trans a3)
  have g6 : (Nat.choose M k : ℝ) * 3 = (Nat.choose (3 * k) k : ℝ) * 2 := by
    have z : (k : ℝ) * ((Nat.choose M k : ℝ) * 3 -
        (Nat.choose (3 * k) k : ℝ) * 2) = 0 := by linarith
    rcases mul_eq_zero.mp z with z | z
    · linarith
    · linarith
  linarith

/-! Upper certificate for y in J(3k). The prior mixes the single first-layer state with a
uniform k-subset of X and an independent uniform choice of six Y patterns. -/

theorem cover_le_one {A : Type} [DecidableEq A] (a b : A) (D : Finset A) :
    cover a b D ≤ 1 := by
  by_cases h : a ∈ D
  · exact le_of_eq (cover_left h)
  · by_cases h2 : b ∈ D
    · exact le_of_eq (cover_right h2)
    · unfold cover
      simp [h, h2]

theorem cover_comm {A : Type} [DecidableEq A] (a b : A) (D : Finset A) :
    cover a b D = cover b a D := by
  by_cases h : a ∈ D
  · rw [cover_left h, cover_right h]
  · by_cases h2 : b ∈ D
    · rw [cover_right h2, cover_left h2]
    · unfold cover
      simp [h, h2]

/-- Averages under a prior with one special state and a uniform product layer. -/
theorem layer_sum {S J : Type} [Fintype J] (t : Finset S) (α β : ℝ)
    (g : Option (Prod (Subtype (fun s : S => s ∈ t)) J) → ℝ) (G : S → J → ℝ)
    (h : ∀ (s : Subtype (fun s : S => s ∈ t)) (j : J), g (some (Prod.mk s j)) = G s.1 j) :
    (∑ o : Option (Prod (Subtype (fun s : S => s ∈ t)) J),
      Option.elim o α (fun _ => β) * g o) =
      α * g none + β * ∑ s ∈ t, ∑ j : J, G s j := by
  have h1 : (∑ o : Option (Prod (Subtype (fun s : S => s ∈ t)) J),
      Option.elim o α (fun _ => β) * g o) =
      α * g none + ∑ z : Prod (Subtype (fun s : S => s ∈ t)) J, β * g (some z) :=
    Fintype.sum_option (fun o : Option (Prod (Subtype (fun s : S => s ∈ t)) J) =>
      Option.elim o α (fun _ => β) * g o)
  have h2 : (∑ z : Prod (Subtype (fun s : S => s ∈ t)) J, β * g (some z)) =
      ∑ s : Subtype (fun s : S => s ∈ t), ∑ j : J, β * g (some (Prod.mk s j)) :=
    Fintype.sum_prod_type
      (fun z : Prod (Subtype (fun s : S => s ∈ t)) J => β * g (some z))
  have h3 : (∑ s : Subtype (fun s : S => s ∈ t), ∑ j : J, β * g (some (Prod.mk s j))) =
      ∑ s : Subtype (fun s : S => s ∈ t), ∑ j : J, β * G s.1 j :=
    Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun j _ => by rw [h s j]))
  have h4 : (∑ s : Subtype (fun s : S => s ∈ t), ∑ j : J, β * G s.1 j) =
      ∑ s ∈ t, ∑ j : J, β * G s j :=
    Finset.sum_coe_sort t (fun s => ∑ j : J, β * G s j)
  have h5 : (∑ s ∈ t, ∑ j : J, β * G s j) = β * ∑ s ∈ t, ∑ j : J, G s j := by
    simp only [Finset.mul_sum]
  rw [h1, h2, h3, h4, h5]

/-- Pair certificate for a prior with one special state and a uniform product layer. -/
theorem layer_dual {Ω A S J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {α β K r : ℝ} (hr : r ∈ PaidSet F C)
    (t : Finset S) (ω₀ : Ω) (e : Subtype (fun s : S => s ∈ t) → J → Ω)
    (D : S → J → Finset A)
    (hD : ∀ (s : Subtype (fun s : S => s ∈ t)) (j : J), C (e s j) = D s.1 j)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (total : α + β * (∑ _s ∈ t, ∑ _j : J, (1 : ℝ)) = 1)
    (cap : ∀ a b : A,
      α * cover a b (C ω₀) + β * (∑ s ∈ t, ∑ j : J, cover a b (D s j)) ≤ K) :
    r ≤ K := by
  have hP : Simplex (fun o : Option (Prod (Subtype (fun s : S => s ∈ t)) J) =>
      Option.elim o α (fun _ => β)) := by
    refine ⟨?_, ?_⟩
    · intro o
      rcases o with _ | z
      · exact hα
      · exact hβ
    · have h2 : (∑ o : Option (Prod (Subtype (fun s : S => s ∈ t)) J),
          Option.elim o α (fun _ => β)) =
          ∑ o : Option (Prod (Subtype (fun s : S => s ∈ t)) J),
            Option.elim o α (fun _ => β) * (1 : ℝ) :=
        Finset.sum_congr rfl (fun o _ => (mul_one _).symm)
      have h3 : (∑ o : Option (Prod (Subtype (fun s : S => s ∈ t)) J),
          Option.elim o α (fun _ => β) * (1 : ℝ)) =
          α * 1 + β * (∑ _s ∈ t, ∑ _j : J, (1 : ℝ)) :=
        layer_sum t α β
          (fun _ : Option (Prod (Subtype (fun s : S => s ∈ t)) J) => (1 : ℝ))
          (fun (_ : S) (_ : J) => (1 : ℝ)) (fun _ _ => rfl)
      have h4 : α * 1 + β * (∑ _s ∈ t, ∑ _j : J, (1 : ℝ)) = 1 := by
        rw [mul_one]
        exact total
      exact h2.trans (h3.trans h4)
  refine paid_dual hP (fun o : Option (Prod (Subtype (fun s : S => s ∈ t)) J) =>
    Option.elim o ω₀ (fun z => e z.1 z.2)) ?_ hr
  intro a b
  have h1 := layer_sum t α β
    (fun o : Option (Prod (Subtype (fun s : S => s ∈ t)) J) =>
      cover a b (C (Option.elim o ω₀ (fun z => e z.1 z.2))))
    (fun (s : S) (j : J) => cover a b (D s j))
    (fun s j => congrArg (cover a b) (hD s j))
  exact (le_of_eq h1).trans (cap a b)

theorem x_card (k : ℕ) : Fintype.card (Prod (Fin 3) (Fin k)) = 3 * k := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The first layer accepts every X action and no Y action. -/
theorem top_good (k : ℕ) :
    JGood k (Prod.mk (Finset.univ : Finset (Prod (Fin 3) (Fin k)))
      (fun _ : Fin 3 => (none : Option Bool))) := by
  have h : picked (fun _ : Fin 3 => (none : Option Bool)) = 0 := by
    simp [picked]
  have h1 : picked (fun _ : Fin 3 => (none : Option Bool)) ≤ 2 :=
    (le_of_eq h).trans (Nat.zero_le 2)
  have c : (Finset.univ : Finset (Prod (Fin 3) (Fin k))).card = 3 * k := by
    rw [Finset.card_univ, x_card]
  have h2 : (Finset.univ : Finset (Prod (Fin 3) (Fin k))).card +
      picked (fun _ : Fin 3 => (none : Option Bool)) * k = 3 * k := by
    rw [h, c, Nat.zero_mul, Nat.add_zero]
  exact ⟨h1, h2⟩

def jTop (k : ℕ) : Subtype (JGood k) :=
  ⟨Prod.mk (Finset.univ : Finset (Prod (Fin 3) (Fin k)))
    (fun _ : Fin 3 => (none : Option Bool)), top_good k⟩

/-- Every k-subset of X with a two-pair pattern is a last-layer state. -/
theorem set_good (k : ℕ) (s : Finset (Prod (Fin 3) (Fin k))) (hs : s.card = k)
    (c : Fin 3) (o : Bool) : JGood k (Prod.mk s (lone c o)) := by
  have h : picked (lone c o) = 2 := picked_two c o
  have h1 : picked (lone c o) ≤ 2 := le_of_eq h
  have h2 : s.card + picked (lone c o) * k = 3 * k := by
    rw [h]
    omega
  exact ⟨h1, h2⟩

def jLayer (k : ℕ)
    (s : Subtype (fun s : Finset (Prod (Fin 3) (Fin k)) =>
      s ∈ Finset.powersetCard k (Finset.univ : Finset (Prod (Fin 3) (Fin k)))))
    (i : Prod (Fin 3) Bool) : Subtype (JGood k) :=
  ⟨Prod.mk s.1 (lone i.1 i.2),
    set_good k s.1 (Finset.mem_powersetCard.mp s.2).2 i.1 i.2⟩

theorem six_sum (c : ℝ) : (∑ _i : Prod (Fin 3) Bool, c) = 6 * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  simp

theorem set_count (k : ℕ) (c : ℝ) :
    (∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset (Prod (Fin 3) (Fin k))), c) =
      (Nat.choose (3 * k) k : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, x_card, nsmul_eq_mul]

theorem six_hit (p : Fin 3) (b : Bool) :
    (∑ i : Prod (Fin 3) Bool,
      (if lone i.1 i.2 p = some b then (1 : ℝ) else 0)) ≤ 2 := by
  have h := six_y p b
  rw [← Finset.mul_sum] at h
  linarith

theorem cover_xx {k : ℕ}
    (z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool))
    (x y : Prod (Fin 3) (Fin k)) :
    cover (Sum.inl x) (Sum.inl y) (jSet z) = cover x y z.1 := by
  have hx := jx_mem z x
  have hy := jx_mem z y
  unfold cover
  by_cases h1 : x ∈ z.1
  · have h2 := hx.mpr h1
    simp [h1, h2]
  · have h2 : Not (Sum.inl x ∈ jSet z) := fun g => h1 (hx.mp g)
    by_cases h3 : y ∈ z.1
    · have h4 := hy.mpr h3
      simp [h1, h2, h3, h4]
    · have h4 : Not (Sum.inl y ∈ jSet z) := fun g => h3 (hy.mp g)
      simp [h1, h2, h3, h4]

theorem y_ind {k : ℕ}
    (z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool))
    (y : Prod (Fin 3) Bool) :
    (if Sum.inr y ∈ jSet z then (1 : ℝ) else 0) =
      (if z.2 y.1 = some y.2 then (1 : ℝ) else 0) := by
  have hy := jy_mem z y
  by_cases h : z.2 y.1 = some y.2
  · have h4 := hy.mpr h
    rw [if_pos h, if_pos h4]
  · have h4 : Not (Sum.inr y ∈ jSet z) := fun g => h (hy.mp g)
    rw [if_neg h, if_neg h4]

theorem off_cover {k : ℕ} (s : Finset (Prod (Fin 3) (Fin k))) (T : Fin 3 → Option Bool)
    (y : Prod (Fin 3) Bool) {x : Prod (Fin 3) (Fin k)} (h : Not (x ∈ s)) :
    cover (Sum.inl x) (Sum.inr y) (jSet (Prod.mk s T)) ≤
      (if T y.1 = some y.2 then (1 : ℝ) else 0) := by
  have hx := jx_mem (Prod.mk s T) x
  have hy := jy_mem (Prod.mk s T) y
  have h2 : Not (Sum.inl x ∈ jSet (Prod.mk s T)) := fun g => h (hx.mp g)
  unfold cover
  by_cases h3 : T y.1 = some y.2
  · have h4 := hy.mpr h3
    simp [h2, h3, h4]
  · have h4 : Not (Sum.inr y ∈ jSet (Prod.mk s T)) := fun g => h3 (hy.mp g)
    simp [h2, h3, h4]

theorem yy_le {k : ℕ} (s : Finset (Prod (Fin 3) (Fin k))) (T : Fin 3 → Option Bool)
    (y w : Prod (Fin 3) Bool) :
    cover (Sum.inr y) (Sum.inr w) (jSet (Prod.mk s T)) ≤
      (if T y.1 = some y.2 then (1 : ℝ) else 0) +
        (if T w.1 = some w.2 then (1 : ℝ) else 0) := by
  have h := cover_le_add (Sum.inr y) (Sum.inr w) (jSet (Prod.mk s T))
  have h1 := y_ind (Prod.mk s T) y
  have h2 := y_ind (Prod.mk s T) w
  rw [h1, h2] at h
  exact h

/-- Two X actions are covered independently of the Y pattern. -/
theorem xx_layer {k : ℕ} (s : Finset (Prod (Fin 3) (Fin k)))
    (x y : Prod (Fin 3) (Fin k)) :
    (∑ i : Prod (Fin 3) Bool,
      cover (Sum.inl x) (Sum.inl y) (jSet (Prod.mk s (lone i.1 i.2)))) =
      6 * cover x y s := by
  have h : (∑ i : Prod (Fin 3) Bool,
      cover (Sum.inl x) (Sum.inl y) (jSet (Prod.mk s (lone i.1 i.2)))) =
      ∑ _i : Prod (Fin 3) Bool, cover x y s :=
    Finset.sum_congr rfl (fun i _ => cover_xx (Prod.mk s (lone i.1 i.2)) x y)
  rw [h, six_sum]

/-- An X action and a Y action, summed over the six Y patterns. -/
theorem mixed_cap {k : ℕ} (s : Finset (Prod (Fin 3) (Fin k)))
    (x : Prod (Fin 3) (Fin k)) (y : Prod (Fin 3) Bool) :
    (∑ i : Prod (Fin 3) Bool,
      cover (Sum.inl x) (Sum.inr y) (jSet (Prod.mk s (lone i.1 i.2)))) ≤
      2 + 4 * cover x x s := by
  by_cases h : x ∈ s
  · have h1 : (∑ i : Prod (Fin 3) Bool,
        cover (Sum.inl x) (Sum.inr y) (jSet (Prod.mk s (lone i.1 i.2)))) =
        ∑ _i : Prod (Fin 3) Bool, (1 : ℝ) :=
      Finset.sum_congr rfl (fun i _ =>
        cover_left ((jx_mem (Prod.mk s (lone i.1 i.2)) x).mpr h))
    rw [h1, six_sum, cover_left h]
    linarith
  · have h2 : (∑ i : Prod (Fin 3) Bool,
        cover (Sum.inl x) (Sum.inr y) (jSet (Prod.mk s (lone i.1 i.2)))) ≤
        ∑ i : Prod (Fin 3) Bool,
          (if lone i.1 i.2 y.1 = some y.2 then (1 : ℝ) else 0) :=
      Finset.sum_le_sum (fun i _ => off_cover s (lone i.1 i.2) y h)
    have h3 := six_hit y.1 y.2
    have h4 := cover_nonneg x x s
    linarith

theorem yy_cap {k : ℕ} (s : Finset (Prod (Fin 3) (Fin k))) (y w : Prod (Fin 3) Bool) :
    (∑ i : Prod (Fin 3) Bool,
      cover (Sum.inr y) (Sum.inr w) (jSet (Prod.mk s (lone i.1 i.2)))) ≤ 4 := by
  have h1 : (∑ i : Prod (Fin 3) Bool,
      cover (Sum.inr y) (Sum.inr w) (jSet (Prod.mk s (lone i.1 i.2)))) ≤
      ∑ i : Prod (Fin 3) Bool,
        ((if lone i.1 i.2 y.1 = some y.2 then (1 : ℝ) else 0) +
          (if lone i.1 i.2 w.1 = some w.2 then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum (fun i _ => yy_le s (lone i.1 i.2) y w)
  rw [Finset.sum_add_distrib] at h1
  have h2 := six_hit y.1 y.2
  have h3 := six_hit w.1 w.2
  linarith

/-- Unnormalized last-layer coverage of a pair of actions. -/
noncomputable def lastSum (k : ℕ)
    (a b : Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) : ℝ :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Prod (Fin 3) (Fin k))),
    ∑ i : Prod (Fin 3) Bool, cover a b (jSet (Prod.mk s (lone i.1 i.2)))

theorem last_comm (k : ℕ) (a b : Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) :
    lastSum k a b = lastSum k b a := by
  unfold lastSum
  exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i _ =>
    cover_comm a b (jSet (Prod.mk s (lone i.1 i.2)))))

theorem same_algebra {S N k : ℝ} (hk : 0 ≤ k) (hN : 0 ≤ N) (h : S * 3 = N) :
    6 * S * (3 * (3 * k - 1)) ≤ 6 * N * (5 * k - 1) := by
  have h0 : 0 ≤ S := by linarith
  have h1 : 0 ≤ S * k := mul_nonneg h0 hk
  rw [← h]
  linarith

theorem mixed_algebra {B S N k : ℝ} (hk : 1 ≤ k) (hN : 0 ≤ N) (h : S * 3 = N)
    (hB : B ≤ N * 2 + 4 * S) :
    B * (3 * (3 * k - 1)) ≤ 6 * N * (5 * k - 1) := by
  have d : 0 ≤ 3 * (3 * k - 1) := by linarith
  have h1 : B * (3 * (3 * k - 1)) ≤ (N * 2 + 4 * S) * (3 * (3 * k - 1)) :=
    mul_le_mul_of_nonneg_right hB d
  have h2 : S = N / 3 := by linarith
  rw [h2] at h1
  linarith

theorem xx_total {k : ℕ} (hk : 0 < k) (x y : Prod (Fin 3) (Fin k)) :
    lastSum k (Sum.inl x) (Sum.inl y) * (3 * (3 * (k : ℝ) - 1)) ≤
      6 * (Nat.choose (3 * k) k : ℝ) * (5 * (k : ℝ) - 1) := by
  have h1 : lastSum k (Sum.inl x) (Sum.inl y) =
      6 * ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Prod (Fin 3) (Fin k))),
        cover x y s := by
    unfold lastSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => xx_layer s x y)
  rw [h1]
  by_cases h : y = x
  · rw [h]
    exact same_algebra (Nat.cast_nonneg k) (Nat.cast_nonneg _)
      (third_single hk (x_card k) x)
  · have h3 := third_cover hk (x_card k) h
    linarith

theorem mixed_total {k : ℕ} (hk : 0 < k) (x : Prod (Fin 3) (Fin k))
    (y : Prod (Fin 3) Bool) :
    lastSum k (Sum.inl x) (Sum.inr y) * (3 * (3 * (k : ℝ) - 1)) ≤
      6 * (Nat.choose (3 * k) k : ℝ) * (5 * (k : ℝ) - 1) := by
  have h1 : lastSum k (Sum.inl x) (Sum.inr y) ≤
      ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Prod (Fin 3) (Fin k))),
        (2 + 4 * cover x x s) :=
    Finset.sum_le_sum (fun s _ => mixed_cap s x y)
  have h2 : (∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Prod (Fin 3) (Fin k))),
        (2 + 4 * cover x x s)) =
      (Nat.choose (3 * k) k : ℝ) * 2 +
        4 * ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Prod (Fin 3) (Fin k))),
          cover x x s := by
    rw [Finset.sum_add_distrib, set_count, Finset.mul_sum]
  rw [h2] at h1
  exact mixed_algebra (Nat.one_le_cast.mpr hk) (Nat.cast_nonneg _)
    (third_single hk (x_card k) x) h1

theorem yy_total (k : ℕ) (y w : Prod (Fin 3) Bool) :
    lastSum k (Sum.inr y) (Sum.inr w) ≤ 4 * (Nat.choose (3 * k) k : ℝ) := by
  have h1 : lastSum k (Sum.inr y) (Sum.inr w) ≤
      ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset (Prod (Fin 3) (Fin k))),
        (4 : ℝ) :=
    Finset.sum_le_sum (fun s _ => yy_cap s y w)
  rw [set_count] at h1
  linarith

/-- No Y action is acceptable in the first layer. -/
theorem top_y (k : ℕ) (y w : Prod (Fin 3) Bool) :
    cover (Sum.inr y) (Sum.inr w) (jC k (jTop k)) ≤ 0 := by
  have h1 : ∀ v : Prod (Fin 3) Bool, Not (Sum.inr v ∈ jC k (jTop k)) := by
    intro v g
    have g1 : (none : Option Bool) = some v.2 := (jy_mem (jTop k).1 v).mp g
    simp at g1
  have h := cover_le_add (Sum.inr y) (Sum.inr w) (jC k (jTop k))
  rw [if_neg (h1 y), if_neg (h1 w)] at h
  linarith

theorem scale_exists {d : ℝ} (hd : 0 < d) (a : ℝ) : ∃ p : ℝ, p * d = a := by
  refine ⟨a * Inv.inv d, ?_⟩
  rw [mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]

theorem layer_total {k N p q : ℝ} (hk : 1 ≤ k) (hp : p * (10 * k - 4) = k - 1)
    (hq : q * ((10 * k - 4) * (6 * N)) = 9 * k - 3) :
    p + q * (N * (6 * 1)) = 1 := by
  have d0 : 0 < 10 * k - 4 := by linarith
  have t1 : 0 ≤ 1 - (p + q * (N * (6 * 1))) := pos_mul_cancel d0 (by linarith)
  have t2 : 0 ≤ (p + q * (N * (6 * 1))) - 1 := pos_mul_cancel d0 (by linarith)
  linarith

/-- Weighted bound for a pair containing an X action. -/
theorem layer_algebra {k N B c p q r : ℝ} (hk : 1 ≤ k) (hN : 0 < N) (hc : c ≤ 1)
    (hp : p * (10 * k - 4) = k - 1)
    (hq : q * ((10 * k - 4) * (6 * N)) = 9 * k - 3)
    (hr : r * (5 * k - 2) = 3 * k - 1)
    (hB : B * (3 * (3 * k - 1)) ≤ 6 * N * (5 * k - 1)) :
    p * c + q * B ≤ r := by
  have d0 : 0 < 10 * k - 4 := by linarith
  have d1 : 0 < 6 * N := by linarith
  have k0 : 0 ≤ k - 1 := by linarith
  have h1 : (k - 1) * c ≤ (k - 1) * 1 := mul_le_mul_of_nonneg_left hc k0
  have h2 : 0 ≤ (5 * k - 1) - (10 * k - 4) * (q * B) := by
    have e : 6 * N * ((5 * k - 1) - (10 * k - 4) * (q * B)) =
        6 * N * (5 * k - 1) - q * ((10 * k - 4) * (6 * N)) * B := by linarith
    refine pos_mul_cancel d1 ?_
    rw [e, hq]
    linarith
  have h3 : 0 ≤ r - (p * c + q * B) := by
    have e : (10 * k - 4) * (r - (p * c + q * B)) =
        2 * (r * (5 * k - 2)) - p * (10 * k - 4) * c - (10 * k - 4) * (q * B) := by linarith
    refine pos_mul_cancel d0 ?_
    rw [e, hr, hp]
    linarith
  linarith

/-- Weighted bound for a pair of Y actions. -/
theorem layer_algebra_y {k N B c p q r : ℝ} (hk : 1 ≤ k) (hN : 0 < N) (hc : c ≤ 0)
    (hp : p * (10 * k - 4) = k - 1)
    (hq : q * ((10 * k - 4) * (6 * N)) = 9 * k - 3)
    (hr : r * (5 * k - 2) = 3 * k - 1) (hB : B ≤ 4 * N) :
    p * c + q * B ≤ r := by
  have d0 : 0 < 10 * k - 4 := by linarith
  have d1 : 0 < 6 * N := by linarith
  have k0 : 0 ≤ k - 1 := by linarith
  have k2 : 0 ≤ 9 * k - 3 := by linarith
  have h1 : (k - 1) * c ≤ (k - 1) * 0 := mul_le_mul_of_nonneg_left hc k0
  have h0 : (9 * k - 3) * B ≤ (9 * k - 3) * (4 * N) := mul_le_mul_of_nonneg_left hB k2
  have h2 : 0 ≤ (6 * k - 2) - (10 * k - 4) * (q * B) := by
    have e : 6 * N * ((6 * k - 2) - (10 * k - 4) * (q * B)) =
        6 * N * (6 * k - 2) - q * ((10 * k - 4) * (6 * N)) * B := by linarith
    refine pos_mul_cancel d1 ?_
    rw [e, hq]
    linarith
  have h3 : 0 ≤ r - (p * c + q * B) := by
    have e : (10 * k - 4) * (r - (p * c + q * B)) =
        2 * (r * (5 * k - 2)) - p * (10 * k - 4) * c - (10 * k - 4) * (q * B) := by linarith
    refine pos_mul_cancel d0 ?_
    rw [e, hr, hp]
    linarith
  linarith

/-- Every full purchase guarantee in J(3k) is at most (3k-1)/(5k-2), stated without
    denominators. The bound covers every question lottery and randomized decoder. -/
theorem j_paid_cap {k : ℕ} (hk : 0 < k) {F : Finset (Subtype (JGood k) → Bool)} {v : ℝ}
    (hv : v ∈ PaidSet F (jC k)) : v * (5 * (k : ℝ) - 2) ≤ 3 * (k : ℝ) - 1 := by
  have k1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have n0 : (0 : ℝ) < (Nat.choose (3 * k) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have d0 : (0 : ℝ) < 10 * (k : ℝ) - 4 := by linarith
  have d1 : (0 : ℝ) < 5 * (k : ℝ) - 2 := by linarith
  have d3 : (0 : ℝ) < 6 * (Nat.choose (3 * k) k : ℝ) := by linarith
  have d2 : (0 : ℝ) < (10 * (k : ℝ) - 4) * (6 * (Nat.choose (3 * k) k : ℝ)) :=
    mul_pos d0 d3
  obtain ⟨p, hp⟩ := scale_exists d0 ((k : ℝ) - 1)
  obtain ⟨q, hq⟩ := scale_exists d2 (9 * (k : ℝ) - 3)
  obtain ⟨r, hr⟩ := scale_exists d1 (3 * (k : ℝ) - 1)
  have p0 : 0 ≤ p := pos_mul_cancel d0 (by linarith)
  have q0 : 0 ≤ q := pos_mul_cancel d2 (by linarith)
  have tot : p + q *
      (∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset (Prod (Fin 3) (Fin k))),
        ∑ _j : Prod (Fin 3) Bool, (1 : ℝ)) = 1 := by
    rw [six_sum, set_count]
    exact layer_total k1 hp hq
  have cap : ∀ a b : Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool),
      p * cover a b (jC k (jTop k)) + q * lastSum k a b ≤ r := by
    intro a b
    have c1 := cover_le_one a b (jC k (jTop k))
    rcases a with x | y
    · rcases b with z | w
      · exact layer_algebra k1 n0 c1 hp hq hr (xx_total hk x z)
      · exact layer_algebra k1 n0 c1 hp hq hr (mixed_total hk x w)
    · rcases b with z | w
      · rw [last_comm]
        exact layer_algebra k1 n0 c1 hp hq hr (mixed_total hk z y)
      · exact layer_algebra_y k1 n0 (top_y k y w) hp hq hr (yy_total k y w)
  have h : v ≤ r :=
    layer_dual hv (Finset.powersetCard k (Finset.univ : Finset (Prod (Fin 3) (Fin k))))
      (jTop k) (jLayer k)
      (fun (s : Finset (Prod (Fin 3) (Fin k))) (i : Prod (Fin 3) Bool) =>
        jSet (Prod.mk s (lone i.1 i.2)))
      (fun _ _ => rfl) p0 q0 tot cap
  have h2 := mul_le_mul_of_nonneg_right h d1.le
  linarith

theorem j_bound_algebra {k y : ℝ} (hk : 1 ≤ k) (hy : 3 / 5 ≤ y)
    (h : y * (5 * k - 2) ≤ 3 * k - 1) : y ≤ 3 / 5 + 1 / (5 * (3 * k - 1)) := by
  have d : 0 < 5 * (3 * k - 1) := by linarith
  have a1 : 0 ≤ y - 3 / 5 := by linarith
  have a2 : 0 ≤ 2 * k - 1 := by linarith
  have h1 : 0 ≤ (y - 3 / 5) * (2 * k - 1) := mul_nonneg a1 a2
  have h2 : (y - 3 / 5) * (5 * (3 * k - 1)) ≤ 1 := by linarith
  have h3 : y - 3 / 5 ≤ 1 / (5 * (3 * k - 1)) := (le_div_iff₀ d).mpr h2
  linarith

/-- Proposition (5) for every n = 3k, given that the maximum y is attained. The last
    bound is 3/5 + 1/(5(n-1)). -/
theorem j_upper {k : ℕ} (hk : 0 < k) [Fintype (Subtype (JGood k))]
    {F : Finset (Subtype (JGood k) → Bool)} (hF : Represents F) {y : ℝ}
    (hy : IsGreatest (PaidSet F (jC k)) y) :
    Fintype.card (Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) = 3 * k + 6 ∧
      Admissible F (jC k) (1 / 2) (1 / 3) y ∧ 3 / 5 < y ∧
      y ≤ 3 / 5 + 1 / (5 * (3 * (k : ℝ) - 1)) := by
  have h := j_family hk hF hy
  have k1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  exact ⟨h.1, h.2.1, h.2.2.1, j_bound_algebra k1 h.2.2.1.le (j_paid_cap hk hy.1)⟩

/-! Attainment of y in J(3k), and the unattained infimum at the half target. -/

/-- An indicator is idempotent. -/
theorem ind_sq (p : Prop) [Decidable p] :
    (if p then (1 : ℝ) else 0) * (if p then (1 : ℝ) else 0) =
      (if p then (1 : ℝ) else 0) := by
  by_cases h : p
  · rw [if_pos h, mul_one]
  · rw [if_neg h, mul_zero]

/-- Pair coverage by inclusion and exclusion. -/
theorem cover_split {S : Type} [DecidableEq S] (x y : S) (s : Finset S) :
    cover x y s = (if x ∈ s then (1 : ℝ) else 0) + (if y ∈ s then (1 : ℝ) else 0) -
      (if x ∈ s then (1 : ℝ) else 0) * (if y ∈ s then (1 : ℝ) else 0) := by
  by_cases hx : x ∈ s
  · rw [cover_left hx, if_pos hx]
    linarith
  · unfold cover
    rw [if_neg hx, if_neg hx]
    linarith

/-- One row of the double sum over ordered distinct pairs. -/
theorem pair_row {S : Type} [Fintype S] [DecidableEq S] {n m : ℝ} (f : S → ℝ)
    (hn : (Fintype.card S : ℝ) = n) (hf : ∀ x, f x * f x = f x)
    (hm : (∑ x : S, f x) = m) (x : S) :
    (∑ y : S, (1 - point x y) * (f x + f y - f x * f y)) =
      n * f x + m - f x * m - f x := by
  have e : ∀ y : S, (1 - point x y) * (f x + f y - f x * f y) =
      (f x + f y - f x * f y) - point x y * f x := by
    intro y
    by_cases h : y = x
    · rw [h, point_same, hf x]
      linarith
    · rw [point_ne h]
      linarith
  have a1 : (∑ y : S, (f x + f y - f x * f y)) = n * f x + m - f x * m := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm, hn]
  have s1 : (∑ y : S, point x y) = 1 := (point_simplex x).2
  have a2 : (∑ y : S, point x y * f x) = f x := by
    rw [← Finset.sum_mul, s1, one_mul]
  have a3 : (∑ y : S, (1 - point x y) * (f x + f y - f x * f y)) =
      ∑ y : S, ((f x + f y - f x * f y) - point x y * f x) :=
    Finset.sum_congr rfl (fun y _ => e y)
  rw [a3, Finset.sum_sub_distrib, a1, a2]

/-- Double sum of pair coverage over ordered distinct pairs. The function f is an
    indicator with total m on a set of n elements. -/
theorem pair_total {S : Type} [Fintype S] [DecidableEq S] {n m : ℝ} (f : S → ℝ)
    (hn : (Fintype.card S : ℝ) = n) (hf : ∀ x, f x * f x = f x)
    (hm : (∑ x : S, f x) = m) :
    (∑ i : Prod S S, (1 - point i.1 i.2) * (f i.1 + f i.2 - f i.1 * f i.2)) =
      n * m + n * m - m * m - m := by
  have a1 : (∑ i : Prod S S, (1 - point i.1 i.2) * (f i.1 + f i.2 - f i.1 * f i.2)) =
      ∑ x : S, ∑ y : S, (1 - point x y) * (f x + f y - f x * f y) :=
    Fintype.sum_prod_type
      (fun i : Prod S S => (1 - point i.1 i.2) * (f i.1 + f i.2 - f i.1 * f i.2))
  have a2 : (∑ x : S, ∑ y : S, (1 - point x y) * (f x + f y - f x * f y)) =
      ∑ x : S, (n * f x + m - f x * m - f x) :=
    Finset.sum_congr rfl (fun x _ => pair_row f hn hf hm x)
  have a3 : (∑ x : S, (n * f x + m - f x * m - f x)) = n * m + n * m - m * m - m := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hm, hn]
  exact a1.trans (a2.trans a3)

/-- The uniform law on ordered distinct pairs. -/
theorem pair_weights {S : Type} [Fintype S] [DecidableEq S] {n c : ℝ}
    (hn : (Fintype.card S : ℝ) = n) (hc : 0 ≤ c) (h : c * (n * n - n) = 1) :
    Simplex (fun i : Prod S S => c * (1 - point i.1 i.2)) := by
  have p1 : ∀ i : Prod S S, point i.1 i.2 ≤ 1 := by
    intro i
    by_cases g : i.2 = i.1
    · have e : point i.1 i.2 = 1 := by rw [g, point_same]
      linarith
    · have e : point i.1 i.2 = 0 := point_ne g
      linarith
  have h1 : ∀ i : Prod S S, 0 ≤ c * (1 - point i.1 i.2) := by
    intro i
    have g := p1 i
    exact mul_nonneg hc (by linarith)
  have m1 : (∑ _x : S, (1 : ℝ)) = n := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hn]
  have b1 : (∑ i : Prod S S, (1 - point i.1 i.2)) =
      ∑ i : Prod S S, (1 - point i.1 i.2) * ((1 : ℝ) + 1 - 1 * 1) :=
    Finset.sum_congr rfl (fun i _ => by linarith)
  have b2 : (∑ i : Prod S S, (1 - point i.1 i.2) * ((1 : ℝ) + 1 - 1 * 1)) =
      n * n + n * n - n * n - n :=
    pair_total (fun _ : S => (1 : ℝ)) hn (fun _ => mul_one (1 : ℝ)) m1
  have b : (∑ i : Prod S S, (1 - point i.1 i.2)) = n * n - n := by
    rw [b1, b2]
    linarith
  have h2 : (∑ i : Prod S S, c * (1 - point i.1 i.2)) = 1 := by
    rw [← Finset.mul_sum, b]
    exact h
  exact ⟨h1, h2⟩

theorem x_real (k : ℕ) :
    (Fintype.card (Prod (Fin 3) (Fin k)) : ℝ) = 3 * (k : ℝ) := by
  have g := congrArg (fun n : ℕ => (n : ℝ)) (x_card k)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using g

/-- Coverage of a state of J(3k) by ordered distinct X pairs of common weight c. -/
theorem x_spread {k : ℕ} (c : ℝ)
    (z : Prod (Finset (Prod (Fin 3) (Fin k))) (Fin 3 → Option Bool)) :
    (∑ i : Prod (Prod (Fin 3) (Fin k)) (Prod (Fin 3) (Fin k)),
      c * (1 - point i.1 i.2) * cover (Sum.inl i.1) (Sum.inl i.2) (jSet z)) =
      c * (3 * (k : ℝ) * (z.1.card : ℝ) + 3 * (k : ℝ) * (z.1.card : ℝ) -
        (z.1.card : ℝ) * (z.1.card : ℝ) - (z.1.card : ℝ)) := by
  have t1 : (∑ i : Prod (Prod (Fin 3) (Fin k)) (Prod (Fin 3) (Fin k)),
      (1 - point i.1 i.2) * cover (Sum.inl i.1) (Sum.inl i.2) (jSet z)) =
      ∑ i : Prod (Prod (Fin 3) (Fin k)) (Prod (Fin 3) (Fin k)),
        (1 - point i.1 i.2) *
          ((if Sum.inl i.1 ∈ jSet z then (1 : ℝ) else 0) +
            (if Sum.inl i.2 ∈ jSet z then (1 : ℝ) else 0) -
            (if Sum.inl i.1 ∈ jSet z then (1 : ℝ) else 0) *
              (if Sum.inl i.2 ∈ jSet z then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl (fun i _ =>
      congrArg (fun v : ℝ => (1 - point i.1 i.2) * v)
        (cover_split (Sum.inl i.1) (Sum.inl i.2) (jSet z)))
  have t2 := pair_total
    (fun x : Prod (Fin 3) (Fin k) => (if Sum.inl x ∈ jSet z then (1 : ℝ) else 0))
    (x_real k) (fun x => ind_sq (Sum.inl x ∈ jSet z)) (x_count z)
  have t3 : (∑ i : Prod (Prod (Fin 3) (Fin k)) (Prod (Fin 3) (Fin k)),
      (1 - point i.1 i.2) * cover (Sum.inl i.1) (Sum.inl i.2) (jSet z)) =
      3 * (k : ℝ) * (z.1.card : ℝ) + 3 * (k : ℝ) * (z.1.card : ℝ) -
        (z.1.card : ℝ) * (z.1.card : ℝ) - (z.1.card : ℝ) := t1.trans t2
  rw [← t3, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)

/-- The uniform lottery over distinct X pairs as a full question lottery on J(3k). -/
theorem x_plan {k : ℕ} {F : Finset (Subtype (JGood k) → Bool)} (hF : Represents F)
    {c : ℝ} (hc : 0 ≤ c)
    (h : c * (3 * (k : ℝ) * (3 * (k : ℝ)) - 3 * (k : ℝ)) = 1) :
    Plan F (jC k) 1 (fun ω => c * (3 * (k : ℝ) * (ω.1.1.card : ℝ) +
      3 * (k : ℝ) * (ω.1.1.card : ℝ) -
        (ω.1.1.card : ℝ) * (ω.1.1.card : ℝ) - (ω.1.1.card : ℝ))) := by
  have hw := pair_weights (x_real k) hc h
  have p := plan_pairs hF (jC k) hw
    (fun i : Prod (Prod (Fin 3) (Fin k)) (Prod (Fin 3) (Fin k)) => Sum.inl i.1)
    (fun i : Prod (Prod (Fin 3) (Fin k)) (Prod (Fin 3) (Fin k)) => Sum.inl i.2)
  exact plan_mono p (fun ω => le_of_eq (x_spread c ω.1).symm)

/-- The mixed score exceeds its value on the first layer by e k u (2-3u), where u is
    one third of the number of selected pairs. -/
theorem spread_algebra {k u m e c : ℝ} (hk : 0 ≤ k) (he : 0 ≤ e) (hu : 0 ≤ u)
    (hu2 : 3 * u ≤ 2) (hm : m = 3 * k - 3 * u * k)
    (hc : c * (3 * k * (3 * k) - 3 * k) = 1) :
    (3 * k - 1) * e ≤
      (3 * k - 1) * e * (c * (3 * k * m + 3 * k * m - m * m - m)) +
        (2 * k - 1) * e * u := by
  have h1 : (3 * k - 1) * e * (c * (3 * k * m + 3 * k * m - m * m - m)) =
      c * (3 * k * (3 * k) - 3 * k) * (e * ((1 - u) * (3 * k + 3 * u * k - 1))) := by
    rw [hm]
    linarith
  have h2 : 0 ≤ e * k * (u * (2 - 3 * u)) :=
    mul_nonneg (mul_nonneg he hk) (mul_nonneg hu (by linarith))
  rw [h1, hc]
  linarith

/-- Mixing distinct X pairs with the designated Y pairs attains (3k-1)/(5k-2). Here e is
    the reciprocal of 5k-2. -/
theorem j_value_mem {k : ℕ} (hk : 0 < k) {F : Finset (Subtype (JGood k) → Bool)}
    (hF : Represents F) {e : ℝ} (he : e * (5 * (k : ℝ) - 2) = 1) :
    (3 * (k : ℝ) - 1) * e ∈ PaidSet F (jC k) := by
  have k1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have k0 : (0 : ℝ) ≤ (k : ℝ) := by linarith
  have d1 : (0 : ℝ) < 5 * (k : ℝ) - 2 := by linarith
  have e0 : 0 ≤ e := pos_mul_cancel d1 (by linarith)
  have n0 : (0 : ℝ) < 3 * (k : ℝ) * (3 * (k : ℝ)) - 3 * (k : ℝ) := by
    have g : (0 : ℝ) < 3 * (k : ℝ) * (3 * (k : ℝ) - 1) :=
      mul_pos (by linarith) (by linarith)
    linarith
  obtain ⟨c, hc⟩ := scale_exists n0 1
  have c0 : 0 ≤ c := pos_mul_cancel n0 (by linarith)
  have a0 : 0 ≤ (3 * (k : ℝ) - 1) * e := mul_nonneg (by linarith) e0
  have b0 : 0 ≤ (2 * (k : ℝ) - 1) * e := mul_nonneg (by linarith) e0
  have P := plan_add (plan_smul a0 (x_plan hF c0 hc)) (plan_smul b0 (y_plan hF))
  have tot : (3 * (k : ℝ) - 1) * e * 1 + (2 * (k : ℝ) - 1) * e * 1 = 1 := by linarith
  rw [tot] at P
  have P2 : Plan F (jC k) 1 (fun _ => (3 * (k : ℝ) - 1) * e) := by
    refine plan_mono P ?_
    intro ω
    have g1 : (ω.1.1.card : ℝ) + (picked ω.1.2 : ℝ) * (k : ℝ) = 3 * (k : ℝ) := by
      have g := congrArg (fun n : ℕ => (n : ℝ)) ω.2.2
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using g
    have g2 : (picked ω.1.2 : ℝ) ≤ 2 := picked_le ω.2
    have g3 : (0 : ℝ) ≤ (picked ω.1.2 : ℝ) := Nat.cast_nonneg _
    have g5 : 3 * ((picked ω.1.2 : ℝ) / 3) = (picked ω.1.2 : ℝ) := by linarith
    have g6 : (ω.1.1.card : ℝ) =
        3 * (k : ℝ) - 3 * ((picked ω.1.2 : ℝ) / 3) * (k : ℝ) := by
      rw [g5]
      linarith
    have g7 : 3 * ((picked ω.1.2 : ℝ) / 3) ≤ 2 := by
      rw [g5]
      exact g2
    have g8 : 0 ≤ (picked ω.1.2 : ℝ) / 3 := by linarith
    exact spread_algebra k0 e0 g8 g7 g6 hc
  obtain ⟨l, v, hl, hv, hs⟩ := plan_realize
    (Sum.inr (Prod.mk 0 true) : Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) P2
  exact ⟨l, v, hl, hv, hs⟩

/-- Exact full purchase value y(J(3k)) = (3k-1)/(5k-2), attained for every k ≥ 1. -/
theorem j_exact {k : ℕ} (hk : 0 < k) {F : Finset (Subtype (JGood k) → Bool)}
    (hF : Represents F) :
    IsGreatest (PaidSet F (jC k)) ((3 * (k : ℝ) - 1) / (5 * (k : ℝ) - 2)) := by
  have k1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have d1 : (0 : ℝ) < 5 * (k : ℝ) - 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact j_value_mem hk hF (inv_mul_cancel₀ d1.ne')
  · intro s hs
    exact (le_div_iff₀ d1).mpr (j_paid_cap hk hs)

/-- Proposition (5) for every n = 3k, with no attainment hypothesis. The case n = 3 has
    y = 2/3 by j_three. -/
theorem j_complete {k : ℕ} (hk : 0 < k) [Fintype (Subtype (JGood k))]
    {F : Finset (Subtype (JGood k) → Bool)} (hF : Represents F) :
    IsGreatest (PaidSet F (jC k)) ((3 * (k : ℝ) - 1) / (5 * (k : ℝ) - 2)) ∧
      Fintype.card (Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool)) = 3 * k + 6 ∧
      Admissible F (jC k) (1 / 2) (1 / 3) ((3 * (k : ℝ) - 1) / (5 * (k : ℝ) - 2)) ∧
      3 / 5 < (3 * (k : ℝ) - 1) / (5 * (k : ℝ) - 2) ∧
      (3 * (k : ℝ) - 1) / (5 * (k : ℝ) - 2) ≤ 3 / 5 + 1 / (5 * (3 * (k : ℝ) - 1)) :=
  ⟨j_exact hk hF, j_upper hk hF (j_exact hk hF)⟩

/-- Values y of all finite admissible problems with t = 1/2 and x = 1/3. -/
def HalfValues : Set ℝ :=
  setOf (fun y : ℝ => ∃ (Ω A : Type) (_ : Fintype Ω) (_ : Fintype A)
    (F : Finset (Ω → Bool)) (C : Ω → Finset A), Admissible F C (1 / 2) (1 / 3) y)

theorem half_values_gt {y : ℝ} (hy : y ∈ HalfValues) : 3 / 5 < y := by
  obtain ⟨Ω, A, i1, i2, F, C, adm⟩ := hy
  have i3 : DecidableEq A := Classical.decEq A
  exact half_target_value_gt adm

theorem j_value_half {k : ℕ} (hk : 0 < k) :
    (3 * (k : ℝ) - 1) / (5 * (k : ℝ) - 2) ∈ HalfValues := by
  have i1 : Finite (Subtype (JGood k)) := j_finite k
  have i2 : Fintype (Subtype (JGood k)) := Fintype.ofFinite (Subtype (JGood k))
  obtain ⟨F, hF⟩ := represents_exists (jTop k)
  exact ⟨Subtype (JGood k), Sum (Prod (Fin 3) (Fin k)) (Prod (Fin 3) Bool), i2,
    inferInstance, F, jC k, j_admissible hk hF (j_exact hk hF)⟩

/-- Second sentence of proposition (4). The infimum 3/5 is not attained. -/
theorem half_infimum : IsGLB HalfValues (3 / 5) ∧ Not ((3 / 5 : ℝ) ∈ HalfValues) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    exact (half_values_gt hy).le
  · intro b hb
    refine not_lt.mp (fun h => ?_)
    have e0 : 0 < 5 * b - 3 := by linarith
    obtain ⟨p, hp⟩ := scale_exists e0 1
    obtain ⟨n, hn⟩ := exists_nat_gt p
    have h1 : p * (5 * b - 3) < (n : ℝ) * (5 * b - 3) := mul_lt_mul_of_pos_right hn e0
    have n0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hk : 0 < n + 1 := Nat.succ_pos n
    have h2 : b ≤ (3 * ((n + 1 : ℕ) : ℝ) - 1) / (5 * ((n + 1 : ℕ) : ℝ) - 2) :=
      hb (j_value_half hk)
    have c1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
    have d : (0 : ℝ) < 5 * ((n + 1 : ℕ) : ℝ) - 2 := by
      rw [c1]
      linarith
    have h3 := (le_div_iff₀ d).mp h2
    rw [c1] at h3
    linarith
  · intro h
    exact lt_irrefl _ (half_values_gt h)

/-- Proposition (4) in full. -/
theorem half_target :
    (∀ (Ω A : Type) [Fintype Ω] [Fintype A] (F : Finset (Ω → Bool)) (C : Ω → Finset A)
      (x y : ℝ), Admissible F C (1 / 2) x y → 3 / 5 < y) ∧
      IsGLB HalfValues (3 / 5) ∧ Not ((3 / 5 : ℝ) ∈ HalfValues) := by
  refine ⟨?_, half_infimum⟩
  intro Ω A i1 i2 F C x y adm
  have i3 : DecidableEq A := Classical.decEq A
  exact half_target_value_gt adm

end BinaryAdvice

namespace BinaryAdvice

/-! Lifting the same-question comparison between an eligibility witness and a refit from
deterministic decoders to randomized decoders and thinned question lotteries. -/

/-- The action selected by either answer is covered by the pair of both actions. -/
theorem bit_cover {A : Type} [DecidableEq A] (a : Bool → A) (b : Bool) (D : Finset A) :
    (if a b ∈ D then (1 : ℝ) else 0) ≤ cover (a true) (a false) D := by
  by_cases h : a b ∈ D
  · rw [if_pos h]
    have hc : cover (a true) (a false) D = 1 := by
      cases b
      · exact cover_right h
      · exact cover_left h
    exact le_of_eq hc.symm
  · rw [if_neg h]
    exact cover_nonneg _ _ _

/-- Some single action does at least as well as a random action under given weights. -/
theorem pick_action {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] (P : I → ℝ)
    (D : I → Finset A) {u : A → ℝ} (hu : Simplex u) :
    ∃ a : A, (∑ i, P i * hit u (D i)) ≤
      ∑ i, P i * (if a ∈ D i then (1 : ℝ) else 0) := by
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset A) with he | hne
  · exfalso
    have h1 : (∑ s, u s) = 1 := hu.2
    rw [he, Finset.sum_empty] at h1
    exact zero_ne_one h1
  · obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset A)
      (fun b => ∑ i, P i * (if b ∈ D i then (1 : ℝ) else 0)) hne
    exact ⟨a, hit_avg_le (C := D) hu (fun i => i) (fun b => ha b (Finset.mem_univ b))⟩

/-- Some deterministic decoder of the same question does at least as well as a
    randomized decoder under given weights. -/
theorem pick_decoder {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] (P : I → ℝ)
    (g : I → Bool) (D : I → Finset A) {v : Bool → A → ℝ} (hv : ∀ b, Simplex (v b)) :
    ∃ a : Bool → A, (∑ i, P i * hit (v (g i)) (D i)) ≤
      ∑ i, P i * (if a (g i) ∈ D i then (1 : ℝ) else 0) := by
  have hsp : ∀ G : Bool → I → ℝ, (∑ i, P i * G (g i) i) =
      (∑ i, (if g i = true then P i else (0 : ℝ)) * G true i) +
        (∑ i, (if g i = true then (0 : ℝ) else P i) * G false i) := by
    intro G
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases g i
    · simp
    · simp
  obtain ⟨a, ha⟩ := pick_action (fun i => if g i = true then P i else (0 : ℝ)) D (hv true)
  obtain ⟨b, hb⟩ := pick_action (fun i => if g i = true then (0 : ℝ) else P i) D (hv false)
  have h1 : (∑ i, P i * hit (v (g i)) (D i)) =
      (∑ i, (if g i = true then P i else (0 : ℝ)) * hit (v true) (D i)) +
        (∑ i, (if g i = true then (0 : ℝ) else P i) * hit (v false) (D i)) :=
    hsp (fun c i => hit (v c) (D i))
  have h2 : (∑ i, P i * (if (cond (g i) a b) ∈ D i then (1 : ℝ) else 0)) =
      (∑ i, (if g i = true then P i else (0 : ℝ)) * (if a ∈ D i then (1 : ℝ) else 0)) +
        (∑ i, (if g i = true then (0 : ℝ) else P i) * (if b ∈ D i then (1 : ℝ) else 0)) :=
    hsp (fun c i => if (cond c a b) ∈ D i then (1 : ℝ) else 0)
  refine ⟨fun c => cond c a b, ?_⟩
  exact le_trans (le_of_eq h1) (le_trans (add_le_add ha hb) (le_of_eq h2.symm))

/-- A pair certificate bounds a randomized decoder of any single question. -/
theorem question_cap {Ω A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    {C : Ω → Finset A} {Q : J → ℝ} (hQ : ∀ j, 0 ≤ Q j) (d : J → Ω) (f : Ω → Bool) {Y : ℝ}
    (cap : ∀ a b, (∑ j, Q j * cover a b (C (d j))) ≤ Y)
    {w : Bool → A → ℝ} (hw : ∀ b, Simplex (w b)) :
    (∑ j, Q j * hit (w (f (d j))) (C (d j))) ≤ Y := by
  obtain ⟨a, ha⟩ := pick_decoder Q (fun j => f (d j)) (fun j => C (d j)) hw
  have hstep : (∑ j, Q j * (if a (f (d j)) ∈ C (d j) then (1 : ℝ) else 0)) ≤
      ∑ j, Q j * cover (a true) (a false) (C (d j)) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    exact mul_le_mul_of_nonneg_left (bit_cover a (f (d j)) (C (d j))) (hQ j)
  exact le_trans ha (le_trans hstep (cap (a true) (a false)))

/-- The comparison of witness and refit on one question passes from deterministic to
    randomized decoders, under two possibly different priors. -/
theorem refit_compare {Ω A I J : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype J]
    {C : Ω → Finset A} {P : I → ℝ} {Q : J → ℝ} (e : I → Ω) (d : J → Ω) (f : Ω → Bool)
    {Y k : ℝ} (hk : 0 ≤ k)
    (cmp : ∀ a b : Bool → A,
      (∑ i, P i * (if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) ≤
        Y + k * (Y - ∑ j, Q j * (if a (f (d j)) ∈ C (d j) then (1 : ℝ) else 0)))
    {w v : Bool → A → ℝ} (hw : ∀ b, Simplex (w b)) (hv : ∀ b, Simplex (v b)) :
    (∑ i, P i * hit (v (f (e i))) (C (e i))) ≤
      Y + k * (Y - ∑ j, Q j * hit (w (f (d j))) (C (d j))) := by
  obtain ⟨a, ha⟩ := pick_decoder Q (fun j => f (d j)) (fun j => C (d j)) hw
  obtain ⟨b, hb⟩ := pick_decoder P (fun i => f (e i)) (fun i => C (e i)) hv
  have ha' : (∑ j, Q j * hit (w (f (d j))) (C (d j))) ≤
      ∑ j, Q j * (if a (f (d j)) ∈ C (d j) then (1 : ℝ) else 0) := ha
  have hb' : (∑ i, P i * hit (v (f (e i))) (C (e i))) ≤
      ∑ i, P i * (if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0) := hb
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left ha' Y) hk
  have hc := cmp a b
  linarith

/-- Average paid success, grouped by question. -/
theorem paid_avg {Ω A I : Type} [Fintype I] (F : Finset (Ω → Bool)) (C : Ω → Finset A)
    (P : I → ℝ) (e : I → Ω) (l : (Ω → Bool) → ℝ) (v : (Ω → Bool) → Bool → A → ℝ) :
    (∑ i, P i * paid F C l v (e i)) =
      ∑ f ∈ F, l f * (∑ i, P i * hit (v f (f (e i))) (C (e i))) := by
  simp only [paid, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun i _ => ?_))
  exact mul_left_comm _ _ _

/-- Summing questionwise comparisons over a full lottery l with purchased masses p. -/
theorem lottery_sum {H : Type} (F : Finset H) {p l S T : H → ℝ} {Y k : ℝ}
    (hl : (∑ f ∈ F, l f) = 1)
    (h : ∀ f ∈ F, p f * S f ≤ p f * Y + k * (l f * (Y - T f))) :
    (∑ f ∈ F, p f * S f) ≤
      (∑ f ∈ F, p f) * Y + k * (Y - ∑ f ∈ F, l f * T f) := by
  have hY : (∑ f ∈ F, l f * Y) = Y := by
    rw [← Finset.sum_mul, hl, one_mul]
  have e2 : (∑ f ∈ F, l f * (Y - T f)) = Y - ∑ f ∈ F, l f * T f := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hY]
  have e1 : (∑ f ∈ F, (p f * Y + k * (l f * (Y - T f)))) =
      (∑ f ∈ F, p f) * Y + k * (Y - ∑ f ∈ F, l f * T f) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, e2]
  exact le_trans (Finset.sum_le_sum h) (le_of_eq e1)

/-- Lower certificate for the refitted thinning rate. The prior P bounds unpaid play and
    refits, the prior Q bounds witnesses, and cmp compares deterministic witnesses and
    refits of the same question. The witness and the refit may differ. -/
theorem thinned_dual {Ω A I J : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype J]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {P : I → ℝ} {Q : J → ℝ}
    (hP : Simplex P) (hQ : Simplex Q) (e : I → Ω) (d : J → Ω) {K Y k t η q : ℝ}
    (hk : 0 ≤ k)
    (cap1 : ∀ a, (∑ i, P i * (if a ∈ C (e i) then (1 : ℝ) else 0)) ≤ K)
    (cap2 : ∀ a b, (∑ j, Q j * cover a b (C (d j))) ≤ Y)
    (cmp : ∀ f ∈ F, ∀ a b : Bool → A,
      (∑ i, P i * (if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) ≤
        Y + k * (Y - ∑ j, Q j * (if a (f (d j)) ∈ C (d j) then (1 : ℝ) else 0)))
    (hq : q ∈ ThinnedSet F C t Y η) : t ≤ (1 - q) * K + q * Y + k * η := by
  obtain ⟨l, p, u, v, ⟨hl, w, hw, hwy⟩, hp, hu, hv, hs, hqq⟩ := hq
  have hl1 : (∑ f ∈ F, l f) = 1 := hl.2
  have hle : (∑ f ∈ F, p f) ≤ ∑ f ∈ F, l f :=
    Finset.sum_le_sum (fun f hf => (hp f hf).2)
  have hq1 : 0 ≤ 1 - q := by
    rw [hqq]
    linarith
  have hB : t ≤ ∑ i, P i * joint F C p u v (e i) := const_avg hP (fun i => hs (e i))
  have hR : Y - η ≤ ∑ j, Q j * paid F C l w (d j) := const_avg hQ (fun j => hwy (d j))
  have hsplit : (∑ i, P i * joint F C p u v (e i)) =
      (1 - q) * (∑ i, P i * hit u (C (e i))) + ∑ i, P i * paid F C p v (e i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hj : joint F C p u v (e i) =
        (1 - ∑ f ∈ F, p f) * hit u (C (e i)) + paid F C p v (e i) := rfl
    rw [hj, ← hqq, mul_add, mul_left_comm]
  have hfree : (∑ i, P i * hit u (C (e i))) ≤ K := hit_avg_le (C := C) hu e cap1
  have hcmp : ∀ f ∈ F, p f * (∑ i, P i * hit (v f (f (e i))) (C (e i))) ≤
      p f * Y + k * (l f * (Y - ∑ j, Q j * hit (w f (f (d j))) (C (d j)))) := by
    intro f hf
    have h1 : (∑ i, P i * hit (v f (f (e i))) (C (e i))) ≤
        Y + k * (Y - ∑ j, Q j * hit (w f (f (d j))) (C (d j))) :=
      refit_compare (C := C) (P := P) (Q := Q) e d f hk (cmp f hf) (w := w f) (v := v f)
        (hw f hf) (hv f hf)
    have h2 : (∑ j, Q j * hit (w f (f (d j))) (C (d j))) ≤ Y :=
      question_cap (C := C) hQ.1 d f cap2 (w := w f) (hw f hf)
    have h3 := mul_le_mul_of_nonneg_left h1 (hp f hf).1
    have h4 := mul_le_mul_of_nonneg_right (hp f hf).2
      (mul_nonneg hk (sub_nonneg.mpr h2))
    linarith
  have hsum : (∑ f ∈ F, p f * (∑ i, P i * hit (v f (f (e i))) (C (e i)))) ≤
      (∑ f ∈ F, p f) * Y +
        k * (Y - ∑ f ∈ F, l f * (∑ j, Q j * hit (w f (f (d j))) (C (d j)))) :=
    lottery_sum F (S := fun f => ∑ i, P i * hit (v f (f (e i))) (C (e i)))
      (T := fun f => ∑ j, Q j * hit (w f (f (d j))) (C (d j))) hl1 hcmp
  rw [← paid_avg F C P e p v, ← paid_avg F C Q d l w, ← hqq] at hsum
  have hslack : k * (Y - ∑ j, Q j * paid F C l w (d j)) ≤ k * η :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  have hK := mul_le_mul_of_nonneg_left hfree hq1
  rw [hsplit] at hB
  linarith

/-! The same-question comparison from pair certificates and an orientation flip. This
reduces the hypothesis cmp of thinned_dual to coverage bounds and an involution of the
states that keeps the witness actions and exchanges the refit actions. -/

theorem ind_ge (p : Prop) [Decidable p] : 0 ≤ (if p then (1 : ℝ) else 0) := by
  by_cases h : p
  · rw [if_pos h]
    exact zero_le_one
  · exact le_of_eq (if_neg h).symm

theorem ind_le (p : Prop) [Decidable p] : (if p then (1 : ℝ) else 0) ≤ 1 := by
  by_cases h : p
  · exact le_of_eq (if_pos h)
  · rw [if_neg h]
    exact zero_le_one

/-- Two states D and E accept the same witness actions and opposite refit actions. The
    answers c and d are arbitrary. -/
theorem flip_state {A : Type} [DecidableEq A] (a b : Bool → A) (c d : Bool)
    {D E : Finset A} (ha : ∀ o, a o ∈ E ↔ a o ∈ D)
    (hb : ∀ o, b o ∈ E ↔ Not (b o ∈ D)) :
    ((if b c ∈ D then (1 : ℝ) else 0) + (if b d ∈ E then (1 : ℝ) else 0)) +
        ((if a c ∈ D then (1 : ℝ) else 0) + (if a d ∈ E then (1 : ℝ) else 0)) ≤
      2 + ((if a true ∈ D then (1 : ℝ) else 0) +
        (if a false ∈ D then (1 : ℝ) else 0)) := by
  have hA : ∀ o, (if a o ∈ E then (1 : ℝ) else 0) =
      (if a o ∈ D then (1 : ℝ) else 0) := by
    intro o
    by_cases h : a o ∈ D
    · have hE : a o ∈ E := (ha o).mpr h
      rw [if_pos h, if_pos hE]
    · have hE : Not (a o ∈ E) := fun h' => h ((ha o).mp h')
      rw [if_neg h, if_neg hE]
  have hB : ∀ o, (if b o ∈ D then (1 : ℝ) else 0) +
      (if b o ∈ E then (1 : ℝ) else 0) = 1 := by
    intro o
    by_cases h : b o ∈ D
    · have hE : Not (b o ∈ E) := fun h' => (hb o).mp h' h
      rw [if_pos h, if_neg hE, add_zero]
    · have hE : b o ∈ E := (hb o).mpr h
      rw [if_neg h, if_pos hE, zero_add]
  have a1 := ind_le (a true ∈ D)
  have a2 := ind_le (a false ∈ D)
  have a3 := ind_ge (a true ∈ D)
  have a4 := ind_ge (a false ∈ D)
  have b1 := ind_le (b true ∈ D)
  have b2 := ind_le (b false ∈ D)
  have b3 := ind_le (b true ∈ E)
  have b4 := ind_le (b false ∈ E)
  have hA1 := hA true
  have hA2 := hA false
  have hB1 := hB true
  have hB2 := hB false
  cases c
  · cases d
    · linarith
    · linarith
  · cases d
    · linarith
    · linarith

/-- Averaged flip bound. The witness a and the refit b answer the same question f. Twice
    the sum of their successes is at most two plus the two witness singleton scores. -/
theorem flip_compare {Ω A I : Type} [DecidableEq A] [Fintype I] {C : Ω → Finset A}
    {P : I → ℝ} (hP : ∀ i, 0 ≤ P i) (e : I → Ω) (f : Ω → Bool) (a b : Bool → A)
    (r : I → I) (hinv : ∀ i, r (r i) = i) (hr : ∀ i, P (r i) = P i)
    (ha : ∀ i, Not (P i = 0) → ∀ o, a o ∈ C (e (r i)) ↔ a o ∈ C (e i))
    (hb : ∀ i, Not (P i = 0) → ∀ o, b o ∈ C (e (r i)) ↔ Not (b o ∈ C (e i))) :
    2 * ((∑ i, P i * (if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) +
        ∑ i, P i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) ≤
      2 * (∑ i, P i) + ((∑ i, P i * (if a true ∈ C (e i) then (1 : ℝ) else 0)) +
        ∑ i, P i * (if a false ∈ C (e i) then (1 : ℝ) else 0)) := by
  have hre : ∀ G : I → ℝ, (∑ i, P i * G (r i)) = ∑ i, P i * G i := by
    intro G
    have h1 : (∑ i, P i * G (r i)) = ∑ i, P (r i) * G (r i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hr i]
    have h2 : (∑ i, P (r i) * G (r i)) = ∑ i, P i * G i :=
      Equiv.sum_comp (Equiv.mk r r hinv hinv) (fun i => P i * G i)
    exact Eq.trans h1 h2
  have hb1 : (∑ i, P i * (if b (f (e (r i))) ∈ C (e (r i)) then (1 : ℝ) else 0)) =
      ∑ i, P i * (if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0) :=
    hre (fun i => if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)
  have ha1 : (∑ i, P i * (if a (f (e (r i))) ∈ C (e (r i)) then (1 : ℝ) else 0)) =
      ∑ i, P i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0) :=
    hre (fun i => if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)
  have hpt : (∑ i, P i * (((if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0) +
          (if b (f (e (r i))) ∈ C (e (r i)) then (1 : ℝ) else 0)) +
        ((if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0) +
          (if a (f (e (r i))) ∈ C (e (r i)) then (1 : ℝ) else 0)))) ≤
      ∑ i, P i * (2 + ((if a true ∈ C (e i) then (1 : ℝ) else 0) +
        (if a false ∈ C (e i) then (1 : ℝ) else 0))) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases hi : P i = 0
    · exact le_of_eq (by rw [hi, zero_mul, zero_mul])
    · exact mul_le_mul_of_nonneg_left
        (flip_state a b (f (e i)) (f (e (r i))) (ha i hi) (hb i hi)) (hP i)
  simp only [mul_add, Finset.sum_add_distrib] at hpt
  have h2 : (∑ i, P i * 2) = (∑ i, P i) * 2 := by
    rw [Finset.sum_mul]
  linarith

/-- If Q dominates c times P, then a pointwise deficit has Q-average at least c times
    its P-average. -/
theorem refit_gap {I : Type} [Fintype I] {P Q V S : I → ℝ} {c : ℝ}
    (dom : ∀ i, c * P i ≤ Q i) (h : ∀ i, S i ≤ V i) :
    c * ((∑ i, P i * V i) - ∑ i, P i * S i) ≤
      (∑ i, Q i * V i) - ∑ i, Q i * S i := by
  have h1 : (∑ i, (c * P i) * (V i - S i)) ≤ ∑ i, Q i * (V i - S i) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact mul_le_mul_of_nonneg_right (dom i) (sub_nonneg.mpr (h i))
  have h2 : (∑ i, (c * P i) * (V i - S i)) = c * ∑ i, P i * (V i - S i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
  have h3 : (∑ i, P i * (V i - S i)) = (∑ i, P i * V i) - ∑ i, P i * S i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h4 : (∑ i, Q i * (V i - S i)) = (∑ i, Q i * V i) - ∑ i, Q i * S i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h2, h3, h4] at h1
  exact h1

/-- A deterministic decoder succeeds on average at most as often as its pair covers. -/
theorem avg_bit {Ω A I : Type} [DecidableEq A] [Fintype I] {C : Ω → Finset A}
    {P : I → ℝ} (hP : ∀ i, 0 ≤ P i) (e : I → Ω) (f : Ω → Bool) (a : Bool → A) :
    (∑ i, P i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) ≤
      ∑ i, P i * cover (a true) (a false) (C (e i)) := by
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (bit_cover a (f (e i)) (C (e i))) (hP i)

/-- Comparison when the witness pair misses the full value by at least L. -/
theorem gap_refit {Ω A I : Type} [DecidableEq A] [Fintype I] {C : Ω → Finset A}
    {P Q : I → ℝ} (hP : Simplex P) (hQ : Simplex Q) (e : I → Ω) (f : Ω → Bool)
    (a b : Bool → A) {Y L k : ℝ} (hk : 0 ≤ k) (hL : 1 - Y ≤ k * L)
    (cap : (∑ i, Q i * cover (a true) (a false) (C (e i))) ≤ Y - L) :
    (∑ i, P i * (if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) ≤
      Y + k * (Y - ∑ i, Q i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) := by
  have h1 : (∑ i, P i * (if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) ≤
      ∑ i, P i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h := mul_le_mul_of_nonneg_left (ind_le (b (f (e i)) ∈ C (e i))) (hP.1 i)
    linarith
  have h2 : (∑ i, P i) = 1 := hP.2
  have h3 := avg_bit (C := C) hQ.1 e f a
  have h4 : L ≤ Y - ∑ i, Q i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0) := by
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hk
  linarith

/-- Comparison when the refit pair covers at most the full value. -/
theorem cover_refit {Ω A I : Type} [DecidableEq A] [Fintype I] {C : Ω → Finset A}
    {P Q : I → ℝ} (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) (e : I → Ω) (f : Ω → Bool)
    (a b : Bool → A) {Y k : ℝ} (hk : 0 ≤ k)
    (capP : (∑ i, P i * cover (b true) (b false) (C (e i))) ≤ Y)
    (capQ : (∑ i, Q i * cover (a true) (a false) (C (e i))) ≤ Y) :
    (∑ i, P i * (if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) ≤
      Y + k * (Y - ∑ i, Q i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) := by
  have h1 := avg_bit (C := C) hP e f b
  have h2 := avg_bit (C := C) hQ e f a
  have h3 : 0 ≤ Y - ∑ i, Q i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0) := by
    linarith
  have h4 := mul_nonneg hk h3
  linarith

/-- An involution of the prior P that, on its support, preserves acceptance of the
    witness actions a and reverses acceptance of the refit actions b. -/
def Flips {Ω A I : Type} (C : Ω → Finset A) (P : I → ℝ) (e : I → Ω)
    (a b : Bool → A) : Prop :=
  ∃ r : I → I, (∀ i, r (r i) = i) ∧ (∀ i, P (r i) = P i) ∧
    (∀ i, Not (P i = 0) → ∀ o, a o ∈ C (e (r i)) ↔ a o ∈ C (e i)) ∧
    (∀ i, Not (P i = 0) → ∀ o, b o ∈ C (e (r i)) ↔ Not (b o ∈ C (e i)))

/-- Comparison for a refit whose orientation is independent of the witness actions. -/
theorem flip_refit {Ω A I : Type} [DecidableEq A] [Fintype I] {C : Ω → Finset A}
    {P Q : I → ℝ} (hP : Simplex P) (e : I → Ω) (f : Ω → Bool) (a b : Bool → A)
    {K Y c k : ℝ} (hk : 0 ≤ k) (hkc : 1 ≤ k * c) (dom : ∀ i, c * P i ≤ Q i)
    (cap1 : ∀ x, (∑ i, P i * (if x ∈ C (e i) then (1 : ℝ) else 0)) ≤ K)
    (capQ : (∑ i, Q i * cover (a true) (a false) (C (e i))) ≤ Y)
    (low : 1 + K - Y ≤ ∑ i, P i * cover (a true) (a false) (C (e i)))
    (hf : Flips C P e a b) :
    (∑ i, P i * (if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) ≤
      Y + k * (Y - ∑ i, Q i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) := by
  obtain ⟨r, hinv, hr, ha, hb⟩ := hf
  have h1 := flip_compare (C := C) hP.1 e f a b r hinv hr ha hb
  have h2 : (∑ i, P i) = 1 := hP.2
  have hT := cap1 (a true)
  have hF := cap1 (a false)
  have hg : c * ((∑ i, P i * cover (a true) (a false) (C (e i))) -
        ∑ i, P i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) ≤
      (∑ i, Q i * cover (a true) (a false) (C (e i))) -
        ∑ i, Q i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0) :=
    refit_gap (V := fun i => cover (a true) (a false) (C (e i)))
      (S := fun i => if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0) dom
      (fun i => bit_cover a (f (e i)) (C (e i)))
  have hb1 := avg_bit (C := C) hP.1 e f a
  have hl : 0 ≤ (∑ i, P i * cover (a true) (a false) (C (e i))) -
      ∑ i, P i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0) := sub_nonneg.mpr hb1
  have m1 := mul_le_mul_of_nonneg_left hg hk
  have m2 := mul_le_mul_of_nonneg_right hkc hl
  have m3 := mul_le_mul_of_nonneg_left capQ hk
  linarith

/-- The thinning bound with the same-question comparison derived from pair certificates.
    Each witness pair a and refit pair b falls in one of three cases. -/
theorem thinned_refit {Ω A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {P Q : I → ℝ} (hP : Simplex P)
    (hQ : Simplex Q) (e : I → Ω) {K Y L c k t η q : ℝ} (hk : 0 ≤ k)
    (hL : 1 - Y ≤ k * L) (hkc : 1 ≤ k * c) (dom : ∀ i, c * P i ≤ Q i)
    (cap1 : ∀ a, (∑ i, P i * (if a ∈ C (e i) then (1 : ℝ) else 0)) ≤ K)
    (cap2 : ∀ a b, (∑ i, Q i * cover a b (C (e i))) ≤ Y)
    (pairs : ∀ a b : Bool → A,
      Or ((∑ i, Q i * cover (a true) (a false) (C (e i))) ≤ Y - L)
        (Or ((∑ i, P i * cover (b true) (b false) (C (e i))) ≤ Y)
          ((1 + K - Y ≤ ∑ i, P i * cover (a true) (a false) (C (e i))) ∧
            Flips C P e a b)))
    (hq : q ∈ ThinnedSet F C t Y η) : t ≤ (1 - q) * K + q * Y + k * η := by
  have hcmp : ∀ f ∈ F, ∀ a b : Bool → A,
      (∑ i, P i * (if b (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) ≤
        Y + k * (Y - ∑ i, Q i * (if a (f (e i)) ∈ C (e i) then (1 : ℝ) else 0)) := by
    intro f _ a b
    have hQa := cap2 (a true) (a false)
    rcases pairs a b with h | h | h
    · exact gap_refit (C := C) hP hQ e f a b hk hL h
    · exact cover_refit (C := C) hP.1 hQ.1 e f a b hk h hQa
    · exact flip_refit (C := C) hP e f a b hk hkc dom cap1 hQa h.1 h.2
  exact thinned_dual (C := C) hP hQ e e hk cap1 cap2 hcmp hq

theorem quot_mul {a b : ℝ} (hb : 0 < b) : a / b * b = a := by
  have hne : Not (b = 0) := by
    intro h0
    linarith
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]

theorem scaled_eq {m L z w : ℝ} (hm : m * L = 1) (hz : z * L = w) : z = m * w := by
  rw [← hz, mul_left_comm, hm, mul_one]

/-- Solving the averaged target inequality at t = 3/4 for the purchase rate. Here s is
    the zero-slack rate 1/(4(Y-1/2)) and g is the slack divided by L. -/
theorem rate_rearrange {Y q g s : ℝ} (hs0 : 0 ≤ s) (hs : s * (4 * (Y - 1 / 2)) = 1)
    (h : 3 / 4 ≤ (1 - q) * (1 / 2) + q * Y + (1 - Y) * g) :
    s - (2 * s - 1) * g ≤ q := by
  have h1 : s * (3 / 4) ≤ s * ((1 - q) * (1 / 2) + q * Y + (1 - Y) * g) :=
    mul_le_mul_of_nonneg_left h hs0
  have h2 : s * (4 * (Y - 1 / 2)) * q = 1 * q := by
    rw [hs]
  have h3 : s * (4 * (Y - 1 / 2)) * g = 1 * g := by
    rw [hs]
  linarith

/-- Lower half of the exact rate in proposition (1), from finite certificates. With
    s = 1/(4(Y-1/2)), every refitted thinning rate at t = 3/4 is at least
    s - (2s-1)η/L. -/
theorem rate_certificate {Ω A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {P Q : I → ℝ} (hP : Simplex P)
    (hQ : Simplex Q) (e : I → Ω) {Y L c η q : ℝ} (hY0 : 1 / 2 < Y) (hY1 : Y ≤ 1)
    (hL : 0 < L) (hc : L ≤ (1 - Y) * c) (dom : ∀ i, c * P i ≤ Q i)
    (cap1 : ∀ a, (∑ i, P i * (if a ∈ C (e i) then (1 : ℝ) else 0)) ≤ 1 / 2)
    (cap2 : ∀ a b, (∑ i, Q i * cover a b (C (e i))) ≤ Y)
    (pairs : ∀ a b : Bool → A,
      Or ((∑ i, Q i * cover (a true) (a false) (C (e i))) ≤ Y - L)
        (Or ((∑ i, P i * cover (b true) (b false) (C (e i))) ≤ Y)
          ((1 + 1 / 2 - Y ≤ ∑ i, P i * cover (a true) (a false) (C (e i))) ∧
            Flips C P e a b)))
    (hq : q ∈ ThinnedSet F C (3 / 4) Y η) :
    1 / (4 * (Y - 1 / 2)) - (2 * (1 / (4 * (Y - 1 / 2))) - 1) * (η / L) ≤ q := by
  have hm : 1 / L * L = 1 := quot_mul hL
  have hm0 : 0 ≤ 1 / L := div_nonneg zero_le_one (le_of_lt hL)
  have hk : 0 ≤ (1 - Y) * (1 / L) := mul_nonneg (sub_nonneg.mpr hY1) hm0
  have hkL : (1 - Y) * (1 / L) * L = 1 - Y := by
    rw [mul_assoc (1 - Y) (1 / L) L, hm, mul_one]
  have hkc : 1 ≤ (1 - Y) * (1 / L) * c := by
    have h1 := mul_le_mul_of_nonneg_left hc hm0
    have h2 : 1 / L * ((1 - Y) * c) = (1 - Y) * (1 / L) * c := by
      rw [mul_left_comm (1 / L) (1 - Y) c, mul_assoc (1 - Y) (1 / L) c]
    rw [hm, h2] at h1
    exact h1
  have hdual : 3 / 4 ≤ (1 - q) * (1 / 2) + q * Y + (1 - Y) * (1 / L) * η :=
    thinned_refit (C := C) hP hQ e hk (le_of_eq hkL.symm) hkc dom cap1 cap2 pairs hq
  have hg : η / L = 1 / L * η := scaled_eq hm (quot_mul hL)
  have hr : (1 - Y) * (1 / L) * η = (1 - Y) * (η / L) := by
    rw [hg, mul_assoc (1 - Y) (1 / L) η]
  rw [hr] at hdual
  have hd : 0 < 4 * (Y - 1 / 2) := by
    linarith
  exact rate_rearrange (div_nonneg zero_le_one (le_of_lt hd)) (quot_mul hd) hdual

/-! The family I(r,n,M). A state marks the accepted X actions and records, for each of the
four Y pairs and each of the M Z pairs, either no accepted endpoint or exactly one. With
2+4h selected Y pairs, exactly (1-h)n X actions are accepted, and m = y_n M Z pairs are
selected. Layer averages are computed from label exchanges and orientation flips. -/

/-- Exchange of two labels. -/
def sw {V : Type} [DecidableEq V] (a b v : V) : V :=
  if v = a then b else if v = b then a else v

theorem sw_left {V : Type} [DecidableEq V] (a b : V) : sw a b a = b := by
  simp [sw]

theorem sw_right {V : Type} [DecidableEq V] (a b : V) : sw a b b = a := by
  by_cases h : b = a
  · simp [sw, h]
  · simp [sw, h]

theorem sw_ne {V : Type} [DecidableEq V] {a b v : V} (h1 : Not (v = a))
    (h2 : Not (v = b)) : sw a b v = v := by
  simp [sw, h1, h2]

theorem sw_inv {V : Type} [DecidableEq V] (a b v : V) : sw a b (sw a b v) = v := by
  by_cases h1 : v = a
  · rw [h1, sw_left, sw_right]
  · by_cases h2 : v = b
    · rw [h2, sw_right, sw_left]
    · rw [sw_ne h1 h2, sw_ne h1 h2]

theorem pos_ne {a : ℝ} (h : 0 < a) : Not (a = 0) := by
  intro h0
  linarith

/-- A weighted sum is unchanged by an involution that preserves the weights. -/
theorem sum_relabel {I : Type} [Fintype I] {P : I → ℝ} (r : I → I)
    (hinv : ∀ i, r (r i) = i) (hr : ∀ i, P (r i) = P i) (G : I → ℝ) :
    (∑ i, P i * G (r i)) = ∑ i, P i * G i := by
  have h1 : (∑ i, P i * G (r i)) = ∑ i, P (r i) * G (r i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hr i]
  have h2 : (∑ i, P (r i) * G (r i)) = ∑ i, P i * G i :=
    Equiv.sum_comp (Equiv.mk r r hinv hinv) (fun i => P i * G i)
  exact Eq.trans h1 h2

theorem sum_same {V : Type} [Fintype V] {f : V → ℝ} {K : ℝ} (h : ∀ v, f v = K) :
    (∑ v, f v) = (Fintype.card V : ℝ) * K := by
  have e : (∑ v, f v) = ∑ _v : V, K := Finset.sum_congr rfl (fun v _ => h v)
  rw [e, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem ind_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ℝ) else 0) = (if q then (1 : ℝ) else 0) := by
  by_cases hq : q
  · have hp : p := h.mpr hq
    rw [if_pos hq, if_pos hp]
  · have hp : Not p := fun e => hq (h.mp e)
    rw [if_neg hq, if_neg hp]

/-- Number of labels with a true mark. -/
def cnt {V : Type} [Fintype V] (f : V → Bool) : ℕ :=
  ((Finset.univ : Finset V).filter (fun v => f v = true)).card

theorem cnt_nat {V : Type} [Fintype V] (f : V → Bool) :
    cnt f = ∑ v, (if f v = true then (1 : ℕ) else 0) := by
  simp only [cnt, Finset.card_filter]

theorem cnt_real {V : Type} [Fintype V] (f : V → Bool) :
    (cnt f : ℝ) = ∑ v, (if f v = true then (1 : ℝ) else 0) := by
  rw [cnt_nat f, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  cases f v
  · simp
  · simp

theorem cnt_le {V : Type} [Fintype V] (f : V → Bool) : cnt f ≤ Fintype.card V :=
  Finset.card_le_univ _

theorem cnt_sw {V : Type} [Fintype V] [DecidableEq V] (f : V → Bool) (a b : V) :
    cnt (fun v => f (sw a b v)) = cnt f := by
  have h1 := cnt_nat (fun v => f (sw a b v))
  have h2 : (∑ v, (if f (sw a b v) = true then (1 : ℕ) else 0)) =
      ∑ v, (if f v = true then (1 : ℕ) else 0) :=
    Equiv.sum_comp (Equiv.mk (sw a b) (sw a b) (sw_inv a b) (sw_inv a b))
      (fun v => if f v = true then (1 : ℕ) else 0)
  exact Eq.trans h1 (Eq.trans h2 (cnt_nat f).symm)

theorem cnt_full {V : Type} [Fintype V] {f : V → Bool} (h : cnt f = Fintype.card V)
    (v : V) : f v = true := by
  have e : (Finset.univ : Finset V).filter (fun v => f v = true) = Finset.univ :=
    Finset.eq_univ_of_card _ h
  have hv : v ∈ (Finset.univ : Finset V).filter (fun v => f v = true) := by
    rw [e]
    exact Finset.mem_univ v
  exact (Finset.mem_filter.mp hv).2

theorem cnt_exists {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (h : r ≤ Fintype.card V) : ∃ f : V → Bool, cnt f = r := by
  have hpos : 0 < (Finset.powersetCard r (Finset.univ : Finset V)).card := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos h
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  refine ⟨fun v => decide (v ∈ s), ?_⟩
  have e : (Finset.univ : Finset V).filter (fun v => decide (v ∈ s) = true) = s := by
    refine Finset.ext (fun v => ?_)
    simp
  have h1 : cnt (fun v => decide (v ∈ s)) = s.card := congrArg Finset.card e
  rw [h1]
  exact (Finset.mem_powersetCard.mp hs).2

theorem cond_some (b : Bool) : (cond b (some true) none : Option Bool).isSome = b := by
  cases b
  · rfl
  · rfl

theorem pat_exists {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (h : r ≤ Fintype.card V) : ∃ T : V → Option Bool, cnt (fun v => (T v).isSome) = r := by
  obtain ⟨f, hf⟩ := cnt_exists r h
  refine ⟨fun v => cond (f v) (some true) none, ?_⟩
  have e : (fun v => (cond (f v) (some true) none : Option Bool).isSome) = f :=
    funext (fun v => cond_some (f v))
  exact Eq.trans (congrArg cnt e) hf

/-- Exchange the two orientations of pair p. -/
def tog {V : Type} [DecidableEq V] (p : V) (T : V → Option Bool) (v : V) : Option Bool :=
  if v = p then Option.map not (T v) else T v

theorem tog_same {V : Type} [DecidableEq V] (p : V) (T : V → Option Bool) :
    tog p T p = Option.map not (T p) := by
  simp [tog]

theorem tog_ne {V : Type} [DecidableEq V] {p v : V} {T : V → Option Bool}
    (h : Not (v = p)) : tog p T v = T v := by
  simp [tog, h]

theorem tog_some {V : Type} [DecidableEq V] (p : V) (T : V → Option Bool) (v : V) :
    (tog p T v).isSome = (T v).isSome := by
  by_cases h : v = p
  · rw [h, tog_same]
    cases T p with
    | none => rfl
    | some c => rfl
  · rw [tog_ne h]

theorem tog_inv {V : Type} [DecidableEq V] (p : V) (T : V → Option Bool) (v : V) :
    tog p (tog p T) v = T v := by
  by_cases h : v = p
  · rw [h, tog_same, tog_same]
    cases T p with
    | none => rfl
    | some c =>
      cases c
      · rfl
      · rfl
  · rw [tog_ne h, tog_ne h]

theorem cnt_tog {V : Type} [Fintype V] [DecidableEq V] (p : V) (T : V → Option Bool) :
    cnt (fun v => (tog p T v).isSome) = cnt (fun v => (T v).isSome) := by
  have e : (fun v => (tog p T v).isSome) = fun v => (T v).isSome :=
    funext (fun v => tog_some p T v)
  exact congrArg cnt e

/-- An endpoint is accepted before or after the flip exactly when its pair is selected. -/
theorem tog_sum {V : Type} [DecidableEq V] (p : V) (T : V → Option Bool) (b : Bool) :
    (if T p = some b then (1 : ℝ) else 0) + (if tog p T p = some b then (1 : ℝ) else 0) =
      (if (T p).isSome = true then (1 : ℝ) else 0) := by
  rw [tog_same]
  cases T p with
  | none => simp
  | some c =>
    cases b
    · cases c
      · simp
      · simp
    · cases c
      · simp
      · simp

def iAcc {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (a : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) : Bool :=
  Sum.elim (fun x : Fin n => z.1 x)
    (Sum.elim (fun y : Prod (Fin 4) Bool => decide (z.2.1 y.1 = some y.2))
      (fun y : Prod (Fin M) Bool => decide (z.2.2 y.1 = some y.2))) a

/-- Acceptable actions of a state of I(r,n,M). -/
def iSet {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    Finset (Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :=
  (Finset.univ : Finset (Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)))).filter
    (fun a => iAcc z a = true)

/-- Membership in the acceptable set, read off the acceptance function. -/
theorem iacc_mem {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (a : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    a ∈ iSet z ↔ iAcc z a = true := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩

theorem ix_mem {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (x : Fin n) : Sum.inl x ∈ iSet z ↔ z.1 x = true := by
  have e : iAcc z (Sum.inl x) = z.1 x := rfl
  have h := iacc_mem z (Sum.inl x)
  rw [e] at h
  exact h

theorem iy_mem {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (p : Fin 4) (b : Bool) :
    Sum.inr (Sum.inl (Prod.mk p b)) ∈ iSet z ↔ z.2.1 p = some b := by
  have e : iAcc z (Sum.inr (Sum.inl (Prod.mk p b))) = decide (z.2.1 p = some b) := rfl
  have h := iacc_mem z (Sum.inr (Sum.inl (Prod.mk p b)))
  rw [e] at h
  exact Iff.trans h
    (Iff.intro (fun q => of_decide_eq_true q) (fun q => decide_eq_true q))

theorem iz_mem {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (q : Fin M) (b : Bool) :
    Sum.inr (Sum.inr (Prod.mk q b)) ∈ iSet z ↔ z.2.2 q = some b := by
  have e : iAcc z (Sum.inr (Sum.inr (Prod.mk q b))) = decide (z.2.2 q = some b) := rfl
  have h := iacc_mem z (Sum.inr (Sum.inr (Prod.mk q b)))
  rw [e] at h
  exact Iff.trans h
    (Iff.intro (fun s => of_decide_eq_true s) (fun s => decide_eq_true s))

/-- Number of accepted X actions. -/
def nX {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℕ :=
  cnt z.1

/-- Number of selected Y pairs, equal to 2+4h. -/
def nY {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℕ :=
  cnt (fun p => (z.2.1 p).isSome)

/-- Number of selected Z pairs. -/
def nZ {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℕ :=
  cnt (fun q => (z.2.2 q).isSome)

/-- The states of I(r,n,M) with m = y_n M. At least two of the four Y pairs are selected,
    and the second condition says that exactly (1-h)n X actions are accepted. -/
def IGood (n M m : ℕ)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : Prop :=
  2 ≤ nY z ∧ 4 * nX z + nY z * n = 6 * n ∧ nZ z = m

/-- Acceptable sets of I(r,n,M). -/
def iC (n M m : ℕ) (ω : Subtype (IGood n M m)) :
    Finset (Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :=
  iSet ω.1

theorem i_finite (n M m : ℕ) : Finite (Subtype (IGood n M m)) :=
  inferInstance

/-- The bound m/M ≥ 3/4 in natural and in real arithmetic. -/
theorem cast_three {M m : ℕ} : 3 * (M : ℝ) ≤ 4 * (m : ℝ) ↔ 3 * M ≤ 4 * m := by
  have h1 : ((3 * M : ℕ) : ℝ) = 3 * (M : ℝ) := by
    simp
  have h2 : ((4 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by
    simp
  rw [← h1, ← h2]
  exact Nat.cast_le

theorem nY_le {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    nY z ≤ 4 := by
  have h := cnt_le (fun p => (z.2.1 p).isSome)
  rw [Fintype.card_fin] at h
  exact h

theorem nY_real {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    (nY z : ℝ) ≤ 4 := by
  have h : (nY z : ℝ) ≤ ((4 : ℕ) : ℝ) := Nat.cast_le.mpr (nY_le z)
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  linarith

theorem good_real {n M m : ℕ}
    {z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))}
    (hz : IGood n M m z) :
    4 * (nX z : ℝ) + (nY z : ℝ) * (n : ℝ) = 6 * (n : ℝ) := by
  have h : 4 * nX z + nY z * n = 6 * n := hz.2.1
  have e1 : ((4 * nX z + nY z * n : ℕ) : ℝ) =
      4 * (nX z : ℝ) + (nY z : ℝ) * (n : ℝ) := by
    simp
  have e2 : ((6 * n : ℕ) : ℝ) = 6 * (n : ℝ) := by
    simp
  rw [← e1, ← e2, h]

/-- Every layer h = 0, 1/4, 1/2 is nonempty when n is divisible by four. -/
theorem layer_exists {n M m k j : ℕ} (hn : n = 4 * k) (hm : m ≤ M) (h2 : 2 ≤ j)
    (h4 : j ≤ 4) : ∃ z, IGood n M m z ∧ nY z = j := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i + j = 6 := ⟨6 - j, by omega⟩
  have hi4 : i ≤ 4 := by omega
  have hik : i * k ≤ 4 * k := Nat.mul_le_mul_right k hi4
  have hc1 : i * k ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact le_trans hik (le_of_eq hn.symm)
  have hc2 : j ≤ Fintype.card (Fin 4) := by
    rw [Fintype.card_fin]
    exact h4
  have hc3 : m ≤ Fintype.card (Fin M) := by
    rw [Fintype.card_fin]
    exact hm
  obtain ⟨f, hf⟩ := cnt_exists (V := Fin n) (i * k) hc1
  obtain ⟨T, hT⟩ := pat_exists (V := Fin 4) j hc2
  obtain ⟨U, hU⟩ := pat_exists (V := Fin M) m hc3
  have hX : nX (Prod.mk f (Prod.mk T U)) = i * k := hf
  have hY : nY (Prod.mk f (Prod.mk T U)) = j := hT
  have hZ : nZ (Prod.mk f (Prod.mk T U)) = m := hU
  have h6 : i * k + j * k = 6 * k := by
    rw [← Nat.add_mul, hi]
  have h7 : j * n = 4 * (j * k) := by
    rw [hn]
    exact Nat.mul_left_comm j 4 k
  refine ⟨Prod.mk f (Prod.mk T U), ⟨?_, ?_, hZ⟩, hY⟩
  · rw [hY]
    exact h2
  · rw [hX, hY, h7]
    omega

/-! Symmetries of the state space. -/

/-- An involution that preserves all three counts. -/
def Keeps {n M : ℕ}
    (ρ : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) →
      Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : Prop :=
  (∀ z, ρ (ρ z) = z) ∧ (∀ z, nX (ρ z) = nX z) ∧ (∀ z, nY (ρ z) = nY z) ∧
    ∀ z, nZ (ρ z) = nZ z

/-- Exchange two X actions. -/
def swapX {n M : ℕ} (a b : Fin n)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) :=
  Prod.mk (fun v => z.1 (sw a b v)) z.2

/-- Flip the orientation of one Y pair. -/
def flipY {n M : ℕ} (p : Fin 4)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) :=
  Prod.mk z.1 (Prod.mk (tog p z.2.1) z.2.2)

/-- Flip the orientation of one Z pair. -/
def flipZ {n M : ℕ} (q : Fin M)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) :=
  Prod.mk z.1 (Prod.mk z.2.1 (tog q z.2.2))

theorem keep_swapX {n M : ℕ} (a b : Fin n) : Keeps (swapX (M := M) a b) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => rfl, fun z => rfl⟩
  · exact Prod.ext (funext (fun v => congrArg z.1 (sw_inv a b v))) rfl
  · exact cnt_sw z.1 a b

theorem keep_flipY {n M : ℕ} (p : Fin 4) : Keeps (flipY (n := n) (M := M) p) := by
  refine ⟨fun z => ?_, fun z => rfl, fun z => ?_, fun z => rfl⟩
  · exact Prod.ext rfl (Prod.ext (funext (fun v => tog_inv p z.2.1 v)) rfl)
  · exact cnt_tog p z.2.1

theorem keep_flipZ {n M : ℕ} (q : Fin M) : Keeps (flipZ (n := n) (M := M) q) := by
  refine ⟨fun z => ?_, fun z => rfl, fun z => rfl, fun z => ?_⟩
  · exact Prod.ext rfl (Prod.ext rfl (funext (fun v => tog_inv q z.2.2 v)))
  · exact cnt_tog q z.2.2

theorem keep_good {n M m : ℕ}
    {ρ : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) →
      Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))}
    (hρ : Keeps ρ)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (hz : IGood n M m z) : IGood n M m (ρ z) := by
  have h1 : nX (ρ z) = nX z := hρ.2.1 z
  have h2 : nY (ρ z) = nY z := hρ.2.2.1 z
  have h3 : nZ (ρ z) = nZ z := hρ.2.2.2 z
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]
    exact hz.1
  · rw [h1, h2]
    exact hz.2.1
  · rw [h3]
    exact hz.2.2

/-- The action of a symmetry on the states of the instance. -/
def liftMap {n M m : ℕ}
    {ρ : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) →
      Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))}
    (hρ : Keeps ρ) (ω : Subtype (IGood n M m)) : Subtype (IGood n M m) :=
  ⟨ρ ω.1, keep_good hρ ω.1 ω.2⟩

theorem lift_inv {n M m : ℕ}
    {ρ : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) →
      Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))}
    (hρ : Keeps ρ) (ω : Subtype (IGood n M m)) : liftMap hρ (liftMap hρ ω) = ω :=
  Subtype.ext (hρ.1 ω.1)

/-! Uniform laws on layers. -/

noncomputable def layN {I : Type} [Fintype I] (c : I → ℕ) (j : ℕ) : ℝ :=
  ∑ i, (if c i = j then (1 : ℝ) else 0)

/-- Uniform weights on the indices of class j. -/
noncomputable def unif {I : Type} [Fintype I] (c : I → ℕ) (j : ℕ) (i : I) : ℝ :=
  (if c i = j then (1 : ℝ) else 0) * Inv.inv (layN c j)

theorem unif_nonneg {I : Type} [Fintype I] (c : I → ℕ) (j : ℕ) (i : I) :
    0 ≤ unif c j i := by
  have h : 0 ≤ layN c j := Finset.sum_nonneg (fun i _ => ind_ge (c i = j))
  exact mul_nonneg (ind_ge (c i = j)) (inv_nonneg.mpr h)

theorem unif_off {I : Type} [Fintype I] {c : I → ℕ} {j : ℕ} {i : I}
    (h : Not (c i = j)) : unif c j i = 0 := by
  simp [unif, h]

theorem unif_eq {I : Type} [Fintype I] {c : I → ℕ} {j : ℕ} {i i' : I}
    (h : c i = c i') : unif c j i = unif c j i' := by
  simp only [unif, h]

theorem unif_law {I : Type} [Fintype I] {c : I → ℕ} {j : ℕ} {i₀ : I} (h : c i₀ = j) :
    Simplex (unif c j) := by
  have hN : 1 ≤ layN c j := by
    have h1 : (if c i₀ = j then (1 : ℝ) else 0) ≤ ∑ i, (if c i = j then (1 : ℝ) else 0) :=
      Finset.single_le_sum (f := fun i => if c i = j then (1 : ℝ) else 0)
        (fun i _ => ind_ge (c i = j)) (Finset.mem_univ i₀)
    rw [if_pos h] at h1
    exact h1
  have hpos : 0 < layN c j := by linarith
  have e : (∑ i, unif c j i) = layN c j * Inv.inv (layN c j) :=
    (Finset.sum_mul Finset.univ (fun i => if c i = j then (1 : ℝ) else 0)
      (Inv.inv (layN c j))).symm
  have e1 : (∑ i, unif c j i) = 1 := by
    rw [e]
    exact mul_inv_cancel₀ (pos_ne hpos)
  exact ⟨fun i => unif_nonneg c j i, e1⟩

theorem lift_unif {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    {ρ : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) →
      Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))}
    (hρ : Keeps ρ) (j : ℕ) (ω : Subtype (IGood n M m)) :
    unif (fun ω : Subtype (IGood n M m) => nY ω.1) j (liftMap hρ ω) =
      unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω := by
  apply unif_eq
  exact hρ.2.2.1 ω.1

/-- The uniform law on the layer with j selected Y pairs. -/
theorem lay_law {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    (hl : ∃ z, IGood n M m z ∧ nY z = j) :
    Simplex (unif (fun ω : Subtype (IGood n M m) => nY ω.1) j) := by
  obtain ⟨z, hz, hj⟩ := hl
  exact unif_law (c := fun ω : Subtype (IGood n M m) => nY ω.1)
    (i₀ := (⟨z, hz⟩ : Subtype (IGood n M m))) hj

/-- Average over the layer with j selected Y pairs. -/
noncomputable def mean (n M m : ℕ) [Fintype (Subtype (IGood n M m))] (j : ℕ)
    (g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ) : ℝ :=
  ∑ ω : Subtype (IGood n M m), unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω * g ω.1

theorem mean_mono {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    {g g' : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ}
    (h : ∀ z, IGood n M m z → nY z = j → g z ≤ g' z) :
    mean n M m j g ≤ mean n M m j g' := by
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases hj : nY ω.1 = j
  · exact mul_le_mul_of_nonneg_left (h ω.1 ω.2 hj) (unif_nonneg _ _ _)
  · have e : unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω = 0 := unif_off hj
    exact le_of_eq (by rw [e, zero_mul, zero_mul])

theorem mean_const {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    (hl : ∃ z, IGood n M m z ∧ nY z = j) (K : ℝ) : mean n M m j (fun _ => K) = K := by
  have h1 : (∑ ω : Subtype (IGood n M m),
      unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω) = 1 := (lay_law hl).2
  have h2 : mean n M m j (fun _ => K) = (∑ ω : Subtype (IGood n M m),
      unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω) * K :=
    (Finset.sum_mul Finset.univ
      (unif (fun ω : Subtype (IGood n M m) => nY ω.1) j) K).symm
  rw [h2, h1, one_mul]

theorem mean_on {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    {g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ}
    {K : ℝ} (hl : ∃ z, IGood n M m z ∧ nY z = j)
    (h : ∀ z, IGood n M m z → nY z = j → g z = K) : mean n M m j g = K := by
  have h1 : mean n M m j g ≤ mean n M m j (fun _ => K) :=
    mean_mono (fun z hz hj => le_of_eq (h z hz hj))
  have h2 : mean n M m j (fun _ => K) ≤ mean n M m j g :=
    mean_mono (fun z hz hj => le_of_eq (h z hz hj).symm)
  rw [mean_const hl K] at h1 h2
  exact le_antisymm h1 h2

theorem mean_le_one {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    {g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ}
    (hl : ∃ z, IGood n M m z ∧ nY z = j) (h : ∀ z, g z ≤ 1) : mean n M m j g ≤ 1 := by
  have h1 : mean n M m j g ≤ mean n M m j (fun _ => (1 : ℝ)) :=
    mean_mono (fun z _ _ => h z)
  exact le_trans h1 (le_of_eq (mean_const hl 1))

theorem mean_add {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    (g g' : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ) :
    mean n M m j (fun z => g z + g' z) = mean n M m j g + mean n M m j g' := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sum {n M m j : ℕ} [Fintype (Subtype (IGood n M m))] {V : Type} [Fintype V]
    (g : V → Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ) :
    mean n M m j (fun z => ∑ v, g v z) = ∑ v, mean n M m j (g v) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

/-- Layer averages are invariant under every symmetry. -/
theorem mean_keep {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    {ρ : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) →
      Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))}
    (hρ : Keeps ρ)
    (g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ) :
    mean n M m j (fun z => g (ρ z)) = mean n M m j g :=
  sum_relabel (P := unif (fun ω : Subtype (IGood n M m) => nY ω.1) j) (liftMap hρ)
    (lift_inv hρ) (lift_unif hρ j) (fun ω => g ω.1)

theorem mean_move {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    {ρ : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) →
      Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))}
    (hρ : Keeps ρ)
    {g g' : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ}
    (h : ∀ z, g (ρ z) = g' z) : mean n M m j g = mean n M m j g' := by
  have e : (fun z => g (ρ z)) = g' := funext h
  exact Eq.trans (mean_keep hρ g).symm (congrArg (mean n M m j) e)

/-! Acceptance indicators and their layer averages. -/

noncomputable def onX {n M : ℕ} (x : Fin n)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℝ :=
  if z.1 x = true then 1 else 0

noncomputable def onY {n M : ℕ} (p : Fin 4) (b : Bool)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℝ :=
  if z.2.1 p = some b then 1 else 0

noncomputable def onZ {n M : ℕ} (q : Fin M) (b : Bool)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℝ :=
  if z.2.2 q = some b then 1 else 0

noncomputable def selY {n M : ℕ} (p : Fin 4)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℝ :=
  if (z.2.1 p).isSome = true then 1 else 0

noncomputable def selZ {n M : ℕ} (q : Fin M)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℝ :=
  if (z.2.2 q).isSome = true then 1 else 0

theorem ind_x {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (x : Fin n) : (if Sum.inl x ∈ iSet z then (1 : ℝ) else 0) = onX x z := by
  have h := ind_iff (ix_mem z x)
  exact h

theorem ind_y {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (p : Fin 4) (b : Bool) :
    (if Sum.inr (Sum.inl (Prod.mk p b)) ∈ iSet z then (1 : ℝ) else 0) = onY p b z := by
  have h := ind_iff (iy_mem z p b)
  exact h

theorem ind_z {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (q : Fin M) (b : Bool) :
    (if Sum.inr (Sum.inr (Prod.mk q b)) ∈ iSet z then (1 : ℝ) else 0) = onZ q b z := by
  have h := ind_iff (iz_mem z q b)
  exact h

theorem onX_sum {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    (∑ x : Fin n, onX x z) = (nX z : ℝ) :=
  (cnt_real z.1).symm

theorem selY_sum {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    (∑ p : Fin 4, selY p z) = (nY z : ℝ) :=
  (cnt_real (fun p => (z.2.1 p).isSome)).symm

theorem selZ_sum {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    (∑ q : Fin M, selZ q z) = (nZ z : ℝ) :=
  (cnt_real (fun q => (z.2.2 q).isSome)).symm

theorem onX_swap {n M : ℕ} (a b : Fin n)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    onX a (swapX a b z) = onX b z := by
  have e1 : (swapX a b z).1 a = z.1 b := congrArg z.1 (sw_left a b)
  simp only [onX, e1]

theorem flipY_sum {n M : ℕ} (p : Fin 4) (b : Bool)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    onY p b z + onY p b (flipY p z) = selY p z :=
  tog_sum p z.2.1 b

theorem flipZ_sum {n M : ℕ} (q : Fin M) (b : Bool)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    onZ q b z + onZ q b (flipZ q z) = selZ q z :=
  tog_sum q z.2.2 b

/-- On the layer with j = 2+4h selected Y pairs, an X action succeeds with
    probability 1-h. -/
theorem mean_x {n M m j : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hl : ∃ z, IGood n M m z ∧ nY z = j) (x : Fin n) :
    4 * mean n M m j (onX x) = 6 - (j : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : ∀ y : Fin n, mean n M m j (onX y) = mean n M m j (onX x) :=
    fun y => mean_move (keep_swapX y x) (fun z => onX_swap y x z)
  have h1 : mean n M m j (fun z => ∑ y : Fin n, onX y z) =
      ∑ y : Fin n, mean n M m j (onX y) := mean_sum (fun y : Fin n => onX y)
  have h2 : (∑ y : Fin n, mean n M m j (onX y)) =
      (Fintype.card (Fin n) : ℝ) * mean n M m j (onX x) := sum_same hs
  have h3 : mean n M m j (fun z => ∑ y : Fin n, onX y z) =
      (6 - (j : ℝ)) * (n : ℝ) / 4 := by
    refine mean_on hl (fun z hz hj => ?_)
    have e1 := onX_sum z
    have e2 := good_real hz
    rw [hj] at e2
    have e3 : (∑ y : Fin n, onX y z) = (6 - (j : ℝ)) * (n : ℝ) / 4 := by
      rw [e1]
      linarith
    exact e3
  rw [Fintype.card_fin] at h2
  have h4 : (n : ℝ) * (4 * mean n M m j (onX x)) = (n : ℝ) * (6 - (j : ℝ)) := by
    linarith
  exact mul_left_cancel₀ (pos_ne hpos) h4

/-- A Y endpoint succeeds half as often as its pair is selected. -/
theorem mean_onY {n M m j : ℕ} [Fintype (Subtype (IGood n M m))] (p : Fin 4) (b : Bool) :
    2 * mean n M m j (onY p b) = mean n M m j (selY p) := by
  have h1 : mean n M m j (fun z => onY p b (flipY p z)) = mean n M m j (onY p b) :=
    mean_keep (keep_flipY p) (onY p b)
  have h2 : mean n M m j (fun z => onY p b z + onY p b (flipY p z)) =
      mean n M m j (onY p b) + mean n M m j (fun z => onY p b (flipY p z)) :=
    mean_add (onY p b) (fun z => onY p b (flipY p z))
  have h3 : mean n M m j (fun z => onY p b z + onY p b (flipY p z)) =
      mean n M m j (selY p) :=
    congrArg (mean n M m j) (funext (fun z => flipY_sum p b z))
  linarith

/-- A Z endpoint succeeds half as often as its pair is selected. -/
theorem mean_onZ {n M m j : ℕ} [Fintype (Subtype (IGood n M m))] (q : Fin M) (b : Bool) :
    2 * mean n M m j (onZ q b) = mean n M m j (selZ q) := by
  have h1 : mean n M m j (fun z => onZ q b (flipZ q z)) = mean n M m j (onZ q b) :=
    mean_keep (keep_flipZ q) (onZ q b)
  have h2 : mean n M m j (fun z => onZ q b z + onZ q b (flipZ q z)) =
      mean n M m j (onZ q b) + mean n M m j (fun z => onZ q b (flipZ q z)) :=
    mean_add (onZ q b) (fun z => onZ q b (flipZ q z))
  have h3 : mean n M m j (fun z => onZ q b z + onZ q b (flipZ q z)) =
      mean n M m j (selZ q) :=
    congrArg (mean n M m j) (funext (fun z => flipZ_sum q b z))
  linarith

theorem mean_ind {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (j : ℕ)
    (a : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)))
    {g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ}
    (hg : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      (if a ∈ iSet z then (1 : ℝ) else 0) = g z) :
    (∑ ω : Subtype (IGood n M m), unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω *
      (if a ∈ iC n M m ω then (1 : ℝ) else 0)) = mean n M m j g := by
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  exact congrArg
    (fun t : ℝ => unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω * t) (hg ω.1)

/-- Under the uniform law B on the last layer every single action succeeds with
    probability at most one half. -/
theorem cap_one {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hl : ∃ z, IGood n M m z ∧ nY z = 4)
    (a : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    (∑ ω : Subtype (IGood n M m), unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4 ω *
      (if a ∈ iC n M m ω then (1 : ℝ) else 0)) ≤ 1 / 2 := by
  rcases a with x | y | w
  · refine le_trans (le_of_eq (mean_ind 4 (Sum.inl x) (fun z => ind_x z x))) ?_
    have h := mean_x hn hl x
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    linarith
  · obtain ⟨p, b⟩ := y
    refine le_trans (le_of_eq (mean_ind 4 (Sum.inr (Sum.inl (Prod.mk p b)))
      (fun z => ind_y z p b))) ?_
    have h : 2 * mean n M m 4 (onY p b) = mean n M m 4 (selY p) := mean_onY p b
    have h1 : mean n M m 4 (selY p) ≤ 1 :=
      mean_le_one hl (fun z => ind_le ((z.2.1 p).isSome = true))
    linarith
  · obtain ⟨q, b⟩ := w
    refine le_trans (le_of_eq (mean_ind 4 (Sum.inr (Sum.inr (Prod.mk q b)))
      (fun z => ind_z z q b))) ?_
    have h : 2 * mean n M m 4 (onZ q b) = mean n M m 4 (selZ q) := mean_onZ q b
    have h1 : mean n M m 4 (selZ q) ≤ 1 :=
      mean_le_one hl (fun z => ind_le ((z.2.2 q).isSome = true))
    linarith

theorem cover_total {A I : Type} [DecidableEq A] [Fintype I] {P : I → ℝ}
    (hP : Simplex P) (D : I → Finset A) (a b : A) :
    (∑ i, P i * cover a b (D i)) ≤ 1 := by
  have h1 : (∑ i, P i * cover a b (D i)) ≤ ∑ i, P i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h := mul_le_mul_of_nonneg_left (cover_le_one a b (D i)) (hP.1 i)
    linarith
  exact le_trans h1 (le_of_eq hP.2)

/-! Policies for I(r,n,M). -/

theorem flat_law {r : ℕ} (hr : 0 < r) : Simplex (fun _ : Fin r => Inv.inv (r : ℝ)) := by
  have hpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have e0 : (∑ _s : Fin r, Inv.inv (r : ℝ)) =
      (Fintype.card (Fin r) : ℝ) * Inv.inv (r : ℝ) := sum_same (fun _ => rfl)
  have e : (∑ _s : Fin r, Inv.inv (r : ℝ)) = 1 := by
    rw [e0, Fintype.card_fin]
    exact mul_inv_cancel₀ (pos_ne hpos)
  exact ⟨fun _ => inv_nonneg.mpr (le_of_lt hpos), e⟩

/-- Uniform play on X succeeds with probability 1-h. -/
theorem ix_law {n M m : ℕ} (hn : 0 < n) :
    ∃ u : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)) → ℝ, Simplex u ∧
      ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
        IGood n M m z → 4 * hit u (iSet z) = 6 - (nY z : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨u, hu, hh⟩ := lottery_law (flat_law hn)
    (fun x : Fin n =>
      (Sum.inl x : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))))
  refine ⟨u, hu, fun z hz => ?_⟩
  have e : (∑ x : Fin n, Inv.inv (n : ℝ) * (if Sum.inl x ∈ iSet z then (1 : ℝ) else 0)) =
      Inv.inv (n : ℝ) * (nX z : ℝ) := by
    rw [← onX_sum z, Finset.mul_sum]
    exact Finset.sum_congr rfl
      (fun x _ => congrArg (fun t : ℝ => Inv.inv (n : ℝ) * t) (ind_x z x))
  have h : hit u (iSet z) = Inv.inv (n : ℝ) * (nX z : ℝ) := Eq.trans (hh (iSet z)) e
  have h1 : (n : ℝ) * hit u (iSet z) = (nX z : ℝ) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pos_ne hpos), one_mul]
  have h2 := good_real hz
  have h3 : (n : ℝ) * (4 * hit u (iSet z)) = (n : ℝ) * (6 - (nY z : ℝ)) := by
    linarith
  exact mul_left_cancel₀ (pos_ne hpos) h3

/-- A designated Y pair is covered exactly when it is selected. -/
theorem iy_cover {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (p : Fin 4) :
    cover (Sum.inr (Sum.inl (Prod.mk p true))) (Sum.inr (Sum.inl (Prod.mk p false)))
      (iSet z) = selY p z := by
  cases hT : z.2.1 p with
  | none =>
    have h1 : Not (Sum.inr (Sum.inl (Prod.mk p true)) ∈ iSet z) := by
      intro e
      have e' := (iy_mem z p true).mp e
      rw [hT] at e'
      cases e'
    have h2 : Not (Sum.inr (Sum.inl (Prod.mk p false)) ∈ iSet z) := by
      intro e
      have e' := (iy_mem z p false).mp e
      rw [hT] at e'
      cases e'
    have e1 := cover_split (Sum.inr (Sum.inl (Prod.mk p true)))
      (Sum.inr (Sum.inl (Prod.mk p false))) (iSet z)
    rw [if_neg h1, if_neg h2] at e1
    have e2 : selY p z = 0 := by
      simp [selY, hT]
    rw [e2]
    linarith
  | some c =>
    have e2 : selY p z = 1 := by
      simp [selY, hT]
    rw [e2]
    cases c
    · exact cover_right ((iy_mem z p false).mpr hT)
    · exact cover_left ((iy_mem z p true).mpr hT)

/-- A designated Z pair is covered exactly when it is selected. -/
theorem iz_cover {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (q : Fin M) :
    cover (Sum.inr (Sum.inr (Prod.mk q true))) (Sum.inr (Sum.inr (Prod.mk q false)))
      (iSet z) = selZ q z := by
  cases hT : z.2.2 q with
  | none =>
    have h1 : Not (Sum.inr (Sum.inr (Prod.mk q true)) ∈ iSet z) := by
      intro e
      have e' := (iz_mem z q true).mp e
      rw [hT] at e'
      cases e'
    have h2 : Not (Sum.inr (Sum.inr (Prod.mk q false)) ∈ iSet z) := by
      intro e
      have e' := (iz_mem z q false).mp e
      rw [hT] at e'
      cases e'
    have e1 := cover_split (Sum.inr (Sum.inr (Prod.mk q true)))
      (Sum.inr (Sum.inr (Prod.mk q false))) (iSet z)
    rw [if_neg h1, if_neg h2] at e1
    have e2 : selZ q z = 0 := by
      simp [selZ, hT]
    rw [e2]
    linarith
  | some c =>
    have e2 : selZ q z = 1 := by
      simp [selZ, hT]
    rw [e2]
    cases c
    · exact cover_right ((iz_mem z q false).mpr hT)
    · exact cover_left ((iz_mem z q true).mpr hT)

/-- Uniform coverage of the designated Y pairs succeeds with probability 1/2+h. -/
theorem iy_plan {n M m : ℕ} {F : Finset (Subtype (IGood n M m) → Bool)}
    (hF : Represents F) :
    Plan F (iC n M m) 1 (fun ω => Inv.inv ((4 : ℕ) : ℝ) * (nY ω.1 : ℝ)) := by
  have h := plan_pairs hF (iC n M m) (flat_law (r := 4) (by norm_num))
    (fun p : Fin 4 => Sum.inr (Sum.inl (Prod.mk p true)))
    (fun p : Fin 4 => Sum.inr (Sum.inl (Prod.mk p false)))
  refine plan_mono h (fun ω => le_of_eq ?_)
  have e : (∑ p : Fin 4, Inv.inv ((4 : ℕ) : ℝ) *
      cover (Sum.inr (Sum.inl (Prod.mk p true))) (Sum.inr (Sum.inl (Prod.mk p false)))
        (iSet ω.1)) = ∑ p : Fin 4, Inv.inv ((4 : ℕ) : ℝ) * selY p ω.1 :=
    Finset.sum_congr rfl (fun p _ =>
      congrArg (fun t : ℝ => Inv.inv ((4 : ℕ) : ℝ) * t) (iy_cover ω.1 p))
  have e2 : Inv.inv ((4 : ℕ) : ℝ) * (nY ω.1 : ℝ) =
      ∑ p : Fin 4, Inv.inv ((4 : ℕ) : ℝ) * selY p ω.1 := by
    rw [← selY_sum ω.1, Finset.mul_sum]
  exact Eq.trans e2 e.symm

/-- Uniform coverage of the designated Z pairs. -/
theorem iz_plan {n M m : ℕ} (hM : 0 < M) {F : Finset (Subtype (IGood n M m) → Bool)}
    (hF : Represents F) :
    Plan F (iC n M m) 1 (fun ω => Inv.inv (M : ℝ) * (nZ ω.1 : ℝ)) := by
  have h := plan_pairs hF (iC n M m) (flat_law hM)
    (fun q : Fin M => Sum.inr (Sum.inr (Prod.mk q true)))
    (fun q : Fin M => Sum.inr (Sum.inr (Prod.mk q false)))
  refine plan_mono h (fun ω => le_of_eq ?_)
  have e : (∑ q : Fin M, Inv.inv (M : ℝ) *
      cover (Sum.inr (Sum.inr (Prod.mk q true))) (Sum.inr (Sum.inr (Prod.mk q false)))
        (iSet ω.1)) = ∑ q : Fin M, Inv.inv (M : ℝ) * selZ q ω.1 :=
    Finset.sum_congr rfl (fun q _ =>
      congrArg (fun t : ℝ => Inv.inv (M : ℝ) * t) (iz_cover ω.1 q))
  have e2 : Inv.inv (M : ℝ) * (nZ ω.1 : ℝ) =
      ∑ q : Fin M, Inv.inv (M : ℝ) * selZ q ω.1 := by
    rw [← selZ_sum ω.1, Finset.mul_sum]
  exact Eq.trans e2 e.symm

/-- Full purchase guarantees m/M = y_n in I(r,n,M). -/
theorem i_value_mem {n M m : ℕ} (hM : 0 < M) {F : Finset (Subtype (IGood n M m) → Bool)}
    (hF : Represents F) : (m : ℝ) / (M : ℝ) ∈ PaidSet F (iC n M m) := by
  obtain ⟨l, v, hl, hv, hφ⟩ := plan_realize
    (Sum.inr (Sum.inl (Prod.mk (0 : Fin 4) true))) (iz_plan (n := n) (m := m) hM hF)
  refine ⟨l, v, hl, hv, fun ω => le_trans (le_of_eq ?_) (hφ ω)⟩
  have hz : nZ ω.1 = m := ω.2.2.2
  have e : (m : ℝ) / (M : ℝ) = Inv.inv (M : ℝ) * (nZ ω.1 : ℝ) := by
    rw [hz, div_eq_mul_inv]
    exact mul_comm _ _
  exact e

/-- Mixing an unpaid law and a full plan at equal masses. -/
theorem half_mem {Ω A : Type} [Fintype A] [DecidableEq A] {F : Finset (Ω → Bool)}
    {C : Ω → Finset A} {φ : Ω → ℝ} {t : ℝ} (a₀ : A) (h : Plan F C 1 φ) {u : A → ℝ}
    (hu : Simplex u) (hs : ∀ ω, t ≤ 1 / 2 * hit u (C ω) + 1 / 2 * φ ω) :
    (1 / 2 : ℝ) ∈ JointSet F C t := by
  obtain ⟨l, v, hl, hv, hφ⟩ := plan_realize a₀ h
  have hl1 : (∑ f ∈ F, l f) = 1 := hl.2
  have hq : (∑ f ∈ F, 1 / 2 * l f) = 1 / 2 := by
    rw [← Finset.mul_sum, hl1, mul_one]
  refine ⟨fun f => 1 / 2 * l f, u, v, fun f hf => ?_, ?_, hu, hv, fun ω => ?_, hq.symm⟩
  · exact mul_nonneg (by norm_num) (hl.1 f hf)
  · exact le_trans (le_of_eq hq) (by norm_num)
  · have hp : paid F C (fun f => 1 / 2 * l f) v ω = 1 / 2 * paid F C l v ω := by
      simp only [paid, Finset.mul_sum, mul_assoc]
    have h1 := hs ω
    have h2 := hφ ω
    have h3 : t ≤ (1 - ∑ f ∈ F, 1 / 2 * l f) * hit u (C ω) +
        paid F C (fun f => 1 / 2 * l f) v ω := by
      rw [hq, hp]
      linarith
    exact h3

/-- x(I(r,n,M)) = 1/2. -/
theorem i_free {n M m k : ℕ} [Fintype (Subtype (IGood n M m))] (hk : 0 < k)
    (hn : n = 4 * k) (hm : m ≤ M) : IsGreatest (FreeSet (iC n M m)) (1 / 2) := by
  have hn0 : 0 < n := by omega
  have hl : ∃ z, IGood n M m z ∧ nY z = 4 :=
    layer_exists hn hm (by norm_num) (le_refl 4)
  obtain ⟨u, hu, hh⟩ := ix_law (M := M) (m := m) hn0
  refine ⟨⟨u, hu, fun ω => ?_⟩, fun s hs => ?_⟩
  · have h : 4 * hit u (iC n M m ω) = 6 - (nY ω.1 : ℝ) := hh ω.1 ω.2
    have h4 := nY_real ω.1
    linarith
  · exact free_dual (C := iC n M m) (lay_law hl) (fun ω => ω) (cap_one hn0 hl) hs

/-- q_J(I(r,n,M)) = 1/2 at target 3/4. -/
theorem i_rate {n M m k : ℕ} [Fintype (Subtype (IGood n M m))] (hk : 0 < k)
    (hn : n = 4 * k) (hm : m ≤ M) {F : Finset (Subtype (IGood n M m) → Bool)}
    (hF : Represents F) : IsLeast (JointSet F (iC n M m) (3 / 4)) (1 / 2) := by
  have hn0 : 0 < n := by omega
  have hl : ∃ z, IGood n M m z ∧ nY z = 4 :=
    layer_exists hn hm (by norm_num) (le_refl 4)
  obtain ⟨u, hu, hh⟩ := ix_law (M := M) (m := m) hn0
  have hinv : Inv.inv ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
  refine ⟨half_mem (Sum.inr (Sum.inl (Prod.mk (0 : Fin 4) true))) (iy_plan hF) hu
    (fun ω => ?_), fun q hq => ?_⟩
  · have h : 4 * hit u (iC n M m ω) = 6 - (nY ω.1 : ℝ) := hh ω.1 ω.2
    have h2 : (3 / 4 : ℝ) ≤ 1 / 2 * hit u (iC n M m ω) +
        1 / 2 * (Inv.inv ((4 : ℕ) : ℝ) * (nY ω.1 : ℝ)) := by
      rw [hinv]
      linarith
    exact h2
  · have h : 3 / 4 ≤ (1 - q) * (1 / 2) + q * 1 :=
      joint_dual (C := iC n M m) (lay_law hl) (fun ω => ω) (cap_one hn0 hl)
        (fun a b => cover_total (lay_law hl) (fun ω => iC n M m ω) a b) hq
    linarith

theorem i_acceptable {n M m : ℕ} (hn : 0 < n) (ω : Subtype (IGood n M m)) :
    (iC n M m ω).Nonempty := by
  have h : 4 * nX ω.1 + nY ω.1 * n = 6 * n := ω.2.2.1
  have hb : nY ω.1 * n ≤ 4 * n := Nat.mul_le_mul_right n (nY_le ω.1)
  have hx : 0 < nX ω.1 := by omega
  have hx2 : 0 < ((Finset.univ : Finset (Fin n)).filter
      (fun v => ω.1.1 v = true)).card := hx
  obtain ⟨x, hx'⟩ := Finset.card_pos.mp hx2
  exact ⟨Sum.inl x, (ix_mem ω.1 x).mpr (Finset.mem_filter.mp hx').2⟩

/-- I(r,n,M) is admissible at t = 3/4 with x = 1/2, whatever its attained value y. -/
theorem i_admissible {n M m k : ℕ} [Fintype (Subtype (IGood n M m))] (hk : 0 < k)
    (hn : n = 4 * k) (hm : m ≤ M) (hM : 0 < M) (h34 : 3 * M ≤ 4 * m)
    {F : Finset (Subtype (IGood n M m) → Bool)} (hF : Represents F) {y : ℝ}
    (hy : IsGreatest (PaidSet F (iC n M m)) y) :
    Admissible F (iC n M m) (3 / 4) (1 / 2) y := by
  have hn0 : 0 < n := by omega
  have hl : ∃ z, IGood n M m z ∧ nY z = 4 :=
    layer_exists hn hm (by norm_num) (le_refl 4)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hc : 3 * (M : ℝ) ≤ 4 * (m : ℝ) := cast_three.mpr h34
  have hd : ∀ d : ℝ, d * (M : ℝ) = (m : ℝ) → 3 / 4 ≤ d := by
    intro d hdm
    have h1 : 0 ≤ (M : ℝ) * (d - 3 / 4) := by linarith
    have h2 := pos_mul_cancel hMpos h1
    linarith
  have hv : (m : ℝ) / (M : ℝ) ≤ y := hy.2 (i_value_mem hM hF)
  have hq : 3 / 4 ≤ (m : ℝ) / (M : ℝ) := hd _ (quot_mul hMpos)
  obtain ⟨z, hz, _⟩ := hl
  exact ⟨⟨⟨z, hz⟩⟩, hF, fun ω => i_acceptable hn0 ω, (by norm_num), (by norm_num),
    i_free hk hn hm, hy, (by norm_num), le_trans hq hv, i_rate hk hn hm hF⟩

/-! The orientation flip required by rate_certificate. -/

/-- Flipping pair p does not affect any other action. -/
theorem flipY_other {n M : ℕ} (p : Fin 4)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (a : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)))
    (ha : ∀ c, Not (a = Sum.inr (Sum.inl (Prod.mk p c)))) :
    a ∈ iSet (flipY p z) ↔ a ∈ iSet z := by
  rcases a with x | y | w
  · exact Iff.trans (ix_mem (flipY p z) x) (ix_mem z x).symm
  · obtain ⟨p', c⟩ := y
    have hne : Not (p' = p) := by
      intro e
      apply ha c
      rw [e]
    have e1 : (flipY p z).2.1 p' = z.2.1 p' := tog_ne hne
    have e2 : (flipY p z).2.1 p' = some c ↔ z.2.1 p' = some c :=
      Iff.of_eq (congrArg (fun t : Option Bool => t = some c) e1)
    exact Iff.trans (iy_mem (flipY p z) p' c) (Iff.trans e2 (iy_mem z p' c).symm)
  · obtain ⟨q, c⟩ := w
    exact Iff.trans (iz_mem (flipY p z) q c) (iz_mem z q c).symm

/-- Flipping a selected pair p reverses acceptance of both of its endpoints. -/
theorem flipY_same {n M : ℕ} (p : Fin 4)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (c : Bool) (hs : (z.2.1 p).isSome = true) :
    Sum.inr (Sum.inl (Prod.mk p c)) ∈ iSet (flipY p z) ↔
      Not (Sum.inr (Sum.inl (Prod.mk p c)) ∈ iSet z) := by
  have e1 : (flipY p z).2.1 p = Option.map not (z.2.1 p) := tog_same p z.2.1
  have h1 := iy_mem (flipY p z) p c
  have h2 := iy_mem z p c
  rw [e1] at h1
  cases hT : z.2.1 p with
  | none =>
    rw [hT] at hs
    simp at hs
  | some d =>
    rw [hT] at h1 h2
    rw [h1, h2]
    cases c
    · cases d
      · simp
      · simp
    · cases d
      · simp
      · simp

theorem all_sel {n M : ℕ}
    {z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))}
    (h : nY z = 4) (p : Fin 4) : (z.2.1 p).isSome = true := by
  have hc : cnt (fun p => (z.2.1 p).isSome) = Fintype.card (Fin 4) := by
    rw [Fintype.card_fin]
    exact h
  exact cnt_full hc p

/-- The hypothesis Flips of rate_certificate for the last-layer prior. The refit b uses
    endpoints of one designated Y pair p and the witness a does not use that pair. -/
theorem i_flips {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (p : Fin 4)
    (a b : Bool → Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)))
    (ha : ∀ o c, Not (a o = Sum.inr (Sum.inl (Prod.mk p c))))
    (hb : ∀ o, ∃ c, b o = Sum.inr (Sum.inl (Prod.mk p c))) :
    Flips (iC n M m) (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4)
      (fun ω => ω) a b := by
  refine ⟨liftMap (keep_flipY p), lift_inv (keep_flipY p), lift_unif (keep_flipY p) 4,
    ?_, ?_⟩
  · intro ω _ o
    have h := flipY_other p ω.1 (a o) (ha o)
    exact h
  · intro ω hω o
    by_cases hj : nY ω.1 = 4
    · obtain ⟨c, hc⟩ := hb o
      have h := flipY_same p ω.1 c (all_sel hj p)
      rw [hc]
      exact h
    · exact absurd (unif_off (c := fun ω : Subtype (IGood n M m) => nY ω.1)
        (i := ω) hj) hω

/-! The parameters of proposition (1). -/

theorem y_bounds {d n r M m : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (hn : 100 ≤ n)
    (hd0 : 0 ≤ d) (hd : d * n = 1) (hM : 0 < M) (hm : m = (5 / 6 + r + d) * M) :
    m ≤ M ∧ 3 * M ≤ 4 * m := by
  have h1 := mul_nonneg hd0 (sub_nonneg.mpr hn)
  have h2 : d ≤ 1 / 100 := by linarith
  have h3 : 0 ≤ (1 - (5 / 6 + r + d)) * M := mul_nonneg (by linarith) (le_of_lt hM)
  have h4 : 0 ≤ ((5 / 6 + r + d) - 3 / 4) * M := mul_nonneg (by linarith) (le_of_lt hM)
  constructor
  · linarith
  · linarith

/-- Every permitted I(r,n,M) has x = 1/2 and q_J = 1/2 at target 3/4, and full purchase
    guarantees y_n = 5/6 + r + 1/n. The hypothesis hm is the integrality of y_n M, which
    makes r rational. Admissibility holds for the attained value y. -/
theorem i_instance {n M m : ℕ} [Fintype (Subtype (IGood n M m))] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 100) (hn100 : 100 ≤ n) (hn4 : ∃ k : ℕ, n = 4 * k) (hM : 0 < M)
    (hm : (m : ℝ) = (5 / 6 + r + 1 / (n : ℝ)) * (M : ℝ))
    {F : Finset (Subtype (IGood n M m) → Bool)} (hF : Represents F) :
    IsGreatest (FreeSet (iC n M m)) (1 / 2) ∧
      IsLeast (JointSet F (iC n M m) (3 / 4)) (1 / 2) ∧
      (5 / 6 + r + 1 / (n : ℝ)) ∈ PaidSet F (iC n M m) ∧
      ∀ y, IsGreatest (PaidSet F (iC n M m)) y →
        Admissible F (iC n M m) (3 / 4) (1 / 2) y := by
  obtain ⟨k, hk⟩ := hn4
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn' : (100 : ℝ) ≤ (n : ℝ) := by
    have h0 : ((100 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn100
    have h1 : ((100 : ℕ) : ℝ) = 100 := by norm_num
    linarith
  have hd : 1 / (n : ℝ) * (n : ℝ) = 1 := quot_mul hnpos
  have hd0 : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (le_of_lt hnpos)
  have hb := y_bounds hr0 hr1 hn' hd0 hd hMpos hm
  have hmM : m ≤ M := Nat.cast_le.mp hb.1
  have h34 : 3 * M ≤ 4 * m := cast_three.mp hb.2
  have hyv : (m : ℝ) / (M : ℝ) = 5 / 6 + r + 1 / (n : ℝ) :=
    mul_right_cancel₀ (pos_ne hMpos) (Eq.trans (quot_mul hMpos) hm)
  have hv : (m : ℝ) / (M : ℝ) ∈ PaidSet F (iC n M m) := i_value_mem hM hF
  rw [hyv] at hv
  exact ⟨i_free hk0 hk hmM, i_rate hk0 hk hmM hF, hv,
    fun y hy => i_admissible hk0 hk hmM hM h34 hF hy⟩

/-! Selection frequencies of the designated pairs, and the witness prior R. It mixes the\nlayers j = 2, 3, 4 with weights 1/3-44z/7, 96z/7 and 2/3-52z/7. -/

/-- Exchange two Y pairs. -/
def swapY {n M : ℕ} (a b : Fin 4)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) :=
  Prod.mk z.1 (Prod.mk (fun v => z.2.1 (sw a b v)) z.2.2)

/-- Exchange two Z pairs. -/
def swapZ {n M : ℕ} (a b : Fin M)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) :=
  Prod.mk z.1 (Prod.mk z.2.1 (fun v => z.2.2 (sw a b v)))

theorem keep_swapY {n M : ℕ} (a b : Fin 4) : Keeps (swapY (n := n) (M := M) a b) := by
  refine ⟨fun z => ?_, fun z => rfl, fun z => ?_, fun z => rfl⟩
  · exact Prod.ext rfl (Prod.ext (funext (fun v => congrArg z.2.1 (sw_inv a b v))) rfl)
  · exact cnt_sw (fun p => (z.2.1 p).isSome) a b

theorem keep_swapZ {n M : ℕ} (a b : Fin M) : Keeps (swapZ (n := n) (M := M) a b) := by
  refine ⟨fun z => ?_, fun z => rfl, fun z => rfl, fun z => ?_⟩
  · exact Prod.ext rfl (Prod.ext rfl (funext (fun v => congrArg z.2.2 (sw_inv a b v))))
  · exact cnt_sw (fun q => (z.2.2 q).isSome) a b

theorem selY_swap {n M : ℕ} (a b : Fin 4)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    selY a (swapY a b z) = selY b z := by
  have e1 : (swapY a b z).2.1 a = z.2.1 b := congrArg z.2.1 (sw_left a b)
  have h := congrArg (fun t : Option Bool => if t.isSome = true then (1 : ℝ) else 0) e1
  exact h

theorem selZ_swap {n M : ℕ} (a b : Fin M)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    selZ a (swapZ a b z) = selZ b z := by
  have e1 : (swapZ a b z).2.2 a = z.2.2 b := congrArg z.2.2 (sw_left a b)
  have h := congrArg (fun t : Option Bool => if t.isSome = true then (1 : ℝ) else 0) e1
  exact h

/-- On the layer with j selected Y pairs, each Y pair is selected with probability j/4. -/
theorem mean_selY {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    (hl : ∃ z, IGood n M m z ∧ nY z = j) (p : Fin 4) :
    4 * mean n M m j (selY p) = (j : ℝ) := by
  have hs : ∀ y : Fin 4, mean n M m j (selY y) = mean n M m j (selY p) :=
    fun y => mean_move (keep_swapY y p) (fun z => selY_swap y p z)
  have h1 : mean n M m j (fun z => ∑ y : Fin 4, selY y z) =
      ∑ y : Fin 4, mean n M m j (selY y) := mean_sum (fun y : Fin 4 => selY y)
  have h2 : (∑ y : Fin 4, mean n M m j (selY y)) =
      (Fintype.card (Fin 4) : ℝ) * mean n M m j (selY p) := sum_same hs
  have h3 : mean n M m j (fun z => ∑ y : Fin 4, selY y z) = (j : ℝ) := by
    refine mean_on hl (fun s _ hj => ?_)
    have e1 := selY_sum s
    rw [hj] at e1
    exact e1
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [Fintype.card_fin, h4] at h2
  exact Eq.trans h2.symm (Eq.trans h1.symm h3)

/-- On every layer each Z pair is selected with probability m/M. -/
theorem mean_selZ {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    (hl : ∃ z, IGood n M m z ∧ nY z = j) (q : Fin M) :
    (M : ℝ) * mean n M m j (selZ q) = (m : ℝ) := by
  have hs : ∀ y : Fin M, mean n M m j (selZ y) = mean n M m j (selZ q) :=
    fun y => mean_move (keep_swapZ y q) (fun z => selZ_swap y q z)
  have h1 : mean n M m j (fun z => ∑ y : Fin M, selZ y z) =
      ∑ y : Fin M, mean n M m j (selZ y) := mean_sum (fun y : Fin M => selZ y)
  have h2 : (∑ y : Fin M, mean n M m j (selZ y)) =
      (Fintype.card (Fin M) : ℝ) * mean n M m j (selZ q) := sum_same hs
  have h3 : mean n M m j (fun z => ∑ y : Fin M, selZ y z) = (m : ℝ) := by
    refine mean_on hl (fun s hg _ => ?_)
    have e1 := selZ_sum s
    have e2 : nZ s = m := hg.2.2
    rw [e2] at e1
    exact e1
  rw [Fintype.card_fin] at h2
  exact Eq.trans h2.symm (Eq.trans h1.symm h3)

/-- Layer average of the coverage of an arbitrary pair of actions. -/
theorem mean_cover {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (j : ℕ)
    (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)))
    {g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ}
    (hg : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      cover a b (iSet z) = g z) :
    (∑ ω : Subtype (IGood n M m), unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω *
      cover a b (iC n M m ω)) = mean n M m j g := by
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  exact congrArg
    (fun t : ℝ => unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω * t) (hg ω.1)

/-- A convex combination of three laws is a law. -/
theorem mix_law {I : Type} [Fintype I] {P0 P1 P2 : I → ℝ} (h0 : Simplex P0)
    (h1 : Simplex P1) (h2 : Simplex P2) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a + b + c = 1) :
    Simplex (fun i => a * P0 i + b * P1 i + c * P2 i) := by
  have e0 : (∑ i, P0 i) = 1 := h0.2
  have e1 : (∑ i, P1 i) = 1 := h1.2
  have e2 : (∑ i, P2 i) = 1 := h2.2
  have hn : ∀ i, 0 ≤ a * P0 i + b * P1 i + c * P2 i := fun i =>
    add_nonneg (add_nonneg (mul_nonneg ha (h0.1 i)) (mul_nonneg hb (h1.1 i)))
      (mul_nonneg hc (h2.1 i))
  have ht : (∑ i, (a * P0 i + b * P1 i + c * P2 i)) = 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, e0, e1, e2]
    linarith
  exact ⟨hn, ht⟩

theorem mix_avg {I : Type} [Fintype I] (P0 P1 P2 g : I → ℝ) (a b c : ℝ) :
    (∑ i, (a * P0 i + b * P1 i + c * P2 i) * g i) =
      a * (∑ i, P0 i * g i) + b * (∑ i, P1 i * g i) + c * (∑ i, P2 i * g i) := by
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- The witness prior R on the states of I(r,n,M). -/
noncomputable def prR (n M m : ℕ) [Fintype (Subtype (IGood n M m))] (z : ℝ)
    (ω : Subtype (IGood n M m)) : ℝ :=
  (1 / 3 - 44 * z / 7) * unif (fun ω : Subtype (IGood n M m) => nY ω.1) 2 ω +
    96 * z / 7 * unif (fun ω : Subtype (IGood n M m) => nY ω.1) 3 ω +
    (2 / 3 - 52 * z / 7) * unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4 ω

theorem prR_law {n M m : ℕ} [Fintype (Subtype (IGood n M m))] {z : ℝ} (h0 : 0 ≤ z)
    (h1 : z ≤ 1 / 50) (hl2 : ∃ s, IGood n M m s ∧ nY s = 2)
    (hl3 : ∃ s, IGood n M m s ∧ nY s = 3) (hl4 : ∃ s, IGood n M m s ∧ nY s = 4) :
    Simplex (prR n M m z) := by
  have h := mix_law (a := 1 / 3 - 44 * z / 7) (b := 96 * z / 7)
    (c := 2 / 3 - 52 * z / 7) (lay_law hl2) (lay_law hl3) (lay_law hl4)
    (by linarith) (by linarith) (by linarith) (by linarith)
  exact h

/-- R dominates the last-layer law B with constant 2/3-52z/7. -/
theorem prR_dom {n M m : ℕ} [Fintype (Subtype (IGood n M m))] {z : ℝ} (h0 : 0 ≤ z)
    (h1 : z ≤ 1 / 50) (ω : Subtype (IGood n M m)) :
    (2 / 3 - 52 * z / 7) * unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4 ω ≤
      prR n M m z ω := by
  have h2 := unif_nonneg (fun ω : Subtype (IGood n M m) => nY ω.1) 2 ω
  have h3 := unif_nonneg (fun ω : Subtype (IGood n M m) => nY ω.1) 3 ω
  have m2 : 0 ≤ (1 / 3 - 44 * z / 7) *
      unif (fun ω : Subtype (IGood n M m) => nY ω.1) 2 ω := mul_nonneg (by linarith) h2
  have m3 : 0 ≤ 96 * z / 7 *
      unif (fun ω : Subtype (IGood n M m) => nY ω.1) 3 ω := mul_nonneg (by linarith) h3
  have e : prR n M m z ω =
      (1 / 3 - 44 * z / 7) * unif (fun ω : Subtype (IGood n M m) => nY ω.1) 2 ω +
        96 * z / 7 * unif (fun ω : Subtype (IGood n M m) => nY ω.1) 3 ω +
        (2 / 3 - 52 * z / 7) * unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4 ω := rfl
  rw [e]
  linarith

theorem prR_avg {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (z : ℝ)
    (g : Subtype (IGood n M m) → ℝ) :
    (∑ ω : Subtype (IGood n M m), prR n M m z ω * g ω) =
      (1 / 3 - 44 * z / 7) * (∑ ω : Subtype (IGood n M m),
          unif (fun ω : Subtype (IGood n M m) => nY ω.1) 2 ω * g ω) +
        96 * z / 7 * (∑ ω : Subtype (IGood n M m),
          unif (fun ω : Subtype (IGood n M m) => nY ω.1) 3 ω * g ω) +
        (2 / 3 - 52 * z / 7) * (∑ ω : Subtype (IGood n M m),
          unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4 ω * g ω) := by
  have h := mix_avg (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 2)
    (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 3)
    (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) g
    (1 / 3 - 44 * z / 7) (96 * z / 7) (2 / 3 - 52 * z / 7)
  exact h

/-- The R-coverage of a pair from its three layer averages. -/
theorem prR_pair {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (z : ℝ)
    (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)))
    {g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ}
    (hg : ∀ s : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      cover a b (iSet s) = g s) :
    (∑ ω : Subtype (IGood n M m), prR n M m z ω * cover a b (iC n M m ω)) =
      (1 / 3 - 44 * z / 7) * mean n M m 2 g + 96 * z / 7 * mean n M m 3 g +
        (2 / 3 - 52 * z / 7) * mean n M m 4 g := by
  rw [← mean_cover (n := n) (M := M) (m := m) 2 a b hg,
    ← mean_cover (n := n) (M := M) (m := m) 3 a b hg,
    ← mean_cover (n := n) (M := M) (m := m) 4 a b hg]
  exact prR_avg z (fun ω => cover a b (iC n M m ω))

/-- Every designated Y pair has R-coverage 5/6-2z/7. -/
theorem prR_yy {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    (hl2 : ∃ s, IGood n M m s ∧ nY s = 2) (hl3 : ∃ s, IGood n M m s ∧ nY s = 3)
    (hl4 : ∃ s, IGood n M m s ∧ nY s = 4) (z : ℝ) (p : Fin 4) :
    (∑ ω : Subtype (IGood n M m), prR n M m z ω *
      cover (Sum.inr (Sum.inl (Prod.mk p true))) (Sum.inr (Sum.inl (Prod.mk p false)))
        (iC n M m ω)) = 5 / 6 - 2 * z / 7 := by
  have c2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have c3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have c4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have h2 := mean_selY hl2 p
  have h3 := mean_selY hl3 p
  have h4 := mean_selY hl4 p
  rw [c2] at h2
  rw [c3] at h3
  rw [c4] at h4
  have e2 : mean n M m 2 (selY p) = 1 / 2 := by linarith
  have e3 : mean n M m 3 (selY p) = 3 / 4 := by linarith
  have e4 : mean n M m 4 (selY p) = 1 := by linarith
  have e := prR_pair (n := n) (M := M) (m := m) z (Sum.inr (Sum.inl (Prod.mk p true)))
    (Sum.inr (Sum.inl (Prod.mk p false))) (g := selY p) (fun s => iy_cover s p)
  refine Eq.trans e ?_
  rw [e2, e3, e4]
  linarith

/-- Every designated Z pair has R-coverage Y = m/M. -/
theorem prR_zz {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    (hl2 : ∃ s, IGood n M m s ∧ nY s = 2) (hl3 : ∃ s, IGood n M m s ∧ nY s = 3)
    (hl4 : ∃ s, IGood n M m s ∧ nY s = 4) (z : ℝ) (q : Fin M) {Y : ℝ}
    (hM : (0 : ℝ) < (M : ℝ)) (hY : (m : ℝ) = Y * (M : ℝ)) :
    (∑ ω : Subtype (IGood n M m), prR n M m z ω *
      cover (Sum.inr (Sum.inr (Prod.mk q true))) (Sum.inr (Sum.inr (Prod.mk q false)))
        (iC n M m ω)) = Y := by
  have hc : (m : ℝ) = (M : ℝ) * Y := Eq.trans hY (mul_comm Y (M : ℝ))
  have e2 : mean n M m 2 (selZ q) = Y :=
    mul_left_cancel₀ (pos_ne hM) (Eq.trans (mean_selZ hl2 q) hc)
  have e3 : mean n M m 3 (selZ q) = Y :=
    mul_left_cancel₀ (pos_ne hM) (Eq.trans (mean_selZ hl3 q) hc)
  have e4 : mean n M m 4 (selZ q) = Y :=
    mul_left_cancel₀ (pos_ne hM) (Eq.trans (mean_selZ hl4 q) hc)
  have e := prR_pair (n := n) (M := M) (m := m) z (Sum.inr (Sum.inr (Prod.mk q true)))
    (Sum.inr (Sum.inr (Prod.mk q false))) (g := selZ q) (fun s => iz_cover s q)
  refine Eq.trans e ?_
  rw [e2, e3, e4]
  linarith

/-- Scalar bounds for the prior parameter z, with d = 1/n. -/
theorem prior_params {n r d z : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (hn : 100 ≤ n)
    (hd0 : 0 ≤ d) (hd : d * n = 1)
    (hz : z * (n - 2 / 7) = (n - 1) * (r + d) - 1 / 6) :
    r ≤ z ∧ z ≤ r + d ∧ r + d ≤ 1 / 50 ∧ 0 < r + d + 2 * z / 7 ∧
      r + d + 2 * z / 7 ≤ (1 - (5 / 6 + r + d)) * (2 / 3 - 52 * z / 7) := by
  have h1 := mul_nonneg hd0 (sub_nonneg.mpr hn)
  have h2 : d ≤ 1 / 100 := by linarith
  have hp : 0 < n - 2 / 7 := by linarith
  have h3 : 0 ≤ (n - 2 / 7) * (z - r) := by linarith
  have h4 : 0 ≤ z - r := pos_mul_cancel hp h3
  have h5 : 0 ≤ (n - 2 / 7) * (r + d - z) := by linarith
  have h6 : 0 ≤ r + d - z := pos_mul_cancel hp h5
  have h7 : 0 ≤ (1 / 50 - (r + d)) * (2 / 3 - 52 * z / 7) :=
    mul_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- The witness prior required by rate_certificate for every permitted I(r,n,M), with
    d = 1/n and y_n = 5/6+r+d. Here L is ((9n-4)(r+d)-1/3)/(7n-2). The prior is a law and
    dominates c times the last-layer law, where 0 < L and L is at most (1-y_n)c. It covers
    designated Y pairs with probability y_n-L and designated Z pairs with y_n. -/
theorem i_prior {n M m : ℕ} [Fintype (Subtype (IGood n M m))] {r d : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 100) (hn100 : 100 ≤ n) (hn4 : ∃ k : ℕ, n = 4 * k) (hM : 0 < M)
    (hd : d * (n : ℝ) = 1) (hm : (m : ℝ) = (5 / 6 + r + d) * (M : ℝ)) :
    ∃ (Q : Subtype (IGood n M m) → ℝ) (L c : ℝ),
      L * (7 * (n : ℝ) - 2) = (9 * (n : ℝ) - 4) * (r + d) - 1 / 3 ∧
      0 < L ∧ L ≤ (1 - (5 / 6 + r + d)) * c ∧ Simplex Q ∧
      (∀ ω : Subtype (IGood n M m),
        c * unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4 ω ≤ Q ω) ∧
      (∀ p : Fin 4, (∑ ω : Subtype (IGood n M m), Q ω *
        cover (Sum.inr (Sum.inl (Prod.mk p true))) (Sum.inr (Sum.inl (Prod.mk p false)))
          (iC n M m ω)) = 5 / 6 + r + d - L) ∧
      (∀ q : Fin M, (∑ ω : Subtype (IGood n M m), Q ω *
        cover (Sum.inr (Sum.inr (Prod.mk q true))) (Sum.inr (Sum.inr (Prod.mk q false)))
          (iC n M m ω)) = 5 / 6 + r + d) := by
  obtain ⟨k, hk⟩ := hn4
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn' : (100 : ℝ) ≤ (n : ℝ) := by
    have h0 : ((100 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn100
    have h1 : ((100 : ℕ) : ℝ) = 100 := by norm_num
    linarith
  have hd1 : 0 ≤ (n : ℝ) * d := by linarith
  have hd0 : 0 ≤ d := pos_mul_cancel hnpos hd1
  have hb := y_bounds hr0 hr1 hn' hd0 hd hMpos hm
  have hmM : m ≤ M := Nat.cast_le.mp hb.1
  have hl2 : ∃ s, IGood n M m s ∧ nY s = 2 :=
    layer_exists hk hmM (by norm_num) (by norm_num)
  have hl3 : ∃ s, IGood n M m s ∧ nY s = 3 :=
    layer_exists hk hmM (by norm_num) (by norm_num)
  have hl4 : ∃ s, IGood n M m s ∧ nY s = 4 :=
    layer_exists hk hmM (by norm_num) (by norm_num)
  have hp : (0 : ℝ) < (n : ℝ) - 2 / 7 := by linarith
  obtain ⟨z, hz⟩ := scale_exists hp (((n : ℝ) - 1) * (r + d) - 1 / 6)
  obtain ⟨w1, w2, w3, w4, w5⟩ := prior_params hr0 hr1 hn' hd0 hd hz
  have hz0 : 0 ≤ z := by linarith
  have hz1 : z ≤ 1 / 50 := by linarith
  refine ⟨prR n M m z, r + d + 2 * z / 7, 2 / 3 - 52 * z / 7, ?_, w4, w5,
    prR_law hz0 hz1 hl2 hl3 hl4, fun ω => prR_dom hz0 hz1 ω, fun p => ?_, fun q => ?_⟩
  · linarith
  · have h := prR_yy hl2 hl3 hl4 z p
    exact Eq.trans h (by linarith)
  · exact prR_zz hl2 hl3 hl4 z q hMpos hm

end BinaryAdvice

namespace BinaryAdvice

/-! Layer averages and R-coverage of a mixed pair, one X action and one Y endpoint. -/

/-- Scaling a layer average. -/
theorem mean_smul {n M m j : ℕ} [Fintype (Subtype (IGood n M m))] (c : ℝ)
    (g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ) :
    mean n M m j (fun z => c * g z) = c * mean n M m j g := by
  have h : ∀ ω : Subtype (IGood n M m),
      unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω * (c * g ω.1) =
        c * (unif (fun ω : Subtype (IGood n M m) => nY ω.1) j ω * g ω.1) := by
    intro ω
    exact mul_left_comm _ _ _
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun ω _ => h ω)

/-- Layer averages only depend on the values on the layer. -/
theorem mean_congr {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    {g g' : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ}
    (h : ∀ z, IGood n M m z → nY z = j → g z = g' z) :
    mean n M m j g = mean n M m j g' :=
  le_antisymm (mean_mono (fun z hz hj => le_of_eq (h z hz hj)))
    (mean_mono (fun z hz hj => le_of_eq (h z hz hj).symm))

/-- A weight that ignores exchanges of Y pairs is uncorrelated with the selection of any
    given Y pair on each layer. -/
theorem mean_weight_y {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    (g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ)
    (hg : ∀ (a b : Fin 4)
      (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))),
      g (swapY a b z) = g z) (p : Fin 4) :
    4 * mean n M m j (fun z => g z * selY p z) = (j : ℝ) * mean n M m j g := by
  have h1 : ∀ v : Fin 4, mean n M m j (fun z => g z * selY v z) =
      mean n M m j (fun z => g z * selY p z) := by
    intro v
    have hz : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
        g (swapY v p z) * selY v (swapY v p z) = g z * selY p z := by
      intro z
      rw [hg v p z, selY_swap v p z]
    exact mean_move (g := fun z => g z * selY v z) (g' := fun z => g z * selY p z)
      (keep_swapY v p) hz
  have h2 : mean n M m j (fun z => ∑ v : Fin 4, g z * selY v z) =
      ∑ v : Fin 4, mean n M m j (fun z => g z * selY v z) :=
    mean_sum (n := n) (M := M) (m := m) (j := j) (fun (v : Fin 4)
      (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) =>
        g z * selY v z)
  have h3 : (∑ v : Fin 4, mean n M m j (fun z => g z * selY v z)) =
      (Fintype.card (Fin 4) : ℝ) * mean n M m j (fun z => g z * selY p z) := sum_same h1
  have hs : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      IGood n M m z → nY z = j → (∑ v : Fin 4, g z * selY v z) = (j : ℝ) * g z := by
    intro z _ hj
    rw [← Finset.mul_sum, selY_sum, hj]
    exact mul_comm _ _
  have h4 : mean n M m j (fun z => ∑ v : Fin 4, g z * selY v z) =
      mean n M m j (fun z => (j : ℝ) * g z) := mean_congr hs
  have h5 : (Fintype.card (Fin 4) : ℝ) = 4 := by simp
  rw [h5] at h3
  exact h3.symm.trans (h2.symm.trans (h4.trans (mean_smul (j : ℝ) g)))

/-- Coverage of an X action together with endpoint b of the Y pair p. -/
noncomputable def xyCov {n M : ℕ} (x : Fin n) (p : Fin 4) (b : Bool)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℝ :=
  onX x z + onY p b z - onX x z * onY p b z

theorem ixy_cover {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (x : Fin n) (p : Fin 4) (b : Bool) :
    cover (Sum.inl x) (Sum.inr (Sum.inl (Prod.mk p b))) (iSet z) = xyCov x p b z := by
  unfold xyCov
  rw [cover_split, ind_x, ind_y]

/-- Coverage of a mixed pair summed over the two orientations of its Y pair. -/
theorem xy_flip {n M : ℕ} (x : Fin n) (p : Fin 4) (b : Bool)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    xyCov x p b z + xyCov x p b (flipY p z) =
      2 * onX x z + (1 - onX x z) * selY p z := by
  have hx : onX x (flipY p z) = onX x z := rfl
  have hy := flipY_sum p b z
  unfold xyCov
  rw [hx, ← hy]
  linarith

theorem mixed_scalar {C a w s t : ℝ} (h1 : 2 * C = 2 * a + w) (h2 : 4 * w = t * s)
    (h3 : s + a = 1) (h4 : 4 * a = 6 - t) :
    32 * C = 8 * (6 - t) + t * (t - 2) := by
  have hs : 4 * s = t - 2 := by linarith
  have h5 : 4 * (t * s) = t * (t - 2) := by
    rw [← hs]
    exact mul_left_comm _ _ _
  linarith

/-- Mixed X-Y coverage on the layer with t = 2+4h selected Y pairs. In the notation of
    the source the average is 1-3h/4+h^2/2. -/
theorem mean_xy {n M m j : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hl : ∃ z, IGood n M m z ∧ nY z = j) (x : Fin n) (p : Fin 4) (b : Bool) {t : ℝ}
    (ht : (j : ℝ) = t) :
    32 * mean n M m j (xyCov x p b) = 8 * (6 - t) + t * (t - 2) := by
  have e1 : mean n M m j (fun z => xyCov x p b (flipY p z)) =
      mean n M m j (xyCov x p b) :=
    mean_keep (n := n) (M := M) (m := m) (j := j) (keep_flipY p) (xyCov x p b)
  have e2 : mean n M m j (fun z => xyCov x p b z + xyCov x p b (flipY p z)) =
      mean n M m j (xyCov x p b) + mean n M m j (fun z => xyCov x p b (flipY p z)) :=
    mean_add (n := n) (M := M) (m := m) (j := j) (xyCov x p b)
      (fun z => xyCov x p b (flipY p z))
  have e3 : mean n M m j (fun z => xyCov x p b z + xyCov x p b (flipY p z)) =
      mean n M m j (fun z => 2 * onX x z + (1 - onX x z) * selY p z) :=
    mean_congr (fun z _ _ => xy_flip x p b z)
  have e4 : mean n M m j (fun z => 2 * onX x z + (1 - onX x z) * selY p z) =
      mean n M m j (fun z => 2 * onX x z) +
        mean n M m j (fun z => (1 - onX x z) * selY p z) :=
    mean_add (n := n) (M := M) (m := m) (j := j) (fun z => 2 * onX x z)
      (fun z => (1 - onX x z) * selY p z)
  have e5 : mean n M m j (fun z => 2 * onX x z) = 2 * mean n M m j (onX x) :=
    mean_smul (n := n) (M := M) (m := m) (j := j) 2 (onX x)
  have hx : ∀ (a c : Fin 4)
      (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))),
      1 - onX x (swapY a c z) = 1 - onX x z := by
    intro a c z
    have h0 : onX x (swapY a c z) = onX x z := rfl
    rw [h0]
  have e6 : 4 * mean n M m j (fun z => (1 - onX x z) * selY p z) =
      (j : ℝ) * mean n M m j (fun z => 1 - onX x z) :=
    mean_weight_y (n := n) (M := M) (m := m) (j := j) (fun z => 1 - onX x z) hx p
  have e7 : mean n M m j (fun z => (1 - onX x z) + onX x z) =
      mean n M m j (fun z => 1 - onX x z) + mean n M m j (onX x) :=
    mean_add (n := n) (M := M) (m := m) (j := j) (fun z => 1 - onX x z) (onX x)
  have hone : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      IGood n M m z → nY z = j → (1 - onX x z) + onX x z = 1 := by
    intro z _ _
    exact sub_add_cancel _ _
  have e8 : mean n M m j (fun z => (1 - onX x z) + onX x z) = 1 := mean_on hl hone
  have e9 : 4 * mean n M m j (onX x) = 6 - (j : ℝ) := mean_x hn hl x
  rw [ht] at e6 e9
  have f1 : 2 * mean n M m j (xyCov x p b) =
      2 * mean n M m j (onX x) + mean n M m j (fun z => (1 - onX x z) * selY p z) := by
    linarith
  exact mixed_scalar f1 e6 (e7.symm.trans e8) e9

/-- Every mixed X-Y pair has R-coverage 5/6-2z/7. With L = r+1/n+2z/7 this is y_n-L, the
    same value as for a designated Y pair. -/
theorem prR_xy {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hl2 : ∃ s, IGood n M m s ∧ nY s = 2) (hl3 : ∃ s, IGood n M m s ∧ nY s = 3)
    (hl4 : ∃ s, IGood n M m s ∧ nY s = 4) (z : ℝ) (x : Fin n) (p : Fin 4) (b : Bool) :
    (∑ ω : Subtype (IGood n M m), prR n M m z ω *
      cover (Sum.inl x) (Sum.inr (Sum.inl (Prod.mk p b))) (iC n M m ω)) =
      5 / 6 - 2 * z / 7 := by
  have c2 := mean_xy hn hl2 x p b (t := 2) (by simp)
  have c3 := mean_xy hn hl3 x p b (t := 3) (by simp)
  have c4 := mean_xy hn hl4 x p b (t := 4) (by simp)
  have d2 : mean n M m 2 (xyCov x p b) = 1 := by linarith
  have d3 : mean n M m 3 (xyCov x p b) = 27 / 32 := by linarith
  have d4 : mean n M m 4 (xyCov x p b) = 3 / 4 := by linarith
  rw [prR_pair (n := n) (M := M) (m := m) (g := xyCov x p b) z (Sum.inl x)
    (Sum.inr (Sum.inl (Prod.mk p b))) (fun s => ixy_cover s x p b), d2, d3, d4]
  linarith

/-! Coverage of an X action together with a Z endpoint. -/

/-- A weight that ignores exchanges of Z pairs is uncorrelated with the selection of any
    given Z pair on each layer. -/
theorem mean_weight_z {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    (g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ)
    (hg : ∀ (a b : Fin M)
      (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))),
      g (swapZ a b z) = g z) (q : Fin M) :
    (M : ℝ) * mean n M m j (fun z => g z * selZ q z) = (m : ℝ) * mean n M m j g := by
  have h1 : ∀ v : Fin M, mean n M m j (fun z => g z * selZ v z) =
      mean n M m j (fun z => g z * selZ q z) := by
    intro v
    have hz : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
        g (swapZ v q z) * selZ v (swapZ v q z) = g z * selZ q z := by
      intro z
      rw [hg v q z, selZ_swap v q z]
    exact mean_move (g := fun z => g z * selZ v z) (g' := fun z => g z * selZ q z)
      (keep_swapZ v q) hz
  have h2 : mean n M m j (fun z => ∑ v : Fin M, g z * selZ v z) =
      ∑ v : Fin M, mean n M m j (fun z => g z * selZ v z) :=
    mean_sum (n := n) (M := M) (m := m) (j := j) (fun (v : Fin M)
      (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) =>
        g z * selZ v z)
  have h3 : (∑ v : Fin M, mean n M m j (fun z => g z * selZ v z)) =
      (Fintype.card (Fin M) : ℝ) * mean n M m j (fun z => g z * selZ q z) := sum_same h1
  have hs : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      IGood n M m z → nY z = j → (∑ v : Fin M, g z * selZ v z) = (m : ℝ) * g z := by
    intro z hz _
    have h0 : nZ z = m := hz.2.2
    rw [← Finset.mul_sum, selZ_sum, h0]
    exact mul_comm _ _
  have h4 : mean n M m j (fun z => ∑ v : Fin M, g z * selZ v z) =
      mean n M m j (fun z => (m : ℝ) * g z) := mean_congr hs
  have h5 : (Fintype.card (Fin M) : ℝ) = (M : ℝ) := by simp
  rw [h5] at h3
  exact h3.symm.trans (h2.symm.trans (h4.trans (mean_smul (m : ℝ) g)))

/-- Coverage of an X action together with endpoint b of the Z pair q. -/
noncomputable def xzCov {n M : ℕ} (x : Fin n) (q : Fin M) (b : Bool)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℝ :=
  onX x z + onZ q b z - onX x z * onZ q b z

theorem ixz_cover {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (x : Fin n) (q : Fin M) (b : Bool) :
    cover (Sum.inl x) (Sum.inr (Sum.inr (Prod.mk q b))) (iSet z) = xzCov x q b z := by
  unfold xzCov
  rw [cover_split, ind_x, ind_z]

/-- Coverage of an X-Z pair summed over the two orientations of its Z pair. -/
theorem xz_flip {n M : ℕ} (x : Fin n) (q : Fin M) (b : Bool)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    xzCov x q b z + xzCov x q b (flipZ q z) =
      2 * onX x z + (1 - onX x z) * selZ q z := by
  have hx : onX x (flipZ q z) = onX x z := rfl
  have hy := flipZ_sum q b z
  unfold xzCov
  rw [hx, ← hy]
  linarith

theorem xz_scalar {C a w s t Y M m : ℝ} (hM : 0 < M) (hm : m = Y * M)
    (h1 : 2 * C = 2 * a + w) (h2 : M * w = m * s) (h3 : s + a = 1)
    (h4 : 4 * a = 6 - t) : 8 * C = 2 * (6 - t) + Y * (t - 2) := by
  have h5 : M * w = M * (Y * s) := by
    rw [h2, hm]
    linarith
  have h6 : w = Y * s := mul_left_cancel₀ (pos_ne hM) h5
  have hs : 4 * s = t - 2 := by linarith
  have h7 : Y * (t - 2) = 4 * w := by
    rw [← hs, h6]
    exact mul_left_comm _ _ _
  linarith

/-- Mixed X-Z coverage on the layer with t = 2+4h selected Y pairs, where Y = m/M. In the
    notation of the source the average is 1-h+hY/2. -/
theorem mean_xz {n M m j : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hl : ∃ z, IGood n M m z ∧ nY z = j) (x : Fin n) (q : Fin M) (b : Bool) {t Y : ℝ}
    (ht : (j : ℝ) = t) (hM : (0 : ℝ) < (M : ℝ)) (hY : (m : ℝ) = Y * (M : ℝ)) :
    8 * mean n M m j (xzCov x q b) = 2 * (6 - t) + Y * (t - 2) := by
  have e1 : mean n M m j (fun z => xzCov x q b (flipZ q z)) =
      mean n M m j (xzCov x q b) :=
    mean_keep (n := n) (M := M) (m := m) (j := j) (keep_flipZ q) (xzCov x q b)
  have e2 : mean n M m j (fun z => xzCov x q b z + xzCov x q b (flipZ q z)) =
      mean n M m j (xzCov x q b) + mean n M m j (fun z => xzCov x q b (flipZ q z)) :=
    mean_add (n := n) (M := M) (m := m) (j := j) (xzCov x q b)
      (fun z => xzCov x q b (flipZ q z))
  have e3 : mean n M m j (fun z => xzCov x q b z + xzCov x q b (flipZ q z)) =
      mean n M m j (fun z => 2 * onX x z + (1 - onX x z) * selZ q z) :=
    mean_congr (fun z _ _ => xz_flip x q b z)
  have e4 : mean n M m j (fun z => 2 * onX x z + (1 - onX x z) * selZ q z) =
      mean n M m j (fun z => 2 * onX x z) +
        mean n M m j (fun z => (1 - onX x z) * selZ q z) :=
    mean_add (n := n) (M := M) (m := m) (j := j) (fun z => 2 * onX x z)
      (fun z => (1 - onX x z) * selZ q z)
  have e5 : mean n M m j (fun z => 2 * onX x z) = 2 * mean n M m j (onX x) :=
    mean_smul (n := n) (M := M) (m := m) (j := j) 2 (onX x)
  have hx : ∀ (a c : Fin M)
      (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))),
      1 - onX x (swapZ a c z) = 1 - onX x z := by
    intro a c z
    have h0 : onX x (swapZ a c z) = onX x z := rfl
    rw [h0]
  have e6 : (M : ℝ) * mean n M m j (fun z => (1 - onX x z) * selZ q z) =
      (m : ℝ) * mean n M m j (fun z => 1 - onX x z) :=
    mean_weight_z (n := n) (M := M) (m := m) (j := j) (fun z => 1 - onX x z) hx q
  have e7 : mean n M m j (fun z => (1 - onX x z) + onX x z) =
      mean n M m j (fun z => 1 - onX x z) + mean n M m j (onX x) :=
    mean_add (n := n) (M := M) (m := m) (j := j) (fun z => 1 - onX x z) (onX x)
  have hone : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      IGood n M m z → nY z = j → (1 - onX x z) + onX x z = 1 := by
    intro z _ _
    exact sub_add_cancel _ _
  have e8 : mean n M m j (fun z => (1 - onX x z) + onX x z) = 1 := mean_on hl hone
  have e9 : 4 * mean n M m j (onX x) = 6 - (j : ℝ) := mean_x hn hl x
  rw [ht] at e9
  have f1 : 2 * mean n M m j (xzCov x q b) =
      2 * mean n M m j (onX x) + mean n M m j (fun z => (1 - onX x z) * selZ q z) := by
    linarith
  exact xz_scalar hM hY f1 e6 (e7.symm.trans e8) e9

theorem xz_prior {z Y C2 C3 C4 : ℝ} (hz : z ≤ 1 / 50) (hY : Y ≤ 43 / 50)
    (h2 : 8 * C2 = 2 * (6 - 2) + Y * (2 - 2)) (h3 : 8 * C3 = 2 * (6 - 3) + Y * (3 - 2))
    (h4 : 8 * C4 = 2 * (6 - 4) + Y * (4 - 2)) :
    (1 / 3 - 44 * z / 7) * C2 + 96 * z / 7 * C3 + (2 / 3 - 52 * z / 7) * C4 ≤
      5 / 6 - 2 * z / 7 := by
  have d2 : C2 = 1 := by linarith
  have d3 : C3 = (6 + Y) / 8 := by linarith
  have d4 : C4 = (2 + Y) / 4 := by linarith
  have h : 0 ≤ (43 / 50 - Y) * (1 / 6 - z / 7) := mul_nonneg (by linarith) (by linarith)
  rw [d2, d3, d4]
  linarith

/-- Every X-Z pair has R-coverage at most 5/6-2z/7, which is y_n-L. The bound on Y holds
    for every permitted instance since y_n is at most 5/6+1/50. -/
theorem prR_xz {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hl2 : ∃ s, IGood n M m s ∧ nY s = 2) (hl3 : ∃ s, IGood n M m s ∧ nY s = 3)
    (hl4 : ∃ s, IGood n M m s ∧ nY s = 4) {z Y : ℝ} (h1 : z ≤ 1 / 50)
    (hM : (0 : ℝ) < (M : ℝ)) (hY : (m : ℝ) = Y * (M : ℝ)) (hY1 : Y ≤ 43 / 50)
    (x : Fin n) (q : Fin M) (b : Bool) :
    (∑ ω : Subtype (IGood n M m), prR n M m z ω *
      cover (Sum.inl x) (Sum.inr (Sum.inr (Prod.mk q b))) (iC n M m ω)) ≤
      5 / 6 - 2 * z / 7 := by
  have c2 := mean_xz hn hl2 x q b (t := 2) (by simp) hM hY
  have c3 := mean_xz hn hl3 x q b (t := 3) (by simp) hM hY
  have c4 := mean_xz hn hl4 x q b (t := 4) (by simp) hM hY
  rw [prR_pair (n := n) (M := M) (m := m) (g := xzCov x q b) z (Sum.inl x)
    (Sum.inr (Sum.inr (Prod.mk q b))) (fun s => ixz_cover s x q b)]
  exact xz_prior h1 hY1 c2 c3 c4

/-! Coverage of two distinct X actions, by exchange symmetry and the fixed number of
accepted X actions on each layer. -/

/-- Sum of a function that is constant away from one label. -/
theorem sum_off {n : ℕ} {f : Fin n → ℝ} {x : Fin n} {a P : ℝ} (hx : f x = a)
    (h : ∀ v, Not (v = x) → f v = P) : (∑ v, f v) = (n : ℝ) * P + (a - P) := by
  have h1 : ∀ v, f v + point x v * (P - a) = P := by
    intro v
    by_cases hv : v = x
    · rw [hv, point_same, hx]
      linarith
    · rw [point_ne hv, h v hv]
      linarith
  have h2 : (∑ v, (f v + point x v * (P - a))) = (Fintype.card (Fin n) : ℝ) * P :=
    sum_same h1
  have h3 : (∑ v, (f v + point x v * (P - a))) =
      (∑ v, f v) + ∑ v, point x v * (P - a) := by
    rw [Finset.sum_add_distrib]
  have h4 : (∑ v, point x v * (P - a)) = (∑ v, point x v) * (P - a) := by
    rw [Finset.sum_mul]
  have h5 : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
  have hp : (∑ v, point x v) = 1 := (point_simplex x).2
  rw [hp] at h4
  rw [h5] at h2
  linarith

theorem onX_sq {n M : ℕ} (x : Fin n)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    onX x z * onX x z = onX x z := by
  unfold onX
  exact ind_sq _

/-- Exchanging two X actions does not affect a third one. -/
theorem onX_fix {n M : ℕ} {a b x : Fin n} (h1 : Not (x = a)) (h2 : Not (x = b))
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    onX x (swapX a b z) = onX x z := by
  have h0 : (swapX a b z).1 x = z.1 (sw a b x) := rfl
  have h : (swapX a b z).1 x = z.1 x := by
    rw [h0, sw_ne h1 h2]
  unfold onX
  rw [h]

/-- Joint acceptance of two distinct X actions. The left side is four times the sum over v
    of the joint acceptance frequencies of x and v. -/
theorem mean_two {n M m j : ℕ} [Fintype (Subtype (IGood n M m))] {x y : Fin n}
    (h : Not (y = x)) :
    4 * ((n : ℝ) * mean n M m j (fun z => onX x z * onX y z) +
        (mean n M m j (onX x) - mean n M m j (fun z => onX x z * onX y z))) =
      (6 - (j : ℝ)) * (n : ℝ) * mean n M m j (onX x) := by
  have hy : Not (x = y) := fun e => h e.symm
  have h0 : mean n M m j (fun z => onX x z * onX x z) = mean n M m j (onX x) :=
    mean_congr (fun z _ _ => onX_sq x z)
  have h1 : ∀ v : Fin n, Not (v = x) → mean n M m j (fun z => onX x z * onX v z) =
      mean n M m j (fun z => onX x z * onX y z) := by
    intro v hv
    have hv' : Not (x = v) := fun e => hv e.symm
    have hz : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
        onX x (swapX v y z) * onX v (swapX v y z) = onX x z * onX y z := by
      intro z
      rw [onX_fix hv' hy z, onX_swap v y z]
    exact mean_move (g := fun z => onX x z * onX v z) (g' := fun z => onX x z * onX y z)
      (keep_swapX v y) hz
  have h2 : mean n M m j (fun z => ∑ v : Fin n, onX x z * onX v z) =
      ∑ v : Fin n, mean n M m j (fun z => onX x z * onX v z) :=
    mean_sum (n := n) (M := M) (m := m) (j := j) (fun (v : Fin n)
      (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) =>
        onX x z * onX v z)
  have h3 : (∑ v : Fin n, mean n M m j (fun z => onX x z * onX v z)) =
      (n : ℝ) * mean n M m j (fun z => onX x z * onX y z) +
        (mean n M m j (onX x) - mean n M m j (fun z => onX x z * onX y z)) :=
    sum_off (f := fun (v : Fin n) => mean n M m j (fun z => onX x z * onX v z))
      (x := x) h0 h1
  have hs : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      IGood n M m z → nY z = j → 4 * (∑ v : Fin n, onX x z * onX v z) =
        (6 - (j : ℝ)) * (n : ℝ) * onX x z := by
    intro z hz hj
    have g := good_real hz
    rw [hj] at g
    have g' : 4 * (nX z : ℝ) = (6 - (j : ℝ)) * (n : ℝ) := by linarith
    rw [← Finset.mul_sum, onX_sum, ← g']
    linarith
  have h4 : mean n M m j (fun z => 4 * (∑ v : Fin n, onX x z * onX v z)) =
      mean n M m j (fun z => (6 - (j : ℝ)) * (n : ℝ) * onX x z) := mean_congr hs
  have h5 : mean n M m j (fun z => 4 * (∑ v : Fin n, onX x z * onX v z)) =
      4 * mean n M m j (fun z => ∑ v : Fin n, onX x z * onX v z) :=
    mean_smul (n := n) (M := M) (m := m) (j := j) 4
      (fun z => ∑ v : Fin n, onX x z * onX v z)
  have h6 : mean n M m j (fun z => (6 - (j : ℝ)) * (n : ℝ) * onX x z) =
      (6 - (j : ℝ)) * (n : ℝ) * mean n M m j (onX x) :=
    mean_smul (n := n) (M := M) (m := m) (j := j) ((6 - (j : ℝ)) * (n : ℝ)) (onX x)
  linarith

/-- Coverage of two X actions. -/
noncomputable def xxCov {n M : ℕ} (x y : Fin n)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) : ℝ :=
  onX x z + onX y z - onX x z * onX y z

theorem ixx_cover {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (x y : Fin n) : cover (Sum.inl x) (Sum.inl y) (iSet z) = xxCov x y z := by
  unfold xxCov
  rw [cover_split, ind_x z x, ind_x z y]

theorem xx_scalar {C P a a' A N : ℝ} (h1 : C = a + a' - P) (h2 : 4 * a = A)
    (h3 : 4 * a' = A) (h4 : 4 * (N * P + (a - P)) = A * N * a) :
    16 * ((N - 1) * C) = 8 * (A * (N - 1)) - A * (A * N - 4) := by
  have h5 : A * N * (4 * a) = A * N * A := by rw [h2]
  have h6 : N * (4 * a) = N * A := by rw [h2]
  have h7 : N * (4 * a') = N * A := by rw [h3]
  rw [h1]
  linarith

/-- Coverage of two distinct X actions on the layer with t = 2+4h selected Y pairs. In the
    notation of the source the average is 1-h^2+h(1-h)/(n-1). -/
theorem mean_xx {n M m j : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hl : ∃ z, IGood n M m z ∧ nY z = j) {x y : Fin n} (h : Not (y = x)) {t : ℝ}
    (ht : (j : ℝ) = t) :
    16 * (((n : ℝ) - 1) * mean n M m j (xxCov x y)) =
      8 * ((6 - t) * ((n : ℝ) - 1)) - (6 - t) * ((6 - t) * (n : ℝ) - 4) := by
  have hz : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      xxCov x y z + onX x z * onX y z = onX x z + onX y z := by
    intro z
    unfold xxCov
    exact sub_add_cancel _ _
  have e1 : mean n M m j (fun z => xxCov x y z + onX x z * onX y z) =
      mean n M m j (xxCov x y) + mean n M m j (fun z => onX x z * onX y z) :=
    mean_add (n := n) (M := M) (m := m) (j := j) (xxCov x y)
      (fun z => onX x z * onX y z)
  have e2 : mean n M m j (fun z => xxCov x y z + onX x z * onX y z) =
      mean n M m j (fun z => onX x z + onX y z) := mean_congr (fun z _ _ => hz z)
  have e3 : mean n M m j (fun z => onX x z + onX y z) =
      mean n M m j (onX x) + mean n M m j (onX y) :=
    mean_add (n := n) (M := M) (m := m) (j := j) (onX x) (onX y)
  have e4 : 4 * mean n M m j (onX x) = 6 - (j : ℝ) := mean_x hn hl x
  have e5 : 4 * mean n M m j (onX y) = 6 - (j : ℝ) := mean_x hn hl y
  have e6 := mean_two (n := n) (M := M) (m := m) (j := j) h
  rw [ht] at e4 e5 e6
  have f1 : mean n M m j (xxCov x y) = mean n M m j (onX x) + mean n M m j (onX y) -
      mean n M m j (fun z => onX x z * onX y z) := by
    linarith
  exact xx_scalar f1 e4 e5 e6

theorem weight_pull (c u v w C2 C3 C4 : ℝ) :
    c * (u * C2 + v * C3 + w * C4) = u * (c * C2) + v * (c * C3) + w * (c * C4) := by
  linarith

theorem xx_prior {z n e C2 C3 C4 : ℝ} (hn : 1 < n)
    (hz : z * (n - 2 / 7) = (n - 1) * e - 1 / 6)
    (h2 : 16 * ((n - 1) * C2) = 8 * ((6 - 2) * (n - 1)) - (6 - 2) * ((6 - 2) * n - 4))
    (h3 : 16 * ((n - 1) * C3) = 8 * ((6 - 3) * (n - 1)) - (6 - 3) * ((6 - 3) * n - 4))
    (h4 : 16 * ((n - 1) * C4) = 8 * ((6 - 4) * (n - 1)) - (6 - 4) * ((6 - 4) * n - 4)) :
    (1 / 3 - 44 * z / 7) * C2 + 96 * z / 7 * C3 + (2 / 3 - 52 * z / 7) * C4 =
      5 / 6 + e := by
  have d2 : (n - 1) * C2 = n - 1 := by linarith
  have d3 : (n - 1) * C3 = (15 * n - 12) / 16 := by linarith
  have d4 : (n - 1) * C4 = (12 * n - 8) / 16 := by linarith
  have hp : 0 < n - 1 := by linarith
  have key : (n - 1) * ((1 / 3 - 44 * z / 7) * C2 + 96 * z / 7 * C3 +
      (2 / 3 - 52 * z / 7) * C4) = (n - 1) * (5 / 6 + e) := by
    rw [weight_pull (n - 1) (1 / 3 - 44 * z / 7) (96 * z / 7) (2 / 3 - 52 * z / 7) C2 C3 C4,
      d2, d3, d4]
    linarith
  exact mul_left_cancel₀ (pos_ne hp) key

/-- Every pair of distinct X actions has R-coverage exactly 5/6+e. With e = r+1/n and the
    parameter z of prior_params this is y_n. -/
theorem prR_xx {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hn1 : (1 : ℝ) < (n : ℝ)) (hl2 : ∃ s, IGood n M m s ∧ nY s = 2)
    (hl3 : ∃ s, IGood n M m s ∧ nY s = 3) (hl4 : ∃ s, IGood n M m s ∧ nY s = 4)
    {z e : ℝ} (hz : z * ((n : ℝ) - 2 / 7) = ((n : ℝ) - 1) * e - 1 / 6)
    {x y : Fin n} (h : Not (y = x)) :
    (∑ ω : Subtype (IGood n M m), prR n M m z ω *
      cover (Sum.inl x) (Sum.inl y) (iC n M m ω)) = 5 / 6 + e := by
  have c2 := mean_xx hn hl2 h (t := 2) (by simp)
  have c3 := mean_xx hn hl3 h (t := 3) (by simp)
  have c4 := mean_xx hn hl4 h (t := 4) (by simp)
  rw [prR_pair (n := n) (M := M) (m := m) (g := xxCov x y) z (Sum.inl x)
    (Sum.inl y) (fun s => ixx_cover s x y)]
  exact xx_prior hn1 hz c2 c3 c4

/-! Exhaustive pair certificates. Endpoints of different designated pairs are bounded by
averaging over the four combinations of their orientation flips. No independence of the
selections is used. -/

/-- A pair covers no more than a second pair that accepts whenever the first does. -/
theorem cover_sub {A : Type} [DecidableEq A] {a b c d : A} {D : Finset A}
    (h1 : a ∈ D → Or (c ∈ D) (d ∈ D)) (h2 : b ∈ D → Or (c ∈ D) (d ∈ D)) :
    cover a b D ≤ cover c d D := by
  by_cases hc : c ∈ D
  · rw [cover_left hc]
    exact cover_le_one a b D
  · by_cases hd : d ∈ D
    · rw [cover_right hd]
      exact cover_le_one a b D
    · have ha : Not (a ∈ D) := fun e => Or.elim (h1 e) hc hd
      have hb : Not (b ∈ D) := fun e => Or.elim (h2 e) hc hd
      have h0 : cover a b D = 0 := by
        unfold cover
        rw [if_neg ha, if_neg hb]
      rw [h0]
      exact cover_nonneg c d D

theorem bool_mem {A : Type} (g : Bool → A) (D : Finset A) (c : Bool) (h : g c ∈ D) :
    Or (g true ∈ D) (g false ∈ D) := by
  cases c
  · exact Or.inr h
  · exact Or.inl h

/-- Any two endpoints of one pair cover at most what both endpoints cover. -/
theorem cover_bits {A : Type} [DecidableEq A] (g : Bool → A) (c d : Bool) (D : Finset A) :
    cover (g c) (g d) D ≤ cover (g true) (g false) D :=
  cover_sub (bool_mem g D c) (bool_mem g D d)

theorem bool_flip {c d : Bool} (h : Not (d = c)) : d = not c := by
  cases c
  · cases d
    · exact absurd rfl h
    · rfl
  · cases d
    · rfl
    · exact absurd rfl h

theorem cross_scalar {F G : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) (h2 : G ≤ 1) :
    2 * F + (2 - F) * G ≤ 3 := by
  have h : 0 ≤ (2 - F) * (1 - G) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Two acceptance indicators with separate orientation flips cover at most 3/4 on every
    layer. -/
theorem mean_cross {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    {ρ σ : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) →
      Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))}
    (hρ : Keeps ρ) (hσ : Keeps σ) (hl : ∃ z, IGood n M m z ∧ nY z = j)
    (f g F G : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ)
    (h1 : ∀ z, f z + f (ρ z) = F z) (h2 : ∀ z, g (ρ z) = g z)
    (h3 : ∀ z, g z + g (σ z) = G z) (h4 : ∀ z, F (σ z) = F z)
    (h5 : ∀ z, 0 ≤ F z) (h6 : ∀ z, F z ≤ 1) (h7 : ∀ z, G z ≤ 1) :
    4 * mean n M m j (fun z => f z + g z - f z * g z) ≤ 3 := by
  have a1 : mean n M m j (fun z => f (ρ z) + g (ρ z) - f (ρ z) * g (ρ z)) =
      mean n M m j (fun z => f z + g z - f z * g z) :=
    mean_keep (n := n) (M := M) (m := m) (j := j) hρ (fun z => f z + g z - f z * g z)
  have a2 : mean n M m j (fun z => (f z + g z - f z * g z) +
      (f (ρ z) + g (ρ z) - f (ρ z) * g (ρ z))) =
      mean n M m j (fun z => f z + g z - f z * g z) +
        mean n M m j (fun z => f (ρ z) + g (ρ z) - f (ρ z) * g (ρ z)) :=
    mean_add (n := n) (M := M) (m := m) (j := j) (fun z => f z + g z - f z * g z)
      (fun z => f (ρ z) + g (ρ z) - f (ρ z) * g (ρ z))
  have b1 : ∀ z, (f z + g z - f z * g z) + (f (ρ z) + g (ρ z) - f (ρ z) * g (ρ z)) =
      F z + (2 - F z) * g z := by
    intro z
    rw [h2 z, ← h1 z]
    linarith
  have a3 : mean n M m j (fun z => (f z + g z - f z * g z) +
      (f (ρ z) + g (ρ z) - f (ρ z) * g (ρ z))) =
      mean n M m j (fun z => F z + (2 - F z) * g z) := mean_congr (fun z _ _ => b1 z)
  have a4 : mean n M m j (fun z => F (σ z) + (2 - F (σ z)) * g (σ z)) =
      mean n M m j (fun z => F z + (2 - F z) * g z) :=
    mean_keep (n := n) (M := M) (m := m) (j := j) hσ (fun z => F z + (2 - F z) * g z)
  have a5 : mean n M m j (fun z => (F z + (2 - F z) * g z) +
      (F (σ z) + (2 - F (σ z)) * g (σ z))) =
      mean n M m j (fun z => F z + (2 - F z) * g z) +
        mean n M m j (fun z => F (σ z) + (2 - F (σ z)) * g (σ z)) :=
    mean_add (n := n) (M := M) (m := m) (j := j) (fun z => F z + (2 - F z) * g z)
      (fun z => F (σ z) + (2 - F (σ z)) * g (σ z))
  have b2 : ∀ z, (F z + (2 - F z) * g z) + (F (σ z) + (2 - F (σ z)) * g (σ z)) ≤ 3 := by
    intro z
    have h := cross_scalar (h5 z) (h6 z) (h7 z)
    rw [← h3 z] at h
    rw [h4 z]
    linarith
  have a6 : mean n M m j (fun z => (F z + (2 - F z) * g z) +
      (F (σ z) + (2 - F (σ z)) * g (σ z))) ≤ mean n M m j (fun _ => (3 : ℝ)) :=
    mean_mono (fun z _ _ => b2 z)
  have a7 : mean n M m j (fun _ => (3 : ℝ)) = 3 := mean_const hl 3
  linarith

theorem selY_ge {n M : ℕ} (p : Fin 4)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    0 ≤ selY p z := by
  unfold selY
  exact ind_ge _

theorem selY_le {n M : ℕ} (p : Fin 4)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    selY p z ≤ 1 := by
  unfold selY
  exact ind_le _

theorem selZ_ge {n M : ℕ} (q : Fin M)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    0 ≤ selZ q z := by
  unfold selZ
  exact ind_ge _

theorem selZ_le {n M : ℕ} (q : Fin M)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    selZ q z ≤ 1 := by
  unfold selZ
  exact ind_le _

/-- Flipping one Y pair does not affect another. -/
theorem onY_fix {n M : ℕ} {p q : Fin 4} (h : Not (q = p)) (b : Bool)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    onY q b (flipY p z) = onY q b z := by
  have h0 : (flipY p z).2.1 q = tog p z.2.1 q := rfl
  have h1 : (flipY p z).2.1 q = z.2.1 q := by
    rw [h0, tog_ne h]
  unfold onY
  rw [h1]

/-- Flipping one Z pair does not affect another. -/
theorem onZ_fix {n M : ℕ} {p q : Fin M} (h : Not (q = p)) (b : Bool)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    onZ q b (flipZ p z) = onZ q b z := by
  have h0 : (flipZ p z).2.2 q = tog p z.2.2 q := rfl
  have h1 : (flipZ p z).2.2 q = z.2.2 q := by
    rw [h0, tog_ne h]
  unfold onZ
  rw [h1]

theorem selY_fix {n M : ℕ} (p q : Fin 4)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    selY p (flipY q z) = selY p z := by
  have h0 : (flipY q z).2.1 p = tog q z.2.1 p := rfl
  unfold selY
  rw [h0, tog_some]

theorem selZ_fix {n M : ℕ} (p q : Fin M)
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool))) :
    selZ p (flipZ q z) = selZ p z := by
  have h0 : (flipZ q z).2.2 p = tog q z.2.2 p := rfl
  unfold selZ
  rw [h0, tog_some]

theorem iyy_cover {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (p q : Fin 4) (b c : Bool) :
    cover (Sum.inr (Sum.inl (Prod.mk p b))) (Sum.inr (Sum.inl (Prod.mk q c))) (iSet z) =
      onY p b z + onY q c z - onY p b z * onY q c z := by
  rw [cover_split, ind_y z p b, ind_y z q c]

theorem iyz_cover {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (p : Fin 4) (q : Fin M) (b c : Bool) :
    cover (Sum.inr (Sum.inl (Prod.mk p b))) (Sum.inr (Sum.inr (Prod.mk q c))) (iSet z) =
      onY p b z + onZ q c z - onY p b z * onZ q c z := by
  rw [cover_split, ind_y z p b, ind_z z q c]

theorem izz_cover {n M : ℕ}
    (z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (p q : Fin M) (b c : Bool) :
    cover (Sum.inr (Sum.inr (Prod.mk p b))) (Sum.inr (Sum.inr (Prod.mk q c))) (iSet z) =
      onZ p b z + onZ q c z - onZ p b z * onZ q c z := by
  rw [cover_split, ind_z z p b, ind_z z q c]

/-- Endpoints of two different Y pairs cover at most 3/4 on every layer. -/
theorem mean_yy {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    (hl : ∃ z, IGood n M m z ∧ nY z = j) {p q : Fin 4} (h : Not (q = p)) (b c : Bool) :
    4 * mean n M m j (fun z => onY p b z + onY q c z - onY p b z * onY q c z) ≤ 3 :=
  mean_cross (n := n) (M := M) (m := m) (j := j) (keep_flipY p) (keep_flipY q) hl
    (onY p b) (onY q c) (selY p) (selY q) (fun z => flipY_sum p b z)
    (fun z => onY_fix h c z) (fun z => flipY_sum q c z) (fun z => selY_fix p q z)
    (fun z => selY_ge p z) (fun z => selY_le p z) (fun z => selY_le q z)

/-- A Y endpoint and a Z endpoint cover at most 3/4 on every layer. -/
theorem mean_yz {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    (hl : ∃ z, IGood n M m z ∧ nY z = j) (p : Fin 4) (q : Fin M) (b c : Bool) :
    4 * mean n M m j (fun z => onY p b z + onZ q c z - onY p b z * onZ q c z) ≤ 3 := by
  have h2 : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      onZ q c (flipY p z) = onZ q c z := fun _ => rfl
  have h4 : ∀ z : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      selY p (flipZ q z) = selY p z := fun _ => rfl
  exact mean_cross (n := n) (M := M) (m := m) (j := j) (keep_flipY p) (keep_flipZ q) hl
    (onY p b) (onZ q c) (selY p) (selZ q) (fun z => flipY_sum p b z) h2
    (fun z => flipZ_sum q c z) h4 (fun z => selY_ge p z) (fun z => selY_le p z)
    (fun z => selZ_le q z)

/-- Endpoints of two different Z pairs cover at most 3/4 on every layer. -/
theorem mean_zz {n M m j : ℕ} [Fintype (Subtype (IGood n M m))]
    (hl : ∃ z, IGood n M m z ∧ nY z = j) {p q : Fin M} (h : Not (q = p)) (b c : Bool) :
    4 * mean n M m j (fun z => onZ p b z + onZ q c z - onZ p b z * onZ q c z) ≤ 3 :=
  mean_cross (n := n) (M := M) (m := m) (j := j) (keep_flipZ p) (keep_flipZ q) hl
    (onZ p b) (onZ q c) (selZ p) (selZ q) (fun z => flipZ_sum p b z)
    (fun z => onZ_fix h c z) (fun z => flipZ_sum q c z) (fun z => selZ_fix p q z)
    (fun z => selZ_ge p z) (fun z => selZ_le p z) (fun z => selZ_le q z)

theorem cross_prior {z C2 C3 C4 : ℝ} (h0 : 0 ≤ z) (hz : z ≤ 1 / 50) (h2 : 4 * C2 ≤ 3)
    (h3 : 4 * C3 ≤ 3) (h4 : 4 * C4 ≤ 3) :
    (1 / 3 - 44 * z / 7) * C2 + 96 * z / 7 * C3 + (2 / 3 - 52 * z / 7) * C4 ≤
      5 / 6 - 2 * z / 7 := by
  have e2 : 0 ≤ (1 / 3 - 44 * z / 7) * (3 - 4 * C2) :=
    mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ 96 * z / 7 * (3 - 4 * C3) := mul_nonneg (by linarith) (by linarith)
  have e4 : 0 ≤ (2 / 3 - 52 * z / 7) * (3 - 4 * C4) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- A pair that covers at most 3/4 on every layer has R-coverage at most y_n-L. -/
theorem prR_cross {n M m : ℕ} [Fintype (Subtype (IGood n M m))] {z : ℝ} (h0 : 0 ≤ z)
    (h1 : z ≤ 1 / 50) (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)))
    {g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ}
    (hg : ∀ s : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      cover a b (iSet s) = g s)
    (h2 : 4 * mean n M m 2 g ≤ 3) (h3 : 4 * mean n M m 3 g ≤ 3)
    (h4 : 4 * mean n M m 4 g ≤ 3) :
    (∑ ω : Subtype (IGood n M m), prR n M m z ω * cover a b (iC n M m ω)) ≤
      5 / 6 - 2 * z / 7 := by
  rw [prR_pair (n := n) (M := M) (m := m) (g := g) z a b hg]
  exact cross_prior h0 h1 h2 h3 h4

/-- Average coverage of a pair of actions under weights P on the states. -/
noncomputable def pcov {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    (P : Subtype (IGood n M m) → ℝ)
    (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) : ℝ :=
  ∑ ω : Subtype (IGood n M m), P ω * cover a b (iC n M m ω)

theorem pcov_mono {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    {P : Subtype (IGood n M m) → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {a b c d : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))}
    (h : ∀ ω : Subtype (IGood n M m),
      cover a b (iC n M m ω) ≤ cover c d (iC n M m ω)) :
    pcov P a b ≤ pcov P c d := by
  have h' : ∀ ω : Subtype (IGood n M m),
      P ω * cover a b (iC n M m ω) ≤ P ω * cover c d (iC n M m ω) := by
    intro ω
    have h0 := h ω
    have k : 0 ≤ P ω * (cover c d (iC n M m ω) - cover a b (iC n M m ω)) :=
      mul_nonneg (hP ω) (by linarith)
    linarith
  unfold pcov
  exact Finset.sum_le_sum (fun ω _ => h' ω)

theorem pcov_comm {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    (P : Subtype (IGood n M m) → ℝ)
    (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    pcov P a b = pcov P b a := by
  have h : ∀ ω : Subtype (IGood n M m),
      P ω * cover a b (iC n M m ω) = P ω * cover b a (iC n M m ω) := by
    intro ω
    rw [cover_comm a b (iC n M m ω)]
  unfold pcov
  exact Finset.sum_congr rfl (fun ω _ => h ω)

/-- Two distinct X actions. -/
def XPair {n M : ℕ} (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    Prop :=
  ∃ x y : Fin n, Not (y = x) ∧ a = Sum.inl x ∧ b = Sum.inl y

/-- Two endpoints, possibly equal, of one designated Y pair. -/
def YPair {n M : ℕ} (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    Prop :=
  ∃ (p : Fin 4) (c d : Bool), a = Sum.inr (Sum.inl (Prod.mk p c)) ∧
    b = Sum.inr (Sum.inl (Prod.mk p d))

/-- The two different endpoints of one designated Z pair, in either order. -/
def ZPair {n M : ℕ} (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    Prop :=
  ∃ (q : Fin M) (c : Bool), a = Sum.inr (Sum.inr (Prod.mk q c)) ∧
    b = Sum.inr (Sum.inr (Prod.mk q (not c)))

/-- Exhaustive classification of pairs of actions. Repeated X and Z endpoints are dominated
    by a mixed pair. -/
theorem pair_cases {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    {P : Subtype (IGood n M m) → ℝ} (hP : ∀ ω, 0 ≤ P ω) {K : ℝ} (x0 : Fin n)
    (xy : ∀ (x : Fin n) (p : Fin 4) (c : Bool),
      pcov P (Sum.inl x) (Sum.inr (Sum.inl (Prod.mk p c))) ≤ K)
    (xz : ∀ (x : Fin n) (q : Fin M) (c : Bool),
      pcov P (Sum.inl x) (Sum.inr (Sum.inr (Prod.mk q c))) ≤ K)
    (yy : ∀ (p q : Fin 4) (c d : Bool), Not (q = p) →
      pcov P (Sum.inr (Sum.inl (Prod.mk p c))) (Sum.inr (Sum.inl (Prod.mk q d))) ≤ K)
    (yz : ∀ (p : Fin 4) (q : Fin M) (c d : Bool),
      pcov P (Sum.inr (Sum.inl (Prod.mk p c))) (Sum.inr (Sum.inr (Prod.mk q d))) ≤ K)
    (zz : ∀ (p q : Fin M) (c d : Bool), Not (q = p) →
      pcov P (Sum.inr (Sum.inr (Prod.mk p c))) (Sum.inr (Sum.inr (Prod.mk q d))) ≤ K)
    (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    Or (pcov P a b ≤ K) (Or (XPair a b) (Or (YPair a b) (ZPair a b))) := by
  rcases a with x | ⟨p, c⟩ | ⟨p, c⟩
  · rcases b with y | ⟨q, d⟩ | ⟨q, d⟩
    · by_cases h : y = x
      · rw [h]
        refine Or.inl (le_trans ?_ (xy x 0 true))
        exact pcov_mono hP (fun ω => cover_sub (fun e => Or.inl e) (fun e => Or.inl e))
      · exact Or.inr (Or.inl ⟨x, y, h, rfl, rfl⟩)
    · exact Or.inl (xy x q d)
    · exact Or.inl (xz x q d)
  · rcases b with y | ⟨q, d⟩ | ⟨q, d⟩
    · exact Or.inl (le_trans (le_of_eq (pcov_comm P _ _)) (xy y p c))
    · by_cases h : q = p
      · refine Or.inr (Or.inr (Or.inl ⟨p, c, d, rfl, ?_⟩))
        rw [h]
      · exact Or.inl (yy p q c d h)
    · exact Or.inl (yz p q c d)
  · rcases b with y | ⟨q, d⟩ | ⟨q, d⟩
    · exact Or.inl (le_trans (le_of_eq (pcov_comm P _ _)) (xz y p c))
    · exact Or.inl (le_trans (le_of_eq (pcov_comm P _ _)) (yz q p d c))
    · by_cases h : q = p
      · by_cases e : d = c
        · rw [h, e]
          refine Or.inl (le_trans ?_ (xz x0 p c))
          exact pcov_mono hP (fun ω => cover_sub (fun k => Or.inr k) (fun k => Or.inr k))
        · refine Or.inr (Or.inr (Or.inr ⟨p, c, rfl, ?_⟩))
          rw [h, bool_flip e]
      · exact Or.inl (zz p q c d h)

theorem ypair_le {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    {P : Subtype (IGood n M m) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (p : Fin 4) (c d : Bool) :
    pcov P (Sum.inr (Sum.inl (Prod.mk p c))) (Sum.inr (Sum.inl (Prod.mk p d))) ≤
      pcov P (Sum.inr (Sum.inl (Prod.mk p true))) (Sum.inr (Sum.inl (Prod.mk p false))) :=
  pcov_mono hP (fun ω => cover_bits
    (fun b : Bool => (Sum.inr (Sum.inl (Prod.mk p b)) :
      Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)))) c d (iC n M m ω))

theorem zpair_le {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    {P : Subtype (IGood n M m) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (q : Fin M) (c d : Bool) :
    pcov P (Sum.inr (Sum.inr (Prod.mk q c))) (Sum.inr (Sum.inr (Prod.mk q d))) ≤
      pcov P (Sum.inr (Sum.inr (Prod.mk q true))) (Sum.inr (Sum.inr (Prod.mk q false))) :=
  pcov_mono hP (fun ω => cover_bits
    (fun b : Bool => (Sum.inr (Sum.inr (Prod.mk q b)) :
      Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)))) c d (iC n M m ω))

/-- Under R every pair other than two distinct X actions or a designated Z pair has
    coverage at most 5/6-2z/7, which is y_n-L. -/
theorem prR_gap {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hl2 : ∃ s, IGood n M m s ∧ nY s = 2) (hl3 : ∃ s, IGood n M m s ∧ nY s = 3)
    (hl4 : ∃ s, IGood n M m s ∧ nY s = 4) {z Y : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 50)
    (hM : (0 : ℝ) < (M : ℝ)) (hY : (m : ℝ) = Y * (M : ℝ)) (hY1 : Y ≤ 43 / 50)
    (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    Or (pcov (prR n M m z) a b ≤ 5 / 6 - 2 * z / 7) (Or (XPair a b) (ZPair a b)) := by
  have hP : ∀ ω, 0 ≤ prR n M m z ω := (prR_law h0 h1 hl2 hl3 hl4).1
  have xy : ∀ (x : Fin n) (p : Fin 4) (c : Bool),
      pcov (prR n M m z) (Sum.inl x) (Sum.inr (Sum.inl (Prod.mk p c))) ≤
        5 / 6 - 2 * z / 7 :=
    fun x p c => le_of_eq (prR_xy hn hl2 hl3 hl4 z x p c)
  have xz : ∀ (x : Fin n) (q : Fin M) (c : Bool),
      pcov (prR n M m z) (Sum.inl x) (Sum.inr (Sum.inr (Prod.mk q c))) ≤
        5 / 6 - 2 * z / 7 :=
    fun x q c => prR_xz hn hl2 hl3 hl4 h1 hM hY hY1 x q c
  have yy : ∀ (p q : Fin 4) (c d : Bool), Not (q = p) →
      pcov (prR n M m z) (Sum.inr (Sum.inl (Prod.mk p c)))
        (Sum.inr (Sum.inl (Prod.mk q d))) ≤ 5 / 6 - 2 * z / 7 := by
    intro p q c d h
    exact prR_cross (n := n) (M := M) (m := m)
      (g := fun s => onY p c s + onY q d s - onY p c s * onY q d s) h0 h1 _ _
      (fun s => iyy_cover s p q c d) (mean_yy hl2 h c d) (mean_yy hl3 h c d)
      (mean_yy hl4 h c d)
  have yz : ∀ (p : Fin 4) (q : Fin M) (c d : Bool),
      pcov (prR n M m z) (Sum.inr (Sum.inl (Prod.mk p c)))
        (Sum.inr (Sum.inr (Prod.mk q d))) ≤ 5 / 6 - 2 * z / 7 := by
    intro p q c d
    exact prR_cross (n := n) (M := M) (m := m)
      (g := fun s => onY p c s + onZ q d s - onY p c s * onZ q d s) h0 h1 _ _
      (fun s => iyz_cover s p q c d) (mean_yz hl2 p q c d) (mean_yz hl3 p q c d)
      (mean_yz hl4 p q c d)
  have zz : ∀ (p q : Fin M) (c d : Bool), Not (q = p) →
      pcov (prR n M m z) (Sum.inr (Sum.inr (Prod.mk p c)))
        (Sum.inr (Sum.inr (Prod.mk q d))) ≤ 5 / 6 - 2 * z / 7 := by
    intro p q c d h
    exact prR_cross (n := n) (M := M) (m := m)
      (g := fun s => onZ p c s + onZ q d s - onZ p c s * onZ q d s) h0 h1 _ _
      (fun s => izz_cover s p q c d) (mean_zz hl2 h c d) (mean_zz hl3 h c d)
      (mean_zz hl4 h c d)
  rcases pair_cases hP (Fin.mk 0 hn) xy xz yy yz zz a b with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨p, c, d, ha, hb⟩ := h
    rw [ha, hb]
    exact Or.inl (le_trans (ypair_le hP p c d) (le_of_eq (prR_yy hl2 hl3 hl4 z p)))
  · exact Or.inr (Or.inr h)

/-- Every pair of actions has R-coverage at most y_n = 5/6+e. -/
theorem prR_cap {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hn1 : (1 : ℝ) < (n : ℝ)) (hl2 : ∃ s, IGood n M m s ∧ nY s = 2)
    (hl3 : ∃ s, IGood n M m s ∧ nY s = 3) (hl4 : ∃ s, IGood n M m s ∧ nY s = 4)
    {z e Y : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 50) (hM : (0 : ℝ) < (M : ℝ))
    (hY : (m : ℝ) = Y * (M : ℝ)) (hYe : Y = 5 / 6 + e) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 50)
    (hz : z * ((n : ℝ) - 2 / 7) = ((n : ℝ) - 1) * e - 1 / 6)
    (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    pcov (prR n M m z) a b ≤ Y := by
  have hP : ∀ ω, 0 ≤ prR n M m z ω := (prR_law h0 h1 hl2 hl3 hl4).1
  have hY1 : Y ≤ 43 / 50 := by linarith
  rcases prR_gap hn hl2 hl3 hl4 h0 h1 hM hY hY1 a b with h | h | h
  · linarith
  · obtain ⟨x, y, hne, ha, hb⟩ := h
    rw [ha, hb, hYe]
    exact le_of_eq (prR_xx hn hn1 hl2 hl3 hl4 hz hne)
  · obtain ⟨q, c, ha, hb⟩ := h
    rw [ha, hb]
    exact le_trans (zpair_le hP q c (not c)) (le_of_eq (prR_zz hl2 hl3 hl4 z q hM hY))

/-! Pair coverage under the last-layer law B. -/

theorem last_cover {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)))
    {g : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)) → ℝ}
    (hg : ∀ s : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)),
      cover a b (iSet s) = g s) :
    pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) a b = mean n M m 4 g :=
  mean_cover 4 a b hg

theorem last_xx {n C : ℝ} (hn : 100 ≤ n)
    (h : 16 * ((n - 1) * C) = 8 * ((6 - 4) * (n - 1)) - (6 - 4) * ((6 - 4) * n - 4)) :
    3 / 4 ≤ C ∧ C ≤ 5 / 6 := by
  have hp : 0 < n - 1 := by linarith
  have h1 : 0 ≤ (n - 1) * (C - 3 / 4) := by linarith
  have h2 : 0 ≤ (n - 1) * (5 / 6 - C) := by linarith
  have k1 := pos_mul_cancel hp h1
  have k2 := pos_mul_cancel hp h2
  exact And.intro (by linarith) (by linarith)

/-- Two distinct X actions have B-coverage between 3/4 and 5/6. -/
theorem last_x {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hn1 : (100 : ℝ) ≤ (n : ℝ)) (hl : ∃ s, IGood n M m s ∧ nY s = 4) {x y : Fin n}
    (h : Not (y = x)) :
    3 / 4 ≤ pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) (Sum.inl x)
        (Sum.inl y) ∧
      pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) (Sum.inl x)
        (Sum.inl y) ≤ 5 / 6 := by
  have h1 := last_cover (n := n) (M := M) (m := m) (g := xxCov x y) (Sum.inl x)
    (Sum.inl y) (fun s => ixx_cover s x y)
  have h2 := mean_xx (n := n) (M := M) (m := m) hn hl h (t := 4) (by simp)
  rw [h1]
  exact last_xx hn1 h2

theorem iz_both {n M : ℕ}
    (s : Prod (Fin n → Bool) (Prod (Fin 4 → Option Bool) (Fin M → Option Bool)))
    (q : Fin M) (c : Bool) :
    cover (Sum.inr (Sum.inr (Prod.mk q c))) (Sum.inr (Sum.inr (Prod.mk q (not c))))
      (iSet s) = selZ q s := by
  cases c
  · rw [cover_comm]
    exact iz_cover s q
  · exact iz_cover s q

/-- A designated Z pair has B-coverage exactly Y = m/M. -/
theorem last_zz {n M m : ℕ} [Fintype (Subtype (IGood n M m))]
    (hl : ∃ s, IGood n M m s ∧ nY s = 4) {Y : ℝ} (hM : (0 : ℝ) < (M : ℝ))
    (hY : (m : ℝ) = Y * (M : ℝ)) (q : Fin M) (c : Bool) :
    pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4)
      (Sum.inr (Sum.inr (Prod.mk q c))) (Sum.inr (Sum.inr (Prod.mk q (not c)))) = Y := by
  have h1 := last_cover (n := n) (M := M) (m := m) (g := selZ q)
    (Sum.inr (Sum.inr (Prod.mk q c))) (Sum.inr (Sum.inr (Prod.mk q (not c))))
    (fun s => iz_both s q c)
  have h2 : (M : ℝ) * mean n M m 4 (selZ q) = (m : ℝ) := mean_selZ hl q
  have h3 : (M : ℝ) * mean n M m 4 (selZ q) = (M : ℝ) * Y := by linarith
  rw [h1]
  exact mul_left_cancel₀ (pos_ne hM) h3

/-- Classification of pairs under B at the level Y. -/
theorem last_pairs {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hl : ∃ s, IGood n M m s ∧ nY s = 4) {Y : ℝ} (hM : (0 : ℝ) < (M : ℝ))
    (hY : (m : ℝ) = Y * (M : ℝ)) (hY0 : 5 / 6 ≤ Y)
    (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    Or (pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) a b ≤ Y)
      (Or (XPair a b) (Or (YPair a b) (ZPair a b))) := by
  have hP : ∀ ω, 0 ≤ unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4 ω :=
    fun ω => unif_nonneg _ 4 ω
  have xy : ∀ (x : Fin n) (p : Fin 4) (c : Bool),
      pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) (Sum.inl x)
        (Sum.inr (Sum.inl (Prod.mk p c))) ≤ Y := by
    intro x p c
    have h1 := last_cover (n := n) (M := M) (m := m) (g := xyCov x p c) (Sum.inl x)
      (Sum.inr (Sum.inl (Prod.mk p c))) (fun s => ixy_cover s x p c)
    have h2 := mean_xy (n := n) (M := M) (m := m) hn hl x p c (t := 4) (by simp)
    rw [h1]
    linarith
  have xz : ∀ (x : Fin n) (q : Fin M) (c : Bool),
      pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) (Sum.inl x)
        (Sum.inr (Sum.inr (Prod.mk q c))) ≤ Y := by
    intro x q c
    have h1 := last_cover (n := n) (M := M) (m := m) (g := xzCov x q c) (Sum.inl x)
      (Sum.inr (Sum.inr (Prod.mk q c))) (fun s => ixz_cover s x q c)
    have h2 := mean_xz (n := n) (M := M) (m := m) hn hl x q c (t := 4) (by simp) hM hY
    rw [h1]
    linarith
  have yy : ∀ (p q : Fin 4) (c d : Bool), Not (q = p) →
      pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4)
        (Sum.inr (Sum.inl (Prod.mk p c))) (Sum.inr (Sum.inl (Prod.mk q d))) ≤ Y := by
    intro p q c d h
    have h1 := last_cover (n := n) (M := M) (m := m)
      (g := fun s => onY p c s + onY q d s - onY p c s * onY q d s)
      (Sum.inr (Sum.inl (Prod.mk p c))) (Sum.inr (Sum.inl (Prod.mk q d)))
      (fun s => iyy_cover s p q c d)
    have h2 := mean_yy (n := n) (M := M) (m := m) hl h c d
    rw [h1]
    linarith
  have yz : ∀ (p : Fin 4) (q : Fin M) (c d : Bool),
      pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4)
        (Sum.inr (Sum.inl (Prod.mk p c))) (Sum.inr (Sum.inr (Prod.mk q d))) ≤ Y := by
    intro p q c d
    have h1 := last_cover (n := n) (M := M) (m := m)
      (g := fun s => onY p c s + onZ q d s - onY p c s * onZ q d s)
      (Sum.inr (Sum.inl (Prod.mk p c))) (Sum.inr (Sum.inr (Prod.mk q d)))
      (fun s => iyz_cover s p q c d)
    have h2 := mean_yz (n := n) (M := M) (m := m) hl p q c d
    rw [h1]
    linarith
  have zz : ∀ (p q : Fin M) (c d : Bool), Not (q = p) →
      pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4)
        (Sum.inr (Sum.inr (Prod.mk p c))) (Sum.inr (Sum.inr (Prod.mk q d))) ≤ Y := by
    intro p q c d h
    have h1 := last_cover (n := n) (M := M) (m := m)
      (g := fun s => onZ p c s + onZ q d s - onZ p c s * onZ q d s)
      (Sum.inr (Sum.inr (Prod.mk p c))) (Sum.inr (Sum.inr (Prod.mk q d)))
      (fun s => izz_cover s p q c d)
    have h2 := mean_zz (n := n) (M := M) (m := m) hl h c d
    rw [h1]
    linarith
  exact pair_cases hP (Fin.mk 0 hn) xy xz yy yz zz a b

/-- Under B only the endpoints of one designated Y pair can cover more than Y. -/
theorem last_gap {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hn1 : (100 : ℝ) ≤ (n : ℝ)) (hl : ∃ s, IGood n M m s ∧ nY s = 4) {Y : ℝ}
    (hM : (0 : ℝ) < (M : ℝ)) (hY : (m : ℝ) = Y * (M : ℝ)) (hY0 : 5 / 6 ≤ Y)
    (a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    Or (pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) a b ≤ Y)
      (YPair a b) := by
  rcases last_pairs hn hl hM hY hY0 a b with h | h | h | h
  · exact Or.inl h
  · obtain ⟨x, y, hne, ha, hb⟩ := h
    rw [ha, hb]
    exact Or.inl (le_trans (last_x (M := M) (m := m) hn hn1 hl hne).2 hY0)
  · exact Or.inr h
  · obtain ⟨q, c, ha, hb⟩ := h
    rw [ha, hb]
    exact Or.inl (le_of_eq (last_zz hl hM hY q c))

/-- The exceptional witness pairs have B-coverage at least 3/2-Y. -/
theorem last_exc {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hn1 : (100 : ℝ) ≤ (n : ℝ)) (hl : ∃ s, IGood n M m s ∧ nY s = 4) {Y : ℝ}
    (hM : (0 : ℝ) < (M : ℝ)) (hY : (m : ℝ) = Y * (M : ℝ)) (hY0 : 5 / 6 ≤ Y)
    {a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))}
    (h : Or (XPair a b) (ZPair a b)) :
    1 + 1 / 2 - Y ≤ pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) a b := by
  rcases h with ⟨x, y, hne, ha, hb⟩ | ⟨q, c, ha, hb⟩
  · have k := (last_x (M := M) (m := m) hn hn1 hl hne).1
    rw [ha, hb]
    linarith
  · have k := last_zz hl hM hY q c
    rw [ha, hb, k]
    linarith

/-- The exceptional witness pairs do not use Y endpoints. -/
theorem exc_side {n M : ℕ}
    {a : Bool → Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))}
    (h : Or (XPair (a true) (a false)) (ZPair (a true) (a false))) (p : Fin 4) :
    ∀ o e : Bool, Not (a o = Sum.inr (Sum.inl (Prod.mk p e))) := by
  intro o e k
  rcases h with ⟨x, y, _, h1, h2⟩ | ⟨q, c, h1, h2⟩
  · cases o
    · rw [h2] at k
      cases k
    · rw [h1] at k
      cases k
  · cases o
    · rw [h2] at k
      cases k
    · rw [h1] at k
      cases k

/-- The three-way hypothesis of rate_certificate for the family I(r,n,M). -/
theorem i_pairs {n M m : ℕ} [Fintype (Subtype (IGood n M m))] (hn : 0 < n)
    (hn1 : (100 : ℝ) ≤ (n : ℝ)) (hl2 : ∃ s, IGood n M m s ∧ nY s = 2)
    (hl3 : ∃ s, IGood n M m s ∧ nY s = 3) (hl4 : ∃ s, IGood n M m s ∧ nY s = 4)
    {z Y L : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 50) (hM : (0 : ℝ) < (M : ℝ))
    (hY : (m : ℝ) = Y * (M : ℝ)) (hY0 : 5 / 6 ≤ Y) (hY1 : Y ≤ 43 / 50)
    (hL : Y - L = 5 / 6 - 2 * z / 7)
    (a b : Bool → Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool))) :
    Or (pcov (prR n M m z) (a true) (a false) ≤ Y - L)
      (Or (pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) (b true) (b false) ≤ Y)
        ((1 + 1 / 2 - Y ≤ pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4)
            (a true) (a false)) ∧
          Flips (iC n M m) (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4)
            (fun ω => ω) a b)) := by
  rcases prR_gap hn hl2 hl3 hl4 h0 h1 hM hY hY1 (a true) (a false) with h | h
  · exact Or.inl (le_trans h (le_of_eq hL.symm))
  · rcases last_gap hn hn1 hl4 hM hY hY0 (b true) (b false) with k | k
    · exact Or.inr (Or.inl k)
    · obtain ⟨p, c, d, hc, hd⟩ := k
      have low : 1 + 1 / 2 - Y ≤
          pcov (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) (a true) (a false) :=
        last_exc hn hn1 hl4 hM hY hY0 h
      have hb : ∀ o, ∃ e, b o = Sum.inr (Sum.inl (Prod.mk p e)) := by
        intro o
        cases o
        · exact ⟨d, hd⟩
        · exact ⟨c, hc⟩
      exact Or.inr (Or.inr (And.intro low (i_flips p a b (exc_side h p) hb)))

theorem hundred_cast {n : ℕ} (h : 100 ≤ n) : (100 : ℝ) ≤ (n : ℝ) := by
  have h1 : ((100 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h
  have h2 : ((100 : ℕ) : ℝ) = 100 := by simp
  exact le_trans (le_of_eq h2.symm) h1

/-- Certificates assembled for one instance, with d = 1/n and L = r+d+2z/7. Every full
    purchase guarantee is at most y_n, and every refitted thinning rate obeys the lower
    bound of proposition (1). -/
theorem i_core {n M m : ℕ} [Fintype (Subtype (IGood n M m))] {r d : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 100) (hn100 : 100 ≤ n) (hn4 : ∃ k : ℕ, n = 4 * k) (hM : 0 < M)
    (hd : d * (n : ℝ) = 1) (hm : (m : ℝ) = (5 / 6 + r + d) * (M : ℝ))
    {F : Finset (Subtype (IGood n M m) → Bool)} :
    ∃ z : ℝ, z * ((n : ℝ) - 2 / 7) = ((n : ℝ) - 1) * (r + d) - 1 / 6 ∧
      0 < r + d + 2 * z / 7 ∧
      (∀ v : ℝ, v ∈ PaidSet F (iC n M m) → v ≤ 5 / 6 + r + d) ∧
      ∀ η q : ℝ, q ∈ ThinnedSet F (iC n M m) (3 / 4) (5 / 6 + r + d) η →
        1 / (4 * (5 / 6 + r + d - 1 / 2)) -
          (2 * (1 / (4 * (5 / 6 + r + d - 1 / 2))) - 1) * (η / (r + d + 2 * z / 7)) ≤ q := by
  obtain ⟨k, hk⟩ := hn4
  have hn : 0 < n := by omega
  have hnr : (100 : ℝ) ≤ (n : ℝ) := hundred_cast hn100
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnd : 0 ≤ (n : ℝ) * d := by linarith
  have hd0 : 0 ≤ d := pos_mul_cancel hn0 hnd
  have hmM : m ≤ M := Nat.cast_le.mp (y_bounds hr0 hr1 hnr hd0 hd hMr hm).1
  have hl2 : ∃ s, IGood n M m s ∧ nY s = 2 := layer_exists hk hmM (by omega) (by omega)
  have hl3 : ∃ s, IGood n M m s ∧ nY s = 3 := layer_exists hk hmM (by omega) (by omega)
  have hl4 : ∃ s, IGood n M m s ∧ nY s = 4 := layer_exists hk hmM (by omega) (by omega)
  have hnz : 0 < (n : ℝ) - 2 / 7 := by linarith
  obtain ⟨z, hz⟩ := scale_exists hnz (((n : ℝ) - 1) * (r + d) - 1 / 6)
  obtain ⟨p1, p2, p3, p4, p5⟩ := prior_params hr0 hr1 hnr hd0 hd hz
  have z0 : 0 ≤ z := by linarith
  have z1 : z ≤ 1 / 50 := by linarith
  have e0 : 0 ≤ r + d := by linarith
  have y0 : 5 / 6 ≤ 5 / 6 + r + d := by linarith
  have y1 : 5 / 6 + r + d ≤ 43 / 50 := by linarith
  have hYe : 5 / 6 + r + d = 5 / 6 + (r + d) := by linarith
  have hYL : 5 / 6 + r + d - (r + d + 2 * z / 7) = 5 / 6 - 2 * z / 7 := by linarith
  have hB : Simplex (unif (fun ω : Subtype (IGood n M m) => nY ω.1) 4) := lay_law hl4
  have hQ : Simplex (prR n M m z) := prR_law z0 z1 hl2 hl3 hl4
  have cap2 : ∀ a b : Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)),
      (∑ ω : Subtype (IGood n M m), prR n M m z ω * cover a b (iC n M m ω)) ≤
        5 / 6 + r + d :=
    fun a b => prR_cap hn hn1 hl2 hl3 hl4 z0 z1 hMr hm hYe e0 p3 hz a b
  refine ⟨z, hz, p4, ?_, ?_⟩
  · intro v hv
    exact paid_dual (C := iC n M m) hQ (fun ω => ω) cap2 hv
  · intro η q hq
    have hh0 : 1 / 2 < 5 / 6 + r + d := by linarith
    have hh1 : 5 / 6 + r + d ≤ 1 := by linarith
    exact rate_certificate (C := iC n M m) (Y := 5 / 6 + r + d) (L := r + d + 2 * z / 7)
      hB hQ (fun ω => ω) hh0 hh1 p4 p5 (fun ω => prR_dom z0 z1 ω)
      (fun a => cap_one hn hl4 a) cap2
      (fun a b => i_pairs hn hnr hl2 hl3 hl4 z0 z1 hMr hm y0 y1 hYL a b) hq

/-- The number L of the source, with δ = r+1/n. -/
noncomputable def gapL (n : ℕ) (r : ℝ) : ℝ :=
  ((9 * (n : ℝ) - 4) * (r + 1 / (n : ℝ)) - 1 / 3) / (7 * (n : ℝ) - 2)

/-- The rate max(1/2, s_n-(2s_n-1)η/L) of proposition (1), where s_n = 1/(4(y_n-1/2))
    and y_n = 5/6+r+1/n. -/
noncomputable def rateI (n : ℕ) (r η : ℝ) : ℝ :=
  max (1 / 2) (1 / (4 * (5 / 6 + r + 1 / (n : ℝ) - 1 / 2)) -
    (2 * (1 / (4 * (5 / 6 + r + 1 / (n : ℝ) - 1 / 2))) - 1) * (η / gapL n r))

theorem seven_pos {n : ℝ} (h : 100 ≤ n) : 0 < 7 * n - 2 := by linarith

theorem gap_scalar {n e z L : ℝ} (hn : 100 ≤ n)
    (hz : z * (n - 2 / 7) = (n - 1) * e - 1 / 6)
    (hL : L * (7 * n - 2) = (9 * n - 4) * e - 1 / 3) : e + 2 * z / 7 = L := by
  have h2 : (7 * n - 2) * (e + 2 * z / 7) = (7 * n - 2) * L := by linarith
  exact mul_left_cancel₀ (pos_ne (seven_pos hn)) h2

theorem recip_mul {n : ℕ} (h : 100 ≤ n) : 1 / (n : ℝ) * (n : ℝ) = 1 := by
  have h1 := hundred_cast h
  have h2 : (0 : ℝ) < (n : ℝ) := by linarith
  exact quot_mul h2

/-- For every permitted I(r,n,M) the full purchase value is attained and equals
    y_n = 5/6+r+1/n. The instance is admissible at t = 3/4 with x = 1/2 and q_J = 1/2, and
    for every real slack each refitted thinning rate is at least the rate of
    proposition (1). -/
theorem i_lower {n M m : ℕ} [Fintype (Subtype (IGood n M m))] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 100) (hn100 : 100 ≤ n) (hn4 : ∃ k : ℕ, n = 4 * k) (hM : 0 < M)
    (hm : (m : ℝ) = (5 / 6 + r + 1 / (n : ℝ)) * (M : ℝ))
    {F : Finset (Subtype (IGood n M m) → Bool)} (hF : Represents F) :
    IsGreatest (PaidSet F (iC n M m)) (5 / 6 + r + 1 / (n : ℝ)) ∧
      Admissible F (iC n M m) (3 / 4) (1 / 2) (5 / 6 + r + 1 / (n : ℝ)) ∧
      ∀ η q : ℝ, q ∈ ThinnedSet F (iC n M m) (3 / 4) (5 / 6 + r + 1 / (n : ℝ)) η →
        rateI n r η ≤ q := by
  have hnr := hundred_cast hn100
  have hd := recip_mul hn100
  obtain ⟨_, _, hmem, hadm⟩ := i_instance hr0 hr1 hn100 hn4 hM hm hF
  obtain ⟨z, hz, _, hub, hlow⟩ := i_core (F := F) hr0 hr1 hn100 hn4 hM hd hm
  have hy : IsGreatest (PaidSet F (iC n M m)) (5 / 6 + r + 1 / (n : ℝ)) :=
    ⟨hmem, fun v hv => hub v hv⟩
  have hA := hadm _ hy
  have h1 : gapL n r * (7 * (n : ℝ) - 2) =
      (9 * (n : ℝ) - 4) * (r + 1 / (n : ℝ)) - 1 / 3 := by
    unfold gapL
    exact quot_mul (seven_pos hnr)
  have hL : r + 1 / (n : ℝ) + 2 * z / 7 = gapL n r := gap_scalar hnr hz h1
  rw [hL] at hlow
  refine ⟨hy, hA, ?_⟩
  intro η q hq
  unfold rateI
  exact max_le (thinned_ge_half hA hq) (hlow η q hq)

/-! Exact value at zero slack, and the common supremum at zero slack. -/

/-- Proportional thinning of a full optimum is available at every nonnegative slack. -/
theorem thin_mem {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    {F : Finset (Ω → Bool)} {C : Ω → Finset A} {t x y η s : ℝ}
    (adm : Admissible F C t x y) (hη : 0 ≤ η) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hs : s * (y - x) = t - x) : s ∈ ThinnedSet F C t y η := by
  obtain ⟨N, _, h⟩ := exists_reuse adm
  have k := h 0 s η (le_refl 0) (by linarith) (by linarith) h0 h1 hs
  have e : (0 : ℝ) * (5 - 2 * t) + (1 - 2 * (0 * (5 - 2 * t))) * s = s := by linarith
  rw [e] at k
  exact k

theorem yn_ge {n : ℕ} {r : ℝ} (hr0 : 0 < r) : 5 / 6 ≤ 5 / 6 + r + 1 / (n : ℝ) := by
  have k : ∀ d : ℝ, 0 ≤ d → 5 / 6 ≤ 5 / 6 + r + d := by
    intro d hd
    linarith
  exact k _ (div_nonneg zero_le_one (Nat.cast_nonneg n))

theorem shift_pos {Y : ℝ} (hY : 5 / 6 ≤ Y) : 0 < 4 * (Y - 1 / 2) := by linarith

theorem zero_scalar {Y s : ℝ} (hY : 5 / 6 ≤ Y) (hs : s * (4 * (Y - 1 / 2)) = 1) :
    0 ≤ s ∧ s ≤ 1 ∧ s * (Y - 1 / 2) = 3 / 4 - 1 / 2 := by
  have hp := shift_pos hY
  have k0 : 0 ≤ 4 * (Y - 1 / 2) * s := by linarith
  have k1 : 0 ≤ 4 * (Y - 1 / 2) * (1 - s) := by linarith
  have h0 := pos_mul_cancel hp k0
  have h1 := pos_mul_cancel hp k1
  exact ⟨h0, by linarith, by linarith⟩

theorem zero_rate {Y : ℝ} (hY : 5 / 6 ≤ Y) :
    0 ≤ 1 / (4 * (Y - 1 / 2)) ∧ 1 / (4 * (Y - 1 / 2)) ≤ 1 ∧
      1 / (4 * (Y - 1 / 2)) * (Y - 1 / 2) = 3 / 4 - 1 / 2 :=
  zero_scalar hY (quot_mul (shift_pos hY))

/-- Exact zero-slack rate q_R(I(r,n,M),0) = s_n = 1/(4(y_n-1/2)), attained. -/
theorem i_zero {n M m : ℕ} [Fintype (Subtype (IGood n M m))] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 100) (hn100 : 100 ≤ n) (hn4 : ∃ k : ℕ, n = 4 * k) (hM : 0 < M)
    (hm : (m : ℝ) = (5 / 6 + r + 1 / (n : ℝ)) * (M : ℝ))
    {F : Finset (Subtype (IGood n M m) → Bool)} (hF : Represents F) :
    IsLeast (ThinnedSet F (iC n M m) (3 / 4) (5 / 6 + r + 1 / (n : ℝ)) 0)
      (1 / (4 * (5 / 6 + r + 1 / (n : ℝ) - 1 / 2))) := by
  obtain ⟨_, hA, hlow⟩ := i_lower hr0 hr1 hn100 hn4 hM hm hF
  have hY : 5 / 6 ≤ 5 / 6 + r + 1 / (n : ℝ) := yn_ge hr0
  obtain ⟨h0, h1, hs⟩ := zero_rate hY
  refine ⟨thin_mem hA (le_refl 0) h0 h1 hs, ?_⟩
  intro q hq
  have h := hlow 0 q hq
  unfold rateI at h
  have h2 := le_trans (le_max_right _ _) h
  rw [zero_div, mul_zero, sub_zero] at h2
  exact h2

/-- Attained refitted rates at slack η of all finite admissible problems whose target
    lies in T. -/
def RateValues (T : Set ℝ) (η : ℝ) : Set ℝ :=
  setOf (fun q : ℝ => ∃ (Ω A : Type) (_ : Fintype Ω) (_ : Fintype A)
    (F : Finset (Ω → Bool)) (C : Ω → Finset A) (t x y : ℝ),
    t ∈ T ∧ Admissible F C t x y ∧ IsLeast (ThinnedSet F C t y η) q)

/-- Attained refitted rates at slack η of the permitted instances I(r,n,M). Integrality of
    m = y_n M makes r rational. -/
def FamilyValues (η : ℝ) : Set ℝ :=
  setOf (fun q : ℝ => ∃ (n M m : ℕ) (r : ℝ) (F : Finset (Subtype (IGood n M m) → Bool)),
    0 < r ∧ r ≤ 1 / 100 ∧ 100 ≤ n ∧ (∃ k : ℕ, n = 4 * k) ∧ 0 < M ∧
      (m : ℝ) = (5 / 6 + r + 1 / (n : ℝ)) * (M : ℝ) ∧ Represents F ∧
      IsLeast (ThinnedSet F (iC n M m) (3 / 4) (5 / 6 + r + 1 / (n : ℝ)) η) q)

theorem rate_lt {T : Set ℝ} {η q : ℝ} (hη : 0 ≤ η) (h : q ∈ RateValues T η) :
    q < 3 / 4 := by
  obtain ⟨Ω, A, i1, i2, F, C, t, x, y, _, hA, hq⟩ := h
  have i3 : DecidableEq A := fun a b => Classical.propDecidable (a = b)
  exact (thinned_rate_bounds hA hη hq).2

/-- The family lies in every domain that contains the target 3/4. -/
theorem family_sub {T : Set ℝ} (hT : (3 / 4 : ℝ) ∈ T) {η q : ℝ} (h : q ∈ FamilyValues η) :
    q ∈ RateValues T η := by
  obtain ⟨n, M, m, r, F, hr0, hr1, hn, hn4, hM, hm, hF, hq⟩ := h
  have hf : Finite (Subtype (IGood n M m)) := i_finite n M m
  have i1 : Fintype (Subtype (IGood n M m)) := Fintype.ofFinite (Subtype (IGood n M m))
  have hA := (i_lower hr0 hr1 hn hn4 hM hm hF).2.1
  exact ⟨Subtype (IGood n M m), Sum (Fin n) (Sum (Prod (Fin 4) Bool) (Prod (Fin M) Bool)),
    i1, inferInstance, F, iC n M m, 3 / 4, 1 / 2, 5 / 6 + r + 1 / (n : ℝ), hT, hA, hq⟩

theorem family_mem {n M m : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hn100 : 100 ≤ n) (hn4 : ∃ k : ℕ, n = 4 * k) (hM : 0 < M) (hmM : m ≤ M)
    (hm : (m : ℝ) = (5 / 6 + r + 1 / (n : ℝ)) * (M : ℝ)) :
    1 / (4 * (5 / 6 + r + 1 / (n : ℝ) - 1 / 2)) ∈ FamilyValues 0 := by
  have hl : ∃ s, IGood n M m s ∧ nY s = 4 := by
    obtain ⟨k, hk⟩ := hn4
    exact layer_exists hk hmM (by omega) (by omega)
  obtain ⟨z, hz, _⟩ := hl
  have w : Subtype (IGood n M m) := ⟨z, hz⟩
  have hf : Finite (Subtype (IGood n M m)) := i_finite n M m
  have i1 : Fintype (Subtype (IGood n M m)) := Fintype.ofFinite (Subtype (IGood n M m))
  obtain ⟨F, hF⟩ := represents_exists w
  exact ⟨n, M, m, r, F, hr0, hr1, hn100, hn4, hM, hm, hF,
    i_zero hr0 hr1 hn100 hn4 hM hm hF⟩

theorem large_nat {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, 0 < K ∧ 1 < (K : ℝ) * ε := by
  obtain ⟨p, hp⟩ := scale_exists hε 1
  obtain ⟨N, hN⟩ := exists_nat_gt p
  have h0 : 0 < (N : ℝ) - p := by linarith
  have h1 : 0 < ((N : ℝ) - p) * ε := mul_pos h0 hε
  have h3 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by simp
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  rw [h3]
  linarith

theorem recip_bounds {N d : ℝ} (hN : 100 ≤ N) (hd : d * N = 1) : 0 < d ∧ d ≤ 1 / 100 := by
  have hp : 0 < N := by linarith
  have k : 0 ≤ N * d := by linarith
  have h0 : 0 ≤ d := pos_mul_cancel hp k
  have h1 : 0 ≤ (N - 100) * d := mul_nonneg (by linarith) h0
  have h2 : d ≤ 1 / 100 := by linarith
  by_cases h : 0 < d
  · exact And.intro h h2
  · have h5 : d ≤ 0 := not_lt.mp h
    have h6 : 0 ≤ N * (0 - d) := mul_nonneg (le_of_lt hp) (by linarith)
    exact absurd h6 (by linarith)

theorem size_scalar {K N d a c : ℝ} (h1 : a = 125 * K + 3) (h2 : N = 100 * K)
    (h3 : c = 150 * K) (hd : d * N = 1) : a = (5 / 6 + d + d) * c := by
  rw [h2] at hd
  rw [h1, h3]
  linarith

theorem family_scalar {K N d s ε : ℝ} (hd0 : 0 ≤ d) (hK : 0 < K) (hN : N = 100 * K)
    (hd : d * N = 1) (hε : 1 < K * ε) (hs : s * (4 * (5 / 6 + d + d - 1 / 2)) = 1)
    (hs1 : s ≤ 1) : 3 / 4 - ε < s := by
  rw [hN] at hd
  have h1 : 0 ≤ d * (1 - s) := mul_nonneg hd0 (by linarith)
  have h2 : 3 / 4 - 6 * d ≤ s := by linarith
  by_cases h : 6 * d < ε
  · linarith
  · have h5 : ε ≤ 6 * d := not_lt.mp h
    have h4 : 0 ≤ K * (6 * d - ε) := mul_nonneg (le_of_lt hK) (by linarith)
    linarith

/-- The instances with n = 100K, r = 1/n and M = 150K have zero-slack rates tending
    to 3/4. -/
theorem family_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ, q ∈ FamilyValues 0 ∧ 3 / 4 - ε < q := by
  obtain ⟨K, hK0, hK⟩ := large_nat hε
  have hn : 100 ≤ 100 * K := by omega
  have hnr : (100 : ℝ) ≤ ((100 * K : ℕ) : ℝ) := hundred_cast hn
  have c1 : ((125 * K + 3 : ℕ) : ℝ) = 125 * (K : ℝ) + 3 := by simp
  have c2 : ((100 * K : ℕ) : ℝ) = 100 * (K : ℝ) := by simp
  have c3 : ((150 * K : ℕ) : ℝ) = 150 * (K : ℝ) := by simp
  have hd : 1 / ((100 * K : ℕ) : ℝ) * ((100 * K : ℕ) : ℝ) = 1 := recip_mul hn
  obtain ⟨b1, b2⟩ := recip_bounds hnr hd
  have hm : ((125 * K + 3 : ℕ) : ℝ) =
      (5 / 6 + 1 / ((100 * K : ℕ) : ℝ) + 1 / ((100 * K : ℕ) : ℝ)) * ((150 * K : ℕ) : ℝ) :=
    size_scalar c1 c2 c3 hd
  have hY : 5 / 6 ≤ 5 / 6 + 1 / ((100 * K : ℕ) : ℝ) + 1 / ((100 * K : ℕ) : ℝ) :=
    yn_ge (n := 100 * K) b1
  have h4 : ∃ k : ℕ, 100 * K = 4 * k := ⟨25 * K, by omega⟩
  have hM : 0 < 150 * K := by omega
  have hmM : 125 * K + 3 ≤ 150 * K := by omega
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK0
  refine ⟨1 / (4 * (5 / 6 + 1 / ((100 * K : ℕ) : ℝ) + 1 / ((100 * K : ℕ) : ℝ) - 1 / 2)),
    ?_, ?_⟩
  · exact family_mem (n := 100 * K) (M := 150 * K) (m := 125 * K + 3) b1 b2 hn h4 hM hmM hm
  · exact family_scalar (le_of_lt b1) hKr c2 hd hK (quot_mul (shift_pos hY))
      (zero_rate hY).2.1

/-- A strict bound that is approached is an unattained supremum. -/
theorem lub_unattained {S : Set ℝ} (h1 : ∀ q : ℝ, q ∈ S → q < 3 / 4)
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ q : ℝ, q ∈ S ∧ 3 / 4 - ε < q) :
    IsLUB S (3 / 4) ∧ Not ((3 / 4 : ℝ) ∈ S) := by
  refine ⟨⟨fun q hq => le_of_lt (h1 q hq), ?_⟩, fun h => absurd (h1 _ h) (lt_irrefl _)⟩
  intro b hb
  by_cases h : b < 3 / 4
  · obtain ⟨q, hq, hlt⟩ := h2 (3 / 4 - b) (by linarith)
    have h3 : q ≤ b := hb hq
    linarith
  · exact not_lt.mp h

/-- Proposition (2) at zero slack. The suprema over all finite admissible instances, over
    those with target 3/4 and over the family I(r,n,M) all equal 3/4 = T(0), and none is
    attained. -/
theorem zero_slack :
    (IsLUB (RateValues Set.univ 0) (3 / 4) ∧
        Not ((3 / 4 : ℝ) ∈ RateValues Set.univ 0)) ∧
      (IsLUB (RateValues (setOf (fun t : ℝ => t = 3 / 4)) 0) (3 / 4) ∧
        Not ((3 / 4 : ℝ) ∈ RateValues (setOf (fun t : ℝ => t = 3 / 4)) 0)) ∧
      (IsLUB (FamilyValues 0) (3 / 4) ∧ Not ((3 / 4 : ℝ) ∈ FamilyValues 0)) := by
  have h : ∀ T : Set ℝ, (3 / 4 : ℝ) ∈ T →
      IsLUB (RateValues T 0) (3 / 4) ∧ Not ((3 / 4 : ℝ) ∈ RateValues T 0) := by
    intro T hT
    refine lub_unattained (fun q hq => rate_lt (le_refl 0) hq) ?_
    intro ε hε
    obtain ⟨q, hq, hlt⟩ := family_zero hε
    exact ⟨q, family_sub hT hq, hlt⟩
  have h0 : (3 / 4 : ℝ) = 3 / 4 := rfl
  have h3 : (3 / 4 : ℝ) ∈ setOf (fun t : ℝ => t = 3 / 4) := h0
  have h4 : IsLUB (FamilyValues 0) (3 / 4) ∧ Not ((3 / 4 : ℝ) ∈ FamilyValues 0) :=
    lub_unattained
      (fun q hq => rate_lt (T := Set.univ) (le_refl 0) (family_sub (Set.mem_univ _) hq))
      (fun ε hε => family_zero hε)
  exact ⟨h Set.univ (Set.mem_univ _), h _ h3, h4⟩

end BinaryAdvice
