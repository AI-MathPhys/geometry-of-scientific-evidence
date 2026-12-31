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

/- Price of separate design with K unique labels and noiseless k-answer questions.
   A free rule is a randomized guess at each observation. A paid rule is a randomized
   list of at most k labels at each observation. No indexed prior theorem is used. -/
namespace LabelCountPrice

/-- Success in state h when r m h is the conditional probability of covering h at m. -/
noncomputable def value {H M : Type} [Fintype M] (P : H → M → ℝ) (r : M → H → ℝ)
    (h : H) : ℝ :=
  ∑ m : M, P h m * r m h

def IsLaw {H M : Type} [Fintype M] (P : H → M → ℝ) : Prop :=
  (∀ h m, 0 ≤ P h m) ∧ ∀ h, ∑ m : M, P h m = 1

def IsFree {H M : Type} [Fintype H] (a : M → H → ℝ) : Prop :=
  (∀ m h, 0 ≤ a m h) ∧ ∀ m, ∑ h : H, a m h = 1

def IsPaid {H M : Type} [Fintype H] (k : ℕ) (b : M → Finset H → ℝ) : Prop :=
  (∀ (m : M) (S : Finset H), 0 ≤ b m S) ∧ (∀ m : M, ∑ S : Finset H, b m S = 1) ∧
    ∀ (m : M) (S : Finset H), k < S.card → b m S = 0

/-- Probability that the random list drawn at m contains h. -/
noncomputable def incl {H M : Type} [Fintype H] [DecidableEq H] (b : M → Finset H → ℝ)
    (m : M) (h : H) : ℝ :=
  ∑ S : Finset H, (if h ∈ S then b m S else 0)

/-- Purchase rate q reaches target t in every state for some pair of rules. -/
def Joint {H M : Type} [Fintype H] [DecidableEq H] [Fintype M] (P : H → M → ℝ)
    (k : ℕ) (t q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ ∃ (a : M → H → ℝ) (b : M → Finset H → ℝ), IsFree a ∧ IsPaid k b ∧
    ∀ h, t ≤ (1 - q) * value P a h + q * value P (incl b) h

/-- Minimax optimality: no rule has a larger worst-state guarantee. -/
def FreeOpt {H M : Type} [Fintype H] [Fintype M] (P : H → M → ℝ) (a : M → H → ℝ) : Prop :=
  IsFree a ∧ ∀ a' : M → H → ℝ, IsFree a' → ∀ v : ℝ,
    (∀ h, v ≤ value P a' h) → ∀ h, v ≤ value P a h

def PaidOpt {H M : Type} [Fintype H] [DecidableEq H] [Fintype M] (P : H → M → ℝ)
    (k : ℕ) (b : M → Finset H → ℝ) : Prop :=
  IsPaid k b ∧ ∀ b' : M → Finset H → ℝ, IsPaid k b' → ∀ v : ℝ,
    (∀ h, v ≤ value P (incl b') h) → ∀ h, v ≤ value P (incl b) h

/-- Both branches must be minimax. The existential quantifier breaks ties favorably. -/
def Separate {H M : Type} [Fintype H] [DecidableEq H] [Fintype M] (P : H → M → ℝ)
    (k : ℕ) (t q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ ∃ (a : M → H → ℝ) (b : M → Finset H → ℝ), FreeOpt P a ∧ PaidOpt P k b ∧
    ∀ h, t ≤ (1 - q) * value P a h + q * value P (incl b) h

/-- q is the least rate with property p. This is the usual least-element predicate
    written out for a property of real rates. -/
def IsMinRate (p : ℝ → Prop) (q : ℝ) : Prop :=
  p q ∧ ∀ r : ℝ, p r → q ≤ r

/-! Questions and lists -/

theorem question_to_list {H : Type} [Fintype H] [DecidableEq H] (k : ℕ)
    (ask : H → Fin k) (decode : Fin k → H) :
    (Finset.univ.filter (fun h : H => decode (ask h) = h)).card ≤ k := by
  have h1 : (Finset.univ.filter (fun h : H => decode (ask h) = h)).card ≤
      (Finset.univ.image decode).card := by
    apply Finset.card_le_card
    intro h hh
    exact Finset.mem_image.mpr ⟨ask h, Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
  have h2 : (Finset.univ.image decode).card ≤ (Finset.univ : Finset (Fin k)).card :=
    Finset.card_image_le
  have h3 : (Finset.univ : Finset (Fin k)).card = k := by simp
  omega

theorem list_to_question {H : Type} [DecidableEq H] (k : ℕ) (S : Finset H)
    (hS : S.card ≤ k) (g : H) (hg : g ∈ S) :
    ∃ (ask : H → Fin k) (decode : Fin k → H), ∀ h : H, h ∈ S → decode (ask h) = h := by
  have hne : Nonempty (Subtype (fun x : H => x ∈ S)) := ⟨⟨g, hg⟩⟩
  obtain ⟨f⟩ : Nonempty (Function.Embedding (Subtype (fun x : H => x ∈ S)) (Fin k)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS)
  have hex : ∀ h : H, ∃ i : Fin k, h ∈ S → (Function.invFun f i).1 = h := by
    intro h
    by_cases hh : h ∈ S
    · have e := Function.leftInverse_invFun f.injective ⟨h, hh⟩
      exact ⟨f ⟨h, hh⟩, fun _ => congrArg Subtype.val e⟩
    · exact ⟨f ⟨g, hg⟩, fun e => absurd e hh⟩
  obtain ⟨ask, hask⟩ := Classical.skolem.mp hex
  exact ⟨ask, fun i => (Function.invFun f i).1, hask⟩

/-! Elementary real arithmetic -/

theorem cancel_le {d a b : ℝ} (hd : 0 < d) (h : d * a ≤ d * b) : a ≤ b := by
  refine not_lt.mp ?_
  intro hlt
  have hp := mul_pos hd (sub_pos.mpr hlt)
  linarith

theorem cancel_lt {d a b : ℝ} (hd : 0 < d) (h : d * a < d * b) : a < b := by
  refine not_le.mp ?_
  intro hle
  have hp := mul_nonneg hd.le (sub_nonneg.mpr hle)
  linarith

theorem scale_eq (c : ℝ) {a b : ℝ} (h : a = b) : c * a = c * b := by
  rw [h]

theorem mul_recip {b : ℝ} (hb : b ≠ 0) : b * (1 / b) = 1 := by
  rw [one_div, mul_inv_cancel₀ hb]

theorem ite_zero_nonneg (p : Prop) [Decidable p] {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (if p then a else 0) := by
  by_cases hp : p
  · rw [if_pos hp]
    exact ha
  · exact le_of_eq (if_neg hp).symm

theorem ite_zero_le (p : Prop) [Decidable p] {a : ℝ} (ha : 0 ≤ a) :
    (if p then a else 0) ≤ a := by
  by_cases hp : p
  · exact le_of_eq (if_pos hp)
  · exact le_of_eq_of_le (if_neg hp) ha

theorem cast_le_real {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  Nat.cast_le.mpr h

theorem two_le_real {k : ℕ} (h : 2 ≤ k) : (2 : ℝ) ≤ (k : ℝ) := by
  have e1 : ((2 : ℕ) : ℝ) = 2 := by simp
  have e2 : ((2 : ℕ) : ℝ) ≤ (k : ℝ) := cast_le_real h
  rw [e1] at e2
  exact e2

theorem pos_real {k : ℕ} (h : 0 < k) : (0 : ℝ) < (k : ℝ) :=
  Nat.cast_pos.mpr h

theorem exists_quot (a b : ℝ) (hb : b ≠ 0) : ∃ x : ℝ, b * x = a :=
  ⟨1 / b * a, by rw [← mul_assoc, mul_recip hb, one_mul]⟩

theorem const_sum_le (n : ℕ) (v : ℝ) (f : Fin n → ℝ) (h : ∀ i, v ≤ f i) :
    (n : ℝ) * v ≤ ∑ i : Fin n, f i := by
  have e : ∑ _i : Fin n, v = (n : ℝ) * v := by simp
  rw [← e]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem sum_le_const (n : ℕ) (v : ℝ) (f : Fin n → ℝ) (h : ∀ i, f i ≤ v) :
    ∑ i : Fin n, f i ≤ (n : ℝ) * v := by
  have e : ∑ _i : Fin n, v = (n : ℝ) * v := by simp
  rw [← e]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem list_arith (c i e n r d : ℝ) (h1 : i * c = 1) (h2 : e * (n + 1) = c * d)
    (h3 : n + 1 = r + d) : (n + 1) * (i * (c - e)) = r := by
  linarith only [scale_eq i h2, scale_eq (i * c) h3, scale_eq r h1]

/-! A uniform k-list through a designated label -/

theorem count_subsets {H : Type} [Fintype H] [DecidableEq H] (k : ℕ) (A : Finset H) :
    ∑ S : Finset H, (if S ∈ Finset.powersetCard k A then (1 : ℝ) else 0) =
      ((A.card.choose k : ℕ) : ℝ) := by
  have e : Finset.univ.filter (fun S : Finset H => S ∈ Finset.powersetCard k A) =
      Finset.powersetCard k A := by
    apply Finset.ext
    intro S
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩⟩
  have h : Finset.sum (Finset.univ.filter (fun S : Finset H => S ∈ Finset.powersetCard k A))
      (fun _ => (1 : ℝ)) =
      ∑ S : Finset H, (if S ∈ Finset.powersetCard k A then (1 : ℝ) else 0) :=
    Finset.sum_filter _ _
  rw [e, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one] at h
  exact h.symm

theorem random_list {H : Type} [Fintype H] [DecidableEq H] (k : ℕ) (hk : 2 ≤ k)
    (hK : k ≤ Fintype.card H) (g : H) :
    ∃ u : Finset H → ℝ, (∀ S : Finset H, 0 ≤ u S) ∧ (∑ S : Finset H, u S = 1) ∧
      (∀ S : Finset H, k < S.card → u S = 0) ∧
      ∀ h : H, ((Fintype.card H : ℝ) - 1) * ∑ S : Finset H, (if h ∈ S then u S else 0) =
        if h = g then (Fintype.card H : ℝ) - 1 else (k : ℝ) - 1 := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card H = n + 2 := ⟨Fintype.card H - 2, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, n + 1 = r + d := ⟨n + 1 - r, by omega⟩
  have p1 : ((Nat.choose (n + 2) (r + 1) : ℕ) : ℝ) =
      ((Nat.choose (n + 1) r : ℕ) : ℝ) + ((Nat.choose (n + 1) (r + 1) : ℕ) : ℝ) := by
    have h : Nat.choose (n + 2) (r + 1) = Nat.choose (n + 1) r + Nat.choose (n + 1) (r + 1) :=
      Nat.choose_succ_succ (n + 1) r
    rw [h, Nat.cast_add]
  have p2 : ((Nat.choose (n + 1) (r + 1) : ℕ) : ℝ) =
      ((Nat.choose n r : ℕ) : ℝ) + ((Nat.choose n (r + 1) : ℕ) : ℝ) := by
    have h : Nat.choose (n + 1) (r + 1) = Nat.choose n r + Nat.choose n (r + 1) :=
      Nat.choose_succ_succ n r
    rw [h, Nat.cast_add]
  have p3 : ((Nat.choose n r : ℕ) : ℝ) * ((n : ℝ) + 1) =
      ((Nat.choose (n + 1) r : ℕ) : ℝ) * (d : ℝ) := by
    have h : Nat.choose n r * (n + 1) = Nat.choose (n + 1) r * (n + 1 - r) :=
      Nat.choose_mul_succ_eq n r
    have hd' : n + 1 - r = d := by omega
    rw [hd'] at h
    have h' : ((Nat.choose n r * (n + 1) : ℕ) : ℝ) =
        ((Nat.choose (n + 1) r * d : ℕ) : ℝ) := by rw [h]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h'
    exact h'
  have hdR : (n : ℝ) + 1 = (r : ℝ) + (d : ℝ) := by
    have h : ((n + 1 : ℕ) : ℝ) = ((r + d : ℕ) : ℝ) := by rw [hd]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hcpos : (0 : ℝ) < ((Nat.choose (n + 1) r : ℕ) : ℝ) := by
    have hrn : r ≤ n + 1 := by omega
    exact pos_real (Nat.choose_pos hrn)
  obtain ⟨i, hi0, hic⟩ : ∃ i : ℝ, 0 ≤ i ∧ i * ((Nat.choose (n + 1) r : ℕ) : ℝ) = 1 :=
    ⟨1 / ((Nat.choose (n + 1) r : ℕ) : ℝ), (one_div_pos.mpr hcpos).le,
      by rw [mul_comm, mul_recip hcpos.ne']⟩
  obtain ⟨u, hu⟩ : ∃ u : Finset H → ℝ, ∀ S : Finset H,
      u S = if g ∈ S ∧ S.card = r + 1 then i else 0 :=
    ⟨fun S => if g ∈ S ∧ S.card = r + 1 then i else 0, fun _ => rfl⟩
  have c0 : (Finset.univ : Finset H).card = n + 2 := by
    rw [Finset.card_univ]
    exact hn
  have c1 : ∀ x : H, ((Finset.univ : Finset H).erase x).card = n + 1 := by
    intro x
    have e := Finset.card_erase_of_mem (Finset.mem_univ x)
    rw [c0] at e
    omega
  have hw : ∑ S : Finset H, (if g ∈ S ∧ S.card = r + 1 then (1 : ℝ) else 0) =
      ((Nat.choose (n + 1) r : ℕ) : ℝ) := by
    have s1 : ∑ S : Finset H, (if g ∈ S ∧ S.card = r + 1 then (1 : ℝ) else 0) =
        ∑ S : Finset H,
            ((if S ∈ Finset.powersetCard (r + 1) (Finset.univ : Finset H) then (1 : ℝ) else 0) -
             (if S ∈ Finset.powersetCard (r + 1) ((Finset.univ : Finset H).erase g)
               then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro S _
          by_cases hg : g ∈ S <;> by_cases hc : S.card = r + 1 <;>
            norm_num [hg, hc, Finset.mem_powersetCard, Finset.subset_erase]
    rw [s1, Finset.sum_sub_distrib, count_subsets, count_subsets, c0, c1 g]
    linarith [p1]
  have hsum : ∑ S : Finset H, u S = 1 := by
    have s1 : ∑ S : Finset H, u S =
        ∑ S : Finset H, i * (if g ∈ S ∧ S.card = r + 1 then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [hu]
          rw [mul_ite, mul_one, mul_zero]
    rw [s1, ← Finset.mul_sum, hw]
    exact hic
  refine ⟨u, ?_, hsum, ?_, ?_⟩
  · intro S
    rw [hu]
    exact ite_zero_nonneg _ hi0
  · intro S hS
    rw [hu, if_neg]
    intro h1
    have h2 := h1.2
    omega
  · intro h
    by_cases hh : h = g
    · rw [if_pos hh, hh]
      have e : ∑ S : Finset H, (if g ∈ S then u S else 0) = 1 := by
        rw [← hsum]
        apply Finset.sum_congr rfl
        intro S _
        rw [hu]
        by_cases h1 : g ∈ S <;> by_cases h2 : S.card = r + 1 <;> simp [h1, h2]
      rw [e, mul_one]
    · rw [if_neg hh]
      have c2 : (((Finset.univ : Finset H).erase h).erase g).card = n := by
        have hm : g ∈ (Finset.univ : Finset H).erase h :=
          Finset.mem_erase.mpr ⟨fun e => hh e.symm, Finset.mem_univ g⟩
        have e := Finset.card_erase_of_mem hm
        rw [c1 h] at e
        omega
      have hv : ∑ S : Finset H, (if h ∈ S ∧ g ∈ S ∧ S.card = r + 1 then (1 : ℝ) else 0) =
          ((Nat.choose (n + 1) r : ℕ) : ℝ) - ((Nat.choose n r : ℕ) : ℝ) := by
        have s1 : ∑ S : Finset H, (if h ∈ S ∧ g ∈ S ∧ S.card = r + 1 then (1 : ℝ) else 0) =
            ∑ S : Finset H,
              ((if S ∈ Finset.powersetCard (r + 1) (Finset.univ : Finset H) then (1 : ℝ) else 0) -
               (if S ∈ Finset.powersetCard (r + 1) ((Finset.univ : Finset H).erase g)
                 then (1 : ℝ) else 0) -
               (if S ∈ Finset.powersetCard (r + 1) ((Finset.univ : Finset H).erase h)
                 then (1 : ℝ) else 0) +
               (if S ∈ Finset.powersetCard (r + 1) (((Finset.univ : Finset H).erase h).erase g)
                 then (1 : ℝ) else 0)) := by
              apply Finset.sum_congr rfl
              intro S _
              by_cases hg : g ∈ S <;> by_cases h1 : h ∈ S <;>
                by_cases hc : S.card = r + 1 <;>
                norm_num [hg, h1, hc, Finset.mem_powersetCard, Finset.subset_erase]
        rw [s1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          count_subsets, count_subsets, count_subsets, count_subsets,
          c0, c1 g, c1 h, c2]
        linarith [p1, p2]
      have e : ∑ S : Finset H, (if h ∈ S then u S else 0) =
          i * (((Nat.choose (n + 1) r : ℕ) : ℝ) - ((Nat.choose n r : ℕ) : ℝ)) := by
        rw [← hv, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [hu]
        by_cases h1 : h ∈ S <;> by_cases h2 : g ∈ S <;>
          by_cases h3 : S.card = r + 1 <;> simp [h1, h2, h3]
      have hnR : (Fintype.card H : ℝ) - 1 = (n : ℝ) + 1 := by
        have h2 : (Fintype.card H : ℝ) = (n : ℝ) + 2 := by simp [hn]
        linarith only [h2]
      have hrR : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by
        have h2 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := Nat.cast_succ r
        linarith only [h2]
      rw [e, hnR, hrR]
      exact list_arith _ i _ _ _ _ hic p3 hdR

/-! Basic facts about paid rules -/

theorem incl_nonneg {H M : Type} [Fintype H] [DecidableEq H] (k : ℕ)
    (b : M → Finset H → ℝ) (hb : IsPaid k b) (m : M) (h : H) : 0 ≤ incl b m h := by
  unfold incl
  apply Finset.sum_nonneg
  intro S _
  exact ite_zero_nonneg _ (hb.1 m S)

theorem incl_le_one {H M : Type} [Fintype H] [DecidableEq H] (k : ℕ)
    (b : M → Finset H → ℝ) (hb : IsPaid k b) (m : M) (h : H) : incl b m h ≤ 1 := by
  unfold incl
  have s1 : ∑ S : Finset H, (if h ∈ S then b m S else 0) ≤ ∑ S : Finset H, b m S := by
        apply Finset.sum_le_sum
        intro S _
        exact ite_zero_le _ (hb.1 m S)
  exact le_trans s1 (le_of_eq (hb.2.1 m))

theorem budget {H M : Type} [Fintype H] [DecidableEq H] (k : ℕ)
    (b : M → Finset H → ℝ) (hb : IsPaid k b) (m : M) : ∑ h : H, incl b m h ≤ (k : ℝ) := by
  unfold incl
  have s1 : ∑ h : H, ∑ S : Finset H, (if h ∈ S then b m S else 0) =
      ∑ S : Finset H, ∑ h : H, (if h ∈ S then b m S else 0) := Finset.sum_comm
  have s2 : ∑ S : Finset H, ∑ h : H, (if h ∈ S then b m S else 0) ≤
      ∑ S : Finset H, (k : ℝ) * b m S := by
        apply Finset.sum_le_sum
        intro S _
        have e : ∑ h : H, (if h ∈ S then b m S else 0) = (S.card : ℝ) * b m S := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        rw [e]
        by_cases hS : k < S.card
        · exact le_of_eq (by rw [hb.2.2 m S hS, mul_zero, mul_zero])
        · have hc : (S.card : ℝ) ≤ (k : ℝ) := cast_le_real (not_lt.mp hS)
          exact mul_le_mul_of_nonneg_right hc (hb.1 m S)
  have s3 : ∑ S : Finset H, (k : ℝ) * b m S = (k : ℝ) := by
    rw [← Finset.mul_sum, hb.2.1 m, mul_one]
  exact le_trans (le_of_eq s1) (le_trans s2 (le_of_eq s3))

theorem value_le_one {H M : Type} [Fintype M] (P : H → M → ℝ) (hP : IsLaw P)
    (r : M → H → ℝ) (hr : ∀ m h, r m h ≤ 1) (h : H) : value P r h ≤ 1 := by
  unfold value
  have s1 : ∑ m : M, P h m * r m h ≤ ∑ m : M, P h m := by
        apply Finset.sum_le_sum
        intro m _
        have e := mul_le_mul_of_nonneg_left (hr m h) (hP.1 h m)
        rw [mul_one] at e
        exact e
  exact le_trans s1 (le_of_eq (hP.2 h))

/-- Append k-1 uniformly random other labels to a randomized guess. -/
theorem augment {H M : Type} [Fintype H] [DecidableEq H] (k : ℕ) (hk : 2 ≤ k)
    (hK : k ≤ Fintype.card H) (a : M → H → ℝ) (ha : IsFree a) :
    ∃ c : M → Finset H → ℝ, IsPaid k c ∧ ∀ m h,
      ((Fintype.card H : ℝ) - 1) * incl c m h =
        ((Fintype.card H : ℝ) - 1) * a m h + ((k : ℝ) - 1) * (1 - a m h) := by
  have hall := random_list (H := H) k hk hK
  obtain ⟨u, hu⟩ := Classical.skolem.mp hall
  have hu0 : ∀ (g : H) (S : Finset H), 0 ≤ u g S := fun g => (hu g).1
  have hu1 : ∀ g : H, ∑ S : Finset H, u g S = 1 := fun g => (hu g).2.1
  have huk : ∀ (g : H) (S : Finset H), k < S.card → u g S = 0 := fun g => (hu g).2.2.1
  have hui : ∀ g h : H,
      ((Fintype.card H : ℝ) - 1) * ∑ S : Finset H, (if h ∈ S then u g S else 0) =
        if h = g then (Fintype.card H : ℝ) - 1 else (k : ℝ) - 1 := fun g => (hu g).2.2.2
  refine ⟨fun m S => ∑ g : H, a m g * u g S, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro m S
    exact Finset.sum_nonneg (fun g _ => mul_nonneg (ha.1 m g) (hu0 g S))
  · intro m
    have s1 : ∑ S : Finset H, ∑ g : H, a m g * u g S =
        ∑ g : H, ∑ S : Finset H, a m g * u g S := Finset.sum_comm
    have s2 : ∑ g : H, ∑ S : Finset H, a m g * u g S = ∑ g : H, a m g := by
          apply Finset.sum_congr rfl
          intro g _
          rw [← Finset.mul_sum, hu1 g, mul_one]
    exact s1.trans (s2.trans (ha.2 m))
  · intro m S hS
    exact Finset.sum_eq_zero (fun g _ => by rw [huk g S hS, mul_zero])
  · intro m h
    have e1 : incl (fun (m : M) (S : Finset H) => ∑ g : H, a m g * u g S) m h =
        ∑ g : H, a m g * ∑ S : Finset H, (if h ∈ S then u g S else 0) := by
      unfold incl
      have s1 : ∑ S : Finset H, (if h ∈ S then ∑ g : H, a m g * u g S else 0) =
          ∑ S : Finset H, ∑ g : H, a m g * (if h ∈ S then u g S else 0) := by
            apply Finset.sum_congr rfl
            intro S _
            by_cases hS : h ∈ S <;> simp [hS]
      have s2 : ∑ S : Finset H, ∑ g : H, a m g * (if h ∈ S then u g S else 0) =
          ∑ g : H, ∑ S : Finset H, a m g * (if h ∈ S then u g S else 0) :=
        Finset.sum_comm
      have s3 : ∑ g : H, ∑ S : Finset H, a m g * (if h ∈ S then u g S else 0) =
          ∑ g : H, a m g * ∑ S : Finset H, (if h ∈ S then u g S else 0) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.mul_sum]
      exact s1.trans (s2.trans s3)
    rw [e1, Finset.mul_sum]
    have s1 : ∑ g : H, ((Fintype.card H : ℝ) - 1) *
            (a m g * ∑ S : Finset H, (if h ∈ S then u g S else 0)) =
        ∑ g : H, (a m g * ((k : ℝ) - 1) +
            (if h = g then a m g * (((Fintype.card H : ℝ) - 1) - ((k : ℝ) - 1)) else 0)) := by
          apply Finset.sum_congr rfl
          intro g _
          have e := hui g h
          by_cases hh : h = g
          · rw [if_pos hh] at e ⊢
            linarith only [scale_eq (a m g) e]
          · rw [if_neg hh] at e ⊢
            linarith only [scale_eq (a m g) e]
    refine s1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ha.2 m, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ h)]
    linarith only []

theorem mix_paid {H M : Type} [Fintype H] [DecidableEq H] [Fintype M] (k : ℕ)
    (b c : M → Finset H → ℝ) (hb : IsPaid k b) (hc : IsPaid k c) (l : ℝ)
    (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    IsPaid k (fun (m : M) (S : Finset H) => (1 - l) * b m S + l * c m S) ∧
    ∀ (P : H → M → ℝ) (h : H),
      value P (incl (fun (m : M) (S : Finset H) => (1 - l) * b m S + l * c m S)) h =
        (1 - l) * value P (incl b) h + l * value P (incl c) h := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro m S
    exact add_nonneg (mul_nonneg (by linarith) (hb.1 m S)) (mul_nonneg h0 (hc.1 m S))
  · intro m
    refine (?_ : ∑ S : Finset H, ((1 - l) * b m S + l * c m S) = 1)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb.2.1 m, hc.2.1 m]
    linarith only []
  · intro m S hS
    refine (?_ : (1 - l) * b m S + l * c m S = 0)
    rw [hb.2.2 m S hS, hc.2.2 m S hS]
    linarith only []
  · intro P h
    have e : ∀ m : M,
        incl (fun (m : M) (S : Finset H) => (1 - l) * b m S + l * c m S) m h =
          (1 - l) * incl b m h + l * incl c m h := by
      intro m
      unfold incl
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro S _
      refine (?_ : (if h ∈ S then (1 - l) * b m S + l * c m S else 0) =
        (1 - l) * (if h ∈ S then b m S else 0) + l * (if h ∈ S then c m S else 0))
      by_cases hS : h ∈ S <;> simp [hS]
    unfold value
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [e m]
    linarith only []

/-! Upper bound -/

/-- A joint policy at rate j yields a paid-only policy with guarantee Y, where
    1 - Y = (1 - alpha) (1 - t) / (1 - alpha j) and alpha = (k-1)/(K-1). -/
theorem paid_value_of_joint {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (hk : 2 ≤ k) (hK : k ≤ Fintype.card H)
    (t j : ℝ) (hJ : Joint P k t j) (hj1 : j < 1) (Y : ℝ)
    (hY : ((Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j) * Y =
      (1 - j) * ((k : ℝ) - 1) + ((Fintype.card H : ℝ) - k) * t) :
    ∃ b : M → Finset H → ℝ, IsPaid k b ∧ ∀ h, Y ≤ value P (incl b) h := by
  obtain ⟨hj0, hjle, A, B, hA, hB, hAB⟩ := hJ
  have hkR : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hKR : (k : ℝ) ≤ (Fintype.card H : ℝ) := cast_le_real hK
  have h1j : 0 < 1 - j := by linarith
  have hkap : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hE : 0 < (Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j := by
    linarith [mul_pos hkap h1j]
  obtain ⟨c, hc, hcA⟩ := augment k hk hK A hA
  obtain ⟨l, hl⟩ := exists_quot (((Fintype.card H : ℝ) - k) * j)
    ((Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j) hE.ne'
  have hl0 : 0 ≤ l := cancel_le hE (by
    rw [mul_zero, hl]
    exact mul_nonneg (by linarith) hj0)
  have hn0 : (0 : ℝ) ≤ (Fintype.card H : ℝ) - 1 := by linarith
  have hl1 : l ≤ 1 := cancel_le hE (by
    rw [hl, mul_one]
    linarith [mul_nonneg hn0 h1j.le])
  refine ⟨_, (mix_paid k c B hc hB l hl0 hl1).1, ?_⟩
  intro h
  rw [(mix_paid k c B hc hB l hl0 hl1).2 P h]
  have hv : ((Fintype.card H : ℝ) - 1) * value P (incl c) h =
      ((Fintype.card H : ℝ) - 1) * value P A h + ((k : ℝ) - 1) * (1 - value P A h) := by
    have e : ∀ m : M, ((Fintype.card H : ℝ) - 1) * (P h m * incl c m h) =
        (((Fintype.card H : ℝ) - 1) - ((k : ℝ) - 1)) * (P h m * A m h) +
          ((k : ℝ) - 1) * P h m := by
      intro m
      linarith only [scale_eq (P h m) (hcA m h)]
    have e2 : ((Fintype.card H : ℝ) - 1) * value P (incl c) h =
        ∑ m : M, ((Fintype.card H : ℝ) - 1) * (P h m * incl c m h) := by
      unfold value
      rw [Finset.mul_sum]
    rw [e2, Finset.sum_congr rfl (fun m _ => e m), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hP.2 h]
    refine (?_ : (((Fintype.card H : ℝ) - 1) - ((k : ℝ) - 1)) * value P A h +
      ((k : ℝ) - 1) * 1 =
      ((Fintype.card H : ℝ) - 1) * value P A h + ((k : ℝ) - 1) * (1 - value P A h))
    linarith only []
  have key : ((Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j) *
      ((1 - l) * value P (incl c) h + l * value P (incl B) h) =
      (1 - j) * ((k : ℝ) - 1) + ((Fintype.card H : ℝ) - k) *
        ((1 - j) * value P A h + j * value P (incl B) h) := by
    linarith only [scale_eq (value P (incl B) h - value P (incl c) h) hl, scale_eq (1 - j) hv]
  have hgap : (0 : ℝ) ≤ (Fintype.card H : ℝ) - k := by linarith
  have hm := mul_le_mul_of_nonneg_left (hAB h) hgap
  apply cancel_le hE
  rw [hY, key]
  linarith

/-- The gain y - x ≥ (1 - x) (k-1)/(K-1), in cross-multiplied form. Here x is any
    guarantee of a free rule, in particular the free minimax value, and b is any
    minimax paid rule. -/
theorem paid_gain {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (hk : 2 ≤ k) (hK : k ≤ Fintype.card H)
    (a : M → H → ℝ) (b : M → Finset H → ℝ) (ha : IsFree a) (hb : PaidOpt P k b)
    (x : ℝ) (hx : ∀ h, x ≤ value P a h) (h : H) :
    ((k : ℝ) - 1) * (1 - x) ≤ ((Fintype.card H : ℝ) - 1) * (value P (incl b) h - x) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hKR : (k : ℝ) ≤ (Fintype.card H : ℝ) := cast_le_real hK
  have hN : (0 : ℝ) < (Fintype.card H : ℝ) - 1 := by linarith
  obtain ⟨c, hc, hcv⟩ := augment k hk hK a ha
  obtain ⟨Y, hY⟩ := exists_quot (((k : ℝ) - 1) + ((Fintype.card H : ℝ) - k) * x)
    ((Fintype.card H : ℝ) - 1) hN.ne'
  have hJ : Joint P k x 0 := by
    refine ⟨le_refl 0, zero_le_one, a, c, ha, hc, ?_⟩
    intro g
    have h1 := hx g
    linarith
  obtain ⟨b', hb', hbY⟩ := paid_value_of_joint P hP k hk hK x 0 hJ zero_lt_one Y
    (by linarith only [hY])
  have h1 := hb.2 b' hb' Y hbY h
  have h2 := mul_le_mul_of_nonneg_left h1 hN.le
  linarith

/-- The joint requirement j ≥ (t - x)/(1 - x), in cross-multiplied form. It holds with x
    equal to the success of a minimax free rule in any state, hence at its worst state. -/
theorem joint_lower {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (t j : ℝ) (hJ : Joint P k t j)
    (a : M → H → ℝ) (ha : FreeOpt P a) (h : H) :
    t - value P a h ≤ j * (1 - value P a h) := by
  obtain ⟨hj0, hj1, A, B, hA, hB, hAB⟩ := hJ
  obtain ⟨g, hgm, hg⟩ :=
    Finset.exists_min_image Finset.univ (value P A) ⟨h, Finset.mem_univ h⟩
  have h0 := ha.2 A hA (value P A g) (fun s => hg s (Finset.mem_univ s)) h
  have h1 := hAB g
  have h2 := value_le_one P hP (incl B) (incl_le_one k B hB) g
  have h3 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hj1)
  have h4 := mul_le_mul_of_nonneg_left h2 hj0
  linarith

/-- Every joint rate j < 1 gives an explicit feasible separate rate q. -/
theorem separate_of_joint {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (hk : 2 ≤ k) (hK : k ≤ Fintype.card H)
    (t j : ℝ) (hJ : Joint P k t j) (hj1 : j < 1)
    (a : M → H → ℝ) (b : M → Finset H → ℝ) (ha : FreeOpt P a) (hb : PaidOpt P k b) :
    ∃ q : ℝ, Separate P k t q ∧
      q * (((k : ℝ) - 1) * (1 - j) + ((Fintype.card H : ℝ) - k) * j) =
        j * ((Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hKR : (k : ℝ) ≤ (Fintype.card H : ℝ) := cast_le_real hK
  have hj0 : 0 ≤ j := hJ.1
  have h1j : 0 < 1 - j := by linarith
  have hkap : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hE : 0 < (Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j := by
    linarith [mul_pos hkap h1j]
  have hD : 0 < ((k : ℝ) - 1) * (1 - j) + ((Fintype.card H : ℝ) - k) * j :=
    add_pos_of_pos_of_nonneg (mul_pos hkap h1j) (mul_nonneg (by linarith) hj0)
  obtain ⟨Y, hY⟩ := exists_quot
    ((1 - j) * ((k : ℝ) - 1) + ((Fintype.card H : ℝ) - k) * t)
    ((Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j) hE.ne'
  obtain ⟨X, hX⟩ := exists_quot (t - j) (1 - j) h1j.ne'
  obtain ⟨q, hq⟩ := exists_quot (j * ((Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j))
    (((k : ℝ) - 1) * (1 - j) + ((Fintype.card H : ℝ) - k) * j) hD.ne'
  obtain ⟨c, hc, hcY⟩ := paid_value_of_joint P hP k hk hK t j hJ hj1 Y hY
  have hbY : ∀ h, Y ≤ value P (incl b) h := hb.2 c hc Y hcY
  have haX : ∀ h, X ≤ value P a h := by
    obtain ⟨hr0, hr1, A, B, hA, hB, hAB⟩ := hJ
    refine ha.2 A hA X ?_
    intro h
    have h1 := hAB h
    have h2 := value_le_one P hP (incl B) (incl_le_one k B hB) h
    have h3 := mul_le_mul_of_nonneg_left h2 hj0
    apply cancel_le h1j
    rw [hX]
    linarith
  have hq0 : 0 ≤ q := cancel_le hD (by
    rw [mul_zero, hq]
    exact mul_nonneg hj0 hE.le)
  have hq1 : q ≤ 1 := cancel_le hD (by
    rw [hq, mul_one]
    linarith [mul_nonneg hkap.le (sq_nonneg (1 - j))])
  refine ⟨q, ⟨hq0, hq1, a, b, ha, hb, ?_⟩, by linarith only [hq]⟩
  intro h
  have bal : (((k : ℝ) - 1) * (1 - j) + ((Fintype.card H : ℝ) - k) * j) *
      ((1 - q) * X + q * Y) =
      (((k : ℝ) - 1) * (1 - j) + ((Fintype.card H : ℝ) - k) * j) * t := by
    linarith only [scale_eq (Y - X) hq, scale_eq (((k : ℝ) - 1) * (1 - j)) hX, scale_eq j hY]
  have bal' : (1 - q) * X + q * Y = t := mul_left_cancel₀ hD.ne' bal
  have m1 := mul_le_mul_of_nonneg_left (haX h) (sub_nonneg.mpr hq1)
  have m2 := mul_le_mul_of_nonneg_left (hbY h) hq0
  linarith

/-- The label-count ceiling s/j ≤ (K-1)/(k-1), in cross-multiplied form, and the
    sharper ceiling at fixed joint rate j. -/
theorem label_count_bound {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (hk : 2 ≤ k) (hK : k ≤ Fintype.card H)
    (t j s : ℝ) (hj : IsMinRate (Joint P k t) j)
    (hs : IsMinRate (Separate P k t) s) :
    ((k : ℝ) - 1) * s ≤ ((Fintype.card H : ℝ) - 1) * j ∧
    s * (((k : ℝ) - 1) * (1 - j) + ((Fintype.card H : ℝ) - k) * j) ≤
      j * ((Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hKR : (k : ℝ) ≤ (Fintype.card H : ℝ) := cast_le_real hK
  have hkap : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hgap : (0 : ℝ) ≤ (Fintype.card H : ℝ) - k := by linarith
  have hJ : Joint P k t j := hj.1
  have hS : Separate P k t s := hs.1
  obtain ⟨hs0, hs1, a, b, ha, hb, hab⟩ := hS
  obtain hj1 | hj1 := lt_or_ge j 1
  · obtain ⟨q, hq, hqe⟩ := separate_of_joint P hP k hk hK t j hJ hj1 a b ha hb
    have hsq : s ≤ q := hs.2 q hq
    have h1j : 0 < 1 - j := by linarith
    have hD : 0 < ((k : ℝ) - 1) * (1 - j) + ((Fintype.card H : ℝ) - k) * j :=
      add_pos_of_pos_of_nonneg (mul_pos hkap h1j) (mul_nonneg hgap hJ.1)
    have e : (((k : ℝ) - 1) * (1 - j) + ((Fintype.card H : ℝ) - k) * j) *
        (((k : ℝ) - 1) * q) =
        ((k : ℝ) - 1) * (j * ((Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j)) := by
      linarith only [scale_eq ((k : ℝ) - 1) hqe]
    have e' : (((k : ℝ) - 1) * (1 - j) + ((Fintype.card H : ℝ) - k) * j) *
        (((Fintype.card H : ℝ) - 1) * j) -
        ((k : ℝ) - 1) * (j * ((Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j)) =
        j * (j * (((Fintype.card H : ℝ) - k) * ((Fintype.card H : ℝ) - k))) := by
      linarith only []
    have hn := mul_nonneg hJ.1 (mul_nonneg hJ.1 (mul_self_nonneg ((Fintype.card H : ℝ) - k)))
    have hfin : ((k : ℝ) - 1) * q ≤ ((Fintype.card H : ℝ) - 1) * j := cancel_le hD (by
      rw [e]
      linarith)
    refine ⟨?_, ?_⟩
    · exact le_trans (mul_le_mul_of_nonneg_left hsq hkap.le) hfin
    · exact le_trans (mul_le_mul_of_nonneg_right hsq hD.le) (le_of_eq hqe)
  · have hj' : j = 1 := le_antisymm hJ.2.1 hj1
    rw [hj']
    refine ⟨?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hs1 hkap.le]
    · linarith [mul_le_mul_of_nonneg_right hs1 hgap]

/-! Extremal law: k core labels all emit the null symbol. Each of L outer labels emits
    its own symbol with probability t and otherwise the null symbol. -/

noncomputable def witnessLaw (k L : ℕ) (t : ℝ) (x : Sum (Fin k) (Fin L))
    (y : Option (Fin L)) : ℝ :=
  Sum.elim (fun (_ : Fin k) => Option.elim y (1 : ℝ) (fun (_ : Fin L) => (0 : ℝ)))
    (fun (i : Fin L) => Option.elim y (1 - t) (fun (o : Fin L) => if i = o then t else 0)) x

noncomputable def witnessFree (k L : ℕ) (y : Option (Fin L))
    (x : Sum (Fin k) (Fin L)) : ℝ :=
  Option.elim y
    (Sum.elim (fun (_ : Fin k) => 1 / (k : ℝ)) (fun (_ : Fin L) => (0 : ℝ)) x)
    (fun (o : Fin L) => Sum.elim (fun (_ : Fin k) => (0 : ℝ))
      (fun (i : Fin L) => if o = i then (1 : ℝ) else 0) x)

def witnessList (k L : ℕ) (y : Option (Fin L)) : Finset (Sum (Fin k) (Fin L)) :=
  Option.elim y (Finset.univ.image (Sum.inl : Fin k → Sum (Fin k) (Fin L)))
    (fun (o : Fin L) => Singleton.singleton (Sum.inr o))

theorem value_core (k L : ℕ) (t : ℝ) (r : Option (Fin L) → Sum (Fin k) (Fin L) → ℝ)
    (c : Fin k) : value (witnessLaw k L t) r (Sum.inl c) = r none (Sum.inl c) := by
  have e0 : witnessLaw k L t (Sum.inl c) none = 1 := rfl
  have e1 : ∀ o : Fin L, witnessLaw k L t (Sum.inl c) (some o) = 0 := fun _ => rfl
  simp [value, Fintype.sum_option, e0, e1]

theorem value_outer (k L : ℕ) (t : ℝ) (r : Option (Fin L) → Sum (Fin k) (Fin L) → ℝ)
    (i : Fin L) : value (witnessLaw k L t) r (Sum.inr i) =
      (1 - t) * r none (Sum.inr i) + t * r (some i) (Sum.inr i) := by
  have e0 : witnessLaw k L t (Sum.inr i) none = 1 - t := rfl
  have e1 : ∀ o : Fin L, witnessLaw k L t (Sum.inr i) (some o) = if i = o then t else 0 :=
    fun _ => rfl
  simp [value, Fintype.sum_option, e0, e1]

theorem witnessLaw_isLaw (k L : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsLaw (witnessLaw k L t) := by
  refine ⟨?_, ?_⟩
  · intro x y
    obtain c | i := x
    · obtain u | o := y
      · exact (zero_le_one : (0 : ℝ) ≤ 1)
      · exact (le_refl 0 : (0 : ℝ) ≤ 0)
    · obtain u | o := y
      · exact (sub_nonneg.mpr h1 : (0 : ℝ) ≤ 1 - t)
      · exact (ite_zero_nonneg (i = o) h0 : (0 : ℝ) ≤ if i = o then t else 0)
  · intro x
    obtain c | i := x
    · have e0 : witnessLaw k L t (Sum.inl c) none = 1 := rfl
      have e1 : ∀ o : Fin L, witnessLaw k L t (Sum.inl c) (some o) = 0 := fun _ => rfl
      simp [Fintype.sum_option, e0, e1]
    · have e0 : witnessLaw k L t (Sum.inr i) none = 1 - t := rfl
      have e1 : ∀ o : Fin L, witnessLaw k L t (Sum.inr i) (some o) =
          if i = o then t else 0 := fun _ => rfl
      simp [Fintype.sum_option, e0, e1]

theorem witnessFree_isFree (k L : ℕ) (hk : 0 < k) : IsFree (witnessFree k L) := by
  have hk0 : (k : ℝ) ≠ 0 := (pos_real hk).ne'
  refine ⟨?_, ?_⟩
  · intro y x
    obtain u | o := y
    · obtain c | i := x
      · exact ((one_div_pos.mpr (pos_real hk)).le : (0 : ℝ) ≤ 1 / (k : ℝ))
      · exact (le_refl 0 : (0 : ℝ) ≤ 0)
    · obtain c | i := x
      · exact (le_refl 0 : (0 : ℝ) ≤ 0)
      · exact (ite_zero_nonneg (o = i) zero_le_one : (0 : ℝ) ≤ if o = i then 1 else 0)
  · intro y
    obtain u | o := y
    · rw [Fintype.sum_sum_type]
      refine (?_ : ∑ _c : Fin k, (1 / (k : ℝ)) + ∑ _i : Fin L, (0 : ℝ) = 1)
      rw [Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_recip hk0]
    · rw [Fintype.sum_sum_type]
      refine (?_ : ∑ _c : Fin k, (0 : ℝ) + ∑ i : Fin L, (if o = i then (1 : ℝ) else 0) = 1)
      rw [Finset.sum_const_zero, zero_add, Finset.sum_ite_eq, if_pos (Finset.mem_univ o)]

theorem witnessList_card (k L : ℕ) (hk : 0 < k) (m : Option (Fin L)) :
    (witnessList k L m).card ≤ k := by
  obtain u | o := m
  · refine (?_ : (Finset.univ.image (Sum.inl : Fin k → Sum (Fin k) (Fin L))).card ≤ k)
    have h2 : (Finset.univ.image (Sum.inl : Fin k → Sum (Fin k) (Fin L))).card ≤
        (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    have h3 : (Finset.univ : Finset (Fin k)).card = k := by simp
    omega
  · refine (?_ : (Singleton.singleton (Sum.inr o) : Finset (Sum (Fin k) (Fin L))).card ≤ k)
    rw [Finset.card_singleton]
    omega

theorem pure_paid {H M : Type} [Fintype H] [DecidableEq H] (k : ℕ) (l : M → Finset H)
    (hl : ∀ m, (l m).card ≤ k) :
    ∃ b : M → Finset H → ℝ, IsPaid k b ∧
      ∀ (m : M) (h : H), incl b m h = if h ∈ l m then (1 : ℝ) else 0 := by
  refine ⟨fun m S => if S = l m then (1 : ℝ) else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro m S
    refine (?_ : (0 : ℝ) ≤ if S = l m then (1 : ℝ) else 0)
    exact ite_zero_nonneg _ zero_le_one
  · intro m
    refine (?_ : ∑ S : Finset H, (if S = l m then (1 : ℝ) else 0) = 1)
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  · intro m S hS
    refine (?_ : (if S = l m then (1 : ℝ) else 0) = 0)
    rw [if_neg]
    intro e
    rw [e] at hS
    exact absurd hS (not_lt.mpr (hl m))
  · intro m h
    refine (?_ : ∑ S : Finset H, (if h ∈ S then (if S = l m then (1 : ℝ) else 0) else 0) =
      if h ∈ l m then (1 : ℝ) else 0)
    have s1 : ∑ S : Finset H, (if h ∈ S then (if S = l m then (1 : ℝ) else 0) else 0) =
        ∑ S : Finset H, (if S = l m then (if h ∈ S then (1 : ℝ) else 0) else 0) := by
          apply Finset.sum_congr rfl
          intro S _
          by_cases h1 : h ∈ S <;> simp [h1]
    rw [s1, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

theorem witnessFree_own (k L : ℕ) (i : Fin L) :
    witnessFree k L (some i) (Sum.inr i) = 1 := by
  refine (?_ : (if i = i then (1 : ℝ) else 0) = 1)
  exact if_pos rfl

theorem witness_joint (k L : ℕ) (hk : 2 ≤ k) (t j : ℝ) (hj0 : 0 ≤ j) (hj1 : j ≤ 1)
    (ht1 : t ≤ 1) (hkt : (k : ℝ) * t = 1 + ((k : ℝ) - 1) * j) :
    Joint (witnessLaw k L t) k t j := by
  have hk0 : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := pos_real hk0
  obtain ⟨B, hB, hBi⟩ := pure_paid k (witnessList k L) (witnessList_card k L (by omega))
  refine ⟨hj0, hj1, witnessFree k L, B, witnessFree_isFree k L (by omega), hB, ?_⟩
  intro x
  obtain c | i := x
  · have hm : (Sum.inl c : Sum (Fin k) (Fin L)) ∈
        Finset.univ.image (Sum.inl : Fin k → Sum (Fin k) (Fin L)) :=
      Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
    have p1 : incl B none (Sum.inl c) = 1 := by
      rw [hBi]
      exact if_pos hm
    have hf : witnessFree k L none (Sum.inl c) = 1 / (k : ℝ) := rfl
    have gen : ∀ v : ℝ, (k : ℝ) * v = 1 →
        (k : ℝ) * ((1 - j) * v + j * 1) = (1 - j) + (k : ℝ) * j := by
      intro v hv
      linarith only [scale_eq (1 - j) hv]
    rw [value_core, value_core, p1, hf]
    apply cancel_le hkpos
    rw [gen _ (mul_recip hkpos.ne')]
    linarith only [hkt]
  · have hm : (Sum.inr i : Sum (Fin k) (Fin L)) ∈
        (Singleton.singleton (Sum.inr i) : Finset (Sum (Fin k) (Fin L))) :=
      Finset.mem_singleton_self _
    have p1 : incl B (some i) (Sum.inr i) = 1 := by
      rw [hBi]
      exact if_pos hm
    have p0 : 0 ≤ incl B none (Sum.inr i) := incl_nonneg k B hB none (Sum.inr i)
    have hf0 : witnessFree k L none (Sum.inr i) = 0 := rfl
    rw [value_outer, value_outer, witnessFree_own, hf0, p1]
    linarith [mul_nonneg hj0 (mul_nonneg (sub_nonneg.mpr ht1) p0)]

theorem core_free (k L : ℕ) (t : ℝ) (a : Option (Fin L) → Sum (Fin k) (Fin L) → ℝ)
    (ha : IsFree a) : ∑ c : Fin k, value (witnessLaw k L t) a (Sum.inl c) ≤ 1 := by
  have e : ∑ c : Fin k, value (witnessLaw k L t) a (Sum.inl c) =
      ∑ c : Fin k, a none (Sum.inl c) :=
    Finset.sum_congr rfl (fun c _ => value_core k L t a c)
  have h := ha.2 none
  rw [Fintype.sum_sum_type] at h
  have h2 : 0 ≤ ∑ i : Fin L, a none (Sum.inr i) :=
    Finset.sum_nonneg (fun i _ => ha.1 none (Sum.inr i))
  rw [e]
  linarith

/-- Prior with weight 1-t on core labels and weight 1 on outer labels. -/
theorem paid_weight (k L : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (b : Option (Fin L) → Finset (Sum (Fin k) (Fin L)) → ℝ) (hb : IsPaid k b) :
    (1 - t) * ∑ c : Fin k, value (witnessLaw k L t) (incl b) (Sum.inl c) +
      ∑ i : Fin L, value (witnessLaw k L t) (incl b) (Sum.inr i) ≤
      (k : ℝ) * (1 - t) + (L : ℝ) * t := by
  have hb1 := budget k b hb none
  rw [Fintype.sum_sum_type] at hb1
  have e1 : ∑ c : Fin k, value (witnessLaw k L t) (incl b) (Sum.inl c) =
      ∑ c : Fin k, incl b none (Sum.inl c) :=
    Finset.sum_congr rfl (fun c _ => value_core k L t (incl b) c)
  have e2 : ∑ i : Fin L, value (witnessLaw k L t) (incl b) (Sum.inr i) =
      (1 - t) * ∑ i : Fin L, incl b none (Sum.inr i) +
        t * ∑ i : Fin L, incl b (some i) (Sum.inr i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => value_outer k L t (incl b) i)
  have e3 : ∑ i : Fin L, incl b (some i) (Sum.inr i) ≤ (L : ℝ) * 1 :=
    sum_le_const L 1 _ (fun i => incl_le_one k b hb (some i) (Sum.inr i))
  rw [e1, e2]
  linarith [mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left e3 h0]

theorem paid_guarantee (k L : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (b : Option (Fin L) → Finset (Sum (Fin k) (Fin L)) → ℝ) (hb : IsPaid k b) (v : ℝ)
    (hv : ∀ h, v ≤ value (witnessLaw k L t) (incl b) h) :
    ((k : ℝ) * (1 - t) + (L : ℝ)) * v ≤ (k : ℝ) * (1 - t) + (L : ℝ) * t := by
  have w := paid_weight k L t h0 h1 b hb
  have hc := const_sum_le k v
    (fun c => value (witnessLaw k L t) (incl b) (Sum.inl c)) (fun c => hv _)
  have ho := const_sum_le L v
    (fun i => value (witnessLaw k L t) (incl b) (Sum.inr i)) (fun i => hv _)
  have hc' := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h1)
  have g1 : (1 - t) * ((k : ℝ) * v) ≤
      (1 - t) * ∑ c : Fin k, value (witnessLaw k L t) (incl b) (Sum.inl c) := hc'
  have g2 : (L : ℝ) * v ≤
      ∑ i : Fin L, value (witnessLaw k L t) (incl b) (Sum.inr i) := ho
  have g3 : ((k : ℝ) * (1 - t) + (L : ℝ)) * v = (1 - t) * ((k : ℝ) * v) + (L : ℝ) * v := by
    linarith only []
  rw [g3]
  linarith

/-- Complementary slackness: a paid optimum has average core success at most Y. -/
theorem paid_core_cap (k L : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1)
    (b : Option (Fin L) → Finset (Sum (Fin k) (Fin L)) → ℝ) (hb : IsPaid k b) (Y : ℝ)
    (hYE : ((k : ℝ) * (1 - t) + (L : ℝ)) * Y = (k : ℝ) * (1 - t) + (L : ℝ) * t)
    (hv : ∀ h, Y ≤ value (witnessLaw k L t) (incl b) h) :
    ∑ c : Fin k, value (witnessLaw k L t) (incl b) (Sum.inl c) ≤ (k : ℝ) * Y := by
  have w := paid_weight k L t h0 h1.le b hb
  have ho : (L : ℝ) * Y ≤ ∑ i : Fin L, value (witnessLaw k L t) (incl b) (Sum.inr i) :=
    const_sum_le L Y (fun i => value (witnessLaw k L t) (incl b) (Sum.inr i)) (fun i => hv _)
  have e : (1 - t) * ((k : ℝ) * Y) =
      ((k : ℝ) * (1 - t) + (L : ℝ)) * Y - (L : ℝ) * Y := by
    linarith only []
  apply cancel_le (sub_pos.mpr h1)
  rw [e, hYE]
  linarith

theorem core_sum (k L : ℕ) (t q : ℝ) (f g : Sum (Fin k) (Fin L) → ℝ)
    (h : ∀ x, t ≤ (1 - q) * f x + q * g x) :
    (k : ℝ) * t ≤ (1 - q) * ∑ c : Fin k, f (Sum.inl c) + q * ∑ c : Fin k, g (Sum.inl c) := by
  have e : (1 - q) * ∑ c : Fin k, f (Sum.inl c) + q * ∑ c : Fin k, g (Sum.inl c) =
      ∑ c : Fin k, ((1 - q) * f (Sum.inl c) + q * g (Sum.inl c)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e]
  exact const_sum_le k t (fun c => (1 - q) * f (Sum.inl c) + q * g (Sum.inl c))
    (fun c => h _)

/-- Exact joint and separate rates for the extremal law with K = k + L labels. -/
theorem witness_exact (k L : ℕ) (hk : 2 ≤ k) (t j : ℝ) (hj0 : 0 ≤ j) (hj1 : j < 1)
    (hkt : (k : ℝ) * t = 1 + ((k : ℝ) - 1) * j) :
    IsLaw (witnessLaw k L t) ∧
    IsMinRate (Joint (witnessLaw k L t) k t) j ∧
    ∃ s : ℝ, IsMinRate (Separate (witnessLaw k L t) k t) s ∧
      s * (((k : ℝ) - 1) * (1 - j) + (L : ℝ) * j) =
        j * ((k : ℝ) + (L : ℝ) - 1 - ((k : ℝ) - 1) * j) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkap : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h1j : 0 < 1 - j := by linarith
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hkj := mul_nonneg hkap.le hj0
  have hkj1 := mul_pos hkap h1j
  have ht0 : 0 ≤ t := cancel_le hkpos (by
    rw [mul_zero, hkt]
    linarith only [hkj])
  have ht1 : t < 1 := cancel_lt hkpos (by
    rw [hkt, mul_one]
    linarith only [hkj1])
  have hinv : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_recip hkpos.ne'
  have hkinv : 1 / (k : ℝ) ≤ t := cancel_le hkpos (by
    rw [hinv, hkt]
    linarith only [hkj])
  have hG : 0 < (k : ℝ) * (1 - t) + (L : ℝ) := by
    have hp := mul_pos hkpos (sub_pos.mpr ht1)
    linarith only [hp, hL0]
  have hcard : Fintype.card (Sum (Fin k) (Fin L)) = k + L := by simp
  have hcardR : (Fintype.card (Sum (Fin k) (Fin L)) : ℝ) = (k : ℝ) + (L : ℝ) := by
    rw [hcard, Nat.cast_add]
  have hK : k ≤ Fintype.card (Sum (Fin k) (Fin L)) := by
    rw [hcard]
    omega
  have hW := witnessLaw_isLaw k L t ht0 ht1.le
  have hJ := witness_joint k L hk t j hj0 hj1.le ht1.le hkt
  have hE : 0 < (Fintype.card (Sum (Fin k) (Fin L)) : ℝ) - 1 - ((k : ℝ) - 1) * j := by
    rw [hcardR]
    linarith only [hkj1, hL0]
  obtain ⟨Y, hY⟩ := exists_quot
    ((1 - j) * ((k : ℝ) - 1) + ((Fintype.card (Sum (Fin k) (Fin L)) : ℝ) - k) * t)
    ((Fintype.card (Sum (Fin k) (Fin L)) : ℝ) - 1 - ((k : ℝ) - 1) * j) hE.ne'
  obtain ⟨b0, hb0, hbY⟩ :=
    paid_value_of_joint (witnessLaw k L t) hW k hk hK t j hJ hj1 Y hY
  have hYE : ((k : ℝ) * (1 - t) + (L : ℝ)) * Y = (k : ℝ) * (1 - t) + (L : ℝ) * t := by
    rw [hcardR] at hY
    linarith only [hY, scale_eq (1 - Y) hkt]
  have hOptB : PaidOpt (witnessLaw k L t) k b0 := by
    refine ⟨hb0, ?_⟩
    intro b' hb' v hv h
    refine le_trans ?_ (hbY h)
    apply cancel_le hG
    rw [hYE]
    exact paid_guarantee k L t ht0 ht1.le b' hb' v hv
  have hOptA : FreeOpt (witnessLaw k L t) (witnessFree k L) := by
    refine ⟨witnessFree_isFree k L (by omega), ?_⟩
    intro a' ha' v hv
    have hs1 : (k : ℝ) * v ≤ ∑ c : Fin k, value (witnessLaw k L t) a' (Sum.inl c) :=
      const_sum_le k v (fun c => value (witnessLaw k L t) a' (Sum.inl c)) (fun c => hv _)
    have hs2 := core_free k L t a' ha'
    have hvk : v ≤ 1 / (k : ℝ) := cancel_le hkpos (by
      rw [hinv]
      linarith only [hs1, hs2])
    intro x
    obtain c | i := x
    · have hf : witnessFree k L none (Sum.inl c) = 1 / (k : ℝ) := rfl
      rw [value_core, hf]
      exact hvk
    · have hf0 : witnessFree k L none (Sum.inr i) = 0 := rfl
      have hvt : v ≤ t := le_trans hvk hkinv
      rw [value_outer, witnessFree_own, hf0]
      linarith only [hvt]
  refine ⟨hW, ⟨hJ, ?_⟩, ?_⟩
  · intro q hq
    have hq' : Joint (witnessLaw k L t) k t q := hq
    obtain ⟨hq0, hq1, a, b, ha, hb, hab⟩ := hq'
    have s1 := core_sum k L t q _ _ hab
    have s2 := core_free k L t a ha
    have s3 : ∑ c : Fin k, value (witnessLaw k L t) (incl b) (Sum.inl c) ≤ (k : ℝ) * 1 :=
      sum_le_const k 1 _
        (fun c => value_le_one (witnessLaw k L t) hW (incl b) (incl_le_one k b hb) _)
    have m2 := mul_le_mul_of_nonneg_left s2 (sub_nonneg.mpr hq1)
    have m3 := mul_le_mul_of_nonneg_left s3 hq0
    apply cancel_le hkap
    linarith only [s1, m2, m3, hkt]
  · obtain ⟨q, hqS, hqe⟩ := separate_of_joint (witnessLaw k L t) hW k hk hK t j hJ hj1
      (witnessFree k L) b0 hOptA hOptB
    rw [hcardR] at hqe
    refine ⟨q, ⟨hqS, ?_⟩, by linarith only [hqe]⟩
    intro p hp
    have hp' : Separate (witnessLaw k L t) k t p := hp
    obtain ⟨hp0, hp1, a, b, ha, hb, hab⟩ := hp'
    have s1 := core_sum k L t p _ _ hab
    have s2 := core_free k L t a ha.1
    have hbY' : ∀ h, Y ≤ value (witnessLaw k L t) (incl b) h := hb.2 b0 hb0 Y hbY
    have s3 := paid_core_cap k L t ht0 ht1 b hb.1 Y hYE hbY'
    have m2 := mul_le_mul_of_nonneg_left s2 (sub_nonneg.mpr hp1)
    have m3 := mul_le_mul_of_nonneg_left s3 hp0
    have s4 : ((k : ℝ) - 1) * j ≤ p * ((k : ℝ) * Y - 1) := by
      linarith only [s1, m2, m3, hkt]
    have s5 : ((k : ℝ) * (1 - t) + (L : ℝ)) * ((k : ℝ) * Y - 1) =
        ((k : ℝ) - 1) * (((k : ℝ) - 1) * (1 - j) + (L : ℝ) * j) := by
      linarith only [scale_eq (k : ℝ) hYE, scale_eq ((L : ℝ) - ((k : ℝ) - 1)) hkt]
    have s6 := mul_le_mul_of_nonneg_left s4 hG.le
    have hKD : 0 < ((k : ℝ) - 1) * (((k : ℝ) - 1) * (1 - j) + (L : ℝ) * j) :=
      mul_pos hkap (add_pos_of_pos_of_nonneg hkj1 (mul_nonneg hL0 hj0))
    have t1 : ((k : ℝ) - 1) * (((k : ℝ) - 1) * (1 - j) + (L : ℝ) * j) * q =
        ((k : ℝ) * (1 - t) + (L : ℝ)) * (((k : ℝ) - 1) * j) := by
      linarith only [scale_eq ((k : ℝ) - 1) hqe, scale_eq (((k : ℝ) - 1) * j) hkt]
    have t2 : ((k : ℝ) - 1) * (((k : ℝ) - 1) * (1 - j) + (L : ℝ) * j) * p =
        ((k : ℝ) * (1 - t) + (L : ℝ)) * (p * ((k : ℝ) * Y - 1)) := by
      linarith only [scale_eq p s5]
    apply cancel_le hKD
    rw [t1, t2]
    exact s6

/-- No constant below (K-1)/(k-1) works for K = k + L labels. -/
theorem sharp_constant (k L : ℕ) (hk : 2 ≤ k) (C : ℝ)
    (hC : ∀ (P : Sum (Fin k) (Fin L) → Option (Fin L) → ℝ) (t j s : ℝ), IsLaw P → 0 < j →
      IsMinRate (Joint P k t) j → IsMinRate (Separate P k t) s →
      s ≤ C * j) :
    (k : ℝ) + (L : ℝ) - 1 ≤ C * ((k : ℝ) - 1) := by
  refine not_lt.mp ?_
  intro hlt
  have hkR : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkap : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (k : ℝ) + (L : ℝ) - 1 - C * ((k : ℝ) - 1) := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = ((k : ℝ) - 1) + C * ((L : ℝ) - ((k : ℝ) - 1)) :=
    ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    linarith
  have hw0 := abs_nonneg w
  have hT : 0 < δ + abs w + 1 := by linarith
  obtain ⟨j, hjT⟩ := exists_quot δ (δ + abs w + 1) hT.ne'
  have hj0 : 0 < j := cancel_lt hT (by
    rw [mul_zero, hjT]
    exact hδ)
  have hj1 : j < 1 := cancel_lt hT (by
    rw [hjT, mul_one]
    linarith)
  obtain ⟨t, ht⟩ := exists_quot (1 + ((k : ℝ) - 1) * j) (k : ℝ) hkpos.ne'
  obtain ⟨hW, hJ, s, hS, he⟩ := witness_exact k L hk t j hj0.le hj1 ht
  have h1 := hC (witnessLaw k L t) t j s hW hj0 hJ hS
  have hD : 0 < ((k : ℝ) - 1) * (1 - j) + (L : ℝ) * j :=
    add_pos_of_pos_of_nonneg (mul_pos hkap (sub_pos.mpr hj1)) (mul_nonneg hL0 hj0.le)
  have h2 := mul_le_mul_of_nonneg_right h1 hD.le
  have h3 : (k : ℝ) + (L : ℝ) - 1 - ((k : ℝ) - 1) * j ≤
      C * (((k : ℝ) - 1) * (1 - j) + (L : ℝ) * j) := by
    apply cancel_le hj0
    linarith only [he, h2]
  have h4 : δ ≤ w * j := by
    rw [hδdef, hwdef]
    linarith [h3]
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self w) hj0.le
  have h6 := mul_pos hδ hj0
  linarith

/-- K = 8, k = 2, t = 11/20: exact rates 1/10 and 23/50, ratio 23/5. -/
theorem certificate_eight :
    IsMinRate (Joint (witnessLaw 2 6 (11 / 20)) 2 (11 / 20)) (1 / 10) ∧
    IsMinRate (Separate (witnessLaw 2 6 (11 / 20)) 2 (11 / 20)) (23 / 50) := by
  obtain ⟨hW, hJ, s, hS, he⟩ := witness_exact 2 6 (le_refl 2) (11 / 20) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have e1 : (((2 : ℕ) : ℝ) - 1) * (1 - 1 / 10) + ((6 : ℕ) : ℝ) * (1 / 10) = 3 / 2 := by
    norm_num
  have e2 : (1 / 10 : ℝ) * (((2 : ℕ) : ℝ) + ((6 : ℕ) : ℝ) - 1 -
      (((2 : ℕ) : ℝ) - 1) * (1 / 10)) = 69 / 100 := by
    norm_num
  have hs : s = 23 / 50 := by
    rw [e1, e2] at he
    linarith only [he]
  rw [hs] at hS
  exact ⟨hJ, hS⟩

/-- K = 10, k = 2, t = 11/20: exact rates 1/10 and 89/170, ratio 89/17. -/
theorem certificate_ten :
    IsMinRate (Joint (witnessLaw 2 8 (11 / 20)) 2 (11 / 20)) (1 / 10) ∧
    IsMinRate (Separate (witnessLaw 2 8 (11 / 20)) 2 (11 / 20)) (89 / 170) := by
  obtain ⟨hW, hJ, s, hS, he⟩ := witness_exact 2 8 (le_refl 2) (11 / 20) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have e1 : (((2 : ℕ) : ℝ) - 1) * (1 - 1 / 10) + ((8 : ℕ) : ℝ) * (1 / 10) = 17 / 10 := by
    norm_num
  have e2 : (1 / 10 : ℝ) * (((2 : ℕ) : ℝ) + ((8 : ℕ) : ℝ) - 1 -
      (((2 : ℕ) : ℝ) - 1) * (1 / 10)) = 89 / 100 := by
    norm_num
  have hs : s = 89 / 170 := by
    rw [e1, e2] at he
    linarith only [he]
  rw [hs] at hS
  exact ⟨hJ, hS⟩

/-! Randomized questions and randomized lists -/

/-- A private lottery over lists induces a paid rule with the averaged coverage. -/
theorem mixed_list {H M I : Type} [Fintype H] [DecidableEq H] [Fintype I] (k : ℕ)
    (w : M → I → ℝ) (l : M → I → Finset H) (hw : ∀ m i, 0 ≤ w m i)
    (ht : ∀ m, ∑ i : I, w m i = 1) (hl : ∀ m i, k < (l m i).card → w m i = 0) :
    ∃ b : M → Finset H → ℝ, IsPaid k b ∧ ∀ (m : M) (h : H),
      incl b m h = ∑ i : I, (if h ∈ l m i then w m i else 0) := by
  refine ⟨fun m S => ∑ i : I, (if S = l m i then w m i else 0), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro m S
    exact Finset.sum_nonneg (fun i _ => ite_zero_nonneg _ (hw m i))
  · intro m
    have s1 : ∑ S : Finset H, ∑ i : I, (if S = l m i then w m i else 0) =
        ∑ i : I, ∑ S : Finset H, (if S = l m i then w m i else 0) := Finset.sum_comm
    have s2 : ∑ i : I, ∑ S : Finset H, (if S = l m i then w m i else 0) =
        ∑ i : I, w m i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    exact s1.trans (s2.trans (ht m))
  · intro m S hS
    refine (?_ : ∑ i : I, (if S = l m i then w m i else 0) = 0)
    apply Finset.sum_eq_zero
    intro i _
    by_cases h1 : S = l m i
    · rw [if_pos h1]
      rw [h1] at hS
      exact hl m i hS
    · exact if_neg h1
  · intro m h
    have s1 : ∑ S : Finset H, (if h ∈ S then (∑ i : I, (if S = l m i then w m i else 0))
          else 0) =
        ∑ S : Finset H, ∑ i : I, (if S = l m i then (if h ∈ S then w m i else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases h1 : h ∈ S
      · simp [h1]
      · simp [h1]
    have s2 : ∑ S : Finset H, ∑ i : I,
          (if S = l m i then (if h ∈ S then w m i else 0) else 0) =
        ∑ i : I, ∑ S : Finset H, (if S = l m i then (if h ∈ S then w m i else 0) else 0) :=
      Finset.sum_comm
    have s3 : ∑ i : I, ∑ S : Finset H,
          (if S = l m i then (if h ∈ S then w m i else 0) else 0) =
        ∑ i : I, (if h ∈ l m i then w m i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    exact s1.trans (s2.trans s3)

/-- Every private lottery over k-answer questions and decoders is a paid rule with
    exactly the same conditional success. -/
theorem randomized_question {H M I : Type} [Fintype H] [DecidableEq H] [Fintype I] (k : ℕ)
    (w : M → I → ℝ) (hw : ∀ m i, 0 ≤ w m i) (ht : ∀ m, ∑ i : I, w m i = 1)
    (ask : M → I → H → Fin k) (decode : M → I → Fin k → H) :
    ∃ b : M → Finset H → ℝ, IsPaid k b ∧ ∀ (m : M) (h : H),
      incl b m h = ∑ i : I, (if decode m i (ask m i h) = h then w m i else 0) := by
  obtain ⟨b, hb, hi⟩ := mixed_list k w
    (fun (m : M) (i : I) => Finset.univ.filter (fun x : H => decode m i (ask m i x) = x)) hw ht
    (fun m i hc => absurd hc (not_lt.mpr (question_to_list k (ask m i) (decode m i))))
  refine ⟨b, hb, ?_⟩
  intro m h
  refine (hi m h).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  by_cases h1 : decode m i (ask m i h) = h
  · have h2 : h ∈ Finset.univ.filter (fun x : H => decode m i (ask m i x) = x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ h, h1⟩
    rw [if_pos h1]
    exact if_pos h2
  · have h2 : ¬ h ∈ Finset.univ.filter (fun x : H => decode m i (ask m i x) = x) :=
      fun h3 => h1 (Finset.mem_filter.mp h3).2
    rw [if_neg h1]
    exact if_neg h2

/-- Conversely, drawing the list privately and asking which member is correct gives a
    lottery over k-answer questions that succeeds at least as often in every state.
    Empty lists are covered by an arbitrary default label. -/
theorem question_of_list {H M : Type} [Fintype H] [DecidableEq H] (k : ℕ) (hk : 0 < k) (g0 : H)
    (b : M → Finset H → ℝ) (hb : IsPaid k b) :
    ∃ (ask : Finset H → H → Fin k) (decode : Finset H → Fin k → H), ∀ (m : M) (h : H),
      incl b m h ≤ ∑ S : Finset H, (if decode S (ask S h) = h then b m S else 0) := by
  have hex : ∀ S : Finset H, ∃ f : H → Fin k, ∃ d : Fin k → H,
      S.card ≤ k → ∀ h : H, h ∈ S → d (f h) = h := by
    intro S
    by_cases hS : S.card ≤ k ∧ ∃ g : H, g ∈ S
    · obtain ⟨hc, g, hg⟩ := hS
      obtain ⟨f, d, hfd⟩ := list_to_question k S hc g hg
      exact ⟨f, d, fun _ => hfd⟩
    · refine ⟨fun _ => ⟨0, hk⟩, fun _ => g0, ?_⟩
      intro hc h hh
      exact (hS ⟨hc, h, hh⟩).elim
  obtain ⟨ask, hask⟩ := Classical.skolem.mp hex
  obtain ⟨decode, hd⟩ := Classical.skolem.mp hask
  refine ⟨ask, decode, ?_⟩
  intro m h
  refine (?_ : ∑ S : Finset H, (if h ∈ S then b m S else 0) ≤
    ∑ S : Finset H, (if decode S (ask S h) = h then b m S else 0))
  apply Finset.sum_le_sum
  intro S _
  by_cases h1 : h ∈ S
  · by_cases hc : k < S.card
    · simp [hb.2.2 m S hc]
    · have h2 : decode S (ask S h) = h := hd S (not_lt.mp hc) h h1
      exact le_of_eq ((if_pos h1).trans (if_pos h2).symm)
  · exact le_of_eq_of_le (if_neg h1) (ite_zero_nonneg _ (hb.1 m S))

/-! Success-dependent ceiling -/

/-- Dividing the coverage of a joint policy by U = 1 + (k-1) j and giving the leftover
    mass to one label yields a free rule with guarantee t / U. -/
theorem free_of_joint {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (hk : 2 ≤ k) (t j : ℝ) (hJ : Joint P k t j)
    (g : H) :
    ∃ a : M → H → ℝ, IsFree a ∧ ∀ h, t ≤ (1 + ((k : ℝ) - 1) * j) * value P a h := by
  obtain ⟨hj0, hj1, A, B, hA, hB, hAB⟩ := hJ
  have hkR : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hkap : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith only [hkR]
  obtain ⟨U, hUd⟩ : ∃ U : ℝ, U = 1 + ((k : ℝ) - 1) * j := ⟨_, rfl⟩
  rw [← hUd]
  have hU : 0 < U := by
    rw [hUd]
    linarith only [mul_nonneg hkap hj0]
  obtain ⟨i, hi⟩ := exists_quot 1 U hU.ne'
  have hi0 : 0 ≤ i := cancel_le hU (by linarith only [hi])
  obtain ⟨c, hc⟩ : ∃ c : M → H → ℝ, ∀ m h, c m h = (1 - j) * A m h + j * incl B m h :=
    ⟨fun m h => (1 - j) * A m h + j * incl B m h, fun _ _ => rfl⟩
  have hc0 : ∀ m h, 0 ≤ c m h := by
    intro m h
    rw [hc]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hj1) (hA.1 m h))
      (mul_nonneg hj0 (incl_nonneg k B hB m h))
  have hcU : ∀ m, ∑ h : H, c m h ≤ U := by
    intro m
    have e : ∑ h : H, c m h = (1 - j) * ∑ h : H, A m h + j * ∑ h : H, incl B m h := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun h _ => hc m h)
    rw [e, hA.2 m, hUd]
    linarith only [mul_le_mul_of_nonneg_left (budget k B hB m) hj0]
  obtain ⟨a, ha⟩ : ∃ a : M → H → ℝ, ∀ m h,
      a m h = i * (c m h + (if h = g then U - ∑ x : H, c m x else 0)) :=
    ⟨fun m h => i * (c m h + (if h = g then U - ∑ x : H, c m x else 0)), fun _ _ => rfl⟩
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · intro m h
    rw [ha]
    exact mul_nonneg hi0
      (add_nonneg (hc0 m h) (ite_zero_nonneg _ (sub_nonneg.mpr (hcU m))))
  · intro m
    have e : ∑ h : H, a m h =
        ∑ h : H, i * (c m h + (if h = g then U - ∑ x : H, c m x else 0)) :=
      Finset.sum_congr rfl (fun h _ => ha m h)
    rw [e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ g)]
    linarith only [hi]
  · intro h
    have cell : ∀ m : M, (1 - j) * (P h m * A m h) + j * (P h m * incl B m h) ≤
        U * (P h m * a m h) := by
      intro m
      obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (if h = g then U - ∑ x : H, c m x else 0) := ⟨_, rfl⟩
      have hw0 : 0 ≤ w := by
        rw [hw]
        exact ite_zero_nonneg _ (sub_nonneg.mpr (hcU m))
      have h1 : U * a m h = c m h + w := by
        rw [ha, ← hw]
        linarith only [scale_eq (c m h + w) hi]
      linarith only [scale_eq (P h m) h1, scale_eq (P h m) (hc m h),
        mul_nonneg (hP.1 h m) hw0]
    have s1 : (1 - j) * value P A h + j * value P (incl B) h ≤ U * value P a h := by
      unfold value
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun m _ => cell m)
    exact le_trans (hAB h) s1

/-- A minimax free rule succeeds with probability at least t / U in every state, so
    j ≥ (t - x) / ((k-1) x) when x is the free minimax value. -/
theorem free_success_lower {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (hk : 2 ≤ k) (t j : ℝ) (hJ : Joint P k t j)
    (a : M → H → ℝ) (ha : FreeOpt P a) (h : H) :
    t ≤ (1 + ((k : ℝ) - 1) * j) * value P a h := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hkap : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith only [hkR]
  have hU : 0 < 1 + ((k : ℝ) - 1) * j := by linarith only [mul_nonneg hkap hJ.1]
  obtain ⟨a', ha', hv⟩ := free_of_joint P hP k hk t j hJ h
  obtain ⟨v, hvt⟩ := exists_quot t (1 + ((k : ℝ) - 1) * j) hU.ne'
  have h1 : ∀ x, v ≤ value P a' x := fun x =>
    cancel_le hU (le_trans (le_of_eq hvt) (hv x))
  have h2 := ha.2 a' ha' v h1 h
  have h3 := mul_le_mul_of_nonneg_left h2 hU.le
  exact le_trans (le_of_eq hvt.symm) h3

/-- The ceilings s/j ≤ (K-1) x/(1-x) and s/j ≤ (K-1) t/(1-t), in cross-multiplied form.
    Here x is the free minimax value, attained by a at its worst state g. -/
theorem success_bound {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (hk : 2 ≤ k) (hK : k ≤ Fintype.card H)
    (t j s x : ℝ) (hJ : Joint P k t j) (hs : IsMinRate (Separate P k t) s)
    (a : M → H → ℝ) (ha : FreeOpt P a) (hx : ∀ h, x ≤ value P a h) (g : H)
    (hg : value P a g = x) :
    (1 - x) * s ≤ ((Fintype.card H : ℝ) - 1) * (x * j) ∧
    (0 ≤ t → (1 - t) * s ≤ ((Fintype.card H : ℝ) - 1) * (t * j)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hKR : (k : ℝ) ≤ (Fintype.card H : ℝ) := cast_le_real hK
  have hkap : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hkR]
  have hn : (0 : ℝ) < (Fintype.card H : ℝ) - 1 := by linarith only [hkR, hKR]
  have hj0 : 0 ≤ j := hJ.1
  have hS : Separate P k t s := hs.1
  obtain ⟨hs0, hs1, a1, b, ha1, hb, hab⟩ := hS
  have hlow : t ≤ (1 + ((k : ℝ) - 1) * j) * x := by
    have h := free_success_lower P hP k hk t j hJ a ha g
    rw [hg] at h
    exact h
  have hx0 : 0 ≤ x := by
    rw [← hg]
    unfold value
    exact Finset.sum_nonneg (fun m _ => mul_nonneg (hP.1 g m) (ha.1.1 m g))
  obtain hxt | hxt := lt_or_ge x t
  · have h1x : 0 < 1 - x := by
      refine not_le.mp ?_
      intro hle
      have h1 := joint_lower P hP k t j hJ a ha g
      rw [hg] at h1
      have h2 := mul_nonneg hj0 (sub_nonneg.mpr hle)
      linarith only [h1, h2, hxt]
    have hd : 0 < ((k : ℝ) - 1) * (1 - x) := mul_pos hkap h1x
    have hgap : 0 ≤ t - x := (sub_pos.mpr hxt).le
    have main : ((k : ℝ) - 1) * (1 - x) * s ≤ ((Fintype.card H : ℝ) - 1) * (t - x) := by
      obtain ⟨q, hq⟩ := exists_quot (((Fintype.card H : ℝ) - 1) * (t - x))
        (((k : ℝ) - 1) * (1 - x)) hd.ne'
      obtain hq1 | hq1 := lt_or_ge 1 q
      · have h1 := mul_le_mul_of_nonneg_left (le_trans hs1 hq1.le) hd.le
        exact le_trans h1 (le_of_eq hq)
      · have hq0 : 0 ≤ q := cancel_le hd (by
          rw [mul_zero, hq]
          exact mul_nonneg hn.le hgap)
        have hSq : Separate P k t q := by
          refine ⟨hq0, hq1, a, b, ha, hb, ?_⟩
          intro h
          have g1 := paid_gain P hP k hk hK a b ha.1 hb x hx h
          have g2 := mul_le_mul_of_nonneg_left g1 hq0
          have g3 : t ≤ (1 - q) * x + q * value P (incl b) h :=
            cancel_le hn (by linarith only [g2, hq])
          have g4 := mul_le_mul_of_nonneg_left (hx h) (sub_nonneg.mpr hq1)
          linarith only [g3, g4]
        have hsq : s ≤ q := hs.2 q hSq
        exact le_trans (mul_le_mul_of_nonneg_left hsq hd.le) (le_of_eq hq)
    have hm := mul_le_mul_of_nonneg_left hlow hn.le
    have first : (1 - x) * s ≤ ((Fintype.card H : ℝ) - 1) * (x * j) :=
      cancel_le hkap (by linarith only [main, hm])
    refine ⟨first, ?_⟩
    intro ht
    have n1 := mul_nonneg hs0 hgap
    have n2 := mul_nonneg hn.le (mul_nonneg hgap hj0)
    linarith only [first, n1, n2]
  · have hS0 : Separate P k t 0 := by
      refine ⟨le_refl 0, zero_le_one, a, b, ha, hb, ?_⟩
      intro h
      linarith only [hx h, hxt]
    have hsz : s = 0 := le_antisymm (hs.2 0 hS0) hs0
    rw [hsz]
    refine ⟨?_, ?_⟩
    · linarith only [mul_nonneg hn.le (mul_nonneg hx0 hj0)]
    · intro ht
      linarith only [mul_nonneg hn.le (mul_nonneg ht hj0)]

/-! The 2N-label family. Label inl i is A_i and label inr i is B_i. Observation
    some (inl i) is shared by A_i and B_i, some (inr i) is private to B_i, and none is
    the shared erasure. The target is 1/2 and questions are binary. -/

theorem four_le_real {k : ℕ} (h : 4 ≤ k) : (4 : ℝ) ≤ (k : ℝ) := by
  have e1 : ((4 : ℕ) : ℝ) = 4 := by simp
  have e2 : ((4 : ℕ) : ℝ) ≤ (k : ℝ) := cast_le_real h
  rw [e1] at e2
  exact e2

theorem sum_own {N : ℕ} (c : ℝ) (f : Fin N → ℝ) (i : Fin N) :
    ∑ o : Fin N, (if i = o then c else 0) * f o = c * f i := by
  have h : ∑ o : Fin N, (if i = o then c else 0) * f o =
      ∑ o : Fin N, (if i = o then c * f o else 0) := by
    apply Finset.sum_congr rfl
    intro o _
    by_cases ho : i = o
    · rw [if_pos ho, if_pos ho]
    · rw [if_neg ho, if_neg ho, zero_mul]
  rw [h, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

theorem term_le_sum {N : ℕ} (f : Fin N → ℝ) (h : ∀ i, 0 ≤ f i) (i : Fin N) :
    f i ≤ ∑ c : Fin N, f c := by
  have e : ∑ c : Fin N, (if i = c then f c else 0) = f i := by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  exact le_trans (le_of_eq e.symm) (Finset.sum_le_sum (fun c _ => ite_zero_le _ (h c)))

theorem mix_sum (n : ℕ) (t q : ℝ) (f g : Fin n → ℝ)
    (h : ∀ i, t ≤ (1 - q) * f i + q * g i) :
    (n : ℝ) * t ≤ (1 - q) * ∑ i : Fin n, f i + q * ∑ i : Fin n, g i := by
  have e : (1 - q) * ∑ i : Fin n, f i + q * ∑ i : Fin n, g i =
      ∑ i : Fin n, ((1 - q) * f i + q * g i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e]
  exact const_sum_le n t (fun i => (1 - q) * f i + q * g i) h

theorem min_rate_unique {p : ℝ → Prop} {q r : ℝ} (h1 : IsMinRate p q)
    (h2 : IsMinRate p r) : q = r :=
  le_antisymm (h1.2 r h2.1) (h2.2 q h1.1)

noncomputable def familyLaw (N : ℕ) (e : ℝ) (x : Sum (Fin N) (Fin N))
    (y : Option (Sum (Fin N) (Fin N))) : ℝ :=
  Sum.elim
    (fun (i : Fin N) => Option.elim y (1 / 2 : ℝ)
      (Sum.elim (fun (o : Fin N) => if i = o then (1 / 2 : ℝ) else 0)
        (fun (_ : Fin N) => (0 : ℝ))))
    (fun (i : Fin N) => Option.elim y e
      (Sum.elim (fun (o : Fin N) => if i = o then (1 / 2 : ℝ) else 0)
        (fun (o : Fin N) => if i = o then 1 / 2 - e else 0))) x

theorem family_value_left (N : ℕ) (e : ℝ)
    (r : Option (Sum (Fin N) (Fin N)) → Sum (Fin N) (Fin N) → ℝ) (i : Fin N) :
    value (familyLaw N e) r (Sum.inl i) =
      1 / 2 * r none (Sum.inl i) + 1 / 2 * r (some (Sum.inl i)) (Sum.inl i) := by
  have e0 : familyLaw N e (Sum.inl i) none = 1 / 2 := rfl
  have e2 : ∀ o : Fin N, familyLaw N e (Sum.inl i) (some (Sum.inr o)) = 0 := fun _ => rfl
  have s1 : ∑ o : Fin N, familyLaw N e (Sum.inl i) (some (Sum.inl o)) *
      r (some (Sum.inl o)) (Sum.inl i) = 1 / 2 * r (some (Sum.inl i)) (Sum.inl i) :=
    sum_own (1 / 2) (fun o => r (some (Sum.inl o)) (Sum.inl i)) i
  have s2 : ∑ o : Fin N, familyLaw N e (Sum.inl i) (some (Sum.inr o)) *
      r (some (Sum.inr o)) (Sum.inl i) = 0 :=
    Finset.sum_eq_zero (fun o _ => by rw [e2, zero_mul])
  unfold value
  rw [Fintype.sum_option, Fintype.sum_sum_type, s1, s2, e0, add_zero]

theorem family_value_right (N : ℕ) (e : ℝ)
    (r : Option (Sum (Fin N) (Fin N)) → Sum (Fin N) (Fin N) → ℝ) (i : Fin N) :
    value (familyLaw N e) r (Sum.inr i) =
      e * r none (Sum.inr i) + (1 / 2 * r (some (Sum.inl i)) (Sum.inr i) +
        (1 / 2 - e) * r (some (Sum.inr i)) (Sum.inr i)) := by
  have e0 : familyLaw N e (Sum.inr i) none = e := rfl
  have s1 : ∑ o : Fin N, familyLaw N e (Sum.inr i) (some (Sum.inl o)) *
      r (some (Sum.inl o)) (Sum.inr i) = 1 / 2 * r (some (Sum.inl i)) (Sum.inr i) :=
    sum_own (1 / 2) (fun o => r (some (Sum.inl o)) (Sum.inr i)) i
  have s2 : ∑ o : Fin N, familyLaw N e (Sum.inr i) (some (Sum.inr o)) *
      r (some (Sum.inr o)) (Sum.inr i) = (1 / 2 - e) * r (some (Sum.inr i)) (Sum.inr i) :=
    sum_own (1 / 2 - e) (fun o => r (some (Sum.inr o)) (Sum.inr i)) i
  unfold value
  rw [Fintype.sum_option, Fintype.sum_sum_type, s1, s2, e0]

theorem family_total_mass (N : ℕ) (e : ℝ) (x : Sum (Fin N) (Fin N)) :
    ∑ m : Option (Sum (Fin N) (Fin N)), familyLaw N e x m = 1 := by
  have s : ∑ m : Option (Sum (Fin N) (Fin N)), familyLaw N e x m =
      value (familyLaw N e) (fun _ _ => (1 : ℝ)) x := by
    unfold value
    apply Finset.sum_congr rfl
    intro m _
    exact (mul_one _).symm
  refine s.trans ?_
  obtain i | i := x
  · refine (family_value_left N e (fun _ _ => (1 : ℝ)) i).trans ?_
    refine (?_ : (1 / 2 : ℝ) * 1 + 1 / 2 * 1 = 1)
    norm_num
  · refine (family_value_right N e (fun _ _ => (1 : ℝ)) i).trans ?_
    refine (?_ : e * 1 + (1 / 2 * 1 + (1 / 2 - e) * 1) = (1 : ℝ))
    linarith only []

theorem family_isLaw (N : ℕ) (e : ℝ) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) :
    IsLaw (familyLaw N e) := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨?_, family_total_mass N e⟩
  intro x y
  obtain i | i := x
  · obtain u | m := y
    · exact (h2 : (0 : ℝ) ≤ 1 / 2)
    · obtain o | o := m
      · exact (ite_zero_nonneg (i = o) h2 : (0 : ℝ) ≤ if i = o then (1 / 2 : ℝ) else 0)
      · exact (le_refl 0 : (0 : ℝ) ≤ 0)
  · obtain u | m := y
    · exact (h0 : (0 : ℝ) ≤ e)
    · obtain o | o := m
      · exact (ite_zero_nonneg (i = o) h2 : (0 : ℝ) ≤ if i = o then (1 / 2 : ℝ) else 0)
      · exact (ite_zero_nonneg (i = o) (sub_nonneg.mpr h1) :
          (0 : ℝ) ≤ if i = o then 1 / 2 - e else 0)

/-- Weighted-success bound under the uniform prior on all 2N labels. -/
theorem family_total_bound (N : ℕ) (e c d : ℝ) (h1 : e ≤ 1 / 2)
    (r : Option (Sum (Fin N) (Fin N)) → Sum (Fin N) (Fin N) → ℝ)
    (hpair : ∀ i : Fin N, r (some (Sum.inl i)) (Sum.inl i) +
      r (some (Sum.inl i)) (Sum.inr i) ≤ c)
    (hown : ∀ i : Fin N, r (some (Sum.inr i)) (Sum.inr i) ≤ 1)
    (hpos : ∀ i : Fin N, 0 ≤ r none (Sum.inr i))
    (hnone : ∑ i : Fin N, r none (Sum.inl i) + ∑ i : Fin N, r none (Sum.inr i) ≤ d) :
    ∑ i : Fin N, value (familyLaw N e) r (Sum.inl i) +
      ∑ i : Fin N, value (familyLaw N e) r (Sum.inr i) ≤
      (N : ℝ) * (c / 2 + 1 / 2 - e) + d / 2 := by
  have p : ∀ i : Fin N, value (familyLaw N e) r (Sum.inl i) +
      value (familyLaw N e) r (Sum.inr i) -
      (1 / 2 * r none (Sum.inl i) + 1 / 2 * r none (Sum.inr i)) ≤ c / 2 + 1 / 2 - e := by
    intro i
    rw [family_value_left, family_value_right]
    have g1 := mul_le_mul_of_nonneg_left (hown i) (sub_nonneg.mpr h1)
    have g2 := mul_nonneg (sub_nonneg.mpr h1) (hpos i)
    linarith only [hpair i, g1, g2]
  have s : ∑ i : Fin N, (value (familyLaw N e) r (Sum.inl i) +
      value (familyLaw N e) r (Sum.inr i) -
      (1 / 2 * r none (Sum.inl i) + 1 / 2 * r none (Sum.inr i))) ≤
      (N : ℝ) * (c / 2 + 1 / 2 - e) := sum_le_const N (c / 2 + 1 / 2 - e) _ p
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at s
  linarith only [s, hnone]

theorem family_free_total (N : ℕ) (e : ℝ) (h1 : e ≤ 1 / 2)
    (a : Option (Sum (Fin N) (Fin N)) → Sum (Fin N) (Fin N) → ℝ) (ha : IsFree a) :
    ∑ i : Fin N, value (familyLaw N e) a (Sum.inl i) +
      ∑ i : Fin N, value (familyLaw N e) a (Sum.inr i) ≤ (N : ℝ) * (1 - e) + 1 / 2 := by
  have p1 : ∀ (m : Option (Sum (Fin N) (Fin N))) (i : Fin N),
      a m (Sum.inl i) + a m (Sum.inr i) ≤ 1 := by
    intro m i
    have h := ha.2 m
    rw [Fintype.sum_sum_type] at h
    have g1 : a m (Sum.inl i) ≤ ∑ c : Fin N, a m (Sum.inl c) :=
      term_le_sum (fun c => a m (Sum.inl c)) (fun c => ha.1 m (Sum.inl c)) i
    have g2 : a m (Sum.inr i) ≤ ∑ c : Fin N, a m (Sum.inr c) :=
      term_le_sum (fun c => a m (Sum.inr c)) (fun c => ha.1 m (Sum.inr c)) i
    linarith only [h, g1, g2]
  have h := ha.2 none
  rw [Fintype.sum_sum_type] at h
  have g := family_total_bound N e 1 1 h1 a (fun i => p1 (some (Sum.inl i)) i)
    (fun i => by linarith only [p1 (some (Sum.inr i)) i, ha.1 (some (Sum.inr i)) (Sum.inl i)])
    (fun i => ha.1 none (Sum.inr i)) (le_of_eq h)
  linarith only [g]

theorem family_paid_total (N : ℕ) (e : ℝ) (h1 : e ≤ 1 / 2)
    (b : Option (Sum (Fin N) (Fin N)) → Finset (Sum (Fin N) (Fin N)) → ℝ)
    (hb : IsPaid 2 b) :
    ∑ i : Fin N, value (familyLaw N e) (incl b) (Sum.inl i) +
      ∑ i : Fin N, value (familyLaw N e) (incl b) (Sum.inr i) ≤
      (N : ℝ) * (3 / 2 - e) + 1 := by
  have h := budget 2 b hb none
  rw [Fintype.sum_sum_type] at h
  have h3 : ((2 : ℕ) : ℝ) = 2 := by simp
  rw [h3] at h
  have g := family_total_bound N e 2 2 h1 (incl b)
    (fun i => by linarith only [incl_le_one 2 b hb (some (Sum.inl i)) (Sum.inl i),
      incl_le_one 2 b hb (some (Sum.inl i)) (Sum.inr i)])
    (fun i => incl_le_one 2 b hb (some (Sum.inr i)) (Sum.inr i))
    (fun i => incl_nonneg 2 b hb none (Sum.inr i)) h
  linarith only [g]

/-- Uniform prior on the A labels: every paid rule has average A success at most
    1/2 + 1/N. -/
theorem family_paid_left (N : ℕ) (e : ℝ)
    (b : Option (Sum (Fin N) (Fin N)) → Finset (Sum (Fin N) (Fin N)) → ℝ)
    (hb : IsPaid 2 b) :
    ∑ i : Fin N, value (familyLaw N e) (incl b) (Sum.inl i) ≤ (N : ℝ) * (1 / 2) + 1 := by
  have p : ∀ i : Fin N, value (familyLaw N e) (incl b) (Sum.inl i) -
      1 / 2 * incl b none (Sum.inl i) ≤ 1 / 2 := by
    intro i
    rw [family_value_left]
    linarith only [incl_le_one 2 b hb (some (Sum.inl i)) (Sum.inl i)]
  have s : ∑ i : Fin N, (value (familyLaw N e) (incl b) (Sum.inl i) -
      1 / 2 * incl b none (Sum.inl i)) ≤ (N : ℝ) * (1 / 2) := sum_le_const N (1 / 2) _ p
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at s
  have h := budget 2 b hb none
  rw [Fintype.sum_sum_type] at h
  have h3 : ((2 : ℕ) : ℝ) = 2 := by simp
  rw [h3] at h
  have h2 : 0 ≤ ∑ i : Fin N, incl b none (Sum.inr i) :=
    Finset.sum_nonneg (fun i _ => incl_nonneg 2 b hb none (Sum.inr i))
  linarith only [s, h, h2]

/-- Guess B_i with probability p at the shared signal, B_i at its private signal and a
    uniform A label at the erasure. -/
noncomputable def familyFree (N : ℕ) (p : ℝ) (y : Option (Sum (Fin N) (Fin N)))
    (x : Sum (Fin N) (Fin N)) : ℝ :=
  Option.elim y
    (Sum.elim (fun (_ : Fin N) => 1 / (N : ℝ)) (fun (_ : Fin N) => (0 : ℝ)) x)
    (Sum.elim
      (fun (o : Fin N) => Sum.elim (fun (i : Fin N) => if o = i then 1 - p else 0)
        (fun (i : Fin N) => if o = i then p else 0) x)
      (fun (o : Fin N) => Sum.elim (fun (_ : Fin N) => (0 : ℝ))
        (fun (i : Fin N) => if o = i then (1 : ℝ) else 0) x))

theorem familyFree_isFree (N : ℕ) (p : ℝ) (hN : 0 < N) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsFree (familyFree N p) := by
  have hN0 : (N : ℝ) ≠ 0 := (pos_real hN).ne'
  refine ⟨?_, ?_⟩
  · intro y x
    obtain u | m := y
    · obtain i | i := x
      · exact ((one_div_pos.mpr (pos_real hN)).le : (0 : ℝ) ≤ 1 / (N : ℝ))
      · exact (le_refl 0 : (0 : ℝ) ≤ 0)
    · obtain o | o := m
      · obtain i | i := x
        · exact (ite_zero_nonneg (o = i) (sub_nonneg.mpr h1) :
            (0 : ℝ) ≤ if o = i then 1 - p else 0)
        · exact (ite_zero_nonneg (o = i) h0 : (0 : ℝ) ≤ if o = i then p else 0)
      · obtain i | i := x
        · exact (le_refl 0 : (0 : ℝ) ≤ 0)
        · exact (ite_zero_nonneg (o = i) zero_le_one :
            (0 : ℝ) ≤ if o = i then (1 : ℝ) else 0)
  · intro y
    obtain u | m := y
    · rw [Fintype.sum_sum_type]
      refine (?_ : ∑ _c : Fin N, (1 / (N : ℝ)) + ∑ _i : Fin N, (0 : ℝ) = 1)
      rw [Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_recip hN0]
    · obtain o | o := m
      · rw [Fintype.sum_sum_type]
        refine (?_ : ∑ i : Fin N, (if o = i then 1 - p else 0) +
          ∑ i : Fin N, (if o = i then p else 0) = 1)
        have s1 : ∑ i : Fin N, (if o = i then 1 - p else 0) = 1 - p := by
          rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ o)]
        have s2 : ∑ i : Fin N, (if o = i then p else 0) = p := by
          rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ o)]
        rw [s1, s2]
        linarith only []
      · rw [Fintype.sum_sum_type]
        refine (?_ : ∑ _c : Fin N, (0 : ℝ) +
          ∑ i : Fin N, (if o = i then (1 : ℝ) else 0) = 1)
        rw [Finset.sum_const_zero, zero_add, Finset.sum_ite_eq, if_pos (Finset.mem_univ o)]

theorem familyFree_left (N : ℕ) (e p : ℝ) (i : Fin N) :
    value (familyLaw N e) (familyFree N p) (Sum.inl i) =
      1 / 2 * (1 / (N : ℝ)) + 1 / 2 * (1 - p) := by
  have f0 : familyFree N p none (Sum.inl i) = 1 / (N : ℝ) := rfl
  have f1 : familyFree N p (some (Sum.inl i)) (Sum.inl i) = 1 - p := by
    refine (?_ : (if i = i then 1 - p else 0) = 1 - p)
    exact if_pos rfl
  rw [family_value_left, f0, f1]

theorem familyFree_right (N : ℕ) (e p : ℝ) (i : Fin N) :
    value (familyLaw N e) (familyFree N p) (Sum.inr i) = 1 / 2 * p + (1 / 2 - e) := by
  have f0 : familyFree N p none (Sum.inr i) = 0 := rfl
  have f1 : familyFree N p (some (Sum.inl i)) (Sum.inr i) = p := by
    refine (?_ : (if i = i then p else 0) = p)
    exact if_pos rfl
  have f2 : familyFree N p (some (Sum.inr i)) (Sum.inr i) = 1 := by
    refine (?_ : (if i = i then (1 : ℝ) else 0) = 1)
    exact if_pos rfl
  rw [family_value_right, f0, f1, f2]
  linarith only []

/-- Offer both labels at a shared signal, B_i at its private signal and the A labels
    indexed by T at the erasure. -/
def familyList (N : ℕ) (y : Option (Sum (Fin N) (Fin N))) (T : Finset (Fin N)) :
    Finset (Sum (Fin N) (Fin N)) :=
  Option.elim y (T.image (Sum.inl : Fin N → Sum (Fin N) (Fin N)))
    (Sum.elim
      (fun (o : Fin N) => (insert (Sum.inl o : Sum (Fin N) (Fin N))
        (Singleton.singleton (Sum.inr o) : Finset (Sum (Fin N) (Fin N))) :
          Finset (Sum (Fin N) (Fin N))))
      (fun (o : Fin N) => (Singleton.singleton (Sum.inr o) : Finset (Sum (Fin N) (Fin N)))))

/-- The paid rule of the family, with two uniform distinct A labels at the erasure. -/
theorem family_paid_rule (N : ℕ) (hN : 2 ≤ N) :
    ∃ b : Option (Sum (Fin N) (Fin N)) → Finset (Sum (Fin N) (Fin N)) → ℝ, IsPaid 2 b ∧
      (∀ i : Fin N, (N : ℝ) * incl b none (Sum.inl i) = 2) ∧
      (∀ i : Fin N, incl b (some (Sum.inl i)) (Sum.inl i) = 1) ∧
      (∀ i : Fin N, incl b (some (Sum.inl i)) (Sum.inr i) = 1) ∧
      ∀ i : Fin N, incl b (some (Sum.inr i)) (Sum.inr i) = 1 := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := two_le_real hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith only [hNR]
  have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
  obtain ⟨v, hNv⟩ := exists_quot 1 (N : ℝ) hNpos.ne'
  have hv0 : 0 ≤ v := cancel_le hNpos (by linarith only [hNv])
  have hu : IsFree (fun (_ : Unit) (_ : Fin N) => v) := by
    refine ⟨fun _ _ => hv0, ?_⟩
    intro m
    refine (?_ : ∑ _i : Fin N, v = 1)
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hNv]
  obtain ⟨c, hc, hci⟩ := augment 2 (le_refl 2) (le_trans hN (le_of_eq hcard.symm))
    (fun (_ : Unit) (_ : Fin N) => v) hu
  have hcv : ∀ i : Fin N, (N : ℝ) * incl c () i = 2 := by
    intro i
    have h1 : ((Fintype.card (Fin N) : ℝ) - 1) * incl c () i =
        ((Fintype.card (Fin N) : ℝ) - 1) * v + (((2 : ℕ) : ℝ) - 1) * (1 - v) := hci () i
    have h2 : ((2 : ℕ) : ℝ) = 2 := by simp
    rw [hcard, h2] at h1
    apply mul_left_cancel₀ hN1.ne'
    linarith only [scale_eq (N : ℝ) h1, scale_eq ((N : ℝ) - 2) hNv]
  have hl : ∀ (m : Option (Sum (Fin N) (Fin N))) (T : Finset (Fin N)),
      2 < (familyList N m T).card → c () T = 0 := by
    intro m T hT
    obtain u | q := m
    · have hT' : 2 < (T.image (Sum.inl : Fin N → Sum (Fin N) (Fin N))).card := hT
      have h1 : (T.image (Sum.inl : Fin N → Sum (Fin N) (Fin N))).card ≤ T.card :=
        Finset.card_image_le
      exact hc.2.2 () T (lt_of_lt_of_le hT' h1)
    · obtain o | o := q
      · have hT' : 2 < (insert (Sum.inl o : Sum (Fin N) (Fin N))
            (Singleton.singleton (Sum.inr o) : Finset (Sum (Fin N) (Fin N)))).card := hT
        have h1 : (insert (Sum.inl o : Sum (Fin N) (Fin N))
            (Singleton.singleton (Sum.inr o) : Finset (Sum (Fin N) (Fin N)))).card ≤
            (Singleton.singleton (Sum.inr o) : Finset (Sum (Fin N) (Fin N))).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : (Singleton.singleton (Sum.inr o) : Finset (Sum (Fin N) (Fin N))).card = 1 :=
          Finset.card_singleton _
        exact absurd hT' (by omega)
      · have hT' : 2 < (Singleton.singleton (Sum.inr o) :
            Finset (Sum (Fin N) (Fin N))).card := hT
        have h2 : (Singleton.singleton (Sum.inr o) : Finset (Sum (Fin N) (Fin N))).card = 1 :=
          Finset.card_singleton _
        exact absurd hT' (by omega)
  obtain ⟨b, hb, hbi⟩ := mixed_list 2
    (fun (_ : Option (Sum (Fin N) (Fin N))) (T : Finset (Fin N)) => c () T) (familyList N)
    (fun _ T => hc.1 () T) (fun _ => hc.2.1 ()) hl
  have h0 : ∀ i : Fin N, incl b none (Sum.inl i) = incl c () i := by
    intro i
    refine (hbi none (Sum.inl i)).trans ?_
    refine (?_ : ∑ T : Finset (Fin N), (if (Sum.inl i : Sum (Fin N) (Fin N)) ∈
        T.image (Sum.inl : Fin N → Sum (Fin N) (Fin N)) then c () T else 0) =
      ∑ T : Finset (Fin N), (if i ∈ T then c () T else 0))
    apply Finset.sum_congr rfl
    intro T _
    have hiff : (Sum.inl i : Sum (Fin N) (Fin N)) ∈
        T.image (Sum.inl : Fin N → Sum (Fin N) (Fin N)) ↔ i ∈ T := by
      constructor
      · intro h
        obtain ⟨g, hg, hgi⟩ := Finset.mem_image.mp h
        rw [← Sum.inl.inj hgi]
        exact hg
      · intro h
        exact Finset.mem_image.mpr ⟨i, h, rfl⟩
    by_cases h1 : i ∈ T
    · exact (if_pos (hiff.mpr h1)).trans (if_pos h1).symm
    · exact (if_neg (fun h => h1 (hiff.mp h))).trans (if_neg h1).symm
  have hfull : ∀ (m : Option (Sum (Fin N) (Fin N))) (x : Sum (Fin N) (Fin N)),
      (∀ T : Finset (Fin N), x ∈ familyList N m T) → incl b m x = 1 := by
    intro m x hx
    refine (hbi m x).trans ?_
    refine Eq.trans ?_ (hc.2.1 ())
    apply Finset.sum_congr rfl
    intro T _
    exact if_pos (hx T)
  have m1 : ∀ (i : Fin N) (T : Finset (Fin N)),
      (Sum.inl i : Sum (Fin N) (Fin N)) ∈ familyList N (some (Sum.inl i)) T := by
    intro i T
    refine (?_ : (Sum.inl i : Sum (Fin N) (Fin N)) ∈
      insert (Sum.inl i : Sum (Fin N) (Fin N))
        (Singleton.singleton (Sum.inr i) : Finset (Sum (Fin N) (Fin N))))
    exact Finset.mem_insert_self _ _
  have m2 : ∀ (i : Fin N) (T : Finset (Fin N)),
      (Sum.inr i : Sum (Fin N) (Fin N)) ∈ familyList N (some (Sum.inl i)) T := by
    intro i T
    refine (?_ : (Sum.inr i : Sum (Fin N) (Fin N)) ∈
      insert (Sum.inl i : Sum (Fin N) (Fin N))
        (Singleton.singleton (Sum.inr i) : Finset (Sum (Fin N) (Fin N))))
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have m3 : ∀ (i : Fin N) (T : Finset (Fin N)),
      (Sum.inr i : Sum (Fin N) (Fin N)) ∈ familyList N (some (Sum.inr i)) T := by
    intro i T
    refine (?_ : (Sum.inr i : Sum (Fin N) (Fin N)) ∈
      (Singleton.singleton (Sum.inr i) : Finset (Sum (Fin N) (Fin N))))
    exact Finset.mem_singleton_self _
  refine ⟨b, hb, ?_, fun i => hfull (some (Sum.inl i)) (Sum.inl i) (m1 i),
    fun i => hfull (some (Sum.inl i)) (Sum.inr i) (m2 i),
    fun i => hfull (some (Sum.inr i)) (Sum.inr i) (m3 i)⟩
  intro i
  rw [h0 i]
  exact hcv i

/-- The free minimax value is x = 1/2 - e/2 + 1/(4N), attained with equality everywhere. -/
theorem family_free_value (N : ℕ) (hN : 4 ≤ N) (e : ℝ) (h1 : 1 ≤ 2 * (N : ℝ) * e)
    (h2 : 2 * (N : ℝ) * e ≤ (N : ℝ) - 2) :
    ∃ a : Option (Sum (Fin N) (Fin N)) → Sum (Fin N) (Fin N) → ℝ,
      FreeOpt (familyLaw N e) a ∧ ∀ h : Sum (Fin N) (Fin N),
        4 * (N : ℝ) * value (familyLaw N e) a h = 2 * (N : ℝ) * (1 - e) + 1 := by
  have hNR : (4 : ℝ) ≤ (N : ℝ) := four_le_real hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by linarith only [hNR]
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by linarith only [hNR]
  have he : e ≤ 1 / 2 := cancel_le h2N (by linarith only [h2])
  obtain ⟨p, hp⟩ := exists_quot (2 * (N : ℝ) * e + 1) (2 * (N : ℝ)) h2N.ne'
  have hp0 : 0 ≤ p := cancel_le h2N (by linarith only [hp, h1])
  have hp1 : p ≤ 1 := cancel_le h2N (by linarith only [hp, h2, hNR])
  have val : ∀ h : Sum (Fin N) (Fin N),
      4 * (N : ℝ) * value (familyLaw N e) (familyFree N p) h =
        2 * (N : ℝ) * (1 - e) + 1 := by
    intro h
    obtain i | i := h
    · have gen : ∀ v : ℝ, (N : ℝ) * v = 1 →
          4 * (N : ℝ) * (1 / 2 * v + 1 / 2 * (1 - p)) = 2 * (N : ℝ) * (1 - e) + 1 := by
        intro v hv
        linarith only [hv, hp]
      rw [familyFree_left]
      exact gen _ (mul_recip hNpos.ne')
    · rw [familyFree_right]
      linarith only [hp]
  refine ⟨familyFree N p, ⟨familyFree_isFree N p (by omega) hp0 hp1, ?_⟩, val⟩
  intro a' ha' v hv h
  have s0 := family_free_total N e he a' ha'
  have s1 : (N : ℝ) * v ≤ ∑ i : Fin N, value (familyLaw N e) a' (Sum.inl i) :=
    const_sum_le N v (fun i => value (familyLaw N e) a' (Sum.inl i)) (fun i => hv _)
  have s2 : (N : ℝ) * v ≤ ∑ i : Fin N, value (familyLaw N e) a' (Sum.inr i) :=
    const_sum_le N v (fun i => value (familyLaw N e) a' (Sum.inr i)) (fun i => hv _)
  apply cancel_le h4N
  rw [val h]
  linarith only [s0, s1, s2]

/-- The paid minimax value is y = 1/2 + 1/N, attained with equality on the A labels. -/
theorem family_paid_value (N : ℕ) (hN : 4 ≤ N) (e : ℝ) (h0 : 0 ≤ e)
    (h2 : 2 * (N : ℝ) * e ≤ (N : ℝ) - 2) :
    ∃ b : Option (Sum (Fin N) (Fin N)) → Finset (Sum (Fin N) (Fin N)) → ℝ,
      PaidOpt (familyLaw N e) 2 b ∧
      (∀ i : Fin N, (N : ℝ) * value (familyLaw N e) (incl b) (Sum.inl i) =
        (N : ℝ) * (1 / 2) + 1) ∧
      ∀ i : Fin N, 1 - e ≤ value (familyLaw N e) (incl b) (Sum.inr i) := by
  have hNR : (4 : ℝ) ≤ (N : ℝ) := four_le_real hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  obtain ⟨b, hb, b0, b1, b2, b3⟩ := family_paid_rule N (by omega)
  have vA : ∀ i : Fin N, (N : ℝ) * value (familyLaw N e) (incl b) (Sum.inl i) =
      (N : ℝ) * (1 / 2) + 1 := by
    intro i
    rw [family_value_left, b1 i]
    linarith only [b0 i]
  have vB : ∀ i : Fin N, 1 - e ≤ value (familyLaw N e) (incl b) (Sum.inr i) := by
    intro i
    rw [family_value_right, b2 i, b3 i]
    linarith only [mul_nonneg h0 (incl_nonneg 2 b hb none (Sum.inr i))]
  refine ⟨b, ⟨hb, ?_⟩, vA, vB⟩
  intro b' hb' v hv h
  have s1 := family_paid_left N e b' hb'
  have s2 : (N : ℝ) * v ≤ ∑ i : Fin N, value (familyLaw N e) (incl b') (Sum.inl i) :=
    const_sum_le N v (fun i => value (familyLaw N e) (incl b') (Sum.inl i)) (fun i => hv _)
  have hvN : (N : ℝ) * v ≤ (N : ℝ) * (1 / 2) + 1 := le_trans s2 s1
  obtain i | i := h
  · apply cancel_le hNpos
    rw [vA i]
    exact hvN
  · refine le_trans ?_ (vB i)
    apply cancel_le hNpos
    linarith only [hvN, h2]

/-- The joint rate (2Ne-1)/(N+1) is feasible. -/
theorem family_joint (N : ℕ) (hN : 4 ≤ N) (e : ℝ) (h1 : 1 ≤ 2 * (N : ℝ) * e)
    (h2 : 2 * (N : ℝ) * e ≤ (N : ℝ) - 2) (j : ℝ)
    (hj : ((N : ℝ) + 1) * j = 2 * (N : ℝ) * e - 1) :
    Joint (familyLaw N e) 2 (1 / 2) j := by
  have hNR : (4 : ℝ) ≤ (N : ℝ) := four_le_real hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by linarith only [hNR]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith only [hNR]
  have h0 : 0 ≤ e := cancel_le h2N (by linarith only [h1])
  have he : e ≤ 1 / 2 := cancel_le h2N (by linarith only [h2])
  have hj0 : 0 ≤ j := cancel_le hN1 (by linarith only [hj, h1])
  have hj1 : j < 1 := cancel_lt hN1 (by linarith only [hj, h2])
  have hj2 : j ≤ 2 * e := cancel_le hN1 (by linarith only [hj, h0])
  have h1j : 0 < 1 - j := by linarith only [hj1]
  obtain ⟨p, hp⟩ := exists_quot (2 * e - j) (1 - j) h1j.ne'
  have hp0 : 0 ≤ p := cancel_le h1j (by linarith only [hp, hj2])
  have hp1 : p ≤ 1 := cancel_le h1j (by linarith only [hp, he])
  obtain ⟨b, hb, b0, b1, b2, b3⟩ := family_paid_rule N (by omega)
  refine ⟨hj0, hj1.le, familyFree N p, b, familyFree_isFree N p (by omega) hp0 hp1, hb, ?_⟩
  intro h
  obtain i | i := h
  · have gen : ∀ v w : ℝ, (N : ℝ) * v = 1 → (N : ℝ) * w = 2 →
        1 / 2 ≤ (1 - j) * (1 / 2 * v + 1 / 2 * (1 - p)) + j * (1 / 2 * w + 1 / 2 * 1) := by
      intro v w hv hw
      apply cancel_le hNpos
      linarith only [scale_eq (1 - j) hv, scale_eq j hw, scale_eq (N : ℝ) hp, hj]
    rw [familyFree_left, family_value_left, b1 i]
    exact gen _ _ (mul_recip hNpos.ne') (b0 i)
  · rw [familyFree_right, family_value_right, b2 i, b3 i]
    linarith only [hp, mul_nonneg hj0 (mul_nonneg h0 (incl_nonneg 2 b hb none (Sum.inr i)))]

/-- Exact minimum rates of the 2N-label family at target 1/2, against all competitors and
    all favorable ties. The hypotheses are 1/(2N) ≤ e ≤ 1/2 - 1/N without denominators.
    At the endpoint e = 1/(2N) both rates are zero. -/
theorem family_exact (N : ℕ) (hN : 4 ≤ N) (e : ℝ) (h1 : 1 ≤ 2 * (N : ℝ) * e)
    (h2 : 2 * (N : ℝ) * e ≤ (N : ℝ) - 2) :
    IsLaw (familyLaw N e) ∧ ∃ j s : ℝ,
      IsMinRate (Joint (familyLaw N e) 2 (1 / 2)) j ∧
      IsMinRate (Separate (familyLaw N e) 2 (1 / 2)) s ∧
      ((N : ℝ) + 1) * j = 2 * (N : ℝ) * e - 1 ∧
      (2 * (N : ℝ) * e + 3) * s = 2 * (N : ℝ) * e - 1 := by
  have hNR : (4 : ℝ) ≤ (N : ℝ) := four_le_real hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by linarith only [hNR]
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by linarith only [hNR]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith only [hNR]
  have h0 : 0 ≤ e := cancel_le h2N (by linarith only [h1])
  have he : e ≤ 1 / 2 := cancel_le h2N (by linarith only [h2])
  have hD : 0 < 2 * (N : ℝ) * e + 3 := by linarith only [h1]
  obtain ⟨j, hj⟩ := exists_quot (2 * (N : ℝ) * e - 1) ((N : ℝ) + 1) hN1.ne'
  obtain ⟨s, hs⟩ := exists_quot (2 * (N : ℝ) * e - 1) (2 * (N : ℝ) * e + 3) hD.ne'
  have hs0 : 0 ≤ s := cancel_le hD (by linarith only [hs, h1])
  have hs1 : s ≤ 1 := cancel_le hD (by linarith only [hs])
  obtain ⟨a0, ha0, hav⟩ := family_free_value N hN e h1 h2
  obtain ⟨b0, hb0, hbA, hbB⟩ := family_paid_value N hN e h0 h2
  obtain ⟨x, hx⟩ := exists_quot (2 * (N : ℝ) * (1 - e) + 1) (4 * (N : ℝ)) h4N.ne'
  have hxa : ∀ h : Sum (Fin N) (Fin N), x ≤ value (familyLaw N e) a0 h := fun h =>
    cancel_le h4N (le_of_eq (hx.trans (hav h).symm))
  refine ⟨family_isLaw N e h0 he, j, s, ⟨family_joint N hN e h1 h2 j hj, ?_⟩,
    ⟨?_, ?_⟩, hj, hs⟩
  · intro q hq
    have hq' : Joint (familyLaw N e) 2 (1 / 2) q := hq
    obtain ⟨hq0, hq1, a, b, ha, hb, hab⟩ := hq'
    have s1 := family_free_total N e he a ha
    have s2 := family_paid_total N e he b hb
    have c1 : (N : ℝ) * (1 / 2) ≤
        (1 - q) * ∑ i : Fin N, value (familyLaw N e) a (Sum.inl i) +
          q * ∑ i : Fin N, value (familyLaw N e) (incl b) (Sum.inl i) :=
      mix_sum N (1 / 2) q (fun i => value (familyLaw N e) a (Sum.inl i))
        (fun i => value (familyLaw N e) (incl b) (Sum.inl i)) (fun i => hab _)
    have c2 : (N : ℝ) * (1 / 2) ≤
        (1 - q) * ∑ i : Fin N, value (familyLaw N e) a (Sum.inr i) +
          q * ∑ i : Fin N, value (familyLaw N e) (incl b) (Sum.inr i) :=
      mix_sum N (1 / 2) q (fun i => value (familyLaw N e) a (Sum.inr i))
        (fun i => value (familyLaw N e) (incl b) (Sum.inr i)) (fun i => hab _)
    have m1 := mul_le_mul_of_nonneg_left s1 (sub_nonneg.mpr hq1)
    have m2 := mul_le_mul_of_nonneg_left s2 hq0
    apply cancel_le hN1
    rw [hj]
    linarith only [c1, c2, m1, m2]
  · refine ⟨hs0, hs1, a0, b0, ha0, hb0, ?_⟩
    intro h
    obtain i | i := h
    · apply cancel_le h4N
      linarith only [scale_eq (1 - s) (hav (Sum.inl i)), scale_eq s (hbA i), hs]
    · have m1 := mul_le_mul_of_nonneg_left (hbB i) hs0
      have m2 := mul_le_mul_of_nonneg_left m1 hNpos.le
      have m3 := mul_nonneg hs0 (sub_nonneg.mpr h2)
      apply cancel_le h4N
      linarith only [scale_eq (1 - s) (hav (Sum.inr i)), m2, m3, hs]
  · intro q hq
    have hq' : Separate (familyLaw N e) 2 (1 / 2) q := hq
    obtain ⟨hq0, hq1, a, b, ha, hb, hab⟩ := hq'
    have low : ∀ h : Sum (Fin N) (Fin N), x ≤ value (familyLaw N e) a h :=
      ha.2 a0 ha0.1 x hxa
    have s0 := family_free_total N e he a ha.1
    have s1 : (N : ℝ) * x ≤ ∑ i : Fin N, value (familyLaw N e) a (Sum.inr i) :=
      const_sum_le N x (fun i => value (familyLaw N e) a (Sum.inr i)) (fun i => low _)
    have s2 := family_paid_left N e b hb.1
    have s3 : ∑ i : Fin N, value (familyLaw N e) a (Sum.inl i) ≤
        (N : ℝ) * (1 / 2) * (1 - e) + 1 / 4 := by
      linarith only [s0, s1, hx]
    have c1 : (N : ℝ) * (1 / 2) ≤
        (1 - q) * ∑ i : Fin N, value (familyLaw N e) a (Sum.inl i) +
          q * ∑ i : Fin N, value (familyLaw N e) (incl b) (Sum.inl i) :=
      mix_sum N (1 / 2) q (fun i => value (familyLaw N e) a (Sum.inl i))
        (fun i => value (familyLaw N e) (incl b) (Sum.inl i)) (fun i => hab _)
    have m1 := mul_le_mul_of_nonneg_left s3 (sub_nonneg.mpr hq1)
    have m2 := mul_le_mul_of_nonneg_left s2 hq0
    apply cancel_le hD
    rw [hs]
    linarith only [c1, m1, m2]

/-- The formulas hold for any pair of minimum rates, so s/j = (N+1)/(2Ne+3) when j > 0. -/
theorem family_ratio (N : ℕ) (hN : 4 ≤ N) (e : ℝ) (h1 : 1 ≤ 2 * (N : ℝ) * e)
    (h2 : 2 * (N : ℝ) * e ≤ (N : ℝ) - 2) (j s : ℝ)
    (hJ : IsMinRate (Joint (familyLaw N e) 2 (1 / 2)) j)
    (hS : IsMinRate (Separate (familyLaw N e) 2 (1 / 2)) s) :
    ((N : ℝ) + 1) * j = 2 * (N : ℝ) * e - 1 ∧
    (2 * (N : ℝ) * e + 3) * s = 2 * (N : ℝ) * e - 1 := by
  obtain ⟨hW, j0, s0, hJ0, hS0, hj0, hs0⟩ := family_exact N hN e h1 h2
  rw [min_rate_unique hJ hJ0, min_rate_unique hS hS0]
  exact ⟨hj0, hs0⟩

/-- One-sided limit: as e decreases to 1/(2N), the ratio s/j tends to (N+1)/4 from
    below. The inequalities are multiplied by the positive joint rate j. -/
theorem family_limit (N : ℕ) (hN : 4 ≤ N) (eps : ℝ) (heps : 0 < eps) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e j s : ℝ, 1 < 2 * (N : ℝ) * e → 2 * (N : ℝ) * e < 1 + δ →
      IsMinRate (Joint (familyLaw N e) 2 (1 / 2)) j →
      IsMinRate (Separate (familyLaw N e) 2 (1 / 2)) s →
      0 < j ∧ (((N : ℝ) + 1) / 4 - eps) * j < s ∧ s < ((N : ℝ) + 1) / 4 * j := by
  have hNR : (4 : ℝ) ≤ (N : ℝ) := four_le_real hN
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith only [hNR]
  have hT : (0 : ℝ) < (N : ℝ) + 1 + eps := by linarith only [hNR, heps]
  obtain ⟨δ, hδ⟩ := exists_quot eps ((N : ℝ) + 1 + eps) hT.ne'
  have hδ0 : 0 < δ := cancel_lt hT (by linarith only [hδ, heps])
  have hδ1 : δ ≤ 1 := cancel_le hT (by linarith only [hδ, hN1])
  refine ⟨δ, hδ0, ?_⟩
  intro e j s hlo hhi hJ hS
  obtain ⟨hj, hs⟩ := family_ratio N hN e hlo.le (by linarith only [hhi, hδ1, hNR]) j s hJ hS
  have hw : 0 < 2 * (N : ℝ) * e - 1 := by linarith only [hlo]
  have hD : 0 < 2 * (N : ℝ) * e + 3 := by linarith only [hlo]
  have hj0 : 0 < j := cancel_lt hN1 (by linarith only [hj, hw])
  have a1 : 2 * (N : ℝ) * e - 1 ≤ δ := by linarith only [hhi]
  have a2 := mul_le_mul_of_nonneg_left a1 hN1.le
  have a3 := mul_pos heps hδ0
  have a4 : ((N : ℝ) + 1) * (2 * (N : ℝ) * e - 1) ≤ eps := by linarith only [a2, a3, hδ]
  have a5 := mul_le_mul_of_nonneg_right a4 hj0.le
  have a6 := mul_pos heps hj0
  have a7 := mul_pos a6 hw
  have a8 := mul_pos hw hw
  refine ⟨hj0, ?_, ?_⟩
  · apply cancel_lt hD
    linarith only [hs, hj, a5, a6, a7]
  · apply cancel_lt hD
    linarith only [hs, scale_eq (2 * (N : ℝ) * e + 3) hj, a8]

/-- K = 8 (N = 4), e = 3/16, t = 1/2: exact rates 1/10 and 1/9, ratio 10/9. -/
theorem family_certificate_eight :
    IsMinRate (Joint (familyLaw 4 (3 / 16)) 2 (1 / 2)) (1 / 10) ∧
    IsMinRate (Separate (familyLaw 4 (3 / 16)) 2 (1 / 2)) (1 / 9) := by
  have e1 : 2 * ((4 : ℕ) : ℝ) * (3 / 16) = 3 / 2 := by norm_num
  have e2 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
  obtain ⟨hW, j, s, hJ, hS, hj, hs⟩ := family_exact 4 (le_refl 4) (3 / 16)
    (by norm_num) (by norm_num)
  rw [e1, e2] at hj
  rw [e1] at hs
  have ej : j = 1 / 10 := by linarith only [hj]
  have es : s = 1 / 9 := by linarith only [hs]
  rw [ej] at hJ
  rw [es] at hS
  exact ⟨hJ, hS⟩

/-- K = 10 (N = 5), e = 3/20, t = 1/2: exact rates 1/12 and 1/9, ratio 4/3. -/
theorem family_certificate_ten :
    IsMinRate (Joint (familyLaw 5 (3 / 20)) 2 (1 / 2)) (1 / 12) ∧
    IsMinRate (Separate (familyLaw 5 (3 / 20)) 2 (1 / 2)) (1 / 9) := by
  have e1 : 2 * ((5 : ℕ) : ℝ) * (3 / 20) = 3 / 2 := by norm_num
  have e2 : ((5 : ℕ) : ℝ) + 1 = 6 := by norm_num
  obtain ⟨hW, j, s, hJ, hS, hj, hs⟩ := family_exact 5 (by omega) (3 / 20)
    (by norm_num) (by norm_num)
  rw [e1, e2] at hj
  rw [e1] at hs
  have ej : j = 1 / 12 := by linarith only [hj]
  have es : s = 1 / 9 := by linarith only [hs]
  rw [ej] at hJ
  rw [es] at hS
  exact ⟨hJ, hS⟩

end LabelCountPrice
namespace LabelCountPrice

/-- Conditional frontier, upper half. Let U = 1 + (k-1) j. If X is either t / U or
    (t - j) / (1 - j), and Y is the paid guarantee built from the joint policy, then the
    separate minimum satisfies s (Y - X) ≤ t - X. The larger of the two values of X is
    one of them, so the bound holds with X = max (t / U) ((t - j) / (1 - j)). -/
theorem frontier_upper {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (hk : 2 ≤ k) (hK : k ≤ Fintype.card H)
    (t j s X Y : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (hJ : Joint P k t j) (hj1 : j < 1)
    (hs : IsMinRate (Separate P k t) s)
    (hX : (1 + ((k : ℝ) - 1) * j) * X = t ∨ (1 - j) * X = t - j)
    (hY : ((Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j) * Y =
      (1 - j) * ((k : ℝ) - 1) + ((Fintype.card H : ℝ) - k) * t) :
    s * (Y - X) ≤ t - X := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hKr : (k : ℝ) ≤ (Fintype.card H : ℝ) := cast_le_real hK
  have hj0 : 0 ≤ j := hJ.1
  have hd : 0 < 1 - j := by linarith
  have hkj : 0 ≤ ((k : ℝ) - 1) * j := mul_nonneg (by linarith) hj0
  have hU : 0 < 1 + ((k : ℝ) - 1) * j := by linarith
  have hkd : 0 < ((k : ℝ) - 1) * (1 - j) := mul_pos (by linarith) hd
  have hD : 0 < (Fintype.card H : ℝ) - 1 - ((k : ℝ) - 1) * j := by linarith
  have hsep : Separate P k t s := hs.1
  obtain ⟨_, _, a, b, ha, hb, _⟩ := hsep
  have hXa : ∀ h : H, X ≤ value P a h := by
    intro h
    rcases hX with e | e
    · have h2 := free_success_lower P hP k hk t j hJ a ha h
      exact cancel_le hU (e.le.trans h2)
    · have h2 := joint_lower P hP k t j hJ a ha h
      apply cancel_le hd
      linarith
  have hYb : ∀ h : H, Y ≤ value P (incl b) h := by
    obtain ⟨b', hb', hv⟩ := paid_value_of_joint P hP k hk hK t j hJ hj1 Y hY
    exact fun h => hb.2 b' hb' Y hv h
  have hXt : X ≤ t := by
    rcases hX with e | e
    · have h2 : 0 ≤ (((k : ℝ) - 1) * j) * t := mul_nonneg hkj h0
      apply cancel_le hU
      linarith
    · have h2 : 0 ≤ j * (1 - t) := mul_nonneg hj0 (by linarith)
      apply cancel_le hd
      linarith
  have htY : t ≤ Y := by
    have h2 : 0 ≤ (((k : ℝ) - 1) * (1 - j)) * (1 - t) :=
      mul_nonneg hkd.le (by linarith)
    apply cancel_le hD
    linarith
  rcases eq_or_lt_of_le (hXt.trans htY) with e | e
  · have h2 : Y - X = 0 := by linarith
    rw [h2, mul_zero]
    linarith
  · have hg : 0 < Y - X := by linarith
    obtain ⟨q, hq⟩ := exists_quot (t - X) (Y - X) hg.ne'
    have hq0 : 0 ≤ q := by
      apply cancel_le hg
      linarith
    have hq1 : q ≤ 1 := by
      apply cancel_le hg
      linarith
    have hmain : ∀ h : H, t ≤ (1 - q) * value P a h + q * value P (incl b) h := by
      intro h
      have h2 : 0 ≤ (1 - q) * (value P a h - X) :=
        mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr (hXa h))
      have h3 : 0 ≤ q * (value P (incl b) h - Y) :=
        mul_nonneg hq0 (sub_nonneg.mpr (hYb h))
      linarith
    have hfeas : Separate P k t q := ⟨hq0, hq1, a, b, ha, hb, hmain⟩
    have hle : s ≤ q := hs.2 q hfeas
    have h4 : 0 ≤ (q - s) * (Y - X) := mul_nonneg (sub_nonneg.mpr hle) hg.le
    linarith

/-! Frontier necessity: uniform guessing with random augmentation -/

theorem value_const {H M : Type} [Fintype M] (P : H → M → ℝ) (hP : IsLaw P)
    (r : M → H → ℝ) (h : H) (c : ℝ) (hr : ∀ m, r m h = c) : value P r h = c := by
  unfold value
  have e : ∀ m ∈ (Finset.univ : Finset M), P h m * r m h = P h m * c := by
    intro m _
    rw [hr m]
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, hP.2 h, one_mul]

/-- Uniform guesses and their augmented lists reach any target t ≤ (1 + (k-1) r) / K. -/
theorem uniform_rate {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (hk : 2 ≤ k) (hK : k ≤ Fintype.card H)
    (t r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (ht : (Fintype.card H : ℝ) * t ≤ 1 + ((k : ℝ) - 1) * r) : Joint P k t r := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hKr : (k : ℝ) ≤ (Fintype.card H : ℝ) := cast_le_real hK
  have hKp : (0 : ℝ) < (Fintype.card H : ℝ) := by linarith
  have hd : (0 : ℝ) < (Fintype.card H : ℝ) - 1 := by linarith
  obtain ⟨u, hu⟩ := exists_quot 1 (Fintype.card H : ℝ) hKp.ne'
  have hu0 : 0 ≤ u := by
    apply cancel_le hKp
    linarith
  have hsum : ∑ _h : H, u = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hu
  have ha : IsFree (fun (_ : M) (_ : H) => u) := ⟨fun _ _ => hu0, fun _ => hsum⟩
  obtain ⟨c, hc, hinc⟩ := augment k hk hK (fun (_ : M) (_ : H) => u) ha
  have hval : ∀ (m : M) (h : H), incl c m h = (k : ℝ) * u := by
    intro m h
    have h2 : ((Fintype.card H : ℝ) - 1) * incl c m h =
        ((Fintype.card H : ℝ) - 1) * u + ((k : ℝ) - 1) * (1 - u) := hinc m h
    have h3 := scale_eq (k : ℝ) hu
    have h4 : ((Fintype.card H : ℝ) - 1) * incl c m h =
        ((Fintype.card H : ℝ) - 1) * ((k : ℝ) * u) := by linarith
    exact le_antisymm (cancel_le hd h4.le) (cancel_le hd h4.ge)
  refine ⟨h0, h1, fun (_ : M) (_ : H) => u, c, ha, hc, ?_⟩
  intro h
  have e1 : value P (fun (_ : M) (_ : H) => u) h = u :=
    value_const P hP (fun (_ : M) (_ : H) => u) h u (fun _ => rfl)
  have e2 : value P (incl c) h = (k : ℝ) * u :=
    value_const P hP (incl c) h ((k : ℝ) * u) (fun m => hval m h)
  rw [e1, e2]
  apply cancel_le hKp
  have h5 := scale_eq r hu
  have h6 := scale_eq (r * (k : ℝ)) hu
  linarith

/-- Conditional frontier, necessary condition: a positive joint minimum j forces
    U / K ≤ t with U = 1 + (k-1) j. -/
theorem frontier_necessity {H M : Type} [Fintype H] [DecidableEq H] [Fintype M]
    (P : H → M → ℝ) (hP : IsLaw P) (k : ℕ) (hk : 2 ≤ k) (hK : k ≤ Fintype.card H)
    (t j : ℝ) (hj : IsMinRate (Joint P k t) j) (hpos : 0 < j) :
    1 + ((k : ℝ) - 1) * j ≤ (Fintype.card H : ℝ) * t := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hJ : Joint P k t j := hj.1
  have hj1 : j ≤ 1 := hJ.2.1
  refine not_lt.mp (fun hlt => ?_)
  obtain ⟨q, hq⟩ := exists_quot ((Fintype.card H : ℝ) * t - 1) ((k : ℝ) - 1) hk1.ne'
  have hqj : q < j := by
    apply cancel_lt hk1
    linarith
  rcases le_total q 0 with h | h
  · have h2 : 0 ≤ ((k : ℝ) - 1) * (0 - q) := mul_nonneg hk1.le (by linarith)
    have hf : Joint P k t 0 :=
      uniform_rate P hP k hk hK t 0 le_rfl zero_le_one (by linarith)
    have h3 : j ≤ 0 := hj.2 0 hf
    linarith
  · have hf : Joint P k t q :=
      uniform_rate P hP k hk hK t q h (by linarith) (by linarith)
    have h3 : j ≤ q := hj.2 q hf
    linarith

/-! Low-target attainment. There are k core labels with a common law and L outer labels.
    The null symbol has core probability c and each other symbol has core probability d.
    Outer label i emits its own symbol with probability t and otherwise follows the core
    law scaled by v. -/

theorem sum_opt {L : ℕ} (f : Option (Fin L) → ℝ) :
    ∑ m : Option (Fin L), f m = f none + ∑ o : Fin L, f (some o) := by
  first
    | exact Fintype.sum_option f
    | simp

theorem sum_split {k L : ℕ} (f : Sum (Fin k) (Fin L) → ℝ) :
    ∑ x : Sum (Fin k) (Fin L), f x =
      ∑ g : Fin k, f (Sum.inl g) + ∑ i : Fin L, f (Sum.inr i) := by
  first
    | exact Fintype.sum_sum_type f
    | simp

noncomputable def lowLaw (k L : ℕ) (c d t v : ℝ) (x : Sum (Fin k) (Fin L))
    (y : Option (Fin L)) : ℝ :=
  Sum.elim (fun (_ : Fin k) => Option.elim y c (fun (_ : Fin L) => d))
    (fun (i : Fin L) => Option.elim y (v * c)
      (fun (o : Fin L) => v * d + (if i = o then t - v * d else 0))) x

theorem low_value_core (k L : ℕ) (c d t v : ℝ)
    (r : Option (Fin L) → Sum (Fin k) (Fin L) → ℝ) (g : Fin k) :
    value (lowLaw k L c d t v) r (Sum.inl g) =
      c * r none (Sum.inl g) + d * ∑ o : Fin L, r (some o) (Sum.inl g) := by
  unfold value
  rw [sum_opt]
  have e : ∀ o ∈ (Finset.univ : Finset (Fin L)),
      lowLaw k L c d t v (Sum.inl g) (some o) * r (some o) (Sum.inl g) =
        d * r (some o) (Sum.inl g) := fun _ _ => rfl
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  rfl

theorem low_value_outer (k L : ℕ) (c d t v : ℝ)
    (r : Option (Fin L) → Sum (Fin k) (Fin L) → ℝ) (i : Fin L) :
    value (lowLaw k L c d t v) r (Sum.inr i) =
      v * c * r none (Sum.inr i) + (v * d * ∑ o : Fin L, r (some o) (Sum.inr i) +
        (t - v * d) * r (some i) (Sum.inr i)) := by
  unfold value
  rw [sum_opt]
  have e : ∀ o ∈ (Finset.univ : Finset (Fin L)),
      lowLaw k L c d t v (Sum.inr i) (some o) * r (some o) (Sum.inr i) =
        v * d * r (some o) (Sum.inr i) +
          (if i = o then t - v * d else 0) * r (some o) (Sum.inr i) := by
    intro o _
    show (v * d + (if i = o then t - v * d else 0)) * r (some o) (Sum.inr i) = _
    exact add_mul _ _ _
  have e2 : ∑ o : Fin L, (if i = o then t - v * d else 0) * r (some o) (Sum.inr i) =
      (t - v * d) * r (some i) (Sum.inr i) :=
    sum_own (t - v * d) (fun o => r (some o) (Sum.inr i)) i
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, e2]
  rfl

theorem low_isLaw (k L : ℕ) (c d t v : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hvd : v * d ≤ t) (hn : c + (L : ℝ) * d = 1) (hvn : v * (1 - d) = 1 - t) :
    IsLaw (lowLaw k L c d t v) := by
  refine ⟨?_, ?_⟩
  · intro x y
    rcases x with g | i
    · rcases y with _ | o
      · exact hc
      · exact hd
    · rcases y with _ | o
      · exact mul_nonneg hv hc
      · show 0 ≤ v * d + (if i = o then t - v * d else 0)
        exact add_nonneg (mul_nonneg hv hd) (ite_zero_nonneg _ (by linarith))
  · intro x
    have e1 : ∑ _o : Fin L, (1 : ℝ) = (L : ℝ) := by simp
    have e2 : value (lowLaw k L c d t v) (fun _ _ => (1 : ℝ)) x =
        ∑ m : Option (Fin L), lowLaw k L c d t v x m := by
      unfold value
      exact Finset.sum_congr rfl (fun m _ => mul_one _)
    refine e2.symm.trans ?_
    rcases x with g | i
    · have h : value (lowLaw k L c d t v) (fun _ _ => (1 : ℝ)) (Sum.inl g) =
          c * 1 + d * ∑ _o : Fin L, (1 : ℝ) :=
        low_value_core k L c d t v (fun _ _ => (1 : ℝ)) g
      rw [h, e1]
      linarith
    · have h : value (lowLaw k L c d t v) (fun _ _ => (1 : ℝ)) (Sum.inr i) =
          v * c * 1 + (v * d * ∑ _o : Fin L, (1 : ℝ) + (t - v * d) * 1) :=
        low_value_outer k L c d t v (fun _ _ => (1 : ℝ)) i
      have h2 := scale_eq v hn
      rw [h, e1]
      linarith

theorem low_sum_core (k L : ℕ) (c d t v : ℝ)
    (r : Option (Fin L) → Sum (Fin k) (Fin L) → ℝ) :
    ∑ g : Fin k, value (lowLaw k L c d t v) r (Sum.inl g) =
      c * ∑ g : Fin k, r none (Sum.inl g) +
        d * ∑ o : Fin L, ∑ g : Fin k, r (some o) (Sum.inl g) := by
  have e : ∀ g ∈ (Finset.univ : Finset (Fin k)),
      value (lowLaw k L c d t v) r (Sum.inl g) =
        c * r none (Sum.inl g) + d * ∑ o : Fin L, r (some o) (Sum.inl g) :=
    fun g _ => low_value_core k L c d t v r g
  have e3 : ∑ g : Fin k, ∑ o : Fin L, r (some o) (Sum.inl g) =
      ∑ o : Fin L, ∑ g : Fin k, r (some o) (Sum.inl g) := Finset.sum_comm
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e3]

theorem low_sum_outer (k L : ℕ) (c d t v : ℝ)
    (r : Option (Fin L) → Sum (Fin k) (Fin L) → ℝ) :
    ∑ i : Fin L, value (lowLaw k L c d t v) r (Sum.inr i) =
      v * c * ∑ i : Fin L, r none (Sum.inr i) +
        (v * d * ∑ o : Fin L, ∑ i : Fin L, r (some o) (Sum.inr i) +
          (t - v * d) * ∑ i : Fin L, r (some i) (Sum.inr i)) := by
  have e : ∀ i ∈ (Finset.univ : Finset (Fin L)),
      value (lowLaw k L c d t v) r (Sum.inr i) =
        v * c * r none (Sum.inr i) + (v * d * ∑ o : Fin L, r (some o) (Sum.inr i) +
          (t - v * d) * r (some i) (Sum.inr i)) :=
    fun i _ => low_value_outer k L c d t v r i
  have e3 : ∑ i : Fin L, ∑ o : Fin L, r (some o) (Sum.inr i) =
      ∑ o : Fin L, ∑ i : Fin L, r (some o) (Sum.inr i) := Finset.sum_comm
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, e3]

theorem low_free_arith (c d t v n A B S R W : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hvd : v * d ≤ t) (hn : c + n * d = 1) (h0 : A + B = 1) (hSR : S + R = n)
    (hB : 0 ≤ B) (hW : W ≤ R) :
    t * (c * A + d * S) + d * (v * c * B + (v * d * R + (t - v * d) * W)) ≤ t := by
  have p1 : 0 ≤ c * (t - v * d) * B := mul_nonneg (mul_nonneg hc (by linarith)) hB
  have p2 : 0 ≤ d * (t - v * d) * (R - W) :=
    mul_nonneg (mul_nonneg hd (by linarith)) (by linarith)
  have q1 := scale_eq (t * c) h0
  have q2 := scale_eq (t * d) hSR
  have q3 := scale_eq t hn
  linarith

theorem low_paid_arith (c d t v n m A B S R W : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hvd : v * d ≤ t) (hn : c + n * d = 1) (h0 : A + B ≤ m) (hSR : S + R ≤ n * m)
    (hW : W ≤ n) :
    v * (c * A + d * S) + (v * c * B + (v * d * R + (t - v * d) * W)) ≤
      v * m + n * (t - v * d) := by
  have p1 : 0 ≤ v * c * (m - (A + B)) := mul_nonneg (mul_nonneg hv hc) (by linarith)
  have p2 : 0 ≤ v * d * (n * m - (S + R)) := mul_nonneg (mul_nonneg hv hd) (by linarith)
  have p3 : 0 ≤ (t - v * d) * (n - W) := mul_nonneg (by linarith) (by linarith)
  have q1 := scale_eq (v * m) hn
  linarith

/-- Prior with weight t on core labels and weight d on outer labels, free side. -/
theorem low_free_total (k L : ℕ) (c d t v : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hvd : v * d ≤ t) (hn : c + (L : ℝ) * d = 1)
    (a : Option (Fin L) → Sum (Fin k) (Fin L) → ℝ) (ha : IsFree a) :
    t * ∑ g : Fin k, value (lowLaw k L c d t v) a (Sum.inl g) +
      d * ∑ i : Fin L, value (lowLaw k L c d t v) a (Sum.inr i) ≤ t := by
  have hs : ∀ m : Option (Fin L),
      ∑ g : Fin k, a m (Sum.inl g) + ∑ i : Fin L, a m (Sum.inr i) = 1 :=
    fun m => (sum_split (a m)).symm.trans (ha.2 m)
  have e : ∀ o ∈ (Finset.univ : Finset (Fin L)),
      ∑ g : Fin k, a (some o) (Sum.inl g) + ∑ i : Fin L, a (some o) (Sum.inr i) = (1 : ℝ) :=
    fun o _ => hs (some o)
  have hSR : ∑ o : Fin L, ∑ g : Fin k, a (some o) (Sum.inl g) +
      ∑ o : Fin L, ∑ i : Fin L, a (some o) (Sum.inr i) = (L : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl e]
    simp
  have hB : 0 ≤ ∑ i : Fin L, a none (Sum.inr i) :=
    Finset.sum_nonneg (fun i _ => ha.1 none (Sum.inr i))
  have hW : ∑ i : Fin L, a (some i) (Sum.inr i) ≤
      ∑ o : Fin L, ∑ i : Fin L, a (some o) (Sum.inr i) :=
    Finset.sum_le_sum (fun o _ =>
      term_le_sum (fun i => a (some o) (Sum.inr i)) (fun i => ha.1 (some o) (Sum.inr i)) o)
  rw [low_sum_core, low_sum_outer]
  exact low_free_arith c d t v (L : ℝ) _ _ _ _ _ hc hd hvd hn (hs none) hSR hB hW

/-- Prior with weight v on core labels and weight 1 on outer labels, paid side. -/
theorem low_paid_total (k L : ℕ) (c d t v : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hvd : v * d ≤ t) (hn : c + (L : ℝ) * d = 1)
    (b : Option (Fin L) → Finset (Sum (Fin k) (Fin L)) → ℝ) (hb : IsPaid k b) :
    v * ∑ g : Fin k, value (lowLaw k L c d t v) (incl b) (Sum.inl g) +
      ∑ i : Fin L, value (lowLaw k L c d t v) (incl b) (Sum.inr i) ≤
      v * (k : ℝ) + (L : ℝ) * (t - v * d) := by
  have hs : ∀ m : Option (Fin L),
      ∑ g : Fin k, incl b m (Sum.inl g) + ∑ i : Fin L, incl b m (Sum.inr i) ≤ (k : ℝ) :=
    fun m => (sum_split (incl b m)).symm.le.trans (budget k b hb m)
  have hSR : ∑ o : Fin L, ∑ g : Fin k, incl b (some o) (Sum.inl g) +
      ∑ o : Fin L, ∑ i : Fin L, incl b (some o) (Sum.inr i) ≤ (L : ℝ) * (k : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact sum_le_const L (k : ℝ) _ (fun o => hs (some o))
  have hW : ∑ i : Fin L, incl b (some i) (Sum.inr i) ≤ (L : ℝ) := by
    have h : ∑ i : Fin L, incl b (some i) (Sum.inr i) ≤ (L : ℝ) * 1 :=
      sum_le_const L 1 _ (fun i => incl_le_one k b hb (some i) (Sum.inr i))
    linarith
  rw [low_sum_core, low_sum_outer]
  exact low_paid_arith c d t v (L : ℝ) (k : ℝ) _ _ _ _ _ hc hd hv hvd hn (hs none) hSR hW

/-- Free guarantees are at most X = t / U, and a rule with guarantee X has average core
    success at most X. -/
theorem low_free_cap (k L : ℕ) (c d t v U X : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : 0 < t)
    (hvd : v * d ≤ t) (hn : c + (L : ℝ) * d = 1) (hU0 : 0 < U)
    (hU : (k : ℝ) * t + (L : ℝ) * d = U) (hX : U * X = t)
    (a : Option (Fin L) → Sum (Fin k) (Fin L) → ℝ) (ha : IsFree a) :
    (∀ w : ℝ, (∀ x, w ≤ value (lowLaw k L c d t v) a x) → w ≤ X) ∧
    ((∀ x, X ≤ value (lowLaw k L c d t v) a x) →
      ∑ g : Fin k, value (lowLaw k L c d t v) a (Sum.inl g) ≤ (k : ℝ) * X) := by
  have hT := low_free_total k L c d t v hc hd hvd hn a ha
  refine ⟨?_, ?_⟩
  · intro w hw
    have h1 : (k : ℝ) * w ≤ ∑ g : Fin k, value (lowLaw k L c d t v) a (Sum.inl g) :=
      const_sum_le k w _ (fun g => hw (Sum.inl g))
    have h2 : (L : ℝ) * w ≤ ∑ i : Fin L, value (lowLaw k L c d t v) a (Sum.inr i) :=
      const_sum_le L w _ (fun i => hw (Sum.inr i))
    have p1 := mul_nonneg ht.le (sub_nonneg.mpr h1)
    have p2 := mul_nonneg hd (sub_nonneg.mpr h2)
    have q1 := scale_eq w hU
    apply cancel_le hU0
    linarith
  · intro hx
    have h2 : (L : ℝ) * X ≤ ∑ i : Fin L, value (lowLaw k L c d t v) a (Sum.inr i) :=
      const_sum_le L X _ (fun i => hx (Sum.inr i))
    have p2 := mul_nonneg hd (sub_nonneg.mpr h2)
    have q1 := scale_eq X hU
    apply cancel_le ht
    linarith

/-- Paid guarantees are at most Y, and a rule with guarantee Y has average core success
    at most Y. -/
theorem low_paid_cap (k L : ℕ) (c d t v Y : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hv : 0 < v)
    (hvd : v * d ≤ t) (hn : c + (L : ℝ) * d = 1) (hV : 0 < v * (k : ℝ) + (L : ℝ))
    (hY : (v * (k : ℝ) + (L : ℝ)) * Y = v * (k : ℝ) + (L : ℝ) * (t - v * d))
    (b : Option (Fin L) → Finset (Sum (Fin k) (Fin L)) → ℝ) (hb : IsPaid k b) :
    (∀ w : ℝ, (∀ x, w ≤ value (lowLaw k L c d t v) (incl b) x) → w ≤ Y) ∧
    ((∀ x, Y ≤ value (lowLaw k L c d t v) (incl b) x) →
      ∑ g : Fin k, value (lowLaw k L c d t v) (incl b) (Sum.inl g) ≤ (k : ℝ) * Y) := by
  have hT := low_paid_total k L c d t v hc hd hv.le hvd hn b hb
  refine ⟨?_, ?_⟩
  · intro w hw
    have h1 : (k : ℝ) * w ≤ ∑ g : Fin k, value (lowLaw k L c d t v) (incl b) (Sum.inl g) :=
      const_sum_le k w _ (fun g => hw (Sum.inl g))
    have h2 : (L : ℝ) * w ≤ ∑ i : Fin L, value (lowLaw k L c d t v) (incl b) (Sum.inr i) :=
      const_sum_le L w _ (fun i => hw (Sum.inr i))
    have p1 := mul_nonneg hv.le (sub_nonneg.mpr h1)
    apply cancel_le hV
    linarith
  · intro hx
    have h2 : (L : ℝ) * Y ≤ ∑ i : Fin L, value (lowLaw k L c d t v) (incl b) (Sum.inr i) :=
      const_sum_le L Y _ (fun i => hx (Sum.inr i))
    apply cancel_le hv
    linarith

/-- All core labels at the null symbol. At symbol o, the owner and every core label
    except i. -/
def lowList (k L : ℕ) (y : Option (Fin L)) (i : Fin k) : Finset (Sum (Fin k) (Fin L)) :=
  Option.elim y (Finset.univ.image (Sum.inl : Fin k → Sum (Fin k) (Fin L)))
    (fun (o : Fin L) => insert (Sum.inr o : Sum (Fin k) (Fin L))
      (((Finset.univ : Finset (Fin k)).erase i).image
        (Sum.inl : Fin k → Sum (Fin k) (Fin L))))

theorem lowList_none (k L : ℕ) (i : Fin k) :
    lowList k L none i =
      (Finset.univ : Finset (Fin k)).image (Sum.inl : Fin k → Sum (Fin k) (Fin L)) := rfl

theorem lowList_some (k L : ℕ) (o : Fin L) (i : Fin k) :
    lowList k L (some o) i = insert (Sum.inr o : Sum (Fin k) (Fin L))
      (((Finset.univ : Finset (Fin k)).erase i).image
        (Sum.inl : Fin k → Sum (Fin k) (Fin L))) := rfl

theorem lowList_card (k L : ℕ) (hk : 2 ≤ k) (m : Option (Fin L)) (i : Fin k) :
    (lowList k L m i).card ≤ k := by
  rcases m with _ | o
  · have h : (Finset.univ : Finset (Fin k)).card = k := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [lowList_none]
    exact le_trans Finset.card_image_le h.le
  · have h : ((Finset.univ : Finset (Fin k)).erase i).card + 1 ≤ k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    rw [lowList_some]
    exact le_trans (Finset.card_insert_le _ _)
      (le_trans (Nat.add_le_add_right Finset.card_image_le 1) h)

theorem low_paid_rule (k L : ℕ) (hk : 2 ≤ k) :
    ∃ b : Option (Fin L) → Finset (Sum (Fin k) (Fin L)) → ℝ, IsPaid k b ∧
      (∀ g : Fin k, 1 ≤ incl b none (Sum.inl g)) ∧
      (∀ (o : Fin L) (g : Fin k), (k : ℝ) - 1 ≤ (k : ℝ) * incl b (some o) (Sum.inl g)) ∧
      ∀ o : Fin L, 1 ≤ incl b (some o) (Sum.inr o) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hkp : (0 : ℝ) < (k : ℝ) := by linarith
  obtain ⟨u, hu⟩ := exists_quot 1 (k : ℝ) hkp.ne'
  have hu0 : 0 ≤ u := by
    apply cancel_le hkp
    linarith
  have hsum : ∑ _i : Fin k, u = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hu
  obtain ⟨b, hb, hincl⟩ := mixed_list k (fun (_ : Option (Fin L)) (_ : Fin k) => u)
    (lowList k L) (fun _ _ => hu0) (fun _ => hsum)
    (fun m i h => absurd h (not_lt.mpr (lowList_card k L hk m i)))
  have hinc : ∀ (m : Option (Fin L)) (x : Sum (Fin k) (Fin L)),
      incl b m x = ∑ i : Fin k, (if x ∈ lowList k L m i then u else 0) :=
    fun m x => hincl m x
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · intro g
    have e : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (if (Sum.inl g : Sum (Fin k) (Fin L)) ∈ lowList k L none i then u else 0) = u := by
      intro i _
      have hm : (Sum.inl g : Sum (Fin k) (Fin L)) ∈ lowList k L none i := by
        rw [lowList_none]
        exact Finset.mem_image_of_mem (Sum.inl : Fin k → Sum (Fin k) (Fin L))
          (Finset.mem_univ g)
      exact if_pos hm
    have h1 : incl b none (Sum.inl g) = 1 :=
      (hinc none (Sum.inl g)).trans ((Finset.sum_congr rfl e).trans hsum)
    exact h1.ge
  · intro o g
    have e : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        u ≤ (if (Sum.inl g : Sum (Fin k) (Fin L)) ∈ lowList k L (some o) i then u else 0) +
          (if g = i then u else 0) * 1 := by
      intro i _
      by_cases hi : g = i
      · have e1 : (if g = i then u else 0) = u := if_pos hi
        have e2 : 0 ≤ (if (Sum.inl g : Sum (Fin k) (Fin L)) ∈ lowList k L (some o) i
            then u else 0) := ite_zero_nonneg _ hu0
        linarith
      · have e1 : 0 ≤ (if g = i then u else 0) := ite_zero_nonneg _ hu0
        have hm : (Sum.inl g : Sum (Fin k) (Fin L)) ∈ lowList k L (some o) i := by
          rw [lowList_some]
          exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem (Sum.inl : Fin k → Sum (Fin k) (Fin L))
              (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ g⟩))
        have e2 : (if (Sum.inl g : Sum (Fin k) (Fin L)) ∈ lowList k L (some o) i
            then u else 0) = u := if_pos hm
        linarith
    have h1 : ∑ _i : Fin k, u ≤ ∑ i : Fin k,
        ((if (Sum.inl g : Sum (Fin k) (Fin L)) ∈ lowList k L (some o) i then u else 0) +
          (if g = i then u else 0) * 1) := Finset.sum_le_sum e
    have h2 : ∑ i : Fin k, (if g = i then u else 0) * 1 = u * 1 :=
      sum_own u (fun _ => 1) g
    rw [hsum, Finset.sum_add_distrib, h2, ← hinc (some o) (Sum.inl g)] at h1
    have h3 := mul_nonneg hkp.le (sub_nonneg.mpr h1)
    linarith
  · intro o
    have e : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (if (Sum.inr o : Sum (Fin k) (Fin L)) ∈ lowList k L (some o) i then u else 0) = u := by
      intro i _
      have hm : (Sum.inr o : Sum (Fin k) (Fin L)) ∈ lowList k L (some o) i := by
        rw [lowList_some]
        exact Finset.mem_insert_self _ _
      exact if_pos hm
    have h1 : incl b (some o) (Sum.inr o) = 1 :=
      (hinc (some o) (Sum.inr o)).trans ((Finset.sum_congr rfl e).trans hsum)
    exact h1.ge

theorem low_outer_ge (k L : ℕ) (c d t v : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hvd : v * d ≤ t) (r : Option (Fin L) → Sum (Fin k) (Fin L) → ℝ)
    (hr : ∀ m x, 0 ≤ r m x) (i : Fin L) (h1 : 1 ≤ r (some i) (Sum.inr i)) :
    t ≤ value (lowLaw k L c d t v) r (Sum.inr i) := by
  have h2 : r (some i) (Sum.inr i) ≤ ∑ o : Fin L, r (some o) (Sum.inr i) :=
    term_le_sum (fun o => r (some o) (Sum.inr i)) (fun o => hr (some o) (Sum.inr i)) i
  have h3 : 0 ≤ v * c * r none (Sum.inr i) :=
    mul_nonneg (mul_nonneg hv hc) (hr none (Sum.inr i))
  have h4 : 0 ≤ v * d * (∑ o : Fin L, r (some o) (Sum.inr i) - 1) :=
    mul_nonneg (mul_nonneg hv hd) (by linarith)
  have h5 : 0 ≤ (t - v * d) * (r (some i) (Sum.inr i) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  rw [low_value_outer]
  linarith

theorem low_joint (k L : ℕ) (hk : 2 ≤ k) (c d t v j : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hv : 0 ≤ v) (hvd : v * d ≤ t) (hn : c + (L : ℝ) * d = 1) (hj0 : 0 ≤ j) (hj1 : j ≤ 1)
    (hct : c + ((k : ℝ) - 1) * j = (k : ℝ) * t) :
    Joint (lowLaw k L c d t v) k t j := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hkp : (0 : ℝ) < (k : ℝ) := by linarith
  have hu : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_recip hkp.ne'
  obtain ⟨u, hue⟩ : ∃ u : ℝ, 1 / (k : ℝ) = u := ⟨_, rfl⟩
  rw [hue] at hu
  have hw : IsFree (witnessFree k L) := witnessFree_isFree k L (by omega)
  obtain ⟨b, hb, hb0, hb1, hb2⟩ := low_paid_rule k L hk
  refine ⟨hj0, hj1, witnessFree k L, b, hw, hb, ?_⟩
  intro x
  rcases x with g | i
  · have hf : value (lowLaw k L c d t v) (witnessFree k L) (Sum.inl g) =
        c * (1 / (k : ℝ)) + d * ∑ _o : Fin L, (0 : ℝ) :=
      low_value_core k L c d t v (witnessFree k L) g
    rw [hue, Finset.sum_const_zero] at hf
    have hp := low_value_core k L c d t v (incl b) g
    have hS : (L : ℝ) * ((k : ℝ) - 1) ≤
        ∑ o : Fin L, (k : ℝ) * incl b (some o) (Sum.inl g) :=
      const_sum_le L ((k : ℝ) - 1) _ (fun o => hb1 o g)
    rw [← Finset.mul_sum] at hS
    have q1 := scale_eq ((1 - j) * c) hu
    have q2 : 0 ≤ j * c * (k : ℝ) * (incl b none (Sum.inl g) - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hj0 hc) hkp.le) (sub_nonneg.mpr (hb0 g))
    have q3 := mul_nonneg (mul_nonneg hj0 hd) (sub_nonneg.mpr hS)
    have q4 := scale_eq (j * ((k : ℝ) - 1)) hn
    rw [hf, hp]
    apply cancel_le hkp
    linarith
  · have hf : t ≤ value (lowLaw k L c d t v) (witnessFree k L) (Sum.inr i) :=
      low_outer_ge k L c d t v hc hd hv hvd (witnessFree k L) hw.1 i
        (witnessFree_own k L i).ge
    have hp : t ≤ value (lowLaw k L c d t v) (incl b) (Sum.inr i) :=
      low_outer_ge k L c d t v hc hd hv hvd (incl b) (incl_nonneg k b hb) i (hb2 i)
    have q1 := mul_nonneg (sub_nonneg.mpr hj1) (sub_nonneg.mpr hf)
    have q2 := mul_nonneg hj0 (sub_nonneg.mpr hp)
    linarith

/-- Low-target attainment with K = k + L labels. If U = 1 + (k-1) j satisfies
    U / K ≤ t ≤ U / k and (k-1) j ≤ k t, some law has joint minimum exactly j and separate
    minimum exactly (t - X) / (Y - X) with X = t / U and the frontier value Y. -/
theorem low_exact (k L : ℕ) (hk : 2 ≤ k) (hL : 0 < L) (t j : ℝ) (hj0 : 0 ≤ j) (hj1 : j < 1)
    (ht1 : t < 1) (hlo : 1 + ((k : ℝ) - 1) * j ≤ ((k : ℝ) + (L : ℝ)) * t)
    (hhi : (k : ℝ) * t ≤ 1 + ((k : ℝ) - 1) * j)
    (hcn : ((k : ℝ) - 1) * j ≤ (k : ℝ) * t) :
    ∃ P : Sum (Fin k) (Fin L) → Option (Fin L) → ℝ, IsLaw P ∧
      IsMinRate (Joint P k t) j ∧ ∃ X Y s : ℝ,
        (1 + ((k : ℝ) - 1) * j) * X = t ∧
        ((k : ℝ) + (L : ℝ) - 1 - ((k : ℝ) - 1) * j) * Y =
          (1 - j) * ((k : ℝ) - 1) + (L : ℝ) * t ∧
        X < Y ∧ IsMinRate (Separate P k t) s ∧ s * (Y - X) = t - X := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hkp : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hLp : (0 : ℝ) < (L : ℝ) := pos_real hL
  have hkj : 0 ≤ ((k : ℝ) - 1) * j := mul_nonneg hk1.le hj0
  have hKp : (0 : ℝ) < (k : ℝ) + (L : ℝ) := by linarith
  have ht0 : 0 < t := by
    apply cancel_lt hKp
    linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = (k : ℝ) * t - ((k : ℝ) - 1) * j := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  obtain ⟨d, hd⟩ := exists_quot (1 - c) (L : ℝ) hLp.ne'
  have hd0 : 0 ≤ d := by
    apply cancel_le hLp
    linarith
  have hdt : d ≤ t := by
    apply cancel_le hLp
    linarith
  have hd1 : 0 < 1 - d := by linarith
  obtain ⟨v, hv⟩ := exists_quot (1 - t) (1 - d) hd1.ne'
  have hv0 : 0 < v := by
    apply cancel_lt hd1
    linarith
  have hv1 : v ≤ 1 := by
    apply cancel_le hd1
    linarith
  have hvd : v * d ≤ t := by
    have h2 : 0 ≤ (1 - v) * d := mul_nonneg (by linarith) hd0
    linarith
  have hn : c + (L : ℝ) * d = 1 := by linarith
  have hvn : v * (1 - d) = 1 - t := by linarith
  have hP : IsLaw (lowLaw k L c d t v) := low_isLaw k L c d t v hc0 hd0 hv0.le hvd hn hvn
  have hJ : Joint (lowLaw k L c d t v) k t j :=
    low_joint k L hk c d t v j hc0 hd0 hv0.le hvd hn hj0 hj1.le (by linarith)
  have hU : 0 < 1 + ((k : ℝ) - 1) * j := by linarith
  have hD : 0 < (k : ℝ) + (L : ℝ) - 1 - ((k : ℝ) - 1) * j := by
    have h2 : 0 ≤ ((k : ℝ) - 1) * (1 - j) := mul_nonneg hk1.le (by linarith)
    linarith
  obtain ⟨X, hX⟩ := exists_quot t (1 + ((k : ℝ) - 1) * j) hU.ne'
  obtain ⟨Y, hY⟩ := exists_quot ((1 - j) * ((k : ℝ) - 1) + (L : ℝ) * t)
    ((k : ℝ) + (L : ℝ) - 1 - ((k : ℝ) - 1) * j) hD.ne'
  have hX0 : 0 < X := by
    apply cancel_lt hU
    linarith
  have hXt : X ≤ t := by
    have h2 : 0 ≤ (((k : ℝ) - 1) * j) * t := mul_nonneg hkj ht0.le
    apply cancel_le hU
    linarith
  have htY : t < Y := by
    have h2 : 0 < (((k : ℝ) - 1) * (1 - j)) * (1 - t) :=
      mul_pos (mul_pos hk1 (by linarith)) (by linarith)
    apply cancel_lt hD
    linarith
  have hg : 0 < Y - X := by linarith
  have hV : 0 < v * (k : ℝ) + (L : ℝ) := by
    have h2 : 0 ≤ v * (k : ℝ) := mul_nonneg hv0.le hkp.le
    linarith
  have hYv : (v * (k : ℝ) + (L : ℝ)) * Y = v * (k : ℝ) + (L : ℝ) * (t - v * d) := by
    have q1 := scale_eq ((k : ℝ) * Y) hv
    have q2 := scale_eq Y hd
    have q3 := scale_eq Y hcd
    have q4 := scale_eq (k : ℝ) hv
    have q5 := scale_eq ((L : ℝ) * d) hv
    have h2 : (1 - d) * ((v * (k : ℝ) + (L : ℝ)) * Y) =
        (1 - d) * (v * (k : ℝ) + (L : ℝ) * (t - v * d)) := by linarith
    exact le_antisymm (cancel_le hd1 h2.le) (cancel_le hd1 h2.ge)
  have hUd : (k : ℝ) * t + (L : ℝ) * d = 1 + ((k : ℝ) - 1) * j := by linarith
  have hF := low_free_cap k L c d t v (1 + ((k : ℝ) - 1) * j) X hc0 hd0 ht0 hvd hn hU hUd hX
  have hB := low_paid_cap k L c d t v Y hc0 hd0 hv0 hvd hn hV hYv
  have hcard : (Fintype.card (Sum (Fin k) (Fin L)) : ℝ) = (k : ℝ) + (L : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
  have hKk : k ≤ Fintype.card (Sum (Fin k) (Fin L)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨a, ha, hav⟩ := free_of_joint (lowLaw k L c d t v) hP k hk t j hJ
    (Sum.inl ⟨0, by omega⟩)
  have haX : ∀ x, X ≤ value (lowLaw k L c d t v) a x :=
    fun x => cancel_le hU (hX.le.trans (hav x))
  have haopt : FreeOpt (lowLaw k L c d t v) a :=
    ⟨ha, fun a' ha' w hw x => ((hF a' ha').1 w hw).trans (haX x)⟩
  have hY' : ((Fintype.card (Sum (Fin k) (Fin L)) : ℝ) - 1 - ((k : ℝ) - 1) * j) * Y =
      (1 - j) * ((k : ℝ) - 1) + ((Fintype.card (Sum (Fin k) (Fin L)) : ℝ) - k) * t := by
    rw [hcard]
    linarith
  obtain ⟨b, hb, hbY⟩ :=
    paid_value_of_joint (lowLaw k L c d t v) hP k hk hKk t j hJ hj1 Y hY'
  have hbopt : PaidOpt (lowLaw k L c d t v) k b :=
    ⟨hb, fun b' hb' w hw x => ((hB b' hb').1 w hw).trans (hbY x)⟩
  obtain ⟨s, hs⟩ := exists_quot (t - X) (Y - X) hg.ne'
  have hs0 : 0 ≤ s := by
    apply cancel_le hg
    linarith
  have hs1 : s ≤ 1 := by
    apply cancel_le hg
    linarith
  have hmain : ∀ x, t ≤ (1 - s) * value (lowLaw k L c d t v) a x +
      s * value (lowLaw k L c d t v) (incl b) x := by
    intro x
    have h2 := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr (haX x))
    have h3 := mul_nonneg hs0 (sub_nonneg.mpr (hbY x))
    linarith
  have hSep : Separate (lowLaw k L c d t v) k t s := ⟨hs0, hs1, a, b, haopt, hbopt, hmain⟩
  have hJmin : ∀ r : ℝ, Joint (lowLaw k L c d t v) k t r → j ≤ r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    obtain ⟨a', ha', hav'⟩ := free_of_joint (lowLaw k L c d t v) hP k hk t r hr
      (Sum.inl ⟨0, by omega⟩)
    have hU' : 0 < 1 + ((k : ℝ) - 1) * r := by
      have h2 : 0 ≤ ((k : ℝ) - 1) * r := mul_nonneg hk1.le hr0
      linarith
    obtain ⟨X', hX'⟩ := exists_quot t (1 + ((k : ℝ) - 1) * r) hU'.ne'
    have hle : X' ≤ X :=
      (hF a' ha').1 X' (fun x => cancel_le hU' (hX'.le.trans (hav' x)))
    have p := mul_nonneg hU'.le (sub_nonneg.mpr hle)
    have h3 : 1 + ((k : ℝ) - 1) * j ≤ 1 + ((k : ℝ) - 1) * r := by
      apply cancel_le hX0
      linarith
    apply cancel_le hk1
    linarith
  have hSmin : ∀ r : ℝ, Separate (lowLaw k L c d t v) k t r → s ≤ r := by
    intro r hr
    obtain ⟨hr0, hr1, a', b', ha', hb', hm⟩ := hr
    have h1 := (hF a' ha'.1).2 (ha'.2 a ha X haX)
    have h2 := (hB b' hb'.1).2 (hb'.2 b hb Y hbY)
    have h3 := core_sum k L t r (value (lowLaw k L c d t v) a')
      (value (lowLaw k L c d t v) (incl b')) hm
    have p1 := mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr h1)
    have p2 := mul_nonneg hr0 (sub_nonneg.mpr h2)
    have h4 : t ≤ (1 - r) * X + r * Y := by
      apply cancel_le hkp
      linarith
    apply cancel_le hg
    linarith
  have hXY : X < Y := by linarith
  have hsXY : s * (Y - X) = t - X := by linarith
  exact ⟨lowLaw k L c d t v, hP, ⟨hJ, hJmin⟩, X, Y, s, hX, hY, hXY, ⟨hSep, hSmin⟩, hsXY⟩

/-- Eliminating X and Y from the frontier equations. -/
theorem low_ratio (k L t j X Y s : ℝ) (hk : 0 < k - 1)
    (hX : (1 + (k - 1) * j) * X = t)
    (hY : (k + L - 1 - (k - 1) * j) * Y = (1 - j) * (k - 1) + L * t)
    (hs : s * (Y - X) = t - X) :
    s * ((1 - j) * (1 - t) + j * ((1 - j) * (k - 1)) + j * (L * t)) =
      t * j * (k + L - 1 - (k - 1) * j) := by
  have q1 := scale_eq ((1 + (k - 1) * j) * (k + L - 1 - (k - 1) * j)) hs
  have q2 := scale_eq (s * (1 + (k - 1) * j)) hY
  have q3 := scale_eq (s * (k + L - 1 - (k - 1) * j)) hX
  have q4 := scale_eq (k + L - 1 - (k - 1) * j) hX
  have h : (k - 1) * (s * ((1 - j) * (1 - t) + j * ((1 - j) * (k - 1)) + j * (L * t))) =
      (k - 1) * (t * j * (k + L - 1 - (k - 1) * j)) := by linarith
  exact le_antisymm (cancel_le hk h.le) (cancel_le hk h.ge)

/-- Fixed-target sharpness for 1/K < t ≤ 1/k: no constant below (K-1) t / (1-t) bounds
    s/j. The matching upper bound is success_bound. -/
theorem low_sharp (k L : ℕ) (hk : 2 ≤ k) (hL : 0 < L) (t : ℝ)
    (h1 : 1 < ((k : ℝ) + (L : ℝ)) * t) (h2 : (k : ℝ) * t ≤ 1) (C : ℝ)
    (hC : ∀ (P : Sum (Fin k) (Fin L) → Option (Fin L) → ℝ) (j s : ℝ), IsLaw P → 0 < j →
      IsMinRate (Joint P k t) j → IsMinRate (Separate P k t) s → s ≤ C * j) :
    ((k : ℝ) + (L : ℝ) - 1) * t ≤ C * (1 - t) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := two_le_real hk
  have hkp : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hLp : (0 : ℝ) < (L : ℝ) := pos_real hL
  have hKp : (0 : ℝ) < (k : ℝ) + (L : ℝ) := by linarith
  have ht0 : 0 < t := by
    apply cancel_lt hKp
    linarith
  have ht1 : t < 1 := by
    apply cancel_lt hkp
    linarith
  refine not_lt.mp (fun hlt => ?_)
  obtain ⟨B, hB0, hBC⟩ : ∃ B : ℝ, 0 ≤ B ∧ C ≤ B :=
    ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ t ∧
      e ≤ ((k : ℝ) + (L : ℝ)) * t - 1 ∧
      e ≤ ((k : ℝ) + (L : ℝ) - 1) * t - C * (1 - t) :=
    ⟨min t (min (((k : ℝ) + (L : ℝ)) * t - 1)
        (((k : ℝ) + (L : ℝ) - 1) * t - C * (1 - t))),
      lt_min ht0 (lt_min (by linarith) (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hM : 0 ≤ B * ((k : ℝ) + (L : ℝ)) := mul_nonneg hB0 hKp.le
  have hN : 0 < 1 + (k : ℝ) + B * ((k : ℝ) + (L : ℝ)) := by linarith
  obtain ⟨j, hj⟩ := exists_quot e (1 + (k : ℝ) + B * ((k : ℝ) + (L : ℝ))) hN.ne'
  have hj0 : 0 < j := by
    apply cancel_lt hN
    linarith
  have m1 : 0 ≤ (k : ℝ) * j := mul_nonneg hkp.le hj0.le
  have m2 : 0 ≤ B * ((k : ℝ) + (L : ℝ)) * j := mul_nonneg hM hj0.le
  have hjt : j ≤ t := by linarith
  have hj1 : j < 1 := by linarith
  have m3 : 0 ≤ ((k : ℝ) - 1) * j := mul_nonneg hk1.le hj0.le
  have m4 : 0 ≤ ((k : ℝ) - 1) * (t - j) := mul_nonneg hk1.le (by linarith)
  obtain ⟨P, hP, hJ, X, Y, s, hX, hY, _, hS, hs⟩ :=
    low_exact k L hk hL t j hj0.le hj1 ht1 (by linarith) (by linarith) (by linarith)
  have hle : s ≤ C * j := hC P j s hP hj0 hJ hS
  have hsep : Separate P k t s := hS.1
  have hs0 : 0 ≤ s := hsep.1
  have hC0 : 0 ≤ C := by
    apply cancel_le hj0
    linarith
  have hr := low_ratio (k : ℝ) (L : ℝ) t j X Y s hk1 hX hY hs
  obtain ⟨W, hWd⟩ : ∃ W : ℝ, W = (1 - j) * (1 - t) + j * ((1 - j) * ((k : ℝ) - 1)) +
      j * ((L : ℝ) * t) := ⟨_, rfl⟩
  rw [← hWd] at hr
  have hW0 : 0 ≤ W := by
    rw [hWd]
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg hj0.le (mul_nonneg (by linarith) hk1.le)))
      (mul_nonneg hj0.le (mul_nonneg hLp.le ht0.le))
  have n1 : 0 ≤ j * j * ((k : ℝ) - 1) := mul_nonneg (mul_nonneg hj0.le hj0.le) hk1.le
  have n2 : 0 ≤ j * ((L : ℝ) * (1 - t)) :=
    mul_nonneg hj0.le (mul_nonneg hLp.le (by linarith))
  have n3 : 0 ≤ j * (1 - t) := mul_nonneg hj0.le (by linarith)
  have hW1 : W ≤ (1 - t) + j * ((k : ℝ) + (L : ℝ)) := by linarith
  have h5 : 0 ≤ (C * j - s) * W := mul_nonneg (by linarith) hW0
  have h6 : t * ((k : ℝ) + (L : ℝ) - 1 - ((k : ℝ) - 1) * j) ≤ C * W := by
    apply cancel_le hj0
    linarith
  have h7 : 0 ≤ C * ((1 - t) + j * ((k : ℝ) + (L : ℝ)) - W) :=
    mul_nonneg hC0 (by linarith)
  have h8 : 0 ≤ (B - C) * (j * ((k : ℝ) + (L : ℝ))) :=
    mul_nonneg (by linarith) (mul_nonneg hj0.le hKp.le)
  have h9 : 0 ≤ (1 - t) * (((k : ℝ) - 1) * j) := mul_nonneg (by linarith) m3
  linarith

/-- For one bit at the fixed target 1/2 and K = L + 2 labels, the constant K - 1 cannot be
    improved. -/
theorem half_sharp (L : ℕ) (hL : 0 < L) (C : ℝ)
    (hC : ∀ (P : Sum (Fin 2) (Fin L) → Option (Fin L) → ℝ) (j s : ℝ), IsLaw P → 0 < j →
      IsMinRate (Joint P 2 (1 / 2)) j → IsMinRate (Separate P 2 (1 / 2)) s → s ≤ C * j) :
    (L : ℝ) + 1 ≤ C := by
  have hLp : (0 : ℝ) < (L : ℝ) := pos_real hL
  have c2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have g1 : 1 < (((2 : ℕ) : ℝ) + (L : ℝ)) * (1 / 2) := by
    rw [c2]
    linarith
  have g2 : ((2 : ℕ) : ℝ) * (1 / 2) ≤ 1 := by norm_num
  have h := low_sharp 2 L (le_refl 2) hL (1 / 2) g1 g2 C hC
  rw [c2] at h
  linarith

/-- K = 8, k = 2, t = 1/2: some law has exact rates 1/10 and 23/56, ratio 115/28. -/
theorem half_certificate_eight :
    ∃ P : Sum (Fin 2) (Fin 6) → Option (Fin 6) → ℝ, IsLaw P ∧
      IsMinRate (Joint P 2 (1 / 2)) (1 / 10) ∧
      IsMinRate (Separate P 2 (1 / 2)) (23 / 56) := by
  have c2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have c6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  obtain ⟨P, hP, hJ, X, Y, s, hX, hY, _, hS, hs⟩ :=
    low_exact 2 6 (by norm_num) (by norm_num) (1 / 2) (1 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c2] at hX
  rw [c2, c6] at hY
  have hX2 : X = 5 / 11 := by linarith
  have hY2 : Y = 13 / 23 := by linarith
  rw [hX2, hY2] at hs
  have hs2 : s = 23 / 56 := by linarith
  rw [hs2] at hS
  exact ⟨P, hP, hJ, hS⟩

/-- K = 10, k = 2, t = 1/2: some law has exact rates 1/10 and 89/188, ratio 445/94. -/
theorem half_certificate_ten :
    ∃ P : Sum (Fin 2) (Fin 8) → Option (Fin 8) → ℝ, IsLaw P ∧
      IsMinRate (Joint P 2 (1 / 2)) (1 / 10) ∧
      IsMinRate (Separate P 2 (1 / 2)) (89 / 188) := by
  have c2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have c8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  obtain ⟨P, hP, hJ, X, Y, s, hX, hY, _, hS, hs⟩ :=
    low_exact 2 8 (by norm_num) (by norm_num) (1 / 2) (1 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c2] at hX
  rw [c2, c8] at hY
  have hX2 : X = 5 / 11 := by linarith
  have hY2 : Y = 49 / 89 := by linarith
  rw [hX2, hY2] at hs
  have hs2 : s = 89 / 188 := by linarith
  rw [hs2] at hS
  exact ⟨P, hP, hJ, hS⟩

end LabelCountPrice
