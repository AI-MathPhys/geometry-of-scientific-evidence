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

/- Universal upper half of the k-answer refitting frontier, with nonattainment,
   and instance-independent steps of the lower half. The explicit finite family is defined at the end
   of the module. Its free value and list cap are derived. Equality lists are only
   reduced to Z endpoints, so sharpness is NOT proved here. -/
namespace KAnswerRefit

/- Local forms of two deprecated core rewrites. -/
theorem if_pos {c : Prop} {h : Decidable c} (hc : c) {α : Type} {t e : α} :
    @ite α c h t e = t := by
  simp [hc]

theorem if_neg {c : Prop} {h : Decidable c} (hc : ¬ c) {α : Type} {t e : α} :
    @ite α c h t e = e := by
  simp [hc]

/-- A finite probability vector. -/
def IsLottery {I : Type} [Fintype I] (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Indicator that action a is acceptable in state s. -/
noncomputable def hit {S A : Type} (ok : S → A → Bool) (s : S) (a : A) : ℝ :=
  if ok s a = true then 1 else 0

/-- A deterministic paid plan is an unrestricted k-answer question and a decoder. -/
abbrev Paid (S A : Type) (k : ℕ) : Type := (S → Fin k) × (Fin k → A)

noncomputable def paidHit {S A : Type} {k : ℕ} (ok : S → A → Bool) (s : S) (c : Paid S A k) : ℝ :=
  hit ok s (c.2 (c.1 s))

noncomputable def freeSuccess {S A : Type} [Fintype A] (ok : S → A → Bool) (u : A → ℝ) (s : S) : ℝ :=
  ∑ a, u a * hit ok s a

noncomputable def paidSuccess {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (v : Paid S A k → ℝ) (s : S) : ℝ :=
  ∑ c, v c * paidHit ok s c

/-- x is the optimal worst-state success without purchase. -/
def IsFreeValue {S A : Type} [Fintype A] (ok : S → A → Bool) (x : ℝ) : Prop :=
  (∃ p : A → ℝ, IsLottery p ∧ ∀ s, x ≤ freeSuccess ok p s) ∧
    ∀ p : A → ℝ, IsLottery p → ∃ s, freeSuccess ok p s ≤ x

/-- y is the optimal worst-state success under full purchase. -/
def IsPaidValue {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (y : ℝ) : Prop :=
  (∃ m : Paid S A k → ℝ, IsLottery m ∧ ∀ s, y ≤ paidSuccess ok m s) ∧
    ∀ m : Paid S A k → ℝ, IsLottery m → ∃ s, paidSuccess ok m s ≤ y

/-- Unnormalized unpaid masses u and paid masses v form a policy with purchase
    probability q and worst-state success at least t. -/
def IsPolicy {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (t q : ℝ) (u : A → ℝ) (v : Paid S A k → ℝ) : Prop :=
  (∀ a, 0 ≤ u a) ∧ (∀ c, 0 ≤ v c) ∧ (∑ a, u a) + (∑ c, v c) = 1 ∧ ∑ c, v c = q ∧
    ∀ s, t ≤ freeSuccess ok u s + paidSuccess ok v s

theorem IsPolicy.free_nonneg {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    {ok : S → A → Bool} {t q : ℝ} {u : A → ℝ} {v : Paid S A k → ℝ}
    (h : IsPolicy ok t q u v) : ∀ a, 0 ≤ u a := h.1

theorem IsPolicy.paid_nonneg {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    {ok : S → A → Bool} {t q : ℝ} {u : A → ℝ} {v : Paid S A k → ℝ}
    (h : IsPolicy ok t q u v) : ∀ c, 0 ≤ v c := h.2.1

theorem IsPolicy.total {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    {ok : S → A → Bool} {t q : ℝ} {u : A → ℝ} {v : Paid S A k → ℝ}
    (h : IsPolicy ok t q u v) : (∑ a, u a) + (∑ c, v c) = 1 := h.2.2.1

theorem IsPolicy.rate {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    {ok : S → A → Bool} {t q : ℝ} {u : A → ℝ} {v : Paid S A k → ℝ}
    (h : IsPolicy ok t q u v) : ∑ c, v c = q := h.2.2.2.1

theorem IsPolicy.guarantee {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    {ok : S → A → Bool} {t q : ℝ} {u : A → ℝ} {v : Paid S A k → ℝ}
    (h : IsPolicy ok t q u v) :
    ∀ s, t ≤ freeSuccess ok u s + paidSuccess ok v s := h.2.2.2.2

/-- Mass that a paid lottery puts on question f. -/
noncomputable def questionMass {S A : Type} [Fintype A] {k : ℕ} (v : Paid S A k → ℝ)
    (f : S → Fin k) : ℝ :=
  ∑ d : Fin k → A, v (f, d)

def JointRate {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (t q : ℝ) : Prop :=
  ∃ (u : A → ℝ) (v : Paid S A k → ℝ), IsPolicy ok t q u v

/-- The question masses are dominated by those of some full-purchase optimum m.
    Both decoders are otherwise unrestricted. -/
def RefitRate {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (y t q : ℝ) : Prop :=
  ∃ (m : Paid S A k → ℝ) (u : A → ℝ) (v : Paid S A k → ℝ),
    IsLottery m ∧ (∀ s, y ≤ paidSuccess ok m s) ∧
      (∀ f : S → Fin k, questionMass v f ≤ questionMass m f) ∧ IsPolicy ok t q u v

/-- Both branches are separately minimax optimal. -/
def SeparateRate {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (x y t q : ℝ) : Prop :=
  ∃ (p : A → ℝ) (m : Paid S A k → ℝ), 0 ≤ q ∧ q ≤ 1 ∧ IsLottery p ∧ IsLottery m ∧
    (∀ s, x ≤ freeSuccess ok p s) ∧ (∀ s, y ≤ paidSuccess ok m s) ∧
      ∀ s, t ≤ (1 - q) * freeSuccess ok p s + q * paidSuccess ok m s

noncomputable def qJ {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (t : ℝ) : ℝ :=
  sInf (setOf (fun q : ℝ => JointRate k ok t q))

noncomputable def qR {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (y t : ℝ) : ℝ :=
  sInf (setOf (fun q : ℝ => RefitRate k ok y t q))

noncomputable def qS {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (x y t : ℝ) : ℝ :=
  sInf (setOf (fun q : ℝ => SeparateRate k ok x y t q))

/-- The reciprocal of the claimed sharp constant. -/
noncomputable def gapFactor (k : ℕ) : ℝ := 1 - (1 - 1 / (k : ℝ)) ^ (k - 1)

theorem hit_nonneg {S A : Type} (ok : S → A → Bool) (s : S) (a : A) :
    0 ≤ hit ok s a := by
  by_cases h : ok s a = true
  · simp [hit, h]
  · simp [hit, h]

theorem hit_le_one {S A : Type} (ok : S → A → Bool) (s : S) (a : A) :
    hit ok s a ≤ 1 := by
  by_cases h : ok s a = true
  · simp [hit, h]
  · simp [hit, h]

/- Pushforward of finite weights. -/

noncomputable def push {I P : Type} [Fintype I] [DecidableEq P] (w : I → ℝ) (g : I → P) (c : P) : ℝ :=
  ∑ i, if g i = c then w i else 0

theorem push_nonneg {I P : Type} [Fintype I] [DecidableEq P] (w : I → ℝ) (g : I → P)
    (hw : ∀ i, 0 ≤ w i) (c : P) : 0 ≤ push w g c := by
  unfold push
  apply Finset.sum_nonneg
  intro i _
  by_cases h : g i = c
  · simp [h, hw i]
  · simp [h]

theorem push_sum {I P : Type} [Fintype I] [Fintype P] [DecidableEq P]
    (w : I → ℝ) (g : I → P) (F : P → ℝ) :
    ∑ c, push w g c * F c = ∑ i, w i * F (g i) := by
  unfold push
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem push_total {I P : Type} [Fintype I] [Fintype P] [DecidableEq P]
    (w : I → ℝ) (g : I → P) : ∑ c, push w g c = ∑ i, w i := by
  have h := push_sum w g (fun _ => (1 : ℝ))
  simpa using h

theorem push_lottery {I P : Type} [Fintype I] [Fintype P] [DecidableEq P]
    (w : I → ℝ) (g : I → P) (hw : IsLottery w) : IsLottery (push w g) :=
  ⟨push_nonneg w g hw.1, (push_total w g).trans hw.2⟩

/-- Any finite indexed policy reduces to plan masses. An index can carry private
    randomness together with a free observation whose law does not depend on the state. -/
theorem joint_rate_of_indexed {S A I : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Fintype I] {k : ℕ} (ok : S → A → Bool) (t : ℝ) (w : I → ℝ)
    (hw : IsLottery w) (buy : I → Bool) (free : I → A) (plan : I → Paid S A k)
    (ht : ∀ s, t ≤ ∑ i, w i *
      hit ok s (if buy i = true then (plan i).2 ((plan i).1 s) else free i)) :
    JointRate k ok t (∑ i, if buy i = true then w i else 0) := by
  refine ⟨push (fun i => if buy i = true then (0 : ℝ) else w i) free,
    push (fun i => if buy i = true then w i else (0 : ℝ)) plan, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · apply push_nonneg
    intro i
    show (0 : ℝ) ≤ if buy i = true then (0 : ℝ) else w i
    by_cases h : buy i = true
    · simp [h]
    · simp [h, hw.1 i]
  · apply push_nonneg
    intro i
    show (0 : ℝ) ≤ if buy i = true then w i else (0 : ℝ)
    by_cases h : buy i = true
    · simp [h, hw.1 i]
    · simp [h]
  · rw [push_total, push_total, ← Finset.sum_add_distrib, ← hw.2]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : buy i = true
    · simp [h]
    · simp [h]
  · exact push_total _ _
  · intro s
    have e1 : freeSuccess ok (push (fun i => if buy i = true then (0 : ℝ) else w i) free) s =
        ∑ i, (if buy i = true then (0 : ℝ) else w i) * hit ok s (free i) :=
      push_sum (fun i => if buy i = true then (0 : ℝ) else w i) free (hit ok s)
    have e2 : paidSuccess ok (push (fun i => if buy i = true then w i else (0 : ℝ)) plan) s =
        ∑ i, (if buy i = true then w i else (0 : ℝ)) * paidHit ok s (plan i) :=
      push_sum (fun i => if buy i = true then w i else (0 : ℝ)) plan (paidHit ok s)
    have e3 : ∑ i, w i *
          hit ok s (if buy i = true then (plan i).2 ((plan i).1 s) else free i) =
        (∑ i, (if buy i = true then (0 : ℝ) else w i) * hit ok s (free i)) +
          ∑ i, (if buy i = true then w i else (0 : ℝ)) * paidHit ok s (plan i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : buy i = true
      · simp [h, paidHit]
      · simp [h]
    rw [e1, e2, ← e3]
    exact ht s

/- Elementary bounds on success. -/

theorem freeSuccess_nonneg {S A : Type} [Fintype A] (ok : S → A → Bool) (u : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (s : S) : 0 ≤ freeSuccess ok u s := by
  unfold freeSuccess
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hu a) (hit_nonneg ok s a))

theorem freeSuccess_le {S A : Type} [Fintype A] (ok : S → A → Bool) (u : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (s : S) : freeSuccess ok u s ≤ ∑ a, u a := by
  unfold freeSuccess
  apply Finset.sum_le_sum
  intro a _
  have h := mul_le_mul_of_nonneg_left (hit_le_one ok s a) (hu a)
  linarith

theorem paidSuccess_le {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (v : Paid S A k → ℝ) (hv : ∀ c, 0 ≤ v c) (s : S) :
    paidSuccess ok v s ≤ ∑ c, v c := by
  unfold paidSuccess
  apply Finset.sum_le_sum
  intro c _
  have h := mul_le_mul_of_nonneg_left (hit_le_one ok s (c.2 (c.1 s))) (hv c)
  show v c * hit ok s (c.2 (c.1 s)) ≤ v c
  linarith

theorem freeSuccess_smul {S A : Type} [Fintype A] (ok : S → A → Bool) (b : ℝ)
    (p : A → ℝ) (s : S) :
    freeSuccess ok (fun a => b * p a) s = b * freeSuccess ok p s := by
  unfold freeSuccess
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  show b * p a * hit ok s a = b * (p a * hit ok s a)
  exact mul_assoc _ _ _

theorem paidSuccess_smul {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (b : ℝ) (m : Paid S A k → ℝ) (s : S) :
    paidSuccess ok (fun c => b * m c) s = b * paidSuccess ok m s := by
  unfold paidSuccess
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  show b * m c * paidHit ok s c = b * (m c * paidHit ok s c)
  exact mul_assoc _ _ _

theorem free_value_range {S A : Type} [Fintype A] (ok : S → A → Bool) {x : ℝ}
    (hx : IsFreeValue ok x) : 0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨⟨p, hp, hpx⟩, hopt⟩ := hx
  obtain ⟨s, hs⟩ := hopt p hp
  have h0 := freeSuccess_nonneg ok p hp.1 s
  have h1 := freeSuccess_le ok p hp.1 s
  have h2 := hpx s
  rw [hp.2] at h1
  exact ⟨by linarith, by linarith⟩

theorem paid_value_le_one {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y : ℝ} (hy : IsPaidValue k ok y) : y ≤ 1 := by
  obtain ⟨⟨m, hm, hmy⟩, hopt⟩ := hy
  obtain ⟨s, _⟩ := hopt m hm
  have h1 := hmy s
  have h2 := paidSuccess_le ok m hm.1 s
  rw [hm.2] at h2
  linarith

/- The order q_J ≤ q_R ≤ q_S ≤ (t-x)/(y-x). -/

theorem refit_of_separate {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {x y t q : ℝ} (h : SeparateRate k ok x y t q) :
    RefitRate k ok y t q := by
  obtain ⟨p, m, hq0, hq1, hp, hm, _, hy, ht⟩ := h
  refine ⟨m, fun a => (1 - q) * p a, fun c => q * m c, hm, hy, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    unfold questionMass
    apply Finset.sum_le_sum
    intro d _
    have hmd := hm.1 (f, d)
    show q * m (f, d) ≤ m (f, d)
    linarith [mul_nonneg (sub_nonneg.mpr hq1) hmd]
  · intro a
    exact mul_nonneg (sub_nonneg.mpr hq1) (hp.1 a)
  · intro c
    exact mul_nonneg hq0 (hm.1 c)
  · show (∑ a, (1 - q) * p a) + (∑ c, q * m c) = 1
    rw [← Finset.mul_sum, ← Finset.mul_sum, hp.2, hm.2]
    linarith
  · show ∑ c, q * m c = q
    rw [← Finset.mul_sum, hm.2, mul_one]
  · intro s
    show t ≤ freeSuccess ok (fun a => (1 - q) * p a) s +
      paidSuccess ok (fun c => q * m c) s
    rw [freeSuccess_smul ok (1 - q) p s, paidSuccess_smul ok q m s]
    exact ht s

theorem joint_of_refit {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y t q : ℝ} (h : RefitRate k ok y t q) :
    JointRate k ok t q := by
  obtain ⟨_, u, v, _, _, _, hpol⟩ := h
  exact ⟨u, v, hpol⟩

theorem joint_rate_nonneg {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {t q : ℝ} (h : JointRate k ok t q) : 0 ≤ q := by
  obtain ⟨u, v, hpol⟩ := h
  rw [← hpol.rate]
  exact Finset.sum_nonneg (fun c _ => hpol.paid_nonneg c)

theorem separate_of_rate {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {x y t q : ℝ} (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqe : q * (y - x) = t - x) :
    SeparateRate k ok x y t q := by
  obtain ⟨⟨p, hp, hpx⟩, _⟩ := hx
  obtain ⟨⟨m, hm, hmy⟩, _⟩ := hy
  refine ⟨p, m, hq0, hq1, hp, hm, hpx, hmy, ?_⟩
  intro s
  have h1 := mul_le_mul_of_nonneg_left (hpx s) (sub_nonneg.mpr hq1)
  have h2 := mul_le_mul_of_nonneg_left (hmy s) hq0
  linarith [h1, h2, hqe]

theorem separate_exists {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {x y t : ℝ} (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y)
    (hxt : x < t) (hty : t ≤ y) : SeparateRate k ok x y t ((t - x) / (y - x)) := by
  have hpos : 0 < y - x := by linarith
  apply separate_of_rate ok hx hy
  · exact div_nonneg (by linarith) (le_of_lt hpos)
  · rw [div_le_iff₀ hpos]
    linarith
  · exact le_antisymm ((le_div_iff₀ hpos).mp (le_refl _))
      ((div_le_iff₀ hpos).mp (le_refl _))

/- Lower bounds on the joint purchase rate, proved by primal constructions. -/

theorem free_mass_bound {S A : Type} [Fintype A] (ok : S → A → Bool) {x : ℝ}
    (hx : IsFreeValue ok x) (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) :
    ∃ s, freeSuccess ok u s ≤ (∑ a, u a) * x := by
  by_cases hU : ∑ a, u a = 0
  · obtain ⟨⟨p, hp, _⟩, hopt⟩ := hx
    obtain ⟨s, _⟩ := hopt p hp
    refine ⟨s, ?_⟩
    have h1 := freeSuccess_le ok u hu s
    have h2 : (∑ a, u a) * x = 0 := by rw [hU, zero_mul]
    linarith
  · have hne : ∑ a, u a ≠ 0 := hU
    have hUpos : 0 < ∑ a, u a :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun a _ => hu a)) (Ne.symm hne)
    have hp : IsLottery (fun a => 1 / (∑ b, u b) * u a) := by
      refine ⟨fun a => mul_nonneg (le_of_lt (one_div_pos.mpr hUpos)) (hu a), ?_⟩
      show ∑ a, 1 / (∑ b, u b) * u a = 1
      rw [← Finset.mul_sum]
      exact (mul_comm _ _).trans (mul_one_div_cancel hne)
    obtain ⟨s, hs⟩ := hx.2 _ hp
    refine ⟨s, ?_⟩
    rw [freeSuccess_smul ok (1 / (∑ b, u b)) u s] at hs
    have h := mul_le_mul_of_nonneg_left hs (le_of_lt hUpos)
    have hc : (∑ a, u a) * (1 / (∑ b, u b) * freeSuccess ok u s) = freeSuccess ok u s := by
      rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
    rw [hc] at h
    exact h

theorem joint_unit_bound {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {x t q : ℝ} (hx : IsFreeValue ok x) {u : A → ℝ}
    {v : Paid S A k → ℝ} (h : IsPolicy ok t q u v) : t ≤ (1 - q) * x + q := by
  obtain ⟨s, hs⟩ := free_mass_bound ok hx u h.free_nonneg
  have h1 := h.guarantee s
  have h2 := paidSuccess_le ok v h.paid_nonneg s
  have h3 : ∑ a, u a = 1 - q := by
    have h4 := h.total
    have h5 := h.rate
    linarith
  rw [h3] at hs
  rw [h.rate] at h2
  linarith

/-- Replace each paid plan by all k of its decoder outputs. -/
noncomputable def spread {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {k : ℕ}
    (u : A → ℝ) (v : Paid S A k → ℝ) (a : A) : ℝ :=
  u a + ∑ j : Fin k, push v (fun c : Paid S A k => c.2 j) a

theorem spread_total {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {k : ℕ} (u : A → ℝ) (v : Paid S A k → ℝ) :
    ∑ a, spread u v a = (∑ a, u a) + (k : ℝ) * (∑ c, v c) := by
  have h1 : ∑ a, ∑ j : Fin k, push v (fun c : Paid S A k => c.2 j) a =
      (k : ℝ) * (∑ c, v c) := by
    rw [Finset.sum_comm]
    simp only [push_total]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold spread
  rw [Finset.sum_add_distrib, h1]

theorem spread_success {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {k : ℕ} (ok : S → A → Bool) (u : A → ℝ) (v : Paid S A k → ℝ) (hv : ∀ c, 0 ≤ v c)
    (s : S) : freeSuccess ok u s + paidSuccess ok v s ≤ freeSuccess ok (spread u v) s := by
  have h3 : ∑ a, ∑ j : Fin k, push v (fun c : Paid S A k => c.2 j) a * hit ok s a =
      ∑ c : Paid S A k, ∑ j : Fin k, v c * hit ok s (c.2 j) := by
    rw [Finset.sum_comm]
    simp only [push_sum]
    exact Finset.sum_comm
  have h4 : freeSuccess ok (spread u v) s = freeSuccess ok u s +
      ∑ c : Paid S A k, ∑ j : Fin k, v c * hit ok s (c.2 j) := by
    unfold freeSuccess spread
    simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    rw [h3]
  have h5 : paidSuccess ok v s ≤ ∑ c : Paid S A k, ∑ j : Fin k, v c * hit ok s (c.2 j) := by
    unfold paidSuccess
    apply Finset.sum_le_sum
    intro c _
    exact Finset.single_le_sum (f := fun j : Fin k => v c * hit ok s (c.2 j))
      (fun j _ => mul_nonneg (hv c) (hit_nonneg ok s (c.2 j))) (Finset.mem_univ (c.1 s))
  linarith

theorem joint_union_bound {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (ok : S → A → Bool) {x t q : ℝ} (hx : IsFreeValue ok x)
    {u : A → ℝ} {v : Paid S A k → ℝ} (h : IsPolicy ok t q u v) :
    t ≤ (1 + ((k : ℝ) - 1) * q) * x := by
  have hW : ∀ a, 0 ≤ spread u v a := by
    intro a
    unfold spread
    exact add_nonneg (h.free_nonneg a)
      (Finset.sum_nonneg (fun j _ => push_nonneg v _ h.paid_nonneg a))
  obtain ⟨s, hs⟩ := free_mass_bound ok hx (spread u v) hW
  have h1 := h.guarantee s
  have h2 := spread_success ok u v h.paid_nonneg s
  have h3 : ∑ a, u a = 1 - q := by
    have h4 := h.total
    have h5 := h.rate
    linarith
  rw [spread_total, h3, h.rate] at hs
  have h6 : t ≤ (1 - q + (k : ℝ) * q) * x := le_trans h1 (le_trans h2 hs)
  have h7 : (1 - q + (k : ℝ) * q) * x = (1 + ((k : ℝ) - 1) * q) * x := by linarith
  rw [h7] at h6
  exact h6

/- Independent draws, with a strict improvement when two draws coincide. -/

/-- Power of a finite sum as a sum over tuples. Follows the pattern of the shared
    foundation lemma prod_weight_sum, adapted from AI-MathPhys/dag-cert,
    JointRootCert/NewMA.lean, revision 4ad9933337e2e5cfbd36c0c409bff8edc76a751b. -/
theorem iid_product {A : Type} [Fintype A] {k : ℕ} (F : A → ℝ) :
    ∑ l : Fin k → A, ∏ j, F (l j) = (∑ a, F a) ^ k := by
  have h := Finset.prod_univ_sum (fun (_ : Fin k) => (Finset.univ : Finset A))
    (fun _ a => F a)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp

/-- A question that names an acceptable list entry whenever one exists. -/
noncomputable def cover {S A : Type} {k : ℕ} (ok : S → A → Bool) (l : Fin k → A) (j0 : Fin k)
    (s : S) : Fin k :=
  dite (∃ j, ok s (l j) = true) (fun h => Classical.choose h) (fun _ => j0)

theorem cover_hit {S A : Type} {k : ℕ} (ok : S → A → Bool) (l : Fin k → A) (j0 : Fin k)
    (s : S) (j : Fin k) : hit ok s (l j) ≤ hit ok s (l (cover ok l j0 s)) := by
  by_cases h : ∃ i, ok s (l i) = true
  · have h1 : ok s (l (cover ok l j0 s)) = true := by
      unfold cover
      rw [dif_pos h]
      exact Classical.choose_spec h
    have h2 : hit ok s (l (cover ok l j0 s)) = 1 := by
      unfold hit
      rw [if_pos h1]
    rw [h2]
    exact hit_le_one ok s (l j)
  · have h1 : ¬ ok s (l j) = true := fun hj => h ⟨j, hj⟩
    have h2 : hit ok s (l j) = 0 := by
      unfold hit
      rw [if_neg h1]
    rw [h2]
    exact hit_nonneg ok s _

theorem coverage_le {S A : Type} {k : ℕ} (ok : S → A → Bool) (l : Fin k → A) (s : S)
    (b : A) (h : ∀ j, hit ok s (l j) ≤ hit ok s b) :
    1 - ∏ j, (1 - hit ok s (l j)) ≤ hit ok s b := by
  by_cases hb : ok s b = true
  · have h1 : hit ok s b = 1 := by simp [hit, hb]
    have h2 : 0 ≤ ∏ j, (1 - hit ok s (l j)) :=
      Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hit_le_one ok s (l j)))
    linarith
  · have h1 : hit ok s b = 0 := by simp [hit, hb]
    have h2 : ∏ j, (1 - hit ok s (l j)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      have h3 := h j
      have h4 := hit_nonneg ok s (l j)
      linarith
    linarith

/-- If entries j0 and j1 coincide, replace entry j1 by a further draw b. -/
def revise {A : Type} [DecidableEq A] {k : ℕ} (j0 j1 : Fin k) (l : Fin k → A) (b : A)
    (j : Fin k) : A :=
  if j = j1 ∧ l j1 = l j0 then b else l j

theorem revise_keeps {A : Type} [DecidableEq A] {k : ℕ} {j0 j1 : Fin k} (hj : j0 ≠ j1)
    (l : Fin k → A) (b : A) (j : Fin k) : ∃ i, revise j0 j1 l b i = l j := by
  by_cases h : j = j1 ∧ l j1 = l j0
  · refine ⟨j0, ?_⟩
    have h1 : ¬ (j0 = j1 ∧ l j1 = l j0) := fun hc => hj hc.1
    unfold revise
    rw [if_neg h1, h.1, h.2]
  · refine ⟨j, ?_⟩
    unfold revise
    rw [if_neg h]

noncomputable def drawWeight {A : Type} {k : ℕ} (p : A → ℝ) (e : (Fin k → A) × A) : ℝ :=
  (∏ j, p (e.1 j)) * p e.2

noncomputable def drawPlan {S A : Type} [DecidableEq A] {k : ℕ} (ok : S → A → Bool) (j0 j1 : Fin k)
    (e : (Fin k → A) × A) : Paid S A k :=
  (cover ok (revise j0 j1 e.1 e.2) j0, revise j0 j1 e.1 e.2)

theorem draw_sum {A : Type} [Fintype A] {k : ℕ} (p : A → ℝ) (hp : ∑ a, p a = 1)
    (G : (Fin k → A) → ℝ) :
    ∑ e : (Fin k → A) × A, drawWeight p e * G e.1 =
      ∑ l : Fin k → A, (∏ j, p (l j)) * G l := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  have h : ∀ b, drawWeight p (l, b) * G l = ((∏ j, p (l j)) * G l) * p b := by
    intro b
    show ((∏ j, p (l j)) * p b) * G l = ((∏ j, p (l j)) * G l) * p b
    exact mul_right_comm _ _ _
  have e1 : ∑ b : A, drawWeight p (l, b) * G l = ∑ b : A, ((∏ j, p (l j)) * G l) * p b :=
    Finset.sum_congr rfl (fun b _ => h b)
  have e2 : ∑ b : A, ((∏ j, p (l j)) * G l) * p b = (∏ j, p (l j)) * G l := by
    rw [← Finset.mul_sum, hp, mul_one]
  exact e1.trans e2

theorem draw_lottery {A : Type} [Fintype A] {k : ℕ} (p : A → ℝ) (hp : IsLottery p) :
    IsLottery (drawWeight (k := k) p) := by
  refine ⟨?_, ?_⟩
  · intro e
    unfold drawWeight
    exact mul_nonneg (Finset.prod_nonneg (fun j _ => hp.1 (e.1 j))) (hp.1 e.2)
  · have h1 := draw_sum (k := k) p hp.2 (fun _ => (1 : ℝ))
    have h2 := iid_product (k := k) p
    simp only [mul_one] at h1
    rw [h1, h2, hp.2, one_pow]

theorem draw_iid_value {S A : Type} [Fintype A] {k : ℕ} (ok : S → A → Bool) (p : A → ℝ)
    (hp : IsLottery p) (s : S) :
    ∑ e : (Fin k → A) × A, drawWeight p e * (1 - ∏ j, (1 - hit ok s (e.1 j))) =
      1 - (1 - freeSuccess ok p s) ^ k := by
  have h1 := draw_sum (k := k) p hp.2 (fun l => 1 - ∏ j, (1 - hit ok s (l j)))
  have h3 : ∑ l : Fin k → A, ∏ j, p (l j) = 1 := by
    rw [iid_product p, hp.2, one_pow]
  have h4 : ∑ l : Fin k → A, ∏ j, (p (l j) * (1 - hit ok s (l j))) =
      (∑ a, p a * (1 - hit ok s a)) ^ k :=
    iid_product (fun a => p a * (1 - hit ok s a))
  have h5 : ∑ a, p a * (1 - hit ok s a) = 1 - freeSuccess ok p s := by
    unfold freeSuccess
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp.2]
  refine h1.trans ?_
  rw [← h5, ← h4]
  simp only [Finset.prod_mul_distrib]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h3]

theorem draw_cover {S A : Type} [DecidableEq A] {k : ℕ} (ok : S → A → Bool)
    {j0 j1 : Fin k} (hj : j0 ≠ j1) (e : (Fin k → A) × A) (s : S) :
    1 - ∏ j, (1 - hit ok s (e.1 j)) ≤ paidHit ok s (drawPlan ok j0 j1 e) := by
  show 1 - ∏ j, (1 - hit ok s (e.1 j)) ≤
    hit ok s (revise j0 j1 e.1 e.2 (cover ok (revise j0 j1 e.1 e.2) j0 s))
  refine coverage_le ok e.1 s _ ?_
  intro j
  obtain ⟨i, hi⟩ := revise_keeps hj e.1 e.2 j
  rw [← hi]
  exact cover_hit ok (revise j0 j1 e.1 e.2) j0 s i

theorem draw_cover_strict {S A : Type} [DecidableEq A] {k : ℕ} (ok : S → A → Bool)
    (j0 j1 : Fin k) (a b : A) (s : S) (ha : ok s a = false) (hb : ok s b = true) :
    1 - ∏ _j : Fin k, (1 - hit ok s a) <
      paidHit ok s (drawPlan ok j0 j1 ((fun _ => a), b)) := by
  have h0 : hit ok s a = 0 := by simp [hit, ha]
  have h1 : hit ok s b = 1 := by simp [hit, hb]
  have h2 : ∏ _j : Fin k, (1 - hit ok s a) = 1 := by
    rw [h0]
    simp
  have h3 : revise j0 j1 (fun _ => a) b j1 = b := by
    unfold revise
    simp
  have h4 := cover_hit ok (revise j0 j1 (fun _ => a) b) j0 s j1
  rw [h3, h1] at h4
  show 1 - ∏ _j : Fin k, (1 - hit ok s a) <
    hit ok s (revise j0 j1 (fun _ => a) b (cover ok (revise j0 j1 (fun _ => a) b) j0 s))
  rw [h2]
  linarith

theorem exists_miss {S A : Type} [Fintype A] (ok : S → A → Bool) (p : A → ℝ)
    (hp : IsLottery p) (s : S) (h : freeSuccess ok p s < 1) :
    ∃ a, 0 < p a ∧ ok s a = false := by
  have hlt : ∑ a, p a * hit ok s a < ∑ a, p a := by
    have h1 := hp.2
    have h2 : ∑ a, p a * hit ok s a < 1 := h
    linarith
  obtain ⟨a, _, ha⟩ := Finset.exists_lt_of_sum_lt hlt
  have ha' : p a * hit ok s a < p a := ha
  by_cases hok : ok s a = true
  · exfalso
    have h3 : hit ok s a = 1 := by simp [hit, hok]
    rw [h3, mul_one] at ha'
    exact lt_irrefl _ ha'
  · have h3 : hit ok s a = 0 := by simp [hit, hok]
    rw [h3, mul_zero] at ha'
    exact ⟨a, ha', by simpa using hok⟩

theorem exists_hit {S A : Type} [Fintype A] (ok : S → A → Bool) (p : A → ℝ)
    (s : S) (h : 0 < freeSuccess ok p s) : ∃ b, 0 < p b ∧ ok s b = true := by
  have hlt : ∑ _a : A, (0 : ℝ) < ∑ a, p a * hit ok s a := by
    rw [Finset.sum_const_zero]
    exact h
  obtain ⟨b, _, hb⟩ := Finset.exists_lt_of_sum_lt hlt
  have hb' : 0 < p b * hit ok s b := hb
  by_cases hok : ok s b = true
  · have h3 : hit ok s b = 1 := by simp [hit, hok]
    rw [h3, mul_one] at hb'
    exact ⟨b, hb', hok⟩
  · exfalso
    have h3 : hit ok s b = 0 := by simp [hit, hok]
    rw [h3, mul_zero] at hb'
    exact lt_irrefl _ hb'

theorem pow_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    a ^ k < b ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have h1 : a ^ n ≤ b ^ n := pow_le_pow_left₀ ha (le_of_lt hab) n
  have h2 : a ^ n * a ≤ b ^ n * a := mul_le_mul_of_nonneg_right h1 ha
  have h3 : b ^ n * a < b ^ n * b := mul_lt_mul_of_pos_left hab (pow_pos hb n)
  rw [pow_succ, pow_succ]
  exact lt_of_le_of_lt h2 h3

/-- The full-purchase value strictly exceeds the independent-draw value. -/
theorem independent_draws_strict {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) {x y : ℝ}
    (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y) (hx0 : 0 < x) (hx1 : x < 1) :
    1 - (1 - x) ^ k < y := by
  obtain ⟨⟨p, hp, hpx⟩, _⟩ := hx
  obtain ⟨j0, j1, hj⟩ : ∃ j0 j1 : Fin k, j0 ≠ j1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by
      have h' : (0 : ℕ) = 1 := congrArg Fin.val h
      omega⟩
  have hw : IsLottery (drawWeight (k := k) p) := draw_lottery p hp
  obtain ⟨s, hs⟩ := hy.2 _
    (push_lottery (drawWeight (k := k) p) (drawPlan ok j0 j1) hw)
  have hval : paidSuccess ok (push (drawWeight (k := k) p) (drawPlan ok j0 j1)) s =
      ∑ e : (Fin k → A) × A, drawWeight p e * paidHit ok s (drawPlan ok j0 j1 e) :=
    push_sum (drawWeight (k := k) p) (drawPlan ok j0 j1) (paidHit ok s)
  rw [hval] at hs
  have hH := hpx s
  have hle : ∀ e : (Fin k → A) × A, e ∈ (Finset.univ : Finset ((Fin k → A) × A)) →
      drawWeight p e * (1 - ∏ j, (1 - hit ok s (e.1 j))) ≤
        drawWeight p e * paidHit ok s (drawPlan ok j0 j1 e) :=
    fun e _ => mul_le_mul_of_nonneg_left (draw_cover ok hj e s) (hw.1 e)
  by_cases hgt : x < freeSuccess ok p s
  · have hsum : ∑ e : (Fin k → A) × A,
          drawWeight p e * (1 - ∏ j, (1 - hit ok s (e.1 j))) ≤
        ∑ e : (Fin k → A) × A, drawWeight p e * paidHit ok s (drawPlan ok j0 j1 e) :=
      Finset.sum_le_sum hle
    rw [draw_iid_value (k := k) ok p hp s] at hsum
    have hH1 := freeSuccess_le ok p hp.1 s
    rw [hp.2] at hH1
    have hpow : (1 - freeSuccess ok p s) ^ k < (1 - x) ^ k :=
      pow_strict (by linarith) (by linarith) (by omega)
    linarith
  · have hEq : freeSuccess ok p s = x := le_antisymm (not_lt.mp hgt) hH
    obtain ⟨a, hap, ha⟩ := exists_miss ok p hp s (by linarith)
    obtain ⟨b, hbp, hb⟩ := exists_hit ok p s (by linarith)
    have hwpos : 0 < drawWeight p ((fun _ : Fin k => a), b) := by
      unfold drawWeight
      exact mul_pos (Finset.prod_pos (fun _ _ => hap)) hbp
    have hlt : ∑ e : (Fin k → A) × A,
          drawWeight p e * (1 - ∏ j, (1 - hit ok s (e.1 j))) <
        ∑ e : (Fin k → A) × A, drawWeight p e * paidHit ok s (drawPlan ok j0 j1 e) := by
      apply Finset.sum_lt_sum hle
      refine ⟨((fun _ => a), b), Finset.mem_univ _, ?_⟩
      exact mul_lt_mul_of_pos_left (draw_cover_strict ok j0 j1 a b s ha hb) hwpos
    rw [draw_iid_value (k := k) ok p hp s, hEq] at hlt
    linarith

/- Scalar optimization of the ratio. -/

theorem chord_pow {a l : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (k : ℕ) : (1 - l + l * a) ^ k ≤ 1 - l + l * a ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hbase : 0 ≤ 1 - l + l * a := by linarith [mul_nonneg hl0 ha0]
    have hpow : a ^ n ≤ 1 := pow_le_one₀ ha0 ha1
    have h2 : 0 ≤ l * (1 - l) * ((1 - a ^ n) * (1 - a)) :=
      mul_nonneg (mul_nonneg hl0 (sub_nonneg.mpr hl1))
        (mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr ha1))
    have h3 : (1 - l + l * a) ^ n * (1 - l + l * a) ≤
        (1 - l + l * a ^ n) * (1 - l + l * a) := mul_le_mul_of_nonneg_right ih hbase
    have h4 : (1 - l + l * a ^ n) * (1 - l + l * a) ≤ 1 - l + l * a ^ (n + 1) := by
      rw [pow_succ]
      linarith [h2]
    have h5 : (1 - l + l * a) ^ (n + 1) = (1 - l + l * a) ^ n * (1 - l + l * a) :=
      pow_succ _ _
    rw [h5]
    exact le_trans h3 h4

theorem high_value {n : ℕ} {a x : ℝ} (hx1 : x ≤ 1) (hax : 1 - x ≤ a) :
    (1 - a ^ n) * (1 - x) ≤ 1 - x - (1 - x) ^ (n + 1) := by
  have h0 : 0 ≤ 1 - x := by linarith
  have h1 : (1 - x) ^ n ≤ a ^ n := pow_le_pow_left₀ h0 hax n
  have h2 := mul_le_mul_of_nonneg_right h1 h0
  rw [pow_succ]
  linarith [h2]

theorem low_value {n : ℕ} {K a x : ℝ} (hKa : K * a = K - 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hKx0 : 0 ≤ K * x) (hKx1 : K * x ≤ 1) :
    (1 - a ^ n) * ((K - 1) * x) ≤ 1 - x - (1 - x) ^ (n + 1) := by
  have h1 := chord_pow ha0 ha1 hKx0 hKx1 (n + 1)
  have h2 : 1 - K * x + K * x * a = 1 - x := by
    have h : K * x * a = (K * a) * x := mul_right_comm K x a
    rw [h, hKa]
    linarith
  have h3 : K * x * a ^ (n + 1) = (K - 1) * x * a ^ n := by
    have h : K * x * a ^ (n + 1) = (K * a) * (x * a ^ n) := by
      rw [pow_succ]
      linarith
    rw [h, hKa]
    linarith
  rw [h2, h3] at h1
  linarith [h1]

theorem frontier_core {n : ℕ} {K a x t q : ℝ} (hK : 1 ≤ K) (hKa : K * a = K - 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq : 0 ≤ q)
    (h1 : t ≤ (1 - q) * x + q) (h2 : t ≤ (1 + (K - 1) * q) * x) :
    (t - x) * (1 - a ^ n) ≤ q * (1 - x - (1 - x) ^ (n + 1)) := by
  have hpow : a ^ n ≤ 1 := pow_le_one₀ ha0 ha1
  have hf : 0 ≤ 1 - a ^ n := sub_nonneg.mpr hpow
  have hK0 : 0 ≤ K := by linarith
  rcases le_total (1 - x) a with hx | hx
  · have h3 := high_value (n := n) hx1 hx
    have h4 : t - x ≤ q * (1 - x) := by linarith [h1]
    have h5 : (t - x) * (1 - a ^ n) ≤ q * (1 - x) * (1 - a ^ n) :=
      mul_le_mul_of_nonneg_right h4 hf
    have h6 : q * (1 - x) * (1 - a ^ n) = q * ((1 - a ^ n) * (1 - x)) := by linarith
    have h7 : q * ((1 - a ^ n) * (1 - x)) ≤ q * (1 - x - (1 - x) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left h3 hq
    exact le_trans h5 (le_trans (le_of_eq h6) h7)
  · have h5 := mul_le_mul_of_nonneg_left hx hK0
    have hKx : K * x ≤ 1 := by linarith [h5, hKa]
    have h3 := low_value (n := n) hKa ha0 ha1 (mul_nonneg hK0 hx0) hKx
    have h4 : t - x ≤ q * ((K - 1) * x) := by linarith [h2]
    have h6 : (t - x) * (1 - a ^ n) ≤ q * ((K - 1) * x) * (1 - a ^ n) :=
      mul_le_mul_of_nonneg_right h4 hf
    have h7 : q * ((K - 1) * x) * (1 - a ^ n) = q * ((1 - a ^ n) * ((K - 1) * x)) := by linarith
    have h8 : q * ((1 - a ^ n) * ((K - 1) * x)) ≤ q * (1 - x - (1 - x) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left h3 hq
    exact le_trans h6 (le_trans (le_of_eq h7) h8)

theorem gapFactor_pos {k : ℕ} (hk : 2 ≤ k) : 0 < gapFactor k := by
  have hKpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hinv0 : 0 < 1 / (k : ℝ) := one_div_pos.mpr hKpos
  have hinv1 : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hKpos, one_mul]
    exact hK
  have h : (1 - 1 / (k : ℝ)) ^ (k - 1) < (1 : ℝ) ^ (k - 1) :=
    pow_strict (by linarith) (by linarith) (by omega)
  rw [one_pow] at h
  unfold gapFactor
  linarith

theorem joint_rate_bound {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) {x t q : ℝ}
    (hx : IsFreeValue ok x) (h : JointRate k ok t q) :
    (t - x) * gapFactor k ≤ q * (1 - x - (1 - x) ^ k) := by
  have hq := joint_rate_nonneg ok h
  have hrange := free_value_range ok hx
  obtain ⟨u, v, hpol⟩ := h
  have h1 := joint_unit_bound ok hx hpol
  have h2 := joint_union_bound ok hx hpol
  have hKpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hcancel : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hKpos.ne'
  have hinv0 : 0 ≤ 1 / (k : ℝ) := le_of_lt (one_div_pos.mpr hKpos)
  have hinv1 : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hKpos, one_mul]
    exact hK
  have hKa : (k : ℝ) * (1 - 1 / (k : ℝ)) = (k : ℝ) - 1 := by
    rw [mul_sub, mul_one, hcancel]
  have hcore := frontier_core (n := k - 1) hK hKa (by linarith) (by linarith)
    hrange.1 hrange.2 hq h1 h2
  have hsucc : k - 1 + 1 = k := by omega
  rw [hsucc] at hcore
  exact hcore

theorem pos_of_bound {a q d : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (h : a ≤ q * d) : 0 < d := by
  refine not_le.mp ?_
  intro hneg
  have h1 : 0 ≤ -d := by linarith
  linarith [mul_nonneg hq h1]

theorem ratio_lt {a j f : ℝ} (hj : 0 < j) (hf : 0 < f) (h : a * f < j) :
    a / j < 1 / f := by
  rw [div_lt_iff₀ hj]
  have h1 : a < j / f := (lt_div_iff₀ hf).mpr h
  have h2 : j / f = 1 / f * j := by
    rw [div_eq_mul_inv, one_div, mul_comm]
  rw [h2] at h1
  exact h1

/-- Universal upper bound, strict in every finite instance. Hence the claimed constant
    is an upper bound for both suprema and neither ratio can attain it. -/
theorem strict_universal_bound {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) {x y t : ℝ}
    (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y) (hxt : x < t) (hty : t ≤ y) :
    qJ k ok t ≤ qR k ok y t ∧ qR k ok y t ≤ qS k ok x y t ∧ 0 < qJ k ok t ∧
      qR k ok y t / qJ k ok t < 1 / gapFactor k ∧
      qS k ok x y t / qJ k ok t < 1 / gapFactor k := by
  have hsep : SeparateRate k ok x y t ((t - x) / (y - x)) :=
    separate_exists ok hx hy hxt hty
  have href : RefitRate k ok y t ((t - x) / (y - x)) := refit_of_separate ok hsep
  have hjoint : JointRate k ok t ((t - x) / (y - x)) := joint_of_refit ok href
  have hrange := free_value_range ok hx
  have hy1 := paid_value_le_one ok hy
  have hx1 : x < 1 := by linarith
  have hx0 : 0 < x := by
    obtain ⟨u, v, hpol⟩ := hjoint
    have h2 := joint_union_bound ok hx hpol
    by_cases h0 : 0 < x
    · exact h0
    · exfalso
      have hxz : x = 0 := le_antisymm (not_lt.mp h0) hrange.1
      have h3 : t ≤ 0 := by
        rw [hxz, mul_zero] at h2
        exact h2
      linarith
  have hdraw := independent_draws_strict hk ok hx hy hx0 hx1
  have hf := gapFactor_pos hk
  have hnum : 0 < (t - x) * gapFactor k := mul_pos (by linarith) hf
  have hD : 0 < 1 - x - (1 - x) ^ k :=
    pos_of_bound hnum (joint_rate_nonneg ok hjoint) (joint_rate_bound hk ok hx hjoint)
  have hyx : 0 < y - x := by linarith
  have hJne : (setOf (fun q : ℝ => JointRate k ok t q)).Nonempty := ⟨(t - x) / (y - x), hjoint⟩
  have hRne : (setOf (fun q : ℝ => RefitRate k ok y t q)).Nonempty := ⟨(t - x) / (y - x), href⟩
  have hSne : (setOf (fun q : ℝ => SeparateRate k ok x y t q)).Nonempty := ⟨(t - x) / (y - x), hsep⟩
  have hJb : BddBelow (setOf (fun q : ℝ => JointRate k ok t q)) :=
    ⟨0, fun q hq => joint_rate_nonneg (k := k) (t := t) (q := q) ok hq⟩
  have hRb : BddBelow (setOf (fun q : ℝ => RefitRate k ok y t q)) :=
    ⟨0, fun q hq => joint_rate_nonneg ok
      (joint_of_refit (k := k) (y := y) (t := t) (q := q) ok hq)⟩
  have hSb : BddBelow (setOf (fun q : ℝ => SeparateRate k ok x y t q)) :=
    ⟨0, fun q hq => joint_rate_nonneg ok (joint_of_refit ok
      (refit_of_separate (k := k) (x := x) (y := y) (t := t) (q := q) ok hq))⟩
  have h1 : qJ k ok t ≤ qR k ok y t := by
    unfold qJ qR
    apply le_csInf hRne
    intro q hq
    have hq0 : RefitRate k ok y t q := hq
    have hq' : JointRate k ok t q := joint_of_refit ok hq0
    exact csInf_le hJb hq'
  have h2 : qR k ok y t ≤ qS k ok x y t := by
    unfold qR qS
    apply le_csInf hSne
    intro q hq
    have hq0 : SeparateRate k ok x y t q := hq
    have hq' : RefitRate k ok y t q := refit_of_separate ok hq0
    exact csInf_le hRb hq'
  have h3 : (t - x) * gapFactor k / (1 - x - (1 - x) ^ k) ≤ qJ k ok t := by
    unfold qJ
    apply le_csInf hJne
    intro q hq
    have hq' : JointRate k ok t q := hq
    rw [div_le_iff₀ hD]
    exact joint_rate_bound hk ok hx hq'
  have h4 : 0 < qJ k ok t := lt_of_lt_of_le (div_pos hnum hD) h3
  have h5 : qS k ok x y t ≤ (t - x) / (y - x) := by
    unfold qS
    exact csInf_le hSb hsep
  have h6 : qS k ok x y t * (y - x) ≤ t - x := (le_div_iff₀ hyx).mp h5
  have h7 : (t - x) * gapFactor k ≤ qJ k ok t * (1 - x - (1 - x) ^ k) :=
    (div_le_iff₀ hD).mp h3
  have h8 : qJ k ok t * (1 - x - (1 - x) ^ k) < qJ k ok t * (y - x) :=
    mul_lt_mul_of_pos_left (by linarith) h4
  have h9 : qS k ok x y t * (y - x) * gapFactor k ≤ (t - x) * gapFactor k :=
    mul_le_mul_of_nonneg_right h6 (le_of_lt hf)
  have h10 : qS k ok x y t * gapFactor k * (y - x) < qJ k ok t * (y - x) := by
    have h11 : qS k ok x y t * gapFactor k * (y - x) =
        qS k ok x y t * (y - x) * gapFactor k := mul_right_comm _ _ _
    rw [h11]
    exact lt_of_le_of_lt (le_trans h9 h7) h8
  have h12 : qS k ok x y t * gapFactor k < qJ k ok t := by
    refine not_le.mp ?_
    intro hcon
    exact absurd h10 (not_lt.mpr (mul_le_mul_of_nonneg_right hcon (le_of_lt hyx)))
  have h13 : qR k ok y t * gapFactor k < qJ k ok t :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2 (le_of_lt hf)) h12
  exact ⟨h1, h2, h4, ratio_lt h4 hf h13, ratio_lt h4 hf h12⟩

/- Two steps of the lower half, stated for an arbitrary finite instance. -/

theorem average_swap {S P : Type} [Fintype S] [Fintype P] (r : S → ℝ) (w : P → ℝ)
    (g : S → P → ℝ) :
    ∑ s, r s * (∑ c, w c * g s c) = ∑ c, w c * (∑ s, r s * g s c) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro s _
  exact mul_left_comm _ _ _

/-- Prior certificate for refitting. If a prior caps every single action by x and every
    refit of every question supported by a full-purchase optimum by z, it caps t. -/
theorem refit_rate_lower {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {x y z t q : ℝ} (r : S → ℝ) (hr : IsLottery r)
    (hfree : ∀ a, ∑ s, r s * hit ok s a ≤ x)
    (hpaid : ∀ m : Paid S A k → ℝ, IsLottery m → (∀ s, y ≤ paidSuccess ok m s) →
      ∀ f : S → Fin k, 0 < questionMass m f →
        ∀ d : Fin k → A, ∑ s, r s * hit ok s (d (f s)) ≤ z)
    (h : RefitRate k ok y t q) : t ≤ (1 - q) * x + q * z := by
  obtain ⟨m, u, v, hm, hy, hmass, hpol⟩ := h
  have hfreeAvg : ∑ s, r s * freeSuccess ok u s ≤ (1 - q) * x := by
    have h1 : ∑ s, r s * freeSuccess ok u s = ∑ a, u a * (∑ s, r s * hit ok s a) :=
      average_swap r u (fun s a => hit ok s a)
    have h2 : ∑ a, u a * (∑ s, r s * hit ok s a) ≤ ∑ a, u a * x :=
      Finset.sum_le_sum
        (fun a _ => mul_le_mul_of_nonneg_left (hfree a) (hpol.free_nonneg a))
    have h3 : ∑ a, u a = 1 - q := by
      have h4 := hpol.total
      have h5 := hpol.rate
      linarith
    have h6 : ∑ a, u a * x = (∑ a, u a) * x := by rw [Finset.sum_mul]
    rw [h3] at h6
    rw [h1]
    exact le_trans h2 (le_of_eq h6)
  have hpaidAvg : ∑ s, r s * paidSuccess ok v s ≤ q * z := by
    have h1 : ∑ s, r s * paidSuccess ok v s = ∑ c, v c * (∑ s, r s * paidHit ok s c) :=
      average_swap r v (fun s c => paidHit ok s c)
    have h2 : ∑ c, v c * (∑ s, r s * paidHit ok s c) ≤ ∑ c, v c * z := by
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : v c = 0
      · exact le_of_eq (by rw [hc, zero_mul, zero_mul])
      · have hcpos : 0 < v c := lt_of_le_of_ne (hpol.paid_nonneg c) (Ne.symm hc)
        have h3 : v c ≤ questionMass v c.1 := by
          unfold questionMass
          exact Finset.single_le_sum (f := fun d : Fin k → A => v (c.1, d))
            (fun d _ => hpol.paid_nonneg (c.1, d)) (Finset.mem_univ c.2)
        have h4 : 0 < questionMass m c.1 :=
          lt_of_lt_of_le hcpos (le_trans h3 (hmass c.1))
        exact mul_le_mul_of_nonneg_left (hpaid m hm hy c.1 h4 c.2) (le_of_lt hcpos)
    have h6 : ∑ c, v c * z = (∑ c, v c) * z := by rw [Finset.sum_mul]
    rw [hpol.rate] at h6
    rw [h1]
    exact le_trans h2 (le_of_eq h6)
  have havg : t ≤ ∑ s, r s * (freeSuccess ok u s + paidSuccess ok v s) := by
    have h1 : ∑ s, r s * t ≤ ∑ s, r s * (freeSuccess ok u s + paidSuccess ok v s) :=
      Finset.sum_le_sum
        (fun s _ => mul_le_mul_of_nonneg_left (hpol.guarantee s) (hr.1 s))
    have h2 : ∑ s, r s * t = (∑ s, r s) * t := by rw [Finset.sum_mul]
    rw [hr.2, one_mul] at h2
    linarith
  have hsplit : ∑ s, r s * (freeSuccess ok u s + paidSuccess ok v s) =
      (∑ s, r s * freeSuccess ok u s) + ∑ s, r s * paidSuccess ok v s := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    exact mul_add _ _ _
  linarith

theorem redirect_algebra {y c i o b : ℝ} (hc : 0 ≤ c) (h : b ≤ i + o)
    (hi : i ≤ y * c * c) (ho : o ≤ (1 - y) * c) (hy : 1 ≤ y * (2 - c)) : b ≤ y * c := by
  linarith [mul_nonneg hc (sub_nonneg.mpr hy)]

/-- Partial reuse of a k-answer partition. Each answer position, kept or redirected,
    contributes at most y/k under the prior r, so no refit exceeds y. -/
theorem redirected_answer_cap {S A : Type} [Fintype S] {k : ℕ} (hk : 0 < k)
    (ok : S → A → Bool) (r : S → ℝ) (hr : ∀ s, 0 ≤ r s) (y : ℝ)
    (occupied : S → Bool) (f : S → Fin k) (z d : Fin k → A)
    (hempty : ∀ s j, occupied s = false → ok s (z j) = false)
    (hanswer : ∀ j, ∑ s, (if occupied s = true ∧ f s = j then r s else 0) =
      y * (1 / (k : ℝ)))
    (hinside : ∀ j, d j ≠ z j →
      ∑ s, (if occupied s = true ∧ f s = j ∧ ok s (d j) = true then r s else 0) ≤
        y * (1 / (k : ℝ)) * (1 / (k : ℝ)))
    (houtside : ∀ j, d j ≠ z j →
      ∑ s, (if occupied s = false ∧ ok s (d j) = true then r s else 0) ≤
        (1 - y) * (1 / (k : ℝ)))
    (hy : 1 ≤ y * (2 - 1 / (k : ℝ))) :
    ∑ s, r s * hit ok s (d (f s)) ≤ y := by
  have hcell : ∀ j, ∑ s, (if f s = j then r s * hit ok s (d j) else 0) ≤
      y * (1 / (k : ℝ)) := by
    intro j
    by_cases hd : d j = z j
    · refine le_trans ?_ (le_of_eq (hanswer j))
      apply Finset.sum_le_sum
      intro s _
      have h0 := hr s
      by_cases ho : occupied s = true
      · by_cases hf : f s = j <;> by_cases hg : ok s (d j) = true <;>
          simp [hit, hf, ho, hg, h0]
      · have hz := hempty s j (by simpa using ho)
        rw [← hd] at hz
        simp [hit, ho, hz]
    · have hsum : ∑ s, (if f s = j then r s * hit ok s (d j) else 0) ≤
          ∑ s, ((if occupied s = true ∧ f s = j ∧ ok s (d j) = true then r s else 0) +
            (if occupied s = false ∧ ok s (d j) = true then r s else 0)) := by
        apply Finset.sum_le_sum
        intro s _
        have h0 := hr s
        by_cases hf : f s = j <;> by_cases ho : occupied s = true <;>
          by_cases hg : ok s (d j) = true <;> simp [hit, hf, ho, hg, h0]
      rw [Finset.sum_add_distrib] at hsum
      have hc0 : 0 ≤ 1 / (k : ℝ) := le_of_lt (one_div_pos.mpr (Nat.cast_pos.mpr hk))
      exact redirect_algebra hc0 hsum (hinside j hd) (houtside j hd) hy
  have hswap : ∑ s, r s * hit ok s (d (f s)) =
      ∑ j : Fin k, ∑ s, (if f s = j then r s * hit ok s (d j) else 0) := by
    have e1 : ∑ s : S, r s * hit ok s (d (f s)) =
        ∑ s : S, ∑ j : Fin k, (if f s = j then r s * hit ok s (d j) else 0) := by
      apply Finset.sum_congr rfl
      intro s _
      simp
    have e2 : ∑ s : S, ∑ j : Fin k, (if f s = j then r s * hit ok s (d j) else 0) =
        ∑ j : Fin k, ∑ s : S, (if f s = j then r s * hit ok s (d j) else 0) :=
      Finset.sum_comm
    exact e1.trans e2
  have hconst : ∑ _j : Fin k, y * (1 / (k : ℝ)) = y := by
    have hne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h7 : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hne
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h8 : (k : ℝ) * (y * (1 / (k : ℝ))) = y * ((k : ℝ) * (1 / (k : ℝ))) :=
      mul_left_comm _ _ _
    have h9 : y * ((k : ℝ) * (1 / (k : ℝ))) = y := by rw [h7, mul_one]
    exact h8.trans h9
  have htotal : ∑ j : Fin k, ∑ s : S, (if f s = j then r s * hit ok s (d j) else 0) ≤
      ∑ _j : Fin k, y * (1 / (k : ℝ)) := Finset.sum_le_sum (fun j _ => hcell j)
  rw [hswap]
  exact le_trans htotal (le_of_eq hconst)

/- Complementary slackness for full-purchase optima, and the resulting ratio bound. -/

/-- Indicator that some output of the decoder d is acceptable in state s. -/
noncomputable def listHit {S A : Type} {k : ℕ} (ok : S → A → Bool) (d : Fin k → A)
    (s : S) : ℝ :=
  if ∃ j, ok s (d j) = true then 1 else 0

theorem hit_le_listHit {S A : Type} {k : ℕ} (ok : S → A → Bool) (d : Fin k → A) (s : S)
    (j : Fin k) : hit ok s (d j) ≤ listHit ok d s := by
  by_cases h : ok s (d j) = true
  · have hex : ∃ i, ok s (d i) = true := ⟨j, h⟩
    have h1 : listHit ok d s = 1 := by
      unfold listHit
      rw [if_pos hex]
    rw [h1]
    exact hit_le_one ok s (d j)
  · have h1 : hit ok s (d j) = 0 := by
      unfold hit
      rw [if_neg h]
    rw [h1]
    by_cases hex : ∃ i, ok s (d i) = true
    · have h2 : listHit ok d s = 1 := by
        unfold listHit
        rw [if_pos hex]
      linarith
    · have h2 : listHit ok d s = 0 := by
        unfold listHit
        rw [if_neg hex]
      linarith

/-- If a prior caps the coverage of every k-action list by y, then every plan used by a
    full-purchase optimum has a decoder list of coverage exactly y, and its question
    selects an acceptable output in every charged state where the list contains one. -/
theorem optimal_plan_covers {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y : ℝ} (r : S → ℝ) (hr : IsLottery r)
    (hlist : ∀ d : Fin k → A, ∑ s, r s * listHit ok d s ≤ y)
    (m : Paid S A k → ℝ) (hm : IsLottery m) (hy : ∀ s, y ≤ paidSuccess ok m s)
    (c : Paid S A k) (hc : 0 < m c) :
    (∑ s, r s * listHit ok c.2 s = y) ∧
      ∀ s, 0 < r s → (∃ j, ok s (c.2 j) = true) → ok s (c.2 (c.1 s)) = true := by
  have hcap : ∀ e : Paid S A k,
      ∑ s, r s * paidHit ok s e ≤ ∑ s, r s * listHit ok e.2 s := by
    intro e
    apply Finset.sum_le_sum
    intro s _
    exact mul_le_mul_of_nonneg_left (hit_le_listHit ok e.2 s (e.1 s)) (hr.1 s)
  have hval : ∀ e : Paid S A k, ∑ s, r s * paidHit ok s e ≤ y :=
    fun e => le_trans (hcap e) (hlist e.2)
  have hswap : ∑ s, r s * paidSuccess ok m s =
      ∑ e : Paid S A k, m e * (∑ s, r s * paidHit ok s e) :=
    average_swap r m (fun s e => paidHit ok s e)
  have havg : y ≤ ∑ e : Paid S A k, m e * (∑ s, r s * paidHit ok s e) := by
    have h1 : ∑ s, r s * y ≤ ∑ s, r s * paidSuccess ok m s :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hy s) (hr.1 s))
    have h2 : ∑ s, r s * y = (∑ s, r s) * y := by rw [Finset.sum_mul]
    rw [hr.2, one_mul] at h2
    linarith
  have hge : y ≤ ∑ s, r s * paidHit ok s c := by
    refine not_lt.mp ?_
    intro hlt
    have h1 : ∑ e : Paid S A k, m e * (∑ s, r s * paidHit ok s e) <
        ∑ e : Paid S A k, m e * y := by
      apply Finset.sum_lt_sum
      · intro e _
        exact mul_le_mul_of_nonneg_left (hval e) (hm.1 e)
      · exact ⟨c, Finset.mem_univ c, mul_lt_mul_of_pos_left hlt hc⟩
    have h2 : ∑ e : Paid S A k, m e * y = (∑ e : Paid S A k, m e) * y := by
      rw [Finset.sum_mul]
    rw [hm.2, one_mul] at h2
    linarith
  refine ⟨le_antisymm (hlist c.2) (le_trans hge (hcap c)), ?_⟩
  intro s hs hex
  by_cases hmiss : ok s (c.2 (c.1 s)) = true
  · exact hmiss
  · exfalso
    have h1 : ∑ u, r u * paidHit ok u c < ∑ u, r u * listHit ok c.2 u := by
      apply Finset.sum_lt_sum
      · intro u _
        exact mul_le_mul_of_nonneg_left (hit_le_listHit ok c.2 u (c.1 u)) (hr.1 u)
      · refine ⟨s, Finset.mem_univ s, ?_⟩
        have h2 : paidHit ok s c = 0 := by
          unfold paidHit hit
          rw [if_neg hmiss]
        have h3 : listHit ok c.2 s = 1 := by
          unfold listHit
          rw [if_pos hex]
        show r s * paidHit ok s c < r s * listHit ok c.2 s
        rw [h2, h3]
        linarith
    have h4 := hlist c.2
    linarith

theorem supported_decoder {S A : Type} [Fintype A] {k : ℕ} (m : Paid S A k → ℝ)
    (f : S → Fin k) (h : 0 < questionMass m f) : ∃ d : Fin k → A, 0 < m (f, d) := by
  have hlt : ∑ _d : Fin k → A, (0 : ℝ) < ∑ d : Fin k → A, m (f, d) := by
    rw [Finset.sum_const_zero]
    exact h
  obtain ⟨d, _, hd⟩ := Finset.exists_lt_of_sum_lt hlt
  exact ⟨d, hd⟩

/-- Counting facts for a list z under the prior rB: at most one entry is acceptable in
    any state, each entry has mass y/k, any other action succeeds with mass at most
    y/k^2 jointly with an entry, and with mass at most (1-y)/k when z fails. -/
def IsWitnessList {S A : Type} [Fintype S] {k : ℕ} (ok : S → A → Bool) (rB : S → ℝ)
    (y : ℝ) (z : Fin k → A) : Prop :=
  (∀ s i j, ok s (z i) = true → ok s (z j) = true → i = j) ∧
  (∀ j, ∑ s, (if ok s (z j) = true then rB s else 0) = y * (1 / (k : ℝ))) ∧
  (∀ (j : Fin k) (a : A), a ≠ z j → ∑ s, (if ok s (z j) = true ∧ ok s a = true then rB s else 0) ≤
    y * (1 / (k : ℝ)) * (1 / (k : ℝ))) ∧
  (∀ a, ∑ s, (if (∀ j, ok s (z j) = false) ∧ ok s a = true then rB s else 0) ≤
    (1 - y) * (1 / (k : ℝ)))

/-- Every question supported by a full-purchase optimum identifies the acceptable entry
    of a witness list, so no unrestricted refit of that question exceeds y under rB.
    The question is unconstrained on states where the witness list fails. -/
theorem witness_list_refit_cap {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {k : ℕ} (hk : 0 < k) (ok : S → A → Bool) {y : ℝ} (r rB : S → ℝ) (hr : IsLottery r)
    (hfull : ∀ s, 0 < r s) (hrB : IsLottery rB)
    (hlist : ∀ d : Fin k → A, ∑ s, r s * listHit ok d s ≤ y)
    (hwit : ∀ d : Fin k → A, ∑ s, r s * listHit ok d s = y → IsWitnessList ok rB y d)
    (hy : 1 ≤ y * (2 - 1 / (k : ℝ)))
    (m : Paid S A k → ℝ) (hm : IsLottery m) (hopt : ∀ s, y ≤ paidSuccess ok m s)
    (f : S → Fin k) (hf : 0 < questionMass m f) (d : Fin k → A) :
    ∑ s, rB s * hit ok s (d (f s)) ≤ y := by
  obtain ⟨z, hz⟩ := supported_decoder m f hf
  have hplan := optimal_plan_covers ok r hr hlist m hm hopt (f, z) hz
  have hcov : ∑ s, r s * listHit ok z s = y := hplan.1
  have hans : ∀ s, (∃ j, ok s (z j) = true) → ok s (z (f s)) = true :=
    fun s hex => hplan.2 s (hfull s) hex
  obtain ⟨hsep, hmass, hinside, houtside⟩ := hwit z hcov
  have hkey : ∀ (s : S) (j : Fin k),
      Iff (decide (∃ i, ok s (z i) = true) = true ∧ f s = j) (ok s (z j) = true) := by
    intro s j
    refine ⟨?_, ?_⟩
    · intro h
      have hex : ∃ i, ok s (z i) = true := of_decide_eq_true h.1
      have h1 := hans s hex
      rw [h.2] at h1
      exact h1
    · intro h
      have hex : ∃ i, ok s (z i) = true := ⟨j, h⟩
      exact ⟨decide_eq_true hex, hsep s (f s) j (hans s hex) h⟩
  have hE : ∀ s j, decide (∃ i, ok s (z i) = true) = false → ok s (z j) = false := by
    intro s j h
    have hno : ¬ ∃ i, ok s (z i) = true := of_decide_eq_false h
    by_cases hj : ok s (z j) = true
    · exact False.elim (hno ⟨j, hj⟩)
    · simpa using hj
  have hA : ∀ j, ∑ s, (if decide (∃ i, ok s (z i) = true) = true ∧ f s = j
      then rB s else 0) = y * (1 / (k : ℝ)) := by
    intro j
    refine Eq.trans ?_ (hmass j)
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : ok s (z j) = true
    · have hp := (hkey s j).mpr h
      rw [if_pos hp, if_pos h]
    · have hn : ¬ (decide (∃ i, ok s (z i) = true) = true ∧ f s = j) :=
        fun hc => h ((hkey s j).mp hc)
      rw [if_neg hn, if_neg h]
  have hI : ∀ j, d j ≠ z j →
      ∑ s, (if decide (∃ i, ok s (z i) = true) = true ∧ f s = j ∧ ok s (d j) = true
        then rB s else 0) ≤ y * (1 / (k : ℝ)) * (1 / (k : ℝ)) := by
    intro j hd
    refine le_trans (le_of_eq ?_) (hinside j (d j) hd)
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : ok s (z j) = true ∧ ok s (d j) = true
    · have hc := (hkey s j).mpr h.1
      have hp : decide (∃ i, ok s (z i) = true) = true ∧ f s = j ∧ ok s (d j) = true :=
        ⟨hc.1, hc.2, h.2⟩
      rw [if_pos hp, if_pos h]
    · have hn : ¬ (decide (∃ i, ok s (z i) = true) = true ∧ f s = j ∧
          ok s (d j) = true) :=
        fun hc => h ⟨(hkey s j).mp ⟨hc.1, hc.2.1⟩, hc.2.2⟩
      rw [if_neg hn, if_neg h]
  have hO : ∀ j, d j ≠ z j →
      ∑ s, (if decide (∃ i, ok s (z i) = true) = false ∧ ok s (d j) = true
        then rB s else 0) ≤ (1 - y) * (1 / (k : ℝ)) := by
    intro j _
    refine le_trans (le_of_eq ?_) (houtside (d j))
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : (∀ i, ok s (z i) = false) ∧ ok s (d j) = true
    · have hno : ¬ ∃ i, ok s (z i) = true := by
        intro hex
        obtain ⟨i, hi⟩ := hex
        rw [h.1 i] at hi
        exact absurd hi (by simp)
      have hp : decide (∃ i, ok s (z i) = true) = false ∧ ok s (d j) = true :=
        ⟨decide_eq_false hno, h.2⟩
      rw [if_pos hp, if_pos h]
    · have hn : ¬ (decide (∃ i, ok s (z i) = true) = false ∧ ok s (d j) = true) :=
        fun hc => h ⟨fun i => hE s i hc.1, hc.2⟩
      rw [if_neg hn, if_neg h]
  exact redirected_answer_cap hk ok rB hrB.1 y
    (fun s => decide (∃ i, ok s (z i) = true)) f z d hE hA hI hO hy

/-- A joint policy of rate j with gain at least (1-x)j, together with a prior capping
    single actions by x and refits of optimal questions by y, bounds the ratio below. -/
theorem refit_ratio_lower {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) {x y t j : ℝ}
    (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y) (hxt : x < t) (hty : t ≤ y)
    (hjoint : JointRate k ok t j) (hj : (1 - x) * j ≤ t - x)
    (rB : S → ℝ) (hrB : IsLottery rB) (hfree : ∀ a, ∑ s, rB s * hit ok s a ≤ x)
    (hpaid : ∀ m : Paid S A k → ℝ, IsLottery m → (∀ s, y ≤ paidSuccess ok m s) →
      ∀ f : S → Fin k, 0 < questionMass m f →
        ∀ d : Fin k → A, ∑ s, rB s * hit ok s (d (f s)) ≤ y) :
    (1 - x) / (y - x) ≤ qR k ok y t / qJ k ok t := by
  have hyx : 0 < y - x := by linarith
  have hbound := strict_universal_bound hk ok hx hy hxt hty
  have hJ : 0 < qJ k ok t := hbound.2.2.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr (free_value_range ok hx).2
  have hsep : SeparateRate k ok x y t ((t - x) / (y - x)) :=
    separate_exists ok hx hy hxt hty
  have hRne : (setOf (fun q : ℝ => RefitRate k ok y t q)).Nonempty :=
    ⟨(t - x) / (y - x), refit_of_separate ok hsep⟩
  have hJb : BddBelow (setOf (fun q : ℝ => JointRate k ok t q)) :=
    ⟨0, fun q hq => joint_rate_nonneg (k := k) (t := t) (q := q) ok hq⟩
  have hJj : qJ k ok t ≤ j := by
    unfold qJ
    exact csInf_le hJb hjoint
  have hR : (t - x) / (y - x) ≤ qR k ok y t := by
    unfold qR
    apply le_csInf hRne
    intro q hq
    have hq' : RefitRate k ok y t q := hq
    have h1 := refit_rate_lower ok rB hrB hfree hpaid hq'
    rw [div_le_iff₀ hyx]
    linarith [h1]
  have h2 : (1 - x) * qJ k ok t ≤ t - x :=
    le_trans (mul_le_mul_of_nonneg_left hJj hx1) hj
  have h3 : (1 - x) * qJ k ok t ≤ qR k ok y t * (y - x) :=
    le_trans h2 ((div_le_iff₀ hyx).mp hR)
  have h4 : (1 - x) / (y - x) * qJ k ok t = (1 - x) * qJ k ok t / (y - x) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  rw [le_div_iff₀ hJ, h4, div_le_iff₀ hyx]
  exact h3

/-- Combined criterion for a concrete instance. -/
theorem refit_ratio_of_witness_lists {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) {x y t j : ℝ}
    (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y) (hxt : x < t) (hty : t ≤ y)
    (hjoint : JointRate k ok t j) (hj : (1 - x) * j ≤ t - x)
    (r rB : S → ℝ) (hr : IsLottery r) (hfull : ∀ s, 0 < r s) (hrB : IsLottery rB)
    (hfree : ∀ a, ∑ s, rB s * hit ok s a ≤ x)
    (hlist : ∀ d : Fin k → A, ∑ s, r s * listHit ok d s ≤ y)
    (hwit : ∀ d : Fin k → A, ∑ s, r s * listHit ok d s = y → IsWitnessList ok rB y d)
    (hyk : 1 ≤ y * (2 - 1 / (k : ℝ))) :
    (1 - x) / (y - x) ≤ qR k ok y t / qJ k ok t := by
  have hpaid : ∀ m : Paid S A k → ℝ, IsLottery m → (∀ s, y ≤ paidSuccess ok m s) →
      ∀ f : S → Fin k, 0 < questionMass m f →
        ∀ d : Fin k → A, ∑ s, rB s * hit ok s (d (f s)) ≤ y := by
    intro m hm hopt f hf d
    exact witness_list_refit_cap (by omega) ok r rB hr hfull hrB hlist hwit hyk
      m hm hopt f hf d
  exact refit_ratio_lower hk ok hx hy hxt hty hjoint hj rB hrB hfree hpaid

/- Scalar facts at the free value 1/k, and approach to the limiting constant. -/

theorem base_range {k : ℕ} (hk : 2 ≤ k) :
    0 < 1 - 1 / (k : ℝ) ∧ 1 - 1 / (k : ℝ) < 1 := by
  have hK1 : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hKpos : (0 : ℝ) < (k : ℝ) := by linarith
  have h1 : 1 / (k : ℝ) < 1 := by
    rw [div_lt_iff₀ hKpos, one_mul]
    exact hK1
  have h2 : 0 < 1 / (k : ℝ) := one_div_pos.mpr hKpos
  exact ⟨by linarith, by linarith⟩

theorem pow_split {k : ℕ} (hk : 2 ≤ k) (a : ℝ) : a ^ k = a ^ (k - 1) * a := by
  have hsucc : k - 1 + 1 = k := by omega
  rw [← pow_succ, hsucc]

theorem pow_decay {K a : ℝ} (hKa : K * a = K - 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (K - 1 + (n : ℝ)) * a ^ n ≤ K - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ a ^ n := pow_nonneg ha0 n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    have h1 : 0 ≤ (n : ℝ) * (1 - a) * a ^ n :=
      mul_nonneg (mul_nonneg hn (sub_nonneg.mpr ha1)) hp
    have h2 : (K - 1 + ((n : ℝ) + 1)) * (a ^ n * a) =
        (K - 1 + (n : ℝ)) * a ^ n - (n : ℝ) * (1 - a) * a ^ n := by
      have h3 : (K - 1 + ((n : ℝ) + 1)) * (a ^ n * a) =
          (K * a) * a ^ n + (n : ℝ) * a * a ^ n := by linarith
      rw [h3, hKa]
      linarith
    rw [hc, pow_succ, h2]
    linarith

theorem half_of_double {K p : ℝ} (hK : 1 < K) (h : (K - 1 + (K - 1)) * p ≤ K - 1) :
    p ≤ 1 / 2 := by
  refine not_lt.mp ?_
  intro hlt
  have hpos : 0 < K - 1 := by linarith
  have h1 := mul_lt_mul_of_pos_left hlt hpos
  linarith

theorem half_power {k : ℕ} (hk : 2 ≤ k) : (1 - 1 / (k : ℝ)) ^ (k - 1) ≤ 1 / 2 := by
  obtain ⟨ha0, ha1⟩ := base_range hk
  have hK1 : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hKpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hcancel : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hKpos.ne'
  have hKa : (k : ℝ) * (1 - 1 / (k : ℝ)) = (k : ℝ) - 1 := by
    rw [mul_sub, mul_one, hcancel]
  have hle : 1 ≤ k := by omega
  have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hle, Nat.cast_one]
  have h := pow_decay hKa (le_of_lt ha0) (le_of_lt ha1) (k - 1)
  rw [hc] at h
  exact half_of_double hK1 h

theorem threshold_core {a p y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) (hy : 1 - p * a ≤ y) : 1 ≤ y * (1 + a) := by
  have h1 : (1 - p * a) * (1 + a) ≤ y * (1 + a) :=
    mul_le_mul_of_nonneg_right hy (by linarith)
  have h2 : 0 ≤ p * (1 - a) := mul_nonneg hp0 (sub_nonneg.mpr ha1)
  have h3 : 0 ≤ a * (1 - p * (1 + a)) := mul_nonneg ha0 (by linarith)
  linarith

/-- The refitting inequality needs 1 ≤ y (2 - 1/k). It holds as soon as y is at least
    the independent-draw value at x = 1/k. -/
theorem value_threshold {k : ℕ} (hk : 2 ≤ k) {y : ℝ}
    (hy : 1 - (1 - 1 / (k : ℝ)) ^ k ≤ y) : 1 ≤ y * (2 - 1 / (k : ℝ)) := by
  obtain ⟨ha0, ha1⟩ := base_range hk
  rw [pow_split hk (1 - 1 / (k : ℝ))] at hy
  have h := threshold_core (le_of_lt ha0) (le_of_lt ha1)
    (pow_nonneg (le_of_lt ha0) (k - 1)) (half_power hk) hy
  have he : y * (1 + (1 - 1 / (k : ℝ))) = y * (2 - 1 / (k : ℝ)) := by linarith
  rw [← he]
  exact h

theorem gap_algebra (r p : ℝ) : 1 - p * (1 - r) - r = (1 - r) * (1 - p) := by
  linarith

theorem gap_identity {k : ℕ} (hk : 2 ≤ k) :
    1 - (1 - 1 / (k : ℝ)) ^ k - 1 / (k : ℝ) = (1 - 1 / (k : ℝ)) * gapFactor k := by
  unfold gapFactor
  rw [pow_split hk (1 - 1 / (k : ℝ))]
  exact gap_algebra _ _

theorem ratio_core {a g c : ℝ} (ha : 0 < a) (hg : 0 < g) (hc : c < 1 / g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, 0 < w → w ≤ a * g + δ → c < a / w := by
  have hcg : c * g < 1 := (lt_div_iff₀ hg).mp hc
  by_cases h : 0 < c
  · have hgap : 0 < a * (1 - c * g) := mul_pos ha (by linarith)
    refine ⟨a * (1 - c * g) / 2 * (1 / c), mul_pos (by linarith) (one_div_pos.mpr h), ?_⟩
    intro w hw hle
    have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt h)
    have h2 : c * (a * (1 - c * g) / 2 * (1 / c)) = a * (1 - c * g) / 2 := by
      rw [mul_left_comm, mul_one_div_cancel h.ne', mul_one]
    rw [mul_add, h2] at h1
    rw [lt_div_iff₀ hw]
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro w hw _
    have h1 : 0 < a / w := div_pos ha hw
    linarith [not_lt.mp h]

/-- Every constant below the claimed supremum is exceeded by the ratio (1-x)/(y-x) at
    x = 1/k once y is close enough to the independent-draw value. -/
theorem near_sharp_value {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c < 1 / gapFactor k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 1 / (k : ℝ) < y → y ≤ 1 - (1 - 1 / (k : ℝ)) ^ k + δ →
      c < (1 - 1 / (k : ℝ)) / (y - 1 / (k : ℝ)) := by
  obtain ⟨δ, hδ, h⟩ := ratio_core (base_range hk).1 (gapFactor_pos hk) hc
  refine ⟨δ, hδ, ?_⟩
  intro y hy1 hy2
  have hid := gap_identity hk
  exact h (y - 1 / (k : ℝ)) (by linarith) (by linarith)

/-- The witness-list criterion at x = 1/k, with the condition on y derived. -/
theorem refit_ratio_uniform {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) {y t j : ℝ}
    (hx : IsFreeValue ok (1 / (k : ℝ))) (hy : IsPaidValue k ok y)
    (hxt : 1 / (k : ℝ) < t) (hty : t ≤ y) (hjoint : JointRate k ok t j)
    (hj : (1 - 1 / (k : ℝ)) * j ≤ t - 1 / (k : ℝ))
    (r rB : S → ℝ) (hr : IsLottery r) (hfull : ∀ s, 0 < r s) (hrB : IsLottery rB)
    (hfree : ∀ a, ∑ s, rB s * hit ok s a ≤ 1 / (k : ℝ))
    (hlist : ∀ d : Fin k → A, ∑ s, r s * listHit ok d s ≤ y)
    (hwit : ∀ d : Fin k → A, ∑ s, r s * listHit ok d s = y → IsWitnessList ok rB y d) :
    (1 - 1 / (k : ℝ)) / (y - 1 / (k : ℝ)) ≤ qR k ok y t / qJ k ok t := by
  obtain ⟨hb0, hb1⟩ := base_range hk
  have hdraw := independent_draws_strict hk ok hx hy (by linarith) (by linarith)
  exact refit_ratio_of_witness_lists hk ok hx hy hxt hty hjoint hj r rB hr hfull hrB
    hfree hlist hwit (value_threshold hk (le_of_lt hdraw))

/-- Conditional sharpness criterion. No qualifying instance is constructed here. -/
theorem refit_ratio_near_sharp {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c < 1 / gapFactor k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S A : Type) [Fintype S] [DecidableEq S] [Fintype A]
      [DecidableEq A] (ok : S → A → Bool) (y t j : ℝ) (r rB : S → ℝ),
      IsFreeValue ok (1 / (k : ℝ)) → IsPaidValue k ok y →
      y ≤ 1 - (1 - 1 / (k : ℝ)) ^ k + δ → 1 / (k : ℝ) < t → t ≤ y →
      JointRate k ok t j → (1 - 1 / (k : ℝ)) * j ≤ t - 1 / (k : ℝ) →
      IsLottery r → (∀ s, 0 < r s) → IsLottery rB →
      (∀ a, ∑ s, rB s * hit ok s a ≤ 1 / (k : ℝ)) →
      (∀ d : Fin k → A, ∑ s, r s * listHit ok d s ≤ y) →
      (∀ d : Fin k → A, ∑ s, r s * listHit ok d s = y → IsWitnessList ok rB y d) →
      c < qR k ok y t / qJ k ok t := by
  obtain ⟨δ, hδ, h⟩ := near_sharp_value hk hc
  refine ⟨δ, hδ, ?_⟩
  intro S A i1 i2 i3 i4 ok y t j r rB hx hy hclose hxt hty hjoint hj hr hfull hrB
    hfree hlist hwit
  exact lt_of_lt_of_le (h y (lt_of_lt_of_le hxt hty) hclose)
    (refit_ratio_uniform hk ok hx hy hxt hty hjoint hj r rB hr hfull hrB hfree hlist hwit)

/- Sensitivity to exact full-purchase optimality. -/

theorem paidSuccess_nonneg {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (v : Paid S A k → ℝ) (hv : ∀ c, 0 ≤ v c) (s : S) :
    0 ≤ paidSuccess ok v s := by
  unfold paidSuccess
  apply Finset.sum_nonneg
  intro c _
  show 0 ≤ v c * hit ok s (c.2 (c.1 s))
  exact mul_nonneg (hv c) (hit_nonneg ok s (c.2 (c.1 s)))

theorem paidSuccess_mix {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (b : ℝ) (m v : Paid S A k → ℝ) (s : S) :
    paidSuccess ok (fun c => b * m c + v c) s =
      b * paidSuccess ok m s + paidSuccess ok v s := by
  unfold paidSuccess
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  show (b * m c + v c) * paidHit ok s c =
    b * (m c * paidHit ok s c) + v c * paidHit ok s c
  linarith

/-- Mixing a full-purchase optimum with the paid part of a joint policy of rate j gives
    a question lottery whose full-purchase guarantee is at least (1-j)y and whose question
    masses support that joint policy at its own rate. -/
theorem refit_slack_rate {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y t j : ℝ} (hy : IsPaidValue k ok y) (h : JointRate k ok t j) :
    RefitRate k ok ((1 - j) * y) t j := by
  obtain ⟨⟨m, hm, hmy⟩, _⟩ := hy
  obtain ⟨u, v, hpol⟩ := h
  have hu : 0 ≤ ∑ a, u a := Finset.sum_nonneg (fun a _ => hpol.free_nonneg a)
  have hj1 : 0 ≤ 1 - j := by
    have h1 := hpol.total
    have h2 := hpol.rate
    linarith
  refine ⟨fun c => (1 - j) * m c + v c, u, v, ⟨?_, ?_⟩, ?_, ?_, hpol⟩
  · intro c
    show 0 ≤ (1 - j) * m c + v c
    exact add_nonneg (mul_nonneg hj1 (hm.1 c)) (hpol.paid_nonneg c)
  · show ∑ c, ((1 - j) * m c + v c) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm.2, hpol.rate]
    linarith
  · intro s
    show (1 - j) * y ≤ paidSuccess ok (fun c => (1 - j) * m c + v c) s
    rw [paidSuccess_mix ok (1 - j) m v s]
    have h1 := mul_le_mul_of_nonneg_left (hmy s) hj1
    have h2 := paidSuccess_nonneg ok v hpol.paid_nonneg s
    linarith
  · intro f
    unfold questionMass
    apply Finset.sum_le_sum
    intro d _
    have h1 := mul_nonneg hj1 (hm.1 (f, d))
    show v (f, d) ≤ (1 - j) * m (f, d) + v (f, d)
    linarith

theorem refit_rate_relax {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y z t q : ℝ} (hzy : z ≤ y) (h : RefitRate k ok y t q) :
    RefitRate k ok z t q := by
  obtain ⟨m, u, v, hm, hy, hmass, hpol⟩ := h
  exact ⟨m, u, v, hm, fun s => le_trans hzy (hy s), hmass, hpol⟩

/-- Exact optimality is essential. If the committed question lottery only has to guarantee
    y-e under full purchase, with e above qJ times y, the refitting penalty vanishes. -/
theorem refit_slack_value {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {x y t e : ℝ} (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y)
    (hxt : x < t) (hty : t ≤ y) (he : qJ k ok t * y < e) :
    qR k ok (y - e) t = qJ k ok t := by
  have hrange := free_value_range ok hx
  have hy0 : 0 < y := by linarith [hrange.1]
  have hsep : SeparateRate k ok x y t ((t - x) / (y - x)) :=
    separate_exists ok hx hy hxt hty
  have hjoint : JointRate k ok t ((t - x) / (y - x)) :=
    joint_of_refit ok (refit_of_separate ok hsep)
  have hJne : (setOf (fun q : ℝ => JointRate k ok t q)).Nonempty :=
    ⟨(t - x) / (y - x), hjoint⟩
  have hJb : BddBelow (setOf (fun q : ℝ => JointRate k ok t q)) :=
    ⟨0, fun q hq => joint_rate_nonneg (k := k) (t := t) (q := q) ok hq⟩
  have hRb : BddBelow (setOf (fun q : ℝ => RefitRate k ok (y - e) t q)) :=
    ⟨0, fun q hq => joint_rate_nonneg ok
      (joint_of_refit (k := k) (y := y - e) (t := t) (q := q) ok hq)⟩
  have hsmall : ∀ q : ℝ, JointRate k ok t q → q * y ≤ e → RefitRate k ok (y - e) t q := by
    intro q hq hqe
    have h1 : y - e ≤ (1 - q) * y := by linarith
    exact refit_rate_relax ok h1 (refit_slack_rate ok hy hq)
  have hex : ∃ j : ℝ, JointRate k ok t j ∧ j * y ≤ e := by
    by_cases hno : ∃ j : ℝ, JointRate k ok t j ∧ j * y ≤ e
    · exact hno
    · exfalso
      have h1 : e / y ≤ qJ k ok t := by
        unfold qJ
        apply le_csInf hJne
        intro q hq
        have hq' : JointRate k ok t q := hq
        rw [div_le_iff₀ hy0]
        refine not_lt.mp ?_
        intro hlt
        exact hno ⟨q, hq', le_of_lt hlt⟩
      have h2 : e ≤ qJ k ok t * y := (div_le_iff₀ hy0).mp h1
      linarith
  obtain ⟨j, hjr, hje⟩ := hex
  have hjR : RefitRate k ok (y - e) t j := hsmall j hjr hje
  have hRne : (setOf (fun q : ℝ => RefitRate k ok (y - e) t q)).Nonempty := ⟨j, hjR⟩
  have hcase : ∀ z : ℝ, JointRate k ok t z → z * y ≤ e → qR k ok (y - e) t ≤ z := by
    intro z hz hze
    have hzR : RefitRate k ok (y - e) t z := hsmall z hz hze
    unfold qR
    exact csInf_le hRb hzR
  have hupper : qR k ok (y - e) t ≤ qJ k ok t := by
    unfold qJ
    apply le_csInf hJne
    intro q hq
    have hq' : JointRate k ok t q := hq
    rcases le_total q j with h1 | h1
    · have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hy0)
      exact hcase q hq' (le_trans h2 hje)
    · exact le_trans (hcase j hjr hje) h1
  have hlower : qJ k ok t ≤ qR k ok (y - e) t := by
    unfold qJ qR
    apply le_csInf hRne
    intro q hq
    have hq0 : RefitRate k ok (y - e) t q := hq
    have hq' : JointRate k ok t q := joint_of_refit ok hq0
    exact csInf_le hJb hq'
  exact le_antisymm hupper hlower

/- Optimal values from a primal guarantee and a prior. -/

theorem exists_le_of_average {S : Type} [Fintype S] (r : S → ℝ) (hr : IsLottery r)
    (F : S → ℝ) (y : ℝ) (h : ∑ s, r s * F s ≤ y) : ∃ s, F s ≤ y := by
  by_cases hno : ∃ s, F s ≤ y
  · exact hno
  · exfalso
    have hall : ∀ s, y < F s := fun s => not_le.mp (fun h1 => hno ⟨s, h1⟩)
    have hpos : ∑ _s : S, (0 : ℝ) < ∑ s, r s := by
      rw [Finset.sum_const_zero, hr.2]
      exact zero_lt_one
    obtain ⟨s0, _, hs0⟩ := Finset.exists_lt_of_sum_lt hpos
    have hlt : ∑ s, r s * y < ∑ s, r s * F s := by
      apply Finset.sum_lt_sum
      · intro s _
        exact mul_le_mul_of_nonneg_left (le_of_lt (hall s)) (hr.1 s)
      · exact ⟨s0, Finset.mem_univ s0, mul_lt_mul_of_pos_left (hall s0) hs0⟩
    have h2 : ∑ s, r s * y = (∑ s, r s) * y := by rw [Finset.sum_mul]
    rw [hr.2, one_mul] at h2
    linarith

theorem free_value_of_prior {S A : Type} [Fintype S] [Fintype A] (ok : S → A → Bool)
    {x : ℝ} (r : S → ℝ) (hr : IsLottery r) (hcap : ∀ a, ∑ s, r s * hit ok s a ≤ x)
    (hex : ∃ p : A → ℝ, IsLottery p ∧ ∀ s, x ≤ freeSuccess ok p s) :
    IsFreeValue ok x := by
  refine ⟨hex, ?_⟩
  intro p hp
  refine exists_le_of_average r hr (freeSuccess ok p) x ?_
  have h1 : ∑ s, r s * freeSuccess ok p s = ∑ a, p a * (∑ s, r s * hit ok s a) :=
    average_swap r p (fun s a => hit ok s a)
  have h2 : ∑ a, p a * (∑ s, r s * hit ok s a) ≤ ∑ a, p a * x :=
    Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hcap a) (hp.1 a))
  have h3 : ∑ a, p a * x = (∑ a, p a) * x := by rw [Finset.sum_mul]
  rw [hp.2, one_mul] at h3
  exact le_trans (le_of_eq h1) (le_trans h2 (le_of_eq h3))

theorem paid_value_of_list_cap {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y : ℝ} (r : S → ℝ) (hr : IsLottery r)
    (hlist : ∀ d : Fin k → A, ∑ s, r s * listHit ok d s ≤ y)
    (hex : ∃ m : Paid S A k → ℝ, IsLottery m ∧ ∀ s, y ≤ paidSuccess ok m s) :
    IsPaidValue k ok y := by
  refine ⟨hex, ?_⟩
  intro m hm
  refine exists_le_of_average r hr (paidSuccess ok m) y ?_
  have hval : ∀ c : Paid S A k, ∑ s, r s * paidHit ok s c ≤ y := by
    intro c
    refine le_trans ?_ (hlist c.2)
    apply Finset.sum_le_sum
    intro s _
    exact mul_le_mul_of_nonneg_left (hit_le_listHit ok c.2 s (c.1 s)) (hr.1 s)
  have h1 : ∑ s, r s * paidSuccess ok m s = ∑ c, m c * (∑ s, r s * paidHit ok s c) :=
    average_swap r m (fun s c => paidHit ok s c)
  have h2 : ∑ c, m c * (∑ s, r s * paidHit ok s c) ≤ ∑ c, m c * y :=
    Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hval c) (hm.1 c))
  have h3 : ∑ c, m c * y = (∑ c, m c) * y := by rw [Finset.sum_mul]
  rw [hm.2, one_mul] at h3
  exact le_trans (le_of_eq h1) (le_trans h2 (le_of_eq h3))

/- Scalar and counting bounds for competing decoder lists. -/

theorem geometric_tail {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (r : ℕ) :
    (r : ℝ) * (c ^ r * (1 - c)) ≤ 1 - c ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hc : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    have hq : c ^ (r + 1) ≤ 1 := pow_le_one₀ h0 h1
    rw [pow_succ] at hq
    have h2 := mul_le_mul_of_nonneg_left ih h0
    have h3 : 0 ≤ (1 - c) * (1 - c ^ r * c) :=
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hq)
    rw [hc, pow_succ]
    linarith

/-- Chord inequality in the exponent. -/
theorem exponent_chord {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (r d : ℕ) :
    (r : ℝ) * (1 - c ^ (r + d)) ≤ ((r + d : ℕ) : ℝ) * (1 - c ^ r) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hc : ((r + (d + 1) : ℕ) : ℝ) = ((r + d : ℕ) : ℝ) + 1 := by
      rw [← add_assoc, Nat.cast_add (r + d) 1, Nat.cast_one]
    have hpw : c ^ (r + (d + 1)) = c ^ (r + d) * c := by
      rw [← add_assoc, pow_succ]
    have hd : c ^ d ≤ 1 := pow_le_one₀ h0 h1
    have h2 : c ^ (r + d) ≤ c ^ r := by
      have h := mul_le_mul_of_nonneg_left hd (pow_nonneg h0 r)
      rw [mul_one] at h
      rw [pow_add]
      exact h
    have h3 := geometric_tail h0 h1 r
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have h4 : (r : ℝ) * (c ^ (r + d) * (1 - c)) ≤ (r : ℝ) * (c ^ r * (1 - c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h1)) hr0
    rw [hc, hpw]
    linarith

/-- A union bound over r of the k endpoints, each of mass (1-c^k)/k, leaves a miss
    probability of at least c^r. -/
theorem union_miss_power {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {r k : ℕ} (hrk : r ≤ k)
    (hk : 0 < k) : c ^ r ≤ 1 - (r : ℝ) * ((1 - c ^ k) * (1 / (k : ℝ))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk
  have hKpos : (0 : ℝ) < ((r + d : ℕ) : ℝ) := Nat.cast_pos.mpr hk
  have hcancel : ((r + d : ℕ) : ℝ) * (1 / ((r + d : ℕ) : ℝ)) = 1 :=
    mul_one_div_cancel hKpos.ne'
  have h := mul_le_mul_of_nonneg_right (exponent_chord h0 h1 r d)
    (le_of_lt (one_div_pos.mpr hKpos))
  have h5 : ((r + d : ℕ) : ℝ) * (1 - c ^ r) * (1 / ((r + d : ℕ) : ℝ)) = 1 - c ^ r := by
    rw [mul_right_comm, hcancel, one_mul]
  rw [h5, mul_assoc] at h
  linarith

theorem choose_cast (a c : ℕ) : ((a.choose c : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) =
    (((a + 1).choose c : ℕ) : ℝ) * ((a + 1 - c : ℕ) : ℝ) := by
  have e0 : a.choose c * (a + 1) = (a + 1).choose c * (a + 1 - c) :=
    Nat.choose_mul_succ_eq a c
  have e1 : ((a.choose c * (a + 1) : ℕ) : ℝ) =
      ((a.choose c : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) := Nat.cast_mul _ _
  have e2 : (((a + 1).choose c * (a + 1 - c) : ℕ) : ℝ) =
      (((a + 1).choose c : ℕ) : ℝ) * ((a + 1 - c : ℕ) : ℝ) := Nat.cast_mul _ _
  rw [← e1, e0, e2]

theorem choose_step {a c : ℕ} {b : ℝ}
    (hb : b * ((a + 1 : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) - (c : ℝ)) :
    b * (((a + 1).choose c : ℕ) : ℝ) ≤ ((a.choose c : ℕ) : ℝ) := by
  have h2 : ((a.choose c : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) =
      (((a + 1).choose c : ℕ) : ℝ) * ((a + 1 - c : ℕ) : ℝ) := by
    exact choose_cast a c
  have h3 : ((a + 1 : ℕ) : ℝ) ≤ ((a + 1 - c : ℕ) : ℝ) + (c : ℝ) := by
    have e0 : a + 1 ≤ a + 1 - c + c := by omega
    have e1 : ((a + 1 : ℕ) : ℝ) ≤ ((a + 1 - c + c : ℕ) : ℝ) := Nat.cast_le.mpr e0
    have e2 : ((a + 1 - c + c : ℕ) : ℝ) = ((a + 1 - c : ℕ) : ℝ) + (c : ℝ) :=
      Nat.cast_add _ _
    exact le_trans e1 (le_of_eq e2)
  have hC : (0 : ℝ) ≤ (((a + 1).choose c : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h6 : b * ((a + 1 : ℕ) : ℝ) ≤ ((a + 1 - c : ℕ) : ℝ) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h6 hC
  refine not_lt.mp ?_
  intro hlt
  have h5 := mul_lt_mul_of_pos_right hlt hpos
  linarith

theorem choose_miss {D c : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hb : b * ((D + 1 : ℕ) : ℝ) ≤ ((D + 1 : ℕ) : ℝ) - (c : ℝ)) (u : ℕ) :
    b ^ u * (((D + u).choose c : ℕ) : ℝ) ≤ ((D.choose c : ℕ) : ℝ) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hc : ((D + u + 1 : ℕ) : ℝ) = ((D + 1 : ℕ) : ℝ) + (u : ℝ) := by
      have e : D + u + 1 = D + 1 + u := by omega
      rw [e, Nat.cast_add (D + 1) u]
    have hu : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    have h1 : b * ((D + u + 1 : ℕ) : ℝ) ≤ ((D + u + 1 : ℕ) : ℝ) - (c : ℝ) := by
      rw [hc]
      have h2 := mul_le_mul_of_nonneg_right hb1 hu
      linarith
    have h3 := choose_step h1
    have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hb0 u)
    have h5 : b ^ (u + 1) * (((D + (u + 1)).choose c : ℕ) : ℝ) =
        b ^ u * (b * (((D + u + 1).choose c : ℕ) : ℝ)) := by
      rw [pow_succ, ← add_assoc, mul_assoc]
    rw [h5]
    exact le_trans h4 ih

/-- The c-element subsets of an N-element set. -/
abbrev Slice (N c : ℕ) : Type := Subtype (fun T : Finset (Fin N) => T.card = c)

theorem slice_miss_card {N c : ℕ} (H : Finset (Fin N)) :
    (Finset.univ.filter (fun T : Slice N c => ∀ i, i ∈ H → ¬ i ∈ T.1)).card =
      (N - H.card).choose c := by
  obtain ⟨W, hmem, hcard⟩ : ∃ W : Finset (Fin N),
      (∀ i, Iff (i ∈ W) (¬ i ∈ H)) ∧ W.card = N - H.card := by
    have h0 := Finset.card_compl H
    rw [Fintype.card_fin] at h0
    refine ⟨_, ?_, h0⟩
    intro i
    exact Finset.mem_compl
  have h : (Finset.univ.filter (fun T : Slice N c => ∀ i, i ∈ H → ¬ i ∈ T.1)).card =
      (Finset.powersetCard c W).card := by
    apply Finset.card_bij (fun (T : Slice N c) _ => T.1)
    · intro T hT
      refine Finset.mem_powersetCard.mpr ⟨?_, T.2⟩
      intro i hi
      refine (hmem i).mpr ?_
      intro hiH
      exact (Finset.mem_filter.mp hT).2 i hiH hi
    · intro T1 _ T2 _ he
      exact Subtype.ext he
    · intro U hU
      have hU2 := Finset.mem_powersetCard.mp hU
      refine ⟨⟨U, hU2.2⟩, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i hiH hi
      exact ((hmem i).mp (hU2.1 hi)) hiH
  rw [h, Finset.card_powersetCard, hcard]

theorem slice_miss_sum {N c : ℕ} (H : Finset (Fin N)) :
    ∑ T : Slice N c, (if ∀ i, i ∈ H → ¬ i ∈ T.1 then (1 : ℝ) else 0) =
      (((N - H.card).choose c : ℕ) : ℝ) := by
  have h := slice_miss_card (c := c) H
  rw [Finset.sum_boole]
  exact congrArg (fun q : ℕ => (q : ℝ)) h

theorem slice_total {N c : ℕ} : ∑ _T : Slice N c, (1 : ℝ) = ((N.choose c : ℕ) : ℝ) := by
  have h := slice_miss_sum (c := c) (EmptyCollection.emptyCollection : Finset (Fin N))
  have e : ∑ T : Slice N c, (if ∀ i, i ∈ (EmptyCollection.emptyCollection : Finset (Fin N)) →
      ¬ i ∈ T.1 then (1 : ℝ) else 0) =
      ∑ _T : Slice N c, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro T _
    simp
  rw [e, Finset.card_empty, Nat.sub_zero] at h
  exact h

/-- Sampling without replacement. A uniform c-subset avoids H with probability at least
    b^|H| whenever b bounds the last conditional miss factor from below. -/
theorem slice_miss_bound {N c : ℕ} (H : Finset (Fin N)) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hb : b * ((N - H.card + 1 : ℕ) : ℝ) ≤ ((N - H.card + 1 : ℕ) : ℝ) - (c : ℝ)) :
    b ^ H.card * (∑ _T : Slice N c, (1 : ℝ)) ≤
      ∑ T : Slice N c, (if ∀ i, i ∈ H → ¬ i ∈ T.1 then (1 : ℝ) else 0) := by
  have hle : H.card ≤ N := by
    have h := Finset.card_le_univ H
    rw [Fintype.card_fin] at h
    exact h
  have h := choose_miss hb0 hb1 hb H.card
  rw [Nat.sub_add_cancel hle] at h
  rw [slice_miss_sum, slice_total]
  exact h

theorem slice_sum {N c : ℕ} (T : Slice N c) :
    ∑ i : Fin N, (if i ∈ T.1 then (1 : ℝ) else 0) = (c : ℝ) := by
  have h : ∑ i : Fin N, (if i ∈ T.1 then (1 : ℝ) else 0) = ((T.1.card : ℕ) : ℝ) := by
    simp
  rw [h, T.2]

theorem slice_split {n c : ℕ} (T : Slice (n + 1) c) :
    (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) +
      ∑ i : Fin n, (if Fin.succ i ∈ T.1 then (1 : ℝ) else 0) = (c : ℝ) := by
  have h := slice_sum T
  rw [Fin.sum_univ_succ] at h
  exact h

/- The explicit finite family. A state is a (m+1)-subset T of n+1 points, a label in
   Fin k, an L-subset of occupied blocks among M, and an orientation of every block.
   Point 0 in T is the type with an acceptable Y action, and then exactly m of the n
   X actions are acceptable. Otherwise m+1 of them are, and no Y action is. -/

abbrev FamState (n m k M L : ℕ) : Type :=
  Slice (n + 1) (m + 1) × (Fin k × (Slice M L × (Fin M → Fin k)))

/-- X actions, then Y actions, then Z actions given by a block and an endpoint. -/
abbrev FamAction (n k M : ℕ) : Type := Sum (Fin n) (Sum (Fin k) (Fin M × Fin k))

noncomputable def famOk (n m k M L : ℕ) (s : FamState n m k M L) (a : FamAction n k M) : Bool :=
  Sum.elim (fun i : Fin n => decide (Fin.succ i ∈ s.1.1))
    (Sum.elim (fun c : Fin k => decide ((0 : Fin (n + 1)) ∈ s.1.1 ∧ s.2.1 = c))
      (fun z : Fin M × Fin k => decide (z.1 ∈ s.2.2.1.1 ∧ s.2.2.2 z.1 = z.2))) a

/-- The Y coverage question with its decoder. -/
noncomputable def famLabel (n m k M L : ℕ) : Paid (FamState n m k M L) (FamAction n k M) k :=
  (fun s => s.2.1, fun c => Sum.inr (Sum.inl c))

/-- The question naming the orientation of the designated Z block i. -/
noncomputable def famBlock (n m k M L : ℕ) (i : Fin M) :
    Paid (FamState n m k M L) (FamAction n k M) k :=
  (fun s => s.2.2.2 i, fun c => Sum.inr (Sum.inr (i, c)))

noncomputable def famFree (n k M : ℕ) (hk : 0 < k) (o : Option (Fin n)) : FamAction n k M :=
  Option.elim o (Sum.inr (Sum.inl ⟨0, hk⟩)) (fun i => Sum.inl i)

theorem fam_hit_sample {n m k M L : ℕ} (s : FamState n m k M L) (i : Fin n) :
    hit (famOk n m k M L) s (Sum.inl i : FamAction n k M) =
      if Fin.succ i ∈ s.1.1 then (1 : ℝ) else 0 := by
  have h0 : famOk n m k M L s (Sum.inl i : FamAction n k M) =
      decide (Fin.succ i ∈ s.1.1) := rfl
  unfold hit
  rw [h0]
  by_cases h : Fin.succ i ∈ s.1.1
  · simp [h]
  · simp [h]

theorem fam_hit_label {n m k M L : ℕ} (s : FamState n m k M L) :
    hit (famOk n m k M L) s ((famLabel n m k M L).2 ((famLabel n m k M L).1 s)) =
      if (0 : Fin (n + 1)) ∈ s.1.1 then (1 : ℝ) else 0 := by
  have h0 : famOk n m k M L s ((famLabel n m k M L).2 ((famLabel n m k M L).1 s)) =
      decide ((0 : Fin (n + 1)) ∈ s.1.1 ∧ s.2.1 = s.2.1) := rfl
  unfold hit
  rw [h0]
  by_cases h : (0 : Fin (n + 1)) ∈ s.1.1
  · simp [h]
  · simp [h]

theorem fam_hit_block {n m k M L : ℕ} (s : FamState n m k M L) (i : Fin M) :
    paidHit (famOk n m k M L) s (famBlock n m k M L i) =
      if i ∈ s.2.2.1.1 then (1 : ℝ) else 0 := by
  have h0 : famOk n m k M L s
      ((famBlock n m k M L i).2 ((famBlock n m k M L i).1 s)) =
      decide (i ∈ s.2.2.1.1 ∧ s.2.2.2 i = s.2.2.2 i) := rfl
  unfold paidHit hit
  rw [h0]
  by_cases h : i ∈ s.2.2.1.1
  · simp [h]
  · simp [h]

/-- Draw one of the n+1 points uniformly. Point 0 buys the Y question and every other
    point plays its X action, so success is exactly (m+1)/(n+1) in every state. -/
theorem fam_joint {n m k M L : ℕ} (hk : 0 < k) {w : ℝ} (hw0 : 0 ≤ w)
    (hwn : ((n : ℝ) + 1) * w = 1) :
    JointRate k (famOk n m k M L) (((m : ℝ) + 1) * w) w := by
  have hw : IsLottery (fun _ : Option (Fin n) => w) := by
    refine ⟨fun _ => hw0, ?_⟩
    show ∑ _o : Option (Fin n), w = 1
    rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith
  have ht : ∀ s : FamState n m k M L, ((m : ℝ) + 1) * w ≤ ∑ o : Option (Fin n), w *
      hit (famOk n m k M L) s (if o.isNone = true then
        (famLabel n m k M L).2 ((famLabel n m k M L).1 s) else famFree n k M hk o) := by
    intro s
    have a0 : (if (none : Option (Fin n)).isNone = true then
        (famLabel n m k M L).2 ((famLabel n m k M L).1 s) else famFree n k M hk none) =
        (famLabel n m k M L).2 ((famLabel n m k M L).1 s) := by simp
    have a1 : ∀ i : Fin n, (if (some i).isNone = true then
        (famLabel n m k M L).2 ((famLabel n m k M L).1 s) else famFree n k M hk (some i)) =
        Sum.inl i := by
      intro i
      simp [famFree]
    have e2 : ∑ i : Fin n, w * hit (famOk n m k M L) s (if (some i).isNone = true then
        (famLabel n m k M L).2 ((famLabel n m k M L).1 s) else famFree n k M hk (some i)) =
        w * ∑ i : Fin n, (if Fin.succ i ∈ s.1.1 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [a1 i, fam_hit_sample s i]
    have hs := slice_split s.1
    have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hc] at hs
    rw [Fintype.sum_option, a0, fam_hit_label s, e2, ← mul_add, hs]
    exact le_of_eq (mul_comm _ _)
  have h : JointRate k (famOk n m k M L) (((m : ℝ) + 1) * w)
      (∑ o : Option (Fin n), (if o.isNone = true then w else 0)) :=
    joint_rate_of_indexed (famOk n m k M L) (((m : ℝ) + 1) * w)
      (fun _ : Option (Fin n) => w) hw (fun o => o.isNone) (famFree n k M hk)
      (fun _ => famLabel n m k M L) ht
  have hr : ∑ o : Option (Fin n), (if o.isNone = true then w else 0) = w := by
    rw [Fintype.sum_option]
    simp
  rw [hr] at h
  exact h

/-- Uniform X sampling succeeds with probability at least m/n in every state. -/
theorem fam_free_guarantee {n m k M L : ℕ} {w : ℝ} (hw0 : 0 ≤ w) (hwn : (n : ℝ) * w = 1) :
    ∃ p : FamAction n k M → ℝ, IsLottery p ∧ ∀ s : FamState n m k M L,
      (m : ℝ) * w ≤ freeSuccess (famOk n m k M L) p s := by
  have hw : IsLottery (fun _ : Fin n => w) := by
    refine ⟨fun _ => hw0, ?_⟩
    show ∑ _i : Fin n, w = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hwn
  refine ⟨push (fun _ : Fin n => w) (fun i => (Sum.inl i : FamAction n k M)),
    push_lottery _ _ hw, ?_⟩
  intro s
  have e1 : freeSuccess (famOk n m k M L)
      (push (fun _ : Fin n => w) (fun i => (Sum.inl i : FamAction n k M))) s =
      ∑ i : Fin n, w * hit (famOk n m k M L) s (Sum.inl i : FamAction n k M) :=
    push_sum (fun _ : Fin n => w) (fun i => (Sum.inl i : FamAction n k M))
      (hit (famOk n m k M L) s)
  have e2 : ∑ i : Fin n, w * hit (famOk n m k M L) s (Sum.inl i : FamAction n k M) =
      w * ∑ i : Fin n, (if Fin.succ i ∈ s.1.1 then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [fam_hit_sample s i]
  have hs := slice_split s.1
  have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [hc] at hs
  have h01 : (if (0 : Fin (n + 1)) ∈ s.1.1 then (1 : ℝ) else 0) ≤ 1 := by
    by_cases h : (0 : Fin (n + 1)) ∈ s.1.1
    · simp [h]
    · simp [h]
  have h3 : (m : ℝ) ≤ ∑ i : Fin n, (if Fin.succ i ∈ s.1.1 then (1 : ℝ) else 0) := by
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hw0
  rw [e1, e2, mul_comm (m : ℝ) w]
  exact h4

/-- Some full-purchase lottery succeeds with probability at least y in every state. -/
def PaidGuarantee {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (y : ℝ) : Prop :=
  ∃ m : Paid S A k → ℝ, IsLottery m ∧ ∀ s, y ≤ paidSuccess ok m s

theorem paid_guarantee_of_plans {S A I : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Fintype I] {k : ℕ} (ok : S → A → Bool) {y : ℝ} (w : I → ℝ)
    (hw : IsLottery w) (plan : I → Paid S A k)
    (h : ∀ s, y ≤ ∑ i, w i * paidHit ok s (plan i)) : PaidGuarantee k ok y := by
  refine ⟨push w plan, push_lottery w plan hw, ?_⟩
  intro s
  have e : paidSuccess ok (push w plan) s = ∑ i, w i * paidHit ok s (plan i) :=
    push_sum w plan (paidHit ok s)
  exact le_trans (h s) (le_of_eq e.symm)

/-- A uniformly drawn designated Z block succeeds with probability L/M in every state. -/
theorem fam_paid_guarantee {n m k M L : ℕ} {w : ℝ} (hw0 : 0 ≤ w) (hwn : (M : ℝ) * w = 1) :
    PaidGuarantee k (famOk n m k M L) ((L : ℝ) * w) := by
  have hw : IsLottery (fun _ : Fin M => w) := by
    refine ⟨fun _ => hw0, ?_⟩
    show ∑ _i : Fin M, w = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hwn
  refine paid_guarantee_of_plans (famOk n m k M L) (fun _ : Fin M => w) hw
    (famBlock n m k M L) ?_
  intro s
  have e2 : ∑ i : Fin M, w * paidHit (famOk n m k M L) s (famBlock n m k M L i) =
      w * ∑ i : Fin M, (if i ∈ s.2.2.1.1 then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [fam_hit_block s i]
  have e4 : ∑ i : Fin M, (if i ∈ s.2.2.1.1 then (1 : ℝ) else 0) = (L : ℝ) :=
    slice_sum s.2.2.1
  rw [e4] at e2
  have e3 : (L : ℝ) * w = w * (L : ℝ) := mul_comm _ _
  exact le_of_eq (e3.trans e2.symm)

theorem free_algebra {K u w e : ℝ} (hK : K * e = 1) (hw : K * u * w = 1) : u * w = e := by
  have h2 : e * (K * u * w) = e := by rw [hw, mul_one]
  have h3 : e * (K * u * w) = (K * e) * (u * w) := by linarith
  rw [hK, one_mul] at h3
  linarith

theorem target_algebra {K u w e : ℝ} (hK : K * e = 1) (hw : (K * u + 1) * w = 1) :
    (u + 1) * w - e = (1 - e) * w := by
  have h2 : e * ((K * u + 1) * w) = e := by rw [hw, mul_one]
  have h3 : e * ((K * u + 1) * w) = (K * e) * (u * w) + e * w := by linarith
  rw [hK, one_mul] at h3
  linarith

/-- Ratio of the explicit family with n = k m, assuming counting facts under two priors. -/
theorem fam_ratio_of_priors {m k M L : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hM : 0 < M)
    (hty : ((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) ≤ (L : ℝ) * (1 / (M : ℝ)))
    (r rB : FamState (k * m) m k M L → ℝ) (hr : IsLottery r) (hfull : ∀ s, 0 < r s)
    (hrB : IsLottery rB)
    (hfree : ∀ a : FamAction (k * m) k M,
      ∑ s, rB s * hit (famOk (k * m) m k M L) s a ≤ 1 / (k : ℝ))
    (hlist : ∀ d : Fin k → FamAction (k * m) k M,
      ∑ s, r s * listHit (famOk (k * m) m k M L) d s ≤ (L : ℝ) * (1 / (M : ℝ)))
    (hwit : ∀ d : Fin k → FamAction (k * m) k M,
      ∑ s, r s * listHit (famOk (k * m) m k M L) d s = (L : ℝ) * (1 / (M : ℝ)) →
        IsWitnessList (famOk (k * m) m k M L) rB ((L : ℝ) * (1 / (M : ℝ))) d) :
    (1 - 1 / (k : ℝ)) / ((L : ℝ) * (1 / (M : ℝ)) - 1 / (k : ℝ)) ≤
      qR k (famOk (k * m) m k M L) ((L : ℝ) * (1 / (M : ℝ)))
          (((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1))) /
        qJ k (famOk (k * m) m k M L)
          (((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1))) := by
  obtain ⟨hb0, _⟩ := base_range hk
  have hk0 : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnpos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk0 hm)
  have hn1 : (0 : ℝ) < ((k * m : ℕ) : ℝ) + 1 := by linarith
  have hek : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hkpos.ne'
  have hv : ((k * m : ℕ) : ℝ) * (1 / ((k * m : ℕ) : ℝ)) = 1 := mul_one_div_cancel hnpos.ne'
  have hw : (((k * m : ℕ) : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) = 1 :=
    mul_one_div_cancel hn1.ne'
  have hz : (M : ℝ) * (1 / (M : ℝ)) = 1 := mul_one_div_cancel hMpos.ne'
  have hw0 : 0 < 1 / (((k * m : ℕ) : ℝ) + 1) := one_div_pos.mpr hn1
  have hcast : ((k * m : ℕ) : ℝ) = (k : ℝ) * (m : ℝ) := Nat.cast_mul k m
  have hv2 : (k : ℝ) * (m : ℝ) * (1 / ((k * m : ℕ) : ℝ)) = 1 := by
    rw [← hcast]
    exact hv
  have hw2 : ((k : ℝ) * (m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) = 1 := by
    rw [← hcast]
    exact hw
  have hfreeval : (m : ℝ) * (1 / ((k * m : ℕ) : ℝ)) = 1 / (k : ℝ) := free_algebra hek hv2
  have htarget : ((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) - 1 / (k : ℝ) =
      (1 - 1 / (k : ℝ)) * (1 / (((k * m : ℕ) : ℝ) + 1)) := target_algebra hek hw2
  have hgain : 0 < (1 - 1 / (k : ℝ)) * (1 / (((k * m : ℕ) : ℝ) + 1)) := mul_pos hb0 hw0
  have hxt : 1 / (k : ℝ) < ((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) := by
    rw [← htarget] at hgain
    exact sub_pos.mp hgain
  have hF : IsFreeValue (famOk (k * m) m k M L) (1 / (k : ℝ)) := by
    refine free_value_of_prior (famOk (k * m) m k M L) rB hrB hfree ?_
    obtain ⟨p, hp, hps⟩ := fam_free_guarantee (n := k * m) (m := m) (k := k) (M := M)
      (L := L) (le_of_lt (one_div_pos.mpr hnpos)) hv
    exact ⟨p, hp, fun s => le_trans (le_of_eq hfreeval.symm) (hps s)⟩
  have hP : IsPaidValue k (famOk (k * m) m k M L) ((L : ℝ) * (1 / (M : ℝ))) :=
    paid_value_of_list_cap (famOk (k * m) m k M L) r hr hlist
      (fam_paid_guarantee (n := k * m) (m := m) (k := k) (M := M) (L := L)
        (le_of_lt (one_div_pos.mpr hMpos)) hz)
  have hJ := fam_joint (n := k * m) (m := m) (k := k) (M := M) (L := L) hk0
    (le_of_lt hw0) hw
  exact refit_ratio_uniform hk (famOk (k * m) m k M L) hF hP hxt hty hJ
    (le_of_eq htarget.symm) r rB hr hfull hrB hfree hlist hwit

/- Explicit priors for the family. The subset T follows chosen weights. The label, the
   occupied blocks and the orientations are uniform and independent of T. -/

theorem sum_split {P Q : Type} [Fintype P] [Fintype Q] (f : P → ℝ) (g : Q → ℝ) :
    ∑ s : P × Q, f s.1 * g s.2 = (∑ a, f a) * (∑ b, g b) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  show ∑ b, f a * g b = f a * ∑ b, g b
  rw [Finset.mul_sum]

theorem mass_one {I : Type} [Fintype I] {w : I → ℝ} (hw : IsLottery w) :
    ∑ i, w i * 1 = 1 := by
  simp only [mul_one]
  exact hw.2

theorem mass_le_one {I : Type} [Fintype I] {w : I → ℝ} (hw : IsLottery w) (f : I → ℝ)
    (hf : ∀ i, f i ≤ 1) : ∑ i, w i * f i ≤ 1 := by
  have h : ∑ i, w i * f i ≤ ∑ i, w i * 1 :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw.1 i))
  rw [mass_one hw] at h
  exact h

noncomputable def labelW (k : ℕ) (_c : Fin k) : ℝ := 1 / (k : ℝ)

noncomputable def sliceW (N c : ℕ) (_T : Slice N c) : ℝ := 1 / ((N.choose c : ℕ) : ℝ)

noncomputable def orientW (M k : ℕ) (g : Fin M → Fin k) : ℝ := ∏ i, labelW k (g i)

theorem labelW_pos {k : ℕ} (hk : 0 < k) (c : Fin k) : 0 < labelW k c := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  show (0 : ℝ) < 1 / (k : ℝ)
  exact one_div_pos.mpr hkpos

theorem label_lottery {k : ℕ} (hk : 0 < k) : IsLottery (labelW k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨fun c => le_of_lt (labelW_pos hk c), ?_⟩
  show ∑ _c : Fin k, 1 / (k : ℝ) = 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hkpos.ne'

theorem label_marginal (k : ℕ) (e : Fin k) :
    ∑ c : Fin k, labelW k c * (if c = e then (1 : ℝ) else 0) = 1 / (k : ℝ) := by
  have h : ∀ c : Fin k, labelW k c * (if c = e then (1 : ℝ) else 0) =
      if c = e then 1 / (k : ℝ) else 0 := by
    intro c
    by_cases hc : c = e
    · simp [hc, labelW]
    · simp [hc]
  rw [Finset.sum_congr rfl (fun c _ => h c)]
  simp

theorem sliceW_pos {N c : ℕ} (hc : c ≤ N) (T : Slice N c) : 0 < sliceW N c T := by
  have hpos : (0 : ℝ) < ((N.choose c : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hc)
  show (0 : ℝ) < 1 / ((N.choose c : ℕ) : ℝ)
  exact one_div_pos.mpr hpos

theorem slice_lottery {N c : ℕ} (hc : c ≤ N) : IsLottery (sliceW N c) := by
  have hpos : (0 : ℝ) < ((N.choose c : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hc)
  refine ⟨fun T => le_of_lt (sliceW_pos hc T), ?_⟩
  show ∑ T : Slice N c, sliceW N c T = 1
  have h1 : ∑ T : Slice N c, sliceW N c T =
      1 / ((N.choose c : ℕ) : ℝ) * ∑ _T : Slice N c, (1 : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    show 1 / ((N.choose c : ℕ) : ℝ) = 1 / ((N.choose c : ℕ) : ℝ) * 1
    rw [mul_one]
  rw [h1, slice_total, mul_comm]
  exact mul_one_div_cancel hpos.ne'

/-- Independent uniform orientations form a lottery, by the shared product lemma. -/
theorem orient_lottery {M k : ℕ} (hk : 0 < k) : IsLottery (orientW M k) := by
  have h := label_lottery hk
  refine ⟨?_, ?_⟩
  · intro g
    show 0 ≤ ∏ i, labelW k (g i)
    exact Finset.prod_nonneg (fun i _ => h.1 (g i))
  · show ∑ g : Fin M → Fin k, ∏ i, labelW k (g i) = 1
    exact CalibrationDecision.prod_weight_sum (labelW k) h.2

/-- Each orientation is uniform on its k endpoints, by the shared marginal lemma. -/
theorem orient_marginal {M k : ℕ} (hk : 0 < k) (i : Fin M) (e : Fin k) :
    ∑ g : Fin M → Fin k, orientW M k g * (if g i = e then (1 : ℝ) else 0) =
      1 / (k : ℝ) := by
  have h : ∑ g : Fin M → Fin k, (∏ b, labelW k (g b)) * (if g i = e then (1 : ℝ) else 0) =
      ∑ c : Fin k, labelW k c * (if c = e then (1 : ℝ) else 0) :=
    CalibrationDecision.marg1 (labelW k) (label_lottery hk).2 i
      (fun c : Fin k => if c = e then (1 : ℝ) else 0)
  exact h.trans (label_marginal k e)

theorem pascal_cast (n m : ℕ) : (((n + 1).choose (m + 1) : ℕ) : ℝ) =
    ((n.choose m : ℕ) : ℝ) + ((n.choose (m + 1) : ℕ) : ℝ) := by
  have h : (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) :=
    Nat.choose_succ_succ n m
  rw [h, Nat.cast_add]

/-- Number of (m+1)-subsets of n+1 points containing a given point. -/
theorem slice_count_mem {n m : ℕ} (a : Fin (n + 1)) :
    ∑ T : Slice (n + 1) (m + 1), (if a ∈ T.1 then (1 : ℝ) else 0) =
      ((n.choose m : ℕ) : ℝ) := by
  have h := slice_miss_sum (c := m + 1) (Singleton.singleton a : Finset (Fin (n + 1)))
  rw [Finset.card_singleton, Nat.add_sub_cancel] at h
  have ht := slice_total (N := n + 1) (c := m + 1)
  have hadd : (∑ T : Slice (n + 1) (m + 1), (if a ∈ T.1 then (1 : ℝ) else 0)) +
      ∑ T : Slice (n + 1) (m + 1),
        (if ∀ i, i ∈ (Singleton.singleton a : Finset (Fin (n + 1))) →
          ¬ i ∈ T.1 then (1 : ℝ) else 0) =
      ∑ _T : Slice (n + 1) (m + 1), (1 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    by_cases h0 : a ∈ T.1
    · simp [h0]
    · simp [h0]
  rw [h, ht, pascal_cast n m] at hadd
  linarith

/-- Inclusion-exclusion count of the (m+1)-subsets containing two given points. -/
theorem slice_count_pair {n m : ℕ} {a b : Fin (n + 1 + 1)} (hab : a ≠ b) :
    (∑ T : Slice (n + 1 + 1) (m + 1), (if a ∈ T.1 ∧ b ∈ T.1 then (1 : ℝ) else 0)) +
      ((n.choose m : ℕ) : ℝ) = (((n + 1).choose m : ℕ) : ℝ) := by
  have h1 := slice_miss_sum (c := m + 1) (Singleton.singleton b : Finset (Fin (n + 1 + 1)))
  rw [Finset.card_singleton, Nat.add_sub_cancel] at h1
  have h2 := slice_miss_sum (c := m + 1)
    (Insert.insert a (Singleton.singleton b) : Finset (Fin (n + 1 + 1)))
  have hn : n + 1 + 1 - 2 = n := by omega
  rw [Finset.card_pair hab, hn] at h2
  have h3 := slice_count_mem (n := n + 1) (m := m) a
  have hadd : (∑ T : Slice (n + 1 + 1) (m + 1),
        (if a ∈ T.1 ∧ b ∈ T.1 then (1 : ℝ) else 0)) +
      ∑ T : Slice (n + 1 + 1) (m + 1),
        (if ∀ i, i ∈ (Singleton.singleton b : Finset (Fin (n + 1 + 1))) →
          ¬ i ∈ T.1 then (1 : ℝ) else 0) =
      (∑ T : Slice (n + 1 + 1) (m + 1), (if a ∈ T.1 then (1 : ℝ) else 0)) +
      ∑ T : Slice (n + 1 + 1) (m + 1),
        (if ∀ i, i ∈ (Insert.insert a (Singleton.singleton b) : Finset (Fin (n + 1 + 1))) →
          ¬ i ∈ T.1 then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    by_cases ha : a ∈ T.1
    · by_cases hb : b ∈ T.1
      · simp [ha, hb]
      · simp [ha, hb]
    · by_cases hb : b ∈ T.1
      · simp [ha, hb]
      · simp [ha, hb]
  rw [h1, h2, h3, pascal_cast n m] at hadd
  linarith

theorem ratio_algebra {C D P N u e : ℝ} (hC : 0 < C) (hN : 0 < N) (hP : P + D = C)
    (hD : D * N = C * (N - u)) (he : N * e = u) : 1 / C * P = e := by
  have h1 : P * N = C * e * N := by
    have h2 : P * N = C * N - D * N := by
      rw [← hP]
      linarith
    rw [h2, hD, ← he]
    linarith
  have h4 : P = C * e := mul_right_cancel₀ hN.ne' h1
  rw [h4, ← mul_assoc, mul_comm (1 / C) C, mul_one_div_cancel hC.ne', one_mul]

/-- Uniform weights on the subsets containing point 0, the states with a Y action. -/
noncomputable def typeB (n m : ℕ) (T : Slice (n + 1) (m + 1)) : ℝ :=
  if (0 : Fin (n + 1)) ∈ T.1 then 1 / ((n.choose m : ℕ) : ℝ) else 0

theorem typeB_lottery {n m : ℕ} (hmn : m ≤ n) : IsLottery (typeB n m) := by
  have hC : (0 : ℝ) < ((n.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hw : (0 : ℝ) ≤ 1 / ((n.choose m : ℕ) : ℝ) := le_of_lt (one_div_pos.mpr hC)
  refine ⟨?_, ?_⟩
  · intro T
    by_cases h : (0 : Fin (n + 1)) ∈ T.1
    · have e : typeB n m T = 1 / ((n.choose m : ℕ) : ℝ) := by
        unfold typeB
        rw [if_pos h]
      exact le_trans hw (le_of_eq e.symm)
    · have e : typeB n m T = 0 := by
        unfold typeB
        rw [if_neg h]
      exact le_of_eq e.symm
  · show ∑ T : Slice (n + 1) (m + 1), typeB n m T = 1
    have e1 : ∑ T : Slice (n + 1) (m + 1), typeB n m T = 1 / ((n.choose m : ℕ) : ℝ) *
        ∑ T : Slice (n + 1) (m + 1), (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      unfold typeB
      by_cases h : (0 : Fin (n + 1)) ∈ T.1
      · simp [h]
      · simp [h]
    rw [e1, slice_count_mem (n := n) (m := m) (0 : Fin (n + 1)), mul_comm]
    exact mul_one_div_cancel hC.ne'

theorem typeB_zero {n m : ℕ} (hmn : m ≤ n) :
    ∑ T : Slice (n + 1) (m + 1), typeB n m T *
      (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) = 1 := by
  have e : ∑ T : Slice (n + 1) (m + 1), typeB n m T *
      (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) =
      ∑ T : Slice (n + 1) (m + 1), typeB n m T := by
    apply Finset.sum_congr rfl
    intro T _
    unfold typeB
    by_cases h : (0 : Fin (n + 1)) ∈ T.1
    · simp [h]
    · simp [h]
  exact e.trans (typeB_lottery hmn).2

/-- Given point 0, every other point lies in T with probability exactly m/n. -/
theorem typeB_sample {n m : ℕ} (hn : 0 < n) (hmn : m ≤ n) {e : ℝ}
    (he : (n : ℝ) * e = (m : ℝ)) (i : Fin n) :
    ∑ T : Slice (n + 1) (m + 1), typeB n m T *
      (if Fin.succ i ∈ T.1 then (1 : ℝ) else 0) = e := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have hC : (0 : ℝ) < (((p + 1).choose m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hN : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn
  have hP : (∑ T : Slice (p + 1 + 1) (m + 1),
      (if (0 : Fin (p + 1 + 1)) ∈ T.1 ∧ Fin.succ i ∈ T.1 then (1 : ℝ) else 0)) +
      ((p.choose m : ℕ) : ℝ) = (((p + 1).choose m : ℕ) : ℝ) :=
    slice_count_pair (Ne.symm (Fin.succ_ne_zero i))
  have hD := choose_cast p m
  rw [Nat.cast_sub hmn] at hD
  have e1 : ∑ T : Slice (p + 1 + 1) (m + 1), typeB (p + 1) m T *
      (if Fin.succ i ∈ T.1 then (1 : ℝ) else 0) =
      1 / (((p + 1).choose m : ℕ) : ℝ) * ∑ T : Slice (p + 1 + 1) (m + 1),
        (if (0 : Fin (p + 1 + 1)) ∈ T.1 ∧ Fin.succ i ∈ T.1 then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    unfold typeB
    by_cases h0 : (0 : Fin (p + 1 + 1)) ∈ T.1
    · by_cases h1 : Fin.succ i ∈ T.1
      · simp [h0, h1]
      · simp [h0, h1]
    · simp [h0]
  rw [e1]
  exact ratio_algebra hC hN hP hD he

/-- Product prior on the family with weights tau on the subset T. -/
noncomputable def famPrior (n m k M L : ℕ) (tau : Slice (n + 1) (m + 1) → ℝ)
    (s : FamState n m k M L) : ℝ :=
  tau s.1 * (labelW k s.2.1 * (sliceW M L s.2.2.1 * orientW M k s.2.2.2))

/-- Independence. Averages of product functions factor over the four state coordinates. -/
theorem fam_factor {n m k M L : ℕ} (tau f1 : Slice (n + 1) (m + 1) → ℝ) (f2 : Fin k → ℝ)
    (f3 : Slice M L → ℝ) (f4 : (Fin M → Fin k) → ℝ) :
    ∑ s : FamState n m k M L, famPrior n m k M L tau s *
        (f1 s.1 * (f2 s.2.1 * (f3 s.2.2.1 * f4 s.2.2.2))) =
      (∑ T : Slice (n + 1) (m + 1), tau T * f1 T) * ((∑ c : Fin k, labelW k c * f2 c) *
        ((∑ O : Slice M L, sliceW M L O * f3 O) *
          ∑ g : Fin M → Fin k, orientW M k g * f4 g)) := by
  rw [← sum_split, ← sum_split, ← sum_split]
  apply Finset.sum_congr rfl
  intro s _
  unfold famPrior
  linarith

theorem famPrior_lottery {n m k M L : ℕ} {tau : Slice (n + 1) (m + 1) → ℝ}
    (htau : IsLottery tau) (hk : 0 < k) (hL : L ≤ M) :
    IsLottery (famPrior n m k M L tau) := by
  have h2 := label_lottery hk
  have h3 := slice_lottery hL
  have h4 := orient_lottery (M := M) hk
  refine ⟨?_, ?_⟩
  · intro s
    show 0 ≤ tau s.1 * (labelW k s.2.1 * (sliceW M L s.2.2.1 * orientW M k s.2.2.2))
    exact mul_nonneg (htau.1 _) (mul_nonneg (h2.1 _) (mul_nonneg (h3.1 _) (h4.1 _)))
  · have h : ∑ s : FamState n m k M L, famPrior n m k M L tau s * (1 * (1 * (1 * 1))) =
        (∑ T : Slice (n + 1) (m + 1), tau T * 1) * ((∑ c : Fin k, labelW k c * 1) *
          ((∑ O : Slice M L, sliceW M L O * 1) *
            ∑ g : Fin M → Fin k, orientW M k g * 1)) :=
      fam_factor tau (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    rw [mass_one htau, mass_one h2, mass_one h3, mass_one h4] at h
    have e : ∑ s : FamState n m k M L, famPrior n m k M L tau s =
        ∑ s : FamState n m k M L, famPrior n m k M L tau s * (1 * (1 * (1 * 1))) := by
      apply Finset.sum_congr rfl
      intro s _
      linarith
    refine e.trans (h.trans ?_)
    simp only [one_mul, mul_one]

/-- The uniform prior charges every state. -/
theorem famPrior_pos {n m k M L : ℕ} (hk : 0 < k) (hmn : m ≤ n) (hL : L ≤ M)
    (s : FamState n m k M L) :
    0 < famPrior n m k M L (sliceW (n + 1) (m + 1)) s := by
  have h1 := sliceW_pos (Nat.add_le_add_right hmn 1) s.1
  have h2 := labelW_pos hk s.2.1
  have h3 := sliceW_pos hL s.2.2.1
  have h4 : 0 < orientW M k s.2.2.2 := by
    show 0 < ∏ i, labelW k (s.2.2.2 i)
    exact Finset.prod_pos (fun i _ => labelW_pos hk (s.2.2.2 i))
  show 0 < sliceW (n + 1) (m + 1) s.1 *
    (labelW k s.2.1 * (sliceW M L s.2.2.1 * orientW M k s.2.2.2))
  exact mul_pos h1 (mul_pos h2 (mul_pos h3 h4))

theorem fam_hit_answer {n m k M L : ℕ} (s : FamState n m k M L) (c : Fin k) :
    hit (famOk n m k M L) s (Sum.inr (Sum.inl c) : FamAction n k M) =
      (if (0 : Fin (n + 1)) ∈ s.1.1 then (1 : ℝ) else 0) *
        (if s.2.1 = c then (1 : ℝ) else 0) := by
  have h0 : famOk n m k M L s (Sum.inr (Sum.inl c) : FamAction n k M) =
      decide ((0 : Fin (n + 1)) ∈ s.1.1 ∧ s.2.1 = c) := rfl
  unfold hit
  rw [h0]
  by_cases h : (0 : Fin (n + 1)) ∈ s.1.1
  · by_cases h1 : s.2.1 = c
    · simp [h, h1]
    · simp [h, h1]
  · simp [h]

theorem fam_hit_endpoint {n m k M L : ℕ} (s : FamState n m k M L) (z : Fin M × Fin k) :
    hit (famOk n m k M L) s (Sum.inr (Sum.inr z) : FamAction n k M) =
      (if z.1 ∈ s.2.2.1.1 then (1 : ℝ) else 0) *
        (if s.2.2.2 z.1 = z.2 then (1 : ℝ) else 0) := by
  have h0 : famOk n m k M L s (Sum.inr (Sum.inr z) : FamAction n k M) =
      decide (z.1 ∈ s.2.2.1.1 ∧ s.2.2.2 z.1 = z.2) := rfl
  unfold hit
  rw [h0]
  by_cases h : z.1 ∈ s.2.2.1.1
  · by_cases h1 : s.2.2.2 z.1 = z.2
    · simp [h, h1]
    · simp [h, h1]
  · simp [h]

/-- Under the type B prior no single action succeeds with probability above 1/k. -/
theorem fam_free_cap {n m k M L : ℕ} (hk : 0 < k) (hn : 0 < n) (hmn : m ≤ n) (hL : L ≤ M)
    (he : (n : ℝ) * (1 / (k : ℝ)) = (m : ℝ)) (a : FamAction n k M) :
    ∑ s : FamState n m k M L, famPrior n m k M L (typeB n m) s *
      hit (famOk n m k M L) s a ≤ 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) ≤ 1 / (k : ℝ) := le_of_lt (one_div_pos.mpr (Nat.cast_pos.mpr hk))
  have h1 := mass_one (typeB_lottery hmn)
  have h2 := mass_one (label_lottery hk)
  have h3 := mass_one (slice_lottery hL)
  have h4 := mass_one (orient_lottery (M := M) hk)
  cases a with
  | inl i =>
    have e2 : ∑ s : FamState n m k M L, famPrior n m k M L (typeB n m) s *
          ((if Fin.succ i ∈ s.1.1 then (1 : ℝ) else 0) * (1 * (1 * 1))) =
        (∑ T : Slice (n + 1) (m + 1), typeB n m T *
          (if Fin.succ i ∈ T.1 then (1 : ℝ) else 0)) *
          ((∑ c : Fin k, labelW k c * 1) * ((∑ O : Slice M L, sliceW M L O * 1) *
            ∑ g : Fin M → Fin k, orientW M k g * 1)) :=
      fam_factor (typeB n m)
        (fun T : Slice (n + 1) (m + 1) => if Fin.succ i ∈ T.1 then (1 : ℝ) else 0)
        (fun _ => 1) (fun _ => 1) (fun _ => 1)
    rw [typeB_sample hn hmn he i, h2, h3, h4] at e2
    simp only [one_mul, mul_one] at e2
    simp only [fam_hit_sample]
    exact le_of_eq e2
  | inr b =>
    cases b with
    | inl c =>
      have e2 : ∑ s : FamState n m k M L, famPrior n m k M L (typeB n m) s *
            ((if (0 : Fin (n + 1)) ∈ s.1.1 then (1 : ℝ) else 0) *
              ((if s.2.1 = c then (1 : ℝ) else 0) * (1 * 1))) =
          (∑ T : Slice (n + 1) (m + 1), typeB n m T *
            (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0)) *
            ((∑ d : Fin k, labelW k d * (if d = c then (1 : ℝ) else 0)) *
              ((∑ O : Slice M L, sliceW M L O * 1) *
                ∑ g : Fin M → Fin k, orientW M k g * 1)) :=
        fam_factor (typeB n m)
          (fun T : Slice (n + 1) (m + 1) =>
            if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0)
          (fun d : Fin k => if d = c then (1 : ℝ) else 0) (fun _ => 1) (fun _ => 1)
      rw [typeB_zero hmn, label_marginal k c, h3, h4] at e2
      simp only [one_mul, mul_one] at e2
      simp only [fam_hit_answer]
      exact le_of_eq e2
    | inr z =>
      have e2 : ∑ s : FamState n m k M L, famPrior n m k M L (typeB n m) s *
            (1 * (1 * ((if z.1 ∈ s.2.2.1.1 then (1 : ℝ) else 0) *
              (if s.2.2.2 z.1 = z.2 then (1 : ℝ) else 0)))) =
          (∑ T : Slice (n + 1) (m + 1), typeB n m T * 1) *
            ((∑ d : Fin k, labelW k d * 1) *
              ((∑ O : Slice M L, sliceW M L O * (if z.1 ∈ O.1 then (1 : ℝ) else 0)) *
                ∑ g : Fin M → Fin k, orientW M k g *
                  (if g z.1 = z.2 then (1 : ℝ) else 0))) :=
        fam_factor (typeB n m) (fun _ => 1) (fun _ => 1)
          (fun O : Slice M L => if z.1 ∈ O.1 then (1 : ℝ) else 0)
          (fun g : Fin M → Fin k => if g z.1 = z.2 then (1 : ℝ) else 0)
      rw [h1, h2, orient_marginal hk z.1 z.2] at e2
      have h5 : ∑ O : Slice M L, sliceW M L O *
          (if z.1 ∈ O.1 then (1 : ℝ) else 0) ≤ 1 := by
        refine mass_le_one (slice_lottery hL)
          (fun O : Slice M L => if z.1 ∈ O.1 then (1 : ℝ) else 0) ?_
        intro O
        show (if z.1 ∈ O.1 then (1 : ℝ) else 0) ≤ 1
        by_cases h : z.1 ∈ O.1
        · simp [h]
        · simp [h]
      have h6 := mul_le_mul_of_nonneg_right h5 hk0
      rw [one_mul] at h6
      simp only [one_mul] at e2
      simp only [fam_hit_endpoint]
      exact le_trans (le_of_eq e2) h6

/-- A uniformly drawn L-subset of M blocks occupies any given block with probability
    exactly L/M. -/
theorem slice_occupancy {M L : ℕ} (hL : L ≤ M) (i : Fin M) :
    ∑ O : Slice M L, sliceW M L O * (if i ∈ O.1 then (1 : ℝ) else 0) =
      (L : ℝ) * (1 / (M : ℝ)) := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le i.1) i.2
  obtain ⟨p, rfl⟩ : ∃ p, M = p + 1 := ⟨M - 1, by omega⟩
  have hC : (0 : ℝ) < (((p + 1).choose L : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hL)
  have hN : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hM
  have h := slice_miss_sum (c := L) (Singleton.singleton i : Finset (Fin (p + 1)))
  rw [Finset.card_singleton, Nat.add_sub_cancel] at h
  have ht := slice_total (N := p + 1) (c := L)
  have hP : (∑ O : Slice (p + 1) L, (if i ∈ O.1 then (1 : ℝ) else 0)) +
      ∑ O : Slice (p + 1) L,
        (if ∀ j, j ∈ (Singleton.singleton i : Finset (Fin (p + 1))) →
          ¬ j ∈ O.1 then (1 : ℝ) else 0) =
      ∑ _O : Slice (p + 1) L, (1 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro O _
    by_cases h0 : i ∈ O.1
    · simp [h0]
    · simp [h0]
  rw [h, ht] at hP
  have hD := choose_cast p L
  rw [Nat.cast_sub hL] at hD
  have he : ((p + 1 : ℕ) : ℝ) * ((L : ℝ) * (1 / ((p + 1 : ℕ) : ℝ))) = (L : ℝ) := by
    rw [mul_left_comm, mul_one_div_cancel hN.ne', mul_one]
  have e1 : ∑ O : Slice (p + 1) L, sliceW (p + 1) L O *
      (if i ∈ O.1 then (1 : ℝ) else 0) =
      1 / (((p + 1).choose L : ℕ) : ℝ) *
        ∑ O : Slice (p + 1) L, (if i ∈ O.1 then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro O _
    rfl
  rw [e1]
  exact ratio_algebra hC hN hP hD he

/-- Success of a Z endpoint is independent of any weight V on the sampled subset and has
    probability exactly (L/M)(1/k). -/
theorem fam_endpoint_mass {n m k M L : ℕ} (hk : 0 < k) (hL : L ≤ M)
    (tau V : Slice (n + 1) (m + 1) → ℝ) (z : Fin M × Fin k) :
    ∑ s : FamState n m k M L, famPrior n m k M L tau s *
        (V s.1 * hit (famOk n m k M L) s (Sum.inr (Sum.inr z) : FamAction n k M)) =
      (∑ T : Slice (n + 1) (m + 1), tau T * V T) *
        ((L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ))) := by
  have h2 := mass_one (label_lottery hk)
  have e2 : ∑ s : FamState n m k M L, famPrior n m k M L tau s *
        (V s.1 * (1 * ((if z.1 ∈ s.2.2.1.1 then (1 : ℝ) else 0) *
          (if s.2.2.2 z.1 = z.2 then (1 : ℝ) else 0)))) =
      (∑ T : Slice (n + 1) (m + 1), tau T * V T) *
        ((∑ d : Fin k, labelW k d * 1) *
          ((∑ O : Slice M L, sliceW M L O * (if z.1 ∈ O.1 then (1 : ℝ) else 0)) *
            ∑ g : Fin M → Fin k, orientW M k g *
              (if g z.1 = z.2 then (1 : ℝ) else 0))) :=
    fam_factor tau V (fun _ => 1)
      (fun O : Slice M L => if z.1 ∈ O.1 then (1 : ℝ) else 0)
      (fun g : Fin M → Fin k => if g z.1 = z.2 then (1 : ℝ) else 0)
  rw [h2, slice_occupancy hL z.1, orient_marginal hk z.1 z.2] at e2
  simp only [one_mul] at e2
  simp only [fam_hit_endpoint]
  exact e2

/-- The entry-mass clause of IsWitnessList for every Z endpoint under the type B prior. -/
theorem fam_entry_mass {n m k M L : ℕ} (hk : 0 < k) (hmn : m ≤ n) (hL : L ≤ M)
    (z : Fin M × Fin k) :
    ∑ s : FamState n m k M L,
        (if famOk n m k M L s (Sum.inr (Sum.inr z) : FamAction n k M) = true
          then famPrior n m k M L (typeB n m) s else 0) =
      (L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)) := by
  have h : ∑ s : FamState n m k M L, famPrior n m k M L (typeB n m) s *
        (1 * hit (famOk n m k M L) s (Sum.inr (Sum.inr z) : FamAction n k M)) =
      (∑ T : Slice (n + 1) (m + 1), typeB n m T * 1) *
        ((L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ))) :=
    fam_endpoint_mass hk hL (typeB n m) (fun _ => 1) z
  rw [mass_one (typeB_lottery hmn), one_mul] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : famOk n m k M L s (Sum.inr (Sum.inr z) : FamAction n k M) = true <;>
    simp [hit, hs]

theorem fam_point_mass {n m k M L : ℕ} (hk : 0 < k) (hL : L ≤ M)
    (tau V : Slice (n + 1) (m + 1) → ℝ) :
    ∑ s : FamState n m k M L, famPrior n m k M L tau s * V s.1 =
      ∑ T : Slice (n + 1) (m + 1), tau T * V T := by
  have h : ∑ s : FamState n m k M L, famPrior n m k M L tau s * (V s.1 * (1 * (1 * 1))) =
      (∑ T : Slice (n + 1) (m + 1), tau T * V T) * ((∑ c : Fin k, labelW k c * 1) *
        ((∑ O : Slice M L, sliceW M L O * 1) * ∑ g : Fin M → Fin k, orientW M k g * 1)) :=
    fam_factor tau V (fun _ => 1) (fun _ => 1) (fun _ => 1)
  rw [mass_one (label_lottery hk), mass_one (slice_lottery hL),
    mass_one (orient_lottery (M := M) hk)] at h
  simp only [mul_one] at h
  exact h

/-- Indicator that the sampled subset T avoids H. -/
noncomputable def avoid {N c : ℕ} (H : Finset (Fin N)) (T : Slice N c) : ℝ :=
  if ∀ i, i ∈ H → ¬ i ∈ T.1 then 1 else 0

theorem avoid_cases {N c : ℕ} (H : Finset (Fin N)) (T : Slice N c) :
    ((∀ i, i ∈ H → ¬ i ∈ T.1) ∧ avoid H T = 1) ∨ avoid H T = 0 := by
  unfold avoid
  by_cases h : ∀ i, i ∈ H → ¬ i ∈ T.1
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr (if_neg h)

theorem slice_avoid {N c : ℕ} (hc : c ≤ N) (H : Finset (Fin N)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1)
    (hb : b * ((N - H.card + 1 : ℕ) : ℝ) ≤ ((N - H.card + 1 : ℕ) : ℝ) - (c : ℝ)) :
    b ^ H.card ≤ ∑ T : Slice N c, sliceW N c T * avoid H T := by
  have hC : (0 : ℝ) < ((N.choose c : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hc)
  have h := mul_le_mul_of_nonneg_left (slice_miss_bound H hb0 hb1 hb)
    (le_of_lt (one_div_pos.mpr hC))
  rw [slice_total, mul_left_comm,
    mul_comm (1 / ((N.choose c : ℕ) : ℝ)) ((N.choose c : ℕ) : ℝ),
    mul_one_div_cancel hC.ne', mul_one, Finset.mul_sum] at h
  exact h

/-- The miss bound b^p c^z is at least c^k, strictly when p is positive. -/
theorem list_scalar {A v u b c : ℝ} {p z k : ℕ} (hc : 0 < c) (hcb : c < b) (hb1 : b ≤ 1)
    (hpk : p + z ≤ k) (hv : b ^ p ≤ v) (hu : c ^ z ≤ u) (hA : A ≤ 1 - v * u) :
    A ≤ 1 - c ^ k ∧ (A = 1 - c ^ k → p = 0) := by
  have hc0 : 0 ≤ c := le_of_lt hc
  have hb0 : 0 ≤ b := by linarith
  have hz : 0 < c ^ z := pow_pos hc z
  have h1 := mul_le_mul_of_nonneg_right hv (le_of_lt hz)
  have h2 := mul_le_mul_of_nonneg_left hu (le_trans (pow_nonneg hb0 p) hv)
  have h3 : c ^ k ≤ c ^ p * c ^ z := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hpk
    have he : c ^ e ≤ 1 := pow_le_one₀ hc0 (by linarith)
    have h := mul_le_mul_of_nonneg_left he (pow_nonneg hc0 (p + z))
    rw [mul_one, ← pow_add, pow_add c p z] at h
    exact h
  have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 (le_of_lt hcb) p) (le_of_lt hz)
  refine ⟨by linarith, fun hAe => ?_⟩
  by_cases hp : p = 0
  · exact hp
  · have h6 := mul_lt_mul_of_pos_right (pow_strict hc0 hcb (by omega : 1 ≤ p)) hz
    exfalso
    linarith

def IsEndpoint {n k M : ℕ} (a : FamAction n k M) : Prop :=
  ∃ e : Fin M × Fin k, a = (Sum.inr (Sum.inr e) : FamAction n k M)

/-- An action is a Z endpoint or fails whenever one fixed sampled point is absent. -/
theorem fam_action_cases {n m k M L : ℕ} (a : FamAction n k M) :
    (∃ x : Fin (n + 1), ∀ s : FamState n m k M L, ¬ x ∈ s.1.1 →
      hit (famOk n m k M L) s a = 0) ∨ IsEndpoint a := by
  cases a with
  | inl i =>
    refine Or.inl ⟨Fin.succ i, fun s h => ?_⟩
    rw [fam_hit_sample s i, if_neg h]
  | inr b =>
    cases b with
    | inl c =>
      refine Or.inl ⟨0, fun s h => ?_⟩
      rw [fam_hit_answer s c, if_neg h, zero_mul]
    | inr e => exact Or.inr ⟨e, rfl⟩

/-- Profile of a list. When T avoids H only z Z endpoints can succeed, with total S. -/
theorem fam_profile {n m k M L : ℕ} (hk : 0 < k) (hL : L ≤ M) :
    ∀ (r : ℕ) (d : Fin r → FamAction n k M), ∃ (H : Finset (Fin (n + 1))) (z : ℕ)
      (S : FamState n m k M L → ℝ), H.card + z ≤ r ∧ (∀ s, 0 ≤ S s) ∧
      (∀ (s : FamState n m k M L) (j : Fin r), (∀ i, i ∈ H → ¬ i ∈ s.1.1) →
        hit (famOk n m k M L) s (d j) ≤ S s) ∧
      (∀ tau V : Slice (n + 1) (m + 1) → ℝ,
        ∑ s : FamState n m k M L, famPrior n m k M L tau s * (V s.1 * S s) =
          (∑ T : Slice (n + 1) (m + 1), tau T * V T) *
            ((z : ℝ) * ((L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ))))) ∧
      (H.card = 0 → ∀ j, IsEndpoint (d j)) := by
  intro r
  induction r with
  | zero =>
    intro d
    refine ⟨EmptyCollection.emptyCollection, 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro _
      exact le_refl _
    · intro _ j
      exact j.elim0
    · intro tau V
      simp
    · intro _ j
      exact j.elim0
  | succ r ih =>
    intro d
    obtain ⟨H, z, S, hcard, hS, hhit, hmass, hpure⟩ := ih (fun j => d (Fin.succ j))
    rcases fam_action_cases (m := m) (L := L) (d 0) with ⟨x, hx⟩ | ⟨e, he⟩
    · refine ⟨Insert.insert x H, z, S, ?_, hS, ?_, hmass, ?_⟩
      · have h := Finset.card_insert_le x H
        omega
      · intro s j h
        have h1 : ∀ i, i ∈ H → ¬ i ∈ s.1.1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
        have h2 : hit (famOk n m k M L) s (d 0) ≤ S s :=
          le_trans (le_of_eq (hx s (h x (Finset.mem_insert_self x H)))) (hS s)
        exact Fin.cases (motive := fun j => hit (famOk n m k M L) s (d j) ≤ S s) h2
          (fun i => hhit s i h1) j
      · intro h0
        have h1 : 0 < (Insert.insert x H : Finset (Fin (n + 1))).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_insert_self x H⟩
        exfalso
        omega
    · have h0 := fun s : FamState n m k M L => hit_nonneg (famOk n m k M L) s (d 0)
      refine ⟨H, z + 1, fun s => hit (famOk n m k M L) s (d 0) + S s, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · intro s
        exact add_nonneg (h0 s) (hS s)
      · intro s j h
        exact Fin.cases (motive := fun j => hit (famOk n m k M L) s (d j) ≤
            hit (famOk n m k M L) s (d 0) + S s) (le_add_of_nonneg_right (hS s))
          (fun i => le_trans (hhit s i h) (le_add_of_nonneg_left (h0 s))) j
      · intro tau V
        have h1 := fam_endpoint_mass hk hL tau V e
        rw [← he] at h1
        have h2 := hmass tau V
        simp only [mul_add, Finset.sum_add_distrib]
        rw [h1, h2, Nat.cast_add, Nat.cast_one]
        linarith
      · intro hH j
        exact Fin.cases (motive := fun j => IsEndpoint (d j)) ⟨e, he⟩
          (fun i => hpure hH i) j

/-- Average coverage of a k-action list under the uniform prior. -/
noncomputable def famCov (n m k M L : ℕ) (d : Fin k → FamAction n k M) : ℝ :=
  ∑ s : FamState n m k M L, famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
    listHit (famOk n m k M L) d s

/-- Every k-action list has coverage at most L/M = 1 - c^k. Equality forces Z endpoints. -/
theorem fam_list_cap {n m k M L : ℕ} {b c : ℝ} (hk : 0 < k) (hmn : m ≤ n) (hL : L ≤ M)
    (hc : 0 < c) (hcb : c < b) (hb1 : b ≤ 1)
    (hb : b * ((n + 2 - k : ℕ) : ℝ) ≤ ((n + 2 - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))
    (hy : (L : ℝ) * (1 / (M : ℝ)) = 1 - c ^ k) (d : Fin k → FamAction n k M) :
    famCov n m k M L d ≤ (L : ℝ) * (1 / (M : ℝ)) ∧
      (famCov n m k M L d = (L : ℝ) * (1 / (M : ℝ)) → ∀ j, IsEndpoint (d j)) := by
  obtain ⟨H, z, S, hcard, hS, hhit, hmass, hpure⟩ := fam_profile (m := m) hk hL k d
  have hT : m + 1 ≤ n + 1 := Nat.add_le_add_right hmn 1
  have hrl : IsLottery (famPrior n m k M L (sliceW (n + 1) (m + 1))) :=
    famPrior_lottery (slice_lottery hT) hk hL
  have hb0 : 0 ≤ b := by linarith
  have hbH : b * ((n + 1 - H.card + 1 : ℕ) : ℝ) ≤
      ((n + 1 - H.card + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) := by
    have h1 : n + 2 - k ≤ n + 1 - H.card + 1 := by omega
    have h2 : ((n + 2 - k : ℕ) : ℝ) ≤ ((n + 1 - H.card + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hb1)
    linarith
  have hv := slice_avoid hT H hb0 hb1 hbH
  have hu := union_miss_power (le_of_lt hc) (by linarith : c ≤ 1) (by omega : z ≤ k) hk
  have hpt : ∀ s : FamState n m k M L, listHit (famOk n m k M L) d s + avoid H s.1 ≤
      1 + avoid H s.1 * S s := by
    intro s
    have h0 := hS s
    by_cases hex : ∃ j, famOk n m k M L s (d j) = true
    · have h1 : listHit (famOk n m k M L) d s = 1 := by
        unfold listHit
        rw [if_pos hex]
      rcases avoid_cases H s.1 with ⟨hV, hv1⟩ | hv1
      · obtain ⟨j, hj⟩ := hex
        have h2 := hhit s j hV
        have h3 : hit (famOk n m k M L) s (d j) = 1 := by
          unfold hit
          rw [if_pos hj]
        rw [h1, hv1] <;> linarith
      · rw [h1, hv1] <;> linarith
    · have h1 : listHit (famOk n m k M L) d s = 0 := by
        unfold listHit
        rw [if_neg hex]
      rcases avoid_cases H s.1 with ⟨_, hv1⟩ | hv1 <;> rw [h1, hv1] <;> linarith
  have havg := fun s : FamState n m k M L => mul_le_mul_of_nonneg_left (hpt s) (hrl.1 s)
  have hA : famCov n m k M L d ≤ 1 - (∑ T : Slice (n + 1) (m + 1),
      sliceW (n + 1) (m + 1) T * avoid H T) *
        (1 - (z : ℝ) * ((1 - c ^ k) * (1 / (k : ℝ)))) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun s _ => havg s)
    simp only [mul_add, Finset.sum_add_distrib] at h1
    rw [fam_point_mass hk hL (sliceW (n + 1) (m + 1)) (avoid H),
      hmass (sliceW (n + 1) (m + 1)) (avoid H), hy, mass_one hrl] at h1
    unfold famCov
    linarith
  have h := list_scalar hc hcb hb1 hcard hv hu hA
  rw [hy]
  exact ⟨h.1, fun h1 => hpure (h.2 h1)⟩

theorem le_scale {k : ℕ} (hk : 0 < k) (m : ℕ) : m ≤ k * m := by
  have h1 : 1 ≤ k := by omega
  have h : 1 * m ≤ k * m := Nat.mul_le_mul h1 (Nat.le_refl m)
  rw [Nat.one_mul] at h
  exact h

theorem sample_rate {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ((k * m : ℕ) : ℝ) * (1 / (k : ℝ)) = (m : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hek : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hkpos.ne'
  rw [Nat.cast_mul k m, mul_right_comm, hek, one_mul]

/-- The explicit family has optimal unassisted success exactly 1/k. No prior or counting
    fact is assumed. -/
theorem fam_free_value {m k M L : ℕ} (hk : 0 < k) (hm : 0 < m) (hL : L ≤ M) :
    IsFreeValue (famOk (k * m) m k M L) (1 / (k : ℝ)) := by
  have hmn : m ≤ k * m := le_scale hk m
  have hn : 0 < k * m := Nat.mul_pos hk hm
  have hnpos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := Nat.cast_pos.mpr hn
  have hv : ((k * m : ℕ) : ℝ) * (1 / ((k * m : ℕ) : ℝ)) = 1 := mul_one_div_cancel hnpos.ne'
  have he : ((k * m : ℕ) : ℝ) * (1 / (k : ℝ)) = (m : ℝ) := sample_rate hk m
  have hval : (m : ℝ) * (1 / ((k * m : ℕ) : ℝ)) = 1 / (k : ℝ) := by
    rw [← he, mul_right_comm, hv, one_mul]
  obtain ⟨p, hp, hps⟩ := fam_free_guarantee (n := k * m) (m := m) (k := k) (M := M)
    (L := L) (le_of_lt (one_div_pos.mpr hnpos)) hv
  exact free_value_of_prior (famOk (k * m) m k M L)
    (famPrior (k * m) m k M L (typeB (k * m) m))
    (famPrior_lottery (typeB_lottery hmn) hk hL) (fam_free_cap hk hn hmn hL he)
    ⟨p, hp, fun s => le_trans (le_of_eq hval.symm) (hps s)⟩

/-- Ratio bound with explicit priors and a derived list cap. Only the witness facts for
    equality lists of Z endpoints remain assumed. -/
theorem fam_ratio_of_lists {m k M L : ℕ} {b c : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hM : 0 < M)
    (hL : L ≤ M)
    (hty : ((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) ≤ (L : ℝ) * (1 / (M : ℝ)))
    (hc : 0 < c) (hcb : c < b) (hb1 : b ≤ 1)
    (hb : b * ((k * m + 2 - k : ℕ) : ℝ) ≤ ((k * m + 2 - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))
    (hy : (L : ℝ) * (1 / (M : ℝ)) = 1 - c ^ k)
    (hwit : ∀ d : Fin k → FamAction (k * m) k M, (∀ j, IsEndpoint (d j)) →
      famCov (k * m) m k M L d = (L : ℝ) * (1 / (M : ℝ)) →
        IsWitnessList (famOk (k * m) m k M L)
          (famPrior (k * m) m k M L (typeB (k * m) m)) ((L : ℝ) * (1 / (M : ℝ))) d) :
    (1 - 1 / (k : ℝ)) / ((L : ℝ) * (1 / (M : ℝ)) - 1 / (k : ℝ)) ≤
      qR k (famOk (k * m) m k M L) ((L : ℝ) * (1 / (M : ℝ)))
          (((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1))) /
        qJ k (famOk (k * m) m k M L)
          (((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1))) := by
  have hk0 : 0 < k := by omega
  have hmn : m ≤ k * m := le_scale hk0 m
  have hn : 0 < k * m := Nat.mul_pos hk0 hm
  have hcap := fam_list_cap hk0 hmn hL hc hcb hb1 hb hy
  exact fam_ratio_of_priors hk hm hM hty
    (famPrior (k * m) m k M L (sliceW (k * m + 1) (m + 1)))
    (famPrior (k * m) m k M L (typeB (k * m) m))
    (famPrior_lottery (slice_lottery (Nat.add_le_add_right hmn 1)) hk0 hL)
    (famPrior_pos hk0 hmn hL)
    (famPrior_lottery (typeB_lottery hmn) hk0 hL)
    (fam_free_cap hk0 hn hmn hL (sample_rate hk0 m)) (fun d => (hcap d).1)
    (fun d h => hwit d ((hcap d).2 h) h)

end KAnswerRefit
namespace KAnswerRefit

/-- Separation for equality lists. If a list of Z endpoints has average coverage L/M under
    the uniform full-support prior, the union bound over its k entries is tight, so no
    state accepts two different positions of the list. -/
theorem fam_separated {n m k M L : ℕ} (hk : 0 < k) (hmn : m ≤ n) (hL : L ≤ M)
    (d : Fin k → FamAction n k M) (hend : ∀ j, IsEndpoint (d j))
    (hcov : famCov n m k M L d = (L : ℝ) * (1 / (M : ℝ))) :
    ∀ (s : FamState n m k M L) (i j : Fin k), famOk n m k M L s (d i) = true →
      famOk n m k M L s (d j) = true → i = j := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkk : (k : ℝ) * (1 / (k : ℝ)) = 1 := by
    rw [one_div]
    exact mul_inv_cancel₀ hk0
  have halg : ∀ y K e : ℝ, K * e = 1 → K * (y * e) = y := by
    intro y K e h
    have h' : K * (y * e) = y * (K * e) := mul_left_comm K y e
    rw [h', h, mul_one]
  have hpos : ∀ s : FamState n m k M L,
      0 < famPrior n m k M L (sliceW (n + 1) (m + 1)) s :=
    fun s => famPrior_pos hk hmn hL s
  have hmass : ∀ j : Fin k, ∑ s : FamState n m k M L,
      famPrior n m k M L (sliceW (n + 1) (m + 1)) s * hit (famOk n m k M L) s (d j) =
        (L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)) := by
    intro j
    obtain ⟨e, he⟩ := hend j
    have h1 : ∑ T : Slice (n + 1) (m + 1), sliceW (n + 1) (m + 1) T * (1 : ℝ) = 1 :=
      mass_one (slice_lottery (by omega))
    have h2 : ∑ s : FamState n m k M L, famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
        ((1 : ℝ) * hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M)) =
        (∑ T : Slice (n + 1) (m + 1), sliceW (n + 1) (m + 1) T * (1 : ℝ)) *
          ((L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ))) :=
      fam_endpoint_mass hk hL (sliceW (n + 1) (m + 1)) (fun _ => (1 : ℝ)) e
    have h3 : ∑ s : FamState n m k M L, famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
        hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M) =
        ∑ s : FamState n m k M L, famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
          ((1 : ℝ) * hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M)) :=
      Finset.sum_congr rfl (fun s _ => by rw [one_mul])
    have h4 : (∑ T : Slice (n + 1) (m + 1), sliceW (n + 1) (m + 1) T * (1 : ℝ)) *
        ((L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ))) =
        (L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)) := by
      rw [h1, one_mul]
    rw [he]
    exact (h3.trans h2).trans h4
  have htotal : ∑ s : FamState n m k M L,
      famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
        (∑ j : Fin k, hit (famOk n m k M L) s (d j)) = (L : ℝ) * (1 / (M : ℝ)) := by
    have h1 : ∑ s : FamState n m k M L,
        famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
          (∑ j : Fin k, hit (famOk n m k M L) s (d j)) =
        ∑ s : FamState n m k M L, ∑ j : Fin k,
          famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
            hit (famOk n m k M L) s (d j) :=
      Finset.sum_congr rfl (fun s _ => by rw [Finset.mul_sum])
    have h2 : ∑ s : FamState n m k M L, ∑ j : Fin k,
          famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
            hit (famOk n m k M L) s (d j) =
        ∑ j : Fin k, ∑ s : FamState n m k M L,
          famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
            hit (famOk n m k M L) s (d j) :=
      Finset.sum_comm
    have h3 : ∑ j : Fin k, ∑ s : FamState n m k M L,
          famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
            hit (famOk n m k M L) s (d j) =
        ∑ _j : Fin k, (L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)) :=
      Finset.sum_congr rfl (fun j _ => hmass j)
    have h4 : ∑ _j : Fin k, (L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)) =
        (L : ℝ) * (1 / (M : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact halg _ _ _ hkk
    exact ((h1.trans h2).trans h3).trans h4
  have hlist : ∀ s : FamState n m k M L, listHit (famOk n m k M L) d s ≤
      ∑ j : Fin k, hit (famOk n m k M L) s (d j) := by
    intro s
    by_cases hex : ∃ j, famOk n m k M L s (d j) = true
    · have h0 : listHit (famOk n m k M L) d s = 1 := by
        unfold listHit
        exact if_pos hex
      obtain ⟨j, hj⟩ := hex
      have h1 : hit (famOk n m k M L) s (d j) = 1 := by
        unfold hit
        exact if_pos hj
      have h2 : hit (famOk n m k M L) s (d j) ≤
          ∑ i : Fin k, hit (famOk n m k M L) s (d i) :=
        Finset.single_le_sum (f := fun i : Fin k => hit (famOk n m k M L) s (d i))
          (fun i _ => hit_nonneg _ _ _) (Finset.mem_univ j)
      rw [h0]
      rw [h1] at h2
      exact h2
    · have h0 : listHit (famOk n m k M L) d s = 0 := by
        unfold listHit
        exact if_neg hex
      rw [h0]
      exact Finset.sum_nonneg (fun i _ => hit_nonneg _ _ _)
  have hone : ∀ s : FamState n m k M L, listHit (famOk n m k M L) d s ≤ 1 := by
    intro s
    by_cases hex : ∃ j, famOk n m k M L s (d j) = true
    · have h0 : listHit (famOk n m k M L) d s = 1 := by
        unfold listHit
        exact if_pos hex
      exact le_of_eq h0
    · have h0 : listHit (famOk n m k M L) d s = 0 := by
        unfold listHit
        exact if_neg hex
      exact le_trans (le_of_eq h0) zero_le_one
  have hgap : ∀ s : FamState n m k M L,
      ∑ j : Fin k, hit (famOk n m k M L) s (d j) ≤ 1 := by
    intro s
    refine not_lt.mp (fun hlt => ?_)
    have hstrict : ∑ t : FamState n m k M L,
        famPrior n m k M L (sliceW (n + 1) (m + 1)) t * listHit (famOk n m k M L) d t <
        ∑ t : FamState n m k M L, famPrior n m k M L (sliceW (n + 1) (m + 1)) t *
          (∑ j : Fin k, hit (famOk n m k M L) t (d j)) := by
      refine Finset.sum_lt_sum (fun t _ => ?_) ⟨s, Finset.mem_univ s, ?_⟩
      · have h := mul_nonneg (le_of_lt (hpos t)) (sub_nonneg.mpr (hlist t))
        rw [mul_sub] at h
        exact sub_nonneg.mp h
      · have h := mul_pos (hpos s) (sub_pos.mpr (lt_of_le_of_lt (hone s) hlt))
        rw [mul_sub] at h
        exact sub_pos.mp h
    rw [htotal] at hstrict
    exact hstrict.ne hcov
  intro s i j hi hj
  refine Classical.byContradiction (fun hij => ?_)
  have h1 : hit (famOk n m k M L) s (d i) = 1 := by
    unfold hit
    exact if_pos hi
  have h2 : hit (famOk n m k M L) s (d j) = 1 := by
    unfold hit
    exact if_pos hj
  have h3 : Finset.sum (Insert.insert i (Singleton.singleton j) : Finset (Fin k))
      (fun c : Fin k => hit (famOk n m k M L) s (d c)) ≤
      ∑ c : Fin k, hit (famOk n m k M L) s (d c) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => hit_nonneg _ _ _)
  rw [Finset.sum_pair hij, h1, h2] at h3
  have h4 := hgap s
  linarith

/- Elementary facts on indicators and products. -/

theorem ind_nonneg {c : Prop} {h : Decidable c} : (0 : ℝ) ≤ @ite ℝ c h 1 0 := by
  by_cases hc : c
  · exact le_trans zero_le_one (le_of_eq (Eq.symm (if_pos hc)))
  · exact le_of_eq (Eq.symm (if_neg hc))

theorem ind_le_one {c : Prop} {h : Decidable c} : @ite ℝ c h 1 0 ≤ 1 := by
  by_cases hc : c
  · exact le_of_eq (if_pos hc)
  · exact le_trans (le_of_eq (if_neg hc)) zero_le_one

theorem ite_le_mul {c : Prop} {h : Decidable c} {x f : ℝ} (hx : 0 ≤ x) (hf0 : 0 ≤ f)
    (hf : c → 1 ≤ f) : @ite ℝ c h x 0 ≤ x * f := by
  by_cases hc : c
  · have h1 := mul_nonneg hx (sub_nonneg.mpr (hf hc))
    rw [mul_sub, mul_one] at h1
    exact le_trans (le_of_eq (if_pos hc)) (sub_nonneg.mp h1)
  · exact le_trans (le_of_eq (if_neg hc)) (mul_nonneg hx hf0)

theorem both_one {a b : ℝ} (ha : a = 1) (hb : b = 1) : a * b = 1 := by
  rw [ha, one_mul, hb]

theorem four_factors {a b c d : ℝ} (ha : a = 1) (hb : b = 1) (hc : c = 1) (hd : d = 1) :
    1 ≤ a * (b * (c * d)) := by
  have h : a * (b * (c * d)) = 1 := by
    rw [ha, one_mul, hb, one_mul, hc, one_mul, hd]
  exact le_of_eq h.symm

theorem inside_scalar (y p : ℝ) : p * (1 * (y * p)) = y * p * p ∧
    1 * (p * (y * p)) = y * p * p ∧ 1 * (1 * (y * (p * p))) = y * p * p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [one_mul, mul_comm p (y * p)]
  · rw [one_mul, mul_comm p (y * p)]
  · rw [one_mul, one_mul, ← mul_assoc y p p]

theorem outside_scalar (z p : ℝ) : p * (1 * (z * 1)) = z * p ∧
    1 * (p * (z * 1)) = z * p ∧ 1 * (1 * (z * p)) = z * p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_one z, one_mul z, mul_comm p z]
  · rw [mul_one z, one_mul, mul_comm p z]
  · rw [one_mul, one_mul]

theorem prod_point {M : ℕ} (i : Fin M) (f : Fin M → ℝ) :
    ∏ b : Fin M, (if b = i then f b else (1 : ℝ)) = f i := by
  have h : ∏ b : Fin M, (if b = i then f b else (1 : ℝ)) =
      (if i = i then f i else (1 : ℝ)) :=
    Finset.prod_eq_single i (fun b _ hb => if_neg hb)
      (fun hi => absurd (Finset.mem_univ i) hi)
  exact h.trans (if_pos rfl)

/-- Sums over orientations of coordinatewise products factor. -/
theorem orient_product {M k : ℕ} (F : Fin M → Fin k → ℝ) :
    ∑ g : Fin M → Fin k, ∏ b : Fin M, F b (g b) = ∏ b : Fin M, ∑ c : Fin k, F b c := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Two different blocks have independent uniform orientations. -/
theorem orient_pair {M k : ℕ} (hk : 0 < k) {i j : Fin M} (hij : i ≠ j) (e r : Fin k) :
    ∑ g : Fin M → Fin k, orientW M k g *
        ((if g i = e then (1 : ℝ) else 0) * (if g j = r then (1 : ℝ) else 0)) =
      1 / (k : ℝ) * (1 / (k : ℝ)) := by
  have hF : ∑ g : Fin M → Fin k, ∏ b : Fin M, (labelW k (g b) *
        ((if b = i then (if g b = e then (1 : ℝ) else 0) else (1 : ℝ)) *
          (if b = j then (if g b = r then (1 : ℝ) else 0) else (1 : ℝ)))) =
      ∏ b : Fin M, ∑ c : Fin k, (labelW k c *
        ((if b = i then (if c = e then (1 : ℝ) else 0) else (1 : ℝ)) *
          (if b = j then (if c = r then (1 : ℝ) else 0) else (1 : ℝ)))) :=
    orient_product (fun (b : Fin M) (c : Fin k) => labelW k c *
      ((if b = i then (if c = e then (1 : ℝ) else 0) else (1 : ℝ)) *
        (if b = j then (if c = r then (1 : ℝ) else 0) else (1 : ℝ))))
  have hleft : ∀ g : Fin M → Fin k, orientW M k g *
        ((if g i = e then (1 : ℝ) else 0) * (if g j = r then (1 : ℝ) else 0)) =
      ∏ b : Fin M, (labelW k (g b) *
        ((if b = i then (if g b = e then (1 : ℝ) else 0) else (1 : ℝ)) *
          (if b = j then (if g b = r then (1 : ℝ) else 0) else (1 : ℝ)))) := by
    intro g
    have h1 : ∏ b : Fin M, (if b = i then (if g b = e then (1 : ℝ) else 0) else (1 : ℝ)) =
        (if g i = e then (1 : ℝ) else 0) :=
      prod_point i (fun b : Fin M => if g b = e then (1 : ℝ) else 0)
    have h2 : ∏ b : Fin M, (if b = j then (if g b = r then (1 : ℝ) else 0) else (1 : ℝ)) =
        (if g j = r then (1 : ℝ) else 0) :=
      prod_point j (fun b : Fin M => if g b = r then (1 : ℝ) else 0)
    have h3 : ∏ b : Fin M, labelW k (g b) = orientW M k g := rfl
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h1, h2, h3]
  have hright : ∀ b : Fin M, ∑ c : Fin k, (labelW k c *
        ((if b = i then (if c = e then (1 : ℝ) else 0) else (1 : ℝ)) *
          (if b = j then (if c = r then (1 : ℝ) else 0) else (1 : ℝ)))) =
      (if b = i then 1 / (k : ℝ) else (1 : ℝ)) *
        (if b = j then 1 / (k : ℝ) else (1 : ℝ)) := by
    intro b
    by_cases hbi : b = i
    · have hbj : ¬ b = j := fun h => hij (hbi.symm.trans h)
      have h1 : ∀ c : Fin k, labelW k c *
          ((if b = i then (if c = e then (1 : ℝ) else 0) else (1 : ℝ)) *
            (if b = j then (if c = r then (1 : ℝ) else 0) else (1 : ℝ))) =
          labelW k c * (if c = e then (1 : ℝ) else 0) := by
        intro c
        rw [if_pos hbi, if_neg hbj, mul_one]
      have h2 : (if b = i then 1 / (k : ℝ) else (1 : ℝ)) *
          (if b = j then 1 / (k : ℝ) else (1 : ℝ)) = 1 / (k : ℝ) := by
        rw [if_pos hbi, if_neg hbj, mul_one]
      exact Eq.trans (Finset.sum_congr rfl (fun c _ => h1 c))
        (Eq.trans (label_marginal k e) h2.symm)
    · by_cases hbj : b = j
      · have h1 : ∀ c : Fin k, labelW k c *
            ((if b = i then (if c = e then (1 : ℝ) else 0) else (1 : ℝ)) *
              (if b = j then (if c = r then (1 : ℝ) else 0) else (1 : ℝ))) =
            labelW k c * (if c = r then (1 : ℝ) else 0) := by
          intro c
          rw [if_neg hbi, if_pos hbj, one_mul]
        have h2 : (if b = i then 1 / (k : ℝ) else (1 : ℝ)) *
            (if b = j then 1 / (k : ℝ) else (1 : ℝ)) = 1 / (k : ℝ) := by
          rw [if_neg hbi, if_pos hbj, one_mul]
        exact Eq.trans (Finset.sum_congr rfl (fun c _ => h1 c))
          (Eq.trans (label_marginal k r) h2.symm)
      · have h1 : ∀ c : Fin k, labelW k c *
            ((if b = i then (if c = e then (1 : ℝ) else 0) else (1 : ℝ)) *
              (if b = j then (if c = r then (1 : ℝ) else 0) else (1 : ℝ))) =
            labelW k c * (1 : ℝ) := by
          intro c
          rw [if_neg hbi, if_neg hbj, mul_one (1 : ℝ)]
        have h2 : (if b = i then 1 / (k : ℝ) else (1 : ℝ)) *
            (if b = j then 1 / (k : ℝ) else (1 : ℝ)) = 1 := by
          rw [if_neg hbi, if_neg hbj, mul_one (1 : ℝ)]
        exact Eq.trans (Finset.sum_congr rfl (fun c _ => h1 c))
          (Eq.trans (mass_one (label_lottery hk)) h2.symm)
  have hP1 : ∏ b : Fin M, (if b = i then 1 / (k : ℝ) else (1 : ℝ)) = 1 / (k : ℝ) :=
    prod_point i (fun _ : Fin M => 1 / (k : ℝ))
  have hP2 : ∏ b : Fin M, (if b = j then 1 / (k : ℝ) else (1 : ℝ)) = 1 / (k : ℝ) :=
    prod_point j (fun _ : Fin M => 1 / (k : ℝ))
  have hT : ∏ b : Fin M, ((if b = i then 1 / (k : ℝ) else (1 : ℝ)) *
      (if b = j then 1 / (k : ℝ) else (1 : ℝ))) = 1 / (k : ℝ) * (1 / (k : ℝ)) := by
    rw [Finset.prod_mul_distrib, hP1, hP2]
  exact Eq.trans (Finset.sum_congr rfl (fun g _ => hleft g))
    (Eq.trans hF (Eq.trans (Finset.prod_congr rfl (fun b _ => hright b)) hT))

/- Existence of sampled subsets and the vacancy probability of a block. -/

theorem slice_nonempty {N c : ℕ} (hc : c ≤ N) : Nonempty (Slice N c) := by
  have hu : c ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hc
  have h0 : (EmptyCollection.emptyCollection : Finset (Fin N)).card ≤ c := by
    rw [Finset.card_empty]
    exact Nat.zero_le c
  obtain ⟨O, hO1, hO2, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (EmptyCollection.emptyCollection : Finset (Fin N))) h0 hu
  exact ⟨⟨O, hcard⟩⟩

/-- Any two blocks are jointly occupied in some configuration once L is at least two. -/
theorem slice_pair_exists {M L : ℕ} (hL2 : 2 ≤ L) (hL : L ≤ M) (i j : Fin M) :
    ∃ O : Slice M L, i ∈ O.1 ∧ j ∈ O.1 := by
  have hc : Finset.card (Insert.insert i (Singleton.singleton j) : Finset (Fin M)) ≤ L :=
    le_trans Finset.card_le_two hL2
  have hu : L ≤ (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hL
  obtain ⟨O, hO, hO3, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (Insert.insert i (Singleton.singleton j) : Finset (Fin M))) hc hu
  have h1 : i ∈ O := Finset.mem_of_subset hO (Finset.mem_insert_self i _)
  have h2 : j ∈ O :=
    Finset.mem_of_subset hO (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  exact ⟨⟨O, hcard⟩, h1, h2⟩

theorem slice_vacancy {M L : ℕ} (hL : L ≤ M) (i : Fin M) :
    ∑ O : Slice M L, sliceW M L O * (1 - (if i ∈ O.1 then (1 : ℝ) else 0)) =
      1 - (L : ℝ) * (1 / (M : ℝ)) := by
  have h1 : ∑ O : Slice M L, sliceW M L O * (1 : ℝ) = 1 := mass_one (slice_lottery hL)
  have h2 : ∑ O : Slice M L, sliceW M L O * (if i ∈ O.1 then (1 : ℝ) else 0) =
      (L : ℝ) * (1 / (M : ℝ)) := slice_occupancy hL i
  have h3 : ∑ O : Slice M L, sliceW M L O * (1 - (if i ∈ O.1 then (1 : ℝ) else 0)) =
      ∑ O : Slice M L, (sliceW M L O * (1 : ℝ) -
        sliceW M L O * (if i ∈ O.1 then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl (fun O _ => mul_sub _ _ _)
  rw [h3, Finset.sum_sub_distrib, h1, h2]

/- Acceptance in the explicit family, stated as propositions. -/

theorem fam_ok_sample {n m k M L : ℕ} (s : FamState n m k M L) (i : Fin n) :
    Iff (famOk n m k M L s (Sum.inl i : FamAction n k M) = true) (Fin.succ i ∈ s.1.1) :=
  ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem fam_ok_label {n m k M L : ℕ} (s : FamState n m k M L) (c : Fin k) :
    Iff (famOk n m k M L s (Sum.inr (Sum.inl c) : FamAction n k M) = true)
      ((0 : Fin (n + 1)) ∈ s.1.1 ∧ s.2.1 = c) :=
  ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem fam_ok_endpoint {n m k M L : ℕ} (s : FamState n m k M L) (z : Fin M × Fin k) :
    Iff (famOk n m k M L s (Sum.inr (Sum.inr z) : FamAction n k M) = true)
      (z.1 ∈ s.2.2.1.1 ∧ s.2.2.2 z.1 = z.2) :=
  ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- Separated endpoints lie in one designated block and have different indices. Otherwise
    some state occupies both blocks with orientations accepting both endpoints. -/
theorem fam_same_block {n m k M L : ℕ} (hmn : m ≤ n) (hL2 : 2 ≤ L) (hL : L ≤ M)
    (d : Fin k → FamAction n k M) (z : Fin k → Fin M × Fin k)
    (hz : ∀ j, d j = (Sum.inr (Sum.inr (z j)) : FamAction n k M))
    (hsep : ∀ (s : FamState n m k M L) (i j : Fin k), famOk n m k M L s (d i) = true →
      famOk n m k M L s (d j) = true → i = j)
    (i j : Fin k) (hij : i ≠ j) : (z i).1 = (z j).1 ∧ (z i).2 ≠ (z j).2 := by
  have key : ((¬ (z i).1 = (z j).1) ∨ (z i).2 = (z j).2) → False := by
    intro hor
    obtain ⟨O, hOi, hOj⟩ := slice_pair_exists hL2 hL (z i).1 (z j).1
    have hT : Nonempty (Slice (n + 1) (m + 1)) := slice_nonempty (by omega)
    obtain ⟨T⟩ := hT
    have hg : ∃ g : Fin M → Fin k, g (z i).1 = (z i).2 ∧ g (z j).1 = (z j).2 := by
      refine ⟨fun b => if b = (z i).1 then (z i).2 else (z j).2, if_pos rfl, ?_⟩
      by_cases h : (z j).1 = (z i).1
      · have h2 : (z i).2 = (z j).2 := by
          rcases hor with h3 | h3
          · exact absurd h.symm h3
          · exact h3
        exact Eq.trans (if_pos h) h2
      · exact if_neg h
    obtain ⟨g, hgi, hgj⟩ := hg
    have h1 : famOk n m k M L (T, ((z i).2, (O, g))) (d i) = true := by
      rw [hz i]
      exact (fam_ok_endpoint _ _).mpr ⟨hOi, hgi⟩
    have h2 : famOk n m k M L (T, ((z i).2, (O, g))) (d j) = true := by
      rw [hz j]
      exact (fam_ok_endpoint _ _).mpr ⟨hOj, hgj⟩
    exact hij (hsep _ i j h1 h2)
  exact ⟨Classical.byContradiction (fun h => key (Or.inl h)), fun h => key (Or.inr h)⟩

/- Probability bounds for events under the type B prior. -/

/-- An event forcing four coordinate factors to equal one has probability at most the
    product of their averages. -/
theorem fam_event_cap {n m k M L : ℕ} (hk : 0 < k) (hmn : m ≤ n) (hL : L ≤ M)
    (P : FamState n m k M L → Prop) {hdec : ∀ s : FamState n m k M L, Decidable (P s)}
    (f1 : Slice (n + 1) (m + 1) → ℝ) (f2 : Fin k → ℝ) (f3 : Slice M L → ℝ)
    (f4 : (Fin M → Fin k) → ℝ) {A B C D : ℝ}
    (h1 : ∑ T : Slice (n + 1) (m + 1), typeB n m T * f1 T = A)
    (h2 : ∑ c : Fin k, labelW k c * f2 c = B)
    (h3 : ∑ O : Slice M L, sliceW M L O * f3 O = C)
    (h4 : ∑ g : Fin M → Fin k, orientW M k g * f4 g = D)
    (n1 : ∀ T, 0 ≤ f1 T) (n2 : ∀ c, 0 ≤ f2 c) (n3 : ∀ O, 0 ≤ f3 O) (n4 : ∀ g, 0 ≤ f4 g)
    (hP : ∀ s : FamState n m k M L, P s →
      f1 s.1 = 1 ∧ f2 s.2.1 = 1 ∧ f3 s.2.2.1 = 1 ∧ f4 s.2.2.2 = 1) :
    ∑ s : FamState n m k M L,
        @ite ℝ (P s) (hdec s) (famPrior n m k M L (typeB n m) s) 0 ≤ A * (B * (C * D)) := by
  have hr : ∀ s : FamState n m k M L, 0 ≤ famPrior n m k M L (typeB n m) s :=
    (famPrior_lottery (n := n) (m := m) (k := k) (M := M) (L := L)
      (typeB_lottery hmn) hk hL).1
  have h := fam_factor (n := n) (m := m) (k := k) (M := M) (L := L) (typeB n m) f1 f2 f3 f4
  rw [h1, h2, h3, h4] at h
  have hG : ∀ s : FamState n m k M L,
      @ite ℝ (P s) (hdec s) (famPrior n m k M L (typeB n m) s) 0 ≤
        famPrior n m k M L (typeB n m) s *
          (f1 s.1 * (f2 s.2.1 * (f3 s.2.2.1 * f4 s.2.2.2))) := by
    intro s
    refine ite_le_mul (hr s)
      (mul_nonneg (n1 _) (mul_nonneg (n2 _) (mul_nonneg (n3 _) (n4 _)))) (fun hs => ?_)
    obtain ⟨p1, p2, p3, p4⟩ := hP s hs
    exact four_factors p1 p2 p3 p4
  exact le_trans (Finset.sum_le_sum (fun s _ => hG s)) (le_of_eq h)

/-- Joint success of a Z endpoint and any other action. Occupancies of different blocks are
    dependent, so the second occupancy is dropped and only orientations are factored. -/
theorem fam_joint_mass {n m k M L : ℕ} (hk : 0 < k) (hn : 0 < n) (hmn : m ≤ n) (hL : L ≤ M)
    (he : (n : ℝ) * (1 / (k : ℝ)) = (m : ℝ)) (w : Fin M × Fin k) (a : FamAction n k M)
    (ha : a ≠ (Sum.inr (Sum.inr w) : FamAction n k M)) (P : FamState n m k M L → Prop)
    {hdec : ∀ s : FamState n m k M L, Decidable (P s)}
    (hw : ∀ s : FamState n m k M L, P s →
      famOk n m k M L s (Sum.inr (Sum.inr w) : FamAction n k M) = true)
    (hok : ∀ s : FamState n m k M L, P s → famOk n m k M L s a = true) :
    ∑ s : FamState n m k M L,
        @ite ℝ (P s) (hdec s) (famPrior n m k M L (typeB n m) s) 0 ≤
      (L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)) * (1 / (k : ℝ)) := by
  have hwin : ∀ s : FamState n m k M L, P s → w.1 ∈ s.2.2.1.1 ∧ s.2.2.2 w.1 = w.2 :=
    fun s hs => (fam_ok_endpoint s w).mp (hw s hs)
  rcases a with i | c | v
  · exact le_trans (fam_event_cap hk hmn hL P
      (fun T : Slice (n + 1) (m + 1) => if Fin.succ i ∈ T.1 then (1 : ℝ) else 0)
      (fun _ : Fin k => (1 : ℝ))
      (fun O : Slice M L => if w.1 ∈ O.1 then (1 : ℝ) else 0)
      (fun g : Fin M → Fin k => if g w.1 = w.2 then (1 : ℝ) else 0)
      (typeB_sample hn hmn he i) (mass_one (label_lottery hk))
      (slice_occupancy hL w.1) (orient_marginal hk w.1 w.2)
      (fun _ => ind_nonneg) (fun _ => zero_le_one) (fun _ => ind_nonneg)
      (fun _ => ind_nonneg)
      (fun s hs => ⟨if_pos ((fam_ok_sample s i).mp (hok s hs)), rfl,
        if_pos (hwin s hs).1, if_pos (hwin s hs).2⟩))
      (le_of_eq (inside_scalar ((L : ℝ) * (1 / (M : ℝ))) (1 / (k : ℝ))).1)
  · exact le_trans (fam_event_cap hk hmn hL P
      (fun T : Slice (n + 1) (m + 1) => if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0)
      (fun u : Fin k => if u = c then (1 : ℝ) else 0)
      (fun O : Slice M L => if w.1 ∈ O.1 then (1 : ℝ) else 0)
      (fun g : Fin M → Fin k => if g w.1 = w.2 then (1 : ℝ) else 0)
      (typeB_zero hmn) (label_marginal k c)
      (slice_occupancy hL w.1) (orient_marginal hk w.1 w.2)
      (fun _ => ind_nonneg) (fun _ => ind_nonneg) (fun _ => ind_nonneg)
      (fun _ => ind_nonneg)
      (fun s hs => ⟨if_pos ((fam_ok_label s c).mp (hok s hs)).1,
        if_pos ((fam_ok_label s c).mp (hok s hs)).2,
        if_pos (hwin s hs).1, if_pos (hwin s hs).2⟩))
      (le_of_eq (inside_scalar ((L : ℝ) * (1 / (M : ℝ))) (1 / (k : ℝ))).2.1)
  · by_cases hb : v.1 = w.1
    · have hfalse : ∀ s : FamState n m k M L, ¬ P s := by
        intro s hs
        have h1 := hwin s hs
        have h2 := (fam_ok_endpoint s v).mp (hok s hs)
        have h3 : v.2 = w.2 := h2.2.symm.trans ((congrArg s.2.2.2 hb).trans h1.2)
        exact ha (congrArg (fun u : Fin M × Fin k =>
          (Sum.inr (Sum.inr u) : FamAction n k M)) (Prod.ext hb h3))
      have hy0 : (0 : ℝ) ≤ (L : ℝ) * (1 / (M : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg L) (div_nonneg zero_le_one (Nat.cast_nonneg M))
      have hp0 : (0 : ℝ) ≤ 1 / (k : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg k)
      exact le_trans (le_of_eq (Finset.sum_eq_zero (fun s _ => if_neg (hfalse s))))
        (mul_nonneg (mul_nonneg hy0 hp0) hp0)
    · have hb2 : w.1 ≠ v.1 := fun h => hb h.symm
      exact le_trans (fam_event_cap hk hmn hL P
        (fun _ : Slice (n + 1) (m + 1) => (1 : ℝ)) (fun _ : Fin k => (1 : ℝ))
        (fun O : Slice M L => if w.1 ∈ O.1 then (1 : ℝ) else 0)
        (fun g : Fin M → Fin k => (if g w.1 = w.2 then (1 : ℝ) else 0) *
          (if g v.1 = v.2 then (1 : ℝ) else 0))
        (mass_one (typeB_lottery hmn)) (mass_one (label_lottery hk))
        (slice_occupancy hL w.1) (orient_pair hk hb2 w.2 v.2)
        (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ => ind_nonneg)
        (fun _ => mul_nonneg ind_nonneg ind_nonneg)
        (fun s hs => ⟨rfl, rfl, if_pos (hwin s hs).1,
          both_one (if_pos (hwin s hs).2)
            (if_pos ((fam_ok_endpoint s v).mp (hok s hs)).2)⟩))
        (le_of_eq (inside_scalar ((L : ℝ) * (1 / (M : ℝ))) (1 / (k : ℝ))).2.2)

/-- Success of any action while the block b is empty has probability at most (1-L/M)/k. -/
theorem fam_vacant_mass {n m k M L : ℕ} (hk : 0 < k) (hn : 0 < n) (hmn : m ≤ n) (hL : L ≤ M)
    (he : (n : ℝ) * (1 / (k : ℝ)) = (m : ℝ)) (b : Fin M) (a : FamAction n k M)
    (P : FamState n m k M L → Prop) {hdec : ∀ s : FamState n m k M L, Decidable (P s)}
    (hvac : ∀ s : FamState n m k M L, P s → ¬ b ∈ s.2.2.1.1)
    (hok : ∀ s : FamState n m k M L, P s → famOk n m k M L s a = true) :
    ∑ s : FamState n m k M L,
        @ite ℝ (P s) (hdec s) (famPrior n m k M L (typeB n m) s) 0 ≤
      (1 - (L : ℝ) * (1 / (M : ℝ))) * (1 / (k : ℝ)) := by
  have hone : ∀ s : FamState n m k M L, P s →
      1 - (if b ∈ s.2.2.1.1 then (1 : ℝ) else 0) = 1 := by
    intro s hs
    rw [if_neg (hvac s hs), sub_zero]
  rcases a with i | c | v
  · exact le_trans (fam_event_cap hk hmn hL P
      (fun T : Slice (n + 1) (m + 1) => if Fin.succ i ∈ T.1 then (1 : ℝ) else 0)
      (fun _ : Fin k => (1 : ℝ))
      (fun O : Slice M L => 1 - (if b ∈ O.1 then (1 : ℝ) else 0))
      (fun _ : Fin M → Fin k => (1 : ℝ))
      (typeB_sample hn hmn he i) (mass_one (label_lottery hk))
      (slice_vacancy hL b) (mass_one (orient_lottery hk))
      (fun _ => ind_nonneg) (fun _ => zero_le_one) (fun _ => sub_nonneg.mpr ind_le_one)
      (fun _ => zero_le_one)
      (fun s hs => ⟨if_pos ((fam_ok_sample s i).mp (hok s hs)), rfl, hone s hs, rfl⟩))
      (le_of_eq (outside_scalar (1 - (L : ℝ) * (1 / (M : ℝ))) (1 / (k : ℝ))).1)
  · exact le_trans (fam_event_cap hk hmn hL P
      (fun T : Slice (n + 1) (m + 1) => if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0)
      (fun u : Fin k => if u = c then (1 : ℝ) else 0)
      (fun O : Slice M L => 1 - (if b ∈ O.1 then (1 : ℝ) else 0))
      (fun _ : Fin M → Fin k => (1 : ℝ))
      (typeB_zero hmn) (label_marginal k c)
      (slice_vacancy hL b) (mass_one (orient_lottery hk))
      (fun _ => ind_nonneg) (fun _ => ind_nonneg) (fun _ => sub_nonneg.mpr ind_le_one)
      (fun _ => zero_le_one)
      (fun s hs => ⟨if_pos ((fam_ok_label s c).mp (hok s hs)).1,
        if_pos ((fam_ok_label s c).mp (hok s hs)).2, hone s hs, rfl⟩))
      (le_of_eq (outside_scalar (1 - (L : ℝ) * (1 / (M : ℝ))) (1 / (k : ℝ))).2.1)
  · exact le_trans (fam_event_cap hk hmn hL P
      (fun _ : Slice (n + 1) (m + 1) => (1 : ℝ)) (fun _ : Fin k => (1 : ℝ))
      (fun O : Slice M L => 1 - (if b ∈ O.1 then (1 : ℝ) else 0))
      (fun g : Fin M → Fin k => if g v.1 = v.2 then (1 : ℝ) else 0)
      (mass_one (typeB_lottery hmn)) (mass_one (label_lottery hk))
      (slice_vacancy hL b) (orient_marginal hk v.1 v.2)
      (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ => sub_nonneg.mpr ind_le_one)
      (fun _ => ind_nonneg)
      (fun s hs => ⟨rfl, rfl, hone s hs,
        if_pos ((fam_ok_endpoint s v).mp (hok s hs)).2⟩))
      (le_of_eq (outside_scalar (1 - (L : ℝ) * (1 / (M : ℝ))) (1 / (k : ℝ))).2.2)

/-- Every equality list of Z endpoints is a complete designated block, and all four
    witness-list clauses hold for it under the type B prior. -/
theorem fam_witness_list {n m k M L : ℕ} (hk : 0 < k) (hn : 0 < n) (hmn : m ≤ n)
    (hL2 : 2 ≤ L) (hL : L ≤ M) (he : (n : ℝ) * (1 / (k : ℝ)) = (m : ℝ))
    (d : Fin k → FamAction n k M) (hend : ∀ j, IsEndpoint (d j))
    (hcov : famCov n m k M L d = (L : ℝ) * (1 / (M : ℝ))) :
    IsWitnessList (famOk n m k M L) (famPrior n m k M L (typeB n m))
      ((L : ℝ) * (1 / (M : ℝ))) d := by
  have hsep : ∀ (s : FamState n m k M L) (i j : Fin k), famOk n m k M L s (d i) = true →
      famOk n m k M L s (d j) = true → i = j := fam_separated hk hmn hL d hend hcov
  have hex : ∀ j, ∃ e : Fin M × Fin k, d j = (Sum.inr (Sum.inr e) : FamAction n k M) := hend
  have hchoice : ∃ z : Fin k → Fin M × Fin k,
      ∀ j, d j = (Sum.inr (Sum.inr (z j)) : FamAction n k M) :=
    ⟨fun j => Classical.choose (hex j), fun j => Classical.choose_spec (hex j)⟩
  obtain ⟨z, hz⟩ := hchoice
  have hinj : Function.Injective (fun j : Fin k => (z j).2) := by
    intro i j hij
    refine Classical.byContradiction (fun hne => ?_)
    exact (fam_same_block hmn hL2 hL d z hz hsep i j hne).2 hij
  have hsurj : Function.Surjective (fun j : Fin k => (z j).2) :=
    Finite.injective_iff_surjective.mp hinj
  have hsame : ∀ i j : Fin k, (z i).1 = (z j).1 := by
    intro i j
    by_cases h : i = j
    · rw [h]
    · exact (fam_same_block hmn hL2 hL d z hz hsep i j h).1
  have hvac : ∀ s : FamState n m k M L, (∀ j, famOk n m k M L s (d j) = false) →
      ¬ (z ⟨0, hk⟩).1 ∈ s.2.2.1.1 := by
    intro s hs hb
    obtain ⟨j, hj⟩ := hsurj (s.2.2.2 (z ⟨0, hk⟩).1)
    have hj2 : (z j).2 = s.2.2.2 (z ⟨0, hk⟩).1 := hj
    have hb2 : (z j).1 = (z ⟨0, hk⟩).1 := hsame j ⟨0, hk⟩
    have h1 : famOk n m k M L s (Sum.inr (Sum.inr (z j)) : FamAction n k M) = true := by
      refine (fam_ok_endpoint s (z j)).mpr ⟨?_, ?_⟩
      · rw [hb2]
        exact hb
      · rw [hb2]
        exact hj2.symm
    have h2 := hs j
    rw [hz j] at h2
    exact ne_true_of_eq_false h2 h1
  unfold IsWitnessList
  refine ⟨hsep, ?_, ?_, ?_⟩
  · intro j
    rw [hz j]
    exact fam_entry_mass hk hmn hL (z j)
  · intro j a ha
    rw [hz j] at ha
    rw [hz j]
    exact fam_joint_mass hk hn hmn hL he (z j) a ha _ (fun s hs => hs.1) (fun s hs => hs.2)
  · intro a
    exact fam_vacant_mass hk hn hmn hL he (z ⟨0, hk⟩).1 a _
      (fun s hs => hvac s hs.1) (fun s hs => hs.2)

/-- Refitting ratio of the explicit family. Only numerical conditions on the parameters
    remain. No prior, list cap or witness property is assumed. -/
theorem fam_ratio_explicit {m k M L : ℕ} {b c : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hL2 : 2 ≤ L)
    (hL : L ≤ M)
    (hty : ((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) ≤ (L : ℝ) * (1 / (M : ℝ)))
    (hc : 0 < c) (hcb : c < b) (hb1 : b ≤ 1)
    (hb : b * ((k * m + 2 - k : ℕ) : ℝ) ≤ ((k * m + 2 - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))
    (hy : (L : ℝ) * (1 / (M : ℝ)) = 1 - c ^ k) :
    (1 - 1 / (k : ℝ)) / ((L : ℝ) * (1 / (M : ℝ)) - 1 / (k : ℝ)) ≤
      qR k (famOk (k * m) m k M L) ((L : ℝ) * (1 / (M : ℝ)))
          (((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1))) /
        qJ k (famOk (k * m) m k M L)
          (((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1))) := by
  have hk0 : 0 < k := by omega
  have hM : 0 < M := by omega
  exact fam_ratio_of_lists hk hm hM hL hty hc hcb hb1 hb hy (fun d hend hcov =>
    fam_witness_list hk0 (Nat.mul_pos hk0 hm) (le_scale hk0 m) hL2 hL (sample_rate hk0 m)
      d hend hcov)

/- Integer and scalar facts for the parameter choice n = k m, D = n - k, e = D - (m+1),
   M = D^k and L = D^k - e^k. -/

theorem unit_cancel {a : ℝ} (h : a ≠ 0) : a * (1 / a) = 1 := by
  rw [one_div]
  exact mul_inv_cancel₀ h

theorem pos_of_unit {X w : ℝ} (hX : 0 < X) (h : X * w = 1) : 0 < w := by
  refine not_le.mp (fun hw => ?_)
  have h1 : 0 ≤ X * (0 - w) := mul_nonneg (le_of_lt hX) (sub_nonneg.mpr hw)
  linarith

theorem unit_anti {X Y w v : ℝ} (hX : 0 < X) (hXY : X < Y) (hw : X * w = 1)
    (hv : Y * v = 1) : v < w := by
  have hv0 : 0 < v := pos_of_unit (lt_trans hX hXY) hv
  refine not_le.mp (fun h => ?_)
  have h1 : 0 ≤ X * (v - w) := mul_nonneg (le_of_lt hX) (sub_nonneg.mpr h)
  have h2 : 0 < (Y - X) * v := mul_pos (sub_pos.mpr hXY) hv0
  linarith

theorem block_rate {l P Q : ℝ} (hP : 0 < P) (h : l + Q = P) :
    l * (1 / P) = 1 - Q / P := by
  have h1 : P * (1 / P) = 1 := unit_cancel hP.ne'
  have h2 : Q / P = Q * (1 / P) := by
    rw [one_div, div_eq_mul_inv]
  have h3 : l = P - Q := by linarith
  rw [h2, h3, sub_mul, h1]

theorem ratio_mono {a b j : ℝ} (hab : a ≤ b) (hj : 0 < j) : a / j ≤ b / j := by
  have h := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hj)
  rw [sub_div] at h
  exact sub_nonneg.mp h

theorem param_exists_aux {n k m : ℕ} (hk : 2 ≤ k) (h1 : 2 * m ≤ n) (h2 : k * 4 ≤ n) :
    ∃ D e : ℕ, D + k = n ∧ e + (m + 1) = D ∧ 1 ≤ e :=
  ⟨n - k, n - k - (m + 1), by omega, by omega, by omega⟩

theorem param_exists {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    ∃ D e : ℕ, D + k = k * m ∧ e + (m + 1) = D ∧ 1 ≤ e :=
  param_exists_aux hk (Nat.mul_le_mul hk (Nat.le_refl m)) (Nat.mul_le_mul (Nat.le_refl k) hm)

theorem shift_count {n k D : ℕ} (h : D + k = n) : n + 2 - k = D + 1 + 1 := by
  omega

theorem size_pos {L M : ℕ} (h2 : 2 ≤ L) (h : L ≤ M) : 0 < M := by
  omega

theorem block_count {P Q : ℕ} (h : Q + 2 ≤ P) : ∃ L : ℕ, L + Q = P ∧ 2 ≤ L ∧ L ≤ P :=
  ⟨P - Q, by omega, by omega, by omega⟩

/-- D^k exceeds e^k by at least two when D exceeds e by at least two. -/
theorem param_blocks {k D e u : ℕ} (hk : 2 ≤ k) (hD : e + u = D) (hu : 2 ≤ u) :
    ∃ L : ℕ, L + e ^ k = D ^ k ∧ 2 ≤ L ∧ L ≤ D ^ k := by
  have hex : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨j, hj⟩ := hex
  have hD0 : 0 < D := by omega
  have heD : e ≤ D := by omega
  have h1 : e ^ j ≤ D ^ j := Nat.pow_le_pow_left heD j
  have h2 : 1 ≤ D ^ j := Nat.succ_le_of_lt (pow_pos hD0 j)
  have h3 : e ^ j * e ≤ D ^ j * e := Nat.mul_le_mul h1 (Nat.le_refl e)
  have h4 : 1 * u ≤ D ^ j * u := Nat.mul_le_mul h2 (Nat.le_refl u)
  have h5 : D ^ j * D = D ^ j * e + D ^ j * u := by
    rw [← Nat.mul_add, hD]
  have h6 : e ^ (j + 1) = e ^ j * e := pow_succ e j
  have h7 : D ^ (j + 1) = D ^ j * D := pow_succ D j
  have h8 : e ^ j * e + 2 ≤ e ^ j * e + 1 * u :=
    Nat.add_le_add (Nat.le_refl _) (by omega)
  have h9 : e ^ k + 2 ≤ D ^ k := by
    rw [hj, h6, h7, h5]
    exact le_trans h8 (Nat.add_le_add h3 h4)
  exact block_count h9

/-- Two chord bounds. The first compares c^k with c. The second compares c^k with a^k when
    a is the point at fraction s between c and one. -/
theorem power_window {k : ℕ} (hk : 0 < k) {a c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h : s + (1 - s) * c = a) :
    1 - c ≤ 1 - c ^ k ∧ 1 - c ^ k ≤ 1 - a ^ k + s := by
  have hk0 : k ≠ 0 := by omega
  have g1 : 0 ≤ 1 - c := by linarith
  have g2 : 1 - c ≤ 1 := by linarith
  have g3 : 0 ≤ 1 - s := by linarith
  have g4 : 1 - s ≤ 1 := by linarith
  have h1 := chord_pow (a := (0 : ℝ)) (l := 1 - c) le_rfl zero_le_one g1 g2 k
  have e1 : 1 - (1 - c) + (1 - c) * (0 : ℝ) = c := by linarith
  rw [e1, zero_pow hk0] at h1
  have h2 := chord_pow (a := c) (l := 1 - s) hc0 hc1 g3 g4 k
  have e2 : 1 - (1 - s) + (1 - s) * c = a := by linarith
  rw [e2] at h2
  have h3 : 0 ≤ s * c ^ k := mul_nonneg hs0 (pow_nonneg hc0 k)
  exact ⟨by linarith, by linarith⟩

/-- All scalar conditions on the parameters, with reciprocals treated as variables. -/
theorem family_scalars {K p v E D w g T z : ℝ} (hK : 0 < K) (hp : K * p = 1) (hp1 : p < 1)
    (hv1 : 1 ≤ v) (hE : 0 < E) (hD : D + K = K * v) (hU : E + (v + 1) = D)
    (hw : D * w = 1) (hg : (D + 2) * g = 1) (hT : (K * v + 1) * T = 1)
    (hz : (v + 1) * z = 1) :
    0 < 1 - (v + 1) * w ∧ 1 - (v + 1) * w < 1 - (v + 1) * g ∧ 1 - (v + 1) * g ≤ 1 ∧
      (1 - (v + 1) * g) * (D + 2) = D + 2 - (v + 1) ∧ 0 ≤ 2 * z ∧ 2 * z ≤ 1 ∧
      2 * z + (1 - 2 * z) * (1 - (v + 1) * w) = 1 - p ∧ p < (v + 1) * T ∧
      (v + 1) * T ≤ (v + 1) * w := by
  have hD0 : 0 < D := by linarith
  have hD2 : 0 < D + 2 := by linarith
  have hX : 0 < K * v + 1 := by linarith
  have hV : 0 < v + 1 := by linarith
  have hw0 : 0 < w := pos_of_unit hD0 hw
  have hg0 : 0 < g := pos_of_unit hD2 hg
  have hT0 : 0 < T := pos_of_unit hX hT
  have hz0 : 0 < z := pos_of_unit hV hz
  have hDg : D < D + 2 := by linarith
  have hDT : D < K * v + 1 := by linarith
  have hgw : g < w := unit_anti hD0 hDg hw hg
  have hTw : T < w := unit_anti hD0 hDT hw hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 0 < E * w := mul_pos hE hw0
    have h2 : (E + (v + 1)) * w = 1 := by
      rw [hU]
      exact hw
    linarith
  · have h1 : 0 < (v + 1) * (w - g) := mul_pos hV (sub_pos.mpr hgw)
    linarith
  · have h1 : 0 < (v + 1) * g := mul_pos hV hg0
    linarith
  · have h1 : (v + 1) * ((D + 2) * g) = v + 1 := by
      rw [hg, mul_one]
    linarith
  · linarith
  · have h1 : 0 ≤ (v - 1) * z := mul_nonneg (sub_nonneg.mpr hv1) (le_of_lt hz0)
    linarith
  · have hD3 : D = K * v - K := by linarith
    have h1 : p * ((K * v - K) * w) = p := by
      rw [← hD3, hw, mul_one]
    have h2 : (K * p) * ((v - 1) * w) = (v - 1) * w := by
      rw [hp, one_mul]
    have h3 : w * ((v + 1) * z) = w := by
      rw [hz, mul_one]
    linarith
  · have h1 : p * ((K * v + 1) * T) = p := by
      rw [hT, mul_one]
    have h2 : (K * p) * (v * T) = v * T := by
      rw [hp, one_mul]
    have h3 : 0 < (1 - p) * T := mul_pos (sub_pos.mpr hp1) hT0
    linarith
  · have h1 : 0 < (v + 1) * (w - T) := mul_pos hV (sub_pos.mpr hTw)
    linarith

theorem small_step {r g N V z : ℝ} (hr : 0 < r) (hg : r * g = 1) (hN : 2 * g < N)
    (hNV : N ≤ V) (hV : 0 < V + 1) (hz : (V + 1) * z = 1) : 2 * z ≤ r := by
  have hz0 : 0 < z := pos_of_unit hV hz
  have h1 : 0 < r * (V - 2 * g) := mul_pos hr (sub_pos.mpr (lt_of_lt_of_le hN hNV))
  have h2 : 0 < r * V - 2 := by linarith
  have h3 : 0 < z * (r * V - 2) := mul_pos hz0 h2
  have h4 : 0 < r * z := mul_pos hr hz0
  have h5 : r * ((V + 1) * z) = r := by
    rw [hz, mul_one]
  linarith

/-- The explicit family has full-purchase value exactly L/M. -/
theorem fam_paid_value {n m k M L : ℕ} {b c : ℝ} (hk : 0 < k) (hmn : m ≤ n) (hM : 0 < M)
    (hL : L ≤ M) (hc : 0 < c) (hcb : c < b) (hb1 : b ≤ 1)
    (hb : b * ((n + 2 - k : ℕ) : ℝ) ≤ ((n + 2 - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))
    (hy : (L : ℝ) * (1 / (M : ℝ)) = 1 - c ^ k) :
    IsPaidValue k (famOk n m k M L) ((L : ℝ) * (1 / (M : ℝ))) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw0 : (0 : ℝ) ≤ 1 / (M : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg M)
  have hwn : (M : ℝ) * (1 / (M : ℝ)) = 1 := unit_cancel hM0
  have hr : IsLottery (famPrior n m k M L (sliceW (n + 1) (m + 1))) :=
    famPrior_lottery (slice_lottery (by omega)) hk hL
  have hcap : ∀ d : Fin k → FamAction n k M,
      ∑ s : FamState n m k M L, famPrior n m k M L (sliceW (n + 1) (m + 1)) s *
        listHit (famOk n m k M L) d s ≤ (L : ℝ) * (1 / (M : ℝ)) :=
    fun d => (fam_list_cap hk hmn hL hc hcb hb1 hb hy d).1
  exact paid_value_of_list_cap (famOk n m k M L)
    (famPrior n m k M L (sliceW (n + 1) (m + 1))) hr hcap
    (fam_paid_guarantee (n := n) (m := m) (k := k) (M := M) (L := L) hw0 hwn)

/-- For every k at least 2 and m at least 4 the family has parameters meeting all numerical
    conditions. Its full-purchase value exceeds the independent-draw value at 1/k by at
    most 2/(m+1). -/
theorem fam_instance {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) {z : ℝ}
    (hz : ((m : ℝ) + 1) * z = 1) :
    ∃ M L : ℕ, IsFreeValue (famOk (k * m) m k M L) (1 / (k : ℝ)) ∧
      IsPaidValue k (famOk (k * m) m k M L) ((L : ℝ) * (1 / (M : ℝ))) ∧
      1 / (k : ℝ) < ((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) ∧
      ((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) ≤ (L : ℝ) * (1 / (M : ℝ)) ∧
      (L : ℝ) * (1 / (M : ℝ)) ≤ 1 - (1 - 1 / (k : ℝ)) ^ k + 2 * z ∧
      (1 - 1 / (k : ℝ)) / ((L : ℝ) * (1 / (M : ℝ)) - 1 / (k : ℝ)) ≤
        qR k (famOk (k * m) m k M L) ((L : ℝ) * (1 / (M : ℝ)))
            (((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1))) /
          qJ k (famOk (k * m) m k M L)
            (((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1))) := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ m := by omega
  have hu : 2 ≤ m + 1 := by omega
  obtain ⟨D, e, hDn, heD, he1⟩ := param_exists hk hm
  have he0 : 0 < e := Nat.lt_of_lt_of_le Nat.zero_lt_one he1
  have hN : k * m + 2 - k = D + 1 + 1 := shift_count hDn
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hE : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he0
  have hv1 : (1 : ℝ) ≤ (m : ℝ) := by
    have h : ((1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm1
    rw [Nat.cast_one] at h
    exact h
  have cD : (D : ℝ) + (k : ℝ) = (k : ℝ) * (m : ℝ) := by
    have h : ((D + k : ℕ) : ℝ) = ((k * m : ℕ) : ℝ) :=
      congrArg (fun v : ℕ => (v : ℝ)) hDn
    rw [Nat.cast_add, Nat.cast_mul] at h
    exact h
  have cU : (e : ℝ) + ((m : ℝ) + 1) = (D : ℝ) := by
    have h : ((e + (m + 1) : ℕ) : ℝ) = (D : ℝ) := congrArg (fun v : ℕ => (v : ℝ)) heD
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hD0 : (0 : ℝ) < (D : ℝ) := by linarith
  have hD2 : (0 : ℝ) < (D : ℝ) + 2 := by linarith
  have cN : ((k * m + 2 - k : ℕ) : ℝ) = (D : ℝ) + 2 := by
    have h0 : ((k * m + 2 - k : ℕ) : ℝ) = ((D + 1 + 1 : ℕ) : ℝ) :=
      congrArg (fun v : ℕ => (v : ℝ)) hN
    have h1 : ((D + 1 + 1 : ℕ) : ℝ) = (D : ℝ) + 1 + 1 := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have h2 : (D : ℝ) + 1 + 1 = (D : ℝ) + 2 := by linarith
    exact h0.trans (h1.trans h2)
  have cU1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  have cKm : ((k * m : ℕ) : ℝ) = (k : ℝ) * (m : ℝ) := Nat.cast_mul k m
  have hX : (0 : ℝ) < ((k * m : ℕ) : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ ((k * m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hT : ((k : ℝ) * (m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) = 1 := by
    rw [← cKm]
    exact unit_cancel hX.ne'
  have hp : (k : ℝ) * (1 / (k : ℝ)) = 1 := unit_cancel hK.ne'
  have hp1 : 1 / (k : ℝ) < 1 := sub_pos.mp (base_range hk).1
  have hw : (D : ℝ) * (1 / (D : ℝ)) = 1 := unit_cancel hD0.ne'
  have hg : ((D : ℝ) + 2) * (1 / ((D : ℝ) + 2)) = 1 := unit_cancel hD2.ne'
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ :=
    family_scalars hK hp hp1 hv1 hE cD cU hw hg hT hz
  obtain ⟨p1, p2⟩ :=
    power_window hk0 (le_of_lt s1) (le_of_lt (lt_of_lt_of_le s2 s3)) s5 s6 s7
  obtain ⟨L, hLs, hL2, hLM⟩ := param_blocks hk heD hu
  have hM : 0 < D ^ k := size_pos hL2 hLM
  have cL : (L : ℝ) + (e : ℝ) ^ k = (D : ℝ) ^ k := by
    have h : ((L + e ^ k : ℕ) : ℝ) = ((D ^ k : ℕ) : ℝ) :=
      congrArg (fun v : ℕ => (v : ℝ)) hLs
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at h
    exact h
  have hcdiv : 1 - ((m : ℝ) + 1) * (1 / (D : ℝ)) = (e : ℝ) / (D : ℝ) := by
    have h0 : (m : ℝ) + 1 + (e : ℝ) = (D : ℝ) := by linarith
    have h : ((m : ℝ) + 1) * (1 / (D : ℝ)) = 1 - (e : ℝ) / (D : ℝ) := block_rate hD0 h0
    rw [h]
    exact sub_sub_cancel _ _
  have hy : (L : ℝ) * (1 / ((D ^ k : ℕ) : ℝ)) =
      1 - (1 - ((m : ℝ) + 1) * (1 / (D : ℝ))) ^ k := by
    rw [hcdiv, div_pow, Nat.cast_pow]
    exact block_rate (pow_pos hD0 k) cL
  have hty : ((m : ℝ) + 1) * (1 / (((k * m : ℕ) : ℝ) + 1)) ≤
      (L : ℝ) * (1 / ((D ^ k : ℕ) : ℝ)) := by
    rw [hy]
    rw [sub_sub_cancel] at p1
    exact le_trans s9 p1
  have hb : (1 - ((m : ℝ) + 1) * (1 / ((D : ℝ) + 2))) * ((k * m + 2 - k : ℕ) : ℝ) ≤
      ((k * m + 2 - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) := by
    rw [cN, cU1]
    exact le_of_eq s4
  refine ⟨D ^ k, L, fam_free_value hk0 hm0 hLM, ?_, s8, hty, ?_, ?_⟩
  · exact fam_paid_value hk0 (le_scale hk0 m) hM hLM s1 s2 s3 hb hy
  · rw [hy]
    exact p2
  · exact fam_ratio_explicit hk hm0 hL2 hLM hty s1 s2 s3 hb hy

/-- Every constant below the claimed supremum is exceeded by the refitting ratio of some
    member of the explicit finite family. -/
theorem refit_ratio_approach {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c < 1 / gapFactor k) :
    ∃ m M L : ℕ, ∃ y t : ℝ, IsFreeValue (famOk (k * m) m k M L) (1 / (k : ℝ)) ∧
      IsPaidValue k (famOk (k * m) m k M L) y ∧ 1 / (k : ℝ) < t ∧ t ≤ y ∧
      c < qR k (famOk (k * m) m k M L) y t / qJ k (famOk (k * m) m k M L) t := by
  obtain ⟨r, hr, hnear⟩ := near_sharp_value hk hc
  have hrec : ∃ g : ℝ, r * g = 1 := ⟨1 / r, unit_cancel hr.ne'⟩
  obtain ⟨g, hg⟩ := hrec
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * g)
  have hm4 : 4 ≤ N + 4 := by omega
  have hle : N ≤ N + 4 := by omega
  have hU : (0 : ℝ) < ((N + 4 : ℕ) : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ ((N + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hz : (((N + 4 : ℕ) : ℝ) + 1) * (1 / (((N + 4 : ℕ) : ℝ) + 1)) = 1 :=
    unit_cancel hU.ne'
  have hNm : (N : ℝ) ≤ ((N + 4 : ℕ) : ℝ) := Nat.cast_le.mpr hle
  have hsmall : 2 * (1 / (((N + 4 : ℕ) : ℝ) + 1)) ≤ r := small_step hr hg hN hNm hU hz
  have hstep : ∀ A B C : ℝ, B ≤ C → A + B ≤ A + C := by
    intro A B C h
    linarith
  obtain ⟨M, L, h1, h2, h3, h4, h5, h6⟩ := fam_instance hk hm4 hz
  refine ⟨N + 4, M, L, _, _, h1, h2, h3, h4, lt_of_lt_of_le ?_ h6⟩
  exact hnear _ (lt_of_lt_of_le h3 h4) (le_trans h5 (hstep _ _ _ hsmall))

/- The two suprema over all finite instances with x < t ≤ y. This completes the lower half
   that the header comment of this namespace lists as missing. -/

/-- r is the ratio qR/qJ of some finite instance with target t in (x, y]. -/
def IsRefitRatio (k : ℕ) (r : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (_dA : DecidableEq A) (ok : S → A → Bool) (x y t : ℝ),
    IsFreeValue ok x ∧ IsPaidValue k ok y ∧ x < t ∧ t ≤ y ∧ r = qR k ok y t / qJ k ok t

/-- r is the ratio qS/qJ of some finite instance with target t in (x, y]. -/
def IsSeparateRatio (k : ℕ) (r : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (_dA : DecidableEq A) (ok : S → A → Bool) (x y t : ℝ),
    IsFreeValue ok x ∧ IsPaidValue k ok y ∧ x < t ∧ t ≤ y ∧ r = qS k ok x y t / qJ k ok t

/-- C is the least upper bound of the reals satisfying P, and none of them equals C. -/
def IsUnattainedSup (P : ℝ → Prop) (C : ℝ) : Prop :=
  (∀ r, P r → r < C) ∧ ∀ c, c < C → ∃ r, P r ∧ c < r

theorem refit_ratio_mem {S A : Type} [iS : Fintype S] [dS : DecidableEq S] [iA : Fintype A]
    [dA : DecidableEq A] {k : ℕ} (ok : S → A → Bool) {x y t : ℝ} (hx : IsFreeValue ok x)
    (hy : IsPaidValue k ok y) (hxt : x < t) (hty : t ≤ y) :
    IsRefitRatio k (qR k ok y t / qJ k ok t) := by
  unfold IsRefitRatio
  exact ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty, rfl⟩

theorem separate_ratio_mem {S A : Type} [iS : Fintype S] [dS : DecidableEq S]
    [iA : Fintype A] [dA : DecidableEq A] {k : ℕ} (ok : S → A → Bool) {x y t : ℝ}
    (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y) (hxt : x < t) (hty : t ≤ y) :
    IsSeparateRatio k (qS k ok x y t / qJ k ok t) := by
  unfold IsSeparateRatio
  exact ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty, rfl⟩

/-- Unrestricted decoder refitting keeps the full constant. -/
theorem refit_frontier {k : ℕ} (hk : 2 ≤ k) :
    IsUnattainedSup (IsRefitRatio k) (1 / gapFactor k) := by
  unfold IsUnattainedSup
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty, h⟩ := hr
    rw [h]
    exact (strict_universal_bound hk ok hx hy hxt hty).2.2.2.1
  · intro c hc
    obtain ⟨m, M, L, y, t, h1, h2, h3, h4, h5⟩ := refit_ratio_approach hk hc
    exact ⟨_, refit_ratio_mem _ h1 h2 h3 h4, h5⟩

theorem separate_frontier {k : ℕ} (hk : 2 ≤ k) :
    IsUnattainedSup (IsSeparateRatio k) (1 / gapFactor k) := by
  unfold IsUnattainedSup
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty, h⟩ := hr
    rw [h]
    exact (strict_universal_bound hk ok hx hy hxt hty).2.2.2.2
  · intro c hc
    obtain ⟨m, M, L, y, t, h1, h2, h3, h4, h5⟩ := refit_ratio_approach hk hc
    have hb := strict_universal_bound hk _ h1 h2 h3 h4
    exact ⟨_, separate_ratio_mem _ h1 h2 h3 h4,
      lt_of_lt_of_le h5 (ratio_mono hb.2.1 hb.2.2.1)⟩

/-- Both suprema equal 1/(1-(1-1/k)^(k-1)) for every k at least 2, and neither is
    attained by a finite instance. -/
theorem sharp_frontier {k : ℕ} (hk : 2 ≤ k) :
    IsUnattainedSup (IsRefitRatio k) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) ∧
      IsUnattainedSup (IsSeparateRatio k) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) := by
  have h1 := refit_frontier hk
  have h2 := separate_frontier hk
  unfold gapFactor at h1 h2
  exact ⟨h1, h2⟩

/- Exact minimal purchase rates and a finite ternary witness. Minima are stated as attained
   rates, so they do not depend on the infimum convention behind qJ, qR and qS. -/

/-- q satisfies P and is the least rate that does. -/
def IsMinRate (P : ℝ → Prop) (q : ℝ) : Prop :=
  P q ∧ ∀ r : ℝ, P r → q ≤ r

theorem cancel_le {a j q : ℝ} (ha : 0 < a) (h : a * j ≤ a * q) : j ≤ q := by
  refine not_lt.mp (fun hlt => ?_)
  have h1 : 0 < a * (j - q) := mul_pos ha (sub_pos.mpr hlt)
  linarith

theorem scale_le {j y : ℝ} (hj : 0 ≤ j) (hy : y ≤ 1) : j * y ≤ j := by
  have h : 0 ≤ j * (1 - y) := mul_nonneg hj (sub_nonneg.mpr hy)
  linarith

theorem value_ratio {a d c : ℝ} (hd : 0 < d) (h : a = c * d) : a / d = c := by
  have h1 : d * (1 / d) = 1 := unit_cancel hd.ne'
  have h2 : a / d = a * (1 / d) := by
    rw [one_div, div_eq_mul_inv]
  rw [h2, h, mul_assoc, h1, mul_one]

theorem rate_le_of_bound {a d q : ℝ} (hd : 0 < d) (h : a ≤ q * d) : a / d ≤ q := by
  have h1 : a / d ≤ q * d / d := ratio_mono h hd
  have h2 : q * d / d = q := value_ratio hd rfl
  exact le_trans h1 (le_of_eq h2)

/-- Slack in full-purchase optimality of at least j y restores the joint minimum j. -/
theorem refit_slack_exact {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y t j e : ℝ} (hy : IsPaidValue k ok y)
    (hmin : IsMinRate (JointRate k ok t) j) (he : j * y ≤ e) :
    IsMinRate (RefitRate k ok (y - e) t) j := by
  unfold IsMinRate at hmin
  obtain ⟨h1, h2⟩ := hmin
  have h3 : y - e ≤ (1 - j) * y := by linarith
  have h4 : RefitRate k ok ((1 - j) * y) t j := refit_slack_rate ok hy h1
  unfold IsMinRate
  exact ⟨refit_rate_relax ok h3 h4, fun q h => h2 q (joint_of_refit ok h)⟩

/-- Exact minimal purchase rates from a joint policy with gain (1-x)j and a prior capping
    single actions by x and refits of optimal questions by y. All three are attained. -/
theorem exact_rates {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) {x y t j : ℝ} (hx : IsFreeValue ok x)
    (hy : IsPaidValue k ok y) (hxt : x < t) (hty : t ≤ y) (hjoint : JointRate k ok t j)
    (hj : (1 - x) * j ≤ t - x) (rB : S → ℝ) (hrB : IsLottery rB)
    (hfree : ∀ a, ∑ s, rB s * hit ok s a ≤ x)
    (hpaid : ∀ m : Paid S A k → ℝ, IsLottery m → (∀ s, y ≤ paidSuccess ok m s) →
      ∀ f : S → Fin k, 0 < questionMass m f →
        ∀ d : Fin k → A, ∑ s, rB s * hit ok s (d (f s)) ≤ y) :
    (1 - x) / (y - x) ≤ qR k ok y t / qJ k ok t ∧ IsMinRate (JointRate k ok t) j ∧
      IsMinRate (RefitRate k ok y t) ((t - x) / (y - x)) ∧
      IsMinRate (SeparateRate k ok x y t) ((t - x) / (y - x)) ∧
      ∀ e : ℝ, j ≤ e → IsMinRate (RefitRate k ok (y - e) t) j := by
  have hy1 : y ≤ 1 := paid_value_le_one ok hy
  have hx1 : 0 < 1 - x := by linarith
  have hd : 0 < y - x := by linarith
  have hsep : SeparateRate k ok x y t ((t - x) / (y - x)) :=
    separate_exists ok hx hy hxt hty
  have hlow : ∀ q : ℝ, RefitRate k ok y t q → (t - x) / (y - x) ≤ q := by
    intro q h
    have h1 : t ≤ (1 - q) * x + q * y := refit_rate_lower ok rB hrB hfree hpaid h
    have h2 : t - x ≤ q * (y - x) := by linarith
    exact rate_le_of_bound hd h2
  have hjlow : ∀ q : ℝ, JointRate k ok t q → j ≤ q := by
    intro q h
    obtain ⟨u, v, hp⟩ := h
    have h1 : t ≤ (1 - q) * x + q := joint_unit_bound ok hx hp
    have h2 : (1 - x) * j ≤ (1 - x) * q := by linarith
    exact cancel_le hx1 h2
  have hminJ : IsMinRate (JointRate k ok t) j := by
    unfold IsMinRate
    exact ⟨hjoint, hjlow⟩
  have hminR : IsMinRate (RefitRate k ok y t) ((t - x) / (y - x)) := by
    unfold IsMinRate
    exact ⟨refit_of_separate ok hsep, hlow⟩
  have hminS : IsMinRate (SeparateRate k ok x y t) ((t - x) / (y - x)) := by
    unfold IsMinRate
    exact ⟨hsep, fun q h => hlow q (refit_of_separate ok h)⟩
  have hslack : ∀ e : ℝ, j ≤ e → IsMinRate (RefitRate k ok (y - e) t) j :=
    fun e he => refit_slack_exact ok hy hminJ
      (le_trans (scale_le (joint_rate_nonneg ok hjoint) hy1) he)
  exact ⟨refit_ratio_lower hk ok hx hy hxt hty hjoint hj rB hrB hfree hpaid,
    hminJ, hminR, hminS, hslack⟩

/-- Exact rates of the explicit family. The joint minimum is w = 1/(km+1), the refitted and
    separate minima are both (t-x)/(y-x), and any slack of at least w removes the penalty. -/
theorem fam_exact_rates {m k M L : ℕ} {b c x y t w : ℝ} (hk : 2 ≤ k) (hm : 0 < m)
    (hL2 : 2 ≤ L) (hL : L ≤ M) (ex : x = 1 / (k : ℝ))
    (ew : w = 1 / (((k * m : ℕ) : ℝ) + 1)) (et : t = ((m : ℝ) + 1) * w)
    (ey : y = (L : ℝ) * (1 / (M : ℝ))) (hty : t ≤ y) (hc : 0 < c) (hcb : c < b)
    (hb1 : b ≤ 1)
    (hb : b * ((k * m + 2 - k : ℕ) : ℝ) ≤ ((k * m + 2 - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))
    (hy : y = 1 - c ^ k) :
    IsFreeValue (famOk (k * m) m k M L) x ∧ IsPaidValue k (famOk (k * m) m k M L) y ∧
      x < t ∧
      (1 - x) / (y - x) ≤
        qR k (famOk (k * m) m k M L) y t / qJ k (famOk (k * m) m k M L) t ∧
      IsMinRate (JointRate k (famOk (k * m) m k M L) t) w ∧
      IsMinRate (RefitRate k (famOk (k * m) m k M L) y t) ((t - x) / (y - x)) ∧
      IsMinRate (SeparateRate k (famOk (k * m) m k M L) x y t) ((t - x) / (y - x)) ∧
      ∀ e : ℝ, w ≤ e → IsMinRate (RefitRate k (famOk (k * m) m k M L) (y - e) t) w := by
  have hk0 : 0 < k := by omega
  have hM : 0 < M := by omega
  have hn : 0 < k * m := Nat.mul_pos hk0 hm
  have hmn : m ≤ k * m := le_scale hk0 m
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hX : (0 : ℝ) < ((k * m : ℕ) : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ ((k * m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hyc : (L : ℝ) * (1 / (M : ℝ)) = 1 - c ^ k := ey.symm.trans hy
  have hxv : IsFreeValue (famOk (k * m) m k M L) x := by
    rw [ex]
    exact fam_free_value hk0 hm hL
  have hyv : IsPaidValue k (famOk (k * m) m k M L) y := by
    rw [ey]
    exact fam_paid_value hk0 hmn hM hL hc hcb hb1 hb hyc
  have hp : (k : ℝ) * x = 1 := by
    rw [ex]
    exact unit_cancel hK.ne'
  have hw : (((k * m : ℕ) : ℝ) + 1) * w = 1 := by
    rw [ew]
    exact unit_cancel hX.ne'
  have cKm : ((k * m : ℕ) : ℝ) = (k : ℝ) * (m : ℝ) := Nat.cast_mul k m
  have hw2 : ((k : ℝ) * (m : ℝ) + 1) * w = 1 := by
    rw [← cKm]
    exact hw
  have hw0 : 0 < w := pos_of_unit hX hw
  have hx0 : 0 < x := pos_of_unit hK hp
  have hx1 : 0 < 1 - x := by
    rw [ex]
    exact (base_range hk).1
  have hgain : t - x = (1 - x) * w := by
    rw [et]
    exact target_algebra hp hw2
  have hxt : x < t := by
    have h : 0 < (1 - x) * w := mul_pos hx1 hw0
    linarith
  have hjoint : JointRate k (famOk (k * m) m k M L) t w := by
    rw [et]
    exact fam_joint hk0 (le_of_lt hw0) hw
  have hdraw : 1 - (1 - x) ^ k < y :=
    independent_draws_strict hk (famOk (k * m) m k M L) hxv hyv hx0 (sub_pos.mp hx1)
  rw [ex] at hdraw
  have hth : 1 ≤ y * (2 - 1 / (k : ℝ)) := value_threshold hk (le_of_lt hdraw)
  have hr : IsLottery (famPrior (k * m) m k M L (sliceW (k * m + 1) (m + 1))) :=
    famPrior_lottery (slice_lottery (Nat.add_le_add_right hmn 1)) hk0 hL
  have hfull : ∀ s : FamState (k * m) m k M L,
      0 < famPrior (k * m) m k M L (sliceW (k * m + 1) (m + 1)) s :=
    fun s => famPrior_pos hk0 hmn hL s
  have hrB : IsLottery (famPrior (k * m) m k M L (typeB (k * m) m)) :=
    famPrior_lottery (typeB_lottery hmn) hk0 hL
  have hfree : ∀ a : FamAction (k * m) k M,
      ∑ s : FamState (k * m) m k M L, famPrior (k * m) m k M L (typeB (k * m) m) s *
        hit (famOk (k * m) m k M L) s a ≤ x := by
    intro a
    rw [ex]
    exact fam_free_cap hk0 hn hmn hL (sample_rate hk0 m) a
  have hlist : ∀ d : Fin k → FamAction (k * m) k M,
      ∑ s : FamState (k * m) m k M L,
        famPrior (k * m) m k M L (sliceW (k * m + 1) (m + 1)) s *
          listHit (famOk (k * m) m k M L) d s ≤ y := by
    intro d
    rw [ey]
    exact (fam_list_cap hk0 hmn hL hc hcb hb1 hb hyc d).1
  have hwit : ∀ d : Fin k → FamAction (k * m) k M,
      ∑ s : FamState (k * m) m k M L,
        famPrior (k * m) m k M L (sliceW (k * m + 1) (m + 1)) s *
          listHit (famOk (k * m) m k M L) d s = y →
        IsWitnessList (famOk (k * m) m k M L)
          (famPrior (k * m) m k M L (typeB (k * m) m)) y d := by
    intro d hcov
    have hcov2 : famCov (k * m) m k M L d = (L : ℝ) * (1 / (M : ℝ)) := hcov.trans ey
    rw [ey]
    exact fam_witness_list hk0 hn hmn hL2 hL (sample_rate hk0 m) d
      ((fam_list_cap hk0 hmn hL hc hcb hb1 hb hyc d).2 hcov2) hcov2
  have h := exact_rates hk (famOk (k * m) m k M L) hxv hyv hxt hty hjoint
    (le_of_eq hgain.symm) (famPrior (k * m) m k M L (typeB (k * m) m)) hrB hfree
    (fun u hu hopt f hf d => witness_list_refit_cap hk0 (famOk (k * m) m k M L)
      (famPrior (k * m) m k M L (sliceW (k * m + 1) (m + 1)))
      (famPrior (k * m) m k M L (typeB (k * m) m)) hr hfull hrB hlist hwit hth
      u hu hopt f hf d)
  exact ⟨hxv, hyv, hxt, h⟩

/- Numerical facts for k = 3, m = 4, M = 729 and L = 665. -/

theorem cast_value {a b : ℕ} (h : a = b) : (a : ℝ) = (b : ℝ) :=
  congrArg (fun v : ℕ => (v : ℝ)) h

theorem ternary_counts {n k m M L : ℕ} (hn : n = 3 * m) (hk : k = 3) (hm : m = 4)
    (hM : M = 729) (hL : L = 665) :
    n = 12 ∧ n + 2 - k = 11 ∧ m + 1 = 5 ∧ 2 ≤ k ∧ 0 < m ∧ 2 ≤ L ∧ L ≤ M :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem ternary_cube {c : ℝ} {k : ℕ} (hk : k = 3) (hc : c = 4 / 9) :
    665 / 729 = 1 - c ^ k := by
  have hk1 : k = 0 + 1 + 1 + 1 := by omega
  have h1 : c ^ k = c * c * c := by
    rw [hk1, pow_succ, pow_succ, pow_succ, pow_zero, one_mul]
  have h2 : c * c = 4 / 9 * c := congrArg (fun v : ℝ => v * c) hc
  have h3 : c * c = 16 / 81 := by linarith
  have h4 : c * c * c = 16 / 81 * c := congrArg (fun v : ℝ => v * c) h3
  linarith

theorem ternary_scalars {K V X N U E D p w z : ℝ} (hK : K = 3) (hV : V = 4) (hX : X = 12)
    (hN : N = 11) (hU : U = 5) (hE : E = 665) (hD : D = 729) (hp : K * p = 1)
    (hw : (X + 1) * w = 1) (hz : D * z = 1) :
    1 / 3 = p ∧ 1 / 13 = w ∧ 5 / 13 = (V + 1) * (1 / 13) ∧ 665 / 729 = E * z ∧
      6 / 11 * N ≤ N - U := by
  rw [hK] at hp
  rw [hX] at hw
  rw [hD] at hz
  rw [hE]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem ternary_consts {a b x s y : ℝ} (ha : a = 4 / 9) (hb : b = 6 / 11) (hx : x = 1 / 3)
    (hs : s = 5 / 13) (hy : y = 665 / 729) :
    0 < a ∧ a < b ∧ b ≤ 1 ∧ x < s ∧ s ≤ y :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem ternary_quotient {x y t : ℝ} (hx : x = 1 / 3) (hy : y = 665 / 729)
    (ht : t = 5 / 13) :
    (t - x) / (y - x) = 243 / 2743 ∧ (1 - x) / (y - x) = 243 / 211 := by
  have hd : 0 < y - x := by linarith
  have h1 : t - x = 243 / 2743 * (y - x) := by linarith
  have h2 : 1 - x = 243 / 211 * (y - x) := by linarith
  exact ⟨value_ratio hd h1, value_ratio hd h2⟩

theorem base_third {K p : ℝ} (hK : K = 3) (hp : K * p = 1) : 1 - p = 2 / 3 := by
  rw [hK] at hp
  linarith

theorem square_value {a : ℝ} {j : ℕ} (hj : j = 0 + 1 + 1) (ha : a = 2 / 3) :
    1 - a ^ j = 5 / 9 := by
  have h1 : a ^ j = a * a := by
    rw [hj, pow_succ, pow_succ, pow_zero, one_mul]
  have h2 : a * a = 2 / 3 * a := congrArg (fun v : ℝ => v * a) ha
  linarith

/-- The ternary constant is 9/5. -/
theorem ternary_gap {k : ℕ} (hk : k = 3) : 1 / gapFactor k = 9 / 5 := by
  have c3 : ((3 : ℕ) : ℝ) = 3 := by simp
  have cK : (k : ℝ) = 3 := (cast_value hk).trans c3
  have hK0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : (k : ℝ) * (1 / (k : ℝ)) = 1 := unit_cancel hK0
  have ha : 1 - 1 / (k : ℝ) = 2 / 3 := base_third cK hp
  have hj : k - 1 = 0 + 1 + 1 := by omega
  have hg : gapFactor k = 5 / 9 := by
    unfold gapFactor
    exact square_value hj ha
  have h1 : 0 < gapFactor k := by linarith
  have h2 : 1 = 9 / 5 * gapFactor k := by linarith
  exact value_ratio h1 h2

/-- Ternary certificate, stated with symbolic sizes so that no large type is unfolded. -/
theorem ternary_rates {k m M L : ℕ} (hk : k = 3) (hm : m = 4) (hM : M = 729)
    (hL : L = 665) :
    IsFreeValue (famOk (k * m) m k M L) (1 / 3) ∧
      IsPaidValue k (famOk (k * m) m k M L) (665 / 729) ∧
      243 / 211 ≤ qR k (famOk (k * m) m k M L) (665 / 729) (5 / 13) /
        qJ k (famOk (k * m) m k M L) (5 / 13) ∧
      qR k (famOk (k * m) m k M L) (665 / 729) (5 / 13) /
        qJ k (famOk (k * m) m k M L) (5 / 13) < 9 / 5 ∧
      IsMinRate (JointRate k (famOk (k * m) m k M L) (5 / 13)) (1 / 13) ∧
      IsMinRate (RefitRate k (famOk (k * m) m k M L) (665 / 729) (5 / 13)) (243 / 2743) ∧
      IsMinRate (SeparateRate k (famOk (k * m) m k M L) (1 / 3) (665 / 729) (5 / 13))
        (243 / 2743) ∧
      IsMinRate (RefitRate k (famOk (k * m) m k M L) (665 / 729 - 1 / 13) (5 / 13))
        (1 / 13) := by
  have hn : k * m = 3 * m := by rw [hk]
  obtain ⟨n1, n2, n3, g1, g2, g3, g4⟩ := ternary_counts hn hk hm hM hL
  have c3 : ((3 : ℕ) : ℝ) = 3 := by simp
  have c4 : ((4 : ℕ) : ℝ) = 4 := by simp
  have c5 : ((5 : ℕ) : ℝ) = 5 := by simp
  have c11 : ((11 : ℕ) : ℝ) = 11 := by simp
  have c12 : ((12 : ℕ) : ℝ) = 12 := by simp
  have c665 : ((665 : ℕ) : ℝ) = 665 := by simp
  have c729 : ((729 : ℕ) : ℝ) = 729 := by simp
  have cK : (k : ℝ) = 3 := (cast_value hk).trans c3
  have cV : (m : ℝ) = 4 := (cast_value hm).trans c4
  have cX : ((k * m : ℕ) : ℝ) = 12 := (cast_value n1).trans c12
  have cN : ((k * m + 2 - k : ℕ) : ℝ) = 11 := (cast_value n2).trans c11
  have cU : ((m + 1 : ℕ) : ℝ) = 5 := (cast_value n3).trans c5
  have cE : (L : ℝ) = 665 := (cast_value hL).trans c665
  have cD : (M : ℝ) = 729 := (cast_value hM).trans c729
  have hK0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX : (0 : ℝ) < ((k * m : ℕ) : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ ((k * m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨s1, s2, s3, s4, s5⟩ := ternary_scalars cK cV cX cN cU cE cD
    (unit_cancel hK0) (unit_cancel hX.ne') (unit_cancel hD0)
  obtain ⟨k1, k2, k3, k4, k5⟩ := ternary_consts (a := 4 / 9) (b := 6 / 11) (x := 1 / 3)
    (s := 5 / 13) (y := 665 / 729) rfl rfl rfl rfl rfl
  obtain ⟨q1, q2⟩ := ternary_quotient (x := 1 / 3) (y := 665 / 729) (t := 5 / 13)
    rfl rfl rfl
  have hcube : 665 / 729 = 1 - (4 / 9 : ℝ) ^ k := ternary_cube hk rfl
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
    fam_exact_rates g1 g2 g3 g4 s1 s2 s3 s4 k5 k1 k2 k3 s5 hcube
  rw [q2] at r4
  rw [q1] at r6
  rw [q1] at r7
  have hu := strict_universal_bound g1 (famOk (k * m) m k M L) r1 r2 r3 k5
  exact ⟨r1, r2, r4, lt_of_lt_of_le hu.2.2.2.1 (le_of_eq (ternary_gap hk)), r5, r6, r7,
    r8 (1 / 13) le_rfl⟩

/-- A finite k = 3 witness with 12 X actions, 3 Y actions and 729 designated blocks, 665 of
    them occupied. Free value 1/3, full-purchase value 665/729 and target 5/13. The joint
    minimum is 1/13 and the refitted minimum is 243/2743, a factor of 243/211. Slack 1/13 in
    full-purchase optimality restores the joint minimum. -/
theorem ternary_witness :
    IsFreeValue (famOk (3 * 4) 4 3 729 665) (1 / 3) ∧
      IsPaidValue 3 (famOk (3 * 4) 4 3 729 665) (665 / 729) ∧
      243 / 211 ≤ qR 3 (famOk (3 * 4) 4 3 729 665) (665 / 729) (5 / 13) /
        qJ 3 (famOk (3 * 4) 4 3 729 665) (5 / 13) ∧
      qR 3 (famOk (3 * 4) 4 3 729 665) (665 / 729) (5 / 13) /
        qJ 3 (famOk (3 * 4) 4 3 729 665) (5 / 13) < 9 / 5 ∧
      IsMinRate (JointRate 3 (famOk (3 * 4) 4 3 729 665) (5 / 13)) (1 / 13) ∧
      IsMinRate (RefitRate 3 (famOk (3 * 4) 4 3 729 665) (665 / 729) (5 / 13))
        (243 / 2743) ∧
      IsMinRate (SeparateRate 3 (famOk (3 * 4) 4 3 729 665) (1 / 3) (665 / 729) (5 / 13))
        (243 / 2743) ∧
      IsMinRate (RefitRate 3 (famOk (3 * 4) 4 3 729 665) (665 / 729 - 1 / 13) (5 / 13))
        (1 / 13) :=
  ternary_rates (k := 3) (m := 4) (M := 729) (L := 665) rfl rfl rfl rfl

/-- For k = 3 both suprema equal 9/5 and neither is attained. -/
theorem ternary_frontier :
    IsUnattainedSup (IsRefitRatio 3) (9 / 5) ∧
      IsUnattainedSup (IsSeparateRatio 3) (9 / 5) := by
  have hg : 1 / gapFactor 3 = 9 / 5 := ternary_gap rfl
  have h1 := refit_frontier (k := 3) (by omega)
  have h2 := separate_frontier (k := 3) (by omega)
  rw [hg] at h1
  rw [hg] at h2
  exact ⟨h1, h2⟩

/-- Final statement. Unrestricted decoder refitting keeps the full supremum for every k at
    least 2, no finite instance attains it, and a finite ternary instance already has a
    refitting ratio of at least 243/211. -/
theorem k_answer_refit_frontier :
    (∀ k : ℕ, 2 ≤ k →
      IsUnattainedSup (IsRefitRatio k) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) ∧
        IsUnattainedSup (IsSeparateRatio k) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) ∧
      ∃ r : ℝ, IsRefitRatio 3 r ∧ 243 / 211 ≤ r ∧ r < 9 / 5 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := ternary_witness
  obtain ⟨k1, k2, k3, k4, k5⟩ := ternary_consts (a := 4 / 9) (b := 6 / 11) (x := 1 / 3)
    (s := 5 / 13) (y := 665 / 729) rfl rfl rfl rfl rfl
  exact ⟨fun k hk => sharp_frontier hk,
    ⟨_, refit_ratio_mem (famOk (3 * 4) 4 3 729 665) w1 w2 k4 k5, w3, w4⟩⟩

end KAnswerRefit

namespace KAnswerRefit

/- The small ternary witness with n = 9, m = 3, M = 5 and L = 4. The list cap uses the prior
   A/4 + 3B/4, because the uniform subset prior does not cap three X actions by 4/5. The
   label coordinate is kept in the list profile, so Y actions are charged exactly. -/

/-- An attained least rate is the infimum of the feasible rates. -/
theorem min_rate_sInf {P : ℝ → Prop} {q : ℝ} (h : IsMinRate P q) :
    sInf (setOf (fun r : ℝ => P r)) = q := by
  obtain ⟨h1, h2⟩ := h
  have hq : q ∈ setOf (fun r : ℝ => P r) := h1
  have hlow : ∀ r, r ∈ setOf (fun r : ℝ => P r) → q ≤ r := fun r hr => h2 r hr
  exact le_antisymm (csInf_le ⟨q, mem_lowerBounds.mpr hlow⟩ hq) (le_csInf ⟨q, hq⟩ hlow)

/-- Attained least rates are the infima behind qJ, qR and qS, for every finite instance. -/
theorem exact_infima {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {x y t a b c : ℝ} (hJ : IsMinRate (JointRate k ok t) a)
    (hR : IsMinRate (RefitRate k ok y t) b) (hS : IsMinRate (SeparateRate k ok x y t) c) :
    qJ k ok t = a ∧ qR k ok y t = b ∧ qS k ok x y t = c := by
  refine ⟨?_, ?_, ?_⟩
  · unfold qJ
    exact min_rate_sInf hJ
  · unfold qR
    exact min_rate_sInf hR
  · unfold qS
    exact min_rate_sInf hS

/- Scalar identities, stated without sums so that each proof is purely arithmetic. -/

theorem endpoint_split (p a b s h : ℝ) :
    p * (a * (b * (s + h))) = p * (a * (b * s)) + p * (a * (b * h)) := by
  linarith

theorem count_split (A B z Q : ℝ) :
    A * (B * (z * Q)) + A * (B * Q) = A * (B * ((z + 1) * Q)) := by
  linarith

theorem miss_split (p a b u s : ℝ) :
    p * ((a - b * u) * (1 - s)) =
      p * a - p * (a * (1 * s)) - p * (b * (u * (1 * 1))) + p * (b * (u * s)) := by
  linarith

theorem miss_total (A B U q : ℝ) :
    A - A * (1 * q) - B * (U * (1 * 1)) + B * (U * q) = (A - B * U) * (1 - q) := by
  linarith

theorem mix_total_scalar (a b u v : ℝ) : a * (u + v) + (b - a) * u = a * v + b * u := by
  linarith

theorem mix_miss_scalar (a b r u v : ℝ) :
    a * v + b * (u - v) - b * (u - v) * r = a * v + b * (1 - r) * (u - v) := by
  linarith

theorem unit_middle {a b c : ℝ} (h : a * c = 1) : a * b * c = b := by
  rw [mul_right_comm, h, one_mul]

theorem cast_bound {a b : ℕ} {u : ℝ} (h : a ≤ b) (hb : (b : ℝ) = u) : (a : ℝ) ≤ u := by
  have h1 : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h
  exact h1.trans hb.le

theorem choose_at {n m a b v : ℕ} (hn : n = a) (hm : m = b) (h : Nat.choose a b = v) :
    Nat.choose n m = v := by
  rw [hn, hm]
  exact h

theorem ternary_row_scalars (r : ℝ) :
    1 / 504 * 126 + 1 / 112 * (1 - r * (1 / 3)) * (210 - 126) = 1 - r * (1 / 4) ∧
      1 / 504 * 70 + 1 / 112 * (1 - r * (1 / 3)) * (126 - 70) = 23 / 36 - r * (1 / 6) ∧
      1 / 504 * 35 + 1 / 112 * (1 - r * (1 / 3)) * (70 - 35) = 55 / 144 - r * (5 / 48) ∧
      1 / 504 * 15 + 1 / 112 * (1 - r * (1 / 3)) * (35 - 15) = 5 / 24 - r * (5 / 84) := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem ternary_weight_sum : (1 / 504 : ℝ) * 126 + 1 / 112 * 84 = 1 := by
  linarith

theorem ternary_rate_scalars :
    (0 : ℝ) < 1 / 504 ∧ (0 : ℝ) < 1 / 112 ∧ (1 / 3 : ℝ) < 2 / 5 ∧ (2 / 5 : ℝ) ≤ 4 / 5 ∧
      (1 - 1 / 3 : ℝ) * (1 / 10) ≤ 2 / 5 - 1 / 3 ∧
      ((2 / 5 : ℝ) - 1 / 3) / (4 / 5 - 1 / 3) = 1 / 7 ∧ (1 / 7 : ℝ) / (1 / 10) = 10 / 7 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · exact value_ratio (by linarith) (by linarith)
  · exact value_ratio (by linarith) (by linarith)

theorem hit_of_rejected {S A : Type} {ok : S → A → Bool} {s : S} {a : A}
    (h : ¬ ok s a = true) : hit ok s a = 0 := by
  unfold hit
  exact if_neg h

theorem hit_of_accepted {S A : Type} {ok : S → A → Bool} {s : S} {a : A}
    (h : ok s a = true) : hit ok s a = 1 := by
  unfold hit
  exact if_pos h

theorem insert_card_pos {P : Type} [DecidableEq P] (a : P) (H : Finset P) :
    0 < (insert a H).card :=
  Finset.card_pos.mpr ⟨a, Finset.mem_insert_self a H⟩

theorem fam_action_kind {n k M : ℕ} (a : FamAction n k M) :
    (∃ i : Fin n, a = (Sum.inl i : FamAction n k M)) ∨
      (∃ c : Fin k, a = (Sum.inr (Sum.inl c) : FamAction n k M)) ∨
        ∃ e : Fin M × Fin k, a = (Sum.inr (Sum.inr e) : FamAction n k M) := by
  rcases a with i | c | e
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨c, rfl⟩)
  · exact Or.inr (Or.inr ⟨e, rfl⟩)

/-- Success of a Z endpoint is independent of the sampled subset and of the label. -/
theorem fam_endpoint_label_mass {n m k M L : ℕ} (hk : 0 < k) (hL : L ≤ M)
    (tau f1 : Slice (n + 1) (m + 1) → ℝ) (f2 : Fin k → ℝ) (e : Fin M × Fin k) :
    ∑ s : FamState n m k M L, famPrior n m k M L tau s * (f1 s.1 * (f2 s.2.1 *
        hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M))) =
      (∑ T : Slice (n + 1) (m + 1), tau T * f1 T) * ((∑ c : Fin k, labelW k c * f2 c) *
        ((L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)))) := by
  have h1 : ∑ s : FamState n m k M L, famPrior n m k M L tau s * (f1 s.1 * (f2 s.2.1 *
        hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M))) =
      ∑ s : FamState n m k M L, famPrior n m k M L tau s * (f1 s.1 * (f2 s.2.1 *
        ((if e.1 ∈ s.2.2.1.1 then (1 : ℝ) else 0) *
          (if s.2.2.2 e.1 = e.2 then (1 : ℝ) else 0)))) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [fam_hit_endpoint]
  have h2 := fam_factor (n := n) (m := m) (k := k) (M := M) (L := L) tau f1 f2
    (fun O : Slice M L => if e.1 ∈ O.1 then (1 : ℝ) else 0)
    (fun g : Fin M → Fin k => if g e.1 = e.2 then (1 : ℝ) else 0)
  have h3 := slice_occupancy hL e.1
  have h4 := orient_marginal hk e.1 e.2
  refine h1.trans (h2.trans ?_)
  rw [h3, h4]

/-- Profile of a list that records sampled points H, labels C and z endpoints separately.
    When T avoids H and no listed label is accepted, only the endpoints can succeed. -/
theorem fam_label_profile {n m k M L : ℕ} (hk : 0 < k) (hL : L ≤ M) :
    ∀ (r : ℕ) (d : Fin r → FamAction n k M), ∃ (H : Finset (Fin (n + 1)))
      (C : Finset (Fin k)) (z : ℕ) (S : FamState n m k M L → ℝ),
      H.card + C.card + z ≤ r ∧ (¬ (0 : Fin (n + 1)) ∈ H) ∧ (∀ s, 0 ≤ S s) ∧
      (∀ (s : FamState n m k M L) (j : Fin r), (∀ i, i ∈ H → ¬ i ∈ s.1.1) →
        ((0 : Fin (n + 1)) ∈ s.1.1 → ¬ s.2.1 ∈ C) →
        hit (famOk n m k M L) s (d j) ≤ S s) ∧
      (∀ (tau f1 : Slice (n + 1) (m + 1) → ℝ) (f2 : Fin k → ℝ),
        ∑ s : FamState n m k M L, famPrior n m k M L tau s *
            (f1 s.1 * (f2 s.2.1 * S s)) =
          (∑ T : Slice (n + 1) (m + 1), tau T * f1 T) *
            ((∑ c : Fin k, labelW k c * f2 c) *
              ((z : ℝ) * ((L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)))))) ∧
      (H.card + C.card = 0 → ∀ j, IsEndpoint (d j)) := by
  intro r
  induction r with
  | zero =>
    intro d
    refine ⟨EmptyCollection.emptyCollection, EmptyCollection.emptyCollection, 0,
      (fun _ => 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro s
      exact le_refl _
    · intro s j
      exact Fin.elim0 j
    · intro tau f1 f2
      simp
    · intro h0 j
      exact Fin.elim0 j
  | succ r ih =>
    intro d
    obtain ⟨H, C, z, S, hcard, hzero, hS, hhit, hfac, hend⟩ := ih (fun j => d (Fin.succ j))
    rcases fam_action_kind (d 0) with h | h | h
    · obtain ⟨i, hd⟩ := h
      refine ⟨insert (Fin.succ i) H, C, z, S, ?_, ?_, hS, ?_, hfac, ?_⟩
      · have h1 := Finset.card_insert_le (Fin.succ i) H
        omega
      · intro h0
        rcases Finset.mem_insert.mp h0 with h1 | h1
        · exact Fin.succ_ne_zero i h1.symm
        · exact hzero h1
      · intro s j hav hlab
        refine Fin.cases ?_ (fun l => ?_) j
        · have h1 : hit (famOk n m k M L) s (d 0) = 0 := by
            apply hit_of_rejected
            intro h2
            rw [hd] at h2
            exact hav (Fin.succ i) (Finset.mem_insert_self _ _) ((fam_ok_sample s i).mp h2)
          exact h1.le.trans (hS s)
        · exact hhit s l (fun a ha => hav a (Finset.mem_insert_of_mem ha)) hlab
      · intro h0
        exfalso
        have h1 := insert_card_pos (Fin.succ i) H
        omega
    · obtain ⟨c, hd⟩ := h
      refine ⟨H, insert c C, z, S, ?_, hzero, hS, ?_, hfac, ?_⟩
      · have h1 := Finset.card_insert_le c C
        omega
      · intro s j hav hlab
        refine Fin.cases ?_ (fun l => ?_) j
        · have h1 : hit (famOk n m k M L) s (d 0) = 0 := by
            apply hit_of_rejected
            intro h2
            rw [hd] at h2
            have h3 := (fam_ok_label s c).mp h2
            exact hlab h3.1 (Finset.mem_insert.mpr (Or.inl h3.2))
          exact h1.le.trans (hS s)
        · exact hhit s l hav (fun h0 hc => hlab h0 (Finset.mem_insert_of_mem hc))
      · intro h0
        exfalso
        have h1 := insert_card_pos c C
        omega
    · obtain ⟨e, hd⟩ := h
      refine ⟨H, C, z + 1, (fun s => S s + hit (famOk n m k M L) s
        (Sum.inr (Sum.inr e) : FamAction n k M)), ?_, hzero, ?_, ?_, ?_, ?_⟩
      · omega
      · intro s
        exact add_nonneg (hS s) (hit_nonneg (famOk n m k M L) s _)
      · intro s j hav hlab
        have h0 : 0 ≤ hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M) :=
          hit_nonneg (famOk n m k M L) s _
        have h1 : 0 ≤ S s := hS s
        refine Fin.cases ?_ (fun l => ?_) j
        · have h2 : hit (famOk n m k M L) s (d 0) =
              hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M) := by
            rw [hd]
          have h3 : hit (famOk n m k M L) s (d 0) ≤ S s +
              hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M) := by
            linarith
          exact h3
        · have h2 : hit (famOk n m k M L) s (d (Fin.succ l)) ≤ S s := hhit s l hav hlab
          have h3 : hit (famOk n m k M L) s (d (Fin.succ l)) ≤ S s +
              hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M) := by
            linarith
          exact h3
      · intro tau f1 f2
        have h1 := hfac tau f1 f2
        have h2 := fam_endpoint_label_mass (m := m) (L := L) hk hL tau f1 f2 e
        have h3 : ∑ s : FamState n m k M L, famPrior n m k M L tau s * (f1 s.1 * (f2 s.2.1 *
              (S s + hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M)))) =
            (∑ s : FamState n m k M L, famPrior n m k M L tau s *
              (f1 s.1 * (f2 s.2.1 * S s))) +
            ∑ s : FamState n m k M L, famPrior n m k M L tau s * (f1 s.1 * (f2 s.2.1 *
              hit (famOk n m k M L) s (Sum.inr (Sum.inr e) : FamAction n k M))) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          exact endpoint_split _ _ _ _ _
        have h4 : ((z + 1 : ℕ) : ℝ) = (z : ℝ) + 1 := by
          simp
        refine h3.trans ?_
        rw [h1, h2, h4]
        exact count_split _ _ _ _
      · intro h0 j
        refine Fin.cases ?_ (fun l => ?_) j
        · exact ⟨e, hd⟩
        · exact hend h0 l

/-- Average of a miss indicator a - b u times 1 - S, by independence of the coordinates. -/
theorem fam_miss_average {n m k M L : ℕ} (hk : 0 < k) (hL : L ≤ M)
    (tau a b : Slice (n + 1) (m + 1) → ℝ) (u : Fin k → ℝ) (S : FamState n m k M L → ℝ)
    (q : ℝ)
    (hfac : ∀ (f1 : Slice (n + 1) (m + 1) → ℝ) (f2 : Fin k → ℝ),
      ∑ s : FamState n m k M L, famPrior n m k M L tau s * (f1 s.1 * (f2 s.2.1 * S s)) =
        (∑ T : Slice (n + 1) (m + 1), tau T * f1 T) *
          ((∑ c : Fin k, labelW k c * f2 c) * q)) :
    ∑ s : FamState n m k M L, famPrior n m k M L tau s *
        ((a s.1 - b s.1 * u s.2.1) * (1 - S s)) =
      ((∑ T : Slice (n + 1) (m + 1), tau T * a T) -
        (∑ T : Slice (n + 1) (m + 1), tau T * b T) * (∑ c : Fin k, labelW k c * u c)) *
          (1 - q) := by
  have e1 : ∑ s : FamState n m k M L, famPrior n m k M L tau s * a s.1 =
      ∑ T : Slice (n + 1) (m + 1), tau T * a T := fam_point_mass hk hL tau a
  have e2 : ∑ s : FamState n m k M L, famPrior n m k M L tau s *
        (b s.1 * (u s.2.1 * ((1 : ℝ) * (1 : ℝ)))) =
      (∑ T : Slice (n + 1) (m + 1), tau T * b T) * ((∑ c : Fin k, labelW k c * u c) *
        ((∑ O : Slice M L, sliceW M L O * (1 : ℝ)) *
          ∑ g : Fin M → Fin k, orientW M k g * (1 : ℝ))) :=
    fam_factor tau b u (fun O : Slice M L => (1 : ℝ)) (fun g : Fin M → Fin k => (1 : ℝ))
  have e3 : ∑ s : FamState n m k M L, famPrior n m k M L tau s *
        (a s.1 * ((1 : ℝ) * S s)) =
      (∑ T : Slice (n + 1) (m + 1), tau T * a T) *
        ((∑ c : Fin k, labelW k c * (1 : ℝ)) * q) := hfac a (fun c : Fin k => (1 : ℝ))
  have e4 := hfac b u
  rw [mass_one (slice_lottery hL), mass_one (orient_lottery (M := M) hk)] at e2
  rw [mass_one (label_lottery hk)] at e3
  have e5 : ∑ s : FamState n m k M L, famPrior n m k M L tau s *
        ((a s.1 - b s.1 * u s.2.1) * (1 - S s)) =
      (∑ s : FamState n m k M L, famPrior n m k M L tau s * a s.1) -
        (∑ s : FamState n m k M L, famPrior n m k M L tau s * (a s.1 * ((1 : ℝ) * S s))) -
        (∑ s : FamState n m k M L, famPrior n m k M L tau s *
          (b s.1 * (u s.2.1 * ((1 : ℝ) * (1 : ℝ))))) +
        ∑ s : FamState n m k M L, famPrior n m k M L tau s *
          (b s.1 * (u s.2.1 * S s)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    exact miss_split _ _ _ _ _
  refine e5.trans ?_
  rw [e1, e2, e3, e4]
  exact miss_total _ _ _ _

/- Two-weight priors on the sampled subset. -/

/-- Weight alpha on subsets without point 0 and beta on subsets containing it. -/
noncomputable def mixW (n m : ℕ) (alpha beta : ℝ) (T : Slice (n + 1) (m + 1)) : ℝ :=
  if (0 : Fin (n + 1)) ∈ T.1 then beta else alpha

theorem mix_in {n m : ℕ} (alpha beta : ℝ) {T : Slice (n + 1) (m + 1)}
    (h : (0 : Fin (n + 1)) ∈ T.1) : mixW n m alpha beta T = beta := by
  unfold mixW
  exact if_pos h

theorem mix_out {n m : ℕ} (alpha beta : ℝ) {T : Slice (n + 1) (m + 1)}
    (h : ¬ (0 : Fin (n + 1)) ∈ T.1) : mixW n m alpha beta T = alpha := by
  unfold mixW
  exact if_neg h

theorem mix_lottery {n m : ℕ} {alpha beta : ℝ} (ha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (h : alpha * ((Nat.choose n (m + 1) : ℕ) : ℝ) + beta * ((Nat.choose n m : ℕ) : ℝ) = 1) :
    IsLottery (mixW n m alpha beta) := by
  refine ⟨?_, ?_⟩
  · intro T
    rcases Classical.em ((0 : Fin (n + 1)) ∈ T.1) with h0 | h0
    · rw [mix_in alpha beta h0]
      exact hb
    · rw [mix_out alpha beta h0]
      exact ha
  · have h1 : ∀ T : Slice (n + 1) (m + 1), mixW n m alpha beta T =
        alpha * 1 + (beta - alpha) * (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) := by
      intro T
      rcases Classical.em ((0 : Fin (n + 1)) ∈ T.1) with h0 | h0
      · rw [mix_in alpha beta h0, if_pos h0]
        linarith
      · rw [mix_out alpha beta h0, if_neg h0]
        linarith
    have h2 : ∑ T : Slice (n + 1) (m + 1), mixW n m alpha beta T =
        alpha * (∑ T : Slice (n + 1) (m + 1), (1 : ℝ)) + (beta - alpha) *
          ∑ T : Slice (n + 1) (m + 1),
            (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun T hT => h1 T)
    rw [h2, slice_total (N := n + 1) (c := m + 1),
      slice_count_mem (n := n) (m := m) (0 : Fin (n + 1)), pascal_cast n m]
    refine Eq.trans ?_ h
    exact mix_total_scalar _ _ _ _

theorem avoid_insert {N c : ℕ} (x : Fin N) (H : Finset (Fin N)) (T : Slice N c) :
    avoid (insert x H) T = avoid H T * (1 - (if x ∈ T.1 then (1 : ℝ) else 0)) := by
  rcases Classical.em (x ∈ T.1) with hx | hx
  · have hno : ¬ ∀ i, i ∈ insert x H → ¬ i ∈ T.1 :=
      fun h => h x (Finset.mem_insert_self x H) hx
    have h1 : avoid (insert x H) T = 0 := by
      unfold avoid
      exact if_neg hno
    rw [h1, if_pos hx, sub_self, mul_zero]
  · rcases Classical.em (∀ i, i ∈ H → ¬ i ∈ T.1) with hH | hH
    · have hall : ∀ i, i ∈ insert x H → ¬ i ∈ T.1 := by
        intro i hi
        rcases Finset.mem_insert.mp hi with h2 | h2
        · rw [h2]
          exact hx
        · exact hH i h2
      have h1 : avoid (insert x H) T = 1 := by
        unfold avoid
        exact if_pos hall
      have h2 : avoid H T = 1 := by
        unfold avoid
        exact if_pos hH
      rw [h1, h2, if_neg hx, sub_zero, one_mul]
    · have hno : ¬ ∀ i, i ∈ insert x H → ¬ i ∈ T.1 :=
        fun h => hH (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have h1 : avoid (insert x H) T = 0 := by
        unfold avoid
        exact if_neg hno
      have h2 : avoid H T = 0 := by
        unfold avoid
        exact if_neg hH
      rw [h1, h2, if_neg hx, zero_mul]

theorem avoid_count {N c : ℕ} (H : Finset (Fin N)) :
    ∑ T : Slice N c, avoid H T = ((Nat.choose (N - H.card) c : ℕ) : ℝ) :=
  slice_miss_sum H

theorem mix_point {n m : ℕ} (alpha beta : ℝ) (H : Finset (Fin (n + 1)))
    (T : Slice (n + 1) (m + 1)) :
    mixW n m alpha beta T * avoid H T =
        alpha * avoid (insert (0 : Fin (n + 1)) H) T +
          beta * (avoid H T - avoid (insert (0 : Fin (n + 1)) H) T) ∧
      mixW n m alpha beta T *
          (avoid H T * (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0)) =
        beta * (avoid H T - avoid (insert (0 : Fin (n + 1)) H) T) := by
  rw [avoid_insert]
  rcases Classical.em ((0 : Fin (n + 1)) ∈ T.1) with h0 | h0
  · have hi : (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) = 1 := if_pos h0
    rw [mix_in alpha beta h0, hi]
    exact ⟨by linarith, by linarith⟩
  · have hi : (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) = 0 := if_neg h0
    rw [mix_out alpha beta h0, hi]
    exact ⟨by linarith, by linarith⟩

/-- Exact average miss weight of a set H of X points and a label set of mass rho under the
    two-weight prior. -/
theorem mix_average {n m : ℕ} (alpha beta rho : ℝ) (H : Finset (Fin (n + 1)))
    (hH : ¬ (0 : Fin (n + 1)) ∈ H) :
    (∑ T : Slice (n + 1) (m + 1), mixW n m alpha beta T * avoid H T) -
        (∑ T : Slice (n + 1) (m + 1), mixW n m alpha beta T *
          (avoid H T * (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0))) * rho =
      alpha * ((Nat.choose (n - H.card) (m + 1) : ℕ) : ℝ) +
        beta * (1 - rho) * (((Nat.choose (n + 1 - H.card) (m + 1) : ℕ) : ℝ) -
          ((Nat.choose (n - H.card) (m + 1) : ℕ) : ℝ)) := by
  have hc : (insert (0 : Fin (n + 1)) H).card = H.card + 1 := by
    simp [hH]
  have hN : n + 1 - (H.card + 1) = n - H.card := by omega
  have e1 := avoid_count (c := m + 1) H
  have e2 := avoid_count (c := m + 1) (insert (0 : Fin (n + 1)) H)
  rw [hc, hN] at e2
  have p1 : ∑ T : Slice (n + 1) (m + 1), mixW n m alpha beta T * avoid H T =
      alpha * (∑ T : Slice (n + 1) (m + 1), avoid (insert (0 : Fin (n + 1)) H) T) +
        beta * ((∑ T : Slice (n + 1) (m + 1), avoid H T) -
          ∑ T : Slice (n + 1) (m + 1), avoid (insert (0 : Fin (n + 1)) H) T) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun T hT => (mix_point alpha beta H T).1)
  have p2 : ∑ T : Slice (n + 1) (m + 1), mixW n m alpha beta T *
        (avoid H T * (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0)) =
      beta * ((∑ T : Slice (n + 1) (m + 1), avoid H T) -
          ∑ T : Slice (n + 1) (m + 1), avoid (insert (0 : Fin (n + 1)) H) T) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun T hT => (mix_point alpha beta H T).2)
  rw [p1, p2, e1, e2]
  exact mix_miss_scalar _ _ _ _ _

theorem label_set_mass (k : ℕ) (C : Finset (Fin k)) :
    ∑ c : Fin k, labelW k c * (if c ∈ C then (1 : ℝ) else 0) =
      (C.card : ℝ) * (1 / (k : ℝ)) := by
  have h1 : ∑ c : Fin k, (if c ∈ C then (1 : ℝ) else 0) = (C.card : ℝ) :=
    slice_sum (⟨C, rfl⟩ : Slice k C.card)
  have h2 : ∀ c : Fin k, labelW k c = 1 / (k : ℝ) := fun c => rfl
  have h3 : ∑ c : Fin k, labelW k c * (if c ∈ C then (1 : ℝ) else 0) =
      1 / (k : ℝ) * ∑ c : Fin k, (if c ∈ C then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c hc => by rw [h2 c])
  rw [h3, h1]
  exact mul_comm _ _

theorem prior_cover {I : Type} [Fintype I] {w : I → ℝ} (hw : IsLottery w) (f g : I → ℝ)
    {a : ℝ} (hf : ∀ i, f i ≤ 1 - g i) (hg : ∑ i, w i * g i = a) :
    ∑ i, w i * f i ≤ 1 - a := by
  obtain ⟨hw0, hw1⟩ := hw
  have h1 : ∑ i, w i * f i ≤ ∑ i, (w i - w i * g i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h2 := mul_le_mul_of_nonneg_left (hf i) (hw0 i)
    have h3 : w i * (1 - g i) = w i - w i * g i := by
      rw [mul_sub, mul_one]
    rw [h3] at h2
    exact h2
  rw [Finset.sum_sub_distrib, hw1, hg] at h1
  exact h1

/-- Pointwise bound on list coverage from a profile. -/
theorem listHit_le_miss {n m k M L : ℕ} (d : Fin k → FamAction n k M)
    (H : Finset (Fin (n + 1))) (C : Finset (Fin k)) (s : FamState n m k M L) {v : ℝ}
    (hv : 0 ≤ v)
    (hhit : ∀ j : Fin k, (∀ i, i ∈ H → ¬ i ∈ s.1.1) →
      ((0 : Fin (n + 1)) ∈ s.1.1 → ¬ s.2.1 ∈ C) → hit (famOk n m k M L) s (d j) ≤ v) :
    listHit (famOk n m k M L) d s ≤
      1 - (avoid H s.1 - avoid H s.1 *
        (if (0 : Fin (n + 1)) ∈ s.1.1 then (1 : ℝ) else 0) *
        (if s.2.1 ∈ C then (1 : ℝ) else 0)) * (1 - v) := by
  have hle : listHit (famOk n m k M L) d s ≤ 1 := by
    unfold listHit
    exact ind_le_one
  have hzc : ∀ w : ℝ, w = 0 → listHit (famOk n m k M L) d s ≤ 1 - w * (1 - v) := by
    intro w hw
    rw [hw, zero_mul, sub_zero]
    exact hle
  rcases avoid_cases H s.1 with h1 | h1
  · obtain ⟨hno, hone⟩ := h1
    rcases Classical.em ((0 : Fin (n + 1)) ∈ s.1.1 ∧ s.2.1 ∈ C) with hlab | hlab
    · refine hzc _ ?_
      rw [hone, if_pos hlab.1, if_pos hlab.2]
      linarith
    · have hlab2 : (0 : Fin (n + 1)) ∈ s.1.1 → ¬ s.2.1 ∈ C :=
        fun h0 hc => hlab ⟨h0, hc⟩
      have hw : avoid H s.1 - avoid H s.1 *
          (if (0 : Fin (n + 1)) ∈ s.1.1 then (1 : ℝ) else 0) *
          (if s.2.1 ∈ C then (1 : ℝ) else 0) = 1 := by
        rcases Classical.em ((0 : Fin (n + 1)) ∈ s.1.1) with h0 | h0
        · rw [hone, if_neg (hlab2 h0)]
          linarith
        · rw [hone, if_neg h0]
          linarith
      have hcov : listHit (famOk n m k M L) d s ≤ v := by
        rcases Classical.em (∃ j, famOk n m k M L s (d j) = true) with hex | hex
        · have h2 : listHit (famOk n m k M L) d s = 1 := by
            unfold listHit
            exact if_pos hex
          obtain ⟨j, hj⟩ := hex
          have h3 := hhit j hno hlab2
          have h4 : hit (famOk n m k M L) s (d j) = 1 := hit_of_accepted hj
          linarith
        · have h2 : listHit (famOk n m k M L) d s = 0 := by
            unfold listHit
            exact if_neg hex
          linarith
      rw [hw]
      linarith
  · refine hzc _ ?_
    rw [h1]
    linarith

/-- Average coverage of a k-action list under the two-weight prior. -/
noncomputable def mixCov (n m k M L : ℕ) (alpha beta : ℝ) (d : Fin k → FamAction n k M) : ℝ :=
  ∑ s : FamState n m k M L, famPrior n m k M L (mixW n m alpha beta) s *
    listHit (famOk n m k M L) d s

/-- Coverage of a list with h sampled points, r labels and z endpoints. -/
theorem fam_mixed_cover {n m k M L : ℕ} {alpha beta : ℝ} (hk : 0 < k) (hL : L ≤ M)
    (htau : IsLottery (mixW n m alpha beta)) (d : Fin k → FamAction n k M) :
    ∃ h r z : ℕ, h + r + z ≤ k ∧
      mixCov n m k M L alpha beta d ≤
        1 - (alpha * ((Nat.choose (n - h) (m + 1) : ℕ) : ℝ) +
          beta * (1 - (r : ℝ) * (1 / (k : ℝ))) *
            (((Nat.choose (n + 1 - h) (m + 1) : ℕ) : ℝ) -
              ((Nat.choose (n - h) (m + 1) : ℕ) : ℝ))) *
          (1 - (z : ℝ) * ((L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)))) ∧
      (h + r = 0 → ∀ j, IsEndpoint (d j)) := by
  obtain ⟨H, C, z, S, hcard, hzero, hS, hhit, hfac, hend⟩ :=
    fam_label_profile (m := m) (L := L) hk hL k d
  refine ⟨H.card, C.card, z, hcard, ?_, hend⟩
  have h2 := label_set_mass k C
  have h3 := mix_average (m := m) alpha beta ((C.card : ℝ) * (1 / (k : ℝ))) H hzero
  have h4 : ∑ s : FamState n m k M L, famPrior n m k M L (mixW n m alpha beta) s *
      ((avoid H s.1 - avoid H s.1 *
        (if (0 : Fin (n + 1)) ∈ s.1.1 then (1 : ℝ) else 0) *
        (if s.2.1 ∈ C then (1 : ℝ) else 0)) * (1 - S s)) =
      ((∑ T : Slice (n + 1) (m + 1), mixW n m alpha beta T * avoid H T) -
        (∑ T : Slice (n + 1) (m + 1), mixW n m alpha beta T *
          (avoid H T * (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0))) *
          (∑ c : Fin k, labelW k c * (if c ∈ C then (1 : ℝ) else 0))) *
        (1 - (z : ℝ) * ((L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)))) :=
    fam_miss_average hk hL (mixW n m alpha beta) (avoid H)
      (fun T : Slice (n + 1) (m + 1) =>
        avoid H T * (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0))
      (fun c : Fin k => if c ∈ C then (1 : ℝ) else 0) S
      ((z : ℝ) * ((L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ))))
      (hfac (mixW n m alpha beta))
  rw [h2, h3] at h4
  unfold mixCov
  exact prior_cover (famPrior_lottery htau hk hL)
    (fun s : FamState n m k M L => listHit (famOk n m k M L) d s)
    (fun s : FamState n m k M L => (avoid H s.1 - avoid H s.1 *
        (if (0 : Fin (n + 1)) ∈ s.1.1 then (1 : ℝ) else 0) *
        (if s.2.1 ∈ C then (1 : ℝ) else 0)) * (1 - S s))
    (fun s => listHit_le_miss d H C s (hS s) (fun j => hhit s j)) h4

/- Transfer of endpoint coverage between subset priors. -/

theorem listHit_congr {S A : Type} {k : ℕ} (ok : S → A → Bool) (d : Fin k → A) {s u : S}
    (h : ∀ j, ok s (d j) = ok u (d j)) : listHit ok d s = listHit ok d u := by
  rcases Classical.em (∃ j, ok s (d j) = true) with hs | hs
  · have hu : ∃ j, ok u (d j) = true := by
      obtain ⟨j, hj⟩ := hs
      exact ⟨j, (h j).symm.trans hj⟩
    have h1 : listHit ok d s = 1 := by
      unfold listHit
      exact if_pos hs
    have h2 : listHit ok d u = 1 := by
      unfold listHit
      exact if_pos hu
    exact h1.trans h2.symm
  · have hu : ¬ ∃ j, ok u (d j) = true := by
      intro h3
      obtain ⟨j, hj⟩ := h3
      exact hs ⟨j, (h j).trans hj⟩
    have h1 : listHit ok d s = 0 := by
      unfold listHit
      exact if_neg hs
    have h2 : listHit ok d u = 0 := by
      unfold listHit
      exact if_neg hu
    exact h1.trans h2.symm

/-- Coverage of a list of Z endpoints does not depend on the prior over sampled subsets. -/
theorem fam_cover_transfer {n m k M L : ℕ} (hmn : m ≤ n)
    {tau sigma : Slice (n + 1) (m + 1) → ℝ} (h1 : IsLottery tau) (h2 : IsLottery sigma)
    (d : Fin k → FamAction n k M) (hend : ∀ j, IsEndpoint (d j)) :
    ∑ s : FamState n m k M L, famPrior n m k M L tau s * listHit (famOk n m k M L) d s =
      ∑ s : FamState n m k M L,
        famPrior n m k M L sigma s * listHit (famOk n m k M L) d s := by
  have hc : m + 1 ≤ n + 1 := by omega
  obtain ⟨T0⟩ := slice_nonempty hc
  have hind : ∀ s : FamState n m k M L, listHit (famOk n m k M L) d s =
      listHit (famOk n m k M L) d (T0, s.2) := by
    intro s
    apply listHit_congr
    intro j
    obtain ⟨e, he⟩ := hend j
    have e1 := fam_ok_endpoint (n := n) (m := m) (k := k) (M := M) (L := L) s e
    have e2 := fam_ok_endpoint (n := n) (m := m) (k := k) (M := M) (L := L) (T0, s.2) e
    rw [he]
    exact Bool.eq_iff_iff.mpr (e1.trans e2.symm)
  have hsplit : ∀ rho : Slice (n + 1) (m + 1) → ℝ, IsLottery rho →
      ∑ s : FamState n m k M L, famPrior n m k M L rho s * listHit (famOk n m k M L) d s =
        ∑ q : Fin k × (Slice M L × (Fin M → Fin k)),
          labelW k q.1 * (sliceW M L q.2.1 * orientW M k q.2.2) *
            listHit (famOk n m k M L) d (T0, q) := by
    intro rho hrho
    obtain ⟨r0, r1⟩ := hrho
    have h3 := sum_split rho (fun q : Fin k × (Slice M L × (Fin M → Fin k)) =>
      labelW k q.1 * (sliceW M L q.2.1 * orientW M k q.2.2) *
        listHit (famOk n m k M L) d (T0, q))
    rw [r1, one_mul] at h3
    refine Eq.trans ?_ h3
    apply Finset.sum_congr rfl
    intro s hs
    have h4 : famPrior n m k M L rho s * listHit (famOk n m k M L) d s =
        rho s.1 * (labelW k s.2.1 * (sliceW M L s.2.2.1 * orientW M k s.2.2.2) *
          listHit (famOk n m k M L) d (T0, s.2)) := by
      rw [hind s]
      unfold famPrior
      exact mul_assoc _ _ _
    exact h4
  exact (hsplit tau h1).trans (hsplit sigma h2).symm

theorem fam_mix_pos {n m k M L : ℕ} {alpha beta : ℝ} (hk : 0 < k) (hL : L ≤ M)
    (ha : 0 < alpha) (hb : 0 < beta) (s : FamState n m k M L) :
    0 < famPrior n m k M L (mixW n m alpha beta) s := by
  have h1 : 0 < mixW n m alpha beta s.1 := by
    rcases Classical.em ((0 : Fin (n + 1)) ∈ s.1.1) with h0 | h0
    · rw [mix_in alpha beta h0]
      exact hb
    · rw [mix_out alpha beta h0]
      exact ha
  have h2 : 0 < orientW M k s.2.2.2 := by
    unfold orientW
    exact Finset.prod_pos (fun i hi => labelW_pos hk _)
  unfold famPrior
  exact mul_pos h1 (mul_pos (labelW_pos hk _) (mul_pos (sliceW_pos hL _) h2))

/-- Exact rates of a family member from a list cap under a two-weight prior. -/
theorem fam_mixed_rates {n m k M L : ℕ} {alpha beta x y t w : ℝ} (hk : 2 ≤ k) (hn : 0 < n)
    (hmn : m ≤ n) (hL2 : 2 ≤ L) (hL : L ≤ M) (ha : 0 < alpha) (hb : 0 < beta)
    (htau : IsLottery (mixW n m alpha beta)) (ex : x = 1 / (k : ℝ))
    (he : (n : ℝ) * (1 / (k : ℝ)) = (m : ℝ)) (hw : ((n : ℝ) + 1) * w = 1)
    (et : t = ((m : ℝ) + 1) * w) (ey : y = (L : ℝ) * (1 / (M : ℝ))) (hxt : x < t)
    (hty : t ≤ y) (hj : (1 - x) * w ≤ t - x) (hyk : 1 ≤ y * (2 - 1 / (k : ℝ)))
    (hcap : ∀ d : Fin k → FamAction n k M, mixCov n m k M L alpha beta d ≤ y ∧
      (mixCov n m k M L alpha beta d = y → ∀ j, IsEndpoint (d j))) :
    IsFreeValue (famOk n m k M L) x ∧ IsPaidValue k (famOk n m k M L) y ∧
      IsMinRate (JointRate k (famOk n m k M L) t) w ∧
      IsMinRate (RefitRate k (famOk n m k M L) y t) ((t - x) / (y - x)) ∧
      IsMinRate (SeparateRate k (famOk n m k M L) x y t) ((t - x) / (y - x)) ∧
      ∀ e : ℝ, w ≤ e → IsMinRate (RefitRate k (famOk n m k M L) (y - e) t) w := by
  have hk0 : 0 < k := by omega
  have hM0 : 0 < M := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
  have hw0 : 0 ≤ w := (pos_of_unit (add_pos hnR zero_lt_one) hw).le
  have hc : m + 1 ≤ n + 1 := by omega
  have hrB : IsLottery (famPrior n m k M L (typeB n m)) :=
    famPrior_lottery (typeB_lottery hmn) hk0 hL
  have hr : IsLottery (famPrior n m k M L (mixW n m alpha beta)) :=
    famPrior_lottery htau hk0 hL
  have hfull : ∀ s : FamState n m k M L, 0 < famPrior n m k M L (mixW n m alpha beta) s :=
    fun s => fam_mix_pos hk0 hL ha hb s
  have hfree : ∀ a : FamAction n k M, ∑ s : FamState n m k M L,
      famPrior n m k M L (typeB n m) s * hit (famOk n m k M L) s a ≤ x := by
    intro a
    rw [ex]
    exact fam_free_cap hk0 hn hmn hL he a
  have hlist : ∀ d : Fin k → FamAction n k M, ∑ s : FamState n m k M L,
      famPrior n m k M L (mixW n m alpha beta) s * listHit (famOk n m k M L) d s ≤ y :=
    fun d => (hcap d).1
  have hx : IsFreeValue (famOk n m k M L) x := by
    have hu : (n : ℝ) * (1 / (n : ℝ)) = 1 := unit_cancel hnR.ne'
    have hmw : (m : ℝ) * (1 / (n : ℝ)) = x := by
      rw [ex, ← he]
      exact unit_middle hu
    have hg := fam_free_guarantee (n := n) (m := m) (k := k) (M := M) (L := L)
      (w := 1 / (n : ℝ)) (pos_of_unit hnR hu).le hu
    rw [hmw] at hg
    exact free_value_of_prior (famOk n m k M L) (famPrior n m k M L (typeB n m)) hrB hfree hg
  have hy : IsPaidValue k (famOk n m k M L) y := by
    have hg := fam_paid_guarantee (n := n) (m := m) (k := k) (M := M) (L := L)
      (w := 1 / (M : ℝ)) (pos_of_unit hMR (unit_cancel hMR.ne')).le (unit_cancel hMR.ne')
    rw [← ey] at hg
    exact paid_value_of_list_cap (famOk n m k M L)
      (famPrior n m k M L (mixW n m alpha beta)) hr hlist hg
  have hjoint : JointRate k (famOk n m k M L) t w := by
    rw [et]
    exact fam_joint hk0 hw0 hw
  have hwit : ∀ d : Fin k → FamAction n k M, ∑ s : FamState n m k M L,
      famPrior n m k M L (mixW n m alpha beta) s * listHit (famOk n m k M L) d s = y →
        IsWitnessList (famOk n m k M L) (famPrior n m k M L (typeB n m)) y d := by
    intro d hd
    have hend : ∀ j, IsEndpoint (d j) := (hcap d).2 hd
    have h1 := (fam_cover_transfer (L := L) hmn (slice_lottery hc) htau d hend).trans
      (hd.trans ey)
    have hcov : famCov n m k M L d = (L : ℝ) * (1 / (M : ℝ)) := h1
    rw [ey]
    exact fam_witness_list hk0 hn hmn hL2 hL he d hend hcov
  obtain ⟨h1, h2, h3, h4, h5⟩ := exact_rates hk (famOk n m k M L) hx hy hxt hty hjoint hj
    (famPrior n m k M L (typeB n m)) hrB hfree
    (fun q0 hq0 hopt f hf d => witness_list_refit_cap hk0 (famOk n m k M L)
      (famPrior n m k M L (mixW n m alpha beta)) (famPrior n m k M L (typeB n m)) hr hfull
      hrB hlist hwit hyk q0 hq0 hopt f hf d)
  exact ⟨hx, hy, h2, h3, h4, h5⟩

/- Numerical part for n = 9, m = 3, k = 3, M = 5 and L = 4. -/

theorem small_choose_values : Nat.choose 10 4 = 210 ∧ Nat.choose 9 4 = 126 ∧
    Nat.choose 8 4 = 70 ∧ Nat.choose 7 4 = 35 ∧ Nat.choose 6 4 = 15 ∧
    Nat.choose 9 3 = 84 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Miss probability of h X actions and r Y actions under A/4 + 3B/4. -/
noncomputable def ternaryMiss (h r : ℕ) : ℝ :=
  1 / 504 * ((Nat.choose (9 - h) 4 : ℕ) : ℝ) +
    1 / 112 * (1 - (r : ℝ) * (1 / 3)) *
      (((Nat.choose (10 - h) 4 : ℕ) : ℝ) - ((Nat.choose (9 - h) 4 : ℕ) : ℝ))

theorem ternary_miss_eval {h r a b : ℕ} (h1 : Nat.choose (9 - h) 4 = a)
    (h2 : Nat.choose (10 - h) 4 = b) :
    ternaryMiss h r = 1 / 504 * (a : ℝ) +
      1 / 112 * (1 - (r : ℝ) * (1 / 3)) * ((b : ℝ) - (a : ℝ)) := by
  unfold ternaryMiss
  rw [h1, h2]

theorem ternary_miss_rows (r : ℕ) :
    ternaryMiss 0 r = 1 - (r : ℝ) * (1 / 4) ∧
      ternaryMiss 1 r = 23 / 36 - (r : ℝ) * (1 / 6) ∧
      ternaryMiss 2 r = 55 / 144 - (r : ℝ) * (5 / 48) ∧
      ternaryMiss 3 r = 5 / 24 - (r : ℝ) * (5 / 84) := by
  obtain ⟨c10, c9, c8, c7, c6, c3⟩ := small_choose_values
  have a0 : Nat.choose (9 - 0) 4 = 126 := c9
  have b0 : Nat.choose (10 - 0) 4 = 210 := c10
  have a1 : Nat.choose (9 - 1) 4 = 70 := c8
  have b1 : Nat.choose (10 - 1) 4 = 126 := c9
  have a2 : Nat.choose (9 - 2) 4 = 35 := c7
  have b2 : Nat.choose (10 - 2) 4 = 70 := c8
  have a3 : Nat.choose (9 - 3) 4 = 15 := c6
  have b3 : Nat.choose (10 - 3) 4 = 35 := c7
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ternary_miss_eval (h := 0) (r := r) a0 b0]
    simp only [Nat.cast_ofNat]
    exact (ternary_row_scalars (r : ℝ)).1
  · rw [ternary_miss_eval (h := 1) (r := r) a1 b1]
    simp only [Nat.cast_ofNat]
    exact (ternary_row_scalars (r : ℝ)).2.1
  · rw [ternary_miss_eval (h := 2) (r := r) a2 b2]
    simp only [Nat.cast_ofNat]
    exact (ternary_row_scalars (r : ℝ)).2.2.1
  · rw [ternary_miss_eval (h := 3) (r := r) a3 b3]
    simp only [Nat.cast_ofNat]
    exact (ternary_row_scalars (r : ℝ)).2.2.2

/-- The three range minima 23/36, 55/144 and 5/24 over one, two and three non-Z actions. -/
theorem ternary_miss_min (h r : ℕ) :
    (h + r = 1 → 23 / 36 ≤ ternaryMiss h r) ∧ (h + r = 2 → 55 / 144 ≤ ternaryMiss h r) ∧
      (h + r = 3 → 5 / 24 ≤ ternaryMiss h r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    have hc : (h = 0 ∧ r = 1) ∨ (h = 1 ∧ r = 0) := by omega
    rcases hc with hc | hc
    · obtain ⟨h1, h2⟩ := hc
      have hr : (r : ℝ) = 1 := (cast_value h2).trans (by simp)
      rw [h1, (ternary_miss_rows r).1]
      linarith
    · obtain ⟨h1, h2⟩ := hc
      have hr : (r : ℝ) = 0 := (cast_value h2).trans (by simp)
      rw [h1, (ternary_miss_rows r).2.1]
      linarith
  · intro hs
    have hc : (h = 0 ∧ r = 2) ∨ (h = 1 ∧ r = 1) ∨ (h = 2 ∧ r = 0) := by omega
    rcases hc with hc | hc | hc
    · obtain ⟨h1, h2⟩ := hc
      have hr : (r : ℝ) = 2 := (cast_value h2).trans (by simp)
      rw [h1, (ternary_miss_rows r).1]
      linarith
    · obtain ⟨h1, h2⟩ := hc
      have hr : (r : ℝ) = 1 := (cast_value h2).trans (by simp)
      rw [h1, (ternary_miss_rows r).2.1]
      linarith
    · obtain ⟨h1, h2⟩ := hc
      have hr : (r : ℝ) = 0 := (cast_value h2).trans (by simp)
      rw [h1, (ternary_miss_rows r).2.2.1]
      linarith
  · intro hs
    have hc : (h = 0 ∧ r = 3) ∨ (h = 1 ∧ r = 2) ∨ (h = 2 ∧ r = 1) ∨ (h = 3 ∧ r = 0) := by
      omega
    rcases hc with hc | hc | hc | hc
    · obtain ⟨h1, h2⟩ := hc
      have hr : (r : ℝ) = 3 := (cast_value h2).trans (by simp)
      rw [h1, (ternary_miss_rows r).1]
      linarith
    · obtain ⟨h1, h2⟩ := hc
      have hr : (r : ℝ) = 2 := (cast_value h2).trans (by simp)
      rw [h1, (ternary_miss_rows r).2.1]
      linarith
    · obtain ⟨h1, h2⟩ := hc
      have hr : (r : ℝ) = 1 := (cast_value h2).trans (by simp)
      rw [h1, (ternary_miss_rows r).2.2.1]
      linarith
    · obtain ⟨h1, h2⟩ := hc
      have hr : (r : ℝ) = 0 := (cast_value h2).trans (by simp)
      rw [h1, (ternary_miss_rows r).2.2.2]
      linarith

theorem list_margin {A G g z u : ℝ} (hA : A ≤ 1 - G * (1 - z * (4 / 15))) (hz : z ≤ u)
    (hG : g ≤ G) (hg : 0 ≤ g) (hu : 0 ≤ 1 - u * (4 / 15))
    (hm : 1 / 5 < g * (1 - u * (4 / 15))) : A < 4 / 5 := by
  have h1 : 1 - u * (4 / 15) ≤ 1 - z * (4 / 15) := by linarith
  have h2 : g * (1 - u * (4 / 15)) ≤ g * (1 - z * (4 / 15)) :=
    mul_le_mul_of_nonneg_left h1 hg
  have h3 : g * (1 - z * (4 / 15)) ≤ G * (1 - z * (4 / 15)) :=
    mul_le_mul_of_nonneg_right hG (hu.trans h1)
  linarith

/-- Every profile of at most three actions has coverage at most 4/5, with equality only when
    all listed actions are Z endpoints. -/
theorem ternary_profile_cap {h r z : ℕ} {A : ℝ} (hsum : h + r + z ≤ 3)
    (hA : A ≤ 1 - ternaryMiss h r * (1 - (z : ℝ) * (4 / 15))) :
    A ≤ 4 / 5 ∧ (A = 4 / 5 → h + r = 0) := by
  obtain ⟨m1, m2, m3⟩ := ternary_miss_min h r
  have hc : h + r = 0 ∨ h + r = 1 ∨ h + r = 2 ∨ h + r = 3 := by omega
  rcases hc with hc | hc | hc | hc
  · have h1 : h = 0 := by omega
    have h2 : r = 0 := by omega
    have h3 : ternaryMiss h r = 1 := by
      have hr : (r : ℝ) = 0 := (cast_value h2).trans (by simp)
      rw [h1, (ternary_miss_rows r).1]
      linarith
    have h4 : (z : ℝ) ≤ 3 := by
      have h5 : z ≤ 3 := by omega
      exact cast_bound h5 (by simp)
    rw [h3] at hA
    exact ⟨by linarith, fun h6 => hc⟩
  · have h4 : (z : ℝ) ≤ 2 := by
      have h5 : z ≤ 2 := by omega
      exact cast_bound h5 (by simp)
    have h5 : A < 4 / 5 :=
      list_margin hA h4 (m1 hc) (by linarith) (by linarith) (by linarith)
    exact ⟨h5.le, fun h6 => absurd h6 h5.ne⟩
  · have h4 : (z : ℝ) ≤ 1 := by
      have h5 : z ≤ 1 := by omega
      exact cast_bound h5 (by simp)
    have h5 : A < 4 / 5 :=
      list_margin hA h4 (m2 hc) (by linarith) (by linarith) (by linarith)
    exact ⟨h5.le, fun h6 => absurd h6 h5.ne⟩
  · have h4 : (z : ℝ) ≤ 0 := by
      have h5 : z ≤ 0 := by omega
      exact cast_bound h5 (by simp)
    have h5 : A < 4 / 5 :=
      list_margin hA h4 (m3 hc) (by linarith) (by linarith) (by linarith)
    exact ⟨h5.le, fun h6 => absurd h6 h5.ne⟩

theorem ternary_mix_total {n m : ℕ} (hn : n = 9) (hm : m = 3) :
    1 / 504 * ((Nat.choose n (m + 1) : ℕ) : ℝ) + 1 / 112 * ((Nat.choose n m : ℕ) : ℝ) = 1 := by
  have hm4 : m + 1 = 4 := by omega
  have c1 : Nat.choose n (m + 1) = 126 := choose_at hn hm4 small_choose_values.2.1
  have c2 : Nat.choose n m = 84 := choose_at hn hm small_choose_values.2.2.2.2.2
  have d1 : ((Nat.choose n (m + 1) : ℕ) : ℝ) = 126 := (cast_value c1).trans (by simp)
  have d2 : ((Nat.choose n m : ℕ) : ℝ) = 84 := (cast_value c2).trans (by simp)
  rw [d1, d2]
  exact ternary_weight_sum

theorem ternary_small_scalars {n m k M L : ℕ} (hn : n = 9) (hm : m = 3) (hk : k = 3)
    (hM : M = 5) (hL : L = 4) :
    (1 / 3 : ℝ) = 1 / (k : ℝ) ∧ (n : ℝ) * (1 / (k : ℝ)) = (m : ℝ) ∧
      ((n : ℝ) + 1) * (1 / 10) = 1 ∧ (2 / 5 : ℝ) = ((m : ℝ) + 1) * (1 / 10) ∧
      (4 / 5 : ℝ) = (L : ℝ) * (1 / (M : ℝ)) ∧
      (L : ℝ) * (1 / (M : ℝ)) * (1 / (k : ℝ)) = 4 / 15 ∧
      (1 : ℝ) ≤ 4 / 5 * (2 - 1 / (k : ℝ)) := by
  have hnR : (n : ℝ) = 9 := (cast_value hn).trans (by simp)
  have hmR : (m : ℝ) = 3 := (cast_value hm).trans (by simp)
  have hkR : (k : ℝ) = 3 := (cast_value hk).trans (by simp)
  have hMR : (M : ℝ) = 5 := (cast_value hM).trans (by simp)
  have hLR : (L : ℝ) = 4 := (cast_value hL).trans (by simp)
  rw [hnR, hmR, hkR, hMR, hLR]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

/-- List cap 4/5 for the small ternary instance under A/4 + 3B/4. -/
theorem ternary_small_cap {n m k M L : ℕ} (hn : n = 9) (hm : m = 3) (hk : k = 3)
    (hM : M = 5) (hL : L = 4) (d : Fin k → FamAction n k M) :
    mixCov n m k M L (1 / 504) (1 / 112) d ≤ 4 / 5 ∧
      (mixCov n m k M L (1 / 504) (1 / 112) d = 4 / 5 → ∀ j, IsEndpoint (d j)) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := ternary_small_scalars hn hm hk hM hL
  have htau : IsLottery (mixW n m (1 / 504) (1 / 112)) :=
    mix_lottery ternary_rate_scalars.1.le ternary_rate_scalars.2.1.le
      (ternary_mix_total hn hm)
  have hk0 : 0 < k := by omega
  have hLM : L ≤ M := by omega
  obtain ⟨h, r, z, hsum, hbound, hend⟩ := fam_mixed_cover hk0 hLM htau d
  have e1 : n - h = 9 - h := by omega
  have e2 : n + 1 - h = 10 - h := by omega
  have e3 : m + 1 = 4 := by omega
  have hG : 1 / 504 * ((Nat.choose (n - h) (m + 1) : ℕ) : ℝ) +
      1 / 112 * (1 - (r : ℝ) * (1 / (k : ℝ))) *
        (((Nat.choose (n + 1 - h) (m + 1) : ℕ) : ℝ) -
          ((Nat.choose (n - h) (m + 1) : ℕ) : ℝ)) = ternaryMiss h r := by
    unfold ternaryMiss
    rw [e1, e2, e3, ← s1]
  rw [hG, s6] at hbound
  have hs3 : h + r + z ≤ 3 := by omega
  obtain ⟨c1, c2⟩ := ternary_profile_cap hs3 hbound
  exact ⟨c1, fun hc => hend (c2 hc)⟩

/-- Exact rates of the small ternary instance, with symbolic sizes. -/
theorem ternary_small_rates {n m k M L : ℕ} (hn : n = 9) (hm : m = 3) (hk : k = 3)
    (hM : M = 5) (hL : L = 4) :
    IsFreeValue (famOk n m k M L) (1 / 3) ∧ IsPaidValue k (famOk n m k M L) (4 / 5) ∧
      IsMinRate (JointRate k (famOk n m k M L) (2 / 5)) (1 / 10) ∧
      IsMinRate (RefitRate k (famOk n m k M L) (4 / 5) (2 / 5)) (1 / 7) ∧
      IsMinRate (SeparateRate k (famOk n m k M L) (1 / 3) (4 / 5) (2 / 5)) (1 / 7) ∧
      IsMinRate (RefitRate k (famOk n m k M L) (4 / 5 - 1 / 10) (2 / 5)) (1 / 10) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := ternary_small_scalars hn hm hk hM hL
  have htau : IsLottery (mixW n m (1 / 504) (1 / 112)) :=
    mix_lottery ternary_rate_scalars.1.le ternary_rate_scalars.2.1.le
      (ternary_mix_total hn hm)
  obtain ⟨t1, t2, t3, t4, t5, t6, _⟩ := ternary_rate_scalars
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fam_mixed_rates (n := n) (m := m) (k := k) (M := M)
    (L := L) (alpha := 1 / 504) (beta := 1 / 112) (x := 1 / 3) (y := 4 / 5) (t := 2 / 5)
    (w := 1 / 10) (by omega) (by omega) (by omega) (by omega) (by omega) t1 t2 htau
    s1 s2 s3 s4 s5 t3 t4 t5 s7 (fun d => ternary_small_cap hn hm hk hM hL d)
  have hq : ((2 / 5 : ℝ) - 1 / 3) / (4 / 5 - 1 / 3) = 1 / 7 := t6
  rw [hq] at h4 h5
  exact ⟨h1, h2, h3, h4, h5, h6 (1 / 10) (le_refl _)⟩

/-- The infima qJ, qR and qS of the small ternary instance and the exact ratio 10/7. -/
theorem ternary_small_infima {n m k M L : ℕ} (hn : n = 9) (hm : m = 3) (hk : k = 3)
    (hM : M = 5) (hL : L = 4) :
    qJ k (famOk n m k M L) (2 / 5) = 1 / 10 ∧
      qR k (famOk n m k M L) (4 / 5) (2 / 5) = 1 / 7 ∧
      qS k (famOk n m k M L) (1 / 3) (4 / 5) (2 / 5) = 1 / 7 ∧
      qR k (famOk n m k M L) (4 / 5) (2 / 5) / qJ k (famOk n m k M L) (2 / 5) = 10 / 7 ∧
      qS k (famOk n m k M L) (1 / 3) (4 / 5) (2 / 5) / qJ k (famOk n m k M L) (2 / 5) =
        10 / 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ternary_small_rates hn hm hk hM hL
  have e1 : qJ k (famOk n m k M L) (2 / 5) = 1 / 10 := by
    unfold qJ
    exact min_rate_sInf h3
  have e2 : qR k (famOk n m k M L) (4 / 5) (2 / 5) = 1 / 7 := by
    unfold qR
    exact min_rate_sInf h4
  have e3 : qS k (famOk n m k M L) (1 / 3) (4 / 5) (2 / 5) = 1 / 7 := by
    unfold qS
    exact min_rate_sInf h5
  refine ⟨e1, e2, e3, ?_, ?_⟩
  · rw [e1, e2]
    exact ternary_rate_scalars.2.2.2.2.2.2
  · rw [e1, e3]
    exact ternary_rate_scalars.2.2.2.2.2.2

theorem ternary_small_ratio {n m k M L : ℕ} (hn : n = 9) (hm : m = 3) (hk : k = 3)
    (hM : M = 5) (hL : L = 4) : IsRefitRatio k (10 / 7) ∧ IsSeparateRatio k (10 / 7) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ternary_small_rates hn hm hk hM hL
  obtain ⟨e1, e2, e3, e4, e5⟩ := ternary_small_infima hn hm hk hM hL
  have hxt : (1 / 3 : ℝ) < 2 / 5 := ternary_rate_scalars.2.2.1
  have hty : (2 / 5 : ℝ) ≤ 4 / 5 := ternary_rate_scalars.2.2.2.1
  have h7 := refit_ratio_mem (famOk n m k M L) h1 h2 hxt hty
  have h8 := separate_ratio_mem (famOk n m k M L) h1 h2 hxt hty
  rw [e4] at h7
  rw [e5] at h8
  exact ⟨h7, h8⟩

/-- The k = 3 witness of the informal derivation. There are 9 X actions, 3 Y actions and 5
    designated Z blocks, 4 of them occupied. Free value 1/3, full-purchase value 4/5 and
    target 2/5. The joint minimum is 1/10, the refitted and separate minima are 1/7, and
    slack 1/10 in full-purchase optimality restores the joint minimum. -/
theorem ternary_small_witness :
    (IsFreeValue (famOk 9 3 3 5 4) (1 / 3) ∧ IsPaidValue 3 (famOk 9 3 3 5 4) (4 / 5) ∧
      IsMinRate (JointRate 3 (famOk 9 3 3 5 4) (2 / 5)) (1 / 10) ∧
      IsMinRate (RefitRate 3 (famOk 9 3 3 5 4) (4 / 5) (2 / 5)) (1 / 7) ∧
      IsMinRate (SeparateRate 3 (famOk 9 3 3 5 4) (1 / 3) (4 / 5) (2 / 5)) (1 / 7) ∧
      IsMinRate (RefitRate 3 (famOk 9 3 3 5 4) (4 / 5 - 1 / 10) (2 / 5)) (1 / 10)) ∧
    (qJ 3 (famOk 9 3 3 5 4) (2 / 5) = 1 / 10 ∧
      qR 3 (famOk 9 3 3 5 4) (4 / 5) (2 / 5) = 1 / 7 ∧
      qS 3 (famOk 9 3 3 5 4) (1 / 3) (4 / 5) (2 / 5) = 1 / 7 ∧
      qR 3 (famOk 9 3 3 5 4) (4 / 5) (2 / 5) / qJ 3 (famOk 9 3 3 5 4) (2 / 5) = 10 / 7 ∧
      qS 3 (famOk 9 3 3 5 4) (1 / 3) (4 / 5) (2 / 5) / qJ 3 (famOk 9 3 3 5 4) (2 / 5) =
        10 / 7) :=
  ⟨ternary_small_rates (n := 9) (m := 3) (k := 3) (M := 5) (L := 4) rfl rfl rfl rfl rfl,
    ternary_small_infima (n := 9) (m := 3) (k := 3) (M := 5) (L := 4) rfl rfl rfl rfl rfl⟩

/-- Final statement with the exact small witness. Unrestricted decoder refitting keeps the
    full supremum for every k at least 2, no finite instance attains it, and 10/7 is the
    exact refitting and separate ratio of a finite ternary instance. -/
theorem k_answer_refit_frontier_certificate :
    (∀ k : ℕ, 2 ≤ k →
      IsUnattainedSup (IsRefitRatio k) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) ∧
        IsUnattainedSup (IsSeparateRatio k) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) ∧
      IsRefitRatio 3 (10 / 7) ∧ IsSeparateRatio 3 (10 / 7) :=
  ⟨k_answer_refit_frontier.1,
    ternary_small_ratio (n := 9) (m := 3) (k := 3) (M := 5) (L := 4) rfl rfl rfl rfl rfl⟩

end KAnswerRefit

namespace KAnswerRefit

/- Removal of redundant state coordinates. If two finite instances have the same family of
   acceptable sets, witnessed by maps in both directions, then their feasible purchase rates
   agree. Coincident questions are merged by adding their masses, which preserves the
   question-wise domination used by RefitRate. -/

/-- Pull a paid plan back along a map of states. The decoder is unchanged. -/
noncomputable def planPull {S Q A : Type} {k : ℕ} (h : Q → S) (c : Paid S A k) : Paid Q A k :=
  (fun s => c.1 (h s), c.2)

theorem hit_pull {S Q A : Type} (ok : S → A → Bool) (okQ : Q → A → Bool) (h : Q → S)
    (hok : ∀ s a, okQ s a = ok (h s) a) (s : Q) (a : A) :
    hit okQ s a = hit ok (h s) a := by
  unfold hit
  rw [hok s a]

theorem free_success_pull {S Q A : Type} [Fintype A] (ok : S → A → Bool)
    (okQ : Q → A → Bool) (h : Q → S) (hok : ∀ s a, okQ s a = ok (h s) a) (u : A → ℝ)
    (s : Q) : freeSuccess okQ u s = freeSuccess ok u (h s) := by
  unfold freeSuccess
  exact Finset.sum_congr rfl (fun a _ => by rw [hit_pull ok okQ h hok s a])

theorem paid_hit_pull {S Q A : Type} {k : ℕ} (ok : S → A → Bool) (okQ : Q → A → Bool)
    (h : Q → S) (hok : ∀ s a, okQ s a = ok (h s) a) (s : Q) (c : Paid S A k) :
    paidHit okQ s (planPull h c) = paidHit ok (h s) c :=
  hit_pull ok okQ h hok s (c.2 (c.1 (h s)))

theorem paid_success_pull {S Q A : Type} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] [Fintype A] [DecidableEq A] {k : ℕ} (ok : S → A → Bool)
    (okQ : Q → A → Bool) (h : Q → S) (hok : ∀ s a, okQ s a = ok (h s) a)
    (v : Paid S A k → ℝ) (s : Q) :
    paidSuccess okQ (push v (planPull h)) s = paidSuccess ok v (h s) := by
  unfold paidSuccess
  refine (push_sum v (planPull h) (paidHit okQ s)).trans ?_
  exact Finset.sum_congr rfl (fun c _ => by rw [paid_hit_pull ok okQ h hok s c])

/-- Averages of a function of the question depend only on the question masses. -/
theorem question_mass_test {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (v : Paid S A k → ℝ) (F : (S → Fin k) → ℝ) :
    ∑ c : Paid S A k, v c * F c.1 = ∑ f : S → Fin k, questionMass v f * F f := by
  have e : ∀ f : S → Fin k,
      ∑ d : Fin k → A, v (f, d) * F f = questionMass v f * F f := by
    intro f
    unfold questionMass
    rw [Finset.sum_mul]
  have g : ∑ c : Paid S A k, v c * F c.1 =
      ∑ f : S → Fin k, ∑ d : Fin k → A, v (f, d) * F f := by
    simp only [Fintype.sum_prod_type]
  exact g.trans (Finset.sum_congr rfl (fun f _ => e f))

theorem question_mass_sum {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (m : Paid S A k → ℝ) (f : S → Fin k) :
    ∑ c : Paid S A k, m c * (if c.1 = f then (1 : ℝ) else 0) = questionMass m f := by
  have z : ∀ g : S → Fin k, g ≠ f →
      questionMass m g * (if g = f then (1 : ℝ) else 0) = 0 := by
    intro g hg
    rw [if_neg hg, mul_zero]
  have w : questionMass m f * (if f = f then (1 : ℝ) else 0) = questionMass m f := by
    rw [if_pos (Eq.refl f), mul_one]
  have q : ∑ g : S → Fin k, questionMass m g * (if g = f then (1 : ℝ) else 0) =
      questionMass m f * (if f = f then (1 : ℝ) else 0) :=
    Finset.sum_eq_single f (fun g _ hg => z g hg)
      (fun hf => absurd (Finset.mem_univ f) hf)
  exact (question_mass_test m (fun g : S → Fin k => if g = f then (1 : ℝ) else 0)).trans
    (q.trans w)

/-- The mass of a pulled-back question adds the masses of all questions that restrict to it. -/
theorem question_mass_pull {S Q A : Type} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] [Fintype A] [DecidableEq A] {k : ℕ} (h : Q → S) (v : Paid S A k → ℝ)
    (f : Q → Fin k) :
    questionMass (push v (planPull h)) f = ∑ g : S → Fin k,
      questionMass v g * (if (fun s : Q => g (h s)) = f then (1 : ℝ) else 0) := by
  have e1 := question_mass_sum (push v (planPull h)) f
  have e2 := push_sum v (planPull h)
    (fun c : Paid Q A k => if c.1 = f then (1 : ℝ) else 0)
  have e3 := question_mass_test v
    (fun g : S → Fin k => if (fun s : Q => g (h s)) = f then (1 : ℝ) else 0)
  exact e1.symm.trans (e2.trans e3)

theorem question_mass_mono {S Q A : Type} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] [Fintype A] [DecidableEq A] {k : ℕ} (h : Q → S)
    {v m : Paid S A k → ℝ} (hvm : ∀ f : S → Fin k, questionMass v f ≤ questionMass m f)
    (f : Q → Fin k) :
    questionMass (push v (planPull h)) f ≤ questionMass (push m (planPull h)) f := by
  rw [question_mass_pull h v f, question_mass_pull h m f]
  exact Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_right (hvm g) ind_nonneg)

theorem policy_pull {S Q A : Type} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] [Fintype A] [DecidableEq A] {k : ℕ} (ok : S → A → Bool)
    (okQ : Q → A → Bool) (h : Q → S) (hok : ∀ s a, okQ s a = ok (h s) a) {t q : ℝ}
    {u : A → ℝ} {v : Paid S A k → ℝ} (hp : IsPolicy ok t q u v) :
    IsPolicy okQ t q u (push v (planPull h)) := by
  have e : ∑ c : Paid Q A k, push v (planPull h) c = ∑ c : Paid S A k, v c :=
    push_total v (planPull h)
  have h3 : (∑ a, u a) + (∑ c : Paid Q A k, push v (planPull h) c) = 1 := by
    rw [e]
    exact hp.total
  have h4 : ∑ c : Paid Q A k, push v (planPull h) c = q := by
    rw [e]
    exact hp.rate
  have h5 : ∀ s : Q,
      t ≤ freeSuccess okQ u s + paidSuccess okQ (push v (planPull h)) s := by
    intro s
    rw [free_success_pull ok okQ h hok u s, paid_success_pull ok okQ h hok v s]
    exact hp.guarantee (h s)
  exact ⟨hp.free_nonneg, push_nonneg v (planPull h) hp.paid_nonneg, h3, h4, h5⟩

theorem joint_rate_pull {S Q A : Type} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] [Fintype A] [DecidableEq A] {k : ℕ} (ok : S → A → Bool)
    (okQ : Q → A → Bool) (h : Q → S) (hok : ∀ s a, okQ s a = ok (h s) a) {t q : ℝ}
    (hq : JointRate k ok t q) : JointRate k okQ t q := by
  obtain ⟨u, v, hp⟩ := hq
  exact ⟨u, push v (planPull h), policy_pull ok okQ h hok hp⟩

theorem refit_rate_pull {S Q A : Type} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] [Fintype A] [DecidableEq A] {k : ℕ} (ok : S → A → Bool)
    (okQ : Q → A → Bool) (h : Q → S) (hok : ∀ s a, okQ s a = ok (h s) a) {y t q : ℝ}
    (hq : RefitRate k ok y t q) : RefitRate k okQ y t q := by
  obtain ⟨m, u, v, hm, hy, hd, hp⟩ := hq
  have h1 : ∀ s : Q, y ≤ paidSuccess okQ (push m (planPull h)) s := by
    intro s
    rw [paid_success_pull ok okQ h hok m s]
    exact hy (h s)
  exact ⟨push m (planPull h), u, push v (planPull h), push_lottery m (planPull h) hm, h1,
    question_mass_mono h hd, policy_pull ok okQ h hok hp⟩

theorem separate_rate_pull {S Q A : Type} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] [Fintype A] [DecidableEq A] {k : ℕ} (ok : S → A → Bool)
    (okQ : Q → A → Bool) (h : Q → S) (hok : ∀ s a, okQ s a = ok (h s) a) {x y t q : ℝ}
    (hq : SeparateRate k ok x y t q) : SeparateRate k okQ x y t q := by
  obtain ⟨p, m, hq0, hq1, hp, hm, hx, hy, ht⟩ := hq
  have h1 : ∀ s : Q, x ≤ freeSuccess okQ p s := by
    intro s
    rw [free_success_pull ok okQ h hok p s]
    exact hx (h s)
  have h2 : ∀ s : Q, y ≤ paidSuccess okQ (push m (planPull h)) s := by
    intro s
    rw [paid_success_pull ok okQ h hok m s]
    exact hy (h s)
  have h3 : ∀ s : Q, t ≤ (1 - q) * freeSuccess okQ p s +
      q * paidSuccess okQ (push m (planPull h)) s := by
    intro s
    rw [free_success_pull ok okQ h hok p s, paid_success_pull ok okQ h hok m s]
    exact ht (h s)
  exact ⟨p, push m (planPull h), hq0, hq1, hp, push_lottery m (planPull h) hm, h1, h2, h3⟩

theorem free_value_pull {S Q A : Type} [Fintype A] (ok : S → A → Bool)
    (okQ : Q → A → Bool) (h : Q → S) (g : S → Q) (hok : ∀ s a, okQ s a = ok (h s) a)
    (hg : ∀ s a, ok s a = okQ (g s) a) {x : ℝ} (hx : IsFreeValue ok x) :
    IsFreeValue okQ x := by
  obtain ⟨⟨p, hp, hpx⟩, hcap⟩ := hx
  have h1 : ∀ s : Q, x ≤ freeSuccess okQ p s := by
    intro s
    rw [free_success_pull ok okQ h hok p s]
    exact hpx (h s)
  have h2 : ∀ w : A → ℝ, IsLottery w → ∃ s : Q, freeSuccess okQ w s ≤ x := by
    intro w hw
    obtain ⟨s, hs⟩ := hcap w hw
    rw [free_success_pull okQ ok g hg w s] at hs
    exact ⟨g s, hs⟩
  exact ⟨⟨p, hp, h1⟩, h2⟩

theorem paid_value_pull {S Q A : Type} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] [Fintype A] [DecidableEq A] {k : ℕ} (ok : S → A → Bool)
    (okQ : Q → A → Bool) (h : Q → S) (g : S → Q) (hok : ∀ s a, okQ s a = ok (h s) a)
    (hg : ∀ s a, ok s a = okQ (g s) a) {y : ℝ} (hy : IsPaidValue k ok y) :
    IsPaidValue k okQ y := by
  obtain ⟨⟨m, hm, hmy⟩, hcap⟩ := hy
  have h1 : ∀ s : Q, y ≤ paidSuccess okQ (push m (planPull h)) s := by
    intro s
    rw [paid_success_pull ok okQ h hok m s]
    exact hmy (h s)
  have h2 : ∀ w : Paid Q A k → ℝ, IsLottery w → ∃ s : Q, paidSuccess okQ w s ≤ y := by
    intro w hw
    obtain ⟨s, hs⟩ := hcap (push w (planPull g)) (push_lottery w (planPull g) hw)
    rw [paid_success_pull okQ ok g hg w s] at hs
    exact ⟨g s, hs⟩
  exact ⟨⟨push m (planPull h), push_lottery m (planPull h) hm, h1⟩, h2⟩

/-- Two instances with the same acceptable sets have the same optimal values and the same
    joint, refitted and separate feasible-rate sets. -/
theorem reduction_rates {S Q A : Type} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] [Fintype A] [DecidableEq A] (k : ℕ) (ok : S → A → Bool)
    (okQ : Q → A → Bool) (h : Q → S) (g : S → Q) (hok : ∀ s a, okQ s a = ok (h s) a)
    (hg : ∀ s a, ok s a = okQ (g s) a) (x y t : ℝ) :
    (IsFreeValue ok x → IsFreeValue okQ x) ∧ (IsPaidValue k ok y → IsPaidValue k okQ y) ∧
      (∀ q : ℝ, Iff (JointRate k ok t q) (JointRate k okQ t q)) ∧
      (∀ q : ℝ, Iff (RefitRate k ok y t q) (RefitRate k okQ y t q)) ∧
      (∀ q : ℝ, Iff (SeparateRate k ok x y t q) (SeparateRate k okQ x y t q)) := by
  have h1 : IsFreeValue ok x → IsFreeValue okQ x :=
    fun hx => free_value_pull ok okQ h g hok hg hx
  have h2 : IsPaidValue k ok y → IsPaidValue k okQ y :=
    fun hy => paid_value_pull ok okQ h g hok hg hy
  have h3 : ∀ q : ℝ, Iff (JointRate k ok t q) (JointRate k okQ t q) :=
    fun _ => Iff.intro (fun z => joint_rate_pull ok okQ h hok z)
      (fun z => joint_rate_pull okQ ok g hg z)
  have h4 : ∀ q : ℝ, Iff (RefitRate k ok y t q) (RefitRate k okQ y t q) :=
    fun _ => Iff.intro (fun z => refit_rate_pull ok okQ h hok z)
      (fun z => refit_rate_pull okQ ok g hg z)
  have h5 : ∀ q : ℝ, Iff (SeparateRate k ok x y t q) (SeparateRate k okQ x y t q) :=
    fun _ => Iff.intro (fun z => separate_rate_pull ok okQ h hok z)
      (fun z => separate_rate_pull okQ ok g hg z)
  exact ⟨h1, h2, h3, h4, h5⟩

theorem min_rate_transfer {P R : ℝ → Prop} {a : ℝ} (h : ∀ q : ℝ, Iff (P q) (R q))
    (hm : IsMinRate P a) : IsMinRate R a := by
  obtain ⟨h1, h2⟩ := hm
  exact ⟨(h a).mp h1, fun r hr => h2 r ((h r).mpr hr)⟩

/- Canonical states of the family. The label is fixed to c0 when no Y action is acceptable,
   and the orientation of every empty block is fixed to c0. -/

abbrev IsCanon {n m k M L : ℕ} (c0 : Fin k) (s : FamState n m k M L) : Prop :=
  (¬ (0 : Fin (n + 1)) ∈ s.1.1 → s.2.1 = c0) ∧
    ∀ i : Fin M, ¬ i ∈ s.2.2.1.1 → s.2.2.2 i = c0

abbrev CanonState (n m k M L : ℕ) (c0 : Fin k) : Type :=
  Subtype (fun s : FamState n m k M L => IsCanon c0 s)

noncomputable def canonOk (n m k M L : ℕ) (c0 : Fin k) (s : CanonState n m k M L c0)
    (a : FamAction n k M) : Bool :=
  famOk n m k M L s.1 a

noncomputable def canonForm {n m k M L : ℕ} (c0 : Fin k) (s : FamState n m k M L) :
    FamState n m k M L :=
  (s.1, ((if (0 : Fin (n + 1)) ∈ s.1.1 then s.2.1 else c0),
    (s.2.2.1, fun i : Fin M => (if i ∈ s.2.2.1.1 then s.2.2.2 i else c0))))

theorem canonForm_canon {n m k M L : ℕ} (c0 : Fin k) (s : FamState n m k M L) :
    IsCanon c0 (canonForm c0 s) := by
  have h1 : ¬ (0 : Fin (n + 1)) ∈ s.1.1 →
      (if (0 : Fin (n + 1)) ∈ s.1.1 then s.2.1 else c0) = c0 := fun h => if_neg h
  have h2 : ∀ i : Fin M, ¬ i ∈ s.2.2.1.1 →
      (if i ∈ s.2.2.1.1 then s.2.2.2 i else c0) = c0 := fun i h => if_neg h
  exact ⟨h1, h2⟩

theorem canonForm_label {n m k M L : ℕ} (c0 : Fin k) (s : FamState n m k M L)
    (h : (0 : Fin (n + 1)) ∈ s.1.1) : (canonForm c0 s).2.1 = s.2.1 := by
  have e : (if (0 : Fin (n + 1)) ∈ s.1.1 then s.2.1 else c0) = s.2.1 := if_pos h
  exact e

theorem canonForm_orient {n m k M L : ℕ} (c0 : Fin k) (s : FamState n m k M L) (i : Fin M)
    (h : i ∈ s.2.2.1.1) : (canonForm c0 s).2.2.2 i = s.2.2.2 i := by
  have e : (if i ∈ s.2.2.1.1 then s.2.2.2 i else c0) = s.2.2.2 i := if_pos h
  exact e

theorem bool_ext {a b : Bool} (h : a = true → b = true) (g : b = true → a = true) :
    a = b := by
  cases a
  · cases b
    · rfl
    · exact g rfl
  · exact (h rfl).symm

/-- Passing to the canonical form does not change the acceptable set. -/
theorem canonForm_ok {n m k M L : ℕ} (c0 : Fin k) (s : FamState n m k M L)
    (a : FamAction n k M) :
    famOk n m k M L s a = famOk n m k M L (canonForm c0 s) a := by
  rcases fam_action_kind a with ⟨i, h⟩ | ⟨c, h⟩ | ⟨e, h⟩
  · rw [h]
    exact bool_ext
      (fun q => (fam_ok_sample (canonForm c0 s) i).mpr ((fam_ok_sample s i).mp q))
      (fun q => (fam_ok_sample s i).mpr ((fam_ok_sample (canonForm c0 s) i).mp q))
  · rw [h]
    have p1 : famOk n m k M L s (Sum.inr (Sum.inl c) : FamAction n k M) = true →
        famOk n m k M L (canonForm c0 s) (Sum.inr (Sum.inl c) : FamAction n k M) = true := by
      intro q
      have w := (fam_ok_label s c).mp q
      exact (fam_ok_label (canonForm c0 s) c).mpr
        ⟨w.1, (canonForm_label c0 s w.1).trans w.2⟩
    have p2 : famOk n m k M L (canonForm c0 s) (Sum.inr (Sum.inl c) : FamAction n k M) = true →
        famOk n m k M L s (Sum.inr (Sum.inl c) : FamAction n k M) = true := by
      intro q
      have w := (fam_ok_label (canonForm c0 s) c).mp q
      exact (fam_ok_label s c).mpr
        ⟨w.1, (canonForm_label c0 s w.1).symm.trans w.2⟩
    exact bool_ext p1 p2
  · rw [h]
    have p1 : famOk n m k M L s (Sum.inr (Sum.inr e) : FamAction n k M) = true →
        famOk n m k M L (canonForm c0 s) (Sum.inr (Sum.inr e) : FamAction n k M) = true := by
      intro q
      have w := (fam_ok_endpoint s e).mp q
      exact (fam_ok_endpoint (canonForm c0 s) e).mpr
        ⟨w.1, (canonForm_orient c0 s e.1 w.1).trans w.2⟩
    have p2 : famOk n m k M L (canonForm c0 s) (Sum.inr (Sum.inr e) : FamAction n k M) = true →
        famOk n m k M L s (Sum.inr (Sum.inr e) : FamAction n k M) = true := by
      intro q
      have w := (fam_ok_endpoint (canonForm c0 s) e).mp q
      exact (fam_ok_endpoint s e).mpr
        ⟨w.1, (canonForm_orient c0 s e.1 w.1).symm.trans w.2⟩
    exact bool_ext p1 p2

noncomputable def canonize {n m k M L : ℕ} (c0 : Fin k) (s : FamState n m k M L) :
    CanonState n m k M L c0 :=
  ⟨canonForm c0 s, canonForm_canon c0 s⟩

/-- Deleting unused labels and empty-block orientations preserves the optimal values and all
    three feasible-rate sets of every family member. -/
theorem canon_rates {n m k M L : ℕ} (c0 : Fin k)
    [DecidableEq (CanonState n m k M L c0)] (x y t : ℝ) :
    (IsFreeValue (famOk n m k M L) x → IsFreeValue (canonOk n m k M L c0) x) ∧
      (IsPaidValue k (famOk n m k M L) y → IsPaidValue k (canonOk n m k M L c0) y) ∧
      (∀ q : ℝ, Iff (JointRate k (famOk n m k M L) t q)
        (JointRate k (canonOk n m k M L c0) t q)) ∧
      (∀ q : ℝ, Iff (RefitRate k (famOk n m k M L) y t q)
        (RefitRate k (canonOk n m k M L c0) y t q)) ∧
      (∀ q : ℝ, Iff (SeparateRate k (famOk n m k M L) x y t q)
        (SeparateRate k (canonOk n m k M L c0) x y t q)) :=
  reduction_rates k (famOk n m k M L) (canonOk n m k M L c0)
    (fun s : CanonState n m k M L c0 => s.1) (canonize c0) (fun _ _ => rfl)
    (fun s a => canonForm_ok c0 s a) x y t

/- Canonical states are exactly the distinct acceptable sets. -/

theorem fam_ok_sub {n m k M L : ℕ} (s u : FamState n m k M L)
    (h : ∀ a : FamAction n k M, famOk n m k M L s a = true → famOk n m k M L u a = true) :
    (∀ x : Fin (n + 1), x ∈ s.1.1 → x ∈ u.1.1) ∧
      ((0 : Fin (n + 1)) ∈ s.1.1 → u.2.1 = s.2.1) ∧
      (∀ i : Fin M, i ∈ s.2.2.1.1 → i ∈ u.2.2.1.1 ∧ u.2.2.2 i = s.2.2.2 i) := by
  have hl : (0 : Fin (n + 1)) ∈ s.1.1 → (0 : Fin (n + 1)) ∈ u.1.1 ∧ u.2.1 = s.2.1 := by
    intro h0
    have w := (fam_ok_label s s.2.1).mpr ⟨h0, rfl⟩
    exact (fam_ok_label u s.2.1).mp (h _ w)
  have hs : ∀ i : Fin n, Fin.succ i ∈ s.1.1 → Fin.succ i ∈ u.1.1 := by
    intro i hi
    have w := (fam_ok_sample s i).mpr hi
    exact (fam_ok_sample u i).mp (h _ w)
  have hx : ∀ x : Fin (n + 1), x ∈ s.1.1 → x ∈ u.1.1 := by
    intro x
    refine Fin.cases ?_ ?_ x
    · exact fun h0 => (hl h0).1
    · exact fun i hi => hs i hi
  have ho : ∀ i : Fin M, i ∈ s.2.2.1.1 → i ∈ u.2.2.1.1 ∧ u.2.2.2 i = s.2.2.2 i := by
    intro i hi
    have w := (fam_ok_endpoint s (i, s.2.2.2 i)).mpr ⟨hi, rfl⟩
    exact (fam_ok_endpoint u (i, s.2.2.2 i)).mp (h _ w)
  exact ⟨hx, fun h0 => (hl h0).2, ho⟩

/-- Different canonical states have different acceptable sets. -/
theorem canon_faithful {n m k M L : ℕ} (c0 : Fin k) (s u : CanonState n m k M L c0)
    (h : ∀ a : FamAction n k M, canonOk n m k M L c0 s a = canonOk n m k M L c0 u a) :
    s = u := by
  have h1 := fam_ok_sub s.1 u.1 (fun a q => (h a).symm.trans q)
  have h2 := fam_ok_sub u.1 s.1 (fun a q => (h a).trans q)
  have cs : IsCanon c0 s.1 := s.2
  have cu : IsCanon c0 u.1 := u.2
  have eT : s.1.1 = u.1.1 :=
    Subtype.ext (Finset.ext (fun x => Iff.intro (h1.1 x) (h2.1 x)))
  have ec : s.1.2.1 = u.1.2.1 := by
    rcases Classical.em ((0 : Fin (n + 1)) ∈ s.1.1.1) with p | p
    · exact (h1.2.1 p).symm
    · exact (cs.1 p).trans (cu.1 (fun w => p (h2.1 0 w))).symm
  have eO : s.1.2.2.1 = u.1.2.2.1 :=
    Subtype.ext (Finset.ext (fun i =>
      Iff.intro (fun w => (h1.2.2 i w).1) (fun w => (h2.2.2 i w).1)))
  have eg : s.1.2.2.2 = u.1.2.2.2 := by
    refine funext (fun i => ?_)
    rcases Classical.em (i ∈ s.1.2.2.1.1) with p | p
    · exact (h1.2.2 i p).2.symm
    · exact (cs.2 i p).trans (cu.2 i (fun w => p (h2.2.2 i w).1)).symm
  exact Subtype.ext (Prod.ext eT (Prod.ext ec (Prod.ext eO eg)))

/- Number of canonical states. -/

theorem subtype_count {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] :
    ((Fintype.card (Subtype p) : ℕ) : ℝ) = ∑ i : I, (if p i then (1 : ℝ) else 0) := by
  rw [Fintype.card_subtype, Finset.sum_boole]

theorem ind_and_forall {M : ℕ} (p : Prop) (q : Fin M → Prop) [Decidable p]
    [DecidablePred q] {h : Decidable (p ∧ ∀ i, q i)} :
    @ite ℝ (p ∧ ∀ i, q i) h 1 0 =
      (if p then (1 : ℝ) else 0) * ∏ i : Fin M, (if q i then (1 : ℝ) else 0) := by
  rcases Classical.em p with a | a
  · rw [if_pos a, one_mul]
    rcases Classical.em (∀ i, q i) with b | b
    · have z : ∏ i : Fin M, (if q i then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one (fun i _ => if_pos (b i))
      rw [if_pos (And.intro a b)]
      exact z.symm
    · have c : ∃ i, ¬ q i :=
        Classical.byContradiction (fun w =>
          b (fun i => Classical.byContradiction (fun v => w ⟨i, v⟩)))
      obtain ⟨i, hi⟩ := c
      have z0 : (if q i then (1 : ℝ) else 0) = 0 := if_neg hi
      have z : ∏ i : Fin M, (if q i then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) z0
      have n : ¬ (p ∧ ∀ i, q i) := fun w => b w.2
      rw [if_neg n]
      exact z.symm
  · have n : ¬ (p ∧ ∀ i, q i) := fun w => a w.1
    rw [if_neg a, zero_mul]
    exact if_neg n

theorem sum_four {P Q R U : Type} [Fintype P] [Fintype Q] [Fintype R] [Fintype U]
    (f : P → Q → ℝ) (g : R → U → ℝ) :
    ∑ s : P × (Q × (R × U)), f s.1 s.2.1 * g s.2.2.1 s.2.2.2 =
      (∑ a : P, ∑ b : Q, f a b) * (∑ c : R, ∑ d : U, g c d) := by
  have e2 : ∑ z : R × U, g z.1 z.2 = ∑ c : R, ∑ d : U, g c d := by
    simp only [Fintype.sum_prod_type]
  have e1 : ∀ a : P, ∑ y : Q × (R × U), f a y.1 * g y.2.1 y.2.2 =
      (∑ b : Q, f a b) * (∑ c : R, ∑ d : U, g c d) := by
    intro a
    have e := sum_split (f a) (fun z : R × U => g z.1 z.2)
    exact e.trans (congrArg (fun w : ℝ => (∑ b : Q, f a b) * w) e2)
  have e3 : ∑ s : P × (Q × (R × U)), f s.1 s.2.1 * g s.2.2.1 s.2.2.2 =
      ∑ a : P, ∑ y : Q × (R × U), f a y.1 * g y.2.1 y.2.2 := by
    simp only [Fintype.sum_prod_type]
  have e4 : ∑ a : P, (∑ b : Q, f a b) * (∑ c : R, ∑ d : U, g c d) =
      (∑ a : P, ∑ b : Q, f a b) * (∑ c : R, ∑ d : U, g c d) := by
    rw [Finset.sum_mul]
  exact e3.trans ((Finset.sum_congr rfl (fun a _ => e1 a)).trans e4)

/-- A coordinate that matters ranges over all k values. -/
theorem fiber_in {k : ℕ} (c0 : Fin k) {p : Prop} [Decidable p] (a : p) :
    ∑ c : Fin k, (if (¬ p → c = c0) then (1 : ℝ) else 0) = (k : ℝ) := by
  have e0 : ∀ c : Fin k, (if (¬ p → c = c0) then (1 : ℝ) else 0) = 1 := by
    intro c
    have w : ¬ p → c = c0 := fun h => absurd a h
    exact if_pos w
  have e1 : ∑ _c : Fin k, (1 : ℝ) = (k : ℝ) := by simp
  exact (Finset.sum_congr rfl (fun c _ => e0 c)).trans e1

/-- A coordinate that does not matter takes one value. -/
theorem fiber_out {k : ℕ} (c0 : Fin k) {p : Prop} [Decidable p] (a : ¬ p) :
    ∑ c : Fin k, (if (¬ p → c = c0) then (1 : ℝ) else 0) = 1 := by
  have e0 : ∀ c : Fin k, (if (¬ p → c = c0) then (1 : ℝ) else 0) =
      (if c = c0 then (1 : ℝ) else 0) := by
    intro c
    rcases Classical.em (c = c0) with b | b
    · have w : ¬ p → c = c0 := fun _ => b
      rw [if_pos b, if_pos w]
    · have w : ¬ (¬ p → c = c0) := fun q => b (q a)
      rw [if_neg b, if_neg w]
  have e1 : ∑ c : Fin k, (if c = c0 then (1 : ℝ) else 0) = 1 := by simp
  exact (Finset.sum_congr rfl (fun c _ => e0 c)).trans e1

theorem label_fiber {k : ℕ} (c0 : Fin k) (p : Prop) [Decidable p] :
    ∑ c : Fin k, (if (¬ p → c = c0) then (1 : ℝ) else 0) =
      1 + (if p then (1 : ℝ) else 0) * ((k : ℝ) - 1) := by
  rcases Classical.em p with a | a
  · rw [if_pos a, one_mul]
    exact (fiber_in c0 a).trans (by linarith)
  · rw [if_neg a, zero_mul, add_zero]
    exact fiber_out c0 a

theorem label_total {n m k : ℕ} (c0 : Fin k) :
    ∑ T : Slice (n + 1) (m + 1), ∑ c : Fin k,
        (if (¬ (0 : Fin (n + 1)) ∈ T.1 → c = c0) then (1 : ℝ) else 0) =
      (((n + 1).choose (m + 1) : ℕ) : ℝ) + ((n.choose m : ℕ) : ℝ) * ((k : ℝ) - 1) := by
  have e : ∀ T : Slice (n + 1) (m + 1), ∑ c : Fin k,
      (if (¬ (0 : Fin (n + 1)) ∈ T.1 → c = c0) then (1 : ℝ) else 0) =
        1 + (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) * ((k : ℝ) - 1) :=
    fun T => label_fiber c0 ((0 : Fin (n + 1)) ∈ T.1)
  have a1 : ∑ _T : Slice (n + 1) (m + 1), (1 : ℝ) =
      (((n + 1).choose (m + 1) : ℕ) : ℝ) := slice_total
  have a2 : ∑ T : Slice (n + 1) (m + 1),
      (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) = ((n.choose m : ℕ) : ℝ) :=
    slice_count_mem 0
  have a3 : ∑ T : Slice (n + 1) (m + 1),
      (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) * ((k : ℝ) - 1) =
        (∑ T : Slice (n + 1) (m + 1),
          (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0)) * ((k : ℝ) - 1) := by
    rw [Finset.sum_mul]
  have a4 : ∑ T : Slice (n + 1) (m + 1),
      (1 + (if (0 : Fin (n + 1)) ∈ T.1 then (1 : ℝ) else 0) * ((k : ℝ) - 1)) =
        (((n + 1).choose (m + 1) : ℕ) : ℝ) + ((n.choose m : ℕ) : ℝ) * ((k : ℝ) - 1) := by
    rw [Finset.sum_add_distrib, a1, a3, a2]
  exact (Finset.sum_congr rfl (fun T _ => e T)).trans a4

theorem orient_total {k M L : ℕ} (c0 : Fin k) :
    ∑ O : Slice M L, ∑ g : Fin M → Fin k, ∏ i : Fin M,
        (if (¬ i ∈ O.1 → g i = c0) then (1 : ℝ) else 0) =
      ((M.choose L : ℕ) : ℝ) * (k : ℝ) ^ L := by
  have e : ∀ O : Slice M L, ∑ g : Fin M → Fin k, ∏ i : Fin M,
      (if (¬ i ∈ O.1 → g i = c0) then (1 : ℝ) else 0) = 1 * (k : ℝ) ^ L := by
    intro O
    have a1 : ∑ g : Fin M → Fin k, ∏ i : Fin M,
        (if (¬ i ∈ O.1 → g i = c0) then (1 : ℝ) else 0) =
          ∏ i : Fin M, ∑ c : Fin k, (if (¬ i ∈ O.1 → c = c0) then (1 : ℝ) else 0) :=
      orient_product (fun (i : Fin M) (c : Fin k) =>
        (if (¬ i ∈ O.1 → c = c0) then (1 : ℝ) else 0))
    have b1 : Finset.prod O.1 (fun i : Fin M =>
          ∑ c : Fin k, (if (¬ i ∈ O.1 → c = c0) then (1 : ℝ) else 0)) =
        ∏ i : Fin M, (∑ c : Fin k, (if (¬ i ∈ O.1 → c = c0) then (1 : ℝ) else 0)) :=
      Finset.prod_subset (Finset.subset_univ O.1) (fun i _ hi => fiber_out c0 hi)
    have b2 : Finset.prod O.1 (fun i : Fin M =>
          ∑ c : Fin k, (if (¬ i ∈ O.1 → c = c0) then (1 : ℝ) else 0)) =
        Finset.prod O.1 (fun _i : Fin M => (k : ℝ)) :=
      Finset.prod_congr rfl (fun i hi => fiber_in c0 hi)
    have hO : O.1.card = L := O.2
    have b3 : Finset.prod O.1 (fun _i : Fin M => (k : ℝ)) = (k : ℝ) ^ L := by
      rw [Finset.prod_const, hO]
    exact a1.trans (b1.symm.trans (b2.trans (b3.trans (one_mul ((k : ℝ) ^ L)).symm)))
  have s1 : ∑ _O : Slice M L, (1 : ℝ) = ((M.choose L : ℕ) : ℝ) := slice_total
  have s2 : ∑ _O : Slice M L, (1 * (k : ℝ) ^ L) =
      (∑ _O : Slice M L, (1 : ℝ)) * (k : ℝ) ^ L := by
    rw [Finset.sum_mul]
  have s3 : (∑ _O : Slice M L, (1 : ℝ)) * (k : ℝ) ^ L =
      ((M.choose L : ℕ) : ℝ) * (k : ℝ) ^ L := by
    rw [s1]
  exact (Finset.sum_congr rfl (fun O _ => e O)).trans (s2.trans s3)

/-- Exact number of canonical states of a family member. -/
theorem canon_count {n m k M L : ℕ} (c0 : Fin k) :
    ((Fintype.card (CanonState n m k M L c0) : ℕ) : ℝ) =
      ((((n + 1).choose (m + 1) : ℕ) : ℝ) + ((n.choose m : ℕ) : ℝ) * ((k : ℝ) - 1)) *
        (((M.choose L : ℕ) : ℝ) * (k : ℝ) ^ L) := by
  have e1 : ((Fintype.card (CanonState n m k M L c0) : ℕ) : ℝ) =
      ∑ s : FamState n m k M L, (if IsCanon c0 s then (1 : ℝ) else 0) :=
    subtype_count (fun s : FamState n m k M L => IsCanon c0 s)
  have e2 : ∀ s : FamState n m k M L, (if IsCanon c0 s then (1 : ℝ) else 0) =
      (if (¬ (0 : Fin (n + 1)) ∈ s.1.1 → s.2.1 = c0) then (1 : ℝ) else 0) *
        ∏ i : Fin M, (if (¬ i ∈ s.2.2.1.1 → s.2.2.2 i = c0) then (1 : ℝ) else 0) :=
    fun s => ind_and_forall (¬ (0 : Fin (n + 1)) ∈ s.1.1 → s.2.1 = c0)
      (fun i : Fin M => (¬ i ∈ s.2.2.1.1 → s.2.2.2 i = c0))
  have e3 : ∑ s : FamState n m k M L, (if IsCanon c0 s then (1 : ℝ) else 0) =
      ∑ s : FamState n m k M L,
        (if (¬ (0 : Fin (n + 1)) ∈ s.1.1 → s.2.1 = c0) then (1 : ℝ) else 0) *
          ∏ i : Fin M, (if (¬ i ∈ s.2.2.1.1 → s.2.2.2 i = c0) then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl (fun s _ => e2 s)
  have e4 := sum_four
    (fun (T : Slice (n + 1) (m + 1)) (c : Fin k) =>
      (if (¬ (0 : Fin (n + 1)) ∈ T.1 → c = c0) then (1 : ℝ) else 0))
    (fun (O : Slice M L) (g : Fin M → Fin k) =>
      ∏ i : Fin M, (if (¬ i ∈ O.1 → g i = c0) then (1 : ℝ) else 0))
  have e5 := label_total (n := n) (m := m) c0
  have e6 := orient_total (M := M) (L := L) c0
  exact e1.trans (e3.trans (e4.trans (congrArg₂ (fun a b : ℝ => a * b) e5 e6)))

theorem pow_at {k L a b v : ℕ} (hk : k = a) (hL : L = b) (h : a ^ b = v) : k ^ L = v := by
  rw [hk, hL]
  exact h

/-- The canonical ternary instance has (126 + 252) * 5 * 81 = 153090 states. -/
theorem ternary_canon_count {n m k M L : ℕ} (hn : n = 9) (hm : m = 3) (hk : k = 3)
    (hM : M = 5) (hL : L = 4) (c0 : Fin k) :
    Fintype.card (CanonState n m k M L c0) = 153090 := by
  have h1 : Nat.choose (n + 1) (m + 1) = 210 :=
    choose_at (a := 10) (b := 4) (by omega) (by omega) small_choose_values.1
  have h2 : Nat.choose n m = 84 := choose_at hn hm small_choose_values.2.2.2.2.2
  have h3 : Nat.choose M L = 5 := choose_at hM hL (by simp [Nat.choose])
  have h4 : k ^ L = 81 := pow_at hk hL (by simp)
  have c1 : (((n + 1).choose (m + 1) : ℕ) : ℝ) = 210 := (cast_value h1).trans (by simp)
  have c2 : ((n.choose m : ℕ) : ℝ) = 84 := (cast_value h2).trans (by simp)
  have c3 : ((M.choose L : ℕ) : ℝ) = 5 := (cast_value h3).trans (by simp)
  have p : ((k ^ L : ℕ) : ℝ) = (k : ℝ) ^ L := Nat.cast_pow k L
  have c4 : (k : ℝ) ^ L = 81 := p.symm.trans ((cast_value h4).trans (by simp))
  have c5 : (k : ℝ) = 3 := (cast_value hk).trans (by simp)
  have e := canon_count (n := n) (m := m) (M := M) (L := L) c0
  rw [c1, c2, c3, c4, c5] at e
  have z : ((153090 : ℕ) : ℝ) = 153090 := by simp
  have e2 : ((Fintype.card (CanonState n m k M L c0) : ℕ) : ℝ) = ((153090 : ℕ) : ℝ) :=
    e.trans (by linarith [z])
  exact Nat.cast_injective e2

theorem fam_action_count (n k M : ℕ) :
    Fintype.card (FamAction n k M) = n + (k + M * k) := by
  have e : Fintype.card (Sum (Fin n) (Sum (Fin k) (Fin M × Fin k))) = n + (k + M * k) := by
    simp
  exact e

theorem ternary_action_count : Fintype.card (FamAction 9 3 5) = 27 :=
  (fam_action_count 9 3 5).trans (by simp)

/-- The same count with symbolic sizes. -/
theorem ternary_action_total {n k M : ℕ} (hn : n = 9) (hk : k = 3) (hM : M = 5) :
    Fintype.card (FamAction n k M) = 27 :=
  (fam_action_count n k M).trans (by simp [hn, hk, hM])

/-- Exact rates of the canonical ternary instance, with symbolic sizes. -/
theorem ternary_canon_rates {n m k M L : ℕ} (hn : n = 9) (hm : m = 3) (hk : k = 3)
    (hM : M = 5) (hL : L = 4) (c0 : Fin k) [DecidableEq (CanonState n m k M L c0)] :
    IsFreeValue (canonOk n m k M L c0) (1 / 3) ∧
      IsPaidValue k (canonOk n m k M L c0) (4 / 5) ∧
      IsMinRate (JointRate k (canonOk n m k M L c0) (2 / 5)) (1 / 10) ∧
      IsMinRate (RefitRate k (canonOk n m k M L c0) (4 / 5) (2 / 5)) (1 / 7) ∧
      IsMinRate (SeparateRate k (canonOk n m k M L c0) (1 / 3) (4 / 5) (2 / 5)) (1 / 7) ∧
      IsMinRate (RefitRate k (canonOk n m k M L c0) (4 / 5 - 1 / 10) (2 / 5)) (1 / 10) := by
  obtain ⟨hF, hP, hJ, hR, hS, hE⟩ := ternary_small_rates hn hm hk hM hL
  obtain ⟨t1, t2, t3, t4, t5⟩ :=
    canon_rates (n := n) (m := m) (M := M) (L := L) c0 (1 / 3) (4 / 5) (2 / 5)
  obtain ⟨_, _, _, t6, _⟩ :=
    canon_rates (n := n) (m := m) (M := M) (L := L) c0 (1 / 3) (4 / 5 - 1 / 10) (2 / 5)
  exact ⟨t1 hF, t2 hP, min_rate_transfer t3 hJ, min_rate_transfer t4 hR,
    min_rate_transfer t5 hS, min_rate_transfer t6 hE⟩

theorem ternary_canon_infima {n m k M L : ℕ} (hn : n = 9) (hm : m = 3) (hk : k = 3)
    (hM : M = 5) (hL : L = 4) (c0 : Fin k) [DecidableEq (CanonState n m k M L c0)] :
    qJ k (canonOk n m k M L c0) (2 / 5) = 1 / 10 ∧
      qR k (canonOk n m k M L c0) (4 / 5) (2 / 5) = 1 / 7 ∧
      qS k (canonOk n m k M L c0) (1 / 3) (4 / 5) (2 / 5) = 1 / 7 ∧
      qR k (canonOk n m k M L c0) (4 / 5) (2 / 5) / qJ k (canonOk n m k M L c0) (2 / 5) =
        10 / 7 := by
  obtain ⟨_, _, hJ, hR, hS, _⟩ := ternary_canon_rates hn hm hk hM hL c0
  obtain ⟨eJ, eR, eS⟩ := exact_infima (canonOk n m k M L c0) hJ hR hS
  have e : qR k (canonOk n m k M L c0) (4 / 5) (2 / 5) /
      qJ k (canonOk n m k M L c0) (2 / 5) = 10 / 7 := by
    rw [eR, eJ]
    exact ternary_rate_scalars.2.2.2.2.2.2
  exact ⟨eJ, eR, eS, e⟩

/-- Some finite instance has N states with pairwise different acceptable sets, B actions, free
    value x, full-purchase value y and target t. Its attained joint minimum is a, its attained
    refitted and separate minima are b, slack a in full-purchase optimality restores the joint
    minimum, and its refitting ratio is r. -/
def HasExactInstance (k N B : ℕ) (x y t a b r : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (ok : S → A → Bool),
    (Fintype.card S = N ∧ Fintype.card A = B ∧
      ∀ s u : S, (∀ i : A, ok s i = ok u i) → s = u) ∧
    (IsFreeValue ok x ∧ IsPaidValue k ok y ∧ IsMinRate (JointRate k ok t) a ∧
      IsMinRate (RefitRate k ok y t) b ∧ IsMinRate (SeparateRate k ok x y t) b ∧
      IsMinRate (RefitRate k ok (y - a) t) a) ∧
    (qJ k ok t = a ∧ qR k ok y t = b ∧ qS k ok x y t = b ∧ qR k ok y t / qJ k ok t = r)

theorem exact_instance_mem {S A : Type} [iS : Fintype S] [dS : DecidableEq S]
    [iA : Fintype A] {k N B : ℕ} (ok : S → A → Bool) {x y t a b r : ℝ}
    (h1 : Fintype.card S = N ∧ Fintype.card A = B ∧
      ∀ s u : S, (∀ i : A, ok s i = ok u i) → s = u)
    (h2 : IsFreeValue ok x ∧ IsPaidValue k ok y ∧ IsMinRate (JointRate k ok t) a ∧
      IsMinRate (RefitRate k ok y t) b ∧ IsMinRate (SeparateRate k ok x y t) b ∧
      IsMinRate (RefitRate k ok (y - a) t) a)
    (h3 : qJ k ok t = a ∧ qR k ok y t = b ∧ qS k ok x y t = b ∧
      qR k ok y t / qJ k ok t = r) :
    HasExactInstance k N B x y t a b r :=
  ⟨S, A, iS, dS, iA, ok, h1, h2, h3⟩

/-- The ternary witness at the stated size, realized by the canonical states. It has 153090
    states with pairwise different acceptable sets and 27 actions. Its free value is 1/3, its
    full-purchase value is 4/5 and its target is 2/5. The attained joint minimum is 1/10 and
    the attained refitted and separate minima are 1/7. Sizes are symbolic so that no large
    type is unfolded. -/
theorem ternary_canon_witness {n m k M L : ℕ} (hn : n = 9) (hm : m = 3) (hk : k = 3)
    (hM : M = 5) (hL : L = 4) (c0 : Fin k) :
    HasExactInstance k 153090 27 (1 / 3) (4 / 5) (2 / 5) (1 / 10) (1 / 7) (10 / 7) := by
  have d : DecidableEq (CanonState n m k M L c0) :=
    fun a b => Classical.propDecidable (a = b)
  have h1 : Fintype.card (CanonState n m k M L c0) = 153090 :=
    ternary_canon_count hn hm hk hM hL c0
  have h2 : Fintype.card (FamAction n k M) = 27 := ternary_action_total hn hk hM
  have h3 : ∀ s u : CanonState n m k M L c0,
      (∀ i : FamAction n k M, canonOk n m k M L c0 s i = canonOk n m k M L c0 u i) →
        s = u := fun s u h => canon_faithful c0 s u h
  exact exact_instance_mem (canonOk n m k M L c0) ⟨h1, h2, h3⟩
    (ternary_canon_rates hn hm hk hM hL c0) (ternary_canon_infima hn hm hk hM hL c0)

/-- Exact ratio of every member of the explicit family. Both the refitted and the separate
    ratio equal (1-x)/(y-x). -/
theorem fam_ratio_identity {m k M L : ℕ} {b c x y t w : ℝ} (hk : 2 ≤ k) (hm : 0 < m)
    (hL2 : 2 ≤ L) (hL : L ≤ M) (ex : x = 1 / (k : ℝ))
    (ew : w = 1 / (((k * m : ℕ) : ℝ) + 1)) (et : t = ((m : ℝ) + 1) * w)
    (ey : y = (L : ℝ) * (1 / (M : ℝ))) (hty : t ≤ y) (hc : 0 < c) (hcb : c < b)
    (hb1 : b ≤ 1)
    (hb : b * ((k * m + 2 - k : ℕ) : ℝ) ≤ ((k * m + 2 - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))
    (hy : y = 1 - c ^ k) :
    qR k (famOk (k * m) m k M L) y t / qJ k (famOk (k * m) m k M L) t = (1 - x) / (y - x) ∧
      qS k (famOk (k * m) m k M L) x y t / qJ k (famOk (k * m) m k M L) t =
        (1 - x) / (y - x) := by
  obtain ⟨_, _, _, _, hJ, hR, hS, _⟩ :=
    fam_exact_rates hk hm hL2 hL ex ew et ey hty hc hcb hb1 hb hy
  obtain ⟨eJ, eR, eS⟩ := exact_infima (famOk (k * m) m k M L) hJ hR hS
  have hk0 : 0 < k := by omega
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have h1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := unit_cancel hK.ne'
  have h0 : (0 : ℝ) ≤ ((k * m : ℕ) : ℝ) := Nat.cast_nonneg (k * m)
  have hX : (0 : ℝ) < ((k * m : ℕ) : ℝ) + 1 := by linarith
  have h2 : (((k * m : ℕ) : ℝ) + 1) * w = 1 := by
    rw [ew]
    exact unit_cancel hX.ne'
  have hw : 0 < w := pos_of_unit hX h2
  have hcm : ((k * m : ℕ) : ℝ) = (k : ℝ) * (m : ℝ) := Nat.cast_mul k m
  have h3 : ((k : ℝ) * (m : ℝ) + 1) * w = 1 := by
    rw [hcm.symm]
    exact h2
  have h4 : t - x = (1 - x) * w := by
    rw [et, ex]
    exact target_algebra h1 h3
  have h5 : (t - x) / (y - x) / w = (1 - x) / (y - x) := by
    rw [h4]
    exact value_ratio hw (mul_div_right_comm (1 - x) w (y - x))
  rw [eJ, eR, eS]
  exact ⟨h5, h5⟩

/-- Final statement with the witness at the stated size. Unrestricted decoder refitting keeps
    the full supremum for every k at least 2, no finite instance attains it, and an instance
    with 153090 states and 27 actions has refitting ratio exactly 10/7. -/
theorem k_answer_refit_reduced_certificate :
    (∀ k : ℕ, 2 ≤ k →
      IsUnattainedSup (IsRefitRatio k) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) ∧
        IsUnattainedSup (IsSeparateRatio k) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) ∧
      HasExactInstance 3 153090 27 (1 / 3) (4 / 5) (2 / 5) (1 / 10) (1 / 7) (10 / 7) :=
  ⟨k_answer_refit_frontier_certificate.1,
    ternary_canon_witness (n := 9) (m := 3) (k := 3) (M := 5) (L := 4) rfl rfl rfl rfl rfl
      (0 : Fin 3)⟩

/- Operational model of refitting. A finite free observation has the same law in every state
   and private randomness is drawn independently of it. Each realization fixes a question, the
   original decoder of the full-purchase rule, and either a purchase with a refitted decoder
   or an unpaid action. The mass formulations JointRate and RefitRate are shown to be
   equivalent to these procedures. -/

theorem one_test {I : Type} [Fintype I] (f : I → ℝ) : ∑ i, f i * (1 : ℝ) = ∑ i, f i :=
  Finset.sum_congr rfl (fun i _ => mul_one (f i))

theorem zero_test {I : Type} [Fintype I] (f : I → ℝ) : ∑ i, f i * (0 : ℝ) = 0 :=
  Finset.sum_eq_zero (fun i _ => mul_zero (f i))

theorem unit_sum (X : ℝ) : ∑ _o : Unit, (1 : ℝ) * X = X := by
  simp

theorem unit_lottery : IsLottery (fun _ : Unit => (1 : ℝ)) := by
  have h1 : ∀ i : Unit, (0 : ℝ) ≤ (fun _ : Unit => (1 : ℝ)) i := fun _ => zero_le_one
  have h2 : ∑ _i : Unit, (1 : ℝ) = 1 := by simp
  exact ⟨h1, h2⟩

theorem unit_scale {p T c : ℝ} (h : T * c = 1) : p * c * T = p := by
  rw [mul_assoc, mul_comm c T, h, mul_one]

theorem split_mass {a b f : ℝ} : a * f + (b - a) * f = b * f := by
  have e : a + (b - a) = b := by linarith
  rw [(add_mul a (b - a) f).symm, e]

theorem sum_type_split {P Q : Type} [Fintype P] [Fintype Q] (F : Sum P Q → ℝ) :
    ∑ o : Sum P Q, F o = (∑ p : P, F (Sum.inl p)) + ∑ q : Q, F (Sum.inr q) := by
  simp

theorem atom_sum {C E A : Type} [Fintype C] [Fintype E] [Fintype A]
    (F : C × Sum E A → ℝ) :
    ∑ i : C × Sum E A, F i =
      ∑ c : C, ((∑ e : E, F (c, Sum.inl e)) + ∑ a : A, F (c, Sum.inr a)) := by
  have h1 : ∑ i : C × Sum E A, F i = ∑ c : C, ∑ o : Sum E A, F (c, o) := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∀ c : C, ∑ o : Sum E A, F (c, o) =
      (∑ e : E, F (c, Sum.inl e)) + ∑ a : A, F (c, Sum.inr a) :=
    fun c => sum_type_split (fun o : Sum E A => F (c, o))
  exact h1.trans (Finset.sum_congr rfl (fun c _ => h2 c))

/-- Coupling of nonnegative finite weights when the second total is at most the first. Zero
    total mass is handled separately, so nothing is conditioned on a null event. -/
theorem dominated_coupling {I J : Type} [Fintype I] [Fintype J] (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (h : ∑ j, b j ≤ ∑ i, a i) :
    ∃ g : I → J → ℝ, (∀ i j, 0 ≤ g i j) ∧ (∀ i, ∑ j, g i j ≤ a i) ∧
      (∀ j, ∑ i, g i j = b j) ∧ (∑ j, b j = ∑ i, a i → ∀ i, ∑ j, g i j = a i) := by
  have hT : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => ha i)
  have hB : 0 ≤ ∑ j, b j := Finset.sum_nonneg (fun j _ => hb j)
  rcases Classical.em (∑ i, a i = 0) with z | z
  · have zB : ∑ j, b j = 0 := by linarith
    have za : ∀ i, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp z i (Finset.mem_univ i)
    have zb : ∀ j, b j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb j)).mp zB j (Finset.mem_univ j)
    have r1 : ∀ i, ∑ _j : J, (0 : ℝ) = a i := by
      intro i
      simp [za i]
    have r2 : ∀ j, ∑ _i : I, (0 : ℝ) = b j := by
      intro j
      simp [zb j]
    have r0 : ∀ i, ∑ _j : J, (0 : ℝ) ≤ a i := fun i => le_of_eq (r1 i)
    exact ⟨fun _ _ => 0, fun _ _ => le_refl 0, r0, r2, fun _ => r1⟩
  · have hTp : 0 < ∑ i, a i := lt_of_le_of_ne hT (fun e => z e.symm)
    have hex : ∃ c : ℝ, (∑ i, a i) * c = 1 := ⟨1 / (∑ i, a i), unit_cancel z⟩
    obtain ⟨c, hc⟩ := hex
    have hc0 : 0 < c := pos_of_unit hTp hc
    have r : ∀ i, ∑ j, a i * b j * c = a i * c * (∑ j, b j) := by
      intro i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => mul_right_comm (a i) (b j) c)
    have cs : ∀ j, ∑ i, a i * b j * c = b j := by
      intro j
      have e1 : ∀ i, a i * b j * c = b j * c * a i := fun i =>
        (mul_assoc (a i) (b j) c).trans (mul_comm (a i) (b j * c))
      have e2 : b j * c * (∑ i, a i) = ∑ i, b j * c * a i := by
        rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl (fun i _ => e1 i)).trans (e2.symm.trans (unit_scale hc))
    have rs : ∀ i, ∑ j, a i * b j * c ≤ a i := by
      intro i
      have e1 : a i * c * (∑ j, b j) ≤ a i * c * (∑ l, a l) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (ha i) hc0.le)
      have e2 : a i * c * (∑ l, a l) = a i := unit_scale hc
      rw [r i]
      exact e1.trans (le_of_eq e2)
    have re : ∑ j, b j = ∑ i, a i → ∀ i, ∑ j, a i * b j * c = a i := by
      intro e i
      rw [r i, e]
      exact unit_scale hc
    exact ⟨fun i j => a i * b j * c,
      fun i j => mul_nonneg (mul_nonneg (ha i) (hb j)) hc0.le, rs, cs, re⟩

/-- Question by question, the purchased refitted masses are coupled with the original
    decoder masses of the full-purchase optimum. -/
theorem refit_coupling {S A : Type} [Fintype A] {k : ℕ}
    (m v : Paid S A k → ℝ) (hm : ∀ c, 0 ≤ m c) (hv : ∀ c, 0 ≤ v c)
    (hd : ∀ f : S → Fin k, questionMass v f ≤ questionMass m f) :
    ∃ g : Paid S A k → (Fin k → A) → ℝ, (∀ c e, 0 ≤ g c e) ∧
      (∀ c, ∑ e : Fin k → A, g c e ≤ m c) ∧
      ∀ c : Paid S A k, ∑ d : Fin k → A, g (c.1, d) c.2 = v c := by
  have hg : ∀ f : S → Fin k, ∃ g : (Fin k → A) → (Fin k → A) → ℝ, (∀ d e, 0 ≤ g d e) ∧
      (∀ d, ∑ e : Fin k → A, g d e ≤ m (f, d)) ∧
      ∀ e, ∑ d : Fin k → A, g d e = v (f, e) := by
    intro f
    obtain ⟨g, h1, h2, h3, _⟩ := dominated_coupling (fun d : Fin k → A => m (f, d))
      (fun e : Fin k → A => v (f, e)) (fun d => hm (f, d)) (fun e => hv (f, e)) (hd f)
    exact ⟨g, h1, h2, h3⟩
  exact ⟨fun c e => Classical.choose (hg c.1) c.2 e,
    fun c e => (Classical.choose_spec (hg c.1)).1 c.2 e,
    fun c => (Classical.choose_spec (hg c.1)).2.1 c.2,
    fun c => (Classical.choose_spec (hg c.1)).2.2 c.2⟩

theorem paid_sum {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (F : Paid S A k → ℝ) :
    ∑ c : Paid S A k, F c = ∑ f : S → Fin k, ∑ d : Fin k → A, F (f, d) := by
  simp only [Fintype.sum_prod_type]

theorem coupled_question_sum {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (g : Paid S A k → (Fin k → A) → ℝ) (v : Paid S A k → ℝ)
    (g2 : ∀ c : Paid S A k, ∑ d : Fin k → A, g (c.1, d) c.2 = v c)
    (F : Paid S A k → ℝ) :
    ∑ c : Paid S A k, ∑ e : Fin k → A, g c e * F (c.1, e) =
      ∑ c : Paid S A k, v c * F c := by
  have e1 : ∑ c : Paid S A k, ∑ e : Fin k → A, g c e * F (c.1, e) =
      ∑ f : S → Fin k, ∑ d : Fin k → A, ∑ e : Fin k → A, g (f, d) e * F (f, e) :=
    paid_sum (fun c : Paid S A k => ∑ e : Fin k → A, g c e * F (c.1, e))
  have e2 : ∑ c : Paid S A k, v c * F c =
      ∑ f : S → Fin k, ∑ e : Fin k → A, v (f, e) * F (f, e) :=
    paid_sum (fun c : Paid S A k => v c * F c)
  have e3 : ∀ f : S → Fin k,
      ∑ d : Fin k → A, ∑ e : Fin k → A, g (f, d) e * F (f, e) =
        ∑ e : Fin k → A, v (f, e) * F (f, e) := by
    intro f
    have h1 : ∑ d : Fin k → A, ∑ e : Fin k → A, g (f, d) e * F (f, e) =
        ∑ e : Fin k → A, ∑ d : Fin k → A, g (f, d) e * F (f, e) := Finset.sum_comm
    have h2 : ∀ e : Fin k → A,
        ∑ d : Fin k → A, g (f, d) e * F (f, e) = v (f, e) * F (f, e) := by
      intro e
      have h3 : ∑ d : Fin k → A, g (f, d) e = v (f, e) := g2 (f, e)
      rw [h3.symm, Finset.sum_mul]
    exact h1.trans (Finset.sum_congr rfl (fun e _ => h2 e))
  exact e1.trans ((Finset.sum_congr rfl (fun f _ => e3 f)).trans e2.symm)

/-- A question with its original decoder, and either a refitted decoder or an unpaid action. -/
abbrev RefitAtom (S A : Type) (k : ℕ) : Type := Paid S A k × Sum (Fin k → A) A

/-- Common lottery behind question-wise dominated masses. Its original marginal is m, its
    purchased marginal is v and its unpaid marginal is u. Purchased atoms keep the question
    of the full-purchase optimum. The marginals are stated through arbitrary test functions,
    so every statewise success probability is preserved. -/
theorem refit_realization {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (m : Paid S A k → ℝ) (u : A → ℝ) (v : Paid S A k → ℝ) (hm : IsLottery m)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ c, 0 ≤ v c) (total : (∑ a, u a) + (∑ c, v c) = 1)
    (hd : ∀ f : S → Fin k, questionMass v f ≤ questionMass m f) :
    ∃ w : RefitAtom S A k → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ F : Paid S A k → ℝ,
        ∑ i : RefitAtom S A k, w i * F i.1 = ∑ c : Paid S A k, m c * F c) ∧
      ∀ (F : Paid S A k → ℝ) (H : A → ℝ),
        ∑ i : RefitAtom S A k,
            w i * Sum.elim (fun e : Fin k → A => F (i.1.1, e)) (fun a : A => H a) i.2 =
          (∑ c : Paid S A k, v c * F c) + ∑ a : A, u a * H a := by
  have hm1 : ∑ c, m c = 1 := hm.2
  obtain ⟨g, g0, g1, g2⟩ := refit_coupling m v hm.1 hv hd
  have s0 : ∑ c : Paid S A k, ∑ e : Fin k → A, g c e * (1 : ℝ) =
      ∑ c : Paid S A k, v c * (1 : ℝ) := coupled_question_sum g v g2 (fun _ => 1)
  have s2 : ∑ c : Paid S A k, ∑ e : Fin k → A, g c e =
      ∑ c : Paid S A k, ∑ e : Fin k → A, g c e * (1 : ℝ) :=
    Finset.sum_congr rfl (fun c _ => (one_test (g c)).symm)
  have s1 : ∑ c : Paid S A k, ∑ e : Fin k → A, g c e = ∑ c : Paid S A k, v c :=
    s2.trans (s0.trans (one_test v))
  have r0 : ∀ c : Paid S A k, 0 ≤ m c - (∑ e : Fin k → A, g c e) :=
    fun c => sub_nonneg.mpr (g1 c)
  have r1 : ∑ c : Paid S A k, (m c - (∑ e : Fin k → A, g c e)) = ∑ a, u a := by
    rw [Finset.sum_sub_distrib, s1, hm1]
    linarith
  obtain ⟨h, h0, _, h2, h3⟩ := dominated_coupling
    (fun c : Paid S A k => m c - (∑ e : Fin k → A, g c e)) u r0 hu (le_of_eq r1.symm)
  have h4 : ∀ c : Paid S A k, ∑ a, h c a = m c - (∑ e : Fin k → A, g c e) := h3 r1.symm
  refine ⟨fun i => Sum.elim (g i.1) (h i.1) i.2, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨c, o⟩ := i
    rcases o with e | a
    · exact g0 c e
    · exact h0 c a
  · intro F
    have e1 : ∑ i : RefitAtom S A k, Sum.elim (g i.1) (h i.1) i.2 * F i.1 =
        ∑ c : Paid S A k, ((∑ e : Fin k → A, g c e * F c) + ∑ a : A, h c a * F c) :=
      atom_sum (fun i : RefitAtom S A k => Sum.elim (g i.1) (h i.1) i.2 * F i.1)
    have e2 : ∀ c : Paid S A k,
        (∑ e : Fin k → A, g c e * F c) + (∑ a : A, h c a * F c) = m c * F c := by
      intro c
      have p1 : ∑ e : Fin k → A, g c e * F c = (∑ e : Fin k → A, g c e) * F c := by
        rw [Finset.sum_mul]
      have p2 : ∑ a : A, h c a * F c = (∑ a : A, h c a) * F c := by
        rw [Finset.sum_mul]
      rw [p1, p2, h4 c]
      exact split_mass
    exact e1.trans (Finset.sum_congr rfl (fun c _ => e2 c))
  · intro F H
    have e1 : ∑ i : RefitAtom S A k, Sum.elim (g i.1) (h i.1) i.2 *
          Sum.elim (fun e : Fin k → A => F (i.1.1, e)) (fun a : A => H a) i.2 =
        ∑ c : Paid S A k,
          ((∑ e : Fin k → A, g c e * F (c.1, e)) + ∑ a : A, h c a * H a) :=
      atom_sum (fun i : RefitAtom S A k => Sum.elim (g i.1) (h i.1) i.2 *
        Sum.elim (fun e : Fin k → A => F (i.1.1, e)) (fun a : A => H a) i.2)
    have e2 : ∑ c : Paid S A k,
          ((∑ e : Fin k → A, g c e * F (c.1, e)) + ∑ a : A, h c a * H a) =
        (∑ c : Paid S A k, ∑ e : Fin k → A, g c e * F (c.1, e)) +
          ∑ c : Paid S A k, ∑ a : A, h c a * H a := by
      rw [Finset.sum_add_distrib]
    have e3 := coupled_question_sum g v g2 F
    have e4 : ∑ c : Paid S A k, ∑ a : A, h c a * H a = ∑ a : A, u a * H a := by
      have q1 : ∑ c : Paid S A k, ∑ a : A, h c a * H a =
          ∑ a : A, ∑ c : Paid S A k, h c a * H a := Finset.sum_comm
      have q2 : ∀ a : A, ∑ c : Paid S A k, h c a * H a = u a * H a := by
        intro a
        have q3 : ∑ c : Paid S A k, h c a = u a := h2 a
        rw [q3.symm, Finset.sum_mul]
      exact q1.trans (Finset.sum_congr rfl (fun a _ => q2 a))
    exact e1.trans (e2.trans (congrArg₂ (fun a b : ℝ => a + b) e3 e4))

/- Definitions of the operational procedures. -/

/-- The paid plan that asks f and decodes its answer by e. -/
noncomputable def askWith {S A : Type} {k : ℕ} (f : S → Fin k) (e : Fin k → A) :
    Paid S A k := (f, e)

/-- Indicator that a branch purchases. Left branches purchase, right branches do not. -/
noncomputable def purchased {E A : Type} (b : Sum E A) : ℝ :=
  Sum.elim (fun _ : E => (1 : ℝ)) (fun _ : A => (0 : ℝ)) b

/-- Success of a refitted branch in state s when the committed question is f. -/
noncomputable def refitHit {S A : Type} {k : ℕ} (ok : S → A → Bool) (s : S) (f : S → Fin k)
    (b : Sum (Fin k → A) A) : ℝ :=
  Sum.elim (fun e : Fin k → A => paidHit ok s (askWith f e)) (fun a : A => hit ok s a) b

/-- Success of a joint branch in state s, which may purchase any plan. -/
noncomputable def jointHit {S A : Type} {k : ℕ} (ok : S → A → Bool) (s : S)
    (b : Sum (Paid S A k) A) : ℝ :=
  Sum.elim (fun c : Paid S A k => paidHit ok s c) (fun a : A => hit ok s a) b

/-- Operational joint policy. The observation has law mu in every state, rho is private
    randomness, and each realization buys a plan or plays an unpaid action. -/
def ObservedJoint {S A : Type} (k : ℕ) (ok : S → A → Bool) (t q : ℝ) : Prop :=
  ∃ (O R : Type) (_iO : Fintype O) (_iR : Fintype R) (law : S → O → ℝ) (mu : O → ℝ)
    (rho : R → ℝ) (act : O → R → Sum (Paid S A k) A),
    (IsLottery mu ∧ (∀ s, law s = mu) ∧ IsLottery rho) ∧
    (∀ s, t ≤ ∑ o, law s o * (∑ r, rho r * jointHit ok s (act o r))) ∧
    ∑ o, mu o * (∑ r, rho r * purchased (act o r)) = q

/-- Operational refitting policy. The committed question ask and the original decoder orig
    guarantee y under full purchase. The same realization then either purchases that very
    question and applies a refitted decoder, or plays an unpaid action. The deployed policy
    guarantees t and purchases with probability q. -/
def ObservedRefit {S A : Type} (k : ℕ) (ok : S → A → Bool) (y t q : ℝ) : Prop :=
  ∃ (O R : Type) (_iO : Fintype O) (_iR : Fintype R) (law : S → O → ℝ) (mu : O → ℝ)
    (rho : R → ℝ) (ask : O → R → S → Fin k) (orig : O → R → Fin k → A)
    (act : O → R → Sum (Fin k → A) A),
    (IsLottery mu ∧ (∀ s, law s = mu) ∧ IsLottery rho) ∧
    (∀ s, y ≤ ∑ o, law s o * (∑ r, rho r * paidHit ok s (askWith (ask o r) (orig o r)))) ∧
    (∀ s, t ≤ ∑ o, law s o * (∑ r, rho r * refitHit ok s (ask o r) (act o r))) ∧
    ∑ o, mu o * (∑ r, rho r * purchased (act o r)) = q

theorem observed_joint_intro {S A O R : Type} [iO : Fintype O] [iR : Fintype R] {k : ℕ}
    (ok : S → A → Bool) {t q : ℝ} (law : S → O → ℝ) (mu : O → ℝ) (rho : R → ℝ)
    (act : O → R → Sum (Paid S A k) A)
    (h1 : IsLottery mu ∧ (∀ s, law s = mu) ∧ IsLottery rho)
    (h2 : ∀ s, t ≤ ∑ o, law s o * (∑ r, rho r * jointHit ok s (act o r)))
    (h3 : ∑ o, mu o * (∑ r, rho r * purchased (act o r)) = q) :
    ObservedJoint k ok t q :=
  ⟨O, R, iO, iR, law, mu, rho, act, h1, h2, h3⟩

theorem observed_refit_intro {S A O R : Type} [iO : Fintype O] [iR : Fintype R] {k : ℕ}
    (ok : S → A → Bool) {y t q : ℝ} (law : S → O → ℝ) (mu : O → ℝ) (rho : R → ℝ)
    (ask : O → R → S → Fin k) (orig : O → R → Fin k → A)
    (act : O → R → Sum (Fin k → A) A)
    (h1 : IsLottery mu ∧ (∀ s, law s = mu) ∧ IsLottery rho)
    (h2 : ∀ s, y ≤ ∑ o, law s o *
      (∑ r, rho r * paidHit ok s (askWith (ask o r) (orig o r))))
    (h3 : ∀ s, t ≤ ∑ o, law s o * (∑ r, rho r * refitHit ok s (ask o r) (act o r)))
    (h4 : ∑ o, mu o * (∑ r, rho r * purchased (act o r)) = q) :
    ObservedRefit k ok y t q :=
  ⟨O, R, iO, iR, law, mu, rho, ask, orig, act, h1, h2, h3, h4⟩

/- From masses to procedures. -/

theorem observed_of_joint {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {t q : ℝ} (h : JointRate k ok t q) : ObservedJoint k ok t q := by
  obtain ⟨u, v, hp⟩ := h
  have w0 : ∀ b : Sum (Paid S A k) A, 0 ≤ Sum.elim v u b := by
    intro b
    rcases b with c | a
    · exact hp.paid_nonneg c
    · exact hp.free_nonneg a
  have z1 : ∑ b : Sum (Paid S A k) A, Sum.elim v u b =
      (∑ c : Paid S A k, v c) + ∑ a : A, u a :=
    sum_type_split (fun b : Sum (Paid S A k) A => Sum.elim v u b)
  have w1 : ∑ b : Sum (Paid S A k) A, Sum.elim v u b = 1 := by
    have z2 := hp.total
    rw [z1]
    linarith
  have e1 : ∀ s, t ≤ ∑ _o : Unit, (1 : ℝ) *
      (∑ b : Sum (Paid S A k) A, Sum.elim v u b * jointHit ok s b) := by
    intro s
    have z : ∑ b : Sum (Paid S A k) A, Sum.elim v u b * jointHit ok s b =
        paidSuccess ok v s + freeSuccess ok u s :=
      sum_type_split (fun b : Sum (Paid S A k) A => Sum.elim v u b * jointHit ok s b)
    have z3 : t ≤ paidSuccess ok v s + freeSuccess ok u s := by
      linarith [hp.guarantee s]
    exact z3.trans (le_of_eq ((unit_sum _).trans z).symm)
  have e2 : ∑ _o : Unit, (1 : ℝ) *
      (∑ b : Sum (Paid S A k) A, Sum.elim v u b * purchased b) = q := by
    have z : ∑ b : Sum (Paid S A k) A, Sum.elim v u b * purchased b =
        (∑ c : Paid S A k, v c * (1 : ℝ)) + ∑ a : A, u a * (0 : ℝ) :=
      sum_type_split (fun b : Sum (Paid S A k) A => Sum.elim v u b * purchased b)
    have z2 : (∑ c : Paid S A k, v c * (1 : ℝ)) + (∑ a : A, u a * (0 : ℝ)) = q := by
      rw [one_test v, zero_test u, add_zero]
      exact hp.rate
    exact (unit_sum _).trans (z.trans z2)
  exact observed_joint_intro (O := Unit) (R := Sum (Paid S A k) A) ok (fun _ _ => 1)
    (fun _ => 1) (fun b => Sum.elim v u b) (fun _ b => b)
    ⟨unit_lottery, fun _ => rfl, ⟨w0, w1⟩⟩ e1 e2

theorem observed_of_refit {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y t q : ℝ} (h : RefitRate k ok y t q) :
    ObservedRefit k ok y t q := by
  obtain ⟨m, u, v, hm, hy, hd, hp⟩ := h
  obtain ⟨w, w0, wF, wG⟩ :=
    refit_realization m u v hm hp.free_nonneg hp.paid_nonneg hp.total hd
  have z1 : ∑ i : RefitAtom S A k, w i * (1 : ℝ) = ∑ c : Paid S A k, m c * (1 : ℝ) :=
    wF (fun _ => 1)
  have w1 : ∑ i : RefitAtom S A k, w i = 1 :=
    (one_test w).symm.trans (z1.trans (mass_one hm))
  have e1 : ∀ s, y ≤ ∑ _o : Unit, (1 : ℝ) *
      (∑ i : RefitAtom S A k, w i * paidHit ok s (askWith i.1.1 i.1.2)) := by
    intro s
    have z : ∑ i : RefitAtom S A k, w i * paidHit ok s (askWith i.1.1 i.1.2) =
        paidSuccess ok m s := wF (paidHit ok s)
    exact (hy s).trans (le_of_eq ((unit_sum _).trans z).symm)
  have e2 : ∀ s, t ≤ ∑ _o : Unit, (1 : ℝ) *
      (∑ i : RefitAtom S A k, w i * refitHit ok s i.1.1 i.2) := by
    intro s
    have z : ∑ i : RefitAtom S A k, w i * refitHit ok s i.1.1 i.2 =
        paidSuccess ok v s + freeSuccess ok u s :=
      wG (paidHit ok s) (fun a : A => hit ok s a)
    have z3 : t ≤ paidSuccess ok v s + freeSuccess ok u s := by
      linarith [hp.guarantee s]
    exact z3.trans (le_of_eq ((unit_sum _).trans z).symm)
  have e3 : ∑ _o : Unit, (1 : ℝ) *
      (∑ i : RefitAtom S A k, w i * purchased i.2) = q := by
    have z : ∑ i : RefitAtom S A k, w i * purchased i.2 =
        (∑ c : Paid S A k, v c * (1 : ℝ)) + ∑ a : A, u a * (0 : ℝ) :=
      wG (fun _ => 1) (fun _ => 0)
    have z2 : (∑ c : Paid S A k, v c * (1 : ℝ)) + (∑ a : A, u a * (0 : ℝ)) = q := by
      rw [one_test v, zero_test u, add_zero]
      exact hp.rate
    exact (unit_sum _).trans (z.trans z2)
  exact observed_refit_intro (O := Unit) (R := RefitAtom S A k) ok (fun _ _ => 1)
    (fun _ => 1) w (fun _ i => i.1.1) (fun _ i => i.1.2) (fun _ i => i.2)
    ⟨unit_lottery, fun _ => rfl, ⟨w0, w1⟩⟩ e1 e2 e3

/- From procedures to masses. A branch contributes to the paid masses or to the unpaid
   masses, never to both. -/

theorem point_sum {P : Type} [Fintype P] [DecidableEq P] (p : P) (F : P → ℝ) :
    ∑ c : P, (if p = c then (1 : ℝ) else 0) * F c = F p := by
  have z : ∀ c : P, c ≠ p → (if p = c then (1 : ℝ) else 0) * F c = 0 := by
    intro c hc
    have n : ¬ p = c := fun h => hc h.symm
    rw [if_neg n, zero_mul]
  have w : (if p = p then (1 : ℝ) else 0) * F p = F p := by
    rw [if_pos (Eq.refl p), one_mul]
  have q : ∑ c : P, (if p = c then (1 : ℝ) else 0) * F c =
      (if p = p then (1 : ℝ) else 0) * F p :=
    Finset.sum_eq_single p (fun c _ hc => z c hc)
      (fun hf => absurd (Finset.mem_univ p) hf)
  exact q.trans w

theorem scatter_sum {I P : Type} [Fintype I] [Fintype P] (w : I → ℝ) (K : I → P → ℝ)
    (F : P → ℝ) :
    ∑ c : P, (∑ i : I, w i * K i c) * F c = ∑ i : I, w i * (∑ c : P, K i c * F c) := by
  have e1 : ∀ c : P, (∑ i : I, w i * K i c) * F c = ∑ i : I, w i * (K i c * F c) := by
    intro c
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_assoc (w i) (K i c) (F c))
  have e2 : ∑ c : P, ∑ i : I, w i * (K i c * F c) =
      ∑ i : I, ∑ c : P, w i * (K i c * F c) := Finset.sum_comm
  have e3 : ∀ i : I, ∑ c : P, w i * (K i c * F c) = w i * (∑ c : P, K i c * F c) := by
    intro i
    rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun c _ => e1 c)).trans
    (e2.trans (Finset.sum_congr rfl (fun i _ => e3 i)))

noncomputable def optValue {P : Type} (o : Option P) (F : P → ℝ) : ℝ :=
  Option.elim o (0 : ℝ) F

noncomputable def optPoint {P : Type} [DecidableEq P] (o : Option P) (c : P) : ℝ :=
  optValue o (fun p : P => if p = c then (1 : ℝ) else 0)

theorem opt_point_nonneg {P : Type} [DecidableEq P] (o : Option P) (c : P) :
    0 ≤ optPoint o c := by
  rcases o with _ | p
  · exact le_refl (0 : ℝ)
  · have z : (0 : ℝ) ≤ (if p = c then (1 : ℝ) else 0) := ind_nonneg
    exact z

theorem opt_point_sum {P : Type} [Fintype P] [DecidableEq P] (o : Option P) (F : P → ℝ) :
    ∑ c : P, optPoint o c * F c = optValue o F := by
  rcases o with _ | p
  · have z : ∑ c : P, (0 : ℝ) * F c = 0 :=
      Finset.sum_eq_zero (fun c _ => zero_mul (F c))
    exact z
  · exact point_sum p F

noncomputable def leftPart {E A P : Type} (G : E → P) (b : Sum E A) : Option P :=
  Sum.elim (fun e : E => some (G e)) (fun _ : A => none) b

noncomputable def rightPart {E A : Type} (b : Sum E A) : Option A :=
  Sum.elim (fun _ : E => none) (fun a : A => some a) b

theorem part_split {E A P : Type} (G : E → P) (b : Sum E A) (F : P → ℝ) (H : A → ℝ) :
    optValue (leftPart G b) F + optValue (rightPart b) H =
      Sum.elim (fun e : E => F (G e)) (fun a : A => H a) b := by
  rcases b with e | a
  · exact add_zero (F (G e))
  · exact zero_add (H a)

/-- Masses of purchased plans. -/
noncomputable def leftMass {I E A P : Type} [Fintype I] [DecidableEq P] (w : I → ℝ)
    (G : I → E → P) (act : I → Sum E A) (c : P) : ℝ :=
  ∑ i, w i * optPoint (leftPart (G i) (act i)) c

/-- Masses of unpaid actions. -/
noncomputable def rightMass {I E A : Type} [Fintype I] [DecidableEq A] (w : I → ℝ)
    (act : I → Sum E A) (a : A) : ℝ :=
  ∑ i, w i * optPoint (rightPart (act i)) a

theorem left_mass_nonneg {I E A P : Type} [Fintype I] [DecidableEq P] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (G : I → E → P) (act : I → Sum E A) (c : P) :
    0 ≤ leftMass w G act c := by
  unfold leftMass
  exact Finset.sum_nonneg
    (fun i _ => mul_nonneg (hw i) (opt_point_nonneg (leftPart (G i) (act i)) c))

theorem right_mass_nonneg {I E A : Type} [Fintype I] [DecidableEq A] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (act : I → Sum E A) (a : A) : 0 ≤ rightMass w act a := by
  unfold rightMass
  exact Finset.sum_nonneg
    (fun i _ => mul_nonneg (hw i) (opt_point_nonneg (rightPart (act i)) a))

theorem left_mass_sum {I E A P : Type} [Fintype I] [Fintype P] [DecidableEq P] (w : I → ℝ)
    (G : I → E → P) (act : I → Sum E A) (F : P → ℝ) :
    ∑ c : P, leftMass w G act c * F c =
      ∑ i, w i * optValue (leftPart (G i) (act i)) F := by
  have e1 : ∑ c : P, leftMass w G act c * F c =
      ∑ i, w i * (∑ c : P, optPoint (leftPart (G i) (act i)) c * F c) :=
    scatter_sum w (fun (i : I) (c : P) => optPoint (leftPart (G i) (act i)) c) F
  have e2 : ∑ i, w i * (∑ c : P, optPoint (leftPart (G i) (act i)) c * F c) =
      ∑ i, w i * optValue (leftPart (G i) (act i)) F :=
    Finset.sum_congr rfl (fun i _ =>
      congrArg (fun z : ℝ => w i * z) (opt_point_sum (leftPart (G i) (act i)) F))
  exact e1.trans e2

theorem right_mass_sum {I E A : Type} [Fintype I] [Fintype A] [DecidableEq A] (w : I → ℝ)
    (act : I → Sum E A) (H : A → ℝ) :
    ∑ a : A, rightMass w act a * H a = ∑ i, w i * optValue (rightPart (act i)) H := by
  have e1 : ∑ a : A, rightMass w act a * H a =
      ∑ i, w i * (∑ a : A, optPoint (rightPart (act i)) a * H a) :=
    scatter_sum w (fun (i : I) (a : A) => optPoint (rightPart (act i)) a) H
  have e2 : ∑ i, w i * (∑ a : A, optPoint (rightPart (act i)) a * H a) =
      ∑ i, w i * optValue (rightPart (act i)) H :=
    Finset.sum_congr rfl (fun i _ =>
      congrArg (fun z : ℝ => w i * z) (opt_point_sum (rightPart (act i)) H))
  exact e1.trans e2

/-- The two mass vectors reproduce the average of any branch-dependent quantity. -/
theorem parts_sum {I E A P : Type} [Fintype I] [Fintype P] [DecidableEq P] [Fintype A]
    [DecidableEq A] (w : I → ℝ) (G : I → E → P) (act : I → Sum E A) (F : P → ℝ)
    (H : A → ℝ) :
    (∑ c : P, leftMass w G act c * F c) + (∑ a : A, rightMass w act a * H a) =
      ∑ i, w i * Sum.elim (fun e : E => F (G i e)) (fun a : A => H a) (act i) := by
  have e1 := left_mass_sum w G act F
  have e2 := right_mass_sum w act H
  have e3 : ∑ i, (w i * optValue (leftPart (G i) (act i)) F +
        w i * optValue (rightPart (act i)) H) =
      (∑ i, w i * optValue (leftPart (G i) (act i)) F) +
        ∑ i, w i * optValue (rightPart (act i)) H := by
    rw [Finset.sum_add_distrib]
  have e4 : ∀ i, w i * optValue (leftPart (G i) (act i)) F +
        w i * optValue (rightPart (act i)) H =
      w i * Sum.elim (fun e : E => F (G i e)) (fun a : A => H a) (act i) := by
    intro i
    rw [(part_split (G i) (act i) F H).symm, mul_add]
  rw [e1, e2, e3.symm]
  exact Finset.sum_congr rfl (fun i _ => e4 i)

theorem elim_one {E A : Type} (b : Sum E A) :
    Sum.elim (fun _ : E => (1 : ℝ)) (fun _ : A => (1 : ℝ)) b = 1 := by
  rcases b with e | a
  · rfl
  · rfl

/-- Any finite indexed branching rule yields a mass policy with the same purchase rate and
    the same success in every state. -/
theorem policy_of_parts {S A I E : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Fintype I] {k : ℕ} (ok : S → A → Bool) {t q : ℝ} (w : I → ℝ)
    (G : I → E → Paid S A k) (act : I → Sum E A) (hw : IsLottery w)
    (ht : ∀ s, t ≤ ∑ i, w i * Sum.elim (fun e : E => paidHit ok s (G i e))
      (fun a : A => hit ok s a) (act i))
    (hq : ∑ i, w i * purchased (act i) = q) :
    IsPolicy ok t q (rightMass w act) (leftMass w G act) := by
  have p2 : ∀ (F : Paid S A k → ℝ) (H : A → ℝ),
      (∑ c : Paid S A k, leftMass w G act c * F c) + (∑ a : A, rightMass w act a * H a) =
        ∑ i, w i * Sum.elim (fun e : E => F (G i e)) (fun a : A => H a) (act i) :=
    fun F H => parts_sum w G act F H
  have p3 : ∑ c : Paid S A k, leftMass w G act c = q := by
    have z1 : (∑ c : Paid S A k, leftMass w G act c * (1 : ℝ)) +
        (∑ a : A, rightMass w act a * (0 : ℝ)) = ∑ i, w i * purchased (act i) :=
      p2 (fun _ => 1) (fun _ => 0)
    rw [one_test (leftMass w G act), zero_test (rightMass w act), add_zero, hq] at z1
    exact z1
  have p4 : (∑ a : A, rightMass w act a) + (∑ c : Paid S A k, leftMass w G act c) = 1 := by
    have z1 : (∑ c : Paid S A k, leftMass w G act c * (1 : ℝ)) +
        (∑ a : A, rightMass w act a * (1 : ℝ)) =
          ∑ i, w i * Sum.elim (fun _ : E => (1 : ℝ)) (fun _ : A => (1 : ℝ)) (act i) :=
      p2 (fun _ => 1) (fun _ => 1)
    have z3 : ∑ i, w i * Sum.elim (fun _ : E => (1 : ℝ)) (fun _ : A => (1 : ℝ)) (act i) =
        ∑ i, w i * (1 : ℝ) :=
      Finset.sum_congr rfl (fun i _ =>
        congrArg (fun z : ℝ => w i * z) (elim_one (act i)))
    have z2 : ∑ i, w i * Sum.elim (fun _ : E => (1 : ℝ)) (fun _ : A => (1 : ℝ)) (act i) = 1 :=
      z3.trans (mass_one hw)
    rw [one_test (leftMass w G act), one_test (rightMass w act), z2] at z1
    linarith
  have p5 : ∀ s, t ≤ freeSuccess ok (rightMass w act) s +
      paidSuccess ok (leftMass w G act) s := by
    intro s
    have z1 : paidSuccess ok (leftMass w G act) s + freeSuccess ok (rightMass w act) s =
        ∑ i, w i * Sum.elim (fun e : E => paidHit ok s (G i e))
          (fun a : A => hit ok s a) (act i) :=
      p2 (paidHit ok s) (fun a : A => hit ok s a)
    have z2 : t ≤ paidSuccess ok (leftMass w G act) s + freeSuccess ok (rightMass w act) s :=
      (ht s).trans (le_of_eq z1.symm)
    linarith
  exact ⟨right_mass_nonneg w hw.1 act, left_mass_nonneg w hw.1 G act, p4, p3, p5⟩

/-- Masses of purchased refitted plans. -/
noncomputable def refitMass {S A I : Type} [Fintype S] [DecidableEq A] [Fintype I] {k : ℕ}
    (w : I → ℝ) (ask : I → S → Fin k) (act : I → Sum (Fin k → A) A) : Paid S A k → ℝ :=
  leftMass w (fun (i : I) (e : Fin k → A) => askWith (ask i) e) act

/-- Masses of the original full-purchase plans. -/
noncomputable def origMass {S A I : Type} [Fintype S] [DecidableEq A] [Fintype I] {k : ℕ}
    (w : I → ℝ) (ask : I → S → Fin k) (orig : I → Fin k → A) : Paid S A k → ℝ :=
  push w (fun i : I => askWith (ask i) (orig i))

theorem left_question_le {S A : Type} [Fintype S] {k : ℕ} (f0 f : S → Fin k)
    (b : Sum (Fin k → A) A) :
    optValue (leftPart (fun e : Fin k → A => askWith f0 e) b)
        (fun c : Paid S A k => if c.1 = f then (1 : ℝ) else 0) ≤
      (if f0 = f then (1 : ℝ) else 0) := by
  rcases b with e | a
  · exact le_refl (if f0 = f then (1 : ℝ) else 0)
  · have z : (0 : ℝ) ≤ (if f0 = f then (1 : ℝ) else 0) := ind_nonneg
    exact z

/-- Purchasing only the committed question implies question-wise mass domination. -/
theorem refit_question_mass_le {S A I : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Fintype I] {k : ℕ} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ask : I → S → Fin k) (orig : I → Fin k → A) (act : I → Sum (Fin k → A) A)
    (f : S → Fin k) :
    questionMass (refitMass w ask act) f ≤ questionMass (origMass w ask orig) f := by
  have e1 := question_mass_sum (refitMass w ask act) f
  have e2 : ∑ c : Paid S A k,
        refitMass w ask act c * (if c.1 = f then (1 : ℝ) else 0) =
      ∑ i, w i * optValue (leftPart (fun e : Fin k → A => askWith (ask i) e) (act i))
        (fun c : Paid S A k => if c.1 = f then (1 : ℝ) else 0) :=
    left_mass_sum w (fun (i : I) (e : Fin k → A) => askWith (ask i) e) act
      (fun c : Paid S A k => if c.1 = f then (1 : ℝ) else 0)
  have e3 := question_mass_sum (origMass w ask orig) f
  have e4 : ∑ c : Paid S A k,
        origMass w ask orig c * (if c.1 = f then (1 : ℝ) else 0) =
      ∑ i, w i * (if ask i = f then (1 : ℝ) else 0) :=
    push_sum w (fun i : I => askWith (ask i) (orig i))
      (fun c : Paid S A k => if c.1 = f then (1 : ℝ) else 0)
  have a3 : ∑ i, w i * optValue (leftPart (fun e : Fin k → A => askWith (ask i) e) (act i))
        (fun c : Paid S A k => if c.1 = f then (1 : ℝ) else 0) ≤
      ∑ i, w i * (if ask i = f then (1 : ℝ) else 0) :=
    Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (left_question_le (ask i) f (act i)) (hw i))
  exact (le_of_eq (e1.symm.trans e2)).trans (a3.trans (le_of_eq (e4.symm.trans e3)))

theorem refit_of_indexed {S A I : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Fintype I] {k : ℕ} (ok : S → A → Bool) {y t q : ℝ} (w : I → ℝ)
    (ask : I → S → Fin k) (orig : I → Fin k → A) (act : I → Sum (Fin k → A) A)
    (hw : IsLottery w)
    (hy : ∀ s, y ≤ ∑ i, w i * paidHit ok s (askWith (ask i) (orig i)))
    (ht : ∀ s, t ≤ ∑ i, w i * refitHit ok s (ask i) (act i))
    (hq : ∑ i, w i * purchased (act i) = q) : RefitRate k ok y t q := by
  have p0 : IsLottery (origMass w ask orig) :=
    push_lottery w (fun i : I => askWith (ask i) (orig i)) hw
  have p1 : ∀ s, y ≤ paidSuccess ok (origMass w ask orig) s := by
    intro s
    have z : paidSuccess ok (origMass w ask orig) s =
        ∑ i, w i * paidHit ok s (askWith (ask i) (orig i)) :=
      push_sum w (fun i : I => askWith (ask i) (orig i)) (paidHit ok s)
    exact (hy s).trans (le_of_eq z.symm)
  have p2 : ∀ s, t ≤ ∑ i, w i *
      Sum.elim (fun e : Fin k → A => paidHit ok s (askWith (ask i) e))
        (fun a : A => hit ok s a) (act i) := ht
  have p3 : IsPolicy ok t q (rightMass w act) (refitMass w ask act) :=
    policy_of_parts ok w (fun (i : I) (e : Fin k → A) => askWith (ask i) e) act hw p2 hq
  exact ⟨origMass w ask orig, rightMass w act, refitMass w ask act, p0, p1,
    fun f => refit_question_mass_le w hw.1 ask orig act f, p3⟩

/- An observation with a state-independent law merges with private randomness. -/

theorem observed_sum {O R : Type} [Fintype O] [Fintype R] (mu : O → ℝ) (rho : R → ℝ)
    (F : O → R → ℝ) :
    ∑ i : O × R, (mu i.1 * rho i.2) * F i.1 i.2 =
      ∑ o : O, mu o * (∑ r : R, rho r * F o r) := by
  have e1 : ∑ i : O × R, (mu i.1 * rho i.2) * F i.1 i.2 =
      ∑ o : O, ∑ r : R, (mu o * rho r) * F o r := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∀ o : O, ∑ r : R, (mu o * rho r) * F o r =
      mu o * (∑ r : R, rho r * F o r) := by
    intro o
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => mul_assoc (mu o) (rho r) (F o r))
  exact e1.trans (Finset.sum_congr rfl (fun o _ => e2 o))

theorem observed_reduce {O R : Type} [Fintype O] [Fintype R] (law mu : O → ℝ)
    (rho : R → ℝ) (hl : law = mu) (F : O → R → ℝ) :
    ∑ o : O, law o * (∑ r : R, rho r * F o r) =
      ∑ i : O × R, (mu i.1 * rho i.2) * F i.1 i.2 := by
  rw [hl]
  exact (observed_sum mu rho F).symm

theorem product_lottery {O R : Type} [Fintype O] [Fintype R] {mu : O → ℝ} {rho : R → ℝ}
    (hmu : IsLottery mu) (hrho : IsLottery rho) :
    IsLottery (fun i : O × R => mu i.1 * rho i.2) := by
  have h1 : ∀ i : O × R, 0 ≤ mu i.1 * rho i.2 :=
    fun i => mul_nonneg (hmu.1 i.1) (hrho.1 i.2)
  have h2 : ∑ i : O × R, mu i.1 * rho i.2 = 1 :=
    (sum_split mu rho).trans (both_one hmu.2 hrho.2)
  exact ⟨h1, h2⟩

theorem joint_of_observed {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (ok : S → A → Bool) {t q : ℝ} (h : ObservedJoint k ok t q) :
    JointRate k ok t q := by
  obtain ⟨O, R, iO, iR, law, mu, rho, act, ⟨hmu, hlaw, hrho⟩, ht, hq⟩ := h
  have a2 : ∀ s, t ≤ ∑ i : O × R, (mu i.1 * rho i.2) *
      Sum.elim (fun c : Paid S A k => paidHit ok s c) (fun a : A => hit ok s a)
        (act i.1 i.2) := by
    intro s
    have z : ∑ o : O, law s o * (∑ r : R, rho r * jointHit ok s (act o r)) =
        ∑ i : O × R, (mu i.1 * rho i.2) *
          Sum.elim (fun c : Paid S A k => paidHit ok s c) (fun a : A => hit ok s a)
            (act i.1 i.2) :=
      observed_reduce (law s) mu rho (hlaw s) (fun o r => jointHit ok s (act o r))
    exact (ht s).trans (le_of_eq z)
  have a3 : ∑ i : O × R, (mu i.1 * rho i.2) * purchased (act i.1 i.2) = q :=
    (observed_sum mu rho (fun o r => purchased (act o r))).trans hq
  exact ⟨rightMass (fun i : O × R => mu i.1 * rho i.2) (fun i : O × R => act i.1 i.2),
    leftMass (fun i : O × R => mu i.1 * rho i.2)
      (fun (_ : O × R) (c : Paid S A k) => c) (fun i : O × R => act i.1 i.2),
    policy_of_parts ok (fun i : O × R => mu i.1 * rho i.2)
      (fun (_ : O × R) (c : Paid S A k) => c) (fun i : O × R => act i.1 i.2)
      (product_lottery hmu hrho) a2 a3⟩

theorem refit_of_observed {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (ok : S → A → Bool) {y t q : ℝ}
    (h : ObservedRefit k ok y t q) : RefitRate k ok y t q := by
  obtain ⟨O, R, iO, iR, law, mu, rho, ask, orig, act, ⟨hmu, hlaw, hrho⟩, hy, ht, hq⟩ := h
  have a1 : ∀ s, y ≤ ∑ i : O × R, (mu i.1 * rho i.2) *
      paidHit ok s (askWith (ask i.1 i.2) (orig i.1 i.2)) := by
    intro s
    have z : ∑ o : O, law s o *
          (∑ r : R, rho r * paidHit ok s (askWith (ask o r) (orig o r))) =
        ∑ i : O × R, (mu i.1 * rho i.2) *
          paidHit ok s (askWith (ask i.1 i.2) (orig i.1 i.2)) :=
      observed_reduce (law s) mu rho (hlaw s)
        (fun o r => paidHit ok s (askWith (ask o r) (orig o r)))
    exact (hy s).trans (le_of_eq z)
  have a2 : ∀ s, t ≤ ∑ i : O × R, (mu i.1 * rho i.2) *
      refitHit ok s (ask i.1 i.2) (act i.1 i.2) := by
    intro s
    have z : ∑ o : O, law s o * (∑ r : R, rho r * refitHit ok s (ask o r) (act o r)) =
        ∑ i : O × R, (mu i.1 * rho i.2) * refitHit ok s (ask i.1 i.2) (act i.1 i.2) :=
      observed_reduce (law s) mu rho (hlaw s)
        (fun o r => refitHit ok s (ask o r) (act o r))
    exact (ht s).trans (le_of_eq z)
  have a3 : ∑ i : O × R, (mu i.1 * rho i.2) * purchased (act i.1 i.2) = q :=
    (observed_sum mu rho (fun o r => purchased (act o r))).trans hq
  exact refit_of_indexed ok (fun i : O × R => mu i.1 * rho i.2)
    (fun i : O × R => ask i.1 i.2) (fun i : O × R => orig i.1 i.2)
    (fun i : O × R => act i.1 i.2) (product_lottery hmu hrho) a1 a2 a3

/-- The mass formulation of joint policies is exactly the operational one. -/
theorem joint_operational_iff {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (ok : S → A → Bool) (t q : ℝ) :
    Iff (JointRate k ok t q) (ObservedJoint k ok t q) :=
  Iff.intro (fun h => observed_of_joint ok h) (fun h => joint_of_observed ok h)

/-- The mass formulation of unrestricted refitting is exactly the operational one, including
    zero question mass and full purchase. -/
theorem refit_operational_iff {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (ok : S → A → Bool) (y t q : ℝ) :
    Iff (RefitRate k ok y t q) (ObservedRefit k ok y t q) :=
  Iff.intro (fun h => observed_of_refit ok h) (fun h => refit_of_observed ok h)

/- The frontier and the ternary witness in operational terms. -/

noncomputable def opJ {S A : Type} (k : ℕ) (ok : S → A → Bool) (t : ℝ) : ℝ :=
  sInf (setOf (fun q : ℝ => ObservedJoint k ok t q))

noncomputable def opR {S A : Type} (k : ℕ) (ok : S → A → Bool) (y t : ℝ) : ℝ :=
  sInf (setOf (fun q : ℝ => ObservedRefit k ok y t q))

theorem op_joint_eq {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (k : ℕ) (ok : S → A → Bool) (t : ℝ) : opJ k ok t = qJ k ok t := by
  have e : setOf (fun q : ℝ => ObservedJoint k ok t q) =
      setOf (fun q : ℝ => JointRate k ok t q) :=
    Set.ext (fun q => (joint_operational_iff ok t q).symm)
  exact congrArg (fun X : Set ℝ => sInf X) e

theorem op_refit_eq {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (k : ℕ) (ok : S → A → Bool) (y t : ℝ) : opR k ok y t = qR k ok y t := by
  have e : setOf (fun q : ℝ => ObservedRefit k ok y t q) =
      setOf (fun q : ℝ => RefitRate k ok y t q) :=
    Set.ext (fun q => (refit_operational_iff ok y t q).symm)
  exact congrArg (fun X : Set ℝ => sInf X) e

theorem op_ratio_eq {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (k : ℕ) (ok : S → A → Bool) (y t : ℝ) :
    opR k ok y t / opJ k ok t = qR k ok y t / qJ k ok t := by
  rw [op_refit_eq k ok y t, op_joint_eq k ok t]

/-- r is the ratio of the operational refitting and joint infima of some finite instance
    with target t in (x, y]. -/
def IsOperationalRatio (k : ℕ) (r : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (_dA : DecidableEq A) (ok : S → A → Bool) (x y t : ℝ),
    IsFreeValue ok x ∧ IsPaidValue k ok y ∧ x < t ∧ t ≤ y ∧ r = opR k ok y t / opJ k ok t

theorem operational_ratio_iff (k : ℕ) (r : ℝ) :
    Iff (IsRefitRatio k r) (IsOperationalRatio k r) := by
  have h1 : IsRefitRatio k r → IsOperationalRatio k r := by
    intro h
    obtain ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty, hr⟩ := h
    exact ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty,
      hr.trans (op_ratio_eq k ok y t).symm⟩
  have h2 : IsOperationalRatio k r → IsRefitRatio k r := by
    intro h
    obtain ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty, hr⟩ := h
    exact ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty,
      hr.trans (op_ratio_eq k ok y t)⟩
  exact Iff.intro h1 h2

theorem sup_transfer {P R : ℝ → Prop} {C : ℝ} (h : ∀ r : ℝ, Iff (P r) (R r))
    (hs : IsUnattainedSup P C) : IsUnattainedSup R C := by
  obtain ⟨h1, h2⟩ := hs
  have h3 : ∀ r, R r → r < C := fun r hr => h1 r ((h r).mpr hr)
  have h4 : ∀ c, c < C → ∃ r, R r ∧ c < r := by
    intro c hc
    obtain ⟨r, hr, hcr⟩ := h2 c hc
    exact ⟨r, (h r).mp hr, hcr⟩
  exact ⟨h3, h4⟩

/-- Some finite instance has N states with pairwise different acceptable sets, B actions, free
    value x, full-purchase value y and target t. Its attained operational joint minimum is a,
    its attained operational refitting minimum is b, and slack a restores the minimum a. -/
def HasOperationalInstance (k N B : ℕ) (x y t a b : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (ok : S → A → Bool),
    (Fintype.card S = N ∧ Fintype.card A = B ∧
      ∀ s u : S, (∀ i : A, ok s i = ok u i) → s = u) ∧
    IsFreeValue ok x ∧ IsPaidValue k ok y ∧ IsMinRate (ObservedJoint k ok t) a ∧
      IsMinRate (ObservedRefit k ok y t) b ∧ IsMinRate (ObservedRefit k ok (y - a) t) a

theorem exact_instance_operational {k N B : ℕ} {x y t a b r : ℝ}
    (h : HasExactInstance k N B x y t a b r) : HasOperationalInstance k N B x y t a b := by
  obtain ⟨S, A, iS, dS, iA, ok, h1, ⟨hF, hP, hJ, hR, _, hE⟩, _⟩ := h
  have dA : DecidableEq A := fun i j => Classical.propDecidable (i = j)
  have j1 : IsMinRate (ObservedJoint k ok t) a :=
    min_rate_transfer (fun q => joint_operational_iff ok t q) hJ
  have j2 : IsMinRate (ObservedRefit k ok y t) b :=
    min_rate_transfer (fun q => refit_operational_iff ok y t q) hR
  have j3 : IsMinRate (ObservedRefit k ok (y - a) t) a :=
    min_rate_transfer (fun q => refit_operational_iff ok (y - a) t q) hE
  exact ⟨S, A, iS, dS, iA, ok, h1, hF, hP, j1, j2, j3⟩

/-- Final statement for explicit randomized procedures under identical free observation laws.
    For every k at least 2 the operational refitting ratio has supremum
    1/(1-(1-1/k)^(k-1)), no finite instance attains it, and a ternary instance with 153090
    states and 27 actions raises the minimal purchase probability from 1/10 to 1/7. -/
theorem k_answer_refit_operational_certificate :
    (∀ k : ℕ, 2 ≤ k →
      IsUnattainedSup (IsOperationalRatio k)
        (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) ∧
      HasOperationalInstance 3 153090 27 (1 / 3) (4 / 5) (2 / 5) (1 / 10) (1 / 7) :=
  ⟨fun k hk => sup_transfer (fun r => operational_ratio_iff k r) (sharp_frontier hk).1,
    exact_instance_operational k_answer_refit_reduced_certificate.2⟩

end KAnswerRefit

namespace KAnswerRefit

/- Existence of the optimal values and attainment of the three minimal purchase rates for an
   arbitrary finite instance. Every feasible set is a closed subset of a unit cube, and the
   objective is continuous on it. -/

/-- Local form of the deprecated set constructor, in the style of the local if_pos and if_neg.
    It keeps deprecation warnings from hiding later compiler errors. -/
abbrev setOf {X : Type} (p : X → Prop) : Set X := Set.ofPred p

/- Closed sets and continuous coordinates. -/

theorem closed_and {X : Type} [TopologicalSpace X] {p q : X → Prop}
    (hp : IsClosed (setOf (fun z : X => p z))) (hq : IsClosed (setOf (fun z : X => q z))) :
    IsClosed (setOf (fun z : X => p z ∧ q z)) := by
  have h := IsClosed.inter hp hq
  exact h

theorem closed_forall {X I : Type} [TopologicalSpace X] {p : I → X → Prop}
    (h : ∀ i : I, IsClosed (setOf (fun z : X => p i z))) :
    IsClosed (setOf (fun z : X => ∀ i : I, p i z)) := by
  have h2 : IsClosed (Set.iInter (fun i : I => setOf (fun w : X => p i w))) :=
    isClosed_iInter h
  have h3 : ∀ z : X, z ∈ Set.iInter (fun i : I => setOf (fun w : X => p i w)) →
      ∀ i : I, p i z := fun z hz i => Set.mem_iInter.mp hz i
  have h4 : ∀ z : X, (∀ i : I, p i z) →
      z ∈ Set.iInter (fun i : I => setOf (fun w : X => p i w)) :=
    fun z hz => Set.mem_iInter.mpr (fun i => hz i)
  have e : Set.iInter (fun i : I => setOf (fun w : X => p i w)) =
      setOf (fun z : X => ∀ i : I, p i z) :=
    Set.ext (fun z => Iff.intro (h3 z) (h4 z))
  rw [← e]
  exact h2

theorem coord_continuous {J : Type} (j : J) : Continuous (fun z : J → ℝ => z j) := by
  first
    | exact continuous_apply j
    | exact continuous_pi_iff.mp continuous_id j

/- Pointwise forms of the continuity rules for real functions. -/

theorem add_continuous {X : Type} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun z : X => f z + g z) := by
  have h := Continuous.add hf hg
  exact h

theorem mul_continuous {X : Type} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun z : X => f z * g z) := by
  have h := Continuous.mul hf hg
  exact h

theorem sub_continuous {X : Type} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun z : X => f z - g z) := by
  have h := Continuous.sub hf hg
  exact h

theorem neg_continuous {X : Type} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun z : X => -(f z)) := by
  have h := Continuous.neg hf
  exact h

/-- A finite sum of continuous real functions is continuous. -/
theorem finite_sum_continuous {X I : Type} [TopologicalSpace X] [Fintype I] (F : I → X → ℝ)
    (hF : ∀ i : I, Continuous (F i)) : Continuous (fun z : X => ∑ i : I, F i z) := by
  first
    | exact continuous_finset_sum Finset.univ (fun i _ => hF i)
    | exact continuous_finsetSum Finset.univ (fun i _ => hF i)
    | have h : Continuous (Finset.sum Finset.univ F) :=
        Finset.sum_induction F (fun u : X → ℝ => Continuous u)
          (fun a b ha hb => Continuous.add ha hb)
          (continuous_const : Continuous (fun _ : X => (0 : ℝ))) (fun i _ => hF i)
      have e : (fun z : X => ∑ i : I, F i z) = Finset.sum Finset.univ F :=
        funext (fun z => (Finset.sum_apply z Finset.univ F).symm)
      rw [e]
      exact h

/- Closed comparison sets of continuous real functions. -/

theorem closed_le {X : Type} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : IsClosed (setOf (fun z : X => f z ≤ g z)) := by
  have h := isClosed_le hf hg
  exact h

theorem closed_eq {X : Type} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : IsClosed (setOf (fun z : X => f z = g z)) := by
  have h := isClosed_eq hf hg
  exact h

theorem weight_continuous {J I : Type} [Fintype I] (g : I → J) (F : I → ℝ) :
    Continuous (fun z : J → ℝ => ∑ i : I, z (g i) * F i) := by
  have h : ∀ i : I, Continuous (fun z : J → ℝ => z (g i) * F i) :=
    fun i => mul_continuous (coord_continuous (g i)) continuous_const
  exact finite_sum_continuous (fun (i : I) (z : J → ℝ) => z (g i) * F i) h

theorem sum_continuous {J I : Type} [Fintype I] (g : I → J) :
    Continuous (fun z : J → ℝ => ∑ i : I, z (g i)) := by
  have h : ∀ i : I, Continuous (fun z : J → ℝ => z (g i)) :=
    fun i => coord_continuous (g i)
  exact finite_sum_continuous (fun (i : I) (z : J → ℝ) => z (g i)) h

/-- A continuous objective attains its minimum on a nonempty closed subset of the unit
    cube. -/
theorem finite_min {J : Type} (P : (J → ℝ) → Prop) (f : (J → ℝ) → ℝ)
    (hP : IsClosed (setOf (fun z : J → ℝ => P z))) (hf : Continuous f)
    (hbox : ∀ z : J → ℝ, P z → ∀ j : J, 0 ≤ z j ∧ z j ≤ 1)
    (hne : ∃ z : J → ℝ, P z) :
    ∃ z : J → ℝ, P z ∧ ∀ u : J → ℝ, P u → f z ≤ f u := by
  have hcube : IsCompact (Set.pi Set.univ (fun _ : J => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : ∀ z : J → ℝ, z ∈ setOf (fun z : J → ℝ => P z) →
      z ∈ Set.pi Set.univ (fun _ : J => Set.Icc (0 : ℝ) 1) := by
    intro z hz
    have hz1 : P z := hz
    first
      | exact Set.mem_univ_pi.mpr (fun j => Set.mem_Icc.mpr (hbox z hz1 j))
      | exact fun j _ => hbox z hz1 j
  have hcomp : IsCompact (setOf (fun z : J → ℝ => P z)) :=
    by
      first
        | exact IsCompact.of_isClosed_subset hcube hP (fun z hz => hsub z hz)
        | exact IsCompact.of_isClosed_subset hcube hP (Set.subset_def.mpr hsub)
  obtain ⟨z0, hz0⟩ := hne
  have hnon : Set.Nonempty (setOf (fun z : J → ℝ => P z)) := ⟨z0, hz0⟩
  obtain ⟨z, hz, hmin⟩ := IsCompact.exists_isMinOn hcomp hnon (Continuous.continuousOn hf)
  have hz1 : P z := hz
  refine ⟨z, hz1, ?_⟩
  intro u hu
  first
    | exact isMinOn_iff.mp hmin u hu
    | exact hmin hu

/-- Attainment of a least rate whose feasible points form a closed subset of the cube. -/
theorem min_rate_exists {J : Type} (R : ℝ → Prop) (P : (J → ℝ) → Prop) (f : (J → ℝ) → ℝ)
    (hP : IsClosed (setOf (fun z : J → ℝ => P z))) (hf : Continuous f)
    (hbox : ∀ z : J → ℝ, P z → ∀ j : J, 0 ≤ z j ∧ z j ≤ 1)
    (hto : ∀ z : J → ℝ, P z → R (f z))
    (hfrom : ∀ q : ℝ, R q → ∃ z : J → ℝ, P z ∧ f z = q) (hne : ∃ q : ℝ, R q) :
    ∃ q : ℝ, IsMinRate R q := by
  obtain ⟨q0, hq0⟩ := hne
  obtain ⟨z0, hz0, _⟩ := hfrom q0 hq0
  obtain ⟨z, hz, hmin⟩ := finite_min P f hP hf hbox ⟨z0, hz0⟩
  refine ⟨f z, hto z hz, ?_⟩
  intro r hr
  obtain ⟨u, hu, hur⟩ := hfrom r hr
  have h := hmin u hu
  rw [hur] at h
  exact h

/- Elementary facts on finite lotteries. -/

theorem weight_le_sum {I : Type} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (i : I) :
    w i ≤ ∑ j : I, w j :=
  Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)

theorem lottery_weight_le {I : Type} [Fintype I] {w : I → ℝ} (hw : IsLottery w) (i : I) :
    w i ≤ 1 := by
  have h : w i ≤ ∑ j : I, w j := weight_le_sum hw.1 i
  have h2 : ∑ j : I, w j = 1 := hw.2
  linarith

theorem point_lottery {I : Type} [Fintype I] [DecidableEq I] (i0 : I) :
    IsLottery (fun i : I => if i0 = i then (1 : ℝ) else 0) := by
  have h := (one_test (fun i : I => if i0 = i then (1 : ℝ) else 0)).symm.trans
    (point_sum i0 (fun _ : I => (1 : ℝ)))
  exact ⟨fun i => ind_nonneg, h⟩

theorem lottery_exists (I : Type) [Fintype I] [Nonempty I] :
    ∃ p : I → ℝ, IsLottery p := by
  obtain ⟨i0⟩ := (inferInstance : Nonempty I)
  exact ⟨_, @point_lottery I _ (fun a b => Classical.propDecidable (a = b)) i0⟩

theorem nonneg_closed {J I : Type} (g : I → J) :
    IsClosed (setOf (fun z : J → ℝ => ∀ i : I, 0 ≤ z (g i))) :=
  closed_forall (fun i : I => closed_le continuous_const (coord_continuous (g i)))

theorem lottery_closed {J I : Type} [Fintype I] (g : I → J) :
    IsClosed (setOf (fun z : J → ℝ => IsLottery (fun i : I => z (g i)))) := by
  have h1 := nonneg_closed g
  have h2 : IsClosed (setOf (fun z : J → ℝ => (∑ i : I, z (g i)) = 1)) :=
    closed_eq (sum_continuous g) continuous_const
  have h := closed_and h1 h2
  exact h

/- Existence of max-min values. The last coordinate of a point carries the guarantee. -/

def ValuePoint {S I : Type} [Fintype I] (F : S → I → ℝ) (z : Option I → ℝ) : Prop :=
  IsLottery (fun i : I => z (some i)) ∧ 0 ≤ z none ∧
    ∀ s : S, z none ≤ ∑ i : I, z (some i) * F s i

theorem value_point_closed {S I : Type} [Fintype I] (F : S → I → ℝ) :
    IsClosed (setOf (fun z : Option I → ℝ => ValuePoint F z)) := by
  have h1 : IsClosed (setOf (fun z : Option I → ℝ => IsLottery (fun i : I => z (some i)))) :=
    lottery_closed (fun i : I => some i)
  have h2 : IsClosed (setOf (fun z : Option I → ℝ => 0 ≤ z none)) :=
    closed_le continuous_const (coord_continuous (none : Option I))
  have h3 : IsClosed (setOf (fun z : Option I → ℝ =>
      ∀ s : S, z none ≤ ∑ i : I, z (some i) * F s i)) :=
    closed_forall (fun s : S => closed_le (coord_continuous (none : Option I))
      (weight_continuous (fun i : I => some i) (F s)))
  have h := closed_and h1 (closed_and h2 h3)
  exact h

/-- The worst-state guarantee of a finite lottery has an attained maximum. -/
theorem maxmin_exists {S I : Type} [Fintype S] [Nonempty S] [Fintype I] [Nonempty I]
    (F : S → I → ℝ) (h0 : ∀ (s : S) (i : I), 0 ≤ F s i)
    (h1 : ∀ (s : S) (i : I), F s i ≤ 1) :
    ∃ x : ℝ, (∃ p : I → ℝ, IsLottery p ∧ ∀ s : S, x ≤ ∑ i : I, p i * F s i) ∧
      ∀ p : I → ℝ, IsLottery p → ∃ s : S, (∑ i : I, p i * F s i) ≤ x := by
  have hpos : ∀ p : I → ℝ, IsLottery p → ∀ s : S, 0 ≤ ∑ i : I, p i * F s i :=
    fun p hp s => Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (h0 s i))
  have hbox : ∀ z : Option I → ℝ, ValuePoint F z →
      ∀ j : Option I, 0 ≤ z j ∧ z j ≤ 1 := by
    intro z hz j
    obtain ⟨hlot, hval, hcov⟩ := hz
    obtain ⟨s0⟩ := (inferInstance : Nonempty S)
    have hle : (∑ i : I, z (some i) * F s0 i) ≤ 1 := mass_le_one hlot (F s0) (h1 s0)
    cases j with
    | none => exact ⟨hval, le_trans (hcov s0) hle⟩
    | some i => exact ⟨hlot.1 i, lottery_weight_le hlot i⟩
  have hcont : Continuous (fun z : Option I → ℝ => -(z none)) := by
    exact neg_continuous (coord_continuous (none : Option I))
  have hne : ∃ z : Option I → ℝ, ValuePoint F z := by
    obtain ⟨p, hp⟩ := lottery_exists I
    exact ⟨fun o : Option I => Option.elim o (0 : ℝ) p, hp, le_refl (0 : ℝ), hpos p hp⟩
  obtain ⟨z, hz, hmin⟩ := finite_min (fun z : Option I → ℝ => ValuePoint F z)
    (fun z : Option I → ℝ => -(z none)) (value_point_closed F) hcont hbox hne
  have hz1 : ValuePoint F z := hz
  refine ⟨z none, ⟨fun i : I => z (some i), hz1.1, hz1.2.2⟩, ?_⟩
  intro p hp
  obtain ⟨s0, _, hs0⟩ := Finset.exists_min_image Finset.univ
    (fun s : S => ∑ i : I, p i * F s i) Finset.univ_nonempty
  have hpt : ValuePoint F (fun o : Option I => Option.elim o (∑ i : I, p i * F s0 i) p) :=
    ⟨hp, hpos p hp s0, fun s => hs0 s (Finset.mem_univ s)⟩
  have h : -(z none) ≤ -(∑ i : I, p i * F s0 i) :=
    hmin (fun o : Option I => Option.elim o (∑ i : I, p i * F s0 i) p) hpt
  exact ⟨s0, by linarith⟩

/-- Every finite instance has an optimal unassisted value. -/
theorem free_value_exists {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (ok : S → A → Bool) : ∃ x : ℝ, IsFreeValue ok x := by
  obtain ⟨x, hx⟩ := maxmin_exists (fun (s : S) (a : A) => hit ok s a)
    (fun s a => hit_nonneg ok s a) (fun s a => hit_le_one ok s a)
  exact ⟨x, hx⟩

/-- Every finite instance has an optimal full-purchase value. -/
theorem paid_value_exists {S A : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    [Nonempty A] {k : ℕ} (hk : 0 < k) (ok : S → A → Bool) :
    ∃ y : ℝ, IsPaidValue k ok y := by
  have hP : Nonempty (Paid S A k) := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(fun _ => ⟨0, hk⟩, fun _ => a)⟩
  obtain ⟨y, hy⟩ := maxmin_exists (fun (s : S) (c : Paid S A k) => paidHit ok s c)
    (fun s c => hit_nonneg ok s (c.2 (c.1 s))) (fun s c => hit_le_one ok s (c.2 (c.1 s)))
  exact ⟨y, hy⟩

theorem free_value_le {S A : Type} [Fintype A] (ok : S → A → Bool) {x z : ℝ}
    (hx : IsFreeValue ok x) (hz : IsFreeValue ok z) : x ≤ z := by
  obtain ⟨⟨p, hp, h1⟩, _⟩ := hx
  obtain ⟨_, h2⟩ := hz
  obtain ⟨s, h3⟩ := h2 p hp
  exact le_trans (h1 s) h3

theorem paid_value_le {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y z : ℝ} (hy : IsPaidValue k ok y) (hz : IsPaidValue k ok z) :
    y ≤ z := by
  obtain ⟨⟨m, hm, h1⟩, _⟩ := hy
  obtain ⟨_, h2⟩ := hz
  obtain ⟨s, h3⟩ := h2 m hm
  exact le_trans (h1 s) h3

/- Continuity of the success functionals in selected coordinates. -/

theorem free_success_continuous {S A J : Type} [Fintype A] (ok : S → A → Bool) (g : A → J)
    (s : S) : Continuous (fun z : J → ℝ => freeSuccess ok (fun a : A => z (g a)) s) := by
  have h := weight_continuous g (fun a : A => hit ok s a)
  exact h

theorem paid_success_continuous {S A J : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (g : Paid S A k → J) (s : S) :
    Continuous (fun z : J → ℝ => paidSuccess ok (fun c : Paid S A k => z (g c)) s) := by
  have h := weight_continuous g (fun c : Paid S A k => paidHit ok s c)
  exact h

theorem question_mass_continuous {S A J : Type} [Fintype A] {k : ℕ} (g : Paid S A k → J)
    (f : S → Fin k) :
    Continuous (fun z : J → ℝ => questionMass (fun c : Paid S A k => z (g c)) f) := by
  have h := sum_continuous (fun d : Fin k → A => g (f, d))
  exact h

theorem free_floor_closed {S A J : Type} [Fintype A] (ok : S → A → Bool) (x : ℝ)
    (g : A → J) :
    IsClosed (setOf (fun z : J → ℝ =>
      ∀ s : S, x ≤ freeSuccess ok (fun a : A => z (g a)) s)) :=
  closed_forall (fun s : S =>
    closed_le continuous_const (free_success_continuous ok g s))

theorem paid_floor_closed {S A J : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (y : ℝ) (g : Paid S A k → J) :
    IsClosed (setOf (fun z : J → ℝ =>
      ∀ s : S, y ≤ paidSuccess ok (fun c : Paid S A k => z (g c)) s)) :=
  closed_forall (fun s : S =>
    closed_le continuous_const (paid_success_continuous ok g s))

theorem question_closed {S A J : Type} [Fintype A] {k : ℕ} (g h : Paid S A k → J) :
    IsClosed (setOf (fun z : J → ℝ => ∀ f : S → Fin k,
      questionMass (fun c : Paid S A k => z (g c)) f ≤
        questionMass (fun c : Paid S A k => z (h c)) f)) :=
  closed_forall (fun f : S → Fin k =>
    closed_le (question_mass_continuous g f) (question_mass_continuous h f))

theorem mix_floor_closed {S A J : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (t : ℝ) (j : J) (g : A → J) (h : Paid S A k → J) :
    IsClosed (setOf (fun z : J → ℝ => ∀ s : S,
      t ≤ (1 - z j) * freeSuccess ok (fun a : A => z (g a)) s +
        z j * paidSuccess ok (fun c : Paid S A k => z (h c)) s)) := by
  have h3 : Continuous (fun z : J → ℝ => z j) := coord_continuous j
  have h4 : Continuous (fun z : J → ℝ => 1 - z j) :=
    sub_continuous continuous_const h3
  exact closed_forall (fun s : S => closed_le continuous_const
    (add_continuous (mul_continuous h4 (free_success_continuous ok g s))
      (mul_continuous h3 (paid_success_continuous ok h s))))

theorem policy_closed {S A J : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (t : ℝ) (g : A → J) (h : Paid S A k → J) :
    IsClosed (setOf (fun z : J → ℝ => IsPolicy ok t (∑ c : Paid S A k, z (h c))
      (fun a : A => z (g a)) (fun c : Paid S A k => z (h c)))) := by
  have h1 := nonneg_closed g
  have h2 := nonneg_closed h
  have h3 : IsClosed (setOf (fun z : J → ℝ =>
      (∑ a : A, z (g a)) + (∑ c : Paid S A k, z (h c)) = 1)) :=
    closed_eq (add_continuous (sum_continuous g) (sum_continuous h)) continuous_const
  have h4 : IsClosed (setOf (fun z : J → ℝ =>
      (∑ c : Paid S A k, z (h c)) = (∑ c : Paid S A k, z (h c)))) :=
    closed_eq (sum_continuous h) (sum_continuous h)
  have h5 : IsClosed (setOf (fun z : J → ℝ => ∀ s : S,
      t ≤ freeSuccess ok (fun a : A => z (g a)) s +
        paidSuccess ok (fun c : Paid S A k => z (h c)) s)) :=
    closed_forall (fun s : S => closed_le continuous_const
      (add_continuous (free_success_continuous ok g s) (paid_success_continuous ok h s)))
  have h6 := closed_and h1 (closed_and h2 (closed_and h3 (closed_and h4 h5)))
  exact h6

theorem policy_box {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    {ok : S → A → Bool} {t q : ℝ} {u : A → ℝ} {v : Paid S A k → ℝ}
    (h : IsPolicy ok t q u v) :
    (∀ a : A, 0 ≤ u a ∧ u a ≤ 1) ∧ ∀ c : Paid S A k, 0 ≤ v c ∧ v c ≤ 1 := by
  have hu : 0 ≤ ∑ a : A, u a := Finset.sum_nonneg (fun a _ => h.free_nonneg a)
  have hv : 0 ≤ ∑ c : Paid S A k, v c := Finset.sum_nonneg (fun c _ => h.paid_nonneg c)
  have ht : (∑ a : A, u a) + (∑ c : Paid S A k, v c) = 1 := h.total
  have ha : ∀ a : A, u a ≤ ∑ b : A, u b := fun a => weight_le_sum h.free_nonneg a
  have hc : ∀ c : Paid S A k, v c ≤ ∑ b : Paid S A k, v b :=
    fun c => weight_le_sum h.paid_nonneg c
  exact ⟨fun a => ⟨h.free_nonneg a, by linarith [ha a]⟩,
    fun c => ⟨h.paid_nonneg c, by linarith [hc c]⟩⟩

/- Attainment of the joint minimum. -/

def JointPoint {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (t : ℝ) (z : Sum A (Paid S A k) → ℝ) : Prop :=
  IsPolicy ok t (∑ c : Paid S A k, z (Sum.inr c)) (fun a : A => z (Sum.inl a))
    (fun c : Paid S A k => z (Sum.inr c))

theorem joint_point_closed {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (t : ℝ) :
    IsClosed (setOf (fun z : Sum A (Paid S A k) → ℝ => JointPoint k ok t z)) := by
  have h := policy_closed ok t (fun a : A => (Sum.inl a : Sum A (Paid S A k)))
    (fun c : Paid S A k => (Sum.inr c : Sum A (Paid S A k)))
  exact h

/-- A feasible target has an attained least joint purchase rate. -/
theorem joint_min_exists {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {t : ℝ} (hne : ∃ q : ℝ, JointRate k ok t q) :
    ∃ q : ℝ, IsMinRate (JointRate k ok t) q := by
  have hcont : Continuous (fun z : Sum A (Paid S A k) → ℝ =>
      ∑ c : Paid S A k, z (Sum.inr c)) :=
    sum_continuous (fun c : Paid S A k => (Sum.inr c : Sum A (Paid S A k)))
  have hto : ∀ z : Sum A (Paid S A k) → ℝ, JointPoint k ok t z →
      JointRate k ok t (∑ c : Paid S A k, z (Sum.inr c)) :=
    fun z hz => ⟨fun a : A => z (Sum.inl a), fun c : Paid S A k => z (Sum.inr c), hz⟩
  have hfrom : ∀ q : ℝ, JointRate k ok t q → ∃ z : Sum A (Paid S A k) → ℝ,
      JointPoint k ok t z ∧ (∑ c : Paid S A k, z (Sum.inr c)) = q := by
    intro q hq
    obtain ⟨u, v, hp⟩ := hq
    have hp2 : IsPolicy ok t (∑ c : Paid S A k, v c) u v :=
      ⟨hp.free_nonneg, hp.paid_nonneg, hp.total, rfl, hp.guarantee⟩
    exact ⟨Sum.elim u v, hp2, hp.rate⟩
  have hbox : ∀ z : Sum A (Paid S A k) → ℝ, JointPoint k ok t z →
      ∀ j : Sum A (Paid S A k), 0 ≤ z j ∧ z j ≤ 1 := by
    intro z hz j
    have hp : IsPolicy ok t (∑ c : Paid S A k, z (Sum.inr c)) (fun a : A => z (Sum.inl a))
      (fun c : Paid S A k => z (Sum.inr c)) := hz
    have hb := policy_box hp
    cases j with
    | inl a => exact hb.1 a
    | inr c => exact hb.2 c
  exact min_rate_exists (JointRate k ok t)
    (fun z : Sum A (Paid S A k) → ℝ => JointPoint k ok t z)
    (fun z : Sum A (Paid S A k) → ℝ => ∑ c : Paid S A k, z (Sum.inr c))
    (joint_point_closed ok t) hcont hbox hto hfrom hne

/- Attainment of the refitted minimum. The full-purchase optimum is an explicit variable. -/

def RefitPoint {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (y t : ℝ) (z : Sum (Paid S A k) (Sum A (Paid S A k)) → ℝ) : Prop :=
  IsLottery (fun c : Paid S A k => z (Sum.inl c)) ∧
    (∀ s : S, y ≤ paidSuccess ok (fun c : Paid S A k => z (Sum.inl c)) s) ∧
    (∀ f : S → Fin k, questionMass (fun c : Paid S A k => z (Sum.inr (Sum.inr c))) f ≤
      questionMass (fun c : Paid S A k => z (Sum.inl c)) f) ∧
    IsPolicy ok t (∑ c : Paid S A k, z (Sum.inr (Sum.inr c)))
      (fun a : A => z (Sum.inr (Sum.inl a))) (fun c : Paid S A k => z (Sum.inr (Sum.inr c)))

theorem refit_point_closed {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (y t : ℝ) :
    IsClosed (setOf (fun z : Sum (Paid S A k) (Sum A (Paid S A k)) → ℝ =>
      RefitPoint k ok y t z)) := by
  have h1 := lottery_closed (fun c : Paid S A k =>
    (Sum.inl c : Sum (Paid S A k) (Sum A (Paid S A k))))
  have h2 := paid_floor_closed ok y (fun c : Paid S A k =>
    (Sum.inl c : Sum (Paid S A k) (Sum A (Paid S A k))))
  have h3 := question_closed
    (fun c : Paid S A k => (Sum.inr (Sum.inr c) : Sum (Paid S A k) (Sum A (Paid S A k))))
    (fun c : Paid S A k => (Sum.inl c : Sum (Paid S A k) (Sum A (Paid S A k))))
  have h4 := policy_closed ok t
    (fun a : A => (Sum.inr (Sum.inl a) : Sum (Paid S A k) (Sum A (Paid S A k))))
    (fun c : Paid S A k => (Sum.inr (Sum.inr c) : Sum (Paid S A k) (Sum A (Paid S A k))))
  have h := closed_and h1 (closed_and h2 (closed_and h3 h4))
  exact h

/-- A feasible target has an attained least refitted purchase rate. -/
theorem refit_min_exists {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y t : ℝ} (hne : ∃ q : ℝ, RefitRate k ok y t q) :
    ∃ q : ℝ, IsMinRate (RefitRate k ok y t) q := by
  have hcont : Continuous (fun z : Sum (Paid S A k) (Sum A (Paid S A k)) → ℝ =>
      ∑ c : Paid S A k, z (Sum.inr (Sum.inr c))) :=
    sum_continuous (fun c : Paid S A k =>
      (Sum.inr (Sum.inr c) : Sum (Paid S A k) (Sum A (Paid S A k))))
  have hto : ∀ z : Sum (Paid S A k) (Sum A (Paid S A k)) → ℝ, RefitPoint k ok y t z →
      RefitRate k ok y t (∑ c : Paid S A k, z (Sum.inr (Sum.inr c))) :=
    fun z hz => ⟨fun c : Paid S A k => z (Sum.inl c), fun a : A => z (Sum.inr (Sum.inl a)),
      fun c : Paid S A k => z (Sum.inr (Sum.inr c)), hz⟩
  have hfrom : ∀ q : ℝ, RefitRate k ok y t q →
      ∃ z : Sum (Paid S A k) (Sum A (Paid S A k)) → ℝ,
        RefitPoint k ok y t z ∧ (∑ c : Paid S A k, z (Sum.inr (Sum.inr c))) = q := by
    intro q hq
    obtain ⟨m, u, v, hm, hy, hd, hp⟩ := hq
    have hp2 : IsPolicy ok t (∑ c : Paid S A k, v c) u v :=
      ⟨hp.free_nonneg, hp.paid_nonneg, hp.total, rfl, hp.guarantee⟩
    exact ⟨Sum.elim m (Sum.elim u v), ⟨hm, hy, hd, hp2⟩, hp.rate⟩
  have hbox : ∀ z : Sum (Paid S A k) (Sum A (Paid S A k)) → ℝ, RefitPoint k ok y t z →
      ∀ j : Sum (Paid S A k) (Sum A (Paid S A k)), 0 ≤ z j ∧ z j ≤ 1 := by
    intro z hz j
    obtain ⟨hm, _, _, hp⟩ := hz
    have hb := policy_box hp
    cases j with
    | inl c => exact ⟨hm.1 c, lottery_weight_le hm c⟩
    | inr i =>
      cases i with
      | inl a => exact hb.1 a
      | inr c => exact hb.2 c
  exact min_rate_exists (RefitRate k ok y t)
    (fun z : Sum (Paid S A k) (Sum A (Paid S A k)) → ℝ => RefitPoint k ok y t z)
    (fun z : Sum (Paid S A k) (Sum A (Paid S A k)) → ℝ =>
      ∑ c : Paid S A k, z (Sum.inr (Sum.inr c)))
    (refit_point_closed ok y t) hcont hbox hto hfrom hne

/- Attainment of the minimum with separately minimax branches. The purchase probability is a
   coordinate, so the guarantee is a continuous but bilinear constraint. -/

def SeparatePoint {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (x y t : ℝ) (z : Option (Sum A (Paid S A k)) → ℝ) : Prop :=
  0 ≤ z none ∧ z none ≤ 1 ∧ IsLottery (fun a : A => z (some (Sum.inl a))) ∧
    IsLottery (fun c : Paid S A k => z (some (Sum.inr c))) ∧
    (∀ s : S, x ≤ freeSuccess ok (fun a : A => z (some (Sum.inl a))) s) ∧
    (∀ s : S, y ≤ paidSuccess ok (fun c : Paid S A k => z (some (Sum.inr c))) s) ∧
    ∀ s : S, t ≤ (1 - z none) * freeSuccess ok (fun a : A => z (some (Sum.inl a))) s +
      z none * paidSuccess ok (fun c : Paid S A k => z (some (Sum.inr c))) s

theorem separate_point_closed {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (x y t : ℝ) :
    IsClosed (setOf (fun z : Option (Sum A (Paid S A k)) → ℝ =>
      SeparatePoint k ok x y t z)) := by
  have h1 : IsClosed (setOf (fun z : Option (Sum A (Paid S A k)) → ℝ => 0 ≤ z none)) :=
    closed_le continuous_const (coord_continuous (none : Option (Sum A (Paid S A k))))
  have h2 : IsClosed (setOf (fun z : Option (Sum A (Paid S A k)) → ℝ => z none ≤ 1)) :=
    closed_le (coord_continuous (none : Option (Sum A (Paid S A k)))) continuous_const
  have h3 := lottery_closed (fun a : A =>
    (some (Sum.inl a) : Option (Sum A (Paid S A k))))
  have h4 := lottery_closed (fun c : Paid S A k =>
    (some (Sum.inr c) : Option (Sum A (Paid S A k))))
  have h5 := free_floor_closed ok x (fun a : A =>
    (some (Sum.inl a) : Option (Sum A (Paid S A k))))
  have h6 := paid_floor_closed ok y (fun c : Paid S A k =>
    (some (Sum.inr c) : Option (Sum A (Paid S A k))))
  have h7 := mix_floor_closed ok t (none : Option (Sum A (Paid S A k)))
    (fun a : A => (some (Sum.inl a) : Option (Sum A (Paid S A k))))
    (fun c : Paid S A k => (some (Sum.inr c) : Option (Sum A (Paid S A k))))
  have h := closed_and h1 (closed_and h2 (closed_and h3 (closed_and h4
    (closed_and h5 (closed_and h6 h7)))))
  exact h

/-- A feasible target has an attained least rate with separately minimax branches. -/
theorem separate_min_exists {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {x y t : ℝ} (hne : ∃ q : ℝ, SeparateRate k ok x y t q) :
    ∃ q : ℝ, IsMinRate (SeparateRate k ok x y t) q := by
  have hto : ∀ z : Option (Sum A (Paid S A k)) → ℝ, SeparatePoint k ok x y t z →
      SeparateRate k ok x y t (z none) :=
    fun z hz => ⟨fun a : A => z (some (Sum.inl a)),
      fun c : Paid S A k => z (some (Sum.inr c)), hz⟩
  have hfrom : ∀ q : ℝ, SeparateRate k ok x y t q →
      ∃ z : Option (Sum A (Paid S A k)) → ℝ, SeparatePoint k ok x y t z ∧ z none = q := by
    intro q hq
    obtain ⟨p, m, h⟩ := hq
    exact ⟨fun o : Option (Sum A (Paid S A k)) => Option.elim o q (Sum.elim p m), h, rfl⟩
  have hbox : ∀ z : Option (Sum A (Paid S A k)) → ℝ, SeparatePoint k ok x y t z →
      ∀ j : Option (Sum A (Paid S A k)), 0 ≤ z j ∧ z j ≤ 1 := by
    intro z hz j
    obtain ⟨h0, h1, hp, hm, _⟩ := hz
    cases j with
    | none => exact ⟨h0, h1⟩
    | some i =>
      cases i with
      | inl a => exact ⟨hp.1 a, lottery_weight_le hp a⟩
      | inr c => exact ⟨hm.1 c, lottery_weight_le hm c⟩
  exact min_rate_exists (SeparateRate k ok x y t)
    (fun z : Option (Sum A (Paid S A k)) → ℝ => SeparatePoint k ok x y t z)
    (fun z : Option (Sum A (Paid S A k)) → ℝ => z none)
    (separate_point_closed ok x y t)
    (coord_continuous (none : Option (Sum A (Paid S A k)))) hbox hto hfrom hne

/- Assembly for an arbitrary finite instance. -/

/-- a, b and c are the attained joint, refitted and separate minima, a and b are also the
    attained minima of the operational procedures, and both ratios lie strictly below the
    sharp constant. -/
def AttainedRates {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (x y t a b c : ℝ) : Prop :=
  (IsMinRate (JointRate k ok t) a ∧ IsMinRate (RefitRate k ok y t) b ∧
      IsMinRate (SeparateRate k ok x y t) c) ∧
    (IsMinRate (ObservedJoint k ok t) a ∧ IsMinRate (ObservedRefit k ok y t) b) ∧
    (0 < a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ (t - x) / (y - x)) ∧
    b / a < 1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)) ∧
    c / a < 1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))

/-- All three minimal purchase rates are attained for every target in (x, y]. -/
theorem finite_rates_attained {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) {x y t : ℝ}
    (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y) (hxt : x < t) (hty : t ≤ y) :
    ∃ a b c : ℝ, AttainedRates k ok x y t a b c := by
  have hS : SeparateRate k ok x y t ((t - x) / (y - x)) := separate_exists ok hx hy hxt hty
  have hR : RefitRate k ok y t ((t - x) / (y - x)) := refit_of_separate ok hS
  have hJ : JointRate k ok t ((t - x) / (y - x)) := joint_of_refit ok hR
  obtain ⟨a, ha⟩ := joint_min_exists ok ⟨(t - x) / (y - x), hJ⟩
  obtain ⟨b, hb⟩ := refit_min_exists ok ⟨(t - x) / (y - x), hR⟩
  obtain ⟨c, hc⟩ := separate_min_exists ok ⟨(t - x) / (y - x), hS⟩
  obtain ⟨e1, e2, e3⟩ := exact_infima ok ha hb hc
  have hu := strict_universal_bound hk ok hx hy hxt hty
  rw [e1, e2, e3] at hu
  have oa : IsMinRate (ObservedJoint k ok t) a :=
    min_rate_transfer (fun q : ℝ => joint_operational_iff ok t q) ha
  have ob : IsMinRate (ObservedRefit k ok y t) b :=
    min_rate_transfer (fun q : ℝ => refit_operational_iff ok y t q) hb
  have hcS : c ≤ (t - x) / (y - x) := hc.2 ((t - x) / (y - x)) hS
  exact ⟨a, b, c, ⟨ha, hb, hc⟩, ⟨oa, ob⟩, ⟨hu.2.2.1, hu.1, hu.2.1, hcS⟩,
    hu.2.2.2.1, hu.2.2.2.2⟩

/-- Every finite instance with at least one state and one action has unique optimal values,
    and all minimal rates are attained for every admissible target. -/
theorem finite_instance_complete {S A : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) :
    ∃ x y : ℝ, (IsFreeValue ok x ∧ ∀ z : ℝ, IsFreeValue ok z → z = x) ∧
      (IsPaidValue k ok y ∧ ∀ z : ℝ, IsPaidValue k ok z → z = y) ∧
      ∀ t : ℝ, x < t → t ≤ y → ∃ a b c : ℝ, AttainedRates k ok x y t a b c := by
  have hk0 : 0 < k := by omega
  obtain ⟨x, hx⟩ := free_value_exists ok
  obtain ⟨y, hy⟩ := paid_value_exists hk0 ok
  refine ⟨x, y,
    ⟨hx, fun z hz => le_antisymm (free_value_le ok hz hx) (free_value_le ok hx hz)⟩,
    ⟨hy, fun z hz => le_antisymm (paid_value_le ok hz hy) (paid_value_le ok hy hz)⟩, ?_⟩
  intro t hxt hty
  exact finite_rates_attained hk ok hx hy hxt hty

/- The frontier over ratios of attained operational minima, without any infimum convention. -/

/-- r is the ratio of the attained operational refitting and joint minima of some finite
    instance with target t in (x, y]. -/
def IsAttainedRatio (k : ℕ) (r : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (_dA : DecidableEq A) (ok : S → A → Bool) (x y t a b : ℝ),
    IsFreeValue ok x ∧ IsPaidValue k ok y ∧ x < t ∧ t ≤ y ∧
      IsMinRate (ObservedJoint k ok t) a ∧ IsMinRate (ObservedRefit k ok y t) b ∧ r = b / a

theorem attained_ratio_mem {S A : Type} [iS : Fintype S] [dS : DecidableEq S]
    [iA : Fintype A] [dA : DecidableEq A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool)
    {x y t : ℝ} (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y) (hxt : x < t)
    (hty : t ≤ y) : IsAttainedRatio k (qR k ok y t / qJ k ok t) := by
  obtain ⟨a, b, c, ⟨ha, hb, hc⟩, ⟨oa, ob⟩, _⟩ := finite_rates_attained hk ok hx hy hxt hty
  obtain ⟨e1, e2, _⟩ := exact_infima ok ha hb hc
  rw [e1, e2]
  exact ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, hx, hy, hxt, hty, oa, ob, rfl⟩

theorem attained_of_refit_ratio {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (h : IsRefitRatio k r) :
    IsAttainedRatio k r := by
  obtain ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty, hr⟩ := h
  rw [hr]
  exact attained_ratio_mem hk ok hx hy hxt hty

theorem refit_ratio_of_attained {k : ℕ} {r : ℝ} (h : IsAttainedRatio k r) :
    IsRefitRatio k r := by
  obtain ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, hx, hy, hxt, hty, ha, hb, hr⟩ := h
  have e1 : opJ k ok t = a := min_rate_sInf ha
  have e2 : opR k ok y t = b := min_rate_sInf hb
  have e3 := op_ratio_eq k ok y t
  rw [e1, e2] at e3
  rw [hr, e3]
  exact refit_ratio_mem ok hx hy hxt hty

theorem attained_ratio_iff {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    Iff (IsRefitRatio k r) (IsAttainedRatio k r) :=
  Iff.intro (fun h => attained_of_refit_ratio hk h) (fun h => refit_ratio_of_attained h)

/-- The sharp unattained supremum over ratios of attained operational minima. -/
theorem attained_frontier {k : ℕ} (hk : 2 ≤ k) :
    IsUnattainedSup (IsAttainedRatio k) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) :=
  sup_transfer (fun r : ℝ => attained_ratio_iff hk r) (sharp_frontier hk).1

/-- Final statement with existence. Every finite instance has unique optimal values and
    attained joint, refitted and separate minima, with both ratios strictly below
    1/(1-(1-1/k)^(k-1)). For every k at least 2 this constant is the supremum of the ratios of
    attained operational minima, and the ternary instance with 153090 states and 27 actions
    raises the minimal purchase probability from 1/10 to 1/7. -/
theorem k_answer_refit_attained_certificate :
    (∀ k : ℕ, 2 ≤ k → ∀ (S A : Type) [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
      [DecidableEq A] [Nonempty A] (ok : S → A → Bool),
      ∃ x y : ℝ, (IsFreeValue ok x ∧ ∀ z : ℝ, IsFreeValue ok z → z = x) ∧
        (IsPaidValue k ok y ∧ ∀ z : ℝ, IsPaidValue k ok z → z = y) ∧
        ∀ t : ℝ, x < t → t ≤ y → ∃ a b c : ℝ, AttainedRates k ok x y t a b c) ∧
      (∀ k : ℕ, 2 ≤ k →
        IsUnattainedSup (IsAttainedRatio k) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) ∧
      HasOperationalInstance 3 153090 27 (1 / 3) (4 / 5) (2 / 5) (1 / 10) (1 / 7) := by
  refine ⟨?_, fun k hk => attained_frontier hk, k_answer_refit_operational_certificate.2⟩
  intro k hk S A _ _ _ _ _ _ ok
  exact finite_instance_complete hk ok

/- Limits of the explicit family. For fixed k the member m uses D = k (m-1), M = D^k blocks
   and L = D^k - (D-m-1)^k occupied blocks. Its full-purchase value is 1 - c^k, its target is
   t = (m+1) w and its joint rate is w = 1/(km+1). -/

/- Scalar lemmas, stated without reciprocals or sums. -/

theorem nat_sub_of_add {L Q P : ℕ} (h : L + Q = P) : P - Q = L := by omega

theorem unit_scaled {v D w : ℝ} (hw : D * w = 1) : (1 - v * w) * D = D - v := by
  have h : (1 - v * w) * D = D - v * (D * w) := by
    first
      | linarith
      | rw [sub_mul, one_mul, mul_assoc, mul_comm w D]
  rw [h, hw, mul_one]

theorem mix_window {s c a : ℝ} (hs : 0 ≤ s) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h : s + (1 - s) * c = a) : c ≤ a ∧ a ≤ c + s := by
  have q0 : 0 ≤ 1 - c := by linarith
  have q1 : 0 ≤ s * (1 - c) := mul_nonneg hs q0
  have q2 : 0 ≤ s * c := mul_nonneg hs hc0
  have e1 : a - c = s * (1 - c) := by
    first
      | linarith
      | rw [← h, sub_mul, one_mul, mul_sub, mul_one]
        linarith
  have e2 : c + s - a = s * c := by
    first
      | linarith
      | rw [← h, sub_mul, one_mul]
        linarith
  rw [← e1] at q1
  rw [← e2] at q2
  exact ⟨by linarith, by linarith⟩

theorem near_of_sides {r a z : ℝ} (hz : 0 ≤ z) (h1 : r ≤ a) (h2 : a ≤ r + 2 * z) :
    abs (r - a) ≤ 2 * z :=
  abs_le.mpr ⟨by linarith, by linarith⟩

theorem near_above {r a z : ℝ} (h1 : a < r) (h2 : r ≤ a + 2 * z) :
    abs (r - a) ≤ 2 * z :=
  abs_le.mpr ⟨by linarith, by linarith⟩

theorem zero_window {r b : ℝ} (h0 : 0 ≤ r) (h : r ≤ b) : abs (r - 0) ≤ b := by
  rw [sub_zero, abs_of_nonneg h0]
  exact h

theorem below_window {r C e : ℝ} (h1 : r < C) (h2 : C - e < r) : abs (r - C) < e :=
  abs_lt.mpr ⟨by linarith, by linarith⟩

theorem drop_lt {C e : ℝ} (he : 0 < e) : C - e < C := by linarith

theorem shift_le {a b d : ℝ} (h : b ≤ d) : a + b ≤ a + d := by linarith

theorem slack_covers {w z e : ℝ} (h1 : w ≤ z) (h0 : 0 ≤ z) (h2 : 2 * z ≤ e) : w ≤ e := by
  linarith

theorem scaled_tail {C e g z d : ℝ} (hC : 0 < C) (he : 0 < e) (hg : C * g = 1)
    (hz : 2 * z ≤ e * g) (hd : d ≤ C * z) : d < e := by
  have h1 : C * (2 * z) ≤ C * (e * g) := mul_le_mul_of_nonneg_left hz hC.le
  have h2 : C * (e * g) = e := by
    have h3 : C * (e * g) = e * (C * g) := by
      first
        | exact mul_left_comm C e g
        | linarith
    rw [h3, hg, mul_one]
  have h4 : C * (2 * z) = 2 * (C * z) := by
    first
      | exact mul_left_comm C 2 z
      | linarith
  rw [h4, h2] at h1
  linarith

theorem cast_succ_pos (m : ℕ) : (0 : ℝ) < (m : ℝ) + 1 := by
  have h0 : 0 < m + 1 := by omega
  have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr h0
  rw [Nat.cast_add, Nat.cast_one] at h1
  exact h1

theorem inv_facts (m : ℕ) :
    0 ≤ 1 / ((m : ℝ) + 1) ∧ ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) = 1 := by
  have h : (0 : ℝ) < (m : ℝ) + 1 := cast_succ_pos m
  exact ⟨(one_div_pos.mpr h).le, unit_cancel h.ne'⟩

theorem unit_range {k : ℕ} (hk : 2 ≤ k) : 0 < 1 / (k : ℝ) ∧ 1 / (k : ℝ) < 1 := by
  have hk0 : 0 < k := by omega
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  exact ⟨one_div_pos.mpr hK, sub_pos.mp (base_range hk).1⟩

/- The parameter sequences. -/

noncomputable def seqD (k m : ℕ) : ℕ := k * (m - 1)

noncomputable def seqE (k m : ℕ) : ℕ := seqD k m - (m + 1)

/-- Number of designated blocks of member m. -/
noncomputable def seqM (k m : ℕ) : ℕ := seqD k m ^ k

/-- Number of occupied blocks of member m. -/
noncomputable def seqL (k m : ℕ) : ℕ := seqM k m - seqE k m ^ k

noncomputable def seqC (k m : ℕ) : ℝ :=
  1 - ((m : ℝ) + 1) * (1 / ((seqD k m : ℕ) : ℝ))

noncomputable def seqB (k m : ℕ) : ℝ :=
  1 - ((m : ℝ) + 1) * (1 / (((seqD k m : ℕ) : ℝ) + 2))

/-- Full-purchase value of member m. -/
noncomputable def seqY (k m : ℕ) : ℝ :=
  ((seqL k m : ℕ) : ℝ) * (1 / ((seqM k m : ℕ) : ℝ))

/-- Joint purchase rate of member m. -/
noncomputable def seqW (k m : ℕ) : ℝ := 1 / (((k * m : ℕ) : ℝ) + 1)

/-- Target of member m. -/
noncomputable def seqT (k m : ℕ) : ℝ := ((m : ℝ) + 1) * seqW k m

theorem seq_size {k m : ℕ} (hm : 1 ≤ m) : seqD k m + k = k * m := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 : seqD k m = k * n := by
    have h2 : m - 1 = n := by omega
    have h3 : seqD k m = k * (m - 1) := rfl
    rw [h3, h2]
  have h4 : k * n + k = k * (n + 1) := (Nat.mul_succ k n).symm
  rw [← hn] at h4
  rw [h1]
  exact h4

theorem seq_shape {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    seqD k m + k = k * m ∧ seqE k m + (m + 1) = seqD k m ∧ 1 ≤ seqE k m := by
  obtain ⟨D, e, h1, h2, h3⟩ := param_exists hk hm
  have h4 : seqD k m + k = k * m := seq_size (by omega)
  have h5 : seqD k m = D := Nat.add_right_cancel (h4.trans h1.symm)
  have h6 : seqE k m = e := by
    have h7 : seqE k m = seqD k m - (m + 1) := rfl
    rw [h5] at h7
    omega
  rw [h6, h5]
  exact ⟨h1, h2, h3⟩

theorem seq_blocks {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    seqL k m + seqE k m ^ k = seqM k m ∧ 2 ≤ seqL k m ∧ seqL k m ≤ seqM k m := by
  obtain ⟨_, h2, _⟩ := seq_shape hk hm
  have hu : 2 ≤ m + 1 := by omega
  obtain ⟨L, h4, h5, h6⟩ := param_blocks hk h2 hu
  have eM : seqM k m = seqD k m ^ k := rfl
  have eL : seqL k m = seqM k m - seqE k m ^ k := rfl
  have h7 : seqL k m = L := by
    rw [eL, eM]
    exact nat_sub_of_add h4
  rw [h7, eM]
  exact ⟨h4, h5, h6⟩

theorem seq_casts {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    (0 : ℝ) < ((seqE k m : ℕ) : ℝ) ∧
      ((seqD k m : ℕ) : ℝ) + (k : ℝ) = (k : ℝ) * (m : ℝ) ∧
      ((seqE k m : ℕ) : ℝ) + ((m : ℝ) + 1) = ((seqD k m : ℕ) : ℝ) ∧
      (0 : ℝ) < ((seqD k m : ℕ) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := seq_shape hk hm
  have hD := cast_value h1
  rw [Nat.cast_add, Nat.cast_mul] at hD
  have hU := cast_value h2
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hU
  have he : 0 < seqE k m := by omega
  have hd : 0 < seqD k m := by omega
  exact ⟨Nat.cast_pos.mpr he, hD, hU, Nat.cast_pos.mpr hd⟩

/-- The value of member m is exactly 1 - c^k. -/
theorem seq_value {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    seqY k m = 1 - seqC k m ^ k := by
  obtain ⟨_, _, hU, hD0⟩ := seq_casts hk hm
  obtain ⟨hL, _, _⟩ := seq_blocks hk hm
  have hw : ((seqD k m : ℕ) : ℝ) * (1 / ((seqD k m : ℕ) : ℝ)) = 1 := unit_cancel hD0.ne'
  have hcD : seqC k m * ((seqD k m : ℕ) : ℝ) = ((seqE k m : ℕ) : ℝ) := by
    have h : (1 - ((m : ℝ) + 1) * (1 / ((seqD k m : ℕ) : ℝ))) * ((seqD k m : ℕ) : ℝ) =
        ((seqD k m : ℕ) : ℝ) - ((m : ℝ) + 1) := unit_scaled hw
    have h4 : seqC k m * ((seqD k m : ℕ) : ℝ) =
        ((seqD k m : ℕ) : ℝ) - ((m : ℝ) + 1) := h
    linarith
  have hP : (0 : ℝ) < ((seqD k m : ℕ) : ℝ) ^ k := pow_pos hD0 k
  have hM : ((seqM k m : ℕ) : ℝ) = ((seqD k m : ℕ) : ℝ) ^ k := by
    have e : seqM k m = seqD k m ^ k := rfl
    rw [e, Nat.cast_pow]
  have hS : ((seqL k m : ℕ) : ℝ) + ((seqE k m : ℕ) : ℝ) ^ k =
      ((seqD k m : ℕ) : ℝ) ^ k := by
    have h := cast_value hL
    rw [Nat.cast_add, Nat.cast_pow, hM] at h
    exact h
  have hpow : ((seqE k m : ℕ) : ℝ) ^ k = seqC k m ^ k * ((seqD k m : ℕ) : ℝ) ^ k := by
    rw [← hcD, mul_pow]
  have h1 : ((seqL k m : ℕ) : ℝ) * (1 / ((seqD k m : ℕ) : ℝ) ^ k) =
      1 - ((seqE k m : ℕ) : ℝ) ^ k / ((seqD k m : ℕ) : ℝ) ^ k := block_rate hP hS
  have h2 : ((seqE k m : ℕ) : ℝ) ^ k / ((seqD k m : ℕ) : ℝ) ^ k = seqC k m ^ k :=
    value_ratio hP hpow
  have h3 : seqY k m = ((seqL k m : ℕ) : ℝ) * (1 / ((seqD k m : ℕ) : ℝ) ^ k) := by
    have e : seqY k m = ((seqL k m : ℕ) : ℝ) * (1 / ((seqM k m : ℕ) : ℝ)) := rfl
    rw [e, hM]
  rw [h3, h1, h2]

theorem seq_rate_unit (k m : ℕ) : ((k : ℝ) * (m : ℝ) + 1) * seqW k m = 1 := by
  have e : seqW k m = 1 / ((k : ℝ) * (m : ℝ) + 1) := by
    have e1 : seqW k m = 1 / (((k * m : ℕ) : ℝ) + 1) := rfl
    rw [e1, Nat.cast_mul]
  have h : (k : ℝ) * (m : ℝ) + 1 ≠ 0 := by
    have h1 := cast_succ_pos (k * m)
    rw [Nat.cast_mul] at h1
    exact h1.ne'
  rw [e]
  exact unit_cancel h

/-- All numerical conditions for member m, with explicit distances to the limits. -/
theorem seq_scalars {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) {z : ℝ}
    (hz : ((m : ℝ) + 1) * z = 1) :
    (0 < seqC k m ∧ seqC k m < seqB k m ∧ seqB k m ≤ 1 ∧
      seqB k m * ((k * m + 2 - k : ℕ) : ℝ) ≤
        ((k * m + 2 - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) ∧
    (seqY k m = 1 - seqC k m ^ k ∧ seqT k m ≤ seqY k m) ∧
    (seqC k m ≤ 1 - 1 / (k : ℝ) ∧ 1 - 1 / (k : ℝ) ≤ seqC k m + 2 * z ∧
      seqY k m ≤ 1 - (1 - 1 / (k : ℝ)) ^ k + 2 * z) := by
  obtain ⟨hE, hD, hU, hD0⟩ := seq_casts hk hm
  obtain ⟨h1, _, _⟩ := seq_shape hk hm
  have hk0 : 0 < k := by omega
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hv1 : (1 : ℝ) ≤ (m : ℝ) := by
    have h : 1 ≤ m := by omega
    first
      | exact Nat.one_le_cast.mpr h
      | have h0 : ((1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
        rw [Nat.cast_one] at h0
        exact h0
  have hD2 : (0 : ℝ) < ((seqD k m : ℕ) : ℝ) + 2 := by linarith
  have hp : (k : ℝ) * (1 / (k : ℝ)) = 1 := unit_cancel hK.ne'
  have hw : ((seqD k m : ℕ) : ℝ) * (1 / ((seqD k m : ℕ) : ℝ)) = 1 := unit_cancel hD0.ne'
  have hg : (((seqD k m : ℕ) : ℝ) + 2) * (1 / (((seqD k m : ℕ) : ℝ) + 2)) = 1 :=
    unit_cancel hD2.ne'
  obtain ⟨c0, cb, b1, hbD, z0, z1, hmix, _, hTw⟩ :=
    family_scalars hK hp (unit_range hk).2 hv1 hE hD hU hw hg (seq_rate_unit k m) hz
  have c0a : 0 < seqC k m := c0
  have cba : seqC k m < seqB k m := cb
  have b1a : seqB k m ≤ 1 := b1
  have hbDa : seqB k m * (((seqD k m : ℕ) : ℝ) + 2) =
      ((seqD k m : ℕ) : ℝ) + 2 - ((m : ℝ) + 1) := hbD
  have hmixa : 2 * z + (1 - 2 * z) * seqC k m = 1 - 1 / (k : ℝ) := hmix
  have hTwa : seqT k m ≤ ((m : ℝ) + 1) * (1 / ((seqD k m : ℕ) : ℝ)) := hTw
  have c1 : seqC k m ≤ 1 := le_trans cba.le b1a
  obtain ⟨w1, w2⟩ := power_window hk0 c0a.le c1 z0 z1 hmixa
  obtain ⟨g1, g2⟩ := mix_window z0 c0a.le c1 hmixa
  have hy := seq_value hk hm
  have e1 : 1 - seqC k m = ((m : ℝ) + 1) * (1 / ((seqD k m : ℕ) : ℝ)) := by
    have eC : seqC k m = 1 - ((m : ℝ) + 1) * (1 / ((seqD k m : ℕ) : ℝ)) := rfl
    rw [eC]
    first
      | exact sub_sub_cancel _ _
      | linarith
  have hty : seqT k m ≤ seqY k m := by
    rw [hy]
    exact le_trans (le_trans hTwa (le_of_eq e1.symm)) w1
  have hyu : seqY k m ≤ 1 - (1 - 1 / (k : ℝ)) ^ k + 2 * z := by
    rw [hy]
    exact w2
  have e2 : k * m + 2 - k = seqD k m + 1 + 1 := shift_count h1
  have e3 : ((k * m + 2 - k : ℕ) : ℝ) = ((seqD k m : ℕ) : ℝ) + 2 := by
    rw [e2, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    first
      | linarith
      | rw [add_assoc, one_add_one_eq_two]
  have e4 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  have hb : seqB k m * ((k * m + 2 - k : ℕ) : ℝ) ≤
      ((k * m + 2 - k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) := by
    rw [e3, e4]
    exact le_of_eq hbDa
  exact ⟨⟨c0a, cba, b1a, hb⟩, ⟨hy, hty⟩, g1, g2, hyu⟩

/-- Exact facts for one family member. The free value is 1/k, the full-purchase value is y,
    the target is t in (1/k, y], the attained joint minimum is w, the attained refitted and
    separate minima are (t-1/k)/(y-1/k), slack of at least w restores the joint minimum, and
    both ratios equal (1-1/k)/(y-1/k). -/
def ExactMember (k m M L : ℕ) (y t w : ℝ) : Prop :=
  (IsFreeValue (famOk (k * m) m k M L) (1 / (k : ℝ)) ∧
      IsPaidValue k (famOk (k * m) m k M L) y ∧ 1 / (k : ℝ) < t ∧ t ≤ y) ∧
    (IsMinRate (JointRate k (famOk (k * m) m k M L) t) w ∧
      IsMinRate (RefitRate k (famOk (k * m) m k M L) y t)
        ((t - 1 / (k : ℝ)) / (y - 1 / (k : ℝ))) ∧
      IsMinRate (SeparateRate k (famOk (k * m) m k M L) (1 / (k : ℝ)) y t)
        ((t - 1 / (k : ℝ)) / (y - 1 / (k : ℝ)))) ∧
    (∀ e : ℝ, w ≤ e → IsMinRate (RefitRate k (famOk (k * m) m k M L) (y - e) t) w) ∧
    (qR k (famOk (k * m) m k M L) y t / qJ k (famOk (k * m) m k M L) t =
        (1 - 1 / (k : ℝ)) / (y - 1 / (k : ℝ)) ∧
      qS k (famOk (k * m) m k M L) (1 / (k : ℝ)) y t / qJ k (famOk (k * m) m k M L) t =
        (1 - 1 / (k : ℝ)) / (y - 1 / (k : ℝ)))

/-- Every member with m at least 4 satisfies the exact facts, with no numerical premise. -/
theorem seq_exact {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    ExactMember k m (seqM k m) (seqL k m) (seqY k m) (seqT k m) (seqW k m) := by
  have hm0 : 0 < m := by omega
  obtain ⟨_, hz⟩ := inv_facts m
  obtain ⟨⟨c0, cb, cb1, hb⟩, ⟨hy, hty⟩, _⟩ := seq_scalars hk hm hz
  obtain ⟨_, l2, l3⟩ := seq_blocks hk hm
  have ex : 1 / (k : ℝ) = 1 / (k : ℝ) := rfl
  have ew : seqW k m = 1 / (((k * m : ℕ) : ℝ) + 1) := rfl
  have et : seqT k m = ((m : ℝ) + 1) * seqW k m := rfl
  have ey : seqY k m = ((seqL k m : ℕ) : ℝ) * (1 / ((seqM k m : ℕ) : ℝ)) := rfl
  obtain ⟨r1, r2, r3, _, r5, r6, r7, r8⟩ :=
    fam_exact_rates hk hm0 l2 l3 ex ew et ey hty c0 cb cb1 hb hy
  have hq := fam_ratio_identity hk hm0 l2 l3 ex ew et ey hty c0 cb cb1 hb hy
  exact ⟨⟨r1, r2, r3, hty⟩, ⟨r5, r6, r7⟩, r8, hq⟩

/- Quantitative windows around the limits. -/

theorem seq_value_window {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    1 - (1 - 1 / (k : ℝ)) ^ k < seqY k m ∧
      seqY k m ≤ 1 - (1 - 1 / (k : ℝ)) ^ k + 2 * (1 / ((m : ℝ) + 1)) := by
  obtain ⟨_, hz⟩ := inv_facts m
  obtain ⟨_, _, _, _, h3⟩ := seq_scalars hk hm hz
  obtain ⟨⟨r1, r2, _, _⟩, _⟩ := seq_exact hk hm
  obtain ⟨hx0, hx1⟩ := unit_range hk
  exact ⟨independent_draws_strict hk (famOk (k * m) m k (seqM k m) (seqL k m))
    r1 r2 hx0 hx1, h3⟩

theorem seq_ratio_window {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    1 / (k : ℝ) < seqY k m ∧
      (1 - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) < 1 / gapFactor k := by
  obtain ⟨⟨r1, r2, r3, r4⟩, _, _, ⟨q1, _⟩⟩ := seq_exact hk hm
  have hu := strict_universal_bound hk (famOk (k * m) m k (seqM k m) (seqL k m)) r1 r2 r3 r4
  exact ⟨lt_of_lt_of_le r3 r4, lt_of_eq_of_lt q1.symm hu.2.2.2.1⟩

theorem seq_rate_window {k m : ℕ} (hk : 2 ≤ k) :
    0 < seqW k m ∧ seqW k m ≤ 1 / ((m : ℝ) + 1) := by
  have hk0 : 0 < k := by omega
  have e : seqW k m = 1 / (((k * m : ℕ) : ℝ) + 1) := rfl
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := cast_succ_pos m
  have h2 : (m : ℝ) ≤ ((k * m : ℕ) : ℝ) := Nat.cast_le.mpr (le_scale hk0 m)
  have h3 : (m : ℝ) + 1 ≤ ((k * m : ℕ) : ℝ) + 1 := add_le_add h2 (le_refl (1 : ℝ))
  have h4 : (0 : ℝ) < ((k * m : ℕ) : ℝ) + 1 := lt_of_lt_of_le h1 h3
  rw [e]
  refine ⟨one_div_pos.mpr h4, ?_⟩
  first
    | exact one_div_le_one_div_of_le h1 h3
    | exact div_le_div_of_nonneg_left zero_le_one h1 h3
    | exact cancel_le h1 (le_trans
        (mul_le_mul_of_nonneg_right h3 (one_div_pos.mpr h4).le)
        (le_of_eq ((unit_cancel h4.ne').trans (unit_cancel h1.ne').symm)))

theorem seq_target_gap {k m : ℕ} (hk : 2 ≤ k) :
    seqT k m - 1 / (k : ℝ) = (1 - 1 / (k : ℝ)) * seqW k m := by
  have hk0 : 0 < k := by omega
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hp : (k : ℝ) * (1 / (k : ℝ)) = 1 := unit_cancel hK.ne'
  have h := target_algebra hp (seq_rate_unit k m)
  exact h

theorem seq_refit_rate_window {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    0 ≤ (seqT k m - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) ∧
      (seqT k m - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) ≤
        1 / gapFactor k * (1 / ((m : ℝ) + 1)) := by
  obtain ⟨h1, h2⟩ := seq_ratio_window hk hm
  obtain ⟨w1, w2⟩ := @seq_rate_window k m hk
  have hC : 0 < 1 / gapFactor k := one_div_pos.mpr (gapFactor_pos hk)
  have ha : 0 ≤ (1 - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) :=
    div_nonneg (base_range hk).1.le (sub_nonneg.mpr h1.le)
  have e : (seqT k m - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) =
      (1 - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) * seqW k m := by
    rw [seq_target_gap hk]
    first
      | exact mul_div_right_comm _ _ _
      | exact (div_mul_eq_mul_div _ _ _).symm
      | simp only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [e]
  exact ⟨mul_nonneg ha w1.le, mul_le_mul h2.le w2 w1.le hC.le⟩

/- Convergence. -/

/-- Convergence of a real sequence in explicit form. -/
def SeqLimit (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → abs (f m - a) < e

theorem lower_of_near {r a b : ℝ} (h : abs (r - a) < a - b) : b < r := by
  have h1 := (abs_lt.mp h).1
  linarith

theorem upper_of_near {r a b : ℝ} (h : abs (r - a) < b - a) : r < b := by
  have h1 := (abs_lt.mp h).2
  linarith

/-- The explicit form implies filter convergence. The last alternative uses only the order
    topology. -/
theorem tendsto_of_seq {f : ℕ → ℝ} {a : ℝ} (h : SeqLimit f a) :
    Filter.Tendsto f Filter.atTop (nhds a) := by
  first
    | exact Metric.tendsto_atTop.mpr (fun e he => by
        obtain ⟨N, hN⟩ := h e he
        exact ⟨N, fun m hm => by
          rw [Real.dist_eq]
          exact hN m hm⟩)
    | exact Metric.tendsto_atTop.mpr (fun e he => h e he)
    | exact tendsto_order.mpr ⟨fun b hb => by
          obtain ⟨N, hN⟩ := h (a - b) (sub_pos.mpr hb)
          exact Filter.eventually_atTop.mpr ⟨N, fun m hm => lower_of_near (hN m hm)⟩,
        fun b hb => by
          obtain ⟨N, hN⟩ := h (b - a) (sub_pos.mpr hb)
          exact Filter.eventually_atTop.mpr ⟨N, fun m hm => upper_of_near (hN m hm)⟩⟩

theorem tail_small {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ m : ℕ, N ≤ m → 2 * (1 / ((m : ℝ) + 1)) ≤ r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (1 / r))
  refine ⟨n + 4, by omega, ?_⟩
  intro m hm
  have hnm : n ≤ m := by omega
  have h1 : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
  have h2 : (0 : ℝ) < (m : ℝ) + 1 := cast_succ_pos m
  exact small_step hr (unit_cancel hr.ne') hn h1 h2 (unit_cancel h2.ne')

theorem limit_of_scaled {f : ℕ → ℝ} {a C : ℝ} (hC : 0 < C)
    (h : ∀ m : ℕ, 4 ≤ m → abs (f m - a) ≤ C * (1 / ((m : ℝ) + 1))) : SeqLimit f a := by
  intro e he
  have hg : C * (1 / C) = 1 := unit_cancel hC.ne'
  have hg0 : 0 < 1 / C := pos_of_unit hC hg
  obtain ⟨N, hN4, hN⟩ := tail_small (mul_pos he hg0)
  refine ⟨N, ?_⟩
  intro m hm
  exact scaled_tail hC he hg (hN m hm) (h m (le_trans hN4 hm))

theorem limit_congr {f g : ℕ → ℝ} {a : ℝ} (hf : SeqLimit f a)
    (h : ∀ m : ℕ, 4 ≤ m → g m = f m) : SeqLimit g a := by
  intro e he
  obtain ⟨N, hN⟩ := hf e he
  refine ⟨N + 4, ?_⟩
  intro m hm
  have h4 : 4 ≤ m := by omega
  have h5 : N ≤ m := by omega
  have h1 := hN m h5
  rw [h m h4]
  exact h1

theorem seq_c_limit {k : ℕ} (hk : 2 ≤ k) :
    SeqLimit (fun m : ℕ => seqC k m) (1 - 1 / (k : ℝ)) := by
  have h : ∀ m : ℕ, 4 ≤ m →
      abs (seqC k m - (1 - 1 / (k : ℝ))) ≤ 2 * (1 / ((m : ℝ) + 1)) := by
    intro m hm
    obtain ⟨hz0, hz⟩ := inv_facts m
    obtain ⟨_, _, h1, h2, _⟩ := seq_scalars hk hm hz
    exact near_of_sides hz0 h1 h2
  exact limit_of_scaled (zero_lt_two : (0 : ℝ) < 2) h

theorem seq_value_limit {k : ℕ} (hk : 2 ≤ k) :
    SeqLimit (fun m : ℕ => seqY k m) (1 - (1 - 1 / (k : ℝ)) ^ k) := by
  have h : ∀ m : ℕ, 4 ≤ m →
      abs (seqY k m - (1 - (1 - 1 / (k : ℝ)) ^ k)) ≤ 2 * (1 / ((m : ℝ) + 1)) := by
    intro m hm
    obtain ⟨h1, h2⟩ := seq_value_window hk hm
    exact near_above h1 h2
  exact limit_of_scaled (zero_lt_two : (0 : ℝ) < 2) h

theorem seq_target_limit {k : ℕ} (hk : 2 ≤ k) :
    SeqLimit (fun m : ℕ => seqT k m) (1 / (k : ℝ)) := by
  have h : ∀ m : ℕ, 4 ≤ m →
      abs (seqT k m - 1 / (k : ℝ)) ≤ 1 * (1 / ((m : ℝ) + 1)) := by
    intro m _
    obtain ⟨w1, w2⟩ := @seq_rate_window k m hk
    obtain ⟨h1, h2⟩ := base_range hk
    rw [seq_target_gap hk, abs_of_nonneg (mul_nonneg h1.le w1.le)]
    exact mul_le_mul h2.le w2 w1.le zero_le_one
  exact limit_of_scaled (zero_lt_one : (0 : ℝ) < 1) h

theorem seq_rate_limit {k : ℕ} (hk : 2 ≤ k) : SeqLimit (fun m : ℕ => seqW k m) 0 := by
  have h : ∀ m : ℕ, 4 ≤ m → abs (seqW k m - 0) ≤ 1 * (1 / ((m : ℝ) + 1)) := by
    intro m _
    obtain ⟨w1, w2⟩ := @seq_rate_window k m hk
    refine zero_window w1.le ?_
    rw [one_mul]
    exact w2
  exact limit_of_scaled (zero_lt_one : (0 : ℝ) < 1) h

theorem seq_refit_rate_limit {k : ℕ} (hk : 2 ≤ k) :
    SeqLimit (fun m : ℕ => (seqT k m - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ))) 0 := by
  have hC : 0 < 1 / gapFactor k := one_div_pos.mpr (gapFactor_pos hk)
  have h : ∀ m : ℕ, 4 ≤ m →
      abs ((seqT k m - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) - 0) ≤
        1 / gapFactor k * (1 / ((m : ℝ) + 1)) := by
    intro m hm
    obtain ⟨h1, h2⟩ := seq_refit_rate_window hk hm
    exact zero_window h1 h2
  exact limit_of_scaled hC h

theorem seq_ratio_limit {k : ℕ} (hk : 2 ≤ k) :
    SeqLimit (fun m : ℕ => (1 - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)))
      (1 / gapFactor k) := by
  intro e he
  have hc : 1 / gapFactor k - e < 1 / gapFactor k := drop_lt he
  obtain ⟨d, hd, hnear⟩ := near_sharp_value hk hc
  obtain ⟨N, hN4, hN⟩ := tail_small hd
  refine ⟨N, ?_⟩
  intro m hm
  have hm4 : 4 ≤ m := le_trans hN4 hm
  obtain ⟨h0, h1⟩ := seq_ratio_window hk hm4
  have h2 := hnear (seqY k m) h0
    (le_trans (seq_value_window hk hm4).2 (shift_le (hN m hm)))
  have h3 : abs ((1 - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) - 1 / gapFactor k) < e :=
    below_window h1 h2
  exact h3

/- The three infima along the family. -/

/-- Joint infimum of member m. -/
noncomputable def famJ (k m : ℕ) : ℝ :=
  qJ k (famOk (k * m) m k (seqM k m) (seqL k m)) (seqT k m)

/-- Refitting infimum of member m when the committed question lottery only has to guarantee
    y - e under full purchase. Exact optimality is e = 0. -/
noncomputable def famR (k m : ℕ) (e : ℝ) : ℝ :=
  qR k (famOk (k * m) m k (seqM k m) (seqL k m)) (seqY k m - e) (seqT k m)

/-- Infimum of member m with separately minimax branches. -/
noncomputable def famS (k m : ℕ) : ℝ :=
  qS k (famOk (k * m) m k (seqM k m) (seqL k m)) (1 / (k : ℝ)) (seqY k m) (seqT k m)

theorem fam_rates_eq {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    famJ k m = seqW k m ∧
      famR k m 0 = (seqT k m - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) ∧
      famS k m = (seqT k m - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) ∧
      famR k m 0 / famJ k m = (1 - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) ∧
      famS k m / famJ k m = (1 - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) ∧
      ∀ e : ℝ, seqW k m ≤ e → famR k m e = seqW k m := by
  obtain ⟨_, ⟨r5, r6, r7⟩, r8, ⟨q1, q2⟩⟩ := seq_exact hk hm
  obtain ⟨e1, e2, e3⟩ :=
    exact_infima (famOk (k * m) m k (seqM k m) (seqL k m)) r5 r6 r7
  have h0 : famR k m 0 =
      qR k (famOk (k * m) m k (seqM k m) (seqL k m)) (seqY k m) (seqT k m) := by
    have h : famR k m 0 =
        qR k (famOk (k * m) m k (seqM k m) (seqL k m)) (seqY k m - 0) (seqT k m) := rfl
    rw [h, sub_zero]
  have h4 : famR k m 0 / famJ k m = (1 - 1 / (k : ℝ)) / (seqY k m - 1 / (k : ℝ)) := by
    rw [h0]
    exact q1
  have h5 : ∀ e : ℝ, seqW k m ≤ e → famR k m e = seqW k m := by
    intro e he
    have h : qR k (famOk (k * m) m k (seqM k m) (seqL k m)) (seqY k m - e) (seqT k m) =
        seqW k m := min_rate_sInf (r8 e he)
    exact h
  exact ⟨e1, h0.trans e2, e3, h4, q2, h5⟩

/-- Limit statement for the explicit family at a fixed alphabet size k. All members with m at
    least 4 satisfy the exact facts. The scalar c, the value and the target converge, both
    ratios converge to 1/(1-(1-1/k)^(k-1)), all three purchase rates vanish, and every fixed
    positive slack in full-purchase optimality eventually removes the refitting penalty. -/
def HasFamilyLimits (k : ℕ) : Prop :=
  (∀ m : ℕ, 4 ≤ m →
      ExactMember k m (seqM k m) (seqL k m) (seqY k m) (seqT k m) (seqW k m)) ∧
    (Filter.Tendsto (fun m : ℕ => seqC k m) Filter.atTop (nhds (1 - 1 / (k : ℝ))) ∧
      Filter.Tendsto (fun m : ℕ => seqY k m) Filter.atTop
        (nhds (1 - (1 - 1 / (k : ℝ)) ^ k)) ∧
      Filter.Tendsto (fun m : ℕ => seqT k m) Filter.atTop (nhds (1 / (k : ℝ)))) ∧
    (Filter.Tendsto (fun m : ℕ => famR k m 0 / famJ k m) Filter.atTop
        (nhds (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) ∧
      Filter.Tendsto (fun m : ℕ => famS k m / famJ k m) Filter.atTop
        (nhds (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))))) ∧
    (Filter.Tendsto (fun m : ℕ => famJ k m) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m : ℕ => famR k m 0) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m : ℕ => famS k m) Filter.atTop (nhds 0)) ∧
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < famJ k m ∧ famR k m e = famJ k m

theorem family_slack_limit {k : ℕ} (hk : 2 ≤ k) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < famJ k m ∧ famR k m e = famJ k m := by
  intro e he
  obtain ⟨N, hN4, hN⟩ := tail_small he
  refine ⟨N, ?_⟩
  intro m hm
  have hm4 : 4 ≤ m := le_trans hN4 hm
  obtain ⟨w1, w2⟩ := @seq_rate_window k m hk
  obtain ⟨hz0, _⟩ := inv_facts m
  have hw : seqW k m ≤ e := slack_covers w2 hz0 (hN m hm)
  obtain ⟨e1, _, _, _, _, e6⟩ := fam_rates_eq hk hm4
  exact ⟨lt_of_lt_of_eq w1 e1.symm, (e6 e hw).trans e1.symm⟩

theorem family_limits {k : ℕ} (hk : 2 ≤ k) : HasFamilyLimits k := by
  have hJ : SeqLimit (fun m : ℕ => famJ k m) 0 :=
    limit_congr (seq_rate_limit hk) (fun m hm => (fam_rates_eq hk hm).1)
  have hR : SeqLimit (fun m : ℕ => famR k m 0) 0 :=
    limit_congr (seq_refit_rate_limit hk) (fun m hm => (fam_rates_eq hk hm).2.1)
  have hS : SeqLimit (fun m : ℕ => famS k m) 0 :=
    limit_congr (seq_refit_rate_limit hk) (fun m hm => (fam_rates_eq hk hm).2.2.1)
  have hq1 : SeqLimit (fun m : ℕ => famR k m 0 / famJ k m) (1 / gapFactor k) :=
    limit_congr (seq_ratio_limit hk) (fun m hm => (fam_rates_eq hk hm).2.2.2.1)
  have hq2 : SeqLimit (fun m : ℕ => famS k m / famJ k m) (1 / gapFactor k) :=
    limit_congr (seq_ratio_limit hk) (fun m hm => (fam_rates_eq hk hm).2.2.2.2.1)
  have t1 : Filter.Tendsto (fun m : ℕ => famR k m 0 / famJ k m) Filter.atTop
      (nhds (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) := tendsto_of_seq hq1
  have t2 : Filter.Tendsto (fun m : ℕ => famS k m / famJ k m) Filter.atTop
      (nhds (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) := tendsto_of_seq hq2
  exact ⟨fun m hm => seq_exact hk hm,
    ⟨tendsto_of_seq (seq_c_limit hk), tendsto_of_seq (seq_value_limit hk),
      tendsto_of_seq (seq_target_limit hk)⟩, ⟨t1, t2⟩,
    ⟨tendsto_of_seq hJ, tendsto_of_seq hR, tendsto_of_seq hS⟩, family_slack_limit hk⟩

/- Prescribed free observations. The observation space O and its law are now given in advance.
   The law is the same mu in every state. Procedures may depend on the observation and on
   private randomness of their own choice. -/

/-- Joint procedures for the prescribed observation law. -/
def ObservedJointWith {S A O : Type} [Fintype O] (k : ℕ) (ok : S → A → Bool)
    (law : S → O → ℝ) (mu : O → ℝ) (t q : ℝ) : Prop :=
  ∃ (R : Type) (_iR : Fintype R) (rho : R → ℝ) (act : O → R → Sum (Paid S A k) A),
    IsLottery rho ∧
    (∀ s, t ≤ ∑ o, law s o * (∑ r, rho r * jointHit ok s (act o r))) ∧
    ∑ o, mu o * (∑ r, rho r * purchased (act o r)) = q

/-- Refitting procedures for the prescribed observation law. -/
def ObservedRefitWith {S A O : Type} [Fintype O] (k : ℕ) (ok : S → A → Bool)
    (law : S → O → ℝ) (mu : O → ℝ) (y t q : ℝ) : Prop :=
  ∃ (R : Type) (_iR : Fintype R) (rho : R → ℝ) (ask : O → R → S → Fin k)
    (orig : O → R → Fin k → A) (act : O → R → Sum (Fin k → A) A),
    IsLottery rho ∧
    (∀ s, y ≤ ∑ o, law s o * (∑ r, rho r * paidHit ok s (askWith (ask o r) (orig o r)))) ∧
    (∀ s, t ≤ ∑ o, law s o * (∑ r, rho r * refitHit ok s (ask o r) (act o r))) ∧
    ∑ o, mu o * (∑ r, rho r * purchased (act o r)) = q

theorem joint_with_intro {S A O R : Type} [Fintype O] [iR : Fintype R] {k : ℕ}
    (ok : S → A → Bool) {law : S → O → ℝ} {mu : O → ℝ} {t q : ℝ} (rho : R → ℝ)
    (act : O → R → Sum (Paid S A k) A) (h1 : IsLottery rho)
    (h2 : ∀ s, t ≤ ∑ o, law s o * (∑ r, rho r * jointHit ok s (act o r)))
    (h3 : ∑ o, mu o * (∑ r, rho r * purchased (act o r)) = q) :
    ObservedJointWith k ok law mu t q :=
  ⟨R, iR, rho, act, h1, h2, h3⟩

theorem refit_with_intro {S A O R : Type} [Fintype O] [iR : Fintype R] {k : ℕ}
    (ok : S → A → Bool) {law : S → O → ℝ} {mu : O → ℝ} {y t q : ℝ} (rho : R → ℝ)
    (ask : O → R → S → Fin k) (orig : O → R → Fin k → A)
    (act : O → R → Sum (Fin k → A) A) (h1 : IsLottery rho)
    (h2 : ∀ s, y ≤ ∑ o, law s o *
      (∑ r, rho r * paidHit ok s (askWith (ask o r) (orig o r))))
    (h3 : ∀ s, t ≤ ∑ o, law s o * (∑ r, rho r * refitHit ok s (ask o r) (act o r)))
    (h4 : ∑ o, mu o * (∑ r, rho r * purchased (act o r)) = q) :
    ObservedRefitWith k ok law mu y t q :=
  ⟨R, iR, rho, ask, orig, act, h1, h2, h3, h4⟩

theorem const_average {O : Type} [Fintype O] {mu : O → ℝ} (hmu : IsLottery mu) (X : ℝ) :
    ∑ o : O, mu o * X = X := by
  have h : ∑ o : O, mu o = 1 := hmu.2
  rw [← Finset.sum_mul, h, one_mul]

/-- A procedure built for one observation runs under any other. The original observation is
    drawn as private randomness and the prescribed one is ignored. -/
theorem prescribed_sum {O O1 R1 : Type} [Fintype O] [Fintype O1] [Fintype R1]
    (law mu : O → ℝ) (law1 mu1 : O1 → ℝ) (rho1 : R1 → ℝ) (hmu : IsLottery mu)
    (hl : law = mu) (hl1 : law1 = mu1) (F : O1 → R1 → ℝ) :
    ∑ o : O, law o * (∑ i : O1 × R1, (mu1 i.1 * rho1 i.2) * F i.1 i.2) =
      ∑ o : O1, law1 o * (∑ r : R1, rho1 r * F o r) := by
  rw [hl, const_average hmu (∑ i : O1 × R1, (mu1 i.1 * rho1 i.2) * F i.1 i.2)]
  exact (observed_reduce law1 mu1 rho1 hl1 F).symm

/-- For every prescribed identical observation law, joint procedures attain exactly the rates
    of the mass formulation. -/
theorem joint_prescribed_iff {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Fintype O] {k : ℕ} (ok : S → A → Bool) (law : S → O → ℝ) (mu : O → ℝ)
    (hmu : IsLottery mu) (hlaw : ∀ s, law s = mu) (t q : ℝ) :
    Iff (JointRate k ok t q) (ObservedJointWith k ok law mu t q) := by
  have h1 : JointRate k ok t q → ObservedJointWith k ok law mu t q := by
    intro h
    obtain ⟨O1, R1, iO, iR, law1, mu1, rho1, act1, ⟨hmu1, hlaw1, hrho1⟩, ht, hq⟩ :=
      observed_of_joint ok h
    have h2 : ∀ s, t ≤ ∑ o, law s o *
        (∑ i : O1 × R1, (mu1 i.1 * rho1 i.2) * jointHit ok s (act1 i.1 i.2)) := by
      intro s
      have e := prescribed_sum (law s) mu (law1 s) mu1 rho1 hmu (hlaw s) (hlaw1 s)
        (fun (o : O1) (r : R1) => jointHit ok s (act1 o r))
      exact le_trans (ht s) (le_of_eq e.symm)
    have h3 : ∑ o, mu o *
        (∑ i : O1 × R1, (mu1 i.1 * rho1 i.2) * purchased (act1 i.1 i.2)) = q :=
      (prescribed_sum mu mu mu1 mu1 rho1 hmu rfl rfl
        (fun (o : O1) (r : R1) => purchased (act1 o r))).trans hq
    exact joint_with_intro ok (fun i : O1 × R1 => mu1 i.1 * rho1 i.2)
      (fun (_ : O) (i : O1 × R1) => act1 i.1 i.2) (product_lottery hmu1 hrho1) h2 h3
  have h4 : ObservedJointWith k ok law mu t q → JointRate k ok t q := by
    intro h
    obtain ⟨R, iR, rho, act, hrho, ht, hq⟩ := h
    exact joint_of_observed ok
      (observed_joint_intro ok law mu rho act ⟨hmu, hlaw, hrho⟩ ht hq)
  exact Iff.intro h1 h4

/-- For every prescribed identical observation law, refitting procedures attain exactly the
    rates of the mass formulation. -/
theorem refit_prescribed_iff {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Fintype O] {k : ℕ} (ok : S → A → Bool) (law : S → O → ℝ) (mu : O → ℝ)
    (hmu : IsLottery mu) (hlaw : ∀ s, law s = mu) (y t q : ℝ) :
    Iff (RefitRate k ok y t q) (ObservedRefitWith k ok law mu y t q) := by
  have h1 : RefitRate k ok y t q → ObservedRefitWith k ok law mu y t q := by
    intro h
    obtain ⟨O1, R1, iO, iR, law1, mu1, rho1, ask1, orig1, act1, ⟨hmu1, hlaw1, hrho1⟩,
      hy, ht, hq⟩ := observed_of_refit ok h
    have h2 : ∀ s, y ≤ ∑ o, law s o * (∑ i : O1 × R1, (mu1 i.1 * rho1 i.2) *
        paidHit ok s (askWith (ask1 i.1 i.2) (orig1 i.1 i.2))) := by
      intro s
      have e := prescribed_sum (law s) mu (law1 s) mu1 rho1 hmu (hlaw s) (hlaw1 s)
        (fun (o : O1) (r : R1) => paidHit ok s (askWith (ask1 o r) (orig1 o r)))
      exact le_trans (hy s) (le_of_eq e.symm)
    have h3 : ∀ s, t ≤ ∑ o, law s o * (∑ i : O1 × R1, (mu1 i.1 * rho1 i.2) *
        refitHit ok s (ask1 i.1 i.2) (act1 i.1 i.2)) := by
      intro s
      have e := prescribed_sum (law s) mu (law1 s) mu1 rho1 hmu (hlaw s) (hlaw1 s)
        (fun (o : O1) (r : R1) => refitHit ok s (ask1 o r) (act1 o r))
      exact le_trans (ht s) (le_of_eq e.symm)
    have h4 : ∑ o, mu o *
        (∑ i : O1 × R1, (mu1 i.1 * rho1 i.2) * purchased (act1 i.1 i.2)) = q :=
      (prescribed_sum mu mu mu1 mu1 rho1 hmu rfl rfl
        (fun (o : O1) (r : R1) => purchased (act1 o r))).trans hq
    exact refit_with_intro ok (fun i : O1 × R1 => mu1 i.1 * rho1 i.2)
      (fun (_ : O) (i : O1 × R1) => ask1 i.1 i.2)
      (fun (_ : O) (i : O1 × R1) => orig1 i.1 i.2)
      (fun (_ : O) (i : O1 × R1) => act1 i.1 i.2) (product_lottery hmu1 hrho1) h2 h3 h4
  have h5 : ObservedRefitWith k ok law mu y t q → RefitRate k ok y t q := by
    intro h
    obtain ⟨R, iR, rho, ask, orig, act, hrho, hy, ht, hq⟩ := h
    exact refit_of_observed ok
      (observed_refit_intro ok law mu rho ask orig act ⟨hmu, hlaw, hrho⟩ hy ht hq)
  exact Iff.intro h1 h5

/-- The minimal joint and refitted rates of a finite instance are attained by procedures and
    are the same numbers for every prescribed identical observation law. -/
theorem prescribed_rates_attained {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) {x y t : ℝ}
    (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y) (hxt : x < t) (hty : t ≤ y) :
    ∃ a b : ℝ, (0 < a ∧ a ≤ b ∧ b / a < 1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) ∧
      ∀ (O : Type) [Fintype O] (law : S → O → ℝ) (mu : O → ℝ), IsLottery mu →
        (∀ s, law s = mu) → IsMinRate (ObservedJointWith k ok law mu t) a ∧
          IsMinRate (ObservedRefitWith k ok law mu y t) b := by
  obtain ⟨a, b, c, ⟨ha, hb, _⟩, _, ⟨h1, h2, _, _⟩, h3, _⟩ :=
    finite_rates_attained hk ok hx hy hxt hty
  refine ⟨a, b, ⟨h1, h2, h3⟩, ?_⟩
  intro O _ law mu hmu hlaw
  have oa : IsMinRate (ObservedJointWith k ok law mu t) a :=
    min_rate_transfer (fun q : ℝ => joint_prescribed_iff ok law mu hmu hlaw t q) ha
  have ob : IsMinRate (ObservedRefitWith k ok law mu y t) b :=
    min_rate_transfer (fun q : ℝ => refit_prescribed_iff ok law mu hmu hlaw y t q) hb
  exact ⟨oa, ob⟩

/-- r is the ratio of attained refitting and joint minima of some finite instance whose free
    observation has the prescribed law mu in every state. -/
def IsPrescribedRatio {O : Type} [Fintype O] (k : ℕ) (mu : O → ℝ) (r : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (_dA : DecidableEq A) (ok : S → A → Bool) (x y t a b : ℝ),
    IsFreeValue ok x ∧ IsPaidValue k ok y ∧ x < t ∧ t ≤ y ∧
      IsMinRate (ObservedJointWith k ok (fun _ : S => mu) mu t) a ∧
      IsMinRate (ObservedRefitWith k ok (fun _ : S => mu) mu y t) b ∧ r = b / a

theorem prescribed_ratio_iff {O : Type} [Fintype O] {k : ℕ} {mu : O → ℝ}
    (hmu : IsLottery mu) (r : ℝ) :
    Iff (IsAttainedRatio k r) (IsPrescribedRatio k mu r) := by
  have h1 : IsAttainedRatio k r → IsPrescribedRatio k mu r := by
    intro h
    obtain ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, hx, hy, hxt, hty, ha, hb, hr⟩ := h
    have ha2 : IsMinRate (JointRate k ok t) a :=
      min_rate_transfer (fun q : ℝ => (joint_operational_iff ok t q).symm) ha
    have hb2 : IsMinRate (RefitRate k ok y t) b :=
      min_rate_transfer (fun q : ℝ => (refit_operational_iff ok y t q).symm) hb
    have ha3 : IsMinRate (ObservedJointWith k ok (fun _ : S => mu) mu t) a :=
      min_rate_transfer (fun q : ℝ =>
        joint_prescribed_iff ok (fun _ : S => mu) mu hmu (fun _ => rfl) t q) ha2
    have hb3 : IsMinRate (ObservedRefitWith k ok (fun _ : S => mu) mu y t) b :=
      min_rate_transfer (fun q : ℝ =>
        refit_prescribed_iff ok (fun _ : S => mu) mu hmu (fun _ => rfl) y t q) hb2
    exact ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, hx, hy, hxt, hty, ha3, hb3, hr⟩
  have h2 : IsPrescribedRatio k mu r → IsAttainedRatio k r := by
    intro h
    obtain ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, hx, hy, hxt, hty, ha, hb, hr⟩ := h
    have ha2 : IsMinRate (JointRate k ok t) a :=
      min_rate_transfer (fun q : ℝ =>
        (joint_prescribed_iff ok (fun _ : S => mu) mu hmu (fun _ => rfl) t q).symm) ha
    have hb2 : IsMinRate (RefitRate k ok y t) b :=
      min_rate_transfer (fun q : ℝ =>
        (refit_prescribed_iff ok (fun _ : S => mu) mu hmu (fun _ => rfl) y t q).symm) hb
    have ha3 : IsMinRate (ObservedJoint k ok t) a :=
      min_rate_transfer (fun q : ℝ => joint_operational_iff ok t q) ha2
    have hb3 : IsMinRate (ObservedRefit k ok y t) b :=
      min_rate_transfer (fun q : ℝ => refit_operational_iff ok y t q) hb2
    exact ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, hx, hy, hxt, hty, ha3, hb3, hr⟩
  exact Iff.intro h1 h2

/-- The sharp unattained supremum holds for each prescribed finite observation law. -/
theorem prescribed_frontier {O : Type} [Fintype O] {k : ℕ} (hk : 2 ≤ k) {mu : O → ℝ}
    (hmu : IsLottery mu) :
    IsUnattainedSup (IsPrescribedRatio k mu) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) :=
  sup_transfer (fun r : ℝ => prescribed_ratio_iff hmu r) (attained_frontier hk)

/- Operational optimal values under a prescribed identical observation law. -/

/-- Some lottery over deterministic plans guarantees v in every state. -/
def LotteryFloor {S P : Type} [Fintype P] (H : S → P → ℝ) (v : ℝ) : Prop :=
  ∃ p : P → ℝ, IsLottery p ∧ ∀ s, v ≤ ∑ c, p c * H s c

/-- Some procedure that sees the prescribed observation and private randomness guarantees v
    in every state. -/
def PrescribedFloor {S P O : Type} [Fintype O] (law : S → O → ℝ) (H : S → P → ℝ)
    (v : ℝ) : Prop :=
  ∃ (R : Type) (_iR : Fintype R) (rho : R → ℝ) (act : O → R → P), IsLottery rho ∧
    ∀ s, v ≤ ∑ o, law s o * (∑ r, rho r * H s (act o r))

/-- v is the greatest guaranteed level. -/
def IsBestFloor (F : ℝ → Prop) (v : ℝ) : Prop :=
  F v ∧ ∀ u : ℝ, F u → u ≤ v

theorem prescribed_floor_iff {S P O : Type} [iP : Fintype P] [DecidableEq P] [Fintype O]
    (H : S → P → ℝ) (law : S → O → ℝ) (mu : O → ℝ) (hmu : IsLottery mu)
    (hlaw : ∀ s, law s = mu) (v : ℝ) :
    Iff (LotteryFloor H v) (PrescribedFloor law H v) := by
  have h1 : LotteryFloor H v → PrescribedFloor law H v := by
    intro h
    obtain ⟨p, hp, hv⟩ := h
    have h2 : ∀ s, v ≤ ∑ o, law s o * (∑ c : P, p c * H s c) := by
      intro s
      rw [hlaw s, const_average hmu (∑ c : P, p c * H s c)]
      exact hv s
    exact ⟨P, iP, p, fun (_ : O) (c : P) => c, hp, h2⟩
  have h3 : PrescribedFloor law H v → LotteryFloor H v := by
    intro h
    obtain ⟨R, iR, rho, act, hrho, hv⟩ := h
    have h4 : ∀ s, v ≤ ∑ c : P, push (fun i : O × R => mu i.1 * rho i.2)
        (fun i : O × R => act i.1 i.2) c * H s c := by
      intro s
      have e1 := push_sum (fun i : O × R => mu i.1 * rho i.2)
        (fun i : O × R => act i.1 i.2) (fun c : P => H s c)
      have e2 := observed_reduce (law s) mu rho (hlaw s)
        (fun (o : O) (r : R) => H s (act o r))
      exact le_trans (hv s) (le_of_eq (e2.trans e1.symm))
    exact ⟨push (fun i : O × R => mu i.1 * rho i.2) (fun i : O × R => act i.1 i.2),
      push_lottery (fun i : O × R => mu i.1 * rho i.2) (fun i : O × R => act i.1 i.2)
        (product_lottery hmu hrho), h4⟩
  exact Iff.intro h1 h3

theorem best_of_value {S P : Type} [Fintype P] {H : S → P → ℝ} {x : ℝ}
    (h0 : LotteryFloor H x)
    (h : ∀ p : P → ℝ, IsLottery p → ∃ s, (∑ c, p c * H s c) ≤ x) :
    IsBestFloor (LotteryFloor H) x := by
  refine ⟨h0, ?_⟩
  intro u hu
  obtain ⟨p, hp, hv⟩ := hu
  obtain ⟨s, hs⟩ := h p hp
  exact le_trans (hv s) hs

theorem cap_of_best {S P : Type} [Fintype S] [Nonempty S] [Fintype P] {H : S → P → ℝ}
    {x : ℝ} (h : IsBestFloor (LotteryFloor H) x) :
    ∀ p : P → ℝ, IsLottery p → ∃ s, (∑ c, p c * H s c) ≤ x := by
  intro p hp
  obtain ⟨s0, _, hs0⟩ := Finset.exists_min_image Finset.univ
    (fun s : S => ∑ c : P, p c * H s c) Finset.univ_nonempty
  have h3 : LotteryFloor H (∑ c : P, p c * H s0 c) :=
    ⟨p, hp, fun s => hs0 s (Finset.mem_univ s)⟩
  exact ⟨s0, h.2 (∑ c : P, p c * H s0 c) h3⟩

theorem best_floor_iff {S P : Type} [Fintype S] [Nonempty S] [Fintype P] (H : S → P → ℝ)
    (x : ℝ) :
    Iff (LotteryFloor H x ∧ ∀ p : P → ℝ, IsLottery p → ∃ s, (∑ c, p c * H s c) ≤ x)
      (IsBestFloor (LotteryFloor H) x) :=
  Iff.intro (fun h => best_of_value h.1 h.2) (fun h => ⟨h.1, cap_of_best h⟩)

theorem best_floor_transfer {F G : ℝ → Prop} (h : ∀ v : ℝ, Iff (F v) (G v)) (x : ℝ) :
    Iff (IsBestFloor F x) (IsBestFloor G x) :=
  Iff.intro (fun hx => ⟨(h x).mp hx.1, fun u hu => hx.2 u ((h u).mpr hu)⟩)
    (fun hx => ⟨(h x).mpr hx.1, fun u hu => hx.2 u ((h u).mp hu)⟩)

/-- The optimal unassisted value is the best guarantee of unassisted procedures under any
    prescribed identical observation law. -/
theorem free_value_prescribed_iff {S A O : Type} [Fintype S] [Nonempty S] [Fintype A]
    [DecidableEq A] [Fintype O] (ok : S → A → Bool) (law : S → O → ℝ) (mu : O → ℝ)
    (hmu : IsLottery mu) (hlaw : ∀ s, law s = mu) (x : ℝ) :
    Iff (IsFreeValue ok x)
      (IsBestFloor (PrescribedFloor law (fun (s : S) (a : A) => hit ok s a)) x) := by
  have h1 : Iff (IsFreeValue ok x)
      (IsBestFloor (LotteryFloor (fun (s : S) (a : A) => hit ok s a)) x) :=
    best_floor_iff (fun (s : S) (a : A) => hit ok s a) x
  have h2 : Iff (IsBestFloor (LotteryFloor (fun (s : S) (a : A) => hit ok s a)) x)
      (IsBestFloor (PrescribedFloor law (fun (s : S) (a : A) => hit ok s a)) x) :=
    best_floor_transfer (fun v : ℝ =>
      prescribed_floor_iff (fun (s : S) (a : A) => hit ok s a) law mu hmu hlaw v) x
  exact h1.trans h2

/-- The optimal full-purchase value is the best guarantee of procedures that always purchase,
    under any prescribed identical observation law. -/
theorem paid_value_prescribed_iff {S A O : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Fintype O] {k : ℕ} (ok : S → A → Bool) (law : S → O → ℝ)
    (mu : O → ℝ) (hmu : IsLottery mu) (hlaw : ∀ s, law s = mu) (y : ℝ) :
    Iff (IsPaidValue k ok y)
      (IsBestFloor (PrescribedFloor law
        (fun (s : S) (c : Paid S A k) => paidHit ok s c)) y) := by
  have h1 : Iff (IsPaidValue k ok y)
      (IsBestFloor (LotteryFloor (fun (s : S) (c : Paid S A k) => paidHit ok s c)) y) :=
    best_floor_iff (fun (s : S) (c : Paid S A k) => paidHit ok s c) y
  have h2 : Iff
      (IsBestFloor (LotteryFloor (fun (s : S) (c : Paid S A k) => paidHit ok s c)) y)
      (IsBestFloor (PrescribedFloor law
        (fun (s : S) (c : Paid S A k) => paidHit ok s c)) y) :=
    best_floor_transfer (fun v : ℝ =>
      prescribed_floor_iff (fun (s : S) (c : Paid S A k) => paidHit ok s c)
        law mu hmu hlaw v) y
  exact h1.trans h2

/-- Final statement with limits and prescribed observation laws. For every k at least 2 the
    explicit family has ratios converging to 1/(1-(1-1/k)^(k-1)) with vanishing purchase rates,
    and any fixed positive slack eventually removes the penalty. The same constant is the
    unattained supremum under each prescribed finite observation law that does not depend on
    the state. The ternary instance has 153090 states, 27 actions and minima 1/10 and 1/7. -/
theorem k_answer_refit_limit_certificate :
    (∀ k : ℕ, 2 ≤ k → HasFamilyLimits k) ∧
      (∀ k : ℕ, 2 ≤ k → ∀ (O : Type) [Fintype O] (mu : O → ℝ), IsLottery mu →
        IsUnattainedSup (IsPrescribedRatio k mu)
          (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) ∧
      HasOperationalInstance 3 153090 27 (1 / 3) (4 / 5) (2 / 5) (1 / 10) (1 / 7) := by
  refine ⟨fun k hk => family_limits hk, ?_, k_answer_refit_operational_certificate.2⟩
  intro k hk O _ mu hmu
  exact prescribed_frontier hk hmu

end KAnswerRefit


namespace KAnswerRefit

/- Arbitrary probability spaces. The free observation and the private randomness may now live
   on any measurable space. A map into a finite plan type is reduced to a finite lottery by
   taking the measure of its fibers. Success and purchase are events, so all averages needed
   below are probabilities of events and no integral is used. -/

/-- Probability of an event as a real number. -/
noncomputable def prob {W : Type} [MeasurableSpace W] (mu : MeasureTheory.Measure W)
    (E : Set W) : ℝ := (mu E).toReal

theorem prob_nonneg {W : Type} [MeasurableSpace W] (mu : MeasureTheory.Measure W)
    (E : Set W) : 0 ≤ prob mu E :=
  ENNReal.toReal_nonneg

theorem prob_empty {W : Type} [MeasurableSpace W] (mu : MeasureTheory.Measure W) :
    prob mu (EmptyCollection.emptyCollection : Set W) = 0 := by
  have h : mu (EmptyCollection.emptyCollection : Set W) = 0 := by
    first
      | exact MeasureTheory.measure_empty
      | simp
  have h2 : prob mu (EmptyCollection.emptyCollection : Set W) = (0 : ENNReal).toReal := congrArg ENNReal.toReal h
  have h3 : (0 : ENNReal).toReal = 0 := by simp
  exact h2.trans h3

theorem prob_univ {W : Type} [MeasurableSpace W] (mu : MeasureTheory.Measure W)
    (hmu : MeasureTheory.IsProbabilityMeasure mu) : prob mu (Set.univ : Set W) = 1 := by
  have h : mu (Set.univ : Set W) = 1 := by
    first
      | exact MeasureTheory.measure_univ
      | exact hmu.measure_univ
      | simp
  have h2 : prob mu (Set.univ : Set W) = (1 : ENNReal).toReal := congrArg ENNReal.toReal h
  have h3 : (1 : ENNReal).toReal = 1 := by simp
  exact h2.trans h3

theorem prob_union {W : Type} [MeasurableSpace W] (mu : MeasureTheory.Measure W)
    (hmu : MeasureTheory.IsProbabilityMeasure mu) {E F : Set W} (hd : Disjoint E F)
    (hF : MeasurableSet F) :
    prob mu (setOf (fun w : W => w ∈ E ∨ w ∈ F)) = prob mu E + prob mu F := by
  have key : ∀ G : Set W, mu G = mu E + mu F →
      (∀ w : W, Iff (w ∈ G) (w ∈ E ∨ w ∈ F)) →
      mu (setOf (fun w : W => w ∈ E ∨ w ∈ F)) = mu E + mu F := by
    intro G h1 h2
    have he : setOf (fun w : W => w ∈ E ∨ w ∈ F) = G := by
      apply Set.ext
      intro w
      exact (h2 w).symm
    have h3 : mu (setOf (fun w : W => w ∈ E ∨ w ∈ F)) = mu G :=
      congrArg (fun T : Set W => mu T) he
    exact h3.trans h1
  have h : mu (setOf (fun w : W => w ∈ E ∨ w ∈ F)) = mu E + mu F := by
    first
      | exact key _ (MeasureTheory.measure_union hd hF) (fun w => Set.mem_union w E F)
      | exact key _ (MeasureTheory.measure_union hd hF) (fun w => Iff.rfl)
  have h2 : prob mu (setOf (fun w : W => w ∈ E ∨ w ∈ F)) = (mu E + mu F).toReal :=
    congrArg ENNReal.toReal h
  have h3 : (mu E + mu F).toReal = (mu E).toReal + (mu F).toReal :=
    ENNReal.toReal_add (MeasureTheory.measure_ne_top mu E) (MeasureTheory.measure_ne_top mu F)
  exact h2.trans h3

theorem const_event {W : Type} [MeasurableSpace W] (p : Prop) :
    MeasurableSet (setOf (fun _w : W => p)) := by
  by_cases h : p
  · have he : setOf (fun _w : W => p) = (Set.univ : Set W) := by
      apply Set.ext
      intro w
      constructor
      · intro _
        exact Set.mem_univ w
      · intro _
        exact h
    rw [he]
    exact MeasurableSet.univ
  · have he : setOf (fun _w : W => p) = (EmptyCollection.emptyCollection : Set W) := by
      apply Set.ext
      intro w
      constructor
      · intro hw
        have h1 : p := hw
        exact absurd h1 h
      · intro hw
        simp at hw
    rw [he]
    exact MeasurableSet.empty

/-- An event that does not depend on the sample point has probability zero or one. -/
theorem prob_const {W : Type} [MeasurableSpace W] (mu : MeasureTheory.Measure W)
    (hmu : MeasureTheory.IsProbabilityMeasure mu) {z : ℝ} (hz : z = 0 ∨ z = 1) :
    prob mu (setOf (fun _w : W => z = 1)) = z := by
  rcases hz with h | h
  · have he : setOf (fun _w : W => z = 1) = (EmptyCollection.emptyCollection : Set W) := by
      apply Set.ext
      intro w
      constructor
      · intro hw
        have h1 : z = 1 := hw
        rw [h] at h1
        exact absurd h1 zero_ne_one
      · intro hw
        simp at hw
    exact ((congrArg (prob mu) he).trans (prob_empty mu)).trans h.symm
  · have he : setOf (fun _w : W => z = 1) = (Set.univ : Set W) := by
      apply Set.ext
      intro w
      constructor
      · intro _
        exact Set.mem_univ w
      · intro _
        exact h
    exact ((congrArg (prob mu) he).trans (prob_univ mu hmu)).trans h.symm

/-- Finite additivity over the fibers of a map, for a zero-one test function. -/
theorem prob_finset {W P : Type} [MeasurableSpace W] [DecidableEq P]
    (mu : MeasureTheory.Measure W) (hmu : MeasureTheory.IsProbabilityMeasure mu) (f : W → P)
    (hf : ∀ c : P, MeasurableSet (setOf (fun w : W => f w = c))) (H : P → ℝ)
    (hH : ∀ c : P, H c = 0 ∨ H c = 1) (T : Finset P) :
    prob mu (setOf (fun w : W => f w ∈ T ∧ H (f w) = 1)) =
      Finset.sum T (fun c : P => prob mu (setOf (fun w : W => f w = c)) * H c) := by
  refine Finset.induction_on T ?_ ?_
  · have he : setOf (fun w : W => f w ∈ (EmptyCollection.emptyCollection : Finset P) ∧
        H (f w) = 1) = (EmptyCollection.emptyCollection : Set W) := by
      apply Set.ext
      intro w
      constructor
      · intro h
        have h1 : f w ∈ (EmptyCollection.emptyCollection : Finset P) ∧ H (f w) = 1 := h
        have h2 : f w ∈ (EmptyCollection.emptyCollection : Finset P) := h1.1
        simp at h2
      · intro h
        simp at h
    have e1 : prob mu (setOf (fun w : W =>
        f w ∈ (EmptyCollection.emptyCollection : Finset P) ∧ H (f w) = 1)) = 0 :=
      (congrArg (prob mu) he).trans (prob_empty mu)
    have e2 : Finset.sum (EmptyCollection.emptyCollection : Finset P)
        (fun c : P => prob mu (setOf (fun w : W => f w = c)) * H c) = 0 :=
      Finset.sum_empty
    exact e1.trans e2.symm
  · intro a U ha ih
    have ih2 : prob mu (setOf (fun w : W => f w ∈ U ∧ H (f w) = 1)) =
        Finset.sum U (fun c : P => prob mu (setOf (fun w : W => f w = c)) * H c) := ih
    have hs : Finset.sum (insert a U : Finset P)
        (fun c : P => prob mu (setOf (fun w : W => f w = c)) * H c) =
        prob mu (setOf (fun w : W => f w = a)) * H a +
          Finset.sum U (fun c : P => prob mu (setOf (fun w : W => f w = c)) * H c) :=
      Finset.sum_insert ha
    rcases hH a with hzero | hone
    · have he : setOf (fun w : W => f w ∈ (insert a U : Finset P) ∧ H (f w) = 1) =
          setOf (fun w : W => f w ∈ U ∧ H (f w) = 1) := by
        apply Set.ext
        intro w
        constructor
        · intro h
          have h1 : f w ∈ (insert a U : Finset P) ∧ H (f w) = 1 := h
          rcases Finset.mem_insert.mp h1.1 with hc | hc
          · have h2 : H (f w) = 1 := h1.2
            rw [hc, hzero] at h2
            exact absurd h2 zero_ne_one
          · have h2 : f w ∈ U ∧ H (f w) = 1 := ⟨hc, h1.2⟩
            exact h2
        · intro h
          have h1 : f w ∈ U ∧ H (f w) = 1 := h
          have h2 : f w ∈ (insert a U : Finset P) ∧ H (f w) = 1 :=
            ⟨Finset.mem_insert_of_mem h1.1, h1.2⟩
          exact h2
      have h3 : prob mu (setOf (fun w : W => f w ∈ (insert a U : Finset P) ∧ H (f w) = 1)) =
          prob mu (setOf (fun w : W => f w ∈ U ∧ H (f w) = 1)) := congrArg (prob mu) he
      rw [hzero, mul_zero, zero_add] at hs
      exact h3.trans (ih2.trans hs.symm)
    · have he : setOf (fun w : W => f w ∈ (insert a U : Finset P) ∧ H (f w) = 1) =
          setOf (fun w : W => w ∈ setOf (fun v : W => f v ∈ U ∧ H (f v) = 1) ∨
            w ∈ setOf (fun v : W => f v = a)) := by
        apply Set.ext
        intro w
        constructor
        · intro h
          have h2 : f w ∈ (insert a U : Finset P) ∧ H (f w) = 1 := h
          rcases Finset.mem_insert.mp h2.1 with hc | hc
          · have h3 : w ∈ setOf (fun w : W => f w = a) := hc
            have h5 : w ∈ setOf (fun v : W => f v ∈ U ∧ H (f v) = 1) ∨
                w ∈ setOf (fun v : W => f v = a) := Or.inr h3
            exact h5
          · have h4 : f w ∈ U ∧ H (f w) = 1 := ⟨hc, h2.2⟩
            have h3 : w ∈ setOf (fun w : W => f w ∈ U ∧ H (f w) = 1) := h4
            have h5 : w ∈ setOf (fun v : W => f v ∈ U ∧ H (f v) = 1) ∨
                w ∈ setOf (fun v : W => f v = a) := Or.inl h3
            exact h5
        · intro h
          have h5 : w ∈ setOf (fun v : W => f v ∈ U ∧ H (f v) = 1) ∨
              w ∈ setOf (fun v : W => f v = a) := h
          rcases h5 with hc | hc
          · have h2 : f w ∈ U ∧ H (f w) = 1 := hc
            have h3 : f w ∈ (insert a U : Finset P) ∧ H (f w) = 1 :=
              ⟨Finset.mem_insert_of_mem h2.1, h2.2⟩
            exact h3
          · have h2 : f w = a := hc
            have h3 : f w ∈ (insert a U : Finset P) ∧ H (f w) = 1 := by
              rw [h2]
              exact ⟨Finset.mem_insert_self a U, hone⟩
            exact h3
      have hd : Disjoint (setOf (fun w : W => f w ∈ U ∧ H (f w) = 1))
          (setOf (fun w : W => f w = a)) := by
        apply Set.disjoint_left.mpr
        intro w hl hr
        have h2 : f w ∈ U ∧ H (f w) = 1 := hl
        have h3 : f w = a := hr
        rw [h3] at h2
        exact ha h2.1
      have h3 : prob mu (setOf (fun w : W => f w ∈ (insert a U : Finset P) ∧ H (f w) = 1)) =
          prob mu (setOf (fun w : W => w ∈ setOf (fun v : W => f v ∈ U ∧ H (f v) = 1) ∨
            w ∈ setOf (fun v : W => f v = a))) := congrArg (prob mu) he
      have h4 : prob mu (setOf (fun w : W =>
            w ∈ setOf (fun v : W => f v ∈ U ∧ H (f v) = 1) ∨
            w ∈ setOf (fun v : W => f v = a))) =
          prob mu (setOf (fun w : W => f w ∈ U ∧ H (f w) = 1)) +
            prob mu (setOf (fun w : W => f w = a)) := prob_union mu hmu hd (hf a)
      rw [hone, mul_one] at hs
      have h5 : prob mu (setOf (fun w : W => f w ∈ (insert a U : Finset P) ∧ H (f w) = 1)) =
          Finset.sum (insert a U : Finset P)
            (fun c : P => prob mu (setOf (fun w : W => f w = c)) * H c) := by
        linarith
      exact h5

/-- Finite-image reduction. The probability of a zero-one test of a finite-valued map is the
    average of the test under the fiber weights. -/
theorem prob_test {W P : Type} [MeasurableSpace W] [Fintype P] [DecidableEq P]
    (mu : MeasureTheory.Measure W) (hmu : MeasureTheory.IsProbabilityMeasure mu) (f : W → P)
    (hf : ∀ c : P, MeasurableSet (setOf (fun w : W => f w = c))) (H : P → ℝ)
    (hH : ∀ c : P, H c = 0 ∨ H c = 1) :
    prob mu (setOf (fun w : W => H (f w) = 1)) =
      ∑ c : P, prob mu (setOf (fun w : W => f w = c)) * H c := by
  have he : setOf (fun w : W => H (f w) = 1) =
      setOf (fun w : W => f w ∈ (Finset.univ : Finset P) ∧ H (f w) = 1) := by
    apply Set.ext
    intro w
    constructor
    · intro h
      have h1 : H (f w) = 1 := h
      have h2 : f w ∈ (Finset.univ : Finset P) ∧ H (f w) = 1 := ⟨Finset.mem_univ (f w), h1⟩
      exact h2
    · intro h
      have h1 : f w ∈ (Finset.univ : Finset P) ∧ H (f w) = 1 := h
      exact h1.2
  exact (congrArg (prob mu) he).trans (prob_finset mu hmu f hf H hH Finset.univ)

/- Randomization devices. The space W carries the free observation and arbitrary private
   randomness. A further finite index r is drawn independently of W. -/

/-- Probability of an event when w has law mu and r is drawn independently from rho. -/
noncomputable def drawProb {W R : Type} [MeasurableSpace W] [Fintype R]
    (mu : MeasureTheory.Measure W) (rho : R → ℝ) (E : W → R → Prop) : ℝ :=
  ∑ r : R, rho r * prob mu (setOf (fun w : W => E w r))

/-- Measurability of a map into a finite type, stated through its fibers. -/
def Readable {W R P : Type} [MeasurableSpace W] (act : W → R → P) : Prop :=
  ∀ (r : R) (c : P), MeasurableSet (setOf (fun w : W => act w r = c))

/-- Weight of a plan, the probability that the procedure realizes it. -/
noncomputable def planLaw {W R P : Type} [MeasurableSpace W] [Fintype R]
    (mu : MeasureTheory.Measure W) (rho : R → ℝ) (act : W → R → P) (c : P) : ℝ :=
  drawProb mu rho (fun w r => act w r = c)

theorem draw_test {W R P : Type} [MeasurableSpace W] [Fintype R] [Fintype P] [DecidableEq P]
    (mu : MeasureTheory.Measure W) (hmu : MeasureTheory.IsProbabilityMeasure mu) (rho : R → ℝ)
    (act : W → R → P) (hact : Readable act) (H : P → ℝ)
    (hH : ∀ c : P, H c = 0 ∨ H c = 1) :
    drawProb mu rho (fun w r => H (act w r) = 1) = ∑ c : P, planLaw mu rho act c * H c := by
  have h1 : ∀ r : R, rho r * prob mu (setOf (fun w : W => H (act w r) = 1)) =
      rho r * (∑ c : P, prob mu (setOf (fun w : W => act w r = c)) * H c) := fun r =>
    congrArg (fun z : ℝ => rho r * z) (prob_test mu hmu (fun w : W => act w r) (hact r) H hH)
  have h2 : ∑ c : P, planLaw mu rho act c * H c =
      ∑ r : R, rho r * (∑ c : P, prob mu (setOf (fun w : W => act w r = c)) * H c) :=
    scatter_sum rho (fun (r : R) (c : P) => prob mu (setOf (fun w : W => act w r = c))) H
  have h3 : drawProb mu rho (fun w r => H (act w r) = 1) =
      ∑ r : R, rho r * (∑ c : P, prob mu (setOf (fun w : W => act w r = c)) * H c) :=
    Finset.sum_congr rfl (fun r _ => h1 r)
  exact h3.trans h2.symm

/-- The plan weights of any measurable procedure form a finite lottery. -/
theorem plan_lottery {W R P : Type} [MeasurableSpace W] [Fintype R] [Fintype P]
    [DecidableEq P] (mu : MeasureTheory.Measure W)
    (hmu : MeasureTheory.IsProbabilityMeasure mu) (rho : R → ℝ) (hrho : IsLottery rho)
    (act : W → R → P) (hact : Readable act) : IsLottery (planLaw mu rho act) := by
  refine ⟨?_, ?_⟩
  · intro c
    have h : 0 ≤ ∑ r : R, rho r * prob mu (setOf (fun w : W => act w r = c)) :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (hrho.1 r) (prob_nonneg mu _))
    exact h
  · have h1 : drawProb mu rho (fun (_w : W) (_r : R) => (1 : ℝ) = 1) =
        ∑ c : P, planLaw mu rho act c * (1 : ℝ) :=
      draw_test mu hmu rho act hact (fun _ : P => (1 : ℝ)) (fun _ => Or.inr rfl)
    have h2 : prob mu (setOf (fun _w : W => (1 : ℝ) = 1)) = 1 :=
      prob_const mu hmu (Or.inr rfl)
    have h3 : drawProb mu rho (fun (_w : W) (_r : R) => (1 : ℝ) = 1) =
        ∑ r : R, rho r * (1 : ℝ) :=
      Finset.sum_congr rfl (fun r _ => congrArg (fun z : ℝ => rho r * z) h2)
    have h4 : ∑ c : P, planLaw mu rho act c * (1 : ℝ) = ∑ c : P, planLaw mu rho act c :=
      one_test (planLaw mu rho act)
    exact h4.symm.trans (h1.symm.trans (h3.trans (mass_one hrho)))

/-- A procedure that ignores w only averages over its finite index. -/
theorem ignore_draw {O R : Type} [MeasurableSpace O] [Fintype R]
    (nu : MeasureTheory.Measure O) (hnu : MeasureTheory.IsProbabilityMeasure nu) (rho : R → ℝ)
    (H : R → ℝ) (hH : ∀ r : R, H r = 0 ∨ H r = 1) :
    drawProb nu rho (fun (_w : O) (r : R) => H r = 1) = ∑ r : R, rho r * H r :=
  Finset.sum_congr rfl
    (fun r _ => congrArg (fun z : ℝ => rho r * z) (prob_const nu hnu (hH r)))

/-- The law of w is the same probability measure mu in every state, the observation obs w has
    the prescribed law nu, and rho is a finite lottery. The remaining information in w is
    private randomness on an arbitrary space. -/
def IsDevice {S O W R : Type} [MeasurableSpace O] [MeasurableSpace W] [Fintype R]
    (nu : MeasureTheory.Measure O) (law : S → MeasureTheory.Measure W)
    (mu : MeasureTheory.Measure W) (obs : W → O) (rho : R → ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure mu ∧ (∀ s : S, law s = mu) ∧
    (∀ E : Set O, MeasurableSet E → MeasurableSet (setOf (fun w : W => obs w ∈ E)) ∧
      mu (setOf (fun w : W => obs w ∈ E)) = nu E) ∧ IsLottery rho

/-- The prescribed observation itself with finite private randomness is a device. -/
theorem trivial_device {S O R : Type} [MeasurableSpace O] [Fintype R]
    (nu : MeasureTheory.Measure O) (hnu : MeasureTheory.IsProbabilityMeasure nu) (rho : R → ℝ)
    (hrho : IsLottery rho) :
    IsDevice nu (fun _ : S => nu) nu (fun o : O => o) rho := by
  refine ⟨hnu, fun _ => rfl, ?_, hrho⟩
  intro E hE
  have he : setOf (fun o : O => o ∈ E) = E := by
    apply Set.ext
    intro o
    exact Iff.rfl
  have h1 : MeasurableSet (setOf (fun o : O => o ∈ E)) := by
    rw [he]
    exact hE
  have h2 : nu (setOf (fun o : O => o ∈ E)) = nu E := congrArg (fun F : Set O => nu F) he
  exact ⟨h1, h2⟩

/- Zero-one values of the success functions. -/

theorem hit_zero_one {S A : Type} (ok : S → A → Bool) (s : S) (a : A) :
    hit ok s a = 0 ∨ hit ok s a = 1 := by
  by_cases h : ok s a = true
  · exact Or.inr (hit_of_accepted h)
  · exact Or.inl (hit_of_rejected h)

theorem paid_hit_zero_one {S A : Type} {k : ℕ} (ok : S → A → Bool) (s : S)
    (c : Paid S A k) : paidHit ok s c = 0 ∨ paidHit ok s c = 1 :=
  hit_zero_one ok s (c.2 (c.1 s))

theorem joint_hit_zero_one {S A : Type} {k : ℕ} (ok : S → A → Bool) (s : S)
    (b : Sum (Paid S A k) A) : jointHit ok s b = 0 ∨ jointHit ok s b = 1 := by
  rcases b with c | a
  · exact paid_hit_zero_one ok s c
  · exact hit_zero_one ok s a

theorem refit_hit_zero_one {S A : Type} {k : ℕ} (ok : S → A → Bool) (s : S)
    (f : S → Fin k) (b : Sum (Fin k → A) A) :
    refitHit ok s f b = 0 ∨ refitHit ok s f b = 1 := by
  rcases b with e | a
  · exact paid_hit_zero_one ok s (askWith f e)
  · exact hit_zero_one ok s a

theorem purchased_zero_one {E A : Type} (b : Sum E A) :
    purchased b = 0 ∨ purchased b = 1 := by
  rcases b with e | a
  · have h : purchased (Sum.inl e : Sum E A) = 1 := by
      first
        | rfl
        | simp [purchased]
    exact Or.inr h
  · have h : purchased (Sum.inr a : Sum E A) = 0 := by
      first
        | rfl
        | simp [purchased]
    exact Or.inl h

/-- Success of a branch counted only when it does not purchase. -/
noncomputable def freeBranchHit {S A : Type} {k : ℕ} (ok : S → A → Bool) (s : S)
    (b : Sum (Paid S A k) A) : ℝ :=
  Sum.elim (fun _ : Paid S A k => (0 : ℝ)) (fun a : A => hit ok s a) b

/-- Success of a branch counted only when it purchases. -/
noncomputable def paidBranchHit {S A : Type} {k : ℕ} (ok : S → A → Bool) (s : S)
    (b : Sum (Paid S A k) A) : ℝ :=
  Sum.elim (fun c : Paid S A k => paidHit ok s c) (fun _ : A => (0 : ℝ)) b

theorem free_branch_zero_one {S A : Type} {k : ℕ} (ok : S → A → Bool) (s : S)
    (b : Sum (Paid S A k) A) : freeBranchHit ok s b = 0 ∨ freeBranchHit ok s b = 1 := by
  rcases b with c | a
  · have h : freeBranchHit ok s (Sum.inl c : Sum (Paid S A k) A) = 0 := by
      first
        | rfl
        | simp [freeBranchHit]
    exact Or.inl h
  · exact hit_zero_one ok s a

theorem paid_branch_zero_one {S A : Type} {k : ℕ} (ok : S → A → Bool) (s : S)
    (b : Sum (Paid S A k) A) : paidBranchHit ok s b = 0 ∨ paidBranchHit ok s b = 1 := by
  rcases b with c | a
  · exact paid_hit_zero_one ok s c
  · have h : paidBranchHit ok s (Sum.inr a : Sum (Paid S A k) A) = 0 := by
      first
        | rfl
        | simp [paidBranchHit]
    exact Or.inl h

/- Sums over branches. -/

theorem branch_split {P Q : Type} [Fintype P] [Fintype Q] (w : Sum P Q → ℝ) (F : P → ℝ)
    (G : Q → ℝ) :
    ∑ b : Sum P Q, w b * Sum.elim F G b =
      (∑ c : P, w (Sum.inl c) * F c) + ∑ a : Q, w (Sum.inr a) * G a :=
  sum_type_split (fun b : Sum P Q => w b * Sum.elim F G b)

theorem branch_sum {P Q : Type} [Fintype P] [Fintype Q] (v : P → ℝ) (u : Q → ℝ) (F : P → ℝ)
    (G : Q → ℝ) :
    ∑ b : Sum P Q, Sum.elim v u b * Sum.elim F G b =
      (∑ c : P, v c * F c) + ∑ a : Q, u a * G a :=
  branch_split (fun b : Sum P Q => Sum.elim v u b) F G

theorem branch_lottery {P Q : Type} [Fintype P] [Fintype Q] (v : P → ℝ) (u : Q → ℝ)
    (hv : ∀ c, 0 ≤ v c) (hu : ∀ a, 0 ≤ u a) (h : (∑ a : Q, u a) + (∑ c : P, v c) = 1) :
    IsLottery (fun b : Sum P Q => Sum.elim v u b) := by
  refine ⟨?_, ?_⟩
  · intro b
    rcases b with c | a
    · exact hv c
    · exact hu a
  · have h1 : ∑ b : Sum P Q, Sum.elim v u b = (∑ c : P, v c) + ∑ a : Q, u a :=
      sum_type_split (fun b : Sum P Q => Sum.elim v u b)
    exact h1.trans ((add_comm _ _).trans h)

/- Optimal guarantees of measurable procedures. -/

/-- Some measurable procedure under the prescribed observation law nu guarantees v in every
    state. The test H is zero-one valued in all uses, so the bound is on a probability. -/
def MeasuredFloor {S P O : Type} [MeasurableSpace O] (nu : MeasureTheory.Measure O)
    (H : S → P → ℝ) (v : ℝ) : Prop :=
  ∃ (W R : Type) (_mW : MeasurableSpace W) (_iR : Fintype R)
    (law : S → MeasureTheory.Measure W) (mu : MeasureTheory.Measure W) (obs : W → O)
    (rho : R → ℝ) (act : W → R → P),
    (IsDevice nu law mu obs rho ∧ Readable act) ∧
      ∀ s : S, v ≤ drawProb (law s) rho (fun w r => H s (act w r) = 1)

theorem lottery_of_measured {S P O : Type} [Fintype P] [DecidableEq P] [MeasurableSpace O]
    {nu : MeasureTheory.Measure O} (H : S → P → ℝ)
    (hH : ∀ (s : S) (c : P), H s c = 0 ∨ H s c = 1) {v : ℝ} (h : MeasuredFloor nu H v) :
    LotteryFloor H v := by
  rcases h with ⟨W, R, mW, iR, law, mu, obs, rho, act, ⟨⟨hmu, hlaw, _, hrho⟩, hact⟩, hv⟩
  refine ⟨planLaw mu rho act, plan_lottery mu hmu rho hrho act hact, ?_⟩
  intro s
  have h1 := hv s
  rw [hlaw s] at h1
  have h2 := draw_test mu hmu rho act hact (H s) (hH s)
  exact h1.trans (le_of_eq h2)

theorem measured_of_lottery {S P O : Type} [iP : Fintype P] [mO : MeasurableSpace O]
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu)
    (H : S → P → ℝ) (hH : ∀ (s : S) (c : P), H s c = 0 ∨ H s c = 1) {v : ℝ}
    (h : LotteryFloor H v) : MeasuredFloor nu H v := by
  rcases h with ⟨p, hp, hv⟩
  refine ⟨O, P, mO, iP, fun _ : S => nu, nu, fun o : O => o, p, fun (_w : O) (c : P) => c,
    ⟨trivial_device nu hnu p hp, fun r c => const_event (r = c)⟩, ?_⟩
  intro s
  exact (hv s).trans (le_of_eq (ignore_draw nu hnu p (H s) (hH s)).symm)

/-- Arbitrary measurable procedures guarantee exactly what finite lotteries guarantee. -/
theorem measured_floor_iff {S P O : Type} [Fintype P] [DecidableEq P] [MeasurableSpace O]
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu)
    (H : S → P → ℝ) (hH : ∀ (s : S) (c : P), H s c = 0 ∨ H s c = 1) (v : ℝ) :
    Iff (LotteryFloor H v) (MeasuredFloor nu H v) :=
  ⟨fun h => measured_of_lottery hnu H hH h, fun h => lottery_of_measured H hH h⟩

/-- The optimal unassisted value is the best guarantee over all measurable procedures. -/
theorem free_value_measured_iff {S A O : Type} [Fintype S] [Nonempty S] [Fintype A]
    [DecidableEq A] [MeasurableSpace O] (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) (x : ℝ) :
    Iff (IsFreeValue ok x)
      (IsBestFloor (MeasuredFloor nu (fun (s : S) (a : A) => hit ok s a)) x) := by
  have h1 : Iff (IsFreeValue ok x)
      (IsBestFloor (LotteryFloor (fun (s : S) (a : A) => hit ok s a)) x) :=
    best_floor_iff (fun (s : S) (a : A) => hit ok s a) x
  have h2 : Iff (IsBestFloor (LotteryFloor (fun (s : S) (a : A) => hit ok s a)) x)
      (IsBestFloor (MeasuredFloor nu (fun (s : S) (a : A) => hit ok s a)) x) :=
    best_floor_transfer (fun v : ℝ => measured_floor_iff hnu
      (fun (s : S) (a : A) => hit ok s a) (fun s a => hit_zero_one ok s a) v) x
  exact h1.trans h2

/-- The optimal full-purchase value is the best guarantee over all measurable procedures that
    always purchase. -/
theorem paid_value_measured_iff {S A O : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace O] (k : ℕ) (ok : S → A → Bool)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) (y : ℝ) :
    Iff (IsPaidValue k ok y)
      (IsBestFloor (MeasuredFloor nu (fun (s : S) (c : Paid S A k) => paidHit ok s c)) y) := by
  have h1 : Iff (IsPaidValue k ok y)
      (IsBestFloor (LotteryFloor (fun (s : S) (c : Paid S A k) => paidHit ok s c)) y) :=
    best_floor_iff (fun (s : S) (c : Paid S A k) => paidHit ok s c) y
  have h2 : Iff
      (IsBestFloor (LotteryFloor (fun (s : S) (c : Paid S A k) => paidHit ok s c)) y)
      (IsBestFloor (MeasuredFloor nu (fun (s : S) (c : Paid S A k) => paidHit ok s c)) y) :=
    best_floor_transfer (fun v : ℝ => measured_floor_iff hnu
      (fun (s : S) (c : Paid S A k) => paidHit ok s c)
      (fun s c => paid_hit_zero_one ok s c) v) y
  exact h1.trans h2

/-- x and y are the operational optima without purchase and under full purchase. -/
def MeasuredValues {S A O : Type} [MeasurableSpace O] (k : ℕ) (ok : S → A → Bool)
    (nu : MeasureTheory.Measure O) (x y : ℝ) : Prop :=
  IsBestFloor (MeasuredFloor nu (fun (s : S) (a : A) => hit ok s a)) x ∧
    IsBestFloor (MeasuredFloor nu (fun (s : S) (c : Paid S A k) => paidHit ok s c)) y

theorem measured_values_iff {S A O : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace O] (k : ℕ) (ok : S → A → Bool)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) (x y : ℝ) :
    Iff (IsFreeValue ok x ∧ IsPaidValue k ok y) (MeasuredValues k ok nu x y) := by
  have h1 := free_value_measured_iff ok hnu x
  have h2 := paid_value_measured_iff k ok hnu y
  constructor
  · intro h
    exact ⟨h1.mp h.1, h2.mp h.2⟩
  · intro h
    exact ⟨h1.mpr h.1, h2.mpr h.2⟩

/- Joint, refitting and separately minimax procedures on arbitrary probability spaces. -/

/-- Joint procedures. Each realization purchases some plan or plays an unpaid action. -/
def MeasuredJoint {S A O : Type} [MeasurableSpace O] (k : ℕ) (ok : S → A → Bool)
    (nu : MeasureTheory.Measure O) (t q : ℝ) : Prop :=
  ∃ (W R : Type) (_mW : MeasurableSpace W) (_iR : Fintype R)
    (law : S → MeasureTheory.Measure W) (mu : MeasureTheory.Measure W) (obs : W → O)
    (rho : R → ℝ) (act : W → R → Sum (Paid S A k) A),
    (IsDevice nu law mu obs rho ∧ Readable act) ∧
    (∀ s : S, t ≤ drawProb (law s) rho (fun w r => jointHit ok s (act w r) = 1)) ∧
    drawProb mu rho (fun w r => purchased (act w r) = 1) = q

/-- Refitting procedures. One map returns the committed question, its original decoder and the
    deployed branch, so their dependence is retained. The question with its original decoder
    guarantees y. A purchasing branch keeps the question and changes only the decoder. -/
def MeasuredRefit {S A O : Type} [MeasurableSpace O] (k : ℕ) (ok : S → A → Bool)
    (nu : MeasureTheory.Measure O) (y t q : ℝ) : Prop :=
  ∃ (W R : Type) (_mW : MeasurableSpace W) (_iR : Fintype R)
    (law : S → MeasureTheory.Measure W) (mu : MeasureTheory.Measure W) (obs : W → O)
    (rho : R → ℝ) (plan : W → R → RefitAtom S A k),
    (IsDevice nu law mu obs rho ∧ Readable plan) ∧
    (∀ s : S, y ≤ drawProb (law s) rho (fun w r => paidHit ok s (plan w r).1 = 1)) ∧
    (∀ s : S, t ≤ drawProb (law s) rho
      (fun w r => refitHit ok s (plan w r).1.1 (plan w r).2 = 1)) ∧
    drawProb mu rho (fun w r => purchased (plan w r).2 = 1) = q

/-- Procedures with separately minimax branches. The unpaid branch succeeds with probability at
    least (1-q)x and the purchasing branch with probability at least qy in every state. No
    conditional probability is formed, so q = 0 and q = 1 are included. -/
def MeasuredSeparate {S A O : Type} [MeasurableSpace O] (k : ℕ) (ok : S → A → Bool)
    (nu : MeasureTheory.Measure O) (x y t q : ℝ) : Prop :=
  ∃ (W R : Type) (_mW : MeasurableSpace W) (_iR : Fintype R)
    (law : S → MeasureTheory.Measure W) (mu : MeasureTheory.Measure W) (obs : W → O)
    (rho : R → ℝ) (act : W → R → Sum (Paid S A k) A),
    (IsDevice nu law mu obs rho ∧ Readable act) ∧
    (∀ s : S, (1 - q) * x ≤
      drawProb (law s) rho (fun w r => freeBranchHit ok s (act w r) = 1)) ∧
    (∀ s : S, q * y ≤
      drawProb (law s) rho (fun w r => paidBranchHit ok s (act w r) = 1)) ∧
    (∀ s : S, t ≤ drawProb (law s) rho (fun w r => jointHit ok s (act w r) = 1)) ∧
    drawProb mu rho (fun w r => purchased (act w r) = 1) = q

/- Finite private randomness suffices and may ignore the prescribed observation. -/

theorem measured_joint_intro {S A O R : Type} [mO : MeasurableSpace O] [iR : Fintype R]
    {k : ℕ} (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) {t q : ℝ} (rho : R → ℝ)
    (hrho : IsLottery rho) (act : R → Sum (Paid S A k) A)
    (h2 : ∀ s : S, t ≤ ∑ r : R, rho r * jointHit ok s (act r))
    (h3 : ∑ r : R, rho r * purchased (act r) = q) : MeasuredJoint k ok nu t q := by
  refine ⟨O, R, mO, iR, fun _ : S => nu, nu, fun o : O => o, rho,
    fun (_w : O) (r : R) => act r,
    ⟨trivial_device nu hnu rho hrho, fun r c => const_event (act r = c)⟩, ?_, ?_⟩
  · intro s
    exact (h2 s).trans (le_of_eq (ignore_draw nu hnu rho (fun r : R => jointHit ok s (act r))
      (fun r => joint_hit_zero_one ok s (act r))).symm)
  · exact (ignore_draw nu hnu rho (fun r : R => purchased (act r))
      (fun r => purchased_zero_one (act r))).trans h3

theorem measured_refit_intro {S A O R : Type} [mO : MeasurableSpace O] [iR : Fintype R]
    {k : ℕ} (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) {y t q : ℝ} (rho : R → ℝ)
    (hrho : IsLottery rho) (plan : R → RefitAtom S A k)
    (h1 : ∀ s : S, y ≤ ∑ r : R, rho r * paidHit ok s (plan r).1)
    (h2 : ∀ s : S, t ≤ ∑ r : R, rho r * refitHit ok s (plan r).1.1 (plan r).2)
    (h3 : ∑ r : R, rho r * purchased (plan r).2 = q) : MeasuredRefit k ok nu y t q := by
  refine ⟨O, R, mO, iR, fun _ : S => nu, nu, fun o : O => o, rho,
    fun (_w : O) (r : R) => plan r,
    ⟨trivial_device nu hnu rho hrho, fun r c => const_event (plan r = c)⟩, ?_, ?_, ?_⟩
  · intro s
    exact (h1 s).trans (le_of_eq (ignore_draw nu hnu rho
      (fun r : R => paidHit ok s (plan r).1)
      (fun r => paid_hit_zero_one ok s (plan r).1)).symm)
  · intro s
    exact (h2 s).trans (le_of_eq (ignore_draw nu hnu rho
      (fun r : R => refitHit ok s (plan r).1.1 (plan r).2)
      (fun r => refit_hit_zero_one ok s (plan r).1.1 (plan r).2)).symm)
  · exact (ignore_draw nu hnu rho (fun r : R => purchased (plan r).2)
      (fun r => purchased_zero_one (plan r).2)).trans h3

theorem measured_separate_draw {S A O R : Type} [mO : MeasurableSpace O] [iR : Fintype R]
    {k : ℕ} (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) {x y t q : ℝ} (rho : R → ℝ)
    (hrho : IsLottery rho) (act : R → Sum (Paid S A k) A)
    (h1 : ∀ s : S, (1 - q) * x ≤ ∑ r : R, rho r * freeBranchHit ok s (act r))
    (h2 : ∀ s : S, q * y ≤ ∑ r : R, rho r * paidBranchHit ok s (act r))
    (h3 : ∀ s : S, t ≤ ∑ r : R, rho r * jointHit ok s (act r))
    (h4 : ∑ r : R, rho r * purchased (act r) = q) : MeasuredSeparate k ok nu x y t q := by
  refine ⟨O, R, mO, iR, fun _ : S => nu, nu, fun o : O => o, rho,
    fun (_w : O) (r : R) => act r,
    ⟨trivial_device nu hnu rho hrho, fun r c => const_event (act r = c)⟩, ?_, ?_, ?_, ?_⟩
  · intro s
    exact (h1 s).trans (le_of_eq (ignore_draw nu hnu rho
      (fun r : R => freeBranchHit ok s (act r))
      (fun r => free_branch_zero_one ok s (act r))).symm)
  · intro s
    exact (h2 s).trans (le_of_eq (ignore_draw nu hnu rho
      (fun r : R => paidBranchHit ok s (act r))
      (fun r => paid_branch_zero_one ok s (act r))).symm)
  · intro s
    exact (h3 s).trans (le_of_eq (ignore_draw nu hnu rho (fun r : R => jointHit ok s (act r))
      (fun r => joint_hit_zero_one ok s (act r))).symm)
  · exact (ignore_draw nu hnu rho (fun r : R => purchased (act r))
      (fun r => purchased_zero_one (act r))).trans h4

/- Joint procedures. -/

theorem joint_of_measured {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [MeasurableSpace O] {k : ℕ} (ok : S → A → Bool)
    {nu : MeasureTheory.Measure O} {t q : ℝ} (h : MeasuredJoint k ok nu t q) :
    JointRate k ok t q := by
  rcases h with ⟨W, R, mW, iR, law, mu, obs, rho, act, ⟨⟨hmu, hlaw, _, hrho⟩, hact⟩, ht, hq⟩
  have hw : IsLottery (planLaw mu rho act) := plan_lottery mu hmu rho hrho act hact
  have h1 : ∀ s : S, t ≤ ∑ b : Sum (Paid S A k) A,
      planLaw mu rho act b * jointHit ok s b := by
    intro s
    have h2 := ht s
    rw [hlaw s] at h2
    exact h2.trans (le_of_eq (draw_test mu hmu rho act hact
      (fun b : Sum (Paid S A k) A => jointHit ok s b) (fun b => joint_hit_zero_one ok s b)))
  have h3 : ∑ b : Sum (Paid S A k) A, planLaw mu rho act b * purchased b = q :=
    (draw_test mu hmu rho act hact (fun b : Sum (Paid S A k) A => purchased b)
      (fun b => purchased_zero_one b)).symm.trans hq
  have hpol := policy_of_parts ok (planLaw mu rho act)
    (fun (_b : Sum (Paid S A k) A) (c : Paid S A k) => c)
    (fun b : Sum (Paid S A k) A => b) hw h1 h3
  exact ⟨_, _, hpol⟩

theorem measured_of_joint {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [MeasurableSpace O] {k : ℕ} (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) {t q : ℝ} (h : JointRate k ok t q) :
    MeasuredJoint k ok nu t q := by
  rcases h with ⟨u, v, hp⟩
  refine measured_joint_intro ok hnu (fun b : Sum (Paid S A k) A => Sum.elim v u b)
    (branch_lottery v u (IsPolicy.paid_nonneg hp) (IsPolicy.free_nonneg hp)
      (IsPolicy.total hp)) (fun b : Sum (Paid S A k) A => b) ?_ ?_
  · intro s
    have h1 : ∑ b : Sum (Paid S A k) A, Sum.elim v u b * jointHit ok s b =
        paidSuccess ok v s + freeSuccess ok u s :=
      branch_sum v u (fun c : Paid S A k => paidHit ok s c) (fun a : A => hit ok s a)
    have h2 := IsPolicy.guarantee hp s
    exact h2.trans (le_of_eq ((add_comm _ _).trans h1.symm))
  · have h1 : ∑ b : Sum (Paid S A k) A, Sum.elim v u b * purchased b =
        (∑ c : Paid S A k, v c * (1 : ℝ)) + ∑ a : A, u a * (0 : ℝ) :=
      branch_sum v u (fun _ : Paid S A k => (1 : ℝ)) (fun _ : A => (0 : ℝ))
    have h2 : ∑ c : Paid S A k, v c * (1 : ℝ) = ∑ c : Paid S A k, v c := one_test v
    have h3 : ∑ a : A, u a * (0 : ℝ) = 0 := zero_test u
    have h4 : ∑ c : Paid S A k, v c = q := IsPolicy.rate hp
    have h5 : ∑ b : Sum (Paid S A k) A, Sum.elim v u b * purchased b = q := by linarith
    exact h5

/-- Joint procedures on arbitrary probability spaces have exactly the finite mass rates. -/
theorem joint_measured_iff {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [MeasurableSpace O] (k : ℕ) (ok : S → A → Bool)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) (t q : ℝ) :
    Iff (JointRate k ok t q) (MeasuredJoint k ok nu t q) :=
  ⟨fun h => measured_of_joint ok hnu h, fun h => joint_of_measured ok h⟩

/- Refitting procedures. -/

theorem refit_of_measured {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [MeasurableSpace O] {k : ℕ} (ok : S → A → Bool)
    {nu : MeasureTheory.Measure O} {y t q : ℝ} (h : MeasuredRefit k ok nu y t q) :
    RefitRate k ok y t q := by
  rcases h with
    ⟨W, R, mW, iR, law, mu, obs, rho, plan, ⟨⟨hmu, hlaw, _, hrho⟩, hplan⟩, hy, ht, hq⟩
  have hw : IsLottery (planLaw mu rho plan) := plan_lottery mu hmu rho hrho plan hplan
  have h1 : ∀ s : S, y ≤ ∑ i : RefitAtom S A k,
      planLaw mu rho plan i * paidHit ok s (askWith i.1.1 i.1.2) := by
    intro s
    have h2 := hy s
    rw [hlaw s] at h2
    exact h2.trans (le_of_eq (draw_test mu hmu rho plan hplan
      (fun i : RefitAtom S A k => paidHit ok s i.1) (fun i => paid_hit_zero_one ok s i.1)))
  have h3 : ∀ s : S, t ≤ ∑ i : RefitAtom S A k,
      planLaw mu rho plan i * refitHit ok s i.1.1 i.2 := by
    intro s
    have h2 := ht s
    rw [hlaw s] at h2
    exact h2.trans (le_of_eq (draw_test mu hmu rho plan hplan
      (fun i : RefitAtom S A k => refitHit ok s i.1.1 i.2)
      (fun i => refit_hit_zero_one ok s i.1.1 i.2)))
  have h4 : ∑ i : RefitAtom S A k, planLaw mu rho plan i * purchased i.2 = q :=
    (draw_test mu hmu rho plan hplan (fun i : RefitAtom S A k => purchased i.2)
      (fun i => purchased_zero_one i.2)).symm.trans hq
  exact refit_of_indexed ok (planLaw mu rho plan) (fun i : RefitAtom S A k => i.1.1)
    (fun i : RefitAtom S A k => i.1.2) (fun i : RefitAtom S A k => i.2) hw h1 h3 h4

theorem measured_of_refit {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [MeasurableSpace O] {k : ℕ} (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) {y t q : ℝ} (h : RefitRate k ok y t q) :
    MeasuredRefit k ok nu y t q := by
  rcases h with ⟨m, u, v, hm, hy, hd, hp⟩
  rcases refit_realization m u v hm (IsPolicy.free_nonneg hp) (IsPolicy.paid_nonneg hp)
    (IsPolicy.total hp) hd with ⟨w, hw0, hw1, hw2⟩
  have e1 : ∑ i : RefitAtom S A k, w i * (1 : ℝ) = ∑ c : Paid S A k, m c * (1 : ℝ) :=
    hw1 (fun _ : Paid S A k => (1 : ℝ))
  have e2 : ∑ i : RefitAtom S A k, w i * (1 : ℝ) = ∑ i : RefitAtom S A k, w i := one_test w
  have e3 : ∑ i : RefitAtom S A k, w i = 1 := e2.symm.trans (e1.trans (mass_one hm))
  have hw : IsLottery w := ⟨hw0, e3⟩
  have y1 : ∀ s : S, ∑ i : RefitAtom S A k, w i * paidHit ok s i.1 = paidSuccess ok m s :=
    fun s => hw1 (fun c : Paid S A k => paidHit ok s c)
  have t1 : ∀ s : S, ∑ i : RefitAtom S A k, w i * refitHit ok s i.1.1 i.2 =
      paidSuccess ok v s + freeSuccess ok u s :=
    fun s => hw2 (fun c : Paid S A k => paidHit ok s c) (fun a : A => hit ok s a)
  have q1 : ∑ i : RefitAtom S A k, w i * purchased i.2 =
      (∑ c : Paid S A k, v c * (1 : ℝ)) + ∑ a : A, u a * (0 : ℝ) :=
    hw2 (fun _ : Paid S A k => (1 : ℝ)) (fun _ : A => (0 : ℝ))
  have q2 : ∑ c : Paid S A k, v c * (1 : ℝ) = ∑ c : Paid S A k, v c := one_test v
  have q3 : ∑ a : A, u a * (0 : ℝ) = 0 := zero_test u
  have q4 : ∑ c : Paid S A k, v c = q := IsPolicy.rate hp
  have q5 : ∑ i : RefitAtom S A k, w i * purchased i.2 = q := by linarith
  refine measured_refit_intro ok hnu w hw (fun i : RefitAtom S A k => i) ?_ ?_ ?_
  · intro s
    exact (hy s).trans (le_of_eq (y1 s).symm)
  · intro s
    exact (IsPolicy.guarantee hp s).trans (le_of_eq ((add_comm _ _).trans (t1 s).symm))
  · exact q5

/-- Refitting procedures on arbitrary probability spaces have exactly the finite mass
    rates. -/
theorem refit_measured_iff {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [MeasurableSpace O] (k : ℕ) (ok : S → A → Bool)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu)
    (y t q : ℝ) : Iff (RefitRate k ok y t q) (MeasuredRefit k ok nu y t q) :=
  ⟨fun h => measured_of_refit ok hnu h, fun h => refit_of_measured ok h⟩

/- Separately minimax branches. -/

/-- Normalization of a branch of total mass c whose success is at least cz. If c is zero the
    branch is never used and any optimal lottery is supplied in its place. -/
theorem scaled_lottery {I S : Type} [Fintype I] (F : S → I → ℝ) {c z : ℝ} (u : I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hc : ∑ i : I, u i = c) (hf : ∀ s, c * z ≤ ∑ i : I, u i * F s i)
    (h0 : ∃ p : I → ℝ, IsLottery p ∧ ∀ s, z ≤ ∑ i : I, p i * F s i) :
    ∃ p : I → ℝ, IsLottery p ∧ (∀ s, z ≤ ∑ i : I, p i * F s i) ∧ ∀ i, u i = c * p i := by
  by_cases h : c = 0
  · rcases h0 with ⟨p, hp, hz⟩
    refine ⟨p, hp, hz, ?_⟩
    intro i
    have h1 : u i ≤ ∑ j : I, u j := weight_le_sum hu i
    have h2 : 0 ≤ u i := hu i
    have h3 : u i = 0 := by linarith
    rw [h3, h, zero_mul]
  · have h1 : 0 ≤ ∑ i : I, u i := Finset.sum_nonneg (fun i _ => hu i)
    have h2 : 0 ≤ c := by linarith
    have hpos : 0 < c := lt_of_le_of_ne h2 (fun e => h e.symm)
    have hcc : c * (1 / c) = 1 := unit_cancel h
    have hinv : 0 < 1 / c := one_div_pos.mpr hpos
    refine ⟨fun i : I => 1 / c * u i, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i
      exact mul_nonneg (le_of_lt hinv) (hu i)
    · have e : ∑ i : I, 1 / c * u i = 1 / c * (∑ i : I, u i) := by
        rw [Finset.mul_sum]
      have e2 : 1 / c * (∑ i : I, u i) = 1 := by
        rw [hc, mul_comm]
        exact hcc
      exact e.trans e2
    · intro s
      have e : ∑ i : I, 1 / c * u i * F s i = 1 / c * (∑ i : I, u i * F s i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
      have e2 : 1 / c * (c * z) = z := by
        rw [← mul_assoc, mul_comm (1 / c) c, hcc, one_mul]
      have e3 : 1 / c * (c * z) ≤ 1 / c * (∑ i : I, u i * F s i) :=
        mul_le_mul_of_nonneg_left (hf s) (le_of_lt hinv)
      exact (le_of_eq e2.symm).trans (e3.trans (le_of_eq e.symm))
    · intro i
      have e : c * (1 / c * u i) = u i := by
        rw [← mul_assoc, hcc, one_mul]
      exact e.symm

/-- Branch masses with scaled guarantees give separately minimax branches, including the
    endpoints q = 0 and q = 1. -/
theorem separate_of_masses {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {x y t q : ℝ} (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y)
    (u : A → ℝ) (v : Paid S A k → ℝ) (hu : ∀ a, 0 ≤ u a) (hv : ∀ c, 0 ≤ v c)
    (hut : ∑ a : A, u a = 1 - q) (hvt : ∑ c : Paid S A k, v c = q)
    (h1 : ∀ s, (1 - q) * x ≤ freeSuccess ok u s) (h2 : ∀ s, q * y ≤ paidSuccess ok v s)
    (ht : ∀ s, t ≤ freeSuccess ok u s + paidSuccess ok v s) :
    SeparateRate k ok x y t q := by
  have n1 : 0 ≤ ∑ c : Paid S A k, v c := Finset.sum_nonneg (fun c _ => hv c)
  have n2 : 0 ≤ ∑ a : A, u a := Finset.sum_nonneg (fun a _ => hu a)
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  rcases scaled_lottery (fun (s : S) (a : A) => hit ok s a) u hu hut h1 hx.1 with
    ⟨p, hp, hpx, hpu⟩
  rcases scaled_lottery (fun (s : S) (c : Paid S A k) => paidHit ok s c) v hv hvt h2 hy.1 with
    ⟨m, hm, hmy, hmv⟩
  refine ⟨p, m, hq0, hq1, hp, hm, hpx, hmy, ?_⟩
  intro s
  have eu : u = fun a : A => (1 - q) * p a := funext hpu
  have ev : v = fun c : Paid S A k => q * m c := funext hmv
  have e1 : freeSuccess ok u s = (1 - q) * freeSuccess ok p s :=
    (congrArg (fun z : A → ℝ => freeSuccess ok z s) eu).trans
      (freeSuccess_smul ok (1 - q) p s)
  have e2 : paidSuccess ok v s = q * paidSuccess ok m s :=
    (congrArg (fun z : Paid S A k → ℝ => paidSuccess ok z s) ev).trans
      (paidSuccess_smul ok q m s)
  have h := ht s
  rw [e1, e2] at h
  exact h

theorem separate_of_branches {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {x y t q : ℝ} (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y)
    (w : Sum (Paid S A k) A → ℝ) (hw : IsLottery w)
    (h1 : ∀ s, (1 - q) * x ≤ ∑ b : Sum (Paid S A k) A, w b * freeBranchHit ok s b)
    (h2 : ∀ s, q * y ≤ ∑ b : Sum (Paid S A k) A, w b * paidBranchHit ok s b)
    (h3 : ∀ s, t ≤ ∑ b : Sum (Paid S A k) A, w b * jointHit ok s b)
    (h4 : ∑ b : Sum (Paid S A k) A, w b * purchased b = q) :
    SeparateRate k ok x y t q := by
  have e1 : ∀ s : S, ∑ b : Sum (Paid S A k) A, w b * freeBranchHit ok s b =
      (∑ c : Paid S A k, w (Sum.inl c) * (0 : ℝ)) +
        freeSuccess ok (fun a : A => w (Sum.inr a)) s :=
    fun s => branch_split w (fun _ : Paid S A k => (0 : ℝ)) (fun a : A => hit ok s a)
  have e2 : ∀ s : S, ∑ b : Sum (Paid S A k) A, w b * paidBranchHit ok s b =
      paidSuccess ok (fun c : Paid S A k => w (Sum.inl c)) s +
        ∑ a : A, w (Sum.inr a) * (0 : ℝ) :=
    fun s => branch_split w (fun c : Paid S A k => paidHit ok s c) (fun _ : A => (0 : ℝ))
  have e3 : ∀ s : S, ∑ b : Sum (Paid S A k) A, w b * jointHit ok s b =
      paidSuccess ok (fun c : Paid S A k => w (Sum.inl c)) s +
        freeSuccess ok (fun a : A => w (Sum.inr a)) s :=
    fun s => branch_split w (fun c : Paid S A k => paidHit ok s c) (fun a : A => hit ok s a)
  have e4 : ∑ b : Sum (Paid S A k) A, w b * purchased b =
      (∑ c : Paid S A k, w (Sum.inl c) * (1 : ℝ)) + ∑ a : A, w (Sum.inr a) * (0 : ℝ) :=
    branch_split w (fun _ : Paid S A k => (1 : ℝ)) (fun _ : A => (0 : ℝ))
  have z1 : ∑ c : Paid S A k, w (Sum.inl c) * (0 : ℝ) = 0 :=
    zero_test (fun c : Paid S A k => w (Sum.inl c))
  have z2 : ∑ a : A, w (Sum.inr a) * (0 : ℝ) = 0 := zero_test (fun a : A => w (Sum.inr a))
  have z3 : ∑ c : Paid S A k, w (Sum.inl c) * (1 : ℝ) = ∑ c : Paid S A k, w (Sum.inl c) :=
    one_test (fun c : Paid S A k => w (Sum.inl c))
  have e5 : ∑ b : Sum (Paid S A k) A, w b =
      (∑ c : Paid S A k, w (Sum.inl c)) + ∑ a : A, w (Sum.inr a) := sum_type_split w
  have e6 : ∑ b : Sum (Paid S A k) A, w b = 1 := hw.2
  have hvt : ∑ c : Paid S A k, w (Sum.inl c) = q := by linarith
  have hut : ∑ a : A, w (Sum.inr a) = 1 - q := by linarith
  refine separate_of_masses ok hx hy (fun a : A => w (Sum.inr a))
    (fun c : Paid S A k => w (Sum.inl c)) (fun a => hw.1 (Sum.inr a))
    (fun c => hw.1 (Sum.inl c)) hut hvt ?_ ?_ ?_
  · intro s
    have a1 := h1 s
    have a2 := e1 s
    linarith
  · intro s
    have a1 := h2 s
    have a2 := e2 s
    linarith
  · intro s
    have a1 := h3 s
    have a2 := e3 s
    linarith

theorem separate_of_measured {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [MeasurableSpace O] {k : ℕ} (ok : S → A → Bool)
    {nu : MeasureTheory.Measure O} {x y t q : ℝ} (hx : IsFreeValue ok x)
    (hy : IsPaidValue k ok y) (h : MeasuredSeparate k ok nu x y t q) :
    SeparateRate k ok x y t q := by
  rcases h with
    ⟨W, R, mW, iR, law, mu, obs, rho, act, ⟨⟨hmu, hlaw, _, hrho⟩, hact⟩, h1, h2, ht, hq⟩
  have hw : IsLottery (planLaw mu rho act) := plan_lottery mu hmu rho hrho act hact
  refine separate_of_branches ok hx hy (planLaw mu rho act) hw ?_ ?_ ?_ ?_
  · intro s
    have h3 := h1 s
    rw [hlaw s] at h3
    exact h3.trans (le_of_eq (draw_test mu hmu rho act hact
      (fun b : Sum (Paid S A k) A => freeBranchHit ok s b)
      (fun b => free_branch_zero_one ok s b)))
  · intro s
    have h3 := h2 s
    rw [hlaw s] at h3
    exact h3.trans (le_of_eq (draw_test mu hmu rho act hact
      (fun b : Sum (Paid S A k) A => paidBranchHit ok s b)
      (fun b => paid_branch_zero_one ok s b)))
  · intro s
    have h3 := ht s
    rw [hlaw s] at h3
    exact h3.trans (le_of_eq (draw_test mu hmu rho act hact
      (fun b : Sum (Paid S A k) A => jointHit ok s b)
      (fun b => joint_hit_zero_one ok s b)))
  · exact (draw_test mu hmu rho act hact (fun b : Sum (Paid S A k) A => purchased b)
      (fun b => purchased_zero_one b)).symm.trans hq

theorem measured_separate_of_masses {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [MeasurableSpace O] {k : ℕ} (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) {x y t q : ℝ} (u : A → ℝ)
    (v : Paid S A k → ℝ) (hu : ∀ a, 0 ≤ u a) (hv : ∀ c, 0 ≤ v c)
    (hut : ∑ a : A, u a = 1 - q) (hvt : ∑ c : Paid S A k, v c = q)
    (h1 : ∀ s, (1 - q) * x ≤ freeSuccess ok u s) (h2 : ∀ s, q * y ≤ paidSuccess ok v s)
    (ht : ∀ s, t ≤ freeSuccess ok u s + paidSuccess ok v s) :
    MeasuredSeparate k ok nu x y t q := by
  have tot : (∑ a : A, u a) + (∑ c : Paid S A k, v c) = 1 := by linarith
  have z1 : ∑ c : Paid S A k, v c * (0 : ℝ) = 0 := zero_test v
  have z2 : ∑ a : A, u a * (0 : ℝ) = 0 := zero_test u
  have z3 : ∑ c : Paid S A k, v c * (1 : ℝ) = ∑ c : Paid S A k, v c := one_test v
  refine measured_separate_draw ok hnu (fun b : Sum (Paid S A k) A => Sum.elim v u b)
    (branch_lottery v u hv hu tot) (fun b : Sum (Paid S A k) A => b) ?_ ?_ ?_ ?_
  · intro s
    have e : ∑ b : Sum (Paid S A k) A, Sum.elim v u b * freeBranchHit ok s b =
        (∑ c : Paid S A k, v c * (0 : ℝ)) + freeSuccess ok u s :=
      branch_sum v u (fun _ : Paid S A k => (0 : ℝ)) (fun a : A => hit ok s a)
    have a1 := h1 s
    have a2 : (1 - q) * x ≤
        ∑ b : Sum (Paid S A k) A, Sum.elim v u b * freeBranchHit ok s b := by linarith
    exact a2
  · intro s
    have e : ∑ b : Sum (Paid S A k) A, Sum.elim v u b * paidBranchHit ok s b =
        paidSuccess ok v s + ∑ a : A, u a * (0 : ℝ) :=
      branch_sum v u (fun c : Paid S A k => paidHit ok s c) (fun _ : A => (0 : ℝ))
    have a1 := h2 s
    have a2 : q * y ≤
        ∑ b : Sum (Paid S A k) A, Sum.elim v u b * paidBranchHit ok s b := by linarith
    exact a2
  · intro s
    have e : ∑ b : Sum (Paid S A k) A, Sum.elim v u b * jointHit ok s b =
        paidSuccess ok v s + freeSuccess ok u s :=
      branch_sum v u (fun c : Paid S A k => paidHit ok s c) (fun a : A => hit ok s a)
    have a1 := ht s
    have a2 : t ≤ ∑ b : Sum (Paid S A k) A, Sum.elim v u b * jointHit ok s b := by linarith
    exact a2
  · have e : ∑ b : Sum (Paid S A k) A, Sum.elim v u b * purchased b =
        (∑ c : Paid S A k, v c * (1 : ℝ)) + ∑ a : A, u a * (0 : ℝ) :=
      branch_sum v u (fun _ : Paid S A k => (1 : ℝ)) (fun _ : A => (0 : ℝ))
    have a2 : ∑ b : Sum (Paid S A k) A, Sum.elim v u b * purchased b = q := by linarith
    exact a2

theorem measured_of_separate {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [MeasurableSpace O] {k : ℕ} (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) {x y t q : ℝ}
    (h : SeparateRate k ok x y t q) : MeasuredSeparate k ok nu x y t q := by
  rcases h with ⟨p, m, hq0, hq1, hp, hm, hpx, hmy, ht⟩
  have hq2 : 0 ≤ 1 - q := by linarith
  have su : ∑ a : A, (1 - q) * p a = 1 - q := by
    have e : ∑ a : A, (1 - q) * p a = (1 - q) * (∑ a : A, p a) := by
      rw [Finset.mul_sum]
    have e2 : ∑ a : A, p a = 1 := hp.2
    rw [e2, mul_one] at e
    exact e
  have sv : ∑ c : Paid S A k, q * m c = q := by
    have e : ∑ c : Paid S A k, q * m c = q * (∑ c : Paid S A k, m c) := by
      rw [Finset.mul_sum]
    have e2 : ∑ c : Paid S A k, m c = 1 := hm.2
    rw [e2, mul_one] at e
    exact e
  have f1 : ∀ s : S, freeSuccess ok (fun a : A => (1 - q) * p a) s =
      (1 - q) * freeSuccess ok p s := fun s => freeSuccess_smul ok (1 - q) p s
  have f2 : ∀ s : S, paidSuccess ok (fun c : Paid S A k => q * m c) s =
      q * paidSuccess ok m s := fun s => paidSuccess_smul ok q m s
  refine measured_separate_of_masses ok hnu (fun a : A => (1 - q) * p a)
    (fun c : Paid S A k => q * m c) (fun a => mul_nonneg hq2 (hp.1 a))
    (fun c => mul_nonneg hq0 (hm.1 c)) su sv ?_ ?_ ?_
  · intro s
    have a1 : (1 - q) * x ≤ (1 - q) * freeSuccess ok p s :=
      mul_le_mul_of_nonneg_left (hpx s) hq2
    exact a1.trans (le_of_eq (f1 s).symm)
  · intro s
    have a1 : q * y ≤ q * paidSuccess ok m s := mul_le_mul_of_nonneg_left (hmy s) hq0
    exact a1.trans (le_of_eq (f2 s).symm)
  · intro s
    have a1 := ht s
    have a2 := f1 s
    have a3 := f2 s
    linarith

/-- The mass formulation of separately minimax branches is exactly the operational one, for
    every purchase probability including zero and one. -/
theorem separate_measured_iff {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [MeasurableSpace O] (k : ℕ) (ok : S → A → Bool)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) {x y : ℝ}
    (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y) (t q : ℝ) :
    Iff (SeparateRate k ok x y t q) (MeasuredSeparate k ok nu x y t q) :=
  ⟨fun h => measured_of_separate ok hnu h, fun h => separate_of_measured ok hx hy h⟩

/- The frontier with operational optima and operational minima throughout. -/

theorem nonempty_of_free_value {S A : Type} [Fintype A] (ok : S → A → Bool) {x : ℝ}
    (hx : IsFreeValue ok x) : Nonempty S := by
  rcases hx with ⟨⟨p, hp, _⟩, h⟩
  rcases h p hp with ⟨s, _⟩
  exact ⟨s⟩

/-- r is the ratio of the attained refitting and joint minima of some finite instance. The
    optimal values and both minima are taken over measurable procedures whose free observation
    has the prescribed law nu in every state. -/
def IsMeasuredRatio {O : Type} [MeasurableSpace O] (k : ℕ) (nu : MeasureTheory.Measure O)
    (r : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (_dA : DecidableEq A) (ok : S → A → Bool) (x y t a b : ℝ),
    Nonempty S ∧ MeasuredValues k ok nu x y ∧ x < t ∧ t ≤ y ∧
      IsMinRate (MeasuredJoint k ok nu t) a ∧ IsMinRate (MeasuredRefit k ok nu y t) b ∧
      r = b / a

/-- The same ratio with separately minimax branches in place of refitting. -/
def IsMeasuredSeparateRatio {O : Type} [MeasurableSpace O] (k : ℕ)
    (nu : MeasureTheory.Measure O) (r : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (_dA : DecidableEq A) (ok : S → A → Bool) (x y t a b : ℝ),
    Nonempty S ∧ MeasuredValues k ok nu x y ∧ x < t ∧ t ≤ y ∧
      IsMinRate (MeasuredJoint k ok nu t) a ∧ IsMinRate (MeasuredSeparate k ok nu x y t) b ∧
      r = b / a

theorem measured_ratio_mem {S A O : Type} [iS : Fintype S] [dS : DecidableEq S]
    [iA : Fintype A] [dA : DecidableEq A] [MeasurableSpace O] {k : ℕ} (hk : 2 ≤ k)
    (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) {x y t : ℝ} (hx : IsFreeValue ok x)
    (hy : IsPaidValue k ok y) (hxt : x < t) (hty : t ≤ y) :
    IsMeasuredRatio k nu (qR k ok y t / qJ k ok t) ∧
      IsMeasuredSeparateRatio k nu (qS k ok x y t / qJ k ok t) := by
  have hne : Nonempty S := nonempty_of_free_value ok hx
  have hv : MeasuredValues k ok nu x y := (measured_values_iff k ok hnu x y).mp ⟨hx, hy⟩
  rcases finite_rates_attained hk ok hx hy hxt hty with ⟨a, b, c, ha⟩
  rcases ha with ⟨⟨hJ, hR, hS⟩, _⟩
  have e := exact_infima ok hJ hR hS
  have mJ : IsMinRate (MeasuredJoint k ok nu t) a :=
    min_rate_transfer (fun q : ℝ => joint_measured_iff k ok hnu t q) hJ
  have mR : IsMinRate (MeasuredRefit k ok nu y t) b :=
    min_rate_transfer (fun q : ℝ => refit_measured_iff k ok hnu y t q) hR
  have mS : IsMinRate (MeasuredSeparate k ok nu x y t) c :=
    min_rate_transfer (fun q : ℝ => separate_measured_iff k ok hnu hx hy t q) hS
  constructor
  · refine ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, hne, hv, hxt, hty, mJ, mR, ?_⟩
    rw [e.1, e.2.1]
  · refine ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, c, hne, hv, hxt, hty, mJ, mS, ?_⟩
    rw [e.1, e.2.2]

theorem refit_ratio_of_measured {O : Type} [MeasurableSpace O] {k : ℕ} (hk : 2 ≤ k)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) {r : ℝ}
    (h : IsMeasuredRatio k nu r) : IsRefitRatio k r := by
  rcases h with
    ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, hne, hv, hxt, hty, mJ, mR, hr⟩
  have hxy := (measured_values_iff k ok hnu x y).mpr hv
  rcases finite_rates_attained hk ok hxy.1 hxy.2 hxt hty with ⟨a1, b1, c1, ha⟩
  rcases ha with ⟨⟨_, _, hS⟩, _⟩
  have hJ : IsMinRate (JointRate k ok t) a :=
    min_rate_transfer (fun q : ℝ => (joint_measured_iff k ok hnu t q).symm) mJ
  have hR : IsMinRate (RefitRate k ok y t) b :=
    min_rate_transfer (fun q : ℝ => (refit_measured_iff k ok hnu y t q).symm) mR
  have e := exact_infima ok hJ hR hS
  have h1 := refit_ratio_mem ok hxy.1 hxy.2 hxt hty
  rw [e.1, e.2.1, ← hr] at h1
  exact h1

theorem separate_ratio_of_measured {O : Type} [MeasurableSpace O] {k : ℕ} (hk : 2 ≤ k)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) {r : ℝ}
    (h : IsMeasuredSeparateRatio k nu r) : IsSeparateRatio k r := by
  rcases h with
    ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, hne, hv, hxt, hty, mJ, mS, hr⟩
  have hxy := (measured_values_iff k ok hnu x y).mpr hv
  rcases finite_rates_attained hk ok hxy.1 hxy.2 hxt hty with ⟨a1, b1, c1, ha⟩
  rcases ha with ⟨⟨_, hR, _⟩, _⟩
  have hJ : IsMinRate (JointRate k ok t) a :=
    min_rate_transfer (fun q : ℝ => (joint_measured_iff k ok hnu t q).symm) mJ
  have hS : IsMinRate (SeparateRate k ok x y t) b :=
    min_rate_transfer
      (fun q : ℝ => (separate_measured_iff k ok hnu hxy.1 hxy.2 t q).symm) mS
  have e := exact_infima ok hJ hR hS
  have h1 := separate_ratio_mem ok hxy.1 hxy.2 hxt hty
  rw [e.1, e.2.2, ← hr] at h1
  exact h1

theorem measured_ratio_iff {O : Type} [MeasurableSpace O] {k : ℕ} (hk : 2 ≤ k)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) (r : ℝ) :
    Iff (IsRefitRatio k r) (IsMeasuredRatio k nu r) := by
  constructor
  · intro h
    rcases h with ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty, hr⟩
    have h1 := (measured_ratio_mem hk ok hnu hx hy hxt hty).1
    rw [← hr] at h1
    exact h1
  · intro h
    exact refit_ratio_of_measured hk hnu h

theorem measured_separate_ratio_iff {O : Type} [MeasurableSpace O] {k : ℕ} (hk : 2 ≤ k)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) (r : ℝ) :
    Iff (IsSeparateRatio k r) (IsMeasuredSeparateRatio k nu r) := by
  constructor
  · intro h
    rcases h with ⟨S, A, iS, dS, iA, dA, ok, x, y, t, hx, hy, hxt, hty, hr⟩
    have h1 := (measured_ratio_mem hk ok hnu hx hy hxt hty).2
    rw [← hr] at h1
    exact h1
  · intro h
    exact separate_ratio_of_measured hk hnu h

/-- Both sharp unattained suprema for measurable procedures, under every prescribed observation
    law on an arbitrary measurable space. -/
theorem measured_frontier {O : Type} [MeasurableSpace O] {k : ℕ} (hk : 2 ≤ k)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) :
    IsUnattainedSup (IsMeasuredRatio k nu) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) ∧
      IsUnattainedSup (IsMeasuredSeparateRatio k nu)
        (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) :=
  ⟨sup_transfer (fun r : ℝ => measured_ratio_iff hk hnu r) (sharp_frontier hk).1,
    sup_transfer (fun r : ℝ => measured_separate_ratio_iff hk hnu r) (sharp_frontier hk).2⟩

/-- Some finite instance has N states with pairwise different acceptable sets and B actions.
    Over measurable procedures with observation law nu, its optimal values are x and y, its
    attained joint minimum at target t is a, its attained refitted and separate minima are b,
    and slack a in full-purchase optimality restores the joint minimum. -/
def HasMeasuredInstance {O : Type} [MeasurableSpace O] (nu : MeasureTheory.Measure O)
    (k N B : ℕ) (x y t a b : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (ok : S → A → Bool),
    (Fintype.card S = N ∧ Fintype.card A = B ∧
      ∀ s u : S, (∀ i : A, ok s i = ok u i) → s = u) ∧
    MeasuredValues k ok nu x y ∧ IsMinRate (MeasuredJoint k ok nu t) a ∧
      IsMinRate (MeasuredRefit k ok nu y t) b ∧
      IsMinRate (MeasuredSeparate k ok nu x y t) b ∧
      IsMinRate (MeasuredRefit k ok nu (y - a) t) a

theorem exact_instance_measured {O : Type} [MeasurableSpace O]
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu)
    {k N B : ℕ} {x y t a b r : ℝ} (h : HasExactInstance k N B x y t a b r) :
    HasMeasuredInstance nu k N B x y t a b := by
  rcases h with ⟨S, A, iS, dS, iA, ok, h1, ⟨hx, hy, hJ, hR, hS, hE⟩, _⟩
  have dA : DecidableEq A := fun i j => Classical.propDecidable (i = j)
  have hne : Nonempty S := nonempty_of_free_value ok hx
  have hv : MeasuredValues k ok nu x y := (measured_values_iff k ok hnu x y).mp ⟨hx, hy⟩
  have mJ : IsMinRate (MeasuredJoint k ok nu t) a :=
    min_rate_transfer (fun q : ℝ => joint_measured_iff k ok hnu t q) hJ
  have mR : IsMinRate (MeasuredRefit k ok nu y t) b :=
    min_rate_transfer (fun q : ℝ => refit_measured_iff k ok hnu y t q) hR
  have mS : IsMinRate (MeasuredSeparate k ok nu x y t) b :=
    min_rate_transfer (fun q : ℝ => separate_measured_iff k ok hnu hx hy t q) hS
  have mE : IsMinRate (MeasuredRefit k ok nu (y - a) t) a :=
    min_rate_transfer (fun q : ℝ => refit_measured_iff k ok hnu (y - a) t q) hE
  exact ⟨S, A, iS, dS, iA, ok, h1, hv, mJ, mR, mS, mE⟩

/-- Final statement for arbitrary probability spaces. Fix any observation law nu that is common
    to all states. For every k at least 2, unrestricted decoder refitting and separately
    minimax branches both have the unattained supremum 1/(1-(1-1/k)^(k-1)), with optimal values
    and minimal purchase probabilities all taken over measurable procedures. A ternary instance
    with 153090 states and 27 actions raises the minimum from 1/10 to 1/7. -/
theorem k_answer_refit_measured_certificate {O : Type} [MeasurableSpace O]
    (nu : MeasureTheory.Measure O) (hnu : MeasureTheory.IsProbabilityMeasure nu) :
    (∀ k : ℕ, 2 ≤ k →
      IsUnattainedSup (IsMeasuredRatio k nu) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) ∧
        IsUnattainedSup (IsMeasuredSeparateRatio k nu)
          (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) ∧
      HasMeasuredInstance nu 3 153090 27 (1 / 3) (4 / 5) (2 / 5) (1 / 10) (1 / 7) :=
  ⟨fun _ hk => measured_frontier hk hnu,
    exact_instance_measured hnu k_answer_refit_reduced_certificate.2⟩

end KAnswerRefit

namespace KAnswerRefit

/- Quantitative dependence on full-purchase slack. Feasible refitting rates are jointly convex
   in the full-purchase guarantee and the purchase rate. A slack equal to a fraction c of qJ y
   therefore removes at least a fraction c of the refitting penalty in every finite instance,
   which gives a universal bound strictly below the exact-optimality constant. -/

theorem blend_sum {I : Type} [Fintype I] (c : ℝ) (f g : I → ℝ) :
    ∑ i, ((1 - c) * f i + c * g i) = (1 - c) * (∑ i, f i) + c * (∑ i, g i) := by
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem blend_test {I : Type} [Fintype I] (c : ℝ) (f g F : I → ℝ) :
    ∑ i, ((1 - c) * f i + c * g i) * F i =
      (1 - c) * (∑ i, f i * F i) + c * (∑ i, g i * F i) := by
  have h1 : ∑ i, ((1 - c) * f i + c * g i) * F i =
      ∑ i, ((1 - c) * (f i * F i) + c * (g i * F i)) := by
    apply Finset.sum_congr rfl
    intro i _
    linarith
  exact h1.trans (blend_sum c (fun i => f i * F i) (fun i => g i * F i))

theorem blend_free {S A : Type} [Fintype A] (ok : S → A → Bool) (c : ℝ) (u w : A → ℝ)
    (s : S) :
    freeSuccess ok (fun i : A => (1 - c) * u i + c * w i) s =
      (1 - c) * freeSuccess ok u s + c * freeSuccess ok w s := by
  unfold freeSuccess
  exact blend_test c u w (fun i : A => hit ok s i)

theorem blend_paid {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (c : ℝ) (m n : Paid S A k → ℝ) (s : S) :
    paidSuccess ok (fun e : Paid S A k => (1 - c) * m e + c * n e) s =
      (1 - c) * paidSuccess ok m s + c * paidSuccess ok n s := by
  unfold paidSuccess
  exact blend_test c m n (fun e : Paid S A k => paidHit ok s e)

theorem blend_question {S A : Type} [Fintype A] {k : ℕ} (c : ℝ) (m n : Paid S A k → ℝ)
    (f : S → Fin k) :
    questionMass (fun e : Paid S A k => (1 - c) * m e + c * n e) f =
      (1 - c) * questionMass m f + c * questionMass n f := by
  unfold questionMass
  exact blend_sum c (fun d : Fin k → A => m (f, d)) (fun d : Fin k → A => n (f, d))

/-- Feasible refitting rates are jointly convex in the full-purchase guarantee and the
    purchase rate. Both question lotteries and both decoders are mixed with the same weight. -/
theorem refit_rate_convex {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y z t a b c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : RefitRate k ok y t a) (h2 : RefitRate k ok z t b) :
    RefitRate k ok ((1 - c) * y + c * z) t ((1 - c) * a + c * b) := by
  obtain ⟨m1, u1, v1, hm1, hy1, hd1, hp1⟩ := h1
  obtain ⟨m2, u2, v2, hm2, hy2, hd2, hp2⟩ := h2
  have hc : 0 ≤ 1 - c := by linarith
  have blend_le : ∀ p q r s : ℝ, p ≤ q → r ≤ s →
      (1 - c) * p + c * r ≤ (1 - c) * q + c * s := by
    intro p q r s g1 g2
    exact add_le_add (mul_le_mul_of_nonneg_left g1 hc) (mul_le_mul_of_nonneg_left g2 hc0)
  have blend_nonneg : ∀ p r : ℝ, 0 ≤ p → 0 ≤ r → 0 ≤ (1 - c) * p + c * r := by
    intro p r g1 g2
    exact add_nonneg (mul_nonneg hc g1) (mul_nonneg hc0 g2)
  have hm : IsLottery (fun e : Paid S A k => (1 - c) * m1 e + c * m2 e) := by
    refine ⟨fun e => blend_nonneg (m1 e) (m2 e) (hm1.1 e) (hm2.1 e), ?_⟩
    have g := blend_sum c m1 m2
    rw [hm1.2, hm2.2] at g
    have g0 : (1 - c) * 1 + c * 1 = (1 : ℝ) := by linarith
    exact g.trans g0
  have hy : ∀ s : S, (1 - c) * y + c * z ≤
      paidSuccess ok (fun e : Paid S A k => (1 - c) * m1 e + c * m2 e) s := by
    intro s
    rw [blend_paid ok c m1 m2 s]
    exact blend_le _ _ _ _ (hy1 s) (hy2 s)
  have hd : ∀ f : S → Fin k,
      questionMass (fun e : Paid S A k => (1 - c) * v1 e + c * v2 e) f ≤
        questionMass (fun e : Paid S A k => (1 - c) * m1 e + c * m2 e) f := by
    intro f
    rw [blend_question c v1 v2 f, blend_question c m1 m2 f]
    exact blend_le _ _ _ _ (hd1 f) (hd2 f)
  have hq : ∑ e : Paid S A k, ((1 - c) * v1 e + c * v2 e) = (1 - c) * a + c * b := by
    rw [blend_sum c v1 v2, hp1.rate, hp2.rate]
  have hu : ∑ i : A, ((1 - c) * u1 i + c * u2 i) = (1 - c) * (1 - a) + c * (1 - b) := by
    have g1 : ∑ i : A, u1 i = 1 - a := by
      have g := hp1.total
      rw [hp1.rate] at g
      linarith
    have g2 : ∑ i : A, u2 i = 1 - b := by
      have g := hp2.total
      rw [hp2.rate] at g
      linarith
    rw [blend_sum c u1 u2, g1, g2]
  refine ⟨fun e : Paid S A k => (1 - c) * m1 e + c * m2 e,
    fun i : A => (1 - c) * u1 i + c * u2 i,
    fun e : Paid S A k => (1 - c) * v1 e + c * v2 e, hm, hy, hd, ?_⟩
  refine ⟨fun i => blend_nonneg (u1 i) (u2 i) (hp1.free_nonneg i) (hp2.free_nonneg i),
    fun e => blend_nonneg (v1 e) (v2 e) (hp1.paid_nonneg e) (hp2.paid_nonneg e), ?_, hq, ?_⟩
  · have g0 : ((1 - c) * (1 - a) + c * (1 - b)) + ((1 - c) * a + c * b) = 1 := by linarith
    have g1 : (∑ i : A, ((1 - c) * u1 i + c * u2 i)) +
        (∑ e : Paid S A k, ((1 - c) * v1 e + c * v2 e)) = 1 := by
      rw [hu, hq]
      exact g0
    exact g1
  · intro s
    have g1 := blend_free ok c u1 u2 s
    have g2 := blend_paid ok c v1 v2 s
    have g3 := blend_le _ _ _ _ (hp1.guarantee s) (hp2.guarantee s)
    have g4 : t = (1 - c) * t + c * t := by linarith
    have g5 : (1 - c) * (freeSuccess ok u1 s + paidSuccess ok v1 s) +
        c * (freeSuccess ok u2 s + paidSuccess ok v2 s) =
        freeSuccess ok (fun i : A => (1 - c) * u1 i + c * u2 i) s +
          paidSuccess ok (fun e : Paid S A k => (1 - c) * v1 e + c * v2 e) s := by
      rw [g1, g2]
      linarith
    exact le_trans (le_of_eq g4) (le_trans g3 (le_of_eq g5))

/-- Slack c j y in the full-purchase guarantee allows the rate (1-c)b + c j, where b is any
    refitting rate under exact optimality and j is any joint rate. -/
theorem refit_slack_linear {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y t j b c : ℝ} (hy : IsPaidValue k ok y) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hj : JointRate k ok t j) (hb : RefitRate k ok y t b) :
    RefitRate k ok (y - c * (j * y)) t ((1 - c) * b + c * j) := by
  have h := refit_rate_convex ok hc0 hc1 hb (refit_slack_rate ok hy hj)
  have e : (1 - c) * y + c * ((1 - j) * y) = y - c * (j * y) := by linarith
  rw [e] at h
  exact h

/- Scalar steps. -/

theorem slack_scalar {c j b w : ℝ} (h : b = w * j) :
    (1 - c) * b + c * j = (1 + (1 - c) * (w - 1)) * j := by
  rw [h]
  linarith

theorem slack_ratio_scalar {r p C c : ℝ} (h1 : r ≤ 1 + (1 - c) * (p - 1)) (h2 : p < C)
    (hc : c < 1) : r < 1 + (1 - c) * (C - 1) := by
  have h3 : 0 < (1 - c) * (C - p) := mul_pos (by linarith) (by linarith)
  have e : (1 + (1 - c) * (C - 1)) - (1 + (1 - c) * (p - 1)) = (1 - c) * (C - p) := by linarith
  rw [← e] at h3
  linarith

theorem slack_bound_lt {C c : ℝ} (hC : 1 < C) (hc : 0 < c) :
    1 + (1 - c) * (C - 1) < C := by
  have h : 0 < c * (C - 1) := mul_pos hc (by linarith)
  have e : C - (1 + (1 - c) * (C - 1)) = c * (C - 1) := by linarith
  rw [← e] at h
  linarith

theorem one_lt_recip {p : ℝ} (hp : 0 < p) (hq : 0 < 1 - p) : 1 < 1 / (1 - p) := by
  have h : (1 : ℝ) / 1 < 1 / (1 - p) := ratio_lt zero_lt_one hq (by linarith)
  have h0 : (1 : ℝ) / 1 = 1 := div_one 1
  rw [h0] at h
  exact h

theorem sharp_constant_gt_one {k : ℕ} (hk : 2 ≤ k) :
    1 < 1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)) :=
  one_lt_recip (pow_pos (base_range hk).1 (k - 1)) (gapFactor_pos hk)

/-- Universal bound under relative slack. If the committed question lottery only has to
    guarantee y - c j y under full purchase, where j is the attained joint minimum, then the
    attained refitting ratio is below 1 + (1-c)(C-1), with C the exact-optimality constant. -/
theorem refit_slack_ratio {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {k : ℕ} (hk : 2 ≤ k) (ok : S → A → Bool) {x y t c : ℝ}
    (hx : IsFreeValue ok x) (hy : IsPaidValue k ok y) (hxt : x < t) (hty : t ≤ y)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ j r : ℝ, IsMinRate (JointRate k ok t) j ∧
      IsMinRate (RefitRate k ok (y - c * (j * y)) t) r ∧ 0 < j ∧ j ≤ r ∧
      r / j < 1 + (1 - c) * (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)) - 1) := by
  obtain ⟨j, b, d, h⟩ := finite_rates_attained hk ok hx hy hxt hty
  obtain ⟨⟨hJ, hR, _⟩, _, ⟨hj0, _, _, _⟩, hlt, _⟩ := h
  have hs := refit_slack_linear ok hy hc0 (le_of_lt hc1) hJ.1 hR.1
  obtain ⟨r, hr⟩ := refit_min_exists (y := y - c * (j * y)) (t := t) ok
    ⟨(1 - c) * b + c * j, hs⟩
  have hjr : j ≤ r := hJ.2 r (joint_of_refit ok hr.1)
  have hrb : r ≤ (1 - c) * b + c * j := hr.2 _ hs
  have hne : j ≠ 0 := hj0.ne'
  have he : b = b * (1 / j) * j := (unit_scale (unit_cancel hne)).symm
  have hbj : b = b / j * j := by
    rw [value_ratio hj0 he]
    exact he
  have g1 : r / j ≤ ((1 - c) * b + c * j) / j := ratio_mono hrb hj0
  have g2 : ((1 - c) * b + c * j) / j = 1 + (1 - c) * (b / j - 1) :=
    value_ratio hj0 (slack_scalar hbj)
  exact ⟨j, r, hJ, hr, hj0, hjr, slack_ratio_scalar (le_trans g1 (le_of_eq g2)) hlt hc1⟩

/-- The relative-slack bound for measurable procedures under any prescribed common observation
    law, with operational optimal values and attained operational minima. -/
theorem measured_slack_ratio {S A O : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace O] {k : ℕ} (hk : 2 ≤ k)
    (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) {x y t c : ℝ}
    (h : MeasuredValues k ok nu x y) (hxt : x < t) (hty : t ≤ y) (hc0 : 0 ≤ c)
    (hc1 : c < 1) :
    ∃ j r : ℝ, IsMinRate (MeasuredJoint k ok nu t) j ∧
      IsMinRate (MeasuredRefit k ok nu (y - c * (j * y)) t) r ∧ 0 < j ∧ j ≤ r ∧
      r / j < 1 + (1 - c) * (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)) - 1) := by
  have hv := (measured_values_iff k ok hnu x y).2 h
  obtain ⟨j, r, hJ, hR, hj, hjr, hb⟩ := refit_slack_ratio hk ok hv.1 hv.2 hxt hty hc0 hc1
  exact ⟨j, r, min_rate_transfer (joint_measured_iff k ok hnu t) hJ,
    min_rate_transfer (refit_measured_iff k ok hnu (y - c * (j * y)) t) hR, hj, hjr, hb⟩

/-- Final statement with quantitative slack. Under exact full-purchase optimality both ratios
    have the unattained supremum C = 1/(1-(1-1/k)^(k-1)) for every k at least 2. If the
    committed question lottery may lose a fraction c in (0,1) of j y, where j is the joint
    minimum, every refitting ratio is below 1 + (1-c)(C-1), which is strictly less than C. The
    ternary instance has 153090 states, 27 actions and minima 1/10 and 1/7. -/
theorem k_answer_refit_slack_certificate {O : Type} [MeasurableSpace O]
    (nu : MeasureTheory.Measure O) (hnu : MeasureTheory.IsProbabilityMeasure nu) :
    (∀ k : ℕ, 2 ≤ k →
      IsUnattainedSup (IsMeasuredRatio k nu) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) ∧
        IsUnattainedSup (IsMeasuredSeparateRatio k nu)
          (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) ∧
      (∀ k : ℕ, 2 ≤ k → ∀ c : ℝ, 0 < c → c < 1 →
        1 + (1 - c) * (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)) - 1) <
            1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)) ∧
          ∀ (S A : Type) [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
            [DecidableEq A] (ok : S → A → Bool) (x y t : ℝ),
            MeasuredValues k ok nu x y → x < t → t ≤ y →
            ∃ j r : ℝ, IsMinRate (MeasuredJoint k ok nu t) j ∧
              IsMinRate (MeasuredRefit k ok nu (y - c * (j * y)) t) r ∧ 0 < j ∧ j ≤ r ∧
              r / j < 1 + (1 - c) * (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)) - 1)) ∧
      HasMeasuredInstance nu 3 153090 27 (1 / 3) (4 / 5) (2 / 5) (1 / 10) (1 / 7) := by
  have h := k_answer_refit_measured_certificate nu hnu
  refine ⟨h.1, ?_, h.2⟩
  intro k hk c hc0 hc1
  refine ⟨slack_bound_lt (sharp_constant_gt_one hk) hc0, ?_⟩
  intro S A iS dS nS iA dA ok x y t hv hxt hty
  exact measured_slack_ratio hk ok hnu hv hxt hty (le_of_lt hc0) hc1

/- Persistence of the refitting penalty under small positive slack. For a fixed finite instance
   the slack is added as a further coordinate of the compact feasible set. A rate below the
   exact minimum therefore needs slack bounded away from zero. Hence the exact-optimality
   constant is also the supremum over instances whose committed lottery has strictly positive
   slack, although every fixed slack eventually removes the penalty along the family. -/

/-- Coordinates of a refitting point with variable slack. The coordinate none is the slack. -/
abbrev SlackIndex (S A : Type) (k : ℕ) : Type :=
  Option (Sum (Paid S A k) (Sum A (Paid S A k)))

/-- Refitting points with slack in [0,1] and purchase rate at most p. -/
def SlackPoint {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (k : ℕ)
    (ok : S → A → Bool) (y t p : ℝ) (z : SlackIndex S A k → ℝ) : Prop :=
  (0 ≤ z none ∧ z none ≤ 1) ∧
    IsLottery (fun c : Paid S A k => z (some (Sum.inl c))) ∧
    (∀ s : S, y - z none ≤ paidSuccess ok (fun c : Paid S A k => z (some (Sum.inl c))) s) ∧
    (∀ f : S → Fin k,
      questionMass (fun c : Paid S A k => z (some (Sum.inr (Sum.inr c)))) f ≤
        questionMass (fun c : Paid S A k => z (some (Sum.inl c))) f) ∧
    IsPolicy ok t (∑ c : Paid S A k, z (some (Sum.inr (Sum.inr c))))
      (fun a : A => z (some (Sum.inr (Sum.inl a))))
      (fun c : Paid S A k => z (some (Sum.inr (Sum.inr c)))) ∧
    (∑ c : Paid S A k, z (some (Sum.inr (Sum.inr c)))) ≤ p

theorem slack_point_closed {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) (y t p : ℝ) :
    IsClosed (setOf (fun z : SlackIndex S A k → ℝ => SlackPoint k ok y t p z)) := by
  have hA : IsClosed (setOf (fun z : SlackIndex S A k → ℝ => 0 ≤ z none)) :=
    closed_le continuous_const (coord_continuous (none : SlackIndex S A k))
  have hB : IsClosed (setOf (fun z : SlackIndex S A k → ℝ => z none ≤ 1)) :=
    closed_le (coord_continuous (none : SlackIndex S A k)) continuous_const
  have hL : IsClosed (setOf (fun z : SlackIndex S A k → ℝ =>
      IsLottery (fun c : Paid S A k => z (some (Sum.inl c))))) :=
    lottery_closed (fun c : Paid S A k => (some (Sum.inl c) : SlackIndex S A k))
  have hF1 : ∀ s : S, IsClosed (setOf (fun z : SlackIndex S A k → ℝ =>
      y - z none ≤ paidSuccess ok (fun c : Paid S A k => z (some (Sum.inl c))) s)) := by
    intro s
    exact closed_le
      (sub_continuous continuous_const (coord_continuous (none : SlackIndex S A k)))
      (paid_success_continuous ok
        (fun c : Paid S A k => (some (Sum.inl c) : SlackIndex S A k)) s)
  have hF : IsClosed (setOf (fun z : SlackIndex S A k → ℝ => ∀ s : S,
      y - z none ≤ paidSuccess ok (fun c : Paid S A k => z (some (Sum.inl c))) s)) :=
    closed_forall hF1
  have hQ : IsClosed (setOf (fun z : SlackIndex S A k → ℝ => ∀ f : S → Fin k,
      questionMass (fun c : Paid S A k => z (some (Sum.inr (Sum.inr c)))) f ≤
        questionMass (fun c : Paid S A k => z (some (Sum.inl c))) f)) :=
    question_closed
      (fun c : Paid S A k => (some (Sum.inr (Sum.inr c)) : SlackIndex S A k))
      (fun c : Paid S A k => (some (Sum.inl c) : SlackIndex S A k))
  have hP : IsClosed (setOf (fun z : SlackIndex S A k → ℝ =>
      IsPolicy ok t (∑ c : Paid S A k, z (some (Sum.inr (Sum.inr c))))
        (fun a : A => z (some (Sum.inr (Sum.inl a))))
        (fun c : Paid S A k => z (some (Sum.inr (Sum.inr c)))))) :=
    policy_closed ok t
      (fun a : A => (some (Sum.inr (Sum.inl a)) : SlackIndex S A k))
      (fun c : Paid S A k => (some (Sum.inr (Sum.inr c)) : SlackIndex S A k))
  have hR : IsClosed (setOf (fun z : SlackIndex S A k → ℝ =>
      (∑ c : Paid S A k, z (some (Sum.inr (Sum.inr c)))) ≤ p)) :=
    closed_le
      (sum_continuous
        (fun c : Paid S A k => (some (Sum.inr (Sum.inr c)) : SlackIndex S A k)))
      continuous_const
  have h := closed_and (closed_and hA hB)
    (closed_and hL (closed_and hF (closed_and hQ (closed_and hP hR))))
  exact h

theorem slack_point_box {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y t p : ℝ} {z : SlackIndex S A k → ℝ}
    (hz : SlackPoint k ok y t p z) : ∀ j : SlackIndex S A k, 0 ≤ z j ∧ z j ≤ 1 := by
  obtain ⟨h0, hL, _, _, hP, _⟩ := hz
  have hb := policy_box hP
  intro j
  cases j with
  | none => exact h0
  | some i =>
    cases i with
    | inl c => exact ⟨hL.1 c, lottery_weight_le hL c⟩
    | inr i2 =>
      cases i2 with
      | inl a => exact hb.1 a
      | inr c => exact hb.2 c

/-- Assemble slack, committed masses, unpaid masses and purchased masses into one vector. -/
noncomputable def slackVec {S A : Type} {k : ℕ} (e : ℝ) (m : Paid S A k → ℝ) (u : A → ℝ)
    (v : Paid S A k → ℝ) (j : SlackIndex S A k) : ℝ :=
  Option.elim j e
    (fun i : Sum (Paid S A k) (Sum A (Paid S A k)) => Sum.elim m (Sum.elim u v) i)

theorem slack_point_of_rate {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y t p e q : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (hqp : q ≤ p)
    (h : RefitRate k ok (y - e) t q) :
    ∃ z : SlackIndex S A k → ℝ, SlackPoint k ok y t p z ∧ z none = e := by
  obtain ⟨m, u, v, hm, hy, hd, hp⟩ := h
  have hs : ∑ c : Paid S A k, v c = q := hp.rate
  have hP : IsPolicy ok t (∑ c : Paid S A k, v c) u v := by
    rw [hs]
    exact hp
  have hR : (∑ c : Paid S A k, v c) ≤ p := le_trans (le_of_eq hs) hqp
  exact ⟨slackVec e m u v, ⟨⟨h0, h1⟩, hm, hy, hd, hP, hR⟩, rfl⟩

/-- The refitting penalty of a fixed finite instance persists under small slack. For every p
    below the exact refitted minimum b there is a positive d such that each refitting rate at
    slack below d exceeds p. -/
theorem refit_slack_persistent {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {k : ℕ}
    (ok : S → A → Bool) {y t b p : ℝ} (hb : IsMinRate (RefitRate k ok y t) b)
    (hp : p < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ e q : ℝ, e < d → RefitRate k ok (y - e) t q → p < q := by
  have hexact : ∀ q : ℝ, RefitRate k ok y t q → q ≤ p → False := by
    intro q hq hqp
    exact lt_irrefl b (lt_of_le_of_lt (le_trans (hb.2 q hq) hqp) hp)
  have hthresh : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ z : SlackIndex S A k → ℝ, SlackPoint k ok y t p z → d ≤ z none := by
    rcases Classical.em (∃ z : SlackIndex S A k → ℝ, SlackPoint k ok y t p z) with hne | hne
    · obtain ⟨z0, hz0, hmin⟩ := finite_min (SlackPoint k ok y t p)
        (fun z : SlackIndex S A k → ℝ => z none) (slack_point_closed ok y t p)
        (coord_continuous (none : SlackIndex S A k))
        (fun z hz => slack_point_box ok hz) hne
      obtain ⟨⟨h0, h1⟩, hL, hF, hQ, hP, hR⟩ := hz0
      refine ⟨z0 none, ?_, h1, hmin⟩
      rcases lt_or_eq_of_le h0 with h | h
      · exact h
      · exfalso
        have hF2 : ∀ s : S,
            y ≤ paidSuccess ok (fun c : Paid S A k => z0 (some (Sum.inl c))) s := by
          intro s
          have g : y ≤ y - z0 none := by linarith
          exact le_trans g (hF s)
        have hrate : RefitRate k ok y t
            (∑ c : Paid S A k, z0 (some (Sum.inr (Sum.inr c)))) :=
          ⟨fun c : Paid S A k => z0 (some (Sum.inl c)),
            fun a : A => z0 (some (Sum.inr (Sum.inl a))),
            fun c : Paid S A k => z0 (some (Sum.inr (Sum.inr c))), hL, hF2, hQ, hP⟩
        exact hexact _ hrate hR
    · exact ⟨1, zero_lt_one, le_refl 1, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  obtain ⟨d, hd0, hd1, hd⟩ := hthresh
  refine ⟨d, hd0, ?_⟩
  intro e q he hq
  rcases lt_or_ge p q with h | h
  · exact h
  · exfalso
    have hqp : q ≤ p := h
    rcases le_total e 0 with hle | hge
    · have hye : y ≤ y - e := by linarith
      exact hexact q (refit_rate_relax ok hye hq) hqp
    · have he1 : e ≤ 1 := le_trans (le_of_lt he) hd1
      obtain ⟨z, hz, hze⟩ := slack_point_of_rate ok hge he1 hqp hq
      exact lt_irrefl e (lt_of_lt_of_le he (le_trans (hd z hz) (le_of_eq hze)))

/-- Persistence for measurable procedures under any prescribed common observation law. -/
theorem measured_slack_persistent {S A O : Type} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [MeasurableSpace O] {k : ℕ} (ok : S → A → Bool)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu)
    {y t b p : ℝ} (hb : IsMinRate (MeasuredRefit k ok nu y t) b) (hp : p < b) :
    ∃ d : ℝ, 0 < d ∧
      ∀ e q : ℝ, e < d → MeasuredRefit k ok nu (y - e) t q → p < q := by
  have hb1 : IsMinRate (RefitRate k ok y t) b :=
    min_rate_transfer (fun q => (refit_measured_iff k ok hnu y t q).symm) hb
  obtain ⟨d, hd0, hd⟩ := refit_slack_persistent ok hb1 hp
  exact ⟨d, hd0, fun e q he hq =>
    hd e q he ((refit_measured_iff k ok hnu (y - e) t q).2 hq)⟩

theorem quotient_mul {b a : ℝ} (ha : 0 < a) : b = b / a * a := by
  have hne : a ≠ 0 := ha.ne'
  have he : b = b * (1 / a) * a := (unit_scale (unit_cancel hne)).symm
  rw [value_ratio ha he]
  exact he

theorem mul_lt_of_quotient {r b a : ℝ} (ha : 0 < a) (h : r < b / a) : r * a < b := by
  have g1 : r * a < b / a * a := mul_lt_mul_of_pos_right h ha
  have g2 : b = b / a * a := quotient_mul ha
  exact lt_of_lt_of_le g1 (le_of_eq g2.symm)

theorem lt_quotient {r b a : ℝ} (ha : 0 < a) (h : r * a < b) : r < b / a := by
  rcases lt_or_ge r (b / a) with g | g
  · exact g
  · exfalso
    have g1 : b / a * a ≤ r * a := mul_le_mul_of_nonneg_right g (le_of_lt ha)
    have g2 : b = b / a * a := quotient_mul ha
    exact lt_irrefl b (lt_of_le_of_lt (le_trans (le_of_eq g2) g1) h)

/-- r is the ratio of attained refitting and joint minima of some finite instance when the
    committed question lottery only has to guarantee y - d under full purchase, for some
    strictly positive d. Smaller slack can only increase the refitted minimum. -/
def IsTolerantRatio {O : Type} [MeasurableSpace O] (k : ℕ) (nu : MeasureTheory.Measure O)
    (r : ℝ) : Prop :=
  ∃ (S A : Type) (_iS : Fintype S) (_dS : DecidableEq S) (_iA : Fintype A)
    (_dA : DecidableEq A) (ok : S → A → Bool) (x y t a b d : ℝ),
    Nonempty S ∧ MeasuredValues k ok nu x y ∧ x < t ∧ t ≤ y ∧
      IsMinRate (MeasuredJoint k ok nu t) a ∧ 0 < d ∧
      IsMinRate (MeasuredRefit k ok nu (y - d) t) b ∧ r = b / a

/-- Any constant below an exact-optimality ratio is exceeded by the same instance at some
    strictly positive slack. -/
theorem tolerant_of_exact {S A O : Type} [iS : Fintype S] [dS : DecidableEq S]
    [hS : Nonempty S] [iA : Fintype A] [dA : DecidableEq A] [MeasurableSpace O] {k : ℕ}
    (hk : 2 ≤ k) (ok : S → A → Bool) {nu : MeasureTheory.Measure O}
    (hnu : MeasureTheory.IsProbabilityMeasure nu) {x y t a b r : ℝ}
    (hv : MeasuredValues k ok nu x y) (hxt : x < t) (hty : t ≤ y)
    (hJ : IsMinRate (MeasuredJoint k ok nu t) a)
    (hR : IsMinRate (MeasuredRefit k ok nu y t) b) (hr : r < b / a) :
    ∃ c : ℝ, IsTolerantRatio k nu c ∧ r < c := by
  have hxy := (measured_values_iff k ok hnu x y).2 hv
  have hJ1 : IsMinRate (JointRate k ok t) a :=
    min_rate_transfer (fun q => (joint_measured_iff k ok hnu t q).symm) hJ
  have hR1 : IsMinRate (RefitRate k ok y t) b :=
    min_rate_transfer (fun q => (refit_measured_iff k ok hnu y t q).symm) hR
  obtain ⟨a0, b0, c0, h⟩ := finite_rates_attained hk ok hxy.1 hxy.2 hxt hty
  obtain ⟨⟨hJ0, _, _⟩, _, ⟨ha0, _, _, _⟩, _, _⟩ := h
  have ha : 0 < a := lt_of_lt_of_le ha0 (hJ0.2 a hJ1.1)
  have hp : r * a < b := mul_lt_of_quotient ha hr
  obtain ⟨d, hd0, hd⟩ := refit_slack_persistent ok hR1 hp
  have h2 : 0 < d / 2 := by linarith
  have h3 : d / 2 < d := by linarith
  have hle : y - d / 2 ≤ y := by linarith
  have hex : ∃ q : ℝ, RefitRate k ok (y - d / 2) t q :=
    ⟨b, refit_rate_relax ok hle hR1.1⟩
  obtain ⟨b1, hb1⟩ := refit_min_exists ok hex
  have hlt : r * a < b1 := hd (d / 2) b1 h3 hb1.1
  have hm : IsMinRate (MeasuredRefit k ok nu (y - d / 2) t) b1 :=
    min_rate_transfer (refit_measured_iff k ok hnu (y - d / 2) t) hb1
  exact ⟨b1 / a, ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b1, d / 2, hS, hv, hxt, hty, hJ, h2,
    hm, rfl⟩, lt_quotient ha hlt⟩

theorem tolerant_ratio_lt {O : Type} [MeasurableSpace O] {k : ℕ} (hk : 2 ≤ k)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) {r : ℝ}
    (h : IsTolerantRatio k nu r) : r < 1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)) := by
  obtain ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, d, hS, hv, hxt, hty, hJ, hd, hR, hr⟩ := h
  have hxy := (measured_values_iff k ok hnu x y).2 hv
  have hJ1 : IsMinRate (JointRate k ok t) a :=
    min_rate_transfer (fun q => (joint_measured_iff k ok hnu t q).symm) hJ
  have hR1 : IsMinRate (RefitRate k ok (y - d) t) b :=
    min_rate_transfer (fun q => (refit_measured_iff k ok hnu (y - d) t q).symm) hR
  obtain ⟨a0, b0, c0, h⟩ := finite_rates_attained hk ok hxy.1 hxy.2 hxt hty
  obtain ⟨⟨hJ0, hR0, _⟩, _, ⟨ha0, _, _, _⟩, hlt, _⟩ := h
  have haa : a0 = a := le_antisymm (hJ0.2 a hJ1.1) (hJ1.2 a0 hJ0.1)
  have hle : y - d ≤ y := by linarith
  have hbb : b ≤ b0 := hR1.2 b0 (refit_rate_relax ok hle hR0.1)
  rw [hr, ← haa]
  exact lt_of_le_of_lt (ratio_mono hbb ha0) hlt

/-- The sharp constant is not an artifact of exact optimality. Over finite instances whose
    committed question lottery has strictly positive slack, the refitting ratio still has the
    unattained supremum 1/(1-(1-1/k)^(k-1)). The slack may depend on the instance. -/
theorem tolerant_frontier {O : Type} [MeasurableSpace O] {k : ℕ} (hk : 2 ≤ k)
    {nu : MeasureTheory.Measure O} (hnu : MeasureTheory.IsProbabilityMeasure nu) :
    IsUnattainedSup (IsTolerantRatio k nu) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) := by
  refine ⟨fun r h => tolerant_ratio_lt hk hnu h, ?_⟩
  intro r hr
  obtain ⟨r1, h1, hlt⟩ := (measured_frontier hk hnu).1.2 r hr
  obtain ⟨S, A, iS, dS, iA, dA, ok, x, y, t, a, b, hS, hv, hxt, hty, hJ, hR, e1⟩ := h1
  rw [e1] at hlt
  exact tolerant_of_exact hk ok hnu hv hxt hty hJ hR hlt

/-- Final statement with both orders of quantifiers for the slack. For every k at least 2 the
    refitted ratio, the separate ratio and the refitted ratio at strictly positive
    instance-dependent slack all have the unattained supremum 1/(1-(1-1/k)^(k-1)). For any
    slack fixed in advance the penalty eventually vanishes along the explicit family. The
    ternary instance has 153090 states, 27 actions and minima 1/10 and 1/7. -/
theorem k_answer_refit_tolerance_certificate {O : Type} [MeasurableSpace O]
    (nu : MeasureTheory.Measure O) (hnu : MeasureTheory.IsProbabilityMeasure nu) :
    (∀ k : ℕ, 2 ≤ k →
      (IsUnattainedSup (IsMeasuredRatio k nu) (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) ∧
        IsUnattainedSup (IsMeasuredSeparateRatio k nu)
          (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1))) ∧
        IsUnattainedSup (IsTolerantRatio k nu)
          (1 / (1 - (1 - 1 / (k : ℝ)) ^ (k - 1)))) ∧
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        0 < famJ k m ∧ famR k m e = famJ k m) ∧
      HasMeasuredInstance nu 3 153090 27 (1 / 3) (4 / 5) (2 / 5) (1 / 10) (1 / 7) := by
  have h := k_answer_refit_measured_certificate nu hnu
  refine ⟨?_, h.2⟩
  intro k hk
  exact ⟨⟨(h.1 k hk).1, (h.1 k hk).2, tolerant_frontier hk hnu⟩, family_slack_limit hk⟩

end KAnswerRefit
