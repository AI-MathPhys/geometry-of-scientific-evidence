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

/- Eight-class instance of the paired-observation review problem.
   A policy is a review kernel, a free decoder and a reviewed decoder. The reviewed
   decoder sees only the observation and the partition bit of the true label.
   No indexed prior theorem is used. -/
namespace PairReview

/- Local versions of three names that the pinned library marks as deprecated. -/
theorem if_pos {c : Prop} {d : Decidable c} (hc : c) {A : Type} {t e : A} :
    (if c then t else e) = t := by
  simp [hc]

theorem if_neg {c : Prop} {d : Decidable c} (hc : ¬ c) {A : Type} {t e : A} :
    (if c then t else e) = e := by
  simp [hc]

def setOf {A : Type} (p : A → Prop) : Set A := Set.ofPred p

/-- Indices modulo four, encoded by two bits (high, low). -/
abbrev Ix := Bool × Bool
/-- (false, i) is L_i and (true, i) is R_i. -/
abbrev Label := Bool × Ix
/-- (false, false, i) is {L_i, R_i}, (false, true, i) is {L_i, R_(i+1)},
    (true, k, i) is {K_i, K_(i+1)} with K = L for k = false and K = R for k = true. -/
abbrev Obs := Bool × Bool × Ix

def nx : Ix → Ix
  | (false, false) => (false, true)
  | (false, true) => (true, false)
  | (true, false) => (true, true)
  | (true, true) => (false, false)

def enc : Ix → Fin 4
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

theorem enc_nx : ∀ i, enc (nx i) = enc i + 1 := by decide

theorem enc_injective : ∀ i j, enc i = enc j → i = j := by decide

theorem enc_surjective : ∀ k, ∃ i, enc i = k := by decide

theorem nx_surj : ∀ i, ∃ j, nx j = i := by decide

/-- First endpoint of an observed pair. -/
def u : Obs → Label
  | (false, _, i) => (false, i)
  | (true, k, i) => (k, i)

/-- Second endpoint of an observed pair. -/
def v : Obs → Label
  | (false, false, i) => (true, i)
  | (false, true, i) => (true, nx i)
  | (true, k, i) => (k, nx i)

theorem u_ne_v : ∀ m, u m ≠ v m := by
  intro m
  rcases m with ⟨k, t, h, l⟩
  cases k <;> cases t <;> cases h <;> cases l <;> decide

/-- Conditional probability of the pair given its first endpoint. -/
noncomputable def pU : Obs → ℝ
  | (false, _) => 1 / 4
  | (true, _) => 7 / 20

/-- Conditional probability of the pair given its second endpoint. -/
noncomputable def pV : Obs → ℝ
  | (false, _) => 1 / 4
  | (true, _) => 3 / 20

/-- The observation law Pr(M = m | Y = y). The endpoints are distinct. -/
noncomputable def K (y : Label) (m : Obs) : ℝ :=
  (if y = u m then pU m else 0) + (if y = v m then pV m else 0)

theorem K_u (m : Obs) : K (u m) m = pU m := by
  have h := u_ne_v m
  simp [K, h]

theorem K_v (m : Obs) : K (v m) m = pV m := by
  have h := (u_ne_v m).symm
  simp [K, h]

theorem K_zero {y : Label} {m : Obs} (h1 : ¬ y = u m) (h2 : ¬ y = v m) : K y m = 0 := by
  simp [K, h1, h2]

theorem row_sum : ∀ y : Label, ∑ m : Obs, K y m = 1 := by
  intro y
  rcases y with ⟨k, h, l⟩
  cases k <;> cases h <;> cases l <;>
    norm_num [K, u, v, nx, pU, pV, Fintype.sum_prod_type, Fintype.sum_bool]

theorem sum_two (a c : Label) (p q : ℝ) (f : Label → ℝ) :
    ∑ y : Label, ((if y = a then p else 0) + (if y = c then q else 0)) * f y =
      p * f a + q * f c := by
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

/-- Real-valued randomized policies using only their stated inputs. -/
structure Policy where
  r : Obs → ℝ
  free : Obs → Label → ℝ
  paid : Obs → Bool → Label → ℝ
  r0 : ∀ m, 0 ≤ r m
  r1 : ∀ m, r m ≤ 1
  free0 : ∀ m y, 0 ≤ free m y
  freeS : ∀ m, ∑ y : Label, free m y = 1
  paid0 : ∀ m z y, 0 ≤ paid m z y
  paidS : ∀ m z, ∑ y : Label, paid m z y = 1

/-- Pr(prediction ≠ y | Y = y, M = m). -/
noncomputable def miss (b : Label → Bool) (p : Policy) (y : Label) (m : Obs) : ℝ :=
  (1 - p.r m) * (1 - p.free m y) + p.r m * (1 - p.paid m (b y) y)

noncomputable def classErr (b : Label → Bool) (p : Policy) (y : Label) : ℝ :=
  ∑ m : Obs, K y m * miss b p y m

noncomputable def meanErr (b : Label → Bool) (p : Policy) : ℝ :=
  ∑ y : Label, (1 / 8 : ℝ) * classErr b p y

noncomputable def worstErr (b : Label → Bool) (p : Policy) : ℝ :=
  (Finset.univ : Finset Label).sup' Finset.univ_nonempty (classErr b p)

noncomputable def spend (p : Policy) : ℝ :=
  ∑ m : Obs, (∑ y : Label, (1 / 8 : ℝ) * K y m) * p.r m

/-- G = 1 - sum over m of max over y of Pr(Y = y, M = m). -/
noncomputable def freeBayes : ℝ :=
  1 - ∑ m : Obs, (Finset.univ : Finset Label).sup' Finset.univ_nonempty
    (fun y => (1 / 8 : ℝ) * K y m)

def Safe (b : Label → Bool) (p : Policy) : Prop := meanErr b p ≤ freeBayes

/- Elementary aggregation facts. -/

theorem class_le_worst (b : Label → Bool) (p : Policy) (y : Label) :
    classErr b p y ≤ worstErr b p :=
  Finset.le_sup' (classErr b p) (Finset.mem_univ y)

theorem mean_le_worst (b : Label → Bool) (p : Policy) : meanErr b p ≤ worstErr b p := by
  have h := class_le_worst b p
  unfold meanErr
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  linarith [h (false, false, false), h (false, false, true), h (false, true, false),
    h (false, true, true), h (true, false, false), h (true, false, true),
    h (true, true, false), h (true, true, true)]

theorem worst_const {b : Label → Bool} {p : Policy} {t : ℝ}
    (h : ∀ y, classErr b p y = t) : worstErr b p = t := by
  apply le_antisymm
  · unfold worstErr
    apply Finset.sup'_le
    intro y _
    exact le_of_eq (h y)
  · exact (h (false, false, false)).symm.le.trans (class_le_worst b p _)

theorem mean_const {b : Label → Bool} {p : Policy} {t : ℝ}
    (h : ∀ y, classErr b p y = t) : meanErr b p = t := by
  unfold meanErr
  simp only [h, Fintype.sum_prod_type, Fintype.sum_bool]
  linarith

theorem mean_eq (b : Label → Bool) (p : Policy) :
    meanErr b p = ∑ m : Obs, (1 / 8 : ℝ) *
      (pU m * miss b p (u m) m + pV m * miss b p (v m) m) := by
  unfold meanErr classErr
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum]
  exact congrArg (fun t => (1 / 8 : ℝ) * t)
    (sum_two (u m) (v m) (pU m) (pV m) (fun y => miss b p y m))

theorem obs_mass (m : Obs) : ∑ y : Label, (1 / 8 : ℝ) * K y m = 1 / 16 := by
  have h := sum_two (u m) (v m) (pU m) (pV m) (fun _ => 1)
  simp only [mul_one] at h
  have h' : ∑ y : Label, K y m = pU m + pV m := h
  rw [← Finset.mul_sum, h']
  rcases m with ⟨k, t⟩
  cases k <;> norm_num [pU, pV]

theorem spend_eq (p : Policy) : spend p = (1 / 16) * ∑ m : Obs, p.r m := by
  unfold spend
  simp only [obs_mass]
  rw [Finset.mul_sum]

theorem pV_bounds (m : Obs) : 0 ≤ pV m ∧ pV m ≤ pU m := by
  rcases m with ⟨k, t⟩
  cases k <;> norm_num [pU, pV]

theorem max_mass (m : Obs) :
    (Finset.univ : Finset Label).sup' Finset.univ_nonempty
      (fun y => (1 / 8 : ℝ) * K y m) = 1 / 8 * pU m := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro y _
    show (1 / 8 : ℝ) * K y m ≤ 1 / 8 * pU m
    have hp := pV_bounds m
    rcases Classical.em (y = u m) with h1 | h1
    · have e : K y m = pU m := by
        rw [h1]
        exact K_u m
      linarith [e]
    · rcases Classical.em (y = v m) with h2 | h2
      · have e : K y m = pV m := by
          rw [h2]
          exact K_v m
        linarith [e, hp.2]
      · have e : K y m = 0 := K_zero h1 h2
        linarith [e, hp.1, hp.2]
  · have e : (1 / 8 : ℝ) * pU m = 1 / 8 * K (u m) m := by rw [K_u]
    rw [e]
    exact Finset.le_sup' (fun y => (1 / 8 : ℝ) * K y m) (Finset.mem_univ (u m))

theorem freeBayes_eq : freeBayes = 2 / 5 := by
  have h : ∑ m : Obs, (Finset.univ : Finset Label).sup' Finset.univ_nonempty
      (fun y => (1 / 8 : ℝ) * K y m) = ∑ m : Obs, (1 / 8 : ℝ) * pU m :=
    Finset.sum_congr rfl (fun m _ => max_mass m)
  unfold freeBayes
  rw [h]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pU]
  norm_num

theorem safe_const {b : Label → Bool} {p : Policy} {t : ℝ}
    (h : ∀ y, classErr b p y = t) (ht : t ≤ 2 / 5) : Safe b p := by
  unfold Safe
  rw [mean_const h, freeBayes_eq]
  exact ht

/- Uncut pairs and the unresolved fraction. -/

def ind (x y : Bool) : ℕ := if x = y then 1 else 0

/-- One when the partition fails to separate the observed pair, zero otherwise. -/
def unc (b : Label → Bool) (m : Obs) : ℕ := ind (b (u m)) (b (v m))

theorem unc_zero_or_one (b : Label → Bool) (m : Obs) : unc b m = 0 ∨ unc b m = 1 := by
  have h : ∀ x y : Bool, ind x y = 0 ∨ ind x y = 1 := by decide
  exact h (b (u m)) (b (v m))

/-- The unresolved fraction: 1 on an uncut pair and 1 - r on a cut pair. -/
noncomputable def gp (b : Label → Bool) (r : Obs → ℝ) (m : Obs) : ℝ :=
  1 - r m * (1 - (unc b m : ℝ))

theorem gp_same (b : Label → Bool) (r : Obs → ℝ) (m : Obs) (h : b (u m) = b (v m)) :
    gp b r m = 1 := by
  have hu : unc b m = 1 := by
    unfold unc ind
    exact if_pos h
  rw [gp, hu]
  norm_num

theorem gp_diff (b : Label → Bool) (r : Obs → ℝ) (m : Obs) (h : ¬ b (u m) = b (v m)) :
    gp b r m = 1 - r m := by
  have hu : unc b m = 0 := by
    unfold unc ind
    exact if_neg h
  rw [gp, hu]
  norm_num

theorem one_sub_le_gp (b : Label → Bool) (p : Policy) (m : Obs) :
    1 - p.r m ≤ gp b p.r m := by
  rcases Classical.em (b (u m) = b (v m)) with h | h
  · linarith [gp_same b p.r m h, p.r0 m]
  · linarith [gp_diff b p.r m h]

theorem prob_le_one (f : Label → ℝ) (h0 : ∀ y, 0 ≤ f y) (h1 : ∑ y : Label, f y = 1)
    (a : Label) : f a ≤ 1 := by
  have h := Finset.single_le_sum (f := f) (s := Finset.univ)
    (fun i _ => h0 i) (Finset.mem_univ a)
  rw [h1] at h
  exact h

theorem two_le (f : Label → ℝ) (h0 : ∀ y, 0 ≤ f y) (h1 : ∑ y : Label, f y = 1)
    {a c : Label} (hac : a ≠ c) : f a + f c ≤ 1 := by
  have h : ∑ y : Label, ((if y = a then (1 : ℝ) else 0) + (if y = c then (1 : ℝ) else 0)) * f y ≤
      ∑ y : Label, f y := by
    apply Finset.sum_le_sum
    intro y _
    have hy := h0 y
    rcases Classical.em (y = a) with e1 | e1
    · have e2 : ¬ y = c := fun e => hac (e1.symm.trans e)
      rw [if_pos e1, if_neg e2]
      linarith
    · rcases Classical.em (y = c) with e2 | e2
      · rw [if_neg e1, if_pos e2]
        linarith
      · rw [if_neg e1, if_neg e2]
        linarith
  rw [sum_two a c 1 1 f, h1] at h
  linarith

theorem miss_nonneg (b : Label → Bool) (p : Policy) (y : Label) (m : Obs) :
    0 ≤ miss b p y m := by
  have hf := prob_le_one (p.free m) (p.free0 m) (p.freeS m) y
  have hp := prob_le_one (p.paid m (b y)) (p.paid0 m (b y)) (p.paidS m (b y)) y
  unfold miss
  exact add_nonneg (mul_nonneg (sub_nonneg.2 (p.r1 m)) (sub_nonneg.2 hf))
    (mul_nonneg (p.r0 m) (sub_nonneg.2 hp))

/-- Endpoint errors on one observation sum to at least the unresolved fraction. -/
theorem miss_pair (b : Label → Bool) (p : Policy) (m : Obs) :
    gp b p.r m ≤ miss b p (u m) m + miss b p (v m) m := by
  have hf := two_le (p.free m) (p.free0 m) (p.freeS m) (u_ne_v m)
  have a1 := mul_nonneg (sub_nonneg.2 (p.r1 m)) (sub_nonneg.2 hf)
  rcases Classical.em (b (u m) = b (v m)) with h | h
  · have hp := two_le (p.paid m (b (u m))) (p.paid0 m (b (u m)))
      (p.paidS m (b (u m))) (u_ne_v m)
    have a2 := mul_nonneg (p.r0 m) (sub_nonneg.2 hp)
    have hg := gp_same b p.r m h
    unfold miss
    rw [← h]
    linarith [a1, a2, hg]
  · have hu := prob_le_one (p.paid m (b (u m))) (p.paid0 m (b (u m)))
      (p.paidS m (b (u m))) (u m)
    have hv := prob_le_one (p.paid m (b (v m))) (p.paid0 m (b (v m)))
      (p.paidS m (b (v m))) (v m)
    have a2 := mul_nonneg (p.r0 m) (sub_nonneg.2 hu)
    have a3 := mul_nonneg (p.r0 m) (sub_nonneg.2 hv)
    have hg := gp_diff b p.r m h
    unfold miss
    linarith [a1, a2, a3, hg]

/-- Smaller joint endpoint mass of each pair. -/
noncomputable def low : Obs → ℝ
  | (false, _) => 1 / 32
  | (true, _) => 3 / 160

theorem mean_ge (b : Label → Bool) (p : Policy) :
    ∑ m : Obs, low m * gp b p.r m ≤ meanErr b p := by
  rw [mean_eq]
  apply Finset.sum_le_sum
  intro m _
  have h := miss_pair b p m
  have h1 := miss_nonneg b p (u m) m
  have h2 := miss_nonneg b p (v m) m
  rcases m with ⟨k, t⟩
  cases k
  · simp only [low, pU, pV]
    linarith
  · simp only [low, pU, pV]
    linarith

theorem low_sum : ∑ m : Obs, low m = 2 / 5 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, low]
  norm_num

/-- Mean bound valid for every partition and policy. -/
theorem global_bound (b : Label → Bool) (p : Policy) :
    2 / 5 - spend p / 2 ≤ meanErr b p := by
  have key : ∑ m : Obs, (low m - (1 / 32) * p.r m) ≤ ∑ m : Obs, low m * gp b p.r m := by
    apply Finset.sum_le_sum
    intro m _
    have hg := one_sub_le_gp b p m
    have h0 := p.r0 m
    rcases m with ⟨k, t⟩
    cases k
    · simp only [low]
      linarith
    · simp only [low]
      linarith
  have e : ∑ m : Obs, (low m - (1 / 32) * p.r m) = 2 / 5 - spend p / 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, low_sum, spend_eq]
    linarith
  have h := mean_ge b p
  linarith

/-- Number C of uncut cross pairs. -/
def crossCount (b : Label → Bool) : ℕ := ∑ t : Bool × Ix, unc b (false, t)

/-- Number D of uncut cycle pairs. -/
def cycleCount (b : Label → Bool) : ℕ := ∑ t : Bool × Ix, unc b (true, t)

theorem cast_cross (b : Label → Bool) :
    (crossCount b : ℝ) = ∑ t : Bool × Ix, (unc b (false, t) : ℝ) := by
  simp only [crossCount, Fintype.sum_prod_type, Fintype.sum_bool, Nat.cast_add]

theorem cast_cycle (b : Label → Bool) :
    (cycleCount b : ℝ) = ∑ t : Bool × Ix, (unc b (true, t) : ℝ) := by
  simp only [cycleCount, Fintype.sum_prod_type, Fintype.sum_bool, Nat.cast_add]

/-- Mean bound that charges for uncut cross pairs. -/
theorem refined_bound (b : Label → Bool) (p : Policy) :
    2 / 5 - (3 / 10) * spend p - (8 - (crossCount b : ℝ)) / 80 ≤ meanErr b p := by
  have h := mean_ge b p
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at h
  have hc : ∑ t : Bool × Ix, (3 / 160 - 3 / 160 * p.r (true, t)) ≤
      ∑ t : Bool × Ix, low (true, t) * gp b p.r (true, t) := by
    apply Finset.sum_le_sum
    intro t _
    have hg := one_sub_le_gp b p (true, t)
    simp only [low]
    linarith
  have hx : ∑ t : Bool × Ix,
      (1 / 32 - 3 / 160 * p.r (false, t) - 1 / 80 * (1 - (unc b (false, t) : ℝ))) ≤
      ∑ t : Bool × Ix, low (false, t) * gp b p.r (false, t) := by
    apply Finset.sum_le_sum
    intro t _
    have h0 := p.r0 (false, t)
    have h1 := p.r1 (false, t)
    simp only [low]
    rcases unc_zero_or_one b (false, t) with hu | hu
    · simp only [gp, hu, Nat.cast_zero]
      linarith
    · simp only [gp, hu, Nat.cast_one]
      linarith
  have ec : ∑ t : Bool × Ix, (3 / 160 - 3 / 160 * p.r (true, t)) =
      3 / 20 - 3 / 160 * ∑ t : Bool × Ix, p.r (true, t) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    linarith
  have ex : ∑ t : Bool × Ix,
      (1 / 32 - 3 / 160 * p.r (false, t) - 1 / 80 * (1 - (unc b (false, t) : ℝ))) =
      1 / 4 - 3 / 160 * ∑ t : Bool × Ix, p.r (false, t)
        - 1 / 80 * (8 - ∑ t : Bool × Ix, (unc b (false, t) : ℝ)) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    linarith
  have hs : spend p = (1 / 16) *
      (∑ t : Bool × Ix, p.r (true, t) + ∑ t : Bool × Ix, p.r (false, t)) := by
    rw [spend_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [ec] at hc
  rw [ex] at hx
  rw [hs, cast_cross]
  linarith

/-- Mean bound at a constant review probability. The case c = 1 is full review. -/
theorem const_bound (b : Label → Bool) (p : Policy) (c : ℝ) (h : ∀ m, p.r m = c) :
    2 / 5 * (1 - c) + c * (5 * (crossCount b : ℝ) + 3 * (cycleCount b : ℝ)) / 160
      ≤ meanErr b p := by
  have hm := mean_ge b p
  have e : ∑ m : Obs, low m * gp b p.r m =
      2 / 5 * (1 - c) + c * (5 * (crossCount b : ℝ) + 3 * (cycleCount b : ℝ)) / 160 := by
    rw [cast_cross, cast_cycle]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, low, gp, h]
    linarith
  linarith

/- Finite combinatorics of the 256 partitions. -/

def cBits (a0 a1 a2 a3 c0 c1 c2 c3 : Bool) : ℕ :=
  ind a0 c0 + ind a1 c1 + ind a2 c2 + ind a3 c3 +
    ind a0 c1 + ind a1 c2 + ind a2 c3 + ind a3 c0

def dBits (a0 a1 a2 a3 c0 c1 c2 c3 : Bool) : ℕ :=
  ind a0 a1 + ind a1 a2 + ind a2 a3 + ind a3 a0 +
    ind c0 c1 + ind c1 c2 + ind c2 c3 + ind c3 c0

/-- One when all three bits agree. -/
def same3 (x y z : Bool) : ℕ := if x = y then (if y = z then 1 else 0) else 0

/-- A triangle has exactly one or exactly three uncut edges. -/
theorem tri_sum : ∀ x y z : Bool,
    ind x y + ind x z + ind y z = 1 + 2 * same3 x y z := by decide

/-- A four-cycle has an even number of uncut edges. -/
theorem square_even : ∀ p q r s : Bool,
    (ind p q + ind q r + ind r s + ind s p) % 2 = 0 := by decide

/-- The arithmetic consequence of the triangle and four-cycle identities. -/
theorem count_arith (C DL DR s t : ℕ) (h1 : C + DR = 4 + 2 * s)
    (h2 : C + DL = 4 + 2 * t) (e1 : DR % 2 = 0) (e2 : DL % 2 = 0) :
    20 ≤ 5 * C + 3 * (DL + DR) ∧
    (22 ≤ 5 * C + 3 * (DL + DR) ∨ (C = 4 ∧ DL + DR = 0)) := by
  omega

theorem bits : ∀ a0 a1 a2 a3 c0 c1 c2 c3 : Bool,
    20 ≤ 5 * cBits a0 a1 a2 a3 c0 c1 c2 c3 + 3 * dBits a0 a1 a2 a3 c0 c1 c2 c3 ∧
    (22 ≤ 5 * cBits a0 a1 a2 a3 c0 c1 c2 c3 + 3 * dBits a0 a1 a2 a3 c0 c1 c2 c3 ∨
      (cBits a0 a1 a2 a3 c0 c1 c2 c3 = 4 ∧ dBits a0 a1 a2 a3 c0 c1 c2 c3 = 0)) := by
  intro a0 a1 a2 a3 c0 c1 c2 c3
  have hd : dBits a0 a1 a2 a3 c0 c1 c2 c3 =
      (ind a0 a1 + ind a1 a2 + ind a2 a3 + ind a3 a0) +
        (ind c0 c1 + ind c1 c2 + ind c2 c3 + ind c3 c0) := by
    unfold dBits
    omega
  have h1 : cBits a0 a1 a2 a3 c0 c1 c2 c3 +
      (ind c0 c1 + ind c1 c2 + ind c2 c3 + ind c3 c0) =
      4 + 2 * (same3 a0 c0 c1 + same3 a1 c1 c2 + same3 a2 c2 c3 + same3 a3 c3 c0) := by
    have t0 := tri_sum a0 c0 c1
    have t1 := tri_sum a1 c1 c2
    have t2 := tri_sum a2 c2 c3
    have t3 := tri_sum a3 c3 c0
    unfold cBits
    omega
  have h2 : cBits a0 a1 a2 a3 c0 c1 c2 c3 +
      (ind a0 a1 + ind a1 a2 + ind a2 a3 + ind a3 a0) =
      4 + 2 * (same3 a0 a1 c1 + same3 a1 a2 c2 + same3 a2 a3 c3 + same3 a3 a0 c0) := by
    have t0 := tri_sum a0 a1 c1
    have t1 := tri_sum a1 a2 c2
    have t2 := tri_sum a2 a3 c3
    have t3 := tri_sum a3 a0 c0
    unfold cBits
    omega
  rw [hd]
  exact count_arith _ _ _ _ _ h1 h2 (square_even c0 c1 c2 c3) (square_even a0 a1 a2 a3)

theorem cross_bits (b : Label → Bool) :
    crossCount b = cBits (b (false, false, false)) (b (false, false, true))
      (b (false, true, false)) (b (false, true, true)) (b (true, false, false))
      (b (true, false, true)) (b (true, true, false)) (b (true, true, true)) := by
  simp only [crossCount, cBits, unc, u, v, nx, Fintype.sum_prod_type, Fintype.sum_bool]
    <;> omega

theorem cycle_bits (b : Label → Bool) :
    cycleCount b = dBits (b (false, false, false)) (b (false, false, true))
      (b (false, true, false)) (b (false, true, true)) (b (true, false, false))
      (b (true, false, true)) (b (true, true, false)) (b (true, true, true)) := by
  simp only [cycleCount, dBits, unc, u, v, nx, Fintype.sum_prod_type, Fintype.sum_bool]
    <;> omega

theorem count_facts (b : Label → Bool) :
    20 ≤ 5 * crossCount b + 3 * cycleCount b ∧
    (22 ≤ 5 * crossCount b + 3 * cycleCount b ∨
      (crossCount b = 4 ∧ cycleCount b = 0)) := by
  rw [cross_bits, cycle_bits]
  exact bits _ _ _ _ _ _ _ _

theorem count_lower (b : Label → Bool) :
    (20 : ℝ) ≤ 5 * (crossCount b : ℝ) + 3 * (cycleCount b : ℝ) := by
  have h : ((20 : ℕ) : ℝ) ≤ ((5 * crossCount b + 3 * cycleCount b : ℕ) : ℝ) :=
    Nat.cast_le.2 (count_facts b).1
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h

theorem count_gap (b : Label → Bool) (hb : 22 ≤ 5 * crossCount b + 3 * cycleCount b) :
    (22 : ℝ) ≤ 5 * (crossCount b : ℝ) + 3 * (cycleCount b : ℝ) := by
  have h : ((22 : ℕ) : ℝ) ≤ ((5 * crossCount b + 3 * cycleCount b : ℕ) : ℝ) :=
    Nat.cast_le.2 hb
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h

/- Explicit policies: decode cut pairs perfectly after review, otherwise use the
   designated free rule (fair on cross pairs, first endpoint on cycle pairs). -/

noncomputable def gU : Obs → ℝ
  | (false, _) => 1 / 2
  | (true, _) => 1

theorem gU_bounds (m : Obs) : 0 ≤ gU m ∧ gU m ≤ 1 := by
  rcases m with ⟨k, t⟩
  cases k <;> norm_num [gU]

noncomputable def guess (m : Obs) (y : Label) : ℝ :=
  (if y = u m then gU m else 0) + (if y = v m then 1 - gU m else 0)

theorem ite_val_nonneg (c : Prop) [Decidable c] {t : ℝ} (h : 0 ≤ t) :
    0 ≤ (if c then t else 0) := by
  rcases Classical.em c with hc | hc
  · rw [if_pos hc]
    exact h
  · exact le_of_eq (if_neg hc).symm

theorem guess_nonneg (m : Obs) (y : Label) : 0 ≤ guess m y := by
  have h := gU_bounds m
  unfold guess
  exact add_nonneg (ite_val_nonneg (y = u m) h.1)
    (ite_val_nonneg (y = v m) (sub_nonneg.2 h.2))

theorem guess_sum (m : Obs) : ∑ y : Label, guess m y = 1 := by
  have h := sum_two (u m) (v m) (gU m) (1 - gU m) (fun _ => 1)
  simp only [mul_one] at h
  have h' : ∑ y : Label, guess m y = gU m + (1 - gU m) := h
  linarith

theorem guess_u (m : Obs) : guess m (u m) = gU m := by
  have h := u_ne_v m
  simp [guess, h]

theorem guess_v (m : Obs) : guess m (v m) = 1 - gU m := by
  have h := (u_ne_v m).symm
  simp [guess, h]

noncomputable def point (a y : Label) : ℝ := if y = a then 1 else 0

theorem point_nonneg (a y : Label) : 0 ≤ point a y := by
  unfold point
  exact ite_val_nonneg (y = a) zero_le_one

theorem point_sum (a : Label) : ∑ y : Label, point a y = 1 := by
  have h : ∑ y : Label, point a y = point a a := by
    apply Finset.sum_eq_single a
    · intro y _ hy
      unfold point
      exact if_neg hy
    · intro hn
      exact False.elim (hn (Finset.mem_univ a))
  rw [h]
  unfold point
  exact if_pos rfl

theorem point_self (a : Label) : point a a = 1 := by
  simp [point]

noncomputable def paidW (b : Label → Bool) (m : Obs) (z : Bool) : Label → ℝ :=
  if b (u m) = b (v m) then guess m
  else if b (u m) = z then point (u m) else point (v m)

theorem paidW_nonneg (b : Label → Bool) (m : Obs) (z : Bool) (y : Label) :
    0 ≤ paidW b m z y := by
  unfold paidW
  rcases Classical.em (b (u m) = b (v m)) with h1 | h1
  · rw [if_pos h1]
    exact guess_nonneg m y
  · rw [if_neg h1]
    rcases Classical.em (b (u m) = z) with h2 | h2
    · rw [if_pos h2]
      exact point_nonneg _ y
    · rw [if_neg h2]
      exact point_nonneg _ y

theorem paidW_sum (b : Label → Bool) (m : Obs) (z : Bool) :
    ∑ y : Label, paidW b m z y = 1 := by
  unfold paidW
  rcases Classical.em (b (u m) = b (v m)) with h1 | h1
  · rw [if_pos h1]
    exact guess_sum m
  · rw [if_neg h1]
    rcases Classical.em (b (u m) = z) with h2 | h2
    · rw [if_pos h2]
      exact point_sum _
    · rw [if_neg h2]
      exact point_sum _

noncomputable def wit (b : Label → Bool) (r : Obs → ℝ)
    (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m ≤ 1) : Policy :=
  Policy.mk r guess (paidW b) h0 h1 guess_nonneg guess_sum (paidW_nonneg b)
    (paidW_sum b)

theorem miss_u (b : Label → Bool) (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m)
    (h1 : ∀ m, r m ≤ 1) (m : Obs) :
    miss b (wit b r h0 h1) (u m) m = gp b r m * (1 - gU m) := by
  show (1 - r m) * (1 - guess m (u m)) + r m * (1 - paidW b m (b (u m)) (u m)) =
    gp b r m * (1 - gU m)
  rcases Classical.em (b (u m) = b (v m)) with h | h
  · have e : paidW b m (b (u m)) = guess m := by
      unfold paidW
      exact if_pos h
    rw [e, guess_u, gp_same b r m h]
    linarith
  · have e : paidW b m (b (u m)) = point (u m) := by
      unfold paidW
      rw [if_neg h, if_pos rfl]
    rw [e, guess_u, point_self, gp_diff b r m h]
    linarith

theorem miss_v (b : Label → Bool) (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m)
    (h1 : ∀ m, r m ≤ 1) (m : Obs) :
    miss b (wit b r h0 h1) (v m) m = gp b r m * gU m := by
  show (1 - r m) * (1 - guess m (v m)) + r m * (1 - paidW b m (b (v m)) (v m)) =
    gp b r m * gU m
  rcases Classical.em (b (u m) = b (v m)) with h | h
  · have e : paidW b m (b (v m)) = guess m := by
      unfold paidW
      exact if_pos h
    rw [e, guess_v, gp_same b r m h]
    linarith
  · have e : paidW b m (b (v m)) = point (v m) := by
      unfold paidW
      simp only [if_neg h]
    rw [e, guess_v, point_self, gp_diff b r m h]
    linarith

noncomputable def part (b : Label → Bool) (r : Obs → ℝ) (y : Label) (m : Obs) : ℝ :=
  (if y = u m then pU m * (gp b r m * (1 - gU m)) else 0) +
    (if y = v m then pV m * (gp b r m * gU m) else 0)

theorem wit_err (b : Label → Bool) (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m)
    (h1 : ∀ m, r m ≤ 1) (y : Label) :
    classErr b (wit b r h0 h1) y = ∑ m : Obs, part b r y m := by
  unfold classErr
  apply Finset.sum_congr rfl
  intro m _
  rcases Classical.em (y = u m) with e1 | e1
  · rw [e1]
    unfold part
    rw [K_u, miss_u, if_pos rfl, if_neg (u_ne_v m), add_zero]
  · rcases Classical.em (y = v m) with e2 | e2
    · rw [e2]
      unfold part
      rw [K_v, miss_v, if_neg (u_ne_v m).symm, if_pos rfl, zero_add]
    · unfold part
      rw [K_zero e1 e2, if_neg e1, if_neg e2, zero_mul, add_zero]

theorem err_L (b : Label → Bool) (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m)
    (h1 : ∀ m, r m ≤ 1) (j : Ix) :
    classErr b (wit b r h0 h1) (false, nx j) =
      1 / 8 * (gp b r (false, false, nx j) + gp b r (false, true, nx j)) +
        3 / 20 * gp b r (true, false, j) := by
  rw [wit_err]
  rcases j with ⟨h, l⟩
  cases h <;> cases l <;>
    simp [part, Fintype.sum_prod_type, u, v, nx, pU, pV, gU] <;>
    linarith

theorem err_R (b : Label → Bool) (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m)
    (h1 : ∀ m, r m ≤ 1) (j : Ix) :
    classErr b (wit b r h0 h1) (true, nx j) =
      1 / 8 * (gp b r (false, false, nx j) + gp b r (false, true, j)) +
        3 / 20 * gp b r (true, true, j) := by
  rw [wit_err]
  rcases j with ⟨h, l⟩
  cases h <;> cases l <;>
    simp [part, Fintype.sum_prod_type, u, v, nx, pU, pV, gU] <;>
    linarith

/- Partitions that cut every cycle leave exactly one uncut cross pair per label. -/

theorem tri : ∀ x y z : Bool, ind y z = 0 → ind x y + ind x z = 1 := by decide

theorem tri2 : ∀ x y z : Bool, ind x y = 0 → ind y z + ind x z = 1 := by decide

theorem cyc_zero {b : Label → Bool} (hD : cycleCount b = 0) :
    ∀ t : Bool × Ix, unc b (true, t) = 0 := by
  intro t
  unfold cycleCount at hD
  exact Finset.sum_eq_zero_iff.mp hD t (Finset.mem_univ t)

theorem L_fact (b : Label → Bool) (hz : ∀ t : Bool × Ix, unc b (true, t) = 0) (j : Ix) :
    (unc b (false, false, nx j) : ℝ) + (unc b (false, true, nx j) : ℝ) = 1 := by
  have h : unc b (false, false, nx j) + unc b (false, true, nx j) = 1 :=
    tri (b (false, nx j)) (b (true, nx j)) (b (true, nx (nx j))) (hz (true, nx j))
  have h' := congrArg (fun (n : ℕ) => (n : ℝ)) h
  simpa only [Nat.cast_add, Nat.cast_one] using h'

theorem R_fact (b : Label → Bool) (hz : ∀ t : Bool × Ix, unc b (true, t) = 0) (j : Ix) :
    (unc b (false, false, nx j) : ℝ) + (unc b (false, true, j) : ℝ) = 1 := by
  have h : unc b (false, false, nx j) + unc b (false, true, j) = 1 :=
    tri2 (b (false, j)) (b (false, nx j)) (b (true, nx j)) (hz (false, j))
  have h' := congrArg (fun (n : ℕ) => (n : ℝ)) h
  simpa only [Nat.cast_add, Nat.cast_one] using h'

theorem P_const {b : Label → Bool} (hD : cycleCount b = 0) (c : ℝ)
    (h0 : 0 ≤ c) (h1 : c ≤ 1) (y : Label) :
    classErr b (wit b (fun _ => c) (fun _ => h0) (fun _ => h1)) y =
      (2 - c) / 8 + 3 / 20 * (1 - c) := by
  have hz := cyc_zero hD
  rcases y with ⟨k, i⟩
  rcases nx_surj i with ⟨j, rfl⟩
  cases k
  · rw [err_L]
    have hf := L_fact b hz j
    have e : (unc b (false, true, nx j) : ℝ) = 1 - (unc b (false, false, nx j) : ℝ) := by
      linarith
    simp only [gp, hz, e, Nat.cast_zero]
    linarith
  · rw [err_R]
    have hf := R_fact b hz j
    have e : (unc b (false, true, j) : ℝ) = 1 - (unc b (false, false, nx j) : ℝ) := by
      linarith
    simp only [gp, hz, e, Nat.cast_zero]
    linarith

/-- Review exactly the cut cross pairs, and every cycle with probability q. -/
noncomputable def rateP (b : Label → Bool) (q : ℝ) : Obs → ℝ
  | (false, t) => 1 - (unc b (false, t) : ℝ)
  | (true, _) => q

theorem rateP_nonneg (b : Label → Bool) (q : ℝ) (h : 0 ≤ q) : ∀ m, 0 ≤ rateP b q m := by
  intro m
  rcases m with ⟨k, t⟩
  cases k
  · simp only [rateP]
    rcases unc_zero_or_one b (false, t) with e | e <;> rw [e] <;> norm_num
  · simp only [rateP]
    exact h

theorem rateP_le_one (b : Label → Bool) (q : ℝ) (h : q ≤ 1) : ∀ m, rateP b q m ≤ 1 := by
  intro m
  rcases m with ⟨k, t⟩
  cases k
  · simp only [rateP]
    rcases unc_zero_or_one b (false, t) with e | e <;> rw [e] <;> norm_num
  · simp only [rateP]
    exact h

theorem gp_rateP_cross (b : Label → Bool) (q : ℝ) (t : Bool × Ix) :
    gp b (rateP b q) (false, t) = (unc b (false, t) : ℝ) := by
  rcases unc_zero_or_one b (false, t) with e | e <;> norm_num [gp, rateP, e]

theorem gp_rateP_cyc (b : Label → Bool) (q : ℝ)
    (hz : ∀ t : Bool × Ix, unc b (true, t) = 0) (t : Bool × Ix) :
    gp b (rateP b q) (true, t) = 1 - q := by
  simp only [gp, rateP, hz, Nat.cast_zero]
  linarith

theorem P_rate {b : Label → Bool} (hD : cycleCount b = 0) (q : ℝ)
    (h0 : 0 ≤ q) (h1 : q ≤ 1) (y : Label) :
    classErr b (wit b (rateP b q) (rateP_nonneg b q h0) (rateP_le_one b q h1)) y =
      1 / 8 + 3 / 20 * (1 - q) := by
  have hz := cyc_zero hD
  rcases y with ⟨k, i⟩
  rcases nx_surj i with ⟨j, rfl⟩
  cases k
  · rw [err_L]
    simp only [gp_rateP_cross, gp_rateP_cyc b q hz]
    linarith [L_fact b hz j]
  · rw [err_R]
    simp only [gp_rateP_cross, gp_rateP_cyc b q hz]
    linarith [R_fact b hz j]

theorem spend_rateP (b : Label → Bool) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    spend (wit b (rateP b q) (rateP_nonneg b q h0) (rateP_le_one b q h1)) =
      (8 - (crossCount b : ℝ) + 8 * q) / 16 := by
  rw [spend_eq, cast_cross]
  show (1 / 16 : ℝ) * ∑ m : Obs, rateP b q m =
    (8 - ∑ t : Bool × Ix, (unc b (false, t) : ℝ) + 8 * q) / 16
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, rateP]
  linarith

/-- The parity partition P. -/
def parityP : Label → Bool := fun y => y.2.2

theorem parity_cross : crossCount parityP = 4 :=
  (cross_bits parityP).trans (by decide)

theorem parity_cycle : cycleCount parityP = 0 :=
  (cycle_bits parityP).trans (by decide)

/-- The partition Q separating L from R. -/
def sideQ : Label → Bool := fun y => y.1

noncomputable def rateQ : Obs → ℝ
  | (false, _) => 1
  | (true, _) => 0

theorem rateQ_nonneg : ∀ m, 0 ≤ rateQ m := by
  intro m
  rcases m with ⟨k, t⟩
  cases k <;> norm_num [rateQ]

theorem rateQ_le_one : ∀ m, rateQ m ≤ 1 := by
  intro m
  rcases m with ⟨k, t⟩
  cases k <;> norm_num [rateQ]

theorem Q_err (y : Label) :
    classErr sideQ (wit sideQ rateQ rateQ_nonneg rateQ_le_one) y = 3 / 20 := by
  rcases y with ⟨k, i⟩
  rcases nx_surj i with ⟨j, rfl⟩
  cases k
  · rw [err_L]
    norm_num [gp, rateQ, unc, ind, sideQ, u, v]
  · rw [err_R]
    norm_num [gp, rateQ, unc, ind, sideQ, u, v]

theorem Q_spend : spend (wit sideQ rateQ rateQ_nonneg rateQ_le_one) = 1 / 2 := by
  rw [spend_eq]
  show (1 / 16 : ℝ) * ∑ m : Obs, rateQ m = 1 / 2
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, rateQ]
  norm_num

/-- With no review the designated free decoder has error 2/5 in every class. -/
theorem free_errors (y : Label) :
    classErr parityP (wit parityP (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)) y =
      2 / 5 :=
  (P_const parity_cycle 0 le_rfl zero_le_one y).trans (by norm_num)

/- A worst-class bound closing the tolerance gap up to 1/40. An uncut cycle pair
   oriented into an endpoint of an uncut cross pair forces error at least 14/85. -/

theorem K_nonneg (y : Label) (m : Obs) : 0 ≤ K y m := by
  have h := pV_bounds m
  unfold K
  exact add_nonneg (ite_val_nonneg (y = u m) (h.1.trans h.2))
    (ite_val_nonneg (y = v m) h.1)

theorem pair_le_sum {I : Type} [Fintype I] [DecidableEq I] (f : I → ℝ)
    (h0 : ∀ i, 0 ≤ f i) {a c : I} (hac : a ≠ c) : f a + f c ≤ ∑ i : I, f i := by
  have h1 := Finset.add_sum_erase (Finset.univ : Finset I) f (Finset.mem_univ a)
  have h2 := Finset.single_le_sum (f := f) (s := (Finset.univ : Finset I).erase a)
    (fun i _ => h0 i) (Finset.mem_erase.2 ⟨hac.symm, Finset.mem_univ c⟩)
  linarith

theorem class_ge_one (b : Label → Bool) (p : Policy) (y : Label) (m : Obs) :
    K y m * miss b p y m ≤ classErr b p y := by
  unfold classErr
  exact Finset.single_le_sum (f := fun m => K y m * miss b p y m) (s := Finset.univ)
    (fun i _ => mul_nonneg (K_nonneg y i) (miss_nonneg b p y i)) (Finset.mem_univ m)

theorem class_ge_two (b : Label → Bool) (p : Policy) (y : Label) {m n : Obs}
    (h : m ≠ n) :
    K y m * miss b p y m + K y n * miss b p y n ≤ classErr b p y := by
  unfold classErr
  exact pair_le_sum (fun m => K y m * miss b p y m)
    (fun i => mul_nonneg (K_nonneg y i) (miss_nonneg b p y i)) h

theorem gp_uncut (b : Label → Bool) (r : Obs → ℝ) (m : Obs) (h : unc b m = 1) :
    gp b r m = 1 := by
  rw [gp, h]
  norm_num

theorem miss_uncut (b : Label → Bool) (p : Policy) (m : Obs) (h : unc b m = 1) :
    1 ≤ miss b p (u m) m + miss b p (v m) m := by
  have hp := miss_pair b p m
  rw [gp_uncut b p.r m h] at hp
  exact hp

theorem pU_cross (n : Bool × Ix) : pU (false, n) = 1 / 4 := by
  norm_num [pU]

theorem pV_cross (n : Bool × Ix) : pV (false, n) = 1 / 4 := by
  norm_num [pV]

theorem pU_cycle (n : Bool × Ix) : pU (true, n) = 7 / 20 := by
  norm_num [pU]

theorem pV_cycle (n : Bool × Ix) : pV (true, n) = 3 / 20 := by
  norm_num [pV]

/-- The labels are d = (k, j), a = (k, nx j) and c. The cycle pair of d and a is uncut
    and the endpoint errors of the cross pair of a and c sum to at least one. -/
theorem chain_core (b : Label → Bool) (p : Policy) (k : Bool) (j : Ix) (n : Bool × Ix)
    (c : Label) (hm : unc b (true, k, j) = 1)
    (hs : 1 ≤ miss b p (k, nx j) (false, n) + miss b p c (false, n))
    (ka : K (k, nx j) (false, n) = 1 / 4) (kc : K c (false, n) = 1 / 4) :
    14 / 85 ≤ worstErr b p := by
  have hne : ((true, k, j) : Obs) ≠ (false, n) := by
    intro h
    have h2 : true = false := congrArg Prod.fst h
    exact absurd h2 (by decide)
  have e1 := class_ge_one b p (k, j) (true, k, j)
  have e2 := class_ge_two b p (k, nx j) hne
  have e3 := class_ge_one b p c (false, n)
  have kd : K (k, j) (true, k, j) = 7 / 20 :=
    (K_u (true, k, j)).trans (pU_cycle (k, j))
  have ke : K (k, nx j) (true, k, j) = 3 / 20 :=
    (K_v (true, k, j)).trans (pV_cycle (k, j))
  have h1 : 1 ≤ miss b p (k, j) (true, k, j) + miss b p (k, nx j) (true, k, j) :=
    miss_uncut b p (true, k, j) hm
  rw [kd] at e1
  rw [ke, ka] at e2
  rw [kc] at e3
  have t1 := class_le_worst b p (k, j)
  have t2 := class_le_worst b p (k, nx j)
  have t3 := class_le_worst b p c
  linarith

/-- Some uncut cycle pair oriented into (false, nx j) or (true, nx j) meets an uncut
    cross pair at that endpoint. -/
def Linked (b : Label → Bool) (j : Ix) : Prop :=
  (unc b (true, false, j) = 1 ∧ unc b (false, false, nx j) = 1) ∨
  (unc b (true, false, j) = 1 ∧ unc b (false, true, nx j) = 1) ∨
  (unc b (true, true, j) = 1 ∧ unc b (false, false, nx j) = 1) ∨
  (unc b (true, true, j) = 1 ∧ unc b (false, true, j) = 1)

theorem linked_worst (b : Label → Bool) (p : Policy) (j : Ix) (h : Linked b j) :
    14 / 85 ≤ worstErr b p := by
  rcases h with h | h | h | h
  · have hs : 1 ≤ miss b p (false, nx j) (false, false, nx j) +
        miss b p (true, nx j) (false, false, nx j) :=
      miss_uncut b p (false, false, nx j) h.2
    exact chain_core b p false j (false, nx j) (true, nx j) h.1 hs
      ((K_u (false, false, nx j)).trans (pU_cross (false, nx j)))
      ((K_v (false, false, nx j)).trans (pV_cross (false, nx j)))
  · have hs : 1 ≤ miss b p (false, nx j) (false, true, nx j) +
        miss b p (true, nx (nx j)) (false, true, nx j) :=
      miss_uncut b p (false, true, nx j) h.2
    exact chain_core b p false j (true, nx j) (true, nx (nx j)) h.1 hs
      ((K_u (false, true, nx j)).trans (pU_cross (true, nx j)))
      ((K_v (false, true, nx j)).trans (pV_cross (true, nx j)))
  · have h' : 1 ≤ miss b p (false, nx j) (false, false, nx j) +
        miss b p (true, nx j) (false, false, nx j) :=
      miss_uncut b p (false, false, nx j) h.2
    have hs : 1 ≤ miss b p (true, nx j) (false, false, nx j) +
        miss b p (false, nx j) (false, false, nx j) := by linarith
    exact chain_core b p true j (false, nx j) (false, nx j) h.1 hs
      ((K_v (false, false, nx j)).trans (pV_cross (false, nx j)))
      ((K_u (false, false, nx j)).trans (pU_cross (false, nx j)))
  · have h' : 1 ≤ miss b p (false, j) (false, true, j) +
        miss b p (true, nx j) (false, true, j) :=
      miss_uncut b p (false, true, j) h.2
    have hs : 1 ≤ miss b p (true, nx j) (false, true, j) +
        miss b p (false, j) (false, true, j) := by linarith
    exact chain_core b p true j (true, j) (false, j) h.1 hs
      ((K_v (false, true, j)).trans (pV_cross (true, j)))
      ((K_u (false, true, j)).trans (pU_cross (true, j)))

theorem nx_orbit : ∀ i j : Ix,
    j = i ∨ j = nx i ∨ j = nx (nx i) ∨ j = nx (nx (nx i)) := by decide

/-- Without a linked configuration, uncut cycle pairs propagate around both cycles.
    Hence either no cycle pair is uncut or all eight are. -/
theorem cycle_config (b : Label → Bool) :
    cycleCount b = 0 ∨ cycleCount b = 8 ∨ ∃ j : Ix, Linked b j := by
  rcases Classical.em (∃ j : Ix, Linked b j) with h | h
  · exact Or.inr (Or.inr h)
  · have hn : ∀ j : Ix, ¬ Linked b j := fun j hj => h ⟨j, hj⟩
    have sA : ∀ j : Ix, unc b (true, false, j) = 1 → unc b (true, true, nx j) = 1 := by
      intro j hj
      have t : unc b (false, false, nx j) + unc b (false, true, nx j) +
          unc b (true, true, nx j) =
          1 + 2 * same3 (b (false, nx j)) (b (true, nx j)) (b (true, nx (nx j))) :=
        tri_sum (b (false, nx j)) (b (true, nx j)) (b (true, nx (nx j)))
      have n1 : ¬ unc b (false, false, nx j) = 1 := by
        intro e
        apply hn j
        unfold Linked
        exact Or.inl ⟨hj, e⟩
      have n2 : ¬ unc b (false, true, nx j) = 1 := by
        intro e
        apply hn j
        unfold Linked
        exact Or.inr (Or.inl ⟨hj, e⟩)
      have z1 := unc_zero_or_one b (false, false, nx j)
      have z2 := unc_zero_or_one b (false, true, nx j)
      have z3 := unc_zero_or_one b (true, true, nx j)
      omega
    have sB : ∀ j : Ix, unc b (true, true, j) = 1 → unc b (true, false, j) = 1 := by
      intro j hj
      have t : unc b (true, false, j) + unc b (false, true, j) +
          unc b (false, false, nx j) =
          1 + 2 * same3 (b (false, j)) (b (false, nx j)) (b (true, nx j)) :=
        tri_sum (b (false, j)) (b (false, nx j)) (b (true, nx j))
      have n1 : ¬ unc b (false, false, nx j) = 1 := by
        intro e
        apply hn j
        unfold Linked
        exact Or.inr (Or.inr (Or.inl ⟨hj, e⟩))
      have n2 : ¬ unc b (false, true, j) = 1 := by
        intro e
        apply hn j
        unfold Linked
        exact Or.inr (Or.inr (Or.inr ⟨hj, e⟩))
      have z1 := unc_zero_or_one b (false, false, nx j)
      have z2 := unc_zero_or_one b (false, true, j)
      have z3 := unc_zero_or_one b (true, false, j)
      omega
    rcases Classical.em (∃ j : Ix, unc b (true, false, j) = 1) with hj | hj
    · apply Or.inr
      apply Or.inl
      rcases hj with ⟨j0, a0⟩
      have s : ∀ j : Ix, unc b (true, false, j) = 1 → unc b (true, false, nx j) = 1 :=
        fun j hj => sB (nx j) (sA j hj)
      have a1 := s j0 a0
      have a2 := s (nx j0) a1
      have a3 := s (nx (nx j0)) a2
      have allA : ∀ i : Ix, unc b (true, false, i) = 1 := by
        intro i
        rcases nx_orbit j0 i with e | e | e | e
        · rw [e]
          exact a0
        · rw [e]
          exact a1
        · rw [e]
          exact a2
        · rw [e]
          exact a3
      have allB : ∀ i : Ix, unc b (true, true, i) = 1 := by
        intro i
        rcases nx_surj i with ⟨j, rfl⟩
        exact sA j (allA j)
      have hall : ∀ t : Bool × Ix, unc b (true, t) = 1 := by
        intro t
        rcases t with ⟨k, i⟩
        cases k
        · exact allA i
        · exact allB i
      have c0 : unc b (true, false, false, false) = 1 := hall (false, false, false)
      have c1 : unc b (true, false, false, true) = 1 := hall (false, false, true)
      have c2 : unc b (true, false, true, false) = 1 := hall (false, true, false)
      have c3 : unc b (true, false, true, true) = 1 := hall (false, true, true)
      have c4 : unc b (true, true, false, false) = 1 := hall (true, false, false)
      have c5 : unc b (true, true, false, true) = 1 := hall (true, false, true)
      have c6 : unc b (true, true, true, false) = 1 := hall (true, true, false)
      have c7 : unc b (true, true, true, true) = 1 := hall (true, true, true)
      simp only [cycleCount, Fintype.sum_prod_type, Fintype.sum_bool]
      omega
    · apply Or.inl
      unfold cycleCount
      apply Finset.sum_eq_zero
      intro t _
      rcases t with ⟨k, i⟩
      cases k
      · rcases unc_zero_or_one b (true, false, i) with e | e
        · exact e
        · exact False.elim (hj ⟨i, e⟩)
      · rcases unc_zero_or_one b (true, true, i) with e | e
        · exact e
        · exact False.elim (hj ⟨i, sB i e⟩)

theorem cross_four {b : Label → Bool} (hD : cycleCount b = 0) : crossCount b = 4 := by
  have hz := cyc_zero hD
  have h : ∀ j : Ix, unc b (false, false, nx j) + unc b (false, true, nx j) = 1 :=
    fun j => tri (b (false, nx j)) (b (true, nx j)) (b (true, nx (nx j)))
      (hz (true, nx j))
  have h0 : unc b (false, false, false, false) + unc b (false, true, false, false) = 1 :=
    h (true, true)
  have h1 : unc b (false, false, false, true) + unc b (false, true, false, true) = 1 :=
    h (false, false)
  have h2 : unc b (false, false, true, false) + unc b (false, true, true, false) = 1 :=
    h (false, true)
  have h3 : unc b (false, false, true, true) + unc b (false, true, true, true) = 1 :=
    h (true, false)
  simp only [crossCount, Fintype.sum_prod_type, Fintype.sum_bool]
  omega

/-- Under full review every partition outside C = 4, D = 0 has worst-class error at
    least 3/20. -/
theorem full_gap (b : Label → Bool) (p : Policy) (hr : ∀ m, p.r m = 1) :
    (crossCount b = 4 ∧ cycleCount b = 0) ∨ 3 / 20 ≤ worstErr b p := by
  rcases cycle_config b with h | h | h
  · exact Or.inl ⟨cross_four h, h⟩
  · apply Or.inr
    have hc := const_bound b p 1 hr
    have hD : (cycleCount b : ℝ) = 8 := by simp [h]
    have hC : (0 : ℝ) ≤ (crossCount b : ℝ) := Nat.cast_nonneg _
    rw [hD] at hc
    have hm := mean_le_worst b p
    linarith
  · rcases h with ⟨j, hj⟩
    apply Or.inr
    have h1 := linked_worst b p j hj
    linarith

/- Optimization problems. Each optimum below is an attained minimum. -/

/-- Safeguarded worst-class errors attainable by b under compulsory full review. -/
def FullVals (b : Label → Bool) : Set ℝ :=
  setOf (fun t => ∃ p : Policy, (∀ m, p.r m = 1) ∧ Safe b p ∧ worstErr b p = t)

def FullAll : Set ℝ := setOf (fun t => ∃ b : Label → Bool, t ∈ FullVals b)

/-- b is within tolerance of the full-review optimum over all partitions. -/
def Eligible (tol : ℝ) (b : Label → Bool) : Prop :=
  ∃ best : ℝ, IsLeast FullAll best ∧ ∃ t : ℝ, t ∈ FullVals b ∧ t ≤ best + tol

def JointVals (c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (b : Label → Bool) (p : Policy),
    Safe b p ∧ spend p ≤ c ∧ worstErr b p = t)

def RestrictedVals (tol c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (b : Label → Bool) (p : Policy),
    Eligible tol b ∧ Safe b p ∧ spend p ≤ c ∧ worstErr b p = t)

def ConstantVals (c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (b : Label → Bool) (p : Policy),
    (∀ m, p.r m = c) ∧ Safe b p ∧ worstErr b p = t)

def JointRates (t : ℝ) : Set ℝ :=
  setOf (fun c => ∃ (b : Label → Bool) (p : Policy),
    Safe b p ∧ worstErr b p ≤ t ∧ spend p = c)

def RestrictedRates (tol t : ℝ) : Set ℝ :=
  setOf (fun c => ∃ (b : Label → Bool) (p : Policy),
    Eligible tol b ∧ Safe b p ∧ worstErr b p ≤ t ∧ spend p = c)

theorem full_member {b : Label → Bool} (hD : cycleCount b = 0) :
    (1 / 8 : ℝ) ∈ FullVals b := by
  have he : ∀ y, classErr b
      (wit b (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)) y = 1 / 8 :=
    fun y => (P_const hD 1 zero_le_one le_rfl y).trans (by norm_num)
  show ∃ p : Policy, (∀ m, p.r m = 1) ∧ Safe b p ∧ worstErr b p = 1 / 8
  exact ⟨wit b (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl),
    fun _ => rfl, safe_const he (by norm_num), worst_const he⟩

/-- F* = 1/8. -/
theorem full_optimum : IsLeast FullAll (1 / 8) := by
  constructor
  · show ∃ b : Label → Bool, (1 / 8 : ℝ) ∈ FullVals b
    exact ⟨parityP, full_member parity_cycle⟩
  · intro t ht
    rcases ht with ⟨b, p, hr, hsafe, hw⟩
    have h := const_bound b p 1 hr
    have hc := count_lower b
    have hm := mean_le_worst b p
    linarith

/-- At every tolerance in [0, 1/40) the eligible partitions are exactly those with
    C = 4, D = 0. -/
theorem eligible_small {tol : ℝ} (htol0 : 0 ≤ tol) (htol1 : tol < 1 / 40)
    (b : Label → Bool) :
    Eligible tol b ↔ crossCount b = 4 ∧ cycleCount b = 0 := by
  constructor
  · intro he
    rcases he with ⟨best, hF, t, ht, hle⟩
    rcases ht with ⟨p, hr, hsafe, hw⟩
    have hb : best = 1 / 8 := hF.unique full_optimum
    rcases full_gap b p hr with hc | hc
    · exact hc
    · exact False.elim (by linarith)
  · intro h
    unfold Eligible
    exact ⟨1 / 8, full_optimum, 1 / 8, full_member h.2, by linarith⟩

/-- At tolerance 1/100 the eligible partitions are exactly those with C = 4, D = 0. -/
theorem eligible_iff (b : Label → Bool) :
    Eligible (1 / 100) b ↔ crossCount b = 4 ∧ cycleCount b = 0 :=
  eligible_small (by norm_num) (by norm_num) b

/-- A(1/2) = 3/20. -/
theorem joint_half : IsLeast (JointVals (1 / 2)) (3 / 20) := by
  constructor
  · show ∃ (b : Label → Bool) (p : Policy),
      Safe b p ∧ spend p ≤ 1 / 2 ∧ worstErr b p = 3 / 20
    exact ⟨sideQ, wit sideQ rateQ rateQ_nonneg rateQ_le_one,
      safe_const Q_err (by norm_num), le_of_eq Q_spend, worst_const Q_err⟩
  · intro t ht
    rcases ht with ⟨b, p, hsafe, hc, hw⟩
    linarith [global_bound b p, mean_le_worst b p]

/-- The parity partition attains error 1/5 while spending exactly 1/2. -/
theorem parity_half : ∃ p : Policy,
    Safe parityP p ∧ spend p = 1 / 2 ∧ worstErr parityP p = 1 / 5 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have he : ∀ y, classErr parityP (wit parityP (rateP parityP (1 / 2))
      (rateP_nonneg parityP (1 / 2) h0) (rateP_le_one parityP (1 / 2) h1)) y = 1 / 5 :=
    fun y => (P_rate parity_cycle (1 / 2) h0 h1 y).trans (by norm_num)
  have hs : spend (wit parityP (rateP parityP (1 / 2))
      (rateP_nonneg parityP (1 / 2) h0) (rateP_le_one parityP (1 / 2) h1)) = 1 / 2 := by
    rw [spend_rateP parityP (1 / 2) h0 h1, parity_cross]
    norm_num
  exact ⟨wit parityP (rateP parityP (1 / 2))
      (rateP_nonneg parityP (1 / 2) h0) (rateP_le_one parityP (1 / 2) h1),
    safe_const he (by norm_num), hs, worst_const he⟩

/-- AR at budget 1/2 equals 1/5 for every tolerance in [0, 1/40). -/
theorem restricted_half_small {tol : ℝ} (htol0 : 0 ≤ tol) (htol1 : tol < 1 / 40) :
    IsLeast (RestrictedVals tol (1 / 2)) (1 / 5) := by
  constructor
  · rcases parity_half with ⟨p, hsafe, hs, hw⟩
    show ∃ (b : Label → Bool) (p : Policy),
      Eligible tol b ∧ Safe b p ∧ spend p ≤ 1 / 2 ∧ worstErr b p = 1 / 5
    exact ⟨parityP, p, (eligible_small htol0 htol1 parityP).2 ⟨parity_cross, parity_cycle⟩,
      hsafe, le_of_eq hs, hw⟩
  · intro t ht
    rcases ht with ⟨b, p, hb, hsafe, hc, hw⟩
    have h4 := ((eligible_small htol0 htol1 b).1 hb).1
    have hC : (crossCount b : ℝ) = 4 := by simp [h4]
    have h := refined_bound b p
    rw [hC] at h
    linarith [mean_le_worst b p]

/-- AR at tolerance 1/100 and budget 1/2 equals 1/5. -/
theorem restricted_half : IsLeast (RestrictedVals (1 / 100) (1 / 2)) (1 / 5) :=
  restricted_half_small (by norm_num) (by norm_num)

/-- J(1/2) = 21/80. -/
theorem constant_half : IsLeast (ConstantVals (1 / 2)) (21 / 80) := by
  constructor
  · have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have he : ∀ y, classErr parityP
        (wit parityP (fun _ => 1 / 2) (fun _ => h0) (fun _ => h1)) y = 21 / 80 :=
      fun y => (P_const parity_cycle (1 / 2) h0 h1 y).trans (by norm_num)
    show ∃ (b : Label → Bool) (p : Policy),
      (∀ m, p.r m = 1 / 2) ∧ Safe b p ∧ worstErr b p = 21 / 80
    exact ⟨parityP, wit parityP (fun _ => 1 / 2) (fun _ => h0) (fun _ => h1),
      fun _ => rfl, safe_const he (by norm_num), worst_const he⟩
  · intro t ht
    rcases ht with ⟨b, p, hr, hsafe, hw⟩
    have h := const_bound b p (1 / 2) hr
    have hc := count_lower b
    linarith [mean_le_worst b p]

/-- Over all partitions the purchase rate at target 3/20 is 1/2. -/
theorem joint_rate : IsLeast (JointRates (3 / 20)) (1 / 2) := by
  constructor
  · show ∃ (b : Label → Bool) (p : Policy),
      Safe b p ∧ worstErr b p ≤ 3 / 20 ∧ spend p = 1 / 2
    exact ⟨sideQ, wit sideQ rateQ rateQ_nonneg rateQ_le_one,
      safe_const Q_err (by norm_num), le_of_eq (worst_const Q_err), Q_spend⟩
  · intro c hc
    rcases hc with ⟨b, p, hsafe, ht, hs⟩
    linarith [global_bound b p, mean_le_worst b p]

/-- Over partitions eligible at 1/100 the purchase rate at target 3/20 is 2/3. -/
theorem restricted_rate : IsLeast (RestrictedRates (1 / 100) (3 / 20)) (2 / 3) := by
  constructor
  · have h0 : (0 : ℝ) ≤ 5 / 6 := by norm_num
    have h1 : (5 / 6 : ℝ) ≤ 1 := by norm_num
    have he : ∀ y, classErr parityP (wit parityP (rateP parityP (5 / 6))
        (rateP_nonneg parityP (5 / 6) h0) (rateP_le_one parityP (5 / 6) h1)) y = 3 / 20 :=
      fun y => (P_rate parity_cycle (5 / 6) h0 h1 y).trans (by norm_num)
    have hs : spend (wit parityP (rateP parityP (5 / 6))
        (rateP_nonneg parityP (5 / 6) h0) (rateP_le_one parityP (5 / 6) h1)) = 2 / 3 := by
      rw [spend_rateP parityP (5 / 6) h0 h1, parity_cross]
      norm_num
    show ∃ (b : Label → Bool) (p : Policy),
      Eligible (1 / 100) b ∧ Safe b p ∧ worstErr b p ≤ 3 / 20 ∧ spend p = 2 / 3
    exact ⟨parityP, wit parityP (rateP parityP (5 / 6))
        (rateP_nonneg parityP (5 / 6) h0) (rateP_le_one parityP (5 / 6) h1),
      (eligible_iff parityP).2 ⟨parity_cross, parity_cycle⟩,
      safe_const he (by norm_num), le_of_eq (worst_const he), hs⟩
  · intro c hc
    rcases hc with ⟨b, p, hb, hsafe, ht, hs⟩
    have h4 := ((eligible_iff b).1 hb).1
    have hC : (crossCount b : ℝ) = 4 := by simp [h4]
    have h := refined_bound b p
    rw [hC] at h
    linarith [mean_le_worst b p]

/-- Under full review the partition Q has error 3/20 in every class. -/
theorem Q_full_err (y : Label) :
    classErr sideQ (wit sideQ (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)) y =
      3 / 20 := by
  rcases y with ⟨k, i⟩
  rcases nx_surj i with ⟨j, rfl⟩
  cases k
  · rw [err_L]
    norm_num [gp, unc, ind, sideQ, u, v]
  · rw [err_R]
    norm_num [gp, unc, ind, sideQ, u, v]

/-- Q is eligible at every tolerance of at least 1/40, including equality. -/
theorem eligible_side {tol : ℝ} (htol : 1 / 40 ≤ tol) : Eligible tol sideQ := by
  have hm : (3 / 20 : ℝ) ∈ FullVals sideQ := by
    show ∃ p : Policy, (∀ m, p.r m = 1) ∧ Safe sideQ p ∧ worstErr sideQ p = 3 / 20
    exact ⟨wit sideQ (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl),
      fun _ => rfl, safe_const Q_full_err (by norm_num), worst_const Q_full_err⟩
  unfold Eligible
  exact ⟨1 / 8, full_optimum, 3 / 20, hm, by linarith⟩

/-- AR at budget 1/2 equals the joint optimum 3/20 for every tolerance of at least 1/40. -/
theorem restricted_half_large {tol : ℝ} (htol : 1 / 40 ≤ tol) :
    IsLeast (RestrictedVals tol (1 / 2)) (3 / 20) := by
  constructor
  · show ∃ (b : Label → Bool) (p : Policy),
      Eligible tol b ∧ Safe b p ∧ spend p ≤ 1 / 2 ∧ worstErr b p = 3 / 20
    exact ⟨sideQ, wit sideQ rateQ rateQ_nonneg rateQ_le_one, eligible_side htol,
      safe_const Q_err (by norm_num), le_of_eq Q_spend, worst_const Q_err⟩
  · intro t ht
    rcases ht with ⟨b, p, hb, hsafe, hc, hw⟩
    linarith [global_bound b p, mean_le_worst b p]

/-- Both values of the partition bit occur. -/
def BothBits (b : Label → Bool) : Prop := ∃ y z : Label, b y = false ∧ b z = true

theorem side_bits : BothBits sideQ := by
  unfold BothBits
  exact ⟨(false, false, false), (true, false, false), rfl, rfl⟩

theorem parity_bits : BothBits parityP := by
  unfold BothBits
  exact ⟨(false, false, false), (false, false, true), rfl, rfl⟩

/-- The joint half-budget optimum is unchanged when both bits must occur and the
    expenditure must equal 1/2. -/
theorem joint_half_exact :
    IsLeast (setOf (fun t : ℝ => ∃ (b : Label → Bool) (p : Policy),
      BothBits b ∧ Safe b p ∧ spend p = 1 / 2 ∧ worstErr b p = t)) (3 / 20) := by
  constructor
  · show ∃ (b : Label → Bool) (p : Policy),
      BothBits b ∧ Safe b p ∧ spend p = 1 / 2 ∧ worstErr b p = 3 / 20
    exact ⟨sideQ, wit sideQ rateQ rateQ_nonneg rateQ_le_one, side_bits,
      safe_const Q_err (by norm_num), Q_spend, worst_const Q_err⟩
  · intro t ht
    rcases ht with ⟨b, p, hbits, hsafe, hs, hw⟩
    linarith [global_bound b p, mean_le_worst b p]

/-- The restricted half-budget optimum is unchanged under the same two requirements,
    for every tolerance in [0, 1/40). -/
theorem restricted_half_exact {tol : ℝ} (htol0 : 0 ≤ tol) (htol1 : tol < 1 / 40) :
    IsLeast (setOf (fun t : ℝ => ∃ (b : Label → Bool) (p : Policy),
      Eligible tol b ∧ BothBits b ∧ Safe b p ∧ spend p = 1 / 2 ∧ worstErr b p = t))
      (1 / 5) := by
  constructor
  · rcases parity_half with ⟨p, hsafe, hs, hw⟩
    show ∃ (b : Label → Bool) (p : Policy),
      Eligible tol b ∧ BothBits b ∧ Safe b p ∧ spend p = 1 / 2 ∧ worstErr b p = 1 / 5
    exact ⟨parityP, p, (eligible_small htol0 htol1 parityP).2 ⟨parity_cross, parity_cycle⟩,
      parity_bits, hsafe, hs, hw⟩
  · intro t ht
    rcases ht with ⟨b, p, hb, hbits, hsafe, hs, hw⟩
    have hm : t ∈ RestrictedVals tol (1 / 2) := by
      show ∃ (b : Label → Bool) (p : Policy),
        Eligible tol b ∧ Safe b p ∧ spend p ≤ 1 / 2 ∧ worstErr b p = t
      exact ⟨b, p, hb, hsafe, le_of_eq hs, hw⟩
    exact (restricted_half_small htol0 htol1).2 hm

/-- Both advantages in the first question exceed 1/100 on this instance. -/
theorem first_instance_gains : ∃ a ar j : ℝ,
    IsLeast (JointVals (1 / 2)) a ∧ IsLeast (RestrictedVals (1 / 100) (1 / 2)) ar ∧
    IsLeast (ConstantVals (1 / 2)) j ∧ ar - a = 1 / 20 ∧ j - a = 9 / 80 ∧
    1 / 100 ≤ ar - a ∧ 1 / 100 ≤ j - a :=
  ⟨3 / 20, 1 / 5, 21 / 80, joint_half, restricted_half, constant_half,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The attained half-budget optimum over eligible partitions as a function of the
    tolerance: 1/5 below 1/40 and 3/20 from 1/40 onwards. -/
theorem restricted_half_profile {tol : ℝ} (htol0 : 0 ≤ tol) :
    IsLeast (RestrictedVals tol (1 / 2)) (if tol < 1 / 40 then 1 / 5 else 3 / 20) := by
  rcases Classical.em (tol < 1 / 40) with h | h
  · rw [if_pos h]
    exact restricted_half_small htol0 h
  · rw [if_neg h]
    exact restricted_half_large (not_lt.1 h)

/- Ten-class instance. Sum.inl carries the eight original labels, Sum.inr false is U
   and Sum.inr true is V. The observation none is the pair of U and V. Decoders are
   unrestricted kernels on all ten labels. -/

abbrev Label2 := Sum Label Bool
abbrev Obs2 := Option Obs

theorem sum_label2 (f : Label2 → ℝ) :
    ∑ y : Label2, f y =
      ∑ y : Label, f (Sum.inl y) + (f (Sum.inr false) + f (Sum.inr true)) := by
  have h : ∑ z : Bool, f (Sum.inr z) = f (Sum.inr true) + f (Sum.inr false) := by
    simp only [Fintype.sum_bool]
  have h2 : ∑ y : Label2, f y =
      ∑ y : Label, f (Sum.inl y) + ∑ z : Bool, f (Sum.inr z) := by
    first
      | exact Fintype.sum_sum_type f
      | simp
  rw [h2, h]
  linarith

theorem sum_obs2 (f : Obs2 → ℝ) :
    ∑ m : Obs2, f m = f none + ∑ m : Obs, f (some m) := by
  first
    | exact Fintype.sum_option f
    | simp

theorem univ2_ne : (Finset.univ : Finset Label2).Nonempty :=
  ⟨Sum.inr false, Finset.mem_univ _⟩

/-- Population prior: 9/20 spread uniformly over the original labels, and 11/20 split
    between U and V in proportions 26/27 and 1/27. -/
noncomputable def prior2 : Label2 → ℝ
  | Sum.inl _ => 9 / 20 * (1 / 8)
  | Sum.inr false => 11 / 20 * (26 / 27)
  | Sum.inr true => 11 / 20 * (1 / 27)

/-- Observation law. The original labels keep K, and U, V always produce none. -/
noncomputable def K2 : Label2 → Obs2 → ℝ
  | Sum.inl y, some m => K y m
  | Sum.inl _, none => 0
  | Sum.inr _, some _ => 0
  | Sum.inr _, none => 1

theorem prior2_inl (y : Label) : prior2 (Sum.inl y) = 9 / 160 := by
  norm_num [prior2]

theorem prior2_U : prior2 (Sum.inr false) = 143 / 270 := by
  norm_num [prior2]

theorem prior2_V : prior2 (Sum.inr true) = 11 / 540 := by
  norm_num [prior2]

theorem prior2_sum : ∑ y : Label2, prior2 y = 1 := by
  rw [sum_label2, prior2_U, prior2_V]
  simp only [prior2_inl, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num

theorem row_sum2 (y : Label2) : ∑ m : Obs2, K2 y m = 1 := by
  rw [sum_obs2]
  rcases y with y | z
  · show (0 : ℝ) + ∑ m : Obs, K y m = 1
    rw [row_sum, zero_add]
  · show (1 : ℝ) + ∑ _m : Obs, (0 : ℝ) = 1
    rw [Finset.sum_const_zero, add_zero]

/-- Randomized policies for the ten-class problem using only their stated inputs. -/
structure Policy2 where
  r : Obs2 → ℝ
  free : Obs2 → Label2 → ℝ
  paid : Obs2 → Bool → Label2 → ℝ
  r0 : ∀ m, 0 ≤ r m
  r1 : ∀ m, r m ≤ 1
  free0 : ∀ m y, 0 ≤ free m y
  freeS : ∀ m, ∑ y : Label2, free m y = 1
  paid0 : ∀ m z y, 0 ≤ paid m z y
  paidS : ∀ m z, ∑ y : Label2, paid m z y = 1

noncomputable def miss2 (b : Label2 → Bool) (p : Policy2) (y : Label2) (m : Obs2) : ℝ :=
  (1 - p.r m) * (1 - p.free m y) + p.r m * (1 - p.paid m (b y) y)

noncomputable def classErr2 (b : Label2 → Bool) (p : Policy2) (y : Label2) : ℝ :=
  ∑ m : Obs2, K2 y m * miss2 b p y m

noncomputable def meanErr2 (b : Label2 → Bool) (p : Policy2) : ℝ :=
  ∑ y : Label2, prior2 y * classErr2 b p y

noncomputable def worstErr2 (b : Label2 → Bool) (p : Policy2) : ℝ :=
  (Finset.univ : Finset Label2).sup' univ2_ne (classErr2 b p)

noncomputable def spend2 (p : Policy2) : ℝ :=
  ∑ m : Obs2, (∑ y : Label2, prior2 y * K2 y m) * p.r m

noncomputable def freeBayes2 : ℝ :=
  1 - ∑ m : Obs2, (Finset.univ : Finset Label2).sup' univ2_ne
    (fun y => prior2 y * K2 y m)

def Safe2 (b : Label2 → Bool) (p : Policy2) : Prop := meanErr2 b p ≤ freeBayes2

theorem class2_inl (b : Label2 → Bool) (p : Policy2) (y : Label) :
    classErr2 b p (Sum.inl y) =
      ∑ m : Obs, K y m * miss2 b p (Sum.inl y) (some m) := by
  unfold classErr2
  rw [sum_obs2]
  show (0 : ℝ) * miss2 b p (Sum.inl y) none +
    ∑ m : Obs, K y m * miss2 b p (Sum.inl y) (some m) =
      ∑ m : Obs, K y m * miss2 b p (Sum.inl y) (some m)
  rw [zero_mul, zero_add]

theorem class2_inr (b : Label2 → Bool) (p : Policy2) (z : Bool) :
    classErr2 b p (Sum.inr z) = miss2 b p (Sum.inr z) none := by
  unfold classErr2
  rw [sum_obs2]
  have e : ∑ m : Obs, K2 (Sum.inr z) (some m) * miss2 b p (Sum.inr z) (some m) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    show (0 : ℝ) * miss2 b p (Sum.inr z) (some m) = 0
    exact zero_mul _
  rw [e]
  show (1 : ℝ) * miss2 b p (Sum.inr z) none + 0 = miss2 b p (Sum.inr z) none
  rw [one_mul, add_zero]

theorem class_le_worst2 (b : Label2 → Bool) (p : Policy2) (y : Label2) :
    classErr2 b p y ≤ worstErr2 b p :=
  Finset.le_sup' (classErr2 b p) (Finset.mem_univ y)

theorem worst2_eq {b : Label2 → Bool} {p : Policy2} {t : ℝ} (y0 : Label2)
    (h : ∀ y, classErr2 b p y ≤ t) (h0 : classErr2 b p y0 = t) : worstErr2 b p = t := by
  apply le_antisymm
  · unfold worstErr2
    apply Finset.sup'_le
    intro y _
    exact h y
  · exact h0.symm.le.trans (class_le_worst2 b p y0)

theorem class2_all {b : Label2 → Bool} {p : Policy2} {t : ℝ}
    (h1 : ∀ y : Label, classErr2 b p (Sum.inl y) ≤ t)
    (hU : classErr2 b p (Sum.inr false) ≤ t) (hV : classErr2 b p (Sum.inr true) ≤ t)
    (y : Label2) : classErr2 b p y ≤ t := by
  rcases y with y | z
  · exact h1 y
  · cases z
    · exact hU
    · exact hV

/- Reduction to the eight-class bounds: probability placed on U or V is moved to one
   original label, which can only lower the original class errors. -/

noncomputable def squash (f : Label2 → ℝ) (y : Label) : ℝ :=
  f (Sum.inl y) + (f (Sum.inr false) + f (Sum.inr true)) * point (false, false, false) y

theorem squash_ge (f : Label2 → ℝ) (h0 : ∀ y, 0 ≤ f y) (y : Label) :
    f (Sum.inl y) ≤ squash f y := by
  have h := mul_nonneg (add_nonneg (h0 (Sum.inr false)) (h0 (Sum.inr true)))
    (point_nonneg (false, false, false) y)
  unfold squash
  linarith

theorem squash_nonneg (f : Label2 → ℝ) (h0 : ∀ y, 0 ≤ f y) (y : Label) :
    0 ≤ squash f y :=
  (h0 (Sum.inl y)).trans (squash_ge f h0 y)

theorem squash_sum (f : Label2 → ℝ) : ∑ y : Label, squash f y = ∑ y : Label2, f y := by
  have h : ∑ y : Label, squash f y = ∑ y : Label, f (Sum.inl y) +
      (f (Sum.inr false) + f (Sum.inr true)) *
        ∑ y : Label, point (false, false, false) y := by
    unfold squash
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [h, point_sum, mul_one, sum_label2]

def oldB (b : Label2 → Bool) : Label → Bool := fun y => b (Sum.inl y)

noncomputable def oldPol (p : Policy2) : Policy :=
  Policy.mk (fun m => p.r (some m)) (fun m => squash (p.free (some m)))
    (fun m z => squash (p.paid (some m) z))
    (fun m => p.r0 (some m)) (fun m => p.r1 (some m))
    (fun m y => squash_nonneg (p.free (some m)) (p.free0 (some m)) y)
    (fun m => (squash_sum (p.free (some m))).trans (p.freeS (some m)))
    (fun m z y => squash_nonneg (p.paid (some m) z) (p.paid0 (some m) z) y)
    (fun m z => (squash_sum (p.paid (some m) z)).trans (p.paidS (some m) z))

theorem old_miss (b : Label2 → Bool) (p : Policy2) (y : Label) (m : Obs) :
    miss (oldB b) (oldPol p) y m ≤ miss2 b p (Sum.inl y) (some m) := by
  show (1 - p.r (some m)) * (1 - squash (p.free (some m)) y) +
      p.r (some m) * (1 - squash (p.paid (some m) (b (Sum.inl y))) y) ≤
    (1 - p.r (some m)) * (1 - p.free (some m) (Sum.inl y)) +
      p.r (some m) * (1 - p.paid (some m) (b (Sum.inl y)) (Sum.inl y))
  have h1 := squash_ge (p.free (some m)) (p.free0 (some m)) y
  have h2 := squash_ge (p.paid (some m) (b (Sum.inl y)))
    (p.paid0 (some m) (b (Sum.inl y))) y
  have h1' : 1 - squash (p.free (some m)) y ≤ 1 - p.free (some m) (Sum.inl y) := by
    linarith
  have h2' : 1 - squash (p.paid (some m) (b (Sum.inl y))) y ≤
      1 - p.paid (some m) (b (Sum.inl y)) (Sum.inl y) := by
    linarith
  exact add_le_add (mul_le_mul_of_nonneg_left h1' (sub_nonneg.2 (p.r1 (some m))))
    (mul_le_mul_of_nonneg_left h2' (p.r0 (some m)))

theorem old_class (b : Label2 → Bool) (p : Policy2) (y : Label) :
    classErr (oldB b) (oldPol p) y ≤ classErr2 b p (Sum.inl y) := by
  rw [class2_inl]
  unfold classErr
  apply Finset.sum_le_sum
  intro m _
  exact mul_le_mul_of_nonneg_left (old_miss b p y m) (K_nonneg y m)

theorem old_worst_le (b : Label2 → Bool) (p : Policy2) :
    worstErr (oldB b) (oldPol p) ≤ worstErr2 b p := by
  unfold worstErr
  apply Finset.sup'_le
  intro y _
  exact (old_class b p y).trans (class_le_worst2 b p (Sum.inl y))

theorem old_mean_le (b : Label2 → Bool) (p : Policy2) :
    meanErr (oldB b) (oldPol p) ≤ worstErr2 b p :=
  (mean_le_worst (oldB b) (oldPol p)).trans (old_worst_le b p)

theorem new_two (f : Label2 → ℝ) (h0 : ∀ y, 0 ≤ f y) (h1 : ∑ y : Label2, f y = 1) :
    f (Sum.inr false) + f (Sum.inr true) ≤ 1 := by
  rw [sum_label2] at h1
  have hn : 0 ≤ ∑ y : Label, f (Sum.inl y) :=
    Finset.sum_nonneg (fun y _ => h0 (Sum.inl y))
  linarith

/-- The errors of U and V sum to at least the unreviewed probability of their pair. -/
theorem new_pair (b : Label2 → Bool) (p : Policy2) :
    1 - p.r none ≤ classErr2 b p (Sum.inr false) + classErr2 b p (Sum.inr true) := by
  have hf := new_two (p.free none) (p.free0 none) (p.freeS none)
  have hu : p.paid none (b (Sum.inr false)) (Sum.inr false) ≤ 1 := by
    have h := new_two (p.paid none (b (Sum.inr false))) (p.paid0 none (b (Sum.inr false)))
      (p.paidS none (b (Sum.inr false)))
    have h' := p.paid0 none (b (Sum.inr false)) (Sum.inr true)
    linarith
  have hv : p.paid none (b (Sum.inr true)) (Sum.inr true) ≤ 1 := by
    have h := new_two (p.paid none (b (Sum.inr true))) (p.paid0 none (b (Sum.inr true)))
      (p.paidS none (b (Sum.inr true)))
    have h' := p.paid0 none (b (Sum.inr true)) (Sum.inr false)
    linarith
  have a1 := mul_nonneg (sub_nonneg.2 (p.r1 none)) (sub_nonneg.2 hf)
  have a2 := mul_nonneg (p.r0 none) (sub_nonneg.2 hu)
  have a3 := mul_nonneg (p.r0 none) (sub_nonneg.2 hv)
  rw [class2_inr, class2_inr]
  unfold miss2
  linarith [a1, a2, a3]

theorem new_pair_uncut (b : Label2 → Bool) (p : Policy2)
    (h : b (Sum.inr false) = b (Sum.inr true)) :
    1 ≤ classErr2 b p (Sum.inr false) + classErr2 b p (Sum.inr true) := by
  have hf := new_two (p.free none) (p.free0 none) (p.freeS none)
  have hp := new_two (p.paid none (b (Sum.inr false))) (p.paid0 none (b (Sum.inr false)))
    (p.paidS none (b (Sum.inr false)))
  have a1 := mul_nonneg (sub_nonneg.2 (p.r1 none)) (sub_nonneg.2 hf)
  have a2 := mul_nonneg (p.r0 none) (sub_nonneg.2 hp)
  rw [class2_inr, class2_inr]
  unfold miss2
  rw [← h]
  linarith [a1, a2]

theorem mean2_ge (b : Label2 → Bool) (p : Policy2) :
    9 / 20 * meanErr (oldB b) (oldPol p) + 143 / 270 * classErr2 b p (Sum.inr false) +
      11 / 540 * classErr2 b p (Sum.inr true) ≤ meanErr2 b p := by
  have h : 9 / 20 * meanErr (oldB b) (oldPol p) ≤
      ∑ y : Label, prior2 (Sum.inl y) * classErr2 b p (Sum.inl y) := by
    unfold meanErr
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    have hy := old_class b p y
    rw [prior2_inl]
    linarith
  unfold meanErr2
  rw [sum_label2, prior2_U, prior2_V]
  linarith

theorem mean2_const {b : Label2 → Bool} {p : Policy2} {t : ℝ}
    (h : ∀ y : Label, classErr2 b p (Sum.inl y) = t) :
    meanErr2 b p = 9 / 20 * t + 143 / 270 * classErr2 b p (Sum.inr false) +
      11 / 540 * classErr2 b p (Sum.inr true) := by
  unfold meanErr2
  rw [sum_label2, prior2_U, prior2_V]
  simp only [h, prior2_inl, Fintype.sum_prod_type, Fintype.sum_bool]
  linarith

theorem mass2_some (m : Obs) :
    ∑ y : Label2, prior2 y * K2 y (some m) = 9 / 320 := by
  rw [sum_label2]
  have e : ∑ y : Label, prior2 (Sum.inl y) * K2 (Sum.inl y) (some m) =
      9 / 20 * ∑ y : Label, (1 / 8 : ℝ) * K y m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    show prior2 (Sum.inl y) * K y m = 9 / 20 * (1 / 8 * K y m)
    rw [prior2_inl]
    linarith
  rw [e, obs_mass]
  show (9 / 20 : ℝ) * (1 / 16) +
    (prior2 (Sum.inr false) * 0 + prior2 (Sum.inr true) * 0) = 9 / 320
  norm_num

theorem mass2_none : ∑ y : Label2, prior2 y * K2 y none = 11 / 20 := by
  rw [sum_label2]
  have e : ∑ y : Label, prior2 (Sum.inl y) * K2 (Sum.inl y) none = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    show prior2 (Sum.inl y) * (0 : ℝ) = 0
    exact mul_zero _
  rw [e, prior2_U, prior2_V]
  show (0 : ℝ) + (143 / 270 * 1 + 11 / 540 * 1) = 11 / 20
  norm_num

theorem spend2_eq (p : Policy2) :
    spend2 p = 9 / 20 * spend (oldPol p) + 11 / 20 * p.r none := by
  have e : ∑ m : Obs, (∑ y : Label2, prior2 y * K2 y (some m)) * p.r (some m) =
      9 / 320 * ∑ m : Obs, p.r (some m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [mass2_some]
  have h8 : spend (oldPol p) = 1 / 16 * ∑ m : Obs, p.r (some m) := spend_eq (oldPol p)
  unfold spend2
  rw [sum_obs2, mass2_none, e, h8]
  linarith

theorem K_le (y : Label) (m : Obs) : K y m ≤ pU m := by
  have h1 : (1 / 8 : ℝ) * K y m ≤ (Finset.univ : Finset Label).sup' Finset.univ_nonempty
      (fun y => (1 / 8 : ℝ) * K y m) :=
    Finset.le_sup' (fun y => (1 / 8 : ℝ) * K y m) (Finset.mem_univ y)
  rw [max_mass] at h1
  linarith

theorem max_mass2_some (m : Obs) :
    (Finset.univ : Finset Label2).sup' univ2_ne (fun y => prior2 y * K2 y (some m)) =
      9 / 160 * pU m := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro y _
    have hp := pV_bounds m
    rcases y with y | z
    · show prior2 (Sum.inl y) * K y m ≤ 9 / 160 * pU m
      rw [prior2_inl]
      linarith [K_le y m]
    · show prior2 (Sum.inr z) * (0 : ℝ) ≤ 9 / 160 * pU m
      rw [mul_zero]
      linarith [hp.1, hp.2]
  · have e : (9 / 160 : ℝ) * pU m =
        prior2 (Sum.inl (u m)) * K2 (Sum.inl (u m)) (some m) := by
      rw [prior2_inl]
      show (9 / 160 : ℝ) * pU m = 9 / 160 * K (u m) m
      rw [K_u]
    exact (le_of_eq e).trans (Finset.le_sup' (fun y => prior2 y * K2 y (some m))
      (Finset.mem_univ (Sum.inl (u m) : Label2)))

theorem max_mass2_none :
    (Finset.univ : Finset Label2).sup' univ2_ne (fun y => prior2 y * K2 y none) =
      143 / 270 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro y _
    rcases y with y | z
    · show prior2 (Sum.inl y) * (0 : ℝ) ≤ 143 / 270
      rw [mul_zero]
      norm_num
    · show prior2 (Sum.inr z) * (1 : ℝ) ≤ 143 / 270
      rw [mul_one]
      cases z
      · exact le_of_eq prior2_U
      · have h := prior2_V
        linarith
  · have e : (143 / 270 : ℝ) = prior2 (Sum.inr false) * K2 (Sum.inr false) none := by
      rw [prior2_U]
      show (143 / 270 : ℝ) = 143 / 270 * 1
      rw [mul_one]
    exact (le_of_eq e).trans (Finset.le_sup' (fun y => prior2 y * K2 y none)
      (Finset.mem_univ (Sum.inr false : Label2)))

/-- G = 541/2700 in the ten-class problem. -/
theorem freeBayes2_eq : freeBayes2 = 541 / 2700 := by
  unfold freeBayes2
  rw [sum_obs2, max_mass2_none]
  have h : ∑ m : Obs, (Finset.univ : Finset Label2).sup' univ2_ne
      (fun y => prior2 y * K2 y (some m)) = ∑ m : Obs, (9 / 160 : ℝ) * pU m :=
    Finset.sum_congr rfl (fun m _ => max_mass2_some m)
  rw [h]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pU]
  norm_num

/- Lower bounds valid for every ten-class partition and policy. -/

theorem joint2_lower (b : Label2 → Bool) (p : Policy2) (hsafe : Safe2 b p)
    (hs : spend2 p ≤ 1 / 2) : 21 / 100 ≤ worstErr2 b p := by
  have f0 : meanErr2 b p ≤ freeBayes2 := hsafe
  rw [freeBayes2_eq] at f0
  have f1 := mean2_ge b p
  have f2 := spend2_eq p
  have f3 := old_mean_le b p
  have f4 := new_pair b p
  have f5 := class_le_worst2 b p (Sum.inr true)
  have f6 := global_bound (oldB b) (oldPol p)
  linarith

/-- Every policy attaining the safeguarded joint optimum has E = G. -/
theorem joint2_binding (b : Label2 → Bool) (p : Policy2) (hsafe : Safe2 b p)
    (hs : spend2 p ≤ 1 / 2) (hw : worstErr2 b p = 21 / 100) :
    meanErr2 b p = freeBayes2 := by
  apply le_antisymm
  · exact hsafe
  · rw [freeBayes2_eq]
    have f1 := mean2_ge b p
    have f2 := spend2_eq p
    have f3 := old_mean_le b p
    have f4 := new_pair b p
    have f5 := class_le_worst2 b p (Sum.inr true)
    have f6 := global_bound (oldB b) (oldPol p)
    linarith

/-- Lower bound without the safeguard. -/
theorem relaxed2_lower (b : Label2 → Bool) (p : Policy2) (hs : spend2 p ≤ 1 / 2) :
    41 / 200 ≤ worstErr2 b p := by
  have f2 := spend2_eq p
  have f3 := old_mean_le b p
  have f4 := new_pair b p
  have f5 := class_le_worst2 b p (Sum.inr true)
  have f5' := class_le_worst2 b p (Sum.inr false)
  have f6 := global_bound (oldB b) (oldPol p)
  linarith

theorem restricted2_lower (b : Label2 → Bool) (p : Policy2)
    (h4 : crossCount (oldB b) = 4) (hsafe : Safe2 b p) (hs : spend2 p ≤ 1 / 2) :
    477 / 2030 ≤ worstErr2 b p := by
  have f0 : meanErr2 b p ≤ freeBayes2 := hsafe
  rw [freeBayes2_eq] at f0
  have hC : (crossCount (oldB b) : ℝ) = 4 := by simp [h4]
  have f1 := mean2_ge b p
  have f2 := spend2_eq p
  have f3 := old_mean_le b p
  have f4 := new_pair b p
  have f5 := class_le_worst2 b p (Sum.inr true)
  have f6 := refined_bound (oldB b) (oldPol p)
  rw [hC] at f6
  linarith

theorem constant2_lower (b : Label2 → Bool) (p : Policy2) (hr : ∀ m, p.r m = 1 / 2)
    (hsafe : Safe2 b p) : 7887 / 22000 ≤ worstErr2 b p := by
  have f0 : meanErr2 b p ≤ freeBayes2 := hsafe
  rw [freeBayes2_eq] at f0
  have f1 := mean2_ge b p
  have f4 := new_pair b p
  rw [hr none] at f4
  have f5 := class_le_worst2 b p (Sum.inr true)
  have f6 := const_bound (oldB b) (oldPol p) (1 / 2) (fun m => hr (some m))
  have f7 := count_lower (oldB b)
  linarith

/- Explicit ten-class policies extending the eight-class witnesses. -/

noncomputable def lift0 (f : Label → ℝ) : Label2 → ℝ
  | Sum.inl y => f y
  | Sum.inr _ => 0

noncomputable def pair0 (g : ℝ) : Label2 → ℝ
  | Sum.inl _ => 0
  | Sum.inr false => g
  | Sum.inr true => 1 - g

theorem lift0_nonneg (f : Label → ℝ) (h : ∀ y, 0 ≤ f y) (y : Label2) :
    0 ≤ lift0 f y := by
  rcases y with y | z
  · exact h y
  · exact le_refl (0 : ℝ)

theorem lift0_sum (f : Label → ℝ) : ∑ y : Label2, lift0 f y = ∑ y : Label, f y := by
  rw [sum_label2]
  show ∑ y : Label, f y + ((0 : ℝ) + 0) = ∑ y : Label, f y
  linarith

theorem pair0_nonneg (g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 1) (y : Label2) :
    0 ≤ pair0 g y := by
  rcases y with y | z
  · exact le_refl (0 : ℝ)
  · cases z
    · exact h0
    · exact sub_nonneg.2 h1

theorem pair0_sum (g : ℝ) : ∑ y : Label2, pair0 g y = 1 := by
  rw [sum_label2]
  show ∑ _y : Label, (0 : ℝ) + (g + (1 - g)) = 1
  rw [Finset.sum_const_zero]
  linarith

noncomputable def hit (x z : Bool) : ℝ := if x = z then 1 else 0

theorem hit_bounds (x z : Bool) : 0 ≤ hit x z ∧ hit x z ≤ 1 := by
  cases x <;> cases z <;> norm_num [hit]

theorem hit_self (x : Bool) : hit x x = 1 := by
  unfold hit
  exact if_pos rfl

theorem hit_ne {x z : Bool} (h : ¬ x = z) : hit x z = 0 := by
  unfold hit
  exact if_neg h

noncomputable def rate2 (r : Obs → ℝ) (q : ℝ) : Obs2 → ℝ
  | none => q
  | some m => r m

noncomputable def free2 (g : ℝ) : Obs2 → Label2 → ℝ
  | none => pair0 g
  | some m => lift0 (guess m)

noncomputable def paid2 (b : Label2 → Bool) : Obs2 → Bool → Label2 → ℝ
  | none, z => pair0 (hit (b (Sum.inr false)) z)
  | some m, z => lift0 (paidW (oldB b) m z)

theorem rate2_nonneg {r : Obs → ℝ} {q : ℝ} (h : ∀ m, 0 ≤ r m) (hq : 0 ≤ q) (m : Obs2) :
    0 ≤ rate2 r q m := by
  rcases m with _ | m
  · exact hq
  · exact h m

theorem rate2_le_one {r : Obs → ℝ} {q : ℝ} (h : ∀ m, r m ≤ 1) (hq : q ≤ 1) (m : Obs2) :
    rate2 r q m ≤ 1 := by
  rcases m with _ | m
  · exact hq
  · exact h m

theorem free2_nonneg {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) (m : Obs2) (y : Label2) :
    0 ≤ free2 g m y := by
  rcases m with _ | m
  · exact pair0_nonneg g h0 h1 y
  · exact lift0_nonneg (guess m) (guess_nonneg m) y

theorem free2_sum (g : ℝ) (m : Obs2) : ∑ y : Label2, free2 g m y = 1 := by
  rcases m with _ | m
  · exact pair0_sum g
  · exact (lift0_sum (guess m)).trans (guess_sum m)

theorem paid2_nonneg (b : Label2 → Bool) (m : Obs2) (z : Bool) (y : Label2) :
    0 ≤ paid2 b m z y := by
  rcases m with _ | m
  · exact pair0_nonneg (hit (b (Sum.inr false)) z) (hit_bounds (b (Sum.inr false)) z).1
      (hit_bounds (b (Sum.inr false)) z).2 y
  · exact lift0_nonneg (paidW (oldB b) m z) (paidW_nonneg (oldB b) m z) y

theorem paid2_sum (b : Label2 → Bool) (m : Obs2) (z : Bool) :
    ∑ y : Label2, paid2 b m z y = 1 := by
  rcases m with _ | m
  · exact pair0_sum (hit (b (Sum.inr false)) z)
  · exact (lift0_sum (paidW (oldB b) m z)).trans (paidW_sum (oldB b) m z)

noncomputable def wit2 (b : Label2 → Bool) (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m)
    (h1 : ∀ m, r m ≤ 1) (q g : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    Policy2 :=
  Policy2.mk (rate2 r q) (free2 g) (paid2 b) (rate2_nonneg h0 q0) (rate2_le_one h1 q1)
    (free2_nonneg g0 g1) (free2_sum g) (paid2_nonneg b) (paid2_sum b)

/-- Errors and expenditure of the extended witness when U and V are separated. -/
theorem wit2_spec (b : Label2 → Bool) (hb : ¬ b (Sum.inr false) = b (Sum.inr true))
    (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m ≤ 1) (q g : ℝ)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    ∃ p : Policy2, (∀ m : Obs, p.r (some m) = r m) ∧ p.r none = q ∧
      (∀ y : Label, classErr2 b p (Sum.inl y) =
        classErr (oldB b) (wit (oldB b) r h0 h1) y) ∧
      classErr2 b p (Sum.inr false) = (1 - q) * (1 - g) ∧
      classErr2 b p (Sum.inr true) = (1 - q) * g ∧
      spend2 p = 9 / 20 * spend (wit (oldB b) r h0 h1) + 11 / 20 * q := by
  refine ⟨wit2 b r h0 h1 q g q0 q1 g0 g1, fun _ => rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [class2_inl]
    unfold classErr
    apply Finset.sum_congr rfl
    intro m _
    rfl
  · rw [class2_inr]
    show (1 - q) * (1 - g) +
      q * (1 - hit (b (Sum.inr false)) (b (Sum.inr false))) = (1 - q) * (1 - g)
    rw [hit_self]
    linarith
  · rw [class2_inr]
    show (1 - q) * (1 - (1 - g)) +
      q * (1 - (1 - hit (b (Sum.inr false)) (b (Sum.inr true)))) = (1 - q) * g
    rw [hit_ne hb]
    linarith
  · have e1 : spend (oldPol (wit2 b r h0 h1 q g q0 q1 g0 g1)) =
        1 / 16 * ∑ m : Obs, r m :=
      spend_eq (oldPol (wit2 b r h0 h1 q g q0 q1 g0 g1))
    have e2 : spend (wit (oldB b) r h0 h1) = 1 / 16 * ∑ m : Obs, r m :=
      spend_eq (wit (oldB b) r h0 h1)
    have e3 : (wit2 b r h0 h1 q g q0 q1 g0 g1).r none = q := rfl
    rw [spend2_eq, e1, e2, e3]

/-- Extend an eight-class partition by sending U to 0 and V to 1. -/
def extend2 (b : Label → Bool) : Label2 → Bool
  | Sum.inl y => b y
  | Sum.inr z => z

theorem extend2_split (b : Label → Bool) :
    ¬ extend2 b (Sum.inr false) = extend2 b (Sum.inr true) := by
  intro h
  have h' : false = true := h
  exact absurd h' (by decide)

theorem oldB_extend2 (b : Label → Bool) : oldB (extend2 b) = b :=
  funext (fun _ => rfl)

theorem parity2_cross : crossCount (oldB (extend2 parityP)) = 4 := by
  rw [oldB_extend2]
  exact parity_cross

theorem parity2_cycle : cycleCount (oldB (extend2 parityP)) = 0 := by
  rw [oldB_extend2]
  exact parity_cycle

/-- Review every cross pair with probability x and no cycle pair. -/
noncomputable def rateX (x : ℝ) : Obs → ℝ
  | (false, _) => x
  | (true, _) => 0

theorem rateX_nonneg (x : ℝ) (h : 0 ≤ x) : ∀ m, 0 ≤ rateX x m := by
  intro m
  rcases m with ⟨k, t⟩
  cases k
  · exact h
  · exact le_refl (0 : ℝ)

theorem rateX_le_one (x : ℝ) (h : x ≤ 1) : ∀ m, rateX x m ≤ 1 := by
  intro m
  rcases m with ⟨k, t⟩
  cases k
  · exact h
  · exact (zero_le_one : (0 : ℝ) ≤ 1)

theorem side_cross (t : Bool × Ix) : unc sideQ (false, t) = 0 := by
  rcases t with ⟨s, i⟩
  cases s <;> first | rfl | norm_num [unc, ind, sideQ, u, v]

theorem side_cycle (t : Bool × Ix) : unc sideQ (true, t) = 1 := by
  rcases t with ⟨s, i⟩
  cases s <;> first | rfl | norm_num [unc, ind, sideQ, u, v]

theorem X_err (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (y : Label) :
    classErr sideQ (wit sideQ (rateX x) (rateX_nonneg x h0) (rateX_le_one x h1)) y =
      2 / 5 - x / 4 := by
  have g1 : ∀ t : Bool × Ix, gp sideQ (rateX x) (false, t) = 1 - x := by
    intro t
    rw [gp, side_cross]
    show (1 : ℝ) - x * (1 - ((0 : ℕ) : ℝ)) = 1 - x
    norm_num
  have g2 : ∀ t : Bool × Ix, gp sideQ (rateX x) (true, t) = 1 := by
    intro t
    rw [gp, side_cycle]
    show (1 : ℝ) - 0 * (1 - ((1 : ℕ) : ℝ)) = 1
    norm_num
  rcases y with ⟨k, i⟩
  rcases nx_surj i with ⟨j, rfl⟩
  cases k
  · rw [err_L]
    simp only [g1, g2]
    linarith
  · rw [err_R]
    simp only [g1, g2]
    linarith

theorem X_spend (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    spend (wit sideQ (rateX x) (rateX_nonneg x h0) (rateX_le_one x h1)) = x / 2 := by
  rw [spend_eq]
  show (1 / 16 : ℝ) * ∑ m : Obs, rateX x m = x / 2
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, rateX]
  linarith

theorem side2_policy (x q g : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    ∃ p : Policy2,
      (∀ y : Label, classErr2 (extend2 sideQ) p (Sum.inl y) = 2 / 5 - x / 4) ∧
      classErr2 (extend2 sideQ) p (Sum.inr false) = (1 - q) * (1 - g) ∧
      classErr2 (extend2 sideQ) p (Sum.inr true) = (1 - q) * g ∧
      spend2 p = 9 / 20 * (x / 2) + 11 / 20 * q := by
  rcases wit2_spec (extend2 sideQ) (extend2_split sideQ) (rateX x) (rateX_nonneg x x0)
    (rateX_le_one x x1) q g q0 q1 g0 g1 with ⟨p, _, _, hc, hU, hV, hs⟩
  have hsp : spend (wit (oldB (extend2 sideQ)) (rateX x) (rateX_nonneg x x0)
      (rateX_le_one x x1)) = x / 2 := X_spend x x0 x1
  rw [hsp] at hs
  exact ⟨p, fun y => (hc y).trans (X_err x x0 x1 y), hU, hV, hs⟩

theorem parity2_policy (b : Label2 → Bool)
    (hb : ¬ b (Sum.inr false) = b (Sum.inr true))
    (hC : crossCount (oldB b) = 4) (hD : cycleCount (oldB b) = 0)
    (x q g : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    ∃ p : Policy2,
      (∀ y : Label, classErr2 b p (Sum.inl y) = 1 / 8 + 3 / 20 * (1 - x)) ∧
      classErr2 b p (Sum.inr false) = (1 - q) * (1 - g) ∧
      classErr2 b p (Sum.inr true) = (1 - q) * g ∧
      spend2 p = 9 / 20 * ((4 + 8 * x) / 16) + 11 / 20 * q := by
  rcases wit2_spec b hb (rateP (oldB b) x) (rateP_nonneg (oldB b) x x0)
    (rateP_le_one (oldB b) x x1) q g q0 q1 g0 g1 with ⟨p, _, _, hc, hU, hV, hs⟩
  have h4 : (crossCount (oldB b) : ℝ) = 4 := by simp [hC]
  have hsp : spend (wit (oldB b) (rateP (oldB b) x) (rateP_nonneg (oldB b) x x0)
      (rateP_le_one (oldB b) x x1)) = (4 + 8 * x) / 16 := by
    rw [spend_rateP (oldB b) x x0 x1, h4]
    linarith
  rw [hsp] at hs
  exact ⟨p, fun y => (hc y).trans (P_rate hD x x0 x1 y), hU, hV, hs⟩

theorem const2_policy (b : Label2 → Bool)
    (hb : ¬ b (Sum.inr false) = b (Sum.inr true)) (hD : cycleCount (oldB b) = 0)
    (c g : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    ∃ p : Policy2, (∀ m, p.r m = c) ∧
      (∀ y : Label, classErr2 b p (Sum.inl y) = (2 - c) / 8 + 3 / 20 * (1 - c)) ∧
      classErr2 b p (Sum.inr false) = (1 - c) * (1 - g) ∧
      classErr2 b p (Sum.inr true) = (1 - c) * g := by
  rcases wit2_spec b hb (fun _ => c) (fun _ => c0) (fun _ => c1) c g c0 c1 g0 g1 with
    ⟨p, hr, hn, hc, hU, hV, _⟩
  refine ⟨p, ?_, fun y => (hc y).trans (P_const hD c c0 c1 y), hU, hV⟩
  intro m
  rcases m with _ | m
  · exact hn
  · exact hr m

/-- The designated free decoder has errors 2/5 on the original labels, 0 on U and 1 on
    V, and its mean error is the free Bayes error. -/
theorem free_errors2 : ∃ p : Policy2, (∀ m, p.r m = 0) ∧
    (∀ y : Label, classErr2 (extend2 parityP) p (Sum.inl y) = 2 / 5) ∧
    classErr2 (extend2 parityP) p (Sum.inr false) = 0 ∧
    classErr2 (extend2 parityP) p (Sum.inr true) = 1 ∧
    meanErr2 (extend2 parityP) p = freeBayes2 := by
  rcases const2_policy (extend2 parityP) (extend2_split parityP) parity2_cycle 0 1
    le_rfl zero_le_one zero_le_one le_rfl with ⟨p, hr, hc, hU, hV⟩
  have hc' : ∀ y : Label, classErr2 (extend2 parityP) p (Sum.inl y) = 2 / 5 :=
    fun y => (hc y).trans (by norm_num)
  have hU' : classErr2 (extend2 parityP) p (Sum.inr false) = 0 := hU.trans (by norm_num)
  have hV' : classErr2 (extend2 parityP) p (Sum.inr true) = 1 := hV.trans (by norm_num)
  refine ⟨p, hr, hc', hU', hV', ?_⟩
  rw [mean2_const hc', hU', hV', freeBayes2_eq]
  norm_num

/- Ten-class optimization problems. -/

def FullVals2 (b : Label2 → Bool) : Set ℝ :=
  setOf (fun t => ∃ p : Policy2, (∀ m, p.r m = 1) ∧ Safe2 b p ∧ worstErr2 b p = t)

def FullAll2 : Set ℝ := setOf (fun t => ∃ b : Label2 → Bool, t ∈ FullVals2 b)

def Eligible2 (tol : ℝ) (b : Label2 → Bool) : Prop :=
  ∃ best : ℝ, IsLeast FullAll2 best ∧ ∃ t : ℝ, t ∈ FullVals2 b ∧ t ≤ best + tol

def JointVals2 (c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (b : Label2 → Bool) (p : Policy2),
    Safe2 b p ∧ spend2 p ≤ c ∧ worstErr2 b p = t)

/-- The joint problem with the safeguard removed. -/
def RelaxedVals2 (c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (b : Label2 → Bool) (p : Policy2),
    spend2 p ≤ c ∧ worstErr2 b p = t)

def RestrictedVals2 (tol c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (b : Label2 → Bool) (p : Policy2),
    Eligible2 tol b ∧ Safe2 b p ∧ spend2 p ≤ c ∧ worstErr2 b p = t)

def ConstantVals2 (c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (b : Label2 → Bool) (p : Policy2),
    (∀ m, p.r m = c) ∧ Safe2 b p ∧ worstErr2 b p = t)

theorem full2_member (b : Label2 → Bool) (hb : ¬ b (Sum.inr false) = b (Sum.inr true))
    (hD : cycleCount (oldB b) = 0) : (1 / 8 : ℝ) ∈ FullVals2 b := by
  rcases const2_policy b hb hD 1 0 zero_le_one le_rfl le_rfl zero_le_one with
    ⟨p, hr, hc, hU, hV⟩
  have hc' : ∀ y : Label, classErr2 b p (Sum.inl y) = 1 / 8 :=
    fun y => (hc y).trans (by norm_num)
  have hU' : classErr2 b p (Sum.inr false) = 0 := hU.trans (by norm_num)
  have hV' : classErr2 b p (Sum.inr true) = 0 := hV.trans (by norm_num)
  have hU2 : classErr2 b p (Sum.inr false) ≤ 1 / 8 := by
    rw [hU']
    norm_num
  have hV2 : classErr2 b p (Sum.inr true) ≤ 1 / 8 := by
    rw [hV']
    norm_num
  have hsafe : Safe2 b p := by
    unfold Safe2
    rw [mean2_const hc', hU', hV', freeBayes2_eq]
    norm_num
  show ∃ p : Policy2, (∀ m, p.r m = 1) ∧ Safe2 b p ∧ worstErr2 b p = 1 / 8
  exact ⟨p, hr, hsafe, worst2_eq (Sum.inl (false, false, false))
    (class2_all (fun y => le_of_eq (hc' y)) hU2 hV2) (hc' (false, false, false))⟩

/-- F* = 1/8 in the ten-class problem. -/
theorem full2_optimum : IsLeast FullAll2 (1 / 8) := by
  constructor
  · show ∃ b : Label2 → Bool, (1 / 8 : ℝ) ∈ FullVals2 b
    exact ⟨extend2 parityP,
      full2_member (extend2 parityP) (extend2_split parityP) parity2_cycle⟩
  · intro t ht
    rcases ht with ⟨b, p, hr, hsafe, hw⟩
    have h := const_bound (oldB b) (oldPol p) 1 (fun m => hr (some m))
    have hc := count_lower (oldB b)
    have hm := old_mean_le b p
    linarith

/-- For tolerances in [0, 1/40) eligibility means C = 4, D = 0 on the original labels
    together with a separated new pair. -/
theorem eligible2_iff {tol : ℝ} (htol0 : 0 ≤ tol) (htol1 : tol < 1 / 40)
    (b : Label2 → Bool) :
    Eligible2 tol b ↔ (crossCount (oldB b) = 4 ∧ cycleCount (oldB b) = 0) ∧
      ¬ b (Sum.inr false) = b (Sum.inr true) := by
  constructor
  · intro he
    rcases he with ⟨best, hF, t, ht, hle⟩
    rcases ht with ⟨p, hr, hsafe, hw⟩
    have hb : best = 1 / 8 := hF.unique full2_optimum
    constructor
    · rcases full_gap (oldB b) (oldPol p) (fun m => hr (some m)) with hc | hc
      · exact hc
      · have h1 := old_worst_le b p
        exact False.elim (by linarith)
    · intro h
      have h1 := new_pair_uncut b p h
      have h2 := class_le_worst2 b p (Sum.inr false)
      have h3 := class_le_worst2 b p (Sum.inr true)
      linarith
  · intro h
    unfold Eligible2
    exact ⟨1 / 8, full2_optimum, 1 / 8, full2_member b h.2 h.1.2, by linarith⟩

theorem joint2_witness : ∃ p : Policy2, Safe2 (extend2 sideQ) p ∧ spend2 p = 1 / 2 ∧
    worstErr2 (extend2 sideQ) p = 21 / 100 := by
  rcases side2_policy (19 / 25) (329 / 550) (231 / 442) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) with ⟨p, hc, hU, hV, hs⟩
  have hc' : ∀ y : Label, classErr2 (extend2 sideQ) p (Sum.inl y) = 21 / 100 :=
    fun y => (hc y).trans (by norm_num)
  have hU' : classErr2 (extend2 sideQ) p (Sum.inr false) = 211 / 1100 :=
    hU.trans (by norm_num)
  have hV' : classErr2 (extend2 sideQ) p (Sum.inr true) = 21 / 100 :=
    hV.trans (by norm_num)
  have hU2 : classErr2 (extend2 sideQ) p (Sum.inr false) ≤ 21 / 100 := by
    rw [hU']
    norm_num
  have hsafe : Safe2 (extend2 sideQ) p := by
    unfold Safe2
    rw [mean2_const hc', hU', hV', freeBayes2_eq]
    norm_num
  exact ⟨p, hsafe, hs.trans (by norm_num), worst2_eq (Sum.inr true)
    (class2_all (fun y => le_of_eq (hc' y)) hU2 (le_of_eq hV')) hV'⟩

/-- The safeguarded ten-class joint optimum A(1/2) is 21/100. -/
theorem joint2_half : IsLeast (JointVals2 (1 / 2)) (21 / 100) := by
  constructor
  · rcases joint2_witness with ⟨p, h1, h2, h3⟩
    show ∃ (b : Label2 → Bool) (p : Policy2),
      Safe2 b p ∧ spend2 p ≤ 1 / 2 ∧ worstErr2 b p = 21 / 100
    exact ⟨extend2 sideQ, p, h1, le_of_eq h2, h3⟩
  · intro t ht
    rcases ht with ⟨b, p, hsafe, hs, hw⟩
    linarith [joint2_lower b p hsafe hs]

/-- Without the safeguard the ten-class joint optimum is 41/200. -/
theorem relaxed2_half : IsLeast (RelaxedVals2 (1 / 2)) (41 / 200) := by
  constructor
  · rcases side2_policy (39 / 50) (59 / 100) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) with ⟨p, hc, hU, hV, hs⟩
    have hc' : ∀ y : Label, classErr2 (extend2 sideQ) p (Sum.inl y) = 41 / 200 :=
      fun y => (hc y).trans (by norm_num)
    have hU' : classErr2 (extend2 sideQ) p (Sum.inr false) = 41 / 200 :=
      hU.trans (by norm_num)
    have hV' : classErr2 (extend2 sideQ) p (Sum.inr true) = 41 / 200 :=
      hV.trans (by norm_num)
    have hs' : spend2 p = 1 / 2 := hs.trans (by norm_num)
    show ∃ (b : Label2 → Bool) (p : Policy2),
      spend2 p ≤ 1 / 2 ∧ worstErr2 b p = 41 / 200
    exact ⟨extend2 sideQ, p, le_of_eq hs', worst2_eq (Sum.inr true)
      (class2_all (fun y => le_of_eq (hc' y)) (le_of_eq hU') (le_of_eq hV')) hV'⟩
  · intro t ht
    rcases ht with ⟨b, p, hs, hw⟩
    linarith [relaxed2_lower b p hs]

theorem restricted2_witness : ∃ p : Policy2, Safe2 (extend2 parityP) p ∧
    spend2 p = 1 / 2 ∧ worstErr2 (extend2 parityP) p = 477 / 2030 := by
  rcases parity2_policy (extend2 parityP) (extend2_split parityP) parity2_cross
    parity2_cycle (325 / 1218) (2659 / 4466) (5247 / 9035) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) with ⟨p, hc, hU, hV, hs⟩
  have hc' : ∀ y : Label, classErr2 (extend2 parityP) p (Sum.inl y) = 477 / 2030 :=
    fun y => (hc y).trans (by norm_num)
  have hU' : classErr2 (extend2 parityP) p (Sum.inr false) = 1894 / 11165 :=
    hU.trans (by norm_num)
  have hV' : classErr2 (extend2 parityP) p (Sum.inr true) = 477 / 2030 :=
    hV.trans (by norm_num)
  have hU2 : classErr2 (extend2 parityP) p (Sum.inr false) ≤ 477 / 2030 := by
    rw [hU']
    norm_num
  have hsafe : Safe2 (extend2 parityP) p := by
    unfold Safe2
    rw [mean2_const hc', hU', hV', freeBayes2_eq]
    norm_num
  exact ⟨p, hsafe, hs.trans (by norm_num), worst2_eq (Sum.inr true)
    (class2_all (fun y => le_of_eq (hc' y)) hU2 (le_of_eq hV')) hV'⟩

/-- The ten-class restricted optimum AR(1/2) is 477/2030 for every tolerance in
    [0, 1/40). -/
theorem restricted2_half {tol : ℝ} (htol0 : 0 ≤ tol) (htol1 : tol < 1 / 40) :
    IsLeast (RestrictedVals2 tol (1 / 2)) (477 / 2030) := by
  constructor
  · rcases restricted2_witness with ⟨p, h1, h2, h3⟩
    show ∃ (b : Label2 → Bool) (p : Policy2),
      Eligible2 tol b ∧ Safe2 b p ∧ spend2 p ≤ 1 / 2 ∧ worstErr2 b p = 477 / 2030
    exact ⟨extend2 parityP, p, (eligible2_iff htol0 htol1 (extend2 parityP)).2
      ⟨⟨parity2_cross, parity2_cycle⟩, extend2_split parityP⟩, h1, le_of_eq h2, h3⟩
  · intro t ht
    rcases ht with ⟨b, p, hb, hsafe, hs, hw⟩
    have h4 := ((eligible2_iff htol0 htol1 b).1 hb).1.1
    linarith [restricted2_lower b p h4 hsafe hs]

/-- The ten-class constant-routing optimum J(1/2) is 7887/22000. -/
theorem constant2_half : IsLeast (ConstantVals2 (1 / 2)) (7887 / 22000) := by
  constructor
  · rcases const2_policy (extend2 parityP) (extend2_split parityP) parity2_cycle (1 / 2)
      (7887 / 11000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
      ⟨p, hr, hc, hU, hV⟩
    have hc' : ∀ y : Label, classErr2 (extend2 parityP) p (Sum.inl y) = 21 / 80 :=
      fun y => (hc y).trans (by norm_num)
    have hU' : classErr2 (extend2 parityP) p (Sum.inr false) = 3113 / 22000 :=
      hU.trans (by norm_num)
    have hV' : classErr2 (extend2 parityP) p (Sum.inr true) = 7887 / 22000 :=
      hV.trans (by norm_num)
    have hc2 : ∀ y : Label,
        classErr2 (extend2 parityP) p (Sum.inl y) ≤ 7887 / 22000 := by
      intro y
      rw [hc' y]
      norm_num
    have hU2 : classErr2 (extend2 parityP) p (Sum.inr false) ≤ 7887 / 22000 := by
      rw [hU']
      norm_num
    have hsafe : Safe2 (extend2 parityP) p := by
      unfold Safe2
      rw [mean2_const hc', hU', hV', freeBayes2_eq]
      norm_num
    show ∃ (b : Label2 → Bool) (p : Policy2),
      (∀ m, p.r m = 1 / 2) ∧ Safe2 b p ∧ worstErr2 b p = 7887 / 22000
    exact ⟨extend2 parityP, p, hr, hsafe, worst2_eq (Sum.inr true)
      (class2_all hc2 hU2 (le_of_eq hV')) hV'⟩
  · intro t ht
    rcases ht with ⟨b, p, hr, hsafe, hw⟩
    linarith [constant2_lower b p hr hsafe]

/-- Both values of the ten-class partition bit occur. -/
def BothBits2 (b : Label2 → Bool) : Prop := ∃ y z : Label2, b y = false ∧ b z = true

theorem extend2_bits (b : Label → Bool) : BothBits2 (extend2 b) := by
  unfold BothBits2
  exact ⟨Sum.inr false, Sum.inr true, rfl, rfl⟩

/-- The ten-class joint optimum is unchanged when both bits must occur and the
    expenditure must equal 1/2. -/
theorem joint2_half_exact :
    IsLeast (setOf (fun t : ℝ => ∃ (b : Label2 → Bool) (p : Policy2),
      BothBits2 b ∧ Safe2 b p ∧ spend2 p = 1 / 2 ∧ worstErr2 b p = t)) (21 / 100) := by
  constructor
  · rcases joint2_witness with ⟨p, h1, h2, h3⟩
    show ∃ (b : Label2 → Bool) (p : Policy2),
      BothBits2 b ∧ Safe2 b p ∧ spend2 p = 1 / 2 ∧ worstErr2 b p = 21 / 100
    exact ⟨extend2 sideQ, p, extend2_bits sideQ, h1, h2, h3⟩
  · intro t ht
    rcases ht with ⟨b, p, hbits, hsafe, hs, hw⟩
    linarith [joint2_lower b p hsafe (le_of_eq hs)]

/-- The ten-class restricted optimum is unchanged under the same two requirements. -/
theorem restricted2_half_exact {tol : ℝ} (htol0 : 0 ≤ tol) (htol1 : tol < 1 / 40) :
    IsLeast (setOf (fun t : ℝ => ∃ (b : Label2 → Bool) (p : Policy2),
      Eligible2 tol b ∧ BothBits2 b ∧ Safe2 b p ∧ spend2 p = 1 / 2 ∧
        worstErr2 b p = t)) (477 / 2030) := by
  constructor
  · rcases restricted2_witness with ⟨p, h1, h2, h3⟩
    show ∃ (b : Label2 → Bool) (p : Policy2),
      Eligible2 tol b ∧ BothBits2 b ∧ Safe2 b p ∧ spend2 p = 1 / 2 ∧
        worstErr2 b p = 477 / 2030
    exact ⟨extend2 parityP, p, (eligible2_iff htol0 htol1 (extend2 parityP)).2
      ⟨⟨parity2_cross, parity2_cycle⟩, extend2_split parityP⟩, extend2_bits parityP,
      h1, h2, h3⟩
  · intro t ht
    rcases ht with ⟨b, p, hb, hbits, hsafe, hs, hw⟩
    have h4 := ((eligible2_iff htol0 htol1 b).1 hb).1.1
    linarith [restricted2_lower b p h4 hsafe (le_of_eq hs)]

/-- Both gains exceed 1/100 while the safeguard binds: every policy attaining the joint
    optimum has E = G, and removing the safeguard strictly lowers that optimum. -/
theorem second_instance_binding : ∃ a ar j s : ℝ,
    IsLeast (JointVals2 (1 / 2)) a ∧ IsLeast (RestrictedVals2 (1 / 100) (1 / 2)) ar ∧
    IsLeast (ConstantVals2 (1 / 2)) j ∧ IsLeast (RelaxedVals2 (1 / 2)) s ∧
    ar - a = 507 / 20300 ∧ j - a = 297 / 2000 ∧
    1 / 100 ≤ ar - a ∧ 1 / 100 ≤ j - a ∧ s < a ∧
    (∀ (b : Label2 → Bool) (p : Policy2), Safe2 b p → spend2 p ≤ 1 / 2 →
      worstErr2 b p = a → meanErr2 b p = freeBayes2) :=
  ⟨21 / 100, 477 / 2030, 7887 / 22000, 41 / 200, joint2_half,
    restricted2_half (by norm_num) (by norm_num), constant2_half, relaxed2_half,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun b p hsafe hs hw => joint2_binding b p hsafe hs hw⟩

/- Disclosed lotteries over partitions on the eight-class instance. A lottery is a joint
   law of the partition, the label and the observation whose last two coordinates have
   the prescribed law. The router and both decoders may depend on the drawn partition. -/

abbrev Cut := Label → Bool

/-- Joint masses of the drawn partition, the label and the observation. -/
structure Lottery where
  q : Cut → Label → Obs → ℝ
  q0 : ∀ b y m, 0 ≤ q b y m
  law : ∀ y m, ∑ b : Cut, q b y m = 1 / 8 * K y m

/-- Probability of drawing the partition b. -/
noncomputable def wt (L : Lottery) (b : Cut) : ℝ :=
  ∑ y : Label, ∑ m : Obs, L.q b y m

/-- The partition is jointly independent of the label and the observation. -/
def IndepAll (L : Lottery) : Prop :=
  ∀ b y m, L.q b y m = wt L b * (1 / 8 * K y m)

/-- The partition is independent of the observation alone. -/
def IndepObs (L : Lottery) : Prop :=
  ∀ b m, ∑ y : Label, L.q b y m = wt L b * ∑ y : Label, (1 / 8 : ℝ) * K y m

/-- Combined error given the label y, whose prior probability is 1/8. -/
noncomputable def lotClass (L : Lottery) (p : Cut → Policy) (y : Label) : ℝ :=
  8 * ∑ b : Cut, ∑ m : Obs, L.q b y m * miss b (p b) y m

noncomputable def lotMean (L : Lottery) (p : Cut → Policy) : ℝ :=
  ∑ y : Label, (1 / 8 : ℝ) * lotClass L p y

/-- The maximum is taken after class errors are combined across draws. -/
noncomputable def lotWorst (L : Lottery) (p : Cut → Policy) : ℝ :=
  (Finset.univ : Finset Label).sup' Finset.univ_nonempty (lotClass L p)

/-- Review mass spent on the event that b is drawn. -/
noncomputable def drawSpend (L : Lottery) (p : Cut → Policy) (b : Cut) : ℝ :=
  ∑ m : Obs, (∑ y : Label, L.q b y m) * (p b).r m

noncomputable def lotSpend (L : Lottery) (p : Cut → Policy) : ℝ :=
  ∑ b : Cut, drawSpend L p b

/-- Some full-review policy under the same joint law is within tolerance of F*. -/
def LotEligible (tol : ℝ) (L : Lottery) : Prop :=
  ∃ best : ℝ, IsLeast FullAll best ∧ ∃ f : Cut → Policy,
    (∀ b m, (f b).r m = 1) ∧ lotMean L f ≤ freeBayes ∧ lotWorst L f ≤ best + tol

/-- Combined budget c. -/
def LotFeas (Ind : Lottery → Prop) (tol c t : ℝ) : Prop :=
  ∃ (L : Lottery) (p : Cut → Policy), Ind L ∧ LotEligible tol L ∧
    lotMean L p ≤ freeBayes ∧ lotSpend L p ≤ c ∧ lotWorst L p = t

/-- Every draw separately spends exactly the fraction c. -/
def DrawFeas (Ind : Lottery → Prop) (tol c t : ℝ) : Prop :=
  ∃ (L : Lottery) (p : Cut → Policy), Ind L ∧ LotEligible tol L ∧
    lotMean L p ≤ freeBayes ∧ (∀ b, drawSpend L p b = c * wt L b) ∧ lotWorst L p = t

def LotVals (Ind : Lottery → Prop) (tol c : ℝ) : Set ℝ := setOf (LotFeas Ind tol c)

def DrawVals (Ind : Lottery → Prop) (tol c : ℝ) : Set ℝ := setOf (DrawFeas Ind tol c)

theorem lot_class_le (L : Lottery) (p : Cut → Policy) (y : Label) :
    lotClass L p y ≤ lotWorst L p :=
  Finset.le_sup' (lotClass L p) (Finset.mem_univ y)

theorem lot_mean_le (L : Lottery) (p : Cut → Policy) : lotMean L p ≤ lotWorst L p := by
  have h := lot_class_le L p
  unfold lotMean
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  linarith [h (false, false, false), h (false, false, true), h (false, true, false),
    h (false, true, true), h (true, false, false), h (true, false, true),
    h (true, true, false), h (true, true, true)]

theorem lot_worst_const {L : Lottery} {p : Cut → Policy} {t : ℝ}
    (h : ∀ y, lotClass L p y = t) : lotWorst L p = t := by
  apply le_antisymm
  · unfold lotWorst
    apply Finset.sup'_le
    intro y _
    exact le_of_eq (h y)
  · exact (h (false, false, false)).symm.le.trans (lot_class_le L p _)

theorem lot_mean_const {L : Lottery} {p : Cut → Policy} {t : ℝ}
    (h : ∀ y, lotClass L p y = t) : lotMean L p = t := by
  unfold lotMean
  simp only [h, Fintype.sum_prod_type, Fintype.sum_bool]
  linarith

theorem lot_worst_nonneg (L : Lottery) (p : Cut → Policy) : 0 ≤ lotWorst L p := by
  have h : 0 ≤ lotClass L p (false, false, false) := by
    unfold lotClass
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun b _ =>
      Finset.sum_nonneg (fun m _ => mul_nonneg (L.q0 b (false, false, false) m)
        (miss_nonneg b (p b) (false, false, false) m))))
  exact h.trans (lot_class_le L p (false, false, false))

theorem wt_nonneg (L : Lottery) (b : Cut) : 0 ≤ wt L b := by
  unfold wt
  exact Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun m _ => L.q0 b y m))

theorem wt_sum (L : Lottery) : ∑ b : Cut, wt L b = 1 := by
  have h : ∀ y : Label, ∑ b : Cut, ∑ m : Obs, L.q b y m = 1 / 8 := by
    intro y
    have h0 : ∑ b : Cut, ∑ m : Obs, L.q b y m = ∑ m : Obs, ∑ b : Cut, L.q b y m :=
      Finset.sum_comm
    have h1 : ∑ m : Obs, ∑ b : Cut, L.q b y m = ∑ m : Obs, (1 / 8 : ℝ) * K y m :=
      Finset.sum_congr rfl (fun m _ => L.law y m)
    rw [h0, h1, ← Finset.mul_sum, row_sum, mul_one]
  have h2 : ∑ b : Cut, wt L b = ∑ y : Label, ∑ b : Cut, ∑ m : Obs, L.q b y m := by
    unfold wt
    exact Finset.sum_comm
  have h3 : ∑ y : Label, ∑ b : Cut, ∑ m : Obs, L.q b y m = ∑ _y : Label, (1 / 8 : ℝ) :=
    Finset.sum_congr rfl (fun y _ => h y)
  rw [h2, h3]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num

/-- A pointwise lower bound survives averaging. The same elementary fact is indexed as
    worstBound in AI-MathPhys/MemDyn. The proof here is independent.
    https://github.com/AI-MathPhys/MemDyn/blob/514ff419c58018c9862cde6e39a63e25869184ab/lean/MemDyn/Design.lean#L54 -/
theorem avg_lower {I : Type} [Fintype I] (w g : I → ℝ) (c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (h : ∀ i, c ≤ g i) : c ≤ ∑ i, w i * g i := by
  have h1 : ∑ i, w i * c ≤ ∑ i, w i * g i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
  have h2 : ∑ i, w i * c = c := by
    rw [← Finset.sum_mul, total, one_mul]
  linarith

theorem mix2 {I : Type} [Fintype I] (w A B : I → ℝ) (x : ℝ) :
    ∑ i, w i * (A i + x * B i) = ∑ i, w i * A i + x * ∑ i, w i * B i := by
  have h : x * ∑ i, w i * B i = ∑ i, x * (w i * B i) := by
    rw [Finset.mul_sum]
  rw [h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linarith

theorem indep_obs {L : Lottery} (hI : IndepAll L) : IndepObs L := by
  unfold IndepObs
  intro b m
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => hI b y m)

theorem draw_eq {L : Lottery} (hI : IndepObs L) (p : Cut → Policy) (b : Cut) :
    drawSpend L p b = wt L b * spend (p b) := by
  unfold drawSpend spend
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [hI b m, mul_assoc]

theorem spend_indep {L : Lottery} (hI : IndepObs L) (p : Cut → Policy) :
    lotSpend L p = ∑ b : Cut, wt L b * spend (p b) := by
  unfold lotSpend
  exact Finset.sum_congr rfl (fun b _ => draw_eq hI p b)

theorem class_indep {L : Lottery} (hI : IndepAll L) (p : Cut → Policy) (y : Label) :
    lotClass L p y = ∑ b : Cut, wt L b * classErr b (p b) y := by
  unfold lotClass classErr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [hI b y m]
  linarith

theorem mean_indep {L : Lottery} (hI : IndepAll L) (p : Cut → Policy) :
    lotMean L p = ∑ b : Cut, wt L b * meanErr b (p b) := by
  unfold lotMean meanErr
  simp only [class_indep hI p, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro y _
  linarith

/-- The triangle count 2C + D is at least 8. -/
theorem count_tri (b : Label → Bool) :
    (8 : ℝ) ≤ 2 * (crossCount b : ℝ) + (cycleCount b : ℝ) := by
  have hn : 8 ≤ 2 * crossCount b + cycleCount b := by
    have h := (count_facts b).2
    omega
  have h : ((8 : ℕ) : ℝ) ≤ ((2 * crossCount b + cycleCount b : ℕ) : ℝ) :=
    Nat.cast_le.2 hn
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h

/-- Tradeoff on a single draw between full-review error and budgeted error. -/
theorem draw_bound (b : Label → Bool) (p f : Policy) (hr : ∀ m, f.r m = 1) :
    3 / 5 ≤ meanErr b p + 2 * meanErr b f + 3 / 10 * spend p := by
  have h1 := refined_bound b p
  have h2 := const_bound b f 1 hr
  have h3 := count_tri b
  linarith

theorem lotX_lower {L : Lottery} (hI : IndepAll L) (p f : Cut → Policy)
    (hr : ∀ b m, (f b).r m = 1) (hs : lotSpend L p ≤ 1 / 2) :
    9 / 20 ≤ lotWorst L p + 2 * lotWorst L f := by
  have h1 : 3 / 5 ≤ ∑ b : Cut, wt L b *
      (meanErr b (p b) + 2 * meanErr b (f b) + 3 / 10 * spend (p b)) :=
    avg_lower (wt L)
      (fun b => meanErr b (p b) + 2 * meanErr b (f b) + 3 / 10 * spend (p b)) (3 / 5)
      (wt_nonneg L) (wt_sum L) (fun b => draw_bound b (p b) (f b) (hr b))
  have h2 : ∑ b : Cut, wt L b *
      (meanErr b (p b) + 2 * meanErr b (f b) + 3 / 10 * spend (p b)) =
      ∑ b : Cut, wt L b * (meanErr b (p b) + 2 * meanErr b (f b)) +
        3 / 10 * ∑ b : Cut, wt L b * spend (p b) :=
    mix2 (wt L) (fun b => meanErr b (p b) + 2 * meanErr b (f b))
      (fun b => spend (p b)) (3 / 10)
  have h3 : ∑ b : Cut, wt L b * (meanErr b (p b) + 2 * meanErr b (f b)) =
      ∑ b : Cut, wt L b * meanErr b (p b) + 2 * ∑ b : Cut, wt L b * meanErr b (f b) :=
    mix2 (wt L) (fun b => meanErr b (p b)) (fun b => meanErr b (f b)) 2
  have h4 := mean_indep hI p
  have h5 := mean_indep hI f
  have h6 := spend_indep (indep_obs hI) p
  have h7 := lot_mean_le L p
  have h8 := lot_mean_le L f
  linarith

theorem lotX_floor {L : Lottery} (hI : IndepAll L) (p : Cut → Policy)
    (hs : lotSpend L p ≤ 1 / 2) : 3 / 20 ≤ lotWorst L p := by
  have hb : ∀ b : Cut, (2 / 5 : ℝ) ≤ meanErr b (p b) + 1 / 2 * spend (p b) := by
    intro b
    linarith [global_bound b (p b)]
  have h1 : 2 / 5 ≤ ∑ b : Cut, wt L b * (meanErr b (p b) + 1 / 2 * spend (p b)) :=
    avg_lower (wt L) (fun b => meanErr b (p b) + 1 / 2 * spend (p b)) (2 / 5)
      (wt_nonneg L) (wt_sum L) hb
  have h2 : ∑ b : Cut, wt L b * (meanErr b (p b) + 1 / 2 * spend (p b)) =
      ∑ b : Cut, wt L b * meanErr b (p b) + 1 / 2 * ∑ b : Cut, wt L b * spend (p b) :=
    mix2 (wt L) (fun b => meanErr b (p b)) (fun b => spend (p b)) (1 / 2)
  have h4 := mean_indep hI p
  have h6 := spend_indep (indep_obs hI) p
  have h7 := lot_mean_le L p
  linarith

/- Two-point functions, used both for lotteries and for endpoint masses. -/

noncomputable def twoPt {I : Type} [DecidableEq I] (a c : I) (x y : ℝ) (i : I) : ℝ :=
  (if i = a then x else 0) + (if i = c then y else 0)

theorem twoPt_sum {I : Type} [Fintype I] [DecidableEq I] (a c : I) (x y : ℝ)
    (f : I → ℝ) : ∑ i : I, twoPt a c x y i * f i = x * f a + y * f c := by
  unfold twoPt
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

theorem twoPt_total {I : Type} [Fintype I] [DecidableEq I] (a c : I) (x y : ℝ) :
    ∑ i : I, twoPt a c x y i = x + y := by
  have h := twoPt_sum a c x y (fun _ => 1)
  simp only [mul_one] at h
  exact h

theorem twoPt_nonneg {I : Type} [DecidableEq I] (a c : I) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (i : I) : 0 ≤ twoPt a c x y i := by
  unfold twoPt
  exact add_nonneg (ite_val_nonneg (i = a) hx) (ite_val_nonneg (i = c) hy)

theorem twoPt_l {I : Type} [DecidableEq I] {a c : I} (h : a ≠ c) (x y : ℝ) :
    twoPt a c x y a = x := by
  unfold twoPt
  rw [if_pos rfl, if_neg h, add_zero]

theorem twoPt_r {I : Type} [DecidableEq I] {a c : I} (h : a ≠ c) (x y : ℝ) :
    twoPt a c x y c = y := by
  unfold twoPt
  rw [if_neg h.symm, if_pos rfl, zero_add]

theorem twoPt_o {I : Type} [DecidableEq I] {a c i : I} (h1 : ¬ i = a) (h2 : ¬ i = c)
    (x y : ℝ) : twoPt a c x y i = 0 := by
  unfold twoPt
  rw [if_neg h1, if_neg h2, add_zero]

theorem twoPt_scale {I : Type} [DecidableEq I] (a c i : I) (x y r : ℝ) :
    twoPt a c x y i * r = twoPt a c (x * r) (y * r) i := by
  unfold twoPt
  simp only [add_mul, ite_mul, zero_mul]

theorem ite_push {J : Type} [Fintype J] (P : Prop) [Decidable P] (f : J → ℝ) :
    ∑ j : J, (if P then f j else 0) = if P then ∑ j : J, f j else 0 := by
  rcases Classical.em P with h | h
  · rw [if_pos h]
    exact Finset.sum_congr rfl (fun j _ => if_pos h)
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun j _ => if_neg h)

theorem twoPt_push {I J : Type} [DecidableEq I] [Fintype J] (a c i : I) (f g : J → ℝ) :
    ∑ j : J, twoPt a c (f j) (g j) i =
      twoPt a c (∑ j : J, f j) (∑ j : J, g j) i := by
  unfold twoPt
  rw [Finset.sum_add_distrib, ite_push, ite_push]

/- Exogenous lotteries: product laws. -/

theorem lot_nonneg (w : Cut → ℝ) (h0 : ∀ b, 0 ≤ w b) (b : Cut) (y : Label) (m : Obs) :
    0 ≤ w b * (1 / 8 * K y m) :=
  mul_nonneg (h0 b) (mul_nonneg (by norm_num) (K_nonneg y m))

theorem lot_law (w : Cut → ℝ) (h1 : ∑ b : Cut, w b = 1) (y : Label) (m : Obs) :
    ∑ b : Cut, w b * (1 / 8 * K y m) = 1 / 8 * K y m := by
  rw [← Finset.sum_mul, h1, one_mul]

noncomputable def prodLot (w : Cut → ℝ) (h0 : ∀ b, 0 ≤ w b) (h1 : ∑ b : Cut, w b = 1) :
    Lottery :=
  Lottery.mk (fun b y m => w b * (1 / 8 * K y m)) (lot_nonneg w h0) (lot_law w h1)

theorem prod_wt (w : Cut → ℝ) (h0 : ∀ b, 0 ≤ w b) (h1 : ∑ b : Cut, w b = 1) (b : Cut) :
    wt (prodLot w h0 h1) b = w b := by
  show ∑ y : Label, ∑ m : Obs, w b * (1 / 8 * K y m) = w b
  have h : ∀ y : Label, ∑ m : Obs, w b * (1 / 8 * K y m) = w b * (1 / 8) := by
    intro y
    have e : ∑ m : Obs, w b * (1 / 8 * K y m) = w b * (1 / 8) * ∑ m : Obs, K y m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      linarith
    rw [e, row_sum, mul_one]
  have h2 : ∑ y : Label, ∑ m : Obs, w b * (1 / 8 * K y m) =
      ∑ _y : Label, w b * (1 / 8) :=
    Finset.sum_congr rfl (fun y _ => h y)
  rw [h2]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  linarith

theorem prod_indep (w : Cut → ℝ) (h0 : ∀ b, 0 ≤ w b) (h1 : ∑ b : Cut, w b = 1) :
    IndepAll (prodLot w h0 h1) := by
  unfold IndepAll
  intro b y m
  show w b * (1 / 8 * K y m) = wt (prodLot w h0 h1) b * (1 / 8 * K y m)
  rw [prod_wt]

theorem prod_class (w : Cut → ℝ) (h0 : ∀ b, 0 ≤ w b) (h1 : ∑ b : Cut, w b = 1)
    (p : Cut → Policy) (y : Label) :
    lotClass (prodLot w h0 h1) p y = ∑ b : Cut, w b * classErr b (p b) y := by
  rw [class_indep (prod_indep w h0 h1) p y]
  apply Finset.sum_congr rfl
  intro b _
  rw [prod_wt]

theorem parity_ne_side : ¬ parityP = sideQ := by
  intro h
  have h1 : true = false := congrFun h (false, false, true)
  exact absurd h1 (by decide)

/-- Use the policy A when Q is drawn and B otherwise. -/
noncomputable def pick (A B : Policy) (b : Cut) : Policy := if b = sideQ then A else B

theorem pick_side (A B : Policy) : pick A B sideQ = A := by
  unfold pick
  exact if_pos rfl

theorem pick_parity (A B : Policy) : pick A B parityP = B := by
  unfold pick
  exact if_neg parity_ne_side

theorem pick_or (A B : Policy) (b : Cut) : pick A B b = A ∨ pick A B b = B := by
  unfold pick
  rcases Classical.em (b = sideQ) with h | h
  · exact Or.inl (if_pos h)
  · exact Or.inr (if_neg h)

/-- Draw Q with probability s and P with probability 1 - s, independently of the case. -/
theorem mix_witness (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∃ L : Lottery, IndepAll L ∧
      ∀ (A B : Policy) (a c : ℝ), (∀ y, classErr sideQ A y = a) →
        (∀ y, classErr parityP B y = c) →
        ∀ y, lotClass L (pick A B) y = s * a + (1 - s) * c := by
  have h0 : ∀ b : Cut, 0 ≤ twoPt sideQ parityP s (1 - s) b :=
    fun b => twoPt_nonneg sideQ parityP s0 (sub_nonneg.2 s1) b
  have h1 : ∑ b : Cut, twoPt sideQ parityP s (1 - s) b = 1 :=
    (twoPt_total sideQ parityP s (1 - s)).trans (by linarith)
  have h2 : ∀ (A B : Policy) (a c : ℝ), (∀ y, classErr sideQ A y = a) →
      (∀ y, classErr parityP B y = c) →
      ∀ y, lotClass (prodLot (twoPt sideQ parityP s (1 - s)) h0 h1) (pick A B) y =
        s * a + (1 - s) * c := by
    intro A B a c ha hc y
    have e : ∑ b : Cut, twoPt sideQ parityP s (1 - s) b * classErr b (pick A B b) y =
        s * classErr sideQ (pick A B sideQ) y +
          (1 - s) * classErr parityP (pick A B parityP) y :=
      twoPt_sum sideQ parityP s (1 - s) (fun b => classErr b (pick A B b) y)
    rw [prod_class, e, pick_side, pick_parity, ha, hc]
  exact ⟨prodLot (twoPt sideQ parityP s (1 - s)) h0 h1,
    prod_indep (twoPt sideQ parityP s (1 - s)) h0 h1, h2⟩

theorem full_class : ∃ A B : Policy, (∀ m, A.r m = 1) ∧ (∀ m, B.r m = 1) ∧
    (∀ y, classErr sideQ A y = 3 / 20) ∧ (∀ y, classErr parityP B y = 1 / 8) := by
  have he : ∀ y, classErr parityP
      (wit parityP (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)) y = 1 / 8 :=
    fun y => (P_const parity_cycle 1 zero_le_one le_rfl y).trans (by norm_num)
  exact ⟨wit sideQ (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl),
    wit parityP (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl),
    fun _ => rfl, fun _ => rfl, Q_full_err, he⟩

theorem half_class : ∃ A B : Policy, spend A = 1 / 2 ∧ spend B = 1 / 2 ∧
    (∀ y, classErr sideQ A y = 3 / 20) ∧ (∀ y, classErr parityP B y = 1 / 5) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have he : ∀ y, classErr parityP (wit parityP (rateP parityP (1 / 2))
      (rateP_nonneg parityP (1 / 2) h0) (rateP_le_one parityP (1 / 2) h1)) y = 1 / 5 :=
    fun y => (P_rate parity_cycle (1 / 2) h0 h1 y).trans (by norm_num)
  have hs : spend (wit parityP (rateP parityP (1 / 2))
      (rateP_nonneg parityP (1 / 2) h0) (rateP_le_one parityP (1 / 2) h1)) = 1 / 2 := by
    rw [spend_rateP parityP (1 / 2) h0 h1, parity_cross]
    norm_num
  exact ⟨wit sideQ rateQ rateQ_nonneg rateQ_le_one,
    wit parityP (rateP parityP (1 / 2))
      (rateP_nonneg parityP (1 / 2) h0) (rateP_le_one parityP (1 / 2) h1),
    Q_spend, hs, Q_err, he⟩

/-- The mixture is feasible, and each draw spends exactly half. -/
theorem lotX_member (s tol : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (ht : s / 40 ≤ tol) :
    DrawFeas IndepAll tol (1 / 2) (1 / 5 - s / 20) := by
  rcases mix_witness s s0 s1 with ⟨L, hI, hL⟩
  rcases full_class with ⟨A1, B1, rA, rB, hA1, hB1⟩
  rcases half_class with ⟨A2, B2, sA, sB, hA2, hB2⟩
  have e1 := hL A1 B1 (3 / 20) (1 / 8) hA1 hB1
  have e2 := hL A2 B2 (3 / 20) (1 / 5) hA2 hB2
  have w1 := lot_worst_const e1
  have w2 := lot_worst_const e2
  have m1 := lot_mean_const e1
  have m2 := lot_mean_const e2
  have hr : ∀ (b : Cut) (m : Obs), (pick A1 B1 b).r m = 1 := by
    intro b m
    rcases pick_or A1 B1 b with h | h
    · rw [h]
      exact rA m
    · rw [h]
      exact rB m
  have hsp : ∀ b : Cut, spend (pick A2 B2 b) = 1 / 2 := by
    intro b
    rcases pick_or A2 B2 b with h | h
    · rw [h]
      exact sA
    · rw [h]
      exact sB
  have hd : ∀ b : Cut, drawSpend L (pick A2 B2) b = 1 / 2 * wt L b := by
    intro b
    rw [draw_eq (indep_obs hI) (pick A2 B2) b, hsp b]
    linarith
  have hm1 : lotMean L (pick A1 B1) ≤ freeBayes := by
    rw [m1, freeBayes_eq]
    linarith
  have hw1 : lotWorst L (pick A1 B1) ≤ 1 / 8 + tol := by
    rw [w1]
    linarith
  have hm2 : lotMean L (pick A2 B2) ≤ freeBayes := by
    rw [m2, freeBayes_eq]
    linarith
  have hw2 : lotWorst L (pick A2 B2) = 1 / 5 - s / 20 := by
    rw [w2]
    linarith
  have hel : LotEligible tol L := by
    unfold LotEligible
    exact ⟨1 / 8, full_optimum, pick A1 B1, hr, hm1, hw1⟩
  unfold DrawFeas
  exact ⟨L, pick A2 B2, hI, hel, hm2, hd, hw2⟩

/-- Separate budgets for every draw imply the combined budget. -/
theorem draw_feas {Ind : Lottery → Prop} {tol c t : ℝ} (h : DrawFeas Ind tol c t) :
    LotFeas Ind tol c t := by
  rcases h with ⟨L, p, hI, hel, hsafe, hd, hw⟩
  have hs : lotSpend L p = c := by
    have h1 : lotSpend L p = ∑ b : Cut, c * wt L b := by
      unfold lotSpend
      exact Finset.sum_congr rfl (fun b _ => hd b)
    rw [h1, ← Finset.mul_sum, wt_sum, mul_one]
  unfold LotFeas
  exact ⟨L, p, hI, hel, hsafe, le_of_eq hs, hw⟩

theorem least_both {Ind : Lottery → Prop} {tol c x : ℝ} (hm : DrawFeas Ind tol c x)
    (hl : ∀ t, LotFeas Ind tol c t → x ≤ t) :
    IsLeast (LotVals Ind tol c) x ∧ IsLeast (DrawVals Ind tol c) x := by
  constructor
  · constructor
    · show LotFeas Ind tol c x
      exact draw_feas hm
    · intro t ht
      have ht' : LotFeas Ind tol c t := ht
      exact hl t ht'
  · constructor
    · show DrawFeas Ind tol c x
      exact hm
    · intro t ht
      have ht' : DrawFeas Ind tol c t := ht
      exact hl t (draw_feas ht')

theorem lotX_bound {tol t : ℝ} (h : LotFeas IndepAll tol (1 / 2) t) :
    1 / 5 - 2 * tol ≤ t ∧ 3 / 20 ≤ t := by
  rcases h with ⟨L, p, hI, hel, hsafe, hs, hw⟩
  rcases hel with ⟨best, hF, f, hr, hfs, hfw⟩
  have hb : best = 1 / 8 := hF.unique full_optimum
  have h1 := lotX_lower hI p f hr hs
  have h2 := lotX_floor hI p hs
  constructor
  · linarith
  · linarith

/-- The exogenous lottery optimum is 1/5 - 2 tol on [0, 1/40]. The value is unchanged
    when every draw must separately spend exactly one half. -/
theorem lotX_half {tol : ℝ} (h0 : 0 ≤ tol) (h1 : tol ≤ 1 / 40) :
    IsLeast (LotVals IndepAll tol (1 / 2)) (1 / 5 - 2 * tol) ∧
    IsLeast (DrawVals IndepAll tol (1 / 2)) (1 / 5 - 2 * tol) := by
  have hm : DrawFeas IndepAll tol (1 / 2) (1 / 5 - 2 * tol) := by
    have h := lotX_member (40 * tol) tol (by linarith) (by linarith) (by linarith)
    have e : 1 / 5 - 40 * tol / 20 = 1 / 5 - 2 * tol := by linarith
    rw [e] at h
    exact h
  exact least_both hm (fun t ht => (lotX_bound ht).1)

/-- From tolerance 1/40 onwards the exogenous lottery optimum is 3/20. -/
theorem lotX_half_large {tol : ℝ} (h1 : 1 / 40 ≤ tol) :
    IsLeast (LotVals IndepAll tol (1 / 2)) (3 / 20) ∧
    IsLeast (DrawVals IndepAll tol (1 / 2)) (3 / 20) := by
  have hm : DrawFeas IndepAll tol (1 / 2) (3 / 20) := by
    have h := lotX_member 1 tol zero_le_one le_rfl h1
    have e : (1 / 5 - 1 / 20 : ℝ) = 3 / 20 := by norm_num
    rw [e] at h
    exact h
  exact least_both hm (fun t ht => (lotX_bound ht).2)

/- Independence from the observation alone. A fair bit z selects the partition twist z.
   On a cross pair the label is the first endpoint exactly when z equals the pair type.
   On cycles the posterior does not depend on z. -/

/-- For z = false this is the parity partition. For z = true the bits of R are flipped. -/
def twist (z : Bool) (y : Label) : Bool := cond (y.1 && z) (cond y.2.2 false true) y.2.2

theorem twist_flip : ∀ (z k : Bool) (i : Ix), ¬ twist z (k, i) = twist z (k, nx i) := by
  decide

/-- Recover z from the disclosed partition. -/
def sel (b : Cut) : Bool := b (true, false, false)

theorem sel_twist : ∀ z : Bool, sel (twist z) = z := by decide

/-- Joint mass of z, the observation and its first endpoint. -/
noncomputable def jU (z : Bool) : Obs → ℝ
  | (false, j, _) => if z = j then 1 / 32 else 0
  | (true, _, _) => 7 / 320

/-- Joint mass of z, the observation and its second endpoint. -/
noncomputable def jV (z : Bool) : Obs → ℝ
  | (false, j, _) => if z = j then 0 else 1 / 32
  | (true, _, _) => 3 / 320

theorem j_facts (z : Bool) (m : Obs) :
    0 ≤ jU z m ∧ 0 ≤ jV z m ∧ jU z m + jV z m = 1 / 32 := by
  rcases m with ⟨k, j, i⟩
  cases k <;> cases j <;> cases z <;> norm_num [jU, jV]

theorem j_law (m : Obs) : jU false m + jU true m = 1 / 8 * pU m ∧
    jV false m + jV true m = 1 / 8 * pV m := by
  rcases m with ⟨k, j, i⟩
  cases k <;> cases j <;> norm_num [jU, jV, pU, pV]

noncomputable def jq (z : Bool) (y : Label) (m : Obs) : ℝ :=
  twoPt (u m) (v m) (jU z m) (jV z m) y

theorem jq_nonneg (z : Bool) (y : Label) (m : Obs) : 0 ≤ jq z y m :=
  twoPt_nonneg (u m) (v m) (j_facts z m).1 (j_facts z m).2.1 y

theorem jq_case (z : Bool) (y : Label) (m : Obs) :
    (y = u m ∧ jq z y m = jU z m) ∨ (y = v m ∧ jq z y m = jV z m) ∨ jq z y m = 0 := by
  rcases Classical.em (y = u m) with e1 | e1
  · apply Or.inl
    constructor
    · exact e1
    · rw [e1]
      exact twoPt_l (u_ne_v m) (jU z m) (jV z m)
  · rcases Classical.em (y = v m) with e2 | e2
    · apply Or.inr
      apply Or.inl
      constructor
      · exact e2
      · rw [e2]
        exact twoPt_r (u_ne_v m) (jU z m) (jV z m)
    · apply Or.inr
      apply Or.inr
      exact twoPt_o e1 e2 (jU z m) (jV z m)

/-- Averaging over z restores the prescribed joint law of label and observation. -/
theorem jq_law (y : Label) (m : Obs) :
    jq false y m + jq true y m = 1 / 8 * K y m := by
  have h := j_law m
  rcases Classical.em (y = u m) with e1 | e1
  · rw [e1]
    have h1 : jq false (u m) m = jU false m :=
      twoPt_l (u_ne_v m) (jU false m) (jV false m)
    have h2 : jq true (u m) m = jU true m :=
      twoPt_l (u_ne_v m) (jU true m) (jV true m)
    rw [h1, h2, K_u]
    exact h.1
  · rcases Classical.em (y = v m) with e2 | e2
    · rw [e2]
      have h1 : jq false (v m) m = jV false m :=
        twoPt_r (u_ne_v m) (jU false m) (jV false m)
      have h2 : jq true (v m) m = jV true m :=
        twoPt_r (u_ne_v m) (jU true m) (jV true m)
      rw [h1, h2, K_v]
      exact h.2
    · have h1 : jq false y m = 0 := twoPt_o e1 e2 (jU false m) (jV false m)
      have h2 : jq true y m = 0 := twoPt_o e1 e2 (jU true m) (jV true m)
      have h3 : K y m = 0 := K_zero e1 e2
      linarith

theorem jq_obs (z : Bool) (m : Obs) : ∑ y : Label, jq z y m = 1 / 32 :=
  (twoPt_total (u m) (v m) (jU z m) (jV z m)).trans (j_facts z m).2.2

theorem jq_first (y : Label) : ∑ m : Obs, jq false y m = 1 / 16 := by
  rcases y with ⟨k, h, l⟩
  cases k <;> cases h <;> cases l <;>
    norm_num [jq, twoPt, u, v, nx, jU, jV, Fintype.sum_prod_type, Fintype.sum_bool]

theorem jq_label (z : Bool) (y : Label) : ∑ m : Obs, jq z y m = 1 / 16 := by
  cases z
  · exact jq_first y
  · have h : ∑ m : Obs, jq false y m + ∑ m : Obs, jq true y m = 1 / 8 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun m _ => jq_law y m),
        ← Finset.mul_sum, row_sum, mul_one]
    linarith [jq_first y]

noncomputable def twistLot : Lottery :=
  Lottery.mk
    (fun b y m => twoPt (twist false) (twist true) (jq false y m) (jq true y m) b)
    (fun b y m => twoPt_nonneg (twist false) (twist true) (jq_nonneg false y m)
      (jq_nonneg true y m) b)
    (fun y m => (twoPt_total (twist false) (twist true) (jq false y m)
      (jq true y m)).trans (jq_law y m))

theorem twist_row (b : Cut) (y : Label) : ∑ m : Obs, twistLot.q b y m =
    twoPt (twist false) (twist true) (1 / 16) (1 / 16) b := by
  have h : ∑ m : Obs, twistLot.q b y m =
      twoPt (twist false) (twist true) (∑ m : Obs, jq false y m)
        (∑ m : Obs, jq true y m) b :=
    twoPt_push (twist false) (twist true) b (fun m => jq false y m)
      (fun m => jq true y m)
  rw [h, jq_label, jq_label]

theorem twist_wt (b : Cut) :
    wt twistLot b = twoPt (twist false) (twist true) (1 / 2) (1 / 2) b := by
  have s : ∑ _y : Label, (1 / 16 : ℝ) = 1 / 2 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  have h1 : wt twistLot b =
      ∑ _y : Label, twoPt (twist false) (twist true) (1 / 16) (1 / 16) b := by
    unfold wt
    exact Finset.sum_congr rfl (fun y _ => twist_row b y)
  have h2 : ∑ _y : Label, twoPt (twist false) (twist true) (1 / 16) (1 / 16) b =
      twoPt (twist false) (twist true) (∑ _y : Label, (1 / 16 : ℝ))
        (∑ _y : Label, (1 / 16 : ℝ)) b :=
    twoPt_push (twist false) (twist true) b (fun (_ : Label) => (1 / 16 : ℝ))
      (fun (_ : Label) => (1 / 16 : ℝ))
  rw [h1, h2, s]

/-- The drawn partition is also independent of the label alone. -/
theorem twist_label (b : Cut) (y : Label) :
    ∑ m : Obs, twistLot.q b y m = wt twistLot b * (1 / 8) := by
  have e : (1 / 2 * (1 / 8) : ℝ) = 1 / 16 := by norm_num
  rw [twist_row, twist_wt, twoPt_scale, e]

/-- The drawn partition is independent of the observation. -/
theorem twist_indep : IndepObs twistLot := by
  unfold IndepObs
  intro b m
  have h1 : ∑ y : Label, twistLot.q b y m =
      twoPt (twist false) (twist true) (∑ y : Label, jq false y m)
        (∑ y : Label, jq true y m) b :=
    twoPt_push (twist false) (twist true) b (fun y => jq false y m)
      (fun y => jq true y m)
  have e : (1 / 2 * (1 / 16) : ℝ) = 1 / 32 := by norm_num
  rw [h1, jq_obs, jq_obs, twist_wt, obs_mass, twoPt_scale, e]

/-- Decode a cross pair from z alone and a cycle pair from the reviewed bit t. -/
def decodeZ (z t : Bool) : Obs → Label
  | (false, j, i) => if z = j then u (false, j, i) else v (false, j, i)
  | (true, k, i) =>
    if twist z (u (true, k, i)) = t then u (true, k, i) else v (true, k, i)

noncomputable def polZ (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m ≤ 1)
    (z : Bool) : Policy :=
  Policy.mk r (fun m => point (decodeZ z false m)) (fun m t => point (decodeZ z t m))
    h0 h1 (fun m y => point_nonneg (decodeZ z false m) y)
    (fun m => point_sum (decodeZ z false m))
    (fun m t y => point_nonneg (decodeZ z t m) y)
    (fun m t => point_sum (decodeZ z t m))

theorem polZ_sure (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m ≤ 1)
    (z : Bool) (y : Label) (m : Obs) (hp : decodeZ z (twist z y) m = y)
    (hf : decodeZ z false m = y ∨ r m = 1) :
    miss (twist z) (polZ r h0 h1 z) y m = 0 := by
  show (1 - r m) * (1 - point (decodeZ z false m) y) +
    r m * (1 - point (decodeZ z (twist z y) m) y) = 0
  rw [hp, point_self]
  rcases hf with hf | hf
  · rw [hf, point_self]
    linarith
  · rw [hf]
    linarith

/-- Labels with positive mass are always decoded correctly once cycles are reviewed. -/
theorem polZ_zero (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m ≤ 1)
    (hc : ∀ t : Bool × Ix, r (true, t) = 1) (z : Bool) (y : Label) (m : Obs) :
    jq z y m * miss (twist z) (polZ r h0 h1 z) y m = 0 := by
  rcases jq_case z y m with h | h | h
  · rcases m with ⟨k, j, i⟩
    cases k
    · rcases Classical.em (z = j) with hz | hz
      · have hd : ∀ t : Bool, decodeZ z t (false, j, i) = y := by
          intro t
          rw [h.1]
          show (if z = j then u (false, j, i) else v (false, j, i)) = u (false, j, i)
          exact if_pos hz
        rw [polZ_sure r h0 h1 z y (false, j, i) (hd (twist z y)) (Or.inl (hd false)),
          mul_zero]
      · have e : jU z (false, j, i) = 0 := by
          show (if z = j then (1 / 32 : ℝ) else 0) = 0
          exact if_neg hz
        rw [h.2, e, zero_mul]
    · have hd : decodeZ z (twist z y) (true, j, i) = y := by
        rw [h.1]
        show (if twist z (u (true, j, i)) = twist z (u (true, j, i))
          then u (true, j, i) else v (true, j, i)) = u (true, j, i)
        exact if_pos rfl
      rw [polZ_sure r h0 h1 z y (true, j, i) hd (Or.inr (hc (j, i))), mul_zero]
  · rcases m with ⟨k, j, i⟩
    cases k
    · rcases Classical.em (z = j) with hz | hz
      · have e : jV z (false, j, i) = 0 := by
          show (if z = j then (0 : ℝ) else 1 / 32) = 0
          exact if_pos hz
        rw [h.2, e, zero_mul]
      · have hd : ∀ t : Bool, decodeZ z t (false, j, i) = y := by
          intro t
          rw [h.1]
          show (if z = j then u (false, j, i) else v (false, j, i)) = v (false, j, i)
          exact if_neg hz
        rw [polZ_sure r h0 h1 z y (false, j, i) (hd (twist z y)) (Or.inl (hd false)),
          mul_zero]
    · have hn : ¬ twist z (u (true, j, i)) = twist z (v (true, j, i)) :=
        twist_flip z j i
      have hd : decodeZ z (twist z y) (true, j, i) = y := by
        rw [h.1]
        show (if twist z (u (true, j, i)) = twist z (v (true, j, i))
          then u (true, j, i) else v (true, j, i)) = v (true, j, i)
        exact if_neg hn
      rw [polZ_sure r h0 h1 z y (true, j, i) hd (Or.inr (hc (j, i))), mul_zero]
  · rw [h, zero_mul]

/-- The policy family that reads z from the disclosed partition. -/
noncomputable def fam (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m ≤ 1)
    (b : Cut) : Policy := polZ r h0 h1 (sel b)

theorem fam_twist (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m ≤ 1) (z : Bool) :
    fam r h0 h1 (twist z) = polZ r h0 h1 z :=
  congrArg (polZ r h0 h1) (sel_twist z)

theorem twist_class (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m ≤ 1)
    (hc : ∀ t : Bool × Ix, r (true, t) = 1) (y : Label) :
    lotClass twistLot (fam r h0 h1) y = 0 := by
  have h : ∀ m : Obs,
      ∑ b : Cut, twistLot.q b y m * miss b (fam r h0 h1 b) y m = 0 := by
    intro m
    have e : ∑ b : Cut, twistLot.q b y m * miss b (fam r h0 h1 b) y m =
        jq false y m * miss (twist false) (fam r h0 h1 (twist false)) y m +
          jq true y m * miss (twist true) (fam r h0 h1 (twist true)) y m :=
      twoPt_sum (twist false) (twist true) (jq false y m) (jq true y m)
        (fun b => miss b (fam r h0 h1 b) y m)
    rw [e, fam_twist, fam_twist, polZ_zero r h0 h1 hc false y m,
      polZ_zero r h0 h1 hc true y m, add_zero]
  have h2 : ∑ b : Cut, ∑ m : Obs, twistLot.q b y m * miss b (fam r h0 h1 b) y m =
      ∑ m : Obs, ∑ b : Cut, twistLot.q b y m * miss b (fam r h0 h1 b) y m :=
    Finset.sum_comm
  have h3 : ∑ m : Obs, ∑ b : Cut, twistLot.q b y m * miss b (fam r h0 h1 b) y m = 0 :=
    Finset.sum_eq_zero (fun m _ => h m)
  unfold lotClass
  rw [h2, h3, mul_zero]

/-- Review exactly the cycle pairs. -/
noncomputable def rateC : Obs → ℝ
  | (false, _) => 0
  | (true, _) => 1

theorem rateC_nonneg : ∀ m, 0 ≤ rateC m := by
  intro m
  rcases m with ⟨k, t⟩
  cases k <;> norm_num [rateC]

theorem rateC_le_one : ∀ m, rateC m ≤ 1 := by
  intro m
  rcases m with ⟨k, t⟩
  cases k <;> norm_num [rateC]

theorem fam_spend (b : Cut) : spend (fam rateC rateC_nonneg rateC_le_one b) = 1 / 2 := by
  rw [spend_eq]
  show (1 / 16 : ℝ) * ∑ m : Obs, rateC m = 1 / 2
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, rateC]
  norm_num

theorem lotM_member {tol : ℝ} (ht : 0 ≤ tol) : DrawFeas IndepObs tol (1 / 2) 0 := by
  have c1 : ∀ y, lotClass twistLot
      (fam (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)) y = 0 :=
    twist_class (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => rfl)
  have c2 : ∀ y, lotClass twistLot (fam rateC rateC_nonneg rateC_le_one) y = 0 :=
    twist_class rateC rateC_nonneg rateC_le_one (fun _ => rfl)
  have hG : (0 : ℝ) ≤ freeBayes := by
    rw [freeBayes_eq]
    norm_num
  have hd : ∀ b : Cut, drawSpend twistLot (fam rateC rateC_nonneg rateC_le_one) b =
      1 / 2 * wt twistLot b := by
    intro b
    rw [draw_eq twist_indep (fam rateC rateC_nonneg rateC_le_one) b, fam_spend]
    linarith
  have hw1 : (0 : ℝ) ≤ 1 / 8 + tol := by linarith
  have hel : LotEligible tol twistLot := by
    unfold LotEligible
    exact ⟨1 / 8, full_optimum,
      fam (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl),
      fun _ _ => rfl, (le_of_eq (lot_mean_const c1)).trans hG,
      (le_of_eq (lot_worst_const c1)).trans hw1⟩
  unfold DrawFeas
  exact ⟨twistLot, fam rateC rateC_nonneg rateC_le_one, twist_indep, hel,
    (le_of_eq (lot_mean_const c2)).trans hG, hd, lot_worst_const c2⟩

/-- If the partition need only be independent of the observation, the half-budget lottery
    optimum is zero at every tolerance, also with separate budgets for every draw. -/
theorem lotM_half {tol : ℝ} (ht : 0 ≤ tol) :
    IsLeast (LotVals IndepObs tol (1 / 2)) 0 ∧
    IsLeast (DrawVals IndepObs tol (1 / 2)) 0 := by
  have hl : ∀ t : ℝ, LotFeas IndepObs tol (1 / 2) t → 0 ≤ t := by
    intro t h
    rcases h with ⟨L, p, hI, hel, hsafe, hs, hw⟩
    have h1 := lot_worst_nonneg L p
    linarith
  exact least_both (lotM_member ht) hl

/-- At tolerance 1/100 the two independence requirements give 9/50 and 0. -/
theorem lottery_contrast :
    IsLeast (LotVals IndepAll (1 / 100) (1 / 2)) (9 / 50) ∧
    IsLeast (LotVals IndepObs (1 / 100) (1 / 2)) 0 := by
  have h1 : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have h2 : (1 / 100 : ℝ) ≤ 1 / 40 := by norm_num
  have h3 := (lotX_half h1 h2).1
  have e : (1 / 5 - 2 * (1 / 100) : ℝ) = 9 / 50 := by norm_num
  rw [e] at h3
  exact ⟨h3, (lotM_half h1).1⟩

end PairReview
namespace PairReview

/- Exogenous lotteries over partitions on the ten-class problem. A lottery is a joint law
   of the partition, the label and the observation whose last two coordinates keep the
   prescribed law. The router and both decoders may depend on the drawn partition. The
   same joint law is used at full review and at the smaller budget. -/

abbrev Cut2 := Label2 → Bool

/-- Joint masses of the drawn partition, the label and the observation. -/
structure Lottery2 where
  q : Cut2 → Label2 → Obs2 → ℝ
  q0 : ∀ b y m, 0 ≤ q b y m
  law : ∀ y m, ∑ b : Cut2, q b y m = prior2 y * K2 y m

/-- Probability of drawing the partition b. -/
noncomputable def wt2 (L : Lottery2) (b : Cut2) : ℝ :=
  ∑ y : Label2, ∑ m : Obs2, L.q b y m

/-- The partition is jointly independent of the label and the observation. -/
def IndepAll2 (L : Lottery2) : Prop :=
  ∀ b y m, L.q b y m = wt2 L b * (prior2 y * K2 y m)

/-- Combined error given the label y, computed under the joint law. -/
noncomputable def lotClass2 (L : Lottery2) (p : Cut2 → Policy2) (y : Label2) : ℝ :=
  1 / prior2 y * ∑ b : Cut2, ∑ m : Obs2, L.q b y m * miss2 b (p b) y m

noncomputable def lotMean2 (L : Lottery2) (p : Cut2 → Policy2) : ℝ :=
  ∑ y : Label2, prior2 y * lotClass2 L p y

/-- The maximum is taken after class errors are combined across draws. -/
noncomputable def lotWorst2 (L : Lottery2) (p : Cut2 → Policy2) : ℝ :=
  (Finset.univ : Finset Label2).sup' univ2_ne (lotClass2 L p)

/-- Review mass spent on the event that b is drawn. -/
noncomputable def drawSpend2 (L : Lottery2) (p : Cut2 → Policy2) (b : Cut2) : ℝ :=
  ∑ m : Obs2, (∑ y : Label2, L.q b y m) * (p b).r m

noncomputable def lotSpend2 (L : Lottery2) (p : Cut2 → Policy2) : ℝ :=
  ∑ b : Cut2, drawSpend2 L p b

/-- Some full-review policy under the same joint law is within tolerance of F*. -/
def LotEligible2 (tol : ℝ) (L : Lottery2) : Prop :=
  ∃ best : ℝ, IsLeast FullAll2 best ∧ ∃ f : Cut2 → Policy2,
    (∀ b m, (f b).r m = 1) ∧ lotMean2 L f ≤ freeBayes2 ∧ lotWorst2 L f ≤ best + tol

/-- Exogenous lottery with combined budget c and combined safeguard. -/
def LotFeas2 (tol c t : ℝ) : Prop :=
  ∃ (L : Lottery2) (p : Cut2 → Policy2), IndepAll2 L ∧ LotEligible2 tol L ∧
    lotMean2 L p ≤ freeBayes2 ∧ lotSpend2 L p ≤ c ∧ lotWorst2 L p = t

/-- Every draw separately spends exactly the fraction c, and every partition drawn with
    positive probability uses both bits. -/
def DrawFeas2 (tol c t : ℝ) : Prop :=
  ∃ (L : Lottery2) (p : Cut2 → Policy2), IndepAll2 L ∧ LotEligible2 tol L ∧
    lotMean2 L p ≤ freeBayes2 ∧ (∀ b, drawSpend2 L p b = c * wt2 L b) ∧
    (∀ b, 0 < wt2 L b → BothBits2 b) ∧ lotWorst2 L p = t

def LotVals2 (tol c : ℝ) : Set ℝ := setOf (LotFeas2 tol c)

def DrawVals2 (tol c : ℝ) : Set ℝ := setOf (DrawFeas2 tol c)

/- Elementary facts. -/

theorem prior2_pos (y : Label2) : 0 < prior2 y := by
  rcases y with y | z
  · rw [prior2_inl]
    norm_num
  · cases z
    · rw [prior2_U]
      norm_num
    · rw [prior2_V]
      norm_num

theorem prior2_cancel (y : Label2) (x : ℝ) : 1 / prior2 y * (prior2 y * x) = x := by
  have h : 1 / prior2 y * prior2 y = 1 := by
    rcases y with y | z
    · rw [prior2_inl]
      norm_num
    · cases z
      · rw [prior2_U]
        norm_num
      · rw [prior2_V]
        norm_num
  rw [← mul_assoc, h, one_mul]

theorem K2_nonneg (y : Label2) (m : Obs2) : 0 ≤ K2 y m := by
  rcases y with y | z
  · cases m with
    | none =>
      change (0 : ℝ) ≤ 0
      exact le_rfl
    | some m => exact K_nonneg y m
  · cases m with
    | none =>
      change (0 : ℝ) ≤ 1
      norm_num
    | some m =>
      change (0 : ℝ) ≤ 0
      exact le_rfl

theorem eighth_sum : ∑ _y : Label, (1 / 8 : ℝ) = 1 := by
  have h : ∑ y : Label, prior2 (Sum.inl y) +
      (prior2 (Sum.inr false) + prior2 (Sum.inr true)) = 1 :=
    (sum_label2 prior2).symm.trans prior2_sum
  have h1 : ∑ _y : Label, (1 / 8 : ℝ) = 20 / 9 * ∑ y : Label, prior2 (Sum.inl y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [prior2_inl]
    norm_num
  rw [prior2_U, prior2_V] at h
  rw [h1]
  linarith

/-- Companion of avg_lower for upper bounds. -/
theorem avg_upper {I : Type} [Fintype I] (w g : I → ℝ) (c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (h : ∀ i, g i ≤ c) : ∑ i, w i * g i ≤ c := by
  have h1 : ∑ i, w i * g i ≤ ∑ i, w i * c :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
  have h2 : ∑ i, w i * c = c := by
    rw [← Finset.sum_mul, total, one_mul]
  linarith

theorem lin3 {I : Type} [Fintype I] (w A B C : I → ℝ) (x y z : ℝ) :
    ∑ i, w i * (x * A i + y * B i + z * C i) =
      x * ∑ i, w i * A i + y * ∑ i, w i * B i + z * ∑ i, w i * C i := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linarith

theorem shuffle4 (w a k m : ℝ) : w * (a * k) * m = a * (w * (k * m)) := by
  linarith

/-- A share z in [0, 1] with d * z = x. -/
theorem share_exists (d x : ℝ) (hd : 0 < d) (hx : 0 ≤ x) (hxd : x ≤ d) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ d * z = x := by
  have h0 : ∃ z : ℝ, d * z = x := ⟨_, mul_inv_cancel_left₀ hd.ne' x⟩
  obtain ⟨z, hz⟩ := h0
  refine ⟨z, not_lt.mp (fun h => ?_), not_lt.mp (fun h => ?_), hz⟩
  · have h2 : 0 < d * (0 - z) := mul_pos hd (by linarith)
    linarith
  · have h2 : 0 < d * (z - 1) := mul_pos hd (by linarith)
    linarith

theorem lot2_class_le (L : Lottery2) (p : Cut2 → Policy2) (y : Label2) :
    lotClass2 L p y ≤ lotWorst2 L p := by
  unfold lotWorst2
  exact Finset.le_sup' (lotClass2 L p) (Finset.mem_univ y)

theorem lot2_worst_le {L : Lottery2} {p : Cut2 → Policy2} {t : ℝ}
    (h : ∀ y, lotClass2 L p y ≤ t) : lotWorst2 L p ≤ t := by
  unfold lotWorst2
  apply Finset.sup'_le
  intro y _
  exact h y

theorem lot2_worst_eq {L : Lottery2} {p : Cut2 → Policy2} {t : ℝ} (y0 : Label2)
    (h : ∀ y, lotClass2 L p y ≤ t) (h0 : lotClass2 L p y0 = t) : lotWorst2 L p = t :=
  le_antisymm (lot2_worst_le h) (le_trans (le_of_eq h0.symm) (lot2_class_le L p y0))

theorem wt2_nonneg (L : Lottery2) (b : Cut2) : 0 ≤ wt2 L b := by
  unfold wt2
  exact Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun m _ => L.q0 b y m))

theorem wt2_sum (L : Lottery2) : ∑ b : Cut2, wt2 L b = 1 := by
  have h : ∀ y : Label2, ∑ b : Cut2, ∑ m : Obs2, L.q b y m = prior2 y := by
    intro y
    have h1 : ∑ b : Cut2, ∑ m : Obs2, L.q b y m = ∑ m : Obs2, ∑ b : Cut2, L.q b y m :=
      Finset.sum_comm
    have h2 : ∑ m : Obs2, ∑ b : Cut2, L.q b y m = ∑ m : Obs2, prior2 y * K2 y m :=
      Finset.sum_congr rfl (fun m _ => L.law y m)
    have h3 : ∑ m : Obs2, prior2 y * K2 y m = prior2 y := by
      rw [← Finset.mul_sum, row_sum2, mul_one]
    exact h1.trans (h2.trans h3)
  have h4 : ∑ b : Cut2, wt2 L b = ∑ b : Cut2, ∑ y : Label2, ∑ m : Obs2, L.q b y m := rfl
  have h5 : ∑ b : Cut2, ∑ y : Label2, ∑ m : Obs2, L.q b y m =
      ∑ y : Label2, ∑ b : Cut2, ∑ m : Obs2, L.q b y m := Finset.sum_comm
  have h6 : ∑ y : Label2, ∑ b : Cut2, ∑ m : Obs2, L.q b y m = ∑ y : Label2, prior2 y :=
    Finset.sum_congr rfl (fun y _ => h y)
  exact h4.trans (h5.trans (h6.trans prior2_sum))

/-- Average over the drawn partition. -/
noncomputable def av (L : Lottery2) (g : Cut2 → ℝ) : ℝ := ∑ b : Cut2, wt2 L b * g b

theorem av_lin (L : Lottery2) (A B C : Cut2 → ℝ) (x y z : ℝ) :
    av L (fun b => x * A b + y * B b + z * C b) =
      x * av L A + y * av L B + z * av L C := by
  unfold av
  exact lin3 (wt2 L) A B C x y z

theorem av_lower (L : Lottery2) {g : Cut2 → ℝ} {c : ℝ} (h : ∀ b, c ≤ g b) :
    c ≤ av L g := by
  unfold av
  exact avg_lower (wt2 L) g c (wt2_nonneg L) (wt2_sum L) h

theorem av_mono (L : Lottery2) {A B : Cut2 → ℝ} (h : ∀ b, A b ≤ B b) :
    av L A ≤ av L B := by
  unfold av
  exact Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h b) (wt2_nonneg L b))

theorem av_congr (L : Lottery2) {A B : Cut2 → ℝ} (h : ∀ b, A b = B b) :
    av L A = av L B := by
  unfold av
  exact Finset.sum_congr rfl (fun b _ => by rw [h b])

theorem av3_lower (L : Lottery2) (A B C : Cut2 → ℝ) (x y z c : ℝ)
    (h : ∀ b, c ≤ x * A b + y * B b + z * C b) :
    c ≤ x * av L A + y * av L B + z * av L C := by
  have h1 : c ≤ av L (fun b => x * A b + y * B b + z * C b) := av_lower L h
  exact le_trans h1 (le_of_eq (av_lin L A B C x y z))

/- Under joint independence every combined quantity is an average over draws. -/

theorem draw_eq2 {L : Lottery2} (hI : IndepAll2 L) (p : Cut2 → Policy2) (b : Cut2) :
    drawSpend2 L p b = wt2 L b * spend2 (p b) := by
  have h : ∀ m : Obs2, (∑ y : Label2, L.q b y m) * (p b).r m =
      wt2 L b * ((∑ y : Label2, prior2 y * K2 y m) * (p b).r m) := by
    intro m
    have h1 : ∑ y : Label2, L.q b y m =
        wt2 L b * ∑ y : Label2, prior2 y * K2 y m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => hI b y m)
    rw [h1]
    exact mul_assoc _ _ _
  unfold drawSpend2 spend2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun m _ => h m)

theorem spend_indep2 {L : Lottery2} (hI : IndepAll2 L) (p : Cut2 → Policy2) :
    lotSpend2 L p = av L (fun b => spend2 (p b)) := by
  unfold lotSpend2 av
  exact Finset.sum_congr rfl (fun b _ => draw_eq2 hI p b)

theorem class_indep2 {L : Lottery2} (hI : IndepAll2 L) (p : Cut2 → Policy2)
    (y : Label2) : lotClass2 L p y = av L (fun b => classErr2 b (p b) y) := by
  have h : ∀ b : Cut2, 1 / prior2 y * ∑ m : Obs2, L.q b y m * miss2 b (p b) y m =
      wt2 L b * classErr2 b (p b) y := by
    intro b
    have h1 : ∑ m : Obs2, L.q b y m * miss2 b (p b) y m =
        prior2 y * (wt2 L b * classErr2 b (p b) y) := by
      unfold classErr2
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [hI b y m]
      exact shuffle4 _ _ _ _
    rw [h1]
    exact prior2_cancel y _
  unfold lotClass2 av
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => h b)

theorem mean_indep2 {L : Lottery2} (hI : IndepAll2 L) (p : Cut2 → Policy2) :
    lotMean2 L p = av L (fun b => meanErr2 b (p b)) := by
  have h1 : ∀ y : Label2, prior2 y * lotClass2 L p y =
      ∑ b : Cut2, wt2 L b * (prior2 y * classErr2 b (p b) y) := by
    intro y
    have h : lotClass2 L p y = ∑ b : Cut2, wt2 L b * classErr2 b (p b) y :=
      class_indep2 hI p y
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => mul_left_comm _ _ _)
  have h2 : lotMean2 L p =
      ∑ y : Label2, ∑ b : Cut2, wt2 L b * (prior2 y * classErr2 b (p b) y) := by
    unfold lotMean2
    exact Finset.sum_congr rfl (fun y _ => h1 y)
  have h3 : ∑ y : Label2, ∑ b : Cut2, wt2 L b * (prior2 y * classErr2 b (p b) y) =
      ∑ b : Cut2, ∑ y : Label2, wt2 L b * (prior2 y * classErr2 b (p b) y) :=
    Finset.sum_comm
  have h4 : ∑ b : Cut2, ∑ y : Label2, wt2 L b * (prior2 y * classErr2 b (p b) y) =
      ∑ b : Cut2, wt2 L b * meanErr2 b (p b) := by
    apply Finset.sum_congr rfl
    intro b _
    unfold meanErr2
    rw [Finset.mul_sum]
  have h5 : ∑ b : Cut2, wt2 L b * meanErr2 b (p b) =
      av L (fun b => meanErr2 b (p b)) := rfl
  exact h2.trans (h3.trans (h4.trans h5))

/- Per-draw quantities entering the averaged linear program. -/

/-- Original-group mean error of a draw. -/
noncomputable def hOld (p : Cut2 → Policy2) (b : Cut2) : ℝ :=
  meanErr (oldB b) (oldPol (p b))

/-- Original-group expenditure of a draw. -/
noncomputable def sOld (p : Cut2 → Policy2) (b : Cut2) : ℝ := spend (oldPol (p b))

/-- Review probability of the new pair on a draw. -/
noncomputable def rNew (p : Cut2 → Policy2) (b : Cut2) : ℝ := (p b).r none

/-- Error of U (z = false) or V (z = true) on a draw. -/
noncomputable def eNew (p : Cut2 → Policy2) (z : Bool) (b : Cut2) : ℝ :=
  classErr2 b (p b) (Sum.inr z)

theorem mean_low {L : Lottery2} (hI : IndepAll2 L) (p : Cut2 → Policy2) :
    9 / 20 * av L (hOld p) + 143 / 270 * av L (eNew p false) +
      11 / 540 * av L (eNew p true) ≤ lotMean2 L p := by
  have h : ∀ b : Cut2, 9 / 20 * hOld p b + 143 / 270 * eNew p false b +
      11 / 540 * eNew p true b ≤ meanErr2 b (p b) := fun b => mean2_ge b (p b)
  have h1 : av L (fun b => 9 / 20 * hOld p b + 143 / 270 * eNew p false b +
      11 / 540 * eNew p true b) =
      9 / 20 * av L (hOld p) + 143 / 270 * av L (eNew p false) +
        11 / 540 * av L (eNew p true) :=
    av_lin L (hOld p) (eNew p false) (eNew p true) (9 / 20) (143 / 270) (11 / 540)
  have h2 : av L (fun b => 9 / 20 * hOld p b + 143 / 270 * eNew p false b +
      11 / 540 * eNew p true b) ≤ av L (fun b => meanErr2 b (p b)) := av_mono L h
  have h3 : lotMean2 L p = av L (fun b => meanErr2 b (p b)) := mean_indep2 hI p
  exact le_trans (le_of_eq h1.symm) (le_trans h2 (le_of_eq h3.symm))

theorem spend_split {L : Lottery2} (hI : IndepAll2 L) (p : Cut2 → Policy2) :
    lotSpend2 L p = 9 / 20 * av L (sOld p) + 11 / 20 * av L (rNew p) := by
  have h : ∀ b : Cut2, spend2 (p b) =
      9 / 20 * sOld p b + 11 / 20 * rNew p b + 0 * rNew p b := by
    intro b
    have h0 : spend2 (p b) = 9 / 20 * sOld p b + 11 / 20 * rNew p b := spend2_eq (p b)
    linarith
  have h1 : av L (fun b => spend2 (p b)) =
      av L (fun b => 9 / 20 * sOld p b + 11 / 20 * rNew p b + 0 * rNew p b) :=
    av_congr L h
  have h2 := av_lin L (sOld p) (rNew p) (rNew p) (9 / 20) (11 / 20) 0
  have h4 : lotSpend2 L p =
      9 / 20 * av L (sOld p) + 11 / 20 * av L (rNew p) + 0 * av L (rNew p) :=
    (spend_indep2 hI p).trans (h1.trans h2)
  linarith

theorem pair_low (L : Lottery2) (p : Cut2 → Policy2) :
    1 ≤ av L (rNew p) + av L (eNew p false) + av L (eNew p true) := by
  have h1 := av3_lower L (rNew p) (eNew p false) (eNew p true) 1 1 1 1 (fun b => by
    have h := new_pair b (p b)
    change (1 : ℝ) ≤ 1 * (p b).r none + 1 * classErr2 b (p b) (Sum.inr false) +
      1 * classErr2 b (p b) (Sum.inr true)
    linarith)
  linarith

theorem global_low (L : Lottery2) (p : Cut2 → Policy2) :
    2 / 5 ≤ av L (hOld p) + 1 / 2 * av L (sOld p) := by
  have h1 := av3_lower L (hOld p) (sOld p) (sOld p) 1 (1 / 2) 0 (2 / 5) (fun b => by
    have h := global_bound (oldB b) (oldPol (p b))
    change (2 / 5 : ℝ) ≤ 1 * meanErr (oldB b) (oldPol (p b)) +
      1 / 2 * spend (oldPol (p b)) + 0 * spend (oldPol (p b))
    linarith)
  linarith

theorem trade_low (L : Lottery2) (p f : Cut2 → Policy2)
    (hr : ∀ b m, (f b).r m = 1) :
    3 / 5 ≤ av L (hOld p) + 2 * av L (hOld f) + 3 / 10 * av L (sOld p) := by
  have h1 := av3_lower L (hOld p) (hOld f) (sOld p) 1 2 (3 / 10) (3 / 5) (fun b => by
    have h := draw_bound (oldB b) (oldPol (p b)) (oldPol (f b)) (fun m => hr b (some m))
    change (3 / 5 : ℝ) ≤ 1 * meanErr (oldB b) (oldPol (p b)) +
      2 * meanErr (oldB b) (oldPol (f b)) + 3 / 10 * spend (oldPol (p b))
    linarith)
  linarith

/-- The averaged original-group mean is at most the combined worst class error. Class
    errors are averaged over draws before they are compared with the maximum. -/
theorem old_avg_le {L : Lottery2} (hI : IndepAll2 L) (p : Cut2 → Policy2) :
    av L (hOld p) ≤ lotWorst2 L p := by
  have h1 : ∀ b : Cut2, hOld p b ≤
      ∑ y : Label, (1 / 8 : ℝ) * classErr2 b (p b) (Sum.inl y) := by
    intro b
    unfold hOld meanErr
    exact Finset.sum_le_sum (fun y _ =>
      mul_le_mul_of_nonneg_left (old_class b (p b) y) (by norm_num))
  have h2 : ∀ y : Label,
      ∑ b : Cut2, wt2 L b * ((1 / 8 : ℝ) * classErr2 b (p b) (Sum.inl y)) =
        (1 / 8 : ℝ) * lotClass2 L p (Sum.inl y) := by
    intro y
    have h : lotClass2 L p (Sum.inl y) =
        ∑ b : Cut2, wt2 L b * classErr2 b (p b) (Sum.inl y) :=
      class_indep2 hI p (Sum.inl y)
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => mul_left_comm _ _ _)
  have h3 : av L (hOld p) ≤
      ∑ b : Cut2, wt2 L b * ∑ y : Label, (1 / 8 : ℝ) * classErr2 b (p b) (Sum.inl y) := by
    unfold av
    exact Finset.sum_le_sum (fun b _ =>
      mul_le_mul_of_nonneg_left (h1 b) (wt2_nonneg L b))
  have h4 : ∑ b : Cut2, wt2 L b *
        ∑ y : Label, (1 / 8 : ℝ) * classErr2 b (p b) (Sum.inl y) =
      ∑ b : Cut2, ∑ y : Label,
        wt2 L b * ((1 / 8 : ℝ) * classErr2 b (p b) (Sum.inl y)) :=
    Finset.sum_congr rfl (fun b _ => by rw [Finset.mul_sum])
  have h5 : ∑ b : Cut2, ∑ y : Label,
        wt2 L b * ((1 / 8 : ℝ) * classErr2 b (p b) (Sum.inl y)) =
      ∑ y : Label, ∑ b : Cut2,
        wt2 L b * ((1 / 8 : ℝ) * classErr2 b (p b) (Sum.inl y)) := Finset.sum_comm
  have h6 : ∑ y : Label, ∑ b : Cut2,
        wt2 L b * ((1 / 8 : ℝ) * classErr2 b (p b) (Sum.inl y)) =
      ∑ y : Label, (1 / 8 : ℝ) * lotClass2 L p (Sum.inl y) :=
    Finset.sum_congr rfl (fun y _ => h2 y)
  have h7 : ∑ y : Label, (1 / 8 : ℝ) * lotClass2 L p (Sum.inl y) ≤ lotWorst2 L p :=
    avg_upper (fun _ : Label => (1 / 8 : ℝ)) (fun y => lotClass2 L p (Sum.inl y))
      (lotWorst2 L p) (fun _ => by norm_num) eighth_sum
      (fun y => lot2_class_le L p (Sum.inl y))
  exact le_trans h3 (le_trans (le_of_eq (h4.trans (h5.trans h6))) h7)

theorem vNew_le {L : Lottery2} (hI : IndepAll2 L) (p : Cut2 → Policy2) :
    av L (eNew p true) ≤ lotWorst2 L p := by
  have h : lotClass2 L p (Sum.inr true) = av L (eNew p true) :=
    class_indep2 hI p (Sum.inr true)
  exact le_trans (le_of_eq h.symm) (lot2_class_le L p (Sum.inr true))

/-- Lower bound valid for every exogenous lottery. Neither safety nor eligibility is
    assumed separately for each draw. -/
theorem lot2_floor {L : Lottery2} (hI : IndepAll2 L) (p : Cut2 → Policy2)
    (hm : lotMean2 L p ≤ freeBayes2) (hs : lotSpend2 L p ≤ 1 / 2) :
    21 / 100 ≤ lotWorst2 L p := by
  have h1 := mean_low hI p
  have h2 := spend_split hI p
  have h3 := pair_low L p
  have h4 := global_low L p
  have h5 := old_avg_le hI p
  have h6 := vNew_le hI p
  rw [freeBayes2_eq] at hm
  linarith

/-- Tradeoff between the budgeted error and the full-review error of the same lottery. -/
theorem lot2_tradeoff {L : Lottery2} (hI : IndepAll2 L) (p f : Cut2 → Policy2)
    (hr : ∀ b m, (f b).r m = 1) (hm : lotMean2 L p ≤ freeBayes2)
    (hs : lotSpend2 L p ≤ 1 / 2) :
    1929 ≤ 4060 * lotWorst2 L p + 7800 * lotWorst2 L f := by
  have h1 := mean_low hI p
  have h2 := spend_split hI p
  have h3 := pair_low L p
  have h4 := trade_low L p f hr
  have h5 := old_avg_le hI p
  have h6 := vNew_le hI p
  have h7 := old_avg_le hI f
  rw [freeBayes2_eq] at hm
  linarith

theorem lot2_bound {tol t : ℝ} (h : LotFeas2 tol (1 / 2) t) :
    21 / 100 ≤ t ∧ (954 - 7800 * tol) / 4060 ≤ t := by
  obtain ⟨L, p, hI, ⟨best, hb, f, hr, _, hf⟩, hm, hs, ht⟩ := h
  have h1 := lot2_floor hI p hm hs
  have h2 := lot2_tradeoff hI p f hr hm hs
  have h3 : best ≤ 1 / 8 := hb.2 full2_optimum.1
  rw [ht] at h1 h2
  exact ⟨h1, by linarith⟩

/- Product lotteries. -/

theorem lot2_nonneg (w : Cut2 → ℝ) (h0 : ∀ b, 0 ≤ w b) (b : Cut2) (y : Label2)
    (m : Obs2) : 0 ≤ w b * (prior2 y * K2 y m) :=
  mul_nonneg (h0 b) (mul_nonneg (le_of_lt (prior2_pos y)) (K2_nonneg y m))

theorem lot2_law (w : Cut2 → ℝ) (h1 : ∑ b : Cut2, w b = 1) (y : Label2) (m : Obs2) :
    ∑ b : Cut2, w b * (prior2 y * K2 y m) = prior2 y * K2 y m := by
  rw [← Finset.sum_mul, h1, one_mul]

noncomputable def prodLot2 (w : Cut2 → ℝ) (h0 : ∀ b, 0 ≤ w b)
    (h1 : ∑ b : Cut2, w b = 1) : Lottery2 :=
  Lottery2.mk (fun b y m => w b * (prior2 y * K2 y m)) (lot2_nonneg w h0) (lot2_law w h1)

theorem prod2_wt (w : Cut2 → ℝ) (h0 : ∀ b, 0 ≤ w b) (h1 : ∑ b : Cut2, w b = 1)
    (b : Cut2) : wt2 (prodLot2 w h0 h1) b = w b := by
  have h : ∀ y : Label2, ∑ m : Obs2, w b * (prior2 y * K2 y m) = w b * prior2 y := by
    intro y
    rw [← Finset.mul_sum, ← Finset.mul_sum, row_sum2, mul_one]
  have h2 : wt2 (prodLot2 w h0 h1) b =
      ∑ y : Label2, ∑ m : Obs2, w b * (prior2 y * K2 y m) := rfl
  have h3 : ∑ y : Label2, ∑ m : Obs2, w b * (prior2 y * K2 y m) =
      ∑ y : Label2, w b * prior2 y := Finset.sum_congr rfl (fun y _ => h y)
  have h4 : ∑ y : Label2, w b * prior2 y = w b := by
    rw [← Finset.mul_sum, prior2_sum, mul_one]
  exact h2.trans (h3.trans h4)

theorem prod2_indep (w : Cut2 → ℝ) (h0 : ∀ b, 0 ≤ w b) (h1 : ∑ b : Cut2, w b = 1) :
    IndepAll2 (prodLot2 w h0 h1) := by
  intro b y m
  change w b * (prior2 y * K2 y m) =
    wt2 (prodLot2 w h0 h1) b * (prior2 y * K2 y m)
  rw [prod2_wt]

/-- Draw the extension of Q with probability s and that of P otherwise. -/
theorem mix2_witness (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∃ L : Lottery2, IndepAll2 L ∧
      ∀ b : Cut2, wt2 L b = twoPt (extend2 sideQ) (extend2 parityP) s (1 - s) b := by
  have h0 : ∀ b : Cut2, 0 ≤ twoPt (extend2 sideQ) (extend2 parityP) s (1 - s) b :=
    fun b => twoPt_nonneg (extend2 sideQ) (extend2 parityP) s0 (by linarith) b
  have h1 : ∑ b : Cut2, twoPt (extend2 sideQ) (extend2 parityP) s (1 - s) b = 1 :=
    (twoPt_total (extend2 sideQ) (extend2 parityP) s (1 - s)).trans (by linarith)
  exact ⟨prodLot2 (twoPt (extend2 sideQ) (extend2 parityP) s (1 - s)) h0 h1,
    prod2_indep (twoPt (extend2 sideQ) (extend2 parityP) s (1 - s)) h0 h1,
    fun b => prod2_wt (twoPt (extend2 sideQ) (extend2 parityP) s (1 - s)) h0 h1 b⟩

theorem av_two {L : Lottery2} {s : ℝ}
    (hw : ∀ b : Cut2, wt2 L b = twoPt (extend2 sideQ) (extend2 parityP) s (1 - s) b)
    (g : Cut2 → ℝ) :
    av L g = s * g (extend2 sideQ) + (1 - s) * g (extend2 parityP) := by
  have h : av L g =
      ∑ b : Cut2, twoPt (extend2 sideQ) (extend2 parityP) s (1 - s) b * g b := by
    unfold av
    exact Finset.sum_congr rfl (fun b _ => by rw [hw b])
  exact h.trans (twoPt_sum (extend2 sideQ) (extend2 parityP) s (1 - s) g)

theorem parity2_ne_side2 : ¬ extend2 parityP = extend2 sideQ := by
  intro h
  exact parity_ne_side ((oldB_extend2 parityP).symm.trans
    ((congrArg oldB h).trans (oldB_extend2 sideQ)))

/-- Use the policy A when the extension of Q is drawn and B otherwise. -/
noncomputable def pick2 (A B : Policy2) (b : Cut2) : Policy2 :=
  if b = extend2 sideQ then A else B

theorem pick2_side (A B : Policy2) : pick2 A B (extend2 sideQ) = A := by
  unfold pick2
  exact if_pos rfl

theorem pick2_parity (A B : Policy2) : pick2 A B (extend2 parityP) = B := by
  unfold pick2
  exact if_neg parity2_ne_side2

theorem pick2_or (A B : Policy2) (b : Cut2) : pick2 A B b = A ∨ pick2 A B b = B := by
  unfold pick2
  by_cases h : b = extend2 sideQ
  · exact Or.inl (if_pos h)
  · exact Or.inr (if_neg h)

theorem mix2_class {L : Lottery2} {s : ℝ} (hI : IndepAll2 L)
    (hw : ∀ b : Cut2, wt2 L b = twoPt (extend2 sideQ) (extend2 parityP) s (1 - s) b)
    (A B : Policy2) (y : Label2) {a c : ℝ}
    (ha : classErr2 (extend2 sideQ) A y = a)
    (hc : classErr2 (extend2 parityP) B y = c) :
    lotClass2 L (pick2 A B) y = s * a + (1 - s) * c := by
  have h : lotClass2 L (pick2 A B) y =
      s * classErr2 (extend2 sideQ) (pick2 A B (extend2 sideQ)) y +
        (1 - s) * classErr2 (extend2 parityP) (pick2 A B (extend2 parityP)) y :=
    (class_indep2 hI (pick2 A B) y).trans
      (av_two hw (fun b => classErr2 b (pick2 A B b) y))
  rw [pick2_side, pick2_parity, ha, hc] at h
  exact h

theorem lot2_mean_const {L : Lottery2} {p : Cut2 → Policy2} {t : ℝ}
    (h : ∀ y : Label, lotClass2 L p (Sum.inl y) = t) :
    lotMean2 L p = 9 / 20 * t + 143 / 270 * lotClass2 L p (Sum.inr false) +
      11 / 540 * lotClass2 L p (Sum.inr true) := by
  have h1 : ∑ y : Label, prior2 (Sum.inl y) * lotClass2 L p (Sum.inl y) =
      (∑ _y : Label, (1 / 8 : ℝ)) * (9 / 20 * t) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [prior2_inl, h y]
    linarith
  rw [eighth_sum, one_mul] at h1
  have h3 : lotMean2 L p =
      ∑ y : Label, prior2 (Sum.inl y) * lotClass2 L p (Sum.inl y) +
        (prior2 (Sum.inr false) * lotClass2 L p (Sum.inr false) +
          prior2 (Sum.inr true) * lotClass2 L p (Sum.inr true)) :=
    sum_label2 (fun y => prior2 y * lotClass2 L p y)
  rw [h1, prior2_U, prior2_V] at h3
  linarith

/-- Full review of the extension of Q. -/
theorem side2_full : ∃ p : Policy2, (∀ m, p.r m = 1) ∧
    (∀ y : Label, classErr2 (extend2 sideQ) p (Sum.inl y) = 3 / 20) ∧
    classErr2 (extend2 sideQ) p (Sum.inr false) = 0 ∧
    classErr2 (extend2 sideQ) p (Sum.inr true) = 0 := by
  obtain ⟨p, hr, hn, ho, hU, hV, _⟩ := wit2_spec (extend2 sideQ) (extend2_split sideQ)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) 1 0 zero_le_one le_rfl le_rfl
    zero_le_one
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro m
    cases m with
    | none => exact hn
    | some m => exact hr m
  · intro y
    rw [ho y, oldB_extend2]
    exact Q_full_err y
  · rw [hU]
    norm_num
  · rw [hV]
    norm_num

/-- Full review of the extension of P. -/
theorem parity2_full : ∃ p : Policy2, (∀ m, p.r m = 1) ∧
    (∀ y : Label, classErr2 (extend2 parityP) p (Sum.inl y) = 1 / 8) ∧
    classErr2 (extend2 parityP) p (Sum.inr false) = 0 ∧
    classErr2 (extend2 parityP) p (Sum.inr true) = 0 := by
  obtain ⟨p, hr, ho, hU, hV⟩ := const2_policy (extend2 parityP) (extend2_split parityP)
    parity2_cycle 1 0 zero_le_one le_rfl le_rfl zero_le_one
  exact ⟨p, hr, fun y => (ho y).trans (by norm_num), hU.trans (by norm_num),
    hV.trans (by norm_num)⟩

/-- The mixture with weight s on Q attains the lower bound. Each draw spends exactly one
    half, both partitions use both bits, and the combined safeguard holds. -/
theorem lot2_member (s tol : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 13 / 25) (ht : s / 40 ≤ tol) :
    DrawFeas2 tol (1 / 2) (477 / 2030 - 39 / 812 * s) := by
  obtain ⟨L, hI, hw⟩ := mix2_witness s s0 (by linarith)
  obtain ⟨FA, hFA, hAo, hAU, hAV⟩ := side2_full
  obtain ⟨FB, hFB, hBo, hBU, hBV⟩ := parity2_full
  obtain ⟨x, x0, x1, hx⟩ := share_exists (1 - s) (325 / 1218 - 625 / 1218 * s)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨g, g0, g1, hg⟩ := share_exists (1807 / 4466 - 12 / 2233 * s)
    (477 / 2030 - 39 / 812 * s) (by linarith) (by linarith) (by linarith)
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := side2_policy 1 (1 / 2) g zero_le_one le_rfl
    (by norm_num) (by norm_num) g0 g1
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := parity2_policy (extend2 parityP)
    (extend2_split parityP) parity2_cross parity2_cycle x (31 / 44 - 9 / 22 * x) g x0 x1
    (by linarith) (by linarith) g0 g1
  have hxg : (1 - s) * x * g = (325 / 1218 - 625 / 1218 * s) * g := by rw [hx]
  have cO : ∀ y : Label,
      lotClass2 L (pick2 A B) (Sum.inl y) = 477 / 2030 - 39 / 812 * s := by
    intro y
    rw [mix2_class hI hw A B (Sum.inl y) (hA1 y) (hB1 y)]
    linarith
  have cU : lotClass2 L (pick2 A B) (Sum.inr false) =
      (1807 / 4466 - 12 / 2233 * s) - (477 / 2030 - 39 / 812 * s) := by
    rw [mix2_class hI hw A B (Sum.inr false) hA2 hB2]
    linarith
  have cV : lotClass2 L (pick2 A B) (Sum.inr true) = 477 / 2030 - 39 / 812 * s := by
    rw [mix2_class hI hw A B (Sum.inr true) hA3 hB3]
    linarith
  have fO : ∀ y : Label, lotClass2 L (pick2 FA FB) (Sum.inl y) = 1 / 8 + s / 40 := by
    intro y
    rw [mix2_class hI hw FA FB (Sum.inl y) (hAo y) (hBo y)]
    linarith
  have fU : lotClass2 L (pick2 FA FB) (Sum.inr false) = 0 := by
    rw [mix2_class hI hw FA FB (Sum.inr false) hAU hBU]
    linarith
  have fV : lotClass2 L (pick2 FA FB) (Sum.inr true) = 0 := by
    rw [mix2_class hI hw FA FB (Sum.inr true) hAV hBV]
    linarith
  refine ⟨L, pick2 A B, hI, ⟨1 / 8, full2_optimum, pick2 FA FB, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro b m
    rcases pick2_or FA FB b with h | h
    · rw [h]
      exact hFA m
    · rw [h]
      exact hFB m
  · rw [lot2_mean_const fO, fU, fV, freeBayes2_eq]
    linarith
  · apply lot2_worst_le
    intro y
    rcases y with y | z
    · rw [fO y]
      linarith
    · cases z
      · rw [fU]
        linarith
      · rw [fV]
        linarith
  · rw [lot2_mean_const cO, cU, cV, freeBayes2_eq]
    linarith
  · intro b
    rw [draw_eq2 hI (pick2 A B) b]
    rcases pick2_or A B b with h | h
    · rw [h, hA4]
      linarith
    · rw [h, hB4]
      linarith
  · intro b hb
    rw [hw b] at hb
    by_cases h1 : b = extend2 sideQ
    · rw [h1]
      exact extend2_bits sideQ
    · by_cases h2 : b = extend2 parityP
      · rw [h2]
        exact extend2_bits parityP
      · rw [twoPt_o h1 h2] at hb
        exact absurd hb (lt_irrefl _)
  · refine lot2_worst_eq (Sum.inr true) ?_ cV
    intro y
    rcases y with y | z
    · exact le_of_eq (cO y)
    · cases z
      · rw [cU]
        linarith
      · exact le_of_eq cV

/-- Separate budgets for every draw imply the combined budget. -/
theorem draw_feas2 {tol c t : ℝ} (h : DrawFeas2 tol c t) : LotFeas2 tol c t := by
  obtain ⟨L, p, hI, he, hm, hs, _, ht⟩ := h
  have h1 : lotSpend2 L p = c * ∑ b : Cut2, wt2 L b := by
    unfold lotSpend2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => hs b)
  rw [wt2_sum, mul_one] at h1
  exact ⟨L, p, hI, he, hm, le_of_eq h1, ht⟩

theorem least_both2 {tol c x : ℝ} (hm : DrawFeas2 tol c x)
    (hl : ∀ t, LotFeas2 tol c t → x ≤ t) :
    IsLeast (LotVals2 tol c) x ∧ IsLeast (DrawVals2 tol c) x := by
  refine ⟨⟨draw_feas2 hm, ?_⟩, ⟨hm, ?_⟩⟩
  · intro t ht
    have h : LotFeas2 tol c t := ht
    exact hl t h
  · intro t ht
    have h : DrawFeas2 tol c t := ht
    exact hl t (draw_feas2 h)

/-- The ten-class exogenous lottery optimum on [0, 13/1000]. The value is unchanged when
    every draw must separately spend exactly one half and use both partition bits. -/
theorem lot2_half {tol : ℝ} (h0 : 0 ≤ tol) (h1 : tol ≤ 13 / 1000) :
    IsLeast (LotVals2 tol (1 / 2)) ((954 - 7800 * tol) / 4060) ∧
    IsLeast (DrawVals2 tol (1 / 2)) ((954 - 7800 * tol) / 4060) := by
  have hm := lot2_member (40 * tol) tol (by linarith) (by linarith) (by linarith)
  have he : 477 / 2030 - 39 / 812 * (40 * tol) = (954 - 7800 * tol) / 4060 := by
    linarith
  rw [he] at hm
  exact least_both2 hm (fun t ht => (lot2_bound ht).2)

/-- From tolerance 13/1000 onwards the lottery attains the joint optimum 21/100. -/
theorem lot2_half_large {tol : ℝ} (h1 : 13 / 1000 ≤ tol) :
    IsLeast (LotVals2 tol (1 / 2)) (21 / 100) ∧
    IsLeast (DrawVals2 tol (1 / 2)) (21 / 100) := by
  have hm := lot2_member (13 / 25) tol (by norm_num) le_rfl (by linarith)
  have he : (477 / 2030 : ℝ) - 39 / 812 * (13 / 25) = 21 / 100 := by norm_num
  rw [he] at hm
  exact least_both2 hm (fun t ht => (lot2_bound ht).1)

/-- The complete tolerance profile of the ten-class exogenous lottery optimum. -/
theorem lot2_profile {tol : ℝ} (h0 : 0 ≤ tol) :
    IsLeast (LotVals2 tol (1 / 2)) (max (21 / 100) ((954 - 7800 * tol) / 4060)) ∧
    IsLeast (DrawVals2 tol (1 / 2)) (max (21 / 100) ((954 - 7800 * tol) / 4060)) := by
  rcases le_total tol (13 / 1000) with h | h
  · have hx : max (21 / 100 : ℝ) ((954 - 7800 * tol) / 4060) =
        (954 - 7800 * tol) / 4060 := max_eq_right (by linarith)
    rw [hx]
    exact lot2_half h0 h
  · have hx : max (21 / 100 : ℝ) ((954 - 7800 * tol) / 4060) = 21 / 100 :=
      max_eq_left (by linarith)
    rw [hx]
    exact lot2_half_large h

/-- At tolerance 1/100 the ten-class exogenous lottery optimum is 219/1015. -/
theorem lot2_hundredth :
    IsLeast (LotVals2 (1 / 100) (1 / 2)) (219 / 1015) ∧
    IsLeast (DrawVals2 (1 / 100) (1 / 2)) (219 / 1015) := by
  have h : IsLeast (LotVals2 (1 / 100) (1 / 2)) ((954 - 7800 * (1 / 100)) / 4060) ∧
      IsLeast (DrawVals2 (1 / 100) (1 / 2)) ((954 - 7800 * (1 / 100)) / 4060) :=
    lot2_half (by norm_num) (by norm_num)
  have he : ((954 : ℝ) - 7800 * (1 / 100)) / 4060 = 219 / 1015 := by norm_num
  rw [he] at h
  exact h

/-- At tolerance 1/100 the exogenous lottery is only 117/20300 above the joint optimum, so
    the one-point separation does not survive combined lottery eligibility. -/
theorem second_lottery_gap : ∃ a l : ℝ,
    IsLeast (JointVals2 (1 / 2)) a ∧ IsLeast (LotVals2 (1 / 100) (1 / 2)) l ∧
    l - a = 117 / 20300 ∧ l - a < 1 / 100 :=
  ⟨21 / 100, 219 / 1015, joint2_half, lot2_hundredth.1, by norm_num, by norm_num⟩

/- Attainment on finite instances with arbitrary alphabets. A policy is a table of real
   numbers holding its review rates, free predictions and reviewed predictions. Valid
   tables form a compact set, and the errors and the expenditure are continuous. The
   alphabet, the observation set, the prior and the observation law are arbitrary. -/

theorem closed_le {E : Type} [TopologicalSpace E] {f g : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) : IsClosed (setOf (fun x => f x ≤ g x)) := by
  have h := isClosed_le hf hg
  exact h

theorem closed_eq {E : Type} [TopologicalSpace E] {f g : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) : IsClosed (setOf (fun x => f x = g x)) := by
  have h := isClosed_eq hf hg
  exact h

theorem closed_all {E J : Type} [TopologicalSpace E] {P : J → E → Prop}
    (h : ∀ j, IsClosed (setOf (P j))) : IsClosed (setOf (fun x => ∀ j, P j x)) := by
  have h1 := isClosed_iInter h
  have h2 : ∀ A : Set E, IsClosed A → (∀ x, x ∈ A ↔ ∀ j, P j x) →
      IsClosed (setOf (fun x => ∀ j, P j x)) := by
    intro A hA he
    have h3 : setOf (fun x => ∀ j, P j x) = A := by
      apply Set.ext
      intro x
      refine Iff.intro ?_ ?_
      · intro hx
        have hx1 : ∀ j, P j x := hx
        exact (he x).mpr hx1
      · intro hx
        have hx1 : ∀ j, P j x := (he x).mp hx
        exact hx1
    rw [h3]
    exact hA
  refine h2 _ h1 ?_
  intro x
  refine Iff.intro ?_ ?_
  · intro hx
    have hx1 : ∀ j, x ∈ setOf (P j) := Set.mem_iInter.mp hx
    exact hx1
  · intro hx
    have hx1 : ∀ j, x ∈ setOf (P j) := hx
    exact Set.mem_iInter.mpr hx1

/-- A conjunction is a conjunction over the two values of a bit. -/
theorem closed_and {E : Type} [TopologicalSpace E] {P Q : E → Prop}
    (hP : IsClosed (setOf P)) (hQ : IsClosed (setOf Q)) :
    IsClosed (setOf (fun x => P x ∧ Q x)) := by
  have h : ∀ j : Bool, IsClosed (setOf (cond j P Q)) := by
    intro j
    cases j
    · exact hQ
    · exact hP
  have h1 : IsClosed (setOf (fun x : E => ∀ j : Bool, (cond j P Q) x)) := closed_all h
  have h2 : setOf (fun x : E => P x ∧ Q x) =
      setOf (fun x : E => ∀ j : Bool, (cond j P Q) x) := by
    apply Set.ext
    intro x
    refine Iff.intro ?_ ?_
    · intro hx
      have hx1 : P x ∧ Q x := hx
      have hx2 : ∀ j : Bool, (cond j P Q) x := by
        intro j
        cases j
        · exact hx1.2
        · exact hx1.1
      exact hx2
    · intro hx
      have hx1 : ∀ j : Bool, (cond j P Q) x := hx
      have hx2 : P x ∧ Q x := ⟨hx1 true, hx1 false⟩
      exact hx2
  rw [h2]
  exact h1

theorem cont_sum {E I : Type} [TopologicalSpace E] [Fintype I] {f : I → E → ℝ}
    (h : ∀ i, Continuous (f i)) : Continuous (fun x => ∑ i : I, f i x) := by
  have hadd : ∀ a c : E → ℝ, Continuous a → Continuous c → Continuous (a + c) := by
    intro a c ha hc
    have h0 := Continuous.add ha hc
    exact h0
  have hzero : Continuous (0 : E → ℝ) := by
    have h0 : Continuous (fun _ : E => (0 : ℝ)) := continuous_const
    exact h0
  have h1 : Continuous (∑ i : I, f i) :=
    Finset.sum_induction f (fun g : E → ℝ => Continuous g) hadd hzero (fun i _ => h i)
  have h2 : (∑ i : I, f i) = fun x => ∑ i : I, f i x :=
    funext (fun x => Finset.sum_apply x Finset.univ f)
  rw [h2] at h1
  exact h1

theorem cont_scale {E : Type} [TopologicalSpace E] (c : ℝ) {f : E → ℝ}
    (hf : Continuous f) : Continuous (fun x => c * f x) := by
  have hc : Continuous (fun _ : E => c) := continuous_const
  have h := Continuous.mul hc hf
  exact h

theorem cont_flip {E : Type} [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f) :
    Continuous (fun x => 1 - f x) := by
  have hc : Continuous (fun _ : E => (1 : ℝ)) := continuous_const
  have h := Continuous.sub hc hf
  exact h

theorem min_point {E : Type} [TopologicalSpace E] {C : Set E} (hC : IsCompact C)
    (hP : ∃ x, x ∈ C) {f : E → ℝ} (hf : Continuous f) :
    ∃ x, x ∈ C ∧ ∀ y, y ∈ C → f x ≤ f y := by
  have hne : C.Nonempty := hP
  obtain ⟨x, hx, hm⟩ := hC.exists_isMinOn hne hf.continuousOn
  exact ⟨x, hx, isMinOn_iff.mp hm⟩

/-- A finite maximum of continuous functions attains its minimum on a nonempty closed
    compact set. The proof minimizes each function over the closed region where it is the
    largest one, and then compares finitely many values. -/
theorem max_attained {E J : Type} [TopologicalSpace E] [Fintype J] {D : E → Prop}
    (hC : IsCompact (setOf D)) (hD : IsClosed (setOf D)) (hP : ∃ x, D x)
    (g : J → E → ℝ) (hg : ∀ j, Continuous (g j))
    (ne : (Finset.univ : Finset J).Nonempty) :
    ∃ x, D x ∧ ∀ y, D y →
      (Finset.univ : Finset J).sup' ne (fun j => g j x) ≤
        (Finset.univ : Finset J).sup' ne (fun j => g j y) := by
  have hle : ∀ (x : E) (j : J),
      g j x ≤ (Finset.univ : Finset J).sup' ne (fun i => g i x) :=
    fun x j => Finset.le_sup' (fun i => g i x) (Finset.mem_univ j)
  have htop : ∀ x : E, ∃ j : J, ∀ i : J, g i x ≤ g j x := by
    intro x
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset J)
      (fun i => g i x) ne
    exact ⟨j, fun i => hj i (Finset.mem_univ i)⟩
  obtain ⟨x0, h0⟩ := hP
  have step : ∀ j : J, ∃ x : E, D x ∧ ∀ y : E, D y → (∀ i : J, g i y ≤ g j y) →
      (Finset.univ : Finset J).sup' ne (fun i => g i x) ≤
        (Finset.univ : Finset J).sup' ne (fun i => g i y) := by
    intro j
    by_cases hn : ∃ x : E, D x ∧ ∀ i : J, g i x ≤ g j x
    · have hA : IsClosed (setOf (fun x : E => D x ∧ ∀ i : J, g i x ≤ g j x)) :=
        closed_and hD (closed_all (fun i => closed_le (hg i) (hg j)))
      have hK : IsCompact (setOf (fun x : E => D x ∧ ∀ i : J, g i x ≤ g j x)) := by
        refine IsCompact.of_isClosed_subset hC hA ?_
        intro x hx
        have hx1 : D x ∧ ∀ i : J, g i x ≤ g j x := hx
        exact hx1.1
      obtain ⟨x, hx, hm⟩ := min_point hK hn (hg j)
      have hx1 : D x ∧ ∀ i : J, g i x ≤ g j x := hx
      refine ⟨x, hx1.1, ?_⟩
      intro y hy hj
      have up : (Finset.univ : Finset J).sup' ne (fun i => g i x) ≤ g j x := by
        apply Finset.sup'_le
        intro i _
        exact hx1.2 i
      have hy0 : D y ∧ ∀ i : J, g i y ≤ g j y := ⟨hy, hj⟩
      have hy1 : y ∈ setOf (fun x : E => D x ∧ ∀ i : J, g i x ≤ g j x) := hy0
      exact le_trans up (le_trans (hm y hy1) (hle y j))
    · exact ⟨x0, h0, fun y hy hj => False.elim (hn ⟨y, hy, hj⟩)⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image (Finset.univ : Finset J)
    (fun j => (Finset.univ : Finset J).sup' ne
      (fun i => g i (Classical.choose (step j)))) ne
  refine ⟨Classical.choose (step c), (Classical.choose_spec (step c)).1, ?_⟩
  intro y hy
  obtain ⟨j, hj⟩ := htop y
  have s1 : (Finset.univ : Finset J).sup' ne
        (fun i => g i (Classical.choose (step c))) ≤
      (Finset.univ : Finset J).sup' ne (fun i => g i (Classical.choose (step j))) :=
    hc j (Finset.mem_univ j)
  have s2 : (Finset.univ : Finset J).sup' ne
        (fun i => g i (Classical.choose (step j))) ≤
      (Finset.univ : Finset J).sup' ne (fun i => g i y) :=
    (Classical.choose_spec (step j)).2 y hy hj
  exact le_trans s1 s2

/- Policy tables. -/

/-- Coordinates of a policy: a review rate for each observation, a free prediction
    probability for each observation and label, and a reviewed prediction probability for
    each observation, bit and label. -/
abbrev Slot (S N : Type) := Sum N (Sum (N × S) (N × (Bool × S)))

noncomputable def tabR {S N : Type} (x : Slot S N → ℝ) (m : N) : ℝ := x (Sum.inl m)

noncomputable def tabF {S N : Type} (x : Slot S N → ℝ) (m : N) (y : S) : ℝ :=
  x (Sum.inr (Sum.inl (m, y)))

noncomputable def tabP {S N : Type} (x : Slot S N → ℝ) (m : N) (z : Bool) (y : S) : ℝ :=
  x (Sum.inr (Sum.inr (m, (z, y))))

/-- The table is a randomized policy: rates lie in [0, 1] and both decoders are kernels. -/
def Valid {S N : Type} [Fintype S] (x : Slot S N → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ m, tabR x m ≤ 1) ∧ (∀ m, ∑ y : S, tabF x m y = 1) ∧
    (∀ m z, ∑ y : S, tabP x m z y = 1)

theorem cont_slot {S N : Type} (i : Slot S N) :
    Continuous (fun x : Slot S N → ℝ => x i) :=
  continuous_apply i

theorem cont_R {S N : Type} (m : N) : Continuous (fun x : Slot S N → ℝ => tabR x m) := by
  have h : Continuous (fun x : Slot S N → ℝ => x (Sum.inl m)) := cont_slot (Sum.inl m)
  exact h

theorem cont_F {S N : Type} (m : N) (y : S) :
    Continuous (fun x : Slot S N → ℝ => tabF x m y) := by
  have h : Continuous (fun x : Slot S N → ℝ => x (Sum.inr (Sum.inl (m, y)))) :=
    cont_slot (Sum.inr (Sum.inl (m, y)))
  exact h

theorem cont_P {S N : Type} (m : N) (z : Bool) (y : S) :
    Continuous (fun x : Slot S N → ℝ => tabP x m z y) := by
  have h : Continuous (fun x : Slot S N → ℝ => x (Sum.inr (Sum.inr (m, (z, y))))) :=
    cont_slot (Sum.inr (Sum.inr (m, (z, y))))
  exact h

theorem valid_le_one {S N : Type} [Fintype S] {x : Slot S N → ℝ} (h : Valid x)
    (i : Slot S N) : x i ≤ 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rcases i with m | i
  · exact h1 m
  · rcases i with i | i
    · obtain ⟨m, y⟩ := i
      have p0 : ∀ a : S, a ∈ (Finset.univ : Finset S) → 0 ≤ tabF x m a :=
        fun a _ => h0 (Sum.inr (Sum.inl (m, a)))
      have p1 : tabF x m y ≤ ∑ a : S, tabF x m a :=
        Finset.single_le_sum p0 (Finset.mem_univ y)
      rw [h2 m] at p1
      exact p1
    · obtain ⟨m, z, y⟩ := i
      have p0 : ∀ a : S, a ∈ (Finset.univ : Finset S) → 0 ≤ tabP x m z a :=
        fun a _ => h0 (Sum.inr (Sum.inr (m, (z, a))))
      have p1 : tabP x m z y ≤ ∑ a : S, tabP x m z a :=
        Finset.single_le_sum p0 (Finset.mem_univ y)
      rw [h3 m z] at p1
      exact p1

theorem valid_closed {S N : Type} [Fintype S] :
    IsClosed (setOf (fun x : Slot S N → ℝ => Valid x)) := by
  have a1 : IsClosed (setOf (fun x : Slot S N → ℝ => ∀ i, 0 ≤ x i)) :=
    closed_all (fun i => closed_le continuous_const (cont_slot i))
  have a2 : IsClosed (setOf (fun x : Slot S N → ℝ => ∀ m, tabR x m ≤ 1)) :=
    closed_all (fun m => closed_le (cont_R m) continuous_const)
  have a3 : IsClosed (setOf (fun x : Slot S N → ℝ => ∀ m, ∑ y : S, tabF x m y = 1)) :=
    closed_all (fun m => closed_eq (cont_sum (fun y => cont_F m y)) continuous_const)
  have a4 : IsClosed (setOf (fun x : Slot S N → ℝ =>
      ∀ m z, ∑ y : S, tabP x m z y = 1)) :=
    closed_all (fun m => closed_all (fun z =>
      closed_eq (cont_sum (fun y => cont_P m z y)) continuous_const))
  have hc0 := closed_and a1 (closed_and a2 (closed_and a3 a4))
  exact hc0

/-- The policy space of a finite alphabet is compact. -/
theorem valid_compact {S N : Type} [Fintype S] :
    IsCompact (setOf (fun x : Slot S N → ℝ => Valid x)) := by
  have hc : IsClosed (setOf (fun x : Slot S N → ℝ => Valid x)) := valid_closed
  have hI : IsCompact (Set.Icc (fun _ : Slot S N => (0 : ℝ)) (fun _ => 1)) :=
    isCompact_Icc
  refine IsCompact.of_isClosed_subset hI hc ?_
  intro x hx
  have hv : Valid x := hx
  have l0 : (fun _ : Slot S N => (0 : ℝ)) ≤ x := hv.1
  have l1 : x ≤ (fun _ : Slot S N => (1 : ℝ)) := valid_le_one hv
  exact Set.mem_Icc.mpr ⟨l0, l1⟩

/-- Conditional error given the label y and the observation m. -/
noncomputable def tabMiss {S N : Type} (b : S → Bool) (x : Slot S N → ℝ) (y : S) (m : N) :
    ℝ :=
  (1 - tabR x m) * (1 - tabF x m y) + tabR x m * (1 - tabP x m (b y) y)

noncomputable def tabClass {S N : Type} [Fintype N] (k : S → N → ℝ) (b : S → Bool)
    (x : Slot S N → ℝ) (y : S) : ℝ :=
  ∑ m : N, k y m * tabMiss b x y m

noncomputable def tabMean {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (b : S → Bool) (x : Slot S N → ℝ) : ℝ :=
  ∑ y : S, w y * tabClass k b x y

noncomputable def tabWorst {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (k : S → N → ℝ) (b : S → Bool)
    (x : Slot S N → ℝ) : ℝ :=
  (Finset.univ : Finset S).sup' ne (tabClass k b x)

noncomputable def tabSpend {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (x : Slot S N → ℝ) : ℝ :=
  ∑ m : N, (∑ y : S, w y * k y m) * tabR x m

/-- Free Bayes error of the instance with prior w and observation law k. -/
noncomputable def tabBayes {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) : ℝ :=
  1 - ∑ m : N, (Finset.univ : Finset S).sup' ne (fun y => w y * k y m)

theorem cont_miss {S N : Type} (b : S → Bool) (y : S) (m : N) :
    Continuous (fun x : Slot S N → ℝ => tabMiss b x y m) := by
  have h : Continuous (fun x : Slot S N → ℝ =>
      (1 - tabR x m) * (1 - tabF x m y) + tabR x m * (1 - tabP x m (b y) y)) := by
    have k1 : Continuous (fun x : Slot S N → ℝ => tabR x m) := cont_R m
    have k2 : Continuous (fun x : Slot S N → ℝ => tabF x m y) := cont_F m y
    have k3 : Continuous (fun x : Slot S N → ℝ => tabP x m (b y) y) := cont_P m (b y) y
    have h1 := Continuous.mul (cont_flip k1) (cont_flip k2)
    have h2 := Continuous.mul k1 (cont_flip k3)
    have h3 := Continuous.add h1 h2
    exact h3
  exact h

theorem cont_class {S N : Type} [Fintype N] (k : S → N → ℝ) (b : S → Bool) (y : S) :
    Continuous (fun x : Slot S N → ℝ => tabClass k b x y) := by
  have h : Continuous (fun x : Slot S N → ℝ => ∑ m : N, k y m * tabMiss b x y m) :=
    cont_sum (fun m => cont_scale (k y m) (cont_miss b y m))
  exact h

theorem cont_mean {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ)
    (b : S → Bool) : Continuous (fun x : Slot S N → ℝ => tabMean w k b x) := by
  have h : Continuous (fun x : Slot S N → ℝ => ∑ y : S, w y * tabClass k b x y) :=
    cont_sum (fun y => cont_scale (w y) (cont_class k b y))
  exact h

theorem cont_spend {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ) :
    Continuous (fun x : Slot S N → ℝ => tabSpend w k x) := by
  have h : Continuous (fun x : Slot S N → ℝ =>
      ∑ m : N, (∑ y : S, w y * k y m) * tabR x m) :=
    cont_sum (fun m => cont_scale (∑ y : S, w y * k y m) (cont_R m))
  exact h

/-- Assemble a table from a router and two decoders. -/
noncomputable def pack {S N : Type} (r : N → ℝ) (f : N → S → ℝ) (g : N → Bool → S → ℝ) :
    Slot S N → ℝ
  | Sum.inl m => r m
  | Sum.inr (Sum.inl q) => f q.1 q.2
  | Sum.inr (Sum.inr q) => g q.1 q.2.1 q.2.2

theorem pack_valid {S N : Type} [Fintype S] {r : N → ℝ} {f : N → S → ℝ}
    {g : N → Bool → S → ℝ} (r0 : ∀ m, 0 ≤ r m) (r1 : ∀ m, r m ≤ 1)
    (f0 : ∀ m y, 0 ≤ f m y) (fS : ∀ m, ∑ y : S, f m y = 1)
    (g0 : ∀ m z y, 0 ≤ g m z y) (gS : ∀ m z, ∑ y : S, g m z y = 1) :
    Valid (pack r f g) := by
  have h0 : ∀ i : Slot S N, 0 ≤ pack r f g i := by
    intro i
    rcases i with m | i
    · exact r0 m
    · rcases i with i | i
      · obtain ⟨m, y⟩ := i
        exact f0 m y
      · obtain ⟨m, z, y⟩ := i
        exact g0 m z y
  exact ⟨h0, r1, fS, gS⟩

/-- Worst-class errors of the policies that satisfy the constraint R. -/
def TabVals {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (k : S → N → ℝ) (b : S → Bool)
    (R : (Slot S N → ℝ) → Prop) : Set ℝ :=
  setOf (fun t => ∃ x : Slot S N → ℝ, Valid x ∧ R x ∧ tabWorst ne k b x = t)

/-- Every feasible closed constraint has an attained minimum worst-class error. -/
theorem tab_least {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (k : S → N → ℝ) (b : S → Bool)
    {R : (Slot S N → ℝ) → Prop} (hR : IsClosed (setOf R))
    (hx : ∃ x : Slot S N → ℝ, Valid x ∧ R x) :
    ∃ t, IsLeast (TabVals ne k b R) t := by
  have hV : IsCompact (setOf (fun x : Slot S N → ℝ => Valid x)) := valid_compact
  have hW : IsClosed (setOf (fun x : Slot S N → ℝ => Valid x)) := valid_closed
  have hD : IsClosed (setOf (fun x : Slot S N → ℝ => Valid x ∧ R x)) := closed_and hW hR
  have hC : IsCompact (setOf (fun x : Slot S N → ℝ => Valid x ∧ R x)) := by
    refine IsCompact.of_isClosed_subset hV hD ?_
    intro x' hx'
    have hx1 : Valid x' ∧ R x' := hx'
    exact hx1.1
  obtain ⟨x, hv, hmin⟩ := max_attained hC hD hx
    (fun (y : S) (x : Slot S N → ℝ) => tabClass k b x y) (fun y => cont_class k b y) ne
  have hv1 : Valid x ∧ R x := hv
  have v2 : Valid x := hv1.1
  have r2 : R x := hv1.2
  have h1 : ∃ x' : Slot S N → ℝ, Valid x' ∧ R x' ∧
      tabWorst ne k b x' = tabWorst ne k b x := ⟨x, v2, r2, rfl⟩
  refine ⟨tabWorst ne k b x, ⟨h1, ?_⟩⟩
  intro t ht
  have h2 : ∃ x' : Slot S N → ℝ, Valid x' ∧ R x' ∧ tabWorst ne k b x' = t := ht
  obtain ⟨x', v3, r3, he⟩ := h2
  rw [← he]
  have h3 : Valid x' ∧ R x' := ⟨v3, r3⟩
  exact hmin x' h3

/-- Constant review at rate c under the safeguard. The case c = 1 is full review. -/
def ConstR {S N : Type} [Fintype S] [Fintype N] (ne : (Finset.univ : Finset S).Nonempty)
    (w : S → ℝ) (k : S → N → ℝ) (b : S → Bool) (c : ℝ) (x : Slot S N → ℝ) : Prop :=
  (∀ m, tabR x m = c) ∧ tabMean w k b x ≤ tabBayes ne w k

/-- The safeguard together with expenditure at most c. -/
def BudgetR {S N : Type} [Fintype S] [Fintype N] (ne : (Finset.univ : Finset S).Nonempty)
    (w : S → ℝ) (k : S → N → ℝ) (b : S → Bool) (c : ℝ) (x : Slot S N → ℝ) : Prop :=
  tabMean w k b x ≤ tabBayes ne w k ∧ tabSpend w k x ≤ c

theorem const_closed {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) (b : S → Bool)
    (c : ℝ) : IsClosed (setOf (ConstR ne w k b c)) := by
  have a1 : IsClosed (setOf (fun x : Slot S N → ℝ => ∀ m, tabR x m = c)) :=
    closed_all (fun m => closed_eq (cont_R m) continuous_const)
  have a2 : IsClosed (setOf (fun x : Slot S N → ℝ =>
      tabMean w k b x ≤ tabBayes ne w k)) :=
    closed_le (cont_mean w k b) continuous_const
  have h := closed_and a1 a2
  exact h

theorem budget_closed {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) (b : S → Bool)
    (c : ℝ) : IsClosed (setOf (BudgetR ne w k b c)) := by
  have a1 : IsClosed (setOf (fun x : Slot S N → ℝ =>
      tabMean w k b x ≤ tabBayes ne w k)) :=
    closed_le (cont_mean w k b) continuous_const
  have a2 : IsClosed (setOf (fun x : Slot S N → ℝ => tabSpend w k x ≤ c)) :=
    closed_le (cont_spend w k) continuous_const
  have h := closed_and a1 a2
  exact h

/- Feasibility: a free Bayes decoder that ignores the bit meets the safeguard at every
   review rate. -/

theorem bayes_mean {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1)
    (b : S → Bool) (x : Slot S N → ℝ) (A : N → S)
    (hm : ∀ y m, tabMiss b x y m = 1 - twoPt (A m) (A m) 1 0 y) :
    tabMean w k b x = 1 - ∑ m : N, w (A m) * k (A m) m := by
  have h1 : ∀ y : S, w y * tabClass k b x y +
      ∑ m : N, twoPt (A m) (A m) 1 0 y * (w y * k y m) = w y := by
    intro y
    have e1 : w y * tabClass k b x y = ∑ m : N, w y * (k y m * tabMiss b x y m) := by
      unfold tabClass
      rw [Finset.mul_sum]
    have e2 : ∀ m : N, w y * (k y m * tabMiss b x y m) +
        twoPt (A m) (A m) 1 0 y * (w y * k y m) = w y * k y m := by
      intro m
      rw [hm y m]
      linarith
    have e3 : ∑ m : N, w y * k y m = w y := by
      rw [← Finset.mul_sum, hk y, mul_one]
    have e4 : ∑ m : N, (w y * (k y m * tabMiss b x y m) +
        twoPt (A m) (A m) 1 0 y * (w y * k y m)) = ∑ m : N, w y * k y m :=
      Finset.sum_congr rfl (fun m _ => e2 m)
    rw [e1, ← Finset.sum_add_distrib]
    exact e4.trans e3
  have h2 : ∑ y : S, w y * tabClass k b x y +
      ∑ y : S, ∑ m : N, twoPt (A m) (A m) 1 0 y * (w y * k y m) = 1 := by
    have e : ∑ y : S, (w y * tabClass k b x y +
        ∑ m : N, twoPt (A m) (A m) 1 0 y * (w y * k y m)) = ∑ y : S, w y :=
      Finset.sum_congr rfl (fun y _ => h1 y)
    rw [← Finset.sum_add_distrib]
    exact e.trans hw
  have h3 : ∑ y : S, ∑ m : N, twoPt (A m) (A m) 1 0 y * (w y * k y m) =
      ∑ m : N, ∑ y : S, twoPt (A m) (A m) 1 0 y * (w y * k y m) := Finset.sum_comm
  have h4 : ∀ m : N, ∑ y : S, twoPt (A m) (A m) 1 0 y * (w y * k y m) =
      w (A m) * k (A m) m := by
    intro m
    have e : ∑ y : S, twoPt (A m) (A m) 1 0 y * (w y * k y m) =
        1 * (w (A m) * k (A m) m) + 0 * (w (A m) * k (A m) m) :=
      twoPt_sum (A m) (A m) 1 0 (fun y => w y * k y m)
    rw [e]
    linarith
  have h5 : ∑ m : N, ∑ y : S, twoPt (A m) (A m) 1 0 y * (w y * k y m) =
      ∑ m : N, w (A m) * k (A m) m := Finset.sum_congr rfl (fun m _ => h4 m)
  have h6 : tabMean w k b x = ∑ y : S, w y * tabClass k b x y := rfl
  rw [h6]
  linarith

theorem bayes_table {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) (b : S → Bool) (r : N → ℝ)
    (r0 : ∀ m, 0 ≤ r m) (r1 : ∀ m, r m ≤ 1) :
    ∃ x : Slot S N → ℝ, Valid x ∧ (∀ m, tabR x m = r m) ∧
      tabMean w k b x = tabBayes ne w k := by
  have h : ∀ m : N, ∃ a : S,
      (Finset.univ : Finset S).sup' ne (fun y => w y * k y m) = w a * k a m := by
    intro m
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset S)
      (fun y => w y * k y m) ne
    refine ⟨a, le_antisymm ?_ ?_⟩
    · apply Finset.sup'_le
      intro y hy
      exact ha y hy
    · exact Finset.le_sup' (fun y => w y * k y m) (Finset.mem_univ a)
  have hA0 : ∃ A : N → S, ∀ m : N,
      (Finset.univ : Finset S).sup' ne (fun y => w y * k y m) = w (A m) * k (A m) m :=
    ⟨fun m => Classical.choose (h m), fun m => Classical.choose_spec (h m)⟩
  obtain ⟨A, hA⟩ := hA0
  have f0 : ∀ (m : N) (y : S), 0 ≤ twoPt (A m) (A m) 1 0 y :=
    fun m y => twoPt_nonneg (A m) (A m) zero_le_one le_rfl y
  have fS : ∀ m : N, ∑ y : S, twoPt (A m) (A m) 1 0 y = 1 :=
    fun m => (twoPt_total (A m) (A m) 1 0).trans (add_zero 1)
  have hv : Valid (pack r (fun m => twoPt (A m) (A m) 1 0)
      (fun m _ => twoPt (A m) (A m) 1 0)) :=
    pack_valid r0 r1 f0 fS (fun m _ y => f0 m y) (fun m _ => fS m)
  have hm : ∀ (y : S) (m : N), tabMiss b (pack r (fun m => twoPt (A m) (A m) 1 0)
      (fun m _ => twoPt (A m) (A m) 1 0)) y m = 1 - twoPt (A m) (A m) 1 0 y := by
    intro y m
    change (1 - r m) * (1 - twoPt (A m) (A m) 1 0 y) +
      r m * (1 - twoPt (A m) (A m) 1 0 y) = 1 - twoPt (A m) (A m) 1 0 y
    linarith
  have h1 := bayes_mean w k hw hk b (pack r (fun m => twoPt (A m) (A m) 1 0)
      (fun m _ => twoPt (A m) (A m) 1 0)) A hm
  have h2 : ∑ m : N, (Finset.univ : Finset S).sup' ne (fun y => w y * k y m) =
      ∑ m : N, w (A m) * k (A m) m := Finset.sum_congr rfl (fun m _ => hA m)
  have h3 : tabBayes ne w k = 1 - ∑ m : N, w (A m) * k (A m) m := by
    unfold tabBayes
    rw [h2]
  exact ⟨pack r (fun m => twoPt (A m) (A m) 1 0) (fun m _ => twoPt (A m) (A m) 1 0),
    hv, fun _ => rfl, h1.trans h3.symm⟩

/-- For a fixed partition the constant-review optimum exists. At c = 1 this is F(b). -/
theorem const_least {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) (c : ℝ) (c0 : 0 ≤ c)
    (c1 : c ≤ 1) (b : S → Bool) :
    ∃ t, IsLeast (TabVals ne k b (ConstR ne w k b c)) t := by
  obtain ⟨x, hv, hr, hm⟩ :=
    bayes_table ne w k hw hk b (fun _ => c) (fun _ => c0) (fun _ => c1)
  have hr0 : ∀ m, tabR x m = c := hr
  have hq : ConstR ne w k b c x := ⟨hr0, le_of_eq hm⟩
  exact tab_least ne k b (const_closed ne w k b c) ⟨x, hv, hq⟩

/-- For a fixed partition the budgeted optimum exists at every nonnegative budget. -/
theorem budget_least {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) (c : ℝ) (c0 : 0 ≤ c)
    (b : S → Bool) :
    ∃ t, IsLeast (TabVals ne k b (BudgetR ne w k b c)) t := by
  obtain ⟨x, hv, hr, hm⟩ :=
    bayes_table ne w k hw hk b (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
  have hr0 : ∀ m, tabR x m = 0 := hr
  have hs : tabSpend w k x = 0 := by
    unfold tabSpend
    apply Finset.sum_eq_zero
    intro m _
    rw [hr0 m, mul_zero]
  have hq : BudgetR ne w k b c x := ⟨le_of_eq hm, le_trans (le_of_eq hs) c0⟩
  exact tab_least ne k b (budget_closed ne w k b c) ⟨x, hv, hq⟩

/- Minimization over finitely many partitions. -/

theorem pick_least {B : Type} [Fintype B] (Q : B → Prop) (V : B → Set ℝ)
    (hV : ∀ b, ∃ t, IsLeast (V b) t) (hQ : ∃ b, Q b) :
    ∃ t, IsLeast (setOf (fun t : ℝ => ∃ b, Q b ∧ t ∈ V b)) t := by
  obtain ⟨b0, h0⟩ := hQ
  obtain ⟨t0, ht0⟩ := hV b0
  have h : ∀ b, ∃ T : ℝ, (∃ a, Q a ∧ T ∈ V a) ∧ ∀ t, Q b → t ∈ V b → T ≤ t := by
    intro b
    by_cases hb : Q b
    · obtain ⟨t1, ht1⟩ := hV b
      exact ⟨t1, ⟨b, hb, ht1.1⟩, fun t _ ht => ht1.2 ht⟩
    · exact ⟨t0, ⟨b0, h0, ht0.1⟩, fun t hq _ => absurd hq hb⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image (Finset.univ : Finset B)
    (fun b => Classical.choose (h b)) ⟨b0, Finset.mem_univ b0⟩
  have s1 : ∃ a, Q a ∧ Classical.choose (h c) ∈ V a := (Classical.choose_spec (h c)).1
  refine ⟨Classical.choose (h c), ⟨s1, ?_⟩⟩
  intro t ht
  have ht1 : ∃ a, Q a ∧ t ∈ V a := ht
  obtain ⟨a, ha, hta⟩ := ht1
  have s2 : Classical.choose (h c) ≤ Classical.choose (h a) := hc a (Finset.mem_univ a)
  have s3 : Classical.choose (h a) ≤ t := (Classical.choose_spec (h a)).2 t ha hta
  exact le_trans s2 s3

theorem all_least {B : Type} [Fintype B] (b0 : B) (V : B → Set ℝ)
    (hV : ∀ b, ∃ t, IsLeast (V b) t) :
    ∃ t, IsLeast (setOf (fun t : ℝ => ∃ b, t ∈ V b)) t := by
  obtain ⟨t, ht⟩ := pick_least (fun _ : B => True) V hV ⟨b0, trivial⟩
  have h1 : ∃ b, True ∧ t ∈ V b := ht.1
  obtain ⟨b, _, hb⟩ := h1
  have h2 : ∃ b, t ∈ V b := ⟨b, hb⟩
  refine ⟨t, ⟨h2, ?_⟩⟩
  intro s hs
  have h3 : ∃ b, s ∈ V b := hs
  obtain ⟨c, hc⟩ := h3
  have h4 : ∃ b, True ∧ s ∈ V b := ⟨c, trivial, hc⟩
  have h5 : s ∈ setOf (fun t : ℝ => ∃ b, True ∧ t ∈ V b) := h4
  exact ht.2 h5

/-- Safeguarded full-review errors over all partitions of the instance. -/
def StarG {S N : Type} [Fintype S] [Fintype N] (ne : (Finset.univ : Finset S).Nonempty)
    (w : S → ℝ) (k : S → N → ℝ) : Set ℝ :=
  setOf (fun t => ∃ b : S → Bool, t ∈ TabVals ne k b (ConstR ne w k b 1))

/-- The attained minimum F(b) is within tolerance of the attained minimum F*. -/
def NearG {S N : Type} [Fintype S] [Fintype N] (ne : (Finset.univ : Finset S).Nonempty)
    (w : S → ℝ) (k : S → N → ℝ) (tol : ℝ) (b : S → Bool) : Prop :=
  ∃ best t : ℝ, IsLeast (StarG ne w k) best ∧
    IsLeast (TabVals ne k b (ConstR ne w k b 1)) t ∧ t ≤ best + tol

/-- Attainment on every finite instance with a normalized prior and observation law. In
    order: F(b) for each partition, F*, the joint optimum A(c), the restricted optimum
    AR(c) over partitions within tolerance, and the constant-routing optimum J(c). -/
theorem finite_attainment {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) {tol c : ℝ}
    (htol : 0 ≤ tol) (c0 : 0 ≤ c) :
    (∀ b : S → Bool, ∃ t, IsLeast (TabVals ne k b (ConstR ne w k b 1)) t) ∧
    (∃ t, IsLeast (StarG ne w k) t) ∧
    (∃ t, IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool,
      t ∈ TabVals ne k b (BudgetR ne w k b c))) t) ∧
    (∃ t, IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, NearG ne w k tol b ∧
      t ∈ TabVals ne k b (BudgetR ne w k b c))) t) ∧
    (c ≤ 1 → ∃ t, IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool,
      t ∈ TabVals ne k b (ConstR ne w k b c))) t) := by
  have f1 : ∀ b : S → Bool, ∃ t, IsLeast (TabVals ne k b (ConstR ne w k b 1)) t :=
    fun b => const_least ne w k hw hk 1 zero_le_one le_rfl b
  have f2 : ∃ t, IsLeast (StarG ne w k) t :=
    all_least (fun _ : S => false) (fun b => TabVals ne k b (ConstR ne w k b 1)) f1
  obtain ⟨best, hb⟩ := f2
  have hn : ∃ b : S → Bool, NearG ne w k tol b := by
    have h1 : ∃ b : S → Bool, best ∈ TabVals ne k b (ConstR ne w k b 1) := hb.1
    obtain ⟨b, hbm⟩ := h1
    have h2 : ∀ t, t ∈ TabVals ne k b (ConstR ne w k b 1) → best ≤ t := by
      intro t ht
      have h3 : ∃ b' : S → Bool, t ∈ TabVals ne k b' (ConstR ne w k b' 1) := ⟨b, ht⟩
      have h4 : t ∈ StarG ne w k := h3
      exact hb.2 h4
    have h5 : IsLeast (TabVals ne k b (ConstR ne w k b 1)) best := ⟨hbm, h2⟩
    have h6 : best ≤ best + tol := by linarith
    exact ⟨b, best, best, hb, h5, h6⟩
  refine ⟨f1, ⟨best, hb⟩, ?_, ?_, ?_⟩
  · exact all_least (fun _ : S => false) (fun b => TabVals ne k b (BudgetR ne w k b c))
      (fun b => budget_least ne w k hw hk c c0 b)
  · exact pick_least (fun b => NearG ne w k tol b)
      (fun b => TabVals ne k b (BudgetR ne w k b c))
      (fun b => budget_least ne w k hw hk c c0 b) hn
  · intro c1
    exact all_least (fun _ : S => false) (fun b => TabVals ne k b (ConstR ne w k b c))
      (fun b => const_least ne w k hw hk c c0 c1 b)

/- The eight-class instance: F(b) is attained for every partition, and eligibility is
   the threshold condition on F(b). -/

theorem label_ne : (Finset.univ : Finset Label).Nonempty := Finset.univ_nonempty

noncomputable def tabPol (x : Slot Label Obs → ℝ) (h : Valid x) : Policy :=
  Policy.mk (tabR x) (tabF x) (tabP x) (fun m => h.1 (Sum.inl m)) h.2.1
    (fun m y => h.1 (Sum.inr (Sum.inl (m, y)))) h.2.2.1
    (fun m z y => h.1 (Sum.inr (Sum.inr (m, (z, y))))) h.2.2.2

theorem full_vals_eq (b : Label → Bool) :
    FullVals b = TabVals label_ne K b
      (ConstR label_ne (fun _ : Label => (1 / 8 : ℝ)) K b 1) := by
  apply Set.ext
  intro t
  refine Iff.intro ?_ ?_
  · intro ht
    have h : ∃ p : Policy, (∀ m, p.r m = 1) ∧ Safe b p ∧ worstErr b p = t := ht
    obtain ⟨p, hr, hs, hw⟩ := h
    have hv : Valid (pack p.r p.free p.paid) :=
      pack_valid p.r0 p.r1 p.free0 p.freeS p.paid0 p.paidS
    have hq : ConstR label_ne (fun _ : Label => (1 / 8 : ℝ)) K b 1
        (pack p.r p.free p.paid) := ⟨hr, hs⟩
    have h1 : ∃ x : Slot Label Obs → ℝ, Valid x ∧
        ConstR label_ne (fun _ : Label => (1 / 8 : ℝ)) K b 1 x ∧
        tabWorst label_ne K b x = t := ⟨pack p.r p.free p.paid, hv, hq, hw⟩
    exact h1
  · intro ht
    have h : ∃ x : Slot Label Obs → ℝ, Valid x ∧
        ConstR label_ne (fun _ : Label => (1 / 8 : ℝ)) K b 1 x ∧
        tabWorst label_ne K b x = t := ht
    obtain ⟨x, hv, hq, hw⟩ := h
    have hs : Safe b (tabPol x hv) := hq.2
    have h1 : ∃ p : Policy, (∀ m, p.r m = 1) ∧ Safe b p ∧ worstErr b p = t :=
      ⟨tabPol x hv, hq.1, hs, hw⟩
    exact h1

/-- Every eight-class partition has an attained safeguarded full-review minimum. -/
theorem full_attained (b : Label → Bool) : ∃ t, IsLeast (FullVals b) t := by
  rw [full_vals_eq b]
  exact const_least label_ne (fun _ : Label => (1 / 8 : ℝ)) K eighth_sum row_sum 1
    zero_le_one le_rfl b

/-- F(b) for the eight-class instance. -/
noncomputable def optFull (b : Label → Bool) : ℝ := Classical.choose (full_attained b)

theorem optFull_spec (b : Label → Bool) : IsLeast (FullVals b) (optFull b) :=
  Classical.choose_spec (full_attained b)

theorem optFull_ge (b : Label → Bool) : 1 / 8 ≤ optFull b := by
  have h0 : ∃ b' : Label → Bool, optFull b ∈ FullVals b' := ⟨b, (optFull_spec b).1⟩
  have h1 : optFull b ∈ FullAll := h0
  exact full_optimum.2 h1

/-- F* = min over b of F(b) = 1/8. -/
theorem optFull_star :
    IsLeast (setOf (fun t : ℝ => ∃ b : Label → Bool, optFull b = t)) (1 / 8) := by
  have h0 : ∃ b : Label → Bool, (1 / 8 : ℝ) ∈ FullVals b := full_optimum.1
  obtain ⟨b, hb⟩ := h0
  have h1 : ∃ b : Label → Bool, optFull b = 1 / 8 :=
    ⟨b, le_antisymm ((optFull_spec b).2 hb) (optFull_ge b)⟩
  refine ⟨h1, ?_⟩
  intro t ht
  have h2 : ∃ b : Label → Bool, optFull b = t := ht
  obtain ⟨c, hc⟩ := h2
  rw [← hc]
  exact optFull_ge c

/-- F(b) is either the optimum 1/8 or at least 3/20. -/
theorem optFull_gap (b : Label → Bool) : optFull b = 1 / 8 ∨ 3 / 20 ≤ optFull b := by
  have h : ∃ p : Policy, (∀ m, p.r m = 1) ∧ Safe b p ∧ worstErr b p = optFull b :=
    (optFull_spec b).1
  obtain ⟨p, hr, _, hw⟩ := h
  rcases full_gap b p hr with h1 | h1
  · exact Or.inl (le_antisymm ((optFull_spec b).2 (full_member h1.2)) (optFull_ge b))
  · exact Or.inr (le_trans h1 (le_of_eq hw))

/-- Eligibility is exactly the threshold condition F(b) ≤ F* + tol. -/
theorem eligible_def {tol best : ℝ} (hb : IsLeast FullAll best) (b : Label → Bool) :
    Eligible tol b ↔ optFull b ≤ best + tol := by
  refine Iff.intro ?_ ?_
  · intro h
    obtain ⟨best', hb', t, ht, hle⟩ := h
    have h1 : best' ≤ best := hb'.2 hb.1
    have h2 : optFull b ≤ t := (optFull_spec b).2 ht
    linarith
  · intro h
    exact ⟨best, hb, optFull b, (optFull_spec b).1, h⟩

/- The same statements for the ten-class instance. -/

noncomputable def tabPol2 (x : Slot Label2 Obs2 → ℝ) (h : Valid x) : Policy2 :=
  Policy2.mk (tabR x) (tabF x) (tabP x) (fun m => h.1 (Sum.inl m)) h.2.1
    (fun m y => h.1 (Sum.inr (Sum.inl (m, y)))) h.2.2.1
    (fun m z y => h.1 (Sum.inr (Sum.inr (m, (z, y))))) h.2.2.2

theorem full2_vals_eq (b : Label2 → Bool) :
    FullVals2 b = TabVals univ2_ne K2 b (ConstR univ2_ne prior2 K2 b 1) := by
  apply Set.ext
  intro t
  refine Iff.intro ?_ ?_
  · intro ht
    have h : ∃ p : Policy2, (∀ m, p.r m = 1) ∧ Safe2 b p ∧ worstErr2 b p = t := ht
    obtain ⟨p, hr, hs, hw⟩ := h
    have hv : Valid (pack p.r p.free p.paid) :=
      pack_valid p.r0 p.r1 p.free0 p.freeS p.paid0 p.paidS
    have hq : ConstR univ2_ne prior2 K2 b 1 (pack p.r p.free p.paid) := ⟨hr, hs⟩
    have h1 : ∃ x : Slot Label2 Obs2 → ℝ, Valid x ∧ ConstR univ2_ne prior2 K2 b 1 x ∧
        tabWorst univ2_ne K2 b x = t := ⟨pack p.r p.free p.paid, hv, hq, hw⟩
    exact h1
  · intro ht
    have h : ∃ x : Slot Label2 Obs2 → ℝ, Valid x ∧ ConstR univ2_ne prior2 K2 b 1 x ∧
        tabWorst univ2_ne K2 b x = t := ht
    obtain ⟨x, hv, hq, hw⟩ := h
    have hs : Safe2 b (tabPol2 x hv) := hq.2
    have h1 : ∃ p : Policy2, (∀ m, p.r m = 1) ∧ Safe2 b p ∧ worstErr2 b p = t :=
      ⟨tabPol2 x hv, hq.1, hs, hw⟩
    exact h1

/-- Every ten-class partition has an attained safeguarded full-review minimum. -/
theorem full2_attained (b : Label2 → Bool) : ∃ t, IsLeast (FullVals2 b) t := by
  rw [full2_vals_eq b]
  exact const_least univ2_ne prior2 K2 prior2_sum row_sum2 1 zero_le_one le_rfl b

/-- F(b) for the ten-class instance. -/
noncomputable def optFull2 (b : Label2 → Bool) : ℝ := Classical.choose (full2_attained b)

theorem optFull2_spec (b : Label2 → Bool) : IsLeast (FullVals2 b) (optFull2 b) :=
  Classical.choose_spec (full2_attained b)

theorem optFull2_ge (b : Label2 → Bool) : 1 / 8 ≤ optFull2 b := by
  have h0 : ∃ b' : Label2 → Bool, optFull2 b ∈ FullVals2 b' := ⟨b, (optFull2_spec b).1⟩
  have h1 : optFull2 b ∈ FullAll2 := h0
  exact full2_optimum.2 h1

/-- F* = min over b of F(b) = 1/8 on the ten-class instance. -/
theorem optFull2_star :
    IsLeast (setOf (fun t : ℝ => ∃ b : Label2 → Bool, optFull2 b = t)) (1 / 8) := by
  have h0 : ∃ b : Label2 → Bool, (1 / 8 : ℝ) ∈ FullVals2 b := full2_optimum.1
  obtain ⟨b, hb⟩ := h0
  have h1 : ∃ b : Label2 → Bool, optFull2 b = 1 / 8 :=
    ⟨b, le_antisymm ((optFull2_spec b).2 hb) (optFull2_ge b)⟩
  refine ⟨h1, ?_⟩
  intro t ht
  have h2 : ∃ b : Label2 → Bool, optFull2 b = t := ht
  obtain ⟨c, hc⟩ := h2
  rw [← hc]
  exact optFull2_ge c

/-- Ten-class eligibility is exactly the threshold condition F(b) ≤ F* + tol. -/
theorem eligible2_def {tol best : ℝ} (hb : IsLeast FullAll2 best) (b : Label2 → Bool) :
    Eligible2 tol b ↔ optFull2 b ≤ best + tol := by
  refine Iff.intro ?_ ?_
  · intro h
    obtain ⟨best', hb', t, ht, hle⟩ := h
    have h1 : best' ≤ best := hb'.2 hb.1
    have h2 : optFull2 b ≤ t := (optFull2_spec b).2 ht
    linarith
  · intro h
    exact ⟨best, hb, optFull2 b, (optFull2_spec b).1, h⟩

end PairReview

namespace PairReview

/- Attainment for disclosed lotteries and for minimum purchase rates on finite instances
   with arbitrary alphabets. A lottery problem is encoded by one real table that holds the
   joint masses of partition, label and observation, the budgeted policy of every draw and
   the full-review policy of every draw. No indexed theorem is used. -/

theorem least_le {A : Set ℝ} {t s : ℝ} (h : IsLeast A t) (hs : s ∈ A) : t ≤ s := h.2 hs

theorem least_mk {A : Set ℝ} {t : ℝ} (h1 : t ∈ A) (h2 : ∀ s, s ∈ A → t ≤ s) :
    IsLeast A t := And.intro h1 (fun s hs => h2 s hs)

theorem cont_fix {E : Type} [TopologicalSpace E] (c : ℝ) :
    Continuous (fun _ : E => c) := continuous_const

theorem cont_mul {E : Type} [TopologicalSpace E] {f g : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun x => f x * g x) := by
  have h := hf.mul hg
  exact h

theorem cont_coord {I : Type} (i : I) : Continuous (fun x : I → ℝ => x i) :=
  continuous_apply i

theorem cont_family {E I : Type} [TopologicalSpace E] {g : E → I → ℝ}
    (h : ∀ i, Continuous (fun x => g x i)) {F : (I → ℝ) → ℝ} (hF : Continuous F) :
    Continuous (fun x => F (g x)) := by
  have hg : Continuous g := continuous_pi h
  have hc := hF.comp hg
  exact hc

/-- A closed set of real tables with coordinatewise bounds is compact. -/
theorem box_compact {I : Type} {D : (I → ℝ) → Prop} (ub : I → ℝ)
    (hD : IsClosed (setOf D)) (h : ∀ x, D x → ∀ i, 0 ≤ x i ∧ x i ≤ ub i) :
    IsCompact (setOf D) := by
  have hbox : IsCompact (Set.Icc (fun _ : I => (0 : ℝ)) ub) := isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox hD ?_
  intro x hx
  have hx' : D x := hx
  exact Set.mem_Icc.mpr ⟨fun i => (h x hx' i).1, fun i => (h x hx' i).2⟩

theorem term_le_total {I : Type} [Fintype I] [DecidableEq I] (f : I → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (a : I) : f a ≤ ∑ i : I, f i := by
  have e := twoPt_sum a a (1 : ℝ) 0 f
  have l : ∑ i : I, twoPt a a (1 : ℝ) 0 i * f i ≤ ∑ i : I, f i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    show twoPt a a (1 : ℝ) 0 i * f i ≤ f i
    have hb : twoPt a a (1 : ℝ) 0 i ≤ 1 := by
      unfold twoPt
      split <;> norm_num
    have hc := mul_le_mul_of_nonneg_right hb (h0 i)
    linarith
  linarith

theorem cancel_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 1 / a * (a * x) = x := by
  have h : a ≠ 0 := ha.ne'
  have h1 : 1 / a * a = 1 := (eq_div_iff h).mp rfl
  rw [← mul_assoc, h1, one_mul]

/-- Validity of a continuously varying policy table is a closed condition. -/
theorem valid_fam_closed {E S N : Type} [TopologicalSpace E] [Fintype S]
    {T : E → Slot S N → ℝ} (hT : ∀ i, Continuous (fun x => T x i)) :
    IsClosed (setOf (fun x => Valid (T x))) := by
  have hR : ∀ m : N, Continuous (fun x : E => tabR (T x) m) := fun m => hT (Sum.inl m)
  have hF : ∀ (m : N) (y : S), Continuous (fun x : E => tabF (T x) m y) :=
    fun m y => hT (Sum.inr (Sum.inl (m, y)))
  have hP : ∀ (m : N) (z : Bool) (y : S), Continuous (fun x : E => tabP (T x) m z y) :=
    fun m z y => hT (Sum.inr (Sum.inr (m, (z, y))))
  have h1 : IsClosed (setOf (fun x : E => ∀ i : Slot S N, 0 ≤ T x i)) :=
    closed_all (P := fun (i : Slot S N) (x : E) => 0 ≤ T x i)
      (fun i => closed_le (cont_fix 0) (hT i))
  have h2 : IsClosed (setOf (fun x : E => ∀ m : N, tabR (T x) m ≤ 1)) :=
    closed_all (P := fun (m : N) (x : E) => tabR (T x) m ≤ 1)
      (fun m => closed_le (hR m) (cont_fix 1))
  have h3 : IsClosed (setOf (fun x : E => ∀ m : N, ∑ y : S, tabF (T x) m y = 1)) :=
    closed_all (P := fun (m : N) (x : E) => ∑ y : S, tabF (T x) m y = 1)
      (fun m => closed_eq
        (cont_sum (f := fun (y : S) (x : E) => tabF (T x) m y) (fun y => hF m y))
        (cont_fix 1))
  have h4 : IsClosed (setOf (fun x : E => ∀ (m : N) (z : Bool),
      ∑ y : S, tabP (T x) m z y = 1)) :=
    closed_all (P := fun (m : N) (x : E) => ∀ z : Bool, ∑ y : S, tabP (T x) m z y = 1)
      (fun m => closed_all (P := fun (z : Bool) (x : E) => ∑ y : S, tabP (T x) m z y = 1)
        (fun z => closed_eq
          (cont_sum (f := fun (y : S) (x : E) => tabP (T x) m z y) (fun y => hP m z y))
          (cont_fix 1)))
  have h := closed_and h1 (closed_and h2 (closed_and h3 h4))
  exact h

/- Lotteries on an arbitrary finite instance. -/

/-- Joint masses of the drawn partition, the label and the observation. -/
abbrev JointG (S N : Type) := (S → Bool) → S → N → ℝ

/-- One policy table for every disclosed partition. -/
abbrev FamG (S N : Type) := (S → Bool) → Slot S N → ℝ

/-- The joint masses are nonnegative and keep the prescribed law of label and
    observation. -/
def LawG {S N : Type} [Fintype S] [DecidableEq S] (w : S → ℝ) (k : S → N → ℝ)
    (q : JointG S N) : Prop :=
  (∀ b y m, 0 ≤ q b y m) ∧ (∀ y m, ∑ b : S → Bool, q b y m = w y * k y m)

/-- Probability of drawing the partition b. -/
noncomputable def wtG {S N : Type} [Fintype S] [Fintype N] (q : JointG S N)
    (b : S → Bool) : ℝ :=
  ∑ y : S, ∑ m : N, q b y m

/-- Joint independence of the partition from the label and the observation. -/
def IndAllG {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ)
    (q : JointG S N) : Prop :=
  ∀ b y m, q b y m = wtG q b * (w y * k y m)

/-- Independence of the partition from the observation alone. -/
def IndObsG {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ)
    (q : JointG S N) : Prop :=
  ∀ b m, ∑ y : S, q b y m = wtG q b * ∑ y : S, w y * k y m

/-- Combined error given the label y, computed under the joint law. -/
noncomputable def classG {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (q : JointG S N) (p : FamG S N) (y : S) : ℝ :=
  1 / w y * ∑ b : S → Bool, ∑ m : N, q b y m * tabMiss b (p b) y m

noncomputable def meanG {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (q : JointG S N) (p : FamG S N) : ℝ :=
  ∑ y : S, w y * classG w q p y

/-- The maximum is taken after class errors are combined across draws. -/
noncomputable def worstG {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (q : JointG S N)
    (p : FamG S N) : ℝ :=
  (Finset.univ : Finset S).sup' ne (classG w q p)

noncomputable def spendG {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (q : JointG S N) (p : FamG S N) : ℝ :=
  ∑ b : S → Bool, ∑ m : N, (∑ y : S, q b y m) * tabR (p b) m

/-- Some full-review policy under the same joint law is within tolerance of F*. -/
def LotNearG {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) (tol : ℝ)
    (q : JointG S N) : Prop :=
  ∃ best : ℝ, IsLeast (StarG ne w k) best ∧ ∃ f : FamG S N, (∀ b, Valid (f b)) ∧
    (∀ b m, tabR (f b) m = 1) ∧ meanG w q f ≤ tabBayes ne w k ∧
    worstG ne w q f ≤ best + tol

/-- Combined worst-class errors of eligible lotteries with combined budget c. -/
def LotG {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (Ind : JointG S N → Prop) (tol c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (q : JointG S N) (p : FamG S N), LawG w k q ∧ Ind q ∧
    LotNearG ne w k tol q ∧ (∀ b, Valid (p b)) ∧ meanG w q p ≤ tabBayes ne w k ∧
    spendG q p ≤ c ∧ worstG ne w q p = t)

theorem classG_le {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (q : JointG S N) (p : FamG S N)
    (y : S) : classG w q p y ≤ worstG ne w q p := by
  unfold worstG
  exact Finset.le_sup' (classG w q p) (Finset.mem_univ y)

theorem worstG_le {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) {w : S → ℝ} {q : JointG S N} {p : FamG S N}
    {t : ℝ} (h : ∀ y, classG w q p y ≤ t) : worstG ne w q p ≤ t := by
  unfold worstG
  exact Finset.sup'_le ne (classG w q p) (fun y _ => h y)

theorem tabClass_le {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (k : S → N → ℝ) (b : S → Bool)
    (x : Slot S N → ℝ) (y : S) : tabClass k b x y ≤ tabWorst ne k b x := by
  unfold tabWorst
  exact Finset.le_sup' (tabClass k b x) (Finset.mem_univ y)

theorem tabWorst_le {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) {k : S → N → ℝ} {b : S → Bool}
    {x : Slot S N → ℝ} {t : ℝ} (h : ∀ y, tabClass k b x y ≤ t) :
    tabWorst ne k b x ≤ t := by
  unfold tabWorst
  exact Finset.sup'_le ne (tabClass k b x) (fun y _ => h y)

/- Continuity of the combined quantities. -/

theorem cont_wtG {E S N : Type} [TopologicalSpace E] [Fintype S] [Fintype N]
    {Q : E → JointG S N} (hQ : ∀ b y m, Continuous (fun x => Q x b y m))
    (b : S → Bool) : Continuous (fun x => wtG (Q x) b) := by
  have h := cont_sum (f := fun (y : S) (x : E) => ∑ m : N, Q x b y m)
    (fun y => cont_sum (f := fun (m : N) (x : E) => Q x b y m) (fun m => hQ b y m))
  exact h

theorem cont_classG {E S N : Type} [TopologicalSpace E] [Fintype S] [DecidableEq S]
    [Fintype N] (w : S → ℝ) {Q : E → JointG S N} {P : E → FamG S N}
    (hQ : ∀ b y m, Continuous (fun x => Q x b y m))
    (hP : ∀ b i, Continuous (fun x => P x b i)) (y : S) :
    Continuous (fun x => classG w (Q x) (P x) y) := by
  have hm : ∀ (b : S → Bool) (m : N),
      Continuous (fun x : E => tabMiss b (P x b) y m) :=
    fun b m => cont_family (g := fun x : E => P x b) (hP b)
      (F := fun t : Slot S N → ℝ => tabMiss b t y m) (cont_miss b y m)
  have h1 : ∀ b : S → Bool,
      Continuous (fun x : E => ∑ m : N, Q x b y m * tabMiss b (P x b) y m) :=
    fun b => cont_sum (f := fun (m : N) (x : E) => Q x b y m * tabMiss b (P x b) y m)
      (fun m => cont_mul (hQ b y m) (hm b m))
  have h2 : Continuous (fun x : E =>
      ∑ b : S → Bool, ∑ m : N, Q x b y m * tabMiss b (P x b) y m) :=
    cont_sum (f := fun (b : S → Bool) (x : E) =>
      ∑ m : N, Q x b y m * tabMiss b (P x b) y m) h1
  have h3 := cont_scale (1 / w y) h2
  exact h3

theorem cont_meanG {E S N : Type} [TopologicalSpace E] [Fintype S] [DecidableEq S]
    [Fintype N] (w : S → ℝ) {Q : E → JointG S N} {P : E → FamG S N}
    (hQ : ∀ b y m, Continuous (fun x => Q x b y m))
    (hP : ∀ b i, Continuous (fun x => P x b i)) :
    Continuous (fun x => meanG w (Q x) (P x)) := by
  have h := cont_sum (f := fun (y : S) (x : E) => w y * classG w (Q x) (P x) y)
    (fun y => cont_scale (w y) (cont_classG w hQ hP y))
  exact h

theorem cont_spendG {E S N : Type} [TopologicalSpace E] [Fintype S] [DecidableEq S]
    [Fintype N] {Q : E → JointG S N} {P : E → FamG S N}
    (hQ : ∀ b y m, Continuous (fun x => Q x b y m))
    (hP : ∀ b i, Continuous (fun x => P x b i)) :
    Continuous (fun x => spendG (Q x) (P x)) := by
  have h0 : ∀ (b : S → Bool) (m : N), Continuous (fun x : E => ∑ y : S, Q x b y m) :=
    fun b m => cont_sum (f := fun (y : S) (x : E) => Q x b y m) (fun y => hQ b y m)
  have h1 : ∀ (b : S → Bool) (m : N), Continuous (fun x : E => tabR (P x b) m) :=
    fun b m => hP b (Sum.inl m)
  have h2 : ∀ b : S → Bool,
      Continuous (fun x : E => ∑ m : N, (∑ y : S, Q x b y m) * tabR (P x b) m) :=
    fun b => cont_sum
      (f := fun (m : N) (x : E) => (∑ y : S, Q x b y m) * tabR (P x b) m)
      (fun m => cont_mul (h0 b m) (h1 b m))
  have h3 := cont_sum (f := fun (b : S → Bool) (x : E) =>
    ∑ m : N, (∑ y : S, Q x b y m) * tabR (P x b) m) h2
  exact h3

/- Both independence requirements are closed. -/

theorem indAll_closed {E S N : Type} [TopologicalSpace E] [Fintype S] [Fintype N]
    (w : S → ℝ) (k : S → N → ℝ) {Q : E → JointG S N}
    (hQ : ∀ b y m, Continuous (fun x => Q x b y m)) :
    IsClosed (setOf (fun x => IndAllG w k (Q x))) := by
  have h : IsClosed (setOf (fun x : E => ∀ (b : S → Bool) (y : S) (m : N),
      Q x b y m = wtG (Q x) b * (w y * k y m))) :=
    closed_all (P := fun (b : S → Bool) (x : E) => ∀ (y : S) (m : N),
        Q x b y m = wtG (Q x) b * (w y * k y m))
      (fun b => closed_all (P := fun (y : S) (x : E) => ∀ m : N,
          Q x b y m = wtG (Q x) b * (w y * k y m))
        (fun y => closed_all (P := fun (m : N) (x : E) =>
            Q x b y m = wtG (Q x) b * (w y * k y m))
          (fun m => closed_eq (hQ b y m)
            (cont_mul (cont_wtG hQ b) (cont_fix (w y * k y m))))))
  exact h

theorem indObs_closed {E S N : Type} [TopologicalSpace E] [Fintype S] [Fintype N]
    (w : S → ℝ) (k : S → N → ℝ) {Q : E → JointG S N}
    (hQ : ∀ b y m, Continuous (fun x => Q x b y m)) :
    IsClosed (setOf (fun x => IndObsG w k (Q x))) := by
  have h : IsClosed (setOf (fun x : E => ∀ (b : S → Bool) (m : N),
      ∑ y : S, Q x b y m = wtG (Q x) b * ∑ y : S, w y * k y m)) :=
    closed_all (P := fun (b : S → Bool) (x : E) => ∀ m : N,
        ∑ y : S, Q x b y m = wtG (Q x) b * ∑ y : S, w y * k y m)
      (fun b => closed_all (P := fun (m : N) (x : E) =>
          ∑ y : S, Q x b y m = wtG (Q x) b * ∑ y : S, w y * k y m)
        (fun m => closed_eq
          (cont_sum (f := fun (y : S) (x : E) => Q x b y m) (fun y => hQ b y m))
          (cont_mul (cont_wtG hQ b) (cont_fix (∑ y : S, w y * k y m)))))
  exact h

/-- Joint independence implies independence from the observation. -/
theorem indAll_obs {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ)
    {q : JointG S N} (h : IndAllG w k q) : IndObsG w k q := by
  intro b m
  have h1 : ∑ y : S, q b y m = ∑ y : S, wtG q b * (w y * k y m) :=
    Finset.sum_congr rfl (fun y _ => h b y m)
  have h2 : wtG q b * ∑ y : S, w y * k y m = ∑ y : S, wtG q b * (w y * k y m) := by
    rw [Finset.mul_sum]
  exact h1.trans h2.symm

/-- All constraints on a lottery, its budgeted policies p and its full-review policies f. -/
def PlanOK {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (Ind : JointG S N → Prop) (cap c : ℝ) (q : JointG S N) (p f : FamG S N) : Prop :=
  LawG w k q ∧ Ind q ∧ (∀ b, Valid (p b)) ∧ (∀ b, Valid (f b)) ∧
    (∀ b m, tabR (f b) m = 1) ∧ meanG w q f ≤ tabBayes ne w k ∧
    (∀ y, classG w q f y ≤ cap) ∧ meanG w q p ≤ tabBayes ne w k ∧ spendG q p ≤ c

theorem plan_closed {E S N : Type} [TopologicalSpace E] [Fintype S] [DecidableEq S]
    [Fintype N] (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    {Ind : JointG S N → Prop} (cap c : ℝ) {Q : E → JointG S N} {P F : E → FamG S N}
    (hQ : ∀ b y m, Continuous (fun x => Q x b y m))
    (hP : ∀ b i, Continuous (fun x => P x b i))
    (hF : ∀ b i, Continuous (fun x => F x b i))
    (hI : IsClosed (setOf (fun x => Ind (Q x)))) :
    IsClosed (setOf (fun x => PlanOK ne w k Ind cap c (Q x) (P x) (F x))) := by
  have hFr : ∀ (b : S → Bool) (m : N), Continuous (fun x : E => tabR (F x b) m) :=
    fun b m => hF b (Sum.inl m)
  have h1 : IsClosed (setOf (fun x : E => ∀ (b : S → Bool) (y : S) (m : N),
      0 ≤ Q x b y m)) :=
    closed_all (P := fun (b : S → Bool) (x : E) => ∀ (y : S) (m : N), 0 ≤ Q x b y m)
      (fun b => closed_all (P := fun (y : S) (x : E) => ∀ m : N, 0 ≤ Q x b y m)
        (fun y => closed_all (P := fun (m : N) (x : E) => 0 ≤ Q x b y m)
          (fun m => closed_le (cont_fix 0) (hQ b y m))))
  have h2 : IsClosed (setOf (fun x : E => ∀ (y : S) (m : N),
      ∑ b : S → Bool, Q x b y m = w y * k y m)) :=
    closed_all (P := fun (y : S) (x : E) => ∀ m : N,
        ∑ b : S → Bool, Q x b y m = w y * k y m)
      (fun y => closed_all (P := fun (m : N) (x : E) =>
          ∑ b : S → Bool, Q x b y m = w y * k y m)
        (fun m => closed_eq
          (cont_sum (f := fun (b : S → Bool) (x : E) => Q x b y m) (fun b => hQ b y m))
          (cont_fix (w y * k y m))))
  have h3 : IsClosed (setOf (fun x : E => ∀ b : S → Bool, Valid (P x b))) :=
    closed_all (P := fun (b : S → Bool) (x : E) => Valid (P x b))
      (fun b => valid_fam_closed (T := fun x : E => P x b) (hP b))
  have h4 : IsClosed (setOf (fun x : E => ∀ b : S → Bool, Valid (F x b))) :=
    closed_all (P := fun (b : S → Bool) (x : E) => Valid (F x b))
      (fun b => valid_fam_closed (T := fun x : E => F x b) (hF b))
  have h5 : IsClosed (setOf (fun x : E => ∀ (b : S → Bool) (m : N),
      tabR (F x b) m = 1)) :=
    closed_all (P := fun (b : S → Bool) (x : E) => ∀ m : N, tabR (F x b) m = 1)
      (fun b => closed_all (P := fun (m : N) (x : E) => tabR (F x b) m = 1)
        (fun m => closed_eq (hFr b m) (cont_fix 1)))
  have h6 : IsClosed (setOf (fun x : E => meanG w (Q x) (F x) ≤ tabBayes ne w k)) :=
    closed_le (cont_meanG w hQ hF) (cont_fix (tabBayes ne w k))
  have h7 : IsClosed (setOf (fun x : E => ∀ y : S, classG w (Q x) (F x) y ≤ cap)) :=
    closed_all (P := fun (y : S) (x : E) => classG w (Q x) (F x) y ≤ cap)
      (fun y => closed_le (cont_classG w hQ hF y) (cont_fix cap))
  have h8 : IsClosed (setOf (fun x : E => meanG w (Q x) (P x) ≤ tabBayes ne w k)) :=
    closed_le (cont_meanG w hQ hP) (cont_fix (tabBayes ne w k))
  have h9 : IsClosed (setOf (fun x : E => spendG (Q x) (P x) ≤ c)) :=
    closed_le (cont_spendG hQ hP) (cont_fix c)
  have h := closed_and (closed_and h1 h2) (closed_and hI (closed_and h3 (closed_and h4
    (closed_and h5 (closed_and h6 (closed_and h7 (closed_and h8 h9)))))))
  exact h

/- One table for a lottery together with its two policy families. -/

abbrev PlanSlot (S N : Type) :=
  Sum ((S → Bool) × (S × N)) (Sum ((S → Bool) × Slot S N) ((S → Bool) × Slot S N))

noncomputable def plQ {S N : Type} (x : PlanSlot S N → ℝ) : JointG S N :=
  fun b y m => x (Sum.inl (b, (y, m)))

noncomputable def plP {S N : Type} (x : PlanSlot S N → ℝ) : FamG S N :=
  fun b i => x (Sum.inr (Sum.inl (b, i)))

noncomputable def plF {S N : Type} (x : PlanSlot S N → ℝ) : FamG S N :=
  fun b i => x (Sum.inr (Sum.inr (b, i)))

noncomputable def planOf {S N : Type} (q : JointG S N) (p f : FamG S N) :
    PlanSlot S N → ℝ
  | Sum.inl a => q a.1 a.2.1 a.2.2
  | Sum.inr (Sum.inl a) => p a.1 a.2
  | Sum.inr (Sum.inr a) => f a.1 a.2

/-- Every lottery with two policy families is represented by a table. -/
theorem plan_lift {S N : Type} {Good : JointG S N → FamG S N → FamG S N → Prop}
    {q : JointG S N} {p f : FamG S N} (h : Good q p f) :
    ∃ x : PlanSlot S N → ℝ, Good (plQ x) (plP x) (plF x) :=
  ⟨planOf q p f, h⟩

theorem plQ_cont {S N : Type} (b : S → Bool) (y : S) (m : N) :
    Continuous (fun x : PlanSlot S N → ℝ => plQ x b y m) :=
  cont_coord (I := PlanSlot S N) (Sum.inl (b, (y, m)))

theorem plP_cont {S N : Type} (b : S → Bool) (i : Slot S N) :
    Continuous (fun x : PlanSlot S N → ℝ => plP x b i) :=
  cont_coord (I := PlanSlot S N) (Sum.inr (Sum.inl (b, i)))

theorem plF_cont {S N : Type} (b : S → Bool) (i : Slot S N) :
    Continuous (fun x : PlanSlot S N → ℝ => plF x b i) :=
  cont_coord (I := PlanSlot S N) (Sum.inr (Sum.inr (b, i)))

/-- The feasible lottery tables form a compact set. -/
theorem plan_compact {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    {Ind : JointG S N → Prop} (cap c : ℝ)
    (hcl : IsClosed (setOf (fun x : PlanSlot S N → ℝ =>
      PlanOK ne w k Ind cap c (plQ x) (plP x) (plF x)))) :
    IsCompact (setOf (fun x : PlanSlot S N → ℝ =>
      PlanOK ne w k Ind cap c (plQ x) (plP x) (plF x))) := by
  refine box_compact
    (planOf (fun _ y m => w y * k y m) (fun _ _ => 1) (fun _ _ => 1)) hcl ?_
  intro x hx i
  obtain ⟨⟨h0, hs⟩, _, hp, hf, _⟩ := hx
  rcases i with ⟨b, y, m⟩ | ⟨b, i⟩ | ⟨b, i⟩
  · constructor
    · exact h0 b y m
    · have h1 : plQ x b y m ≤ ∑ a : S → Bool, plQ x a y m :=
        term_le_total (fun a : S → Bool => plQ x a y m) (fun a => h0 a y m) b
      have h2 : plQ x b y m ≤ w y * k y m := le_trans h1 (le_of_eq (hs y m))
      exact h2
  · exact ⟨(hp b).1 i, valid_le_one (hp b) i⟩
  · exact ⟨(hf b).1 i, valid_le_one (hf b) i⟩

/- Product lotteries, and point masses as a special case. -/

/-- Under a product law the combined class error is the average over draws. -/
theorem prodG_class {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (W : (S → Bool) → ℝ) (p : FamG S N) (y : S) (hy : 0 < w y) :
    classG w (fun b z m => W b * (w z * k z m)) p y =
      ∑ b : S → Bool, W b * tabClass k b (p b) y := by
  have h1 : ∀ b : S → Bool, ∑ m : N, W b * (w y * k y m) * tabMiss b (p b) y m =
      w y * (W b * tabClass k b (p b) y) := by
    intro b
    unfold tabClass
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl
      (fun m _ => shuffle4 (W b) (w y) (k y m) (tabMiss b (p b) y m))
  have h2 : ∑ b : S → Bool, ∑ m : N, W b * (w y * k y m) * tabMiss b (p b) y m =
      w y * ∑ b : S → Bool, W b * tabClass k b (p b) y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => h1 b)
  have h3 : classG w (fun b z m => W b * (w z * k z m)) p y =
      1 / w y * ∑ b : S → Bool, ∑ m : N,
        W b * (w y * k y m) * tabMiss b (p b) y m := rfl
  rw [h3, h2]
  exact cancel_pos hy _

/-- The lottery that always draws b0. -/
noncomputable def ptG {S N : Type} [Fintype S] [DecidableEq S] (w : S → ℝ)
    (k : S → N → ℝ) (b0 : S → Bool) : JointG S N :=
  fun b y m => twoPt b0 b0 (1 : ℝ) 0 b * (w y * k y m)

theorem ptG_law {S N : Type} [Fintype S] [DecidableEq S] (w : S → ℝ) (k : S → N → ℝ)
    (hp : ∀ y, 0 < w y) (hk0 : ∀ y m, 0 ≤ k y m) (b0 : S → Bool) :
    LawG w k (ptG w k b0) := by
  constructor
  · intro b y m
    show 0 ≤ twoPt b0 b0 (1 : ℝ) 0 b * (w y * k y m)
    exact mul_nonneg
      (twoPt_nonneg b0 b0 (zero_le_one : (0 : ℝ) ≤ 1) (le_refl (0 : ℝ)) b)
      (mul_nonneg (le_of_lt (hp y)) (hk0 y m))
  · intro y m
    have h : ∑ b : S → Bool, ptG w k b0 b y m =
        1 * (w y * k y m) + 0 * (w y * k y m) :=
      twoPt_sum b0 b0 (1 : ℝ) 0 (fun _ : S → Bool => w y * k y m)
    rw [h, one_mul, zero_mul, add_zero]

theorem ptG_wt {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1)
    (b0 b : S → Bool) : wtG (ptG w k b0) b = twoPt b0 b0 (1 : ℝ) 0 b := by
  have h1 : ∀ y : S, ∑ m : N, twoPt b0 b0 (1 : ℝ) 0 b * (w y * k y m) =
      twoPt b0 b0 (1 : ℝ) 0 b * w y := by
    intro y
    have e1 : ∑ m : N, twoPt b0 b0 (1 : ℝ) 0 b * (w y * k y m) =
        ∑ m : N, (twoPt b0 b0 (1 : ℝ) 0 b * w y) * k y m :=
      Finset.sum_congr rfl (fun m _ => (mul_assoc _ _ _).symm)
    have e2 : (twoPt b0 b0 (1 : ℝ) 0 b * w y) * ∑ m : N, k y m =
        ∑ m : N, (twoPt b0 b0 (1 : ℝ) 0 b * w y) * k y m := by
      rw [Finset.mul_sum]
    rw [e1, ← e2, hk y, mul_one]
  have h2 : twoPt b0 b0 (1 : ℝ) 0 b * ∑ y : S, w y =
      ∑ y : S, twoPt b0 b0 (1 : ℝ) 0 b * w y := by
    rw [Finset.mul_sum]
  have h3 : wtG (ptG w k b0) b = ∑ y : S, twoPt b0 b0 (1 : ℝ) 0 b * w y :=
    Finset.sum_congr rfl (fun y _ => h1 y)
  rw [h3, ← h2, hw, mul_one]

theorem ptG_indAll {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1)
    (b0 : S → Bool) : IndAllG w k (ptG w k b0) := by
  intro b y m
  have h := ptG_wt w k hw hk b0 b
  show twoPt b0 b0 (1 : ℝ) 0 b * (w y * k y m) =
    wtG (ptG w k b0) b * (w y * k y m)
  rw [h]

theorem ptG_class {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (b0 : S → Bool) (p : FamG S N) (y : S) (hy : 0 < w y) :
    classG w (ptG w k b0) p y = tabClass k b0 (p b0) y := by
  have h1 : classG w (ptG w k b0) p y =
      ∑ b : S → Bool, twoPt b0 b0 (1 : ℝ) 0 b * tabClass k b (p b) y :=
    prodG_class w k (twoPt b0 b0 (1 : ℝ) 0) p y hy
  have h2 : ∑ b : S → Bool, twoPt b0 b0 (1 : ℝ) 0 b * tabClass k b (p b) y =
      1 * tabClass k b0 (p b0) y + 0 * tabClass k b0 (p b0) y :=
    twoPt_sum b0 b0 (1 : ℝ) 0 (fun b : S → Bool => tabClass k b (p b) y)
  rw [h1, h2, one_mul, zero_mul, add_zero]

theorem ptG_mean {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hp : ∀ y, 0 < w y) (b0 : S → Bool) (p : FamG S N) :
    meanG w (ptG w k b0) p = tabMean w k b0 (p b0) := by
  show ∑ y : S, w y * classG w (ptG w k b0) p y =
    ∑ y : S, w y * tabClass k b0 (p b0) y
  exact Finset.sum_congr rfl (fun y _ => by rw [ptG_class w k b0 p y (hp y)])

theorem spendG_zero {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (q : JointG S N) (p : FamG S N) (hr : ∀ b m, tabR (p b) m = 0) :
    spendG q p = 0 := by
  unfold spendG
  refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun m _ => ?_))
  rw [hr b m, mul_zero]

/-- Always drawing an optimal full-review partition, with an unreviewed free Bayes decoder
    at the smaller budget, satisfies every constraint. -/
theorem plan_nonempty {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hp : ∀ y, 0 < w y) (hw : ∑ y : S, w y = 1) (hk0 : ∀ y m, 0 ≤ k y m)
    (hk : ∀ y, ∑ m : N, k y m = 1) {Ind : JointG S N → Prop} {best tol c : ℝ}
    (hbest : IsLeast (StarG ne w k) best) (htol : 0 ≤ tol) (c0 : 0 ≤ c)
    (hInd : ∀ b0 : S → Bool, Ind (ptG w k b0)) :
    ∃ x : PlanSlot S N → ℝ,
      PlanOK ne w k Ind (best + tol) c (plQ x) (plP x) (plF x) := by
  obtain ⟨b0, z, hzv, hzR, hzt⟩ := hbest.1
  obtain ⟨x0, hxv, hxr, hxm⟩ := bayes_table ne w k hw hk b0 (fun _ => (0 : ℝ))
    (fun _ => le_refl (0 : ℝ)) (fun _ => zero_le_one)
  have hok : PlanOK ne w k Ind (best + tol) c (ptG w k b0) (fun _ => x0) (fun _ => z) := by
    refine ⟨ptG_law w k hp hk0 b0, hInd b0, fun _ => hxv, fun _ => hzv,
      fun _ m => hzR.1 m, ?_, ?_, ?_, ?_⟩
    · exact (le_of_eq (ptG_mean w k hp b0 (fun _ => z))).trans hzR.2
    · intro y
      have e1 : classG w (ptG w k b0) (fun _ => z) y = tabClass k b0 z y :=
        ptG_class w k b0 (fun _ => z) y (hp y)
      have e2 := tabClass_le ne k b0 z y
      rw [e1]
      linarith
    · exact le_of_eq ((ptG_mean w k hp b0 (fun _ => x0)).trans hxm)
    · exact (le_of_eq (spendG_zero (ptG w k b0) (fun _ => x0)
        (fun _ m => hxr m))).trans c0
  exact plan_lift (Good := PlanOK ne w k Ind (best + tol) c) hok

/-- Attainment for any closed requirement on the joint law that point masses satisfy. -/
theorem lotG_least {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hp : ∀ y, 0 < w y) (hw : ∑ y : S, w y = 1) (hk0 : ∀ y m, 0 ≤ k y m)
    (hk : ∀ y, ∑ m : N, k y m = 1) {tol c : ℝ} (htol : 0 ≤ tol) (c0 : 0 ≤ c)
    {Ind : JointG S N → Prop}
    (hI : IsClosed (setOf (fun x : PlanSlot S N → ℝ => Ind (plQ x))))
    (hInd : ∀ b0 : S → Bool, Ind (ptG w k b0)) :
    ∃ t, IsLeast (LotG ne w k Ind tol c) t := by
  obtain ⟨best, hbest⟩ := (finite_attainment ne w k hw hk htol c0).2.1
  have hcl : IsClosed (setOf (fun x : PlanSlot S N → ℝ =>
      PlanOK ne w k Ind (best + tol) c (plQ x) (plP x) (plF x))) :=
    plan_closed ne w k (best + tol) c (fun b y m => plQ_cont b y m)
      (fun b i => plP_cont b i) (fun b i => plF_cont b i) hI
  have hco := plan_compact ne w k (best + tol) c hcl
  have hne := plan_nonempty ne w k hp hw hk0 hk hbest htol c0 hInd
  obtain ⟨x, hx, hmin⟩ := max_attained hco hcl hne
    (fun (y : S) (x : PlanSlot S N → ℝ) => classG w (plQ x) (plP x) y)
    (fun y => cont_classG w (fun b y m => plQ_cont b y m) (fun b i => plP_cont b i) y) ne
  refine ⟨worstG ne w (plQ x) (plP x), least_mk ?_ ?_⟩
  · obtain ⟨hl, hi, hpv, hfv, hfr, hfm, hfw, hpm, hps⟩ := hx
    exact ⟨plQ x, plP x, hl, hi,
      ⟨best, hbest, plF x, hfv, hfr, hfm, worstG_le ne hfw⟩, hpv, hpm, hps, rfl⟩
  · intro t ht
    obtain ⟨q, p, hl, hi, ⟨best', hb', f, hfv, hfr, hfm, hfw⟩, hpv, hpm, hps, hpt⟩ := ht
    have hbb : best' = best := le_antisymm (least_le hb' hbest.1) (least_le hbest hb'.1)
    have hfw' : worstG ne w q f ≤ best + tol := by linarith
    have hok : PlanOK ne w k Ind (best + tol) c q p f :=
      ⟨hl, hi, hpv, hfv, hfr, hfm, fun y => (classG_le ne w q f y).trans hfw', hpm, hps⟩
    have hle : worstG ne w (plQ x) (plP x) ≤ worstG ne w q p := hmin (planOf q p f) hok
    exact hle.trans (le_of_eq hpt)

/-- On every finite instance with a positive normalized prior and a normalized observation
    law, both disclosed-lottery optima are attained: under joint independence of the
    partition, and under independence from the observation alone. The same joint law is
    used at full review and at the budget c. -/
theorem lottery_attainment {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hp : ∀ y, 0 < w y) (hw : ∑ y : S, w y = 1) (hk0 : ∀ y m, 0 ≤ k y m)
    (hk : ∀ y, ∑ m : N, k y m = 1) {tol c : ℝ} (htol : 0 ≤ tol) (c0 : 0 ≤ c) :
    (∃ t, IsLeast (LotG ne w k (IndAllG w k) tol c) t) ∧
    (∃ t, IsLeast (LotG ne w k (IndObsG w k) tol c) t) := by
  constructor
  · refine lotG_least ne w k hp hw hk0 hk htol c0 (Ind := IndAllG w k) ?_ ?_
    · exact indAll_closed w k (fun b y m => plQ_cont b y m)
    · exact fun b0 => ptG_indAll w k hw hk b0
  · refine lotG_least ne w k hp hw hk0 hk htol c0 (Ind := IndObsG w k) ?_ ?_
    · exact indObs_closed w k (fun b y m => plQ_cont b y m)
    · exact fun b0 => indAll_obs w k (ptG_indAll w k hw hk b0)

/-- On the ten-class instance the optimum under independence from the observation alone
    exists at every nonnegative tolerance and budget. -/
theorem lot2_obs_attained {tol c : ℝ} (htol : 0 ≤ tol) (c0 : 0 ≤ c) :
    ∃ t, IsLeast (LotG univ2_ne prior2 K2 (IndObsG prior2 K2) tol c) t :=
  (lottery_attainment univ2_ne prior2 K2 prior2_pos prior2_sum K2_nonneg row_sum2
    htol c0).2

/- Minimum purchase rates on an arbitrary finite instance. -/

/-- Expenditures at which the partition b meets the target t under the safeguard. -/
def RateVals {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) (b : S → Bool)
    (t : ℝ) : Set ℝ :=
  setOf (fun c => ∃ x : Slot S N → ℝ, Valid x ∧ tabMean w k b x ≤ tabBayes ne w k ∧
    tabWorst ne k b x ≤ t ∧ tabSpend w k x = c)

def RateOK {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) (b : S → Bool)
    (t : ℝ) (x : Slot S N → ℝ) : Prop :=
  Valid x ∧ tabMean w k b x ≤ tabBayes ne w k ∧ ∀ y, tabClass k b x y ≤ t

/-- A partition that can meet the target has an attained minimum expenditure. -/
theorem rate_least {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) (b : S → Bool)
    (t : ℝ) (h : ∃ c, c ∈ RateVals ne w k b t) :
    ∃ c, IsLeast (RateVals ne w k b t) c := by
  have h0 : IsClosed (setOf (fun x : Slot S N → ℝ => Valid x)) := valid_closed
  have h1 : IsClosed (setOf (fun x : Slot S N → ℝ =>
      tabMean w k b x ≤ tabBayes ne w k)) :=
    closed_le (cont_mean w k b) (cont_fix (tabBayes ne w k))
  have h2 : IsClosed (setOf (fun x : Slot S N → ℝ => ∀ y : S, tabClass k b x y ≤ t)) :=
    closed_all (P := fun (y : S) (x : Slot S N → ℝ) => tabClass k b x y ≤ t)
      (fun y => closed_le (cont_class k b y) (cont_fix t))
  have h3 := closed_and h0 (closed_and h1 h2)
  have hcl : IsClosed (setOf (RateOK ne w k b t)) := h3
  have hco : IsCompact (setOf (RateOK ne w k b t)) := by
    refine box_compact (fun _ => 1) hcl ?_
    intro x hx i
    have hv : Valid x := hx.1
    exact ⟨hv.1 i, valid_le_one hv i⟩
  have hne : ∃ x, x ∈ setOf (RateOK ne w k b t) := by
    obtain ⟨c, x, hv, hm, hq, hs⟩ := h
    have hx : RateOK ne w k b t x :=
      ⟨hv, hm, fun y => (tabClass_le ne k b x y).trans hq⟩
    exact ⟨x, hx⟩
  obtain ⟨x, hx, hmin⟩ := min_point hco hne (cont_spend w k)
  have hx' : RateOK ne w k b t x := hx
  refine ⟨tabSpend w k x, least_mk ?_ ?_⟩
  · exact ⟨x, hx'.1, hx'.2.1, tabWorst_le ne hx'.2.2, rfl⟩
  · intro c hc
    obtain ⟨z, hv, hm, hq, hs⟩ := hc
    have hz : RateOK ne w k b t z :=
      ⟨hv, hm, fun y => (tabClass_le ne k b z y).trans hq⟩
    have hle : tabSpend w k x ≤ tabSpend w k z := hmin z hz
    exact hle.trans (le_of_eq hs)

/-- Minimization over the finitely many choices whose value set is nonempty. -/
theorem pick_feasible {B : Type} [Fintype B] (Q : B → Prop) (V : B → Set ℝ)
    (hV : ∀ b, (∃ s, s ∈ V b) → ∃ t, IsLeast (V b) t)
    (hQ : ∃ b, Q b ∧ ∃ s, s ∈ V b) :
    ∃ t, IsLeast (setOf (fun t : ℝ => ∃ b, Q b ∧ t ∈ V b)) t := by
  have hV' : ∀ b, ∃ t, IsLeast
      (setOf (fun t : ℝ => t ∈ V b ∨ ((¬ ∃ s, s ∈ V b) ∧ t = 0))) t := by
    intro b
    by_cases hb : ∃ s, s ∈ V b
    · obtain ⟨t, ht⟩ := hV b hb
      refine ⟨t, least_mk (Or.inl ht.1) ?_⟩
      intro s hs
      rcases hs with hs | hs
      · exact least_le ht hs
      · exact (hs.1 hb).elim
    · refine ⟨0, least_mk (Or.inr ⟨hb, rfl⟩) ?_⟩
      intro s hs
      rcases hs with hs | hs
      · exact (hb ⟨s, hs⟩).elim
      · exact le_of_eq hs.2.symm
  obtain ⟨t, ht⟩ := pick_least (fun b => Q b ∧ ∃ s, s ∈ V b)
    (fun b => setOf (fun t : ℝ => t ∈ V b ∨ ((¬ ∃ s, s ∈ V b) ∧ t = 0))) hV' hQ
  refine ⟨t, least_mk ?_ ?_⟩
  · obtain ⟨b, ⟨hb, hs⟩, hm⟩ := ht.1
    rcases hm with hm | hm
    · exact ⟨b, hb, hm⟩
    · exact (hm.1 hs).elim
  · intro s hs
    obtain ⟨b, hb, hm⟩ := hs
    exact least_le ht ⟨b, ⟨hb, s, hm⟩, Or.inl hm⟩

/-- For any class of partitions that can meet the target, the purchase rate is attained. -/
theorem rate_over {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) (t : ℝ)
    (Q : (S → Bool) → Prop) (h : ∃ b, Q b ∧ ∃ c, c ∈ RateVals ne w k b t) :
    ∃ c, IsLeast (setOf (fun c : ℝ => ∃ b : S → Bool, Q b ∧
      c ∈ RateVals ne w k b t)) c :=
  pick_feasible Q (fun b => RateVals ne w k b t) (fun b hb => rate_least ne w k b t hb) h

/-- At every target t of at least F* the minimum purchase rate is attained, both over all
    partitions and over the partitions within tolerance of F*. -/
theorem rate_attainment {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    {best tol t : ℝ} (hbest : IsLeast (StarG ne w k) best) (htol : 0 ≤ tol)
    (ht : best ≤ t) :
    (∃ c, IsLeast (setOf (fun c : ℝ => ∃ b : S → Bool, c ∈ RateVals ne w k b t)) c) ∧
    (∃ c, IsLeast (setOf (fun c : ℝ => ∃ b : S → Bool, NearG ne w k tol b ∧
      c ∈ RateVals ne w k b t)) c) := by
  obtain ⟨b0, hb0⟩ := hbest.1
  have hF : IsLeast (TabVals ne k b0 (ConstR ne w k b0 1)) best :=
    least_mk hb0 (fun s hs => least_le hbest ⟨b0, hs⟩)
  have hN : NearG ne w k tol b0 := ⟨best, best, hbest, hF, by linarith⟩
  have hs0 : ∃ c, c ∈ RateVals ne w k b0 t := by
    obtain ⟨z, hzv, hzR, hzt⟩ := hb0
    exact ⟨tabSpend w k z, z, hzv, hzR.2, (le_of_eq hzt).trans ht, rfl⟩
  constructor
  · obtain ⟨c, hc⟩ := rate_over ne w k t (fun _ => True) ⟨b0, trivial, hs0⟩
    refine ⟨c, least_mk ?_ ?_⟩
    · obtain ⟨b, _, hb⟩ := hc.1
      exact ⟨b, hb⟩
    · intro s hs
      obtain ⟨b, hb⟩ := hs
      exact least_le hc ⟨b, trivial, hb⟩
  · exact rate_over ne w k t (NearG ne w k tol) ⟨b0, hN, hs0⟩

/- Eight-class lotteries whose drawn partitions must also use both bits. -/

/-- Every draw separately spends exactly the fraction c, and every partition drawn with
    positive probability uses both bits. -/
def DrawBits (Ind : Lottery → Prop) (tol c t : ℝ) : Prop :=
  ∃ (L : Lottery) (p : Cut → Policy), Ind L ∧ LotEligible tol L ∧
    lotMean L p ≤ freeBayes ∧ (∀ b, drawSpend L p b = c * wt L b) ∧
    (∀ b, 0 < wt L b → BothBits b) ∧ lotWorst L p = t

theorem bits_draw {Ind : Lottery → Prop} {tol c t : ℝ} (h : DrawBits Ind tol c t) :
    DrawFeas Ind tol c t := by
  obtain ⟨L, p, h1, h2, h3, h4, _, h6⟩ := h
  exact ⟨L, p, h1, h2, h3, h4, h6⟩

theorem mix_class (s : ℝ) (h0 : ∀ b : Cut, 0 ≤ twoPt sideQ parityP s (1 - s) b)
    (h1 : ∑ b : Cut, twoPt sideQ parityP s (1 - s) b = 1) (A B : Policy) {a c : ℝ}
    (ha : ∀ y, classErr sideQ A y = a) (hc : ∀ y, classErr parityP B y = c) (y : Label) :
    lotClass (prodLot (twoPt sideQ parityP s (1 - s)) h0 h1) (pick A B) y =
      s * a + (1 - s) * c := by
  have e1 : lotClass (prodLot (twoPt sideQ parityP s (1 - s)) h0 h1) (pick A B) y =
      ∑ b : Cut, twoPt sideQ parityP s (1 - s) b * classErr b (pick A B b) y :=
    prod_class (twoPt sideQ parityP s (1 - s)) h0 h1 (pick A B) y
  have e2 : ∑ b : Cut, twoPt sideQ parityP s (1 - s) b * classErr b (pick A B b) y =
      s * classErr sideQ (pick A B sideQ) y +
        (1 - s) * classErr parityP (pick A B parityP) y :=
    twoPt_sum sideQ parityP s (1 - s) (fun b : Cut => classErr b (pick A B b) y)
  rw [e1, e2, pick_side, pick_parity, ha y, hc y]

/-- Drawing Q with probability s and P otherwise is feasible with separate exact half
    budgets and both bits in every draw. -/
theorem lotX_bits (s tol : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (ht : s / 40 ≤ tol) :
    DrawBits IndepAll tol (1 / 2) (1 / 5 - s / 20) := by
  obtain ⟨A, B, hA, hB, hAe, hBe⟩ := full_class
  obtain ⟨A', B', hA', hB', hAe', hBe'⟩ := half_class
  have h0 : ∀ b : Cut, 0 ≤ twoPt sideQ parityP s (1 - s) b :=
    fun b => twoPt_nonneg sideQ parityP s0 (by linarith) b
  have h1 : ∑ b : Cut, twoPt sideQ parityP s (1 - s) b = 1 := by
    rw [twoPt_total]
    linarith
  have hf := mix_class s h0 h1 A B hAe hBe
  have hh := mix_class s h0 h1 A' B' hAe' hBe'
  have hI : IndepAll (prodLot (twoPt sideQ parityP s (1 - s)) h0 h1) :=
    prod_indep (twoPt sideQ parityP s (1 - s)) h0 h1
  have hsp : ∀ b : Cut, spend (pick A' B' b) = 1 / 2 := by
    intro b
    rcases pick_or A' B' b with h | h
    · rw [h]
      exact hA'
    · rw [h]
      exact hB'
  refine ⟨prodLot (twoPt sideQ parityP s (1 - s)) h0 h1, pick A' B', hI,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1 / 8, full_optimum, pick A B, ?_, ?_, ?_⟩
    · intro b m
      rcases pick_or A B b with h | h
      · rw [h]
        exact hA m
      · rw [h]
        exact hB m
    · rw [lot_mean_const hf, freeBayes_eq]
      linarith
    · rw [lot_worst_const hf]
      linarith
  · rw [lot_mean_const hh, freeBayes_eq]
    linarith
  · intro b
    rw [draw_eq (indep_obs hI) (pick A' B') b, hsp b]
    exact mul_comm _ _
  · intro b hb
    rw [prod_wt] at hb
    by_cases e1 : b = sideQ
    · rw [e1]
      exact side_bits
    · by_cases e2 : b = parityP
      · rw [e2]
        exact parity_bits
      · rw [twoPt_o e1 e2] at hb
        exact absurd hb (lt_irrefl _)
  · rw [lot_worst_const hh]
    linarith

/-- The exogenous optimum 1/5 - 2 tol on [0, 1/40] is unchanged when every draw spends
    exactly one half and uses both bits. -/
theorem lotX_half_bits {tol : ℝ} (h0 : 0 ≤ tol) (h1 : tol ≤ 1 / 40) :
    IsLeast (setOf (DrawBits IndepAll tol (1 / 2))) (1 / 5 - 2 * tol) := by
  have hm := lotX_bits (40 * tol) tol (by linarith) (by linarith) (by linarith)
  have e : 1 / 5 - 40 * tol / 20 = 1 / 5 - 2 * tol := by linarith
  rw [e] at hm
  refine least_mk hm ?_
  intro t ht
  have h3 : DrawBits IndepAll tol (1 / 2) t := ht
  have h4 : DrawFeas IndepAll tol (1 / 2) t := bits_draw h3
  exact least_le (lotX_half h0 h1).2 h4

/-- The same statement from tolerance 1/40 onwards, where the optimum is 3/20. -/
theorem lotX_half_large_bits {tol : ℝ} (h1 : 1 / 40 ≤ tol) :
    IsLeast (setOf (DrawBits IndepAll tol (1 / 2))) (3 / 20) := by
  have hm := lotX_bits 1 tol (by norm_num) (by norm_num) h1
  have e : (1 : ℝ) / 5 - 1 / 20 = 3 / 20 := by norm_num
  rw [e] at hm
  refine least_mk hm ?_
  intro t ht
  have h3 : DrawBits IndepAll tol (1 / 2) t := ht
  have h4 : DrawFeas IndepAll tol (1 / 2) t := bits_draw h3
  exact least_le (lotX_half_large h1).2 h4

theorem twist_bits (z : Bool) : BothBits (twist z) :=
  ⟨(false, (false, false)), (false, (false, true)), by cases z <;> rfl,
    by cases z <;> rfl⟩

/-- The zero optimum under independence from the observation alone also survives exact half
    budgets and both bits in every draw. -/
theorem lotM_half_bits {tol : ℝ} (ht : 0 ≤ tol) :
    IsLeast (setOf (DrawBits IndepObs tol (1 / 2))) 0 := by
  have hf : ∀ y, lotClass twistLot
      (fam (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)) y = 0 :=
    fun y => twist_class (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
      (fun _ => rfl) y
  have hh : ∀ y, lotClass twistLot (fam rateC rateC_nonneg rateC_le_one) y = 0 :=
    fun y => twist_class rateC rateC_nonneg rateC_le_one (fun _ => rfl) y
  have hm : DrawBits IndepObs tol (1 / 2) 0 := by
    refine ⟨twistLot, fam rateC rateC_nonneg rateC_le_one, twist_indep,
      ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨1 / 8, full_optimum,
        fam (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl), fun _ _ => rfl, ?_, ?_⟩
      · rw [lot_mean_const hf, freeBayes_eq]
        norm_num
      · rw [lot_worst_const hf]
        linarith
    · rw [lot_mean_const hh, freeBayes_eq]
      norm_num
    · intro b
      rw [draw_eq twist_indep (fam rateC rateC_nonneg rateC_le_one) b, fam_spend b]
      exact mul_comm _ _
    · intro b hb
      rw [twist_wt] at hb
      by_cases e1 : b = twist false
      · rw [e1]
        exact twist_bits false
      · by_cases e2 : b = twist true
        · rw [e2]
          exact twist_bits true
        · rw [twoPt_o e1 e2] at hb
          exact absurd hb (lt_irrefl _)
    · exact lot_worst_const hh
  refine least_mk hm ?_
  intro t h
  have h3 : DrawBits IndepObs tol (1 / 2) t := h
  have h4 : DrawFeas IndepObs tol (1 / 2) t := bits_draw h3
  exact least_le (lotM_half ht).2 h4

/- A sufficient condition for joint independence on the eight-class instance. -/

/-- The drawn partition is independent of the observation given the label. -/
def CondIndep (L : Lottery) : Prop :=
  ∀ b y m, L.q b y m = (∑ n : Obs, L.q b y n) * K y m

theorem nx_four : ∀ i : Ix, nx (nx (nx (nx i))) = i := by
  intro i
  rcases i with ⟨a, c⟩
  cases a <;> cases c <;> rfl

theorem cond_pair {L : Lottery} (hC : CondIndep L) (hO : IndepObs L) (b : Cut) (n : Obs) :
    pU n * (∑ j : Obs, L.q b (u n) j) + pV n * (∑ j : Obs, L.q b (v n) j) =
      wt L b * (1 / 16) := by
  have h1 : ∑ y : Label, L.q b y n = wt L b * ∑ y : Label, (1 / 8 : ℝ) * K y n := hO b n
  rw [obs_mass] at h1
  have h2 : ∑ y : Label, L.q b y n =
      ∑ y : Label, ((if y = u n then pU n else 0) + (if y = v n then pV n else 0)) *
        (∑ j : Obs, L.q b y j) :=
    Finset.sum_congr rfl (fun y _ => (hC b y n).trans (mul_comm _ _))
  have h3 : ∑ y : Label, ((if y = u n then pU n else 0) +
        (if y = v n then pV n else 0)) * (∑ j : Obs, L.q b y j) =
      pU n * (∑ j : Obs, L.q b (u n) j) + pV n * (∑ j : Obs, L.q b (v n) j) :=
    sum_two (u n) (v n) (pU n) (pV n) (fun y : Label => ∑ j : Obs, L.q b y j)
  exact h3.symm.trans (h2.symm.trans h1)

/-- Independence from the observation given the label, together with marginal independence
    from the observation, forces joint independence. Each oriented four-cycle contracts the
    deviation of a label by the factor 3/7 at every step. -/
theorem cond_indep_all {L : Lottery} (hC : CondIndep L) (hO : IndepObs L) :
    IndepAll L := by
  intro b y m
  have hd : ∀ (t : Bool) (i : Ix), 7 * (∑ j : Obs, L.q b (t, i) j) +
      3 * (∑ j : Obs, L.q b (t, nx i) j) = 10 * (wt L b / 8) := by
    intro t i
    have h : pU (true, t, i) * (∑ j : Obs, L.q b (t, i) j) +
        pV (true, t, i) * (∑ j : Obs, L.q b (t, nx i) j) = wt L b * (1 / 16) :=
      cond_pair hC hO b (true, t, i)
    rw [pU_cycle, pV_cycle] at h
    linarith
  obtain ⟨t, i⟩ := y
  have h1 := hd t i
  have h2 := hd t (nx i)
  have h3 := hd t (nx (nx i))
  have h4 := hd t (nx (nx (nx i)))
  rw [nx_four] at h4
  have hy : ∑ j : Obs, L.q b (t, i) j = wt L b * (1 / 8) := by linarith
  have h5 := hC b (t, i) m
  rw [hy] at h5
  exact h5.trans (mul_assoc _ _ _)

end PairReview

namespace PairReview

/- Reconstruction of normalized kernels from unnormalized masses on arbitrary finite
   instances. Consequences: expenditure saturation, infeasibility of targets below F*, and
   the two-endpoint reduction with realization of every admissible error split.
   No indexed theorem is used. -/

theorem mem_of {A : Type} {P : A → Prop} {a : A} (h : P a) : a ∈ setOf P := h

theorem of_mem {A : Type} {P : A → Prop} {a : A} (h : a ∈ setOf P) : P a := h

theorem least_congr {A B : Set ℝ} (h : ∀ t, t ∈ A ↔ t ∈ B) (s : ℝ) :
    IsLeast A s ↔ IsLeast B s :=
  ⟨fun hs => least_mk ((h s).1 hs.1) (fun t ht => least_le hs ((h t).2 ht)),
    fun hs => least_mk ((h s).2 hs.1) (fun t ht => least_le hs ((h t).1 ht))⟩

/-- Nonnegative masses with total a are a probability vector scaled by a. The supplied
    probability vector e is used when a = 0. -/
theorem kernel_of_mass {S : Type} [Fintype S] [DecidableEq S] {a : ℝ} {V e : S → ℝ}
    (h0 : ∀ y, 0 ≤ V y) (hS : ∑ y : S, V y = a) (e0 : ∀ y, 0 ≤ e y)
    (eS : ∑ y : S, e y = 1) :
    ∃ g : S → ℝ, (∀ y, 0 ≤ g y) ∧ ∑ y : S, g y = 1 ∧ ∀ y, a * g y = V y := by
  have ha : 0 ≤ a := le_trans (Finset.sum_nonneg (fun y _ => h0 y)) (le_of_eq hS)
  by_cases hz : a = 0
  · have hv : ∀ y, a * e y = V y := by
      intro y
      have h1 : V y ≤ ∑ i : S, V i := term_le_total V h0 y
      have h2 : 0 ≤ V y := h0 y
      have h3 : V y = 0 := by linarith
      rw [hz, h3, zero_mul]
    exact ⟨e, e0, eS, hv⟩
  · have hp : 0 < a := lt_of_le_of_ne ha (fun h => hz h.symm)
    have h1 : ∀ y, 0 ≤ 1 / a * V y := fun y =>
      mul_nonneg (div_nonneg zero_le_one ha) (h0 y)
    have h2 : ∑ y : S, 1 / a * V y = 1 := by
      have h := cancel_pos hp 1
      rw [mul_one] at h
      rw [← Finset.mul_sum, hS]
      exact h
    have h3 : ∀ y, a * (1 / a * V y) = V y := fun y =>
      (mul_left_comm a (1 / a) (V y)).trans (cancel_pos hp (V y))
    exact ⟨fun y => 1 / a * V y, h1, h2, h3⟩

/-- Unpaid prediction masses U with total 1 - r and paid prediction masses V with total r
    for each bit are exactly the products of a review rate and two normalized decoders. The
    kernel e fills branches of zero mass. -/
theorem table_of_mass {S N : Type} [Fintype S] [DecidableEq S] (r : N → ℝ)
    (U : N → S → ℝ) (V : N → Bool → S → ℝ) (e : N → S → ℝ) (e0 : ∀ m y, 0 ≤ e m y)
    (eS : ∀ m, ∑ y : S, e m y = 1) (U0 : ∀ m y, 0 ≤ U m y)
    (US : ∀ m, ∑ y : S, U m y = 1 - r m) (V0 : ∀ m z y, 0 ≤ V m z y)
    (VS : ∀ m z, ∑ y : S, V m z y = r m) :
    ∃ x : Slot S N → ℝ, Valid x ∧ (∀ m, tabR x m = r m) ∧
      (∀ m y, (1 - tabR x m) * tabF x m y = U m y) ∧
      (∀ m z y, tabR x m * tabP x m z y = V m z y) := by
  have r0 : ∀ m, 0 ≤ r m := fun m =>
    le_trans (Finset.sum_nonneg (fun y _ => V0 m false y)) (le_of_eq (VS m false))
  have r1 : ∀ m, r m ≤ 1 := by
    intro m
    have h : 0 ≤ 1 - r m :=
      le_trans (Finset.sum_nonneg (fun y _ => U0 m y)) (le_of_eq (US m))
    linarith
  obtain ⟨f, hf⟩ : ∃ f : N → S → ℝ, ∀ m, (∀ y, 0 ≤ f m y) ∧ ∑ y : S, f m y = 1 ∧
      ∀ y, (1 - r m) * f m y = U m y :=
    ⟨fun m => Classical.choose (kernel_of_mass (U0 m) (US m) (e0 m) (eS m)),
      fun m => Classical.choose_spec (kernel_of_mass (U0 m) (US m) (e0 m) (eS m))⟩
  obtain ⟨g, hg⟩ : ∃ g : N → Bool → S → ℝ, ∀ m z, (∀ y, 0 ≤ g m z y) ∧
      ∑ y : S, g m z y = 1 ∧ ∀ y, r m * g m z y = V m z y :=
    ⟨fun m z => Classical.choose (kernel_of_mass (V0 m z) (VS m z) (e0 m) (eS m)),
      fun m z => Classical.choose_spec (kernel_of_mass (V0 m z) (VS m z) (e0 m) (eS m))⟩
  exact ⟨pack r f g, pack_valid r0 r1 (fun m => (hf m).1) (fun m => (hf m).2.1)
    (fun m z => (hg m z).1) (fun m z => (hg m z).2.1), fun m => rfl,
    fun m y => (hf m).2.2 y, fun m z y => (hg m z).2.2 y⟩

/-- Move the fraction d of every unpaid mass to the paid mass of both bits. The review rate
    rises to r + d (1 - r) and every conditional error is unchanged for every partition. -/
theorem raise_review {S N : Type} [Fintype S] [DecidableEq S] {x : Slot S N → ℝ}
    (hx : Valid x) {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    ∃ x' : Slot S N → ℝ, Valid x' ∧
      (∀ m, tabR x' m = tabR x m + d * (1 - tabR x m)) ∧
      ∀ (b : S → Bool) (y : S) (m : N), tabMiss b x' y m = tabMiss b x y m := by
  have r0 : ∀ m, 0 ≤ tabR x m := fun m => hx.1 (Sum.inl m)
  have r1 : ∀ m, 0 ≤ 1 - tabR x m := fun m => sub_nonneg.mpr (hx.2.1 m)
  have f0 : ∀ m y, 0 ≤ tabF x m y := fun m y => hx.1 (Sum.inr (Sum.inl (m, y)))
  have fS : ∀ m, ∑ y : S, tabF x m y = 1 := hx.2.2.1
  have g0 : ∀ m z y, 0 ≤ tabP x m z y :=
    fun m z y => hx.1 (Sum.inr (Sum.inr (m, (z, y))))
  have gS : ∀ m z, ∑ y : S, tabP x m z y = 1 := hx.2.2.2
  have U0 : ∀ m y, 0 ≤ (1 - d) * ((1 - tabR x m) * tabF x m y) := fun m y =>
    mul_nonneg (sub_nonneg.mpr d1) (mul_nonneg (r1 m) (f0 m y))
  have US : ∀ m, ∑ y : S, (1 - d) * ((1 - tabR x m) * tabF x m y) =
      1 - (tabR x m + d * (1 - tabR x m)) := by
    intro m
    rw [← Finset.mul_sum, ← Finset.mul_sum, fS m]
    linarith
  have V0 : ∀ m z y, 0 ≤ tabR x m * tabP x m z y + d * ((1 - tabR x m) * tabF x m y) :=
    fun m z y => add_nonneg (mul_nonneg (r0 m) (g0 m z y))
      (mul_nonneg d0 (mul_nonneg (r1 m) (f0 m y)))
  have VS : ∀ m z, ∑ y : S, (tabR x m * tabP x m z y +
      d * ((1 - tabR x m) * tabF x m y)) = tabR x m + d * (1 - tabR x m) := by
    intro m z
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      gS m z, fS m]
    linarith
  obtain ⟨x', hv, hr, h1, h2⟩ := table_of_mass
    (fun m => tabR x m + d * (1 - tabR x m))
    (fun m y => (1 - d) * ((1 - tabR x m) * tabF x m y))
    (fun m z y => tabR x m * tabP x m z y + d * ((1 - tabR x m) * tabF x m y))
    (tabF x) f0 fS U0 US V0 VS
  refine ⟨x', hv, fun m => hr m, fun b y m => ?_⟩
  have e1 : (1 - tabR x' m) * tabF x' m y = (1 - d) * ((1 - tabR x m) * tabF x m y) :=
    h1 m y
  have e2 : tabR x' m * tabP x' m (b y) y =
      tabR x m * tabP x m (b y) y + d * ((1 - tabR x m) * tabF x m y) := h2 m (b y) y
  unfold tabMiss
  linarith

/-- Every policy has a full-review policy with the same conditional errors. -/
theorem promote_full {S N : Type} [Fintype S] [DecidableEq S] {x : Slot S N → ℝ}
    (hx : Valid x) :
    ∃ x' : Slot S N → ℝ, Valid x' ∧ (∀ m, tabR x' m = 1) ∧
      ∀ (b : S → Bool) (y : S) (m : N), tabMiss b x' y m = tabMiss b x y m := by
  obtain ⟨x', hv, hr, he⟩ := raise_review hx zero_le_one (le_refl (1 : ℝ))
  have h1 : ∀ m, tabR x' m = 1 := by
    intro m
    have h := hr m
    linarith
  exact ⟨x', hv, h1, he⟩

theorem class_congr {S N : Type} [Fintype N] (k : S → N → ℝ) (b : S → Bool)
    {x x' : Slot S N → ℝ} (h : ∀ y m, tabMiss b x' y m = tabMiss b x y m) (y : S) :
    tabClass k b x' y = tabClass k b x y := by
  unfold tabClass
  exact Finset.sum_congr rfl (fun m _ => congrArg (fun z : ℝ => k y m * z) (h y m))

theorem mean_congr {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ)
    (b : S → Bool) {x x' : Slot S N → ℝ}
    (h : ∀ y, tabClass k b x' y = tabClass k b x y) :
    tabMean w k b x' = tabMean w k b x := by
  unfold tabMean
  exact Finset.sum_congr rfl (fun y _ => congrArg (fun z : ℝ => w y * z) (h y))

theorem worst_congr {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (k : S → N → ℝ) (b : S → Bool)
    {x x' : Slot S N → ℝ} (h : ∀ y, tabClass k b x' y = tabClass k b x y) :
    tabWorst ne k b x' = tabWorst ne k b x := by
  have e : tabClass k b x' = tabClass k b x := funext h
  unfold tabWorst
  rw [e]

theorem tab_total {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) :
    ∑ m : N, ∑ y : S, w y * k y m = 1 := by
  have h : ∀ y, ∑ m : N, w y * k y m = w y := by
    intro y
    rw [← Finset.mul_sum, hk y, mul_one]
  have h1 : ∑ m : N, ∑ y : S, w y * k y m = ∑ y : S, ∑ m : N, w y * k y m :=
    Finset.sum_comm
  have h2 : ∑ y : S, ∑ m : N, w y * k y m = ∑ y : S, w y :=
    Finset.sum_congr rfl (fun y _ => h y)
  exact h1.trans (h2.trans hw)

theorem raise_term (a r d : ℝ) :
    a * (r + d * (1 - r)) = (1 - d) * (a * r) + d * a := by
  linarith

theorem raise_spend {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) (d : ℝ)
    {x x' : Slot S N → ℝ} (h : ∀ m, tabR x' m = tabR x m + d * (1 - tabR x m)) :
    tabSpend w k x' = tabSpend w k x + d * (1 - tabSpend w k x) := by
  have e : ∀ m : N, (∑ y : S, w y * k y m) * tabR x' m =
      (1 - d) * ((∑ y : S, w y * k y m) * tabR x m) + d * ∑ y : S, w y * k y m := by
    intro m
    rw [h m]
    exact raise_term (∑ y : S, w y * k y m) (tabR x m) d
  have t := tab_total w k hw hk
  have s : tabSpend w k x' =
      (1 - d) * tabSpend w k x + d * ∑ m : N, ∑ y : S, w y * k y m := by
    unfold tabSpend
    have s1 : ∑ m : N, (∑ y : S, w y * k y m) * tabR x' m =
        ∑ m : N, ((1 - d) * ((∑ y : S, w y * k y m) * tabR x m) +
          d * ∑ y : S, w y * k y m) := Finset.sum_congr rfl (fun m _ => e m)
    have s2 : ∑ m : N, ((1 - d) * ((∑ y : S, w y * k y m) * tabR x m) +
          d * ∑ y : S, w y * k y m) =
        (1 - d) * ∑ m : N, (∑ y : S, w y * k y m) * tabR x m +
          d * ∑ m : N, ∑ y : S, w y * k y m := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact s1.trans s2
  rw [s, t]
  linarith

/-- Expenditure saturation. A policy that spends at most c ≤ 1 can be replaced by one that
    spends exactly c with the same conditional errors for every partition. -/
theorem saturate_budget {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1)
    {x : Slot S N → ℝ} (hx : Valid x) {c : ℝ} (hs : tabSpend w k x ≤ c) (c1 : c ≤ 1) :
    ∃ x' : Slot S N → ℝ, Valid x' ∧ tabSpend w k x' = c ∧
      ∀ (b : S → Bool) (y : S) (m : N), tabMiss b x' y m = tabMiss b x y m := by
  by_cases h1 : tabSpend w k x = 1
  · have h2 : tabSpend w k x = c := by linarith
    exact ⟨x, hx, h2, fun _ _ _ => rfl⟩
  · have h2 : tabSpend w k x < 1 := lt_of_le_of_ne (le_trans hs c1) h1
    have hp : 0 < 1 - tabSpend w k x := by linarith
    have h3 : 0 ≤ c - tabSpend w k x := by linarith
    have h4 : c - tabSpend w k x ≤ 1 - tabSpend w k x := by linarith
    obtain ⟨d, d0, d1, hd⟩ :=
      share_exists (1 - tabSpend w k x) (c - tabSpend w k x) hp h3 h4
    obtain ⟨x', hv, hr, he⟩ := raise_review hx d0 d1
    have h5 := raise_spend w k hw hk d hr
    have h6 : tabSpend w k x' = c := by linarith
    exact ⟨x', hv, h6, he⟩

/-- The safeguard together with expenditure exactly c. -/
def ExactR {S N : Type} [Fintype S] [Fintype N] (ne : (Finset.univ : Finset S).Nonempty)
    (w : S → ℝ) (k : S → N → ℝ) (b : S → Bool) (c : ℝ) (x : Slot S N → ℝ) : Prop :=
  tabMean w k b x ≤ tabBayes ne w k ∧ tabSpend w k x = c

/-- For every partition and every budget c ≤ 1, requiring exact expenditure leaves the set
    of attainable safeguarded worst-class errors unchanged. -/
theorem exact_budget {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) {c : ℝ} (c1 : c ≤ 1)
    (b : S → Bool) (t : ℝ) :
    t ∈ TabVals ne k b (ExactR ne w k b c) ↔ t ∈ TabVals ne k b (BudgetR ne w k b c) := by
  constructor
  · intro h
    obtain ⟨x, hv, hR, ht⟩ := of_mem h
    have hB : BudgetR ne w k b c x := And.intro hR.1 (le_of_eq hR.2)
    exact mem_of ⟨x, hv, hB, ht⟩
  · intro h
    obtain ⟨x, hv, hR, ht⟩ := of_mem h
    obtain ⟨x', hv', hs, he⟩ := saturate_budget w k hw hk hv hR.2 c1
    have hc : ∀ y, tabClass k b x' y = tabClass k b x y := class_congr k b (he b)
    have hm : tabMean w k b x' ≤ tabBayes ne w k :=
      le_trans (le_of_eq (mean_congr w k b hc)) hR.1
    have hE : ExactR ne w k b c x' := And.intro hm hs
    exact mem_of ⟨x', hv', hE, (worst_congr ne k b hc).trans ht⟩

/-- Exact expenditure leaves the optimum over any class Q of partitions unchanged. This
    covers A(c) and AR(c) on every finite instance for budgets c ≤ 1. -/
theorem exact_optimum {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) {c : ℝ} (c1 : c ≤ 1)
    (Q : (S → Bool) → Prop) (s : ℝ) :
    IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, Q b ∧
      t ∈ TabVals ne k b (ExactR ne w k b c))) s ↔
    IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, Q b ∧
      t ∈ TabVals ne k b (BudgetR ne w k b c))) s := by
  refine least_congr (fun t => ?_) s
  constructor
  · intro h
    obtain ⟨b, hb, ht⟩ := of_mem h
    exact mem_of ⟨b, hb, (exact_budget ne w k hw hk c1 b t).1 ht⟩
  · intro h
    obtain ⟨b, hb, ht⟩ := of_mem h
    exact mem_of ⟨b, hb, (exact_budget ne w k hw hk c1 b t).2 ht⟩

/-- F* bounds the worst-class error of every safeguarded policy at every expenditure. -/
theorem star_le_worst {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) {best : ℝ}
    (hbest : IsLeast (StarG ne w k) best) {b : S → Bool} {x : Slot S N → ℝ}
    (hx : Valid x) (hm : tabMean w k b x ≤ tabBayes ne w k) :
    best ≤ tabWorst ne k b x := by
  obtain ⟨x', hv, hr, he⟩ := promote_full hx
  have hc : ∀ y, tabClass k b x' y = tabClass k b x y := class_congr k b (he b)
  have hm' : tabMean w k b x' ≤ tabBayes ne w k :=
    le_trans (le_of_eq (mean_congr w k b hc)) hm
  have hR : ConstR ne w k b 1 x' := And.intro hr hm'
  have h1 : tabWorst ne k b x' ∈ TabVals ne k b (ConstR ne w k b 1) :=
    mem_of ⟨x', hv, hR, rfl⟩
  have h2 : tabWorst ne k b x' ∈ StarG ne w k := mem_of ⟨b, h1⟩
  exact le_trans (least_le hbest h2) (le_of_eq (worst_congr ne k b hc))

/-- Targets below F* are infeasible for every partition at every expenditure. -/
theorem rate_infeasible {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) {best t : ℝ}
    (hbest : IsLeast (StarG ne w k) best) (ht : t < best) (b : S → Bool) (c : ℝ) :
    ¬ c ∈ RateVals ne w k b t := by
  intro h
  obtain ⟨x, hv, hm, hw, hs⟩ := of_mem h
  have h1 : best ≤ tabWorst ne k b x := star_le_worst ne w k hbest hv hm
  linarith

/-- A target is feasible for some partition and expenditure exactly when it is at least
    F*. -/
theorem rate_feasible_iff {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) {best t : ℝ}
    (hbest : IsLeast (StarG ne w k) best) :
    (∃ (b : S → Bool) (c : ℝ), c ∈ RateVals ne w k b t) ↔ best ≤ t := by
  constructor
  · intro h
    obtain ⟨b, c, hc⟩ := h
    by_cases hn : best ≤ t
    · exact hn
    · exact absurd hc (rate_infeasible ne w k hbest (not_le.mp hn) b c)
  · intro h
    obtain ⟨c, hc⟩ := (rate_attainment ne w k hbest (le_refl (0 : ℝ)) h).1
    obtain ⟨b, hb⟩ := of_mem hc.1
    exact ⟨b, c, hb⟩

/- The two-endpoint reduction on an arbitrary finite instance. The observation m has the
   distinct endpoints A m and C m, and no other label produces it. -/

/-- Unresolved fraction of a pair whose endpoints have bits p and q at review rate r. -/
noncomputable def gapOf (p q : Bool) (r : ℝ) : ℝ := if p = q then 1 else 1 - r

theorem gapOf_same {p q : Bool} (h : p = q) (r : ℝ) : gapOf p q r = 1 := by
  unfold gapOf
  exact if_pos h

theorem gapOf_diff {p q : Bool} (h : ¬ p = q) (r : ℝ) : gapOf p q r = 1 - r := by
  unfold gapOf
  exact if_neg h

theorem gapOf_nonneg (p q : Bool) {r : ℝ} (h : r ≤ 1) : 0 ≤ gapOf p q r := by
  by_cases hb : p = q
  · exact le_trans zero_le_one (le_of_eq (gapOf_same hb r).symm)
  · exact le_trans (sub_nonneg.mpr h) (le_of_eq (gapOf_diff hb r).symm)

theorem tab_miss_nonneg {S N : Type} [Fintype S] {x : Slot S N → ℝ} (hx : Valid x)
    (b : S → Bool) (y : S) (m : N) : 0 ≤ tabMiss b x y m := by
  have hr : 0 ≤ tabR x m := hx.1 (Sum.inl m)
  have hs : 0 ≤ 1 - tabR x m := sub_nonneg.mpr (hx.2.1 m)
  have hF : tabF x m y ≤ 1 := valid_le_one hx (Sum.inr (Sum.inl (m, y)))
  have hP : tabP x m (b y) y ≤ 1 := valid_le_one hx (Sum.inr (Sum.inr (m, (b y, y))))
  unfold tabMiss
  exact add_nonneg (mul_nonneg hs (sub_nonneg.mpr hF)) (mul_nonneg hr (sub_nonneg.mpr hP))

/-- The errors of two distinct labels on one observation sum to at least the unresolved
    fraction. -/
theorem tab_pair {S N : Type} [Fintype S] [DecidableEq S] {x : Slot S N → ℝ}
    (hx : Valid x) (b : S → Bool) (m : N) {a c : S} (hac : a ≠ c) :
    gapOf (b a) (b c) (tabR x m) ≤ tabMiss b x a m + tabMiss b x c m := by
  have r0 : 0 ≤ tabR x m := hx.1 (Sum.inl m)
  have r1 : 0 ≤ 1 - tabR x m := sub_nonneg.mpr (hx.2.1 m)
  have hf : tabF x m a + tabF x m c ≤ 1 :=
    le_trans (pair_le_sum (tabF x m) (fun y => hx.1 (Sum.inr (Sum.inl (m, y)))) hac)
      (le_of_eq (hx.2.2.1 m))
  have hF := mul_nonneg r1 (sub_nonneg.mpr hf)
  by_cases hb : b a = b c
  · have hg : tabP x m (b c) a + tabP x m (b c) c ≤ 1 :=
      le_trans (pair_le_sum (tabP x m (b c))
        (fun y => hx.1 (Sum.inr (Sum.inr (m, (b c, y))))) hac)
        (le_of_eq (hx.2.2.2 m (b c)))
    have hG := mul_nonneg r0 (sub_nonneg.mpr hg)
    rw [gapOf_same hb]
    unfold tabMiss
    rw [hb]
    linarith
  · have ga : tabP x m (b a) a ≤ 1 :=
      valid_le_one hx (Sum.inr (Sum.inr (m, (b a, a))))
    have gc : tabP x m (b c) c ≤ 1 :=
      valid_le_one hx (Sum.inr (Sum.inr (m, (b c, c))))
    have hA := mul_nonneg r0 (sub_nonneg.mpr ga)
    have hC := mul_nonneg r0 (sub_nonneg.mpr gc)
    rw [gapOf_diff hb]
    unfold tabMiss
    linarith

/-- Two-point decoders on the endpoints, with first-endpoint probabilities f and G. -/
theorem pair_table {S N : Type} [Fintype S] [DecidableEq S] {A C : N → S}
    (hAC : ∀ m, A m ≠ C m) {r f : N → ℝ} {G : N → Bool → ℝ} (r0 : ∀ m, 0 ≤ r m)
    (r1 : ∀ m, r m ≤ 1) (f0 : ∀ m, 0 ≤ f m) (f1 : ∀ m, f m ≤ 1)
    (g0 : ∀ m z, 0 ≤ G m z) (g1 : ∀ m z, G m z ≤ 1) :
    ∃ x : Slot S N → ℝ, Valid x ∧ (∀ m, tabR x m = r m) ∧ ∀ (b : S → Bool) (m : N),
      tabMiss b x (A m) m = (1 - r m) * (1 - f m) + r m * (1 - G m (b (A m))) ∧
      tabMiss b x (C m) m = (1 - r m) * f m + r m * G m (b (C m)) := by
  have fS : ∀ m, ∑ y : S, twoPt (A m) (C m) (f m) (1 - f m) y = 1 := by
    intro m
    rw [twoPt_total]
    linarith
  have gS : ∀ m z, ∑ y : S, twoPt (A m) (C m) (G m z) (1 - G m z) y = 1 := by
    intro m z
    rw [twoPt_total]
    linarith
  refine ⟨pack r (fun m => twoPt (A m) (C m) (f m) (1 - f m))
    (fun m z => twoPt (A m) (C m) (G m z) (1 - G m z)), ?_, fun m => rfl, ?_⟩
  · exact pack_valid r0 r1
      (fun m y => twoPt_nonneg (A m) (C m) (f0 m) (sub_nonneg.mpr (f1 m)) y) fS
      (fun m z y => twoPt_nonneg (A m) (C m) (g0 m z) (sub_nonneg.mpr (g1 m z)) y) gS
  · intro b m
    have e : ∀ y : S, tabMiss b (pack r (fun m => twoPt (A m) (C m) (f m) (1 - f m))
        (fun m z => twoPt (A m) (C m) (G m z) (1 - G m z))) y m =
        (1 - r m) * (1 - twoPt (A m) (C m) (f m) (1 - f m) y) +
          r m * (1 - twoPt (A m) (C m) (G m (b y)) (1 - G m (b y)) y) := fun y => rfl
    constructor
    · rw [e (A m), twoPt_l (hAC m), twoPt_l (hAC m)]
    · rw [e (C m), twoPt_r (hAC m), twoPt_r (hAC m)]
      linarith

/-- A share of s equal to e, including the case s = 0. -/
theorem share_or_zero (s e : ℝ) (e0 : 0 ≤ e) (es : e ≤ s) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ s * z = e := by
  by_cases hs : s = 0
  · have h : s * 0 = e := by
      have h1 : e = 0 := by linarith
      rw [h1, mul_zero]
    exact ⟨0, le_rfl, zero_le_one, h⟩
  · exact share_exists s e (lt_of_le_of_ne (le_trans e0 es) (fun h => hs h.symm)) e0 es

/-- On one observation every split of the unresolved fraction is realized: cut pairs decode
    the bit, uncut pairs use the same guess on both branches. -/
theorem bit_split (p q : Bool) (r e : ℝ) (e0 : 0 ≤ e) (es : e ≤ gapOf p q r) :
    ∃ (f : ℝ) (G : Bool → ℝ), 0 ≤ f ∧ f ≤ 1 ∧ (∀ t, 0 ≤ G t ∧ G t ≤ 1) ∧
      (1 - r) * (1 - f) + r * (1 - G p) = e ∧
      (1 - r) * f + r * G q = gapOf p q r - e := by
  by_cases h : p = q
  · rw [gapOf_same h] at es
    have h1 : 0 ≤ 1 - e := by linarith
    have h2 : 1 - e ≤ 1 := by linarith
    have h3 : (1 - r) * (1 - (1 - e)) + r * (1 - (1 - e)) = e := by linarith
    have h4 : (1 - r) * (1 - e) + r * (1 - e) = gapOf p q r - e := by
      rw [gapOf_same h]
      linarith
    exact ⟨1 - e, fun _ => 1 - e, h1, h2, fun _ => ⟨h1, h2⟩, h3, h4⟩
  · rw [gapOf_diff h] at es
    obtain ⟨z, z0, z1, hz⟩ := share_or_zero (1 - r) e e0 es
    have h1 : 0 ≤ 1 - z := by linarith
    have h2 : 1 - z ≤ 1 := by linarith
    have h3 : (1 - r) * (1 - (1 - z)) + r * (1 - hit p p) = e := by
      rw [hit_self]
      linarith
    have h4 : (1 - r) * (1 - z) + r * hit p q = gapOf p q r - e := by
      rw [hit_ne h, gapOf_diff h]
      linarith
    exact ⟨1 - z, hit p, h1, h2, fun t => hit_bounds p t, h3, h4⟩

/-- Every family of nonnegative endpoint-error splits summing to the unresolved fractions is
    realized by one policy with the prescribed review rates. -/
theorem split_realized {S N : Type} [Fintype S] [DecidableEq S] {A C : N → S}
    (hAC : ∀ m, A m ≠ C m) (b : S → Bool) (r e : N → ℝ) (r0 : ∀ m, 0 ≤ r m)
    (r1 : ∀ m, r m ≤ 1) (e0 : ∀ m, 0 ≤ e m)
    (es : ∀ m, e m ≤ gapOf (b (A m)) (b (C m)) (r m)) :
    ∃ x : Slot S N → ℝ, Valid x ∧ (∀ m, tabR x m = r m) ∧
      ∀ m, tabMiss b x (A m) m = e m ∧
        tabMiss b x (C m) m = gapOf (b (A m)) (b (C m)) (r m) - e m := by
  have h := fun m : N => bit_split (b (A m)) (b (C m)) (r m) (e m) (e0 m) (es m)
  obtain ⟨f, G, hz⟩ : ∃ (f : N → ℝ) (G : N → Bool → ℝ), ∀ m, 0 ≤ f m ∧ f m ≤ 1 ∧
      (∀ t, 0 ≤ G m t ∧ G m t ≤ 1) ∧
      (1 - r m) * (1 - f m) + r m * (1 - G m (b (A m))) = e m ∧
      (1 - r m) * f m + r m * G m (b (C m)) =
        gapOf (b (A m)) (b (C m)) (r m) - e m :=
    ⟨fun m => Classical.choose (h m),
      fun m => Classical.choose (Classical.choose_spec (h m)),
      fun m => Classical.choose_spec (Classical.choose_spec (h m))⟩
  obtain ⟨x, hx, hr, hm⟩ := pair_table hAC r0 r1 (fun m => (hz m).1)
    (fun m => (hz m).2.1) (fun m t => ((hz m).2.2.1 t).1) (fun m t => ((hz m).2.2.1 t).2)
  exact ⟨x, hx, hr, fun m => ⟨(hm b m).1.trans (hz m).2.2.2.1,
    (hm b m).2.trans (hz m).2.2.2.2⟩⟩

/- Mean error for a fixed partition and router. -/

theorem sum_pair {S : Type} [Fintype S] [DecidableEq S] {a c : S} (hac : a ≠ c)
    (F : S → ℝ) (h : ∀ y, ¬ y = a → ¬ y = c → F y = 0) :
    ∑ y : S, F y = F a + F c := by
  have e : ∀ y, F y = twoPt a c (F a) (F c) y := by
    intro y
    by_cases h1 : y = a
    · rw [h1, twoPt_l hac]
    · by_cases h2 : y = c
      · rw [h2, twoPt_r hac]
      · rw [h y h1 h2, twoPt_o h1 h2]
  have h1 : ∑ y : S, F y = ∑ y : S, twoPt a c (F a) (F c) y :=
    Finset.sum_congr rfl (fun y _ => e y)
  exact h1.trans (twoPt_total a c (F a) (F c))

theorem mean_pair {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (b : S → Bool) (x : Slot S N → ℝ) {A C : N → S}
    (hAC : ∀ m, A m ≠ C m) (hk0 : ∀ y m, ¬ y = A m → ¬ y = C m → k y m = 0) :
    tabMean w k b x = ∑ m : N, (w (A m) * k (A m) m * tabMiss b x (A m) m +
      w (C m) * k (C m) m * tabMiss b x (C m) m) := by
  have h1 : ∀ y, w y * tabClass k b x y = ∑ m : N, w y * k y m * tabMiss b x y m := by
    intro y
    unfold tabClass
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl
      (fun m _ => (mul_assoc (w y) (k y m) (tabMiss b x y m)).symm)
  have h2 : ∀ m, ∑ y : S, w y * k y m * tabMiss b x y m =
      w (A m) * k (A m) m * tabMiss b x (A m) m +
        w (C m) * k (C m) m * tabMiss b x (C m) m := by
    intro m
    have h3 : ∀ y, ¬ y = A m → ¬ y = C m → w y * k y m * tabMiss b x y m = 0 := by
      intro y ha hc
      rw [hk0 y m ha hc, mul_zero, zero_mul]
    exact sum_pair (hAC m) (fun y => w y * k y m * tabMiss b x y m) h3
  have h4 : tabMean w k b x = ∑ y : S, ∑ m : N, w y * k y m * tabMiss b x y m := by
    unfold tabMean
    exact Finset.sum_congr rfl (fun y _ => h1 y)
  have h5 : ∑ y : S, ∑ m : N, w y * k y m * tabMiss b x y m =
      ∑ m : N, ∑ y : S, w y * k y m * tabMiss b x y m := Finset.sum_comm
  have h6 : ∑ m : N, ∑ y : S, w y * k y m * tabMiss b x y m =
      ∑ m : N, (w (A m) * k (A m) m * tabMiss b x (A m) m +
        w (C m) * k (C m) m * tabMiss b x (C m) m) :=
    Finset.sum_congr rfl (fun m _ => h2 m)
  exact h4.trans (h5.trans h6)

theorem min_split {p q g s t : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (s0 : 0 ≤ s) (t0 : 0 ≤ t)
    (h : g ≤ s + t) : min p q * g ≤ p * s + q * t := by
  have h0 : 0 ≤ min p q := le_min p0 q0
  have h1 := mul_nonneg h0 (sub_nonneg.mpr h)
  have h2 := mul_nonneg (sub_nonneg.mpr (min_le_left p q)) s0
  have h3 := mul_nonneg (sub_nonneg.mpr (min_le_right p q)) t0
  linarith

/-- Each pair contributes at least its smaller joint mass times its unresolved fraction. -/
theorem mean_floor {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hk : ∀ y m, 0 ≤ k y m) {A C : N → S}
    (hAC : ∀ m, A m ≠ C m) (hk0 : ∀ y m, ¬ y = A m → ¬ y = C m → k y m = 0)
    (b : S → Bool) {x : Slot S N → ℝ} (hx : Valid x) :
    ∑ m : N, min (w (A m) * k (A m) m) (w (C m) * k (C m) m) *
      gapOf (b (A m)) (b (C m)) (tabR x m) ≤ tabMean w k b x := by
  have hp : ∀ m, min (w (A m) * k (A m) m) (w (C m) * k (C m) m) *
      gapOf (b (A m)) (b (C m)) (tabR x m) ≤
      w (A m) * k (A m) m * tabMiss b x (A m) m +
        w (C m) * k (C m) m * tabMiss b x (C m) m := fun m =>
    min_split (mul_nonneg (hw0 (A m)) (hk (A m) m)) (mul_nonneg (hw0 (C m)) (hk (C m) m))
      (tab_miss_nonneg hx b (A m) m) (tab_miss_nonneg hx b (C m) m)
      (tab_pair hx b m (hAC m))
  rw [mean_pair w k b x hAC hk0]
  exact Finset.sum_le_sum (fun m _ => hp m)

theorem cheap_split (p q g : ℝ) (g0 : 0 ≤ g) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ g ∧ p * e + q * (g - e) = min p q * g := by
  by_cases h : p ≤ q
  · have h1 : p * g + q * (g - g) = min p q * g := by
      rw [min_eq_left h]
      linarith
    exact ⟨g, g0, le_rfl, h1⟩
  · have h1 : p * 0 + q * (g - 0) = min p q * g := by
      rw [min_eq_right (le_of_lt (not_le.mp h))]
      linarith
    exact ⟨0, le_rfl, g0, h1⟩

/-- The bound of mean_floor is attained for every partition and router. -/
theorem mean_floor_attained {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (w : S → ℝ) (k : S → N → ℝ) {A C : N → S} (hAC : ∀ m, A m ≠ C m)
    (hk0 : ∀ y m, ¬ y = A m → ¬ y = C m → k y m = 0) (b : S → Bool) (r : N → ℝ)
    (r0 : ∀ m, 0 ≤ r m) (r1 : ∀ m, r m ≤ 1) :
    ∃ x : Slot S N → ℝ, Valid x ∧ (∀ m, tabR x m = r m) ∧
      tabMean w k b x = ∑ m : N, min (w (A m) * k (A m) m) (w (C m) * k (C m) m) *
        gapOf (b (A m)) (b (C m)) (r m) := by
  have h := fun m : N => cheap_split (w (A m) * k (A m) m) (w (C m) * k (C m) m)
    (gapOf (b (A m)) (b (C m)) (r m)) (gapOf_nonneg (b (A m)) (b (C m)) (r1 m))
  obtain ⟨e, he⟩ : ∃ e : N → ℝ, ∀ m, 0 ≤ e m ∧
      e m ≤ gapOf (b (A m)) (b (C m)) (r m) ∧
      w (A m) * k (A m) m * e m +
        w (C m) * k (C m) m * (gapOf (b (A m)) (b (C m)) (r m) - e m) =
        min (w (A m) * k (A m) m) (w (C m) * k (C m) m) *
          gapOf (b (A m)) (b (C m)) (r m) :=
    ⟨fun m => Classical.choose (h m), fun m => Classical.choose_spec (h m)⟩
  obtain ⟨x, hx, hr, hm⟩ := split_realized hAC b r e r0 r1 (fun m => (he m).1)
    (fun m => (he m).2.1)
  have hp : ∀ m, w (A m) * k (A m) m * tabMiss b x (A m) m +
      w (C m) * k (C m) m * tabMiss b x (C m) m =
      min (w (A m) * k (A m) m) (w (C m) * k (C m) m) *
        gapOf (b (A m)) (b (C m)) (r m) := by
    intro m
    rw [(hm m).1, (hm m).2]
    exact (he m).2.2
  refine ⟨x, hx, hr, ?_⟩
  rw [mean_pair w k b x hAC hk0]
  exact Finset.sum_congr rfl (fun m _ => hp m)

/- Reduction of the design problem at a fixed partition to rates and error splits. -/

theorem trim_split {g s t : ℝ} (g0 : 0 ≤ g) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (h : g ≤ s + t) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ g ∧ e ≤ s ∧ g - e ≤ t := by
  by_cases hs : s ≤ g
  · have h1 : g - s ≤ t := by linarith
    exact ⟨s, s0, hs, le_rfl, h1⟩
  · have h1 : g - g ≤ t := by linarith
    exact ⟨g, g0, le_rfl, le_of_lt (not_le.mp hs), h1⟩

/-- The endpoint errors of any policy dominate a split of the unresolved fractions. -/
theorem tight_split {S N : Type} [Fintype S] [DecidableEq S] {x : Slot S N → ℝ}
    (hx : Valid x) (b : S → Bool) {A C : N → S} (hAC : ∀ m, A m ≠ C m) :
    ∃ e : N → ℝ, ∀ m, 0 ≤ e m ∧ e m ≤ gapOf (b (A m)) (b (C m)) (tabR x m) ∧
      e m ≤ tabMiss b x (A m) m ∧
      gapOf (b (A m)) (b (C m)) (tabR x m) - e m ≤ tabMiss b x (C m) m := by
  have h := fun m : N => trim_split (gapOf_nonneg (b (A m)) (b (C m)) (hx.2.1 m))
    (tab_miss_nonneg hx b (A m) m) (tab_miss_nonneg hx b (C m) m)
    (tab_pair hx b m (hAC m))
  exact ⟨fun m => Classical.choose (h m), fun m => Classical.choose_spec (h m)⟩

/-- Class error determined by review rates r and first-endpoint errors e. -/
noncomputable def pairClass {S N : Type} [DecidableEq S] [Fintype N] (k : S → N → ℝ)
    (A C : N → S) (b : S → Bool) (r e : N → ℝ) (y : S) : ℝ :=
  ∑ m : N, k y m * twoPt (A m) (C m) (e m) (gapOf (b (A m)) (b (C m)) (r m) - e m) y

theorem pairClass_le {S N : Type} [DecidableEq S] [Fintype N] {k : S → N → ℝ}
    (hk : ∀ y m, 0 ≤ k y m) {A C : N → S} (hAC : ∀ m, A m ≠ C m)
    (hk0 : ∀ y m, ¬ y = A m → ¬ y = C m → k y m = 0) {b : S → Bool}
    {x : Slot S N → ℝ} (r e : N → ℝ) (h1 : ∀ m, e m ≤ tabMiss b x (A m) m)
    (h2 : ∀ m, gapOf (b (A m)) (b (C m)) (r m) - e m ≤ tabMiss b x (C m) m) (y : S) :
    pairClass k A C b r e y ≤ tabClass k b x y := by
  have hp : ∀ m, k y m * twoPt (A m) (C m) (e m)
      (gapOf (b (A m)) (b (C m)) (r m) - e m) y ≤ k y m * tabMiss b x y m := by
    intro m
    by_cases ha : y = A m
    · rw [ha, twoPt_l (hAC m)]
      exact mul_le_mul_of_nonneg_left (h1 m) (hk (A m) m)
    · by_cases hc : y = C m
      · rw [hc, twoPt_r (hAC m)]
        exact mul_le_mul_of_nonneg_left (h2 m) (hk (C m) m)
      · have hz := hk0 y m ha hc
        exact le_of_eq (by rw [hz, zero_mul, zero_mul])
  unfold pairClass tabClass
  exact Finset.sum_le_sum (fun m _ => hp m)

theorem pairClass_eq {S N : Type} [DecidableEq S] [Fintype N] {k : S → N → ℝ}
    {A C : N → S} (hAC : ∀ m, A m ≠ C m)
    (hk0 : ∀ y m, ¬ y = A m → ¬ y = C m → k y m = 0) {b : S → Bool}
    {x : Slot S N → ℝ} (r e : N → ℝ)
    (hm : ∀ m, tabMiss b x (A m) m = e m ∧
      tabMiss b x (C m) m = gapOf (b (A m)) (b (C m)) (r m) - e m) (y : S) :
    tabClass k b x y = pairClass k A C b r e y := by
  have hp : ∀ m, k y m * tabMiss b x y m = k y m * twoPt (A m) (C m) (e m)
      (gapOf (b (A m)) (b (C m)) (r m) - e m) y := by
    intro m
    by_cases ha : y = A m
    · rw [ha, (hm m).1, twoPt_l (hAC m)]
    · by_cases hc : y = C m
      · rw [hc, (hm m).2, twoPt_r (hAC m)]
      · rw [hk0 y m ha hc, zero_mul, zero_mul]
  unfold pairClass tabClass
  exact Finset.sum_congr rfl (fun m _ => hp m)

/-- Decision-rule reduction. For a fixed partition, class errors at most t, mean error at
    most g and expenditure at most c are jointly feasible for randomized policies exactly
    when they are feasible for review rates together with splits of the unresolved
    fractions between the two endpoints. -/
theorem pair_program {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hk : ∀ y m, 0 ≤ k y m) {A C : N → S}
    (hAC : ∀ m, A m ≠ C m) (hk0 : ∀ y m, ¬ y = A m → ¬ y = C m → k y m = 0)
    (b : S → Bool) (t g c : ℝ) :
    (∃ x : Slot S N → ℝ, Valid x ∧ (∀ y, tabClass k b x y ≤ t) ∧
      tabMean w k b x ≤ g ∧ tabSpend w k x ≤ c) ↔
    (∃ r e : N → ℝ, (∀ m, 0 ≤ r m ∧ r m ≤ 1) ∧
      (∀ m, 0 ≤ e m ∧ e m ≤ gapOf (b (A m)) (b (C m)) (r m)) ∧
      (∀ y, pairClass k A C b r e y ≤ t) ∧
      (∑ y : S, w y * pairClass k A C b r e y) ≤ g ∧
      (∑ m : N, (∑ y : S, w y * k y m) * r m) ≤ c) := by
  constructor
  · intro h
    obtain ⟨x, hx, ht, hg, hc⟩ := h
    obtain ⟨e, he⟩ := tight_split hx b hAC
    have hcl : ∀ y, pairClass k A C b (tabR x) e y ≤ tabClass k b x y := fun y =>
      pairClass_le hk hAC hk0 (tabR x) e (fun m => (he m).2.2.1) (fun m => (he m).2.2.2) y
    have hm : (∑ y : S, w y * pairClass k A C b (tabR x) e y) ≤ tabMean w k b x := by
      unfold tabMean
      exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hcl y) (hw0 y))
    have hr : ∀ m, 0 ≤ tabR x m ∧ tabR x m ≤ 1 := fun m =>
      ⟨hx.1 (Sum.inl m), hx.2.1 m⟩
    exact ⟨tabR x, e, hr, fun m => ⟨(he m).1, (he m).2.1⟩,
      fun y => le_trans (hcl y) (ht y), le_trans hm hg, hc⟩
  · intro h
    obtain ⟨r, e, hr, he, ht, hg, hc⟩ := h
    obtain ⟨x, hx, hx1, hm⟩ := split_realized hAC b r e (fun m => (hr m).1)
      (fun m => (hr m).2) (fun m => (he m).1) (fun m => (he m).2)
    have hcl : ∀ y, tabClass k b x y = pairClass k A C b r e y := fun y =>
      pairClass_eq hAC hk0 r e hm y
    have h1 : tabMean w k b x = ∑ y : S, w y * pairClass k A C b r e y := by
      unfold tabMean
      exact Finset.sum_congr rfl (fun y _ => congrArg (fun z : ℝ => w y * z) (hcl y))
    have h2 : tabSpend w k x = ∑ m : N, (∑ y : S, w y * k y m) * r m := by
      unfold tabSpend
      exact Finset.sum_congr rfl
        (fun m _ => congrArg (fun z : ℝ => (∑ y : S, w y * k y m) * z) (hx1 m))
    exact ⟨x, hx, fun y => le_trans (le_of_eq (hcl y)) (ht y),
      le_trans (le_of_eq h1) hg, le_trans (le_of_eq h2) hc⟩

/- The eight-class purchase rates are the general purchase rates of that instance. -/

/-- The table holding an eight-class policy. -/
noncomputable def polTab (p : Policy) : Slot Label Obs → ℝ := pack p.r p.free p.paid

theorem polTab_valid (p : Policy) : Valid (polTab p) :=
  pack_valid p.r0 p.r1 p.free0 p.freeS p.paid0 p.paidS

theorem polTab_mean (b : Label → Bool) (p : Policy) :
    tabMean (fun _ : Label => (1 / 8 : ℝ)) K b (polTab p) = meanErr b p := rfl

theorem polTab_worst (b : Label → Bool) (p : Policy) :
    tabWorst label_ne K b (polTab p) = worstErr b p := rfl

theorem polTab_spend (p : Policy) :
    tabSpend (fun _ : Label => (1 / 8 : ℝ)) K (polTab p) = spend p := rfl

theorem tabBayes_eight :
    tabBayes label_ne (fun _ : Label => (1 / 8 : ℝ)) K = freeBayes := rfl

theorem rate_member_iff (b : Label → Bool) (t c : ℝ) :
    (∃ p : Policy, Safe b p ∧ worstErr b p ≤ t ∧ spend p = c) ↔
      c ∈ RateVals label_ne (fun _ : Label => (1 / 8 : ℝ)) K b t := by
  constructor
  · intro h
    obtain ⟨p, hs, hw, hc⟩ := h
    have h1 : tabMean (fun _ : Label => (1 / 8 : ℝ)) K b (polTab p) ≤
        tabBayes label_ne (fun _ : Label => (1 / 8 : ℝ)) K := by
      rw [polTab_mean, tabBayes_eight]
      exact hs
    have h2 : tabWorst label_ne K b (polTab p) ≤ t :=
      le_trans (le_of_eq (polTab_worst b p)) hw
    have h3 : tabSpend (fun _ : Label => (1 / 8 : ℝ)) K (polTab p) = c :=
      (polTab_spend p).trans hc
    exact mem_of ⟨polTab p, polTab_valid p, h1, h2, h3⟩
  · intro h
    obtain ⟨x, hv, hm, hw, hc⟩ := of_mem h
    have h1 : Safe b (tabPol x hv) := hm
    have h2 : worstErr b (tabPol x hv) ≤ t := hw
    have h3 : spend (tabPol x hv) = c := hc
    exact ⟨tabPol x hv, h1, h2, h3⟩

theorem joint_rates_iff (t c : ℝ) : c ∈ JointRates t ↔
    ∃ b : Label → Bool, c ∈ RateVals label_ne (fun _ : Label => (1 / 8 : ℝ)) K b t := by
  constructor
  · intro h
    obtain ⟨b, p, hp⟩ := of_mem h
    exact ⟨b, (rate_member_iff b t c).1 ⟨p, hp⟩⟩
  · intro h
    obtain ⟨b, hb⟩ := h
    obtain ⟨p, hp⟩ := (rate_member_iff b t c).2 hb
    exact mem_of ⟨b, p, hp⟩

theorem star_iff (t : ℝ) :
    t ∈ StarG label_ne (fun _ : Label => (1 / 8 : ℝ)) K ↔ t ∈ FullAll := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := of_mem h
    have h1 : t ∈ FullVals b := by
      rw [full_vals_eq b]
      exact hb
    exact mem_of ⟨b, h1⟩
  · intro h
    obtain ⟨b, hb⟩ := of_mem h
    rw [full_vals_eq b] at hb
    exact mem_of ⟨b, hb⟩

theorem eight_star : IsLeast (StarG label_ne (fun _ : Label => (1 / 8 : ℝ)) K) (1 / 8) :=
  (least_congr star_iff (1 / 8)).2 full_optimum

/-- The general tolerance class agrees with eligibility on the eight-class instance. -/
theorem near_iff (tol : ℝ) (b : Label → Bool) :
    NearG label_ne (fun _ : Label => (1 / 8 : ℝ)) K tol b ↔ Eligible tol b := by
  constructor
  · intro h
    obtain ⟨best, t, h1, h2, h3⟩ := h
    have h4 : t ∈ FullVals b := by
      rw [full_vals_eq b]
      exact h2.1
    exact ⟨best, (least_congr star_iff best).1 h1, t, h4, h3⟩
  · intro h
    obtain ⟨best, h1, t, ht, hle⟩ := h
    have h2 := optFull_spec b
    have h3 : optFull b ≤ t := least_le h2 ht
    rw [full_vals_eq b] at h2
    exact ⟨best, optFull b, (least_congr star_iff best).2 h1, h2, le_trans h3 hle⟩

theorem restricted_rates_iff (tol t c : ℝ) : c ∈ RestrictedRates tol t ↔
    ∃ b : Label → Bool, NearG label_ne (fun _ : Label => (1 / 8 : ℝ)) K tol b ∧
      c ∈ RateVals label_ne (fun _ : Label => (1 / 8 : ℝ)) K b t := by
  constructor
  · intro h
    obtain ⟨b, p, hb, hp⟩ := of_mem h
    exact ⟨b, (near_iff tol b).2 hb, (rate_member_iff b t c).1 ⟨p, hp⟩⟩
  · intro h
    obtain ⟨b, hb, hc⟩ := h
    obtain ⟨p, hp⟩ := (rate_member_iff b t c).2 hc
    exact mem_of ⟨b, p, (near_iff tol b).1 hb, hp⟩

/-- On the eight-class instance both purchase rates are attained at every target of at least
    1/8, and no expenditure reaches a target below 1/8. -/
theorem rates_eight {tol t : ℝ} (htol : 0 ≤ tol) :
    (1 / 8 ≤ t → (∃ c, IsLeast (JointRates t) c) ∧
      (∃ c, IsLeast (RestrictedRates tol t) c)) ∧
    (t < 1 / 8 → ∀ c, ¬ c ∈ JointRates t) := by
  constructor
  · intro ht
    obtain ⟨h1, h2⟩ := rate_attainment label_ne (fun _ : Label => (1 / 8 : ℝ)) K
      eight_star htol ht
    obtain ⟨c, hc⟩ := h1
    obtain ⟨d, hd⟩ := h2
    obtain ⟨b1, hb1⟩ := of_mem hc.1
    obtain ⟨b2, hb2⟩ := of_mem hd.1
    have h3 : IsLeast (JointRates t) c :=
      least_mk ((joint_rates_iff t c).2 ⟨b1, hb1⟩)
        (fun s hs => least_le hc (mem_of ((joint_rates_iff t s).1 hs)))
    have h4 : IsLeast (RestrictedRates tol t) d :=
      least_mk ((restricted_rates_iff tol t d).2 ⟨b2, hb2⟩)
        (fun s hs => least_le hd (mem_of ((restricted_rates_iff tol t s).1 hs)))
    exact ⟨⟨c, h3⟩, ⟨d, h4⟩⟩
  · intro ht c h
    obtain ⟨b, hb⟩ := (joint_rates_iff t c).1 h
    exact rate_infeasible label_ne (fun _ : Label => (1 / 8 : ℝ)) K eight_star ht b c hb

/- Ten-class restricted optimum with the safeguard removed. -/

/-- The restricted problem with the safeguard removed. -/
def RelaxedRestricted2 (tol c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (b : Label2 → Bool) (p : Policy2),
    Eligible2 tol b ∧ spend2 p ≤ c ∧ worstErr2 b p = t)

theorem relaxed_restricted2_lower (b : Label2 → Bool) (p : Policy2)
    (h4 : crossCount (oldB b) = 4) (hs : spend2 p ≤ 1 / 2) :
    23 / 104 ≤ worstErr2 b p := by
  have h1 := refined_bound (oldB b) (oldPol p)
  have h2 := old_mean_le b p
  have h3 := new_pair b p
  have h5 := class_le_worst2 b p (Sum.inr false)
  have h6 := class_le_worst2 b p (Sum.inr true)
  have h7 := spend2_eq p
  have h8 : (crossCount (oldB b) : ℝ) = 4 := by simp [h4]
  rw [h8] at h1
  linarith

/-- Without the safeguard the ten-class restricted optimum is 23/104 for every tolerance in
    [0, 1/40). -/
theorem relaxed_restricted2_half {tol : ℝ} (htol0 : 0 ≤ tol) (htol1 : tol < 1 / 40) :
    IsLeast (RelaxedRestricted2 tol (1 / 2)) (23 / 104) := by
  refine least_mk ?_ ?_
  · obtain ⟨p, hy, hU, hV, hs⟩ := parity2_policy (extend2 parityP) (extend2_split parityP)
      parity2_cross parity2_cycle (14 / 39) (29 / 52) (1 / 2) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have a1 : ∀ y : Label, classErr2 (extend2 parityP) p (Sum.inl y) ≤ 23 / 104 := by
      intro y
      have h := hy y
      linarith
    have a2 : classErr2 (extend2 parityP) p (Sum.inr false) = 23 / 104 := by linarith
    have a3 : classErr2 (extend2 parityP) p (Sum.inr true) ≤ 23 / 104 := by linarith
    have a4 : spend2 p ≤ 1 / 2 := by linarith
    have hw : worstErr2 (extend2 parityP) p = 23 / 104 :=
      worst2_eq (Sum.inr false) (class2_all a1 (le_of_eq a2) a3) a2
    have hb : Eligible2 tol (extend2 parityP) :=
      (eligible2_iff htol0 htol1 (extend2 parityP)).2
        ⟨⟨parity2_cross, parity2_cycle⟩, extend2_split parityP⟩
    exact mem_of ⟨extend2 parityP, p, hb, a4, hw⟩
  · intro t ht
    obtain ⟨b, p, hb, hs, hw⟩ := of_mem ht
    have h4 := ((eligible2_iff htol0 htol1 b).1 hb).1.1
    have h5 := relaxed_restricted2_lower b p h4 hs
    linarith

end PairReview

namespace PairReview

/- Exogenous eight-class lotteries whose draw probabilities are all rational. The infimum is
   the real-weight optimum. On [0, 1/40] it is attained exactly at rational tolerances.
   No indexed theorem is used. -/

/-- The real number x is rational. -/
def RatReal (x : ℝ) : Prop := ∃ q : Rat, (q : ℝ) = x

theorem rat_zero : RatReal 0 := ⟨0, Rat.cast_zero⟩

theorem rat_one : RatReal 1 := ⟨1, Rat.cast_one⟩

theorem rat_add {x y : ℝ} (hx : RatReal x) (hy : RatReal y) : RatReal (x + y) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  refine ⟨p + q, ?_⟩
  rw [Rat.cast_add, hp, hq]

theorem rat_mul {x y : ℝ} (hx : RatReal x) (hy : RatReal y) : RatReal (x * y) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  refine ⟨p * q, ?_⟩
  rw [Rat.cast_mul, hp, hq]

theorem rat_one_sub {x : ℝ} (hx : RatReal x) : RatReal (1 - x) := by
  obtain ⟨p, hp⟩ := hx
  refine ⟨1 - p, ?_⟩
  rw [Rat.cast_sub, Rat.cast_one, hp]

theorem rat_nat (n : ℕ) : RatReal (n : ℝ) := by
  refine ⟨(n : Rat), ?_⟩
  simp

theorem rat_sum {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, RatReal (f i)) :
    RatReal (∑ i : I, f i) :=
  Finset.sum_induction f RatReal (fun _ _ hx hy => rat_add hx hy) rat_zero (fun i _ => h i)

theorem rat_twoPt {I : Type} [DecidableEq I] {a c : I} {x y : ℝ} (hx : RatReal x)
    (hy : RatReal y) (i : I) : RatReal (twoPt a c x y i) := by
  unfold twoPt
  refine rat_add ?_ ?_
  · by_cases h : i = a
    · rw [if_pos h]
      exact hx
    · rw [if_neg h]
      exact rat_zero
  · by_cases h : i = c
    · rw [if_pos h]
      exact hy
    · rw [if_neg h]
      exact rat_zero

/-- Joint independence together with rational draw probabilities. -/
def RatInd (L : Lottery) : Prop := IndepAll L ∧ ∀ b : Cut, RatReal (wt L b)

/-- Expected number of uncut cross pairs. -/
noncomputable def crossMean (L : Lottery) : ℝ := ∑ b : Cut, wt L b * (crossCount b : ℝ)

/-- With rational weights the expected count is rational. -/
theorem rat_cross {L : Lottery} (h : ∀ b : Cut, RatReal (wt L b)) :
    RatReal (crossMean L) := by
  unfold crossMean
  exact rat_sum (fun b => rat_mul (h b) (rat_nat (crossCount b)))

/-- The full-review error of a lottery bounds its expected number of uncut cross pairs. -/
theorem cross_full {L : Lottery} (hI : IndepAll L) (f : Cut → Policy)
    (hr : ∀ b m, (f b).r m = 1) : 24 - crossMean L ≤ 160 * lotWorst L f := by
  have hpt : ∀ b : Cut, (24 : ℝ) ≤ (crossCount b : ℝ) + 160 * meanErr b (f b) := by
    intro b
    have h1 := const_bound b (f b) 1 (hr b)
    have h2 := count_tri b
    linarith
  have havg : (24 : ℝ) ≤
      ∑ b : Cut, wt L b * ((crossCount b : ℝ) + 160 * meanErr b (f b)) :=
    avg_lower (wt L) (fun b : Cut => (crossCount b : ℝ) + 160 * meanErr b (f b)) 24
      (wt_nonneg L) (wt_sum L) hpt
  have hmix : ∑ b : Cut, wt L b * ((crossCount b : ℝ) + 160 * meanErr b (f b)) =
      crossMean L + 160 * lotMean L f := by
    rw [mean_indep hI f]
    exact mix2 (wt L) (fun b : Cut => (crossCount b : ℝ))
      (fun b : Cut => meanErr b (f b)) 160
  have hw := lot_mean_le L f
  rw [hmix] at havg
  linarith

/-- At combined expenditure at most one half the expected number of uncut cross pairs
    bounds the combined worst-class error from below. -/
theorem cross_half {L : Lottery} (hI : IndepAll L) (p : Cut → Policy)
    (hs : lotSpend L p ≤ 1 / 2) : 3 / 20 + crossMean L / 80 ≤ lotWorst L p := by
  have hpt : ∀ b : Cut, (24 : ℝ) ≤
      80 * meanErr b (p b) + 24 * spend (p b) + (-1) * (crossCount b : ℝ) := by
    intro b
    have h1 := refined_bound b (p b)
    linarith
  have havg : (24 : ℝ) ≤ ∑ b : Cut, wt L b *
      (80 * meanErr b (p b) + 24 * spend (p b) + (-1) * (crossCount b : ℝ)) :=
    avg_lower (wt L) (fun b : Cut =>
      80 * meanErr b (p b) + 24 * spend (p b) + (-1) * (crossCount b : ℝ)) 24
      (wt_nonneg L) (wt_sum L) hpt
  have hmix : ∑ b : Cut, wt L b *
      (80 * meanErr b (p b) + 24 * spend (p b) + (-1) * (crossCount b : ℝ)) =
      80 * lotMean L p + 24 * lotSpend L p + (-1) * crossMean L := by
    rw [mean_indep hI p, spend_indep (indep_obs hI) p]
    exact lin3 (wt L) (fun b : Cut => meanErr b (p b)) (fun b : Cut => spend (p b))
      (fun b : Cut => (crossCount b : ℝ)) 80 24 (-1)
  have hw := lot_mean_le L p
  rw [hmix] at havg
  linarith

/-- Rational weights are an additional restriction on exogenous lotteries. -/
theorem rat_forget {tol c t : ℝ} (h : LotFeas RatInd tol c t) :
    LotFeas IndepAll tol c t := by
  obtain ⟨L, p, hI, hrest⟩ := h
  exact ⟨L, p, hI.1, hrest⟩

/-- Every feasible error is separated from the real-weight optimum by a rational count. -/
theorem rat_lower {tol t : ℝ} (h : LotFeas RatInd tol (1 / 2) t) :
    ∃ q : Rat, 4 - 160 * tol ≤ (q : ℝ) ∧ 3 / 20 + (q : ℝ) / 80 ≤ t := by
  obtain ⟨L, p, ⟨hI, hR⟩, hE, _, hs, hw⟩ := h
  obtain ⟨best, hb, f, hr, _, hf⟩ := hE
  have hbest : best ≤ 1 / 8 := least_le hb full_optimum.1
  have h1 := cross_full hI f hr
  have h2 := cross_half hI p hs
  obtain ⟨q, hq⟩ := rat_cross hR
  refine ⟨q, ?_, ?_⟩
  · linarith
  · linarith

/-- Reaching the value 1/5 - 2 tol with rational weights forces a rational tolerance. -/
theorem rat_tight {tol t : ℝ} (h : LotFeas RatInd tol (1 / 2) t)
    (ht : t ≤ 1 / 5 - 2 * tol) : RatReal tol := by
  obtain ⟨q, h1, h2⟩ := rat_lower h
  have e : tol = (4 - (q : ℝ)) / 160 := by linarith
  have hc : (((4 - q) / 160 : Rat) : ℝ) = (4 - (q : ℝ)) / 160 := by norm_num
  exact ⟨(4 - q) / 160, hc.trans e.symm⟩

/-- Drawing Q with a rational probability s and P otherwise is feasible. Every draw spends
    exactly one half and uses both bits. -/
theorem rat_bits (s tol : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (hs : RatReal s)
    (ht : s / 40 ≤ tol) : DrawBits RatInd tol (1 / 2) (1 / 5 - s / 20) := by
  have h0 : ∀ b : Cut, 0 ≤ twoPt sideQ parityP s (1 - s) b :=
    fun b => twoPt_nonneg sideQ parityP s0 (by linarith) b
  have h1 : ∑ b : Cut, twoPt sideQ parityP s (1 - s) b = 1 := by
    rw [twoPt_total]
    linarith
  have hP : IndepAll (prodLot (twoPt sideQ parityP s (1 - s)) h0 h1) :=
    prod_indep (twoPt sideQ parityP s (1 - s)) h0 h1
  obtain ⟨Af, Bf, hAf, hBf, hAc, hBc⟩ := full_class
  obtain ⟨Ah, Bh, hAs, hBs, hAe, hBe⟩ := half_class
  have hF : ∀ y, lotClass (prodLot (twoPt sideQ parityP s (1 - s)) h0 h1)
      (pick Af Bf) y = s * (3 / 20) + (1 - s) * (1 / 8) :=
    mix_class s h0 h1 Af Bf hAc hBc
  have hH : ∀ y, lotClass (prodLot (twoPt sideQ parityP s (1 - s)) h0 h1)
      (pick Ah Bh) y = s * (3 / 20) + (1 - s) * (1 / 5) :=
    mix_class s h0 h1 Ah Bh hAe hBe
  refine ⟨prodLot (twoPt sideQ parityP s (1 - s)) h0 h1, pick Ah Bh,
    ⟨hP, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    rw [prod_wt]
    exact rat_twoPt hs (rat_one_sub hs) b
  · refine ⟨1 / 8, full_optimum, pick Af Bf, ?_, ?_, ?_⟩
    · intro b m
      rcases pick_or Af Bf b with h | h
      · rw [h]
        exact hAf m
      · rw [h]
        exact hBf m
    · rw [lot_mean_const hF, freeBayes_eq]
      linarith
    · rw [lot_worst_const hF]
      linarith
  · rw [lot_mean_const hH, freeBayes_eq]
    linarith
  · intro b
    rw [draw_eq (indep_obs hP) (pick Ah Bh) b]
    rcases pick_or Ah Bh b with h | h
    · rw [h, hAs]
      exact mul_comm _ _
    · rw [h, hBs]
      exact mul_comm _ _
  · intro b hb
    by_cases hQ : b = sideQ
    · rw [hQ]
      exact side_bits
    · by_cases hR : b = parityP
      · rw [hR]
        exact parity_bits
      · rw [prod_wt, twoPt_o hQ hR] at hb
        exact absurd hb (lt_irrefl _)
  · rw [lot_worst_const hH]
    linarith

/-- A nonnegative number has nonnegative rational approximations from below. -/
theorem rat_share {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) :
    ∃ s : ℝ, RatReal s ∧ 0 ≤ s ∧ s ≤ x ∧ x - e ≤ s := by
  by_cases h : x ≤ e
  · exact ⟨0, rat_zero, le_rfl, hx, by linarith⟩
  · have hxe : e < x := not_le.mp h
    have hlt : x - e < x := by linarith
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact ⟨(q : ℝ), ⟨q, rfl⟩, by linarith, le_of_lt h2, le_of_lt h1⟩

/-- Rational mixtures of Q and P come within every positive e of the real-weight optimum,
    with separate exact half budgets and both bits in every draw. -/
theorem rat_approach {tol e : ℝ} (h0 : 0 ≤ tol) (h1 : tol ≤ 1 / 40) (he : 0 < e) :
    ∃ t, DrawBits RatInd tol (1 / 2) t ∧ t ≤ 1 / 5 - 2 * tol + e := by
  have hx : (0 : ℝ) ≤ 40 * tol := by linarith
  have hd : (0 : ℝ) < 20 * e := by linarith
  obtain ⟨s, hs, s0, s1, s2⟩ := rat_share hx hd
  refine ⟨1 / 5 - s / 20, rat_bits s tol s0 (by linarith) hs (by linarith), ?_⟩
  linarith

/-- At a rational tolerance the optimum itself is reached with rational weights. -/
theorem rat_member {tol : ℝ} (h0 : 0 ≤ tol) (h1 : tol ≤ 1 / 40) (hr : RatReal tol) :
    DrawBits RatInd tol (1 / 2) (1 / 5 - 2 * tol) := by
  have hs : RatReal (40 * tol) := by
    have h40 : ((40 : ℕ) : ℝ) = 40 := by norm_num
    have h := rat_mul (rat_nat 40) hr
    rw [h40] at h
    exact h
  have hm := rat_bits (40 * tol) tol (by linarith) (by linarith) hs (by linarith)
  have he : 1 / 5 - 40 * tol / 20 = 1 / 5 - 2 * tol := by linarith
  rw [he] at hm
  exact hm

/-- A lower bound approached within every positive e is the greatest lower bound. -/
theorem glb_of {A : Set ℝ} {x : ℝ} (h1 : ∀ t, t ∈ A → x ≤ t)
    (h2 : ∀ e : ℝ, 0 < e → ∃ t, t ∈ A ∧ t ≤ x + e) : IsGLB A x := by
  refine ⟨mem_lowerBounds.mpr h1, ?_⟩
  refine mem_upperBounds.mpr ?_
  intro c hc
  by_cases hcx : c ≤ x
  · exact hcx
  · have hlt : x < c := not_le.mp hcx
    obtain ⟨t, ht, hte⟩ := h2 ((c - x) / 2) (by linarith)
    have hct : c ≤ t := mem_lowerBounds.mp hc t ht
    linarith

/-- With rational weights the infimum on [0, 1/40] is 1/5 - 2 tol. It is unchanged when
    every draw must spend exactly one half and use both bits. -/
theorem rat_infimum {tol : ℝ} (h0 : 0 ≤ tol) (h1 : tol ≤ 1 / 40) :
    IsGLB (LotVals RatInd tol (1 / 2)) (1 / 5 - 2 * tol) ∧
    IsGLB (setOf (DrawBits RatInd tol (1 / 2))) (1 / 5 - 2 * tol) := by
  refine ⟨glb_of ?_ ?_, glb_of ?_ ?_⟩
  · intro t ht
    have hf : LotFeas RatInd tol (1 / 2) t :=
      of_mem ht
    exact (lotX_bound (rat_forget hf)).1
  · intro e he
    obtain ⟨t, ht, hte⟩ := rat_approach h0 h1 he
    exact ⟨t, mem_of (draw_feas (bits_draw ht)), hte⟩
  · intro t ht
    have hf : DrawBits RatInd tol (1 / 2) t :=
      of_mem ht
    exact (lotX_bound (rat_forget (draw_feas (bits_draw hf)))).1
  · intro e he
    obtain ⟨t, ht, hte⟩ := rat_approach h0 h1 he
    exact ⟨t, mem_of ht, hte⟩

/-- On [0, 1/40], endpoints included, a rational-weight minimum exists exactly when the
    tolerance is rational. -/
theorem rat_attained_iff {tol : ℝ} (h0 : 0 ≤ tol) (h1 : tol ≤ 1 / 40) :
    ((∃ t, IsLeast (LotVals RatInd tol (1 / 2)) t) ↔ RatReal tol) ∧
    ((∃ t, IsLeast (setOf (DrawBits RatInd tol (1 / 2))) t) ↔ RatReal tol) := by
  have hG := rat_infimum h0 h1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨t, hl⟩ := h
    have hle : t ≤ 1 / 5 - 2 * tol := mem_upperBounds.mp hG.1.2 t hl.2
    have hf : LotFeas RatInd tol (1 / 2) t :=
      of_mem hl.1
    exact rat_tight hf hle
  · intro hr
    refine ⟨1 / 5 - 2 * tol, least_mk ?_ ?_⟩
    · exact mem_of (draw_feas (bits_draw (rat_member h0 h1 hr)))
    · intro t ht
      exact mem_lowerBounds.mp hG.1.1 t ht
  · intro h
    obtain ⟨t, hl⟩ := h
    have hle : t ≤ 1 / 5 - 2 * tol := mem_upperBounds.mp hG.2.2 t hl.2
    have hf : DrawBits RatInd tol (1 / 2) t :=
      of_mem hl.1
    exact rat_tight (draw_feas (bits_draw hf)) hle
  · intro hr
    refine ⟨1 / 5 - 2 * tol, least_mk ?_ ?_⟩
    · exact mem_of (rat_member h0 h1 hr)
    · intro t ht
      exact mem_lowerBounds.mp hG.2.1 t ht

/-- At an irrational tolerance real weights attain the optimum, while rational weights have
    the same infimum and no minimum. -/
theorem rat_unattained {tol : ℝ} (h0 : 0 ≤ tol) (h1 : tol ≤ 1 / 40)
    (hq : ¬ ∃ q : Rat, (q : ℝ) = tol) :
    IsLeast (LotVals IndepAll tol (1 / 2)) (1 / 5 - 2 * tol) ∧
    IsGLB (LotVals RatInd tol (1 / 2)) (1 / 5 - 2 * tol) ∧
    ¬ ∃ t, IsLeast (LotVals RatInd tol (1 / 2)) t :=
  ⟨(lotX_half h0 h1).1, (rat_infimum h0 h1).1,
    fun h => hq ((rat_attained_iff h0 h1).1.mp h)⟩

/-- From tolerance 1/40 onwards always drawing Q attains 3/20, so rational weights lose
    nothing. -/
theorem rat_large {tol : ℝ} (h1 : 1 / 40 ≤ tol) :
    IsLeast (LotVals RatInd tol (1 / 2)) (3 / 20) ∧
    IsLeast (setOf (DrawBits RatInd tol (1 / 2))) (3 / 20) := by
  have hm := rat_bits 1 tol zero_le_one le_rfl rat_one h1
  have he : (1 / 5 - 1 / 20 : ℝ) = 3 / 20 := by norm_num
  rw [he] at hm
  refine ⟨least_mk ?_ ?_, least_mk ?_ ?_⟩
  · exact mem_of (draw_feas (bits_draw hm))
  · intro t ht
    have hf : LotFeas RatInd tol (1 / 2) t :=
      of_mem ht
    exact (lotX_bound (rat_forget hf)).2
  · exact mem_of hm
  · intro t ht
    have hf : DrawBits RatInd tol (1 / 2) t :=
      of_mem ht
    exact (lotX_bound (rat_forget (draw_feas (bits_draw hf)))).2

/- Remaining deterministic variants: large tolerances with exact expenditure and both bits,
   and constant routing with both bits. -/

/-- From tolerance 1/40 onwards the eight-class restricted optimum 3/20 is unchanged when
    both bits must occur and the expenditure must equal 1/2. -/
theorem restricted_half_large_exact {tol : ℝ} (htol : 1 / 40 ≤ tol) :
    IsLeast (setOf (fun t : ℝ => ∃ (b : Label → Bool) (p : Policy),
      Eligible tol b ∧ BothBits b ∧ Safe b p ∧ spend p = 1 / 2 ∧ worstErr b p = t))
      (3 / 20) := by
  refine least_mk ?_ ?_
  · exact mem_of ⟨sideQ, wit sideQ rateQ rateQ_nonneg rateQ_le_one, eligible_side htol,
      side_bits, safe_const Q_err (by norm_num), Q_spend, worst_const Q_err⟩
  · intro t ht
    obtain ⟨b, p, _, hB, hS, hs, hw⟩ := of_mem ht
    exact least_le joint_half_exact (mem_of ⟨b, p, hB, hS, hs, hw⟩)

/-- The eight-class constant-routing optimum 21/80 is unchanged when both bits must
    occur. -/
theorem constant_half_bits :
    IsLeast (setOf (fun t : ℝ => ∃ (b : Label → Bool) (p : Policy), BothBits b ∧
      (∀ m, p.r m = 1 / 2) ∧ Safe b p ∧ worstErr b p = t)) (21 / 80) := by
  have g0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have g1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hc : ∀ y, classErr parityP
      (wit parityP (fun _ => 1 / 2) (fun _ => g0) (fun _ => g1)) y = 21 / 80 := by
    intro y
    rw [P_const parity_cycle (1 / 2) g0 g1 y]
    norm_num
  refine least_mk ?_ ?_
  · exact mem_of ⟨parityP, wit parityP (fun _ => 1 / 2) (fun _ => g0) (fun _ => g1),
      parity_bits, fun _ => rfl, safe_const hc (by norm_num), worst_const hc⟩
  · intro t ht
    obtain ⟨b, p, _, hr, hS, hw⟩ := of_mem ht
    have hv : t ∈ ConstantVals (1 / 2) := mem_of ⟨b, p, hr, hS, hw⟩
    exact least_le constant_half hv

/-- The extension of Q is eligible at every tolerance of at least 1/40. -/
theorem eligible_side2 {tol : ℝ} (htol : 1 / 40 ≤ tol) :
    Eligible2 tol (extend2 sideQ) := by
  obtain ⟨p, hr, hL, hU, hV⟩ := side2_full
  have hS : Safe2 (extend2 sideQ) p := by
    unfold Safe2
    rw [mean2_const hL, hU, hV, freeBayes2_eq]
    norm_num
  have hU' : classErr2 (extend2 sideQ) p (Sum.inr false) ≤ 3 / 20 := by
    rw [hU]
    norm_num
  have hV' : classErr2 (extend2 sideQ) p (Sum.inr true) ≤ 3 / 20 := by
    rw [hV]
    norm_num
  have hall : ∀ y, classErr2 (extend2 sideQ) p y ≤ 3 / 20 :=
    class2_all (fun y => le_of_eq (hL y)) hU' hV'
  have hw : worstErr2 (extend2 sideQ) p = 3 / 20 :=
    worst2_eq (Sum.inl (false, false, false)) hall (hL (false, false, false))
  have hv : (3 / 20 : ℝ) ∈ FullVals2 (extend2 sideQ) := mem_of ⟨p, hr, hS, hw⟩
  exact ⟨1 / 8, full2_optimum, 3 / 20, hv, by linarith⟩

/-- From tolerance 1/40 onwards the ten-class restricted optimum equals the joint optimum
    21/100, also with exact expenditure and both bits. -/
theorem restricted2_half_large {tol : ℝ} (htol : 1 / 40 ≤ tol) :
    IsLeast (RestrictedVals2 tol (1 / 2)) (21 / 100) ∧
    IsLeast (setOf (fun t : ℝ => ∃ (b : Label2 → Bool) (p : Policy2),
      Eligible2 tol b ∧ BothBits2 b ∧ Safe2 b p ∧ spend2 p = 1 / 2 ∧
        worstErr2 b p = t)) (21 / 100) := by
  obtain ⟨p, hS, hs, hw⟩ := joint2_witness
  refine ⟨least_mk ?_ ?_, least_mk ?_ ?_⟩
  · exact mem_of ⟨extend2 sideQ, p, eligible_side2 htol, hS, le_of_eq hs, hw⟩
  · intro t ht
    obtain ⟨b, f, _, hS', hs', hw'⟩ := of_mem ht
    rw [← hw']
    exact joint2_lower b f hS' hs'
  · exact mem_of ⟨extend2 sideQ, p, eligible_side2 htol, extend2_bits sideQ, hS, hs, hw⟩
  · intro t ht
    obtain ⟨b, f, _, _, hS', hs', hw'⟩ := of_mem ht
    rw [← hw']
    exact joint2_lower b f hS' (le_of_eq hs')

/-- The ten-class constant-routing optimum 7887/22000 is unchanged when both bits must
    occur. -/
theorem constant2_half_bits :
    IsLeast (setOf (fun t : ℝ => ∃ (b : Label2 → Bool) (p : Policy2), BothBits2 b ∧
      (∀ m, p.r m = 1 / 2) ∧ Safe2 b p ∧ worstErr2 b p = t)) (7887 / 22000) := by
  obtain ⟨p, hr, hL, hU, hV⟩ := const2_policy (extend2 parityP) (extend2_split parityP)
    parity2_cycle (1 / 2) (7887 / 11000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hL' : ∀ y : Label, classErr2 (extend2 parityP) p (Sum.inl y) = 21 / 80 := by
    intro y
    rw [hL y]
    norm_num
  have hU' : classErr2 (extend2 parityP) p (Sum.inr false) = 3113 / 22000 := by
    rw [hU]
    norm_num
  have hV' : classErr2 (extend2 parityP) p (Sum.inr true) = 7887 / 22000 := by
    rw [hV]
    norm_num
  have hS : Safe2 (extend2 parityP) p := by
    unfold Safe2
    rw [mean2_const hL', hU', hV', freeBayes2_eq]
    norm_num
  have hLle : ∀ y : Label,
      classErr2 (extend2 parityP) p (Sum.inl y) ≤ 7887 / 22000 := by
    intro y
    rw [hL' y]
    norm_num
  have hUle : classErr2 (extend2 parityP) p (Sum.inr false) ≤ 7887 / 22000 := by
    rw [hU']
    norm_num
  have hall : ∀ y, classErr2 (extend2 parityP) p y ≤ 7887 / 22000 :=
    class2_all hLle hUle (le_of_eq hV')
  have hw : worstErr2 (extend2 parityP) p = 7887 / 22000 :=
    worst2_eq (Sum.inr true) hall hV'
  refine least_mk ?_ ?_
  · exact mem_of ⟨extend2 parityP, p, extend2_bits parityP, hr, hS, hw⟩
  · intro t ht
    obtain ⟨b, f, _, hr', hS', hw'⟩ := of_mem ht
    have hv : t ∈ ConstantVals2 (1 / 2) := mem_of ⟨b, f, hr', hS', hw'⟩
    exact least_le constant2_half hv

/- Expenditure saturation for lotteries with an arbitrary joint law, and attainment when every
   draw must spend exactly its own share and use both partition bits. The alphabet, the prior
   and the observation law are arbitrary. No indexed theorem is used. -/

theorem pick_fun {B X : Type} {P : B → X → Prop} (h : ∀ b, ∃ x, P b x) :
    ∃ f : B → X, ∀ b, P b (f b) :=
  ⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩

theorem sum_lin2 {I : Type} [Fintype I] (A B : I → ℝ) (x y : ℝ) :
    ∑ i : I, (x * A i + y * B i) = x * ∑ i : I, A i + y * ∑ i : I, B i := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Review mass spent on the event that b is drawn. -/
noncomputable def drawG {S N : Type} [Fintype S] [Fintype N] (q : JointG S N)
    (p : FamG S N) (b : S → Bool) : ℝ :=
  ∑ m : N, (∑ y : S, q b y m) * tabR (p b) m

theorem spendG_draws {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (q : JointG S N) (p : FamG S N) :
    spendG q p = ∑ b : S → Bool, drawG q p b := rfl

theorem wtG_swap {S N : Type} [Fintype S] [Fintype N] (q : JointG S N) (b : S → Bool) :
    wtG q b = ∑ m : N, ∑ y : S, q b y m := by
  unfold wtG
  exact Finset.sum_comm

theorem wtG_nonneg {S N : Type} [Fintype S] [Fintype N] {q : JointG S N}
    (hq : ∀ b y m, 0 ≤ q b y m) (b : S → Bool) : 0 ≤ wtG q b := by
  unfold wtG
  exact Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun m _ => hq b y m))

/-- The draw probabilities of a lottery sum to one. -/
theorem wtG_total {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1)
    {q : JointG S N} (hq : LawG w k q) : ∑ b : S → Bool, wtG q b = 1 := by
  have h1 : ∑ b : S → Bool, wtG q b = ∑ y : S, ∑ b : S → Bool, ∑ m : N, q b y m := by
    unfold wtG
    exact Finset.sum_comm
  have h2 : ∀ y : S, ∑ b : S → Bool, ∑ m : N, q b y m = w y := by
    intro y
    have h3 : ∑ b : S → Bool, ∑ m : N, q b y m = ∑ m : N, ∑ b : S → Bool, q b y m :=
      Finset.sum_comm
    have h4 : ∑ m : N, ∑ b : S → Bool, q b y m = ∑ m : N, w y * k y m :=
      Finset.sum_congr rfl (fun m _ => hq.2 y m)
    rw [h3, h4, ← Finset.mul_sum, hk y, mul_one]
  have h5 : ∑ y : S, ∑ b : S → Bool, ∑ m : N, q b y m = ∑ y : S, w y :=
    Finset.sum_congr rfl (fun y _ => h2 y)
  exact h1.trans (h5.trans hw)

/-- Move the fraction d b of the unpaid mass of draw b to its paid mass. Every conditional
    error is unchanged. -/
theorem raise_family {S N : Type} [Fintype S] [DecidableEq S] {p : FamG S N}
    (hp : ∀ b, Valid (p b)) (d : (S → Bool) → ℝ) (d0 : ∀ b, 0 ≤ d b)
    (d1 : ∀ b, d b ≤ 1) :
    ∃ p' : FamG S N, (∀ b, Valid (p' b)) ∧
      (∀ b m, tabR (p' b) m = tabR (p b) m + d b * (1 - tabR (p b) m)) ∧
      ∀ b y m, tabMiss b (p' b) y m = tabMiss b (p b) y m := by
  have h : ∀ b : S → Bool, ∃ x : Slot S N → ℝ, Valid x ∧
      (∀ m, tabR x m = tabR (p b) m + d b * (1 - tabR (p b) m)) ∧
      ∀ (a : S → Bool) (y : S) (m : N), tabMiss a x y m = tabMiss a (p b) y m :=
    fun b => raise_review (hp b) (d0 b) (d1 b)
  obtain ⟨p', hp'⟩ := pick_fun h
  exact ⟨p', fun b => (hp' b).1, fun b => (hp' b).2.1, fun b y m => (hp' b).2.2 b y m⟩

theorem draw_raise {S N : Type} [Fintype S] [Fintype N] (q : JointG S N)
    {p p' : FamG S N} (b : S → Bool) (d : ℝ)
    (h : ∀ m, tabR (p' b) m = tabR (p b) m + d * (1 - tabR (p b) m)) :
    drawG q p' b = (1 - d) * drawG q p b + d * wtG q b := by
  have h1 : ∀ m : N, (∑ y : S, q b y m) * tabR (p' b) m =
      (1 - d) * ((∑ y : S, q b y m) * tabR (p b) m) + d * ∑ y : S, q b y m := by
    intro m
    rw [h m]
    exact raise_term (∑ y : S, q b y m) (tabR (p b) m) d
  have h2 : drawG q p' b = ∑ m : N, ((1 - d) * ((∑ y : S, q b y m) * tabR (p b) m) +
      d * ∑ y : S, q b y m) := by
    unfold drawG
    exact Finset.sum_congr rfl (fun m _ => h1 m)
  have h3 : ∑ m : N, ((1 - d) * ((∑ y : S, q b y m) * tabR (p b) m) +
      d * ∑ y : S, q b y m) =
      (1 - d) * (∑ m : N, (∑ y : S, q b y m) * tabR (p b) m) +
        d * (∑ m : N, ∑ y : S, q b y m) :=
    sum_lin2 (fun m : N => (∑ y : S, q b y m) * tabR (p b) m)
      (fun m : N => ∑ y : S, q b y m) (1 - d) d
  have e1 : drawG q p b = ∑ m : N, (∑ y : S, q b y m) * tabR (p b) m := rfl
  rw [h2, h3, e1, wtG_swap q b]

theorem spend_raise {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (q : JointG S N) {p p' : FamG S N} (d : ℝ)
    (h : ∀ b m, tabR (p' b) m = tabR (p b) m + d * (1 - tabR (p b) m))
    (ht : ∑ b : S → Bool, wtG q b = 1) :
    spendG q p' = spendG q p + d * (1 - spendG q p) := by
  have h1 : spendG q p' = ∑ b : S → Bool, ((1 - d) * drawG q p b + d * wtG q b) := by
    rw [spendG_draws q p']
    exact Finset.sum_congr rfl
      (fun b _ => draw_raise (p := p) (p' := p') q b d (h b))
  have h2 : ∑ b : S → Bool, ((1 - d) * drawG q p b + d * wtG q b) =
      (1 - d) * (∑ b : S → Bool, drawG q p b) + d * (∑ b : S → Bool, wtG q b) :=
    sum_lin2 (drawG q p) (wtG q) (1 - d) d
  rw [h1, h2, ht, ← spendG_draws q p]
  linarith

/-- A constant review rate on a draw spends that share of its probability. -/
theorem draw_const {S N : Type} [Fintype S] [Fintype N] (q : JointG S N) (p : FamG S N)
    (b : S → Bool) (c : ℝ) (h : ∀ m, tabR (p b) m = c) : drawG q p b = c * wtG q b := by
  have h1 : ∀ m : N, (∑ y : S, q b y m) * tabR (p b) m = c * ∑ y : S, q b y m := by
    intro m
    rw [h m]
    exact mul_comm _ _
  have h2 : drawG q p b = ∑ m : N, c * ∑ y : S, q b y m := by
    unfold drawG
    exact Finset.sum_congr rfl (fun m _ => h1 m)
  rw [h2, ← Finset.mul_sum, wtG_swap q b]

/-- Separate exact budgets give the same exact combined budget. -/
theorem spend_of_draws {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1)
    {q : JointG S N} (hq : LawG w k q) {p : FamG S N} {c : ℝ}
    (h : ∀ b, drawG q p b = c * wtG q b) : spendG q p = c := by
  have h1 : spendG q p = ∑ b : S → Bool, c * wtG q b := by
    rw [spendG_draws q p]
    exact Finset.sum_congr rfl (fun b _ => h b)
  rw [h1, ← Finset.mul_sum, wtG_total w k hw hk hq, mul_one]

/-- Lottery expenditure saturation. For any fixed joint law, policies with combined
    expenditure at most c ≤ 1 can be replaced by policies that spend exactly c with the same
    conditional error for every draw, label and observation. -/
theorem saturate_lottery {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1)
    {q : JointG S N} (hq : LawG w k q) {p : FamG S N} (hp : ∀ b, Valid (p b)) {c : ℝ}
    (hs : spendG q p ≤ c) (c1 : c ≤ 1) :
    ∃ p' : FamG S N, (∀ b, Valid (p' b)) ∧ spendG q p' = c ∧
      ∀ b y m, tabMiss b (p' b) y m = tabMiss b (p b) y m := by
  have ht := wtG_total w k hw hk hq
  have hx : 0 ≤ c - spendG q p := by linarith
  have hxd : c - spendG q p ≤ 1 - spendG q p := by linarith
  obtain ⟨d, d0, d1, hd⟩ := share_or_zero (1 - spendG q p) (c - spendG q p) hx hxd
  obtain ⟨p', h1, h2, h3⟩ := raise_family hp (fun _ => d) (fun _ => d0) (fun _ => d1)
  have h2' : ∀ (b : S → Bool) (m : N),
      tabR (p' b) m = tabR (p b) m + d * (1 - tabR (p b) m) := h2
  have h4 : spendG q p' = spendG q p + d * (1 - spendG q p) :=
    spend_raise (p := p) (p' := p') q d h2' ht
  refine ⟨p', h1, ?_, h3⟩
  rw [h4, mul_comm d (1 - spendG q p), hd]
  linarith

/-- The same saturation separately on every draw. -/
theorem saturate_draws {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    {q : JointG S N} (hq : ∀ b y m, 0 ≤ q b y m) {p : FamG S N} (hp : ∀ b, Valid (p b))
    {c : ℝ} (hs : ∀ b, drawG q p b ≤ c * wtG q b) (c1 : c ≤ 1) :
    ∃ p' : FamG S N, (∀ b, Valid (p' b)) ∧ (∀ b, drawG q p' b = c * wtG q b) ∧
      ∀ b y m, tabMiss b (p' b) y m = tabMiss b (p b) y m := by
  have h : ∀ b : S → Bool, ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
      (wtG q b - drawG q p b) * z = c * wtG q b - drawG q p b := by
    intro b
    have h1 := mul_le_mul_of_nonneg_right c1 (wtG_nonneg hq b)
    have h2 := hs b
    exact share_or_zero (wtG q b - drawG q p b) (c * wtG q b - drawG q p b)
      (by linarith) (by linarith)
  obtain ⟨d, hd⟩ := pick_fun h
  obtain ⟨p', h1, h2, h3⟩ := raise_family hp d (fun b => (hd b).1) (fun b => (hd b).2.1)
  refine ⟨p', h1, ?_, h3⟩
  intro b
  have h4 : drawG q p' b = (1 - d b) * drawG q p b + d b * wtG q b :=
    draw_raise (p := p) (p' := p') q b (d b) (h2 b)
  have h5 : (wtG q b - drawG q p b) * d b = c * wtG q b - drawG q p b := (hd b).2.2
  linarith

theorem classG_congr {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (q : JointG S N) {p p' : FamG S N}
    (h : ∀ b y m, tabMiss b (p' b) y m = tabMiss b (p b) y m) (y : S) :
    classG w q p' y = classG w q p y := by
  have h1 : ∑ b : S → Bool, ∑ m : N, q b y m * tabMiss b (p' b) y m =
      ∑ b : S → Bool, ∑ m : N, q b y m * tabMiss b (p b) y m :=
    Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun m _ => by rw [h b y m]))
  unfold classG
  rw [h1]

theorem meanG_congr {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (q : JointG S N) {p p' : FamG S N} (h : ∀ y, classG w q p' y = classG w q p y) :
    meanG w q p' = meanG w q p := by
  unfold meanG
  exact Finset.sum_congr rfl (fun y _ => by rw [h y])

theorem worstG_congr {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (q : JointG S N)
    {p p' : FamG S N} (h : ∀ y, classG w q p' y = classG w q p y) :
    worstG ne w q p' = worstG ne w q p := by
  have e : classG w q p' = classG w q p := funext h
  unfold worstG
  rw [e]

/-- Combined worst-class errors of eligible lotteries whose combined expenditure equals c. -/
def LotExactG {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (Ind : JointG S N → Prop) (tol c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (q : JointG S N) (p : FamG S N), LawG w k q ∧ Ind q ∧
    LotNearG ne w k tol q ∧ (∀ b, Valid (p b)) ∧ meanG w q p ≤ tabBayes ne w k ∧
    spendG q p = c ∧ worstG ne w q p = t)

/-- For every requirement Ind on the joint law and every budget c ≤ 1, exact combined
    expenditure leaves the attainable lottery errors unchanged. The joint law, and hence its
    full-review eligibility, is kept fixed. -/
theorem lot_exact_iff {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) (Ind : JointG S N → Prop)
    (tol : ℝ) {c : ℝ} (c1 : c ≤ 1) (t : ℝ) :
    t ∈ LotExactG ne w k Ind tol c ↔ t ∈ LotG ne w k Ind tol c := by
  constructor
  · intro ht
    obtain ⟨q, p, hq, hI, hN, hp, hm, hs, hv⟩ := of_mem ht
    exact mem_of ⟨q, p, hq, hI, hN, hp, hm, le_of_eq hs, hv⟩
  · intro ht
    obtain ⟨q, p, hq, hI, hN, hp, hm, hs, hv⟩ := of_mem ht
    obtain ⟨p', h1, h2, h3⟩ := saturate_lottery w k hw hk hq hp hs c1
    have hc : ∀ y, classG w q p' y = classG w q p y :=
      classG_congr (p := p) (p' := p') w q h3
    have hm' : meanG w q p' ≤ tabBayes ne w k :=
      le_trans (le_of_eq (meanG_congr (p := p) (p' := p') w q hc)) hm
    have hv' : worstG ne w q p' = t :=
      (worstG_congr (p := p) (p' := p') ne w q hc).trans hv
    exact mem_of ⟨q, p', hq, hI, hN, h1, hm', h2, hv'⟩

/-- The lottery optimum at budget c ≤ 1 is unchanged by exact combined expenditure. -/
theorem lot_exact_optimum {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) (Ind : JointG S N → Prop)
    (tol : ℝ) {c : ℝ} (c1 : c ≤ 1) (s : ℝ) :
    IsLeast (LotExactG ne w k Ind tol c) s ↔ IsLeast (LotG ne w k Ind tol c) s :=
  least_congr (fun t => lot_exact_iff ne w k hw hk Ind tol c1 t) s

/- Partitions with a single value. Such a partition reveals nothing, so any other partition
   can imitate it by ignoring the bit. -/

/-- Both values of the partition bit occur, on an arbitrary alphabet. -/
def TwoBits {S : Type} (b : S → Bool) : Prop := ∃ y z : S, b y = false ∧ b z = true

/-- The partition that separates the label c from all others. -/
def markBit {S : Type} [DecidableEq S] (c y : S) : Bool := if y = c then true else false

theorem mark_self {S : Type} [DecidableEq S] (c : S) : markBit c c = true := by
  unfold markBit
  exact if_pos rfl

theorem mark_ne {S : Type} [DecidableEq S] {c y : S} (h : ¬ y = c) :
    markBit c y = false := by
  unfold markBit
  exact if_neg h

theorem mark_two {S : Type} [DecidableEq S] {a a' : S} (h : a ≠ a') :
    TwoBits (markBit a') :=
  ⟨a, a', mark_ne h, mark_self a'⟩

theorem one_value {S : Type} [Fintype S] (ne : (Finset.univ : Finset S).Nonempty)
    {b : S → Bool} (h : ¬ TwoBits b) : ∃ z : Bool, ∀ y, b y = z := by
  obtain ⟨y0, _⟩ := ne
  refine ⟨b y0, ?_⟩
  intro y
  cases hy : b y with
  | false =>
    cases h0 : b y0 with
    | false => rfl
    | true => exact absurd (⟨y, y0, hy, h0⟩ : TwoBits b) h
  | true =>
    cases h0 : b y0 with
    | false => exact absurd (⟨y0, y, h0, hy⟩ : TwoBits b) h
    | true => rfl

/-- A policy for a single-valued partition is imitated under every partition a. -/
theorem ignore_bit {S N : Type} [Fintype S] {x : Slot S N → ℝ} (hx : Valid x)
    {b : S → Bool} {z : Bool} (hb : ∀ y, b y = z) :
    ∃ x' : Slot S N → ℝ, Valid x' ∧ (∀ m, tabR x' m = tabR x m) ∧
      ∀ (a : S → Bool) (y : S) (m : N), tabMiss a x' y m = tabMiss b x y m := by
  refine ⟨pack (tabR x) (tabF x) (fun m _ y => tabP x m z y), ?_, fun _ => rfl, ?_⟩
  · exact pack_valid (fun m => hx.1 (Sum.inl m)) hx.2.1
      (fun m y => hx.1 (Sum.inr (Sum.inl (m, y)))) hx.2.2.1
      (fun m _ y => hx.1 (Sum.inr (Sum.inr (m, (z, y))))) (fun m _ => hx.2.2.2 m z)
  · intro a y m
    have h1 : tabMiss a (pack (tabR x) (tabF x) (fun m _ y => tabP x m z y)) y m =
        (1 - tabR x m) * (1 - tabF x m y) + tabR x m * (1 - tabP x m z y) := rfl
    have h2 : tabMiss b x y m =
        (1 - tabR x m) * (1 - tabF x m y) + tabR x m * (1 - tabP x m (b y) y) := rfl
    rw [h1, h2, hb y]

theorem class_shift {S N : Type} [Fintype N] (k : S → N → ℝ) {a b : S → Bool}
    {x x' : Slot S N → ℝ} (h : ∀ y m, tabMiss a x' y m = tabMiss b x y m) (y : S) :
    tabClass k a x' y = tabClass k b x y := by
  unfold tabClass
  exact Finset.sum_congr rfl (fun m _ => by rw [h y m])

theorem mean_shift {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ)
    {a b : S → Bool} {x x' : Slot S N → ℝ}
    (h : ∀ y, tabClass k a x' y = tabClass k b x y) :
    tabMean w k a x' = tabMean w k b x := by
  unfold tabMean
  exact Finset.sum_congr rfl (fun y _ => by rw [h y])

theorem worst_shift {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (k : S → N → ℝ) {a b : S → Bool}
    {x x' : Slot S N → ℝ} (h : ∀ y, tabClass k a x' y = tabClass k b x y) :
    tabWorst ne k a x' = tabWorst ne k b x := by
  have e : tabClass k a x' = tabClass k b x := funext h
  unfold tabWorst
  rw [e]

theorem spend_shift {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ)
    {x x' : Slot S N → ℝ} (h : ∀ m, tabR x' m = tabR x m) :
    tabSpend w k x' = tabSpend w k x := by
  unfold tabSpend
  exact Finset.sum_congr rfl (fun m _ => by rw [h m])

theorem coarse_const {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) {b : S → Bool}
    (hb : ¬ TwoBits b) {c t : ℝ} (h : t ∈ TabVals ne k b (ConstR ne w k b c))
    (a : S → Bool) : t ∈ TabVals ne k a (ConstR ne w k a c) := by
  obtain ⟨x, hx, hR, hv⟩ := of_mem h
  obtain ⟨z, hz⟩ := one_value ne hb
  obtain ⟨x', h1, h2, h3⟩ := ignore_bit hx hz
  have hc : ∀ y, tabClass k a x' y = tabClass k b x y := class_shift k (h3 a)
  have hr' : ∀ m, tabR x' m = c := fun m => (h2 m).trans (hR.1 m)
  have hm' : tabMean w k a x' ≤ tabBayes ne w k :=
    le_trans (le_of_eq (mean_shift w k hc)) hR.2
  exact mem_of ⟨x', h1, ⟨hr', hm'⟩, (worst_shift ne k hc).trans hv⟩

theorem coarse_budget {S N : Type} [Fintype S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) {b : S → Bool}
    (hb : ¬ TwoBits b) {c t : ℝ} (h : t ∈ TabVals ne k b (BudgetR ne w k b c))
    (a : S → Bool) : t ∈ TabVals ne k a (BudgetR ne w k a c) := by
  obtain ⟨x, hx, hR, hv⟩ := of_mem h
  obtain ⟨z, hz⟩ := one_value ne hb
  obtain ⟨x', h1, h2, h3⟩ := ignore_bit hx hz
  have hc : ∀ y, tabClass k a x' y = tabClass k b x y := class_shift k (h3 a)
  have hm' : tabMean w k a x' ≤ tabBayes ne w k :=
    le_trans (le_of_eq (mean_shift w k hc)) hR.1
  have hs' : tabSpend w k x' ≤ c := le_trans (le_of_eq (spend_shift w k h2)) hR.2
  exact mem_of ⟨x', h1, ⟨hm', hs'⟩, (worst_shift ne k hc).trans hv⟩

/-- If a single-valued partition is within tolerance of F*, then every partition is. -/
theorem coarse_near {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) {tol : ℝ} {b : S → Bool}
    (h : NearG ne w k tol b) (hb : ¬ TwoBits b) (a : S → Bool) : NearG ne w k tol a := by
  obtain ⟨best, t, h1, h2, h3⟩ := h
  obtain ⟨s, hs⟩ := const_least ne w k hw hk 1 zero_le_one le_rfl a
  exact ⟨best, s, h1, hs, le_trans (least_le hs (coarse_const ne w k hb h2.1 a)) h3⟩

/-- With two distinct labels some optimal full-review partition uses both bits. -/
theorem star_bits {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ) {a a' : S}
    (h : a ≠ a') {best : ℝ} (hbest : IsLeast (StarG ne w k) best) :
    ∃ b : S → Bool, TwoBits b ∧ best ∈ TabVals ne k b (ConstR ne w k b 1) := by
  obtain ⟨b, hb⟩ := of_mem hbest.1
  by_cases hB : TwoBits b
  · exact ⟨b, hB, hb⟩
  · exact ⟨markBit a', mark_two h, coarse_const ne w k hB hb (markBit a')⟩

theorem bits_all {S : Type} [DecidableEq S] {a a' : S} (h : a ≠ a')
    (V : (S → Bool) → Set ℝ)
    (hV : ∀ (b : S → Bool) (t : ℝ), ¬ TwoBits b → t ∈ V b → ∀ d : S → Bool, t ∈ V d)
    (s : ℝ) :
    IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, TwoBits b ∧ t ∈ V b)) s ↔
      IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, t ∈ V b)) s := by
  refine least_congr ?_ s
  intro t
  constructor
  · intro ht
    obtain ⟨b, _, h2⟩ := of_mem ht
    exact mem_of ⟨b, h2⟩
  · intro ht
    obtain ⟨b, h2⟩ := of_mem ht
    by_cases hB : TwoBits b
    · exact mem_of ⟨b, hB, h2⟩
    · exact mem_of ⟨markBit a', mark_two h, hV b t hB h2 (markBit a')⟩

theorem bits_class {S : Type} [DecidableEq S] {a a' : S} (h : a ≠ a')
    (Q : (S → Bool) → Prop) (V : (S → Bool) → Set ℝ)
    (hQ : ∀ b : S → Bool, Q b → ¬ TwoBits b → ∀ d : S → Bool, Q d)
    (hV : ∀ (b : S → Bool) (t : ℝ), ¬ TwoBits b → t ∈ V b → ∀ d : S → Bool, t ∈ V d)
    (s : ℝ) :
    IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, (Q b ∧ TwoBits b) ∧ t ∈ V b)) s ↔
      IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, Q b ∧ t ∈ V b)) s := by
  refine least_congr ?_ s
  intro t
  constructor
  · intro ht
    obtain ⟨b, ⟨h1, _⟩, h2⟩ := of_mem ht
    exact mem_of ⟨b, h1, h2⟩
  · intro ht
    obtain ⟨b, h1, h2⟩ := of_mem ht
    by_cases hB : TwoBits b
    · exact mem_of ⟨b, ⟨h1, hB⟩, h2⟩
    · exact mem_of ⟨markBit a', ⟨hQ b h1 hB (markBit a'), mark_two h⟩,
        hV b t hB h2 (markBit a')⟩

/-- On every finite instance with two distinct labels, both partition bits can be required
    without changing the joint optimum A(c), the restricted optimum AR(c) or the
    constant-routing optimum J(c). -/
theorem two_bits_optima {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) {a a' : S} (h : a ≠ a')
    (tol c s : ℝ) :
    (IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, TwoBits b ∧
        t ∈ TabVals ne k b (BudgetR ne w k b c))) s ↔
      IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool,
        t ∈ TabVals ne k b (BudgetR ne w k b c))) s) ∧
    (IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, (NearG ne w k tol b ∧ TwoBits b) ∧
        t ∈ TabVals ne k b (BudgetR ne w k b c))) s ↔
      IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, NearG ne w k tol b ∧
        t ∈ TabVals ne k b (BudgetR ne w k b c))) s) ∧
    (IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool, TwoBits b ∧
        t ∈ TabVals ne k b (ConstR ne w k b c))) s ↔
      IsLeast (setOf (fun t : ℝ => ∃ b : S → Bool,
        t ∈ TabVals ne k b (ConstR ne w k b c))) s) :=
  ⟨bits_all h (fun b => TabVals ne k b (BudgetR ne w k b c))
      (fun _ _ hb ht d => coarse_budget ne w k hb ht d) s,
    bits_class h (NearG ne w k tol) (fun b => TabVals ne k b (BudgetR ne w k b c))
      (fun _ hQ hb d => coarse_near ne w k hw hk hQ hb d)
      (fun _ _ hb ht d => coarse_budget ne w k hb ht d) s,
    bits_all h (fun b => TabVals ne k b (ConstR ne w k b c))
      (fun _ _ hb ht d => coarse_const ne w k hb ht d) s⟩

/- Lotteries with separate exact budgets and a support requirement. -/

/-- Combined worst-class errors of eligible lotteries in which every draw spends exactly the
    share c of its probability and only partitions satisfying Good have positive weight. -/
def LotDrawG {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (Ind : JointG S N → Prop) (Good : (S → Bool) → Prop) (tol c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (q : JointG S N) (p : FamG S N), LawG w k q ∧ Ind q ∧
    LotNearG ne w k tol q ∧ (∀ b, Valid (p b)) ∧ meanG w q p ≤ tabBayes ne w k ∧
    (∀ b, drawG q p b = c * wtG q b) ∧ (∀ b, ¬ Good b → wtG q b = 0) ∧
    worstG ne w q p = t)

/-- Separate exact budgets are a restriction of the combined budget. -/
theorem draw_combined {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) {Ind : JointG S N → Prop}
    {Good : (S → Bool) → Prop} {tol c t : ℝ} (h : t ∈ LotDrawG ne w k Ind Good tol c) :
    t ∈ LotG ne w k Ind tol c := by
  obtain ⟨q, p, hq, hI, hN, hp, hm, hd, _, hv⟩ := of_mem h
  exact mem_of ⟨q, p, hq, hI, hN, hp, hm,
    le_of_eq (spend_of_draws w k hw hk hq hd), hv⟩

theorem closed_congr {E : Type} [TopologicalSpace E] {A B : E → Prop}
    (h : ∀ x, A x ↔ B x) (hB : IsClosed (setOf B)) : IsClosed (setOf A) := by
  have e : A = B := funext (fun x => propext (h x))
  rw [e]
  exact hB

theorem cont_drawG {E S N : Type} [TopologicalSpace E] [Fintype S] [Fintype N]
    {Q : E → JointG S N} {P : E → FamG S N}
    (hQ : ∀ b y m, Continuous (fun x => Q x b y m))
    (hP : ∀ b i, Continuous (fun x => P x b i)) (b : S → Bool) :
    Continuous (fun x => drawG (Q x) (P x) b) := by
  have h1 : ∀ m : N, Continuous (fun x : E => ∑ y : S, Q x b y m) :=
    fun m => cont_sum (fun y => hQ b y m)
  have h2 : ∀ m : N, Continuous (fun x : E => tabR (P x b) m) :=
    fun m => hP b (Sum.inl m)
  have h3 : ∀ m : N, Continuous (fun x : E => (∑ y : S, Q x b y m) * tabR (P x b) m) :=
    fun m => cont_mul (h1 m) (h2 m)
  unfold drawG
  exact cont_sum h3

theorem draw_closed {E S N : Type} [TopologicalSpace E] [Fintype S] [Fintype N] (c : ℝ)
    {Q : E → JointG S N} {P : E → FamG S N}
    (hQ : ∀ b y m, Continuous (fun x => Q x b y m))
    (hP : ∀ b i, Continuous (fun x => P x b i)) :
    IsClosed (setOf (fun x : E =>
      ∀ b : S → Bool, drawG (Q x) (P x) b = c * wtG (Q x) b)) := by
  have h : ∀ b : S → Bool,
      IsClosed (setOf (fun x : E => drawG (Q x) (P x) b = c * wtG (Q x) b)) :=
    fun b => closed_eq (cont_drawG hQ hP b) (cont_scale c (cont_wtG hQ b))
  exact closed_all h

theorem support_closed {E S N : Type} [TopologicalSpace E] [Fintype S] [Fintype N]
    (Good : (S → Bool) → Prop) {Q : E → JointG S N}
    (hQ : ∀ b y m, Continuous (fun x => Q x b y m)) :
    IsClosed (setOf (fun x : E => ∀ b : S → Bool, ¬ Good b → wtG (Q x) b = 0)) := by
  have h : ∀ b : S → Bool,
      IsClosed (setOf (fun x : E => (¬ Good b → wtG (Q x) b = 0))) := by
    intro b
    by_cases hb : Good b
    · have h0 : IsClosed (setOf (fun _ : E => (0 : ℝ) = 0)) :=
        closed_eq (cont_fix (0 : ℝ)) (cont_fix (0 : ℝ))
      exact closed_congr (B := fun _ : E => (0 : ℝ) = 0)
        (fun x => ⟨fun _ => rfl, fun _ hn => absurd hb hn⟩) h0
    · have h0 : IsClosed (setOf (fun x : E => wtG (Q x) b = 0)) :=
        closed_eq (cont_wtG hQ b) (cont_fix (0 : ℝ))
      exact closed_congr (B := fun x : E => wtG (Q x) b = 0)
        (fun x => ⟨fun hx => hx hb, fun hx _ => hx⟩) h0
  exact closed_all h

/-- Coordinatewise upper bounds for feasible lottery tables. -/
noncomputable def planCap {S N : Type} (w : S → ℝ) (k : S → N → ℝ) : PlanSlot S N → ℝ
  | Sum.inl a => w a.2.1 * k a.2.1 a.2.2
  | Sum.inr _ => 1

theorem plan_bounds {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    {Ind : JointG S N → Prop} {cap c : ℝ} {x : PlanSlot S N → ℝ}
    (h : PlanOK ne w k Ind cap c (plQ x) (plP x) (plF x)) (i : PlanSlot S N) :
    0 ≤ x i ∧ x i ≤ planCap w k i := by
  obtain ⟨hL, _, hP, hF, _⟩ := h
  rcases i with ⟨b, y, m⟩ | ⟨b, j⟩ | ⟨b, j⟩
  · have h0 : ∀ a : S → Bool, 0 ≤ plQ x a y m := fun a => hL.1 a y m
    have h1 : plQ x b y m ≤ ∑ a : S → Bool, plQ x a y m :=
      term_le_total (fun a : S → Bool => plQ x a y m) h0 b
    have h2 : ∑ a : S → Bool, plQ x a y m = w y * k y m := hL.2 y m
    have e : planCap w k (Sum.inl (b, (y, m))) = w y * k y m := rfl
    exact ⟨h0 b, le_trans h1 (le_of_eq (h2.trans e.symm))⟩
  · have e : planCap w k (Sum.inr (Sum.inl (b, j))) = 1 := rfl
    exact ⟨(hP b).1 j, le_trans (valid_le_one (hP b) j) (le_of_eq e.symm)⟩
  · have e : planCap w k (Sum.inr (Sum.inr (b, j))) = 1 := rfl
    exact ⟨(hF b).1 j, le_trans (valid_le_one (hF b) j) (le_of_eq e.symm)⟩

/-- The combined constraints together with separate exact budgets and restricted support. -/
def DrawOK {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (Ind : JointG S N → Prop) (Good : (S → Bool) → Prop) (cap c : ℝ) (q : JointG S N)
    (p f : FamG S N) : Prop :=
  PlanOK ne w k Ind cap c q p f ∧ (∀ b : S → Bool, drawG q p b = c * wtG q b) ∧
    (∀ b : S → Bool, ¬ Good b → wtG q b = 0)

theorem drawOK_closed {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    {Ind : JointG S N → Prop} (Good : (S → Bool) → Prop) (cap c : ℝ)
    (hI : IsClosed (setOf (fun x : PlanSlot S N → ℝ => Ind (plQ x)))) :
    IsClosed (setOf (fun x : PlanSlot S N → ℝ =>
      DrawOK ne w k Ind Good cap c (plQ x) (plP x) (plF x))) := by
  have h1 : IsClosed (setOf (fun x : PlanSlot S N → ℝ =>
      PlanOK ne w k Ind cap c (plQ x) (plP x) (plF x))) :=
    plan_closed ne w k cap c plQ_cont plP_cont plF_cont hI
  have h2 : IsClosed (setOf (fun x : PlanSlot S N → ℝ =>
      ∀ b : S → Bool, drawG (plQ x) (plP x) b = c * wtG (plQ x) b)) :=
    draw_closed c plQ_cont plP_cont
  have h3 : IsClosed (setOf (fun x : PlanSlot S N → ℝ =>
      ∀ b : S → Bool, ¬ Good b → wtG (plQ x) b = 0)) :=
    support_closed Good plQ_cont
  have h4 := closed_and h1 (closed_and h2 h3)
  exact h4

/-- Whenever some lottery meets the separate exact budgets and the support requirement, the
    minimum combined worst-class error is attained. -/
theorem lotDraw_least {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) {tol c : ℝ}
    {Ind : JointG S N → Prop} {Good : (S → Bool) → Prop}
    (hI : IsClosed (setOf (fun x : PlanSlot S N → ℝ => Ind (plQ x))))
    (hne : ∃ t, t ∈ LotDrawG ne w k Ind Good tol c) :
    ∃ t, IsLeast (LotDrawG ne w k Ind Good tol c) t := by
  obtain ⟨t0, ht0⟩ := hne
  have hN : ∃ best : ℝ, IsLeast (StarG ne w k) best := by
    obtain ⟨_, _, _, _, hN0, _⟩ := of_mem ht0
    obtain ⟨best, hb, _⟩ := hN0
    exact ⟨best, hb⟩
  obtain ⟨best, hbest⟩ := hN
  have hmk : ∀ t, t ∈ LotDrawG ne w k Ind Good tol c →
      ∃ z : PlanSlot S N → ℝ,
        DrawOK ne w k Ind Good (best + tol) c (plQ z) (plP z) (plF z) ∧
          worstG ne w (plQ z) (plP z) = t := by
    intro t ht
    obtain ⟨q, p, hq, hIq, hNq, hp, hm, hd, hg, hv⟩ := of_mem ht
    obtain ⟨best1, hb1, f, hf, hr, hfm, hfw⟩ := hNq
    have hbb : best1 ≤ best := least_le hb1 hbest.1
    have hcap : ∀ y, classG w q f y ≤ best + tol := by
      intro y
      have h1 := classG_le ne w q f y
      linarith
    have hs : spendG q p ≤ c := le_of_eq (spend_of_draws w k hw hk hq hd)
    have hok : DrawOK ne w k Ind Good (best + tol) c q p f :=
      ⟨⟨hq, hIq, hp, hf, hr, hfm, hcap, hm, hs⟩, hd, hg⟩
    exact plan_lift (Good := fun q p f =>
      DrawOK ne w k Ind Good (best + tol) c q p f ∧ worstG ne w q p = t)
      (q := q) (p := p) (f := f) ⟨hok, hv⟩
  have hcl : IsClosed (setOf (fun x : PlanSlot S N → ℝ =>
      DrawOK ne w k Ind Good (best + tol) c (plQ x) (plP x) (plF x))) :=
    drawOK_closed ne w k Good (best + tol) c hI
  have hco : IsCompact (setOf (fun x : PlanSlot S N → ℝ =>
      DrawOK ne w k Ind Good (best + tol) c (plQ x) (plP x) (plF x))) :=
    box_compact (planCap w k) hcl (fun x hx i => plan_bounds ne w k hx.1 i)
  have hP : ∃ x : PlanSlot S N → ℝ,
      DrawOK ne w k Ind Good (best + tol) c (plQ x) (plP x) (plF x) := by
    obtain ⟨z, hz, _⟩ := hmk t0 ht0
    exact ⟨z, hz⟩
  obtain ⟨x, hx, hmin⟩ := max_attained hco hcl hP
    (fun (y : S) (x : PlanSlot S N → ℝ) => classG w (plQ x) (plP x) y)
    (fun y => cont_classG w plQ_cont plP_cont y) ne
  have hle : ∀ z : PlanSlot S N → ℝ,
      DrawOK ne w k Ind Good (best + tol) c (plQ z) (plP z) (plF z) →
        worstG ne w (plQ x) (plP x) ≤ worstG ne w (plQ z) (plP z) :=
    fun z hz => hmin z hz
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩, a9, a10⟩ := hx
  refine ⟨worstG ne w (plQ x) (plP x), least_mk ?_ ?_⟩
  · exact mem_of ⟨plQ x, plP x, a1, a2,
      ⟨best, hbest, plF x, a4, a5, a6, worstG_le ne a7⟩, a3, a8, a9, a10, rfl⟩
  · intro t ht
    obtain ⟨z, hz, hzt⟩ := hmk t ht
    exact le_trans (hle z hz) (le_of_eq hzt)

/-- Always drawing one optimal full-review partition that satisfies Good is feasible. At the
    smaller budget every observation is reviewed with probability c and a free Bayes decoder
    is used on both branches. -/
theorem lotDraw_nonempty {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hp : ∀ y, 0 < w y) (hw : ∑ y : S, w y = 1) (hk0 : ∀ y m, 0 ≤ k y m)
    (hk : ∀ y, ∑ m : N, k y m = 1) {tol c : ℝ} (htol : 0 ≤ tol) (c0 : 0 ≤ c)
    (c1 : c ≤ 1) {Ind : JointG S N → Prop} {Good : (S → Bool) → Prop}
    (hInd : ∀ b0 : S → Bool, Ind (ptG w k b0)) {best : ℝ}
    (hbest : IsLeast (StarG ne w k) best) {b0 : S → Bool} (hG : Good b0)
    (hb0 : best ∈ TabVals ne k b0 (ConstR ne w k b0 1)) :
    ∃ t, t ∈ LotDrawG ne w k Ind Good tol c := by
  obtain ⟨x0, hx0, hR0, hv0⟩ := of_mem hb0
  obtain ⟨x1, hx1, hr1, hm1⟩ := bayes_table ne w k hw hk b0 (fun _ : N => c)
    (fun _ => c0) (fun _ => c1)
  have hN : LotNearG ne w k tol (ptG w k b0) := by
    refine ⟨best, hbest, fun _ => x0, fun _ => hx0, fun _ m => hR0.1 m, ?_, ?_⟩
    · exact le_trans (le_of_eq (ptG_mean w k hp b0 (fun _ => x0))) hR0.2
    · refine worstG_le ne ?_
      intro y
      have e : classG w (ptG w k b0) (fun _ => x0) y = tabClass k b0 x0 y :=
        ptG_class w k b0 (fun _ => x0) y (hp y)
      have h1 := tabClass_le ne k b0 x0 y
      have h2 : tabClass k b0 x0 y ≤ best + tol := by linarith
      exact le_trans (le_of_eq e) h2
  refine ⟨worstG ne w (ptG w k b0) (fun _ => x1), mem_of ⟨ptG w k b0, fun _ => x1,
    ptG_law w k hp hk0 b0, hInd b0, hN, fun _ => hx1, ?_, ?_, ?_, rfl⟩⟩
  · exact le_trans (le_of_eq (ptG_mean w k hp b0 (fun _ => x1))) (le_of_eq hm1)
  · intro b
    exact draw_const (ptG w k b0) (fun _ => x1) b c (fun m => hr1 m)
  · intro b hb
    have hbn : ¬ b = b0 := by
      intro e
      rw [e] at hb
      exact hb hG
    rw [ptG_wt w k hw hk b0 b]
    exact twoPt_o hbn hbn 1 0

/-- On every finite instance with at least two labels, a positive normalized prior and a
    normalized observation law, both lottery optima are attained when every draw must spend
    exactly the share c of its probability and every drawn partition must use both bits. -/
theorem draw_attainment {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hp : ∀ y, 0 < w y) (hw : ∑ y : S, w y = 1) (hk0 : ∀ y m, 0 ≤ k y m)
    (hk : ∀ y, ∑ m : N, k y m = 1) {a a' : S} (h : a ≠ a') {tol c : ℝ}
    (htol : 0 ≤ tol) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    (∃ t, IsLeast (LotDrawG ne w k (IndAllG w k) TwoBits tol c) t) ∧
    (∃ t, IsLeast (LotDrawG ne w k (IndObsG w k) TwoBits tol c) t) := by
  obtain ⟨best, hbest⟩ := (finite_attainment ne w k hw hk htol c0).2.1
  obtain ⟨b0, hB, hb0⟩ := star_bits ne w k h hbest
  have h1 : ∀ b : S → Bool, IndAllG w k (ptG w k b) :=
    fun b => ptG_indAll w k hw hk b
  have h2 : ∀ b : S → Bool, IndObsG w k (ptG w k b) :=
    fun b => indAll_obs w k (h1 b)
  have hc1 : IsClosed (setOf (fun x : PlanSlot S N → ℝ => IndAllG w k (plQ x))) :=
    indAll_closed w k plQ_cont
  have hc2 : IsClosed (setOf (fun x : PlanSlot S N → ℝ => IndObsG w k (plQ x))) :=
    indObs_closed w k plQ_cont
  refine ⟨?_, ?_⟩
  · exact lotDraw_least (Ind := IndAllG w k) (Good := TwoBits) ne w k hw hk hc1
      (lotDraw_nonempty (Ind := IndAllG w k) (Good := TwoBits) ne w k hp hw hk0 hk htol
        c0 c1 h1 hbest hB hb0)
  · exact lotDraw_least (Ind := IndObsG w k) (Good := TwoBits) ne w k hw hk hc2
      (lotDraw_nonempty (Ind := IndObsG w k) (Good := TwoBits) ne w k hp hw hk0 hk htol
        c0 c1 h2 hbest hB hb0)

/-- The ten-class optimum under independence from the observation alone is also attained with
    separate exact budgets and both bits in every draw. -/
theorem lot2_obs_draws {tol c : ℝ} (htol : 0 ≤ tol) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    ∃ t, IsLeast (LotDrawG univ2_ne prior2 K2 (IndObsG prior2 K2) TwoBits tol c) t := by
  have hne : (Sum.inr false : Label2) ≠ Sum.inr true := by
    intro h
    cases h
  exact (draw_attainment univ2_ne prior2 K2 prior2_pos prior2_sum K2_nonneg row_sum2 hne
    htol c0 c1).2

end PairReview

namespace PairReview

/- Identification of the concrete lottery problems with the general ones on both instances,
   and the pair reduction under the support hypothesis of the problem. Consequences: exact
   combined expenditure is costless on both instances at every budget of at most one, and
   the concrete lottery minima are attained at every budget. No indexed theorem is used. -/

/- Eight-class instance. -/

/-- Every family of eight-class policies is held by valid tables. -/
theorem eight_tables (p : Cut → Policy) :
    ∃ x : FamG Label Obs, (∀ b, Valid (x b)) ∧ (∀ b m, tabR (x b) m = (p b).r m) ∧
      ∀ b y m, tabMiss b (x b) y m = miss b (p b) y m :=
  ⟨fun b => polTab (p b), fun b => polTab_valid (p b), fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Every family of valid tables is read as a family of eight-class policies. -/
theorem eight_policies {x : FamG Label Obs} (h : ∀ b, Valid (x b)) :
    ∃ p : Cut → Policy, (∀ b m, tabR (x b) m = (p b).r m) ∧
      ∀ b y m, tabMiss b (x b) y m = miss b (p b) y m :=
  ⟨fun b => tabPol (x b) (h b), fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The general class error at prior 1/8 is the concrete one with its factor 8. -/
theorem eight_class (L : Lottery) {p : Cut → Policy} {x : FamG Label Obs}
    (h : ∀ b y m, tabMiss b (x b) y m = miss b (p b) y m) (y : Label) :
    classG (fun _ : Label => (1 / 8 : ℝ)) L.q x y = lotClass L p y := by
  have e : ∑ b : Cut, ∑ m : Obs, L.q b y m * tabMiss b (x b) y m =
      ∑ b : Cut, ∑ m : Obs, L.q b y m * miss b (p b) y m :=
    Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun m _ =>
      congrArg (fun z : ℝ => L.q b y m * z) (h b y m)))
  have e8 : (1 : ℝ) / (1 / 8) = 8 := by norm_num
  change 1 / (1 / 8 : ℝ) * ∑ b : Cut, ∑ m : Obs, L.q b y m * tabMiss b (x b) y m =
    8 * ∑ b : Cut, ∑ m : Obs, L.q b y m * miss b (p b) y m
  rw [e, e8]

theorem eight_mean (L : Lottery) {p : Cut → Policy} {x : FamG Label Obs}
    (h : ∀ b y m, tabMiss b (x b) y m = miss b (p b) y m) :
    meanG (fun _ : Label => (1 / 8 : ℝ)) L.q x = lotMean L p := by
  change ∑ y : Label, (1 / 8 : ℝ) * classG (fun _ : Label => (1 / 8 : ℝ)) L.q x y =
    ∑ y : Label, (1 / 8 : ℝ) * lotClass L p y
  exact Finset.sum_congr rfl (fun y _ =>
    congrArg (fun z : ℝ => (1 / 8 : ℝ) * z) (eight_class L h y))

theorem eight_worst (L : Lottery) {p : Cut → Policy} {x : FamG Label Obs}
    (h : ∀ b y m, tabMiss b (x b) y m = miss b (p b) y m) :
    worstG label_ne (fun _ : Label => (1 / 8 : ℝ)) L.q x = lotWorst L p := by
  have e : classG (fun _ : Label => (1 / 8 : ℝ)) L.q x = lotClass L p :=
    funext (fun y => eight_class L h y)
  have e1 := congrArg
    (fun f : Label → ℝ => (Finset.univ : Finset Label).sup' label_ne f) e
  exact e1

theorem eight_draw (L : Lottery) {p : Cut → Policy} {x : FamG Label Obs}
    (h : ∀ b m, tabR (x b) m = (p b).r m) (b : Cut) :
    drawG L.q x b = drawSpend L p b := by
  change ∑ m : Obs, (∑ y : Label, L.q b y m) * tabR (x b) m =
    ∑ m : Obs, (∑ y : Label, L.q b y m) * (p b).r m
  exact Finset.sum_congr rfl (fun m _ =>
    congrArg (fun z : ℝ => (∑ y : Label, L.q b y m) * z) (h b m))

/-- Full-review eligibility of a concrete lottery is general eligibility of its joint
    masses. -/
theorem eight_near (tol : ℝ) (L : Lottery) :
    LotEligible tol L ↔
      LotNearG label_ne (fun _ : Label => (1 / 8 : ℝ)) K tol L.q := by
  constructor
  · intro h
    obtain ⟨best, hb, f, hf, hm, hw⟩ := h
    obtain ⟨x, hx, hr, hs⟩ := eight_tables f
    exact ⟨best, (least_congr star_iff best).mpr hb, x, hx,
      fun b m => (hr b m).trans (hf b m),
      le_trans (le_of_eq (eight_mean L hs)) (le_trans hm (le_of_eq tabBayes_eight.symm)),
      le_trans (le_of_eq (eight_worst L hs)) hw⟩
  · intro h
    obtain ⟨best, hb, x, hx, h1, hm, hw⟩ := h
    obtain ⟨f, hr, hs⟩ := eight_policies hx
    exact ⟨best, (least_congr star_iff best).mp hb, f,
      fun b m => (hr b m).symm.trans (h1 b m),
      le_trans (le_of_eq (eight_mean L hs).symm) (le_trans hm (le_of_eq tabBayes_eight)),
      le_trans (le_of_eq (eight_worst L hs).symm) hw⟩

/-- Joint masses with the prescribed law come from a concrete lottery. -/
theorem eight_lottery {q : JointG Label Obs}
    (h : LawG (fun _ : Label => (1 / 8 : ℝ)) K q) : ∃ L : Lottery, L.q = q :=
  ⟨Lottery.mk q h.1 h.2, rfl⟩

/-- Correspondence of concrete and general lottery policies. The relation R constrains the
    review mass and the probability of every draw. -/
theorem eight_core {Ind : Lottery → Prop} {IndG : JointG Label Obs → Prop}
    (hI : ∀ L : Lottery, Ind L ↔ IndG L.q) (R : (Cut → ℝ) → (Cut → ℝ) → Prop)
    (tol t : ℝ) :
    (∃ (L : Lottery) (p : Cut → Policy), Ind L ∧ LotEligible tol L ∧
      lotMean L p ≤ freeBayes ∧ R (drawSpend L p) (wt L) ∧ lotWorst L p = t) ↔
    (∃ (q : JointG Label Obs) (p : FamG Label Obs),
      LawG (fun _ : Label => (1 / 8 : ℝ)) K q ∧ IndG q ∧
      LotNearG label_ne (fun _ : Label => (1 / 8 : ℝ)) K tol q ∧ (∀ b, Valid (p b)) ∧
      meanG (fun _ : Label => (1 / 8 : ℝ)) q p ≤
        tabBayes label_ne (fun _ : Label => (1 / 8 : ℝ)) K ∧
      R (drawG q p) (wtG q) ∧
      worstG label_ne (fun _ : Label => (1 / 8 : ℝ)) q p = t) := by
  constructor
  · intro h
    obtain ⟨L, p, i, e, hm, hs, hw⟩ := h
    obtain ⟨x, hx, hr, hq⟩ := eight_tables p
    have e1 : drawG L.q x = drawSpend L p := funext (fun b => eight_draw L hr b)
    have e2 : wtG L.q = wt L := funext (fun _ => rfl)
    refine ⟨L.q, x, ⟨L.q0, L.law⟩, (hI L).mp i, (eight_near tol L).mp e, hx,
      le_trans (le_of_eq (eight_mean L hq)) (le_trans hm (le_of_eq tabBayes_eight.symm)),
      ?_, (eight_worst L hq).trans hw⟩
    rw [e1, e2]
    exact hs
  · intro h
    obtain ⟨q, x, hl, i, e, hx, hm, hs, hw⟩ := h
    obtain ⟨p, hr, hq⟩ := eight_policies hx
    obtain ⟨L, rfl⟩ := eight_lottery hl
    have e1 : drawG L.q x = drawSpend L p := funext (fun b => eight_draw L hr b)
    have e2 : wtG L.q = wt L := funext (fun _ => rfl)
    refine ⟨L, p, (hI L).mpr i, (eight_near tol L).mpr e,
      le_trans (le_of_eq (eight_mean L hq).symm) (le_trans hm (le_of_eq tabBayes_eight)),
      ?_, (eight_worst L hq).symm.trans hw⟩
    rw [← e1, ← e2]
    exact hs

theorem eight_indAll (L : Lottery) :
    IndepAll L ↔ IndAllG (fun _ : Label => (1 / 8 : ℝ)) K L.q := Iff.rfl

theorem eight_indObs (L : Lottery) :
    IndepObs L ↔ IndObsG (fun _ : Label => (1 / 8 : ℝ)) K L.q := Iff.rfl

/-- The concrete combined-budget problem is the general one on the eight-class instance. -/
theorem eight_lot_iff {Ind : Lottery → Prop} {IndG : JointG Label Obs → Prop}
    (hI : ∀ L : Lottery, Ind L ↔ IndG L.q) (tol c t : ℝ) :
    t ∈ LotVals Ind tol c ↔
      t ∈ LotG label_ne (fun _ : Label => (1 / 8 : ℝ)) K IndG tol c := by
  have hc := eight_core hI (fun d _ => ∑ b : Cut, d b ≤ c) tol t
  constructor
  · intro h
    have h1 := of_mem h
    refine mem_of ?_
    exact hc.mp h1
  · intro h
    have h1 := of_mem h
    refine mem_of ?_
    exact hc.mpr h1

/-- Combined worst-class errors on the eight-class instance when the combined expenditure
    equals c. -/
def LotExactVals (Ind : Lottery → Prop) (tol c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (L : Lottery) (p : Cut → Policy), Ind L ∧ LotEligible tol L ∧
    lotMean L p ≤ freeBayes ∧ lotSpend L p = c ∧ lotWorst L p = t)

theorem eight_exact_iff {Ind : Lottery → Prop} {IndG : JointG Label Obs → Prop}
    (hI : ∀ L : Lottery, Ind L ↔ IndG L.q) (tol c t : ℝ) :
    t ∈ LotExactVals Ind tol c ↔
      t ∈ LotExactG label_ne (fun _ : Label => (1 / 8 : ℝ)) K IndG tol c := by
  have hc := eight_core hI (fun d _ => ∑ b : Cut, d b = c) tol t
  constructor
  · intro h
    have h1 := of_mem h
    refine mem_of ?_
    exact hc.mp h1
  · intro h
    have h1 := of_mem h
    refine mem_of ?_
    exact hc.mpr h1

/-- Correspondence with separate exact budgets and a support requirement. -/
theorem eight_draw_core {Ind : Lottery → Prop} {IndG : JointG Label Obs → Prop}
    (hI : ∀ L : Lottery, Ind L ↔ IndG L.q) (Good : Cut → Prop) (tol c t : ℝ) :
    (∃ (L : Lottery) (p : Cut → Policy), Ind L ∧ LotEligible tol L ∧
      lotMean L p ≤ freeBayes ∧ (∀ b, drawSpend L p b = c * wt L b) ∧
      (∀ b, 0 < wt L b → Good b) ∧ lotWorst L p = t) ↔
    t ∈ LotDrawG label_ne (fun _ : Label => (1 / 8 : ℝ)) K IndG Good tol c := by
  have hc := eight_core hI
    (fun d w => (∀ b : Cut, d b = c * w b) ∧ ∀ b : Cut, ¬ Good b → w b = 0) tol t
  constructor
  · intro h
    obtain ⟨L, p, i, e, hm, hs, hg, hw⟩ := h
    have hz : ∀ b : Cut, ¬ Good b → wt L b = 0 := by
      intro b hb
      rcases lt_or_eq_of_le (wt_nonneg L b) with h0 | h0
      · exact absurd (hg b h0) hb
      · exact h0.symm
    obtain ⟨q, x, hl, i', e', hx, hm', hs', hw'⟩ :=
      hc.mp ⟨L, p, i, e, hm, ⟨hs, hz⟩, hw⟩
    refine mem_of ?_
    exact ⟨q, x, hl, i', e', hx, hm', hs'.1, hs'.2, hw'⟩
  · intro h
    obtain ⟨q, x, hl, i, e, hx, hm, hs, hg, hw⟩ := of_mem h
    obtain ⟨L, p, i', e', hm', hs', hw'⟩ :=
      hc.mpr ⟨q, x, hl, i, e, hx, hm, ⟨hs, hg⟩, hw⟩
    exact ⟨L, p, i', e', hm', hs'.1, fun b hb =>
      Classical.byContradiction (fun hn => hb.ne' (hs'.2 b hn)), hw'⟩

/-- The concrete problem with separate exact budgets is the general one without a support
    requirement. -/
theorem eight_draw_iff {Ind : Lottery → Prop} {IndG : JointG Label Obs → Prop}
    (hI : ∀ L : Lottery, Ind L ↔ IndG L.q) (tol c t : ℝ) :
    t ∈ DrawVals Ind tol c ↔
      t ∈ LotDrawG label_ne (fun _ : Label => (1 / 8 : ℝ)) K IndG (fun _ => True)
        tol c := by
  have hc := eight_draw_core hI (fun _ => True) tol c t
  constructor
  · intro h
    obtain ⟨L, p, i, e, hm, hs, hw⟩ := of_mem h
    exact hc.mp ⟨L, p, i, e, hm, hs, fun _ _ => True.intro, hw⟩
  · intro h
    obtain ⟨L, p, i, e, hm, hs, _, hw⟩ := hc.mpr h
    refine mem_of ?_
    exact ⟨L, p, i, e, hm, hs, hw⟩

/-- With both bits required in every draw the general support requirement is TwoBits. -/
theorem eight_bits_iff {Ind : Lottery → Prop} {IndG : JointG Label Obs → Prop}
    (hI : ∀ L : Lottery, Ind L ↔ IndG L.q) (tol c t : ℝ) :
    t ∈ setOf (DrawBits Ind tol c) ↔
      t ∈ LotDrawG label_ne (fun _ : Label => (1 / 8 : ℝ)) K IndG TwoBits tol c := by
  have hc := eight_draw_core hI TwoBits tol c t
  constructor
  · intro h
    have h1 := of_mem h
    exact hc.mp h1
  · intro h
    refine mem_of ?_
    exact hc.mpr h

/-- A concrete lottery is determined by its joint masses. -/
theorem lottery_ext {L M : Lottery} (h : L.q = M.q) : L = M := by
  obtain ⟨q, q0, l⟩ := L
  obtain ⟨r, r0, l'⟩ := M
  have e : q = r := h
  subst e
  rfl

/-- A requirement on concrete lotteries, read as a requirement on joint masses. -/
def LiftLaw (Ind : Lottery → Prop) (q : JointG Label Obs) : Prop :=
  ∃ L : Lottery, L.q = q ∧ Ind L

theorem lift_law (Ind : Lottery → Prop) (L : Lottery) : Ind L ↔ LiftLaw Ind L.q := by
  constructor
  · intro h
    exact ⟨L, rfl, h⟩
  · intro h
    obtain ⟨M, e, hM⟩ := h
    have e1 : M = L := lottery_ext e
    rw [← e1]
    exact hM

/-- On the eight-class instance exact combined expenditure leaves the attainable lottery
    errors unchanged, for every requirement on the lottery and every budget c ≤ 1. -/
theorem eight_saturation (Ind : Lottery → Prop) (tol : ℝ) {c : ℝ} (c1 : c ≤ 1) (t : ℝ) :
    t ∈ LotExactVals Ind tol c ↔ t ∈ LotVals Ind tol c :=
  (eight_exact_iff (IndG := LiftLaw Ind) (lift_law Ind) tol c t).trans
    ((lot_exact_iff label_ne (fun _ : Label => (1 / 8 : ℝ)) K eighth_sum row_sum
      (LiftLaw Ind) tol c1 t).trans
      (eight_lot_iff (IndG := LiftLaw Ind) (lift_law Ind) tol c t).symm)

/-- Both half-budget lottery optima are unchanged by exact combined expenditure. -/
theorem eight_exact_half {tol : ℝ} (h0 : 0 ≤ tol) (h1 : tol ≤ 1 / 40) :
    IsLeast (LotExactVals IndepAll tol (1 / 2)) (1 / 5 - 2 * tol) ∧
    IsLeast (LotExactVals IndepObs tol (1 / 2)) 0 := by
  have hh : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have ha := least_congr (eight_saturation IndepAll tol hh) (1 / 5 - 2 * tol)
  have ho := least_congr (eight_saturation IndepObs tol hh) 0
  exact ⟨ha.mpr (lotX_half h0 h1).1, ho.mpr (lotM_half h0).1⟩

/-- Both concrete eight-class lottery minima are attained at every nonnegative budget and
    tolerance. -/
theorem eight_lottery_attained {tol c : ℝ} (htol : 0 ≤ tol) (c0 : 0 ≤ c) :
    (∃ t, IsLeast (LotVals IndepAll tol c) t) ∧
    (∃ t, IsLeast (LotVals IndepObs tol c) t) := by
  have h8 : ∀ _y : Label, (0 : ℝ) < 1 / 8 := fun _ => by norm_num
  have h := lottery_attainment label_ne (fun _ : Label => (1 / 8 : ℝ)) K h8 eighth_sum
    K_nonneg row_sum htol c0
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h
  have es := least_congr (eight_lot_iff
    (IndG := IndAllG (fun _ : Label => (1 / 8 : ℝ)) K) eight_indAll tol c) s
  have et := least_congr (eight_lot_iff
    (IndG := IndObsG (fun _ : Label => (1 / 8 : ℝ)) K) eight_indObs tol c) t
  exact ⟨⟨s, es.mpr hs⟩, ⟨t, et.mpr ht⟩⟩

/-- The same attainment when every draw spends exactly its share c ≤ 1 and uses both
    bits. -/
theorem eight_draws_attained {tol c : ℝ} (htol : 0 ≤ tol) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    (∃ t, IsLeast (setOf (DrawBits IndepAll tol c)) t) ∧
    (∃ t, IsLeast (setOf (DrawBits IndepObs tol c)) t) := by
  have h8 : ∀ _y : Label, (0 : ℝ) < 1 / 8 := fun _ => by norm_num
  have hd : u (false, false, false, false) ≠ v (false, false, false, false) :=
    u_ne_v (false, false, false, false)
  have h := draw_attainment label_ne (fun _ : Label => (1 / 8 : ℝ)) K h8 eighth_sum
    K_nonneg row_sum hd htol c0 c1
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h
  have es := least_congr (eight_bits_iff
    (IndG := IndAllG (fun _ : Label => (1 / 8 : ℝ)) K) eight_indAll tol c) s
  have et := least_congr (eight_bits_iff
    (IndG := IndObsG (fun _ : Label => (1 / 8 : ℝ)) K) eight_indObs tol c) t
  exact ⟨⟨s, es.mpr hs⟩, ⟨t, et.mpr ht⟩⟩

/- Ten-class instance. -/

theorem ten_tables (p : Cut2 → Policy2) :
    ∃ x : FamG Label2 Obs2, (∀ b, Valid (x b)) ∧ (∀ b m, tabR (x b) m = (p b).r m) ∧
      ∀ b y m, tabMiss b (x b) y m = miss2 b (p b) y m :=
  ⟨fun b => pack (p b).r (p b).free (p b).paid,
    fun b => pack_valid (p b).r0 (p b).r1 (p b).free0 (p b).freeS (p b).paid0 (p b).paidS,
    fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem ten_policies {x : FamG Label2 Obs2} (h : ∀ b, Valid (x b)) :
    ∃ p : Cut2 → Policy2, (∀ b m, tabR (x b) m = (p b).r m) ∧
      ∀ b y m, tabMiss b (x b) y m = miss2 b (p b) y m :=
  ⟨fun b => tabPol2 (x b) (h b), fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem ten_class (L : Lottery2) {p : Cut2 → Policy2} {x : FamG Label2 Obs2}
    (h : ∀ b y m, tabMiss b (x b) y m = miss2 b (p b) y m) (y : Label2) :
    classG prior2 L.q x y = lotClass2 L p y := by
  have e : ∑ b : Cut2, ∑ m : Obs2, L.q b y m * tabMiss b (x b) y m =
      ∑ b : Cut2, ∑ m : Obs2, L.q b y m * miss2 b (p b) y m :=
    Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun m _ =>
      congrArg (fun z : ℝ => L.q b y m * z) (h b y m)))
  have e1 := congrArg (fun z : ℝ => 1 / prior2 y * z) e
  exact e1

theorem ten_mean (L : Lottery2) {p : Cut2 → Policy2} {x : FamG Label2 Obs2}
    (h : ∀ b y m, tabMiss b (x b) y m = miss2 b (p b) y m) :
    meanG prior2 L.q x = lotMean2 L p := by
  change ∑ y : Label2, prior2 y * classG prior2 L.q x y =
    ∑ y : Label2, prior2 y * lotClass2 L p y
  exact Finset.sum_congr rfl (fun y _ =>
    congrArg (fun z : ℝ => prior2 y * z) (ten_class L h y))

theorem ten_worst (L : Lottery2) {p : Cut2 → Policy2} {x : FamG Label2 Obs2}
    (h : ∀ b y m, tabMiss b (x b) y m = miss2 b (p b) y m) :
    worstG univ2_ne prior2 L.q x = lotWorst2 L p := by
  have e : classG prior2 L.q x = lotClass2 L p := funext (fun y => ten_class L h y)
  have e1 := congrArg
    (fun f : Label2 → ℝ => (Finset.univ : Finset Label2).sup' univ2_ne f) e
  exact e1

theorem ten_draw (L : Lottery2) {p : Cut2 → Policy2} {x : FamG Label2 Obs2}
    (h : ∀ b m, tabR (x b) m = (p b).r m) (b : Cut2) :
    drawG L.q x b = drawSpend2 L p b := by
  change ∑ m : Obs2, (∑ y : Label2, L.q b y m) * tabR (x b) m =
    ∑ m : Obs2, (∑ y : Label2, L.q b y m) * (p b).r m
  exact Finset.sum_congr rfl (fun m _ =>
    congrArg (fun z : ℝ => (∑ y : Label2, L.q b y m) * z) (h b m))

theorem ten_bayes : tabBayes univ2_ne prior2 K2 = freeBayes2 := rfl

/-- The general full-review values of the ten-class instance are the concrete ones. -/
theorem ten_star (t : ℝ) : t ∈ StarG univ2_ne prior2 K2 ↔ t ∈ FullAll2 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := of_mem h
    have hc : t ∈ FullVals2 b := by
      rw [full2_vals_eq b]
      exact hb
    refine mem_of ?_
    exact ⟨b, hc⟩
  · intro h
    obtain ⟨b, hb⟩ := of_mem h
    have hc : t ∈ TabVals univ2_ne K2 b (ConstR univ2_ne prior2 K2 b 1) := by
      rw [← full2_vals_eq b]
      exact hb
    refine mem_of ?_
    exact ⟨b, hc⟩

theorem ten_near (tol : ℝ) (L : Lottery2) :
    LotEligible2 tol L ↔ LotNearG univ2_ne prior2 K2 tol L.q := by
  constructor
  · intro h
    obtain ⟨best, hb, f, hf, hm, hw⟩ := h
    obtain ⟨x, hx, hr, hs⟩ := ten_tables f
    exact ⟨best, (least_congr ten_star best).mpr hb, x, hx,
      fun b m => (hr b m).trans (hf b m),
      le_trans (le_of_eq (ten_mean L hs)) (le_trans hm (le_of_eq ten_bayes.symm)),
      le_trans (le_of_eq (ten_worst L hs)) hw⟩
  · intro h
    obtain ⟨best, hb, x, hx, h1, hm, hw⟩ := h
    obtain ⟨f, hr, hs⟩ := ten_policies hx
    exact ⟨best, (least_congr ten_star best).mp hb, f,
      fun b m => (hr b m).symm.trans (h1 b m),
      le_trans (le_of_eq (ten_mean L hs).symm) (le_trans hm (le_of_eq ten_bayes)),
      le_trans (le_of_eq (ten_worst L hs).symm) hw⟩

theorem ten_lottery {q : JointG Label2 Obs2} (h : LawG prior2 K2 q) :
    ∃ L : Lottery2, L.q = q :=
  ⟨Lottery2.mk q h.1 h.2, rfl⟩

/-- Correspondence of concrete and general lottery policies on the ten-class instance. -/
theorem ten_core {Ind : Lottery2 → Prop} {IndG : JointG Label2 Obs2 → Prop}
    (hI : ∀ L : Lottery2, Ind L ↔ IndG L.q) (R : (Cut2 → ℝ) → (Cut2 → ℝ) → Prop)
    (tol t : ℝ) :
    (∃ (L : Lottery2) (p : Cut2 → Policy2), Ind L ∧ LotEligible2 tol L ∧
      lotMean2 L p ≤ freeBayes2 ∧ R (drawSpend2 L p) (wt2 L) ∧ lotWorst2 L p = t) ↔
    (∃ (q : JointG Label2 Obs2) (p : FamG Label2 Obs2), LawG prior2 K2 q ∧ IndG q ∧
      LotNearG univ2_ne prior2 K2 tol q ∧ (∀ b, Valid (p b)) ∧
      meanG prior2 q p ≤ tabBayes univ2_ne prior2 K2 ∧ R (drawG q p) (wtG q) ∧
      worstG univ2_ne prior2 q p = t) := by
  constructor
  · intro h
    obtain ⟨L, p, i, e, hm, hs, hw⟩ := h
    obtain ⟨x, hx, hr, hq⟩ := ten_tables p
    have e1 : drawG L.q x = drawSpend2 L p := funext (fun b => ten_draw L hr b)
    have e2 : wtG L.q = wt2 L := funext (fun _ => rfl)
    refine ⟨L.q, x, ⟨L.q0, L.law⟩, (hI L).mp i, (ten_near tol L).mp e, hx,
      le_trans (le_of_eq (ten_mean L hq)) (le_trans hm (le_of_eq ten_bayes.symm)),
      ?_, (ten_worst L hq).trans hw⟩
    rw [e1, e2]
    exact hs
  · intro h
    obtain ⟨q, x, hl, i, e, hx, hm, hs, hw⟩ := h
    obtain ⟨p, hr, hq⟩ := ten_policies hx
    obtain ⟨L, rfl⟩ := ten_lottery hl
    have e1 : drawG L.q x = drawSpend2 L p := funext (fun b => ten_draw L hr b)
    have e2 : wtG L.q = wt2 L := funext (fun _ => rfl)
    refine ⟨L, p, (hI L).mpr i, (ten_near tol L).mpr e,
      le_trans (le_of_eq (ten_mean L hq).symm) (le_trans hm (le_of_eq ten_bayes)),
      ?_, (ten_worst L hq).symm.trans hw⟩
    rw [← e1, ← e2]
    exact hs

theorem ten_indAll (L : Lottery2) : IndepAll2 L ↔ IndAllG prior2 K2 L.q := Iff.rfl

/-- The concrete combined-budget problem is the general one on the ten-class instance. -/
theorem ten_lot_iff (tol c t : ℝ) :
    t ∈ LotVals2 tol c ↔ t ∈ LotG univ2_ne prior2 K2 (IndAllG prior2 K2) tol c := by
  have hc := ten_core (IndG := IndAllG prior2 K2) ten_indAll
    (fun d _ => ∑ b : Cut2, d b ≤ c) tol t
  constructor
  · intro h
    have h1 := of_mem h
    refine mem_of ?_
    exact hc.mp h1
  · intro h
    have h1 := of_mem h
    refine mem_of ?_
    exact hc.mpr h1

/-- Combined worst-class errors of exogenous ten-class lotteries whose combined expenditure
    equals c. -/
def LotExactVals2 (tol c : ℝ) : Set ℝ :=
  setOf (fun t => ∃ (L : Lottery2) (p : Cut2 → Policy2), IndepAll2 L ∧
    LotEligible2 tol L ∧ lotMean2 L p ≤ freeBayes2 ∧ lotSpend2 L p = c ∧
    lotWorst2 L p = t)

theorem ten_exact_iff (tol c t : ℝ) :
    t ∈ LotExactVals2 tol c ↔
      t ∈ LotExactG univ2_ne prior2 K2 (IndAllG prior2 K2) tol c := by
  have hc := ten_core (IndG := IndAllG prior2 K2) ten_indAll
    (fun d _ => ∑ b : Cut2, d b = c) tol t
  constructor
  · intro h
    have h1 := of_mem h
    refine mem_of ?_
    exact hc.mp h1
  · intro h
    have h1 := of_mem h
    refine mem_of ?_
    exact hc.mpr h1

/-- The concrete ten-class problem with separate exact budgets and both bits in every draw is
    the general one with support requirement TwoBits. -/
theorem ten_draw_iff (tol c t : ℝ) :
    t ∈ DrawVals2 tol c ↔
      t ∈ LotDrawG univ2_ne prior2 K2 (IndAllG prior2 K2) TwoBits tol c := by
  have hc := ten_core (IndG := IndAllG prior2 K2) ten_indAll
    (fun d w => (∀ b : Cut2, d b = c * w b) ∧ ∀ b : Cut2, ¬ TwoBits b → w b = 0) tol t
  constructor
  · intro h
    obtain ⟨L, p, i, e, hm, hs, hg, hw⟩ := of_mem h
    have hz : ∀ b : Cut2, ¬ TwoBits b → wt2 L b = 0 := by
      intro b hb
      rcases lt_or_eq_of_le (wt2_nonneg L b) with h0 | h0
      · exact absurd (hg b h0) hb
      · exact h0.symm
    obtain ⟨q, x, hl, i', e', hx, hm', hs', hw'⟩ :=
      hc.mp ⟨L, p, i, e, hm, ⟨hs, hz⟩, hw⟩
    refine mem_of ?_
    exact ⟨q, x, hl, i', e', hx, hm', hs'.1, hs'.2, hw'⟩
  · intro h
    obtain ⟨q, x, hl, i, e, hx, hm, hs, hg, hw⟩ := of_mem h
    obtain ⟨L, p, i', e', hm', hs', hw'⟩ :=
      hc.mpr ⟨q, x, hl, i, e, hx, hm, ⟨hs, hg⟩, hw⟩
    refine mem_of ?_
    exact ⟨L, p, i', e', hm', hs'.1, fun b hb =>
      Classical.byContradiction (fun hn => hb.ne' (hs'.2 b hn)), hw'⟩

/-- On the ten-class instance exact combined expenditure leaves the attainable exogenous
    lottery errors unchanged at every budget c ≤ 1. -/
theorem ten_saturation (tol : ℝ) {c : ℝ} (c1 : c ≤ 1) (t : ℝ) :
    t ∈ LotExactVals2 tol c ↔ t ∈ LotVals2 tol c :=
  (ten_exact_iff tol c t).trans
    ((lot_exact_iff univ2_ne prior2 K2 prior2_sum row_sum2 (IndAllG prior2 K2) tol c1
      t).trans (ten_lot_iff tol c t).symm)

/-- The complete half-budget tolerance profile is unchanged by exact combined
    expenditure. -/
theorem ten_exact_half {tol : ℝ} (h0 : 0 ≤ tol) :
    IsLeast (LotExactVals2 tol (1 / 2)) (max (21 / 100) ((954 - 7800 * tol) / 4060)) := by
  have hh : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have ha := least_congr (ten_saturation tol hh)
    (max (21 / 100) ((954 - 7800 * tol) / 4060))
  exact ha.mpr (lot2_profile h0).1

/-- The concrete ten-class exogenous minimum is attained at every nonnegative budget and
    tolerance. -/
theorem ten_lottery_attained {tol c : ℝ} (htol : 0 ≤ tol) (c0 : 0 ≤ c) :
    ∃ t, IsLeast (LotVals2 tol c) t := by
  obtain ⟨s, hs⟩ := (lottery_attainment univ2_ne prior2 K2 prior2_pos prior2_sum K2_nonneg
    row_sum2 htol c0).1
  exact ⟨s, (least_congr (ten_lot_iff tol c) s).mpr hs⟩

/-- The same attainment with separate exact budgets and both bits in every draw. -/
theorem ten_draws_attained {tol c : ℝ} (htol : 0 ≤ tol) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    ∃ t, IsLeast (DrawVals2 tol c) t := by
  have hd : (Sum.inr false : Label2) ≠ Sum.inr true := by
    intro h
    cases h
  obtain ⟨s, hs⟩ := (draw_attainment univ2_ne prior2 K2 prior2_pos prior2_sum K2_nonneg
    row_sum2 hd htol c0 c1).1
  exact ⟨s, (least_congr (ten_draw_iff tol c) s).mpr hs⟩

/- The pair reduction under the original hypothesis, which restricts only observations of
   positive probability. -/

/-- Every observation of positive probability has exactly two possible labels. -/
def PairSupport {S N : Type} [Fintype S] (w : S → ℝ) (k : S → N → ℝ) : Prop :=
  ∀ m : N, 0 < ∑ y : S, w y * k y m →
    ∃ a c : S, a ≠ c ∧ ∀ y : S, 0 < k y m ↔ (y = a ∨ y = c)

/-- A normalized instance with paired support has two distinct labels. -/
theorem two_labels {S N : Type} [Fintype S] [Fintype N] (w : S → ℝ) (k : S → N → ℝ)
    (hw : ∑ y : S, w y = 1) (hk : ∀ y, ∑ m : N, k y m = 1) (h : PairSupport w k) :
    ∃ a c : S, a ≠ c := by
  refine Classical.byContradiction (fun hn => ?_)
  have hz : ∀ m : N, ∑ y : S, w y * k y m ≤ 0 := by
    intro m
    refine not_lt.mp (fun hm => ?_)
    obtain ⟨a, c, hac, _⟩ := h m hm
    exact hn ⟨a, c, hac⟩
  have hs : ∑ m : N, ∑ y : S, w y * k y m ≤ 0 := Finset.sum_nonpos (fun m _ => hz m)
  have ht := tab_total w k hw hk
  linarith

/-- Endpoints of one observation. An observation of probability zero receives two arbitrary
    distinct labels, and all its conditional probabilities vanish. -/
theorem endpoint_pair {S N : Type} [Fintype S] [DecidableEq S] (w : S → ℝ)
    (k : S → N → ℝ) (hp : ∀ y, 0 < w y) (hk0 : ∀ y m, 0 ≤ k y m) (h : PairSupport w k)
    {s s' : S} (hs : s ≠ s') (m : N) :
    ∃ e : S × S, e.1 ≠ e.2 ∧
      (0 < ∑ y : S, w y * k y m → 0 < k e.1 m ∧ 0 < k e.2 m) ∧
      ∀ y : S, ¬ y = e.1 → ¬ y = e.2 → k y m = 0 := by
  by_cases hm : 0 < ∑ y : S, w y * k y m
  · obtain ⟨a, c, hac, hy⟩ := h m hm
    refine ⟨(a, c), hac, fun _ => ⟨(hy a).mpr (Or.inl rfl), (hy c).mpr (Or.inr rfl)⟩,
      fun y h1 h2 => ?_⟩
    rcases lt_or_eq_of_le (hk0 y m) with h0 | h0
    · exact absurd ((hy y).mp h0) (fun o => o.elim h1 h2)
    · exact h0.symm
  · refine ⟨(s, s'), hs, fun hh => absurd hh hm, fun y _ _ => ?_⟩
    have h1 : w y * k y m ≤ ∑ z : S, w z * k z m :=
      term_le_total (fun z => w z * k z m)
        (fun z => mul_nonneg (le_of_lt (hp z)) (hk0 z m)) y
    have h2 : w y * k y m ≤ 0 := le_trans h1 (not_lt.mp hm)
    have h3 : w y * k y m = 0 :=
      le_antisymm h2 (mul_nonneg (le_of_lt (hp y)) (hk0 y m))
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 (hp y).ne'
    · exact h4

/-- Decision-rule reduction for every finite instance with a positive prior in which each
    observation of positive probability has exactly two possible labels. One choice of
    endpoints works for every partition, target, mean bound and budget. -/
theorem pair_reduction {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hp : ∀ y, 0 < w y) (hw : ∑ y : S, w y = 1)
    (hk0 : ∀ y m, 0 ≤ k y m) (hk : ∀ y, ∑ m : N, k y m = 1) (h : PairSupport w k) :
    ∃ A C : N → S, (∀ m, A m ≠ C m) ∧
      (∀ m, 0 < ∑ y : S, w y * k y m → 0 < k (A m) m ∧ 0 < k (C m) m) ∧
      (∀ y m, ¬ y = A m → ¬ y = C m → k y m = 0) ∧
      ∀ (b : S → Bool) (t g c : ℝ),
        ((∃ x : Slot S N → ℝ, Valid x ∧ (∀ y, tabClass k b x y ≤ t) ∧
          tabMean w k b x ≤ g ∧ tabSpend w k x ≤ c) ↔
        (∃ r e : N → ℝ, (∀ m, 0 ≤ r m ∧ r m ≤ 1) ∧
          (∀ m, 0 ≤ e m ∧ e m ≤ gapOf (b (A m)) (b (C m)) (r m)) ∧
          (∀ y, pairClass k A C b r e y ≤ t) ∧
          (∑ y : S, w y * pairClass k A C b r e y) ≤ g ∧
          (∑ m : N, (∑ y : S, w y * k y m) * r m) ≤ c)) := by
  obtain ⟨s, s', hs⟩ := two_labels w k hw hk h
  obtain ⟨f, hf⟩ := pick_fun (fun m : N => endpoint_pair w k hp hk0 h hs m)
  have h1 : ∀ m : N, (f m).1 ≠ (f m).2 := fun m => (hf m).1
  have h2 : ∀ (y : S) (m : N), ¬ y = (f m).1 → ¬ y = (f m).2 → k y m = 0 :=
    fun y m => (hf m).2.2 y
  exact ⟨fun m => (f m).1, fun m => (f m).2, h1, fun m => (hf m).2.1, h2,
    fun b t g c => pair_program w k (fun y => le_of_lt (hp y)) hk0
      (A := fun m => (f m).1) (C := fun m => (f m).2) h1 h2 b t g c⟩

/- Both prescribed instances satisfy the support hypothesis. -/

theorem pair_pos (m : Obs) : 0 < pU m ∧ 0 < pV m := by
  obtain ⟨z, n⟩ := m
  cases z
  · rw [pU_cross n, pV_cross n]
    constructor <;> norm_num
  · rw [pU_cycle n, pV_cycle n]
    constructor <;> norm_num

/-- The labels that can produce an eight-class observation are exactly its endpoints. -/
theorem label_support (y : Label) (m : Obs) : 0 < K y m ↔ (y = u m ∨ y = v m) := by
  constructor
  · intro h
    refine Classical.byContradiction (fun hn => ?_)
    have e : K y m = 0 := K_zero (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e))
    exact h.ne' e
  · intro h
    rcases h with h | h
    · rw [h, K_u m]
      exact (pair_pos m).1
    · rw [h, K_v m]
      exact (pair_pos m).2

theorem eight_support : PairSupport (fun _ : Label => (1 / 8 : ℝ)) K :=
  fun m _ => ⟨u m, v m, u_ne_v m, fun y => label_support y m⟩

theorem ten_support : PairSupport prior2 K2 := by
  intro m _
  cases m with
  | none =>
    have hd : (Sum.inr false : Label2) ≠ Sum.inr true := by
      intro h
      cases h
    refine ⟨Sum.inr false, Sum.inr true, hd, fun y => ?_⟩
    rcases y with y | z
    · constructor
      · intro h
        have h0 : (0 : ℝ) < 0 := h
        exact absurd h0 (lt_irrefl 0)
      · intro h
        rcases h with h | h
        · cases h
        · cases h
    · constructor
      · intro _
        cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro _
        have h1 : (0 : ℝ) < 1 := zero_lt_one
        exact h1
  | some m =>
    refine ⟨Sum.inl (u m), Sum.inl (v m), fun h => u_ne_v m (Sum.inl.inj h), fun y => ?_⟩
    rcases y with y | z
    · constructor
      · intro h
        have h0 : 0 < K y m := h
        rcases (label_support y m).mp h0 with h1 | h1
        · exact Or.inl (congrArg Sum.inl h1)
        · exact Or.inr (congrArg Sum.inl h1)
      · intro h
        have h1 : y = u m ∨ y = v m := by
          rcases h with h | h
          · exact Or.inl (Sum.inl.inj h)
          · exact Or.inr (Sum.inl.inj h)
        have h2 : 0 < K y m := (label_support y m).mpr h1
        exact h2
    · constructor
      · intro h
        have h0 : (0 : ℝ) < 0 := h
        exact absurd h0 (lt_irrefl 0)
      · intro h
        rcases h with h | h
        · cases h
        · cases h

/- Named ten-class policies. The designated free rule and the rule with one reversed cycle
   decision are explicit definitions, so their errors do not rest on an existential
   statement. No indexed theorem is used. -/

/-- An eight-class policy with a constant review rate spends that rate. -/
theorem spend_same (p : Policy) {c : ℝ} (h : ∀ m, p.r m = c) : spend p = c := by
  have t : ∑ m : Obs, ∑ y : Label, (1 / 8 : ℝ) * K y m = 1 :=
    tab_total (fun _ : Label => (1 / 8 : ℝ)) K eighth_sum row_sum
  have e : ∑ m : Obs, (∑ y : Label, (1 / 8 : ℝ) * K y m) * p.r m =
      ∑ m : Obs, (∑ y : Label, (1 / 8 : ℝ) * K y m) * c :=
    Finset.sum_congr rfl (fun m _ =>
      congrArg (fun z : ℝ => (∑ y : Label, (1 / 8 : ℝ) * K y m) * z) (h m))
  have e1 : (∑ m : Obs, ∑ y : Label, (1 / 8 : ℝ) * K y m) * c =
      ∑ m : Obs, (∑ y : Label, (1 / 8 : ℝ) * K y m) * c := by
    rw [Finset.sum_mul]
  have e2 : spend p = (∑ m : Obs, ∑ y : Label, (1 / 8 : ℝ) * K y m) * c :=
    e.trans e1.symm
  rw [e2, t, one_mul]

/-- Original-label errors of the explicit extended witness. -/
theorem wit2_inl (b : Label2 → Bool) (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m)
    (h1 : ∀ m, r m ≤ 1) (q g : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1)
    (y : Label) :
    classErr2 b (wit2 b r h0 h1 q g q0 q1 g0 g1) (Sum.inl y) =
      classErr (oldB b) (wit (oldB b) r h0 h1) y := by
  have e : ∀ m : Obs, miss2 b (wit2 b r h0 h1 q g q0 q1 g0 g1) (Sum.inl y) (some m) =
      miss (oldB b) (wit (oldB b) r h0 h1) y m := fun _ => rfl
  have e1 : ∑ m : Obs, K y m *
        miss2 b (wit2 b r h0 h1 q g q0 q1 g0 g1) (Sum.inl y) (some m) =
      ∑ m : Obs, K y m * miss (oldB b) (wit (oldB b) r h0 h1) y m :=
    Finset.sum_congr rfl (fun m _ => congrArg (fun z : ℝ => K y m * z) (e m))
  exact (class2_inl b (wit2 b r h0 h1 q g q0 q1 g0 g1) y).trans e1

/-- New-pair errors of the explicit extended witness when U and V are separated. -/
theorem wit2_inr (b : Label2 → Bool) (hb : ¬ b (Sum.inr false) = b (Sum.inr true))
    (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m ≤ 1) (q g : ℝ) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    classErr2 b (wit2 b r h0 h1 q g q0 q1 g0 g1) (Sum.inr false) = (1 - q) * (1 - g) ∧
    classErr2 b (wit2 b r h0 h1 q g q0 q1 g0 g1) (Sum.inr true) = (1 - q) * g := by
  constructor
  · rw [class2_inr]
    change (1 - q) * (1 - g) +
      q * (1 - hit (b (Sum.inr false)) (b (Sum.inr false))) = (1 - q) * (1 - g)
    rw [hit_self]
    linarith
  · rw [class2_inr]
    change (1 - q) * (1 - (1 - g)) +
      q * (1 - (1 - hit (b (Sum.inr false)) (b (Sum.inr true)))) = (1 - q) * g
    rw [hit_ne hb]
    linarith

/-- Expenditure of the explicit extended witness. -/
theorem wit2_spend (b : Label2 → Bool) (r : Obs → ℝ) (h0 : ∀ m, 0 ≤ r m)
    (h1 : ∀ m, r m ≤ 1) (q g : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    spend2 (wit2 b r h0 h1 q g q0 q1 g0 g1) =
      9 / 20 * spend (wit (oldB b) r h0 h1) + 11 / 20 * q := by
  have e : spend (oldPol (wit2 b r h0 h1 q g q0 q1 g0 g1)) =
      spend (wit (oldB b) r h0 h1) := by
    change ∑ m : Obs, (∑ y : Label, (1 / 8 : ℝ) * K y m) * r m =
      ∑ m : Obs, (∑ y : Label, (1 / 8 : ℝ) * K y m) * r m
    rfl
  have e1 : (wit2 b r h0 h1 q g q0 q1 g0 g1).r none = q := rfl
  rw [spend2_eq, e, e1]

/-- Without review the designated eight-class rule has error 2/5 in every class, whatever
    the partition. -/
theorem free_any (b : Label → Bool) (y : Label) :
    classErr b (wit b (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)) y =
      2 / 5 := by
  have hg : ∀ m : Obs, gp b (fun _ => 0) m = 1 := by
    intro m
    change 1 - (0 : ℝ) * (1 - (unc b m : ℝ)) = 1
    linarith
  obtain ⟨k, i⟩ := y
  obtain ⟨j, hj⟩ := nx_surj i
  subst hj
  cases k
  · have e := err_L b (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one) j
    rw [hg (false, false, nx j), hg (false, true, nx j), hg (true, false, j)] at e
    exact e.trans (by norm_num)
  · have e := err_R b (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one) j
    rw [hg (false, false, nx j), hg (false, true, j), hg (true, true, j)] at e
    exact e.trans (by norm_num)

/-- The designated free rule on the ten-class instance: no review, a fair guess on cross
    pairs, the first endpoint on cycle pairs and U on the new pair. -/
noncomputable def freePol2 (b : Label2 → Bool) : Policy2 :=
  wit2 b (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one) 0 1 le_rfl zero_le_one
    zero_le_one le_rfl

/-- The decisions of freePol2 are those of the designated decoder. -/
theorem freePol2_rule (b : Label2 → Bool) :
    (∀ m, (freePol2 b).r m = 0) ∧
    (∀ n : Bool × Ix,
      (freePol2 b).free (some (false, n)) (Sum.inl (u (false, n))) = 1 / 2 ∧
      (freePol2 b).free (some (false, n)) (Sum.inl (v (false, n))) = 1 / 2) ∧
    (∀ n : Bool × Ix, (freePol2 b).free (some (true, n)) (Sum.inl (u (true, n))) = 1) ∧
    (freePol2 b).free none (Sum.inr false) = 1 := by
  refine ⟨fun m => ?_, fun n => ?_, fun n => ?_, rfl⟩
  · cases m with
    | none => exact rfl
    | some m => exact rfl
  · have g : gU (false, n) = 1 / 2 := rfl
    constructor
    · change guess (false, n) (u (false, n)) = 1 / 2
      exact (guess_u (false, n)).trans g
    · change guess (false, n) (v (false, n)) = 1 / 2
      rw [guess_v, g]
      norm_num
  · have g : gU (true, n) = 1 := rfl
    change guess (true, n) (u (true, n)) = 1
    exact (guess_u (true, n)).trans g

/-- The designated ten-class rule has errors 2/5 on every original label, 0 on U and 1 on
    V. Its mean error is the free Bayes error and it spends nothing. -/
theorem freePol2_errors (b : Label2 → Bool) :
    (∀ y : Label, classErr2 b (freePol2 b) (Sum.inl y) = 2 / 5) ∧
    classErr2 b (freePol2 b) (Sum.inr false) = 0 ∧
    classErr2 b (freePol2 b) (Sum.inr true) = 1 ∧
    meanErr2 b (freePol2 b) = freeBayes2 ∧ spend2 (freePol2 b) = 0 := by
  have h1 : ∀ y : Label, classErr2 b (freePol2 b) (Sum.inl y) = 2 / 5 := fun y =>
    (wit2_inl b (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one) 0 1 le_rfl
      zero_le_one zero_le_one le_rfl y).trans (free_any (oldB b) y)
  have h2 : classErr2 b (freePol2 b) (Sum.inr false) = 0 := by
    rw [class2_inr]
    change (1 - (0 : ℝ)) * (1 - 1) +
      0 * (1 - hit (b (Sum.inr false)) (b (Sum.inr false))) = 0
    linarith
  have h3 : classErr2 b (freePol2 b) (Sum.inr true) = 1 := by
    rw [class2_inr]
    change (1 - (0 : ℝ)) * (1 - (1 - 1)) +
      0 * (1 - (1 - hit (b (Sum.inr false)) (b (Sum.inr true)))) = 1
    linarith
  have h4 : meanErr2 b (freePol2 b) = freeBayes2 := by
    rw [mean2_const h1, h2, h3, freeBayes2_eq]
    norm_num
  have h5 : spend2 (freePol2 b) = 0 := by
    have e : spend (oldPol (freePol2 b)) = 0 :=
      spend_same (c := 0) (oldPol (freePol2 b)) (fun _ => rfl)
    have e1 : (freePol2 b).r none = 0 := rfl
    rw [spend2_eq, e, e1]
    norm_num
  exact ⟨h1, h2, h3, h4, h5⟩

/- The population safeguard does not control the original group. -/

/-- Original-group mean error of a ten-class policy. -/
noncomputable def oldMean2 (b : Label2 → Bool) (p : Policy2) : ℝ :=
  ∑ y : Label, (1 / 8 : ℝ) * classErr2 b p (Sum.inl y)

/-- Exact decomposition of the population mean error. -/
theorem mean2_split (b : Label2 → Bool) (p : Policy2) :
    meanErr2 b p = 9 / 20 * oldMean2 b p + 143 / 270 * classErr2 b p (Sum.inr false) +
      11 / 540 * classErr2 b p (Sum.inr true) := by
  have e : meanErr2 b p =
      ∑ y : Label, prior2 (Sum.inl y) * classErr2 b p (Sum.inl y) +
        (prior2 (Sum.inr false) * classErr2 b p (Sum.inr false) +
          prior2 (Sum.inr true) * classErr2 b p (Sum.inr true)) :=
    sum_label2 (fun y => prior2 y * classErr2 b p y)
  have e1 : ∑ y : Label, prior2 (Sum.inl y) * classErr2 b p (Sum.inl y) =
      9 / 20 * oldMean2 b p := by
    have e2 : 9 / 20 * oldMean2 b p =
        ∑ y : Label, 9 / 20 * ((1 / 8 : ℝ) * classErr2 b p (Sum.inl y)) := by
      change 9 / 20 * (∑ y : Label, (1 / 8 : ℝ) * classErr2 b p (Sum.inl y)) =
        ∑ y : Label, 9 / 20 * ((1 / 8 : ℝ) * classErr2 b p (Sum.inl y))
      rw [Finset.mul_sum]
    rw [e2]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [prior2_inl]
    linarith
  rw [e, e1, prior2_U, prior2_V]
  linarith

theorem spot_self {I : Type} [DecidableEq I] (a : I) (x : ℝ) : twoPt a a x 0 a = x := by
  have h : a = a := rfl
  have a1 : (if a = a then x else 0) = x := if_pos h
  have a2 : (if a = a then (0 : ℝ) else 0) = 0 := if_pos h
  change (if a = a then x else 0) + (if a = a then (0 : ℝ) else 0) = x
  rw [a1, a2, add_zero]

/-- The cycle pair of L_0 and L_1, whose free decision is reversed. -/
def turned : Obs := (true, false, false, false)

/-- First-endpoint probability of the designated rule with one reversed cycle decision. -/
noncomputable def turnU (m : Obs) : ℝ := if m = turned then 0 else gU m

theorem turnU_bounds (m : Obs) : 0 ≤ turnU m ∧ turnU m ≤ 1 := by
  by_cases h : m = turned
  · have e : turnU m = 0 := if_pos h
    rw [e]
    exact ⟨le_rfl, zero_le_one⟩
  · have e : turnU m = gU m := if_neg h
    rw [e]
    exact gU_bounds m

noncomputable def turnGuess (m : Obs) (y : Label) : ℝ :=
  twoPt (u m) (v m) (turnU m) (1 - turnU m) y

theorem turnGuess_nonneg (m : Obs) (y : Label) : 0 ≤ turnGuess m y :=
  twoPt_nonneg (u m) (v m) (turnU_bounds m).1 (sub_nonneg.mpr (turnU_bounds m).2) y

theorem turnGuess_sum (m : Obs) : ∑ y : Label, turnGuess m y = 1 := by
  have e : ∑ y : Label, turnGuess m y = turnU m + (1 - turnU m) :=
    twoPt_total (u m) (v m) (turnU m) (1 - turnU m)
  rw [e]
  linarith

/-- Only the decision on the pair of L_0 and L_1 changes, and there the second endpoint is
    always predicted. -/
theorem turn_only : (∀ (m : Obs) (y : Label), ¬ m = turned → turnGuess m y = guess m y) ∧
    turnGuess turned (v turned) = 1 := by
  constructor
  · intro m y h
    have e : turnU m = gU m := if_neg h
    have e1 := congrArg (fun t : ℝ => twoPt (u m) (v m) t (1 - t) y) e
    exact e1
  · have h : turned = turned := rfl
    have e : turnU turned = 0 := if_pos h
    have g : turnGuess turned (v turned) = 1 - turnU turned :=
      twoPt_r (u_ne_v turned) (turnU turned) (1 - turnU turned)
    rw [g, e]
    norm_num

/-- The reversed decision raises the mean contribution of one pair by 1/40. -/
theorem turn_term (m : Obs) :
    1 / 8 * (pU m * (1 - turnU m) + pV m * turnU m) =
      low m + twoPt turned turned (1 / 40) 0 m := by
  by_cases h : m = turned
  · subst h
    have h0 : turned = turned := rfl
    have e1 : turnU turned = 0 := if_pos h0
    have e2 : pU turned = 7 / 20 := pU_cycle (false, (false, false))
    have e3 : pV turned = 3 / 20 := pV_cycle (false, (false, false))
    have e4 : low turned = 3 / 160 := rfl
    rw [e1, e2, e3, e4, spot_self]
    norm_num
  · have e1 : turnU m = gU m := if_neg h
    have e5 : twoPt turned turned (1 / 40) 0 m = 0 := twoPt_o h h (1 / 40) 0
    rw [e1, e5]
    obtain ⟨z, n⟩ := m
    cases z
    · have g1 : gU (false, n) = 1 / 2 := rfl
      have g2 : low (false, n) = 1 / 32 := rfl
      rw [pU_cross n, pV_cross n, g1, g2]
      norm_num
    · have g1 : gU (true, n) = 1 := rfl
      have g2 : low (true, n) = 3 / 160 := rfl
      rw [pU_cycle n, pV_cycle n, g1, g2]
      norm_num

/-- Eight-class policy with constant review rate c that ignores the reviewed bit. -/
noncomputable def turnPol (c : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1) : Policy :=
  Policy.mk (fun _ => c) turnGuess (fun m _ => turnGuess m) (fun _ => c0) (fun _ => c1)
    turnGuess_nonneg turnGuess_sum (fun m _ => turnGuess_nonneg m)
    (fun m _ => turnGuess_sum m)

theorem turnPol_miss (b : Label → Bool) (c : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1) (y : Label)
    (m : Obs) : miss b (turnPol c c0 c1) y m = 1 - turnGuess m y := by
  change (1 - c) * (1 - turnGuess m y) + c * (1 - turnGuess m y) = 1 - turnGuess m y
  linarith

/-- The mean error with one reversed cycle decision is 17/40. -/
theorem turnPol_mean (b : Label → Bool) (c : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    meanErr b (turnPol c c0 c1) = 17 / 40 := by
  have e : ∀ m : Obs, (1 / 8 : ℝ) * (pU m * miss b (turnPol c c0 c1) (u m) m +
      pV m * miss b (turnPol c c0 c1) (v m) m) =
      low m + twoPt turned turned (1 / 40) 0 m := by
    intro m
    have g1 : turnGuess m (u m) = turnU m :=
      twoPt_l (u_ne_v m) (turnU m) (1 - turnU m)
    have g2 : turnGuess m (v m) = 1 - turnU m :=
      twoPt_r (u_ne_v m) (turnU m) (1 - turnU m)
    rw [turnPol_miss b c c0 c1 (u m) m, turnPol_miss b c c0 c1 (v m) m, g1, g2,
      ← turn_term m]
    linarith
  have e1 : ∑ m : Obs, (1 / 8 : ℝ) * (pU m * miss b (turnPol c c0 c1) (u m) m +
      pV m * miss b (turnPol c c0 c1) (v m) m) =
      ∑ m : Obs, (low m + twoPt turned turned (1 / 40) 0 m) :=
    Finset.sum_congr rfl (fun m _ => e m)
  have e2 : ∑ m : Obs, twoPt turned turned (1 / 40) 0 m = 1 / 40 + 0 :=
    twoPt_total turned turned (1 / 40) 0
  rw [mean_eq, e1, Finset.sum_add_distrib, low_sum, e2]
  norm_num

noncomputable def turnFree2 : Obs2 → Label2 → ℝ
  | none => pair0 1
  | some m => lift0 (turnGuess m)

noncomputable def turnPaid2 (b : Label2 → Bool) : Obs2 → Bool → Label2 → ℝ
  | none, z => pair0 (hit (b (Sum.inr false)) z)
  | some m, _ => lift0 (turnGuess m)

theorem turnFree2_nonneg (m : Obs2) (y : Label2) : 0 ≤ turnFree2 m y := by
  cases m with
  | none => exact pair0_nonneg 1 zero_le_one le_rfl y
  | some m => exact lift0_nonneg (turnGuess m) (turnGuess_nonneg m) y

theorem turnFree2_sum (m : Obs2) : ∑ y : Label2, turnFree2 m y = 1 := by
  cases m with
  | none => exact pair0_sum 1
  | some m => exact (lift0_sum (turnGuess m)).trans (turnGuess_sum m)

theorem turnPaid2_nonneg (b : Label2 → Bool) (m : Obs2) (z : Bool) (y : Label2) :
    0 ≤ turnPaid2 b m z y := by
  cases m with
  | none =>
    exact pair0_nonneg (hit (b (Sum.inr false)) z) (hit_bounds (b (Sum.inr false)) z).1
      (hit_bounds (b (Sum.inr false)) z).2 y
  | some m => exact lift0_nonneg (turnGuess m) (turnGuess_nonneg m) y

theorem turnPaid2_sum (b : Label2 → Bool) (m : Obs2) (z : Bool) :
    ∑ y : Label2, turnPaid2 b m z y = 1 := by
  cases m with
  | none => exact pair0_sum (hit (b (Sum.inr false)) z)
  | some m => exact (lift0_sum (turnGuess m)).trans (turnGuess_sum m)

/-- Review original pairs at rate c without using the bit, reverse one original cycle
    decision, and review the new pair at rate q. -/
noncomputable def turnPol2 (b : Label2 → Bool) (c q : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) : Policy2 :=
  Policy2.mk (rate2 (fun _ => c) q) turnFree2 (turnPaid2 b)
    (rate2_nonneg (r := fun _ => c) (fun _ => c0) q0)
    (rate2_le_one (r := fun _ => c) (fun _ => c1) q1)
    turnFree2_nonneg turnFree2_sum (turnPaid2_nonneg b) (turnPaid2_sum b)

theorem turnPol2_old (b : Label2 → Bool) (c q : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) (y : Label) :
    classErr2 b (turnPol2 b c q c0 c1 q0 q1) (Sum.inl y) =
      classErr (oldB b) (turnPol c c0 c1) y := by
  have e : ∀ m : Obs, miss2 b (turnPol2 b c q c0 c1 q0 q1) (Sum.inl y) (some m) =
      miss (oldB b) (turnPol c c0 c1) y m := fun _ => rfl
  have e1 : ∑ m : Obs, K y m *
        miss2 b (turnPol2 b c q c0 c1 q0 q1) (Sum.inl y) (some m) =
      ∑ m : Obs, K y m * miss (oldB b) (turnPol c c0 c1) y m :=
    Finset.sum_congr rfl (fun m _ => congrArg (fun z : ℝ => K y m * z) (e m))
  exact (class2_inl b (turnPol2 b c q c0 c1 q0 q1) y).trans e1

/-- Exact group mean, new-pair errors, population mean and expenditure of turnPol2. -/
theorem turnPol2_errors (b : Label2 → Bool)
    (hb : ¬ b (Sum.inr false) = b (Sum.inr true)) (c q : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    oldMean2 b (turnPol2 b c q c0 c1 q0 q1) = 17 / 40 ∧
    classErr2 b (turnPol2 b c q c0 c1 q0 q1) (Sum.inr false) = 0 ∧
    classErr2 b (turnPol2 b c q c0 c1 q0 q1) (Sum.inr true) = 1 - q ∧
    meanErr2 b (turnPol2 b c q c0 c1 q0 q1) = 153 / 800 + 11 / 540 * (1 - q) ∧
    spend2 (turnPol2 b c q c0 c1 q0 q1) = 9 / 20 * c + 11 / 20 * q := by
  have m1 : oldMean2 b (turnPol2 b c q c0 c1 q0 q1) = 17 / 40 := by
    have e : ∑ y : Label, (1 / 8 : ℝ) *
          classErr2 b (turnPol2 b c q c0 c1 q0 q1) (Sum.inl y) =
        ∑ y : Label, (1 / 8 : ℝ) * classErr (oldB b) (turnPol c c0 c1) y :=
      Finset.sum_congr rfl (fun y _ =>
        congrArg (fun z : ℝ => (1 / 8 : ℝ) * z) (turnPol2_old b c q c0 c1 q0 q1 y))
    exact e.trans (turnPol_mean (oldB b) c c0 c1)
  have m2 : classErr2 b (turnPol2 b c q c0 c1 q0 q1) (Sum.inr false) = 0 := by
    rw [class2_inr]
    change (1 - q) * (1 - 1) +
      q * (1 - hit (b (Sum.inr false)) (b (Sum.inr false))) = 0
    rw [hit_self]
    linarith
  have m3 : classErr2 b (turnPol2 b c q c0 c1 q0 q1) (Sum.inr true) = 1 - q := by
    rw [class2_inr]
    change (1 - q) * (1 - (1 - 1)) +
      q * (1 - (1 - hit (b (Sum.inr false)) (b (Sum.inr true)))) = 1 - q
    rw [hit_ne hb]
    linarith
  have m4 : meanErr2 b (turnPol2 b c q c0 c1 q0 q1) =
      153 / 800 + 11 / 540 * (1 - q) := by
    rw [mean2_split, m1, m2, m3]
    linarith
  have m5 : spend2 (turnPol2 b c q c0 c1 q0 q1) = 9 / 20 * c + 11 / 20 * q := by
    have e : spend (oldPol (turnPol2 b c q c0 c1 q0 q1)) = c :=
      spend_same (c := c) (oldPol (turnPol2 b c q c0 c1 q0 q1)) (fun _ => rfl)
    have e1 : (turnPol2 b c q c0 c1 q0 q1).r none = q := rfl
    rw [spend2_eq, e, e1]
  exact ⟨m1, m2, m3, m4, m5⟩

/-- The population safeguard can hold strictly while the original group has mean error
    17/40, above its own free Bayes error 2/5. This happens at full review with population
    mean 153/800, and also at expenditure exactly one half. -/
theorem safeguard_not_groupwise (b : Label2 → Bool)
    (hb : ¬ b (Sum.inr false) = b (Sum.inr true)) :
    (∃ p : Policy2, (∀ m, p.r m = 1) ∧ oldMean2 b p = 17 / 40 ∧
      freeBayes < oldMean2 b p ∧ meanErr2 b p = 153 / 800 ∧ meanErr2 b p < freeBayes2) ∧
    (∃ p : Policy2, spend2 p = 1 / 2 ∧ oldMean2 b p = 17 / 40 ∧
      freeBayes < oldMean2 b p ∧ meanErr2 b p < freeBayes2) := by
  have z0 : (0 : ℝ) ≤ 1 := zero_le_one
  have a0 : (0 : ℝ) ≤ 10 / 11 := by norm_num
  have a1 : (10 / 11 : ℝ) ≤ 1 := by norm_num
  obtain ⟨h1, _, _, h2, _⟩ := turnPol2_errors b hb 1 1 z0 le_rfl z0 le_rfl
  obtain ⟨k1, _, _, k2, k3⟩ := turnPol2_errors b hb 0 (10 / 11) le_rfl z0 a0 a1
  have h3 : meanErr2 b (turnPol2 b 1 1 z0 le_rfl z0 le_rfl) = 153 / 800 :=
    h2.trans (by norm_num)
  constructor
  · refine ⟨turnPol2 b 1 1 z0 le_rfl z0 le_rfl, ?_, h1, ?_, h3, ?_⟩
    · intro m
      cases m with
      | none => exact rfl
      | some m => exact rfl
    · rw [h1, freeBayes_eq]
      norm_num
    · rw [h3, freeBayes2_eq]
      norm_num
  · refine ⟨turnPol2 b 0 (10 / 11) le_rfl z0 a0 a1, k3.trans (by norm_num), k1, ?_, ?_⟩
    · rw [k1, freeBayes_eq]
      norm_num
    · rw [k2, freeBayes2_eq]
      norm_num

/- Explicit ten-class lotteries. The draw weights, the review rates and the new-pair guess
   are named. -/

theorem half_facts : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by
  constructor <;> norm_num

/-- Policy used when the extension of Q is drawn: review every cross pair, no cycle pair and
    half of the new pair. Unreviewed new pairs are labelled U with probability g. -/
noncomputable def sideBudget (g : ℝ) (g0 : 0 ≤ g) (g1 : g ≤ 1) : Policy2 :=
  wit2 (extend2 sideQ) rateQ rateQ_nonneg rateQ_le_one (1 / 2) g half_facts.1
    half_facts.2 g0 g1

/-- Policy used when the extension of P is drawn: review exactly the cut cross pairs, every
    cycle pair at rate x and the new pair at rate q. -/
noncomputable def parityBudget (x q g : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) : Policy2 :=
  wit2 (extend2 parityP) (rateP parityP x) (rateP_nonneg parityP x x0)
    (rateP_le_one parityP x x1) q g q0 q1 g0 g1

/-- The policy family that reads the drawn partition. -/
noncomputable def mixBudget (x q g : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) : Cut2 → Policy2 :=
  pick2 (sideBudget g g0 g1) (parityBudget x q g x0 x1 q0 q1 g0 g1)

theorem sideBudget_spec (g : ℝ) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    (∀ y : Label, classErr2 (extend2 sideQ) (sideBudget g g0 g1) (Sum.inl y) = 3 / 20) ∧
    classErr2 (extend2 sideQ) (sideBudget g g0 g1) (Sum.inr false) =
      (1 - 1 / 2) * (1 - g) ∧
    classErr2 (extend2 sideQ) (sideBudget g g0 g1) (Sum.inr true) = (1 - 1 / 2) * g ∧
    spend2 (sideBudget g g0 g1) = 1 / 2 := by
  have n := wit2_inr (extend2 sideQ) (extend2_split sideQ) rateQ rateQ_nonneg rateQ_le_one
    (1 / 2) g half_facts.1 half_facts.2 g0 g1
  refine ⟨fun y => ?_, n.1, n.2, ?_⟩
  · have e := wit2_inl (extend2 sideQ) rateQ rateQ_nonneg rateQ_le_one (1 / 2) g
      half_facts.1 half_facts.2 g0 g1 y
    rw [oldB_extend2] at e
    exact e.trans (Q_err y)
  · have e := wit2_spend (extend2 sideQ) rateQ rateQ_nonneg rateQ_le_one (1 / 2) g
      half_facts.1 half_facts.2 g0 g1
    rw [oldB_extend2, Q_spend] at e
    exact e.trans (by norm_num)

theorem parityBudget_spec (x q g : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    (∀ y : Label, classErr2 (extend2 parityP) (parityBudget x q g x0 x1 q0 q1 g0 g1)
      (Sum.inl y) = 1 / 8 + 3 / 20 * (1 - x)) ∧
    classErr2 (extend2 parityP) (parityBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inr false) =
      (1 - q) * (1 - g) ∧
    classErr2 (extend2 parityP) (parityBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inr true) =
      (1 - q) * g ∧
    spend2 (parityBudget x q g x0 x1 q0 q1 g0 g1) =
      9 / 20 * ((4 + 8 * x) / 16) + 11 / 20 * q := by
  have n := wit2_inr (extend2 parityP) (extend2_split parityP) (rateP parityP x)
    (rateP_nonneg parityP x x0) (rateP_le_one parityP x x1) q g q0 q1 g0 g1
  have hc0 : (crossCount parityP : ℝ) = ((4 : ℕ) : ℝ) :=
    congrArg (fun n : ℕ => (n : ℝ)) parity_cross
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have hc : (crossCount parityP : ℝ) = 4 := hc0.trans h4
  refine ⟨fun y => ?_, n.1, n.2, ?_⟩
  · have e := wit2_inl (extend2 parityP) (rateP parityP x) (rateP_nonneg parityP x x0)
      (rateP_le_one parityP x x1) q g q0 q1 g0 g1 y
    rw [oldB_extend2] at e
    exact e.trans (P_rate parity_cycle x x0 x1 y)
  · have e := wit2_spend (extend2 parityP) (rateP parityP x) (rateP_nonneg parityP x x0)
      (rateP_le_one parityP x x1) q g q0 q1 g0 g1
    rw [oldB_extend2, spend_rateP parityP x x0 x1, hc] at e
    exact e.trans (by linarith)

/-- Full review of any exogenous lottery that draws the extension of Q with probability s
    and that of P otherwise. -/
theorem lot2_full_weights {s : ℝ} (s0 : 0 ≤ s) {L : Lottery2} (hI : IndepAll2 L)
    (hw : ∀ b : Cut2, wt2 L b = twoPt (extend2 sideQ) (extend2 parityP) s (1 - s) b) :
    ∃ f : Cut2 → Policy2, (∀ b m, (f b).r m = 1) ∧
      (∀ y : Label, lotClass2 L f (Sum.inl y) = 1 / 8 + s / 40) ∧
      lotClass2 L f (Sum.inr false) = 0 ∧ lotClass2 L f (Sum.inr true) = 0 ∧
      lotMean2 L f = 9 / 20 * (1 / 8 + s / 40) ∧ lotWorst2 L f = 1 / 8 + s / 40 := by
  obtain ⟨F, F1, F2, F3, F4⟩ := side2_full
  obtain ⟨H, H1, H2, H3, H4⟩ := parity2_full
  have c1 : ∀ y : Label, lotClass2 L (pick2 F H) (Sum.inl y) = 1 / 8 + s / 40 := by
    intro y
    have e := mix2_class hI hw F H (Sum.inl y) (F2 y) (H2 y)
    rw [e]
    linarith
  have c2 : lotClass2 L (pick2 F H) (Sum.inr false) = 0 := by
    have e := mix2_class hI hw F H (Sum.inr false) F3 H3
    rw [e]
    linarith
  have c3 : lotClass2 L (pick2 F H) (Sum.inr true) = 0 := by
    have e := mix2_class hI hw F H (Sum.inr true) F4 H4
    rw [e]
    linarith
  refine ⟨pick2 F H, ?_, c1, c2, c3, ?_, ?_⟩
  · intro b m
    rcases pick2_or F H b with h | h
    · rw [h]
      exact F1 m
    · rw [h]
      exact H1 m
  · rw [lot2_mean_const c1, c2, c3]
    linarith
  · refine lot2_worst_eq (Sum.inl (false, false, false)) ?_ (c1 (false, false, false))
    intro y
    rcases y with y | z
    · exact le_of_eq (c1 y)
    · cases z
      · rw [c2]
        linarith
      · rw [c3]
        linarith

/-- The half-budget policy for the same lottery with 0 ≤ s ≤ 13/25. The review rates x and
    q and the new-pair guess g are determined by s. Every draw spends exactly one half, the
    safeguard holds with equality, and all original labels and V share the maximal error. -/
theorem lot2_weights {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 13 / 25) {L : Lottery2}
    (hI : IndepAll2 L)
    (hw : ∀ b : Cut2, wt2 L b = twoPt (extend2 sideQ) (extend2 parityP) s (1 - s) b) :
    ∃ (x q g : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (g0 : 0 ≤ g)
      (g1 : g ≤ 1),
      ((1 - s) * x = (325 - 625 * s) / 1218 ∧ q = (31 - 18 * x) / 44 ∧
        (1807 - 24 * s) / 4466 * g = 477 / 2030 - 39 / 812 * s) ∧
      (∀ b : Cut2, drawSpend2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) b =
        1 / 2 * wt2 L b) ∧
      (∀ y : Label, lotClass2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inl y) =
        477 / 2030 - 39 / 812 * s) ∧
      lotClass2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inr false) =
        (1807 - 24 * s) / 4466 - (477 / 2030 - 39 / 812 * s) ∧
      lotClass2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inr true) =
        477 / 2030 - 39 / 812 * s ∧
      lotMean2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) = freeBayes2 ∧
      lotWorst2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) = 477 / 2030 - 39 / 812 * s := by
  obtain ⟨x, x0, x1, hx⟩ := share_exists (1 - s) ((325 - 625 * s) / 1218) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (31 - 18 * x) / 44 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by
    rw [hq]
    linarith
  have q1 : q ≤ 1 := by
    rw [hq]
    linarith
  obtain ⟨g, g0, g1, hg⟩ := share_exists ((1807 - 24 * s) / 4466)
    (477 / 2030 - 39 / 812 * s) (by linarith) (by linarith) (by linarith)
  have D : s * (1 - 1 / 2) + (1 - s) * (1 - q) = (1807 - 24 * s) / 4466 := by
    have k1 : s * (1 - 1 / 2) + (1 - s) * (1 - (31 - 18 * x) / 44) =
        s / 2 + (1 - s) * (13 / 44) + 18 / 44 * ((1 - s) * x) := by linarith
    rw [hq, k1, hx]
    linarith
  obtain ⟨A1, A2, A3, A4⟩ := sideBudget_spec g g0 g1
  obtain ⟨B1, B2, B3, B4⟩ := parityBudget_spec x q g x0 x1 q0 q1 g0 g1
  have B5 : spend2 (parityBudget x q g x0 x1 q0 q1 g0 g1) = 1 / 2 := by
    rw [B4, hq]
    linarith
  have c1 : ∀ y : Label, lotClass2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inl y) =
      477 / 2030 - 39 / 812 * s := by
    intro y
    have e : lotClass2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inl y) =
        s * (3 / 20) + (1 - s) * (1 / 8 + 3 / 20 * (1 - x)) :=
      mix2_class hI hw (sideBudget g g0 g1) (parityBudget x q g x0 x1 q0 q1 g0 g1)
        (Sum.inl y) (A1 y) (B1 y)
    have k1 : s * (3 / 20) + (1 - s) * (1 / 8 + 3 / 20 * (1 - x)) =
        s * (3 / 20) + (1 - s) * (11 / 40) - 3 / 20 * ((1 - s) * x) := by linarith
    rw [e, k1, hx]
    linarith
  have c2 : lotClass2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inr false) =
      (1807 - 24 * s) / 4466 - (477 / 2030 - 39 / 812 * s) := by
    have e : lotClass2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inr false) =
        s * ((1 - 1 / 2) * (1 - g)) + (1 - s) * ((1 - q) * (1 - g)) :=
      mix2_class hI hw (sideBudget g g0 g1) (parityBudget x q g x0 x1 q0 q1 g0 g1)
        (Sum.inr false) A2 B2
    have k1 : s * ((1 - 1 / 2) * (1 - g)) + (1 - s) * ((1 - q) * (1 - g)) =
        (s * (1 - 1 / 2) + (1 - s) * (1 - q)) -
          (s * (1 - 1 / 2) + (1 - s) * (1 - q)) * g := by linarith
    rw [e, k1, D, hg]
  have c3 : lotClass2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inr true) =
      477 / 2030 - 39 / 812 * s := by
    have e : lotClass2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) (Sum.inr true) =
        s * ((1 - 1 / 2) * g) + (1 - s) * ((1 - q) * g) :=
      mix2_class hI hw (sideBudget g g0 g1) (parityBudget x q g x0 x1 q0 q1 g0 g1)
        (Sum.inr true) A3 B3
    have k1 : s * ((1 - 1 / 2) * g) + (1 - s) * ((1 - q) * g) =
        (s * (1 - 1 / 2) + (1 - s) * (1 - q)) * g := by linarith
    rw [e, k1, D, hg]
  refine ⟨x, q, g, x0, x1, q0, q1, g0, g1, ⟨hx, hq, hg⟩, ?_, c1, c2, c3, ?_, ?_⟩
  · intro b
    rw [draw_eq2 hI]
    rcases pick2_or (sideBudget g g0 g1) (parityBudget x q g x0 x1 q0 q1 g0 g1) b with
      e | e
    · have e1 : mixBudget x q g x0 x1 q0 q1 g0 g1 b = sideBudget g g0 g1 := e
      rw [e1, A4]
      exact mul_comm _ _
    · have e1 : mixBudget x q g x0 x1 q0 q1 g0 g1 b =
          parityBudget x q g x0 x1 q0 q1 g0 g1 := e
      rw [e1, B5]
      exact mul_comm _ _
  · rw [lot2_mean_const c1, c2, c3, freeBayes2_eq]
    linarith
  · refine lot2_worst_eq (Sum.inr true) ?_ c3
    intro y
    rcases y with y | z
    · exact le_of_eq (c1 y)
    · cases z
      · rw [c2]
        linarith
      · exact le_of_eq c3

/-- On [0, 13/1000] the lottery drawing the extension of Q with probability 40 tol and that
    of P otherwise is eligible and attains the exogenous optimum, with separate exact half
    budgets and a binding safeguard. -/
theorem lot2_optimizer {tol : ℝ} (h0 : 0 ≤ tol) (h1 : tol ≤ 13 / 1000) :
    ∃ (L : Lottery2) (p : Cut2 → Policy2), IndepAll2 L ∧
      (∀ b : Cut2, wt2 L b =
        twoPt (extend2 sideQ) (extend2 parityP) (40 * tol) (1 - 40 * tol) b) ∧
      LotEligible2 tol L ∧ lotMean2 L p = freeBayes2 ∧
      (∀ b : Cut2, drawSpend2 L p b = 1 / 2 * wt2 L b) ∧
      IsLeast (LotVals2 tol (1 / 2)) (lotWorst2 L p) := by
  have s0 : 0 ≤ 40 * tol := by linarith
  have s1 : 40 * tol ≤ 13 / 25 := by linarith
  obtain ⟨L, hI, hw⟩ := mix2_witness (40 * tol) s0 (by linarith)
  obtain ⟨f, f1, _, _, _, fm, fw⟩ := lot2_full_weights s0 hI hw
  obtain ⟨x, q, g, x0, x1, q0, q1, g0, g1, _, pd, _, _, _, pm, pw⟩ :=
    lot2_weights s0 s1 hI hw
  refine ⟨L, mixBudget x q g x0 x1 q0 q1 g0 g1, hI, hw, ?_, pm, pd, ?_⟩
  · refine ⟨1 / 8, full2_optimum, f, f1, ?_, ?_⟩
    · rw [fm, freeBayes2_eq]
      linarith
    · rw [fw]
      linarith
  · have e : lotWorst2 L (mixBudget x q g x0 x1 q0 q1 g0 g1) =
        (954 - 7800 * tol) / 4060 := pw.trans (by linarith)
    rw [e]
    exact (lot2_half h0 h1).1

/- Interpolation of exogenous lotteries on arbitrary finite instances. When a partition is
   drawn by both lotteries, its two policies are merged by mixing unnormalized prediction
   masses and factoring them again into a review rate and two decoders. -/

theorem sum_of_lin {I : Type} [Fintype I] {F A B : I → ℝ} (x y : ℝ)
    (h : ∀ i, F i = x * A i + y * B i) :
    ∑ i : I, F i = x * ∑ i : I, A i + y * ∑ i : I, B i := by
  have e : ∑ i : I, F i = ∑ i : I, (x * A i + y * B i) :=
    Finset.sum_congr rfl (fun i _ => h i)
  exact e.trans (sum_lin2 A B x y)

theorem mix_le {a a' g g' d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (h : a ≤ g) (h' : a' ≤ g') :
    (1 - d) * a + d * a' ≤ (1 - d) * g + d * g' := by
  have a1 : 0 ≤ (1 - d) * (g - a) := mul_nonneg (sub_nonneg.mpr d1) (sub_nonneg.mpr h)
  have a2 : 0 ≤ d * (g' - a') := mul_nonneg d0 (sub_nonneg.mpr h')
  linarith

theorem share_mix {a a' e : ℝ} (A B : ℝ) (he : (a + a') * e = a') :
    (a + a') * ((1 - e) * A + e * B) = a * A + a' * B := by
  have k : (a + a') * ((1 - e) * A + e * B) =
      (a + a') * A - (a + a') * e * A + (a + a') * e * B := by linarith
  rw [k, he]
  linarith

/-- A conditional error is one minus the unpaid and paid masses on the true label. -/
theorem miss_mass {S N : Type} (b : S → Bool) (x : Slot S N → ℝ) (y : S) (m : N) :
    tabMiss b x y m =
      1 - ((1 - tabR x m) * tabF x m y + tabR x m * tabP x m (b y) y) := by
  change (1 - tabR x m) * (1 - tabF x m y) + tabR x m * (1 - tabP x m (b y) y) =
    1 - ((1 - tabR x m) * tabF x m y + tabR x m * tabP x m (b y) y)
  linarith

/-- Two policies have a mixture whose review rate and conditional errors are the convex
    combinations of theirs, for every partition. -/
theorem blend_tables {S N : Type} [Fintype S] [DecidableEq S] {x x' : Slot S N → ℝ}
    (hx : Valid x) (hx' : Valid x') {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    ∃ z : Slot S N → ℝ, Valid z ∧
      (∀ m, tabR z m = (1 - d) * tabR x m + d * tabR x' m) ∧
      ∀ (b : S → Bool) (y : S) (m : N),
        tabMiss b z y m = (1 - d) * tabMiss b x y m + d * tabMiss b x' y m := by
  have a1 : 0 ≤ 1 - d := sub_nonneg.mpr d1
  have U0 : ∀ (m : N) (y : S), 0 ≤ (1 - d) * (1 - tabR x m) * tabF x m y +
      d * (1 - tabR x' m) * tabF x' m y := by
    intro m y
    have a2 : 0 ≤ 1 - tabR x m := sub_nonneg.mpr (hx.2.1 m)
    have a3 : 0 ≤ 1 - tabR x' m := sub_nonneg.mpr (hx'.2.1 m)
    have a4 : 0 ≤ tabF x m y := hx.1 (Sum.inr (Sum.inl (m, y)))
    have a5 : 0 ≤ tabF x' m y := hx'.1 (Sum.inr (Sum.inl (m, y)))
    exact add_nonneg (mul_nonneg (mul_nonneg a1 a2) a4) (mul_nonneg (mul_nonneg d0 a3) a5)
  have US : ∀ m : N, ∑ y : S, ((1 - d) * (1 - tabR x m) * tabF x m y +
      d * (1 - tabR x' m) * tabF x' m y) =
      1 - ((1 - d) * tabR x m + d * tabR x' m) := by
    intro m
    have e := sum_lin2 (tabF x m) (tabF x' m) ((1 - d) * (1 - tabR x m))
      (d * (1 - tabR x' m))
    rw [hx.2.2.1 m, hx'.2.2.1 m] at e
    exact e.trans (by linarith)
  have V0 : ∀ (m : N) (t : Bool) (y : S), 0 ≤ (1 - d) * tabR x m * tabP x m t y +
      d * tabR x' m * tabP x' m t y := by
    intro m t y
    have a2 : 0 ≤ tabR x m := hx.1 (Sum.inl m)
    have a3 : 0 ≤ tabR x' m := hx'.1 (Sum.inl m)
    have a4 : 0 ≤ tabP x m t y := hx.1 (Sum.inr (Sum.inr (m, (t, y))))
    have a5 : 0 ≤ tabP x' m t y := hx'.1 (Sum.inr (Sum.inr (m, (t, y))))
    exact add_nonneg (mul_nonneg (mul_nonneg a1 a2) a4) (mul_nonneg (mul_nonneg d0 a3) a5)
  have VS : ∀ (m : N) (t : Bool), ∑ y : S, ((1 - d) * tabR x m * tabP x m t y +
      d * tabR x' m * tabP x' m t y) = (1 - d) * tabR x m + d * tabR x' m := by
    intro m t
    have e := sum_lin2 (tabP x m t) (tabP x' m t) ((1 - d) * tabR x m) (d * tabR x' m)
    rw [hx.2.2.2 m t, hx'.2.2.2 m t] at e
    exact e.trans (by linarith)
  obtain ⟨z, hz, h1, h2, h3⟩ := table_of_mass
    (fun m => (1 - d) * tabR x m + d * tabR x' m)
    (fun m y => (1 - d) * (1 - tabR x m) * tabF x m y + d * (1 - tabR x' m) * tabF x' m y)
    (fun m t y => (1 - d) * tabR x m * tabP x m t y + d * tabR x' m * tabP x' m t y)
    (tabF x) (fun m y => hx.1 (Sum.inr (Sum.inl (m, y)))) hx.2.2.1 U0 US V0 VS
  refine ⟨z, hz, h1, fun b y m => ?_⟩
  have k2 : (1 - tabR z m) * tabF z m y = (1 - d) * (1 - tabR x m) * tabF x m y +
      d * (1 - tabR x' m) * tabF x' m y := h2 m y
  have k3 : tabR z m * tabP z m (b y) y = (1 - d) * tabR x m * tabP x m (b y) y +
      d * tabR x' m * tabP x' m (b y) y := h3 m (b y) y
  rw [miss_mass b z y m, miss_mass b x y m, miss_mass b x' y m, k2, k3]
  linarith

/-- Mixture of two joint laws with weights 1 - d and d. -/
noncomputable def mixG {S N : Type} (d : ℝ) (q q' : JointG S N) : JointG S N :=
  fun b y m => (1 - d) * q b y m + d * q' b y m

theorem mixG_law {S N : Type} [Fintype S] [DecidableEq S] {w : S → ℝ} {k : S → N → ℝ}
    {q q' : JointG S N} (h : LawG w k q) (h' : LawG w k q') {d : ℝ} (d0 : 0 ≤ d)
    (d1 : d ≤ 1) : LawG w k (mixG d q q') := by
  refine ⟨fun b y m => ?_, fun y m => ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr d1) (h.1 b y m))
      (mul_nonneg d0 (h'.1 b y m))
  · have e : ∑ b : S → Bool, ((1 - d) * q b y m + d * q' b y m) =
        (1 - d) * ∑ b : S → Bool, q b y m + d * ∑ b : S → Bool, q' b y m :=
      sum_lin2 (fun b : S → Bool => q b y m) (fun b : S → Bool => q' b y m) (1 - d) d
    rw [h.2 y m, h'.2 y m] at e
    exact e.trans (by linarith)

/-- Draw probabilities of a mixture. -/
theorem wtG_mix {S N : Type} [Fintype S] [Fintype N] (d : ℝ) (q q' : JointG S N)
    (b : S → Bool) : wtG (mixG d q q') b = (1 - d) * wtG q b + d * wtG q' b := by
  have e1 : ∀ y : S, ∑ m : N, ((1 - d) * q b y m + d * q' b y m) =
      (1 - d) * (∑ m : N, q b y m) + d * (∑ m : N, q' b y m) := fun y =>
    sum_lin2 (fun m : N => q b y m) (fun m : N => q' b y m) (1 - d) d
  have e2 : ∑ y : S, ((1 - d) * (∑ m : N, q b y m) + d * (∑ m : N, q' b y m)) =
      (1 - d) * (∑ y : S, ∑ m : N, q b y m) + d * (∑ y : S, ∑ m : N, q' b y m) :=
    sum_lin2 (fun y : S => ∑ m : N, q b y m) (fun y : S => ∑ m : N, q' b y m) (1 - d) d
  have e3 : ∑ y : S, ∑ m : N, ((1 - d) * q b y m + d * q' b y m) =
      ∑ y : S, ((1 - d) * (∑ m : N, q b y m) + d * (∑ m : N, q' b y m)) :=
    Finset.sum_congr rfl (fun y _ => e1 y)
  exact e3.trans e2

/-- Joint independence is preserved by mixing. -/
theorem mixG_indAll {S N : Type} [Fintype S] [Fintype N] {w : S → ℝ} {k : S → N → ℝ}
    {q q' : JointG S N} (d : ℝ) (h : IndAllG w k q) (h' : IndAllG w k q') :
    IndAllG w k (mixG d q q') := by
  intro b y m
  change (1 - d) * q b y m + d * q' b y m = wtG (mixG d q q') b * (w y * k y m)
  rw [wtG_mix, h b y m, h' b y m]
  linarith

/-- Under joint independence a combined class error is the average over draws. -/
theorem classG_indAll {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) {q : JointG S N} (h : IndAllG w k q) (p : FamG S N) (y : S)
    (hy : 0 < w y) :
    classG w q p y = ∑ b : S → Bool, wtG q b * tabClass k b (p b) y := by
  have e : q = fun b z m => wtG q b * (w z * k z m) :=
    funext (fun b => funext (fun z => funext (fun m => h b z m)))
  have e1 : classG w q p y =
      classG w (fun b z m => wtG q b * (w z * k z m)) p y :=
    congrArg (fun Q : JointG S N => classG w Q p y) e
  exact e1.trans (prodG_class w k (wtG q) p y hy)

theorem mean_blend {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    {Q q q' : JointG S N} {P p p' : FamG S N} {d : ℝ}
    (h : ∀ y, classG w Q P y = (1 - d) * classG w q p y + d * classG w q' p' y) :
    meanG w Q P = (1 - d) * meanG w q p + d * meanG w q' p' := by
  have t : ∀ y : S, w y * classG w Q P y =
      (1 - d) * (w y * classG w q p y) + d * (w y * classG w q' p' y) := by
    intro y
    rw [h y]
    linarith
  have z := sum_of_lin (1 - d) d t
  exact z

/-- Kernel interpolation for two exogenous lotteries with arbitrary supports. One policy
    family for the mixed lottery has the convex combinations of the combined class errors
    and of the review mass of every draw. Common review rates are kept. -/
theorem blend_lottery {S N : Type} [Fintype S] [DecidableEq S] [Fintype N] (w : S → ℝ)
    (k : S → N → ℝ) (hp : ∀ y, 0 < w y) {q q' : JointG S N} (hq : LawG w k q)
    (hq' : LawG w k q') (hI : IndAllG w k q) (hI' : IndAllG w k q') {p p' : FamG S N}
    (h : ∀ b, Valid (p b)) (h' : ∀ b, Valid (p' b)) {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    ∃ P : FamG S N, (∀ b, Valid (P b)) ∧
      (∀ (b : S → Bool) (m : N) (c : ℝ), tabR (p b) m = c → tabR (p' b) m = c →
        tabR (P b) m = c) ∧
      (∀ y, classG w (mixG d q q') P y =
        (1 - d) * classG w q p y + d * classG w q' p' y) ∧
      (∀ b, drawG (mixG d q q') P b = (1 - d) * drawG q p b + d * drawG q' p' b) := by
  have hz : ∀ b : S → Bool, ∃ z : Slot S N → ℝ, Valid z ∧
      (∀ (m : N) (c : ℝ), tabR (p b) m = c → tabR (p' b) m = c → tabR z m = c) ∧
      (∀ m : N, ((1 - d) * wtG q b + d * wtG q' b) * tabR z m =
        (1 - d) * wtG q b * tabR (p b) m + d * wtG q' b * tabR (p' b) m) ∧
      (∀ (y : S) (m : N), ((1 - d) * wtG q b + d * wtG q' b) * tabMiss b z y m =
        (1 - d) * wtG q b * tabMiss b (p b) y m +
          d * wtG q' b * tabMiss b (p' b) y m) := by
    intro b
    have a0 : 0 ≤ (1 - d) * wtG q b :=
      mul_nonneg (sub_nonneg.mpr d1) (wtG_nonneg hq.1 b)
    have a1 : 0 ≤ d * wtG q' b := mul_nonneg d0 (wtG_nonneg hq'.1 b)
    obtain ⟨e, e0, e1, he⟩ := share_or_zero ((1 - d) * wtG q b + d * wtG q' b)
      (d * wtG q' b) a1 (by linarith)
    obtain ⟨z, zv, zr, zm⟩ := blend_tables (h b) (h' b) e0 e1
    refine ⟨z, zv, ?_, ?_, ?_⟩
    · intro m c r1 r2
      rw [zr m, r1, r2]
      linarith
    · intro m
      rw [zr m]
      exact share_mix (tabR (p b) m) (tabR (p' b) m) he
    · intro y m
      rw [zm b y m]
      exact share_mix (tabMiss b (p b) y m) (tabMiss b (p' b) y m) he
  obtain ⟨P, hP⟩ := pick_fun hz
  have o : IndAllG w k (mixG d q q') := mixG_indAll d hI hI'
  refine ⟨P, fun b => (hP b).1, fun b => (hP b).2.1, ?_, ?_⟩
  · intro y
    have t : ∀ b : S → Bool, wtG (mixG d q q') b * tabClass k b (P b) y =
        (1 - d) * (wtG q b * tabClass k b (p b) y) +
          d * (wtG q' b * tabClass k b (p' b) y) := by
      intro b
      have t1 : ∀ m : N, k y m *
          (((1 - d) * wtG q b + d * wtG q' b) * tabMiss b (P b) y m) =
          (1 - d) * wtG q b * (k y m * tabMiss b (p b) y m) +
            d * wtG q' b * (k y m * tabMiss b (p' b) y m) := by
        intro m
        have g : ((1 - d) * wtG q b + d * wtG q' b) * tabMiss b (P b) y m =
            (1 - d) * wtG q b * tabMiss b (p b) y m +
              d * wtG q' b * tabMiss b (p' b) y m := (hP b).2.2.2 y m
        rw [g]
        linarith
      have a1 : ∑ m : N, k y m *
          (((1 - d) * wtG q b + d * wtG q' b) * tabMiss b (P b) y m) =
          (1 - d) * wtG q b * tabClass k b (p b) y +
            d * wtG q' b * tabClass k b (p' b) y := by
        have z := sum_of_lin ((1 - d) * wtG q b) (d * wtG q' b) t1
        exact z
      have a2 : ((1 - d) * wtG q b + d * wtG q' b) * tabClass k b (P b) y =
          ∑ m : N, k y m *
            (((1 - d) * wtG q b + d * wtG q' b) * tabMiss b (P b) y m) := by
        change ((1 - d) * wtG q b + d * wtG q' b) *
            (∑ m : N, k y m * tabMiss b (P b) y m) =
          ∑ m : N, k y m *
            (((1 - d) * wtG q b + d * wtG q' b) * tabMiss b (P b) y m)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        linarith
      rw [wtG_mix, a2, a1]
      linarith
    rw [classG_indAll w k o P y (hp y), classG_indAll w k hI p y (hp y),
      classG_indAll w k hI' p' y (hp y)]
    have z := sum_of_lin (1 - d) d t
    exact z
  · intro b
    have t : ∀ m : N, (∑ y : S, mixG d q q' b y m) * tabR (P b) m =
        (1 - d) * ((∑ y : S, q b y m) * tabR (p b) m) +
          d * ((∑ y : S, q' b y m) * tabR (p' b) m) := by
      intro m
      have g : ((1 - d) * wtG q b + d * wtG q' b) * tabR (P b) m =
          (1 - d) * wtG q b * tabR (p b) m + d * wtG q' b * tabR (p' b) m :=
        (hP b).2.2.1 m
      have g2 : ((1 - d) * wtG q b + d * wtG q' b) * (∑ y : S, w y * k y m) *
          tabR (P b) m = (∑ y : S, w y * k y m) *
            (((1 - d) * wtG q b + d * wtG q' b) * tabR (P b) m) := by linarith
      have o1 : ∑ y : S, mixG d q q' b y m =
          wtG (mixG d q q') b * ∑ y : S, w y * k y m := indAll_obs w k o b m
      have o2 : ∑ y : S, q b y m = wtG q b * ∑ y : S, w y * k y m :=
        indAll_obs w k hI b m
      have o3 : ∑ y : S, q' b y m = wtG q' b * ∑ y : S, w y * k y m :=
        indAll_obs w k hI' b m
      rw [o1, o2, o3, wtG_mix, g2, g]
      linarith
    have z := sum_of_lin (1 - d) d t
    exact z

/-- Full-review eligibility interpolates in the tolerance. -/
theorem near_mix {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hp : ∀ y, 0 < w y) {q q' : JointG S N} (hq : LawG w k q) (hq' : LawG w k q')
    (hI : IndAllG w k q) (hI' : IndAllG w k q') {tol tol' d : ℝ} (d0 : 0 ≤ d)
    (d1 : d ≤ 1) (h : LotNearG ne w k tol q) (h' : LotNearG ne w k tol' q') :
    LotNearG ne w k ((1 - d) * tol + d * tol') (mixG d q q') := by
  obtain ⟨best, hb, f, fv, f1, fm, fw⟩ := h
  obtain ⟨best', hb', f', fv', f1', fm', fw'⟩ := h'
  have eb : best' = best := le_antisymm (least_le hb' hb.1) (least_le hb hb'.1)
  rw [eb] at fw'
  obtain ⟨F, Fv, Fr, Fc, _⟩ := blend_lottery w k hp hq hq' hI hI' fv fv' d0 d1
  refine ⟨best, hb, F, Fv, fun b m => Fr b m 1 (f1 b m) (f1' b m), ?_, ?_⟩
  · rw [mean_blend w Fc]
    exact le_trans (mix_le d0 d1 fm fm') (le_of_eq (by linarith))
  · refine worstG_le ne (fun y => ?_)
    rw [Fc y]
    refine le_trans (mix_le d0 d1 (le_trans (classG_le ne w q f y) fw)
      (le_trans (classG_le ne w q' f' y) fw')) (le_of_eq ?_)
    linarith

/-- On every finite instance the exogenous lottery problem is convex jointly in the
    tolerance and the combined budget. -/
theorem lottery_convex {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hp : ∀ y, 0 < w y) {tol tol' c c' t t' d : ℝ}
    (h : t ∈ LotG ne w k (IndAllG w k) tol c)
    (h' : t' ∈ LotG ne w k (IndAllG w k) tol' c') (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    ∃ s, s ∈ LotG ne w k (IndAllG w k) ((1 - d) * tol + d * tol')
      ((1 - d) * c + d * c') ∧ s ≤ (1 - d) * t + d * t' := by
  obtain ⟨q, p, l, i, near, pv, hm, hs, hw⟩ := of_mem h
  obtain ⟨q', p', l', i', near', pv', hm', hs', hw'⟩ := of_mem h'
  obtain ⟨P, Pv, _, Pc, Pd⟩ := blend_lottery w k hp l l' i i' pv pv' d0 d1
  have z : spendG (mixG d q q') P = (1 - d) * spendG q p + d * spendG q' p' := by
    rw [spendG_draws (mixG d q q') P, spendG_draws q p, spendG_draws q' p']
    have z1 := sum_of_lin (1 - d) d Pd
    exact z1
  refine ⟨worstG ne w (mixG d q q') P, mem_of ?_, ?_⟩
  · refine ⟨mixG d q q', P, mixG_law l l' d0 d1, mixG_indAll d i i',
      near_mix ne w k hp l l' i i' d0 d1 near near', Pv, ?_, ?_, rfl⟩
    · rw [mean_blend w Pc]
      exact le_trans (mix_le d0 d1 hm hm') (le_of_eq (by linarith))
    · rw [z]
      exact mix_le d0 d1 hs hs'
  · refine worstG_le ne (fun y => ?_)
    rw [Pc y]
    exact mix_le d0 d1 (le_trans (classG_le ne w q p y) (le_of_eq hw))
      (le_trans (classG_le ne w q' p' y) (le_of_eq hw'))

/-- The exogenous lottery optimum is a convex function of tolerance and budget. -/
theorem lottery_value_convex {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hp : ∀ y, 0 < w y) {tol tol' c c' s s' r d : ℝ}
    (hs : IsLeast (LotG ne w k (IndAllG w k) tol c) s)
    (hs' : IsLeast (LotG ne w k (IndAllG w k) tol' c') s') (d0 : 0 ≤ d) (d1 : d ≤ 1)
    (hr : IsLeast (LotG ne w k (IndAllG w k) ((1 - d) * tol + d * tol')
      ((1 - d) * c + d * c')) r) : r ≤ (1 - d) * s + d * s' := by
  obtain ⟨t, ht, hl⟩ := lottery_convex ne w k hp hs.1 hs'.1 d0 d1
  exact le_trans (least_le hr ht) hl

/-- Interpolation also preserves separate exact budgets and any support requirement. -/
theorem lottery_convex_draws {S N : Type} [Fintype S] [DecidableEq S] [Fintype N]
    (ne : (Finset.univ : Finset S).Nonempty) (w : S → ℝ) (k : S → N → ℝ)
    (hp : ∀ y, 0 < w y) {Good : (S → Bool) → Prop} {tol tol' c t t' d : ℝ}
    (h : t ∈ LotDrawG ne w k (IndAllG w k) Good tol c)
    (h' : t' ∈ LotDrawG ne w k (IndAllG w k) Good tol' c) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    ∃ s, s ∈ LotDrawG ne w k (IndAllG w k) Good ((1 - d) * tol + d * tol') c ∧
      s ≤ (1 - d) * t + d * t' := by
  obtain ⟨q, p, l, i, near, pv, hm, hs, hg, hw⟩ := of_mem h
  obtain ⟨q', p', l', i', near', pv', hm', hs', hg', hw'⟩ := of_mem h'
  obtain ⟨P, Pv, _, Pc, Pd⟩ := blend_lottery w k hp l l' i i' pv pv' d0 d1
  refine ⟨worstG ne w (mixG d q q') P, mem_of ?_, ?_⟩
  · refine ⟨mixG d q q', P, mixG_law l l' d0 d1, mixG_indAll d i i',
      near_mix ne w k hp l l' i i' d0 d1 near near', Pv, ?_, ?_, ?_, rfl⟩
    · rw [mean_blend w Pc]
      exact le_trans (mix_le d0 d1 hm hm') (le_of_eq (by linarith))
    · intro b
      rw [Pd b, hs b, hs' b, wtG_mix]
      linarith
    · intro b hb
      rw [wtG_mix, hg b hb, hg' b hb]
      linarith
  · refine worstG_le ne (fun y => ?_)
    rw [Pc y]
    exact mix_le d0 d1 (le_trans (classG_le ne w q p y) (le_of_eq hw))
      (le_trans (classG_le ne w q' p' y) (le_of_eq hw'))

/-- Two feasible ten-class lotteries with separate exact budgets c and both bits in every
    draw interpolate to a feasible lottery of the same kind at the interpolated
    tolerance. -/
theorem ten_draw_convex {tol tol' c t t' d : ℝ} (h : t ∈ DrawVals2 tol c)
    (h' : t' ∈ DrawVals2 tol' c) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    ∃ s, s ∈ DrawVals2 ((1 - d) * tol + d * tol') c ∧ s ≤ (1 - d) * t + d * t' := by
  obtain ⟨s, hs, hl⟩ := lottery_convex_draws univ2_ne prior2 K2 prior2_pos
    ((ten_draw_iff tol c t).mp h) ((ten_draw_iff tol' c t').mp h') d0 d1
  exact ⟨s, (ten_draw_iff ((1 - d) * tol + d * tol') c s).mpr hs, hl⟩

end PairReview
