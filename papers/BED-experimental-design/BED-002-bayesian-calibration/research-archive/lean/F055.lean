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

/- Finite model of prediction-dependent binary purchases with unique labels.
   The class law P i m h is an arbitrary joint law of prediction m and reply h.
   Purchase-mass caps use CalibrationDecision.question_mass from the checked foundation. -/
namespace AdaptiveCommit

/-- At prediction m, a private coin s carries a question, a compulsory decoder,
    a refitted paid decoder, a free action and a purchase flag. -/
structure Policy (I M S : Type) where
  weight : M → S → ℝ
  ask : M → S → I → Bool
  compulsory : M → S → Bool → I
  decode : M → S → Bool → I
  free : M → S → I
  buy : M → S → Bool

structure Policy.Valid {I M S : Type} [Fintype S] (p : Policy I M S) : Prop where
  nonneg : ∀ m s, 0 ≤ p.weight m s
  total : ∀ m, ∑ s, p.weight m s = 1

structure Law {I M : Type} [Fintype I] [Fintype M] (P : I → M → I → ℝ) : Prop where
  nonneg : ∀ i m h, 0 ≤ P i m h
  total : ∀ i, ∑ m, ∑ h, P i m h = 1

noncomputable def hit {I : Type} [DecidableEq I] (a i : I) : ℝ := if a = i then 1 else 0

noncomputable def miss {I : Type} [DecidableEq I] (h i : I) : ℝ := if h = i then 0 else 1

noncomputable def flag (b : Bool) : ℝ := if b then 1 else 0

def Policy.act {I M S : Type} (p : Policy I M S) (m : M) (s : S) (h : I) : I :=
  if p.buy m s then p.decode m s (p.ask m s h) else p.free m s

/-- Class-i expectation of a function of prediction, private coin and reply.
    The coin is independent of the reply and state given the prediction. -/
noncomputable def value {I M S : Type} [Fintype I] [Fintype M] [Fintype S]
    (P : I → M → I → ℝ) (w : M → S → ℝ) (i : I) (f : M → S → I → ℝ) : ℝ :=
  ∑ m, ∑ h, P i m h * ∑ s, w m s * f m s h

noncomputable def compulsorySuccess {I M S : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype S] (P : I → M → I → ℝ) (p : Policy I M S) (i : I) : ℝ :=
  value P p.weight i (fun m s h => hit (p.compulsory m s (p.ask m s h)) i)

noncomputable def success {I M S : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype S] (P : I → M → I → ℝ) (p : Policy I M S) (i : I) : ℝ :=
  value P p.weight i (fun m s h => hit (p.act m s h) i)

noncomputable def cost {I M S : Type} [Fintype I] [Fintype M]
    [Fintype S] (P : I → M → I → ℝ) (p : Policy I M S) (i : I) : ℝ :=
  value P p.weight i (fun m s _ => flag (p.buy m s))

noncomputable def replyError {I M : Type} [Fintype I] [DecidableEq I] [Fintype M]
    (P : I → M → I → ℝ) (i : I) : ℝ :=
  ∑ m, ∑ h, P i m h * miss h i

/-- Mass on which the joint policy purchases and the reply is wrong. -/
noncomputable def lossAt {I M S : Type} [DecidableEq I] (A : Policy I M S)
    (i : I) (m : M) (s : S) (h : I) : ℝ :=
  flag (A.buy m s) * miss h i

noncomputable def loss {I M S : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype S] (P : I → M → I → ℝ) (A : Policy I M S) (i : I) : ℝ :=
  value P A.weight i (lossAt A i)

/- Elementary indicator facts. -/

theorem hit_nonneg {I : Type} [DecidableEq I] (a i : I) : 0 ≤ hit a i := by
  unfold hit
  split <;> norm_num

theorem hit_le_one {I : Type} [DecidableEq I] (a i : I) : hit a i ≤ 1 := by
  unfold hit
  split <;> norm_num

theorem hit_ne {I : Type} [DecidableEq I] {a i : I} (hne : ¬ a = i) : hit a i = 0 := by
  unfold hit
  exact if_neg hne

theorem miss_nonneg {I : Type} [DecidableEq I] (h i : I) : 0 ≤ miss h i := by
  unfold miss
  split <;> norm_num

theorem miss_le_one {I : Type} [DecidableEq I] (h i : I) : miss h i ≤ 1 := by
  unfold miss
  split <;> norm_num

theorem miss_self {I : Type} [DecidableEq I] (i : I) : miss i i = 0 := by
  unfold miss
  exact if_pos rfl

theorem miss_ne {I : Type} [DecidableEq I] {h i : I} (hne : ¬ h = i) : miss h i = 1 := by
  unfold miss
  exact if_neg hne

theorem flag_true : flag true = 1 := by simp [flag]

theorem flag_false : flag false = 0 := by simp [flag]

theorem flag_nonneg (b : Bool) : 0 ≤ flag b := by
  cases b <;> simp [flag]

theorem flag_le_one (b : Bool) : flag b ≤ 1 := by
  cases b <;> simp [flag]

/- Linearity and monotonicity of the class expectation. -/

theorem value_zero {I M S : Type} [Fintype I] [Fintype M] [Fintype S]
    (P : I → M → I → ℝ) (w : M → S → ℝ) (i : I) :
    value P w i (fun _ _ _ => (0 : ℝ)) = 0 := by
  simp [value]

theorem value_neg {I M S : Type} [Fintype I] [Fintype M] [Fintype S]
    (P : I → M → I → ℝ) (w : M → S → ℝ) (i : I) (f : M → S → I → ℝ) :
    value P w i (fun m s h => - f m s h) = - value P w i f := by
  simp only [value, mul_neg, Finset.sum_neg_distrib]

theorem value_sub {I M S : Type} [Fintype I] [Fintype M] [Fintype S]
    (P : I → M → I → ℝ) (w : M → S → ℝ) (i : I) (f g : M → S → I → ℝ) :
    value P w i (fun m s h => f m s h - g m s h) = value P w i f - value P w i g := by
  simp only [value, mul_sub, Finset.sum_sub_distrib]

theorem value_mono {I M S : Type} [Fintype I] [Fintype M] [Fintype S]
    (P : I → M → I → ℝ) (hP : ∀ i m h, 0 ≤ P i m h) (w : M → S → ℝ)
    (hw : ∀ m s, 0 ≤ w m s) (i : I) (f g : M → S → I → ℝ)
    (hfg : ∀ m s h, f m s h ≤ g m s h) : value P w i f ≤ value P w i g := by
  unfold value
  refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun h _ => ?_))
  refine mul_le_mul_of_nonneg_left ?_ (hP i m h)
  exact Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hfg m s h) (hw m s))

theorem value_const {I M S : Type} [Fintype I] [Fintype M] [Fintype S]
    (P : I → M → I → ℝ) (w : M → S → ℝ) (hw : ∀ m, ∑ s, w m s = 1) (i : I)
    (c : M → I → ℝ) :
    value P w i (fun m _ h => c m h) = ∑ m, ∑ h, P i m h * c m h := by
  unfold value
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun h _ => ?_))
  have k : ∑ s, w m s * c m h = c m h := by
    rw [← Finset.sum_mul, hw m, one_mul]
  exact congrArg (fun x => P i m h * x) k

theorem value_one {I M S : Type} [Fintype I] [Fintype M] [Fintype S]
    (P : I → M → I → ℝ) (hP : Law P) (w : M → S → ℝ) (hw : ∀ m, ∑ s, w m s = 1) (i : I) :
    value P w i (fun _ _ _ => (1 : ℝ)) = 1 := by
  have k := value_const P w hw i (fun _ _ => (1 : ℝ))
  have l : ∑ m, ∑ h, P i m h * (1 : ℝ) = 1 := by
    simpa only [mul_one] using hP.total i
  exact k.trans l

/- Independent coupling of two private lotteries, followed by a mixing coin. -/

theorem pair_sum {S T : Type} [Fintype S] [Fintype T] (w : S → ℝ) (v : T → ℝ)
    (hw : ∑ s, w s = 1) (hv : ∑ t, v t = 1) (X : S → ℝ) (Y : T → ℝ) :
    ∑ s, ∑ t, w s * v t * (X s + Y t) = (∑ s, w s * X s) + ∑ t, v t * Y t := by
  have inner : ∀ s, ∑ t, w s * v t * (X s + Y t) =
      w s * X s + w s * (∑ t, v t * Y t) := by
    intro s
    have point : ∀ t, w s * v t * (X s + Y t) =
        w s * X s * v t + w s * (v t * Y t) := by
      intro t
      linarith
    rw [Finset.sum_congr rfl (fun t _ => point t), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hv, mul_one]
  rw [Finset.sum_congr rfl (fun s _ => inner s), Finset.sum_add_distrib,
    ← Finset.sum_mul, hw, one_mul]

theorem pair_total {S T : Type} [Fintype S] [Fintype T] (w : S → ℝ) (v : T → ℝ)
    (hw : ∑ s, w s = 1) (hv : ∑ t, v t = 1) : ∑ s, ∑ t, w s * v t = 1 := by
  have inner : ∀ s, ∑ t, w s * v t = w s := by
    intro s
    rw [← Finset.mul_sum, hv, mul_one]
  rw [Finset.sum_congr rfl (fun s _ => inner s), hw]

noncomputable def coin (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

theorem coin_true (r : ℝ) : coin r true = r := by simp [coin]

theorem coin_false (r : ℝ) : coin r false = 1 - r := by simp [coin]

theorem coin_nonneg (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (b : Bool) : 0 ≤ coin r b := by
  cases b
  · rw [coin_false]
    exact sub_nonneg.mpr h1
  · rw [coin_true]
    exact h0

theorem mix_sum {S T : Type} [Fintype S] [Fintype T] (w : S → ℝ) (v : T → ℝ) (r : ℝ)
    (F : (S × T) × Bool → ℝ) :
    ∑ z : (S × T) × Bool, w z.1.1 * v z.1.2 * coin r z.2 * F z =
      r * (∑ s, ∑ t, w s * v t * F ((s, t), true)) +
      (1 - r) * (∑ s, ∑ t, w s * v t * F ((s, t), false)) := by
  have step : ∀ s t, ∑ b : Bool, w s * v t * coin r b * F ((s, t), b) =
      r * (w s * v t * F ((s, t), true)) + (1 - r) * (w s * v t * F ((s, t), false)) := by
    intro s t
    rw [Fintype.sum_bool, coin_true, coin_false]
    linarith
  have flat : ∑ z : (S × T) × Bool, w z.1.1 * v z.1.2 * coin r z.2 * F z =
      ∑ s : S, ∑ t : T, ∑ b : Bool, w s * v t * coin r b * F ((s, t), b) := by
    simp only [Fintype.sum_prod_type]
  have merged : ∑ s : S, ∑ t : T, ∑ b : Bool, w s * v t * coin r b * F ((s, t), b) =
      ∑ s : S, ∑ t : T, (r * (w s * v t * F ((s, t), true)) +
        (1 - r) * (w s * v t * F ((s, t), false))) :=
    Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => step s t))
  rw [flat, merged]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

noncomputable def mixWeight {M S T : Type} (r : ℝ) (w : M → S → ℝ) (v : M → T → ℝ)
    (m : M) (z : (S × T) × Bool) : ℝ :=
  w m z.1.1 * v m z.1.2 * coin r z.2

theorem double_sum_linear {I M : Type} [Fintype I] [Fintype M] (r q : ℝ)
    (a b c d : M → I → ℝ) :
    r * ((∑ m, ∑ h, a m h) + ∑ m, ∑ h, b m h) +
        q * ((∑ m, ∑ h, c m h) + ∑ m, ∑ h, d m h) =
      ∑ m, ∑ h, (r * (a m h + b m h) + q * (c m h + d m h)) := by
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]

/-- Pointwise lower bounds on the two branches integrate to the mixed policy. -/
theorem value_mix_lower {I M S T : Type} [Fintype I] [Fintype M] [Fintype S] [Fintype T]
    (P : I → M → I → ℝ) (hP : ∀ i m h, 0 ≤ P i m h) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (w : M → S → ℝ) (v : M → T → ℝ)
    (hw0 : ∀ m s, 0 ≤ w m s) (hv0 : ∀ m t, 0 ≤ v m t)
    (hw : ∀ m, ∑ s, w m s = 1) (hv : ∀ m, ∑ t, v m t = 1) (i : I)
    (F : M → (S × T) × Bool → I → ℝ) (X1 X0 : M → S → I → ℝ) (Y1 Y0 : M → T → I → ℝ)
    (bt : ∀ m s t h, X1 m s h + Y1 m t h ≤ F m ((s, t), true) h)
    (bf : ∀ m s t h, X0 m s h + Y0 m t h ≤ F m ((s, t), false) h) :
    r * (value P w i X1 + value P v i Y1) + (1 - r) * (value P w i X0 + value P v i Y0) ≤
      value P (mixWeight r w v) i F := by
  have lift : ∀ (m : M) (X : S → ℝ) (Y : T → ℝ) (G : S → T → ℝ),
      (∀ s t, X s + Y t ≤ G s t) →
      (∑ s, w m s * X s) + (∑ t, v m t * Y t) ≤ ∑ s, ∑ t, w m s * v m t * G s t := by
    intro m X Y G hG
    refine le_trans (le_of_eq (pair_sum (w m) (v m) (hw m) (hv m) X Y).symm) ?_
    exact Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ =>
      mul_le_mul_of_nonneg_left (hG s t) (mul_nonneg (hw0 m s) (hv0 m t))))
  have inner : ∀ m h,
      r * ((∑ s, w m s * X1 m s h) + ∑ t, v m t * Y1 m t h) +
        (1 - r) * ((∑ s, w m s * X0 m s h) + ∑ t, v m t * Y0 m t h) ≤
      ∑ z, mixWeight r w v m z * F m z h := by
    intro m h
    have a1 := lift m (fun s => X1 m s h) (fun t => Y1 m t h)
      (fun s t => F m ((s, t), true) h) (fun s t => bt m s t h)
    have a0 := lift m (fun s => X0 m s h) (fun t => Y0 m t h)
      (fun s t => F m ((s, t), false) h) (fun s t => bf m s t h)
    have k := add_le_add (mul_le_mul_of_nonneg_left a1 h0)
      (mul_le_mul_of_nonneg_left a0 (sub_nonneg.mpr h1))
    exact le_trans k (le_of_eq (mix_sum (w m) (v m) r (fun z => F m z h)).symm)
  have e : r * (value P w i X1 + value P v i Y1) +
        (1 - r) * (value P w i X0 + value P v i Y0) =
      ∑ m, ∑ h, (r * (P i m h * (∑ s, w m s * X1 m s h) +
          P i m h * (∑ t, v m t * Y1 m t h)) +
        (1 - r) * (P i m h * (∑ s, w m s * X0 m s h) +
          P i m h * (∑ t, v m t * Y0 m t h))) :=
    double_sum_linear r (1 - r) (fun m h => P i m h * (∑ s, w m s * X1 m s h))
      (fun m h => P i m h * (∑ t, v m t * Y1 m t h))
      (fun m h => P i m h * (∑ s, w m s * X0 m s h))
      (fun m h => P i m h * (∑ t, v m t * Y0 m t h))
  rw [e]
  unfold value
  refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun h _ => ?_))
  have k := mul_le_mul_of_nonneg_left (inner m h) (hP i m h)
  refine le_trans (le_of_eq ?_) k
  linarith

/- One bit separates the ranges of two binary decoders simultaneously. -/

theorem transfer {I : Type} (p : I → Prop) [DecidablePred p] (u v : I)
    (hu : p u) (h : decide (p u) = decide (p v)) : p v :=
  of_decide_eq_true (h.symm.trans (decide_eq_true hu))

theorem two_coloring {I : Type} [DecidableEq I] (a0 a1 b0 b1 : I) :
    ∃ c : I → Bool, (c a0 = c a1 → a0 = a1) ∧ (c b0 = c b1 → b0 = b1) := by
  by_cases hb : b0 = b1
  · exact ⟨fun x => decide (x = a0),
      fun h => (transfer (fun x => x = a0) a0 a1 rfl h).symm, fun _ => hb⟩
  by_cases h0 : a0 = b0
  · refine ⟨fun x => decide (x = a0),
      fun h => (transfer (fun x => x = a0) a0 a1 rfl h).symm, fun h => ?_⟩
    have k : b1 = a0 := transfer (fun x => x = a0) b0 b1 h0.symm h
    exact (k.trans h0).symm
  by_cases h1 : a0 = b1
  · refine ⟨fun x => decide (x = a0),
      fun h => (transfer (fun x => x = a0) a0 a1 rfl h).symm, fun h => ?_⟩
    have k : b0 = a0 := transfer (fun x => x = a0) b1 b0 h1.symm h.symm
    exact k.trans h1
  by_cases h2 : a1 = b0
  · refine ⟨fun x => decide (x = a0 ∨ x = b1), fun h => ?_, fun h => ?_⟩
    · have k : a1 = a0 ∨ a1 = b1 :=
        transfer (fun x => x = a0 ∨ x = b1) a0 a1 (Or.inl rfl) h
      rcases k with k | k
      · exact k.symm
      · exact absurd (h2.symm.trans k) hb
    · have k : b0 = a0 ∨ b0 = b1 :=
        transfer (fun x => x = a0 ∨ x = b1) b1 b0 (Or.inr rfl) h.symm
      rcases k with k | k
      · exact absurd k.symm h0
      · exact k
  · refine ⟨fun x => decide (x = a0 ∨ x = b0), fun h => ?_, fun h => ?_⟩
    · have k : a1 = a0 ∨ a1 = b0 :=
        transfer (fun x => x = a0 ∨ x = b0) a0 a1 (Or.inl rfl) h
      rcases k with k | k
      · exact k.symm
      · exact absurd k h2
    · have k : b1 = a0 ∨ b1 = b0 :=
        transfer (fun x => x = a0 ∨ x = b0) b0 b1 (Or.inr rfl) h
      rcases k with k | k
      · exact absurd k.symm h1
      · exact k.symm

noncomputable def color {I : Type} [DecidableEq I] (f g : Bool → I) : I → Bool :=
  Classical.choose (two_coloring (f false) (f true) (g false) (g true))

theorem color_left {I : Type} [DecidableEq I] (f g : Bool → I) :
    color f g (f false) = color f g (f true) → f false = f true :=
  (Classical.choose_spec (two_coloring (f false) (f true) (g false) (g true))).1

theorem color_right {I : Type} [DecidableEq I] (f g : Bool → I) :
    color f g (g false) = color f g (g true) → g false = g true :=
  (Classical.choose_spec (two_coloring (f false) (f true) (g false) (g true))).2

/-- Return the endpoint of the old decoder range that has the reported color. -/
def endpoint {I : Type} (c : I → Bool) (f : Bool → I) (b : Bool) : I :=
  if c (f false) = b then f false else f true

theorem endpoint_correct {I : Type} (c : I → Bool) (f : Bool → I)
    (sep : c (f false) = c (f true) → f false = f true) (b : Bool) :
    endpoint c f (c (f b)) = f b := by
  unfold endpoint
  cases b
  · exact if_pos rfl
  · by_cases h : c (f false) = c (f true)
    · exact (if_pos h).trans (sep h)
    · exact if_neg h

theorem endpoint_hit {I : Type} [DecidableEq I] (c : I → Bool) (f : Bool → I)
    (sep : c (f false) = c (f true) → f false = f true) (b : Bool) (h : I) :
    hit (f b) h ≤ hit (endpoint c f (c h)) h := by
  by_cases e : f b = h
  · have k : endpoint c f (c h) = h := by
      have k0 := endpoint_correct c f sep b
      rw [e] at k0
      exact k0
    exact le_of_eq (by rw [e, k])
  · have z : hit (f b) h = 0 := hit_ne e
    have k0 := hit_nonneg (endpoint c f (c h)) h
    linarith

/-- A previously correct decision stays correct when the reply is correct. -/
theorem repair {I : Type} [DecidableEq I] (c : I → Bool) (f : Bool → I)
    (sep : c (f false) = c (f true) → f false = f true) (b : Bool) (h i : I) :
    hit (f b) i - miss h i ≤ hit (endpoint c f (c h)) i := by
  by_cases hi : h = i
  · have k := endpoint_hit c f sep b h
    rw [hi] at k ⊢
    rw [miss_self]
    linarith
  · have z : miss h i = 1 := miss_ne hi
    have k1 := hit_le_one (f b) i
    have k0 := hit_nonneg (endpoint c f (c h)) i
    linarith

/-- Couple a joint policy A with a compulsory policy B. The final Boolean chooses B
    with probability r. Otherwise a joint purchase asks a common separating color. -/
noncomputable def reuse {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) : Policy I M ((S × T) × Bool) :=
  Policy.mk (mixWeight r A.weight B.weight)
    (fun m z => cond ((!z.2) && A.buy m z.1.1)
      (color (A.decode m z.1.1) (B.compulsory m z.1.2)) (B.ask m z.1.2))
    (fun m z => cond ((!z.2) && A.buy m z.1.1)
      (endpoint (color (A.decode m z.1.1) (B.compulsory m z.1.2)) (B.compulsory m z.1.2))
      (B.compulsory m z.1.2))
    (fun m z => cond ((!z.2) && A.buy m z.1.1)
      (endpoint (color (A.decode m z.1.1) (B.compulsory m z.1.2)) (A.decode m z.1.1))
      (B.compulsory m z.1.2))
    (fun m z => A.free m z.1.1)
    (fun m z => z.2 || A.buy m z.1.1)

theorem reuse_act_true {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) (h : I) :
    (reuse r A B).act m ((s, t), true) h = B.compulsory m t (B.ask m t h) := by
  simp [reuse, Policy.act]

theorem reuse_compulsory_true {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) (h : I) :
    (reuse r A B).compulsory m ((s, t), true) ((reuse r A B).ask m ((s, t), true) h) =
      B.compulsory m t (B.ask m t h) := by
  simp [reuse]

theorem reuse_act_skip {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) (h : I)
    (hb : A.buy m s = false) :
    (reuse r A B).act m ((s, t), false) h = A.free m s := by
  simp [reuse, Policy.act, hb]

theorem reuse_act_paid {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) (h : I)
    (hb : A.buy m s = true) :
    (reuse r A B).act m ((s, t), false) h =
      endpoint (color (A.decode m s) (B.compulsory m t)) (A.decode m s)
        (color (A.decode m s) (B.compulsory m t) h) := by
  simp [reuse, Policy.act, hb]

theorem reuse_compulsory_skip {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) (h : I)
    (hb : A.buy m s = false) :
    (reuse r A B).compulsory m ((s, t), false) ((reuse r A B).ask m ((s, t), false) h) =
      B.compulsory m t (B.ask m t h) := by
  simp [reuse, hb]

theorem reuse_compulsory_paid {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) (h : I)
    (hb : A.buy m s = true) :
    (reuse r A B).compulsory m ((s, t), false) ((reuse r A B).ask m ((s, t), false) h) =
      endpoint (color (A.decode m s) (B.compulsory m t)) (B.compulsory m t)
        (color (A.decode m s) (B.compulsory m t) h) := by
  simp [reuse, hb]

/- Pointwise comparisons on each coupled atom. -/

theorem success_point_true {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) (h i : I) :
    0 + hit (B.compulsory m t (B.ask m t h)) i ≤
      hit ((reuse r A B).act m ((s, t), true) h) i :=
  le_of_eq (by rw [reuse_act_true r A B m s t h, zero_add])

theorem success_point_false {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) (h i : I) :
    (hit (A.act m s h) i - lossAt A i m s h) + 0 ≤
      hit ((reuse r A B).act m ((s, t), false) h) i := by
  cases hb : A.buy m s
  · have k : A.act m s h = A.free m s := by simp [Policy.act, hb]
    have z : lossAt A i m s h = 0 := by
      unfold lossAt
      rw [hb, flag_false, zero_mul]
    rw [reuse_act_skip r A B m s t h hb, k, z]
    linarith
  · have k : A.act m s h = A.decode m s (A.ask m s h) := by simp [Policy.act, hb]
    have z : lossAt A i m s h = miss h i := by
      unfold lossAt
      rw [hb, flag_true, one_mul]
    rw [reuse_act_paid r A B m s t h hb, k, z]
    have l := repair (color (A.decode m s) (B.compulsory m t)) (A.decode m s)
      (color_left (A.decode m s) (B.compulsory m t)) (A.ask m s h) h i
    linarith

theorem compulsory_point_true {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) (h i : I) :
    0 + hit (B.compulsory m t (B.ask m t h)) i ≤
      hit ((reuse r A B).compulsory m ((s, t), true)
        ((reuse r A B).ask m ((s, t), true) h)) i :=
  le_of_eq (by rw [reuse_compulsory_true r A B m s t h, zero_add])

theorem compulsory_point_false {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) (h i : I) :
    -lossAt A i m s h + hit (B.compulsory m t (B.ask m t h)) i ≤
      hit ((reuse r A B).compulsory m ((s, t), false)
        ((reuse r A B).ask m ((s, t), false) h)) i := by
  cases hb : A.buy m s
  · have z : lossAt A i m s h = 0 := by
      unfold lossAt
      rw [hb, flag_false, zero_mul]
    rw [reuse_compulsory_skip r A B m s t h hb, z]
    linarith
  · have z : lossAt A i m s h = miss h i := by
      unfold lossAt
      rw [hb, flag_true, one_mul]
    rw [reuse_compulsory_paid r A B m s t h hb, z]
    have l := repair (color (A.decode m s) (B.compulsory m t)) (B.compulsory m t)
      (color_right (A.decode m s) (B.compulsory m t)) (B.ask m t h) h i
    linarith

theorem cost_point_true {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) :
    -(1 : ℝ) + 0 ≤ - flag ((reuse r A B).buy m ((s, t), true)) := by
  have b : (reuse r A B).buy m ((s, t), true) = true := by
    simp [reuse]
  have k : flag ((reuse r A B).buy m ((s, t), true)) = 1 := (congrArg flag b).trans flag_true
  linarith

theorem cost_point_false {I M S T : Type} [DecidableEq I] (r : ℝ)
    (A : Policy I M S) (B : Policy I M T) (m : M) (s : S) (t : T) :
    - flag (A.buy m s) + 0 ≤ - flag ((reuse r A B).buy m ((s, t), false)) := by
  have b : (reuse r A B).buy m ((s, t), false) = A.buy m s := by
    simp [reuse]
  have k : flag ((reuse r A B).buy m ((s, t), false)) = flag (A.buy m s) := congrArg flag b
  linarith

theorem reuse_valid {I M S T : Type} [DecidableEq I] [Fintype S] [Fintype T]
    (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (A : Policy I M S) (B : Policy I M T)
    (hA : A.Valid) (hB : B.Valid) : (reuse r A B).Valid := by
  constructor
  · intro m z
    have k : 0 ≤ A.weight m z.1.1 * B.weight m z.1.2 * coin r z.2 :=
      mul_nonneg (mul_nonneg (hA.nonneg m z.1.1) (hB.nonneg m z.1.2))
        (coin_nonneg r h0 h1 z.2)
    exact k
  · intro m
    have k : ∑ z : (S × T) × Bool,
          A.weight m z.1.1 * B.weight m z.1.2 * coin r z.2 * (1 : ℝ) =
        r * (∑ s, ∑ t, A.weight m s * B.weight m t * (1 : ℝ)) +
        (1 - r) * (∑ s, ∑ t, A.weight m s * B.weight m t * (1 : ℝ)) :=
      mix_sum (A.weight m) (B.weight m) r (fun _ => (1 : ℝ))
    have tot : ∑ s, ∑ t, A.weight m s * B.weight m t * (1 : ℝ) = 1 := by
      simp only [mul_one]
      exact pair_total (A.weight m) (B.weight m) (hA.total m) (hB.total m)
    have flat : ∑ z, (reuse r A B).weight m z =
        ∑ z : (S × T) × Bool,
          A.weight m z.1.1 * B.weight m z.1.2 * coin r z.2 * (1 : ℝ) :=
      Finset.sum_congr rfl (fun z _ =>
        (mul_one (A.weight m z.1.1 * B.weight m z.1.2 * coin r z.2)).symm)
    rw [flat, k, tot]
    linarith

/- Integrated bounds for the coupled policy. -/

theorem reuse_success_lower {I M S T : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype S] [Fintype T] (P : I → M → I → ℝ) (hP : Law P) (r : ℝ) (h0 : 0 ≤ r)
    (h1 : r ≤ 1) (A : Policy I M S) (B : Policy I M T) (hA : A.Valid) (hB : B.Valid) (i : I) :
    r * compulsorySuccess P B i + (1 - r) * (success P A i - loss P A i) ≤
      success P (reuse r A B) i := by
  have k : r * (value P A.weight i (fun _ _ _ => (0 : ℝ)) + compulsorySuccess P B i) +
      (1 - r) * (value P A.weight i (fun m s h => hit (A.act m s h) i - lossAt A i m s h) +
        value P B.weight i (fun _ _ _ => (0 : ℝ))) ≤ success P (reuse r A B) i :=
    value_mix_lower P hP.nonneg r h0 h1 A.weight B.weight hA.nonneg hB.nonneg
      hA.total hB.total i
      (fun m z h => hit ((reuse r A B).act m z h) i)
      (fun _ _ _ => (0 : ℝ)) (fun m s h => hit (A.act m s h) i - lossAt A i m s h)
      (fun m t h => hit (B.compulsory m t (B.ask m t h)) i) (fun _ _ _ => (0 : ℝ))
      (fun m s t h => success_point_true r A B m s t h i)
      (fun m s t h => success_point_false r A B m s t h i)
  have d : value P A.weight i (fun m s h => hit (A.act m s h) i - lossAt A i m s h) =
      success P A i - loss P A i :=
    value_sub P A.weight i (fun m s h => hit (A.act m s h) i) (lossAt A i)
  rw [value_zero P A.weight i, value_zero P B.weight i, d] at k
  linarith

theorem reuse_compulsory_lower {I M S T : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype S] [Fintype T] (P : I → M → I → ℝ) (hP : Law P) (r : ℝ) (h0 : 0 ≤ r)
    (h1 : r ≤ 1) (A : Policy I M S) (B : Policy I M T) (hA : A.Valid) (hB : B.Valid) (i : I) :
    compulsorySuccess P B i - (1 - r) * loss P A i ≤
      compulsorySuccess P (reuse r A B) i := by
  have k : r * (value P A.weight i (fun _ _ _ => (0 : ℝ)) + compulsorySuccess P B i) +
      (1 - r) * (value P A.weight i (fun m s h => - lossAt A i m s h) +
        compulsorySuccess P B i) ≤ compulsorySuccess P (reuse r A B) i :=
    value_mix_lower P hP.nonneg r h0 h1 A.weight B.weight hA.nonneg hB.nonneg
      hA.total hB.total i
      (fun m z h => hit ((reuse r A B).compulsory m z ((reuse r A B).ask m z h)) i)
      (fun _ _ _ => (0 : ℝ)) (fun m s h => - lossAt A i m s h)
      (fun m t h => hit (B.compulsory m t (B.ask m t h)) i)
      (fun m t h => hit (B.compulsory m t (B.ask m t h)) i)
      (fun m s t h => compulsory_point_true r A B m s t h i)
      (fun m s t h => compulsory_point_false r A B m s t h i)
  have d : value P A.weight i (fun m s h => - lossAt A i m s h) = - loss P A i :=
    value_neg P A.weight i (lossAt A i)
  rw [value_zero P A.weight i, d] at k
  linarith

theorem reuse_cost_upper {I M S T : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype S] [Fintype T] (P : I → M → I → ℝ) (hP : Law P) (r : ℝ) (h0 : 0 ≤ r)
    (h1 : r ≤ 1) (A : Policy I M S) (B : Policy I M T) (hA : A.Valid) (hB : B.Valid) (i : I) :
    cost P (reuse r A B) i ≤ r + (1 - r) * cost P A i := by
  have k : r * (value P A.weight i (fun _ _ _ => -(1 : ℝ)) +
        value P B.weight i (fun _ _ _ => (0 : ℝ))) +
      (1 - r) * (value P A.weight i (fun m s _ => - flag (A.buy m s)) +
        value P B.weight i (fun _ _ _ => (0 : ℝ))) ≤
      value P (reuse r A B).weight i (fun m z _ => - flag ((reuse r A B).buy m z)) :=
    value_mix_lower P hP.nonneg r h0 h1 A.weight B.weight hA.nonneg hB.nonneg
      hA.total hB.total i
      (fun m z _ => - flag ((reuse r A B).buy m z))
      (fun _ _ _ => -(1 : ℝ)) (fun m s _ => - flag (A.buy m s))
      (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => (0 : ℝ))
      (fun m s t _ => cost_point_true r A B m s t)
      (fun m s t _ => cost_point_false r A B m s t)
  have n1 : value P A.weight i (fun _ _ _ => -(1 : ℝ)) = -(1 : ℝ) :=
    (value_neg P A.weight i (fun _ _ _ => (1 : ℝ))).trans
      (congrArg (fun x : ℝ => -x) (value_one P hP A.weight hA.total i))
  have n2 : value P A.weight i (fun m s _ => - flag (A.buy m s)) = - cost P A i :=
    value_neg P A.weight i (fun m s _ => flag (A.buy m s))
  have n3 : value P (reuse r A B).weight i (fun m z _ => - flag ((reuse r A B).buy m z)) =
      - cost P (reuse r A B) i :=
    value_neg P (reuse r A B).weight i (fun m z _ => flag ((reuse r A B).buy m z))
  rw [n1, n2, n3, value_zero P B.weight i] at k
  linarith

theorem loss_le_cost {I M S : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype S] (P : I → M → I → ℝ) (hP : Law P) (A : Policy I M S) (hA : A.Valid)
    (i : I) : loss P A i ≤ cost P A i := by
  have point : ∀ m s h, lossAt A i m s h ≤ flag (A.buy m s) := by
    intro m s h
    have k := mul_le_mul_of_nonneg_left (miss_le_one h i) (flag_nonneg (A.buy m s))
    unfold lossAt
    linarith
  exact value_mono P hP.nonneg A.weight hA.nonneg i (lossAt A i)
    (fun m s _ => flag (A.buy m s)) point

theorem loss_le_error {I M S : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype S] (P : I → M → I → ℝ) (hP : Law P) (A : Policy I M S) (hA : A.Valid)
    (i : I) : loss P A i ≤ replyError P i := by
  have point : ∀ m s h, lossAt A i m s h ≤ miss h i := by
    intro m s h
    have k := mul_le_mul_of_nonneg_right (flag_le_one (A.buy m s)) (miss_nonneg h i)
    unfold lossAt
    linarith
  have k : loss P A i ≤ value P A.weight i (fun _ _ h => miss h i) :=
    value_mono P hP.nonneg A.weight hA.nonneg i (lossAt A i) (fun _ _ h => miss h i) point
  have e : value P A.weight i (fun _ _ h => miss h i) = replyError P i :=
    value_const P A.weight hA.total i (fun _ h => miss h i)
  exact le_trans k (le_of_eq e)

/-- Reuse for any mixing probability r solving r * (y - t + u) = u. The compulsory
    slack is (1 - r) * u, which is stronger than u. -/
theorem reuse_core {I M S T : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype S] [Fintype T] (P : I → M → I → ℝ) (hP : Law P) (A : Policy I M S) (B : Policy I M T)
    (hA : A.Valid) (hB : B.Valid) (j t y u r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hr : r * (y - t + u) = u) (hl : ∀ i, loss P A i ≤ u)
    (price : ∀ i, cost P A i ≤ j) (target : ∀ i, t ≤ success P A i)
    (optimum : ∀ i, y ≤ compulsorySuccess P B i) :
    (∀ i, y - (1 - r) * u ≤ compulsorySuccess P (reuse r A B) i) ∧
      (∀ i, t ≤ success P (reuse r A B) i) ∧
      (∀ i, cost P (reuse r A B) i ≤ j + (1 - j) * r) := by
  have hq : 0 ≤ 1 - r := sub_nonneg.mpr h1
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have k := reuse_compulsory_lower P hP r h0 h1 A B hA hB i
    have a := mul_le_mul_of_nonneg_left (hl i) hq
    have b := optimum i
    linarith
  · intro i
    have k := reuse_success_lower P hP r h0 h1 A B hA hB i
    have b1 := mul_le_mul_of_nonneg_left (optimum i) h0
    have g : t - u ≤ success P A i - loss P A i := by
      have g1 := target i
      have g2 := hl i
      linarith
    have b2 := mul_le_mul_of_nonneg_left g hq
    linarith
  · intro i
    have k := reuse_cost_upper P hP r h0 h1 A B hA hB i
    have c := mul_le_mul_of_nonneg_left (price i) hq
    linarith

/-- Lean division gives 0 / 0 = 0, matching the convention for the added term. -/
theorem mixing_weight (u d : ℝ) (hu : 0 ≤ u) (hd : u ≤ d) :
    0 ≤ u / d ∧ u / d ≤ 1 ∧ u / d * d = u := by
  have hd0 : 0 ≤ d := le_trans hu hd
  by_cases h : d = 0
  · have hu0 : u = 0 := by linarith
    rw [h, hu0]
    norm_num
  · have hp : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h)
    refine ⟨div_nonneg hu hd0, ?_, div_mul_cancel₀ u h⟩
    rw [div_le_iff₀ hp, one_mul]
    exact hd

/-- Question reuse. A is any joint policy with worst-class cost at most j and success at
    least t. B is any compulsory policy with success at least y. The new policy retains a
    question lottery with compulsory success at least y - e, purchases only by thinning it,
    and meets the target at the claimed rate. -/
theorem question_reuse {I M S T : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype S] [Fintype T] (P : I → M → I → ℝ) (hP : Law P)
    (A : Policy I M S) (B : Policy I M T) (hA : A.Valid) (hB : B.Valid)
    (e j t y : ℝ) (he : 0 ≤ e) (hj : 0 ≤ j) (hty : t ≤ y)
    (error : ∀ i, replyError P i ≤ e) (price : ∀ i, cost P A i ≤ j)
    (target : ∀ i, t ≤ success P A i) (optimum : ∀ i, y ≤ compulsorySuccess P B i) :
    ∃ R : Policy I M ((S × T) × Bool), R.Valid ∧
      (∀ (m : M) (event : (I → Bool) → Bool),
        CalibrationDecision.mass (R.weight m) (fun z => R.buy m z && event (R.ask m z)) ≤
          CalibrationDecision.mass (R.weight m) (fun z => event (R.ask m z))) ∧
      (∀ i, y - e ≤ compulsorySuccess P R i) ∧
      (∀ i, t ≤ success P R i) ∧
      (∀ i, cost P R i ≤ j + (1 - j) * (min e j / (y - t + min e j))) := by
  have hu : 0 ≤ min e j := le_min he hj
  obtain ⟨l0, l1, lm⟩ := mixing_weight (min e j) (y - t + min e j) hu (by linarith)
  have hv := reuse_valid (min e j / (y - t + min e j)) l0 l1 A B hA hB
  have hl : ∀ i, loss P A i ≤ min e j := fun i =>
    le_min (le_trans (loss_le_error P hP A hA i) (error i))
      (le_trans (loss_le_cost P hP A hA i) (price i))
  have core := reuse_core P hP A B hA hB j t y (min e j) (min e j / (y - t + min e j))
    l0 l1 lm hl price target optimum
  have slack : ∀ r u : ℝ, 0 ≤ r → 0 ≤ u → u ≤ e → y - e ≤ y - (1 - r) * u := by
    intro r u hr0 hu0 hue
    have k := mul_nonneg hr0 hu0
    linarith
  refine ⟨reuse (min e j / (y - t + min e j)) A B, hv, ?_, ?_, core.2.1, core.2.2⟩
  · intro m event
    exact CalibrationDecision.question_mass
      ((reuse (min e j / (y - t + min e j)) A B).weight m) (hv.nonneg m)
      ((reuse (min e j / (y - t + min e j)) A B).buy m)
      ((reuse (min e j / (y - t + min e j)) A B).ask m) event
  · intro i
    exact le_trans (slack _ _ l0 hu (min_le_left e j)) (core.1 i)

/-- Rate c is attainable by some finite-coin joint policy. -/
def JointRate {I M : Type} [Fintype I] [DecidableEq I] [Fintype M]
    (P : I → M → I → ℝ) (t c : ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (A : Policy I M S), A.Valid ∧
    (∀ i, t ≤ success P A i) ∧ (∀ i, cost P A i ≤ c)

/-- Rate c is attainable while thinning a lottery whose compulsory success is at least k. -/
def RetainedRate {I M : Type} [Fintype I] [DecidableEq I] [Fintype M]
    (P : I → M → I → ℝ) (k t c : ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (R : Policy I M S), R.Valid ∧
    (∀ i, k ≤ compulsorySuccess P R i) ∧
    (∀ i, t ≤ success P R i) ∧ (∀ i, cost P R i ≤ c)

/-- With perfect replies, retaining a lottery at compulsory level y costs nothing. -/
theorem perfect_reply_rates {I M T : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype T] (P : I → M → I → ℝ) (hP : Law P) (B : Policy I M T) (hB : B.Valid)
    (t y c : ℝ) (hc : 0 ≤ c) (hty : t ≤ y) (error : ∀ i, replyError P i = 0)
    (optimum : ∀ i, y ≤ compulsorySuccess P B i) :
    RetainedRate P y t c ↔ JointRate P t c := by
  constructor
  · intro hrate
    obtain ⟨S, instS, R, hR, hkeep, hs, hp⟩ := hrate
    exact ⟨S, instS, R, hR, hs, hp⟩
  · intro hrate
    obtain ⟨S, instS, A, hA, hs, hp⟩ := hrate
    obtain ⟨R, hR, hcap, hk, hs2, hp2⟩ := question_reuse P hP A B hA hB 0 c t y le_rfl hc hty
      (fun i => le_of_eq (error i)) hp hs optimum
    refine ⟨(S × T) × Bool, inferInstance, R, hR, ?_, hs2, ?_⟩
    · intro i
      have k := hk i
      rw [sub_zero] at k
      exact k
    · intro i
      have k := hp2 i
      rw [min_eq_left hc, zero_div, mul_zero, add_zero] at k
      exact k

/-- The infimal rates agree, which is the finite-coin form of R_0 = J. -/
theorem perfect_reply_infimum {I M T : Type} [Fintype I] [DecidableEq I] [Fintype M]
    [Fintype T] (P : I → M → I → ℝ) (hP : Law P) (B : Policy I M T) (hB : B.Valid)
    (t y : ℝ) (hty : t ≤ y) (error : ∀ i, replyError P i = 0)
    (optimum : ∀ i, y ≤ compulsorySuccess P B i) :
    sInf (setOf (fun c : ℝ => 0 ≤ c ∧ RetainedRate P y t c)) =
      sInf (setOf (fun c : ℝ => 0 ≤ c ∧ JointRate P t c)) := by
  have same : ∀ c : ℝ, (0 ≤ c ∧ RetainedRate P y t c) = (0 ≤ c ∧ JointRate P t c) := by
    intro c
    exact propext (and_congr_right (fun hc =>
      perfect_reply_rates P hP B hB t y c hc hty error optimum))
  exact congrArg (fun p : ℝ → Prop => sInf (setOf p)) (funext same)

/- Final scalar step of the free-decoder lower bound. The coverage inequalities are
   hypotheses here. They are not derived from policies in this module. -/

theorem free_floor_scalar (a L C v b q : ℝ) (ha : 0 < a) (hL : L ≤ 1 / 2)
    (cover : a * v ≤ C) (service : 1 ≤ v + b) (hb : 0 ≤ b) (price : q + b ≤ 2 * C)
    (level : v ≤ L + (2 - L) * q) :
    1 / 6 ≤ (1 - L) / (2 * (2 - L)) ∧ (1 - L) / (2 * (2 - L)) ≤ C ∧
      2 * a * ((1 - L) / (2 * (2 - L))) / (a + (1 - L) / (2 * (2 - L))) ≤ C := by
  have hD : 0 < 2 * (2 - L) := by linarith
  have hE : 0 ≤ 2 - L := by linarith
  have sixth : 1 / 6 ≤ (1 - L) / (2 * (2 - L)) := by
    rw [le_div_iff₀ hD]
    linarith
  have hm0 : (1 - L) / (2 * (2 - L)) * (2 * (2 - L)) = 1 - L :=
    div_mul_cancel₀ (1 - L) hD.ne'
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (1 - L) / (2 * (2 - L)) := ⟨_, rfl⟩
  rw [← hh] at sixth hm0 ⊢
  have hpos : 0 ≤ h := by linarith
  have s1 : (1 - L) * (2 - v) ≤ 2 * C * (2 - L) := by
    have p0 : q + 1 - v ≤ 2 * C := by linarith
    have p1 := mul_le_mul_of_nonneg_right p0 hE
    linarith
  have e1 : h * (2 - v) * (2 * (2 - L)) = (1 - L) * (2 - v) := by
    rw [← hm0]
    linarith
  have s2 : h * (2 - v) ≤ C := by
    refine not_lt.mp (fun hn => ?_)
    have z := mul_lt_mul_of_pos_right hn hD
    rw [e1] at z
    linarith
  have s3 : h ≤ C := by
    by_cases hv : v ≤ 1
    · have p := mul_nonneg hpos (sub_nonneg.mpr hv)
      linarith
    · refine not_lt.mp (fun hn => ?_)
      have hv1 : 1 < v := not_le.mp hv
      have z := mul_lt_mul_of_pos_right hn hD
      rw [hm0] at z
      have q0 : q ≤ 2 * C := by linarith
      have z2 := mul_le_mul_of_nonneg_right q0 hE
      linarith
  refine ⟨sixth, s3, ?_⟩
  have hs : 0 < a + h := by linarith
  rw [div_le_iff₀ hs]
  have t1 := mul_le_mul_of_nonneg_left cover hpos
  have t2 := mul_le_mul_of_nonneg_left s2 ha.le
  linarith

/-- With a = 1/N + 8 eta, the mass L = 1/(1 + a N) + 2 eta / a is at most one half.
    This supplies the hypothesis on L in free_floor_scalar for the stated parameters. -/
theorem free_mass_half (N a eta : ℝ) (hN : 0 < N) (heta : 0 ≤ eta)
    (ha : a = 1 / N + 8 * eta) :
    1 / (1 + a * N) + 2 * eta / a ≤ 1 / 2 := by
  have hc : 1 / N * N = 1 := div_mul_cancel₀ (1 : ℝ) hN.ne'
  have hi : 0 < 1 / N := div_pos zero_lt_one hN
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / N := ⟨_, rfl⟩
  rw [← hcdef] at hc hi ha
  have hapos : 0 < a := by linarith
  have hz : a * N = 1 + 8 * eta * N := by
    rw [ha]
    linarith
  have hzpos : 0 < a * N := mul_pos hapos hN
  have hD : 0 < 1 + a * N := by linarith
  have hp : 1 / (1 + a * N) * (1 + a * N) = 1 := div_mul_cancel₀ (1 : ℝ) hD.ne'
  have hw : 2 * eta / a * a = 2 * eta := div_mul_cancel₀ (2 * eta) hapos.ne'
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 1 / (1 + a * N) := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = 2 * eta / a := ⟨_, rfl⟩
  rw [← hpdef] at hp
  rw [← hwdef] at hw
  rw [← hpdef, ← hwdef]
  have hw2 : w * a * N = 2 * eta * N := by rw [hw]
  have hwz : w * (a * N) * 4 = a * N - 1 := by linarith
  have e1 : p * (1 + a * N) * (a * N) = a * N := by rw [hp, one_mul]
  have e2 : w * (a * N) * 4 * (1 + a * N) = (a * N - 1) * (1 + a * N) := by rw [hwz]
  have square : 0 ≤ (a * N - 1) * (a * N - 1) := mul_self_nonneg (a * N - 1)
  refine not_lt.mp (fun hn => ?_)
  have k := mul_lt_mul_of_pos_right hn (mul_pos hzpos hD)
  linarith

/-- The same scalar step at n = 4, eta = 1/32, a = 1/2 and L = 11/24. -/
theorem four_label_scalar (C v b q : ℝ) (cover : 1 / 2 * v ≤ C) (service : 1 ≤ v + b)
    (price : q + b ≤ 2 * C) (level : v ≤ 11 / 24 + 37 / 24 * q) : 13 / 50 ≤ C := by
  linarith

end AdaptiveCommit