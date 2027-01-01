import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Deterministic coupling and scalar certificates for the finite commitment split.
   The conversion from decision policies to the hypotheses is in the companion note. -/
namespace CommitmentSplit

theorem two_pairs {α : Type} (a b c d : α) :
    ∃ q : α → Bool, (a ≠ b → q a ≠ q b) ∧ (c ≠ d → q c ≠ q d) := by
  classical
  by_cases h : a = d
  · subst d
    exact ⟨fun i => decide (i = a), by
      intro hab
      simp [Ne.symm hab], by
      intro hca
      simp [hca]⟩
  by_cases k : b = c
  · subst c
    exact ⟨fun i => decide (i = b), by
      intro hab
      simp [hab], by
      intro hbd
      simp [Ne.symm hbd]⟩
  refine ⟨fun i => decide (i = a ∨ i = c), ?_, ?_⟩
  · intro hab
    simp [Ne.symm hab,k]
  · intro hcd
    simp [Ne.symm h,Ne.symm hcd]

theorem decode_pair {α : Type} (q : α → Bool) (a b i : α)
    (sep : a ≠ b → q a ≠ q b) (member : i = a ∨ i = b) :
    (if q i = q a then a else b) = i := by
  rcases member with h | h
  · subst i
    simp
  · subst i
    by_cases eq : a = b
    · simp [eq]
    · simp [Ne.symm (sep eq)]

theorem reuse_mixture (j e y t u v : ℝ)
    (hj : 0 < j) (_h1 : j ≤ 1) (he : 0 ≤ e) (hm : e < y-t)
    (hu : t-j*e ≤ u) (hv : y-e ≤ v) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ t ≤ (1-l)*u+l*v ∧
      (j+(1-j)*l)/j = (y-t)/(y-t-(1-j)*e) := by
  have hje : 0 ≤ j*e := mul_nonneg hj.le he
  have hd : 0 < y-t-(1-j)*e := by linarith
  let l := j*e/(y-t-(1-j)*e)
  have hl : 0 ≤ l := div_nonneg hje hd.le
  have hl1 : l ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  refine ⟨l, hl, hl1, ?_, ?_⟩
  · have id : (1-l)*(t-j*e)+l*(y-e) = t := by
      have hmul : l*(y-t-(1-j)*e) = j*e := div_mul_cancel₀ _ hd.ne'
      linarith
    linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hl1), mul_le_mul_of_nonneg_left hv hl]
  · unfold l
    field_simp
    ring

theorem slack_mixture (j η u v w t : ℝ)
    (hj : 0 < j) (h1 : j ≤ 1) (he : 0 < η) (he1 : η ≤ 1)
    (h : t ≤ (1-j)*u+j*v) (hw : t ≤ w) :
    let b := j/(j+(1-j)*η)
    b ≤ 1 ∧ b ≤ j/η ∧ t ≤ (1-b)*u+b*(η*v+(1-η)*w) := by
  have hd : 0 < j+(1-j)*η := by
    linarith [mul_nonneg (sub_nonneg.mpr h1) he.le]
  dsimp
  constructor
  · apply (div_le_iff₀ hd).2
    linarith [mul_nonneg (sub_nonneg.mpr h1) he.le]
  constructor
  · exact div_le_div_of_nonneg_left hj.le he (by nlinarith)
  · have hsum := add_le_add (mul_le_mul_of_nonneg_left h he.le)
      (mul_le_mul_of_nonneg_left hw (mul_nonneg hj.le (sub_nonneg.mpr he1)))
    field_simp
    linarith

theorem free_floor (x a b η d : ℝ)
    (hx : x = 1/2-η-d) (ha : x-η ≤ a) (hs : a+b ≤ 2*x) :
    b ≤ 1/2-d := by linarith

theorem half_purchase (b v d r : ℝ) (hd : 0 < d)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hb : b ≤ 1/2-d) (hv : v ≤ 1/2+d)
    (h : 1/2 ≤ (1-r)*b+r*v) : 1/2 ≤ r := by
  by_contra! hbad
  nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr1),
             mul_le_mul_of_nonneg_left hv hr, mul_pos (sub_pos.mpr hbad) hd]

theorem noisy_example (D w : ℝ) (h : 1 ≤ 18/5*D+9/10*w) (hw : w ≤ D) :
    2/9 ≤ D ∧ (D ≤ 49/180 → 1/45 ≤ w) := by
  constructor
  · linarith
  · intro hcap
    linarith

theorem noisy_cost (r : ℝ) (h : 6/5 ≤ 1-r+r*(2-1/900)) : 180/899 ≤ r := by
  linarith

theorem decoder_cost (r : ℝ) (h : 1/2 ≤ (1-r)*(29/64)+r*(3/4)) : 3/19 ≤ r := by
  linarith

theorem label_bound (k x y t j s : ℝ)
    (hk : 1 < k) (hx : x < 1) (hj : 0 < j) (hs : 0 ≤ s)
    (paid : 1-x ≤ (k-1)*(y-x)) (mix : s*(y-x) ≤ t-x)
    (joint : t-x ≤ j*(1-x)) : s/j ≤ k-1 := by
  apply (div_le_iff₀ hj).2
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
  calc
    s*(1-x) ≤ s*((k-1)*(y-x)) := mul_le_mul_of_nonneg_left paid hs
    _ = (k-1)*(s*(y-x)) := by ring
    _ ≤ (k-1)*(j*(1-x)) := mul_le_mul_of_nonneg_left (mix.trans joint) (by linarith)
    _ = (k-1)*j*(1-x) := by ring

theorem joint_certificate (p d j a b : ℝ)
    (_hj : 0 ≤ j) (hu : j ≤ 1) (hp : 0 < 1+p+d)
    (hs : a+b ≤ 1-p/2+d/2)
    (ha : 1/2 ≤ (1-j)*a+j)
    (hb : 1/2 ≤ (1-j)*b+j*(1/2+d)) :
    (p-d)/(1+p+d) ≤ j := by
  apply (div_le_iff₀ hp).2
  linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu)]

theorem lower_order (n η m : ℝ)
    (hn : 16 ≤ n) (he : 0 ≤ η) (_hm : 0 ≤ m)
    (hk : m ≤ n+2) (hs : m*η ≤ 1) :
    m/24 ≤ (1+6/n+4*η)/(8*(η+1/n)) := by
  have hn0 : 0 < n := by linarith
  have hm' : m*(1/n) ≤ 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn0).2
    linarith
  have hd : 0 < 8*(η+1/n) := by
    have := one_div_pos.mpr hn0
    linarith
  apply (le_div_iff₀ hd).2
  linarith [div_nonneg (show (0:ℝ) ≤ 6 by norm_num) hn0.le]

theorem noise_repair (u v j e d : ℝ) (hj : 0 ≤ j)
    (hm : d ≤ v-u) (he : 4*e ≤ d)
    (h : 1/2 ≤ (1-j)*u+j*v) :
    1/2 ≤ (1-4*j/3)*u+(4*j/3)*(v-e) := by
  have hgap : 0 ≤ v-u-4*e := by linarith
  linarith [mul_nonneg hj hgap]

-- Scalar part of the inherited-lottery example. The group ceilings are
-- derived from the observation probabilities in the analytic proof.
theorem inherited_lottery (n : ℝ) (hn : 16 ≤ n) :
    let ρ := 7 / (n-5)
    0 ≤ ρ ∧ ρ ≤ 1 ∧ (1-5/n)*(1+ρ)/2 = 1/2+1/n ∧
    (1/2)/(4/(n+6)) = (n+6)/8 := by
  have h : 0 < n-5 := by linarith
  have hn' : 0 < n := by linarith
  have hs : 0 < n+6 := by linarith
  dsimp
  refine ⟨div_nonneg (by norm_num) h.le, (div_le_iff₀ h).2 (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

theorem inherited_floor (d b a c u v : ℝ)
    (hd : 0 < d) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (free : a+c ≤ 1-2*d) (paid : u+v ≤ 1+2*d)
    (ha : 1/2 ≤ (1-b)*a+b*u) (hc : 1/2 ≤ (1-b)*c+b*v) :
    1/2 ≤ b := by
  have hf := mul_le_mul_of_nonneg_left free (sub_nonneg.mpr hb')
  have hp := mul_le_mul_of_nonneg_left paid hb
  by_contra! small
  linarith [mul_pos (sub_pos.mpr small) hd]

end CommitmentSplit
