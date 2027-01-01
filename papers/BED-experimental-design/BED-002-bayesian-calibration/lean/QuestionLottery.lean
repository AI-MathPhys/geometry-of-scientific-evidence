import Std

/-!
Algebraic core of the question-lottery feasibility condition.

A required-mass vector `r` on a nonempty finite set of questions (indexed by `Fin (n + 1)`)
is dominated entrywise by a probability vector exactly when its total mass is at most one.
The finite sum is the recursive head/tail sum `sumFin`. Only `Std` is imported.

The table criterion includes the construction of bounded conditional routing probabilities.
The reduction from policies to branch masses and the random-walk value formula are external.
-/

namespace QuestionLottery

/-! ## Elementary rational facts on pure variables -/

theorem rat_add_le_add {a b s t : Rat} (h1 : a ≤ b) (h2 : s ≤ t) : a + s ≤ b + t := by
  grind

theorem rat_le_trans {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  grind

theorem rat_le_of_le_of_eq {x y z : Rat} (h1 : x ≤ y) (h2 : y = z) : x ≤ z := by
  grind

theorem rat_le_of_eq {x y : Rat} (h : y = x) : x ≤ y := by
  grind

theorem rat_le_of_eq_zero {x y : Rat} (hx : x = 0) (hy : y = 0) : x ≤ y := by
  grind

theorem rat_le_congr {x y x' y' : Rat} (hx : x = x') (hy : y = y') (h : x' ≤ y') :
    x ≤ y := by
  grind

theorem rat_le_of_eq_add {y a c : Rat} (h : y = a + c) (hc : 0 ≤ c) : a ≤ y := by
  grind

theorem rat_slack_nonneg {s : Rat} (h : s ≤ 1) : 0 ≤ 1 - s := by
  grind

theorem rat_bump {x s a c t : Rat} (h1 : x = a + c + t) (h2 : s = a + t) : x = s + c := by
  grind

theorem rat_add_slack {x s : Rat} (h : x = s + (1 - s)) : x = 1 := by
  grind

theorem rat_sum_congr {x p q a t : Rat} (h3 : x = p + q) (h4 : p = a) (h2 : q = t) :
    x = a + t := by
  grind

theorem rat_le_one_of_eq_zero {x : Rat} (h : x = 0) : x ≤ 1 := by
  grind

theorem rat_zero_ne_one {x : Rat} (h0 : x = 0) (h1 : x = 1) : False := by
  grind

/-! ## Recursive finite sum (head plus sum of the tail) -/

/-- `sumFin n f` is the sum of `f` over `Fin n`, defined by head/tail recursion. -/
def sumFin : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

theorem sumFin_zero (f : Fin 0 → Rat) : sumFin 0 f = 0 := by
  rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → Rat) :
    sumFin (n + 1) f = f 0 + sumFin n (fun i => f i.succ) := by
  rfl

/-- Entrywise domination implies domination of the sums. -/
theorem sumFin_mono (n : Nat) :
    ∀ (f g : Fin n → Rat), (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g := by
  induction n with
  | zero =>
    intro f g _
    exact rat_le_of_eq_zero (sumFin_zero f) (sumFin_zero g)
  | succ k ih =>
    intro f g h
    exact rat_le_congr (sumFin_succ k f) (sumFin_succ k g)
      (rat_add_le_add (h 0)
        (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)))

/-! ## Head/tail vectors -/

/-- The vector with head `a` and tail `g`. -/
def cons {n : Nat} (a : Rat) (g : Fin n → Rat) (u : Fin (n + 1)) : Rat :=
  Fin.cases (motive := fun _ => Rat) a g u

theorem cons_zero {n : Nat} (a : Rat) (g : Fin n → Rat) : cons a g 0 = a := by
  rfl

theorem cons_succ {n : Nat} (a : Rat) (g : Fin n → Rat) (i : Fin n) :
    cons a g i.succ = g i := by
  rfl

/-- Case analysis on `Fin (n + 1)`: head and successors. -/
theorem fin_succ_forall {n : Nat} {P : Fin (n + 1) → Prop}
    (h0 : P 0) (hs : ∀ i : Fin n, P i.succ) : ∀ u, P u :=
  fun u => Fin.cases (motive := P) h0 hs u

theorem sumFin_cons (n : Nat) (a : Rat) (g : Fin n → Rat) :
    sumFin (n + 1) (cons a g) = a + sumFin n g := by
  have h1 : (fun i : Fin n => cons a g i.succ) = g :=
    funext (fun i => cons_succ a g i)
  have h2 : sumFin n (fun i : Fin n => cons a g i.succ) = sumFin n g :=
    congrArg (sumFin n) h1
  have h3 : sumFin (n + 1) (cons a g) = cons a g 0 + sumFin n (fun i : Fin n => cons a g i.succ) :=
    sumFin_succ n (cons a g)
  exact rat_sum_congr h3 (cons_zero a g) h2

/-- Adding a nonnegative slack `c` to the head entry keeps entrywise domination. -/
theorem cons_dom {n : Nat} (r : Fin (n + 1) → Rat) (c : Rat) (hc : 0 ≤ c) :
    ∀ u, r u ≤ cons (r 0 + c) (fun i : Fin n => r i.succ) u :=
  fin_succ_forall
    (P := fun u => r u ≤ cons (r 0 + c) (fun i : Fin n => r i.succ) u)
    (rat_le_of_eq_add (cons_zero (r 0 + c) (fun i : Fin n => r i.succ)) hc)
    (fun i => rat_le_of_eq (cons_succ (r 0 + c) (fun i : Fin n => r i.succ) i))

/-- Adding slack `c` to the head entry raises the total by exactly `c`. -/
theorem sumFin_bump (n : Nat) (r : Fin (n + 1) → Rat) (c : Rat) :
    sumFin (n + 1) (cons (r 0 + c) (fun i : Fin n => r i.succ)) = sumFin (n + 1) r + c :=
  rat_bump (sumFin_cons n (r 0 + c) (fun i : Fin n => r i.succ)) (sumFin_succ n r)

/-! ## Main result -/

/-- Necessity: a dominating probability vector forces total required mass at most one.
Nonnegativity of `r` is not needed for this direction. -/
theorem sum_le_of_feasible (n : Nat) (r : Fin (n + 1) → Rat)
    (h : ∃ lam : Fin (n + 1) → Rat,
      (∀ u, 0 ≤ lam u) ∧ (∀ u, r u ≤ lam u) ∧ sumFin (n + 1) lam = 1) :
    sumFin (n + 1) r ≤ 1 :=
  match h with
  | ⟨lam, _, hdom, hsum⟩ => rat_le_of_le_of_eq (sumFin_mono (n + 1) r lam hdom) hsum

/-- Sufficiency: put the slack `1 - sum r` on the head question. -/
theorem feasible_of_sum_le (n : Nat) (r : Fin (n + 1) → Rat) (hr : ∀ u, 0 ≤ r u)
    (h : sumFin (n + 1) r ≤ 1) :
    ∃ lam : Fin (n + 1) → Rat,
      (∀ u, 0 ≤ lam u) ∧ (∀ u, r u ≤ lam u) ∧ sumFin (n + 1) lam = 1 := by
  have hc : (0 : Rat) ≤ 1 - sumFin (n + 1) r := rat_slack_nonneg h
  have hdom : ∀ u, r u ≤ cons (r 0 + (1 - sumFin (n + 1) r)) (fun i : Fin n => r i.succ) u :=
    cons_dom r (1 - sumFin (n + 1) r) hc
  exact ⟨cons (r 0 + (1 - sumFin (n + 1) r)) (fun i : Fin n => r i.succ),
    fun u => rat_le_trans (hr u) (hdom u),
    hdom,
    rat_add_slack (sumFin_bump n r (1 - sumFin (n + 1) r))⟩

/-- Main theorem. For a nonempty question set `Fin (n + 1)` and nonnegative required masses `r`,
a probability vector dominating `r` entrywise exists iff the total required mass is at most one. -/
theorem lottery_feasible_iff (n : Nat) (r : Fin (n + 1) → Rat) (hr : ∀ u, 0 ≤ r u) :
    (∃ lam : Fin (n + 1) → Rat,
      (∀ u, 0 ≤ lam u) ∧ (∀ u, r u ≤ lam u) ∧ sumFin (n + 1) lam = 1) ↔
    sumFin (n + 1) r ≤ 1 :=
  ⟨sum_le_of_feasible n r, feasible_of_sum_le n r hr⟩

/-- The same statement for any positive number `m` of questions. -/
theorem lottery_feasible_iff_pos (m : Nat) (hm : 0 < m) (r : Fin m → Rat)
    (hr : ∀ u, 0 ≤ r u) :
    (∃ lam : Fin m → Rat,
      (∀ u, 0 ≤ lam u) ∧ (∀ u, r u ≤ lam u) ∧ sumFin m lam = 1) ↔
    sumFin m r ≤ 1 := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ k => exact lottery_feasible_iff k r hr

/-- Boundary case: with zero questions the equivalence fails. The total required mass is
`0 ≤ 1`, yet no vector has total mass one. Positivity of the number of questions is needed. -/
theorem no_lottery_on_zero_questions (r : Fin 0 → Rat) :
    sumFin 0 r ≤ 1 ∧ ¬ ∃ lam : Fin 0 → Rat, sumFin 0 lam = 1 :=
  ⟨rat_le_one_of_eq_zero (sumFin_zero r),
    fun ⟨lam, hl⟩ => rat_zero_ne_one (sumFin_zero lam) hl⟩

/-- Disintegrate a nonnegative review mass, including an unused question. -/
theorem factor_entry {a w : Rat} (ha : 0 ≤ a) (hw : a ≤ w) :
    ∃ q : Rat, 0 ≤ q ∧ q ≤ 1 ∧ a = q * w := by
  by_cases hz : w = 0
  · exact ⟨0, by grind, by grind, by grind⟩
  have hw' : 0 < w := by grind
  have h : a / w * w = a := Rat.div_mul_cancel hz
  refine ⟨a/w, ?_, ?_, h.symm⟩
  · by_cases hq : a/w < 0
    · have hbad := Rat.mul_lt_mul_of_pos_right hq hw'
      grind
    · grind
  · by_cases hq : 1 < a/w
    · have hbad := Rat.mul_lt_mul_of_pos_right hq hw'
      grind
    · grind

/-- The column maxima of a finite nonnegative table sum to at most one iff
the table factors as routing probabilities times a single lottery on questions. -/
theorem mass_table_iff {m n : Nat} (x : Fin m → Fin (n+1) → Rat) (r : Fin (n+1) → Rat)
    (hx : ∀ i u, 0 ≤ x i u) (hub : ∀ i u, x i u ≤ r u)
    (hatt : ∀ u, ∃ i, x i u = r u) :
    (∃ (w : Fin (n+1) → Rat) (q : Fin m → Fin (n+1) → Rat),
       (∀ u, 0 ≤ w u) ∧ sumFin (n+1) w = 1 ∧
       ∀ i u, 0 ≤ q i u ∧ q i u ≤ 1 ∧ x i u = q i u * w u) ↔
    sumFin (n+1) r ≤ 1 := by
  constructor
  · rintro ⟨w, q, hw, hs, hq⟩
    apply sum_le_of_feasible n r
    refine ⟨w, hw, ?_, hs⟩
    intro u
    obtain ⟨i, hi⟩ := hatt u
    obtain ⟨_, hle, hmul⟩ := hq i u
    rw [← hi, hmul]
    have h := Rat.mul_le_mul_of_nonneg_right hle (hw u)
    simpa using h
  · intro hr
    have hpos : ∀ u, 0 ≤ r u := by
      intro u
      obtain ⟨i, hi⟩ := hatt u
      rw [← hi]
      exact hx i u
    obtain ⟨w, hw, hdom, hs⟩ := feasible_of_sum_le n r hpos hr
    have h i u := factor_entry (hx i u) (rat_le_trans (hub i u) (hdom u))
    exact ⟨w, fun i u => Classical.choose (h i u), hw, hs,
           fun i u => Classical.choose_spec (h i u)⟩

/-! ## Two-type corollary: the gap `(b - min b (1/2)) / 2` -/

/-- Minimum of two rationals, written out so that no order-instance lemma is needed. -/
def ratMin (a b : Rat) : Rat := if a ≤ b then a else b

theorem ratMin_le_left (a b : Rat) : ratMin a b ≤ a := by
  unfold ratMin
  split <;> grind

theorem ratMin_le_right (a b : Rat) : ratMin a b ≤ b := by
  unfold ratMin
  split <;> grind

/-- `ratMin` is the greatest lower bound, hence the usual minimum. -/
theorem le_ratMin {a b c : Rat} (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ ratMin a b := by
  unfold ratMin
  split <;> grind

/-- The two-type gap at average review budget `b`. -/
def gap (b : Rat) : Rat := (b - ratMin b (1 / 2)) / 2

/-- The gap vanishes exactly when `b ≤ 1/2` (no range assumption on `b` is needed). -/
theorem gap_eq_zero_iff (b : Rat) : gap b = 0 ↔ b ≤ 1 / 2 := by
  unfold gap ratMin
  split <;> grind

theorem gap_nonneg (b : Rat) : 0 ≤ gap b := by
  unfold gap ratMin
  split <;> grind

/-- The gap is at most `1/4` whenever `b ≤ 1`. -/
theorem gap_le_quarter {b : Rat} (h1 : b ≤ 1) : gap b ≤ 1 / 4 := by
  unfold gap ratMin
  split <;> grind

/-- The bound `1/4` is attained at `b = 1`. -/
theorem gap_one : gap 1 = 1 / 4 := by
  unfold gap ratMin
  split <;> grind

/-- Corollary in the stated form, for a budget `b` in `[0, 1]`. -/
theorem two_type_gap (b : Rat) (_h0 : 0 ≤ b) (h1 : b ≤ 1) :
    (gap b = 0 ↔ b ≤ 1 / 2) ∧ 0 ≤ gap b ∧ gap b ≤ 1 / 4 :=
  ⟨gap_eq_zero_iff b, gap_nonneg b, gap_le_quarter h1⟩

end QuestionLottery
