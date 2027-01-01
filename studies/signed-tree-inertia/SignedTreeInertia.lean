import Init

/-!
Signed-square elimination chains and finite-rank coercivity criteria, in pure `Init`.

Quadratic forms take values in `Rat`. A scalar elimination step is the congruence
`Pᵀ A P` by the shear `P = [1, -c/p; 0, 1]`, and the type `ETree` packages one
chain of nonzero pivots (scalar or 2×2), not a branching tree. Its sign counters
count the defined pivots; independence of the resulting linear forms and general
index equalities are not shown. Dimension obstructions are kernels of rational
linear systems with more unknowns than equations. The explicit diagonal index
bounds concern the specific form in the final section.
-/

set_option maxHeartbeats 2000000

namespace SignedTreeInertia

def dot : List Rat → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def vsmul (c : Rat) : List Rat → List Rat
  | [] => []
  | a :: as => (c * a) :: vsmul c as

def vadd : List Rat → List Rat → List Rat
  | a :: as, b :: bs => (a + b) :: vadd as bs
  | as, [] => as
  | [], bs => bs

def vsub : List Rat → List Rat → List Rat
  | a :: as, b :: bs => (a - b) :: vsub as bs
  | as, [] => as
  | [], _ => []

def zeros : Nat → List Rat
  | 0 => []
  | n + 1 => (0 : Rat) :: zeros n

def Nonzero (x : List Rat) : Prop := ∃ a, a ∈ x ∧ a ≠ 0

def sqNorm (x : List Rat) : Rat := dot x x

theorem dot_nil_left (y : List Rat) : dot [] y = 0 := rfl

theorem dot_nil_right (x : List Rat) : dot x [] = 0 := by
  cases x <;> rfl

theorem dot_cons (a b : Rat) (as bs : List Rat) :
    dot (a :: as) (b :: bs) = a * b + dot as bs := rfl

theorem dot_comm (x y : List Rat) : dot x y = dot y x := by
  induction x generalizing y with
  | nil => simp [dot_nil_left, dot_nil_right]
  | cons a as ih =>
    cases y with
    | nil => simp [dot_nil_left, dot_nil_right]
    | cons b bs =>
      simp only [dot_cons, ih bs]
      grind

theorem zeros_length (n : Nat) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros, ih]

theorem dot_zeros_left (n : Nat) (x : List Rat) : dot (zeros n) x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | nil => simp [dot_nil_right, zeros]
    | cons b bs =>
      simp only [zeros, dot_cons, Rat.zero_mul, Rat.zero_add]
      exact ih bs

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.nonneg_total a with hp | hn
  · exact Rat.mul_nonneg hp hp
  · have hmul : (-a) * (-a) = a * a := by
      simp [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [← hmul]
    exact Rat.mul_nonneg hn hn

theorem rat_trichotomy (a : Rat) : a < 0 ∨ a = 0 ∨ 0 < a := by
  rcases Rat.le_total (a := a) (b := 0) with ha | ha
  · rcases (Rat.le_iff_lt_or_eq).mp ha with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (Or.inl heq)
  · rcases (Rat.le_iff_lt_or_eq).mp ha with hlt | heq
    · exact Or.inr (Or.inr hlt)
    · exact Or.inr (Or.inl heq.symm)

theorem rat_pos_of_ne_of_nonneg {a : Rat} (hnn : 0 ≤ a) (hne : a ≠ 0) : 0 < a :=
  Rat.lt_of_le_of_ne hnn (Ne.symm hne)

theorem rat_neg_of_ne_of_nonpos {a : Rat} (hnp : a ≤ 0) (hne : a ≠ 0) : a < 0 :=
  Rat.lt_of_le_of_ne hnp hne

/-- Completing the square, the scalar Schur step over `Rat`. -/
theorem complete_square (p x t s : Rat) (hp : p ≠ 0) :
    p * x * x + 2 * x * t + s =
      p * (x + t / p) * (x + t / p) + (s - t * t / p) := by
  grind

/-- Shear congruence: `P = [1, -(u/p); 0, 1]` diagonalizes the 2×2 symmetric block. -/
theorem congruence_shear_scalar (p u d y1 y2 : Rat) (hp : p ≠ 0) :
    p * (y1 - (u / p) * y2) * (y1 - (u / p) * y2) +
        2 * u * (y1 - (u / p) * y2) * y2 + d * y2 * y2 =
      p * y1 * y1 + (d - u * u / p) * y2 * y2 := by
  grind

/-- Block Schur splitting for a 2×2 invertible pivot and a scalar tail. -/
theorem block_schur_split (a b c u v d x y t : Rat) (hdet : a * c - b * b ≠ 0) :
    let det := a * c - b * b
    let cx := (c * u - b * v) / det
    let cy := (-(b * u) + a * v) / det
    let s := d - (c * u * u - 2 * b * u * v + a * v * v) / det
    a * x * x + 2 * b * x * y + c * y * y + 2 * u * x * t + 2 * v * y * t + d * t * t =
      a * (x + cx * t) * (x + cx * t) + 2 * b * (x + cx * t) * (y + cy * t) +
        c * (y + cy * t) * (y + cy * t) + s * t * t := by
  grind

/-- Hyperbolic 2×2 with a zero diagonal entry, written as opposite rational squares. -/
theorem hyperbolic_split (b c x y : Rat) (hb : b ≠ 0) :
    let L1 := x + (c / (2 * b) + 1) * y
    let L2 := x + (c / (2 * b) - 1) * y
    2 * b * x * y + c * y * y = (b / 2) * L1 * L1 + (-(b / 2)) * L2 * L2 := by
  grind

theorem bin_split_pivot (a b c x y : Rat) (ha : a ≠ 0) :
    a * x * x + 2 * b * x * y + c * y * y =
      a * (x + (b / a) * y) * (x + (b / a) * y) +
        ((a * c - b * b) / a) * y * y := by
  grind

theorem rat_eq_neg_of_add_eq_zero {a b : Rat} (h : a + b = 0) : b = -a := by
  grind

theorem rat_add_eq_zero_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hb' : b = -a := rat_eq_neg_of_add_eq_zero h
  have hna : 0 ≤ -a := by simpa [hb'] using hb
  have ha0 : a = 0 := Rat.nonneg_antisymm ha hna
  exact ⟨ha0, by simp [hb', ha0]⟩

theorem rat_mul_self_eq_zero {a : Rat} (h : a * a = 0) : a = 0 :=
  (Rat.mul_eq_zero.mp h).elim id id

theorem rat_add_pos_of_pos_of_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  by_cases hb0 : b = 0
  · rw [hb0, Rat.add_zero]
    exact ha
  · have hbpos : 0 < b := rat_pos_of_ne_of_nonneg hb hb0
    refine Rat.lt_of_le_of_ne (Rat.add_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt hbpos)) ?_
    intro h0
    have hbneg : b = -a := rat_eq_neg_of_add_eq_zero h0.symm
    have hna : 0 ≤ -a := by rw [← hbneg]; exact Rat.le_of_lt hbpos
    have ha0 : a = 0 := Rat.nonneg_antisymm (Rat.le_of_lt ha) hna
    exact Rat.lt_irrefl (ha0 ▸ ha)

theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have hba : 0 < b - a := (Rat.lt_iff_sub_pos a b).mp hab
  have hcb : 0 ≤ c - b := (Rat.le_iff_sub_nonneg b c).mp hbc
  have hsum : 0 < (b - a) + (c - b) := rat_add_pos_of_pos_of_nonneg hba hcb
  have heq : (b - a) + (c - b) = c - a := by grind
  rw [heq] at hsum
  exact (Rat.lt_iff_sub_pos a c).mpr hsum

theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have hba : 0 ≤ b - a := (Rat.le_iff_sub_nonneg a b).mp hab
  have hcb : 0 < c - b := (Rat.lt_iff_sub_pos b c).mp hbc
  have hsum : 0 < (c - b) + (b - a) := rat_add_pos_of_pos_of_nonneg hcb hba
  have heq : (c - b) + (b - a) = c - a := by grind
  rw [heq] at hsum
  exact (Rat.lt_iff_sub_pos a c).mpr hsum

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  rat_lt_of_lt_of_le hab (Rat.le_of_lt hbc)

theorem rat_two_pos : (0 : Rat) < 2 := by decide

theorem div_pos_of_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_inv_neg_of_neg {a : Rat} (ha : a < 0) : a⁻¹ < 0 := by
  have hne : a ≠ 0 := Rat.ne_of_lt ha
  rcases rat_trichotomy a⁻¹ with h | h | h
  · exact h
  · have hone : a * a⁻¹ = 1 := Rat.mul_inv_cancel a hne
    simp [h] at hone
  · have hmul : a * a⁻¹ < 0 := (Rat.mul_neg_iff_of_pos_right h).mpr ha
    rw [Rat.mul_inv_cancel a hne] at hmul
    exact absurd hmul (by decide : ¬ ((1 : Rat) < 0))

theorem div_neg_of_pos_of_neg {num den : Rat} (hn : 0 < num) (hd : den < 0) : num / den < 0 := by
  rw [Rat.div_def]
  exact (Rat.mul_neg_iff_of_pos_left hn).mpr (rat_inv_neg_of_neg hd)

theorem div_neg_of_neg_of_pos {num den : Rat} (hn : num < 0) (hd : 0 < den) : num / den < 0 := by
  rw [Rat.div_def]
  exact (Rat.mul_neg_iff_of_pos_right (Rat.inv_pos.mpr hd)).mpr hn

theorem div_two_pos {b : Rat} (hb : 0 < b) : 0 < b / 2 :=
  div_pos_of_pos_of_pos hb rat_two_pos

theorem div_two_neg {b : Rat} (hb : b < 0) : b / 2 < 0 :=
  div_neg_of_neg_of_pos hb rat_two_pos

theorem neg_div_two_pos_of_neg {b : Rat} (hb : b < 0) : 0 < -(b / 2) := by
  have h : b / 2 < 0 := div_two_neg hb
  simpa using Rat.neg_lt_neg h

theorem neg_div_two_neg_of_pos {b : Rat} (hb : 0 < b) : -(b / 2) < 0 := by
  have h : 0 < b / 2 := div_two_pos hb
  simpa using Rat.neg_lt_neg h

theorem schur_ne_zero {a b c : Rat} (ha : a ≠ 0) (hdet : a * c - b * b ≠ 0) :
    (a * c - b * b) / a ≠ 0 := by
  intro h
  apply hdet
  grind

theorem offdiag_ne_zero_of_zero_pivot {a b c : Rat} (ha : a = 0) (hdet : a * c - b * b ≠ 0) :
    b ≠ 0 := by
  intro hb
  apply hdet
  grind

theorem half_ne_zero {b : Rat} (hb : b ≠ 0) : b / 2 ≠ 0 := by
  intro h
  exact hb (by grind)

theorem neg_half_ne_zero {b : Rat} (hb : b ≠ 0) : -(b / 2) ≠ 0 := by
  intro h
  exact half_ne_zero hb (by grind)

/-! ### Vector algebra -/

theorem vsmul_length (c : Rat) (x : List Rat) : (vsmul c x).length = x.length := by
  induction x with
  | nil => rfl
  | cons _ as ih => simp [vsmul, ih]

theorem vadd_length (x y : List Rat) (h : x.length = y.length) :
    (vadd x y).length = x.length := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons _ _ => simp at h
  | cons _ as ih =>
    cases y with
    | nil => simp at h
    | cons _ bs =>
      simp only [vadd, List.length_cons]
      exact congrArg Nat.succ (ih bs (by simp only [List.length_cons] at h; omega))

theorem vsub_length (x y : List Rat) (h : x.length = y.length) :
    (vsub x y).length = x.length := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons _ _ => simp at h
  | cons _ as ih =>
    cases y with
    | nil => simp at h
    | cons _ bs =>
      simp only [vsub, List.length_cons]
      exact congrArg Nat.succ (ih bs (by simp only [List.length_cons] at h; omega))

theorem dot_vsmul_left (c : Rat) (x y : List Rat) (h : x.length = y.length) :
    dot (vsmul c x) y = c * dot x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [vsmul, dot]
    | cons _ _ => simp at h
  | cons a as ih =>
    cases y with
    | nil => simp at h
    | cons b bs =>
      have hlen : as.length = bs.length := by simp only [List.length_cons] at h; omega
      simp only [vsmul, dot_cons, ih bs hlen]
      grind

theorem dot_vsmul_right (c : Rat) (x y : List Rat) (h : x.length = y.length) :
    dot x (vsmul c y) = c * dot x y := by
  rw [dot_comm, dot_vsmul_left c y x (by omega), dot_comm]

theorem dot_vadd_right (x y z : List Rat) (hxy : x.length = y.length) (hxz : x.length = z.length) :
    dot x (vadd y z) = dot x y + dot x z := by
  induction x generalizing y z with
  | nil =>
    simp [dot_nil_left]
    exact (Rat.zero_add 0).symm
  | cons a as ih =>
    cases y with
    | nil => simp at hxy
    | cons b bs =>
      cases z with
      | nil => simp at hxz
      | cons c cs =>
        have hy : as.length = bs.length := by simp only [List.length_cons] at hxy; omega
        have hz : as.length = cs.length := by simp only [List.length_cons] at hxz; omega
        simp only [vadd, dot_cons, ih bs cs hy hz]
        grind

theorem dot_vsub_right (x y z : List Rat) (hxy : x.length = y.length) (hxz : x.length = z.length) :
    dot x (vsub y z) = dot x y - dot x z := by
  induction x generalizing y z with
  | nil =>
    simp [dot_nil_left]
    grind
  | cons a as ih =>
    cases y with
    | nil => simp at hxy
    | cons b bs =>
      cases z with
      | nil => simp at hxz
      | cons c cs =>
        have hy : as.length = bs.length := by simp only [List.length_cons] at hxy; omega
        have hz : as.length = cs.length := by simp only [List.length_cons] at hxz; omega
        simp only [vsub, dot_cons, ih bs cs hy hz]
        grind

theorem sqNorm_nil : sqNorm ([] : List Rat) = 0 := rfl

theorem sqNorm_cons (a : Rat) (as : List Rat) : sqNorm (a :: as) = a * a + sqNorm as := by
  simp [sqNorm, dot_cons]

theorem sqNorm_nonneg (x : List Rat) : 0 ≤ sqNorm x := by
  induction x with
  | nil => exact Rat.le_refl (a := 0)
  | cons a as ih => rw [sqNorm_cons]; exact Rat.add_nonneg (rat_sq_nonneg a) ih

theorem sqNorm_eq_zero_iff (x : List Rat) : sqNorm x = 0 ↔ ∀ a ∈ x, a = 0 := by
  induction x with
  | nil => simp [sqNorm_nil]
  | cons a as ih =>
    rw [sqNorm_cons]
    constructor
    · intro h
      have ⟨ha2, _⟩ := rat_add_eq_zero_of_nonneg (rat_sq_nonneg a) (sqNorm_nonneg as) h
      have ha0 : a = 0 := rat_mul_self_eq_zero ha2
      have hs0 : sqNorm as = 0 := by simpa [ha0, Rat.zero_add] using h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ha0
      · exact (ih.mp hs0) b hmem
    · intro h
      have ha0 : a = 0 := h a List.mem_cons_self
      have hs0 : sqNorm as = 0 := ih.mpr (fun b hb => h b (List.mem_cons_of_mem a hb))
      simp [ha0, hs0, Rat.zero_add]

def allZero : List Rat → Bool
  | [] => true
  | a :: as => (a == 0) && allZero as

theorem allZero_nil : allZero ([] : List Rat) = true := rfl

theorem allZero_cons_iff (a : Rat) (as : List Rat) :
    allZero (a :: as) = true ↔ a = 0 ∧ allZero as = true := by
  simp [allZero, beq_iff_eq]

theorem allZero_iff (r : List Rat) : allZero r = true ↔ ∀ a ∈ r, a = 0 := by
  induction r with
  | nil => simp [allZero_nil]
  | cons a as ih =>
    simp [allZero_cons_iff, List.mem_cons, ih, forall_eq_or_imp]

theorem allZero_eq_false_iff (r : List Rat) : allZero r = false ↔ ∃ a ∈ r, a ≠ 0 := by
  induction r with
  | nil => simp [allZero]
  | cons a as ih =>
    rw [allZero, Bool.and_eq_false_iff]
    constructor
    · intro h
      rcases h with hbf | htail
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro heq
        exact Bool.noConfusion (hbf.symm.trans (beq_iff_eq.mpr heq))
      · rcases ih.mp htail with ⟨b, hb, hbne⟩
        exact ⟨b, List.mem_cons_of_mem a hb, hbne⟩
    · intro ⟨b, hb, hne⟩
      rcases List.mem_cons.mp hb with rfl | hmem
      · refine Or.inl ((Bool.eq_false_iff).mpr ?_)
        intro ht
        exact hne (beq_iff_eq.mp ht)
      · exact Or.inr (ih.mpr ⟨b, hmem, hne⟩)

theorem dot_of_all_zero (r x : List Rat) (h : ∀ a ∈ r, a = 0) : dot r x = 0 := by
  induction r generalizing x with
  | nil => rfl
  | cons a as ih =>
    cases x with
    | nil => simp [dot_nil_right]
    | cons b bs =>
      have ha : a = 0 := h a List.mem_cons_self
      simp [dot_cons, ha, Rat.zero_mul, Rat.zero_add,
        ih bs (fun c hc => h c (List.mem_cons_of_mem a hc))]

theorem nonzero_iff (x : List Rat) : Nonzero x ↔ allZero x = false := by
  constructor
  · intro ⟨a, ha, hne⟩
    cases hz : allZero x with
    | false => rfl
    | true => exact absurd ((allZero_iff x).mp hz a ha) hne
  · intro h
    rcases (allZero_eq_false_iff x).mp h with ⟨a, ha, hne⟩
    exact ⟨a, ha, hne⟩

theorem sqNorm_eq_zero_of_allZero (x : List Rat) (h : allZero x = true) : sqNorm x = 0 :=
  (sqNorm_eq_zero_iff x).mpr ((allZero_iff x).mp h)

theorem nonzero_of_sqNorm_ne (x : List Rat) (h : sqNorm x ≠ 0) : Nonzero x := by
  have : ¬ ∀ a ∈ x, a = 0 := by
    intro hall
    exact h ((sqNorm_eq_zero_iff x).mpr hall)
  have hnot : ¬ allZero x = true := by simpa [allZero_iff x] using this
  cases hz : allZero x with
  | false => exact (nonzero_iff x).mpr hz
  | true => exact absurd hz hnot

theorem sqNorm_ne_of_nonzero (x : List Rat) (h : Nonzero x) : sqNorm x ≠ 0 := by
  intro hz
  rcases h with ⟨a, ha, hne⟩
  exact hne (((sqNorm_eq_zero_iff x).mp hz) a ha)

theorem nonzero_cons_of_tail (a : Rat) {y : List Rat} (h : Nonzero y) : Nonzero (a :: y) := by
  rcases h with ⟨b, hb, hne⟩
  exact ⟨b, List.mem_cons_of_mem a hb, hne⟩

theorem nonzero_one_zeros (n : Nat) : Nonzero ((1 : Rat) :: zeros n) :=
  ⟨1, List.mem_cons_self, by decide⟩

theorem dot_zeros_right (x : List Rat) : dot x (zeros x.length) = 0 := by
  induction x with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons, zeros, dot_cons, Rat.mul_zero, Rat.zero_add]
    exact ih

theorem cons_length_succ (xs : List Rat) {n : Nat} (h : xs.length = n + 1) :
    ∃ a as, xs = a :: as ∧ as.length = n := by
  cases xs with
  | nil => simp at h
  | cons a as =>
    exact ⟨a, as, rfl, by simp only [List.length_cons] at h; omega⟩

/-! ### Moving a pivot column to the front -/

def moveToFront {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | j + 1, x :: xs =>
    match moveToFront j xs with
    | [] => x :: xs
    | y :: ys => y :: x :: ys

def moveFromFront {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | j + 1, y :: xs =>
    match xs with
    | [] => y :: xs
    | x :: rest => x :: moveFromFront j (y :: rest)

theorem moveToFront_length {α : Type} (j : Nat) (xs : List α) :
    (moveToFront j xs).length = xs.length := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases hmt : moveToFront j xs with
      | nil => simp [moveToFront, hmt]
      | cons y ys =>
        have ih' := ih xs
        simp [moveToFront, hmt, List.length_cons] at ih' ⊢
        omega

theorem moveFromFront_length {α : Type} (j : Nat) (xs : List α) :
    (moveFromFront j xs).length = xs.length := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
    cases xs with
    | nil => rfl
    | cons y xs =>
      cases xs with
      | nil => simp [moveFromFront]
      | cons x rest =>
        simp [moveFromFront, List.length_cons, ih (y :: rest)]

theorem moveFromFront_moveToFront {α : Type} (j : Nat) (xs : List α) :
    moveFromFront j (moveToFront j xs) = xs := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases hmt : moveToFront j xs with
      | nil =>
        have hlen := moveToFront_length j xs
        simp [hmt] at hlen
        cases xs with
        | nil => simp [hmt, moveToFront, moveFromFront]
        | cons _ _ => simp at hlen
      | cons y ys =>
        simp [moveToFront, moveFromFront, hmt]
        rw [← hmt]
        exact ih xs

theorem dot_moveToFront (j : Nat) (u v : List Rat) (h : u.length = v.length) :
    dot (moveToFront j u) (moveToFront j v) = dot u v := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih =>
    cases u with
    | nil =>
      cases v with
      | nil => rfl
      | cons _ _ => simp at h
    | cons a as =>
      cases v with
      | nil => simp at h
      | cons b bs =>
        have hlen : as.length = bs.length := by simp only [List.length_cons] at h; omega
        cases hau : moveToFront j as with
        | nil =>
          cases hbv : moveToFront j bs with
          | nil => simp [moveToFront, hau, hbv]
          | cons _ _ =>
            have ha := moveToFront_length j as
            have hb := moveToFront_length j bs
            simp [hau, hbv] at ha hb
            omega
        | cons ya yas =>
          cases hbv : moveToFront j bs with
          | nil =>
            have ha := moveToFront_length j as
            have hb := moveToFront_length j bs
            simp [hau, hbv] at ha hb
            omega
          | cons yb ybs =>
            have ih' := ih as bs hlen
            simp only [hau, hbv, dot_cons] at ih'
            simp only [moveToFront, hau, hbv, dot_cons]
            grind

theorem headD_moveToFront (j : Nat) (xs : List Rat) (hj : j < xs.length) :
    (moveToFront j xs).headD (0 : Rat) = xs.getD j 0 := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hj
    | cons a as => simp [moveToFront]
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons a as =>
      have hj' : j < as.length := by simp only [List.length_cons] at hj; omega
      cases hmt : moveToFront j as with
      | nil =>
        have hlen := moveToFront_length j as
        simp [hmt] at hlen
        omega
      | cons y ys =>
        simp [moveToFront, hmt]
        have ih' := ih as hj'
        simp [hmt] at ih'
        rw [ih']

theorem exists_pivot_index (r : List Rat) (h : ∃ a ∈ r, a ≠ 0) :
    ∃ j, j < r.length ∧ r.getD j 0 ≠ 0 := by
  induction r with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : a = 0
    · rcases h with ⟨b, hb, hne⟩
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact absurd ha hne
      · obtain ⟨j, hj, hget⟩ := ih ⟨b, hmem, hne⟩
        refine ⟨j + 1, ?_, ?_⟩
        · simp [List.length_cons, hj]
        · simpa [List.getD_cons_succ] using hget
    · refine ⟨0, by simp [List.length_cons], ?_⟩
      simpa [List.getD_cons_zero] using ha

def elimTail (p s0 : Rat) (ptail stail : List Rat) : List Rat :=
  vsub (vsmul p stail) (vsmul s0 ptail)

theorem elimTail_length (p s0 : Rat) (ptail stail : List Rat) (h : ptail.length = stail.length) :
    (elimTail p s0 ptail stail).length = ptail.length := by
  unfold elimTail
  have hxy : (vsmul p stail).length = (vsmul s0 ptail).length := by
    simp [vsmul_length, h]
  calc
    (vsub (vsmul p stail) (vsmul s0 ptail)).length
        = (vsmul p stail).length := vsub_length _ _ hxy
    _ = stail.length := vsmul_length _ _
    _ = ptail.length := h.symm

theorem pivot_row_cleared (p : Rat) (ptail y : List Rat) (hp : p ≠ 0)
    (_h : ptail.length = y.length) :
    dot (p :: ptail) ((-(dot ptail y) / p) :: y) = 0 := by
  simp only [dot_cons]
  grind

theorem other_row_cleared (p s0 : Rat) (ptail stail y : List Rat) (hp : p ≠ 0)
    (hpt : ptail.length = y.length) (hst : stail.length = y.length)
    (hker : dot (elimTail p s0 ptail stail) y = 0) :
    dot (s0 :: stail) ((-(dot ptail y) / p) :: y) = 0 := by
  have h1 : dot y (vsmul p stail) = p * dot y stail := by
    rw [dot_comm, dot_vsmul_left p stail y (by omega), dot_comm]
  have h2 : dot y (vsmul s0 ptail) = s0 * dot y ptail := by
    rw [dot_comm, dot_vsmul_left s0 ptail y (by omega), dot_comm]
  have hlen : y.length = (vsmul p stail).length := by rw [vsmul_length]; omega
  have hlen2 : y.length = (vsmul s0 ptail).length := by rw [vsmul_length]; omega
  have hsub := dot_vsub_right y (vsmul p stail) (vsmul s0 ptail) hlen hlen2
  have hker' : dot y (vsub (vsmul p stail) (vsmul s0 ptail)) = 0 := by
    unfold elimTail at hker
    rw [← dot_comm] at hker
    exact hker
  rw [hsub, h1, h2] at hker'
  rw [dot_comm y stail, dot_comm y ptail] at hker'
  simp only [dot_cons]
  have hmul : p * dot stail y = s0 * dot ptail y := by grind
  have hrew :
      s0 * (-(dot ptail y) / p) + dot stail y =
        (-(s0 * dot ptail y) / p) + dot stail y := by grind
  rw [hrew, ← hmul]
  grind

theorem moveToFront_moveFromFront {α : Type} (j : Nat) (xs : List α) :
    moveToFront j (moveFromFront j xs) = xs := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
    cases xs with
    | nil => rfl
    | cons y xs =>
      cases xs with
      | nil =>
        cases hmt : moveToFront j ([] : List α) with
        | nil => simp [moveFromFront, moveToFront, hmt]
        | cons _ _ =>
          have hlen := moveToFront_length j ([] : List α)
          simp [hmt] at hlen
      | cons x rest =>
        simp [moveFromFront, moveToFront, ih (y :: rest)]

def elimMoved (p : Rat) (ptail : List Rat) (j : Nat) (s : List Rat) : List Rat :=
  match moveToFront j s with
  | [] => []
  | s0 :: stail => elimTail p s0 ptail stail

theorem elimMoved_length (p : Rat) (ptail : List Rat) (j : Nat) (s : List Rat)
    (hs : s.length = ptail.length + 1) (_hj : j < s.length) :
    (elimMoved p ptail j s).length = ptail.length := by
  unfold elimMoved
  cases hmt : moveToFront j s with
  | nil =>
    have hlen := moveToFront_length j s
    simp [hmt] at hlen
    omega
  | cons s0 stail =>
    have hlen := moveToFront_length j s
    simp [hmt, List.length_cons] at hlen
    exact elimTail_length p s0 ptail stail (by omega)

theorem sqNorm_pos_of_nonzero (x : List Rat) (h : Nonzero x) : 0 < sqNorm x :=
  rat_pos_of_ne_of_nonneg (sqNorm_nonneg x) (sqNorm_ne_of_nonzero x h)

theorem rat_not_neg_of_nonneg {a : Rat} (ha : 0 ≤ a) : ¬ a < 0 := by
  intro hlt
  exact Rat.lt_irrefl (rat_lt_of_le_of_lt ha hlt)

theorem eq_zeros_of_allZero (x : List Rat) (h : allZero x = true) : x = zeros x.length := by
  induction x with
  | nil => rfl
  | cons a as ih =>
    have hc := (allZero_cons_iff a as).mp h
    rw [List.length_cons, zeros]
    simp [hc.1]
    exact ih hc.2

/-- Fewer rational equations than unknowns yields a nonzero kernel vector. -/
theorem exists_kernel (n : Nat) :
    ∀ rows : List (List Rat),
      (∀ r, r ∈ rows → r.length = n) →
      rows.length < n →
      ∃ x, x.length = n ∧ Nonzero x ∧ ∀ r, r ∈ rows → dot r x = 0 := by
  induction n with
  | zero =>
    intro rows _ hfew
    simp at hfew
  | succ n ih =>
    intro rows
    induction rows with
    | nil =>
      intro _ _
      refine ⟨(1 : Rat) :: zeros n, ?_, nonzero_one_zeros n, ?_⟩
      · simp [zeros_length]
      · intro _ hr
        cases hr
    | cons r rs ihR =>
      intro hlen hfew
      have hrlen : r.length = n + 1 := hlen r List.mem_cons_self
      have hrs : ∀ s, s ∈ rs → s.length = n + 1 :=
        fun s hs => hlen s (List.mem_cons_of_mem r hs)
      have hfewR : rs.length < n + 1 := by
        simp only [List.length_cons] at hfew
        omega
      cases hz : allZero r with
      | true =>
        obtain ⟨x, hxlen, hxnz, hxdot⟩ := ihR hrs hfewR
        refine ⟨x, hxlen, hxnz, ?_⟩
        intro row hmem
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact dot_of_all_zero row x ((allZero_iff row).mp hz)
        · exact hxdot row htail
      | false =>
        have hex : ∃ a ∈ r, a ≠ 0 := (allZero_eq_false_iff r).mp hz
        obtain ⟨j, hj, hget⟩ := exists_pivot_index r hex
        have hrmLen : (moveToFront j r).length = n + 1 := by
          simpa [hrlen] using moveToFront_length j r
        obtain ⟨p0, ptail, hpcons, hptail⟩ := cons_length_succ (moveToFront j r) hrmLen
        have hp0 : p0 ≠ 0 := by
          have hh := headD_moveToFront j r (by simpa [hrlen] using hj)
          have : p0 = r.getD j 0 := by simpa [hpcons] using hh
          simpa [this] using hget
        let nrows := rs.map (elimMoved p0 ptail j)
        have hnrowlen : ∀ t, t ∈ nrows → t.length = n := by
          intro t ht
          rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
          have hsLen : s.length = n + 1 := hrs s hs
          have hjS : j < s.length := by simpa [hsLen, hrlen] using hj
          simpa [hptail] using elimMoved_length p0 ptail j s (by omega) hjS
        have hnrowfew : nrows.length < n := by
          simp only [nrows, List.length_map, List.length_cons] at hfew ⊢
          omega
        obtain ⟨y, hylen, hynz, hydot⟩ := ih nrows hnrowlen hnrowfew
        have hptY : ptail.length = y.length := by rw [hptail, hylen]
        let x0 : Rat := -(dot ptail y) / p0
        let xM : List Rat := x0 :: y
        have hxMlen : xM.length = n + 1 := by simp [xM, List.length_cons, hylen]
        have hPivot : dot (moveToFront j r) xM = 0 := by
          simpa [hpcons, xM, x0] using pivot_row_cleared p0 ptail y hp0 hptY
        have hOther : ∀ s, s ∈ rs → dot (moveToFront j s) xM = 0 := by
          intro s hs
          have hsLen : s.length = n + 1 := hrs s hs
          have hmem : elimMoved p0 ptail j s ∈ nrows := by
            simpa [nrows] using
              (List.mem_map_of_mem hs : elimMoved p0 ptail j s ∈ rs.map (elimMoved p0 ptail j))
          have hdotE : dot (elimMoved p0 ptail j s) y = 0 := hydot _ hmem
          cases hmt : moveToFront j s with
          | nil =>
            have hlenS := moveToFront_length j s
            simp [hmt] at hlenS
            omega
          | cons s0 stail =>
            have hst : stail.length = y.length := by
              have hlenS := moveToFront_length j s
              simp [hmt, List.length_cons, hsLen] at hlenS
              omega
            have heq : elimMoved p0 ptail j s = elimTail p0 s0 ptail stail := by
              simp [elimMoved, hmt]
            rw [heq] at hdotE
            simpa [xM, x0] using
              other_row_cleared p0 s0 ptail stail y hp0 hptY hst hdotE
        let x := moveFromFront j xM
        have hxlen : x.length = n + 1 := by
          simpa [x, hxMlen] using moveFromFront_length j xM
        have hback : moveToFront j x = xM := by
          simpa [x] using moveToFront_moveFromFront j xM
        have hsq : sqNorm x = sqNorm xM := by
          have hd := dot_moveToFront j x x rfl
          simpa [sqNorm, hback] using hd.symm
        have hxnz : Nonzero x :=
          nonzero_of_sqNorm_ne x (by
            simpa [hsq] using sqNorm_ne_of_nonzero xM (nonzero_cons_of_tail x0 hynz))
        refine ⟨x, hxlen, hxnz, ?_⟩
        intro row hmem
        have hrow : row.length = x.length := by rw [hxlen, hlen row hmem]
        have hdotM : dot (moveToFront j row) xM = 0 := by
          rcases List.mem_cons.mp hmem with rfl | htail
          · exact hPivot
          · exact hOther row htail
        have hd : dot row x = dot (moveToFront j row) (moveToFront j x) :=
          (dot_moveToFront j row x hrow).symm
        rw [hback, hdotM] at hd
        exact hd

/-! ### Signed elimination chains (legacy ETree name) -/

inductive ETree : Nat → Type where
  | one : (p : Rat) → p ≠ 0 → ETree 1
  | bin : (a b c : Rat) → a * c - b * b ≠ 0 → ETree 2
  | grow : {n : Nat} → (p : Rat) → p ≠ 0 → (c : List Rat) → c.length = n → ETree n → ETree (n + 1)

def qTree : {n : Nat} → ETree n → List Rat → Rat
  | _, .one p _, x => p * x.headD 0 * x.headD 0
  | _, .bin a b c _, x =>
      let x0 := x.headD 0
      let y0 := x.tail.headD 0
      a * x0 * x0 + 2 * b * x0 * y0 + c * y0 * y0
  | _, .grow p _ coup _ rest, x =>
      let x0 := x.headD 0
      let xs := x.tail
      let t := dot coup xs
      p * x0 * x0 + 2 * x0 * t + t * t / p + qTree rest xs

def sumSq : {n : Nat} → ETree n → List Rat → Rat
  | _, .one p _, x => p * x.headD 0 * x.headD 0
  | _, .bin a b c _, x =>
      let x0 := x.headD 0
      let y0 := x.tail.headD 0
      if _ha : a ≠ 0 then
        let s := (a * c - b * b) / a
        a * (x0 + (b / a) * y0) * (x0 + (b / a) * y0) + s * y0 * y0
      else
        let L1 := x0 + (c / (2 * b) + 1) * y0
        let L2 := x0 + (c / (2 * b) - 1) * y0
        (b / 2) * L1 * L1 + (-(b / 2)) * L2 * L2
  | _, .grow p _ coup _ rest, x =>
      let x0 := x.headD 0
      let xs := x.tail
      let t := dot coup xs
      p * (x0 + t / p) * (x0 + t / p) + sumSq rest xs

def nPos : {n : Nat} → ETree n → Nat
  | _, .one p _ => if 0 < p then 1 else 0
  | _, .bin a b c _ =>
      if _ha : a ≠ 0 then
        (if 0 < a then 1 else 0) + (if 0 < (a * c - b * b) / a then 1 else 0)
      else
        1
  | _, .grow p _ _ _ rest => (if 0 < p then 1 else 0) + nPos rest

def nNeg : {n : Nat} → ETree n → Nat
  | _, .one p _ => if p < 0 then 1 else 0
  | _, .bin a b c _ =>
      if _ha : a ≠ 0 then
        (if a < 0 then 1 else 0) + (if (a * c - b * b) / a < 0 then 1 else 0)
      else
        1
  | _, .grow p _ _ _ rest => (if p < 0 then 1 else 0) + nNeg rest

def weightList : {n : Nat} → ETree n → List Rat
  | _, .one p _ => [p]
  | _, .bin a b c _ =>
      if _ha : a ≠ 0 then [a, (a * c - b * b) / a] else [b / 2, -(b / 2)]
  | _, .grow p _ _ _ rest => p :: weightList rest

/-- Positive-weight counter on the signed-square coefficient list. -/
def countPos : List Rat → Nat
  | [] => 0
  | w :: ws => (if 0 < w then 1 else 0) + countPos ws

/-- Negative-weight counter on the signed-square coefficient list. -/
def countNeg : List Rat → Nat
  | [] => 0
  | w :: ws => (if w < 0 then 1 else 0) + countNeg ws

def linForms : {n : Nat} → ETree n → List (List Rat)
  | _, .one _ _ => [[1]]
  | _, .bin a b c _ =>
      if _ha : a ≠ 0 then [[1, b / a], [0, 1]]
      else [[1, c / (2 * b) + 1], [1, c / (2 * b) - 1]]
  | _, .grow p _ coup _ rest =>
      ((1 : Rat) :: vsmul (1 / p) coup) :: (linForms rest).map (fun f => (0 : Rat) :: f)

theorem pivot_pos_or_neg (p : Rat) (hp : p ≠ 0) : 0 < p ∨ p < 0 := by
  rcases rat_trichotomy p with h | h | h
  · exact Or.inr h
  · exact absurd h hp
  · exact Or.inl h

theorem pivot_not_both (p : Rat) : ¬ (0 < p ∧ p < 0) := by
  intro h
  exact Rat.lt_irrefl (rat_lt_trans h.1 h.2)

theorem qTree_eq_sumSq {n : Nat} (t : ETree n) (x : List Rat) : qTree t x = sumSq t x := by
  induction t generalizing x with
  | one p hp => rfl
  | bin a b c hdet =>
      simp only [qTree, sumSq]
      by_cases ha : a ≠ 0
      · rw [dite_eq_left ha]
        exact bin_split_pivot a b c (x.headD 0) (x.tail.headD 0) ha
      · have ha0 : a = 0 := by simpa using ha
        have hb : b ≠ 0 := offdiag_ne_zero_of_zero_pivot ha0 hdet
        rw [dite_eq_right ha]
        simp only [ha0, Rat.zero_mul, Rat.zero_add]
        exact hyperbolic_split b c (x.headD 0) (x.tail.headD 0) hb
  | grow p hp coup hlen rest ih =>
      simp only [qTree, sumSq]
      have hsq := complete_square p (x.headD 0) (dot coup x.tail)
        ((dot coup x.tail) * (dot coup x.tail) / p + qTree rest x.tail) hp
      have htail : qTree rest x.tail = sumSq rest x.tail := ih x.tail
      grind

theorem inertia_additive_grow {n : Nat} (p : Rat) (hp : p ≠ 0) (c : List Rat) (hc : c.length = n)
    (rest : ETree n) :
    nPos (ETree.grow p hp c hc rest) = (if 0 < p then 1 else 0) + nPos rest ∧
      nNeg (ETree.grow p hp c hc rest) = (if p < 0 then 1 else 0) + nNeg rest := by
  simp [nPos, nNeg]

/-- Counts pivot signs; no equality with the form’s inertia is asserted. -/
theorem inertia_covers {n : Nat} (t : ETree n) : nPos t + nNeg t = n := by
  induction t with
  | one p hp =>
      rcases pivot_pos_or_neg p hp with h | h
      · have hnot : ¬ p < 0 := rat_not_neg_of_nonneg (Rat.le_of_lt h)
        simp only [nPos, nNeg, ite_eq_left h, ite_eq_right hnot]
      · have hnot : ¬ 0 < p := (Rat.not_lt (a := 0) (b := p)).mpr (Rat.le_of_lt h)
        simp only [nPos, nNeg, ite_eq_right hnot, ite_eq_left h]
  | bin a b c hdet =>
      by_cases ha : a ≠ 0
      · have hs : (a * c - b * b) / a ≠ 0 := schur_ne_zero ha hdet
        rcases pivot_pos_or_neg a ha with hpa | hpa
        · rcases pivot_pos_or_neg ((a * c - b * b) / a) hs with hps | hps
          · have hna : ¬ a < 0 := rat_not_neg_of_nonneg (Rat.le_of_lt hpa)
            have hns : ¬ (a * c - b * b) / a < 0 :=
              rat_not_neg_of_nonneg (Rat.le_of_lt hps)
            simp only [nPos, nNeg, dite_eq_left ha, ite_eq_left hpa, ite_eq_left hps,
              ite_eq_right hna, ite_eq_right hns]
          · have hna : ¬ a < 0 := rat_not_neg_of_nonneg (Rat.le_of_lt hpa)
            have hns : ¬ 0 < (a * c - b * b) / a :=
              (Rat.not_lt (a := 0) (b := (a * c - b * b) / a)).mpr (Rat.le_of_lt hps)
            simp only [nPos, nNeg, dite_eq_left ha, ite_eq_left hpa, ite_eq_right hns,
              ite_eq_right hna, ite_eq_left hps]
        · rcases pivot_pos_or_neg ((a * c - b * b) / a) hs with hps | hps
          · have hna : ¬ 0 < a := (Rat.not_lt (a := 0) (b := a)).mpr (Rat.le_of_lt hpa)
            have hns : ¬ (a * c - b * b) / a < 0 :=
              rat_not_neg_of_nonneg (Rat.le_of_lt hps)
            simp only [nPos, nNeg, dite_eq_left ha, ite_eq_right hna, ite_eq_left hps,
              ite_eq_left hpa, ite_eq_right hns]
          · have hna : ¬ 0 < a := (Rat.not_lt (a := 0) (b := a)).mpr (Rat.le_of_lt hpa)
            have hns : ¬ 0 < (a * c - b * b) / a :=
              (Rat.not_lt (a := 0) (b := (a * c - b * b) / a)).mpr (Rat.le_of_lt hps)
            simp only [nPos, nNeg, dite_eq_left ha, ite_eq_right hna, ite_eq_right hns,
              ite_eq_left hpa, ite_eq_left hps]
      · simp only [nPos, nNeg, dite_eq_right ha]
  | grow p hp coup hlen rest ih =>
      rcases pivot_pos_or_neg p hp with h | h
      · have hnot : ¬ p < 0 := rat_not_neg_of_nonneg (Rat.le_of_lt h)
        simp only [nPos, nNeg, ite_eq_left h, ite_eq_right hnot]
        omega
      · have hnot : ¬ 0 < p := (Rat.not_lt (a := 0) (b := p)).mpr (Rat.le_of_lt h)
        simp only [nPos, nNeg, ite_eq_right hnot, ite_eq_left h]
        omega

theorem dot_pad0 (a : Rat) (f xs : List Rat) : dot ((0 : Rat) :: f) (a :: xs) = dot f xs := by
  simp [dot_cons, Rat.zero_mul, Rat.zero_add]

theorem dot_completed_form (p : Rat) (coup xs : List Rat) (x0 : Rat) (_hp : p ≠ 0)
    (hlen : coup.length = xs.length) :
    dot ((1 : Rat) :: vsmul (1 / p) coup) (x0 :: xs) = x0 + dot coup xs / p := by
  simp only [dot_cons, Rat.one_mul]
  have hsm := dot_vsmul_left (1 / p) coup xs hlen
  grind

def evalForms (ws : List Rat) (fs : List (List Rat)) (x : List Rat) : Rat :=
  match ws, fs with
  | w :: ws, f :: fs => w * (dot f x) * (dot f x) + evalForms ws fs x
  | _, _ => 0

theorem evalForms_nonneg_of_pos (ws : List Rat) (fs : List (List Rat)) (x : List Rat)
    (hw : ∀ w ∈ ws, 0 ≤ w) : 0 ≤ evalForms ws fs x := by
  induction ws generalizing fs with
  | nil => exact Rat.le_refl (a := 0)
  | cons w ws ih =>
    cases fs with
    | nil => exact Rat.le_refl (a := 0)
    | cons f fs =>
      have hw0 : 0 ≤ w := hw w List.mem_cons_self
      have hsq : 0 ≤ (dot f x) * (dot f x) := rat_sq_nonneg _
      have hterm : 0 ≤ w * ((dot f x) * (dot f x)) := Rat.mul_nonneg hw0 hsq
      have htail := ih fs (fun t ht => hw t (List.mem_cons_of_mem w ht))
      simpa [evalForms, Rat.mul_assoc] using Rat.add_nonneg hterm htail

theorem evalForms_zero_of_vanish (ws : List Rat) (fs : List (List Rat)) (x : List Rat)
    (hlen : fs.length = ws.length)
    (hv : ∀ f ∈ fs, dot f x = 0) : evalForms ws fs x = 0 := by
  induction ws generalizing fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons => simp at hlen
  | cons w ws ih =>
    cases fs with
    | nil => simp at hlen
    | cons f fs =>
      have hf : dot f x = 0 := hv f List.mem_cons_self
      have hfs : ∀ g ∈ fs, dot g x = 0 := fun g hg => hv g (List.mem_cons_of_mem f hg)
      have hlen' : fs.length = ws.length := by simp only [List.length_cons] at hlen; omega
      rw [evalForms, hf]
      simp [Rat.mul_zero, Rat.zero_add, ih fs hlen' hfs]

def pullForm (form : List Rat) (gens : List (List Rat)) : List Rat :=
  gens.map (fun g => dot form g)

def lincomb (n : Nat) : List (List Rat) → List Rat → List Rat
  | [], _ => zeros n
  | _, [] => zeros n
  | g :: gs, c :: cs => vadd (vsmul c g) (lincomb n gs cs)

theorem lincomb_length (n : Nat) (gens : List (List Rat)) (coeff : List Rat)
    (hg : ∀ g ∈ gens, g.length = n) (hc : coeff.length = gens.length) :
    (lincomb n gens coeff).length = n := by
  induction gens generalizing coeff with
  | nil =>
    cases coeff with
    | nil => simp [lincomb, zeros_length]
    | cons => simp at hc
  | cons g gs ih =>
    cases coeff with
    | nil => simp at hc
    | cons c cs =>
      have hc' : cs.length = gs.length := by simp only [List.length_cons] at hc; omega
      have hg1 : g.length = n := hg g List.mem_cons_self
      have hgs : ∀ t ∈ gs, t.length = n := fun t ht => hg t (List.mem_cons_of_mem g ht)
      have hrest := ih cs hgs hc'
      simp only [lincomb]
      exact (vadd_length _ _ (by rw [vsmul_length, hg1, hrest])).trans (by rw [vsmul_length, hg1])

theorem dot_lincomb (n : Nat) (form : List Rat) (gens : List (List Rat)) (coeff : List Rat)
    (hf : form.length = n) (hg : ∀ g ∈ gens, g.length = n) (hc : coeff.length = gens.length) :
    dot form (lincomb n gens coeff) = dot (pullForm form gens) coeff := by
  induction gens generalizing coeff with
  | nil =>
    cases coeff with
    | nil =>
      simp only [lincomb, pullForm, List.map_nil]
      rw [dot_nil_right, ← hf]
      exact dot_zeros_right form
    | cons => simp at hc
  | cons g gs ih =>
    cases coeff with
    | nil => simp at hc
    | cons c cs =>
      have hc' : cs.length = gs.length := by simp only [List.length_cons] at hc; omega
      have hg1 : g.length = n := hg g List.mem_cons_self
      have hgs : ∀ t ∈ gs, t.length = n := fun t ht => hg t (List.mem_cons_of_mem g ht)
      have hrestLen := lincomb_length n gs cs hgs hc'
      simp only [lincomb, pullForm, List.map_cons, dot_cons]
      rw [dot_vadd_right form (vsmul c g) (lincomb n gs cs)
        (by rw [vsmul_length, hg1, hf]) (by rw [hrestLen, hf])]
      rw [dot_vsmul_right c form g (by rw [hg1, hf])]
      rw [ih cs hgs hc']
      rw [Rat.mul_comm c (dot form g)]
      simp [pullForm]

/-- No linear image of dimension greater than the positive-form count is strictly positive. -/
theorem not_strict_pos_of_excess
    (n : Nat) (posForms : List (List Rat)) (q : List Rat → Rat)
    (hwidth : ∀ f ∈ posForms, f.length = n)
    (hsign : ∀ x, x.length = n → (∀ f ∈ posForms, dot f x = 0) → q x ≤ 0)
    (gens : List (List Rat)) (hg : ∀ g ∈ gens, g.length = n)
    (hm : posForms.length < gens.length) :
    ¬ (∀ coeff, coeff.length = gens.length → Nonzero coeff → 0 < q (lincomb n gens coeff)) := by
  let rows := posForms.map (fun f => pullForm f gens)
  have hrowlen : ∀ r ∈ rows, r.length = gens.length := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨f, _, rfl⟩
    simp [pullForm, List.length_map]
  have hfew : rows.length < gens.length := by
    simpa [rows, List.length_map] using hm
  obtain ⟨coeff, hclen, hcnz, hdot⟩ := exists_kernel gens.length rows hrowlen hfew
  have hvanish : ∀ f ∈ posForms, dot f (lincomb n gens coeff) = 0 := by
    intro f hf
    have hpull : pullForm f gens ∈ rows := by
      simpa [rows] using
        (List.mem_map_of_mem hf : pullForm f gens ∈ posForms.map (fun f => pullForm f gens))
    have hzero := hdot _ hpull
    have hfLen : f.length = n := hwidth f hf
    simpa [dot_lincomb n f gens coeff hfLen hg hclen] using hzero
  have hv := lincomb_length n gens coeff hg hclen
  have hq : q (lincomb n gens coeff) ≤ 0 := hsign _ hv hvanish
  intro hpos
  have hlt : 0 < q (lincomb n gens coeff) := hpos coeff hclen hcnz
  exact absurd (rat_lt_of_le_of_lt hq hlt) Rat.lt_irrefl

theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := (Rat.add_le_add_right).mpr hab
  have h2 : b + c ≤ b + d := (Rat.add_le_add_left).mpr hcd
  exact Rat.le_trans h1 h2

theorem rat_sq_ge_of_le (δ w a : Rat) (hw : δ ≤ w) : δ * (a * a) ≤ w * (a * a) := by
  have hdiff : 0 ≤ w - δ := (Rat.le_iff_sub_nonneg δ w).mp hw
  have hprod : 0 ≤ (w - δ) * (a * a) := Rat.mul_nonneg hdiff (rat_sq_nonneg a)
  have heq : (w - δ) * (a * a) = w * (a * a) - δ * (a * a) := by grind
  rw [heq] at hprod
  exact (Rat.le_iff_sub_nonneg (δ * (a * a)) (w * (a * a))).mpr hprod

def weightedSq : List Rat → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, y :: ys => w * (y * y) + weightedSq ws ys

theorem weighted_floor (δ : Rat) (ws ys : List Rat) (hlen : ws.length = ys.length)
    (hf : ∀ w ∈ ws, δ ≤ w) : δ * sqNorm ys ≤ weightedSq ws ys := by
  induction ws generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp [weightedSq, sqNorm_nil]
    | cons => simp at hlen
  | cons w ws ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : ws.length = ys.length := by simp only [List.length_cons] at hlen; omega
      have hw : δ ≤ w := hf w List.mem_cons_self
      have htail := ih ys hlen' (fun t ht => hf t (List.mem_cons_of_mem w ht))
      rw [sqNorm_cons]
      have hdist : δ * (y * y + sqNorm ys) = δ * (y * y) + δ * sqNorm ys := by grind
      rw [hdist]
      exact rat_add_le_add (rat_sq_ge_of_le δ w y hw) htail

theorem perturb_keeps_pos (q e δ nrm : Rat) (hq : δ * nrm ≤ q) (he : -(δ * nrm) < e) :
    0 < q + e := by
  have hlow : q + -(δ * nrm) < q + e := (Rat.add_lt_add_left).mpr he
  have hbase : 0 ≤ q + -(δ * nrm) := by
    have : 0 ≤ q - δ * nrm := (Rat.le_iff_sub_nonneg (δ * nrm) q).mp hq
    grind
  exact rat_lt_of_le_of_lt hbase hlow

theorem perturb_keeps_neg (q e δ nrm : Rat) (hq : q ≤ -(δ * nrm)) (he : e < δ * nrm) :
    q + e < 0 := by
  have hhigh : q + e < q + δ * nrm := (Rat.add_lt_add_left).mpr he
  have hbase : q + δ * nrm ≤ 0 := by
    have hsub : 0 ≤ -(δ * nrm) - q := (Rat.le_iff_sub_nonneg q (-(δ * nrm))).mp hq
    have heq : -(δ * nrm) - q = 0 - (q + δ * nrm) := by grind
    rw [heq] at hsub
    exact (Rat.le_iff_sub_nonneg (q + δ * nrm) 0).mpr hsub
  exact rat_lt_of_lt_of_le hhigh hbase

/-- A strict quadratic gap on a codimension-`b` kernel blocks every larger negative family. -/
theorem neg_index_le_defect
    (n b : Nat) (constraints : List (List Rat))
    (hcount : constraints.length = b)
    (hcLen : ∀ c ∈ constraints, c.length = n)
    (Q E : List Rat → Rat) (δ : Rat)
    (hQ0 : Q (zeros n) = 0) (hE0 : E (zeros n) = 0)
    (hcoer : ∀ x, x.length = n → (∀ c ∈ constraints, dot c x = 0) → Nonzero x →
        δ * sqNorm x ≤ Q x)
    (hE : ∀ x, x.length = n → Nonzero x → -(δ * sqNorm x) < E x)
    (gens : List (List Rat))
    (hg : ∀ g ∈ gens, g.length = n)
    (hm : b < gens.length) :
    ¬ (∀ coeff, coeff.length = gens.length → Nonzero coeff →
        Q (lincomb n gens coeff) + E (lincomb n gens coeff) < 0) := by
  let rows := constraints.map (fun c => pullForm c gens)
  have hrowlen : ∀ r ∈ rows, r.length = gens.length := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨c, _, rfl⟩
    simp [pullForm, List.length_map]
  have hfew : rows.length < gens.length := by
    simpa [rows, List.length_map, hcount] using hm
  obtain ⟨coeff, hclen, hcnz, hdot⟩ := exists_kernel gens.length rows hrowlen hfew
  let v := lincomb n gens coeff
  have hvlen : v.length = n := lincomb_length n gens coeff hg hclen
  have hker : ∀ c ∈ constraints, dot c v = 0 := by
    intro c hc
    have hpull : pullForm c gens ∈ rows := by
      simpa [rows] using
        (List.mem_map_of_mem hc : pullForm c gens ∈ constraints.map (fun c => pullForm c gens))
    have hzero := hdot _ hpull
    simpa [v, dot_lincomb n c gens coeff (hcLen c hc) hg hclen] using hzero
  intro hneg
  have hlt : Q v + E v < 0 := hneg coeff hclen hcnz
  cases hz : allZero v with
  | true =>
    have hv0 : v = zeros n := by simpa [hvlen] using eq_zeros_of_allZero v hz
    rw [hv0, hQ0, hE0, Rat.zero_add] at hlt
    exact absurd hlt Rat.lt_irrefl
  | false =>
    have hnz : Nonzero v := (nonzero_iff v).mpr hz
    have hq : δ * sqNorm v ≤ Q v := hcoer v hvlen hker hnz
    have he : -(δ * sqNorm v) < E v := hE v hvlen hnz
    exact rat_not_neg_of_nonneg (Rat.le_of_lt (perturb_keeps_pos (Q v) (E v) δ (sqNorm v) hq he)) hlt

/-- Vanishing more negative forms than the ambient dimension forbids a strictly negative image. -/
theorem not_strict_neg_of_excess
    (n : Nat) (negForms : List (List Rat)) (q : List Rat → Rat)
    (hwidth : ∀ f ∈ negForms, f.length = n)
    (hsign : ∀ x, x.length = n → (∀ f ∈ negForms, dot f x = 0) → 0 ≤ q x)
    (gens : List (List Rat)) (hg : ∀ g ∈ gens, g.length = n)
    (hm : negForms.length < gens.length) :
    ¬ (∀ coeff, coeff.length = gens.length → Nonzero coeff → q (lincomb n gens coeff) < 0) := by
  let rows := negForms.map (fun f => pullForm f gens)
  have hrowlen : ∀ r ∈ rows, r.length = gens.length := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨f, _, rfl⟩
    simp [pullForm, List.length_map]
  have hfew : rows.length < gens.length := by
    simpa [rows, List.length_map] using hm
  obtain ⟨coeff, hclen, hcnz, hdot⟩ := exists_kernel gens.length rows hrowlen hfew
  have hvanish : ∀ f ∈ negForms, dot f (lincomb n gens coeff) = 0 := by
    intro f hf
    have hpull : pullForm f gens ∈ rows := by
      simpa [rows] using
        (List.mem_map_of_mem hf : pullForm f gens ∈ negForms.map (fun f => pullForm f gens))
    have hzero := hdot _ hpull
    have hfLen : f.length = n := hwidth f hf
    simpa [dot_lincomb n f gens coeff hfLen hg hclen] using hzero
  have hv := lincomb_length n gens coeff hg hclen
  have hq : 0 ≤ q (lincomb n gens coeff) := hsign _ hv hvanish
  intro hneg
  exact rat_not_neg_of_nonneg hq (hneg coeff hclen hcnz)

theorem weightList_length {n : Nat} (t : ETree n) : (weightList t).length = n := by
  induction t with
  | one => simp [weightList]
  | bin a b c hdet =>
    by_cases ha : a ≠ 0
    · simp [weightList, dite_eq_left ha]
    · simp [weightList, dite_eq_right ha]
  | grow p hp coup hlen rest ih =>
    simp [weightList, List.length_cons, ih]

theorem linForms_length {n : Nat} (t : ETree n) : (linForms t).length = n := by
  induction t with
  | one => simp [linForms]
  | bin a b c hdet =>
    by_cases ha : a ≠ 0
    · simp [linForms, dite_eq_left ha]
    · simp [linForms, dite_eq_right ha]
  | grow p hp coup hlen rest ih =>
    simp [linForms, List.length_cons, List.length_map, ih]

theorem linForm_width {n : Nat} (t : ETree n) {f : List Rat} (hf : f ∈ linForms t) :
    f.length = n := by
  induction t generalizing f with
  | one p hp =>
    have hf' : f = [1] := by simpa [linForms] using hf
    simp [hf']
  | bin a b c hdet =>
    by_cases ha : a ≠ 0
    · have hf' : f = [1, b / a] ∨ f = [0, 1] := by simpa [linForms, dite_eq_left ha] using hf
      rcases hf' with rfl | rfl <;> rfl
    · have hf' : f = [1, c / (2 * b) + 1] ∨ f = [1, c / (2 * b) - 1] := by
        simpa [linForms, dite_eq_right ha] using hf
      rcases hf' with rfl | rfl <;> rfl
  | grow p hp coup hlen rest ih =>
    have hf' :
        f = (1 : Rat) :: vsmul (1 / p) coup ∨
          ∃ g, g ∈ linForms rest ∧ (0 : Rat) :: g = f := by
      simpa [linForms] using hf
    rcases hf' with rfl | ⟨g, hg, hg0⟩
    · simp [vsmul_length, hlen]
    · simp [hg0.symm, List.length_cons, ih hg]

theorem weights_nonzero {n : Nat} (t : ETree n) {w : Rat} (hw : w ∈ weightList t) : w ≠ 0 := by
  induction t with
  | one p hp =>
    have hw' : w = p := by simpa [weightList] using hw
    simpa [hw'] using hp
  | bin a b c hdet =>
    by_cases ha : a ≠ 0
    · have hw' : w = a ∨ w = (a * c - b * b) / a := by
        simpa [weightList, dite_eq_left ha] using hw
      rcases hw' with rfl | rfl
      · exact ha
      · exact schur_ne_zero ha hdet
    · have ha0 : a = 0 := by simpa using ha
      have hb : b ≠ 0 := offdiag_ne_zero_of_zero_pivot ha0 hdet
      have hw' : w = b / 2 ∨ w = -(b / 2) := by simpa [weightList, dite_eq_right ha] using hw
      rcases hw' with rfl | rfl
      · exact half_ne_zero hb
      · exact neg_half_ne_zero hb
  | grow p hp coup hlen rest ih =>
    have hw' : w = p ∨ w ∈ weightList rest := by simpa [weightList] using hw
    rcases hw' with rfl | hw
    · exact hp
    · exact ih hw

theorem nPos_eq_countPos {n : Nat} (t : ETree n) : nPos t = countPos (weightList t) := by
  induction t with
  | one p hp =>
    simp [nPos, weightList, countPos]
  | bin a b c hdet =>
    by_cases ha : a ≠ 0
    · simp [nPos, weightList, countPos, dite_eq_left ha]
    · have ha0 : a = 0 := by simpa using ha
      have hb : b ≠ 0 := offdiag_ne_zero_of_zero_pivot ha0 hdet
      rcases pivot_pos_or_neg b hb with hbpos | hbneg
      · have hp2 : 0 < b / 2 := div_two_pos hbpos
        have hn2 : -(b / 2) < 0 := neg_div_two_neg_of_pos hbpos
        have hnot : ¬ 0 < -(b / 2) :=
          (Rat.not_lt (a := 0) (b := -(b / 2))).mpr (Rat.le_of_lt hn2)
        simp [nPos, weightList, countPos, dite_eq_right ha, ite_eq_left hp2, ite_eq_right hnot]
      · have hn2 : b / 2 < 0 := div_two_neg hbneg
        have hp2 : 0 < -(b / 2) := neg_div_two_pos_of_neg hbneg
        have hnot : ¬ 0 < b / 2 := (Rat.not_lt (a := 0) (b := b / 2)).mpr (Rat.le_of_lt hn2)
        simp [nPos, weightList, countPos, dite_eq_right ha, ite_eq_right hnot, ite_eq_left hp2]
  | grow p hp coup hlen rest ih =>
    simp [nPos, weightList, countPos, ih]

theorem nNeg_eq_countNeg {n : Nat} (t : ETree n) : nNeg t = countNeg (weightList t) := by
  induction t with
  | one p hp =>
    simp [nNeg, weightList, countNeg]
  | bin a b c hdet =>
    by_cases ha : a ≠ 0
    · simp [nNeg, weightList, countNeg, dite_eq_left ha]
    · have ha0 : a = 0 := by simpa using ha
      have hb : b ≠ 0 := offdiag_ne_zero_of_zero_pivot ha0 hdet
      rcases pivot_pos_or_neg b hb with hbpos | hbneg
      · have hp2 : 0 < b / 2 := div_two_pos hbpos
        have hn2 : -(b / 2) < 0 := neg_div_two_neg_of_pos hbpos
        have hnot : ¬ b / 2 < 0 := rat_not_neg_of_nonneg (Rat.le_of_lt hp2)
        simp [nNeg, weightList, countNeg, dite_eq_right ha, ite_eq_right hnot, ite_eq_left hn2]
      · have hn2 : b / 2 < 0 := div_two_neg hbneg
        have hp2 : 0 < -(b / 2) := neg_div_two_pos_of_neg hbneg
        have hnot : ¬ -(b / 2) < 0 := rat_not_neg_of_nonneg (Rat.le_of_lt hp2)
        simp [nNeg, weightList, countNeg, dite_eq_right ha, ite_eq_left hn2, ite_eq_right hnot]
  | grow p hp coup hlen rest ih =>
    simp [nNeg, weightList, countNeg, ih]

theorem evalForms_pad0 (ws : List Rat) (fs : List (List Rat)) (a : Rat) (xs : List Rat) :
    evalForms ws (fs.map (fun f => (0 : Rat) :: f)) (a :: xs) = evalForms ws fs xs := by
  induction ws generalizing fs with
  | nil => rfl
  | cons w ws ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      simp only [List.map_cons, evalForms, dot_pad0, ih]

/-- Nonzero pivot elimination writes `Q` as an exact weighted sum of squares. -/
theorem sumSq_eq_evalForms {n : Nat} (t : ETree n) :
    ∀ x, x.length = n → sumSq t x = evalForms (weightList t) (linForms t) x := by
  induction t with
  | one p hp =>
    intro x hx
    cases x with
    | nil => simp at hx
    | cons x0 xs =>
      have hxs : xs.length = 0 := by simp only [List.length_cons] at hx; omega
      cases xs with
      | cons => simp at hxs
      | nil =>
        simp [sumSq, weightList, linForms, evalForms, dot_cons, dot_nil_right, List.headD,
          Rat.one_mul, Rat.add_zero]
  | bin a b c hdet =>
    intro x hx
    cases x with
    | nil => simp at hx
    | cons x0 xs =>
      cases xs with
      | nil => simp at hx
      | cons y0 ys =>
        have hys : ys.length = 0 := by simp only [List.length_cons] at hx; omega
        cases ys with
        | cons => simp at hys
        | nil =>
          by_cases ha : a ≠ 0
          · simp only [sumSq, weightList, linForms, evalForms, dot_cons, dot_nil_right,
              List.headD, List.tail, Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero,
              dite_eq_left ha]
          · simp only [sumSq, weightList, linForms, evalForms, dot_cons, dot_nil_right,
              List.headD, List.tail, Rat.one_mul, Rat.add_zero, dite_eq_right ha]
  | @grow m p hp coup hlen rest ih =>
    intro x hx
    cases x with
    | nil => simp at hx
    | cons x0 xs =>
      have hxs : xs.length = m := by simp only [List.length_cons] at hx; omega
      simp only [sumSq, weightList, linForms, evalForms, List.headD, List.tail]
      rw [dot_completed_form p coup xs x0 hp (hlen.trans hxs.symm),
        evalForms_pad0 (weightList rest) (linForms rest) x0 xs, ih xs hxs]

theorem qTree_eq_evalForms {n : Nat} (t : ETree n) (x : List Rat) (hx : x.length = n) :
    qTree t x = evalForms (weightList t) (linForms t) x := by
  rw [qTree_eq_sumSq, sumSq_eq_evalForms t x hx]

/-! ### Concrete signed trees -/

theorem rat_one_pos : (0 : Rat) < 1 := by decide

theorem rat_three_pos : (0 : Rat) < 3 := by decide

theorem rat_four_pos : (0 : Rat) < 4 := by decide

theorem rat_one_ne_zero : (1 : Rat) ≠ 0 := (Rat.ne_of_lt rat_one_pos).symm

theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := (Rat.ne_of_lt rat_two_pos).symm

theorem rat_three_ne_zero : (3 : Rat) ≠ 0 := (Rat.ne_of_lt rat_three_pos).symm

theorem rat_four_ne_zero : (4 : Rat) ≠ 0 := (Rat.ne_of_lt rat_four_pos).symm

theorem rat_neg_ne_zero {a : Rat} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h
  exact ha (by grind)

theorem rat_neg_two_neg : (-2 : Rat) < 0 := by
  simpa using Rat.neg_lt_neg rat_two_pos

theorem rat_neg_four_neg : (-4 : Rat) < 0 := by
  simpa using Rat.neg_lt_neg rat_four_pos

theorem hyp_det : (0 : Rat) * 0 - 1 * 1 ≠ 0 := by
  intro h
  have heq : (0 : Rat) * 0 - 1 * 1 = -1 := by grind
  exact rat_neg_ne_zero rat_one_ne_zero (heq ▸ h)

theorem tri_det : (0 : Rat) * 1 - 1 * 1 ≠ 0 := by
  intro h
  have heq : (0 : Rat) * 1 - 1 * 1 = -1 := by grind
  exact rat_neg_ne_zero rat_one_ne_zero (heq ▸ h)

theorem branch_det : (-2 : Rat) * (-2) - (-1) * (-1) ≠ 0 := by
  intro h
  have heq : (-2 : Rat) * (-2) - (-1) * (-1) = 3 := by grind
  exact rat_three_ne_zero (heq ▸ h)

def hypLeaf : ETree 2 := ETree.bin 0 1 0 hyp_det

def triTree : ETree 3 :=
  ETree.grow 1 rat_one_ne_zero [1, 0] rfl (ETree.bin 0 1 1 tri_det)

def branchTree : ETree 3 :=
  ETree.grow 1 rat_one_ne_zero [1, 1] rfl (ETree.bin (-2) (-1) (-2) branch_det)

def diagTree : ETree 3 :=
  ETree.grow 2 rat_two_ne_zero (zeros 2) (zeros_length 2)
    (ETree.grow 3 rat_three_ne_zero [0] rfl (ETree.one (-4) (rat_neg_ne_zero rat_four_ne_zero)))

theorem hyp_inertia : nPos hypLeaf = 1 ∧ nNeg hypLeaf = 1 := by
  simp [hypLeaf, nPos, nNeg]

theorem tri_inertia : nPos triTree = 2 ∧ nNeg triTree = 1 := by
  have h1 : (0 : Rat) < 1 := rat_one_pos
  have hnot : ¬ (1 : Rat) < 0 := rat_not_neg_of_nonneg (Rat.le_of_lt h1)
  simp [triTree, nPos, nNeg, ite_eq_left h1, ite_eq_right hnot]

theorem branch_schur_neg :
    ((-2 : Rat) * (-2) - (-1) * (-1)) / (-2) < 0 := by
  have heq : (-2 : Rat) * (-2) - (-1) * (-1) = 3 := by grind
  rw [heq]
  exact div_neg_of_pos_of_neg rat_three_pos rat_neg_two_neg

theorem branch_inertia : nPos branchTree = 1 ∧ nNeg branchTree = 2 := by
  have hane : (-2 : Rat) ≠ 0 := rat_neg_ne_zero rat_two_ne_zero
  have ha : (-2 : Rat) < 0 := rat_neg_two_neg
  have hna : ¬ 0 < (-2 : Rat) := (Rat.not_lt (a := 0) (b := -2)).mpr (Rat.le_of_lt ha)
  have hsch : ((-2 : Rat) * (-2) - (-1) * (-1)) / (-2) < 0 := branch_schur_neg
  have hns : ¬ 0 < ((-2 : Rat) * (-2) - (-1) * (-1)) / (-2) :=
    (Rat.not_lt (a := 0) (b := ((-2 : Rat) * (-2) - (-1) * (-1)) / (-2))).mpr
      (Rat.le_of_lt hsch)
  have hp : (0 : Rat) < 1 := rat_one_pos
  have hnp : ¬ (1 : Rat) < 0 := rat_not_neg_of_nonneg (Rat.le_of_lt hp)
  simp [branchTree, nPos, nNeg, dite_eq_left hane, ite_eq_left ha, ite_eq_right hna, ite_eq_left hsch, ite_eq_right hns,
    ite_eq_left hp, ite_eq_right hnp]

theorem diag_inertia : nPos diagTree = 2 ∧ nNeg diagTree = 1 := by
  have h2 : (0 : Rat) < 2 := rat_two_pos
  have h3 : (0 : Rat) < 3 := rat_three_pos
  have h4 : (-4 : Rat) < 0 := rat_neg_four_neg
  have hn2 : ¬ (2 : Rat) < 0 := rat_not_neg_of_nonneg (Rat.le_of_lt h2)
  have hn3 : ¬ (3 : Rat) < 0 := rat_not_neg_of_nonneg (Rat.le_of_lt h3)
  have hn4 : ¬ 0 < (-4 : Rat) := (Rat.not_lt (a := 0) (b := -4)).mpr (Rat.le_of_lt h4)
  simp [diagTree, nPos, nNeg, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4]

theorem tri_split_at_basis :
    qTree triTree [1, 0, 0] = 1 ∧ qTree triTree [0, 1, 0] = 1 ∧ qTree triTree [0, 0, 1] = 1 := by
  refine And.intro ?_ (And.intro ?_ ?_)
  all_goals
    simp [triTree, qTree, dot, List.headD, List.tail]
    grind

theorem branch_value : qTree branchTree [1, 1, 1] = 3 := by
  simp [branchTree, qTree, dot, List.headD, List.tail]
  grind

theorem diag_q_explicit (x y z : Rat) :
    qTree diagTree [x, y, z] = 2 * x * x + 3 * y * y + (-4) * z * z := by
  simp [diagTree, qTree, dot, zeros, List.headD, List.tail]
  grind

def diagQ (v : List Rat) : Rat :=
  2 * v.headD 0 * v.headD 0 + 3 * v.tail.headD 0 * v.tail.headD 0 +
    (-4) * v.tail.tail.headD 0 * v.tail.tail.headD 0

theorem diagQ_eq_tree (x y z : Rat) : qTree diagTree [x, y, z] = diagQ [x, y, z] := by
  rw [diag_q_explicit]
  simp [diagQ, List.headD, List.tail]

theorem diag_coercive_on_complement (x y : Rat) :
    (2 : Rat) * (x * x + y * y) ≤ 2 * x * x + 3 * y * y := by
  have h : (0 : Rat) ≤ y * y := rat_sq_nonneg y
  have hmul : (0 : Rat) ≤ 1 * (y * y) := Rat.mul_nonneg (Rat.le_of_lt rat_one_pos) h
  grind

theorem diag_shift_preserves_plane (x y e : Rat) (hne : -(2 * (x * x + y * y)) < e)
    (hδ : (2 : Rat) * (x * x + y * y) ≤ 2 * x * x + 3 * y * y) :
    0 < 2 * x * x + 3 * y * y + e :=
  perturb_keeps_pos (2 * x * x + 3 * y * y) e 2 (x * x + y * y) hδ hne

theorem rat_neg_nonpos {a : Rat} (ha : 0 ≤ a) : -a ≤ 0 := by
  simpa using Rat.neg_le_neg ha

theorem diagQ_nonpos_of_xy_zero (v : List Rat) (hv : v.length = 3)
    (hx : dot [1, 0, 0] v = 0) (hy : dot [0, 1, 0] v = 0) : diagQ v ≤ 0 := by
  cases v with
  | nil => simp at hv
  | cons x xs =>
    cases xs with
    | nil => simp at hv
    | cons y ys =>
      cases ys with
      | nil => simp at hv
      | cons z zs =>
        cases zs with
        | cons => simp at hv
        | nil =>
          simp [dot_cons, dot_nil_right, diagQ, List.headD, List.tail, Rat.one_mul, Rat.zero_mul,
            Rat.zero_add, Rat.add_zero] at hx hy ⊢
          rw [hx, hy]
          simp [Rat.mul_zero, Rat.zero_add, Rat.add_zero]
          have hsq : 0 ≤ z * z := rat_sq_nonneg z
          have h4 : 0 ≤ (4 : Rat) * (z * z) := Rat.mul_nonneg (Rat.le_of_lt rat_four_pos) hsq
          have hassoc : -4 * z * z = (-4) * (z * z) := by grind
          have heq : (-4) * (z * z) = -((4 : Rat) * (z * z)) := by grind
          rw [hassoc, heq]
          exact rat_neg_nonpos h4

theorem diagQ_nonneg_of_z_zero (v : List Rat) (hv : v.length = 3)
    (hz : dot [0, 0, 1] v = 0) : 0 ≤ diagQ v := by
  cases v with
  | nil => simp at hv
  | cons x xs =>
    cases xs with
    | nil => simp at hv
    | cons y ys =>
      cases ys with
      | nil => simp at hv
      | cons z zs =>
        cases zs with
        | cons => simp at hv
        | nil =>
          simp [dot_cons, dot_nil_right, diagQ, List.headD, List.tail, Rat.one_mul, Rat.zero_mul,
            Rat.zero_add, Rat.add_zero] at hz ⊢
          rw [hz]
          simp [Rat.mul_zero, Rat.add_zero]
          have hx : 0 ≤ (2 : Rat) * (x * x) := Rat.mul_nonneg (Rat.le_of_lt rat_two_pos) (rat_sq_nonneg x)
          have hy : 0 ≤ (3 : Rat) * (y * y) := Rat.mul_nonneg (Rat.le_of_lt rat_three_pos) (rat_sq_nonneg y)
          have hsum : 0 ≤ (2 : Rat) * (x * x) + (3 : Rat) * (y * y) := Rat.add_nonneg hx hy
          have hassoc : 2 * x * x + 3 * y * y = (2 : Rat) * (x * x) + 3 * (y * y) := by grind
          rw [hassoc]
          exact hsum

theorem diag_coercive_kernel (v : List Rat) (hv : v.length = 3)
    (hz : dot [0, 0, 1] v = 0) : (2 : Rat) * sqNorm v ≤ diagQ v := by
  cases v with
  | nil => simp at hv
  | cons x xs =>
    cases xs with
    | nil => simp at hv
    | cons y ys =>
      cases ys with
      | nil => simp at hv
      | cons z zs =>
        cases zs with
        | cons => simp at hv
        | nil =>
          simp [dot_cons, dot_nil_right, sqNorm_cons, sqNorm_nil, diagQ, List.headD, List.tail,
            Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero] at hz ⊢
          rw [hz]
          simp only [Rat.mul_zero, Rat.add_zero]
          exact diag_coercive_on_complement x y

theorem diag_pos_form_width :
    ∀ f ∈ ([[1, 0, 0], [0, 1, 0]] : List (List Rat)), f.length = 3 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · rfl
  · rcases List.mem_cons.mp hf with rfl | hf
    · rfl
    · simp at hf

theorem diag_positive_index_le_two (gens : List (List Rat))
    (hg : ∀ g ∈ gens, g.length = 3) (hm : 2 < gens.length) :
    ¬ (∀ coeff, coeff.length = gens.length → Nonzero coeff →
        0 < diagQ (lincomb 3 gens coeff)) := by
  refine not_strict_pos_of_excess 3 [[1, 0, 0], [0, 1, 0]] diagQ diag_pos_form_width ?_ gens hg hm
  intro v hv hvanish
  exact diagQ_nonpos_of_xy_zero v hv
    (hvanish [1, 0, 0] List.mem_cons_self)
    (hvanish [0, 1, 0] (List.mem_cons_of_mem _ List.mem_cons_self))

theorem diag_neg_form_width :
    ∀ f ∈ ([[0, 0, 1]] : List (List Rat)), f.length = 3 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · rfl
  · simp at hf

theorem diag_negative_index_le_one (gens : List (List Rat))
    (hg : ∀ g ∈ gens, g.length = 3) (hm : 1 < gens.length) :
    ¬ (∀ coeff, coeff.length = gens.length → Nonzero coeff →
        diagQ (lincomb 3 gens coeff) < 0) := by
  refine not_strict_neg_of_excess 3 [[0, 0, 1]] diagQ diag_neg_form_width ?_ gens hg hm
  intro v hv hvanish
  exact diagQ_nonneg_of_z_zero v hv (hvanish [0, 0, 1] List.mem_cons_self)

theorem diagQ_zero_origin : diagQ (zeros 3) = 0 := by
  simp [diagQ, zeros, List.headD, List.tail, Rat.mul_zero, Rat.zero_add]

theorem diag_perturbed_neg_index_le_one (E : List Rat → Rat)
    (hE0 : E (zeros 3) = 0)
    (hE : ∀ x, x.length = 3 → Nonzero x → -(2 * sqNorm x) < E x)
    (gens : List (List Rat))
    (hg : ∀ g ∈ gens, g.length = 3)
    (hm : 1 < gens.length) :
    ¬ (∀ coeff, coeff.length = gens.length → Nonzero coeff →
        diagQ (lincomb 3 gens coeff) + E (lincomb 3 gens coeff) < 0) := by
  refine neg_index_le_defect 3 1 [[0, 0, 1]] rfl diag_neg_form_width diagQ E 2
    diagQ_zero_origin hE0 ?_ hE gens hg hm
  intro x hx hker hnz
  exact diag_coercive_kernel x hx (hker [0, 0, 1] List.mem_cons_self)

end SignedTreeInertia
