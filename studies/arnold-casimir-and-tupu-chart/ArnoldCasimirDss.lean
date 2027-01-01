import Init

/-!
Arnold energy-Casimir algebraic core over the exact rational field `Q = Rat`.

Pure `Init`. Includes general algebraic identities and concrete/scalar checks:
skew Lie-Poisson conservation and Casimir invariance; LDL positivity and
Schur congruence and positivity in dimensions 2, 3, and 4; selected coordinate checks for ambient and fiber signs; dissipative Lyapunov decrease on a
preserved fiber; and the Krechetnikov-Marsden Routh-Hurwitz sign flip.
-/

namespace ArnoldCasimirDss

abbrev Q := Rat

/-! ## Order toolkit -/

theorem q_zero_lt_one : (0 : Q) < 1 := by
  rw [Rat.lt_iff]
  decide

theorem q_lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  apply Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt hab) hbc)
  intro hac
  subst hac
  exact (Rat.ne_of_lt hab) (Rat.le_antisymm (Rat.le_of_lt hab) hbc)

theorem q_lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  apply Rat.lt_of_le_of_ne (Rat.le_trans hab (Rat.le_of_lt hbc))
  intro hac
  subst hac
  exact (Rat.ne_of_lt hbc) (Rat.le_antisymm (Rat.le_of_lt hbc) hab)

theorem q_lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  q_lt_of_lt_of_le hab (Rat.le_of_lt hbc)

theorem q_le_add_right {a b : Q} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := (Rat.add_le_add_left (c := a) (a := (0 : Q)) (b := b)).mpr hb
  rw [Rat.add_zero] at h
  exact h

theorem q_add_pos_of_pos_of_nonneg {a b : Q} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b :=
  q_lt_of_lt_of_le ha (q_le_add_right (a := a) hb)

theorem q_zero_lt_two : (0 : Q) < 2 := by
  rw [Rat.lt_iff]
  decide

theorem q_two_ne_zero : (2 : Q) ≠ 0 :=
  (Rat.ne_of_lt q_zero_lt_two).symm

theorem q_zero_lt_four : (0 : Q) < 4 := by
  rw [Rat.lt_iff]
  decide

theorem q_add_pos_of_pos_of_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  q_add_pos_of_pos_of_nonneg ha (Rat.le_of_lt hb)

theorem q_add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  Rat.le_trans ha (q_le_add_right (a := a) hb)

theorem q_add_nonneg_eq_zero {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hle : a ≤ a + b := q_le_add_right (a := a) hb
  rw [h] at hle
  have ha0 : a = 0 := Rat.le_antisymm hle ha
  refine ⟨ha0, ?_⟩
  rw [ha0, Rat.zero_add] at h
  exact h

theorem q_sum3_nonneg_eq_zero {a b c : Q}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hab : 0 ≤ a + b := q_add_nonneg ha hb
  have hle : a + b ≤ a + b + c := q_le_add_right (a := a + b) hc
  rw [h] at hle
  have hab0 : a + b = 0 := Rat.le_antisymm hle hab
  have hpair := q_add_nonneg_eq_zero ha hb hab0
  refine ⟨hpair.1, hpair.2, ?_⟩
  rw [hpair.1, hpair.2] at h
  grind

theorem q_sq_eq_zero {t : Q} (h : t * t = 0) : t = 0 := by
  rcases (Rat.mul_eq_zero).mp h with h1 | h1
  · exact h1
  · exact h1

theorem q_one_ne_zero : (1 : Q) ≠ 0 :=
  (Rat.ne_of_lt q_zero_lt_one).symm

theorem q_mul_neg_of_pos_of_neg {a b : Q} (ha : 0 < a) (hb : b < 0) : a * b < 0 :=
  (Rat.mul_neg_iff_of_pos_left ha).mpr hb

theorem q_mul_neg_of_neg_of_pos {a b : Q} (ha : a < 0) (hb : 0 < b) : a * b < 0 :=
  (Rat.mul_neg_iff_of_pos_right hb).mpr ha

theorem q_neg_le_of_add_nonneg {a b : Q} (h : 0 ≤ a + b) : -a ≤ b := by
  rw [Rat.le_iff_sub_nonneg]
  have heq : b - -a = a + b := by grind
  rw [heq]
  exact h

theorem q_add_pos_of_nonneg_of_pos {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h := q_add_pos_of_pos_of_nonneg hb ha
  rw [Rat.add_comm] at h
  exact h

theorem q_add_le_add_left {a b c : Q} (h : a ≤ b) : c + a ≤ c + b :=
  (Rat.add_le_add_left).mpr h

theorem q_add_le_add_right {a b c : Q} (h : a ≤ b) : a + c ≤ b + c :=
  (Rat.add_le_add_right).mpr h

theorem q_add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (q_add_le_add_right h1) (q_add_le_add_left h2)

theorem q_sq_nonneg (t : Q) : 0 ≤ t * t := by
  rcases Rat.nonneg_total t with ht | ht
  · exact Rat.mul_nonneg ht ht
  · have h := Rat.mul_nonneg ht ht
    have heq : (-t) * (-t) = t * t := by grind
    rwa [heq] at h

theorem q_sq_pos (t : Q) (ht : t ≠ 0) : 0 < t * t := by
  apply Rat.lt_of_le_of_ne (q_sq_nonneg t)
  intro hz
  rcases (Rat.mul_eq_zero).mp hz.symm with h1 | h1
  · exact ht h1
  · exact ht h1

theorem q_ne_of_pos {a : Q} (ha : 0 < a) : a ≠ 0 :=
  (Rat.ne_of_lt ha).symm

theorem q_mul_eq_zero_of_pos {a b : Q} (ha : 0 < a) (h : a * b = 0) : b = 0 := by
  rcases (Rat.mul_eq_zero).mp h with h1 | h1
  · exact absurd h1 (q_ne_of_pos ha)
  · exact h1

theorem q_ne_of_neg {a : Q} (ha : a < 0) : a ≠ 0 :=
  Rat.ne_of_lt ha

theorem q_mul_left_cancel {c a b : Q} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h0 : c * (a - b) = 0 := by grind
  rcases (Rat.mul_eq_zero).mp h0 with hz | hz
  · exact absurd hz hc
  · grind

theorem q_pos_of_mul_pos_left {a b : Q} (ha : 0 < a) (h : 0 < a * b) : 0 < b :=
  (Rat.mul_pos_iff_of_pos_left ha).mp h

theorem q_neg_lt_neg_zero {a : Q} (ha : 0 < a) : -a < 0 := by
  have h := Rat.neg_lt_neg ha
  rw [Rat.neg_zero] at h
  exact h

theorem q_pos_of_neg_neg {a : Q} (ha : a < 0) : 0 < -a := by
  have h := Rat.neg_lt_neg ha
  rw [Rat.neg_zero] at h
  exact h

theorem q_nonneg_of_nonpos {a : Q} (ha : a ≤ 0) : 0 ≤ -a := by
  have h := Rat.neg_le_neg ha
  rw [Rat.neg_zero] at h
  exact h

theorem q_mul_le_mul_of_nonpos_left {a b c : Q} (h : a ≤ b) (hc : c ≤ 0) :
    c * b ≤ c * a := by
  have hmul := Rat.mul_le_mul_of_nonneg_left h (q_nonneg_of_nonpos hc)
  have h1 : (-c) * a = -(c * a) := by grind
  have h2 : (-c) * b = -(c * b) := by grind
  have h3 : -(c * a) ≤ -(c * b) := by rwa [h1, h2] at hmul
  have h4 := Rat.neg_le_neg h3
  rw [Rat.neg_neg, Rat.neg_neg] at h4
  exact h4

theorem q_nonpos_of_nonneg {a : Q} (ha : 0 ≤ a) : -a ≤ 0 := by
  have h := Rat.neg_le_neg ha
  rw [Rat.neg_zero] at h
  exact h

theorem q_mul_pos_of_neg_of_neg {a b : Q} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have ha0 : 0 < -a := q_pos_of_neg_neg ha
  have hb0 : 0 < -b := q_pos_of_neg_neg hb
  have h := Rat.mul_pos ha0 hb0
  have heq : (-a) * (-b) = a * b := by grind
  rwa [heq] at h

theorem q_mul_nonpos_of_nonpos_of_nonneg {a b : Q} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg (q_nonneg_of_nonpos ha) hb
  have heq : (-a) * b = -(a * b) := by grind
  have h0 : 0 ≤ -(a * b) := by rwa [heq] at h
  have h1 := Rat.neg_le_neg h0
  rw [Rat.neg_neg, Rat.neg_zero] at h1
  exact h1

theorem q_le_of_sub_le_zero {a b : Q} (h : a - b ≤ 0) : a ≤ b := by
  rw [Rat.le_iff_sub_nonneg]
  have heq : b - a = -(a - b) := by grind
  rw [heq]
  exact q_nonneg_of_nonpos h

theorem q_add_neg_of_neg_of_nonpos {a b : Q} (ha : a < 0) (hb : b ≤ 0) : a + b < 0 := by
  have hle : a + b ≤ a + 0 := q_add_le_add_left hb
  rw [Rat.add_zero] at hle
  exact q_lt_of_le_of_lt hle ha

theorem q_div_neg_of_neg_of_pos {a b : Q} (ha : a < 0) (hb : 0 < b) : a / b < 0 := by
  rw [Rat.div_def]
  exact (Rat.mul_neg_iff_of_pos_right ((Rat.inv_pos).mpr hb)).mpr ha

theorem q_div_nonpos_of_nonpos_of_pos {a b : Q} (ha : a ≤ 0) (hb : 0 < b) : a / b ≤ 0 := by
  rw [Rat.div_def]
  exact q_mul_nonpos_of_nonpos_of_nonneg ha (Rat.le_of_lt ((Rat.inv_pos).mpr hb))

theorem q_div_pos_of_pos_of_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha ((Rat.inv_pos).mpr hb)

/-! Pivot sign counts. Inertia is the triple of these counts on an LDL diagonal. -/

def npos (d : Q) : Nat := if 0 < d then 1 else 0
def nzero (d : Q) : Nat := if d = 0 then 1 else 0
def nneg (d : Q) : Nat := if d < 0 then 1 else 0

theorem npos_of_pos {d : Q} (h : 0 < d) : npos d = 1 := by
  unfold npos
  simp [h]

theorem npos_of_not_pos {d : Q} (h : ¬ 0 < d) : npos d = 0 := by
  unfold npos
  simp [h]

theorem nneg_of_neg {d : Q} (h : d < 0) : nneg d = 1 := by
  unfold nneg
  simp [h]

theorem nneg_of_not_neg {d : Q} (h : ¬ d < 0) : nneg d = 0 := by
  unfold nneg
  simp [h]

theorem nzero_of_eq {d : Q} (h : d = 0) : nzero d = 1 := by
  unfold nzero
  simp [h]

theorem nzero_of_ne {d : Q} (h : d ≠ 0) : nzero d = 0 := by
  unfold nzero
  simp [h]

theorem nneg_of_pos {d : Q} (h : 0 < d) : nneg d = 0 := by
  apply nneg_of_not_neg
  intro hlt
  exact Rat.lt_irrefl (q_lt_trans h hlt)

theorem nzero_of_pos {d : Q} (h : 0 < d) : nzero d = 0 :=
  nzero_of_ne (q_ne_of_pos h)

theorem npos_of_neg {d : Q} (h : d < 0) : npos d = 0 := by
  apply npos_of_not_pos
  intro hlt
  exact Rat.lt_irrefl (q_lt_trans hlt h)

theorem nzero_of_neg {d : Q} (h : d < 0) : nzero d = 0 :=
  nzero_of_ne (q_ne_of_neg h)

theorem inertia_opposite_one (d1 d2 : Q) (h1 : 0 < d1) (h2 : d2 < 0) :
    npos d1 + npos d2 = 1 ∧ nzero d1 + nzero d2 = 0 ∧ nneg d1 + nneg d2 = 1 := by
  rw [npos_of_pos h1, npos_of_neg h2, nzero_of_pos h1, nzero_of_neg h2,
    nneg_of_pos h1, nneg_of_neg h2]
  constructor
  · rfl
  · constructor
    · rfl
    · rfl

theorem inertia_positive_two (d1 d2 : Q) (h1 : 0 < d1) (h2 : 0 < d2) :
    npos d1 + npos d2 = 2 ∧ nzero d1 + nzero d2 = 0 ∧ nneg d1 + nneg d2 = 0 := by
  rw [npos_of_pos h1, npos_of_pos h2, nzero_of_pos h1, nzero_of_pos h2,
    nneg_of_pos h1, nneg_of_pos h2]
  constructor
  · rfl
  · constructor
    · rfl
    · rfl

/-! ## Finite sums, skew brackets, gradients -/

def ssum : (n : Nat) → (Fin n → Q) → Q
  | 0, _ => 0
  | n + 1, f => f 0 + ssum n (fun i => f i.succ)

@[simp] theorem ssum_zero_eq (f : Fin 0 → Q) : ssum 0 f = 0 := rfl

@[simp] theorem ssum_succ_eq (n : Nat) (f : Fin (n + 1) → Q) :
    ssum (n + 1) f = f 0 + ssum n (fun i => f i.succ) := rfl

theorem ssum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    ssum n f = ssum n g := by
  induction n with
  | zero => rw [ssum_zero_eq, ssum_zero_eq]
  | succ n ih =>
    rw [ssum_succ_eq, ssum_succ_eq]
    rw [h 0]
    exact congrArg (fun t => g 0 + t) (ih (fun i => h i.succ))

theorem ssum_add (n : Nat) (f g : Fin n → Q) :
    ssum n (fun i => f i + g i) = ssum n f + ssum n g := by
  induction n with
  | zero =>
    rw [ssum_zero_eq, ssum_zero_eq, ssum_zero_eq]
    grind
  | succ n ih =>
    rw [ssum_succ_eq, ssum_succ_eq, ssum_succ_eq, ih]
    grind

theorem ssum_neg (n : Nat) (f : Fin n → Q) :
    ssum n (fun i => - f i) = - ssum n f := by
  induction n with
  | zero =>
    rw [ssum_zero_eq, ssum_zero_eq]
    grind
  | succ n ih =>
    rw [ssum_succ_eq, ssum_succ_eq, ih]
    grind

theorem ssum_of_zero (n : Nat) : ssum n (fun _ : Fin n => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ssum_succ_eq, ih]
    grind

theorem mul_ssum (n : Nat) (c : Q) (f : Fin n → Q) :
    ssum n (fun i => c * f i) = c * ssum n f := by
  induction n with
  | zero =>
    rw [ssum_zero_eq, ssum_zero_eq]
    grind
  | succ n ih =>
    rw [ssum_succ_eq, ssum_succ_eq, ih]
    grind

theorem ssum_mul (n : Nat) (f : Fin n → Q) (c : Q) :
    ssum n (fun i => f i * c) = ssum n f * c := by
  induction n with
  | zero =>
    rw [ssum_zero_eq, ssum_zero_eq]
    grind
  | succ n ih =>
    rw [ssum_succ_eq, ssum_succ_eq, ih]
    grind

theorem expand_double (n : Nat) (s : Fin (n + 1) → Fin (n + 1) → Q) :
    ssum (n + 1) (fun i => ssum (n + 1) (fun j => s i j)) =
      s 0 0 + ssum n (fun j => s 0 j.succ) + ssum n (fun i => s i.succ 0)
        + ssum n (fun i => ssum n (fun j => s i.succ j.succ)) := by
  rw [ssum_succ_eq]
  rw [ssum_succ_eq (f := fun j => s 0 j)]
  have htail :
      ssum n (fun i => ssum (n + 1) (fun j => s i.succ j)) =
        ssum n (fun i => s i.succ 0 + ssum n (fun j => s i.succ j.succ)) := by
    apply ssum_congr
    intro i
    rw [ssum_succ_eq]
  rw [htail, ssum_add]
  grind

theorem sum_swap_args (n : Nat) (s : Fin n → Fin n → Q) :
    ssum n (fun i => ssum n (fun j => s i j)) =
      ssum n (fun i => ssum n (fun j => s j i)) := by
  induction n with
  | zero => rw [ssum_zero_eq, ssum_zero_eq]
  | succ n ih =>
    rw [expand_double (s := s)]
    rw [expand_double (s := fun i j => s j i)]
    rw [ih (fun i j => s i.succ j.succ)]
    grind

def mv (n : Nat) (M : Fin n → Fin n → Q) (v : Fin n → Q) : Fin n → Q :=
  fun i => ssum n (fun j => M i j * v j)

def dot (n : Nat) (u v : Fin n → Q) : Q :=
  ssum n (fun i => u i * v i)

def quadForm (n : Nat) (A : Fin n → Fin n → Q) (x : Fin n → Q) : Q :=
  (1 / 2 : Q) * dot n x (mv n A x)

def symPart (n : Nat) (A : Fin n → Fin n → Q) : Fin n → Fin n → Q :=
  fun i j => (A i j + A j i) * (1 / 2 : Q)

def gradQuad (n : Nat) (A : Fin n → Fin n → Q) (x : Fin n → Q) : Fin n → Q :=
  mv n (symPart n A) x

theorem dot_mv (n : Nat) (M : Fin n → Fin n → Q) (u v : Fin n → Q) :
    dot n u (mv n M v) =
      ssum n (fun i => ssum n (fun j => u i * M i j * v j)) := by
  unfold dot mv
  apply ssum_congr
  intro i
  rw [← mul_ssum]
  apply ssum_congr
  intro j
  grind

theorem mv_dot (n : Nat) (M : Fin n → Fin n → Q) (u v : Fin n → Q) :
    dot n (mv n M u) v =
      ssum n (fun i => ssum n (fun j => M i j * u j * v i)) := by
  unfold dot mv
  apply ssum_congr
  intro i
  rw [← ssum_mul]

theorem dot_mv_transpose (n : Nat) (M : Fin n → Fin n → Q) (u v : Fin n → Q) :
    dot n u (mv n M v) = dot n (mv n (fun i j => M j i) u) v := by
  rw [dot_mv, mv_dot]
  rw [sum_swap_args n (fun i j => u i * M i j * v j)]
  apply ssum_congr
  intro i
  apply ssum_congr
  intro j
  grind

theorem dot_comm (n : Nat) (u v : Fin n → Q) : dot n u v = dot n v u := by
  unfold dot
  apply ssum_congr
  intro i
  grind

theorem dot_zero_left (n : Nat) (v : Fin n → Q) :
    dot n (fun _ => (0 : Q)) v = 0 := by
  unfold dot
  have h : ssum n (fun i => (0 : Q) * v i) = ssum n (fun _ : Fin n => (0 : Q)) := by
    apply ssum_congr
    intro i
    grind
  rw [h, ssum_of_zero]

theorem mv_neg (n : Nat) (M : Fin n → Fin n → Q) (v : Fin n → Q) (i : Fin n) :
    mv n (fun i j => - M i j) v i = - mv n M v i := by
  unfold mv
  have h : ssum n (fun j => (- M i j) * v j) = ssum n (fun j => - (M i j * v j)) := by
    apply ssum_congr
    intro j
    grind
  rw [h, ssum_neg]

theorem dot_neg_left (n : Nat) (u v : Fin n → Q) :
    dot n (fun i => - u i) v = - dot n u v := by
  unfold dot
  have h : ssum n (fun i => (- u i) * v i) = ssum n (fun i => - (u i * v i)) := by
    apply ssum_congr
    intro i
    grind
  rw [h, ssum_neg]

/-- A skew structure matrix is orthogonal to every vector: `vᵀ J v = 0`. -/
theorem skew_dot_self_zero (n : Nat) (J : Fin n → Fin n → Q) (w : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i) :
    dot n w (mv n J w) = 0 := by
  have hswap := dot_mv_transpose n J w w
  have hmv : ∀ i, mv n (fun i j => J j i) w i = - mv n J w i := by
    intro i
    have hterm : ssum n (fun j => J j i * w j) = ssum n (fun j => - (J i j * w j)) := by
      apply ssum_congr
      intro j
      have h := hJ j i
      grind
    unfold mv
    rw [hterm, ssum_neg]
  have hd : dot n (mv n (fun i j => J j i) w) w = - dot n (mv n J w) w := by
    unfold dot
    rw [← ssum_neg]
    apply ssum_congr
    intro i
    have hi := hmv i
    grind
  have hS : dot n w (mv n J w) = - dot n (mv n J w) w := by
    rw [hswap, hd]
  have hcomm : dot n (mv n J w) w = dot n w (mv n J w) := dot_comm n (mv n J w) w
  have hneg : dot n w (mv n J w) = - dot n w (mv n J w) := by
    rw [hcomm] at hS
    exact hS
  have hsum : dot n w (mv n J w) + dot n w (mv n J w) = 0 := by
    rw [hneg]
    grind
  have htwo : (2 : Q) * dot n w (mv n J w) = dot n w (mv n J w) + dot n w (mv n J w) := by
    grind
  exact q_mul_left_cancel q_two_ne_zero (by rw [htwo, hsum]; grind)

theorem grad_of_symmetric (n : Nat) (A : Fin n → Fin n → Q) (x : Fin n → Q)
    (hA : ∀ i j, A i j = A j i) :
    ∀ i, gradQuad n A x i = mv n A x i := by
  intro i
  unfold gradQuad mv symPart
  apply ssum_congr
  intro j
  have h := hA i j
  grind

/-- Directional derivative of `H(x) = 1/2 xᵀ A x` is the symmetric gradient. -/
theorem grad_directional (n : Nat) (A : Fin n → Fin n → Q)
    (x v : Fin n → Q) :
    (1 / 2 : Q) * (dot n x (mv n A v) + dot n v (mv n A x)) =
      dot n (gradQuad n A x) v := by
  rw [dot_mv, dot_mv]
  rw [sum_swap_args n (fun i j => x i * A i j * v j)]
  rw [← ssum_add]
  unfold gradQuad mv symPart dot
  rw [← mul_ssum]
  apply ssum_congr
  intro i
  rw [← ssum_add, ← mul_ssum, ← ssum_mul]
  apply ssum_congr
  intro j
  grind

/-- Lie-Poisson / skew conservation: `⟨∇H(x), J ∇H(x)⟩ = 0` for every state. -/
theorem liePoisson_energy_conservation (n : Nat)
    (J A : Fin n → Fin n → Q) (x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i) :
    dot n (gradQuad n A x) (mv n J (gradQuad n A x)) = 0 :=
  skew_dot_self_zero n J (gradQuad n A x) hJ

/-- If `J` is skew and symmetric, the gradient is `A x` and energy is conserved. -/
theorem liePoisson_symmetric_energy (n : Nat)
    (J A : Fin n → Fin n → Q) (x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i) (hA : ∀ i j, A i j = A j i) :
    dot n (mv n A x) (mv n J (mv n A x)) = 0 := by
  have hgrad : ∀ i, gradQuad n A x i = mv n A x i := grad_of_symmetric n A x hA
  have hdot : dot n (mv n A x) (mv n J (mv n A x)) =
      dot n (gradQuad n A x) (mv n J (gradQuad n A x)) := by
    -- both vectors agree pointwise; rewrite the two dots by congruences
    have h1 : dot n (mv n A x) (mv n J (mv n A x)) =
        dot n (gradQuad n A x) (mv n J (mv n A x)) := by
      unfold dot
      apply ssum_congr
      intro i
      grind
    have hmv : ∀ i, mv n J (mv n A x) i = mv n J (gradQuad n A x) i := by
      intro i
      unfold mv
      apply ssum_congr
      intro j
      rw [hgrad j]
      rfl
    have h2 : dot n (gradQuad n A x) (mv n J (mv n A x)) =
        dot n (gradQuad n A x) (mv n J (gradQuad n A x)) := by
      unfold dot
      apply ssum_congr
      intro i
      have hi := hmv i
      grind
    rw [h1, h2]
  rw [hdot]
  exact liePoisson_energy_conservation n J A x hJ

/-- Casimir invariance: `J ∇C = 0` implies `⟨∇C, J v⟩ = 0` for every `v`,
in particular for `v = ∇H`. -/
theorem casimir_invariance (n : Nat) (J : Fin n → Fin n → Q)
    (g v : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i)
    (hC : ∀ i, mv n J g i = 0) :
    dot n g (mv n J v) = 0 := by
  have hswap := dot_mv_transpose n J g v
  have hmv : ∀ i, mv n (fun i j => J j i) g i = 0 := by
    intro i
    have hterm : ssum n (fun j => J j i * g j) = ssum n (fun j => - (J i j * g j)) := by
      apply ssum_congr
      intro j
      have h := hJ j i
      grind
    unfold mv at hC ⊢
    rw [hterm, ssum_neg]
    have hc : ssum n (fun j => J i j * g j) = 0 := hC i
    rw [hc]
    grind
  have hd : dot n (mv n (fun i j => J j i) g) v = 0 := by
    unfold dot
    have hzero : ssum n (fun i => mv n (fun i j => J j i) g i * v i) =
        ssum n (fun _ : Fin n => (0 : Q)) := by
      apply ssum_congr
      intro i
      rw [hmv i]
      grind
    rw [hzero, ssum_of_zero]
  rw [hswap, hd]

theorem casimir_invariance_of_energy (n : Nat)
    (J A : Fin n → Fin n → Q) (g x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i)
    (hC : ∀ i, mv n J g i = 0) :
    dot n g (mv n J (gradQuad n A x)) = 0 :=
  casimir_invariance n J g (gradQuad n A x) hJ hC

theorem mv_add (n : Nat) (M : Fin n → Fin n → Q) (u v : Fin n → Q) (i : Fin n) :
    mv n M (fun j => u j + v j) i = mv n M u i + mv n M v i := by
  unfold mv
  have h : ssum n (fun j => M i j * (u j + v j)) =
      ssum n (fun j => M i j * u j + M i j * v j) := by
    apply ssum_congr
    intro j
    grind
  rw [h, ssum_add]

theorem mv_sub (n : Nat) (M : Fin n → Fin n → Q) (u v : Fin n → Q) (i : Fin n) :
    mv n M (fun j => u j - v j) i = mv n M u i - mv n M v i := by
  unfold mv
  have h : ssum n (fun j => M i j * (u j - v j)) =
      ssum n (fun j => M i j * u j - M i j * v j) := by
    apply ssum_congr
    intro j
    grind
  have hsplit : ssum n (fun j => M i j * u j - M i j * v j) =
      ssum n (fun j => M i j * u j) + ssum n (fun j => - (M i j * v j)) := by
    have h2 : ssum n (fun j => M i j * u j + - (M i j * v j)) =
        ssum n (fun j => M i j * u j) + ssum n (fun j => - (M i j * v j)) :=
      ssum_add n (fun j => M i j * u j) (fun j => - (M i j * v j))
    have h3 : ssum n (fun j => M i j * u j - M i j * v j) =
        ssum n (fun j => M i j * u j + - (M i j * v j)) := by
      apply ssum_congr
      intro j
      grind
    rw [h3, h2]
  rw [h, hsplit, ssum_neg]
  grind

theorem dot_sub_right (n : Nat) (u v w : Fin n → Q) :
    dot n u (fun i => v i - w i) = dot n u v - dot n u w := by
  unfold dot
  have h : ssum n (fun i => u i * (v i - w i)) =
      ssum n (fun i => u i * v i - u i * w i) := by
    apply ssum_congr
    intro i
    grind
  have hsplit : ssum n (fun i => u i * v i - u i * w i) =
      ssum n (fun i => u i * v i) + ssum n (fun i => - (u i * w i)) := by
    have h3 : ssum n (fun i => u i * v i - u i * w i) =
        ssum n (fun i => u i * v i + - (u i * w i)) := by
      apply ssum_congr
      intro i
      grind
    rw [h3, ssum_add]
  rw [h, hsplit, ssum_neg]
  grind

/-- Euclidean Lyapunov derivative along `ẋ = (J - D) x`.
`d/dt (xᵀ x) = - xᵀ (D + Dᵀ) x`. -/
theorem lyapunov_derivative_eq_neg_sym (n : Nat)
    (J D : Fin n → Fin n → Q) (x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i) :
    (2 : Q) * dot n x (fun i => mv n J x i - mv n D x i)
      = - dot n x (mv n (fun i j => D i j + D j i) x) := by
  let xdot : Fin n → Q := fun i => mv n J x i - mv n D x i
  let sym : Fin n → Fin n → Q := fun i j => D i j + D j i
  change (2 : Q) * dot n x xdot = - dot n x (mv n sym x)
  have hskew : dot n x (mv n J x) = 0 := skew_dot_self_zero n J x hJ
  have hsplit : dot n x xdot = dot n x (mv n J x) - dot n x (mv n D x) := by
    exact dot_sub_right n x (mv n J x) (mv n D x)
  have hsymmv : ∀ i, mv n sym x i = mv n D x i + mv n (fun i j => D j i) x i := by
    intro i
    unfold mv
    have h : ssum n (fun j => sym i j * x j) =
        ssum n (fun j => D i j * x j + D j i * x j) := by
      apply ssum_congr
      intro j
      grind
    rw [h, ssum_add]
  have hdotSym : dot n x (mv n sym x) =
      dot n x (mv n D x) + dot n x (mv n (fun i j => D j i) x) := by
    unfold dot
    have h : ssum n (fun i => x i * mv n sym x i) =
        ssum n (fun i => x i * (mv n D x i + mv n (fun i j => D j i) x i)) := by
      apply ssum_congr
      intro i
      rw [hsymmv i]
    rw [h]
    have h2 : ssum n (fun i => x i * (mv n D x i + mv n (fun i j => D j i) x i)) =
        ssum n (fun i => x i * mv n D x i + x i * mv n (fun i j => D j i) x i) := by
      apply ssum_congr
      intro i
      grind
    rw [h2, ssum_add]
  have hadj : dot n x (mv n (fun i j => D j i) x) = dot n x (mv n D x) := by
    have h1 := dot_mv_transpose n D x x
    -- h1 : dot x (D x) = dot (Dᵀ x) x
    have h2 := dot_comm n (mv n (fun i j => D j i) x) x
    rw [← h2, ← h1]
  have hdouble : dot n x (mv n sym x) = (2 : Q) * dot n x (mv n D x) := by
    rw [hdotSym, hadj]
    grind
  have hderiv : (2 : Q) * dot n x xdot =
      (2 : Q) * (dot n x (mv n J x) - dot n x (mv n D x)) := by
    rw [hsplit]
  rw [hderiv, hskew]
  grind

theorem lyapunov_decrease_of_psd (n : Nat)
    (J D : Fin n → Fin n → Q) (x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i)
    (hPSD : 0 ≤ dot n x (mv n (fun i j => D i j + D j i) x)) :
    (2 : Q) * dot n x (fun i => mv n J x i - mv n D x i) ≤ 0 := by
  rw [lyapunov_derivative_eq_neg_sym n J D x hJ]
  exact q_nonpos_of_nonneg hPSD

/-- Dissipation preserves a Casimir fiber when `J ∇C = 0` and `D` does not
push a tangent vector off the fiber. -/
theorem dissipation_preserves_casimir_fiber (n : Nat)
    (J D : Fin n → Fin n → Q) (N x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i)
    (hJN : ∀ i, mv n J N i = 0)
    (hD : dot n N x = 0 → dot n N (mv n D x) = 0)
    (hx : dot n N x = 0) :
    dot n N (fun i => mv n J x i - mv n D x i) = 0 := by
  have hJtan : dot n N (mv n J x) = 0 :=
    casimir_invariance n J N x hJ hJN
  have hsplit := dot_sub_right n N (mv n J x) (mv n D x)
  rw [hsplit, hJtan, hD hx]
  grind

/-- Diagonal damping `diag(d₀,d₁,d₂)` at `e₀` changes the quadratic Casimir
`1/2 ‖x‖²` at rate `-d₀`. A coordinate-vector arithmetic witness; no general dynamical counterexample is formalized here. -/
theorem dissipation_can_break_casimir_leaf (d0 d1 d2 : Q) (hd0 : 0 < d0) :
    (1 : Q) * (-(d0 * (1 : Q))) + (0 : Q) * (-(d1 * 0)) + (0 : Q) * (-(d2 * 0)) = -d0 ∧
      -d0 < 0 := by
  refine ⟨?_, q_neg_lt_neg_zero hd0⟩
  grind

/-! ## Part 2: LDL positivity, Schur inertia additivity, fiber metriplectic law, and Krechetnikov-Marsden sign flip -/

def quad2 (a b c x y : Q) : Q :=
  a * x * x + (2 : Q) * b * x * y + c * y * y

/-- Exact 2x2 cleared-denominator LDL / Schur congruence identity. -/
theorem ldl2_schur_identity (a b c x y : Q) :
    a * quad2 a b c x y = (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
  unfold quad2
  grind

/-- Exact 2x2 LDL positivity: `quad2 > 0` for all `(x,y) != (0,0)` iff `a > 0` and `a*c - b^2 > 0`. -/
theorem ldl2_pos_def_iff (a b c : Q) :
    (0 < a ∧ 0 < a * c - b * b) ↔
      (∀ x y : Q, (x ≠ 0 ∨ y ≠ 0) → 0 < quad2 a b c x y) := by
  constructor
  · rintro ⟨ha, hdet⟩ x y hne
    have hid := ldl2_schur_identity a b c x y
    have hsq1 : 0 ≤ (a * x + b * y) * (a * x + b * y) := q_sq_nonneg _
    have hsq2 : 0 ≤ (a * c - b * b) * (y * y) := Rat.mul_nonneg (Rat.le_of_lt hdet) (q_sq_nonneg y)
    have hprod : 0 < a * quad2 a b c x y := by
      rw [hid]
      by_cases hy : y = 0
      · have hx : x ≠ 0 := by
          rcases hne with h | h
          · exact h
          · exact absurd hy h
        have hax : a * x ≠ 0 := by
          intro hz
          rcases (Rat.mul_eq_zero).mp hz with h1 | h1
          · exact q_ne_of_pos ha h1
          · exact hx h1
        have hpos1 : 0 < (a * x + b * y) * (a * x + b * y) := by
          have heq : a * x + b * y = a * x := by rw [hy]; grind
          rw [heq]
          exact q_sq_pos (a * x) hax
        exact q_add_pos_of_pos_of_nonneg hpos1 hsq2
      · have hpos2 : 0 < (a * c - b * b) * (y * y) := Rat.mul_pos hdet (q_sq_pos y hy)
        exact q_add_pos_of_nonneg_of_pos hsq1 hpos2
    exact q_pos_of_mul_pos_left ha hprod
  · intro hpd
    have ha : 0 < a := by
      have h1 := hpd 1 0 (Or.inl q_one_ne_zero)
      unfold quad2 at h1
      have heq : a * 1 * 1 + (2 : Q) * b * 1 * 0 + c * 0 * 0 = a := by grind
      rwa [heq] at h1
    have hdet : 0 < a * c - b * b := by
      have h2 := hpd (-b) a (Or.inr (q_ne_of_pos ha))
      have hmul := Rat.mul_pos ha h2
      have hid := ldl2_schur_identity a b c (-b) a
      rw [hid] at hmul
      have hsimp : (a * (-b) + b * a) * (a * (-b) + b * a) + (a * c - b * b) * (a * a) =
          (a * a) * (a * c - b * b) := by grind
      rw [hsimp] at hmul
      exact q_pos_of_mul_pos_left (q_sq_pos a (q_ne_of_pos ha)) hmul
    exact ⟨ha, hdet⟩

/-- Unfolding of scalar sign counts for a and s; not matrix inertia additivity. -/
theorem schur2_inertia_add (a s : Q) :
    npos a + npos s = (if 0 < a then 1 else 0) + (if 0 < s then 1 else 0) ∧
    nzero a + nzero s = (if a = 0 then 1 else 0) + (if s = 0 then 1 else 0) ∧
    nneg a + nneg s = (if a < 0 then 1 else 0) + (if s < 0 then 1 else 0) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Explicit 2x2 Schur congruence for any nonzero leading pivot `a != 0`:
    `quad2 a b c x y = a * (x + (b/a)*y)^2 + (c - b^2/a) * y^2`. -/
theorem schur2_congruence_rat (a b c x y : Q) (ha : a ≠ 0) :
    quad2 a b c x y = a * (x + b / a * y) * (x + b / a * y) + (c - b * b / a) * (y * y) := by
  have h1 := ldl2_schur_identity a b c x y
  apply q_mul_left_cancel ha
  rw [h1]
  have hba : a * (b / a) = b := by
    rw [Rat.div_def]
    have : a * (b * a⁻¹) = b * (a * a⁻¹) := by grind
    rw [this, Rat.mul_inv_cancel a ha]
    grind
  have hb2a : a * (b * b / a) = b * b := by
    rw [Rat.div_def]
    have : a * (b * b * a⁻¹) = b * b * (a * a⁻¹) := by grind
    rw [this, Rat.mul_inv_cancel a ha]
    grind
  have hax : a * (x + b / a * y) = a * x + b * y := by
    have : a * (x + b / a * y) = a * x + (a * (b / a)) * y := by grind
    rw [this, hba]
  have hleft : a * (a * (x + b / a * y) * (x + b / a * y)) =
      (a * x + b * y) * (a * x + b * y) := by
    have : a * (a * (x + b / a * y) * (x + b / a * y)) =
        (a * (x + b / a * y)) * (a * (x + b / a * y)) := by grind
    rw [this, hax]
  have hright : a * ((c - b * b / a) * (y * y)) = (a * c - b * b) * (y * y) := by
    have : a * ((c - b * b / a) * (y * y)) = (a * c - a * (b * b / a)) * (y * y) := by grind
    rw [this, hb2a]
  have hdist : a * (a * (x + b / a * y) * (x + b / a * y) + (c - b * b / a) * (y * y)) =
      a * (a * (x + b / a * y) * (x + b / a * y)) + a * ((c - b * b / a) * (y * y)) := by grind
  rw [hdist, hleft, hright]

def quad3 (a b c d e f x y z : Q) : Q :=
  a * x * x + d * y * y + f * z * z +
    (2 : Q) * b * x * y + (2 : Q) * c * x * z + (2 : Q) * e * y * z

def det3Sym (a b c d e f : Q) : Q :=
  a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d)

/-- Exact 3x3 cleared-denominator LDL / Schur congruence identity (Sylvester pivots `a`, `d2`, `d3`). -/
theorem ldl3_schur_identity (a b c d e f x y z : Q) :
    let d2 := a * d - b * b
    let m23 := a * e - b * c
    let d3 := det3Sym a b c d e f
    a * d2 * quad3 a b c d e f x y z =
      d2 * (a * x + b * y + c * z) * (a * x + b * y + c * z) +
      (d2 * y + m23 * z) * (d2 * y + m23 * z) +
      a * d3 * (z * z) := by
  dsimp only
  unfold quad3 det3Sym
  grind

/-- Exact 3x3 positive-definiteness from positive Sylvester principal minors `a > 0, d2 > 0, det3 > 0`. -/
theorem ldl3_pos_def_of_pos_minors (a b c d e f : Q)
    (ha : 0 < a) (hd2 : 0 < a * d - b * b) (hd3 : 0 < det3Sym a b c d e f) :
    ∀ x y z : Q, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < quad3 a b c d e f x y z := by
  intro x y z hne
  have hid := ldl3_schur_identity a b c d e f x y z
  dsimp only at hid
  let d2 := a * d - b * b
  let m23 := a * e - b * c
  let d3 := det3Sym a b c d e f
  have had2 : 0 < a * d2 := Rat.mul_pos ha hd2
  have had3 : 0 < a * d3 := Rat.mul_pos ha hd3
  have t1 : 0 ≤ d2 * (a * x + b * y + c * z) * (a * x + b * y + c * z) := by
    have : d2 * (a * x + b * y + c * z) * (a * x + b * y + c * z) =
        d2 * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) := by grind
    rw [this]
    exact Rat.mul_nonneg (Rat.le_of_lt hd2) (q_sq_nonneg _)
  have t2 : 0 ≤ (d2 * y + m23 * z) * (d2 * y + m23 * z) := q_sq_nonneg _
  have t3 : 0 ≤ a * d3 * (z * z) := Rat.mul_nonneg (Rat.le_of_lt had3) (q_sq_nonneg z)
  have hprod : 0 < a * d2 * quad3 a b c d e f x y z := by
    rw [hid]
    by_cases hz : z = 0
    · by_cases hy : y = 0
      · have hx : x ≠ 0 := by
          rcases hne with h | h | h
          · exact h
          · exact absurd hy h
          · exact absurd hz h
        have hax : a * x ≠ 0 := by
          intro h0
          rcases (Rat.mul_eq_zero).mp h0 with h1 | h1
          · exact q_ne_of_pos ha h1
          · exact hx h1
        have hp1 : 0 < d2 * (a * x + b * y + c * z) * (a * x + b * y + c * z) := by
          have heq : d2 * (a * x + b * y + c * z) * (a * x + b * y + c * z) =
              d2 * ((a * x) * (a * x)) := by rw [hy, hz]; grind
          rw [heq]
          exact Rat.mul_pos hd2 (q_sq_pos (a * x) hax)
        exact q_add_pos_of_pos_of_nonneg (q_add_pos_of_pos_of_nonneg hp1 t2) t3
      · have hd2y : d2 * y ≠ 0 := by
          intro h0
          rcases (Rat.mul_eq_zero).mp h0 with h1 | h1
          · exact q_ne_of_pos hd2 h1
          · exact hy h1
        have hp2 : 0 < (d2 * y + m23 * z) * (d2 * y + m23 * z) := by
          have heq : d2 * y + m23 * z = d2 * y := by rw [hz]; grind
          rw [heq]
          exact q_sq_pos (d2 * y) hd2y
        exact q_add_pos_of_pos_of_nonneg (q_add_pos_of_nonneg_of_pos t1 hp2) t3
    · have hp3 : 0 < a * d3 * (z * z) := Rat.mul_pos had3 (q_sq_pos z hz)
      exact q_add_pos_of_nonneg_of_pos (q_add_nonneg t1 t2) hp3
  exact q_pos_of_mul_pos_left had2 hprod

/-- Exact 4D block-diagonal Schur additivity (covering 4x4 oblate/prolate heavy-top fibers). -/
theorem schur4_block_pos_def (a1 b1 c1 a2 b2 c2 : Q)
    (h1 : 0 < a1 ∧ 0 < a1 * c1 - b1 * b1)
    (h2 : 0 < a2 ∧ 0 < a2 * c2 - b2 * b2) :
    ∀ x1 y1 x2 y2 : Q, (x1 ≠ 0 ∨ y1 ≠ 0 ∨ x2 ≠ 0 ∨ y2 ≠ 0) →
      0 < quad2 a1 b1 c1 x1 y1 + quad2 a2 b2 c2 x2 y2 := by
  intro x1 y1 x2 y2 hne
  have hp1 := (ldl2_pos_def_iff a1 b1 c1).mp h1
  have hp2 := (ldl2_pos_def_iff a2 b2 c2).mp h2
  have hge1 : 0 ≤ quad2 a1 b1 c1 x1 y1 := by
    by_cases hz : x1 = 0 ∧ y1 = 0
    · rw [hz.1, hz.2]; unfold quad2; grind
    · have hne1 : x1 ≠ 0 ∨ y1 ≠ 0 := by
        by_cases hx : x1 = 0
        · right; intro hy; exact hz ⟨hx, hy⟩
        · exact Or.inl hx
      exact Rat.le_of_lt (hp1 x1 y1 hne1)
  have hge2 : 0 ≤ quad2 a2 b2 c2 x2 y2 := by
    by_cases hz : x2 = 0 ∧ y2 = 0
    · rw [hz.1, hz.2]; unfold quad2; grind
    · have hne2 : x2 ≠ 0 ∨ y2 ≠ 0 := by
        by_cases hx : x2 = 0
        · right; intro hy; exact hz ⟨hx, hy⟩
        · exact Or.inl hx
      exact Rat.le_of_lt (hp2 x2 y2 hne2)
  rcases hne with h | h | h | h
  · exact q_add_pos_of_pos_of_nonneg (hp1 x1 y1 (Or.inl h)) hge2
  · exact q_add_pos_of_pos_of_nonneg (hp1 x1 y1 (Or.inr h)) hge2
  · exact q_add_pos_of_nonneg_of_pos hge1 (hp2 x2 y2 (Or.inl h))
  · exact q_add_pos_of_nonneg_of_pos hge1 (hp2 x2 y2 (Or.inr h))

/-- Universal indefinite ambient family whose Casimir fiber `x3 = 0` is strictly positive definite:
    for ANY `a > 0, b > 0, c > 0`, `Q(x1, x2, x3) = a x1^2 + b x2^2 - c x3^2` is indefinite
    on ambient space (`Q(0, 0, 1) = -c < 0`) yet strictly positive definite on the fiber `x3 = 0`. -/
theorem ambient_indefinite_fiber_pos_def (a b c : Q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a * 0 * 0 + b * 0 * 0 - c * 1 * 1 < 0) ∧
    (∀ x1 x2 : Q, (x1 ≠ 0 ∨ x2 ≠ 0) → 0 < a * x1 * x1 + b * x2 * x2 - c * 0 * 0) := by
  constructor
  · have h : a * 0 * 0 + b * 0 * 0 - c * 1 * 1 = -c := by grind
    rw [h]
    exact q_neg_lt_neg_zero hc
  · intro x1 x2 hne
    have h : a * x1 * x1 + b * x2 * x2 - c * 0 * 0 = quad2 a 0 b x1 x2 := by
      unfold quad2; grind
    rw [h]
    have hdet : 0 < a * b - 0 * 0 := by
      have : a * b - 0 * 0 = a * b := by grind
      rw [this]
      exact Rat.mul_pos ha hb
    exact (ldl2_pos_def_iff a 0 b).mp ⟨ha, hdet⟩ x1 x2 hne

/-- Exact fiber metriplectic identity `S L + L^T S + 2 nu S^2 = 0` in quadratic-form pairing
    for arbitrary dimension `n`: along `L x = (J - nu I)(S x)` with skew `J` and symmetric `S`,
    `2 * <S x, (J - nu I)(S x)> = - 2 * nu * <S x, S x>`. -/
theorem fiber_metriplectic_identity (n : Nat)
    (J S : Fin n → Fin n → Q) (nu : Q) (x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i) :
    let sx := mv n S x
    let lx := fun i => mv n J sx i - nu * sx i
    (2 : Q) * dot n sx lx = -(2 : Q) * nu * dot n sx sx := by
  intro sx lx
  have hskew : dot n sx (mv n J sx) = 0 := skew_dot_self_zero n J sx hJ
  have hsub : dot n sx lx = dot n sx (mv n J sx) - dot n sx (fun i => nu * sx i) :=
    dot_sub_right n sx (mv n J sx) (fun i => nu * sx i)
  have hscale : dot n sx (fun i => nu * sx i) = nu * dot n sx sx := by
    unfold dot
    rw [← mul_ssum]
    apply ssum_congr
    intro i
    grind
  rw [hsub, hskew, hscale]
  grind

/-- On any fiber, metriplectic damping `nu > 0` makes `d/dt (1/2 x^T S x) <= 0` universally
    (strictly negative whenever `S x != 0`, giving Lyapunov decrease for `S > 0` and Chetaev
    escape on `{x^T S x < 0}` when `n_- > 0`). -/
theorem fiber_metriplectic_nonpos (n : Nat)
    (J S : Fin n → Fin n → Q) (nu : Q) (x : Fin n → Q)
    (hJ : ∀ i j, J i j = - J j i) (hnu : 0 ≤ nu) :
    let sx := mv n S x
    (2 : Q) * dot n sx (fun i => mv n J sx i - nu * sx i) ≤ 0 := by
  intro sx
  have hid := fiber_metriplectic_identity n J S nu x hJ
  dsimp only at hid
  rw [hid]
  have hss : 0 ≤ dot n sx sx := by
    unfold dot
    have hge : ∀ (m : Nat) (f : Fin m → Q), (∀ i, 0 ≤ f i) → 0 ≤ ssum m f := by
      intro m
      induction m with
      | zero => intro f _; rw [ssum_zero_eq]; exact Rat.le_refl
      | succ m ih =>
        intro f hf
        rw [ssum_succ_eq]
        exact q_add_nonneg (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))
    exact hge n (fun i => sx i * sx i) (fun i => q_sq_nonneg (sx i))
  have hpos : 0 ≤ (2 : Q) * nu * dot n sx sx :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt q_zero_lt_two) hnu) hss
  have heq : -(2 : Q) * nu * dot n sx sx = -((2 : Q) * nu * dot n sx sx) := by grind
  rw [heq]
  exact q_nonpos_of_nonneg hpos

/-- 2x2 indefinite Hamiltonian boundary: for `s1 * s2 < 0`, `lambda^2 + s1*s2` already has
    negative constant term and positive discriminant `-4*s1*s2 > 0` at `nu = 0` (hyperbolic,
    NOT gyroscopically stabilized; Krechetnikov-Marsden requires a 4D phase space). -/
theorem ham2_indefinite_already_hyperbolic (s1 s2 : Q) (h : s1 * s2 < 0) :
    0 < -(4 : Q) * (s1 * s2) := by
  have hneg : 0 < -(s1 * s2) := q_pos_of_neg_neg h
  have h4 := Rat.mul_pos q_zero_lt_four hneg
  have heq : -(4 : Q) * (s1 * s2) = (4 : Q) * (-(s1 * s2)) := by grind
  rwa [heq]

/-- 2x2 non-symmetric Routh pencil sign flip: `lambda^2 +- 2*nu*lambda + (nu^2 + 1)` has
    discriminant `-4 < 0` for ALL `nu`, while trace flips from `-2*nu < 0` to `+2*nu > 0`. -/
theorem routh2_nonsym_sign_flip (nu : Q) (hnu : 0 < nu) :
    ((2 : Q) * nu) * ((2 : Q) * nu) - (4 : Q) * (nu * nu + 1) = -(4 : Q) ∧
    (-(2 : Q) * nu) * (-(2 : Q) * nu) - (4 : Q) * (nu * nu + 1) = -(4 : Q) ∧
    -(2 : Q) * nu < 0 ∧ 0 < (2 : Q) * nu := by
  have h2nu : 0 < (2 : Q) * nu := Rat.mul_pos q_zero_lt_two hnu
  refine ⟨by grind, by grind, ?_, h2nu⟩
  have heq : -(2 : Q) * nu = -((2 : Q) * nu) := by grind
  rw [heq]
  exact q_neg_lt_neg_zero h2nu

/-- 4x4 Krechetnikov-Marsden / Chetaev quartic (`alpha = 2, gamma = 3`):
    `lambda^4 + 2*nu*lambda^3 + (nu^2 + 5)*lambda^2 - 4*nu*lambda + 4`.
    For EVERY `nu > 0`, Routh column entry `s2 = nu^2 + 7 > 0`, the `s1` numerator
    `s2 * a1 - a3 * a0 = -4*nu*(nu^2 + 9) < 0`, and `Delta3 = -8*nu^2*(nu^2 + 9) < 0`,
    forcing two right-half-plane roots. -/
theorem km_quartic_routh_sign_flip (nu : Q) (hnu : 0 < nu) :
    let a3 := (2 : Q) * nu
    let a2 := nu * nu + 5
    let a1 := -(4 : Q) * nu
    let a0 : Q := 4
    let s2 := (a3 * a2 - a1) / a3
    let s1_num := s2 * a1 - a3 * a0
    let delta3 := a3 * a2 * a1 - a1 * a1 - a3 * a3 * a0
    s2 = nu * nu + 7 ∧
    s1_num = -(4 : Q) * nu * (nu * nu + 9) ∧
    s1_num < 0 ∧
    delta3 = -(8 : Q) * (nu * nu) * (nu * nu + 9) ∧
    delta3 < 0 ∧
    0 < nu * nu + 7 := by
  dsimp only
  have h2nu_pos : 0 < (2 : Q) * nu := Rat.mul_pos q_zero_lt_two hnu
  have h2nu_ne : (2 : Q) * nu ≠ 0 := q_ne_of_pos h2nu_pos
  have hsq : 0 ≤ nu * nu := q_sq_nonneg nu
  have h7 : (0 : Q) < 7 := by rw [Rat.lt_iff]; decide
  have h8 : (0 : Q) < 8 := by rw [Rat.lt_iff]; decide
  have h9 : (0 : Q) < 9 := by rw [Rat.lt_iff]; decide
  have hs2_pos : 0 < nu * nu + 7 := q_add_pos_of_nonneg_of_pos hsq h7
  have h9_pos : 0 < nu * nu + 9 := q_add_pos_of_nonneg_of_pos hsq h9
  have hs2 : ((2 : Q) * nu * (nu * nu + 5) - -(4 : Q) * nu) / ((2 : Q) * nu) = nu * nu + 7 := by
    apply q_mul_left_cancel h2nu_ne
    have hmul : (2 : Q) * nu * (((2 : Q) * nu * (nu * nu + 5) - -(4 : Q) * nu) / ((2 : Q) * nu)) =
        (2 : Q) * nu * (nu * nu + 5) - -(4 : Q) * nu := by
      rw [Rat.div_def]
      have : (2 : Q) * nu * (((2 : Q) * nu * (nu * nu + 5) - -(4 : Q) * nu) * ((2 : Q) * nu)⁻¹) =
          ((2 : Q) * nu * (nu * nu + 5) - -(4 : Q) * nu) * (((2 : Q) * nu) * ((2 : Q) * nu)⁻¹) := by
        grind
      rw [this, Rat.mul_inv_cancel ((2 : Q) * nu) h2nu_ne]
      grind
    rw [hmul]
    grind
  have hs1_eq :
      ((2 : Q) * nu * (nu * nu + 5) - -(4 : Q) * nu) / ((2 : Q) * nu) * (-(4 : Q) * nu) -
        (2 : Q) * nu * 4 = -(4 : Q) * nu * (nu * nu + 9) := by
    rw [hs2]
    grind
  have hs1_neg : -(4 : Q) * nu * (nu * nu + 9) < 0 := by
    have hpos : 0 < (4 : Q) * nu * (nu * nu + 9) :=
      Rat.mul_pos (Rat.mul_pos q_zero_lt_four hnu) h9_pos
    have heq : -(4 : Q) * nu * (nu * nu + 9) = -((4 : Q) * nu * (nu * nu + 9)) := by grind
    rw [heq]
    exact q_neg_lt_neg_zero hpos
  have hd3_eq :
      (2 : Q) * nu * (nu * nu + 5) * (-(4 : Q) * nu) - (-(4 : Q) * nu) * (-(4 : Q) * nu) -
        (2 : Q) * nu * ((2 : Q) * nu) * 4 = -(8 : Q) * (nu * nu) * (nu * nu + 9) := by
    grind
  have hd3_neg : -(8 : Q) * (nu * nu) * (nu * nu + 9) < 0 := by
    have hpos : 0 < (8 : Q) * (nu * nu) * (nu * nu + 9) :=
      Rat.mul_pos (Rat.mul_pos h8 (q_sq_pos nu (q_ne_of_pos hnu))) h9_pos
    have heq : -(8 : Q) * (nu * nu) * (nu * nu + 9) = -((8 : Q) * (nu * nu) * (nu * nu + 9)) := by
      grind
    rw [heq]
    exact q_neg_lt_neg_zero hpos
  exact ⟨hs2, hs1_eq, by rw [hs1_eq]; exact hs1_neg, hd3_eq, by rw [hd3_eq]; exact hd3_neg, hs2_pos⟩

/-- Exact 4x4 positive-definite control `K = +2 I`:
    `lambda^4 + 2*nu*lambda^3 + (nu^2 + 13)*lambda^2 + 4*nu*lambda + 4`.
    For EVERY `nu > 0`, Routh Hurwitz determinant `Delta3 = 8*nu^2*(nu^2 + 9) > 0`. -/
theorem km_control_routh_all_pos (nu : Q) (hnu : 0 < nu) :
    let a3 := (2 : Q) * nu
    let a2 := nu * nu + 13
    let a1 := (4 : Q) * nu
    let a0 : Q := 4
    0 < a3 * a2 * a1 - a1 * a1 - a3 * a3 * a0 := by
  dsimp only
  have hfac : (2 : Q) * nu * (nu * nu + 13) * ((4 : Q) * nu) - ((4 : Q) * nu) * ((4 : Q) * nu) -
      ((2 : Q) * nu) * ((2 : Q) * nu) * 4 = (8 : Q) * (nu * nu) * (nu * nu + 9) := by
    grind
  rw [hfac]
  have h8 : (0 : Q) < 8 := by rw [Rat.lt_iff]; decide
  have h9 : (0 : Q) < 9 := by rw [Rat.lt_iff]; decide
  exact Rat.mul_pos (Rat.mul_pos h8 (q_sq_pos nu (q_ne_of_pos hnu)))
    (q_add_pos_of_nonneg_of_pos (q_sq_nonneg nu) h9)

/-- Exact interior even-glide viscous crossing inside `(1143/200, 144/25)`:
    `sigma = 1197/500` has `sigma^2 = 1432809/250000` strictly inside `(1143/200, 144/25)`,
    with even viscous constant term `nu^2 - sigma^2 < 0` at `nu = 2` and `> 0` at `nu = 3`. -/
theorem glide_even_interior_crossing :
    (1143 : Int) * 250000 < 1197 * 1197 * 200 ∧
    1197 * 1197 * 25 < (144 : Int) * 250000 ∧
    (2 : Int) * 2 * 250000 < 1197 * 1197 ∧
    1197 * 1197 < (3 : Int) * 3 * 250000 := by
  decide

end ArnoldCasimirDss
