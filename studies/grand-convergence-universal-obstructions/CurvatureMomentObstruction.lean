import Init

/-!
# Universal Curvature-Moment Obstruction Master Theorem

Pure-`Init` Lean 4.36.0 formalisation unifying:
1. Exact Krein centered-Gram & Schoenberg negative-type pairwise-distance calculus,
2. The Two-Regime Box-and-Energy Centered-Gram Spectral Ceiling (with sharp phase
   transition at `r * B^2 = 2 * D^2`), strictly generalising the Hilbert-Book exact
   slope-2 obstruction (`n(r - 1) > 2r^2`, `n ≥ max(9, 2r + 3)`) to arbitrary spectral
   gaps `λ` and entry caps `B ≤ D`, and deriving the exact Plotkin and constant-weight
   Johnson coding bounds as immediate corollaries,
3. Arbitrary-order rectangular Schatten-4 / 4-cycle Hölder and AM-GM locks, formally
   closing the general-order balanced non-negative graphon 4-cycle barrier and deriving
   the exact integer Welch coherence bound, Sidorenko `K_{2,2}` closed-4-walk floor, and
   centered-Gram fourth-moment bridge.
-/

namespace CurvatureMoment

/-! ## Section 1: Finite Integer Summation & Elementary Inequalities -/

def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_zero (f : Nat → Int) : sum 0 f = 0 := rfl

theorem sum_succ (n : Nat) (f : Nat → Int) : sum (n + 1) f = sum n f + f n := rfl

theorem sum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sum_const_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum, ih]

theorem sum_const (n : Nat) (c : Int) : sum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sum_add (n : Nat) (f g : Nat → Int) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih]
    omega

theorem sum_sub (n : Nat) (f g : Nat → Int) :
    sum n (fun i => f i - g i) = sum n f - sum n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih]
    omega

theorem sum_neg (n : Nat) (f : Nat → Int) :
    sum n (fun i => -f i) = -sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih]
    omega

theorem sum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sum n (fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih, Int.mul_add]

theorem sum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sum n (fun i => f i * c) = sum n f * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih, Int.add_mul]

theorem sum_swap (m n : Nat) (f : Nat → Nat → Int) :
    sum m (fun i => sum n (fun j => f i j)) =
      sum n (fun j => sum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sum]
    exact (sum_const_zero n).symm
  | succ m ih =>
    simp only [sum, ih]
    rw [← sum_add]

theorem sum_le_sum {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sum n f ≤ sum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sum_lt_sum {n : Nat} {f g : Nat → Int} (hn : 0 < n) (h : ∀ i, i < n → f i < g i) :
    sum n f < sum n g := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    have h2 := h n (Nat.lt_succ_self n)
    cases n with
    | zero => simp only [sum]; omega
    | succ k =>
      have h1 := ih (Nat.succ_pos k) (fun i hi => h i (Nat.lt_succ_of_lt hi))
      omega

theorem sum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sum n f := by
  have := sum_le_sum h
  rwa [sum_const_zero] at this

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    grind

theorem sum_sq_nonneg (n : Nat) (f : Nat → Int) :
    0 ≤ sum n (fun i => f i * f i) :=
  sum_nonneg (fun i _ => sq_nonneg (f i))

theorem sum_mul_sum (m n : Nat) (f g : Nat → Int) :
    sum m f * sum n g = sum m (fun i => sum n (fun j => f i * g j)) := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    simp only [sum, Int.add_mul, ih]
    rw [← sum_mul_left]

theorem sum_diag_split (n : Nat) (f : Nat → Nat → Int) :
    sum n (fun i => sum n (fun j => f i j)) =
      sum n (fun i => f i i) +
      sum n (fun i => sum n (fun j => if i = j then 0 else f i j)) := by
  have h1 : ∀ i, i < n →
      sum n (fun j => f i j) =
        f i i + sum n (fun j => if i = j then 0 else f i j) := by
    intro i hi
    have hdelta : sum n (fun j => if i = j then f i j else 0) = f i i := by
      suffices ∀ m, i < m → sum m (fun j => if i = j then f i j else 0) = f i i from this n hi
      intro m him
      induction m with
      | zero => omega
      | succ m ih =>
        simp only [sum]
        by_cases hEq : i = m
        · subst hEq
          have hz : sum i (fun j => if i = j then f i j else 0) = 0 := by
            rw [sum_congr (g := fun _ => 0) (fun j hj => by have hne : i ≠ j := (by omega); simp [hne]), sum_const_zero]
          simp [hz]
        · have hlt : i < m := by omega
          simp [hEq, ih hlt]
    rw [← hdelta, ← sum_add]
    apply sum_congr
    intro j _
    by_cases hEq : i = j <;> simp [hEq]
  rw [sum_congr h1, sum_add]

theorem cauchy_schwarz_int (n : Nat) (a b : Nat → Int) :
    (sum n (fun i => a i * b i)) * (sum n (fun i => a i * b i)) ≤
      (sum n (fun i => a i * a i)) * (sum n (fun i => b i * b i)) := by
  have hnn : 0 ≤ sum n (fun i => sum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg _))
  have hexp :
      sum n (fun i => sum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
        2 * ((sum n (fun i => a i * a i)) * (sum n (fun i => b i * b i)) -
             (sum n (fun i => a i * b i)) * (sum n (fun i => a i * b i))) := by
    have hpt : ∀ i j,
        (a i * b j - a j * b i) * (a i * b j - a j * b i) =
          (a i * a i) * (b j * b j) + (b i * b i) * (a j * a j) -
            2 * ((a i * b i) * (a j * b j)) := by
      intro i j; grind
    have hs1 : sum n (fun i => sum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
        sum n (fun i => sum n (fun j =>
          (a i * a i) * (b j * b j) + (b i * b i) * (a j * a j) -
            2 * ((a i * b i) * (a j * b j)))) :=
      sum_congr (fun i _ => sum_congr (fun j _ => hpt i j))
    rw [hs1]
    simp only [sum_sub, sum_add, sum_mul_left, sum_mul_right]
    grind
  omega

theorem cauchy_schwarz_ones (n : Nat) (a : Nat → Int) :
    (sum n a) * (sum n a) ≤ (n : Int) * sum n (fun i => a i * a i) := by
  have h := cauchy_schwarz_int n a (fun _ => 1)
  have h1 : sum n (fun i => a i * (1 : Int)) = sum n a :=
    sum_congr (fun i _ => Int.mul_one (a i))
  have h2 : sum n (fun _ => (1 : Int) * (1 : Int)) = (n : Int) := by
    simpa [Int.mul_one] using sum_const n 1
  rw [h1, h2] at h
  grind

theorem am_gm_2_int (x y : Int) : 4 * x * y ≤ (x + y) * (x + y) := by
  have h : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  grind

theorem pow4_le_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a * a * a ≤ b * b * b * b := by
  have h2 : a * a ≤ b * b := by
    have h1 : 0 ≤ (b - a) * (b + a) := Int.mul_nonneg (by omega) (by omega)
    grind
  have ha2 : 0 ≤ a * a := sq_nonneg a
  have hb2 : 0 ≤ b * b := sq_nonneg b
  have h3 : 0 ≤ (b * b - a * a) * (b * b + a * a) := Int.mul_nonneg (by omega) (by omega)
  grind

theorem am_gm_4_int {x y z w : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    256 * x * y * z * w ≤ (x + y + z + w) * (x + y + z + w) * (x + y + z + w) * (x + y + z + w) := by
  have h1 : 4 * x * y ≤ (x + y) * (x + y) := am_gm_2_int x y
  have h2 : 4 * z * w ≤ (z + w) * (z + w) := am_gm_2_int z w
  have hxy : 0 ≤ 4 * x * y := Int.mul_nonneg (Int.mul_nonneg (by omega) hx) hy
  have hzw : 0 ≤ 4 * z * w := Int.mul_nonneg (Int.mul_nonneg (by omega) hz) hw
  have hs1 : 0 ≤ (x + y) * (x + y) := sq_nonneg (x + y)
  have hmul : (4 * x * y) * (4 * z * w) ≤ ((x + y) * (x + y)) * ((z + w) * (z + w)) := by
    have hA : (4 * x * y) * (4 * z * w) ≤ ((x + y) * (x + y)) * (4 * z * w) :=
      Int.mul_le_mul_of_nonneg_right h1 hzw
    have hB : ((x + y) * (x + y)) * (4 * z * w) ≤ ((x + y) * (x + y)) * ((z + w) * (z + w)) :=
      Int.mul_le_mul_of_nonneg_left h2 hs1
    exact Int.le_trans hA hB
  have h3 : 4 * (x + y) * (z + w) ≤ (x + y + z + w) * (x + y + z + w) := by
    have := am_gm_2_int (x + y) (z + w)
    grind
  have h3nn : 0 ≤ 4 * (x + y) * (z + w) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hsq : (4 * (x + y) * (z + w)) * (4 * (x + y) * (z + w)) ≤
      ((x + y + z + w) * (x + y + z + w)) * ((x + y + z + w) * (x + y + z + w)) := by
    have hdiff : 0 ≤ ((x + y + z + w) * (x + y + z + w) - 4 * (x + y) * (z + w)) *
        ((x + y + z + w) * (x + y + z + w) + 4 * (x + y) * (z + w)) :=
      Int.mul_nonneg (by omega) (by omega)
    grind
  grind

theorem linear_of_pow4_le_prod4 {t x y z w : Int}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h : t * t * t * t ≤ x * y * z * w) :
    4 * t ≤ x + y + z + w ∧ -(x + y + z + w) ≤ 4 * t := by
  have ham := am_gm_4_int hx hy hz hw
  have hbound : (4 * t) * (4 * t) * (4 * t) * (4 * t) ≤
      (x + y + z + w) * (x + y + z + w) * (x + y + z + w) * (x + y + z + w) := by
    grind
  have hs : 0 ≤ x + y + z + w := by omega
  constructor
  · by_cases hlt : 4 * t ≤ x + y + z + w
    · exact hlt
    · exfalso
      have hgt : x + y + z + w + 1 ≤ 4 * t := by omega
      have h4 := pow4_le_of_nonneg (by omega : 0 ≤ x + y + z + w + 1) hgt
      have hstrict : (x + y + z + w) * (x + y + z + w) * (x + y + z + w) * (x + y + z + w) <
          (x + y + z + w + 1) * (x + y + z + w + 1) * (x + y + z + w + 1) * (x + y + z + w + 1) := by
        have hS2 : 0 ≤ (x + y + z + w) * (x + y + z + w) := sq_nonneg _
        have hS3 : 0 ≤ (x + y + z + w) * (x + y + z + w) * (x + y + z + w) :=
          Int.mul_nonneg hS2 hs
        grind
      omega
  · by_cases hlt : -(x + y + z + w) ≤ 4 * t
    · exact hlt
    · exfalso
      have hgt : x + y + z + w + 1 ≤ -(4 * t) := by omega
      have h4 := pow4_le_of_nonneg (by omega : 0 ≤ x + y + z + w + 1) hgt
      have hneg : (-(4 * t)) * (-(4 * t)) * (-(4 * t)) * (-(4 * t)) =
          (4 * t) * (4 * t) * (4 * t) * (4 * t) := by grind
      have hstrict : (x + y + z + w) * (x + y + z + w) * (x + y + z + w) * (x + y + z + w) <
          (x + y + z + w + 1) * (x + y + z + w + 1) * (x + y + z + w + 1) * (x + y + z + w + 1) := by
        have hS2 : 0 ≤ (x + y + z + w) * (x + y + z + w) := sq_nonneg _
        have hS3 : 0 ≤ (x + y + z + w) * (x + y + z + w) * (x + y + z + w) :=
          Int.mul_nonneg hS2 hs
        grind
      omega

/-! ## Section 2: Krein Centered-Gram & Schoenberg Negative-Type Calculus -/

abbrev Mat := Nat → Nat → Int

def kreinQ (r : Nat) (σ v : Nat → Int) : Int :=
  sum r (fun j => σ j * v j * v j)

def colSum (n : Nat) (A : Mat) (j : Nat) : Int :=
  sum n (fun i => A i j)

def centeredGram (n : Nat) (A : Mat) (j k : Nat) : Int :=
  (n : Int) * sum n (fun i => A i j * A i k) - colSum n A j * colSum n A k

def kreinCenteredTrace (n r : Nat) (σ : Nat → Int) (A : Mat) : Int :=
  sum r (fun j => σ j * centeredGram n A j j)

def centeredTrace (n r : Nat) (A : Mat) : Int :=
  sum r (fun j => centeredGram n A j j)

theorem centeredGram_symm (n : Nat) (A : Mat) (j k : Nat) :
    centeredGram n A j k = centeredGram n A k j := by
  simp only [centeredGram]
  have hs : sum n (fun i => A i j * A i k) = sum n (fun i => A i k * A i j) :=
    sum_congr (fun i _ => Int.mul_comm (A i j) (A i k))
  rw [hs, Int.mul_comm (colSum n A j)]

theorem centeredGram_shift_invariant (n : Nat) (A : Mat) (c : Nat → Int) (j k : Nat) :
    centeredGram n (fun i l => A i l + c l) j k = centeredGram n A j k := by
  simp only [centeredGram, colSum]
  have h1 : sum n (fun i => (A i j + c j) * (A i k + c k)) =
      sum n (fun i => A i j * A i k) + c k * sum n (fun i => A i j) +
      c j * sum n (fun i => A i k) + (n : Int) * (c j * c k) := by
    have hpt : ∀ i, i < n → (A i j + c j) * (A i k + c k) =
        A i j * A i k + c k * A i j + c j * A i k + c j * c k := fun i _ => by grind
    rw [sum_congr hpt, sum_add, sum_add, sum_add, sum_mul_left, sum_mul_left, sum_const]
  have h2 : sum n (fun i => A i j + c j) = sum n (fun i => A i j) + (n : Int) * c j := by
    rw [sum_add, sum_const]
  have h3 : sum n (fun i => A i k + c k) = sum n (fun i => A i k) + (n : Int) * c k := by
    rw [sum_add, sum_const]
  rw [h1, h2, h3]
  grind

theorem centeredTrace_shift_invariant (n r : Nat) (A : Mat) (c : Nat → Int) :
    centeredTrace n r (fun i j => A i j + c j) = centeredTrace n r A :=
  sum_congr (fun j _ => centeredGram_shift_invariant n A c j j)

theorem centeredGram_diag_eq_centered_sq (n : Nat) (A : Mat) (j : Nat) :
    sum n (fun i => ((n : Int) * A i j - colSum n A j) * ((n : Int) * A i j - colSum n A j)) =
      (n : Int) * centeredGram n A j j := by
  simp only [centeredGram]
  have hpt : ∀ i, i < n →
      ((n : Int) * A i j - colSum n A j) * ((n : Int) * A i j - colSum n A j) =
        ((n : Int) * (n : Int)) * (A i j * A i j) -
        (2 * (n : Int) * colSum n A j) * A i j +
        colSum n A j * colSum n A j := fun i _ => by grind
  rw [sum_congr hpt, sum_add, sum_sub, sum_mul_left, sum_mul_left, sum_const]
  simp only [colSum]
  grind

theorem centeredGram_diag_nonneg (n : Nat) (A : Mat) (j : Nat) :
    0 ≤ centeredGram n A j j := by
  simp only [centeredGram, colSum]
  have h := cauchy_schwarz_ones n (fun i => A i j)
  omega

/-- Exact Krein pairwise-distance to centered-trace master identity over `ℤ`. -/
theorem krein_pairwise_distance_identity (n r : Nat) (σ : Nat → Int) (A : Mat) :
    sum n (fun i => sum n (fun l => kreinQ r σ (fun j => A i j - A l j))) =
      2 * kreinCenteredTrace n r σ A := by
  simp only [kreinQ, kreinCenteredTrace, centeredGram, colSum]
  rw [sum_congr (fun i _ => sum_swap n r (fun l j => σ j * (A i j - A l j) * (A i j - A l j)))]
  rw [sum_swap n r]
  rw [← sum_mul_left]
  apply sum_congr
  intro j _
  have hpt : ∀ i l,
      σ j * (A i j - A l j) * (A i j - A l j) =
        σ j * (A i j * A i j) + σ j * (A l j * A l j) - (2 * σ j) * (A i j * A l j) :=
    fun i l => by grind
  have hstep : sum n (fun i => sum n (fun l => σ j * (A i j - A l j) * (A i j - A l j))) =
      sum n (fun i => sum n (fun l =>
        σ j * (A i j * A i j) + σ j * (A l j * A l j) - (2 * σ j) * (A i j * A l j))) :=
    sum_congr (fun i _ => sum_congr (fun l _ => hpt i l))
  rw [hstep]
  have hs1 : sum n (fun i => sum n (fun l => σ j * (A i j * A i j))) =
      (n : Int) * (σ j * sum n (fun i => A i j * A i j)) := by
    rw [sum_congr (fun i _ => sum_const n (σ j * (A i j * A i j))), sum_mul_left, sum_mul_left]
  have hs2 : sum n (fun i => sum n (fun l => σ j * (A l j * A l j))) =
      (n : Int) * (σ j * sum n (fun l => A l j * A l j)) := by
    rw [sum_const, sum_mul_left]
  have hs3 : sum n (fun i => sum n (fun l => (2 * σ j) * (A i j * A l j))) =
      (2 * σ j) * (sum n (fun i => A i j) * sum n (fun l => A l j)) := by
    rw [sum_congr (fun i _ => sum_mul_left n (2 * σ j) (fun l => A i j * A l j)),
        sum_mul_left, ← sum_mul_sum]
  rw [sum_congr (fun i _ => sum_sub n _ _), sum_sub,
      sum_congr (fun i _ => sum_add n _ _), sum_add, hs1, hs2, hs3]
  grind

/-- Exact Schoenberg-Gram zero-sum identity for arbitrary Krein signature `σ`. -/
theorem schoenberg_gram_identity (n r : Nat) (σ w : Nat → Int) (A : Mat)
    (hw : sum n w = 0) :
    -(sum n (fun i => sum n (fun l => w i * w l * kreinQ r σ (fun j => A i j - A l j)))) =
      2 * kreinQ r σ (fun j => sum n (fun i => w i * A i j)) := by
  simp only [kreinQ]
  have hinner : ∀ i, i < n →
      sum n (fun l => w i * w l * sum r (fun j => σ j * (A i j - A l j) * (A i j - A l j))) =
      sum r (fun j => sum n (fun l => w i * w l * (σ j * (A i j - A l j) * (A i j - A l j)))) := by
    intro i _
    rw [← sum_swap n r]
    apply sum_congr
    intro l _
    rw [← sum_mul_left]
  rw [sum_congr hinner, sum_swap n r, ← sum_neg, ← sum_mul_left]
  apply sum_congr
  intro j _
  have hpt : ∀ i l,
      w i * w l * (σ j * (A i j - A l j) * (A i j - A l j)) =
        σ j * ((w i * A i j * A i j) * w l) +
        σ j * (w i * (w l * A l j * A l j)) -
        (2 * σ j) * ((w i * A i j) * (w l * A l j)) := fun i l => by grind
  have hstep : sum n (fun i => sum n (fun l => w i * w l * (σ j * (A i j - A l j) * (A i j - A l j)))) =
      sum n (fun i => sum n (fun l =>
        σ j * ((w i * A i j * A i j) * w l) +
        σ j * (w i * (w l * A l j * A l j)) -
        (2 * σ j) * ((w i * A i j) * (w l * A l j)))) :=
    sum_congr (fun i _ => sum_congr (fun l _ => hpt i l))
  rw [hstep]
  simp only [sum_sub, sum_add, sum_mul_left, sum_mul_right, hw]
  grind

/-- Positive-signature Schoenberg negative-type theorem (Euclidean / Hilbert spaces). -/
theorem schoenberg_negative_type (n r : Nat) (σ w : Nat → Int) (A : Mat)
    (hσ : ∀ j, j < r → 0 ≤ σ j) (hw : sum n w = 0) :
    sum n (fun i => sum n (fun l => w i * w l * kreinQ r σ (fun j => A i j - A l j))) ≤ 0 := by
  have hid := schoenberg_gram_identity n r σ w A hw
  have hnn : 0 ≤ kreinQ r σ (fun j => sum n (fun i => w i * A i j)) := by
    apply sum_nonneg
    intro j hj
    have hsq : 0 ≤ (sum n (fun i => w i * A i j)) * (sum n (fun i => w i * A i j)) :=
      sq_nonneg _
    have hmul := Int.mul_nonneg (hσ j hj) hsq
    grind
  omega

/-- Negative control: indefinite Krein signature `(1, -1)` violates negative type. -/
theorem krein_indefinite_negative_type_failure :
    ∃ (σ w : Nat → Int) (A : Mat),
      sum 2 w = 0 ∧
      0 < sum 2 (fun i => sum 2 (fun l => w i * w l * kreinQ 2 σ (fun j => A i j - A l j))) := by
  refine ⟨fun j => if j = 0 then 1 else -1,
          fun i => if i = 0 then 1 else -1,
          fun i j => if i = 0 ∧ j = 1 then 1 else 0,
          by decide, by decide⟩

/-! ## Section 3: Two-Regime Box-and-Energy Centered-Gram Master Ceiling -/

def BoxBounded (n r : Nat) (a B : Int) (A : Mat) : Prop :=
  ∀ i, i < n → ∀ j, j < r → a ≤ A i j ∧ A i j ≤ a + B

def RowEnergyCap (n r : Nat) (a D2 : Int) (A : Mat) : Prop :=
  ∀ i, i < n → sum r (fun j => (A i j - a) * (A i j - a)) ≤ D2

def shiftedEnergy (n r : Nat) (a : Int) (A : Mat) : Int :=
  sum n (fun i => sum r (fun j => (A i j - a) * (A i j - a)))

/-- Master box-energy parabola inequality for the centered-Gram trace. -/
theorem box_energy_centered_trace_master {n r : Nat} {a B : Int} {A : Mat}
    (hbox : BoxBounded n r a B A) :
    (r : Int) * (B * B) * centeredTrace n r A ≤
      shiftedEnergy n r a A * ((n : Int) * (r : Int) * (B * B) - shiftedEnergy n r a A) := by
  let X : Mat := fun i j => A i j - a
  have hshift : centeredTrace n r A = centeredTrace n r X := by
    have hA : (fun i j => X i j + a) = A := by
      funext i j; simp only [X]; omega
    have h := centeredTrace_shift_invariant n r X (fun _ => a)
    rwa [hA] at h
  rw [hshift]
  have hQleBS : shiftedEnergy n r a A ≤ B * sum r (fun j => colSum n X j) := by
    simp only [shiftedEnergy, colSum]
    rw [← sum_swap n r, ← sum_mul_left]
    apply sum_le_sum
    intro i hi
    rw [← sum_mul_left]
    apply sum_le_sum
    intro j hj
    have ⟨hlo, hhi⟩ := hbox i hi j hj
    have hxlo : 0 ≤ X i j := by simp only [X]; omega
    have hxhi : X i j ≤ B := by simp only [X]; omega
    have hdiff : 0 ≤ X i j * (B - X i j) := Int.mul_nonneg hxlo (by omega)
    simp only [X] at hdiff ⊢
    grind
  have hQnn : 0 ≤ shiftedEnergy n r a A :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg _))
  have hBSnn : 0 ≤ B * sum r (fun j => colSum n X j) := by omega
  have hQsq : shiftedEnergy n r a A * shiftedEnergy n r a A ≤
      (B * B) * (sum r (fun j => colSum n X j) * sum r (fun j => colSum n X j)) := by
    have h1 : shiftedEnergy n r a A * shiftedEnergy n r a A ≤
        (B * sum r (fun j => colSum n X j)) * (B * sum r (fun j => colSum n X j)) := by
      have hd : 0 ≤ (B * sum r (fun j => colSum n X j) - shiftedEnergy n r a A) *
          (B * sum r (fun j => colSum n X j) + shiftedEnergy n r a A) :=
        Int.mul_nonneg (by omega) (by omega)
      grind
    grind
  have hCS : sum r (fun j => colSum n X j) * sum r (fun j => colSum n X j) ≤
      (r : Int) * sum r (fun j => colSum n X j * colSum n X j) :=
    cauchy_schwarz_ones r (fun j => colSum n X j)
  have hB2nn : 0 ≤ B * B := sq_nonneg B
  have hB2CS := Int.mul_le_mul_of_nonneg_left hCS hB2nn
  have htr : centeredTrace n r X =
      (n : Int) * shiftedEnergy n r a A - sum r (fun j => colSum n X j * colSum n X j) := by
    simp only [centeredTrace, centeredGram, shiftedEnergy]
    rw [sum_sub, sum_mul_left, sum_swap r n]
  have hmul : (r : Int) * (B * B) * centeredTrace n r X =
      (n : Int) * (r : Int) * (B * B) * shiftedEnergy n r a A -
      (B * B) * ((r : Int) * sum r (fun j => colSum n X j * colSum n X j)) := by
    rw [htr]; grind
  have hQle : shiftedEnergy n r a A * shiftedEnergy n r a A ≤
      (B * B) * ((r : Int) * sum r (fun j => colSum n X j * colSum n X j)) :=
    Int.le_trans hQsq (by grind)
  grind

/-- Regime 1 (Popoviciu Dense-Box Ceiling): holds unconditionally for every box-bounded matrix. -/
theorem popoviciu_box_trace_ceiling {n r : Nat} {a B : Int} {A : Mat}
    (hr : 0 < r) (hB : 0 < B) (hbox : BoxBounded n r a B A) :
    4 * centeredTrace n r A ≤ (n : Int) * (n : Int) * (r : Int) * (B * B) := by
  have hm := box_energy_centered_trace_master hbox
  have ham := am_gm_2_int (shiftedEnergy n r a A) ((n : Int) * (r : Int) * (B * B) - shiftedEnergy n r a A)
  have h4 : 4 * ((r : Int) * (B * B) * centeredTrace n r A) ≤
      ((n : Int) * (r : Int) * (B * B)) * ((n : Int) * (r : Int) * (B * B)) := by
    grind
  have hrB2 : 0 < (r : Int) * (B * B) := Int.mul_pos (by omega) (Int.mul_pos hB hB)
  have hfac : (r : Int) * (B * B) * (4 * centeredTrace n r A) ≤
      (r : Int) * (B * B) * ((n : Int) * (n : Int) * (r : Int) * (B * B)) := by
    grind
  by_cases hle : 4 * centeredTrace n r A ≤ (n : Int) * (n : Int) * (r : Int) * (B * B)
  · exact hle
  · exfalso
    have hgt : (n : Int) * (n : Int) * (r : Int) * (B * B) + 1 ≤ 4 * centeredTrace n r A := by omega
    have hbad := Int.mul_le_mul_of_nonneg_left hgt (by omega : 0 ≤ (r : Int) * (B * B))
    grind

/-- Regime 2 (Row-Energy-Capped Ceiling): sharp whenever `2 * D2 ≤ r * B^2`. -/
theorem row_energy_trace_ceiling {n r : Nat} {a B D2 : Int} {A : Mat}
    (hbox : BoxBounded n r a B A) (hcap : RowEnergyCap n r a D2 A)
    (hreg : 2 * D2 ≤ (r : Int) * (B * B)) :
    (r : Int) * (B * B) * centeredTrace n r A ≤
      (n : Int) * (n : Int) * D2 * ((r : Int) * (B * B) - D2) := by
  have hm := box_energy_centered_trace_master hbox
  have hQle : shiftedEnergy n r a A ≤ (n : Int) * D2 := by
    have h1 := sum_le_sum (fun i hi => hcap i hi)
    rwa [sum_const] at h1
  have hQnn : 0 ≤ shiftedEnergy n r a A :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg _))
  have hmono : 0 ≤ ((n : Int) * D2 - shiftedEnergy n r a A) *
      ((n : Int) * (r : Int) * (B * B) - (n : Int) * D2 - shiftedEnergy n r a A) := by
    apply Int.mul_nonneg (by omega)
    have h2 : (n : Int) * (2 * D2) ≤ (n : Int) * ((r : Int) * (B * B)) :=
      Int.mul_le_mul_of_nonneg_left hreg (by omega)
    grind
  grind

/-- Exact sharpness of Regime 1 (balanced binary matrix attains `4 * T2 = n^2 * r * B^2`). -/
theorem box_energy_sharp_regime1 :
    let A : Mat := fun i _ => if i = 0 then 0 else 1
    BoxBounded 2 1 0 1 A ∧ 4 * centeredTrace 2 1 A = 2 * 2 * 1 * (1 * 1) := by
  refine ⟨?_, by decide⟩
  intro i hi j hj
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp

/-- Exact sharpness of Regime 2 (1-hot identity matrix attains `r * B^2 * T2 = n^2 * D2 * (r * B^2 - D2)`). -/
theorem box_energy_sharp_regime2 :
    let A : Mat := fun i j => if i = j then 1 else 0
    BoxBounded 3 3 0 1 A ∧ RowEnergyCap 3 3 0 1 A ∧
    3 * (1 * 1) * centeredTrace 3 3 A = 3 * 3 * 1 * (3 * (1 * 1) - 1) := by
  refine ⟨?_, ?_, by decide⟩
  · intro i hi j hj
    by_cases h : i = j <;> simp [h]
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

/-! ## Section 4: Cross-Domain Specializations of the Master Ceiling -/

/-- Quadratic coordinate-test gap implies exact centered-Gram diagonal lower bound. -/
theorem centeredGram_gt_of_quadratic_gap {n r : Nat} {A : Mat} {Λ : Int}
    (hn : 0 < n)
    (hgap : ∀ (x : Nat → Int) (t : Int),
      (∃ j, j < r ∧ x j ≠ 0) →
      Λ * sum r (fun j => x j * x j) <
        sum n (fun i => (sum r (fun j => A i j * x j) - t) *
                        (sum r (fun j => A i j * x j) - t))) :
    ∀ j, j < r → (n : Int) * Λ < centeredGram n A j j := by
  intro j hj
  let x : Nat → Int := fun k => if k = j then (n : Int) else 0
  have hxne : ∃ k, k < r ∧ x k ≠ 0 := ⟨j, hj, by simp only [x, ↓reduceIte]; omega⟩
  have h1 := hgap x (colSum n A j) hxne
  have hxsq : sum r (fun k => x k * x k) = (n : Int) * (n : Int) := by
    suffices ∀ m, j < m → sum m (fun k => x k * x k) = (n : Int) * (n : Int) from this r hj
    intro m hjm
    induction m with
    | zero => omega
    | succ m ih =>
      simp only [sum]
      by_cases heq : m = j
      · subst heq
        have hz : sum m (fun k => x k * x k) = 0 := by
          rw [← sum_const_zero m]
          apply sum_congr; intro k hk
          have hne : k ≠ m := by omega
          simp [x, hne]
        simp [x, hz]
      · have hlt : j < m := by omega
        simp [x, heq, ih hlt]
  have hrow : ∀ i, i < n → sum r (fun k => A i k * x k) = (n : Int) * A i j := by
    intro i _
    suffices ∀ m, j < m → sum m (fun k => A i k * x k) = (n : Int) * A i j from this r hj
    intro m hjm
    induction m with
    | zero => omega
    | succ m ih =>
      simp only [sum]
      by_cases heq : m = j
      · subst heq
        have hz : sum m (fun k => A i k * x k) = 0 := by
          rw [← sum_const_zero m]
          apply sum_congr; intro k hk
          have hne : k ≠ m := by omega
          simp [x, hne]
        simp [x, hz, Int.mul_comm]
      · have hlt : j < m := by omega
        simp [x, heq, ih hlt]
  have hsum : sum n (fun i => (sum r (fun k => A i k * x k) - colSum n A j) *
      (sum r (fun k => A i k * x k) - colSum n A j)) =
      (n : Int) * centeredGram n A j j := by
    rw [← centeredGram_diag_eq_centered_sq n A j]
    apply sum_congr
    intro i hi
    rw [hrow i hi]
  rw [hxsq, hsum] at h1
  by_cases hlt : (n : Int) * Λ < centeredGram n A j j
  · exact hlt
  · exfalso
    have hle : centeredGram n A j j ≤ (n : Int) * Λ := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ (n : Int))
    grind

/-- Domain 1 (Generalized Entry-Capped Hilbert-Book Obstruction):
    Strictly strengthens the universal slope-`λ` bound whenever entries are capped at `B < D`. -/
theorem hilbert_book_entry_capped_obstruction {n r : Nat} {a B D2 Λ : Int} {A : Mat}
    (hn : 0 < n) (hr : 0 < r) (hB : 0 < B)
    (hbox : BoxBounded n r a B A) (hcap : RowEnergyCap n r a D2 A)
    (hdiag : ∀ j, j < r → (n : Int) * Λ < centeredGram n A j j) :
    4 * Λ < (n : Int) * (B * B) ∧
    (2 * D2 ≤ (r : Int) * (B * B) →
      (r : Int) * (r : Int) * (B * B) * Λ < (n : Int) * D2 * ((r : Int) * (B * B) - D2)) := by
  have htr_gt : (n : Int) * (r : Int) * Λ < centeredTrace n r A := by
    have hs := sum_lt_sum hr hdiag
    rw [sum_const] at hs
    simp only [centeredTrace]
    grind
  constructor
  · have hpop := popoviciu_box_trace_ceiling hr hB hbox
    have h1 : (n : Int) * (r : Int) * (4 * Λ) < (n : Int) * (r : Int) * ((n : Int) * (B * B)) := by
      grind
    have hnr : 0 < (n : Int) * (r : Int) := Int.mul_pos (by omega) (by omega)
    by_cases hlt : 4 * Λ < (n : Int) * (B * B)
    · exact hlt
    · exfalso
      have hge : (n : Int) * (B * B) ≤ 4 * Λ := by omega
      have := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ (n : Int) * (r : Int))
      omega
  · intro hreg
    have hrow := row_energy_trace_ceiling hbox hcap hreg
    have hrB2 : 0 < (r : Int) * (B * B) := Int.mul_pos (by omega) (Int.mul_pos hB hB)
    have h1 : (r : Int) * (B * B) * ((n : Int) * (r : Int) * Λ) <
        (r : Int) * (B * B) * centeredTrace n r A := by
      have hgt : (n : Int) * (r : Int) * Λ + 1 ≤ centeredTrace n r A := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hgt (by omega : 0 ≤ (r : Int) * (B * B))
      grind
    have h2 : (n : Int) * ((r : Int) * (r : Int) * (B * B) * Λ) <
        (n : Int) * ((n : Int) * D2 * ((r : Int) * (B * B) - D2)) := by
      grind
    by_cases hlt : (r : Int) * (r : Int) * (B * B) * Λ <
        (n : Int) * D2 * ((r : Int) * (B * B) - D2)
    · exact hlt
    · exfalso
      have hge : (n : Int) * D2 * ((r : Int) * (B * B) - D2) ≤
          (r : Int) * (r : Int) * (B * B) * Λ := by omega
      have := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ (n : Int))
      omega

/-- Exact recovery of Hilbert-Book universal slope-2 obstruction (`n ≥ max(9, 2r + 3)` and `n(r-1) > 2r^2`). -/
theorem hilbert_book_slope2_recovery {n r : Nat} {D : Int} {A : Mat}
    (hn : 0 < n) (hr : 0 < r) (hD : 0 < D)
    (hnonneg : ∀ i, i < n → ∀ j, j < r → 0 ≤ A i j)
    (hrow : ∀ i, i < n → sum r (fun j => A i j * A i j) ≤ D * D)
    (hgap : ∀ (x : Nat → Int) (t : Int),
      (∃ j, j < r ∧ x j ≠ 0) →
      2 * (D * D) * sum r (fun j => x j * x j) <
        sum n (fun i => (sum r (fun j => A i j * x j) - t) *
                        (sum r (fun j => A i j * x j) - t))) :
    9 ≤ n ∧ (2 ≤ r → 2 * r * r < n * (r - 1)) ∧ max 9 (2 * r + 3) ≤ n := by
  have hbox : BoxBounded n r 0 D A := by
    intro i hi j hj
    refine ⟨hnonneg i hi j hj, ?_⟩
    have hsq : A i j * A i j ≤ sum r (fun k => A i k * A i k) := by
      suffices ∀ m, j < m → A i j * A i j ≤ sum m (fun k => A i k * A i k) from this r hj
      intro m hjm
      induction m with
      | zero => omega
      | succ m ih =>
        simp only [sum]
        by_cases heq : m = j
        · subst heq
          have hnn := sum_sq_nonneg m (fun k => A i k)
          omega
        · have hlt : j < m := by omega
          have h1 := ih hlt
          have h2 : 0 ≤ A i m * A i m := sq_nonneg _
          omega
    have hle : A i j * A i j ≤ D * D := Int.le_trans hsq (hrow i hi)
    by_cases hAd : A i j ≤ D
    · omega
    · exfalso
      have hgt : D + 1 ≤ A i j := by omega
      have hbad : D * D < A i j * A i j := by
        have h1 : 1 ≤ A i j - D := by omega
        have h2 : 1 ≤ A i j + D := by omega
        have hm1 : 1 * (A i j + D) ≤ (A i j - D) * (A i j + D) :=
          Int.mul_le_mul_of_nonneg_right h1 (by omega)
        grind
      omega
  have hcap : RowEnergyCap n r 0 (D * D) A := by
    intro i hi
    have heq : sum r (fun j => (A i j - 0) * (A i j - 0)) = sum r (fun j => A i j * A i j) :=
      sum_congr (fun j _ => by simp)
    rw [heq]; exact hrow i hi
  have hdiag := centeredGram_gt_of_quadratic_gap hn hgap
  have ⟨hpop, hreg⟩ := hilbert_book_entry_capped_obstruction hn hr hD hbox hcap hdiag
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  have hn9 : 9 ≤ n := by
    by_cases h : 9 ≤ n
    · exact h
    · exfalso
      have hle : (n : Int) ≤ 8 := by omega
      have := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ D * D)
      grind
  have hquad : 2 ≤ r → 2 * r * r < n * (r - 1) := by
    intro hr2
    have h2 : 2 * (D * D) ≤ (r : Int) * (D * D) :=
      Int.mul_le_mul_of_nonneg_right (by omega : (2 : Int) ≤ (r : Int)) (by omega : 0 ≤ D * D)
    have hmain := hreg h2
    have hD4 : 0 < (D * D) * (D * D) := Int.mul_pos hD2 hD2
    have hfac : ((D * D) * (D * D)) * (2 * (r : Int) * (r : Int)) <
        ((D * D) * (D * D)) * ((n : Int) * ((r : Int) - 1)) := by
      grind
    by_cases hlt : 2 * (r : Int) * (r : Int) < (n : Int) * ((r : Int) - 1)
    · cases r with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hcast : ((2 * (k + 1) * (k + 1) : Nat) : Int) < ((n * k : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.natCast_add]
          grind
        exact Int.ofNat_lt.mp hcast
    · exfalso
      have hge : (n : Int) * ((r : Int) - 1) ≤ 2 * (r : Int) * (r : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ (D * D) * (D * D))
      omega
  refine ⟨hn9, hquad, ?_⟩
  by_cases hr1 : r = 1
  · subst hr1; omega
  · have hr2 : 2 ≤ r := by omega
    have hq := hquad hr2
    by_cases hlt : 2 * r + 3 ≤ n
    · omega
    · exfalso
      have hle : n ≤ 2 * r + 2 := by omega
      have h1 : n * (r - 1) ≤ (2 * r + 2) * (r - 1) := Nat.mul_le_mul_right (r - 1) hle
      have h2 : (2 * r + 2) * (r - 1) + 2 = 2 * r * r := by
        cases r with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel]
            grind
      omega

/-- Strict improvement under entry cap `B < D`: at `r = 4, λ = 2, D^2 = 2 B^2`,
    standard Hilbert-Book requires only `n ≥ 11`, whereas our entry-capped theorem forces `n ≥ 17`. -/
theorem hilbert_book_strict_cap_improvement {n : Nat} {B : Int} {A : Mat}
    (hn : 0 < n) (hB : 0 < B)
    (hbox : BoxBounded n 4 0 B A) (hcap : RowEnergyCap n 4 0 (2 * (B * B)) A)
    (hdiag : ∀ j, j < 4 → (n : Int) * (4 * (B * B)) < centeredGram n A j j) :
    17 ≤ n := by
  have ⟨hpop, _⟩ := hilbert_book_entry_capped_obstruction hn (by omega) hB hbox hcap hdiag
  have hB2 : 0 < B * B := Int.mul_pos hB hB
  by_cases h17 : 17 ≤ n
  · exact h17
  · exfalso
    have hle : (n : Int) ≤ 16 := by omega
    have := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ B * B)
    grind

/-- Domain 2 (Exact Plotkin & Constant-Weight Johnson Coding Bounds):
    Direct corollaries of the two-regime centered-trace ceiling via Krein distance identity. -/
def hammingDist (r : Nat) (A : Mat) (i l : Nat) : Int :=
  sum r (fun j => (A i j - A l j) * (A i j - A l j))

theorem hamming_sum_eq_two_centeredTrace (n r : Nat) (A : Mat) :
    sum n (fun i => sum n (fun l => hammingDist r A i l)) = 2 * centeredTrace n r A := by
  have hid := krein_pairwise_distance_identity n r (fun _ => 1) A
  have hL : sum n (fun i => sum n (fun l => kreinQ r (fun _ => 1) (fun j => A i j - A l j))) =
      sum n (fun i => sum n (fun l => hammingDist r A i l)) :=
    sum_congr (fun i _ => sum_congr (fun l _ => sum_congr (fun j _ => by grind)))
  have hR : kreinCenteredTrace n r (fun _ => 1) A = centeredTrace n r A :=
    sum_congr (fun j _ => by grind)
  rw [← hL, hid, hR]

theorem min_dist_le_two_centeredTrace {n r : Nat} {A : Mat} {dmin : Int}
    (hmin : ∀ i, i < n → ∀ l, l < n → i ≠ l → dmin ≤ hammingDist r A i l) :
    (n : Int) * ((n : Int) - 1) * dmin ≤ 2 * centeredTrace n r A := by
  rw [← hamming_sum_eq_two_centeredTrace, sum_diag_split]
  have hdiag : sum n (fun i => hammingDist r A i i) = 0 := by
    rw [← sum_const_zero n]
    apply sum_congr; intro i _
    simp only [hammingDist]
    rw [← sum_const_zero r]
    apply sum_congr; intro j _; omega
  rw [hdiag, Int.zero_add]
  have hlb : sum n (fun i => sum n (fun l => if i = l then 0 else dmin)) ≤
      sum n (fun i => sum n (fun l => if i = l then 0 else hammingDist r A i l)) := by
    apply sum_le_sum; intro i hi
    apply sum_le_sum; intro l hl
    by_cases hEq : i = l
    · simp [hEq]
    · simp [hEq, hmin i hi l hl hEq]
  have hcount : sum n (fun i => sum n (fun l => if i = l then 0 else dmin)) =
      (n : Int) * ((n : Int) - 1) * dmin := by
    have hsplit := sum_diag_split n (fun _ _ => dmin)
    simp only [sum_const] at hsplit
    grind
  omega

/-- Exact Plotkin Bound for arbitrary binary codes. -/
theorem plotkin_bound {n r : Nat} {A : Mat} {dmin : Int}
    (hn : 0 < n) (hr : 0 < r)
    (hbin : ∀ i, i < n → ∀ j, j < r → A i j = 0 ∨ A i j = 1)
    (hmin : ∀ i, i < n → ∀ l, l < n → i ≠ l → dmin ≤ hammingDist r A i l) :
    2 * ((n : Int) - 1) * dmin ≤ (n : Int) * (r : Int) := by
  have hbox : BoxBounded n r 0 1 A := by
    intro i hi j hj
    rcases hbin i hi j hj with h0 | h1 <;> omega
  have h1 := min_dist_le_two_centeredTrace hmin
  have h2 := popoviciu_box_trace_ceiling hr (by omega : (0 : Int) < 1) hbox
  have h3 : (n : Int) * (2 * ((n : Int) - 1) * dmin) ≤ (n : Int) * ((n : Int) * (r : Int)) := by
    grind
  by_cases hle : 2 * ((n : Int) - 1) * dmin ≤ (n : Int) * (r : Int)
  · exact hle
  · exfalso
    have hgt : (n : Int) * (r : Int) + 1 ≤ 2 * ((n : Int) - 1) * dmin := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hgt (by omega : 0 ≤ (n : Int))
    grind

/-- Exact Johnson / Bassalygo-Elias Constant-Weight Coding Bound. -/
theorem johnson_constant_weight_bound {n r : Nat} {w dmin : Int} {A : Mat}
    (hn : 0 < n)
    (hbin : ∀ i, i < n → ∀ j, j < r → A i j = 0 ∨ A i j = 1)
    (hwt : ∀ i, i < n → sum r (fun j => A i j) ≤ w)
    (hreg : 2 * w ≤ (r : Int))
    (hmin : ∀ i, i < n → ∀ l, l < n → i ≠ l → dmin ≤ hammingDist r A i l) :
    (r : Int) * ((n : Int) - 1) * dmin ≤ 2 * (n : Int) * w * ((r : Int) - w) := by
  have hbox : BoxBounded n r 0 1 A := by
    intro i hi j hj
    rcases hbin i hi j hj with h0 | h1 <;> omega
  have hcap : RowEnergyCap n r 0 w A := by
    intro i hi
    have heq : sum r (fun j => (A i j - 0) * (A i j - 0)) = sum r (fun j => A i j) := by
      apply sum_congr; intro j hj
      rcases hbin i hi j hj with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [heq]; exact hwt i hi
  have h1 := min_dist_le_two_centeredTrace hmin
  have h2 := row_energy_trace_ceiling hbox hcap (by grind)
  have h2' : (r : Int) * centeredTrace n r A ≤ (n : Int) * (n : Int) * w * ((r : Int) - w) := by
    simpa [Int.mul_one] using h2
  have h3 : (n : Int) * ((r : Int) * ((n : Int) - 1) * dmin) ≤
      (n : Int) * (2 * (n : Int) * w * ((r : Int) - w)) := by
    have hmul := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ (r : Int))
    grind
  by_cases hle : (r : Int) * ((n : Int) - 1) * dmin ≤ 2 * (n : Int) * w * ((r : Int) - w)
  · exact hle
  · exfalso
    have hgt : 2 * (n : Int) * w * ((r : Int) - w) + 1 ≤ (r : Int) * ((n : Int) - 1) * dmin := by
      omega
    have hm := Int.mul_le_mul_of_nonneg_left hgt (by omega : 0 ≤ (n : Int))
    grind

/-! ## Section 5: Rectangular Schatten-4 4-Cycle Hölder Lock, Welch & Sidorenko -/

def matMul (k : Nat) (A B : Mat) : Mat :=
  fun i j => sum k (fun t => A i t * B t j)

def matTrans (A : Mat) : Mat :=
  fun i j => A j i

def matTrace (n : Nat) (A : Mat) : Int :=
  sum n (fun i => A i i)

def frobInner (m n : Nat) (A B : Mat) : Int :=
  sum m (fun i => sum n (fun j => A i j * B i j))

def frobNormSq (m n : Nat) (A : Mat) : Int :=
  frobInner m n A A

def schatten4 (m n : Nat) (A : Mat) : Int :=
  frobNormSq n n (matMul m (matTrans A) A)

theorem frobNormSq_nonneg (m n : Nat) (A : Mat) : 0 ≤ frobNormSq m n A :=
  sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg (A i j)))

theorem schatten4_nonneg (m n : Nat) (A : Mat) : 0 ≤ schatten4 m n A :=
  frobNormSq_nonneg n n _

theorem frob_cauchy_schwarz (m n : Nat) (A B : Mat) :
    frobInner m n A B * frobInner m n A B ≤ frobNormSq m n A * frobNormSq m n B := by
  have h1 : ∀ i, i < m →
      sum n (fun j => A i j * B i j) * sum n (fun j => A i j * B i j) ≤
        sum n (fun j => A i j * A i j) * sum n (fun j => B i j * B i j) :=
    fun i _ => cauchy_schwarz_int n (fun j => A i j) (fun j => B i j)
  -- Direct 2D Lagrange identity: ∑_{i,j} ∑_{u,v} (A_{ij} B_{uv} - A_{uv} B_{ij})^2 ≥ 0
  have hnn : 0 ≤ sum m (fun i => sum n (fun j =>
      sum m (fun u => sum n (fun v =>
        (A i j * B u v - A u v * B i j) * (A i j * B u v - A u v * B i j))))) :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
      sum_nonneg (fun u _ => sum_nonneg (fun v _ => sq_nonneg _))))
  have hexp :
      sum m (fun i => sum n (fun j =>
        sum m (fun u => sum n (fun v =>
          (A i j * B u v - A u v * B i j) * (A i j * B u v - A u v * B i j))))) =
      2 * (frobNormSq m n A * frobNormSq m n B - frobInner m n A B * frobInner m n A B) := by
    have hpt : ∀ i j u v,
        (A i j * B u v - A u v * B i j) * (A i j * B u v - A u v * B i j) =
          (A i j * A i j) * (B u v * B u v) + (B i j * B i j) * (A u v * A u v) -
          2 * ((A i j * B i j) * (A u v * B u v)) := fun i j u v => by grind
    have hs : sum m (fun i => sum n (fun j =>
        sum m (fun u => sum n (fun v =>
          (A i j * B u v - A u v * B i j) * (A i j * B u v - A u v * B i j))))) =
        sum m (fun i => sum n (fun j =>
          sum m (fun u => sum n (fun v =>
            (A i j * A i j) * (B u v * B u v) + (B i j * B i j) * (A u v * A u v) -
            2 * ((A i j * B i j) * (A u v * B u v)))))) :=
      sum_congr (fun i _ => sum_congr (fun j _ =>
        sum_congr (fun u _ => sum_congr (fun v _ => hpt i j u v))))
    rw [hs]
    have hfact : ∀ (P Q : Mat),
        sum m (fun i => sum n (fun j => sum m (fun u => sum n (fun v => P i j * Q u v)))) =
          (sum m (fun i => sum n (fun j => P i j))) *
          (sum m (fun u => sum n (fun v => Q u v))) := by
      intro P Q
      have h1 : ∀ i j, sum m (fun u => sum n (fun v => P i j * Q u v)) =
          P i j * sum m (fun u => sum n (fun v => Q u v)) := by
        intro i j
        rw [← sum_mul_left]
        apply sum_congr; intro u _
        rw [← sum_mul_left]
      simp only [h1, sum_mul_right]
    have hsplit : sum m (fun i => sum n (fun j =>
        sum m (fun u => sum n (fun v =>
          (A i j * A i j) * (B u v * B u v) + (B i j * B i j) * (A u v * A u v) -
          2 * ((A i j * B i j) * (A u v * B u v)))))) =
        sum m (fun i => sum n (fun j => sum m (fun u => sum n (fun v => (A i j * A i j) * (B u v * B u v))))) +
        sum m (fun i => sum n (fun j => sum m (fun u => sum n (fun v => (B i j * B i j) * (A u v * A u v))))) -
        2 * sum m (fun i => sum n (fun j => sum m (fun u => sum n (fun v => (A i j * B i j) * (A u v * B u v))))) := by
      have hA : ∀ i j u,
          sum n (fun v => (A i j * A i j) * (B u v * B u v) + (B i j * B i j) * (A u v * A u v) -
            2 * ((A i j * B i j) * (A u v * B u v))) =
          sum n (fun v => (A i j * A i j) * (B u v * B u v)) +
          sum n (fun v => (B i j * B i j) * (A u v * A u v)) -
          2 * sum n (fun v => (A i j * B i j) * (A u v * B u v)) := by
        intro i j u; rw [sum_sub, sum_add, sum_mul_left n 2]
      simp only [hA, sum_sub, sum_add, sum_mul_left]
    rw [hsplit, hfact, hfact, hfact]
    simp only [frobNormSq, frobInner]
    grind
  clear h1
  omega

theorem trace_mul_eq_frobInner_trans (m n : Nat) (A B : Mat) :
    matTrace m (matMul n A B) = frobInner m n A (matTrans B) := by
  simp only [matTrace, matMul, frobInner, matTrans]

theorem trace_mul_comm (m n : Nat) (A B : Mat) :
    matTrace m (matMul n A B) = matTrace n (matMul m B A) := by
  simp only [matTrace, matMul]
  rw [sum_swap m n]
  apply sum_congr; intro j _
  apply sum_congr; intro i _
  exact Int.mul_comm (A i j) (B j i)

theorem frobInner_trans (m n : Nat) (A B : Mat) :
    frobInner m n A B = frobInner n m (matTrans A) (matTrans B) := by
  simp only [frobInner, matTrans]
  exact sum_swap m n _

theorem frobNormSq_mul_eq_frobInner_gram (m n p : Nat) (A B : Mat) :
    frobNormSq m p (matMul n A B) =
      frobInner n n (matMul m (matTrans A) A) (matMul p B (matTrans B)) := by
  simp only [frobNormSq, frobInner, matMul, matTrans]
  have hL : ∀ i j,
      sum n (fun t => A i t * B t j) * sum n (fun s => A i s * B s j) =
        sum n (fun t => sum n (fun s => (A i t * A i s) * (B t j * B s j))) := by
    intro i j
    rw [sum_mul_sum]
    apply sum_congr; intro t _
    apply sum_congr; intro s _
    grind
  have h1 : sum m (fun i => sum p (fun j =>
      sum n (fun t => A i t * B t j) * sum n (fun s => A i s * B s j))) =
      sum m (fun i => sum p (fun j =>
        sum n (fun t => sum n (fun s => (A i t * A i s) * (B t j * B s j))))) :=
    sum_congr (fun i _ => sum_congr (fun j _ => hL i j))
  rw [h1]
  have h2 : ∀ i,
      sum p (fun j => sum n (fun t => sum n (fun s => (A i t * A i s) * (B t j * B s j)))) =
      sum n (fun t => sum n (fun s => sum p (fun j => (A i t * A i s) * (B t j * B s j)))) := by
    intro i
    rw [sum_swap p n]
    apply sum_congr; intro t _
    rw [sum_swap p n]
  simp only [h2]
  rw [sum_swap m n]
  apply sum_congr; intro t _
  rw [sum_swap m n]
  apply sum_congr; intro s _
  rw [sum_mul_sum]

/-- Exact transpose duality of Schatten-4 / `K_{2,2}` homomorphism counts. -/
theorem schatten4_transpose_duality (m n : Nat) (A : Mat) :
    schatten4 m n A = schatten4 n m (matTrans A) := by
  simp only [schatten4, frobNormSq, frobInner, matMul, matTrans]
  have hL : ∀ j k,
      sum m (fun i => A i j * A i k) * sum m (fun l => A l j * A l k) =
        sum m (fun i => sum m (fun l => (A i j * A l j) * (A i k * A l k))) := by
    intro j k
    rw [sum_mul_sum]
    apply sum_congr; intro i _
    apply sum_congr; intro l _
    grind
  have hR : ∀ i l,
      sum n (fun j => A i j * A l j) * sum n (fun k => A i k * A l k) =
        sum n (fun j => sum n (fun k => (A i j * A l j) * (A i k * A l k))) := by
    intro i l
    rw [sum_mul_sum]
  rw [sum_congr (fun j _ => sum_congr (fun k _ => hL j k))]
  rw [sum_congr (fun i _ => sum_congr (fun l _ => hR i l))]
  have h1 : ∀ j,
      sum n (fun k => sum m (fun i => sum m (fun l => (A i j * A l j) * (A i k * A l k)))) =
      sum m (fun i => sum m (fun l => sum n (fun k => (A i j * A l j) * (A i k * A l k)))) := by
    intro j
    rw [sum_swap n m]
    apply sum_congr; intro i _
    rw [sum_swap n m]
  simp only [h1]
  rw [sum_swap n m]
  apply sum_congr; intro i _
  rw [sum_swap n m]

/-- Frobenius-squared product bound via Schatten-4 moments. -/
theorem frobNormSq_mul_sq_le_schatten4 (m n p : Nat) (A B : Mat) :
    frobNormSq m p (matMul n A B) * frobNormSq m p (matMul n A B) ≤
      schatten4 m n A * schatten4 n p B := by
  rw [frobNormSq_mul_eq_frobInner_gram]
  have hcs := frob_cauchy_schwarz n n (matMul m (matTrans A) A) (matMul p B (matTrans B))
  have hB : frobNormSq n n (matMul p B (matTrans B)) = schatten4 n p B := by
    rw [schatten4_transpose_duality n p B]
    rfl
  rw [hB] at hcs
  exact hcs

/-- Domain 3A (Universal Rectangular 4-Cycle Schatten-4 Hölder Master Inequality):
    Valid for arbitrary conformable rectangular integer matrices `A1, A2, A3, A4`. -/
theorem schatten4_holder_4cycle (n0 n1 n2 n3 : Nat) (A1 A2 A3 A4 : Mat) :
    let T := matTrace n0 (matMul n2 (matMul n1 A1 A2) (matMul n3 A3 A4))
    T * T * T * T ≤
      schatten4 n0 n1 A1 * schatten4 n1 n2 A2 * schatten4 n2 n3 A3 * schatten4 n3 n0 A4 := by
  intro T
  have h1 : T * T ≤ frobNormSq n0 n2 (matMul n1 A1 A2) * frobNormSq n2 n0 (matMul n3 A3 A4) := by
    have htr : T = frobInner n0 n2 (matMul n1 A1 A2) (matTrans (matMul n3 A3 A4)) :=
      trace_mul_eq_frobInner_trans n0 n2 _ _
    rw [htr]
    have hcs := frob_cauchy_schwarz n0 n2 (matMul n1 A1 A2) (matTrans (matMul n3 A3 A4))
    have hf : frobNormSq n0 n2 (matTrans (matMul n3 A3 A4)) = frobNormSq n2 n0 (matMul n3 A3 A4) := by
      exact (frobInner_trans n2 n0 _ _).symm
    rwa [hf] at hcs
  have hT2nn : 0 ≤ T * T := sq_nonneg T
  have hP1nn : 0 ≤ frobNormSq n0 n2 (matMul n1 A1 A2) := frobNormSq_nonneg _ _ _
  have hP2nn : 0 ≤ frobNormSq n2 n0 (matMul n3 A3 A4) := frobNormSq_nonneg _ _ _
  have hsq : (T * T) * (T * T) ≤
      (frobNormSq n0 n2 (matMul n1 A1 A2) * frobNormSq n0 n2 (matMul n1 A1 A2)) *
      (frobNormSq n2 n0 (matMul n3 A3 A4) * frobNormSq n2 n0 (matMul n3 A3 A4)) := by
    have hdiff : 0 ≤ (frobNormSq n0 n2 (matMul n1 A1 A2) * frobNormSq n2 n0 (matMul n3 A3 A4) - T * T) *
        (frobNormSq n0 n2 (matMul n1 A1 A2) * frobNormSq n2 n0 (matMul n3 A3 A4) + T * T) :=
      Int.mul_nonneg (by omega) (Int.add_nonneg (Int.mul_nonneg hP1nn hP2nn) hT2nn)
    grind
  have hA := frobNormSq_mul_sq_le_schatten4 n0 n1 n2 A1 A2
  have hB := frobNormSq_mul_sq_le_schatten4 n2 n3 n0 A3 A4
  have hA_nn : 0 ≤ frobNormSq n0 n2 (matMul n1 A1 A2) * frobNormSq n0 n2 (matMul n1 A1 A2) :=
    sq_nonneg _
  have hB_nn : 0 ≤ frobNormSq n2 n0 (matMul n3 A3 A4) * frobNormSq n2 n0 (matMul n3 A3 A4) :=
    sq_nonneg _
  have hS12_nn : 0 ≤ schatten4 n0 n1 A1 * schatten4 n1 n2 A2 :=
    Int.mul_nonneg (schatten4_nonneg _ _ _) (schatten4_nonneg _ _ _)
  have hmul1 := Int.mul_le_mul_of_nonneg_right hA hB_nn
  have hmul2 := Int.mul_le_mul_of_nonneg_left hB hS12_nn
  have hchain := Int.le_trans hsq (Int.le_trans hmul1 hmul2)
  grind

/-- Domain 3B (Additive 4-Cycle Schatten-4 AM-GM Lock):
    Generalises the Ramsey multiplicity 4-cycle lock to all rectangular integer matrices. -/
theorem schatten4_amgm_4cycle_lock (n0 n1 n2 n3 : Nat) (A1 A2 A3 A4 : Mat) :
    let T := matTrace n0 (matMul n2 (matMul n1 A1 A2) (matMul n3 A3 A4))
    let S := schatten4 n0 n1 A1 + schatten4 n1 n2 A2 + schatten4 n2 n3 A3 + schatten4 n3 n0 A4
    4 * T ≤ S ∧ -S ≤ 4 * T :=
  linear_of_pow4_le_prod4
    (schatten4_nonneg _ _ _) (schatten4_nonneg _ _ _)
    (schatten4_nonneg _ _ _) (schatten4_nonneg _ _ _)
    (schatten4_holder_4cycle n0 n1 n2 n3 A1 A2 A3 A4)

/-- Balanced perturbation: zero row sums and zero column sums on an `m × m` block. -/
def IsBalanced (m : Nat) (Δ : Mat) : Prop :=
  (∀ i, i < m → sum m (fun j => Δ i j) = 0) ∧
  (∀ j, j < m → sum m (fun i => Δ i j) = 0)

def addOnes (Δ : Mat) : Mat := fun i j => 1 + Δ i j

theorem matMul_addOnes (m : Nat) {Δ1 Δ2 : Mat}
    (h1 : IsBalanced m Δ1) (h2 : IsBalanced m Δ2) (i j : Nat) (hi : i < m) (hj : j < m) :
    matMul m (addOnes Δ1) (addOnes Δ2) i j = (m : Int) + matMul m Δ1 Δ2 i j := by
  simp only [matMul, addOnes]
  have hpt : ∀ t, t < m → (1 + Δ1 i t) * (1 + Δ2 t j) = 1 + Δ1 i t + Δ2 t j + Δ1 i t * Δ2 t j :=
    fun t _ => by grind
  rw [sum_congr hpt, sum_add, sum_add, sum_add, sum_const, h1.1 i hi, h2.2 j hj]
  omega

theorem matMul_balanced_left (m : Nat) {Δ1 Δ2 : Mat}
    (h1 : IsBalanced m Δ1) (h2 : IsBalanced m Δ2) :
    IsBalanced m (matMul m Δ1 Δ2) := by
  constructor
  · intro i hi
    simp only [matMul]
    rw [sum_swap m m]
    rw [← sum_const_zero m]
    apply sum_congr; intro t ht
    rw [sum_mul_left, h2.1 t ht, Int.mul_zero]
  · intro j hj
    simp only [matMul]
    rw [sum_swap m m]
    rw [← sum_const_zero m]
    apply sum_congr; intro t ht
    rw [sum_mul_right, h1.2 t ht, Int.zero_mul]

theorem matTrans_balanced (m : Nat) {Δ : Mat} (h : IsBalanced m Δ) :
    IsBalanced m (matTrans Δ) :=
  ⟨h.2, h.1⟩

/-- Orthogonal decomposition of 4-cycle trace for balanced graphon blocks `M_k = J + Δ_k`. -/
theorem balanced_4cycle_trace_decomp (m : Nat) {Δ1 Δ2 Δ3 Δ4 : Mat}
    (h1 : IsBalanced m Δ1) (h2 : IsBalanced m Δ2)
    (h3 : IsBalanced m Δ3) (h4 : IsBalanced m Δ4) :
    matTrace m (matMul m (matMul m (addOnes Δ1) (addOnes Δ2))
                         (matMul m (addOnes Δ3) (addOnes Δ4))) =
      (m : Int) * (m : Int) * (m : Int) * (m : Int) +
      matTrace m (matMul m (matMul m Δ1 Δ2) (matMul m Δ3 Δ4)) := by
  have h12 := matMul_balanced_left m h1 h2
  have h34 := matMul_balanced_left m h3 h4
  have hinner : ∀ i, i < m →
      sum m (fun t => matMul m (addOnes Δ1) (addOnes Δ2) i t *
                      matMul m (addOnes Δ3) (addOnes Δ4) t i) =
      (m : Int) * (m : Int) * (m : Int) +
      sum m (fun t => matMul m Δ1 Δ2 i t * matMul m Δ3 Δ4 t i) := by
    intro i hi
    have hpt : ∀ t, t < m →
        matMul m (addOnes Δ1) (addOnes Δ2) i t * matMul m (addOnes Δ3) (addOnes Δ4) t i =
          (m : Int) * (m : Int) + (m : Int) * matMul m Δ1 Δ2 i t +
          (m : Int) * matMul m Δ3 Δ4 t i +
          matMul m Δ1 Δ2 i t * matMul m Δ3 Δ4 t i := by
      intro t ht
      rw [matMul_addOnes m h1 h2 i t hi ht, matMul_addOnes m h3 h4 t i ht hi]
      grind
    rw [sum_congr hpt, sum_add, sum_add, sum_add, sum_const,
        sum_mul_left, sum_mul_left, h12.1 i hi, h34.2 i hi]
    grind
  change sum m (fun i => sum m (fun t =>
      matMul m (addOnes Δ1) (addOnes Δ2) i t * matMul m (addOnes Δ3) (addOnes Δ4) t i)) =
    (m : Int) * (m : Int) * (m : Int) * (m : Int) +
    sum m (fun i => sum m (fun t => matMul m Δ1 Δ2 i t * matMul m Δ3 Δ4 t i))
  rw [sum_congr hinner, sum_add, sum_const]
  grind

/-- Orthogonal decomposition of `K_{2,2}` Schatten-4 cost `tr((M^T M)^2) = m^4 + S4(Δ)`. -/
theorem balanced_k22_schatten4_decomp (m : Nat) {Δ : Mat} (h : IsBalanced m Δ) :
    schatten4 m m (addOnes Δ) =
      (m : Int) * (m : Int) * (m : Int) * (m : Int) + schatten4 m m Δ := by
  have ht := matTrans_balanced m h
  have hgram := matMul_balanced_left m ht h
  simp only [schatten4, frobNormSq, frobInner]
  have hpt : ∀ i, i < m → ∀ j, j < m →
      matMul m (matTrans (addOnes Δ)) (addOnes Δ) i j *
      matMul m (matTrans (addOnes Δ)) (addOnes Δ) i j =
        (m : Int) * (m : Int) + 2 * (m : Int) * matMul m (matTrans Δ) Δ i j +
        matMul m (matTrans Δ) Δ i j * matMul m (matTrans Δ) Δ i j := by
    intro i hi j hj
    have htr : matTrans (addOnes Δ) = addOnes (matTrans Δ) := rfl
    rw [htr, matMul_addOnes m ht h i j hi hj]
    grind
  have h1 : sum m (fun i => sum m (fun j =>
      matMul m (matTrans (addOnes Δ)) (addOnes Δ) i j *
      matMul m (matTrans (addOnes Δ)) (addOnes Δ) i j)) =
      sum m (fun i => sum m (fun j =>
        (m : Int) * (m : Int) + 2 * (m : Int) * matMul m (matTrans Δ) Δ i j +
        matMul m (matTrans Δ) Δ i j * matMul m (matTrans Δ) Δ i j)) :=
    sum_congr (fun i hi => sum_congr (fun j hj => hpt i hi j hj))
  rw [h1]
  have hzero : sum m (fun i => sum m (fun j => matMul m (matTrans Δ) Δ i j)) = 0 := by
    rw [← sum_const_zero m]
    exact sum_congr (fun i hi => hgram.1 i hi)
  simp only [sum_add, sum_mul_left, sum_const, hzero]
  grind

/-- Domain 3C (General-Order Balanced Non-Negative Graphon 4-Cycle Barrier):
    Formalises the arbitrary-order non-negativity floor and Schatten-4 cost lock. -/
theorem balanced_nonneg_graphon_4cycle_lock (m : Nat) {Δ1 Δ2 Δ3 Δ4 : Mat}
    (h1 : IsBalanced m Δ1) (h2 : IsBalanced m Δ2)
    (h3 : IsBalanced m Δ3) (h4 : IsBalanced m Δ4)
    (hnn1 : ∀ i, i < m → ∀ j, j < m → 0 ≤ addOnes Δ1 i j)
    (hnn2 : ∀ i, i < m → ∀ j, j < m → 0 ≤ addOnes Δ2 i j)
    (hnn3 : ∀ i, i < m → ∀ j, j < m → 0 ≤ addOnes Δ3 i j)
    (hnn4 : ∀ i, i < m → ∀ j, j < m → 0 ≤ addOnes Δ4 i j) :
    let M1 := addOnes Δ1; let M2 := addOnes Δ2
    let M3 := addOnes Δ3; let M4 := addOnes Δ4
    let C4 := matTrace m (matMul m (matMul m M1 M2) (matMul m M3 M4))
    let m4 := (m : Int) * (m : Int) * (m : Int) * (m : Int)
    0 ≤ C4 ∧
    4 * (m4 - C4) ≤
      (schatten4 m m M1 - m4) + (schatten4 m m M2 - m4) +
      (schatten4 m m M3 - m4) + (schatten4 m m M4 - m4) := by
  intro M1 M2 M3 M4 C4 m4
  constructor
  · apply sum_nonneg; intro i hi
    apply sum_nonneg; intro t ht
    apply Int.mul_nonneg
    · apply sum_nonneg; intro s hs
      exact Int.mul_nonneg (hnn1 i hi s hs) (hnn2 s hs t ht)
    · apply sum_nonneg; intro s hs
      exact Int.mul_nonneg (hnn3 t ht s hs) (hnn4 s hs i hi)
  · have hC4 := balanced_4cycle_trace_decomp m h1 h2 h3 h4
    have hS1 := balanced_k22_schatten4_decomp m h1
    have hS2 := balanced_k22_schatten4_decomp m h2
    have hS3 := balanced_k22_schatten4_decomp m h3
    have hS4 := balanced_k22_schatten4_decomp m h4
    have ⟨_, hlow⟩ := schatten4_amgm_4cycle_lock m m m m Δ1 Δ2 Δ3 Δ4
    grind

/-- Tightness witness: 2-part frustrated sign split attains BOTH `C4 = 0` and exact Schatten-4 equality. -/
theorem graphon_4cycle_lock_tight_witness :
    let D : Mat := fun i j => if i = j then 1 else -1
    let Dneg : Mat := fun i j => -(D i j)
    IsBalanced 2 D ∧ IsBalanced 2 Dneg ∧
    (∀ i, i < 2 → ∀ j, j < 2 → 0 ≤ addOnes D i j) ∧
    (∀ i, i < 2 → ∀ j, j < 2 → 0 ≤ addOnes Dneg i j) ∧
    matTrace 2 (matMul 2 (matMul 2 (addOnes Dneg) (addOnes D))
                         (matMul 2 (addOnes D) (addOnes D))) = 0 ∧
    4 * (16 - 0) = (schatten4 2 2 (addOnes Dneg) - 16) +
                   (schatten4 2 2 (addOnes D) - 16) +
                   (schatten4 2 2 (addOnes D) - 16) +
                   (schatten4 2 2 (addOnes D) - 16) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, by decide, by decide⟩
  · intro i hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> decide
  · intro j hj
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl <;> decide
  · intro i hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> decide
  · intro j hj
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl <;> decide
  · intro i hi j hj
    have : i = 0 ∨ i = 1 := by omega
    have : j = 0 ∨ j = 1 := by omega
    rcases ‹i = 0 ∨ i = 1› with rfl | rfl <;> rcases ‹j = 0 ∨ j = 1› with rfl | rfl <;> decide
  · intro i hi j hj
    have : i = 0 ∨ i = 1 := by omega
    have : j = 0 ∨ j = 1 := by omega
    rcases ‹i = 0 ∨ i = 1› with rfl | rfl <;> rcases ‹j = 0 ∨ j = 1› with rfl | rfl <;> decide

/-- Negative control: dropping non-negativity (`M = ((3,-1),(-1,3))`) drives `C4 = -240 < 0`. -/
theorem graphon_4cycle_signed_negative_control :
    let D : Mat := fun i j => if i = j then 2 else -2
    let Dneg : Mat := fun i j => -(D i j)
    matTrace 2 (matMul 2 (matMul 2 (addOnes Dneg) (addOnes D))
                         (matMul 2 (addOnes D) (addOnes D))) = -240 := by
  decide

/-- Rank-diagonal Schatten-4 floor: `r * S4(A) ≥ ||A||_F^4` for every `n × r` matrix. -/
theorem schatten4_ge_frob_sq (n r : Nat) (A : Mat) :
    frobNormSq n r A * frobNormSq n r A ≤ (r : Int) * schatten4 n r A := by
  have hdiag : frobNormSq n r A = sum r (fun j => matMul n (matTrans A) A j j) := by
    simp only [frobNormSq, frobInner, matMul, matTrans]
    exact sum_swap n r _
  have hcs := cauchy_schwarz_ones r (fun j => matMul n (matTrans A) A j j)
  rw [← hdiag] at hcs
  have hle : sum r (fun j => matMul n (matTrans A) A j j * matMul n (matTrans A) A j j) ≤
      schatten4 n r A := by
    simp only [schatten4, frobNormSq, frobInner]
    rw [sum_diag_split]
    have hnn : 0 ≤ sum r (fun i => sum r (fun j =>
        if i = j then 0 else matMul n (matTrans A) A i j * matMul n (matTrans A) A i j)) := by
      apply sum_nonneg; intro i _
      apply sum_nonneg; intro j _
      by_cases hEq : i = j
      · simp [hEq]
      · simp [hEq]; exact sq_nonneg _
    omega
  have hrnn : 0 ≤ (r : Int) := by omega
  exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hle hrnn)

/-- Domain 4 (Exact Integer Welch Coherence Bound):
    Derived directly from `r * S4(A) ≥ ||A||_F^4` + Schatten-4 transpose duality. -/
theorem welch_coherence_bound {n r : Nat} {E μ2 : Int} {A : Mat}
    (hn : 0 < n)
    (hnorm : ∀ i, i < n → sum r (fun j => A i j * A i j) = E)
    (hcoh : ∀ i, i < n → ∀ l, l < n → i ≠ l →
      (sum r (fun j => A i j * A l j)) * (sum r (fun j => A i j * A l j)) ≤ μ2) :
    ((n : Int) - (r : Int)) * (E * E) ≤ (r : Int) * ((n : Int) - 1) * μ2 := by
  have h1 := schatten4_ge_frob_sq n r A
  have hfrob : frobNormSq n r A = (n : Int) * E := by
    simp only [frobNormSq, frobInner]
    rw [sum_congr hnorm, sum_const]
  have hs4_le : schatten4 n r A ≤ (n : Int) * (E * E) + (n : Int) * ((n : Int) - 1) * μ2 := by
    rw [schatten4_transpose_duality n r A]
    simp only [schatten4, frobNormSq, frobInner, matMul, matTrans]
    rw [sum_diag_split]
    have hd : sum n (fun i => sum r (fun j => A i j * A i j) * sum r (fun j => A i j * A i j)) =
        (n : Int) * (E * E) := by
      rw [sum_congr (fun i hi => by rw [hnorm i hi]), sum_const]
    have hoff : sum n (fun i => sum n (fun l =>
        if i = l then 0 else sum r (fun j => A i j * A l j) * sum r (fun j => A i j * A l j))) ≤
        (n : Int) * ((n : Int) - 1) * μ2 := by
      have hle : sum n (fun i => sum n (fun l =>
          if i = l then 0 else sum r (fun j => A i j * A l j) * sum r (fun j => A i j * A l j))) ≤
          sum n (fun i => sum n (fun l => if i = l then 0 else μ2)) := by
        apply sum_le_sum; intro i hi
        apply sum_le_sum; intro l hl
        by_cases hEq : i = l
        · simp [hEq]
        · simp [hEq, hcoh i hi l hl hEq]
      have hcnt : sum n (fun i => sum n (fun l => if i = l then 0 else μ2)) =
          (n : Int) * ((n : Int) - 1) * μ2 := by
        have hsp := sum_diag_split n (fun _ _ => μ2)
        simp only [sum_const] at hsp
        grind
      omega
    omega
  rw [hfrob] at h1
  have hrnn : 0 ≤ (r : Int) := by omega
  have h2 := Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left hs4_le hrnn)
  have h3 : (n : Int) * (((n : Int) - (r : Int)) * (E * E)) ≤
      (n : Int) * ((r : Int) * ((n : Int) - 1) * μ2) := by
    grind
  by_cases hle : ((n : Int) - (r : Int)) * (E * E) ≤ (r : Int) * ((n : Int) - 1) * μ2
  · exact hle
  · exfalso
    have hgt : (r : Int) * ((n : Int) - 1) * μ2 + 1 ≤ ((n : Int) - (r : Int)) * (E * E) := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hgt (by omega : 0 ≤ (n : Int))
    grind

/-- Domain 5 (Exact Sidorenko `K_{2,2}` Closed-4-Walk Lower Bound):
    `n^2 * r^2 * S4(A) ≥ (∑_{i,j} A_{i,j})^4` for every `n × r` integer matrix. -/
theorem sidorenko_k22_closed_4walk (n r : Nat) (A : Mat) :
    let M := sum n (fun i => sum r (fun j => A i j))
    M * M * M * M ≤ (n : Int) * (n : Int) * (r : Int) * (r : Int) * schatten4 n r A := by
  intro M
  have hcs1 : M * M ≤ (r : Int) * sum r (fun j => colSum n A j * colSum n A j) := by
    have hM : M = sum r (fun j => colSum n A j) := sum_swap n r A
    rw [hM]
    exact cauchy_schwarz_ones r (fun j => colSum n A j)
  have hsumG : sum n (fun i => sum n (fun l => matMul r A (matTrans A) i l)) =
      sum r (fun j => colSum n A j * colSum n A j) := by
    simp only [matMul, matTrans, colSum]
    rw [sum_congr (fun i _ => sum_swap n r (fun l j => A i j * A l j))]
    rw [sum_swap n r]
    apply sum_congr; intro j _
    rw [sum_mul_sum]
  have hcs2 : (sum n (fun i => sum n (fun l => matMul r A (matTrans A) i l))) *
      (sum n (fun i => sum n (fun l => matMul r A (matTrans A) i l))) ≤
      (n : Int) * (n : Int) * schatten4 n r A := by
    rw [schatten4_transpose_duality n r A]
    have h1 := cauchy_schwarz_ones n (fun i => sum n (fun l => matMul r A (matTrans A) i l))
    have h2 : sum n (fun i =>
        (sum n (fun l => matMul r A (matTrans A) i l)) *
        (sum n (fun l => matMul r A (matTrans A) i l))) ≤
        (n : Int) * sum n (fun i => sum n (fun l =>
          matMul r A (matTrans A) i l * matMul r A (matTrans A) i l)) := by
      rw [← sum_mul_left]
      exact sum_le_sum (fun i _ => cauchy_schwarz_ones n (fun l => matMul r A (matTrans A) i l))
    have h3 : sum n (fun i => sum n (fun l =>
        matMul r A (matTrans A) i l * matMul r A (matTrans A) i l)) =
        schatten4 r n (matTrans A) := rfl
    rw [h3] at h2
    have h4 := Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ (n : Int)))
    grind
  rw [hsumG] at hcs2
  have hM2nn : 0 ≤ M * M := sq_nonneg M
  have hSnn : 0 ≤ sum r (fun j => colSum n A j * colSum n A j) :=
    sum_sq_nonneg r (fun j => colSum n A j)
  have hsq1 : (M * M) * (M * M) ≤
      ((r : Int) * sum r (fun j => colSum n A j * colSum n A j)) *
      ((r : Int) * sum r (fun j => colSum n A j * colSum n A j)) := by
    have hd : 0 ≤ ((r : Int) * sum r (fun j => colSum n A j * colSum n A j) - M * M) *
        ((r : Int) * sum r (fun j => colSum n A j * colSum n A j) + M * M) :=
      Int.mul_nonneg (by omega) (Int.add_nonneg (Int.mul_nonneg (by omega) hSnn) hM2nn)
    grind
  have hr2nn : 0 ≤ (r : Int) * (r : Int) := sq_nonneg _
  have hmul := Int.mul_le_mul_of_nonneg_left hcs2 hr2nn
  grind

/-- Bridge Theorem: Exact 4th-moment Schatten-4 floor on the centered matrix `X_hat_{ij} = n A_{ij} - S_j`,
    linking the spectral-gap / Hilbert-Book trace directly to row-Gram fourth moments. -/
theorem centered_gram_4th_moment_floor (n r : Nat) (A : Mat) :
    let Xhat : Mat := fun i j => (n : Int) * A i j - colSum n A j
    (n : Int) * (n : Int) * centeredTrace n r A * centeredTrace n r A ≤
      (r : Int) * schatten4 n r Xhat := by
  intro Xhat
  have hfrob : frobNormSq n r Xhat = (n : Int) * centeredTrace n r A := by
    simp only [frobNormSq, frobInner, centeredTrace]
    rw [sum_swap n r, ← sum_mul_left]
    apply sum_congr; intro j _
    exact centeredGram_diag_eq_centered_sq n A j
  have h := schatten4_ge_frob_sq n r Xhat
  rw [hfrob] at h
  grind

end CurvatureMoment
