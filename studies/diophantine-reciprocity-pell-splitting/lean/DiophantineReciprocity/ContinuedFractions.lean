import DiophantineReciprocity.QuadraticReciprocity

/-!
# Continued fractions in exact integers

Convergents, the unimodular matrix product, brackets, best approximation and the palindrome
identities behind the expansion of `√d`. Every inequality is cleared of denominators.
-/

namespace DiophantineReciprocity

/-! ## Two by two integer matrices -/

/-- The matrix with rows `(a, b)` and `(c, d)`. -/
structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

theorem M2.eq_of {x y : M2} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c)
    (h4 : x.d = y.d) : x = y := by
  cases x; cases y; simp only at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl

def M2.one : M2 := ⟨1, 0, 0, 1⟩

def M2.mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def M2.det (x : M2) : Int := x.a * x.d - x.b * x.c

def M2.transpose (x : M2) : M2 := ⟨x.a, x.c, x.b, x.d⟩

theorem M2.mul_assoc (x y z : M2) : (x.mul y).mul z = x.mul (y.mul z) := by
  apply M2.eq_of <;> simp only [M2.mul] <;> grind

theorem M2.one_mul (x : M2) : M2.one.mul x = x := by
  apply M2.eq_of <;> simp only [M2.mul, M2.one] <;> grind

theorem M2.mul_one (x : M2) : x.mul M2.one = x := by
  apply M2.eq_of <;> simp only [M2.mul, M2.one] <;> grind

theorem M2.det_mul (x y : M2) : (x.mul y).det = x.det * y.det := by
  simp only [M2.det, M2.mul]; grind

theorem M2.transpose_mul (x y : M2) :
    (x.mul y).transpose = y.transpose.mul x.transpose := by
  apply M2.eq_of <;> simp only [M2.mul, M2.transpose] <;> grind

/-- The elementary matrix `(t 1; 1 0)` of a quotient `t`. -/
def step (t : Int) : M2 := ⟨t, 1, 1, 0⟩

/-- The ordered product of elementary matrices of a list of quotients. -/
def mat : List Int → M2
  | [] => M2.one
  | t :: l => (step t).mul (mat l)

theorem mat_append (l m : List Int) : mat (l ++ m) = (mat l).mul (mat m) := by
  induction l with
  | nil => rw [List.nil_append, mat, M2.one_mul]
  | cons t l ih => rw [List.cons_append, mat, mat, ih, M2.mul_assoc]

theorem mat_singleton (t : Int) : mat [t] = step t := M2.mul_one _

theorem det_step (t : Int) : (step t).det = -1 := by simp only [M2.det, step]; omega

/-- The product has determinant `(-1)` to the number of quotients. -/
theorem det_mat (l : List Int) : (mat l).det = (-1) ^ l.length := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [mat, M2.det_mul, det_step, ih, List.length_cons, Int.pow_succ]; grind

/-! ## Convergents -/

/-- The state `(pₙ, pₙ₋₁; qₙ, qₙ₋₁)` of the recurrence, with `p₋₁ = 1` and `q₋₁ = 0`. -/
def state (a : Nat → Int) : Nat → M2
  | 0 => ⟨a 0, 1, 1, 0⟩
  | n + 1 => ⟨a (n + 1) * (state a n).a + (state a n).b, (state a n).a,
      a (n + 1) * (state a n).c + (state a n).d, (state a n).c⟩

/-- Numerator `pₙ`. -/
def numer (a : Nat → Int) (n : Nat) : Int := (state a n).a

/-- Denominator `qₙ`. -/
def denom (a : Nat → Int) (n : Nat) : Int := (state a n).c

/-- Previous numerator `pₙ₋₁`, equal to `1` at `n = 0`. -/
def numerPrev (a : Nat → Int) (n : Nat) : Int := (state a n).b

/-- Previous denominator `qₙ₋₁`, equal to `0` at `n = 0`. -/
def denomPrev (a : Nat → Int) (n : Nat) : Int := (state a n).d

theorem numer_zero (a : Nat → Int) : numer a 0 = a 0 := rfl
theorem denom_zero (a : Nat → Int) : denom a 0 = 1 := rfl
theorem numer_one (a : Nat → Int) : numer a 1 = a 1 * a 0 + 1 := rfl
theorem denom_one (a : Nat → Int) : denom a 1 = a 1 := by
  simp [denom, state]
theorem numerPrev_succ (a : Nat → Int) (n : Nat) : numerPrev a (n + 1) = numer a n := rfl
theorem denomPrev_succ (a : Nat → Int) (n : Nat) : denomPrev a (n + 1) = denom a n := rfl

/-- `pₙ₊₂ = aₙ₊₂ pₙ₊₁ + pₙ`. -/
theorem numer_rec (a : Nat → Int) (n : Nat) :
    numer a (n + 2) = a (n + 2) * numer a (n + 1) + numer a n := rfl

/-- `qₙ₊₂ = aₙ₊₂ qₙ₊₁ + qₙ`. -/
theorem denom_rec (a : Nat → Int) (n : Nat) :
    denom a (n + 2) = a (n + 2) * denom a (n + 1) + denom a n := rfl

/-- The first `n + 1` quotients as a list. -/
def quotients (a : Nat → Int) (n : Nat) : List Int := (List.range (n + 1)).map a

/-- **Matrix law**: the product of the elementary matrices is `(pₙ, pₙ₋₁; qₙ, qₙ₋₁)`. -/
theorem mat_quotients (a : Nat → Int) (n : Nat) :
    mat (quotients a n) = ⟨numer a n, numerPrev a n, denom a n, denomPrev a n⟩ := by
  induction n with
  | zero => exact mat_singleton (a 0)
  | succ n ih =>
    have h : quotients a (n + 1) = quotients a n ++ [a (n + 1)] := by
      unfold quotients; rw [List.range_succ, List.map_append]; rfl
    rw [h, mat_append, ih, mat_singleton]
    apply M2.eq_of <;>
      simp only [M2.mul, step, numer, denom, numerPrev, denomPrev, state] <;> grind

/-- **Determinant identity** `pₙ qₙ₋₁ - pₙ₋₁ qₙ = (-1)ⁿ⁻¹`, for every `n ≥ 0`. The exponent
is written `n + 1`, which has the same parity. -/
theorem convergent_det (a : Nat → Int) (n : Nat) :
    numer a n * denomPrev a n - numerPrev a n * denom a n = (-1) ^ (n + 1) := by
  have h := det_mat (quotients a n)
  rw [mat_quotients] at h
  simpa [M2.det, quotients] using h

/-- The determinant identity for two consecutive convergents. -/
theorem convergent_det_succ (a : Nat → Int) (n : Nat) :
    numer a (n + 1) * denom a n - numer a n * denom a (n + 1) = (-1) ^ n := by
  have h := convergent_det a (n + 1)
  rw [numerPrev_succ, denomPrev_succ] at h
  rw [h]; exact neg_one_pow_congr (by omega)

/-- **Exact gap** `|pₙ₊₁/qₙ₊₁ - pₙ/qₙ| = 1/(qₙ qₙ₊₁)`, cleared of denominators. -/
theorem convergent_gap (a : Nat → Int) (n : Nat) :
    (numer a (n + 1) * denom a n - numer a n * denom a (n + 1)).natAbs = 1 := by
  rw [convergent_det_succ]
  rcases neg_one_pow_cases n with h | h <;> rw [h] <;> rfl

/-- `pₙ₊₂ qₙ - pₙ qₙ₊₂ = (-1)ⁿ aₙ₊₂`. -/
theorem convergent_det_two (a : Nat → Int) (n : Nat) :
    numer a (n + 2) * denom a n - numer a n * denom a (n + 2) = (-1) ^ n * a (n + 2) := by
  rw [← convergent_det_succ a n, numer_rec, denom_rec]; grind

/-- Common divisors of `pₙ` and `qₙ` are units. -/
theorem convergent_common_divisor (a : Nat → Int) (n : Nat) {g : Int} (h1 : g ∣ numer a n)
    (h2 : g ∣ denom a n) : g ∣ 1 := by
  obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2
  have h := convergent_det a n
  rw [hu, hv] at h
  have h4 : g * (u * denomPrev a n - numerPrev a n * v) =
      g * u * denomPrev a n - numerPrev a n * (g * v) := by grind
  rcases neg_one_pow_cases (n + 1) with h3 | h3 <;> rw [h3] at h
  · exact ⟨u * denomPrev a n - numerPrev a n * v, by omega⟩
  · exact ⟨-(u * denomPrev a n - numerPrev a n * v), by rw [Int.mul_neg]; omega⟩

/-- **Coprimality** `gcd(pₙ, qₙ) = 1`. -/
theorem convergent_coprime (a : Nat → Int) (n : Nat) : Int.gcd (numer a n) (denom a n) = 1 := by
  have h := convergent_common_divisor a n (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h)

/-- Every quotient after the first is at least one. -/
def Regular (a : Nat → Int) : Prop := ∀ n, 1 ≤ a (n + 1)

theorem denom_pos_and_mono {a : Nat → Int} (h : Regular a) (n : Nat) :
    1 ≤ denom a n ∧ denom a n ≤ denom a (n + 1) := by
  induction n with
  | zero => rw [denom_zero, denom_one]; exact ⟨by omega, h 0⟩
  | succ n ih =>
    refine ⟨by omega, ?_⟩
    rw [denom_rec]
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a (n + 2) from h (n + 1))
      (show 0 ≤ denom a (n + 1) by omega)
    omega

theorem denom_pos {a : Nat → Int} (h : Regular a) (n : Nat) : 1 ≤ denom a n :=
  (denom_pos_and_mono h n).1

/-- Denominators never decrease. -/
theorem denom_mono {a : Nat → Int} (h : Regular a) (n : Nat) : denom a n ≤ denom a (n + 1) :=
  (denom_pos_and_mono h n).2

/-- From index one on, denominators grow strictly. -/
theorem denom_strict {a : Nat → Int} (h : Regular a) (n : Nat) :
    denom a (n + 1) < denom a (n + 2) := by
  rw [denom_rec]
  have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a (n + 2) from h (n + 1))
    (show 0 ≤ denom a (n + 1) by have := denom_pos h (n + 1); omega)
  have := denom_pos h n
  omega

/-- Strict growth can fail at the first step: `q₀ = q₁ = 1` when `a₁ = 1`. -/
theorem denom_not_strict_at_zero : denom (fun _ => 1) 0 = denom (fun _ => 1) 1 := by decide

/-! ## A finite continued fraction seen from one of its convergents -/

/-- The product of the elementary matrices of `aₙ₊₁, ..., aₙ₊ₖ`. -/
def block (a : Nat → Int) (n : Nat) : Nat → M2
  | 0 => M2.one
  | k + 1 => (block a n k).mul (step (a (n + k + 1)))

theorem state_add (a : Nat → Int) (n k : Nat) :
    state a (n + k) = (state a n).mul (block a n k) := by
  induction k with
  | zero => exact (M2.mul_one _).symm
  | succ k ih =>
    rw [block, ← M2.mul_assoc, ← ih, ← Nat.add_assoc]
    apply M2.eq_of <;> simp only [M2.mul, step, state] <;> grind

theorem block_bounds {a : Nat → Int} (h : Regular a) (n k : Nat) :
    (block a n (k + 1)).c ≤ (block a n (k + 1)).a ∧ 1 ≤ (block a n (k + 1)).c ∧
      (block a n (k + 1)).d ≤ (block a n (k + 1)).b ∧ 0 ≤ (block a n (k + 1)).d := by
  induction k with
  | zero =>
    have := h n
    simp only [block, M2.mul, M2.one, step, Nat.add_zero]; omega
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have h5 := h (n + k + 1)
    rw [block]
    generalize block a n (k + 1) = m at h1 h2 h3 h4 ⊢
    simp only [M2.mul, step]
    have e : n + (k + 1) + 1 = n + k + 1 + 1 := by omega
    rw [e]
    generalize a (n + k + 1 + 1) = t at h5 ⊢
    have h6 := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ t by omega)
    have h7 := Int.mul_le_mul_of_nonneg_left h5 (show 0 ≤ m.c by omega)
    omega

/-- The distance `(-1)ⁿ (x qₙ - pₙ) Y` from the convergent `n` to `x = pₘ/qₘ = X/Y`. -/
def gapTo (a : Nat → Int) (n k : Nat) : Int := (block a n k).c

theorem gapTo_nonneg {a : Nat → Int} (h : Regular a) (n k : Nat) : 0 ≤ gapTo a n k := by
  match k with
  | 0 => exact Int.le_refl 0
  | k + 1 => have := (block_bounds h n k).2.1; unfold gapTo; omega

theorem gapTo_pos {a : Nat → Int} (h : Regular a) (n k : Nat) : 1 ≤ gapTo a n (k + 1) :=
  (block_bounds h n k).2.1

/-- **Exact error**: `pₘ qₙ - pₙ qₘ = (-1)ⁿ g` with `g = gapTo a n (m - n) ≥ 0`. -/
theorem exact_error (a : Nat → Int) (n k : Nat) :
    numer a (n + k) * denom a n - numer a n * denom a (n + k) = (-1) ^ n * gapTo a n k := by
  have h := convergent_det a n
  have h2 : (-1 : Int) ^ n = -(-1) ^ (n + 1) := by rw [Int.pow_succ]; omega
  unfold numer denom gapTo numerPrev denomPrev at *
  rw [h2, ← h, state_add]
  simp only [M2.mul]; grind

/-- **Bracket, lower side**: convergents of even index are at most the value. -/
theorem even_convergent_le {a : Nat → Int} (h : Regular a) {n : Nat} (hn : n % 2 = 0) (k : Nat) :
    numer a n * denom a (n + k) ≤ numer a (n + k) * denom a n := by
  have h1 := exact_error a n k
  have h2 := gapTo_nonneg h n k
  rw [neg_one_pow_even hn] at h1; omega

/-- **Bracket, upper side**: convergents of odd index are at least the value. -/
theorem odd_convergent_ge {a : Nat → Int} (h : Regular a) {n : Nat} (hn : n % 2 = 1) (k : Nat) :
    numer a (n + k) * denom a n ≤ numer a n * denom a (n + k) := by
  have h1 := exact_error a n k
  have h2 := gapTo_nonneg h n k
  rw [neg_one_pow_odd hn] at h1; omega

/-- Before the last quotient both bracket inequalities are strict. -/
theorem convergent_ne_value {a : Nat → Int} (h : Regular a) (n k : Nat) :
    numer a (n + (k + 1)) * denom a n ≠ numer a n * denom a (n + (k + 1)) := by
  have h1 := exact_error a n (k + 1)
  have h2 := gapTo_pos h n k
  rcases neg_one_pow_cases n with h3 | h3 <;> rw [h3] at h1 <;> omega

/-! ## Best approximation -/

/-- If `p/q` and `p'/q'` are neighbours with determinant one and `r/s` lies strictly between
them, then `s ≥ q + q'`. -/
theorem denominator_between {p q p' q' r s : Int} (hdet : p' * q - p * q' = 1)
    (h1 : p * s < r * q) (h2 : r * q' < p' * s) (hq : 0 ≤ q) (hq' : 0 ≤ q') : q + q' ≤ s := by
  have h3 : s = (p' * s - r * q') * q + (r * q - p * s) * q' := by
    have : s = s * (p' * q - p * q') := by rw [hdet, Int.mul_one]
    grind
  have h4 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ p' * s - r * q' by omega) hq
  have h5 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ r * q - p * s by omega) hq'
  omega

/-- The mediant `(p + p')/(q + q')` lies strictly between the neighbours, so the bound is
attained. -/
theorem mediant_between {p q p' q' : Int} (hdet : p' * q - p * q' = 1) :
    p * (q + q') < (p + p') * q ∧ (p + p') * q' < p' * (q + q') := by
  constructor <;> grind

theorem second_kind_core {p q p' q' u v r s δ : Int} (hδ : δ = 1 ∨ δ = -1)
    (hdet : p' * q - p * q' = δ) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < s)
    (hs' : s < q') :
    u ≤ ((s * (u * p' + v * p) - r * (u * q' + v * q)).natAbs : Int) := by
  obtain ⟨α, hα⟩ : ∃ α, α = δ * (p' * s - q' * r) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = δ * (q * r - p * s) := ⟨_, rfl⟩
  have hsq : δ * δ = 1 := by rcases hδ with h | h <;> rw [h] <;> rfl
  have e1 : s = α * q + β * q' := by
    have : s = s * (δ * δ) := by rw [hsq, Int.mul_one]
    grind
  have e2 : s * (u * p' + v * p) - r * (u * q' + v * q) = δ * (α * u - β * v) := by
    have : s * (u * p' + v * p) - r * (u * q' + v * q) =
        (δ * δ) * (s * (u * p' + v * p) - r * (u * q' + v * q)) := by rw [hsq, Int.one_mul]
    grind
  have key : u ≤ α * u - β * v ∨ u ≤ -(α * u - β * v) := by
    by_cases ha : 1 ≤ α
    · by_cases hb : 1 ≤ β
      · exfalso
        have h1 := Int.mul_nonneg (show 0 ≤ α by omega) hq
        have h2 := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ q' by omega)
        omega
      · have h1 := Int.mul_le_mul_of_nonneg_right ha hu
        have h2 := Int.mul_nonneg (show 0 ≤ -β by omega) hv
        rw [Int.neg_mul] at h2; omega
    · by_cases hb : 1 ≤ β
      · by_cases ha0 : α = 0
        · exfalso
          have h2 := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ q' by omega)
          rw [ha0] at e1; omega
        · have h1 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ -α by omega) hu
          have h2 := Int.mul_nonneg (show 0 ≤ β by omega) hv
          rw [Int.neg_mul] at h1; omega
      · exfalso
        have h1 := Int.mul_nonneg (show 0 ≤ -α by omega) hq
        have h2 := Int.mul_nonneg (show 0 ≤ -β by omega) (show 0 ≤ q' by omega)
        rw [Int.neg_mul] at h1 h2; omega
  rw [e2]
  rcases hδ with h | h <;> rw [h] <;> omega

theorem value_decomposition (a : Nat → Int) (n k : Nat) :
    numer a (n + (k + 1)) = gapTo a n (k + 1) * numer a (n + 1) +
        gapTo a (n + 1) k * numer a n ∧
      denom a (n + (k + 1)) = gapTo a n (k + 1) * denom a (n + 1) +
        gapTo a (n + 1) k * denom a n := by
  have h1 := exact_error a n (k + 1)
  have h2 := exact_error a (n + 1) k
  have h3 := convergent_det_succ a n
  have e : n + 1 + k = n + (k + 1) := by omega
  rw [e, Int.pow_succ] at h2
  have hsq : ((-1 : Int) ^ n) * ((-1) ^ n) = 1 := by
    rcases neg_one_pow_cases n with h | h <;> rw [h] <;> rfl
  generalize (-1 : Int) ^ n = δ at *
  generalize numer a (n + (k + 1)) = X at *
  generalize denom a (n + (k + 1)) = Y at *
  generalize gapTo a n (k + 1) = u at *
  generalize gapTo a (n + 1) k = v at *
  constructor
  · have : X = (δ * δ) * X := by rw [hsq, Int.one_mul]
    grind
  · have : Y = (δ * δ) * Y := by rw [hsq, Int.one_mul]
    grind

theorem gap_natAbs {a : Nat → Int} (h : Regular a) (n k : Nat) :
    ((denom a n * numer a (n + k) - numer a n * denom a (n + k)).natAbs : Int) =
      gapTo a n k := by
  have h1 := exact_error a n k
  have h2 := gapTo_nonneg h n k
  rw [Int.mul_comm (denom a n)]
  rcases neg_one_pow_cases n with h3 | h3 <;> rw [h3] at h1 <;> omega

/-- **Lagrange's best approximation theorem.** Let `x = X/Y` be a finite continued fraction
and `n` an index before the last one. If `0 < s < qₙ₊₁` then `|s x - r| ≥ |qₙ x - pₙ|`. -/
theorem best_approximation {a : Nat → Int} (h : Regular a) (n k : Nat) {r s : Int} (hs : 0 < s)
    (hs' : s < denom a (n + 1)) :
    (denom a n * numer a (n + (k + 1)) - numer a n * denom a (n + (k + 1))).natAbs ≤
      (s * numer a (n + (k + 1)) - r * denom a (n + (k + 1))).natAbs := by
  have h1 := gap_natAbs h n (k + 1)
  have h2 := value_decomposition a n k
  have h3 := second_kind_core (r := r) (neg_one_pow_cases n) (convergent_det_succ a n)
    (Int.le_trans (by decide) (denom_pos h n)) (gapTo_nonneg h n (k + 1))
    (gapTo_nonneg h (n + 1) k) hs hs'
  rw [← h2.1, ← h2.2] at h3
  omega

/-- Two-sided size of the error: `1/(qₙ (qₙ + qₙ₊₁)) ≤ |x - pₙ/qₙ| ≤ 1/(qₙ qₙ₊₁)`, cleared of
denominators. -/
theorem error_bounds {a : Nat → Int} (h : Regular a) (n k : Nat) :
    gapTo a n (k + 1) * denom a (n + 1) ≤ denom a (n + (k + 1)) ∧
      denom a (n + (k + 1)) ≤ gapTo a n (k + 1) * (denom a n + denom a (n + 1)) := by
  have h2 := (value_decomposition a n k).2
  have hq := denom_pos h n
  have h3 := Int.mul_nonneg (gapTo_nonneg h (n + 1) k) (show 0 ≤ denom a n by omega)
  have h4 : gapTo a (n + 1) k ≤ gapTo a n (k + 1) := by
    match k with
    | 0 => have := gapTo_pos h n 0; have e : gapTo a (n + 1) 0 = 0 := rfl; omega
    | k + 1 =>
      -- the gap after `n` is a positive combination of the two later gaps
      have e1 := exact_error a n (k + 1 + 1)
      have e2 := exact_error a (n + 1) (k + 1)
      have e3 := exact_error a (n + 2) k
      have e : n + 1 + (k + 1) = n + (k + 1 + 1) := by omega
      have e' : n + 2 + k = n + (k + 1 + 1) := by omega
      rw [e, Int.pow_succ] at e2
      rw [e', Int.pow_succ, Int.pow_succ, numer_rec, denom_rec] at e3
      have h5 := gapTo_nonneg h (n + 2) k
      have h6 := gapTo_nonneg h (n + 1) (k + 1)
      have h7 := Int.mul_le_mul_of_nonneg_right (h (n + 1)) h6
      have h8 : gapTo a n (k + 1 + 1) =
          a (n + 1 + 1) * gapTo a (n + 1) (k + 1) + gapTo a (n + 2) k := by
        rcases neg_one_pow_cases n with h9 | h9 <;> rw [h9] at e1 e2 e3 <;> grind
      omega
  have h5 := Int.mul_le_mul_of_nonneg_right h4 (show 0 ≤ denom a n by omega)
  rw [Int.mul_add]
  omega

/-- **Denominator barrier.** If `r/s` is strictly closer to `x` than the convergent `pₙ/qₙ`,
then `2 s > qₙ₊₁`; and `s > qₙ` whenever `qₙ < qₙ₊₁`. -/
theorem closer_needs_larger_denominator {a : Nat → Int} (h : Regular a) (n k : Nat) {r s : Int}
    (hs : 0 < s)
    (hc : denom a n * ((s * numer a (n + (k + 1)) - r * denom a (n + (k + 1))).natAbs : Int) <
      s * ((denom a n * numer a (n + (k + 1)) - numer a n * denom a (n + (k + 1))).natAbs : Int)) :
    denom a (n + 1) < 2 * s ∧ (denom a n < denom a (n + 1) → denom a n < s) := by
  have hq := denom_pos h n
  constructor
  · have hu := gap_natAbs h n (k + 1)
    have hY := (error_bounds h n k).1
    have hup := gapTo_pos h n k
    have hs1 := exact_error a n (k + 1)
    rw [hu] at hc
    generalize gapTo a n (k + 1) = u at *
    generalize numer a (n + (k + 1)) = X at *
    generalize denom a (n + (k + 1)) = Y at *
    generalize numer a n = p at *
    generalize denom a (n + 1) = q' at *
    generalize denom a n = q at *
    have hY0 : 0 ≤ Y ∨ Y < 0 := by omega
    -- the triangle identity `Y (r q - p s) = s (q X - p Y) - q (s X - r Y)`
    have e : Y * (r * q - p * s) = s * (q * X - p * Y) - q * (s * X - r * Y) := by grind
    obtain ⟨z, hz⟩ : ∃ z, z = s * X - r * Y := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = r * q - p * s := ⟨_, rfl⟩
    have hq' : q' * u ≤ Y := by rw [Int.mul_comm]; exact hY
    have ht0 : t ≠ 0 := by
      intro h0
      rw [← ht, h0, ← hz, Int.mul_zero] at e
      have e2 : q * z = s * (q * X - p * Y) := by omega
      have e3 : q * (z.natAbs : Int) = s * u := by
        have e4 : (q * z).natAbs = (s * (q * X - p * Y)).natAbs := by rw [e2]
        rw [Int.natAbs_mul, Int.natAbs_mul] at e4
        have e5 : ((q.natAbs * z.natAbs : Nat) : Int) =
            ((s.natAbs * (q * X - p * Y).natAbs : Nat) : Int) := by rw [e4]
        rw [Int.natCast_mul, Int.natCast_mul, hu] at e5
        have e6 : (q.natAbs : Int) = q := by omega
        have e7 : (s.natAbs : Int) = s := by omega
        rw [e6, e7] at e5; exact e5
      rw [← hz] at hc; omega
    have h1 : Y ≤ ((Y * t).natAbs : Int) := by
      rw [Int.natAbs_mul, Int.natCast_mul]
      have h2 : (1 : Int) ≤ (t.natAbs : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_left h2 (show 0 ≤ (Y.natAbs : Int) by omega)
      omega
    have h3 : ((Y * t).natAbs : Int) ≤ s * u + q * (z.natAbs : Int) := by
      have h4 : (s * (q * X - p * Y)).natAbs = s.natAbs * (q * X - p * Y).natAbs :=
        Int.natAbs_mul _ _
      have h5 : (q * z).natAbs = q.natAbs * z.natAbs := Int.natAbs_mul _ _
      have h6 : ((s * (q * X - p * Y)).natAbs : Int) = s * u := by
        rw [h4, Int.natCast_mul, hu]
        have e7 : (s.natAbs : Int) = s := by omega
        rw [e7]
      have h7 : ((q * z).natAbs : Int) = q * (z.natAbs : Int) := by
        rw [h5, Int.natCast_mul]
        have e6 : (q.natAbs : Int) = q := by omega
        rw [e6]
      rw [← ht, ← hz] at e
      rw [e]; omega
    rw [← hz] at hc
    by_cases h8 : q' < 2 * s
    · exact h8
    · exfalso
      have h9 := Int.mul_le_mul_of_nonneg_right (show 2 * s ≤ q' by omega) (show 0 ≤ u by omega)
      have h10 : 2 * s * u = 2 * (s * u) := Int.mul_assoc _ _ _
      omega
  · intro hlt
    by_cases h1 : denom a n < s
    · exact h1
    · exfalso
      have h2 := best_approximation h n k (r := r) hs (by omega)
      have h3 := Int.mul_le_mul (show s ≤ denom a n by omega) (Int.ofNat_le.mpr h2)
        (Int.natCast_nonneg _) (show 0 ≤ denom a n by omega)
      omega

/-- The extra hypothesis `qₙ < qₙ₊₁` is needed: for `x = [0; 1, 2] = 2/3` the integer `1/1` is
strictly closer than the convergent `0/1` and has the same denominator. -/
theorem first_index_exception :
    let a : Nat → Int := fun n => if n = 0 then 0 else if n = 1 then 1 else 2
    numer a 2 = 2 ∧ denom a 2 = 3 ∧
      denom a 0 * ((1 * numer a 2 - 1 * denom a 2).natAbs : Int) <
        1 * ((denom a 0 * numer a 2 - numer a 0 * denom a 2).natAbs : Int) ∧
      ¬ denom a 0 < 1 := by decide

/-- The barrier `2 s > qₙ₊₁` is sharp: for `x = [0; 3] = 1/3` the fraction `1/2` is strictly
closer than `0/1`, and `2 · 2 = q₁ + 1`. -/
theorem barrier_sharp :
    let a : Nat → Int := fun n => if n = 0 then 0 else 3
    numer a 1 = 1 ∧ denom a 1 = 3 ∧
      denom a 0 * ((2 * numer a 1 - 1 * denom a 1).natAbs : Int) <
        2 * ((denom a 0 * numer a 1 - numer a 0 * denom a 1).natAbs : Int) ∧
      2 * 2 = denom a 1 + 1 := by decide

/-- Neighbouring semiconvergents `(t pₙ₊₁ + pₙ)/(t qₙ₊₁ + qₙ)` keep determinant `±1` with
the convergent `n + 1`, so each is in lowest terms. -/
theorem semiconvergent_det (a : Nat → Int) (n : Nat) (t : Int) :
    numer a (n + 1) * (t * denom a (n + 1) + denom a n) -
      (t * numer a (n + 1) + numer a n) * denom a (n + 1) = (-1) ^ n := by
  rw [← convergent_det_succ a n]; grind

/-- Any fraction strictly between a convergent of even index and the next one has denominator
at least `qₙ + qₙ₊₁`. -/
theorem semiconvergent_barrier {a : Nat → Int} (h : Regular a) {n : Nat} (hn : n % 2 = 0)
    {r s : Int} (h1 : numer a n * s < r * denom a n)
    (h2 : r * denom a (n + 1) < numer a (n + 1) * s) :
    denom a n + denom a (n + 1) ≤ s := by
  have h3 := convergent_det_succ a n
  rw [neg_one_pow_even hn] at h3
  have h4 := denom_pos h n
  have h5 := denom_pos h (n + 1)
  exact denominator_between h3 h1 h2 (by omega) (by omega)

/-- The same barrier when the convergent has odd index and lies above. -/
theorem semiconvergent_barrier_odd {a : Nat → Int} (h : Regular a) {n : Nat} (hn : n % 2 = 1)
    {r s : Int} (h1 : r * denom a n < numer a n * s)
    (h2 : numer a (n + 1) * s < r * denom a (n + 1)) :
    denom a n + denom a (n + 1) ≤ s := by
  have h3 := convergent_det_succ a n
  rw [neg_one_pow_odd hn] at h3
  have h4 := denom_pos h n
  have h5 := denom_pos h (n + 1)
  have := denominator_between (p := numer a (n + 1)) (q := denom a (n + 1)) (p' := numer a n)
    (q' := denom a n) (r := r) (s := s) (by omega) h2 h1 (by omega) (by omega)
  omega

/-! ## Palindromes and `√d` -/

/-- Reversing the quotients transposes the matrix. -/
theorem mat_reverse (l : List Int) : mat l.reverse = (mat l).transpose := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.reverse_cons, mat_append, ih, mat_singleton, mat, M2.transpose_mul]; rfl

/-- A palindrome has a symmetric matrix. -/
theorem palindrome_symmetric {w : List Int} (h : w.reverse = w) : (mat w).b = (mat w).c := by
  have h1 := mat_reverse w
  rw [h] at h1
  have h2 : (mat w).b = (mat w).transpose.b := by rw [← h1]
  exact h2

/-- `√d = [a₀; w, a₀ + √d]` for a palindrome `w`. With `mat w = (A B; B C)` this says
`d A = a₀² A + 2 a₀ B + C`. -/
def SqrtPeriod (d a₀ : Int) (w : List Int) : Prop :=
  w.reverse = w ∧ d * (mat w).a = a₀ * a₀ * (mat w).a + 2 * a₀ * (mat w).b + (mat w).d

instance (d a₀ : Int) (w : List Int) : Decidable (SqrtPeriod d a₀ w) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The convergent just before the end of the period. -/
def periodNumer (a₀ : Int) (w : List Int) : Int := (mat (a₀ :: w)).a

/-- Its denominator. -/
def periodDenom (a₀ : Int) (w : List Int) : Int := (mat (a₀ :: w)).c

/-- The fixed-point equation. Writing `θ = √d`, the identity
`θ (C' (a₀ + θ) + D') = A' (a₀ + θ) + B'` holds with `(A' B'; C' D') = mat (a₀ :: w)`; the two
conjuncts are its rational part and its `θ` part. -/
theorem sqrt_fixed_point {d a₀ : Int} {w : List Int} (h : SqrtPeriod d a₀ w) :
    d * (mat (a₀ :: w)).c = (mat (a₀ :: w)).a * a₀ + (mat (a₀ :: w)).b ∧
      (mat (a₀ :: w)).c * a₀ + (mat (a₀ :: w)).d = (mat (a₀ :: w)).a := by
  have h1 := palindrome_symmetric h.1
  have h2 := h.2
  simp only [mat, M2.mul, step]
  constructor <;> grind

/-- **Palindrome identity**: the period convergent satisfies `p² - d q² = (-1)^(|w|+1)`. -/
theorem palindrome_pell {d a₀ : Int} {w : List Int} (h : SqrtPeriod d a₀ w) :
    periodNumer a₀ w * periodNumer a₀ w - d * (periodDenom a₀ w * periodDenom a₀ w) =
      (-1) ^ (w.length + 1) := by
  have h1 := palindrome_symmetric h.1
  have h2 := h.2
  have h3 := det_mat w
  rw [Int.pow_succ, ← h3]
  simp only [periodNumer, periodDenom, mat, M2.mul, step, M2.det]; grind

/-- The symmetric period matrix `(d q, p; p, q)` of `a₀, w, a₀`. -/
theorem palindrome_matrix {d a₀ : Int} {w : List Int} (h : SqrtPeriod d a₀ w) :
    mat (a₀ :: w ++ [a₀]) = ⟨d * periodDenom a₀ w, periodNumer a₀ w, periodNumer a₀ w,
      periodDenom a₀ w⟩ := by
  have h1 := palindrome_symmetric h.1
  have h2 := h.2
  rw [mat_append, mat_singleton]
  apply M2.eq_of <;> simp only [periodNumer, periodDenom, mat, M2.mul, step] <;> grind

/-- The quotients `a₀, w, 2a₀, w, ..., 2a₀, w` with `k` further periods. -/
def periods (a₀ : Int) (w : List Int) : Nat → List Int
  | 0 => a₀ :: w
  | k + 1 => periods a₀ w k ++ (2 * a₀ :: w)

/-- **Period law**: one more period multiplies the matrix on the left by `(p, d q; q, p)`. -/
theorem periods_succ {d a₀ : Int} {w : List Int} (h : SqrtPeriod d a₀ w) (k : Nat) :
    mat (periods a₀ w (k + 1)) = (M2.mk (periodNumer a₀ w) (d * periodDenom a₀ w)
      (periodDenom a₀ w) (periodNumer a₀ w)).mul (mat (periods a₀ w k)) := by
  induction k with
  | zero =>
    have h1 := palindrome_symmetric h.1
    have h2 := h.2
    rw [show periods a₀ w (0 + 1) = (a₀ :: w) ++ (2 * a₀ :: w) from rfl, mat_append,
      show periods a₀ w 0 = a₀ :: w from rfl]
    apply M2.eq_of <;>
      simp only [periodNumer, periodDenom, mat, M2.mul, step] <;> grind
  | succ k ih =>
    rw [show periods a₀ w (k + 1 + 1) = periods a₀ w (k + 1) ++ (2 * a₀ :: w) from rfl,
      mat_append, ih, M2.mul_assoc, ← mat_append, ← ih]; rfl

/-- The integer square root by search, for the table below. -/
def isqrt (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ n then k + 1 else isqrt n k

/-- The integer algorithm for the quotients of `√d` with state `(m, D, a)`. It stops at the
first quotient `2a₀` and returns the quotients before it. -/
def sqrtQuotients (d a₀ : Nat) : Nat → Nat → Nat → Nat → List Int
  | 0, _, _, _ => []
  | fuel + 1, m, D, a =>
    let m' := D * a - m
    let D' := (d - m' * m') / D
    let a' := (a₀ + m') / D'
    if a' = 2 * a₀ then [] else (a' : Int) :: sqrtQuotients d a₀ fuel m' D' a'

/-- The interior of the period of `√d`. -/
def sqrtInterior (d : Nat) : List Int :=
  let a₀ := isqrt d d
  sqrtQuotients d a₀ (2 * d) 0 1 a₀

/-- Either `d` is a square, or the computed interior is a palindrome of positive quotients
that satisfies the period equation. -/
def periodCheck (d : Nat) : Bool :=
  let a₀ := isqrt d d
  a₀ * a₀ == d ||
    (decide (SqrtPeriod d a₀ (sqrtInterior d)) && (sqrtInterior d).all fun t => decide (1 ≤ t))

/-- The palindrome law holds for the computed expansion of `√d` for every `d < 200`. -/
theorem periodCheck_below_200 : ((List.range 200).all periodCheck) = true := by decide +kernel

/-- Usable form of the table: a palindromic period for every nonsquare `d < 200`. -/
theorem sqrtPeriod_of_table {d : Nat} (hd : d < 200) (hn : isqrt d d * isqrt d d ≠ d) :
    SqrtPeriod d (isqrt d d) (sqrtInterior d) := by
  have h := List.all_eq_true.mp periodCheck_below_200 d (List.mem_range.mpr hd)
  simp only [periodCheck, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (h.resolve_left hn).1

/-- `√61 = [7; 1, 4, 3, 1, 2, 2, 1, 3, 4, 1, 14, ...]`. -/
theorem sqrt_61_interior : sqrtInterior 61 = [1, 4, 3, 1, 2, 2, 1, 3, 4, 1] := by decide +kernel

end DiophantineReciprocity
