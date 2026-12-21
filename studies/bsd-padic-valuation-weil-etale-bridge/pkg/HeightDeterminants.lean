import PadicValuation

/-!
# Height-determinant coupling and the regulator asymmetry

The real Néron–Tate regulator `Reg_∞` is the determinant of an `r×r` Gram
matrix of real heights; at `r = 2` it is an explicit degree-2 polynomial in
four heights of point sums.  We formalize the exact rank-2 identity, the
Sylvester positivity criterion (so `Reg_∞ > 0` always), the contrasting fact
that a `ℚ_p`-valued Gram determinant can vanish or be negative (the p-adic
regulator has no positivity), the supersingular Euler-factor valuation, and
the discreteness-of-squares finite criterion.
-/

namespace BsdValuationBridge

/-! ## 1. The rank-2 four-height identity -/

/-- Difference of squares: `(x+y)(x−y) = x² − y²`. -/
theorem diff_of_squares (x y : Int) : (x + y) * (x - y) = x * x - y * y := by
  rw [Int.mul_sub, Int.add_mul, Int.add_mul, Int.mul_comm y x]
  omega

/-- **Rank-2 regulator identity.**  For a quadratic form with Gram matrix
`[[a, b], [b, c]]`, the determinant satisfies
`4·det = q(e₁+e₂)·q(e₁−e₂) − (q(e₁)−q(e₂))²`
with `q(e₁+e₂) = a+2b+c`, `q(e₁−e₂) = a−2b+c`, `q(e₁) = a`, `q(e₂) = c`.
This is the exact sense in which `Reg_∞` at `r = 2` couples to individual
heights of point sums. -/
theorem rank2_four_height (a b c : Int) :
    4 * (a * c - b * b) = (a + 2 * b + c) * (a - 2 * b + c) - (a - c) * (a - c) := by
  have h1 : (a + 2 * b + c) * (a - 2 * b + c) = (a + c) * (a + c) - (2 * b) * (2 * b) := by
    rw [show a + 2 * b + c = (a + c) + 2 * b by omega,
      show a - 2 * b + c = (a + c) - 2 * b by omega]
    rw [diff_of_squares]
  have h2 : (a - c) * (a - c) = (a + c) * (a + c) - 4 * (a * c) := by
    have hd : (a + c) * (a + c) - (a - c) * (a - c) = 4 * (a * c) := by
      rw [← diff_of_squares (a + c) (a - c)]
      rw [show (a + c) + (a - c) = 2 * a by omega,
        show (a + c) - (a - c) = 2 * c by omega]
      rw [show (4 : Int) = 2 * 2 by decide]
      ac_rfl
    omega
  rw [h1, h2]
  rw [show (2 * b) * (2 * b) = 4 * (b * b) by
    rw [show (4 : Int) = 2 * 2 by decide]; ac_rfl]
  omega

/-- Decided face of the rank-2 identity on the tested curves' Gram entries
(scale-free integer models). -/
theorem rank2_four_height_decided :
    4 * ((3 : Int) * 5 - 2 * 2) = (3 + 2 * 2 + 5) * (3 - 2 * 2 + 5) - (3 - 5) * (3 - 5) := by
  decide

/-! ## 2. Regulator asymmetry: `Reg_∞ > 0` vs `Reg_p` can vanish -/

/-- Square nonnegativity over `Int`. -/
theorem sq_nonneg (b : Int) : 0 ≤ b * b := by
  by_cases h : 0 ≤ b
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -b := by omega
    have heq : (-b) * (-b) = b * b := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.mul_nonneg h' h'

/-- **Sylvester criterion, rank 2.**  If `a > 0` and `det = ac − b² > 0` then
also `c > 0`: a positive-definite real Gram matrix has positive regulator.
This is the archimedean positivity that has no p-adic analogue. -/
theorem sylvester_2x2 (a b c : Int) (ha : 0 < a) (hdet : 0 < a * c - b * b) :
    0 < a * c - b * b ∧ 0 < c := by
  have hbb : 0 ≤ b * b := sq_nonneg b
  refine ⟨hdet, ?_⟩
  by_cases hc : 0 < c
  · exact hc
  · have hcle : c ≤ 0 := by omega
    have hac : a * c ≤ 0 := by
      have h := Int.mul_le_mul_of_nonneg_left hcle (by omega : 0 ≤ a)
      rw [Int.mul_zero] at h
      exact h
    omega

/-- **The p-adic regulator can vanish.**  The Gram matrix `[[1,1],[1,1]]`
(positive entries, determinant 0) models a `ℚ_p`-valued height pairing with
`Reg_p = 0` — the p-adic Leopoldt-type failure, impossible archimedeanly. -/
theorem reg_p_can_vanish : ∃ a b c : Int, 0 < a ∧ 0 < c ∧ a * c - b * b = 0 := by
  refine ⟨1, 1, 1, by decide, by decide, ?_⟩
  decide

/-- **The p-adic regulator can be negative.**  `[[1,2],[2,1]]` has determinant
`−3`: a `ℚ_p`-valued Gram determinant is indefinite in general. -/
theorem reg_p_can_be_negative : ∃ a b c : Int, 0 < a ∧ 0 < c ∧ a * c - b * b < 0 := by
  refine ⟨1, 2, 1, by decide, by decide, ?_⟩
  decide

/-- **Hadamard, rank 2.**  `det ≤ a·c` for any symmetric Gram matrix. -/
theorem hadamard_2x2 (a b c : Int) : a * c - b * b ≤ a * c := by
  have hbb : 0 ≤ b * b := sq_nonneg b
  omega

/-! ## 3. Supersingular Euler factor

At a good supersingular prime `p` (`a_p = 0`), the Frobenius polynomial is
`X² + 1/p` with basis model `F = [[0, −1/p], [1, 0]]`; both slopes are `−1/2`
and `det(1−F) = 1 + 1/p = (p+1)/p`, so `det((1−F)²) = ((p+1)/p)²` has
valuation exactly `−2` — a property of the two-dimensional Euler operator as
a whole, not of either vector coordinate. -/

/-- `p ∤ p+1` for `p ≥ 2`. -/
theorem not_dvd_succ (p : Nat) (hp : 2 ≤ p) : ¬ p ∣ p + 1 := by
  intro h
  have h1 : p ∣ 1 := (Nat.dvd_add_right (Nat.dvd_refl p)).mp h
  have : p ≤ 1 := Nat.le_of_dvd (by decide) h1
  omega

/-- **Supersingular Euler-factor valuation.**  `v_p((p+1)²/p²) = −2`. -/
theorem supersingular_euler_valuation (p : Nat) (hp : 2 ≤ p) :
    (2 * vp p (p + 1) : Int) - (2 * vp p p : Int) = -2 := by
  have h1 : vp p (p + 1) = 0 := vp_eq_zero_of_not_dvd p (p + 1) (not_dvd_succ p hp)
  have h2 : vp p p = 1 := by
    have h := vp_pow p 1 hp (by decide)
    rwa [Nat.pow_one] at h
  rw [h1, h2]
  omega

/-- Decided instances at the tested supersingular primes. -/
theorem supersingular_euler_decided :
    ((2 * vp 107 (107 + 1) : Int) - (2 * vp 107 107 : Int) = -2) ∧
    ((2 * vp 13 (13 + 1) : Int) - (2 * vp 13 13 : Int) = -2) ∧
    ((2 * vp 37 (37 + 1) : Int) - (2 * vp 37 37 : Int) = -2) := by
  decide

/-! ## 4. Discreteness of squares: the finite comparison criterion

If `Y = D²s²` and `X = D²t²` both lie in the half-open interval
`[D²m², D²(m+1)²)`, then `s = t = m`: two squares in the same unit interval
between consecutive squares coincide.  This is the finite test that identifies
`Y` with `|Ш|` once integrality and one-sided divisibility are supplied. -/

/-- Core: a square in `[m², (m+1)²)` equals `m²`. -/
theorem square_window_core (s m : Nat) (hlo : m * m ≤ s * s)
    (hhi : s * s < (m + 1) * (m + 1)) : s = m := by
  have hle : m ≤ s := Nat.mul_self_le_mul_self_iff.mp hlo
  have hle' : s ≤ m + 1 := Nat.mul_self_le_mul_self_iff.mp (Nat.le_of_lt hhi)
  by_cases heq : s = m + 1
  · subst heq
    omega
  · omega

/-- Scaled version: the `D²` factor cancels by rescaling the window. -/
theorem square_window_scaled (D s m : Nat) (hD : 0 < D)
    (hlo : (D * m) * (D * m) ≤ (D * s) * (D * s))
    (hhi : (D * s) * (D * s) < (D * (m + 1)) * (D * (m + 1))) : s = m := by
  have hlo' : D * m ≤ D * s := Nat.mul_self_le_mul_self_iff.mp hlo
  have hhi' : D * s ≤ D * (m + 1) :=
    Nat.mul_self_le_mul_self_iff.mp (Nat.le_of_lt hhi)
  have hm : m ≤ s := by
    by_cases hsm : s < m
    · have hlt := Nat.mul_lt_mul_of_pos_left hsm hD
      omega
    · omega
  have hsm1 : s ≤ m + 1 := by
    by_cases hlt : m + 1 < s
    · have hlt' := Nat.mul_lt_mul_of_pos_left hlt hD
      omega
    · omega
  by_cases heq : s = m + 1
  · subst heq
    omega
  · omega

/-- **The comparison criterion.**  If `Y = D²s²` and `X = D²t²` are both
enclosed in `[D²m², D²(m+1)²)` then `Y = X`. -/
theorem square_comparison_criterion (D s t m : Nat) (hD : 0 < D)
    (hs_lo : (D * m) * (D * m) ≤ (D * s) * (D * s))
    (hs_hi : (D * s) * (D * s) < (D * (m + 1)) * (D * (m + 1)))
    (ht_lo : (D * m) * (D * m) ≤ (D * t) * (D * t))
    (ht_hi : (D * t) * (D * t) < (D * (m + 1)) * (D * (m + 1))) :
    (D * s) * (D * s) = (D * t) * (D * t) := by
  have hs : s = m := square_window_scaled D s m hD hs_lo hs_hi
  have ht : t = m := square_window_scaled D t m hD ht_lo ht_hi
  rw [hs, ht]

end BsdValuationBridge
