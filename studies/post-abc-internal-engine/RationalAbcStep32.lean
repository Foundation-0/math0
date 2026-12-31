/-
SPDX-License-Identifier: Apache-2.0
Adapted from Foundation-0/math0 e9e3b1fa9aa70091d77058950a9a2271e1ce035a (studies/abc-improved, #199; first introduced at cf04df1), AbcImproved/{Slope,Rational}.lean
(Copyright 2026 The Foundation-0/math0 contributors), based on
lsernau/abc-lean 6b1a33c. See NOTICE for the upstream copyright and attribution notices.
Induction step k=32 (was k=16), rational slope 181/16 = 11.3125
(was 91/8 = 11.375). Asymptotic family limit: lim_{k→∞} slope(k) = 1437/128 = 11.2265625.
This module uses the modified Witt range from AbcImproved and must be built
separately from the upstream range.
-/
import AbcImproved.Slope

noncomputable section
open Real NumberField UniqueFactorizationMonoid Abc Abc.SlopeOne

namespace RationalAbcStep32

def depth (n : ℕ) := (2874 * (n + 2) + 511) / 512 - 3

def exponent (n : ℕ) := min (23 * n / 2 + 82) (181 * n / 16 + 362)

def factor (l : ℕ) := 101 * 211815584 * 4000 * 8192 * (l + 18) * (l + 3)

/-- In thirty-two steps the depth increases by at most 180.
The two linear factors grow by at most four together after the initial cases. -/
theorem factor_le (n : ℕ) :
    factor (depth n) ≤ 50 * 2 ^ (exponent n - 2 * depth n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 64
    · interval_cases n <;> decide
    let t := n - 32
    have rec_bound := ih t (by unfold t; omega)
    have hd : depth n ≤ 2 * depth t := by unfold depth t; omega
    have de : exponent t - 2 * depth t + 2 ≤ exponent n - 2 * depth n := by
      have step : depth n ≤ depth t + 180 := by unfold depth t; omega
      have s₁ : 23 * t / 2 + 368 = 23 * n / 2 := by unfold t; omega
      have s₂ : 181 * t / 16 + 362 = 181 * n / 16 := by unfold t; omega
      have base : 2 * depth t ≤ exponent t := by unfold exponent depth; omega
      unfold exponent at base ⊢
      omega
    calc factor (depth n) ≤ 4 * factor (depth t) := by
            unfold factor
            have mono := Nat.mul_le_mul
              (show depth n + 18 ≤ 2 * (depth t + 18) by omega)
              (show depth n + 3 ≤ 2 * (depth t + 3) by omega)
            linarith only [mono]
      _ ≤ 4 * (50 * 2 ^ (exponent t - 2 * depth t)) := by gcongr
      _ = 50 * 2 ^ (exponent t - 2 * depth t + 2) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos de)

/-- Direct audit of the exponent of X, retaining the exact range multiplier. -/
theorem power_le (n : ℕ) :
    (depth n + 18) * (2 * 2 ^ depth n + 7) *
      (211815584 * (25 * (160 * (8192 * (depth n + 3))) * (2 ^ depth n + 1))) ≤
        2 ^ exponent n := by
  set l := depth n
  have hl : 9 ≤ l := by unfold l depth; omega
  have he : 2 * l ≤ exponent n := by unfold exponent l depth; omega
  have m_le : 512 ≤ 2 ^ l := Nat.pow_le_pow_right (n := 2) two_pos hl
  have product : 50 * ((2 * 2 ^ l + 7) * (2 ^ l + 1)) ≤ 101 * (2 ^ l) ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (2 ^ l) m_le]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 50 by decide)
  calc _ = (211815584 * 4000 * 8192 * (l + 18) * (l + 3)) *
              (50 * ((2 * 2 ^ l + 7) * (2 ^ l + 1))) := by ring
    _ ≤ (211815584 * 4000 * 8192 * (l + 18) * (l + 3)) *
              (101 * (2 ^ l) ^ 2) := Nat.mul_le_mul_left _ product
    _ = factor l * 2 ^ (2 * l) := by unfold factor; rw [pow_mul' 2 2 l]; ring
    _ ≤ 50 * 2 ^ (exponent n - 2 * l) * 2 ^ (2 * l) := Nat.mul_le_mul_right _ (factor_le n)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he]

/-- Feed the new power directly to the threshold definition. -/
theorem threshold (n : ℕ) : (formBounds (depth n)).threshold ℚ ≤ 2 ^ 2 ^ exponent n := by
  let l := depth n
  have hl : 9 ≤ l := by unfold l depth; omega
  have bound_le : (formBounds l).bound ≤ 2 ^ (l + 18) := by
    change 64 * (8192 * (l + 3) + 2 ^ l * 1 + (512 * (l + 3) + 2868)) ≤ _
    have h : 2 ^ l = 4 * 2 ^ (l - 2) := by
      nth_rw 1 [show l = 2 + (l - 2) by omega, pow_add]
      rfl
    have u := (l - 2).lt_two_pow_self
    rw [pow_add]
    omega
  let a := 2 * 2 ^ l + 7
  let b := 211815584 * (((2 + 3) ^ 2) * (160 * (8192 * (l + 3) * 1)) * (2 ^ l + 1))
  have small : ((formBounds l).bound ^ a) ^ b ≤ 2 ^ 2 ^ exponent n := by
    grw [bound_le, ← pow_mul, ← pow_mul, ← mul_assoc]
    apply Nat.pow_le_pow_right two_pos
    simp only [a, b, mul_one, show (2 + 3 : ℕ) ^ 2 = 25 by decide]
    exact power_le n
  simp only [FormBounds.threshold, Module.finrank_self, Nat.cast_one, log_one, add_zero, one_pow,
    mul_one]
  have h := Nat.cast_le (α := ℝ) |>.mpr small
  rw [Nat.cast_pow, Nat.cast_pow (m := 2), Nat.cast_ofNat] at h
  exact h

theorem rational_height (t : ℕ) (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (t + 1)) * logRadical x + 2 ^ 2 ^ exponent t := by
  have hl : 9 ≤ depth t := by unfold depth; omega
  have le_D : (2874 * (1 * (t + 1) + 1) : ℝ) ≤ 512 * (depth t + 3) := by
    unfold depth
    exact_mod_cast (by omega : 2874 * (1 * (t + 1) + 1) ≤
      512 * ((2874 * (t + 2) + 511) / 512 - 3 + 3))
  exact le_of_mul_sub_le t one_pos (logRadical_nonneg x) (by positivity) (by positivity) le_D
    fun large _ ↦ by simpa only [one_mul] using
      (excess hl hx₀ hx₁ ((threshold t).trans large)).le

theorem log_le_of_add_eq (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    log c ≤ (1 + 1 / (n + 1)) * log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ exponent n := by
  -- The height of `a / c` is at least `log c`, and its radical is at most that of `a b c`.
  have hc : 0 < c := by omega
  have coprime_sum : a.Coprime c := add_eq ▸ Nat.coprime_self_add_right.2 coprime
  let x : ℚ := (a : ℤ) / (c : ℤ)
  have den_eq : (x.den : ℤ) = c := Rat.den_div_eq_of_coprime (mod_cast hc) coprime_sum
  have hx₀ : x ≠ 0 := by positivity
  have hx₁ : x ≠ 1 := ((div_lt_one (mod_cast hc)).2 (mod_cast by omega)).ne
  have height_le : log c ≤ absLogHeight₁ x := by
    grw [← Rat.cast_id x, absLogHeight₁_ratCast, ← le_max_right, Int.ofNat_inj.1 den_eq]
  have radical_le : logRadical x ≤ log (radical (a * b * c) : ℕ) := by
    refine truncatedCount_le_log_of_p_dvd radical_ne_zero fun v meets =>
      (dvd_radical_iff_of_irreducible v.prime_p (by positivity)).2 ?_
    -- At a prime that does not divide `a b c`, both `x` and `x - 1` are units.
    by_contra not_dvd
    simp only [v.prime_p.dvd_mul, not_or, ← v.valuation_natCast_eq_one_iff] at not_dvd
    have sub_one_eq : x - 1 = -b / c := by simp [x, ← add_eq, field]
    rw [Set.mem_ofPred_eq, sub_one_eq] at meets
    simp [x, not_dvd] at meets
  grw [height_le, ← radical_le]
  exact rational_height n x hx₀ hx₁

theorem abc_explicit (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ exponent n) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  have hc : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← log_le_log_iff hc (by positivity), log_mul (exp_ne_zero _) (by positivity), log_exp,
    log_rpow (by positivity), add_comm]
  exact log_le_of_add_eq n ha hb coprime add_eq

/-- The k=32 second branch eventually beats the old k=16 branch 91/8 + 84.
Threshold 4464 = 279*16: for n ≥ 4464, floor(182n/16) - floor(181n/16) ≥ 279 > 278. -/
theorem strict (n : ℕ) (hn : 4464 ≤ n) : 181 * n / 16 + 362 < 91 * n / 8 + 84 := by
  omega

#print axioms factor_le
#print axioms power_le
#print axioms threshold
#print axioms rational_height
#print axioms log_le_of_add_eq
#print axioms abc_explicit
#print axioms strict

/-- Comparison of the full minimum exponents. Step 32 is strictly better than step 16 for every
`n ≥ 4462` (the step-16 exponent is restated here because the two modules are not imported
together). Below this the comparison is mixed: step 32 is strictly worse for some `n ≤ 4445` and
only occasionally better for `4451 ≤ n ≤ 4461`; the practical improvement is therefore at
astronomically large `n`. -/
theorem exponent_lt_step16 (n : ℕ) (hn : 4462 ≤ n) :
    exponent n < min (23 * n / 2 + 82) (91 * n / 8 + 84) := by
  unfold exponent
  have h : n % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize hr : n % 16 = r at h
  match r, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => omega
  | _ + 16, h => omega

#print axioms exponent_lt_step16

end RationalAbcStep32
