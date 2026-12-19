import AbcImproved.Rational

/-!
# AbcImproved.Comparison: strict constant improvement over upstream

Proves that the sharpened inner tower exponent `⌊23n/2⌋ + 84` is strictly
smaller than the upstream `lsernau/abc-lean` exponent `12n + 89` for every
`n : ℕ`, giving a strictly smaller explicit `abc` constant.
-/

namespace AbcImproved

/-- The sharpened inner tower exponent `⌊23n/2⌋ + 84` is strictly smaller than
the upstream `12n + 89` for every `n : ℕ`, so the sharpened constant is strictly
smaller than the upstream constant. -/
theorem abc_sharp_strictly_better_than_upstream (n : ℕ) :
    Real.exp ((2 ^ 2 ^ (23 * n / 2 + 84) : ℕ) : ℝ) < Real.exp ((2 ^ 2 ^ (12 * n + 89) : ℕ) : ℝ) := by
  have h_exp : 23 * n / 2 + 84 < 12 * n + 89 := by omega
  have h_pow1 : (2 : ℕ) ^ (23 * n / 2 + 84) < (2 : ℕ) ^ (12 * n + 89) :=
    Nat.pow_lt_pow_right (by omega) h_exp
  have h_pow2 : (2 : ℕ) ^ ((2 : ℕ) ^ (23 * n / 2 + 84)) <
      (2 : ℕ) ^ ((2 : ℕ) ^ (12 * n + 89)) :=
    Nat.pow_lt_pow_right (by omega) h_pow1
  exact Real.exp_lt_exp.mpr (Nat.cast_lt.mpr h_pow2)

end AbcImproved
