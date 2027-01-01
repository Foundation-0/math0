-- uncompiled_source
-- NO_FORCED_LINK. These finite algebraic tests give no proof of global RH.
import Mathlib

namespace WeilLiPolyaObstructions

-- For 1 - aT + qT² the first three power sums are 2, a, a² - 2q.
-- We use W[i,j] = q^min(i,j) S[|i-j|] on rational test vectors.
def weilOne (q a x y : ℚ) : ℚ :=
  2 * x ^ 2 + 2 * a * x * y + 2 * q * y ^ 2

def weilTwo (q a x y z : ℚ) : ℚ :=
  weilOne q a x y + 2 * (a ^ 2 - 2 * q) * x * z +
    2 * q * a * y * z + 2 * q ^ 2 * z ^ 2

theorem weilOne_squares (q a x y : ℚ) :
    2 * weilOne q a x y = (2 * x + a * y) ^ 2 + (4 * q - a ^ 2) * y ^ 2 := by
  unfold weilOne
  ring

theorem weilOne_psd_iff (q a : ℚ) :
    (∀ x y : ℚ, 0 ≤ weilOne q a x y) ↔ a ^ 2 ≤ 4 * q := by
  constructor
  · intro h
    have htest := h (-a) 2
    unfold weilOne at htest
    nlinarith only [htest]
  · intro ha x y
    have hp := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg y)
    linarith only [weilOne_squares q a x y, sq_nonneg (2 * x + a * y), hp]

theorem weilTwo_reduce (q a x y z : ℚ) :
    weilTwo q a x y z = weilOne q a (x - q * z) (y + a * z) := by
  unfold weilTwo weilOne
  ring

theorem weilTwo_psd (q a : ℚ) (ha : a ^ 2 ≤ 4 * q) (x y z : ℚ) :
    0 ≤ weilTwo q a x y z := by
  rw [weilTwo_reduce]
  exact (weilOne_psd_iff q a).mpr ha _ _

theorem curve_tests (x y z : ℚ) :
    0 ≤ weilTwo 5 (-3) x y z ∧
    0 ≤ weilTwo 5 (-3) x y z + weilTwo 5 2 x y z ∧
    weilTwo 5 (-3) 5 3 1 = 0 := by
  have h := weilTwo_psd 5 (-3) (by norm_num) x y z
  exact ⟨h, add_nonneg h (weilTwo_psd 5 2 (by norm_num) x y z),
    by norm_num [weilTwo, weilOne]⟩

-- Reciprocal real pair. The rational coordinate is ρ = (1 - α²/q)⁻¹.
def rho (q α : ℚ) : ℚ := 1 / (1 - α ^ 2 / q)

def liPair (q α β : ℚ) (n : ℕ) : ℚ :=
  (1 - (1 - 1 / rho q α) ^ n) + (1 - (1 - 1 / rho q β) ^ n)

theorem off_line_pair :
    (11 / 5 : ℚ) * (20 / 11) = 4 ∧
    rho 4 (11 / 5) = -100 / 21 ∧ rho 4 (20 / 11) = 121 / 21 ∧
    rho 4 (11 / 5) < 1 / 2 ∧ 1 / 2 < rho 4 (20 / 11) ∧
    4 * (4 : ℚ) - (11 / 5 + 20 / 11) ^ 2 = -441 / 3025 ∧
    liPair 4 (11 / 5) (20 / 11) 1 = -441 / 12100 ∧
    liPair 4 (11 / 5) (20 / 11) 1 < 0 := by
  norm_num [liPair, rho]

-- A complex zero is real precisely when its imaginary part vanishes.
def Hyperbolic (p : ℂ → ℂ) : Prop := ∀ z : ℂ, p z = 0 → z.im = 0

-- Three successive divided differences exclude a fourth distinct zero.
theorem cubic_bound (a b c d x y t z : ℂ) (hd : d ≠ 0)
    (hyx : y ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (hx : a + b * x + c * x ^ 2 + d * x ^ 3 = 0)
    (hy : a + b * y + c * y ^ 2 + d * y ^ 3 = 0)
    (ht : a + b * t + c * t ^ 2 + d * t ^ 3 = 0)
    (hz : a + b * z + c * z ^ 2 + d * z ^ 3 = 0) :
    z = x ∨ z = y ∨ z = t := by
  have firstDiff : ∀ w : ℂ, w ≠ x → a + b * w + c * w ^ 2 + d * w ^ 3 = 0 →
      b + c * (w + x) + d * (w ^ 2 + w * x + x ^ 2) = 0 := by
    intro w hne hw
    have h : (w - x) * (b + c * (w + x) + d * (w ^ 2 + w * x + x ^ 2)) = 0 := by
      linear_combination hw - hx
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have secondDiff : ∀ w : ℂ, w ≠ x → w ≠ y →
      a + b * w + c * w ^ 2 + d * w ^ 3 = 0 → c + d * (w + y + x) = 0 := by
    intro w hwx hwy hw
    have h1 := firstDiff w hwx hw
    have h2 := firstDiff y hyx hy
    have h : (w - y) * (c + d * (w + y + x)) = 0 := by
      linear_combination h1 - h2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hwy)
  by_cases hzx : z = x
  · exact Or.inl hzx
  by_cases hzy : z = y
  · exact Or.inr (Or.inl hzy)
  have h1 := secondDiff z hzx hzy hz
  have h2 := secondDiff t htx hty ht
  have h : (z - t) * d = 0 := by linear_combination h1 - h2
  exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hd)))

theorem cubic_signs (a b c d : ℕ) (l m n r : ℝ) (hd : d ≠ 0)
    (hlm : l ≤ m) (hmn : m ≤ n) (hnr : n ≤ r)
    (hl : (a : ℝ) + b * l + c * l ^ 2 + d * l ^ 3 < 0)
    (hm : 0 < (a : ℝ) + b * m + c * m ^ 2 + d * m ^ 3)
    (hn : (a : ℝ) + b * n + c * n ^ 2 + d * n ^ 3 < 0)
    (hr : 0 < (a : ℝ) + b * r + c * r ^ 2 + d * r ^ 3) :
    Hyperbolic (fun z => (a : ℂ) + b * z + c * z ^ 2 + d * z ^ 3) := by
  let f : ℝ → ℝ := fun w => (a : ℝ) + b * w + c * w ^ 2 + d * w ^ 3
  have hf : Continuous f := by unfold f; fun_prop
  have liftRoot (w : ℝ) (hw : f w = 0) :
      (a : ℂ) + b * (w : ℂ) + c * (w : ℂ) ^ 2 + d * (w : ℂ) ^ 3 = 0 := by
    unfold f at hw
    have h := congrArg Complex.ofReal hw
    push_cast at h
    exact h
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo hlm hf.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f l) (f m) from ⟨hl, hm⟩)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo' hmn hf.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f n) (f m) from ⟨hn, hm⟩)
  obtain ⟨t, ht, et⟩ := intermediate_value_Ioo hnr hf.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f n) (f r) from ⟨hn, hr⟩)
  have hxy : x < y := lt_trans hx.2 hy.1
  have hyt : y < t := lt_trans hy.2 ht.1
  intro z hz
  have h := cubic_bound a b c d x y t z (by exact_mod_cast hd)
    (fun e => hxy.ne' (Complex.ofReal_injective e))
    (fun e => (lt_trans hxy hyt).ne' (Complex.ofReal_injective e))
    (fun e => hyt.ne' (Complex.ofReal_injective e))
    (liftRoot x ex) (liftRoot y ey) (liftRoot t et) hz
  rcases h with h | h | h <;> rw [h] <;> exact Complex.ofReal_im _

-- The two consecutive windows of (11,25,29,25,11), weighted by (1,3,3,1).
theorem cubic_windows :
    Hyperbolic (fun z => 11 + 75 * z + 87 * z ^ 2 + 25 * z ^ 3) ∧
    Hyperbolic (fun z => 25 + 87 * z + 75 * z ^ 2 + 11 * z ^ 3) := by
  constructor
  · have h := cubic_signs 11 75 87 25 (-3) (-2) (-1) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa using h
  · have h := cubic_signs 25 87 75 11 (-10) (-5) (-1 / 2) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa using h

theorem turan_differences :
    (25 : ℚ) ^ 2 - 11 * 29 = 306 ∧ (29 : ℚ) ^ 2 - 25 * 25 = 216 ∧
    (25 : ℚ) ^ 2 - 29 * 11 = 306 := by
  norm_num

-- The reciprocal quartic has a quadratic factor z² - uz + 1 with |u| < 2.
theorem quartic_failure :
    ¬ Hyperbolic (fun z => 11 + 100 * z + 174 * z ^ 2 + 100 * z ^ 3 + 11 * z ^ 4) := by
  let f : ℝ → ℝ := fun u => 11 * u ^ 2 + 100 * u + 152
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨u, hu, eu⟩ := intermediate_value_Ioo (show (-2 : ℝ) ≤ 0 by norm_num)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (-2)) (f 0) from
      ⟨by norm_num [f], by norm_num [f]⟩)
  have hpos : 0 < 1 - (u / 2) ^ 2 := by
    have h₁ : 0 < 2 + u := by linarith only [hu.1]
    have h₂ : 0 < 2 - u := by linarith only [hu.2]
    nlinarith only [mul_pos h₁ h₂]
  let y := Real.sqrt (1 - (u / 2) ^ 2)
  have hy : 0 < y := Real.sqrt_pos.2 hpos
  let z : ℂ := ((u / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have him : z.im = y := by simp [z]
  have hs := congrArg Complex.ofReal (show y ^ 2 = 1 - (u / 2) ^ 2 from Real.sq_sqrt hpos.le)
  unfold f at eu
  have he := congrArg Complex.ofReal eu
  push_cast at hs he
  have hquad : z ^ 2 - (u : ℂ) * z + 1 = 0 := by
    unfold z
    push_cast
    linear_combination (y : ℂ) ^ 2 * Complex.I_sq - hs
  have hz : 11 + 100 * z + 174 * z ^ 2 + 100 * z ^ 3 + 11 * z ^ 4 = 0 := by
    linear_combination (11 * z ^ 2 + (100 + 11 * (u : ℂ)) * z + 11) * hquad + z ^ 2 * he
  intro hall
  exact hy.ne' (him.symm.trans (hall z hz))

-- Diagonal multiplication of the coefficients of (1+z)^4 by the same window.
theorem multiplier_obstruction :
    Hyperbolic (fun z => (1 + z) ^ 4) ∧
    ¬ Hyperbolic (fun z => 11 * 1 + 25 * (4 * z) + 29 * (6 * z ^ 2) +
      25 * (4 * z ^ 3) + 11 * z ^ 4) := by
  constructor
  · intro z hz
    have he : 1 + z = 0 := by
      by_contra hne
      exact (pow_ne_zero 4 hne) hz
    have h := congrArg Complex.im he
    simpa using h
  · intro h
    apply quartic_failure
    intro z hz
    apply h z
    linear_combination hz

end WeilLiPolyaObstructions
