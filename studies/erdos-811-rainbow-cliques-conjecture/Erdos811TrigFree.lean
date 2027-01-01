import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic

/-!
# Trigonometry-Free Polynomial Core for Erdős Problem #811 (Even $m$)

Replaces all trigonometric, half-angle, cotangent, and $\pi$ estimates in the
two-layer Fourier obstruction with exact algebraic identities over $\mathbb{R}$:

1. `exists_unit_sqrt_nonneg_im`: every unit complex number $z$ admits $C, S \in \mathbb{R}$
   with $C^2 + S^2 = 1$, $0 \le S \le 1$, and $(C + iS)^2 = z$.
2. `dagger_sq` and `dagger`: exact SOS identity on $C^2 + S^2 = 1$ proving
   $|u + v|^2 + |v + zu|^2 - 2S(|u|^2 + |v|^2) \le 2\sqrt{1 - S}\,|u^2 + 2uv + \bar{z}v^2|$.
3. `weight_factor` and `weight_majorant`: degree-2 cosine polynomial majorant
   $2S \le \frac{4}{3} - \frac{7}{9}\operatorname{Re}(z) - \frac{1}{9}\operatorname{Re}(z^2)$
   with exact non-negative factorisation $\frac{2}{9}(2S - 1)^2(S + 2)(1 - S) \ge 0$.
4. `mu_sq_bound`: $4(1 - S) \le 2(1 + \operatorname{Re}(z))$, bounding the error multiplier sum
   by $2 - 4/m$ via character orthogonality alone.
5. `final_3b_eps0`, `final_3b_eps1` ($q \ge 16$, $\alpha = 4/3$) and
   `final_3a_eps0`, `final_3a_eps1` ($q \ge 10$, $\alpha = 1$).
-/

namespace Erdos811TrigFree

/-- Every unit complex number `z` (`z.re ^ 2 + z.im ^ 2 = 1`) admits real `C, S`
with `C ^ 2 + S ^ 2 = 1`, `0 ≤ S ≤ 1`, `C ^ 2 - S ^ 2 = z.re`, and `2 * C * S = z.im`. -/
theorem exists_unit_sqrt_nonneg_im (z : ℂ) (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    ∃ C S : ℝ, C ^ 2 + S ^ 2 = 1 ∧ 0 ≤ S ∧ S ≤ 1 ∧
      C ^ 2 - S ^ 2 = z.re ∧ 2 * C * S = z.im := by
  have hx1 : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
  have hx2 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  let S : ℝ := Real.sqrt ((1 - z.re) / 2)
  let sgn : ℝ := if 0 ≤ z.im then 1 else -1
  let C : ℝ := sgn * Real.sqrt ((1 + z.re) / 2)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = (1 - z.re) / 2 := Real.sq_sqrt (by linarith)
  have hsgn2 : sgn ^ 2 = 1 := by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hCsq : C ^ 2 = (1 + z.re) / 2 := by
    dsimp only [C]
    rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (by linarith)]
  have hS1 : S ≤ 1 := by
    have : S ^ 2 ≤ 1 ^ 2 := by nlinarith
    nlinarith
  have hprod : 2 * C * S = z.im := by
    have hmul : Real.sqrt ((1 + z.re) / 2) * Real.sqrt ((1 - z.re) / 2)
        = Real.sqrt ((1 - z.re ^ 2) / 4) := by
      rw [← Real.sqrt_mul (by linarith)]
      congr 1; ring
    have h4 : (1 - z.re ^ 2) / 4 = (z.im / 2) ^ 2 := by nlinarith
    have habs : Real.sqrt ((1 - z.re ^ 2) / 4) = |z.im / 2| := by
      rw [h4, Real.sqrt_sq_eq_abs]
    dsimp only [C, S, sgn]
    split_ifs with him
    · have h2 : 0 ≤ z.im / 2 := by linarith
      rw [one_mul, mul_assoc, hmul, habs, abs_of_nonneg h2]; ring
    · have h2 : z.im / 2 < 0 := by linarith
      rw [show 2 * (-1 * Real.sqrt ((1 + z.re) / 2)) * Real.sqrt ((1 - z.re) / 2)
          = -(2 * (Real.sqrt ((1 + z.re) / 2) * Real.sqrt ((1 - z.re) / 2))) by ring]
      rw [hmul, habs, abs_of_neg h2]; ring
  exact ⟨C, S, by linarith, hS0, hS1, by linarith, hprod⟩

/-- Exact polynomial SOS identity on `C ^ 2 + S ^ 2 = 1`:
`4(1 - S)|Q|² - G² = 4S(1 - S)(|u|² - |v|² + 2(C Im(u v̄) + S Re(u v̄)))²`. -/
theorem dagger_sq (u1 u2 v1 v2 C S : ℝ) (hCS : C ^ 2 + S ^ 2 = 1) :
    let z1 := C ^ 2 - S ^ 2
    let z2 := 2 * C * S
    let G := (u1 + v1) ^ 2 + (u2 + v2) ^ 2 + (v1 + z1 * u1 - z2 * u2) ^ 2 + (v2 + z1 * u2 + z2 * u1) ^ 2
      - 2 * S * (u1 ^ 2 + u2 ^ 2 + v1 ^ 2 + v2 ^ 2)
    let p1 := v1 ^ 2 - v2 ^ 2
    let p2 := 2 * v1 * v2
    let Q1 := u1 ^ 2 - u2 ^ 2 + 2 * (u1 * v1 - u2 * v2) + z1 * p1 + z2 * p2
    let Q2 := 2 * u1 * u2 + 2 * (u1 * v2 + u2 * v1) + z1 * p2 - z2 * p1
    4 * (1 - S) * (Q1 ^ 2 + Q2 ^ 2) - G ^ 2
      = 4 * S * (1 - S) * (u1 ^ 2 + u2 ^ 2 - v1 ^ 2 - v2 ^ 2
          + 2 * (C * (u2 * v1 - u1 * v2) + S * (u1 * v1 + u2 * v2))) ^ 2 := by
  intro z1 z2 G p1 p2 Q1 Q2
  simp only [z1, z2, G, p1, p2, Q1, Q2]
  linear_combination ((4)*v2^4 + (-4)*v2^4*S + (4)*v2^4*S^2 + (-4)*v2^4*S^3 + (4)*v2^4*C^2 + (-4)*v2^4*C^2*S + (8)*v1^2*v2^2 + (-8)*v1^2*v2^2*S + (8)*v1^2*v2^2*S^2 + (-8)*v1^2*v2^2*S^3 + (8)*v1^2*v2^2*C^2 + (-8)*v1^2*v2^2*C^2*S + (4)*v1^4 + (-4)*v1^4*S + (4)*v1^4*S^2 + (-4)*v1^4*S^3 + (4)*v1^4*C^2 + (-4)*v1^4*C^2*S + (8)*u2*v2^3 + (-8)*u2*v2^3*S + (8)*u2*v1^2*v2 + (-8)*u2*v1^2*v2*S + (-8)*u2^2*v2^2 + (-4)*u2^2*v2^2*S + (8)*u2^2*v2^2*S^2 + (4)*u2^2*v2^2*S^3 + (-8)*u2^2*v2^2*C^2 + (4)*u2^2*v2^2*C^2*S + (16)*u2^2*v1*v2*C*S + (-12)*u2^2*v1^2 + (-4)*u2^2*v1^2*S + (-4)*u2^2*v1^2*S^2 + (4)*u2^2*v1^2*S^3 + (-4)*u2^2*v1^2*C^2 + (4)*u2^2*v1^2*C^2*S + (-12)*u2^3*v2 + (8)*u2^3*v2*S + (4)*u2^3*v2*S^4 + (-8)*u2^3*v2*C^2 + (-4)*u2^3*v2*C^4 + (8)*u2^3*v1*C*S + (8)*u2^3*v1*C*S^3 + (8)*u2^3*v1*C^3*S + (-3)*u2^4 + (4)*u2^4*S + (-3)*u2^4*S^2 + (4)*u2^4*S^3 + (-1)*u2^4*S^4 + (-1)*u2^4*S^6 + (-3)*u2^4*C^2 + (4)*u2^4*C^2*S + (-2)*u2^4*C^2*S^2 + (-3)*u2^4*C^2*S^4 + (-1)*u2^4*C^4 + (-3)*u2^4*C^4*S^2 + (-1)*u2^4*C^6 + (8)*u1*v1*v2^2 + (-8)*u1*v1*v2^2*S + (8)*u1*v1^3 + (-8)*u1*v1^3*S + (-16)*u1*u2*v2^2*C*S + (8)*u1*u2*v1*v2 + (24)*u1*u2*v1*v2*S^2 + (-8)*u1*u2*v1*v2*C^2 + (16)*u1*u2*v1^2*C*S + (-8)*u1*u2^2*v2*C*S + (-8)*u1*u2^2*v2*C*S^3 + (-8)*u1*u2^2*v2*C^3*S + (-12)*u1*u2^2*v1 + (8)*u1*u2^2*v1*S + (4)*u1*u2^2*v1*S^4 + (-8)*u1*u2^2*v1*C^2 + (-4)*u1*u2^2*v1*C^4 + (-12)*u1^2*v2^2 + (-4)*u1^2*v2^2*S + (-4)*u1^2*v2^2*S^2 + (4)*u1^2*v2^2*S^3 + (-4)*u1^2*v2^2*C^2 + (4)*u1^2*v2^2*C^2*S + (-16)*u1^2*v1*v2*C*S + (-8)*u1^2*v1^2 + (-4)*u1^2*v1^2*S + (8)*u1^2*v1^2*S^2 + (4)*u1^2*v1^2*S^3 + (-8)*u1^2*v1^2*C^2 + (4)*u1^2*v1^2*C^2*S + (-12)*u1^2*u2*v2 + (8)*u1^2*u2*v2*S + (4)*u1^2*u2*v2*S^4 + (-8)*u1^2*u2*v2*C^2 + (-4)*u1^2*u2*v2*C^4 + (8)*u1^2*u2*v1*C*S + (8)*u1^2*u2*v1*C*S^3 + (8)*u1^2*u2*v1*C^3*S + (-6)*u1^2*u2^2 + (8)*u1^2*u2^2*S + (-6)*u1^2*u2^2*S^2 + (8)*u1^2*u2^2*S^3 + (-2)*u1^2*u2^2*S^4 + (-2)*u1^2*u2^2*S^6 + (-6)*u1^2*u2^2*C^2 + (8)*u1^2*u2^2*C^2*S + (-4)*u1^2*u2^2*C^2*S^2 + (-6)*u1^2*u2^2*C^2*S^4 + (-2)*u1^2*u2^2*C^4 + (-6)*u1^2*u2^2*C^4*S^2 + (-2)*u1^2*u2^2*C^6 + (-8)*u1^3*v2*C*S + (-8)*u1^3*v2*C*S^3 + (-8)*u1^3*v2*C^3*S + (-12)*u1^3*v1 + (8)*u1^3*v1*S + (4)*u1^3*v1*S^4 + (-8)*u1^3*v1*C^2 + (-4)*u1^3*v1*C^4 + (-3)*u1^4 + (4)*u1^4*S + (-3)*u1^4*S^2 + (4)*u1^4*S^3 + (-1)*u1^4*S^4 + (-1)*u1^4*S^6 + (-3)*u1^4*C^2 + (4)*u1^4*C^2*S + (-2)*u1^4*C^2*S^2 + (-3)*u1^4*C^2*S^4 + (-1)*u1^4*C^4 + (-3)*u1^4*C^4*S^2 + (-1)*u1^4*C^6) * hCS

/-- Scalar inequality extracted from `dagger_sq`: for `0 ≤ S ≤ 1`, `G ≤ 2√(1 - S)·|Q|`. -/
theorem dagger (G Qabs2 S R : ℝ) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hQ : 0 ≤ Qabs2)
    (hid : 4 * (1 - S) * Qabs2 - G ^ 2 = 4 * S * (1 - S) * R ^ 2) :
    G ≤ 2 * Real.sqrt (1 - S) * Real.sqrt Qabs2 := by
  have h1 : G ^ 2 ≤ 4 * (1 - S) * Qabs2 := by
    nlinarith [sq_nonneg R, mul_nonneg hS0 (sub_nonneg.2 hS1)]
  have h2 : (2 * Real.sqrt (1 - S) * Real.sqrt Qabs2) ^ 2 = 4 * (1 - S) * Qabs2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.2 hS1), Real.sq_sqrt hQ]; ring
  have h3 : 0 ≤ 2 * Real.sqrt (1 - S) * Real.sqrt Qabs2 := by positivity
  by_contra h
  nlinarith [mul_self_lt_mul_self h3 (not_le.mp h)]

/-- Complex form of the trig-free reverse-triangle inequality for any unit `z : ℂ`. -/
theorem dagger_complex (u v z : ℂ) (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    ∃ S : ℝ, 0 ≤ S ∧ S ≤ 1 ∧ 1 - 2 * S ^ 2 = z.re ∧
      Complex.normSq (u + v) + Complex.normSq (v + z * u)
        ≤ 2 * S * (Complex.normSq u + Complex.normSq v)
          + 2 * Real.sqrt (1 - S) * Real.sqrt (Complex.normSq (u ^ 2 + 2 * u * v + star z * v ^ 2)) := by
  obtain ⟨C, S, hCS, hS0, hS1, hre, him⟩ := exists_unit_sqrt_nonneg_im z hz
  refine ⟨S, hS0, hS1, by linarith, ?_⟩
  have hid := dagger_sq u.re u.im v.re v.im C S hCS
  dsimp only at hid
  have hG : Complex.normSq (u + v) + Complex.normSq (v + z * u)
      - 2 * S * (Complex.normSq u + Complex.normSq v)
      = (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2
        + (v.re + (C ^ 2 - S ^ 2) * u.re - 2 * C * S * u.im) ^ 2
        + (v.im + (C ^ 2 - S ^ 2) * u.im + 2 * C * S * u.re) ^ 2
        - 2 * S * (u.re ^ 2 + u.im ^ 2 + v.re ^ 2 + v.im ^ 2) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    rw [hre, him]; ring
  have hQ : Complex.normSq (u ^ 2 + 2 * u * v + star z * v ^ 2)
      = (u.re ^ 2 - u.im ^ 2 + 2 * (u.re * v.re - u.im * v.im)
          + (C ^ 2 - S ^ 2) * (v.re ^ 2 - v.im ^ 2) + 2 * C * S * (2 * v.re * v.im)) ^ 2
        + (2 * u.re * u.im + 2 * (u.re * v.im + u.im * v.re)
          + (C ^ 2 - S ^ 2) * (2 * v.re * v.im) - 2 * C * S * (v.re ^ 2 - v.im ^ 2)) ^ 2 := by
    simp only [Complex.normSq_apply, sq, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    have hre' : z.re = C * C - S * S := by linarith
    have him' : z.im = 2 * C * S := him.symm
    rw [hre', him']; ring
  have hd := dagger _ _ S _ hS0 hS1 (by positivity) hid
  rw [← hG, ← hQ] at hd
  linarith

/-- Exact factorisation of the degree-2 rational cosine majorant. -/
theorem weight_factor (S : ℝ) :
    (4 / 3 - 7 / 9 * (1 - 2 * S ^ 2) - 1 / 9 * (2 * (1 - 2 * S ^ 2) ^ 2 - 1)) - 2 * S
      = 2 / 9 * (2 * S - 1) ^ 2 * (S + 2) * (1 - S) := by ring

/-- Pointwise non-negativity of the degree-2 cosine majorant on `[0, 1]`. -/
theorem weight_majorant (S : ℝ) (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    2 * S ≤ 4 / 3 - 7 / 9 * (1 - 2 * S ^ 2) - 1 / 9 * (2 * (1 - 2 * S ^ 2) ^ 2 - 1) := by
  have := weight_factor S
  have : 0 ≤ 2 / 9 * (2 * S - 1) ^ 2 * (S + 2) * (1 - S) := by
    apply mul_nonneg; apply mul_nonneg; positivity; linarith; linarith
  linarith

/-- Trig-free bound for the error-multiplier sum: `4(1 - S) ≤ 2(1 + Re z)`. -/
theorem mu_sq_bound (S : ℝ) (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    4 * (1 - S) ≤ 2 * (1 + (1 - 2 * S ^ 2)) := by
  nlinarith

/-- Cleared-denominator polynomial contradiction for Subcase 3b (`α = 4/3`, `ε = 0`, `q ≥ 16`). -/
theorem final_3b_eps0 (q : ℝ) (hq : 16 ≤ q) :
    9 * (q ^ 2 - q - 4) * (q ^ 2 + q - 4) < 2 * q ^ 3 * (q - 7) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 ≤ k ∧ q = 16 + k := ⟨q - 16, by linarith, by ring⟩
  nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, pow_nonneg hk 5]

/-- Cleared-denominator polynomial contradiction for Subcase 3b (`α = 4/3`, `ε = 1`, `q ≥ 16`). -/
theorem final_3b_eps1 (q : ℝ) (hq : 16 ≤ q) :
    9 * (q ^ 2 - q - 4) * (q - 2) < 2 * (q - 1) ^ 2 * (q - 6) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 ≤ k ∧ q = 16 + k := ⟨q - 16, by linarith, by ring⟩
  nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4]

/-- Cleared-denominator polynomial contradiction for Subcase 3a (`α = 1`, `ε = 0`, `q ≥ 10`). -/
theorem final_3a_eps0 (q : ℝ) (hq : 10 ≤ q) :
    2 * (q ^ 2 - q - 4) * (q ^ 2 + q - 4) < q ^ 3 * (q - 5) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 ≤ k ∧ q = 10 + k := ⟨q - 10, by linarith, by ring⟩
  nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, pow_nonneg hk 5]

/-- Cleared-denominator polynomial contradiction for Subcase 3a (`α = 1`, `ε = 1`, `q ≥ 10`). -/
theorem final_3a_eps1 (q : ℝ) (hq : 10 ≤ q) :
    2 * (q ^ 2 - q - 4) * (q - 2) < (q - 1) ^ 2 * (q - 4) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 ≤ k ∧ q = 10 + k := ⟨q - 10, by linarith, by ring⟩
  nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4]

end Erdos811TrigFree
