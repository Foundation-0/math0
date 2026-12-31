import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# The al-Tusi couple

The planar motion with centre distance `R - r`, epicycle radius `r` and angular ratio `k` is

  `x θ = (R - r) cos θ + r cos ((k - 1) θ)`,  `y θ = (R - r) sin θ - r sin ((k - 1) θ)`.

At `R = 2r`, `k = 2` the motion is confined to a diameter. At `k = 2`, `R ≠ 2r` it is an ellipse with
semi-axes `|R|` and `|R - 2r|`.
-/

namespace TusiKashiSchurStiefel

open Real Set

/-- Horizontal coordinate of the two-circle motion. -/
noncomputable def coupleX (R r k θ : ℝ) : ℝ := (R - r) * cos θ + r * cos ((k - 1) * θ)

/-- Vertical coordinate of the two-circle motion. -/
noncomputable def coupleY (R r k θ : ℝ) : ℝ := (R - r) * sin θ - r * sin ((k - 1) * θ)

theorem coupleX_two (R r θ : ℝ) : coupleX R r 2 θ = R * cos θ := by
  have h : ((2 : ℝ) - 1) * θ = θ := by ring
  rw [coupleX, h]; ring

theorem coupleY_two (R r θ : ℝ) : coupleY R r 2 θ = (R - 2 * r) * sin θ := by
  have h : ((2 : ℝ) - 1) * θ = θ := by ring
  rw [coupleY, h]; ring

/-! ### Rectilinear collapse and its converse -/

/-- **al-Tusi couple.** For `R = 2r`, `k = 2` the vertical coordinate vanishes identically and the
horizontal one is `2r cos θ`. -/
theorem tusi_rectilinear (r θ : ℝ) :
    coupleY (2 * r) r 2 θ = 0 ∧ coupleX (2 * r) r 2 θ = 2 * r * cos θ := by
  rw [coupleX_two, coupleY_two]
  exact ⟨by ring, rfl⟩

/-- The point sweeps exactly the diameter `[-2r, 2r] × {0}`. -/
theorem tusi_range {r : ℝ} (hr : 0 < r) :
    range (fun θ => (coupleX (2 * r) r 2 θ, coupleY (2 * r) r 2 θ)) =
      Icc (-(2 * r)) (2 * r) ×ˢ {0} := by
  ext ⟨a, b⟩
  simp only [mem_range, (tusi_rectilinear r _).1, (tusi_rectilinear r _).2, Prod.mk.injEq,
    mem_prod, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨θ, rfl, rfl⟩
    exact ⟨⟨by nlinarith [neg_one_le_cos θ], by nlinarith [cos_le_one θ]⟩, rfl⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    have h2r : 0 < 2 * r := by linarith
    refine ⟨arccos (a / (2 * r)), ?_, rfl⟩
    rw [cos_arccos (by rw [le_div_iff₀ h2r]; linarith) (by rw [div_le_one h2r]; exact h2)]
    field_simp

/-- **Converse at `k = 2`.** The motion is rectilinear along the `x`-axis only when `R = 2r`. -/
theorem tusi_converse (R r : ℝ) : (∀ θ, coupleY R r 2 θ = 0) ↔ R = 2 * r := by
  simp only [coupleY_two]
  constructor
  · intro h
    have := h (π / 2)
    rw [sin_pi_div_two] at this
    linarith
  · rintro rfl θ
    ring

/-- **Converse for every angular ratio.** With nonzero radii, `y` vanishes identically exactly for the
al-Tusi couple `R = 2r`, `k = 2`, and for the degenerate motion `R = r`, `k = 1`, whose point never
moves. -/
theorem rectilinear_iff {R r : ℝ} (k : ℝ) (hR : R ≠ 0) (hr : r ≠ 0) :
    (∀ θ, coupleY R r k θ = 0) ↔ (R = 2 * r ∧ k = 2) ∨ (R = r ∧ k = 1) := by
  constructor
  · intro h
    have hlin (m θ : ℝ) : HasDerivAt (fun t : ℝ => m * t) m θ := by
      simpa using (hasDerivAt_id θ).const_mul m
    have h1 (θ : ℝ) : (R - r) * cos θ - r * (cos ((k - 1) * θ) * (k - 1)) = 0 := by
      have hd := ((hasDerivAt_sin θ).const_mul (R - r)).sub
        (((hlin (k - 1) θ).sin).const_mul r)
      have h0 : HasDerivAt (fun θ => coupleY R r k θ) 0 θ := by
        simpa only [h] using hasDerivAt_const θ (0 : ℝ)
      exact hd.unique h0
    have h2 (θ : ℝ) : (R - r) * -sin θ - r * (-sin ((k - 1) * θ) * (k - 1) * (k - 1)) = 0 := by
      have hd := ((hasDerivAt_cos θ).const_mul (R - r)).sub
        ((((hlin (k - 1) θ).cos).mul_const (k - 1)).const_mul r)
      have h0 : HasDerivAt (fun θ => (R - r) * cos θ - r * (cos ((k - 1) * θ) * (k - 1))) 0 θ := by
        simpa only [h1] using hasDerivAt_const θ (0 : ℝ)
      exact hd.unique h0
    have h10 : R - r = r * (k - 1) := by
      have := h1 0
      simp only [mul_zero, cos_zero] at this
      linarith
    -- the second derivative and the function itself are proportional to `sin ((k - 1) θ)`
    have h3 (θ : ℝ) : ((k - 1) ^ 2 - 1) * sin ((k - 1) * θ) = 0 := by
      have e0 := h θ
      have e2 := h2 θ
      rw [coupleY] at e0
      have : r * (((k - 1) ^ 2 - 1) * sin ((k - 1) * θ)) = 0 := by linear_combination e0 + e2
      exact (mul_eq_zero.mp this).resolve_left hr
    by_cases hk : k = 1
    · right
      subst hk
      exact ⟨by linarith, rfl⟩
    · left
      have hk' : k - 1 ≠ 0 := sub_ne_zero.mpr hk
      have h4 := h3 (π / 2 / (k - 1))
      rw [mul_div_cancel₀ _ hk', sin_pi_div_two, mul_one] at h4
      have h5 : (k - 2) * k = 0 := by linear_combination h4
      rcases mul_eq_zero.mp h5 with h6 | h6
      · have : k = 2 := by linarith
        subst this
        exact ⟨by linarith, rfl⟩
      · subst h6
        exact absurd (by linarith) hR
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) θ
    · exact (tusi_rectilinear r θ).1
    · simp [coupleY]

/-! ### The ellipse at `k = 2`, `R ≠ 2r` -/

theorem exists_angle {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) : ∃ θ, cos θ = u ∧ sin θ = v := by
  have h1 : -1 ≤ u := by nlinarith [sq_nonneg v]
  have h2 : u ≤ 1 := by nlinarith [sq_nonneg v]
  have h3 : sin (arccos u) = |v| := by
    rw [sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, sqrt_sq_eq_abs]
  rcases le_total 0 v with hv | hv
  · exact ⟨arccos u, cos_arccos h1 h2, by rw [h3, abs_of_nonneg hv]⟩
  · exact ⟨-arccos u, by rw [cos_neg, cos_arccos h1 h2],
      by rw [sin_neg, h3, abs_of_nonpos hv, neg_neg]⟩

/-- **Non-degenerate ellipse.** For `k = 2` and `R ≠ 2r`, `R ≠ 0`, the locus of the motion is the
whole ellipse `x² / R² + y² / (R - 2r)² = 1`. -/
theorem ellipse_locus {R r : ℝ} (hR : R ≠ 0) (h : R ≠ 2 * r) :
    range (fun θ => (coupleX R r 2 θ, coupleY R r 2 θ)) =
      {p : ℝ × ℝ | p.1 ^ 2 / R ^ 2 + p.2 ^ 2 / (R - 2 * r) ^ 2 = 1} := by
  have hs : R - 2 * r ≠ 0 := sub_ne_zero.mpr h
  ext ⟨a, b⟩
  simp only [mem_range, coupleX_two, coupleY_two, Prod.mk.injEq, mem_ofPred_eq]
  constructor
  · rintro ⟨θ, rfl, rfl⟩
    rw [mul_pow, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hR),
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hs), cos_sq_add_sin_sq]
  · intro hab
    obtain ⟨θ, hc, hs'⟩ := exists_angle (u := a / R) (v := b / (R - 2 * r))
      (by rw [div_pow, div_pow]; exact hab)
    exact ⟨θ, by rw [hc]; field_simp, by rw [hs']; field_simp⟩

/-- The ellipse equation along the motion. -/
theorem ellipse_equation {R r : ℝ} (hR : R ≠ 0) (h : R ≠ 2 * r) (θ : ℝ) :
    coupleX R r 2 θ ^ 2 / R ^ 2 + coupleY R r 2 θ ^ 2 / (R - 2 * r) ^ 2 = 1 := by
  have : (coupleX R r 2 θ, coupleY R r 2 θ) ∈
      range (fun θ => (coupleX R r 2 θ, coupleY R r 2 θ)) := ⟨θ, rfl⟩
  rw [ellipse_locus hR h] at this
  exact this

/-- The semi-axes: `|x| ≤ |R|` and `|y| ≤ |R - 2r|`, both attained, and both positive. -/
theorem ellipse_semiaxes {R r : ℝ} (hR : R ≠ 0) (h : R ≠ 2 * r) :
    0 < |R| ∧ 0 < |R - 2 * r| ∧
      (∀ θ, |coupleX R r 2 θ| ≤ |R|) ∧ |coupleX R r 2 0| = |R| ∧
      (∀ θ, |coupleY R r 2 θ| ≤ |R - 2 * r|) ∧ |coupleY R r 2 (π / 2)| = |R - 2 * r| := by
  refine ⟨abs_pos.mpr hR, abs_pos.mpr (sub_ne_zero.mpr h), fun θ => ?_, ?_, fun θ => ?_, ?_⟩
  · rw [coupleX_two, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)
  · rw [coupleX_two, cos_zero, mul_one]
  · rw [coupleY_two, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)
  · rw [coupleY_two, sin_pi_div_two, mul_one]

/-! ### Complex phases -/

section Phases

open Complex (I)
open scoped ComplexConjugate

/-- The motion as a sum of two uniform rotations. -/
theorem couple_eq_phases (R r k θ : ℝ) :
    (coupleX R r k θ : ℂ) + coupleY R r k θ * I =
      (R - r) * Complex.exp (θ * I) + r * Complex.exp (-(((k - 1) * θ : ℝ) * I)) := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, coupleX,
    coupleY]
  push_cast
  ring

/-- **Phase-pair cancellation.** `r e^{iθ} + r e^{-iθ} = 2r cos θ`. -/
theorem phase_pair (r θ : ℝ) :
    (r : ℂ) * Complex.exp (θ * I) + r * Complex.exp (-(θ * I)) = ((2 * r * cos θ : ℝ) : ℂ) := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

theorem phase_pair_im (r θ : ℝ) :
    ((r : ℂ) * Complex.exp (θ * I) + r * Complex.exp (-(θ * I))).im = 0 := by
  rw [phase_pair, Complex.ofReal_im]

/-- A single rotating phase is real exactly at the integer multiples of `π`. -/
theorem single_phase_real_iff (θ : ℝ) :
    (Complex.exp (θ * I)).im = 0 ↔ ∃ n : ℤ, θ = n * π := by
  rw [Complex.exp_ofReal_mul_I_im, sin_eq_zero_iff]
  exact exists_congr fun n => eq_comm

/-- A counter-rotating pair with complex amplitudes `a`, `b` stays real for all `θ` exactly when
`b` is the conjugate of `a`. -/
theorem phase_pair_real_iff (a b : ℂ) :
    (∀ θ : ℝ, (a * Complex.exp (θ * I) + b * Complex.exp (-(θ * I))).im = 0) ↔ b = conj a := by
  have key (θ : ℝ) : (a * Complex.exp (θ * I) + b * Complex.exp (-(θ * I))).im =
      (a.im + b.im) * cos θ + (a.re - b.re) * sin θ := by
    rw [← neg_mul, ← Complex.ofReal_neg]
    simp only [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, cos_neg, sin_neg]
    ring
  simp only [key]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h (π / 2)
    simp only [cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two] at h0 h1
    apply Complex.ext
    · rw [Complex.conj_re]; linarith
    · rw [Complex.conj_im]; linarith
  · rintro rfl θ
    rw [Complex.conj_re, Complex.conj_im]
    ring

/-- **Real harmonic synthesis.** A conjugate pair of counter-rotating phases is the real harmonic of
amplitude `2‖a‖` and phase `arg a`. -/
theorem conj_pair_eq_harmonic (a : ℂ) (θ : ℝ) :
    a * Complex.exp (θ * I) + conj a * Complex.exp (-(θ * I)) =
      ((2 * ‖a‖ * cos (θ + a.arg) : ℝ) : ℂ) := by
  have h : a * Complex.exp (θ * I) = ‖a‖ * Complex.exp ((θ + a.arg : ℝ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have h' : conj a * Complex.exp (-(θ * I)) = ‖a‖ * Complex.exp (-((θ + a.arg : ℝ) * I)) := by
    have := congrArg conj h
    simpa only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, mul_neg] using this
  rw [h, h', phase_pair]

end Phases

/-! ### Velocity and acceleration -/

theorem tusi_hasDerivAt (r θ : ℝ) :
    HasDerivAt (coupleX (2 * r) r 2) (-(2 * r * sin θ)) θ := by
  have h : coupleX (2 * r) r 2 = fun θ => 2 * r * cos θ := funext fun θ => (tusi_rectilinear r θ).2
  rw [h, ← mul_neg]
  exact (hasDerivAt_cos θ).const_mul (2 * r)

theorem tusi_deriv (r : ℝ) : deriv (coupleX (2 * r) r 2) = fun θ => -(2 * r * sin θ) :=
  funext fun θ => (tusi_hasDerivAt r θ).deriv

theorem tusi_hasDerivAt_deriv (r θ : ℝ) :
    HasDerivAt (deriv (coupleX (2 * r) r 2)) (-(2 * r * cos θ)) θ := by
  rw [tusi_deriv]
  exact ((hasDerivAt_sin θ).const_mul (2 * r)).neg

/-- The vertical velocity vanishes identically, so the speed of the point is `|x'|`. -/
theorem tusi_hasDerivAt_vertical (r θ : ℝ) : HasDerivAt (coupleY (2 * r) r 2) 0 θ := by
  have h : coupleY (2 * r) r 2 = fun _ => 0 := funext fun θ => (tusi_rectilinear r θ).1
  rw [h]
  exact hasDerivAt_const θ 0

/-- **Simple harmonic motion**: `x'' + x = 0`. -/
theorem tusi_harmonic (r θ : ℝ) :
    deriv (deriv (coupleX (2 * r) r 2)) θ + coupleX (2 * r) r 2 θ = 0 := by
  rw [(tusi_hasDerivAt_deriv r θ).deriv, (tusi_rectilinear r θ).2]
  ring

/-- **Speed law.** The speed never exceeds `2r`, and over a half-turn `[0, π]` it equals `2r` only at
`π / 2` and vanishes only at the turning points `0` and `π`, where `x = 2r` and `x = -2r`. -/
theorem tusi_speed {r : ℝ} (hr : 0 < r) :
    (∀ θ, |deriv (coupleX (2 * r) r 2) θ| ≤ 2 * r) ∧
      (∀ θ ∈ Icc 0 π, |deriv (coupleX (2 * r) r 2) θ| = 2 * r ↔ θ = π / 2) ∧
      (∀ θ ∈ Icc 0 π, deriv (coupleX (2 * r) r 2) θ = 0 ↔ θ = 0 ∨ θ = π) ∧
      coupleX (2 * r) r 2 0 = 2 * r ∧ coupleX (2 * r) r 2 π = -(2 * r) := by
  have h2r : 0 < 2 * r := by linarith
  have habs (θ : ℝ) : |deriv (coupleX (2 * r) r 2) θ| = 2 * r * |sin θ| := by
    rw [tusi_deriv, abs_neg, abs_mul, abs_of_pos h2r]
  refine ⟨fun θ => ?_, fun θ hθ => ?_, fun θ hθ => ?_, ?_, ?_⟩
  · rw [habs]
    exact mul_le_of_le_one_right h2r.le (abs_sin_le_one θ)
  · rw [habs, mul_eq_left₀ h2r.ne', abs_of_nonneg (sin_nonneg_of_mem_Icc hθ)]
    constructor
    · intro h
      have hc : cos θ = cos (π / 2) := by
        rw [cos_pi_div_two]
        nlinarith [sin_sq_add_cos_sq θ]
      exact injOn_cos hθ ⟨by positivity, by linarith [pi_pos]⟩ hc
    · rintro rfl
      exact sin_pi_div_two
  · rw [tusi_deriv, neg_eq_zero, mul_eq_zero, or_iff_right h2r.ne']
    constructor
    · intro h
      by_contra hne
      push Not at hne
      exact (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 hne.1.symm)
        (lt_of_le_of_ne hθ.2 hne.2)).ne' h
    · rintro (rfl | rfl)
      · exact sin_zero
      · exact sin_pi
  · rw [(tusi_rectilinear r 0).2, cos_zero, mul_one]
  · rw [(tusi_rectilinear r π).2, cos_pi]
    ring

end TusiKashiSchurStiefel
