import SpinorWY.Factor
import SpinorWY.Hopf

/-!
# The factor `diag(1, r e^{iφ})` on the sphere

`sphereMap r φ` is the map of the sphere induced by `H(e₂; r, φ)`. The height `z' ` does not depend on
`φ`, the transverse part is rotated by `φ` and scaled, and `1 - z' = ρ(r, z) (1 - z)`.
-/

namespace SpinorWY

open Matrix Filter Topology
open scoped ComplexConjugate

/-- `e₂ = (0, 1) ∈ ℂ²`. -/
def e₂ : Fin 2 → ℂ := ![0, 1]

theorem e₂_unit : star e₂ ⬝ᵥ e₂ = 1 := by simp [e₂, dotProduct, Fin.sum_univ_two]

theorem factor_e₂ (r φ : ℝ) : factor e₂ r φ = !![1, 0; 0, polar r φ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [factor, rankOne_apply, e₂]

theorem factor_e₂_mulVec (r φ : ℝ) (w : Fin 2 → ℂ) :
    factor e₂ r φ *ᵥ w = ![w 0, polar r φ * w 1] := by
  rw [factor_e₂]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-! ### The denominator -/

/-- `(1 + r²) + (1 - r²) z`. -/
def den (r z : ℝ) : ℝ := (1 + r ^ 2) + (1 - r ^ 2) * z

/-- The denominator as a convex combination of `1` and `r²`. -/
theorem den_eq (r z : ℝ) : den r z = (1 + z) + r ^ 2 * (1 - z) := by unfold den; ring

theorem den_pos {r z : ℝ} (hr : 0 < r) (hz : z ∈ Set.Icc (-1 : ℝ) 1) : 0 < den r z := by
  rw [den_eq]
  rcases eq_or_lt_of_le hz.2 with rfl | h
  · norm_num
  · have : 0 < r ^ 2 * (1 - z) := mul_pos (pow_pos hr 2) (by linarith)
    linarith [hz.1]

/-- Positivity fails for `r = 0` exactly at the south pole, where `H(e₂; 0, φ) e₂ = 0`. -/
theorem den_eq_zero_iff {r z : ℝ} (hr : 0 ≤ r) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    den r z = 0 ↔ r = 0 ∧ z = -1 := by
  constructor
  · intro h
    rcases eq_or_lt_of_le hr with rfl | hr'
    · refine ⟨rfl, ?_⟩
      rw [den_eq] at h
      linarith
    · exact absurd h (den_pos hr' hz).ne'
  · rintro ⟨rfl, rfl⟩; norm_num [den]

/-! ### Exact action on the sphere -/

/-- The induced map of the sphere. -/
noncomputable def sphereMap (r φ : ℝ) (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * r / den r (s 2) * (Real.cos φ * s 0 - Real.sin φ * s 1),
    2 * r / den r (s 2) * (Real.sin φ * s 0 + Real.cos φ * s 1),
    ((1 + r ^ 2) * s 2 + (1 - r ^ 2)) / den r (s 2)]

theorem sphereMap_zero (r φ : ℝ) (s : Fin 3 → ℝ) : sphereMap r φ s 0
    = 2 * r / den r (s 2) * (Real.cos φ * s 0 - Real.sin φ * s 1) := rfl

theorem sphereMap_one (r φ : ℝ) (s : Fin 3 → ℝ) : sphereMap r φ s 1
    = 2 * r / den r (s 2) * (Real.sin φ * s 0 + Real.cos φ * s 1) := rfl

theorem sphereMap_two (r φ : ℝ) (s : Fin 3 → ℝ) : sphereMap r φ s 2
    = ((1 + r ^ 2) * s 2 + (1 - r ^ 2)) / den r (s 2) := rfl

theorem spinNormSq_factor (r φ : ℝ) (w : Fin 2 → ℂ) :
    spinNormSq (factor e₂ r φ *ᵥ w)
      = Complex.normSq (w 0) + r ^ 2 * Complex.normSq (w 1) := by
  rw [factor_e₂_mulVec, spinNormSq]
  simp [Complex.normSq_eq_norm_sq, norm_polar, mul_pow]

theorem two_mul_spinNormSq_factor {w : Fin 2 → ℂ} (hw : w ≠ 0) (r φ : ℝ) :
    2 * spinNormSq (factor e₂ r φ *ᵥ w) = spinNormSq w * den r (hopf w 2) := by
  have h := (spinNormSq_pos hw).ne'
  rw [spinNormSq_factor, den, hopf_two_apply]
  field_simp
  unfold spinNormSq
  ring

theorem polar_re (r φ : ℝ) : (polar r φ).re = r * Real.cos φ := by
  rw [polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem polar_im (r φ : ℝ) : (polar r φ).im = r * Real.sin φ := by
  rw [polar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem hopf_height_mem {w : Fin 2 → ℂ} (hw : w ≠ 0) : hopf w 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := hopf_dot_self hw
  rw [dot_three] at h
  constructor <;> nlinarith [sq_nonneg (hopf w 0), sq_nonneg (hopf w 1), sq_nonneg (hopf w 2)]

theorem factor_mulVec_ne_zero {w : Fin 2 → ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    factor e₂ r φ *ᵥ w ≠ 0 := by
  intro h
  have h1 := two_mul_spinNormSq_factor hw r φ
  have h2 := mul_pos (spinNormSq_pos hw) (den_pos hr (hopf_height_mem hw))
  rw [h] at h1
  simp [spinNormSq] at h1
  unfold spinNormSq at h2
  rcases h1 with h1 | h1
  · rw [h1, zero_mul] at h2; exact lt_irrefl _ h2
  · rw [h1, mul_zero] at h2; exact lt_irrefl _ h2

/-- **Exact action.** `hopf (H(e₂; r, φ) w) = sphereMap r φ (hopf w)` for `r > 0`, `w ≠ 0`. -/
theorem hopf_factor {w : Fin 2 → ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    hopf (factor e₂ r φ *ᵥ w) = sphereMap r φ (hopf w) := by
  have hN := (spinNormSq_pos hw).ne'
  have hD := (den_pos hr (hopf_height_mem hw)).ne'
  have hM : spinNormSq (factor e₂ r φ *ᵥ w) = spinNormSq w * den r (hopf w 2) / 2 := by
    rw [← two_mul_spinNormSq_factor hw r φ]; ring
  have he : conj ((factor e₂ r φ *ᵥ w) 0) * (factor e₂ r φ *ᵥ w) 1
      = polar r φ * (conj (w 0) * w 1) := by
    rw [factor_e₂_mulVec]
    simp only [cons_val_zero, cons_val_one]
    ring
  have hx := hopf_zero_apply w
  have hy := hopf_one_apply w
  rw [eq_div_iff hN] at hx hy
  apply ext_three
  · rw [hopf_zero_apply, he, hM, Complex.mul_re, polar_re, polar_im]
    rw [sphereMap_zero]
    field_simp
    linear_combination (-Real.cos φ) * hx + Real.sin φ * hy
  · rw [hopf_one_apply, he, hM, Complex.mul_im, polar_re, polar_im]
    rw [sphereMap_one]
    field_simp
    linear_combination (-Real.sin φ) * hx - Real.cos φ * hy
  · have hz := hopf_two_apply w
    rw [eq_div_iff hN] at hz
    have h0 : Complex.normSq (w 0) = spinNormSq w * (1 + hopf w 2) / 2 := by
      unfold spinNormSq at hz ⊢; linarith
    have h1 : Complex.normSq (w 1) = spinNormSq w * (1 - hopf w 2) / 2 := by
      unfold spinNormSq at hz ⊢; linarith
    rw [hopf_two_apply, hM, factor_e₂_mulVec]
    simp only [sphereMap_two, cons_val_zero, cons_val_one, map_mul,
      Complex.normSq_eq_norm_sq (polar r φ), norm_polar, sq_abs]
    rw [h0, h1]
    field_simp
    ring

/-- **Decoupling.** The height is a Möbius function of `z` alone, the same for every `φ`. -/
theorem height_factor {w : Fin 2 → ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    hopf (factor e₂ r φ *ᵥ w) 2
      = ((1 + r ^ 2) * hopf w 2 + (1 - r ^ 2)) / ((1 + r ^ 2) + (1 - r ^ 2) * hopf w 2) := by
  rw [hopf_factor hw hr]; simp [sphereMap, den]

theorem height_factor_phase_indep {w : Fin 2 → ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (φ φ' : ℝ) :
    hopf (factor e₂ r φ *ᵥ w) 2 = hopf (factor e₂ r φ' *ᵥ w) 2 := by
  rw [height_factor hw hr, height_factor hw hr]

/-- **Transverse part.** `x' + iy' = (2r / D) e^{iφ} (x + iy)`: rotation by exactly `φ`, scaling by
`2r / ((1 + r²) + (1 - r²) z)`. -/
theorem transverse_factor {w : Fin 2 → ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    (⟨hopf (factor e₂ r φ *ᵥ w) 0, hopf (factor e₂ r φ *ᵥ w) 1⟩ : ℂ)
      = ((2 * r / ((1 + r ^ 2) + (1 - r ^ 2) * hopf w 2) : ℝ) : ℂ)
        * Complex.exp (φ * Complex.I) * ⟨hopf w 0, hopf w 1⟩ := by
  rw [hopf_factor hw hr, mul_assoc]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp [sphereMap, den]
  · rw [Complex.im_ofReal_mul, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp only [sphereMap_one, den]
    ring

/-! ### The contraction ratio -/

/-- `ρ(r, z) = 2 r² / ((1 + r²) + (1 - r²) z)`. -/
noncomputable def rhoPCS (r z : ℝ) : ℝ := 2 * r ^ 2 / ((1 + r ^ 2) + (1 - r ^ 2) * z)

theorem rhoPCS_eq (r z : ℝ) : rhoPCS r z = 2 * r ^ 2 / den r z := rfl

/-- `1 - z' = ρ(r, z) (1 - z)` on the sphere. -/
theorem one_sub_sphereMap {r z : ℝ} (hr : 0 < r) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    1 - ((1 + r ^ 2) * z + (1 - r ^ 2)) / den r z = rhoPCS r z * (1 - z) := by
  have h := (den_pos hr hz).ne'
  rw [rhoPCS_eq]
  field_simp
  unfold den
  ring

/-- `1 + z' = (2 / D) (1 + z)`. -/
theorem one_add_sphereMap {r z : ℝ} (hr : 0 < r) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    1 + ((1 + r ^ 2) * z + (1 - r ^ 2)) / den r z = 2 / den r z * (1 + z) := by
  have h := (den_pos hr hz).ne'
  field_simp
  unfold den
  ring

/-- **Projective contraction formula** on spinors. -/
theorem one_sub_height_factor {w : Fin 2 → ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    1 - hopf (factor e₂ r φ *ᵥ w) 2 = rhoPCS r (hopf w 2) * (1 - hopf w 2) := by
  rw [height_factor hw hr]
  exact one_sub_sphereMap hr (hopf_height_mem hw)

theorem rhoPCS_pos {r z : ℝ} (hr : 0 < r) (hz : z ∈ Set.Icc (-1 : ℝ) 1) : 0 < rhoPCS r z :=
  div_pos (by positivity) (den_pos hr hz)

/-- `ρ(r, z) < 1` for every `z ∈ (-1, 1]`. -/
theorem rhoPCS_lt_one {r z : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hz : z ∈ Set.Ioc (-1 : ℝ) 1) :
    rhoPCS r z < 1 := by
  rw [rhoPCS_eq, div_lt_one (den_pos hr₀ ⟨hz.1.le, hz.2⟩)]
  have : 0 < (1 - r ^ 2) * (1 + z) := mul_pos (by nlinarith) (by linarith [hz.1])
  unfold den
  linarith

theorem rhoPCS_strictAntiOn {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    StrictAntiOn (rhoPCS r) (Set.Icc (-1) 1) := by
  intro a ha b hb hab
  rw [rhoPCS_eq, rhoPCS_eq]
  refine div_lt_div_of_pos_left (by positivity) (den_pos hr₀ ha) ?_
  have : (1 - r ^ 2) * a < (1 - r ^ 2) * b := mul_lt_mul_of_pos_left hab (by nlinarith)
  unfold den
  linarith

/-- North pole value `r²`, for every `r`. -/
theorem rhoPCS_north (r : ℝ) : rhoPCS r 1 = r ^ 2 := by unfold rhoPCS; ring

/-- South pole value `1`, for `r ≠ 0`. -/
theorem rhoPCS_south {r : ℝ} (hr : r ≠ 0) : rhoPCS r (-1) = 1 := by
  unfold rhoPCS
  have : (1 + r ^ 2) + (1 - r ^ 2) * (-1) = 2 * r ^ 2 := by ring
  rw [this, div_self (by positivity)]

theorem rhoPCS_isLeast {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    IsLeast (rhoPCS r '' Set.Icc (-1) 1) (r ^ 2) := by
  refine ⟨⟨1, by norm_num, rhoPCS_north r⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [← rhoPCS_north r]
  exact (rhoPCS_strictAntiOn hr₀ hr₁).antitoneOn hz (by norm_num) hz.2

theorem rhoPCS_isGreatest {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    IsGreatest (rhoPCS r '' Set.Icc (-1) 1) 1 := by
  refine ⟨⟨-1, by norm_num, rhoPCS_south hr₀.ne'⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [← rhoPCS_south hr₀.ne']
  exact (rhoPCS_strictAntiOn hr₀ hr₁).antitoneOn (by norm_num) hz hz.1

/-- `ρ(r, z) → r²` as `z → 1`. -/
theorem rhoPCS_tendsto_north (r : ℝ) : Tendsto (rhoPCS r) (𝓝 1) (𝓝 (r ^ 2)) := by
  have h : Tendsto (fun z : ℝ => (1 + r ^ 2) + (1 - r ^ 2) * z) (𝓝 1)
      (𝓝 ((1 + r ^ 2) + (1 - r ^ 2) * 1)) := (by fun_prop : Continuous _).tendsto 1
  have h' := (tendsto_const_nhds (x := 2 * r ^ 2) (f := 𝓝 (1 : ℝ))).div h
    (by ring_nf; norm_num)
  rw [← rhoPCS_north r]
  exact h'

/-! ### The induced map -/

theorem height_mem {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) : s 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [dot_three] at hs
  constructor <;> nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2)]

/-- `f(s) · f(t)` for two points of the sphere. -/
theorem one_sub_sphereMap_dot {r : ℝ} (hr : 0 < r) (φ : ℝ) {s t : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1)
    (ht : t ⬝ᵥ t = 1) :
    1 - sphereMap r φ s ⬝ᵥ sphereMap r φ t
      = (2 * r / den r (s 2)) * (2 * r / den r (t 2)) * (1 - s ⬝ᵥ t) := by
  have hDs := (den_pos hr (height_mem hs)).ne'
  have hDt := (den_pos hr (height_mem ht)).ne'
  have hc := Real.sin_sq_add_cos_sq φ
  rw [dot_three, dot_three]
  simp only [sphereMap_zero, sphereMap_one, sphereMap_two]
  field_simp
  have e : den r (s 2) * den r (t 2)
      = ((1 + r ^ 2) * s 2 + (1 - r ^ 2)) * ((1 + r ^ 2) * t 2 + (1 - r ^ 2))
        + 4 * r ^ 2 * (1 - s 2 * t 2) := by unfold den; ring
  rw [e]
  linear_combination (-4 * r ^ 2 * (s 0 * t 0 + s 1 * t 1)) * hc

theorem sphereMap_mem {r : ℝ} (hr : 0 < r) (φ : ℝ) {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) :
    sphereMap r φ s ⬝ᵥ sphereMap r φ s = 1 := by
  have h := one_sub_sphereMap_dot hr φ hs hs
  rw [hs, sub_self, mul_zero] at h
  linarith

/-- The induced self-map of the sphere, for `r > 0`. -/
noncomputable def sphereSelfMap (r : ℝ) (hr : 0 < r) (φ : ℝ) (s : Sphere) : Sphere :=
  ⟨sphereMap r φ s.1, sphereMap_mem hr φ s.2⟩

theorem sphereMap_height_phase_indep (r φ φ' : ℝ) (s : Fin 3 → ℝ) :
    sphereMap r φ s 2 = sphereMap r φ' s 2 := by rw [sphereMap_two, sphereMap_two]

theorem one_sub_sphereMap_height {r : ℝ} (hr : 0 < r) (φ : ℝ) {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) :
    1 - sphereMap r φ s 2 = rhoPCS r (s 2) * (1 - s 2) :=
  one_sub_sphereMap hr (height_mem hs)

/-- The semigroup law on the sphere. -/
theorem sphereMap_comp {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (φ φ' : ℝ) {s : Fin 3 → ℝ}
    (hs : s ⬝ᵥ s = 1) :
    sphereMap r φ (sphereMap r' φ' s) = sphereMap (r * r') (φ + φ') s := by
  obtain ⟨w, hw, rfl⟩ := hopf_surjective hs
  rw [← hopf_factor hw hr', ← hopf_factor (factor_mulVec_ne_zero hw hr' φ') hr, mulVec_mulVec,
    factor_mul_factor e₂_unit, hopf_factor hw (mul_pos hr hr')]

/-! ### Polar caps -/

/-- Squared chordal distance. -/
def chordSq (s t : Fin 3 → ℝ) : ℝ := (s - t) ⬝ᵥ (s - t)

theorem chordSq_eq_norm_sq (s t : Fin 3 → ℝ) : chordSq s t = ‖WithLp.toLp 2 (s - t)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, chordSq, dot_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

theorem chordSq_eq {s t : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) (ht : t ⬝ᵥ t = 1) :
    chordSq s t = 2 * (1 - s ⬝ᵥ t) := by
  rw [chordSq, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs, ht, dotProduct_comm t s]
  ring

/-- `‖s - e₃‖² = 2 (1 - z)`. -/
theorem chordSq_north {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) : chordSq s north = 2 * (1 - s 2) := by
  rw [chordSq_eq hs north_mem, dot_three]; simp [north]

/-- **Polar caps.** On `z ≥ z₀ > -1` the map moves up, preserves the cap, and contracts the squared
chordal distance to the north pole by at least the factor `ρ(r, z₀) < 1`. -/
theorem polar_cap_contraction {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (φ : ℝ) {z₀ : ℝ}
    (hz₀ : z₀ ∈ Set.Ioc (-1 : ℝ) 1) {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) (h : z₀ ≤ s 2) :
    s 2 ≤ sphereMap r φ s 2 ∧ z₀ ≤ sphereMap r φ s 2 ∧
      chordSq (sphereMap r φ s) north ≤ rhoPCS r z₀ * chordSq s north ∧ rhoPCS r z₀ < 1 := by
  have hz := height_mem hs
  have hz' : s 2 ∈ Set.Ioc (-1 : ℝ) 1 := ⟨hz₀.1.trans_le h, hz.2⟩
  have e := one_sub_sphereMap_height hr₀ φ hs
  have h1 := rhoPCS_lt_one hr₀ hr₁ hz'
  have h2 : rhoPCS r (s 2) ≤ rhoPCS r z₀ :=
    (rhoPCS_strictAntiOn hr₀ hr₁).antitoneOn ⟨hz₀.1.le, hz₀.2⟩ hz h
  have h3 : 0 ≤ 1 - s 2 := by linarith [hz.2]
  have h4 : s 2 ≤ sphereMap r φ s 2 := by nlinarith
  refine ⟨h4, h.trans h4, ?_, rhoPCS_lt_one hr₀ hr₁ hz₀⟩
  rw [chordSq_north (sphereMap_mem hr₀ φ hs), chordSq_north hs, e]
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

/-- Iterates: `m` steps contract by `ρ(r, z₀)^m`. -/
theorem polar_cap_iterate {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (φ : ℝ) {z₀ : ℝ}
    (hz₀ : z₀ ∈ Set.Ioc (-1 : ℝ) 1) {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) (h : z₀ ≤ s 2) (m : ℕ) :
    (sphereMap r φ)^[m] s ⬝ᵥ (sphereMap r φ)^[m] s = 1 ∧ z₀ ≤ (sphereMap r φ)^[m] s 2 ∧
      chordSq ((sphereMap r φ)^[m] s) north ≤ rhoPCS r z₀ ^ m * chordSq s north := by
  induction m with
  | zero => simp [hs, h]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨-, h5, h6, -⟩ := polar_cap_contraction hr₀ hr₁ φ hz₀ h1 h2
    rw [Function.iterate_succ_apply']
    refine ⟨sphereMap_mem hr₀ φ h1, h5, h6.trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (rhoPCS_pos hr₀ ⟨hz₀.1.le, hz₀.2⟩).le

/-- Every orbit except the south pole converges to the north pole. -/
theorem iterate_tendsto_north {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (φ : ℝ) {s : Fin 3 → ℝ}
    (hs : s ⬝ᵥ s = 1) (h : s 2 ≠ -1) :
    Tendsto (fun m => chordSq ((sphereMap r φ)^[m] s) north) atTop (𝓝 0) := by
  have hz := height_mem hs
  have hz₀ : s 2 ∈ Set.Ioc (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hz.1 h.symm, hz.2⟩
  have hlim : Tendsto (fun m => rhoPCS r (s 2) ^ m * chordSq s north) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (rhoPCS_pos hr₀ hz).le
      (rhoPCS_lt_one hr₀ hr₁ hz₀)).mul_const (chordSq s north)
  refine squeeze_zero (fun m => ?_) (fun m => (polar_cap_iterate hr₀ hr₁ φ hz₀ hs le_rfl m).2.2) hlim
  rw [chordSq_eq_norm_sq]
  positivity

/-! ### The antipodal obstruction -/

theorem sphereMap_north (r φ : ℝ) : sphereMap r φ north = north := by
  have : den r 1 = 2 := by unfold den; ring
  apply ext_three <;> simp [sphereMap, north, this]

theorem sphereMap_south {r : ℝ} (hr : 0 < r) (φ : ℝ) : sphereMap r φ south = south := by
  have h : den r (-1) = 2 * r ^ 2 := by unfold den; ring
  apply ext_three
  · simp [sphereMap, south]
  · simp [sphereMap, south]
  · have hs : south 2 = -1 := rfl
    rw [sphereMap_two, hs, h]
    field_simp
    ring

/-- **Obstruction.** With two fixed points the induced map is not a strict contraction of the whole
sphere, for any distance function that separates points (chordal, geodesic, or any other). -/
theorem not_global_contraction {r : ℝ} (hr : 0 < r) (φ : ℝ) (d : Sphere → Sphere → ℝ)
    (hd : ∀ p q, p ≠ q → 0 < d p q) :
    ¬ ∃ K < 1, ∀ p q, d (sphereSelfMap r hr φ p) (sphereSelfMap r hr φ q) ≤ K * d p q := by
  rintro ⟨K, hK, h⟩
  have hN : sphereSelfMap r hr φ ⟨north, north_mem⟩ = ⟨north, north_mem⟩ :=
    Subtype.ext (sphereMap_north r φ)
  have hS : sphereSelfMap r hr φ ⟨south, south_mem⟩ = ⟨south, south_mem⟩ :=
    Subtype.ext (sphereMap_south hr φ)
  have h1 := h ⟨north, north_mem⟩ ⟨south, south_mem⟩
  rw [hN, hS] at h1
  have h2 := hd ⟨north, north_mem⟩ ⟨south, south_mem⟩ (by
    intro e
    have := congrFun (congrArg Subtype.val e) 2
    norm_num [north, south] at this)
  nlinarith

/-- The south pole repels: `‖s' - (-e₃)‖² > ‖s - (-e₃)‖²` away from the poles. -/
theorem south_repels {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (φ : ℝ) {s : Fin 3 → ℝ}
    (hs : s ⬝ᵥ s = 1) (h : s 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    chordSq s south < chordSq (sphereMap r φ s) south := by
  have hc : ∀ {t : Fin 3 → ℝ}, t ⬝ᵥ t = 1 → chordSq t south = 2 * (1 + t 2) := by
    intro t ht
    rw [chordSq_eq ht south_mem, dot_three]; simp [south]
  rw [hc hs, hc (sphereMap_mem hr₀ φ hs)]
  have e : 1 + sphereMap r φ s 2 = 2 / den r (s 2) * (1 + s 2) :=
    one_add_sphereMap hr₀ (height_mem hs)
  have h1 : 1 < 2 / den r (s 2) := by
    rw [one_lt_div (den_pos hr₀ (height_mem hs)), den_eq]
    nlinarith [h.2, mul_pos (show 0 < 1 - r ^ 2 by nlinarith) (show 0 < 1 - s 2 by linarith [h.2])]
  rw [e]
  nlinarith [h.1]

/-! ### Distances between two arbitrary points -/

/-- **Conformal identity.** `‖f s - f t‖² = λ(s) λ(t) ‖s - t‖²` with `λ(s) = 2r / D(r, z)`. -/
theorem chordSq_sphereMap {r : ℝ} (hr : 0 < r) (φ : ℝ) {s t : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1)
    (ht : t ⬝ᵥ t = 1) :
    chordSq (sphereMap r φ s) (sphereMap r φ t)
      = (2 * r / den r (s 2)) * (2 * r / den r (t 2)) * chordSq s t := by
  rw [chordSq_eq (sphereMap_mem hr φ hs) (sphereMap_mem hr φ ht), chordSq_eq hs ht,
    one_sub_sphereMap_dot hr φ hs ht]
  ring

theorem scale_lt_one_iff {r z : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    2 * r / den r z < 1 ↔ -(1 - r) / (1 + r) < z := by
  rw [div_lt_one (den_pos hr₀ hz), div_lt_iff₀ (by linarith)]
  have e : den r z - 2 * r = (1 - r) * (z * (1 + r) + (1 - r)) := by unfold den; ring
  constructor
  · intro h
    have : 0 < (1 - r) * (z * (1 + r) + (1 - r)) := by rw [← e]; linarith
    have := pos_of_mul_pos_right this (by linarith)
    linarith
  · intro h
    have : 0 < (1 - r) * (z * (1 + r) + (1 - r)) := mul_pos (by linarith) (by linarith)
    rw [← e] at this
    linarith

/-- **Which caps are contracted pairwise.** On the cap `z ≥ z₀` the map contracts the distance between
*any two* points by a uniform factor iff `z₀ > -(1 - r)/(1 + r)`. For lower caps only the distance to
the north pole is contracted. -/
theorem cap_pairwise_contraction_iff {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (φ : ℝ) {z₀ : ℝ}
    (hz₀ : z₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    (∃ K < 1, ∀ s t : Fin 3 → ℝ, s ⬝ᵥ s = 1 → t ⬝ᵥ t = 1 → z₀ ≤ s 2 → z₀ ≤ t 2 →
        chordSq (sphereMap r φ s) (sphereMap r φ t) ≤ K * chordSq s t)
      ↔ -(1 - r) / (1 + r) < z₀ := by
  have hz₀' : z₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hz₀.1.le, hz₀.2.le⟩
  have hD₀ := den_pos hr₀ hz₀'
  rw [← scale_lt_one_iff hr₀ hr₁ hz₀']
  have hl₀ : 0 < 2 * r / den r z₀ := div_pos (by linarith) hD₀
  constructor
  · rintro ⟨K, hK, h⟩
    -- two opposite points on the boundary circle
    set c := √(1 - z₀ ^ 2) with hc
    have hc2 : c ^ 2 = 1 - z₀ ^ 2 := Real.sq_sqrt (by nlinarith [hz₀.1, hz₀.2])
    have hcpos : 0 < c ^ 2 := by rw [hc2]; nlinarith [hz₀.1, hz₀.2]
    have hs : (![c, 0, z₀] : Fin 3 → ℝ) ⬝ᵥ ![c, 0, z₀] = 1 := by
      rw [dot_three]; simp; nlinarith
    have ht : (![-c, 0, z₀] : Fin 3 → ℝ) ⬝ᵥ ![-c, 0, z₀] = 1 := by
      rw [dot_three]; simp; nlinarith
    have h1 := h _ _ hs ht (by simp) (by simp)
    rw [chordSq_sphereMap hr₀ φ hs ht] at h1
    have h2 : 0 < chordSq (![c, 0, z₀] : Fin 3 → ℝ) ![-c, 0, z₀] := by
      rw [chordSq, dot_three]; simp; nlinarith
    simp only [cons_val_two, tail_cons, head_cons] at h1
    have h3 := le_of_mul_le_mul_right h1 h2
    by_contra hge
    push Not at hge
    nlinarith
  · intro h
    refine ⟨(2 * r / den r z₀) ^ 2, by nlinarith, ?_⟩
    intro s t hs ht hs₀ ht₀
    have hmono : ∀ {x : Fin 3 → ℝ}, x ⬝ᵥ x = 1 → z₀ ≤ x 2 →
        0 ≤ 2 * r / den r (x 2) ∧ 2 * r / den r (x 2) ≤ 2 * r / den r z₀ := by
      intro x hx hx₀
      refine ⟨(div_pos (by linarith) (den_pos hr₀ (height_mem hx))).le, ?_⟩
      refine div_le_div_of_nonneg_left (by linarith) hD₀ ?_
      have : (1 - r ^ 2) * z₀ ≤ (1 - r ^ 2) * x 2 :=
        mul_le_mul_of_nonneg_left hx₀ (by nlinarith)
      unfold den; linarith
    rw [chordSq_sphereMap hr₀ φ hs ht, sq]
    refine mul_le_mul_of_nonneg_right ?_ (by rw [chordSq_eq_norm_sq]; positivity)
    exact mul_le_mul (hmono hs hs₀).2 (hmono ht ht₀).2 (hmono ht ht₀).1 hl₀.le

end SpinorWY
