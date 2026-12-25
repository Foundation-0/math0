import Mathlib.Algebra.Order.Star.Real
import TusiKashiSchurStiefel.Loewner

/-!
# The gain `(1 + ρ)² / (1 + 2ρ)` and its value `1002001 / 2001`

`corrCov ρ = [1 + ρ, ρ; ρ, 1 + ρ] = 1 + ρ v vᵀ` with `v = (1, 1)`. For this matrix three ratios
coincide: the product of the diagonal over the determinant, the precision of one coordinate with
the correlation used over the precision with it ignored, and the same comparison for linear
filters. The common value is `(1 + ρ)² / (1 + 2ρ)`.
-/

namespace TusiKashiSchurStiefel

open Matrix Set

/-- The equicorrelated `2 × 2` matrix `1 + ρ v vᵀ`, `v = (1, 1)`. -/
def corrCov {K : Type*} [Field K] (ρ : K) : Matrix (Fin 2) (Fin 2) K := !![1 + ρ, ρ; ρ, 1 + ρ]

/-- Product of the diagonal entries over the determinant. -/
def diagGain {n K : Type*} [Fintype n] [DecidableEq n] [Field K] (V : Matrix n n K) : K :=
  (∏ i, V i i) / V.det

section Field

variable {K : Type*} [Field K]

theorem corrCov_eq (ρ : K) : corrCov ρ = 1 + ρ • vecMulVec ![1, 1] ![1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corrCov]

theorem corrCov_det (ρ : K) : (corrCov ρ).det = 1 + 2 * ρ := by
  rw [corrCov, det_fin_two_of]
  ring

/-- **Parametric gain**, over any field. -/
theorem diagGain_corrCov (ρ : K) : diagGain (corrCov ρ) = (1 + ρ) ^ 2 / (1 + 2 * ρ) := by
  rw [diagGain, corrCov_det, Fin.prod_univ_two]
  simp [corrCov, sq]

/-- Rescaling the covariance does not change the gain, so `σ² 1 + ρ v vᵀ` has the gain of
`corrCov (ρ / σ²)`. -/
theorem diagGain_smul {n : Type*} [Fintype n] [DecidableEq n] {c : K} (hc : c ≠ 0)
    (V : Matrix n n K) : diagGain (c • V) = diagGain V := by
  have h : ∏ i, (c • V) i i = c ^ Fintype.card n * ∏ i, V i i := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Matrix.smul_apply, smul_eq_mul]
  rw [diagGain, diagGain, det_smul, h, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem diagGain_scaled {σ₂ : K} (hσ : σ₂ ≠ 0) (ρ : K) :
    diagGain (σ₂ • (1 : Matrix (Fin 2) (Fin 2) K) + ρ • vecMulVec ![1, 1] ![1, 1]) =
      (1 + ρ / σ₂) ^ 2 / (1 + 2 * (ρ / σ₂)) := by
  rw [← diagGain_corrCov, ← diagGain_smul hσ (corrCov (ρ / σ₂)), corrCov_eq, smul_add, smul_smul,
    mul_div_cancel₀ _ hσ]

end Field

/-- **Exact rational witness**: at `ρ = 1000` the diagonal product is `1002001`, the determinant is
`2001`, and the gain is `1002001 / 2001`, which is in lowest terms. -/
theorem witness_rat :
    (∏ i, corrCov (1000 : ℚ) i i) = 1002001 ∧ (corrCov (1000 : ℚ)).det = 2001 ∧
      diagGain (corrCov (1000 : ℚ)) = 1002001 / 2001 ∧ Nat.Coprime 1002001 2001 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [Fin.prod_univ_two]
    norm_num [corrCov]
  · rw [corrCov_det]
    norm_num
  · rw [diagGain_corrCov]
    norm_num

theorem witness_real : diagGain (corrCov (1000 : ℝ)) = 1002001 / 2001 := by
  rw [diagGain_corrCov]
  norm_num

/-! ### Positive definite matrices -/

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem one_le_diagGain {V : Matrix n n ℝ} (hV : V.PosDef) : 1 ≤ diagGain V := by
  rw [diagGain, one_le_div hV.det_pos]
  exact hadamard_le hV

/-- The diagonal approximation loses precision exactly when `V` has a nonzero correlation. -/
theorem one_lt_diagGain_iff {V : Matrix n n ℝ} (hV : V.PosDef) : 1 < diagGain V ↔ ¬ V.IsDiag := by
  rw [diagGain, one_lt_div hV.det_pos, ← hadamard_eq_iff hV, (hadamard_le hV).lt_iff_ne]

end General

theorem corrCov_quadratic (ρ : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (corrCov ρ *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + ρ * (x 0 + x 1) ^ 2 := by
  simp only [corrCov, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
    cons_val', cons_val_fin_one]
  ring

theorem corrCov_isHermitian (ρ : ℝ) : (corrCov ρ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corrCov]

/-- `corrCov ρ` is a covariance matrix exactly for `ρ > -1/2`. -/
theorem corrCov_posDef_iff (ρ : ℝ) : (corrCov ρ).PosDef ↔ -1 / 2 < ρ := by
  constructor
  · intro h
    have := h.det_pos
    rw [corrCov_det] at this
    linarith
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos (corrCov_isHermitian ρ) fun x hx => ?_
    rw [star_trivial, corrCov_quadratic]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx (funext fun i => by fin_cases i <;> simp [hcon.1, hcon.2])
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hne with h0 | h0 <;> positivity
    rcases le_total 0 ρ with h0 | h0
    · nlinarith [mul_nonneg h0 (sq_nonneg (x 0 + x 1))]
    · -- the form equals `(1 + 2ρ)(x₀² + x₁²) - ρ (x₀ - x₁)²`
      nlinarith [mul_pos (show 0 < 1 + 2 * ρ by linarith) hpos,
        mul_nonneg (neg_nonneg.mpr h0) (sq_nonneg (x 0 - x 1))]

/-- Increasing `ρ` increases the covariance in the Loewner order. -/
theorem corrCov_loewner {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : (corrCov ρ₂ - corrCov ρ₁).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((corrCov_isHermitian ρ₂).sub (corrCov_isHermitian ρ₁)) fun x => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, corrCov_quadratic, corrCov_quadratic]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x 0 + x 1))]

/-- The gain exceeds one by `ρ² / (1 + 2ρ)`. -/
theorem gain_sub_one {ρ : ℝ} (h : -1 / 2 < ρ) :
    (1 + ρ) ^ 2 / (1 + 2 * ρ) = 1 + ρ ^ 2 / (1 + 2 * ρ) := by
  have h0 : 1 + 2 * ρ ≠ 0 := by linarith
  rw [div_eq_iff h0, add_mul, div_mul_cancel₀ _ h0]
  ring

/-- **A stronger correlated nuisance gives a larger relative gain**: the gain is strictly increasing
for `ρ ≥ 0`. -/
theorem gain_strictMonoOn : StrictMonoOn (fun ρ : ℝ => diagGain (corrCov ρ)) (Ici 0) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  simp only [diagGain_corrCov]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg ha hb, mul_pos (sub_pos.mpr hab) (sub_pos.mpr hab),
    mul_nonneg (mul_nonneg ha hb) (sub_pos.mpr hab).le]

/-- For `-1/2 < ρ ≤ 0` the gain is strictly decreasing, so it is least at `ρ = 0`. -/
theorem gain_strictAntiOn : StrictAntiOn (fun ρ : ℝ => diagGain (corrCov ρ)) (Ioc (-1 / 2) 0) := by
  intro a ha b hb hab
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  simp only [diagGain_corrCov]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  -- the difference is `(b - a) (-(a + b + 2ab))`, and `a + b + 2ab < 0` here
  have h1 : a + b + 2 * a * b < 0 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hb2) (show 0 ≤ 1 + 2 * a by linarith)]
  nlinarith [mul_pos (sub_pos.mpr hab) (neg_pos.mpr h1)]

/-- The relative gain is **not** monotone in the Loewner order in general. Adding the identity to
`corrCov 1` increases the covariance and lowers the gain from `4/3` to `9/8`. -/
theorem gain_not_loewner_monotone :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X.PosDef ∧ (Y - X).PosDef ∧
      diagGain X = 4 / 3 ∧ diagGain Y = 9 / 8 ∧ diagGain Y < diagGain X := by
  have h1 : diagGain (corrCov (1 : ℝ)) = 4 / 3 := by
    rw [diagGain_corrCov]
    norm_num
  have h2 : diagGain (corrCov (1 : ℝ) + 1) = 9 / 8 := by
    rw [diagGain, det_fin_two, Fin.prod_univ_two]
    norm_num [corrCov]
  refine ⟨corrCov 1, corrCov 1 + 1, (corrCov_posDef_iff 1).mpr (by norm_num), ?_, h1, h2, ?_⟩
  · rw [add_sub_cancel_left]
    exact PosDef.one
  · rw [h1, h2]
    norm_num

/-- The gain takes the value `1002001 / 2001` at exactly two admissible parameters, `1000` and
`-1000 / 2001`; the corresponding matrices are inverse to each other (`corrCov_inv'`). -/
theorem gain_eq_witness_iff {ρ : ℝ} (h : -1 / 2 < ρ) :
    diagGain (corrCov ρ) = 1002001 / 2001 ↔ ρ = 1000 ∨ ρ = -1000 / 2001 := by
  have h0 : 1 + 2 * ρ ≠ 0 := by linarith
  rw [diagGain_corrCov, div_eq_div_iff h0 (by norm_num)]
  constructor
  · intro h1
    have h2 : (ρ - 1000) * (2001 * ρ + 1000) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-! ### The same number as a precision ratio -/

theorem corrCov_inv {ρ : ℝ} (h : -1 / 2 < ρ) :
    (corrCov ρ)⁻¹ = (1 + 2 * ρ)⁻¹ • !![1 + ρ, -ρ; -ρ, 1 + ρ] := by
  have h0 : 1 + 2 * ρ ≠ 0 := by linarith
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corrCov, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
      | ring1
      | linear_combination mul_inv_cancel₀ h0

/-- The family is closed under inversion. -/
theorem corrCov_inv' {ρ : ℝ} (h : -1 / 2 < ρ) : (corrCov ρ)⁻¹ = corrCov (-ρ / (1 + 2 * ρ)) := by
  have h0 : 1 + 2 * ρ ≠ 0 := by linarith
  rw [corrCov_inv h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corrCov, div_eq_mul_inv] <;>
    first
      | ring1
      | linear_combination mul_inv_cancel₀ h0

/-- Whitened precision of `s` over its precision under the diagonal approximation of `V`. -/
noncomputable def precisionRatio {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℝ)
    (s : n → ℝ) : ℝ :=
  (s ⬝ᵥ (V⁻¹ *ᵥ s)) / (s ⬝ᵥ ((diagonal fun i => V i i)⁻¹ *ᵥ s))

theorem corrCov_diagonal (ρ : ℝ) :
    (diagonal fun i => corrCov ρ i i) = (1 + ρ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corrCov]

theorem precisionRatio_corrCov {ρ : ℝ} (h : -1 / 2 < ρ) (s : Fin 2 → ℝ) (hs : s ≠ 0) :
    precisionRatio (corrCov ρ) s =
      (1 + ρ) * ((1 + ρ) * (s 0 ^ 2 + s 1 ^ 2) - 2 * ρ * (s 0 * s 1)) /
        ((1 + 2 * ρ) * (s 0 ^ 2 + s 1 ^ 2)) := by
  have h0 : 1 + 2 * ρ ≠ 0 := by linarith
  have h1 : 1 + ρ ≠ 0 := by linarith
  have hne : s 0 ≠ 0 ∨ s 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hs (funext fun i => by fin_cases i <;> simp [hcon.1, hcon.2])
  have hpos : 0 < s 0 ^ 2 + s 1 ^ 2 := by
    rcases hne with h0 | h0 <;> positivity
  have hd : ((1 + ρ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 + ρ)⁻¹ • 1 := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ h1, one_smul, Matrix.one_mul]
  have e1 : s ⬝ᵥ ((corrCov ρ)⁻¹ *ᵥ s) =
      ((1 + ρ) * (s 0 ^ 2 + s 1 ^ 2) - 2 * ρ * (s 0 * s 1)) / (1 + 2 * ρ) := by
    rw [corrCov_inv h]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring
  have e2 : s ⬝ᵥ ((diagonal fun i => corrCov ρ i i)⁻¹ *ᵥ s) = (s 0 ^ 2 + s 1 ^ 2) / (1 + ρ) := by
    rw [corrCov_diagonal, hd, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct,
      Fin.sum_univ_two, smul_eq_mul]
    field_simp
  rw [precisionRatio, e1, e2]
  field_simp

/-- For the signal `(1, 0)` the precision ratio is the gain `(1 + ρ)² / (1 + 2ρ)`. -/
theorem precisionRatio_coordinate {ρ : ℝ} (h : -1 / 2 < ρ) :
    precisionRatio (corrCov ρ) ![1, 0] = (1 + ρ) ^ 2 / (1 + 2 * ρ) := by
  rw [precisionRatio_corrCov h _ (fun h0 => by simpa using congrFun h0 0)]
  simp [sq]

/-- For the signal `(1, -1)`, orthogonal to `v = (1, 1)`, the ratio is `1 + ρ` instead. -/
theorem precisionRatio_orthogonal {ρ : ℝ} (h : -1 / 2 < ρ) :
    precisionRatio (corrCov ρ) ![1, -1] = 1 + ρ := by
  have h0 : 1 + 2 * ρ ≠ 0 := by linarith
  rw [precisionRatio_corrCov h _ (fun h0 => by simpa using congrFun h0 0)]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [div_eq_iff (by norm_num [h0])]
  ring

/-- **Witness as a precision ratio.** At `ρ = 1000` the coordinate signal `(1, 0)` attains
`1002001 / 2001`, while the signal `(1, -1)` orthogonal to `v` gives `1001`. -/
theorem witness_precision :
    precisionRatio (corrCov 1000) ![1, 0] = 1002001 / 2001 ∧
      precisionRatio (corrCov 1000) ![1, -1] = 1001 := by
  rw [precisionRatio_coordinate (by norm_num), precisionRatio_orthogonal (by norm_num)]
  norm_num

/-- **Witness as a filter ratio.** For the signal `(1, 0)` the whitened filter has
`1002001 / 2001` times the signal-to-noise ratio of the isotropic filter; for `(1, -1)`, an
eigenvector of the covariance, the two filters are equally good. -/
theorem witness_filter :
    (![1, 0] ⬝ᵥ ((corrCov (1000 : ℝ))⁻¹ *ᵥ ![1, 0])) / filterSnr (corrCov 1000) ![1, 0] ![1, 0] =
        1002001 / 2001 ∧
      filterSnr (corrCov (1000 : ℝ)) ![1, -1] ![1, -1] =
        ![1, -1] ⬝ᵥ ((corrCov (1000 : ℝ))⁻¹ *ᵥ ![1, -1]) := by
  rw [corrCov_inv (by norm_num)]
  constructor <;>
  · simp only [filterSnr, corrCov_quadratic]
    norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- **Witness as a Schur complement.** Take one coordinate of `corrCov 1000` as nuisance and the
other as signal. Eliminating the nuisance lowers the signal variance from `1001` to `2001 / 1001`,
a factor `1002001 / 2001`. -/
theorem witness_schur :
    let N : Matrix (Fin 1) (Fin 1) ℝ := !![1001]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1000]
    (fromBlocks N B Bᵀ N).PosDef ∧ (N - Bᵀ * N⁻¹ * B).det = 2001 / 1001 ∧
      N.det / (N - Bᵀ * N⁻¹ * B).det = 1002001 / 2001 := by
  intro N B
  have hdet : (N - Bᵀ * N⁻¹ * B).det = 2001 / 1001 := by
    simp [N, B, Matrix.mul_apply]
    norm_num
  refine ⟨?_, hdet, ?_⟩
  · have h := ((corrCov_posDef_iff 1000).mpr (by norm_num)).submatrix (e := (finSumFinEquiv :
      Fin 1 ⊕ Fin 1 ≃ Fin 2)) (finSumFinEquiv.injective)
    convert h using 1
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num [N, B, corrCov]
  · rw [hdet]
    norm_num [N]

end TusiKashiSchurStiefel
