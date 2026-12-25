import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.IsDiag
import TusiKashiSchurStiefel.Schur

/-!
# Determinant and precision inequalities for positive definite matrices

`X ⪯ Y` (Loewner order) is written `(Y - X).PosSemidef`. The results are

* a comparison principle: `det X < det Y` whenever `tr (Y⁻¹ X) ≤ n` and `X ≠ Y`;
* its consequences: strict monotonicity of `det`, Hadamard's inequality and Fischer's inequality,
  each with its equality case;
* inversion reverses the Loewner order;
* the filter bound `(s ⬝ w)² / (w ⬝ V w) ≤ s ⬝ V⁻¹ s` with its equality case.
-/

namespace TusiKashiSchurStiefel

open Matrix

section Square

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `det M < exp (tr M - n)` for positive definite `M ≠ 1`, because `λ < exp (λ - 1)` for `λ ≠ 1`. -/
theorem det_lt_exp_trace {M : Matrix n n ℝ} (hM : M.PosDef) (h1 : M ≠ 1) :
    M.det < Real.exp (M.trace - Fintype.card n) := by
  have hH := hM.isHermitian
  have hdet : M.det = ∏ i, hH.eigenvalues i := by simpa using hH.det_eq_prod_eigenvalues
  have htr : M.trace - Fintype.card n = ∑ i, (hH.eigenvalues i - 1) := by
    have : M.trace = ∑ i, hH.eigenvalues i := by simpa using hH.trace_eq_sum_eigenvalues
    simp [this, Finset.sum_sub_distrib]
  obtain ⟨i, hi⟩ : ∃ i, hH.eigenvalues i ≠ 1 := by
    by_contra hall
    push Not at hall
    apply h1
    have h2 : (RCLike.ofReal ∘ hH.eigenvalues : n → ℝ) = fun _ => 1 :=
      funext fun i => by simp [hall i]
    rw [hH.spectral_theorem, h2, diagonal_one, map_one]
  rw [hdet, htr, Real.exp_sum]
  refine Finset.prod_lt_prod₀ (fun i _ => hM.eigenvalues_pos i) (fun i _ => ?_)
    ⟨i, Finset.mem_univ i, ?_⟩
  · linarith [Real.add_one_le_exp (hH.eigenvalues i - 1)]
  · linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hi)]

/-- A positive definite matrix can be whitened: `T Y Tᵀ = 1` and `Tᵀ T = Y⁻¹` for some invertible
`T`. -/
theorem exists_whitener {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    ∃ T : Matrix n n ℝ, IsUnit T ∧ Tᵀ * T = Y⁻¹ ∧ T * Y * Tᵀ = 1 := by
  open scoped MatrixOrder in
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.inv.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hT
  have hYu : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have h1 : Tᵀ * (T * Y) = 1 := by rw [← Matrix.mul_assoc, ← hT, nonsing_inv_mul _ hYu]
  have h2 : T * Y * Tᵀ = 1 := mul_eq_one_comm.mp h1
  refine ⟨T, ?_, hT.symm, h2⟩
  rw [Matrix.mul_assoc] at h2
  exact IsUnit.of_mul_eq_one _ h2

theorem posDef_congr {X T : Matrix n n ℝ} (hX : X.PosDef) (hT : IsUnit T) :
    (T * X * Tᵀ).PosDef := by
  have h := hX.mul_mul_conjTranspose_same (B := T)
    (vecMul_injective_iff_isUnit.mpr hT)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

omit [DecidableEq n] in
theorem posSemidef_congr {m : Type*} [Fintype m] {X : Matrix n n ℝ} (hX : X.PosSemidef)
    (T : Matrix m n ℝ) : (T * X * Tᵀ).PosSemidef := by
  have h := hX.mul_mul_conjTranspose_same T
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- **Comparison principle.** If `tr (Y⁻¹ X) ≤ n` and `X ≠ Y` then `det X < det Y`. -/
theorem det_lt_of_trace_inv_mul_le {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (htr : (Y⁻¹ * X).trace ≤ Fintype.card n) (hne : X ≠ Y) : X.det < Y.det := by
  obtain ⟨T, hTu, hTT, hTY⟩ := exists_whitener hY
  have hne1 : T * X * Tᵀ ≠ 1 := by
    intro h
    rw [← hTY] at h
    have hTu' : IsUnit Tᵀ := (isUnit_transpose T).mpr hTu
    exact hne (hTu.mul_left_cancel (hTu'.mul_right_cancel h))
  have h1 := det_lt_exp_trace (posDef_congr hX hTu) hne1
  have h2 : (T * X * Tᵀ).trace = (Y⁻¹ * X).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hTT]
  have h3 : (T * X * Tᵀ).det < 1 := by
    refine h1.trans_le ?_
    rw [Real.exp_le_one_iff, h2]
    linarith
  have h4 : (T * Y * Tᵀ).det = 1 := by rw [hTY, det_one]
  rw [← h4] at h3
  simp only [det_mul, det_transpose] at h3
  have hT0 : 0 < T.det * T.det :=
    mul_self_pos.mpr ((isUnit_iff_isUnit_det T).mp hTu).ne_zero
  nlinarith

/-- **Strict monotonicity of the determinant** in the Loewner order. -/
theorem det_lt_det_of_loewner {X Y : Matrix n n ℝ} (hX : X.PosDef) (hXY : (Y - X).PosSemidef)
    (hne : X ≠ Y) : X.det < Y.det := by
  have hY : Y.PosDef := by simpa using hX.add_posSemidef hXY
  refine det_lt_of_trace_inv_mul_le hX hY ?_ hne
  obtain ⟨T, -, hTT, hTY⟩ := exists_whitener hY
  have h1 : 0 ≤ (T * (Y - X) * Tᵀ).trace := (posSemidef_congr hXY T).trace_nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, hTY, trace_one, trace_mul_comm (T * X),
    ← Matrix.mul_assoc, hTT] at h1
  linarith

theorem det_le_det_of_loewner {X Y : Matrix n n ℝ} (hX : X.PosDef) (hXY : (Y - X).PosSemidef) :
    X.det ≤ Y.det := by
  rcases eq_or_ne X Y with rfl | hne
  · exact le_rfl
  · exact (det_lt_det_of_loewner hX hXY hne).le

/-- **Hadamard's inequality, strict form**: a positive definite matrix that is not diagonal has
determinant below the product of its diagonal entries. -/
theorem hadamard_lt {V : Matrix n n ℝ} (hV : V.PosDef) (hd : ¬ V.IsDiag) :
    V.det < ∏ i, V i i := by
  have hY : (diagonal fun i => V i i).PosDef := posDef_diagonal_iff.mpr fun i => hV.diag_pos
  rw [← det_diagonal]
  refine det_lt_of_trace_inv_mul_le hV hY (le_of_eq ?_) ?_
  · have hu : IsUnit fun i => V i i :=
      Pi.isUnit_iff.mpr fun i => (hV.diag_pos (i := i)).ne'.isUnit
    have h1 (i : n) : ((diagonal fun i => V i i)⁻¹ * V) i i = 1 := by
      rw [inv_diagonal, diagonal_mul, Ring.inverse_of_isUnit hu]
      have := congrFun hu.val_inv_mul i
      simpa using this
    simp [trace, h1]
  · intro h
    apply hd
    rw [h]
    exact isDiag_diagonal _

theorem hadamard_eq_iff {V : Matrix n n ℝ} (hV : V.PosDef) : V.det = ∏ i, V i i ↔ V.IsDiag := by
  constructor
  · intro h
    by_contra hd
    exact (hadamard_lt hV hd).ne h
  · intro h
    conv_lhs => rw [← h.diagonal_diag]
    rw [det_diagonal]
    rfl

theorem hadamard_le {V : Matrix n n ℝ} (hV : V.PosDef) : V.det ≤ ∏ i, V i i := by
  by_cases hd : V.IsDiag
  · exact ((hadamard_eq_iff hV).mpr hd).le
  · exact (hadamard_lt hV hd).le

/-! ### Inversion reverses the order -/

theorem inv_sub_inv_eq {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    X⁻¹ - Y⁻¹ = Y⁻¹ * (Y - X) * Y⁻¹ᵀ + (Y⁻¹ - X⁻¹) * X * (Y⁻¹ - X⁻¹)ᵀ := by
  have hXu : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  have hYu : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hXs : X⁻¹ᵀ = X⁻¹ := by
    have := hX.inv.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hYs : Y⁻¹ᵀ = Y⁻¹ := by
    have := hY.inv.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [transpose_sub, hXs, hYs]
  simp only [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hXu, nonsing_inv_mul _ hYu,
    Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hXu, Matrix.mul_one]
  abel

/-- **Inversion is antitone**: `0 ≺ X ⪯ Y` implies `Y⁻¹ ⪯ X⁻¹`. A larger covariance never gives a
larger precision. -/
theorem inv_antitone {X Y : Matrix n n ℝ} (hX : X.PosDef) (hXY : (Y - X).PosSemidef) :
    (X⁻¹ - Y⁻¹).PosSemidef := by
  have hY : Y.PosDef := by simpa using hX.add_posSemidef hXY
  rw [inv_sub_inv_eq hX hY]
  exact (posSemidef_congr hXY _).add (posSemidef_congr hX.posSemidef _)

/-- Strict version: `0 ≺ X ≺ Y` implies `Y⁻¹ ≺ X⁻¹`. -/
theorem inv_strictAnti {X Y : Matrix n n ℝ} (hX : X.PosDef) (hXY : (Y - X).PosDef) :
    (X⁻¹ - Y⁻¹).PosDef := by
  have hY : Y.PosDef := by simpa using hX.add hXY
  rw [inv_sub_inv_eq hX hY]
  exact (posDef_congr hXY hY.inv.isUnit).add_posSemidef (posSemidef_congr hX.posSemidef _)

/-- Precision of a signal direction `s` decreases when the covariance grows. -/
theorem precision_antitone {X Y : Matrix n n ℝ} (hX : X.PosDef) (hXY : (Y - X).PosSemidef)
    (s : n → ℝ) : s ⬝ᵥ (Y⁻¹ *ᵥ s) ≤ s ⬝ᵥ (X⁻¹ *ᵥ s) := by
  have h := (inv_antitone hX hXY).dotProduct_mulVec_nonneg s
  rw [star_trivial, sub_mulVec, dotProduct_sub] at h
  linarith

/-! ### Linear filters -/

/-- Signal-to-noise ratio of the linear filter `w` for the signal `s` in noise of covariance `V`. -/
noncomputable def filterSnr (V : Matrix n n ℝ) (s w : n → ℝ) : ℝ :=
  (s ⬝ᵥ w) ^ 2 / (w ⬝ᵥ (V *ᵥ w))

theorem mulVec_inv_mulVec {V : Matrix n n ℝ} (hV : V.PosDef) (s : n → ℝ) :
    V *ᵥ (V⁻¹ *ᵥ s) = s := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det V).mp hV.isUnit), one_mulVec]

omit [DecidableEq n] in
theorem dotProduct_mulVec_symm {V : Matrix n n ℝ} (hV : V.IsHermitian) (x y : n → ℝ) :
    x ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ (V *ᵥ x) := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hV
  rw [dotProduct_mulVec, ← mulVec_transpose, hV, dotProduct_comm]

/-- Completing the square around the whitened filter `V⁻¹ s`. -/
theorem filter_square {V : Matrix n n ℝ} (hV : V.PosDef) (s w : n → ℝ) (t : ℝ) :
    (w - t • (V⁻¹ *ᵥ s)) ⬝ᵥ (V *ᵥ (w - t • (V⁻¹ *ᵥ s))) =
      w ⬝ᵥ (V *ᵥ w) - 2 * t * (s ⬝ᵥ w) + t ^ 2 * (s ⬝ᵥ (V⁻¹ *ᵥ s)) := by
  have h1 : (V⁻¹ *ᵥ s) ⬝ᵥ (V *ᵥ w) = s ⬝ᵥ w := by
    rw [dotProduct_mulVec_symm hV.isHermitian, mulVec_inv_mulVec hV, dotProduct_comm]
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, mulVec_inv_mulVec hV, h1]
  rw [dotProduct_comm w s, dotProduct_comm (V⁻¹ *ᵥ s) s]
  ring

/-- **Whitening is optimal.** No linear filter exceeds the ratio `s ⬝ V⁻¹ s`. -/
theorem filterSnr_le {V : Matrix n n ℝ} (hV : V.PosDef) (s w : n → ℝ) :
    filterSnr V s w ≤ s ⬝ᵥ (V⁻¹ *ᵥ s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [filterSnr]
  rcases eq_or_ne w 0 with rfl | hw
  · simpa [filterSnr] using (hV.inv.posSemidef.dotProduct_mulVec_nonneg s)
  have hp : 0 < s ⬝ᵥ (V⁻¹ *ᵥ s) := by simpa using hV.inv.dotProduct_mulVec_pos hs
  have hq : 0 < w ⬝ᵥ (V *ᵥ w) := by simpa using hV.dotProduct_mulVec_pos hw
  have h := hV.posSemidef.dotProduct_mulVec_nonneg
    (w - ((s ⬝ᵥ w) / (s ⬝ᵥ (V⁻¹ *ᵥ s))) • (V⁻¹ *ᵥ s))
  rw [star_trivial, filter_square hV] at h
  have e : w ⬝ᵥ (V *ᵥ w) - 2 * ((s ⬝ᵥ w) / (s ⬝ᵥ (V⁻¹ *ᵥ s))) * (s ⬝ᵥ w) +
      ((s ⬝ᵥ w) / (s ⬝ᵥ (V⁻¹ *ᵥ s))) ^ 2 * (s ⬝ᵥ (V⁻¹ *ᵥ s)) =
      w ⬝ᵥ (V *ᵥ w) - (s ⬝ᵥ w) ^ 2 / (s ⬝ᵥ (V⁻¹ *ᵥ s)) := by
    field_simp
    ring
  rw [e, sub_nonneg, div_le_iff₀ hp] at h
  rw [filterSnr, div_le_iff₀ hq]
  linarith

/-- For `s ≠ 0`, a filter `w ≠ 0` attains the bound exactly when it is a multiple of the whitened
filter `V⁻¹ s`. -/
theorem filterSnr_eq_iff {V : Matrix n n ℝ} (hV : V.PosDef) {s w : n → ℝ} (hs : s ≠ 0)
    (hw : w ≠ 0) :
    filterSnr V s w = s ⬝ᵥ (V⁻¹ *ᵥ s) ↔ ∃ t : ℝ, w = t • (V⁻¹ *ᵥ s) := by
  have hp : 0 < s ⬝ᵥ (V⁻¹ *ᵥ s) := by simpa using hV.inv.dotProduct_mulVec_pos hs
  have hq : 0 < w ⬝ᵥ (V *ᵥ w) := by simpa using hV.dotProduct_mulVec_pos hw
  constructor
  · intro h
    rw [filterSnr, div_eq_iff hq.ne'] at h
    refine ⟨(s ⬝ᵥ w) / (s ⬝ᵥ (V⁻¹ *ᵥ s)), ?_⟩
    by_contra hne
    have h2 := hV.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial, filter_square hV] at h2
    have e : w ⬝ᵥ (V *ᵥ w) - 2 * ((s ⬝ᵥ w) / (s ⬝ᵥ (V⁻¹ *ᵥ s))) * (s ⬝ᵥ w) +
        ((s ⬝ᵥ w) / (s ⬝ᵥ (V⁻¹ *ᵥ s))) ^ 2 * (s ⬝ᵥ (V⁻¹ *ᵥ s)) =
        w ⬝ᵥ (V *ᵥ w) - (s ⬝ᵥ w) ^ 2 / (s ⬝ᵥ (V⁻¹ *ᵥ s)) := by
      field_simp
      ring
    rw [e, h, mul_div_cancel_left₀ _ hp.ne', sub_self] at h2
    exact lt_irrefl _ h2
  · rintro ⟨t, rfl⟩
    have ht : t ≠ 0 := by
      rintro rfl
      exact hw (zero_smul ℝ _)
    rw [filterSnr, mulVec_smul, mulVec_inv_mulVec hV]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (V⁻¹ *ᵥ s) s]
    field_simp

/-- **Whitened against isotropic.** The filter `w = s`, which ignores the correlations, is strictly
worse than the whitened filter unless `s` is an eigenvector of `V`. -/
theorem isotropic_filter_lt_iff {V : Matrix n n ℝ} (hV : V.PosDef) {s : n → ℝ} (hs : s ≠ 0) :
    filterSnr V s s < s ⬝ᵥ (V⁻¹ *ᵥ s) ↔ ¬ ∃ μ : ℝ, V *ᵥ s = μ • s := by
  rw [(filterSnr_le hV s s).lt_iff_ne, Ne, filterSnr_eq_iff hV hs hs, not_iff_not]
  constructor
  · rintro ⟨t, ht⟩
    have h := congrArg (V *ᵥ ·) ht
    simp only [mulVec_smul, mulVec_inv_mulVec hV] at h
    exact ⟨t, h⟩
  · rintro ⟨μ, hμ⟩
    refine ⟨μ, ?_⟩
    rw [← mulVec_smul, ← hμ, mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det V).mp hV.isUnit), one_mulVec]

/-- For a single coordinate `i`, whitening multiplies the precision by `V⁻¹ i i * V i i ≥ 1`. -/
theorem one_le_inv_diag_mul_diag {V : Matrix n n ℝ} (hV : V.PosDef) (i : n) :
    1 ≤ V⁻¹ i i * V i i := by
  have h := filterSnr_le hV (Pi.single i 1) (Pi.single i 1)
  rw [filterSnr] at h
  simp only [mulVec_single_one, single_one_dotProduct, col_apply, Pi.single_eq_same, one_pow] at h
  rwa [div_le_iff₀ hV.diag_pos] at h

end Square

/-! ### Signal and nuisance blocks -/

section Blocks

variable {s ν : Type*} [Fintype s] [Fintype ν] [DecidableEq s] [DecidableEq ν]
  {N : Matrix ν ν ℝ} {B : Matrix ν s ℝ} {S : Matrix s s ℝ}

omit [Fintype s] [Fintype ν] [DecidableEq s] [DecidableEq ν] in
theorem nuisance_posDef (h : (fromBlocks N B Bᵀ S).PosDef) : N.PosDef := by
  have := h.submatrix (e := Sum.inl) Sum.inl_injective
  rwa [show (fromBlocks N B Bᵀ S).submatrix Sum.inl Sum.inl = N from rfl] at this

omit [Fintype s] [Fintype ν] [DecidableEq s] [DecidableEq ν] in
theorem signal_posDef (h : (fromBlocks N B Bᵀ S).PosDef) : S.PosDef := by
  have := h.submatrix (e := Sum.inr) Sum.inr_injective
  rwa [show (fromBlocks N B Bᵀ S).submatrix Sum.inr Sum.inr = S from rfl] at this

/-- The Schur complement of a positive definite matrix is positive definite. -/
theorem schur_posDef (h : (fromBlocks N B Bᵀ S).PosDef) : (S - Bᵀ * N⁻¹ * B).PosDef := by
  have hN := nuisance_posDef h
  have hN0 : N.det ≠ 0 := hN.det_pos.ne'
  have : Invertible N := hN.isUnit.invertible
  have hs : (S - Bᵀ * N⁻¹ * B).PosSemidef := by
    have h2 := h.posSemidef
    rw [← conjTranspose_eq_transpose_of_trivial] at h2 ⊢
    exact (PosDef.fromBlocks₁₁ B S hN).mp h2
  rw [hs.posDef_iff_det_ne_zero, ← nuisance_whitened_ratio hN0]
  exact div_ne_zero h.det_pos.ne' hN0

/-- The inverse of the Schur complement is the signal block of the full precision matrix. -/
theorem inv_toBlocks₂₂ (h : (fromBlocks N B Bᵀ S).PosDef) :
    (fromBlocks N B Bᵀ S)⁻¹.toBlocks₂₂ = (S - Bᵀ * N⁻¹ * B)⁻¹ := by
  have : Invertible N := (nuisance_posDef h).isUnit.invertible
  have : Invertible (S - Bᵀ * ⅟N * B) := by
    rw [invOf_eq_nonsing_inv]
    exact (schur_posDef h).isUnit.invertible
  have : Invertible (fromBlocks N B Bᵀ S) := h.isUnit.invertible
  rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₁₁_eq, toBlocks_fromBlocks₂₂,
    invOf_eq_nonsing_inv, invOf_eq_nonsing_inv]

omit [DecidableEq s] in
theorem coupling_posSemidef (h : (fromBlocks N B Bᵀ S).PosDef) :
    (Bᵀ * N⁻¹ * B).PosSemidef := by
  simpa using posSemidef_congr (nuisance_posDef h).inv.posSemidef Bᵀ

omit [Fintype s] [DecidableEq s] in
theorem coupling_eq_zero_iff (h : (fromBlocks N B Bᵀ S).PosDef) :
    Bᵀ * N⁻¹ * B = 0 ↔ B = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by simp [h0]⟩
  obtain ⟨T, hTu, hTT, -⟩ := exists_whitener (nuisance_posDef h)
  have h1 : (T * B)ᴴ * (T * B) = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, ← h0, ← hTT]
    simp only [Matrix.mul_assoc]
  have h2 : T * B = 0 := conjTranspose_mul_self_eq_zero.mp h1
  have h3 := congrArg (T⁻¹ * ·) h2
  simpa [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det T).mp hTu)] using h3

/-- **Whitening gains precision** (Loewner order): `S⁻¹ ⪯ (S - Bᵀ N⁻¹ B)⁻¹`. -/
theorem whitened_precision_ge (h : (fromBlocks N B Bᵀ S).PosDef) :
    ((S - Bᵀ * N⁻¹ * B)⁻¹ - S⁻¹).PosSemidef := by
  refine inv_antitone (schur_posDef h) ?_
  simpa using coupling_posSemidef h

/-- **Determinant gain.** Eliminating the nuisance strictly lowers the signal determinant exactly
when signal and nuisance are correlated. -/
theorem whitened_det_lt_iff (h : (fromBlocks N B Bᵀ S).PosDef) :
    det (S - Bᵀ * N⁻¹ * B) < det S ↔ B ≠ 0 := by
  constructor
  · rintro hlt rfl
    simp at hlt
  · intro hB
    refine det_lt_det_of_loewner (schur_posDef h) (by simpa using coupling_posSemidef h) ?_
    rw [Ne, sub_eq_self, coupling_eq_zero_iff h]
    exact hB

/-- **Fischer's inequality** with its equality case: `det Σ < det N · det S` iff `B ≠ 0`. -/
theorem fischer_lt_iff (h : (fromBlocks N B Bᵀ S).PosDef) :
    det (fromBlocks N B Bᵀ S) < det N * det S ↔ B ≠ 0 := by
  have hN := nuisance_posDef h
  rw [schur_det hN.isUnit, mul_lt_mul_iff_right₀ hN.det_pos, whitened_det_lt_iff h]

/-- The gain `det S / det (S - Bᵀ N⁻¹ B)` equals `det N · det S / det Σ`. -/
theorem gain_eq (h : (fromBlocks N B Bᵀ S).PosDef) :
    det S / det (S - Bᵀ * N⁻¹ * B) = det N * det S / det (fromBlocks N B Bᵀ S) := by
  have hN := nuisance_posDef h
  rw [schur_det hN.isUnit, mul_div_mul_left _ _ hN.det_pos.ne']

theorem one_lt_gain_iff (h : (fromBlocks N B Bᵀ S).PosDef) :
    1 < det S / det (S - Bᵀ * N⁻¹ * B) ↔ B ≠ 0 := by
  rw [one_lt_div (schur_posDef h).det_pos, whitened_det_lt_iff h]

end Blocks

end TusiKashiSchurStiefel
