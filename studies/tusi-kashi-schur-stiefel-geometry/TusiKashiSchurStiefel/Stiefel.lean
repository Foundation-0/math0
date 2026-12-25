import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TusiKashiSchurStiefel.Schur

/-!
# Partial isometries, the rank obstruction, and determinant transfer

`Q` is a real matrix with `m` rows (ambient dimension) and `n` columns (intrinsic dimension).
`Q Qᵀ = 1` is impossible when `n < m`. `Qᵀ Q = 1` is equivalent to `Q` preserving norms; then
`Q Qᵀ` is an orthogonal projector of trace `n`, and `det (1 + t Q A Qᵀ) = det (1 + t A)`.
-/

namespace TusiKashiSchurStiefel

open Matrix WithLp

/-! ### Rank obstruction -/

/-- **Rank obstruction.** If `dIn < dHub`, no `dHub × dIn` matrix satisfies `Q Qᵀ = 1`. -/
theorem no_right_isometry_of_lt {dIn dHub : ℕ} (h : dIn < dHub) :
    ¬ ∃ Q : Matrix (Fin dHub) (Fin dIn) ℝ, Q * Qᵀ = 1 := by
  rintro ⟨Q, hQ⟩
  have h1 : (Q * Qᵀ).rank ≤ dIn := (rank_mul_le_left Q Qᵀ).trans (rank_le_width Q)
  rw [hQ, rank_one, Fintype.card_fin] at h1
  omega

/-- The obstruction is the only one: `Q Qᵀ = 1` is solvable exactly when `dHub ≤ dIn`. -/
theorem right_isometry_exists_iff {dIn dHub : ℕ} :
    (∃ Q : Matrix (Fin dHub) (Fin dIn) ℝ, Q * Qᵀ = 1) ↔ dHub ≤ dIn := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hlt
    exact no_right_isometry_of_lt (not_le.mp hlt) h
  · refine ⟨(1 : Matrix (Fin dIn) (Fin dIn) ℝ).submatrix (Fin.castLE h) id, ?_⟩
    rw [transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul]
    exact submatrix_one _ (Fin.castLE_injective h)

section Isometry

variable {m n : Type*} [Fintype m] [Fintype n]

theorem inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    inner ℝ (toLp 2 x) (toLp 2 y) = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

theorem dotProduct_mulVec_mulVec (Q : Matrix m n ℝ) (x y : n → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ ((Qᵀ * Q) *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

variable [DecidableEq n]

/-- **Characterization of left partial isometries.** `Qᵀ Q = 1`, preservation of inner products and
preservation of Euclidean norms are equivalent. -/
theorem left_isometry_tfae (Q : Matrix m n ℝ) :
    List.TFAE [Qᵀ * Q = 1,
      ∀ x y : n → ℝ, inner ℝ (toLp 2 (Q *ᵥ x)) (toLp 2 (Q *ᵥ y)) = inner ℝ (toLp 2 x) (toLp 2 y),
      ∀ x : n → ℝ, ‖toLp 2 (Q *ᵥ x)‖ = ‖toLp 2 x‖] := by
  tfae_have 1 → 2 := by
    intro h x y
    rw [inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct, dotProduct_mulVec_mulVec, h, one_mulVec]
  tfae_have 2 → 3 := by
    intro h x
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h]
  tfae_have 3 → 1 := by
    intro h
    have hsq (x : n → ℝ) : x ⬝ᵥ ((Qᵀ * Q) *ᵥ x) = x ⬝ᵥ x := by
      rw [← dotProduct_mulVec_mulVec, ← inner_toLp_eq_dotProduct, ← inner_toLp_eq_dotProduct,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h]
    have hsymm : (Qᵀ * Q)ᵀ = Qᵀ * Q := by rw [transpose_mul, transpose_transpose]
    -- polarization on the coordinate vectors
    have hentry (i j : n) : Pi.single i 1 ⬝ᵥ ((Qᵀ * Q) *ᵥ Pi.single j 1) = (Qᵀ * Q) i j := by
      simp
    ext i j
    have h1 := hsq (Pi.single i 1 + Pi.single j 1)
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hsq, hentry] at h1
    have h2 : (Qᵀ * Q) j i = (Qᵀ * Q) i j := congrFun (congrFun hsymm i) j
    have h3 : (Pi.single j 1 : n → ℝ) ⬝ᵥ Pi.single i 1 = (1 : Matrix n n ℝ) i j := by
      simp [Matrix.one_apply, Pi.single_apply]
    have h4 : (Pi.single i 1 : n → ℝ) ⬝ᵥ Pi.single j 1 = (1 : Matrix n n ℝ) i j := by
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    linarith
  tfae_finish

variable {Q : Matrix m n ℝ}

theorem left_isometry_inner (hQ : Qᵀ * Q = 1) (x y : n → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec_mulVec, hQ, one_mulVec]

theorem left_isometry_norm (hQ : Qᵀ * Q = 1) (x : n → ℝ) : ‖toLp 2 (Q *ᵥ x)‖ = ‖toLp 2 x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_toLp_eq_dotProduct,
    inner_toLp_eq_dotProduct, left_isometry_inner hQ]

theorem left_isometry_injective (hQ : Qᵀ * Q = 1) : Function.Injective (Q *ᵥ ·) := by
  intro x y h
  have := congrArg (Qᵀ *ᵥ ·) h
  simpa only [mulVec_mulVec, hQ, one_mulVec] using this

/-- `Qᵀ Q = 1` forces the intrinsic dimension to be at most the ambient one. -/
theorem left_isometry_card_le (hQ : Qᵀ * Q = 1) : Fintype.card n ≤ Fintype.card m := by
  have h1 : (Qᵀ * Q).rank ≤ Fintype.card m := (rank_mul_le_right Qᵀ Q).trans (rank_le_card_height Q)
  rwa [hQ, rank_one] at h1

/-! ### The ambient projector `Q Qᵀ` -/

/-- **Orthogonal projector**: `P = Q Qᵀ` is idempotent, symmetric and of trace `n`. -/
theorem ambient_projector (hQ : Qᵀ * Q = 1) :
    (Q * Qᵀ) * (Q * Qᵀ) = Q * Qᵀ ∧ (Q * Qᵀ)ᵀ = Q * Qᵀ ∧
      (Q * Qᵀ).trace = Fintype.card n := by
  refine ⟨?_, by rw [transpose_mul, transpose_transpose], by rw [trace_mul_comm, hQ, trace_one]⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]

/-- `Qᵀ` and `Q Qᵀ` have the same kernel. -/
theorem transpose_mulVec_eq_zero_iff (hQ : Qᵀ * Q = 1) (v : m → ℝ) :
    Qᵀ *ᵥ v = 0 ↔ (Q * Qᵀ) *ᵥ v = 0 := by
  rw [← mulVec_mulVec]
  constructor
  · intro h
    rw [h, mulVec_zero]
  · intro h
    exact left_isometry_injective hQ (by simpa using h)

variable [DecidableEq m]

/-- **Complement–kernel decomposition.** `v = P v + (1 - P) v` with orthogonal summands, the first in
the range of `Q`, the second in the kernel of `Qᵀ`; squared lengths add. -/
theorem ambient_decomposition (hQ : Qᵀ * Q = 1) (v : m → ℝ) :
    v = (Q * Qᵀ) *ᵥ v + (1 - Q * Qᵀ) *ᵥ v ∧
      ((Q * Qᵀ) *ᵥ v) ⬝ᵥ ((1 - Q * Qᵀ) *ᵥ v) = 0 ∧
      (Q * Qᵀ) *ᵥ v = Q *ᵥ (Qᵀ *ᵥ v) ∧ Qᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ v) = 0 ∧
      v ⬝ᵥ v = ((Q * Qᵀ) *ᵥ v) ⬝ᵥ ((Q * Qᵀ) *ᵥ v) +
        ((1 - Q * Qᵀ) *ᵥ v) ⬝ᵥ ((1 - Q * Qᵀ) *ᵥ v) := by
  have hsum : v = (Q * Qᵀ) *ᵥ v + (1 - Q * Qᵀ) *ᵥ v := by
    rw [← add_mulVec, add_sub_cancel, one_mulVec]
  have hker : Qᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ v) = 0 := by
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQ, Matrix.one_mul,
      sub_self, zero_mulVec]
  have hran : (Q * Qᵀ) *ᵥ v = Q *ᵥ (Qᵀ *ᵥ v) := (mulVec_mulVec _ _ _).symm
  have horth : ((Q * Qᵀ) *ᵥ v) ⬝ᵥ ((1 - Q * Qᵀ) *ᵥ v) = 0 := by
    rw [hran, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hker, zero_dotProduct]
  refine ⟨hsum, horth, hran, hker, ?_⟩
  conv_lhs => rw [hsum]
  rw [dotProduct_add, add_dotProduct, add_dotProduct, horth,
    dotProduct_comm ((1 - Q * Qᵀ) *ᵥ v) ((Q * Qᵀ) *ᵥ v), horth]
  ring

/-- The projector is the identity only when the two dimensions agree. -/
theorem ambient_projector_eq_one_iff (hQ : Qᵀ * Q = 1) :
    Q * Qᵀ = 1 ↔ Fintype.card n = Fintype.card m := by
  constructor
  · intro h
    have h1 := (ambient_projector hQ).2.2
    rw [h, trace_one] at h1
    exact_mod_cast h1.symm
  · intro h
    exact (mul_eq_one_comm_of_card_eq n m ℝ h).mp hQ

/-! ### Determinant transfer -/

/-- **Determinant transfer.** Lifting `A` to `Q A Qᵀ` does not change `det (1 + t ·)`. -/
theorem det_transfer (hQ : Qᵀ * Q = 1) (A : Matrix n n ℝ) (t : ℝ) :
    det (1 + t • (Q * A * Qᵀ)) = det (1 + t • A) := by
  have h : t • (Q * A * Qᵀ) = Q * (t • (A * Qᵀ)) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  rw [h, weinstein_aronszajn, Matrix.smul_mul, Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- The lifted operator is the identity on the kernel of `Qᵀ` and acts as `1 + t A` on the range of
`Q`. -/
theorem lift_action (hQ : Qᵀ * Q = 1) (A : Matrix n n ℝ) (t : ℝ) :
    (∀ v : m → ℝ, Qᵀ *ᵥ v = 0 → (1 + t • (Q * A * Qᵀ)) *ᵥ v = v) ∧
      ∀ x : n → ℝ, (1 + t • (Q * A * Qᵀ)) *ᵥ (Q *ᵥ x) = Q *ᵥ ((1 + t • A) *ᵥ x) := by
  constructor
  · intro v hv
    rw [add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, hv, mulVec_zero, smul_zero, add_zero]
  · intro x
    rw [add_mulVec, add_mulVec, one_mulVec, one_mulVec, smul_mulVec, smul_mulVec, mulVec_add,
      mulVec_smul, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]

omit [DecidableEq m] in
/-- The complement on which the lift acts as the identity has dimension `card m - card n`. -/
theorem finrank_ker_transpose (hQ : Qᵀ * Q = 1) :
    Module.finrank ℝ (LinearMap.ker Qᵀ.mulVecLin) = Fintype.card m - Fintype.card n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker Qᵀ.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range Qᵀ.mulVecLin) = Fintype.card n := by
    have : LinearMap.range Qᵀ.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr fun x =>
      ⟨Q *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec, hQ, one_mulVec]⟩
    rw [this, finrank_top, Module.finrank_fintype_fun_eq_card]
  rw [h2, Module.finrank_fintype_fun_eq_card] at h1
  omega

open Polynomial in
/-- **Characteristic polynomials.** The lift contributes exactly `card m - card n` extra zero
eigenvalues. -/
theorem charpoly_transfer (hQ : Qᵀ * Q = 1) (A : Matrix n n ℝ) :
    (Q * A * Qᵀ).charpoly = X ^ (Fintype.card m - Fintype.card n) * A.charpoly := by
  rw [Matrix.mul_assoc, charpoly_mul_comm_of_le _ _ (left_isometry_card_le hQ), Matrix.mul_assoc,
    hQ, Matrix.mul_one]

end Isometry

end TusiKashiSchurStiefel
