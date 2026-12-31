import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# Matrices with orthonormal rows

`Q Qᵀ = 1` makes `Qᵀ` an isometric right inverse of `Q`, and `Qᵀ Q` the orthogonal projection onto
the range of `Qᵀ`. Vector norms and inner products are those of `EuclideanSpace`; the squared
Frobenius norm of a matrix is `frobSq`, which is the square of Mathlib's Frobenius norm
(`frobSq_eq_norm_sq`).
-/

namespace StiefelSaturation

open Matrix WithLp

section Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The squared Frobenius norm `∑ i j, M i j ^ 2`. -/
def frobSq (M : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

theorem frobSq_eq_trace (M : Matrix m n ℝ) : frobSq M = trace (Mᵀ * M) := by
  simp only [frobSq, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

theorem frobSq_nonneg (M : Matrix m n ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- `frobSq` is the square of the Frobenius norm of Mathlib. -/
theorem frobSq_eq_norm_sq (M : Matrix m n ℝ) : frobSq M = ‖M‖ ^ 2 := by
  have h : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt h]
  simp [frobSq]

end Frobenius

variable {d D : ℕ}

theorem norm_toLp_sq {n : Type*} [Fintype n] (x : n → ℝ) : ‖toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

theorem inner_toLp {n : Type*} [Fintype n] (x y : n → ℝ) :
    inner ℝ (toLp 2 x) (toLp 2 y) = x ⬝ᵥ y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem dotProduct_transpose_mulVec {Q : Matrix (Fin d) (Fin D) ℝ} (hQ : Q * Qᵀ = 1)
    (s t : Fin d → ℝ) : (Qᵀ *ᵥ s) ⬝ᵥ (Qᵀ *ᵥ t) = s ⬝ᵥ t := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hQ, one_mulVec]

/-- **Isometric right inverse.** If `Q Qᵀ = 1` then `Q (Qᵀ s) = s`, and `Qᵀ` preserves Euclidean
norms and inner products. -/
theorem stiefel_transpose_isometry {Q : Matrix (Fin d) (Fin D) ℝ} (hQ : Q * Qᵀ = 1) :
    (∀ s, Q *ᵥ (Qᵀ *ᵥ s) = s) ∧
    (∀ s, ‖toLp 2 (Qᵀ *ᵥ s)‖ ^ 2 = ‖toLp 2 s‖ ^ 2) ∧
    (∀ s t, inner ℝ (toLp 2 (Qᵀ *ᵥ s)) (toLp 2 (Qᵀ *ᵥ t)) = inner ℝ (toLp 2 s) (toLp 2 t)) := by
  refine ⟨fun s => by rw [mulVec_mulVec, hQ, one_mulVec], fun s => ?_, fun s t => ?_⟩
  · rw [norm_toLp_sq, norm_toLp_sq, dotProduct_transpose_mulVec hQ]
  · rw [inner_toLp, inner_toLp, dotProduct_transpose_mulVec hQ]

/-- **Orthogonal projection.** If `Q Qᵀ = 1`, then `P = Qᵀ Q` is symmetric and idempotent, has
trace `d`, has the same range as `Qᵀ`, fixes that range pointwise, leaves a residual `x - P x`
orthogonal to it, and splits the squared norm. -/
theorem stiefel_projector {Q : Matrix (Fin d) (Fin D) ℝ} (hQ : Q * Qᵀ = 1) :
    (Qᵀ * Q)ᵀ = Qᵀ * Q ∧
    (Qᵀ * Q) * (Qᵀ * Q) = Qᵀ * Q ∧
    trace (Qᵀ * Q) = d ∧
    LinearMap.range (Qᵀ * Q).mulVecLin = LinearMap.range Qᵀ.mulVecLin ∧
    (∀ y ∈ LinearMap.range Qᵀ.mulVecLin, (Qᵀ * Q) *ᵥ y = y) ∧
    (∀ x, ∀ y ∈ LinearMap.range Qᵀ.mulVecLin, (x - (Qᵀ * Q) *ᵥ x) ⬝ᵥ y = 0) ∧
    (∀ x, ‖toLp 2 (x - (Qᵀ * Q) *ᵥ x)‖ ^ 2 + ‖toLp 2 ((Qᵀ * Q) *ᵥ x)‖ ^ 2 =
      ‖toLp 2 x‖ ^ 2) := by
  have hPQ : (Qᵀ * Q) * Qᵀ = Qᵀ := by rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
  have hfix : ∀ s, (Qᵀ * Q) *ᵥ (Qᵀ *ᵥ s) = Qᵀ *ᵥ s := fun s => by rw [mulVec_mulVec, hPQ]
  have hres : ∀ x s, (x - (Qᵀ * Q) *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ s) = 0 := fun x s => by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hQ,
      Matrix.one_mul, sub_self, zero_dotProduct]
  refine ⟨by rw [transpose_mul, transpose_transpose], by rw [← Matrix.mul_assoc, hPQ], ?_, ?_, ?_,
    ?_, fun x => ?_⟩
  · rw [trace_mul_comm, hQ, trace_one, Fintype.card_fin]
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨Q *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec]⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨Qᵀ *ᵥ s, by simp only [mulVecLin_apply, hfix]⟩
  · rintro _ ⟨s, rfl⟩
    exact hfix s
  · rintro x _ ⟨s, rfl⟩
    exact hres x s
  · have h := hres x (Q *ᵥ x)
    rw [mulVec_mulVec] at h
    rw [norm_toLp_sq, norm_toLp_sq, norm_toLp_sq]
    generalize (Qᵀ * Q) *ᵥ x = p at h
    have hx : x ⬝ᵥ x = ((x - p) + p) ⬝ᵥ ((x - p) + p) := by rw [sub_add_cancel]
    rw [hx, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm p (x - p), h]
    ring

/-- The hypothesis `Q Qᵀ = 1` already forces `d ≤ D`. -/
theorem stiefel_dim_le {Q : Matrix (Fin d) (Fin D) ℝ} (hQ : Q * Qᵀ = 1) : d ≤ D := by
  have h := rank_mul_le_left Q Qᵀ
  rw [hQ, rank_one, Fintype.card_fin] at h
  exact h.trans ((rank_le_width Q).trans le_rfl)

end StiefelSaturation
