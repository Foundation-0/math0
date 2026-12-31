import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# Block determinants over a commutative ring

The Weinstein–Aronszajn (Sylvester) identity `det (1 + P Q) = det (1 + Q P)` and the Schur complement
rule `det [A, B; C, D] = det A · det (D - C A⁻¹ B)`. Both are proved here from two block-triangular
factorizations; Mathlib also has them, as `Matrix.det_one_add_mul_comm` and `Matrix.det_fromBlocks₁₁`.
-/

namespace TusiKashiSchurStiefel

open Matrix

section CommRing

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- **Weinstein–Aronszajn identity** for all finite sizes over any commutative ring. The matrix
`[1, -P; Q, 1]` factors as lower times upper and as upper times lower block-triangular. -/
theorem weinstein_aronszajn (P : Matrix m n R) (Q : Matrix n m R) :
    det (1 + P * Q) = det (1 + Q * P) := by
  have h1 : fromBlocks 1 (-P) Q 1 = fromBlocks 1 0 Q 1 * fromBlocks 1 (-P) 0 (1 + Q * P) := by
    simp [fromBlocks_multiply]
  have h2 : fromBlocks 1 (-P) Q 1 = fromBlocks (1 + P * Q) (-P) 0 1 * fromBlocks 1 0 Q 1 := by
    simp [fromBlocks_multiply]
  have := congrArg det (h2.symm.trans h1)
  simpa [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁] using this

/-- **Schur complement rule**, pivoting on the upper left block. -/
theorem schur_det {A : Matrix m m R} (hA : IsUnit A) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) : det (fromBlocks A B C D) = det A * det (D - C * A⁻¹ * B) := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have h : fromBlocks A B C D = fromBlocks A 0 C 1 * fromBlocks 1 (A⁻¹ * B) 0 (D - C * A⁻¹ * B) := by
    simp [fromBlocks_multiply, mul_nonsing_inv_cancel_left _ _ hdet, Matrix.mul_assoc]
  rw [h, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one, mul_one, one_mul]

/-- The determinant does not depend on the order in which the two blocks are listed. -/
theorem det_fromBlocks_swap (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) : det (fromBlocks D C B A) = det (fromBlocks A B C D) := by
  rw [← det_submatrix_equiv_self (Equiv.sumComm m n) (fromBlocks D C B A)]
  congr 1
  ext (i | i) (j | j) <;> rfl

/-- **Schur complement rule**, pivoting on the lower right block. -/
theorem schur_det' {D : Matrix n n R} (hD : IsUnit D) (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) : det (fromBlocks A B C D) = det D * det (A - B * D⁻¹ * C) := by
  rw [← det_fromBlocks_swap, schur_det hD]

end CommRing

section Field

variable {s ν K : Type*} [Fintype s] [Fintype ν] [DecidableEq s] [DecidableEq ν] [Field K]

/-- **Nuisance-whitened ratio.** With an invertible nuisance block `N`, the ratio of the full
determinant to the nuisance determinant is the determinant of the signal block after the nuisance
has been eliminated. -/
theorem nuisance_whitened_ratio {N : Matrix ν ν K} (hN : N.det ≠ 0) (NS : Matrix ν s K)
    (SN : Matrix s ν K) (S : Matrix s s K) :
    det (fromBlocks N NS SN S) / det N = det (S - SN * N⁻¹ * NS) := by
  rw [schur_det ((isUnit_iff_isUnit_det N).mpr hN.isUnit), mul_div_cancel_left₀ _ hN]

/-- The same ratio with the signal block listed first. -/
theorem nuisance_whitened_ratio' {N : Matrix ν ν K} (hN : N.det ≠ 0) (NS : Matrix ν s K)
    (SN : Matrix s ν K) (S : Matrix s s K) :
    det (fromBlocks S SN NS N) / det N = det (S - SN * N⁻¹ * NS) := by
  rw [det_fromBlocks_swap, nuisance_whitened_ratio hN]

end Field

end TusiKashiSchurStiefel
