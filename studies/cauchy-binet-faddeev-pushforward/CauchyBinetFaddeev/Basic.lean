import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Weighted Cauchy–Binet expansion of `det (1 + λ S)`

A point cloud is a matrix `u : Matrix ι κ R` whose rows `u i : κ → R` are the points; the brief's
case is `ι = Fin N`, `κ = Fin d`. For weights `w : ι → R`,

* `scatter w u = ∑ i, w i • u i (u i)ᵀ` is the `κ × κ` weighted second-moment matrix,
* `gram u = u uᵀ` is the `ι × ι` matrix of inner products `u i ⬝ᵥ u j`,
* `detCoeff S k = [λ ^ k] det (1 + λ S)`.

The main results hold over every commutative ring.
-/

namespace CauchyBinetFaddeev

open Matrix Polynomial Finset

section Defs

variable {ι κ R : Type*} [CommRing R]

/-- The Gram matrix `(u i ⬝ᵥ u j)` of the rows of `u`. -/
def gram [Fintype κ] (u : Matrix ι κ R) : Matrix ι ι R := of fun i j => u i ⬝ᵥ u j

/-- The weighted second-moment matrix `∑ i, w i • u i (u i)ᵀ`. -/
def scatter [Fintype ι] (w : ι → R) (u : Matrix ι κ R) : Matrix κ κ R :=
  ∑ i, w i • vecMulVec (u i) (u i)

/-- The coefficient of `λ ^ k` in `det (1 + λ S)`. -/
noncomputable def detCoeff [Fintype κ] [DecidableEq κ] (S : Matrix κ κ R) (k : ℕ) : R :=
  (det (1 + (X : R[X]) • S.map C)).coeff k

theorem gram_eq [Fintype κ] (u : Matrix ι κ R) : gram u = u * uᵀ := rfl

theorem scatter_eq [Fintype ι] [DecidableEq ι] (w : ι → R) (u : Matrix ι κ R) :
    scatter w u = uᵀ * (diagonal w * u) := by
  ext a b
  rw [scatter, Matrix.sum_apply, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [diagonal_mul, Matrix.smul_apply, vecMulVec_apply, transpose_apply, smul_eq_mul]
  ring

end Defs

section DetCoeff

variable {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Weinstein–Aronszajn for coefficients: `A B` and `B A` have the same `detCoeff`. -/
theorem detCoeff_mul_comm (A : Matrix ι κ R) (B : Matrix κ ι R) (k : ℕ) :
    detCoeff (A * B) k = detCoeff (B * A) k := by
  have h : det (1 + (X : R[X]) • (A * B).map C) = det (1 + (X : R[X]) • (B * A).map C) := by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul]
  rw [detCoeff, detCoeff, h]

theorem natDegree_det_le (S : Matrix κ κ R) :
    (det (1 + (X : R[X]) • S.map C)).natDegree ≤ Fintype.card κ := by
  simpa [add_comm] using natDegree_det_X_add_C_le S 1

theorem detCoeff_eq_zero (S : Matrix κ κ R) {k : ℕ} (hk : Fintype.card κ < k) :
    detCoeff S k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_det_le S).trans_lt hk)

/-- `det (1 + λ S) = ∑_{k ≤ d} e_k(S) λ ^ k`, the definition of the `e_k` as a finite expansion. -/
theorem det_one_add_X_smul_eq_sum (S : Matrix κ κ R) :
    det (1 + (X : R[X]) • S.map C) =
      ∑ k ∈ range (Fintype.card κ + 1), C (detCoeff S k) * X ^ k :=
  as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (natDegree_det_le S))

theorem mapMatrix_eval_one_add (S : Matrix κ κ R) (t : R) :
    (evalRingHom t).mapMatrix (1 + (X : R[X]) • S.map C) = 1 + t • S := by
  ext i j
  by_cases h : i = j <;> simpa [h] using mul_comm _ _

theorem eval_det_one_add (S : Matrix κ κ R) (t : R) :
    (det (1 + (X : R[X]) • S.map C)).eval t = det (1 + t • S) := by
  rw [← coe_evalRingHom, RingHom.map_det, mapMatrix_eval_one_add]

@[simp] theorem detCoeff_zero (S : Matrix κ κ R) : detCoeff S 0 = 1 := by
  rw [detCoeff, coeff_zero_eq_eval_zero, eval_det_one_add]
  simp

theorem detCoeff_card (S : Matrix κ κ R) : detCoeff S (Fintype.card κ) = det S := by
  have h := coeff_det_X_add_C_card S 1
  rwa [Matrix.map_one C C_0 C_1, add_comm] at h

end DetCoeff

end CauchyBinetFaddeev
