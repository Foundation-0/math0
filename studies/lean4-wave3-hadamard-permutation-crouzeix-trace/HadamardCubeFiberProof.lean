-- uncompiled_source
-- Adapted from openai/math (Apache-2.0, see LICENSE).
-- ComparatorChallenges/HadamardCubeFiber.lean:1-37, target at 28-33.
import Mathlib

namespace OAI

/-! Cancellation of row ratios on a prescribed cubic fibre. -/

open scoped BigOperators Matrix

namespace HadamardSix

abbrev Index := Fin 6
abbrev Matrix6 := Matrix Index Index ℂ

def Unimodular (H : Matrix6) : Prop := ∀ i j, ‖H i j‖ = 1

def IsComplexHadamard (H : Matrix6) : Prop :=
  Unimodular H ∧ H.conjTranspose * H = (6 : ℂ) • (1 : Matrix6)

def entrywiseSquare (H : Matrix6) : Matrix6 := fun i j => H i j ^ 2

noncomputable def cubeFiber (v : Index → ℂ) (z : ℂ) : Finset Index := by
  classical
  exact Finset.univ.filter (fun i => v i ^ 3 = z)

noncomputable def rowRatio (H : Matrix6) (i j : Index) : Index → ℂ :=
  fun k => H i k * star (H j k)

-- OAI/LinearAlgebra/Hadamard/Basic.lean:51-53,69-77,85-89.
lemma unit_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

lemma IsComplexHadamard.mul_conjTranspose {H : Matrix6} (hH : IsComplexHadamard H) :
    H * H.conjTranspose = (6 : ℂ) • (1 : Matrix6) := by
  have hleft : ((6 : ℂ)⁻¹ • H.conjTranspose) * H = 1 := by
    rw [Matrix.smul_mul, hH.2, smul_smul]
    norm_num
  have hright := mul_eq_one_comm.mp hleft
  rw [Matrix.mul_smul] at hright
  have h := congrArg (fun K : Matrix6 => (6 : ℂ) • K) hright
  simpa only [smul_smul, mul_inv_cancel₀ (by norm_num : (6 : ℂ) ≠ 0), one_smul] using h

lemma IsComplexHadamard.row_orthogonality {H : Matrix6} (hH : IsComplexHadamard H)
    (i j : Index) :
    ∑ k, H i k * star (H j k) = if i = j then 6 else 0 := by
  have h := congr_fun (congr_fun hH.mul_conjTranspose i) j
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply] using h

-- OAI/LinearAlgebra/Hadamard/CubeFibers.lean:99-109.
lemma rowRatio_norm {H : Matrix6} (hu : Unimodular H) (i j k : Index) :
    ‖rowRatio H i j k‖ = 1 := by simp [rowRatio, hu i k, hu j k]

lemma rowRatio_first_sum {H : Matrix6} (hH : IsComplexHadamard H)
    {i j : Index} (hij : i ≠ j) : ∑ k, rowRatio H i j k = 0 := by
  simpa only [rowRatio, ite_eq_right hij] using hH.row_orthogonality i j

lemma rowRatio_second_sum {H : Matrix6} (hs : IsComplexHadamard (entrywiseSquare H))
    {i j : Index} (hij : i ≠ j) : ∑ k, rowRatio H i j k ^ 2 = 0 := by
  simpa only [rowRatio, entrywiseSquare, mul_pow, star_pow, ite_eq_right hij]
    using hs.row_orthogonality i j

/-- Subtract the conjugate first moment scaled by b from the second moment.
Neither value has to occur. -/
private lemma filter_two_moments (v : Index → ℂ) (hv : ∀ k, ‖v k‖ = 1)
    (h1 : ∑ k, v k = 0) (h2 : ∑ k, v k ^ 2 = 0)
    (a b : ℂ) (hne : a ≠ b) (hab : ∀ k, v k ^ 3 = a ∨ v k ^ 3 = b) :
    ∑ k ∈ cubeFiber v a, v k = 0 := by
  classical
  have hconj : ∑ k, star (v k) = 0 := by
    simpa only [star_sum, star_zero] using congrArg star h1
  have hprod : (a - b) * star (∑ k ∈ cubeFiber v a, v k) = 0 := by
    calc
      _ = (∑ k, v k ^ 2) - b * ∑ k, star (v k) := by
        rw [star_sum, cubeFiber, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        have hk : v k ^ 3 * star (v k) = v k ^ 2 := by
          rw [pow_succ, mul_assoc, unit_mul_star (hv k), mul_one]
        rw [← hk, ← sub_mul]
        by_cases ha : v k ^ 3 = a
        · rw [if_pos ha, ha]
        · rw [if_neg ha, (hab k).resolve_left ha, sub_self, zero_mul, mul_zero]
      _ = 0 := by rw [h2, hconj, mul_zero, sub_zero]
  have hz := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  simpa only [star_star, star_zero] using congrArg star hz

lemma rowRatio_cubeFiber_sum_zero {H : Matrix6} (hH : IsComplexHadamard H)
    (hs : IsComplexHadamard (entrywiseSquare H)) {i j : Index} (hij : i ≠ j)
    (a b : ℂ) (hne : a ≠ b)
    (hab : ∀ k, rowRatio H i j k ^ 3 = a ∨ rowRatio H i j k ^ 3 = b) :
    ∑ k ∈ cubeFiber (rowRatio H i j) a, H i k * star (H j k) = 0 := by
  exact filter_two_moments (rowRatio H i j) (rowRatio_norm hH.1 i j)
    (rowRatio_first_sum hH hij) (rowRatio_second_sum hs hij) a b hne hab

end HadamardSix

end OAI
