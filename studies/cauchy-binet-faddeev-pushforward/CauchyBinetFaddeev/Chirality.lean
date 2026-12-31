import CauchyBinetFaddeev.CauchyBinet
import CauchyBinetFaddeev.Faddeev
import Mathlib.Data.ZMod.Basic

/-!
# Orientation: what `det (M X)` sees and Gram data does not

The orthogonal group acts on point clouds `X : Matrix ι κ R` (rows are points) by `X ↦ X Qᵀ`.

* If `M` transforms on **one** side, `M (X Qᵀ) = M X * Qᵀ` or `Q * M X`, then `det (M X)` is a
  pseudoscalar: it is multiplied by `det Q = ±1`.
* If `M` transforms on **both** sides, `M (X Qᵀ) = Q * M X * Qᵀ`, then `det (M X)` is invariant under
  reflections too. This is what happens for `M = c • Uᵀ F` when both `U` and `F` are equivariant.
* Every function of `X Xᵀ`, and every `e_k`, characteristic polynomial and quadratic resolvent of
  the scatter matrix, is invariant under all of `O(d)`.
-/

namespace CauchyBinetFaddeev

open Matrix Polynomial Finset

variable {ι κ R : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]

section Determinant

theorem det_mul_self_of_orthogonal {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1) : det Q * det Q = 1 := by
  simpa using congrArg det hQ

theorem det_orthogonal [IsDomain R] {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1) :
    det Q = -1 ∨ det Q = 1 :=
  (mul_self_eq_one_iff.1 (det_mul_self_of_orthogonal hQ)).symm

/-- Without the domain hypothesis `det Q = ±1` fails: `(3)` is orthogonal over `ℤ/8`. -/
theorem det_orthogonal_needs_domain :
    ∃ Q : Matrix (Fin 1) (Fin 1) (ZMod 8), Qᵀ * Q = 1 ∧ det Q ≠ -1 ∧ det Q ≠ 1 :=
  ⟨!![3], by decide, by decide, by decide⟩

/-- **Determinant chirality law.** -/
theorem det_chirality_transform [IsDomain R] {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1)
    {M M' : Matrix κ κ R} (hM : M' = M * Qᵀ ∨ M' = Q * M) :
    (det Q = -1 ∨ det Q = 1) ∧ det M' = det Q * det M := by
  refine ⟨det_orthogonal hQ, ?_⟩
  rcases hM with rfl | rfl
  · rw [det_mul, det_transpose, mul_comm]
  · rw [det_mul]

end Determinant

section Covariance

/-- `M (X Qᵀ) = M X * Qᵀ` for all orthogonal `Q`. -/
def RightCovariant (M : Matrix ι κ R → Matrix κ κ R) : Prop :=
  ∀ Q : Matrix κ κ R, Qᵀ * Q = 1 → ∀ X, M (X * Qᵀ) = M X * Qᵀ

/-- `M (X Qᵀ) = Q * M X` for all orthogonal `Q`. -/
def LeftCovariant (M : Matrix ι κ R → Matrix κ κ R) : Prop :=
  ∀ Q : Matrix κ κ R, Qᵀ * Q = 1 → ∀ X, M (X * Qᵀ) = Q * M X

/-- An array-valued map that rotates with the points. -/
def Equivariant (F : Matrix ι κ R → Matrix ι κ R) : Prop :=
  ∀ Q : Matrix κ κ R, Qᵀ * Q = 1 → ∀ X, F (X * Qᵀ) = F X * Qᵀ

/-- An array-valued map that does not change when the points are rotated or reflected. -/
def Invariant (F : Matrix ι κ R → Matrix ι κ R) : Prop :=
  ∀ Q : Matrix κ κ R, Qᵀ * Q = 1 → ∀ X, F (X * Qᵀ) = F X

/-- The moment matrix `c • U(X)ᵀ F(X)`; `c = 1 / N` in the brief. -/
def moment [Fintype ι] (c : R) (U F : Matrix ι κ R → Matrix ι κ R) (X : Matrix ι κ R) :
    Matrix κ κ R := c • ((U X)ᵀ * F X)

theorem moment_rightCovariant [Fintype ι] (c : R) {U F : Matrix ι κ R → Matrix ι κ R}
    (hU : Invariant U) (hF : Equivariant F) : RightCovariant (moment c U F) := fun Q hQ X => by
  rw [moment, moment, hU Q hQ, hF Q hQ, Matrix.smul_mul, Matrix.mul_assoc]

theorem moment_leftCovariant [Fintype ι] (c : R) {U F : Matrix ι κ R → Matrix ι κ R}
    (hU : Equivariant U) (hF : Invariant F) : LeftCovariant (moment c U F) := fun Q hQ X => by
  rw [moment, moment, hU Q hQ, hF Q hQ, transpose_mul, transpose_transpose, Matrix.mul_smul,
    Matrix.mul_assoc]

/-- **When both factors are equivariant, the determinant is blind to orientation**: `M` is
conjugated, and `det (M X)` is invariant under every `Q`, reflections included. -/
theorem moment_two_sided_blind [Fintype ι] (c : R) {U F : Matrix ι κ R → Matrix ι κ R}
    (hU : Equivariant U) (hF : Equivariant F) {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1)
    (X : Matrix ι κ R) :
    moment c U F (X * Qᵀ) = Q * moment c U F X * Qᵀ ∧
      det (moment c U F (X * Qᵀ)) = det (moment c U F X) := by
  have h : moment c U F (X * Qᵀ) = Q * moment c U F X * Qᵀ := by
    rw [moment, moment, hU Q hQ, hF Q hQ, transpose_mul, transpose_transpose, Matrix.mul_smul,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨h, ?_⟩
  rw [h, det_mul, det_mul, det_transpose, mul_right_comm, det_mul_self_of_orthogonal hQ, one_mul]

variable {M : Matrix ι κ R → Matrix κ κ R}

theorem det_covariant (hM : RightCovariant M ∨ LeftCovariant M) {Q : Matrix κ κ R}
    (hQ : Qᵀ * Q = 1) (X : Matrix ι κ R) : det (M (X * Qᵀ)) = det Q * det (M X) := by
  rcases hM with h | h
  · rw [h Q hQ, det_mul, det_transpose, mul_comm]
  · rw [h Q hQ, det_mul]

/-- `det (M X)` is invariant under `SO(d)`. -/
theorem det_special_orthogonal_invariant (hM : RightCovariant M ∨ LeftCovariant M)
    {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1) (hdet : det Q = 1) (X : Matrix ι κ R) :
    det (M (X * Qᵀ)) = det (M X) := by
  rw [det_covariant hM hQ, hdet, one_mul]

/-- `det (M X)` changes sign under improper orthogonal maps. -/
theorem det_reflection_neg (hM : RightCovariant M ∨ LeftCovariant M)
    {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1) (hdet : det Q = -1) (X : Matrix ι κ R) :
    det (M (X * Qᵀ)) = -det (M X) := by
  rw [det_covariant hM hQ, hdet, neg_one_mul]

end Covariance

section GramBlindness

theorem gram_orthogonal {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1) (X : Matrix ι κ R) :
    gram (X * Qᵀ) = gram X := by
  rw [gram_eq, gram_eq, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]

/-- **Gram invariance.** Every function `f` of `X Xᵀ`, with values in any type, takes the same value
at `X` and at `X Qᵀ` for every orthogonal `Q`, whatever the sign of `det Q`. -/
theorem gram_blind_to_chirality {β : Type*} (f : Matrix ι ι R → β) {Q : Matrix κ κ R}
    (hQ : Qᵀ * Q = 1) (X : Matrix ι κ R) :
    f (X * Qᵀ * (X * Qᵀ)ᵀ) = f (X * Xᵀ) :=
  congrArg f (gram_orthogonal hQ X)

variable [Fintype ι]

omit [DecidableEq κ] in
theorem scatter_orthogonal (w : ι → R) (X : Matrix ι κ R) (Q : Matrix κ κ R) :
    scatter w (X * Qᵀ) = Q * scatter w X * Qᵀ := by
  classical
  rw [scatter_eq, scatter_eq, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

theorem detCoeff_conj {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1) (S : Matrix κ κ R) (k : ℕ) :
    detCoeff (Q * S * Qᵀ) k = detCoeff S k := by
  rw [Matrix.mul_assoc, detCoeff_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_one]

theorem faddeevB_conj {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1) (S : Matrix κ κ R) (m : ℕ) :
    faddeevB (Q * S * Qᵀ) m = Q * faddeevB S m * Qᵀ := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  induction m with
  | zero => rw [faddeevB_zero, faddeevB_zero, Matrix.mul_one, hQ']
  | succ m ih =>
    have h : Q * S * Qᵀ * (Q * faddeevB S m * Qᵀ) = Q * (S * faddeevB S m) * Qᵀ := by
      calc _ = Q * S * (Qᵀ * Q) * faddeevB S m * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [faddeevB_succ, faddeevB_succ, ih, h, detCoeff_conj hQ, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ']

/-- **Spectral invariance.** The characteristic polynomial and all `e_k` of the scatter matrix, and
the quadratic resolvent coefficients at a query point that moves with the cloud, are unchanged by
every orthogonal `Q`. -/
theorem scatter_blind_to_chirality {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1) (w : ι → R)
    (X : Matrix ι κ R) (x : κ → R) (k : ℕ) :
    (scatter w (X * Qᵀ)).charpoly = (scatter w X).charpoly ∧
      detCoeff (scatter w (X * Qᵀ)) k = detCoeff (scatter w X) k ∧
      (Q *ᵥ x) ⬝ᵥ faddeevB (scatter w (X * Qᵀ)) k *ᵥ (Q *ᵥ x) =
        x ⬝ᵥ faddeevB (scatter w X) k *ᵥ x := by
  rw [scatter_orthogonal]
  refine ⟨?_, detCoeff_conj hQ _ k, ?_⟩
  · rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_one]
  · rw [faddeevB_conj hQ, mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

end GramBlindness

section Separation

/-- Reflections exist in every positive dimension. -/
theorem exists_reflection [Nonempty κ] : ∃ Q : Matrix κ κ R, Qᵀ * Q = 1 ∧ det Q = -1 := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  refine ⟨diagonal (Function.update 1 i (-1)), ?_, ?_⟩
  · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext j
    by_cases h : j = i <;> simp [h]
  · rw [det_diagonal, prod_update_of_mem (mem_univ i)]
    simp

variable [IsDomain R] {M : Matrix ι κ R → Matrix κ κ R}

/-- **Separation.** In characteristic other than two, if `det (M X) ≠ 0` then `X` and its mirror
image have the same Gram matrix and different `det ∘ M`. -/
theorem det_separates_mirror_image (h2 : (2 : R) ≠ 0) (hM : RightCovariant M ∨ LeftCovariant M)
    {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1) (hdet : det Q = -1) {X : Matrix ι κ R}
    (hX : det (M X) ≠ 0) :
    gram (X * Qᵀ) = gram X ∧ det (M (X * Qᵀ)) ≠ det (M X) := by
  refine ⟨gram_orthogonal hQ X, fun h => ?_⟩
  rw [det_reflection_neg hM hQ hdet, neg_eq_iff_add_eq_zero, ← two_mul] at h
  exact (mul_ne_zero h2 hX) h

/-- Consequently `det ∘ M` is not a function of the Gram matrix unless it is identically zero. -/
theorem det_not_function_of_gram [Nonempty κ] (h2 : (2 : R) ≠ 0)
    (hM : RightCovariant M ∨ LeftCovariant M) {X : Matrix ι κ R} (hX : det (M X) ≠ 0) :
    ¬ ∃ f : Matrix ι ι R → R, ∀ Y, det (M Y) = f (gram Y) := by
  rintro ⟨f, hf⟩
  obtain ⟨Q, hQ, hdet⟩ := exists_reflection (κ := κ) (R := R)
  obtain ⟨h, hne⟩ := det_separates_mirror_image h2 hM hQ hdet hX
  exact hne (by rw [hf, hf, h])

/-- Limit of the method: if some improper `Q` fixes the cloud, then `det (M X) = 0`. -/
theorem det_eq_zero_of_achiral (h2 : (2 : R) ≠ 0) (hM : RightCovariant M ∨ LeftCovariant M)
    {Q : Matrix κ κ R} (hQ : Qᵀ * Q = 1) (hdet : det Q = -1) {X : Matrix ι κ R}
    (hX : X * Qᵀ = X) : det (M X) = 0 := by
  by_contra h
  exact (det_separates_mirror_image h2 hM hQ hdet h).2 (by rw [hX])

omit [IsDomain R] in
/-- For `M X = Wᵀ X` the Gram matrix does determine `det (M X) ^ 2`: over a domain it loses only the
sign. -/
theorem det_sq_function_of_gram [Fintype ι] (W X : Matrix ι κ R) :
    det (Wᵀ * X) ^ 2 = det (Wᵀ * gram X * W) := by
  rw [gram_eq, sq, ← Matrix.mul_assoc, Matrix.mul_assoc (Wᵀ * X), det_mul,
    ← det_transpose (Xᵀ * W), transpose_mul, transpose_transpose]

omit [IsDomain R] in
/-- `M X = Wᵀ X` with `W` fixed satisfies the covariance hypothesis. -/
theorem linear_moment_rightCovariant [Fintype ι] (W : Matrix ι κ R) :
    RightCovariant fun X : Matrix ι κ R => Wᵀ * X := fun Q _ X => by rw [Matrix.mul_assoc]

omit [IsDomain R] in
/-- The hypotheses are satisfiable in every positive dimension: the cloud `1` (the `d` standard basis
vectors) and its mirror image have equal Gram matrices and determinants `1` and `-1`. -/
theorem chirality_witness [Nonempty κ] : ∃ X Y : Matrix κ κ R, gram X = gram Y ∧
    det ((1 : Matrix κ κ R)ᵀ * X) = 1 ∧ det ((1 : Matrix κ κ R)ᵀ * Y) = -1 := by
  obtain ⟨Q, hQ, hdet⟩ := exists_reflection (κ := κ) (R := R)
  refine ⟨1, 1 * Qᵀ, (gram_orthogonal hQ 1).symm, by simp, ?_⟩
  rw [transpose_one, Matrix.one_mul, Matrix.one_mul, det_transpose, hdet]

/-- A cloud contained in a hyperplane `n ⬝ᵥ x = 0` with `n ⬝ᵥ n ≠ 0` is fixed by the reflection in
that hyperplane, so `det (M X) = 0`: planar clouds in dimension three are not detected. -/
theorem det_eq_zero_of_hyperplane {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {M : Matrix ι κ K → Matrix κ κ K} (hM : RightCovariant M ∨ LeftCovariant M) {n : κ → K}
    (hn : n ⬝ᵥ n ≠ 0) {X : Matrix ι κ K} (hX : X *ᵥ n = 0) : det (M X) = 0 := by
  let Q : Matrix κ κ K := 1 + vecMulVec ((-2 / (n ⬝ᵥ n)) • n) n
  have hT : Qᵀ = Q := by
    simp only [Q, transpose_add, transpose_one, smul_vecMulVec, transpose_smul,
      transpose_vecMulVec]
  have hQ : Qᵀ * Q = 1 := by
    have hP : vecMulVec n n * vecMulVec n n = (n ⬝ᵥ n) • vecMulVec n n := by
      ext i j
      rw [vecMulVec_mul_vecMulVec, Matrix.smul_apply, vecMulVec_apply, vecMulVec_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hT]
    simp only [Q, smul_vecMulVec, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul, div_mul_cancel₀ _ hn]
    module
  have hdet : det Q = -1 := by
    simp only [Q, vecMulVec_eq Unit]
    rw [det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul,
      div_mul_cancel₀ _ hn]
    norm_num
  refine det_eq_zero_of_achiral h2 hM hQ hdet ?_
  rw [hT]
  simp only [Q, Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_smul, hX, smul_zero,
    zero_vecMulVec, add_zero]

end Separation

end CauchyBinetFaddeev
