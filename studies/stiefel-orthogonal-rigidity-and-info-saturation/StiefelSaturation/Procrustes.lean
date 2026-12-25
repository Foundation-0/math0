import StiefelSaturation.Stiefel

/-!
# The orthogonal Procrustes problem

For `A, B` with orthonormal columns, `‖A - B Q‖² = 2k - 2 tr(Qᵀ Bᵀ A)`, and the trace is at most the
sum of the singular values of `Bᵀ A`, with equality at `Q = U Vᵀ`. A singular value decomposition of
a square real matrix always exists (`exists_svd`), so the minimum is always attained
(`procrustes_isLeast`).
-/

namespace StiefelSaturation

open Matrix WithLp

variable {n k : ℕ}

/-- Diagonal entries of an orthogonal matrix are at most one. -/
theorem orthogonal_diag_le_one {R : Matrix (Fin k) (Fin k) ℝ} (hR : Rᵀ * R = 1) (j : Fin k) :
    R j j ≤ 1 := by
  have h : ∑ i, R i j * R i j = 1 := by
    have := congrFun (congrFun hR j) j
    simpa [Matrix.mul_apply] using this
  have h2 := Finset.single_le_sum (f := fun i => R i j * R i j)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [h] at h2
  nlinarith

/-- **Frobenius–trace identity**: `‖A - B Q‖² = 2k - 2 tr(Qᵀ Bᵀ A)`. -/
theorem procrustes_frobenius_eq {A B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) :
    frobSq (A - B * Q) = 2 * k - 2 * trace (Qᵀ * Bᵀ * A) := by
  have h1 : (B * Q)ᵀ * (B * Q) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, hB, Matrix.one_mul, hQ]
  have h2 : trace (Aᵀ * (B * Q)) = trace (Qᵀ * Bᵀ * A) := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, transpose_mul]
  rw [frobSq_eq_trace, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA, h1,
    trace_sub, trace_sub, trace_sub, h2, ← transpose_mul, trace_one, Fintype.card_fin]
  ring

/-- **von Neumann bound and its equality case.** If `Bᵀ A = U diag(σ) Vᵀ` with `U, V` orthogonal
and `σ ≥ 0`, then `tr(Qᵀ Bᵀ A) ≤ ∑ σ` and `‖A - B Q‖² ≥ 2k - 2 ∑ σ` for every orthogonal `Q`, and
the orthogonal matrix `U Vᵀ` attains both. -/
theorem procrustes_von_neumann_bound {A B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1) {U V : Matrix (Fin k) (Fin k) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {σ : Fin k → ℝ} (hσ : ∀ j, 0 ≤ σ j) (hsvd : Bᵀ * A = U * diagonal σ * Vᵀ) :
    (∀ Q : Matrix (Fin k) (Fin k) ℝ, Qᵀ * Q = 1 →
      trace (Qᵀ * Bᵀ * A) ≤ ∑ j, σ j ∧ 2 * k - 2 * ∑ j, σ j ≤ frobSq (A - B * Q)) ∧
    (U * Vᵀ)ᵀ * (U * Vᵀ) = 1 ∧
    trace ((U * Vᵀ)ᵀ * Bᵀ * A) = ∑ j, σ j ∧
    frobSq (A - B * (U * Vᵀ)) = 2 * k - 2 * ∑ j, σ j := by
  have hform : ∀ Q : Matrix (Fin k) (Fin k) ℝ,
      trace (Qᵀ * Bᵀ * A) = ∑ j, σ j * (Vᵀ * Qᵀ * U) j j := fun Q => by
    rw [Matrix.mul_assoc, hsvd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
    simp [trace, diagonal_mul]
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hUV : (U * Vᵀ)ᵀ * (U * Vᵀ) = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU,
      Matrix.one_mul, hVV]
  have hbound : ∀ Q : Matrix (Fin k) (Fin k) ℝ, Qᵀ * Q = 1 →
      trace (Qᵀ * Bᵀ * A) ≤ ∑ j, σ j := fun Q hQ => by
    rw [hform]
    refine Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hσ j)
      (orthogonal_diag_le_one ?_ j)
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hVV, Matrix.one_mul,
      ← Matrix.mul_assoc Q, mul_eq_one_comm.mp hQ, Matrix.one_mul, hU]
  have hstar : trace ((U * Vᵀ)ᵀ * Bᵀ * A) = ∑ j, σ j := by
    rw [hform, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, hV, Matrix.one_mul, hU]
    simp
  refine ⟨fun Q hQ => ⟨hbound Q hQ, ?_⟩, hUV, hstar, ?_⟩
  · rw [procrustes_frobenius_eq hA hB hQ]
    linarith [hbound Q hQ]
  · rw [procrustes_frobenius_eq hA hB hUV, hstar]

/-- Every square real matrix has a singular value decomposition. -/
theorem exists_svd (M : Matrix (Fin k) (Fin k) ℝ) :
    ∃ (U V : Matrix (Fin k) (Fin k) ℝ) (σ : Fin k → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ j, 0 ≤ σ j) ∧ M = U * diagonal σ * Vᵀ := by
  have hpsd : (Mᵀ * M).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  let v := hpsd.isHermitian.eigenvectorBasis
  let l := hpsd.isHermitian.eigenvalues
  have hl : ∀ i, 0 ≤ l i := hpsd.eigenvalues_nonneg
  have hv : ∀ i j, (v i).ofLp ⬝ᵥ (v j).ofLp = if i = j then 1 else 0 := fun i j => by
    rw [← inner_toLp]
    exact (orthonormal_iff_ite.mp v.orthonormal) i j
  have hMv : ∀ i j, (M *ᵥ (v i).ofLp) ⬝ᵥ (M *ᵥ (v j).ofLp) = if i = j then l i else 0 :=
    fun i j => by
      have h : (Mᵀ * M) *ᵥ (v i).ofLp = l i • (v i).ofLp :=
        hpsd.isHermitian.mulVec_eigenvectorBasis i
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, smul_dotProduct, hv]
      split_ifs <;> simp
  let σ : Fin k → ℝ := fun i => √(l i)
  let u : Fin k → EuclideanSpace ℝ (Fin k) := fun i => toLp 2 ((σ i)⁻¹ • (M *ᵥ (v i).ofLp))
  have hu : Orthonormal ℝ ({i | σ i ≠ 0}.domRestrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, u, inner_toLp, smul_dotProduct, dotProduct_smul, hMv,
      Subtype.mk.injEq]
    split_ifs with h
    · subst h
      have h1 : l i = σ i * σ i := (Real.mul_self_sqrt (hl i)).symm
      have h2 : σ i ≠ 0 := hi
      rw [h1, smul_eq_mul, smul_eq_mul]
      field_simp
    · simp
  obtain ⟨b, hb⟩ := hu.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hMb : ∀ i a, (M *ᵥ (v i).ofLp) a = σ i * b i a := fun i a => by
    by_cases h : σ i = 0
    · have h1 : l i = 0 := (Real.sqrt_eq_zero (hl i)).mp h
      have h2 := hMv i i
      rw [ite_eq_left rfl, h1, dotProduct_self_eq_zero] at h2
      rw [h2, h]
      simp
    · rw [hb i h]
      simp only [u, Pi.smul_apply, smul_eq_mul]
      field_simp
  have horth : ∀ w : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)),
      (of fun a i => w i a)ᵀ * (of fun a i => w i a) = (1 : Matrix (Fin k) (Fin k) ℝ) := fun w => by
    ext i j
    rw [Matrix.one_apply, ← (orthonormal_iff_ite.mp w.orthonormal) i j, PiLp.inner_apply]
    simp [Matrix.mul_apply, mul_comm]
  refine ⟨of fun a i => b i a, of fun a i => v i a, σ, horth b, horth v,
    fun j => Real.sqrt_nonneg _, ?_⟩
  have h : M * (of fun a i => v i a) = (of fun a i => b i a) * diagonal σ := by
    ext a i
    rw [mul_diagonal, of_apply, mul_comm, ← hMb]
    rfl
  rw [← h, Matrix.mul_assoc, mul_eq_one_comm.mp (horth v), Matrix.mul_one]

/-- **The Procrustes minimum.** With no hypothesis beyond orthonormal columns: `Bᵀ A` has a singular
value decomposition, and `2k - 2 ∑ σ` is the least value of `‖A - B Q‖²` over orthogonal `Q`. -/
theorem procrustes_isLeast {A B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    ∃ (U V : Matrix (Fin k) (Fin k) ℝ) (σ : Fin k → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ j, 0 ≤ σ j) ∧ Bᵀ * A = U * diagonal σ * Vᵀ ∧
      IsLeast {r | ∃ Q : Matrix (Fin k) (Fin k) ℝ, Qᵀ * Q = 1 ∧ r = frobSq (A - B * Q)}
        (2 * k - 2 * ∑ j, σ j) := by
  obtain ⟨U, V, σ, hU, hV, hσ, h⟩ := exists_svd (Bᵀ * A)
  obtain ⟨h1, h2, -, h4⟩ := procrustes_von_neumann_bound hA hB hU hV hσ h
  refine ⟨U, V, σ, hU, hV, hσ, h, ⟨U * Vᵀ, h2, h4.symm⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact (h1 Q hQ).2

end StiefelSaturation
