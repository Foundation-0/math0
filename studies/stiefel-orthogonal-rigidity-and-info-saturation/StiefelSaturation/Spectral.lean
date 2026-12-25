import StiefelSaturation.Stiefel

/-!
# Ky Fan's maximum principle and rigidity of the maximisers

`sortedEig` lists the eigenvalues of a symmetric matrix in decreasing order. The trace of `Xᵀ K X`
over matrices with `k` orthonormal columns is at most the sum of the first `k` of them. If
`λ_k > λ_{k+1}` every maximiser has the same projector `X Xᵀ`, so the maximisers form one orbit of
`O(k)`. If `λ_k = λ_{k+1}` there are always maximisers with different column spaces.

Indices are zero-based: `λ_k` is `sortedEig hK ⟨k - 1, _⟩` and `λ_{k+1}` is `sortedEig hK ⟨k, _⟩`.
-/

namespace StiefelSaturation

open Matrix

variable {n k : ℕ} {K W : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ}

theorem isHermitian_of_isSymm (hK : K.IsSymm) : K.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact hK

/-- The eigenvalues of a symmetric matrix with multiplicity, in decreasing order. -/
noncomputable def sortedEig (hK : K.IsSymm) (i : Fin n) : ℝ :=
  (isHermitian_of_isSymm hK).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

/-- `K = W diag(l) Wᵀ` with `W` orthogonal and `l` decreasing. -/
structure IsEigendecomposition (K W : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) : Prop where
  antitone : Antitone l
  orthogonal : Wᵀ * W = 1
  eq : K = W * diagonal l * Wᵀ

theorem sortedEig_antitone (hK : K.IsSymm) : Antitone (sortedEig hK) := fun _ _ h =>
  (isHermitian_of_isSymm hK).eigenvalues₀_antitone h

theorem exists_eigendecomposition (hK : K.IsSymm) :
    ∃ W, IsEigendecomposition K W (sortedEig hK) := by
  let hA := isHermitian_of_isSymm hK
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  let W₀ : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hl : hA.eigenvalues ∘ e = sortedEig hK := by
    funext i
    simp [e, IsHermitian.eigenvalues, sortedEig]
  have h0 : W₀ᵀ * W₀ = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have h1 : K = W₀ * diagonal hA.eigenvalues * W₀ᵀ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    exact this
  refine ⟨W₀.submatrix id e, sortedEig_antitone hK, ?_, ?_⟩
  · have : (W₀.submatrix id e)ᵀ * W₀.submatrix id e = (W₀ᵀ * W₀).submatrix e e := rfl
    rw [this, h0, submatrix_one_equiv]
  · rw [← hl, ← submatrix_diagonal_equiv, submatrix_mul_equiv, transpose_submatrix,
      submatrix_mul_equiv, submatrix_id_id]
    exact h1

namespace IsEigendecomposition

theorem mul_transpose (h : IsEigendecomposition K W l) : W * Wᵀ = 1 :=
  mul_eq_one_comm.mp h.orthogonal

theorem transpose_mul_mul (h : IsEigendecomposition K W l) : Wᵀ * K * W = diagonal l := by
  rw [h.eq, Matrix.mul_assoc, Matrix.mul_assoc, h.orthogonal, Matrix.mul_one, ← Matrix.mul_assoc,
    h.orthogonal, Matrix.one_mul]

theorem sort_roots (h : IsEigendecomposition K W l) :
    K.charpoly.roots.sort (· ≥ ·) = List.ofFn l := by
  have h1 : K.charpoly = (diagonal l).charpoly := by
    rw [h.eq, charpoly_mul_comm, ← Matrix.mul_assoc, h.orthogonal, Matrix.one_mul]
  have h2 : K.charpoly.roots = Multiset.map l Finset.univ.val := by
    rw [h1, charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [h2, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact h.antitone.sortedGE_ofFn

/-- The decreasing eigenvalue list does not depend on the chosen decomposition. -/
theorem eq_sortedEig (h : IsEigendecomposition K W l) (hK : K.IsSymm) : sortedEig hK = l := by
  obtain ⟨W', h'⟩ := exists_eigendecomposition hK
  exact List.ofFn_injective (h'.sort_roots.symm.trans h.sort_roots)

end IsEigendecomposition

/-! ### The projector `Y Yᵀ` -/

section Projector

variable {Y : Matrix (Fin n) (Fin k) ℝ}

theorem gram_diag (hY : Yᵀ * Y = 1) (i : Fin n) :
    (Y * Yᵀ) i i = ∑ j, (Y * Yᵀ) i j ^ 2 := by
  have h : (Y * Yᵀ) * (Y * Yᵀ)ᵀ = Y * Yᵀ := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, hY,
      Matrix.one_mul]
  conv_lhs => rw [← h, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => (sq _).symm

theorem gram_diag_nonneg (hY : Yᵀ * Y = 1) (i : Fin n) : 0 ≤ (Y * Yᵀ) i i := by
  rw [gram_diag hY]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gram_diag_le_one (hY : Yᵀ * Y = 1) (i : Fin n) : (Y * Yᵀ) i i ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => (Y * Yᵀ) i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [← gram_diag hY] at h
  nlinarith

theorem gram_diag_sum (hY : Yᵀ * Y = 1) : ∑ i, (Y * Yᵀ) i i = k := by
  have h : trace (Y * Yᵀ) = k := by rw [trace_mul_comm, hY, trace_one, Fintype.card_fin]
  exact h

/-- If every diagonal entry of the projector is `0` or `1`, the projector is diagonal. -/
theorem gram_eq_diagonal (hY : Yᵀ * Y = 1) {c : Fin n → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1)
    (hd : ∀ i, (Y * Yᵀ) i i = c i) : Y * Yᵀ = diagonal c := by
  ext i j
  by_cases hij : i = j
  · rw [hij, hd, diagonal_apply_eq]
  · rw [diagonal_apply_ne _ hij]
    have h := gram_diag hY i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hd] at h
    have h2 := Finset.single_le_sum (f := fun j => (Y * Yᵀ) i j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    have h3 : c i = c i ^ 2 := by rcases hc i with h | h <;> simp [h]
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _))

end Projector

/-- Indicator of the first `k` indices. -/
def topInd (n k : ℕ) (i : Fin n) : ℝ := if i.val < k then 1 else 0

theorem sum_topInd_mul (hk : k ≤ n) (f : Fin n → ℝ) :
    ∑ i, topInd n k i * f i = ∑ j : Fin k, f (j.castLE hk) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Fin.sum_univ_add]
  simp [topInd]
  rfl

/-- Exact deficit of a competitor from the Ky Fan maximum, for any threshold `μ`. -/
theorem deficit_eq (hk : k ≤ n) (h : IsEigendecomposition K W l) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Xᵀ * X = 1) (μ : ℝ) :
    ∑ j : Fin k, l (j.castLE hk) - trace (Xᵀ * K * X) =
      ∑ i, (topInd n k i * ((l i - μ) * (1 - ((Wᵀ * X) * (Wᵀ * X)ᵀ) i i)) +
        (1 - topInd n k i) * ((μ - l i) * ((Wᵀ * X) * (Wᵀ * X)ᵀ) i i)) := by
  have hY : (Wᵀ * X)ᵀ * (Wᵀ * X) = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc W,
      h.mul_transpose, Matrix.one_mul, hX]
  have htr : trace (Xᵀ * K * X) = ∑ i, l i * ((Wᵀ * X) * (Wᵀ * X)ᵀ) i i := by
    have h1 : Xᵀ * K * X = (Wᵀ * X)ᵀ * (diagonal l * (Wᵀ * X)) := by
      rw [h.eq, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [h1, trace_mul_comm, Matrix.mul_assoc]
    simp only [trace, diag_apply, diagonal_mul]
  have h1 := gram_diag_sum hY
  have h2 : ∑ i, topInd n k i = k := by
    have := sum_topInd_mul hk fun _ => 1
    simpa using this
  have h3 : ∑ i, μ * (((Wᵀ * X) * (Wᵀ * X)ᵀ) i i - topInd n k i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2, sub_self, mul_zero]
  rw [htr, ← sum_topInd_mul hk l, ← Finset.sum_sub_distrib, ← add_zero (∑ i, _), ← h3,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem gram_conj (h : IsEigendecomposition K W l) {X : Matrix (Fin n) (Fin k) ℝ}
    (hX : Xᵀ * X = 1) : (Wᵀ * X)ᵀ * (Wᵀ * X) = 1 := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc W,
    h.mul_transpose, Matrix.one_mul, hX]

/-- **Ky Fan's maximum principle**, for every `k ≤ n` and without a gap assumption. -/
theorem ky_fan_le (hK : K.IsSymm) (hk : k ≤ n) {X : Matrix (Fin n) (Fin k) ℝ} (hX : Xᵀ * X = 1) :
    trace (Xᵀ * K * X) ≤ ∑ j : Fin k, sortedEig hK (j.castLE hk) := by
  obtain ⟨W, h⟩ := exists_eigendecomposition hK
  obtain ⟨μ, h1, h2⟩ : ∃ μ, (∀ i : Fin n, i.val < k → μ ≤ sortedEig hK i) ∧
      ∀ i : Fin n, ¬ i.val < k → sortedEig hK i ≤ μ := by
    by_cases hkn : k < n
    · exact ⟨sortedEig hK ⟨k, hkn⟩, fun i hi => h.antitone (Fin.mk_le_mk.mpr hi.le),
        fun i hi => h.antitone (Fin.mk_le_mk.mpr (not_lt.mp hi))⟩
    · rcases n with - | n
      · exact ⟨0, fun i => i.elim0, fun i => i.elim0⟩
      · exact ⟨sortedEig hK (Fin.last n), fun i _ => h.antitone (Fin.le_last i),
          fun i hi => absurd (i.isLt.trans_le (not_lt.mp hkn)) hi⟩
  rw [← sub_nonneg, deficit_eq hk h hX μ]
  have hY := gram_conj h hX
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : i.val < k
  · simp only [topInd, hi, ite_true, one_mul, sub_self, zero_mul, add_zero]
    exact mul_nonneg (sub_nonneg.mpr (h1 i hi)) (sub_nonneg.mpr (gram_diag_le_one hY i))
  · simp only [topInd, hi, ite_false, zero_mul, sub_zero, one_mul, zero_add]
    exact mul_nonneg (sub_nonneg.mpr (h2 i hi)) (gram_diag_nonneg hY i)

/-- Under a strict gap, every maximiser has the same projector: `X Xᵀ` is the spectral projector
onto the first `k` eigenvectors. -/
theorem maximizer_projector (hK : K.IsSymm) (hk : 0 < k) (hkn : k < n)
    (gap : sortedEig hK ⟨k, hkn⟩ < sortedEig hK ⟨k - 1, by omega⟩)
    (h : IsEigendecomposition K W (sortedEig hK)) {X : Matrix (Fin n) (Fin k) ℝ} (hX : Xᵀ * X = 1)
    (hmax : trace (Xᵀ * K * X) = ∑ j : Fin k, sortedEig hK (j.castLE hkn.le)) :
    X * Xᵀ = W * diagonal (topInd n k) * Wᵀ := by
  obtain ⟨μ, hμ1, hμ2⟩ := exists_between gap
  have h1 : ∀ i : Fin n, i.val < k → 0 < sortedEig hK i - μ := fun i hi =>
    sub_pos.mpr (hμ2.trans_le (h.antitone (Fin.mk_le_mk.mpr (by omega))))
  have h2 : ∀ i : Fin n, ¬ i.val < k → 0 < μ - sortedEig hK i := fun i hi =>
    sub_pos.mpr (lt_of_le_of_lt (h.antitone (Fin.mk_le_mk.mpr (not_lt.mp hi))) hμ1)
  have hY := gram_conj h hX
  have h0 := deficit_eq hkn.le h hX μ
  rw [hmax, sub_self, eq_comm, Finset.sum_eq_zero_iff_of_nonneg] at h0
  · have hd : (Wᵀ * X) * (Wᵀ * X)ᵀ = diagonal (topInd n k) := by
      refine gram_eq_diagonal hY (fun i => ?_) fun i => ?_
      · unfold topInd
        split_ifs <;> simp
      · have h3 := h0 i (Finset.mem_univ i)
        by_cases hi : i.val < k
        · simp only [topInd, hi, ite_true, one_mul, sub_self, zero_mul, add_zero] at h3 ⊢
          linarith [(mul_eq_zero.mp h3).resolve_left (h1 i hi).ne']
        · simp only [topInd, hi, ite_false, zero_mul, sub_zero, one_mul, zero_add] at h3 ⊢
          exact (mul_eq_zero.mp h3).resolve_left (h2 i hi).ne'
    rw [← hd, transpose_mul, transpose_transpose]
    simp only [← Matrix.mul_assoc]
    rw [h.mul_transpose, Matrix.one_mul, Matrix.mul_assoc, h.mul_transpose, Matrix.mul_one]
  · intro i _
    by_cases hi : i.val < k
    · simp only [topInd, hi, ite_true, one_mul, sub_self, zero_mul, add_zero]
      exact mul_nonneg (h1 i hi).le (sub_nonneg.mpr (gram_diag_le_one hY i))
    · simp only [topInd, hi, ite_false, zero_mul, sub_zero, one_mul, zero_add]
      exact mul_nonneg (h2 i hi).le (gram_diag_nonneg hY i)

/-- Two matrices with orthonormal columns and the same projector differ by exactly one orthogonal
matrix, `Uᵀ V`, and have the same column space. -/
theorem eq_mul_of_projector_eq {U V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (h : U * Uᵀ = V * Vᵀ) :
    LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin ∧
    (Uᵀ * V)ᵀ * (Uᵀ * V) = 1 ∧ V = U * (Uᵀ * V) ∧
    ∃! Q : Matrix (Fin k) (Fin k) ℝ, Qᵀ * Q = 1 ∧ V = U * Q := by
  have h1 : V = U * (Uᵀ * V) := by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hV, Matrix.mul_one]
  have h2 : U = V * (Vᵀ * U) := by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, hU, Matrix.mul_one]
  have h3 : (Uᵀ * V)ᵀ * (Uᵀ * V) = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← h1, hV]
  have hr : ∀ {A B : Matrix (Fin n) (Fin k) ℝ} {M : Matrix (Fin k) (Fin k) ℝ}, A = B * M →
      LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rintro A B M rfl _ ⟨x, rfl⟩
    exact ⟨M *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec]⟩
  refine ⟨le_antisymm (hr h2) (hr h1), h3, h1, Uᵀ * V, ⟨h3, h1⟩, ?_⟩
  rintro Q ⟨-, hQ⟩
  rw [hQ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- **Exact `O(k)` rigidity.** Let `K` be symmetric with `λ_k > λ_{k+1}`. The trace of `Xᵀ K X` over
orthonormal `X` is at most `λ_1 + ⋯ + λ_k`, and any two maximisers `U, V` have the same column space
and satisfy `V = U Q` for exactly one orthogonal `Q`, namely `Q = Uᵀ V`. -/
theorem spectral_gap_orthogonal_rigidity (hK : K.IsSymm) (hk : 0 < k) (hkn : k < n)
    (gap : sortedEig hK ⟨k, hkn⟩ < sortedEig hK ⟨k - 1, by omega⟩) :
    (∀ X : Matrix (Fin n) (Fin k) ℝ, Xᵀ * X = 1 →
      trace (Xᵀ * K * X) ≤ ∑ j : Fin k, sortedEig hK (j.castLE hkn.le)) ∧
    ∀ U V : Matrix (Fin n) (Fin k) ℝ, Uᵀ * U = 1 → Vᵀ * V = 1 →
      trace (Uᵀ * K * U) = ∑ j : Fin k, sortedEig hK (j.castLE hkn.le) →
      trace (Vᵀ * K * V) = ∑ j : Fin k, sortedEig hK (j.castLE hkn.le) →
      LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin ∧
      (Uᵀ * V)ᵀ * (Uᵀ * V) = 1 ∧ V = U * (Uᵀ * V) ∧
      ∃! Q : Matrix (Fin k) (Fin k) ℝ, Qᵀ * Q = 1 ∧ V = U * Q := by
  refine ⟨fun X hX => ky_fan_le hK hkn.le hX, fun U V hU hV hUm hVm => ?_⟩
  obtain ⟨W, h⟩ := exists_eigendecomposition hK
  exact eq_mul_of_projector_eq hU hV ((maximizer_projector hK hk hkn gap h hU hUm).trans
    (maximizer_projector hK hk hkn gap h hV hVm).symm)

/-! ### Maximisers built from eigenvectors -/

theorem select_orthonormal (h : IsEigendecomposition K W l) {f : Fin k → Fin n}
    (hf : Function.Injective f) : (W.submatrix id f)ᵀ * W.submatrix id f = 1 := by
  have : (W.submatrix id f)ᵀ * W.submatrix id f = (Wᵀ * W).submatrix f f := rfl
  rw [this, h.orthogonal, submatrix_one _ hf]

theorem select_trace (h : IsEigendecomposition K W l) (f : Fin k → Fin n) :
    trace ((W.submatrix id f)ᵀ * K * W.submatrix id f) = ∑ j, l (f j) := by
  have : (W.submatrix id f)ᵀ * K * W.submatrix id f = (Wᵀ * K * W).submatrix f f := rfl
  rw [this, h.transpose_mul_mul]
  simp [trace]

/-- The Ky Fan bound is attained, by the first `k` eigenvectors. -/
theorem ky_fan_attained (hK : K.IsSymm) (hk : k ≤ n) :
    ∃ X : Matrix (Fin n) (Fin k) ℝ, Xᵀ * X = 1 ∧
      trace (Xᵀ * K * X) = ∑ j : Fin k, sortedEig hK (j.castLE hk) := by
  obtain ⟨W, h⟩ := exists_eigendecomposition hK
  exact ⟨W.submatrix id (Fin.castLE hk), select_orthonormal h (Fin.castLE_injective hk),
    select_trace h _⟩

/-- Under the gap the set of maximisers is exactly the `O(k)` orbit of any one of them. -/
theorem maximizers_eq_orbit (hK : K.IsSymm) (hk : 0 < k) (hkn : k < n)
    (gap : sortedEig hK ⟨k, hkn⟩ < sortedEig hK ⟨k - 1, by omega⟩)
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (hUm : trace (Uᵀ * K * U) = ∑ j : Fin k, sortedEig hK (j.castLE hkn.le)) :
    {X : Matrix (Fin n) (Fin k) ℝ | Xᵀ * X = 1 ∧
      trace (Xᵀ * K * X) = ∑ j : Fin k, sortedEig hK (j.castLE hkn.le)} =
    {X | ∃ Q : Matrix (Fin k) (Fin k) ℝ, Qᵀ * Q = 1 ∧ X = U * Q} := by
  ext X
  constructor
  · rintro ⟨hX, hXm⟩
    obtain ⟨-, h1, h2, -⟩ := (spectral_gap_orthogonal_rigidity hK hk hkn gap).2 U X hU hX hUm hXm
    exact ⟨_, h1, h2⟩
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, hQ]
    · rw [← hUm, transpose_mul, trace_mul_comm]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc U, mul_eq_one_comm.mp hQ, Matrix.mul_one, trace_mul_comm,
        ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]

/-- **Gap collapse, for every matrix.** If `λ_k = λ_{k+1}` then there are two maximisers with
different column spaces, and `V = U M` fails for every `M`, orthogonal or not. -/
theorem gap_collapse_nonunique (hK : K.IsSymm) (hk : 0 < k) (hkn : k < n)
    (hgap : sortedEig hK ⟨k, hkn⟩ = sortedEig hK ⟨k - 1, by omega⟩) :
    ∃ U V : Matrix (Fin n) (Fin k) ℝ, Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      trace (Uᵀ * K * U) = ∑ j : Fin k, sortedEig hK (j.castLE hkn.le) ∧
      trace (Vᵀ * K * V) = ∑ j : Fin k, sortedEig hK (j.castLE hkn.le) ∧
      LinearMap.range U.mulVecLin ≠ LinearMap.range V.mulVecLin ∧
      ¬ ∃ M : Matrix (Fin k) (Fin k) ℝ, V = U * M := by
  obtain ⟨W, h⟩ := exists_eigendecomposition hK
  let f : Fin k → Fin n := fun j => if j.val = k - 1 then ⟨k, hkn⟩ else j.castLE hkn.le
  let j₀ : Fin k := ⟨k - 1, by omega⟩
  have hfj : f j₀ = ⟨k, hkn⟩ := by simp [f, j₀]
  have hf : Function.Injective f := fun a b hab => by
    have ha := a.isLt
    have hb := b.isLt
    ext
    simp only [f] at hab
    split_ifs at hab with h1 h2 h2 <;> simp only [Fin.ext_iff, Fin.val_castLE] at hab <;> omega
  have key : ¬ ∃ x, W.submatrix id (Fin.castLE hkn.le) *ᵥ x =
      W.submatrix id f *ᵥ Pi.single j₀ 1 := by
    rintro ⟨x, hx⟩
    have h1 := congrFun (congrArg (Wᵀ *ᵥ ·) hx) ⟨k, hkn⟩
    have e1 : ∀ g : Fin k → Fin n, Wᵀ * W.submatrix id g = (Wᵀ * W).submatrix id g := fun _ => rfl
    simp only [mulVec_mulVec, e1, h.orthogonal] at h1
    have h2 : ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hkn.le) *ᵥ x)
        ⟨k, hkn⟩ = 0 := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : (⟨k, hkn⟩ : Fin n) ≠ j.castLE hkn.le := fun h => by
        have h3 := j.isLt
        have h4 := congrArg Fin.val h
        simp only [Fin.val_castLE] at h4
        omega
      rw [submatrix_apply, id, Matrix.one_apply_ne this, zero_mul]
    rw [h2, mulVec_single_one, col_apply, submatrix_apply, id, hfj, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  refine ⟨W.submatrix id (Fin.castLE hkn.le), W.submatrix id f,
    select_orthonormal h (Fin.castLE_injective _), select_orthonormal h hf, select_trace h _,
    (select_trace h _).trans (Finset.sum_congr rfl fun j _ => ?_), fun hr => key ?_, ?_⟩
  · simp only [f]
    split_ifs with hj
    · rw [hgap]
      congr 1
      ext
      simp [hj]
    · rfl
  · have : W.submatrix id f *ᵥ Pi.single j₀ 1 ∈
        LinearMap.range (W.submatrix id (Fin.castLE hkn.le)).mulVecLin := hr ▸ ⟨_, rfl⟩
    exact this
  · rintro ⟨M, hM⟩
    exact key ⟨M *ᵥ Pi.single j₀ 1, by rw [mulVec_mulVec, ← hM]⟩

/-- For `0 < k < n` the maximising column space is unique exactly when `λ_k > λ_{k+1}`. -/
theorem unique_maximizer_iff_gap (hK : K.IsSymm) (hk : 0 < k) (hkn : k < n) :
    (∀ U V : Matrix (Fin n) (Fin k) ℝ, Uᵀ * U = 1 → Vᵀ * V = 1 →
      trace (Uᵀ * K * U) = ∑ j : Fin k, sortedEig hK (j.castLE hkn.le) →
      trace (Vᵀ * K * V) = ∑ j : Fin k, sortedEig hK (j.castLE hkn.le) →
      LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin) ↔
    sortedEig hK ⟨k, hkn⟩ < sortedEig hK ⟨k - 1, by omega⟩ := by
  refine ⟨fun h => ?_, fun gap U V hU hV hUm hVm =>
    ((spectral_gap_orthogonal_rigidity hK hk hkn gap).2 U V hU hV hUm hVm).1⟩
  have hle : sortedEig hK ⟨k, hkn⟩ ≤ sortedEig hK ⟨k - 1, by omega⟩ :=
    sortedEig_antitone hK (Fin.mk_le_mk.mpr (Nat.sub_le k 1))
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨U, V, hU, hV, hUm, hVm, hne, -⟩ := gap_collapse_nonunique hK hk hkn heq
  exact hne (h U V hU hV hUm hVm)

/-- **Gap-collapse obstruction, explicit.** `K = diag(2, 1, 1)` has eigenvalues `2, 1, 1`, so `λ_2
= λ_3`. For `k = 2` the coordinate frames `(e₁, e₂)` and `(e₁, e₃)` both attain the maximum `3`,
their column spaces differ, and no orthogonal `Q` (indeed no matrix at all) gives `V = U Q`. -/
theorem spectral_gap_collapse_nonunique :
    ∃ (K : Matrix (Fin 3) (Fin 3) ℝ) (hK : K.IsSymm) (U V : Matrix (Fin 3) (Fin 2) ℝ),
      K = diagonal ![2, 1, 1] ∧ U = !![1, 0; 0, 1; 0, 0] ∧ V = !![1, 0; 0, 0; 0, 1] ∧
      sortedEig hK = ![2, 1, 1] ∧ sortedEig hK 1 = sortedEig hK 2 ∧
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      ∑ j : Fin 2, sortedEig hK (j.castLE (by omega)) = 3 ∧
      trace (Uᵀ * K * U) = 3 ∧ trace (Vᵀ * K * V) = 3 ∧
      LinearMap.range U.mulVecLin ≠ LinearMap.range V.mulVecLin ∧
      (¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Qᵀ * Q = 1 ∧ V = U * Q) ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ, V = U * M := by
  have hK : (diagonal ![2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).IsSymm := isSymm_diagonal _
  have hanti : Antitone (![2, 1, 1] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hs : sortedEig hK = ![2, 1, 1] :=
    IsEigendecomposition.eq_sortedEig (W := 1) ⟨hanti, by simp, by simp⟩ hK
  have hno : ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      (!![1, 0; 0, 0; 0, 1] : Matrix (Fin 3) (Fin 2) ℝ) =
        (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) * M := by
    rintro ⟨M, hM⟩
    have := congrFun (congrFun hM 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  refine ⟨_, hK, _, _, rfl, rfl, rfl, hs, by simp [hs], ?_, ?_, ?_, ?_, ?_, fun hr => ?_,
    fun ⟨Q, _, hQ⟩ => hno ⟨Q, hQ⟩, hno⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · rw [hs, Fin.sum_univ_two]
    norm_num [Fin.castLE]
  · norm_num [trace, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, diagonal]
  · norm_num [trace, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, diagonal]
  · have h1 : (!![1, 0; 0, 0; 0, 1] : Matrix (Fin 3) (Fin 2) ℝ) *ᵥ ![0, 1] ∈
        LinearMap.range (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ).mulVecLin :=
      hr ▸ ⟨_, rfl⟩
    obtain ⟨x, hx⟩ := h1
    have := congrFun hx 2
    simp [mulVec, dotProduct, Fin.sum_univ_two] at this

end StiefelSaturation
