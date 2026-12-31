import HouseholderEscapement.Reflector

/-!
# Compact WY representation

Order convention: `wyProd u β = H(u₁, β₁) H(u₂, β₂) ⋯ H(u_r, β_r)`, the first reflector leftmost,
so a new reflector multiplies on the **right**. With this order `T` is upper triangular and
`wyProd u β = 1 - U T Uᴴ`, where `U` has columns `u₁, …, u_r`.

The step is proved for blocks of any width (`wy_merge`); one new column is the case used by the
recurrence.
-/

namespace HouseholderEscapement

open Matrix
open scoped ComplexConjugate InnerProductSpace

section Merge

variable {R d m n : Type*} [CommRing R] [StarRing R] [Fintype d] [DecidableEq d] [Fintype m]
  [Fintype n]

/-- Merging two compact WY blocks:
`(1 - U₁T₁U₁ᴴ)(1 - U₂T₂U₂ᴴ) = 1 - [U₁ U₂] [[T₁, -T₁U₁ᴴU₂T₂], [0, T₂]] [U₁ U₂]ᴴ`. -/
theorem wy_merge (U₁ : Matrix d m R) (T₁ : Matrix m m R) (U₂ : Matrix d n R)
    (T₂ : Matrix n n R) :
    (1 - U₁ * T₁ * U₁ᴴ) * (1 - U₂ * T₂ * U₂ᴴ)
      = 1 - fromCols U₁ U₂ * fromBlocks T₁ (-(T₁ * U₁ᴴ * U₂ * T₂)) 0 T₂ * (fromCols U₁ U₂)ᴴ := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.mul_neg, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, add_zero]
  abel

omit [DecidableEq d] in
/-- The merge keeps the identity `T + Tᴴ = Tᴴ (UᴴU) T`. -/
theorem wy_merge_gram {U₁ : Matrix d m R} {T₁ : Matrix m m R} {U₂ : Matrix d n R}
    {T₂ : Matrix n n R} (h₁ : T₁ + T₁ᴴ = T₁ᴴ * (U₁ᴴ * U₁) * T₁)
    (h₂ : T₂ + T₂ᴴ = T₂ᴴ * (U₂ᴴ * U₂) * T₂) :
    let U := fromCols U₁ U₂
    let T := fromBlocks T₁ (-(T₁ * U₁ᴴ * U₂ * T₂)) 0 T₂
    T + Tᴴ = Tᴴ * (Uᴴ * U) * T := by
  intro U T
  have e₁ (X : Matrix m n R) :
      T₁ᴴ * (U₁ᴴ * (U₁ * (T₁ * X))) = T₁ * X + T₁ᴴ * X := by
    rw [← Matrix.add_mul, h₁]; simp only [Matrix.mul_assoc]
  have e₁' : T₁ᴴ * (U₁ᴴ * (U₁ * T₁)) = T₁ + T₁ᴴ := by
    rw [h₁]; simp only [Matrix.mul_assoc]
  have e₂ : T₂ᴴ * (U₂ᴴ * (U₂ * T₂)) = T₂ + T₂ᴴ := by
    rw [h₂]; simp only [Matrix.mul_assoc]
  simp only [U, T]
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp only [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, e₁, e₁', e₂]
  congr 1 <;> abel

omit [DecidableEq d] in
/-- The merge also keeps `T + Tᴴ = T (UᴴU) Tᴴ`. -/
theorem wy_merge_gram' {U₁ : Matrix d m R} {T₁ : Matrix m m R} {U₂ : Matrix d n R}
    {T₂ : Matrix n n R} (h₁ : T₁ + T₁ᴴ = T₁ * (U₁ᴴ * U₁) * T₁ᴴ)
    (h₂ : T₂ + T₂ᴴ = T₂ * (U₂ᴴ * U₂) * T₂ᴴ) :
    let U := fromCols U₁ U₂
    let T := fromBlocks T₁ (-(T₁ * U₁ᴴ * U₂ * T₂)) 0 T₂
    T + Tᴴ = T * (Uᴴ * U) * Tᴴ := by
  intro U T
  have e₁ : T₁ * (U₁ᴴ * (U₁ * T₁ᴴ)) = T₁ + T₁ᴴ := by
    rw [h₁]; simp only [Matrix.mul_assoc]
  have e₂ : T₂ * (U₂ᴴ * (U₂ * T₂ᴴ)) = T₂ + T₂ᴴ := by
    rw [h₂]; simp only [Matrix.mul_assoc]
  have e₂' (X : Matrix n m R) :
      T₂ * (U₂ᴴ * (U₂ * (T₂ᴴ * X))) = T₂ * X + T₂ᴴ * X := by
    rw [← Matrix.add_mul, h₂]; simp only [Matrix.mul_assoc]
  simp only [U, T]
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp only [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, e₁, e₂, e₂']
  congr 1 <;> abel

end Merge

section Sequence

variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]

/-- The matrix with columns `u₁, …, u_r`. -/
def wyU {r : ℕ} (u : Fin r → EuclideanSpace 𝕜 d) : Matrix d (Fin r) 𝕜 :=
  Matrix.of fun i j => u j i

/-- The triangular factor. The recursion appends the column `-β T Uᴴ u_{k+1}` and the diagonal
entry `β_{k+1}`. -/
def wyT : {r : ℕ} → (Fin r → EuclideanSpace 𝕜 d) → (Fin r → 𝕜) → Matrix (Fin r) (Fin r) 𝕜
  | 0, _, _ => 0
  | r + 1, u, β =>
    let T := wyT (fun j : Fin r => u j.castSucc) fun j => β j.castSucc
    let U := wyU fun j : Fin r => u j.castSucc
    reindex finSumFinEquiv finSumFinEquiv <|
      fromBlocks T
        (-β (Fin.last r) • replicateCol (Fin 1) (T *ᵥ (Uᴴ *ᵥ (u (Fin.last r)).ofLp)))
        0 (Matrix.of fun _ _ => β (Fin.last r))

/-- **The recurrence, entry by entry**:
`T_{k+1} = [[T_k, -β_{k+1} T_k U_kᴴ u_{k+1}], [0, β_{k+1}]]`. -/
theorem wyT_succ {r : ℕ} (u : Fin (r + 1) → EuclideanSpace 𝕜 d) (β : Fin (r + 1) → 𝕜) :
    (∀ i j : Fin r, wyT u β i.castSucc j.castSucc
        = wyT (fun j : Fin r => u j.castSucc) (fun j => β j.castSucc) i j) ∧
      (∀ i : Fin r, wyT u β i.castSucc (Fin.last r)
        = -β (Fin.last r) * (wyT (fun j : Fin r => u j.castSucc) (fun j => β j.castSucc) *ᵥ
            ((wyU fun j : Fin r => u j.castSucc)ᴴ *ᵥ (u (Fin.last r)).ofLp)) i) ∧
      (∀ j : Fin r, wyT u β (Fin.last r) j.castSucc = 0) ∧
      wyT u β (Fin.last r) (Fin.last r) = β (Fin.last r) := by
  have hc (i : Fin r) : finSumFinEquiv.symm i.castSucc = (Sum.inl i : Fin r ⊕ Fin 1) :=
    finSumFinEquiv_symm_apply_castAdd i
  have hl : finSumFinEquiv.symm (Fin.last r) = (Sum.inr 0 : Fin r ⊕ Fin 1) :=
    finSumFinEquiv_symm_last
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩ <;>
    simp [wyT, hc, hl]

/-- `T₁ = [β₁]`. -/
theorem wyT_one (u : Fin 1 → EuclideanSpace 𝕜 d) (β : Fin 1 → 𝕜) : wyT u β = !![β 0] := by
  ext i j
  rw [Subsingleton.elim i (Fin.last 0), Subsingleton.elim j (Fin.last 0), (wyT_succ u β).2.2.2]
  rfl

/-- `T` is upper triangular with diagonal `β`. -/
theorem wyT_upper_triangular {r : ℕ} (u : Fin r → EuclideanSpace 𝕜 d) (β : Fin r → 𝕜) :
    (∀ i j, j < i → wyT u β i j = 0) ∧ ∀ i, wyT u β i i = β i := by
  induction r with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨h1, -, h3, h4⟩ := wyT_succ u β
    obtain ⟨i1, i2⟩ := ih (fun j => u j.castSucc) fun j => β j.castSucc
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => intro h; exact absurd h (lt_irrefl _)
        | cast j => intro _; exact h3 j
      | cast i =>
        induction j using Fin.lastCases with
        | last => intro h; exact absurd h (not_lt.mpr (Fin.le_last _))
        | cast j => intro h; rw [h1]; exact i1 i j (Fin.castSucc_lt_castSucc_iff.mp h)
    · induction i using Fin.lastCases with
      | last => exact h4
      | cast i => rw [h1]; exact i2 i

theorem det_wyT {r : ℕ} (u : Fin r → EuclideanSpace 𝕜 d) (β : Fin r → 𝕜) :
    (wyT u β).det = ∏ j, β j := by
  obtain ⟨h1, h2⟩ := wyT_upper_triangular u β
  rw [det_of_isUpperTriangular (fun i j h => h1 i j h)]
  exact Finset.prod_congr rfl fun i _ => h2 i

/-- Recursion for `T` in block form, with the last column written as a `d × 1` matrix. -/
theorem wyT_succ_eq {r : ℕ} (u : Fin (r + 1) → EuclideanSpace 𝕜 d) (β : Fin (r + 1) → 𝕜) :
    wyT u β = (fromBlocks (wyT (fun j : Fin r => u j.castSucc) fun j => β j.castSucc)
      (-(wyT (fun j : Fin r => u j.castSucc) (fun j => β j.castSucc)
        * (wyU fun j : Fin r => u j.castSucc)ᴴ * wyU (fun _ : Fin 1 => u (Fin.last r))
        * wyT (fun _ : Fin 1 => u (Fin.last r)) fun _ => β (Fin.last r)))
      0 (wyT (fun _ : Fin 1 => u (Fin.last r)) fun _ => β (Fin.last r))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  conv_lhs => rw [wyT]
  rw [reindex_apply]
  congr 2
  · rw [wyT_one]
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one]
    change -β (Fin.last r) * (wyT (fun j : Fin r => u j.castSucc) (fun j => β j.castSucc) *ᵥ
      ((wyU fun j : Fin r => u j.castSucc)ᴴ *ᵥ (u (Fin.last r)).ofLp)) i = _
    rw [mulVec_mulVec, neg_mul, mul_comm]
    rfl
  · rw [wyT_one]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl

omit [RCLike 𝕜] [Fintype d] in
theorem wyU_succ_eq {r : ℕ} (u : Fin (r + 1) → EuclideanSpace 𝕜 d) :
    wyU u = (fromCols (wyU fun j : Fin r => u j.castSucc)
      (wyU fun _ : Fin 1 => u (Fin.last r))).submatrix id finSumFinEquiv.symm := by
  ext i j
  induction j using Fin.lastCases with
  | last => rw [submatrix_apply, finSumFinEquiv_symm_last]; rfl
  | cast j =>
    rw [submatrix_apply, show finSumFinEquiv.symm j.castSucc = (Sum.inl j : Fin r ⊕ Fin 1) from
      finSumFinEquiv_symm_apply_castAdd j]
    rfl

variable [DecidableEq d]

/-- The ordered product `H(u₁, β₁) ⋯ H(u_r, β_r)`, first factor leftmost. -/
def wyProd {r : ℕ} (u : Fin r → EuclideanSpace 𝕜 d) (β : Fin r → 𝕜) : Matrix d d 𝕜 :=
  (List.ofFn fun j => householder (u j) (β j)).prod

theorem wyProd_succ {r : ℕ} (u : Fin (r + 1) → EuclideanSpace 𝕜 d) (β : Fin (r + 1) → 𝕜) :
    wyProd u β = wyProd (fun j : Fin r => u j.castSucc) (fun j => β j.castSucc)
      * householder (u (Fin.last r)) (β (Fin.last r)) := by
  rw [wyProd, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  rfl

theorem householder_eq_wy (u : EuclideanSpace 𝕜 d) (β : 𝕜) :
    householder u β
      = 1 - wyU (fun _ : Fin 1 => u) * wyT (fun _ : Fin 1 => u) (fun _ => β)
          * (wyU fun _ : Fin 1 => u)ᴴ := by
  rw [wyT_one]
  ext i j
  simp [householder, wyU, vecMulVec_apply, Matrix.mul_apply]
  ring

/-- **Compact WY representation** of an arbitrary finite ordered product, with no condition on
the vectors or scalars. -/
theorem householder_product_wy {r : ℕ} (u : Fin r → EuclideanSpace 𝕜 d) (β : Fin r → 𝕜) :
    wyProd u β = 1 - wyU u * wyT u β * (wyU u)ᴴ := by
  induction r with
  | zero => ext i j; simp [wyProd]
  | succ r ih =>
    rw [wyProd_succ, ih, householder_eq_wy, wy_merge, wyT_succ_eq u β, wyU_succ_eq u,
      conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

/-- If every factor is unitary, so is the product. -/
theorem wyProd_mem_unitaryGroup {r : ℕ} {u : Fin r → EuclideanSpace 𝕜 d} {β : Fin r → 𝕜}
    (h : ∀ j, householder (u j) (β j) ∈ unitaryGroup d 𝕜) : wyProd u β ∈ unitaryGroup d 𝕜 := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hM
  exact h j

omit [DecidableEq d] in
/-- The identity for `T` needs only the scalar condition on each pair `(uⱼ, βⱼ)`. -/
theorem wyT_add_conjTranspose {r : ℕ} {u : Fin r → EuclideanSpace 𝕜 d} {β : Fin r → 𝕜}
    (h : ∀ j, β j + conj (β j) = ((‖β j‖ ^ 2 * ‖u j‖ ^ 2 : ℝ) : 𝕜)) :
    wyT u β + (wyT u β)ᴴ = (wyT u β)ᴴ * ((wyU u)ᴴ * wyU u) * wyT u β ∧
      wyT u β + (wyT u β)ᴴ = wyT u β * ((wyU u)ᴴ * wyU u) * (wyT u β)ᴴ := by
  classical
  have one (v : EuclideanSpace 𝕜 d) (b : 𝕜)
      (hb : b + conj b = ((‖b‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : 𝕜)) :
      (wyT (fun _ : Fin 1 => v) (fun _ => b) + (wyT (fun _ : Fin 1 => v) fun _ => b)ᴴ
        = (wyT (fun _ : Fin 1 => v) fun _ => b)ᴴ
          * ((wyU fun _ : Fin 1 => v)ᴴ * wyU fun _ : Fin 1 => v)
          * wyT (fun _ : Fin 1 => v) fun _ => b) ∧
      (wyT (fun _ : Fin 1 => v) (fun _ => b) + (wyT (fun _ : Fin 1 => v) fun _ => b)ᴴ
        = (wyT (fun _ : Fin 1 => v) fun _ => b)
          * ((wyU fun _ : Fin 1 => v)ᴴ * wyU fun _ : Fin 1 => v)
          * (wyT (fun _ : Fin 1 => v) fun _ => b)ᴴ) := by
    have hn : ∑ i, conj (v i) * v i = ((‖v‖ ^ 2 : ℝ) : 𝕜) := star_dotProduct_self_eq v
    have hb2 : conj b * b = ((‖b‖ ^ 2 : ℝ) : 𝕜) := by rw [RCLike.conj_mul]; push_cast; rfl
    rw [RCLike.ofReal_mul, ← hb2] at hb
    rw [wyT_one]
    constructor <;>
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [Matrix.add_apply, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_one,
        wyU, Matrix.of_apply, RCLike.star_def, hn, cons_val', cons_val_fin_one]
      rw [hb]
      ring
  induction r with
  | zero => exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ r ih =>
    obtain ⟨i1, i2⟩ := ih fun j => h j.castSucc
    obtain ⟨o1, o2⟩ := one _ _ (h (Fin.last r))
    have m1 := wy_merge_gram i1 o1
    have m2 := wy_merge_gram' i2 o2
    dsimp only at m1 m2
    rw [wyT_succ_eq u β, wyU_succ_eq u, conjTranspose_submatrix, conjTranspose_submatrix]
    have hid : ∀ (A : Matrix (Fin r ⊕ Fin 1) d 𝕜) (B : Matrix d (Fin r ⊕ Fin 1) 𝕜),
        A.submatrix finSumFinEquiv.symm id * B.submatrix id finSumFinEquiv.symm
          = (A * B).submatrix (finSumFinEquiv.symm : Fin (r + 1) → _) finSumFinEquiv.symm :=
      fun A B => by ext; simp [Matrix.mul_apply]
    rw [hid, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv]
    exact ⟨congrArg (fun M => M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) m1,
      congrArg (fun M => M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) m2⟩

/-- **Compact WY orthogonality identity.** If all `uⱼ ≠ 0` and every factor is unitary, then the
product is unitary and `T + Tᴴ = Tᴴ (UᴴU) T`, and also `= T (UᴴU) Tᴴ`. -/
theorem householder_wy_orthogonality {r : ℕ} {u : Fin r → EuclideanSpace 𝕜 d} {β : Fin r → 𝕜}
    (hu : ∀ j, u j ≠ 0) (h : ∀ j, householder (u j) (β j) ∈ unitaryGroup d 𝕜) :
    wyProd u β ∈ unitaryGroup d 𝕜 ∧
      wyT u β + (wyT u β)ᴴ = (wyT u β)ᴴ * ((wyU u)ᴴ * wyU u) * wyT u β ∧
      wyT u β + (wyT u β)ᴴ = wyT u β * ((wyU u)ᴴ * wyU u) * (wyT u β)ᴴ :=
  ⟨wyProd_mem_unitaryGroup h,
    wyT_add_conjTranspose fun j => (householder_mem_unitaryGroup_iff (hu j) _).mp (h j)⟩

/-- Inverse form, for nonzero scalars: `T⁻¹ + T⁻ᴴ = UᴴU`. -/
theorem householder_wy_inverse_identity {r : ℕ} {u : Fin r → EuclideanSpace 𝕜 d}
    {β : Fin r → 𝕜} (hu : ∀ j, u j ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (h : ∀ j, householder (u j) (β j) ∈ unitaryGroup d 𝕜) :
    (wyT u β)⁻¹ + ((wyT u β)⁻¹)ᴴ = (wyU u)ᴴ * wyU u := by
  have hT : IsUnit (wyT u β).det := by
    rw [det_wyT, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hβ j
  have hT' : IsUnit (wyT u β)ᴴ.det := by rw [det_conjTranspose]; exact hT.star
  have key := (householder_wy_orthogonality hu h).2.1
  calc (wyT u β)⁻¹ + ((wyT u β)⁻¹)ᴴ
      = ((wyT u β)ᴴ)⁻¹ * (wyT u β + (wyT u β)ᴴ) * (wyT u β)⁻¹ := by
        rw [Matrix.mul_add, Matrix.add_mul, nonsing_inv_mul _ hT', Matrix.mul_assoc,
          mul_nonsing_inv _ hT, Matrix.mul_one, Matrix.one_mul, conjTranspose_nonsing_inv,
          add_comm]
    _ = (wyU u)ᴴ * wyU u := by
        rw [key, Matrix.mul_assoc ((wyT u β)ᴴ), nonsing_inv_mul_cancel_left _ _ hT',
          mul_nonsing_inv_cancel_right _ _ hT]

/-- The hypothesis `uⱼ ≠ 0` cannot be dropped: with `u₁ = 0`, `β₁ = 1` the only factor is `1`,
which is unitary, but `T + Tᴴ = [2]` and `Tᴴ (UᴴU) T = [0]`. -/
theorem wy_orthogonality_fails_at_zero :
    let u : Fin 1 → EuclideanSpace 𝕜 d := fun _ => 0
    let β : Fin 1 → 𝕜 := fun _ => 1
    (∀ j, householder (u j) (β j) ∈ unitaryGroup d 𝕜) ∧
      wyT u β + (wyT u β)ᴴ ≠ (wyT u β)ᴴ * ((wyU u)ᴴ * wyU u) * wyT u β := by
  intro u β
  refine ⟨fun j => ?_, fun h => ?_⟩
  · simp only [u, householder_zero_vector]
    exact one_mem _
  · have h0 := congrFun (congrFun h 0) 0
    simp [u, β, wyT_one, wyU, Matrix.mul_apply] at h0

end Sequence

end HouseholderEscapement
