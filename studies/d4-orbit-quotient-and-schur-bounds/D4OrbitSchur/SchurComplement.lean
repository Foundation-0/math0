import D4OrbitSchur.Characters

/-!
# Schur complements and Woodbury updates of equivariant block matrices

Everything here is for arbitrary finite index types. The determinant of an equivariant block
matrix factors over irreducible labels, and the reduced block of the Schur complement is the Schur
complement of the reduced blocks.
-/

namespace D4OrbitSchur

open Matrix
open scoped ComplexOrder

section Equivariance

variable {K G m n : Type*} [Field K] [Group G] [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n] {ρ₁ : G →* Matrix m m K} {ρ₂ : G →* Matrix n n K}
  {A : Matrix m m K} {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}

/-- A block matrix commutes with a split action iff its four blocks are intertwiners. -/
theorem commute_fromBlocks_iff :
    (∀ g, fromBlocks (ρ₁ g) 0 0 (ρ₂ g) * fromBlocks A B C D =
      fromBlocks A B C D * fromBlocks (ρ₁ g) 0 0 (ρ₂ g)) ↔
    Intertwines ρ₁ ρ₁ A ∧ Intertwines ρ₁ ρ₂ B ∧ Intertwines ρ₂ ρ₁ C ∧ Intertwines ρ₂ ρ₂ D := by
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    fromBlocks_inj, Intertwines, forall_and]

/-- **The Schur complement of an equivariant block matrix is equivariant.** -/
theorem schur_equivariant (hu : IsUnit A.det)
    (h : ∀ g, fromBlocks (ρ₁ g) 0 0 (ρ₂ g) * fromBlocks A B C D =
      fromBlocks A B C D * fromBlocks (ρ₁ g) 0 0 (ρ₂ g)) (g : G) :
    ρ₂ g * (D - C * A⁻¹ * B) = (D - C * A⁻¹ * B) * ρ₂ g := by
  obtain ⟨hA, hB, hC, hD⟩ := commute_fromBlocks_iff.1 h
  exact hD.sub ((hC.mul (hA.inv hu)).mul hB) g

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {S : UnitSystem K G ι d}
  (α : S.Adapted ρ₁) (β : S.Adapted ρ₂)

/-- The reduced block of the Schur complement is the Schur complement of the reduced blocks. -/
theorem block_schur (hu : IsUnit A.det) (hA : Intertwines ρ₁ ρ₁ A) (hC : Intertwines ρ₂ ρ₁ C)
    (i : ι) :
    β.block β (D - C * A⁻¹ * B) i =
      β.block β D i - β.block α C i * (α.block α A i)⁻¹ * α.block β B i := by
  rw [β.block_sub, β.block_mul α β (hC.mul (hA.inv hu)), β.block_mul α α hC, α.block_inv hA hu]

/-- **Determinant factorization of an equivariant block matrix** through its Schur complement:
`det M = det A · det S = ∏ det(Aᵢ)^{dᵢ} · ∏ det(Sᵢ)^{dᵢ}`. Only invertibility of `A` is needed. -/
theorem det_schur_isotypic (hu : IsUnit A.det)
    (h : ∀ g, fromBlocks (ρ₁ g) 0 0 (ρ₂ g) * fromBlocks A B C D =
      fromBlocks A B C D * fromBlocks (ρ₁ g) 0 0 (ρ₂ g)) :
    (fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det ∧
    A.det * (D - C * A⁻¹ * B).det =
      ∏ i, (α.block α A i).det ^ d i * (β.block β (D - C * A⁻¹ * B) i).det ^ d i := by
  obtain ⟨hA, _, _, _⟩ := commute_fromBlocks_iff.1 h
  constructor
  · let _ := A.invertibleOfIsUnitDet hu
    rw [Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  · rw [Finset.prod_mul_distrib, ← α.det_eq_prod hA, ← β.det_eq_prod (schur_equivariant hu h)]

/-- **Equivariant Woodbury identity.** For an equivariant update `A + U C V` the Woodbury formula
holds, the inverse is equivariant, and both the inverse and the determinant reduce label by
label. -/
theorem woodbury_isotypic {U : Matrix m n K} {C : Matrix n n K} {V : Matrix n m K}
    (hA : Intertwines ρ₁ ρ₁ A) (hU : Intertwines ρ₁ ρ₂ U) (hC : Intertwines ρ₂ ρ₂ C)
    (hV : Intertwines ρ₂ ρ₁ V) (uA : IsUnit A) (uC : IsUnit C)
    (uW : IsUnit (C⁻¹ + V * A⁻¹ * U)) :
    (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ ∧
    Intertwines ρ₁ ρ₁ (A + U * C * V)⁻¹ ∧
    (∀ i, α.block α (A + U * C * V)⁻¹ i =
      (α.block α A i + α.block β U i * β.block β C i * β.block α V i)⁻¹) ∧
    (A + U * C * V).det = ∏ i, ((α.block α A i).det * (β.block β C i).det *
      (β.block β (C⁻¹ + V * A⁻¹ * U) i).det) ^ d i := by
  have hAd := (Matrix.isUnit_iff_isUnit_det A).1 uA
  have hCd := (Matrix.isUnit_iff_isUnit_det C).1 uC
  have hWd := (Matrix.isUnit_iff_isUnit_det _).1 uW
  have hsum : Intertwines ρ₁ ρ₁ (A + U * C * V) := hA.add ((hU.mul hC).mul hV)
  have hW : Intertwines ρ₂ ρ₂ (C⁻¹ + V * A⁻¹ * U) :=
    (hC.inv hCd).add ((hV.mul (hA.inv hAd)).mul hU)
  have hdet : (A + U * C * V).det = A.det * C.det * (C⁻¹ + V * A⁻¹ * U).det := by
    rw [Matrix.det_add_mul _ _ hAd, mul_assoc, ← Matrix.det_mul C, Matrix.mul_add,
      mul_nonsing_inv C hCd]
    rw [← Matrix.mul_assoc, Matrix.det_one_add_mul_comm]
  have hud : IsUnit (A + U * C * V).det := by
    rw [hdet]
    exact (hAd.mul hCd).mul hWd
  refine ⟨Matrix.add_mul_mul_inv_eq_sub _ _ _ _ uA uC uW, hsum.inv hud, fun i => ?_, ?_⟩
  · rw [α.block_inv hsum hud, α.block_add, α.block_mul β α (hU.mul hC),
      α.block_mul β β hU]
  · rw [hdet, α.det_eq_prod hA, β.det_eq_prod hC, β.det_eq_prod hW]
    simp only [mul_pow, Finset.prod_mul_distrib]

end Equivariance

section PosDef

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Both the pivot block and the Schur complement of a positive definite matrix are positive
definite. -/
theorem posDef_pivot_and_schur {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜}
    (h : (fromBlocks A B Bᴴ D).PosDef) : A.PosDef ∧ (D - Bᴴ * A⁻¹ * B).PosDef := by
  have hA : A.PosDef := by
    exact h.submatrix (e := (Sum.inl : m → m ⊕ n)) Sum.inl_injective
  let _ := A.invertibleOfIsUnitDet ((Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit)
  have h1 : (D - Bᴴ * A⁻¹ * B).PosSemidef := (Matrix.PosDef.fromBlocks₁₁ B D hA).1 h.posSemidef
  refine ⟨hA, h1.posDef_iff_det_ne_zero.2 fun h0 => ?_⟩
  have h2 := h.det_pos.ne'
  rw [Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv, h0, mul_zero] at h2
  exact h2 rfl

end PosDef

/-- **Schur factorization for every finite group (over `ℂ`).** There is one finite list of
irreducible, pairwise inequivalent matrix representations of `G` such that for *all* finite index
types, *all* representations on the two blocks, and *all* equivariant positive definite
`M = [[A, B], [Bᴴ, D]]`, the Schur complement is equivariant and positive definite and
`det M = det A · det S = ∏ det(A_χ)^{d_χ} det(S_χ)^{d_χ}`, where `A_χ`, `S_χ` are the blocks of
size (multiplicity of `χ`) of an exact simultaneous block-diagonalization. -/
theorem schur_factorization_finite_group (G : Type*) [Group G] [Finite G] :
    ∃ (r : ℕ) (d : Fin r → ℕ) (S : UnitSystem ℂ G (Fin r) d),
      ∀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        (ρ₁ : G →* Matrix m m ℂ) (ρ₂ : G →* Matrix n n ℂ),
      ∃ (α : S.Adapted ρ₁) (β : S.Adapted ρ₂),
      ∀ (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ),
        (fromBlocks A B Bᴴ D).PosDef →
        (∀ g, fromBlocks (ρ₁ g) 0 0 (ρ₂ g) * fromBlocks A B Bᴴ D =
          fromBlocks A B Bᴴ D * fromBlocks (ρ₁ g) 0 0 (ρ₂ g)) →
        (D - Bᴴ * A⁻¹ * B).PosDef ∧
        (∀ g, ρ₂ g * (D - Bᴴ * A⁻¹ * B) = (D - Bᴴ * A⁻¹ * B) * ρ₂ g) ∧
        (fromBlocks A B Bᴴ D).det = A.det * (D - Bᴴ * A⁻¹ * B).det ∧
        A.det * (D - Bᴴ * A⁻¹ * B).det =
          ∏ i, (α.block α A i).det ^ d i * (β.block β (D - Bᴴ * A⁻¹ * B) i).det ^ d i ∧
        ∀ i, β.block β (D - Bᴴ * A⁻¹ * B) i =
          β.block β D i - β.block α Bᴴ i * (α.block α A i)⁻¹ * α.block β B i := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨r, d, ⟨S⟩⟩ := exists_unitSystem ℂ G
  refine ⟨r, d, S, fun ρ₁ ρ₂ => ?_⟩
  obtain ⟨α⟩ := S.exists_adapted ρ₁
  obtain ⟨β⟩ := S.exists_adapted ρ₂
  refine ⟨α, β, fun A B D hM hc => ?_⟩
  obtain ⟨hA, hS⟩ := posDef_pivot_and_schur hM
  have hu := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  obtain ⟨iA, _, iC, _⟩ := commute_fromBlocks_iff.1 hc
  exact ⟨hS, schur_equivariant hu hc, (det_schur_isotypic α β hu hc).1,
    (det_schur_isotypic α β hu hc).2, block_schur α β hu iA iC⟩

/-- **Schur factorization for `D₄` over `ℝ`**, in every dimension, with the five explicit labels
`A₁, A₂, B₁, B₂` (exponent `1`) and `E` (exponent `2`). -/
theorem schur_factorization_D4 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (ρ₁ : D4 →* Matrix m m ℝ) (ρ₂ : D4 →* Matrix n n ℝ) :
    ∃ (α : (d4Units ℝ).Adapted ρ₁) (β : (d4Units ℝ).Adapted ρ₂),
      ∀ (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ),
        (fromBlocks A B Bᵀ D).PosDef →
        (∀ g, fromBlocks (ρ₁ g) 0 0 (ρ₂ g) * fromBlocks A B Bᵀ D =
          fromBlocks A B Bᵀ D * fromBlocks (ρ₁ g) 0 0 (ρ₂ g)) →
        (D - Bᵀ * A⁻¹ * B).PosDef ∧
        (∀ g, ρ₂ g * (D - Bᵀ * A⁻¹ * B) = (D - Bᵀ * A⁻¹ * B) * ρ₂ g) ∧
        (fromBlocks A B Bᵀ D).det = A.det * (D - Bᵀ * A⁻¹ * B).det ∧
        A.det * (D - Bᵀ * A⁻¹ * B).det =
          ∏ χ : Irr, (α.block α A χ).det ^ χ.deg *
            (β.block β (D - Bᵀ * A⁻¹ * B) χ).det ^ χ.deg := by
  obtain ⟨α⟩ := (d4Units ℝ).exists_adapted ρ₁
  obtain ⟨β⟩ := (d4Units ℝ).exists_adapted ρ₂
  refine ⟨α, β, fun A B D hM hc => ?_⟩
  rw [← conjTranspose_eq_transpose_of_trivial] at hM hc ⊢
  obtain ⟨hA, hS⟩ := posDef_pivot_and_schur hM
  have hu := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  exact ⟨hS, schur_equivariant hu hc, (det_schur_isotypic α β hu hc).1,
    (det_schur_isotypic α β hu hc).2⟩

end D4OrbitSchur
