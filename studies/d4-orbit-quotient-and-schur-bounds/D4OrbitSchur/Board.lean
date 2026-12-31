import D4OrbitSchur.Characters

/-!
# Isotypic decomposition and exact block-diagonalization on the `8 × 8` board

`K⁶⁴ ≅ 10 A₁ ⊕ 6 A₂ ⊕ 6 B₁ ⊕ 10 B₂ ⊕ 16 E`.
-/

namespace D4OrbitSchur

open Matrix DihedralGroup
open scoped Kronecker

theorem board_char_inner (χ : Irr) :
    ∑ g : D4, irrChar χ g * (fixCount g : ℤ) = 8 * χ.boardMult := by
  revert χ
  decide +kernel

/-- `10 + 6 + 6 + 10 + 2 · 16 = 64`; the largest block has size `16`. -/
theorem board_mult_census :
    ∑ χ : Irr, χ.boardMult * χ.deg = 64 ∧ (∀ χ : Irr, χ.boardMult ≤ 16) := by
  decide +kernel

/-- In the cubic cost model `N³`, five blocks with the `E` block solved twice cost `10624`, and
solved once cost `6528`, against `64³ = 262144`. -/
theorem board_cubic_cost_ratio :
    10 ^ 3 + 6 ^ 3 + 6 ^ 3 + 10 ^ 3 + 2 * 16 ^ 3 = 10624 ∧
    10 ^ 3 + 6 ^ 3 + 6 ^ 3 + 10 ^ 3 + 16 ^ 3 = 6528 ∧
    (24 : ℚ) < 64 ^ 3 / 10624 ∧ (40 : ℚ) < 64 ^ 3 / 6528 := by
  norm_num

section Field

variable (K : Type*) [Field K] [CharZero K]

theorem board_trace_proj (χ : Irr) :
    ((d4Units K).proj (permRep K Grid) χ).trace = χ.deg * χ.boardMult := by
  rw [d4_proj_eq, Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.trace_smul, trace_permRep, card_filter_fixed, smul_eq_mul]
  have h := congrArg (Int.cast : ℤ → K) (board_char_inner χ)
  push_cast at h
  rw [h]
  ring

/-- The multiplicities of the board are forced: `10, 6, 6, 10, 16`. -/
theorem board_mult (α : (d4Units K).Adapted (permRep K Grid)) (χ : Irr) :
    α.mult χ = χ.boardMult := by
  have h := (α.trace_proj χ).symm.trans (board_trace_proj K χ)
  have hd : (χ.deg : K) ≠ 0 := Nat.cast_ne_zero.2 (by cases χ <;> decide)
  exact_mod_cast mul_left_cancel₀ hd h

/-- **Isotypic projectors of the board**: complete, orthogonal, idempotent, commuting with every
equivariant matrix, of ranks `10, 6, 6, 10, 32`. -/
theorem board_projectors :
    (∑ χ, (d4Units K).proj (permRep K Grid) χ = 1) ∧
    (∀ χ, (d4Units K).proj (permRep K Grid) χ * (d4Units K).proj (permRep K Grid) χ =
      (d4Units K).proj (permRep K Grid) χ) ∧
    (∀ χ ψ, χ ≠ ψ →
      (d4Units K).proj (permRep K Grid) χ * (d4Units K).proj (permRep K Grid) ψ = 0) ∧
    (∀ χ, ((d4Units K).proj (permRep K Grid) χ).rank = χ.deg * χ.boardMult) ∧
    (d4Units K).proj (permRep K Grid) .A1 =
      reynolds (permRep K Grid : D4 →* Matrix Grid Grid K) := by
  refine ⟨(d4Units K).sum_proj _, (d4Units K).proj_mul_self _,
    fun χ ψ h => (d4Units K).proj_mul_ne _ h, fun χ => ?_, ?_⟩
  · have h := rank_eq_trace_of_idempotent _ ((d4Units K).proj_mul_self (permRep K Grid) χ)
    rw [board_trace_proj] at h
    exact_mod_cast h
  · rw [d4_proj_eq, reynolds]
    simp only [irrChar, Int.cast_one, one_smul, DihedralGroup.card]
    congr 1
    norm_num [Irr.deg]

/-- **Decomposition of the board** `K⁶⁴ ≅ 10 A₁ ⊕ 6 A₂ ⊕ 6 B₁ ⊕ 10 B₂ ⊕ 16 E` over any field of
characteristic zero (in particular `ℚ`, `ℝ`, `ℂ`), and the simultaneous exact reduction of every
equivariant matrix. -/
theorem board_decomposition :
    ∃ (U : Matrix Grid (Σ χ : Irr, Fin χ.boardMult × Fin χ.deg) K)
      (V : Matrix (Σ χ : Irr, Fin χ.boardMult × Fin χ.deg) Grid K),
      U * V = 1 ∧ V * U = 1 ∧
      (∀ g : D4, V * permRep K Grid g * U = Matrix.blockDiagonal' fun χ : Irr =>
        (1 : Matrix (Fin χ.boardMult) (Fin χ.boardMult) K) ⊗ₖ irrRep K χ g) ∧
      ∀ M : Matrix Grid Grid K, (∀ g : D4, permRep K Grid g * M = M * permRep K Grid g) →
        ∃ B : ∀ χ : Irr, Matrix (Fin χ.boardMult) (Fin χ.boardMult) K,
          V * M * U = Matrix.blockDiagonal' (fun χ : Irr =>
            B χ ⊗ₖ (1 : Matrix (Fin χ.deg) (Fin χ.deg) K)) ∧
          M.det = (B .A1).det * (B .A2).det * (B .B1).det * (B .B2).det * (B .E).det ^ 2 ∧
          M.charpoly = (B .A1).charpoly * (B .A2).charpoly * (B .B1).charpoly *
            (B .B2).charpoly * (B .E).charpoly ^ 2 := by
  obtain ⟨α⟩ := (d4Units K).exists_adapted (permRep K Grid)
  have hm := funext (board_mult K α)
  obtain ⟨m, J, L, h1, h2⟩ := α
  dsimp only at hm
  subst hm
  let α : (d4Units K).Adapted (permRep K Grid) := ⟨_, J, L, h1, h2⟩
  have hprod : ∀ {R : Type _} [CommMonoid R] (f : Irr → R),
      ∏ χ, f χ ^ χ.deg = f .A1 * f .A2 * f .B1 * f .B2 * f .E ^ 2 := by
    intro R _ f
    have : (Finset.univ : Finset Irr) = {.A1, .A2, .B1, .B2, .E} := by decide
    rw [this]
    simp [Irr.deg, mul_assoc]
  refine ⟨α.U, α.V, α.U_mul_V, α.V_mul_U, α.V_mul_rho_mul_U, fun M hM =>
    ⟨α.block α M, α.V_mul_mul_U α hM, ?_, ?_⟩⟩
  · exact (α.det_eq_prod hM).trans (hprod _)
  · exact (α.charpoly_eq_prod hM).trans (hprod _)

/-- **Scope of the `10 × 10` compression.** It is exact on the invariant subspace but does not
determine `M`: the `A₂` projector is a nonzero equivariant matrix whose compression is `0`. The
full operator needs all five blocks of `board_decomposition`. -/
theorem board_compression_not_faithful :
    ∃ M : Matrix Grid Grid K, (∀ g : D4, permRep K Grid g * M = M * permRep K Grid g) ∧ M ≠ 0 ∧
      compress K orbitIdx M = 0 := by
  refine ⟨(d4Units K).proj (permRep K Grid) .A2, d4_proj_equivariant K _ _, fun h0 => ?_, ?_⟩
  · have h := board_trace_proj K .A2
    rw [h0, Matrix.trace_zero] at h
    norm_num [Irr.deg, Irr.boardMult] at h
  · have hG : (Fintype.card D4 : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h1 : reynolds (permRep K Grid : D4 →* Matrix Grid Grid K) * orbitMat K orbitIdx =
        orbitMat K orbitIdx :=
      reynolds_mul_of_invariant _ hG _ (permRep_mul_orbitMat K isOrbitMap_orbitIdx)
    rw [compress, Matrix.mul_assoc, ← h1, ← (board_projectors K).2.2.2.2,
      ← Matrix.mul_assoc ((d4Units K).proj _ _), (d4Units K).proj_mul_ne _ (by decide),
      Matrix.zero_mul, Matrix.mul_zero]

end Field

/-- **Orthogonal block-diagonalization over `ℝ`.** One orthogonal `64 × 64` matrix `W` brings every
`D₄`-equivariant matrix to blocks `10, 6, 6, 10` and two identical copies of a `16 × 16` block.
Symmetric matrices have symmetric blocks, and the spectrum is preserved with multiplicity. -/
theorem board_orthogonal_block_diagonalization :
    ∃ W : Matrix Grid (Σ χ : Irr, Fin χ.boardMult × Fin χ.deg) ℝ,
      W * Wᵀ = 1 ∧ Wᵀ * W = 1 ∧
      ∀ M : Matrix Grid Grid ℝ, (∀ g : D4, permRep ℝ Grid g * M = M * permRep ℝ Grid g) →
        ∃ B : ∀ χ : Irr, Matrix (Fin χ.boardMult) (Fin χ.boardMult) ℝ,
          M = W * Matrix.blockDiagonal' (fun χ : Irr =>
            B χ ⊗ₖ (1 : Matrix (Fin χ.deg) (Fin χ.deg) ℝ)) * Wᵀ ∧
          (M.IsSymm → ∀ χ, (B χ).IsSymm) ∧ (M.PosDef → ∀ χ, (B χ).PosDef) ∧
          M.det = (B .A1).det * (B .A2).det * (B .B1).det * (B .B2).det * (B .E).det ^ 2 ∧
          M.charpoly = (B .A1).charpoly * (B .A2).charpoly * (B .B1).charpoly *
            (B .B2).charpoly * (B .E).charpoly ^ 2 := by
  obtain ⟨α, hα⟩ := d4_exists_orthogonal_adapted (permRep ℝ Grid) fun g => permRep_transpose ℝ g
  have hV := d4_V_eq_transpose (permRep ℝ Grid) (fun g => permRep_transpose ℝ g) α hα
  have hm := funext (board_mult ℝ α)
  obtain ⟨m, J, L, h1, h2⟩ := α
  dsimp only at hm
  subst hm
  let α : (d4Units ℝ).Adapted (permRep ℝ Grid) := ⟨_, J, L, h1, h2⟩
  have hprod : ∀ {R : Type _} [CommMonoid R] (f : Irr → R),
      ∏ χ, f χ ^ χ.deg = f .A1 * f .A2 * f .B1 * f .B2 * f .E ^ 2 := by
    intro R _ f
    have : (Finset.univ : Finset Irr) = {.A1, .A2, .B1, .B2, .E} := by decide
    rw [this]
    simp [Irr.deg, mul_assoc]
  have hUV := α.U_mul_V
  have hVU := α.V_mul_U
  refine ⟨α.U, ?_, ?_, fun M hM => ⟨α.block α M, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hV]; exact hUV
  · rw [← hV]; exact hVU
  · rw [← hV, ← α.V_mul_mul_U α hM]
    calc M = (α.U * α.V) * M * (α.U * α.V) := by rw [hUV, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]; rfl
  · intro hs χ
    change (L χ * M * J χ)ᵀ = L χ * M * J χ
    have hL : L χ = (J χ)ᵀ := hα χ
    rw [hL, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
      Matrix.mul_assoc]
  · intro hp χ
    change (L χ * M * J χ).PosDef
    have hL : L χ = (J χ)ᵀ := hα χ
    have hinj : Function.Injective (J χ).mulVec := fun v w hvw => by
      have := congrArg (L χ *ᵥ ·) hvw
      simpa only [Matrix.mulVec_mulVec, h2 χ, Matrix.one_mulVec] using this
    rw [hL, ← conjTranspose_eq_transpose_of_trivial]
    exact hp.conjTranspose_mul_mul_same hinj
  · exact (α.det_eq_prod hM).trans (hprod _)
  · exact (α.charpoly_eq_prod hM).trans (hprod _)

end D4OrbitSchur
