import D4OrbitSchur.Reynolds

/-!
# The five irreducible characters of `D₄` and the exact isotypic decomposition of the board
-/

namespace D4OrbitSchur

open Matrix DihedralGroup
open scoped Kronecker

/-- Labels of the irreducible representations of `D₄`. -/
inductive Irr | A1 | A2 | B1 | B2 | E
  deriving DecidableEq

instance : Fintype Irr where
  elems := {.A1, .A2, .B1, .B2, .E}
  complete := by rintro (_ | _ | _ | _ | _) <;> decide

/-- Degrees. -/
def Irr.deg : Irr → ℕ
  | A1 | A2 | B1 | B2 => 1
  | E => 2

/-- Multiplicities on the `8 × 8` board. -/
def Irr.boardMult : Irr → ℕ
  | A1 => 10 | A2 => 6 | B1 => 6 | B2 => 10 | E => 16

/-- Integral matrices of the irreducible representations. For degree one, `r ↦ a`, `sr 0 ↦ b` with
`(a, b) = (1,1), (1,-1), (-1,1), (-1,-1)`; `E` is the symmetry group of the square in `ℤ²`. -/
def irrMat : ∀ χ : Irr, D4 → Matrix (Fin χ.deg) (Fin χ.deg) ℤ
  | .A1, _ => 1
  | .A2, r _ => 1
  | .A2, sr _ => -1
  | .B1, r k => (-1) ^ k.val
  | .B1, sr k => (-1) ^ k.val
  | .B2, r k => (-1) ^ k.val
  | .B2, sr k => -(-1) ^ k.val
  | .E, r k => !![0, -1; 1, 0] ^ k.val
  | .E, sr k => !![1, 0; 0, -1] * !![0, -1; 1, 0] ^ k.val

/-- The irreducible representations as homomorphisms over `ℤ`. -/
def irrRepZ (χ : Irr) : D4 →* Matrix (Fin χ.deg) (Fin χ.deg) ℤ where
  toFun := irrMat χ
  map_one' := by cases χ <;> decide +kernel
  map_mul' := by cases χ <;> decide +kernel

/-- The irreducible representations over any field. -/
def irrRep (K : Type*) [Field K] (χ : Irr) : D4 →* Matrix (Fin χ.deg) (Fin χ.deg) K :=
  ((Int.castRingHom K).mapMatrix (m := Fin χ.deg)).toMonoidHom.comp (irrRepZ χ)

theorem irrRep_apply (K : Type*) [Field K] (χ : Irr) (g : D4) (a b : Fin χ.deg) :
    irrRep K χ g a b = (irrRepZ χ g a b : K) := rfl

/-- The character table. Columns: `1`, `r²`, `{r, r³}`, axis mirrors, diagonal mirrors. -/
def irrChar : Irr → D4 → ℤ
  | .A1, _ => 1
  | .A2, r _ => 1
  | .A2, sr _ => -1
  | .B1, r k => if k = 0 ∨ k = 2 then 1 else -1
  | .B1, sr k => if k = 0 ∨ k = 2 then 1 else -1
  | .B2, r k => if k = 0 ∨ k = 2 then 1 else -1
  | .B2, sr k => if k = 0 ∨ k = 2 then -1 else 1
  | .E, r k => if k = 0 then 2 else if k = 2 then -2 else 0
  | .E, sr _ => 0

/-- The table is the table of traces. -/
theorem trace_irrRepZ (χ : Irr) (g : D4) : (irrRepZ χ g).trace = irrChar χ g := by
  revert g
  cases χ <;> decide +kernel

/-- Characters are real class functions. -/
theorem irrChar_conj (χ : Irr) (g h : D4) :
    irrChar χ (h * g * h⁻¹) = irrChar χ g ∧ irrChar χ g⁻¹ = irrChar χ g := by
  revert χ g h
  decide +kernel

/-- **Row orthogonality** `⟨χ, ψ⟩ = δ`. -/
theorem char_row_orthogonality (χ ψ : Irr) :
    ∑ g : D4, irrChar χ g * irrChar ψ g = if χ = ψ then 8 else 0 := by
  revert χ ψ
  decide +kernel

/-- **Column orthogonality** `∑_χ χ(g) χ(h) = |C(g)|` if `g ~ h`, else `0`. -/
theorem char_column_orthogonality (g h : D4) :
    ∑ χ : Irr, irrChar χ g * irrChar χ h =
      if (∃ k, k * g * k⁻¹ = h) then
        ((Finset.univ.filter fun k : D4 => k * g = g * k).card : ℤ) else 0 := by
  revert g h
  decide +kernel

/-- Five conjugacy classes, five characters, `1 + 1 + 1 + 1 + 4 = 8`. -/
theorem irr_census :
    Fintype.card (ConjClasses D4) = 5 ∧ Fintype.card Irr = 5 ∧
    ∑ χ : Irr, χ.deg ^ 2 = Fintype.card D4 := by
  decide +kernel

theorem orth_same_int (χ : Irr) (a b c c' : Fin χ.deg) :
    (χ.deg : ℤ) * ∑ g : D4, irrRepZ χ g⁻¹ a b * irrRepZ χ g c c' =
      if a = c' ∧ b = c then 8 else 0 := by
  revert a b c c'
  cases χ <;> decide +kernel

theorem orth_ne_int (χ ψ : Irr) (h : χ ≠ ψ) (a b : Fin χ.deg) (c c' : Fin ψ.deg) :
    ∑ g : D4, irrRepZ χ g⁻¹ a b * irrRepZ ψ g c c' = 0 := by
  revert a b c c'
  cases χ <;> cases ψ <;> first | exact absurd rfl h | decide +kernel

theorem complete_int (g : D4) :
    ∑ χ : Irr, (χ.deg : ℤ) * (irrRepZ χ g).trace = if g = 1 then 8 else 0 := by
  revert g
  decide +kernel

theorem trace_irrRep (K : Type*) [Field K] (χ : Irr) (g : D4) :
    (irrRep K χ g).trace = (irrChar χ g : K) := by
  rw [← trace_irrRepZ]
  simp [Matrix.trace, irrRep_apply]

section Units

variable (K : Type*) [Field K] [CharZero K]

/-- The explicit system of matrix units of `K[D₄]`. -/
noncomputable def d4Units : UnitSystem K D4 Irr Irr.deg :=
  UnitSystem.ofOrthogonality Irr.deg (irrRep K) (fun χ => ⟨by cases χ <;> decide⟩)
    (by simp [DihedralGroup.card])
    (fun χ a b c c' => by
      have h := congrArg (Int.cast : ℤ → K) (orth_same_int χ a b c c')
      push_cast at h
      simp only [irrRep_apply, DihedralGroup.card]
      rw [div_mul_eq_mul_div, h]
      split_ifs <;> norm_num)
    (fun χ ψ hne a b c c' => by
      have h := congrArg (Int.cast : ℤ → K) (orth_ne_int χ ψ hne a b c c')
      push_cast at h
      simpa only [irrRep_apply] using h)
    (fun g => by
      have h := congrArg (Int.cast : ℤ → K) (complete_int g)
      push_cast at h
      simp only [trace_irrRep, ← trace_irrRepZ, DihedralGroup.card]
      rw [h]
      norm_num)

/-- The representations are irreducible, with scalar commutant, and pairwise inequivalent. -/
theorem irr_irreducible :
    (∀ χ (W : Submodule K (Fin χ.deg → K)),
      (∀ g, ∀ w ∈ W, irrRep K χ g *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ χ (T : Matrix (Fin χ.deg) (Fin χ.deg) K),
      (∀ g, irrRep K χ g * T = T * irrRep K χ g) → ∃ c, T = Matrix.scalar _ c) ∧
    (∀ χ ψ, χ ≠ ψ → ∀ T : Matrix (Fin χ.deg) (Fin ψ.deg) K,
      (∀ g, irrRep K χ g * T = T * irrRep K ψ g) → T = 0) :=
  ⟨(d4Units K).irreducible, (d4Units K).schur_scalar, (d4Units K).schur_zero⟩

variable {n : Type*} [Fintype n] [DecidableEq n] (ρ : D4 →* Matrix n n K)

theorem d4_E_eq (χ : Irr) (a b : Fin χ.deg) :
    (d4Units K).E ρ χ a b = ((χ.deg : K) / 8) • ∑ g, irrRep K χ g⁻¹ b a • ρ g := by
  have h8 : ((Fintype.card D4 : ℕ) : K) = 8 := by simp [DihedralGroup.card]
  rw [← h8]
  change hat ρ (((χ.deg : K) / Fintype.card D4) •
    ∑ g, irrRep K χ g⁻¹ b a • MonoidAlgebra.of K D4 g) = _
  simp only [map_smul, map_sum, hat_of]

/-- Character formula for the isotypic projectors: `P_χ = (deg χ / 8) ∑ χ(g) ρ(g)`. -/
theorem d4_proj_eq (χ : Irr) :
    (d4Units K).proj ρ χ = ((χ.deg : K) / 8) • ∑ g, (irrChar χ g : K) • ρ g := by
  simp only [UnitSystem.proj, d4_E_eq, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [← (irrChar_conj χ g 1).2, ← trace_irrRep]
  rfl

/-- The isotypic projectors commute with the group action. -/
theorem d4_proj_equivariant (χ : Irr) (g : D4) :
    ρ g * (d4Units K).proj ρ χ = (d4Units K).proj ρ χ * ρ g := by
  rw [d4_proj_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun k => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← map_mul, ← map_mul]
  simp [(irrChar_conj χ k g).1]

end Units

/-! ### Orthogonal adapted bases over `ℝ` -/

section Orthogonal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rank of an idempotent is its trace. -/
theorem rank_eq_trace_of_idempotent {K : Type*} [Field K] (P : Matrix n n K) (hP : P * P = P) :
    (P.rank : K) = P.trace := by
  obtain ⟨r, J, L, h1, h2⟩ := UnitSystem.exists_rank_factorization P hP
  have hle : P.rank ≤ r := by
    rw [← h1]
    exact (Matrix.rank_mul_le_left J L).trans ((Matrix.rank_le_card_width J).trans (by simp))
  have hge : r ≤ P.rank := by
    have h3 : L * P * J = 1 := by
      rw [← h1, ← Matrix.mul_assoc, h2, Matrix.one_mul, h2]
    have h4 : (L * P * J).rank ≤ P.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    rwa [h3, Matrix.rank_one, Fintype.card_fin] at h4
  rw [le_antisymm hle hge, ← h1, Matrix.trace_mul_comm, h2, Matrix.trace_one, Fintype.card_fin]

/-- A symmetric idempotent is `J Jᵀ` with orthonormal columns. -/
theorem exists_orthonormal_factorization (P : Matrix n n ℝ) (hP : P * P = P) (hs : Pᵀ = P) :
    ∃ (r : ℕ) (J : Matrix n (Fin r) ℝ), J * Jᵀ = P ∧ Jᵀ * J = 1 := by
  let W : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.range (Matrix.toEuclideanLin P)
  let b := stdOrthonormalBasis ℝ W
  let J : Matrix n (Fin (Module.finrank ℝ W)) ℝ := Matrix.of fun x k => (b k : EuclideanSpace ℝ n) x
  have h1 : Jᵀ * J = 1 := by
    ext k l
    have h := orthonormal_iff_ite.1 b.orthonormal k l
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, Matrix.one_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun x _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 : P * J = J := by
    ext x k
    obtain ⟨w, hw⟩ := (b k).2
    have h3 : Matrix.toEuclideanLin P (b k : EuclideanSpace ℝ n) = b k := by
      rw [← hw]
      apply (WithLp.ofLp_injective 2)
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hP]
    have h4 := congrArg (fun v : EuclideanSpace ℝ n => v x) h3
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, J] using h4
  have h3 : J * Jᵀ * P = P := by
    ext x y
    let v : W := ⟨Matrix.toEuclideanLin P (WithLp.toLp 2 (Pi.single y 1)), ⟨_, rfl⟩⟩
    have hv : ∀ z, (v : EuclideanSpace ℝ n) z = P z y := fun z => by
      simp [v, Matrix.toLpLin_apply]
    have h5 : ∀ k, b.repr v k = (Jᵀ * P) k y := fun k => by
      rw [b.repr_apply_apply, Submodule.coe_inner, PiLp.inner_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hv, RCLike.inner_apply, conj_trivial, mul_comm]
      rfl
    have h4 : ∑ k, b.repr v k • (b k : EuclideanSpace ℝ n) = v := by
      have := congrArg (Subtype.val : W → EuclideanSpace ℝ n) (b.sum_repr v)
      rwa [Submodule.coe_sum] at this
    have h6 := congrArg (fun u : EuclideanSpace ℝ n => u x) h4
    simp only [hv, WithLp.ofLp_sum, Finset.sum_apply] at h6
    rw [← h6, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h5, PiLp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have h4 : Jᵀ * P = Jᵀ := by rw [← hs, ← Matrix.transpose_mul, h2]
  exact ⟨_, J, by rw [← h3, Matrix.mul_assoc, h4], h1⟩

theorem irrRepZ_transpose (χ : Irr) (g : D4) : (irrRepZ χ g)ᵀ = irrRepZ χ g⁻¹ := by
  revert g
  cases χ <;> decide +kernel

variable (ρ : D4 →* Matrix n n ℝ) (hρ : ∀ g, (ρ g)ᵀ = ρ g⁻¹)
include hρ

theorem d4_E_transpose (χ : Irr) (a b : Fin χ.deg) :
    ((d4Units ℝ).E ρ χ a b)ᵀ = (d4Units ℝ).E ρ χ b a := by
  rw [d4_E_eq, d4_E_eq, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv D4) _ _ fun g => ?_
  simp only [Matrix.transpose_smul, hρ, Equiv.inv_apply, inv_inv]
  congr 1
  rw [irrRep_apply, irrRep_apply, ← irrRepZ_transpose]
  rfl

/-- An orthogonal representation of `D₄` has an adapted factorization with `L = Jᵀ`. -/
theorem d4_exists_orthogonal_adapted :
    ∃ α : (d4Units ℝ).Adapted ρ, ∀ χ, α.L χ = (α.J χ)ᵀ := by
  have h : ∀ χ, ∃ (r : ℕ) (J : Matrix n (Fin r) ℝ),
      J * Jᵀ = (d4Units ℝ).E ρ χ ((d4Units ℝ).o χ) ((d4Units ℝ).o χ) ∧ Jᵀ * J = 1 := fun χ =>
    exists_orthonormal_factorization _ (by rw [(d4Units ℝ).E_mul_same, ite_eq_left rfl])
      (d4_E_transpose ρ hρ χ _ _)
  choose r J h1 h2 using h
  exact ⟨⟨r, J, fun χ => (J χ)ᵀ, h1, h2⟩, fun _ => rfl⟩

/-- For such a factorization the adapted change of basis is an orthogonal matrix. -/
theorem d4_V_eq_transpose (α : (d4Units ℝ).Adapted ρ) (hα : ∀ χ, α.L χ = (α.J χ)ᵀ) :
    α.V = α.Uᵀ := by
  ext q x
  have : α.L q.1 * (d4Units ℝ).E ρ q.1 ((d4Units ℝ).o q.1) q.2.2 =
      ((d4Units ℝ).E ρ q.1 q.2.2 ((d4Units ℝ).o q.1) * α.J q.1)ᵀ := by
    rw [Matrix.transpose_mul, d4_E_transpose ρ hρ, hα]
  exact congrFun (congrFun this q.2.1) x

end Orthogonal

end D4OrbitSchur
