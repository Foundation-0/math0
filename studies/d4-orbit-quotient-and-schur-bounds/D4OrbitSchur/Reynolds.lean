import D4OrbitSchur.MatrixUnits
import D4OrbitSchur.Grid

/-!
# Reynolds projector and exact orbit compression

For a finite group acting on a finite set, the orbit indicator matrix `Q` satisfies
`Qᵀ Q = diag(orbit sizes)`, `Q diag(1/size) Qᵀ` is the Reynolds projector, and every equivariant
matrix `M` satisfies `M Q = Q M̂` for a unique `M̂` indexed by orbits. On the `8 × 8` board this is
a `64 → 10` reduction *of the invariant subspace*; the complementary isotypic blocks are treated
in `D4OrbitSchur.Characters`.
-/

namespace D4OrbitSchur

open Matrix MulAction

section General

variable (K : Type*) {G : Type*} (X : Type*) {O : Type*} [Field K] [Group G] [Fintype X]
  [DecidableEq X] [MulAction G X] [Fintype O] [DecidableEq O]

/-- Permutation representation as matrices: `ρ g` sends `δ_y` to `δ_{g • y}`. -/
def permRep : G →* Matrix X X K where
  toFun g := Matrix.of fun x y => if x = g • y then 1 else 0
  map_one' := by ext; simp [Matrix.one_apply]
  map_mul' g h := by
    ext x y
    simp [Matrix.mul_apply, mul_smul]

variable {X}

theorem permRep_apply (g : G) (x y : X) :
    permRep K X g x y = if x = g • y then 1 else 0 := rfl

theorem permRep_transpose (g : G) : (permRep K X g : Matrix X X K)ᵀ = permRep K X g⁻¹ := by
  ext x y
  simp only [Matrix.transpose_apply, permRep_apply, eq_inv_smul_iff, eq_comm]

theorem permRep_mulVec (g : G) (f : X → K) (x : X) :
    (permRep K X g *ᵥ f) x = f (g⁻¹ • x) := by
  simp only [Matrix.mulVec, dotProduct, permRep_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (g⁻¹ • x)]
  · simp
  · intro y _ hy
    rw [ite_eq_right]
    rintro rfl
    simp at hy
  · simp

theorem trace_permRep (g : G) :
    (permRep K X g : Matrix X X K).trace = (Finset.univ.filter fun x : X => g • x = x).card := by
  simp [Matrix.trace, permRep_apply, eq_comm]

variable {K} in
/-- The Reynolds projector `|G|⁻¹ ∑ ρ g`. -/
def reynolds {n : Type*} [Fintype n] [DecidableEq n] [Fintype G] (ρ : G →* Matrix n n K) :
    Matrix n n K := (Fintype.card G : K)⁻¹ • ∑ g, ρ g

section ReynoldsLaws

variable {K} {n : Type*} [Fintype n] [DecidableEq n] [Fintype G] (ρ : G →* Matrix n n K)

theorem rho_mul_reynolds (h : G) : ρ h * reynolds ρ = reynolds ρ := by
  simp only [reynolds, Matrix.mul_smul, Matrix.mul_sum, ← map_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => rfl

theorem reynolds_mul_rho (h : G) : reynolds ρ * ρ h = reynolds ρ := by
  simp only [reynolds, Matrix.smul_mul, Matrix.sum_mul, ← map_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl

/-- A matrix whose columns are invariant is fixed by the projector. -/
theorem reynolds_mul_of_invariant {m : Type*} [Fintype m] (hG : (Fintype.card G : K) ≠ 0)
    (B : Matrix n m K) (hB : ∀ g, ρ g * B = B) : reynolds ρ * B = B := by
  simp only [reynolds, Matrix.smul_mul, Matrix.sum_mul, hB, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hG, one_smul]

theorem reynolds_idempotent (hG : (Fintype.card G : K) ≠ 0) :
    reynolds ρ * reynolds ρ = reynolds ρ :=
  reynolds_mul_of_invariant ρ hG _ (rho_mul_reynolds ρ)

/-- The projector fixes exactly the invariant vectors. -/
theorem reynolds_mulVec_eq_iff (hG : (Fintype.card G : K) ≠ 0) (v : n → K) :
    reynolds ρ *ᵥ v = v ↔ ∀ g, ρ g *ᵥ v = v := by
  constructor
  · intro h g
    rw [← h, Matrix.mulVec_mulVec, rho_mul_reynolds]
  · intro h
    simp only [reynolds, Matrix.smul_mulVec, Matrix.sum_mulVec, h, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hG, one_smul]

theorem reynolds_commute {M : Matrix n n K} (hM : Intertwines ρ ρ M) :
    reynolds ρ * M = M * reynolds ρ := by
  simp only [reynolds, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, hM _]

end ReynoldsLaws

/-- `π : X → O` labels exactly the `G`-orbits. -/
structure IsOrbitMap (G : Type*) {X O : Type*} [Group G] [MulAction G X] (π : X → O) : Prop where
  eq_iff : ∀ x y, π x = π y ↔ ∃ g : G, g • y = x
  surj : Function.Surjective π

variable (π : X → O)

/-- Orbit indicator matrix. -/
def orbitMat : Matrix X O K := Matrix.of fun x o => if π x = o then 1 else 0

/-- Number of points with label `o`. -/
def fibreCard (o : O) : ℕ := (Finset.univ.filter fun x => π x = o).card

omit [DecidableEq X] [Fintype O] in
theorem orbitMat_transpose_mul_self :
    (orbitMat K π)ᵀ * orbitMat K π = Matrix.diagonal fun o => (fibreCard π o : K) := by
  ext o o'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orbitMat, Matrix.of_apply,
    Matrix.diagonal_apply, fibreCard]
  split_ifs with h
  · subst h
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : π x = o
    · simp [hx, h]
    · simp [hx]

variable {π}

omit [DecidableEq X] [Fintype O] in
theorem fibreCard_ne_zero [CharZero K] (hπ : Function.Surjective π) (o : O) :
    (fibreCard π o : K) ≠ 0 := by
  obtain ⟨x, hx⟩ := hπ o
  exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨x, by simp [hx]⟩)

omit [Fintype O] in
theorem permRep_mul_orbitMat (hπ : IsOrbitMap G π) (g : G) :
    permRep K X g * orbitMat K π = orbitMat K π := by
  ext x o
  change (permRep K X g *ᵥ fun y => orbitMat K π y o) x = _
  rw [permRep_mulVec]
  simp only [orbitMat, Matrix.of_apply]
  rw [(hπ.eq_iff (g⁻¹ • x) x).2 ⟨g⁻¹, rfl⟩]

/-- Left inverse of `Q`: average over each orbit. -/
def orbitAvg (π : X → O) : Matrix O X K :=
  Matrix.diagonal (fun o => (fibreCard π o : K)⁻¹) * (orbitMat K π)ᵀ

omit [DecidableEq X] in
theorem orbitAvg_mul_orbitMat [CharZero K] (hπ : Function.Surjective π) :
    orbitAvg K π * orbitMat K π = 1 := by
  rw [orbitAvg, Matrix.mul_assoc, orbitMat_transpose_mul_self, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext o
  exact inv_mul_cancel₀ (fibreCard_ne_zero K hπ o)

/-- Matrices with invariant columns factor through `Q`. -/
theorem exists_factor_of_invariant {m : Type*} [Fintype m] (hπ : IsOrbitMap G π)
    (B : Matrix X m K) (hB : ∀ g : G, permRep K X g * B = B) :
    ∃ Y : Matrix O m K, B = orbitMat K π * Y := by
  refine ⟨Matrix.of fun o k => B (Function.surjInv hπ.surj o) k, ?_⟩
  ext x k
  have h1 : (orbitMat K π * Matrix.of fun o k => B (Function.surjInv hπ.surj o) k) x k =
      B (Function.surjInv hπ.surj (π x)) k := by
    simp [Matrix.mul_apply, orbitMat]
  obtain ⟨g, hg⟩ := (hπ.eq_iff _ _).1 (Function.surjInv_eq hπ.surj (π x))
  rw [h1, ← hg]
  have h2 := congrFun (congrFun (hB g⁻¹) x) k
  change (permRep K X g⁻¹ *ᵥ fun y => B y k) x = _ at h2
  rw [permRep_mulVec, inv_inv] at h2
  exact h2.symm

theorem orbitMat_mul_orbitAvg_of_invariant [CharZero K] {m : Type*} [Fintype m]
    (hπ : IsOrbitMap G π) (B : Matrix X m K) (hB : ∀ g : G, permRep K X g * B = B) :
    orbitMat K π * (orbitAvg K π * B) = B := by
  obtain ⟨Y, rfl⟩ := exists_factor_of_invariant K hπ B hB
  rw [← Matrix.mul_assoc (orbitAvg K π), orbitAvg_mul_orbitMat K hπ.surj, Matrix.one_mul]

/-- **The Reynolds projector is `Q diag(1/size) Qᵀ`.** -/
theorem reynolds_eq_orbit [CharZero K] [Fintype G] (hπ : IsOrbitMap G π) :
    reynolds (permRep K X : G →* Matrix X X K) = orbitMat K π * orbitAvg K π := by
  have hG : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsymm : (reynolds (permRep K X : G →* Matrix X X K))ᵀ =
      reynolds (permRep K X : G →* Matrix X X K) := by
    simp only [reynolds, Matrix.transpose_smul, Matrix.transpose_sum, permRep_transpose]
    congr 1
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => rfl
  have h1 := orbitMat_mul_orbitAvg_of_invariant K hπ _
    (rho_mul_reynolds (permRep K X : G →* Matrix X X K))
  have h2 : reynolds (permRep K X : G →* Matrix X X K) * orbitMat K π = orbitMat K π :=
    reynolds_mul_of_invariant _ hG _ (permRep_mul_orbitMat K hπ)
  have h3 : (orbitMat K π)ᵀ * reynolds (permRep K X : G →* Matrix X X K) = (orbitMat K π)ᵀ := by
    rw [← hsymm, ← Matrix.transpose_mul, h2]
  rw [← h1, orbitAvg, Matrix.mul_assoc (Matrix.diagonal _), h3]

/-- The compressed operator `M̂ = diag(1/size) Qᵀ M Q`, indexed by orbits. -/
def compress (π : X → O) (M : Matrix X X K) : Matrix O O K := orbitAvg K π * M * orbitMat K π

section Compression

variable [CharZero K] (hπ : IsOrbitMap G π) {M N : Matrix X X K}
include hπ

/-- **Exact compression**: an equivariant `M` acts on `range Q` as the orbit-indexed `M̂`. -/
theorem mul_orbitMat_eq (hM : Intertwines (permRep K X : G →* _) (permRep K X) M) :
    M * orbitMat K π = orbitMat K π * compress K π M := by
  rw [compress, Matrix.mul_assoc (orbitAvg K π)]
  refine (orbitMat_mul_orbitAvg_of_invariant K hπ _ fun g => ?_).symm
  rw [← Matrix.mul_assoc, hM g, Matrix.mul_assoc, permRep_mul_orbitMat K hπ]

omit [DecidableEq X] in
/-- The compressed operator is the unique solution of `M Q = Q Y`. -/
theorem compress_unique (Y : Matrix O O K) (hY : M * orbitMat K π = orbitMat K π * Y) :
    Y = compress K π M := by
  rw [compress, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, orbitAvg_mul_orbitMat K hπ.surj,
    Matrix.one_mul]

theorem compress_one : compress K π (1 : Matrix X X K) = 1 := by
  rw [compress, Matrix.mul_one, orbitAvg_mul_orbitMat K hπ.surj]

/-- Compression is multiplicative on equivariant operators. -/
theorem compress_mul (hN : Intertwines (permRep K X : G →* _) (permRep K X) N) :
    compress K π (M * N) = compress K π M * compress K π N := by
  calc compress K π (M * N) = orbitAvg K π * M * (N * orbitMat K π) := by
        simp only [compress, Matrix.mul_assoc]
    _ = _ := by
        rw [mul_orbitMat_eq K hπ hN, ← Matrix.mul_assoc]
        rfl

/-- `Q` identifies orbit functions with invariant vectors. -/
noncomputable def invariantEquiv : (O → K) ≃ₗ[K]
    (⨅ g : G, LinearMap.eqLocus (Matrix.toLin' (permRep K X g : Matrix X X K)) LinearMap.id :
      Submodule K (X → K)) := by
  refine LinearEquiv.ofBijective (LinearMap.codRestrict _ (Matrix.toLin' (orbitMat K π)) ?_) ⟨?_, ?_⟩
  · intro y
    rw [Submodule.mem_iInf]
    intro g
    simp only [LinearMap.mem_eqLocus, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      permRep_mul_orbitMat K hπ, LinearMap.id_apply]
  · intro y z h
    have h1 : orbitMat K π *ᵥ y = orbitMat K π *ᵥ z := congrArg Subtype.val h
    have h2 := congrArg (orbitAvg K π *ᵥ ·) h1
    simpa only [Matrix.mulVec_mulVec, orbitAvg_mul_orbitMat K hπ.surj, Matrix.one_mulVec] using h2
  · rintro ⟨v, hv⟩
    rw [Submodule.mem_iInf] at hv
    refine ⟨orbitAvg K π *ᵥ v, Subtype.ext ?_⟩
    have := orbitMat_mul_orbitAvg_of_invariant K hπ (Matrix.of fun x (_ : Unit) => v x) fun g => by
      ext x u
      exact congrFun (hv g) x
    funext x
    exact congrFun (congrFun this x) ()

/-- The invariant subspace has dimension equal to the number of orbits. -/
theorem finrank_invariants : Module.finrank K
    (⨅ g : G, LinearMap.eqLocus (Matrix.toLin' (permRep K X g : Matrix X X K)) LinearMap.id :
      Submodule K (X → K)) = Fintype.card O := by
  rw [← (invariantEquiv K hπ).finrank_eq, Module.finrank_fintype_fun_eq_card]

end Compression

/-! ### The orthonormal version over `ℝ` -/

section Real

/-- `Q diag(1/√size)`. -/
noncomputable def orbitIso (π : X → O) : Matrix X O ℝ :=
  orbitMat ℝ π * Matrix.diagonal fun o => (√(fibreCard π o))⁻¹

variable (hπ : IsOrbitMap G π)
include hπ

omit [DecidableEq X] in
/-- The normalized orbit matrix is an isometry. -/
theorem orbitIso_transpose_mul_self : (orbitIso π)ᵀ * orbitIso π = 1 := by
  rw [orbitIso, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (orbitMat ℝ π), orbitMat_transpose_mul_self, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext o
  have h0 := fibreCard_ne_zero ℝ hπ.surj o
  have h1 : (0 : ℝ) ≤ fibreCard π o := Nat.cast_nonneg _
  have h2 : √(fibreCard π o : ℝ) ≠ 0 := (Real.sqrt_ne_zero h1).2 h0
  field_simp
  exact (Real.sq_sqrt h1).symm

/-- Its range projector is the Reynolds projector. -/
theorem orbitIso_mul_transpose [Fintype G] :
    orbitIso π * (orbitIso π)ᵀ = reynolds (permRep ℝ X : G →* Matrix X X ℝ) := by
  rw [reynolds_eq_orbit ℝ hπ, orbitIso, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal, orbitAvg]
  congr 3
  funext o
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Exact compression in orthonormal coordinates; symmetric operators stay symmetric. -/
theorem mul_orbitIso_eq [Fintype G] {M : Matrix X X ℝ}
    (hM : Intertwines (permRep ℝ X : G →* _) (permRep ℝ X) M) :
    M * orbitIso π = orbitIso π * ((orbitIso π)ᵀ * M * orbitIso π) ∧
      (M.IsSymm → ((orbitIso π)ᵀ * M * orbitIso π).IsSymm) := by
  constructor
  · have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [← Matrix.mul_assoc]
    rw [orbitIso_mul_transpose hπ, reynolds_commute _ hM, Matrix.mul_assoc]
    congr 1
    refine (reynolds_mul_of_invariant _ hG _ fun g => ?_).symm
    rw [orbitIso, ← Matrix.mul_assoc, permRep_mul_orbitMat ℝ hπ]
  · intro hs
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
      Matrix.mul_assoc]

end Real

end General

/-! ### The `8 × 8` board -/

section Board

theorem isOrbitMap_orbitIdx : IsOrbitMap D4 orbitIdx :=
  ⟨orbitIdx_eq_iff, fun k => ⟨orbitRep k, orbitIdx_rep k⟩⟩

/-- `Qᵀ Q = diag(4,4,4,4,8,8,8,8,8,8)`. -/
theorem board_gram (K : Type*) [Field K] :
    (orbitMat K orbitIdx)ᵀ * orbitMat K orbitIdx =
      Matrix.diagonal (![4, 4, 4, 4, 8, 8, 8, 8, 8, 8] : Fin 10 → K) := by
  rw [orbitMat_transpose_mul_self]
  congr 1
  funext k
  rw [fibreCard, card_orbit_fibre]
  fin_cases k <;> simp [orbitSize]

/-- **Board compression.** Every `D₄`-equivariant `64 × 64` matrix over a characteristic-zero field
restricts to a unique `10 × 10` matrix on the invariant subspace, which has dimension `10`. -/
theorem board_compression (K : Type*) [Field K] [CharZero K] (M : Matrix Grid Grid K)
    (hM : ∀ g : D4, permRep K Grid g * M = M * permRep K Grid g) :
    (∃! Y : Matrix (Fin 10) (Fin 10) K, M * orbitMat K orbitIdx = orbitMat K orbitIdx * Y) ∧
    Module.finrank K (⨅ g : D4, LinearMap.eqLocus
      (Matrix.toLin' (permRep K Grid g : Matrix Grid Grid K)) LinearMap.id :
        Submodule K (Grid → K)) = 10 ∧
    reynolds (permRep K Grid : D4 →* Matrix Grid Grid K) =
      orbitMat K orbitIdx * orbitAvg K orbitIdx := by
  refine ⟨⟨compress K orbitIdx M, mul_orbitMat_eq K isOrbitMap_orbitIdx hM, fun Y hY =>
    compress_unique K isOrbitMap_orbitIdx Y hY⟩, ?_, reynolds_eq_orbit K isOrbitMap_orbitIdx⟩
  rw [finrank_invariants K isOrbitMap_orbitIdx, Fintype.card_fin]

/-- Dimension ratio `6.4` and entry ratio `40.96` for the invariant block. -/
theorem board_compression_ratio :
    (Fintype.card Grid : ℚ) / Fintype.card (Fin 10) = 64 / 10 ∧
    ((Fintype.card Grid : ℚ) ^ 2) / (Fintype.card (Fin 10) : ℚ) ^ 2 = 4096 / 100 ∧
    (64 / 10 : ℚ) = 6.4 ∧ (4096 / 100 : ℚ) = 40.96 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

end Board

end D4OrbitSchur
