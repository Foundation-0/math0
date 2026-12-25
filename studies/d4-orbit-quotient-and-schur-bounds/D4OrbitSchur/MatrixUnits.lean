import Mathlib

/-!
# Matrix units of a group algebra and exact isotypic block reduction

`UnitSystem K G ι d` packages irreducible matrix representations `σ i` of degree `d i`
together with matrix units `e i a b` in the group algebra `K[G]`. From it, for *every* matrix
representation `ρ` of `G` (any dimension) we construct an invertible symmetry-adapted
change of basis which

* splits `ρ` as `⨁ i, (multiplicity m i) • σ i`, and
* brings *every* intertwiner to the form `blockDiagonal' (Tᵢ ⊗ 1)`.

Determinants and characteristic polynomials therefore factor exactly. Such a system exists for
every finite group over an algebraically closed field in which `|G|` is invertible
(`exists_unitSystem`).
-/

namespace D4OrbitSchur

open Matrix
open scoped Kronecker

variable {K G ι : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]

/-- Extension of a matrix representation to the group algebra. -/
noncomputable def hat {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n K) :
    MonoidAlgebra K G →ₐ[K] Matrix n n K :=
  MonoidAlgebra.lift K (Matrix n n K) G ρ

@[simp] theorem hat_of {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n K) (g : G) :
    hat ρ (MonoidAlgebra.of K G g) = ρ g := by
  simp [hat]

/-- A full system of matrix units of `K[G]`, with the matrix representations they define. -/
structure UnitSystem (K G ι : Type*) [Field K] [Group G] [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) where
  /-- the irreducible matrix representations -/
  σ : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) K
  /-- the matrix units in the group algebra -/
  e : ∀ i, Fin (d i) → Fin (d i) → MonoidAlgebra K G
  pos : ∀ i, NeZero (d i)
  mul_same : ∀ i a b c c', e i a b * e i c c' = if b = c then e i a c' else 0
  mul_ne : ∀ i j, i ≠ j → ∀ a b c c', e i a b * e j c c' = 0
  sum_one : ∑ i, ∑ a, e i a a = 1
  of_mul : ∀ g i a b, MonoidAlgebra.of K G g * e i a b = ∑ c, σ i g c a • e i c b
  hat_same : ∀ i a b, hat (σ i) (e i a b) = Matrix.single a b 1
  hat_ne : ∀ i j, i ≠ j → ∀ a b, hat (σ i) (e j a b) = 0

/-- `T` intertwines `ρ₂` with `ρ₁`. For `ρ₁ = ρ₂` this is equivariance `ρ g * T = T * ρ g`. -/
def Intertwines {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ₁ : G →* Matrix n n K) (ρ₂ : G →* Matrix m m K) (T : Matrix n m K) : Prop :=
  ∀ g, ρ₁ g * T = T * ρ₂ g

section Intertwiners

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq m]
  [DecidableEq p] {ρ₁ : G →* Matrix n n K} {ρ₂ : G →* Matrix m m K} {ρ₃ : G →* Matrix p p K}

theorem Intertwines.hat {T : Matrix n m K} (h : Intertwines ρ₁ ρ₂ T) (x : MonoidAlgebra K G) :
    D4OrbitSchur.hat ρ₁ x * T = T * D4OrbitSchur.hat ρ₂ x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simpa only [hat_of] using h g
  | add x y hx hy => simp only [map_add, Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x hx => simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, hx]

theorem Intertwines.mul {S : Matrix n m K} {T : Matrix m p K} (hS : Intertwines ρ₁ ρ₂ S)
    (hT : Intertwines ρ₂ ρ₃ T) : Intertwines ρ₁ ρ₃ (S * T) := fun g => by
  rw [← Matrix.mul_assoc, hS g, Matrix.mul_assoc, hT g, Matrix.mul_assoc]

theorem Intertwines.add {S T : Matrix n m K} (hS : Intertwines ρ₁ ρ₂ S)
    (hT : Intertwines ρ₁ ρ₂ T) : Intertwines ρ₁ ρ₂ (S + T) := fun g => by
  rw [Matrix.mul_add, Matrix.add_mul, hS g, hT g]

theorem Intertwines.sub {S T : Matrix n m K} (hS : Intertwines ρ₁ ρ₂ S)
    (hT : Intertwines ρ₁ ρ₂ T) : Intertwines ρ₁ ρ₂ (S - T) := fun g => by
  rw [Matrix.mul_sub, Matrix.sub_mul, hS g, hT g]

theorem Intertwines.one : Intertwines ρ₁ ρ₁ (1 : Matrix n n K) := fun g => by simp

theorem Intertwines.smul {T : Matrix n m K} (c : K) (hT : Intertwines ρ₁ ρ₂ T) :
    Intertwines ρ₁ ρ₂ (c • T) := fun g => by
  rw [Matrix.mul_smul, Matrix.smul_mul, hT g]

theorem Intertwines.inv {A : Matrix n n K} (hA : IsUnit A.det) (h : Intertwines ρ₁ ρ₁ A) :
    Intertwines ρ₁ ρ₁ A⁻¹ := fun g => by
  calc ρ₁ g * A⁻¹ = A⁻¹ * A * (ρ₁ g * A⁻¹) := by rw [nonsing_inv_mul A hA, Matrix.one_mul]
    _ = A⁻¹ * (A * ρ₁ g) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (ρ₁ g * A) * A⁻¹ := by rw [h g]
    _ = A⁻¹ * ρ₁ g * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * ρ₁ g := by rw [mul_nonsing_inv A hA, Matrix.mul_one]

end Intertwiners

namespace UnitSystem

variable {d : ι → ℕ} (S : UnitSystem K G ι d)

/-- **Schur's lemma, equal labels**: self-intertwiners of `σ i` are scalars. -/
theorem schur_scalar (i : ι) (T : Matrix (Fin (d i)) (Fin (d i)) K)
    (h : Intertwines (S.σ i) (S.σ i) T) : ∃ c : K, T = Matrix.scalar (Fin (d i)) c := by
  have := Matrix.mem_range_scalar_of_commute_single (M := T) fun a b _ => by
    have := h.hat (S.e i a b)
    rwa [S.hat_same] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

/-- **Schur's lemma, distinct labels**: there is no nonzero intertwiner. -/
theorem schur_zero (i j : ι) (hij : i ≠ j) (T : Matrix (Fin (d i)) (Fin (d j)) K)
    (h : Intertwines (S.σ i) (S.σ j) T) : T = 0 := by
  have h1 : D4OrbitSchur.hat (S.σ i) (∑ a, S.e i a a) = 1 := by
    simp only [map_sum, S.hat_same]
    exact Matrix.sum_single_one
  have h2 : D4OrbitSchur.hat (S.σ j) (∑ a, S.e i a a) = 0 := by
    simp only [map_sum, S.hat_ne j i hij.symm, Finset.sum_const_zero]
  have := h.hat (∑ a, S.e i a a)
  rwa [h1, h2, Matrix.one_mul, Matrix.mul_zero] at this

/-- **Irreducibility**: a subspace stable under every `σ i g` is `⊥` or `⊤`. -/
theorem irreducible (i : ι) (W : Submodule K (Fin (d i) → K))
    (hW : ∀ g, ∀ w ∈ W, S.σ i g *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hx : ∀ x : MonoidAlgebra K G, ∀ w ∈ W, D4OrbitSchur.hat (S.σ i) x *ᵥ w ∈ W := by
    intro x w hw
    induction x using MonoidAlgebra.induction_on with
    | of g => rw [hat_of]; exact hW g w hw
    | add x y hx hy => rw [map_add, Matrix.add_mulVec]; exact W.add_mem hx hy
    | smul c x hx => rw [map_smul, Matrix.smul_mulVec]; exact W.smul_mem c hx
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.1 hne
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hw0
  have he : ∀ a, (Pi.single a 1 : Fin (d i) → K) ∈ W := fun a => by
    have h1 := W.smul_mem (w b)⁻¹ (hx (S.e i a b) w hw)
    rw [S.hat_same] at h1
    convert h1 using 1
    ext c
    by_cases hc : c = a
    · subst hc
      simp [Matrix.mulVec, dotProduct, Matrix.single_apply, inv_mul_cancel₀ hb]
    · simp [Matrix.mulVec, dotProduct, hc, Ne.symm hc]
  refine Submodule.eq_top_iff'.2 fun v => ?_
  rw [pi_eq_sum_univ' v]
  exact W.sum_mem fun a _ => W.smul_mem _ (he a)

/-- Build the matrix units from irreducible matrix representations satisfying the Schur
orthogonality relations and the completeness relation `∑ dᵢ χᵢ = |G| δ₁`. -/
noncomputable def ofOrthogonality [Fintype G] [DecidableEq G] (d : ι → ℕ)
    (σ : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) K) (pos : ∀ i, NeZero (d i))
    (hG : (Fintype.card G : K) ≠ 0)
    (orth_same : ∀ i a b c c', ((d i : K) / Fintype.card G) * ∑ g, σ i g⁻¹ a b * σ i g c c' =
      if a = c' ∧ b = c then 1 else 0)
    (orth_ne : ∀ i j, i ≠ j → ∀ a b c c', ∑ g, σ i g⁻¹ a b * σ j g c c' = 0)
    (complete : ∀ g, ∑ i, (d i : K) * (σ i g).trace = if g = 1 then (Fintype.card G : K) else 0) :
    UnitSystem K G ι d :=
  let e : ∀ i, Fin (d i) → Fin (d i) → MonoidAlgebra K G := fun i a b =>
    ((d i : K) / Fintype.card G) • ∑ g, σ i g⁻¹ b a • MonoidAlgebra.of K G g
  have of_mul : ∀ g i a b, MonoidAlgebra.of K G g * e i a b = ∑ c, σ i g c a • e i c b := by
    intro g i a b
    simp only [e, mul_smul_comm, Finset.mul_sum, ← map_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
    simp only [Equiv.coe_mulLeft, smul_smul, ← Finset.sum_smul]
    congr 1
    have h1 : σ i h⁻¹ = σ i (g * h)⁻¹ * σ i g := by rw [← map_mul]; simp
    rw [h1, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have mul_gen : ∀ i j a b c c', e i a b * e j c c' =
      ∑ x, (((d i : K) / Fintype.card G) * ∑ g, σ i g⁻¹ b a * σ j g x c) • e j x c' := by
    intro i j a b c c'
    conv_lhs => rw [show e i a b = ((d i : K) / Fintype.card G) •
      ∑ g, σ i g⁻¹ b a • MonoidAlgebra.of K G g from rfl]
    simp only [smul_mul_assoc, Finset.sum_mul, of_mul, Finset.smul_sum, Finset.mul_sum,
      Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hat_gen : ∀ i j a b x y, hat (σ i) (e j a b) x y =
      ((d j : K) / Fintype.card G) * ∑ g, σ j g⁻¹ b a * σ i g x y := by
    intro i j a b x y
    simp only [e, map_smul, map_sum, hat_of, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  { σ := σ
    e := e
    pos := pos
    mul_same := fun i a b c c' => by
      rw [mul_gen]
      simp only [orth_same, ite_smul, one_smul, zero_smul]
      by_cases h : b = c <;> simp [h]
    mul_ne := fun i j hij a b c c' => by
      rw [mul_gen]
      simp only [orth_ne i j hij, mul_zero, zero_smul, Finset.sum_const_zero]
    sum_one := by
      have h1 : ∑ i, ∑ a, e i a a = ∑ g, ((Fintype.card G : K)⁻¹ *
          ∑ i, (d i : K) * (σ i g⁻¹).trace) • MonoidAlgebra.of K G g := by
        simp only [e, Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, smul_smul, Matrix.trace,
          Matrix.diag_apply]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [div_eq_mul_inv]
        ring
      rw [h1, Finset.sum_eq_single 1]
      · rw [complete, ite_eq_left inv_one, inv_mul_cancel₀ hG, one_smul, map_one]
      · intro g _ hg
        rw [complete, ite_eq_right (by simpa using hg), mul_zero, zero_smul]
      · simp
    of_mul := of_mul
    hat_same := fun i a b => by
      ext x y
      rw [hat_gen, orth_same, Matrix.single_apply]
      simp only [and_comm]
    hat_ne := fun i j hij a b => by
      ext x y
      rw [hat_gen, orth_ne j i hij.symm, mul_zero]
      rfl }

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq m]
  [DecidableEq p]

/-- The matrix unit `e i a b` acting in the representation `ρ`. -/
noncomputable def E (ρ : G →* Matrix n n K) (i : ι) (a b : Fin (d i)) : Matrix n n K :=
  D4OrbitSchur.hat ρ (S.e i a b)

/-- The isotypic projector of label `i`. -/
noncomputable def proj (ρ : G →* Matrix n n K) (i : ι) : Matrix n n K := ∑ a, S.E ρ i a a

variable (ρ : G →* Matrix n n K)

theorem E_mul_same (i : ι) (a b c c' : Fin (d i)) :
    S.E ρ i a b * S.E ρ i c c' = if b = c then S.E ρ i a c' else 0 := by
  unfold E
  rw [← map_mul, S.mul_same]
  split_ifs <;> simp

theorem E_mul_ne {i j : ι} (hij : i ≠ j) (a b : Fin (d i)) (c c' : Fin (d j)) :
    S.E ρ i a b * S.E ρ j c c' = 0 := by
  unfold E
  rw [← map_mul, S.mul_ne i j hij, map_zero]

theorem sum_proj : ∑ i, S.proj ρ i = 1 := by
  simp only [proj, E, ← map_sum, S.sum_one, map_one]

theorem proj_mul_self (i : ι) : S.proj ρ i * S.proj ρ i = S.proj ρ i := by
  simp only [proj, Finset.sum_mul, Finset.mul_sum, S.E_mul_same]
  simp

theorem proj_mul_ne {i j : ι} (hij : i ≠ j) : S.proj ρ i * S.proj ρ j = 0 := by
  simp only [proj, Finset.sum_mul, Finset.mul_sum, S.E_mul_ne ρ hij, Finset.sum_const_zero]

theorem rho_mul_E (g : G) (i : ι) (a b : Fin (d i)) :
    ρ g * S.E ρ i a b = ∑ c, S.σ i g c a • S.E ρ i c b := by
  have := congrArg (D4OrbitSchur.hat ρ) (S.of_mul g i a b)
  simpa only [E, map_mul, map_sum, map_smul, hat_of] using this

variable {ρ}

theorem _root_.D4OrbitSchur.Intertwines.E {ρ₂ : G →* Matrix m m K} {T : Matrix n m K}
    (h : Intertwines ρ ρ₂ T) (i : ι) (a b : Fin (d i)) :
    S.E ρ i a b * T = T * S.E ρ₂ i a b := h.hat _

theorem _root_.D4OrbitSchur.Intertwines.proj {ρ₂ : G →* Matrix m m K} {T : Matrix n m K}
    (h : Intertwines ρ ρ₂ T) (i : ι) :
    S.proj ρ i * T = T * S.proj ρ₂ i := by
  simp only [UnitSystem.proj, Matrix.sum_mul, Matrix.mul_sum, h.E S]

variable (ρ)

/-- The distinguished index `0`. -/
def o (i : ι) : Fin (d i) := ⟨0, Nat.pos_of_ne_zero (S.pos i).ne⟩

/-- A symmetry-adapted factorization: `J i` is a basis of the multiplicity space
`range (E i 0 0)`, and `L i` the corresponding coordinates. -/
structure Adapted where
  /-- multiplicity of `σ i` in `ρ` -/
  mult : ι → ℕ
  /-- basis of the multiplicity space -/
  J : ∀ i, Matrix n (Fin (mult i)) K
  /-- dual coordinates -/
  L : ∀ i, Matrix (Fin (mult i)) n K
  J_mul_L : ∀ i, J i * L i = S.E ρ i (S.o i) (S.o i)
  L_mul_J : ∀ i, L i * J i = 1

omit [Fintype n] [DecidableEq n] in
/-- Determinant of a dependent block-diagonal matrix. -/
theorem _root_.D4OrbitSchur.det_blockDiagonal' {β : ι → Type*} [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] (M : ∀ i, Matrix (β i) (β i) K) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have h : (Matrix.blockDiagonal' M).BlockTriangular Sigma.fst := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_gt hij)
  have h2 := h.det_fintype
  convert h2 using 2 with i
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  congr 1
  ext a b
  exact (Matrix.blockDiagonal'_apply_eq M i a b).symm

/-- Idempotent matrices over a field have a rank factorization. -/
theorem exists_rank_factorization (P : Matrix n n K) (hP : P * P = P) :
    ∃ (r : ℕ) (J : Matrix n (Fin r) K) (L : Matrix (Fin r) n K), J * L = P ∧ L * J = 1 := by
  let f : (n → K) →ₗ[K] (n → K) := Matrix.toLin' P
  have hf : ∀ v, f (f v) = f v := fun v => by
    simp only [f, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP]
  let b := Module.finBasis K (LinearMap.range f)
  let j : (Fin (Module.finrank K (LinearMap.range f)) → K) →ₗ[K] (n → K) :=
    (LinearMap.range f).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let l : (n → K) →ₗ[K] (Fin (Module.finrank K (LinearMap.range f)) → K) :=
    b.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  have hjl : j ∘ₗ l = f := by
    refine LinearMap.ext fun v => ?_
    simp [j, l]
  have hlj : l ∘ₗ j = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have h2 : f.rangeRestrict (b.equivFun.symm v : n → K) = b.equivFun.symm v := by
      obtain ⟨w, hw⟩ := (b.equivFun.symm v).2
      apply Subtype.ext
      change f (b.equivFun.symm v : n → K) = _
      rw [← hw, hf]
    change b.equivFun (f.rangeRestrict (b.equivFun.symm v : n → K)) = v
    rw [h2, LinearEquiv.apply_symm_apply]
  refine ⟨_, LinearMap.toMatrix' j, LinearMap.toMatrix' l, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hjl]
    exact LinearMap.toMatrix'_toLin' P
  · rw [← LinearMap.toMatrix'_comp, hlj, LinearMap.toMatrix'_id]

/-- **Every** matrix representation of `G` has a symmetry-adapted factorization. -/
theorem exists_adapted : Nonempty (S.Adapted ρ) := by
  have h : ∀ i, S.E ρ i (S.o i) (S.o i) * S.E ρ i (S.o i) (S.o i) = S.E ρ i (S.o i) (S.o i) :=
    fun i => by rw [S.E_mul_same, ite_eq_left rfl]
  choose r J L h1 h2 using fun i => exists_rank_factorization _ (h i)
  exact ⟨⟨r, J, L, h1, h2⟩⟩

namespace Adapted

variable {S} {ρ} {ρ₂ : G →* Matrix m m K} {ρ₃ : G →* Matrix p p K}
variable (α : S.Adapted ρ) (β : S.Adapted ρ₂) (γ : S.Adapted ρ₃)

/-- Index of the adapted basis: label, copy, coordinate inside the irreducible. -/
abbrev Idx := Σ i, Fin (α.mult i) × Fin (d i)

/-- Symmetry-adapted change of basis. -/
noncomputable def U : Matrix n α.Idx K :=
  Matrix.of fun x q => (S.E ρ q.1 q.2.2 (S.o q.1) * α.J q.1) x q.2.1

/-- Its inverse. -/
noncomputable def V : Matrix α.Idx n K :=
  Matrix.of fun q x => (α.L q.1 * S.E ρ q.1 (S.o q.1) q.2.2) q.2.1 x

/-- The reduced block `Tᵢ = Lᵢ T Jᵢ` of an operator on the multiplicity spaces. -/
def block (T : Matrix n m K) (i : ι) : Matrix (Fin (α.mult i)) (Fin (β.mult i)) K :=
  α.L i * T * β.J i

theorem E_mul_J (i : ι) : S.E ρ i (S.o i) (S.o i) * α.J i = α.J i := by
  rw [← α.J_mul_L, Matrix.mul_assoc, α.L_mul_J, Matrix.mul_one]

theorem L_mul_E (i : ι) : α.L i * S.E ρ i (S.o i) (S.o i) = α.L i := by
  rw [← α.J_mul_L, ← Matrix.mul_assoc, α.L_mul_J, Matrix.one_mul]

theorem V_mul_mul_U_apply (T : Matrix n m K) (q : α.Idx) (r : β.Idx) :
    (α.V * T * β.U) q r = (α.L q.1 * S.E ρ q.1 (S.o q.1) q.2.2 * T *
      (S.E ρ₂ r.1 r.2.2 (S.o r.1) * β.J r.1)) q.2.1 r.2.1 := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1

theorem sandwich_same {T : Matrix n m K} (h : Intertwines ρ ρ₂ T) (i : ι) (a b : Fin (d i)) :
    α.L i * S.E ρ i (S.o i) a * T * (S.E ρ₂ i b (S.o i) * β.J i) =
      if a = b then α.block β T i else 0 := by
  calc _ = α.L i * (S.E ρ i (S.o i) a * T) * S.E ρ₂ i b (S.o i) * β.J i := by
        simp only [Matrix.mul_assoc]
    _ = α.L i * T * (S.E ρ₂ i (S.o i) a * S.E ρ₂ i b (S.o i)) * β.J i := by
        rw [h.E S]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [S.E_mul_same]
        split_ifs
        · rw [Matrix.mul_assoc _ _ (β.J i), β.E_mul_J, block]
        · rw [Matrix.mul_zero, Matrix.zero_mul]

theorem sandwich_ne {T : Matrix n m K} (h : Intertwines ρ ρ₂ T) {i j : ι} (hij : i ≠ j)
    (a : Fin (d i)) (b : Fin (d j)) :
    α.L i * S.E ρ i (S.o i) a * T * (S.E ρ₂ j b (S.o j) * β.J j) = 0 := by
  calc _ = α.L i * (S.E ρ i (S.o i) a * T) * S.E ρ₂ j b (S.o j) * β.J j := by
        simp only [Matrix.mul_assoc]
    _ = α.L i * T * (S.E ρ₂ i (S.o i) a * S.E ρ₂ j b (S.o j)) * β.J j := by
        rw [h.E S]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [S.E_mul_ne ρ₂ hij, Matrix.mul_zero, Matrix.zero_mul]

/-- **Exact block-diagonalization.** In adapted bases every intertwiner is
`blockDiagonal' (Tᵢ ⊗ 1)`, i.e. `d i` identical copies of one reduced block per label. -/
theorem V_mul_mul_U {T : Matrix n m K} (h : Intertwines ρ ρ₂ T) :
    α.V * T * β.U = Matrix.blockDiagonal'
      fun i => α.block β T i ⊗ₖ (1 : Matrix (Fin (d i)) (Fin (d i)) K) := by
  ext ⟨i, k, a⟩ ⟨j, l, b⟩
  refine (α.V_mul_mul_U_apply β T _ _).trans ?_
  by_cases hij : i = j
  · subst hij
    refine (congrFun (congrFun (α.sandwich_same β h i a b) k) l).trans ?_
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp
  · refine (congrFun (congrFun (α.sandwich_ne β h hij a b) k) l).trans ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    rfl

theorem U_mul_V : α.U * α.V = 1 := by
  rw [← S.sum_proj ρ]
  ext x y
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, U, V, Matrix.of_apply,
    UnitSystem.proj, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : S.E ρ i a a = (S.E ρ i a (S.o i) * α.J i) * (α.L i * S.E ρ i (S.o i) a) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (α.J i), α.J_mul_L, S.E_mul_same, ite_eq_left rfl,
      S.E_mul_same, ite_eq_left rfl]
  rw [this, Matrix.mul_apply]
  rfl

theorem block_one (i : ι) : α.block α (1 : Matrix n n K) i = 1 := by
  rw [block, Matrix.mul_one, α.L_mul_J]

theorem V_mul_U : α.V * α.U = 1 := by
  have := α.V_mul_mul_U α (Intertwines.one (ρ₁ := ρ))
  rw [Matrix.mul_one] at this
  rw [this]
  simp only [block_one, Matrix.one_kronecker_one]
  exact Matrix.blockDiagonal'_one

/-- **Exact decomposition** `ρ ≅ ⨁ i, (mult i) • σ i`. -/
theorem V_mul_rho_mul_U (g : G) :
    α.V * ρ g * α.U = Matrix.blockDiagonal'
      fun i => (1 : Matrix (Fin (α.mult i)) (Fin (α.mult i)) K) ⊗ₖ S.σ i g := by
  have key : ∀ (i j : ι) (a : Fin (d i)) (b : Fin (d j)),
      α.L i * S.E ρ i (S.o i) a * ρ g * (S.E ρ j b (S.o j) * α.J j) =
        ∑ c, S.σ j g c b • (α.L i * S.E ρ i (S.o i) a * (1 : Matrix n n K) * (S.E ρ j c (S.o j) * α.J j)) := by
    intro i j a b
    rw [Matrix.mul_assoc _ (ρ g), ← Matrix.mul_assoc (ρ g), S.rho_mul_E, Matrix.sum_mul,
      Matrix.mul_sum]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
  ext ⟨i, k, a⟩ ⟨j, l, b⟩
  refine (α.V_mul_mul_U_apply α _ _ _).trans ?_
  refine (congrFun (congrFun (key i j a b) k) l).trans ?_
  by_cases hij : i = j
  · subst hij
    simp only [α.sandwich_same α Intertwines.one, block_one]
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single a]
    · simp [Matrix.smul_apply, mul_comm]
    · intro c _ hc
      simp [Matrix.smul_apply, Ne.symm hc]
    · simp
  · simp only [α.sandwich_ne α Intertwines.one hij, smul_zero, Finset.sum_const_zero]
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    rfl

/-- Reduction is functorial on intertwiners. -/
theorem block_mul {A : Matrix n m K} (hA : Intertwines ρ ρ₂ A) (B : Matrix m p K) (i : ι) :
    α.block γ (A * B) i = α.block β A i * β.block γ B i := by
  unfold block
  calc α.L i * (A * B) * γ.J i
      = α.L i * S.E ρ i (S.o i) (S.o i) * A * B * γ.J i := by
        rw [α.L_mul_E]; simp only [Matrix.mul_assoc]
    _ = α.L i * (A * (β.J i * β.L i)) * B * γ.J i := by
        rw [Matrix.mul_assoc (α.L i), hA.E S, β.J_mul_L]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem block_add (A B : Matrix n m K) (i : ι) :
    α.block β (A + B) i = α.block β A i + α.block β B i := by
  simp only [block, Matrix.mul_add, Matrix.add_mul]

theorem block_sub (A B : Matrix n m K) (i : ι) :
    α.block β (A - B) i = α.block β A i - α.block β B i := by
  simp only [block, Matrix.mul_sub, Matrix.sub_mul]

theorem block_smul (c : K) (A : Matrix n m K) (i : ι) :
    α.block β (c • A) i = c • α.block β A i := by
  simp only [block, Matrix.mul_smul, Matrix.smul_mul]

/-- Reduction commutes with inversion. -/
theorem block_inv {A : Matrix n n K} (hA : Intertwines ρ ρ A) (hu : IsUnit A.det) (i : ι) :
    α.block α A⁻¹ i = (α.block α A i)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← α.block_mul α α hA, mul_nonsing_inv A hu, block_one]

/-- **Determinant factorization** `det A = ∏ᵢ det(Aᵢ)^{dᵢ}` for every equivariant `A`. -/
theorem det_eq_prod {A : Matrix n n K} (hA : Intertwines ρ ρ A) :
    A.det = ∏ i, (α.block α A i).det ^ d i := by
  rw [← Matrix.det_conj_of_mul_eq_one (N := A) α.V_mul_U α.U_mul_V, α.V_mul_mul_U α hA,
    det_blockDiagonal']
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (Matrix.det_kronecker _ _).trans (by simp)

/-- **Characteristic polynomial factorization**: the spectrum of an equivariant `A`, with
multiplicities, is the union over labels of `dᵢ` copies of the spectrum of the block `Aᵢ`. -/
theorem charpoly_eq_prod [Infinite K] {A : Matrix n n K} (hA : Intertwines ρ ρ A) :
    A.charpoly = ∏ i, (α.block α A i).charpoly ^ d i := by
  refine Polynomial.funext fun t => ?_
  have hs : ∀ (q : Type _) [Fintype q] [DecidableEq q], Matrix.scalar q t = t • (1 : Matrix q q K) :=
    fun q _ _ => by ext; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Matrix.eval_charpoly, Polynomial.eval_prod, hs,
    α.det_eq_prod ((Intertwines.one.smul t).sub hA)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_pow, Matrix.eval_charpoly, block_sub, block_smul, block_one]
  congr 2
  ext; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- The multiplicity is the trace of the diagonal matrix unit. -/
theorem trace_E (i : ι) (a : Fin (d i)) : (S.E ρ i a a).trace = α.mult i := by
  have : S.E ρ i a a = S.E ρ i a (S.o i) * S.E ρ i (S.o i) a := by
    rw [S.E_mul_same, ite_eq_left rfl]
  rw [this, Matrix.trace_mul_comm, S.E_mul_same, ite_eq_left rfl, ← α.J_mul_L, Matrix.trace_mul_comm,
    α.L_mul_J, Matrix.trace_one, Fintype.card_fin]

/-- `tr Pᵢ = dᵢ · mᵢ`. -/
theorem trace_proj (i : ι) : (S.proj ρ i).trace = d i * α.mult i := by
  simp [UnitSystem.proj, Matrix.trace_sum, α.trace_E]

/-- Dimension count `|n| = ∑ dᵢ mᵢ`. -/
theorem card_eq_sum : Fintype.card n = ∑ i, α.mult i * d i := by
  have h := Matrix.square_of_invertible α.U α.V α.U_mul_V α.V_mul_U
  simpa [Fintype.card_sigma] using h

end Adapted

end UnitSystem

/-- **Existence for every finite group.** Over an algebraically closed field in which `|G|` is
invertible, `K[G]` has a complete system of matrix units (Maschke + Wedderburn–Artin). -/
theorem exists_unitSystem (K G : Type*) [Field K] [IsAlgClosed K] [Group G] [Finite G]
    [NeZero (Nat.card G : K)] :
    ∃ (r : ℕ) (d : Fin r → ℕ), Nonempty (UnitSystem K G (Fin r) d) := by
  classical
  obtain ⟨r, d, hd, ⟨Φ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (MonoidAlgebra K G)
  let σ : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) K := fun i =>
    ((Pi.evalAlgHom K (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i).comp
      Φ.toAlgHom : MonoidAlgebra K G →* _).comp (MonoidAlgebra.of K G)
  have hσ : ∀ i x, hat (σ i) x = Φ x i := fun i x => by
    induction x using MonoidAlgebra.induction_on with
    | of g => rw [hat_of]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl
    | smul c x hx => rw [map_smul, map_smul, hx]; rfl
  refine ⟨r, d, ⟨{
    σ := σ
    e := fun i a b => Φ.symm (Pi.single i (Matrix.single a b 1))
    pos := hd
    mul_same := fun i a b c c' => ?_
    mul_ne := fun i j hij a b c c' => ?_
    sum_one := ?_
    of_mul := fun g i a b => ?_
    hat_same := fun i a b => ?_
    hat_ne := fun i j hij a b => ?_ }⟩⟩
  · rw [← map_mul, ← Pi.single_mul]
    split_ifs with h
    · subst h; simp
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h]; simp
  · rw [← map_mul]
    have : (Pi.single i (Matrix.single a b (1 : K)) *
        Pi.single j (Matrix.single c c' (1 : K)) :
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) = 0 := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [Pi.single_eq_of_ne hij]
      · simp [Pi.single_eq_of_ne hk]
    rw [this, map_zero]
  · simp only [← map_sum]
    rw [← map_one Φ.symm]
    congr 1
    funext k
    rw [Finset.sum_apply]
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · simp only [Pi.single_eq_same]
      exact Matrix.sum_single_one
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · simp
  · apply Φ.injective
    simp only [map_mul, map_sum, map_smul, AlgEquiv.apply_symm_apply]
    funext k
    by_cases hk : k = i
    · subst hk
      ext x y
      simp only [σ, Pi.mul_apply, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply]
      by_cases hby : b = y <;> simp [hby]
    · simp [Pi.single_eq_of_ne hk]
  · rw [hσ]; simp
  · rw [hσ]; simp [Pi.single_eq_of_ne hij]

end D4OrbitSchur
