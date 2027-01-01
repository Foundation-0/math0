import Mathlib

/-!
# The complementary coset bound on a finite set

Status: uncompiled_source
Target: openai/math, lean/ComparatorChallenges/PartialPermutation.lean:1-116.
The definitions on lines 9-108 and the target on line 110 are preserved.

Adapted from openai/math under Apache-2.0 (see LICENSE).
Revision: a2bbc6fd79ca59f967fa6599169d1e688ca75185
Source: lean/OAI/RepresentationTheory/PartialPermutation/
Source tree: 1adb958b837e9dfca11adfef9c0ead6f83d8b9a7

Changes: combine the required proofs in dependency order, replace internal
imports with the preceding proofs, and isolate each original scope in a section.
The separate results on total variation and on the special case of Fin n
are omitted. Each source range below identifies the corresponding original body.

The argument uses matrix coefficient orthogonality, subgroup projections and
commuting matrix actions to estimate Fourier energy by a sum of local reciprocal
degrees. For symmetric groups, the Specht representations identify the types.
A summable majorant for reciprocal tableau counts then controls the supremum.
The final operator norm estimate uses the squared Hilbert-Schmidt norm.
-/

-- The upstream project uses explicit binders throughout.

-- Model.lean:3-113
section
namespace OAI

open scoped Classical BigOperators ComplexConjugate MonoidAlgebra
namespace PartialPermutation
noncomputable section

def IsUnitary {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
def hsNormSq (A : Module.End ℂ V) : ℝ :=
  (LinearMap.trace ℂ V (LinearMap.adjoint A * A)).re

end

def complexFourier {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (f : G → ℂ) : Module.End ℂ V := ∑ g, f g • ρ g

section
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
noncomputable def componentSimple (c : isotypicComponents ℂ[G] ρ.asModule) :
    Submodule ℂ[G] ρ.asModule := c.property.choose

instance components_finite : Finite (isotypicComponents ℂ[G] ρ.asModule) := by
  let : IsNoetherian ℂ[G] ρ.asModule := isNoetherian_of_tower ℂ inferInstance
  infer_instance

end

section
variable (G : Type*) [Group G] [Fintype G]
def regularRep : Representation ℂ G (EuclideanSpace ℂ G) where
  toFun g :=
    { toFun := fun f => WithLp.toLp 2 (fun h => f (g⁻¹ * h))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f h; simp
  map_mul' := by
    intro x y
    ext f h
    change f ((x * y)⁻¹ * h) = f (y⁻¹ * (x⁻¹ * h))
    simp [mul_assoc]

end

section
variable {G : Type*} [Group G] [Fintype G]
abbrev IrreducibleIndex (G : Type*) [Group G] [Fintype G] :=
  isotypicComponents ℂ[G] (regularRep G).asModule

noncomputable instance irreducibleIndex_fintype : Fintype (IrreducibleIndex G) :=
  Fintype.ofFinite _

abbrev irreducibleSpace (c : IrreducibleIndex G) :=
  (Subrepresentation.ofSubmodule' (componentSimple (regularRep G) c)).toSubmodule

abbrev irreducibleDegree (c : IrreducibleIndex G) := Module.finrank ℂ (irreducibleSpace c)

end

def mass {G : Type*} [Fintype G] (f : G → ℝ) : ℝ := ∑ g, f g

def LeftCosetCap {G : Type*} [Group G] [Fintype G]
    (f : G → ℝ) (H : Subgroup G) (B : ℝ) : Prop :=
  by classical exact ∀ g, ∑ h : H, f (g * h) ≤ B / H.index

def blockSubgroup {X : Type*} (M : Set X) : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ x, x ∉ M → g x = x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x hx
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    simp [Equiv.Perm.mul_apply, hh x hx, hg x hx]
  inv_mem' := by
    intro g hg x hx
    exact ((Equiv.eq_symm_apply g).mpr (hg x hx)).symm

def inverseDegreeSum (G : Type*) [Group G] [Fintype G] (u : ℝ) : ℝ :=
  ∑ c : IrreducibleIndex G, (irreducibleDegree c : ℝ)^(-u)

def symmetricInverseDegreeSum (n : ℕ) (u : ℝ) : ℝ :=
  inverseDegreeSum (Equiv.Perm (Fin n)) u

def symmetricDegreeConstant (u : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = symmetricInverseDegreeSum n u}

def ComplementaryCosetsFiniteStatement : Prop :=
  ∀ (X : Type*) [Fintype X] [DecidableEq X] (b : ℕ) (_ : 0 < b) (M : Fin b → Set X),
    (∀ i, (M i).Nonempty) →
    Pairwise (fun i j => Disjoint (M i) (M j)) → (⋃ i, M i) = Set.univ →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ (Equiv.Perm X) V),
      Representation.IsIrreducible ρ → IsUnitary ρ →
      ∀ (f : Equiv.Perm X → ℝ) (B u : ℝ),
      (∀ g, 0 ≤ f g) → mass f ≤ 1 → 0 < u →
      (∀ i, LeftCosetCap f (blockSubgroup (M i)) B) →
      (hsNormSq (complexFourier ρ (fun g => f g)) ≤
        b * B * symmetricDegreeConstant u *
          (Module.finrank ℂ V : ℝ)^(-1+(u+2)/(b : ℝ))) ∧
      (‖LinearMap.toContinuousLinearMap (complexFourier ρ (fun g => f g))‖^2 ≤
        b * B * symmetricDegreeConstant u *
          (Module.finrank ℂ V : ℝ)^(-1+(u+2)/(b : ℝ)))

end
end PartialPermutation

end OAI
end

-- SchurAverage.lean:3-70
section
namespace OAI

section

open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra

namespace PartialPermutation

section SchurAverage
variable {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]

noncomputable def conjugateAverage (A : Module.End ℂ V) : Module.End ℂ V :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρ g * A * ρ g⁻¹

omit [FiniteDimensional ℂ V] [Representation.IsIrreducible ρ] in
lemma conjugateAverage_eq_averageMap (A : Module.End ℂ V) :
    conjugateAverage ρ A =
      letI := invertibleOfNonzero (show (Fintype.card G : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
      (ρ.linHom ρ).averageMap A := by
  let := invertibleOfNonzero (show (Fintype.card G : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  simp [conjugateAverage, Representation.averageMap, GroupAlgebra.average,
    Representation.linHom_apply, ← Module.End.mul_eq_comp, mul_assoc]

lemma conjugateAverage_scalar (A : Module.End ℂ V) :
    ∃ c : ℂ, conjugateAverage ρ A = c • (1 : Module.End ℂ V) := by
  let := invertibleOfNonzero (show (Fintype.card G : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  let F : (ρ.linHom ρ).invariants :=
    ⟨(ρ.linHom ρ).averageMap A, (ρ.linHom ρ).averageMap_invariant A⟩
  let T := Representation.invariantsEquivIntertwiningMap ρ ρ F
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ) |>.surjective T
  refine ⟨c, ?_⟩
  rw [Representation.IntertwiningMap.algebraMap_apply] at hc
  have h := congrArg Representation.IntertwiningMap.toLinearMap hc
  change c • (1 : Module.End ℂ V) = (ρ.linHom ρ).averageMap A at h
  rw [conjugateAverage_eq_averageMap]
  exact h.symm

omit [FiniteDimensional ℂ V] [Representation.IsIrreducible ρ] in
lemma trace_conjugateAverage (A : Module.End ℂ V) :
    LinearMap.trace ℂ V (conjugateAverage ρ A) = LinearMap.trace ℂ V A := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht (g : G) : LinearMap.trace ℂ V (ρ g * A * ρ g⁻¹) = LinearMap.trace ℂ V A := by
    rw [LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
  simp [conjugateAverage, ht, hc]

lemma conjugateAverage_eq_trace (A : Module.End ℂ V) :
    conjugateAverage ρ A =
      (LinearMap.trace ℂ V A / (Module.finrank ℂ V : ℂ)) • (1 : Module.End ℂ V) := by
  obtain ⟨c, hc⟩ := conjugateAverage_scalar ρ A
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    have : Nontrivial V := by
      have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
      exact ρ.asModuleEquiv.symm.toEquiv.nontrivial
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have ht := trace_conjugateAverage ρ A
  rw [hc, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  rw [hc, ← ht, mul_div_cancel_right₀ _ hd]

end SchurAverage
end PartialPermutation

end

end OAI
end

-- MatrixCoefficients.lean:5-74
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra

namespace PartialPermutation

section MatrixCoefficients
variable {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsUnitary ρ) [Representation.IsIrreducible ρ]
include hρ

lemma matrixCoefficient_orthogonality (x y u v : V) :
    (Fintype.card G : ℂ)⁻¹ * ∑ g, inner ℂ x (ρ g u) * conj (inner ℂ y (ρ g v)) =
      (inner ℂ v u / (Module.finrank ℂ V : ℂ)) * inner ℂ x y := by
  have h := congrArg (fun A : Module.End ℂ V => inner ℂ x (A y))
    (conjugateAverage_eq_trace ρ (InnerProductSpace.rankOne ℂ u v).toLinearMap)
  have hu (g : G) : inner ℂ v (ρ g⁻¹ y) = conj (inner ℂ y (ρ g v)) := by
    rw [← inner_conj_symm]
    have ht := hρ g v (ρ g⁻¹ y)
    simpa using ht.symm
  simpa [conjugateAverage, LinearMap.sum_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.trace_rankOne, inner_smul_right, inner_sum, hu, mul_comm] using h

lemma normalized_matrixCoefficients_orthonormal {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ V) :
    Orthonormal ℂ (fun p : ι × ι =>
      (Real.sqrt ((Module.finrank ℂ V : ℝ) / Fintype.card G) : ℂ) •
        (WithLp.toLp 2 (fun g : G => conj (inner ℂ (e p.1) (ρ g (e p.2)))))) := by
  classical
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have hD : (0 : ℝ) < Module.finrank ℂ V := by exact_mod_cast Module.finrank_pos (R := ℂ) (M := V)
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hDc : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hNc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (Real.sqrt ((Module.finrank ℂ V : ℝ) / Fintype.card G) : ℂ) ^ 2 =
      (Module.finrank ℂ V : ℂ) / Fintype.card G := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg hD.le hN.le)]
    push_cast
    rfl
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, PiLp.inner_apply, RCLike.inner_apply,
    starRingEnd_self_apply]
  simp_rw [mul_comm (conj (inner ℂ (e q.1) (ρ _ (e q.2))))]
  have h := matrixCoefficient_orthogonality ρ hρ (e p.1) (e q.1) (e p.2) (e q.2)
  have hs : ∑ g : G, inner ℂ (e p.1) (ρ g (e p.2)) *
      conj (inner ℂ (e q.1) (ρ g (e q.2))) =
      (Fintype.card G : ℂ) * ((inner ℂ (e q.2) (e p.2) /
        (Module.finrank ℂ V : ℂ)) * inner ℂ (e p.1) (e q.1)) := by
    rw [← h]
    field_simp
  rw [hs, orthonormal_iff_ite.mp e.orthonormal, orthonormal_iff_ite.mp e.orthonormal]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · have hpq : p = q := Prod.ext h1 h2
    simp only [ite_eq_left, hpq, ← mul_assoc, ← pow_two, ht]
    field_simp
  · simp [h1, h2, Ne.symm h2, Prod.ext_iff]
  · simp [h1, h2, Prod.ext_iff]
  · simp [h1, h2, Prod.ext_iff]

end MatrixCoefficients
end PartialPermutation

end

end OAI
end

-- Characters.lean:4-83
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate

namespace PartialPermutation
open scoped BigOperators ComplexConjugate MonoidAlgebra

noncomputable section
variable {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsUnitary ρ)
include hρ

omit [Fintype G] in
lemma unitary_adjoint (g : G) : LinearMap.adjoint (ρ g) = ρ g⁻¹ := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [LinearMap.adjoint_inner_right]
  have h := hρ g u (ρ g⁻¹ v)
  simpa using h

omit [Fintype G] in
lemma unitary_character_inv (g : G) : ρ.character g⁻¹ = conj (ρ.character g) := by
  let e := stdOrthonormalBasis ℂ V
  rw [Representation.character, Representation.character, ← unitary_adjoint ρ hρ,
    LinearMap.trace_eq_sum_inner _ e, LinearMap.trace_eq_sum_inner _ e, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.adjoint_inner_right, inner_conj_symm]

variable [Representation.IsIrreducible ρ]

lemma character_norm_sq_sum : ∑ g, ‖ρ.character g‖ ^ 2 = (Fintype.card G : ℝ) := by
  let := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by simp [Nat.card_eq_fintype_card])
  have h := Representation.char_orthonormal ρ ρ
  have he : Nonempty (Representation.Equiv ρ ρ) := ⟨Representation.Equiv.refl ρ⟩
  simp only [ite_eq_left he, unitary_character_inv ρ hρ] at h
  have hN : (Nat.card G : ℂ) ≠ 0 := by simp [Nat.card_eq_fintype_card]
  have hsum : (∑ g, ρ.character g * conj (ρ.character g)) = (Nat.card G : ℂ) := by
    simpa [hN, mul_assoc] using congrArg (fun z : ℂ => (Nat.card G : ℂ) * z) h
  have ht := congrArg Complex.re hsum
  simpa only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Complex.natCast_re, Nat.card_eq_fintype_card] using ht

lemma character_kernel_identity :
    complexFourier ρ (fun g => ((Module.finrank ℂ V : ℂ) / Fintype.card G) *
      conj (ρ.character g)) = 1 := by
  classical
  let e := stdOrthonormalBasis ℂ V
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have hD : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext y
  apply ext_inner_left ℂ
  intro x
  simp only [complexFourier, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.one_apply]
  simp only [inner_sum, inner_smul_right, mul_assoc, ← Finset.mul_sum]
  have hs : (Fintype.card G : ℂ)⁻¹ * ∑ g, conj (ρ.character g) * inner ℂ x (ρ g y) =
      (Module.finrank ℂ V : ℂ)⁻¹ * inner ℂ x y := by
    simp_rw [Representation.character, LinearMap.trace_eq_sum_inner _ e, map_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hc (i : Fin (Module.finrank ℂ V)) :=
      matrixCoefficient_orthogonality ρ hρ x (e i) y (e i)
    simp_rw [mul_comm (conj _), hc, div_eq_mul_inv]
    simpa [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun z : ℂ => (Module.finrank ℂ V : ℂ)⁻¹ * z) (e.sum_inner_mul_inner x y)
  rw [div_eq_mul_inv, mul_assoc, hs, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]

end
end PartialPermutation

end

end OAI
end

-- ModuleTransport.lean:3-90
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators

namespace PartialPermutation
noncomputable section

section ModuleTransport
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)

noncomputable def subrepModuleEquiv (σ : Subrepresentation ρ) :
    σ.toRepresentation.asModule ≃ₗ[ℂ[G]] σ.asSubmodule where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    apply Subtype.ext
    change ((σ.toRepresentation.asAlgebraHom a) x).val =
      (ρ.asAlgebraHom a) x.val
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]; rfl
    | add a b ha hb =>
      simp only [map_add]
      change ((σ.toRepresentation.asAlgebraHom a) x).val +
        ((σ.toRepresentation.asAlgebraHom b) x).val = _ + _
      rw [ha, hb]
    | single g c =>
      rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single]
      rfl

lemma subrep_irreducible_iff (σ : Subrepresentation ρ) :
    Representation.IsIrreducible σ.toRepresentation ↔ IsSimpleModule ℂ[G] σ.asSubmodule := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact ⟨fun _ => IsSimpleModule.congr (subrepModuleEquiv ρ σ).symm,
    fun _ => IsSimpleModule.congr (subrepModuleEquiv ρ σ)⟩

noncomputable def subrepEquivOfModuleEquiv (σ τ : Subrepresentation ρ)
    (e : σ.asSubmodule ≃ₗ[ℂ[G]] τ.asSubmodule) :
    Representation.Equiv σ.toRepresentation τ.toRepresentation := by
  let e' := (subrepModuleEquiv ρ σ).trans (e.trans (subrepModuleEquiv ρ τ).symm)
  exact ((Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm
    e'.toLinearMap).ofBijective e'.bijective

noncomputable def moduleEquivOfSubrepEquiv (σ τ : Subrepresentation ρ)
    (e : Representation.Equiv σ.toRepresentation τ.toRepresentation) :
    σ.asSubmodule ≃ₗ[ℂ[G]] τ.asSubmodule := by
  let f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
  let e' := LinearEquiv.ofBijective f e.bijective
  exact (subrepModuleEquiv ρ σ).symm.trans (e'.trans (subrepModuleEquiv ρ τ))

end ModuleTransport

lemma irreducible_equiv_of_character_eq {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (h : ρ.character = σ.character) : Nonempty (Representation.Equiv σ ρ) := by
  classical
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Nat.card_pos (α := G)).ne')
  have hself := Representation.char_orthonormal ρ ρ
  have hother := Representation.char_orthonormal ρ σ
  rw [h] at hself
  rw [h] at hother
  have he : Nonempty (ρ.Equiv ρ) := ⟨Representation.Equiv.refl ρ⟩
  simp only [he, ite_eq_left] at hself
  by_contra hn
  simp only [hn] at hother
  exact one_ne_zero (hself.symm.trans hother)

def OccurringTypes {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :=
  {χ : G → ℂ // ∃ σ : Subrepresentation ρ,
    Representation.IsIrreducible σ.toRepresentation ∧ χ = σ.toRepresentation.character}

end
end PartialPermutation
end

end OAI
end

-- Components.lean:5-85
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators

namespace PartialPermutation
noncomputable section
section Components
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

omit [Fintype G] [FiniteDimensional ℂ V] in
lemma componentSimple_simple (c : isotypicComponents ℂ[G] ρ.asModule) :
    IsSimpleModule ℂ[G] (componentSimple ρ c) := c.property.choose_spec.1

omit [Fintype G] [FiniteDimensional ℂ V] in
lemma componentSimple_component (c : isotypicComponents ℂ[G] ρ.asModule) :
    c.val = isotypicComponent ℂ[G] ρ.asModule (componentSimple ρ c) :=
  c.property.choose_spec.2

noncomputable def componentCharacter (c : isotypicComponents ℂ[G] ρ.asModule) : OccurringTypes ρ :=
  ⟨(Subrepresentation.ofSubmodule' (componentSimple ρ c)).toRepresentation.character,
    Subrepresentation.ofSubmodule' (componentSimple ρ c),
    (subrep_irreducible_iff ρ _).mpr (componentSimple_simple ρ c), rfl⟩

lemma componentCharacter_injective : Function.Injective (componentCharacter ρ) := by
  intro c d h
  let σ := Subrepresentation.ofSubmodule' (componentSimple ρ c)
  let τ := Subrepresentation.ofSubmodule' (componentSimple ρ d)
  have : Representation.IsIrreducible σ.toRepresentation :=
    (subrep_irreducible_iff ρ σ).mpr (componentSimple_simple ρ c)
  have : Representation.IsIrreducible τ.toRepresentation :=
    (subrep_irreducible_iff ρ τ).mpr (componentSimple_simple ρ d)
  obtain ⟨e⟩ := irreducible_equiv_of_character_eq σ.toRepresentation τ.toRepresentation
    (congrArg Subtype.val h)
  apply Subtype.ext
  rw [componentSimple_component ρ c, componentSimple_component ρ d]
  exact (moduleEquivOfSubrepEquiv ρ τ σ e).symm.isotypicComponent_eq

omit [Fintype G] in
lemma componentCharacter_surjective : Function.Surjective (componentCharacter ρ) := by
  intro χ
  obtain ⟨σ, hirr, hχ⟩ := χ.property
  have := hirr
  have : IsSimpleModule ℂ[G] σ.asSubmodule := (subrep_irreducible_iff ρ σ).mp hirr
  let c : isotypicComponents ℂ[G] ρ.asModule :=
    ⟨isotypicComponent ℂ[G] ρ.asModule σ.asSubmodule, σ.asSubmodule, inferInstance, rfl⟩
  have := componentSimple_simple ρ c
  have hs : σ.asSubmodule ≤ c.val := σ.asSubmodule.le_isotypicComponent
  rw [componentSimple_component ρ c] at hs
  obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent ℂ[G] ρ.asModule (componentSimple ρ c))
    σ.asSubmodule hs
  refine ⟨c, Subtype.ext ?_⟩
  change (Subrepresentation.ofSubmodule' (componentSimple ρ c)).toRepresentation.character = χ.val
  rw [hχ]
  exact Representation.char_iso
    (subrepEquivOfModuleEquiv ρ (Subrepresentation.ofSubmodule' (componentSimple ρ c)) σ e.symm)

noncomputable def componentTypeEquiv : isotypicComponents ℂ[G] ρ.asModule ≃ OccurringTypes ρ :=
  Equiv.ofBijective (componentCharacter ρ)
    ⟨componentCharacter_injective ρ, componentCharacter_surjective ρ⟩

instance occurringTypes_finite : Finite (OccurringTypes ρ) :=
  Finite.of_surjective (componentCharacter ρ) (componentCharacter_surjective ρ)

lemma card_components_eq_types :
    Nat.card (isotypicComponents ℂ[G] ρ.asModule) = Nat.card (OccurringTypes ρ) :=
  Nat.card_congr (componentTypeEquiv ρ)

end Components

end
end PartialPermutation

end

end OAI
end

-- CentralKernels.lean:4-113
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators

namespace PartialPermutation
noncomputable section
open scoped MonoidAlgebra BigOperators

section CentralFourier
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

omit [FiniteDimensional ℂ V] in
lemma centralFourier_commute (a : G → ℂ)
    (ha : ∀ g h, a (g * h) = a (h * g)) (g : G) :
    complexFourier ρ a * ρ g = ρ g * complexFourier ρ a := by
  classical
  simp only [complexFourier, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, ← map_mul]
  calc
    _ = ∑ h : G, a (g * h * g⁻¹) • ρ (g * h * g⁻¹ * g) := by
      exact (Fintype.sum_equiv (Equiv.mulLeft g |>.trans (Equiv.mulRight g⁻¹)) _ _
        (fun h => rfl)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [ha (g * h) g⁻¹]
      simp [mul_assoc]

lemma centralFourier_scalar [Representation.IsIrreducible ρ] (a : G → ℂ)
    (ha : ∀ g h, a (g * h) = a (h * g)) :
    ∃ c : ℂ, complexFourier ρ a = c • (1 : Module.End ℂ V) := by
  let T : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := complexFourier ρ a
      isIntertwining' := fun g => by
        simpa only [Module.End.mul_eq_comp] using centralFourier_commute ρ a ha g }
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ) |>.surjective T
  refine ⟨c, ?_⟩
  rw [Representation.IntertwiningMap.algebraMap_apply] at hc
  exact (congrArg Representation.IntertwiningMap.toLinearMap hc).symm

end CentralFourier

def centralCharacterKernel {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) : ℂ :=
  (Module.finrank ℂ V : ℂ) / Fintype.card G * ρ.character g⁻¹

lemma centralCharacterKernel_comm {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g h : G) :
    centralCharacterKernel ρ (g * h) = centralCharacterKernel ρ (h * g) := by
  simp only [centralCharacterKernel, mul_inv_rev]
  rw [Representation.char_mul_comm]

lemma centralCharacterKernel_fourier {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] :
    complexFourier σ (centralCharacterKernel ρ) =
      if Nonempty (Representation.Equiv ρ σ) then 1 else 0 := by
  classical
  obtain ⟨c, hc⟩ := centralFourier_scalar σ (centralCharacterKernel ρ)
    (centralCharacterKernel_comm ρ)
  have : Nontrivial W := IsSimpleModule.nontrivial ℂ[G] σ.asModule
  have hD : (Module.finrank ℂ W : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := W)).ne'
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Nat.card_pos (α := G)).ne')
  have ht := congrArg (LinearMap.trace ℂ W) hc
  have ho := Representation.char_orthonormal σ ρ
  have htrace : LinearMap.trace ℂ W (complexFourier σ (centralCharacterKernel ρ)) =
      (Module.finrank ℂ V : ℂ) *
        (if Nonempty (Representation.Equiv ρ σ) then 1 else 0) := by
    simp only [complexFourier, map_sum, map_smul, smul_eq_mul, centralCharacterKernel]
    change (∑ g, (Module.finrank ℂ V : ℂ) / Fintype.card G *
      ρ.character g⁻¹ * σ.character g) = _
    calc
      _ = (Module.finrank ℂ V : ℂ) * ((Fintype.card G : ℂ)⁻¹ *
          ∑ g, σ.character g * ρ.character g⁻¹) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        ring
      _ = _ := by rw [Fintype.card_eq_nat_card, ho]
  rw [htrace, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  split_ifs with he
  · obtain ⟨e⟩ := he
    have hd := e.toLinearEquiv.finrank_eq
    have hcd : c = 1 := by
      rw [ite_eq_left ⟨e⟩, mul_one, hd] at ht
      apply (mul_right_cancel₀ hD)
      simpa using ht.symm
    simpa [hcd] using hc
  · have hcd : c = 0 := by
      rw [ite_eq_right he, mul_zero] at ht
      exact (mul_eq_zero.mp ht.symm).resolve_right hD
    simpa [hcd] using hc

end
end PartialPermutation
end

end OAI
end

-- CompleteKernels.lean:5-101
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators

namespace PartialPermutation
noncomputable section
open scoped MonoidAlgebra BigOperators

section CompleteKernels
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

def componentRep (c : isotypicComponents ℂ[G] ρ.asModule) :=
  (Subrepresentation.ofSubmodule' (componentSimple ρ c)).toRepresentation

instance componentRep_irreducible (c : isotypicComponents ℂ[G] ρ.asModule) :
    Representation.IsIrreducible (componentRep ρ c) :=
  (subrep_irreducible_iff ρ _).mpr (componentSimple_simple ρ c)

lemma componentRep_equiv_iff (c d : isotypicComponents ℂ[G] ρ.asModule) :
    Nonempty (Representation.Equiv (componentRep ρ c) (componentRep ρ d)) ↔ c = d := by
  constructor
  · rintro ⟨e⟩
    apply componentCharacter_injective ρ
    exact Subtype.ext (Representation.char_iso e)
  · rintro rfl
    exact ⟨Representation.Equiv.refl _⟩

omit [FiniteDimensional ℂ V] in
lemma complexFourier_subrep (σ : Subrepresentation ρ) (a : G → ℂ) (x : σ) :
    ((complexFourier σ.toRepresentation a x : σ) : V) = complexFourier ρ a x := by
  simp only [complexFourier, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Submodule.coe_smul]
  rfl

omit [FiniteDimensional ℂ V] in
lemma complexFourier_sum {ι : Type*} [Fintype ι] (a : ι → G → ℂ) :
    complexFourier ρ (fun g => ∑ i, a i g) = ∑ i, complexFourier ρ (a i) := by
  simp only [complexFourier, Finset.sum_smul]
  exact Finset.sum_comm

lemma sum_character_kernels_identity
    [Fintype (isotypicComponents ℂ[G] ρ.asModule)] :
    complexFourier ρ (fun g => ∑ c, centralCharacterKernel (componentRep ρ c) g) = 1 := by
  classical
  let K : G → ℂ := fun g => ∑ c, centralCharacterKernel (componentRep ρ c) g
  have hs (σ : Subrepresentation ρ) [Representation.IsIrreducible σ.toRepresentation] :
      complexFourier σ.toRepresentation K = 1 := by
    let χ : OccurringTypes ρ := ⟨σ.toRepresentation.character, σ, inferInstance, rfl⟩
    obtain ⟨c, hc⟩ := componentCharacter_surjective ρ χ
    have he : Nonempty (Representation.Equiv (componentRep ρ c) σ.toRepresentation) := by
      exact irreducible_equiv_of_character_eq σ.toRepresentation (componentRep ρ c)
        (congrArg Subtype.val hc).symm
    rw [complexFourier_sum]
    rw [Finset.sum_eq_single c]
    · rw [centralCharacterKernel_fourier, ite_eq_left he]
    · intro d _ hdc
      rw [centralCharacterKernel_fourier, ite_eq_right]
      rintro ⟨e⟩
      obtain ⟨ec⟩ := he
      exact hdc ((componentRep_equiv_iff ρ d c).mp ⟨e.trans ec.symm⟩)
    · simp
  let E (S : {S : Submodule ℂ[G] ρ.asModule // IsSimpleModule ℂ[G] S}) : Submodule ℂ V :=
    S.val.restrictScalars ℂ
  have htop : (⨆ S, E S) = ⊤ := by
    change (⨆ S : {S : Submodule ℂ[G] ρ.asModule // IsSimpleModule ℂ[G] S},
      S.val.restrictScalars ℂ) = ⊤
    rw [← Submodule.restrictScalars_iSup]
    have ht : (⨆ S : {S : Submodule ℂ[G] ρ.asModule // IsSimpleModule ℂ[G] S}, S.val) = ⊤ :=
      (sSup_eq_iSup' {S : Submodule ℂ[G] ρ.asModule | IsSimpleModule ℂ[G] S}).symm.trans
        (IsSemisimpleModule.sSup_simples_eq_top ℂ[G] ρ.asModule)
    rw [ht, Submodule.restrictScalars_top]
  have hker : (⊤ : Submodule ℂ V) ≤ LinearMap.ker (complexFourier ρ K - 1) := by
    rw [← htop]
    refine iSup_le fun S => ?_
    intro x hx
    let σ := Subrepresentation.ofSubmodule' S.val
    have : Representation.IsIrreducible σ.toRepresentation :=
      (subrep_irreducible_iff ρ σ).mpr S.property
    have ht := congrArg (fun A : Module.End ℂ σ.toSubmodule => ((A ⟨x, hx⟩ : σ.toSubmodule) : V)) (hs σ)
    rw [complexFourier_subrep] at ht
    simpa using sub_eq_zero.mpr ht
  ext x
  have hx := hker (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V))
  simpa [LinearMap.mem_ker, sub_eq_zero] using hx

end CompleteKernels
end
end PartialPermutation

end

end OAI
end

-- RegularRepresentation.lean:4-39
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

namespace PartialPermutation
noncomputable section
variable (G : Type*) [Group G] [Fintype G]

omit [Fintype G] in
@[simp] lemma regularRep_apply (g h : G) (f : EuclideanSpace ℂ G) :
    regularRep G g f h = f (g⁻¹ * h) := rfl

lemma regularRep_unitary (g : G) (f k : EuclideanSpace ℂ G) :
    inner ℂ (regularRep G g f) (regularRep G g k) = inner ℂ f k := by
  simp only [PiLp.inner_apply, regularRep_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun h => rfl)

def deltaOne : EuclideanSpace ℂ G := WithLp.toLp 2 (fun g => if g = 1 then 1 else 0)

omit [Fintype G] in
lemma regularRep_delta (g h : G) :
    regularRep G g (deltaOne G) h = if h = g then 1 else 0 := by
  change (if g⁻¹ * h = 1 then (1 : ℂ) else 0) = if h = g then 1 else 0
  simp [inv_mul_eq_one, eq_comm]

end
end PartialPermutation

end

end OAI
end

-- Plancherel.lean:6-151
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

namespace PartialPermutation
noncomputable section
open scoped BigOperators MonoidAlgebra Classical

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
lemma componentRep_unitary {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : IsUnitary ρ)
    (c : isotypicComponents ℂ[G] ρ.asModule) : IsUnitary (componentRep ρ c) := by
  intro g x y
  exact hρ g x.val y.val

lemma complexFourier_regular_delta (a : G → ℂ) (g : G) :
    complexFourier (regularRep G) a (deltaOne G) g = a g := by
  simp [complexFourier, deltaOne, inv_mul_eq_one, eq_comm]

abbrev irreducibleRep (c : IrreducibleIndex G) := componentRep (regularRep G) c

lemma irreducibleRep_unitary (c : IrreducibleIndex G) :
    IsUnitary (G := G) (V := irreducibleSpace c) (irreducibleRep c) :=
  componentRep_unitary (regularRep G) (regularRep_unitary G) c

lemma regular_character_identity (g : G) :
    ∑ c : IrreducibleIndex G, (irreducibleDegree c : ℂ) * (irreducibleRep c).character g =
      if g = 1 then (Fintype.card G : ℂ) else 0 := by
  have ht := congrArg (fun A : Module.End ℂ (EuclideanSpace ℂ G) => A (deltaOne G) g⁻¹)
    (sum_character_kernels_identity (regularRep G))
  rw [complexFourier_regular_delta] at ht
  change (∑ c : IrreducibleIndex G, centralCharacterKernel (irreducibleRep c) g⁻¹) =
    (deltaOne G) g⁻¹ at ht
  simp only [centralCharacterKernel, inv_inv] at ht
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht' := congrArg (fun z : ℂ => (Fintype.card G : ℂ) * z) ht
  simp only [Finset.mul_sum] at ht'
  convert ht' using 1
  · apply Finset.sum_congr rfl
    intro c _
    change _ = (Fintype.card G : ℂ) *
      ((irreducibleDegree c : ℂ) / Fintype.card G * (irreducibleRep c).character g)
    field_simp
  · change (if g = 1 then (Fintype.card G : ℂ) else 0) =
      (Fintype.card G : ℂ) * (if g⁻¹ = 1 then 1 else 0)
    simp only [inv_eq_one]
    split_ifs <;> simp

lemma sum_regular_character_kernels (g : G) :
    ∑ c : IrreducibleIndex G, centralCharacterKernel (irreducibleRep c) g =
      if g = 1 then 1 else 0 := by
  have ht := congrArg (fun A : Module.End ℂ (EuclideanSpace ℂ G) => A (deltaOne G) g)
    (sum_character_kernels_identity (regularRep G))
  rw [complexFourier_regular_delta] at ht
  exact ht

lemma irreducibleRep_complete {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] :
    ∃! c : IrreducibleIndex G, Nonempty (Representation.Equiv (irreducibleRep c) ρ) := by
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have hex : ∃ c : IrreducibleIndex G, Nonempty (Representation.Equiv (irreducibleRep c) ρ) := by
    by_contra hn
    push Not at hn
    have hs : complexFourier ρ (fun g => ∑ c : IrreducibleIndex G,
        centralCharacterKernel (irreducibleRep c) g) = 1 := by
      simp only [sum_regular_character_kernels]
      simp [complexFourier]
    rw [complexFourier_sum] at hs
    have hz : (∑ c : IrreducibleIndex G, complexFourier ρ
        (centralCharacterKernel (irreducibleRep c))) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      rw [centralCharacterKernel_fourier, ite_eq_right (fun ⟨e⟩ => (hn c).false e)]
    rw [hz] at hs
    exact zero_ne_one hs
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, hc, ?_⟩
  intro d hd
  obtain ⟨e⟩ := hc
  obtain ⟨f⟩ := hd
  exact (componentRep_equiv_iff (regularRep G) d c).mp ⟨f.trans e.symm⟩

lemma trace_fourier_energy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : IsUnitary ρ) (a : G → ℂ) :
    LinearMap.trace ℂ V (LinearMap.adjoint (complexFourier ρ a) * complexFourier ρ a) =
      ∑ h, ∑ g, conj (a h) * a g * ρ.character (h⁻¹ * g) := by
  have hadj : LinearMap.adjoint (complexFourier ρ a) =
      ∑ h, conj (a h) • ρ h⁻¹ := by
    simp only [complexFourier, map_sum, map_smulₛₗ, unitary_adjoint ρ hρ]
  rw [hadj, complexFourier, Finset.sum_mul]
  simp only [map_sum, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_smul,
    smul_eq_mul, ← map_mul, Representation.character]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro g _
  ring

theorem finite_group_plancherel (a : G → ℂ) :
    (Fintype.card G : ℝ) * ∑ g, ‖a g‖^2 =
      ∑ c : IrreducibleIndex G, (irreducibleDegree c : ℝ) *
        hsNormSq (V := irreducibleSpace c) (complexFourier (V := irreducibleSpace c) (irreducibleRep c) a) := by
  have he : ∑ c : IrreducibleIndex G, (irreducibleDegree c : ℂ) *
      LinearMap.trace ℂ (irreducibleSpace c)
        (LinearMap.adjoint (𝕜 := ℂ) (E := irreducibleSpace c) (F := irreducibleSpace c) (complexFourier (V := irreducibleSpace c) (irreducibleRep c) a) *
          complexFourier (V := irreducibleSpace c) (irreducibleRep c) a) =
        (Fintype.card G : ℂ) * ∑ g, conj (a g) * a g := by
    have htrace (c : IrreducibleIndex G) := trace_fourier_energy
      (V := irreducibleSpace c) (irreducibleRep c) (irreducibleRep_unitary c) a
    simp only [htrace, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ h, ∑ g, conj (a h) * a g *
          (∑ c : IrreducibleIndex G, (irreducibleDegree c : ℂ) *
            (irreducibleRep c).character (h⁻¹ * g)) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by
        simp only [regular_character_identity, inv_mul_eq_one]
        simp [mul_comm, mul_left_comm]
  have hre := congrArg Complex.re he
  have hnorm (g : G) : (conj (a g) * a g).re = ‖a g‖^2 := by
    rw [mul_comm, Complex.mul_conj]
    exact Complex.normSq_eq_norm_sq _
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, hnorm, hsNormSq] using hre.symm

end
end PartialPermutation
end

end OAI
end

-- HilbertSchmidt.lean:4-104
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate

namespace PartialPermutation
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

lemma hsNormSq_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ V)
    (A : Module.End ℂ V) : hsNormSq A = ∑ i, ‖A (e i)‖ ^ 2 := by
  rw [hsNormSq, LinearMap.trace_eq_sum_inner _ e, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.End.mul_apply, LinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (A (e i))

lemma hsNormSq_nonneg (A : Module.End ℂ V) : 0 ≤ hsNormSq A := by
  rw [hsNormSq_eq_sum (stdOrthonormalBasis ℂ V)]
  positivity

open scoped Matrix.Norms.Frobenius in

lemma hsNormSq_eq_matrix_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ V) (A : Module.End ℂ V) :
    hsNormSq A = ‖LinearMap.toMatrix e.toBasis e.toBasis A‖ ^ 2 := by
  rw [hsNormSq_eq_sum e, Matrix.frobenius_norm_def]
  simp only [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_sq_norm_inner_right (A (e i))]
  apply Finset.sum_congr rfl
  intro j _
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply, e.coe_toBasis_repr_apply]

lemma hsNormSq_adjoint (A : Module.End ℂ V) : hsNormSq (LinearMap.adjoint A) = hsNormSq A := by
  unfold hsNormSq
  rw [LinearMap.adjoint_adjoint, LinearMap.trace_mul_comm]

lemma hsNormSq_projection_left (W : Submodule ℂ V) (A : Module.End ℂ V) :
    hsNormSq (W.starProjection.toLinearMap * A) ≤ hsNormSq A := by
  rw [hsNormSq_eq_sum (stdOrthonormalBasis ℂ V), hsNormSq_eq_sum (stdOrthonormalBasis ℂ V)]
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le _) 2

lemma adjoint_mul_eq (A B : Module.End ℂ V) :
    LinearMap.adjoint (A * B) = LinearMap.adjoint B * LinearMap.adjoint A :=
  LinearMap.adjoint_comp A B

lemma adjoint_projection_eq (W : Submodule ℂ V) :
    LinearMap.adjoint W.starProjection.toLinearMap = W.starProjection.toLinearMap := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [LinearMap.adjoint_inner_right]
  exact W.inner_starProjection_left_eq_right u v

lemma hsNormSq_projection_right (W : Submodule ℂ V) (A : Module.End ℂ V) :
    hsNormSq (A * W.starProjection.toLinearMap) ≤ hsNormSq A := by
  rw [← hsNormSq_adjoint (A * _), adjoint_mul_eq, adjoint_projection_eq,
    ← hsNormSq_adjoint A]
  exact hsNormSq_projection_left W _

open scoped Matrix.Norms.Frobenius in

lemma hsNormSq_mul_le (A B : Module.End ℂ V) :
    hsNormSq (A * B) ≤ hsNormSq A * hsNormSq B := by
  let e := stdOrthonormalBasis ℂ V
  rw [hsNormSq_eq_matrix_norm_sq e, hsNormSq_eq_matrix_norm_sq e,
    hsNormSq_eq_matrix_norm_sq e, LinearMap.toMatrix_mul]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.frobenius_norm_mul (LinearMap.toMatrix e.toBasis e.toBasis A)
      (LinearMap.toMatrix e.toBasis e.toBasis B)) 2

open scoped Matrix.Norms.Frobenius in

lemma hsNormSq_sum_le {ι : Type*} [Fintype ι] (A : ι → Module.End ℂ V) :
    hsNormSq (∑ i, A i) ≤ (Fintype.card ι : ℝ) * ∑ i, hsNormSq (A i) := by
  classical
  let e := stdOrthonormalBasis ℂ V
  simp_rw [hsNormSq_eq_matrix_norm_sq e]
  rw [map_sum]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (f := fun _ : ι => (1 : ℝ))
    (g := fun i => ‖LinearMap.toMatrix e.toBasis e.toBasis (A i)‖ ^ 2)
    (r := fun i => ‖LinearMap.toMatrix e.toBasis e.toBasis (A i)‖)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
  simpa using h

end
end PartialPermutation

end

end OAI
end

-- FourierBessel.lean:5-58
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate

namespace PartialPermutation
open scoped BigOperators ComplexConjugate MonoidAlgebra

noncomputable section

lemma fourier_bessel {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsUnitary ρ) [Representation.IsIrreducible ρ]
    (f : G → ℂ) :
    (Module.finrank ℂ V : ℝ) * hsNormSq (complexFourier ρ f) ≤
      (Fintype.card G : ℝ) * ∑ g, ‖f g‖ ^ 2 := by
  classical
  let e := stdOrthonormalBasis ℂ V
  let t := Real.sqrt ((Module.finrank ℂ V : ℝ) / Fintype.card G)
  let v := fun p : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V) =>
    (t : ℂ) • WithLp.toLp 2 (fun g : G => conj (inner ℂ (e p.1) (ρ g (e p.2))))
  have hv : Orthonormal ℂ v := normalized_matrixCoefficients_orthonormal ρ hρ e
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ht : t ^ 2 = (Module.finrank ℂ V : ℝ) / Fintype.card G :=
    Real.sq_sqrt (by positivity)
  have inner_eq (p : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) :
      inner ℂ (v p) (WithLp.toLp 2 f) =
        (t : ℂ) * inner ℂ (e p.1) (complexFourier ρ f (e p.2)) := by
    simp [v, complexFourier, PiLp.inner_apply, RCLike.inner_apply, LinearMap.sum_apply]
  have h := hv.sum_inner_products_le (WithLp.toLp 2 f) (s := Finset.univ)
  simp only [PiLp.norm_sq_eq_of_L2] at h
  simp only [inner_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ t from Real.sqrt_nonneg _), mul_pow] at h
  rw [← Finset.mul_sum, ht, Fintype.sum_prod_type] at h
  have hs : ∑ i, ∑ j, ‖inner ℂ (e i) (complexFourier ρ f (e j))‖ ^ 2 =
      hsNormSq (complexFourier ρ f) := by
    rw [Finset.sum_comm, hsNormSq_eq_sum e]
    exact Finset.sum_congr rfl (fun j _ => e.sum_sq_norm_inner_right _)
  rw [hs] at h
  have h' := mul_le_mul_of_nonneg_left h hN.le
  calc
    _ = (Fintype.card G : ℝ) *
        ((Module.finrank ℂ V : ℝ) / Fintype.card G * hsNormSq (complexFourier ρ f)) := by
      field_simp
    _ ≤ _ := h'

end
end PartialPermutation

end

end OAI
end

-- CosetCaps.lean:4-73
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

namespace PartialPermutation

section CosetCap
variable {G : Type*} [Group G] [Fintype G]

lemma sum_mul_le_of_leftCosetCap (f F : G → ℝ) (H : Subgroup G) (B : ℝ)
    (hcap : LeftCosetCap f H B) (hF : ∀ g, 0 ≤ F g)
    (hinv : ∀ (g : G) (h : H), F (g * h) = F g) :
    ∑ g, f g * F g ≤ B / Fintype.card G * ∑ g, F g := by
  classical
  have hsum (h : H) : ∑ g, f (g * h) * F g = ∑ g, f g * F g := by
    apply Fintype.sum_equiv (Equiv.mulRight (h : G))
    intro g
    change f (g * h) * F g = f (g * h) * F (g * h)
    rw [hinv]
  have havg : (Fintype.card H : ℝ) * (∑ g, f g * F g) =
      ∑ g, (∑ h : H, f (g * h)) * F g := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [hsum]
  have hc : (H.index : ℝ) * (Fintype.card H : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using H.index_mul_card)
  have hh : 0 < (Fintype.card H : ℝ) := by positivity
  have hg : 0 < (Fintype.card G : ℝ) := by positivity
  have hi : 0 < (H.index : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) H.index
    nlinarith
  have h : (Fintype.card H : ℝ) * (∑ g, f g * F g) ≤
      (B / H.index) * ∑ g, F g := by
    rw [havg, Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hcap g) (hF g)
  calc
    ∑ g, f g * F g ≤ ((B / H.index) * ∑ g, F g) / Fintype.card H := by
      apply (le_div_iff₀ hh).mpr
      simpa only [mul_comm] using h
    _ = B / Fintype.card G * ∑ g, F g := by
      rw [← hc]
      field_simp

lemma norm_sum_weighted_sq_le {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (c : ι → ℂ) :
    ‖∑ i, (p i : ℂ) * c i‖ ^ 2 ≤ (∑ i, p i) * ∑ i, p i * ‖c i‖ ^ 2 := by
  have hn : ‖∑ i, (p i : ℂ) * c i‖ ≤ ∑ i, p i * ‖c i‖ := by
    calc
      _ ≤ ∑ i, ‖(p i : ℂ) * c i‖ := norm_sum_le _ _
      _ = _ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _)]
  have hnonneg : 0 ≤ ∑ i, p i * ‖c i‖ := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (norm_nonneg _)
  have hsq : (∑ i, p i * ‖c i‖) ^ 2 ≤ (∑ i, p i) * ∑ i, p i * ‖c i‖ ^ 2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => hp i
    · exact fun i _ => mul_nonneg (hp i) (sq_nonneg _)
    · intro i hi
      nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hsq

end CosetCap
end PartialPermutation

end

end OAI
end

-- ConvolutionKernels.lean:6-179
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
namespace PartialPermutation
open scoped BigOperators ComplexConjugate

noncomputable section

def RightCosetCap {G : Type*} [Group G] [Fintype G]
    (f : G → ℝ) (H : Subgroup G) (B : ℝ) : Prop :=
  by classical exact ∀ g, ∑ h : H, f (h * g) ≤ B / H.index

section
variable {G : Type*} [Group G] [Fintype G]

def leftKernel (H : Subgroup G) (k : H → ℂ) (f : G → ℝ) (g : G) : ℂ :=
  by classical exact ∑ h : H, k h * (f ((h : G)⁻¹ * g) : ℂ)

lemma leftKernel_l2 (H : Subgroup G) (k : H → ℂ) (f : G → ℝ) (B : ℝ)
    (hf : ∀ g, 0 ≤ f g) (hcap : RightCosetCap f H B) :
    ∑ g, ‖leftKernel H k f g‖ ^ 2 ≤
      B / H.index * mass f * ∑ h : H, ‖k h‖ ^ 2 := by
  classical
  have hp (g : G) : ∑ h : H, f ((h : G)⁻¹ * g) ≤ B / H.index := by
    have he : ∑ h : H, f ((h : G)⁻¹ * g) = ∑ h : H, f ((h : G) * g) := by
      exact Fintype.sum_equiv (Equiv.inv H) _ _ (fun h => rfl)
    rw [he]
    exact hcap g
  have hpt (g : G) : ‖leftKernel H k f g‖ ^ 2 ≤
      B / H.index * ∑ h : H, f ((h : G)⁻¹ * g) * ‖k h‖ ^ 2 := by
    have h := norm_sum_weighted_sq_le (fun h : H => f ((h : G)⁻¹ * g))
      (fun h => hf _) k
    change ‖∑ h : H, k h * (f ((h : G)⁻¹ * g) : ℂ)‖ ^ 2 ≤ _
    simp_rw [mul_comm (k _)]
    exact h.trans (mul_le_mul_of_nonneg_right (hp g)
      (Finset.sum_nonneg fun h _ => mul_nonneg (hf _) (sq_nonneg _)))
  calc
    _ ≤ ∑ g, B / H.index * ∑ h : H, f ((h : G)⁻¹ * g) * ‖k h‖ ^ 2 :=
      Finset.sum_le_sum fun g _ => hpt g
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have he (h : H) : ∑ g, f ((h : G)⁻¹ * g) = mass f := by
        exact Fintype.sum_equiv (Equiv.mulLeft (h : G)⁻¹) _ _ (fun g => rfl)
      simp_rw [← Finset.sum_mul, he]
      rw [← Finset.mul_sum, mul_assoc]

lemma complexFourier_leftKernel {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) (k : H → ℂ) (f : G → ℝ) :
    complexFourier ρ (leftKernel H k f) =
      complexFourier (ρ.comp H.subtype) k * complexFourier ρ (fun g => (f g : ℂ)) := by
  classical
  unfold complexFourier leftKernel
  simp_rw [Finset.sum_smul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Fintype.sum_equiv (Equiv.mulLeft (h : G)⁻¹)
  intro g
  simp only [smul_mul_smul_comm, ← map_mul, MonoidHom.comp_apply, Equiv.coe_mulLeft,
    Subgroup.subtype_apply, mul_inv_cancel_left]

lemma kernel_hs_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : IsUnitary ρ)
    [Representation.IsIrreducible ρ] (H : Subgroup G) (k : H → ℂ)
    (d : ℕ) (hk : ∑ h : H, ‖k h‖ ^ 2 = (d : ℝ)^2 / Fintype.card H)
    (f : G → ℝ) (B : ℝ) (hf : ∀ g, 0 ≤ f g) (hcap : RightCosetCap f H B) :
    (Module.finrank ℂ V : ℝ) *
      hsNormSq (complexFourier (ρ.comp H.subtype) k * complexFourier ρ (fun g => f g)) ≤
      B * mass f * (d : ℝ)^2 := by
  classical
  have hc : (H.index : ℝ) * (Fintype.card H : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using H.index_mul_card)
  have hi : (H.index : ℝ) ≠ 0 := by
    exact_mod_cast H.index_ne_zero_of_finite
  have hh : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card G : ℝ) * ∑ g, ‖leftKernel H k f g‖ ^ 2 := by
      rw [← complexFourier_leftKernel]
      exact fourier_bessel ρ hρ _
    _ ≤ (Fintype.card G : ℝ) * (B / H.index * mass f * ∑ h : H, ‖k h‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (leftKernel_l2 H k f B hf hcap) (by positivity)
    _ = _ := by rw [hk, ← hc]; field_simp

lemma inverse_rightCap (H : Subgroup G) (f : G → ℝ) (B : ℝ)
    (hcap : LeftCosetCap f H B) : RightCosetCap (fun g => f g⁻¹) H B := by
  intro g
  have he : ∑ h : H, f (((h : G) * g)⁻¹) = ∑ h : H, f (g⁻¹ * h) := by
    apply Fintype.sum_equiv (Equiv.inv H)
    intro h
    simp
  rw [he]
  exact hcap g⁻¹

lemma mass_inverse (f : G → ℝ) : mass (fun g => f g⁻¹) = mass f := by
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => rfl)

lemma complexFourier_adjoint {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : IsUnitary ρ) (f : G → ℂ) :
    LinearMap.adjoint (complexFourier ρ f) = complexFourier ρ (fun g => conj (f g⁻¹)) := by
  unfold complexFourier
  simp only [map_sum, map_smulₛₗ, unitary_adjoint ρ hρ]
  apply Fintype.sum_equiv (Equiv.inv G)
  intro g
  simp

lemma complexFourier_selfAdjoint {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : IsUnitary ρ)
    (f : G → ℂ) (hf : ∀ g, f g⁻¹ = conj (f g)) :
    LinearMap.adjoint (complexFourier ρ f) = complexFourier ρ f := by
  rw [complexFourier_adjoint ρ hρ]
  simp [hf]

lemma kernel_hs_bound_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : IsUnitary ρ)
    [Representation.IsIrreducible ρ] (H : Subgroup G) (k : H → ℂ)
    (d : ℕ) (hk : ∑ h : H, ‖k h‖ ^ 2 = (d : ℝ)^2 / Fintype.card H)
    (hki : ∀ h, k h⁻¹ = conj (k h))
    (f : G → ℝ) (B : ℝ) (hf : ∀ g, 0 ≤ f g) (hcap : LeftCosetCap f H B) :
    (Module.finrank ℂ V : ℝ) *
      hsNormSq (complexFourier ρ (fun g => f g) * complexFourier (ρ.comp H.subtype) k) ≤
      B * mass f * (d : ℝ)^2 := by
  have hi := kernel_hs_bound ρ hρ H k d hk (fun g => f g⁻¹) B
    (fun g => hf _) (inverse_rightCap H f B hcap)
  rw [mass_inverse] at hi
  have hP := complexFourier_selfAdjoint (ρ.comp H.subtype) (fun g => hρ g) k hki
  have hA : LinearMap.adjoint (complexFourier ρ (fun g => (f g⁻¹ : ℂ))) =
      complexFourier ρ (fun g => (f g : ℂ)) := by
    rw [complexFourier_adjoint ρ hρ]
    simp
  rw [← hsNormSq_adjoint (_ * _), adjoint_mul_eq, hA, hP] at hi
  exact hi

lemma projection_kernel_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (W : Submodule ℂ V) (P : Module.End ℂ V)
    (hP : LinearMap.adjoint P = P) (hact : ∀ x ∈ W, P x = x) :
    W.starProjection.toLinearMap * P = W.starProjection.toLinearMap := by
  have he : P * W.starProjection.toLinearMap = W.starProjection.toLinearMap := by
    ext x
    exact hact _ (W.starProjection_apply_mem x)
  have he' := congrArg LinearMap.adjoint he
  simpa only [adjoint_mul_eq, adjoint_projection_eq, hP] using he'

lemma hsNormSq_projection_kernel_left {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (W : Submodule ℂ V)
    (P A : Module.End ℂ V) (hP : LinearMap.adjoint P = P)
    (hact : ∀ x ∈ W, P x = x) :
    hsNormSq (W.starProjection.toLinearMap * A) ≤ hsNormSq (P * A) := by
  have h := hsNormSq_projection_left W (P * A)
  rw [← mul_assoc, projection_kernel_mul W P hP hact] at h
  exact h

lemma hsNormSq_projection_kernel_right {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (W : Submodule ℂ V)
    (P A : Module.End ℂ V) (hP : LinearMap.adjoint P = P)
    (hact : ∀ x ∈ W, P x = x) :
    hsNormSq (A * W.starProjection.toLinearMap) ≤ hsNormSq (A * P) := by
  rw [← hsNormSq_adjoint (A * _), adjoint_mul_eq, adjoint_projection_eq,
    ← hsNormSq_adjoint (A * P), adjoint_mul_eq, hP]
  exact hsNormSq_projection_kernel_left W P (LinearMap.adjoint A) hP hact

end
end
end PartialPermutation

end

end OAI
end

-- ComponentGeometry.lean:3-96
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

namespace PartialPermutation
noncomputable section
section Geometry
variable {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)

def componentSpace (c : isotypicComponents ℂ[G] ρ.asModule) : Submodule ℂ V :=
  c.val.restrictScalars ℂ

omit [Fintype G] [FiniteDimensional ℂ V] in
lemma componentSpace_invariant (c : isotypicComponents ℂ[G] ρ.asModule)
    (g : G) (v : V) (hv : v ∈ componentSpace ρ c) : ρ g v ∈ componentSpace ρ c := by
  have h := c.val.smul_mem (MonoidAlgebra.single g (1 : ℂ)) hv
  change ρ.asAlgebraHom (MonoidAlgebra.single g 1) v ∈ c.val at h
  change ρ g v ∈ c.val
  simpa using h

omit [FiniteDimensional ℂ V] in
lemma iSup_componentSpace : ⨆ c, componentSpace ρ c = ⊤ := by
  change (⨆ c : isotypicComponents ℂ[G] ρ.asModule, c.val.restrictScalars ℂ) = ⊤
  rw [← Submodule.restrictScalars_iSup, ← sSup_eq_iSup', sSup_isotypicComponents,
    Submodule.restrictScalars_top]

omit [Fintype G] in
lemma componentSpace_projection_commute
    (hρ : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    (c : isotypicComponents ℂ[G] ρ.asModule) (g : G) (v : V) :
    ρ g ((componentSpace ρ c).starProjection v) =
      (componentSpace ρ c).starProjection (ρ g v) := by
  have he : (componentSpace ρ c).map (ρ g) = componentSpace ρ c := by
    apply le_antisymm
    · rintro x ⟨v, hv, rfl⟩
      exact componentSpace_invariant ρ c g v hv
    · intro v hv
      exact ⟨ρ g⁻¹ v, componentSpace_invariant ρ c g⁻¹ v hv, by simp⟩
  have hm := ((ρ g).isometryOfInner (hρ g)).map_starProjection (componentSpace ρ c) v
  simpa only [LinearMap.coe_isometryOfInner, LinearMap.isometryOfInner_toLinearMap, he] using hm

omit [Fintype G] in
lemma componentSpace_orthogonal
    (hρ : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) :
    OrthogonalFamily ℂ (fun c => componentSpace ρ c) (fun c => (componentSpace ρ c).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro c d hcd x hx
  apply (Submodule.starProjection_apply_eq_zero_iff (K := componentSpace ρ d)).mp
  let p : ρ.IntertwiningMap ρ :=
    { toLinearMap := (componentSpace ρ d).starProjection.toLinearMap
      isIntertwining' g := by
        ext v
        exact (componentSpace_projection_commute ρ hρ d g v).symm }
  let f := Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ p
  have hi : c.val.IsFullyInvariant := .of_mem_isotypicComponents c.property
  have hmem : f x ∈ c.val := hi f hx
  have hmem' : f x ∈ d.val := (componentSpace ρ d).starProjection_apply_mem x
  have hd : Disjoint c.val d.val :=
    (sSupIndep_isotypicComponents ℂ[G] ρ.asModule).pairwiseDisjoint c.property d.property
      (Subtype.coe_ne_coe.mpr hcd)
  exact Submodule.disjoint_def.mp hd (f x) hmem hmem'

lemma sum_component_projections
    (hρ : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    [Fintype (isotypicComponents ℂ[G] ρ.asModule)] (v : V) :
    ∑ c, (componentSpace ρ c).starProjection v = v :=
  (componentSpace_orthogonal ρ hρ).sum_projection_of_mem_iSup v
    (by rw [iSup_componentSpace]; trivial)

lemma sum_component_norm_sq
    (hρ : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    [Fintype (isotypicComponents ℂ[G] ρ.asModule)] (v : V) :
    ∑ c, ‖(componentSpace ρ c).starProjection v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := (componentSpace_orthogonal ρ hρ).norm_sum
    (fun c => (componentSpace ρ c).orthogonalProjectionOnto v) Finset.univ
  change ‖∑ c, (componentSpace ρ c).starProjection v‖ ^ 2 =
    ∑ c, ‖(componentSpace ρ c).starProjection v‖ ^ 2 at h
  rw [sum_component_projections ρ hρ] at h
  exact h.symm

end Geometry
end
end PartialPermutation

end

end OAI
end

-- IsotypicProjections.lean:5-97
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
namespace PartialPermutation
noncomputable section
section FullProjection
variable {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)

omit [FiniteDimensional ℂ V] in
lemma linearMap_eq_on_simples (A B : Module.End ℂ V)
    (h : ∀ (σ : Subrepresentation ρ) [Representation.IsIrreducible σ.toRepresentation],
      ∀ x : σ, A x = B x) : A = B := by
  let E (S : {S : Submodule ℂ[G] ρ.asModule // IsSimpleModule ℂ[G] S}) : Submodule ℂ V :=
    S.val.restrictScalars ℂ
  have htop : (⨆ S, E S) = ⊤ := by
    change (⨆ S : {S : Submodule ℂ[G] ρ.asModule // IsSimpleModule ℂ[G] S},
      S.val.restrictScalars ℂ) = ⊤
    rw [← Submodule.restrictScalars_iSup]
    have ht : (⨆ S : {S : Submodule ℂ[G] ρ.asModule // IsSimpleModule ℂ[G] S}, S.val) = ⊤ :=
      (sSup_eq_iSup' {S : Submodule ℂ[G] ρ.asModule | IsSimpleModule ℂ[G] S}).symm.trans
        (IsSemisimpleModule.sSup_simples_eq_top ℂ[G] ρ.asModule)
    rw [ht, Submodule.restrictScalars_top]
  have hker : (⊤ : Submodule ℂ V) ≤ LinearMap.ker (A - B) := by
    rw [← htop]
    refine iSup_le fun S => ?_
    intro x hx
    let σ := Subrepresentation.ofSubmodule' S.val
    have : Representation.IsIrreducible σ.toRepresentation :=
      (subrep_irreducible_iff ρ σ).mpr S.property
    exact sub_eq_zero.mpr (h σ ⟨x, hx⟩)
  apply LinearMap.ext
  intro x
  have hx := hker (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V))
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hx

lemma component_kernel_eq_projection (hρ : IsUnitary ρ)
    (c : isotypicComponents ℂ[G] ρ.asModule) :
    complexFourier ρ (centralCharacterKernel (componentRep ρ c)) =
      (componentSpace ρ c).starProjection.toLinearMap := by
  apply linearMap_eq_on_simples ρ
  intro σ hσ x
  have := hσ
  have : IsSimpleModule ℂ[G] σ.asSubmodule := (subrep_irreducible_iff ρ σ).mp hσ
  let d : isotypicComponents ℂ[G] ρ.asModule :=
    ⟨isotypicComponent ℂ[G] ρ.asModule σ.asSubmodule, σ.asSubmodule, inferInstance, rfl⟩
  have hx : (x : V) ∈ componentSpace ρ d :=
    σ.asSubmodule.le_isotypicComponent x.property
  have he : Nonempty (Representation.Equiv (componentRep ρ d) σ.toRepresentation) := by
    have := componentSimple_simple ρ d
    have hs : σ.asSubmodule ≤ d.val := σ.asSubmodule.le_isotypicComponent
    rw [componentSimple_component ρ d] at hs
    obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.mp
      (IsIsotypicOfType.isotypicComponent ℂ[G] ρ.asModule (componentSimple ρ d))
      σ.asSubmodule hs
    exact ⟨subrepEquivOfModuleEquiv ρ _ σ e.symm⟩
  have hi : Nonempty (Representation.Equiv (componentRep ρ c) σ.toRepresentation) ↔ c = d := by
    constructor
    · rintro ⟨e⟩
      obtain ⟨ed⟩ := he
      exact (componentRep_equiv_iff ρ c d).mp ⟨e.trans ed.symm⟩
    · rintro rfl
      exact he
  rw [← complexFourier_subrep ρ σ]
  have ht := centralCharacterKernel_fourier (componentRep ρ c) σ.toRepresentation
  by_cases hcd : c = d
  · subst c
    rw [ite_eq_left he] at ht
    rw [ht]
    exact ((componentSpace ρ d).starProjection_eq_self_iff.mpr hx).symm
  · rw [ite_eq_right (mt hi.mp hcd)] at ht
    rw [ht]
    change 0 = (componentSpace ρ c).starProjection (x : V)
    symm
    apply (Submodule.starProjection_apply_eq_zero_iff (K := componentSpace ρ c)).mpr
    intro y hy
    exact componentSpace_orthogonal ρ hρ hcd ⟨y, hy⟩ ⟨x, hx⟩

end FullProjection
end
end PartialPermutation

end

end OAI
end

-- ProjectionEnergy.lean:6-128
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
namespace PartialPermutation
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

lemma centralCharacterKernel_norm_sq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ G W) [Representation.IsIrreducible τ] (hτ : IsUnitary τ) :
    ∑ g, ‖centralCharacterKernel τ g‖^2 =
      (Module.finrank ℂ W : ℝ)^2 / Fintype.card G := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centralCharacterKernel, unitary_character_inv τ hτ, norm_mul,
    norm_div, Complex.norm_natCast, Complex.norm_conj, mul_pow,
    ← Finset.mul_sum, character_norm_sq_sum τ hτ]
  field_simp

lemma centralCharacterKernel_inv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ G W) (hτ : IsUnitary τ) (g : G) :
    centralCharacterKernel τ g⁻¹ = conj (centralCharacterKernel τ g) := by
  simp [centralCharacterKernel, unitary_character_inv τ hτ]

lemma kernel_hs_global (H : Subgroup G) (k : H → ℂ)
    (d : ℕ) (hk : ∑ h : H, ‖k h‖^2 = (d : ℝ)^2 / Fintype.card H)
    (f : G → ℝ) (B : ℝ) (hf : ∀ g, 0 ≤ f g) (hcap : RightCosetCap f H B) :
    ∑ c : IrreducibleIndex G, (irreducibleDegree c : ℝ) *
      hsNormSq (V := irreducibleSpace c)
        (complexFourier ((irreducibleRep c).comp H.subtype) k *
          complexFourier (irreducibleRep c) (fun g => (f g : ℂ))) ≤
        B * mass f * (d : ℝ)^2 := by
  have hc : (H.index : ℝ) * (Fintype.card H : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using H.index_mul_card)
  have hi : (H.index : ℝ) ≠ 0 := by
    exact_mod_cast H.index_ne_zero_of_finite
  have hh : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card G : ℝ) * ∑ g, ‖leftKernel H k f g‖^2 := by
      rw [finite_group_plancherel]
      apply Finset.sum_congr rfl
      intro c _
      rw [complexFourier_leftKernel]
    _ ≤ (Fintype.card G : ℝ) * (B / H.index * mass f * ∑ h : H, ‖k h‖^2) :=
      mul_le_mul_of_nonneg_left (leftKernel_l2 H k f B hf hcap) (by positivity)
    _ = _ := by rw [hk, ← hc]; field_simp

lemma kernel_hs_global_right (H : Subgroup G) (k : H → ℂ)
    (d : ℕ) (hk : ∑ h : H, ‖k h‖^2 = (d : ℝ)^2 / Fintype.card H)
    (hki : ∀ h, k h⁻¹ = conj (k h))
    (f : G → ℝ) (B : ℝ) (hf : ∀ g, 0 ≤ f g) (hcap : LeftCosetCap f H B) :
    ∑ c : IrreducibleIndex G, (irreducibleDegree c : ℝ) *
      hsNormSq (V := irreducibleSpace c)
        (complexFourier (irreducibleRep c) (fun g => (f g : ℂ)) *
          complexFourier ((irreducibleRep c).comp H.subtype) k) ≤
        B * mass f * (d : ℝ)^2 := by
  have hl := kernel_hs_global H k d hk (fun g => f g⁻¹) B
    (fun g => hf _) (inverse_rightCap H f B hcap)
  rw [mass_inverse] at hl
  convert hl using 1
  apply Finset.sum_congr rfl
  intro c _
  have hP := complexFourier_selfAdjoint (G := H) (V := irreducibleSpace c)
    ((irreducibleRep c).comp H.subtype) (fun (g : H) => irreducibleRep_unitary c g) k hki
  have hA : LinearMap.adjoint (E := irreducibleSpace c) (F := irreducibleSpace c)
      (complexFourier (irreducibleRep c) (fun g => (f g⁻¹ : ℂ))) =
        complexFourier (irreducibleRep c) (fun g => (f g : ℂ)) := by
    rw [complexFourier_adjoint _ (irreducibleRep_unitary c)]
    simp
  rw [← hsNormSq_adjoint (V := irreducibleSpace c)
    (complexFourier ((irreducibleRep c).comp H.subtype) k *
      complexFourier (irreducibleRep c) (fun g => (f g⁻¹ : ℂ))), adjoint_mul_eq, hP, hA]

def fullIsotypicProjection {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (H : Subgroup G) (τ : Representation ℂ H W) :
    Module.End ℂ V := complexFourier (ρ.comp H.subtype) (centralCharacterKernel τ)

lemma centralCharacterKernel_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : Representation.Equiv ρ σ) : centralCharacterKernel ρ = centralCharacterKernel σ := by
  funext g
  simp only [centralCharacterKernel, Representation.char_iso e, e.toLinearEquiv.finrank_eq]

lemma fullIsotypicProjection_eq_component {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (hρ : IsUnitary ρ) (H : Subgroup G)
    (τ : Representation ℂ H W)
    (c : isotypicComponents ℂ[H] (Representation.asModule (ρ.comp H.subtype)))
    (e : Representation.Equiv τ (componentRep (ρ.comp H.subtype) c)) :
    fullIsotypicProjection ρ H τ =
      (componentSpace (ρ.comp H.subtype) c).starProjection.toLinearMap := by
  rw [fullIsotypicProjection, centralCharacterKernel_equiv e]
  exact component_kernel_eq_projection (G := H) (ρ.comp H.subtype)
    (fun (g : H) => hρ g) c

theorem central_isotypic_global (H : Subgroup G) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) [Representation.IsIrreducible τ] (hτ : IsUnitary τ)
    (f : G → ℝ) (B : ℝ) (hf : ∀ g, 0 ≤ f g) (hcap : LeftCosetCap f H B) :
    ∑ c : IrreducibleIndex G, (irreducibleDegree c : ℝ) *
      hsNormSq (V := irreducibleSpace c)
        (complexFourier (irreducibleRep c) (fun g => (f g : ℂ)) *
          fullIsotypicProjection (irreducibleRep c) H τ) ≤
      B * mass f * (Module.finrank ℂ W : ℝ)^2 :=
  kernel_hs_global_right H (centralCharacterKernel τ) _
    (centralCharacterKernel_norm_sq τ hτ) (centralCharacterKernel_inv τ hτ) f B hf hcap

end
end PartialPermutation

end

end OAI
end

-- SmallKernels.lean:4-101
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
namespace PartialPermutation
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def smallTypeKernel (G : Type*) [Group G] [Fintype G] (R : ℝ) : G → ℂ :=
  fun g => ∑ c : IrreducibleIndex G,
    if (irreducibleDegree c : ℝ) ≤ R then centralCharacterKernel (irreducibleRep c) g else 0

lemma smallTypeKernel_inv (R : ℝ) (g : G) :
    smallTypeKernel G R g⁻¹ = conj (smallTypeKernel G R g) := by
  simp only [smallTypeKernel, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp [centralCharacterKernel_inv _ (irreducibleRep_unitary c)]

lemma complexFourier_smallTypeKernel {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (R : ℝ) : complexFourier ρ (smallTypeKernel G R) =
      if (Module.finrank ℂ V : ℝ) ≤ R then 1 else 0 := by
  classical
  obtain ⟨c, ⟨e⟩, hc⟩ := irreducibleRep_complete ρ
  have hdeg : irreducibleDegree c = Module.finrank ℂ V := e.toLinearEquiv.finrank_eq
  have he (d : IrreducibleIndex G) :
      Nonempty (Representation.Equiv (irreducibleRep d) ρ) ↔ d = c := by
    exact ⟨hc d, fun h => h ▸ ⟨e⟩⟩
  unfold smallTypeKernel
  rw [complexFourier_sum]
  calc
    _ = ∑ d : IrreducibleIndex G, if d = c then
        (if (Module.finrank ℂ V : ℝ) ≤ R then (1 : Module.End ℂ V) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : (irreducibleDegree d : ℝ) ≤ R
      · simp only [hd, ite_true, centralCharacterKernel_fourier]
        by_cases hdc : d = c
        · subst d
          rw [hdeg] at hd
          simp [he, hd]
        · simp [he, hdc]
      · simp only [hd, ite_false, complexFourier]
        by_cases hdc : d = c
        · subst d
          simp [hdeg] at hd
          simp [hd]
        · simp [hdc]
    _ = _ := by simp

@[simp] lemma hsNormSq_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] : hsNormSq (1 : Module.End ℂ V) = Module.finrank ℂ V := by
  simp [hsNormSq, LinearMap.trace_one]

lemma degree_le_of_kernel_identity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] (hρ : IsUnitary ρ)
    (k : G → ℂ) (d : ℕ) (hk : ∑ g, ‖k g‖^2 = (d : ℝ)^2 / Fintype.card G)
    (hact : complexFourier ρ k = 1) : Module.finrank ℂ V ≤ d := by
  have h := fourier_bessel ρ hρ k
  have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hact, hsNormSq_one, hk] at h
  have hd : (Module.finrank ℂ V : ℝ)^2 ≤ (d : ℝ)^2 := by
    convert h using 1 <;> field_simp
  exact_mod_cast (sq_le_sq₀ (by positivity) (by positivity)).mp hd

lemma smallTypeKernel_identity_of_kernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsUnitary ρ)
    (k : G → ℂ) (d : ℕ) (R : ℝ) (hd : (d : ℝ) ≤ R)
    (hk : ∑ g, ‖k g‖^2 = (d : ℝ)^2 / Fintype.card G)
    (hact : complexFourier ρ k = 1) : complexFourier ρ (smallTypeKernel G R) = 1 := by
  apply linearMap_eq_on_simples ρ
  intro σ hσ x
  have := hσ
  have hu : IsUnitary σ.toRepresentation := fun g x y => hρ g x y
  have hs : complexFourier σ.toRepresentation k = 1 := by
    ext y
    rw [complexFourier_subrep, hact]
    rfl
  have hdeg := degree_le_of_kernel_identity σ.toRepresentation hu k d hk hs
  have hdegR : (Module.finrank ℂ σ.toSubmodule : ℝ) ≤ R := (Nat.cast_le.mpr hdeg).trans hd
  rw [← complexFourier_subrep, complexFourier_smallTypeKernel, ite_eq_left hdegR]
  rfl

end
end PartialPermutation

end

end OAI
end

-- ProjectionCovers.lean:4-126
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
namespace PartialPermutation
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def smallDegreeSum (G : Type*) [Group G] [Fintype G] (R : ℝ) : ℝ :=
  ∑ c : IrreducibleIndex G, if (irreducibleDegree c : ℝ) ≤ R then
    (irreducibleDegree c : ℝ)^2 else 0

lemma smallTypeKernel_energy (R : ℝ) :
    (Fintype.card G : ℝ) * ∑ g, ‖smallTypeKernel G R g‖^2 = smallDegreeSum G R := by
  rw [finite_group_plancherel]
  unfold smallDegreeSum
  apply Finset.sum_congr rfl
  intro c _
  rw [complexFourier_smallTypeKernel]
  split_ifs <;> simp [hsNormSq, LinearMap.trace_one, pow_two]

lemma kernel_hs_energy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : IsUnitary ρ)
    [Representation.IsIrreducible ρ] (H : Subgroup G) (k : H → ℂ)
    (f : G → ℝ) (B : ℝ) (hf : ∀ g, 0 ≤ f g) (hcap : RightCosetCap f H B) :
    (Module.finrank ℂ V : ℝ) *
      hsNormSq (complexFourier (ρ.comp H.subtype) k * complexFourier ρ (fun g => f g)) ≤
      B * mass f * ((Fintype.card H : ℝ) * ∑ h, ‖k h‖^2) := by
  have hc : (H.index : ℝ) * (Fintype.card H : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using H.index_mul_card)
  have hi : (H.index : ℝ) ≠ 0 := by exact_mod_cast H.index_ne_zero_of_finite
  calc
    _ ≤ (Fintype.card G : ℝ) * ∑ g, ‖leftKernel H k f g‖^2 := by
      rw [← complexFourier_leftKernel]
      exact fourier_bessel ρ hρ _
    _ ≤ (Fintype.card G : ℝ) * (B / H.index * mass f * ∑ h, ‖k h‖^2) :=
      mul_le_mul_of_nonneg_left (leftKernel_l2 H k f B hf hcap) (by positivity)
    _ = _ := by rw [← hc]; field_simp

lemma small_type_hs_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : IsUnitary ρ)
    [Representation.IsIrreducible ρ] (H : Subgroup G) (R : ℝ)
    (f : G → ℝ) (B : ℝ) (hf : ∀ g, 0 ≤ f g) (hcap : LeftCosetCap f H B) :
    (Module.finrank ℂ V : ℝ) *
      hsNormSq (complexFourier ρ (fun g => f g) *
        complexFourier (ρ.comp H.subtype) (smallTypeKernel H R)) ≤
      B * mass f * smallDegreeSum H R := by
  have hi := kernel_hs_energy ρ hρ H (smallTypeKernel H R) (fun g => f g⁻¹) B
    (fun g => hf _) (inverse_rightCap H f B hcap)
  rw [mass_inverse, smallTypeKernel_energy] at hi
  have hP := complexFourier_selfAdjoint (G := H) (ρ.comp H.subtype)
    (fun (g : H) => hρ g) (smallTypeKernel H R) (smallTypeKernel_inv R)
  have hA : LinearMap.adjoint (complexFourier ρ (fun g => (f g⁻¹ : ℂ))) =
      complexFourier ρ (fun g => (f g : ℂ)) := by
    rw [complexFourier_adjoint ρ hρ]
    simp
  rw [← hsNormSq_adjoint (_ * _), adjoint_mul_eq, hA, hP] at hi
  exact hi

section Cover
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : IsUnitary ρ)
    {ι : Type*} [Fintype ι] (P : ι → Module.End ℂ V)
    (hP : ∀ i, LinearMap.adjoint (P i) = P i)
    (hcover : ∀ c : isotypicComponents ℂ[G] ρ.asModule,
      ∃ i, ∀ x ∈ componentSpace ρ c, P i x = x)

include ρ hρ hP hcover

lemma component_projection_cover_norm (v : V) : ‖v‖^2 ≤ ∑ i, ‖P i v‖^2 := by
  let : Fintype (isotypicComponents ℂ[G] ρ.asModule) := Fintype.ofFinite _
  calc
    _ = ∑ c, ‖(componentSpace ρ c).starProjection v‖^2 :=
      (sum_component_norm_sq ρ hρ v).symm
    _ ≤ ∑ c, ∑ i, ‖(componentSpace ρ c).starProjection (P i v)‖^2 := by
      apply Finset.sum_le_sum
      intro c _
      obtain ⟨i, hi⟩ := hcover c
      have he := congrArg (fun A : Module.End ℂ V => A v)
        (projection_kernel_mul (componentSpace ρ c) (P i) (hP i) hi)
      change (componentSpace ρ c).starProjection (P i v) =
        (componentSpace ρ c).starProjection v at he
      rw [← he]
      exact Finset.single_le_sum (fun j _ =>
        sq_nonneg (‖(componentSpace ρ c).starProjection (P j v)‖)) (Finset.mem_univ i)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact sum_component_norm_sq ρ hρ (P i v)

lemma component_projection_cover_hs (A : Module.End ℂ V) :
    hsNormSq A ≤ ∑ i, hsNormSq (A * P i) := by
  let e := stdOrthonormalBasis ℂ V
  calc
    _ = ∑ j, ‖LinearMap.adjoint A (e j)‖^2 := by
      rw [← hsNormSq_adjoint A, hsNormSq_eq_sum e]
    _ ≤ ∑ j, ∑ i, ‖P i (LinearMap.adjoint A (e j))‖^2 :=
      Finset.sum_le_sum (fun j _ => component_projection_cover_norm ρ hρ P hP hcover _)
    _ = ∑ i, hsNormSq (P i * LinearMap.adjoint A) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsNormSq_eq_sum e]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hsNormSq_adjoint (A * P i), adjoint_mul_eq, hP]

end Cover
end
end PartialPermutation

end

end OAI
end

-- MatrixDegrees.lean:3-125
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped BigOperators

namespace PartialPermutation

section MatrixTraces
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma matrixUnit_trace_eq {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] Module.End ℂ V)
    (B : Module.End ℂ V) (hB : ∀ X, Commute (A X) B) (i j : Fin d) :
    LinearMap.trace ℂ V (A (Matrix.single i i 1) * B) =
      LinearMap.trace ℂ V (A (Matrix.single j j 1) * B) := by
  have hu (i j k : Fin d) : A (Matrix.single i j 1) * A (Matrix.single j k 1) =
      A (Matrix.single i k 1) := by
    rw [← map_mul, Matrix.single_mul_single_same, one_mul]
  calc
    _ = LinearMap.trace ℂ V
        (A (Matrix.single i j 1) * (A (Matrix.single j i 1) * B)) := by
      rw [← mul_assoc, hu]
    _ = LinearMap.trace ℂ V
        ((A (Matrix.single j i 1) * B) * A (Matrix.single i j 1)) :=
      LinearMap.trace_mul_comm ℂ _ _
    _ = LinearMap.trace ℂ V
        (A (Matrix.single j i 1) * A (Matrix.single i j 1) * B) := by
      rw [mul_assoc, ← (hB _).eq, ← mul_assoc]
    _ = _ := by rw [hu]

lemma degree_mul_matrixUnit_trace {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] Module.End ℂ V)
    (B : Module.End ℂ V) (hB : ∀ X, Commute (A X) B) (t : Fin d) :
    (d : ℂ) * LinearMap.trace ℂ V (A (Matrix.single t t 1) * B) =
      LinearMap.trace ℂ V B := by
  classical
  calc
    _ = ∑ j : Fin d, LinearMap.trace ℂ V (A (Matrix.single t t 1) * B) := by simp
    _ = ∑ j : Fin d, LinearMap.trace ℂ V (A (Matrix.single j j 1) * B) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact matrixUnit_trace_eq A B hB t j
    _ = LinearMap.trace ℂ V ((∑ j : Fin d, A (Matrix.single j j 1)) * B) := by
      simp [Finset.sum_mul]
    _ = _ := by rw [← map_sum, Matrix.sum_single_one, map_one, one_mul]

end MatrixTraces

section CommutingDegrees
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ →ₐ[ℂ] Module.End ℂ V)
    (hcomm : ∀ i j, i ≠ j → ∀ X Y, Commute (A i X) (A j Y))

include hd A hcomm

lemma commuting_degrees_dvd_finrank (s : Finset ι) :
    (∏ i ∈ s, d i) ∣ Module.finrank ℂ V := by
  classical
  let p (i : ι) : Module.End ℂ V :=
    A i (Matrix.single (⟨0, hd i⟩ : Fin (d i)) ⟨0, hd i⟩ 1)
  have hp (i : ι) : IsIdempotentElem (p i) := by
    dsimp [IsIdempotentElem, p]
    rw [← map_mul, Matrix.single_mul_single_same, one_mul]
  have hc (i j : ι) (hij : i ≠ j) : Commute (p i) (p j) := hcomm i j hij _ _
  have hcc (s : Finset ι) : (↑s : Set ι).Pairwise (Function.onFun Commute p) := by
    intro i hi j hj hij
    exact hc i j hij
  let P (s : Finset ι) : Module.End ℂ V :=
    s.noncommProd p (hcc s)
  have hP (s : Finset ι) (i : ι) (hi : i ∉ s) (X) : Commute (A i X) (P s) := by
    apply Finset.noncommProd_commute
    intro j hj
    exact hcomm i j (fun he => hi (he ▸ hj)) _ _
  have hid (s : Finset ι) : IsIdempotentElem (P s) := by
    induction s using Finset.induction_on with
    | empty => simp [P, Finset.noncommProd_empty, IsIdempotentElem]
    | @insert i s hi ih =>
      dsimp only [P]
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      change IsIdempotentElem (p i * P s)
      change (p i * P s) * (p i * P s) = p i * P s
      rw [(hP s i hi _).symm.mul_mul_mul_comm, hp i, ih]
  have ht (s : Finset ι) :
      ((∏ i ∈ s, d i : ℕ) : ℂ) * LinearMap.trace ℂ V (P s) = Module.finrank ℂ V := by
    induction s using Finset.induction_on with
    | empty => simp [P, Finset.noncommProd_empty, Module.End.one_eq_id, LinearMap.trace_id]
    | @insert i s hi ih =>
      dsimp only [P]
      rw [Finset.prod_insert hi, Nat.cast_mul,
        Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      change ((d i : ℂ) * ↑(∏ j ∈ s, d j)) *
          LinearMap.trace ℂ V (p i * P s) = _
      calc
        _ = (↑(∏ j ∈ s, d j) : ℂ) *
            ((d i : ℂ) * LinearMap.trace ℂ V (p i * P s)) := by ring
        _ = (↑(∏ j ∈ s, d j) : ℂ) * LinearMap.trace ℂ V (P s) := by
          rw [degree_mul_matrixUnit_trace (A i) (P s) (hP s i hi)]
        _ = _ := ih
  refine ⟨Module.finrank ℂ (LinearMap.range (P s)), ?_⟩
  have he := ht s
  rw [(LinearMap.IsIdempotentElem.isProj_range (P s) (hid s)).trace] at he
  exact_mod_cast he.symm

lemma commuting_degrees_le_finrank [Nontrivial V] (s : Finset ι) :
    (∏ i ∈ s, d i) ≤ Module.finrank ℂ V :=
  Nat.le_of_dvd (Module.finrank_pos (R := ℂ))
    (commuting_degrees_dvd_finrank d hd A hcomm s)

end CommutingDegrees

end PartialPermutation

end

end OAI
end

-- Restriction.lean:3-148
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped BigOperators
open scoped MonoidAlgebra BigOperators

namespace PartialPermutation

lemma isotypic_restrict_of_fullyInvariant {R S M : Type*}
    [Ring R] [Ring S] [AddCommGroup M] [Module R M] [Module S M]
    [IsSemisimpleModule R M] [IsSemisimpleModule S M]
    (φ : S →+* R) (hsmul : ∀ s : S, ∀ x : M, φ s • x = s • x)
    (h : IsIsotypic R M)
    (hinv : ∀ N : Submodule S M, N.IsFullyInvariant →
      ∀ r : R, ∀ x ∈ N, r • x ∈ N) : IsIsotypic S M := by
  apply isIsotypic_iff_isFullyInvariant_imp_bot_or_top.mpr
  intro N hN
  let NR : Submodule R M := { N with smul_mem' := hinv N hN }
  have hNR : NR.IsFullyInvariant := by
    intro f x hx
    let fS : Module.End S M :=
      { f.toAddMonoidHom with
        map_smul' := fun s x => by
          change f (s • x) = s • f x
          rw [← hsmul, f.map_smul, hsmul] }
    exact hN fS hx
  rcases (isIsotypic_iff_isFullyInvariant_imp_bot_or_top.mp h) NR hNR with h0 | h1
  · left
    ext x
    change x ∈ NR ↔ x = 0
    rw [h0, Submodule.mem_bot]
  · right
    ext x
    change x ∈ NR ↔ x ∈ (⊤ : Submodule S M)
    simp [h1]

section GroupRestriction
variable {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ[G] M]

@[instance_reducible] noncomputable def restrictGroupModule (H : Subgroup G) : Module ℂ[H] M :=
  Module.compHom M (MonoidAlgebra.mapDomainAlgHom ℂ ℂ H.subtype).toRingHom

lemma restrictGroupModule_smul (H : Subgroup G) (s : ℂ[H]) (x : M) :
    letI := restrictGroupModule (M := M) H
    s • x = (MonoidAlgebra.mapDomainAlgHom ℂ ℂ H.subtype s) • x := rfl

lemma group_isotypic_restrict [Finite G] {ι : Type*} (H : ι → Subgroup G)
    (hgen : ⨆ i, H i = ⊤)
    (hcomm : ∀ i j, i ≠ j → ∀ g ∈ H i, ∀ k ∈ H j, Commute g k)
    (h : IsIsotypic ℂ[G] M) (i : ι) :
    letI := restrictGroupModule (M := M) (H i)
    IsIsotypic ℂ[H i] M := by
  let := restrictGroupModule (M := M) (H i)
  let φ : ℂ[H i] →+* ℂ[G] :=
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (H i).subtype).toRingHom
  apply isotypic_restrict_of_fullyInvariant φ (fun s x => rfl) h
  intro N hN
  have hsingle (g : G) : ∀ x ∈ N, (MonoidAlgebra.single g (1 : ℂ)) • x ∈ N := by
    have hg : g ∈ ⨆ j, H j := by rw [hgen]; exact Subgroup.mem_top g
    refine Subgroup.iSup_induction H
      (C := fun g => ∀ x ∈ N, (MonoidAlgebra.single g (1 : ℂ)) • x ∈ N) hg ?_ ?_ ?_
    · intro j g hg
      by_cases hji : j = i
      · subst j
        intro x hx
        have hs := N.smul_mem (MonoidAlgebra.single (⟨g, hg⟩ : H i) (1 : ℂ)) hx
        change φ (MonoidAlgebra.single (⟨g, hg⟩ : H i) (1 : ℂ)) • x ∈ N at hs
        simpa [φ, MonoidAlgebra.mapDomainAlgHom] using hs
      · have hφ (a : ℂ[H i]) : Commute (MonoidAlgebra.single g (1 : ℂ)) (φ a) := by
          induction a using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => simpa using ha.add_right hb
          | single k a =>
            simpa [φ, MonoidAlgebra.mapDomainAlgHom] using
              (MonoidAlgebra.single_commute_single (hcomm j i hji g hg k k.property)
                (Commute.all (1 : ℂ) a))
        let T : Module.End ℂ[H i] M :=
          { toFun := fun x => (MonoidAlgebra.single g (1 : ℂ)) • x
            map_add' := smul_add _
            map_smul' := fun a x => by
              change (MonoidAlgebra.single g (1 : ℂ)) • (φ a • x) =
                φ a • ((MonoidAlgebra.single g (1 : ℂ)) • x)
              simp only [smul_smul, (hφ a).eq] }
        exact fun x hx => hN T hx
    · intro x hx
      simpa [← MonoidAlgebra.one_def] using hx
    · intro g k hg hk x hx
      have he : (MonoidAlgebra.single (g * k) (1 : ℂ) : ℂ[G]) =
          MonoidAlgebra.single g 1 * MonoidAlgebra.single k 1 := by
        simp [MonoidAlgebra.single_mul_single]
      rw [he, mul_smul]
      exact hg _ (hk _ hx)
  intro r x hx
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa [add_smul] using N.add_mem ha hb
  | single g a =>
    have hg := hsingle g x hx
    have hs := N.smul_mem (MonoidAlgebra.single (1 : H i) a) hg
    change φ (MonoidAlgebra.single (1 : H i) a) •
      ((MonoidAlgebra.single g (1 : ℂ)) • x) ∈ N at hs
    simpa [φ, MonoidAlgebra.mapDomainAlgHom, smul_smul,
      MonoidAlgebra.single_mul_single] using hs

lemma restrictGroupModule_tower [Module ℂ M] [IsScalarTower ℂ ℂ[G] M]
    (H : Subgroup G) :
    letI := restrictGroupModule (M := M) H
    IsScalarTower ℂ ℂ[H] M := by
  let := restrictGroupModule (M := M) H
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change (MonoidAlgebra.mapDomainAlgHom ℂ ℂ H.subtype (algebraMap ℂ ℂ[H] c)) • x = c • x
  rw [AlgHom.commutes, algebraMap_smul]

lemma subgroup_algebra_commute (H K : Subgroup G)
    (h : ∀ g ∈ H, ∀ k ∈ K, Commute g k) (a : ℂ[H]) (b : ℂ[K]) :
    Commute (MonoidAlgebra.mapDomainAlgHom ℂ ℂ H.subtype a)
      (MonoidAlgebra.mapDomainAlgHom ℂ ℂ K.subtype b) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    simp only [map_add]
    exact ha₁.add_left ha₂
  | single g c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ =>
      simp only [map_add]
      exact hb₁.add_right hb₂
    | single k d =>
      simpa [MonoidAlgebra.mapDomainAlgHom] using
        (MonoidAlgebra.single_commute_single (h g g.property k k.property) (Commute.all c d))

end GroupRestriction
end PartialPermutation

end

end OAI
end

-- IsotypicMatrices.lean:3-138
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped BigOperators

namespace PartialPermutation

section Burnside
variable {R S : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup S]
    [Module ℂ S] [Module R S] [IsScalarTower ℂ R S]
    [IsSimpleModule R S] [FiniteDimensional ℂ S]

lemma simple_action_surjective : Function.Surjective (Algebra.lsmul ℂ ℂ S (A := R)) := by
  intro f
  let E := Module.End R S
  let f' : Module.End E S :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => by
        obtain ⟨t, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ
          (A := R) (V := S)).surjective c
        change f (t • x) = t • f x
        exact f.map_smul t x }
  have : Module.Finite E S := Module.Finite.of_restrictScalars_finite ℂ E S
  obtain ⟨r, hr⟩ := (Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := S)) f'
  refine ⟨r, ?_⟩
  ext x
  exact congrArg (fun A : Module.End E S => A x) hr

end Burnside

def diagonalEnd {S : Type*} [AddCommGroup S] [Module ℂ S] (m : ℕ) :
    Module.End ℂ S →ₐ[ℂ] Module.End ℂ (Fin m → S) where
  toFun A := LinearMap.pi fun i => A.comp (LinearMap.proj i)
  map_zero' := by ext; rfl
  map_one' := by ext; rfl
  map_add' := by intros; ext; rfl
  map_mul' := by intros; ext; rfl
  commutes' := by intro; ext; rfl

section Isotypic
variable {R M S : Type*} [Ring R] [Algebra ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]
    [AddCommGroup S] [Module ℂ S] [Module R S] [IsScalarTower ℂ R S]

noncomputable def isotypicLift {m : ℕ} (e : M ≃ₗ[R] Fin m → S) :
    Module.End ℂ S →ₐ[ℂ] Module.End ℂ M :=
  (e.restrictScalars ℂ).symm.conjAlgEquiv ℂ |>.toAlgHom.comp (diagonalEnd m)

lemma isotypicLift_action {m : ℕ} (e : M ≃ₗ[R] Fin m → S) (r : R) :
    isotypicLift e (Algebra.lsmul ℂ ℂ S r) = Algebra.lsmul ℂ ℂ M r := by
  ext x
  apply (e.restrictScalars ℂ).injective
  simp [isotypicLift, diagonalEnd, LinearEquiv.conjAlgEquiv_apply, map_smul]
  ext i
  rfl

lemma isotypicLift_range [IsSimpleModule R S] [FiniteDimensional ℂ S]
    {m : ℕ} (e : M ≃ₗ[R] Fin m → S) (A : Module.End ℂ S) :
    ∃ r : R, isotypicLift e A = Algebra.lsmul ℂ ℂ M r := by
  obtain ⟨r, rfl⟩ := simple_action_surjective (R := R) A
  exact ⟨r, isotypicLift_action e r⟩

noncomputable def isotypicOrbitMap {m : ℕ} (e : M ≃ₗ[R] Fin m → S) (v : M) :
    Module.End ℂ S →ₗ[ℂ] M where
  toFun A := isotypicLift e A v
  map_add' A B := by simp
  map_smul' c A := by simp

lemma mem_isotypicOrbitMap_range {m : ℕ} (e : M ≃ₗ[R] Fin m → S) (v : M) :
    v ∈ LinearMap.range (isotypicOrbitMap e v) := by
  refine ⟨1, ?_⟩
  simp [isotypicOrbitMap]

lemma isotypicOrbitMap_range_invariant {m : ℕ} (e : M ≃ₗ[R] Fin m → S)
    (v : M) (r : R) (x : M) (hx : x ∈ LinearMap.range (isotypicOrbitMap e v)) :
    r • x ∈ LinearMap.range (isotypicOrbitMap e v) := by
  obtain ⟨A, rfl⟩ := hx
  refine ⟨Algebra.lsmul ℂ ℂ S r * A, ?_⟩
  change isotypicLift e (_ * A) v = r • (isotypicLift e A v)
  rw [map_mul, Module.End.mul_apply, isotypicLift_action]
  rfl

lemma finrank_isotypicOrbitMap_range [FiniteDimensional ℂ S] {m : ℕ}
    (e : M ≃ₗ[R] Fin m → S) (v : M) :
    Module.finrank ℂ (LinearMap.range (isotypicOrbitMap e v)) ≤
      (Module.finrank ℂ S) ^ 2 := by
  calc
    _ ≤ Module.finrank ℂ (Module.End ℂ S) := LinearMap.finrank_range_le _
    _ = _ := by rw [Module.finrank_linearMap]; ring

end Isotypic

structure IsotypicMatrixModel (R M : Type*) [Ring R] [Algebra ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M] where
  degree : ℕ
  degree_pos : 0 < degree
  lift : Matrix (Fin degree) (Fin degree) ℂ →ₐ[ℂ] Module.End ℂ M
  lift_image : ∀ A, ∃ r : R, lift A = Algebra.lsmul ℂ ℂ M r
  orbit : ∀ v : M, ∃ W : Submodule ℂ M, v ∈ W ∧
    (∀ r : R, ∀ x ∈ W, r • x ∈ W) ∧ Module.finrank ℂ W ≤ degree ^ 2

lemma exists_isotypicMatrixModel {R M : Type*} [Ring R] [Algebra ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]
    [FiniteDimensional ℂ M] [Nontrivial M] [IsSemisimpleModule R M]
    (h : IsIsotypic R M) : Nonempty (IsotypicMatrixModel R M) := by
  have : Module.Finite R M := Module.Finite.of_restrictScalars_finite ℂ R M
  obtain ⟨m, hm, S, hS, ⟨e⟩⟩ := h.linearEquiv_fun
  let : IsSimpleModule R S := hS
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  have : FiniteDimensional ℂ S :=
    Module.Finite.of_injective (S.subtype.restrictScalars ℂ) S.subtype_injective
  let F := (isotypicLift e).comp (Matrix.toLinAlgEquiv (Module.finBasis ℂ S)).toAlgHom
  refine ⟨{ degree := Module.finrank ℂ S
            degree_pos := Module.finrank_pos
            lift := F
            lift_image := ?_
            orbit := ?_ }⟩
  · intro A
    exact isotypicLift_range e _
  · intro v
    exact ⟨LinearMap.range (isotypicOrbitMap e v), mem_isotypicOrbitMap_range e v,
      isotypicOrbitMap_range_invariant e v, finrank_isotypicOrbitMap_range e v⟩

end PartialPermutation

end

end OAI
end

-- IsotypicKernels.lean:5-120
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped BigOperators
open scoped MonoidAlgebra BigOperators

namespace PartialPermutation
open scoped MonoidAlgebra BigOperators ComplexConjugate

noncomputable section
variable {G M : Type*} [Group G]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [Module ℂ[G] M] [IsScalarTower ℂ ℂ[G] M]

lemma ofModule'_algebra : (Representation.ofModule' (k := ℂ) (G := G) M).asAlgebraHom =
    Algebra.lsmul ℂ ℂ M := by
  exact (MonoidAlgebra.lift ℂ (Module.End ℂ M) G).apply_symm_apply _

lemma ofModule'_apply (g : G) (x : M) :
    Representation.ofModule' (k := ℂ) (G := G) M g x =
      (MonoidAlgebra.single g (1 : ℂ)) • x := by
  rw [← Representation.asAlgebraHom_single_one, ofModule'_algebra]
  rfl

noncomputable def ofModule'ModuleEquiv :
    (Representation.ofModule' (k := ℂ) (G := G) M).asModule ≃ₗ[ℂ[G]] M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change (Representation.ofModule' (k := ℂ) (G := G) M).asAlgebraHom a x = a • (show M from x)
    rw [ofModule'_algebra]
    rfl

lemma ofModule'_irreducible [IsSimpleModule ℂ[G] M] :
    Representation.IsIrreducible (Representation.ofModule' (k := ℂ) (G := G) M) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact IsSimpleModule.congr (ofModule'ModuleEquiv (G := G) (M := M))

structure IsotypicKernelModel (G M : Type*) [Group G] [Fintype G]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [Module ℂ[G] M] [IsScalarTower ℂ ℂ[G] M] extends IsotypicMatrixModel ℂ[G] M where
  kernel : G → ℂ
  kernel_norm : ∑ g, ‖kernel g‖^2 = (degree : ℝ)^2 / Fintype.card G
  kernel_inv : ∀ g, kernel g⁻¹ = conj (kernel g)
  kernel_action : ∀ x : M, ∑ g, kernel g • (MonoidAlgebra.single g (1 : ℂ)) • x = x

variable [Fintype G]

lemma exists_isotypicKernelModel [FiniteDimensional ℂ M] [Nontrivial M]
    (h : IsIsotypic ℂ[G] M)
    (hu : ∀ (g : G) (x y : M), inner ℂ ((MonoidAlgebra.single g (1 : ℂ)) • x)
      ((MonoidAlgebra.single g (1 : ℂ)) • y) = inner ℂ x y) :
    Nonempty (IsotypicKernelModel G M) := by
  have : Module.Finite ℂ[G] M := Module.Finite.of_restrictScalars_finite ℂ ℂ[G] M
  obtain ⟨m, hm, S, hS, ⟨e⟩⟩ := h.linearEquiv_fun
  let : IsSimpleModule ℂ[G] S := hS
  have : Nontrivial S := IsSimpleModule.nontrivial ℂ[G] S
  have : FiniteDimensional ℂ S :=
    Module.Finite.of_injective (S.subtype.restrictScalars ℂ) S.subtype_injective
  let : NormedAddCommGroup S := inferInstanceAs (NormedAddCommGroup (S.restrictScalars ℂ))
  let : InnerProductSpace ℂ S := inferInstanceAs (InnerProductSpace ℂ (S.restrictScalars ℂ))
  let σ := Representation.ofModule' (k := ℂ) (G := G) S
  have : Representation.IsIrreducible σ := ofModule'_irreducible
  have hσ : IsUnitary σ := by
    intro g x y
    change inner ℂ (Representation.ofModule' (k := ℂ) (G := G) S g x)
      (Representation.ofModule' (k := ℂ) (G := G) S g y) = _
    rw [ofModule'_apply, ofModule'_apply]
    exact hu g x.val y.val
  let k : G → ℂ := fun g => ((Module.finrank ℂ S : ℂ) / Fintype.card G) * conj (σ.character g)
  let F := (isotypicLift e).comp (Matrix.toLinAlgEquiv (Module.finBasis ℂ S)).toAlgHom
  refine ⟨{ degree := Module.finrank ℂ S
            degree_pos := Module.finrank_pos
            lift := F
            lift_image := fun A => isotypicLift_range e _
            orbit := fun v => ⟨LinearMap.range (isotypicOrbitMap e v),
              mem_isotypicOrbitMap_range e v, isotypicOrbitMap_range_invariant e v,
              finrank_isotypicOrbitMap_range e v⟩
            kernel := k
            kernel_norm := ?_
            kernel_inv := ?_
            kernel_action := ?_ }⟩
  · have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [k, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_conj,
      mul_pow, ← Finset.mul_sum, character_norm_sq_sum σ hσ]
    field_simp
  · intro g
    simp [k, unitary_character_inv σ hσ]
  · have he' := congrArg (isotypicLift e) (character_kernel_identity σ hσ)
    have ha (g : G) : isotypicLift e (σ g) =
        Algebra.lsmul ℂ ℂ M (MonoidAlgebra.single g (1 : ℂ)) := by
      change isotypicLift e (Representation.ofModule' (k := ℂ) (G := G) S g) = _
      rw [← Representation.asAlgebraHom_single_one, ofModule'_algebra, isotypicLift_action]
    change isotypicLift e (complexFourier σ k) = isotypicLift e 1 at he'
    simp only [complexFourier, map_sum, map_smul, map_one, ha] at he'
    intro x
    have ht := congrArg (fun A : Module.End ℂ M => A x) he'
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Algebra.lsmul_apply,
      Module.End.one_apply] using ht

end
end PartialPermutation

end

end OAI
end

-- DegreeEstimates.lean:3-58
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped MonoidAlgebra BigOperators
open scoped BigOperators

namespace PartialPermutation

lemma exists_degree_le_rpow {b D : ℕ} (hb : 0 < b) (hD : 0 < D)
    (d : Fin b → ℕ) (hprod : ∏ i, d i ≤ D) :
    ∃ i, (d i : ℝ) ≤ (D : ℝ) ^ (1 / (b : ℝ)) := by
  classical
  by_contra h
  push Not at h
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have hD' : (0 : ℝ) < D := by positivity
  have hp : ∏ _ : Fin b, (D : ℝ) ^ (1 / (b : ℝ)) < ∏ i, (d i : ℝ) := by
    apply Finset.prod_lt_prod₀
    · intro i hi; positivity
    · intro i hi; exact (h i).le
    · exact ⟨⟨0, hb⟩, Finset.mem_univ _, h _⟩
  have he : ∏ _ : Fin b, (D : ℝ) ^ (1 / (b : ℝ)) = D := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD'.le]
    simp [hb']
  rw [he, ← Nat.cast_prod] at hp
  exact (not_lt_of_ge (Nat.cast_le.mpr hprod)) hp

lemma degree_sq_div_le {b D d : ℕ} (hD : 0 < D)
    (hd : (d : ℝ) ≤ (D : ℝ) ^ (1 / (b : ℝ))) :
    (d : ℝ) ^ 2 / D ≤ ((D : ℝ) ^ (-(1 / 2 : ℝ) + 1 / b)) ^ 2 := by
  have hD' : (0 : ℝ) < D := by positivity
  rw [div_le_iff₀ hD']
  calc
    (d : ℝ) ^ 2 ≤ ((D : ℝ) ^ (1 / (b : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd 2
    _ = ((D : ℝ) ^ (-(1 / 2 : ℝ) + 1 / b)) ^ 2 * D := by
      rw [← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hD'.le,
        ← Real.rpow_mul hD'.le]
      nth_rw 3 [← Real.rpow_one (D : ℝ)]
      rw [← Real.rpow_add hD']
      congr 1
      ring

end PartialPermutation

end

end OAI
end

-- BlockSubgroups.lean:4-48
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped MonoidAlgebra BigOperators
open scoped BigOperators

namespace PartialPermutation

lemma blockSubgroup_commute {X : Type*} {M N : Set X} (h : Disjoint M N)
    {g k : Equiv.Perm X} (hg : g ∈ blockSubgroup M) (hk : k ∈ blockSubgroup N) :
    Commute g k := by
  apply Equiv.Perm.Disjoint.commute
  intro x
  by_cases hx : x ∈ M
  · right
    exact hk x (fun hn => Set.disjoint_left.mp h hx hn)
  · exact Or.inl (hg x hx)

lemma jointFactors_generate {G : Type*} [Group G] {b : ℕ} (H : Fin b → Subgroup G) :
    ⨆ i, (H i).subgroupOf (⨆ j, H j) = ⊤ := by
  apply Subgroup.map_subtype_inj.mp
  rw [Subgroup.map_iSup]
  simp only [Subgroup.map_subgroupOf_eq_of_le (le_iSup H _),
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

lemma jointFactors_commute {G : Type*} [Group G] {b : ℕ} (H : Fin b → Subgroup G)
    (h : ∀ i j, i ≠ j → ∀ g ∈ H i, ∀ k ∈ H j, Commute g k) :
    ∀ i j, i ≠ j → ∀ g ∈ (H i).subgroupOf (⨆ j, H j),
      ∀ k ∈ (H j).subgroupOf (⨆ j, H j), Commute g k := by
  intro i j hij g hg k hk
  apply Subtype.ext
  exact h i j hij g hg k hk

end PartialPermutation

end

end OAI
end

-- JointKernels.lean:9-145
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped MonoidAlgebra BigOperators
open scoped BigOperators

namespace PartialPermutation
open scoped MonoidAlgebra BigOperators ComplexConjugate

noncomputable section

lemma isotypic_joint_kernels {G M : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [Module ℂ[G] M] [IsScalarTower ℂ ℂ[G] M]
    [FiniteDimensional ℂ M] [Nontrivial M]
    {b : ℕ} (H : Fin b → Subgroup G) (hgen : ⨆ i, H i = ⊤)
    (hcomm : ∀ i j, i ≠ j → ∀ g ∈ H i, ∀ k ∈ H j, Commute g k)
    (h : IsIsotypic ℂ[G] M)
    (hu : ∀ (g : G) (x y : M), inner ℂ ((MonoidAlgebra.single g (1 : ℂ)) • x)
      ((MonoidAlgebra.single g (1 : ℂ)) • y) = inner ℂ x y) :
    ∃ d : Fin b → ℕ, (∀ i, 0 < d i) ∧ (∏ i, d i) ≤ Module.finrank ℂ M ∧
      ∀ i, ∃ k : H i → ℂ,
        (∑ g, ‖k g‖^2 = (d i : ℝ)^2 / Fintype.card (H i)) ∧
        (∀ g, k g⁻¹ = conj (k g)) ∧
        (∀ x : M, ∑ g, k g • (MonoidAlgebra.single (g : G) (1 : ℂ)) • x = x) := by
  classical
  let (i : Fin b) : Module ℂ[H i] M := restrictGroupModule (H i)
  let (i : Fin b) : IsScalarTower ℂ ℂ[H i] M := restrictGroupModule_tower (H i)
  have hmodels (i : Fin b) : Nonempty (IsotypicKernelModel (H i) M) := by
    apply exists_isotypicKernelModel (group_isotypic_restrict H hgen hcomm h i)
    intro g x y
    change inner ℂ ((MonoidAlgebra.mapDomainAlgHom ℂ ℂ (H i).subtype
      (MonoidAlgebra.single g (1 : ℂ))) • x)
      ((MonoidAlgebra.mapDomainAlgHom ℂ ℂ (H i).subtype
      (MonoidAlgebra.single g (1 : ℂ))) • y) = _
    simpa [MonoidAlgebra.mapDomainAlgHom] using hu g x y
  let F (i : Fin b) := Classical.choice (hmodels i)
  have hAcomm (i j : Fin b) (hij : i ≠ j) (X Y) : Commute ((F i).lift X) ((F j).lift Y) := by
    obtain ⟨r, hr⟩ := (F i).lift_image X
    obtain ⟨s, hs⟩ := (F j).lift_image Y
    rw [hr, hs]
    have he (i : Fin b) (r : ℂ[H i]) : Algebra.lsmul ℂ ℂ M r =
        Algebra.lsmul ℂ ℂ M (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (H i).subtype r) := by
      ext x
      rfl
    rw [he i r, he j s]
    exact (subgroup_algebra_commute (H i) (H j) (hcomm i j hij) r s).map
      (Algebra.lsmul ℂ ℂ M : ℂ[G] →ₐ[ℂ] Module.End ℂ M)
  refine ⟨fun i => (F i).degree, fun i => (F i).degree_pos, ?_, ?_⟩
  · exact commuting_degrees_le_finrank (fun i => (F i).degree)
      (fun i => (F i).degree_pos) (fun i => (F i).lift) hAcomm Finset.univ
  · intro i
    refine ⟨(F i).kernel, (F i).kernel_norm, (F i).kernel_inv, ?_⟩
    intro x
    have ht := (F i).kernel_action x
    change ∑ g, (F i).kernel g • (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (H i).subtype
      (MonoidAlgebra.single g (1 : ℂ))) • x = x at ht
    simpa [MonoidAlgebra.mapDomainAlgHom] using ht

section ComponentKernel
variable {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {b : ℕ} (H : Fin b → Subgroup G)

lemma component_kernel (hb : 0 < b) (hD : 0 < Module.finrank ℂ V) (hρ : IsUnitary ρ)
    (hcomm : ∀ i j, i ≠ j → ∀ g ∈ H i, ∀ k ∈ H j, Commute g k)
    (c : isotypicComponents ℂ[↥(⨆ i, H i)] (Representation.asModule (ρ.comp (⨆ i, H i).subtype))) :
    ∃ i, ∃ d : ℕ, ∃ k : H i → ℂ,
      (d : ℝ) ≤ (Module.finrank ℂ V : ℝ) ^ (1 / (b : ℝ)) ∧
      (∑ g, ‖k g‖^2 = (d : ℝ)^2 / Fintype.card (H i)) ∧
      (∀ g, k g⁻¹ = conj (k g)) ∧
      (∀ x ∈ componentSpace (ρ.comp (⨆ i, H i).subtype) c,
        complexFourier (ρ.comp (H i).subtype) k x = x) := by
  classical
  let J := ⨆ i, H i
  let ρJ : Representation ℂ J V := ρ.comp J.subtype
  let : NormedAddCommGroup c.val :=
    inferInstanceAs (NormedAddCommGroup (componentSpace ρJ c))
  let : InnerProductSpace ℂ c.val :=
    inferInstanceAs (InnerProductSpace ℂ (componentSpace ρJ c))
  let : FiniteDimensional ℂ c.val :=
    inferInstanceAs (FiniteDimensional ℂ (componentSpace ρJ c))
  let inc : c.val →ₗ[ℂ] V := c.val.subtype.restrictScalars ℂ
  have hinc (g : J) (x : c.val) :
      inc ((MonoidAlgebra.single g (1 : ℂ)) • x) = ρ (g : G) (inc x) := by
    change ρJ.asAlgebraHom (MonoidAlgebra.single g 1) (inc x) = _
    rw [Representation.asAlgebraHom_single, one_smul]
    rfl
  have hu : ∀ (g : J) (x y : c.val),
      inner ℂ ((MonoidAlgebra.single g (1 : ℂ)) • x)
        ((MonoidAlgebra.single g (1 : ℂ)) • y) = inner ℂ x y := by
    intro g x y
    change inner ℂ (inc ((MonoidAlgebra.single g (1 : ℂ)) • x))
      (inc ((MonoidAlgebra.single g (1 : ℂ)) • y)) = inner ℂ (inc x) (inc y)
    rw [hinc, hinc]
    exact hρ (g : G) (inc x) (inc y)
  obtain ⟨d, hdpos, hprod, hkernel⟩ := isotypic_joint_kernels
    (M := c.val) (fun i => (H i).subgroupOf J)
    (jointFactors_generate H) (jointFactors_commute H hcomm)
    (IsIsotypic.isotypicComponents c.property) hu
  have hdim : Module.finrank ℂ c.val ≤ Module.finrank ℂ V :=
    Submodule.finrank_le (componentSpace ρJ c)
  obtain ⟨i, hi⟩ := exists_degree_le_rpow hb hD d (hprod.trans hdim)
  obtain ⟨k, hk, hki, hka⟩ := hkernel i
  let e := Subgroup.subgroupOfEquivOfLe (le_iSup H i)
  let k' : H i → ℂ := fun g => k (e.symm g)
  refine ⟨i, d i, k', hi, ?_, ?_, ?_⟩
  · have he : ∑ g, ‖k' g‖^2 = ∑ g, ‖k g‖^2 :=
      Fintype.sum_equiv e.symm.toEquiv _ _ (fun g => rfl)
    rw [he, hk, Fintype.card_congr e.toEquiv]
  · intro g
    simp only [k', map_inv, hki]
  · intro x hx
    have ht := congrArg inc (hka ⟨x, hx⟩)
    have hix : inc ⟨x, hx⟩ = x := rfl
    have ht' : ∑ g : (H i).subgroupOf J, k g • ρ (g.val.val) x = x := by
      simpa only [map_sum, map_smul, hinc, hix] using ht
    rw [complexFourier, LinearMap.sum_apply]
    calc
      _ = ∑ g : (H i).subgroupOf J, k g • ρ (g.val.val) x := by
        exact Fintype.sum_equiv e.symm.toEquiv _ _ (fun g => rfl)
      _ = x := ht'

end ComponentKernel
end
end PartialPermutation

end

end OAI
end

-- DegreeTransfer.lean:5-81
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped MonoidAlgebra BigOperators
open scoped BigOperators

namespace PartialPermutation
noncomputable section
variable {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {b : ℕ} (H : Fin b → Subgroup G)

lemma joint_small_type_cover (hb : 0 < b) (hD : 0 < Module.finrank ℂ V)
    (hρ : IsUnitary ρ)
    (hcomm : ∀ i j, i ≠ j → ∀ g ∈ H i, ∀ k ∈ H j, Commute g k)
    (c : isotypicComponents ℂ[↥(⨆ i, H i)] (Representation.asModule (ρ.comp (⨆ i, H i).subtype))) :
    ∃ i, ∀ x ∈ componentSpace (ρ.comp (⨆ i, H i).subtype) c,
      complexFourier (ρ.comp (H i).subtype)
        (smallTypeKernel (H i) ((Module.finrank ℂ V : ℝ)^(1 / (b : ℝ)))) x = x := by
  let J := ⨆ i, H i
  let ρJ : Representation ℂ J V := ρ.comp J.subtype
  obtain ⟨i, d, k, hd, hk, hki, hka⟩ := component_kernel ρ H hb hD hρ hcomm c
  let σ : Subrepresentation (ρ.comp (H i).subtype) :=
    { toSubmodule := componentSpace ρJ c
      apply_mem_toSubmodule := fun g v hv =>
        componentSpace_invariant ρJ c ⟨g, le_iSup H i g.property⟩ v hv }
  have hu : IsUnitary σ.toRepresentation := fun g x y => hρ g x y
  have ha : complexFourier σ.toRepresentation k = 1 := by
    ext x
    rw [complexFourier_subrep]
    exact hka x.val x.property
  have hs := smallTypeKernel_identity_of_kernel σ.toRepresentation hu k d
    ((Module.finrank ℂ V : ℝ)^(1 / (b : ℝ))) hd hk ha
  refine ⟨i, fun x hx => ?_⟩
  have ht := congrArg (fun A : Module.End ℂ σ.toSubmodule => A ⟨x, hx⟩) hs
  have ht' := congrArg (fun y : σ.toSubmodule => (y : V)) ht
  rw [complexFourier_subrep] at ht'
  exact ht'

theorem small_degree_sum_transfer [Representation.IsIrreducible ρ]
    (hb : 0 < b) (hρ : IsUnitary ρ)
    (hcomm : ∀ i j, i ≠ j → ∀ g ∈ H i, ∀ k ∈ H j, Commute g k)
    (f : G → ℝ) (B : ℝ) (hf : ∀ g, 0 ≤ f g) (hcap : ∀ i, LeftCosetCap f (H i) B) :
    (Module.finrank ℂ V : ℝ) * hsNormSq (complexFourier ρ (fun g => f g)) ≤
      B * mass f * ∑ i, smallDegreeSum (H i) ((Module.finrank ℂ V : ℝ)^(1 / (b : ℝ))) := by
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have hD : 0 < Module.finrank ℂ V := Module.finrank_pos
  let R := (Module.finrank ℂ V : ℝ)^(1 / (b : ℝ))
  let P (i : Fin b) := complexFourier (ρ.comp (H i).subtype) (smallTypeKernel (H i) R)
  have hp (i : Fin b) : LinearMap.adjoint (P i) = P i :=
    complexFourier_selfAdjoint (G := H i) (ρ.comp (H i).subtype)
      (fun (g : H i) => hρ g) _ (smallTypeKernel_inv R)
  have hcover := component_projection_cover_hs (G := ↥(⨆ i, H i))
    (ρ.comp (⨆ i, H i).subtype) (fun (g : ↥(⨆ i, H i)) => hρ g) P hp
    (joint_small_type_cover ρ H hb hD hρ hcomm) (complexFourier ρ (fun g => f g))
  calc
    _ ≤ (Module.finrank ℂ V : ℝ) * ∑ i, hsNormSq (complexFourier ρ (fun g => f g) * P i) :=
      mul_le_mul_of_nonneg_left hcover (by positivity)
    _ = ∑ i, (Module.finrank ℂ V : ℝ) * hsNormSq (complexFourier ρ (fun g => f g) * P i) :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ i, B * mass f * smallDegreeSum (H i) R :=
      Finset.sum_le_sum (fun i _ => small_type_hs_bound ρ hρ (H i) R f B hf (hcap i))
    _ = _ := by rw [Finset.mul_sum]

end
end PartialPermutation

end

end OAI
end

-- ReciprocalTransfer.lean:4-90
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped MonoidAlgebra BigOperators
open scoped BigOperators

namespace PartialPermutation
noncomputable section

lemma inverseDegreeSum_nonneg (G : Type*) [Group G] [Fintype G] (u : ℝ) :
    0 ≤ inverseDegreeSum G u := by
  exact Finset.sum_nonneg (fun c _ => Real.rpow_nonneg (by positivity) _)

lemma smallDegreeSum_le_inverseDegreeSum (G : Type*) [Group G] [Fintype G]
    {u R : ℝ} (hu : 0 < u) (hR : 0 < R) :
    smallDegreeSum G R ≤ R^(u+2) * inverseDegreeSum G u := by
  rw [smallDegreeSum, inverseDegreeSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  split_ifs with hc
  · have hd : 0 < (irreducibleDegree c : ℝ) := by
      have : Nontrivial (irreducibleSpace c) :=
        IsSimpleModule.nontrivial ℂ[G] (irreducibleRep c).asModule
      exact_mod_cast (Module.finrank_pos : 0 < irreducibleDegree c)
    calc
      (irreducibleDegree c : ℝ)^2 =
          (irreducibleDegree c : ℝ)^(u+2) * (irreducibleDegree c : ℝ)^(-u) := by
        rw [← Real.rpow_add hd]
        ring_nf
        rw [Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hd.le hc (by linarith)) (Real.rpow_nonneg hd.le _)
  · positivity

variable {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {b : ℕ} (H : Fin b → Subgroup G)

theorem inverse_degree_sum_transfer [Representation.IsIrreducible ρ]
    (hb : 0 < b) (hρ : IsUnitary ρ)
    (hcomm : ∀ i j, i ≠ j → ∀ g ∈ H i, ∀ k ∈ H j, Commute g k)
    (f : G → ℝ) (B u : ℝ) (hf : ∀ g, 0 ≤ f g) (hu : 0 < u)
    (hcap : ∀ i, LeftCosetCap f (H i) B) :
    hsNormSq (complexFourier ρ (fun g => f g)) ≤
      B * mass f * (Module.finrank ℂ V : ℝ)^(-1 + (u+2)/(b : ℝ)) *
        ∑ i, inverseDegreeSum (H i) u := by
  have : Nontrivial V := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have hD : 0 < (Module.finrank ℂ V : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℂ V)
  have hB : 0 ≤ B := by
    let i : Fin b := ⟨0, hb⟩
    have hp : (0 : ℝ) < (H i).index := by
      exact_mod_cast Nat.pos_of_ne_zero (H i).index_ne_zero_of_finite
    have hz : 0 ≤ B / (H i).index :=
      (Finset.sum_nonneg (fun (g : H i) _ => hf (1*g))).trans (hcap i 1)
    simpa only [div_mul_cancel₀ B hp.ne'] using mul_nonneg hz hp.le
  have hm : 0 ≤ mass f := Finset.sum_nonneg (fun g _ => hf g)
  have ht := small_degree_sum_transfer ρ H hb hρ hcomm f B hf hcap
  have hs : ∑ i, smallDegreeSum (H i) ((Module.finrank ℂ V : ℝ)^(1 / (b : ℝ))) ≤
      (Module.finrank ℂ V : ℝ)^((u+2)/(b : ℝ)) * ∑ i, inverseDegreeSum (H i) u := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have ht := smallDegreeSum_le_inverseDegreeSum (H i) hu (Real.rpow_pos_of_pos hD (1/(b : ℝ)))
    rw [← Real.rpow_mul hD.le] at ht
    convert ht using 1; congr 2; ring
  have hn := ht.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hB hm))
  apply (mul_le_mul_iff_right₀ hD).mp
  calc
    _ ≤ _ := hn
    _ = _ := by
      rw [show (u+2)/(b : ℝ) = (-1+(u+2)/(b : ℝ))+1 by ring,
        Real.rpow_add hD, Real.rpow_one]
      ring_nf

end
end PartialPermutation

end

end OAI
end

-- Equivalences.lean:4-106
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped MonoidAlgebra BigOperators
open scoped BigOperators

namespace PartialPermutation
noncomputable section
variable {G K V W : Type*} [Group G] [Group K]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def subrepresentationCompEquiv (ρ : Representation ℂ G V) (e : K ≃* G) :
    Subrepresentation (ρ.comp e.toMonoidHom) ≃o Subrepresentation ρ where
  toFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := by
        intro g v hv
        simpa using S.apply_mem_toSubmodule (e.symm g) hv }
  invFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun g v hv => S.apply_mem_toSubmodule (e g) hv }
  left_inv S := by ext; rfl
  right_inv S := by ext; rfl
  map_rel_iff' := Iff.rfl

instance irreducible_comp_mulEquiv (ρ : Representation ℂ G V)
    [Representation.IsIrreducible ρ] (e : K ≃* G) :
    Representation.IsIrreducible (ρ.comp e.toMonoidHom) :=
  (subrepresentationCompEquiv ρ e).isSimpleOrder_iff.mpr inferInstance

def representationEquivComp {ρ σ : Representation ℂ G V}
    (a : Representation.Equiv ρ σ) (e : K →* G) :
    Representation.Equiv (ρ.comp e) (σ.comp e) :=
  Representation.Equiv.mk a.toLinearEquiv (fun g => a.isIntertwining' (e g))

def representationEquivCompGeneral {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (a : Representation.Equiv ρ σ) (e : K →* G) :
    Representation.Equiv (ρ.comp e) (σ.comp e) :=
  Representation.Equiv.mk a.toLinearEquiv (fun g => a.isIntertwining' (e g))

variable [Fintype G] [Fintype K]

def irreducibleIndexMap (e : G ≃* K) (c : IrreducibleIndex G) : IrreducibleIndex K :=
  (irreducibleRep_complete ((irreducibleRep c).comp e.symm.toMonoidHom)).choose

lemma irreducibleIndexMap_spec (e : G ≃* K) (c : IrreducibleIndex G) :
    Nonempty (Representation.Equiv (irreducibleRep (irreducibleIndexMap e c))
      ((irreducibleRep c).comp e.symm.toMonoidHom)) :=
  (irreducibleRep_complete ((irreducibleRep c).comp e.symm.toMonoidHom)).choose_spec.1

lemma irreducibleIndexMap_inverse (e : G ≃* K) (c : IrreducibleIndex G) :
    irreducibleIndexMap e.symm (irreducibleIndexMap e c) = c := by
  obtain ⟨a⟩ := irreducibleIndexMap_spec e c
  obtain ⟨b⟩ := irreducibleIndexMap_spec e.symm (irreducibleIndexMap e c)
  have h : Nonempty (Representation.Equiv
      (irreducibleRep (irreducibleIndexMap e.symm (irreducibleIndexMap e c)))
      (irreducibleRep c)) := by
    refine ⟨Representation.Equiv.mk (b.toLinearEquiv.trans a.toLinearEquiv) ?_⟩
    intro g
    apply LinearMap.ext
    intro x
    change a (b (irreducibleRep _ g x)) = irreducibleRep c g (a (b x))
    calc
      _ = a (irreducibleRep (irreducibleIndexMap e c) (e g) (b x)) :=
        congrArg a (congrArg (fun L : _ →ₗ[ℂ] _ => L x) (b.isIntertwining' g))
      _ = _ := by
        have ha := congrArg (fun L : _ →ₗ[ℂ] _ => L (b x)) (a.isIntertwining' (e g))
        change a (irreducibleRep (irreducibleIndexMap e c) (e g) (b x)) =
          irreducibleRep c (e.symm (e g)) (a (b x)) at ha
        simpa only [MulEquiv.symm_apply_apply] using ha
  exact (componentRep_equiv_iff (regularRep G) _ _).mp h

def irreducibleIndexEquiv (e : G ≃* K) : IrreducibleIndex G ≃ IrreducibleIndex K where
  toFun := irreducibleIndexMap e
  invFun := irreducibleIndexMap e.symm
  left_inv := irreducibleIndexMap_inverse e
  right_inv := irreducibleIndexMap_inverse e.symm

lemma irreducibleDegree_map (e : G ≃* K) (c : IrreducibleIndex G) :
    irreducibleDegree (irreducibleIndexMap e c) = irreducibleDegree c := by
  obtain ⟨a⟩ := irreducibleIndexMap_spec e c
  exact a.toLinearEquiv.finrank_eq

lemma inverseDegreeSum_equiv (e : G ≃* K) (u : ℝ) :
    inverseDegreeSum G u = inverseDegreeSum K u := by
  apply Fintype.sum_equiv (irreducibleIndexEquiv e)
  intro c
  change (irreducibleDegree c : ℝ)^(-u) = (irreducibleDegree (irreducibleIndexMap e c) : ℝ)^(-u)
  rw [irreducibleDegree_map]

end
end PartialPermutation

end

end OAI
end

-- SymmetricTransfer.lean:5-85
section
namespace OAI

section
open scoped Classical
open scoped BigOperators ComplexConjugate MonoidAlgebra
open scoped BigOperators ComplexConjugate
open scoped MonoidAlgebra BigOperators
open scoped BigOperators MonoidAlgebra Classical

attribute [local instance] Classical.propDecidable
open scoped MonoidAlgebra BigOperators
open scoped BigOperators

namespace PartialPermutation
noncomputable section

def permBlockEquiv {X : Type*} (M : Set X) : Equiv.Perm M ≃* blockSubgroup M where
  toEquiv := Equiv.Perm.subtypeEquivSubtypePerm (fun x => x ∈ M)
  map_mul' f g := by
    apply Subtype.ext
    exact Equiv.Perm.ofSubtype.map_mul f g

def blockSubgroupSnEquiv {X : Type*} [Fintype X] [DecidableEq X] (M : Set X) :
    blockSubgroup M ≃* Equiv.Perm (Fin (Fintype.card M)) :=
  (permBlockEquiv M).symm.trans (Fintype.equivFin M).permCongrHom

lemma inverseDegreeSum_block {X : Type*} [Fintype X] [DecidableEq X] (M : Set X) (u : ℝ) :
    inverseDegreeSum (blockSubgroup M) u =
      inverseDegreeSum (Equiv.Perm (Fin (Fintype.card M))) u :=
  inverseDegreeSum_equiv (blockSubgroupSnEquiv M) u

def SymmetricReciprocalDegreeBoundedStatement : Prop :=
  ∀ u : ℝ, 0 < u →
    BddAbove {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = symmetricInverseDegreeSum n u}

def ComplementaryCosetsStatement : Prop :=
  ∀ (n b : ℕ) (_ : 0 < b) (M : Fin b → Set (Fin n)),
    (∀ i, (M i).Nonempty) →
    Pairwise (fun i j => Disjoint (M i) (M j)) → (⋃ i, M i) = Set.univ →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V),
      Representation.IsIrreducible ρ → IsUnitary ρ →
      ∀ (f : Equiv.Perm (Fin n) → ℝ) (B u : ℝ),
      (∀ g, 0 ≤ f g) → mass f ≤ 1 → 0 < u →
      (∀ i, LeftCosetCap f (blockSubgroup (M i)) B) →
      (hsNormSq (complexFourier ρ (fun g => f g)) ≤
        b * B * symmetricDegreeConstant u *
          (Module.finrank ℂ V : ℝ)^(-1+(u+2)/(b : ℝ))) ∧
      (‖LinearMap.toContinuousLinearMap (complexFourier ρ (fun g => f g))‖^2 ≤
        b * B * symmetricDegreeConstant u *
          (Module.finrank ℂ V : ℝ)^(-1+(u+2)/(b : ℝ)))

lemma inverseDegreeSum_block_sum {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    (M : I → Set X) (u : ℝ) :
    (∑ i, inverseDegreeSum (blockSubgroup (M i)) u) =
      ∑ i, symmetricInverseDegreeSum (Fintype.card (M i)) u := by
  apply Finset.sum_congr rfl
  intro i _
  exact inverseDegreeSum_block (M i) u

theorem symmetric_block_degree_transfer {n b : ℕ} (hb : 0 < b)
    (M : Fin b → Set (Fin n)) (hdis : Pairwise (fun i j => Disjoint (M i) (M j)))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
    [Representation.IsIrreducible ρ] (hρ : IsUnitary ρ)
    (f : Equiv.Perm (Fin n) → ℝ) (B u : ℝ) (hf : ∀ g, 0 ≤ f g) (hu : 0 < u)
    (hcap : ∀ i, LeftCosetCap f (blockSubgroup (M i)) B) :
    hsNormSq (complexFourier ρ (fun g => f g)) ≤
      B * mass f * (Module.finrank ℂ V : ℝ)^(-1 + (u+2)/(b : ℝ)) *
        ∑ i, symmetricInverseDegreeSum (Fintype.card (M i)) u := by
  have h := inverse_degree_sum_transfer ρ (fun i => blockSubgroup (M i)) hb hρ
    (fun i j hij g hg k hk => blockSubgroup_commute (hdis hij) hg hk) f B u hf hu hcap
  rw [inverseDegreeSum_block_sum M u] at h
  exact h

end
end PartialPermutation

end

end OAI
end

-- StandardTableaux.lean:3-54
section
namespace OAI

section
namespace PartialPermutation
namespace Tableau

noncomputable section
open Finset

def StandardFilling (α : Type*) [Fintype α] [PartialOrder α] :=
  {e : α ≃ Fin (Fintype.card α) // StrictMono e}

instance (α : Type*) [Fintype α] [PartialOrder α] : Fintype (StandardFilling α) :=
  by
    classical
    unfold StandardFilling
    infer_instance

def standardCount (μ : YoungDiagram) : ℕ :=
  Fintype.card (StandardFilling μ.cells)

def maxLine (μ : YoungDiagram) : ℕ := max (μ.rowLen 0) (μ.colLen 0)
def deficit (μ : YoungDiagram) : ℕ := μ.cells.card - maxLine μ

def chosenFilling (α : Type*) [Fintype α] [PartialOrder α] : StandardFilling α := by
  letI : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  let e : LinearExtension α ≃o Fin (Fintype.card α) :=
    (Fintype.orderIsoFinOfCardEq (LinearExtension α) (by rfl)).symm
  refine ⟨{toFun := fun a => e (toLinearExtension a)
           invFun := fun i => (e.symm i : α)
           left_inv := ?_
           right_inv := ?_}, ?_⟩
  · intro a
    exact e.symm_apply_apply a
  · intro i
    exact e.apply_symm_apply i
  · intro a b hab
    apply e.strictMono
    apply lt_of_le_of_ne (toLinearExtension.monotone hab.le)
    intro h
    exact (ne_of_lt hab) h

lemma standardCount_pos (μ : YoungDiagram) : 0 < standardCount μ := by
  let : Nonempty (StandardFilling μ.cells) := ⟨chosenFilling _⟩
  exact Fintype.card_pos

end
end Tableau
end PartialPermutation
end

end OAI
end

-- RankFillings.lean:4-107
section
namespace OAI

section
namespace PartialPermutation
namespace Tableau
noncomputable section
open Finset

lemma exists_rankEnumeration (α ι : Type*) [Fintype α] [LinearOrder ι]
    (r : α → ι) :
    ∃ e : α ≃ Fin (Fintype.card α), ∀ a b, r a < r b → e a < e b := by
  classical
  let e₀ := Fintype.equivFin α
  let key : α → ι ×ₗ Fin (Fintype.card α) := fun a => toLex (r a, e₀ a)
  have hk : Function.Injective key := by
    intro a b h
    exact e₀.injective (congrArg (fun z : ι ×ₗ Fin (Fintype.card α) => (ofLex z).2) h)
  let : LinearOrder α := LinearOrder.lift' key hk
  let e := (Fintype.orderIsoFinOfCardEq α rfl).symm
  refine ⟨e.toEquiv, ?_⟩
  intro a b h
  apply e.strictMono
  exact Prod.Lex.left _ _ h

def fiberPermutation {α ι : Type*} (r : α → ι)
    (p : ∀ i, Equiv.Perm {a // r a = i}) : Equiv.Perm α :=
  (Equiv.sigmaFiberEquiv r).symm.trans
    ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv r))

lemma fiberPermutation_apply {α ι : Type*} (r : α → ι)
    (p : ∀ i, Equiv.Perm {a // r a = i}) (a : α) :
    fiberPermutation r p a = (p (r a) ⟨a,rfl⟩).1 := rfl

lemma fiberPermutation_rank {α ι : Type*} (r : α → ι)
    (p : ∀ i, Equiv.Perm {a // r a = i}) (a : α) :
    r (fiberPermutation r p a) = r a := (p (r a) ⟨a,rfl⟩).2

lemma fiberPermutation_injective {α ι : Type*} (r : α → ι) :
    Function.Injective (fiberPermutation r) := by
  intro p q h
  funext i
  apply Equiv.ext
  rintro ⟨a,ha⟩
  subst i
  apply Subtype.ext
  exact Equiv.congr_fun h a

lemma rank_factorial_le_filling_count (α ι : Type*) [Fintype α] [PartialOrder α]
    [Fintype ι] [LinearOrder ι] (r : α → ι) (hr : StrictMono r) :
    (∏ i, (Fintype.card {a // r a = i}).factorial) ≤
      Fintype.card (StandardFilling α) := by
  classical
  obtain ⟨e,he⟩ := exists_rankEnumeration α ι r
  let f : (∀ i, Equiv.Perm {a // r a = i}) → StandardFilling α := fun p =>
    ⟨(fiberPermutation r p).trans e, fun a b hab => he _ _ (by
      simpa only [fiberPermutation_rank] using hr hab)⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply fiberPermutation_injective r
    apply Equiv.ext
    intro a
    apply e.injective
    exact congrArg (fun t : StandardFilling α => t.1 a) hpq
  simpa only [Fintype.card_pi, Fintype.card_perm] using Fintype.card_le_of_injective f hf

lemma two_pow_pred_le_factorial (n : ℕ) : 2^(n-1) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [Nat.factorial_succ]
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc
        2^(n+1) = 2 * 2^n := by rw [pow_succ]; omega
        _ ≤ (n+2) * (n+1).factorial := Nat.mul_le_mul (by omega) ih

lemma power_count_sub_ranks_le_factorials (ι : Type*) [Fintype ι] (a : ι → ℕ) :
    2^((∑ i, a i)-Fintype.card ι) ≤ ∏ i, (a i).factorial := by
  classical
  have h : ∑ i, a i ≤ (∑ i, (a i-1)) + Fintype.card ι := by
    calc
      _ ≤ ∑ i, (a i-1+1) := Finset.sum_le_sum (fun i _ => by omega)
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  calc
    _ ≤ 2^(∑ i, (a i-1)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ∏ i, 2^(a i-1) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Finset.prod_le_prod (fun index _ => two_pow_pred_le_factorial (a index))

lemma rank_power_le_filling_count (α ι : Type*) [Fintype α] [PartialOrder α]
    [Fintype ι] [LinearOrder ι] (r : α → ι) (hr : StrictMono r) :
    2^(Fintype.card α - Fintype.card ι) ≤ Fintype.card (StandardFilling α) := by
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv r)
  rw [Fintype.card_sigma] at hh
  rw [← hh]
  exact (power_count_sub_ranks_le_factorials ι (fun i => Fintype.card {a // r a=i})).trans
    (rank_factorial_le_filling_count α ι r hr)

end
end Tableau
end PartialPermutation
end

end OAI
end

-- DiagonalBounds.lean:4-58
section
namespace OAI

section
namespace PartialPermutation
namespace Tableau
noncomputable section
open Finset

def diagonalIndices (μ : YoungDiagram) : Finset ℕ := μ.cells.image (fun x => x.1+x.2)

def diagonalRank (μ : YoungDiagram) (x : μ.cells) : diagonalIndices μ :=
  ⟨x.1.1+x.1.2, Finset.mem_image.mpr ⟨x.1,x.2,rfl⟩⟩

lemma diagonalRank_strictMono (μ : YoungDiagram) : StrictMono (diagonalRank μ) := by
  intro x y hxy
  have h1 : x.1.1 ≤ y.1.1 := hxy.le.1
  have h2 : x.1.2 ≤ y.1.2 := hxy.le.2
  have hn : x.1 ≠ y.1 := fun h => (ne_of_lt hxy) (Subtype.ext h)
  change x.1.1+x.1.2 < y.1.1+y.1.2
  by_contra h
  apply hn
  exact Prod.ext (by omega) (by omega)

lemma diagonal_factorial_lower_bound (μ : YoungDiagram) :
    (∏ k : diagonalIndices μ,
      (Fintype.card {x : μ.cells // diagonalRank μ x = k}).factorial) ≤ standardCount μ :=
  rank_factorial_le_filling_count _ _ (diagonalRank μ) (diagonalRank_strictMono μ)

lemma diagonal_power_lower_bound (μ : YoungDiagram) :
    2^(μ.cells.card - (diagonalIndices μ).card) ≤ standardCount μ := by
  simpa only [Fintype.card_coe, standardCount] using
    rank_power_le_filling_count _ _ (diagonalRank μ) (diagonalRank_strictMono μ)

lemma diagonal_count_le (μ : YoungDiagram) : (diagonalIndices μ).card ≤ 2*maxLine μ-1 := by
  apply (Finset.card_le_card (t := Finset.range (2*maxLine μ-1)) ?_).trans_eq (Finset.card_range _)
  intro k hk
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hk
  have hj : j < maxLine μ := (μ.mem_iff_lt_rowLen.mp hij).trans_le
    ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans (le_max_left _ _))
  have hi : i < maxLine μ := (μ.mem_iff_lt_colLen.mp hij).trans_le
    ((μ.colLen_anti 0 j (Nat.zero_le _)).trans (le_max_right _ _))
  simp only [Finset.mem_range]
  omega

lemma width_height_power_lower_bound (μ : YoungDiagram) :
    2^(μ.cells.card - (2*maxLine μ-1)) ≤ standardCount μ :=
  (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (diagonal_count_le μ) _)).trans
    (diagonal_power_lower_bound μ)

end
end Tableau
end PartialPermutation
end

end OAI
end

-- FillingExtensions.lean:4-116
section
namespace OAI

section
namespace PartialPermutation
namespace Tableau
noncomputable section
open Finset

section Extension
variable {α β : Type*} [Fintype α] [PartialOrder α] [Fintype β] [PartialOrder β]

def fillingCongr (e : α ≃o β) : StandardFilling α ≃ StandardFilling β where
  toFun T := ⟨e.symm.toEquiv.trans (T.1.trans (finCongr (Fintype.card_congr e.toEquiv))),
    (Fin.cast_strictMono (Fintype.card_congr e.toEquiv)).comp (T.2.comp e.symm.strictMono)⟩
  invFun T := ⟨e.toEquiv.trans (T.1.trans (finCongr (Fintype.card_congr e.symm.toEquiv))),
    (Fin.cast_strictMono (Fintype.card_congr e.symm.toEquiv)).comp (T.2.comp e.strictMono)⟩
  left_inv T := by apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext; simp
  right_inv T := by apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext; simp

omit [PartialOrder α] in
lemma sum_subtype_card (P : α → Prop) [DecidablePred P] :
    Fintype.card {a // P a} + Fintype.card {a // ¬P a} = Fintype.card α := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl P)

def concatEnumeration (P : α → Prop) [DecidablePred P]
    (T : StandardFilling {a // P a}) (U : StandardFilling {a // ¬P a}) :
    α ≃ Fin (Fintype.card α) :=
  (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr T.1 U.1).trans
    (finSumFinEquiv.trans (finCongr (sum_subtype_card P))))

lemma concatEnumeration_pos (P : α → Prop) [DecidablePred P]
    (T : StandardFilling {a // P a}) (U : StandardFilling {a // ¬P a})
    (a : α) (ha : P a) : (concatEnumeration P T U a).val = (T.1 ⟨a,ha⟩).val := by
  simp [concatEnumeration, Equiv.sumCompl_symm_apply_of_pos ha]

lemma concatEnumeration_neg (P : α → Prop) [DecidablePred P]
    (T : StandardFilling {a // P a}) (U : StandardFilling {a // ¬P a})
    (a : α) (ha : ¬P a) : (concatEnumeration P T U a).val =
      Fintype.card {a // P a} + (U.1 ⟨a,ha⟩).val := by
  simp [concatEnumeration, Equiv.sumCompl_symm_apply_of_neg ha]

def extendFilling (P : α → Prop) [DecidablePred P] (hP : IsLowerSet {a | P a})
    (T : StandardFilling {a // P a}) (U : StandardFilling {a // ¬P a}) :
    StandardFilling α := by
  refine ⟨concatEnumeration P T U, ?_⟩
  intro a b hab
  change (concatEnumeration P T U a).val < (concatEnumeration P T U b).val
  by_cases ha : P a <;> by_cases hb : P b
  · rw [concatEnumeration_pos P T U a ha, concatEnumeration_pos P T U b hb]
    exact T.2 (show (⟨a,ha⟩ : {a // P a}) < ⟨b,hb⟩ from hab)
  · rw [concatEnumeration_pos P T U a ha, concatEnumeration_neg P T U b hb]
    have h := (T.1 ⟨a,ha⟩).isLt
    omega
  · exact (ha (hP hab.le hb)).elim
  · rw [concatEnumeration_neg P T U a ha, concatEnumeration_neg P T U b hb]
    exact Nat.add_lt_add_left (U.2 (show (⟨a,ha⟩ : {a // ¬P a}) < ⟨b,hb⟩ from hab)) _

lemma filling_count_mono_lowerSet (P : α → Prop) [DecidablePred P]
    (hP : IsLowerSet {a | P a}) :
    Fintype.card (StandardFilling {a // P a}) ≤ Fintype.card (StandardFilling α) := by
  let U := chosenFilling {a // ¬P a}
  apply Fintype.card_le_of_injective (fun T => extendFilling P hP T U)
  intro T S he
  apply Subtype.ext
  apply Equiv.ext
  intro a
  apply Fin.ext
  have h := congrArg (fun T : StandardFilling α => (T.1 a.1).val) he
  change (concatEnumeration P T U a.1).val = (concatEnumeration P S U a.1).val at h
  simpa only [concatEnumeration_pos P _ _ _ a.2] using h

lemma filling_count_mono_complement (P : α → Prop) [DecidablePred P]
    (hP : IsLowerSet {a | P a}) :
    Fintype.card (StandardFilling {a // ¬P a}) ≤ Fintype.card (StandardFilling α) := by
  let T := chosenFilling {a // P a}
  apply Fintype.card_le_of_injective (fun U => extendFilling P hP T U)
  intro U V he
  apply Subtype.ext
  apply Equiv.ext
  intro a
  apply Fin.ext
  have h := congrArg (fun S : StandardFilling α => (S.1 a.1).val) he
  change (concatEnumeration P T U a.1).val = (concatEnumeration P T V a.1).val at h
  simp only [concatEnumeration_neg P _ _ _ a.2] at h
  exact Nat.add_left_cancel h

end Extension

def subdiagramCellsEquiv {μ ν : YoungDiagram} (h : μ ≤ ν) :
    μ.cells ≃o {x : ν.cells // x.1 ∈ μ.cells} where
  toFun x := ⟨⟨x.1,h x.2⟩,x.2⟩
  invFun x := ⟨x.1.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma standardCount_mono {μ ν : YoungDiagram} (h : μ ≤ ν) :
    standardCount μ ≤ standardCount ν := by
  classical
  have hh : IsLowerSet {x : ν.cells | x.1 ∈ μ.cells} := by
    intro x y hxy hy
    exact μ.isLowerSet hxy hy
  have hcard := Fintype.card_congr (fillingCongr (subdiagramCellsEquiv h))
  unfold standardCount
  rw [hcard]
  exact filling_count_mono_lowerSet _ hh

end
end Tableau
end PartialPermutation
end

end OAI
end

-- Interleavings.lean:4-98
section
namespace OAI

section
namespace PartialPermutation
namespace Tableau
noncomputable section
open Finset

section Interleave
variable {α : Type*} [Fintype α] [PartialOrder α]

omit [PartialOrder α] in
lemma interleaving_compl_card (P : α → Prop) [DecidablePred P]
    (s : {s : Finset (Fin (Fintype.card α)) // s.card=Fintype.card {a // P a}}) :
    s.1ᶜ.card = Fintype.card {a // ¬P a} := by
  rw [Finset.card_compl, Fintype.card_fin, s.2, Fintype.card_subtype_compl]

def interleavingEnumeration (P : α → Prop) [DecidablePred P]
    (T : StandardFilling {a // P a}) (U : StandardFilling {a // ¬P a})
    (s : {s : Finset (Fin (Fintype.card α)) // s.card=Fintype.card {a // P a}}) :
    α ≃ Fin (Fintype.card α) :=
  (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr T.1 U.1).trans
    (finSumEquivOfFinset s.2 (interleaving_compl_card P s)))

lemma interleavingEnumeration_pos (P : α → Prop) [DecidablePred P]
    (T : StandardFilling {a // P a}) (U : StandardFilling {a // ¬P a})
    (s : {s : Finset (Fin (Fintype.card α)) // s.card=Fintype.card {a // P a}})
    (a : α) (ha : P a) :
    interleavingEnumeration P T U s a = s.1.orderEmbOfFin s.2 (T.1 ⟨a,ha⟩) := by
  simp [interleavingEnumeration, Equiv.sumCompl_symm_apply_of_pos ha]

lemma interleavingEnumeration_neg (P : α → Prop) [DecidablePred P]
    (T : StandardFilling {a // P a}) (U : StandardFilling {a // ¬P a})
    (s : {s : Finset (Fin (Fintype.card α)) // s.card=Fintype.card {a // P a}})
    (a : α) (ha : ¬P a) :
    interleavingEnumeration P T U s a = s.1ᶜ.orderEmbOfFin
      (interleaving_compl_card P s) (U.1 ⟨a,ha⟩) := by
  simp [interleavingEnumeration, Equiv.sumCompl_symm_apply_of_neg ha]

def interleaveFilling (P : α → Prop) [DecidablePred P]
    (hP : ∀ a b, a < b → (P a ↔ P b))
    (T : StandardFilling {a // P a}) (U : StandardFilling {a // ¬P a})
    (s : {s : Finset (Fin (Fintype.card α)) // s.card=Fintype.card {a // P a}}) :
    StandardFilling α := by
  refine ⟨interleavingEnumeration P T U s, ?_⟩
  intro a b hab
  by_cases ha : P a
  · have hb := (hP a b hab).mp ha
    rw [interleavingEnumeration_pos P T U s a ha, interleavingEnumeration_pos P T U s b hb]
    exact (s.1.orderEmbOfFin s.2).strictMono (T.2 hab)
  · have hb : ¬P b := fun hp => ha ((hP a b hab).mpr hp)
    rw [interleavingEnumeration_neg P T U s a ha, interleavingEnumeration_neg P T U s b hb]
    exact (s.1ᶜ.orderEmbOfFin _).strictMono (U.2 hab)

lemma interleaveFilling_injective (P : α → Prop) [DecidablePred P]
    (hP : ∀ a b, a < b → (P a ↔ P b))
    (T : StandardFilling {a // P a}) (U : StandardFilling {a // ¬P a}) :
    Function.Injective (interleaveFilling P hP T U) := by
  intro s t hst
  have hval := congrArg Subtype.val hst
  have hsr : Set.range (fun a : {a // P a} => interleavingEnumeration P T U s a.1) = s.1 := by
    have heq : (fun a : {a // P a} => interleavingEnumeration P T U s a.1) =
        (s.1.orderEmbOfFin s.2) ∘ T.1 := by
      funext a
      exact interleavingEnumeration_pos P T U s a.1 a.2
    rw [heq, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin]
  have htr : Set.range (fun a : {a // P a} => interleavingEnumeration P T U t a.1) = t.1 := by
    have heq : (fun a : {a // P a} => interleavingEnumeration P T U t a.1) =
        (t.1.orderEmbOfFin t.2) ∘ T.1 := by
      funext a
      exact interleavingEnumeration_pos P T U t a.1 a.2
    rw [heq, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin]
  apply Subtype.ext
  apply Finset.coe_injective
  rw [← hsr, ← htr]
  congr 1
  funext a
  exact Equiv.congr_fun hval a.1

lemma interleaving_binomial_lower_bound (P : α → Prop) [DecidablePred P]
    (hP : ∀ a b, a < b → (P a ↔ P b)) :
    (Fintype.card α).choose (Fintype.card {a // P a}) ≤
      Fintype.card (StandardFilling α) := by
  have h := Fintype.card_le_of_injective
    (interleaveFilling P hP (chosenFilling _) (chosenFilling _))
    (interleaveFilling_injective P hP (chosenFilling _) (chosenFilling _))
  simpa only [Fintype.card_finset_len, Fintype.card_fin] using h
end Interleave

end
end Tableau
end PartialPermutation
end

end OAI
end

-- RowBounds.lean:5-106
section
namespace OAI

section
namespace PartialPermutation
namespace Tableau
noncomputable section
open Finset

def topPrefix (μ : YoungDiagram) (c : ℕ) (x : μ.cells) : Prop :=
  x.1.1=0 ∧ x.1.2<c

instance (μ : YoungDiagram) (c : ℕ) : DecidablePred (topPrefix μ c) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

lemma topPrefix_lower (μ : YoungDiagram) (c : ℕ) :
    IsLowerSet {x | topPrefix μ c x} := by
  intro x y hxy hy
  exact ⟨Nat.eq_zero_of_le_zero (hxy.1.trans_eq hy.1), hxy.2.trans_lt hy.2⟩

def topPrefixEquiv (μ : YoungDiagram) (c : ℕ) (hc : c ≤ μ.rowLen 0) :
    {x // topPrefix μ c x} ≃ Fin c where
  toFun x := ⟨x.1.1.2,x.2.2⟩
  invFun i := ⟨⟨(0,i), μ.mem_iff_lt_rowLen.mpr (i.2.trans_le hc)⟩,rfl,i.2⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext x.2.1.symm rfl
  right_inv _ := rfl

lemma topPrefix_card (μ : YoungDiagram) (c : ℕ) (hc : c ≤ μ.rowLen 0) :
    Fintype.card {x // topPrefix μ c x} = c := by
  simpa using Fintype.card_congr (topPrefixEquiv μ c hc)

def topRowEquiv (μ : YoungDiagram) : {x : μ.cells // x.1.1=0} ≃ Fin (μ.rowLen 0) where
  toFun x := ⟨x.1.1.2, by have h:=μ.mem_iff_lt_rowLen.mp x.1.2; simpa [x.2] using h⟩
  invFun i := ⟨⟨(0,i), μ.mem_iff_lt_rowLen.mpr i.2⟩,rfl⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext x.2.symm rfl
  right_inv _ := rfl

lemma lower_card (μ : YoungDiagram) :
    Fintype.card {x : μ.cells // x.1.1 ≠ 0} = μ.cells.card - μ.rowLen 0 := by
  rw [Fintype.card_subtype_compl]
  have h := Fintype.card_congr (topRowEquiv μ)
  rw [Fintype.card_fin] at h
  rw [h, Fintype.card_coe]

lemma topRow_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.cells.card := by
  have h := Fintype.card_le_of_injective (topRowEquiv μ).symm
    (topRowEquiv μ).symm.injective
  have h' := Fintype.card_subtype_le (fun x : μ.cells => x.1.1=0)
  simpa only [Fintype.card_fin, Fintype.card_coe] using h.trans h'

lemma prefix_upper_card (μ : YoungDiagram) (c : ℕ) (hc : c ≤ μ.rowLen 0) :
    Fintype.card {x // ¬topPrefix μ c x} = μ.cells.card-c := by
  rw [Fintype.card_subtype_compl, topPrefix_card μ c hc, Fintype.card_coe]

def lowerInUpperEquiv (μ : YoungDiagram) (c : ℕ) :
    {x : {x // ¬topPrefix μ c x} // x.1.1.1 ≠ 0} ≃ {x : μ.cells // x.1.1 ≠ 0} where
  toFun x := ⟨x.1.1,x.2⟩
  invFun x := ⟨⟨x.1,fun h => x.2 h.1⟩,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma row_interleaving_lower_bound (μ : YoungDiagram) :
    (μ.cells.card-μ.rowLen 1).choose (μ.cells.card-μ.rowLen 0) ≤ standardCount μ := by
  let P := topPrefix μ (μ.rowLen 1)
  let Q : {x // ¬P x} → Prop := fun x => x.1.1.1 ≠ 0
  have hP := topPrefix_lower μ (μ.rowLen 1)
  have hQ : ∀ a b : {x // ¬P x}, a < b → (Q a ↔ Q b) := by
    intro a b hab
    change (a.1.1.1 ≠ 0 ↔ b.1.1.1 ≠ 0)
    have hi := hab.le.1
    have hj := hab.le.2
    constructor
    · intro ha hb
      exact ha (Nat.eq_zero_of_le_zero (hi.trans_eq hb))
    · intro hb ha
      have hcol : b.1.1.2 < μ.rowLen 1 :=
        (μ.mem_iff_lt_rowLen.mp b.1.2).trans_le (μ.rowLen_anti 1 b.1.1.1 (by omega))
      exact a.2 ⟨ha,hj.trans_lt hcol⟩
  have h := interleaving_binomial_lower_bound Q hQ
  have hc : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (by omega)
  have hcard : Fintype.card {x : {x // ¬P x} // Q x} = μ.cells.card-μ.rowLen 0 :=
    (Fintype.card_congr (lowerInUpperEquiv μ (μ.rowLen 1))).trans (lower_card μ)
  rw [hcard] at h
  have hu : Fintype.card {x // ¬P x} = μ.cells.card-μ.rowLen 1 := prefix_upper_card μ _ hc
  rw [hu] at h
  exact h.trans (filling_count_mono_complement P hP)

lemma secondRow_le_lower (μ : YoungDiagram) : μ.rowLen 1 ≤ μ.cells.card-μ.rowLen 0 := by
  let f : Fin (μ.rowLen 1) → {x : μ.cells // x.1.1 ≠ 0} := fun i =>
    ⟨⟨(1,i), μ.mem_iff_lt_rowLen.mpr i.2⟩,Nat.one_ne_zero⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun x : {x : μ.cells // x.1.1 ≠ 0} => x.1.1.2) hij
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin, lower_card] using h

end
end Tableau
end PartialPermutation
end

end OAI
end

-- Truncation.lean:4-125
section
namespace OAI

section
namespace PartialPermutation
namespace Tableau
noncomputable section
open Finset

def truncateLower (μ : YoungDiagram)
    (T : StandardFilling {x : μ.cells // x.1.1 ≠ 0}) (b : ℕ) : YoungDiagram := by
  classical
  let P : ℕ × ℕ → Prop := fun x => ∃ hx : x ∈ μ.cells,
    ∀ hn : x.1 ≠ 0, (T.1 ⟨⟨x,hx⟩,hn⟩).val < b
  refine ⟨μ.cells.filter P, ?_⟩
  intro y x hxy hy
  obtain ⟨hy,hpy⟩ := Finset.mem_filter.mp hy
  obtain ⟨_,hty⟩ := hpy
  have hx := μ.isLowerSet hxy hy
  apply Finset.mem_filter.mpr
  refine ⟨hx,hx,?_⟩
  intro hn
  have hny : y.1≠0 := by intro he; exact hn (Nat.eq_zero_of_le_zero (hxy.1.trans_eq he))
  have hmono : (T.1 ⟨⟨x,hx⟩,hn⟩).val ≤ (T.1 ⟨⟨y,hy⟩,hny⟩).val :=
    T.2.monotone (show (⟨⟨x,hx⟩,hn⟩ : {x : μ.cells // x.1.1≠0}) ≤
      ⟨⟨y,hy⟩,hny⟩ from hxy)
  exact hmono.trans_lt (hty hny)

lemma mem_truncateLower (μ : YoungDiagram)
    (T : StandardFilling {x : μ.cells // x.1.1 ≠ 0}) (b : ℕ) (x : ℕ × ℕ) :
    x ∈ (truncateLower μ T b).cells ↔ ∃ hx : x ∈ μ.cells,
      ∀ hn : x.1 ≠ 0, (T.1 ⟨⟨x,hx⟩,hn⟩).val < b := by
  classical
  simp only [truncateLower, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.choose,h⟩⟩

lemma truncateLower_le (μ : YoungDiagram)
    (T : StandardFilling {x : μ.cells // x.1.1 ≠ 0}) (b : ℕ) :
    truncateLower μ T b ≤ μ := by
  intro x hx
  exact (mem_truncateLower μ T b x).mp hx |>.choose

lemma truncateLower_topRow (μ : YoungDiagram)
    (T : StandardFilling {x : μ.cells // x.1.1 ≠ 0}) (b : ℕ) :
    (truncateLower μ T b).rowLen 0 = μ.rowLen 0 := by
  have hm : ∀ j, (0,j) ∈ truncateLower μ T b ↔ (0,j) ∈ μ := by
    intro j
    rw [← YoungDiagram.mem_cells, mem_truncateLower]
    exact ⟨fun h => h.choose, fun h => ⟨h,fun hn => (hn rfl).elim⟩⟩
  apply le_antisymm
  · by_contra h
    have hh := (hm (μ.rowLen 0)).mp ((truncateLower μ T b).mem_iff_lt_rowLen.mpr (by omega))
    exact (lt_irrefl _) (μ.mem_iff_lt_rowLen.mp hh)
  · by_contra h
    have hh := (hm ((truncateLower μ T b).rowLen 0)).mpr (μ.mem_iff_lt_rowLen.mpr (by omega))
    exact (lt_irrefl _) ((truncateLower μ T b).mem_iff_lt_rowLen.mp hh)

def truncatedLowerEquiv (μ : YoungDiagram)
    (T : StandardFilling {x : μ.cells // x.1.1 ≠ 0}) (b : ℕ)
    (hb : b ≤ μ.cells.card - μ.rowLen 0) :
    {x : (truncateLower μ T b).cells // x.1.1 ≠ 0} ≃ Fin b := by
  let incl : {x : (truncateLower μ T b).cells // x.1.1 ≠ 0} →
      {x : μ.cells // x.1.1 ≠ 0} := fun x =>
    ⟨⟨x.1.1,truncateLower_le μ T b x.1.2⟩,x.2⟩
  have hb' : b ≤ Fintype.card {x : μ.cells // x.1.1≠0} := by rwa [lower_card]
  let val : Fin b → {x : μ.cells // x.1.1 ≠ 0} := fun i =>
    T.1.symm ⟨i.val,i.isLt.trans_le hb'⟩
  have hv : ∀ i, (val i).1.1 ∈ (truncateLower μ T b).cells := by
    intro i
    apply (mem_truncateLower μ T b _).mpr
    refine ⟨(val i).1.2,?_⟩
    intro hn
    have he : (⟨⟨(val i).1.1,(val i).1.2⟩,hn⟩ : {x : μ.cells // x.1.1 ≠ 0}) = val i := rfl
    rw [he]
    simp [val]
  have ht : ∀ x, (T.1 (incl x)).val < b := by
    intro x
    exact ((mem_truncateLower μ T b x.1.1).mp x.1.2).choose_spec x.2
  refine {toFun := fun x => ⟨T.1 (incl x), ht x⟩
          invFun := fun i => ⟨⟨(val i).1.1,hv i⟩,(val i).2⟩
          left_inv := ?_
          right_inv := ?_}
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    have he : val ⟨T.1 (incl x), ht x⟩ = incl x := by simp [val]
    exact congrArg (fun y : {x : μ.cells // x.1.1≠0} => y.1.1) he
  · intro i
    apply Fin.ext
    change (T.1 (val i)).val = i.val
    simp [val]

lemma truncateLower_card (μ : YoungDiagram)
    (T : StandardFilling {x : μ.cells // x.1.1 ≠ 0}) (b : ℕ)
    (hb : b ≤ μ.cells.card - μ.rowLen 0) :
    (truncateLower μ T b).cells.card = μ.rowLen 0 + b := by
  have h := Fintype.card_congr (truncatedLowerEquiv μ T b hb)
  rw [Fintype.card_fin, lower_card, truncateLower_topRow] at h
  have hle := topRow_le_card (truncateLower μ T b)
  rw [truncateLower_topRow] at hle
  omega

lemma binomial_lower_bound (μ : YoungDiagram) (b : ℕ)
    (hb : b ≤ min (μ.rowLen 0) (μ.cells.card-μ.rowLen 0)) :
    (μ.rowLen 0).choose b ≤ standardCount μ := by
  let T := chosenFilling {x : μ.cells // x.1.1≠0}
  let ν := truncateLower μ T b
  have hb' := hb.trans (min_le_right _ _)
  have htop : ν.rowLen 0 = μ.rowLen 0 := truncateLower_topRow μ T b
  have hcard : ν.cells.card = μ.rowLen 0 + b := truncateLower_card μ T b hb'
  have hsecond := secondRow_le_lower ν
  rw [htop,hcard,Nat.add_sub_cancel_left] at hsecond
  have h := row_interleaving_lower_bound ν
  rw [htop,hcard,Nat.add_sub_cancel_left] at h
  exact ((Nat.choose_le_choose b (show μ.rowLen 0 ≤ μ.rowLen 0+b-ν.rowLen 1 by omega)).trans h).trans
    (standardCount_mono (truncateLower_le μ T b))

end
end Tableau
end PartialPermutation
end

end OAI
end

-- TailBounds.lean:5-133
section
namespace OAI

section
namespace PartialPermutation
namespace Tableau
noncomputable section
open Finset

def transposeCellsEquiv (μ : YoungDiagram) : μ.cells ≃o μ.transpose.cells where
  toFun x := ⟨x.1.swap, by simpa only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    Prod.swap_swap] using x.2⟩
  invFun x := ⟨x.1.swap, YoungDiagram.mem_transpose.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro x y; exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

lemma standardCount_transpose (μ : YoungDiagram) : standardCount μ.transpose = standardCount μ :=
  (Fintype.card_congr (fillingCongr (transposeCellsEquiv μ))).symm

lemma card_transpose (μ : YoungDiagram) : μ.transpose.cells.card = μ.cells.card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (transposeCellsEquiv μ).toEquiv).symm

lemma maxLine_transpose (μ : YoungDiagram) : maxLine μ.transpose = maxLine μ := by
  simp only [maxLine, YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose, max_comm]

lemma deficit_transpose (μ : YoungDiagram) : deficit μ.transpose = deficit μ := by
  simp only [deficit, card_transpose, maxLine_transpose]

lemma two_pow_le_centralBinom (b : ℕ) : 2^b ≤ (2*b).choose b := by
  change 2^b ≤ Nat.centralBinom b
  induction b with
  | zero => simp
  | succ b ih =>
    have he := Nat.succ_mul_centralBinom_succ b
    have hstep : 2 * Nat.centralBinom b ≤ Nat.centralBinom (b+1) := by
      by_contra h
      have hh := Nat.mul_lt_mul_of_pos_left (show Nat.centralBinom (b+1) < 2*Nat.centralBinom b by omega)
        (Nat.succ_pos b)
      nlinarith
    calc
      2^(b+1) = 2 * 2^b := by rw [pow_succ']
      _ ≤ 2 * Nat.centralBinom b := Nat.mul_le_mul_left _ ih
      _ ≤ _ := hstep

lemma tail_power_lower_bound_oriented (μ : YoungDiagram)
    (hor : μ.colLen 0 ≤ μ.rowLen 0) : 2^(deficit μ/8) ≤ standardCount μ := by
  have hL : maxLine μ = μ.rowLen 0 := max_eq_left hor
  by_cases hsmall : 4*maxLine μ ≤ μ.cells.card
  · apply le_trans (Nat.pow_le_pow_right (by omega) (show deficit μ/8 ≤
        μ.cells.card-(2*maxLine μ-1) by unfold deficit; omega))
      (width_height_power_lower_bound μ)
  · let b := min (deficit μ) (μ.rowLen 0/2)
    have hb₁ : b ≤ deficit μ := min_le_left _ _
    have hb₂ : b ≤ μ.rowLen 0/2 := min_le_right _ _
    have hba : b ≤ min (μ.rowLen 0) (μ.cells.card-μ.rowLen 0) := by
      rw [deficit,hL] at hb₁
      exact le_min (by omega) hb₁
    have hkb : deficit μ/8 ≤ b := by
      have hc := topRow_le_card μ
      dsimp [b]
      apply le_min
      · exact Nat.div_le_self _ _
      · rw [hL] at hsmall
        unfold deficit
        rw [hL]
        omega
    calc
      2^(deficit μ/8) ≤ 2^b := Nat.pow_le_pow_right (by omega) hkb
      _ ≤ (2*b).choose b := two_pow_le_centralBinom b
      _ ≤ (μ.rowLen 0).choose b := Nat.choose_le_choose b (by omega)
      _ ≤ standardCount μ := binomial_lower_bound μ b hba

lemma tail_power_lower_bound (μ : YoungDiagram) : 2^(deficit μ/8) ≤ standardCount μ := by
  by_cases h : μ.colLen 0 ≤ μ.rowLen 0
  · exact tail_power_lower_bound_oriented μ h
  · have hh := tail_power_lower_bound_oriented μ.transpose (by
      simpa only [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose] using le_of_not_ge h)
    simpa only [deficit_transpose, standardCount_transpose] using hh

lemma longest_binomial_lower_bound (μ : YoungDiagram) (b : ℕ)
    (hb : b ≤ min (maxLine μ) (deficit μ)) :
    (maxLine μ).choose b ≤ standardCount μ := by
  by_cases h : μ.colLen 0 ≤ μ.rowLen 0
  · have he : maxLine μ=μ.rowLen 0 := max_eq_left h
    rw [he]
    exact binomial_lower_bound μ b (by simpa only [deficit,he] using hb)
  · have hb' : b ≤ min (μ.transpose.rowLen 0)
        (μ.transpose.cells.card - μ.transpose.rowLen 0) := by
      simpa only [deficit,maxLine,max_eq_right (le_of_not_ge h),
        card_transpose,YoungDiagram.rowLen_transpose] using hb
    simpa only [YoungDiagram.rowLen_transpose,standardCount_transpose,
      maxLine,max_eq_right (le_of_not_ge h)] using binomial_lower_bound μ.transpose b hb'

lemma linear_le_choose (a k : ℕ) (hk : 0 < k) (hka : k ≤ a) : a-k+1 ≤ a.choose k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hka
  simp only [Nat.add_sub_cancel_left]
  induction r with
  | zero => simp
  | succ r ih =>
    have hk' : k-1 ≤ k+r := by omega
    have hpos := Nat.choose_pos hk'
    have he : (k+(r+1)).choose k = (k+r).choose (k-1)+(k+r).choose k := by
      have h := Nat.choose_succ_succ (k+r) (k-1)
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1≤k by omega), Nat.add_assoc] using h
    rw [he]
    omega

lemma fixed_deficit_growth (μ : YoungDiagram) (hk : 0 < deficit μ)
    (hlarge : 2*deficit μ ≤ μ.cells.card) :
    μ.cells.card-2*deficit μ+1 ≤ standardCount μ := by
  have hLle : maxLine μ ≤ μ.cells.card := by
    apply max_le
    · exact topRow_le_card μ
    · have h:=topRow_le_card μ.transpose
      simpa only [YoungDiagram.rowLen_transpose,card_transpose] using h
  have hkL : deficit μ ≤ maxLine μ := by unfold deficit at *; omega
  have he : μ.cells.card-2*deficit μ=maxLine μ-deficit μ := by
    unfold deficit at *; omega
  rw [he]
  exact (linear_le_choose _ _ hk hkL).trans
    (longest_binomial_lower_bound μ (deficit μ) (le_min hkL le_rfl))

end
end Tableau
end PartialPermutation

end

end OAI
end

-- DiagramCounts.lean:3-116
section
namespace OAI

section
namespace PartialPermutation
namespace DiagramCounting
noncomputable section
open Finset

lemma rectangle_card_le (μ : YoungDiagram) (i j : ℕ) (h : (i,j) ∈ μ) :
    (i+1)*(j+1) ≤ μ.cells.card := by
  have hs : (Finset.range (i+1)) ×ˢ (Finset.range (j+1)) ⊆ μ.cells := by
    intro x hx
    rcases Finset.mem_product.mp hx with ⟨hx,hy⟩
    exact μ.isLowerSet ⟨by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hx,
      by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hy⟩ h
  simpa only [Finset.card_product, Finset.card_range] using Finset.card_le_card hs

lemma cell_bounded (μ : YoungDiagram) (x : μ.cells) :
    x.1.1 < μ.cells.card ∧ x.1.2 < μ.cells.card := by
  have h := rectangle_card_le μ x.1.1 x.1.2 x.2
  constructor <;> nlinarith

lemma rowLen_le_card (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.cells.card := by
  by_contra h
  have hx := (μ.mem_iff_lt_rowLen.mpr (show μ.cells.card < μ.rowLen i by omega))
  have hh := cell_bounded μ ⟨(i,μ.cells.card),hx⟩
  exact (lt_irrefl _) hh.2

lemma colLen_le_card (μ : YoungDiagram) (j : ℕ) : μ.colLen j ≤ μ.cells.card := by
  by_contra h
  have hx := (μ.mem_iff_lt_colLen.mpr (show μ.cells.card < μ.colLen j by omega))
  have hh := cell_bounded μ ⟨(μ.cells.card,j),hx⟩
  exact (lt_irrefl _) hh.1

def Shape (n : ℕ) := {μ : YoungDiagram // μ.cells.card=n}

def boxCode (n : ℕ) (μ : Shape n) :
    ((Finset.range n) ×ˢ (Finset.range n)).powerset := by
  refine ⟨μ.1.cells,Finset.mem_powerset.mpr ?_⟩
  intro x hx
  have hh := cell_bounded μ.1 ⟨x,hx⟩
  rw [μ.2] at hh
  simpa only [Finset.mem_product, Finset.mem_range] using hh

lemma boxCode_injective (n : ℕ) : Function.Injective (boxCode n) := by
  intro μ ν h
  apply Subtype.ext
  apply YoungDiagram.ext
  exact congrArg Subtype.val h

instance (n : ℕ) : Fintype (Shape n) := Fintype.ofInjective (boxCode n) (boxCode_injective n)

def partitionCount (n : ℕ) := Fintype.card (Shape n)

def shortCode (n m : ℕ) (μ : Shape n) :
    (Fin m → Fin (n+1)) × (Fin m → Fin (n+1)) :=
  (fun i => ⟨μ.1.rowLen i, by have h:=rowLen_le_card μ.1 i; rw [μ.2] at h; omega⟩,
   fun j => ⟨μ.1.colLen j, by have h:=colLen_le_card μ.1 j; rw [μ.2] at h; omega⟩)

lemma no_large_corner (n m : ℕ) (hn : n < (m+1)*(m+1)) (μ : Shape n)
    {i j : ℕ} (h : (i,j) ∈ μ.1) : i < m ∨ j < m := by
  by_contra hh
  push Not at hh
  have hcorner : (m,m) ∈ μ.1 := μ.1.isLowerSet hh h
  have hc := rectangle_card_le μ.1 m m hcorner
  rw [μ.2] at hc
  omega

lemma shortCode_injective (n m : ℕ) (hn : n < (m+1)*(m+1)) :
    Function.Injective (shortCode n m) := by
  intro μ ν he
  have hr : ∀ i : Fin m, μ.1.rowLen i = ν.1.rowLen i := by
    intro i
    exact congrArg (fun z : (Fin m → Fin (n+1)) × (Fin m → Fin (n+1)) => (z.1 i).val) he
  have hc : ∀ j : Fin m, μ.1.colLen j = ν.1.colLen j := by
    intro j
    exact congrArg (fun z : (Fin m → Fin (n+1)) × (Fin m → Fin (n+1)) => (z.2 j).val) he
  apply Subtype.ext
  apply YoungDiagram.ext
  apply Finset.ext
  rintro ⟨i,j⟩
  constructor
  · intro h
    rcases no_large_corner n m hn μ h with hi | hj
    · apply ν.1.mem_iff_lt_rowLen.mpr
      rw [← hr ⟨i,hi⟩]
      exact μ.1.mem_iff_lt_rowLen.mp h
    · apply ν.1.mem_iff_lt_colLen.mpr
      rw [← hc ⟨j,hj⟩]
      exact μ.1.mem_iff_lt_colLen.mp h
  · intro h
    rcases no_large_corner n m hn ν h with hi | hj
    · apply μ.1.mem_iff_lt_rowLen.mpr
      rw [hr ⟨i,hi⟩]
      exact ν.1.mem_iff_lt_rowLen.mp h
    · apply μ.1.mem_iff_lt_colLen.mpr
      rw [hc ⟨j,hj⟩]
      exact ν.1.mem_iff_lt_colLen.mp h

lemma partitionCount_le_shortCode (n m : ℕ) (hn : n < (m+1)*(m+1)) :
    partitionCount n ≤ (n+1)^(2*m) := by
  have h := Fintype.card_le_of_injective (shortCode n m) (shortCode_injective n m hn)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add,
    ← two_mul, partitionCount] using h

lemma partitionCount_le_sqrt (n : ℕ) : partitionCount n ≤ (n+1)^(2*n.sqrt) :=
  partitionCount_le_shortCode n n.sqrt (Nat.lt_succ_sqrt n)

end
end DiagramCounting
end PartialPermutation
end

end OAI
end

-- DeficitCounts.lean:4-133
section
namespace OAI

section
namespace PartialPermutation
namespace DiagramCounting
noncomputable section
open Finset

lemma shift_injective : Function.Injective (fun x : ℕ × ℕ => (x.1+1,x.2)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Nat.add_right_cancel h.1) h.2

def dropTop (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.preimage (fun x : ℕ × ℕ => (x.1+1,x.2)) shift_injective.injOn
  isLowerSet := by
    intro y x hxy hy
    simp only [Finset.mem_coe,Finset.mem_preimage] at hy ⊢
    have hh : (x.1+1,x.2) ≤ (y.1+1,y.2) := ⟨Nat.add_le_add_right hxy.1 1,hxy.2⟩
    exact μ.isLowerSet hh hy

lemma mem_dropTop (μ : YoungDiagram) (i j : ℕ) :
    (i,j) ∈ dropTop μ ↔ (i+1,j) ∈ μ := by
  change (i,j) ∈ μ.cells.preimage (fun x : ℕ × ℕ => (x.1+1,x.2)) shift_injective.injOn ↔ _
  exact Finset.mem_preimage

def lowerEquiv (μ : YoungDiagram) : (dropTop μ).cells ≃ {x : μ.cells // x.1.1≠0} where
  toFun x := ⟨⟨(x.1.1+1,x.1.2), (mem_dropTop μ _ _).mp x.2⟩,Nat.succ_ne_zero _⟩
  invFun x := ⟨(x.1.1.1-1,x.1.1.2), by
    apply (mem_dropTop μ _ _).mpr
    have he : x.1.1.1-1+1=x.1.1.1 := by have h:=x.2; omega
    rw [he]; exact x.1.2⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · have h:=x.2; dsimp; omega
    · rfl

def rowEquiv (μ : YoungDiagram) : {x : μ.cells // x.1.1=0} ≃ Fin (μ.rowLen 0) where
  toFun x := ⟨x.1.1.2, by have h:=μ.mem_iff_lt_rowLen.mp x.1.2; simpa [x.2] using h⟩
  invFun i := ⟨⟨(0,i), μ.mem_iff_lt_rowLen.mpr i.2⟩,rfl⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext x.2.symm rfl
  right_inv _ := rfl

lemma dropTop_card (μ : YoungDiagram) :
    (dropTop μ).cells.card = μ.cells.card-μ.rowLen 0 := by
  have h := Fintype.card_congr (lowerEquiv μ)
  rw [Fintype.card_subtype_compl] at h
  have he := Fintype.card_congr (rowEquiv μ)
  simpa only [Fintype.card_coe,Fintype.card_fin,he] using h

lemma eq_of_dropTop_row (μ ν : YoungDiagram) (hd : dropTop μ=dropTop ν)
    (hr : μ.rowLen 0=ν.rowLen 0) : μ=ν := by
  apply YoungDiagram.ext
  apply Finset.ext
  rintro ⟨i,j⟩
  cases i with
  | zero => exact μ.mem_iff_lt_rowLen.trans (hr ▸ ν.mem_iff_lt_rowLen.symm)
  | succ i =>
    change (i+1,j) ∈ μ ↔ (i+1,j) ∈ ν
    rw [← mem_dropTop μ, ← mem_dropTop ν,hd]

lemma transpose_card (μ : YoungDiagram) : μ.transpose.cells.card=μ.cells.card := by
  have e : μ.cells ≃ μ.transpose.cells := {
    toFun := fun x => ⟨x.1.swap, by simpa only [YoungDiagram.mem_cells,
      YoungDiagram.mem_transpose,Prod.swap_swap] using x.2⟩
    invFun := fun x => ⟨x.1.swap,YoungDiagram.mem_transpose.mp x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using (Fintype.card_congr e).symm

def ShapeDeficit (n k : ℕ) :=
  {μ : Shape n // μ.1.cells.card-max (μ.1.rowLen 0) (μ.1.colLen 0)=k}

instance (n k : ℕ) : Fintype (ShapeDeficit n k) := by
  classical
  unfold ShapeDeficit
  infer_instance

def deficitCode (n k : ℕ) (μ : ShapeDeficit n k) : Bool × Shape k :=
  if h : μ.1.1.colLen 0 ≤ μ.1.1.rowLen 0 then
    (true,⟨dropTop μ.1.1, by rw [dropTop_card]; simpa only [max_eq_left h] using μ.2⟩)
  else
    (false,⟨dropTop μ.1.1.transpose, by
      rw [dropTop_card,transpose_card,YoungDiagram.rowLen_transpose]
      simpa only [max_eq_right (le_of_not_ge h)] using μ.2⟩)

lemma deficitCode_injective (n k : ℕ) : Function.Injective (deficitCode n k) := by
  intro μ ν he
  unfold deficitCode at he
  split_ifs at he with hμ hν hν
  · have hd : dropTop μ.1.1=dropTop ν.1.1 := congrArg (fun t : Bool × Shape k => t.2.1) he
    have hcμ := μ.2
    have hcν := ν.2
    rw [μ.1.2,max_eq_left hμ] at hcμ
    rw [ν.1.2,max_eq_left hν] at hcν
    have hleμ := rowLen_le_card μ.1.1 0
    have hleν := rowLen_le_card ν.1.1 0
    rw [μ.1.2] at hleμ
    rw [ν.1.2] at hleν
    apply Subtype.ext; apply Subtype.ext
    exact eq_of_dropTop_row _ _ hd (by omega)
  · have hh := congrArg Prod.fst he; cases hh
  · have hh := congrArg Prod.fst he; cases hh
  · have hd : dropTop μ.1.1.transpose=dropTop ν.1.1.transpose :=
      congrArg (fun t : Bool × Shape k => t.2.1) he
    have hcμ := μ.2
    have hcν := ν.2
    rw [μ.1.2,max_eq_right (le_of_not_ge hμ)] at hcμ
    rw [ν.1.2,max_eq_right (le_of_not_ge hν)] at hcν
    have hleμ := colLen_le_card μ.1.1 0
    have hleν := colLen_le_card ν.1.1 0
    rw [μ.1.2] at hleμ
    rw [ν.1.2] at hleν
    have htr := eq_of_dropTop_row _ _ hd (by
      simp only [YoungDiagram.rowLen_transpose]; omega)
    apply Subtype.ext; apply Subtype.ext
    have hh := congrArg YoungDiagram.transpose htr
    simpa only [YoungDiagram.transpose_transpose] using hh

lemma deficit_count_le (n k : ℕ) : Fintype.card (ShapeDeficit n k) ≤ 2*partitionCount k := by
  simpa only [Fintype.card_prod,Fintype.card_bool,partitionCount] using
    Fintype.card_le_of_injective (deficitCode n k) (deficitCode_injective n k)

end
end DiagramCounting
end PartialPermutation
end

end OAI
end

-- PartitionAsymptotics.lean:4-53
section
namespace OAI

section
namespace PartialPermutation
namespace DiagramCounting
noncomputable section
open Finset
open Filter in

lemma partitionCount_subexponential (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (partitionCount n : ℝ) ≤ Real.exp (δ*n) := by
  have hl := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
    (show 0 < δ/4 by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
      tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hl, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hs : 0 ≤ Real.sqrt (n+1) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (show (0:ℝ)≤n+1 by positivity)
  have hl0 : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hl0,
    ← Real.sqrt_eq_rpow,abs_of_nonneg hs] at hn
  have hnrt : (n.sqrt:ℝ) ≤ Real.sqrt (n+1) := by
    have h := Nat.sqrt_le n
    have hr : (n.sqrt:ℝ)^2 ≤ n := by simpa only [pow_two] using (show (n.sqrt:ℝ)*(n.sqrt:ℝ)≤n by exact_mod_cast h)
    nlinarith [show (0:ℝ)≤n.sqrt by positivity]
  have hexp : (2*(n.sqrt:ℝ))*Real.log ((n:ℝ)+1) ≤ δ*n := by
    calc
      _ ≤ (2*Real.sqrt (n+1))*((δ/4)*Real.sqrt (n+1)) :=
        mul_le_mul (by linarith) hn hl0 (by positivity)
      _ = δ/2*((n:ℝ)+1) := by nlinarith
      _ ≤ δ*n := by nlinarith
  calc
    (partitionCount n : ℝ) ≤ ((n+1)^(2*n.sqrt):ℕ) := by
      exact_mod_cast partitionCount_le_sqrt n
    _ = Real.exp ((2*(n.sqrt:ℝ))*Real.log ((n:ℝ)+1)) := by
      push_cast
      rw [show (2:ℝ)*(n.sqrt:ℝ)=((2*n.sqrt:ℕ):ℝ) by push_cast; rfl,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    _ ≤ Real.exp (δ*n) := Real.exp_le_exp.mpr hexp

end
end DiagramCounting
end PartialPermutation

end

end OAI
end

-- TableauWeights.lean:6-96
section
namespace OAI

section
namespace PartialPermutation
namespace TableauZeta
noncomputable section
open Finset Filter
open Tableau DiagramCounting

lemma inverse_tableau_bound (μ : YoungDiagram) (u : ℝ) (hu : 0 < u) :
    (standardCount μ : ℝ)^(-u) ≤
      Real.exp (u*Real.log 2 - (u*Real.log 2/8)*(deficit μ : ℝ)) := by
  have hc : (0:ℝ)<standardCount μ := by exact_mod_cast standardCount_pos μ
  have hb : (2:ℝ)^(deficit μ/8) ≤ standardCount μ := by
    exact_mod_cast tail_power_lower_bound μ
  have hh := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<2^(deficit μ/8) by positivity)
    hb (neg_nonpos.mpr hu.le)
  apply hh.trans
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow]
  apply Real.exp_le_exp.mpr
  have hk : (deficit μ : ℝ) < 8*(deficit μ/8 : ℕ)+8 := by
    exact_mod_cast (show deficit μ < 8*(deficit μ/8)+8 by omega)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hk.le (show 0 ≤ u*Real.log 2/8 by positivity)
  nlinarith

def majorant (u : ℝ) (k : ℕ) : ℝ :=
  2*(partitionCount k : ℝ)*Real.exp (u*Real.log 2 - (u*Real.log 2/8)*k)

lemma summable_majorant (u : ℝ) (hu : 0 < u) : Summable (majorant u) := by
  let a := u*Real.log 2/8
  have ha : 0 < a := by dsimp [a]; exact div_pos (mul_pos hu (Real.log_pos (by norm_num))) (by norm_num)
  have hs : Summable (fun k : ℕ => (2*Real.exp (u*Real.log 2))*Real.exp ((k:ℝ)*(-a/2))) :=
    (Real.summable_exp_nat_mul_iff.mpr (by linarith)).mul_left _
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [partitionCount_subexponential (a/2) (by positivity)] with k hk
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ majorant u k by unfold majorant; positivity)]
  calc
    majorant u k ≤ 2*Real.exp ((a/2)*k)*Real.exp (u*Real.log 2-a*k) := by
      unfold majorant
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (Real.exp_nonneg _)
    _ = (2*Real.exp (u*Real.log 2))*Real.exp ((k:ℝ)*(-a/2)) := by
      rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
      congr 2
      ring

def inverseWeight (u : ℝ) (μ : YoungDiagram) : ℝ :=
  if deficit μ=0 then 0 else (standardCount μ:ℝ)^(-u)

def deficitTerm (n : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  ∑ μ : ShapeDeficit n k, inverseWeight u μ.1.1

def nontrivialSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ μ : Shape n, inverseWeight u μ.1

def fullSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ μ : Shape n, (standardCount μ.1:ℝ)^(-u)

lemma inverseWeight_nonneg (u : ℝ) (μ : YoungDiagram) : 0 ≤ inverseWeight u μ := by
  unfold inverseWeight
  split_ifs <;> positivity

lemma deficitTerm_nonneg (n : ℕ) (u : ℝ) (k : ℕ) : 0 ≤ deficitTerm n u k :=
  Finset.sum_nonneg (fun μ _ => inverseWeight_nonneg u μ.1.1)

lemma deficitTerm_bound (n : ℕ) (u : ℝ) (hu : 0 < u) (k : ℕ) :
    ‖deficitTerm n u k‖ ≤ majorant u k := by
  rw [Real.norm_eq_abs,abs_of_nonneg (deficitTerm_nonneg n u k)]
  have hcard : (Fintype.card (ShapeDeficit n k):ℝ) ≤ 2*partitionCount k := by
    exact_mod_cast deficit_count_le n k
  calc
    deficitTerm n u k ≤ ∑ μ : ShapeDeficit n k,
        Real.exp (u*Real.log 2 - (u*Real.log 2/8)*k) := by
      apply Finset.sum_le_sum
      intro μ _
      unfold inverseWeight
      split_ifs
      · exact Real.exp_nonneg _
      · have hh := inverse_tableau_bound μ.1.1 u hu
        have he : deficit μ.1.1=k := μ.2
        simpa only [he] using hh
    _ = (Fintype.card (ShapeDeficit n k):ℝ)*
        Real.exp (u*Real.log 2 - (u*Real.log 2/8)*k) := by simp
    _ ≤ majorant u k := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)

end
end TableauZeta
end PartialPermutation
end

end OAI
end

-- TableauLimits.lean:4-110
section
namespace OAI

section
namespace PartialPermutation
namespace TableauZeta
noncomputable section
open Finset Filter
open Tableau DiagramCounting

lemma deficitTerm_zero (n : ℕ) (u : ℝ) : deficitTerm n u 0=0 := by
  apply Finset.sum_eq_zero
  intro μ _
  unfold inverseWeight
  have he : deficit μ.1.1=0 := μ.2
  simp only [he,ite_true]

lemma deficitTerm_fixed_bound (n : ℕ) (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : 0 < k)
    (hkn : 2*k≤n) :
    deficitTerm n u k ≤ 2*(partitionCount k:ℝ)*((n-2*k+1:ℕ):ℝ)^(-u) := by
  have hcard : (Fintype.card (ShapeDeficit n k):ℝ) ≤ 2*partitionCount k := by
    exact_mod_cast deficit_count_le n k
  calc
    deficitTerm n u k ≤ ∑ μ : ShapeDeficit n k, ((n-2*k+1:ℕ):ℝ)^(-u) := by
      apply Finset.sum_le_sum
      intro μ _
      have hdef : deficit μ.1.1=k := μ.2
      have hsize : μ.1.1.cells.card=n := μ.1.2
      have hcount := fixed_deficit_growth μ.1.1 (by simpa only [hdef] using hk) (by simpa only [hdef,hsize] using hkn)
      rw [hdef,hsize] at hcount
      unfold inverseWeight
      rw [ite_eq_right (by omega)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast hcount) (neg_nonpos.mpr hu.le)
    _ = (Fintype.card (ShapeDeficit n k):ℝ)*((n-2*k+1:ℕ):ℝ)^(-u) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)

lemma deficitTerm_tendsto_zero (u : ℝ) (hu : 0 < u) (k : ℕ) :
    Tendsto (fun n => deficitTerm n u k) atTop (nhds 0) := by
  by_cases hk : k=0
  · subst k
    simpa only [deficitTerm_zero] using tendsto_const_nhds (x := (0:ℝ))
  · have ht : Tendsto (fun n : ℕ => n-2*k+1) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b+2*k)] with n hn
      omega
    have hr := (tendsto_rpow_neg_atTop hu).comp (tendsto_natCast_atTop_atTop.comp ht)
    have hr' := hr.const_mul (2*(partitionCount k:ℝ))
    simp only [mul_zero] at hr'
    apply squeeze_zero' (Eventually.of_forall (fun n => deficitTerm_nonneg n u k)) _ hr'
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    exact deficitTerm_fixed_bound n u hu k (by omega) hn

lemma tsum_deficitTerm (n : ℕ) (u : ℝ) :
    (∑' k, deficitTerm n u k) = nontrivialSum n u := by
  have hh := (hasSum_fintype (fun μ : Shape n => inverseWeight u μ.1)).tsum_fiberwise
    (fun μ : Shape n => deficit μ.1)
  change HasSum (fun k => ∑' μ : ShapeDeficit n k, inverseWeight u μ.1.1)
    (nontrivialSum n u) at hh
  simpa only [tsum_fintype,deficitTerm] using hh.tsum_eq

theorem nontrivialSum_tendsto_zero (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n => nontrivialSum n u) atTop (nhds 0) := by
  have hh := tendsto_tsum_of_dominated_convergence (summable_majorant u hu)
    (deficitTerm_tendsto_zero u hu)
    (Eventually.of_forall (fun n k => deficitTerm_bound n u hu k))
  simpa only [tsum_deficitTerm,tsum_zero] using hh

lemma fullSum_bound (n : ℕ) (u : ℝ) (hu : 0 < u) :
    fullSum n u ≤ 2*partitionCount 0 + nontrivialSum n u := by
  have hi (μ : YoungDiagram) : (standardCount μ:ℝ)^(-u) ≤ 1 := by
    have hc : (1:ℝ) ≤ standardCount μ := by exact_mod_cast standardCount_pos μ
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos (by norm_num) hc (neg_nonpos.mpr hu.le)
  have hc : (Fintype.card (ShapeDeficit n 0):ℝ) ≤ 2*partitionCount 0 := by
    exact_mod_cast deficit_count_le n 0
  calc
    fullSum n u ≤ ∑ μ : Shape n,
        ((if deficit μ.1=0 then (1:ℝ) else 0) + inverseWeight u μ.1) := by
      apply Finset.sum_le_sum
      intro μ _
      unfold inverseWeight
      split_ifs
      · simpa only [add_zero] using hi μ.1
      · simp only [zero_add,le_refl]
    _ = (Fintype.card (ShapeDeficit n 0):ℝ) + nontrivialSum n u := by
      rw [Finset.sum_add_distrib]
      congr 1
      change (∑ μ : Shape n, if deficit μ.1=0 then (1:ℝ) else 0) =
        (Fintype.card {μ : Shape n // deficit μ.1=0}:ℝ)
      rw [Fintype.card_subtype,Finset.sum_boole]
    _ ≤ _ := add_le_add_left hc _

theorem fullSum_bddAbove (u : ℝ) (hu : 0 < u) :
    BddAbove (Set.range (fun n => fullSum n u)) := by
  obtain ⟨a,ha⟩ := (nontrivialSum_tendsto_zero u hu).bddAbove_range
  refine ⟨2*partitionCount 0+a,?_⟩
  rintro x ⟨n,rfl⟩
  exact (fullSum_bound n u hu).trans (add_le_add_right (ha (Set.mem_range_self n)) _)

end
end TableauZeta
end PartialPermutation

end

end OAI
end

-- Tabloids.lean:3-87
section
namespace OAI

section
namespace PartialPermutation
namespace YoungTabloid
noncomputable section
open Finset
open scoped Classical

def row (μ : YoungDiagram) (x : μ.cells) : ℕ := x.1.1
def col (μ : YoungDiagram) (x : μ.cells) : ℕ := x.1.2

def Tabloid (μ : YoungDiagram) :=
  {r : μ.cells → ℕ // ∃ p : Equiv.Perm μ.cells, r = fun x => row μ (p x)}

def ofPerm (μ : YoungDiagram) (p : Equiv.Perm μ.cells) : Tabloid μ :=
  ⟨fun x => row μ (p x),p,rfl⟩

lemma ofPerm_surjective (μ : YoungDiagram) : Function.Surjective (ofPerm μ) := by
  rintro ⟨r,p,rfl⟩
  exact ⟨p,rfl⟩

instance (μ : YoungDiagram) : Finite (Tabloid μ) :=
  Finite.of_surjective (ofPerm μ) (ofPerm_surjective μ)
instance (μ : YoungDiagram) : Fintype (Tabloid μ) := Fintype.ofFinite _

def canonical (μ : YoungDiagram) : Tabloid μ := ofPerm μ 1

def relabel (μ : YoungDiagram) (g : Equiv.Perm μ.cells) (r : Tabloid μ) : Tabloid μ := by
  refine ⟨fun x => r.1 (g⁻¹ x),?_⟩
  obtain ⟨p,hp⟩ := r.2
  exact ⟨g⁻¹.trans p,by rw [hp]; rfl⟩

@[simp] lemma relabel_apply (μ : YoungDiagram) (g : Equiv.Perm μ.cells) (r : Tabloid μ)
    (x : μ.cells) : (relabel μ g r).1 x=r.1 (g⁻¹ x) := rfl

lemma relabel_one (μ : YoungDiagram) (r : Tabloid μ) : relabel μ 1 r=r := by rfl
lemma relabel_mul (μ : YoungDiagram) (g h : Equiv.Perm μ.cells) (r : Tabloid μ) :
    relabel μ (g*h) r=relabel μ g (relabel μ h r) := by
  apply Subtype.ext
  funext x
  simp only [relabel_apply,mul_inv_rev,Equiv.Perm.mul_apply]

def relabelEquiv (μ : YoungDiagram) (g : Equiv.Perm μ.cells) : Equiv.Perm (Tabloid μ) where
  toFun := relabel μ g
  invFun := relabel μ g⁻¹
  left_inv r := by rw [← relabel_mul,inv_mul_cancel,relabel_one]
  right_inv r := by rw [← relabel_mul,mul_inv_cancel,relabel_one]

lemma rowSum (μ : YoungDiagram) (r : Tabloid μ) :
    (∑ x, r.1 x) = ∑ x, row μ x := by
  obtain ⟨p,hp⟩ := r.2
  rw [hp]
  exact Fintype.sum_equiv p _ _ (fun _ => rfl)

def columnGroup (μ : YoungDiagram) : Subgroup (Equiv.Perm μ.cells) where
  carrier := {g | ∀ x, col μ (g x)=col μ x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' := by
    intro g hg x
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hg (g⁻¹ x)).symm

def Col (μ : YoungDiagram) (j : ℕ) := {x : μ.cells // col μ x=j}

instance (μ : YoungDiagram) (j : ℕ) : Fintype (Col μ j) := by dsimp [Col]; infer_instance

def columnEquiv (μ : YoungDiagram) (j : ℕ) : Col μ j ≃ Fin (μ.colLen j) where
  toFun x := ⟨row μ x.1, by
    have h := μ.mem_iff_lt_colLen.mp x.1.2
    have hj : x.1.1.2=j := x.2
    simpa only [row, hj] using h⟩
  invFun i := ⟨⟨(i,j),μ.mem_iff_lt_colLen.mpr i.2⟩,rfl⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext rfl x.2.symm
  right_inv _ := rfl

lemma col_card (μ : YoungDiagram) (j : ℕ) : Fintype.card (Col μ j)=μ.colLen j := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (columnEquiv μ j)

end
end YoungTabloid
end PartialPermutation
end

end OAI
end

-- ColumnSorting.lean:4-110
section
namespace OAI

section
namespace PartialPermutation
namespace YoungTabloid
noncomputable section
open Finset
open scoped Classical

lemma exists_sortingEquiv (α : Type*) [Fintype α] (r : α → ℕ) (hr : Function.Injective r)
    (n : ℕ) (hn : Fintype.card α=n) :
    ∃ e : α ≃ Fin n, StrictMono (fun i => r (e.symm i)) := by
  let : LinearOrder α := LinearOrder.lift' r hr
  let e := Fintype.orderIsoFinOfCardEq α hn
  exact ⟨e.toEquiv.symm, e.strictMono⟩

lemma strictMono_fin_nat_le {n : ℕ} (f : Fin n → ℕ) (hf : StrictMono f) (i : Fin n) :
    i.val ≤ f i := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i<n := by omega
    have h := hf (show (⟨i,hi'⟩:Fin n)<⟨i+1,hi⟩ by simp)
    have ih' := ih hi'
    change i ≤ f ⟨i,hi'⟩ at ih'
    change i+1 ≤ f ⟨i+1,hi⟩
    omega

def Transversal (μ : YoungDiagram) (r : Tabloid μ) : Prop :=
  ∀ x y : μ.cells, col μ x=col μ y → r.1 x=r.1 y → x=y

lemma transversal_col_injective (μ : YoungDiagram) (r : Tabloid μ) (hr : Transversal μ r)
    (j : ℕ) : Function.Injective (fun x : Col μ j => r.1 x.1) := by
  intro x y h
  apply Subtype.ext
  exact hr x.1 y.1 (x.2.trans y.2.symm) h

def sortedColumn (μ : YoungDiagram) (r : Tabloid μ) (hr : Transversal μ r) (j : ℕ) :
    Col μ j ≃ Fin (μ.colLen j) :=
  (exists_sortingEquiv (Col μ j) (fun x => r.1 x.1)
    (transversal_col_injective μ r hr j) _ (col_card μ j)).choose

lemma sortedColumn_mono (μ : YoungDiagram) (r : Tabloid μ) (hr : Transversal μ r) (j : ℕ) :
    StrictMono (fun i => r.1 ((sortedColumn μ r hr j).symm i).1) :=
  (exists_sortingEquiv (Col μ j) (fun x => r.1 x.1)
    (transversal_col_injective μ r hr j) _ (col_card μ j)).choose_spec

def fiberPermutation {α ι : Type*} (r : α → ι)
    (p : ∀ i, Equiv.Perm {a // r a=i}) : Equiv.Perm α :=
  (Equiv.sigmaFiberEquiv r).symm.trans
    ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv r))

lemma fiberPermutation_apply {α ι : Type*} (r : α → ι)
    (p : ∀ i, Equiv.Perm {a // r a=i}) (a : α) :
    fiberPermutation r p a = (p (r a) ⟨a,rfl⟩).1 := rfl

lemma fiberPermutation_rank {α ι : Type*} (r : α → ι)
    (p : ∀ i, Equiv.Perm {a // r a=i}) (a : α) :
    r (fiberPermutation r p a)=r a := (p (r a) ⟨a,rfl⟩).2

def columnSorting (μ : YoungDiagram) (r : Tabloid μ) (hr : Transversal μ r) :
    Equiv.Perm μ.cells :=
  fiberPermutation (col μ) (fun j => (sortedColumn μ r hr j).trans (columnEquiv μ j).symm)

lemma columnSorting_mem (μ : YoungDiagram) (r : Tabloid μ) (hr : Transversal μ r) :
    columnSorting μ r hr ∈ columnGroup μ :=
  fiberPermutation_rank (col μ) _

lemma columnSorting_row (μ : YoungDiagram) (r : Tabloid μ) (hr : Transversal μ r)
    (x : μ.cells) : row μ (columnSorting μ r hr x) ≤ r.1 x := by
  let e := sortedColumn μ r hr (col μ x)
  have h := strictMono_fin_nat_le _ (sortedColumn_mono μ r hr (col μ x)) (e ⟨x,rfl⟩)
  change (e ⟨x,rfl⟩).val ≤ r.1 (e.symm (e ⟨x,rfl⟩)).val at h
  erw [Equiv.symm_apply_apply] at h
  exact h

lemma transversal_eq_column (μ : YoungDiagram) (r : Tabloid μ) (hr : Transversal μ r) :
    ∃ c : columnGroup μ, r.1=fun x => row μ (c.1 x) := by
  let c := columnSorting μ r hr
  have hle := columnSorting_row μ r hr
  have heq : (∑ x, row μ (c x))=∑ x, r.1 x := by
    rw [rowSum]
    exact Fintype.sum_equiv c _ _ (fun _ => rfl)
  refine ⟨⟨c,columnSorting_mem μ r hr⟩,funext (fun x => ?_)⟩
  exact (Finset.sum_eq_sum_iff_of_le (fun x _ => hle x)).mp heq x (Finset.mem_univ x) |>.symm

lemma column_row_injective (μ : YoungDiagram) :
    Function.Injective (fun c : columnGroup μ => fun x => row μ (c.1 x)) := by
  intro c d h
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact Prod.ext (congrFun h x) ((c.2 x).trans (d.2 x).symm)

lemma unique_column_of_transversal (μ : YoungDiagram) (r : Tabloid μ) (hr : Transversal μ r) :
    ∃! c : columnGroup μ, r.1=fun x => row μ (c.1 x) := by
  obtain ⟨c,hc⟩ := transversal_eq_column μ r hr
  exact ⟨c,hc,fun d hd => column_row_injective μ (hd.symm.trans hc)⟩

end
end YoungTabloid
end PartialPermutation
end

end OAI
end

-- AlternatingTabloids.lean:4-94
section
namespace OAI

section
namespace PartialPermutation
namespace YoungTabloid
noncomputable section
open Finset
open scoped Classical

def signC {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α) : ℂ :=
  (Equiv.Perm.sign g : ℤ)

@[simp] lemma signC_one {α : Type*} [Fintype α] [DecidableEq α] : signC (1 : Equiv.Perm α)=1 := by
  simp [signC]
@[simp] lemma signC_mul {α : Type*} [Fintype α] [DecidableEq α] (g h : Equiv.Perm α) :
    signC (g*h)=signC g*signC h := by simp [signC]
@[simp] lemma signC_inv {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α) :
    signC g⁻¹=signC g := by simp [signC]
@[simp] lemma signC_sq {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α) :
    signC g*signC g=1 := by
  simpa using (signC_mul g g⁻¹).symm
@[simp] lemma signC_swap {α : Type*} [Fintype α] [DecidableEq α] (x y : α) (h : x≠y) :
    signC (Equiv.swap x y) = -1 := by simp [signC,Equiv.Perm.sign_swap h]

lemma swap_mem_column (μ : YoungDiagram) (x y : μ.cells) (h : col μ x=col μ y) :
    Equiv.swap x y ∈ columnGroup μ := by
  intro z
  by_cases hx : z=x
  · subst z; simpa using h.symm
  by_cases hy : z=y
  · subst z; simpa using h
  simp [Equiv.swap_apply_of_ne_of_ne hx hy]

lemma relabel_swap_fix (μ : YoungDiagram) (r : Tabloid μ) (x y : μ.cells)
    (h : r.1 x=r.1 y) : relabel μ (Equiv.swap x y) r=r := by
  apply Subtype.ext
  funext z
  change r.1 ((Equiv.swap x y)⁻¹ z)=r.1 z
  rw [Equiv.swap_inv]
  by_cases hx : z=x
  · subst z; simpa using h.symm
  by_cases hy : z=y
  · subst z; simpa using h
  simp [Equiv.swap_apply_of_ne_of_ne hx hy]

def Alternating (μ : YoungDiagram) (f : Tabloid μ → ℂ) : Prop :=
  ∀ (c : columnGroup μ) r, f (relabel μ c r)=signC c.1*f r

lemma alternating_zero_nontransversal (μ : YoungDiagram) (f : Tabloid μ → ℂ)
    (hf : Alternating μ f) (r : Tabloid μ) (hr : ¬Transversal μ r) : f r=0 := by
  simp only [Transversal,not_forall] at hr
  obtain ⟨x,y,h⟩ := hr
  obtain ⟨hc,he,hne⟩ := h
  have hz := hf ⟨Equiv.swap x y,swap_mem_column μ x y hc⟩ r
  change f (relabel μ (Equiv.swap x y) r)=signC (Equiv.swap x y)*f r at hz
  rw [relabel_swap_fix μ r x y he] at hz
  erw [signC_swap x y hne] at hz
  linear_combination hz / 2

lemma relabel_canonical (μ : YoungDiagram) (c : columnGroup μ) :
    (relabel μ c (canonical μ)).1 = fun x => row μ (c.1⁻¹ x) := rfl

lemma column_canonical_injective (μ : YoungDiagram) :
    Function.Injective (fun c : columnGroup μ => relabel μ c (canonical μ)) := by
  intro c d h
  have h' : c⁻¹=d⁻¹ := column_row_injective μ (congrArg Subtype.val h)
  exact inv_injective h'

lemma transversal_column_orbit (μ : YoungDiagram) (r : Tabloid μ) (hr : Transversal μ r) :
    ∃ c : columnGroup μ, r=relabel μ c (canonical μ) := by
  obtain ⟨c,hc⟩ := transversal_eq_column μ r hr
  refine ⟨c⁻¹,Subtype.ext ?_⟩
  change r.1 = fun x => row μ ((c.1⁻¹)⁻¹ x)
  simpa only [inv_inv] using hc

lemma alternating_eq_of_canonical_eq (μ : YoungDiagram) (f g : Tabloid μ → ℂ)
    (hf : Alternating μ f) (hg : Alternating μ g) (h : f (canonical μ)=g (canonical μ)) :
    f=g := by
  funext r
  by_cases hr : Transversal μ r
  · obtain ⟨c,rfl⟩ := transversal_column_orbit μ r hr
    rw [hf,hg,h]
  · rw [alternating_zero_nontransversal μ f hf r hr,
      alternating_zero_nontransversal μ g hg r hr]

end
end YoungTabloid
end PartialPermutation
end

end OAI
end

-- Polytabloids.lean:4-129
section
namespace OAI

section
namespace PartialPermutation
namespace YoungTabloid
noncomputable section
open Finset
open scoped Classical

def tabloidRep (μ : YoungDiagram) :
    Representation ℂ (Equiv.Perm μ.cells) (EuclideanSpace ℂ (Tabloid μ)) where
  toFun g :=
    { toFun := fun f => WithLp.toLp 2 (fun r => f (relabel μ g⁻¹ r))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f r; simp [relabel_one]
  map_mul' := by
    intro g h
    ext f r
    change f (relabel μ (g*h)⁻¹ r)=f (relabel μ h⁻¹ (relabel μ g⁻¹ r))
    rw [mul_inv_rev,relabel_mul]

@[simp] lemma tabloidRep_apply (μ : YoungDiagram) (g : Equiv.Perm μ.cells)
    (f : EuclideanSpace ℂ (Tabloid μ)) (r : Tabloid μ) :
    tabloidRep μ g f r=f (relabel μ g⁻¹ r) := rfl

lemma tabloidRep_unitary (μ : YoungDiagram) (g : Equiv.Perm μ.cells)
    (f h : EuclideanSpace ℂ (Tabloid μ)) :
    inner ℂ (tabloidRep μ g f) (tabloidRep μ g h)=inner ℂ f h := by
  simp only [PiLp.inner_apply,tabloidRep_apply]
  exact Fintype.sum_equiv (relabelEquiv μ g⁻¹) _ _ (fun _ => rfl)

def antisym (μ : YoungDiagram) : Module.End ℂ (EuclideanSpace ℂ (Tabloid μ)) :=
  ∑ c : columnGroup μ, signC c.1 • tabloidRep μ c.1

lemma antisym_apply (μ : YoungDiagram) (f : EuclideanSpace ℂ (Tabloid μ)) (r : Tabloid μ) :
    antisym μ f r = ∑ c : columnGroup μ, signC c.1 * f (relabel μ c.1⁻¹ r) := by
  simp [antisym,LinearMap.sum_apply,LinearMap.smul_apply]

lemma antisym_alternating (μ : YoungDiagram) (f : EuclideanSpace ℂ (Tabloid μ)) :
    Alternating μ (antisym μ f) := by
  intro d r
  rw [antisym_apply,antisym_apply,Finset.mul_sum]
  calc
    _ = ∑ c : columnGroup μ, signC (d*c).1 *
        f (relabel μ (d*c).1⁻¹ (relabel μ d.1 r)) :=
      (Fintype.sum_equiv (Equiv.mulLeft d) _ _ (fun _ => rfl)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [Subgroup.coe_mul,signC_mul,mul_inv_rev,← relabel_mul]
      simp only [mul_assoc,inv_mul_cancel,mul_one]

def delta (μ : YoungDiagram) (r : Tabloid μ) : EuclideanSpace ℂ (Tabloid μ) :=
  WithLp.toLp 2 (fun s => if s=r then 1 else 0)

def polytabloid (μ : YoungDiagram) : EuclideanSpace ℂ (Tabloid μ) :=
  antisym μ (delta μ (canonical μ))

lemma canonical_fix_iff (μ : YoungDiagram) (c : columnGroup μ) :
    relabel μ c (canonical μ)=canonical μ ↔ c=1 := by
  constructor
  · intro h
    exact column_canonical_injective μ (h.trans (relabel_one μ _).symm)
  · rintro rfl
    rfl

lemma polytabloid_canonical (μ : YoungDiagram) : polytabloid μ (canonical μ)=1 := by
  rw [polytabloid,antisym_apply]
  change (∑ c : columnGroup μ, signC c.1 *
    (if relabel μ c.1⁻¹ (canonical μ)=canonical μ then 1 else 0))=1
  have hh (c : columnGroup μ) : relabel μ c.1⁻¹ (canonical μ)=canonical μ ↔ c=1 := by
    change relabel μ (c⁻¹:columnGroup μ) (canonical μ)=canonical μ ↔ c=1
    rw [canonical_fix_iff,inv_eq_one]
  simp [hh]

lemma polytabloid_ne_zero (μ : YoungDiagram) : polytabloid μ≠0 := by
  intro h
  have hc := polytabloid_canonical μ
  rw [h] at hc
  exact zero_ne_one hc

lemma polytabloid_alternating (μ : YoungDiagram) : Alternating μ (polytabloid μ) :=
  antisym_alternating μ _

lemma antisym_rank_one (μ : YoungDiagram) (f : EuclideanSpace ℂ (Tabloid μ)) :
    antisym μ f = (antisym μ f (canonical μ)) • polytabloid μ := by
  apply PiLp.ext
  intro r
  have ha : Alternating μ (fun s => antisym μ f (canonical μ)*polytabloid μ s) := by
    intro c s
    dsimp only
    rw [polytabloid_alternating μ c s]
    ring
  exact congrFun (alternating_eq_of_canonical_eq μ _ _ (antisym_alternating μ f) ha
    (by rw [polytabloid_canonical,mul_one])) r

@[simp] lemma signC_conj {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α) :
    starRingEnd ℂ (signC g)=signC g := by simp [signC]

lemma antisym_selfadjoint (μ : YoungDiagram) (f h : EuclideanSpace ℂ (Tabloid μ)) :
    inner ℂ (antisym μ f) h=inner ℂ f (antisym μ h) := by
  have hu (c : columnGroup μ) :
      inner ℂ (tabloidRep μ c.1 f) h=inner ℂ f (tabloidRep μ c.1⁻¹ h) := by
    have hh := tabloidRep_unitary μ c.1 f (tabloidRep μ c.1⁻¹ h)
    simpa using hh
  simp only [antisym,LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,sum_inner,
    inner_smul_left,inner_smul_right,signC_conj,hu]
  exact Fintype.sum_equiv (Equiv.inv (columnGroup μ)) _ _ (fun c => by
    simp only [Equiv.inv_apply,Subgroup.coe_inv,signC_inv])

lemma inner_delta (μ : YoungDiagram) (r : Tabloid μ) (f : EuclideanSpace ℂ (Tabloid μ)) :
    inner ℂ (delta μ r) f=f r := by simp [PiLp.inner_apply,delta]

lemma antisym_eq_inner (μ : YoungDiagram) (f : EuclideanSpace ℂ (Tabloid μ)) :
    antisym μ f=inner ℂ (polytabloid μ) f • polytabloid μ := by
  rw [antisym_rank_one]
  congr 1
  rw [polytabloid,antisym_selfadjoint,inner_delta]

end
end YoungTabloid
end PartialPermutation
end

end OAI
end

-- SpechtModules.lean:4-119
section
namespace OAI

section
namespace PartialPermutation
namespace YoungTabloid
noncomputable section
open Finset
open scoped Classical

def spechtSub (μ : YoungDiagram) : Subrepresentation (tabloidRep μ) where
  toSubmodule := Submodule.span ℂ (Set.range (fun g => tabloidRep μ g (polytabloid μ)))
  apply_mem_toSubmodule g v hv := by
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨h,rfl⟩ := hu
      apply Submodule.subset_span
      exact ⟨g*h,by simp [Module.End.mul_apply]⟩
    | zero => simp
    | add u v hu hv ih ih' => simpa only [map_add] using Submodule.add_mem _ ih ih'
    | smul a u hu ih => simpa only [map_smul] using Submodule.smul_mem _ a ih

lemma polytabloid_mem_specht (μ : YoungDiagram) : polytabloid μ ∈ spechtSub μ := by
  apply Submodule.subset_span
  exact ⟨1,by simp⟩

lemma specht_le_of_polytabloid_mem (μ : YoungDiagram) (W : Subrepresentation (tabloidRep μ))
    (hw : polytabloid μ ∈ W) : spechtSub μ ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact W.apply_mem_toSubmodule g hw

lemma antisym_mem_invariant (μ : YoungDiagram) (W : Subrepresentation (tabloidRep μ))
    {f : EuclideanSpace ℂ (Tabloid μ)} (hf : f∈W) : antisym μ f∈W := by
  simp only [antisym,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Submodule.sum_mem
  intro c _
  exact W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule c.1 hf)

lemma specht_detect (μ : YoungDiagram) (f : EuclideanSpace ℂ (Tabloid μ))
    (hf : f∈spechtSub μ) (hne : f≠0) :
    ∃ g : Equiv.Perm μ.cells, inner ℂ (polytabloid μ) (tabloidRep μ g f)≠0 := by
  by_contra hn
  simp only [not_exists,not_not] at hn
  have hz (v) (hv : v∈(spechtSub μ).toSubmodule) : inner ℂ v f=0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g,rfl⟩ := hv
      have hh := tabloidRep_unitary μ g (polytabloid μ) (tabloidRep μ g⁻¹ f)
      simpa [hn] using hh
    | zero => simp
    | add v w hv hw ih ih' => simp [ih,ih']
    | smul a v hv ih => simp [ih]
  exact hne (inner_self_eq_zero.mp (hz f hf))

lemma specht_minimal (μ : YoungDiagram) (W : Subrepresentation (tabloidRep μ))
    (hW : W ≤ spechtSub μ) : W=⊥ ∨ W=spechtSub μ := by
  by_cases hw : W=⊥
  · exact Or.inl hw
  right
  have hne : W.toSubmodule≠⊥ := by
    intro hh
    exact hw (Subrepresentation.ext hh)
  obtain ⟨f,hf,hf0⟩ := W.toSubmodule.ne_bot_iff.mp hne
  obtain ⟨g,hg⟩ := specht_detect μ f (hW hf) hf0
  have ha := antisym_mem_invariant μ W (W.apply_mem_toSubmodule g hf)
  rw [antisym_eq_inner] at ha
  have he : polytabloid μ∈W := (W.toSubmodule.smul_mem_iff hg).mp ha
  exact le_antisymm hW (specht_le_of_polytabloid_mem μ W he)

def spechtRep (μ : YoungDiagram) := (spechtSub μ).toRepresentation

instance specht_irreducible (μ : YoungDiagram) : Representation.IsIrreducible (spechtRep μ) := by
  let S := (spechtSub μ).toSubmodule
  let e : S := ⟨polytabloid μ,polytabloid_mem_specht μ⟩
  have he : e≠0 := fun h => polytabloid_ne_zero μ (congrArg Subtype.val h)
  let : Nontrivial (Subrepresentation (spechtRep μ)) := by
    refine ⟨⟨⊥,⊤,?_⟩⟩
    intro h
    have hh : e ∈ (⊥ : Subrepresentation (spechtRep μ)) := by rw [h]; trivial
    exact he hh
  constructor
  intro σ
  let W : Subrepresentation (tabloidRep μ) :=
    { toSubmodule := σ.toSubmodule.map S.subtype
      apply_mem_toSubmodule := by
        intro g v hv
        obtain ⟨u,hu,rfl⟩ := hv
        exact ⟨spechtRep μ g u,σ.apply_mem_toSubmodule g hu,rfl⟩ }
  have hW : W ≤ spechtSub μ := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact u.2
  rcases specht_minimal μ W hW with hw | hw
  · left
    apply Subrepresentation.ext
    apply σ.toSubmodule.eq_bot_iff.mpr
    intro u hu
    have h : u.1 ∈ W := ⟨u,hu,rfl⟩
    rw [hw] at h
    exact Subtype.ext h
  · right
    apply Subrepresentation.ext
    apply top_unique
    intro u _
    have h : u.1∈W := by rw [hw]; exact u.2
    obtain ⟨v,hv,heq⟩ := h
    have huv : v=u := Subtype.ext heq
    exact huv ▸ hv

end
end YoungTabloid
end PartialPermutation

end

end OAI
end

-- ColumnRearrangement.lean:4-118
section
namespace OAI

section
namespace PartialPermutation.YoungTabloid
noncomputable section
open Finset
open scoped Classical

lemma cell_eq_of_row_col (μ : YoungDiagram) {x y : μ.cells}
    (hr : row μ x=row μ y) (hc : col μ x=col μ y) : x=y :=
  Subtype.ext (Prod.ext hr hc)

lemma cell_lt_of_column (μ : YoungDiagram) {x y : μ.cells}
    (hc : col μ x=col μ y) (hr : row μ x<row μ y) : x<y := by
  apply lt_of_le_of_ne
  · exact ⟨hr.le,hc.le⟩
  · intro h
    exact hr.ne (congrArg (row μ) h)

def columnRestrict (μ : YoungDiagram) (c : columnGroup μ) (j : ℕ) : Equiv.Perm (Col μ j) where
  toFun x := ⟨c.1 x.1,(c.2 x.1).trans x.2⟩
  invFun x := ⟨c.1⁻¹ x.1,((c⁻¹).2 x.1).trans x.2⟩
  left_inv x := by apply Subtype.ext; exact c.1.symm_apply_apply _
  right_inv x := by apply Subtype.ext; exact c.1.apply_symm_apply _

lemma column_monovary (μ : YoungDiagram) (f : μ.cells → ℕ) (hf : StrictMono f) (j : ℕ) :
    Monovary (fun x : Col μ j => f x.1) (fun x => row μ x.1) := by
  intro x y h
  exact (hf (cell_lt_of_column μ (x.2.trans y.2.symm) h)).le

lemma column_rearrangement (μ : YoungDiagram) (f : μ.cells → ℕ) (hf : StrictMono f)
    (c : columnGroup μ) (j : ℕ) :
    (∑ x : Col μ j, f x.1 * row μ (c.1 x.1)) ≤ ∑ x : Col μ j, f x.1 * row μ x.1 :=
  (column_monovary μ f hf j).sum_mul_comp_perm_le_sum_mul (σ := columnRestrict μ c j)

lemma fin_perm_mono_eq (n : ℕ) (p : Equiv.Perm (Fin n)) (hp : StrictMono p) : p=1 := by
  have hle (i : Fin n) : i.val≤(p i).val := strictMono_fin_nat_le _
    (fun i j h => hp h) i
  have heq : (∑ i : Fin n, i.val)=∑ i : Fin n, (p i).val := (Equiv.sum_comp p Fin.val).symm
  have hh := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp heq
  apply Equiv.ext
  intro i
  exact Fin.ext (hh i (mem_univ _)).symm

lemma column_rearrangement_eq (μ : YoungDiagram) (f : μ.cells → ℕ) (hf : StrictMono f)
    (c : columnGroup μ) (j : ℕ)
    (he : (∑ x : Col μ j, f x.1 * row μ (c.1 x.1)) = ∑ x : Col μ j, f x.1 * row μ x.1) :
    ∀ x : Col μ j, c.1 x.1=x.1 := by
  have hm := (column_monovary μ f hf j).sum_mul_comp_perm_eq_sum_mul_iff
    (σ := columnRestrict μ c j) |>.mp he
  let e := columnEquiv μ j
  let p := e.symm.trans ((columnRestrict μ c j).trans e)
  have hp : StrictMono p := by
    intro i k hik
    let x := e.symm i
    let y := e.symm k
    have hxy : f x.1 < f y.1 := hf (cell_lt_of_column μ (x.2.trans y.2.symm) hik)
    change row μ (c.1 x.1) < row μ (c.1 y.1)
    by_contra h
    have hr : row μ (c.1 y.1) < row μ (c.1 x.1) := by
      apply lt_of_le_of_ne (Nat.le_of_not_gt h)
      intro hh
      have heq := c.1.injective (cell_eq_of_row_col μ hh
        ((c.2 y.1).trans ((y.2.trans x.2.symm).trans (c.2 x.1).symm)))
      exact hxy.ne (congrArg f heq.symm)
    exact (not_le_of_gt hxy) (hm hr)
  have hp1 := fin_perm_mono_eq _ p hp
  intro x
  have hx := Equiv.congr_fun hp1 (e x)
  change e (columnRestrict μ c j (e.symm (e x)))=e x at hx
  erw [Equiv.symm_apply_apply] at hx
  exact congrArg Subtype.val (e.injective hx)

def colIndex (μ : YoungDiagram) (x : μ.cells) : Fin (μ.rowLen 0) :=
  ⟨col μ x,(μ.mem_iff_lt_rowLen.mp x.2).trans_le
    (μ.rowLen_anti 0 x.1.1 (Nat.zero_le _))⟩

def columnDecomp (μ : YoungDiagram) : μ.cells ≃ Σ j : Fin (μ.rowLen 0), Col μ j where
  toFun x := ⟨colIndex μ x,⟨x,rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨j,x,hx⟩ := x
    have hj : colIndex μ x=j := Fin.ext hx
    cases hj
    rfl

lemma sum_columns (μ : YoungDiagram) (f : μ.cells → ℕ) :
    (∑ x, f x)=∑ j : Fin (μ.rowLen 0), ∑ x : Col μ j, f x.1 := by
  exact (Fintype.sum_equiv (columnDecomp μ) _
    (fun x : Σ j : Fin (μ.rowLen 0), Col μ j => f x.2.1) (fun _ => rfl)).trans
    (Fintype.sum_sigma _)

lemma full_rearrangement (μ : YoungDiagram) (f : μ.cells → ℕ) (hf : StrictMono f)
    (c : columnGroup μ) :
    (∑ x, f x * row μ (c.1 x)) ≤ ∑ x, f x * row μ x := by
  rw [sum_columns, sum_columns]
  exact Finset.sum_le_sum (fun j _ => column_rearrangement μ f hf c j)

lemma full_rearrangement_eq (μ : YoungDiagram) (f : μ.cells → ℕ) (hf : StrictMono f)
    (c : columnGroup μ) (he : (∑ x, f x * row μ (c.1 x)) = ∑ x, f x * row μ x) : c=1 := by
  rw [sum_columns, sum_columns] at he
  have hh := (Finset.sum_eq_sum_iff_of_le
    (fun (j : Fin (μ.rowLen 0)) _ => column_rearrangement μ f hf c j)).mp he
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact column_rearrangement_eq μ f hf c (colIndex μ x)
    (hh (colIndex μ x) (mem_univ _)) ⟨x,rfl⟩

end
end PartialPermutation.YoungTabloid
end

end OAI
end

-- TableauVectors.lean:6-114
section
namespace OAI

section
namespace PartialPermutation.YoungTabloid
noncomputable section
open Finset
open scoped Classical

abbrev Std (μ : YoungDiagram) := Tableau.StandardFilling μ.cells

def referenceLabels (μ : YoungDiagram) : μ.cells ≃ Fin (Fintype.card μ.cells) := Fintype.equivFin _
def tableauPerm (μ : YoungDiagram) (t : Std μ) : Equiv.Perm μ.cells :=
  t.1.trans (referenceLabels μ).symm
def tableauTabloid (μ : YoungDiagram) (t : Std μ) : Tabloid μ :=
  relabel μ (tableauPerm μ t) (canonical μ)
def tableauVector (μ : YoungDiagram) (t : Std μ) : EuclideanSpace ℂ (Tabloid μ) :=
  tabloidRep μ (tableauPerm μ t) (polytabloid μ)

def rowCell (μ : YoungDiagram) (i : ℕ) (j : Fin (μ.rowLen i)) : μ.cells :=
  ⟨(i,j),μ.mem_iff_lt_rowLen.mpr j.2⟩

lemma rowCell_strictMono (μ : YoungDiagram) (i : ℕ) : StrictMono (rowCell μ i) := by
  intro j k h
  apply lt_of_le_of_ne
  · exact ⟨le_refl _,h.le⟩
  · intro he
    exact h.ne (Fin.ext (congrArg (fun x : μ.cells => x.1.2) he))

lemma standard_eq_of_inverse_rows (μ : YoungDiagram) (s t : Std μ)
    (h : ∀ k, row μ (s.1.symm k)=row μ (t.1.symm k)) : s=t := by
  have hh (i : ℕ) : (fun j => s.1 (rowCell μ i j))=(fun j => t.1 (rowCell μ i j)) := by
    apply ((s.2.comp (rowCell_strictMono μ i)).range_inj_of_wellFoundedLT
      (t.2.comp (rowCell_strictMono μ i))).mp
    ext k
    constructor
    · rintro ⟨j,rfl⟩
      let x := t.1.symm (s.1 (rowCell μ i j))
      have hx : row μ x=i := by simpa [x,rowCell,row] using (h (s.1 (rowCell μ i j))).symm
      refine ⟨⟨col μ x,?_⟩,?_⟩
      · have hc := μ.mem_iff_lt_rowLen.mp x.2
        simpa only [← hx,row,col] using hc
      · have he : rowCell μ i ⟨col μ x,by simpa only [← hx,row,col] using μ.mem_iff_lt_rowLen.mp x.2⟩=x :=
          cell_eq_of_row_col μ hx.symm rfl
        simp only [Function.comp_apply]
        rw [he]
        exact t.1.apply_symm_apply _
    · rintro ⟨j,rfl⟩
      let x := s.1.symm (t.1 (rowCell μ i j))
      have hx : row μ x=i := by simpa [x,rowCell,row] using h (t.1 (rowCell μ i j))
      refine ⟨⟨col μ x,?_⟩,?_⟩
      · have hc := μ.mem_iff_lt_rowLen.mp x.2
        simpa only [← hx,row,col] using hc
      · have he : rowCell μ i ⟨col μ x,by simpa only [← hx,row,col] using μ.mem_iff_lt_rowLen.mp x.2⟩=x :=
          cell_eq_of_row_col μ hx.symm rfl
        simp only [Function.comp_apply]
        rw [he]
        exact s.1.apply_symm_apply _
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact congrFun (hh (row μ x)) ⟨col μ x,μ.mem_iff_lt_rowLen.mp x.2⟩

lemma tableauTabloid_injective (μ : YoungDiagram) : Function.Injective (tableauTabloid μ) := by
  intro s t h
  apply standard_eq_of_inverse_rows μ s t
  intro k
  have hh := congrFun (congrArg Subtype.val h) ((referenceLabels μ).symm k)
  simpa [tableauTabloid,tableauPerm,relabel,canonical,ofPerm] using hh

def score (μ : YoungDiagram) (r : Tabloid μ) : ℕ :=
  ∑ x, ((referenceLabels μ) x).val * r.1 x

lemma score_relabel (μ : YoungDiagram) (g : Equiv.Perm μ.cells) (r : Tabloid μ) :
    score μ (relabel μ g r) = ∑ x, ((referenceLabels μ) (g x)).val * r.1 x := by
  unfold score
  exact (Fintype.sum_equiv g _ _ (fun x => by simp only [relabel_apply,
    Equiv.Perm.inv_def,Equiv.symm_apply_apply])).symm

lemma score_tableau_column (μ : YoungDiagram) (t : Std μ) (c : columnGroup μ) :
    score μ (relabel μ (tableauPerm μ t) (relabel μ c (canonical μ))) =
      ∑ x, (t.1 x).val * row μ (c.1⁻¹ x) := by
  rw [score_relabel]
  apply Finset.sum_congr rfl
  intro x _
  simp [tableauPerm,relabel,canonical,ofPerm]

lemma score_tableau (μ : YoungDiagram) (t : Std μ) :
    score μ (tableauTabloid μ t)=∑ x, (t.1 x).val * row μ x := by
  simpa only [relabel_one,Subgroup.coe_one,inv_one,Equiv.Perm.one_apply,tableauTabloid]
    using score_tableau_column μ t 1

lemma score_column_le (μ : YoungDiagram) (t : Std μ) (c : columnGroup μ) :
    score μ (relabel μ (tableauPerm μ t) (relabel μ c (canonical μ))) ≤
      score μ (tableauTabloid μ t) := by
  rw [score_tableau_column,score_tableau]
  exact full_rearrangement μ _ (fun x y h => t.2 h) c⁻¹

lemma score_column_eq (μ : YoungDiagram) (t : Std μ) (c : columnGroup μ)
    (h : score μ (relabel μ (tableauPerm μ t) (relabel μ c (canonical μ))) =
      score μ (tableauTabloid μ t)) : c=1 := by
  rw [score_tableau_column,score_tableau] at h
  have hh := full_rearrangement_eq μ _ (fun x y h => t.2 h) c⁻¹ h
  simpa using hh

end
end PartialPermutation.YoungTabloid
end

end OAI
end

-- SpechtDimension.lean:5-87
section
namespace OAI

section
namespace PartialPermutation.YoungTabloid
noncomputable section
open Finset
open scoped Classical

lemma tableauVector_diag (μ : YoungDiagram) (t : Std μ) :
    tableauVector μ t (tableauTabloid μ t)=1 := by
  change polytabloid μ (relabel μ (tableauPerm μ t)⁻¹
    (relabel μ (tableauPerm μ t) (canonical μ)))=1
  rw [← relabel_mul,inv_mul_cancel,relabel_one,polytabloid_canonical]

lemma polytabloid_support (μ : YoungDiagram) (r : Tabloid μ) (h : polytabloid μ r≠0) :
    ∃ c : columnGroup μ, r=relabel μ c (canonical μ) := by
  apply transversal_column_orbit μ r
  by_contra hr
  exact h (alternating_zero_nontransversal μ _ (polytabloid_alternating μ) r hr)

lemma tableauVector_support (μ : YoungDiagram) (t : Std μ) (r : Tabloid μ)
    (h : tableauVector μ t r≠0) :
    ∃ c : columnGroup μ, r=relabel μ (tableauPerm μ t) (relabel μ c (canonical μ)) := by
  obtain ⟨c,hc⟩ := polytabloid_support μ _ h
  refine ⟨c,?_⟩
  have hh := congrArg (relabel μ (tableauPerm μ t)) hc
  simpa only [← relabel_mul,mul_inv_cancel,relabel_one] using hh

lemma tableauVector_triangular (μ : YoungDiagram) (s t : Std μ)
    (hne : s≠t) (h : tableauVector μ s (tableauTabloid μ t)≠0) :
    score μ (tableauTabloid μ t)<score μ (tableauTabloid μ s) := by
  obtain ⟨c,hc⟩ := tableauVector_support μ s _ h
  have hle := score_column_le μ s c
  rw [← hc] at hle
  apply lt_of_le_of_ne hle
  intro hh
  have h1 := score_column_eq μ s c (hc ▸ hh)
  subst c
  apply hne
  apply tableauTabloid_injective μ
  simpa only [Subgroup.coe_one,relabel_one,tableauTabloid] using hc.symm

lemma triangular_linearIndependent {ι α : Type*} [Fintype ι] [Fintype α]
    (v : ι → EuclideanSpace ℂ α) (r : ι → α) (k : ι → ℕ)
    (hd : ∀ i, v i (r i)=1) (ht : ∀ i j, i≠j → v i (r j)≠0 → k j<k i) :
    LinearIndependent ℂ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  by_contra hi
  let S := univ.filter (fun j => a j≠0)
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image k ⟨i,by simpa [S] using hi⟩
  have haj : a j≠0 := (mem_filter.mp hj).2
  have hv (l : ι) (hl : l≠j) : a l * v l (r j)=0 := by
    by_cases hla : a l=0
    · simp [hla]
    have hzero : v l (r j)=0 := by
      by_contra hne
      exact (not_lt_of_ge (hmax l (by simp [S,hla]))) (ht l j hl hne)
    simp [hzero]
  have he := congrArg (fun w : EuclideanSpace ℂ α => w (r j)) ha
  have hs : (∑ l, a l * v l (r j))=a j := by
    rw [Finset.sum_eq_single j (fun l _ hl => hv l hl) (fun h => (h (mem_univ j)).elim),hd,mul_one]
  simp at he
  exact haj (hs.symm.trans he)

lemma tableauVector_independent (μ : YoungDiagram) : LinearIndependent ℂ (tableauVector μ) :=
  triangular_linearIndependent _ (tableauTabloid μ) (fun t => score μ (tableauTabloid μ t))
    (tableauVector_diag μ) (tableauVector_triangular μ)

theorem standardCount_le_specht_degree (μ : YoungDiagram) :
    Tableau.standardCount μ ≤ Module.finrank ℂ (spechtSub μ).toSubmodule := by
  let v : Std μ → (spechtSub μ).toSubmodule := fun t =>
    ⟨tableauVector μ t,(spechtSub μ).apply_mem_toSubmodule _ (polytabloid_mem_specht μ)⟩
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp
    (spechtSub μ).toSubmodule.subtype (tableauVector_independent μ)
  exact hv.fintype_card_le_finrank

end
end PartialPermutation.YoungTabloid

end

end OAI
end

-- CrossTableaux.lean:4-89
section
namespace OAI

section
namespace PartialPermutation.YoungTabloid
noncomputable section
open Finset
open scoped Classical

def rowMoment (μ : YoungDiagram) : ℕ := ∑ x, row μ x

def CrossTransversal (μ : YoungDiagram) (r : μ.cells → ℕ) : Prop :=
  ∀ x y, col μ x=col μ y → r x=r y → x=y

def crossSortedColumn (μ : YoungDiagram) (r : μ.cells → ℕ)
    (hr : CrossTransversal μ r) (j : ℕ) : Col μ j ≃ Fin (μ.colLen j) :=
  (exists_sortingEquiv (Col μ j) (fun x => r x.1)
    (fun x y h => Subtype.ext (hr x.1 y.1 (x.2.trans y.2.symm) h))
    _ (col_card μ j)).choose

lemma crossSortedColumn_mono (μ : YoungDiagram) (r : μ.cells → ℕ)
    (hr : CrossTransversal μ r) (j : ℕ) :
    StrictMono (fun i => r ((crossSortedColumn μ r hr j).symm i).1) :=
  (exists_sortingEquiv (Col μ j) (fun x => r x.1)
    (fun x y h => Subtype.ext (hr x.1 y.1 (x.2.trans y.2.symm) h))
    _ (col_card μ j)).choose_spec

def crossSorting (μ : YoungDiagram) (r : μ.cells → ℕ) (hr : CrossTransversal μ r) :
    Equiv.Perm μ.cells := fiberPermutation (col μ)
      (fun j => (crossSortedColumn μ r hr j).trans (columnEquiv μ j).symm)

lemma crossSorting_row (μ : YoungDiagram) (r : μ.cells → ℕ)
    (hr : CrossTransversal μ r) (x : μ.cells) : row μ (crossSorting μ r hr x) ≤ r x := by
  let e := crossSortedColumn μ r hr (col μ x)
  have h := strictMono_fin_nat_le _ (crossSortedColumn_mono μ r hr (col μ x)) (e ⟨x,rfl⟩)
  change (e ⟨x,rfl⟩).val ≤ r (e.symm (e ⟨x,rfl⟩)).val at h
  erw [Equiv.symm_apply_apply] at h
  exact h

lemma cross_rowMoment_le (μ ν : YoungDiagram) (e : μ.cells ≃ ν.cells) (r : Tabloid ν)
    (hr : CrossTransversal μ (fun x => r.1 (e x))) : rowMoment μ ≤ rowMoment ν := by
  calc
    rowMoment μ = ∑ x, row μ (crossSorting μ _ hr x) :=
      (Equiv.sum_comp (crossSorting μ _ hr) (row μ)).symm
    _ ≤ ∑ x, r.1 (e x) := Finset.sum_le_sum (fun x _ => crossSorting_row μ _ hr x)
    _ = ∑ x, r.1 x := Equiv.sum_comp e r.1
    _ = rowMoment ν := rowSum ν r

def rowFiberEquiv (μ : YoungDiagram) (i : ℕ) : {x : μ.cells // row μ x=i} ≃ Fin (μ.rowLen i) where
  toFun x := ⟨col μ x.1,by
    have h := μ.mem_iff_lt_rowLen.mp x.1.2
    have hi : x.1.1.1=i := x.2
    simpa only [col,hi] using h⟩
  invFun j := ⟨rowCell μ i j,rfl⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext x.2.symm rfl
  right_inv _ := rfl

lemma shape_eq_of_row_equiv (μ ν : YoungDiagram) (e : μ.cells ≃ ν.cells)
    (h : ∀ x, row ν (e x)=row μ x) : μ=ν := by
  have hr (i : ℕ) : μ.rowLen i=ν.rowLen i := by
    let er : {x : μ.cells // row μ x=i} ≃ {x : ν.cells // row ν x=i} :=
      e.subtypeEquiv (fun x => by rw [h])
    simpa only [Fintype.card_fin] using (Fintype.card_congr (rowFiberEquiv μ i)).symm.trans
      ((Fintype.card_congr er).trans (Fintype.card_congr (rowFiberEquiv ν i)))
  apply YoungDiagram.ext
  ext x
  exact (μ.mem_iff_lt_rowLen).trans ((hr x.1) ▸ ν.mem_iff_lt_rowLen.symm)

lemma cross_equal_moment_shape_eq (μ ν : YoungDiagram) (e : μ.cells ≃ ν.cells)
    (r : Tabloid ν) (hr : CrossTransversal μ (fun x => r.1 (e x)))
    (hm : rowMoment μ=rowMoment ν) : μ=ν := by
  let p := crossSorting μ _ hr
  have hs : (∑ x, row μ (p x))=∑ x, r.1 (e x) := by
    rw [Equiv.sum_comp p,Equiv.sum_comp e,rowSum]
    exact hm
  have he : ∀ x, row μ (p x)=r.1 (e x) :=
    fun x => (Finset.sum_eq_sum_iff_of_le (fun x _ => crossSorting_row μ _ hr x)).mp hs x (mem_univ x)
  obtain ⟨q,hq⟩ := r.2
  apply shape_eq_of_row_equiv μ ν ((p.symm.trans e).trans q)
  intro x
  simpa [hq] using (he (p.symm x)).symm

end
end PartialPermutation.YoungTabloid
end

end OAI
end

-- SpechtShapes.lean:5-88
section
namespace OAI

section
namespace PartialPermutation.YoungTabloid
noncomputable section
open Finset
open scoped Classical

lemma polytabloid_specht_sign (μ : YoungDiagram) (c : columnGroup μ) :
    spechtRep μ c.1 ⟨polytabloid μ,polytabloid_mem_specht μ⟩ =
      signC c.1 • (⟨polytabloid μ,polytabloid_mem_specht μ⟩ : (spechtSub μ).toSubmodule) := by
  apply Subtype.ext
  apply PiLp.ext
  intro r
  change polytabloid μ (relabel μ c.1⁻¹ r)=signC c.1 * polytabloid μ r
  simpa using polytabloid_alternating μ c⁻¹ r

lemma cross_transversal_of_specht_map (μ ν : YoungDiagram) (e : μ.cells ≃ ν.cells)
    (L : (spechtSub μ).toSubmodule →ₗ[ℂ] (spechtSub ν).toSubmodule)
    (hL : Function.Injective L)
    (hcomm : ∀ g x, L (spechtRep μ g x)=spechtRep ν (e.permCongrHom g) (L x)) :
    ∃ r : Tabloid ν, CrossTransversal μ (fun x => r.1 (e x)) := by
  let v : (spechtSub μ).toSubmodule := ⟨polytabloid μ,polytabloid_mem_specht μ⟩
  have hv : v≠0 := fun h => polytabloid_ne_zero μ (congrArg Subtype.val h)
  have hf : (L v).val ≠ 0 := by
    intro h
    exact hv (hL (by simpa using (show L v=0 from Subtype.ext h)))
  obtain ⟨r,hr⟩ : ∃ r : Tabloid ν, (L v).val r≠0 := by
    by_contra hh
    push Not at hh
    exact hf (PiLp.ext hh)
  refine ⟨r,?_⟩
  intro x y hc he
  by_contra hxy
  let c : columnGroup μ := ⟨Equiv.swap x y,swap_mem_column μ x y hc⟩
  have hsg : signC c.1 = -1 := signC_swap x y hxy
  have hswap : e.permCongrHom c.1=Equiv.swap (e x) (e y) := by
    apply Equiv.ext
    intro z
    change e (Equiv.swap x y (e.symm z))=Equiv.swap (e x) (e y) z
    by_cases hx : e.symm z=x
    · have hz : z=e x := by simpa using congrArg e hx
      simp [hz]
    by_cases hy : e.symm z=y
    · have hz : z=e y := by simpa using congrArg e hy
      simp [hz]
    have hx' : z≠e x := by intro h; exact hx (by simp [h])
    have hy' : z≠e y := by intro h; exact hy (by simp [h])
    simp [Equiv.swap_apply_of_ne_of_ne hx hy,Equiv.swap_apply_of_ne_of_ne hx' hy']
  have h := hcomm c.1 v
  rw [polytabloid_specht_sign,map_smul,hsg,hswap] at h
  have hh := congrArg (fun w : (spechtSub ν).toSubmodule => w.val r) h
  change (-1 : ℂ) * (L v).val r = (L v).val (relabel ν (Equiv.swap (e x) (e y))⁻¹ r) at hh
  rw [Equiv.swap_inv,relabel_swap_fix ν r (e x) (e y) he] at hh
  apply hr
  linear_combination -hh / 2

lemma specht_map_rowMoment_le (μ ν : YoungDiagram) (e : μ.cells ≃ ν.cells)
    (L : (spechtSub μ).toSubmodule →ₗ[ℂ] (spechtSub ν).toSubmodule)
    (hL : Function.Injective L)
    (hcomm : ∀ g x, L (spechtRep μ g x)=spechtRep ν (e.permCongrHom g) (L x)) :
    rowMoment μ ≤ rowMoment ν := by
  obtain ⟨r,hr⟩ := cross_transversal_of_specht_map μ ν e L hL hcomm
  exact cross_rowMoment_le μ ν e r hr

theorem specht_equiv_shape_eq (μ ν : YoungDiagram) (e : μ.cells ≃ ν.cells)
    (L : (spechtSub μ).toSubmodule ≃ₗ[ℂ] (spechtSub ν).toSubmodule)
    (hcomm : ∀ g x, L (spechtRep μ g x)=spechtRep ν (e.permCongrHom g) (L x)) : μ=ν := by
  have hrev : ∀ g x, L.symm (spechtRep ν g x)=spechtRep μ (e.symm.permCongrHom g) (L.symm x) := by
    intro g x
    apply L.injective
    have he : e.permCongrHom (e.symm.permCongrHom g)=g := e.permCongrHom.apply_symm_apply g
    simpa only [he,L.apply_symm_apply] using (hcomm (e.symm.permCongrHom g) (L.symm x)).symm
  have hm := le_antisymm (specht_map_rowMoment_le μ ν e L.toLinearMap L.injective hcomm)
    (specht_map_rowMoment_le ν μ e.symm L.symm.toLinearMap L.symm.injective hrev)
  obtain ⟨r,hr⟩ := cross_transversal_of_specht_map μ ν e L.toLinearMap L.injective hcomm
  exact cross_equal_moment_shape_eq μ ν e r hr hm

end
end PartialPermutation.YoungTabloid

end

end OAI
end

-- ConjugacyCounts.lean:4-73
section
namespace OAI

section

namespace PartialPermutation.DiagramCounting
noncomputable section
open Finset
open scoped Classical

lemma cellsOfRowLens_card (w : List ℕ) : (YoungDiagram.cellsOfRowLens w).card=w.sum := by
  induction w with
  | nil => simp [YoungDiagram.cellsOfRowLens]
  | cons a w ih =>
    have hd : Disjoint (({0} : Finset ℕ) ×ˢ range a)
        ((YoungDiagram.cellsOfRowLens w).map
          (Function.Embedding.prodMap ⟨Nat.succ,Nat.succ_injective⟩ (Function.Embedding.refl ℕ))) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨z,hz,he⟩ := mem_map.mp hy
      have hx0 : x.1=0 := by simpa using (mem_product.mp hx).1
      have hh := congrArg Prod.fst he
      change z.1+1=x.1 at hh
      omega
    simp only [YoungDiagram.cellsOfRowLens,card_union_of_disjoint hd,card_product,
      card_singleton,card_range,one_mul,card_map,ih,List.sum_cons]

def partitionShape {n : ℕ} (p : n.Partition) : Shape n :=
  ⟨YoungDiagram.ofRowLens (p.parts.sort (· ≥ ·))
    (List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)),by
    rw [YoungDiagram.ofRowLens,cellsOfRowLens_card]
    have hs := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))
    exact hs.trans p.parts_sum⟩

lemma partitionShape_injective {n : ℕ} : Function.Injective (@partitionShape n) := by
  intro p q h
  have hp : (partitionShape p).1.rowLens=p.parts.sort (· ≥ ·) :=
    YoungDiagram.rowLens_ofRowLens_eq_self (hw := List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)) (fun x hx => p.parts_pos ((Multiset.mem_sort _).mp hx))
  have hq : (partitionShape q).1.rowLens=q.parts.sort (· ≥ ·) :=
    YoungDiagram.rowLens_ofRowLens_eq_self (hw := List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)) (fun x hx => q.parts_pos ((Multiset.mem_sort _).mp hx))
  apply Nat.Partition.ext
  have he := congrArg (fun μ : Shape n => μ.1.rowLens) h
  rw [hp,hq] at he
  exact (Multiset.sort_eq p.parts (· ≥ ·)).symm.trans
    ((congrArg (fun l : List ℕ => (l : Multiset ℕ)) he).trans (Multiset.sort_eq q.parts (· ≥ ·)))

def conjugacyPartition {α : Type*} [Fintype α] [DecidableEq α] :
    ConjClasses (Equiv.Perm α) → (Fintype.card α).Partition :=
  Quotient.lift Equiv.Perm.partition (fun _ _ h => Equiv.Perm.partition_eq_of_isConj.mp h)

lemma conjugacyPartition_injective {α : Type*} [Fintype α] [DecidableEq α] :
    Function.Injective (@conjugacyPartition α _ _) := by
  intro a b
  induction a using Quotient.inductionOn with | _ g =>
    induction b using Quotient.inductionOn with | _ h =>
      intro he
      exact Quotient.sound (Equiv.Perm.partition_eq_of_isConj.mpr he)

lemma symmetric_conjClasses_card_le (n : ℕ) :
    Nat.card (ConjClasses (Equiv.Perm (Fin n))) ≤ Fintype.card (Shape n) := by
  let : Fintype (ConjClasses (Equiv.Perm (Fin n))) := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective _
    (partitionShape_injective.comp (@conjugacyPartition_injective (Fin n) _ _))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using h

end
end PartialPermutation.DiagramCounting

end

end OAI
end

-- ClassCharacters.lean:3-69
section
namespace OAI

section
namespace PartialPermutation
noncomputable section
open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
lemma character_eq_of_isConj {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) {g h : G} (H : IsConj g h) :
    ρ.character g=ρ.character h := by
  obtain ⟨k,rfl⟩ := isConj_iff.mp H
  exact (ρ.char_conj _ _).symm

def classCharacter {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) : ConjClasses G → ℂ :=
  Quotient.lift ρ.character (fun _ _ h => character_eq_of_isConj ρ h)

omit [Fintype G] in
lemma classCharacter_mk {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) :
    classCharacter ρ (ConjClasses.mk g)=ρ.character g := rfl

lemma independent_classCharacters {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, Representation.IsIrreducible (ρ i)]
    (hd : ∀ i j, Nonempty (Representation.Equiv (ρ i) (ρ j)) ↔ i=j) :
    LinearIndependent ℂ (fun i => classCharacter (ρ i)) := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    exact_mod_cast (Nat.card_pos (α := G)).ne')
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have he (g : G) : (∑ i, a i*(ρ i).character g)=0 := by
    have h := congrFun ha (ConjClasses.mk g)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,classCharacter_mk,Pi.zero_apply] using h
  calc
    a j = ∑ i, a i * ((Nat.card G : ℂ)⁻¹ * ∑ g, (ρ i).character g * (ρ j).character g⁻¹) := by
      simp only [Representation.char_orthonormal,hd]
      simp
    _ = (Nat.card G : ℂ)⁻¹ * ∑ g, (∑ i, a i*(ρ i).character g) * (ρ j).character g⁻¹ := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by simp [he]

lemma irreducible_family_card_le_conjClasses {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, Representation.IsIrreducible (ρ i)]
    (hd : ∀ i j, Nonempty (Representation.Equiv (ρ i) (ρ j)) ↔ i=j) :
    Fintype.card ι ≤ Nat.card (ConjClasses G) := by
  let : Fintype (ConjClasses G) := Fintype.ofFinite _
  simpa using (independent_classCharacters V ρ hd).fintype_card_le_finrank

end
end PartialPermutation

end

end OAI
end

-- SpechtClassification.lean:9-83
section
namespace OAI

section
namespace PartialPermutation
namespace SpechtActual
noncomputable section
open YoungTabloid DiagramCounting
open scoped Classical

def labels {n : ℕ} (μ : Shape n) : μ.1.cells ≃ Fin n :=
  (Fintype.equivFin μ.1.cells).trans (finCongr (by simpa using μ.2))

def rep {n : ℕ} (μ : Shape n) :=
  (spechtRep μ.1).comp (labels μ).symm.permCongrHom.toMonoidHom

instance {n : ℕ} (μ : Shape n) : Representation.IsIrreducible (rep μ) := by
  unfold rep
  infer_instance

def index {n : ℕ} (μ : Shape n) : IrreducibleIndex (Equiv.Perm (Fin n)) :=
  (irreducibleRep_complete (rep μ)).choose

lemma index_spec {n : ℕ} (μ : Shape n) :
    Nonempty (Representation.Equiv (irreducibleRep (index μ)) (rep μ)) :=
  (irreducibleRep_complete (rep μ)).choose_spec.1

lemma rep_equiv_shape_eq {n : ℕ} (μ ν : Shape n)
    (E : Representation.Equiv (rep μ) (rep ν)) : μ=ν := by
  apply Subtype.ext
  let e : μ.1.cells ≃ ν.1.cells := (labels μ).trans (labels ν).symm
  apply specht_equiv_shape_eq μ.1 ν.1 e E.toLinearEquiv
  intro g x
  have hh := LinearMap.congr_fun (E.isIntertwining' ((labels μ).permCongrHom g)) x
  change E (spechtRep μ.1 ((labels μ).symm.permCongrHom ((labels μ).permCongrHom g)) x)=
    spechtRep ν.1 ((labels ν).symm.permCongrHom ((labels μ).permCongrHom g)) (E x) at hh
  have he : (labels μ).symm.permCongrHom ((labels μ).permCongrHom g)=g :=
    (labels μ).permCongrHom.symm_apply_apply g
  rw [he] at hh
  exact hh

lemma index_injective (n : ℕ) : Function.Injective (@index n) := by
  intro μ ν h
  obtain ⟨e⟩ := index_spec μ
  obtain ⟨f⟩ := index_spec ν
  apply rep_equiv_shape_eq μ ν
  exact e.symm.trans (h ▸ f)

lemma actual_irreducible_card_le (n : ℕ) :
    Fintype.card (IrreducibleIndex (Equiv.Perm (Fin n))) ≤ Fintype.card (Shape n) := by
  exact (irreducible_family_card_le_conjClasses (fun c => irreducibleSpace c)
    (fun c => irreducibleRep c) (componentRep_equiv_iff (regularRep (Equiv.Perm (Fin n))))).trans
    (symmetric_conjClasses_card_le n)

theorem index_bijective (n : ℕ) : Function.Bijective (@index n) := by
  have hc := actual_irreducible_card_le n
  have hi := index_injective n
  have he := le_antisymm hc (Fintype.card_le_of_injective _ hi)
  exact ⟨hi,(Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,he.symm⟩ |>.surjective⟩

def indexEquiv (n : ℕ) : Shape n ≃ IrreducibleIndex (Equiv.Perm (Fin n)) :=
  Equiv.ofBijective index (index_bijective n)

lemma standardCount_le_degree {n : ℕ} (μ : Shape n) :
    Tableau.standardCount μ.1 ≤ irreducibleDegree (index μ) := by
  obtain ⟨e⟩ := index_spec μ
  have hd := e.toLinearEquiv.finrank_eq
  exact (standardCount_le_specht_degree μ.1).trans_eq hd.symm

end
end SpechtActual
end PartialPermutation

end

end OAI
end

-- ReciprocalBounds.lean:6-43
section
namespace OAI

namespace PartialPermutation
noncomputable section
open scoped Classical

lemma symmetricInverseDegreeSum_le_tableaux (n : ℕ) (u : ℝ) (hu : 0 < u) :
    symmetricInverseDegreeSum n u ≤ TableauZeta.fullSum n u := by
  have he : symmetricInverseDegreeSum n u =
      ∑ μ : DiagramCounting.Shape n, (irreducibleDegree (SpechtActual.index μ):ℝ)^(-u) := by
    exact (Fintype.sum_equiv (SpechtActual.indexEquiv n) _ _ (fun _ => rfl)).symm
  rw [he]
  apply Finset.sum_le_sum
  intro μ _
  exact Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast Tableau.standardCount_pos μ.1)
    (by exact_mod_cast SpechtActual.standardCount_le_degree μ) (neg_nonpos.mpr hu.le)

theorem symmetricReciprocalDegreeBounded : SymmetricReciprocalDegreeBoundedStatement := by
  intro u hu
  obtain ⟨a,ha⟩ := TableauZeta.fullSum_bddAbove u hu
  refine ⟨a,?_⟩
  rintro x ⟨n,_,rfl⟩
  exact (symmetricInverseDegreeSum_le_tableaux n u hu).trans (ha (Set.mem_range_self n))

lemma symmetricInverseDegreeSum_le_constant {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    symmetricInverseDegreeSum n u ≤ symmetricDegreeConstant u := by
  exact le_csSup (symmetricReciprocalDegreeBounded u hu) ⟨n,hn,rfl⟩

lemma symmetricDegreeConstant_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ symmetricDegreeConstant u :=
  (inverseDegreeSum_nonneg (Equiv.Perm (Fin 1)) u).trans
    (symmetricInverseDegreeSum_le_constant (n := 1) le_rfl hu)

end
end PartialPermutation

end OAI
end

-- OperatorNorm.lean:4-39
section
namespace OAI

namespace PartialPermutation
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

lemma norm_apply_sq_le_hsNormSq (A : Module.End ℂ V) (x : V) :
    ‖A x‖^2 ≤ hsNormSq A * ‖x‖^2 := by
  let e := stdOrthonormalBasis ℂ V
  calc
    ‖A x‖^2 = ∑ i, ‖inner ℂ (e i) (A x)‖^2 := (e.sum_sq_norm_inner_right _).symm
    _ ≤ ∑ i, ‖LinearMap.adjoint A (e i)‖^2 * ‖x‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← LinearMap.adjoint_inner_left A]
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (inner ℂ (LinearMap.adjoint A (e i)) x))
        (norm_inner_le_norm (𝕜 := ℂ) (LinearMap.adjoint A (e i)) x) 2
    _ = hsNormSq A * ‖x‖^2 := by
      rw [← Finset.sum_mul, ← hsNormSq_eq_sum e, hsNormSq_adjoint]

lemma opNorm_sq_le_hsNormSq (A : Module.End ℂ V) :
    ‖LinearMap.toContinuousLinearMap A‖^2 ≤ hsNormSq A := by
  have h : ‖LinearMap.toContinuousLinearMap A‖ ≤ Real.sqrt (hsNormSq A) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (hsNormSq_nonneg A)]
    exact norm_apply_sq_le_hsNormSq A x
  simpa only [Real.sq_sqrt (hsNormSq_nonneg A)] using
    pow_le_pow_left₀ (norm_nonneg _) h 2

end
end PartialPermutation

end OAI
end

-- Main.lean:5-56
section
namespace OAI

namespace PartialPermutation
noncomputable section
open scoped Classical

theorem complementaryCosets_finite : ComplementaryCosetsFiniteStatement := by
  intro X _ _ b hb M hnonempty hdis _ V _ _ _ ρ hirr hρ f B u hf hm hu hcap
  let := hirr
  have hB : 0 ≤ B := by
    let i : Fin b := ⟨0,hb⟩
    have hp : (0:ℝ) < (blockSubgroup (M i)).index := by
      exact_mod_cast Nat.pos_of_ne_zero (blockSubgroup (M i)).index_ne_zero_of_finite
    have hz : 0 ≤ B / (blockSubgroup (M i)).index :=
      (Finset.sum_nonneg (fun (g : blockSubgroup (M i)) _ => hf (1*g))).trans (hcap i 1)
    simpa only [div_mul_cancel₀ B hp.ne'] using mul_nonneg hz hp.le
  have hsum : (∑ i, symmetricInverseDegreeSum (Fintype.card (M i)) u) ≤
      (b:ℝ)*symmetricDegreeConstant u := by
    calc
      _ ≤ ∑ _i : Fin b, symmetricDegreeConstant u := by
        apply Finset.sum_le_sum
        intro i _
        let : Nonempty (M i) := (hnonempty i).to_subtype
        exact symmetricInverseDegreeSum_le_constant (by exact Fintype.card_pos) hu
      _ = _ := by simp
  have hs : 0 ≤ ∑ i, symmetricInverseDegreeSum (Fintype.card (M i)) u := by
    exact Finset.sum_nonneg (fun _ _ => inverseDegreeSum_nonneg _ _)
  have hR : 0 ≤ (Module.finrank ℂ V : ℝ)^(-1+(u+2)/(b:ℝ)) := Real.rpow_nonneg (by positivity) _
  have hcoef : B * mass f * (Module.finrank ℂ V:ℝ)^(-1+(u+2)/(b:ℝ)) ≤
      B * (Module.finrank ℂ V:ℝ)^(-1+(u+2)/(b:ℝ)) := by
    calc
      _ ≤ B * 1 * (Module.finrank ℂ V:ℝ)^(-1+(u+2)/(b:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hB) hR
      _ = _ := by ring
  have hHS : hsNormSq (complexFourier ρ (fun g => f g)) ≤
      b * B * symmetricDegreeConstant u * (Module.finrank ℂ V:ℝ)^(-1+(u+2)/(b:ℝ)) := by
    calc
      _ ≤ _ := by
        have h := inverse_degree_sum_transfer ρ (fun i => blockSubgroup (M i)) hb hρ
          (fun i j hij g hg k hk => blockSubgroup_commute (hdis hij) hg hk) f B u hf hu hcap
        rw [inverseDegreeSum_block_sum M u] at h
        exact h
      _ ≤ (B * (Module.finrank ℂ V:ℝ)^(-1+(u+2)/(b:ℝ))) *
          ((b:ℝ)*symmetricDegreeConstant u) :=
        mul_le_mul hcoef hsum hs (mul_nonneg hB hR)
      _ = _ := by ring
  exact ⟨hHS,(opNorm_sq_le_hsNormSq _).trans hHS⟩

end
end PartialPermutation

end OAI
end
