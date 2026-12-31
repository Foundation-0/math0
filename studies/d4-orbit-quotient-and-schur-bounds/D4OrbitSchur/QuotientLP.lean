import Mathlib

/-!
# Reynolds averaging preserves feasibility and objective of an invariant linear program
-/

namespace D4OrbitSchur

open Matrix

section Reynolds

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]

/-- The Reynolds average `x̄ = |G|⁻¹ ∑ g, ρ g x`. -/
noncomputable def reynoldsAvg (ρ : Representation ℝ G V) (x : V) : V :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g, ρ g x

theorem card_ne_zero' : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- The average is `G`-invariant. -/
theorem reynoldsAvg_invariant (ρ : Representation ℝ G V) (x : V) (h : G) :
    ρ h (reynoldsAvg ρ x) = reynoldsAvg ρ x := by
  unfold reynoldsAvg
  rw [map_smul, map_sum]
  congr 1
  simp only [← mul_apply_eq_comp, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => rfl

/-- Invariant vectors are fixed by averaging, so averaging projects onto the invariants. -/
theorem reynoldsAvg_of_invariant (ρ : Representation ℝ G V) (x : V) (hx : ∀ g, ρ g x = x) :
    reynoldsAvg ρ x = x := by
  unfold reynoldsAvg
  simp only [hx, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ card_ne_zero', one_smul]

/-- An invariant convex set is closed under Reynolds averaging. -/
theorem reynoldsAvg_mem_of_convex (ρ : Representation ℝ G V) {P : Set V} (hP : Convex ℝ P)
    (hinv : ∀ g, ∀ x ∈ P, ρ g x ∈ P) {x : V} (hx : x ∈ P) : reynoldsAvg ρ x ∈ P := by
  unfold reynoldsAvg
  rw [Finset.smul_sum]
  refine hP.sum_mem (fun _ _ => by positivity) ?_ fun g _ => hinv g x hx
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ card_ne_zero']

/-- An invariant linear functional is unchanged by averaging. -/
theorem objective_reynoldsAvg (ρ : Representation ℝ G V) (c : V →ₗ[ℝ] ℝ)
    (hc : ∀ g x, c (ρ g x) = c x) (x : V) : c (reynoldsAvg ρ x) = c x := by
  unfold reynoldsAvg
  rw [map_smul, map_sum]
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ card_ne_zero', one_mul]

end Reynolds

section LP

variable {G n k : Type*} [Group G] [Fintype G] [Fintype n]

/-- The polyhedron `{x | A x ≤ b}`. -/
def polyhedron (A : Matrix k n ℝ) (b : k → ℝ) : Set (n → ℝ) := {x | A *ᵥ x ≤ b}

theorem convex_polyhedron (A : Matrix k n ℝ) (b : k → ℝ) : Convex ℝ (polyhedron A b) := by
  intro x hx y hy s t hs ht hst i
  have h1 := mul_le_mul_of_nonneg_left (hx i) hs
  have h2 := mul_le_mul_of_nonneg_left (hy i) ht
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc _ ≤ s * b i + t * b i := add_le_add h1 h2
    _ = b i := by rw [← add_mul, hst, one_mul]

variable (ρ : Representation ℝ G (n → ℝ)) (A : Matrix k n ℝ) (b : k → ℝ) (c : n → ℝ)

/-- **Quotient-LP preservation.** For a finite group acting linearly with `ρ g '' P = P` and
`c ⬝ᵥ ρ g x = c ⬝ᵥ x`, the Reynolds average of any feasible point is feasible, invariant, and has
the same objective value. -/
theorem lp_reynolds_preserves (hP : ∀ g, ρ g '' polyhedron A b = polyhedron A b)
    (hc : ∀ g x, c ⬝ᵥ ρ g x = c ⬝ᵥ x) {x : n → ℝ} (hx : A *ᵥ x ≤ b) :
    A *ᵥ reynoldsAvg ρ x ≤ b ∧ c ⬝ᵥ reynoldsAvg ρ x = c ⬝ᵥ x ∧
      ∀ g, ρ g (reynoldsAvg ρ x) = reynoldsAvg ρ x :=
  ⟨reynoldsAvg_mem_of_convex ρ (convex_polyhedron A b)
      (fun g _ hy => hP g ▸ Set.mem_image_of_mem _ hy) hx,
    objective_reynoldsAvg ρ (dotProductBilin ℝ ℝ c) hc x, reynoldsAvg_invariant ρ x⟩

/-- The attainable objective values on `P` and on `P ∩ V_inv` coincide. This includes infeasible
and unbounded programs, and suprema that are not attained. -/
theorem lp_values_eq (hP : ∀ g, ρ g '' polyhedron A b = polyhedron A b)
    (hc : ∀ g x, c ⬝ᵥ ρ g x = c ⬝ᵥ x) :
    (c ⬝ᵥ ·) '' polyhedron A b =
      (c ⬝ᵥ ·) '' (polyhedron A b ∩ {x | ∀ g, ρ g x = x}) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := lp_reynolds_preserves ρ A b c hP hc hx
    exact ⟨_, ⟨h1, h3⟩, h2⟩
  · exact Set.image_mono Set.inter_subset_left

/-- If `x` is optimal, its average is an optimal *invariant* point. -/
theorem lp_optimum_on_invariants (hP : ∀ g, ρ g '' polyhedron A b = polyhedron A b)
    (hc : ∀ g x, c ⬝ᵥ ρ g x = c ⬝ᵥ x) {x : n → ℝ}
    (hx : x ∈ polyhedron A b) (hopt : IsMaxOn (c ⬝ᵥ ·) (polyhedron A b) x) :
    reynoldsAvg ρ x ∈ polyhedron A b ∩ {x | ∀ g, ρ g x = x} ∧
      IsMaxOn (c ⬝ᵥ ·) (polyhedron A b) (reynoldsAvg ρ x) := by
  obtain ⟨h1, h2, h3⟩ := lp_reynolds_preserves ρ A b c hP hc hx
  refine ⟨⟨h1, h3⟩, fun y hy => ?_⟩
  change c ⬝ᵥ y ≤ c ⬝ᵥ reynoldsAvg ρ x
  rw [h2]
  exact hopt hy

end LP

end D4OrbitSchur
