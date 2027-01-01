/- Definitions from openai/math, ComparatorChallenges/EuclideanRamsey.lean:1-40.
   Independent two-point proof, uncompiled_source for the target version. -/
import Mathlib

namespace OAI

noncomputable section
open scoped TensorProduct
namespace EuclideanRamsey

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Congruent {s d D : ℕ} (a : Fin s → Space d) (b : Fin s → Space D) : Prop :=
  ∀ i j, dist (b i) (b j) = dist (a i) (a j)

def Ramsey {s d : ℕ} (a : Fin s → Space d) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
    ∀ c : Space D → Fin r, ∃ b : Fin s → Space D,
      Congruent a b ∧ ∃ k : Fin r, ∀ i, c (b i) = k

def coordinateField {s d : ℕ} (a : Fin s → Space d) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ (Set.range (fun ij : Fin s × Fin d => a ij.1 ij.2))

abbrev Coeff {s d : ℕ} (a : Fin s → Space d) := ↥(coordinateField a)
abbrev TensorRing {s d : ℕ} (a : Fin s → Space d) := Coeff a ⊗[ℚ] Coeff a

def coordinate {s d : ℕ} (a : Fin s → Space d) (i : Fin s) (j : Fin d) : Coeff a :=
  ⟨a i j, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (i, j))⟩

def augmented {s d : ℕ} (a : Fin s → Space d) (i : Fin s) : Option (Fin d) → Coeff a
  | none => 1
  | some j => coordinate a i j

def multiply {s d : ℕ} (a : Fin s → Space d) : TensorRing a →ₐ[ℚ] Coeff a :=
  Algebra.TensorProduct.lmul' ℚ

def FieldCriterion {s d : ℕ} (a : Fin s → Space d) : Prop :=
  ∃ P : Matrix (Option (Fin d)) (Option (Fin d)) (TensorRing a),
    (∀ i : Fin s, ∑ α, ∑ β,
      ((augmented a i α) ⊗ₜ[ℚ] (1 : Coeff a)) * P α β *
      ((1 : Coeff a) ⊗ₜ[ℚ] (augmented a i β)) = 0) ∧
    (∀ α β : Fin d, multiply a (P (some α) (some β)) = if α = β then 1 else 0)

private theorem pair_matrix {d : ℕ} {R : Type} [CommRing R]
    (L U : Fin 2 → Option (Fin d) → R)
    (hl : ∀ i, L i none = 1) (hu : ∀ i, U i none = 1) :
    ∃ P : Matrix (Option (Fin d)) (Option (Fin d)) R,
      (∀ i, ∑ j, ∑ k, L i j * P j k * U i k = 0) ∧
      ∀ j k, P (some j) (some k) = if j = k then 1 else 0 := by
  let P : Matrix (Option (Fin d)) (Option (Fin d)) R := fun α β =>
    match α, β with
    | none, none => ∑ j, L 0 (some j) * U 1 (some j)
    | none, some j => -L 0 (some j)
    | some j, none => -U 1 (some j)
    | some j, some k => if j = k then 1 else 0
  refine ⟨P, ?_, fun _ _ => rfl⟩
  intro i
  simp only [Fintype.sum_option, P, hl, hu, ite_mul, mul_ite, mul_zero,
    zero_mul, mul_one, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_add_distrib, neg_mul, mul_neg, Finset.sum_neg_distrib]
  fin_cases i <;> dsimp <;> abel

/-- Each term factors by subtracting the left and right endpoints. -/
theorem pair_field {d : ℕ} (a : Fin 2 → Space d) : FieldCriterion a := by
  obtain ⟨P, he, hd⟩ := pair_matrix
    (fun i j => augmented a i j ⊗ₜ[ℚ] (1 : Coeff a))
    (fun i j => (1 : Coeff a) ⊗ₜ[ℚ] augmented a i j)
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨P, he, ?_⟩
  intro j k
  rw [hd]
  split
  · change multiply a ((1 : Coeff a) ⊗ₜ[ℚ] (1 : Coeff a)) = 1
    simp [multiply]
  · exact map_zero (multiply a)

theorem pair_ramsey {d : ℕ} (a : Fin 2 → Space d) : Ramsey a := by
  intro r _
  refine ⟨r+1, by omega, ?_⟩
  intro c
  let l : ℝ := dist (a 0) (a 1)
  let t := Real.sqrt (l ^ 2 / 2)
  let v : Fin (r+1) → Space (r+1) := fun i => EuclideanSpace.single i t
  obtain ⟨i,j,hij,hc⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (v i)) (by simp)
  have hdist : dist (v i) (v j) = dist (a 0) (a 1) := by
    have hs : dist (v i) (v j) ^ 2 = l ^ 2 := by
      have ht : t ^ 2 = l ^ 2 / 2 := Real.sq_sqrt (by positivity)
      rw [dist_eq_norm, norm_sub_sq_real]
      simp [v, EuclideanSpace.inner_single_left, hij, Real.norm_eq_abs, sq_abs]
      linarith
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hs
  refine ⟨![v i, v j], ?_, c (v i), ?_⟩
  · intro b e
    fin_cases b <;> fin_cases e <;> simp [hdist, dist_comm (v j) (v i), dist_comm (a 1) (a 0)]
  · intro b
    fin_cases b <;> simp [hc]

theorem classification_pairs {d : ℕ} (a : Fin 2 → Space d) :
    Ramsey a ↔ FieldCriterion a := by
  exact ⟨fun _ => pair_field a, fun _ => pair_ramsey a⟩

end EuclideanRamsey
end
end OAI
