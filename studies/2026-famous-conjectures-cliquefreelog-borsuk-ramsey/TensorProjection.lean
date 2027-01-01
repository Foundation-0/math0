import EuclideanPairs

/- A simultaneous bilinear descent to the field of coordinates. Expand
   the second argument in a basis and apply a fixed linear retraction
   to each product with the first argument. -/
namespace OAI.EuclideanRamsey
open scoped TensorProduct
noncomputable section

variable {s d : ℕ} (a : Fin s → Space d)

theorem tensor_projection :
    ∃ (π : ℝ →ₗ[Coeff a] Coeff a) (B : ℝ → ℝ → TensorRing a),
      π 1 = 1 ∧ (∀ x y, multiply a (B x y) = π (x*y)) ∧
      (∀ x y z, B (x+y) z = B x z + B y z) ∧
      (∀ x y z, B x (y+z) = B x y + B x z) ∧
      ∀ (c e : Coeff a) (x y : ℝ),
        B (c.val * x) (e.val * y) =
          (c ⊗ₜ[ℚ] (1 : Coeff a)) * B x y * ((1 : Coeff a) ⊗ₜ[ℚ] e) := by
  classical
  obtain ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one (Coeff a) (one_ne_zero : (1 : ℝ) ≠ 0)
  let b := Module.Free.chooseBasis (Coeff a) ℝ
  let B (x y : ℝ) := (b.repr y).sum fun i t => π (x * b i) ⊗ₜ[ℚ] t
  refine ⟨π, B, hπ, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h := b.linearCombination_repr y
    rw [Finsupp.linearCombination_apply] at h
    unfold B
    rw [map_finsuppSum, ← h] -- rewrite only the product on the right below
    conv_lhs => rw [h]
    rw [Finsupp.mul_sum, map_finsuppSum]
    apply Finsupp.sum_congr
    intro i _
    rw [multiply, Algebra.TensorProduct.lmul'_apply_tmul, mul_smul_comm, map_smul, smul_eq_mul,
      mul_comm]
  · intro x y z
    simp only [B, add_mul, map_add, TensorProduct.add_tmul, Finsupp.sum_add]
  · intro x y z
    unfold B
    rw [map_add, Finsupp.sum_add_index' (by simp) (by simp [TensorProduct.tmul_add])]
  · intro c e x y
    change B (c • x) (e • y) = _
    unfold B
    rw [map_smul, Finsupp.sum_smul_index (by simp), Finsupp.mul_sum, Finsupp.sum_mul]
    apply Finsupp.sum_congr
    intro i _
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm e]

/-- Evaluate a row at a point in both tensor factors. -/
theorem project_row (B : ℝ → ℝ → TensorRing a)
    (hl : ∀ x y z, B (x+y) z = B x z + B y z)
    (hr : ∀ x y z, B x (y+z) = B x y + B x z)
    (hm : ∀ (c e : Coeff a) (x y : ℝ), B (c.val*x) (e.val*y) =
        (c ⊗ₜ[ℚ] (1 : Coeff a)) * B x y * ((1 : Coeff a) ⊗ₜ[ℚ] e))
    (p : Option (Fin d) → Coeff a) (v : Option (Fin d) → ℝ) :
    (∑ i, ∑ j, (p i ⊗ₜ[ℚ] (1 : Coeff a)) * B (v i) (v j) *
        ((1 : Coeff a) ⊗ₜ[ℚ] p j)) =
      B (∑ i, (p i).val * v i) (∑ j, (p j).val * v j) := by
  let L (z : ℝ) : ℝ →+ TensorRing a :=
    ⟨⟨fun x => B x z, by simpa using (hl 0 0 z).symm⟩, fun x y => hl x y z⟩
  let R (x : ℝ) : ℝ →+ TensorRing a :=
    ⟨⟨fun y => B x y, by simpa using (hr x 0 0).symm⟩, hr x⟩
  simp_rw [← hm]
  let f (i : Option (Fin d)) := (p i).val * v i
  change _ = L (∑ i, f i) (∑ i, f i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (map_sum (R (f i)) f Finset.univ).symm

end
end OAI.EuclideanRamsey
