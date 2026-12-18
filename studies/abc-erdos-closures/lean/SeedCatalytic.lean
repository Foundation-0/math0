import New.Seed.Main

/-! A closed inequality with exact side constraints and a common-catalyst
obstruction for the two alternative routings of a square. -/
open NumberField Real
namespace Tensor
open TensorClass

theorem tight_catalytic_iff {K P : Type} [ValuedSeminormedRing K]
    {U D : AddSubmonoid (TensorClass K P × ℝ)} (given : D ≤ U)
    (finite : ∀ a : TensorClass K P, ∃ x, (a, x) ≼ U)
    (a : TensorClass K P) (x : ℝ) :
    (∀ F : Functional K P, U ≤ F.logBounds →
      (∀ e ∈ D, F e.1 = exp e.2) → F a ≤ exp x) ↔
    ∀ η : ℝ, 0 < η → ∃ e ∈ D, (a, x + η) + e ≼ U := by
  constructor
  · intro h η hη
    exact exists_add_rel_of_forall_lt finite given fun F obeys tight =>
      (h F obeys tight).trans_lt (exp_lt_exp.mpr (by simpa using hη))
  · intro h F obeys tight
    refine le_of_forall_lt_exp (exp_nonneg x) fun y hy => ?_
    have hxy : x < y := exp_lt_exp.mp hy
    obtain ⟨e, he, rel⟩ := h (y - x) (sub_pos.mpr hxy)
    have b := F.isAsympMonotone.le_exp rel (fun _ hu => obeys hu)
    change F (a + e.1) ≤ exp (x + (y - x) + e.2) at b
    rw [F.apply_add, tight e he, add_sub_cancel, exp_add] at b
    exact le_of_mul_le_mul_right b (exp_pos _)

variable (K : Type) [Field K] [NumberField K]
abbrev diagonalPair : TensorClass (𝓞 K) (Fin 4) := wire _ 0 2 Bool + wire _ 1 3 Bool
abbrev horizontalPair : TensorClass (𝓞 K) (Fin 4) := wire _ 0 1 Bool + wire _ 2 3 Bool
abbrev verticalPair : TensorClass (𝓞 K) (Fin 4) := wire _ 0 3 Bool + wire _ 1 2 Bool

/-- One witness excludes both alternatives at every positive power, even
with a common catalyst of positive value on this witness. -/
theorem catalytic_square_obstruction :
    ∃ F : Functional (𝓞 K) (Fin 4), ∀ n : ℕ, 0 < n →
    ∀ c : TensorClass (𝓞 K) (Fin 4), 0 < F c →
    ¬ (n • diagonalPair K + c, 0) ≼
      {(n • horizontalPair K + c, 0), (n • verticalPair K + c, 0)} := by
  obtain ⟨F, h⟩ := PlaneNet.hasNonTreeFunctional K
  have corner (a b i j : Fin 4) (hij : F.dist a b + F.dist i j < F.dist 0 2 + F.dist 1 3) :
      F (wire _ a b Bool + wire _ i j Bool) < F (diagonalPair K) := by
    simp only [diagonalPair, F.apply_add, F.apply_wire, Fintype.card_bool, Nat.cast_ofNat,
      ← exp_add, ← add_mul, exp_lt_exp]
    exact mul_lt_mul_of_pos_right hij (log_pos (by norm_num))
  have h1 : F (horizontalPair K) < F (diagonalPair K) := corner _ _ _ _ (max_lt_iff.mp h).1
  have h2 : F (verticalPair K) < F (diagonalPair K) := corner _ _ _ _ (max_lt_iff.mp h).2
  refine ⟨F, ?_⟩
  intro n hn c hc rel
  have raise (a : TensorClass (𝓞 K) (Fin 4)) (ha : F a < F (diagonalPair K)) :
      F (n • a + c) < F (n • diagonalPair K + c) := by
    rw [F.apply_add, F.apply_add, F.apply_nsmul, F.apply_nsmul]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ha (F.nonneg a) hn.ne') hc
  let t := max (F (n • horizontalPair K + c)) (F (n • verticalPair K + c))
  have ht : 0 ≤ t := le_trans (F.nonneg _) (le_max_left _ _)
  have upper : F (n • diagonalPair K + c) ≤ t := by
    simpa only [exp_zero, mul_one] using F.isAsympMonotone.le_mul_exp rel ht (by
      rintro q (rfl | hq)
      · simpa only [exp_zero, mul_one] using (le_max_left (F (n • horizontalPair K + c)) (F (n • verticalPair K + c)))
      · rw [Set.mem_singleton_iff] at hq
        subst q
        simpa only [exp_zero, mul_one] using (le_max_right (F (n • horizontalPair K + c)) (F (n • verticalPair K + c))))
  exact (max_lt (raise _ h1) (raise _ h2)).not_ge upper

end Tensor
#print axioms Tensor.tight_catalytic_iff
#print axioms Tensor.catalytic_square_obstruction
