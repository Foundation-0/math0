import Erdos1073Partial

open Finset Nat

namespace Erdos1073

/-- Exponential moment of the length of the list of prime factors,
including multiplicities, over any finite subset of the indicated semigroup. -/
theorem moment (s t : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (ht : ∀ m ∈ t, m ∈ Nat.factoredNumbers s) :
    (∑ m ∈ t, (3/2 : ℝ)^(Nat.primeFactorsList m).length / m)
      ≤ Real.exp (6 * ∑ p ∈ s, (1:ℝ)/p) := by
  let f : ℕ →* ℝ :=
    { toFun := fun m => (3/2 : ℝ)^(Nat.primeFactorsList m).length / m
      map_one' := by simp
      map_mul' := by
        intro a b
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append,
          pow_add, Nat.cast_mul]
        ring }
  have f0 (m : ℕ) : 0 ≤ f m := by
    change 0 ≤ (3/2 : ℝ)^(Nat.primeFactorsList m).length / m
    positivity
  have fp {p : ℕ} (hp : p.Prime) : f p = (3/2 : ℝ) / p := by
    change (3/2 : ℝ)^(Nat.primeFactorsList p).length / p = _
    simp [Nat.primeFactorsList_prime hp]
  have fmax {p : ℕ} (hp : p.Prime) : f p ≤ 3/4 := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [fp hp, div_le_iff₀ (by linarith : (0 : ℝ) < p)]
    linarith
  have f1 {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (f0 p)]
    linarith [fmax hp]
  have E := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) f1 s).2
  rw [Finset.filter_true_of_mem hs] at E
  let e : ↥t ↪ Nat.factoredNumbers s :=
    { toFun := fun m => ⟨m.val, ht m.val m.property⟩
      inj' := by
        intro a b hab
        exact Subtype.ext (congrArg (fun m : Nat.factoredNumbers s => m.val) hab) }
  calc
    _ = ∑ m ∈ t.attach.map e, f m.val := by
      rw [Finset.sum_map]
      exact (Finset.sum_attach t f).symm
    _ ≤ ∑' m : Nat.factoredNumbers s, f m.val :=
      E.summable.sum_le_tsum _ (fun m _ => f0 m.val)
    _ = ∏ p ∈ s, (1 - f p)⁻¹ := E.tsum_eq
    _ ≤ ∏ p ∈ s, Real.exp (6 * ((1:ℝ)/p)) := by
      refine Finset.prod_le_prod (fun p hp =>
        inv_nonneg.mpr (by linarith [fmax (hs p hp)])) ?_
      intro p hp
      have hmax := fmax (hs p hp)
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - f p)]
      have he : 6 * ((1:ℝ)/p) = 4 * f p := by rw [fp (hs p hp)]; ring
      rw [he]
      nlinarith [mul_nonneg (f0 p) (sub_nonneg.mpr hmax)]
    _ = _ := by rw [Finset.mul_sum, Real.exp_sum]

#print axioms moment

end Erdos1073
