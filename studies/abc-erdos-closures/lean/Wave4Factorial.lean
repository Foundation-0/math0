import Wave4ABC

open Filter UniqueFactorizationMonoid Nat
namespace Wave4

-- Adapted from the existing Erdos936FromAbc proof.
theorem radical_factorial_le (n : ℕ) : radical n.factorial ≤ 4 ^ n := by
  refine le_trans (le_of_eq ?_) (primorial_le_four_pow n)
  rw [Nat.radical_eq_prod_primeFactors, primorial]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
    fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, Nat.factorial_ne_zero _⟩⟩

/-- ABC bounds close numbers supported on primes up to n exponentially in its index. -/
lemma endpoints (habc : FCAbc) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a m n : ℕ, 0 < a → 0 < m → radical a ∣ radical (n !) →
      radical (a+m) ∣ radical (n !) →
      (↑(a+m : ℕ) : ℝ) ≤ (K * 16^n * m)^2 := by
  obtain ⟨K, hK, h⟩ := gap habc (by norm_num : (0:ℝ) < 1/2)
  have pk : 0 < K := by linarith
  refine ⟨K, hK, ?_⟩
  intro a m n ha hm da db
  have r : radical (a*(a+m)) ≤ 16^n := by
    have aux {x : ℕ} (d : radical x ∣ radical (n !)) : radical x ≤ 4^n :=
      (Nat.le_of_dvd (Nat.radical_pos _) d).trans
        (radical_factorial_le _)
    refine (Nat.le_of_dvd (mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd).trans ?_
    rw [show 16 = 4*4 by rfl, mul_pow]
    exact Nat.mul_le_mul (aux da) (aux db)
  have pc : (0:ℝ) < ↑(a+m : ℕ) := by positivity
  have u : (↑(a+m : ℕ):ℝ) ≤ K * 16^n * m * (↑(a+m : ℕ):ℝ)^(1/2:ℝ) := by
    apply (h _ _ _ ha hm rfl).trans
    gcongr; exact_mod_cast r
  apply le_of_mul_le_mul_right _ pc
  calc
    _ = (↑(a+m : ℕ) : ℝ)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ pc.le u 2
    _ = _ := by rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt pc.le]

lemma exp_lt_fact (A B : ℝ) : ∀ᶠ n : ℕ in atTop, A * B^n < n ! := by
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop B).const_mul A
  filter_upwards [lim.eventually_lt_const (show A * 0 < 1 by simp)] with n h
  rwa [← mul_div_assoc, div_lt_one (by exact_mod_cast Nat.factorial_pos n)] at h

end Wave4
