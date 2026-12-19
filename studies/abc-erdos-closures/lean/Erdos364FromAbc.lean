import Wave4ABC
/-!
Erdős problem 364: finiteness of triples of consecutive powerful numbers,
conditional on the ABC conjecture. Statement style adapted from
google-deepmind/formal-conjectures, ErdosProblems/364.lean.
Copyright 2026 The Formal Conjectures Authors, Apache-2.0.
-/
open UniqueFactorizationMonoid Wave4

namespace Erdos364

/-- A natural number is powerful (`2`-full) if every prime factor `p` satisfies `p^2 ∣ n`.
Mirrors `Nat.Powerful` (= `Nat.Full 2`) of formal-conjectures. -/
def Powerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ 2 ∣ n

lemma not_powerful_two : ¬ Powerful 2 := by
  intro h
  have h4 : 2 ^ 2 ∣ 2 := h 2 (by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_rfl, by norm_num⟩)
  norm_num at h4

/-- For powerful `k ≠ 0` the radical squared still divides `k`. -/
lemma powerful_rad_sq_dvd {k : ℕ} (hk : Powerful k) (hk0 : k ≠ 0) : radical k ^ 2 ∣ k := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Nat.radical_pos k).ne') hk0]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpm : p ∣ radical k
    · rw [Nat.factorization_eq_one_of_squarefree squarefree_radical hp hpm, mul_one]
      have hmem : p ∈ k.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpm.trans radical_dvd_self, hk0⟩
      exact (hp.pow_dvd_iff_le_factorization hk0).mp (hk p hmem)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm, mul_zero]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, mul_zero]
    exact Nat.zero_le _

/-- ABC bounds the middle element of any powerful triple, so only finitely many
exist. Proof: with `a = n(n+2)`, `b = 1`, `c = (n+1)^2` we have `a + b = c` and
`rad(a*c)² ≤ n(n+1)(n+2) ≤ (n+2)³` by powerfulness, so `gap` with `δ = 1/8` gives
`(n+1)² ≤ K·rad(a*c)·(n+1)^(1/4)`; raising to the fourth power and using
`rad(a*c)⁴ ≤ (2(n+1))⁶` yields `n+1 ≤ 64·K⁴`. -/
theorem erdos_364.variants.finite_of_abc (habc : FCAbc) :
    {n : ℕ | Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)}.Finite := by
  obtain ⟨K, hK, hgap⟩ := gap habc (by norm_num : (0 : ℝ) < 1 / 8)
  have hK0 : 0 < K := by linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (64 * K ^ 4)
  refine (Set.finite_Iio (M + 1)).subset ?_
  intro n hn
  rw [Set.mem_ofPred_eq] at hn
  obtain ⟨hn0, hn1, hn2⟩ := hn
  rw [Set.mem_Iio]
  have hn1' : 1 ≤ n := by
    by_contra! hlt
    have hnz : n = 0 := by omega
    subst n
    exact not_powerful_two hn2
  set a := n * (n + 2) with ha_def
  set c := (n + 1) ^ 2 with hc_def
  have ha_pos : 0 < a := by rw [ha_def]; positivity
  have hsum : a + 1 = c := by rw [ha_def, hc_def]; ring
  have h := hgap a 1 c ha_pos (by norm_num) hsum
  have hx_pos : 0 < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
  have hc_real : (c : ℝ) = ((n + 1 : ℕ) : ℝ) ^ 2 := by simp [hc_def]
  have hpow : ((c : ℕ) : ℝ) ^ (1 / 8 : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hc_real, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2, Nat.cast_ofNat,
      ← Real.rpow_mul (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) (2 : ℝ) (1 / 8 : ℝ),
      show (2 : ℝ) * (1 / 8 : ℝ) = (1 / 4 : ℝ) by ring]
  rw [hpow, hc_real] at h
  have hmain : ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      K * ((radical (a * c) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    simpa [Nat.cast_one, mul_one] using h
  have hpow4 (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    rw [← Real.rpow_mul_natCast hx, show (1 / 4 : ℝ) * ↑(4 : ℕ) = 1 by norm_num, Real.rpow_one]
  have h8 : ((n + 1 : ℕ) : ℝ) ^ 8 ≤
      K ^ 4 * ((radical (a * c) : ℕ) : ℝ) ^ 4 * ((n + 1 : ℕ) : ℝ) := by
    calc
      ((n + 1 : ℕ) : ℝ) ^ 8 = (((n + 1 : ℕ) : ℝ) ^ 2) ^ 4 := by ring
      _ ≤ (K * ((radical (a * c) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hmain 4
      _ = K ^ 4 * ((radical (a * c) : ℕ) : ℝ) ^ 4 * (((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
      _ = K ^ 4 * ((radical (a * c) : ℕ) : ℝ) ^ 4 * ((n + 1 : ℕ) : ℝ) := by
        rw [hpow4 _ (by positivity)]
  have hdvd : radical (a * c) ∣ radical n * radical (n + 1) * radical (n + 2) := by
    rw [ha_def, hc_def]
    refine (radical_mul_dvd (a := n * (n + 2)) (b := (n + 1) ^ 2)).trans ?_
    refine (mul_dvd_mul radical_mul_dvd radical_pow_dvd).trans ?_
    rw [show radical n * radical (n + 2) * radical (n + 1) =
      radical n * radical (n + 1) * radical (n + 2) by ring]
  have hRnat : radical (a * c) ≤ radical n * radical (n + 1) * radical (n + 2) :=
    Nat.le_of_dvd (by positivity) hdvd
  have hsq : radical (a * c) ^ 2 ≤ (n + 2) ^ 3 := by
    calc
      radical (a * c) ^ 2 ≤ (radical n * radical (n + 1) * radical (n + 2)) ^ 2 :=
        Nat.pow_le_pow_left hRnat 2
      _ = radical n ^ 2 * radical (n + 1) ^ 2 * radical (n + 2) ^ 2 := by ring
      _ ≤ n * (n + 1) * (n + 2) := by
        have h0 : radical n ^ 2 ≤ n :=
          Nat.le_of_dvd (by omega) (powerful_rad_sq_dvd hn0 (by omega))
        have h1 : radical (n + 1) ^ 2 ≤ n + 1 :=
          Nat.le_of_dvd (by omega) (powerful_rad_sq_dvd hn1 (by omega))
        have h2 : radical (n + 2) ^ 2 ≤ n + 2 :=
          Nat.le_of_dvd (by omega) (powerful_rad_sq_dvd hn2 (by omega))
        exact Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
      _ ≤ (n + 2) ^ 3 := by
        rw [show (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (le_refl _)
  have hR2 : (((radical (a * c) : ℕ) : ℝ)) ^ 2 ≤ (((n + 2 : ℕ) : ℝ)) ^ 3 := by
    exact_mod_cast hsq
  have hyx : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n + 2 ≤ 2 * (n + 1) by omega)
  have hR4le : ((radical (a * c) : ℕ) : ℝ) ^ 4 ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 6 := by
    calc
      ((radical (a * c) : ℕ) : ℝ) ^ 4 = (((radical (a * c) : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ ((((n + 2 : ℕ) : ℝ)) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hR2 2
      _ = (((n + 2 : ℕ) : ℝ)) ^ 6 := by ring
      _ ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 6 := pow_le_pow_left₀ (by positivity) hyx 6
  have hfinal : ((n + 1 : ℕ) : ℝ) ≤ 64 * K ^ 4 := by
    have hcomb : ((n + 1 : ℕ) : ℝ) ^ 8 ≤ (64 * K ^ 4) * ((n + 1 : ℕ) : ℝ) ^ 7 := by
      calc
        ((n + 1 : ℕ) : ℝ) ^ 8 ≤ K ^ 4 * ((radical (a * c) : ℕ) : ℝ) ^ 4 * ((n + 1 : ℕ) : ℝ) := h8
        _ ≤ K ^ 4 * (2 * ((n + 1 : ℕ) : ℝ)) ^ 6 * ((n + 1 : ℕ) : ℝ) := by gcongr
        _ = (64 * K ^ 4) * ((n + 1 : ℕ) : ℝ) ^ 7 := by ring
    have h7pos : 0 < ((n + 1 : ℕ) : ℝ) ^ 7 := pow_pos hx_pos 7
    apply le_of_mul_le_mul_right ?_ h7pos
    calc
      ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 7 = ((n + 1 : ℕ) : ℝ) ^ 8 := by ring
      _ ≤ (64 * K ^ 4) * ((n + 1 : ℕ) : ℝ) ^ 7 := hcomb
  have hn_le : (n : ℝ) ≤ (M : ℝ) := by
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
    linarith
  have hnM : n ≤ M := by exact_mod_cast hn_le
  omega

end Erdos364
