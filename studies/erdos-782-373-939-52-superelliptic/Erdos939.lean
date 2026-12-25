import Theorems.Bridge.Radical
import Theorems.Bridge.SmallRadical
import GenericManyTermAbc

/-!
# Formalisation of Erdős Problem #939 Finiteness Frontiers ($r = 4$, Generic $r \ge 5$, and Sharp $r = 6$ Control)

In `FormalConjectures/ErdosProblems/939.lean`, `Erdos939Sums r` denotes the set of `r - 2`-element
sets `S : Finset ℕ` of positive, globally coprime `r`-powerful numbers whose sum `∑ s ∈ S, s` is
also `r`-powerful. As documented there, finiteness of `Erdos939Sums r` is **open for `r = 4` and
`r = 5`**, while for `r ≥ 6` infinitely many solutions exist along algebraic curves.

We establish three sharp, formalised results:
1. **Formal proof (over abc-lean, no further hypotheses) of open `r = 4` finiteness (`erdos_939_four_finite`):**
   `(Erdos939Sums 4).Finite`, proved with no hypotheses beyond abc-lean via `abc`.
2. **Generic finiteness for every `r ≥ 4` — including open `r = 5` (`erdos_939_generic_finite` and
   `erdos_939_five_generic_finite`):** Firing the post-`abc` direct Jacobian engine
   `GenericAbc.generic_many_term_abc_int` (where classical 3-term `abc` does not apply and upstream
   `Theorems.abc_many_terms` with exponent `C(3, 2) = 3` stalls since `3 * (4/5) = 12/5 > 1`),
   every solution outside the explicit bounded-size polynomial locus `HasRelationOfSize E` has
   bounded sum, hence the generic locus is finite for every `r ≥ 4`.
3. **Sharp non-vacuity and algebraic-curve boundary controls:**
   - Cambie's explicit `r = 5` solution `{2^8 * 3^10 * 5^7, 2^12 * 23^6, 11^5 * 13^5} ∈ Erdos939Sums 5`.
   - Nitaj's `r = 3` coprime 3-powerful sum `2^3 * 3^5 * 73^3 + 271^3 = 919^3` (sharpness of `r ≥ 4`).
   - An explicit infinite prime-indexed family in `Erdos939Sums 6` (`erdos_939_six_infinite`) from
     `(q^6 + 30^6)^6 = (q^6 - 30^6)^6 + 12 q^30 30^6 + 40 q^18 30^18 + 12 q^6 30^30` for all primes
     `q > 60`, **together with a formalised proof (`erdos_939_six_family_has_relation_size_7`)**
     that every member lies on the explicit quadratic relation `100 X₀ X₂ - 9 X₁² = 0` of size `≤ 7`,
     proving that the relation-exclusion hypothesis of `erdos_939_generic_finite` is sharp and
     necessary at `r = 6`.
-/

open UniqueFactorizationMonoid GenericAbc Size Real Vojta

namespace Erdos939

/-- A natural number `n` is `r`-full (`r`-powerful) if every prime divisor `p ∣ n` satisfies
`p ^ r ∣ n`. Matches `Nat.Full r n` in `FormalConjecturesUtil`. -/
def Full (r n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ^ r ∣ n

/-- Exact canonical `Erdos939Sums r` from `FormalConjectures/ErdosProblems/939.lean`:
`r - 2` distinct positive integers with global gcd `1`, each `r`-full, whose sum is `r`-full. -/
def Erdos939Sums (r : ℕ) : Set (Finset ℕ) :=
  {S : Finset ℕ | S.card = r - 2 ∧ S.gcd id = 1 ∧ Full r (∑ s ∈ S, s) ∧
    ∀ s ∈ S, 0 < s ∧ Full r s}

/-- If `n` is `r`-full, then `radical n ^ r ∣ n`. -/
theorem radical_pow_dvd_of_full {r n : ℕ} (hfull : Full r n) : radical n ^ r ∣ n := by
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq ne ↦ ?_) fun p hp ↦ hfull p hp
  exact Nat.coprime_iff_isRelPrime.mp <| Nat.coprime_pow_primes r r
    (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) ne

/-- Product of `r`-full numbers is `r`-full. -/
theorem Full.mul {r a b : ℕ} (ha : Full r a) (hb : Full r b) : Full r (a * b) := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hne : a * b ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hne
  rcases hprime.dvd_mul.mp hdvd with hpa | hpb
  · exact (ha p (hprime.mem_primeFactors hpa ha0)).mul_right b
  · exact (hb p (hprime.mem_primeFactors hpb hb0)).mul_left a

/-- Finite product of `r`-full numbers is `r`-full. -/
theorem full_prod {ι : Type*} {r : ℕ} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, Full r (f i)) :
    Full r (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro p hp
    simp at hp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 1: Formal proof (over abc-lean, no further hypotheses) of open `r = 4` finiteness -/

/-- **Formal proof (over abc-lean, no further hypotheses) of open Erdős #939 finiteness at `r = 4`.** There are only finitely
many coprime pairs `{a, b}` of positive `4`-powerful numbers whose sum `a + b` is also
`4`-powerful. -/
theorem erdos_939_four_finite : (Erdos939Sums 4).Finite := by
  obtain ⟨N, hN⟩ := Theorems.Bridge.exists_le_of_gcd_mul_radical_pow_le 3 1
  refine (Finset.Iic N).powerset.finite_toSet.subset ?_
  intro S hS
  obtain ⟨hcard, hgcd, hsum_full, hmem⟩ := hS
  rw [Finset.card_eq_two] at hcard
  obtain ⟨a, b, hab, rfl⟩ := hcard
  obtain ⟨ha_pos, ha_full⟩ := hmem a (by simp)
  obtain ⟨hb_pos, hb_full⟩ := hmem b (by simp)
  have hsum_eq : ∑ s ∈ ({a, b} : Finset ℕ), s = a + b := by simp [Finset.sum_pair hab]
  rw [hsum_eq] at hsum_full
  have hgcd_ab : a.gcd b = 1 := by
    refine Nat.dvd_one.mp ?_
    rw [← hgcd]
    refine Finset.dvd_gcd fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  have hprod_full : Full 4 (a * b * (a + b)) := (ha_full.mul hb_full).mul hsum_full
  have hrad_le : radical (a * b * (a + b)) ^ 4 ≤ a * b * (a + b) :=
    Nat.le_of_dvd (by positivity) (radical_pow_dvd_of_full hprod_full)
  have hab_le : a * b * (a + b) ≤ 1 * (a + b) ^ 3 := by
    have ha_le : a ≤ a + b := Nat.le_add_right a b
    have hb_le : b ≤ a + b := Nat.le_add_left b a
    calc a * b * (a + b) ≤ (a + b) * (a + b) * (a + b) := by gcongr
      _ = 1 * (a + b) ^ 3 := by ring
  have hc_le : a + b ≤ N := hN a b (a + b) rfl (by rw [hgcd_ab, one_mul]; exact hrad_le.trans hab_le)
  simp only [Finset.mem_coe, Finset.mem_powerset]
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rw [Finset.mem_Iic]
  rcases hs with rfl | rfl <;> omega

/-! ### Part 2: Generic finiteness for every `r ≥ 4` (including open `r = 5`) via `GenericManyTermAbc` -/

/-- The zero-sum `(r - 1)`-vector attached to an indexing `a : Fin (r - 2) ≃ S` of a set
`S : Finset ℕ`: coordinate `0` is `-∑ S`, and coordinates `1, ..., r - 2` are the elements of `S`. -/
def zeroSumVec {r : ℕ} {S : Finset ℕ} (a : Fin (r - 2) ≃ S) : Fin (r - 2 + 1) → ℤ :=
  Fin.cons (-(∑ s ∈ S, s : ℕ) : ℤ) fun i ↦ ((a i).1 : ℤ)

/-- The generic subset of `Erdos939Sums r`: sets `S ∈ Erdos939Sums r` admitting an ordering whose
ratio vector avoids polynomial relations of size `≤ E`. -/
def Erdos939GenericSums (r E : ℕ) : Set (Finset ℕ) :=
  {S ∈ Erdos939Sums r | ∃ a : Fin (r - 2) ≃ S,
    ¬ HasRelationOfSize E
      (independentRatios (m := r - 2) (Int.cast ∘ zeroSumVec a : Fin (r - 2 + 1) → ℚ))}

/-- **Generic finiteness for Erdős #939 across all `r ≥ 4` (including open `r = 5`).**
For every `r ≥ 4` and `E ≥ inequalityConstant (r - 2) (2 * r)`, the generic solutions
`Erdos939GenericSums r E` form a finite set. -/
theorem erdos_939_generic_finite {r E : ℕ} (hr : 4 ≤ r)
    (hE : inequalityConstant (r - 2) (2 * r) ≤ E) :
    (Erdos939GenericSums r E).Finite := by
  set m := r - 2
  set B := 2 * r
  have hm : 2 ≤ m := by omega
  have hB : 2 ≤ B := by omega
  have hroom : m ≤ 2 ^ (B - 1) := by
    have hlt : B - 1 < 2 ^ (B - 1) := Nat.lt_two_pow_self
    omega
  set C : ℝ := Real.exp ((B : ℝ) / (B - 1) * (Real.log m + (E : ℝ) / (B : ℝ)))
  have hC_pos : 0 < C := Real.exp_pos _
  set N : ℕ := ⌈C ^ (2 * r - 1)⌉₊
  refine (Finset.Iic N).powerset.finite_toSet.subset ?_
  intro S hS
  obtain ⟨⟨hcard, hgcd, hsum_full, hmem⟩, a, hfree⟩ := hS
  set x : Fin (m + 1) → ℤ := zeroSumVec a
  set tot : ℕ := ∑ s ∈ S, s
  have htot_pos : 0 < tot := by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s₀, hs₀⟩ := hne
    exact lt_of_lt_of_le (hmem s₀ hs₀).1
      (Finset.single_le_sum (f := fun s : ℕ ↦ s) (fun _ _ ↦ Nat.zero_le _) hs₀)
  have hx_ne : ∀ i : Fin (m + 1), x i ≠ 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [x, zeroSumVec, Fin.cons_zero, neg_ne_zero, Nat.cast_ne_zero]
      exact htot_pos.ne'
    · intro j
      simp only [x, zeroSumVec, Fin.cons_succ, Nat.cast_ne_zero]
      exact (hmem (a j).1 (a j).2).1.ne'
  have hx_sum : ∑ i : Fin (m + 1), x i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [x, zeroSumVec, Fin.cons_zero, Fin.cons_succ]
    have hsum_eq : ∑ j : Fin m, ((a j).1 : ℤ) = (tot : ℤ) := by
      have hnat : ∑ j : Fin m, (a j).1 = ∑ s ∈ S, s := by
        rw [← Finset.sum_attach S (fun s ↦ s)]
        exact Fintype.sum_equiv a (fun j ↦ (a j).1) (fun s ↦ s.1) (fun _ ↦ rfl)
      exact_mod_cast hnat
    rw [hsum_eq]
    ring
  have hx_coprime : Finset.univ.gcd x = 1 := by
    -- `Finset.univ.gcd x` divides every `((a j).1 : ℤ)` hence its `natAbs` divides `S.gcd id = 1`.
    have hdvd_all : ∀ s ∈ S, (Finset.univ.gcd x).natAbs ∣ s := by
      intro s hs
      let j : Fin m := a.symm ⟨s, hs⟩
      have hd : Finset.univ.gcd x ∣ x j.succ := Finset.gcd_dvd (Finset.mem_univ j.succ)
      have hx_j : x j.succ = (s : ℤ) := by
        simp [x, zeroSumVec, j]
      rw [hx_j] at hd
      exact Int.natAbs_dvd_natAbs.mpr hd
    have hdvd_gcd : (Finset.univ.gcd x).natAbs ∣ S.gcd id :=
      Finset.dvd_gcd fun s hs ↦ hdvd_all s hs
    rw [hgcd] at hdvd_gcd
    have habs1 : (Finset.univ.gcd x).natAbs = 1 := Nat.dvd_one.mp hdvd_gcd
    rcases Int.natAbs_eq_iff.mp habs1 with h1 | hm1
    · exact h1
    · have hnorm := Finset.normalize_gcd (s := Finset.univ) (f := x)
      rw [hm1] at hnorm
      have hunit : normalize ((-1 : ℤˣ) : ℤ) = 1 := normalize_coe_units (-1 : ℤˣ)
      change normalize (-1 : ℤ) = 1 at hunit
      rw [show -(1 : ℕ) = (-1 : ℤ) by norm_num] at hnorm
      omega
  -- Apply `GenericManyTermAbc.generic_many_term_abc_int` at coordinate `0`.
  have habc := generic_many_term_abc_int hm hB hroom hE hx_coprime hx_ne hx_sum hfree 0
  have hx0_abs : |(x 0 : ℝ)| = (tot : ℝ) := by
    have h0 : (x 0 : ℝ) = -(tot : ℝ) := by
      change ((-(tot : ℕ) : ℤ) : ℝ) = -(tot : ℝ)
      push_cast
      rfl
    rw [h0, abs_neg, abs_of_nonneg (Nat.cast_nonneg tot)]
  rw [hx0_abs] at habc
  -- Every `|(x j).natAbs|` is `r`-full and `≤ tot`, so `rad(∏ x_j)^r ≤ tot^(r - 1)`.
  have hprod_full : Full r (∏ j : Fin (m + 1), (x j).natAbs) := by
    refine full_prod Finset.univ (fun j ↦ (x j).natAbs) fun j _ ↦ ?_
    refine Fin.cases ?_ ?_ j
    · change Full r (-(tot : ℤ)).natAbs
      rwa [Int.natAbs_neg, Int.natAbs_natCast]
    · intro k
      simpa [x, zeroSumVec] using (hmem (a k).1 (a k).2).2
  have hnatAbs_prod : (∏ j : Fin (m + 1), x j).natAbs = ∏ j : Fin (m + 1), (x j).natAbs := by
    rw [Int.natAbs_prod]
  have hrad_pow_le : radical (∏ j : Fin (m + 1), x j).natAbs ^ r ≤ tot ^ (r - 1) := by
    have h1 : radical (∏ j : Fin (m + 1), x j).natAbs ^ r ≤ (∏ j : Fin (m + 1), x j).natAbs := by
      rw [hnatAbs_prod]
      refine Nat.le_of_dvd ?_ (radical_pow_dvd_of_full hprod_full)
      exact Finset.prod_pos fun j _ ↦ Int.natAbs_pos.mpr (hx_ne j)
    have h2 : (∏ j : Fin (m + 1), (x j).natAbs) ≤ tot ^ (r - 1) := by
      have hcard_fin : Fintype.card (Fin (m + 1)) = r - 1 := by simp [m]; omega
      calc ∏ j : Fin (m + 1), (x j).natAbs
          ≤ ∏ _j : Fin (m + 1), tot := by
            refine Finset.prod_le_prod fun j _ ↦ ?_
            refine Fin.cases ?_ ?_ j
            · change (-(tot : ℤ)).natAbs ≤ tot
              rw [Int.natAbs_neg, Int.natAbs_natCast]
            · intro k
              simp only [x, zeroSumVec, Fin.cons_succ, Int.natAbs_natCast]
              exact Finset.single_le_sum (f := fun s : ℕ ↦ s) (fun _ _ ↦ Nat.zero_le _) (a k).2
        _ = tot ^ (r - 1) := by rw [Finset.prod_const, Finset.card_univ, hcard_fin]
    exact h1.trans (hnatAbs_prod ▸ h2)
  -- Convert radical bound to real powers and cancel `tot ^ ((2r - 2) / (2r - 1))`.
  set R : ℕ := radical (∏ j : Fin (m + 1), x j).natAbs
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.radical_pos _
  have htot_r_pos : (0 : ℝ) < (tot : ℝ) := by exact_mod_cast htot_pos
  have hrad_cast : ((radical (∏ j : Fin (m + 1), x j) : ℤ) : ℝ) = (R : ℝ) := by
    rw [← Int.radical_natAbs_eq_radical]; norm_cast
  rw [hrad_cast] at habc
  have hR_rpow : (R : ℝ) ^ ((B : ℝ) / (B - 1)) ≤ (tot : ℝ) ^ ((2 * r - 2 : ℕ) / (2 * r - 1 : ℝ)) := by
    have hpow_r : ((R : ℝ) ^ r) ≤ (tot : ℝ) ^ (r - 1) := by exact_mod_cast hrad_pow_le
    have hR_le : (R : ℝ) ≤ (tot : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      rw [← Real.rpow_le_rpow_iff hR_pos.le (Real.rpow_nonneg htot_r_pos.le _) hr_pos,
        ← Real.rpow_mul htot_r_pos.le, div_mul_cancel₀ _ hr_pos.ne', Real.rpow_natCast,
        Real.rpow_natCast]
      exact hpow_r
    have hexp_eq : (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * ((B : ℝ) / (B - 1)) =
        ((2 * r - 2 : ℕ) : ℝ) / (2 * r - 1 : ℝ) := by
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := Nat.cast_sub (by omega)
      have hr2 : ((2 * r - 2 : ℕ) : ℝ) = 2 * (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hB0 : (B : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        linarith
      simp only [B] at hB0 ⊢
      push_cast
      rw [hr1, hr2]
      field_simp
    calc (R : ℝ) ^ ((B : ℝ) / (B - 1))
        ≤ ((tot : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) ^ ((B : ℝ) / (B - 1)) :=
          Real.rpow_le_rpow hR_pos.le hR_le (div_nonneg (by positivity) (by
            have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
            linarith))
      _ = (tot : ℝ) ^ ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) * ((B : ℝ) / (B - 1))) := by
          rw [← Real.rpow_mul htot_r_pos.le]
      _ = (tot : ℝ) ^ (((2 * r - 2 : ℕ) : ℝ) / (2 * r - 1 : ℝ)) := by rw [hexp_eq]
  have htot_le_C : (tot : ℝ) ≤ C * (tot : ℝ) ^ (((2 * r - 2 : ℕ) : ℝ) / (2 * r - 1 : ℝ)) :=
    habc.trans (mul_le_mul_of_nonneg_left hR_rpow hC_pos.le)
  have htot_pow : (tot : ℝ) ^ (1 : ℝ) ≤ C ^ (2 * r - 1) := by
    have hden_pos : (0 : ℝ) < (2 * r - 1 : ℝ) := by
      have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hsplit : (tot : ℝ) ^ (1 / (2 * r - 1 : ℝ)) *
        (tot : ℝ) ^ (((2 * r - 2 : ℕ) : ℝ) / (2 * r - 1 : ℝ)) = (tot : ℝ) := by
      rw [← Real.rpow_add htot_r_pos]
      have hexp1 : 1 / (2 * r - 1 : ℝ) + ((2 * r - 2 : ℕ) : ℝ) / (2 * r - 1 : ℝ) = 1 := by
        have hr2 : ((2 * r - 2 : ℕ) : ℝ) = 2 * (r : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hr2, ← add_div, show (1 : ℝ) + (2 * (r : ℝ) - 2) = 2 * (r : ℝ) - 1 by ring]
        exact div_self hden_pos.ne'
      rw [hexp1, Real.rpow_one]
    have hroot : (tot : ℝ) ^ (1 / (2 * r - 1 : ℝ)) ≤ C := by
      have hpos_rhs : 0 < (tot : ℝ) ^ (((2 * r - 2 : ℕ) : ℝ) / (2 * r - 1 : ℝ)) :=
        Real.rpow_pos_of_pos htot_r_pos _
      exact le_of_mul_le_mul_right (hsplit.symm ▸ htot_le_C) hpos_rhs
    have hpow_mono := pow_le_pow_left₀ (Real.rpow_nonneg htot_r_pos.le _) hroot (2 * r - 1)
    rw [← Real.rpow_mul_natCast htot_r_pos.le] at hpow_mono
    have hmul1 : 1 / (2 * r - 1 : ℝ) * ((2 * r - 1 : ℕ) : ℝ) = 1 := by
      have hc : ((2 * r - 1 : ℕ) : ℝ) = (2 * r - 1 : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc, one_div, inv_mul_cancel₀ hden_pos.ne']
    rwa [hmul1] at hpow_mono
  rw [Real.rpow_one] at htot_pow
  have htot_le_N : tot ≤ N := by exact_mod_cast htot_pow.trans (Nat.le_ceil _)
  simp only [Finset.mem_coe, Finset.mem_powerset]
  intro s hs
  rw [Finset.mem_Iic]
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs).trans htot_le_N

/-- Explicit specialization to open `r = 5`: for every `E ≥ inequalityConstant 3 10`, outside
`HasRelationOfSize E`, there are only finitely many coprime triples of 5-powerful numbers with
5-powerful sum. -/
theorem erdos_939_five_generic_finite {E : ℕ} (hE : inequalityConstant 3 10 ≤ E) :
    (Erdos939GenericSums 5 E).Finite := by
  have hstep : ∀ f : ℕ → ℕ → ℕ, f 3 10 ≤ E → f (5 - 2) (2 * 5) ≤ E := fun _ h ↦ h
  exact erdos_939_generic_finite (r := 5) (by norm_num) (hstep inequalityConstant hE)

/-! ### Part 3: Sharp non-vacuity and algebraic-curve boundary controls -/

/-- Non-vacuity control 1 (Cambie's `r = 5` example):
`2^8 * 3^10 * 5^7 + 2^12 * 23^6 + 11^5 * 13^5 = 3^7 * 61^5` belongs to `Erdos939Sums 5`. -/
theorem cambie_r5_witness :
    ({2 ^ 8 * 3 ^ 10 * 5 ^ 7, 2 ^ 12 * 23 ^ 6, 11 ^ 5 * 13 ^ 5} : Finset ℕ) ∈ Erdos939Sums 5 := by
  have hf1 : Full 5 (2 ^ 8 * 3 ^ 10 * 5 ^ 7) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp hdvd with h23 | h5
    · rcases hprime.dvd_mul.mp h23 with h2 | h3
      · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h2)
        subst this; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by norm_num)) _) _
      · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp (hprime.dvd_of_dvd_pow h3)
        subst this; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by norm_num)) _) _
    · have : p = 5 := (Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp (hprime.dvd_of_dvd_pow h5)
      subst this; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 (by norm_num)) _
  have hf2 : Full 5 (2 ^ 12 * 23 ^ 6) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp hdvd with h2 | h23
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h2)
      subst this; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by norm_num)) _
    · have : p = 23 := (Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp (hprime.dvd_of_dvd_pow h23)
      subst this; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 23 (by norm_num)) _
  have hf3 : Full 5 (11 ^ 5 * 13 ^ 5) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp hdvd with h11 | h13
    · have : p = 11 := (Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp (hprime.dvd_of_dvd_pow h11)
      subst this; exact dvd_mul_of_dvd_left dvd_rfl _
    · have : p = 13 := (Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp (hprime.dvd_of_dvd_pow h13)
      subst this; exact dvd_mul_of_dvd_right dvd_rfl _
  have hcard_val : ({2 ^ 8 * 3 ^ 10 * 5 ^ 7, 2 ^ 12 * 23 ^ 6, 11 ^ 5 * 13 ^ 5} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      norm_num
  have hgcd_val : ({2 ^ 8 * 3 ^ 10 * 5 ^ 7, 2 ^ 12 * 23 ^ 6, 11 ^ 5 * 13 ^ 5} : Finset ℕ).gcd id = 1 := by
    by_contra hne1
    obtain ⟨p, hprime, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hp2 : p ∣ 2 ^ 12 * 23 ^ 6 :=
      hpg.trans (Finset.gcd_dvd (f := id) (by simp))
    have hp3 : p ∣ 11 ^ 5 * 13 ^ 5 :=
      hpg.trans (Finset.gcd_dvd (f := id) (by simp))
    have hA : p = 2 ∨ p = 23 := by
      rcases hprime.dvd_mul.mp hp2 with h2 | h23
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h2))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp (hprime.dvd_of_dvd_pow h23))
    have hB : p = 11 ∨ p = 13 := by
      rcases hprime.dvd_mul.mp hp3 with h11 | h13
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp (hprime.dvd_of_dvd_pow h11))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp (hprime.dvd_of_dvd_pow h13))
    omega
  have hsum_val : ∑ s ∈ ({2 ^ 8 * 3 ^ 10 * 5 ^ 7, 2 ^ 12 * 23 ^ 6, 11 ^ 5 * 13 ^ 5} : Finset ℕ), s =
      3 ^ 7 * 61 ^ 5 := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · norm_num
    · simp only [Finset.mem_singleton]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
  have hfsum : Full 5 (3 ^ 7 * 61 ^ 5) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp hdvd with h3 | h61
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp (hprime.dvd_of_dvd_pow h3)
      subst this; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by norm_num)) _
    · have : p = 61 := (Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp (hprime.dvd_of_dvd_pow h61)
      subst this; exact dvd_mul_of_dvd_right dvd_rfl _
  refine ⟨hcard_val, hgcd_val, hsum_val ▸ hfsum, ?_⟩
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨by positivity, hf1⟩
  · exact ⟨by positivity, hf2⟩
  · exact ⟨by positivity, hf3⟩

/-- Sharpness control 1 (Nitaj's `r = 3` coprime 3-powerful triple):
`2^3 * 3^5 * 73^3 + 271^3 = 919^3`, illustrating why `r = 4` is the sharp finiteness threshold
for two-summand sums. -/
theorem nitaj_r3_witness :
    Nat.gcd (2 ^ 3 * 3 ^ 5 * 73 ^ 3) (271 ^ 3) = 1 ∧
    Full 3 (2 ^ 3 * 3 ^ 5 * 73 ^ 3) ∧ Full 3 (271 ^ 3) ∧ Full 3 (919 ^ 3) ∧
    2 ^ 3 * 3 ^ 5 * 73 ^ 3 + 271 ^ 3 = 919 ^ 3 := by
  have full_cube (a : ℕ) : Full 3 (a ^ 3) := fun p hp ↦ by
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)) 3
  have hgcd_nitaj : Nat.gcd (2 ^ 3 * 3 ^ 5 * 73 ^ 3) (271 ^ 3) = 1 := by
    by_contra hne1
    obtain ⟨p, hprime, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hp1 : p ∣ 2 ^ 3 * 3 ^ 5 * 73 ^ 3 := hpg.trans (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ 271 ^ 3 := hpg.trans (Nat.gcd_dvd_right _ _)
    have hp271 : p = 271 :=
      (Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp (hprime.dvd_of_dvd_pow hp2)
    subst hp271
    norm_num at hp1
  refine ⟨hgcd_nitaj, ?_, full_cube 271, full_cube 919, by norm_num⟩
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  rcases hprime.dvd_mul.mp hdvd with h23 | h73
  · rcases hprime.dvd_mul.mp h23 with h2 | h3
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h2)
      subst this; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp (hprime.dvd_of_dvd_pow h3)
      subst this; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by norm_num)) _) _
  · have : p = 73 := (Nat.prime_dvd_prime_iff_eq hprime (by norm_num)).mp (hprime.dvd_of_dvd_pow h73)
    subst this; exact dvd_mul_of_dvd_right dvd_rfl _

/-- The 4-summand binomial family at `r = 6` parametrized by a prime `q > 60`:
`X = q^6`, `Y = 30^6`, with summands `12 X Y^5, 40 X^3 Y^3, 12 X^5 Y, (X - Y)^6` summing to
`(X + Y)^6`. -/
def sixFamilySet (q : ℕ) : Finset ℕ :=
  let X := q ^ 6
  let Y := 30 ^ 6
  {12 * X * Y ^ 5, 40 * X ^ 3 * Y ^ 3, 12 * X ^ 5 * Y, (X - Y) ^ 6}

/-- The ordered zero-sum vector for `sixFamilySet q`. -/
def sixFamilyVec (q : ℕ) : Fin 5 → ℤ
  | 0 => -((q : ℤ) ^ 6 + 30 ^ 6) ^ 6
  | 1 => 12 * ((q : ℤ) ^ 6) ^ 5 * 30 ^ 6
  | 2 => 40 * ((q : ℤ) ^ 6) ^ 3 * (30 ^ 6) ^ 3
  | 3 => 12 * (q : ℤ) ^ 6 * (30 ^ 6) ^ 5
  | 4 => ((q : ℤ) ^ 6 - 30 ^ 6) ^ 6

private theorem card_and_sum_four {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    ({a, b, c, d} : Finset ℕ).card = 4 ∧ ∑ s ∈ ({a, b, c, d} : Finset ℕ), s = a + b + c + d := by
  have ha : a ∉ ({b, c, d} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hb : b ∉ ({c, d} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hc : c ∉ ({d} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  constructor
  · rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_singleton]
  · rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_singleton]
    ring

private theorem binomial_sixth_sum {X Y : ℕ} (hYX : Y ≤ X) :
    12 * X * Y ^ 5 + 40 * X ^ 3 * Y ^ 3 + 12 * X ^ 5 * Y + (X - Y) ^ 6 = (X + Y) ^ 6 := by
  zify [hYX]
  ring

private theorem six_order {X Y : ℕ} (hY_pos : 0 < Y) (hXY_big : 64 * Y < X) :
    12 * X * Y ^ 5 < 40 * X ^ 3 * Y ^ 3 ∧
    40 * X ^ 3 * Y ^ 3 < 12 * X ^ 5 * Y ∧
    12 * X ^ 5 * Y < (X - Y) ^ 6 := by
  have hX_pos : 0 < X := by omega
  have hlt1 : 12 * X * Y ^ 5 < 40 * X ^ 3 * Y ^ 3 := by
    have hsq : Y ^ 2 < X ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hpos1 : 0 < X * Y ^ 3 := by positivity
    calc 12 * X * Y ^ 5 = 12 * (X * Y ^ 3) * Y ^ 2 := by ring
      _ < 40 * (X * Y ^ 3) * X ^ 2 := by nlinarith
      _ = 40 * X ^ 3 * Y ^ 3 := by ring
  have hlt2 : 40 * X ^ 3 * Y ^ 3 < 12 * X ^ 5 * Y := by
    have hsq : 4 * Y ^ 2 < X ^ 2 := by nlinarith
    have hpos2 : 0 < X ^ 3 * Y := by positivity
    calc 40 * X ^ 3 * Y ^ 3 = 10 * (X ^ 3 * Y) * (4 * Y ^ 2) := by ring
      _ < 12 * (X ^ 3 * Y) * X ^ 2 := by nlinarith
      _ = 12 * X ^ 5 * Y := by ring
  have hlt3 : 12 * X ^ 5 * Y < (X - Y) ^ 6 := by
    have h63 : 63 * X ≤ 64 * (X - Y) := by omega
    have hpow : (63 * X) ^ 6 ≤ (64 * (X - Y)) ^ 6 := Nat.pow_le_pow_left h63 6
    rw [mul_pow, mul_pow] at hpow
    have hcoeff : 12 * 64 ^ 5 < 63 ^ 6 := by norm_num
    have hX5_pos : 0 < X ^ 5 := by positivity
    have h1 : 12 * 64 ^ 5 * X ^ 5 * (64 * Y) < 63 ^ 6 * X ^ 6 := by nlinarith
    have h2 : 12 * 64 ^ 6 * (X ^ 5 * Y) < 64 ^ 6 * (X - Y) ^ 6 := by
      calc 12 * 64 ^ 6 * (X ^ 5 * Y) = 12 * 64 ^ 5 * X ^ 5 * (64 * Y) := by ring
        _ < 63 ^ 6 * X ^ 6 := h1
        _ ≤ 64 ^ 6 * (X - Y) ^ 6 := hpow
    have h64 : 0 < 64 ^ 6 := by norm_num
    nlinarith
  exact ⟨hlt1, hlt2, hlt3⟩

/-- Strict ordering, cardinality, and sum of `sixFamilySet q` for `q > 60`. -/
private theorem sixFamilySet_card_and_sum {q : ℕ} (hq60 : 60 < q) :
    (sixFamilySet q).card = 4 ∧ ∑ s ∈ sixFamilySet q, s = (q ^ 6 + 30 ^ 6) ^ 6 := by
  have hXY_big : 64 * 30 ^ 6 < q ^ 6 := by
    have h2 : 2 * 30 < q := by omega
    have hpow : (2 * 30) ^ 6 < q ^ 6 := Nat.pow_lt_pow_left h2 (by norm_num)
    rw [mul_pow] at hpow
    simpa using hpow
  obtain ⟨hlt1, hlt2, hlt3⟩ := six_order (by positivity : 0 < 30 ^ 6) hXY_big
  obtain ⟨hcard, hsum⟩ := card_and_sum_four hlt1 hlt2 hlt3
  refine ⟨hcard, ?_⟩
  change ∑ s ∈ ({12 * q ^ 6 * (30 ^ 6) ^ 5, 40 * (q ^ 6) ^ 3 * (30 ^ 6) ^ 3,
      12 * (q ^ 6) ^ 5 * 30 ^ 6, (q ^ 6 - 30 ^ 6) ^ 6} : Finset ℕ), s = (q ^ 6 + 30 ^ 6) ^ 6
  rw [hsum]
  exact binomial_sixth_sum (Nat.pow_le_pow_left (by omega : 30 ≤ q) 6)

/-- Abstract `m`-parametrized membership lemma so the kernel never reduces `30 ^ 30`. -/
private theorem sixFamilySet_mem_aux {q m : ℕ} (hq : q.Prime) (hm_pos : 0 < m) (h2m : 2 * m < q)
    (hc12 : ∀ p, p.Prime → p ∣ 12 → p ∣ m) (hc40 : ∀ p, p.Prime → p ∣ 40 → p ∣ m) :
    ({12 * q ^ 6 * (m ^ 6) ^ 5, 40 * (q ^ 6) ^ 3 * (m ^ 6) ^ 3,
      12 * (q ^ 6) ^ 5 * m ^ 6, (q ^ 6 - m ^ 6) ^ 6} : Finset ℕ) ∈ Erdos939Sums 6 := by
  set X := q ^ 6
  set Y := m ^ 6
  set S : Finset ℕ :=
    {12 * X * Y ^ 5, 40 * X ^ 3 * Y ^ 3, 12 * X ^ 5 * Y, (X - Y) ^ 6}
  have hXY_big : 64 * Y < X := by
    have hpow : (2 * m) ^ 6 < q ^ 6 := Nat.pow_lt_pow_left h2m (by decide)
    rw [mul_pow] at hpow
    simpa [X, Y] using hpow
  have hY_pos : 0 < Y := pow_pos hm_pos 6
  have hX_pos : 0 < X := pow_pos hq.pos 6
  have hY_lt_X : Y < X := lt_of_le_of_lt (Nat.le_mul_of_pos_left Y (by decide)) hXY_big
  obtain ⟨hlt1, hlt2, hlt3⟩ := six_order hY_pos hXY_big
  obtain ⟨hcard, hsum⟩ := card_and_sum_four hlt1 hlt2 hlt3
  have hsum_eq : ∑ s ∈ S, s = (X + Y) ^ 6 := hsum.trans (binomial_sixth_sum hY_lt_X.le)
  have full_sixth (a : ℕ) : Full 6 (a ^ 6) := fun p hp ↦ by
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact pow_dvd_pow_of_dvd (hp'.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)) 6
  have full_mul_coeff : ∀ c k l : ℕ, 1 ≤ k → 1 ≤ l → (∀ p, p.Prime → p ∣ c → p ∣ m) →
      Full 6 (c * X ^ k * Y ^ l) := by
    intro c k l hk hl hc p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases hprime.dvd_mul.mp hdvd with hcX | hYl
    · rcases hprime.dvd_mul.mp hcX with hpc | hpXk
      · have hpm : p ∣ m := hc p hprime hpc
        have hpY : p ^ 6 ∣ Y := pow_dvd_pow_of_dvd hpm 6
        exact dvd_mul_of_dvd_right (hpY.trans (dvd_pow_self Y (by omega))) _
      · have hpq : p ∣ q := hprime.dvd_of_dvd_pow (hprime.dvd_of_dvd_pow hpXk)
        have hpX : p ^ 6 ∣ X := pow_dvd_pow_of_dvd hpq 6
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hpX.trans (dvd_pow_self X (by omega))) _) _
    · have hpm : p ∣ m := hprime.dvd_of_dvd_pow (hprime.dvd_of_dvd_pow hYl)
      have hpY : p ^ 6 ∣ Y := pow_dvd_pow_of_dvd hpm 6
      exact dvd_mul_of_dvd_right (hpY.trans (dvd_pow_self Y (by omega))) _
  have hgcd : S.gcd id = 1 := by
    by_contra hne1
    obtain ⟨p, hprime, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hmem1 : 12 * X * Y ^ 5 ∈ S := Finset.mem_insert_self _ _
    have hmem4 : (X - Y) ^ 6 ∈ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Or.inr (Or.inr True.intro))
    have hp1 : p ∣ 12 * X * Y ^ 5 := hpg.trans (Finset.gcd_dvd (f := id) hmem1)
    have hp4 : p ∣ (X - Y) ^ 6 := hpg.trans (Finset.gcd_dvd (f := id) hmem4)
    have hpXY : p ∣ X - Y := hprime.dvd_of_dvd_pow hp4
    have hcontra_pm : ∀ (hpm : p ∣ m) (hpq : p ∣ q), False := fun hpm hpq ↦ by
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hprime hq).mp hpq
      have hp_le : p ≤ m := Nat.le_of_dvd hm_pos hpm
      omega
    rcases hprime.dvd_mul.mp hp1 with h12X | hY5
    · rcases hprime.dvd_mul.mp h12X with h12 | hX
      · have hpm : p ∣ m := hc12 p hprime h12
        have hpY : p ∣ Y := hpm.trans (dvd_pow_self m (by decide))
        have hpX : p ∣ X := by
          have := Nat.dvd_add hpXY hpY
          rwa [Nat.sub_add_cancel hY_lt_X.le] at this
        exact hcontra_pm hpm (hprime.dvd_of_dvd_pow hpX)
      · have hpq : p ∣ q := hprime.dvd_of_dvd_pow hX
        have hpY : p ∣ Y := (Nat.dvd_sub_iff_right hY_lt_X.le hX).mp hpXY
        exact hcontra_pm (hprime.dvd_of_dvd_pow hpY) hpq
    · have hpm : p ∣ m := hprime.dvd_of_dvd_pow (hprime.dvd_of_dvd_pow hY5)
      have hpY : p ∣ Y := hpm.trans (dvd_pow_self m (by decide))
      have hpX : p ∣ X := by
        have := Nat.dvd_add hpXY hpY
        rwa [Nat.sub_add_cancel hY_lt_X.le] at this
      exact hcontra_pm hpm (hprime.dvd_of_dvd_pow hpX)
  refine ⟨hcard, hgcd, hsum_eq ▸ full_sixth (X + Y), ?_⟩
  intro s hs
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h | h | h | h
  · rw [h]
    refine ⟨Nat.mul_pos (Nat.mul_pos (by decide : 0 < 12) hX_pos) (pow_pos hY_pos 5), ?_⟩
    have hf := full_mul_coeff 12 1 5 le_rfl (by decide) hc12
    rwa [pow_one] at hf
  · rw [h]
    exact ⟨Nat.mul_pos (Nat.mul_pos (by decide : 0 < 40) (pow_pos hX_pos 3)) (pow_pos hY_pos 3),
      full_mul_coeff 40 3 3 (by decide) (by decide) hc40⟩
  · rw [h]
    refine ⟨Nat.mul_pos (Nat.mul_pos (by decide : 0 < 12) (pow_pos hX_pos 5)) hY_pos, ?_⟩
    have hf := full_mul_coeff 12 5 1 (by decide) le_rfl hc12
    rwa [pow_one] at hf
  · rw [h]
    exact ⟨pow_pos (Nat.sub_pos_of_lt hY_lt_X) 6, full_sixth (X - Y)⟩

/-- Every prime `q > 60` produces an element `sixFamilySet q ∈ Erdos939Sums 6`. -/
theorem sixFamilySet_mem {q : ℕ} (hq : q.Prime) (hq60 : 60 < q) :
    sixFamilySet q ∈ Erdos939Sums 6 := by
  have hc12 : ∀ p, p.Prime → p ∣ 12 → p ∣ 30 := fun p hp hd ↦ by
    have h23 : p ∣ 2 ^ 2 * 3 := hd
    rcases hp.dvd_mul.mp h23 with h2 | h3
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      subst this; decide
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      subst this; decide
  have hc40 : ∀ p, p.Prime → p ∣ 40 → p ∣ 30 := fun p hp hd ↦ by
    have h25 : p ∣ 2 ^ 3 * 5 := hd
    rcases hp.dvd_mul.mp h25 with h2 | h5
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      subst this; decide
    · have : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5
      subst this; decide
  exact sixFamilySet_mem_aux hq (by decide : 0 < 30) (by omega) hc12 hc40

/-- Sharpness control 2: `Erdos939Sums 6` is infinite (parametrized by all primes `q > 60`). -/
theorem erdos_939_six_infinite : (Erdos939Sums 6).Infinite := by
  have hinf_primes : {q : ℕ | q.Prime ∧ 60 < q}.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max N 60 + 1)
    exact ⟨p, ⟨hp, by omega⟩, by omega⟩
  have hinj : Set.InjOn sixFamilySet {q : ℕ | q.Prime ∧ 60 < q} := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hsum1 := (sixFamilySet_card_and_sum hq₁.2).2
    have hsum2 := (sixFamilySet_card_and_sum hq₂.2).2
    have hpow_eq : (q₁ ^ 6 + 30 ^ 6) ^ 6 = (q₂ ^ 6 + 30 ^ 6) ^ 6 := by
      rw [← hsum1, heq, hsum2]
    have hadd_eq : q₁ ^ 6 + 30 ^ 6 = q₂ ^ 6 + 30 ^ 6 :=
      Nat.pow_left_injective (by norm_num : 6 ≠ 0) hpow_eq
    exact Nat.pow_left_injective (by norm_num : 6 ≠ 0) (by omega : q₁ ^ 6 = q₂ ^ 6)
  exact (hinf_primes.image hinj).mono (by rintro _ ⟨q, hq, rfl⟩; exact sixFamilySet_mem hq.1 hq.2)

/-- Sharpness control 3: every member of the infinite `r = 6` family `sixFamilyVec q` satisfies the
explicit quadratic polynomial relation `100 X₀ X₂ - 9 X₁² = 0` of size `≤ 7` (`HasRelationOfSize 7`),
certifying that relation exclusion in `erdos_939_generic_finite` is strictly necessary at `r = 6`. -/
theorem erdos_939_six_family_has_relation_size_7 (q : ℕ) :
    HasRelationOfSize 7 (independentRatios (m := 4) (Int.cast ∘ sixFamilyVec q : Fin 5 → ℚ)) := by
  let P : MvPolynomial (Fin 3) ℤ :=
    100 * MvPolynomial.X 0 * MvPolynomial.X 2 - 9 * MvPolynomial.X 1 * MvPolynomial.X 1
  have h100 : IsSignedMonomialSum (Set.range (MvPolynomial.X (R := ℤ) (σ := Fin 3))) 100 0 100 := by
    simpa using (IsSignedMonomialSum.intCast
      (R := MvPolynomial (Fin 3) ℤ)
      (S := Set.range (MvPolynomial.X (R := ℤ) (σ := Fin 3))) (N := 100) (d := 0) 100 (by decide))
  have h9 : IsSignedMonomialSum (Set.range (MvPolynomial.X (R := ℤ) (σ := Fin 3))) 9 0 9 := by
    simpa using (IsSignedMonomialSum.intCast
      (R := MvPolynomial (Fin 3) ℤ)
      (S := Set.range (MvPolynomial.X (R := ℤ) (σ := Fin 3))) (N := 9) (d := 0) 9 (by decide))
  have hvar (i : Fin 3) : IsSignedMonomialSum (Set.range (MvPolynomial.X (R := ℤ) (σ := Fin 3))) 1 1
      (MvPolynomial.X i) := .of_mem ⟨i, rfl⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · intro h
    have eq := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (1 : ℤ))) h
    norm_num [P] at eq
  · exact mem_smallPolyValues_range_X.mp
      ((((h100.mul (hvar 0)).mul (hvar 2)).sub ((h9.mul (hvar 1)).mul (hvar 1))).mono
        (by decide) (by decide))
  · simp only [P, map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X]
    change 100 * ((sixFamilyVec q 1 : ℚ) / (sixFamilyVec q 0 : ℚ)) *
        ((sixFamilyVec q 3 : ℚ) / (sixFamilyVec q 0 : ℚ)) -
      9 * ((sixFamilyVec q 2 : ℚ) / (sixFamilyVec q 0 : ℚ)) *
        ((sixFamilyVec q 2 : ℚ) / (sixFamilyVec q 0 : ℚ)) = 0
    have hv0 : (sixFamilyVec q 0 : ℚ) = -(((q : ℚ) ^ 6 + (30 : ℚ) ^ 6) ^ 6) := by
      simp only [sixFamilyVec]; push_cast; rfl
    have hv1 : (sixFamilyVec q 1 : ℚ) = 12 * ((q : ℚ) ^ 6) ^ 5 * (30 : ℚ) ^ 6 := by
      simp only [sixFamilyVec]; push_cast; rfl
    have hv2 : (sixFamilyVec q 2 : ℚ) = 40 * ((q : ℚ) ^ 6) ^ 3 * ((30 : ℚ) ^ 6) ^ 3 := by
      simp only [sixFamilyVec]; push_cast; rfl
    have hv3 : (sixFamilyVec q 3 : ℚ) = 12 * (q : ℚ) ^ 6 * ((30 : ℚ) ^ 6) ^ 5 := by
      simp only [sixFamilyVec]; push_cast; rfl
    rw [hv0, hv1, hv2, hv3]
    generalize ((q : ℚ) ^ 6) = X
    generalize ((30 : ℚ) ^ 6) = Y
    ring

end Erdos939
