import Theorems.Bridge.Radical
import Theorems.Bridge.SmallRadical

/-!
# Formal proof (over abc-lean, no further hypotheses) of Erdős Problem #373

We prove with no hypotheses beyond abc-lean that the factorial product equation
`n! = a₁! a₂! ⋯ aₖ!` with `n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ aₖ ≥ 2` has only finitely many solutions
(`Erdos373.erdos_373`), matching the exact canonical statement in
`FormalConjectures/ErdosProblems/373.lean`.

## Proof strategy (PNT-free via Prouhet–Tarry–Escott cubic identity)

Let `(n, l) ∈ S` with `l = a₁ :: a₂ :: r`, `j = n - a₁ ≥ 2`, and `M = n! / a₁! = a₂! ⋯ aₖ!`.
1. **Bertrand's postulate** gives a prime `p ∈ (n/2, n]`, forcing `n / 2 < a₁` and `2 * j < n`.
2. **2-adic bootstrap** via Legendre's formula `v₂(m!) + s₂(m) = m` and the elementary factorial
   bound `m! * 7^m ≤ 3 * (3 * m)^m` (`m ≥ 5`) forces `j ≤ 4 * (log n)^2`, then `j ≤ 0.06 * log n`,
   and consequently `a₂ ≤ 1.56 * log n` for all sufficiently large `n`.
3. **Small-gap case (`j ≤ 4`):** `a₂! ≤ M ≤ n^4` forces `a₂ ≤ 0.12 * log n`, contradicting `abc`
   on `(n - 1) + 1 = n` together with Chebyshev's bound `rad(a₂!) ≤ 4 ^ a₂`.
4. **Large-gap case (`j ≥ 5`):** Setting `m = n - 4`, all four factors `m, m + 1, m + 3, m + 4`
   divide `M` and are `a₂`-smooth. Applying `abc` (`ε = 1/10`) to the cubic Prouhet–Tarry–Escott
   identity
   $$m(m + 3)^2 + 4 = (m + 1)^2 (m + 4)$$
   yields `3 log n ≤ (11/10) (2 log 2) a₂ + O(1) ≤ 2.41 log n + O(1)`, contradicting `n` large
   without needing the Prime Number Theorem.

Non-vacuity controls verify all four classical solutions `(9, [7,3,3,2])`, `(10, [7,6])`,
`(10, [7,5,3])`, `(16, [14,5,2])` in `S`, and the sharp boundary control proves that relaxing
`l.headI < n - 1` to `l.headI ≤ n - 1` yields the infinite trivial family `(k!, [k! - 1, k])`.
-/

open scoped Nat
open UniqueFactorizationMonoid Real Filter

namespace Erdos373

/-- The set `S` of non-trivial solutions to `n! = a₁! ⋯ aₖ!` with `n - 1 > a₁ ≥ ⋯ ≥ aₖ ≥ 2`.
Intended to match (the upstream file is not in this repository; not checked) `FormalConjectures/ErdosProblems/373.lean`. -/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

/-! ### Elementary factorial and 2-adic inequalities -/

/-- Three-term binomial lower bound: `3 * (m + 1) ^ m ≥ 7 * m ^ m` for every `m ≥ 3`. -/
private theorem seven_mul_pow_le_three_mul_succ_pow {m : ℕ} (hm : 3 ≤ m) :
    7 * m ^ m ≤ 3 * (m + 1) ^ m := by
  have hbinom : (m + 1) ^ m = ∑ k ∈ Finset.range (m + 1), m ^ k * m.choose k := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have hsub : ({m, m - 1, m - 2} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hsum : ∑ k ∈ ({m, m - 1, m - 2} : Finset ℕ), m ^ k * m.choose k ≤ (m + 1) ^ m := by
    rw [hbinom]
    exact Finset.sum_le_sum_of_subset hsub
  have h1 : m ≠ m - 1 := by omega
  have h2 : m ≠ m - 2 := by omega
  have h3 : m - 1 ≠ m - 2 := by omega
  have hmem1 : m ∉ ({m - 1, m - 2} : Finset ℕ) := by simp [h1, h2]
  have hmem2 : m - 1 ∉ ({m - 2} : Finset ℕ) := by simp [h3]
  rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton] at hsum
  have hc0 : m.choose m = 1 := Nat.choose_self m
  have hc1 : m.choose (m - 1) = m := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
  have hc2 : m.choose (m - 2) = m * (m - 1) / 2 := by
    rw [← Nat.choose_symm (by omega : m - 2 ≤ m), show m - (m - 2) = 2 by omega, Nat.choose_two_right]
  rw [hc0, hc1, hc2, mul_one] at hsum
  have hp1 : m ^ (m - 1) * m = m ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hp2 : m ^ (m - 2) * (m * (m - 1)) = m ^ (m - 1) * (m - 1) := by
    calc m ^ (m - 2) * (m * (m - 1)) = (m ^ (m - 2) * m) * (m - 1) := by ring
      _ = m ^ (m - 1) * (m - 1) := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  have h2dvd : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
  have h2sum : 2 * (m ^ m + m ^ (m - 1) * m + m ^ (m - 2) * (m * (m - 1) / 2)) ≤ 2 * (m + 1) ^ m := by
    rw [add_assoc]
    exact Nat.mul_le_mul_left 2 hsum
  have hlhs : 2 * (m ^ m + m ^ (m - 1) * m + m ^ (m - 2) * (m * (m - 1) / 2)) =
      (5 * m - 1) * m ^ (m - 1) := by
    have hdiv : 2 * (m ^ (m - 2) * (m * (m - 1) / 2)) = m ^ (m - 2) * (m * (m - 1)) := by
      rw [← mul_assoc, mul_comm 2 (m ^ (m - 2)), mul_assoc, Nat.mul_div_cancel' h2dvd]
    have hpow : m * m ^ (m - 1) = m ^ m := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    calc 2 * (m ^ m + m ^ (m - 1) * m + m ^ (m - 2) * (m * (m - 1) / 2))
        = 2 * m ^ m + 2 * (m ^ (m - 1) * m) + 2 * (m ^ (m - 2) * (m * (m - 1) / 2)) := by ring
      _ = 4 * (m * m ^ (m - 1)) + m ^ (m - 1) * (m - 1) := by rw [hp1, hdiv, hp2, hpow]; ring
      _ = (4 * m + (m - 1)) * m ^ (m - 1) := by ring
      _ = (5 * m - 1) * m ^ (m - 1) := by congr 1; omega
  have hpow : m ^ m = m * m ^ (m - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hstep : 14 * m ^ m ≤ 3 * ((5 * m - 1) * m ^ (m - 1)) := by
    rw [hpow, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hstep2 : 3 * ((5 * m - 1) * m ^ (m - 1)) ≤ 6 * (m + 1) ^ m := by
    rw [← hlhs]
    omega
  omega

/-- Elementary Stirling-type upper bound: `m! * 7^m ≤ 3 * (3 * m)^m` for every `m ≥ 5`. -/
private theorem factorial_mul_seven_pow_le {m : ℕ} (hm : 5 ≤ m) :
    m ! * 7 ^ m ≤ 3 * (3 * m) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have h73 := seven_mul_pow_le_three_mul_succ_pow (by omega : 3 ≤ k)
    calc (k + 1) ! * 7 ^ (k + 1)
        = (k + 1) * 7 * (k ! * 7 ^ k) := by rw [Nat.factorial_succ, pow_succ]; ring
      _ ≤ (k + 1) * 7 * (3 * (3 * k) ^ k) := Nat.mul_le_mul_left _ ih
      _ = 3 * (k + 1) * 3 ^ k * (7 * k ^ k) := by rw [mul_pow]; ring
      _ ≤ 3 * (k + 1) * 3 ^ k * (3 * (k + 1) ^ k) := Nat.mul_le_mul_left _ h73
      _ = 3 * (3 * (k + 1)) ^ (k + 1) := by rw [pow_succ, mul_pow]; ring

/-- Elementary factorial lower bound: `(m / 2) ^ (m / 2) ≤ m!`. -/
private theorem half_pow_half_le_factorial (m : ℕ) : (m / 2) ^ (m / 2) ≤ m ! := by
  by_cases hz : m / 2 = 0
  · rw [hz, pow_zero]
    exact Nat.factorial_pos m
  have h1 : (m / 2) ^ (m - m / 2) ≤ ∏ k ∈ Finset.Ioc (m / 2) m, k := by
    calc (m / 2) ^ (m - m / 2)
        = ∏ _k ∈ Finset.Ioc (m / 2) m, (m / 2) := by
          rw [Finset.prod_const, Nat.card_Ioc]
      _ ≤ ∏ k ∈ Finset.Ioc (m / 2) m, k := by
          refine Finset.prod_le_prod fun k hk ↦ ?_
          have := (Finset.mem_Ioc.mp hk).1
          omega
  have h2 : (m / 2) ^ (m / 2) ≤ (m / 2) ^ (m - m / 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (∏ k ∈ Finset.Ioc (m / 2) m, k) ∣ m ! := by
    have hprod : m ! = (m / 2) ! * ∏ k ∈ Finset.Ioc (m / 2) m, k := by
      have hsplit : Finset.Ioc 0 m = Finset.Ioc 0 (m / 2) ∪ Finset.Ioc (m / 2) m :=
        (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.div_le_self m 2)).symm
      have hdisj : Disjoint (Finset.Ioc 0 (m / 2)) (Finset.Ioc (m / 2) m) :=
        Finset.Ioc_disjoint_Ioc_of_le le_rfl
      have hfac (t : ℕ) : t ! = ∏ k ∈ Finset.Ioc 0 t, k := by
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Nat.factorial_succ, iht, Finset.prod_Ioc_succ_top (Nat.zero_le t), mul_comm]
      rw [hfac m, hfac (m / 2), hsplit, Finset.prod_union hdisj]
    exact ⟨(m / 2) !, by rw [hprod, mul_comm]⟩
  exact h2.trans (h1.trans (Nat.le_of_dvd (Nat.factorial_pos m) h3))

/-- Sum of binary digits is at most `Nat.log 2 m + 1`. -/
private theorem digits_two_sum_le (m : ℕ) : (Nat.digits 2 m).sum ≤ Nat.log 2 m + 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · simp
    by_cases hm : m + 1 < 2
    · have : m = 0 := by omega
      subst this; norm_num
    · rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega)]
      simp only [List.sum_cons]
      have hih := ih ((m + 1) / 2) (Nat.div_lt_self (by omega) (by norm_num))
      have hlog : Nat.log 2 ((m + 1) / 2) + 1 = Nat.log 2 (m + 1) := by
        rw [Nat.log_of_one_lt_of_le (by norm_num : 1 < 2) (by omega : 2 ≤ m + 1)]
      have hmod : (m + 1) % 2 ≤ 1 := by omega
      omega

/-- Exact 2-adic step for `(2 * k)!`: `((2 * k)!).factorization 2 = k + (k!).factorization 2`. -/
private theorem factorization_two_double_factorial (k : ℕ) :
    ((2 * k) !).factorization 2 = k + (k !).factorization 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (2 * (k + 1)) ! = (2 * k + 1) * (2 * (k + 1)) * (2 * k) ! := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hodd : ((2 * k + 1).factorization) 2 = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd]; omega
    have hne1 : 2 * k + 1 ≠ 0 := by omega
    have hne2 : 2 * (k + 1) ≠ 0 := by omega
    have hne3 : (2 * k) ! ≠ 0 := Nat.factorial_ne_zero _
    rw [hmul, Nat.factorization_mul (mul_ne_zero hne1 hne2) hne3,
      Nat.factorization_mul hne1 hne2, Nat.factorization_mul (by norm_num) (by omega : k + 1 ≠ 0)]
    simp only [Finsupp.coe_add, Pi.add_apply, hodd, zero_add,
      Nat.Prime.factorization_self Nat.prime_two, ih]
    rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero k)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

/-- Legendre identity for `p = 2`: `m!.factorization 2 + (Nat.digits 2 m).sum = m`. -/
private theorem factorization_two_factorial_add_digits (m : ℕ) :
    (m !).factorization 2 + (Nat.digits 2 m).sum = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by norm_num)
    have hih := ih (m / 2) hlt
    rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega)]
    simp only [List.sum_cons]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : 2 * k / 2 = k := by omega
      have hmod : 2 * k % 2 = 0 := by omega
      rw [hk] at hih ⊢
      rw [hmod, factorization_two_double_factorial]
      omega
    · have hk : (2 * k + 1) / 2 = k := by omega
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hodd : (2 * k + 1).factorization 2 = 0 := by
        rw [Nat.factorization_eq_zero_of_not_dvd]; omega
      rw [hk] at hih ⊢
      rw [hmod, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
      simp only [Finsupp.coe_add, Pi.add_apply, hodd, zero_add]
      rw [factorization_two_double_factorial]
      omega

/-- For every `a ≥ 2`, `a ≤ 3 * (a!).factorization 2`. -/
private theorem le_three_mul_factorization_two_factorial {a : ℕ} (ha : 2 ≤ a) :
    a ≤ 3 * (a !).factorization 2 := by
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · rw [factorization_two_double_factorial]; omega
  · have hodd : (2 * k + 1).factorization 2 = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd]; omega
    rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
    simp only [Finsupp.coe_add, Pi.add_apply, hodd, zero_add]
    rw [factorization_two_double_factorial]
    omega

/-- For `m ≥ 1`, `(Nat.log 2 m : ℝ) ≤ Real.log m / Real.log 2`. -/
private theorem nat_log_two_le_real_log_div {m : ℕ} (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ Real.log m / Real.log 2 := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog

/-- `factorization 2` of a list product of factorials equals the sum of individual valuations. -/
private theorem factorization_two_list_prod_factorial (l : List ℕ) :
    ((l.map Nat.factorial).prod).factorization 2 = (l.map fun a ↦ (a !).factorization 2).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hne1 : a ! ≠ 0 := Nat.factorial_ne_zero a
    have hne2 : (t.map Nat.factorial).prod ≠ 0 := by
      refine List.prod_ne_zero ?_
      intro h0
      obtain ⟨x, -, hx⟩ := List.mem_map.mp h0
      exact Nat.factorial_ne_zero x hx
    rw [Nat.factorization_mul hne1 hne2]
    simp only [Finsupp.coe_add, Pi.add_apply, ih]

/-- Log of a list product of factorials equals the sum of logs. -/
private theorem log_list_prod_factorial (l : List ℕ) :
    Real.log ((l.map Nat.factorial).prod : ℕ) = (l.map fun a ↦ Real.log (a ! : ℕ)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
    have hne1 : ((a ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hne2 : (((t.map Nat.factorial).prod : ℕ) : ℝ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr (List.prod_ne_zero ?_)
      intro h0
      obtain ⟨x, -, hx⟩ := List.mem_map.mp h0
      exact Nat.factorial_ne_zero x hx
    rw [Real.log_mul hne1 hne2, ih]

/-- List sum bound: if `f a ≤ C * g a` for every `a ∈ l`, then `(l.map f).sum ≤ C * (l.map g).sum`. -/
private theorem list_sum_map_le_mul {l : List ℕ} {f g : ℕ → ℝ} {C : ℝ}
    (h : ∀ a ∈ l, f a ≤ C * g a) :
    (l.map f).sum ≤ C * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (h a (by simp)) (ih fun b hb ↦ h b (by simp [hb]))

/-- Real cast commutes with summing `Nat`-valued maps over a list. -/
private theorem list_sum_map_natCast (l : List ℕ) (f : ℕ → ℕ) :
    (((l.map f).sum : ℕ) : ℝ) = (l.map fun a ↦ (f a : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- If a prime `p` divides the product of factorials of `l`, then `p ≤ a` for some `a ∈ l`. -/
private theorem prime_le_of_dvd_list_prod_factorial {p : ℕ} (hp : p.Prime) {l : List ℕ}
    (hdvd : p ∣ (l.map Nat.factorial).prod) : ∃ a ∈ l, p ≤ a := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact False.elim (hp.not_dvd_one hdvd)
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, by simp, hp.dvd_factorial.mp h1⟩
    · obtain ⟨b, hb, hpb⟩ := ih h2
      exact ⟨b, by simp [hb], hpb⟩

/-- Upper bound on all prime factors of a divisor `d ∣ M`: if `M = (t.map factorial).prod` and
every `a ∈ t` satisfies `a ≤ B`, then `radical d ≤ 4 ^ B` for every `d ∣ M`. -/
private theorem radical_le_four_pow_of_dvd_prod_factorial {d B : ℕ} {t : List ℕ}
    (ht : ∀ a ∈ t, a ≤ B) (hdvd : d ∣ (t.map Nat.factorial).prod) :
    radical d ≤ 4 ^ B := by
  refine (Nat.le_of_dvd (primorial_pos B) ?_).trans (primorial_le_four_pow B)
  rw [Nat.radical_dvd_iff (primorial_ne_zero B), primeFactors_primorial]
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨a, ha, hpa⟩ := prime_le_of_dvd_list_prod_factorial hprime (hpd.trans hdvd)
  exact Nat.mem_primesLE.mpr ⟨hpa.trans (ht a ha), hprime⟩

/-! ### Modular 2-adic bootstrap lemmas -/

/-- Numerical constant `log (1.53 / 7) ≤ -1.50`. -/
private theorem log_const_le_neg : Real.log (1.53 / 7 : ℝ) ≤ -1.50 := by
  have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he3 : Real.exp 3 < (7 / 1.53 : ℝ) ^ 2 := by
    have hcube : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [hcube]
    nlinarith
  have he15 : Real.exp 1.50 < (7 / 1.53 : ℝ) := by
    have hsq : Real.exp 1.50 * Real.exp 1.50 = Real.exp 3 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1.50 : ℝ)]
  have hmul : (1.53 / 7 : ℝ) * Real.exp 1.50 < 1 := by nlinarith
  have hle : (1.53 / 7 : ℝ) ≤ Real.exp (-1.50) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hlog := Real.log_le_log (by norm_num) hle
  rwa [Real.log_exp] at hlog

/-- Stage 3A pointwise estimate: for large `n` and `2 ≤ a ≤ 0.51 * n`,
`log (a!) ≤ (log n - 1.20) * (a!).factorization 2`. -/
private theorem stage1_log_factorial_le {n a : ℕ} (ha2 : 2 ≤ a) (ha_le_n : a ≤ n)
    (ha_half : (a : ℝ) ≤ 0.51 * (n : ℝ))
    (hlog_big : (10 ^ 6 : ℝ) ≤ Real.log n)
    (hboot1 : (20 : ℝ) * (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4)) :
    Real.log (a ! : ℕ) ≤ (Real.log n - 1.20) * ((a !).factorization 2 : ℝ) := by
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hsmall : (a : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4)
  · have hfac_pow : (a ! : ℝ) ≤ (a : ℝ) ^ a := by exact_mod_cast Nat.factorial_le_pow a
    have hlog_fac : Real.log (a ! : ℕ) ≤ (a : ℝ) * Real.log a := by
      have := Real.log_le_log (by positivity) hfac_pow
      rwa [Real.log_pow] at this
    have hlog_a : Real.log a ≤ (1 / 4 : ℝ) * Real.log n := by
      have := Real.log_le_log (by positivity) hsmall
      rwa [Real.log_rpow hn_pos] at this
    have ha3 : (a : ℝ) ≤ 3 * ((a !).factorization 2 : ℝ) := by
      exact_mod_cast le_three_mul_factorization_two_factorial ha2
    have hv2_nonneg : (0 : ℝ) ≤ ((a !).factorization 2 : ℝ) := by positivity
    have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := by positivity
    nlinarith
  · push Not at hsmall
    have ha_ge_sq : (20 : ℝ) * (Real.log n) ^ 2 < (a : ℝ) := lt_of_le_of_lt hboot1 hsmall
    have ha5 : 5 ≤ a := by
      have : (5 : ℝ) < (a : ℝ) := by nlinarith
      exact_mod_cast this.le
    have hfac_r : (a ! : ℝ) ≤ 3 * ((3 * (a : ℝ) / 7) ^ a) := by
      have hr : (a ! : ℝ) * 7 ^ a ≤ 3 * (3 * (a : ℝ)) ^ a := by
        exact_mod_cast factorial_mul_seven_pow_le ha5
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact hr
    have hlog_fac : Real.log (a ! : ℕ) ≤ Real.log 3 + (a : ℝ) * Real.log (3 * (a : ℝ) / 7) := by
      have := Real.log_le_log (by positivity) hfac_r
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
      exact this
    have hlog_3a7 : Real.log (3 * (a : ℝ) / 7) ≤ Real.log n - 1.50 := by
      have h1 : Real.log (3 * (a : ℝ) / 7) ≤ Real.log ((1.53 / 7 : ℝ) * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
      linarith [log_const_le_neg]
    have hs2_le : ((Nat.digits 2 a).sum : ℝ) ≤ 2 * Real.log n := by
      have h1 : ((Nat.digits 2 a).sum : ℝ) ≤ (Nat.log 2 a : ℝ) + 1 := by
        exact_mod_cast digits_two_sum_le a
      have hmono : (Nat.log 2 a : ℝ) ≤ (Nat.log 2 n : ℝ) := by
        exact_mod_cast Nat.log_mono_right ha_le_n
      have h2 : (Nat.log 2 a : ℝ) ≤ Real.log n / Real.log 2 :=
        hmono.trans (nat_log_two_le_real_log_div (by omega))
      have h3 : Real.log n / Real.log 2 ≤ 1.5 * Real.log n := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hv2_ge : (a : ℝ) * (1 - 1 / (10 * Real.log n)) ≤ ((a !).factorization 2 : ℝ) := by
      have hleg : ((a !).factorization 2 : ℝ) + ((Nat.digits 2 a).sum : ℝ) = (a : ℝ) := by
        exact_mod_cast factorization_two_factorial_add_digits a
      have hdiv : 2 * Real.log n ≤ (a : ℝ) / (10 * Real.log n) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      have : (a : ℝ) * (1 - 1 / (10 * Real.log n)) = (a : ℝ) - (a : ℝ) / (10 * Real.log n) := by ring
      linarith
    have ha_le_v2 : (a : ℝ) ≤ ((a !).factorization 2 : ℝ) * (1 + 1 / (5 * Real.log n)) := by
      have hprod1 : (1 - 1 / (10 * Real.log n)) * (1 + 1 / (5 * Real.log n)) ≥ 1 := by
        have hdiff : (1 - 1 / (10 * Real.log n)) * (1 + 1 / (5 * Real.log n)) - 1 =
            (5 * Real.log n - 1) / (50 * (Real.log n) ^ 2) := by field_simp; ring
        have hpos_num : 0 ≤ (5 * Real.log n - 1) / (50 * (Real.log n) ^ 2) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hv2_ge (by positivity : 0 ≤ 1 + 1 / (5 * Real.log n))
      nlinarith
    have hlog3_le : Real.log 3 ≤ 0.02 * ((a !).factorization 2 : ℝ) := by
      have hlog3_lt2 : Real.log 3 ≤ 2 := by
        have h3e2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have := Real.log_le_log (by norm_num) h3e2
        rwa [Real.log_exp] at this
      have h10 : 1 / (10 * Real.log n) ≤ 0.5 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hv2_ge100 : (100 : ℝ) ≤ ((a !).factorization 2 : ℝ) := by nlinarith
      linarith
    have hcoeff : (1 + 1 / (5 * Real.log n)) * (Real.log n - 1.50) ≤ Real.log n - 1.25 := by
      have hdiv_eq : (1 / (5 * Real.log n)) * Real.log n = 1 / 5 := by field_simp
      have heq : (1 + 1 / (5 * Real.log n)) * (Real.log n - 1.50) =
          Real.log n - 1.50 + 1 / 5 - 1.50 / (5 * Real.log n) := by
        calc (1 + 1 / (5 * Real.log n)) * (Real.log n - 1.50)
            = Real.log n - 1.50 + (1 / (5 * Real.log n)) * Real.log n -
                1.50 / (5 * Real.log n) := by ring
          _ = Real.log n - 1.50 + 1 / 5 - 1.50 / (5 * Real.log n) := by rw [hdiv_eq]
      have hpos_rem : 0 ≤ 1.50 / (5 * Real.log n) := by positivity
      linarith
    have hv2_nonneg : 0 ≤ ((a !).factorization 2 : ℝ) := by positivity
    have hlog_sub_pos : 0 ≤ Real.log n - 1.50 := by linarith
    calc Real.log (a ! : ℕ)
        ≤ Real.log 3 + (a : ℝ) * (Real.log n - 1.50) := by nlinarith
      _ ≤ 0.02 * ((a !).factorization 2 : ℝ) +
          (((a !).factorization 2 : ℝ) * (1 + 1 / (5 * Real.log n))) * (Real.log n - 1.50) := by
          nlinarith
      _ = ((a !).factorization 2 : ℝ) *
          (0.02 + (1 + 1 / (5 * Real.log n)) * (Real.log n - 1.50)) := by ring
      _ ≤ (Real.log n - 1.20) * ((a !).factorization 2 : ℝ) := by nlinarith

/-- Two-stage bootstrap: for large `n` and `M = ((a₂ :: r).map factorial).prod = n! / a₁!` with
`2 * j < n`, we obtain `a₂ ≤ 1.56 * log n`. -/
private theorem bootstrap_a2_le {n a₁ a₂ : ℕ} {r : List ℕ}
    (hn300 : 300 ≤ n) (ha₁_lt : a₁ < n) (hj_half : 2 * (n - a₁) < n)
    (hgt1 : ∀ a ∈ a₂ :: r, 1 < a) (hle_a₁ : ∀ a ∈ a₂ :: r, a ≤ a₁)
    (hM_eq : n ! = a₁ ! * ((a₂ :: r).map Nat.factorial).prod)
    (hM_ge : (n / 2) ^ (n - a₁) ≤ ((a₂ :: r).map Nat.factorial).prod)
    (hlog_big : (10 ^ 6 : ℝ) ≤ Real.log n)
    (hboot1 : (20 : ℝ) * (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4))
    (hboot2 : (15 : ℝ) * (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 100))
    (hlog_s2 : Real.log (5 * Real.log n) / Real.log 2 + 2 ≤ (0.04 : ℝ) * Real.log n) :
    (a₂ : ℝ) ≤ 1.56 * Real.log n := by
  set j := n - a₁
  set M := ((a₂ :: r).map Nat.factorial).prod
  have hM_pos : 0 < M := by
    refine Nat.pos_of_ne_zero (List.prod_ne_zero ?_)
    intro h0
    obtain ⟨x, -, hx⟩ := List.mem_map.mp h0
    exact Nat.factorial_ne_zero x hx
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hv2_M_eq : M.factorization 2 = ((a₂ :: r).map fun a ↦ (a !).factorization 2).sum :=
    factorization_two_list_prod_factorial (a₂ :: r)
  have hv2_M_le : M.factorization 2 ≤ j + Nat.log 2 n + 1 := by
    have hmul : (n !).factorization 2 = (a₁ !).factorization 2 + M.factorization 2 := by
      rw [hM_eq, Nat.factorization_mul (Nat.factorial_ne_zero a₁) hM_pos.ne']
      simp
    have hn_leg := factorization_two_factorial_add_digits n
    have ha₁_leg := factorization_two_factorial_add_digits a₁
    have hdig := digits_two_sum_le a₁
    have hlog_mono : Nat.log 2 a₁ ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    omega
  have hv2_M_real : (M.factorization 2 : ℝ) ≤ (j : ℝ) + Real.log n / Real.log 2 + 1 := by
    have h1 : (M.factorization 2 : ℝ) ≤ (j : ℝ) + (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hv2_M_le
    linarith [nat_log_two_le_real_log_div (by omega : 1 ≤ n)]
  have hlog_M_ge : (j : ℝ) * (Real.log n - 0.70) ≤ Real.log (M : ℕ) := by
    have hhalf : (n : ℝ) / 2.01 ≤ ((n / 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n / 2) + 1 := by omega
      have hdiv : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      have hn300r : (300 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn300
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hpos_half : (0 : ℝ) < (n : ℝ) / 2.01 := by positivity
    have hpow_le : ((n : ℝ) / 2.01) ^ j ≤ (M : ℝ) := by
      calc ((n : ℝ) / 2.01) ^ j ≤ ((n / 2 : ℕ) : ℝ) ^ j := pow_le_pow_left₀ hpos_half.le hhalf j
        _ ≤ (M : ℝ) := by exact_mod_cast hM_ge
    have hlog_step := Real.log_le_log (pow_pos hpos_half j) hpow_le
    rw [Real.log_pow, Real.log_div (by positivity) (by norm_num)] at hlog_step
    have hlog201 : Real.log (2.01 : ℝ) ≤ 0.70 := by
      have hle1 : Real.log (2.01 : ℝ) ≤ Real.log 2 + Real.log (1 + 1 / 200) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      have hle2 : Real.log (1 + 1 / 200 : ℝ) ≤ 1 / 200 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 200)]
      linarith
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
    nlinarith
  have hdiv_15 : Real.log n / Real.log 2 ≤ 1.45 * Real.log n := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  -- Stage 1: `j ≤ 4 * (log n)^2`.
  have hj_le_sq : (j : ℝ) ≤ 4 * (Real.log n) ^ 2 := by
    have hpt : ∀ a ∈ a₂ :: r, Real.log (a ! : ℕ) ≤ (Real.log n - 1.20) * ((a !).factorization 2 : ℝ) := by
      intro a ha
      have ha2 : 2 ≤ a := by have := hgt1 a ha; omega
      have ha_le_n : a ≤ n := (hle_a₁ a ha).trans (by omega)
      have hv2_a : (a !).factorization 2 ≤ M.factorization 2 := by
        rw [hv2_M_eq]; exact List.le_sum_of_mem (List.mem_map_of_mem ha)
      have ha_half : (a : ℝ) ≤ 0.51 * (n : ℝ) := by
        have h1 : (a : ℝ) ≤ ((a !).factorization 2 : ℝ) + (Nat.log 2 a : ℝ) + 1 := by
          have hleg := factorization_two_factorial_add_digits a
          have hdig := digits_two_sum_le a
          exact_mod_cast (by omega : a ≤ (a !).factorization 2 + Nat.log 2 a + 1)
        have h2 : ((a !).factorization 2 : ℝ) ≤ (M.factorization 2 : ℝ) := by exact_mod_cast hv2_a
        have hmono : (Nat.log 2 a : ℝ) ≤ (Nat.log 2 n : ℝ) := by
          exact_mod_cast Nat.log_mono_right ha_le_n
        have h3 : (Nat.log 2 a : ℝ) ≤ Real.log n / Real.log 2 :=
          hmono.trans (nat_log_two_le_real_log_div (by omega))
        have hj_r : (j : ℝ) ≤ 0.5 * (n : ℝ) := by
          have : (2 * j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ n)
          linarith
        have h14 : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) :=
          Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        nlinarith
      exact stage1_log_factorial_le ha2 ha_le_n ha_half hlog_big hboot1
    have hsum : Real.log (M : ℕ) ≤ (Real.log n - 1.20) * (M.factorization 2 : ℝ) := by
      rw [log_list_prod_factorial, hv2_M_eq, list_sum_map_natCast]
      exact list_sum_map_le_mul hpt
    have hlog_sub_pos : 0 ≤ Real.log n - 1.20 := by linarith
    nlinarith
  -- Stage 2: `j ≤ 0.06 * log n`.
  have hj_le_small : (j : ℝ) ≤ 0.06 * Real.log n := by
    have hpt : ∀ a ∈ a₂ :: r, Real.log (a ! : ℕ) ≤ (0.03 * Real.log n) * ((a !).factorization 2 : ℝ) := by
      intro a ha
      have ha2 : 2 ≤ a := by have := hgt1 a ha; omega
      have hv2_a : (a !).factorization 2 ≤ M.factorization 2 := by
        rw [hv2_M_eq]; exact List.le_sum_of_mem (List.mem_map_of_mem ha)
      have ha3 : (a : ℝ) ≤ 3 * ((a !).factorization 2 : ℝ) := by
        exact_mod_cast le_three_mul_factorization_two_factorial ha2
      have hv2_r : ((a !).factorization 2 : ℝ) ≤ (M.factorization 2 : ℝ) := by exact_mod_cast hv2_a
      have ha_pow : (a : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := (by nlinarith : (a : ℝ) ≤ 15 * (Real.log n) ^ 2).trans hboot2
      have hlog_a : Real.log a ≤ (1 / 100 : ℝ) * Real.log n := by
        have := Real.log_le_log (by positivity) ha_pow
        rwa [Real.log_rpow (by exact_mod_cast (by omega : 0 < n))] at this
      have hfac_pow : (a ! : ℝ) ≤ (a : ℝ) ^ a := by exact_mod_cast Nat.factorial_le_pow a
      have hlog_fac : Real.log (a ! : ℕ) ≤ (a : ℝ) * Real.log a := by
        have := Real.log_le_log (by positivity) hfac_pow
        rwa [Real.log_pow] at this
      have ha_nonneg : 0 ≤ (a : ℝ) := by positivity
      nlinarith
    have hsum : Real.log (M : ℕ) ≤ (0.03 * Real.log n) * (M.factorization 2 : ℝ) := by
      rw [log_list_prod_factorial, hv2_M_eq, list_sum_map_natCast]
      exact list_sum_map_le_mul hpt
    have hj0 : 0 ≤ (j : ℝ) := by positivity
    nlinarith
  -- Deduce `a₂ ≤ 1.56 * log n`.
  have hv2_a₂ : (a₂ !).factorization 2 ≤ M.factorization 2 := by
    rw [hv2_M_eq]; exact List.le_sum_of_mem (List.mem_map_of_mem (by simp))
  have hv2_a₂_r : ((a₂ !).factorization 2 : ℝ) ≤ (M.factorization 2 : ℝ) := by exact_mod_cast hv2_a₂
  have ha₂_gt1 : 1 < a₂ := hgt1 a₂ (by simp)
  have ha₂_le_5log : (a₂ : ℝ) ≤ 5 * Real.log n := by
    have ha3 : (a₂ : ℝ) ≤ 3 * ((a₂ !).factorization 2 : ℝ) := by
      exact_mod_cast le_three_mul_factorization_two_factorial (by omega)
    nlinarith
  have hs2_a₂ : ((Nat.digits 2 a₂).sum : ℝ) ≤ 0.04 * Real.log n := by
    have h1 : ((Nat.digits 2 a₂).sum : ℝ) ≤ (Nat.log 2 a₂ : ℝ) + 1 := by
      exact_mod_cast digits_two_sum_le a₂
    have h2 : (Nat.log 2 a₂ : ℝ) ≤ Real.log a₂ / Real.log 2 :=
      nat_log_two_le_real_log_div (by omega)
    have h3 : Real.log a₂ ≤ Real.log (5 * Real.log n) :=
      Real.log_le_log (by positivity) ha₂_le_5log
    have h4 : Real.log a₂ / Real.log 2 ≤ Real.log (5 * Real.log n) / Real.log 2 :=
      div_le_div_of_nonneg_right h3 (by linarith)
    linarith
  have hleg : ((a₂ !).factorization 2 : ℝ) + ((Nat.digits 2 a₂).sum : ℝ) = (a₂ : ℝ) := by
    exact_mod_cast factorization_two_factorial_add_digits a₂
  linarith

/-! ### Boundedness of `n` for all solutions `(n, l) ∈ S` -/

/-- The core asymptotic bound: every solution `(n, l) ∈ S` has `n` bounded above. -/
theorem exists_bound_fst_mem_S : ∃ N₀ : ℕ, ∀ s ∈ S, s.1 ≤ N₀ := by
  obtain ⟨K, hK1, habc⟩ :=
    Theorems.Bridge.exists_max_abs_le_gcd_mul_radical_rpow (ε := 1 / 10) (by norm_num)
  have hlog_grow : ∀ᶠ n : ℕ in atTop,
      (10 ^ 6 : ℝ) ≤ Real.log n ∧
      (20 : ℝ) * (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) ∧
      (15 : ℝ) * (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) ∧
      Real.log K + 10 ≤ (0.5 : ℝ) * Real.log n ∧
      (80 : ℝ) < Real.log (0.05 * Real.log n) ∧
      Real.log (5 * Real.log n) / Real.log 2 + 2 ≤ (0.04 : ℝ) * Real.log n := by
    have h1 : ∀ᶠ n : ℕ in atTop, (10 ^ 6 : ℝ) ≤ Real.log n :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
    have h2 : ∀ᶠ n : ℕ in atTop, (20 : ℝ) * (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound
        (by norm_num : (0 : ℝ) < 1 / 5)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
        eventually_ge_atTop 2] with n hn hn2
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hpow0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by positivity) _
      simp only [Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hpow0] at hn
      have hsq := mul_self_le_mul_self hlog0 hn
      have hmul : (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
      nlinarith
    have h3 : ∀ᶠ n : ℕ in atTop, (15 : ℝ) * (Real.log n) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := by
      have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).bound
        (by norm_num : (0 : ℝ) < 1 / 4)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
        eventually_ge_atTop 2] with n hn hn2
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hpow0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 200) := Real.rpow_nonneg (by positivity) _
      simp only [Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hpow0] at hn
      have hsq := mul_self_le_mul_self hlog0 hn
      have hmul : (n : ℝ) ^ ((1 : ℝ) / 200) * (n : ℝ) ^ ((1 : ℝ) / 200) =
          (n : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]; norm_num
      nlinarith
    have h4 : ∀ᶠ n : ℕ in atTop, Real.log K + 10 ≤ (0.5 : ℝ) * Real.log n := by
      filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (2 * (Real.log K + 10)))] with n hn
      simp only [Function.comp_apply] at hn
      linarith
    have h6 : ∀ᶠ n : ℕ in atTop, (80 : ℝ) < Real.log (0.05 * Real.log n) := by
      have hlin : Tendsto (fun n : ℕ ↦ 0.05 * Real.log n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      exact (tendsto_log_atTop.comp hlin).eventually (eventually_gt_atTop 80)
    have h7 : ∀ᶠ n : ℕ in atTop,
        Real.log (5 * Real.log n) / Real.log 2 + 2 ≤ (0.04 : ℝ) * Real.log n := by
      have hdiv := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
        (by norm_num : (0 : ℝ) < 0.005)
      have hlin : Tendsto (fun n : ℕ ↦ 5 * Real.log n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [hlin.eventually hdiv, h1] with n hn hbig
      have hpos : 0 < 5 * Real.log n := by linarith
      have hlog0 : 0 ≤ Real.log (5 * Real.log n) := Real.log_nonneg (by linarith)
      simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_pos hpos] at hn
      have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hstep : Real.log (5 * Real.log n) / Real.log 2 ≤ 0.005 * (5 * Real.log n) / 0.69 :=
        div_le_div₀ (by positivity) hn (by norm_num) hlog2_gt.le
      have hnum : (0.005 : ℝ) * (5 * Real.log n) / 0.69 ≤ 0.037 * Real.log n := by
        rw [div_le_iff₀ (by norm_num)]
        linarith
      linarith
    filter_upwards [h1, h2, h3, h4, h6, h7] with n h1 h2 h3 h4 h6 h7
    exact ⟨h1, h2, h3, h4, h6, h7⟩
  obtain ⟨N₀, hN₀⟩ := hlog_grow.exists_forall_of_atTop
  refine ⟨max N₀ 300, fun ⟨n, l⟩ hs ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hn_N₀ : N₀ ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hgt)
  have hn300 : 300 ≤ n := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hgt)
  obtain ⟨hlog_big, hboot1, hboot2, hK_small, hlog_a2_kill, hlog_s2⟩ := hN₀ n hn_N₀
  obtain ⟨hprod, hpair, hhead, hgt1⟩ := hs
  -- Decompose `l = a₁ :: a₂ :: r`.
  rcases l with _ | ⟨a₁, t⟩
  · simp only [List.map_nil, List.prod_nil] at hprod
    have h2 : 2 ≤ n ! := Nat.factorial_le (by omega : 2 ≤ n)
    omega
  simp only [List.headI_cons] at hhead
  have ha₁_gt1 : 1 < a₁ := hgt1 a₁ (by simp)
  have ht_le_a₁ : ∀ a ∈ t, a ≤ a₁ := (List.pairwise_cons.mp hpair).1
  rcases t with _ | ⟨a₂, r⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
    have hlt : a₁ ! < n ! := (Nat.factorial_lt (by omega)).mpr (by omega)
    omega
  have ha₂_gt1 : 1 < a₂ := hgt1 a₂ (by simp)
  have hr_le_a₂ : ∀ a ∈ a₂ :: r, a ≤ a₂ := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | har
    · exact le_rfl
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 a har
  -- Bertrand's postulate gives `n / 2 < a₁`.
  obtain ⟨p_bert, hp_bert, hlt_bert, hle_bert⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hp_dvd : p_bert ∣ ((a₁ :: a₂ :: r).map Nat.factorial).prod := by
    rw [← hprod]
    exact hp_bert.dvd_factorial.mpr (hle_bert.trans (Nat.mul_div_le n 2))
  obtain ⟨a_bert, ha_bert, hp_le_a⟩ := prime_le_of_dvd_list_prod_factorial hp_bert hp_dvd
  have ha_le_a₁ : a_bert ≤ a₁ := by
    rcases List.mem_cons.mp ha_bert with rfl | ht'
    · exact le_rfl
    · exact ht_le_a₁ a_bert ht'
  have ha₁_gt_half : n / 2 < a₁ := lt_of_lt_of_le hlt_bert (hp_le_a.trans ha_le_a₁)
  set j := n - a₁
  have hj_lt_half : 2 * j < n := by omega
  set M := ((a₂ :: r).map Nat.factorial).prod
  have hM_eq : n ! = a₁ ! * M := by simpa [M] using hprod
  have hM_pos : 0 < M := by
    refine Nat.pos_of_ne_zero (List.prod_ne_zero ?_)
    intro h0
    obtain ⟨x, -, hx⟩ := List.mem_map.mp h0
    exact Nat.factorial_ne_zero x hx
  have hM_consec : M = ∏ k ∈ Finset.Ioc a₁ n, k := by
    have hfac (u : ℕ) : u ! = ∏ k ∈ Finset.Ioc 0 u, k := by
      induction u with
      | zero => simp
      | succ u ih =>
        rw [Nat.factorial_succ, ih, Finset.prod_Ioc_succ_top (Nat.zero_le u), mul_comm]
    have hsplit : n ! = a₁ ! * ∏ k ∈ Finset.Ioc a₁ n, k := by
      rw [hfac n, hfac a₁, ← Finset.prod_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
        Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a₁) (by omega : a₁ ≤ n)]
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a₁) (hM_eq.symm.trans hsplit)
  have hM_ge : (n / 2) ^ j ≤ M := by
    rw [hM_consec]
    calc (n / 2) ^ j = ∏ _k ∈ Finset.Ioc a₁ n, (n / 2) := by rw [Finset.prod_const, Nat.card_Ioc]
      _ ≤ ∏ k ∈ Finset.Ioc a₁ n, k := by
          refine Finset.prod_le_prod fun k hk ↦ ?_
          have := (Finset.mem_Ioc.mp hk).1
          omega
  have hM_le : M ≤ n ^ j := by
    rw [hM_consec]
    calc ∏ k ∈ Finset.Ioc a₁ n, k ≤ ∏ _k ∈ Finset.Ioc a₁ n, n :=
          Finset.prod_le_prod fun k hk ↦ (Finset.mem_Ioc.mp hk).2
      _ = n ^ j := by rw [Finset.prod_const, Nat.card_Ioc]
  have ha₂_le_156 : (a₂ : ℝ) ≤ 1.56 * Real.log n :=
    bootstrap_a2_le hn300 (by omega) hj_lt_half (fun a ha ↦ hgt1 a (by simp [ha])) ht_le_a₁
      hM_eq hM_ge hlog_big hboot1 hboot2 hlog_s2
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  -- Split on `j ≤ 4` (killed by `(n - 1) + 1 = n`) vs `5 ≤ j` (killed by PTE cubic).
  by_cases hj4 : j ≤ 4
  · have ha₂_fac_le : a₂ ! ≤ n ^ 4 := by
      have hdvd : a₂ ! ∣ M := by
        simp only [M, List.map_cons, List.prod_cons]
        exact dvd_mul_right _ _
      exact (Nat.le_of_dvd hM_pos hdvd).trans (hM_le.trans (Nat.pow_le_pow_right (by omega) hj4))
    have ha₂_tiny : (a₂ : ℝ) ≤ 0.12 * Real.log n := by
      by_contra hgt_a₂
      push Not at hgt_a₂
      have hhalf_ge : 0.055 * Real.log n ≤ ((a₂ / 2 : ℕ) : ℝ) := by
        have hnat : a₂ ≤ 2 * (a₂ / 2) + 1 := by omega
        have hcast : (a₂ : ℝ) ≤ 2 * ((a₂ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have hhalf_pos : (0 : ℝ) < ((a₂ / 2 : ℕ) : ℝ) := by linarith
      have hpow_le : ((a₂ / 2 : ℕ) : ℝ) ^ (a₂ / 2) ≤ (n : ℝ) ^ 4 := by
        exact_mod_cast (half_pow_half_le_factorial a₂).trans ha₂_fac_le
      have hlog_pow := Real.log_le_log (pow_pos hhalf_pos _) hpow_le
      rw [Real.log_pow, Real.log_pow] at hlog_pow
      have hlog_half : Real.log (0.05 * Real.log n) ≤ Real.log ((a₂ / 2 : ℕ) : ℝ) :=
        Real.log_le_log (by linarith) (by linarith)
      have h80 : (80 : ℝ) < Real.log ((a₂ / 2 : ℕ) : ℝ) := lt_of_lt_of_le hlog_a2_kill hlog_half
      nlinarith
    have hprod_dvd_M : (n - 1) * n ∣ M := by
      rw [hM_consec]
      have hsub : ({n - 1, n} : Finset ℕ) ⊆ Finset.Ioc a₁ n := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_Ioc]
        omega
      simpa [show n - 1 ≠ n by omega] using Finset.prod_dvd_prod_of_subset _ _ id hsub
    have hrad_le : radical ((n - 1) * 1 * n) ≤ 4 ^ a₂ := by
      simpa [mul_one] using radical_le_four_pow_of_dvd_prod_factorial hr_le_a₂ hprod_dvd_M
    have hbound := habc ((n - 1 : ℕ) : ℤ) 1 (n : ℤ) (by omega)
    have hgcd1 : (((n - 1 : ℕ) : ℤ).gcd (1 : ℤ)) = 1 := by simp
    have hrad_int : (radical (((n - 1 : ℕ) : ℤ) * 1 * (n : ℤ)) : ℤ) =
        (radical ((n - 1) * 1 * n) : ℕ) := by
      have hcast : (((n - 1 : ℕ) : ℤ) * 1 * (n : ℤ)) = (((n - 1) * 1 * n : ℕ) : ℤ) := by
        push_cast; ring
      rw [hcast, ← Int.radical_natAbs_eq_radical, Int.natAbs_natCast]
    have hn_le_max : (n : ℝ) ≤ ((max |((n - 1 : ℕ) : ℤ)| (max |(1 : ℤ)| |(n : ℤ)|) : ℤ) : ℝ) := by
      have : (n : ℤ) ≤ max |((n - 1 : ℕ) : ℤ)| (max |(1 : ℤ)| |(n : ℤ)|) :=
        le_trans (by simp) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact_mod_cast this
    have habc_n : (n : ℝ) ≤ K * ((4 : ℝ) ^ a₂) ^ (1 + 1 / 10 : ℝ) := by
      rw [hgcd1, hrad_int] at hbound
      simp only [Nat.cast_one, one_mul, Int.cast_natCast] at hbound
      have hrad_r : ((radical ((n - 1) * 1 * n) : ℕ) : ℝ) ≤ (4 : ℝ) ^ a₂ := by exact_mod_cast hrad_le
      have hstep := Real.rpow_le_rpow (by positivity) hrad_r (by norm_num : (0 : ℝ) ≤ 1 + 1 / 10)
      calc (n : ℝ) ≤ ((max |((n - 1 : ℕ) : ℤ)| (max |(1 : ℤ)| |(n : ℤ)|) : ℤ) : ℝ) := hn_le_max
        _ ≤ K * ((radical ((n - 1) * 1 * n) : ℕ) : ℝ) ^ (1 + 1 / 10 : ℝ) := hbound
        _ ≤ K * ((4 : ℝ) ^ a₂) ^ (1 + 1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hstep (by linarith)
    have hlog_abc := Real.log_le_log (by positivity) habc_n
    rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow (by positivity),
      Real.log_pow, hlog4] at hlog_abc
    nlinarith
  · push Not at hj4
    set m := n - 4
    have hfour_dvd : m * (m + 1) * (m + 3) * (m + 4) ∣ M := by
      rw [hM_consec]
      have hsub : ({m, m + 1, m + 3, m + 4} : Finset ℕ) ⊆ Finset.Ioc a₁ n := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_Ioc]
        omega
      have hprod_eq : ∏ x ∈ ({m, m + 1, m + 3, m + 4} : Finset ℕ), x =
          m * (m + 1) * (m + 3) * (m + 4) := by
        have h1 : m ∉ ({m + 1, m + 3, m + 4} : Finset ℕ) := by simp
        have h2 : m + 1 ∉ ({m + 3, m + 4} : Finset ℕ) := by simp
        have h3 : m + 3 ∉ ({m + 4} : Finset ℕ) := by simp
        rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
          Finset.prod_singleton]
        ring
      simpa [hprod_eq] using Finset.prod_dvd_prod_of_subset _ _ id hsub
    set A := m * (m + 3) ^ 2
    set B := 4
    set C := (m + 1) ^ 2 * (m + 4)
    have hpte : A + B = C := by simp only [A, B, C]; ring
    have hrad_pte : radical (A * B * C) ≤ 4 ^ a₂ := by
      refine (Nat.le_of_dvd (primorial_pos a₂) ?_).trans (primorial_le_four_pow a₂)
      rw [Nat.radical_dvd_iff (primorial_ne_zero a₂), primeFactors_primorial]
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ A * B * C := Nat.dvd_of_mem_primeFactors hp
      have hpa₂ : p ≤ a₂ := by
        have hor : (p ∣ m ∨ p ∣ m + 3) ∨ p ∣ 4 ∨ (p ∣ m + 1 ∨ p ∣ m + 4) := by
          rcases hprime.dvd_mul.mp hpd with hAB | hC
          · rcases hprime.dvd_mul.mp hAB with hA | hB
            · left
              rcases hprime.dvd_mul.mp hA with hm_d | hm3_d
              · exact Or.inl hm_d
              · exact Or.inr (hprime.dvd_of_dvd_pow hm3_d)
            · exact Or.inr (Or.inl hB)
          · right; right
            rcases hprime.dvd_mul.mp hC with hm1_d | hm4_d
            · exact Or.inl (hprime.dvd_of_dvd_pow hm1_d)
            · exact Or.inr hm4_d
        rcases hor with (hd | hd) | hd | (hd | hd)
        · obtain ⟨a, ha, hpa⟩ := prime_le_of_dvd_list_prod_factorial hprime
            (hd.trans (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) hfour_dvd))
          exact hpa.trans (hr_le_a₂ a ha)
        · obtain ⟨a, ha, hpa⟩ := prime_le_of_dvd_list_prod_factorial hprime
            (hd.trans (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hfour_dvd))
          exact hpa.trans (hr_le_a₂ a ha)
        · have hp2 : p = 2 := by
            have : p ∣ 2 ^ 2 := by simpa using hd
            exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow this)
          omega
        · obtain ⟨a, ha, hpa⟩ := prime_le_of_dvd_list_prod_factorial hprime
            (hd.trans (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) hfour_dvd))
          exact hpa.trans (hr_le_a₂ a ha)
        · obtain ⟨a, ha, hpa⟩ := prime_le_of_dvd_list_prod_factorial hprime
            (hd.trans (dvd_trans (dvd_mul_left _ _) hfour_dvd))
          exact hpa.trans (hr_le_a₂ a ha)
      exact Nat.mem_primesLE.mpr ⟨hpa₂, hprime⟩
    have hbound := habc (A : ℤ) (B : ℤ) (C : ℤ) (by exact_mod_cast hpte)
    have hgcd_le4 : ((A : ℤ).gcd (B : ℤ)) ≤ 4 := Nat.gcd_le_right _ (by norm_num)
    have hrad_int : (radical ((A : ℤ) * (B : ℤ) * (C : ℤ)) : ℤ) = (radical (A * B * C) : ℕ) := by
      have hcast : ((A : ℤ) * (B : ℤ) * (C : ℤ)) = ((A * B * C : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, ← Int.radical_natAbs_eq_radical, Int.natAbs_natCast]
    have hC_le_max : (C : ℝ) ≤ ((max |(A : ℤ)| (max |(B : ℤ)| |(C : ℤ)|) : ℤ) : ℝ) := by
      have : (C : ℤ) ≤ max |(A : ℤ)| (max |(B : ℤ)| |(C : ℤ)|) :=
        le_trans (by simp) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact_mod_cast this
    have hC_ge : ((n : ℝ) / 2) ^ 3 ≤ (C : ℝ) := by
      have hm1 : (n : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
        have : (n : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (m + 1))
        linarith
      have hm4 : (n : ℝ) / 2 ≤ ((m + 4 : ℕ) : ℝ) := by
        have : (n : ℝ) ≤ 2 * ((m + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (m + 4))
        linarith
      have hCr : (C : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 4 : ℕ) : ℝ) := by
        simp only [C]; push_cast; ring
      rw [hCr]
      have hsq : ((n : ℝ) / 2) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm1 2
      calc ((n : ℝ) / 2) ^ 3 = ((n : ℝ) / 2) ^ 2 * ((n : ℝ) / 2) := by ring
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 4 : ℕ) : ℝ) :=
          mul_le_mul hsq hm4 (by positivity) (by positivity)
    have hrad_prod_le : (((A : ℤ).gcd (B : ℤ) * radical (A * B * C) : ℕ) : ℝ) ≤ 4 * (4 : ℝ) ^ a₂ := by
      exact_mod_cast Nat.mul_le_mul hgcd_le4 hrad_pte
    have habc_C : ((n : ℝ) / 2) ^ 3 ≤ K * (4 * (4 : ℝ) ^ a₂) ^ (1 + 1 / 10 : ℝ) := by
      rw [hrad_int] at hbound
      have hcast_eq : ((((A : ℤ).gcd (B : ℤ) : ℤ) * (radical (A * B * C) : ℕ) : ℤ) : ℝ) =
          (((A : ℤ).gcd (B : ℤ) * radical (A * B * C) : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast_eq] at hbound
      have hstep := Real.rpow_le_rpow (by positivity) hrad_prod_le (by norm_num : (0 : ℝ) ≤ 1 + 1 / 10)
      calc ((n : ℝ) / 2) ^ 3 ≤ (C : ℝ) := hC_ge
        _ ≤ ((max |(A : ℤ)| (max |(B : ℤ)| |(C : ℤ)|) : ℤ) : ℝ) := hC_le_max
        _ ≤ K * (((A : ℤ).gcd (B : ℤ) * radical (A * B * C) : ℕ) : ℝ) ^ (1 + 1 / 10 : ℝ) := hbound
        _ ≤ K * (4 * (4 : ℝ) ^ a₂) ^ (1 + 1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hstep (by linarith)
    have hlog_abc := Real.log_le_log (by positivity) habc_C
    rw [Real.log_pow, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by linarith) (by positivity), Real.log_rpow (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, hlog4] at hlog_abc
    nlinarith

/-- **Formal proof (over abc-lean, no further hypotheses) of Erdős Problem #373.** The equation `n! = a₁! a₂! ⋯ aₖ!` with
`n - 1 > a₁ ≥ a₂ ≥ ⋯ ≥ aₖ ≥ 2` has only finitely many solutions. -/
theorem erdos_373 : S.Finite := by
  obtain ⟨N₀, hN₀⟩ := exists_bound_fst_mem_S
  have hsub : S ⊆ Set.Iic N₀ ×ˢ
      {l : List ℕ | l.length ≤ N₀ ! ∧ ∀ a ∈ l, a ≤ N₀} := by
    rintro ⟨n, l⟩ hs
    have hn : n ≤ N₀ := hN₀ (n, l) hs
    obtain ⟨hprod, hpair, hhead, hgt1⟩ := hs
    refine ⟨hn, ?_, ?_⟩
    · have h2pow : 2 ^ l.length ≤ (l.map Nat.factorial).prod := by
        clear hprod hpair hhead
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
          have ha2 : 2 ≤ a ! := by
            have := Nat.factorial_le (by have := hgt1 a (by simp); omega : 2 ≤ a)
            simpa using this
          have iht := ih fun b hb ↦ hgt1 b (by simp [hb])
          rw [mul_comm (2 ^ t.length) 2]
          exact Nat.mul_le_mul ha2 iht
      have hlen_le : l.length ≤ 2 ^ l.length := Nat.lt_two_pow_self.le
      exact hlen_le.trans (h2pow.trans (hprod ▸ Nat.factorial_le hn))
    · intro a ha
      rcases l with _ | ⟨a₁, t⟩
      · simp at ha
      simp only [List.headI_cons] at hhead
      rcases List.mem_cons.mp ha with rfl | hat
      · omega
      · have hle := (List.pairwise_cons.mp hpair).1 a hat
        omega
  have hlists_fin : {l : List ℕ | l.length ≤ N₀ ! ∧ ∀ a ∈ l, a ≤ N₀}.Finite := by
    let F : Finset (List ℕ) :=
      (Finset.range (N₀ ! + 1)).biUnion fun k ↦
        (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic N₀).image (fun f ↦ List.ofFn f)
    refine F.finite_toSet.subset ?_
    rintro l ⟨hlen, hmem⟩
    simp only [F, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio,
      Finset.coe_image, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Iic]
    refine ⟨l.length, by omega, fun i ↦ l.get i, fun i ↦ hmem _ (List.get_mem l i), ?_⟩
    exact List.ofFn_get l
  exact ((Set.finite_Iic N₀).prod hlists_fin).subset hsub

/-! ### Non-vacuity and sharpness controls -/

/-- Non-vacuity control: all four classical solutions `(9, [7,3,3,2])`, `(10, [7,6])`,
`(10, [7,5,3])`, and `(16, [14,5,2])` belong to `S`. -/
theorem classical_solutions_mem_S :
    (9, [7, 3, 3, 2]) ∈ S ∧ (10, [7, 6]) ∈ S ∧ (10, [7, 5, 3]) ∈ S ∧ (16, [14, 5, 2]) ∈ S := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Sharpness control: relaxing the strict inequality `l.headI < n - 1` to `l.headI ≤ n - 1`
produces the infinite trivial family `(k!, [k! - 1, k])` for all `k ≥ 3`. -/
theorem relaxed_threshold_infinite :
    {(n, l) : ℕ × List ℕ | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·) ∧
      l.headI ≤ n - 1 ∧ ∀ a ∈ l, 1 < a}.Infinite := by
  let f : ℕ → ℕ × List ℕ := fun k ↦ ((k + 3) !, [((k + 3) !) - 1, k + 3])
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : (a + 3) ! = (b + 3) ! := congrArg Prod.fst hab
    have h2 : a + 3 = b + 3 := (Nat.factorial_inj (by omega)).mp h1
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  have hfk : k + 3 < (k + 3) ! := by
    have h2 : 2 * (k + 3) ≤ (k + 3) ! := by
      clear hinj f
      induction k with
      | zero => norm_num [Nat.factorial]
      | succ m ih =>
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.factorial_succ]
        calc 2 * (m + 3 + 1) = (m + 3 + 1) * 2 := by ring
          _ ≤ (m + 3 + 1) * (m + 3) ! := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hsucc : (((k + 3) !) - 1) + 1 = (k + 3) ! := by omega
    have hfac := Nat.factorial_succ (((k + 3) !) - 1)
    rw [hsucc] at hfac
    rw [hfac, mul_comm]
  · exact List.pairwise_pair.mpr (by omega)
  · simp
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> omega

end Erdos373
