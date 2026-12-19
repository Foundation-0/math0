import Mathlib.NumberTheory.Wilson
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Erdős Problem #1073: machine-checked partial results

`A(x) = #{u < x : u composite, u ∣ n! + 1 for some n}`.  The open question asks
whether `A(x) ≤ x^{o(1)}`.  None of the results below settles it.  They give:

* `lt_of_prime_dvd`, `lt_minFac`, `sq_le_of_composite`: the reduction
  `u ∣ n! + 1`, `u` composite ⟹ every prime factor of `u` exceeds `n` and
  `(n+1)^2 ≤ u` (so only `n < √x` matter);
* `wilson_composite`, `composite_set_infinite`, `wilson_count_le`: the Wilson
  family `u_p = (p-1)! + 1` (p ≥ 5 prime) gives infinitely many qualifying
  composites, injectively in `p`, so `A(x) ≥ #{p ≥ 5 prime : (p-1)!+1 < x}`;
* `pair_count_le`: the Wilson pair criterion `A(x) ≥ |P|` for any set `P` of
  primes each having a cofactor `q > 1` with `p q ∣ (p-1)! + 1`, `p q < x`;
* `reflection`, `reflection_iff`: for a prime `p` and `n + j + 1 = p`,
  `n! ≡ -1 (mod p)` iff `j! ≡ (-1)^j (mod p)`.
-/

open Nat

namespace Erdos1073Partial

/-- Every prime factor of a divisor of `n! + 1` exceeds `n`. -/
theorem lt_of_prime_dvd {u n p : ℕ} (hp : p.Prime) (hpu : p ∣ u) (hu : u ∣ n ! + 1) :
    n < p := by
  by_contra h
  have h1 : p ∣ n ! := Nat.dvd_factorial hp.pos (Nat.not_lt.mp h)
  have h2 : p ∣ n ! + 1 := dvd_trans hpu hu
  have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

theorem lt_minFac {u n : ℕ} (hu1 : u ≠ 1) (hu : u ∣ n ! + 1) : n < u.minFac :=
  lt_of_prime_dvd (Nat.minFac_prime hu1) (Nat.minFac_dvd u) hu

/-- Reduction: a composite divisor `u` of `n! + 1` satisfies `(n+1)^2 ≤ u`. -/
theorem sq_le_of_composite {u n : ℕ} (h1 : 1 < u) (hnp : ¬ u.Prime) (hu : u ∣ n ! + 1) :
    (n + 1) ^ 2 ≤ u := by
  have hm : n < u.minFac := lt_minFac (by omega) hu
  have hs : u.minFac ^ 2 ≤ u := Nat.minFac_sq_le_self (by omega) hnp
  calc (n + 1) ^ 2 ≤ u.minFac ^ 2 := Nat.pow_le_pow_left hm 2
    _ ≤ u := hs

theorem prime_dvd_wilson {p : ℕ} (hp : p.Prime) : p ∣ (p - 1)! + 1 := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.wilsons_lemma]
  ring

/-- The Wilson family: for a prime `p ≥ 5`, `(p-1)! + 1` is composite with least
prime factor `p`. -/
theorem wilson_composite {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p < (p - 1)! + 1 ∧ ¬ ((p - 1)! + 1).Prime ∧ ((p - 1)! + 1).minFac = p := by
  have hd := prime_dvd_wilson hp
  have hlt : p - 1 < (p - 1)! := Nat.lt_factorial_self (by omega)
  have hbig : p < (p - 1)! + 1 := by omega
  refine ⟨hbig, ?_, ?_⟩
  · intro hq
    rcases hq.eq_one_or_self_of_dvd p hd with h | h
    · exact hp.one_lt.ne' h
    · omega
  · apply le_antisymm
    · exact Nat.minFac_le_of_dvd hp.two_le hd
    · have := lt_minFac (u := (p - 1)! + 1) (n := p - 1) (by omega) dvd_rfl
      omega

/-- The qualifying set (composite `u` dividing some `n! + 1`) is infinite. -/
theorem composite_set_infinite :
    {u : ℕ | 1 < u ∧ ¬ u.Prime ∧ ∃ n, u ∣ n ! + 1}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 5)
  obtain ⟨hbig, hnp, -⟩ := wilson_composite hp (by omega)
  have hmem : (p - 1)! + 1 ∈ {u : ℕ | 1 < u ∧ ¬ u.Prime ∧ ∃ n, u ∣ n ! + 1} :=
    ⟨by omega, hnp, p - 1, dvd_rfl⟩
  have := hB hmem
  omega

/-- Quantitative Wilson bound:
`A(x) ≥ #{p < x : p prime, p ≥ 5, (p-1)! + 1 < x}`. -/
theorem wilson_count_le (x : ℕ) :
    ((Finset.range x).filter (fun p => p.Prime ∧ 5 ≤ p ∧ (p - 1)! + 1 < x)).card ≤
      {u : ℕ | 1 < u ∧ ¬ u.Prime ∧ (∃ n, u ∣ n ! + 1) ∧ u < x}.ncard := by
  set F := (Finset.range x).filter (fun p => p.Prime ∧ 5 ≤ p ∧ (p - 1)! + 1 < x)
  set S := {u : ℕ | 1 < u ∧ ¬ u.Prime ∧ (∃ n, u ∣ n ! + 1) ∧ u < x}
  have hfin : S.Finite := (Set.finite_lt_nat x).subset (fun u hu => hu.2.2.2)
  have hinj : Set.InjOn (fun p => (p - 1)! + 1) (F : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, F] at ha hb
    have ea := (wilson_composite ha.2.1 ha.2.2.1).2.2
    have eb := (wilson_composite hb.2.1 hb.2.2.1).2.2
    simp only at hab
    rw [← ea, ← eb, hab]
  have hsub : (fun p => (p - 1)! + 1) '' (F : Set ℕ) ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, F] at hp
    obtain ⟨hbig, hnp, -⟩ := wilson_composite hp.2.1 hp.2.2.1
    refine ⟨?_, hnp, ⟨p - 1, dvd_rfl⟩, hp.2.2.2⟩
    show 1 < (p - 1)! + 1
    omega
  calc F.card = (F : Set ℕ).ncard := (Set.ncard_coe_finset F).symm
    _ = ((fun p => (p - 1)! + 1) '' (F : Set ℕ)).ncard := (hinj.ncard_image).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hsub hfin

/-- Wilson pair criterion: if every `p ∈ P` is prime and has a cofactor `q p > 1`
with `p * q p ∣ (p-1)! + 1` and `p * q p < x`, then `A(x) ≥ |P|` (the moduli
`p * q p` are distinct because their least prime factor is `p`). -/
theorem pair_count_le (x : ℕ) (P : Finset ℕ) (q : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 1 < q p ∧ p * q p ∣ (p - 1)! + 1 ∧ p * q p < x) :
    P.card ≤ {u : ℕ | 1 < u ∧ ¬ u.Prime ∧ (∃ n, u ∣ n ! + 1) ∧ u < x}.ncard := by
  set S := {u : ℕ | 1 < u ∧ ¬ u.Prime ∧ (∃ n, u ∣ n ! + 1) ∧ u < x}
  have hfin : S.Finite := (Set.finite_lt_nat x).subset (fun u hu => hu.2.2.2)
  have hmin : ∀ p ∈ P, (p * q p).minFac = p := by
    intro p hp
    obtain ⟨hpr, hq, hd, -⟩ := hP p hp
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd hpr.two_le (Dvd.intro _ rfl)
    · have hne : p * q p ≠ 1 := by
        intro h; have := Nat.eq_one_of_mul_eq_one_right h; exact hpr.one_lt.ne' this
      have := lt_of_prime_dvd (Nat.minFac_prime hne) (Nat.minFac_dvd _) hd
      omega
  have hinj : Set.InjOn (fun p => p * q p) (P : Set ℕ) := by
    intro a ha b hb hab
    have ea := hmin a ha
    have eb := hmin b hb
    simp only at hab
    rw [← ea, ← eb, hab]
  have hsub : (fun p => p * q p) '' (P : Set ℕ) ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hpr, hq, hd, hx⟩ := hP p hp
    have h2 := hpr.two_le
    refine ⟨?_, ?_, ⟨p - 1, hd⟩, hx⟩
    · show 1 < p * q p
      nlinarith
    · intro hpq
      rcases hpq.eq_one_or_self_of_dvd p (Dvd.intro _ rfl) with h | h
      · omega
      · have : p * q p = p * 1 := by rw [mul_one]; exact h.symm
        have := Nat.eq_of_mul_eq_mul_left (by omega) this
        omega
  calc P.card = (P : Set ℕ).ncard := (Set.ncard_coe_finset P).symm
    _ = ((fun p => p * q p) '' (P : Set ℕ)).ncard := (hinj.ncard_image).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hsub hfin

/-- Reflection identity: for a prime `p` and `n + j + 1 = p`,
`n! · (-1)^j · j! ≡ -1 (mod p)`. -/
theorem reflection {p : ℕ} [Fact p.Prime] :
    ∀ j n : ℕ, n + j + 1 = p → (n ! : ZMod p) * ((-1) ^ j * (j ! : ZMod p)) = -1 := by
  intro j
  induction j with
  | zero =>
    intro n h
    have hn : n = p - 1 := by omega
    subst hn
    simp [ZMod.wilsons_lemma]
  | succ j ih =>
    intro n h
    have H := ih (n + 1) (by omega)
    have key : ((n : ZMod p) + 1) = -((j : ZMod p) + 1) := by
      have h0 : ((n + 1 + (j + 1) : ℕ) : ZMod p) = 0 := by
        rw [show n + 1 + (j + 1) = p by omega]
        exact ZMod.natCast_self p
      push_cast at h0
      linear_combination h0
    rw [Nat.factorial_succ] at H
    rw [Nat.factorial_succ j]
    push_cast at H ⊢
    rw [key] at H
    linear_combination H

/-- For a prime `p > n` with `j = p - 1 - n`: `p ∣ n! + 1 ↔ j! ≡ (-1)^j (mod p)`. -/
theorem reflection_iff {p n j : ℕ} [Fact p.Prime] (h : n + j + 1 = p) :
    (n ! : ZMod p) = -1 ↔ (j ! : ZMod p) = (-1) ^ j := by
  have R := reflection j n h
  have hsq : ((-1 : ZMod p) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  constructor
  · intro hn
    rw [hn] at R
    linear_combination (-((-1 : ZMod p) ^ j)) * R + (-((j ! : ZMod p))) * hsq
  · intro hj
    linear_combination R + (-((n ! : ZMod p) * (-1) ^ j)) * hj + (-(n ! : ZMod p)) * hsq

#print axioms lt_of_prime_dvd
#print axioms sq_le_of_composite
#print axioms wilson_composite
#print axioms composite_set_infinite
#print axioms wilson_count_le
#print axioms pair_count_le
#print axioms reflection
#print axioms reflection_iff

end Erdos1073Partial
