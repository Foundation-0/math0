import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Savings in the least binomial gcd (Erdős 700)

For `1 < k ≤ n / 2` write `G(n,k) = gcd(n, C(n,k))`. Erdős 700 studies
`f(n) = min_k G(n,k)`. The *saving* at `k` is `n / G(n,k)`, so `n / f(n)` is the
largest saving.

Proved here:

* `div_gcd_dvd_choose`: `n / gcd(n,k)` divides `C(n,k)` when `0 < k`.
* `saving_dvd_gcd`: the saving at `k` divides `gcd(n,k)`.
* `pow_dvd_of_not_dvd_choose`: if `p ^ a ∣ n` and the prime `p` does not divide
  `C(n,k)`, then `p ^ a ∣ k`.
* `choose_pow_mul_modEq`: `C(p^a m, p^a) ≡ m (mod p)` for every prime `p`.
* `gcd_choose_unitary`: if `p ∤ m` then `G(p^a m, p^a) = m`.
* `exists_index_unitary`: hence `f(n) ≤ n / q` for every unitary prime-power
  divisor `q` of `n` other than `n` itself.
* `saving_of_absent_pair`: two distinct primes of `n` absent from `C(n,k)` give a
  saving divisible by their product.
-/

namespace BinomialGcd

/-- `n / gcd(n,k)` divides `C(n,k)`, from `k * C(n,k) = n * C(n-1,k-1)`. -/
theorem div_gcd_dvd_choose (n k : ℕ) (hk : 0 < k) :
    n / Nat.gcd n k ∣ n.choose k := by
  have hg : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hk
  have hdiv : n ∣ n.choose k * k := by
    rcases n with _ | m
    · exact ⟨0, by simp [Nat.choose_eq_zero_of_lt hk]⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact ⟨m.choose j, by rw [Nat.add_one_mul_choose_eq]⟩
  have hcop : Nat.Coprime (n / Nat.gcd n k) (k / Nat.gcd n k) :=
    Nat.coprime_div_gcd_div_gcd hg
  have h2 : n / Nat.gcd n k ∣ n.choose k * (k / Nat.gcd n k) := by
    obtain ⟨c, hc⟩ := hdiv
    refine ⟨c, Nat.eq_of_mul_eq_mul_right hg ?_⟩
    calc n.choose k * (k / Nat.gcd n k) * Nat.gcd n k
        = n.choose k * (k / Nat.gcd n k * Nat.gcd n k) := by rw [Nat.mul_assoc]
      _ = n.choose k * k := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right n k)]
      _ = n * c := hc
      _ = (n / Nat.gcd n k * Nat.gcd n k) * c := by
            rw [Nat.div_mul_cancel (Nat.gcd_dvd_left n k)]
      _ = n / Nat.gcd n k * c * Nat.gcd n k := by ring
  exact hcop.dvd_of_dvd_mul_right h2

theorem div_gcd_dvd_gcd_choose (n k : ℕ) (hk : 0 < k) :
    n / Nat.gcd n k ∣ Nat.gcd n (n.choose k) :=
  Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n k)) (div_gcd_dvd_choose n k hk)

/-- The saving at `k` divides `gcd(n,k)`. -/
theorem saving_dvd_gcd (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    n / Nat.gcd n (n.choose k) ∣ Nat.gcd n k := by
  set g := Nat.gcd n k
  set y := Nat.gcd n (n.choose k)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hk
  have hx : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n k)) hg
  obtain ⟨t, ht⟩ := div_gcd_dvd_gcd_choose n k hk
  have hy : y ∣ n := Nat.gcd_dvd_left _ _
  have hny : n = y * (n / y) := (Nat.mul_div_cancel' hy).symm
  have hng : n = g * (n / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)).symm
  refine ⟨t, ?_⟩
  have : (n / g) * g = (n / g) * (t * (n / y)) := by
    calc (n / g) * g = n := by rw [Nat.mul_comm]; exact hng.symm
      _ = y * (n / y) := hny
      _ = (n / g) * (t * (n / y)) := by
            have ht' : y = n / g * t := ht
            nth_rewrite 1 [ht']; ring
  have := Nat.eq_of_mul_eq_mul_left hx this
  rw [this, Nat.mul_comm]

/-- If `p ^ a ∣ n` and the prime `p` does not divide `C(n,k)`, then `p ^ a ∣ k`. -/
theorem pow_dvd_of_not_dvd_choose (n k p a : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hpa : p ^ a ∣ n) (hpC : ¬ p ∣ n.choose k) : p ^ a ∣ k := by
  have hnot : ¬ p ∣ n / Nat.gcd n k := fun h => hpC (h.trans (div_gcd_dvd_choose n k hk))
  have hcop : Nat.Coprime (p ^ a) (n / Nat.gcd n k) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hnot)
  have h1 : p ^ a ∣ Nat.gcd n k * (n / Nat.gcd n k) := by
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)]
  exact (hcop.dvd_of_dvd_mul_right h1).trans (Nat.gcd_dvd_right n k)

/-- Lucas at the index `p ^ a`: `C(p^a m, p^a) ≡ m (mod p)`. -/
theorem choose_pow_mul_modEq (p : ℕ) [Fact p.Prime] (a m : ℕ) :
    (p ^ a * m).choose (p ^ a) ≡ m [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := p ^ (a + 1) * m) (k := p ^ (a + 1)) (p := p)
    have e1 : p ^ (a + 1) * m = p * (p ^ a * m) := by ring
    have e2 : p ^ (a + 1) = p * p ^ a := by ring
    rw [e1, e2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp,
      Nat.mul_div_cancel_left _ hp, Nat.choose_zero_right, Nat.one_mul] at h
    rw [e1, e2]
    exact h.trans ih

/-- The kicker: if the prime `p` does not divide `m`, then
`gcd(p^a m, C(p^a m, p^a)) = m`. -/
theorem gcd_choose_unitary (p a m : ℕ) (hp : p.Prime) (hm : ¬ p ∣ m) :
    Nat.gcd (p ^ a * m) ((p ^ a * m).choose (p ^ a)) = m := by
  have : Fact p.Prime := ⟨hp⟩
  set C := (p ^ a * m).choose (p ^ a)
  have hpC : ¬ p ∣ C := by
    intro h
    apply hm
    have hmod : C % p = m % p := choose_pow_mul_modEq p a m
    have h0 : C % p = 0 := Nat.mod_eq_zero_of_dvd h
    exact Nat.dvd_of_mod_eq_zero (hmod ▸ h0)
  have hmC : m ∣ C := by
    have hk : 0 < p ^ a := pow_pos hp.pos a
    have := div_gcd_dvd_choose (p ^ a * m) (p ^ a) hk
    rwa [Nat.gcd_comm, Nat.gcd_mul_right_right, Nat.mul_div_cancel_left _ hk] at this
  have hcop : Nat.Coprime (p ^ a) m :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  have hcopC : Nat.Coprime (p ^ a) C :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hpC)
  rw [Nat.gcd_comm, Nat.Coprime.gcd_mul _ hcop, Nat.Coprime.gcd_eq_one hcopC.symm,
    Nat.gcd_eq_right hmC, Nat.one_mul]

/-- Hence every unitary prime-power divisor `q = p^a` (`a ≥ 1`) of `n = q m` with
`m ≥ 2` yields an admissible index `1 < k ≤ n/2` with `gcd(n, C(n,k)) = n / q`,
so `f(n) ≤ n / q`. -/
theorem exists_index_unitary (p a m : ℕ) (hp : p.Prime) (ha : 0 < a) (hm2 : 2 ≤ m)
    (hm : ¬ p ∣ m) :
    ∃ k, 1 < k ∧ k ≤ p ^ a * m / 2 ∧
      Nat.gcd (p ^ a * m) ((p ^ a * m).choose k) = p ^ a * m / p ^ a := by
  have hq : 0 < p ^ a := pow_pos hp.pos a
  refine ⟨p ^ a, ?_, ?_, ?_⟩
  · calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    exact Nat.mul_le_mul_left _ hm2
  · rw [Nat.mul_div_cancel_left _ hq]
    exact gcd_choose_unitary p a m hp hm

/-- Two distinct primes of `n`, both absent from `C(n,k)`, give a saving divisible by
their product. -/
theorem saving_of_absent_pair (n k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n)
    (hpC : ¬ p ∣ n.choose k) (hqC : ¬ q ∣ n.choose k) :
    p * q ∣ n / Nat.gcd n (n.choose k) := by
  set g := Nat.gcd n (n.choose k)
  have hgdvd : g ∣ n := Nat.gcd_dvd_left _ _
  have hpg : Nat.Coprime p g := (Nat.Prime.coprime_iff_not_dvd hp).2
    (fun h => hpC (h.trans (Nat.gcd_dvd_right _ _)))
  have hqg : Nat.Coprime q g := (Nat.Prime.coprime_iff_not_dvd hq).2
    (fun h => hqC (h.trans (Nat.gcd_dvd_right _ _)))
  have hcop : Nat.Coprime (p * q) g := Nat.Coprime.mul_left hpg hqg
  have hpqn : p * q ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq) hpn hqn
  have : p * q ∣ g * (n / g) := by rwa [Nat.mul_div_cancel' hgdvd]
  exact hcop.dvd_of_dvd_mul_left this

end BinomialGcd

#print axioms BinomialGcd.div_gcd_dvd_choose
#print axioms BinomialGcd.div_gcd_dvd_gcd_choose
#print axioms BinomialGcd.saving_dvd_gcd
#print axioms BinomialGcd.pow_dvd_of_not_dvd_choose
#print axioms BinomialGcd.choose_pow_mul_modEq
#print axioms BinomialGcd.gcd_choose_unitary
#print axioms BinomialGcd.exists_index_unitary
#print axioms BinomialGcd.saving_of_absent_pair
