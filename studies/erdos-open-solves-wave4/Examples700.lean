import Erdos700

/-!
# Nine strict inequalities for the first question of Erdős 700

The nine integers proposed in forum post 58 each have two distinct prime
divisors whose product exceeds every prime factor. At the displayed index
neither prime divides the binomial coefficient.
-/

namespace Erdos700

open Finset

private theorem small_factor (L : List ℕ) (d p : ℕ) (hp : p.Prime)
    (h : ∀ q ∈ L, q.Prime ∧ q < d) (hd : p ∣ L.prod) : p < d := by
  induction L with
  | nil =>
    rw [List.prod_nil, Nat.dvd_one] at hd
    exact (hp.ne_one hd).elim
  | cons q L ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hq | hL
    · obtain ⟨hq', hlt⟩ := h q (by simp)
      rwa [(Nat.prime_dvd_prime_iff_eq hp hq').mp hq]
    · exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) hL

private theorem no_carry {n k p j : ℕ} (hn : 1 < n) (hk : k ≤ n) (hp : p.Prime)
    (hb : n < p ^ j)
    (he : #{i ∈ Ico 1 j | p ^ i ≤ k % p ^ i + (n - k) % p ^ i} = 0) :
    p.Coprime (Nat.gcd n (n.choose k)) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h := hp.factorization_pos_of_dvd (Nat.choose_pos hk).ne'
    (hd.trans (Nat.gcd_dvd_right _ _))
  rw [Nat.factorization_choose hp hk (Nat.log_lt_of_lt_pow (by omega) hb), he] at h
  omega

private theorem certify {n g : ℕ} (k p q a b : ℕ) (L : List ℕ)
    (hc : 1 < k ∧ k ≤ n / 2 ∧ n = g * (p * q) ∧ n = L.prod ∧
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ (∀ u ∈ L, u.Prime ∧ u < p * q) ∧
      n < p ^ a ∧ n < q ^ b ∧
      #{i ∈ Ico 1 a | p ^ i ≤ k % p ^ i + (n - k) % p ^ i} = 0 ∧
      #{i ∈ Ico 1 b | q ^ i ≤ k % q ^ i + (n - k) % q ^ i} = 0) :
    f n ≤ g ∧ g < n / P n := by
  obtain ⟨hk, hkn, hn, hL, hp, hq, _, hs, ha, hb, hep, heq⟩ := hc
  have hn' : 1 < n := by omega
  have hgp : 0 < g := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at hn; omega
  have hco := (no_carry hn' (by omega : k ≤ n) hp ha hep).mul_left
    (no_carry hn' (by omega : k ≤ n) hq hb heq)
  have hd : Nat.gcd n (n.choose k) ∣ g := hco.symm.dvd_of_dvd_mul_right
    (hn ▸ Nat.gcd_dvd_left n (n.choose k) : Nat.gcd n (n.choose k) ∣ g * (p * q))
  have hmem : Nat.gcd n (n.choose k) ∈ fSet n := ⟨k, hk, hkn, rfl⟩
  refine ⟨(Nat.sInf_le hmem).trans (Nat.le_of_dvd hgp hd), ?_⟩
  obtain ⟨u, hu, hud⟩ := Nat.exists_prime_and_dvd hn'.ne'
  have hne : n.primeFactors.Nonempty := ⟨u, Nat.mem_primeFactors.mpr ⟨hu, hud, by omega⟩⟩
  obtain ⟨r, hr, e⟩ := exists_mem_eq_sup _ hne id
  change P n = r at e
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  have lt := small_factor L (p * q) r hrp hs (hL ▸ hrd)
  rw [e]
  apply Nat.lt_of_mul_lt_mul_right (a := r)
  rw [Nat.div_mul_cancel hrd]
  exact (Nat.mul_lt_mul_of_pos_left lt hgp).trans_eq hn.symm

theorem bound_2310 : f 2310 ≤ 154 ∧ 154 < 2310 / P 2310 := by
  exact certify 30 3 5 8 5 [2, 3, 5, 7, 11] (by decide +kernel)

theorem bound_4830 : f 4830 ≤ 105 ∧ 105 < 4830 / P 4830 := by
  exact certify 598 2 23 13 3 [2, 3, 5, 7, 23] (by decide +kernel)

theorem bound_21318 : f 21318 ≤ 627 ∧ 627 < 21318 / P 21318 := by
  exact certify 68 2 17 15 4 [2, 3, 11, 17, 19] (by decide +kernel)

theorem bound_34510 : f 34510 ≤ 1015 ∧ 1015 < 34510 / P 34510 := by
  exact certify 68 2 17 16 4 [2, 5, 7, 17, 29] (by decide +kernel)

theorem bound_73370 : f 73370 ≤ 638 ∧ 638 < 73370 / P 73370 := by
  exact certify 115 5 23 7 4 [2, 5, 11, 23, 29] (by decide +kernel)

theorem bound_86710 : f 86710 ≤ 754 ∧ 754 < 86710 / P 86710 := by
  exact certify 460 5 23 8 4 [2, 5, 13, 23, 29] (by decide +kernel)

theorem bound_206074 : f 206074 ≤ 5423 ∧ 5423 < 206074 / P 206074 := by
  exact certify 114 2 19 18 5 [2, 11, 17, 19, 29] (by decide +kernel)

theorem bound_71677177 : f 71677177 ≤ 84227 ∧ 84227 < 71677177 / P 71677177 := by
  exact certify 305509 23 37 6 6 [11, 13, 19, 23, 31, 37] (by decide +kernel)

theorem bound_34207446 : f 34207446 ≤ 397761 ∧ 397761 < 34207446 / P 34207446 := by
  exact certify 86 2 43 26 5 [2, 3, 7, 13, 31, 43, 47] (by decide +kernel)

end Erdos700

#print axioms Erdos700.bound_2310
#print axioms Erdos700.bound_4830
#print axioms Erdos700.bound_21318
#print axioms Erdos700.bound_34510
#print axioms Erdos700.bound_73370
#print axioms Erdos700.bound_86710
#print axioms Erdos700.bound_206074
#print axioms Erdos700.bound_71677177
#print axioms Erdos700.bound_34207446
