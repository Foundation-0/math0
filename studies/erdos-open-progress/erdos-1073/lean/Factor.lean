import Erdos1073Partial
open Nat Finset
namespace Erdos1073

/-- A geometric weight absorbing the square of a prime factor count. -/
theorem weight_poly (k : ℕ) :
    ((k:ℝ)+2)^2 ≤ 1000 * (3/2:ℝ)^k := by
  have h : ((k:ℝ)+6)^2 ≤ 1000 * (3/2:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ (3/2:ℝ) k]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Remove the least prime factor and then a largest remaining prime factor. -/
theorem peel {u : ℕ} (hu : 1 < u) (hn : ¬ u.Prime) :
    ∃ p q m : ℕ, p = u.minFac ∧ p.Prime ∧ q.Prime ∧ u = p*m*q ∧
      (Real.log u)^2 ≤ 1000 * (3/2:ℝ)^(Nat.primeFactorsList m).length * (Real.log q)^2 := by
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t,ht⟩ := (show p ∣ u from Nat.minFac_dvd _)
  have ht0 : t ≠ 0 := by intro h; rw [h,mul_zero] at ht; omega
  have ht1 : t ≠ 1 := by
    intro h
    rw [h,mul_one] at ht
    exact hn (ht.symm ▸ hp)
  have htne : t.primeFactors.Nonempty :=
    ⟨t.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ht1,Nat.minFac_dvd t,ht0⟩⟩
  let q := t.primeFactors.max' htne
  obtain ⟨hq,hqt,-⟩ := Nat.mem_primeFactors.mp
    (show q ∈ t.primeFactors from Finset.max'_mem _ _)
  have hpq : p ≤ q :=
    Nat.minFac_le_of_dvd hq.two_le (hqt.trans (by rw [ht]; exact dvd_mul_left _ _))
  obtain ⟨m,hm⟩ := hqt
  have h0 : m ≠ 0 := by intro h; rw [h,mul_zero] at hm; contradiction
  have hb : m ≤ q ^ m.primeFactorsList.length := by
    have hmax : ∀ r ∈ m.primeFactorsList, r ≤ q := by
      intro r hr
      apply Finset.le_max'
      apply Nat.mem_primeFactors.mpr
      exact ⟨Nat.prime_of_mem_primeFactorsList hr,
        (Nat.dvd_of_mem_primeFactorsList hr).trans (by rw [hm]; exact dvd_mul_left _ _),ht0⟩
    exact (Nat.prod_primeFactorsList h0).symm.le.trans (List.prod_le_pow_card _ q hmax)
  have he : u = p*m*q := by rw [ht,hm]; ring
  refine ⟨p,q,m,rfl,hp,hq,he,?_⟩
  let k := m.primeFactorsList.length
  have huq : u ≤ q ^ (k+2) := by
    calc
      _ = p * m * q := he
      _ ≤ q * q^k * q := Nat.mul_le_mul_right q (Nat.mul_le_mul hpq hb)
      _ = _ := by ring
  have huv : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
  have hlog : Real.log u ≤ ((k:ℝ)+2) * Real.log q := by
    have h : (u:ℝ) ≤ (q:ℝ) ^ (k+2) := by exact_mod_cast huq
    have h' := Real.log_le_log (by linarith) h
    rw [Real.log_pow] at h'
    push_cast at h'
    exact h'
  calc
    _ ≤ (((k:ℝ)+2) * Real.log q)^2 := pow_le_pow_left₀ (Real.log_nonneg huv) hlog 2
    _ = ((k:ℝ)+2)^2 * (Real.log q)^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_poly k) (sq_nonneg _)

#print axioms weight_poly
#print axioms peel
end Erdos1073
