import Erdos1073Partial

/-! Excluded lines for prime factors, via finite-field power sums. -/
open Nat Finset Erdos1073Partial
namespace Erdos1073

section PowerSums
variable {q : ℕ} [Fact q.Prime]

theorem powerSumOff {m : ℕ} (hm : m < 2*(q-1)) (hne : m ≠ q-1) :
    (∑ t : ZMod q, t^m) = 0 := by
  by_cases h : m < q-1
  · exact FiniteField.sum_pow_lt_card_sub_one (ZMod q) m (by rw [ZMod.card]; omega)
  have hdiff : ∀ t : ZMod q, t^m = t^(m-(q-1)) := by
    intro t
    by_cases ht : t = 0
    · simp [ht, zero_pow (show m ≠ 0 by omega), zero_pow (show m-(q-1) ≠ 0 by omega)]
    · calc
        t^m = t^(m-(q-1)+(q-1)) := by rw [Nat.sub_add_cancel (by omega : q-1 ≤ m)]
        _ = _ := by rw [pow_add, ZMod.pow_card_sub_one_eq_one ht, mul_one]
  simp_rw [hdiff]
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod q) _ (by rw [ZMod.card]; omega)

theorem powerSumOn : (∑ t : ZMod q, t^(q-1)) = -1 := by
  have idt (t : ZMod q) : t^(q-1) = 1 - (if t = 0 then 1 else 0) := by
    rw [ZMod.pow_card_sub_one]
    by_cases h : t = 0 <;> simp [h]
  simp_rw [idt]
  rw [Finset.sum_sub_distrib]
  simp [ZMod.card]

/-- In this range only the coefficient of degree q-1 contributes. -/
theorem mixedPowerSum {a b : ℕ} (ha : a < q-1) (hb : b < q-1) :
    (∑ t : ZMod q, t^a * (1-t)^b) =
      -((-1:ZMod q)^(q-1-a) * (b.choose (q-1-a) : ZMod q)) := by
  let c (i : ℕ) := (-1:ZMod q)^i * (b.choose i : ZMod q)
  have expand (t : ZMod q) : t^a * (1-t)^b =
      ∑ i ∈ range (b+1), t^(a+i) * c i := by
    rw [sub_eq_neg_add, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, pow_add, show -t = -1*t by ring, mul_pow]
    unfold c
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single (q-1-a)]
  · rw [show a+(q-1-a)=q-1 by omega, powerSumOn, neg_one_mul]
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rw [powerSumOff (by omega : a+i < 2*(q-1)) (by omega), zero_mul]
  · intro h
    rw [Finset.mem_range] at h
    simp [c, Nat.choose_eq_zero_of_lt (by omega : b < q-1-a)]

end PowerSums

section Thirds
variable {q n : ℕ} [Fact q.Prime]

def cubicIndicator (n : ℕ) (t : ZMod q) := t^0 + t^n + t^(2*n)

theorem cubicIndicator_value (hq : q = 3*n+1) (hn : 0 < n)
    {t : ZMod q} (ht : t ≠ 0) :
    cubicIndicator n t = if t^n = 1 then 3 else 0 := by
  rw [cubicIndicator, pow_zero, show 2*n = n*2 by omega, pow_mul]
  by_cases hz : t^n = 1
  · rw [if_pos hz, hz]
    ring
  · rw [if_neg hz]
    have h3 : (t^n)^3 = 1 := by
      rw [← pow_mul, show n*3=q-1 by omega, ZMod.pow_card_sub_one_eq_one ht]
    apply (mul_eq_zero.mp (show (t^n - 1) * (1 + t^n + (t^n)^2) = 0 by
      linear_combination h3)).resolve_left (sub_ne_zero.mpr hz)

theorem third_choose_one (hq : q = 3*n+1) (he : Even n)
    (hc : (n ! : ZMod q)^3 = -1) :
    ((2*n).choose n : ZMod q) = 1 := by
  have H := reflection (p := q) n (2*n) (by omega)
  rw [he.neg_one_pow, one_mul] at H
  have J := congrArg (fun m : ℕ => (m : ZMod q)) (Nat.add_choose_mul_factorial_mul_factorial n n)
  simp only [show n + n = 2*n by omega, Nat.cast_mul] at J
  linear_combination (-(n ! : ZMod q)) * J + (((2*n).choose n : ZMod q)) * hc - H

theorem cubicIndicator_sum (hq : q = 3*n+1) (hn : 0 < n) (he : Even n)
    (hc : (n ! : ZMod q)^3 = -1) :
    (∑ t : ZMod q, cubicIndicator n t * cubicIndicator n (1-t)) = -3 := by
  have e0 : 0 < q-1 := by omega
  have e1 : n < q-1 := by omega
  have e2 : 2*n < q-1 := by omega
  simp only [cubicIndicator, add_mul, mul_add, Finset.sum_add_distrib]
  rw [mixedPowerSum e0 e0, mixedPowerSum e0 e1, mixedPowerSum e0 e2,
    mixedPowerSum e1 e0, mixedPowerSum e1 e1, mixedPowerSum e1 e2,
    mixedPowerSum e2 e0, mixedPowerSum e2 e1, mixedPowerSum e2 e2]
  have h2 : Even (2*n) := even_two_mul n
  simp only [Nat.sub_zero, show q-1-n=2*n by omega, show q-1-2*n=n by omega,
    Nat.choose_eq_zero_of_lt (by omega : 0 < q-1),
    Nat.choose_eq_zero_of_lt (by omega : n < q-1),
    Nat.choose_eq_zero_of_lt (by omega : 2*n < q-1),
    Nat.choose_eq_zero_of_lt (by omega : 0 < 2*n),
    Nat.choose_eq_zero_of_lt (by omega : n < 2*n),
    Nat.choose_eq_zero_of_lt hn, Nat.choose_self, Nat.cast_zero, Nat.cast_one,
    he.neg_one_pow, h2.neg_one_pow, third_choose_one hq he hc]
  ring

def cubicPairs (q n : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  univ.filter fun t => t^n = 1 ∧ (1-t)^n = 1

theorem cubicPairs_bound (hn : 0 < n) : #(cubicPairs q n) + 1 < q := by
  have hsub : cubicPairs q n ⊂ (univ : Finset (ZMod q)).erase 0 := by
    constructor
    · intro x hx
      refine Finset.mem_erase.mpr ⟨?_, mem_univ _⟩
      intro he
      have h1 := (Finset.mem_filter.mp hx).2.1
      simp [he, zero_pow hn.ne'] at h1
    · intro h
      have h1 := (Finset.mem_filter.mp (h (Finset.mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩))).2.2
      simp [zero_pow hn.ne'] at h1
  have hb := Finset.card_lt_card hsub
  rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card] at hb
  omega

theorem cubicIndicator_count (hq : q = 3*n+1) (hn : 0 < n) :
    (∑ t : ZMod q, cubicIndicator n t * cubicIndicator n (1-t)) =
      3 + 3 + 9 * (#(cubicPairs q n) : ZMod q) := by
  have H (t : ZMod q) :
      cubicIndicator n t * cubicIndicator n (1-t) =
        (if t = 0 then 3 else 0) + (if t = 1 then 3 else 0) +
        9 * (if t^n = 1 ∧ (1-t)^n = 1 then 1 else 0) := by
    by_cases h0 : t = 0
    · simp [cubicIndicator, h0, zero_pow hn.ne', zero_pow (by omega : 2*n ≠ 0)]
      ring
    by_cases h1 : t = 1
    · simp [cubicIndicator, h1, zero_pow hn.ne', zero_pow (by omega : 2*n ≠ 0)]
      ring
    rw [if_neg h0, if_neg h1, cubicIndicator_value hq hn h0,
      cubicIndicator_value hq hn (sub_ne_zero.mpr (Ne.symm h1))]
    split_ifs <;> first | tauto | ring
  simp_rw [H]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [cubicPairs]

/-- The line q = 3n + 1 even excludes a cubed factorial equal to minus one. -/
theorem thirds_cube_excluded (hq : q = 3*n+1) (hn : 0 < n) :
    (n ! : ZMod q)^3 ≠ -1 := by
  intro hc
  have hp : q.Prime := Fact.out
  have he : Even n := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact Nat.even_iff.mpr (by omega)
  have h := cubicIndicator_count hq hn
  rw [cubicIndicator_sum hq hn he hc] at h
  have h3 : (3:ZMod q) ≠ 0 := by
    have hu : ¬q ∣ 3 := fun h' => by
      have := Nat.le_of_dvd (by decide : 0 < 3) h'
      omega
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 q).mp hu
  have hf : (3:ZMod q)^2 * ((#(cubicPairs q n) + 1 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination -h
  have hv := (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ h3)
  have hl := Nat.le_of_dvd (by omega : 0 < #(cubicPairs q n) + 1)
    ((ZMod.natCast_eq_zero_iff _ _).mp hv)
  exact (cubicPairs_bound hn).not_ge hl

end Thirds

theorem thirds_excluded {q n : ℕ} (hp : q.Prime) (hq : q = 3*n+1) (hn : 0 < n) :
    ¬q ∣ n ! + 1 := by
  let : Fact q.Prime := ⟨hp⟩
  intro hd
  rw [← ZMod.natCast_eq_zero_iff] at hd
  push_cast at hd
  apply thirds_cube_excluded hq hn
  rw [eq_neg_of_add_eq_zero_left hd]
  ring

#print axioms thirds_cube_excluded
#print axioms thirds_excluded

end Erdos1073
