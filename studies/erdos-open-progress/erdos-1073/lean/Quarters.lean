import Exclusions

/-! A two-valued finite-field polynomial for the line q = 4n+1.
Its zeroth moment must vanish and its first moment is nonzero. -/

open Nat Finset Erdos1073Partial
namespace Erdos1073

section Quarters
variable {q n : ℕ} [Fact q.Prime]

def quarterKernel (n : ℕ) (C t : ZMod q) :=
  C * (t^(4*n) - t^(2*n)) + (t^n - t^(3*n)) * (1 - t)^(2*n)

theorem quarterKernel_zero (hn : 0 < n) (C : ZMod q) :
    quarterKernel n C 0 = 0 := by
  simp [quarterKernel, zero_pow hn.ne', zero_pow (show 4*n ≠ 0 by omega),
    zero_pow (show 3*n ≠ 0 by omega), zero_pow (show 2*n ≠ 0 by omega)]

theorem quarterKernel_values (hq : q = 4*n+1) (hn : 0 < n)
    {C : ZMod q} (hc : C^2 = -1) (t : ZMod q) :
    quarterKernel n C t = 0 ∨ quarterKernel n C t = 4*C := by
  by_cases h0 : t = 0
  · left
    rw [h0, quarterKernel_zero hn]
  by_cases h1 : t = 1
  · left
    simp [quarterKernel, h1]
  have h2 : (t^n)^4 = 1 := by
    rw [← pow_mul, show n*4=q-1 by omega, ZMod.pow_card_sub_one_eq_one h0]
  have h3 : ((1-t)^(2*n))^2 = 1 := by
    rw [← pow_mul, show 2*n*2=q-1 by omega,
      ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (Ne.symm h1))]
  have h4 : (t^n)^2 = 1 ∨ (t^n)^2 = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← pow_mul, h2, one_pow]
  have E : quarterKernel n C t =
      C * (1 - (t^n)^2) + (1 - (t^n)^2) * (t^n * (1-t)^(2*n)) := by
    unfold quarterKernel
    rw [show 4*n=q-1 by omega, ZMod.pow_card_sub_one_eq_one h0,
      show 3*n = n + 2*n by omega, pow_add]
    rw [← pow_mul, show n*2 = 2*n by omega]
    ring
  rcases h4 with h | h
  · left
    rw [E, h]
    ring
  · have hu : (t^n * (1-t)^(2*n))^2 = C^2 := by rw [mul_pow, h3, h, hc, mul_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with u | u
    · right
      rw [E, h, u]
      ring
    · left
      rw [E, h, u]
      ring

theorem quarterKernel_sum (hq : q = 4*n+1) (hn : 0 < n) :
    (∑ t : ZMod q,
      quarterKernel n ((-1)^n * ((2*n).choose n : ZMod q)) t) = 0 := by
  simp only [quarterKernel, sub_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [mixedPowerSum (by omega : n < q-1) (by omega : 2*n < q-1),
    mixedPowerSum (by omega : 3*n < q-1) (by omega : 2*n < q-1),
    Nat.choose_eq_zero_of_lt (by omega : 2*n < q-1-n), show q-1-3*n=n by omega,
    powerSumOff (by omega : 2*n < 2*(q-1)) (by omega), show 4*n=q-1 by omega,
    powerSumOn, Nat.cast_zero]
  ring

theorem quarterKernel_first (hq : q = 4*n+1) (hn : 1 < n) (C : ZMod q) :
    (∑ t : ZMod q, t * quarterKernel n C t) ≠ 0 := by
  have expd (t : ZMod q) : t * quarterKernel n C t =
      C * (t^(4*n+1)-t^(2*n+1)) +
      (t^(n+1) - t^(3*n+1)) * (1-t)^(2*n) := by
    simp only [quarterKernel, pow_succ]
    ring
  simp_rw [expd]
  simp only [sub_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [mixedPowerSum (by omega : n+1 < q-1) (by omega : 2*n < q-1),
    mixedPowerSum (by omega : 3*n+1 < q-1) (by omega : 2*n < q-1),
    Nat.choose_eq_zero_of_lt (by omega : 2*n < q-1-(n+1)), show q-1-(3*n+1)=n-1 by omega,
    powerSumOff (by omega : 2*n+1 < 2*(q-1)) (by omega),
    powerSumOff (by omega : 4*n+1 < 2*(q-1)) (by omega),
    Nat.cast_zero, sub_self, mul_zero, mul_zero, neg_zero, zero_sub, neg_neg, zero_add]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  intro h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hd' : q ∣ (2*n)! := by
    rw [← Nat.choose_mul_factorial_mul_factorial (by omega : n-1 ≤ 2*n)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  have hp : q.Prime := Fact.out
  have := hp.dvd_factorial.mp hd'
  omega

theorem zero_of_two_values {F : ZMod q → ZMod q} {c : ZMod q} (hc : c ≠ 0)
    (hz : F 0 = 0) (h : ∀ t, F t = 0 ∨ F t = c) (hs : ∑ t, F t = 0) :
    ∀ t, F t = 0 := by
  let T := univ.filter fun t => F t ≠ 0
  have hT : #T < q := by
    have hi : T ⊂ univ := by
      refine ⟨Finset.subset_univ _, ?_⟩
      intro h'
      exact (Finset.mem_filter.mp (h' (mem_univ 0))).2 hz
    simpa [ZMod.card] using Finset.card_lt_card hi
  have hi (t : ZMod q) : F t = c * (if F t ≠ 0 then 1 else 0) := by
    by_cases ht : F t ≠ 0
    · rw [if_pos ht, mul_one]
      exact (h t).resolve_left ht
    · rw [if_neg ht, mul_zero]
      exact not_not.mp ht
  have hsum : (∑ t, F t) = c * (#T : ZMod q) := by
    unfold T
    rw [← Finset.sum_boole, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => hi t
  rw [hs] at hsum
  have d := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hsum.symm).resolve_left hc)
  intro t
  by_contra hneg
  have hpos : 0 < #T := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨mem_univ _, hneg⟩⟩
  exact hT.not_ge (Nat.le_of_dvd hpos d)

theorem quarters_choose_excluded (hq : q = 4*n+1) (hn : 1 < n) :
    ((2*n).choose n : ZMod q)^2 ≠ -1 := by
  intro hc
  let C := (-1)^n * ((2*n).choose n : ZMod q)
  have hc2 : C^2 = -1 := by
    unfold C
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul, hc]
  have hc0 : C ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hc2
    exact neg_ne_zero.mpr one_ne_zero hc2.symm
  have h4 : (4:ZMod q) ≠ 0 := by
    have hu : ¬q ∣ 4 := fun h' => by
      have := Nat.le_of_dvd (by decide : 0 < 4) h'
      omega
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 4 q).mp hu
  have he := zero_of_two_values (mul_ne_zero h4 hc0) (quarterKernel_zero (by omega) C)
    (quarterKernel_values hq (by omega) hc2) (quarterKernel_sum hq (by omega))
  apply quarterKernel_first hq hn C
  simp [he]

theorem quarters_fourth_excluded (hq : q = 4*n+1) (hn : 1 < n) :
    (n ! : ZMod q)^4 ≠ 1 := by
  intro hc
  have h := reflection (p := q) (2*n) (2*n) (by omega)
  rw [(even_two_mul n).neg_one_pow, one_mul, ← pow_two] at h
  have J := congrArg (fun m : ℕ => (m : ZMod q)) (Nat.add_choose_mul_factorial_mul_factorial n n)
  simp only [show n + n = 2*n by omega, Nat.cast_mul] at J
  apply quarters_choose_excluded hq hn
  rw [← h, ← J, mul_pow, mul_pow]
  linear_combination -((2*n).choose n : ZMod q)^2 * hc

end Quarters

theorem quarters_excluded {q n : ℕ} (hp : q.Prime) (hq : q = 4*n+1) (hn : 0 < n) :
    ¬q ∣ n ! + 1 := by
  let : Fact q.Prime := ⟨hp⟩
  by_cases h : n = 1
  · simp [hq, h]
  intro hd
  rw [← ZMod.natCast_eq_zero_iff] at hd
  push_cast at hd
  apply quarters_fourth_excluded hq (by omega)
  rw [eq_neg_of_add_eq_zero_left hd]
  ring

#print axioms quarters_choose_excluded
#print axioms quarters_fourth_excluded
#print axioms quarters_excluded

end Erdos1073
