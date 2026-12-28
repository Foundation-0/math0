/-
  Primes in `Nat`, and the two arithmetic facts used below:
  * `inv_mod_prime`: a residue not divisible by a prime p is invertible modulo p;
  * `prime_dvd_mul`: Euclid's lemma over `Int`.
  Bézout coefficients come from the extended Euclidean algorithm in core
  (`Nat.extendedGcd_bezout`).
-/
namespace PrimeModP2Lifting

/-- `p` is prime: at least 2, and its only divisors are 1 and p. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : (p : Int) ≠ 0 := by
  have := hp.1; omega

/-- **Inverses modulo a prime.** -/
theorem inv_mod_prime {p : Nat} (hp : IsPrime p) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    ∃ u : Int, (p : Int) ∣ u * a - 1 := by
  have hg : Nat.gcd p a.natAbs = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a.natAbs) with h | h
    · exact h
    · exfalso
      have h2 : p ∣ a.natAbs := h ▸ Nat.gcd_dvd_right p a.natAbs
      exact ha (Int.ofNat_dvd_left.2 h2)
  have hb := Nat.extendedGcd_bezout p a.natAbs
  rw [hg] at hb
  generalize (p.extendedGcd a.natAbs).coeffA = s at hb
  generalize (p.extendedGcd a.natAbs).coeffB = t at hb
  rcases Int.natAbs_eq a with e | e
  · refine ⟨t, -s, ?_⟩
    rw [e]
    have : (p : Int) * -s = -((p : Int) * s) := Int.mul_neg _ _
    rw [this, Int.mul_comm t]
    omega
  · refine ⟨-t, -s, ?_⟩
    rw [e]
    have h1 : (p : Int) * -s = -((p : Int) * s) := Int.mul_neg _ _
    have h2 : -t * -(a.natAbs : Int) = (a.natAbs : Int) * t := by
      rw [Int.neg_mul_neg, Int.mul_comm]
    rw [h1, h2]
    omega

/-- **Euclid's lemma** over `Int`. -/
theorem prime_dvd_mul {p : Nat} (hp : IsPrime p) {a b : Int} (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  by_cases ha : (p : Int) ∣ a
  · exact Or.inl ha
  · right
    obtain ⟨u, c, hc⟩ := inv_mod_prime hp ha
    obtain ⟨d, hd⟩ := h
    -- b = u·(ab) − (ua − 1)·b
    refine ⟨u * d - c * b, ?_⟩
    have e1 : u * (a * b) = u * ((p : Int) * d) := by rw [hd]
    have e2 : (u * a - 1) * b = (p : Int) * c * b := by rw [hc]
    grind

theorem prime_two : IsPrime 2 := by
  refine ⟨by decide, fun m hm => ?_⟩
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hm
  match m, hle with
  | 0, _ => exact absurd (Nat.eq_zero_of_zero_dvd hm) (by decide)
  | 1, _ => exact Or.inl rfl
  | 2, _ => exact Or.inr rfl

theorem prime_three : IsPrime 3 := by
  refine ⟨by decide, fun m hm => ?_⟩
  have hle : m ≤ 3 := Nat.le_of_dvd (by decide) hm
  match m, hle with
  | 0, _ => exact absurd (Nat.eq_zero_of_zero_dvd hm) (by decide)
  | 1, _ => exact Or.inl rfl
  | 2, _ => exact absurd hm (by decide)
  | 3, _ => exact Or.inr rfl

end PrimeModP2Lifting
