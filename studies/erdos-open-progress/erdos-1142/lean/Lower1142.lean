import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# The sharpness witness for the divisor bound through 2^150

The gcd computations establish all exclusions, even for composite divisors.
-/

namespace Lower1142

def N : ℕ := 1045613410963058963507212293575857690341297945

theorem size : 2 ^ 149 < N ∧ N < 2 ^ 150 := by decide +kernel

theorem top :
    Nat.Prime 509 ∧ 509 < N - 2 ^ 149 ∧
      N - 2 ^ 149 = 509 * 652238830275204367343947561593536585756237 := by
  decide +kernel

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- Exclude divisors up to and including 509 for all but the final exponent. -/
theorem gcd_first (k : ℕ) (hk : 0 < k) (hl : k < 149) :
    Nat.gcd (N - 2 ^ k) (Nat.factorial 509) = 1 := by
  have hc : ∀ j : Fin 148,
      Nat.gcd (N - 2 ^ (j.val + 1)) (Nat.factorial 509) = 1 := by decide +kernel
  have h := hc ⟨k - 1, by omega⟩
  simpa [Nat.sub_add_cancel hk] using h

theorem gcd_last : Nat.gcd (N - 2 ^ 149) (Nat.factorial 508) = 1 := by
  decide +kernel

theorem no_divisor {p a b : ℕ} (ha : Nat.gcd a (Nat.factorial b) = 1)
    (hp : 1 < p) (hb : p ≤ b) : ¬p ∣ a := by
  intro h
  have hu := Nat.dvd_gcd h (Nat.dvd_factorial (by omega) hb)
  rw [ha] at hu
  exact hp.ne' (Nat.eq_one_of_dvd_one hu)

/-- Among all pairs (k,p) with admissible k and 2 ≤ p ≤ 509 there is exactly
one divisibility hit. Its divisor is prime and proper by theorem top. -/
theorem hits_iff {k p : ℕ} (hk : 0 < k) (hl : 2 ^ k < N)
    (hp : 1 < p) (hb : p ≤ 509) :
    p ∣ N - 2 ^ k ↔ k = 149 ∧ p = 509 := by
  constructor
  · intro hd
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hl.trans size.2)
    have he : k = 149 := by
      by_contra h
      exact no_divisor (gcd_first k hk (by omega)) hp hb hd
    subst k
    refine ⟨rfl, ?_⟩
    by_contra h
    exact no_divisor gcd_last hp (by omega) hd
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, top.2.2⟩

/-- Every universal divisor cutoff on the interval (105, 2^150) must reach 509. -/
theorem lower_bound {B : ℕ}
    (h : ∀ n : ℕ, 105 < n → n < 2 ^ 150 →
      ∃ k p : ℕ, 0 < k ∧ 2 ^ k < n ∧ 1 < p ∧ p ≤ B ∧ p ∣ n - 2 ^ k) :
    509 ≤ B := by
  obtain ⟨k, p, hk, hl, hp, hb, hd⟩ := h N (by decide) size.2
  by_contra! hlt
  have := ((hits_iff hk hl hp (by omega)).mp hd).2
  omega

end Lower1142
