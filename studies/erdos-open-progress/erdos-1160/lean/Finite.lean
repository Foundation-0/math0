import Std

namespace Erdos1160Audit

theorem exceptional_budget :
    49487367289 * (1024 + 729) + 10494213 * 2087354105856 <
      (1057757010876089922270 : Nat) := by decide

theorem next_block (g : Nat → Nat) (k e u l : Nat)
    (old : ∀ n, 0 < n → n ≤ 2 ^ k → g n ≤ g (2 ^ k))
    (mono : g (2 ^ k) ≤ g (2 ^ (k + 1)))
    (table : ∀ n, 2 ^ k < n → n < 2 ^ (k + 1) → n ≠ e → g n ≤ u)
    (exc : g e ≤ u) (budget : u ≤ l) (endpoint : l ≤ g (2 ^ (k + 1))) :
    ∀ n, 0 < n → n ≤ 2 ^ (k + 1) → g n ≤ g (2 ^ (k + 1)) := by
  intro n hn hb
  by_cases small : n ≤ 2 ^ k
  · exact Nat.le_trans (old n hn small) mono
  by_cases eq : n = 2 ^ (k + 1)
  · simp [eq]
  have lt := Nat.lt_of_le_of_ne hb eq
  have lower := Nat.lt_of_not_ge small
  apply Nat.le_trans _ (Nat.le_trans budget endpoint)
  by_cases h : n = e
  · simpa [h] using exc
  · exact table n lower lt h

-- Cleared-denominator coefficient test for the mixed odd-order tail.
theorem odd_tail (k : Nat) (hk : 61 ≤ k) :
    4332 * k + 6498 ≤ 74 * k * k := by
  have pivot : 4514 ≤ 74 * k := by omega
  have product := Nat.mul_le_mul_right k pivot
  have surplus : 6498 ≤ 182 * k := by omega
  omega

end Erdos1160Audit
