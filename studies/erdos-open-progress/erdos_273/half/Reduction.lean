import Mathlib.Tactic.NormNum.Prime

namespace Reduction273
-- A bound on the modulus makes the system finite. A function of m
-- selects just one class for each modulus. Unused indices are harmless.
def Problem : Prop :=
  ∃ (B : ℕ) (a : ℕ → ℤ), ∀ x : ℤ,
    ∃ m : ℕ, 4 ≤ m ∧ m ≤ B ∧ Nat.Prime (m+1) ∧ (m : ℤ) ∣ x - a m

-- A single colour function precludes reuse of q on both sides.
def PairOfCovers : Prop :=
  ∃ (B : ℕ) (b colour : ℕ → ℤ), ∀ e : ℤ, 0 ≤ e → e < 2 → ∀ x : ℤ,
    ∃ q : ℕ, 2 ≤ q ∧ q ≤ B ∧ Nat.Prime (2*q+1) ∧ colour q = e ∧
      (q : ℤ) ∣ x - b q

theorem split : Problem ↔ PairOfCovers := by
  constructor
  · rintro ⟨B, a, h⟩
    refine ⟨B, fun q => a (2*q) / 2, fun q => a (2*q) % 2, ?_⟩
    intro e h0 h2 x
    obtain ⟨m, lo, hi, pr, k, hk⟩ := h (2*x+e)
    have hm : m = 2 * (m/2) := by
      have odd := pr.eq_two_or_odd
      omega
    let q := m/2
    change m = 2*q at hm
    rw [hm, Int.natCast_mul, show ((2 : ℕ) : ℤ) = 2 by rfl, mul_assoc] at hk
    refine ⟨q, by omega, by omega, by rw [← hm]; exact pr, ?_, k, ?_⟩ <;> dsimp only <;> omega
  · rintro ⟨B, b, colour, h⟩
    refine ⟨2*B, fun m => 2*b (m/2) + colour (m/2), ?_⟩
    intro x
    obtain ⟨q, lo, hi, pr, hc, k, hk⟩ := h (x%2) (by omega) (by omega) (x/2)
    refine ⟨2*q, by omega, by omega, pr, k, ?_⟩
    dsimp only
    rw [show 2*q/2 = q by omega, Int.natCast_mul, show ((2 : ℕ) : ℤ) = 2 by rfl, mul_assoc]
    omega

#print axioms split
end Reduction273
