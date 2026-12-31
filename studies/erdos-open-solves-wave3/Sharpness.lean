import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sharp thresholds for common factor differences

Write x² + (5q)² = y² and x² + (9q)² = z². Doubling the corresponding
elliptic curve point gives a new common leg at scale 2xyzq. When x is odd
and q is even this new leg is odd, whereas all rescaled old legs are even.
This proves growth without a torsion test or cancellation of denominators.
-/

namespace Erdos885

open Finset

private def Leg (q x : ℕ) : Prop :=
  0 < x ∧ ∃ y z : ℕ, y ^ 2 = x ^ 2 + (5 * q) ^ 2 ∧ z ^ 2 = x ^ 2 + (9 * q) ^ 2

private theorem scale {q x : ℕ} (h : Leg q x) {t : ℕ} (ht : 0 < t) :
    Leg (t * q) (t * x) := by
  obtain ⟨hx, y, z, hy, hz⟩ := h
  refine ⟨Nat.mul_pos ht hx, t*y, t*z, ?_, ?_⟩
  · rw [mul_pow, hy]
    ring
  · rw [mul_pow, hz]
    ring

private theorem double_leg {q x : ℕ} (hq : q % 2 = 0) (hx : x % 2 = 1)
    (h : Leg q x) :
    ∃ t u : ℕ, 0 < t ∧ t % 2 = 0 ∧ u % 2 = 1 ∧ Leg (t * q) u := by
  obtain ⟨hp, y, z, hy, hz⟩ := h
  have hy' : 0 < y := by
    have : 0 < y^2 := hy.symm ▸ (show 0 < x^2 + (5*q)^2 by positivity)
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at this)
  have hz' : 0 < z := by
    have : 0 < z^2 := hz.symm ▸ (show 0 < x^2 + (9*q)^2 by positivity)
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at this)
  let t := 2 * (x*y*z)
  let u := ((x : ℤ)^4 - 2025 * (q : ℤ)^4).natAbs
  have odd : u % 2 = 1 := by
    have h₁ : x ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hx]
    have h₂ : 2025 * q ^ 4 % 2 = 0 := by
      rw [Nat.mul_mod, Nat.pow_mod, hq]
    have h₃ : (x : ℤ)^4 = ↑(x^4) := by norm_cast
    have h₄ : 2025 * (q : ℤ)^4 = ↑(2025 * q^4 : ℕ) := by norm_cast
    unfold u
    rw [h₃, h₄]
    omega
  have identity : u^2 + 4050 * x^4 * q^4 = x^8 + 2025^2 * q^8 := by
    have he : (u : ℤ)^2 + 4050 * (x : ℤ)^4 * (q : ℤ)^4 =
        (x : ℤ)^8 + 2025^2 * (q : ℤ)^8 := by
      unfold u
      rw [Int.natCast_natAbs, sq_abs]
      ring
    exact_mod_cast he
  refine ⟨t, u, by unfold t; positivity, by simp [t], odd, by omega,
    x^4 + 50 * x^2 * q^2 + 2025 * q^4,
    x^4 + 162 * x^2 * q^2 + 2025 * q^4, ?_, ?_⟩
  all_goals
    apply Nat.add_right_cancel (m := 4050 * x^4 * q^4)
    rw [Nat.add_right_comm (u^2), identity]
    simp only [t, mul_pow, hy, hz]
    ring

/-- A common scale with arbitrarily many distinct positive legs. -/
private theorem legs (k : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q % 2 = 0 ∧ ∃ A : Finset ℕ, A.card = k + 1 ∧
      (∃ x ∈ A, x % 2 = 1) ∧ ∀ x ∈ A, Leg q x := by
  induction k with
  | zero =>
    refine ⟨4680, by decide, by decide, {18711}, by simp, ⟨18711, by simp, by decide⟩, ?_⟩
    intro x hx
    obtain rfl := mem_singleton.mp hx
    exact ⟨by decide, 29961, 46089, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨q, hp, hq, A, hn, ⟨x, hx, ho⟩, hA⟩ := ih
    obtain ⟨t, u, ht, hev, hu, hl⟩ := double_leg hq ho (hA x hx)
    have fresh : u ∉ A.image (t * ·) := by
      intro h
      obtain ⟨a, _, rfl⟩ := mem_image.mp h
      rw [Nat.mul_mod, hev] at hu
      simp at hu
    refine ⟨t*q, Nat.mul_pos ht hp, by rw [Nat.mul_mod, hev]; simp,
      insert u (A.image (t * ·)), ?_, ⟨u, mem_insert_self .., hu⟩, ?_⟩
    · rw [card_insert_of_notMem fresh, card_image_of_injective _ (fun _ _ ↦
        Nat.eq_of_mul_eq_mul_left ht), hn]
    · intro v hv
      rcases mem_insert.mp hv with rfl | h
      · exact hl
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact scale (hA a ha) ht

/-- Use the same membership predicate as in the catalogue. -/
private theorem factors {x a y : ℕ} (h : y^2 = x^2 + a^2) :
    ∃ b c : ℕ, a^2 = b*c ∧ ((2*x : ℕ) : ℤ) = |(b : ℤ) - c| := by
  have hle : x ≤ y := Nat.mul_self_le_mul_self_iff.mp (by rw [← sq, ← sq, h]; omega)
  refine ⟨y+x, y-x, ?_, ?_⟩
  · rw [← Nat.mul_self_sub_mul_self_eq, ← sq, ← sq, h]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

/-- Two distinct positive integers can share more than any prescribed number
of differences. Their ratio can even be fixed at 25 to 81. -/
theorem two_rows_unbounded (k : ℕ) :
    ∃ q : ℕ, 0 < (5*q)^2 ∧ (5*q)^2 < (9*q)^2 ∧ ∃ D : Finset ℕ, k < D.card ∧
      ∀ d ∈ D, ∀ n ∈ ({(5*q)^2, (9*q)^2} : Finset ℕ),
        ∃ a b : ℕ, n = a*b ∧ (d : ℤ) = |(a : ℤ) - b| := by
  obtain ⟨q, hp, _, A, hn, _, hA⟩ := legs k
  refine ⟨q, by positivity, ?_, A.image (2 * ·), ?_, ?_⟩
  · rw [sq, sq, Nat.mul_self_lt_mul_self_iff]
    omega
  · rw [card_image_of_injective _ (fun _ _ ↦ Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)), hn]
    omega
  · intro d hd n hn'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨_, y, z, hy, hz⟩ := hA x hx
    simp only [mem_insert, mem_singleton] at hn'
    rcases hn' with rfl | rfl
    · exact factors hy
    · exact factors hz

/-- Conversely, arbitrarily many distinct squares can have three common
differences, including zero. -/
theorem three_columns_unbounded (k : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ∃ A : Finset ℕ, k < A.card ∧ ∀ n ∈ A, 0 < n ∧
      ∀ d ∈ ({0, 10*q, 18*q} : Finset ℕ),
        ∃ a b : ℕ, n = a*b ∧ (d : ℤ) = |(a : ℤ) - b| := by
  obtain ⟨q, hp, _, A, hn, _, hA⟩ := legs k
  refine ⟨q, hp, A.image (· ^ 2), ?_, ?_⟩
  · rw [card_image_of_injective _ (Nat.pow_left_injective (by decide : 2 ≠ 0)), hn]
    omega
  intro n hn'
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hn'
  obtain ⟨hpos, y, z, hy, hz⟩ := hA x hx
  refine ⟨by positivity, ?_⟩
  intro d hd
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨x, x, sq x, by simp⟩
  · rw [show 10*q = 2*(5*q) by omega]
    exact factors (hy.trans (Nat.add_comm _ _))
  · rw [show 18*q = 2*(9*q) by omega]
    exact factors (hz.trans (Nat.add_comm _ _))

end Erdos885

#print axioms Erdos885.two_rows_unbounded
#print axioms Erdos885.three_columns_unbounded
