import KrawtchoukZero.Pascal
/-!
# Parity law

Modulo 2, `(1 - x)^A (1 + x)^B ≡ (1 + x)^(A+B)`, so `coeff A B k` and `C(A+B, k)`
have the same parity. Hence `coeff A B k ≠ 0` whenever `C(A+B, k)` is odd. This
covers part of the conjecture region with no restriction on `A` or `m`.
-/

namespace KrawtchoukZero

theorem coeff_parity (A B k : Nat) : ∃ t : Int, coeff A B k = (choose (A + B) k : Int) + 2 * t := by
  induction A generalizing k with
  | zero =>
    induction B generalizing k with
    | zero =>
      cases k with
      | zero => exact ⟨0, by rw [coeff_zero]; rfl⟩
      | succ k => exact ⟨0, by rw [coeff_zero_zero_succ]; rfl⟩
    | succ B ih =>
      cases k with
      | zero => exact ⟨0, by rw [coeff_zero, choose_zero_right]; rfl⟩
      | succ k =>
        obtain ⟨t1, h1⟩ := ih (k + 1)
        obtain ⟨t2, h2⟩ := ih k
        refine ⟨t1 + t2, ?_⟩
        rw [coeff_succ_right, h1, h2, Nat.zero_add, Nat.zero_add, choose_succ_succ,
          Int.natCast_add, Int.mul_add]
        simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
  | succ A ih =>
    cases k with
    | zero => exact ⟨0, by rw [coeff_zero, choose_zero_right]; rfl⟩
    | succ k =>
      obtain ⟨t1, h1⟩ := ih (k + 1)
      obtain ⟨t2, h2⟩ := ih k
      refine ⟨t1 - t2 - (choose (A + B) k : Int), ?_⟩
      rw [coeff_succ_left, h1, h2, Nat.succ_add, choose_succ_succ, Int.natCast_add]
      rw [Int.mul_sub, Int.mul_sub, Int.two_mul (choose (A + B) k : Int)]
      generalize (choose (A + B) k : Int) = a
      generalize (choose (A + B) (k + 1) : Int) = b
      generalize 2 * t1 = u
      generalize 2 * t2 = v
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm]
      rw [Int.add_left_comm a b, Int.add_left_comm a u, Int.add_neg_cancel_left]

/-- If `C(A+B, k)` is odd then `coeff A B k ≠ 0`. -/
theorem coeff_ne_zero_of_odd (A B k : Nat) (h : choose (A + B) k % 2 = 1) : coeff A B k ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ := coeff_parity A B k
  rw [h0] at ht
  have h2 : (choose (A + B) k : Int) = 2 * (-t) := by
    rw [Int.mul_neg, ← Int.zero_sub, ht, Int.sub_eq_add_neg, Int.add_neg_cancel_right]
  have h3 : ((choose (A + B) k : Nat) : Int) % 2 = 0 := by rw [h2, Int.mul_emod_right]
  have h4 : ((choose (A + B) k % 2 : Nat) : Int) = 0 := by rw [Int.natCast_emod]; exact h3
  rw [h] at h4
  exact absurd h4 (by decide)

end KrawtchoukZero
