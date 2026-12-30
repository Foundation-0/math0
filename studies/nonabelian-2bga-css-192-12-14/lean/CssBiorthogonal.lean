prelude
import CssParity

/-! Pairing two XOR combinations in dual bases reduces to pairing the selection masks. -/

namespace CssCerts

private theorem dot_comm (N a b : Nat) : dot N a b = dot N b a := by
  unfold dot
  rw [Nat.and_comm]

theorem dot_xor_right (N a b c : Nat) :
    dot N a (b ^^^ c) = Bool.xor (dot N a b) (dot N a c) := by
  rw [dot_comm, dot_xor_left, dot_comm N b, dot_comm N c]

theorem dot_xorMask_false_right (N z : Nat) :
    ∀ (rows : List Nat), (∀ r ∈ rows, dot N z r = false) → ∀ m, dot N z (xorMask rows m) = false := by
  intro rows h m
  rw [dot_comm]
  exact dot_xorMask_false N z rows (fun r hr => (dot_comm N r z).trans (h r hr)) m

/-- Split the right-hand combination at its first selector bit. -/
theorem dot_xorMask_right (N a b : Nat) (bs : List Nat) (m : Nat) :
    dot N a (xorMask (b :: bs) m) =
      Bool.xor (m.testBit 0 && dot N a b) (dot N a (xorMask bs (m / 2))) := by
  rw [xorMask, dot_xor_right, Nat.testBit_zero]
  split <;> simp_all [dot, parF_zero]

private theorem dot_xorMask_left (N a : Nat) (as : List Nat) (m b : Nat) :
    dot N (xorMask (a :: as) m) b =
      Bool.xor (m.testBit 0 && dot N a b) (dot N (xorMask as (m / 2)) b) := by
  rw [dot_comm, dot_xorMask_right, dot_comm N b a, dot_comm N b]

/-- Check the identity pairing matrix by stripping its first row and column.
The two off-diagonal strips and the diagonal entry partition each step. -/
def biorthogonal (pair : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    pair x y && xs.all (fun z => !pair z y) && ys.all (fun z => !pair x z) &&
      biorthogonal pair xs ys
  | _, _ => false

/-- Bilinearity cancels both off-diagonal strips at each step. -/
theorem dot_xorMask_biorthogonal (N : Nat) :
    ∀ (xs ys : List Nat), biorthogonal (dot N) xs ys = true → ∀ m n,
      dot N (xorMask xs m) (xorMask ys n) = dot xs.length m n
  | [], _, _, _, _ => by rw [xorMask, dot_zero_left]; rfl
  | _ :: _, [], h, _, _ => by simp [biorthogonal] at h
  | x :: xs, y :: ys, h, m, n => by
    simp only [biorthogonal, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hxy, hx⟩, hy⟩, ht⟩ := h
    rw [dot_xorMask_left, dot_xorMask_right, dot_xorMask_right,
        hxy, dot_xorMask_false N y xs hx, dot_xorMask_false_right N x ys hy,
        dot_xorMask_biorthogonal N xs ys ht]
    simp [dot, parF_succ, Nat.and_div_two]

/-- Lowest set bit of `m` (zero when `m = 0`). -/
def lowBit (m : Nat) : Nat := m &&& (m ^^^ (m - 1))

/-- An odd mask selects bit zero. For an even mask, shift both arguments
and use the bound to keep the selected bit within the remaining width. -/
theorem dot_lowBit (k m : Nat) (hm : m < 2 ^ k) (hne : m ≠ 0) :
    dot k m (lowBit m) = true := by
  induction k generalizing m with
  | zero => simp at hm; contradiction
  | succ k ih =>
    rw [Nat.pow_succ] at hm
    unfold dot lowBit
    rw [← Nat.and_assoc, Nat.and_self, parF_succ, Nat.and_div_two, Nat.xor_div_two,
        Nat.testBit_and, Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]
    by_cases h : m % 2 = 1
    · have h' : (m - 1) % 2 ≠ 1 := by omega
      rw [show (m - 1) / 2 = m / 2 by omega]
      simp [h, h', parF_zero]
    · rw [show (m - 1) / 2 = m / 2 - 1 by omega]
      simpa [h, dot, lowBit, ← Nat.and_assoc] using ih (m / 2) (by omega) (by omega)

end CssCerts
