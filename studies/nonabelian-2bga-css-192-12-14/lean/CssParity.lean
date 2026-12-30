prelude
import LibPart

/-! Fold even-length bit strings in half before computing their parity. -/

namespace CssCerts

private theorem parF_add (m n x : Nat) :
    parF (m + n) x = Bool.xor (parF m x) (parF n (x >>> m)) := by
  induction n with
  | zero => simp [parF]
  | succ n ih =>
    rw [Nat.add_succ, parF, ih, parF, Nat.testBit_shiftRight, Bool.xor_assoc]

/-- Read parity starting at the least significant bit, as in `xorMask`. -/
theorem parF_succ (n x : Nat) :
    parF (n + 1) x = Bool.xor (x.testBit 0) (parF n (x / 2)) := by
  rw [Nat.add_comm n, parF_add]
  simp [parF, Nat.shiftRight_eq_div_pow]

private theorem parF_double (n x : Nat) :
    parF (n + n) x = parF n (x ^^^ (x >>> n)) := by
  rw [parF_add, parF_xor]

/-- Six shifts and XORs reduce each 192-bit pairing to three bits of parity.
Only the low half matters at each step, so no intermediate masks are needed. -/
theorem dot192_eq : dot 192 = fun a b =>
    let x := a &&& b
    let x := x ^^^ (x >>> 96)
    let x := x ^^^ (x >>> 48)
    let x := x ^^^ (x >>> 24)
    let x := x ^^^ (x >>> 12)
    let x := x ^^^ (x >>> 6)
    parF 3 (x ^^^ (x >>> 3)) := by
  funext a b
  unfold dot
  rw [parF_double 96, parF_double 48, parF_double 24, parF_double 12, parF_double 6, parF_double 3]

end CssCerts
