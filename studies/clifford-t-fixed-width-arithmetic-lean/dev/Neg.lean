import CliffordT

/-!
# Negative controls

Each altered input is evaluated by the kernel to `false`, and `rejects` confirms that the
kernel refuses the corresponding claim of acceptance.  Unaltered inputs are accepted first,
so the rejections are not caused by a broken harness.  `NegComparator.lean` repeats the
controls on the comparator, including its positive control.
-/

namespace CliffordT.Neg

/-- The kernel proves `b = false` and refuses `b = true`. -/
macro "rejects" b:term : command => `(
  example : ($b : Bool) = false := by
    fail_if_success (have : ($b : Bool) = true := by decide +kernel)
    decide +kernel)

def gf4 (gs : List Gate) (ps : List Pair) (out := FamGF4.outputs) : Bool :=
  certify 12 GF4.K gs ps [] (coords 0 FamGF4.corr) out

def cmp7 (gs : List Gate) (res : List Nat) : Bool :=
  certify 24 Comparator7.K gs Comparator7.pairs res (coords 0 FamComparator7.corr)
    FamComparator7.outputs

/-! Positive controls -/
example : gf4 GF4.body GF4.pairs = true := by decide +kernel

/-! 1. Altered T sign -/
example : GF4.body[30]? = some (.t 8) := by decide +kernel
rejects gf4 (GF4.body.set 30 (.tdg 8)) GF4.pairs

/-! 2. Flipped mask bit: one bit of a closing polynomial, one bit of a phase mask -/
def flippedPairs : List Pair :=
  match GF4.pairs with
  | (s, y, m :: F) :: ps => (s, y, (m ^^^ 4) :: F) :: ps
  | ps => ps
rejects gf4 GF4.body flippedPairs
def flippedPhases : List (Nat × Nat) :=
  match GF4.phases with
  | (m, w) :: R => (m ^^^ 4, w) :: R
  | R => R
rejects decide (exec GF4.K GF4.body (initState 12) = some ⟨GF4.rows28, GF4.K, flippedPhases⟩)

/-! 3. Wrong target wire -/
example : GF4.body[40]? = some (.cx 1 6) := by decide +kernel
rejects gf4 (GF4.body.set 40 (.cx 1 5)) GF4.pairs

/-! 4. Wrong Hadamard count: last `h` removed, one `h` added -/
example : GF4.body.getLast? = some (.h 11) := by decide +kernel
rejects gf4 GF4.body.dropLast GF4.pairs
rejects gf4 (GF4.body ++ [.h 0]) GF4.pairs

/-! 5. Claimed cost off by one in each coordinate -/
rejects decide (cost 12 GF4.ops = (38, 4, 138, 0))
rejects decide (cost 12 GF4.ops = (39, 3, 138, 0))
rejects decide (cost 12 GF4.ops = (39, 4, 137, 0))

/-! 6. Missing residual term, the first of the 63 -/
example : Comparator7.residual.length = 63 := by decide +kernel
rejects cmp7 Comparator7.body Comparator7.residual.tail

/-! 7. Global phase `-1` appended (`xzxz` on wire 0) -/
rejects gf4 (GF4.body ++ [.x 0, .z 0, .x 0, .z 0]) GF4.pairs

/-! 8. Reference with one `ccz` removed -/
example : RefGF4.ops[3]? = some (.ccz 3 5 8) := by decide +kernel
rejects gf4 (RefGF4.ops.eraseIdx 3) RefGF4.pairs

/-! 9. Two output wires exchanged -/
rejects gf4 GF4.body GF4.pairs
  ((FamGF4.outputs.set 0 (FamGF4.outputs.getD 1 [])).set 1 (FamGF4.outputs.getD 0 []))

/-! 10. Operand out of range, repeated operand, `ccz` offered as physical -/
rejects gf4 (GF4.body ++ [.x 12, .x 12]) GF4.pairs
rejects decide (physical 12 (GF4.ops ++ [.x 12]))
rejects decide (wellFormed 12 [.cx 3 3])
rejects decide (physical 12 RefGF4.ops)

end CliffordT.Neg
