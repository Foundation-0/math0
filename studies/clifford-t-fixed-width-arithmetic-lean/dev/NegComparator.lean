import CliffordT

/-!
# Negative controls on the seven-bit comparator

Each altered input is evaluated by the kernel to `false`, and `rejects` confirms that the
kernel refuses the corresponding claim of acceptance.  Unaltered inputs are accepted first,
so the rejections are not caused by a broken harness.
-/

namespace CliffordT.Neg

/-- The kernel proves `b = false` and refuses `b = true`. -/
macro "rejects" b:term : command => `(
  example : ($b : Bool) = false := by
    fail_if_success (have : ($b : Bool) = true := by decide +kernel)
    decide +kernel)

def cmp7 (gs : List Gate) (res : List Nat) : Bool :=
  certify 24 Comparator7.K gs Comparator7.pairs res (coords 0 FamComparator7.corr)
    FamComparator7.outputs

/-! Positive control -/
example : cmp7 Comparator7.body Comparator7.residual = true := by decide +kernel

/-! Altered T sign -/
example : Comparator7.body[32]? = some (.tdg 4) := by decide +kernel
rejects cmp7 (Comparator7.body.set 32 (.t 4)) Comparator7.residual

/-! Wrong target wire -/
example : Comparator7.body[40]? = some (.cx 5 6) := by decide +kernel
rejects cmp7 (Comparator7.body.set 40 (.cx 5 7)) Comparator7.residual

/-! Entry `h` left in place -/
rejects cmp7 Comparator7.ops Comparator7.residual

/-! Claimed cost off by one -/
rejects decide (cost 24 Comparator7.ops = (67, 15, 120, 0))
rejects decide (cost 24 Comparator7.ops = (66, 16, 120, 0))
rejects decide (cost 24 Comparator7.ops = (67, 16, 119, 0))

/-! Missing residual term, the last of the 63 -/
rejects cmp7 Comparator7.body Comparator7.residual.dropLast

end CliffordT.Neg
