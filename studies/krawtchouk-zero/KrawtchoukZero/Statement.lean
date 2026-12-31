import KrawtchoukZero.Parity
/-!
# The open statement and the part proved here

`Conjecture` is the statement of `Mathoverflow515696.coeff_ne_zero`, with this
package's `coeff` (same sum, same `choose` equations). It is not proved here.
`conjecture_of_odd` proves it on every triple where `C(A+B, k)` is odd.
-/

namespace KrawtchoukZero

/-- The open statement (not proved here). -/
def Conjecture : Prop :=
  ∀ A B k : Nat, 9 ≤ A → A ≤ k → 2 * k + 9 ≤ A + B → coeff A B k ≠ 0

theorem conjecture_of_odd (A B k : Nat) (_hA : 9 ≤ A) (_hk : A ≤ k) (_h : 2 * k + 9 ≤ A + B)
    (hodd : choose (A + B) k % 2 = 1) : coeff A B k ≠ 0 :=
  coeff_ne_zero_of_odd A B k hodd

end KrawtchoukZero
