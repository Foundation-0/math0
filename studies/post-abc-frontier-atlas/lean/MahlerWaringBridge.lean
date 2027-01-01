import Theorems.Abc
import MahlerWaring

/-!
# The explicit Waring threshold, relative to the upstream abc theorem

`MahlerWaring.lean` proves the threshold from a hypothesis that copies the statement of
`Theorems.abc_explicit` (lsernau/abc-lean, commit 6b1a33c). This file applies it to the upstream
theorem itself, so the copy cannot have drifted from the original: if it had, this file would
not compile.

The result is exactly as strong as `Theorems.abc_explicit`. Nothing here audits that theorem.
`WaringIdeal k` is the arithmetic condition `3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k ≤ 2 ^ k`. That it
implies `g(k) = 2 ^ k + ⌊(3/2) ^ k⌋ - 2` (Dickson, Pillai, Rubugunday, Niven) is not formalised.
-/

namespace PostAbc

/-- The copied statement holds: it is the upstream theorem. -/
theorem upstreamAbcExplicit : UpstreamAbcExplicit :=
  fun n _ _ _ ha hb hco hadd => Theorems.abc_explicit n ha hb hco hadd

/-- The Waring ideal condition holds for every `k ≥ 2 ^ (2 ^ 113 + 6)`, relative to the upstream
abc theorem. -/
theorem waringIdeal_of_upstream_abc {k : ℕ} (hk : 2 ^ (2 ^ 113 + 6) ≤ k) : WaringIdeal k :=
  waringIdeal_of_upstream upstreamAbcExplicit hk

end PostAbc

#print axioms PostAbc.upstreamAbcExplicit
#print axioms PostAbc.waringIdeal_of_upstream_abc
