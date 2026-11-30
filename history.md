# History

Every change to what math0 claims is recorded here. Withdrawn or reclassified results stay listed,
with the reason.

## November 30, 2026: misformalization reports updated

* Reclassified [Green 44](results/green44-green-44/README.md) from "Independent formal proof" to
  "Misformalization found". The Lean refutation of `Green44.green_44` uses N = 100000, where
  N^{9/10} is above N/5, so a block of 10005 small integers survives every upper-half sieve. Once
  N ≥ 5^10 that construction is impossible, so the proof says nothing about Green's question for
  large N, which Price answered in the negative by a different construction. Counts: independent
  formal proofs 18 → 17, misformalization reports 6 → 7.
* Recorded that formal-conjectures has corrected the statements behind five misformalization
  reports: `erdos_1180.variants.optimal` (PR #7217), `erdos_409.parts.i` (PR #8015), and
  `erdos_319`, `erdos_142` and `erdos_142.variants.isTheta` (PR #7990). The refutations still
  check against the pinned commit `c77fdd4` but do not apply to the corrected statements, and
  they settle nothing about the Erdős problems.

## October 17, 2026: initial release

* Verification infrastructure: a Lean 4 project pinned to Mathlib `v4.33.1` and
  google-deepmind/formal-conjectures `c77fdd4`, with the `#math0_proves` / `#math0_refutes` /
  `#math0_answers` audit commands and CI.
* First results; see [CONTENTS.md](CONTENTS.md).
