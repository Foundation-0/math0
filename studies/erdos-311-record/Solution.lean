module

public import Erdos311

@[expose] public section

/-!
# Solution

Every declaration listed in `comparator.json` is proved, under the name stated in
`Challenge.lean`, in the proof modules imported here. No statement is restated, so the
names resolve to the proofs themselves:

* `Gap311.gap_lower`, `Gap311.threshold_iff`, `Gap311.weighted_spacing`,
  `Gap311.three_factor`: `Erdos311/Gap311.lean`.
* `Peel.endpoint`: `Erdos311/Scalar.lean`; `Peel.record_bound`: `Erdos311/Peel.lean`;
  `Peel.limit_record`: `Erdos311/Transfer.lean`.
* `Dual311.valid`, `Dual311.phases`, `Dual311.obstruction`, `Dual311.extension`:
  `Erdos311/Dual311.lean`.
* `Frequent.unsigned_density`: `Erdos311/Frequent.lean`.

The definitions they mention live in `Erdos311/Defs.lean`, which is also the first part of
`Challenge.lean`, byte for byte. `scripts/check.sh` checks that identity, the kernel types
and the transitive local definitions of all twelve statements, and the axioms of all 72
theorems in the proof modules.
-/
