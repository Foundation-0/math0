# Comparator constructions

This study presents three exact proofs and two independent finite checkers. Readers can inspect the arguments and replay the certificates without an external source checkout.

The source is [openai/math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185), commit `a2bbc6fd79ca59f967fa6599169d1e688ca75185`, in `lean/ComparatorChallenges/`.

- `EgyptianFractions` bounds and counts expansions of one as Egyptian fractions.
- `SwitchChain` proves that labelled graphs with the same degree sequence are connected by valid switches.
- `Nagata` constructs a nonzero homogeneous equation for each supported homogeneous prime cycle. This construction is associated with Nagata's counterexample to Hilbert's 14th problem.

The supplied audit records direct Lean 4.34.1 verification of isolated declarations and full file splices. Each isolated declaration uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

Both checkers use exact integer and rational arithmetic and include negative controls. They skip an absent external reference checkout while retaining every mathematical test. `SHA256SUMS.txt` records the final file hashes.
