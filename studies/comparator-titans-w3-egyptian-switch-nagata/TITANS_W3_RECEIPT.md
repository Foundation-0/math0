# Verification receipt

Upstream `openai/math` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`, under `lean/ComparatorChallenges/`.
Three distinct declarations, zero intersections with the 43 excluded files.

- `EgyptianFractions.lean:64-68` proves finiteness and both bounds for expansions of one.

- `SwitchChain.lean:163-164` proves connectivity of every labelled degree fiber.

- `Nagata.lean:174-181` realizes every specified nonzero homogeneous prime cycle.

The proof appendix delivers three `uncompiled_source` blocks. Direct Lean 4.34.1 checks passed for isolated and full-file splices.
Each isolated declaration uses only `propext`, `Classical.choice` and `Quot.sound`. Full-file warnings concern unrelated upstream declarations.

Both standard-library verifiers passed in the checkout, with the manuscript alone and standalone.
All 18 runs passed. Output was byte-identical per verifier and layout across `-I -B`, `-I -O -B` and `-I -B -W error`.
Each run produced 0 B stderr and PYCACHE=0. All mathematical checks and negative controls ran without the checkout.

The primary verifier rejected 22 mutations. The independent audit records separate checks and output digests.
`SHA256SUMS.txt` covers both verifiers, the proofs, the four-stage sieve, the audit and this receipt.
