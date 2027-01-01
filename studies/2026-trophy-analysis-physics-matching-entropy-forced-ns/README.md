# Matching entropy and forced Navier-Stokes computation

This study bundles two Lean 4 formalisation targets with 39 checked source
modules under `OAI/`, plus two standalone Python verifiers. The targets are
comparator challenges from the `openai/math` benchmark (revision
`a2bbc6fd79ca59f967fa6599169d1e688ca75185`, directory
`lean/ComparatorChallenges`).

## Targets

- `OAI/MatchingEntropy.lean` proves `entropy_main` with coefficient 8 and the
  stronger `entropy_four` with coefficient 4. Both quantify over arbitrary
  finite vertex and edge types and every point of the matching polytope.
- `OAI/ForcedNavierStokesComputation.lean` proves
  `balanced_three_stack_realization`, covering all three uniform families,
  comparison uniqueness and both viscosity clauses.

Both original propositions pass direct application after joint import. The
axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

Status: `uncompiled_source`. The 39 modules were checked during preparation,
but no `.olean` objects are bundled, so the proofs are not re-run by this
repository.

## Verification

Run both standalone verifiers from this directory:

```sh
python3 -I -B verify_trophy_analysis_physics.py
python3 -I -B verify_trophy_analysis_physics_independent.py
```

Each prints a `PASS` line and exits 0. Both also pass under `-I -O -B` and
`-I -B -W error`, with byte-identical stdout across the three modes, empty
stderr and no bytecode caches.

The verifiers check exact finite computations and source structure. They are
not proof checkers for the analytic statements. An optional `refs/` directory holding the upstream sources
enables extra reference checks, but it is not required and is not included.

## Contents

- `OAI/`: 39 Lean 4 modules forming the two proofs.

- `verify_trophy_analysis_physics.py` and
  `verify_trophy_analysis_physics_independent.py`: the two standalone
  verifiers.

- `MATCHING_ENTROPY_ARGUMENT.md` and `FORCED_TRANSPORT_ARGUMENT.md`: the
  mathematical arguments behind the formal proofs.

- `TROPHY_ANALYSIS_PHYSICS_SOLVES.md` and
  `TROPHY_ANALYSIS_ADVERSARIAL_AUDIT.md`: preparation notes and audit.

- `TROPHY_ANALYSIS_RECEIPT.md` and `RECURSIVE_WHY_PEEL_TROPHY_ANALYSIS.md`:
  receipts and scope notes.

- `SHA256SUMS.txt`: SHA-256 checksums for every file in this directory.

- `lakefile.toml` and `lean-toolchain`: pinned toolchain (Lean 4.34.1,
  Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`) for readers
  who want to elaborate the sources themselves.

- `LICENSE`: licence for the bundled sources.
