# Comparator challenges: hitting, projection and Ramsey

Three complete mathematical proofs for declarations in the `openai/math`
snapshot under `ComparatorChallenges`. Each Lean 4 blueprint carries the
status `uncompiled_source`. No kernel check was run.

## Results

| Target | Conclusion | Key step |
|---|---|---|
| `FormulaHitting` | Prescribed rational matrices hit every eligible nonzero formula over every characteristic-zero field. | A polynomial determinant bounds the first nonzero coefficient by `ns^2`. |
| `ProjectionVolume` | The stated product has ratio `22355476/22020096 > 1` at dimension 20. | Projected facet determinants tile the projection body into `d+1` unit cells per block. |
| `EuclideanRamseySpherical` | Every Ramsey configuration in the statement is cospherical. | A single finite colouring with `(2s+1)^s` colours works in every dimension. |

## Files

- `COMPARATOR_WAVE3_FULL_SOLVES.md` gives the three proofs in full, with
  Lean 4 tactic fragments for each blueprint.

- `COMPARATOR_WAVE3_ADVERSARIAL_AUDIT.md` audits the proofs against the
  source declarations and records stress tests that would break weaker
  arguments.

- `RECURSIVE_WHY_PEEL_COMPARATOR_WAVE3.md` states the four questions
  (scope, shortcut, decisive argument, matched control) for each target.

- `COMPARATOR_WAVE3_RECEIPT.md` records the verification outcome.

- `COMPARATOR_WAVE3_SCAN.tsv` indexes 679 named declarations across 497
  eligible modules, with SHA-256 digests for each declaration range.

- `verify_comparator_wave3.py` replays exact rational arithmetic for the
  hitting order bound, the projection volume ratio and the Ramsey
  colouring obstruction. It uses only the standard library.

- `verify_comparator_wave3_independent.py` reconstructs the same
  certificates from first principles without importing the primary
  script.

## Verification

Both scripts pass under `python3 -I -B`, `python3 -I -O -B` and
`python3 -I -B -W error` with identical stdout, empty stderr and no
bytecode cache. Run `sha256sum -c SHA256SUMS.txt` to check file
integrity. The scripts skip external source-file checks when the
`refs/` directory is absent and still run every finite mathematical
check.
