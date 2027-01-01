# Comparator titans: matrix removal, metric entropy and C1 entropy

Three proofs address challenges from the [openai/math ComparatorChallenges](https://github.com/openai/math/tree/main/lean/ComparatorChallenges) snapshot. Each construction meets the stated Lean theorem. Two standalone scripts check finite identities, examples and controls. The written proofs supply the universal quantifiers and limiting steps that finite computation cannot reach.

## Targets

- `MatrixRemoval.lean:63-71`: exact minimum copy count after any budget of edits on ordered binary tree matrices.
- `MetricEntropyDuality.lean:45-53`: a symmetric convex body whose primal and dual covering numbers separate by a strict integer power.
- `C1EntropyCounterexample.lean:65-67`: a seven-dimensional C1 self-map with zero cover entropy and total homology spectral radius two.

## Files

| File | Role |
|---|---|
| `COMPARATOR_TITANS_SOLVES.md` | Three constructions and proofs |
| `RECURSIVE_WHY_PEEL_COMPARATOR_TITANS.md` | Implication tests against shortcuts |
| `COMPARATOR_TITANS_ADVERSARIAL_AUDIT.md` | Independent audit of all three proofs |
| `COMPARATOR_TITANS_RECEIPT.md` | Targets, status and reproduction steps |
| `verify_comparator_titans.py` | Finite arithmetic checks for all three targets |
| `verify_comparator_titans_independent.py` | Separate re-derivation of the checks |
| `SHA256SUMS.txt` | Digests for the six payload files |

## Verification

Run either script with no arguments:

```sh
python3 -I -B verify_comparator_titans.py
python3 -I -B verify_comparator_titans_independent.py
```

Both exit zero, write nothing to stderr and create no cache files. The three flag combinations `-I -B`, `-I -O -B` and `-I -B -W error` produce byte-identical stdout.

## Status

Lean 4 blueprints are `uncompiled_source`. No kernel verification is claimed. **NO_FORCED_LINK** applies: finite checks do not prove the universal statements. The written proofs supply those steps.
