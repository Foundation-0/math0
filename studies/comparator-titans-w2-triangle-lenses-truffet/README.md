# Comparator proofs for triangle faces, midpoint lenses and tropical elimination

This study gives self-contained arguments and two exact checkers for three declarations. Statement provenance is [openai/math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges) at revision `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. Readers can inspect the proofs and replay the finite certificates.

- `TriangleFace`: proves the tight triangle face correspondence, including the face map and boundary cases.
- `MidpointLenses`: derives the improved coefficient `(9+sqrt(17))/4` in the prose. The appended source block is tagged `uncompiled_source`.
- `TruffetCounterexample`: checks the forced two-step elimination and its strictly suboptimal output.

The full arguments, independent review and challenge stages are included alongside this README.

## Replay

Run from this directory:

```bash
for test in verify_*.py; do
  python3 -I -B "$test"
done
sha256sum -c SHA256SUMS.txt
```

Both programs use exact arithmetic and only the standard library. Source comparisons are skipped when `refs/` is absent. The appendix blocks are source deliveries, not a package build or comparator run.
