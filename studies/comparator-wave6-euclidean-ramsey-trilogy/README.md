# Three exact-scale Euclidean Ramsey proofs

Three mathematical proofs cover transitive subsets, quadratic row independence and circle point configurations in Euclidean Ramsey theory. Each proof fixes an exact finite dimension before any colouring is chosen. The Lean 4 plans are `uncompiled_source`; no compilation is claimed. Two independent Python verifiers exercise the finite constructions and their failure modes.

Upstream provenance: [openai/math](https://github.com/openai/math).

## Files

| File | Purpose |
|---|---|
| `COMPARATOR_WAVE6_FULL_SOLVES.md` | Full proofs with Lean 4 blueprints |
| `RECURSIVE_WHY_PEEL_COMPARATOR_WAVE6.md` | Recursive dependency sieve (T1 to T4) |
| `COMPARATOR_WAVE6_ADVERSARIAL_AUDIT.md` | Independent adversarial audit |
| `COMPARATOR_WAVE6_RECEIPT.md` | Verification receipt |
| `verify_comparator_wave6.py` | Primary exact finite verifier |
| `verify_comparator_wave6_independent.py` | Independent exact finite verifier |
| `SHA256SUMS.txt` | SHA-256 manifest for all artifacts |

## Verification

Both verifiers run standalone with no source checkout. Each passes under three flag sets with byte-identical stdout, exit code 0, empty stderr and no bytecode caches:

```sh
python3 -I -B verify_comparator_wave6.py
python3 -I -O -B verify_comparator_wave6.py
python3 -I -B -W error verify_comparator_wave6.py
```

The same three commands apply to `verify_comparator_wave6_independent.py`. Run `sha256sum -c SHA256SUMS.txt` to check all artifacts.
