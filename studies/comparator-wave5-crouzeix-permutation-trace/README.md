# Comparator wave 5: Crouzeix permutation trace

This study collects 24 mathematical proofs in operator geometry, permutation
Fourier bounds and trace ideals. The proofs cover five Lean 4 blueprint files:
HilbertCrouzeix, PartialPermutation, TraceIdealTransportSupport,
HadamardCubeFiber and DirectCrouzeix. All blueprints carry the tag
`uncompiled_source`. No Lean elaboration or kernel certificate is claimed.

Upstream provenance: `openai/math`.

## Scope

The universal Crouzeix upper bound is outside the claim. The DirectCrouzeix
file contributes only its lower-bound sharpness theorem. The similarly named
`CrouzeixHilbert.hilbert` is not part of this study.

## Files

| File | Purpose |
|---|---|
| `COMPARATOR_WAVE5_FULL_SOLVES.md` | Full proof packet with literal source quotations |
| `RECURSIVE_WHY_PEEL_COMPARATOR_WAVE5.md` | False-bedrock sieve: four tests per proof section |
| `COMPARATOR_WAVE5_ADVERSARIAL_AUDIT.md` | Independent adversarial review of every argument |
| `COMPARATOR_WAVE5_RECEIPT.md` | Verification receipt with stdout hashes |
| `verify_comparator_wave5.py` | Primary finite checker: exact rational arithmetic and mutation controls |
| `verify_comparator_wave5_independent.py` | Independent checker sharing no code with the primary |
| `SHA256SUMS.txt` | SHA-256 manifest for all files |

## Verification

Both verifiers run standalone with no external dependencies beyond the Python
standard library. When the `refs/` directory is absent, the primary verifier
skips its source-quotation check and still executes all mathematical and
mutation checks.

```
python3 -I -B verify_comparator_wave5.py
python3 -I -B verify_comparator_wave5_independent.py
sha256sum -c SHA256SUMS.txt
```

Each verifier exits 0, writes zero bytes to stderr and produces byte-identical
stdout across `-I -B`, `-I -O -B` and `-I -B -W error` modes. Finite checks
test the proofs and their controls. They supply no kernel certificate.
