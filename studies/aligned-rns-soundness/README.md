# Aligned RNS Soundness

Pure-`Init` Lean 4.37.1 formalization proving correctness of aligned Chinese Remainder Theorem (CRT, reconstructing an integer from remainders modulo pairwise coprime integers) dot products and sign checks, paired with a deterministic Python verifier.

## Contents

- `AlignedRnsSoundness.lean`: 1,048 lines, 71 theorems, importing only `Init` (no Mathlib, no `sorry`, no `admit`, no custom axioms, no `native_decide`).

  - Proves `crt_recovers`: unique balanced reconstruction inside `(-P/2, P/2]` from pairwise coprime moduli.

  - Proves `dot_crt_exact`: modular inner products reconstruct exact signed integer dot products under a Cauchy-Schwarz norm gate.

  - Proves `aligned_rns_sign_certificate`: the reconstructed integer sign matches the exact dot sign whenever the aligned residue window covers the dot magnitude.

  - Separates aligned fixed-point scaling from unaligned dyadic sums and includes Gaussian splitting and quaternion noncommutativity facts.

- `verify_aligned_rns.py`: Standalone Python standard library verifier with zero bare `assert` statements and deterministic output.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 and `leanchecker --fresh` (isolated directory, zero errors, zero warnings):

```bash
lean --root=. -o AlignedRnsSoundness.olean AlignedRnsSoundness.lean
LEAN_PATH=. leanchecker --fresh AlignedRnsSoundness
```

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_aligned_rns.py
python3 -I -O -B verify_aligned_rns.py
python3 -I -B -W error verify_aligned_rns.py
```

Output SHA-256 across all three modes: `9980079e80474e6fdacfa15e50bf6d7071969d2794300f447e69b2c814185af9`.
