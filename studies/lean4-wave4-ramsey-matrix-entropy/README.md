# Ramsey matrix and entropy study

This study collects five Lean proof sources for Ramsey configurations, matrix removal and metric entropy duality. It gives readers the preserved statements, proof bodies, source audits and finite checks in one place.

## Status

All five sources are `uncompiled_source`. No elaborator, compiler or proof kernel has checked them. The verifiers check source structure and finite calculations, so they do not establish that the proofs compile or are accepted.

## Contents

- Five `*Proof.lean` files contain the theorem statements and proof bodies.
- Two verifier scripts check declarations, mutations and finite certificates.
- Four reports record the source review, proof obligations and reproduction boundary.
- `SHA256SUMS.txt` covers every other file in this directory.

## Checks

Both verifiers run without a reference directory. Isolated mode, optimised mode and mode with warnings treated as errors all return zero. Each script produces identical output bytes across these modes, writes no standard error and creates no bytecode cache. Compilation and proof kernel acceptance remain unverified.
