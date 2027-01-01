# Hadamard, permutation, Crouzeix and trace source proofs

This study gives researchers four Lean 4 modules and two exact checkers for 23 primary results and one conditional sharpness result. It preserves the comparator interfaces and tests finite examples, structural mutations and file integrity.

**Status: `uncompiled_source`.** No Lean elaboration, build or kernel check has run. A serialized `lake build` followed by `leanchecker --fresh` remains pending. The Crouzeix sharpness result gives a lower bound under a supplied universal bound. It does not prove a general upper bound.

## Lean modules

| File | Purpose | Status |
| --- | --- | --- |
| `HadamardCubeFiberProof.lean` | Cubic-fibre cancellation for six by six complex Hadamard matrices | `uncompiled_source` |
| `PartialPermutationProof.lean` | Complementary-coset bounds using finite-group Fourier analysis | `uncompiled_source` |
| `HilbertCrouzeixProof.lean` | Numerical-range geometry, compression and a conditional Crouzeix lower bound | `uncompiled_source` |
| `TraceIdealTransportSupportProof.lean` | Closed ideals, idempotent extended traces and transport | `uncompiled_source` |

Each module imports only `Mathlib`. The source scanners found no active proof holes or added axioms. This does not establish that the proof terms compile.

## Verification

Run these commands from this directory:

```sh
python3 -I -B verify_lean4_wave3_static.py
python3 -I -O -B verify_lean4_wave3_static.py
python3 -I -B -W error verify_lean4_wave3_static.py
python3 -I -B verify_lean4_wave3_independent.py
python3 -I -O -B verify_lean4_wave3_independent.py
python3 -I -B -W error verify_lean4_wave3_independent.py
sha256sum -c SHA256SUMS.txt
```

All six verifier runs passed without the optional `refs/` tree. Each exited zero with empty stderr and no bytecode cache. Stdout was byte-identical across modes for each verifier.

| Verifier | Stdout bytes | SHA-256 |
| --- | ---: | --- |
| Static | 490 | `1f480186f1983b3a067d34a169c64511b92fd03da830f5e3378d66f8d8800bd5` |
| Independent | 742 | `2fb6026d7e158108846b45779f7f04a614cb5b8e509c70d7c09d04d0036e6865` |

These are static and exact finite checks. They do not replace Lean elaboration or fresh kernel verification.

## Reports and source

Read the [formalisation report](LEAN4_WAVE3_FORMALIZATION_REPORT.md), [proof review](RECURSIVE_WHY_PEEL_LEAN4_WAVE3.md), [adversarial audit](LEAN4_WAVE3_ADVERSARIAL_AUDIT.md) and [source receipt](LEAN4_WAVE3_RECEIPT.md) for details and limits.

The modules adapt Apache-2.0 sources from [openai/math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean) at revision `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. The licence is in `LICENSE`. File headers and the formalisation report record the upstream comparator statements and proof bodies.
