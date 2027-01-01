# Algebraic Bounds for Self-Checking ZIP Archives and Lossless Compression Loops

This study proves and checks the core algebra behind self-referential ZIP archives and lossless compression loops. It pairs 267 standalone Lean 4.37.1 proofs with an independent Python script using exact integer and rational arithmetic. Researchers and engineers can replay every theorem and calculation without Mathlib or third-party packages.

The proofs cover three areas: CRC-32 fixed points in the finite field `GF(2)[X]/(P)`, linear control of archive checksums using DEFLATE copy distances, and why lossless compression without deletion cannot halt in a finite state space.

## Contents

- `TuringZipAlgebraCore.lean`: 267 standalone public Lean 4.37.1 theorems using only `Init` (no Mathlib, no external imports, no `sorry`, no `admit`, no `native_decide`, no `bv_decide`, and no custom axioms).

- `check_axioms.lean`: runs `#print axioms` on all 267 public theorems (50 need zero axioms, 105 need only `[propext]`, and 112 need only `[propext, Classical.choice, Quot.sound]`).

- `verify_turing_zip_algebra.py`: independent Python standard-library verifier using `int`, `fractions.Fraction`, `zlib`, and `gzip` with zero bare `assert` statements and zero floating-point rounding.

- `SHA256SUMS.txt`: SHA-256 checksums for the study files.

## How to Replay

Run the Python verifier in all three interpreter modes. All three exit with status 0 and produce byte-identical output (stdout SHA-256 `76526e9ae0ca739d61da2d1e124b486b6d5dd9aed9211e7b4608310e816ac36c`, canonical payload SHA-256 `7c7b7c9881ff731b6473a17e0a0b2646bdf8d21af87f367c5c93699c4aeb94c7`):

```bash
python3 -I -B verify_turing_zip_algebra.py > out_ib.json
python3 -I -O -B verify_turing_zip_algebra.py > out_iob.json
python3 -I -B -W error verify_turing_zip_algebra.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile the Lean module with warnings treated as errors, verify it in a fresh kernel checker, run the axiom audit, and check file hashes:

```bash
lean -M 2048 -j 1 -DwarningAsError=true --root=. -o /tmp/TuringZipAlgebraCore.olean TuringZipAlgebraCore.lean
LEAN_PATH="/tmp:$(lean --print-libdir)" leanchecker --fresh TuringZipAlgebraCore
LEAN_PATH="/tmp:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Topic | Lean theorems and Python checks |
|---|---|
| CRC-32 finite field and `Z` fixed points | Models ISO 3309 / IEEE 802.3 CRC-32 (`0x104C11DB7`, reflected `0xEDB88320`) in `GF(2)[X]/(P)` via a depth-5 binary tree. Proves Frobenius `p^(2^32) = p`, primitive order `2^32 - 1 = 3 * 5 * 17 * 257 * 65537`, field invertibility, cubic non-residue `(X^64)^((2^32 - 1)/3) = 0x4ad76ce3 != 1`, and that `g_Z(L) = X^64 (1 + X^(8L) + X^(16L) + X^(24L)) != 1` for every natural number `L`. Every `Z` archive therefore has a unique self-matching `own_crc`. Python also checks Pohlig-Hellman discrete logs across instruction sizes `40..1000`, finding zero singular offsets `<= 65,535` bytes and minimum singular offset `5,947,618` bytes at size `580`. |
| Rank-1 Sherman-Morrison reduction | Proves over any commutative ring that `M = diag(a_i) + 1 * v^T` has an explicit two-sided inverse whenever each `a_i` and `Delta = 1 + sum v_i a_i^(-1)` are units, and exhibits the nonzero kernel vector `a^(-1)` when `Delta = 0`. Python cross-checks exact rational matrices (`k = 1..6`) and `GF(2)[X]/(P)` block systems (`k = 2..4`) against `32k x 32k` binary Gaussian elimination. |
| Affine mod-5 bit-atom ceiling and DEFLATE gadgets | Proves the XOR-to-addition carry curvature law, the bound `2 * d <= e` for every odd modulus `m >= 3`, and the sharp mod-5 bound `d <= floor(e / 2) - 1_{e = 2 (mod 4)}` for all `e >= 1`, with matching constructions for all `e` (`0, 0, 1, 2, 2, 2, 3, 4` for `e = 1..8`). Proves carryless linear CRC-32 control needs at least `64` extra bits and `136` fixed-Huffman token bits. Python builds full-rank (`32/32`) deterministic DEFLATE gadgets (`20` framed bytes using distance code 28 and `23` framed bytes using distance code 20), solves them to CRC-32 `0x12345678`, and inflates them with `zlib` into 5-byte NOP blocks. |
| Bicyclic monoid and injective finite orbits | Formalizes the bicyclic monoid `<C, E | E C = 1>` representing lossless compression `C` and decompression `E`. Proves `C^a E^b` normal forms, associativity, `C E != 1`, the power trichotomy (`c = e`, `c > e`, `e > c`), and mixed-loop collapse. Using constructive finite pigeonhole, proves that every injective map on `Fin N` splits into disjoint pure cycles with zero halting transients. Python checks all `511` words of length `0..8`, all `873` injective maps on `Fin 1..Fin 6`, and monotone size growth under iterated `gzip.compress`. |

## Scope and Limits

The Lean file proves the algebraic identities, finite-field equations, bit-level bounds, and finite-orbit theorems listed above. It does not formalize a binary ZIP parser, an RFC 1951 DEFLATE decoder, or Turing completeness of any external archive generator.

The Pohlig-Hellman offset search across instruction sizes `40..1000`, the `zlib` gadget inflation tests, and the `gzip` size growth checks run in Python rather than in Lean.
