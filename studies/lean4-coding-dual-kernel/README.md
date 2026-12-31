# Lean 4 Coding Dual Kernel

Exact optimal-dimension certificates for ten linear codes over GF(2), GF(3), GF(4), and GF(5), formalized in Lean 4.37.1 using only `import Init`.

## What this is

This study proves ten exact values of the maximum dimension `k` for linear codes with given length `n` and minimum distance `d`:

| Field | Length n | Distance d | Maximum k |
|---|---:|---:|---:|
| GF(2) | 124 | 5 | 110 |
| GF(2) | 125 | 6 | 110 |
| GF(3) | 57 | 35 | 6 |
| GF(3) | 99 | 62 | 7 |
| GF(3) | 108 | 68 | 7 |
| GF(3) | 111 | 70 | 7 |
| GF(4) | 59 | 5 | 51 |
| GF(4) | 81 | 58 | 5 |
| GF(4) | 119 | 5 | 110 |
| GF(5) | 59 | 44 | 5 |

Each result pairs an explicit code construction (lower bound) with a proof that no larger dimension is possible (upper bound).

## Files

- `CodingDualKernel.lean`: reusable mathematics. Finite fields GF(2..5), Krawtchouk polynomials, MacWilliams duality, Delsarte LP bound, residual-code bound, ternary quadratic-form weight-mod-3 bound.
- `NewOptimalCodesCert.lean`: the ten optimal-dimension theorems with their constructions and upper-bound proofs.
- `verify_coding_kernel_certs.py`: independent Python replay of all numerical certificates.
- `REPORT.md`: detailed mathematical exposition.
- `R4.txt`: reference output of the Python verifier (three modes, byte-identical).
- `SHA256SUMS`: SHA-256 manifest of all files.

## Verification

```sh
# Lean build (zero warnings)
lake build

# Fresh kernel verification
lake env leanchecker --fresh CodingDualKernel
lake env leanchecker --fresh NewOptimalCodesCert

# Python replay (three modes, byte-identical output)
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_coding_kernel_certs.py
python3 -I -O -B verify_coding_kernel_certs.py
python3 -I -B -W error verify_coding_kernel_certs.py

# Manifest check
sha256sum -c SHA256SUMS
```

Both Lean modules import only `Init`. No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, or `partial` appears anywhere. The kernel checker confirms zero custom axioms.
