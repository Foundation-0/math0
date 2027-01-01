# Exact tensor complexity lower bounds

This package proves exact lower bounds on the rank and border rank of bilinear
maps given as tensors, with certificates that any reader can recheck. The main
results cover matrix multiplication tensors of every shape with side lengths 2
to 6, small integer arrays, polynomial product rings, and a finite height-rank
theorem for integral tensor decompositions. Every bound ships with a replay
script that rechecks the certificates using exact integer and rational
arithmetic only.

## Contents

- `TensorLowerBounds.lean`: a Lean 4.37.1 kernel with 48 theorems, importing only `Init`
- `REPORT.md`: the main results and how to read the tables
- `BORDER.md`, `STRONG.md`, `SHTUKA.md`: proof notes for the border rank, all-field rank, and height-rank arguments
- `verify_*.py` with `apolar.py`, `constructions.py`, `double.py`, `minor.py`, `quartic.py`: the exact verifiers and their shared constructions
- `certificates/` and `results/`: the checked artifacts
- `R4.txt`: transcript of the three-mode replay
- `SHA256SUMS`: hashes of every tracked file in this directory except itself
- `lakefile.toml` and `lean-toolchain`: the Lean package definition

## Verification

Lean kernel, from this directory:

```sh
lake build
LEAN_PATH="$PWD/.lake/build/lib/lean" leanchecker --fresh TensorLowerBounds
```

Both commands return RC=0. The kernel states 48 theorems and contains no
`sorry`, `admit`, `axiom`, `native_decide` or `unsafe`.

Exact replay, CPU only, Python standard library:

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B run_r4_all.py
sha256sum -c SHA256SUMS
```

`run_r4_all.py` runs each of the three verifiers in three modes (isolated,
optimized, and with warnings treated as errors), requires byte-identical
output across modes, and rejects bare `assert` statements and float literals
in the Python sources. `R4.txt` records the transcript.

## Main results

Over the complex numbers, the 2x2x2 matrix multiplication tensor has rank and
border rank 7. The 3x3x3 tensor has border rank at least 17 and ordinary rank
at least 20. All 35 sorted shapes with physical dimensions 2 to 6 carry exact
lower certificates, and nine of them have matching integral algorithms. Three
explicit integer arrays attain the bound 2n-1 for n = 4, 5, 6. The full tables,
the scope of each test, and the proof arguments are in `REPORT.md` and the three
proof notes.
