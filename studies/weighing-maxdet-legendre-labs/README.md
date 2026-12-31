# Exact weighing matrices, maximal determinants, Legendre pairs and LABS energies

This package collects exact combinatorial designs with certificates that any
reader can recheck offline. It contains four new weighing matrices of order 184
with weights 95, 127, 143 and 159, all 45 known maximal determinant values
through order 45, six binary Legendre pairs, fifteen Butson Hadamard matrices,
and 64 low-autocorrelation binary sequence energies for lengths 67 to 130.
Every witness is checked by an exact integer verifier that also rejects 615
deliberate mutations.

## Contents

- `lean/OrthogonalDesigns.lean`: a Lean 4.37.1 development with 38 theorems, importing only `Init`
- `REPORT.md`: the main results and how to read the tables
- `designs/`, `maxdet/`, `legendre/`, `labs/`: sources, notes and search records per family
- `verify_orthogonal_designs_exact.py`: the exact verifier, Python standard library only
- `run_r4.py`, `index_results.py`: the three-mode replay driver and the catalog generator
- `results/`: the 200 checked witness files and `summary.csv`
- `R4.txt`: transcript of the three-mode replay
- `SHA256SUMS`: hashes of every tracked file in this directory except itself
- `lean/lakefile.toml` and `lean/lean-toolchain`: the Lean package definition

## Verification

Lean kernel, from `lean/`:

```sh
lake build
lake env leanchecker --fresh OrthogonalDesigns
```

Both commands return RC=0. The development states 38 theorems and contains no
`sorry`, `admit`, `axiom`, `native_decide` or `unsafe`.

Exact replay, CPU only, Python standard library, from this directory:

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

`run_r4.py` runs the verifier and the restricted Butson search in three modes
(isolated, optimized, and with warnings treated as errors), requires
byte-identical output across modes, and rejects bare `assert` statements in the
Python sources. `R4.txt` records the transcript: 200 witnesses, 615 rejected
mutations, 0 bare asserts.

## Main results

The four order-184 weighing matrices W(184,95), W(184,127), W(184,143) and
W(184,159) are built from eight symmetric length-23 circulants in a signed
eight-square array; each expands to a ternary matrix whose rows are orthogonal
with squared norm equal to the weight. All 45 maximal determinant values
through order 45 match the published records exactly, computed with
fraction-free Bareiss elimination. The Legendre, Butson and LABS witnesses match
the best public benchmarks located. Scope, priority assessment and the exact
obstruction statements are in `REPORT.md` and the family notes.
