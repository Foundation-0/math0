# Exact degree-diameter, cage and Ramanujan expander records

This package records exact graph results with certificates that any reader can recheck offline. It covers three strictly improved orders for vertex-transitive Cayley digraphs, 27 reconstructed cage orders, exact adjacency spectra with Sturm sequence certificates, minimum bisection and edge-expansion constants, and a compiled Lean kernel of the Moore and cage bounds. Every claim ships with a replay script that rechecks the stored artifacts using exact integer and rational arithmetic only.

## Contents

- `MooreBounds.lean`: a Lean 4.37.1 kernel with 44 theorems (21 public, 23 private), importing only `Init`
- `REPORT.md`: the main results and how to read the tables
- `DEGREE.md` and `CAGES.md`: directed degree-diameter evidence, cage orders, QC-LDPC tests and restricted nonexistence searches
- `verify_interconnects_cages_exact.py` with `graph_core.py`, `degree.py`, `cages.py`, `expanders.py`, `spectra.py`, `metrics.py`, `bisect_proof.py`, `obstruction.py`, `routing.py`, `inventory.py` and `generate.py`: the exact verifier and its shared modules
- `bfs.c`, `bisect_proof.c` and `cut_search.c` with `cages_src/` and `degree_src/`: the C engines and archived inputs
- `results/`: the checked artifacts, including `summary.csv`
- `R4.txt`: transcript of the three-mode replay
- `SHA256SUMS`: hashes of every tracked file in this directory except itself
- `lakefile.toml` and `lean-toolchain`: the Lean package definition

## Verification

Lean kernel, from this directory:

```sh
lake build
LEAN_PATH="$PWD/.lake/build/lib/lean" leanchecker --fresh MooreBounds
```

Both commands return RC=0. The kernel states 44 theorems and contains no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`.

Exact replay, CPU only, Python standard library and a C11 compiler:

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B -W error run_r4.py
sha256sum -c SHA256SUMS
```

`run_r4.py` runs the verifier in three modes (isolated, optimized, and warnings treated as errors), requires byte-identical stdout and empty stderr across modes, and the verifier rejects bare `assert` statements and float literals in the Python sources. `R4.txt` records the transcript. The replay checks 74 graphs, 51 exact spectra, 15 minimum bisections and 15 exact expansion constants, and rejects a suite of mutated records.

## Main results

Three vertex-transitive Cayley digraphs strictly improve the strongest public orders located on 2026-12-29. Out-degree 3 with diameter 4 reaches order 72 against a prior 60. Out-degree 3 with diameter 6 reaches 360 against 336. Out-degree 4 with diameter 3 reaches 72 against 60. The package makes no claim to optimality or independent priority.

All 27 cage orders were reconstructed from published graph6 files and rechecked. Of 51 exact spectra, 38 satisfy the Ramanujan bound and 13 have strict violations, each recorded with its Sturm certificate. The Moore obstruction section proves that diameter-two equality is possible only for degrees 2, 3, 7 and 57, conditional on the integer multiplicity equations.
