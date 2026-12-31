# Twelve shorter rulers with bounded difference counts

Twenty marks fit in 95 positions when each positive distance may occur three times. The previous published diameter I found was 116. This ruler has diameter 94.

The [results table](FINDINGS.md) gives twelve improvements for generalised Golomb rulers, also called thin Sidon sets. Each row has a [list of marks](data/rulers.txt) and a [Lean proof](lean/Rulers.lean). The [report](REPORT.md) gives the source tables, the search method and the limits of the record comparison.

## One example

The twenty marks are

```text
0 3 5 7 11 21 28 29 38 43 49 58 61 68 77 80 88 92 93 94
```

Distance one occurs in the pairs (28, 29), (92, 93) and (93, 94). No distance occurs more than three times among the 190 pairs. Adding one to every mark gives a subset of the integers from 1 through 95.

## Reproduce the results

Run the following command from the directory containing this file. It needs Bash, Python 3.10 or later, a C++17 compiler named `g++`, the standard Unix checksum tools and Lean 4.37.1 with Lake. The fresh checker must be available at `$HOME/.local/bin/leanchecker`.

```sh
bash verify.sh
```

The script checks the file hashes, runs two independent Python checks in three modes, tests damaged inputs, regenerates the modular comparisons and replays the twelve seeds. It builds the Lean project in a temporary directory and checks the compiled module again.

For just the formal proofs, run

```sh
cd lean
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
lake build
lake env "$HOME/.local/bin/leanchecker" --fresh Rulers
```

The proof establishes an upper bound on each minimum diameter. It also establishes that each particular ruler fills its interval as far as a single insertion allows. Other arrangements might fit in fewer positions.
