# Eight shorter quantum codes with exact distances

These eight CSS codes store more logical qubits than the entries in the [QEC Challenge](https://qecchallenge.com/) snapshot under the same limits on physical qubits and check size and the same minimum distance. The largest gain is 44 logical qubits against 34 at 158 physical qubits, distance 9 and check weight 8.

A CSS code checks bit and phase errors separately. In `[[n,k,d]]`, the code stores `k` logical qubits in `n` physical qubits. The distance `d` counts the fewest qubits an error can affect while changing the stored state without triggering a check. The weight `w` counts the most qubits in any one check.

[Findings](FINDINGS.md) lists the exact parameters and prior limits. The [report](DISCOVERY_REPORT.md) explains how to reproduce the search and why the distance tests cover every shorter logical operator. The comparison uses the published board on 27 December 2026. Worldwide priority and acceptance by the challenge remain open.

## Check the results

Run from this directory on a CPU with Bash, a C++17 compiler supporting 128-bit integers, Python 3.10 or later and Lean 4.37.1. The Python programs use the standard library. The Lean package imports only `Init`.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
sha256sum -c SHA256SUMS
bash src/replay.sh
bash src/oracles.sh
python3 -I -B src/formal.py
```

The first script reconstructs the codes, checks distances in C++, compares against the board and checks the Lean input against the matrices. The second reruns both Python proofs three ways. The last command builds the isolated package with warnings as errors and replays its proofs in a fresh kernel. Run `bash src/replay.sh search` for the optional sampling runs.

## Inspect a code

Each [code file](data/codes/) contains both parity check matrices and two minimum logical operators. A list gives the zero-based indices of the nonzero entries in one binary row. For example, the [158-qubit file](data/codes/158-44-9.json) includes `checks.X`, `checks.Z`, `witness.X` and `witness.Z`. The two deletion lists use the original numbering.

The [results](results/) include exact exclusion counts, ranks, weights and the board comparison. Lean checks the algebra and explicit witnesses. C++ and the two independent Python programs rule out smaller logical operators.
