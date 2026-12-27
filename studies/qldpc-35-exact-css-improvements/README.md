# Thirty-five CSS codes that raise the capacity limit

The largest gain is [62 logical qubits in 230 physical qubits](data/codes/230-62-11.json) at distance 11 with checks of size at most eight. The best listed code under those limits stores 46. Combining smaller codes also reaches 46.

A CSS code checks bit and phase errors separately. The notation `[[n,k,d]]` means that `n` physical qubits store `k` logical qubits. The distance `d` is the smallest number of qubits on which an undetected error can change the stored state. Check weight counts how many qubits one check touches.

[Findings](FINDINGS.md) lists each gain against the 8,910 CSS entries on the [QEC Challenge](https://qecchallenge.com/) on 27 December 2026. All gains survive unlimited combinations of eligible blocks, including nine prior results and every other code in this collection. Worldwide priority and acceptance by the challenge remain open.

## Reproduce the checks

Run these commands from this directory. They use Bash, an x86-64 CPU with population count, a C++17 compiler with 128-bit integers, Python 3.10 or later and Lean 4.37.1. The Python programs use only the standard library. The proof imports only `Init`.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1
sha256sum -c SHA256SUMS
bash src/replay.sh
bash src/oracles.sh
bash src/formal.sh
```

The replay reconstructs every matrix and witness, runs the C++ distance proof and checks the comparisons. The Python pass repeats both independent exhaustive searches in three interpreter modes. It takes the longest. The formal pass builds in a temporary directory and checks the proofs in a fresh kernel.

## Inspect or reuse a code

The [code files](data/codes/) contain zero-based lists of nonzero positions. Each list in `checks.X` or `checks.Z` describes one row of a binary matrix. Each list in `witness` gives a minimum logical operator. For every code, both distances equal the stated `d`.

The [report](REPORT.md) describes the constructions, limits and proof methods. The [audit table](results/audit.txt) gives ranks, column weights and a best combination of prior codes at each budget. Use `bash src/replay.sh search` to rerun the exploratory searches. Their random draws depend on the C++ standard library. The saved draws use libstdc++.
