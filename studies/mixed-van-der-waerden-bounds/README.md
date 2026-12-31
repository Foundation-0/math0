# Eight mixed van der Waerden lower bounds

These colourings improve eight entries in [Wagner’s Table 3](https://hexagonmath.org/pdf/2612.09340v1#page=4).
Each witness comes with a Lean proof and two independent ways to check it in Python.
The largest gain is 131 for W(3,3,4,4,4), from at least 297 to at least 428.

A file name lists the forbidden lengths in colour order.
For example, `witnesses/445.txt` uses digits 0, 1 and 2.
The first two colours avoid four equally spaced terms and the last avoids five.
The first digit colours 1. A file ends with one line feed.

## Reproduce the results

Run these commands from the directory containing this file.
The first block needs a SHA-256 utility, Python 3 and a C++17 compiler with OpenMP.
The audit compiles in a temporary directory and checks two deterministic replays per witness.

```sh
sha256sum -c SHA256SUMS
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
python3 -I -B audit.py
```

For the formal check, use Lean 4.37.1 and the matching checker.
The build prints the axiom dependencies of the general proof and each numerical bound.

```sh
cd lean
lake build --wfail
lake env "$HOME/.local/bin/leanchecker" --fresh -v Bounds
```

[Findings](FINDINGS.md) gives the numbers and the scope of the comparison.
[Report](REPORT.md) describes the search and verification.
[Why remove a point?](WHY_PEEL.md) explains the construction.
[Source data](sources.json) records the comparison rows and the literature checks.
