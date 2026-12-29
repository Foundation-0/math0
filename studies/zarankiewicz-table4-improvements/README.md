# Five exact Zarankiewicz families

The maximum is **78** ones in a 6 × 20 binary matrix and **68** in a 7 × 14 matrix when no three rows share five columns of ones. These values lower two published upper bounds by one each. The package contains explicit matrices and proofs of optimality.

[Findings](FINDINGS.md) compares all five cases with the published table and identifies which bounds follow from earlier work. The [report](REPORT.md) gives the proofs for every nonnegative integer parameter.

## Reproduce the checks

From this directory, run the following commands in order.

```sh
sha256sum -c SHA256SUMS
./verify.sh
./verify_lean.sh
```

The first script needs Bash, a C++20 compiler named `g++` and Python 3.10 or later. It rebuilds the search, compares its output with `witnesses.dat`, runs both independent checks in three interpreter modes and tests a damaged matrix. The search uses one CPU thread.

The second script needs Lean 4.37.1, Lake, a user session with systemd and cgroup v2, and the checker installed in the user's local bin directory. It limits the job to 480 MiB with swap disabled. It builds the standalone package with warnings as errors and replays the module from a fresh environment.

For a direct replay on a host with equivalent resource limits, run these commands from this directory.

```sh
cd lean
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
lake build --wfail
LEAN_PATH="$PWD/.lake/build/lib/lean" "$HOME/.local/bin/leanchecker" --fresh -v Blitz
```

## Read a matrix

Each line of `witnesses.dat` begins with the row and column counts. Each subsequent decimal integer represents one column. Bit zero is the first row. A repeated integer contributes another column. Both checkers compare these masks with the lists in [the proof](lean/Blitz.lean).

The saved [search and oracle output](evidence/oracles.log) and [build and replay output](evidence/lean.log) record the successful runs. The checksum file covers every shipped file except itself.
