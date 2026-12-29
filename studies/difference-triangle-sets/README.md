# Twelve smaller scopes for difference triangle sets

These files give twelve families of integer rulers. Every distance between two marks on one ruler occurs just once across the family. Six families lower the smallest published upper bound I found by two units. The other six lower it by one.

The [results table](FINDINGS.md) links each bound to its coordinates. The [report](REPORT.md) explains the construction and the [source snapshot](sources.json) records the comparison on 27 December 2026. The proofs establish upper bounds. The minimum scopes may be smaller.

## Verify locally

Run these commands from this directory with Bash, a C++17 compiler supporting 128 bit integers, Python 3.10 or later and Lean 4.37.1. The last command uses the local Lean checker installed in the user account.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
sha256sum -c SHA256SUMS
./replay.sh
./prove.sh
```

[Replay](replay.sh) builds both C++ programs, reconstructs every witness from [restart settings](restarts.txt) and compares the bytes. It checks both copies, runs the two independent Python programs in three modes each, matches the coordinates to Lean and runs the rejection tests. Its temporary directory is removed on exit.

[Proof verification](prove.sh) builds [Triangles](lean/Triangles.lean) with warnings treated as errors and checks the compiled module in a fresh environment. It writes build files under the Lean project. The only import is `Init`. The [verification log](verification.txt) records the results for this release.

## Read a witness

The name `n6k6.txt` means six rows and six gaps per row. Each line contains seven marks starting at zero. Read the [six rows](data/n6k6.txt) as one family. Together they give 126 different positive distances and reach 143. A repeated distance in any two rows would invalidate the family.
