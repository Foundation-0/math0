# Nine covering designs

These block lists give upper bounds for nine covering numbers. Each uses fewer blocks than the [final La Jolla archive](https://doi.org/10.5281/zenodo.24119701). The proofs and replay code let readers check the bounds locally.

A block is a set of k points. Every set of t points must lie in some block. The least possible number of blocks on v points is C(v,k,t). A file named `v_k_t_b.txt` contains b lines, each listing one block in increasing order. Point labels run from 0 to v minus 1.

[Findings](FINDINGS.md) lists the bounds and later comparisons. [Report](REPORT.md) describes the search and proofs. [The 38 point construction](WHY_PEEL.md) explains how five designs share blocks.

## Reproduce the checks

Run these commands from the extracted directory with Python 3.10 or later, a C++17 compiler with OpenMP, and the pinned Lean toolchain.

```sh
sha256sum -c SHA256SUMS
python3 -I -B check.py
python3 -I -B pack_lean.py
cd lean
export LEAN_NUM_THREADS=2
lake build --wfail
lake env "$HOME/.local/bin/leanchecker" --fresh -v Coverings
```

The first script checks both Python programs, compiles the search in a temporary directory, compares each replay byte for byte, and tests damaged files. The second reconstructs the data and theorem declarations after the common Lean definitions. The kernel checks those definitions too.

For a single replay, run the following from the package directory.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
g++ -O3 -std=c++17 -fopenmp search.cpp -o /tmp/cover-search
/tmp/cover-search 20 8 6 | cmp - blocks/20_8_6_1644.txt
```

The archive comparison uses Daniel M. Gordon and contributors' [La Jolla Coverings Repository](https://dmgordon.org/covering-designs/) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The file `sources.json` records the extracted bounds, input digest, later sources, witness hashes and search seeds.
