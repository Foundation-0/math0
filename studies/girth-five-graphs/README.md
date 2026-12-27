# Graphs of girth at least five

Eight graphs on 137 through 144 vertices improve the largest published edge counts located by 27 December 2026. None contains a triangle or a four-cycle. Each has more edges than any graph of its order obtained by deleting vertices from a published 145-vertex example.

[Findings](FINDINGS.md) lists those eight bounds and 23 further table updates. The latter counts can also be reached from published graphs by adding or deleting vertices. [Report](REPORT.md) gives the construction, sources and limits of the comparison. The exact maxima remain open.

## Verify the graphs

Run these commands from the package root. The Python checks use only the standard library. The graph checks and proofs work offline with the listed tools installed.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
sha256sum -c SHA256SUMS
python3 -I -B src/test.py
build=$(mktemp -d)
g++ -O3 -march=native -std=c++17 src/verify.cpp -o "$build/verify"
"$build/verify"
```

The test script runs `src/intersect.py` and `src/paths.py` in separate processes. Each accepts an optional path to a replacement edge file. Both check all 31 graphs against the Lean data. The C++ verifier counts closed walks.

## Check the proofs

Lean 4.37.1 needs only `Init`. The fresh check requires the matching checker.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
cd lean
lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh Girth
```

In [Girth.lean](lean/Girth.lean), `graph140` proves the explicit graph has 140 vertices, 742 edges and the required girth. The theorem `bound140` proves existence and the inequality $735 < 742$. The same naming scheme covers all orders. The [check log](data/verification.txt) lists the theorem dependencies. Publication dates and priority are outside the proof.

## Reproduce the search

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
build=$(mktemp -d)
g++ -O3 -march=native -std=c++17 src/search.cpp -o "$build/search"
"$build/search" > "$build/edges" 2> "$build/cuts"
cmp data/edges.txt "$build/edges"
cmp data/cuts.txt "$build/cuts"
```

Each graph in `data/edges.txt` starts with its vertex count $n$ and edge count $m$. The next $m$ lines are sorted pairs $u<v$, numbered from zero. Each row in `data/claims.txt` gives $n$, the best published count located and the new count. The cut file stores 18 deletion masks after each order below 162.

## Reproduce the comparison with neighbouring orders

This separate check downloads one public notebook, verifies its digest and reads the graph literals without running the notebook. For an offline run, replace `--fetch` with the path to the same notebook. The [source snapshot](data/sources.json) identifies the version.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
python3 -I -B src/compare.py --fetch
```

The [comparison data](data/comparisons.json) gives either a list of vertices to delete or one list of earlier neighbours for each new vertex. The script verifies the resulting counts and exhaustively checks the eight maxima within the 145-vertex example.
