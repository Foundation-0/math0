# Cayley degree-diameter interconnects and a girth-seven cage

This study reports explicit vertex-transitive graphs that beat published degree-diameter table entries, plus a 14,204-vertex graph of girth seven that lowers the (20,7) cage upper bound from 14,232. Every witness ships as a JSON file with ordered adjacency rows, transitive permutations, distance layers, exact port loads and spectral certificates. An independent Python checker re-derives each claim from the raw adjacency data and rejects 244 of 244 targeted mutations. A Lean 4 file proves the general theorems behind the constructions.

[REPORT.md](REPORT.md) gives the full comparison tables, construction details and obstruction results.

## Results

Four directed orders strictly exceed every comparison checked for their cells. AGL(2,3) gives 432 vertices at degree 3, diameter 6, up from the 360-vertex sibling result in [#471](https://github.com/Foundation-0/math0/pull/471), which this witness supersedes. PSL(2,31) x C3 gives 44,640 at degree 4, diameter 9, up from 42,504. The other gains are 12,600 at (3,10) and 1,440 at (4,6). Ten undirected Cayley graphs improve their table cells, five general undirected graphs do the same, and the cage witness qualifies in the unrestricted cage table. The comparison index has 25 strict rows covering 21 distinct witnesses. These improvements are against the recorded comparison sources, not a claim of global priority or optimality.

The cage graph has 14,204 vertices, diameter 6 and girth 7. Its vertices have different distance distributions, so this particular graph is not vertex-transitive. This does not exclude other transitive graphs of the same order. That makes it an unrestricted cage result only.

## Layout

- `results/interconnects/` holds the 20 graph witnesses as JSON files.
- `results/cages/` holds the cage witness, its quality receipt and the House of Graphs snapshot.
- `results/comparisons.csv` is the index of all 25 strict improvements.
- `lean/CayleySchreierInterconnects.lean` proves Cayley transitivity, coset degree formulas, the directed Moore bound and its strictness when both parameters are at least two.
- `verify_wave2_interconnects_exact.py` is the standalone exact checker. It uses only the Python standard library.
- `run_r4_all.py` replays the full verification offline.
- `cages/`, `cosets/`, `lifts/`, `search/`, `sources/` contain the construction code, audit proofs and retrieved baseline tables.

## Replay

Run from this directory. The Python programs need only the standard library. The Lean build uses the pinned toolchain in `lean/lean-toolchain`.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 -I -B run_r4_all.py
python3 -I -O -B run_r4_all.py
python3 -I -B -W error run_r4_all.py
sh parity.sh
cd lean && lake build && lake env leanchecker --fresh CayleySchreierInterconnects
```

The three Python modes must produce byte-identical output, matching `R4.txt`. The Lean file imports only `Init` and contains no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`.

## Verification

`SHA256SUMS` covers every tracked file. The R4 replay rejects 244 of 244 mutations across the 20 interconnects, 10 annihilator alterations and 14 cage tests. The cage replay in `cages/replay.py` rebuilds its graph in a temporary directory and checks it against the stored witness. The coset audit in `cosets/AUDIT.md` rules out any regular automorphism subgroup for the three non-Cayley witnesses.
