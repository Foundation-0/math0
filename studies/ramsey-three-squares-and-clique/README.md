# A 36-vertex colouring for three squares and a clique

The [matrix](colouring.txt) proves \(R(C_4,C_4,C_4,K_4)\ge 37\). It assigns one of four colours to every edge of the complete graph on 36 vertices. The first three colours avoid four-cycles. The fourth avoids a clique on four vertices.

Vertices are numbered 0 through 35. Each line contains 36 characters followed by a line feed. The diagonal is `-`. The digits `0`, `1`, `2` and `3` mean red, green, blue and black. A cycle may have chords of any colour.

## Reproduce the certificate

From this directory, run

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
bash verify.sh
```

The script needs Bash, GNU core utilities, a C++17 compiler available as `g++`, Python 3.10 or newer, Lean 4.37.1 with Lake, and the matching checker in the user's local bin directory. It builds in a temporary directory beside this one and removes it on exit. The proof imports only `Init`.

The script checks the file hashes, regenerates the matrix and compares every byte. It then runs the exhaustive C++ test, both Python oracles in three modes, the mutation tests and the structural analysis. A clean Lean build and a fresh kernel check finish the run.

| File | Purpose |
| --- | --- |
| [FINDINGS.md](FINDINGS.md) | Numerical comparison, literature and scope |
| [REPORT.md](REPORT.md) | Construction, extension obstruction and proof |
| [citations.json](citations.json) | Sources, PDF hashes and search terms |
| [search.cpp](search.cpp) | Deterministic search on the nine classes |
| [check.cpp](check.cpp) | All 58,905 four-vertex sets |
| [oracle_a.py](oracle_a.py) | Perfect matchings within a four-set |
| [oracle_b.py](oracle_b.py) | Common neighbours and descending cliques |
| [test_checks.py](test_checks.py) | Ten mutations and isolated interpreter runs |
| [structure.py](structure.py) | Class sizes, rotation and extension tests |
| [SquareClique.lean](SquareClique.lean) | Lower bound and its extension to joins of copies |

The expected edge counts are 84, 84, 84 and 378. All four violation counts must be zero. The main theorem is `SquareClique.ramsey_lower_bound`.

## Earlier local witness: extension obstruction

The [35-vertex supplement](earlier-35/README.md) preserves the analysis of the earlier witness in #404. It is not another record; the present 36-vertex certificate determines the stronger lower bound of 37.
