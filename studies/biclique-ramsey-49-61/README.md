# Four Ramsey lower bounds from two colourings

Two edge colourings raise four lower bounds in the [18th revision of Small Ramsey Numbers](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=23). The matrices and proofs let readers check each inequality from the definition.

Write $R(H,H)$ for the least order of a complete graph whose every red and blue edge colouring contains a single-colour copy of $H$. In $K_{s,t}$, all edges between sets of $s$ and $t$ vertices must be present. Edges within either set can have any colour.

| Target $H$ | DS1 §3.3.1(k), p. 23 | Certified $R(H,H)$ | Gain | Proof |
| --- | ---: | ---: | ---: | --- |
| $K_{3,8}$ | ≥ 43 | ≥ 50 | 7 | `ramsey_K3_8` |
| $K_{4,5}$ | ≥ 42 | ≥ 50 | 8 | `ramsey_K4_5` |
| $K_{4,6}$ | ≥ 43 | ≥ 50 | 7 | `ramsey_K4_6` |
| $K_{4,7}$ | ≥ 54 | ≥ 62 | 8 | `ramsey_K4_7` |

The survey gives no numerical upper bound in these four entries. The comparison counts four survey entries, two matrices and one implication. Deleting a vertex from the six-vertex side of a $K_{4,6}$ would leave a $K_{4,5}$. The [literature check](SOURCES.md) covers the scope of the comparison. Publication priority remains unconfirmed.

## What the matrices show

For a fixed colour, a set of $s$ vertices belongs to a copy of $K_{s,t}$ on its smaller side precisely when at least $t$ vertices see all of them in that colour. The maximum counts below are the same in each colour. A colouring on $n$ vertices avoiding the target gives a lower bound of $n+1$.

| Matrix | Set size | Sets per colour | Maximum common neighbours | Sets attaining it per colour |
| --- | ---: | ---: | ---: | ---: |
| [Peisert, order 49](p49.txt) | 3 | 18,424 | 7 | 1,568 |
| Same matrix | 4 | 211,876 | 4 | 32,634 |
| [Paley, order 61](p61.txt) | 4 | 521,855 | 6 | 9,150 |

Each row of a matrix lists the colours from one vertex to all vertices in order. The diagonal is `x`. Both matrices are symmetric. [Why the choices of directions matter](WHY_PEEL.md) explains the construction and the separate search on 37 vertices.

## Verification

With the pinned Lean 4.37.1 toolchain, a C++17 compiler and Python 3 installed, run [the replay script](replay.sh) from a clean extraction. The script specifies the path for the separate proof checker. It verifies the manifest, rebuilds both matrices, compares every bit with the proof inputs and runs the independent checks before building and replaying the proofs.

The [formalisation](lean/Bicliques.lean) imports only `Init`. Each theorem exhibits a symmetric colouring and excludes every pair of disjoint lists of distinct vertices of the indicated lengths. The kernel checks the finite computations, including the permutations used to reduce the search. All four theorems have zero axiom dependencies.

The [C++ verifier](check.cpp) intersects bit masks. One Python verifier [intersects sets](intersect.py), while the other [counts incidences](incidences.py) from each potential common neighbour. The [audit](audit.py) compares the seven outputs byte for byte across three Python modes and checks rejection of six edge changes and six format errors per run.

The [verification log](verification.txt) records the checks. The [histograms](histograms.txt) record the order, colour, set size, number of sets and maximum, followed by frequencies starting at zero common neighbours. The [exploratory calculations](explore.sh) run separately. None of the four inequalities depends on an unsuccessful search.
