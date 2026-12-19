# Graph planarity and Kuratowski certificates

This repository checks explicit embeddings, subdivisions, contraction models,
colorings and crossing lower bounds. Each claim concerns a labeled finite
graph. All certificate arithmetic is integral. Only the benchmark uses
floating point.

## Run

Use Linux, Python 3.10 or newer, Make, `sha256sum`, `cmp` and a C11 compiler
with target attributes, ASan and UBSan. Python uses only the standard library.

```sh
make check
```

The check sets `OMP_NUM_THREADS=1`, validates [SHA256SUMS](SHA256SUMS),
regenerates the dataset in memory and runs both Python programs with
`-I -B`, `-I -O -B` and `-I -B -W error`. It compares the three native input
streams byte for byte, runs sanitized and optimized C binaries, then times
the optimized kernels. Unsupported vector backends are skipped at runtime.

- `python3 -I -B verify.py` checks the stored witnesses and injects faults.
- `make regenerate` replaces the five JSONL files and their manifest.
- `make bench` verifies the inputs and repeats the native benchmark.
- `make clean` removes the build directory.

[generate.py](generate.py) constructs the witnesses.
[verify.py](verify.py) independently defines the graphs by adjacency
predicates and checks the data without importing the generator. The
[native verifier](native/verify.c) implements its own graph and permutation
algorithms. It receives indices, bit rows and expected answers through a
decimal text stream.

## Rotation systems

[The map records](data/maps.jsonl) contain 29 spherical maps, their 29
duals and three toroidal maps. Vertices, darts and array indices start at
zero. Number the cycles of each permutation in order of least dart.

The permutation $\sigma$ rotates outgoing darts about each vertex.
The fixed-point-free involution $\alpha$ pairs the two darts of every
edge. The next dart on a face is $\varphi(i)=\sigma(\alpha(i))$.
The checker requires a single connected component. Thickening vertices
to oriented disks and edges to untwisted bands gives one boundary
component per face cycle. Capping these boundaries yields a closed
orientable surface with

$$
V=c(\sigma),\quad E=c(\alpha),\quad F=c(\varphi),\qquad
\chi=V-E+F=2-2g.
$$

The orientable genus is $g$. The Euler genus is $2g$.
See [Erickson on surface maps](https://jeffe.cs.illinois.edu/teaching/comptop/2020/notes/19-surface-maps.html)
for the topological construction.

| Graph | V | E | F | Face length | g |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tetrahedron | 4 | 6 | 4 | 3 | 0 |
| Cube | 8 | 12 | 6 | 4 | 0 |
| Octahedron | 6 | 12 | 8 | 3 | 0 |
| Dodecahedron | 20 | 30 | 12 | 5 | 0 |
| Icosahedron | 12 | 30 | 20 | 3 | 0 |
| Fritsch | 9 | 21 | 14 | 3 | 0 |
| $K_5$ | 5 | 10 | 5 | 4 | 1 |
| $K_{3,3}$ | 6 | 9 | 3 | 6 | 1 |
| $K_7$ | 7 | 21 | 14 | 3 | 1 |

The spherical set includes bipyramids, stacked triangulations, rectangular
grids and three $K_{2,r}$ graphs. All 20 triangulated primals satisfy
$E=3V-6$ and $2E=3F$. All eight bipartite primals have explicit two-colorings
and satisfy $E\le 2V-4$. The toroidal examples violate the corresponding
planar bounds, so their genus is minimal. For the seven-vertex triangulation,
the neighbor offsets modulo seven are $1,3,2,-1,-3,-2$ in cyclic order.

### Duality on labeled darts

Use the inverse vertex and face orders and transport the edge involution
along $\varphi$.

$$
\sigma^*=\varphi^{-1},\qquad
\alpha^*=\varphi\alpha\varphi^{-1}=\sigma\alpha\sigma^{-1},\qquad
\varphi^*=\sigma^{-1}.
$$

Indeed $\sigma^*\alpha^*=\alpha\varphi^{-1}=\sigma^{-1}$.
An edge with darts $i,\alpha(i)$ maps to the pair
$\varphi(i),\varphi(\alpha(i))$ on the same two incident face cycles.
The checker evaluates the three identities in both directions, including
exact recovery of every edge pair. Holding $\alpha$ fixed would generally
break the inverse-order convention.

A dual two-coloring alternates around each primal vertex, forcing even
degree. Conversely an even-degree plane graph decomposes into edge-disjoint
cycles. Color a face by the parity of the number of cycle interiors
containing it. Crossing an edge changes that parity. The checker tests both
directions on every spherical map. The seven grid and $K_{2,r}$ duals have
parallel edges. Degrees and face traversals retain multiplicity, while
coloring and adjacency queries use the underlying simple graph.

## Nonplanarity witnesses

[Obstruction records](data/obstructions.jsonl) list the host edges, branch
vertices, paths and connected bags. The density tests for simple planar
graphs with $V\ge3$ give $10>9$ for $K_5$, $9>8$ for the explicitly
bipartite $K_{3,3}$, and $32>28$ for the bipartite four-cube.

A subdivision supplies a simple path per target edge in lexicographic
order. Branches are distinct. Interiors avoid all branches and one
another. A minor supplies one nonempty connected bag per target vertex.
The checker contracts disjoint bags, discards unused vertices and checks
every required quotient edge. Extra edges may be deleted.

| Host | Subdivision | Contraction targets |
| --- | --- | --- |
| $K_5$ and a $K_5$ with one edge split twice | $K_5$ | $K_5$ |
| $K_{3,3}$, $Q_4$ and the Möbius ladder $M_8$ | $K_{3,3}$ | $K_{3,3}$ |
| Petersen | $K_{3,3}$ | $K_{3,3}$ and $K_5$ |

Petersen has the outer pentagon $0,\ldots,4$, the inner star $5,\ldots,9$
and spokes $i\sim i+5$. Contracting the five spokes gives $K_5$.
For the subdivision use sides $(0,2,8)$ and $(1,3,5)$. Replace three
cross edges by paths $0,4,3$ and $2,7,5$ and $8,6,1$. The remaining
six paths are edges. A $K_5$ subdivision would require five vertices
of degree at least four. The checker rejects all 252 candidate sets
because every degree is three.

## Colorings and the Fritsch obstruction

[Color records](data/colors.jsonl) give a proper four-coloring and a
five-color insertion trace for every planar primal and dual. At each
deletion, $2E\le 6V-12<6V$ for $V\ge3$, so some degree is at most
five. Smaller graphs are immediate. Reverse the deletions. If all five
colors appear around an inserted vertex, try the neighbors in cyclic
positions 0 and 2. If a two-color path joins them, that path and the two
incident edges form a separating cycle. Positions 1 and 3 lie on opposite
sides and use two different colors from the path. Swapping a whole
component of this second pair frees a color. The Fritsch and icosahedral
traces exercise the first and second choices respectively.

The [nine-vertex witness](data/fritsch.jsonl) augments each rectangular
face of a triangular prism with an apex joined to its four corners.
A greedy insertion reaches the partial coloring
`[0,4,3,2,3,4,1,2,1]`, where zero marks the hole. Around vertex 0 the
neighbors $6,3,8,2,1$ have colors $1,2,1,3,4$. No single interchange
frees a color.

| Proposed interchange | Initial component | Component after the other swap |
| --- | --- | --- |
| $1\leftrightarrow3$ from vertex 6 | 4, 6 | 2, 4, 5, 6 |
| $1\leftrightarrow4$ from vertex 8 | 5, 8 | 1, 4, 5, 8 |

Applying both original swaps gives vertices 4 and 5 the same color.
Recomputing the second component in either order leaves all four rim
colors present. A different sequence succeeds. Swap colors 2 and 1 on
vertices 3, 6, 8, then 4 and 1 on vertex 1. Give vertex 0 color 4.
The result is `[4,1,3,1,3,4,2,2,2]`. This refutes the two-interchange
step in Kempe's 1879 argument. See
[Gethner et al., sections 2–3](https://msp.org/involve/2009/2-3/involve-v2-n3-p01-s.pdf).

## Crossing lower bounds

Deleting an edge at each remaining crossing leaves a planar graph.
Hence $\operatorname{cr}(G)\ge m-3n+6$ for simple graphs of order
$n\ge3$ with $m$ edges. For bipartite graphs use $m-2n+4$.

The [Ajtai–Chvátal–Newborn–Szemerédi crossing lemma in its 1/64 form](https://faculty.etsu.edu/gardnerr/5340/notes-Bondy-Murty-GT/Bondy-Murty-GT-13-2.pdf#page=3)
requires $m\ge4n$. In a minimum drawing in general position each crossing
has four endpoints. Adjacent edges can be uncrossed by exchanging their
initial arcs and removing loops. Retaining vertices independently with
probability $p$ gives $p^4\operatorname{cr}(G)\ge p^2m-3pn$.
Choosing $p=4n/m$ yields $m^3/(64n^2)$. The dense control $K_{10}$
checks this substitution by integer cross-multiplication.

The first three graphs below fall outside that density range.
[Crossing records](data/crossings.jsonl) instead enumerate every vertex
subset at $p=3/4$. Let $b(S)$ be the nonnegative part of the applicable
linear bound on the induced graph, or zero for fewer than three vertices.
Summing the expected lower bound and dividing by the survival probability
of a crossing gives

$$
\operatorname{cr}(G)\ \ge\
\left\lceil\frac{\sum_{S\subseteq V}3^{|S|}b(S)}
{3^4\,4^{n-4}}\right\rceil .
$$

| Graph | $m-3n+6$ | Weighted ratio | Certified lower bound |
| --- | ---: | ---: | ---: |
| $K_6$ | 3 | 3645 / 1296 | 3 |
| $K_7$ | 6 | 33534 / 5184 | 7 |
| $K_{4,4}$ | −2 | 72900 / 20736 | 4 |
| $K_{10}$ | 21 | 9240075 / 331776 | 28 |

Each lower bound also satisfies $64n^2\operatorname{cr}(G)\ge m^3$.
These witnesses establish lower bounds only.

## Native verification

The scalar implementation and the [AVX2 and AVX-512F kernels](native/lanes.inc)
compare outputs by XOR and population count. Runtime CPU and OS feature
checks precede vector execution. Each graph lane uses one 64-bit word per
row. A common neighbor of adjacent vertices gives a triangle. Two common
neighbors of any distinct pair give a four-cycle, including one with
chords. The kernels check bipartiteness, degree sum, the applicable Euler
bound and reachability within a two-color mask. A passing density check
alone cannot certify planarity.

Map kernels gather $\sigma[\alpha[i]]$. Scalar cycle counting marks visited
darts. Vector comparisons select possible cycle minima, then a walk counts
each cycle at its least dart. Permutations, connectivity and edge pairs
are validated before gathering. The native stream contains 381 graph
queries and 61 maps. Extra tests cover all 1,099 labeled simple graphs of
orders one through five, 259 graphs of order 64 and 67 connected maps
up to 1,024 darts.

Python mutates certificates in memory after hash verification. C injects
invalid inputs and wrong answers in each backend. File-boundary tests
exercise truncation, overflow, invalid permutations and incorrect claims.
The benchmark reports the median of five calibrated CPU-time samples for
259 order-64 graphs and 61 input maps. Speedups divide scalar time by
backend time and include lane packing. Parsing, allocation, input validation
and output comparisons are outside the timed region.

[Apache-2.0 license](LICENSE)
