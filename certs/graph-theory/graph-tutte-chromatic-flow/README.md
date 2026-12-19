# Tutte, chromatic and nowhere-zero flow certificates

Two independent integer algorithms agree on all 309 nonzero Tutte
coefficients across [39 labelled graphs](data/graphs.jsonl). The checks
include 5,358 edge orders, 12 plane dual pairs and 195 counts each for
proper colourings and nowhere-zero flows. Petersen has no nowhere-zero
4-flow and has exactly [240 distinct 5-flows](data/flows5.jsonl).

## Run

```sh
make check
```

Use Linux, Python 3.10 or newer with binary64 floats, Make, `sha256sum`,
`cmp` and a C11 compiler supporting the flags in the [Makefile](Makefile),
ASan and UBSan. Python uses only the standard library. On x86 the compiler
also needs per-function target attributes and CPU feature builtins.

The check sets `OMP_NUM_THREADS=1`, verifies [SHA256SUMS](SHA256SUMS)
and rebuilds all six JSONL files in memory. It compares their canonical
bytes and the manifest with the checkout. The three Python runs use
`-I -B`, `-I -O -B` and `-I -B -W error`. Their native inputs must agree
byte for byte. Sanitized and optimized binaries run the same checks.
The optimized binary then times each supported implementation.

- `python3 -I -B verify.py` runs the integer checks and Python mutations.
- `make regenerate` writes the 298 records and their SHA-256 manifest.
- `make bench` checks the data and repeats the native benchmark.
- `make clean` removes the build directory.

[Graph definitions](src/graphs.py) use vertices numbered from zero.
Each edge position identifies an occurrence. The pair $(u,v)$ gives
the reference direction $u\to v$ for flows. A graph row stores
`terms` as triples $[i,j,t_{ij}]$ in increasing exponent order.
The `chi` and `phi` arrays start with the constant term. The zero
polynomial is `[0]`. Each positive count has a witness in `samples`.

The catalogue includes cycles and bonds of sizes 3 through 8, complete
graphs of orders 3 through 5, $K_{2,3}$, $K_{3,3}$, two theta graphs,
wheels, a prism, a bipyramid, a cube, an octahedron and Petersen.
$W_n$ has $n$ vertices including its hub. $W_4$ and $K_4$ have separate
edge lists, as do $C_3$ and $K_3$. Other cases exercise parallel edges,
loops, bridges, isolated vertices and disconnected components.

## Two independent coefficient calculations

Write $n=|V|$, $m=|E|$, $c=c(G)$, $r=n-c$ and $d=m-r$.
Both oracles take only the vertex count and edge list. They share no
implementation or helper imports. Each returns a sparse map of Python
integers for $T_G(x,y)=\sum t_{ij}x^iy^j$.

[Deletion–contraction](src/deletion.py) memoizes sorted edge multisets.
It removes one occurrence and tests endpoint reachability in the
remaining graph. A loop contributes $yT_{G-e}$, a bridge contributes
$xT_{G/e}$ and an ordinary edge contributes $T_{G-e}+T_{G/e}$.
Contraction identifies the endpoints and retains loops and multiplicity.
An edgeless graph has polynomial 1.

[Tutte spanning-tree activity](src/activity.py) enumerates rank-$r$ subsets
and rejects cycles. For a disconnected graph each basis has one tree
per component. A basis edge is internally active when it is least in
its fundamental cut. A chord is externally active when it is least in
its fundamental cycle. XOR of the root-path masks gives the tree
path of a chord. The chord crosses exactly the cuts of those path
edges. Each basis adds one to the coefficient indexed by its two
activity counts.

**Why every order works.** Split the bases at the greatest edge $e$.
If $e$ is ordinary, its cut or cycle has another element, so $e$ is
inactive. Bases omitting it correspond to bases after deletion.
Removing the greatest member from the affected cuts leaves their minima
unchanged. Bases containing it correspond to bases after contraction.
Removing it from the affected cycles also preserves their minima.
The remaining cycles in the first case and cuts in the second are
unchanged. A bridge or loop is always active in its singleton cut or
cycle. Induction from the empty graph gives the same recurrence for
every total order.

The finite tests run all permutations of edge positions through six
edges. Above six they run every cyclic shift, the reverse order and
even positions followed by odd positions. Every coefficient residual
is zero. [Small-graph tests](src/small.py) also exhaust all 250 edge
multisets on one to three vertices with at most four edges. They expand

$$
\sum_{A\subseteq E}(x-1)^{r-r(A)}(y-1)^{|A|-r(A)}
$$

using transitive closure to find $r(A)=n-c(V,A)$, and check both oracles
against that third calculation.

## Direct counts

[Independent counts](src/evaluations.py) inspect all 48,029 edge
subsets and as many orientations. A fraction-free Laplacian determinant
with one row and column removed per component checks the number of
bases. Subset rank tests count acyclic sets and full-rank sets. For
Stanley's evaluation, topological sorting rejects directed cycles,
including self-loops and opposite parallel arcs.

| Graph | Trees $(1,1)$ | Forests $(2,1)$ | Connected $(1,2)$ | Subsets $(2,2)$ | Acyclic orientations $(2,0)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $K_4$ | 16 | 38 | 38 | 64 | 24 |
| $K_5$ | 125 | 291 | 728 | 1024 | 120 |
| $K_{3,3}$ | 81 | 328 | 205 | 512 | 230 |
| Prism | 75 | 314 | 198 | 512 | 204 |
| Bipyramid | 75 | 198 | 314 | 512 | 96 |
| Cube | 384 | 2656 | 1083 | 4096 | 1862 |
| Octahedron | 384 | 1083 | 2656 | 4096 | 426 |
| Petersen | 2000 | 22292 | 5968 | 32768 | 16680 |

For disconnected inputs, the trees column counts maximal spanning
forests and the connected column counts subgraphs preserving all components.
Each subset count must also equal $2^m$.

## Colourings and flows

$$
\chi_G(k)=(-1)^r k^c T_G(1-k,0),\qquad
\Phi_G(k)=(-1)^d T_G(0,1-k).
$$

[Polynomial substitution](src/algebra.py) produces the full coefficient
arrays. [Inclusion–exclusion](src/subsets.py) checks them independently.
For each subset $A$, forcing equal endpoint colours along $A$ gives
$k^{n-r(A)}$ choices with sign $(-1)^{|A|}$. Allowing nonzero flow only
on $A$ gives $k^{|A|-r(A)}$ choices including zeros on $A$, with sign
$(-1)^{m-|A|}$.

For every $k=1,\ldots,5$, [exhaustive enumeration](src/enumerate_maps.py)
checks each specialization directly. Vertex search visits every proper
labelled assignment by excluding colours already used by neighbours.
Flow search assigns the $d$ chords of a spanning forest all $(k-1)^d$
nonzero tuples. At each leaf, conservation fixes the remaining tree edge
uniquely because its incidence is $+1$ or $-1$, even for composite $k$.
The search rejects zero values and checks all final balances modulo $k$.
The small-graph tests compare these searches to literal Cartesian products.

## Embedded duals

[Face walks](data/duals.jsonl) give the dual vertex order for
$C_n\leftrightarrow B_n$, $K_4$, three self-dual wheels, the triangular
prism and bipyramid, and the cube and octahedron $K_{2,2,2}$.
The [checker](src/certificates.py) requires each directed edge exactly
once, one rotation cycle at each vertex, connectivity and $n-m+f=2$.
These walks close to an orientable sphere. Pairing the two incident
faces of each edge must reproduce the specified dual edge multiset.

Basis complementation exchanges cuts and cycles in a plane graph and
therefore exchanges internal and external activity. The checker compares
$T_G(x,y)$ with $T_{G^*}(y,x)$ coefficient by coefficient. It also checks
$\chi_G(k)=k\Phi_{G^*}(k)$ in both directions as a polynomial identity
and on the enumerated counts.

## Obstructions

**Petersen.** The graph is connected, cubic and bridgeless with ten
vertices and fifteen edges. Contracting its [five spokes](data/petersen.jsonl)
gives $K_5$, which exceeds the simple planar edge bound $3n-6$.
The verified factorization is

$$
\Phi_P(k)=(k-1)(k-2)(k-3)(k-4)(k^2-5k+10).
$$

Both methods give $0,0,0,240$ at $k=2,3,4,5$. One flow in stored edge
order is `[2,1,4,1,4,4,4,1,2,3,2,1,2,3,2]` modulo 5. Each of the 240
vectors is distinct and passes conservation at every vertex.

On a cubic graph a nowhere-zero flow modulo 4 must have exactly one
edge labelled 2 at each vertex by parity and conservation. These edges
form a perfect matching. Orient odd labels to carry 1. The two odd
edges at each vertex must both enter or both leave, so the remaining
cycles are even. Alternating two colours around them and using a third
for the matching gives a proper edge-colouring. Conversely any such
colouring gives these cycles and matching, hence a 4-flow. Direct
line-graph colouring counts zero labelled 3-edge-colourings for Petersen
and 24 for the cube.

**Bridges and loops.** The recurrence forces a factor $x$ for each
bridge and $y$ for each loop. The checker compares minimum exponents
with the numbers of such edges. Five graph records have identically
zero flow polynomial and three have identically zero chromatic polynomial.

**Equal polynomials.** Every tree on $n$ vertices gives $x^{n-1}$.
[Three trees](data/equivalent.jsonl) on six vertices have distinct
degree sequences. The graphs `straight` and `twisted` reverse the
attachment of one piece at terminals 0 and 1. Both remain connected
after deleting any single vertex. Their degree sequences are
$(2,2,3,3,3,5)$ and $(2,2,3,3,4,4)$, so they are non-isomorphic.
All three polynomials agree within each group.

## Binary64 failures

[Four rounding examples](data/binary64.jsonl) store exact integers and
hexadecimal binary64 results. The [experiment](src/drift.py) evaluates
expanded alternating coefficients with separate multiply and add steps.

- For $K_{101}$, the falling factorial at 100 is zero. Horner evaluation
  gives about $-1.274\times10^{202}$.
- Identify one vertex across 37 copies of Petersen. Conservation away
  from that vertex forces conservation there in each copy, so the flow
  polynomial is $\Phi_P^{37}$. At 25 the exact count is about
  $1.673\times10^{300}$. Binary64 gives about $-5.160\times10^{302}$.
- At $k=10^{12}+39$, evaluating Petersen's expanded polynomials and
  their Tutte substitutions gives exact differences of zero. In binary64
  the differences are $2^{347}$ for colourings and $2^{187}$ for flows.

The first two examples use product formulas outside the enumerated
catalogue. All four floating-point results are finite.

## Native verification and timing

[The C11 verifier](native/verify.c) checks a decimal stream exported by
[Python](src/native_input.py). The [kernels](native/kernels.h) always run
scalar code and dispatch to AVX2 and AVX-512F when supported. Each
implementation compares every output byte with the integer reference.

- Bivariate Horner uses signed 64-bit results. A preflight pass bounds
  every intermediate with absolute coordinates and nonnegative
  coefficients. SIMD multiplies use 32-bit partial products modulo
  $2^{64}$ and need no AVX-512DQ instructions.
- The grid contains $[-8,8]^2$ and the four corners $(\pm100,\pm100)$.
  Each implementation checks 11,427 ordinary values and 3,516 swapped
  dual values, plus the transposed coefficient arrays.
- For each graph and $k=2,3,4,5$, 259 rows mix witnesses and invalid
  assignments. Each engine checks 40,404 colour vectors and 40,404 flow
  vectors, including all 240 Petersen 5-flows. The 32-bit outputs count
  monochromatic edges, or zero labels plus unbalanced vertices.
  SIMD reduces each endpoint update modulo $k$, including both ends of a loop.

[Python mutations](src/mutations.py) cover 15,319 faults, including every
single-residue change to every Petersen witness. Both builds reject 15
corrupted streams. Each native engine tests 6,720 one-bit output changes
on 35-lane fixtures and six targeted faults. Odd batch lengths exercise
tails. Sentinels detect unwritten outputs and overruns.

`make bench` reports median CPU nanoseconds per case over five timed
runs after adaptive warm-up. It measures the packed Petersen grid and
the $k=5$ assignment batch. Parsing, packing and reference checks are
outside the timed region. Scalar auto-vectorization is disabled.
Speedups depend on the processor and compiler.

## License

[Apache-2.0](LICENSE)
