# Exact network flow and matching certificates

This repository pairs feasible solutions with independently checkable upper
bounds. Each generator writes JSON lines. The verifiers import no generator
code and use integers and reduced rational arithmetic. The only floating-point
calculations are counterexamples to binary32 arithmetic and benchmark timings.

## Run

Use Linux, Python 3.10 or later, Make, a C11 compiler with target attributes
and sanitizer runtimes, `sha256sum` and `cmp`.

```sh
make check
```

The check sets `OMP_NUM_THREADS=1`, verifies `SHA256SUMS`, regenerates the
data byte for byte in `build/`, and runs the Python proofs and corruption
tests in each of `-I -B`, `-I -O -B` and `-I -B -W error`. It runs the
native verifier with address and undefined-behavior sanitizers, then times
the optimized build. Use `make regenerate` to replace the tracked data
and hashes deliberately. Use `make clean` to remove build outputs.

| File | Rows | Coverage |
| --- | ---: | --- |
| [flow.jsonl](data/flow.jsonl) | 4,837 | All 4,096 directed unit graphs on four vertices, all 729 directed graphs on three vertices with arc capacities in {0,1,2}, and 12 examples |
| [menger.jsonl](data/menger.jsonl) | 5,125 | All directed graphs on four vertices, all 1,024 undirected graphs on five vertices, and five examples |
| [matching.jsonl](data/matching.jsonl) | 698 | All 682 bipartite graphs with one to three vertices per side, 12 larger bipartite examples and four odd-cycle obstructions |

These enumerations label the vertices, omit loops and treat zero capacity
as absence. Flow and connectivity use source 0 and sink `n-1`. Each side of a
bipartite graph starts at 0.

## Max-flow min-cut duality and integrality

[generate_flow.py](generate_flow.py) records `[u,v,capacity]` edges and an
aligned `flow` array. Each entry of `initial`, `steps`, `paths` and `cycles`
is a positive amount and a sequence of one-based edge indices. Negative
indices in an augmentation cancel earlier flow. Indices distinguish parallel
and antiparallel arcs.

[verify_flow.py](verify_flow.py) checks capacity bounds and the full
outflow-minus-inflow vector at every step. It replays Ford–Fulkerson
augmentations and checks the Edmonds–Karp shortest-path rule by distance
relaxation, except for the prescribed first choice in the diamond. The
layered case checks blocking of the level graph at distances 3, 4 and 5.
The final residual source region must equal `S` and exclude the sink. The
checker enumerates all 18,766 cuts across the corpus and intersects the
minimizers.

For **any** feasible real flow, summing conservation over the source side
of a cut gives

```text
value = flow(S,T) - flow(T,S) <= capacity(S,T).
```

No positive residual arc leaves the reachable set. Thus every forward
crossing is saturated and every reverse crossing carries zero. The checker
tests both conditions edge by edge and verifies equality of objectives.
Starting at zero, every residual bottleneck under integer capacities is a
positive integer. Each augmentation increases the value by at least one,
and source capacity bounds the value. Termination therefore gives an
integer flow attaining the continuous LP bound. The `rational_face` case
also checks a distinct optimum with two half-unit branches using
`fractions.Fraction`.

While the net value is positive, the positive support must contain a path
to the sink by the same cut identity. Subtract its bottleneck capped by
the remaining value. Once the value is zero, following positive edges
in the balanced remainder yields a cycle. Each subtraction exhausts an
edge or finishes the path phase. The verifier checks simplicity, direction,
path weight and reconstruction of every edge, including cycles through
terminals and disconnected circulations.

## Menger connectivity

[generate_menger.py](generate_menger.py) uses Dinic’s algorithm to compute
integral blocking flows.
[verify_menger.py](verify_menger.py) checks simple disjoint paths and deletes
the displayed cut in the original graph to prove separation. Every original
source-to-sink path must meet the cut, so disjoint paths give a lower bound
on every separator. Equal counts prove both extrema. On the exhaustive
families it also counts the edges crossing every partition and tests every
eligible subset of internal vertices for separation.

* All 5,125 graphs include edge certificates. Undirected edges allow both
  orientations in the solver. Opposing units cancel, and the checker treats
  both directions as one resource. Cut pairs point out of the source side.
* The 2,565 graphs without a direct source-to-sink edge also include internal
  vertex certificates. A direct edge cannot be blocked by deleting internal
  vertices. In the split network vertex `i` has a unit arc from `2i-1` to
  `2i`. The terminals are 0 and `2n-3`. Transport arcs have capacity `n`,
  larger than the cost of deleting all `n-2` internal vertices. The checked
  split partition cuts only the unit arcs of the stated separator.

The two funnel graphs have seven edge-disjoint paths and a single separating
vertex. The two independent solvers agree on all 4,096 shared directed graphs.

## König–Egerváry duality and Hall deficiency

[generate_matching.py](generate_matching.py) alternates from unmatched left
vertices after augmenting to a maximum matching. Let the reached left set
be S. Its reached right set is N(S). An unmatched reached right vertex
would end an augmenting path. The matched partners of N(S) are therefore
exactly the matched vertices of S. The set (L ∖ S) ∪ N(S) covers every edge
and has the same size as the matching.

[verify_matching.py](verify_matching.py) independently checks membership,
disjointness, coverage and equal sizes. Every cover needs a distinct vertex
per matched edge. Every matching leaves at least |A| − |N(A)| free left
vertices for every A ⊆ L. The submitted S attains this bound with
`deficit = |L| - |matching|`, proving maximum deficiency. The verifier also
enumerates every A when |L| ≤ 13. Among 540 balanced graphs, 260 have a
perfect matching and 280 have an explicit positive deficit.

## Obstructions

| Graph | Maximum matching | Fractional optimum | Minimum vertex cover |
| --- | ---: | ---: | ---: |
| Triangle | 1 | 3/2 | 2 |
| Five-cycle | 2 | 5/2 | 3 |
| Seven-cycle | 3 | 7/2 | 4 |
| Petersen | 5 | 5 | 6 |

Each displayed matching reaches the vertex-count bound. The checker rules
out all covers one vertex smaller than the submitted cover. It checks
nonnegative LP variables, vertex loads at most one, endpoint prices summing
to at least one on every edge and equal fractional objectives. On these
regular graphs the edge weights are the reciprocal degree and each vertex
price is one half.

Signing one side of a bipartite incidence matrix gives oriented incidence.
A square minor with a column of at most one nonzero reduces by expansion.
Otherwise its rows sum to zero. This proves total unimodularity by induction.
Adding slack variables preserves this property. Every nonsingular basis
then has determinant ±1, so integral right-hand sides yield integral basic
solutions for the matching LP. The same argument applies to its dual.
For each obstruction the verifier computes an unsigned odd-cycle minor of
determinant 2. Bipartiteness gives the general integrality guarantee.
Individual non-bipartite graphs can still have matching-cover equality.
A triangle with one pendant edge has a matching and a cover of size two.

* In the unit diamond, the path s → a → b → t traps forward-only search at
  one, half the optimum. The residual path s → b → a → t cancels a → b.
  At value two the terminal arcs must all carry one, forcing a → b to
  carry zero. This is the unique optimum.
* Changing one edge by d changes the endpoint divergences by +d and −d.
  The verifier perturbs every flow edge within bounds. Any internal endpoint
  violates conservation. An edge directly between terminals changes the
  prescribed balances only.
* For B equal to 2²⁴ or 100,000,000, binary32 rounds B + 1 to B. The source
  edge falsely appears saturated after B units. The final interior balance
  computed as `((B + 1) - B) - 1` becomes −1. Exact arithmetic preserves
  the extra unit and gives zero imbalance.

## Native checks

[pack.py](pack.py) translates flows, unit networks, split networks and
bipartite witnesses into 12,527 flow and 694 matching records. The C11
[engine](native/engine.c) reads decimal integers. A flow record gives
`n m value source_mask` and `m` rows of `u v capacity flow`. A matching record
gives `nl nr cover_left cover_right hall deficit` and one pair of adjacency
and matching masks per left vertex. Bit i represents vertex i. The two
record counts precede the flow and matching blocks. Each network or side
has at most 60 vertices. The reader bounds total capacity by `INT64_MAX`
before accumulation.

The scalar implementation accumulates endpoint divergences. AVX2 and
AVX-512F apply incidence masks across four or eight certificates at a time.
The matching kernels check disjointness, coverage and Hall neighborhoods
with 64-bit masks. Runtime feature detection selects the highest supported
backend and checks every available implementation bit for bit, including
error flags and objective values on injected faults. The benchmark reports
median CPU time per certificate over five samples on the packed corpus.
Speedups divide scalar time by vector time and exclude parsing. The vector
divergence loop scans all vertices for each edge. Its cost grows as O(VE),
so these timings apply to this mix of mostly small graphs.

Licensed under [Apache-2.0](LICENSE).
