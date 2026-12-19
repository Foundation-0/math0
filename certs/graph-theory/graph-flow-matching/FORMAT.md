# Certificate format

Each UTF-8 JSON line is one complete record. The stream must be nonempty.
The reader rejects duplicate keys, unknown fields, floats, nonfinite values
and lines over 8 MiB including the newline. Every rational is a JSON integer
or a string `"p/q"` in lowest terms with q > 1. Use decimal digits, an
optional minus on p, and no leading zeroes. Booleans cannot stand for integers.

Except for `augmentation`, all records have `kind`, `n` and `edges`. Vertices
are integers from 0 to n−1. An edge is a two-element array. Graphs have no
loops or repeated edges. An undirected pair may be written in either order.
Edge vectors follow the listed edge order. Vertex sets are arrays of distinct
vertices. A partition `S`, `T` must be disjoint and exhaustive. Where present,
the source `s` belongs to S and sink `t` to T. The general limit is 200,000
vertices. Cut trees have a separate limit of 2,048. Input limits bound record
size and selected operations. The reader does not provide a resource sandbox.

## Directed networks

| Kind | Additional fields |
|---|---|
| `max_flow` | `capacities`, `flow`, `s`, `t`, `S`, `T`, `value` |
| `circulation` | `lower`, `upper`, `flow` |
| `hoffman` | `lower`, `upper`, `S`, `T`, `incoming`, `outgoing` |
| `drift` | All max-flow fields plus `bits`, `fault` |

Opposite arcs are independent. For a maximum flow, each arc must satisfy
0 ≤ f ≤ c. Net outflow is zero internally, `value` at s and its negative at t.
The sum of capacities directed from S to T must equal `value`. Incoming source
arcs count against net outflow. There is no tolerance.

A circulation can have signed lower and upper bounds. The verifier checks
their order, every arc interval and zero net outflow at every vertex.
A Hoffman obstruction gives the sum of lower bounds from T to S in
`incoming` and the sum of upper bounds from S to T in `outgoing`.
Strict inequality `incoming > outgoing` contradicts conservation on S.

A drift record is a counterexample. Exact arithmetic must find a unit cut
gap (`fault="gap"`) or unit total absolute internal imbalance with equal
source and cut values (`fault="conservation"`). The verifier then rounds
inputs and each addition and subtraction in edge order to the binary format
selected by `bits` (32 or 64). The rounded balances and cut must pass.
Integer capacities and values are limited to 2⁵³ in the binary32 experiment
and 2⁶³−1 in binary64. This keeps conversion through binary64 exact for the
binary32 input domain.

### Augmentation traces

An `augmentation` record has exactly `kind`, `optimum`, `start`, `cycle`,
`amounts` and `total`. The nested `optimum` is a complete max-flow record.
For an unambiguous trace, its graph cannot have opposite arcs. Begin with
zero flow. Follow each simple source-to-sink path in `start` once, then repeat
the nonempty path list `cycle` until `amounts` runs out. At least one full
cycle is required. Each amount must equal the current positive bottleneck.
A forward step spends residual capacity and creates reverse capacity. The
sum of the amounts must equal `total` and may be below the optimum. Replay
is capped at five million edge traversals.

In the Fibonacci examples, three distinguished arcs have capacities 1, r, 1.
The first path saturates the third. The next path consumes r from the first
two and cancels r on the third. The forward residuals become (1−r, 0, r).
The schedule repeats this subtraction on rotating arcs. For the positive root
of r² + r = 1 the two remaining capacities shrink geometrically. Choosing
r = Fₘ₋₁/Fₘ instead makes the two capacities tie after finitely many steps.
The next scheduled path eventually has a zero bottleneck. Other paths still
exist. The tests bound the approximation error using integer square roots.

## Undirected matchings

| Kind | Additional fields |
|---|---|
| `hall` | `left`, `matching` |
| `hall_obstruction` | `left`, `subset`, `neighbors` |
| `konig` | `left`, `matching`, `cover` |
| `tutte_berge` | `matching`, `barrier`, `odd`, `even` |
| `fractional` | All Tutte–Berge fields plus `weights`, `prices` |

Every matching is an array of pairwise vertex-disjoint graph edges.
The presence of `left` requires each edge to cross the indicated bipartition.
A Hall success covers every vertex. For an obstruction, `subset` lies in
`left` and the computed neighborhood must equal `neighbors` and be strictly
smaller than `subset`. A König cover must meet every edge and have the
same cardinality as the matching.

Given barrier U, the verifier traverses the graph after deleting U.
The arrays `odd` and `even` must list exactly the components of the respective
orders as arrays of vertices. The matching M meets the upper bound precisely
when 2|M| = n + |U| − |odd|.

For the degree relaxation, nonnegative edge weights must sum to at most
one at each vertex. Nonnegative vertex prices must sum to at least one on
each edge. Equality of total weight and total price proves LP optimality.
The integral witness in the same record gives the comparison directly.

## Undirected connectivity

Both `menger_edge` and `menger_vertex` add `s`, `t`, `paths` and `separator`.
Paths are simple vertex arrays from s to t. Their count equals the separator
size. Edge mode checks edge-disjointness and deletes the listed edge pairs.
Vertex mode needs nonadjacent terminals, checks disjoint interiors and
deletes the listed nonterminal vertices. Reachability after deletion must
exclude t.

A `gomory_hu` record adds `capacities`, `tree`, `weights`, `flows` and `values`.
Capacities are nonnegative. The tree is a spanning list of undirected edge
pairs. Each tree edge (s,t) has a weight and one flow vector on the original
graph. A positive entry follows the listed graph edge orientation. Absolute
flow cannot exceed capacity. The net outflow is the tree weight at s, its
negative at t and zero elsewhere. Deleting the tree edge partitions the
vertices. The original crossing capacity must equal its weight.

The verifier checks every unordered pair in lexicographic order against
`values`. Any cut separating a pair crosses some edge of its tree path.
That edge's feasible flow lower-bounds the cut by at least the minimum
path weight. Removing a lightest tree edge on the path gives an attaining
cut. Checking the induced cuts also catches false trees that reproduce
every pair value. The generator independently solves every pair by flow.
