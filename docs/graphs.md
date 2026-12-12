# Graph certificates

A graph line starts with `GRAPH name n` and the `n` parent masks, in vertex
order. Vertex IDs start at zero. Bit `i` of mask `p[j]` means an arrow
`i -> j`. All masks are decimal. The graph routines support one to sixteen
vertices. The corpus fixes the graph and query for each name. The order and
path witnesses may vary.

## Acyclicity and cycles

A `DAG` marker introduces a permutation of the vertices. Every parent must
precede its child. The alternative `CYCLE` marker introduces a length and that
many distinct vertex IDs. Every successive arrow must exist, including the
arrow from the last vertex back to the first. A one-vertex certificate
requires a self-loop. These records prove that a topological order is
impossible and carry no separation query.

## Separation

A DAG permutation is followed by three masks `x y z`. They must be pairwise
disjoint, with both endpoint sets nonempty. Each verifier runs two searches
to exhaustion, even when a target has already been reached.

* **Ancestral moralization.** Take the ancestors of the three sets, including
  the sets themselves. Connect all members of each remaining family (child
  and parents). Remove the observed vertices and flood from the source set.
  Python builds the undirected adjacency sets. C expands only the families
  intersecting the reached set until that set stops growing.
* **Bayes ball.** Seed every source as an arrival from a child. At an
  unobserved node, arrivals from either direction can continue to children.
  Arrivals from a child may also move to parents. At an observed node, only
  arrivals from a parent continue, and they move to parents. A ball that
  reaches an observed descendant can thus return to the collider and travel
  up the other branch. Python visits vertex-direction pairs with a stack.
  C propagates two masks to a fixed point. There are at most `2n` states.

The searches must agree on whether **any** target is reachable. For `SEP`,
three further masks certify the full moral reach set and the Bayes-ball
arrivals from children and from parents, in that order. All three sets must
miss every target. Observations can receive balls, so the three masks need
not coincide.

```text
GRAPH chain_blocked 3 0 1 2 DAG 0 1 2 1 4 2 SEP 1 1 2
```

In this chain the ball reaches the observed middle vertex from its parent
and returns to the source. No ball reaches vertex two.

## Connection

`OPEN` carries a simple path from an element of `x` to an element of `y`,
encoded as a vertex count followed by IDs. Each pair of successive vertices
determines one edge and its orientation because a DAG cannot contain opposite
arrows. Every internal noncollider must be outside `z`. For each collider in
path order, a further length-prefixed directed path must start at the collider
and end in `z`. A directly observed collider takes a one-vertex path.

```text
GRAPH collider_descendant 4 0 0 3 4 DAG 0 1 2 3 1 2 8 OPEN 3 0 2 1 2 2 3
```

The path `0 -> 2 <- 1` is active because `2 -> 3` and vertex three is observed.
The `sets_open` case needs two collider witnesses, one of which has two edges.
Its companion `sets_closed` drops the observation below the second collider.

## Graph surgery

Adjustment and do-calculus records give parent masks **after** deleting
arrows. The SCM verifiers also construct the mutilated graphs from the
original mechanisms. Here a bar removes incoming arrows and an underline
removes outgoing arrows. A dash means the empty set.

| Record | Bar | Underline | Separated sets | Given |
| --- | --- | --- | --- | --- |
| `front_r1` | X | – | Y and X | M |
| `front_r2_x` | – | X | M and X | – |
| `front_r2_xm` | X | M | Y and M | X |
| `front_r3_x` | X, M | – | Y and X | M |
| `front_r3_m` | M | – | X and M | – |
| `front_r2_m` | – | M | Y and M | X |
| `napkin_adjust` | – | Z | {X, Y} and Z | W |
| `napkin_exchange` | Z | X | Y and X | Z |
| `napkin_delete` | X, Z | – | Y and Z | X |

The front-door vertex order is `U X M Y`. The napkin order is `A B W Z X Y`,
with independent latent parents A of W and X, and B of W and Y. Simpson,
M-bias and `front_confounding` queries delete arrows leaving X to isolate
back-door paths.

## Exhaustive small-graph check

`python3 -I -B -O -W error tests/graph_sweep.py` enumerates every DAG on
one through five vertices with all arrows increasing in vertex ID. These
1,099 graphs cover every DAG of those sizes up to relabeling. For every
ordered pair of distinct vertices and every disjoint conditioning set, a
separate oracle enumerates simple paths and checks collider descendants
directly. It compares all 167,012 answers to the Python dual search.
Pass a compiled `tests/graph_sweep.c` executable as the optional argument to
check the independent C search against every oracle answer too.

```sh
mkdir -p .build
cc -std=c11 -O3 -Wall -Wextra -Werror tests/graph_sweep.c -o .build/graph-sweep
python3 -I -B -O -W error tests/graph_sweep.py .build/graph-sweep
```
