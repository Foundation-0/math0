# A bound for trees with attached graphs

The search found a rational invariant for a restricted infinite family. The
induction uses finite exact arithmetic. The extension to *every* connected
terminal graph of order at most 10 additionally relies on the graph generator
and the exhaustive computation described below. This is an author replay,
without a Lean formalization or independent acceptance.

Take any finite nonempty tree and attach any number of disjoint connected
simple graphs of orders 1 through 10. Each attachment uses one edge between a
tree vertex and a vertex of its graph. Multiple graphs may hang from one tree
vertex. Also allow two such small graphs joined directly by one bridge.
Except for the singleton tree with no attachments, the result satisfies

```
Phi(G) = 2^(2|V|-|E|) (D_4(G)/i(G))^2 <= 960151531250/962814275361 < 1.
```

Thus at average degree at most four, every nonsingleton in this family has
strictly fewer 4-dominating sets than independent sets. The singleton has
one 4-dominating set and two independent sets. This result allows arbitrarily
large trees and arbitrarily many dense end graphs. It leaves open larger
terminal graphs, internal cyclic graphs with multiple connections into the
tree, and the general bridgeless case.

## Replay

Use a C++17 compiler with GCC or Clang builtins, Python 3.10+, and nauty
2.8.9 `geng` on PATH. Run from this directory under Bash.

```bash
set -euo pipefail
g++ -std=c++17 -O3 -Wall -Wextra -Werror branches.cpp -o /tmp/tal-branches
for n in {1..10}; do geng -cq "$n"; done |
    /tmp/tal-branches | python3 -I -B bridge.py --blocks
```

For a quick check of just the invariant and its closure, run
`python3 -I -B bridge.py`. The full run prints

```
polytope vertices=34 child multisets (0..4)=73815 tail=pass
bridge maximum Phi over polytope vertex pairs=960151531250/962814275361 < 1
graphs=11989764 roots=119611147 frontier recounts=3461 pass
```

## Rooted counts

Let a connected graph have root w and surplus e = |E| − 2|V| before adding
an external parent edge. Write i for its independent count and t for the
number of those sets containing w. Define

* x counts 4-dominating sets containing w.
* z counts 4-dominating sets omitting w.
* y counts sets that 4-dominate every vertex outside the set except
  possibly w. If w is outside the set, it needs at least three neighbours in
  the set. In particular y − x − z counts sets needing the external parent
  to dominate w.

Use the homogeneous normalization

```
(U, X, V) = (y, x, x+z) / (i 2^((e+1)/2)),      R = (i-t)/i.
```

Then 0 ≤ X ≤ V ≤ U and 1/2 ≤ R ≤ 1. The last lower bound follows by
removing the root from an independent set containing it. Intersect these
structural constraints with the following nine rational half-spaces, whose
coefficients were selected by exploring small examples.

```
1000 U                       <= 890
1000 U               - 500 R <= 483
1000 U               - 700 R <= 358
1000 U + 1000 X              <= 1465
1000 U + 2000 X              <= 2122
1000 U + 1000 V              <= 1572
         1000 V              <= 786
3000 U + 1000 V     - 1000 R <= 2382
2000 U + 1000 V      - 700 R <= 1772
```

Call the resulting bounded polytope P. The checker obtains all its vertices
by solving every system of four independent active equations and retaining
feasible points. It uses integer determinants and homogeneous coordinates.

## Terminal graphs

For each connected graph from `geng -c`, `branches.cpp` counts independent
sets and all candidate complements of dominating sets. A complement grows
in increasing vertex order. If one of its vertices has under three neighbours
outside the complement, or two vertices have under four, no larger complement
can be rescued by a single parent edge. The search prunes precisely these
failures. For every root the counts of valid complements and those with a
single shortfall give x, z and y.

For each fixed e keep only maximal tuples (x/i, y/i, z/i, t/i) under
coordinatewise order. A dominating tuple can only increase U, X, V and
decrease R, making all nine extra inequalities at least as hard. Hence it
suffices to check the retained tuples, with the structural inequalities
already automatic. All count comparisons use integers. The Python checker
also rescans every subset of each retained rooted graph directly. It checks
the input counts by order and total frontier size. These checks still rely
on complete generation by nauty and correct reduction of discarded profiles.

## Adding a vertex

Create a new root and join it to the roots of k disjoint child graphs with
profiles in P. Write A = product U, B = product V, C = product X and
Q = product R over the children. Empty products are one. If the new root is
absent from an independent set the child counts multiply freely. If present,
all child roots must be absent. Thus R' = 1/(1+Q). The new edge surplus is
the sum of child values of (e+1), minus two. A dominating set containing
the new root supports all children, giving X' = sqrt(2) A/(1+Q).

If the new root is omitted, each child must dominate itself. The new root
requires at least three child roots in the set for U', or four for V'. Thus
the following are upper bounds after dividing all three primed coordinates
by the common factor sqrt(2)/(1+Q).

| Number k | U' divided by factor | X' divided by factor | V' divided by factor |
| --- | --- | --- | --- |
| 0, 1, 2 | A | A | A |
| 3 | A+C | A | A |
| 4 or more | A+B | A | A+B |

Substitute the bounds for k up to four in each extra inequality of P.
After multiplying by 1+Q, each comparison is affine in each child's tuple
separately. Its maximum on the product of polytopes occurs at vertices,
one argument at a time. Symmetry reduces the tests to multisets. The code
squares only nonnegative quantities when eliminating square roots.

For k = 5+j with 0 ≤ j ≤ 3, form A, B, Q from the first five children.
The remaining j have U ≤ 89/100, V ≤ 786/1000 and R ≥ 1/2. The same vertex
test verifies

```
2 (A (89/100)^j + B (786/1000)^j) < 1 + Q/2^j.
```

For k ≥ 9 use 2 ((89/100)^9 + (786/1000)^9) < 1. Both arguments bound
all of U', X', V' by 1/sqrt(2). Since R' ≥ 1/2, the k = 0 comparison
already covers this case. This proves closure under adding a root.

## Joining the two sides

Cut any tree edge or attachment bridge. Orient each side away from its cut
endpoint. Each is a terminal graph or arises by repeated root additions.
For profiles indexed by 1 and 2, the bridge formula is

```
Phi = 2 [V1 V2 + (U1−V1) X2 + X1 (U2−V2)]^2 / (R1+R2−R1 R2)^2.
```

A set dominates both sides separately, or has a unique shortfall on one
side supplied by the other root. The independent count excludes exactly
the pairs containing both roots. The denominator before squaring is
positive. The unsquared quotient is linear-fractional separately in each
profile. On a convex combination it is a weighted average of the vertex
values with weights proportional to the positive denominators. The checker
therefore tests all 595 unordered pairs with repetition from the 34 vertices.
The displayed maximum is for the polytope relaxation and need not be
attained by any pair of graphs.
