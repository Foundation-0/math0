# Testing orders 12 and 13 by active components

The [direct census](README.md#direct-census) ends at order 11 for the
original question. Here we reduce the next two orders to a different finite
check using [the attachment inequality](ATTACHMENTS.md).

## Why these inputs cover the question

Fix $n\in\{12,13\}$. Adding a missing edge never invalidates a 4-dominating
set. It strictly decreases the independent count, since the pair of endpoints
was independent. Therefore it suffices to test connected graphs with exactly
$2n$ edges. A counterexample or a tie below the budget would then give a
strict counterexample at the budget.

Let $p$ be the number of vertices of degree at most three. When $p=0$ the
graph is 4-regular and has equality. Otherwise the result for active
components of order at most nine leaves only graphs having at least one
active component of order at least ten. Write $H$ for the subgraph induced
by **all** active vertices and $h=n-p$. We have $10\le h\le12$ and
$1\le p\le3$. Every active vertex has at least $4-p$ neighbors in $H$.
Thus $H$ is connected. A second component would have at least $5-p$
vertices, but at most $h-10\le3-p$ vertices remain.

Write $m=|E(H)|$, $e$ for the number of edges among the $p$ other vertices
and $s_v$ for the number of such vertices adjacent to $v\in H$.
All possibilities obey

$$
0\le e\le\binom p2,\quad
b=\sum_v s_v=2n-m-e>0,\quad
\max(0,4-d_H(v))\le s_v\le p,\quad
b+2e\le3p,\quad b+e\ge p.
$$

The final inequality follows by contracting connected $H$ to one vertex.
The resulting connected multigraph on $p+1$ vertices needs at least $p$
edges. These bounds imply $2n-3p\le m\le 2n-p$. Taking the union of
the ranges for both orders gives the following search.

| $h$ | Allowed $n$ | Minimum degree in $H$ at least | $m$ range |
| --- | --- | --- | --- |
| 10 | 12, 13 | 1 | 17–23 |
| 11 | 12, 13 | 2 | 20–24 |
| 12 | 13 | 3 | 23–25 |

For each generated graph [boundary.cpp](boundary.cpp) tries both orders
as applicable and all possible $e$. For a fixed $b$, the largest allowed $p$
covers the smaller coordinate ranges too. The recursion only discards
partial vectors when the remaining sum cannot lie between the sum of the
remaining lower bounds and the sum of the remaining upper bounds.

For each vector it sets the allowances to $d_H(v)+s_v-4$ and counts
admissible complements using [graph.hpp](graph.hpp). Each independent
set $I$ contributes $2^{b-\sum_{v\in I}s_v}$ to $z$. The comparison

$$
Q(H,s)=\frac{2^{2h+b}D(H,s)^2}{2^m z^2}<1
$$

suffices by the attachment inequality. This approach can include
unrealizable vectors. It does not count isomorphism classes of the
original graphs, and a failure would require constructing and testing
an actual graph.

## Finite result

In the three streams there were 555,411,180 generated graphs, of which
35,074,433 admitted a vector. The 418,873,391 vectors tested all had $Q<1$.

| $h$ | Vectors | Maximum $Q$ | $D$ and $z$ at the maximum |
| --- | ---: | ---: | ---: |
| 10 | 274,416,352 | 4232/5329 | 92 and 73 |
| 11 | 136,358,660 | 1444/1681 | 152 and 164 |
| 12 | 8,098,379 | 341056/471969 | 146 and 687 |

Together with the component check through nine this excludes a strict
counterexample and a non-4-regular tie at orders 12 and 13. The deduction
relies on complete generation by nauty and on the programs implementing
the counts and comparisons correctly. The maxima are over the stated
vector ranges and concern the sufficient bound $Q$.
The component search with an unrestricted number of low-degree vertices
has a different domain.

## Reproduction

Build nauty 2.8.9 as in [the overview](README.md#reproduction).
The component scan through order nine is needed as well. Run
`bash replay.sh boundary` to do both parts. The larger streams are

```bash
set -euo pipefail
g++ -O3 -std=c++17 -march=native -Wall -Wextra -Werror boundary.cpp -o boundary
geng -cd1 10 17:23 | ./boundary
geng -cd2 11 20:24 | ./boundary
geng -cd3 12 23:25 | ./boundary
```

Each row of [boundary.txt](boundary.txt) gives $h$, generated graphs,
graphs with admissible vectors, vectors tested, vectors with $Q\ge1$,
then a maximizing graph6 representative, the digits of $s$ in vertex
order, $m,b,D,z$. A single graph can contribute many vectors. Vectors
related by an automorphism are counted separately. Run
`python3 -I -B check_counts.py` to recompute the listed representatives
by direct subset enumeration.
