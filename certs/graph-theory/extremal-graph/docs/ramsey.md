# Ramsey numbers and finite Turán bounds

## Lower witnesses

Vertex labels start at zero. Bit `j` of row `i` means the pair is red.
Blue is the complement on distinct pairs. Each `ramsey` record gives
`n s t degree red_trials blue_trials red_hits blue_hits`, then one row
per vertex. The verifiers reconstruct the circulant, validate the rows,
and scan every subset of each prescribed size. All eight hit counts are zero.

| Order | Red differences modulo the order | Red trials | Blue trials |
|---|---|---|---|
| 5 | ±1 | 10 triples | 10 triples |
| 8 | ±1, 4 | 56 triples | 70 quadruples |
| 13 | ±1, ±5 | 286 triples | 1,287 quintuples |
| 17 | ±1, ±2, ±4, ±8 | 2,380 quadruples | 2,380 quadruples |

On 13 vertices the graph is the degree-four circulant. The Paley graph
on 13 vertices has six square differences and contains the red triangle
on 0, 1, 4. On 17 vertices the displayed differences are exactly the
nonzero squares. The `paley-map` row gives the permutation multiplying
by three modulo 17. Every pair exchanges colours under this permutation.

### Recolouring and extension controls

Each `ramsey-flip` row gives order, cyclic distance, new colour (red is 1),
number of new forbidden cliques and the least such clique mask for the
pair joining zero to that distance. Zero denotes the empty list. Every
unordered pair at that distance is tested.

* In the order-17 graph each of the 136 flips creates three cliques.
  Recolouring 0–1 blue gives the blue clique on 0, 1, 6, 11.
* In the order-8 graph recolouring 0–1 blue gives the blue clique on
  0, 1, 3, 6. Recolouring 0–2 red gives the red triangle on 0, 1, 2.
  The counts for distances 1 through 4 are 1, 1, 2, 0. The four
  antipodal flips preserve avoidance.

A forbidden clique through vertex 17 needs a same-colour triangle in
the corresponding neighbourhood. There are 68 triangles of each colour.
The `ramsey-extend` row gives the new order, red and blue triangle counts,
then extension counts with only red, only blue and both kinds of forbidden
clique, followed by two example masks. They use the least triangle mask
of each colour and the new vertex, with all new edges in that colour.
Across all 131,072 choices, the counts are 7,991, 7,991 and 115,090.
Python computes unions and intersections of sets of extensions represented
by integers. C scans the neighbourhood masks individually.

## Upper proof

The base case has $R(2,t)=t$. Avoiding a red edge makes every pair blue,
and the all-blue graph on $t-1$ vertices avoids both targets.
A `ramsey-base` record lists 2, $t$, the bound and the pair count on $t$
vertices. Symmetry exchanges the two colours.

Let $a,b$ be the proved bounds for $(s-1,t)$ and $(s,t-1)$. A vertex of
red degree at least $a$ has a red neighbourhood containing a red
$(s-1)$-clique or a blue $t$-clique. The first extends by the vertex.
The blue argument uses $b$. At order $a+b$ the two avoidance constraints
on degrees are incompatible. If both bounds are even, try $a+b-1$.
Every vertex must now have red degree $a-1$. The number of vertices and
the degree are odd, violating the even degree sum.

The `ramsey-step` records give the two targets, both induction bounds,
the order, the parity deduction (0 or 1) and the forced red degree sum
(0 if no degree split survives). Both verifiers examine every split.

| Target | $a$ | $b$ | Parity deduction | Forced degree sum | Exact order |
|---|---|---|---|---|---|
| (3,3) | 3 | 3 | 0 | 0 | 6 |
| (3,4) | 4 | 6 | 1 | 27 | 9 |
| (3,5) | 5 | 9 | 0 | 0 | 14 |
| (4,4) | 9 | 9 | 0 | 0 | 18 |

## General Turán proof

Take $r\ge1$ and a nonempty $K_{r+1}$-free graph of order $n$.
A maximum clique has size $p\le r$. Each of the $z=n-p$ outside vertices
has at most $p-1$ neighbours in it. Let $h$ be the sum of those deficits
from $p-1$. The sum $D$ of the clique vertices' degrees is
$n(p-1)-h$. Write $w=r-p$. The four weights in `turan-degree` certify

$$
(r-1)np-rD = pw + zw + ph + wh \ge 0.
$$

At least one clique vertex thus has degree at most
$\lfloor n(r-1)/r\rfloor$. Deleting it preserves the forbidden-clique
condition, so induction bounds the number of edges by the sum of these
floors over orders 1 through $n$.

For $n=qr+b$ with $1\le b\le r$, the last floor is $n-q-1$.
The two weights in `turan-difference` give the formula
$F(n,b)=(r-1)n^2-b(r-b)$. Its exact difference is

$$
F(n,b)-F(n-1,b-1)=2r(n-q-1).
$$

As $F(n,0)=F(n,r)$ and $F(0,0)=0$, the sum of the floors is
$F(n,b)/(2r)$. This yields the density bound $2|E|/n^2\le1-1/r$.
Completing all edges between $r$ balanced parts attains the finite bound.
Adding vertex $n$ to a smallest part of size $q$ at order $n-1$ creates
exactly $n-q-1$ edges, and each clique can use at most one vertex per part.

Both polynomial equalities are checked by exact interpolation. After
substitution the residual degrees in $(p,z,w,h)$ are at most $(3,1,1,1)$,
and those in $(q,r,b)$ are at most $(2,3,2)$. Each verifier uses a Cartesian
grid with one more point than each degree bound, for 32 and 36 tests.
The univariate root bound applied successively in each variable proves
identical vanishing. The grids differ between languages.

### Finite witnesses

For $6\le n\le15$ and $2\le r\le5$, class membership is the vertex label
modulo $r$. Each `turan` row gives $n,r$, edge count, subset trials, forbidden
cliques, missing edges and total new cliques over single-edge additions,
then adjacency masks. The 40 witnesses cover 25,614 candidate subsets.
Adding a missing edge inside a class permits both endpoints and one
vertex from each other class. The number of new cliques must equal the
product of the other class sizes. Python enumerates these cliques after
each insertion. C indexes candidate subsets with one absent edge and
checks an explicit completed clique per insertion. The 561 additions
produce 9,830 cliques in all.
