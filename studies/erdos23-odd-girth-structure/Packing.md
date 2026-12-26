# When the fractional bound gives a cut

Let $g\ge5$ be odd, and let $H$ be a finite simple graph of odd girth at
least $g$. Give the vertices nonnegative weights with sum $W>0$.
Write $\tau^*$ for the minimum of
$$
\sum_{uv\in E} w_u w_v z_{uv},\qquad
z_e\ge0,\qquad \sum_{e\in C}z_e\ge1 \quad(C\text{ an odd cycle}).
$$
The [harmonic degree inequality](Harmonic.md) proves
$\tau^*\le W^2/g^2$ **without any minor restriction**. Equivalently,
every packing of odd cycles by nonnegative coefficients $\lambda_C$
with $\sum_{C\ni uv}\lambda_C\le w_uw_v$ has total at most $W^2/g^2$,
by finite linear programming duality.

**Cut consequence.** If $H$ has no odd $K_5$ signed minor
(with every edge signed odd), then $D_w(H)\le W^2/g^2$. This includes
all planar graphs of the stated odd girth. The same sharp cut bound
holds for any weighted graph mapping homomorphically into such an $H$.
For both the fractional optimum on arbitrary graphs and these cut
statements, equality holds precisely for complete blow-ups of
$C_g$ with equal class weights on positive support.

By [Guenin's theorem, as stated and proved by Schrijver](https://homepages.cwi.nl/~lex/files/guenin2.pdf#page=2),
the covering polyhedron has integral vertices under the signed minor
hypothesis. Thus the minimum is achieved by deleting edges to make the
graph bipartite. This costs precisely $D_w(H)$, since every cut supplies
a deletion set, and two-coloring the graph after deletion gives a cut
of at most the deletion cost. A planar graph cannot have the underlying
$K_5$ minor.

## Equality in the fractional problem

Restrict to positive support. This does not change either optimum, since
edges incident to a deleted vertex can be covered at zero cost.
Suppose $\tau^*=W^2/g^2$. The **untruncated** harmonic lengths on this
support are feasible and have cost at most $W^2/g^2$, so some odd cycle
must have length exactly one in that metric. Otherwise scale all charges
down slightly. The strict part of the harmonic inequality forces this
cycle $C$ to have exactly $g$ edges.

Each vertex has at most two neighbors on $C$. Thus
$\sum_{v\in C}d_v\le2W$. Equality in
$$
g^2 \le \left(\sum_{v\in C}d_v\right)
         \left(\sum_{v\in C}1/d_v\right) \le g^2
$$
implies each vertex sees exactly two cycle vertices. They differ by two
positions since their odd gap must be at least $g-2$. Put a vertex in
class $i$ if its neighbors on $C$ are $i-1,i+1$ modulo $g$.

Two vertices of the same class cannot be adjacent since they have a
common neighbor. If distinct classes $i,j$ are nonconsecutive, orient
them so that the clockwise distance $d$ from $i$ to $j$ is even, with
$2\le d\le g-3$. An edge between them would give a three-edge walk
between cycle vertices $i+1,j-1$. The intervening $d-2$ edges close an
odd walk of length $d+1<g$. Thus only consecutive classes can be joined.

Each join between consecutive classes is an integral cover by itself.
Hence every pair of consecutive class weights has product at least
$W^2/g^2$, so their sum is at least $2W/g$. These sums total $2W$,
forcing equality, uniform weights and full joins. Conversely, in a
complete balanced blow-up, sample one vertex per class independently
with probabilities proportional to weight. Every fractional cover gives
total length at least one on the sampled odd cycle. Taking expectations
gives cost at least $W^2/g^2$.

For a homomorphism to $H$, put on each target vertex the weight of its
inverse class. Pulling back a cut can only decrease its cost. If equality
holds, the target on positive support is the balanced blow-up just proved.
An omitted positive edge between successive lifted classes would strictly
improve the cut alternating except there. Conversely the balanced complete
blow-up attains equality by [sampling representatives](Circular.md#sharpness).

## Beyond the two circular hypotheses

Replace the three pairs of opposite edges of a tetrahedron by paths of
lengths $3,3,g-6$, respectively, where $g\ge9$ is odd. Each triangular
face has length $g$, and all quadrilaterals have even length. The resulting
planar graph cannot map to $C_{g-2}$.
Indeed the [face argument](Circular.md#a-graph-outside-the-hypothesis)
works even with deviation at most $1/(2(g-2))$. Any two faces of the
same sign share a path of length $L\ge3$. After cancellation the sum has
magnitude at most $(g-L)/(g-2)<1$, whereas it must have magnitude one.

## Why the general cut problem remains

Replace all ten edges of $K_5$ by internally disjoint paths of the same
odd length $a\ge3$, and give every vertex unit weight. The odd girth is
$g=3a$. Assigning $1/(3a)$ to every edge gives fractional cost $10/3$.
Giving each subdivided triangle packing weight $1/3$ certifies this is
optimal, since each edge lies in three such triangles. However the five
branch vertices have at least four same-color pairs in every cut. Each
corresponding odd path costs at least one, and a $2+3$ split achieves
four by alternating on each path except where forced. Thus
$\tau^*=10/3<4=D_2$. This rules out identifying the two optima even
at arbitrarily large odd girth. Here $N=10a-5$ and $4<N^2/g^2$,
so the example does not refute the conjecture or rule out a rounding
argument that uses the available slack.

## An exact routing criterion for equality of the two optima

Work on positive support. Fix a coloring of minimum cost $D$,
let $F$ be its monochromatic edges and $P$ its crossing edges.
Use each $uv\in F$ as a demand of size $c_{uv}=w_u w_v$ between
its endpoints, and give each edge of $P$ capacity $c_e$. Routes
may split a demand among simple paths, with load summed over both
directions. For each vertex subset $S$, reversing the colors on $S$
would add the capacity crossing $S$ and subtract the demand crossing
$S$. Thus the former is at least the latter. This is the cut condition,
as in the unit-cost reduction in
[Local Computation and Reducibility, Lemma 54](https://digicoll.lib.berkeley.edu/record/138331/files/EECS-2006-62.pdf#page=73).

Let $\lambda\in[0,1]$ be the largest common fraction of every demand
routable simultaneously. Then
$$
       \lambda D\le\tau^*\le D,\qquad
       \tau^*=D\quad\Longleftrightarrow\quad\lambda=1 .
$$
Indeed, each path for a demand has even length in $P$. Closing it
by its demand edge gives an odd cycle. Thus a routing gives a packing
of value $\lambda D$. Conversely in a packing of value $D$ every
positive cycle must use exactly one edge of $F$ and each edge of $F$
must be saturated. Every cycle uses at least one such edge and the
sum of their capacities is exactly $D$. Removing the demand edge from
each positive cycle now gives the routing. This works for **every**
minimum coloring, including the case of no demands.

Consequently the sharp weighted bound, equality characterization and
fractional edit estimates with the integral deficit hold if some minimum
coloring has a planar crossing graph with all demand endpoints on one
face. Indeed the cut condition then suffices for full fractional routing
by the [Okamura–Seymour theorem](https://www.sciencedirect.com/science/article/pii/S0095895681800123)
([fractional statement, Theorem 10](https://cedric.cnam.fr/~bentzc/Files/JDA_07.pdf#page=14)).
Only the crossing graph must have this embedding. The entire graph may
be nonplanar. More generally at $g\ge9$, if $D>W^2/g^2$ then
**every** minimum coloring has $\lambda<1-1/(4g)$, by the
[longer-cycle estimate](LongGap.md). Thus finding a minimum coloring
with routing at this smaller fraction would already suffice.

For an example, subdivide each edge of $K_5$ into $a\ge3$ edges,
$a$ odd, as above, but assign different vertex weights. Fix one
branch vertex as center and put weight three on it and on every
internal vertex of the four paths to the other branch vertices.
Use weight one elsewhere. Alternate colors on these four paths, so
the other four branch vertices have the same color. On each of the
six paths between those four, leave one edge monochromatic. This costs
six. The crossing graph is a tree, consisting of the four central
paths and the remaining segments of the six other paths. The unique
demand routes load each central path three times and each other
segment once, within capacity. Thus $\tau^*=D=6$, unlike the unit
weights on exactly the same graph.

This example cannot map to any graph of odd girth at least $3a$ with
no odd $K_5$ signed minor. Any such map is injective on every subdivided
triangle, whose image is an odd closed walk of minimum possible length.
Hence the only possible collision is between interiors of paths on
disjoint core edges. If two such positions coincide, choose one branch
endpoint on each path so their distances to the collision sum to an
even number. This is possible because $a$ is odd. The two partial paths
and the length-$a$ path between the chosen endpoints then map to an odd
closed walk of length less than $3a$. This contradiction proves injectivity.
The image contains the odd subdivision of $K_5$, which gives the
forbidden signed minor by shortening each odd path to one odd edge.
