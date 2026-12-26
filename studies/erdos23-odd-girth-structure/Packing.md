# An odd-cycle packing bound for subdivided graphs

Let $H$ be a finite simple graph of odd girth at least $g=2k+1$, $k\ge2$.
Give it nonnegative vertex weights with sum $W>0$. Suppose that
vertices of degree at least three form an independent set. For instance,
this holds after subdividing every edge of an arbitrary graph at least once.

**Packing bound.** Assign a number $\lambda_C\ge0$ to each simple odd cycle,
subject to $\sum_{C\ni e}\lambda_C\le w_u w_v$ on each edge $e=uv$. Then
$$
\sum_C\lambda_C\le W^2/g^2 .
$$

**Cut consequence.** If in addition $H$ has no odd $K_5$ signed minor
(with every edge signed odd), then $D_w(H)\le W^2/g^2$. This includes
planar graphs satisfying the degree condition. The same sharp cut bound
holds for any weighted graph mapping homomorphically into such an $H$.
In either cut statement equality holds precisely for complete blow-ups of
$C_g$ with equal class weights on positive support.

To obtain the cut consequence, minimize $\sum_{uv}w_u w_v z_{uv}$ with
$z_e\ge0$ and $\sum_{e\in C}z_e\ge1$ for every odd cycle $C$.
By linear programming duality its minimum equals the maximum packing.
By [Guenin's theorem, as stated and proved by Schrijver](https://homepages.cwi.nl/~lex/files/guenin2.pdf#page=2),
the covering polyhedron has integral vertices under the signed minor
hypothesis. Thus the minimum is achieved by deleting edges to make the
graph bipartite. This costs precisely $D_w(H)$, since every cut supplies
a deletion set, and two-coloring the graph after deletion gives a cut
of at most the deletion cost. A planar graph cannot have the underlying
$K_5$ minor.

## Proof of the packing bound

If the packing total is positive, divide the weights by its square root
and divide the packing by its total. Now $\lambda$ is a probability
distribution on odd cycles, and we need $W\ge g$. Delete zero-weight
vertices, which occur with probability zero. Write $p_e$ for the probability
an edge belongs to the sampled cycle. Thus $p_{uv}\le w_u w_v$.
For each vertex $v$,
$$
d_v=\sum_{e\ni v}p_e=2\Pr(v\in C)\le2.
$$

Call vertices of degree at least three branch vertices. Each other vertex
has at most two incident edges and can contribute half its weight to each.

* An edge between two nonbranch vertices receives at least
  $\sqrt{w_u w_v}\ge\sqrt{p_e}\ge p_e$.
* At a branch vertex $v$, combine its entire weight and the contributions
  of its neighbors. They total at least
  $w_v+d_v/(2w_v)\ge\sqrt{2d_v}\ge d_v$.
  This accounts for all incident edges at once.

No edge has two branch ends. These disjoint charges give
$W\ge\sum_e p_e=\mathbb E|C|\ge g$.

## Equality

All sampled cycles have length $g$. Each branch vertex belongs to every
sampled cycle and has weight one, by equality in its charge. Each neighbor
$u$ of a branch vertex $v$ has $w_u=p_{uv}$. Every nonbranch vertex has
degree two since otherwise some positive weight went unused. An edge between
two nonbranch vertices has $p_e=1$ and both weights one.

Fix a sampled cycle $C$ of positive probability. Every vertex outside $C$
has degree two and both neighbors on $C$, both branch vertices. Those two
neighbors are separated by two steps, since the odd arc closed by this
two-edge path must have length at least $g$. The midpoint on $C$ has degree
two as well by independence of the branch vertices. Thus the outside
vertex duplicates that midpoint. Any sampled cycle using one of these
parallel paths must use exactly one such path between the two ends. Indeed,
it contains both ends, and in the graph obtained by duplicating midpoints
every simple cycle of length $g\ge5$ goes once around the original cycle.
The path probabilities therefore sum to one, so the weights of each
midpoint and its duplicates sum to one. All other vertices on $C$ have
weight one. There is no chord by odd girth.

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
planar graph satisfies our two hypotheses. Yet it cannot map to $C_{g-2}$.
Indeed the [face argument](Circular.md#a-graph-outside-the-hypothesis)
works even with deviation at most $1/(2(g-2))$. Any two faces of the
same sign share a path of length $L\ge3$. After cancellation the sum has
magnitude at most $(g-L)/(g-2)<1$, whereas it must have magnitude one.

This gives a class outside even the [weak circular threshold](CycleTarget.md).
In general the charge proof needs to cover edges joining branch vertices,
and integrality of the covering polyhedron can also fail. Neither step is
justified for unrestricted graphs.
