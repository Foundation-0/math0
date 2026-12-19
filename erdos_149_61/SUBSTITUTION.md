# What happens if every fibre has a different size?

The [Paley example for the six-cycle](https://erdosproblemaday.com/report/61) has $17^k$ vertices and largest clique and stable set both of order $3^k$. Each substitution there repeats the same graph seventeen times. One could instead spend most of the vertices on a few fibres, arranging for a large clique in one to compete with a large stable set in another. The following gives the same exponent even with that freedom.

Write $\alpha,\omega$ for the independence and clique numbers. Start with one vertex and repeatedly substitute previously constructed nonempty graphs at the vertices of an allowed nonempty quotient. Put every edge between two fibres if their indices are adjacent, and none otherwise. Suppress unary nodes. Let $P$ be the Paley graph on the residues modulo 17, with adjacency given by nonzero square differences.

**Theorem.** The sharp bounds for two choices of allowed quotients are

| Quotients at each node | Bound | Equality graphs |
|---|---|---|
| All graphs of order at most eight | $n\le(\alpha\omega)^{\log_4 5}$ | Lexicographic powers of $C_5$ |
| The preceding graphs and all induced subgraphs of $P$ | $n\le(\alpha\omega)^{\log_9 17}$ | Lexicographic powers of $P$ |

Include the zeroth power. In particular the sharp exponents for $\max(\alpha,\omega)$ are $\log_5 2$ and $\log_{17}3$. Both statements remain sharp if we require every quotient to exclude the induced six-cycle. This gives a subclass of the graphs in [Erdős 61](https://www.erdosproblems.com/61) for that forbidden graph.

The six-cycle has no proper module of size at least two. An outside vertex touching such a module would have to see all of it, so the module would consist of its two neighbours. Another vertex distinguishes those two. Thus an induced six-cycle meeting more than one fibre would have to use six different fibres. The pentagon excludes it, and so does $P$. In $P$ put an oriented first edge at $(0,1)$ by translation and scaling. The numbers of induced paths on three, four and five vertices extending this edge are $4,10,6$, with zero closures to an induced six-cycle. The common neighbours of $0,1$ form a nonempty stable set. This proves $\omega(P)=3$, and multiplication by a nonsquare exchanges the graph and its complement. The independent check also inspects every six-set directly.

## A pair of finite polytopes

For a quotient $F$ let $K(F)$ consist of nonnegative vectors whose sum on every clique is at most one. Given the fibres $G_i$ of a substitution $G$, set

$$
x_i=\omega(G_i)/\omega(G),\qquad y_i=\alpha(G_i)/\alpha(G).
$$

Then $x\in K(F)$ and $y\in K(\overline F)$. The local question for the induction with exponent $p$ is whether

$$
\sum_i(x_i y_i)^p\le1.
$$

Indeed the induction hypothesis bounds the order of each fibre by $(\omega(G_i)\alpha(G_i))^p$. Summing proves the desired bound. We prove the displayed inequality on the whole product of polytopes, including vectors that might never arise from graphs.

Pass to a maximum. If some product vanishes, restrict to the common support and use the result for a smaller induced quotient. At a maximum with all products positive, fixing either vector leaves a strictly convex function of the other because $p>1$. Both must therefore be vertices. This also applies to equality with nonempty fibres once the bound is proved. At such a vertex, tight maximal cliques span the coordinate space. Otherwise a short displacement along a common null direction works in both directions. Thus we need two full-rank systems on exactly the same support.

## Up to eight vertices

For perfect $F$, $x\cdot y\le1$. For rational $x$ multiply by a common denominator $D$ and replace each vertex by a clique of size $Dx_i$, deleting zeros. By the replication lemma the graph stays perfect, and its clique number is at most $D$. A colouring with $D$ stable sets, projected back and summed against $y$, gives the claim. Continuity covers all $x$. For positive products and at least two vertices, raising them to $p>1$ gives strict inequality.

By the strong perfect graph theorem an imperfect graph here contains, up to complementation, an induced five- or seven-cycle. The first enumeration adds $k$ vertices to a labelled cycle of length $b$, sorting their cycle neighbourhoods and keeping the least sorted tuple under the dihedral group. It tries every adjacency among the added vertices, including when two neighbourhoods agree. This is a cover, so multiplicities in the table need not count isomorphism classes.

| $b$ | $k$ | Tested | Enough maximal sets on both sides | Positive vertices on both sides |
|---:|---:|---:|---:|---:|
| 5 | 0 | 1 | 1 | 1 |
| 5 | 1 | 8 | 0 | 0 |
| 5 | 2 | 156 | 26 | 2 |
| 5 | 3 | 5,664 | 1,436 | 72 |
| 7 | 0 | 1 | 1 | 1 |
| 7 | 1 | 18 | 6 | 1 |

Each side is solved by choosing a full basis of tight rows and checking all constraints. There are six sorted product vectors in [the certificate](certificate.json). Only $(1/4,\ldots,1/4)$ of length five gives equality, from the pentagon with $x=y=(1/2,\ldots,1/2)$. For the others use $4^{65}<5^{56}$ and the following strict upper bounds in thousandths for $u^{65/56}$.

| $u$ | $1/12$ | $1/9$ | $1/6$ | $2/9$ | $1/3$ |
|---|---:|---:|---:|---:|---:|
| Upper numerator | 56 | 79 | 125 | 175 | 280 |

Taking 56th powers verifies the roundings. Even the eight copies of $1/6$ give a strict bound since $8\cdot125=1000$ and each rounding is strict.

The second enumeration needs neither perfection theorem. It adds a minimum-degree vertex in every possible way, retaining all distinct adjacency tables after relabelling. Any graph can be generated by reversing successive minimum-degree deletions. The checker exchanges the two systems by complementation when useful, solves tight systems modulo 65537 and verifies the answers over the rationals. Padding a binary matrix to order eight by an identity block and bordering with ones gives the Hadamard bound $9^{9/2}/2^8<77$ on the original absolute determinant, after doubling the eight rows and subtracting the border row. This applies to the Cramer numerators too. The prime exceeds $76^2$, so positive fractions in that range have unique residue. This check uses $166/143<\log_4 5$ for strict cases.

## The seventeen-vertex quotient

Let $p=\log_9 17>\frac97>\log_4 5$. Only supports $S$ of size at least nine need more work. Neither graph on $S$ can have an isolated vertex at a positive pair of vertices of the polytopes. It would be universal on the other side, where every maximal clique contains it. The corresponding column then equals the all-ones right hand side, so a spanning system would force a unit vector.

All maximal cliques now have size two or three. If only triples are tight, full rank forces the unique solution $1/3$ in every coordinate. When both systems have this form the sum is $|S|/17$. The equality case is the full graph. In every other case one side has a tight edge. By self-complementarity and affine symmetry take that side to be $x$ and the edge to be $01$.

Extending by zeros off $S$ preserves extremality, since it identifies the smaller polytope with a coordinate face. Thus **one face suffices**, namely

$$
x\in K(P),\qquad x_0+x_1=1.
$$

All three common neighbours vanish, leaving dimension 13. For the second vector take the constant $1/3$ on $S$ as a candidate even when it is not extreme. Otherwise choose a tight nonedge $ij$ of $P[S]$ for $y$. The map $v\mapsto(v-i)/(j-i)$ takes the complement to $P$ and that pair to $01$. The same face list now supplies all possibilities for $y$ with that support.

### Computing the face

The first computation starts with a line segment, introduces each remaining coordinate in $[0,1]$ and cuts by every new maximal clique inequality involving it. Old constraints remain valid. The following fact makes each cut exact. Retain all vertices on the allowed side including the boundary. For a strictly crossing pair of old vertices, intersect the tight rows they share. The pair forms an edge exactly when no third vertex lies in that face. Only then add the intersection point. Indeed a new vertex comes from a face of dimension at most one, since a single new equality can remove at most one dimension.

In homogeneous integer coordinates let $d_u>0>d_v$ be the signed excesses on the cutting row. The reduced coordinates of $d_u v-d_v u$ give the intersection. Its tight rows are exactly the common tight rows plus the cut. The code skips pairs with fewer than dimension minus one shared rows. The only fixed affine equality after eliminating common neighbours is $x_0+x_1=1$, as seen by putting $1/2$ on the anchors and sufficiently small positive values elsewhere.

The other computation begins with three induced paths in order

$$
(8,4,13,15),\quad (3,5,14,10),\quad (6,7,11,12).
$$

These are the exclusive neighbours of 0, of 1, and the vertices seeing neither. On their edges the caps are $x_1,x_0,1$, respectively. For cap one the path polytope is the convex hull of stable indicators. Take a uniform threshold in $[0,1]$ and select odd positions when the threshold lies below their coordinate and even positions when it exceeds one minus theirs. Adjacent positions cannot both be selected, and each marginal is its coordinate. Scaling by the two complementary caps expresses the first two paths as a convex combination of the endpoint cases $x_0=0,1$. Together with the third path this gives $2\cdot8\cdot8=128$ starting vertices. The second program cuts by the remaining triangles and checks that these and the initial rows cover all edges.

Both lists agree point by point on 2,156 vertices, including points outside our support range. For the final power sums the first program rounds each $u^{9/7}$ upwards to a multiple of $1/10000$ using integer seventh powers. The second enumerates all nonsquare affine images, then bounds $u^{5/4}$ by two integer square roots with outward rounding.

| Support | Distinct candidates per first vector, summed | Largest first upper numerator over 10,000 |
|---:|---:|---:|
| 9 | 386 | 7,483 |
| 10 | 626 | 7,644 |
| 11 | 662 | 7,593 |
| 12 | 474 | 7,980 |
| 13 | 160 | 7,686 |
| 14 | 17 | 8,096 |

This finishes the inequality. In either class equality forces equality in every fibre and the indicated uniform coordinates at the root. By induction the fibres are powers of the same graph and equal clique numbers force equal depths. Conversely, clique and stable numbers multiply under uniform substitution. The two obstructions to improving the exponents are exactly $5(1/4)^p=1$ and $17(1/9)^p=1$.

## Extracting pure blocks directly

More generally let the tree have arity at most $d\ge2$. For every integer $1\le m\le n$ there are $m$ disjoint blocks of size at least $n/(4dm)$, every pair complete or anticomplete.

Set $s=\lceil n/(2dm)\rceil$. If $s=1$ take singletons. Otherwise cut off a piece whenever its remaining leaf count first reaches at least $s$ in a bottom-up traversal. Each piece has at most $d(s-1)$ leaves of its own because every child passed up fewer than $s$. Fewer than $s$ leaves remain at the root. If at most $2m-1$ pieces were cut, then $n\le(d(2m-1)+1)(s-1)<n$.

Order the cut roots by ancestry, linking each to its nearest cut ancestor. At least half the pieces in this forest have at most one child, since the sum of child counts is less than the number of pieces. Keep these. In a childless piece use all its leaves. In a piece with one child, each of its own leaves is complete or anticomplete to the entire subtree of that child. Keep the larger of those two classes. Incomparable pieces are pure to one another by their lowest common ancestor. Every lower comparable piece lies inside the unique child subtree. The retained sets therefore work.

For $d=17$ and $m=\lceil1/\epsilon\rceil$, $0<\epsilon\le1/2$, this gives size at least $\epsilon n/102\ge\epsilon^8n$ whenever $n>\epsilon^{-8}$. The densities are exactly zero or one. The linear dependence on $\epsilon$ up to a constant is forced by disjointness. A general induced-six-cycle-free graph need not come with such a bounded-arity decomposition.

## The sharp polynomial Rödl exponent

In either class let $\rho$ be its sharp clique-or-stable exponent above, $q=1/\rho$ and $d=8$ or $17$ respectively. For $0<\epsilon\le1/2$ there is a set $S$ with

$$
|S|\ge\frac{\epsilon^{q-1}n}{8d},
\qquad
\min\{\Delta(G[S]),\Delta(\overline G[S])\}\le\epsilon |S|.
$$

Take $m=\lceil\epsilon^{-q}\rceil$. If $n<m$, a homogeneous set of order at least $n^\rho$ already suffices since $n<\epsilon^{-q}$. Otherwise extract $m$ pure blocks and trim to equal sizes. The graph on one representative per block belongs to the class, since restricting the substitution tree just deletes empty children and takes induced quotients. Hence at least $m^\rho\ge1/\epsilon$ blocks are mutually complete or mutually anticomplete. In their union the sparser colour has neighbours only within each block. The union has order at least $n m^{\rho-1}/(4d)$ and $m\le2\epsilon^{-q}$.

No smaller exponent of $\epsilon$ works with a fixed positive constant, even if we only ask for low average degree in one colour. Take the equality power with homogeneous number $h$ and order $h^q$, replace each vertex by $D$ independent copies, and set $\epsilon=1/(4h)$. Suppose $|S|\ge2hD$ with at most $\epsilon |S|^2/2$ edges in one colour. Sample one representative per fibre independently and uniformly, keeping it only if in $S$ and then with an additional independent probability $2hD/|S|$. The expected number kept is $2h$. Between distinct fibres the expected number of edges in the specified colour is at most $\epsilon(2h)^2/2=h/2$. Deleting one endpoint per such edge leaves more than $h$ representatives for some outcome. They project to a homogeneous set in the base power, a contradiction. Thus

$$
|S|<2hD=2\cdot4^{q-1}\epsilon^{q-1}n.
$$

Here $D$ can be arbitrarily large. The same examples work in the induced-six-cycle-free restrictions, since independent fibres can be built by binary disjoint unions.
