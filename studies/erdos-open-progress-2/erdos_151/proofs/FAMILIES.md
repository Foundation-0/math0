# Other candidate families

Here $N$ is the number of vertices of the graph, and a good set avoids every required clique (see [REDUCTIONS.md](REDUCTIONS.md)). Two elementary comparisons are useful.

* $H(N)\le\lceil2N/5\rceil$ by disjoint pentagons and a path on the remaining zero to four vertices.
* $H(N)\le\lceil3N/8\rceil$. On eight cyclic vertices take the cycle and opposite matching. It is triangle-free and an independent four-set of the cycle must alternate, so the matching destroys both. For the remainder of size zero to seven use an empty graph at sizes zero or one, an edge, a path at size three or four, a pentagon, then a pentagon plus a singleton or an edge. The independence costs are $0,1,1,2,2,2,3,3$.

## Substitution and blow-ups

Replace each vertex of a quotient $Q$ by a nonempty graph, joining whole parts across edges of $Q$ and putting no edges across its nonedges. Assume $Q$ has no isolates. Every maximal clique projects to a maximal clique of $Q$ of size at least two. Indeed one can extend a projection that is not maximal by taking any vertex in the extending part. If $Q$ has a triangle-free spanning subgraph hitting all its maximal cliques in edges, take full cross edges over that subgraph and no internal edges. This suffices for **arbitrary** part sizes and internal graphs. It covers all such substitutions of the 41-vertex example, since one may retain the lone edges and one edge of the unique triangle. It also covers every non-isolated triangle-free Ramsey seed.

For the ordinary uniform independent blow-up of factor $t$ there is an exact equality $\beta(G)=t\beta(Q)$, also with isolates. A set contains a required clique precisely when its projection contains one, because the parts are independent. Moreover $H(t|Q|)\le t H(|Q|)$ by disjoint union, so a uniform blow-up cannot create a first counterexample from a graph satisfying the bound.

**Asymptotic extension.** All sufficiently large substitutions with no isolated quotient vertices and all parts of size at least three satisfy #151, with arbitrary internal edges and no hypothesis on $\beta(Q)$. Suppose a sequence failed and let $k=H(N)$. Then $\Delta(G)<k$, so $\Delta(Q)<k/3$. By [Joret, Micek, Reed and Smid, Theorem 1](https://arxiv.org/pdf/2006.11353), $Q$ has a colouring with no monochromatic nontrivial maximal clique and at most $(1+o(1))k/(3\log k)$ colours. This follows from eventual monotonicity of $x/\log x$, with ordinary greedy colouring for bounded degree. Lift the colouring, making every part monochromatic. By projection every colour class is good in $G$. Thus $N\le (1+o(1))k^2/(3\log k)$, contradicting $N\ge R(3,k)\ge(1/2-o(1))k^2/\log k$ by [Hefty et al.](https://arxiv.org/abs/2510.19718). The same calculation for two-vertex parts loses the strict separation.

## Kneser and Johnson graphs

For $KG(m,r)$ with $r\ge1$, vertices are $r$-subsets and edges mean disjointness. When $m<3r$ there are no triangles. Otherwise put $q=\lfloor m/r\rfloor$. Every maximal clique has exactly $q$ members, since any smaller packing leaves room for another block. Take all $r$-sets meeting a fixed $(q-1)$-set. No $q$ of them are pairwise disjoint, so this is good. The omitted fraction is
$$
\binom{m-r}{q-1}/\binom m{q-1}\le (1-r/m)^{q-1}\le(q/(q+1))^{q-1}\le9/16.
$$
For the last step the reciprocal is at least $1+(q-1)/q+(q-1)(q-2)/(2q^2)\ge16/9$ for $q\ge3$. The good fraction is at least $7/16$, enough by the pentagon bound and integrality.

For $J(m,r)$ adjacency means intersection of size $r-1$. By complementation take $r\le m/2$. The cases $r=0,1$ are trivial. For $r\ge2$ the maximal cliques are stars through an $(r-1)$-set and all $r$-subsets of an $(r+1)$-set. To see this, start with an adjacent pair with intersection $I$ and union $U$. Each additional vertex contains $I$ or lies in $U$. A vertex of the first type outside $U$ cannot be adjacent to one of the second type missing a point of $I$, forcing the whole clique to one type.

Split the ground set as evenly as possible into red and blue. For $r=2$, take all mixed pairs. They form at least half of all pairs and contain no complete star or triangle. For $r\ge3$, among sets containing both colours, take the larger parity class of the number of red points. Every star has both parities because the complement of $I$ has more than $\lceil m/2\rceil$ elements. Every mixed $U$ has both parities among its $r$-sets, and monochromatic $U$ contributes nothing. The fraction of monochromatic $r$-sets is at most $1/4$. In sampling without replacement the first two have the same colour with probability at most $1/2$, and given that, the third matches with probability at most $1/2$. The chosen class thus occupies at least $3/8$ of the graph, sufficient by the second comparison.

## Direct exclusions

* The [small strongly regular graph parameters](https://aeb.win.tue.nl/graphs/srg/srgtab1-50.html) give degrees 16 and 10 for the Schläfli graph and its complement at order 27, where $H\le7$. Of the two complementary Clebsch conventions at order 16, one is triangle-free and the other has degree ten. The 17-vertex Greenwood–Gleason graph in the Paley construction has degree eight. In general a Paley graph has degree $(N-1)/2$ for $N\equiv1\pmod4$, $N\ge5$. This suffices by the pentagon bound and integrality.
* In the ordinary Mycielski construction from $m$ vertices the $m$ shadow vertices are independent. At $2m+1$ vertices the pentagon bound suffices for $m\ge2$, and smaller cases are triangle-free.
* In the unit-sphere Borsuk construction with edges requiring Euclidean distance strictly greater than $\sqrt3$, no triangle exists. The three squared distances of a triple sum to $9-\|x+y+z\|^2\le9$. Other distance thresholds are outside this argument.
