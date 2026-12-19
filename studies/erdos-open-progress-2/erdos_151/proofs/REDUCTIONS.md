# General reductions and constraints on a least counterexample

Throughout, $G$ is a finite simple graph of order $n$. A clique is **required** if it is inclusion-maximal in $G$ and has at least two vertices; lone edges (edges in no triangle) are required, isolated vertices are not, and a triangle inside a larger clique imposes no separate requirement. A vertex set is **good** if it contains no required clique. Then
$$
\beta(G)=n-\tau(G)=\max\{|S|:S\text{ good}\},
$$
and #151 asks whether $\beta(G)\ge H(n)$, where $H(n)=\min\{\alpha(F):F\text{ triangle-free of order }n\}=\max\{k:R(3,k)\le n\}$ for $n\ge1$ and $H(0)=0$. Write $R_k=R(3,k)$.

## Four ways to produce good sets

1. **Independent sets** are good. For triangle-free $G$ goodness is independence, so the inequality holds by the definition of $H$.
2. **Open neighbourhoods** are good: the centre extends every clique inside $N(v)$. Hence $\beta(G)\ge\Delta(G)$.
3. **Heredity.** If $S$ is good in an induced subgraph $G[W]$, it is good in $G$: a required clique of $G$ inside $S$ would still be maximal in $G[W]$.
4. **Triangle-free certificates.** If a triangle-free spanning subgraph $T\subseteq G$ contains an edge of every required clique, every independent set of $T$ is good in $G$, so $\beta(G)\ge\alpha(T)\ge H(n)$. A two-colouring of the edges that lie in triangles with no monochromatic triangle gives such a $T$: keep one colour together with all lone edges. In particular a vertex partition into two parts inducing triangle-free graphs suffices (keep the internal edges and the lone edges).

Item 4 is the engine of most results in this folder. It cannot work everywhere: a $K_4$-free edge-Folkman graph, one in which every two-colouring of the edges has a monochromatic triangle, admits no such certificate, since every maximal clique is then a lone edge or a triangle and a certificate would split the edges into two triangle-free graphs. The [941-vertex example of Dudek and Rödl](https://rucinski.home.amu.edu.pl/tra/zima11/DR.pdf) is of this kind; [folkman/](../folkman/README.md) shows that it and its large induced subgraphs nonetheless satisfy #151 through item 2.

## A least counterexample

Suppose $G$ is a counterexample of least order and put $k=H(n)$.

* $n=R_k$ and $\beta(G)=k-1$. If $H(n-1)=H(n)$, deleting a vertex and using heredity gives a contradiction. Adding an isolated vertex to a triangle-free minimiser shows $H(n)\le H(n-1)+1$.
* $\alpha(G)\le k-1$ and $\Delta(G)\le k-1$, by items 1 and 2.
* $G$ is connected: $\beta$ is additive over components and $H$ is subadditive under disjoint union.

### One vertex

In the link $L_v=G[N(v)]$ let $s_v$ be the number of non-isolated vertices; these are the neighbours joined to $v$ by an edge lying in a triangle. By minimality the link restricted to them has a good set $A$ of size at least $H(s_v)$. Delete $v$, all of $N(v)\setminus A$ and nothing else. Every good set of the remainder extends by $v$, since a maximal clique through $v$ is $v$ together with a maximal clique of $L_v$, possibly a singleton. Comparing with $R_k-R_{k-1}$ gives
$$
d(v)-H(s_v)\ge R_k-R_{k-1}.
$$
This is the neighbourhood reduction behind [proof claim 369](https://www.erdosproblems.com/forum/thread/151/proof-claims#proof-claim-369).

### One edge

Let $uv$ lie in a triangle and let $c=|N(u)\cap N(v)|$. The exclusive neighbours of $u$ other than $v$ that are non-isolated in $L_u$ number $s_u-1-c$; choose a good set of size at least $H(s_u-1-c)$ on them, and symmetrically at $v$. Keep both choices and every vertex outside $N(u)\cup N(v)$. Every good set of this induced remainder extends by **both** $u$ and $v$: a required clique containing both would need a common neighbour (the pair $uv$ is not maximal), and every common neighbour was removed; a required clique using one endpoint is excluded by the choice in its link; a clique avoiding both lies in the remainder. The remainder has order $n-d(u)-d(v)+c$ plus the two chosen sets and must be below $R_{k-2}$, so
$$
c+H(s_u-1-c)+H(s_v-1-c)\le d(u)+d(v)+R_{k-2}-1-R_k. \tag{4}
$$
The two-endpoint idea is that of [21ybv, Lemma 10.6](https://zenodo.org/records/24753679). Orders with $k\le2$ are immediate and are omitted.

### The $K_4$-free case

**Proposition.** If a least counterexample is $K_4$-free, then $R_k-R_{k-2}\le 2k-11$.

*Proof.* By item 4, $G$ has no two-colouring of its triangle edges without a monochromatic triangle. Take an edge-minimal subgraph $M$ with no such colouring; every edge of $M$ lies in at least two triangles of $M$, since an edge in at most one triangle could be coloured last. Apply the wider sufficient condition of [TRIANGLE_DEGREE.md](TRIANGLE_DEGREE.md#a-wider-condition) to $M$, with $s$ computed in $G$. It must fail in one of two ways, and the counts of supported neighbours and common neighbours only grow on passing back to $G$.

* Some edge has $c\ge4$, both endpoints with $s\ge8$ and one with $s\ge9$. For $c=4,5,6,7$ the left side of (4) is at least $8$, using $H(0)=0$, $H(1)=H(2)=1$, $H(3)=H(4)=2$ and monotonicity.
* Some edge of $M$ has $s_u,s_v\ge10$. Here $c\ge2$, and for $2\le c\le7$ the minimum of $c+2H(9-c)$ is $8$, using also $H(5)=2$ and $H(6)=H(7)=3$.

For $c\ge8$ the bound $8$ is immediate. With $d(u),d(v)\le k-1$, (4) gives $8\le 2(k-1)+R_{k-2}-1-R_k$. $\square$

Current Ramsey bounds do not rule out differences this small, so the proposition is a constraint on a hypothetical counterexample, not an exclusion.

## Clique partitions

**Lemma.** Suppose $V(G)$ has a partition into cliques such that no triangle of $G$ meets three different parts. Then $G$ has a triangle-free certificate as in item 4, so $\beta(G)\ge H(n)$.

*Construction.* In every part $i$ with at least two vertices pick distinct $a_i,b_i$ and keep the single internal edge $a_ib_i$. Keep all cross edges except that $b_ix$ is suppressed whenever $x$ lies outside part $i$ and is adjacent to $a_i$; apply this test at both ends of every cross edge. A triangle of $G$ is not internal to a part (only one internal edge is kept per part) and does not meet three parts; a triangle using $a_ib_i$ loses its cross edge at $b_i$. So the kept graph is triangle-free.

*Coverage.* An internal required clique is a whole part, which has a kept edge. A mixed required clique meets exactly two parts, in nonempty sets $A$ and $B$; suppose it contains neither distinguished pair. If each side has a vertex other than its designated $b$, the edge between two such vertices is kept (a singleton part has no designated $b$). Otherwise, up to symmetry, $A=\{b_i\}$. As $a_i$ is not in the clique, maximality gives $y\in B$ not adjacent to $a_i$, so $b_iy$ is not suppressed at the end $i$. If it were suppressed at the other end, then $y=b_j$ and $b_i$ is adjacent to $a_j$; then $a_j$ is adjacent to every vertex of the clique, so maximality forces $a_j\in B$, contrary to assumption. $\square$

**Consequence.** Completing any family of pairwise disjoint vertex sets to cliques in a triangle-free graph never produces a counterexample: take those sets and the remaining singletons as parts, and note that a triangle meeting three parts would consist of original edges. Nothing is assumed on the number or size of the planted cliques or on the order. The lemma does not assert that a suitable partition exists in general. It is used again for one case of the [dihedral search](../cayley/README.md).
