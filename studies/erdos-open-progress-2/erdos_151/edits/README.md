# Edge edits and an eight-insertion theorem

## Every one- and two-pair edit of the 41-vertex graph

Start from the equality graph $G_{41}$ of [../witness41/](../witness41/README.md) and toggle any one, or any two distinct, unordered vertex pairs. Over labelled graphs:

| additions | deletions | graphs | $\beta=10$ | $\beta=11$ | $\beta=12$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 644 | 36 | 608 | 0 |
| 0 | 1 | 176 | 25 | 151 | 0 |
| 2 | 0 | 207,046 | 603 | 56,531 | 149,912 |
| 1 | 1 | 113,344 | 943 | 68,413 | 43,988 |
| 0 | 2 | 15,400 | 292 | 12,997 | 2,111 |

All 820 single and 335,790 double edits satisfy $\beta\ge10=H(41)$, and in every one of them even $\alpha\ge10$. The full distribution by $\alpha$, $\beta$ and number of triangles is [edit.tsv](edit.tsv). The theorem below covers far more (all graphs within edit distance seven of $G_{41}$, at every order), so this table is a direct check rather than an independent result.

[edit.cpp](edit.cpp) reads the first 41 rows of [../witness41/exoo46.txt](../witness41/exoo46.txt), inserts $\{17,34\}$ and checks the seed is triangle-free. Let $R$ be the endpoints of that edge and of the toggled pairs, $|R|\le6$. Every triangle has at least two vertices in $R$, since edges with an endpoint outside $R$ are unchanged from the triangle-free seed; in particular an edge between two outsiders is a required clique. For each subset of $R$ selected, it rejects the subset if it contains a required clique, and excludes an outsider if it completes a nonempty part of the selection to a required clique; both tests use an empty common neighbourhood in the whole graph, and the masks propagate to supersets. What remains is an independence problem on the admissible outsiders, solved by a cached include/omit recursion that includes a vertex of degree at most one outright (exchange with its only neighbour). For $\alpha$ the root subset must be independent and its neighbours are excluded. This is a single implementation.

## Triangles concentrated on ten vertices

**Claim.** If every triangle of a finite graph $G$ has at least two vertices in a set $R$ with $|R|\le10$, then $G$ has a triangle-free spanning subgraph containing an edge of every required clique. In particular $\beta(G)\ge H(n)$.

Write $J=G[R]$. If $J$ is 4-colourable, map its colour classes to four vertices of a pentagon and all outsiders to the fifth. Every triangle maps injectively onto three vertices of the pentagon. Keep the edges mapped onto pentagon sides and all lone edges. Since both the pentagon and its complement are triangle-free, every triangle has a kept and a discarded edge, and every required clique (a lone edge, or a clique containing a triangle) contains a kept edge.

Otherwise a finite computation supplies a triangle-free $T\subseteq J$ such that

1. every maximal clique of $J$ with at least two vertices contains an edge of $T$, and
2. for every $U\subseteq R$ some independent set of $T[U]$ meets every maximal clique of $J[U]$ that contains no $T$-edge, singleton maximal cliques included.

Keep $T$, all edges between outsiders, and for each outsider $x$ the edges to such an independent set for $U=N(x)\cap R$. A triangle through $x$ would need two adjacent members of that independent set, so the kept graph is triangle-free. A required clique inside $R$ is maximal in $J$ and has a $T$-edge. A required clique with exactly one outsider $x$ and at least one root has a root trace that is maximal in $J[U]$, so it is hit. A required clique with two outsiders is an edge, and it is kept.

[support.cpp](support.cpp) builds every graph on at most ten vertices up to isomorphism, extending each graph of the previous order by a new vertex of minimum degree in every way (every graph arises by deleting a minimum-degree vertex and reversing). Degree signatures only accelerate comparisons; a candidate is discarded as a duplicate only after an explicit isomorphism is found. Graphs are first tested for proper 4-colourings. For the rest, `choose_edges` adds an edge to each still-unhit maximal clique, rejecting additions that create a triangle; the routine `good` then checks condition 2. For a clique $Q$ write $C(Q)$ for its common neighbourhood in $J$. A $T$-edge-free clique $Q$ with $|Q|\ge2$ and $C(Q)=\emptyset$ is rejected outright; otherwise the sets $U$ in which $Q$ is maximal are exactly $Q\cup S$ with $S\subseteq R\setminus(Q\cup C(Q))$, and for each such $U$ the routine `cover` chooses one vertex of each unhit clique while blocking its $T$-neighbours. Singleton maximal cliques are isolated in $J[U]$, hence in $T[U]$, and are added at the end. Cutoffs can only produce an unresolved case, never an acceptance.

| order | graphs | 4-colourable | second construction | unresolved |
|---:|---:|---:|---:|---:|
| 9 | 274,668 | 243,791 | 30,877 | 0 |
| 10 | 12,005,168 | 9,965,456 | 2,039,712 | 0 |

All lower orders also have no unresolved case ([support.tsv](support.tsv)). The graph counts agree with the known numbers of graphs on nine and ten vertices.

**Components.** Call two triangles linked if they share an edge, and take the transitive closure. Every maximal clique of order at least three lies in one component (its triangles are joined by changing one vertex at a time) and is maximal in the graph formed by that component's edges. If the triangle edges of every component have a vertex cover of size at most ten, apply the claim to each component, take the union of the certificates and add the lone edges. No triangle survives, since each triangle belongs wholly to one component and the components have disjoint edge sets.

## Eight arbitrary insertions

**Theorem.** Take any triangle-free graph, delete any of its edges, and insert a set $B$ of at most eight new edges. The result satisfies #151. Equivalently, if a graph becomes triangle-free after deleting at most eight edges, it satisfies #151; every counterexample needs at least nine edge deletions to become triangle-free.

Since $G_{41}$ is one insertion away from a triangle-free graph, this covers every graph within edit distance seven of $G_{41}$.

*Proof.* Call the surviving original edges old. If $B$ is triangle-free, colour old edges blue and $B$ red; there is no monochromatic triangle, and red plus lone edges is a certificate. If $B$ has at most ten endpoints, every triangle contains a $B$-edge and so has two vertices among them, and the claim above applies.

Otherwise $B$ contains a triangle $xyz$; put $D=B\setminus\{xy,xz,yz\}$. Then $D$ has at most five edges and at least eight endpoints outside $\{x,y,z\}$. It is acyclic, since a cycle of length $\ell$ would leave at most $\ell+2(5-\ell)\le7$ endpoints. It touches at most two vertices of the triangle, and if two then $D$ is a matching. Relabel so that $z$ is untouched, and if only one vertex is touched it is $x$.

Colour old edges and $xy$ blue and all other edges red. There is no red triangle, since $D$ is acyclic and $z$ has no $D$-edge. Every blue triangle uses $xy$ and a common old neighbour $c$ of $x$ and $y$; let $C$ be the set of these, disjoint from $\{x,y,z\}$. Bipartition the forest $D$, isolated vertices included, and for $c\in C$ recolour $yc$ red if $c$ is in the part of $x$, and $xc$ red otherwise. No blue triangle remains.

A new red triangle cannot contain both $x$ and $y$. Two newly red edges at the same vertex cannot lie in a red triangle, since their other endpoints are in the same part and a red edge between them would be a $D$-edge. If a newly red $xc$ lay in a red triangle $xcd$, then $xd,dc\in D$ as $z$ has no $D$-edge, putting $c$ in the part of $x$, contrary to the choice of $xc$. For a newly red $yc$ such a $D$-path from $y$ is impossible, since $y$ has no $D$-edge or $D$ is a matching. $\square$

These results do not supply a small cover in every graph and do not resolve #151.

## Reproduction

`bash ../regenerate.sh edits` compiles both programs, reruns them and compares with the saved tables (about four minutes on 16 threads; the order-ten census used about 2.5 GiB of memory). The log is [../logs/regenerate.txt](../logs/regenerate.txt).
