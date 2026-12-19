# Selecting triples using induced diamonds

Let $G$ be a simple graph of order $n\ge1$ and maximum degree $d$. Let $\ell$ be the **average degree** of its spanning graph of lone edges (edges in no triangles), and let $D$ count four-element vertex subsets inducing $K_4$ minus exactly one edge. Write $\beta$ for the maximum number of vertices containing no inclusion-maximal clique of size at least two.

**Theorem.** There is a family of at most
$$
\frac n3 M,\qquad M=d+\sqrt{2dD/n}
$$
triangles such that each maximal clique of size at least three contains one of the selected triangles. In particular, for every $0\le p\le1$,
$$
\beta(G)\ \ge\ \max\{d,\ n(p-\ell p^2/2-Mp^3/3)\}. \tag{1}
$$

The point of using selected triangles is that a large complete subgraph may contain many triangles but impose very few separate transversal constraints.

## Edge selection in a link

Let $L$ be a graph of order $a$ with $w$ induced three-vertex paths counted as unordered vertex sets. There exists a set of at most $a+\sqrt{aw}$ edges meeting every maximal clique of $L$ of order at least two in an edge.

Take a uniform order of the vertices of $L$. For an edge $xy$ let $z$ be first in $N[x]\cup N[y]$ in this order. Select $xy$ when $z$ is an endpoint or when $z$ fails to be adjacent to both endpoints, meaning that at least one adjacency is missing. Given a maximal clique $C$ of size at least two, take the first $z$ in $\bigcup_{x\in C} N[x]$. If it belongs to $C$, choose any edge of $C$ at $z$. Otherwise it sees some $x\in C$ and misses some $y\in C$ by maximality. In either case the chosen edge is selected under the rule.

Write $t_{xy}=|N[x]\cup N[y]|$ and $b_{xy}=|N[x]\mathbin{\triangle}N[y]|$, where the operation is symmetric difference. The selection probability is $(2+b_{xy})/t_{xy}$. We have
$$
\sum_{xy\in E(L)}\frac1{t_{xy}}\le
\frac12\sum_{xy\in E(L)}\left(\frac1{d_x}+\frac1{d_y}\right)\le a/2,
\qquad \sum_{xy\in E(L)} b_{xy}=2w.
$$
Each induced path contributes once to each of its two edges in the second sum. Since $b_{xy}\le t_{xy}$, Cauchy–Schwarz gives
$$
\sum_{xy\in E(L)} b_{xy}/t_{xy}
\le \sqrt{(\sum b_{xy})(\sum b_{xy}/t_{xy}^2)}\le \sqrt{aw}.
$$
The expected size proves existence.

For every $v$ apply this lemma to $L_v=G[N(v)]$ with order $d_v$ and $w_v$ induced paths, fixing one such selection. Now order the **original graph** uniformly at random. Keep a triple $vxy$ when $xy$ was selected in $L_v$ and $v$ comes before both $x$ and $y$. A maximal clique $C$ of size at least three with first vertex $v$ has $C-\{v\}$ maximal in $L_v$, so it contains a kept triple. Any induced path in a link together with the link centre is an induced diamond. Each induced diamond is counted for precisely its two degree-three vertices. Thus $\sum_v w_v=2D$. The expected triple count is at most
$$
\tfrac13\sum_v(d_v+\sqrt{d_v w_v})\le \tfrac13(nd+\sqrt{2ndD}).
$$
Fix an order attaining this bound. Sampling vertices independently with probability $p$ and removing one vertex from each fully sampled lone edge or kept triple leaves a good set. This proves (1), since an open neighbourhood is also good.

The Lean file [Erdos151.lean](../lean/Erdos151.lean) proves the deterministic hitting assertions (`edge_hit`, `triple_hit`) for arbitrary label orders, with injectivity required for the outer order. It does not formalize the counting or asymptotics.

## A polynomial bound for strongly regular graphs

Suppose that any two nonadjacent vertices have at most $\mu$ common neighbours. For a nonedge $xy$ let $c_{xy}$ count its common neighbours. Distinguishing the missing pair of a diamond gives
$$
D\le\sum_{xy\notin E,\ x<y}\binom{c_{xy}}2
\le\frac{\mu}{2}\sum_v\binom{d_v}2\le \mu nd^2/4.
$$
When every edge lies in a triangle and $d\ge1$, substitute $p=M^{-1/2}$ in (1) to get
$$
\beta(G)\ge\max\{d,\ 2n/(3\sqrt{d+\sqrt{\mu d^3/2}})\}. \tag{2}
$$

In a strongly regular graph with parameters $(n,d,\lambda,\mu)$, assume $\lambda>0$. Counting edges from a neighbourhood to the exterior of the closed neighbourhood gives $(n-1-d)\mu=d(d-1-\lambda)$. If $n\ge16$ and $d<n^{5/9}$ then $n-1-d\ge n/2$, so $\mu\le2d^2/n$. Consequently
$$
d+\sqrt{\mu d^3/2}\le d+d^{5/2}/\sqrt n\le 2n^{8/9}.
$$
The other case $d\ge n^{5/9}$ follows directly from the neighbourhood. Thus for $n\ge16$ every such graph satisfies
$$
\beta(G)\ge \frac{2}{3\sqrt2}\, n^{5/9}.
$$
This dominates $H(n)=O(\sqrt{n\log n})$ for all sufficiently large $n$ by the classical triangle-free Ramsey lower bound, e.g. [Hefty, Horn, King and Pfender](https://arxiv.org/abs/2510.19718). For $\lambda=0$ the conjecture already holds by definition. This excludes all sufficiently large strongly regular graphs. The proof supplies no specific onset of the asymptotic comparison.

## A necessary trade-off for arbitrary counterexamples

Let $k=H(n)$, and consider any sequence of counterexamples with $n\to\infty$. For fixed $0<\delta\le2$, suppose along this sequence $D=O(n k^{3-\delta})$. Then
$$
\ell\ge(\delta/8-o(1))k. \tag{3}
$$
All logarithms are natural. This uses the asymptotic lower bound $R(3,k)\ge(1/2-o(1))k^2/\log k$ from [Hefty et al.](https://arxiv.org/abs/2510.19718) and [Shearer's triangle-free independence estimate](https://doi.org/10.1016/0012-365X(83)90273-X), in the form $\alpha\ge(1-o(1))N\log t/t$ for average degree at most $t\to\infty$. The version for an upper bound on average degree follows by eventual monotonicity of $\log t/t$ and the greedy bound $N/(1+\bar d)$ at bounded average degree.

Indeed $d<k$, so $M=O(k^{2-\delta/2})$. Put $p=k^{-1+\delta/4}/\log k$. In a random $p$-sample the order is $(1+o(1))np$ with probability tending to one, since $np\to\infty$. The expected number of selected triples contained in the sample is at most $np\cdot Mp^2/3=o(np)$. By Markov's inequality the event of the stated size and $o(np)$ contained triples can be taken to have probability $1-o(1)$, for instance using relative tolerance $(\log k)^{-1/2}$ for both. The conditional mean of the number of lone edges on this event is at most $(1+o(1))n\ell p^2/2$. Take a sample with no more than that many. Delete one vertex per contained triple. On the remaining $(1-o(1))np$ vertices the graph of **original** lone edges is triangle-free with average degree at most $(1+o(1))p\ell$. Its independent sets are good in the original graph.

If $\ell\le c k$ along a subsequence for a fixed $0<c<\delta/8$, apply Shearer with $t=(1+o(1))cpk$, which tends to infinity. Since $n\ge R(3,k)$ this gives
$$
\beta\ge (1-o(1))\frac{n}{ck}\log(cpk)
\ge (\delta/(8c)-o(1)) k>k,
$$
a contradiction. In particular if the maximum common-neighbour count of a nonedge is $O(k^{1-\delta})$ for $0<\delta\le1$, the diamond count above implies the hypothesis of (3).

This method is weak when many edges are lone. In the other extreme, dense overlaps can make the triple bound too expensive. The estimates therefore leave the unrestricted exact comparison unresolved.
