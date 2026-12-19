# The (4,7) split for independence number at most three

Let $G$ have $\chi=10>\omega$ and $\alpha\le3$, and suppose it has no $(4,7)$-split. Pass to an induced vertex-critical subgraph of chromatic number ten. In particular, if $x,y$ are nonadjacent, $N(x)$ cannot be contained in $N(y)$, since any 9-colouring after deleting $x$ could give $x$ the colour of $y$.

By the clique and local reductions in [the reductions note](../REDUCTIONS.md), $\omega\le6$. If there is no four-clique, every neighbourhood is bipartite, giving $\Delta\le6$. Every four-clique has at least six common neighbours. This excludes $\omega=4,5$, since those neighbours would be independent. Thus $\omega=6$. Deleting any four-clique leaves six colour classes, so $n\le22$.

## The possible distributions around a six-clique

Fix **any** maximum clique $Q=\{q_1,\ldots,q_6\}$. For $x\notin Q$ put $L(x)=\{i:x\not\sim q_i\}$. This set is nonempty. Put
$$
U_i=\{x:L(x)=\{i\}\},\quad m_i=|U_i|,\quad m=\sum_i m_i,
\qquad T=\{x:|L(x)|\ge2\}.
$$
Each $U_i\cup\{q_i\}$ is independent, since an edge in $U_i$ would extend the other five clique vertices to a seven-clique. Thus $m_i\le2$. The six independent groups leave $\chi(G[T])\ge4$.

Write $b_{ij}=|\{x:L(x)=\{i,j\}\}|$. The common neighbours of $Q-\{q_i,q_j\}$ give
$$
m_i+m_j+b_{ij}\ge4.
$$
Summing over pairs gives $60\le5m+\sum b_{ij}\le4m+16$. Thus $m=11$ or $12$.

## Excluding eleven

Suppose some $Q$ gives $m=11$. Relabel so $m_6=1$. Equality above forces $T=\{v_1,\ldots,v_5\}$ with $L(v_i)=\{i,6\}$. For $1\le i\le5$ every $x\in U_i$ is adjacent to $v_i$. Indeed the only non-neighbours of $q_i$ apart from itself are $U_i$ and $v_i$. If $x$ missed $v_i$, it would have $N(x)\subseteq N(q_i)$.

For distinct $i,j\le5$ all edges between $U_i$ and $U_j$ are present. Otherwise take nonadjacent $x\in U_i$, $y\in U_j$, and replace $q_i$ by $x$ in $Q$. The group at position $i$ still has two outside vertices, the old $q_i$ and the other member of $U_i$. Among the old $T$ only $v_i$ can acquire a singleton missing set, and it does, at position 6. Meanwhile $y$ loses its singleton status. Thus the new sum is at most 11, so is exactly 11. Its unique deficient position is $j$, since no new vertex acquires a singleton at $j$. By the equality characterization every new nonsingleton missing set must contain $j$. But $v_k$ for $k\in\{1,\ldots,5\}\setminus\{i,j\}$ still misses $q_k,q_6$ and sees $q_j$, a contradiction.

Delete a four-clique consisting of one member of each of $U_1,\ldots,U_4$. A 6-colouring of the rest assigns separate colours to $Q$, and every remaining member of $U_i$ must use the colour of $q_i$. Each $v_i$ sees all the first five colours, since at least one member of $U_i$ remains. Thus $T$ must be independent, contradicting $\chi(G[T])\ge4$.

## Twelve at every maximum clique

Hence all $m_i=2$ for every maximum clique. Since $|T|\ge4$ and $n\le22$, we have $n=22$ and $T$ is a four-clique, again for every choice of $Q$.

For distinct $i,j$, a fixed $x\in U_i$ has at most $b_{ij}$ non-neighbours in $U_j$. Replace $q_i$ by $x$. Every lost singleton at $j$ must be replaced because exactly two are required. Only vertices previously missing exactly $i,j$ can do this. In particular there are at most $2b_{ij}$ nonedges between the two groups.

Fix $u\in T$. We will delete a four-clique of outside vertices while preserving a neighbour of $u$ in each of the six groups $U_i\cup\{q_i\}$. For each $i$ choose one candidate $x_i\in U_i$ subject to the following rule. If $u$ misses $q_i$ and has exactly one neighbour in $U_i$, choose the other member. Call that choice forced. Otherwise choose either member independently with equal probability. These choices preserve a neighbour in each group even if all candidates are removed, because $u$ cannot miss a whole independent triple.

Two forced choices $x_i,x_j$ must be adjacent. If they were nonadjacent, replace $q_i$ by $x_i$. Then $x_j$ misses the new positions $i,j$, and so does $u$ since $u$ misses both forced choices and their corresponding clique vertices. Both would belong to the new four-clique $T'$, yet $u$ misses $x_j$.

For one forced choice and one free choice, the probability of a nonedge is at most $b_{ij}/2$ by the fixed-vertex bound. For two free choices the bound is $2b_{ij}/4$, the same value. Thus the expected number of nonedges among the six candidates is at most
$$
\tfrac12\sum_{i<j} b_{ij}\le |T|/2=2.
$$
This is just averaging over at most 64 choices. Some choice has at most two nonedges. Drop one endpoint of each, leaving at least four pairwise adjacent candidates.

Delete any four of those candidates from $G$. As before, a 6-colouring of the remainder must colour each remaining group with its clique vertex's colour. But $u$ still sees every group, leaving it no colour. This contradiction proves the result.
