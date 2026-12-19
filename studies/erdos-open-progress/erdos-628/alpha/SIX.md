# The (6,t) split when the independence number is at most three

**Theorem.** Let $t\ge6$. If $\alpha(G)\le3$, $\chi(G)=t+5$ and $\omega(G)\le5$, then $G$ has a $(6,t)$-split. The same conclusion holds for $6\le t\le9$ under the weaker assumption $\omega(G)<\chi(G)$. The [general proof](RANGES.md) handles this case and other parameter pairs using the lemma below.

All graphs are finite and simple. Neighbourhoods are open. Write $M_D(u)$ for the vertices of $D$ different from and nonadjacent to $u$. A *critical* induced subgraph of chromatic number $r$ means a vertex-minimal one, so it has minimum degree at least $r-1$ and order at most $1+\alpha(r-1)$ by colouring after any vertex deletion.

## A counting lemma for common neighbours

Assume more generally no $(s,t)$-split in a graph with $\chi=s+t-1$. For a nonempty clique $C$ put $D=G[\bigcap_{v\in C}N(v)]$ and $r=s-|C|$. Suppose $r\ge3$, and all neighbourhoods in $D$ have chromatic number at most $r-2$. If $F$ is an induced $r$-critical subgraph of $D$, then
$$
 2r(t-1)\le |F|(\Delta(D)-r+1).
$$
In fact $C\cup F$ needs $s$ colours, so its complement in the vertex set admits a $(t-1)$-colouring, necessarily using all colours. For each class $T$, the set $F\cup(T\cap D)$ needs at least $r+1$ colours. Otherwise give $C$ fresh distinct colours and assign each vertex of $T\setminus D$ the colour of a non-neighbour in $C$. With the other $t-2$ classes this uses at most $s+t-2$ colours. Pick a minimal subset $S\subseteq T\cap D$ increasing the chromatic number of $F$. If $S=\{x\}$, then $x$ sees all of $F$, since any non-neighbour $y\in F$ could share with $x$ the last colour after an $(r-1)$-colouring of $F-y$. This violates the neighbourhood hypothesis. Hence $|S|\ge2$. Every $x\in S$ has at least $r$ neighbours in $F$ by colouring $F\cup(S-\{x\})$ first and using independence of $S$. Count the edges from $F$ to the disjoint sets $S$ and apply the minimum degree in $F$ to obtain the inequality.


## A refinement when two vertices suffice

Take $F$ of **least order** among induced subgraphs of $D$ needing $r$ colours. Write $m=|F|$. If even one of the sets $S$ above has size two, $F\cup S$ has independence number at most two. Indeed deleting an independent triple leaves only $m-1$ vertices still requiring at least $r$ colours. In particular $m\le 2r-1$ by colouring $F$ minus one vertex.

If $D$ is also $K_r$-free, each vertex of $F$ misses at most $r-1$ other vertices in $F\cup S$, since they form a clique. Each of the two vertices of $S$ sees at most $2(r-2)$ vertices in $F$ by the neighbourhood colouring bound and $\alpha(F)\le2$. Consequently
$$
\sum_{z\in F} d_F(z)\ge m(m-1)-m(r-1)+2(m-2r+4).
$$
In the application $m=2r-1$, this improves the crude minimum-degree estimate by six. This extra six is decisive at $t=2r-5$.
