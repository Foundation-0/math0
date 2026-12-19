# Parameter ranges when $\alpha\le3$

Take $4\le s\le t$ and $\chi(G)=s+t-1>\omega(G)$. The following sufficient conditions for a split use only $\alpha(G)\le3$ and the displayed parameter restrictions. In particular, no regularity or symmetry is required.

| $s$ | Values of $t$ covered without a further clique restriction |
|---|---|
| 4 | 4 through 7 |
| 5 | 5 through 8 |
| 6 | 6 through 9 |
| 7 | 7 through 11 |
| 8 | 9 through 12 |
| 9 | 11 through 14 |
| 10 | 13 through 15 |
| 11 | 15 through 17 |
| 12 | 17 and 18 |
| 13 | 19 |
| 14 | 21 |

Here is a more general criterion. Assume $t\ge2s-7$. Then a split exists if $\omega\le s+2$. More generally a nonsplit graph must have $w=\omega=s+c$, with $3\le c\le t-s-1$, and, writing $b=t-1-c$,
$$
(b-2c)(s+c)(s+c-1)\le (3b-2s)c(c-1). \tag{1}
$$

## No $s$-clique

Suppose $\omega<s$ and no split exists. Write $D$ for the subgraph induced by the common neighbours of a nonempty clique $C$, and $r=s-|C|$. For $2\le r\le s-1$ we prove $\chi(D)\le r-1$ in increasing order of $r$. At $r=2$ this follows from the clique bound. Each neighbourhood in $D$ is the common neighbourhood for a clique one larger. Thus at the next step $\Delta(D)\le3(r-2)$.

If $\chi(D)\ge r$, choose a smallest induced subgraph $F$ needing $r$ colours there. It is vertex-critical of chromatic number $r$. The [extension counting lemma](SIX.md) gives both
$$
2r(t-1)\le(2r-5)|F|,\qquad |D|\ge |F|+2(t-1).
$$
For the second inequality, the proof produces disjoint sets of at least two vertices of $D-F$ for each of the $t-1$ colours. At $r=3$ the first inequality is impossible because $|F|\le7$ (colour after deleting one vertex) and $t\ge4$.

For $r\ge4$ suppose first $t\ge2r-4$. Then $|F|\ge2r$. This holds for **every** minimal $F$. No such $F$ has independence number at most two, since then deleting one vertex would give $|F|\le2(r-1)+1$. Consequently for each $u\in D$ its non-neighbours other than $u$ in $D$ need at most $r-1$ colours, since their independence number is at most two. This bounds
$$
|D|\le1+3(r-2)+2(r-1)=5r-7,
\qquad |D|\ge2r+2(2r-5)=6r-10.
$$
These contradict each other for $r\ge4$. 
The remaining case is $t=2r-5$, since $t\ge 2s-7\ge2r-5$. Here $r\ge6$ by $t\ge s\ge r+1$. The first counting inequality implies $m=|F|\ge2r-1$, since $2r(2r-6)>(2r-2)(2r-5)$. If any minimal extending set $S$ in the counting lemma has size two, the [refinement](SIX.md) gives $m=2r-1$ and internal degree sum at least $m(r-1)+6$. Its clique hypothesis holds as an $r$-clique in $D$ would complete $C$ to an $s$-clique. Counting edges to the extending sets again gives
$$
 2r(2r-6)\le(2r-1)(2r-5)-6=2r(2r-6)-1,
$$
which is impossible.

Thus all $t-1$ sets have size at least three, so $|D|\ge2r-1+3(2r-6)=8r-19$. On the other hand the non-neighbours of a vertex in $D$ induce a graph of independence number at most two and maximum degree at most $2(r-2)$ by the neighbourhood colouring bound. Its own non-neighbours at any vertex form a clique of size at most $r-1$, so its order is at most $1+2(r-2)+(r-1)=3r-4$. It follows that $|D|\le1+3(r-2)+3r-4=6r-9$, impossible for $r\ge6$. This proves the induction.


In particular all open neighbourhoods of $G$ use at most $s-2$ colours, and $\Delta(G)\le3s-6$. For $s=4$ this gives a 6-colouring by [Brooks' theorem](https://landon.github.io/graphdata/Papers/bkequiv.pdf) since there is no $K_4$. For $s=5$ take a cut maximizing the number of crossing edges. Moving a vertex cannot improve it, so both internal maximum degrees are at most four. Brooks and absence of $K_5$ give four colours on each side, again too few. Brooks is applied to components, allowing three colours for odd cycles and handling smaller degrees directly. 

### The vertices outside a closed neighbourhood

Let $s\ge6$. Write $M(v)=V(G)\setminus N[v]$ and $B=G[M(v)]$, for any $v$. We have $\chi(B)\ge t+1$ because $N(v)$ uses at most $s-2$ colours and $v$ is isolated in $B+v$. Also $\alpha(B)\le2$, and $\Delta(B)\le2(s-2)$ by the same neighbourhood colouring bound.

**Claim.** Every vertex-minimal $(t+1)$-chromatic induced subgraph $J$ of $B$ has at least $2t+1$ vertices. Suppose otherwise. By [Gallai's decomposition theorem](https://www.sciencedirect.com/science/article/pii/S0095895603000698), $J$ is a join of two nonempty graphs. Chromatic numbers add under a join, so both factors are vertex-critical and their chromatic numbers sum to $t+1$. A factor of chromatic number $i$ has at most $2(s-2)-(t-i)\le i+3$ vertices, by considering a vertex of the other factor, whose internal degree is at least $t-i$.

Here are details of the small-order consequence we need. A vertex-critical graph of chromatic number $q$ with at most $q+3$ vertices and independence number at most two contains a clique of size at least $q-1$. Repeatedly apply Gallai's decomposition until every factor has connected complement, including singletons. In a final factor of chromatic number $j$, Gallai gives order at least $2j-1$. The excesses of order over chromatic number add to at most three. Every nonsingleton final factor has $j\ge3$, since a 2-critical graph is an edge and decomposes. It contributes at least two excess vertices, so there is at most one such factor and it has $j\le4$. For $j=3$ use an edge. For $j=4$ the factor has at least seven vertices and hence a triangle by $R(3,3)=6$. Join the resulting clique to the singleton factors.

Thus $J$ contains a clique of size at least $t-1$, impossible for $t>s$. When $t=s$, both original factors must be noncomplete or their join has a clique of size at least $s$. Each contributes at least two excess vertices, and $s\le7$ from $s\ge2s-7$. Hence $|J|\ge s+5$ and a universal vertex would have degree at least $s+4>2(s-2)$. Neither factor can have a singleton in its final decomposition. For $s=6$ each factor has excess at most $2(s-2)-t=2$, hence chromatic number at most three, contradicting the sum seven. For $s=7$ both have chromatic number four, so both have exactly seven vertices. Their internal degrees are at least three and at most $10-7=3$, impossible on an odd number of vertices. This proves the claim.

**One extra vertex.** In fact $|M(v)|\ge2t+2$. If equality held at $2t+1$ instead, $B$ itself would be $(t+1)$-critical by the claim. Choose an edge $xy$ of $B$. The $2t-1$ vertices of $B-\{x,y\}$ require at least $t$ colours since their independence number is at most two. By nonsplitting, what remains has an $(s-1)$-colouring. In this colouring all neighbours of $v$ avoid its colour, and at least one of $x,y$, say $x$, also avoids it. Thus $N(v)\cup\{x\}$ uses at most $s-2$ colours. But $B-x$ uses at most $t$ by criticality, and $v$ can reuse one of them. This gives $s+t-2$ colours on $G$, impossible.

Finally take nonadjacent $v,w$. Their sets $M(v),M(w)$ have union of size at most $2s+2t-3$, or we could take $2s-1$ and $2t-1$ vertices disjointly from them, giving the split. To choose the first set, take as many vertices as possible from $M(v)\setminus M(w)$. The complement of this union consists exactly of common neighbours of $v,w$. Writing $m_z=|M(z)|$, and using the fact that non-neighbours of $w$ in $B$ form a clique of size at most $s-1$, gives
$$
m_v-s\le d_B(w)\le (n-1-m_w)-(n-2s-2t+3)=2s+2t-4-m_w .
$$
Thus $4t+4\le m_v+m_w\le3s+2t-4$, so $2t\le3s-8$. For $s=6$ this contradicts $t\ge6$, and for $s\ge7$ it contradicts $t\ge2s-7$. This finishes the case without an $s$-clique.


## When there is an $s$-clique

The [clique argument](../REDUCTIONS.md#clique-exchange) gives $s\le w<t$, every $s$-clique has at least $t-1$ common neighbours, and $n\le s+3(t-1)$. The case $w=s$ is impossible. Fix a maximum clique $Q$ of size $s+c$ with $c\ge1$. For a uniformly chosen $s$-subset of $Q$, at least $b=t-1-c$ common neighbours are outside $Q$.

Each outside vertex misses a nonempty set of members of $Q$. At most $2w$ miss just one, since all those missing only a specified member form an independent set with it. Each contributes $c/w$ in expectation. The others contribute at most $c(c-1)/(w(w-1))$, the probability of omitting two prescribed elements. Since the first contribution is the larger one,
$$
b\le 2c+(n-3w)\frac{c(c-1)}{w(w-1)}
\le 2c+(3b-2s)\frac{c(c-1)}{w(w-1)}.
$$
This is (1), including when $n<3w$ by writing the estimate first with the actual number of single misses. For $c=1$ this contradicts $b\ge s$. For $c=2$ and $b\ge5$ we have
$(b-4)w(w-1)\ge30(b-4)>2(3b-2s)$.
The only remaining possibility with $c=2$ is $b=s=4,t=7$, settled in [FOUR_SEVEN.md](FOUR_SEVEN.md).

For clarity, the table follows by checking the remaining $c$ in (1). For $s\le6$ no $c\ge3$ occurs in the displayed ranges. For $s=7,8$ only $c=3$ can occur, for $9,10$ at most $4$, for $11,12,13$ at most $5$, and for $14$ at most $6$. At each such $c$, the left minus the right is increasing in $b$ since $(s+c)(s+c-1)>3c(c-1)$. Its value at $b=s$ is $(s-2c)(s+c)(s+c-1)-s c(c-1)>0$ for each of those listed cases. The table records sufficient cases only.
