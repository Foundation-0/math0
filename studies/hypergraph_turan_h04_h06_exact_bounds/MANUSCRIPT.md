# An elementary finite bound and a recursive optimum for 3-graphs

Every $n$-vertex 3-graph in which four vertices span at most two edges has at most $\lfloor n^2(n-1)/18\rfloor$ edges. This bound is attained for $n=3,4,5,6$. An iterated two-part construction that avoids the tight five-cycle reaches limiting density $2\sqrt{3}-3$. A square identity gives its unique optimal constant part ratio.

## Definitions and density

A 3-uniform hypergraph, or 3-graph, is a pair $G=(V,E)$ with finite vertex set $V$ and edge set $E\subseteq\binom V3$. Its edges are unordered triples of distinct vertices. There are no repeated edges. A copy of $F$ in $G$ is an injection from $V(F)$ to $V(G)$ that sends every edge of $F$ to an edge of $G$. Extra edges on the same vertices are allowed. The term $F$-free means that no such copy exists.

Write $n=|V|$ and $M=|E|$. For $n\ge3$ the edge density is $M/\binom n3$, with all unordered triples in the denominator. The Turán number $\operatorname{ex}(n,F)$ is the largest $M$ in an $F$-free 3-graph on $n$ vertices.

Its normalised values are nonincreasing since a uniformly chosen $n$-subset of a larger vertex set has expected induced density equal to the larger graph's density. Their limit is the Turán density $\pi(F)$.

## Part I. Three edges on four vertices

The forbidden 3-graph $K_4^{(3)-}$ has vertex set $\{1,2,3,4\}$ and edges $\{1,2,3\},\{1,2,4\},\{1,3,4\}$. All choices of three of the four possible triples are isomorphic. Thus $K_4^{(3)-}$-freeness is equivalent to every four vertices spanning at most two edges.

For an unordered pair $\{x,y\}\in\binom V2$, its codegree is
$$
d_{xy}=|\{z\in V:\{x,y,z\}\in E\}|.
$$

Fix an edge $\{a,b,c\}$. Each $z$ outside this edge extends at most one of $\{a,b\},\{b,c\},\{c,a\}$ to an edge. Two extensions would give three edges on $\{a,b,c,z\}$ together with $\{a,b,c\}$. Within $\{a,b,c\}$ each of the three pairs has one extension, so
$$
d_{ab}+d_{bc}+d_{ca}\le (n-3)+3=n.
$$

In the sum of these local codegrees over all edges, the term $d_{xy}$ appears once per edge containing $\{x,y\}$. Writing $t$ for an unordered pair gives
$$
\sum_{t\in\binom V2} d_t^2
=\sum_{\{a,b,c\}\in E}(d_{ab}+d_{bc}+d_{ca})\le nM,
\qquad
\sum_{t\in\binom V2}d_t=3M.
$$

Fix any order on the unordered pairs. Expanding squares gives the integer form of Cauchy-Schwarz.
$$
\binom n2 \sum_t d_t^2-\left(\sum_t d_t\right)^2
=\sum_{t<t'}(d_t-d_{t'})^2\ge0.
$$

Consequently $9M^2\le\binom n2 nM$. For $M>0$ divide by $9M$ and use integrality. For $M=0$ the result holds directly.
$$
M\le\left\lfloor\frac{n^2(n-1)}{18}\right\rfloor.
$$

Dividing the unfloored bound by $\binom n3$ gives $n/(3(n-2))$, and hence $\pi(K_4^{(3)-})\le1/3$. The certificate also records the rational flag bound $1666666677/5000000000$, which lies just above $1/3$. Both engines verify the exact gap to $1/3$:
$$
\frac{1666666677}{5000000000}-\frac13
=\frac{31}{15000000000}>\frac{1}{1500000000}.
$$

### Extremal examples on three through six vertices

The vertices in the table are $0,\ldots,n-1$ and each three-digit string denotes one unordered edge. The last two columns give the second moment and the sum of squares of pairwise codegree differences.

| $n$ | Edges | $M$ | $\sum_t d_t^2$ | $\sum_{t<t'}(d_t-d_{t'})^2$ |
| --- | ----- | --- | -------------- | ---------------------- |
| 3 | 012 | 1 | 3 | 0 |
| 4 | 012, 013 | 2 | 8 | 12 |
| 5 | 012, 013, 024, 134, 234 | 5 | 25 | 25 |
| 6 | 012, 013, 024, 035, 045, 125, 134, 145, 234, 235 | 10 | 60 | 0 |

Every four-subset in these examples has at most two edges. Both verifiers count these edges and check the two codegree identities on each example. They also enumerate all 16 possible labelled edge sets on four vertices. The 11 permitted sets are the empty set, the four single-edge sets and the six two-edge sets.

### Flag product normalisation

In an $n$-vertex host, a type labels $l$ vertices of a fixed 3-graph and an $m$-vertex flag extends it by $a=m-l$ unlabelled vertices. The two extensions in a product are ordered as first and second. Their added vertex sets are individually unordered and disjoint. For $2m-l\le n$, the total number of samples is
$$
(n)_l\binom{n-l}{m-l}\binom{n-m}{m-l},
\qquad (n)_l=n(n-1)\cdots(n-l+1).
$$

The first factor counts injections of the $l$ labels, including those that fail the type test. A failed type contributes zero to the numerator. The other factors choose the first extension and then the second. For an unlabelled induced graph density, the denominator counts all vertex subsets of the same size instead. Each subset contributes once to the density of its induced isomorphism class.

For fixed roots and a matching type, let $w$ be the vector of flag probabilities for one uniform extension. If the two extension sets are sampled independently, the expected value of a matrix entry of $Q$ indexed by the two flags is $w^\mathsf{T}Qw$. This is nonnegative for positive semidefinite $Q$, meaning $x^\mathsf{T}Qx\ge0$ for all real vectors $x$.

The probability of overlap in the independent sampling is at most $a^2/(n-l)$. Conditioning on disjoint extensions therefore changes the expectation by a quantity tending to zero at fixed $l,m,Q$. Averaging over the roots gives an asymptotically nonnegative term $\mathcal Q$. To certify an upper bound $B$ for an objective density $f$, the slack to check is $B-f-\mathcal Q$.

The verifiers check the denominator on six parameter choices. The six-vertex example also checks the sign convention. With empty and single-edge flags on triples and $Q=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$, there are 20 ordered pairs of disjoint triples. The two mixed cells each occur ten times. Here $\mathcal Q=-1$, $f=1/2$, and $1-f-\mathcal Q=3/2$.

### Attribution

The elementary $1/3$ bound is due to de Caen (Ars Combin. 16, 1983, 5-10). Frankl and Füredi (Discrete Math. 50, 1984, 323-328) gave the construction attaining limiting density $2/7$ and conjectured it optimal.

The flag method of Razborov gave further upper bounds, including Baber and Talbot's $0.2871$ ([arXiv:1004.3733](https://arxiv.org/abs/1004.3733)) and Falgas-Ravry and Vaughan's $0.286889$ ([doi:10.1017/S0963548312000508](https://doi.org/10.1017/S0963548312000508)).

A different known finite upper bound for the same problem is $(n^3-n)/21$. Before flooring it is weaker than $n^2(n-1)/18$ for $n<6$, equal at $n=6$, and stronger for $n>6$, since their difference is $n(n-1)(6-n)/126$. After flooring the two bounds agree through $n=8$, and the first strict improvement is at $n=9$. The proof here concerns the elementary finite bound.

## Part II. The tight five-cycle in the recursive construction

The tight five-cycle $C_5^{(3)}$ is the 3-graph on $\{1,2,3,4,5\}$ with edges
$$
\{1,2,3\},\quad\{2,3,4\},\quad\{3,4,5\},\quad\{4,5,1\},\quad\{5,1,2\}.
$$

A recursive $AAB$ construction starts by partitioning the vertices into $A$ and $B$. It includes every edge with two vertices in $A$ and one in $B$. It leaves $A$ empty of internal edges, repeats the same rule inside $B$, and leaves the last part empty. At constant relative weight $y\in(0,1)$, the proportion assigned to $B$ at every split is $y$ before integer rounding.

### Why every finite construction avoids the cycle

At the top split, a tight five-cycle contained in $B$ would lie in the smaller recursive graph. One contained in $A$ would have no edges. A cycle meeting both parts has at least one mixed edge. All mixed edges have two $A$ vertices and one $B$ vertex. Each consecutive pair of cycle edges shares two vertices, so an edge wholly in $B$ cannot be consecutive to a mixed edge.

Going around the cycle therefore forces all five edges to be mixed. Counting their $B$ vertices with multiplicity gives $5=3|V(C_5^{(3)})\cap B|$, since every cycle vertex belongs to three edges. This is impossible because $3$ does not divide $5$. Induction from the empty last part proves freeness for every choice of integer partition sizes.

### Limiting density and square completion

At a split with $|B|/n\to y$, the crossing edges contribute $\binom{|A|}{2}|B|/\binom n3\to 3(1-y)^2 y$. At depth $i$, the active vertices have relative mass $y^i$, so their contribution is multiplied by $y^{3i}$. At any fixed depth the same limit holds if the part sizes are rounded to integers. The omitted tail after $h$ levels contributes at most $y^{3h}$ in the limit because it lies in the last part.

Summing the geometric series gives
$$
L(y)=\frac{3(1-y)^2y}{1-y^3}=\frac{3y(1-y)}{1+y+y^2}.
$$

Let $r=\sqrt{3}>0$, $\alpha=2r-3$ and $y_*=(r-1)/2$. Multiplying out both sides using $r^2=3$ gives
$$
(\alpha-L(y))(1+y+y^2)
=(2r-3)- (6-2r)y+2r y^2
=2r\left(y-\frac{r-1}{2}\right)^2\ge0.
$$

The denominator is positive and the square vanishes only at $y_*$. Thus $\alpha$ is the maximum of $L$, attained only at $y_*$. The programs represent each element of $\mathbb Z[\sqrt3]$ by two exact rationals and check the polynomial coefficient identities.

The same $\alpha$ bounds the limiting density when the weights are allowed to vary by level. Write $s_i$ for the active fraction before split $i$ and $y_i$ for the fraction retained, so $s_{i+1}=s_i y_i$ and $s_0=1$. The contribution on the $6M/n^3$ scale at split $i$ is at most
$$
s_i^3 3(1-y_i)^2y_i\le \alpha(s_i^3-s_{i+1}^3).
$$

The right side sums to at most $\alpha$. The limiting density with denominator $\binom n3$ has the same upper bound since $6\binom n3/n^3\to1$.

### Integer graphs approaching the maximum

The continued fraction $\sqrt3=[1;\overline{1,2}]$ follows by taking successive reciprocals of the fractional part. Start with its lower convergent $(p_1,q_1)=(5,3)$ and use
$$
p_{k+1}=2p_k+3q_k,\qquad q_{k+1}=p_k+2q_k.
$$

This takes every second convergent. The recurrence preserves $p_k^2-3q_k^2=-2$. It increases $p_k/q_k$ because $3q_k^2-p_k^2>0$. The denominators grow without bound and $3-(p_k/q_k)^2=2/q_k^2$, so the weights $y_k=(p_k-q_k)/(2q_k)$ increase to $y_*$. The square identity shows $L(y_k)$ increases strictly to $\alpha$ because $y_*-y_k$ decreases and $1+y_k+y_k^2$ increases.

Put $L_k=L(y_k)$ and $L_0=0$. For each $k\ge1$, set $\epsilon_k=\min(10^{-k},(L_k-L_{k-1})/2)$. Choose the least positive depth $h$ with $y_k^{3h}<\epsilon_k/2$. Write $y_k=u/j$ in lowest terms. For a positive multiple $n$ of $j^h$, split each active part exactly in ratio $(j-u):u$. Thus all sizes are integers through level $h$, with the final active part empty of edges.

If $a_i,b_i$ are the sizes of $A,B$ at level $i$, the edge count and rational lower estimate are
$$
M=\sum_{i=0}^{h-1}\binom{a_i}{2}b_i,\qquad R=\frac{6M}{n^3}\le\frac{M}{\binom n3}.
$$

On the $6M/n^3$ scale the difference between $L_k$ and $R$ is the tail $L_k y_k^{3h}$ plus the loss $3\sum_i a_i b_i/n^3$ from using $\binom{a_i}{2}$ in place of $a_i^2/2$. The first term is less than $\epsilon_k/2$ since $L_k<1$. Each pair in $A_i\times B_i$ belongs to at most one split, so $\sum_i a_i b_i\le\binom n2<n^2/2$.

Choose the smallest positive multiple $n$ of $j^h$ with $R>L_k-\epsilon_k$. The two error estimates ensure that every such multiple with $n>3/\epsilon_k$ qualifies. The resulting $R_k$ increases strictly because $R_k>L_{k-1}\ge R_{k-1}$, and converges to $\alpha$ because $0<L_k-R_k<10^{-k}$. The graph sizes tend to infinity since the reduced denominators $j$ grow without bound.

The certificate includes the first twelve lower convergents. The first graph has nine vertices, a split into parts of sizes six and three, and 45 edges. The last has $p_{12}/q_{12}=9973081/5757961$ and $y_{12}=2107560/5757961$. Both programs verify the following bounds
$$
\frac{4641016}{10000000}<R_{12}<L_{12}<\alpha
<R_{12}+\frac{1}{10^{12}}.
$$

The comparison with $\alpha$ uses the squares of the positive quantities $R_{12}+3$ and $R_{12}+3+10^{-12}$ against $12$. The tenth convergent weight $y_{10}=151316/413403$ gives $L(y_{10})=118973869476/256353060613$ and is strictly below $\alpha$ by the same square test.

The explicit graphs on $5,8,9,12,18,22,27$ vertices use that nine-vertex example and further finite splits. The oracle examines every four-set in the first part's witnesses and every five-set in these recursive examples. For each five-set it tests all 12 distinct cyclic edge sets arising from the $5!$ injective labellings.

For the larger convergent graphs it counts $\binom{a_i}{2}b_i$ at each split and adds the remaining graph's count recursively. The induction above covers those sizes.

### Attribution and scope

Mubayi and Rödl gave the recursive lower bound in 2002 ([doi:10.1006/jcta.2002.3284](https://doi.org/10.1006/jcta.2002.3284)). The equality for unrestricted $C_5^{(3)}$-free 3-graphs was conjectured and stated explicitly by Mubayi, Pikhurko and Sudakov in the AIM problem list *Hypergraph Turán problem: some open questions* (2011).

Razborov's flag computation gave the upper bound $0.4683$, and Falgas-Ravry and Vaughan improved it to $0.468287$ in the paper cited in Part I.

The argument here gives the lower bound for all $C_5^{(3)}$-free 3-graphs and the matching upper bound within the recursive family.
