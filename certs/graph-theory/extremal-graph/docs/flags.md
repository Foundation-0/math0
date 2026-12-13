# Flag certificates

## Sampling and positivity

Draw vertices independently and uniformly, with replacement, from a finite
simple graph. Use its adjacency function $A$ with $A(x,x)=0$. The resulting
graph on the **positions** of the sample is simple, even when a vertex repeats.
Every sampled triple has $i$ edges with probability $d_i$. Thus
$\sum d_i=1$, $e=(d_1+2d_2+3d_3)/3=2|E|/n^2$ and
$t=d_3=6\,\#K_3/n^3$. Write $k$ for the probability of a complete
four-position sample.

This convention makes the flag squares exact on finite graphs. It gives the
usual limiting identities as well, since at any fixed order the chance of a
repeated vertex goes to zero. Sampling distinct vertices at finite order would
change the theorem statements. For example, $K_{m,m}$ has distinct-pair
edge density $m/(2m-1)$.

A vertex root $x$ has flags indexed by $A(x,z)$, a pair of ordered roots
$x,y$ by $2A(x,z)+A(y,z)$. For a Gram matrix $Q$, fix the roots and let $p$
be the conditional probability vector of the flags. The average of $Q_{ij}$
over two independent extensions $z,w$ is $p^\top Qp$. An additional indicator
restricting the root pair to an edge or a nonedge is applied **before**
averaging the roots. There is no division by the probability of a root type.

Each verifier computes a rational $LDL^\top$ factorization and reconstructs
the matrix. It rejects a negative pivot or a nonzero residual column below
a zero pivot. All four matrices have the form $vv^\top/b$.

| ID | Roots | $v$ in flag order | $b$ |
|---|---|---|---|
| 1 | Vertex, Mantel | $(-1,1)$ | 2 |
| 2 | Ordered pair, Goodman | $(0,-1,1,0)$ | 1 |
| 3 | Vertex, Turán | $(-2,1)$ | 6 |
| 4 | Ordered edge, Turán | $(0,-1,-1,2)$ | 4 |

Write $S_i$ for the averaged product from row $i$, with $S_2$ summed over
both root types. A coefficient of $S_i$ on an individual graph type can be
negative. Positivity holds after averaging over the random sample as above.

## Mantel

The four triple coefficients of $S_1$ in increasing edge order are
$(1/2,-1/6,-1/6,1/2)$. Consequently

$$
1/2-e+t = S_1 + d_1/3.
$$

For this $S_1$ and nonnegative slack the coefficient of $t$ must be at
least one, since the complete graph limit has $e=t=1$ and $S_1=1/2$.
Even with a different Gram matrix the coefficient $1/2$ would
fail. Three equal parts give $e=2/3$, $t=2/9$ and $1/2-e+t/2=-1/18$.
Setting $t=0$ proves $e\le 1/2$.

## Goodman

On four positions the product $e^2$ projects to the fraction of the three
perfect matchings present. This uses independence of the two disjoint draws.
For $p(x)=\mathbb E_z A(x,z)$ we have

$$
S_2 = \mathbb E_{x,y}(p(x)-p(y))^2 = 2(\mathbb E_x p(x)^2-e^2).
$$

The triple projection gives $\mathbb E_x p(x)^2=d_2/3+t$. Together these give

$$
t-e(2e-1)=S_2+d_1/3.
$$

For a finite graph put $D=\sum_v\deg v$, $W=\sum_v(\deg v)^2$,
$T=n^3t$ and $B=n^3d_1$. Clearing denominators yields

$$
nT+n^2D-2D^2=2(nW-D^2)+nB/3.
$$

Equality requires regularity and absence of one-edge triples. The latter
makes nonadjacency, including equality, an equivalence relation. Its classes
are the parts of a complete multipartite graph. Regularity makes their sizes
equal. For $r$ equal parts one has $e=(r-1)/r$ and $t=(r-1)(r-2)/r^2$.
In particular $K_{m,m}$ has $(e,t)=(1/2,0)$. The bound is attained at
these discrete densities. In the 40 tested Turán graphs, exactly 13 have
$r\mid n$. The rest have a positive degree variance and strict inequality.

## Turán for forbidden $K_4$

Let $p_H$ denote the probability of a four-position graph isomorphic to $H$.
Averaging over the four choices of an omitted position lifts $S_3$ to order
four. The pair product $S_4$ already has order four. The checked identity is

$$
2/3-e+3k/2 = S_3+S_4+\sum_H c_H p_H.
$$

A mask uses the bits for pairs $01,02,03,12,13,23$ in increasing order
of significance. Each representative has the least mask in its orbit.

| Mask | Orbit size | $S_3$ | $S_4$ | $c_H$ |
|---|---|---|---|---|
| 0 | 1 | 2/3 | 0 | 0 |
| 1 | 6 | 1/3 | 0 | 1/6 |
| 3 | 12 | 1/8 | 0 | 5/24 |
| 7 | 4 | 1/24 | 1/8 | 0 |
| 11 | 4 | 1/24 | 0 | 1/8 |
| 12 | 3 | 0 | 0 | 1/3 |
| 13 | 12 | −1/12 | 1/24 | 5/24 |
| 15 | 12 | −1/24 | −1/8 | 1/6 |
| 30 | 3 | −1/6 | 1/6 | 0 |
| 31 | 6 | 0 | −1/6 | 0 |
| 63 | 1 | 1/6 | 1 | 0 |

The orbit sizes sum to 64. Every slack is nonnegative. If $K_4$ is
forbidden then $k=0$ even with replacement, proving $e\le 2/3$.
Three equal parts attain equality.

## Record fields

Each rational below is stored as a reduced numerator and positive denominator.
The Gram matrices alone use one common denominator per row.

- **gram** carries ID, dimension, denominator and row-major integer entries.
- **ldl** carries ID and the rational diagonal of $D$.
- **psd-control** carries ID and four integers forming a rejected matrix.
- **flag3** carries mask, orbit size, then rational values
  $d_0,d_1,d_2,d_3,e,S_1,d_1/3$ and the Mantel residual.
- **flag4** carries mask, orbit size, complete indicator, then rational values
  $d_0,d_1,d_2,d_3,e$, the disjoint-edge product, the two terms of $S_2$
  (nonedge then edge), Goodman slack and residual, $S_3,S_4,c_H$ and the
  Turán residual.
- **goodman** carries $n,r,D,W,T,B,nW-D^2$ and rational $e,t,t-e(2e-1)$.

Python averages the ordered placements of the flags. C counts unordered root
pairs, uses symmetry of the pair products and lifts the vertex product via
triple marginals. C derives the slacks from the targets, and Python checks
the fixed slack table. Every residual must vanish.
