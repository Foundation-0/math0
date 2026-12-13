# Graph certificates

Each record identifies one fixed, simple, unweighted graph. Vertex labels start at
zero. Cycles run in label order. The two parts of $K_{3,3}$ are $0,1,2$ and
$3,4,5$. For the Petersen graph, label the ten pairs of elements of
$\{0,1,2,3,4\}$ in lexicographic order and join disjoint pairs.

Write $A$ for adjacency, $d$ for the common degree, $n$ for the order and $J$
for the all-ones matrix. Both programs maximize. In each record, `x` is a full
primal matrix $X$, `y` describes the dual multipliers and `value` is the common
objective. The verifier reconstructs the slack $S$, checks both supplied
$LDL^\top$ decompositions (`x_ldl`, `s_ldl`) and multiplies $XS$ entry by entry.
Zero pivots are allowed.

## Goemans–Williamson relaxation

Maximize $\langle dI-A,X\rangle/4$ subject to $X\succeq0$ and $X_{ii}=1$.
A cut with signs $s_i\in\{-1,1\}$ gives $X=ss^\top$ and the objective counts
crossing edges. A dual vector $y$ gives the upper bound $\sum_i y_i$ when

$$
S=\operatorname{diag}(y)-(dI-A)/4\succeq0.
$$

All these witnesses have $y_i=(d-t)/4$. Thus $4S=A-tI$ certifies every
adjacency eigenvalue is at least $t$. Since $SX=0$ and $X$ is nonzero,
$t$ itself is an eigenvalue. This also certifies the largest Laplacian
eigenvalue $d-t$. The common objective is $n(d-t)/4$.

| Graph | Least adjacency eigenvalue $t$ | Maximum cut | SDP optimum |
| --- | --- | ---: | --- |
| $C_3$ | $-1$ | 2 | $9/4$ |
| $C_5$ | $-(1+\sqrt5)/2$ | 4 | $5(5+\sqrt5)/8$ |
| $K_4$ | $-1$ | 4 | 4 |
| $K_{3,3}$ | $-3$ | 9 | 9 |
| Petersen | $-2$ | 12 | $25/2$ |
| $C_7,C_9$ | cubic root below | $n-1$ | $n(2-t)/4$ |

The verifier counts the edges crossing `cut` and checks `max_cut` by enumerating
all subsets up to complementation. Strict integrality gaps occur on
the four odd cycles and the Petersen graph.

## Lovász theta number

Maximize $\langle J,X\rangle$ subject to $X\succeq0$, $\mathrm{tr}(X)=1$
and $X_{ij}=0$ on edges. For scalar `y` and objective $z$, the dual condition is

$$
S=zI+yA-J\succeq0.
$$

Here $y=n/(d-t)$ and $z=-ty$. If $R$ is the Max-Cut primal matrix on the
same graph, the theta generator uses $X=(dR-tJ)/(n(d-t))$. For cycles it
constructs $R_{ij}=b_{|i-j|}/2$ using
$b_0=2$, $b_1=t$, $b_{k+1}=tb_k-b_{k-1}$.
Verification uses the matrix constraints directly.

An independent set gives the lower bound by taking the outer product of its
normalized indicator. A coloring of the complement partitions $G$ into
cliques. For any feasible Gram matrix, vectors inside a clique are pairwise
orthogonal. Hence the sum of the squared norms of the clique sums is
$\mathrm{tr}(X)=1$. Cauchy–Schwarz bounds the squared norm of their total
sum by the number of colors. This proves the two sandwich inequalities.

| Graph | $\alpha(G)$ | $\vartheta(G)$ | $\chi(\overline G)$ |
| --- | ---: | --- | ---: |
| $C_5$ | 2 | $\sqrt5$ | 3 |
| Petersen | 4 | 4 | 5 |
| $C_7$ | 3 | $-7t/(2-t)$ | 4 |
| $C_9$ | 4 | $-9t/(2-t)$ | 5 |

The verifier checks `stable` and rules out every independent subset of size
`alpha` plus one. It checks `color` on all nonedges and excludes triangles in
$G$. Consequently each color class has size at most two and the supplied
`chi` of $\lceil n/2\rceil$ is minimal.

## Real algebraic coordinates

Rational scalars are reduced strings such as `"1"` and `"-2/3"`. A nonrational
scalar is a full list of rational coefficients in increasing powers of $u$.
For example, the pentagon's Max-Cut value is `["25/8","5/8"]`.

| Graph | Polynomial for $u$ | Isolating interval | Choice of $u$ |
| --- | --- | --- | --- |
| $C_5$ | $u^2-5$ | $(2,3)$ | $\sqrt5$ |
| $C_7$ | $u^3+u^2-2u-1$ | $(-2,-3/2)$ | $t$ |
| $C_9$ | $u^3-3u+1$ | $(-2,-3/2)$ | $t$ |

Each polynomial has degree two or three with no rational root, so its power
basis gives unique coordinates. Each increases strictly across the indicated
interval and changes sign there. Arithmetic reduces products modulo the
polynomial. Division inverts the multiplication map over the rationals.
Comparisons bisect the interval and evaluate the reduced difference using
rational interval arithmetic. A nonzero reduced difference cannot vanish at
$u$, so refinement eventually excludes zero. Equality is coordinatewise.
