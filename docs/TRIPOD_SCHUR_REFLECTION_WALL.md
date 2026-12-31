# How much wire fits on a star?

Join every pair of tips through a central hub. At a fixed cost, equal arms give the most wire. Three arms give a total of $9/4$, the only match with the quadratic bound for a complete graph.

The [proofs](../lean/Math0/TripodSchurReflectionWall.lean) use rational arithmetic and pairs of integers for square roots. The [independent checks](../scripts/verify_tripod_schur_reflection_wall.py) use row operations to test the matrix identities and enumerate the permutations and quaternion products.

## Eliminate the hub

Take $k\ge 2$ positive lengths. Write $S_a=\sum_i a_i$, $S_{-1}=\sum_i 1/a_i$ and $h_k(a)=1/S_{-1}$. The hub variable $z$ costs $S_a-2z+S_{-1}z^2$. Completing the square leaves an excess of $S_{-1}(z-h_k(a))^2$ over the minimum.

That minimum is the Schur complement, the cost left after eliminating the second coordinate of $H=\begin{pmatrix}S_a&1\\1&S_{-1}\end{pmatrix}$. The pairwise differences in `price_gap` give the direction of the bound.

$$
F_k(a) = \sum_{i=1}^k a_i - \left(\sum_{i=1}^k a_i^{-1}\right)^{-1} = \frac{k^2-1}{k^2}\sum_{i=1}^k a_i + \frac{1}{k^2\sum a_i^{-1}}\sum_{1\le i<j\le k}\frac{(a_i-a_j)^2}{a_i a_j}.
$$

The last term is nonnegative. It vanishes only when all arms are equal. Under $F_k\le1$ the sum of arm lengths is at most $k^2/(k^2-1)$. Each arm occurs in $k-1$ paths, so the wire total is $(k-1)S_a$. The theorem `unit_wire` gives the maximum and the unique choice of lengths that attains it.

$$
W_k^* = (k-1)\cdot\frac{k^2}{(k-1)(k+1)} = \frac{k^2}{k+1}, \qquad a_i^* = \frac{k}{k^2-1}.
$$

| Arms | Length of each arm | Maximum wire | Goemans–Williamson bound $k^2/4$ |
| --- | --- | --- | --- |
| 2 | 2/3 | 4/3 | 1 |
| 3 | 3/8 | 9/4 | 9/4 |
| 4 | 4/15 | 16/5 | 4 |
| 6 | 6/35 | 36/7 | 9 |

Dividing the standard Goemans–Williamson Max-Cut bound $\mathrm{GW}(K_k)=\frac{1}{2}\sum_{i<j}(1-u_i\cdot u_j)=k^2/4$ by the unit-budget ($D=1$) wire maximum gives

$$
\frac{\mathrm{GW}(K_k)}{W_k^*} = \frac{k+1}{4},
$$

which equals $1$ at $k=3$ under the $D=1$ normalisation (rescaling the budget $D$ shifts the ratio by $1/D$, whereas the edge-to-arm equality $\binom{k}{2}=k \iff k=3$ is scale-free).

Even at $k=3$, the geometries differ. For sides of length $3/4$, the squared distance from one tip to the opposite midpoint is $9/64$ through the hub and $27/64$ in the plane by Apollonius' identity. The difference is $-9/32$, and dividing the perimeter by the flat denominator $9/8$ gives $2<9/4$.

## What a reflection preserves

A reflection can leave every vector whose entries sum to zero unchanged. It reverses the all-ones direction. With $J$ the matrix of ones, the integer matrix $5H=5I-2J$ squares to $25I$, has determinant $-3125$ and commutes with every permutation matrix of size five.

An odd permutation has determinant $-1$. Positive determinants cannot give this sign. The matrix can still encode parity. In five dimensions $P\mapsto\det(P)P$ preserves products, has determinant $+1$ and distinguishes all permutations. Every row sums to the original sign.

For a unit vector $u$, $I-2uu^\top$ preserves lengths and has determinant $-1$. Replacing the coefficient by $1$ erases $u$. In particular, $(I-vv^\top)A(I-kk^\top)$ sends both $k$ and zero to zero for any unit $k$. Its determinant vanishes.

## Apply several reflections at once

Put keys in the rows of $K$, with coefficients $\beta_j$ on the diagonal of $B$. Apply row one first. The WY formula combines the steps into one matrix. The inner solve uses only entries below the diagonal and a diagonal of ones.

$$
Q_C \equiv I_d - K^\top T K, \qquad T = \bigl(I_C + \operatorname{strict\_tril}(B K K^\top)\bigr)^{-1} B.
$$

For two and three rows, `wy2_product` and `wy3_product` prove this for arbitrary coefficients and any vector dimension. Choosing $\beta_j\|k_j\|^2=2$ makes each step a reflection and gives $Q_C^\top Q_C=I_d$.

## How small can an edit be?

The Frobenius norm measures the size of a matrix by summing the squares of its entries and taking the square root. If $\Delta W x=r$, Cauchy–Schwarz on each row gives $\|\Delta W\|_F^2\|x\|^2\ge\|r\|^2$. For $x=(1,0,1)$ and $r=(0,0,1)$, the squared minimum is $1/2$. Caps of $1/2$ and $3/20$ on the norm both fall short.

Let the columns of $X_p$ be directions to protect and set $G_p=X_pX_p^\top$. For $\lambda>0$, the Woodbury identity moves the inverse to the smaller matrix when there are fewer columns than rows.

$$
P_\perp(\lambda) = \lambda (G_p + \lambda I_d)^{-1} \equiv I_d - X_p (X_p^\top X_p + \lambda I_{N_p})^{-1} X_p^\top.
$$

The proofs check both multiplication orders for one or two columns after clearing denominators. Protect the first two axes and set $y=Px$. Each edit $ry^\top/(x^\top y)$ below hits the target exactly. Only the last row of the edit is nonzero.

| Choice of $P$ | Last row | Squared norm | What it minimises |
| --- | --- | --- | --- |
| Identity | $(1/2,0,1/2)$ | $1/2$ | Total squared norm |
| Ridge at $\lambda=1/2$ | $(1/4,0,3/4)$ | $5/8$ | Squared norm with triple weight on the first two columns |
| Projection onto the third axis | $(0,0,1)$ | $1$ | Squared norm with zero change on the protected plane |

The ridge matrix $\operatorname{diag}(1/3,1/3,1)$ shrinks the first two coordinates. It leaves a squared change of $1/16$ on the first axis. The proposed lower bound $1/\|Px\|^2$ would give $9/10>5/8$ here. The theorem `Edit.ridge_counterexample` checks that failure.

## Two small counterexamples

**Rounding.** The dot product of $(10,2,2,6)$ and $(10,-10,-10,-10)$ is zero. Rounding to signed eight-bit integers at scale $10/127$ gives $(127,25,25,76)$ and $(127,-127,-127,-127)$. Their dot product is $127$. Restoring both scales and the factor $1/2$ gives $50/127>3/20$. Check the cap again after packing.

**Order.** Start at $(1,0)$ and measure squared distance to $(0,3)$. A quarter turn $A$ costs $4$ and a shift $B$ two units right costs $18$. After $A$, neither move improves on $4$. Taking $B$ first and then $A$ reaches the target. Reversing the order costs $8$.

## Part E. What the counts tell us

### Why three arms stand out

A star has $k$ lengths to choose and $k(k-1)/2$ distances between tips. For positive $k$ these counts agree only at three. From four arms on, the excess is $k(k-3)/2$, the codimension of star metrics inside all metrics (general tree metrics have dimension $2k-3$ and Buneman codimension $(k-2)(k-3)/2$). For four tips, six distances come from four lengths, so all three opposite-pair sums must match.

For equal arms of length $r$, put the origin at the hub. The matrix $B$ of inner products that a Euclidean embedding would require has $r^2$ on its diagonal and $-r^2$ elsewhere. This is the Schoenberg matrix. Every row sums to $(2-k)r^2$. This is the eigenvalue along the vector of ones. On vectors whose entries sum to zero the matrix of ones vanishes, giving the other eigenvalue.

$$
B = r^2\bigl(2 I_k - \mathbf{1}_k \mathbf{1}_k^\top\bigr), \qquad \operatorname{spec}(B) = \bigl\{\,\underbrace{2r^2,\dots,2r^2}_{k-1},\; (2-k)r^2\,\bigr\}.
$$

The proofs check the constant direction and its negative sign for $k\ge3$ and $r\ne0$. A Euclidean inner product matrix cannot have a negative eigenvalue. At $k=3$ and $r=3/8$ the eigenvalue is $-9/64$. The midpoint difference above is twice that, $-9/32$.

### When two inverse powers add to one

For $m\ge2$, if $x^m=x+1$ and $y$ is an inverse of $x$, multiplication by $y^m$ gives $y^{m-1}+y^m=1$. The proof works in any commutative ring with such an inverse. This gives $y+y^2=1$ for the golden ratio and $y^2+y^3=1$ for the plastic constant. The cubic also gives $2=x^2+y^5$ because

$$
x^7-2x^5+1=(x^4-x^2+x-1)(x^3-x-1).
$$

For the silver ratio $1+\sqrt2$ the inverse is $\sqrt2-1$. Adding its square gives $2-\sqrt2\ne1$. The calculation keeps the two integer coefficients separate.

The connection to the gamma function comes from a shift by one and reflection about $1/2$. For a positive root $x_m$ with $m\ge2$, the usual gamma formulas take the following form. The formal proofs cover the algebra of the arguments only.

$$
\Gamma(x_m^m) = x_m\,\Gamma(x_m) \quad \text{and} \quad \Gamma(x_m^{-m})\,\Gamma(x_m^{-(m-1)}) = \frac{\pi}{\sin(\pi x_m^{-(m-1)})}.
$$

### How much of a key can change

Split a key $k_*=k_\parallel+k_\perp$ into a protected component and a perpendicular one. Suppose the update has Frobenius norm at most $\tau$ and moves the protected component by at most $\varepsilon_\parallel$. To reach $r$ exactly it must satisfy $\|r\|^2\le(\tau\|k_\perp\|+\varepsilon_\parallel)^2$. For a nonzero key, set $\sin\theta=\|k_\perp\|/\|k_*\|$. The triangle inequality and the row bound give

$$
\|r\| = \|\Delta W k_\perp + \Delta W k_\parallel\| \le \|\Delta W\|_F \|k_\perp\| + \|\Delta W k_\parallel\| \implies \boxed{\tau \sin\theta + \frac{\varepsilon_\parallel}{\|k_*\|} \ge \frac{\|r\|}{\|k_*\|}.}
$$

Even when a length is irrational, its square can be rational. Write $R=\|r\|^2$, $P=\tau^2\|k_\perp\|^2$ and $Q=\varepsilon_\parallel^2$. If $R>P+Q$, the proof checks $(R-P-Q)^2\le4PQ$. Otherwise the bound already holds. With zero drift and $\|k_\perp\|^2=2$, the two caps $1/2$ and $3/20$ allow squared lengths of at most $1/2$ and $9/200$. Neither reaches a unit target.

### Two groups of size 120

An involution is a nonidentity element whose square is the identity. Among the 120 permutations of five letters in $S_5$, 10 swap a pair and 15 swap two disjoint pairs. These are all 25 involutions. In the binary icosahedral group $2I$, only $-1$ qualifies. A map that preserves products and pairs the elements one to one would preserve this count, so the groups cannot be isomorphic.

The coordinate check represents a quaternion by four numbers. The binary tetrahedral group $2T$ consists of the eight signed unit vectors along the axes and the 16 choices of signs on $(1,1,1,1)/2$. For $2I$, add the 96 signed even permutations of $(0,1,\varphi,\varphi^{-1})/2$, where $\varphi=(1+\sqrt5)/2$. The proofs check distinctness, unit length and the square of each of the 120 quaternions.

### Summing inverse squared distances

The Riesz energy at $s=2$ adds $1/\|p-q\|^2$ once for every unordered pair. A distance shell groups the neighbours of a vertex at the same distance. The proofs count the neighbours in each shell from every vertex. Multiplying one row sum by half the number of vertices counts each pair once.

| Points | Vertices | Neighbours per shell, nearest first | Row sum | Energy |
| --- | --- | --- | --- | --- |
| Octahedron | 6 | 4, 1 | $9/4$ | $27/4$ |
| $2T$ | 24 | 8, 6, 8, 1 | $167/12$ | $167$ |
| $2I$ | 120 | 12, 20, 12, 30, 12, 20, 12, 1 | $1079/12$ | $5395$ |

For $2I$ the squared distances are $1,2,3,4$ and $(3\pm\sqrt5)/2,(5\pm\sqrt5)/2$. Each conjugate pair has 12 neighbours at each distance, paired by the Galois map $\varphi\mapsto -1/\varphi$. Their reciprocal sums are $3$ and $1$, so the coefficient of $\sqrt5$ vanishes in each row.

Because $2I$ partitions into five disjoint cosets of $2T$, the total energy splits cleanly as $5395 = 5 \cdot 167 + 4560$ across intra-coset and cross-coset pairs.
