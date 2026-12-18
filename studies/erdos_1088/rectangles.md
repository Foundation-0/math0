# Counting the occupied intervals across scales

A type is a function of the row alone or of the column alone. Types cover a matrix if each entry equals at least one of them. We need a rectangle, a nonempty set of rows times a nonempty set of columns, where one type suffices.

**Theorem.** If a nonempty finite real matrix of rank at most $r\ge1$ is covered by $k\ge1$ types, there is such a rectangle retaining on each side a fraction at least

$$
2^{-2^{32}k(\sqrt{r+2}+\log_2(k+1))}.
$$

Take $r$ integral, rounding down if necessary. [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00766v1) used a rectangle theorem to halve the dimension in the distinct-distance problem. [Eibl's Theorem 4](https://github.com/friedrich-eibl/math/blob/45febcc0d7f1b361e62dc15ebd47e13b43fed078/erdos-1088/paper/Erdos1088.tex) has loss $O(k^2\sqrt r)$ in the logarithm. We use his Lemma 2 and modify the integral in his Lemma 3.

The saving comes from asking for *smaller* variance before discarding any types. Two successive restrictions then bring every surviving type into at most two of the earlier bins. We can charge the cost of all other occupied bins to types that disappear.

## A finer stopping rule

Put $R=r+2$ and $\lambda=1/(128R)$. Suppose $A$ has rank at most $R-1$, entries in $[0,2]$ and side lengths that are powers of two. If the entries lie in $b\ge1$ intervals of length at most $\lambda$, at most $2^{29}b\sqrt R$ halvings suffice to reach a singleton side or variance at most $\lambda^2$.

Here are the details. A half keeps half the rows and half the columns, so four halves partition a matrix whose side lengths are even. With $p,v$ the mean and population variance, put $\Delta=p-\min_H p(H)$ over all halves. The next lemma is Lemma 2 of [Eibl's manuscript](https://github.com/friedrich-eibl/math/blob/45febcc0d7f1b361e62dc15ebd47e13b43fed078/erdos-1088/paper/Erdos1088.tex), written with $\sigma=\sqrt v$. We reproduce its statement and a derivation so that the constants can be checked here.

**Lemma (halving).** Let $A$ have even side lengths $m,l$, mean $p$ and variance $v>0$. Suppose $\operatorname{rank}(A-pJ)\le R$, where $J$ is the all-ones matrix. Then every half $H$ satisfies

$$
-\Delta\le p(H)-p\le3\Delta,\qquad v(H)\le4v,
$$

and there is a half $H_0$ with

$$
\max_{H_0}|A_{ij}-p|\le2\sqrt{Rv},\qquad
v(H_0)\le96\pi\sqrt{Rv}\,\Delta .
$$

We apply it to matrices of rank at most $R-1$, so that $\operatorname{rank}(A-pJ)\le R$, whose sides are powers of two larger than one.

*Derivation.* Write $B=A-pJ$. The four halves of a partition have means of $B$ that sum to zero, each at least $-\Delta$, so none exceeds $3\Delta$. The four averages of $B_{ij}^2$ add to $4v$, and $v(H)$ is at most the average of $B_{ij}^2$ over $H$, so $v(H)\le4v$.

Next, $|u^\top Bw|\le24\Delta\,ml$ for all $u\in[-1,1]^m$ and $w\in[-1,1]^l$. For balanced sign vectors $u_0,w_0$ (half the entries $+1$), $u_0^\top Bw_0=\frac{ml}4(b_1-b_2-b_3+b_4)$, where $b_1,\dots,b_4$ are the means of $B$ on the four halves cut out by the signs. Since $\sum b_i=0$ and each $b_i\ge-\Delta$, we get $b_1+b_4=-(b_2+b_3)\in[-2\Delta,2\Delta]$, so $|u_0^\top Bw_0|=\frac{ml}{2}|b_1+b_4|\le\Delta\,ml$. The same computation bounds a balanced sign against the constant vector $\mathbf 1$. A zero-mean vector in $[-1,1]^m$ is a convex combination of balanced signs. At a vertex of that slice of the cube two interior coordinates could be perturbed in opposite directions, so at most one is interior, and as $m$ is even the sum of $m-1$ signs is odd and cannot be cancelled by it. Write $u=\bar u\mathbf 1+2u_0$ and $w=\bar w\mathbf 1+2w_0$ with $|\bar u|,|\bar w|\le1$ and $u_0,w_0$ of zero mean in the cube. Then $u^\top Bw$ is a combination of $\mathbf 1^\top B\mathbf 1=0$ and three terms with coefficients of total size $2+2+4=8$, each at most $\Delta\,ml$ by convexity. So $|u^\top Bw|\le8\Delta\,ml$, which is below the stated $24\Delta\,ml$; we keep the weaker value because it is the one the constants below use.

Factor $B=UV^\top$ with $U$ having $r\le R$ orthonormal columns and $V=B^\top U$. The sums of squared row norms of $U$ and of $V$ are $r\le R$ and $\lVert B\rVert_F^2=ml\,v$. Let $H_0$ keep the half of the rows with the smallest $U$-norms and the half of the columns with the smallest $V$-norms. A retained row norm of $U$ is at most $\sqrt{2R/m}$ and a retained row norm of $V$ at most $\sqrt{2mv}$. Their product is $L=2\sqrt{Rv}$, and $|B_{ij}|=|\langle U_i,V_j\rangle|\le L$ on $H_0$, which proves the first bound.

Take a standard Gaussian vector $g$ and put $u_i=\operatorname{sign}\langle U_i,g\rangle$ and $w_j=\operatorname{sign}\langle V_j,g\rangle$ on the retained rows and columns, and $0$ elsewhere. If the angle between nonzero $U_i$ and $V_j$ has cosine $t$, then $\mathbb E[u_iw_j]=\frac2\pi\arcsin t$ and $t\arcsin t\ge t^2$. Hence $\mathbb E[u_iB_{ij}w_j]=\frac2\pi|U_i||V_j|\,t\arcsin t\ge\frac{2}{\pi L}B_{ij}^2$, and the same holds trivially when a vector is zero. Some choice of $g$ makes $u^\top Bw$ at least its expectation, so

$$
24\Delta\,ml\ \ge\ \frac2{\pi L}\sum_{H_0}B_{ij}^2\ \ge\ \frac2{\pi L}\cdot\frac{ml}4\,v(H_0),
$$

as the mean of $B^2$ on $H_0$ is at least $v(H_0)$. Hence $v(H_0)\le48\pi L\Delta=96\pi\sqrt{Rv}\,\Delta$. $\square$

In what follows the first part gives mean at most $p+3\Delta$ and variance at most $4v$ for every half, and $H_0$ is the half used when $\Delta$ is small.

Close the intervals, intersect with $[0,2]$, merge overlaps and include the singleton endpoints 0 and 2. In each complementary gap $(u,w)$ put

$$
h(t)=(t-u)(w-t),\quad l(t)=\min(t-u,w-t),\quad
g(t)=\max\{\lambda,\min(\sqrt{h(t)},\sqrt R\,l(t))\}.
$$

Elsewhere take $g=\lambda$. While $v>\lambda^2$, we have $g(p)\le\sqrt v$. Indeed if $p$ is in the gap, taking expectations of $(Z-u)(Z-w)\ge0$ for a uniform entry $Z$ gives $v\ge h(p)$. Also $g$ is $\sqrt R$-Lipschitz. On any branch using $\sqrt h$, the larger endpoint distance is at most $R$ times the smaller. Differentiation bounds the absolute slope by $\sqrt R/2$ there.

On a single gap, bounding the reciprocal by the sum of the reciprocal square-root term and the truncated linear term gives

$$
\int_u^w\frac{dt}{g(t)}
\le\pi+\frac{2}{\sqrt R}\bigl(1+\ln(\sqrt R/\lambda)\bigr)<20.
$$

The first integral uses $t=u+(w-u)\sin^2 x$. For the second, integrate $1/\max(\lambda,\sqrt R\,x)$ from 0 to 1 on each side. The displayed bound decreases for $R\ge3$. Thus $F(p)=\sqrt R\int_0^p dt/g(t)\le41b\sqrt R$, since there are at most $b+1$ gaps and total covered length at most $b\lambda$.

Use $c=2^{-21}$ and potential

$$
\Phi=F(p)+(c/3)\log_2(v/\lambda^2).
$$

Set $z=cg(p)/\sqrt R$. If $\Delta\ge z$, take a minimum-mean half. Over the first $z$ of the decrease, $g\le(1+c)g(p)$, so $F$ drops by at least $c/(1+c)$. The logarithmic term grows by at most $2c/3$.

Otherwise take $H_0$. Its mean increases by at most $3z$, so $F$ increases by at most $3c/(1-3c)$ by the same Lipschitz bound. Its variance is at most $96\pi c v<2^{-12}v$.

Either step decreases $\Phi$ by at least $c/4$ if the iteration continues. The potential is nonnegative at every loop entrance and initially at most $42b\sqrt R$ since $v\le4$. Including the last step costs at most $1+168b\sqrt R/c\le2^{29}b\sqrt R$ halvings.

## Ordering, binning and discarding

A comparison of a row value with a column value costs at most one bit of logarithmic loss per side. Split at a median of the row values. If at least half the columns are at or above the median, retain these and the rows at or below it. Otherwise retain the columns strictly below and the rows at or above. This also decides comparisons of a sum of a row and a column function with zero. For functions on the same index keep the larger part. Merge sort the original list of types by such comparisons in at most $k\lceil\log_2 k\rceil$ steps. Every ordering decision persists on all subsequent rectangles.

Stop when only one type remains. At each round with at least two, let $a,b'$ be the current minimum and maximum types. If they use the same index take $Q=b'-a$. Otherwise transpose as needed so $a_i\le b'_j$ for every cell, choose $\max_i a_i\le t\le\min_j b'_j$ and compare $t-a_i$ with $b'_j-t$ as above. Take $Q$ to be the larger function on the retained rectangle. In either case keep the larger part of its index set according as $Q=0$ or $Q>0$. On the zero part one type suffices. Otherwise $Q\le b'-a\le2Q$ and $Q$ depends on just one index. Put

$$
A=(M-a)/Q,\qquad T_i=(\tau_i-a)/Q
$$

entrywise for the original matrix $M$ and surviving types $\tau_i$. The entries of $A$ and the ordered types are in $[0,2]$. Subtraction adds at most one to rank, and division scales rows or columns.

Divide $[0,2]$ into $256R$ bins of width $\lambda$, assigning shared endpoints to the lower bin. Find the bin of the first remaining type by binary search, then the last index in that bin by binary search in the ordered list. Repeat for the unassigned suffix. Each test against a boundary $u$ compares $\tau_i-a-uQ$ with zero. This is a sum of a row and a column function, so the preceding comparison rule applies. At the end each type lies throughout in one fixed bin. If $b_j$ bins are occupied in round $j$, this costs at most

$$
b_j(\lceil\log_2(256R)\rceil+\lceil\log_2(k+1)\rceil)
$$

bits per side.

Trim each side down to a power of two at cost at most one. Apply the finer stopping rule. On reaching a singleton side, keep a type matching at least a $1/k$ fraction of the other side and finish. Otherwise take one further $H_0$ if the variance is positive. The resulting entry range has width at most $4\sqrt R\,\lambda$. Discard types matching nowhere on this rectangle and return to the original matrix. Every remaining normalised type lies everywhere within $\lambda$ of that range. At every retained cell the pointwise spread of the original types has therefore contracted by a factor at most

$$
\rho=6\sqrt R\,\lambda<1,
$$

since the previous normalised spread was at least one. In particular at least one extreme type disappears.

## Counting only the bins we used

Write $k_j$ for the number of types starting round $j$, extended by zero past termination. At any cell surviving two rounds, the types surviving both have spread in round $j$ coordinates at most $2\rho^2=72R\lambda^2<\lambda$. Thus they occupied at most two of the fixed bins of round $j$. Every other occupied bin loses a type during those two rounds. Hence

$$
b_j\le2+k_j-k_{j+2},\qquad \sum_j b_j\le4k ,
$$

as there are at most $k$ rounds. This includes terminal rounds by the zero convention. The halvings cost at most $2^{31}k\sqrt R$ bits per side. The comparison bounds, at most four other bits per round and a final $\log_2 k$ cost fit within the remaining allowance, using $\log_2 R\le2\sqrt R$. This proves the theorem.
