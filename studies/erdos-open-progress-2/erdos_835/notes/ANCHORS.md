# Pair counts at a fixed anchor

The identities below are necessary conditions on a hypothetical colouring. They are exact and pointwise, so they apply to every anchor block individually, but they also pass every integrality test at every prime ([ARITHMETIC.md](ARITHMETIC.md)). This is a pointwise refinement of the [symmetrized three-block calculation](https://github.com/1337isnot1337/solved-conjectures/blob/7c2602b564c79f0c412bf220cbe8dc68d382169c/research/bounty-continuation-2026-11-21/erdos835/erdos835-cubic-feasibility-barrier.md). Assume a solution, put $p=k+1,\ N=\binom{2k}k$, and let $h_b(B)=1_{c(B)=b}-1/p$. As in [REDUCTIONS.md](REDUCTIONS.md), $k$ is even. Work in characteristic zero.

**Fixed subset theorem.** Fix an arbitrary ground subset $A$ and all eight cell sizes of the ordered Venn diagram of $A,B,C$, where $B,C$ are $k$-sets. Prescribe individual colours $b,d$ for $B,C$.

* If $|A|\ne k$, the number of such ordered pairs is independent of the choice of $A$ of this size. It is
$$M_A(1+b_{BC}e_{BC})/p^2,\quad
 M_A=\frac{|A|!(2k-|A|)!}{\prod n_i!},\quad
 e_{BC}=\frac{(-1)^{|B\setminus C|}}{\binom{k}{|B\setminus C|}},\quad b_{BC}=p\,1_{b=d}-1.$$
* If $|A|=k$, the number depends on the actual anchor only through $a=c(A)$. In the notation of [the arithmetic note](ARITHMETIC.md), it equals
$$L=\frac{M+\sum_{IJ} b_{IJ}g_{IJ}+tD}{p^2}.$$
There is no factor counting anchors in this identity.

## Pointwise constancy

Call a function on the middle layer harmonic if every extension sum above a $(k-1)$-set vanishes. This includes each $h_b$. Summing over stars gives zero sums over blocks through any subset of size below $k$. For $U$ of size above $k$, the sum over blocks contained in $U$ also vanishes by inclusion-exclusion on $U^c$.

For harmonic $f$, expand
$\sum_B f(B)(1+z)^{|A\cap B|}$
by subsets of $A$. Only size $k$ can contribute. Its coefficient is zero for $|A|\ne k$, and $f(A)$ otherwise. In particular
$$\sum_{B:\ |A\setminus B|=r} f(B)=(-1)^r\binom{k}{r} f(A)\quad (|A|=k).$$
This controls terms involving one centred indicator, since the number of choices for the other block depends only on the profile once the first block has the required intersection size.

For the product take two matrices $X,Y$ of size two with indices $0,1$. Form
$$F_A(X,Y)=\sum_{B,C} h_b(B)h_d(C)
 \prod_{v\in A}X_{1_B(v),1_C(v)}
 \prod_{v\notin A}Y_{1_B(v),1_C(v)} .$$
It is a relative invariant under simultaneous left and right multiplication of both matrices by $P,Q$, with multiplier $(\det P\det Q)^k$. Indeed, the derivative for an elementary shear in either binary index sums the centred indicator down or up one level. Each coefficient vanishes by the zero sums above. The derivative is a polynomial identity, so the polynomial is unchanged along that one-parameter shear. Diagonal changes have the stated multiplier by the cardinalities. These operations generate the invertible matrices.

This determines the polynomial from its values on pairs of diagonal matrices. On the dense open set where $X$ is invertible and $X^{-1}Y$ has distinct eigenvalues, multiply on the left by $X^{-1}$ and then conjugate to diagonal form over the complex numbers. Polynomial identities extend to all pairs. On diagonal pairs only $B=C$ contributes, and
$$h_b(B)h_d(B)=1_{b=d}\,1_{c(B)=b}
 -\frac{1_{c(B)=b}+1_{c(B)=d}}p+\frac1{p^2}.$$
The shell calculation determines all these sums from $|A|$ and, only at the middle, $c(A)$. Taking coefficients proves constancy for the product as well.

## Evaluation

Off the middle layer, average over anchors of the same size. The pair $(B,C)$ is now uniformly distributed over its distance relation. The shell formula gives the first expression by conditioning on $B$.

At the middle layer, sum over anchors of colour $a$ and divide by $N/p$. Write $y_i=p h_i$, so $1_{c(B)=i}=(1+y_i(B))/p$. Expand the three factors. The constant term sums to $NM$ before dividing by $p^3$, and the linear terms vanish. For a pair of terms the shell formula yields $g_{IJ}\sum_S y_i(S)y_j(S)=N b_{IJ}g_{IJ}$. For the triple term the discriminant argument of [the arithmetic note](ARITHMETIC.md), with three possibly different harmonic vectors in the three indices, gives
$$D\sum_S y_a(S)y_b(S)y_d(S)=N tD.$$
Indeed its open-orbit proof uses harmonicity separately in each argument and the diagonal evaluation is now the mixed product. Summing and dividing gives the displayed $L$.

## One consequence for individual exchanges

Fix two points $x,y$ and two different colours $i,j$. The number of $(k-1)$-sets $T$ avoiding them with
$c(T+x)=i,\ c(T+y)=j$ is exactly
$$\frac{\binom{2k-2}{k-1}}{k(k+1)} .$$
Take $A=\{x,y\}$ and prescribe the two opposite singletons inside $A$ and equality outside it. The two orientations have equal counts by complementing both blocks. The formula follows from the first case, since $e_{BC}=-1/k$. At $k=16$ this gives 570,285 occurrences for each pair of points and each ordered pair of different colours.

These identities are necessary conditions only. The accompanying arithmetic proof shows why denominators and free signed symmetries do not give a contradiction in the middle case.

## Refinement with one prescribed point

Suppose $|A|=k$ and a ground point $v$ is specified in advance. If
$u=(1_A(v),\beta,\gamma)$ is one of the four cells on its side, then
exactly $n_u L/k$ of the counted pairs put $v$ in that cell.
In particular the counts yield a one-design on either side of every anchor.

To prove this, assign a third matrix $Z$ to $v$ in the generating
polynomial, leaving $X,Y$ on the rest of the two sides. Diagonalize
$X,Y$ simultaneously as before, applying the same operations to $Z$
without any requirement that it become diagonal. Any surviving term has
$B,C$ agreeing away from $v$, hence also at $v$ by cardinality.
The remaining sums on the diagonal are fixed even when membership
of $v$ is prescribed. Indeed if $v\in A$, subtract the shell sums
for $A\setminus\{v\}$ from those for $A$ at the generating polynomial
level. The difference is
$$z\sum_{B\ni v} f(B)(1+z)^{|B\cap A|-1}=f(A)z^k .$$
If $v\notin A$, use the complementary anchor instead. The same calculation
controls the terms involving just one centred indicator, since counts of
possible other blocks then depend only on membership of $v$ and the
intersection size. The marked count is therefore independent of the
particular point on that side. Summing over the side gives the formula.

This stronger denominator still never excludes a prime. The factor
$n_u M/k$ is integral by marking a point in a multinomial. For a given
pair $I,J$ at distance $r$, the four pair cells have sizes
$k-r,r,r,k-r$. The quantity $g_{IJ}$ equals
$(-1)^r\binom{k}{r}$ times the product of the four binomials splitting
these cells according to the remaining bit. Multiplying the binomial in
the cell of size $m$ containing $u$ by $n_u$ gives a multiple of
$m$, and $m\binom{k}{r}/k$ is an integer for $m=r,k-r$. The case
$n_u=0$ is immediate. Finally $n_uD$ is a coefficient of
$x_u\partial_{x_u}\Delta^{k/2}$. All coefficients of
$\partial_{x_u}\Delta$ are even, so this is divisible by $k$.
Since $p^2$ is coprime to $k$, integrality of $L$ proves
$k\mid n_u L$.
