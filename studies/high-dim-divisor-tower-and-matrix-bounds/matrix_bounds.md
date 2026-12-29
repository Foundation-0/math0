# Minor counts for Eisenstein lifts

A lift is any matrix $M$ over $\mathbb Z[\omega]$, with $\omega$ a primitive cube root of unity, reducing modulo 2 to
$$
W_k=(\alpha^{x\cdot y})_{x,y\in\{0,1\}^k},\qquad \alpha=\omega\bmod 2\in\mathbb F_4.
$$
Here $N=2^k$, the exponent uses the integer dot product, and $T_d=\sum_i\sigma_i(M)^{2/d}$ uses complex singular values. In particular $T_2$ is the nuclear norm.

**Theorem.** Every lift satisfies the following strict inequalities. The finite certificates use the same argument for all lifts, including those with arbitrarily large entries.

| Depth | Range | Result |
| --- | --- | --- |
| $2$ | $1\le k\le15$ | $T_2>N^{11/10}$ |
| $3$ | $1\le k\le10$ | $T_d>N^{1+1/(4d^2)}$ |
| $4$ | $1\le k\le8$ | Same |
| $5$ through $8$ | $1\le k\le7$ | Same |
| Every integer $d\ge9$ | $1\le k\le6$ | Same |

For example the certificate at $k=15$ gives $T_2/N>2.8935$, while the target there is $\sqrt8$. The proof also gives an asymptotic estimate below. The two proposed exponents for unbounded $k$ remain open here.

## What reduction modulo 2 forces

The reduction is invertible since the two by two seed has determinant $\alpha-1\ne0$. Every minor nonzero after reduction lifts to a nonzero Eisenstein integer. Its squared absolute value is a positive integer. In particular $\lambda_i=\sigma_i^2>0$ and $\sum_i\log\lambda_i=\log|\det M|^2\ge0$. All logs below are natural.

Let $p_j$ be the probability that a submatrix of $W_k$ on $j$ independent uniform row indices and $j$ independent uniform column indices is invertible. Sampling is with replacement. Each invertible unordered minor is counted $(j!)^2$ times. Cauchy–Binet applied to each principal minor of $M^*M$ gives, for $B>0$,

$$
\prod_i(1+\lambda_i/B)\ \ge\
Z(B)=\sum_{j=0}^{\min(12,N)}\frac{p_j}{(j!)^2}(N^2/B)^j .
$$

Any lower bounds on $p_j$ may be used. Any truncation at or below $N$ is valid. Write $L=N^{-1}\log Z(B)-\log(1+1/B)$ using the certified lower estimates.

## Counting invertible submatrices

We have $p_0=p_1=1$ and $p_2=\frac23(1-(5/8)^k)$. For two rows and columns, singularity means the dot product of the differences is zero modulo 3. Each coordinate contributes zero with probability $3/4$ and each sign with probability $1/8$. Both nontrivial Fourier coefficients are $5/8$.

For $j=3$ scale rows and columns so their first entries equal one. If the three row bits in one coordinate are $x,a,b$ and the column bits $y,c,d$, the four remaining exponents gain the outer product $(a-x,b-x)^\top(c-y,d-y)$ modulo 3. The verifier convolves the 64 equally likely steps $k$ times on 81 states and sums the masses with nonzero determinant over $\mathbb F_4$.

For larger $j$, condition on the independently sampled rows $X=(x_1,\ldots,x_j)$. Multiply each column by an independent uniform nonzero scalar. This preserves rank. In exponent coordinates a random column has law $\mu_X$ of $(x_i\cdot y+r)_{i=1}^j$ in $(\mathbb Z/3)^j$, where $y$ is uniform binary and $r$ uniform modulo 3.

Let $U$ be uniform on this group and $z_X^2=\sum_v(\mu_X(v)-U(v))^2/U(v)$. Parseval writes this as the sum of squared absolute nontrivial character expectations. The random shift kills characters whose coordinates do not sum to zero. On a given support of size $h$ the number left is $(2^h+2(-1)^h)/3$, by the roots of unity filter.

For a surviving character indexed by $l$, put $\zeta=e^{2\pi i/3}$. Averaging the squared coefficient over the rows factors across the $k$ coordinates. One factor, with $b_i$ independent fair bits, is

$$
\mathbb E_b\left|\frac{1+\zeta^{\sum l_i b_i}}{2}\right|^2
=\frac{1+\Re\prod_{i:l_i\ne0}(1+\zeta^{l_i})/2^h}{2}
\le\frac{1+2^{-h}}2 .
$$

Thus $\mathbb E z_X^2\le V$ where
$$
V=\sum_{h=2}^j\binom jh\frac{2^h+2(-1)^h}{3}
\left(\frac{1+2^{-h}}2\right)^k.
$$

A codimension $c$ linear subspace over $\mathbb F_4$ meets the nonzero-coordinate torus in at most $3^{j-c}$ points. There are $j-c$ free coordinates, each with three choices. With $a_c=3^{-c}$ the uniform mass $u$ is at most $a_c$. Cauchy–Schwarz against the centred indicator gives mass at most $u+z_X\sqrt{u(1-u)}\le a_c+z_X\sqrt{a_c(1-a_c)}$.

Expose the columns successively. The first is nonzero. Conditional on the previous columns being independent, the next must avoid their span. It follows that
$$
p_j\ge\mathbb E F(z_X)\ge F(\sqrt V),\qquad
F(z)=\prod_{c=1}^{j-1}\max\{0,1-a_c-z\sqrt{a_c(1-a_c)}\}.
$$

Each factor is nonnegative, convex and decreasing on $z\ge0$. Their product is convex since the cross terms of the second derivative are nonnegative before the first zero and the slope jumps upwards to zero there. Apply Jensen and $\mathbb E z_X\le\sqrt V$.

## Turning the determinant into a power sum

Set $y=\lambda^{1/d}$, $u=d/(B+1)$. A certificate provides positive rationals $B,a$ with $a>u$ and, for every $y>0$,
$$
H(y)=a(y-1)-(a-u)\log y-\log\frac{B+y^d}{B+1}\ge0 .
$$
Summing, using the determinant sign and the lower bound on the product, yields $T_d/N\ge 1+L/a$.

**Finite depths.** The derivative multiplied by $y(B+y^d)$ is
$$
P(y)=(ay-a+u)(B+y^d)-dy^d.
$$
Its four coefficients in descending order have signs $+,-,+,-$. The root 1 is simple with positive crossing since $H''(1)=a-d^2B/(B+1)^2>0$. The verifier supplies a point above 1 with negative $P$ and a later point with positive $P$. Descartes' rule leaves exactly three positive roots in total.

The only minima are 1 and the last root. We have $H(1)=0$. For a bracket $[l,r]$ of the last root, a lower bound there is
$$
a(l-1)-(a-u)\log r-\log((B+r^d)/(B+1)).
$$
The script bisects 40 times and checks this is positive. It then raises the rational lower bound for $T_d/N$ to power 10 or $4d^2$ and compares with $2^k$.

**All larger depths.** Put $x=\log\lambda$, $B\ge4$ and $c=(B-1)/(2(B+1)\log B)$. Then
$$
\log\frac{B+e^x}{B+1}-\frac{x}{B+1}
\le c\,d^2(e^{x/d}-1-x/d).
$$

For $x\ge0$ the [Kearns–Saul inequality](https://arxiv.org/abs/1405.4496) with probability $1/(B+1)$ bounds the left side by $cx^2/2$. The exponential series gives the result. For $x<0$ use $\log(1+t)\le t$, giving $(e^x-1-x)/(B+1)$. This suffices since $c\ge1/(B+1)$ for $B\ge4$ and the scaled remainder equals $x^2\int_0^1(1-t)e^{tx/d}\,dt$, increasing in $d$ there.

Summing yields $d^2(T_d/N-1)\ge L/c$, since $cd\ge1/(B+1)$. The target $d^2(2^{k/(4d^2)}-1)$ decreases with $d$ by the exponential series. The verifier checks the smallest required depth, 3 for $k\le5$ and 5 for $k=6$. It also uses this estimate at depth 2 for $k=1,2$ with the nuclear target.

**Rational arithmetic.** The verifier rounds lower probabilities down, and uses integer square roots rounded up for subtractions. It reduces each logarithm to powers of two and an argument $w\in[1,2]$. For $z=(w-1)/(w+1)$ it sums $2\sum_{i=0}^{21} z^{2i+1}/(2i+1)$, bounding the remaining tail by $2z^{45}/(45(1-z^2))$. The comparison uses the adverse endpoint at every step.

## A bound for growing matrices

Fix $d\ge2$ and define $C_d=\sup_{t>0}\log(1+t^d)/t$, finite and positive. With $j=\lfloor k/3\rfloor$ the argument gives, uniformly over lifts as $k\to\infty$,

$$
T_d\ \ge\ N+(2/C_d-o(1))N^{2/d}j^{1-2/d}.
$$

Indeed $V\le3^j(5/8)^k\to0$. The product $F(\sqrt V)$ stays bounded away from zero because $\prod_{c\ge1}(1-3^{-c})>0$ and $\sum_{c\ge1}3^{-c/2}<\infty$. Set $B=(N/j)^2$ and include the order $j$ term, allowing the truncation to grow. Stirling's formula gives $NL\ge2j-O(\log j)$ since $N/B=o(1)$.

To see the scalar estimate, divide $\log((B+y^d)/(B+1))-u\log y$ by $y-1-\log y$ for $y\ne1$. For $y<1$ this ratio is at most $d^2/(B+1)$ by the negative half of the remainder argument. On $1<y\le R$ Taylor's formula in $\log y$ gives at most $d^2 R^d/B$, using $y-1-\log y\ge(\log y)^2/2$.

For $y>R>1$ the numerator is at most $C_d B^{-1/d}y$. As $R\to\infty$, $y/(y-1-\log y)$ tends uniformly to 1 on that tail. First letting $B$ grow and then $R$ grow permits $a=(C_d+o(1))B^{-1/d}$. Substitution proves the estimate. It gives an additive improvement over the determinant bound $N$ and falls short of a superlinear power.

## Prior art and scope, 27 December 2026

**N0.** The [source snapshot](https://github.com/kolinhuang0427/open-conjectures/blob/be016912645635f7d19ea186541ec395bdd9c403/CONJECTURES.md) reports a determinant and Frobenius argument through $k=9$ for entry 24 and $k=4$ uniformly for entry 26. It reports first failures of that method at $8,7,6,6$ for depths $3,4,5,6$. These are source claims. No prior numerical scripts are used here.

**N1.** Searches for Eisenstein lifts, mod-2 nuclear norms, Schatten bounds and Kronecker circuits led to [Tomar v7, Theorem 4.5](https://arxiv.org/pdf/2612.00720v7#page=42). It states a circuit cost bound over fields using other preprints. This updates the snapshot's discussion of v3. A lower bound on circuit cost alone does not imply a lower bound on every complex lift.

[Ye, Proposition 10.9](https://arxiv.org/pdf/2612.05835#page=77) uses the nuclear norm to bound costs for circuits with bounded coefficients. Neither statement gives the lift ranges above. The scalar concentration inequality is established prior work. The finite ranges and minor argument are candidates for novelty relative to these sources. This search does not establish priority.
