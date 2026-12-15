# The Cholesky factorisation of the GCD covariance

**Ahraz Arifuddin**

Fixing any one coefficient at $1$ leaves more than $1/48$ of variance, however many other coefficients we introduce and however we choose them. If we distribute the same unit of squared norm over sufficiently many coefficients we can make the variance arbitrarily small.

The distinction arises for the complete-period covariance

$$
K_{ij}=\frac{\gcd(i,j)^2-1}{12ij},\qquad 2\le i,j\le N.
$$

Why start at $2$? The first row and column vanish identically. What surprised me was how much more we could subtract once we had removed them. Replacing $1$ by $2$ in the numerator leaves the matrix strictly positive definite for every $N\ge2$.

## Removing the first divisor

Write $G_{ij}=\gcd(i,j)^2-1$, $S=\operatorname{diag}(i)$ and $L_{id}=[d\mid i]$ on the same index set. The second Jordan totient is

$$
J_2(d)=\sum_{e\mid d}\mu(d/e)e^2
=d^2\prod_{p\mid d}(1-p^{-2}).
$$

Summing over the divisors of the gcd recovers its square by Möbius inversion. The contribution of $d=1$ is precisely the constant we subtracted, so with $D=\operatorname{diag}(J_2(d))$ we have

$$
G_{ij}=\sum_{\substack{d\ge2\\d\mid i,\ d\mid j}}J_2(d),
\qquad G=LDL^\top,\qquad K=\frac1{12}S^{-1}GS^{-1}.
$$

The inverse $M=L^{-1}$ survives the truncation unchanged. Indeed, for $i\mid d$ every intermediate divisor $i\mid e\mid d$ already lies between $2$ and $N$, so the sum of $\mu(e/i)$ over this interval is still $[d=i]$. Hence

$$
M_{di}=[i\mid d]\mu(d/i),\qquad P=K^{-1}=12SM^\top D^{-1}MS,
$$

where the entry is zero unless $i\mid d$. Since $L$ is unit lower triangular and each $J_2(d)$ is positive, both forms are positive definite and

$$
\det G=\prod_{d=2}^N J_2(d),\qquad
\det K=\frac{\det G}{12^{N-1}(N!)^2}.
$$

## Fixing one coordinate

For $2\le r\le N$, Cauchy–Schwarz in the inner product induced by $K$ gives $x_r^2\le P_{rr}\,x^\top Kx$, with equality at $x=Pe_r/P_{rr}$. The Schur complement obtained by eliminating every other coordinate is therefore

$$
m_N(r)=\min_{x_r=1}x^\top Kx
=\frac1{P_{rr}}
=\left(12r^2\sum_{k\le N/r}\frac{\mu(k)^2}{J_2(kr)}\right)^{-1}.
$$

An additional coefficient lowers the minimum precisely when its index is $kr$ with $k$ squarefree. For such $k$, each prime $p\mid k$ multiplies $J_2(r)$ by $p^2$ if it already divides $r$, and by $p^2-1$ otherwise. Consequently

$$
r^2\sum_{k\ge1}\frac{\mu(k)^2}{J_2(kr)}
=\frac{r^2}{J_2(r)}
\prod_{p\mid r}(1+p^{-2})
\prod_{p\nmid r}\left(1+\frac1{p^2-1}\right)
=\zeta(2)\prod_{p\mid r}(1+p^{-2}).
$$

The product over the primes dividing $r$ is at most $\zeta(2)<2$, giving the uniform bound

$$
m_N(r)\downarrow m_\infty(r)
=\left(12\zeta(2)\prod_{p\mid r}(1+p^{-2})\right)^{-1}>\frac1{48}.
$$

For a rational enclosure, $J_2(d)/d^2\ge\prod_{j=2}^d(1-j^{-2})=(d+1)/(2d)$. The omitted sum of $\mu(k)^2/J_2(kr)$ after $h=\lfloor N/r\rfloor$ is thus positive and less than $2/(r^2h)$.

## Allowing every coordinate to vary

Let $q$ be the product of the first $t$ odd primes, take $N=2q$ and set $x_{2d}=\mu(d)$ for $d\mid q$, with all other entries zero. Then $\|x\|^2=2^t$. In $\gcd(i,j)^2/(ij)$ each prime contributes $1$ when the divisors agree on its inclusion and $1/p$ when they disagree. The opposite signs in the latter case give a factor $1-1/p$ after normalisation.

Writing $A_t=\prod_{p\mid q}(1-1/p)$, the subtracted square is $(\sum_i x_i/i)^2=A_t^2/4$. Hence

$$
0<\frac{x^\top Kx}{\|x\|^2}
=\frac1{12}\left(A_t-\frac{A_t^2}{4\cdot2^t}\right)
<\frac1{12}\prod_{p\mid q}(1-1/p)\longrightarrow0.
$$

Expanding $1/A_t$ already accounts for every odd reciprocal through the largest prime dividing $q$. Their sum diverges. There can therefore be no uniform lower bound above zero for the least eigenvalue.

## How much can we subtract?

For $G_c=(\gcd(i,j)^2-c)_{ij}=G-(c-1)\mathbf1\mathbf1^\top$, the missing divisor reappears in the identity $(M\mathbf1)_d=-\mu(d)$. It follows that

$$
T_N=\mathbf1^\top G^{-1}\mathbf1=\sum_{d=2}^N\frac{\mu(d)^2}{J_2(d)},
\qquad \frac{\det G_c}{\det G}=1-(c-1)T_N.
$$

Cauchy–Schwarz gives $(\mathbf1^\top x)^2\le T_N x^\top Gx$, with equality precisely along $G^{-1}\mathbf1$. This direction spans the kernel at the threshold and has negative energy above it. The same Euler product as before, now with $r=1$ and the initial term removed, gives $T_N\uparrow\zeta(2)-1$. Thus the threshold for strict positive definiteness is

$$
c_*(N)=1+\frac{1}{\displaystyle\sum_{d=2}^N\mu(d)^2/J_2(d)}
\downarrow\frac{\pi^2}{\pi^2-6}>2.
$$

The downward steps occur only at squarefree indices. In particular $c=2$ works on every truncated block, whereas retaining index $1$ would give a negative diagonal entry for any $c>1$.

## Scope of verification

**Lean 4.36.0** uses only `Init`. The 18 theorems include signed Cauchy–Schwarz and positivity for integer sums of squares under the stated triangularity and weight hypotheses. The arithmetic instances check $LM=I$ and the Gram identity at $N=10$, both determinants after clearing denominators for $2\le N\le6$, the dual coordinate at $(N,r)=(6,2)$ and a negative direction at $(N,c)=(3,4)$. Each theorem prints an empty axiom dependency list.

**Python 3.10 or later** compares direct elimination over $\mathbb Q$ with the divisor formulae for $2\le N\le20$, including attainment of every coordinate minimum. It checks the rank-one threshold through $12$, the Jordan product and eight coordinate sequences through $4096$, and six Rayleigh quotients against their product bounds. The script regenerates [the exact certificate](GCD_COVARIANCE_CHOLESKY_CERT.json).

The general divisor identities and analytic limits are derived above. The finite computations establish the indicated instances only.

```sh
(cd lean && lake build && lake env lean GcdCovarianceCholesky.lean && lake env leanchecker --fresh GcdCovarianceCholesky)
python3 -I -B verify_gcd_covariance_cholesky.py
python3 -I -O -B verify_gcd_covariance_cholesky.py
python3 -I -B -W error verify_gcd_covariance_cholesky.py
```
