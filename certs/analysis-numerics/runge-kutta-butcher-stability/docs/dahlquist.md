# The Dahlquist barriers for linear multistep methods

For a real $k$-step formula write $\rho(\zeta)=\sum_{j=0}^k\alpha_j\zeta^j$
and $\sigma(\zeta)=\sum_{j=0}^k\beta_j\zeta^j$ with $\alpha_k>0$.
Take order $p\ge1$ and the root condition for zero stability. The roots
of $\rho$ lie in the closed unit disk and roots on the circle are simple.
Use the change of variable

$$
\zeta=\frac{1+w}{1-w},\qquad
r(w)=(1-w)^k\rho(\zeta),\qquad s(w)=(1-w)^k\sigma(\zeta).
$$

Order means $r-s\log\zeta=O(w^{p+1})$ at zero.
The map sends the right half-plane to the exterior of the disk.
These bounds concern **multistep** formulas. The [explicit RK barrier](barrier.md)
uses a different set of hypotheses.

## First barrier

Consistency gives a simple root at $\zeta=1$. The polynomial
$u(w)=r(w)/(2w)$ has degree at most $k-1$, positive constant term and
nonnegative coefficients. Indeed, each real root $\lambda$ contributes
$(1-\lambda)+(1+\lambda)w$ to $r/\alpha_k$. A conjugate pair contributes
coefficients $|1-\lambda|^2$, $2(1-|\lambda|^2)$ and $|1+\lambda|^2$.

Write $a_n=1/(2n+1)$ and define $d_n$ by

$$
\frac{2w}{\log\zeta}
=\left(\sum_{n\ge0} a_n w^{2n}\right)^{-1}
=1-\sum_{n\ge1} d_n w^{2n}.
$$

Every $d_n$ is positive. We have $d_1=1/3$ and
$d_n=a_n-\sum_{j=1}^{n-1}d_j a_{n-j}$.
For $n\ge2$ the ratios $a_n/a_{n-1}$ strictly increase, since the
cross-product difference is $(2n-1)^2-(2n+1)(2n-3)=4$.
Assuming positivity up to $n-1$, the sum in the recurrence is strictly
less than $(a_n/a_{n-1})\sum_{j=1}^{n-1}d_j a_{n-1-j}=a_n$.
Also $a_n=\sum_{j=1}^n d_j a_{n-j}>a_n\sum_{j=1}^n d_j$,
so each partial sum of the $d_j$ is below one.

The coefficients of $s$ agree with $u(w)(1-\sum d_n w^{2n})$ through
degree $p-1$. At the smallest even degree greater than $k$, that product
has a strictly negative coefficient from the positive constant of $u$
and only nonpositive contributions from the other terms. But $\deg s\le k$.
Consequently **$p\le k+1$ for odd $k$ and $p\le k+2$ for even $k$**.

If $p\ge k+1$, summing the product's coefficients through degree $k$
gives a strictly positive value, since each coefficient of $u$ multiplies
a positive partial sum of the reciprocal series at one. Hence
$s(1)=2^k\beta_k>0$. For an explicit formula $\beta_k=0$, so **$p\le k$**.

## Second barrier

Assume A-stability. On $\Re w>0$, $f=r/s$ cannot take a value $z$
with $\Re z<0$, since $\rho(\zeta)-z\sigma(\zeta)=0$ would have a root
outside the unit circle. There can be no pole, including at $w=1$,
since arbitrarily near a pole the real part takes negative values.
This also excludes explicit methods, which have $s(1)=0$ and $r(1)\ne0$.
By the open mapping theorem $\Re f>0$ there.

For real $0<y<x$, both $f(x)$ and $f(y)$ are positive. The half-plane
Schwarz–Pick inequality gives

$$
\frac{|f(x)-f(y)|}{f(x)+f(y)}\le\frac{x-y}{x+y}.
$$

This is the disk Schwarz lemma after sending $y$ and $f(y)$ to zero by
the respective maps $v\mapsto(v-a)/(v+a)$. Cross multiplication gives
$f(x)/x\le f(y)/y$. Since $s(0)=r'(0)/2\ne0$, consistency makes the
limit as $y\downarrow0$ equal to $2$. Order three or higher would give

$$
f(x)=\log\frac{1+x}{1-x}+O(x^4)=2x+\frac23 x^3+O(x^4),
$$

contradicting $f(x)\le2x$ for small positive $x$. Thus **$p\le2$**.
The trapezoidal formula satisfies $f(w)=2w$ and attains order two.

[The checker](../verify.py) verifies the ratio identity, the first 32
nonconstant reciprocal coefficients, the cubic obstruction and the
trapezoidal equality. The induction and the complex-analytic argument
above give the bounds for arbitrary $k$.

See [Dahlquist on convergence and stability](https://tidsskrift.dk/math/article/view/10454)
and [Wanner's survey of both barriers](https://cseweb.ucsd.edu/classes/wi13/cse245-b/papers/Dahlquist.pdf).
