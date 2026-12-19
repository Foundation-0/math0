# Runge interpolation on two rational grids

For $f(x)=1/(1+25x^2)$ write $p$ for the degree-at-most-$n$
Lagrange interpolant and $E(x)=|p(x)-f(x)|$. The table gives rounded
values at two probes. Reflection gives the same errors at the negative
probes. [The verifier](../spectral/runge.py) uses rational arithmetic
for the nodes, coefficients, point values and comparisons.

| Degree | Equispaced, 19/20 | Clustered, 19/20 | Equispaced, 24/25 | Clustered, 24/25 |
|---:|---:|---:|---:|---:|
| 4 | 0.201985 | 0.061750 | 0.167318 | 0.052168 |
| 6 | 0.444534 | 0.042539 | 0.381678 | 0.039077 |
| 8 | 0.934108 | 0.009762 | 0.835837 | 0.012991 |
| 10 | 1.881191 | 0.008147 | 1.762788 | 0.012676 |
| 12 | 3.656710 | 0.006647 | 3.605274 | 0.003345 |
| 14 | 6.899928 | 0.004776 | 7.192008 | 0.003067 |
| 16 | 12.686770 | 0.002653 | 14.051542 | 0.002632 |

Degree 14 crosses 7 at $24/25$, one hundredth past $19/20$.
Degree 16 shows the crossing at $19/20$ itself.
The strict decrease below $1/10$ concerns the clustered columns at
these probes and degrees. For instance, the degree-4 clustered grid
gives $E(1/4)=42740625/95240704>2/5$.

## The error product and an unbounded subsequence

Write $n=2m$ and take nodes $0,\pm t_1,\ldots,\pm t_m$ with $t_j>0$.
Uniqueness makes $p$ even. Thus $(1+25x^2)p(x)-1$ is a constant times
$x^2\prod_j(x^2-t_j^2)$, by degree and the double zero at the origin.
Substitution of $x^2=-1/25$ determines the constant and gives

$$
E(x)=\frac{25x^2}{1+25x^2}\prod_{j=1}^m
 \frac{|x^2-t_j^2|}{t_j^2+1/25}.
$$

At each probe the verifier compares this formula with Horner evaluation
of the interpolant and checks the direct cardinal sum independently.

For the equispaced grid $t_j=j/m$, take $x=19/20$ and $n=40k+20$.
Then $mx$ is a half-integer. Write $a=1/5$. The logarithm of the
product above is bounded below by $mI+\tfrac12\log(1-x)-\log 26$, where

$$
\begin{aligned}
I &= \int_0^1 \log\frac{|x^2-t^2|}{a^2+t^2}\,dt \\
  &= (1-x)\log(1-x)+(1+x)\log(1+x)
     -\log(1+a^2)-2a\arctan(1/a)>0 .
\end{aligned}
$$

To see the bound, use right sums for the increasing functions
$\log(x+t)$ and $\log(a^2+t^2)$. The latter sum exceeds $m$ times
its integral by at most its endpoint difference $\log 26$.
For $\log|x-t|$, centre each cell of width $1/m$ at $j/m$.
The singularity lies on a cell boundary, so concavity on each open
cell bounds its average by the midpoint value. The cells omit a
half-cell with negative integrand near zero and add a half-cell past
one with integrand at least $\log(1-x)$. This gives the claimed bound.
Positivity follows from $\log 20<4$, $\log(39/20)>38/59$
(by integrating the convex function $1/t$ with the midpoint bound),
$\log(26/25)<1/25$ and $\arctan 5<2$.

Hence the error grows at least exponentially along this subsequence.
For $n$ divisible by 40 the probe is itself a node and the error is zero.

## Finite bounds on the Lebesgue constant

Let $\ell_j$ be the cardinal polynomials,
$\Lambda(x)=\sum_j|\ell_j(x)|$ and $L_n=\max_{[-1,1]}\Lambda$.
Each record includes $\Lambda$ at the probes and a rigorous bracket for
$L_n$. The lower bound uses samples. To prove the upper bound, split
every gap into halves. On each half $[b,c]$, write $x=(1-u)b+uc$.
Each node $z$ lies outside the open half-gap, so

$$
|x-z|=(1-u)|b-z|+u|c-z|.
$$

Expanding each absolute cardinal product and summing yields
$\sum_{r=0}^n A_r(1-u)^{n-r}u^r$. Dividing each $A_r$ by
$\binom nr$ gives the Bernstein coefficients. Their maximum bounds
the polynomial since the Bernstein basis is nonnegative and sums to
one. The verifier checks each expansion at its midpoint. All seven
clustered upper bounds are below 3 and below the corresponding
equispaced lower bounds.

## Why the growth rates differ

**Equispaced.** Rescale to nodes $0,1,\ldots,n$. At $s=1/2$,

$$
|\ell_j(s)|=\binom nj\frac{\prod_{i=0}^n|s-i|}{n!\,|s-j|}
\ge \frac{\binom nj}{4n^2}.
$$

Indeed the first two distances are $1/2$ and the remaining product is
at least $(n-1)!$. For $s\in[r,r+1]$, $0\le r<n$, the numerator
product with one factor omitted is at most $(r+1)!(n-r)!$ by bounding
each distance on either side by its largest value on the interval.
Summation gives $2^n/(4n^2)\le L_n\le n2^n$.

**Clustered.** For even $n\ge4$, round $c_j=\cos(j\pi/n)$ to the nearest
multiple of $1/d$, with ties away from zero, where

$$
d=1+\max(n+20,\lceil n^2/6\rceil).
$$

The linear term selects a mesh giving the finite pointwise witnesses.
The quadratic term preserves separation for larger degrees. The code
locates the interior extrema by signs of $U_{n-1}$ at half-mesh
boundaries, after clearing denominators. No floating-point cosine is
needed.

First consider the unrounded nodes. Write $\theta_j=j\pi/n$.
Differentiating $(1-x^2)U_{n-1}(x)=\sin\theta\sin(n\theta)$ at
$x=\cos\theta_j$ (using endpoint limits) gives

$$
|\ell_j(\cos\theta)| =
 \frac{w_j\sin\theta\,|\sin(n\theta)|}{n|\cos\theta-\cos\theta_j|},
\qquad w_0=w_n=1/2,\quad w_j=1\ \text{otherwise}.
$$

Concavity gives $2\sin((\theta+\theta_j)/2)\ge\sin\theta$.
The cosine difference formula and
$\sin(|\theta-\theta_j|/2)\ge|\theta-\theta_j|/\pi$
therefore bound each term by
$\pi\min(1,1/(n|\theta-\theta_j|))$, interpreted by continuity
at a node. The sum is $O(\log n)$ by the harmonic series.
At $\theta=(m-1/2)\pi/n$, the interior terms are at least
$1/(2\pi|m-1/2-j|)$ since cosine is 1-Lipschitz and
$\sin\theta\ge1/2$. This gives the matching lower order.

Finally let $F$ interpolate the map from exact to rounded nodes linearly
on each gap. Then $|F(t)-t|\le1/(2d)$. The cosine difference formula
gives $|c_i-c_j|\ge 2|i-j|^2/n^2$. Adjacent interior gaps are at least
$6/n^2$ by the same formula, since
$\min(i+j,2n-i-j)\ge3$ there. Each endpoint gap is at least $4/n^2$
by the chord bound for sine on $[0,\pi/4]$. Thus the rounded nodes are
distinct. A gap of length $h$ rounds to at least
$\max(1/d,h-1/d)$ and at most $h+1/d$, so all slopes lie in $[1/2,5/2]$.

For any $t\ne c_j$ put $R_j(t)=(F(t)-F(c_j))/(t-c_j)$. The slope bounds
give $|\log R_j(t)|\le \log(5/2)$ and the mean value theorem gives
$|\log R_j(t)|\le 2/(d|t-c_j|)$. For $t$ in a node gap, a node $r$
indices beyond the nearer gap boundary on its side lies at least
$2r^2/n^2$ away. Summing the second bound for $r\ge1$ and the first for
the two boundaries gives a constant independent of $n$, since
$\sum_{r\ge1}r^{-2}$ converges. This also holds at nodes if the
undefined term is omitted. Each absolute cardinal product changes
by $\prod_{j\ne i}R_j(t)/R_j(c_i)$, bounded above and below by
positive constants independent of $n$. At nodes both bases agree.
Since $F$ is onto, the rounded grid retains $L_n=\Theta(\log n)$.

This implies uniform convergence for the Runge function. Truncate
$\frac1{26}\sum_{k\ge0}(25(1-x^2)/26)^k$ after $k=m$ to obtain a
polynomial reproduced by interpolation. The remainder has norm at
most $(25/26)^{m+1}$. Its interpolant has norm at most $L_n$ times
that, giving $\|p-f\|_\infty\le(1+L_n)(25/26)^{m+1}$.
