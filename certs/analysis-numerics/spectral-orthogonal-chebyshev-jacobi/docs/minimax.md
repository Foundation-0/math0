# The unique monic minimiser

Let $n\ge 1$, $A=2^{1-n}$, $T=T_n$ and $U=U_{n-1}$.
The recurrence gives $T$ leading coefficient $2^{n-1}$, so $AT$ is monic.
The identities

$$
T'=nU,\qquad T^2+(1-x^2)U^2=1
$$

follow by substituting $x=\cos\theta$ in the recurrences. They give
$T=\cos(n\theta)$ and $U=\sin(n\theta)/\sin\theta$ on $0<\theta<\pi$.
The verifier also checks both polynomial identities coefficient by coefficient.
On $[-1,1]$ we have $|T|\le 1$, with equality precisely at the roots of
$F=(x^2-1)U$. These are $x_k=\cos(k\pi/n)$ for $0\le k\le n$, in decreasing
order, with $T(x_k)=(-1)^k$.

## Why every nonzero perturbation loses

Take any real $q\ne 0$ of degree below $n$. Interpolate $q$ at all $n+1$ roots
of $F$. Comparing coefficients of $x^n$ gives

$$
0=\sum_{k=0}^n\frac{q(x_k)}{F'(x_k)}
 =\sum_{k=0}^n\frac{(-1)^k q(x_k)}{|F'(x_k)|}.
$$

Indeed the cardinal polynomial at $x_k$ is $F(x)/((x-x_k)F'(x_k))$,
and $F$ has positive leading coefficient and exactly $k$ roots above $x_k$.
At least one summand is nonzero by the degree bound. A zero sum therefore
requires a strictly positive summand. At its index $k$,

$$
|(AT+q)(x_k)|=A+(-1)^k q(x_k)>A.
$$

This proves uniqueness even if the perturbation vanishes at several extrema.

## Checking all perturbation coefficients at once

For every $1\le n\le16$ the code checks $R F'\equiv 1\pmod F$ with
$R=T/n-xU/(2n^2)$. It then computes the trace of multiplication by
$x^jR$ in $\mathbb Q[x]/(F)$ for each $0\le j<n$. In the monomial basis,
column $i$ is the remainder of $x^{i+j}R$ modulo $F$. In coordinates given
by evaluation at the distinct roots the matrix is diagonal, so the same
trace equals

$$
\sum_{k=0}^n x_k^j R(x_k)=\sum_{k=0}^n\frac{x_k^j}{F'(x_k)}.
$$

All 136 traces vanish. Linearity gives the zero sum for every perturbation
of degree below $n$ in each checked degree.

## Finding a witness with rational arithmetic

Each degree in [the verifier](../spectral/minimax.py) has two point intervals
for the endpoints. The interior intervals isolate roots of $U$ by checking
exact zeros or strict sign changes. Together they account for all $n-1$
roots by degree. The grid spacing $1/(n^2+1)$ is less than half the smallest
gap $2\sin^2(\pi/(2n))\ge 2/n^2$. The inequality follows from concavity of
sine on $[0,\pi/2]$. The sign at each algebraic extremum also follows from
the crossing direction, since differentiating the polynomial identities yields
$F'=nT+xU$.

For any rational perturbation the solver applies interval Horner to $(-1)^k q$
and bisects all unresolved intervals together. The enclosures converge to the
point values. The strictly positive summand proved above ensures termination
even when some values are exactly zero.

```python
from spectral.minimax import witness

proof = witness(5, (1, 0, -1))  # q(x) = 1 - x^2
```

The result gives $k=2$, $x_2\in[4/13,9/26]$ and a strict excess of at least
$595/676$ over $1/16$. Each saved witness records the coefficients in
ascending order, the index, an isolating interval and the positive lower
bound. For $n\ge 2$ the first example $q=-AT_{n-2}/2$ reduces both endpoint
magnitudes to $A/2$. For $n\ge 3$ the second example leaves both unchanged.
It uses $q=x^{n-3}(1-x^2)/3^n$ unless $4$ divides $n$. In those degrees
$q=F/(3^n(2x^2-1))$ vanishes at every extremum except $\pm 1/\sqrt{2}$.
Only $k=n/4$ yields a positive signed perturbation, since at these two
roots $q(x_k)=F'(x_k)/(4 x_k 3^n)$.
