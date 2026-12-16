# Krzyż envelopes over the rationals

How much of the exponential series do we need to bound a single atom? The answer depends on how much of the bound we want to retain. Already at order two, four terms beyond the constant suffice for the unit bound, but at $t=3$ the ratio with that truncation is $4697191/4716000$, well above $84/100$.

Write
$$
A_n(t)=\sum_{j=1}^n \binom{n-1}{j-1}\frac{(-2t)^j}{j!},
\qquad T_m(t)=\sum_{j=0}^m\frac{t^j}{j!},
\qquad E=T_{10}(1)+\frac{1}{10\cdot10!}=\frac{4697191}{1728000}.
$$

For every positive rational $t$, both signs of $2rT_m(t)\pm E A_n(t)$ are strictly positive at $(m,r)=(M,1)$ and at $(K,\rho)$.

| Order | Minimum $M$ | Failure at $M-1$ | $\rho$ | Failure of $\rho$ at $M$ | Sufficient $K$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 3 | 84/100 | 3 | 11 |
| 3 | 6 | 5 | 76/100 | 4 | 10 |
| 4 | 8 | 7 | 69/100 | 6 | 16 |
| 5 | 9 | 8 | 65/100 | 7 | 16 |
| 6 | 11 | 10 | 62/100 | 9 | 17 |

The failure columns give $t$. Since every additional Taylor term is positive there, each witness at $M-1$ rules out all smaller degrees. The decreasing numbers in the fourth column are upper bounds. Their order alone says nothing about the order of the actual maxima.

## How the certificates work

The [proof](lean/KrzyzSchurLaguerreEnvelope.lean) stores $n!A_n$ and $m!T_m$ as homogeneous coefficient rows in increasing powers of the numerator. For $t=p/q$ the common multiplier in the positivity check is $100\,m!\,1728000\,q^m$. Each split substitutes $(x,x+y)$ or $(x+y,y)$ for $(p,q)$. Comparing the coordinates proves these two cones cover the parent, including their common ray. All coefficients at each leaf are positive. The rightmost cone gives the shifted tail.

The [verifier](verify_krzyz_schur_laguerre.py) independently expands the two linear forms at the endpoints of each interval by the binomial theorem. Running it with the standard library regenerates the [certificate](KRZYZ_SCHUR_LAGUERRE_CERT.json) and checks the rows and subdivision trees against the proof. Its finite Schur grid is a cross-check.

## Scope

For real Schur parameters represented over a common positive denominator, the determinant identities through size four include the precise vanishing conditions. At order two the sharp envelope changes from $2t$ to $2t(t-1)$ at $t=2$. The proof also gives the symmetric order-three values, the one-atom recurrence through order eight and the rational sign bracket for the larger root of $t^2-3t+1$.

The universal Taylor estimates concern the one-atom family. The formal statements stop at integer identities and inequalities after clearing denominators. A proof of the general Krzyż conjecture would still have to control arbitrary complex Schur data and make the analytic passage to the exponential.
