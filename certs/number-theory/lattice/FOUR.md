# How close can the classical LP get in four dimensions?

Let $L_4$ be the infimum of $f(1)/a_0$ over polynomials
$f(t)=\sum_{k=0}^d a_k U_k(t)$ of arbitrary degree with $a_0>0$, $a_k\ge0$
and $f\le0$ on $[-1,1/2]$. Here $U_k=C_k^{(1)}$ is the Chebyshev polynomial
of the second kind. The two witnesses in [gap.py](lattice_certs/gap.py) give

$$
25.55842909756 < L_4 < 25.55842909758.
$$

Both decimal endpoints are exact rationals. Every such bound rounds down to
at least 25, and one rounds down to 25. The 24 roots of $D_4$ give a lower
bound of 24 on the kissing number. Equality with 24 uses the separate result
of Oleg Musin, *The kissing number in four dimensions*, Annals of Mathematics
168 (2008), 1–32. This certificate proves the limitation of the classical
one-variable method. It does not implement Musin's argument.

## Upper witness

Write $r_1,r_2,r_3$ for the three rational values in `ROOTS`. Form the
monic polynomial

$$
p(t)=(t-1/2)\prod_{i=1}^3(t-r_i)^2
    = t^7+p_6t^6+p_5t^5+\cdots.
$$

Choose $b=-p_6$ and $c=-2-p_5-bp_6$ so that
$f(t)=p(t)(t^2+bt+c)$ has the same three leading coefficients as $U_9/512$.
This makes the $U_8$ and $U_7$ coefficients vanish. The check $4c>b^2$
proves positivity of the quadratic on the real line, hence $f\le0$ throughout
the required interval. The program converts the product into the $U$ basis
via $2tU_k=U_{k+1}+U_{k-1}$ with $U_{-1}=0$. It checks every coefficient,
including the very small positive $a_6$, and compares $f(1)/a_0$ with the
upper endpoint using $U_k(1)=k+1$.

## Lower witness, uniform in the degree

Take the positive measure
$\mu=\delta_1 + \sum_{i=1}^4 m_i\delta_{t_i}$, where
$(t_i)=(r_1,r_2,r_3,1/2)$ and $(m_i)$ are `MASSES`. The rational recurrence
verifies $\int U_k\,d\mu\ge0$ for $1\le k\le48$.

For the infinite tail, $U_k(\cos\theta)=\sin((k+1)\theta)/\sin\theta$
follows from the same recurrence. The inequality $4(1-t_i^2)\ge1$ at each
node therefore gives $|U_k(t_i)|\le2$. For $k\ge49$,

$$
\int U_k\,d\mu \ge k+1-2\sum_i m_i \ge 50-2\sum_i m_i>0.
$$

Every feasible polynomial consequently satisfies

$$
f(1)\ \ge\ \int f\,d\mu\ \ge\ a_0\left(1+\sum_i m_i\right).
$$

The first inequality uses the sign on the four nodes. The second uses the
nonnegative coefficients and moments. Checking the total mass against the
lower endpoint proves the claim for every degree. The same inequality
passes to absolutely convergent expansions with $\sum_k(k+1)a_k<\infty$.

## Independent C verification

[four.h](csrc/four.h) uses the same rational nodes with each mass rounded
down to a multiple of $10^{-18}$. It uses slightly larger $b,c$ so that
the high-degree coefficients have slack. The C verifier checks the
quadratic discriminant and expands the product. For each monomial $t^j$
it computes the integer coefficients of $(2t)^j$ in the $U$ basis and
divides by $2^j$, which divides $10^{18}$ for $j\le9$.

Every computed interval has rational endpoints with denominator $10^{18}$.
Multiplication by a fixed scalar rounds the lower endpoint down and the
upper endpoint up. The verifier uses lower endpoints for the moment and
coefficient sign tests and an upper numerator with a lower denominator
for the primal ratio. Both altered witnesses satisfy the original bracket
even with this rounding. The products in the interval routine have
magnitude at most $10^{38}<2^{127}$.

## Finding the witnesses

A finite search used the dual inequalities through degree nine on a rational
grid of spacing $1/80$, then refined the grid around the support of an
optimal basic solution in steps of a factor of ten. The interior nodes
occurred in three clusters. Combining nearby masses and rounding gave the
three candidate double roots. A small adjustment to the first root keeps
$a_6$ positive. Scaling the rounded masses by $1-20/10^{14}$ leaves room
for rounding in the low moments. Only the final rational witnesses enter
the proof. No optimization or assumption about the optimal degree is
required to check them.
