# How often can the scaled minimum be small?

Let $M(n)$ be the least positive absolute signed sum in [problem 317](https://www.erdosproblems.com/317),
and $B(n)=L_nM(n)$. Define $E_\alpha=\{n:B(n)\le\exp(\alpha n)\}$.

**Theorem.** For $0<\alpha\le1/8$ the upper natural density of $E_\alpha$
is at most $6\alpha$. For $1/8\le\alpha<233/1830$ it is at most

$$
1-(1-\alpha)\left[\frac27-
\frac{70(8\alpha-1)}{7(23/6-25\alpha)}\right]<1.
$$

In particular, at $\alpha=1/8$ at least a quarter of the cutoffs in the
lower-density sense have $B(n)>\exp(n/8)$. These are bounds on frequency.
They allow infinitely many isolated equalities $B(n)=1$.

[The earlier density argument](https://isitsolved.com/journal/2612.00600/a-density-one-lower-bound-for-signed-sums-of-reciprocals)
compares two cutoffs and gives $\min(1,6\alpha/(1-8\alpha))$ below $1/8$.
A small value available at one cutoff remains available at every later
cutoff by appending zeros. So we can follow that rational value for as
long as it stays minimal, and charge the length of that period to the
drop in the minimum. Five distinct minima will control the accumulated
error, even at the endpoint where comparing two alone loses separation.

## Comparing distinct rational values

Put $s=1-\alpha$. If $E_\alpha$ is finite we are done. Otherwise enumerate
the distinct values of $-\log M(n)$ attained on $E_\alpha$ in increasing
order as $y_1,y_2,\ldots$, and write $m_i$ for the first qualifying cutoff
of level $y_i$. The minimum is nonincreasing, and the prime number theorem
in the forms $\log L_n=n+o(n)$ and $\vartheta(n)=n+o(n)$ gives, at every
qualifying cutoff of that level,

$$
y_i-o(y_i)\le n\le y_i/s+o(y_i).
\tag{1}
$$

Indeed $1\le B(n)\le\exp(\alpha n)$, so $y_i$ is comparable to $n$ and
tends to infinity. Each level therefore contains only finitely many such
cutoffs. All errors in (1) are uniform over that level.

At $m=m_i$ let $x_j=L_m\exp(-y_{i-j})$ for $0\le j<r$, with $i\ge r$.
These are strictly increasing positive integers, each a scaled signed sum
at $m$. Consider the nonzero integer

$$
V_r=\prod_j x_j\prod_{j<k}(x_k^2-x_j^2).
$$

Bounding each difference by its larger square gives

$$
\log V_r\le r^2\log L_m-\sum_{j=0}^{r-1}(2j+1)y_{i-j}.
\tag{2}
$$

For $m/2<p\le m$ the residues lie in zero and one pair of opposite
classes. Thus $p\mid V_2$, and (2) gives

$$
m_i\ge (6y_{i-1}+2y_i)/7-o(y_i).
\tag{3}
$$

For $r=5$, suppose $h$ entries vanish modulo $p$. Their contribution,
including their mutual differences of squares, is at least
$h+2\binom h2=h^2$ powers of $p$. For each nonzero class up to sign of
occupancy $a$, its internal pairs supply at least $\binom a2$ more.
In the upper prime interval the minimum of $h^2+\binom{5-h}2$ is $7$.
For $m/3<p\le m/2$ and $m>9$ the only multiples are $p,2p$, giving
the three possible nonzero classes up to sign of
$(L_m/(2p))\cdot\{1,2,3\}$. With three slots the minimum becomes $2$,
attained at occupancies $(2,2,1)$ with $h=0$. Hence

$$
\log V_5\ge(7/2+2/6)m+o(m)=(23/6)m+o(m).
$$

Combining (1) and (2) yields, with $C=23/6-25\alpha>0$,

$$
(C/s)y_i\le
\sum_{j=1}^4(2j+1)(y_i-y_{i-j})+o(y_i).
$$

Sum from $5$ through $N$. Each unweighted difference telescopes to at most
$j y_N$ since $M(n)\le1$. The coefficients give
$\sum_{j=1}^4j(2j+1)=70$. For any fixed $\eta>0$, the errors beyond
some fixed index are bounded by $\eta\sum_{i\le N}y_i$. Absorb them on the
left and then let $\eta$ tend to zero. This proves

$$
\sum_{i\le N}y_i\le(70s/C+o(1))y_N.
\tag{4}
$$

In particular $N=o(y_N)$ by $y_i\to\infty$, and summing $o(y_i)$ errors
costs $o(y_N)$.

## Counting the cutoffs

It suffices to take $X\to\infty$ along qualifying integers, since the
proportion decreases between them. Write $N$ for the level of $X$.

For $\alpha\le1/8$, (1) and (3) bound the count on a level, up to
$o(y_i)$ and rounding, by

$$
z/s-\max\{z,(6y+2z)/7\}\le (6\alpha/s)(z-y),
\qquad z=y_i,\quad y=y_{i-1}.
$$

For $y/z\le5/6$ this follows by $z-y\ge z/6$. On $[5/6,1]$ both
sides are affine after division by $z$, agree at $5/6$ and the left
side at $1$ is $1/s-8/7\le0$. At the last level the upper endpoint
can be taken to be $X$ itself. Summing, with the first level costing
a constant, gives

$$
|E_\alpha\cap[1,X]|\le 6\alpha y_N/s-(y_N/s-X)+o(X)
\le 6\alpha X+o(X)
$$

by $y_N\ge sX-o(X)$.

For $\alpha\ge1/8$, count the disjoint gaps between the last qualifying
cutoff of each level and the first of the next. Each gap contributes at
least

$$
(2/7)(y_i-y_{i-1})-(1/s-8/7)y_{i-1}-o(y_i)-1
$$

by (1) and (3). The coefficient $1/s-8/7$ is nonnegative. Using (4)
and dividing by $X$ gives a lower bound on the missing proportion of
$s[2/7-70(8\alpha-1)/(7C)]+o(1)$, as claimed. The bracket is positive
exactly when $2C>70(8\alpha-1)$ in this range.
