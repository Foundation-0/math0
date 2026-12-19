# When the prime tests suffice

Let $L=L_n=\operatorname{lcm}(1,\ldots,n)$, $H_j=\sum_{i\le j}1/i$,
$m=\lfloor\sqrt n\rfloor$ and $R_n=2H_m-H_n$. Write $q_p=p^{e_p}$
for the largest power of $p$ at most $n$, $c_p=L/q_p$ and
$k_p=\lfloor n/q_p\rfloor$. In particular $k_p<p$.

**Theorem.** For every $n\ge1$ and integer $u$ with $|u|\le L R_n$,
one can write $u/L=\sum_{j\le n}\delta_j/j$, with
$\delta_j\in\{-1,0,1\}$, if and only if for every prime $p\le n$,

$$
u\in c_p\left\{\sum_{j=1}^{k_p}\frac{\epsilon_j}{j}
\ \bmod p\ \middle|\ \epsilon_j\in\{-1,0,1\}\right\}.
\tag{1}
$$

One can omit every test with $k_p\ge (1+\lceil\log_2 p\rceil)^2$.
In particular the criterion decides attainability of $1/L$ at **every**
cutoff. Indeed, $R_n\ge1/6$. To see this, extend the tail past $m$
to $(m+1)^2-1$ and partition it into the $m$ blocks starting at
$j(m+1)$, each of length $m+1$. The mass of block $j$ is at most
$1/j$. The first block has mass at most $5/6$, since
$H_{2m+1}-H_m$ decreases from $5/6$ by comparing the two new terms
with $1/(m+1)$. Thus $1/L\le R_n$ for $n\ge3$, and the two smaller
cases follow directly.

The modular construction in
[the reciprocal subset sums paper, Theorem 3](https://isitsolved.com/journal/2612.00596/a-local-to-global-criterion-for-reciprocal-subset-sums-with)
places denominators in groups by largest prime and valuation.
The issue in using a fractional part for the signed minimum is the integer
one might still owe after every modular test has passed. The freedom to
exchange $j$ for $p-j$ with a change of sign puts every odd-prime
correction high enough to reserve the small powers of two for exactly that
integer and the remaining binary digits.

## Constructing the signs

Necessity follows on multiplying by $L$ and reducing modulo $p$. Only
$q_p j$ survives, with coefficient $c_p/j$ in the field. Every such
denominator has largest prime factor $p$ because $j<p$. Also $q_p>m$,
since either $p>m$ or $q_p>n/p\ge m$. Thus all the choices for (1)
can be made at once on disjoint sets above $m$.

Take $n\ge2$, the case $n=1$ being immediate. Let $x=u/L$ and call the
sum of these initial choices $T$. Among indices at most $m$ reserve the powers of
two, including $1$. Spend the other indices in order, with the sign of
$x-T$, until reaching or crossing the target or exhausting them. Their
total available mass is $A=H_m-\sum_{2^i\le m}2^{-i}$.

Now process odd primes in decreasing order. For $p$ process
$r=p^{e_p-1},\ldots,p$ in descending powers. The current scaled
residual $g=u-L\sum\delta_j/j$ is divisible by $q_p/r$, initially
because of (1). To gain the next factor of $p$, let $d=g/(q_p/r)\bmod p$.
Skip a zero digit. Otherwise choose the largest power of two $s$ with
$rs(p-1)\le n$. Choose $j$ and a sign $\sigma$ so that

$$
(p+1)/2\le j\le p-1,\qquad \sigma c_p/(sj)\equiv d\pmod p.
$$

This works because the signed upper half runs over every nonzero
class. Subtracting $\sigma L/(rsj)$ from $g$ gives the required digit.
The denominator $t=rsj$ has largest prime $p$ and exact $p$-part $r$.
Consequently it is new and cannot disturb a completed larger odd prime.
It exceeds $n/4$ by maximality of $s$, hence exceeds $m$ for $n\ge12$
(using $m=3$ for $12\le n\le15$). For $9\le n\le11$ the only possible
repair is $6$, and below $9$ there are none.

After these steps the rational residual $D=g/L$ has denominator dividing
$2^{e_2-1}$ since the first digit at two has been fixed and every repair
denominator is distinct from $q_2$. To finish, we need $|D|<2$.

* If $|x-T|\ge A$, all the small nonbinary terms were used towards the
  target. The initial terms and subsequent repairs together use at most
  $H_n-H_m$ in absolute mass, by disjointness. Hence
  $|D|\le R_n+H_n-H_m-A=H_m-A<2$.
* Otherwise the error just after crossing is at most $1/3$, the largest
  available step. At most one repair was used per distinct odd prime
  power $r\le n/3$, each with mass less than $4/n$. Even counting all
  integers through $n/3$ gives $|D|\le1/3+4/3<2$.

Write $2^{e_2-1}|D|$ in binary. With the common sign of $D$ this uses
a subset of $1,1/2,\ldots,1/2^{e_2-1}$. None of these terms has been
used, so the representation is exact.

## Removing the long tests

For $y\ge2$, every $v/L_y$ with $|v|\le L_y/2$ can be represented by
signed reciprocals of distinct divisors of $L_y$ at most $y^2$.
Repeat the odd-prime construction with **all** digits, including $r=q_p$,
and now choose $s$ maximal with $s(p-1)\le y$. Since $sj\le y$ and
$p\nmid sj$, the denominator $rsj$ divides $L_y$. It exceeds $ry/4$.
All the $r$ are distinct odd integers in $[3,y]$, so their total
correction mass is at most $(4/y)(y/2)(1/3)=2/3$. The dyadic residual
has magnitude at most $1/2+2/3<2$ and all binary terms through $q_2$
are available.

For the lcm estimate compare the
[Legendre valuation calculation](https://github.com/Foundation-0/math0/pull/119)
and the [odd-index Nair bound](https://github.com/Foundation-0/bi0/pull/6).
Here we need both parities. For every $0\le i<y$, the integer $y\binom{y-1}{i}$ divides $L_y$. Indeed the
factorial formula gives, for each prime power $d=p^a$, the contribution

$$
\lfloor y/d\rfloor-\lfloor i/d\rfloor-\lfloor(y-1-i)/d\rfloor
\in\{0,1\}
$$

to the valuation, zero for $d>y$. The maximum is at least the average
of these $y$ integers, namely $2^{y-1}$. Take
$y=1+\lceil\log_2 p\rceil$. When $k_p\ge y^2$, we have $y<p$ and
$L_y\ge p$. For any desired field element $a$, choose the centred
representative $v$ of $aL_y\bmod p$. The construction represents
$v/L_y$ within the allowed index range and hence gives $a$ modulo $p$.

## What the large primes still require

For $n/2<p\le n$, (1) at $u=1$ requires $L/p\equiv\pm1\bmod p$.
The signs may differ from prime to prime. For $n/3<p\le n/2$ with
$p>2$ and $p^2>n$, the coefficient of $L/(2p)$ ranges over
$-3,\ldots,3$. The prime powers in (1) take care of every boundary.

There is also a global way to read the same constraint. For $2\le K\le
\sqrt n$ let $B$ be the product of primes above $n/K$ through $n$,
$A=L/B$ and $F=L_{K-1}$. Group all terms whose denominators contain
one of these primes into $Y$. The others give $u_0/A$, and $v=FBY$
is integral because the cofactors are below $K$. A representation of
$1/L$ gives

$$
F u_0 B+vA=F.
$$

Thus $v\equiv FA^{-1}\pmod B$. For $B>1$ we have $A>F$
(the maximal power of two exceeds $K-1$ and stays in $A$ for $n\ge4$),
so $u_0\ne0$. If $F H_{K-1}\sum_{p\mid B}1/p<1/2$, then
$|v|<B/2$ and the centred representative is unique. This alone gives no
contradiction. Even a prime in every short interval gives no control of
the corresponding unit $L/p$ modulo that prime.

For $u=1$, a cutoff is exceptional **exactly when** all the unremoved
tests (1) pass. To prove eventual strictness it remains to show that at
least one fails at every sufficiently large cutoff. One further finite
equality would disprove the stronger threshold $5$ but would still be
consistent with eventual strictness.
