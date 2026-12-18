# Prime powers in a putative representation of 4

Let $k\ge3$, $n\ge0$, $D=m-n\ge k$, and suppose
$$
F(m)=4F(n),\qquad F(t)=\prod_{i=1}^k(t+i).
$$
Write $Y=n+k$ (in this note only; elsewhere $Y=2n+k+1$), $L=\operatorname{lcm}(1,\dots,k-1)$,
$b_i=\binom{k-1}{i-1}$, and $B=\max_i b_i$.
For a prime $p$, put $\ell=v_p(L)$, $T=p^\ell$,
$c=v_p(4)$, and $s=v_p(3)$.
All congruences of rationals below are in the localization at $p$, so denominators prime to $p$ are invertible.

We use
$$
Y>\frac D{4^{1/k}-1}>\frac{5D}{3},
 \quad n+1>\frac{2D}{3},
 \quad n+1>\frac{2Y}{5},
 \quad n+1<\frac{Dk}{\log 4}.
$$
Indeed the geometric mean of the factors $1+D/(n+i)$ is strictly between the extremes, $(8/5)^3>4$, and $e^t-1>t$ for $t>0$. The middle bounds use $k\le D$. In particular $1<(m+i)/(n+j)<4$ for all indices.

## The gap

For every exact prime power $P=p^r\parallel D$, $r\ge1$, we have
$$
\boxed{P^2<3 k D\,p^{s-c} T\le9k(k-1)D.}
$$
Thus a prime power gap is below $9k(k-1)$. If its prime exceeds $k$, the gap must be prime and below $3k$, since $(k+1)^2>3k$.

For $P\le p^s T$ the first bound follows from $p^{s+c}T\le4(k-1)<3kD$. Otherwise some $z=n+i$ has $v_p(z)\ge r-s$, since if all valuations were smaller then every factor $1+D/(n+j)$ would be 1 modulo $p^{s+1}$, contrary to $v_p(4-1)=s$. This index is unique because $r-s>\ell$ and the indices differ by at most $k-1$. For every other index the valuation equals $v_p(j-i)\le\ell$. The product $R$ of the other factors is therefore 1 modulo $p^{r-\ell}$. Now
$$
3z-D=4z(1-1/R),\qquad v_p(3z-D)\ge c+2r-s-\ell .
$$
The size estimates give $0<3z-D<3Dk/\log4+2D<3kD$, using $\log 4>4/3$ and $k\ge3$. The logarithm bound follows by integrating the strict tangent-line lower bound for $1/x$ at $3/2$ over $[1,2]$ and doubling. This proves the claim.

## Divisibility at pairs of factors

For $u=m+i,\ v=n+j,\ g=\gcd(u,v)$, set
$$
Q=b_j u-(-1)^{j-i}4 b_i v,\qquad h=\gcd(b_j,4 b_i).
$$
Then $g^2\mid L Q/h$. Indeed define
$$
R_i(u)=\prod_{a\ne i,\ 1\le a\le k}\left(1+\frac{u}{a-i}\right).
$$
The equation becomes $b_j u R_i(u)=(-1)^{j-i}4b_i v R_j(v)$. For $e=v_p(g)>\ell$, both products are 1 modulo $p^{e-\ell}$, so after division by $h$ the difference $Q/h$ vanishes modulo $p^{2e-\ell}$. If $e\le\ell$, use $g\mid Q/h$.

For odd $k$ and $i=j=(k+1)/2$, pairing opposite indices improves this to
$$
g^3\mid \operatorname{lcm}(1,\dots,(k-1)/2)^2 (u-4v).
$$
The paired factors are $1-u^2/a^2$ for $1\le a\le(k-1)/2$, and similarly for $v$. This doubles the exponent of approximation in the preceding argument using the shorter lcm.

Even when $Q=0$, there is a bound
$$
g\le 5(k-1)L^2 B .
$$
Write $u=ag,v=bg$ in lowest ratio. Then $1<a/b=4b_i/b_j<4$, so $b_i<b_j$, $a\le4B$, $b\le B$. With $H_t=\sum_{r=1}^t 1/r$ and $H_0=0$, define $A_i=H_{k-i}-H_{i-1}$. By symmetry and strict monotonicity toward the center, $b_i<b_j$ implies $|A_i|>|A_j|$. Thus $C=a A_i-b A_j\ne0$. As $R_i(ag)=R_j(bg)$, expansion to first order gives $g C\equiv0\pmod{p^{2(e-\ell)}}$ whenever $e>\ell$. Hence $g\mid L^2 C$, also valid at $e\le\ell$ as $LC$ is integral. Taking absolute values proves the bound.

## Prime powers in both blocks

For any prime $p$, choose $i,j$ attaining the largest valuations $V=v_p(m+i)$, $W=v_p(n+j)$ in their respective blocks. Put $E=\max(V,W)$ and $P=p^E$. Then
$$
\boxed{P^2<32(k-1)^2 B Y\quad\text{or}\quad
 P\le 20(k-1)^2 L^2 B.}
$$
The second option is needed here only for $Q=0$.

Indeed $v_p F(m)$ lies between $V+v_p((k-1)!)-\ell$ and $V+v_p((k-1)!)$. At each exponent $a\le V$ the number of multiples of $p^a$ is at most $1+\lfloor(k-1)/p^a\rfloor$ and at least $\lfloor(k-1)/p^a\rfloor$, with the upper value attained for $a>\ell$. Also $p^{V+1}>k$. The same argument for $W$ gives $|V-W|\le\ell+c$. Thus $P\le4(k-1)g$, sufficient when $Q=0$.

If $\min(V,W)\le\ell$ then $P\le4(k-1)^2$, sufficient since $B\ge k-1$ and $Y>k$. Otherwise the two products $R_i,R_j$ are units, so
$$
V+v_p(b_j)=W+c+v_p(b_i)\ge E.
$$
Consequently $v_p Q\ge E+\min(V,W)-\ell\ge 2E-2\ell-c$. For nonzero $Q$ use $P^2\le p^{2\ell+c}|Q|$, $p^{2\ell+c}\le4(k-1)^2$, and $|Q|<8BY$.

In particular, **if any single factor is a prime power**, $P>2Y/5$ at its prime, hence
$$
Y<50(k-1)^2 L^2 B\le50(k-1)^2\,32^{k-1}.
$$
Here $L\ge2$, $B\le 2^{k-1}$, and $\operatorname{lcm}(1,\dots,t)\le4^t$. For the last bound induct on $t$ starting at 1. The lcm divides $\binom{t}{\lfloor t/2\rfloor}\operatorname{lcm}(1,\dots,\lceil t/2\rceil)$, since for any prime power in $(\lceil t/2\rceil,t]$ its prime divides the binomial coefficient by the factorial valuation formula and the previous power is at most $\lceil t/2\rceil$. The binomial is at most $2^t$ for even $t$ and $2^{t-1}$ for odd $t$.

## Specialization to length five

Here $Y>3D$ since $(4/3)^5>4$, hence $1<u/v<2$ since $D+4<3D-4$. The positive slopes for $Q=0$ from $(b_i)=(1,4,6,4,1)$ are $2/3,4,24$, all impossible. Thus every prime power in either block satisfies $P^2<2304Y$, using $|Q|<36Y$, $p^{2\ell+c}\le64$, and $P\le64$ in the small valuation case. For $p\ge5$, $P^2<36Y$ follows since $\ell=c=0$. Also $g^2<432Y$ for every pair, and at the center $g^3<12(n+3)$.

These restrictions leave open the case in which the gap and both blocks have sufficiently distributed prime factors.
