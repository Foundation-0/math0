# No prime-power gap at any length for the multiplier 4

Write $F(t)=\prod_{i=1}^k(t+i)$. Let $k\ge2$, $m,n\ge0$ be integers with $D=m-n\ge k$, and $F(m)=4F(n)$. Write $\lambda=\log4$, so $4/3<\lambda<7/5$ by the series in §6.

**Theorem.** The integer $D$ has at least two distinct prime divisors.

## 1. Gap estimates

The geometric mean of the factor ratios lies strictly between their extremes, so
$n+1<D/(e^{\lambda/k}-1)<n+k$.
Since $1/x-1\le1/(e^x-1)<1/x$ for $x>0$, for $k\ge201$ this gives
$n+1>D(k/\lambda-1)-k>7Dk/10$.

We claim
$$
F(n)\,k!/\operatorname{lcm}(1,\ldots,k)
 \quad\Bigm|\quad\prod_{|t|<k}(D+t).
$$
For each prime power $p^b,\ b\ge1$, let $A,B,C$ count its multiples in the lower block, upper block and the difference interval on the right. Taking differences yields $C\ge A+B-1$ if both counts are positive. Otherwise the same holds since $|A-B|\le1$. Sum up to the highest exponent $E$ occurring in either block for this prime, or 0 if absent. This gives at least $v_pF(n)+v_pF(m)-E$ on the right. In the block attaining $E$, subtract one at each of the $E$ levels. The remainder is at least $\sum_{p^b\le k}(\lfloor k/p^b\rfloor-1)$. The other block has valuation at least $v_pF(n)$. This proves divisibility.

The right side is at most $D^{2k-1}$ by pairing. Use $\operatorname{lcm}(1,\ldots,k)\le4^k$ (proved at the end of [PRIME_POWERS.md](PRIME_POWERS.md#prime-powers-in-both-blocks)), $k!\ge(k/e)^k$ by integration, and $e<11/4$ by its series. Thus
$$
D^{2k-1}>\left(\frac{7Dk^2}{40e}\right)^k,\qquad D>k^2/16. \tag{1}
$$
For $k\ge10^9$ we also use $D>11k^2/100$ from [SHARPER.md](SHARPER.md) for two specific triples.

## 2. The distinguished index

Suppose $D=p^r$, $r\ge1$. For $k=2$ the equation becomes $(2Y-X)(2Y+X)=3$ with $X=2m+3$, $Y=2n+3$, which has no admissible solution. For $3\le k\le200$, [PRIME_POWERS.md](PRIME_POWERS.md#the-gap) gives $D<9k(k-1)$. Then $n+1<Dk/\lambda$ puts $2n+k+1<2^{1024}$, excluded by the search in [HEIGHT.md](HEIGHT.md#3-exact-enumeration-below-height-21024). Henceforth $k\ge201$.

Set
$$
\ell=\lfloor\log_p(k-1)\rfloor,\quad T=p^\ell,\quad Q=D/T,\quad
 c=v_p(4),\quad s=v_p(3),\quad w=p^{c-s}.
$$
Then $T<k\le pT$ and $D>3T$, so $r-s>\ell$. Some $z=n+i$ has valuation at least $r-s$. Otherwise every ratio $1+D/(n+j)$ is 1 modulo $p^{s+1}$, contradicting their product 4. The index is unique since $p^{r-s}>k-1$. All congruences of rationals use the valuation of the difference.

Write $z=uD$ with $u$ rational. For $j\ne i$, $v_p(n+j)=v_p(j-i)\le\ell$, so
$$
R=\prod_{j\ne i}(1+D/(n+j))\equiv1\pmod Q,\qquad 3u-1=4u(1-1/R).
$$
Since $v_p(u)\ge-s$ and its denominator is a power of $p$, this gives
$3u-1=a w Q$ for an integer $a$. In particular $u$ is integral for $p\ne3$. From §1, $|u-1/(e^{\lambda/k}-1)|<k/D<16/k$. Hence
$$
2k<3u-1<9k/4. \tag{2}
$$
Indeed the lower estimate is $3k/\lambda-4-48/k$, and the upper is $3k/\lambda-1+48/k$. Thus $a>0$. More precisely,
$$
|k-\lambda(u+1/2)|<25/k. \tag{3}
$$
For $0<x<1$, we have $0\le1/(e^x-1)-1/x+1/2\le x/2$. Its numerator over $2x(e^x-1)$ is $(x-2)e^x+x+2=\sum_{j\ge3}(j-2)x^j/j!$, between 0 and $x^2(e^x-1)$ coefficientwise. Take $x=\lambda/k$ and use $\lambda(16+\lambda/2)<25$.

## 3. A harmonic congruence

Put $b=r-\ell-s>0$ and $H_n=\sum_{j=1}^n1/j$, with $H_0=0$. We claim
$$
T(H_{k-i}-H_{i-1})\equiv3aw/4\pmod {p^b}. \tag{4}
$$
Indeed, for a nonzero offset $v=j-i$, we have $v_p(z/v)\ge b$, and $T/v$ is integral at $p$. Therefore
$$
\frac{1-1/R}{Q}\equiv
 \sum_{j\ne i}\frac{T}{z+j-i}
 \equiv T(H_{k-i}-H_{i-1})\pmod{p^b}.
$$
The first congruence follows by multiplying the factors of $R$ modulo $Q^2$ and using $R\equiv1\bmod Q$. The left side times $4u/w$ is $a$. Since $3u=1+awQ$, this multiplier is congruent to the unit $4/(3w)$ modulo $p^b$, including at 2 and 3. This proves (4).

For $1\le h\le\min(b,\ell+1)$ let $V=p^{\ell-h+1}$ and put
$$
l_h=\lfloor(i-1)/V\rfloor,\qquad t_h=\lfloor(k-i)/V\rfloor.
$$
Only multiples of $V$ contribute to (4) modulo $p^h$. Consequently
$$
p^{h-1}(H_{t_h}-H_{l_h})\equiv3aw/4\pmod{p^h}. \tag{5}
$$
Both indices are below $p^h$. From one level to the next, each index acquires one new base-$p$ digit on the right, starting with two zeros at level 0.

## 4. Finitely many triples

Write $j=r-2\ell,\ g=p^j=D/T^2$, so $Q=gT$. By (1) and (2),
$$
g>1/16,\qquad a^2w^2g=(3u-1)^2/D<81,\qquad
 2<awg<9p/4. \tag{6}
$$
Thus $-3\le j\le9,\ 1\le a\le108$, using $1/3\le w\le4$. For $p\ne3$, $3\mid1+awQ$ forces $3\nmid a$ and if $p\equiv1\bmod3$ then $a\equiv2\bmod3$.

In fact $p\le79$. Otherwise $p\ge83,\ w=1$, and (6) forces $j=0$. Hence $T=Q>k/4$ by (1), and $3\le a\le8$ by (2). In (5) take $h=1$. Since $l_1+t_1\le3$,
$$
9a\equiv12(H_{t_1}-H_{l_1})\in\{0,\pm6,\pm12,\pm18,\pm22\}\pmod p.
$$
The positive difference is at most 94. For even $a$ it is even and too small for an even multiple of $p$. For odd $a$ it is at most 85, with 83 absent (for $a=7$ this would require $-20$). This excludes every $p\ge83$.

## 5. Handling unbounded exponents

For $\ell<76$ each triple has only finitely many $D=T^2g$ and $z=D(1+awgT)/3$ to test. Discard nonintegral anchors $z$. Use (3) to list lengths and test $z-k\le n\le z-1$ with $n\ge0$.

For $\ell\ge76$, put $K=\lambda awg/3$. Since $u+1/2=awgT/3+5/6$, (3) gives
$$
|k/T-K|<3/p^{76},\qquad |(k-1)/T-K|<3/p^{76}. \tag{7}
$$
Drop triples inconsistent with $1<k/T\le p$. In the two cases $(p,j,a)=(11,1,2),(3,-1,40)$, direct substitution gives
$g<(11/100)(K-3/p^{76})^2$, contrary to §1 since $k>T\ge2^{76}$. The remaining cases use (5). Here $b=\ell+j-s\ge72$, so all levels through 55 are valid.

At each level, try the $p$ possible next digits of each index, retaining only pairs satisfying (5) and the following sum test. The sum $l_h+t_h$ is either $\lfloor(k-1)/V\rfloor$ or one less. The same assertion holds with $k/V$, because the two original remainders sum to at most $2V-2$. In both versions bound the floor by multiplying (7) by $p^{h-1}$ and rounding down at both endpoints. Every genuine solution therefore has a surviving pair at **every** level. The two calculations below exhaust the pairs by level 53. This proves the theorem, conditional only on the stated finite arithmetic checks, which are included and have been run.

## 6. Reproducing the finite checks

Both programs enclose $\log4=4\sum_{i\ge1,\ i\ {\rm odd}}1/(i3^i)$ by truncation before an odd index $J$, adding $5/3^J$ for the upper bound by geometric comparison.

* [gap_a.py](gap_a.py) uses $J=601$ and the mod-3 filters in §4. It finds 171 triples, with 13 small-exponent length cases after (1)–(3). It checks all offsets by the centered inequalities of [HEIGHT.md](HEIGHT.md#1-centered-estimates). For large exponents 9 triples are removed before the digit tests. Of the remaining 162 trees, the last becomes empty at level 53.
* [gap_b.py](gap_b.py) uses $J=513$, retaining 258 triples initially. It replaces $25/k$ by $100/k$ in (3) and checks 79 small-exponent cases by exact binary search, using strict decrease of $F(n+D)/F(n)$ in $n$. For the unbounded range it removes 10 by (7), 84 by testing divisibility of $1+awQ$ by 3 for both exponent parities, and 2 by the sharper gap inequality. It also finds 162 trees and maximum extinction level 53, attained by $(3,0,13)$.

For clarity, neither implementation needs to sum $p^{55}$ terms. Write $S_p(x)=\sum_{1\le v\le x,\ p\nmid v}1/v$. Then
$$
p^{h-1}H_x=p^{h-2}H_{\lfloor x/p\rfloor}+p^{h-1}S_p(x).
$$
At level 1 the first term vanishes. To compute $S_p(x)$ modulo $p^d$, use
$$
(pq+r)^{-1}\equiv\sum_{i=0}^{d-1}(-p)^i q^i r^{-1-i}\pmod{p^d},
 \quad 1\le r<p.
$$
Sum full blocks and evaluate the last partial block directly. A uses $d=56-h$. The sum over $B$ full blocks agrees modulo $p^d$ with an integer-valued polynomial in $B$ of degree at most $d$, by the displayed formula with integer inverse representatives. Its values on $0,\ldots,d$ suffice by Newton forward differences in the basis $\binom Bj$, which requires no modular division. B uses $d=55$ throughout and obtains each power sum over $q=0,\ldots,B-1$ by summing $(q+1)^{i+1}-q^{i+1}$ and solving over the integers. Both accumulate the result modulo $p^{55}$ and test the required lower digits.

Both programs run in [replay.sh](replay.sh). Their outputs are in [logs/base.txt](logs/base.txt).

## Where the proof stops

For a general gap $D=p^r v$ with $p\nmid v$, the distinguished factor need not be divisible by $v$. Thus $u=z/D$ can have other denominator primes. The bounded integer $a$ in §2 no longer follows, and the finite enumeration in §4 does not cover arbitrary $v$.
