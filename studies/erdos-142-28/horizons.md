# How far can a basis keep its representation count between one and five?

Write $r_A(n)$ for the number of ordered pairs in $A^2$ with sum $n$, including a diagonal pair once. For integers $m\ge 0$ and $B\in\{4,5\}$, let $H_B(m)$ be the largest $N\ge m$ for which some $A\subseteq\mathbb Z_{\ge0}$ satisfies

$$
1\le r_A(n)\le B \qquad (m\le n\le N).
$$

Both inequalities apply only on the indicated interval. Write $h_B(m)$ for the same maximum with $0\in A$ required. These maxima exist by the upper bound below and feasibility at $N=m$ with $A=\{0,m\}$.

**Theorem.** Both maxima grow quadratically in $m$. More precisely, for $m\ge 40$,

$$
\frac{(m+1)^2}{100}<h_4(m)\le h_5(m)\le H_5(m)<640(m+512)^2.
$$

Also $h_4(m)\le H_4(m)\le H_5(m)$. The upper bound holds for every $m\ge0$. The [moment argument](moments.md) extends the quadratic order of growth to caps six and seven.

Allowing large representation counts below $m$ changes the construction. A dense initial interval can supply a summand for every target up to quadratic scale, as long as the sums formed entirely within that interval lie below $m$. The upper bound comes from removing precisely the summands that could violate the cap at either end.

[Problem 28](https://www.erdosproblems.com/28) asks for unbounded counts in every asymptotic basis. Finiteness of these two particular horizons already follows by compactness from the known asymptotic obstruction to cap five. Indeed, if the endpoints were unbounded, a diagonal subsequence of the indicator functions would stabilise on each finite prefix and furnish an infinite counterexample to that obstruction. Here the issue is how the endpoint depends on $m$. The argument leaves arbitrary caps open.

## Lower bound by separating two kinds of overlap

Let $p$ be an odd prime and let $u_i$ be the least nonnegative residue of $i^2$ modulo $p$. Put

$$
I=[0,5p-1]\cap\mathbb Z,\qquad t_i=4pi+2p+u_i\quad(1\le i\le p),
\qquad T=\{t_1,\ldots,t_p\}.
$$

The set $T$ uses the quadratic residues of the [Erdős–Turán Sidon construction, §I](https://combinatorica.hu/~p_erdos/1941-01.pdf), with the spacing and offset chosen for $I$. If $t_i+t_j=t_k+t_l$, the residual sums are in $[0,2p-2]$, so $i+j=k+l$ and $u_i+u_j=u_k+u_l$. Reducing modulo $p$ gives $ij=kl$ in the field by subtracting the sums of squares from the squared sums and dividing by two. The two monic quadratics with these root pairs coincide, hence the two unordered pairs of indices coincide since $[1,p]$ contains each residue once.

Take $A=I\cup T$. The intervals $t_i+I$ cover every integer from $6p+1$ to $4p^2+7p-1$ because consecutive gaps are at most $5p-1$. Only neighbouring intervals can overlap since $t_{i+2}-t_i\ge 7p+1$. Each overlap lies in

$$
[4p(i+1)+2p,\ 4p(i+1)+4p-2].
$$

Thus its residues modulo $4p$ avoid the entire sumset $T+T$, whose residues are in $[0,2p-2]$. On $[10p-1,4p^2+7p-1]$ no pair from $I^2$ contributes. Two mixed representations up to order use up the whole cap of four, and in that case there is no pair from $T^2$. Where just one mixed pair occurs, the Sidon property allows at most two further ordered representations. This proves the desired coverage and cap.

For $m\ge40$, Bertrand's postulate gives a prime $q<p<2q$ with $q=\lfloor(m+1)/20\rfloor$. Then $10p-1\le m$ and $4p^2+7p-1>(m+1)^2/100$. Use the construction if $m\le 4p^2+7p-1$ and the single target $m$ otherwise.

## Upper bound by truncation at both ends

We use the centring $5/2$ from [Li and Zhang, Lemma 2 and Theorem 1](https://arxiv.org/abs/2605.30922) at a single radius. Their missing-density criterion gives the asymptotic obstruction cited above. The finite estimates here account for the sums lost by truncation.

Suppose $1\le r_A(n)\le5$ on $[m,N]$ with $N\ge10M^2$, where

$$
M=8(m+512),\qquad \sigma=M^{-2},\qquad x=1-\sigma.
$$

Keep $D=A\cap[\lceil m/2\rceil,\lfloor N/2\rfloor]$. All sums of elements of $D$ lie in the controlled interval, so $r=r_D\le 5$ everywhere. Define $f(z)=\sum_{a\in D}z^a$ and

$$
\alpha=\sigma f(x)^2\le 5,\qquad
\beta=\sigma\sum_{n\ge0}r(n)^2x^n,\qquad
d=\sigma\sum_{n\ge0,\ r(n)=0}x^n .
$$

For $m\le n\le\lfloor N/2\rfloor$ a lost sum must have a representation with one summand below $\lceil m/2\rceil$ and the other in $D$, since two small summands add to less than $m$. Summing over all such pairs gives

$$
d\le\sigma m+\sigma\lceil m/2\rceil f(x)+x^{\lfloor N/2\rfloor+1}
<\frac1{4096}+\frac9{64}+\frac1{100}<\frac5{32}.
$$

Here $\sqrt\alpha\le\sqrt5<9/4$, $\lceil m/2\rceil/M\le1/16$, and the tail is at most $e^{-5}<1/100$ by the exponential series through degree six. The odd counts occur exactly at $2a$ for $a\in D$. Their total weight is $\delta=\sigma f(x^2)\le\sqrt{5\sigma}<1/1000$. For $r=2,4$ the quantity $r^2-6r+8$ vanishes, for $r=1,3,5$ it is at most three, and for $r=0$ it equals eight. Consequently

$$
\beta\le 6\alpha-8+8d+3\delta.
$$

Use normalised angular measure $d\mu=d\theta/(2\pi)$, $-\pi\le\theta\le\pi$, and put $z=\sqrt{x}e^{i\theta}$, $K=(1-z)^{-1}$. The geometric series and Parseval give

$$
\sigma\int |f(z)^2-\tfrac52 K|^2\,d\mu
=\beta-5\alpha+\frac{25}4
\le\alpha-\frac74+8d+3\delta.
$$

To bound $\varepsilon=\sqrt\sigma\int |K|\,d\mu$, split at $|\theta|=\pi\sqrt\sigma$. On the inner arc apply Cauchy–Schwarz with $\int|K|^2\,d\mu=1/\sigma$. Outside, $|1-z|^2\ge4\sqrt{x}\sin^2(\theta/2)\ge\theta^2/\pi^2$, so the integral of $|K|^2$ there is at most $1/\sqrt\sigma$. Applying Cauchy–Schwarz again yields $\varepsilon\le2\sigma^{1/4}\le1/32$.

By Parseval $\int|f(z)|^2\,d\mu=f(x)$. Thus the same left side is at least $(\sqrt\alpha-5\varepsilon/2)_+^2\ge\alpha-5\sqrt\alpha\,\varepsilon$ by Cauchy–Schwarz and the triangle inequality. Combining gives the contradiction

$$
\frac74\le8d+3\delta+5\sqrt\alpha\,\varepsilon
<\frac54+\frac3{1000}+\frac{45}{128}<\frac74 .
$$

## Constants for large starts

The same proofs give

$$
\liminf_{m\to\infty}\frac{h_4(m)}{m^2}\ge\frac1{25},
\qquad
\limsup_{m\to\infty}\frac{H_5(m)}{m^2}\le128.
$$

For the first inequality choose the largest prime at most $(m+1)/10$. By the prime number theorem this prime is asymptotic to $m/10$.

For the second inequality suppose $N\ge128m^2$ along a sequence $m\to\infty$. Use $M=17m/4$ and centre at $c=53/20$. The same bound for lost sums gives

$$
d\le\frac2{17}\sqrt\alpha + e^{-1024/289}+o(1).
$$

Since $\delta$ and $\varepsilon$ tend to zero and $\alpha\le5$, comparing the lower and upper bounds on $\sigma\int |f(z)^2-cK|^2\,d\mu$ gives

$$
8\le (5-2c)\alpha+c^2+8d+o(1)
\le \frac{640}{867}+\frac{2809}{400}+\frac8{34}+o(1).
$$

Indeed $-3y^2/10+16y/17\le640/867$ by completing the square at $y=80/51$, with $y=\sqrt\alpha$ in the estimate. The exponential series through degree nine gives $e^{1024/289}>34$. The sum of the three rational constants falls short of eight by $1397/346800$, a contradiction.

## Exact small horizons

The counts $c_B$ below enumerate distinct supports $A\cap[0,h_B(m)]$ containing zero at the indicated endpoint. A dash marks a case outside the computation.

| $m$ | $h_4$ | $c_4$ | $H_4$ | $h_5$ | $c_5$ | $H_5$ |
|---|---|---|---|---|---|---|
| 0 | 55 | 8 | 55 | 69 | 29 | 69 |
| 1 | 55 | 8 | 55 | 69 | 29 | 69 |
| 2 | 59 | 7 | 59 | 71 | 9 | 71 |
| 3 | 59 | 7 | 59 | 71 | 9 | 71 |
| 4 | 59 | 7 | 61 | 71 | 9 | 73 |
| 5 | 59 | 9 | 61 | 71 | 9 | 73 |
| 6 | 59 | 9 | 63 | 83 | 2 | 83 |
| 7 | 70 | 2 | 70 | 83 | 2 | 83 |
| 8 | 70 | 2 | 70 | 103 | 2 | 103 |
| 9 | 87 | 22 | 87 | — | — | — |
| 10 | 87 | 22 | 87 | — | — | — |
| 11 | 99 | 56 | 99 | — | — | — |
| 12 | 99 | 56 | 99 | — | — | — |
| 13 | 115 | 1 | 115 | — | — | — |
| 14 | 115 | 1 | 115 | — | — | — |
| 15 | 133 | 2 | 133 | — | — | — |

A minimum element $a$ satisfies $2a\le m$ by coverage at $m$. Translating $A$ by $-a$ subtracts $2a$ from every sum. Conversely any normalised support can be translated back, giving

$$
H_B(m)=\max_{0\le a\le\lfloor m/2\rfloor}\bigl(2a+h_B(m-2a)\bigr).
$$

For $m=13,14$ and $B=4$ only $a=0$ attains the maximum. In either case the unique support through 115 is

$$
\{0,1,2,3,4,5,6,7,8,17,24,30,38,49,58,67,76,85,94,103,112\}.
$$

The three sums $4+112=49+67=58+58=116$ already give five ordered representations.

### Why the finite checks suffice

[Borwein, Choi and Chu](https://doi.org/10.1090/S0025-5718-05-01777-1) use the first uncovered coefficient to enumerate possible extensions under a global cap. Their lower bound of eight for the supremum assumes coverage from zero. In the table both coverage and the cap can start late, and coefficients above the endpoint are unrestricted.

The primary search decides membership in increasing order from $0\in A$. At index $n>0$ the only possible new contribution to $r(n)$ is the pair with zero in both orders. Thus exclusion requires existing coverage if $n\ge m$. When adjoining $n$, each prior member gives a new unordered pair and $2n$ acquires its diagonal. For cap four, overflow is a third unordered pair including diagonals. For cap five, overflow is a third unordered pair of distinct summands. No further insertion can remove an overflow. Its first position at or above $m$ therefore bounds the possible endpoints strictly from above. A branch with this position at or below an endpoint already attained cannot contribute to the extremal count.

The independent [oracle](horizon_oracle.py) instead fixes a proposed endpoint and appends successive members of the support. It maintains ordered counts directly. The next member cannot exceed the first uncovered target because all summands are nonnegative. When every target is covered it records the support and still tries all remaining insertions up to the endpoint. A partial count above the cap anywhere in the interval rules out every extension. Every feasible support occurs once, in increasing order. For each row there is at least one such support, and **every** support already exceeds the cap at the next sum. Restricting any putative longer solution to the checked prefix would preserve those excess pairs.

Run `python3 -I -B horizon_oracle.py` to obtain the rows $[B,m,h_B(m),c_B(m)]$.
