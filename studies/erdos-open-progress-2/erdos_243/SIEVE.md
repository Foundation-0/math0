# A quantitative obstruction to frequent changes in unbounded rises

This is a partial result for Erdős #243. It uses a global count of possible blocks of successive heights. It gives no uniform bound on the size of a rise.

Take the integer states from [TAIL.md](TAIL.md). Thus $C_n=D_n\sum_{k\ge n}1/a_k$, where $D_n=Q\prod_{k<n}a_k$ and $Q$ clears the rational sum. Write
$$
 b_n=C_{n+1}-C_n,\qquad C_{n+1}=a_n C_n-D_n,\qquad D_{n+1}=a_n D_n.
$$
All logarithms are natural. The theorem concerns the product-cleared numerators.

## Theorem

Assume the sum is rational and the following additional hypotheses hold eventually for some $\alpha>0$, $\delta\ge0$ with $\alpha+\delta<1/2$.
$$
 0<b_n\le\exp(O((\log n)^\alpha)),\qquad
 |b_{n+1}-b_n|\ll (\log n)^\delta,\qquad
 b_n/(\log n)^{2\delta}\longrightarrow\infty .
$$
For every $0<\eta<1/2-\alpha-\delta$, we have
$$
 \#\{N\le n<2N:b_{n+1}\ne b_n\}\ll_{\eta} N(\log N)^{-\eta}.
$$
The implicit constant may depend on the sequence and the parameters.

For example, if $b_n\to\infty$, $b_n\ll(\log n)^A$ with any fixed $A$, and its first differences are bounded, this holds for every $\eta<1/2$ with $\eta>0$. Choose $\delta=0$ and sufficiently small $\alpha>0$. In particular, even if the rises grow without bound, they must then be exactly constant on long intervals. The theorem allows changes at sparse indices.

## 1. One forbidden residue for each nonresidue prime

The identity
$$
 D_{i-1}(D_{i-1}+C_i)=D_i C_{i-1}
$$
gives the familiar square condition
$$
 D_{i-1}^2\equiv b_{i-1} b_i\pmod{C_i},
$$
since $D_i\equiv-b_i$ and $C_{i-1}\equiv-b_{i-1}$ modulo $C_i$. For any distinct positive integers $u,v$ with $uv$ a square, writing $u=dm^2,v=dk^2$ with the same squarefree part gives
$|u-v|\ge2\sqrt{\min(u,v)}$. Thus every sufficiently late change in $b_i$ gives a nonsquare product. Every odd prime for which that product is a quadratic nonresidue must miss $C_i$.

## 2. Uniform supply of forbidden primes

We use the classical [Mertens estimates](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/) for $\sum_{p\le z}1/p$ and $\sum_{p\le z}(\log p)/p$, as well as Chebyshev's bound $\pi(x)\ll x/\log x$. If $m>0$ is a nonsquare, then on odd primes the Legendre symbol $(m/p)$ is a nonprincipal real Dirichlet character $\chi$ modulo $8m$, by quadratic reciprocity. Indeed a prime divisor of odd exponent in the odd part gives a nontrivial factor on its own residue component by CRT, and otherwise the factor $(2/p)$ is nontrivial.

For $s=1+1/\log z$, $z\ge3$, partial summation using the period bound $|\sum_{j\le y}\chi(j)|\le8m$ on the tail beyond $8m$ gives
$0<L(s,\chi)\ll\log(8m)$. Positivity follows from the Euler product. Its logarithm yields
$$
 \sum_{p\le z}\chi(p)/p\le\log\log(8m)+O(1).
$$
Indeed prime powers of exponent at least two contribute $O(1)$. Replacing $p^{-s}$ by $1/p$ up to $z$ costs $O(1)$ by Mertens, and the omitted tail has absolute value at most $\sum_{p>z} p^{-s}\ll1$ by Chebyshev and $\int_z^\infty t^{-s}/\log t\,dt=\int_1^\infty e^{-u}/u\,du$.

Write $T=\log N$. Fix $\beta$ such that
$$
 \alpha<\beta<1-\alpha-2\delta-2\eta .
$$
Use $r=\lceil T^\beta\rceil$, $L=\lceil rT^\eta\rceil$, $z=\exp(T^{1-\beta}/(\log T)^2)$. For $m\le\exp(O(T^\alpha))$ and any positive integer $R$ divisible by $8m$ with $\log R\le T^{O(1)}$, the preceding estimate gives uniformly
$$
 \sum_{\substack{p\le z,\ p\nmid R\\ (m/p)=-1}}\frac1p
 \ \ge\ \left(\frac{1-\beta-\alpha}{2}-o(1)\right)\log T. \tag{1}
$$
To see this, sum $(1-\chi(p))/(2p)$ and discard the primes dividing $R$. Their reciprocal sum is $O(\log\log T)$ by Mertens up to $T^K$ for a sufficiently large fixed $K$, and at most $(\log R)/(T^K\log2)$ beyond. Also $\log\log z=(1-\beta)\log T-2\log\log T$.

## 3. Counting blocks simultaneously

For each $N\le n\le 2N$ for which $b_n,\ldots,b_{n+L}$ has at least $r$ changes, truncate that window immediately after its $r$-th change. Consider one possible truncated list $u_0,\ldots,u_\ell$ of consecutive rises, where $\ell\le L$. There is a uniform constant $A$ so that
$$
 1\le u_i\le B=\lceil\exp(A T^\alpha)\rceil,\quad
 |u_i-u_{i-1}|\le A T^\delta,\quad C_n\le X=4NB
$$
for all large $N$. The last bound follows by summing the rises including the fixed prefix. Only lists obeying these bounds and the nonsquare conclusion of Section 1 need be counted.

For each changed position $i\in I=\{1\le i\le \ell:u_i\ne u_{i-1}\}$, set
$$
 m_i=u_{i-1}u_i,\qquad h_i=\sum_{j<i}u_j.
$$
The $h_i$ are distinct because the rises are positive. Put $r=|I|$ and
$$
 R=8\prod_{i\in I}m_i\prod_{i<j,\ i,j\in I}(h_j-h_i).
$$
Then $\log R\ll L^2\log(2LB)$. For each prime $p\le z$ missing $R$, discard the residue $-h_i\bmod p$ for each $i\in I$ with $(m_i/p)=-1$. No two of those residues coincide. By Section 1, $x=C_n$ survives every test, since $C_{n+i}=x+h_i$. If $\nu_p\le r$ is the number discarded, (1) yields
$$
 \big((1-\beta-\alpha)/2-o(1)\big)r\log T
 \le H:=\sum_p\nu_p/p\le 2r\log T.
$$

For completeness, truncate inclusion-exclusion at the smallest even integer $k\ge 100r\log T$. The Bonferroni upper bound and CRT give at most
$$
 X\left[\prod_p(1-\nu_p/p)+\sum_{j>k}H^j/j!\right]+\sum_{j=0}^k(zL)^j
 \le 2X e^{-H}+N^{o(1)}
$$
surviving integers $1\le x\le X$. Each intersection for a set of primes has main term $X\prod_p(\nu_p/p)$ over that set and error at most $\prod_p\nu_p$. The exponential tail is at most $2(eH/(k+1))^{k+1}\le e^{-H}$, and $k\log(zL)=o(T)$. The bounds are uniform over the lists. As $C_n$ is strictly increasing on this tail, each surviving $x$ counts at most one starting index.

## 4. Summing over lists

The number of truncated lists is bounded by
$$
 B\binom{L}{r}(2A T^\delta)^r
 \le B\exp\big((\eta+\delta+o(1))r\log T\big).
$$
The last change position determines the length of the list. Only a change point requires a choice of the next rise. Since
$(1-\beta-\alpha)/2>\eta+\delta$ and $r\log T\gg T^\beta\log T$ with $\beta>\alpha$, the product of the list count and the main sieve bound is $o(NT^{-\eta})$. The list count is $\exp(O(T^\alpha+r\log T))=N^{o(1)}$, so the total error is also negligible.

Thus only $o(NT^{-\eta})$ starting indices can see $r$ or more changes. Every individual change in the dyadic interval, except for $O(L)$ boundary positions, belongs to $L$ sliding windows of the original length. The total incidence count is at most
$O(N r)+o(NT^{-\eta})L$. Division by $L$ proves the theorem.

## 5. Two consequences

**Bounded first differences.** For $\delta=0$ one can omit $b_n\to\infty$, retaining eventual positivity of all $b_n$. Let $A\ge1$ be a fixed integer bound on $|b_{n+1}-b_n|$. If $b_n$ does not tend to infinity, $\gcd(C_n,D_n)$ stabilizes at some $G$, since it forms a divisibility chain and divides $b_n$, which is bounded along an infinite subsequence. The fixed-prime avoidance argument of Theorem A in [TAIL.md](TAIL.md) then applies. In particular, for each fixed integer $M\ge1$, all sufficiently late $C_n/G$ avoid some periodic family of blocks of $M$ consecutive integers, obtained by CRT using $M$ distinct earlier prime divisors of the selected denominators. As the heights $C_n/G$ strictly increase in integer steps, every run of rises with $b_n\le M$ has length bounded by a constant depending on $M$ and the sequence. Indeed the height cannot cross such a forbidden block during that run, and the spacing of the blocks is fixed.

Take $M=A^2+2A+1$. Any unequal consecutive rises with square product have both entries at most $M$, by the square spacing bound of Section 1. Consequently a string of consecutive rises with every adjacent product square is either constant or is entirely bounded by $M$. In the latter case its length is bounded by a fixed $J$ once the starting index is sufficiently large.

Repeat the proof truncating at the $r$-th **nonsquare** transition and using just these $r$ positions in the sieve. The number of possible lists is at most
$$
 B\binom Lr(2A)^r(1+M^J)^r .
$$
Indeed the $r$ intervening strings of square-product transitions have their lengths determined by the positions and their initial entries fixed by the previous choices. Each such string is constant or has at most $M^J$ possibilities. After the last nonsquare transition the list ends immediately. The additional factor $\exp(O(r))$ does not change the proof. Thus the number of nonsquare transitions in a dyadic interval is $O(NT^{-\eta})$. The total number of changes is at most $J+1$ times this count plus $O(J)$, as claimed.

**An irrationality test directly on the selected denominators.** Define
$$
 \gamma_n=\frac{a_n^2}{a_{n+1}}-1,\qquad
 W_n=\prod_{j<n}(1+\gamma_j),\qquad v_n=W_n\gamma_n .
$$
Assume the growth condition of #243. If $v_n$ satisfies the three growth and difference bounds of the theorem in place of $b_n$, then for rational sum and any fixed $\epsilon>0$,
$$
 \#\{N\le n<2N:|v_{n+1}-v_n|\ge\epsilon\}
 \ll_{\epsilon,\eta} N(\log N)^{-\eta}.
$$
For $\delta=0$ it suffices that $v_n$ be eventually positive and bounded away from zero, in place of divergence. To prove this, recall that $W_n=\prod_{j<n}a_j\,a_1/a_n$ by cancellation. Under rationality,
$$
 C_n=(Q/a_1)W_n\left(1+O(1/a_n)\right),\qquad
 b_n=(Q/a_1)v_n+o(1).
$$
Indeed the first formula follows from the tail estimate of Lemma 1 in [TAIL.md](TAIL.md). Its absolute error tends to zero because $W_n=\exp(o(n))$ and $a_n$ grows at least exponentially. Subtract consecutive formulas and use $W_{n+1}-W_n=v_n$. Thus the same bounds hold for $b_n$, and every sufficiently late change of $v_n$ by at least $\epsilon$ requires a nonzero change in the integer $b_n$.

## Scope

The square condition is already present in [Cook's work](https://github.com/wcook04/plectis-erdos/tree/main/paper/243). The counting argument here applies it to many translated heights simultaneously. It does not address arbitrarily large or irregular jumps, mixed signs, or long plateaus with infrequent changes. The hypotheses of #243 alone provide none of the extra controls in this theorem.
