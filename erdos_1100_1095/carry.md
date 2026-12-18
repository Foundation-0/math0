# One upper index for a short interval of binomial coefficients

In [Erdős #1095](https://www.erdosproblems.com/1095), call $n$ admissible at $k$ if $n>k+1$ and every prime factor of $\binom nk$ exceeds $k$. Write $g(k)$ for the first such $n$ and $L_k=\operatorname{lcm}(1,\ldots,k)$.

**Upper bound.** Put $C=1-\gamma-\log(\pi/4)$ where $\gamma$ is Euler's constant. Then

$$
\limsup_{k\to\infty}\frac{\log g(k)}k\le C<\frac23.
$$

More generally let $h=h(k)\ge0$ be integral with $h=o(k)$. Given $\epsilon>0$, for all sufficiently large $k$, **every** interval of $\lceil\exp((C+\epsilon)k)\rceil$ consecutive integers above $k+h+1$ contains one $n$ admissible at every index from $k$ through $k+h$.

The same digit inequality that produces a sieve also restricts the distance between two minima. For instance, whenever $m=k+2$ is composite and $D=g(k+1)-g(k)$, we have $m\mid D(D-1)$. The proof below gives a version for every rational slope.

## Where the bound enters the problem

[Ecklund, Erdős and Selfridge](https://doi.org/10.1090/S0025-5718-1974-0337732-2) obtained the upper bound $\exp(k+o(k))$. [Erdős, Lacampagne and Selfridge](https://doi.org/10.1090/S0025-5718-1993-1199990-6), [Granville and Ramaré](https://doi.org/10.1112/S0025579300011608) and [Konyagin](https://doi.org/10.1112/S0025579300007555) successively raised the lower bound, reaching $\exp(c(\log k)^2)$ for some $c>0$. [Sorenson, Sorenson and Webster](https://doi.org/10.2140/obs.2020.4.371) computed minima through 375 and studied the reciprocal of the full-period density. Their prediction $\log g(k)\asymp k/\log k$ uses a distribution heuristic.

[Ethan Yang's manuscript](https://github.com/ethn-y/erdos-1095-lean/blob/main/paper/main.tex) removes primes just below $k$ from the modulus in a multiplier sieve and obtains $g(k)<L_k$ eventually. [The subsequent exception classification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1095-uniform-lcm/PROOF.md) reports exactly $2,3,6$ as the exceptions among $k\ge2$. We use the same progression and the disjoint residue decomposition in that work. Here the issue is how far to shorten the interval of multipliers. A square of a truncated expansion makes the degree cost twice the **mean** number of failed tests, up to a lower order term. This lets us remove primes from every range of $\lfloor k/p\rfloor$ where the local saving exceeds that cost.

## EXACT · Carries and a divisor obstruction

For $n\ge k$, subtracting the three factorial valuations gives

$$
v_p\binom nk=\sum_{e\ge1}\mathbf1\{n\bmod p^e < k\bmod p^e\}.
$$

In Kummer's interpretation, each summand records a borrow when subtracting $k$ from $n$. Thus there are no carries exactly when every base-$p$ digit of $n$ dominates the corresponding digit of $k$.

Let $x,y$ be admissible at $k,k+1$, respectively. Choose any $m\ge k+2$ and put $s=m-k$. Write $m_{\le k}$ for the product of the maximal prime powers in $m$ with base at most $k$. For positive integers $a,b$ set

$$
D=b y-a x,\qquad R=\{a i-b j:1\le i\le s,\ 1\le j\le s-1\}.
$$

Then

$$
m_{\le k}\ \Bigm|\ \prod_{r\in R}(D-r).
$$

Indeed for each $q=p^e\parallel m$ with $p\le k$, $x\equiv-i\pmod q$ for some $1\le i\le s$. This is automatic if $q\le s$. Otherwise the no-borrow inequality at $q$ gives $x\bmod q\ge q-s$. The same reasoning at $k+1$ gives the corresponding $j$. Thus each maximal prime power divides a factor. Their product divides the displayed product, even if several powers select the same factor.

The divisibility holds simultaneously for $m=k+2,\ldots,k+H$, where $H\ge2$. Since the sets $R$ are nested, **the least common multiple of all these smooth parts divides the single product for $s=H$**. For $a=b=1$ the distinct roots range from $2-H$ to $H-1$, so the product has just $2H-2$ factors. This is the divisor-covering argument used in a different setting in [the work on mixed van der Waerden numbers](https://github.com/0thernes/erdos142-mrst-all-prime/blob/bc1decf57c303804575d6f3299f13d32f3135555/paper/main.tex).

## OBSTRUCTION · Which jumps can recur?

For $k\ge2$ take the first composite $m\ge k+2$. It is $k+2$ or $k+3$ and $m\le2k$, hence $m_{\le k}=m$. Apply the result to $x=g(k)$ and $y=g(k+1)$.

* When $m=k+2$, either $y-x\in\{0,1\}$ or $|y-x|(|y-x|+1)\ge m$. If $m$ is a prime power, $y-x$ is $0$ or $1$ modulo $m$, so every other jump has magnitude at least $m-1$.
* When $m=k+3$, $m$ divides $(D+1)D(D-1)(D-2)$ for $D=y-x$.
* For any fixed $a/b>0$, either $b y-a x\in R$ or
  $|b y-a x|+\max_{r\in R}|r|\ge m^{1/|R|}$. In particular an exact ratio $a/b$ can recur infinitely often only if $0\in R$ for $s=3$, since otherwise both possible products at $D=0$ are fixed nonzero integers. This leaves only $1/3,1/2,2/3,1,2$. A recurring ratio greater than one must therefore be $2$, and it can occur for large $k$ only if $k+2$ is prime.

The reduced fraction also constrains the index. If $y/x=a/b$ in lowest terms and $k\ge\max(a,b)$, then $b\mid k$ and $a\mid k+1$. Indeed, $b\mid x$, so for every prime power $q\mid b$ the no-borrow inequality forces $k\bmod q=0$. The same argument applies to $a\mid y$. Consequently the ratios $1/3$ and $2/3$ can recur only at $k\equiv3\pmod6$ with $k+2$ prime, apart from finitely many exceptions. The ratio $1/2$ requires even $k$ for $k\ge2$.

There is also a bound when the fraction varies. If $m=k+2$ is composite and $y/x=a/b>1$ in lowest terms, then $m\mid(a-b)(2a-b)$ by taking $D=0$. In particular $a>\sqrt{m/2}$, so $\gcd(x,y)<y\sqrt{2/m}$ at every such rise.

## The two exceptional steps

For a unit or zero step there is a direct test. If $x$ is admissible at $k$ then $k+1$ divides both $x-k$ and $x+1$ whenever $k+1$ is composite. Indeed every prime dividing a composite $k+1$ is at most $k$, and at every prime $p\le k$

$$
\begin{aligned}
v_p\binom{x}{k+1}&=v_p(x-k)-v_p(k+1),\\
v_p\binom{x+1}{k+1}&=v_p(x+1)-v_p(k+1).
\end{aligned}
$$

Both follow by dividing by $\binom{x}{k}$, a unit. The first is the change of height between consecutive coefficient points over $k,k+1$ for $(1+T)^x$. Its lower Newton polygon is horizontal because the two endpoint coefficients are units. Starting from a point on that face, a positive change excludes the next coefficient.

For $e=0,1$ with $x+e>k+2$, test that the corresponding differences vanish at every prime $p\le k$. If $k+1$ is prime, add the condition $\lfloor(x+e)/(k+1)\rfloor\not\equiv0\pmod{k+1}$ at the new prime, by the digit criterion. Together these conditions are necessary and sufficient for admissibility at $k+1$. In particular for composite $k+1$ the test is simply that $(x-k)/(k+1)$ or $(x+1)/(k+1)$, respectively, has no prime factor at most $k$. Passing the test gives an upper bound on the next minimum. It does not force equality.

## The sieve on an arbitrary interval

Put $K=k+h$ and $Y=\max(h,\lceil K^{2/3}\rceil)$. Omit from $L_K$ the set $A$ of primes $Y<p\le k$ for which $r_p=k\bmod p$ satisfies $r_p+h<p/2$. Set

$$
M=L_K\frac{\prod_{p\le Y}p}{\prod_{p\in A}p},\qquad n=Mt-1.
$$

The omitted primes occur only to the first power in $L_K$. For $p\le Y$ the extra factor fixes all the necessary digits of $n$ at $p-1$. For each $Y<p\le K$ put $a_p=\lfloor K/p\rfloor$. Only two digits are relevant. Use the following bad events $X_p(t)=1$.

* At a retained prime, the units digit is already $p-1$. The next digit is $(tM/p-1)\bmod p$, so rejecting it below $a_p$ excludes $a_p$ classes modulo $p$.
* At an omitted prime, the units digits throughout the interval of indices are at most $s_p=r_p+h$, since there is no wrap. Reject a units digit below $s_p$, then reject a second digit below $a_p$ among the remaining classes. As $M$ is invertible modulo $p^2$, the two disjoint lists have $s_p$ classes modulo $p$ and $a_p(p-s_p)$ classes modulo $p^2$.

The two lists together use $a_p p-(a_p-1)s_p\le K$ classes. Surviving all tests suffices for all columns, and the respective bad densities are

$$
u_p=\frac{a_p}{p}\quad\text{or}\quad
u_p=\frac{s_p}{p}+\frac{a_p(p-s_p)}{p^2}.
$$

## A polynomial lower bound with a single boundary term

Write $N$ for the number of tests. In a complete period the $X_p$ are independent Bernoulli variables by the Chinese remainder theorem. Take expectations in that model, put $B=\sum X_p$, $\mu=\sum u_p$, $\delta=\prod(1-u_p)$ and define

$$
P_d=\sum_{|S|\le d}\prod_{p\in S}(u_p-X_p)\prod_{p\notin S}(1-u_p),
\qquad G=(1-B)P_d^2.
$$

For every Boolean input, $G\le\mathbf1\{B=0\}$. At zero we have $P_d(0)=\Pr(B\le d)$ and everywhere else $1-B\le0$. The useful cancellation is

$$
\frac{\mathbb E G}{\delta}
=\Pr(B\le d)-
\sum_p u_p(1-u_p)\Pr(B-X_p=d).
$$

To see this, two distinct subsets in $P_d$ give orthogonal terms because some centred factor occurs only once. The squared norm of the term indexed by $S$ is $\delta$ times the probability that precisely $S$ fails. This gives the first term. On $X_p=1$, subsets containing $p$ cancel those omitting $p$ up through degree $d-1$ in the other variables. What remains is $1-u_p$ times the part of degree exactly $d$ in the centred expansion on the remaining variables. Squaring and applying the same orthogonality gives $\mathbb E[X_p P_d^2]=\delta u_p(1-u_p)\Pr(B-X_p=d)$.

Choose $d=\lceil\mu+N^{5/6}\rceil$. The sum subtracted is at most $\mathbb E[B\mathbf1\{B=d+1\}]\le N\Pr(B>d)$. Independence and centring leave only fourth powers and pairs of squares in $\mathbb E(B-\mu)^4$, giving the bound $N+3N^2$. Consequently $(N+1)\Pr(B>d)=O(N^{-1/3})$ and $\mathbb E G\ge\delta/2$ for large $N$.

A product of $j$ distinct tests describes at most $K^j$ disjoint residue classes, by the same Chinese remainder theorem. Its average over **any** $T$ consecutive multipliers therefore differs from its expectation by at most $K^j/T$. For each prime, the two possible factors $1-u_p$ and $u_p-X_p$ have sums of absolute coefficients $1-u_p$ and $1+u_p$. Summing the products of these bounds over all subsets gives $2^N$.

Thus $G$ has sum of absolute coefficients at most $(N+1)4^N$ and degree at most $2d+1$. Reducing powers via $X_p^2=X_p$ can only decrease those bounds. Taking

$$
T=\left\lceil4(N+1)4^N K^{2d+1}/\delta\right\rceil
$$

bounds the discrepancy for $G$ by $\delta/4$. Its interval average is positive, so some multiplier survives. Every $MT$ consecutive integers contain $T$ successive terms of the progression $Mt-1$.

## Evaluating the cost

We have $Y=o(k)$, $N\sim k/\log k$ by the prime number theorem and $\max u_p\le1/2+o(1)$ by $K/Y^2=o(1)$. Thus $\log(1/\delta)=O(N)$. Since $d=\mu+o(N)$, the two costs combine as

$$
\log(MT)=k-\sum_{p\in A}\log p + 2\mu\log k +o(k).
$$

Here $\log L_K\sim K$ and $\sum_{p\le Y}\log p=o(k)$. The second-digit terms in $\mu$ total $o(N)$ by the same uniform bound $K/Y^2$. For $0<t\le1$ put $f(t)=1/t-\lfloor1/t\rfloor$. We obtain

$$
\lim_{k\to\infty}\frac{\log(MT)}k
=1-\int_0^1\max(1-2 f(t),0)\,dt.
$$

Indeed, on $\eta\le p/k\le1$ for any fixed $\eta>0$, the measures giving each prime mass $(\log p)/k$ or $(\log k)/k$ both converge on intervals to length by the prime number theorem. Here $h/p=o(1)$ uniformly, and the finitely many discontinuities of $f$ and threshold points $f=1/2$ can be covered by intervals of arbitrarily small total length. The contribution from $p<\eta k$ to the normalised sums is $O(\eta)$ in the limit, so one can let $\eta$ decrease to zero.

On the range $j\le1/t<j+1/2$ the integral contributes

$$
\frac1j-2\log\left(1+\frac1{2j}\right).
$$

Summing to $J$ gives $H_J-2\log(\Gamma(J+3/2)/(\Gamma(3/2)\Gamma(J+1)))$ with $H_J$ the harmonic sum. Stirling's formula and $\Gamma(3/2)=\sqrt\pi/2$ give the limit $\gamma+\log(\pi/4)$. This proves the interval assertion and hence the bound for $g(k)$ by starting at $k+2$ when $h=0$.

## One witness for every index up to $K$

If $U(K)$ is the least $n$ admissible simultaneously at all $1\le j\le K$, then

$$
\frac12\le\liminf_{K\to\infty}\frac{\log U(K)}K
\le\limsup_{K\to\infty}\frac{\log U(K)}K
\le 2\log(3/2).
$$

For every prime power $q\le(K+1)/2$, take $j=2q-1$. Its base prime is at most $j$, so the no-borrow inequality gives $n\equiv-1\pmod q$. Hence $L_{\lfloor(K+1)/2\rfloor}\mid n+1$, giving the lower bound by the prime number theorem.

For the upper bound use $Y=\lceil K^{2/3}\rceil$ and omit just $2K/3<p\le K$. For these primes the first relevant index is $j=p$, because the condition at smaller indices allows $p$ to divide the binomial coefficient. Thus the second digit is always one in the relevant columns and their largest units digit is $K-p<p/2$. The two disjoint lists above apply with $s_p=K-p$. Every retained prime already passes for all indices through $K$ once its second-digit test passes, and primes at most $Y$ pass automatically. The same polynomial and discrepancy argument now saves only the first integral term, $1-2\log(3/2)$, from the exponent one. This gives the stated upper bound and also applies to intervals of consecutive candidates as before.

## EXACT · Finite checks

[The replay](carry.py) bounds the integral from below without evaluating a logarithm. With $z=1/(4j+1)$ the doubled logarithm in each summand is at most $4(z+z^3/3+z^5/(5(1-z^2)))$ by the power series for the inverse hyperbolic tangent. Rounding each resulting lower bound down to a multiple of $10^{-9}$ gives $333704955/10^9>1/3$ from the first 128 terms alone.

The replay also evaluates the polynomial on every Boolean input and checks the resulting expectation against the boundary identity for $k=19,31,43$, $h=0$, $Y=\lfloor\sqrt{2k}\rfloor$ and $d=0,1,2,3$. These examples only need $p^2>K$ for primes above the cutoff. Finally it reproduces the first 64 [known minima](https://oeis.org/A003458/b003458.txt) and checks the consecutive differences. The first pair, $3,6$, is checked directly since the composite-modulus argument starts at $k=2$. For each prime the admissible digits give all surviving residues modulo the least power above $k$. Combining a subset of these lists by the Chinese remainder theorem and scanning the resulting progressions in increasing order checks minimality, because only failed residue classes are discarded. The scan terminates since minus one modulo the product of all periods passes every test.

**OPEN_ASYMPTOTIC.** The bound still has a positive linear exponent. Neither the scale of $\log g(k)$ nor the conjectured infinite limsup and zero liminf of $g(k+1)/g(k)$ follows. The divisor test rules out fixed rational values and bounds distances to individual slopes. It allows sequences of varying ratios.
