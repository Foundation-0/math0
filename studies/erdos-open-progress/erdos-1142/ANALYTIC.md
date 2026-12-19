# A character sieve for the 105 problem

## Results and scope

Write $E(X)$ for the number of integers $2<n\le X$ for which all the differences $n-2^k$ with $1<2^k<n$ are prime. All logarithms here are natural. Put
\[
 A=\prod_{p\ {\rm prime}}\left(1-\frac1{p(p-1)}\right),\qquad
 \beta_\lambda=\log 2-\lambda A,\qquad \beta=\beta_1 .
\]

**Theorem 1 (assuming ERH for Dedekind zeta functions; see "External theorem inputs").** As $X\to\infty$,
\[
 E(X)\le X^{\,1-A/\log 2}
 \exp\left[-\left(\frac{\sqrt\beta}{\log 2}+o(1)\right)
              \frac{\log X}{\sqrt{\log\log X}}\right].                 \tag{1}
\]
The exponent of $X$ before the exponential factor is the classical Narkiewicz exponent. The extra saving is obtained here by controlling the sum of $\log(p/K)$ over sets of sieve primes, where $K$ is the number of shifts. The resulting upper bound still tends to infinity.

**Theorem 2 (assuming ERH for Dedekind zeta functions; see "External theorem inputs").** Fix $1\le\lambda<(\log 2)/A$ and $0<a<\sqrt{\beta_\lambda/2}$. Set
\[
 L=\log K,\qquad z=K\exp(a\sqrt L),\qquad D=\lfloor\lambda K\rfloor .
\]
In $[5\cdot2^{K-2},7\cdot2^{K-2}]$ the number $B_K$ of odd integers $n$ satisfying all the following requirements obeys
\[
 \log B_K=\beta_\lambda K-(a+o(1))\frac{K}{\sqrt L}.                    \tag{2}
\]

* No prime $p\le z$ divides $n-2^k$ for any $1\le k\le K$.
* No odd prime of order $\operatorname{ord}_p(2)\le D$ divides $n-2^j$ for any integer $j\ge1$, even if $2^j>n$.
* The difference $n-2$ is composite, and at most $C_{\lambda,a}\log K$ of the $K$ differences are prime, for a sufficiently large fixed constant $C_{\lambda,a}$.

These conditions imply pairwise coprimality of the differences. When $\lambda A/\log 2<196/261$, (2) also holds with the additional requirement that **every allowed difference be squarefree**. This includes $\lambda=1$, since $A\le (1-1/2)(1-1/6)=5/12$.

In particular, even a sieve using every prime through $K\exp(a\sqrt{\log K})$ together with **all** primes of order at most $K$ leaves exponentially many genuine failures. This includes every Mersenne or other prime divisor of $2^j-1$ for $j\le K$. The lower bound does not place any genuine solution in these intervals.

### External theorem inputs

**Theorems 1 and 2 are conditional on ERH; neither is claimed unconditionally.** These are paper proofs. Both take as an input theorem the December 2026 external formalization of the extended Riemann hypothesis for Dedekind zeta functions, including its consequence for primitive Dirichlet characters; see [Andrew Sutherland's independent verification](https://math.mit.edu/~drew/erh/), which links the formalization and manuscript. The deductions use the earlier GRH-conditional literature with this theorem as input. No extra conjecture on primes or their independence is assumed. The external Lean developments were not rerun here and the input was not checked here, so both theorems should be cited only in the form "under ERH". Section 7 gives a separate classical unconditional estimate.

For an odd prime $p$ put $h_p=\operatorname{ord}_p(2)$. Define
\[
 M_D=\prod_{\substack{3\le p\le D+1\\h_p=p-1}}p .
\]
By the quantitative Artin–Hooley theorem for base 2, partial summation and the prime number theorem with its classical error,
\[
 \log M_D=AD+O(D\log\log D/\log D).                                  \tag{3}
\]
For the error see [Fan–Pollack, Theorem 1.1](https://arxiv.org/pdf/2505.05601#page=2). For $2$, the maximal power exponent is 1 and the squarefree part is $2\bmod 4$, so the density is $A$. The density itself is also covered by [Prizmic, Palomar entry 73](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000073-v1.json), part ii with $(a,a_0,b)=(2,2,1)$. Equation (3) uses the quantitative theorem.

We use the [Kurlberg–Pomerance estimate as stated in Engberg–Pollack, Lemma 2.5](https://arxiv.org/pdf/2006.02373#page=6)
\[
 \#\{p\le y:h_p\le p/u\}
 \ll \frac{y}{u\log y}+\frac{y\log\log y}{(\log y)^2},
 \quad 1\le u\le\log y.                                             \tag{4}
\]
Here and below expressions with $h_p$ omit $p=2$.

The [earlier 1337 notes](https://github.com/1337isnot1337/solved-conjectures/tree/50e6b5bd4b9aacc528f4ae57948d7333b4664e89/research/erdos-1142-105-problem) are important prior work. Their multiplicative-character construction reaches any fixed multiple of $K$. They also derive the short-order tail estimate, pairwise coprimality, the average bound on the number of prime differences, and simultaneous squarefreeness up to $\lambda A/\log 2<2/3$. We use their short-order argument in Section 4 and their approach of conditioning on a prime factor of $n-2$. Sections 1–3 and 5 introduce a weighted truncation to handle the larger prime cutoff and the saving in (1). Section 6 uses a different large-square estimate. No claim of bibliographic priority is needed.

## 1. Transferring local tests to a dyadic interval

Let $M$ be odd and $H=2^K/M$ with $\log H=(b+o(1))K$ for a fixed $b>0$. Write $n=Mm$. We sum over positive $m$ with a fixed smooth nonnegative weight $w(m/H)$ of compact support in $(0,\infty)$. The smoothness avoids any uniformity issue for character sums in translated short intervals.

For each of a collection of odd primes $p\nmid M$, $p\le K^6$, impose a forbidden set consisting of the first $r$ powers of 2 modulo $p$, with $1\le r\le h_p$. Put
\[
 X_p(m)={\bf1}_{Mm\bmod p\text{ is forbidden}},\qquad u_p=r/p .
\]
In the reference probability space, residues $m\bmod p$ are uniform and independent, so the $X_p$ are independent Bernoulli variables with means $u_p$. Denote expectation there by $\mathbb E$.

On the units modulo $p$ expand $X_p$ into multiplicative characters, extended by zero on nonunits. This gives the right value at $0$ as well. The sum of absolute coefficients is $O(1+\log p)$, including for a proper subgroup. Indeed each character of the cyclic subgroup of order $h_p$ has $(p-1)/h_p$ extensions, by cyclicity. Thus the sum is
\[
 \frac1{h_p}\sum_{j=0}^{h_p-1}
 \left|\sum_{k=1}^r e^{2\pi i jk/h_p}\right|\ll1+\log h_p .
\]
The factor from $M$ is a unit phase. Use the geometric sum and $|\sin(\pi j/h_p)|\ge 2\min(j,h_p-j)/h_p$ for $j\ne0$. Constants can be left as characters modulo 1. Multiplying expansions multiplies upper bounds for their absolute coefficient sums, since a product of characters is a character modulo the least common multiple.

More generally, if $F(m)$ has such a character expansion of absolute coefficient sum at most $W$, all occurring moduli $q$ satisfying $\log(3q)\le K^{1+o(1)}$ uniformly, then for every fixed $0<\epsilon<1/4$,
\[
 \sum_m w(m/H) F(m)
 = H\left(\int_0^\infty w(t)\,dt\right)\mathbb E F
   +O_{\epsilon,w}\left(W H^{1/2+\epsilon}e^{o(K)}\right).            \tag{5}
\]
Here expectation includes uniform residues at any extra prime powers used in $F$. In particular it is the exact period mean. An extra congruence $Mm\equiv c\bmod d$ with $(Mc,d)=1$ and $d\le e^{O(K)}$ costs absolute coefficient sum 1 by character orthogonality. If its primes are disjoint from those of the filters it multiplies the main term by $1/d$. Odd parity costs 1 as well.

For clarity, the needed uniform estimate follows directly from the zero-free half-plane. A principal character modulo $q$ has mean $\varphi(q)/q$ and error $O_w(2^{\omega(q)})$ by inclusion-exclusion. This error is absorbed by (5) for the moduli used below, where $\omega(q)=o(K)$, but the general assertion also follows by the contour argument below for the principal character. For a nonprincipal character, $L(s,\chi)$ is nonzero on $\Re s>1/2$ by the stated theorem, the classical zero-free line at 1, and the fact that the extra Euler factors for imprimitive characters have zeros only on $\Re s=0$. In the disc centered at $2+it$ with radius $3/2-\epsilon/4$, partial summation using the periodic bound $q$ for partial sums gives $|L|\ll q(3+|t|)$. The Euler-product branch of $\log L$ at the center therefore extends throughout this disc. Borel–Carathéodory on the smaller radius $3/2-\epsilon/2$ bounds $|\log L|$ by $O_\epsilon(\log(q(3+|t|)))$. On radius $1/2$ the Euler series bounds it by an absolute constant. Hadamard's three-circles theorem on radius $3/2-\epsilon$ now gives
\[
 |\log L(1/2+\epsilon+it,\chi)|
 \ll_\epsilon(\log(q(3+|t|)))^{\theta_\epsilon},\quad 0<\theta_\epsilon<1 .
\]
Consequently $|L|\ll_\epsilon e^{o(K)}(3+|t|)$ there. For a principal character use $\zeta(s)\prod_{p\mid q}(1-p^{-s})$, bounded on the same line by $e^{o(K)}$ times a polynomial in $3+|t|$, since $\sum_{p\mid q} p^{-1/2}\ll\sqrt{\log(3q)}$ by comparison with the first $\omega(q)$ positive integers. Mellin inversion and moving the contour from 2 to $1/2+\epsilon$ prove (5). The Mellin transform decays faster than any power on that strip by integration by parts. For each fixed $q$ the horizontal integrals vanish by polynomial growth there away from the pole. The pole of the principal character contributes precisely the mean.

## 2. A weighted truncation

Write $\mathcal P$ for the filter primes and use positive costs
\[
 c_p=\max(0,\log(p/K))+4\log L,\quad c(S)=\sum_{p\in S}c_p,
 \quad B_p=\frac{u_p-X_p}{1-u_p},\qquad
 B_S=\prod_{p\in S} B_p .
\]
For $T=tK$ with fixed $t>0$ put
\[
 P=\sum_{c(S)\le T} B_S,\qquad
 G=\sum_{c(S)\le T}\prod_{p\in S}\frac{u_p}{1-u_p},
 \qquad V=\prod_{p\in\mathcal P}(1-u_p),\qquad Z=\sum_{p\in\mathcal P} X_p .
\]
The empty subset is included. Orthogonality in the independent model gives $\mathbb E P^2=G$ since $\mathbb E B_p=0$ and $\mathbb E B_p^2=u_p/(1-u_p)$. At $Z=0$ we have $P=G$. Hence
\[
 (1-Z)P^2/G^2\le {\bf1}_{Z=0}\le P^2/G^2 .                            \tag{6}
\]
The upper majorant has expectation $1/G$. For the lower one let $R=\Pr(\sum c_p X_p>T)$ in the independent model. Then
\[
 VG=1-R,\qquad
 \mathbb E\big[(VP-{\bf1}_{Z=0})^2\big]=VR .                           \tag{7}
\]
The first identity is the Bernoulli product law. The second follows by expanding the square and using $P=G$ on $Z=0$. In particular $\mathbb E[ZP^2/G^2]\le|\mathcal P|VR/(1-R)^2$, using that $Z$ vanishes on the target event. Small tail probability thus delivers a matching lower bound.

Suppose $-\log V=o(K)$, as holds for the filters used to prove Theorems 1 and 2. From Section 1 the character coefficients of $P$ have absolute sum at most
\[
 V^{-1} e^T\prod_{p\in\mathcal P}(1+C L e^{-c_p})
 \le \exp(T+o(K)).
\]
Indeed $L\sum_{p\le K^6}e^{-c_p}\ll K L^{-3}(1+\sum_{K<p\le K^6}1/p)=o(K)$ by Mertens. Both polynomials in (6) have absolute sum $\le\exp(2T+o(K))$, since $G\ge1$ and $1-Z$ costs at most $1+C L K^6$. The moduli come from at most $2T/(4\log L)+1$ primes of size $\le K^6$ and possibly an extra $d\le e^{O(K)}$, so (5) applies.

Whenever $t<b/4$, choose $\epsilon$ small enough that $2t<(1/2-\epsilon)b$. The total error in (5) for either polynomial, also after an extra reduced congruence, is $O(H e^{-cK})$ for some $c>0$. This is the source of the budget $bK/4$ in this proof.

## 3. Proof of the upper bound

Take $2^K<n<2^{K+1}$ and use only $k=1,\ldots,K-1$. Every difference considered exceeds $K^6$ for large $K$, so equality to a sieve prime cannot occur. Every qualifying $n$ must be divisible by $M=M_{K-1}$. Otherwise at a missing primitive-root prime $p\le K$ one of the first $K-1$ powers represents $n\bmod p$. Thus (3) gives
\[
 \log H=\beta K+O(K\log L/L).
\]

Fix $0<d<R_0<\infty$ and use primes with
\[
 d\le x_p:=\log(p/K)/\sqrt L\le R_0,\quad h_p\ge K-1.
\]
They are $\le K^6$ for sufficiently large $K$. Use $u_p=(K-1)/p$ and put $g_p=u_p/(1-u_p)$. For every fixed continuous $f$ on $[d,R_0]$,
\[
 \sum_{p\in\mathcal P}g_p f(x_p)
   =\frac{K}{\sqrt L}\left(\int_d^{R_0} f(x)\,dx+o(1)\right).         \tag{8}
\]
In fact $\sum 1/p$ over a subinterval $[d',R']$ before the order restriction equals
$\log((L+R'\sqrt L)/(L+d'\sqrt L))+O(1/L)$ by Mertens, with endpoints immaterial. For a dyadic interval $(y,2y]$ meeting the range, $y/K\gg e^{d\sqrt L}$. Apply (4) with $u=\log(2y)$ to see that the omitted primes contribute $O(\log L/L^2)$ in reciprocal mass there. There are $O(\sqrt L)$ intervals. Now $g_p=(1+o(1))K/p$ uniformly, and step-function approximation gives (8). In particular $-\log V=O(K/\sqrt L)$.

Fix $s>2/\sqrt\beta$. Choose $t$ with $s^{-2}<t<\beta/4$. Consider the auxiliary product
\[
 F_s=\prod_{p\in\mathcal P}(1+g_p e^{-s c_p/\sqrt L}),\quad
 I_j=\int_d^{R_0} x^j e^{-sx}\,dx .
\]
Give a subset probability proportional to $\prod_{p\in S}(g_p e^{-s c_p/\sqrt L})$, normalized by $F_s$. The inclusion events are independent with odds $g_p e^{-s c_p/\sqrt L}$. Equation (8), $c_p/\sqrt L=x_p+o(1)$ uniformly and $\max g_p=o(1)$ show
\[
 \log F_s=(I_0+o(1))K/\sqrt L,\qquad
 \mathbb E_s c(S)=(I_1+o(1))K,\qquad
 \operatorname{Var}_s c(S)=O(K\sqrt L).
\]
For any fixed $\eta>0$ with $I_1+\eta<t$, subsets with $(I_1-\eta)K\le c(S)\le T$ have probability $1-o(1)$ by Chebyshev's inequality. Such an $\eta$ exists since $I_1\le s^{-2}$. Undoing the exponential weight on these subsets gives
\[
 \log G\ge(I_0+s(I_1-\eta)+o(1))K/\sqrt L .
\]
Take $w\ge1$ on $[1,2]$. Equations (5)–(6) bound the count by $O(H/G+H e^{-cK})$. The coefficient of $K/\sqrt L$ in the saving can approach $2/s$ by letting $d,\eta$ tend to zero and $R_0$ tend to infinity, all after the limit in $K$. Then let $s$ decrease to $2/\sqrt\beta$. The dyadic count is therefore at most
\[
 \exp\left(\beta K-(\sqrt\beta+o(1))K/\sqrt L\right).                  \tag{9}
\]
The use of $o(1)$ here means every strictly smaller fixed saving coefficient works eventually. The endpoints $2^K>4$ fail by parity. For fixed smaller coefficient the exponent on the right is eventually increasing in $K$, and the number of blocks up to $X$ is $O(\log X)$. This proves (1).

### Limit of this truncation

There is a precise optimum within this particular choice of basis and cost. Take all odd primes $p\le K^6$ outside $M_{K-1}$, using $u_p=\min(K-1,h_p)/p$. For fixed $t>0$, $T=tK$,
\[
 \log G=(2\sqrt t+o(1))K/\sqrt L .
\]
The preceding subset argument gives the lower bound by restricting to its band, taking any $s>1/\sqrt t$ and then letting $s$ decrease to $1/\sqrt t$. For the upper bound use
\[
 G\le e^{sT/\sqrt L}\prod_p(1+g_pe^{-s c_p/\sqrt L}),\qquad
 g_p=u_p/(1-u_p),
\]
over these filter primes. Those $\le2K$ contribute $o(K/\sqrt L)$ to the logarithm of the product. Indeed, nonprimitive primes there have $u_p\le1/2$, and primitive ones remaining have $p>K$. For the latter use $O(L)$ per prime up to $K+K/L^2$, then $O(\log L)$ per prime and $\pi(2K)=O(K/L)$. For larger primes use $g_p\le K/p+O(K^2/p^2)$. The quadratic errors sum to $O(K/L)$ by the prime number theorem. The linear contribution is at most
\[
 K\sum_{p>2K}\frac1p e^{-s\log(p/K)/\sqrt L}
 \le (1/s+o(1))K/\sqrt L .
\]
In fact Mertens and partial summation replace the sum by $\int_{\log 2}^\infty e^{-sv/\sqrt L}\,dv/(L+v)$ with error $O(1/L)$, since the exponential factor is monotone with total variation at most one. Set $s=1/\sqrt t$.

For this enlarged family $-\log V$ need not be $o(K)$. The coefficient bound in Section 2 still applies. Only the primes $p\le 2K$ need the outside factor $\prod (1-u_p)^{-1}$, which is $\exp(o(K))$ by the same small-prime estimate just proved. At $p>2K$ the factor $(1-u_p)^{-1}\le 2$ can be absorbed into the absolute constant in $CL$ inside the product.

Among linear combinations $\sum_{c(S)\le T} a_S B_S$ equal to one at $Z=0$, the least possible independent second moment is $1/G$. Cauchy–Schwarz gives this immediately since the value and the squared norm of $B_S$ there and in the independent model, respectively, both equal $\prod_{p\in S}g_p$. Equality holds for $P/G$. Thus the bound above quantifies the limit of this square majorant within the budget certified in Section 2. It leaves open improvements to that budget, character cancellation or different majorants.

## 4. The tail of the short-order primes

For use in Theorem 2 we need only
\[
 \sum_{p>z,\ h_p\le D}h_p/p=o(K/L).                                  \tag{10}
\]
This follows from the [short-order mass argument](https://github.com/1337isnot1337/solved-conjectures/blob/50e6b5bd4b9aacc528f4ae57948d7333b4664e89/research/erdos-1142-105-problem/short-order-mass.md). We give the details needed for the growing cutoff.

First, primes with $h_p\le D$ divide $\prod_{j\le D}(2^j-1)$, so their number is $O(K^2)$. Those above $K^2 L^4$ contribute $O(K/L^4)$. Between $K^2/L^{18}$ and $K^2 L^4$, apply (4) with $u=\log(2y)$ in each dyadic interval $(y,2y]$. Each such interval contributes $O(K\log L/L^2)$ and there are $O(\log L)$ of them.

In $z\le y\le K^2/L^{18}$ set $U=(y/(2D))^{1/3}$ and $Y=\sqrt y/L^6$. Then $1<U<U^2\le Y$ for large $K$. The index $i_p=(p-1)/h_p$ for an eligible prime in $(y,2y]$ is at least $U^3$. Either it has a prime factor larger than $Y$ or it has a divisor $d\in[U,Y]$. For the latter conclusion, if all prime factors are $<U$, multiply successive factors with multiplicity until first reaching $U$. In the former case $h_p/p\le1/Y$, giving total $O(\sqrt y L^5)$ on this block. Over the blocks these terms sum to $O(K/L^4)$ by geometric growth.

For each $d\le Y$, the number of primes on the block with $d\mid i_p$ is
\[
 \ll y/(d\varphi(d)L)+\sqrt y .                                      \tag{11}
\]
Indeed $p>d$ and $p$ splits completely in $F=\mathbb Q(\zeta_d,2^{1/d})$ by cyclicity of the units modulo $p$ and the splitting criterion for $X^d-2$ away from $2d$. Write $r=[F:\mathbb Q(\zeta_d)]$. The Galois group over the cyclotomic field acts by an order-$r$ subgroup of the $d$th roots of unity, so $r\mid d$ and $2^{r/d}$ lies in that field. This forces $d/r\le2$ since $\mathbb Q(2^{1/e})$ is a nonnormal real extension for $e>2$ by Eisenstein and the nonreal conjugates, whereas cyclotomic extensions are abelian. Hence $[F:\mathbb Q]\ge d\varphi(d)/2$. The relative discriminant divides the discriminant of $X^r-2^{r/d}$, so $\log|\Delta_F|/[F:\mathbb Q]\ll\log(2d)$ by the tower formula, the cyclotomic root discriminant bound $d$, and the bound $2^{\varphi(d)}$ on the absolute norm of $2^{r/d}$. The [smoothed prime ideal theorem of Grenié–Molteni, Theorem 1.1](https://arxiv.org/pdf/1312.4465) at $4y$, after division by $4y$, bounds the sum of prime ideal power weights $(1-N\mathfrak p^j/(4y))\log N\mathfrak p$ for $N\mathfrak p^j\le4y$ by
$O(y+\sqrt y(\log|\Delta_F|+[F:\mathbb Q]\log(4y)))$.
Each split prime in the block contributes $\gg[F:\mathbb Q] L$, proving (11).

Sum (11) over $d\in[U,Y]$ and multiply by $D/y$. Using $\varphi(d)\ge\sqrt{d/2}$ gives $O(K U^{-1/2}/L+K/L^6)$. The first term sums geometrically to $o(K/L)$ because $z/K\to\infty$. The other term does so by the $O(L)$ block count. This finishes (10).

## 5. A matching count of escapes through a growing cutoff

Take $M=M_D$, $H=2^K/M$ and $b=\beta_\lambda$, so $\log H=bK+O(K\log L/L)$ by (3). In Theorem 2 the second requirement forces $M\mid n$. All differences automatically avoid every prime dividing $M$. Use the following filters among odd primes $p\nmid M$.

* For $p\le K^6$ with $h_p\le D$, forbid the full subgroup of order $h_p$.
* For $p\le z$ with $h_p>D$, forbid the first $K$ powers.

The first case has $u_p\le1/2$ since primitive-root primes of this order were put into $M$. The second has $u_p=K/p$ and $p>K+1$. The order cutoff will be completed beyond $K^6$ below. With these choices,
\[
 -\log V=(a+o(1))K/\sqrt L,\qquad
 \sum_{p\in\mathcal P} c_p u_p=(a^2/2+o(1))K.                       \tag{12}
\]
Here are details near the endpoints. For $p\le 2D+2$ there are $O(K/L)$ primes and the total cost in the second sum is $O(K\log L/L)$. For the first sum the possible singularity of $-\log(1-K/p)$ is harmless. Within $K/L^2$ above $K$ sum the bound $O(L)$ over all integers. Outside, the bound $O(\log L)$ for each prime suffices. This gives $o(K/\sqrt L)$ there. The short-order primes above $z$ contribute negligibly to both sums by (10), because $c_p=O(L)$ up to $K^6$. For fixed $0<d<a$, on $K\exp(d\sqrt L)\le p\le z$ use the calculation in (8) with $h_p>D$ and $u_p=K/p$. The primes with $h_p\le D$ have $u_p\le D/p$ there and have negligible mass by the same application of (4). On the omitted band $2D+2<p<K\exp(d\sqrt L)$ the bound $u_p\le D/p<1/2$ and Mertens give contributions $O_\lambda(dK/\sqrt L+K/L)$ and $O_\lambda(d^2K+o(K))$ respectively. Let $d$ decrease to zero. Integrating $1$ and $x$ over $[0,a]$ gives (12).

Choose $a^2/2<t<b/4$. In the reference model the tail $R$ of (7) is $\le e^{-c'K/L}$ for some $c'>0$. Indeed, each summand $c_p X_p$ in the cost is $O(L)$, and the variance sum is bounded by $\max c_p\sum c_p u_p=O(KL)$. The gap above the mean is a positive constant times $K$ by (12). Bernstein's inequality gives the stated estimate. Thus the expectations of both polynomials in (6) are $V(1+O(e^{-c'' K/L}))$ by (7), because $|\mathcal P|\le K^6$.

Combining with (5), write $W_0=\int w>0$ and restrict to odd $m$. For a reduced congruence $n\equiv v\bmod d$ with $d$ coprime to $2M$ and all filter primes and $d\le e^{\gamma K}$, the weighted sum over filter survivors in that congruence is
\[
 \frac{H W_0 V}{2d}\left(1+O(e^{-c_1 K/L})\right).                   \tag{13}
\]
The constants $\gamma,c_1>0$ can be fixed sufficiently small, since the additive error in Section 2 is $O(H e^{-cK})$, $-\log V=o(K)$ and the congruence costs 1. This includes $d=1$. Taking $w\ge1$ on $[5/4,7/4]$ proves the upper bound in (2).

For a lower bound take $0\le w\le1$ supported inside $(5/4,7/4)$ with $W_0>0$. Choose a prime $r\in(K^7,2K^7)$ with $h_r>D$, possible by the prime number theorem and the $O(K^2)$ bound in Section 4. Impose $n\equiv2\bmod r$. This forces $n-2$ composite since $n-2>r$. The weight of survivors so far is asymptotic to
\[
 N=H W_0 V/(2r)=\exp\big(bK-(a+o(1))K/\sqrt L\big).
\]
For $p>K^6$ with $h_p\le D$ and $p\le e^{\gamma K/2}$ use (13) with $d=rp$ and the $h_p$ residues of the subgroup. All are units, and $p\ne r$. The total discarded weight is $\ll NK^3/K^6=o(N)$. For larger such primes the trivial count in the original $m$ interval costs $\ll K^3(H e^{-\gamma K/2}+1)=o(N)$. Thus the order cutoff holds for all primes. A common divisor of two differences would have an odd prime factor $p$ with $h_p\mid |i-j|$ for distinct $1\le i,j\le K$. This is now impossible.


### Most differences are composite

Work on the larger set counted with $d=r$ in (13). Fix $1\le k\le K$ and put $Y=e^{\gamma K/4}$, decreasing $\gamma$ if needed so $Y<2^{K-2}$. Apply the upper polynomial of (6) a second time, now to events $X'_p={\bf1}_{p\mid n-2^k}$ with $K^8<p\le Y$, probabilities $u'_p=1/p$, and subset constraint $\prod_{p\in S}p\le Y$. A prime difference avoids all these events. The corresponding
\[
 G'=\sum_{\substack{d\le Y\ {\rm squarefree}\\ p\mid d\Rightarrow p>K^8}}\frac1{\varphi(d)}
 \gg \frac{\log Y}{\log K}
\]
by the following comparison. The sum over all squarefree $d\le Y$ is $\gg\log Y$ using $1/\varphi(d)\ge1/d$ and positive density of squarefree integers. Splitting off prime factors $\le K^8$ makes it at most $G'\prod_{p\le K^8}(1+1/(p-1))\ll G'\log K$.

For each pair of subsets in the square, the event that all primes in a subcollection divide $n-2^k$ imposes a reduced congruence modulo their product, at most $Y^2$. Together with $n\equiv2\bmod r$ the modulus is at most $rY^2\le e^{\gamma K}$, so (13) applies. To see that its errors sum harmlessly, expand the square using the centered factors $(1/p-X'_p)/(1-1/p)$. For a prime occurring once or twice, the sum of the absolute coefficients weighted by the probabilities of the resulting monomials is $O(1/p)$, using $(X'_p)^2=X'_p$. Allowing all three possibilities of membership in the two subsets and discarding the size constraints for this error bound gives a total $\le\prod_{p\le Y}(1+C/p)\ll (\log Y)^C$. Since $G'\ge1$ the total error is $o(N/K)$. The independent main term is $N/G'$, by (6). Thus the prime weight for this $k$ is $O(N\log K/K)$. Summing and using Markov's inequality leaves a positive fraction of $N$ with at most $C_{\lambda,a}\log K$ prime differences. The order exclusions above cost $o(N)$, so (2) follows.

## 6. Adding squarefreeness

Assume $\lambda A/\log 2<196/261$. For $p\le e^{\gamma K/4}$, square divisibility is already excluded at the filter primes and at primes dividing $2M$. At the prime $r$ only $n-2$ can be divisible since $h_r>D$. Use (13) with $d=r^2$ to remove $O(N/r)$ weight for its square. At every other relevant prime use (13) with $d=rp^2$ and each of the $K$ shifts, at cost
$\ll NK\sum_{p>z}p^{-2}=o(N)$.

For the large squares we derive a useful tail estimate directly from [Mangerel, Theorem 1.1](https://arxiv.org/pdf/2008.11163#page=2). Set $X=2^{K+1}$. Then $M=X^{\lambda A/\log 2+o(1)}$ is squarefree and has all prime factors $O(K)$. Choose small fixed $\xi>0$ such that $X^\xi\le e^{\gamma K/4}$ and $\lambda A/\log 2<(1-2\xi)196/261$. For every $1\le j\le X^\xi$ coprime to $M$ and every reduced residue $v\bmod M$, the theorem at $U=X/j^2$ gives
\[
 \#\{u\le U:u \text{ squarefree},\ u\equiv vj^{-2}\bmod M\}
 =\frac1{\varphi(M)}
   \#\{u\le U:u\text{ squarefree},\ (u,M)=1\}
   +O(U^{1-\delta}/M)
\]
for fixed $0<\delta<1/2$. Indeed $M\le U^{196/261-\epsilon}$ for a fixed small $\epsilon>0$ and $M$ is $U^\eta$-smooth for every fixed $\eta>0$ once $K$ is sufficiently large. Take $0<\eta<1/522$.

Sum over these $j$, using the unique representation of a positive integer as $j^2u$ with $u$ squarefree. On the right, allowing all $j$ in the main term gives the count of integers up to $X$ coprime to $M$, divided by $\varphi(M)$. This is $X/M+O(2^{\omega(M)}/\varphi(M))$. The omitted portion is $O(X^{1-\xi}/\varphi(M))$ by summing $X/j^2$ for $j>X^\xi$, and the theorem errors sum to $O(X^{1-\delta}/M)$. Since $2^{\omega(M)}=X^{o(1)}$ and $M/\varphi(M)=X^{o(1)}$, subtraction from the unrestricted residue-class count $X/M+O(1)$ gives
\[
 \#\{h\le X:h\equiv v\bmod M,\ \exists p>X^\xi\text{ with }p^2\mid h\}
 \ll X^{1-\delta'}/M
\]
for some $\delta'>0$. A prime square here forces $j>X^\xi$, which is why the subtraction works. Apply this estimate to $h=n-2^k$ and $v=-2^k\bmod M$. The residue is reduced because $M$ is odd. Summing over $k$ costs $O(K X^{1-\delta'}/M)=o(N)$. The positive fraction retained in Section 5 therefore survives the additional requirement.

## 7. Classical comparison and the remaining issue

For context, [Elsholtz, Theorem 1 and Lemma 1](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers07ktuplelogN.pdf) give a general prime-pattern estimate and state the Montgomery sieve. Even setting aside the 2026 input, one can apply the classical sieve **after** dividing out $M=M_{K-1}$. Here is a direct version, adapting the [earlier order sieve](https://github.com/1337isnot1337/solved-conjectures/blob/50e6b5bd4b9aacc528f4ae57948d7333b4664e89/research/erdos-1142-105-problem/order-sieve.md).

Let $H=2^K/M$. Then $\log H\asymp K$ follows already from the prime number theorem in progressions, since $2$ primitive implies $p\equiv3,5\bmod8$ and $\log M\le(1/2+o(1))K$. Let $\Delta=677/1000$. By [Kurlberg–Pomerance, Lemma 20](https://arxiv.org/pdf/math/0405120), the primes with $h_p>p^\Delta$ have positive lower relative density. For fixed $\Delta^{-1}<a_0<b_0$ these primes in $[K^{a_0},K^{b_0}]$ have reciprocal mass $\gg1$ by partial summation. For large $K$ they are coprime to $M$ and exclude $K-1$ classes of the multiplier, using only exponents $1,\ldots,K-1$. In Montgomery's denominator at level $\sqrt{\lceil H\rceil+1}$ take products of exactly $j=\lfloor(\log H)/(2b_0\log K)\rfloor$ different such primes. The weights $(K-1)/p$ sum to $\gg K$, and removing at most $j$ of them costs $O(jK^{1-a_0})=o(K)$. Thus the denominator is at least $(cK)^j/j!$ for some fixed $c>0$. Sending $b_0$ down to $\Delta^{-1}$ gives a dyadic upper bound
\[
 H\exp\left[-(\Delta/2+o(1))\frac{\log H\,\log\log K}{\log K}\right].
\]
One can take $\Delta=677/1000+\eta$ for some fixed $\eta>0$. The [opening argument of Kurlberg–Pomerance, Theorem 21](https://arxiv.org/pdf/math/0405120#page=14) gives the corresponding positive proportion for primes. In detail, among $p\le x$ discard $p<x/\log x$ and those with a prime factor $q\mid p-1$ in $[p^{0.677},p^{0.677+\eta}]$. For the latter, Brun–Titchmarsh gives an upper bound
\[
 \ll \frac{x}{\log x}\sum_{(x/\log x)^{0.677}\le q\le x^{0.677+\eta},\ q\text{ prime}}\frac1q
 \ll (\eta+o(1))\frac{x}{\log x}
\]
uniformly for small fixed $\eta$. A positive proportion in Lemma 19 thus retains a factor above $p^{0.677+\eta}$. Except for $O(x^{0.646})$ primes this factor divides $h_p$, as otherwise $h_p\le x^{0.323}$ and $p$ divides the product of $2^j-1$ up through that exponent. This proves the improvement. These classical estimates require neither ERH nor Artin's conjecture.

Neither the above classical estimate nor (1) yields a single-block upper bound below 1. Theorem 2 shows that adding every order up to the exponent range plus every prime up to the stated superlinear cutoff cannot by itself supply a pointwise factor witness. The open step is to exclude each residual integer, potentially by much larger prime factors whose orders exceed the number of shifts. No finiteness conclusion or new qualifying integer follows from these results.

