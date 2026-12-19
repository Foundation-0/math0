# Proofs for Erdős #461

Throughout, $p,q$ denote primes,
$$
s_t(m)=\prod_{p<t}p^{v_p(m)},\qquad f(n,t)=\#\{s_t(n+i):1\le i\le t\},\qquad F(t)=\min_{n\ge0}f(n,t).
$$
The question is whether $f(n,t)\gg t$ uniformly. The inclusive convention $p\le t$ changes at most one entry (only when $t$ is prime, at the unique multiple of $t$) and can only refine the partition of positions by value. Every bound below is asserted for sufficiently large $t$, which suffices since $f\ge1$. Decimal exponents denote exact rationals. These are written proofs. They have not been refereed, and only the finite inequality of Theorem 1 is formalised.

## 1. The threshold criterion

Write $n+i=s\,u$ with $s=s_t(n+i)$. Every prime factor of $u$ is at least $t$, and this factorisation with $t$-smooth $s$ characterises the value. For $t\ge3$ the cofactor $u$ is odd, so two positions sharing a value $s$ differ by $s|u-u'|\ge2s$. Hence a value $s\ge t/2$ occurs once in the window, and a value $s\ge ct$ occurs at most $1+1/(2c)$ times. Consequently
$$
\#\{i:s_t(n+i)\ge ct\}\le(1+1/c)\,f(n,t),\qquad f(n,t)\le ct+\#\{i:s_t(n+i)\ge ct\},
$$
the second because at most $ct$ distinct values lie below $ct$. Thus, along any sequence of pairs $(n,t)$, $f/t\to0$ is equivalent to $s_t(n+i)/t\to0$ in probability for uniform $i$. To prove $f\gg t$ it suffices to exhibit a positive proportion of positions whose smooth part is $\gg t$. The spacing and uniqueness statements are formalised in [lean-mathlib/Erdos461Lemmas.lean](lean-mathlib/Erdos461Lemmas.lean).

For multiplicities $N_s$ the exact loss is $t-f=\sum_s(N_s-1)_+$. Two facts show why the elementary routes stall. The identity $(t-1)!\mid\prod_i s_t(n+i)$ only bounds a logarithmic sum from below, and a few positions can carry arbitrarily large valuations. The Chinese remainder theorem realises any choice of residues at distinct primes, but at each prime the whole progression of hits is fixed together.

## 2. Elementary estimates

We use $\sum_{p\le z}\log p/p=\log z+O(1)$, which follows from $\sum_{p\le z}\log p=O(z)$ (primes in $(m,2m]$ divide $\binom{2m}{m}\le4^m$) and the prime-power expansion of $\log\lfloor z\rfloor!$. Partial summation gives
$$
\sum_{p\le z}\frac{\log^2p}{p}=\tfrac12\log^2z+O(\log z),\qquad \sum_{t^u\le p\le t^v}\frac1p=\log\frac vu+o(1)\quad(0<u<v\ \text{fixed}).
$$
For a set of primes with bounded reciprocal sum $\Lambda$ and least element tending to infinity, the reciprocal sum over products of $j$ distinct members is $\Lambda^j/j!+o(1)$ for fixed $j$, since repeated terms are controlled by $\sum p^{-2}=o(1)$.

## 3. Theorem 1: uniform density near the threshold

**Theorem 1.** Fix $0<\epsilon\le1/2$ and $0<\theta<1$. Uniformly in $n$, a proportion at least $c(\epsilon,\theta)>0$ of the positions $1\le i\le t$ satisfy
$$
\prod_{p<t^\theta}p^{v_p(n+i)}\ \ge\ t^{1-\epsilon}.
$$

*Proof.* Choose an integer $k\ge\max(2/\epsilon,1/\theta)$ and let $\mathcal P$ be the primes in $[t^{(1-\epsilon)/k},t^{(1-\epsilon/2)/k})$, which lie below $t^\theta$. Let $H$ count the members of $\mathcal P$ dividing $n+i$ for uniform $i$. For $j=k,k+1$, $\mathbb E\binom Hj$ is the sum over products $d$ of $j$ distinct members of $\#\{i:d\mid n+i\}/t=1/d+O(1/t)$. There are at most $t^{(1-\epsilon/2)(k+1)/k}=o(t)$ such products because $(1-\epsilon/2)(1+1/k)<1$, so the errors total $o(1)$. With $\lambda=\log\frac{1-\epsilon/2}{1-\epsilon}<1$ the main terms are $\lambda^j/j!+o(1)$. The pointwise inequality $\binom ak\le\mathbf 1_{a=k}+(k+1)\binom a{k+1}$ gives
$$
\Pr(H=k)\ \ge\ \mathbb E\Big[\binom Hk-(k+1)\binom H{k+1}\Big]=(1-\lambda)\frac{\lambda^k}{k!}+o(1).
$$
On the event $H=k$ the displayed part is at least $t^{1-\epsilon}$. $\square$

Such a value can recur $O(t^\epsilon)$ times, so Theorem 1 counts positions, not distinct values. The density deteriorates as $\epsilon\to0$, and this is why it does not reach the threshold of Section 1. The finite counting step, uniform in the shift $n$, is the Lean theorem `Sieve461.large_labels` in [lean/Sieve461.lean](lean/Sieve461.lean).

**The order of the density for small $\theta$.** For fixed $0<\epsilon<1$ let $D_\theta$ be the liminf as $t\to\infty$ of the least proportion in Theorem 1 (over $n$). Then
$$
\log D_\theta=-(1-\epsilon+o(1))\,\frac{\log(1/\theta)}{\theta}\qquad(\theta\downarrow0).
$$
For the lower bound, replace $1-\epsilon/2$ by $1-\epsilon+\nu/2$ in the prime interval and take $k=\lceil(1-\epsilon+\nu)/\theta\rceil$ with fixed $0<\nu<\min(\epsilon,1-\epsilon)$; the same argument gives $\log D_\theta\ge-k\log k+O_\nu(k)$, and then $\nu\downarrow0$. For the upper bound take $n=0$, $z=t^\theta$ and $y=\log(1/\theta)/\log z$. Expanding $s_z(m)^y$ over divisors with multiplicative coefficients $c(p^j)=p^{jy}-p^{(j-1)y}$ for $p<z$ and positivity bound its average by $\prod_{p<z}(1-1/p)/(1-p^{y-1})$. For fixed $\theta$ and large $t$ we have $y\le1/4$, and convexity on $0\le\log p/\log z\le1$ bounds the logarithm of the product by $\sum_{p<z}(p^y-1)/p+O(1)=O(1/\theta)$. Markov's inequality at level $t^{(1-\epsilon)y}$ finishes.

## 4. Theorem 2: one affine alignment

**Theorem 2.** Fix $0<x\le1/100$, $\eta>0$ and put $\delta=x/10^6$. If there are coprime integers $1\le a\le t^\delta$, $|b|\le t^{1+\delta}$ with
$$
\sum_{\substack{t^x\le p\le t^{2x}\\ p\mid an-b}}\frac1p\ \ge\ \eta,
$$
then $f(n,t)\gg_{x,\eta}t$. Residues at all other primes, and all higher powers, are arbitrary.

Put $A=an-b$. If a product $d$ of such primes divides both $A$ and $ai+b$, then $d\mid a(n+i)$ and so $d\mid n+i$. Because the same $a,b$ serve every $d$, one can average over a large family of candidate moduli and save a fixed power of $t$.

**Selecting the products.** Partition $[x,2x]$ into finitely many pieces of width at most $x^2/20$. Some piece, with midpoint $z$, carries aligned reciprocal mass $\gg_{x,\eta}1$. Let $\mathcal D$ be the set of products of $k=\lfloor1/z\rfloor-1$ distinct aligned primes in that piece. Then $\sum_{\mathcal D}1/d\gg_{x,\eta}1$ and
$$
t^{1-4.1x}\le d\le t^{1-0.9x},\qquad t^{0.9x}\le T:=t/d\le t^{4.1x}.
$$
No prime of $d$ divides $a$. The positions with $d\mid ai+b$ correspond to $m=(ai+b)/d$ in a progression of $T+O(1)$ integers of step $a$ with $(m,a)=1$; writing $V=(n+i)/d$ we have $m=aV-A/d$, i.e. $A+dm=a(n+i)$, and the $V$ are consecutive. A position with $ai+b\ne0$ arises from $O_x(1)$ moduli $d$, since $|ai+b|\le2t^{1+\delta}$ has at most $(2+\delta)/x$ prime factors $\ge t^x$. Put $y=t^{x/100}$ and call a prime $q$ *available* if $q\nmid aA$.

**Case A: available primes in $(y,t^{5x}]$ have reciprocal sum at least $1/1000$.** A dyadic exponent block $[u,2u]\subset[x/100,5x]$ has reciprocal mass $\gg1$; let $\mathcal R$ be the products of $\ell=\lceil5x/u\rceil$ distinct available primes from it, so $t^{5x}\le R\le t^{16x}$ and $\sum_{\mathcal R}1/R\gg1$. No such prime divides any $d$. Partition the range of $d$ into multiplicative blocks $[D,D(1+t^{-2\delta}))$ and each block into reduced classes modulo $a$; a class has $J\gg Dt^{-3\delta}$ members and admits a common progression $\mathcal M$ of $M=\lfloor t/(4D)\rfloor$ admissible values of $m$. For *every* integer $d$ in the class (not only divisors of $A$) define
$$
H(d,m)=\sum_{R\in\mathcal R}\mathbf 1_{R\mid A+dm},\qquad X(d)=\sum_{m\in\mathcal M}H(d,m),\qquad Y(d)=\sum_{m\in\mathcal M}H(d,m)^2 .
$$
Each of $X,Y$ has the form $\sum_m\sum_Lc_L\mathbf 1_{L\mid A+dm}$ with $L\le t^{32x}$ having at most $2\ell$ prime factors, all above $y$, and $c_L=O_\ell(1)$; moreover $S_0=\sum c_L/L=O_x(1)$ (and $\gg1$ for $X$) and $\sum_{L,L'}c_Lc_{L'}/[L,L']=O_x(1)$. As $A$ is a unit modulo each $L$, the congruence on $d$ has probability $1/L+O(1/J)$ when $(m,L)=1$ and is otherwise empty; two congruences with $g=(L,L')$ are compatible only if $m\equiv m'\pmod g$. Hence
$$
\mathbb E(Z/M)=S_0+O_x(y^{-1}+M^{-1}+t^{32x}/J),\qquad \mathbb E[(Z/M)^2]\le S_0^2+O_x(M^{-1}+t^{64x}/J)
$$
for $Z=X,Y$. Since $64x\le0.64$, $D\ge t^{1-4.1x}$ and $M\gg t^{0.9x}$, both variances are $O_x(t^{-x/100})$, and Chebyshev gives $X\gg M$, $Y\ll M$ outside a proportion $O_x(t^{-x/100})$ of each class. The exceptional $d$ carry reciprocal mass $O_x(t^{-x/100}\log t)=o(1)$, so the surviving $d\in\mathcal D$ keep positive reciprocal mass. For each, Cauchy–Schwarz gives $X^2/Y\gg M$ values of $m$ with a hit, i.e. positions with $dR\mid n+i$ and $dR>t$, all prime factors below $t$. Bounded overlap and the threshold criterion give $f\gg t$.

**Case B: the available reciprocal sum is below $1/1000$.** Fix $d\in\mathcal D$ and its progression of $T+O(1)$ positions; we show a fixed proportion have $s_t(V)\gg T$, hence $s_t(n+i)=d\,s_t(V)\gg t$.

*Small primes.* Let $\mathrm{rad}_y(w)=\prod_{q\le y,\,q\mid w}q$. There is an absolute $K$ such that on at least $1/100$ of the positions $m\ne0$ and $\mathrm{rad}_y(V)\ge K^{-1}\mathrm{rad}_y(m)$. Primes dividing $a$ do not divide $m$; for $q\le y$ with $q\nmid a$, $q\mid A$, the tests $q\mid V$ and $q\mid m$ agree; for the remaining (available) primes the roots of $V$ and $m$ modulo $q$ are distinct. Fix a large absolute $P_0$. If the available primes in $(P_0,y]$ have reciprocal sum below $1/10$, discard the positions where one divides $m$ and take $K=\prod_{q\le P_0}q$. Otherwise select available primes from the top down to form $U$ with reciprocal sum in $[1/10,11/100]$. For $p\in U$ condition on $p\mid V$ (so $p\nmid m$) and set
$$
W_p=\sum_{\substack{q<p\\ q\ \text{available}}}(\log q)\big(\mathbf 1_{q\mid V}-\mathbf 1_{q\mid m}\big).
$$
In the conditional progression the CRT frequencies hold with error $O(p/T)$, so $|\mathbb EW_p|=o(1)$ and $\mathbb EW_p^2\le2\sum_{q<p}\log^2q/q+o(1)\le1.1\log^2p$. The one-sided Chebyshev inequality ($\Pr(Z\le-h)\le v/(v+h^2)$ for centred $Z$ of variance $v$) gives $\Pr(W_p\ge-\log p)\ge0.4$. After discarding at most $0.11+o(1)$ for larger available primes dividing $m$ and $0.11+o(1)$ for other members of $U$ dividing $V$ (making the events disjoint), at least $0.15$ of each conditional progression survives, and the gain $\log p$ covers the deficit. Summing over $U$ gives more than $1/100$ of all positions.

*Larger primes and powers.* For $y<q\le T$ every prime factor of $m$ that divides $A$ also divides $V$, unless $q\nmid A/d$. Removing positions where $m$ is divisible by an available prime in this range or by a prime of $d$ costs at most $1/1000+o(1)$. For $m\ne0$ the prime powers up to $T$ contribute on average at least $\sum_{q^j\le T,\,q\nmid a}\log q/q^j-O(1)\ge\log T-\log a-O(1)$ to $\log|m|$. Since $|m|\le2Tt^\delta$, the proportion with a prime factor above $T$ is at most $(2\delta\log t+O(1))/\log T<1/1000$, and the mean of $\log(|m|/\mathrm{rad}|m|)$ is bounded. Removing positions with $|m|<T/1000$ costs $2/1000+o(1)$. On what remains $s_t(V)\gg|m|\gg T$. Summing over $\mathcal D$ with bounded overlap proves Theorem 2. $\square$

## 5. Theorem 3: many possible centres

**Theorem 3.** Let $B=[t^{0.4991},t^{0.4992}]$ and $\eta>0$. If for some $C\subset\{0,\dots,t\}$ with $|C|\le t^{0.0001}$
$$
\sum_{\substack{p\in B\\ \exists r\in C:\ p\mid n+r}}\frac1p\ \ge\ \eta,
$$
then $f(n,t)\gg_\eta t$. Equivalently, along any sequence with $f/t\to0$ the supremum of this sum over such $C$ tends to zero.

*Proof.* Suppose $t\to\infty$, $f/t\to0$ and the hypothesis holds. Assign each covered prime $p$ a centre $r_p\in C$. Let
$$
B_0=[t^{0.0001},t^{0.000100002}],\qquad B_1=[t^{0.00022},t^{0.00023}],
$$
and let $\mathcal E$ be the products of $h=4990$ distinct primes of $B_0$, so $t^{0.499}\le e\le t^{0.49900998}$ and $\sum_{\mathcal E}1/e\to(\log1.00002)^h/h!>0$. Theorem 2 with $a=1$, $b=-r$, $x=0.0001$ (applied along the sequence) shows $\sup_{0\le r\le t}\sum_{q\in B_0,\,q\mid n+r}1/q=o(1)$, so the $e$ sharing a prime with $n+r_p$ carry $o(1)$ reciprocal mass uniformly in $p$, and the remaining pairs satisfy $\sum1/(ep)\gg_\eta1$.

*Overlap.* For uniform $i$ let $H_0,H_B$ count prime divisors of $n+i$ in $B_0,B$ and $Z=\binom{H_0}h$. Products of at most two primes of $B$, or of at most $2h+1$ primes of $B_0$, are below $t$, so $\mathbb EH_B^2=O(1)$ and $\mathbb EH_0^{2h+1}=O(1)$. With $E=\{i:s_t(n+i)>t\}$ we have $|E|/t\to0$ by uniqueness, hence $\mathbb E[\mathbf 1_EZ^2]=o(1)$ (split at $H_0=L$), and Cauchy–Schwarz gives
$$
\mathbb E[\mathbf 1_E\,Z\,H_B]=o(1). \tag{1}
$$

*An inverse-residue estimate.* Let $P\le u<2P$ be a dyadic block inside $B$, with $u$ ranging over all integers coprime to a fixed $e\in\mathcal E$. Fix $A$ coprime to $e$ and let $v=v(u)\in[0,e)$ represent $A/u\bmod e$. For $Q$ coprime to $e$ and residues $c,d\bmod Q$,
$$
\Pr(u\equiv c,\ v\equiv d\bmod Q)=Q^{-2}+O(t^{-0.12}). \tag{2}
$$
For prime $l$, $\sum_{a,b\bmod l}|S(a,b;l)|^4$ equals $l^2$ times the number of ordered quadruples of nonzero residues with equal pair sums and equal pair sums of inverses. If the common sum is zero there are at most $l^2$ quadruples; otherwise the inverse sum fixes the product, leaving two choices for the second pair. So the fourth moment is at most $3l^4$, and since $(a,b)\mapsto(aw,b/w)$ preserves $|S|$, this gives the elementary Kloosterman bound $|S(a,b;l)|\le2l^{3/4}$ unless $a\equiv b\equiv0$, and by multiplicativity $|S(a,b;e)|\le2^he^{3/4}(a,b,e)^{1/4}$. Fourier expansion of the two progressions, the geometric-series bound $\sum_{j\ne0,\,b\mid j}|\widehat U(j)|\ll(e/b)\log2e$, and $P\ge e\ge t^{0.499}$ give an error $O_h(e^{-1/4}\log^2e)=O(t^{-0.12})$.

*Forcing a product beyond the interval length.* Fix $e,r,P$ with $(e,n+r)=1$, put $\sigma=1$ if $r\le t/2$ and $-1$ otherwise, apply (2) with $A=-\sigma(n+r)$, and set
$$
M=\lfloor t/(16Pe)\rfloor,\qquad i_j=r+\sigma u(v+ej)\quad(M\le j<2M).
$$
These are distinct positions with $e\mid n+i_j$, and if $u=p$ is an assigned prime with $p\mid n+r$ then $p\mid n+i_j$. Let $H_j$ count $q\in B_1$ with $q\nmid u$, $q\mid n+i_j$, and $Z_b=M^{-1}\sum_j\binom{H_j}b$ for $9\le b\le18$. Under independent uniform residues, $\mathbb EZ_b\to(\log(23/22))^b/b!$ and $\operatorname{Var}Z_b=O(t^{-0.00022}+M^{-1})$. Each moment term depends on residues modulo a product $Q\le t^{0.00828}$ of at most 36 primes, so (2) transfers these estimates with total error $O(t^{-0.09})$. Chebyshev gives $Z_9\gg1$ and all $Z_b\ll1$ outside $O(Pt^{-0.00022})$ values of $u$. Writing $\binom H9^2$ as a nonnegative combination of $\binom Hb$, $9\le b\le18$, Cauchy–Schwarz gives $\gg M$ indices with $H_j\ge9$. For an assigned prime $u=p$ the smooth part then has exponent at least $0.499+0.4991+9(0.00022)=1.00008$, so $i_j\in E$.

*Summation.* Discard the two incomplete dyadic blocks of $B$ (weight $O(1/\log t)$). For each $e,P$ the union over $r\in C$ of the exceptional sets has size $O(Pt^{-0.00012})$, of total reciprocal weight $o(1)$. The retained pairs keep $\sum1/(ep)\gg_\eta1$, each contributing $\gg t/(ep)$ incidences counted in (1), a contradiction. $\square$

## 6. The obstruction for arbitrary CRT starts

The decisive quantifier is the centre in (2). With $r$ fixed, the bad integers $u$ number $O(Pt^{-0.00022})$ for each $e$. A general start may put $r_p\equiv-n\pmod p$ independently at every $p\in B$, giving order $P/\log P$ different centres in one block, and summing the exceptional bound over that many centres is useless. Letting $A=-\sigma(n+r_u)$ depend on $u$ destroys the Fourier calculation behind (2). The same difficulty arises in Theorem 2 if $b$ is allowed to vary with $d$.

A sufficient next estimate is the following. Assume, as Theorem 2 permits after passing to a subsequence, that the reciprocal sums there tend to zero uniformly in $a,b$ for each fixed $x$. For each $p$ in the full dyadic blocks of $B$ let $r_p$ be the least residue of $-n\bmod p$, keep pairs with $(e,n+r_p)=1$, and let $G(e,p)$ be the proportion of the $M$ indices above with $H_j\ge9$ for $u=p$, $r=r_p$. It would suffice to show that
$$
\sum_{e,p}\frac{G(e,p)}{ep}
$$
cannot tend to zero along such a sequence, since it is bounded by a constant multiple of the expectation in (1). **This is unproved.** Theorem 3 supplies it only for primes covered by at most $t^{0.0001}$ prescribed centres.

As a scope check, $n=t^3$ satisfies both necessary conditions for a putative counterexample. Each $an-b$ in Theorem 2 is a nonzero integer of size at most $t^4$, so the relevant sum is at most $4t^{-x}/x$; in Theorem 3 each $n+r$ has at most $4/0.4991$ prime factors in $B$, giving a sum $O(t^{0.0001-0.4991})$ over all allowed centres. Starts of polynomial height are handled by separate prior work cited in the README. The two restrictions supply no construction with sublinear $f$.
