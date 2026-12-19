# Excluding minimum modulus 13082

**Theorem (conditional).** Assume inequality (1) of Section 1, that is, the bound $1-Q+\widetilde{\mathbb E}V^*\le I_0^++L_{\rm fin}^++L_{\rm mid}^++L_{\rm tail}^+-G^--\Lambda^--R^-$ with the directed endpoints printed in [the MPFR log](mpfr.txt) and [the Arb log](arb.txt). Then every finite covering system of the integers with distinct moduli greater than one has a modulus at most 13081.

**Status.** Inequality (1) is taken from [Sonny's](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/blob/1114c5b51b0cd78d1145a5005fed5047445457e1/PROOF.md) unrefereed Theorem 1++, Corollary 3.2 and Sections 4–6, together with the seven numerical estimates at 13100 recorded in those two logs. No script in this directory recomputes those estimates; `check.py` and `oracle.py` check the extension *given* the printed endpoints (after verifying the hashes of the pinned certificate and logs). So the result is conditional on Sonny's argument and on the correctness of his computation of the endpoints. The computation can be repeated with `verify_mpfr.c` and `verify_arb.py` from the pinned repository, as described in the [README](README.md); that replay has not been done as part of this PR. The result is unrefereed.

There are eighteen new moduli between 13082 and the cutoff 13100 in [Sonny's proof](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/blob/1114c5b51b0cd78d1145a5005fed5047445457e1/PROOF.md). Only 13090 is 31-smooth. Set that one aside as in [Wright's deletion argument](https://github.com/d3lefts/d3lefts/blob/2652e8d15945e2c2caf46db946866679b7b11fd7/research/optimization/2026-12-16-replays/90a/ONE_PRIME.md). Put the other seventeen into the distortion comparison. Below the loss threshold, each changes the continuation value at a rate controlled by a second moment. For the infinite tail, averaging the cubic bound over a block of primes reduces its coefficient to less than 22% of its previous value.

## 1. The estimate used from earlier work

Take a putative cover with least modulus at least 13082. Work on its full CRT product, padding by unused primes if needed. Write $P$ for the primes through 31, $A$ for the union of the 31-smooth classes of modulus at least $K=13100$, and $Q$ for the Shearer lower bound on the uniform probability of avoiding $A$. Condition initially on avoiding $A$. At every later prime $p$ use Sonny's unchanged parameter $\delta_p$, and put $c_p=1/(1-\delta_p)$. For $q\in P$ put $c_q=1$.

In the comparison product take independent exponents with $\Pr(T_q\ge j)=c_q/q^j$ for $j\ge1$. Write $D_q=1+T_q$, $R_0=\prod_{q\in P}q^{T_q}$, $R_{<p}=\prod_{q<p}q^{T_q}$ and $h=\tau(R_{<p})=\prod_{q<p}D_q$. A tilde on expectation inserts Sonny's weight $W(\operatorname{supp} R_0)$ without normalization. Explicitly, use the activity $w_S=\sum_{d\ge K,\ \operatorname{supp}d=S}1/d$ for each nonempty $S\subseteq P$. Start with $Q_\emptyset=1$ and for $i\in U$ put

$$
Q_U=Q_{U\setminus\{i\}}-\sum_{i\in S\subseteq U}w_S Q_{U\setminus S},\qquad Q=Q_P.
$$

For $U=P\setminus T$ the weight is

$$
W(T)=Q_U-\sum_{q\in P,\ q<\min T}
\frac{Q_{U\setminus\{q\}}-Q_U}{q\prod_{r\in P,\ r\le q}(1-1/r)},
$$

with $\min\emptyset=\infty$. The finite checks give positive $Q_U$ and $W(T)$ and $\widetilde{\mathbb E}1=Q$. The recursion gives $W(T)\le Q_U\le1$.

For the avoidance ratio, let $P_U$ be the probability of avoiding just the events supported inside $U$. By independence on disjoint coordinates and a union bound on supports containing $i$,

$$
P_U\ge P_{U\setminus\{i\}}-\sum_{i\in S\subseteq U}w_S P_{U\setminus S}.
$$

Induct on $|U|$. Within $U\setminus\{i\}$ the induction hypothesis gives $P_{U\setminus S}/P_{U\setminus\{i\}}\le Q_{U\setminus S}/Q_{U\setminus\{i\}}$ by successive deletions. Substitution gives $P_U/P_{U\setminus\{i\}}\ge Q_U/Q_{U\setminus\{i\}}>0$, starting from $P_\emptyset=1$. This proves both $P_P\ge Q$ and the ratio estimate used in the weighted comparison.

At stage $p$ the original comparison input is

$$
a_p=\sum_{j\ge1}p^{-j}\#\{d\mid R_{<p}: dp^j\ge K\}.
$$

For a continuation $V$, denote its values at $D_p=d$ by $V_d$. Set

$$
B=\sum_{d\ge2}\frac{p-1}{p^d}(V_d-V_1),\qquad K_\rho V=V_1+\rho B.
$$

The joint Bellman update is $V_1+F_p(a,B)$, with

$$
F_p(a,B)=
\begin{cases}
\max\{B/(1-a),\,c_p(a-\delta_p+B)\},&0\le a<\delta_p,\\
c_p(a-\delta_p+B),&a\ge\delta_p .
\end{cases}
$$

Use zero terminal value, working up to a finite prime horizon containing all the relevant primes and at least $10^7$. Denote the value starting at 37 by $V^*$. The scalar update replaces $F_p$ by $c_p(a-\delta_p)_++c_p B$.

We use [Sonny's Theorem 1++, Corollary 3.2 and Sections 4–6](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/blob/1114c5b51b0cd78d1145a5005fed5047445457e1/PROOF.md), including the seven numerical estimates at **13100**. More precisely the bound before the covering contradiction is

$$
1-Q+\widetilde{\mathbb E}V^*
\le I_0^++L_{\rm fin}^++L_{\rm mid}^++L_{\rm tail}^+
-G^--\Lambda^--R^- .
\tag{1}
$$

Here $I_0=1-Q$. The three $L$ terms bound the scalar sum using $h/(p-1)$ for $a_p$. The terms $G,\Lambda$ restore excluded divisors and $R$ is the scalar minus joint value. The finite lower bound on $R$ uses future stages through 239999. Extending the horizon preserves that lower bound since the added scalar continuation is increasing, so its contribution to each $B$ is nonnegative and the propagated lower bounds use positive kernels. We use the normalized inequality in Corollary 3.2, multiplying through by $Q$.

The two sets of directed endpoints are in [the MPFR log](mpfr.txt) and [the Arb log](arb.txt). This proof uses those numerical inequalities as cited inputs. Sections 2 and 3 strengthen two individual terms of (1) before changing any comparison inputs.

## 2. Additional excluded divisors

For $n=R_0$ write $C_p(n)=\sum_{j=1,2}p^{-j}\#\{d\mid n:dp^j<K\}$. The $p$ summand in $G$ is the weighted expectation of

$$
c_p\min\{C_p(n),(h/(p-1)-\delta_p)_+\}.
$$

Every summand is nonnegative, so any subfamily gives a valid $G^-$. The pinned lower bound is $G^-=G_{\rm hi}+G_{\rm lo}$, printed as `G_p_lo`.

- $G_{\rm hi}$ (`G_p_hi_lo`, line 7 of [the MPFR log](mpfr.txt)) runs only over primes $K/16<p<K$. See [the guard `p > p_sig_thresh`, with `p_sig_thresh` $=\lfloor K/16\rfloor$](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/blob/1114c5b51b0cd78d1145a5005fed5047445457e1/verify_mpfr.c#L1413-L1450).
- $G_{\rm lo}$ (`G_p_lo_part`) covers the 130 primes $37\le p\le K/16$. For each of them it sums only over the list of $P$-smooth $n\le N_{\lim}=10^{10}$. See [the enumeration](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/blob/1114c5b51b0cd78d1145a5005fed5047445457e1/verify_mpfr.c#L1879-L1900) and [the sum over that list](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/blob/1114c5b51b0cd78d1145a5005fed5047445457e1/verify_mpfr.c#L1999-L2086).

So for $37\le p\le K/16$ and every $n>N_{\lim}$, the pair $(p,n)$ contributes exactly zero to $G^-$; it is not bounded, it is absent. The Arb route has the same split: `p_sig_thresh` and the list bounded by `N_lim` in `verify_arb_flint.c` (lines 641–651, 861–929 and 1261–1268).

Take $10^{10}<n\le10^{13}$. Each counted divisor is at most 354, strictly below $\sqrt n$. Pairing with $n/d$ gives $C_p(n)\le\tau(n)/(2(p-1))$. If $\tau(n)\ge2\delta_p(p-1)$, then $h\ge\tau(n)$ makes the minimum exactly $C_p(n)$. Hence we may subtract an additional

$$
E=\prod_{q\in P}(1-1/q)
\sum_n\frac{W(\operatorname{supp}n)}n
\sum_{\substack{37\le p\le K/16\\2\delta_p(p-1)\le\tau(n)}} c_p C_p(n)
>0.000088465440,
$$

where the outer sum runs over the 3,745,563 integers in that interval supported on $P$. All dropped terms are nonnegative.

$E$ does not overlap $G^-$. Each pair $(p,n)$ in $E$ has $37\le p\le K/16$ and $n>10^{10}=N_{\lim}$, and the previous paragraph shows that $G^-$ gives every such pair weight zero. So $G^-+E$ is still a sum of distinct nonnegative summands of $G$, and $G^-+E\le G$. This credit uses the scalar sum alone, independently of the states charged to $R$.

## 3. Averaging the cubic inequality

Write $Y=h$ at a prime $p>10^7$ and $x=\delta_p(p-1)$. For $t>0$ let $\phi(t)=27(t-1)_+/(4t^3)$. The usual cubic inequality uses only $\phi\le1$ in

$$
(Y-x)_+=\frac{4Y^3}{27x^2}\phi(Y/x).
$$

For any $z>0$,

$$
\sum_{j\ge0}\phi(2^j z)\le\max_{t\ge1}
\left(\frac9{t^2}-\frac{54}{7t^3}\right)=\frac{49}{27}.
$$

Indeed, start at the first $2^jz\ge1$ and sum the geometric series. The maximum occurs at $9/7$.

Weight the comparison law by $WY^3$ and normalize. The variables $D_q$ for $1000<q\le10^7$ are still independent, each tilted by $D_q^3$. They are independent of the remaining coordinates, since $W$ involves only $P$. Write $M_q=1+c_q(7q^2-2q+1)/(q-1)^3=\mathbb E D_q^3$. The tilted probabilities of 1 and 2 are

$$
u_q=\frac{1-c_q/q}{M_q},\qquad v_q=\frac{8c_q(q-1)}{q^2 M_q}.
$$

Condition on the remaining coordinates. If every variable in the block is 1 or 2, then $Y/x=2^jz$ with $z$ fixed. The mass of the event with exactly $j$ twos is the coefficient $b_j$ of $s^j$ in $\prod_q(u_q+v_qs)$. Thus a uniform bound for the conditional mean of $\phi$ is

$$
\rho=\sum_q(1-u_q-v_q)+\frac{49}{27}
\left(\prod_q u_q\right)\max_{j\ge0}\frac{(\sum_q v_q/u_q)^j}{j!}.
$$

The first term is a union bound. The second bounds every coefficient by expanding the power and discarding repeated indices. The maximizing index can be taken as the floor of the sum of the odds. With upward rounding of the odds, use the maximizing index for the rounded sum. This gives $\rho<0.218637$. Independently, lower bounds $\ell_j$ on $b_j$ through degree 31 give the alternative bound $1-\sum\ell_j+(49/27)\max\ell_j<0.216766$. The unrepresented mass costs at most one per unit.

Consequently we may replace $L_{\rm tail}^+$ in (1) by $0.219L_{\rm tail}^+$ or use either smaller verified factor with its corresponding log. This multiplies the entire cubic majorant, since the argument holds at every prime beyond $10^7$. The multiplier applies to the printed $L_{\rm tail}^+$ only because that number is at least the cubic majorant of Section 5. Both programs check this directly (Section 5).

## 4. Putting the seventeen classes into the comparison

Delete the possible class of modulus $13090=2\cdot5\cdot7\cdot11\cdot17$, retaining the ambient LCM. Each other $n$ from 13082 through 13099 has a distinct largest prime $p\ge37$ of exponent one. Write $n=mp$. Enlarge the comparison input at $p$ by $\mathbf1_{m\mid R_{<p}}/p$ whether or not the cover uses $n$. Call the resulting value $V^+$. The initial avoidance event and weights are unchanged.

### Why the comparison still applies

The comparison for the remaining classes is
$\sum_{p\ge37}\mu_p(B_p)\le\widetilde{\mathbb E}V^+/Q$, where $B_p$ is the union assigned to $p$ and $\mu_p$ is the distorted measure at that stage. Here are details of the application of [Iqbal, Theorem 2](https://github.com/abdulrahimiqbal/verified-world-records/blob/00d4e4acac99c86358b61959a5b7b0019b10a453/examples/covering_90a/PROOF.md) and Sonny's Theorem 1++.

On a fibre with actual covered proportion $\alpha$, the transition has density bounded by $\rho=1/(1-\min(\alpha,\delta_p))$ and gives $B_p$ mass $c_p(\alpha-\delta_p)_+$. Every future condition of depth $e\ge1$ on this coordinate has probability at most $\rho p^{-e}$. The lemma below bounds the expected continuation by $K_\rho V$. Together with the loss this is at most $V_1+F_p(\alpha,B)$. Then increase $\alpha$ to the sum of reciprocal prime powers over compatible classes, which is allowed because the bound is increasing in $a$ (part (d)). The sum may exceed one, and the affine branch remains valid there.

**Setting.** Fix $p$ and the coordinates below $p$. The state $x$ is the field of comparison inputs at all later stages, viewed as a function of the later exponents $D_r$, $r\ge p$. Call an increment *admissible* if it is nonnegative and nondecreasing in each later exponent, and write $x\le y$ when $y-x$ is admissible. The admissible increments form a convex cone.

Two kinds of admissible increment matter here.

- The enlargement $\mathbf 1_{m\mid R_{<q}}/q$ at a later stage $q$, because the event $m\mid R_{<q}$ only grows with the exponents.
- The difference $x_d-x_1$, where $x_d$ is the restriction of the field to $D_p=d$. It counts the extra divisors involving $p$, and that set only grows with every exponent. So the levels are nested: $x_1\le x_2\le\cdots$.

Write $V_d(x)=V(x_d)$ for the continuation after $D_p=d$. Call $V$ *good* if two conditions hold:

- it is increasing under every nonnegative increment;
- $V(x+u)-V(x)\le V(y+u)-V(y)$ whenever $u$ and $y-x$ are admissible.

The zero terminal value is good. If $u$ is admissible, its restriction $u_d$ is admissible and $u_d-u_1\ge0$. So each $x\mapsto V_d(x)$ is good when $V$ is.

**Lemma.** Let every $V_d$ be good. Fix $a\ge0$ and $0\le\rho\le c_p$. Then:

- **(a)** $K_\rho V$ is a positive average of the $V_d$.
- **(b)** $V_1$ and $B$ are increasing along admissible increments, and so is $K_\rho V$.
- **(c)** $V_1+F_p(a,B)$ is good.
- **(d)** The function in (c) is increasing in $a$, and it is good jointly in $a$ and $x$.

*Proof of (a).* From $\sum_{d\ge2}(p-1)p^{-d}=1/p$,

$$
K_\rho V=\Bigl(1-\frac\rho p\Bigr)V_1+\rho\sum_{d\ge2}\frac{p-1}{p^d}V_d .
$$

The weights add to one. They are nonnegative because $\rho\le c_p<p$, and $c_p<p$ is the same as $\delta_p<1-1/p$. That inequality is part of the pinned domain checks and is rechecked as $(b-a)p>b$ in `perturb.py`. So $K_\rho V$ is a weighted average of the $V_d$.

The tail-sum identity

$$
\sum_{e\ge1}p^{-e}(V_{e+1}-V_e)=\sum_{d\ge2}\frac{p-1}{p^d}(V_d-V_1)
$$

shows where $K_\rho V$ comes from. When $d\mapsto V_d$ is increasing, a law with $\Pr(D_p\ge1+e)\le\rho p^{-e}$ gives an expected continuation of at most $K_\rho V$. With several future conditions on this coordinate, follow [Dai, Li, Li and Yi, Lemma 2.5](https://arxiv.org/pdf/2611.15110v1#page=6):

- Stack the indicators as nested events.
- Order them by decreasing marginal probability and add their nonnegative input vectors in that order.
- On a hit, the increment of a good function is at most its increment with all the earlier indicators present.

Taking expectations gives exactly the nested bound. Raising each probability to its bound $\rho p^{-e}$ gives $K_\rho V$.

*Proof of (b).* Let $u$ be admissible. Then

$$
V(x_d+u_d)-V(x_1+u_1)\ \ge\ V(x_d+u_1)-V(x_1+u_1)\ \ge\ V(x_d)-V(x_1).
$$

The first step uses monotonicity, because $u_d-u_1\ge0$. The second uses the increment property with the admissible increment $x_d-x_1$ at the bases $x_1\le x_1+u_1$. So each $V_d-V_1$ is increasing along admissible increments, and hence so is $B$. $V_1$ is increasing by monotonicity, and $K_\rho V$ is increasing by (a).

*Proof of (c).* There are two branches:

$$
M_1=V_1+\frac{B}{1-a}=K_{1/(1-a)}V,\qquad
M_2=c_p(a-\delta_p)+K_{c_p}V .
$$

When $a<\delta_p$, $1/(1-a)<c_p$, so both kernels satisfy (a). A positive average of good functions plus a constant is good, so $M_1$ and $M_2$ are good. Their difference

$$
M_2-M_1=c_p(a-\delta_p)+\Bigl(c_p-\frac1{1-a}\Bigr)B
$$

has a nonnegative coefficient on $B$, so it is increasing by (b).

Now let $x\le y$ and let $u$ be admissible. Suppose branch $i$ attains the maximum at $x+u$ and branch $j$ attains it at $y$. It suffices to show

$$
M_i(x+u)+M_j(y)\le M_{\min(i,j)}(x)+M_{\max(i,j)}(y+u),
$$

because the right side is at most $\max(x)+\max(y+u)$.

- If $i=j$, this is the increment property of $M_i$.
- If $i=1<j=2$, compare the $u$ increments: $M_1(x+u)-M_1(x)\le M_1(y+u)-M_1(y)\le M_2(y+u)-M_2(y)$. The first step uses that $M_1$ is good, the second that $M_2-M_1$ is increasing.
- If $i=2>j=1$, compare the $y-x$ increments: $M_1(y)-M_1(x)\le M_1(y+u)-M_1(x+u)\le M_2(y+u)-M_2(x+u)$.

So $\max(M_1,M_2)$ is good. Monotonicity is immediate. When $a\ge\delta_p$ only the affine branch $M_2$ is present, and it is good by (a).

The increment property is claimed only for admissible increments, which raise $V_1$ and $B$ together. It is not claimed for arbitrary nonnegative directions, along which $B$ can decrease.

*Proof of (d).* For fixed $B$, both branches are convex and increasing in $a$. They agree at $a=\delta_p$, where both equal $c_pB$. Just below $\delta_p$ the maximum has slope $c_p^2B$ if $c_pB\le1$ and slope $c_p$ otherwise, and above $\delta_p$ the slope is $c_p$. So $F_p$ is increasing and convex in $a$.

Now fix $a<\delta_p$ and view $F_p$ as a function of $B$. The two branches cross at $B=1-a$. The slope is $1/(1-a)$ below the crossing and $c_p$ above it. As $a$ grows, the lower slope $1/(1-a)$ grows and the crossing $1-a$ moves down, so every increment in $B$ grows with $a$. For $a\ge\delta_p$ the slope is the maximal value $c_p$. These are the mixed increments.

For a joint increment $(s,u)$ with $s\ge0$ and $u$ admissible, write

$$
f(a+s,x+u)-f(a,x)=[f(a+s,x+u)-f(a,x+u)]+[f(a,x+u)-f(a,x)].
$$

Here $f=V_1+F_p(a,B)$. The first bracket increases in the base point: in $a$ by convexity, and in $x$ by the mixed increments together with (b). The second bracket increases in $x$ by (c), and in $a$ by the mixed increments, because $B(x+u)\ge B(x)$.

By induction from the zero terminal value every continuation is good, so the stacking step in (a) is valid at every stage.

With the lemma, backward induction followed by the initial Shearer comparison therefore works with the enlarged list. Stacking replaces congruences by divisor tests. Distinctness gives at most one contribution per modulus, so the enlarged inputs dominate the resulting sums. One can first work with the finite family and then enlarge the allowed divisors by monotonicity. The scalar moment bounds below control all series. The deleted class has conditional mass at most $1/(13090Q)$, since all later kernels preserve the initial marginal. Thus coverage requires

$$
1\le 1-Q+\widetilde{\mathbb E}V^+ +1/13090 .
\tag{2}
$$

### Cost of a change at one prime

Make the changes one at a time. Fix the continuation at the stage being changed. The slope in $a$ of $F_p(a,B)$ is at most $c_p$, and below $\delta_p$ it is at most $c_p\min(1,c_p B)$. Indeed, on the reciprocal branch $B\le1-a$ gives $B/(1-a)^2\le\min(c_p,c_p^2B)$, and on the affine branch below threshold $B\ge1-a$ gives $c_pB\ge1$. The function is continuous at switches.

If $m\mid R_{<p}$, even the enlarged input is at most
$h/(p-1)-(\tau(m)-1)/p$. Every proper divisor $d$ of $m$ gives $dp<13082$, hence is still excluded. Define

$$
H_p=(p-1)(\delta_p+(\tau(m)-1)/p),\qquad
b_q=\frac{3q-1}{(q-1)^2},\qquad
U_p=\sum_{q>p}\frac{c_q}{4\delta_q(q-1)^2}
\prod_{p<r<q}(1+c_r b_r).
$$

For any intermediate list, $V_d\le h^2d^2 U_p$. To see this, dominate the joint update by the scalar one, use $a_q\le\tau(R_{<q})/(q-1)$ and $(s-\delta)_+\le s^2/(4\delta)$, and take expectations with $\mathbb E D_q^2=1+c_q b_q$. Dropping the negative term in $B$ gives $B\le h^2(b_p+1/p)U_p$, using $\sum_{d\ge2}(p-1)d^2/p^d=b_p+1/p$.

The local increase is therefore at most

$$
\frac{c_p}{p}\mathbf1_{m\mid R_{<p}} f_p(h),\qquad
f_p(h)=
\begin{cases}
\min\{1,c_p h^2(b_p+1/p)U_p\},&h<H_p,\\
1,&h\ge H_p .
\end{cases}
$$

This majorant is increasing in each earlier exponent. At an earlier stage the increase in a maximum is bounded by the maximum increase of a branch. Both branch kernels have $\rho\le c_q$, so the expectation of an increasing majorant is largest under $K_{c_q}$. Averaging preserves its monotonicity in the remaining coordinates. Iterating and using $0<W\le1$ proves that the increase in the **unnormalized** expectation is at most

$$
J_n=\frac{c_p}{n}\prod_{\substack{r\mid m\\r\ge37\ {\rm prime}}}c_r
\ \mathbb E[f_p(h)\mid m\mid R_{<p}].
\tag{3}
$$

For $r^e\parallel m$, $e>0$, the conditional exponent is $e$ plus an ordinary geometric exponent with survival $r^{-j}$, including when $r=37$. All other coordinates retain their laws. Both programs sum lower bounds on the saving $1-f_p(h)$ by multiplying the independent divisor counts and discarding states beyond its support. Every discarded probability receives full cost. All bounds on $U_p$ round up and the probabilities used for savings round down.

## 5. Both infinite tails

Let $N=\pi(10^7)=664579$, $\delta=511/1000$ and $c=1000/489$. [Dusart, Proposition 6.7, p. 8](https://arxiv.org/pdf/1002.0442#page=8) gives $p_j>j(\log j+\log\log j-1)$ here since $\log\log j>2.1$. Proposition 6.6 in that version gives an upper bound. For the lower bound we use

$$
\log N>6703/500,\qquad \log\log N>519/200,\qquad
6703/500+519/200-1>15+1/N.
$$

Indeed, summing the exponential series through degree $k$ and bounding the remaining terms by the first omitted term divided by $1-x/(k+2)$ gives $e^{6703/500}<N$ at $k=64$ and $e^{519/200}<6703/500$ at $k=24$. Thus $p_j-1>15j$ for $j>N$.

For $q>10^7$, $qb_q<3.001$ and $q(M_q-1)/c<7.001$ by substitution, using $q/(q-1)\le1+10^{-7}$. With $\alpha_i=c\,a_i/15$ for $a_2=3.001$, $a_3=7.001$, the moment growth from $N+1$ through $j-1$ is at most

$$
\prod_{N<k<j}(1+\alpha_i/k)
\le \exp(\alpha_i\log(j/N))=(j/N)^{\alpha_i}.
$$

Since $\alpha_i<i-1$, integrating $t^{\alpha_i-i}$ from $N$ to infinity bounds the corresponding series. For the quadratic recurrence this gives the initial upper bound at $10^7$

$$
\frac{c}{4\delta\,225\,N(1-\alpha_2)} < \frac1{50000000}.
$$

Going backwards, at each prime $q$ record the current $U_q$ and replace it by $c_q/(4\delta_q(q-1)^2)+(1+c_q b_q)U_q$. For the cubic calculation put $M=\widetilde{\mathbb E}[(\prod_{q\le10^7}D_q)^3]$. The same integral gives the parent majorant

$$
T_3=\frac{4c M}{27\delta^2\,225\,(30-7.001c)N^2}.
\tag{4}
$$

Section 3 multiplies this by the verified factor. The tail estimate holds for arbitrary largest prime and exponent.

**The printed $L_{\rm tail}^+$ is at least $T_3$.** The coordinates are independent and $W$ involves only $P$, so

$$
M=\Big(\sum_{T\subseteq P}W(T)\prod_{q\in T}\frac{8q^3-5q^2+4q-1}{q(q-1)^3}\prod_{q\in P\setminus T}\frac{q-1}q\Big)
\prod_{37\le q\le10^7}M_q .
$$

Here $M_q=1+c_q(7q^2-2q+1)/(q-1)^3$ as in Section 3. For $q\in P$, $(8q^3-5q^2+4q-1)/(q-1)^3=\mathbb E[D_q^3\mid T_q\ge1]$, which equals $(q-1)\sum_{t\ge1}(t+1)^3q^{-t}$. [Sonny's program](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/blob/1114c5b51b0cd78d1145a5005fed5047445457e1/verify_mpfr.c#L1824-L1856) computes $L_{\rm tail}^+$ as the rational prefactor in (4), rounded up, times an upward-rounded product for $M$.

Both checkers recompute $M$ from the pinned certificate and do not use Sonny's moment.

- **`check.py`** sums the $P$ factor exactly over $2^{11}$ supports, using the Shearer weights from `smooth.py`. It then multiplies by the 664,568 factors $M_q$, rounding the integer numerator up at scale $2^{512}$ after each step.
- **`oracle.py`** sums the $P$ factor exactly, using the weights from `smooth_oracle.py` and $\sum_{t\ge1}(t+1)^3x^t=(1+4x+x^2)/(1-x)^4-1$. It then multiplies the same factors at scale $2^{600}$, with its own prime sieve.

Each then evaluates (4) exactly and requires $T_3\le L_{\rm tail}^+$ for its own log. Both programs print the slack $L_{\rm tail}^+-T_3$ in units of $2^{-256}$. It is a few hundred units for each log, so $T_3$ is the quantity Sonny rounded up. Two negative controls are rejected: lowering $L_{\rm tail}^+$ by one part in $10^9$, and raising the first distortion parameter by one unit.

## 6. Contradiction

The two implementations independently give the following outward bounds. The first two entries refer to the directed numbers in (1).

| Quantity | Rational bound |
| --- | --- |
| Sum on the right of (1) | $<0.999885171263$ |
| Printed cubic majorant $L_{\rm tail}^+$ | $>0.000173715890$ |
| Multiplier on that majorant | $<0.219$ |
| Additional excluded divisors $E$ | $>0.000088465440$ |
| $1/13090+\sum J_n$ for the other seventeen | $<0.000335173962$ |

The lower comparison for the printed majorant bounds how much of the **printed sum** can be removed. Neither calculation needs a lower bound on the true tail. Combining (1)–(3), coverage would give

$$
\begin{aligned}
1&<0.999885171263-0.781\cdot0.000173715890\\
&\quad-0.000088465440+0.000335173962\\
&=0.99999620767491.
\end{aligned}
$$

This contradiction excludes every minimum modulus at least 13082.
