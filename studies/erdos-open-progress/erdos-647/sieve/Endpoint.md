# Endpoint lower bound for the truncated test

This argument combines a relative sieve for a prescribed pattern of prime factors with inclusion-exclusion stopped according to the product of hits. The transfer argument is given explicitly, since applying a separate absolute error bound to every subset would lose the endpoint. The proof uses [Mertens' theorems](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html), Chebyshev's prime count bound, Bertrand's postulate and the elementary divisor inequalities in [Growing.md](Growing.md).

**Theorem.** For some absolute $c,C>0$ and all sufficiently large $X$, put $L=\log X$, $B=\exp Y$, $K=\lfloor Y^4\rfloor$. Allow any sufficiently large $Y\le c\sqrt L$. There are at least $X\exp(-CY)$ integers $n\in(X,2X]$ satisfying all three conditions

* $2\tau_B(n-k)\le k+2$ for $1\le k<n$,
* $2\tau(n-k)\le k$ for $L^3<k<n$,
* $\tau(n-1)\ge4$.

Here $\tau_B$ counts the divisors supported on primes up to $B$ with unrestricted multiplicities. Together with [AP.md](AP.md) this gives matching orders of the exponent, up to constants, for the number of false positives throughout this range, including the endpoint. The same orders hold for the weaker tests using all divisors up to $B$ or a single squarefree divisor up to $B$. It does not bound the number of genuine barriers from below.

## 1. Small prime configurations

Let $J=\lceil Y^{7/4}\rceil$, $H=2J$, and fix a prime $B<q\le 2\lceil B\rceil$. Work modulo $Mq$ with $M=\prod_{p\le H}p^{e_p}$ where $p^{e_p}$ is the least power greater than $H^4$. Then $\log(Mq)=O(H)=o(L)$. Fix $n=1\pmod q$ and $n=0\pmod {p^{e_p}}$ for $p\le Y$. For $Y<p\le H$ choose independent uniform residues modulo $p^{e_p}$ avoiding $n\equiv i\pmod p$ for $1\le i\le Y/2$. The allowed configurations occupy at least $\exp(-O(Y))$ of the complete classes modulo $Mq$. Indeed $\sum_{Y<p\le H}1/p=O(1)$ and the powers fixed for $p\le Y$ have product $\exp(O(Y))$.

For a configuration $a$ let

$$
 t_k=\prod_{p\le H}(1+\min(e_p,v_p(a-k))),\qquad 1\le k\le J
$$

where the valuations may be infinite. With probability $1-o(1)$ no valuation at these shifts reaches the cap. This is automatic for $p\le Y$, and the other prime powers have total union bound $2HJ/H^4$. Also $t_k=\tau(k)$ for $k\le Y/2$. At any fixed $k\le J$, $t_k$ is stochastically bounded above by $\tau(k)D_0$, where $D_0$ is the product of independent $(1+V_p)$ over $Y<p\le H$ with $\Pr(V_p\ge a)=2p^{-a}$ for $a\ge1$. Indeed the allowed fraction at each prime is at least $1/2$. Every fixed positive moment of $D_0$ is $O(1)$ by Euler product expansion. Consequently $2t_k\le k+2$ simultaneously with probability $1-o(1)$, using $2\tau(k)\le k+2$ for $k\le Y/2$ and the bound $\tau(k)\le 2\sqrt k$ followed by the fourth moment and a union bound for $k>Y/2$.

We use the elementary estimate, for $z\ge1$,

$$
 \#\{k\ge1:k\le z\tau(k)\}\ll z\log(2z). \tag{1}
$$

Such $k$ are at most $4z^2$. Group their largest prime $p$ for $k>1$ into intervals $(\sqrt w,w]$ for $w=(4z^2)^{2^{-j}}$, $j\ge0$, $w\ge2$. Write $k=pm$. Then $p\le2z\tau(m)/m$, and all prime factors of $m$ are at most $w$. For each $m$ the number of choices of $p$ is $O(z\tau(m)/(m\log w))$ by Chebyshev. Summing uses $\prod_{p\le w}(1-1/p)^{-2}\ll(\log w)^2$, giving $O(z\log w)$ for this interval and (1) by geometric summation.

## 2. Shift restrictions above $H$

The ideal model consists of independent uniform prime-adic coordinates for $H<p\le B$. At each such prime inspect shifts $1\le i\le h_p$, where $h_p=J$ for $p\le2K$, $h_p=K$ for $p>2K$. Thus $h_p\le p/2$. For shift $i$ let $f_i$ be the product of the prime powers dividing $n-i$ at its inspected primes. Define the failure events

$$
 F_i=\begin{cases}
 \{2t_i\tau(f_i)>i+2\},&i\le J,\\
 \{\tau(f_i)>i^{1-\epsilon}\},&J<i\le K .
 \end{cases}
$$

Here $\epsilon>0$ is a sufficiently small absolute constant. Write $E$ for no failures. In some applications an arbitrary set of primes in $(H,B]$ is deleted from inspection.

After any history of full earlier shift records, independent coordinates remain at unoccupied primes and the conditional probabilities of $v_p(n-i)\ge a$ at a newly inspected shift are at most $p^{-a}/(1-h_p/p)$. Occupied primes cannot be used again at any other inspected shift. Let $Z_p$ be independent with tails $\Pr(Z_p\ge a)=p^{-a}/(1-h_p/p)$ for integers $a\ge1$. Put $D=\prod(1+Z_p)$, $G=\prod p^{Z_p}$ over all $H<p\le B$. This model dominates all the new shift records coordinatewise in the stochastic order, including when some primes are deleted. For fixed $s\ge0$,

$$
 \mathbb E[G^{1/Y}D^s]\ll_s (Y/\log Y)^{2^s-1}. \tag{2}
$$

Indeed the local factor is $1+(2^sp^{1/Y}-1)/p+O_s((1+h_p)/p^2)$ by summing over valuations, since $p^{1/Y}\le e$. The error sums to $O_s(1)$ as $\sum h_p/p^2=O(1)$. Also $\sum_{p\le B}(p^{1/Y}-1)/p\ll Y^{-1}\sum_{p\le B}(\log p)/p\ll1$. Mertens' theorem proves (2).

Define $w_i$ by replacing $\tau(f_i)$ by $D$ in $F_i$ and taking the expectation of its indicator times $G^{1/Y}$. Thus $w_i$ bounds the conditional expectation of $f_i^{1/Y}{\bf1}_{F_i}$. The unweighted failure probability with $D$ is denoted by $r_i\le w_i$.

For $i>J$ take $s>1$ just above 1, and then $\epsilon>0$ small, so that $s(1-\epsilon)>1$ and

$$
 2^s-1+\tfrac74(1-s(1-\epsilon))<1.
$$

This is possible since the derivative at $s=1,\epsilon=0$ is $2\log 2-7/4<0$. Then (2) and Markov give $\sum_{i>J}w_i=o(Y)$ and $\max_{i>J}w_i=o(1)$.

For $i\le J$ average over the small prime configurations. By (1), stochastic domination and independence,

$$
 \mathbb E_a\sum_{i\le J}w_i
 \ll \mathbb E[G^{1/Y}D D_0\log(4D D_0)]\ll Y .
$$

For the last inequality $x\log x\le(\log Y)x^{1+1/\log Y}$ for $x\ge1$, and (2) is uniform on $1\le s\le2$. Moreover $r_i>1/2$ implies $i\ll Y^{2(\sqrt2-1)}t_i$ by (2) with $s=1/2$. The expected number of such indices is $O(Y^{2(\sqrt2-1)}\log Y)$ by (1). Hence with probability bounded below, simultaneously

$$
 \sum w_i\le C_0 Y,\qquad \#\{i:r_i>1/2\}\le Y/\log Y, \tag{3}
$$

and the small prime caps and inequalities of Section 1 hold. This follows from Markov by fixing $C_0$ sufficiently large. On these configurations $1-r_i\ge\Pr(D=1)\gg(\log Y)/Y$, by the Euler product, since no hit suffices. By exposing records successively the ideal probability $P$ of $E$ with no primes deleted satisfies

$$
 P\ge\prod_i(1-r_i)\ge\exp(-C_2Y).
$$

Deleting primes dividing an integer $d$ only increases this probability and raises it to at most $P W(d)$, where $W(d)=\prod_{p\mid d, H<p\le B}(1-h_p/p)^{-1}$. Indeed the deleted coordinates may independently be required to have no hit.

## 3. Relative transfer and a stopping rule

Fix any constant $\delta>0$. Sample a uniform segment of $N\ge X^\delta$ terms in a progression of step coprime to all remaining inspected primes and with every $n>K$. We show, for $c>0$ sufficiently small and all configurations satisfying (3), that the probability of $E$ in this progression differs from its ideal value by $O(\exp(-(C_2+1)Y))$. This is uniform in all deletions and the thresholds are fixed during the transfer.

**Relative estimate for records.** Fix constants $R_0,D_1,A_1>0$. Inspect any at most $R=\lceil R_0Y\rceil$ specified shifts, in increasing order, either completely or stopping during the last shift. Use a fixed order of primes and reveal valuations one digit at a time until the first nondivisibility. A record or prefix specifies hits with cumulative product $f\le\exp(D_1Y^2+Y)$, and missed tests. At each prime with a hit the record imposes the congruence modulo its revealed power, and possibly excludes the next valuation digit. Earlier misses there are automatic since the inspected residues are distinct. At each unoccupied prime the record excludes at most $R$ residues modulo that prime. Thus its ideal mass is $f^{-1}\prod_p(1-\alpha_p)$, with $\alpha_p\le R/p$ the conditional excluded fractions. This describes each possible exact record, including any record stopped immediately after a positive test.

For each block $Y2^{-l-1}<\log p\le Y2^{-l}$, $l\ge0$, the sum of the $\alpha_p$ is $O(R)$ by Mertens, and $\alpha_p\le1/2$ for large $Y$. Hence the block pass probability is at least $e^{-C_3R}$. Use the upper and lower Bonferroni polynomials of consecutive even and odd orders $m,m-1$, where $m$ is an even integer just above $C_4Y$. Their ideal difference, conditional on $f$, is at most $(C_3'R)^m/m!$. Taking $C_4$ large relative to $R_0,A_1$, the difference divided by the block pass probability is at most $e^{-(A_1+2)Y}$. For all blocks together use the product of upper polynomials as majorant. Subtract from it the sum of each block's difference times the upper polynomials of all the other blocks to obtain a minorant, valid by telescoping and nonnegativity of the upper polynomials. Since there are $O(\log Y)$ blocks, conditional independence gives relative ideal errors $O(e^{-(A_1+1)Y})$.

In a block, after specifying residues, at most $(1+R\exp(Y2^{-l}))^m$ terms are needed in each polynomial, up to a harmless factor of 2. Every monomial together with $f$ is one congruence, hence has progression probability within $1/N$ of the ideal one. The logarithm of the total number of terms is $O_{R_0,A_1}(Y^2+Y(\log Y)^2)$. The ideal mass of the record is at least $\exp(-D_1Y^2-Y-O(R\log Y))$. Taking $c$ sufficiently small since $Y^2\le c^2\log X$, each such record has relative probability error $O(e^{-A_1Y})$. This holds equally for disjoint unions of qualifying records.

**Stopping in the outer expansion.** Use the identity

$$
 \prod_{i>j}(1-{\bf1}_{F_i})
 =1-\sum_{i>j}{\bf1}_{F_i}\prod_{l>i}(1-{\bf1}_{F_l}),
$$

starting at $j=0$. Every recursive branch selects shifts in increasing order. At a new shift, stop immediately if the cumulative hit product first exceeds $\exp(D_1Y^2)$, even during its valuation queries. The overshoot is at most a factor $B$. At such a leaf discard the term with error bounded by the indicator of this crossing and all previous selected failures. No later shifts are selected on this branch. Otherwise check this failure completely, and stop also at depth $R$, bounding the residual term by the indicator of all $R$ failures. The retained terms are the signed indicators of failure sequences with no crossing of depths below $R$ including the empty one. This decomposition follows recursively from the identity, partitioning each newly selected failure by its crossing event before expansion of the remaining product.

Under the ideal law the sum of probabilities of the retained terms is at most $\prod(1+w_i)\le e^{C_0 Y}$ by sequential conditional expectation. The depth-$R$ error is bounded by $(C_0Y)^R/R!$. At a crossing, the completed earlier failures contribute at most the product of their $w_i$ to the expectation weighted by the previous factors to power $1/Y$. The current full factor to this power has conditional expectation $O(1)$ by (2) with $s=0$, and dominates the stopped factor. Markov thus bounds the total crossing error by

$$
 O(K)\exp((C_0-D_1)Y).
$$

There are at most $K$ choices of the crossing shift after any previous sequence. No multiplicity for further shifts occurs. The errors and retained terms are all controlled by the relative estimate above, using the disjoint prefixes for each crossing. Choose $R_0,D_1,A_1$ large enough in that order and finally $c$ small, obtaining the claimed transfer. In particular $\log K=o(Y)$.

## 4. Adding the remaining inequalities

For a configuration $a$ (including its fixed residue at $q$) write $g=(d,Mq)$. Work in its progression modulo $Mq$. For any fixed $\theta<1$, $d\le(2X)^\theta$, the transfer gives

$$
 \Pr_a(E,\ d\mid n-k)\ll P\, {\bf1}_{g\mid a-k}\frac gd W(d). \tag{4}
$$

Indeed impose the congruence on $d$, then delete its prime factors from inspection. The resulting progression contains at least $X^{(1-\theta)/2}$ terms when compatible. Its step is coprime to all remaining primes. The cost of the congruence is $O(g/d)$ and the ideal deletion bound and transfer apply.

We detail the averaging over configurations to avoid any assumption that $P$ is constant. For $v>1$ define the multiplicative $a_v$ by $a_v(p^j)=(j+1)^v-j^v$ for $j\ge1$, $a_v(1)=1$, and set $\theta_v=1-2^{-v-1}$. As in [Growing.md, Eq. (2)](Growing.md), $\tau(m)^v\ll_v\sum_{d\mid m,d\le m^{\theta_v}}a_v(d)$. In fact, under the normalized divisor weights the mean lost exponent for a prime with exponent $e$ is $\sum_{h=1}^e(h/(e+1))^v\ge e/2^v$ by Jensen, and Markov applied to $\log d$ gives the inequality.

Let $m_k$ be the part of $n-k$ supported on primes up to $Z$. For $\lambda>1$ and $J_0\ge1$, the expectation
$\mathbb E_a[{\bf1}_E\sum_{J_0<k<n}\tau(m_k)^v/k^\lambda]$ **within the progression** is at most $O_v(P)$ times

$$
 B_a=\sum_{d\le(2X)^{\theta_v},\ P^+(d)\le Z}
 \frac{a_v(d)W(d)}d\sum_{k>J_0}\frac{g\,{\bf1}_{g\mid a-k}}{k^\lambda},
$$

where $P^+(1)=1$ and otherwise $P^+(d)$ denotes the largest prime factor. This follows from (4) by nonnegativity. Over the original random **configurations**, with no good-event conditioning, put $g_0$ equal to the part of $g$ on primes at most $Y$. Then the mean of $g\,{\bf1}_{g\mid a-k}$ is at most

$$
 q^{{\bf1}_{q\mid d}} g_0\,{\bf1}_{g_0\mid k}
 \prod_{Y<p\le H}(1-\lfloor Y/2\rfloor/p)^{-1}
 \quad\text{with the product restricted to }p\mid g .
$$

At $q$ we simply bound the indicator of compatibility by 1, at a cost of $q$ when $q\mid d$. Each local loss at $Y<p\le H$ is at most $1+Y/p$. Since $g_0\sum_{k>J_0,g_0\mid k}k^{-\lambda}\ll_\lambda J_0^{1-\lambda}$, the mean of $B_a$ is $\ll_{v,\lambda} J_0^{1-\lambda}(\log(2Z))^{2^v-1}$. Indeed the Euler product has main logarithm $(2^v-1)\sum_{p\le Z}1/p$, with bounded error from higher powers and from $\sum_{Y<p\le H}Y/p^2+\sum_{H<p\le B}h_p/p^2$. The one modified Euler factor at $q$, if present, is $1+q\sum_{j\ge1}a_v(q^j)/q^j=O_v(1)$.

Apply this bound three times.

* For $J_0=J$, $Z=2K$, take $v$ fixed so large that $\lambda=\epsilon v>1$. The bound is $o(1)$.
* For $J_0=L^3$, $Z=2X$, take $v=\lambda>1$ slightly above 2 so that $2^v-1<3(v-1)$, possible since $4\log2<3$. The bound is $o(1)$.
* For $J_0=K$, $Z=B$, take $v=\lambda=2$. The bound is $O(Y^3/K)=o(1)$.

Choose the transfer parameter $\delta$ below all required $(1-\theta_v)/2$, before choosing $c$. By Markov, a proportion $1-o(1)$ of the configurations have all three corresponding bounds $o(1)$ for $B_a$. Intersect with the positive-proportion conditions in Sections 1 and 2. For each resulting configuration the probability of $E$ is $(1+o(1))P$. On $E$ apart from probability $o(P)$ the small part for $J<k\le K$ has divisor count at most $k^\epsilon/2$, by the first application. This combines with $\tau(f_k)\le k^{1-\epsilon}$ to prove the smooth inequalities there. The last two applications give $2\tau(n-k)\le k$ for $k>L^3$ and $2\tau_B(n-k)\le k$ for $k>K$, respectively. Indeed a violation contributes at least $2^{-v}$ to the corresponding sum. For $k\le J$ the exact valuations and $E$ already prove the desired inequalities.

Finally $q\mid n-1$ and $n\equiv0\pmod4$, so $n-1$ is composite and nonsquare. Counting the good classes and using $P\ge\exp(-C_2Y)$ proves the theorem. $\square$
