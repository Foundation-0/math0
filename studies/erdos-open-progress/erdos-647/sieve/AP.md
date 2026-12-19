# Uniform bounds in progressions and many obstructing shifts

This is an analytic partial result for Erdős #647. It applies even when the search space was chosen by CRT to avoid the most obvious obstructions. All logarithms are natural except $\log_2$. For a positive integer $m$, let $\tau_y(m)$ count its divisors with no prime factor exceeding $y$, including 1.

## Statement

Let $n=a+qj$ for $1\le j\le N$ be any progression of positive integers with $q\ge1$. Define

$$
 L=\log N,\qquad
 W=(\log L)\exp\left(\sum_{p\mid q,\ p>L^{10}}\frac1p\right),
 \qquad \frac{U}{\log U}=\frac L W,\quad U>e.
$$

Assume $L/W$ is sufficiently large. Thus $U\le L$. Put $t=\log U$. Use either of the following choices of threshold $T$ and size $M$.

1. For any fixed $A\ge0$, take $T=U^{\log 2}\exp(A\sqrt t)$ and $M=\sqrt U$.
2. Fix $\log 2<c<c_*$, where $c_*=a_*\log 2$ and $a_*>2$ solves $a_*\log a_*-a_*+1=a_*\log 2$. Take
   $$
   T=U^c,\quad u=2\exp(1-(\log 2)/c),\quad b=c/(u\log 2),\quad
   M=U^{1-b}t^{-1/(2u)}.
   $$

**Theorem.** There are constants $C,\eta>0$ depending only on the fixed parameter of the chosen case. With $y=\exp(CL/M)$, all but $O(N\exp(-\eta M))$ terms of the progression have at least $\eta M$ distinct shifts $T\le k<n$ admitting a squarefree divisor $d$ with

$$
 d\mid n-k,\qquad d\le y,\qquad \tau(d)>k+T.
$$

The shifts can be restricted to $k\le T\exp(C\sqrt t)$ in case 1 and $k\le4T$ in case 2. In particular the same exceptional set bound applies to barriers in #647. The total count can still be large.

For $q=1$ we have $U=L$. More generally $U\asymp_B L$ if $q\le\exp(L^B)$ for fixed $B>0$. Indeed primes up to $L^{B+11}$ in the defining sum for $W$ give $O_B(1)$ by Mertens' theorem and larger primes contribute $o(1)$ by counting prime factors. In case 1 one can then replace $U$ by $L$ throughout by starting with $A+1$. Even for a step divisible by every prime up to $\exp(L^\theta)$ with $0<\theta<1$, if these are its only prime factors, $U\asymp_\theta L^{1-\theta}\log L$.

**A consequence for single-divisor tests.** Uniformly for $Y\to\infty$ with $Y\le\sqrt{\log X}$, at most $O(X\exp(-\eta'Y))$ integers in $(X,2X]$ satisfy $\tau(d)\le k+2$ for every $1\le k<n$ and squarefree $d\mid n-k$, $d\le\exp(Y)$. This includes all passing the analogous smooth-part test. Partition into intervals of length $N=\lfloor\exp(\delta Y^2)\rfloor$ and one possible remainder, using case 1 with $q=1$, $A=0$ and fixed $\delta>0$ so small that $C\sqrt\delta\le1$ and $\delta<1/2$. The remainder is negligible.

### Relation to earlier work

The sieve below adapts the prime blocks, polynomial majorant and Poisson comparison of [Kenny Choi, *Erdős #647: small values and the typical scale*, pp. 2–13](https://github.com/debussie/erdos647-small-values/blob/main/Proof.pdf). That preprint states a square-root exponential bound for a lower threshold of order $(\log N)^{\log 2}/(\log\log N)^{2\log 2}$. See also [Yi Yu's abstract](https://aixiv.online/abs/2612.01337) for stretched exponential bounds below $c_*$. No claim of priority is intended. Here we give the details of a coefficient estimate by contour integration, extend the bounds to sieved progressions, allow many failures, and give the displayed exponents. The arithmetic estimates used below are [Mertens' theorems](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html), elementary counting and Stirling's formula.

## Proof

Write $I(v)=v\log v-v+1$. In case 2, $2<u<u_*=a_*<2e$, $1/2<b<1$ and

$$
 b+c-bI(u)=1.
$$

Indeed $a_*$ is the unique root above 2 of $a\log(a/2)-a+1=0$ by monotonicity. The function $b$ increases from $1/2$ to 1 on the indicated interval since $(\log b)'=(c-\log 2)/c^2$. The identity follows by substitution. Consequently $M\to\infty$. Also put $u=2$ in case 1.

### Shift blocks and the small divisors

Let $H=\lfloor\sqrt t\rfloor$, $s_0=1+\lceil\log_2 T\rceil$. In case 1 let $s$ range from $s_0$ through $s_0+H-1$, in case 2 use $s=s_0$ alone. Put

$$
 K_s=\{k\in\mathbb Z:2^{s-1}\le k<2^s\},\qquad V=2^{\max s}.
$$

Then $V\le U^4$ for large $U$, since $c_*<2e\log 2<4$. Put $D=\lfloor U^{1/10}\rfloor$, $Q=\operatorname{lcm}(1,\ldots,D)$. For an integer $m$, let $d_D(m)$ count **squarefree** divisors up to $D$ (including 1, also using the divisibility predicate at zero), and set

$$
 j_D(m)=\min(H,\lfloor\log_2 d_D(m)\rfloor).
$$

Uniformly in every integer $n$ and every block,

$$
 \sum_{k\in K_s} u^{j_D(n-k)}\gg |K_s|t^{u-1}. \tag{1}
$$

Here are details of the power $u-1$. For a finite family $\mathcal F$ of sets closed under taking subsets and $v=\log_2 u\ge1$,

$$
 \sum_{S\in\mathcal F}(u-1)^{|S|}\le |\mathcal F|^v .
$$

Induct on the ground set size, separating members containing a designated element from those omitting it. Their counts $b'\le a'$ satisfy $(a')^v+(2^v-1)(b')^v\le(a'+b')^v$, since $(x+1)^v-x^v$ increases for $x\ge1$. The cases $b'=0$ and empty ground set are immediate. Apply this to prime subsets representing the squarefree divisors counted by $d_D(m)$.

For $J=|K_s|$ each $d\le D$ divides at least $J/(2d)$ of the $n-k$ for large $U$. The mean of $d_D(n-k)^v$ is therefore at least half of

$$
 \sum_{d\le D,\ d\ \mathrm{squarefree}}\frac{(u-1)^{\omega(d)}}{d}
 \gg (\log D)^{u-1},
$$

where $\omega$ counts distinct prime factors. For the last estimate, expand $\prod_{p\le D^\epsilon}(1+(u-1)/p)\asymp(\log D)^{u-1}$ with fixed small $\epsilon>0$. Under these normalized weights the mean of $\log d$ is $\le(u-1)\sum_{p\le D^\epsilon}(\log p)/p\le(\log D)/2$ for small enough $\epsilon$. At least half the weight stays below or at $D$. For the cap, $v<3$ and the fourth moment of $d_D$ on the same block is at most

$$
 \prod_{p\le D}(1+15/p)+D^4/J\ll t^{15}.
$$

This follows by counting divisibility by the least common multiple of a quadruple, with error at most one per quadruple. Thus the mean contribution to $d_D^v$ from $d_D>2^H$ is negligible. Rounding down to a power of two loses a bounded factor, proving (1).

### The larger primes and their cost

Choose a target mass

$$
 \lambda_0=
 \begin{cases}
 t/2-\log t & \text{in case 1},\\
 bt+(1/(2u)-1)\log t & \text{in case 2}.
 \end{cases}
$$

Take all primes $p>L^{10}$ not dividing $q$ up to the first endpoint $y'$ at which $\lambda=\sum_p 1/(p-V)\ge\lambda_0$. The overshoot is $o(1)$. Mertens' theorem gives

$$
 \log y'\ll W\exp(\lambda_0)=L/M. \tag{2}
$$

Indeed the omitted reciprocal mass above $L^{10}$ is at most $\log(W/\log L)$, and $\sum_{p>L^{10}}V/(p(p-V))=o(1)$. Partition these primes in descending order into blocks $P_i$, $i=0,\ldots,r-1$, each with mass $1/2\le\lambda_i=\sum_{p\in P_i}1/(p-V)\le1$. This is possible by cutting at the first crossing of each multiple of $\lambda/r$ with $r$ nearest to $4\lambda/3$. Each atom is $o(1)$. For $y_i=\max P_i$, the total mass on all primes between $y_i$ and $y'$ is at least $i/2$ up to $o(1)$, so

$$
 \log y_i\ll e^{-i/2}\log y'. \tag{3}
$$

Let $w_{ki}$ count primes in $P_i$ dividing $n-k$. Within a fixed class of the progression index modulo $Q$, for $k\in K_s$ fix

$$
 m_k=s+1-j_D(n-k).
$$

If $n>V$ and $\sum_i w_{ki}\ge m_k$, one can multiply each counted small divisor by every subset of these larger prime factors to obtain distinct $y'$-smooth divisors. Therefore $\tau_{y'}(n-k)\ge 2^{s+1}>k+T$.

### Polynomial estimate in the probability model

For a vector of nonnegative counts $w=(w_i)$ put

$$
 P_i(w_i,z)=\sum_{a=0}^{d_i}\binom{w_i}{a}(z-1)^a,\quad
 d_i=d_0+i,\qquad A_m(w)=[z^m]\prod_i P_i(w_i,z).
$$

Here $P_i(w_i,z)$ denotes a polynomial, distinguished by arguments from the corresponding prime block. The degree bound gives $A_m(w)=0$ whenever $\sum_i\min(w_i,d_i)<m$. In particular a nonzero $A_{m_k}$ at an integer $n>V$ certifies a **single** small divisor as in the statement. Take the product of $\min(w_{ki},d_i)$ of the hit primes from each block, and multiply by the product of all primes up to $D$ dividing $n-k$. The latter product divides $Q$ and has at least $d_D(n-k)$ divisors. The total divisor count is at least $2^{m_k+j_D(n-k)}=2^{s+1}>k+T$, and the logarithm of the squarefree product is at most
$$
 \log Q+\sum_i d_i\log y_i\ll U^{1/10}\log U+\log y'\ll L/M
$$
by (2), (3) and $M\le\sqrt U$. Enlarge the constant in $y$ accordingly.

Suppose $Z_i$ are independent Poisson variables of means $\lambda_i$. For $m=m_k$, $m/\lambda$ lies in $[1,6]$ for large $U$. With $p_m=e^{-\lambda}\lambda^m/m!$, we can choose an absolute integer $d_0$ so that

$$
 \mathbb E A_m(Z)\ge p_m/2,\qquad
 \mathbb E A_m(Z)^2\le 2p_m. \tag{4}
$$

To see this, on $|z|,|z'|\le6$ each truncated polynomial is bounded by $8^{w_i}$ and equals $z^{w_i}$ for $w_i\le d_i$. The local mean and two-variable product mean thus differ from $e^{\lambda_i(z-1)}$ and $e^{\lambda_i(zz'-1)}$, respectively, by at most $2\sum_{h>d_i}64^h/h!$. The absolute values of the comparison functions are bounded below by $e^{-37}$. The sum of these relative errors tends to zero uniformly as $d_0\to\infty$. By independence the full means equal $e^{\lambda(z-1)}$ and $e^{\lambda(zz'-1)}$ up to an arbitrarily small uniform multiplicative error $\epsilon$ in complex modulus, in the sense $|f-g|\le\epsilon|g|$.

Extract the first coefficient at radius $\rho=m/\lambda$ and the diagonal coefficient at radii $\sqrt\rho,\sqrt\rho$. In both cases the error in the indicated coefficient is at most

$$
 \epsilon\rho^{-m}e^{-\lambda}
 \frac1{2\pi}\int_{-\pi}^{\pi}e^{m\cos\theta}\,d\theta
 \ll\epsilon\rho^{-m}e^{m-\lambda}/\sqrt m
 \ll\epsilon p_m .
$$

For the double integral the phase is the sum of the two angles. The estimates follow from $1-\cos\theta\gg\theta^2$ on this interval and Stirling. Both reference coefficients equal $p_m$, proving (4).

### How often the detectors fire in the model

Write $p_{m_k}$ for the exact Poisson mass above. We claim

$$
 \sum_k p_{m_k}\gg M. \tag{5}
$$

In case 1, $m_k=2\lambda+O_A(\sqrt t)$. Tilting the Poisson mass to mean $2\lambda$ and using Stirling gives $p_{m_k}\gg_A e^\lambda 2^{-s}2^{j_D(n-k)}/\sqrt t$. Summing over $H$ blocks by (1) gives $\gg_A t e^\lambda\asymp\sqrt U$.

In case 2, write $a'=c/\log 2=ub$, $\Delta=1/(2u)-1$. We have $m_k=a't-j_D(n-k)+O(1)$ and $\lambda=bt+\Delta\log t+o(1)$. By Stirling and Taylor expansion of $-\lambda+m-m\log(m/\lambda)$ at $(bt,a't)$,

$$
 p_{m_k}\asymp U^{-bI(u)}t^{\Delta(u-1)-1/2}u^{j_D(n-k)}.
$$

The first derivatives there are $u-1$ and $-\log u$ and the second derivatives are $O(1/t)$ throughout the range of deviations, which are $O(\sqrt t)$. The one block has size $\asymp U^c$. Applying (1) and the identity for $b$ gives (5) since $\Delta(u-1)-1/2+u-1=-1/(2u)$.

### Many failures and transfer to integers

Use an independent copy of the Poisson vector for each shift. Denote $A_{m_k}$ by $A_k$, and rescale it to $B_k=A_k\mathbb E(A_k)/\mathbb E(A_k^2)$ using those Poisson expectations. Thus $\mathbb E B_k=\mathbb E B_k^2=h_k\in[p_{m_k}/8,1]$. The rescaling factor is bounded by 4, since the first expectation is also at most $2p_{m_k}$ by the proof of (4), and the second at least $p_{m_k}/2$. Choose a subset of shifts greedily with $S=\sum h_k\in[\gamma M,\gamma M+1]$ for a sufficiently small fixed $\gamma>0$, possible by (5).

Independently retain each selected shift with probability $1/2$, writing $\xi_k$ for the retention indicator. Put $\ell=\lceil20(S+1)\rceil$ and

$$
 R=\sum_{|J|\le\ell}(-1)^{|J|}\prod_{k\in J}\xi_k B_k,
$$

where $J$ ranges over subsets of the selection. Under the independent Poisson law, including the retention randomness, $\mathbb E R^2\ll e^{-S/2}$. Indeed the untruncated square has expectation $\prod(1-h_k/2)$. The omitted double sum in absolute expectation terms is bounded by

$$
 2e^{S/2}\sum_{h>\ell}\frac{S^h}{h!}.
$$

For one index set of size $h$, summing over all second index sets gives factors $h_k$ on that set and $1+h_k/2$ elsewhere. The tail is negligible by $h!\ge(h/e)^h$.

In the CRT model take uniform independent residues at the primes of all blocks. For each $p$ generate independent Poisson counts of mean $1/(p-V)$ at all $V$ labels $1,\ldots,V$. Condition on their sum being at most one for every $p$. Then the chance of a given label at $p$ is exactly $1/p$, as for $p\mid n-k$ in the CRT model. Without conditioning, block sums at each label have exactly the independent Poisson law used above. The conditioning event has probability at least $1-O(\sum_{p>L^{10}}V^2/(p-V)^2)=1-o(1)$. Nonnegativity thus gives $\mathbb E_{\rm CRT,\xi}R^2\ll e^{-S/2}$.

At any actual $n>V$ with fewer than $\gamma M/10$ violating shifts, omitting all such shifts has probability at least $2^{-\gamma M/10}$. All retained detectors then vanish by their support property, so $R=1$ on this event. Hence $2^{\gamma M/10}\mathbb E_\xi R^2$ majorizes the exceptional indicator.

Finally expand $\binom{w_{ki}}a$ as a sum over $a$-element sets of primes from the block, giving divisibility indicators with coefficient norm at most $y_i^a$. Before collecting repeated terms the sum of absolute coefficients of any $B_k$ is at most

$$
 4\prod_i (d_i+1)(2y_i)^{d_i}\le \exp(C_1\log y')
$$

by (3). Thus the corresponding norm of $R^2$ is at most $(1+V\exp(C_1\log y'))^{2\ell}$. Each monomial is either zero or a single congruence for the progression index, since $p>V$ and $p\nmid q$. The modulus is coprime to $Q$. Within one index class modulo $Q$, its count differs from the size of the class times its CRT probability by at most one. Summing the errors over classes costs at most

$$
 Q(1+V\exp(C_1\log y'))^{2\ell}\le N^{1/2},
$$

by (2), $\log Q\le D\log D=o(L)$ and taking $\gamma$ sufficiently small. We count the at most $V$ terms with $n\le V$ separately. The full exceptional count is bounded by
$V+2^{\gamma M/10}(O(Ne^{-\gamma M/2})+N^{1/2})$, which proves the theorem since $M=o(L)$. No independence hypothesis on integer divisibility was used. $\square$
