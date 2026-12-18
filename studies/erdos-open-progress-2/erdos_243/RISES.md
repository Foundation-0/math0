# Unbounded rises with bounded acceleration

This note proves the main sufficient condition of this folder: Cook's bounded-rise theorem ([TAIL.md](TAIL.md), Theorem A) survives when the upward jumps grow polylogarithmically in the height, provided their size increases by a bounded amount per step. Section 5 extracts an unconditional consequence about how much of the height increase the violating steps would have to carry. Use the hypotheses of [Erdős #243](https://www.erdosproblems.com/243) with sum $P/Q$ and write
$$
D_n=Q\prod_{j<n}a_j,\qquad C_n=D_n\sum_{j\ge n}1/a_j,\qquad
d_n=C_{n+1}-C_n,\qquad w_n=\max(d_n,0).
$$

**Theorem 1.** Suppose that for some $0<A<5/2$ and fixed constants $K,B$, eventually
$$
 w_n\le K(\log(2+C_n))^A,\qquad w_{n+1}\le w_n+B.
 \tag{1}
$$
Then the Sylvester recurrence holds eventually. This permits unbounded rises. It imposes no separate bound on decreases of $w_n$ or on the negative part of $d_n$.

Take $B$ to be a positive integer. Changing the rational presentation by a fixed factor changes the constants permitted in (1).

One can instead impose (1) on the denominators alone. Put
$$
 Z_n=\frac{\prod_{j<n}a_j}{a_n},\qquad
 V_n=\left(Z_n\left(\frac{a_n^2}{a_{n+1}}-1\right)\right)_+.
$$
Replace $w_n,C_n$ by $V_n,Z_n$ in (1), allowing different constants. Indeed $C_n=Q Z_n+o(1)$ by Lemma 1 of [TAIL.md](TAIL.md) and $Z_n=\exp(o(n))$. Also $V_n=(Z_{n+1}-Z_n)_+$, so $w_n=Q V_n+o(1)$.

## 1. Two constraints on constant runs

Suppose there is a counterexample. We use the tail reduction of [TAIL.md](TAIL.md), including $C_n\to\infty$, $\log C_n=o(n)$, $d_n\ne0$ eventually, and
$$
 C_{n+1}=a_n C_n-D_n,\qquad D_{n+1}=a_nD_n.
$$
If a prime $p\mid D_j$ and $i\ge j$, then
$$
 p\mid C_i\quad\Longrightarrow\quad p\mid d_i.
 \tag{2}
$$
Consequently a run of equal nonzero jumps $d$ with $p\nmid d$ has length less than $p$. Its first $p$ starting heights would cover all residues modulo $p$. This works even with cancellation.

Recall the prime supply argument from the [solved-conjectures research branch](https://github.com/1337isnot1337/solved-conjectures/blob/734945a95ab4e6595afb7a172b0f3d309f714f33/research/erdos-graham-reciprocal-sum/rises-on-every-crossing.md). Put $L_i=\operatorname{lcm}(Q,a_1,\ldots,a_{i-1})$. The integer $D_i/L_i$ divides $C_i$ since $L_i$ clears the tail. Its next ratio equals $\gcd(a_i,L_i)$. Hence $N-o(N)$ terms among the first $N$ are coprime to $L_i$. Apart from a possible term one, choose one prime from each such term. These primes are distinct. Sort them **by size within this finite list**, writing
$$
 p_1<\dots<p_M,\qquad S_i=\sum_{j\le i}\log p_j,\quad M=N-o(N).
$$
We have $S_M=O(2^N)$, since $\log a_i=O(2^i)$.

Fix $1/2<\rho<1$. For all large $N$ there is some $m\ge c_\rho N$ with $\log p_m\le\rho S_m$. Otherwise throughout the final portion of the list we have $S_i>S_{i-1}/(1-\rho)$. Choosing $c_\rho>0$ so small that $(1-\rho)^{-(1-c_\rho)}>2$ contradicts $S_M=O(2^N)$. Write $P_*=\exp S_m$. We have
$$
 P_*\mid D_{N+1},\qquad p_m\le P_*^\rho,\qquad \log P_*\gg_\rho N.
 \tag{3}
$$

Choose $\rho$ so $A\rho<5/4$, and fix $\max(1/4,A\rho)<\eta<5/4$. Take
$$
 T=(P_*/K_0)^{1/A},\qquad X=\exp T
$$
for a fixed $K_0>2^{A+1}(K+1)$. Work along these unbounded scales. Every occurrence of a height in $[X,2X]$ is later than $N+1$ for large $N$, since $\max_{i\le N+1}\log C_i=o(N)$. Here, taking $K$ positive, the positive jumps satisfy $d_i\le H=\lceil K(2T)^A\rceil<P_*$. Some prime among the first $m$ does not divide such a jump. By (2) every constant positive run inside this height interval has length $\le T^\eta$.

There is a second restriction. For any fixed $D$, choose a fixed prime $p>D$ dividing some $D_j$, possible by the prime supply. For adjacent positive runs with distinct values $d,d'$ satisfying $|d-d'|\le D$, at least one run has length $<p$, since $p$ cannot divide both. Both restrictions apply to truncated runs as well.

## 2. Extracting many blocks with bounded changes

Let $r$ be a large fixed even integer, to be chosen last. Put $D=5Br$, $L=D^2+1$, $F=L+(r+1)B$ and
$$
 W=\lceil T^{2A+\eta+2}\rceil .
$$
A block consists of $r+1$ successive constant runs of jumps. Truncate the first run to its last entry and the final run to its first entry. Require every entry to be at least $L$, and every change to be nonzero and of absolute size at most $D$. We claim that **at least $\gg X/W$ different integer heights** in $[X,2X]$ start such a block with all its jumps starting in this height interval.

Choose $F$ distinct fixed earlier primes greater than $F$, one per offset. CRT gives a progression of $U$ for which $U+i$ is divisible by its assigned prime for each $0\le i<F$. Consider disjoint intervals $[Y,Y+W)$ with integer endpoints in $[X,2X]$. In each take the segment of the orbit from the last visit below $Y$ before the first passage to $Y+W$ or higher, through that passage. The first internal height is at most $Y+H$ by (1), also valid at a sufficiently late jump from below $Y$. All internal heights lie in the chosen interval.

Take $[U,U+F)$ in $[Y+W/2,Y+3W/4)$ from the fixed progression. The first jump to $U+F$ or higher on this segment has size $>F$. Indeed if it starts below $U$ this is immediate, and if it starts inside the block it follows from (2). Its starting height is at least $Y+W/2-H$.

Trace consecutive jumps $\ge L$ backwards from that large jump, stopping at the first internal height if necessary. If this stretch began just after a jump $<L$, its first value is $\le L+B$. It must have at least $r$ changes to reach $>F$. Through the first $r$ changes every value lies between $L$ and $L+(r+1)B$, as each increase is at most $B$. This supplies the required block.

Otherwise all the jumps from the first internal height through the large jump are $\ge L$. They cover distance at least $W/2-2H$ before the large jump. Each is $\le H$ and each constant run has length at most $T^\eta$. The number $s$ of changes is at least $(W/2-2H)/(HT^\eta)-1$, so $s/H\to\infty$. The sum of their absolute sizes is at most $2Bs+H$ by telescoping. Partition the changes into disjoint groups of $r$ consecutive changes, omitting a final incomplete group. Some full group has sum of absolute sizes at most $5Br$ for large $T$. It supplies the required block. Each disjoint interval supplies a different starting height, proving the claim.

## 3. Two local tests at distinct heights

Call an internal run long if its length is at least the fixed $p$ from Section 1. If $l$ runs are long, $0\le l\le r/2$, since consecutive runs cannot both be long. For this $l$ there are $O_r(T^{A+\eta l})$ candidate lists. There are at most $H$ choices of first value, at most $(2D)^r$ choices for changes, and boundedly many choices for the short lengths and locations of the long runs. Each long length is at most $T^\eta$. Here and below constants may depend on the fixed bounds and the orbit.

Fix a list starting at height $x$. At each change from $b$ to $c$ let $i$ denote the index of the first jump $c$. For $C_i=x+h$, $h$ is the sum of the preceding entries of the list. The exact identity
$$
 D_{i-1}(D_{i-1}+C_i)=C_{i-1}D_i
$$
gives $D_{i-1}^2\equiv bc\bmod C_i$. The integer $bc$ is nonsquare. Otherwise $b=su^2,c=sv^2$ with the same squarefree part and $u\ne v$, so $|b-c|\ge 2\sqrt L>D$. Thus primes where $bc$ is a nonresidue exclude $x\equiv-h$.

For a change into a long run also use the next height $C_{i+1}=x+h+c$. At any odd prime dividing it, the first test for $c,c$ gives $D_i=\pm c$ modulo the prime. Since $C_i\equiv-c$ and $C_{i-1}\equiv-b-c$, the displayed identity forces at least one of
$$
 m_-=-c(4b+3c),\qquad m_+=c(4b+5c)
$$
to be a square modulo the prime. Both are nonsquares over the rationals. The first is negative. If $m_+=t^2$ with $t\ge0$, set $e=b-c$. Then
$$
 (9c+2e-3t)(9c+2e+3t)=4e^2.
$$
The second factor exceeds $4D^2$ as $c\ge L$, impossible since $0<|e|\le D$. Hence simultaneous nonresidues exclude $x\equiv-h-c$. All $r+l$ test offsets are distinct because all jumps are positive and the second test occurs strictly before the next change. Both backward-square identities are related to the [local stride argument](https://github.com/1337isnot1337/solved-conjectures/blob/734945a95ab4e6595afb7a172b0f3d309f714f33/research/erdos-graham-reciprocal-sum/forcing-local-strides.md).

## 4. Counting starting heights

Put $z=\exp(T/(\log T)^2)$. Omit primes dividing $R$, the absolute value of eight times the product of all tested radicands and all pairwise differences of test offsets. This is nonzero and $R\le T^{O_r(1)}$. We give the uniform estimates behind the sieve because the moduli vary with $X$.

For each radicand $m$, the character giving $(m/q)$ on odd primes $q$ is a nonprincipal real character modulo $8|m|$ by quadratic reciprocity. For the pair in the second test the product character is nonprincipal too, since $m_-m_+<0$. All moduli are bounded by a fixed power of $T$ for fixed $r$. For any of these characters $\chi$ modulo $k$, at $\sigma=1+1/\log z$ one has
$$
 \sum_{q\le z,\ q\text{ prime}}\chi(q)/q=\log L(\sigma,\chi)+O(1)=o(\log T).
$$
For the first equality use the Euler product. The prime powers of degree at least two cost $O(1)$, the change of weights below $z$ costs at most $\sum_{q\le z}(\log q)/(q\log z)=O(1)$ over primes, and the tail $\sum_{q>z}q^{-\sigma}=O(1)$ over primes by partial summation with Chebyshev's bound.

For the second equality, period cancellation after the first period gives $L(\sigma,\chi)\ll\log(2k)$ and $|L'(s,\chi)|\ll\log^2(2k)$ for $1\le s\le\sigma$, by partial summation. [Siegel's lower bound](https://terrytao.wordpress.com/wp-content/uploads/2012/12/mbk-77-tao4-epsilon2.pdf#page=131) gives $L(1,\chi)\gg_\epsilon k^{-\epsilon}$ for every $\epsilon>0$. The primitive case suffices, since restoring missing Euler factors costs at worst $\prod_{q\mid k}(1-1/q)\gg1/\log(2k)$ over prime factors, by Mertens. The derivative error is $O_r((\log T)^4/T)$, so the lower bound transfers with $L(\sigma,\chi)\gg_\delta T^{-\delta}$ for every fixed $0<\delta<1$. This proves the claimed uniform estimate, with ineffective constants.

By [Mertens' estimates](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/) the primes dividing $R$ cost $O_r(\log\log T)$ in reciprocal sum. Expanding $(1-\chi)/2$ and $(1-\chi_-)(1-\chi_+)/4$ at retained primes gives reciprocal sums $(1/2+o(1))\log T$ and $(1/4+o(1))\log T$ for the two exclusion tests, respectively. Here $\log\log z=\log T-2\log\log T$. At each retained prime the excluded residues are distinct. If $\nu_q$ counts them then
$$
 U_*=\sum_{q\le z,\ q\nmid R}\nu_q/q=(r/2+l/4+o(1))\log T
$$
where $q$ runs over primes.

Truncate inclusion-exclusion at the least even integer $k'\ge100r\log T$. CRT and the upper Bonferroni inequality bound the count of surviving $1\le x\le2X$ by
$$
 2X\left(\prod_q(1-\nu_q/q)+\sum_{j>k'}U_*^j/j!\right)
 +\sum_{j=0}^{k'}(2zr)^j
 \le 4X e^{-U_*}+X^{o(1)}.
$$
Products use the retained primes only. For each intersection of prime conditions the rounding error is at most the product of the corresponding $\nu_q$. The exponential tail is at most $2(eU_* /(k'+1))^{k'+1}\le e^{-U_*}$ for large $T$, and $k'\log(2zr)=o(T)$. This bounds heights independently of repetitions of a list at the same height.

Sum over the candidate lists and $0\le l\le r/2$. Since $\eta>1/4$, the upper bound is
$$
 X\,T^{A-(5/4-\eta)r/2+o(1)}+X^{o(1)}.
$$
Taking fixed even $r$ with $(5/4-\eta)r/2>3A+\eta+3$ contradicts the lower bound $\gg X/W$. This proves Theorem 1.

For $A<2$ one can take $\eta<1$ and omit all second tests. Only an upper bound for the character sums is then necessary, so the elementary $L$-series upper bound suffices without Siegel's theorem.

## Limitation

With unrestricted upward acceleration, a single jump can enter and leave the large-size range without the $r$ changes used in Section 2. With unrestricted maximum jump size, the count of candidates can overwhelm the saving in Section 4. Neither bound in (1) is known from the mere limit.

## 5. How much must sparse exceptions cover?

There is a quantitative consequence **without either assumption in (1)**. Fix any $0<A<5/2$ and $K,B>0$. Call an upward step $i\ge2$ exceptional if
$$
 w_i>K(\log(2+C_i))^A\quad\text{or}\quad w_i>w_{i-1}+B.
$$
Use the integer heights of $[X,2X)$ and associate to this step the integer interval $[C_i,C_{i+1}]$ including both endpoints. On any counterexample, there is an unbounded sequence of real $X$ such that the union of the exceptional intervals, **enlarged by $(\log X)^9$ on both sides**, covers $X-o(X)$ integer heights of $[X,2X)$. In particular, if the number of exceptional intervals meeting $[X,2X)$ is $o(X/(\log X)^9)$ at all large $X$, their unexpanded union itself must cover $X-o(X)$ heights along that sequence. This last conclusion counts each height only once, regardless of repeated passages.

To prove it, take the very same scales (3) and $X$ as in Section 1. Partition the integer heights in $[X,2X)$ into intervals of length $W$ as above, ignoring fewer than $2W$ boundary heights. On any interval untouched by exceptional steps, the extraction in Section 2 works verbatim. In fact every positive step starting in the interval and the positive step entering it from below satisfy the bounds, and these are the only steps on which the argument uses (1). The initial step into the interval cannot skip it entirely, since such a step would touch the interval and have size at most $H$. Indices at the first crossing tend to infinity with $X$. For nonintegral $B$ use its ceiling in the extraction. The number of untouched intervals is at most the final sieve bound, which is $o(X/W)$ for the chosen $r$. Each touched interval lies within distance $W$ of an exceptional interval meeting $[X,2X)$. Since $2A+\eta+2<9$, we have $W\le(\log X)^9$ for all large scales. Removing the enlargement from these intersecting exceptional intervals costs at most $2\lceil(\log X)^9\rceil$ heights per interval, proving the last assertion.

This does not preclude sparse large jumps carrying almost all the height increase. For instance, the *size requirements alone* allow crossings of a distance $X$ by order $\log X$ jumps of order $X/\log X$, each of vanishing relative size. This comparison supplies no admissible rational orbit.
