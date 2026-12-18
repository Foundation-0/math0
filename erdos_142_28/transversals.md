# A plateau for progression-free sets around the prime rectangle

Write $\tau_n(N)$ for the minimum size of a subset of $[1,N]$ meeting every length-$n$ arithmetic progression of positive difference. Taking complements gives $r_n(N)=N-\tau_n(N)$.

**Theorem.** Set $K(n)=\lceil\log_2 n\rceil$. For any prime $p$ with $K(p)\ge256$, let $m=p(p-1)$ and $E=\lfloor p/(2^{22}K(p)^2)\rfloor$. Then the following hold.

* For every integer $0\le s\le p$, any transversal of $[1,m+s]$ with at most $p-1+E$ points contains a complete residue class modulo $p$ in that interval.
* For $0\le s\le E+1$,

$$
\tau_p(m+s)=p-1+s,\qquad r_p(m+s)=(p-1)^2.
$$

* For $1\le s\le E$, the number of minimum transversals is $(p-s)p^s+s p^{s-1}$. At $s=0$ the number is $p$.

The same proof gives, for all **integers** $n$ with $K(n)\ge256$,

$$
\tau_n(n^2)\ge n+\left\lfloor\frac{n}{2^{22}K(n)^2}\right\rfloor.
$$

The two estimates come from following a selected point through residue classes modulo successive powers of two. Each binary digit either leaves the point in place or moves it to its immediate successor in the current class. On a long run the successor map is injective. The positions are given by a polynomial and passing to the next scale restricts that polynomial to the chosen parity. Counting failed paths one digit at a time gives enough values in a short interval to force the polynomial to be linear. The square has room to test every possible gap directly. On the shorter rectangle one gap survives, and divisibility then forces the entire column.

## Dependencies and scope

[Maran, Reddy, Sharma and Tripathi](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) give the mixed van der Waerden lower bound and the odd prime cases with $p$ and $p+1$ colours. [Donahue](https://github.com/0thernes/erdos142-mrst-all-prime/blob/bc1decf57c303804575d6f3299f13d32f3135555/paper/main.tex) treats the $p+2$ case, including complete-class rigidity for $p\ge29$, $s\le3$ and budget $p+1$, and counts through $s=2$. The elementary criterion below adapts his singleton blocks and divisor obstruction. It sacrifices the small prime cutoff to allow variable excess.

[Korsky, version 2](https://arxiv.org/pdf/2606.01780v2) proves $\tau_n(n^2)\ge n+n^{1-\varepsilon}$ for each fixed $\varepsilon>0$ and sufficiently large $n$. His acknowledgements also record a stronger proposed lower bound $n+\Omega(n(\log\log n/\log n)^2)$ without its proof. The square estimate here is smaller than that reported excess. Korsky's Lemmas 2.1 and 2.2 supply the block and interpolation ideas. We keep the polynomial through the changes of scale and settle its degree only after constructing the paths. All estimates used below are proved here.

Korsky's proposed asymptotic $\tau_n(n^2)\sim2n$ remains open. Here the progression length grows with the interval. [Erdős problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula at fixed progression length.

## A finite test for the prime rectangle

Let $p$ be prime, $0\le E\le p-2$ an integer, $L=\lfloor(p-1)/(E+1)\rfloor$, $w=L-1$ and $\Lambda(t)=\operatorname{lcm}(1,\ldots,t)$. The three prime conclusions hold whenever

$$
w>E,\qquad (w-E)^2>4(p-1),\qquad
\Lambda(L)\ge p^{2(E+1)}.
$$

Examples are $(p,E,L)=(173,3,43)$ and $(1009,7,126)$. This criterion is independent of all asymptotic inputs.

**Proof.** Suppose $H$ meets every $p$-term progression on $[1,m+s]$ and $|H|\le p-1+E$. The first $p-1$ ordinary blocks of $p$ consecutive integers each require one hit. At most $E$ blocks have more, so the remaining blocks include a run of at least $\lceil(p-1-E)/(E+1)\rceil=L$ consecutive singletons.

Write their selected sites as $x_i=(a+i)p+r_i$, $1\le r_i\le p$, $0\le i<L$. The offsets are nonincreasing because a gap exceeding $p$ leaves $p$ consecutive sites unhit. Every $d$ consecutive blocks of the run, $1\le d\le L$, contain one hit of each residue modulo $d$. Indeed, the $dp$ sites split into $d$ disjoint progressions of length $p$ and step $d$, each of which needs a hit. Sliding this window by one block gives $x_i\equiv x_{i+d}\pmod d$. Consequently

$$
j-i\mid r_i-r_j,\qquad
j-i\mid \delta_i-\delta_j,\qquad \delta_i=r_i-r_{i+1}
$$

wherever the indicated terms exist and $i<j$.

If $r_i=r_{i+1}$ and the offsets are nonconstant, put $V=r_0-r_{L-1}>0$. When the repeated value equals either endpoint, monotonicity gives a repeated pair there. Both $L-1$ and $L-2$ then divide $V$, so $V\ge (L-1)(L-2)$. Otherwise $r_0-r_i$ is divisible by $i$ and $i+1$, and $r_{i+1}-r_{L-1}$ by $L-2-i$ and $L-1-i$. The coprimality of consecutive integers gives

$$
V\ge i(i+1)+(L-2-i)(L-1-i)\ge L(L-2)/2.
$$

Both alternatives contradict $V\le p-1$ since $w^2>4(p-1)$.

Suppose instead all drops are positive. Fix $j$ minimising $\delta_j$ and set $g=p-\delta_j$. We have $g>1$ since $w\ge2$ and $w\delta_j\le p-1$. If $g\le L$, two neighbours at distance $g$ collide modulo $g$ in a window of $g$ run blocks containing both. Thus $L<g\le p-1$. Enclose the run in $g$ consecutive ordinary blocks among the first $p-1$. They contain at most $g+E$ hits by the other ordinary blocks and must hit all $g$ residues. Each adjacent gap equal to $g$ repeats a previously hit residue at a different right endpoint, so there are at most $E$ minimal drops. Each other drop exceeds the minimum by at least $|i-j|$. At most two indices realise each positive distance, giving

$$
p-1\ge\sum_i\delta_i\ge(w-E)^2/4,
$$

again a contradiction. Hence all offsets coincide, say with $u$.

If a site of class $u$ is missing, choose the first such site $z$ in a direction from the run where one exists. Use the blocks from the far end of the run through the block of $z$, allowing the last partial block at the top. At most $E+1$ hits there are off the class, because all ordinary blocks except possibly the block of $z$ in this segment already have a class hit, and all other ordinary blocks still require one hit each. For each $1\le d\le L$ take the $p$-term progression starting at $z$ of step $d$ towards the run. It fits since there are at least $Lp$ sites in that direction. As $d<p$ and $p$ is prime, its sole site in class $u$ is $z$. Thus $d$ divides some distance from $z$ to an off-class hit in this segment. Their product is a multiple of $\Lambda(L)$ and is strictly less than $p^{2(E+1)}$, which is impossible. This proves rigidity.

## Consequences of rigidity

For $0\le s\le p-1$ a progression in $[1,m+s]$ has step at most $p$. A complete column modulo $p$ hits every step smaller than $p$. The progressions of step $p$ are exactly the $s$ columns of size $p$. A transversal containing a complete column must therefore have at least $p-1+s$ points, attained by selecting that column and one point from every other column of size $p$. For $s\le E+1$, any smaller transversal would be within the rigidity budget. For $s\le E$, equality itself lies within budget and there is room for only one complete column since $p-1+E<2(p-1)$. The $p-s$ short columns give $p^s$ choices each and each tall column gives $p^{s-1}$ choices when $s>0$. This proves the count including the separate case $s=0$.

In the notation of Maran et al., the mixed threshold is the first $N$ with $\tau_p(N)\ge r$ since the other $r-1$ colours can each be used at most once. Hence $w_2(p;r)=(p-1)^2+r$ for $p\le r\le p+E$.

## Dyadic paths

Work on $n(n-1)\le N\le n^2$ with $H$ a transversal for length $n$ and $|H|\le n-1+E$. Fix $d\ge1$. Within each residue class modulo $d$, list the sites in increasing order, partitioning them into blocks of $n$ and a terminal remainder. In the coordinate along this list, a run is a maximal string of consecutive full blocks with one hit each.

There are more than $n-1-d$ full blocks in total, since the remainders occupy fewer than $nd$ sites. Reserving one hit per full block leaves at most $E+d$ hits. Thus at most $E+d$ blocks are nonsingletons, at most $2(E+d)$ hits lie in those blocks or the remainders, and there are at most $E+2d$ runs.

### Local polynomials

Put $K=K(n)\ge256$, $D=12K+72$ and $Q=2D+2$. Call a run long when its length is at least $Q$. Number its hits from zero. In the coordinate along the residue list they have the form

$$
z_i=(a+i)n+r_i,\qquad 0\le r_i<n.
$$

Any $q$ consecutive blocks in the run hit each residue in the list coordinate modulo $q$ exactly once, since their union partitions into $q$ progressions with actual difference $dq$. Sliding the window proves $k\mid z_{i+k}-z_i$ whenever both indices are in the run. Taking $q=2$ also shows that consecutive coordinates have opposite parity.

Let $\Delta$ be the forward difference. For every available index and order $k\ge1$ we have $k\mid\Delta^k z_i$. Indeed,

$$
z_{i+k}-z_i=\sum_{j=1}^k\binom{k}{j}\Delta^j z_i.
$$

Induct on $k$. For $j<k$, $j\mid\Delta^j z_i$ by induction and $j\binom{k}{j}=k\binom{k-1}{j-1}$, so each earlier term is divisible by $k$. The claim follows by subtraction. Taking $k-j$ further differences of the divisibility by $j$ gives $j\mid\Delta^k z_i$ for every $j\le k$. Thus $\Lambda(k)\mid\Delta^k z_i$.

We use two elementary estimates on $\Lambda$. If $f$ is an integer polynomial of degree at most $k-1$, nonnegative on $[0,1]$ and positive somewhere there, then $\Lambda(k)\int_0^1 f(t)\,dt$ is a positive integer by expansion.

* With $f(t)=t^a(1-t)^b$ and $a,b$ as equal as possible subject to $a+b=k-1$, integration by parts gives $\int_0^1 f(t)\,dt=1/(k\binom{k-1}{a})$. The largest binomial coefficient in this row is at least the row average, so $\Lambda(k)\ge2^{k-1}$.
* With $u=\lfloor(k-1)/6\rfloor$ take $f(t)=[t(1-t)(1-2t)]^{2u}$. Writing $v=t(1-t)$, the squared factor is $v^2(1-4v)\le1/108$ for $0\le v\le1/4$, with maximum at $1/6$. Hence $\Lambda(k)\ge108^u$.

For $k>D$ we have $u\ge2K+12$ and $k\le6u+6$. Consequently

$$
\Lambda(k)\ge108^u=2^{6u}(27/16)^u>2^{6u+u/2}\ge2^k n.
$$

But $|\Delta^k z_i|=|\Delta^k r_i|\le2^k n$ since these differences annihilate the affine term. Every difference of order greater than $D$ vanishes. Expanding $z_i=\sum_{j=0}^i\binom{i}{j}\Delta^j z_0$ therefore gives a polynomial in $i$ of degree at most $D$. It is integer-valued on the integers, with an integral coefficient of its highest binomial term. The same holds for actual positions by multiplying by $d$ and adding the residue representative.

### Transport through the powers of two

Call a hit usable at level $d$ if it belongs to a long run and has at least $2D+1$ successors left in that run. The number excluded is at most

$$
2(E+d)+(Q-1)(E+2d)\le3Q(E+d).
$$

Indeed a short run loses at most $Q-1$ points and a long run loses its last $2D+1=Q-1$ points. For a usable hit $x$, let $P_{x,d}(t)$ be the position polynomial for its run with index shifted to put $x$ at zero.

Take $M=2^J\le n-1$ with $J\ge1$. Fix an integer $0\le k<M$. Starting at a hit $x$, process the bits of $k$ from low to high. At level $d=2^j$, require that the current hit be usable. Stay there for bit zero, and for bit one take the next hit in the run. For each fixed bit this is a partial injection on $H$ since the successor is taken within disjoint runs.

Suppose a bit $b$ takes $x'$ to $y$ at level $d$ and $y$ passes the next test at level $2d$. By the alternating parity of the list coordinates, the next $D$ hits in the residue of $y$ modulo $2d$, together with $y$ itself, are precisely

$$
P_{x',d}(b+2t),\qquad 0\le t\le D.
$$

The run at level $d$ extends far enough since $b+2D\le2D+1$, and its singleton blocks exclude any intervening hits of this residue. These values agree with $P_{y,2d}(t)$ at $D+1$ indices, hence the polynomials are identical. Iterating the substitutions and evaluating the last bit shows that every successful path from $x$ ends at $P_{x,1}(k)$.

Every prefix of the path is injective on the starts still under consideration. For each fixed $k$, the number of failed starts is therefore at most

$$
F=3Q\sum_{j=0}^{J-1}(E+2^j)=3Q(JE+M-1).
$$

Averaging the number of failures over $|H|\ge n-1$ starting points gives a single start with at least $M-h$ successful indices, where

$$
h=\max\left(1,\left\lfloor\frac{MF}{n-1}\right\rfloor\right).
$$

### From many bounded values to a progression

Assume $h\le M/64$, $M>4D n^{2/3}$ and $M-h>E+2$. We verify these inequalities below. Let $P=P_{x,1}$ for the chosen start. Its values at the successful indices belong to $[1,n^2]$. Suppose its degree is $r\ge3$. Select $r+1$ successful indices $k_0<\cdots<k_r$ spaced at least $A=\lfloor(M-h-1)/r\rfloor\ge M/(2r)$ apart by taking every $A$-th entry in increasing order, starting with the first. If $a_r$ is the leading coefficient, Lagrange interpolation gives

$$
0<r!|a_r|\le n^2\sum_{i=0}^r\frac{r!}{A^r i!(r-i)!}
=n^2(2/A)^r\le n^2(4D/M)^r<1.
$$

This contradicts the integrality of $r!a_r$ from the binomial expansion. Crucially, the argument needs distinct indices only. Distinct values follow once linearity has been established.

A quadratic on the original run has form $a+bi+c\binom{i}{2}$ with $c\ne0$ an integer and $|c|\le4n$ by the second difference of the offsets. Every odd prime $q\le Q$ must divide $c$, since the first $q$ positions permute the residues modulo $q$ and a genuine quadratic over that field takes the same value at distinct inputs reflected across its axis. Yet

$$
\prod_{2<q\le Q,\ q\ \mathrm{prime}}q
\ge\frac{\Lambda(Q)}{2Q^{\sqrt Q}}
\ge 2^{Q/2-2}>4n.
$$

Only primes through $\sqrt Q$ contribute extra powers in the least common multiple, each costing at most $Q$, and $\log_2 Q\le \sqrt Q/2$ for $Q\ge1024$ by monotonicity of $(\log_2 Q)/\sqrt Q$ in this range.

The starting run has at least two different positions, so $P(t)=x+et$ with $e$ a positive integer. Consecutive hits in the run are at most $n$ apart since a larger gap would leave $n$ consecutive sites unhit. Thus $1\le e\le n$ and we have at least $M-h$ distinct hits.

### The surviving gap

Suppose $ne\le N$. Enclose the successful hits in an interval of $ne$ sites within $[1,N]$, possible because their span is at most $(M-1)e$. All $e$ residues modulo $e$ must be hit there, each containing an entire length-$n$ progression. At least $M-h$ hits lie in one residue. The two exterior intervals contain at least $n-2-e$ disjoint ordinary blocks in total by rounding their lengths down separately. This forces

$$
|H|\ge(M-h)+(e-1)+(n-2-e)>n-1+E.
$$

On the square this covers every $e$. On the prime rectangle only $e=n=p$ remains.

### Fewer holes in the column

For $e=p$ enclose the successful hits in an interval of $pM$ sites. Of the $M$ positions in their common column at most $h$ are missing. Call missing positions in this column holes. We need the following local estimate since even a small fixed proportion of holes can overwhelm the divisor bound.

In any interval of $pb$ sites with $a$ holes among the $b$ column positions, there are at most $E+a+1$ off-column hits. Indeed at least $p-2-b$ ordinary blocks lie outside and $b-a$ column positions inside are selected. Suppose $a>4(E+1)$ and $16a<b$. Trim $8ap$ sites from each end and let $a'$ count the remaining holes. Then

$$
a'\le\frac{2}{3}(E+a+1)<\frac56a.
$$

To prove this, number the original column positions $z_i=z_0+ip$, $0\le i<b$. Choose $d$ uniformly from $1,\ldots,8a$. For any surviving hole $z_i$ both $z_{i-d}$ and $z_{i+d}$ exist. The probability that both are selected is at least $3/4$, since at most $2a$ choices are spoiled by other holes. For fixed $d$, call a surviving hole isolated if both neighbours are selected. The two progressions $z_i\pm jd$, $0\le j<p$, force two different off-column hits strictly between these neighbours. Here $d<p$, so only $z_i$ lies in the column. Progressions for different isolated holes are disjoint. An intersection for indices $i$ and $l$ requires $d\mid(i-l)p$, hence $d\mid i-l$. Isolation excludes $|i-l|=d$, and a separation of at least $2d$ puts the corresponding open intervals apart. Thus twice the number of isolated holes is at most $E+a+1$. Taking expectations proves the estimate.

We will have $h\le M/200$. Repeat this trimming while $a>4(E+1)$. The total loss in column positions is bounded by $16h\sum_{j\ge0}(5/6)^j=96h<M/2$, so each step fits. We obtain an interval with $b\ge M/2$ column positions and at most $4(E+1)$ holes.

If the column is incomplete globally, pick a hole $z$ within this interval if possible. Otherwise extend on one side to the first missing column position $z$ on that side. Writing $b'$ for the new column count, the length is at most $pb'$ since each added position costs at most $p$ sites. At most $4(E+1)$ holes remain. The exterior block count as before bounds the number of off-column hits by $5(E+1)$.

For each $1\le d\le M/2$, the interval contains at least $pd$ sites, hence at least $p$ in the residue of $z$ modulo $d$. Take $p$ consecutive sites of this residue including $z$. Once more the only term in the chosen column modulo $p$ is $z$. The product of distances from $z$ to the off-column hits therefore gives a contradiction whenever

$$
\Lambda(M/2)\ge p^{10(E+1)}.
$$

### Parameters

In both settings take

$$
E=\left\lfloor\frac{n}{2^{22}K^2}\right\rfloor,\qquad
M=\text{largest power of two at most }\frac{n}{2^{14} K}.
$$

For $K\ge256$, $D\le16K$, $Q\le25K$ and $n>2^{K-1}>2^{63} K^9$. The last inequality holds at $256$ and persists since $(1+1/K)^9<2$. Therefore

$$
M>\frac{n}{2^{15}K^2}>4D n^{2/3},\qquad M\ge200K.
$$

Using $M>n/(2^{15}K)$ gives $E/M<1/(128 K)$. Since $J\le K$ and $n/(n-1)\le16/15$,

$$
\frac{F}{n-1}\le80\left(2^{-22}+2^{-14}\right)<\frac1{200}.
$$

Hence $h\le M/200$ and $M-h>E+2$. We also have $10(E+1)K\le M/2-1$, giving the required divisor inequality by $\Lambda(M/2)\ge2^{M/2-1}$. On the square, the contradiction to $|H|\le n-1+E$ yields $\tau_n(n^2)\ge n+E$. On the prime rectangle the surviving column is complete and the counting argument above applies.
