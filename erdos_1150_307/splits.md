# When one side has three or four primes

**Theorem.** Suppose two finite sets of primes $P,Q$ satisfy
$$
\left(\sum_{p\in P}\frac1p\right)\left(\sum_{q\in Q}\frac1q\right)=1.
$$
If $|P|=3$ then $|Q|\ge210$. If $|P|=4$ then $|Q|\ge66$. These are computer-assisted lower bounds of **213** and **70** for the respective union sizes. Neither endpoint is asserted attainable.

[Bonfioli, version 1.78.4](https://github.com/ElVec1o/erdos307/blob/v1.78.4/paper/erdos307.tex) gives 211 and 66 in the propositions titled *Three primes force 211* and *Four primes force 66*. Han Wang's comparison for two members, reproduced there, measures reciprocal sums against one rational reference. Here we change the reference as primes are ruled out. This shrinks the denominator of the approximation, and for three primes we use the actual Euclidean remainders up to each denominator bound. We give a separate proof of all numerical prerequisites, independent of the large computation at union size 60.

## 1. Two short lists

Write $s(S)=\sum_{p\in S}1/p$ and use $s(a)$ for the same sum on the prime divisors of a squarefree integer. Put $A=\prod P$, $B=\prod Q$, $k=|Q|$. The numerator $A'=As(A)$ is coprime to $A$ by reduction modulo each prime factor. Thus the two reduced fractions are $B/A,A/B$, the supports are disjoint, and $A'=B,\ B'=A$. In particular, the equation is about a two-cycle of the arithmetic derivative.

Suppose the stated bound fails. In the preliminary estimates allow $k\le209$ or $65$, respectively, so that the union has at most 212 or 69 elements. Write $S_i$ for the mass of the first $i$ primes. The union has mass at least 2, whereas $S_{58}<2$. The product of the first 59 primes exceeds $3\cdot10^{110}$. Each of $A/B,B/A$ is at most $S_{212}<3$. It follows that both products exceed $10^{55}$.

Let $g$ be the largest prime of $A$, write $A=dg$, and put $u=d'$. Then $g>10^{12}$. Put $\epsilon=10^{-12}$. If $A$ is odd, then $x=s(A)$ is bounded by $s(3\cdot5)+\epsilon$ or $s(3\cdot5\cdot7)+\epsilon$. Since $x+1/x$ decreases on $(0,1)$, either bound forces more reciprocal mass than is available. The checks use $S_{212}$ and $S_{69}$ respectively. With $A$ even, $B$ is odd and $B'=A$ gives **even** $k$. Thus $k\le208$ or $64$.

For each remaining $d$, the two identities become
$$
B=ug+d,\qquad s(B)=\frac d u-\frac{d^2}{uB}.\tag{1}
$$
Since $(u,d)=1$, the primes of $B$ avoid all prime divisors of $du$. Write $q_1,q_2,\ldots$ for the allowed primes in order and $U_i=\sum_{a=1}^i1/q_a$, with $U_0=0$.

* For three primes, $d=2p$. If $p\ge17$, $(1/2+1/17+\epsilon)(S_{209}-1/2)<1$. For $p=5,7,11,13$ use $(s(d)+\epsilon)U_{208}<1$. Only $d=6,\ u=5$ remains.
* For four primes, $d=2pr$, $2<p<r$. For $p>60$ use $(1/2+2/61+\epsilon)(S_{65}-1/2)<1$. For $p\le60$ and $r>3000$, use $(1/2+1/p+1/3000+\epsilon)(S_{66}-1/2-1/p)<1$. Check the remaining prime pairs by $U_{64}>d/u-10^{-20}$.

In both finite ranges $d^2/(uB)<10^{-20}$. Set $t=d/u-10^{-20}$. The least $n$ with $U_n>t$ is 205 when $d=6$. For four primes all surviving pairs have $p=3$.

| $n$ | $r$ | Possible even $k$ |
|---|---|---|
| 62 | 7, 11, 13, 19 | 62 or 64 |
| 63 | 29, 37, 41 | 64 |
| 64 | 47, 53, 61, 79, 83 | 64 |

## 2. What the continued fraction checks

For $\alpha=a/b$ with $b>0$ let
$$
G(z)=\min_{1\le y\le z,\ x\in\mathbb Z}|ay-bx|.
$$
The Euclidean algorithm computes $G$ exactly. Start with denominators $0,1$ and error magnitudes $b,a\bmod b$. Each division replaces the older denominator by itself plus the quotient times the newer denominator, and the older magnitude by the remainder. Stop at the last denominator at most $z$, taking the later one at a tie. If its error vanishes the minimum is zero.

Indeed, consecutive convergent vectors $(x_i,y_i)$ have determinant $\pm1$, and their signed errors alternate up to the final zero. For $y_i\le z<y_{i+1}$ write any competitor in this integral basis. If the coefficient on the second vector is nonzero, that on the first must be nonzero with opposite sign to keep $0<y<y_{i+1}$. The errors therefore add in absolute value. If the second coefficient vanishes the conclusion follows directly.

We also use $|\alpha-x/y|\ge 1/(C y^2)$ for every **distinct** rational $x/y$, with $C=2+$ the largest partial quotient including the integer part. Before the final denominator, the determinant identity gives $b\le(y_{i+1}+y_i)|ay_i-bx_i|$ and $y_{i+1}+y_i\le C y_i$. From the final reduced denominator $b_0$ onwards use $1/(b_0y)$. This proof works for signed $\alpha$ by taking its floor first.

## 3. Covering the possible changes to a prefix

Take the reference set $R_0=\{q_1,\ldots,q_n\}$. Suppose $h$ primes are omitted and $k-n+h$ primes inserted. If $j$ insertions exceed a cutoff $T$, the other $e=k-n+h-j$ insertions are at most $T$. A necessary condition is
$$
U_{n-h}+U_{n+e}-U_n+j/T>t.\tag{2}
$$
The $(i+1)$-st smallest bounded insertion, for $0\le i<e$, is at most
$$
\left\lfloor\frac{e-i}{t-j/T-U_{n-h}-(U_{n+i}-U_n)}\right\rfloor\tag{3}
$$
when the denominator is positive. Indeed the last $e-i$ terms each contribute at most its reciprocal. Take the minimum with $T$ and multiply the resulting bounds to get $X$.

At any node, delete the already fixed omissions from $R_0$ to obtain $R$, with product $D$. Write $f$ for the product of the remaining omissions and $Y$ for the product of all insertions. Then $B=DY/f$. We use $f\le H$, the product of the largest still eligible primes in the required number. Put $\alpha=d/u-s(R)$. Subtract the sum on the remaining omissions from the sum on the insertions. The resulting rational has denominator dividing $fY$ and differs from $\alpha$ by exactly
$$
\Delta=\frac{d^2f}{uDY}>0.\tag{4}
$$
Before adding all insertions the difference increases by the sum of the missing reciprocals.

If the test at a node is inconclusive, branch on the largest remaining omission in decreasing order. For each choice, the least possible cost of the omissions still to come is attained by the next largest eligible primes. Prune when even that cost exceeds the available mass in (2), subtracting the cost already fixed. Later choices only increase the minimum cost. Reaching a feasible fully specified omission set without a certificate raises an error. This covers the unbounded primes without factoring a prospective member.

## 4. Three primes

Use $T=10^7$. Since $U_{204}+4/T<t$, at most $k-205$ primes can exceed $T$ for $k=206,208$. Replacing another small prime by a tail can only decrease the maximal mass. The table gives the last $h$ passing (2) for each $j$, starting at zero.

| $k$ | $j=0$ | $j=1$ | $j=2$ | $j=3$ |
|---|---|---|---|---|
| 206 | 13 | 5 | | |
| 208 | 21 | 18 | 13 | 5 |

At a node take $b=5D$, $a=b\alpha$ and start at $z=HX$. With $\ell$ large primes still to add and $q$ the least of them, the approximation just described has denominator $y\le z$. Its error is at most $(\ell+1)/q$ because $\Delta=36/(5B)<1/q$ by the other factors of $B$. Thus if $G(z)>0$, update
$$
z\gets z\left\lfloor\frac{(\ell+1)bz}{G(z)}\right\rfloor.
$$
After the last insertion, (4) implies $G(z)\le b fY\Delta=36f^2$. So **$G(z)>36H^2$ excludes the node**. Zero gaps before the last insertion require branching.

`three.py` rounds each reciprocal down in units of $10^{-35}$ for the mass comparisons, allowing an extra $k$ units of slack. All costs and prefixes use these same rounded weights, so no true candidate is lost. At removal of $p$, the numerator changes to $(a+5D/p)/p$. The verifier uses the integer Euclidean test with the exact updated numerator. `three_oracle.py` uses exact rational mass budgets and computes the final test by inversion. Since $a$ is a unit modulo $b$ by reduction at 5 and at each prime in $R$, for $z,L<b$ a nonzero residue of absolute value at most $L$ from some $y\le z$ exists exactly when a multiple of $a^{-1}$ with multiplier in $[1,L]$ has absolute least residue at most $z$. If either bound is at least $b$ the oracle conservatively branches.

## 5. Four primes

We first bound the penultimate prime when $n=62,\ k=64$. If it exceeded $10^{12}$, the first 62 primes would have mass in $(d/u-3\cdot10^{-12},d/u)$. Their last prime cannot exceed 16000, since $U_{61}+1/16000<d/u-3\cdot10^{-12}$ in all four cases. Enumerate increasing prefixes, stopping as soon as the least available completion has too little mass. With weights $\lfloor10^{25}/q\rfloor$ allow 62 units for rounding. For the last slot even an arbitrary integer with weight in $[a,b]$ would require an integer in $(10^{25}/(b+1),10^{25}/a]$. The four searches reach 35, 161003, 62964 and 215 last-slot tests, respectively, and every interval is empty. The second verifier uses a different scale and checks actual primes.

For $T=10^5$ first suppose every insertion is bounded by $T$. Take $M=\prod R_0$, $H$ the product of its largest $h$ primes and $X$ from (3) with $j=0$. Compare $s(R_0)$ with $d/u$ plus the omitted mass minus the inserted mass. The denominator divides $ufY$ and (4) gives the necessary inequality $M\le C d^2uH^3 X$ with $C$ computed from $s(R_0)$. This fails for every case passing (2).

Otherwise let $q>T$ be the largest prime. Allow **any** size for every earlier insertion, only using (3) with $j=0$ without truncation at $T$, and the penultimate bound when applicable. These give finite caps for all earlier insertions. Let $X$ be their product bound. Require (2) with the largest term replaced by $1/T$, using all the other insertions at their smallest possible values. At a node apply the separation inequality of Section 2 to $\alpha$ before and after including $q$. With $Y=Y_0 q$ one gets
$$
\frac1{C(fY_0)^2}\le\Delta+1/q\le2/q,\qquad
\frac1{C(fY_0 q)^2}\le\Delta.
$$
Indeed $B/q\ge2^{61}>d^2/u$ here. Consequently $uD\le2C^2d^2 H^5X^3$. The verifier excludes all nodes by this inequality or by branching. `four_oracle.py` enumerates the admissible complete omission sets directly, so $H=1$ at its separation test.

These exclusions settle the two stated splits only. The prime-set existence question in [Erdős 307](https://www.erdosproblems.com/307) remains open.
