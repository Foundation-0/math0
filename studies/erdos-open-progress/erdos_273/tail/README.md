# Infinite Bellman comparison for two parity pools

The test fails to disprove existence. These values concern the comparison, not actual covered density.

Use half-moduli \(q\ge2\) for which \(2q+1\) is prime, in increasing prime blocks. Let \(V\) be the comparison on the whole pool, defined on an infinite pool by taking the supremum over finite subsets. The two separate values satisfy \(V_0+V_1\le V\) for a common schedule. A value \(V/2<1\) would preclude two covers. For the tested schedule,
\[
 1.1761837649330014435299433
 \le V/2 \le
 1.5299636149835471132663928.
\]
The right endpoint is the **exact rational upper bound obtained** including the infinite tail. It is also the worst of the 256 upper bounds after assigning the first nine half-moduli. Neither endpoint is an exact evaluation of the infinite supremum.

Moreover **every** schedule with one common parameter per prime in this order satisfies
\[
 V/2\ge 20000001585518679869584328/(2\cdot10^{25})>1.
\]
This concerns the combined relaxation. Since it majorizes the sum of the separate values, failure here leaves room for partition-specific estimates.

## Why the Bellman test works

Here is a direct derivation of the operator used in the [minimum-modulus covering bound](https://github.com/Foundation-0/math0/pull/179). Each row specifies prefixes on prime axes with least significant digits first. At a node expose prime \(p\). Let \(a\) be the sum of the current fractions \(p^{-e}\) for rows ending here, bounding the forbidden fraction. For \(k\ge0\) let \(v_k\) be the continuation value of later rows whose current exponent is at most \(k\), dropping the current coordinate and keeping distinct row identities. After the last block the empty family costs zero.

Put \(w_k=(p-1)/p^{k+1}\) for \(k\ge1\), and \(B=\sum_{k\ge1}w_k(v_k-v_0)\). For \(1\le c\le p\), \(\delta=1-1/c\), use
\[
 v_0+F_c(a,B),\qquad
 F_c(a,B)=
 \begin{cases}
 \max\{B/(1-a),\ 1+c(a+B-1)\},&a<\delta,\\
 1+c(a+B-1),&a\ge\delta .
 \end{cases}
\]
In particular \(F_c(a,0)=g_c(a)=c(a-\delta)_+\).

We prove simultaneously that this value is nonnegative, increasing and supermodular in the selected rows, and at least one for any cover. Supermodularity means increasing marginal increments on adding a row.

* On nonnegative inputs \(F\) is increasing, separately convex and has increasing differences. For \(a<\delta\) the fraction dominates when \(B\le1-a\). At this switch both partial slopes increase from \(1/(1-a)\) to \(c\). At \(a=\delta\) the pieces meet and the slope in \(a\) cannot decrease. The \(B\)-slope is at most \(c\). The overall expression is increasing separately in each \(v_k\), including \(v_0\), whose smallest slope is \(1-c/p\).
* Adding a row gives nonnegative increments of \(a,B\). Indeed each increment of \(v_k\) dominates that of \(v_0\) by induction. On a larger starting family, each individual increment of \(v_k\), including \(k=0\), can only increase. Temporarily use the smaller increments on that larger family. Since its starting \(a,B\) are larger, separate convexity and increasing differences give at least the old gain. Restoring the true increments can only increase the result by coordinate monotonicity in the \(v_k\). This proves supermodularity. Zero on the empty set gives superadditivity on disjoint families.
* Over actual fibres the average continuation value is at most \(v_0+B\). Replace two incomparable sets of active future rows by their intersection and union. This preserves row frequencies, never decreases the sum by supermodularity, and strictly increases the sum of squared set sizes. Termination gives nested sets with frequencies \(p^{-e}\), hence the stated comparison average. For a cover, on every nonforbidden fibre the continuation is at least one by induction, and everywhere it is at least \(v_0\). For \(a<1,\ v_0<1\) this forces \(B\ge(1-a)(1-v_0)\), giving \(v_0+F_c\ge1\) in either branch. If \(a\ge1\) or \(v_0\ge1\) this is immediate.

Let \(n\) be the product of earlier virtual prime powers. Then
\[
 a=\sum_{d\mid n}\sum_{e\ge1}p^{-e}\mathbf1_{\{dp^e\text{ in the pool}\}},
 \qquad v_k=V_{\rm next}(np^k).
\]
Stages with no tests have no effect. Finite systems give finite recursions with eventually constant children.

## Sieve and finite computation

The schedule has \(c=1\) at 2 and 3, \(8/7\) at 5 through 13, and \(5/4\) thereafter. The scale is \(S=10^{25}\).

For primes below 101, bound.py keeps virtual integers through 500000. It sieves \(2dp^e+1\) through 150000000. Above that cutoff it discards multiples of primes through 31 up to \(p^e\le10^{12}\), then includes the geometric remainder. For the lower bound it drops terms beyond the exact sieve, drops children beyond the state limit, and takes zero continuation from 101 onward. For rounding, first compare \(a\) with the true child values, then use monotonicity in the child values at fixed \(a\). The implementation uses \(pB=p\sum_{k\ge1}w_k v_k-v_0\).

After leaving the integer table one can bound the number of eligible earlier factors by \(Y=\tau(n)\). For current \(p>7\) a stronger bound is
\[
 Y=\max_{t\in(\mathbb Z/105)^\times}\#\{d\mid n:\gcd(2dt+1,105)=1\}.
\]
For fixed factors from current and later primes their product is a unit modulo 105, and the successor exceeds 7. Every subsequent exponent \(k\) multiplies the bound by at most \(k+1\). This justifies \(a\le Y/(p-1)\) and sending child \(k\) to \(Y(k+1)\) with no further sieve. At the switch to 101 the table uses the same modular maximum. For \(p\le7\) it uses \(\tau(n)\) on exiting.

For the compressed recursion down from 251, retain the Bellman operator through \(Y=3000\). A polynomial bound \(CY+TY^3\) handles larger states and omitted powers. Indeed
\[
 v_0+F_c(a,B)\le g_c(a)+v_0+cB\le ca+v_0+cB.
\]
This uses a random multiplier \(D=k+1\) with \(\Pr(k\ge j)=c/p^j\) for \(j\ge1\). Thus \(C\) changes to \(C+c(C+1)/(p-1)\), and \(T\) is multiplied by
\(M_p=1+c(7p^2-2p+1)/(p-1)^3\)
by the geometric series for \(\mathbb E D^3\). For omitted \(w_k\) sums from \(k=K\ge7\), \(p^K\ge10^{16}\), the bounds with undistorted weights are \((K+2)/p^K\) and \(4(K+1)^3/p^K\). The cubic bound follows from the successive ratio at most \((9/8)^3/2<3/4\).

## The 256 splits

Any unused small half-modulus can be assigned arbitrarily. By parity exchange fix 2 on colour zero. In parity.tsv the mask bits in order correspond to \(2,3,5,6,8,9,11,14,15\). The two individual upper bounds allow all unassigned larger moduli on the side being tested. The joint bound uses disjointness at every step. If the two mandatory small contributions at a node have minimum \(s\), and \(a\) is the full fibre sum, then
\[
 F(a_0,B_0)+F(a_1,B_1)
 \le F(a-s,B_0+B_1)+g(s).
\]
Indeed for fixed \(B_0+B_1\) convexity puts the maximum at an endpoint, and increasing differences assign all continuation to the larger fibre sum. Convexity and increasing differences then maximize the result at the most unequal allowed pair. Rounding \(s\) down only relaxes this bound. The zero and positive exponent children propagate their summed comparisons by the same monotonicity argument. Above the split primes they cost at most the full value by superadditivity. The last column takes the smallest of twice each individual bound, the joint bound, and the full comparison bound. Divide by \(2S\) for an upper bound on the smaller comparison. The split improves 130 of 256 upper bounds, with none below one.

## Scalar middle and cubic tilt at infinity

For \(256<p\le R=2^{20}\) use \(g_c(a)+v_0+cB\) with \(c=5/4\), and the divisor envelope above. The finite sum is increasing and convex in \(Y\) by induction, so linear interpolation between grid points bounds it from above. The grid has 16 points per doubling from 16 to \(2^{19}\) and all smaller integers. Larger states use the linear majorant \(CY\) starting at \(C=0\) beyond \(R\). In large.py, \(k\ge K\) is charged with the exact first moment \(((K+1)p-K)/(p^K(p-1))\) times \(c\). Everything is rounded upward.

For \(p>R\) additionally apply the [cubic tilt from the minimum-modulus covering bound](https://github.com/Foundation-0/math0/pull/179). For \(Z=Y\prod_{256<r<p}D_r/(p-1)\) with independent multipliers,
\[
 g_c(Z)=\frac{125}{27}Z^3\phi(5Z),\qquad
 \phi(t)=\frac{27(t-1)_+}{4t^3}.
\]
Take \(\phi(0)=0\). Weight the law of each \(D_r\) by \(D_r^3/M_r\). On \(256<r\le R\) keep the coefficients for exactly \(0\le j<40\) twos and all other factors one. Their generating polynomial before truncation is
\[
 \prod_{256<r\le R}
 \frac{1-c/r+8c(r-1)x/r^2}{M_r}.
\]
Use downward-rounded coefficients \(b_j\), and charge the omitted mass at \(\phi\le1\). For the retained part the other factors can be held fixed. Starting at the first argument \(t\ge1\), the sum over doublings is \(9/t^2-54/(7t^3)\le49/27\) by differentiation. Thus the multiplier is bounded above by
\(1-\sum b_j+(49/27)\max b_j\), rounded up to \(2548266721367951465252739/S\).

For \(x=2^k,\ k\ge20\), the product of the primes in \((x,2x]\) divides \(\binom{2x}{x}\le4^x\), so their count is at most \(2x/k\le x/10\). On this range \(M_p\le1+9/p\) by substitution. The block product is at most \(\exp(9/10)<5/2\) (sum the series through degree four and bound the tail by a geometric series with ratio \(3/20\)). The contribution of the first block to the sum of \((p-1)^{-3}\) is at most \(1/(10R^2)\). Including moment growth gives ratio bound \(5/8\) across successive block majorants. Consequently a coefficient for the whole infinite remainder at 256 is
\[
 \frac{125}{27}\left(\prod_{256<r\le R} M_r\right)
 \frac{2548266721367951465252739}{S}
 \frac{1}{10R^2}\frac52\frac83.
\]
The exact upper endpoint after rounding the product is in large.log. This separate cubic charge adds to the middle estimate at 256. The argument applies uniformly to every finite system and requires no uniform prime-pair asymptotic.

## A barrier for all common schedules

barrier.py uses only \(q\le75000000\), \(P^+(q)\le71\) and virtual states \(n\le3000000\). Outside the state table use zero as the lower bound on the **increment** \(v_k-v_0\). For retained children use \(\max(0,\underline v_k-\underline v_0)\) in the formula with base \(\underline v_0\). This is valid even if the latter difference overestimates the true increment. First replace each child value by \(\max(\underline v_k,\underline v_0)\le v_k\), then use monotonicity in all child values.

On a parameter interval \([l,h]\), the minimum of \(F_c(a,B)\) is attained at \(l\) if \(a+B\ge1\), at \(h\) otherwise. This follows from the linear slope \(a+B-1\) up to \(c=1/(1-a)\) if \(a<1\), and the maximum with the constant plateau beyond that point. Take that minimum separately at each virtual state, rounding down. For primes above 11 allow the full interval \([1,p]\). At 2 through 11 enforce shared parameter intervals by exhaustive bisection, splitting a box into two closed halves until its lower bound exceeds 2. The heuristic choosing the next coordinate cannot skip either half. The log records 22579 visited boxes, maximum depth 44, and the minimum terminal lower bound. This removes schedule tuning as a possible fix for the combined comparison in this order. The [separate argument](../independent/README.md) tests the base construction's original order on the original moduli.

## Reproduction

Run from this directory. The first two commands regenerate tables. All three outputs and both tables also agreed under the additional flags -O and -Werror.

~~~sh
python3 -I -B large.py >large.log
python3 -I -B bound.py 500000 150000000 101 >bound.log
python3 -I -B barrier.py 3000000 75000000 71 11 >barrier.log
~~~

