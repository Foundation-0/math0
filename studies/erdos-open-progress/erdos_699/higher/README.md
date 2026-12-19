# Exact bounds for Erdős 699 at indices 4, 5, 6, 8

**Finite theorem.** If \(i\in\{4,5,6,8\}\), \(1\le i<j\le n/2\), and \(n<2^{332193}\), there is a prime \(p\ge i\) dividing both binomial coefficients. In particular this includes \(n\le10^{100000}\). Section 5 adds a further necessary condition for any exception at index four. The unrestricted problem remains open.

The localization and degree bounds follow the ideas in [Van Doorn and Rocca's manuscript](https://erdosproblems.ai/wiki/library/factorials_binomials/van_doorn_rocca_2026_partial_progress_erdos_problem_699) and the [Plasma effectivity discussion](https://erdosproblems.ai/wiki/research/erdos_699/archive/previous_bounds/effectivity). Proofs of the specific estimates used here follow. No novelty claim is intended.

## 1. Localization

Suppose the triple is bad. Put \(X=j,\ Y=n-j\), and let \(V\) be the part of \(\binom ni\) supported on primes \(p\ge i\). For each \(p\mid V\) there is a unique \(t\in[0,i-1]\) with \(p\mid n-t\). Write \(p^e\Vert n-t\). The contribution to \(V\) is \(p^{e-[p=i]}\), since \(i!\) cancels exactly one factor at \(p=i\).

Counting multiples of each prime power in the factorials gives
\[
 v_p\binom nj=\sum_{a\ge1}
 \left(\lfloor n/p^a\rfloor-\lfloor j/p^a\rfloor-\lfloor(n-j)/p^a\rfloor\right).
\]
Each summand is 1 if \(j\bmod p^a>n\bmod p^a\), and 0 otherwise. Badness forces all summands to vanish for \(p\mid V\). At \(a=e\), \(X\equiv s,\ Y\equiv t-s\pmod{p^e}\) for some \(0\le s\le t\). The full set of inequalities is equivalent to digitwise domination of \(j\) by \(n\) in base \(p\). A larger digit causes failure at the modulus ending at that digit, and digitwise inequalities imply all the residue inequalities.

An integer polynomial of order at least \(m\) at all \((s,t-s)\) on this grid has value at \((X,Y)\) divisible by \(V^m\). Expand in powers of \(X-s,Y-(t-s)\) and apply the preceding congruences prime by prime.

## 2. Explicit divisors

For \(i=4\), use
\[
 F=(XY)^3((X-1)(Y-1))^2(n-2)^2(n-3)^3
    ((n-1)(n-2)-XY),\qquad n=X+Y.
\]
The orders are at least 6. The last factor fills the missing order at \((0,1),(0,2),(1,2)\) and their reflections. At the physical pair it is positive since \(XY\le n^2/4,\ n\ge10\), so \(0<F<n^{17}/4^5\).

For the other indices put \(k=\lfloor2i/3\rfloor,\ A=k(k+1)/2\) and take
\[
 F=\prod_{a=0}^{k-1}((X-a)(Y-a))^{k-a}
 \prod_{t=i-k}^{i-1}(n-t)^{k-i+1+t}.
\]
At \((s,t-s)\) the first product contributes order at least \(2k-t\), the second at least \(k-i+1+t\). All factors at the physical pair are positive and each paired factor is at most \(n^2/4\).

Thus \(4^A V^m<n^d\) is necessary, with parameters in the table.

| \(i\) | \(m\) | \(A\) | \(d\) | \(s_i=\pi(i-1)\) | \(\alpha_i\) | \(b_i\) |
|---|---|---|---|---|---|---|
|4|6|5|17|2|7/6|2|
|5|5|6|18|2|7/5|6|
|6|7|10|30|3|8/7|4|
|8|8|15|45|4|19/16|5|

For each prime \(p<i\) let \(P_p\) be the largest \(p\)-power dividing any \(n-t\), \(0\le t<i\). Choose a maximizing offset \(r_p\). At any other \(t\), the power of \(p\) in \(n-t\) divides \(r_p-t\). The product of those powers divides \(r_p!(i-1-r_p)!\), hence \((i-1)!\). Multiplying over small primes gives
\[
 V\ge\frac{\prod_{0\le t<i}(n-t)}
 {c_i (i-1)!\prod_{p<i}P_p},\qquad c_5=5,\quad c_4=c_6=c_8=1,
\]
where \(c_5\) accounts for the single 5 canceled by \(5!\). For \(n\ge65536\) the numerator exceeds \(n^i/2\) since \(\prod_t(1-t/n)\ge1-\sum_t t/n\).

Write \(R\) for the product of the two largest \(P_p\). The mean of the two largest logarithms bounds the mean of all \(s_i\), so \(R^{s_i}\ge(\prod P_p)^2\). Therefore any row passing the polynomial test for \(n\ge65536\) satisfies
\[
 R>2^{-b_i}n^{\alpha_i}\ge2^{-5}n^{8/7},\qquad
 \alpha_i=\frac{2(im-d)}{s_i m}.
\]
The integer checks are \((2c_i(i-1)!)^{2m}<2^{b_i s_i m}4^{2A}\) and \(16(\alpha_i-8/7)\ge b_i-5\).

## 3. Covering rows

In a band \(2^L\le n<2^U\), \(L\ge16\), some primes \(p<q\) among \(2,3,5,7\) must supply
\[
 P_pP_q\ge 2^K,\quad K=\lfloor8L/7\rfloor-5,\qquad
 n\equiv r\pmod{P_p},\quad n\equiv s\pmod{P_q},
 \quad 0\le r,s\le7.
\]

**Small bands.** The C++ program below.cpp handles \(n<65536\) directly. Through \(n<2^{512}\) it then uses \(U=L+1\), enumerates every \(P=p^a<2^U\) with \(a\ge1\), and uses the smallest \(Q=q^b,\ b\ge1\), satisfying \(PQ\ge2^K\). Both actual powers exceed 1 because \(p,q<i\). If \(P=P_p\), then \(Q\mid P_q\). For every \(d=s-r\) the residue of \(n-r\) modulo \(PQ\) is \(dP(P^{-1}\bmod Q)\). Enumerating these progressions beginning at \(2^L-7\), adding every allowed \(r\), and clipping to the band is exhaustive.

**Large bands.** In tower.cpp take \(L=512\) initially, \(T=\lfloor(K-L)/3\rfloor\), \(U=\min(L+T,332193)\). Start the next band at \(U\), stopping at the upper limit. The first power lies between \(2^{K-U}\) and \(2^U\). Cover this by intervals \([2^z,2^{z+T})\) starting at \(z=K-U\) in steps of \(T\). Then \(P_q>2^{K-z-T}\). Use the smallest \(p\)-power at least \(2^z\) and the smallest \(q\)-power at least \(2^{K-z-T}\) as moduli \(P,Q\). Both divide the actual selected powers. Their product is at least \(2^{K-T}\ge2^U\), so each residue class supplies at most one row. Both powers exceed 7. If \(r=s\), the least representative is \(r\) and lies below the band. Otherwise it is \(r+(dP(P^{-1}\bmod Q)\bmod PQ)\), since even the largest multiple of \(P\) below \(PQ\) leaves room to add 7. Across 142 bands and 17,976 choices of moduli, none of the 1,150,464 classes supplies a row.

## 4. Exhausting columns and verification

Every small-band candidate undergoes the strict polynomial test. For each survivor below.cpp factors every \(n-t\) by trial division, removes inactive primes, and checks reconstruction of \(V\). The code stops on any survivor at or above \(2^{62}\) to protect trial-division arithmetic. None occurs. CRT intersects the permitted residues \(j\bmod p^e\) until the modulus exceeds \(n/2\) or all components have been used. A residue larger than \(n/2\) cannot contribute a nonnegative column in the interval. Every remaining \(i<j\le n/2\) is tested by the full digit criterion.

| \(i\) | Passing rows | Largest passing row | Final C++ digit tests | Bad |
|---|---|---|---|---|
|4|232|2140238318123876355|25|0|
|5|301|134217732|41|0|
|6|277|72453125|8|0|
|8|472|69636|31|0|

**Independent implementation.** The Python oracle uses the index-specific power bounds, different bands and the exact \(q\)-power with a lower \(p\)-power through \(2^{768}\). It reconstructs \(V\) from individual numerator factors and checks the active primes via Legendre's sum. GNU factor supplies proposed factors. For each prime candidate \(p>2\), the oracle recursively proves the factorization of \(p-1\) and finds a unit of order \(p-1\), using \(a^{p-1}=1\pmod p\) and \(a^{(p-1)/q}\ne1\pmod p\) for every prime \(q\mid p-1\). A composite modulus has fewer than \(p-1\) units. All factor products are checked. Progressions start at their least term above \(i\) and stop separately as soon as each contains at most one term. Final Legendre tests give the same conclusion and passing-row counts and maxima.

Above that cutoff oracle.py chooses \(T=\lfloor L/20\rfloor,\ U=\min(L+T,332193)\) and groups the second power by \([2^x,2^{x+T})\) for \(x\) in steps of \(T\) starting at \(T\lfloor(K-U)/T\rfloor\). Set \(y=K-x-T\). It computes weaker prime powers \(A,B\) verifying \(2^{y-4}\le A\le2^y\) and \(2^{x-4}\le B\le2^x\) exactly. They divide the first and second powers respectively. A row would have \(0<(n-r)/A<2^{U-y+4}\) and \((n-r)/A\equiv(s-r)A^{-1}\pmod B\). The check \(x+y\ge U+9\) excludes \(r=s\). For differences \(1,\ldots,7\), extended Euclid gives the residues and their negatives, all at least \(2^{U-y+4}\). This covers 15,690 choices over 125 bands. The programs share the mathematical reduction and GMP for arbitrary-precision primitives. They share no search code.

## 5. A further all-height restriction at index four

For a bad triple at index four the finite computation gives \(n\ge2^{332193}\). Put \(R_t\) equal to the part of \(n-t\) coprime to 6 and write \(j/n=A/q\) in lowest terms. Then \(q>1\), \(R_0\mid j\), and \(q\mid n/R_0\). Also the selected maximum offsets for 2 and 3 are distinct, by \(P_2P_3>n^{7/6}/4>n\).

First, \(R_1>1\). If \(n-1\) had only factors 2 and 3 and both occurred, \(n\) would be coprime to 6 and \(q=1\). If \(n-1=2^a\), the other inputs are \(2^a+1,2^a-1,2(2^{a-1}-1)\). Their 3-parts are at most \(3a\), since \(v_3(4^h-1)=1+v_3(h)\) for \(h>0\). To see the identity, first take \(h\) prime to 3 and use the geometric sum. Each cubing then adds one 3 since \(z^2+z+1\equiv3\bmod 9\) for \(z\equiv1\bmod3\). If \(n-1=3^a\), the 2-parts of \(3^a\pm1,3^a-2\) are at most \(4a\). For odd \(h\), \(3^h\equiv3\bmod8\), and repeated squaring adds one 2 at a time after the first squaring in \(3^{2h}-1\). Either pure power would give \(P_2P_3\le4an\), impossible since \(n^{1/6}>16a\) here. Indeed if \(2^L\le n<2^{L+1}\), \(L\ge512\), then \(a\le L\) and \(2^{L/6}>16L\) by induction using \(2\cdot512^6>513^6\).

A prime of \(R_1\) divides \(A\) or \(q-A\) by localization. Hence \(q\ge6\). For \(1\le t\le3\), each prime power of \(R_t\) divides a nonzero factor \(tA-sq\) for some \(0\le s\le t\), by reducing \(qj=An\). If offset zero were unselected then \(n/R_0\le6\) and \(q=6\). Some offset \(1\le t\le3\) is also unselected, so \(R_t\ge(n-3)/6\), but \(R_t\le(3q)^4=18^4\). This proves that one selected position is zero.

Let the other position be \(r\). Denote the powers at \(0,r\) by \(P,Q\) respectively, and put \(u=n/P,\ v=(n-r)/Q\). The off-maximum parts give \(q\le 3P\). For \(r=2\) the coprime \(R_1,R_3\) have product dividing
\(A(q-A)(3A-q)(3A-2q)\), since the endpoint factor 3 is harmless. Their product exceeds \(n^2/144\), while the absolute value of the displayed expression is at most \(4q^4\). Hence \(u<15\sqrt n\). For \(r=3\) use \(R_1R_2\mid A(q-A)(2A-q)\) in the same way, giving \(u<16n^{1/3}\).

For \(r=1\), there is a stronger mixed inequality
\[
 \boxed{u^7v^2<576n^4.}
\]
Indeed \(u=R_0,\ v=R_1\), since \(n,n-1\) are coprime. Define
\[
 C(X,Y)=-2X^2+2XY+Y^2+4X-5Y,\qquad
 G=(XY)^2(X-Y)C(X,Y)C(Y,X).
\]
At \((0,1),(1,0)\), the conic takes values \(-4,2\) respectively. A prime of \(R_1\) thus ensures both conic values at \((j,n-j)\) are nonzero. The factor \(X-Y\) is nonzero since \(q\ge6\). The orders of \(G\) on rows \(0,1,2,3\) are at least \(7,2,3,2\) respectively. At the origin the two conics each contribute one. On row two the endpoints gain a conic and the middle point gains both conics and \(X-Y\). On row three both interior points are common zeros of the conics. It follows that
\[
 u^7v^2R_2^3R_3^2\ \mid\ G(j,n-j).
\]
Each conic has absolute value at most \(2n^2+5n\) there. Together with \(XY\le n^2/4\) this gives \(|G|<n^9\). The off-maximum valuations give \(R_2\ge(n-2)/2\) and \(R_3\ge(n-3)/6\). Since \((n-2)^3(n-3)^2>n^5/2\) for \(n\ge32\), the boxed bound follows.

These restrictions leave the cofactors unbounded. In particular, the lower bound on the product of two prime powers gives a finite CRT cover for each preset height. It does not establish a last possible band. None of these arguments determines whether an admissible counterexample exists beyond the certified range.

## 6. Reproduction

Run from this directory on a 64-bit Linux system with g++, GMP development headers and libraries, Python 3, and GNU factor. The shell scripts rebuild the outputs under build/.

~~~sh
bash repeat.sh
bash parity.sh
bash controls.sh
~~~

The reports are primary.log, oracle.log, and controls.log. Each records three identical output hashes. The Python runs use isolated, optimized isolated, and warnings-as-errors isolated modes, all with -B. The controls verify the 82 grid points and reject 36 false counterexamples by comparing direct exact binomial gcds to the Legendre criterion. One is \((28,5,14)\), where only 5 qualifies. All arithmetic decisions use integers. No Lean formalization of this finite computation is claimed.

