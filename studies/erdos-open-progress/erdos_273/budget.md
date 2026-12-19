# Charging overlap in the Lewis projection argument

**Claim.** If a distinct system in Problem 273 covers the integers, then
\[
  \sum_m 1/m > 1+4\cdot 10^{-45}.
\]
All sums over classes count each modulus once. This estimate is a necessary
condition only. It uses two mathematical estimates from a preprint.
No priority claim is intended.

## A recurrence with an error term

Write \(q\) for a prime factor of the period, or an intermediate prime that
does not divide it. Put
\[
 H(q)=\prod_{r\le q,\ r\text{ prime}} (1-1/r)^{-1},
 \qquad M(q)=H(q)/q.
\]
Use uniform density on the common period. Before processing \(q\), let
\(U\) be the set still missed by all moduli with largest prime factor
less than \(q\), and let \(u\) be its density. For every class \(C_m\)
with largest prime factor of \(m\) equal to \(q\), let \(D_m\) denote its
projection to modulus \(d=m/q\), that is, the class with the same
residue modulo \(d\). Set
\[
 e_q=\sum_m \mu(C_m\cap U^c)
\]
for this layer alone. At each integer covered by \(k\) classes, the
first nonempty layer contributes zero to the integrand of this sum.
Therefore \(\sum_q e_q\le\eta=\sum_m1/m-1\) in a covering.

The set \(U\) is independent of the entire \(q\)-coordinate. Hence
\(\mu(D_m\cap U^c)=q\mu(C_m\cap U^c)\), including when \(q\mid d\).
Consequently
\[
 \mu(\bigcup_m D_m)\le u+q e_q.
\]
The density of this projected union is at least that of the union with
all residues set to zero. Indeed, fix all coordinates but one and align
the requirements on the remaining prime-power coordinate. The previously
active tests in that fibre then form nested prefixes, and their union
has the smallest possible size, the size of the largest test. Integrate
and repeat for each coordinate.

Take independent
\(V_r\) for primes \(r\le q\) with
\(\Pr(V_r\ge j)=r^{-j}\) and set \(Z=\prod r^{V_r}\).
Then \(\Pr(Z=d)=1/(dH(q))\) for each \(q\)-smooth \(d\).
All divisibility tests by these \(d\)'s have the same joint law as
on the common period by CRT. The events \(Z=d\) are disjoint since
the moduli are distinct within the layer. They imply \(d\mid Z\), so
\[
 \sum_m\frac1m=M(q)\sum_m\Pr(Z=m/q)
 \le M(q)\mu(\bigcup_m D_m)\le M(q)u+H(q)e_q.
\]
This gives the recurrence
\[
 u_{\rm after}\ge (1-M(q))u-H(q)e_q.
\]
It applies without any cutoff on the moduli. It is a version of the
Lewis projection step in [Filaseta and Kalogirou, §3](https://arxiv.org/pdf/2407.15280v1#page=9)
that accounts for the intersections as they occur.

## Applying two estimates from Filaseta and Kalogirou

Let \(Y=p_N\) be the first prime above \(2\cdot10^{23}\), so
\(Y<4\cdot10^{23}\) by Bertrand's postulate. Certainly \(N>10^9\).
For example \(\pi(2n)\ge\log(4^n/(2n+1))/\log(2n)\) follows by bounding
\(\binom{2n}n\) from below by the mean coefficient and noting that the
power of each prime in this binomial coefficient is at most \(2n\)
by the factorial valuation formula. Take \(n=10^{12}\).

The sum of the reciprocals of all even 3-smooth integers at least 4
is 1. Among them the numbers
\(8,24,32,48,64,144,216,288,324,384\) have composite successors,
and the sum of their reciprocals is \(2645/10368>1/4\).
Thus the uncovered density after 3 is at least \(1/4\).
For primes starting at 5, \(M(q)\le M(5)=3/4\) since the ratio for
successive primes \(q<r\) is \(q/(r-1)\). Write
\(A=\prod_{5\le q<Y}(1-M(q))\) over primes. Iterating the recurrence
gives uncovered density at least \(A/4-H(p_{N-1})\eta\) before \(Y\).

Use [Filaseta and Kalogirou, Lemmas 1 and 2, pp. 6–7](https://arxiv.org/pdf/2407.15280v1#page=6).
In their notation \(M_1(q)=H(q)/q\). Lemma 2 gives
\[
 A>3.84636486599 Y^{-1.7826381}
 \exp(-0.8913191/\log Y)>3.7 Y^{-1.783},
\]
using \(\log Y>50\) and \(e^{-x}\ge1-x\).
Since \(M(q)=H(q)-H(p_{i-1})\) for \(q=p_i\),
\[
 H(p_{N-1})=3+\sum_{5\le q<Y}M(q)\le3-\log A<102
\]
using \(\log Y<55\).
Apply Lemma 1 with zero distortions before index \(N\) and their specified
constant afterwards. In this distortion scheme the marginal on the
earlier coordinates stays uniform. A cover must therefore have uncovered
density before \(Y\) at most the sum of later layer masses, which is
at most
\[
 0.657743(\log Y)^{16}/Y^3 < \tfrac14 Y^{-1.783}.
\]
If there are no such layers this upper bound holds trivially.
The numerical comparisons use \(Y^{1.217}>2\cdot10^{28}\) and
\(8\cdot55^{16}<6\cdot10^{28}\). Finally,
\[
 102\eta>(3.7/4-1/4)Y^{-1.783}
 >\frac{27}{40\cdot13\cdot10^{41}},
\]
since \(Y^{1.783}<13\cdot10^{41}\). This proves the claim.
Both power comparisons follow by raising to the 1000th power.
