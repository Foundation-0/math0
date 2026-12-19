# Later runs of divisors

Under \(M(m,k)\mid M(n,k)\), every \(m+i\) divides \(M(n,k)\).
Conversely a run of \(k\) divisors gives that one direction of divisibility.
Also, with \(P,C,K\) defined in the [ratio argument](../forms/README.md),
\[
 \left(\frac{m+1}{n+k}\right)^k\le
 \frac{P(m)}{P(n)}\le\frac{C(m)}{C(n)}\le K/k\le 4^k.
\]
The last step follows from the [elementary induction](../uniform/obstruction.md#elementary-preliminaries).
Thus checking through \(m=4(n+B)\) suffices for lengths at most \(B\).

[chains.cpp](chains.cpp) computes, for a fixed start \(n\), the minimum length at
which \(z\) divides the LCM. For \(z=1\) allow zero, and for \(z>1\) use
\[
 w_n(z)=\max_{p^e\parallel z} (p^e-(n\bmod p^e)).
\]
Indeed the first strictly later multiple of \(p^e\) is at that offset. Factoring
out one maximal prime power at a time permits a forward array recurrence.
The test at length \(i\) is \(\max_{j\le i} w_n(m+j)\le i\). The maximum
never decreases, so it is safe to stop when it exceeds \(\min(B,m-n)\).
This finds every qualifying run without generating divisors past the proven bound.
The [run log](chains.log) for \(0\le n\le32768,\ 1\le k\le128\)
has no nonempty length row. Of 516,151,450 possible first divisors at
some allowed length, none began a disjoint run as long as that length.

## Combining the two one-sided searches

**Corollary.** For every \(k\ge1,\ n\ge0,\ m\ge n+k\),
\[
   (m\le10^{10}\text{ or } n\le3\,500\,000\,000)
    \quad\Longrightarrow\quad M(m,k)\nmid M(n,k).
\]
Here we use the [segmented sieve](../crt/README.md), the
[divisibility mode of the ratio search](../forms/divides.log) and two
explicit theorems about primes. Lengths one and two follow from strict
increase of the LCM. For \(3\le k\le7\) in either indicated range,
\(2n+k+1<2^{64}\), so the divisibility mode suffices.
For \(k\ge8,\ m\le10^{10}\) the sieve suffices.

Suppose now \(k\ge8,\ m>10^{10}\) and the divisibility holds.
There can be no prime in the later block, since it would be larger than
every earlier entry. Thus \(k<m/16597\) by
[Schoenfeld, Theorem 12](https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1976_v030_n134/2005976.pdf#page=19).
The Rosser–Schoenfeld bound
\(\log K=\psi(k)\le26k/25\) is stated in
[Lemma 5 of this explicit estimates paper](https://link.springer.com/article/10.1007/s40993-023-00476-4).
Therefore \(m+1\le\exp(26/25)(n+k)<(17/6)(n+k)\).
Indeed \(e\le163/60+7/(6\cdot720)<2719/1000\) by bounding the tail
from \(1/6!\) by a geometric series, and \(\exp(1/25)<25/24\).
We conclude
\[
 n>\left(\frac6{17}-\frac1{16597}\right)m>\frac7{20}m>3\,500\,000\,000.
\]
Only this extension from bounded \(m\) to bounded \(n\) uses these two external estimates.
