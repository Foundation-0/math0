# Covering all the other indices

**Claim.** For \(n\ge10^9\), no counterexample has \(i\ge120\). For \(10^9\le n\le10^{24}\) the same holds at \(i=7\) and \(9\le i\le119\). This section does not assume any of the reported problem-specific exclusion theorems.

## Weighted product

Write \(\binom ni=UV\), where \(U\) is supported on primes \(p<i\) and \(V\) on primes \(p\ge i\). Put
\[
 k=\lfloor 2i/3\rfloor,\qquad A=k(k+1)/2,\qquad m=3k-i+1,\qquad G=\prod_{t=1}^k t!.
\]
At a bad triple one has
\[
 V^m4^A G^3<n^{3A},\qquad
 U\le \prod_{p<i}P_p\le n^{\pi(i-1)},\qquad
 P_p=\max_{0\le r<i}p^{v_p(n-r)}.                          \tag{1}
\]
The [audit proof](audit/README.md) derives both inequalities, the first by multiplying triples of binomials with top indices \(j,n-j,i-1-n\). This is the [Van Doorn–Rocca weighted arrangement](https://erdosproblems.ai/wiki/library/factorials_binomials/van_doorn_rocca_2026_partial_progress_erdos_problem_699/proposition_4_2) with the factorials retained.

## The finite index calculation

For \(7\le i\le999\), the falling numerator divided by \(n^i\) exceeds \(1-i(i-1)/(2n)\) and hence \(1999/2000\). Its base-two logarithm exceeds \(-1/256\). Put \(s=\pi(i-1)\), \(L=\lfloor1024\log_2(10^9)\rfloor\) and \(F_j=\sum_{t=1}^j\lfloor1024\log_2 t\rfloor\). From (1),
\[
 \frac{\log U}{s\log n}>
 \frac{(mi-3A)L+C}{smL},\qquad
 C=2048 A+3\sum_{t=1}^k F_t-m(F_i+i+4).
\]
Indeed \(F_i+i\) bounds \(1024\log_2(i!)\) from above and \(\sum F_t\) bounds \(1024\log_2 G\) from below. The program checks \(C<0\), so substituting \(L\) into the denominator of the correction term only decreases the lower bound. [thresholds.py](thresholds.py) evaluates each floor using bit lengths of integer powers.

| \(i\) | Count | Minimum floor of 1000 times the lower bound | Usable \(\alpha\) with \(U>n^{\alpha s}\) |
|---|---:|---:|---:|
| 7,9 | 2 | 612 | 3/5 |
| 10–24 | 15 | 643 | 16/25 |
| 25–49 | 25 | 759 | 3/4 |
| 50–119 | 70 | 893 | 87/100 |
| 120–999 | 880 | 1027 | 1 |

The last group contradicts (1) for every \(n\ge10^9\). In the other groups the two largest \(P_p\) have product exceeding \(n^{2\alpha}\), by taking logarithms and comparing the mean of the top two with the overall mean.

[cover.py](cover.py) intersects \(10^9\le n\le10^{24}\) with \(2^L\le n<2^{L+1}\) for \(29\le L\le79\), using \(L\) here as a band index. For each pair \(p<q\) below the group endpoint \(H\), it takes all positive powers \(P\) of \(p\) below the upper endpoint and the least positive power \(Q\) of \(q\) with \(PQ\ge2^{\lfloor2\alpha L\rfloor}\). If \(P=P_p\) and this pair is the top two, then \(Q\mid P_q\). The threshold is at least the band's upper endpoint. The offsets \(r,s'\) where these powers divide \(n-r,n-s'\) therefore differ. For every difference \(\delta=s'-r\), \(0<|\delta|<H\), the unique possible \(n-r\) is the least nonnegative residue of \(\delta P(P^{-1}\bmod Q)\) modulo \(PQ\), since \(0<n-r<PQ\). Both signs and all compatible offsets are included.

For each enumerated row, the verifier upper-bounds each \(P_p\) using all \(H\) numerator terms. It computes the highest power \(x\) with \(n\bmod x<H\), exactly the criterion that a multiple occurs. For every possible prefix of the prime list beginning with the shortest required prefix, the product of those upper bounds is less than \(n^{\alpha\,(\text{prefix length})}\). All comparisons use integer powers. The four candidate counts were 474, 1492, 33, 0 and no rows survived. The [independent calculation](audit/README.md) uses different rounding, CRT enumeration and row checks. Run `bash replay.sh` and `bash audit/replay.sh`. See [results](regular.log) and [parity](parity.log).

## All \(i\ge1000\)

Use only [Dusart, Proposition 6.8 and Theorem 6.9](https://arxiv.org/pdf/1002.0442), beyond the elementary inequalities above. We write natural logarithms. Let \(x=n-i+1/2>5\cdot10^8\). If \(n/i\le10000\), then \(\log x>20\) and
\[
 x+x/(25\log^2 x)<n-i+1/2+n/10000\le n+1/2.
\]
Dusart gives a prime between \(x\) and that upper limit. This is a terminal prime, proving the claim.

Otherwise let \(z=\log(n/i)>9\), \(\theta=3A/(mi)\). Since \(m\ge i-1,\ k\le 2i/3\), we have \(\theta<669/1000\). Integration of \(\log x\) gives
\[
 \log(i!)\le i\log i-i+1+\log i,\qquad
 \log(t!)\ge t\log t-t+1 .
\]
Summing the second inequality and using \(\sum_{t=1}^k t\log t\ge\int_1^k x\log x\,dx\) gives
\[
 \log G\ge (k^2/2)\log k-3k^2/4+k/2+1/4
 \ge A\left(\log k-3/2-\frac{\log k}{k+1}\right).
\]
Use \(\binom ni\ge (n-i)^i/i!\) in (1). It follows that
\[
 \frac{\log U}{i}>
 (1-\theta)z+1-\frac{1+\log i}{i}+\log(1-i/n)
 +\theta\left(\log(k/i)-\frac32-\frac{\log k}{k+1}+\frac{\log4}{3}\right).
\]
Here \((1+\log i)/i<8/1000\), \(\log(1-i/n)>-1/1000\), \(\log(k/i)>-41/100\), and \(\log4>138/100\). Also \(\log k/(k+1)<1/100\) for \(k\ge666\), by monotonicity and \(\log 666< 33/5\). Thus the parenthesis exceeds \(-146/100\), and the constant terms together exceed \(1-9/1000-(669/1000)(146/100)>0\). Consequently \(\log U/i>(331/1000)z\).

Dusart gives \(\pi(i)\le (i/\log i)(1+1.2762/\log i)\). Since \(\log i>69/10\), (1) yields
\[
 \frac{\log U}{i}\le \frac{\pi(i)\log n}{i}
 <\frac{126}{100}+\frac{183}{1000}z,
\]
a contradiction for \(z>9\). [constants.py](constants.py) verifies the numerical comparisons by rational arithmetic. For positive arguments the exponential series through degree 100 is bounded above by adding the degree 101 term times \(1/(1-x/102)\).
