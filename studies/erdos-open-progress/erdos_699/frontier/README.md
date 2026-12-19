# A finite cubic theorem

For \(i=3\) the required prime exists whenever \(n\le10^{24}\) **or** \(v_2(n)\le60\). This second bound has no row cutoff. The [approximation argument](../approximation/README.md) improves the valuation exclusion to \(v_2(n)\le62\).

The [Plasma cutoff note](https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/cutoff_and_cubic) and its [follow-up](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_followup) are the starting point. Here the odd-part bound follows directly by factoring a rational quantity. The search needs factor hints only for \(n-1\).

## Necessary arithmetic

Suppose \(4\le j\le n/2\) and no odd prime is common. Write \(c=n-j\). For each full odd prime power \(p^a\parallel n-t\), \(t=0,1,2\), other than \(p^a=3\), the numerator of \(\binom n3\) supplies \(p\) after division by 6. The vanishing of the corresponding valuation of \(\binom nj\) requires \(j\bmod p^a\le t\) by Legendre's formula. Then \(c\bmod p^a=t-(j\bmod p^a)\). At \(t=2\) these residue restrictions hold even for the inactive single 3.

If \(2j=n\), some active odd power divides \(n-1\) since \(n-1\) is odd and at least 7. Its prime \(p\) gives \(j\bmod p=(p+1)/2>1\), impossible. If \(n\) is odd, the restriction at 0 forces \(n\mid j\) unless \(3\parallel n\), in which case \(j=n/3\). Then any prime \(p\mid n-2\) is at least 5 and divides one of \(-2,1,4\) by reducing \(3j=n\), also impossible. If \(n\equiv2\bmod4\), the odd part \(n/2\) forces the central column unless \(3\parallel n\). In that case the only other choices are \(j=n/6,n/3\). With \(aj=n\), \(a=6,3\) respectively, every full prime power of \(n-1\) is active and must divide \(-1\) or \(a-1\). Thus \(n-1\mid a-1\), impossible.

It remains to consider
\[
 n=2^h u,\qquad h\ge2,\quad u\ {\rm odd},\quad
 M=(n-2)/2,\quad K=\frac{jc}{n-1},\quad K-1=\frac{(j-1)(c-1)}{n-1}.
\]
Let \(\lambda\) be the positive denominator of \(K\) in lowest terms. Each active power at \(t=1\) divides \(j\) or \(c\), so \(\lambda=1\) or 3 and the latter requires \(3\parallel n-1\). Put \(g=3\) if \(3\parallel u\), and \(g=1\) otherwise. Then \(g\lambda\le3\), and \(v=u/g\) divides both \(j,c\).

Partition the full powers of \(M\) according to whether \(j\) is 1 modulo them. Let \(B\) be the product for label 1 and \(A=M/B\) the product for labels 0 and 2. Since each middle power divides both \(j-1,c-1\), and each other power divides \(j\) or \(c\), there are positive integers \(r,s\) with
\[
 \lambda K=A v^2r,\qquad \lambda(K-1)=B^2s.                 \tag{1}
\]
Here \(A,B,v,n-1\) are pairwise coprime. The elementary bounds are
\[
 8\mid r^2s,\qquad g^4\mid 27r^2s,\qquad
 \frac{u^4M^2}{27}\,8\ \le K^2(K-1).
\]
Indeed even \(j\) forces \(4\mid r\), and odd \(j\) gives \(8\mid s\) since \(j-1,c-1\) are even with sum 2 modulo 4. When \(g=3\), either \(3\mid j,c\), giving \(9\mid r\), or one of \(j,c\) is 1 modulo 3, giving \(3\mid s\). In particular \(r^2s\ge 8g^4/27\) when \(g=3\). When \(g=1\), use \(r^2s\ge8\) and \(\lambda^3\le27\). These yield the last inequality by (1).

Since \(jc\le n^2/4\) and \((j-1)(c-1)\le(n-2)^2/4\),
\[
 K^2(K-1)\le \frac{n^4 M^2}{16(n-1)^3},
 \qquad u^4\le\frac{27n^4}{128(n-1)^3}
 \le\frac{108}{343}n<\frac n3 .
\]
Thus **\(3u^3<2^h\)**. Finally the odd part of \(\binom n3\) is \(W=u(n-1)(n-2)/6\). The transfer lemma forces \(W\mid\binom j3\), equivalently
\[
 u(n-1)(n-2)\mid j(j-1)(j-2).                            \tag{2}
\]

## Exhaustion

For each \(h\) from 2 through 79, take every positive odd \(u\) satisfying \(3u^3<2^h\) with either \(h\le60\) or \(2^hu\le10^{24}\). This includes the harmless row 4, which has no eligible column. The largest valuation required for the bounded rows is 79. The two implementations both check the complete input stream, reconstruct all products and certify the primality of all factors. Each uses the deterministic bound of [Sorenson and Webster, Theorem 1.1](https://arxiv.org/pdf/1509.00864). Below \(3317044064679887385961981\), an odd composite cannot be a strong pseudoprime to all first 13 prime bases. The strict cutoff is enforced on every nonsmall factor. The factor hints are untrusted.

* [verify.cpp](verify.cpp) constructs the \(2^k\) CRT idempotents of the product of the \(k\) active powers of \(n-1\). For each power it adds either zero or the projector equal to one on that factor and zero elsewhere. It tests every lift through \(n/2\), then \(v\mid j\), then (2).
* [independent.py](independent.py) starts with \(j\equiv0\bmod v\) and lifts by each active power in descending prime order. Each new least residue is the old residue plus a nonnegative multiple of the old modulus, so values above \(n/2\) can be pruned permanently. It tests every remaining lift using exact binomial coefficients and \(W\).

Both checks allow \(j=n/2\). There were **2,195,781 rows**, **26,095,470 columns** after the \(n-1\) test alone, **7,482** after both residue restrictions, and **zero** after (2). No higher digit test was necessary. The independent outputs agree for every valuation, as checked by [run.sh](run.sh). See [C++ totals](verify.log), [Python totals](independent.log) and [hashes](parity.log).

Run `bash run.sh` here on Linux with GNU factor, g++ and GMP. It regenerates the hints if absent and compares all three isolated Python modes. The retained compressed input in `build/factors.gz` is optional. The verification shares data and the cited primality theorem, but no enumeration, arithmetic or checking code.
