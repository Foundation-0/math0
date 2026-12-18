# A cubic approximation and its consequences

Use [the cubic reduction](../frontier/README.md), with \(r\) retaining all powers of 2. The grouping behind (1) there is related to [Plasma's integer factorization](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_abc_factorization). No conditional conjecture is needed here.

**Consequences for a bad cubic triple.**

* If \(h=v_2(n)\le3602\), then \(4096u^4<n\), with \(u=n/2^h\). In particular \(h\ge63\) for every bad cubic triple.
* For any \(N\ge1\), at most \(233 N^{1/5}\) rows \(n\le N\) can be bad at index three. The [counting proof](counting.md) allows several columns per row.
* Fix any positive integer \(D_0\). There are only finitely many bad cubic triples with \(r^2s\) equal to \(D_0\) times an integer cube. Consequently as bad cubic rows tend to infinity, \(u=o(n^{1/4})\) and the largest prime divisor of \(rs\) tends to infinity. This finiteness result is ineffective.

## The approximation

The two identities of the reduction and \(AB=M\) give
\[
  sB^3+\lambda B=rv^2 M,\qquad M=2^{h-1}gv-1.
\]
Since \(K\le n^2/(4(n-1))<M\) for \(n\ge8\), we have \(rv^2<\lambda B\). Write \(h=3e+d\), \(0\le d\le2\). For any integer \(0\le E\le e\), put
\[
  X=2^E\sqrt[3]{2^d r g/(2s)},\qquad Q=2^{e-E}v .
\]
Then
\[
 X^3-(B/Q)^3=\frac{\lambda B+rv^2}{sQ^3},
 \qquad
 0<X-B/Q<\frac{2\lambda}{3s B Q}
 <\frac{6}{rs v^2 Q}.                                      \tag{3}
\]
The first inequality uses the three terms of the difference-of-cubes quotient, each at least \((B/Q)^2\). Since \(B\mid M\), it is odd and coprime to \(v\), so the fraction is reduced.

The target \(X\) cannot be rational. Take \(E=0\) and let \(b\) be its reduced denominator if rational. Then \(b^3\mid 2s\), so \(b\le s\). Rational separation and (3) give \(B<2\lambda b/(3s)\le2\). Thus \(B=1\), and \(rv^2<\lambda\le3\) implies \(r\le2\). Even \(r\) requires \(4\mid r\), so \(r=1\) and \(8\mid s\) by (1). This gives \(2b\le s\) and \(B<1\), a contradiction.

## A finite exclusion far beyond the complete row range

Suppose \(n/u^4\le4096\). The [finite theorem](../frontier/README.md) allows us to assume \(n>10^{24}, h\ge61\). From (1) there,
\[
 r^2s=\lambda^3 K^2(K-1)/(v^4 M^2)
 \le\frac{\lambda^3 g^4 n}{16u^4}\left(\frac n{n-1}\right)^3.
\]
It follows that \(r^2s\le256\lambda^3g^4\). Indeed the correction above the integer bound is less than \(20736\cdot 7/(n-1)<1\). Also \(4\mid r\) or \(8\mid s\), with \(4\mid r\) required whenever \(r\) is even. This follows because \(r\) has the parity of \(j\). If \(g=3\), then \(9\mid r\) or \(3\mid s\). If \(\lambda=3\), then \(3\nmid rs\) because \(\lambda K\) and \(\lambda(K-1)\) are both units at 3.

In a band \(E\le e\le E+T\), the bounds \(3u^3<2^h\le4096u^3\) imply
\[
  v\ge 2^{E-4}/g,\qquad Q\le Q_0=\left\lfloor 2^{E+2T+1}/g\right\rfloor,\qquad
 0<X-B/Q<\eta=\frac{6\cdot4096g^3}{rs\,2^{3E}}.
\]
The following two calculations cover **every** \(20\le e\le1200\), including all three choices of \(d\), using consecutive bands starting at 20. Both enumerate all allowed \(g,\lambda,r,s\).

1. [farey.cpp](farey.cpp) uses \(T=\lfloor(E-20)/7\rfloor\), clipped to the final band. It even permits \(r\equiv2\bmod4\) when \(8\mid s\). For rational \(X=m/b\), the difference from any strictly smaller rational with denominator at most \(Q_0\) is at least \(1/(bQ_0)>\eta\), checked by cross multiplication. Otherwise the verifier produces two positive-denominator fractions \(a/b,c/d'\) and checks
\[
 bc-ad'=1,\quad b+d'>Q_0,\quad
 a/b+\eta<X\le c/d'.
\]
The comparisons with \(X\) are checked by cubing, independently of the rounded value used to find the fractions. Any \(B/Q\) in the open interval would have \(bB-aQ\ge1\), \(cQ-d'B\ge1\). Multiplying by \(d'\) and \(b\) and adding yields \(Q\ge b+d'\), impossible. [The log](farey.log) records 8,568 rational cases and 406,224 irrational cases over 42 bands.
2. [convergents.cpp](convergents.cpp) uses \(T=\lfloor(E-20)/6\rfloor\), clipped similarly, and \(H=2^{3E+8}, N=\lfloor HX\rfloor\) by integer cube root. It checks \(2Q_0^2(\eta+1/H)<1\). By Legendre's continued-fraction criterion a prospective \(B/Q\) must be a convergent of \(N/H\), including the exact rational if equal. The Euclidean recurrence starts with denominators 0 and 1 and absolute linear errors \(H,N\), and tests all convergents through denominator \(Q_0\) with \(|NQ-HB|\le Q(H\eta+1)\). From \(e-E=v_2(Q)\) and \(v=\operatorname{odd}(Q)\) it recovers the parameters without enumeration. [The log](cf.log) gives 318,237 parameter tests across 37 bands, 6,216 close fractions, none with eligible parameters. The first calculation alone suffices and avoids invoking the continued-fraction criterion.

Thus for \(61\le h\le3602\) a bad row requires \(2^h>4096u^3\). For \(h\le62\) this would give \(4096\cdot10^{72}<4096n^3<2^{4h}\le2^{248}\), false. Run `bash replay.sh` here for both C++ checks with three optimization levels.

## Finiteness for fixed cube classes

Consider an infinite family with \(r^2s=D_0 z^3\) for fixed \(D_0\) and integral \(z\). There must be unbounded rows, hence unbounded \(e\). We have \(\gcd(r,s)=1\) since the two integers on the left of (1) are coprime by the reduced denominator convention. Thus all primes outside \(D_0\) occur in both parameters only to exponents divisible by three, allowing zero exponents. Pass to a subsequence with
\[
 g,\lambda,d\ \text{fixed},\qquad r=r_0 a^3,\quad s=s_0 b^3,
\]
where \(r_0,s_0\) are fixed positive integers. This uses only the finitely many choices of exponents modulo three at primes of \(D_0\). The same reasoning works if the prime support of \(rs\) lies in a fixed finite set.

Set \(\xi=(2^d r_0 g/(2s_0))^{1/3},\ P=bB,\ q=a2^e v\). The exact equation gives
\[
 0<\xi^3-(P/q)^3
 =\frac{\lambda B+rv^2}{s_0 q^3}
 <\frac{2\lambda \xi}{b s_0 q^2}.
\]
Thus \(0<\xi-P/q\le C/q^2\) for fixed \(C\). The reduced fractions \(P'/q'\) are infinitely many because of strict positivity and \(q\to\infty\). For the 2-adic absolute value, reduction cannot increase \(|q|_2q^2\), since dividing by a common divisor \(f\) introduces the factor \(2^{v_2(f)}/f^2\le1\). Consequently
\[
  |P'q'|_2(q')^2\,|\xi-P'/q'|\le C2^{-e}.
\]
Now \(v\le u<2^{e+1}\), \(n<2^{4e+3}\), and \(a^3\le r<3n\). Hence \(q'\le q\le C'2^{4e}\), so the right side is eventually below \((q')^{-1/5}\). This contradicts [Ridout's theorem, as stated in Adamczewski and Bell, Theorem 4.7](https://adamczewski.perso.math.cnrs.fr/Chapter25.pdf#page=14), with the single prime 2. For rational \(\xi\), ordinary rational separation already suffices.

If \(n/u^4\) stayed bounded on an unbounded subsequence, the displayed upper bound for \(r^2s\) would leave only finitely many values, which was just ruled out. The prime-support conclusion follows by the same finite choice of \(r_0,s_0\). The argument supplies no effective bound on the varying cube classes or any uniform upper bound on \(h\).
