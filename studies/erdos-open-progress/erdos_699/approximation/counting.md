# How many cubic rows could still fail?

This is an unconditional upper bound using [the approximation](README.md). It counts rows admitting at least one bad column. It also applies if “bad” is relaxed to satisfaction of all the initial active prime-power restrictions, since the derivations and cubic searches only need those restrictions. Indeed those restrictions imply the transfer of the odd part to \(\binom j3\) directly. Every active \(p^a\parallel n-t\) divides a term of \(j(j-1)(j-2)\), before canceling the possible 3.

**Proposition.** For \(N\ge1\), at most \(233 N^{1/5}\) rows through \(N\) can be bad at \(i=3\).

Fix \(h\) and put \(H=2^h\). We need only \(h\ge63\). At most \(H^{1/4}\) rows have \(u\le H^{1/4}\). On the rest, (1) and the upper bound on \(K^2(K-1)\) give
\[
 r^2s \le \frac{\lambda^3g^4}{16}\frac{H}{u^3}
                \left(\frac{n}{n-1}\right)^3
       < 8 H^{1/4}.
\]
Here \(\lambda^3g^4\le81\) and \(81(8/7)^3<128\). There are fewer than \(16 H^{1/4}\) choices of the positive pair \((r,s)\) since \(\sum_{r\ge1}r^{-2}<2\).

For fixed \(h,g,r,s\), apply (3) with \(E=e\), so \(Q=v\) and \(X\) is fixed. Every candidate gives a reduced rational \(B/v\) strictly below \(X\) and within \(6/v^3\). If two distinct rows give denominators \(v_1<v_2\), the separation of the fractions gives
\[
 \frac1{v_1v_2}\le\left|\frac{B_1}{v_1}-\frac{B_2}{v_2}\right|<\frac6{v_1^3}.
\]
Thus \(v_2>v_1^2/6>H^{1/2}/54>H^{1/3}\) since \(h\ge63\). This contradicts \(v_2\le u_2<H^{1/3}\). There are only two choices of \(g\), so at most \(33 H^{1/4}\) rows at this valuation.

For \(H\le N^{4/5}\), summation over powers of two costs less than \(33 N^{1/5}/(1-2^{-1/4})<231N^{1/5}\). Above that point, use at most \(N/H\) choices of \(u\) per valuation, giving less than \(2 N^{1/5}\) further rows. This proves the proposition.

For comparison, counting the rows allowed by \(3u^4<n\) alone by the same splitting method gives order \(N^{1/4}\) as an upper bound. The saving here is due to rational separation at a fixed valuation. It does not imply finiteness.
