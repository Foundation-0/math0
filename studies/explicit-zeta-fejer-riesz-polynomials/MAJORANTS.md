# One-sided approximation on the circle

For every degree cap \(10\le N\le60\), [the certificates](results/majorants.json) give rational cosine polynomials \(L\le f\le U\). Write \(x=\cos\theta\), \(z=e^{i\theta}\), and normalize integration by \(d\theta/(2\pi)\). Thus the integral of a polynomial is its constant coefficient. The **error** is the integral of the nonnegative difference from the target. The **gap** is the excess of that error over the best possible error, allowing all real trigonometric polynomials of degree at most \(N\). Reflection in \(\theta\) and averaging preserve feasibility and the integral, so it suffices to consider cosines.

| Target on \([-\pi,\pi]\) | One-sided errors | Certified gap on each side |
|---|---|---|
| Closed semicircle, \(\alpha=\pi/2\) | Both \(1/(2\lfloor N/2\rfloor+2)+\epsilon_N\) | \(0<\epsilon_N<2^{-190}\) |
| Poisson kernel, \(r=1/2\) | Upper \(2/(2^{N+1}-1)\), lower \(2/(2^{N+1}+1)\) | Zero |
| \(e^{-\lvert\theta\rvert}\), repeated periodically | Rational enclosures of width \(2^{-268}\) | Less than \(2^{-87}\) |

[The generator](majorants.py) uses integer elimination and fixed-point searches. [The independent verifier](verify_majorants.py) uses polynomial identities or directed rational enclosures. Its proof obligations are detailed below. The comparisons here carry no claim to a new best literature constant.

## Semicircle

For \(m=\lfloor N/2\rfloor+1\), the grid \(-\pi/2+j\pi/m\), \(0\le j<2m\), integrates every allowed polynomial exactly, by the geometric sum. A majorant is at least one at \(m+1\) points and at least zero elsewhere. By continuity a minorant is nonpositive at both endpoints, leaving at most \(m-1\) points with positive values. Both errors are therefore at least \(1/(2m)\).

**Attainment over the reals.** The positive abscissas \(r_j=\sin(j\pi/m)\), \(1\le j\le\lfloor m/2\rfloor\), have multiplicities \(e_j=2\) except that \(r_j=1\) has multiplicity one. Put \(F(x)=\prod_j(1+x/r_j)^{e_j}\). Interpolate \(1/F\) at zero once and at the \(r_j\) with multiplicities \(e_j\), obtaining \(G\) of degree at most \(m-1\). On \([0,1]\) the derivatives of \(1/F\) alternate signs by the product rule. Its Hermite remainder has sign at most zero, since \(x\prod_j(x-r_j)^{e_j}\) has sign \((-1)^{m-1}\) away from the nodes. Thus \(FG\ge1\) there. On \([-1,0]\), each Newton interpolation term for \(G\) is nonnegative, since the divided difference and product of linear factors have matching signs. Also \(F\ge0\). This gives a majorant of degree at most \(2m-2\) with exact contact on the grid. Reflection gives the minorant \(1-F(-x)G(-x)\).

**OBSTRUCTION for rational coefficients.** Equality forces the majorant to take values one and zero at two conjugate abscissas \(r,-r\). For even \(m\), take \(r=\cos(\pi/m)\), and for odd \(m\), take \(r=\sin(\pi/m)\). In the field of \(4m\)-th roots of unity, raising a primitive root to the power \(m-1\) for even \(m\), or \(2m-1\) for odd \(m\), induces the required [cyclotomic automorphism](https://www.math.columbia.edu/~khovanov/ma2_fall/files/cyclotomic.pdf). The verifier checks coprimality and the angle congruence. A rational polynomial cannot have those two values. The same obstruction applies to minorants by reflection.

**Rational squares.** Each record in `arcs` serves both caps \(2m-2,2m-1\) in range. The list `cos` divided by `den` represents \(U\), and \(L(x)=1-U(-x)\). Read \(\phi,g\) as integer polynomials in ascending power order, \(A=2^{120}\), \(b=1\) for even \(m\) and zero otherwise, \(B(x)=(1+x)^b\phi(x)^2\). The verifier expands the cosine list by the Chebyshev recurrence and checks both identities
\[
 dA^4 U(-t)=B(-t)g(-t),\qquad
 dA^4(U(t)-1)=B(-t)\big(dB(t)-g(-t)\big).
\]
Both multipliers of \(B(-t)\) have nonnegative coefficients. For \(0\le t\le1\), set \(t=|1+w|^2/4\) with \(|w|=1\), so \(1-t=|1-w|^2/4\). Each term is then a positive rational weight times the squared modulus of
\[
 w^{\deg\phi}\phi\!\left(-\frac{2+w+w^{-1}}4\right)(1+w)^j(1-w)^b.
\]
This gives a rational Fejér–Riesz certificate separately on each half of the cosine interval. The stored reduced fraction `error` is \(U_0-1/2\).

The [Selberg construction in Montgomery, p. 273](https://www.nato-us.org/analysis2000/papers/montgomery.pdf#page=3), also given by [Vaaler's Theorem 19](https://doi.org/10.1090/S0273-0979-1985-15349-2) in the interval case, has error \(1/(N+1)\). The rational pairs have strictly smaller error than this general construction at all 26 even caps. For the 25 odd caps it already attains the real optimum. The semicircle calculation concerns a special interval within a studied class of [one-sided problems for intervals](https://www.sciencedirect.com/science/article/pii/S0001870814001467).

## Poisson kernel

Use the [mean-one normalization](https://dlmf.nist.gov/1.15#E13), so \(P=3/(5-4x)\). Let \(M=N+1\), \(q=2^M\) and \(s=1,-1\) for the two sides. Divide the common `cos` list by \((q-s)^2\) to obtain \(C_s\). Exact multiplication gives
\[
 s(5-4x)(C_s-P)=\frac{3q}{(q-s)^2}|1-sz^M|^2.
\]
The factor \(5-4x\) is strictly positive. The uniform grid of \(M\) solutions of \(z^M=s\) integrates polynomials of degree \(N\) exactly. Contact on this grid proves optimality on each side.

## Exponential on the principal interval

This target takes the principal value \(f(x)=\exp(-\arccos x)\). The separate problem obtained by **summing** all translates of an exponential is discussed in [Carneiro and Vaaler](https://arxiv.org/pdf/0809.4050). Only the principal interval is used here. A difference involving this target is transcendental, so the proof uses interpolation and exact rational intervals.

Every `exponential` record stores cosine coefficients, angles in units of \(\pi\), positive quadrature weights, and bounds with common denominator \(R=2^{268}\). The angle zero is implicit. The two upper problems use \(g=f\) and \(g(x)=1-f(-x)\) respectively, with polynomials \(U(x)\) and \(1-L(-x)\). Write \(m=\lceil N/2\rceil\), \(x_0=1\), \(x_j=\cos\theta_j\) at the other \(m\) angles. For even caps the search uses an equally spaced angular mesh. For odd caps it varies \(a\) in
\[
 \sin((m+1/2)\theta)+a\sin((m-1/2)\theta)=0
\]
to suppress the degree \(2m\) harmonic. The proof needs only the recorded angles and coefficients.

**Remainder.** Let \(H\) of degree at most \(2m\) interpolate \(g\) at the endpoint once and at each interior node twice. On the open interval, \(g^{(2m+1)}>0\). To check this for \(f\), let \(t=x/\sqrt{1-x^2}\) and express \(f^{(k)}=f(1+t^2)^{k/2}p_{k-1}(t)\). Starting at \(p_0=1\), differentiation gives
\[
 p_k=(1+kt)p_{k-1}+(1+t^2)p'_{k-1}.
\]
The verifier checks positive coefficients for \(p_{2m}(u)\), \(p_{2m}(-1-u)\), and \((1+u)^{2m}p_{2m}(-u/(1+u))\). These cover all real \(t\) for \(u\ge0\). The odd derivative for the second target follows by reflection. The Hermite remainder for \(g-H\) has the sign of \((x-1)\prod_{j>0}(x-x_j)^2\), hence \(H\ge g\). The endpoint has multiplicity one and only continuity is needed there.

**Rational perturbation.** Subtract \(2^{-88}\) from the submitted upper polynomial. The verifier bounds all value and interior angular derivative residuals by \(2^{-245}\). Since \(\sin\theta_j\ge2^{-16}\), the interior derivatives in \(x\) have residuals at most \(2^{-229}\). The difference from \(H\) has degree at most \(2m\). Put \(e_0=1\), \(e_j=2\) for \(j>0\), and
\[
 B_i(x)=\prod_{j\ne i}\left(\frac{x-x_j}{x_i-x_j}\right)^{e_j}.
\]
The verifier checks separations at least \(2^{-16}\) and absolute denominator products at least \(2^{-64}\). Hence \(|B_i|\le2^{124}\), \(|B_i'(x_i)|\le2^{22}\). For value and slope residuals \(r_i,s_i\), the difference equals
\[
 r_0B_0+\sum_{i=1}^m B_i\big[r_i+(x-x_i)(s_i-r_i B_i'(x_i))\big].
\]
Each bracket is bounded by \(2^{-221}\), giving total error below \(2^{-92}\). Restoring the rational constant secures the desired inequality everywhere.

**Dual bound.** For positive weights \(w_j\) let \(v_k=\sum w_j\cos(k\theta_j)\). Every competitor \(C\ge g\ge0\) has \(|C_k|\le2C_0\) for \(k>0\) by integration. Thus
\[
 C_0\ \ge\ \frac{\sum w_jg(x_j)}{v_0+2\sum_{k=1}^N|v_k|}\ \ge\ \frac{\texttt{bound}}R.
\]
The second inequality is checked with outward rounding, allowing all quadrature defects. The gap numerators are the differences between submitted upper means and these bounds. The mean of \(f\) is \((1-e^{-\pi})/\pi\), enclosed by `exp_mean_floor` and its successor divided by \(R\). Below are verified floors of \(10^{12}\) times each error. All 51 rows appear in `error_floor_12`.

| \(N\) | Upper | Lower |
|---:|---:|---:|
| 10 | 8793059931 | 4658412868 |
| 11 | 7156684376 | 3641710346 |
| 20 | 2422236432 | 1286668954 |
| 40 | 636168443 | 338177363 |
| 59 | 294500526 | 155245351 |
| 60 | 287458258 | 152830503 |

The interval denominator is \(2^{352}\). Machin's identity with 128 terms for each arctangent and the alternating remainder encloses \(\pi\). Degree 120 Taylor polynomials for sine, cosine and the decaying exponential on \([0,\pi]\) have error at most \(4^{121}/121!<2^{-352}\). All intermediate operations round outwards.

## Consequences and limits

**Cyclic large sieve.** For integer residues \(a\), suppose the frequencies \(a/244\) have pairwise circular separation at least \(61/244\). For \(S(t)=\sum_a b_a e^{2\pi i at/244}\) sum \(|S(t)|^2\) over any 123 consecutive integers. Translating the degree 60 semicircle majorant to the center and summing over the full period kills the cross terms by orthogonality. The result is at most \(244U_0\sum|b_a|^2\), with \(244U_0<125936/1000\). [Montgomery and Vaughan, Theorem 1, (1.4)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) gives \(123+4=127\), and the [sharpened general form, Theorem 17.5](https://kskedlaya.org/ant/chapter-17.html) gives 126. The extra finite grid assumption limits the comparison.

**Short interval.** With \(c=1000062\), sum \(\Lambda(c+t)\) for \(-122\le t\le121\), weighting by \(L\), the indicator, or \(U\), each at angle \(2\pi t/244\). The three sums have millionth floors \(102035771,110524614,113901194\). The weighted bounds give
\[
 102.035771\le\psi(1000123)-\psi(1000000)<113.901195.
\]
The verifier independently enumerates the prime powers. To enclose logs it reduces ratios to \([1,2]\) and sums \(2\sum_{k\,{\rm odd}<241}v^k/k\) with \(v=(r-1)/(r+1)\), bounding the tail by \(3\cdot3^{-241}\).

**Zero counting.** [Carneiro, Chandee and Milinovich, Theorem 2 and Lemma 8](https://arxiv.org/pdf/1309.1526) prove the RH leading constant \(1/4\) in the scale \(\log t/\log\log t\). Their test function \(\arctan(1/x)-x/(1+x^2)\) is odd on the line. Its one-sided entire approximants have error \(\pi/(2\Delta)\) and decay at infinity. A nonzero periodic polynomial lacks this decay and cannot be substituted into that explicit formula. The certificates imply no change to the RH constant.
