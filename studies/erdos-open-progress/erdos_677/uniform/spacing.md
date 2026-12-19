# A gap between three possible collisions of the same ratio

For fixed \(k\ge8\) this argument applies to every product equation
\[
  vF(y)=uF(x),\qquad F(z)=\prod_{i=1}^k(z+2i-k-1),
  \qquad y>x\ge 2k
\]
in integers with \(u>v>0\) coprime and \(u\mid \operatorname{lcm}(1,\ldots,k)/k\).
This includes the case where the later LCM divides the earlier one. Put
\(g=\gcd(k,2)\), \(l=k/g\). For **three** solutions with the same ratio and
\(X=x_1<x_2<x_3\), we have
\[
 \boxed{\displaystyle
 \frac{x_3}{x_1}>\frac{(X/k)^{1/(2l)}}{128 k^3}.}
\]
In particular, any one ratio contributes at most two earlier centers in
\([L,L(L/k)^{1/(2l)}/(128k^3)]\) for \(L\ge2k\). This is a restriction on
spacing. It provides no upper bound for the first solution.

## Determinants

Set \(\alpha=(u/v)^{1/k}\), \(c=k^2-1\), \(\delta=c(\alpha-1/\alpha)/6\).
We have \(1<\alpha\le4\) by the elementary LCM estimate in [obstruction.md](obstruction.md).
The weighted average estimate [proved here](../local/README.md#bounding-and-enumerating-the-remaining-lattice-points) gives
\[
 \delta\le e_i=x_i(\alpha x_i-y_i)\le \delta(1+4 k^2/X^2).
\]
It uses only the product equation. The slopes \(y_i/x_i\) are strictly increasing.
Indeed for fixed \(r>1\), \(F(rx)/F(x)\) strictly decreases in \(x\) since its square
is a product of \(1+(r^2-1)x^2/(x^2-h^2)\) over the offsets \(h=2i-k-1\).
The ratio increases strictly with \(r\).

Write \(D_{ij}=x_i y_j-y_i x_j\), a positive integer for \(i<j\). If
\(t=x_j/x_i\) then \(D_{ij}=t e_i-e_j/t\). Hence the ideal value
\(D^*_{ij}=\delta(t-1/t)\) and the actual value are both bounded by \(2\delta t\), with
\[
 |D_{ij}-D^*_{ij}|\le (2\delta t)\,4k^2/X^2.
\]
Use \((a,b,d)=(D_{12},D_{23},D_{13})\), and form
\[
 A=(d^2-a^2-b^2)^2-4a^2 b^2,\qquad B=a^2 b^2 d^2.
\]
The ideal values satisfy \(\delta^2 A^*=B^*\), by substitution using
\(x_3/x_1=(x_2/x_1)(x_3/x_2)\). More explicitly,
\((d^*)^2-(a^*)^2-(b^*)^2=a^*b^*(R+1/R)\) with \(R=x_3/x_1\).

In the expanded quartic \(A\) the absolute coefficients sum to nine.
Each monomial of degree four is bounded by \((2\delta)^4 R^4\), and the
degree-six monomial \(B\) by \((2\delta)^6 R^4\), since the three ratios
appearing in the determinants multiply to \(R^2\). Telescoping the products
one factor at a time gives
\[
 |\delta^2 A-B|\le (9\cdot4/4+6)(2\delta)^6 R^4\cdot4k^2/X^2
 \le60(2k^2)^6 R^4 k^2/X^2. \tag{1}
\]

## Algebraic lower bound

Write \(U=u^{2/g}, V=v^{2/g}\), so \((\alpha^2)^l=U/V\).
The number \(\alpha^2\) is irrational. Otherwise for a prime dividing \(u\)
we would have \(k\mid 2v_p(u)\), against \(0<2v_p(u)\le 2\lfloor\log_2 k\rfloor<k\).
The number \(\alpha^2+\alpha^{-2}\) is also irrational. If rational, the irrational
\(\alpha^2\) would have quadratic conjugate \(\alpha^{-2}\), yet these two numbers
have different rational \(l\)-th powers.

For \(\zeta^l=1\) let
\[
 \lambda_\zeta=\frac{c^2}{36}(\zeta\alpha^2+\zeta^{-1}\alpha^{-2}-2).
\]
None is rational, since nonreal \(\zeta\) give nonreal values and real \(\zeta\)
were addressed above. All are bounded in modulus by \(k^4\) and
\(\lambda_1=\delta^2\). Let \(P_0=2,P_1=z,P_{i+1}=zP_i-P_{i-1}\).
The polynomial
\[
 UV c^{2l}\left(P_l(2+36T/c^2)-U/V-V/U\right)
\]
has integral coefficients, leading coefficient \(UV36^l\) and roots
\(\lambda_\zeta\), using \(P_l(z+z^{-1})=z^l+z^{-l}\). These roots are
distinct since two distinct inputs of modulus \(\alpha^2>1\) cannot be reciprocals.
Homogenization at \((B,A)\) gives a nonzero integer even when \(A=0\), since \(B>0\).

Thus \(1\le UV36^l\prod_\zeta|\lambda_\zeta A-B|\). Bound one factor by (1) and
the others by \(9 k^4(2k^2)^4 R^4+(2k^2)^6 R^4\le 4(2k^2)^6 R^4\).
As \(UV\le4^{4l}\), this yields
\[
 X^2\le k^2 (256\cdot36\cdot60\cdot64\,k^{12}R^4)^l
 < k^2 (128^4 k^{12}R^4)^l.
\]
Rearrangement gives the claimed spacing.
