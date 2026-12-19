# Univariate certificates

Coefficient arrays run from the constant to the leading term. The empty array denotes zero. Each of the 440 records contains nonzero integer `f` and `g`, their positive-leading primitive `gcd`, the resultant `res`, the reversed resultant `swap`, the unnormalized `bezout_det`, and cofactors `u` and `v`.

## Two matrices and a remainder sequence

Let $m=\deg f$, $n=\deg g$, $p=\max(m,n)$ and $R=\operatorname{Res}(f,g)$. The Sylvester matrix has $n$ descending shifts of $f$ followed by $m$ descending shifts of $g$, with the highest power in the first column. Its determinant is $R$. The generator pivots on nonzero entries and checks every Bareiss division.

The Bézout matrix uses increasing powers in both variables,

$$
\sum_{i,j=0}^{p-1}B_{ij}x^iy^j = \frac{f(x)g(y)-g(x)f(y)}{x-y}.
$$

Keeping the sign and leading coefficient is essential. With $s=(-1)^{p(p-1)/2}$,

$$
\det B =
\begin{cases}
s a_m^{m-n} R & m\ge n,\\
s (-1)^p b_n^{n-m} \operatorname{Res}(g,f) & m<n.
\end{cases}
$$

For $m\ge n$, evaluate both variables at the distinct roots of $f$ in a splitting field. Multiplying $B$ by the Vandermonde matrix on the left and its transpose on the right gives a diagonal matrix with entries $f'(r)g(r)$. Dividing out the squared Vandermonde determinant yields the first formula. Polynomial identity extends it to repeated roots. Swapping $f,g$ negates $B$. The generator expands monomial differences by geometric sums and uses the Faddeev–LeVerrier trace recurrence. The verifier uses synthetic division in $x$ and rational elimination for both determinants.

The verifier additionally computes a primitive pseudo-remainder sequence in integers. For $m\ge n>0$, write $b=\operatorname{lc}(g)$. After $k$ leading cancellations, $b^k f\equiv c h\pmod g$ with $c>0$ the content and $h$ primitive of degree $r<n$. Evaluating at the roots of $g$ gives

$$
b^{kn} R = (-1)^{mn} b^{m-r} c^n \operatorname{Res}(g,h).
$$

Each division must be exact. A zero pseudo-remainder gives $R=0$ and the primitive part of $g$ as gcd. A nonzero constant $g$ gives $g^m$ and gcd 1. Every record checks the equivalence between vanishing and positive gcd degree and checks $\operatorname{Res}(g,f)=(-1)^{mn}R$.

## Cofactors and products

For the 370 coprime pairs, rational extended Euclid gives $u f+v g=R$ with $\deg u<n$, $\deg v<m$. The verifier multiplies out all coefficients. Integrality follows from the adjugate of the Sylvester matrix. Its last row gives an integral combination of shifted input polynomials with constant value $R$, and the degree bounds give uniqueness. Singular records store empty cofactors. The certificate domain requires $m+n>0$ so that the constant column exists. For two nonzero constants the standalone `resultant` returns the empty determinant 1. Rational cofactors always exist in this case, for example $u=1/f$, $v=0$. Integer cofactors then exist exactly when the two constants are relatively prime in $\mathbb Z$.

The 165 `multiplicative` records add `factor` $h$, `factor_res` and `product_res`. The verifier recomputes both additional resultants and checks $\operatorname{Res}(fh,g)=R\operatorname{Res}(h,g)$ even when one factor vanishes at a root of $g$.

For general rational inputs, `uni_generate.rational_certificate(f, g)` returns the resultant and both cofactors. If $A f$ and $B g$ have integral coefficients, their resultant is $A^n B^m R$. Multiplying the integral cofactors by $A$ and $B$ respectively and dividing by the same scale recovers the rational identity. The checker evaluates rational Sylvester determinants directly. The extra tests cover 80 rational pairs and all 6,400 ordered pairs of nonzero polynomials of degree at most three with coefficients in $\lbrace -1,0,1\rbrace$.

## Discriminants and binary64

The 270 `discriminant` and five `binary64` records use $g=f'$ and add `delta`. The verifier checks $a_m\Delta=(-1)^{m(m-1)/2}R$ and the repeated-factor condition. Of 275 discriminants, 45 vanish. Additional checks use the quadratic and cubic formulas, including 36 depressed cubics, and $27\Delta=4I^3-J^2$ for quartics. For $ax^4+bx^3+cx^2+dx+e$, $I=12ae-3bd+c^2$ and $J=72ace+9bcd-27ad^2-27b^2e-2c^3$. The quintics include repeated rational roots and a repeated irreducible quadratic.

The drift records store `float_det_hex` for the raw determinant and a `drift` class. The specified binary64 calculation uses Gaussian elimination with partial row pivoting, takes the first largest-magnitude candidate on ties and multiplies pivots in order with swap signs. Division, multiplication and subtraction round separately. Every matrix entry is exactly representable. The verifier replays those operations on exact rational values rounded to binary64 after each operation and compares the hexadecimal result. Other floating algorithms can give different answers.

Write $P_k=(kx-k+1)((k+1)x-k)$. Its two roots differ by $1/(k(k+1))$.

| Record | Polynomial | Exact discriminant | Binary64 discriminant |
| --- | --- | --- | --- |
| `near-quadratic` | $P_{6486}$ | 1 | zero |
| `near-cubic` | $P_{5024}(x-2)$ | positive | negative |
| `near-quartic` | $P_{5099}(x^2-3)$ | positive | negative |
| `double-root` | $(101x-7)^2$ | zero | positive |
| `wilkinson-16` | $\prod_{j=1}^{16}(x-j)$ | positive | negative |

For the Wilkinson example the verifier also evaluates the polynomial at all 16 roots and checks the discriminant against their squared difference product.
