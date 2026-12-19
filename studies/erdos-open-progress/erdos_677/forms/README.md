# Exact exclusion by integer linear forms

The earlier and later starts are \(n\ge0\) and \(m\ge n+k\).
Write \(x=2n+k+1,\ y=2m+k+1\). The claim from this folder is

\[
 M(n,k)\ne M(m,k) \quad\text{for } 8\le k\le22,\quad x\le2^{T_k}
\]
where [bounds](bounds) lists the exact \(T_k\). There is no upper cutoff on \(m\).
The separate divisibility calculation also excludes \(M(m,k)\mid M(n,k)\)
for \(3\le k\le12,\ x<2^{64}\). The direct divisibility search uses a possibly larger
set of ratios than the equality search at the same lengths.

## 1. Finite list of ratios

Put \(P(z)=\prod_{i=1}^k(z+i)\), \(C(z)=P(z)/M(z,k)\) and \(K=\operatorname{lcm}(1,\ldots,k)\).
At a prime power \(q=p^j\), the contribution to \(v_p(C(z))\) is
\[
 \max\{0,\lfloor(z+k)/q\rfloor-\lfloor z/q\rfloor-1\}.
\]
This follows by counting multiples for the product and testing existence for
the LCM. It is zero for \(q\ge k\), constant for \(q\mid k\), and varies by at most
one otherwise. In particular both numerator and denominator of \(C(m)/C(n)\)
in lowest terms divide \(K/k\).

For equality we have \(P(m)/P(n)=C(m)/C(n)=u/v>1\) in lowest terms.
For each prime \(p<k\), enumerate the possible valuations over a complete
period \(p^j<k\) with \(p^{j+1}\ge k\), take all differences and combine over
primes. These are all necessary ratios, since the residues at the different
primes can be specified independently. This is implemented in [ratios.hpp](ratios.hpp).
For the weaker assumption of divisibility the ratio is \(C(m)/(t C(n))\)
with \(t=M(n,k)/M(m,k)\) a positive integer. After reduction \(u\mid K/k\)
still holds, and \(1\le v<u\). [base.cpp](base.cpp) in mode \(\texttt{divides}\)
takes every reduced fraction of this form. There are \(K/k-1\) of them by
the sum of Euler's totient over divisors.

Define \(h_i=2i-k-1\), \(F(z)=\prod_i(z+h_i)\), \(\alpha=(u/v)^{1/k}\).
Since \(F(x)=2^kP(n)\), the necessary equation is
\[
 vF(y)=uF(x).
\]
A solution of this equation would still require checking both LCMs.

## 2. Estimates at the centers

For \(z>k-1\) put \(G(z)=F(z)^{2/k}\), the geometric mean of the \(k\)
positive quantities \(z^2-h_i^2\), by pairing opposite offsets. We have
\(G(y)=\alpha^2G(x)\), and \(G(z)/z^2\) increases strictly for \(k>1\).
It follows that \(y<\alpha x\). Also \(y^2\ge G(y)\ge\alpha^2(x^2-k^2)\).
Thus, for every admissible \(x\),
\[
 0<\alpha x-y\le \alpha k^2/x. \tag{1}
\]

For \(z\ge2k\) set \(c=k^2-1\), \(\mu=c/3\), \(A=z^2-\mu\), the arithmetic
mean of \(a_i=z^2-h_i^2\) since \(\sum_i h_i^2=k(k^2-1)/3\). We claim
\[
 0\le A-G(z)\le 2k^4/z^2.
\]
Indeed \(G\) lies between the harmonic and arithmetic means. Averaging
\(1/a_i=1/A+(A-a_i)/A^2+(A-a_i)^2/(A^2 a_i)\) shows that the
reciprocal harmonic mean is \(1/A+B/A^2\), where
\(0\le B\le k^4/(z^2-k^2)\). The arithmetic minus harmonic mean is
\(AB/(A+B)\le B\), which proves the claim.

For \(2^s\le x\le2^t\) with \(s\ge64\) and the lengths here, set
\(E=k^6/2^{2s}\). We have \(\alpha\le k\) since \(u\mid K/k\) and
\(K\mid k!\). The difference
\[
 y^2-\mu-\alpha^2(x^2-\mu)
\]
is the difference of the two nonnegative mean errors, the second scaled by
\(\alpha^2\). Each is at most \(2E\). By (1), \((y-\alpha x)^2\le E\).
Take the **three integers**
\[
 U=3x^2-c,\quad W=3xy,\quad V=3y^2-c,
 \qquad \beta=\frac c2(\alpha+\alpha^{-1}).
\]
Then
\[
 0<U\le3\cdot2^{2t},\quad |V-\alpha^2 U|\le6E,\quad |W-\alpha U-\beta|\le6E.
\]
For the last inequality use
\(2\alpha(W-\alpha U-\beta)=V-\alpha^2 U-3(y-\alpha x)^2\)
and \(2\alpha>2\).

## 3. Excluding whole intervals

Let \(\|r\|_{\mathbb Z}\) denote the distance to the nearest integer.
It suffices to find any integers \(a,b,d\) with
\[
 \boxed{\displaystyle
 \|b\beta\|_{\mathbb Z}>
 3\cdot2^{2t}|a+b\alpha+d\alpha^2|+6E(|b|+|d|).} \tag{2}
\]
Indeed the integer \(aU+bW+dV\) would have distance from \(b\beta\) at most
the right side by the triangle inequality. The nonzero constant term in the
approximation to \(W\) is essential. [Separation.lean](../lean/Separation.lean)
checks this implication from the indicated error bounds.

[forms.cpp](forms.cpp) seeks short vectors in a three-dimensional lattice.
The coordinates are scaled versions of \(a+b\alpha+d\alpha^2,b,d\).
It uses recursive row reduction with truncated integer coordinates to
**propose** triples and then checks an integer sufficient condition. No
completeness property of reduction is used. A file in [cert](cert/) has a
row per interval. The columns are \(k,u,v,s,t,p,a,b,d\), the first six in
decimal and the last three in signed hexadecimal. The field \(p\) gives
the generator precision. Intervals share their endpoints.

[check.cpp](check.cpp) independently reconstructs the ratios and checks
every interval and coefficient. Here is its verification of (2). For
\(D=2^{3t+90}\) let \(r=\lfloor D\alpha\rfloor\), obtained by truncating a
single higher precision integer root bracket verified by raising to \(k\).
Write \(f=r+\lfloor D^2/r\rfloor\), \(q=\lfloor r^2/D\rfloor\).
Because \(z+1/z\) has derivative in \([0,1]\) on \([1,\infty)\),
\[
 |D(\alpha+\alpha^{-1})-f|<2,\qquad
 0\le D\alpha^2-q<1+(2r+1)/D.
\]
Thus a lower bound for \(2D\|b\beta\|_{\mathbb Z}\) is the distance of
\(c|b|f\) from \(2D\mathbb Z\), less \(2c|b|\).
An upper bound for \(D|a+b\alpha+d\alpha^2|\) is
\[
 J=|aD+br+dq|+|b|+|d|(1+\lceil(2r+1)/D\rceil).
\]
The verifier compares that lower bound strictly to
\(6\cdot 2^{2t}J+12 k^6(|b|+|d|)D/2^{2s}\).
All quantities are integers. It also checks the ratio lists, strict
increase of each interval and coverage from 64 through \(T_k\). See
[check.log](check.log) and [mutations.log](mutations.log).

## 4. The lower range

For each ratio, [base.cpp](base.cpp) uses \(R=2^{160}, A=\lfloor R\alpha\rfloor\)
from an integer root. It checks \(A<3R\), hence \(\alpha<3\). On each
\(X=2^s\le x<2X\), \(0\le s<64\), a continued fraction supplies coprime
\(p,q\) with \(1\le q\le X\). The program explicitly tests
\((|Aq-pR|+q)X\le2R\), so \(|q\alpha-p|\le2/X\).
By (1) the integer \(h=px-qy\) satisfies
\[
 -4\le h\le 4+\lfloor 3 k^2 q/X\rfloor .
\]
For each \(h\) it scans precisely \(x\equiv p^{-1}h\bmod q\) in the dyadic
band, including all integers when \(q=1\). It enforces \(x>k\) and the
center parity. A filter modulo 65537 uses \(y=(px-h)/q\) in the finite field,
skipping this filter if the denominator vanishes in the field. The inverse is
the 65535th power. Survivors are tested by GMP with \(y\ge x+2k\), the
correct parity and exact \(vF(y)=uF(x)\). All product tests were negative.
LCMs would be checked directly for a surviving pair.

The range \(x<2^{64}\) uses unsigned 128-bit band endpoints, loop indices
and products in the width formula. The first index in a row is \(X+z\)
with \(0\le z<q\le X\le2^{63}\), and residue additions before reduction
are below \(2q\). The fraction numerators and denominators in equality
mode are bounded by \(\operatorname{lcm}(1,\ldots,22)=232792560\) and
fit signed 32 bits. Products modulo 65537 fit unsigned 64 bits.
The independent [second implementation](../local/README.md) used a tighter
strip and different enumeration of the lattice points. For equality both
checked the same 20,361 ratios and found zero admissible product solutions.
The extra divisibility mode is separate from that cross-check.
