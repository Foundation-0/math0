# A lower bound using all apices and a subset of targets

**Theorem proposed here.** If \(P\) consists of \(n\ge4\) distinct points in the Euclidean plane with no three collinear, the number \(k\) of global positive distances satisfies
\[
                 k>\frac{1009}{3000}n=\left(\frac13+\frac3{1000}\right)n.
\]

The proof uses the integer rounding \(3k\ge n+1\) (Theorem 1 of [Ágoston–Bhowmick](https://arxiv.org/abs/2611.25148)) and Altman's theorem for convex polygons; both are proved from scratch in [UPSTREAM.md §§2–3](../../UPSTREAM.md#2-the-convex-hull-inequality-with-proof), so this bound does not depend on any unrefereed preprint. The defect and centroid ideas follow a preprint of Bhowmick ([hal-05864246](https://hal.science/hal-05864246)); its stated constants are not quoted here, because an independent retrieval of that document did not succeed, and nothing below depends on it. I have not established priority relative to other work. The simpler [four-threshold argument](PROJECTION.md) gives \(67n/200\) with pencil-and-paper arithmetic. Here we keep **all** apices when restricting the target set. This lets the original bisector budget control the weighted count even after discarding some targets. The scalar deduction and the finite inequalities have Lean checks. The geometry and its translation to those inequalities are proved in prose.

## 1. Incidence budget

Let \(m_{pi}\) be the number of other points at the \(i\)-th distance from \(p\), with zero entries included for all unused global distances. Write
\[
 e_p=\sum_i(m_{pi}-3)_+,\quad E=\sum_p e_p,\quad
 D=\sum_{\{x,y\}\subset P}(2-b_{xy})
\]
where \(b_{xy}\) counts apices in \(P\) equidistant from \(x,y\). Here and below bases have two distinct endpoints. The perpendicular bisector is a line, so \(0\le b_{xy}\le2\). For an integer \(m\ge0\) put
\[
 c(m)=\binom m2-2m+3-(m-3)_+
 =\begin{cases}(m-2)(m-3)/2 &m\le3,\\ (m-3)(m-4)/2&m\ge3.\end{cases}
\]
This is nonnegative. Sum over all pins and distance columns, using \(\sum_{pi}\binom{m_{pi}}2=\sum b_{xy}\), to get
\[
 D+E+\sum_{pi}c(m_{pi})=n(3k-n+1).
\]
Let \(C_+\) count only the terms \(c(m)\) with \(m\ge4\), with their full weights. The diameter endpoints must be hull vertices by the tangent line to the disk centered at the other endpoint with radius equal to the diameter. There are at most \(2k+1\) hull vertices by Altman's bound, so at least \(n-2k-1\) empty diameter cells contribute 3 each. Put
\[
 Q_0=(3k-n+1)/n,\qquad b_0=Q_0-3(n-2k-1)/n^2 .
\]
We have
\[
                        D+E+C_+\le n^2 b_0 . \tag{1}
\]

Assume the theorem fails. Then \(x=3k/n-1\le 9/1000\). By the rounding theorem \(3k>n\), so \(x\ge1/n\). For \(n\ge500\) we use the uniform bounds
\[
 Q_0=x+1/n\le Q=11/1000,\qquad
 b_0=x+2x/n+3/n^2\le b=9050/10^6.
\]
For \(4\le n<500\), take \(K=\lfloor1009n/3000\rfloor\). If \(3K\le n\), rounding suffices. Otherwise use \(Q,b\) obtained by replacing \(k\) by \(K\) in \(Q_0,b_0\).

## 2. Choosing targets and bounding radial errors

At a level \(a\in[0,1/4]\) put \(v_p=e_p/n\), and let \(G=\{p:v_p\le a\}\). Write \(g=|G|,\ t=1-g/n,\ F=1-t,\ T=t/F\). We only apply the geometric argument when \(T<2/9\), so in particular \(g\ge2\). Define
\[
 q=\frac{3k-g+1}{g},\quad u=\frac aF,\quad
 \eta=\frac{\sum_{p\in G}e_p}{g^2},\qquad B=\frac E{g^2},\qquad Z=\frac b{F^2}.
\]
Then \(0\le\eta\le B\le Z\) and \(Fq=Q_0+t\). Translate and rescale **all** points so \(G\) has centroid zero and diameter one. Write \(z_p=|p|^2\), \(A=g^{-1}\sum_{x\in G}z_x\), \(V=g^{-1}\sum_{x\in G}(z_x-A)^2\). With \(\ell_i\) the global distances in this normalization, let
\[
 \lambda=1-\frac{1+3\sum_i(1-\ell_i^2)_+}{g}-A,\qquad h=A-\lambda .
\]
For every \(p\in P\), \(\sum_{x\in G}|p-x|^2=g(z_p+A)\). The sum of the deficits \((1-|p-x|^2)_+\) over \(x\in G\) is at most \(1+3\sum_i(1-\ell_i^2)_++e_p\), allowing one diagonal. For \(p\in G\) the sum of squared distances is at most \(3\sum_i\min(1,\ell_i^2)+e_p\). Hence
\[
 z_p\ge\lambda-e_p/g\quad(p\in P),\qquad
 z_p\le\lambda+q+e_p/g\quad(p\in G).
\]
In particular \(h\ge-\eta\). For \(p\in G\), \(s=z_p-\lambda\) satisfies \(s^2-qs\le(q+u)e_p/g\) by checking the endpoints of its interval. Averaging gives
\[
                   V\le qh-h^2+(q+u)\eta . \tag{2}
\]

Write \(M_0=\lambda+q\) and \(\Delta=\max_{p\in G}z_p\ge1/4\). We have \(M_0\ge1/4-u\). There is a second useful bound. At a point realizing \(\Delta\), keep up to three targets per distance. The remaining targets number at most \(ug\). Put \(M_+=\max(M_0,0)\). The sum of the squared norms of the remaining targets is at most \(g(uM_++\eta)\). The sum of squared distances saved by discarding them is at least \(g(\Delta-M_0)\), since the retained targets contribute at most \(3\sum_i\min(1,\ell_i^2)\) to the sum of squared distances. The triangle inequality in the direct sum over remaining targets gives
\[
 \Delta-M_+\le(\sqrt{u\Delta}+\sqrt{uM_++\eta})^2
 \le\frac{2u\Delta}{1+u}+\frac{2(uM_++\eta)}{1-u}.
\]
The last step is weighted Cauchy with weights \((1+u)/2,(1-u)/2\). Thus for \(W(y)=(1-y)^2/[4(1+y)^2]\),
\[
 M_+\ge W(u)-\frac{2\eta}{1+u}.
\]
This right-hand side is positive. Indeed \(u\le11/36<1/3\) and \(W(u)\ge1/16\). In all cases where rounding did not suffice, \(b<1/100\) by \(1/n\le9/1000\), so \(\eta\le b(11/9)^2<3/200\). Hence \(M_0=M_+\). Since \(FW(a/F)=F/4-a/(1+a/F)^2\ge W(a)-t/4\), we get
\[
 F\lambda\ge
 \max\left\{F/4-a,\ W(a)-t/4-\frac{2F\eta}{1+a}\right\}-Q-t . \tag{3}
\]

## 3. The weighted count

Suppose \(\lambda>0\). Let \(W_*\) sum \(|x-y|^2\) over isosceles triangles with unordered base \(x,y\in G\) and apex **anywhere in \(P\)**. We have
\[
 W_*\ge 2g^2 A-D
\]
by \(\sum_{\{x,y\}\subset G}|x-y|^2=g^2 A\) and the diameter normalization. For \(p\in P\) set
\[
 J_p=\frac{pp^\top}{\max(z_p,\lambda)},\qquad H_p=I-J_p,\qquad
 U=g^{-1}\sum_{p\in P}J_p,\qquad M=g^{-1}\sum_{x\in G}xx^\top.
\]
Both \(H_p\) and \(J_p\) are positive semidefinite contractions. On a counted base, \(2p^\top(x-y)=z_x-z_y\), so
\[
 |x-y|^2\le (x-y)^\top H_p(x-y)+ (z_x-z_y)^2/(4\lambda).
\]
The last terms sum to at most \(g^2 V/(2\lambda)\), again by the bisector bound.

In a class \(S\) of \(m\) targets of \(G\) at one positive distance from \(p\), the sum of the first terms is at most \(m\sum_{x\in S}x^\top H_p x\). Expansion subtracts the nonnegative quadratic form of the sum of the vectors. It is also at most \(\binom m2\). For \(m>3\) combine these two bounds with weights \(3/m,1-3/m\). This gives
\[
 3\sum_{x\in S}x^\top H_p x+\tfrac32(m-3)+c(m).
\]
For \(m\le3\) the first term alone suffices. When \(m>3\), both error terms are nondecreasing in \(m\), so the totals are at most \(3E/2+C_+\) from the original array. Adding nonnegative diagonal contributions and combining with the lower bound and (1), with \(r=\operatorname{tr}(UM)\), gives
\[
 3r\le(1+3T)A+\tfrac32 Z+ V/(2\lambda). \tag{4}
\]
Indeed \(n/g=1+T\) and \((D+C_++3E/2)/g^2\le3Z/2\).

To lower bound \(r\), note that \(\lambda\operatorname{tr}(U)\ge(1+T)\lambda-B\) by the lower bound on \(z_p\) for **all** apices. The matrix \(R=M-\lambda U\) is a difference of two positive semidefinite matrices. The contribution from \(G\) has trace \(g^{-1}\sum_{p\in G}(z_p-\lambda)_+\le h+\eta\). The subtracted part from outside \(G\) has trace at most \(\lambda T\). For a positive semidefinite two-by-two matrix the Frobenius norm of its traceless part is at most its trace divided by \(\sqrt2\), by the two eigenvalues. Thus the traceless part \(R'\) has squared norm at most \((h+\eta+\lambda T)^2/2\). Writing \(M'\) for the traceless part of \(M\) gives
\[
 \lambda r=\tfrac A2\lambda\operatorname{tr}(U)
       +\|M'-R'/2\|_F^2-\|R'\|_F^2/4
 \ge \tfrac A2((1+T)\lambda-B)-(h+\eta+\lambda T)^2/8. \tag{5}
\]

Here is the scalar implication checked by [Projection.lean](../../Projection.lean). For any \(d\ge q+3Z+2\eta-(1-9T/2)\lambda\),
\[
 (1-3T-3T^2/4)\lambda^2
 \le (6Z+\eta)\lambda+u\eta+d^2 . \tag{6}
\]
To see this, multiply (4) by \(2\lambda\), use (5) and (2), and move all terms to the left. The resulting polynomial is nonpositive. Write \(w=h+\eta\ge0\), \(A=\lambda+w-\eta\). The polynomial is
\[
 \begin{split}
 &(1-3T-3T^2/4)\lambda^2
  -[3Z+3B+(1-3T)\eta]\lambda +3B\eta+\eta^2-u\eta\\
 &\quad+[(1-9T/2)\lambda-3B-q-2\eta]w+w^2/4 .
 \end{split}
\]
Use \(B\le Z\) and \(w^2/4-dw\ge-d^2\). This proves (6).

## 4. A finite test for the tail of the excesses

Consider the decreasing function \(t(a)=|\{p:v_p>a\}|/n\). Its integral over the positive half-line is \(E/n^2\le b\). Suppose
\[
 t(a)\ge p_0,\quad \int_a^\infty t(y)\,dy\ge I,\quad t(a)\le r_0 .
\]
Since the integral above \(a\) equals the average of \((v_p-a)_+\), the retained excess satisfies
\[
 F^2\eta\le b-ap_0-I.
\]
A negative right side already gives a contradiction. Otherwise define
\[
 f=1-r_0,\quad T_* = r_0/f,\quad e=b/f,\quad j=(b-ap_0-I)/f,
\]
\[
 L=\max\{f/4-a,\ W(a)-r_0/4-2j/(1+a)\}-Q-r_0,
\quad
 d_*=\max\{0,Q+r_0+3e+2j-(1-9T_*/2)L\}.
\]
The test rejects the upper bound \(r_0\) if \(T_*<2/9,\ L>0\) and
\[
 (1-3T_*-3T_*^2/4)L^2>(6e+j)L+aj+d_*^2. \tag{7}
\]
Indeed \(T\le T_*,\ F\eta\le j,\ FZ\le e,\ F\lambda\ge L\) by (3). Taking \(d=d_*/F\) in (6) is valid. Divide (6) by \(\lambda^2\), then use the bounds just stated and \(Fu=a\). This contradicts (7).

### For every \(n\ge500\)

Start at \(a=19/100\), with \(I=p_0=0\). Read the columns from left to right. Both rows are in thousandths.

| \(1000a\) |190|180|170|160|150|140|130|120|110|100|90|80|70|60|50|40|
|--|--|--|--|--|--|--|--|--|--|--|--|--|--|--|--|--|
| \(1000r_0\) |3|8|15|22|28|34|39|44|48|52|56|60|64|68|71|75|

At each step (7) holds, forcing \(t(a)>r_0\). Set \(p_0=r_0\) and increase \(I\) by \(r_0/100\) for the next column by monotonicity. At the last column the integral over all levels is at least \(9120/10^6>9050/10^6\), using the final lower bound over the whole remaining interval to zero. These are just 16 rational comparisons.

### For \(4\le n<500\)

There are 219 sizes where rounding suffices and 277 more where we use the same test with the exact grid of possible excesses. The [certificate](tails.log) has one row per size, followed by the large-size row. Each small row starts with \(n\), followed by lower bounds \(p\) on **counts** \(nt(i/n)\), starting at \(i=\lfloor n/4\rfloor\) and decreasing \(i\) by one. At each step take \(p_0\) equal to the previous count divided by \(n\), initially zero, and \(I\) equal to the sum of the preceding counts divided by \(n^2\). A repeated count needs only monotonicity. For a larger count use (7) at \(r_0=(p-1)/n\) and integrality. Stop when \(I+ip/n^2>b\). The large row uses the separate table above. Including it, there are 3250 entries after the row identifiers.

[Fraction arithmetic](fraction_check.py) finds the bounds by successive tests. [Integer arithmetic](integer_check.py) independently finds them by bisection after clearing all denominators. Agreement concerns the resulting bounds. No monotonicity of the test with respect to a trial cutoff is needed for validity, since only each final rejection is used. [TailCheck.lean](TailCheck.lean) checks the inequalities at those final cutoffs by kernel reduction, using natural subtraction to truncate negative terms at zero. It checks one theorem for each \(n=4,\dots,499\) and one for the infinite range. The interpretation of the certificates as a geometric theorem uses the argument above.

Thus the assumed upper bound on \(k\) is impossible. This leaves a substantial gap to \(\lfloor n/2\rfloor\). In particular, the new linear bound on its own yields only seven distances at \(n=20\).
