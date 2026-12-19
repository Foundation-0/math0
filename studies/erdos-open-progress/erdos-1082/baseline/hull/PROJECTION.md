# Squared lengths of isosceles bases

**Claim.** For every set \(P\) of \(n\ge4\) real planar points with no three collinear, the number \(d(P)\) of positive pairwise distances satisfies
\[
 d(P)>\left(\frac13+\frac1{600}\right)n=\frac{67}{200}n.
\]
This gives a partial result for [Erdős #1082(i)](https://www.erdosproblems.com/1082). It does not give the conjectured half-bound.

I use the integer rounding \(d(P)>n/3\) from [Ágoston and Bhowmick, Theorem 1](https://arxiv.org/abs/2611.25148), reproved in [UPSTREAM.md §3](../../UPSTREAM.md#3-direct-rounding-from-the-defect-identity), and the centroid and defect approach of a preprint of Bhowmick ([hal-05864246](https://hal.science/hal-05864246)); its stated constants are not quoted here, because an independent retrieval of that document did not succeed, and nothing below depends on it. The argument here weights each isosceles triangle by the squared length of its base. A projection onto the direction perpendicular to the apex vector and a two-dimensional covariance estimate control the weighted count. Four different thresholds on the defects yield the stated constant.

## 1. The unweighted budget

For any finite set \(G\) under consideration write \(g=|G|\), \(d=d(G)\) and list its distances as \(\ell_j\). For each \(p\in G\), let \(m_{pj}\) count the other points at distance \(\ell_j\) from \(p\), including zero counts in the array. Put
\[
 q=\frac{3d-g+1}{g},\qquad e_p=\sum_j(m_{pj}-3)_+,\qquad
 \eta=\frac1{g^2}\sum_p e_p .
\]
For an unordered pair \(x,y\), let \(b_{xy}\) count the apices \(p\in G\) with \(|p-x|=|p-y|\). Each \(b_{xy}\le 2\) by the perpendicular bisector property. Define
\[
 D=\sum_{\{x,y\}}(2-b_{xy}),\qquad
 L=\sum_{p,j}\left[\binom{m_{pj}}2-2m_{pj}+3-(m_{pj}-3)_+\right].
\]
The summand in \(L\) equals \((m-2)(m-3)/2\) for \(m\le3\) and \((m-3)(m-4)/2\) for \(m\ge3\), so it is nonnegative. Counting the same triples by base and by apex gives the exact budget
\[
 D+L+g^2\eta=g^2q. \tag{1}
\]
In particular \(q\ge0\). Passing from \(P\) to \(G\subseteq P\) cannot increase any retained \(e_p\).

## 2. A weighted obstruction

Suppose \(g\ge2\). Normalize \(G\) to have diameter one and centroid zero. Use column vectors and put
\[
 z_p=|p|^2,\quad A=\frac1g\sum_p z_p,\quad
 \lambda=\frac3g\sum_j\ell_j^2-A-q,\quad
 u=\max_p e_p/g,\quad h=A-\lambda .
\]
The centroid identity \(\sum_x|p-x|^2=g(z_p+A)\), and the positive and negative parts of \(m_{pj}-3\) summing in row \(p\) to \(e_p\) and \(e_p+gq\), respectively, give
\[
 -e_p/g\le z_p-\lambda\le q+e_p/g.
\]
At least one endpoint of a diameter has norm at least \(1/2\). Consequently
\[
 \lambda\ge\tfrac14-q-u,\qquad h\ge-\eta,\qquad
 V:=\frac1g\sum_p(z_p-A)^2\le qh-h^2+(q+u)\eta. \tag{2}
\]
For the last bound, write \(s=z_p-\lambda\). On the indicated interval \(s^2-qs\le(q+u)e_p/g\), so average this inequality.

**Lemma.** If \(\lambda>2q+5\eta\), then
\[
 \lambda(\lambda-2q-5\eta)+4\eta^2\le u\eta. \tag{3}
\]

For the proof put \(W=\sum_{\{x,y\}} b_{xy}|x-y|^2\). Since each squared distance is at most one and \(\sum_{\{x,y\}}|x-y|^2=g^2 A\),
\[
 W\ge 2g^2 A-D. \tag{4}
\]
At each apex define the positive semidefinite contraction
\[
 H_p=I-\frac{pp^\top}{\max(z_p,\lambda)}.
\]
For \(x,y\) in the same distance class at \(p\), one has \(2p^\top(x-y)=z_x-z_y\), so
\[
 |x-y|^2\le (x-y)^\top H_p(x-y)+\frac{(z_x-z_y)^2}{4\lambda}.
\]
Summed over all counted triples, the last term contributes at most \(g^2 V/(2\lambda)\) by \(b_{xy}\le2\).

For a class \(S\) of size \(m\), the sum of the first terms over its unordered pairs is at most \(m\sum_{x\in S} x^\top H_p x\), by expanding and dropping the nonnegative quadratic form of the sum of the vectors. It is also at most \(\binom m2\) by the diameter bound. For \(m>3\), apply the first estimate to a fraction \(3/m\) of the sum and the second to the rest. This bounds the sum by
\[
 3\sum_{x\in S}x^\top H_p x+
 \frac32(m-3)+\frac{(m-3)(m-4)}2 .
\]
For \(m\le3\) the first term alone suffices. Thus, with \(M=g^{-1}\sum_x xx^\top\) and \(U=g^{-1}\sum_p(I-H_p)\), adding the nonnegative diagonal contributions in the first term gives
\[
 W/g^2\le 3A-3\operatorname{tr}(UM)+\tfrac32\eta+L/g^2+V/(2\lambda).
\]
Combining with (1) and (4),
\[
 3\operatorname{tr}(UM)\le A+q+\tfrac12\eta+V/(2\lambda). \tag{5}
\]

To bound the trace from below, \(R=M-\lambda U\) is positive semidefinite with trace
\[
 r=\frac1g\sum_p(z_p-\lambda)_+\le h+\eta .
\]
Write \(M=(A/2)I+C\), \(R=(r/2)I+B\) with \(B,C\) traceless symmetric matrices. Since \(R\) has two nonnegative eigenvalues with sum \(r\), \(\operatorname{tr}(B^2)\le r^2/2\). Completing the square gives
\[
 \lambda\operatorname{tr}(UM)
 =\frac{A(A-r)}2+\operatorname{tr}\big((C-B/2)^2\big)-\frac{\operatorname{tr}(B^2)}4
 \ge\frac{A(\lambda-\eta)}2-\frac{(h+\eta)^2}8 .
\]
Use this in (5), multiply by \(2\lambda\) and insert (2). With \(A=\lambda+h\) the result is
\[
 \lambda^2-(2q+4\eta)\lambda+
 \left(\lambda-q-\tfrac92\eta\right)h+\tfrac14 h^2
 -\tfrac34\eta^2-(q+u)\eta\le0 .
\]
For \(h\ge-\eta\) the left side is increasing, since \(\lambda>2q+5\eta\). Substitution of \(-\eta\) gives (3).

## 3. Applying the obstruction at four thresholds

Suppose, towards a contradiction, that \(x=(3d(P)-n)/n\le1/200\). By the cited integer rounding, \(1/n\le x\), so \(n\ge200\) and \(q_*=q(P)=x+1/n\le1/100\).
Write \(b=\eta(P)\). For completeness, the diameter refinement of the defect bound used in Bhowmick's preprint follows from (1). If the convex hull has \(H\) vertices, only they can be diameter endpoints, because the tangent to the enclosing disk at such an endpoint is a supporting line. Therefore \(L(P)\ge3(n-H)\) from empty diameter classes. By Altman's theorem for convex polygons, \(H\le 2d(P)+1\). Thus
\[
 b\le q_*-\frac{3(n-2d(P)-1)}{n^2}
 =x+\frac{2x}{n}+\frac3{n^2}
 \le x+5x^2\le\frac{41}{8000}. \tag{6}
\]

For \(a\in\{3/80,6/80,9/80,12/80\}\) put \(v_p=e_p(P)/n\), let \(G=\{p\in P:v_p\le a\}\), and put
\[
 t=1-g/n,\qquad F=1-t,\qquad J=\frac1n\sum_{p\in G}v_p.
\]
Since \(t\le b/a\) the retained set has at least two points. For the normalized \(G\) the parameters of section 2 satisfy
\[
 q\le(q_*+t)/F,\qquad u\le a/F,\qquad \eta\le J/F^2 .
\]
I claim
\[
 \frac14-a\le 3q_*+\frac{13}4 t+\frac{17}2 J . \tag{7}
\]
Otherwise \(F/4-a>3(q_*+t)+(17/2)J\), so \(t<(1-4a)/13\), \(F>12/13\), and
\[
 F\lambda\ \ge F/4-a-(q_*+t)>\tfrac23(F/4-a)>\tfrac2{13}(1-4a).
\]
Here \(F/4-a=(1-4a-t)/4\). Consequently
\[
 \frac{5+u/\lambda}{F}<
 \frac{13}{12}\left(5+\frac{13a}{2(1-4a)}\right)
 \le\frac{1547}{192}<\frac{17}2.
\]
It follows that \(F/4-a>3Fq+F(5+u/\lambda)\eta\), hence \(\lambda>2q+(5+u/\lambda)\eta\), contradicting (3). This proves (7).

Finally multiply (7) for \(a_i=3i/80\), \(i=1,\ldots,4\), by \(w_i=8,10,12,16\), respectively, and sum. The left after moving \(3q_*\) over is at least
\[
 \sum_i w_i(11/50-a_i)=133/25.
\]
The remaining right side is the average over \(p\in P\) of
\[
 f(v_p),\qquad
 f(v)=\sum_i w_i\left(\tfrac{13}4\,\mathbf 1_{v>a_i}+\tfrac{17}2 v\,\mathbf 1_{v\le a_i}\right).
\]
For \(0\le v\le a_1\) this equals \(391v\). Otherwise let \(j\) be the largest index with \(a_j<v\). Then
\[
 f(v)/v\le\frac{13}{4a_j}\sum_{i\le j} w_i+\frac{17}2\sum_{i>j}w_i .
\]
For \(j=1,2,3,4\), respectively, these bounds are \(3049/3,1018,3008/3,2990/3\), all at most \(1020\). Hence (6) would imply \(133/25\le1020\cdot41/8000\), which is false. This proves the claim.

## Scope

The proof uses no finite classification of point sets and no restriction on concyclic subsets. The weighted upper estimate (5) spends the entire budget for bases with unused apices at the diameter scale. When \(q\) is of order \(1/2\) this estimate alone cannot give a contradiction. In particular this argument leaves open the nine-distance case for 20 points.
