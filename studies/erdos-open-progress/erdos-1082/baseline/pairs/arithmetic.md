# A residue-field criterion for the half-bound

This is an application of [Wu and Peng, *Average pinned distances in the rational plane*, §§1–2](https://hexagonmath.org/pdf/2612.00264v1). Their counting argument needs only a hereditary binary partition. The observation here is that a suitable prime of the field of complex coordinates supplies it.

**Proposition.** Let \(L\subset\mathbb C\) be a number field stable under complex conjugation. Suppose some prime \(\mathfrak p\) above 2 is fixed by conjugation and conjugation induces the identity on its residue field, of any degree. For \(n\ge2\), any \(n\)-point planar set with no three collinear which can be carried into \(L\) by a similarity has **average pinned distance count at least \(n/2\)**, hence at least \(\lceil n/2\rceil\) global distances.

For any subset of at least two sites, translate one to zero. Divide all coordinates by a nonzero coordinate of least \(\mathfrak p\)-valuation. They are now integral in the local ring and include 0 and 1. Conjugation preserves this ring and acts trivially on its residue field. Consequently
\[
 (z-w)\overline{(z-w)}\pmod{\mathfrak p}=(\widetilde z-\widetilde w)^2,
\]
where tildes denote residues. Squaring in a field of characteristic two is injective. Equal distances from any pin therefore force equal target residues. Split the targets into those reducing to zero and the rest. Both classes are nonempty and the two sets of distances from each fixed pin to these two classes are disjoint. The normalizations are similarities. The argument uses no restriction on the size of the residue field.

Here is the counting step from Wu and Peng for completeness. Write \(T(X,Y)\) for the sum over \(p\in X\) of the number of distinct positive distances to \(Y\), and \(I(X,Y)\) for the number of apex and unordered equal-distance target pair choices with apex in \(X\) and targets in \(Y\), excluding the apex. Then
\[
 I(X,Y)\ge |X||Y|-|X\cap Y|-T(X,Y),\qquad I(P,Y)\le |Y|(|Y|-1),
\]
by \(\binom j2\ge j-1\) for each nonempty class and by the perpendicular bisector bound. Induct on \(n\), the case \(n=2\) being immediate. For \(n\ge3\) split \(P=A\sqcup B\) as above with \(a=|A|\ge b=|B|\). The inequalities give \(T(P,B)\ge ab\). Write \(u=T(A,A)\ge a^2/2\) by induction. Then \(I(B,A)\le u\), so the occupied groups of targets in \(A\) seen from \(B\) have sizes summing to \(ab\) and squared sizes summing to at most \(ab+2u\). Cauchy–Schwarz gives
\[
 T(P,A)\ge u+\frac{a^2b^2}{ab+2u}\ge \frac{a^2}{2}+\frac{ab^2}{a+b}
 \ge\frac{a^2+b^2}{2}.
\]
The middle inequality follows because the derivative in \(u\) is at least \(1/2\) when \(ab+2u\ge2ab\). Add the two target sums using disjointness to get \(T(P,P)\ge n^2/2\).

**Unbounded examples of applicability.** All \(L=\mathbb Q(\zeta_{2^r})\) for \(r\ge1\) meet the condition. For \(r\ge2\), the polynomial \((1+X)^{2^{r-1}}+1\) of \(\zeta_{2^r}-1\) is Eisenstein at 2. Thus 2 is totally ramified and there is just one prime over it. For \(r=1\) the field is \(\mathbb Q\).

There is also a test purely in terms of squared distances. Normalize two sites to 0 and 1. Suppose the normalized squared distances belong to a real number field \(K\) with a prime \(\mathfrak q\) above 2. Then every site \(z_j=x_j+i y_j\) has \(x_j,y_j^2\in K\) by the two endpoint distances, and all products \(y_jy_k\) lie in \(K\) by pairwise distances. Take \(y_s\ne0\). All sites therefore lie in \(L=K(i y_s)\). If the normalized additive valuation of \(y_s^2\) at \(\mathfrak q\) is odd, the extension is ramified there. Indeed the valuation upstairs of \(-y_s^2=(i y_s)^2\) must be even, forcing even ramification index. The quadratic degree forces index two, a unique prime above \(\mathfrak q\), and relative residue degree one. Conjugation fixes the prime and acts trivially on the residue field, so the proposition applies. The criterion is sufficient only, and configurations in arbitrary number fields need not have this partition.

The method also covers **both coordinates in any real number field of odd degree**. Let \(K\) be such a field. Some prime over 2 has odd ramification index since \([K:\mathbb Q]=\sum e_i f_i\) is odd. In \(K(i)\), \((1+i)^2=2i\) forces the relative ramification index there to be even, so the quadratic extension again has a unique prime there with relative residue degree one. The proposition applies. The coordinate assumption is essential to this deduction. Squared distances alone being rational would for example allow an equilateral triangle.
