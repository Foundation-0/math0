# Previous bounds and an elementary proof of the rounding input

Throughout, \(k\) counts global positive distances in a set \(P\) of \(n\ge4\) distinct planar points with no three collinear. There is no restriction on the number on a circle.

**Conclusion.** The statement and proof of Ágoston–Bhowmick Theorem 1 check out. Sections 2–3 below give all the geometry and arithmetic needed here for \(H\le2k+1\) and \(3k\ge n+1\), where \(H\) is the hull size. Thus the **whole** [previous bound \(k>1009n/3000\)](baseline/hull/BOUND.md) and the [present improvement](PEEL.md) can use these inputs without assuming any preprint theorem. The conclusions concern mathematical dependencies. The proof audit is a written verification, with no claim of journal refereeing or machine checking of the geometry.

## 1. Sources checked on 18 December 2026

- [Péter Ágoston and Krishnendu Bhowmick, arXiv:2611.25148v1](https://arxiv.org/abs/2611.25148v1), submitted 18 November 2026. I read the [six-page PDF](https://arxiv.org/pdf/2611.25148) and the [TeX source](https://arxiv.org/src/2611.25148) in the archive's main.tex. Theorem 1 on p. 2 gives \(k\ge\lfloor n/3\rfloor+1\), equivalently \(3k\ge n+1\). Section 4 below checks their proof. The last paragraph of their §3 cites the following improvement.
- Krishnendu Bhowmick, [hal-05864246](https://hal.science/hal-05864246). The arXiv paper above points to this preprint as a further improvement. An independent attempt to retrieve the HAL document did not succeed, so no statement, constant or comparison from it is quoted here. Nothing in this folder depends on it; the general bound uses only §§2–3 below. The centroid and defect ideas in [PEEL.md](PEEL.md) and [the earlier proof](baseline/hull/BOUND.md) are credited to that preprint.

[SHA-256 fingerprints](sources/retrievals.tsv) identify the retrieved arXiv files. The comparison is with these named works. It does not establish world priority or current best status among all publications or online claims.

## 2. The convex-hull inequality, with proof

This is a Euclidean version of [Altman's 1972 argument, §§III–IV, Theorem 3](https://doi.org/10.4153/CMB-1972-060-0). The hull vertices form a strictly convex \(H\)-gon since no three are collinear. Write \(XY\) for length. Let \(AB\) be a longest chord of the polygon, allowing sides. Consider either boundary chain from \(A\) to \(B\). We first prove a comparison for three ordered vertices \(I,T,J\) and the chain endpoints (five vertices in the order \(A,I,T,J,B\)).

The line \(IJ\) separates \(A,B\) from \(T\). Reverse the chain and exchange \(I,J\) if needed so that \(A\) is at least as far from this line as \(B\). Put
\[
Q=AT\cap IJ,\qquad R=BT\cap IJ.
\]
These crossings are interior by convexity, in the order \(I,Q,R,J\). For the order, the ray from \(T\) through \(A\) lies between those through \(I\) and \(B\), by the cyclic order of a convex polygon. The line through \(B\) parallel to \(IJ\) meets \(TA\) at a point \(S\) between \(Q\) and \(A\), possibly \(A\). Similar triangles give \(TS/SB=TQ/QR\). If \(IT\ge IJ\), strict triangle inequality gives
\[
TQ>IT-IQ\ge QJ>QR.
\]
Then \(TA=TS+SA>SB+SA\ge AB\), impossible. In the original orientation this proves \(\min(IT,TJ)<IJ\), with one of the two alternatives holding for **every** intermediate \(T\) once \(I,J\) are fixed.

Suppose the chosen chain has \(m\) edges and write its internal vertices as \(v_1,\ldots,v_{m-1}\). For each \(1\le j\le m-2\) take the minimum length of \(v_i v_{i+j}\) over all possible \(i\). These \(m-2\) minima are strictly increasing. Indeed, for a chord of gap \(j\ge2\), the comparison just proved shortens it strictly by moving one endpoint one step inward, using the same preferred end for all intermediate vertices. For any internal pair \(I,J\) in order, the diagonals of \(AIJB\) satisfy
\[
AJ+IB>AB+IJ
\]
by strict triangle inequalities at their crossing. Since neither diagonal exceeds \(AB\), **both** exceed \(IJ\). Hence if \(m\ge3\), we have at least \(m-1\) distinct lengths on adding \(AB\). If \(A\) is incident to no other longest chord, \(AJ<AB\) for the pair \(I=v_1,J=v_{m-1}\), so there are at least \(m\) lengths.

For odd \(H\), the longer chain has \(m\ge\lfloor H/2\rfloor+1\), which suffices. For even \(H\), the same works unless every longest chord splits the boundary into equal chains. In that case each endpoint has a unique opposite vertex, so the strengthened estimate gives \(H/2\) lengths. For \(H=3\) one length suffices. For \(H=4\), if all lengths were equal the diagonal-sum inequality would fail. Thus \(\lfloor H/2\rfloor\le k\) in all cases.

## 3. Direct rounding from the defect identity

Here is a short alternative deduction of Ágoston–Bhowmick's conclusion that avoids the diameter-edge bound of their proof. Write \(m_{pi}\) for the number of points other than \(p\) at distance \(i\) in the ordered global palette. For each integer \(m\ge0\) let
\[
c(m)=\binom m2-2m+3-(m-3)_+\ge0.
\]
For \(m\le3\) this is \((m-2)(m-3)/2\) and for \(m\ge3\) it is \((m-3)(m-4)/2\). Each unordered base has at most two equidistant apices on its bisector. Thus \(\sum_{p,i}\binom{m_{pi}}2\le n(n-1)\), giving
\[
\sum_{p,i}\big[(m_{pi}-3)_++c(m_{pi})\big]\le n(3k-n+1).
\]
Suppose \(3k\le n\). Each diameter endpoint is exposed by a tangent of the disk about its partner containing all of \(P\). Every nonvertex misses the diameter column, contributing \(c(0)=3\), and its other columns have positive excess at least \(n-1-3(k-1)\ge2\) in total. Consequently
\[
5(n-2k-1)\le5(n-H)\le n(3k-n+1)\le n.
\]
This forces \(n\le15/2\). For \(4,5,7\) the bound \(H\ge\lceil4n/5\rceil\) requires \(4,4,6\) vertices respectively, exceeding \(3,3,5\) from \(H\le2\lfloor n/3\rfloor+1\).

For \(n=6\), the nonnegative budget forces \(k=2\). A nonvertex exists as \(H\le5\). It sees the remaining five on a circle of radius the short distance. From each of those five, the other four split two and two according to length, since a circle about that vertex meets the original circle in at most two points. Both short chords correspond to angles \(\pm\pi/3\). The five are therefore closed under rotation by \(\pi/3\) about the nonvertex, impossible since every orbit on the circle has six elements. This is the six-point argument of [Ágoston–Bhowmick, p. 5](https://arxiv.org/pdf/2611.25148#page=5). Hence \(3k\ge n+1\) for all \(n\ge4\).

## 4. Independent check of the arXiv argument

The following verifies their specific route through Lemmas 2 and 3, separate from the shortcut in §3.

1. The base count above gives \(\sum m_{pi}^2=2\sum\binom{m_{pi}}2+n(n-1)\le3n(n-1)\), including equilateral triples with each apex separately. This is Lemma 2. Their Cauchy comparison follows immediately from \(nk\) cells of total mass \(n(n-1)\).
2. The two geometric facts they cite hold here. Section 2 proves the hull inequality. For the planar diameter bound, let \(K\) be the convex hull. The polygon \(K+(-K)\) has at most \(2H\) edges, since each face exposed by a nonzero vector is the sum of the corresponding exposed faces of the two summands. An edge requires an edge in some summand with that outward normal. The difference polygon is the convex hull of all point differences, hence lies inside the disk about zero of radius the diameter. Each oriented diameter vector is a vertex by tangency. It comes from only one ordered pair, since the two endpoints uniquely maximize and minimize projection onto that vector. Two distinct maximizers, for example, would both be at the full projected diameter from the minimizer, and thus have the very same perpendicular coordinate as the minimizer. Therefore the number of unordered diameters is at most \(H\).
3. Let \(a_p=m_{p,k}\). Their equation (5) follows, \(a_p=0\) off the hull and \(\sum a_p\le2H\). For the remaining cells, \(m^2\ge7m-12\) by integrality. Summing on each row, including a possibly empty range if \(k=1\), then adding \(a_p^2\), gives
   \[
   \sum m_{pi}^2\ge n(7n+5-12k)+\sum_p(a_p^2-7a_p).
   \]
   On hull vertices \(a^2-7a\ge-2a-6\) since \((a-2)(a-3)\ge0\). The last sum is thus at least \(-10H\). Lemma 2 now gives \(10H\ge4n(n-3k)+8n\), proving their Lemma 3 when \(3k\le n\).
4. Combining \(H\ge4n/5\) with the hull bound yields exactly the small cases and contradiction of §3. The PDF's references to “Theorem 2” and “Theorem 3” in the proof refer to the numbered **lemmas**, as the source labels confirm. I found no mathematical gap.
