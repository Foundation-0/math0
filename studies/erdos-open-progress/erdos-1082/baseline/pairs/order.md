# A monotonicity obstruction and all real hyperbolas

Let a chain of distinct points \(p_0,\ldots,p_{m-1}\) have all its consecutive difference vectors in a common closed sector of aperture \(\pi/2\). Equivalently, after a rigid motion, the two coordinates are both nondecreasing along the chain.

**Claim.** If \(m\ge 5\) and a planar set with no three collinear contains such a chain and at least two further points, the entire set determines at least \(m\) distances.

Suppose there are at most \(m-1\). Chord length increases strictly whenever a nontrivial index interval is enlarged, since the added vector has nonnegative dot product with the original vector and is nonzero. Every index interval lies on a nested chain of intervals of gaps \(1,\ldots,m-1\), so its distance is precisely \(d_j\), the \(j\)-th smallest distance, for index gap \(j\).

Consequently all steps have equal length and all consecutive steps make the same unsigned angle \(0<\theta\le\pi/2\), by the gap-two chords and noncollinearity. In any triple of consecutive steps, the first and third have mutual angle zero or \(2\theta\) according as the two turns are opposite or equal. Their dot product is fixed by the gap-three chords, so all turns have the same sign or all alternate. In the alternating case the step sequence has period two, forcing \(p_0,p_2,p_4\) collinear. In the first case the chain is a circular arc with step angle \(\theta\), since the rotation and translation mapping one directed edge onto the next is fixed and has a unique centre. As the step directions are confined to one quadrant, \((m-2)\theta\le\pi/2\).

Write \(d_j=2R\sin(j\theta/2)\) with \(R\) the radius. Any two distances with ranks differing by two or more have difference at least
\[
d_{m-1}-d_{m-3}=2\cos((m-2)\theta/2)d_1>d_1,
\]
by the sine difference formula. Thus, by the reverse triangle inequality, an extra point \(q\) sees ranks along the chain changing by at most one per step. At most one extra point is the centre, so choose a noncentral extra point. For noncentral \(q\), the signs of consecutive squared-distance changes are the signs of a fixed nonzero sinusoid sampled at step \(\theta\) across total angle \((m-2)\theta\le\pi/2\). Indeed the change equals \(-2(q-O)\cdot(p_{i+1}-p_i)\) relative to the centre \(O\). There is at most one zero and at most two runs of nonzero signs, hence two consecutive equal nonzero signs among the \(m-1\ge4\) changes. Reversing the chain if necessary, three consecutive distances from \(q\) are \(d_j,d_{j+1},d_{j+2}\). The point \(j\) angular steps before this triple has exactly these three distances, and hence is \(q\) by uniqueness of trilateration from noncollinear points. It is either an existing point or lies \(r\) steps before the chain, \(1\le r\le m-3\). Then its distance to \(p_{m-r}\) is \(2R\sin(m\theta/2)>d_{m-1}\), since \(m\theta<\pi\). This contradiction rules out every noncentral extra point.

The two-extra-points hypothesis deals with a genuine exception. An arc of five consecutive vertices of a regular 12-gon together with its centre has no collinear triple and only four distances.

**Consequences.** In a counterexample on either \(2m\) or \(2m+1\) points, \(m\ge5\), every such chain has at most \(m-1\) points. In particular the points cannot be partitioned into two such chains, even in different coordinate systems. This proves the conjectured bound for arbitrary finite subsets of a nondegenerate real hyperbola in this size range. Put the hyperbola in principal-axis form \(x^2/a^2-y^2/b^2=1\). Its portions in the first and third quadrants together form a chain, as do the second and fourth after a reflection. Assign the two axis points to either group. No assumption on the angle between asymptotes or symmetry of the chosen points was used. For the remaining small orders one can use the previously known bound through nine points.

## An extension using only comparisons of distances

**Claim.** Suppose \(m\ge9\), a planar set of at least \(2m\) points has no collinear triple, and some ordered subset \(p_0,\ldots,p_{m-1}\) has the following property. The length of the chord corresponding to any nontrivial index interval strictly increases whenever that interval is enlarged. Then the whole set determines at least \(m\) distances. There is no sector hypothesis.

Assume at most \(m-1\) distances. The same nested interval argument and analysis of the first three gaps still apply. The common angle \(\theta\) of consecutive steps now lies in \((0,\pi)\), so the dot products for angle zero and for a turn through \(2\theta\) are still different. The periodic alternative is still impossible. The steps form a regular arc and
\[
(2m-3)\theta < 2\pi .
\]
In fact \(d_j^2-d_{j-1}^2=4R^2\sin((2j-1)\theta/2)\sin(\theta/2)\) is positive for \(1\le j\le m-1\), with \(d_0=0\). The first factor involving \(j\) starts positive and the argument advances by less than \(\pi\) at each step, so it cannot reach or pass \(\pi\).

As before, the signs of changes in a noncentral extra point's distances are given by a sinusoid across a total angle \((m-2)\theta<\pi\). There are at most two nonzero runs of signs, with at most one zero change. Thus there is a strictly monotone run of at least \(s=\lceil m/2\rceil\) distances. Reverse the chain as necessary to make the run increasing.

Let \(F=\lfloor(2m-3)/3\rfloor\). For \(1\le j<F\),
\[
 d_{j+2}-d_j=2\cos((j+1)\theta/2)d_1 > d_1.
\]
No adjacent step from rank \(j<F\) can therefore jump upward by two or more. An increasing run starting at rank \(\le F-2\) begins with three consecutive ranks. If it begins at rank at least \(F-1\) and never exhibits three consecutive ranks, then at least one step in every disjoint pair of steps must jump by two or more. Its final rank is at least
\[
 F-1+(s-1)+\lfloor(s-1)/2\rfloor\ge m.
\]
For \(m=9,10\) the left side is 10. Increasing \(m\) by two increases that side by at least two, proving the inequality. Rank \(m\) is impossible, so some three consecutive ranks occur in every case.

The trilateration argument shows that every noncentral extra point belongs to the same regular orbit. It also shows, after a possible reversal, that such a point lies \(r\) steps before the chain for some \(1\le r\le m-3\). There is at least one noncentral extra point. Its distance to \(p_{m-r}\) is \(d_m=2R\sin(m\theta/2)\), which must be an old distance. But \(d_m>d_{m-3}\) by \((2m-3)\theta<2\pi\), so it equals \(d_{m-1}\) or \(d_{m-2}\). The sine equality gives \(\theta=2\pi/(2m-1)\) or \(2\pi/(2m-2)\). In the latter case even adding the centre gives at most \(2m-1\) points. In the former, a centre would introduce distance \(R\), which cannot occur as a chord since the odd order is indivisible by six. Again the set has at most \(2m-1\) points, a contradiction.

Thus in a \(2m\)-point counterexample with \(m\ge9\), every ordered \(m\)-subset has an increasing triple of indices \(i<j<k\) for which \(|p_i p_k|\le\max(|p_i p_j|,|p_j p_k|)\). This condition is necessary. It does not show existence of a long monotone subset in an arbitrary point set.

## Lean 4 coverage

Run **bash check_chain.sh** for the arithmetic part. The module **ChainRanks.lean** proves both the interval rank identity and the existence of three consecutive ranks under the ascent length, upper bound and small-jump hypotheses used above. The Euclidean arguments establishing these hypotheses and using them to exclude additional points are given in prose.
