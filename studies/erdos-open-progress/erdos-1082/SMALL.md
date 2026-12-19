# Rounding without preprints and the hyperbola case

Here \(k\) counts the distinct positive pair distances. The hyperbola proof below is self-contained, including the small orders. Only the separate rounding argument for arbitrary sets uses the classical convex-polygon theorem.

## Six points require three distances

Among four planar points all distances cannot be equal. For an edge of length \(d\) the two equilateral completions are \(\sqrt3 d\) apart.

Suppose six points with no three collinear have distances \(d<D\). Every endpoint of a diameter is a vertex of the convex hull, by the supporting tangent to the closed disk of radius \(D\) centered at the other endpoint. If some point is interior, the other five lie on the circle of radius \(d\) around it. Each of the five sees at most two of the other four at each distance by circle intersection, hence exactly two at \(d\). These are the two rotations by \(\pm60^\circ\) around the center. The five points would contain an orbit of size six, impossible.

Otherwise the six form a strictly convex hexagon. In any convex quadrilateral the sum of the diagonals strictly exceeds either sum of opposite sides, by applying the triangle inequality at the crossing. Thus two diameter edges with no common endpoint must cross, and two shortest edges cannot cross. Number the vertices cyclically from zero through five. Two different chords with the same endpoint sum modulo six are disjoint and do not cross. Indeed, in the regular hexagon they are parallel, since the normal to a chord has angle equal to the mean of the endpoint angles modulo \(\pi\). The crossing order depends only on the cyclic order. Thus there are at most six diameters.

The remaining at least nine edges of length \(d\) are noncrossing and extend to a triangulation, by including boundary edges and cutting any remaining convex faces into triangles. A hexagon triangulation has exactly nine edges, since each cut increases the face count by one and there are four triangles by angle sum. Thus all triangles are equilateral. The interior angles at the six vertices are positive multiples of \(60^\circ\) strictly below \(180^\circ\), and sum to \(720^\circ\). All must be \(120^\circ\). But some triangle has at least two boundary sides, since the six boundary sides belong to just four triangles. Their common vertex has angle \(60^\circ\), a contradiction.

## An elementary obstruction on a hyperbola

Put a real nondegenerate hyperbola in principal-axis form
\[
 x^2/a^2-y^2/b^2=1,\qquad a,b>0.
\]
No line meets it more than twice. Indeed vertical lines give a quadratic in \(y\), and substitution of \(y=mx+c\) never gives an identically zero polynomial in \(x\) since the constant term after subtracting 1 is negative. The four- and six-point observations already settle orders 4 through 7.

Split the hyperbola into the group where \(xy\ge0\) and the remaining group. In the latter reflect \(y\mapsto-y\) for purposes of ordering. In each group the negative branch has \(x=-a\sqrt{1+y^2/b^2}\) with \(y\le0\), and the positive branch has \(x=a\sqrt{1+y^2/b^2}\) with \(y\ge0\). Order by increasing \(y\), breaking ties by increasing \(x\). Then both coordinates are nondecreasing.

Let \(m=\lfloor n/2\rfloor\ge4\) and suppose \(k\le m-1\). On each chain chord lengths increase strictly under proper interval enlargement, since nonzero step vectors in a common quadrant have nonnegative dot products. A chain thus has at most \(m\) points, by the chords from its first point. Hence \(n=2m\), both chains have exactly \(m\) points, and \(k=m-1\). Every interval can be placed in a nested sequence with index gaps 1 through \(m-1\), by deleting or adding endpoints. Its chord therefore has distance rank equal to its gap.

Take any four consecutive points \(p_0,p_1,p_2,p_3\) in either chain. The steps have common length \(d\), the global minimum. The two turns have equal absolute angle by equality of the gap-two chords. Their angle is nonzero by noncollinearity. Measure each step's direction by its angle from the positive \(y\)-axis toward the positive \(x\)-axis, in \([0,\pi/2]\), ordered by the slope \(\Delta x/\Delta y\) with horizontal slope interpreted as infinity.

* **One branch.** On the negative branch these slopes strictly decrease and on the positive branch strictly increase by strict concavity and convexity respectively. Thus the two turns have the same sign. The rigid motion taking the first step as a directed segment to the second takes the second to the third. Its nonzero rotation angle gives a fixed center, so the four points lie on a circle. Parametrize this single branch by
  \[
    x=\varepsilon\frac a2(u+u^{-1}),\qquad
    y=\varepsilon\frac b2(u-u^{-1}),\qquad
    u=|x|/a+|y|/b\ge1,
  \]
  with fixed sign \(\varepsilon=\operatorname{sgn}x\). Substitution in the circle equation \(x^2+y^2+Ax+By+C=0\) and multiplication by \(u^2\) gives a quartic with leading and constant coefficients both \((a^2+b^2)/4\). Its four distinct roots from these points must have product 1. They are all at least 1 and at most one equals 1, a contradiction.
* **Both branches.** The single step going from the negative to the positive branch has slope strictly above \(a/b\), since \(|x|>(a/b)|y|\) at both endpoints, while same-branch slopes are strictly below \(a/b\) by differentiation. If the crossing step is first, the next two slopes strictly increase. If it is last, the preceding two strictly decrease. If it is in the middle, its slope is greatest. In every case the two turns have opposite signs, so the first and last steps agree as vectors. The resulting parallelogram has center \(O=(p_0+p_3)/2=(p_1+p_2)/2\). Writing its vertices as \(O\pm u,O\pm v\) and subtracting each opposite pair of hyperbola equations gives \(O_x u_x/a^2-O_y u_y/b^2=0\) and the corresponding equation for \(v\). As \(u,v\) are independent, \(O=0\). Thus the middle pair \(p_1,p_2\) are antipodal and the crossing step must be the middle step.

Consequently the two chains each contain a pair of opposite points of norm \(d/2\). Reflection preserves this conclusion on returning to the original coordinates. A point from the first pair and one from the second are distinct and not antipodal, so their distance is strictly less than \(d\). This contradiction proves \(k\ge\lfloor n/2\rfloor\), including \(n=8\).

## Rounding for arbitrary sets with no three collinear

For \(n\ge4\), write \(H\) for the hull size. The classical Altman bound for a convex polygon gives \(H\le2k+1\). For row entries \(m_{pi}\) counting neighbors of \(p\) at each of the \(k\) distances, write \(E=\sum_{pi}(m_{pi}-3)_+\). Counting pairs about each apex and using at most two apices per base gives
\[
 n(3k-n+1)\ge E+\sum_{pi}c(m_{pi}),\qquad
 c(j)=\binom j2-2j+3-(j-3)_+.
\]
Here \(c\ge0\) on nonnegative integers and \(c(0)=3\). Hence \(n\le3k+1\). Equality is impossible since then at least \(n-H\ge k>0\) rows have an empty diameter column. If \(n=3k\), each such row also contributes at least \(n-1-3(k-1)=2\) to \(E\), from its remaining \(k-1\) columns. Therefore
\[
 3k\ge5(n-H)\ge5(k-1),
\]
forcing \(k\le2\). The only remaining order is six, settled above. This proves \(3k\ge n+1\) without assuming a preprint.
