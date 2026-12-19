# Interior points and the second-largest distance

Let \(P\) be a finite planar set with two-dimensional convex hull, diameter \(D\), and at least two positive distances. Denote the second-largest distinct distance by \(r<D\). An interior point means a point of \(P\) strictly inside its convex hull.

**Lemma.** At most one interior point has three or more neighbors at distance \(r\). If such a point exists, it is the unique center of a smallest closed disk containing \(P\).

The exception can occur even with no three collinear. An equilateral triangle of circumradius \(r\) together with its center has precisely the two distances \(r,\sqrt3r\).

**Proof.** Fix such an interior point \(p\) and translate it to the origin. Every diameter endpoint is a hull vertex, since the disk of radius \(D\) around the opposite endpoint contains \(P\) and has a tangent at this endpoint meeting the disk only there. Hence every site lies in the radius-\(r\) disk around the origin. Write \(U=\{x\in P:|x|=r\}\).

If \(0\in\operatorname{conv}U\), take weights \(w_x\ge0\) summing to one with \(\sum_{x\in U}w_xx=0\). For any candidate center \(c\),
\[
 \max_{x\in P}|x-c|^2
 \ \ge\ \sum_{x\in U}w_x|x-c|^2
 \ =\ r^2+|c|^2 .
\]
Thus the origin is the unique minimizing center, proving the assertion in this case.

Otherwise \(U\) lies in an open semicircle. Indeed, a closest point \(v\ne0\) of \(\operatorname{conv}U\) to zero satisfies \(v\cdot x\ge |v|^2>0\) for each \(x\in U\), by minimizing along the segment from \(v\) to \(x\). Pick three elements \(x,y,z\) in angular order in that semicircle. Let their successive angular gaps be \(\alpha,\beta>0\), so \(\alpha+\beta<\pi\). Both shorter chords have length strictly less than \(|x-z|\le D\) and hence at most \(r\). From the chord formula,
\[
 \alpha\le\pi/3,\qquad \beta\le\pi/3 .
\]
Since zero is interior, there exists a site \(q\) with \(q\cdot y<0\). Otherwise the hull lies in a closed half-plane through zero. The identity
\[
 y=\frac{\sin\beta}{\sin(\alpha+\beta)}x+
   \frac{\sin\alpha}{\sin(\alpha+\beta)}z
\]
implies \(q\cdot x<0\) or \(q\cdot z<0\). Reverse the order if necessary so \(q\cdot x<0\). For each \(u\in U\) with \(q\cdot u\le0\), the squared distance \(|q-u|^2=|q|^2+r^2-2q\cdot u\) strictly exceeds \(r^2\) since \(q\ne0\). Thus \(|q-x|=|q-y|=D\).

Equality of those distances gives \(q\perp(x-y)\). The nonzero vector \(x+y\) is also perpendicular to \(x-y\), and its dot product with \(y\) is positive. Hence \(q\) points opposite to \(x+y\). The angle from \(x+y\) to \(z\) is \(\alpha/2+\beta\le\pi/2\), so \(q\cdot z\le0\). This forces \(|q-z|=D\) as well. The three distinct points \(x,y,z\) on a circle are noncollinear, so they cannot have both \(q\) and zero as circumcenters. This excludes the open-semicircle case and completes the proof.

## Consequences for the excess budget

Now assume no three collinear. Let \(n=|P|\), \(k\) be the number of distances, \(H\) the number of hull vertices, \(d=3k-n\), and \(e_p=\sum_i(m_{pi}-3)_+\) for the row multiplicities \(m_{pi}\). Exactly \(n-H\) points are interior. For every such point the empty diameter cell gives
\[
 n-1\le 3(k-1)+e_p,\qquad e_p\ge (2-d)_+ .
\]
Except for at most one of them, the second-largest cell has multiplicity at most two. For those rows
\[
 n-1\le 3(k-2)+2+e_p,\qquad e_p\ge (3-d)_+ .
\]
After deleting **any** \(j\) rows let \(h=(n-H-j)_+\). The remaining excess is at least
\[
 (h-1)_+(3-d)_+ + \mathbf 1_{h>0}(2-d)_+ . \tag{1}
\]
One may replace \(h\) by \((n-2k-1-j)_+\) by Altman's convex-polygon bound, since the right side is nondecreasing in \(h\).

In particular for \(d=1\) the remaining excess is at least \(2h-1\) when \(h>0\), and for \(d=2\) it is at least \((h-1)_+\). For \(d\ge3\) these bounds alone give zero. For the sorted excesses \(e_{(1)}\ge\cdots\ge e_{(n)}\), add (1) to any proved lower bound on \(\sum_{i=1}^j e_{(i)}\). The sum cannot exceed \(d(n+2)+3\) by [the incidence budget, equation (1)](baseline/hull/BOUND.md). Equivalently, in the descending real threshold formulation, take \(j\) to be the number of deleted rows and apply (1) to the retained rows. This charges disjoint sets of rows. It does not count the empty diameter penalty again, as that penalty was taken from \(c(0)\), while (1) here lower-bounds the separate excess term \(E\).

For example, at \((n,k)=(208,70)\), the hull bound leaves at least 67 interior points, so for \(j\le66\) the prefix excess can be at most \(423-(66-j)=357+j\). This is a necessary constraint on any proposed prefix table, with no assumption that the exceptional center actually occurs.
