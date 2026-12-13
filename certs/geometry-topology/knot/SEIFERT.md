# From oriented crossings to a Seifert form

The input here is a checked, one-component oriented diagram. A crossing
`(s,a,b,c,d)` lists the ports counterclockwise, starting with the incoming
underpass. The crossing sign is the sign of the projected determinant of
the under tangent followed by the over tangent. Linking uses half the signed
sum of crossings between the two curves. The positive braid trefoil has
signature $-2$ in this convention.

## Disks and bands

Oriented smoothing sends $b\to c$ and $a\to d$ at a positive crossing,
$a\to b$ and $d\to c$ at a negative one. In either list the first arc
has the crossing center on its left, the second on its right. Follow the
resulting permutation of edge labels. Each cycle is a Seifert circle, with
a cyclic list of band ends in boundary orientation.

Fill each circle by an oriented disk, with enclosing disks higher than
enclosed disks in the projection. The collars descend to the diagram and
a half-twisted band restores each original crossing. This is the usual
Seifert surface. Its spine has one vertex per disk and one edge per band,
directed here from a left attachment to a right attachment. The sides are
measured while following the boundary. They also describe the sides of
the circle on which the incident bands lie **in the projection**.

For $n>0$ crossings and $r$ disks the rank is $d=n-r+1=2g$ for this
particular surface. The genus of this surface need not be minimal. Accept
tree edges greedily in input order. Each remaining edge, followed by the
tree path back to its tail, gives a cycle $x$ with coefficients in
$\{-1,0,1\}$. These cycles are an integral basis since each has a unique
non-tree edge with coefficient $+1$. The two programs recover them by
tree search and by integrating edge vectors along the forest, respectively.
A crossing-free knot has a single disk and an empty matrix.

## Pairing in the cycle basis

Use $V(x,y)=\operatorname{lk}(x^+,y)$ where the push is in the positive
normal direction. In an oriented local disk chart, pushing $x$ from
below $y$ to above it changes the linking sum divided by two by minus
the oriented intersection sign. Pushing $x$ negatively is equivalent to
pushing $y$ positively. Thus

$$V(x,y)-V(y,x)=-I(x,y).$$

At the $i$-th attachment around a disk, write $a_i,b_i$ for the flows
of $x,y$ **out** of that disk, reversing the coefficient at the head of
an edge. The contribution to $I$ is

$$\frac12\sum_{i<j}(a_i b_j-b_i a_j).$$

Indeed each flow sums to zero, so rotating the list changes nothing.
For two disjoint endpoint pairs the formula gives zero for noninterleaved
chords and the oriented sign for interleaved chords. For shared ends,
average the two parallel perturbations along the common bands. They
have the same global intersection number. At each tied pair their two
orders cancel in the average, giving precisely the strict inequality
in the sum. This argument also applies when the curves agree along
several consecutive edges.

Two further local computations determine the individual entries.

* A simple circuit lies in a single complementary region of the smoothed
  circles. At each circle both incident edges of the circuit must be on
  the same side, since its return path avoids that circle. For two
  circuits in the same region, discard unused bands and look at the
  region on the projection sphere. Its boundary disks can be flattened
  on the complementary caps. In particular, an enclosing disk can be
  moved over the top of the picture to the outer cap. In the sum of
  the positive and negative push-offs the disk intersections cancel.
  On a common band, parallel copies of the oriented core give one
  crossing of opposite sign to the original boundary crossing, whose
  two strands run in opposite directions along the band. Reversing
  either core reverses this contribution. Hence
  $$V(x,y)+V(y,x)=-\sum_e s_e x_e y_e.$$
  The same formula gives zero for disjoint regions with no shared disk,
  since a separating circle splits those two curves.
* Distinct regions incident on one disk meet only there. The two pieces
  lie on opposite sides of a sphere through that disk, obtained by
  closing its collar around the enclosed pieces. For counterclockwise
  boundary, the positive normal points up and the enclosed region is
  below the disk. For clockwise boundary, both the normal and the side
  labels reverse. In either case the circuit using **right** attachments
  can be pushed positively into its own ball, away from the circuit
  using left attachments. The right-to-left entry is therefore zero.
  The skew difference determines the other entry. This triangular term
  matters for nested Seifert circles.

Both formulas refer to signed crossings, including on nonalternating
diagrams. No table of signatures, genera or Alexander polynomials enters
the calculation.

## Exact polynomial and signature checks

The intersection determinant $\det(V-V^T)$ must be one. With $g=d/2$,
the normalized polynomial is
$\Delta(t)=t^{-g}\det(tV-V^T)$.
The checker requires reciprocity and $\Delta(1)=1$. Substituting
$z=t^{1/2}-t^{-1/2}$ expands $z^{2k}$ with coefficients
$(-1)^j\binom{2k}{j}$ on $t^{k-j}$, so removing highest powers in
descending order gives the unique Conway polynomial. The integer
determinant of $V+V^T$ is $(-1)^g\Delta(-1)$.

Python uses fraction-free elimination and integer finite differences.
For the signature it diagonalizes $V+V^T$ by congruence with positive
rescalings of Schur complements. A zero diagonal pivot is replaced by
a sum or difference of two basis vectors with nonzero pairing.

C independently checks the matrix entries against the diagram. It also
recovers the ordinary Wirtinger arcs from underpass to underpass and
uses a second determinant. In the abelianized Fox relation, write $a,c$
for the incoming and outgoing under-arcs and $b$ for the over-arc. The
positive row is $ta-c+(1-t)b$. For a negative crossing interchange
$a,c$ (equivalently clear the inverse power by a unit). Remove the last
row and column, compute its determinant, strip the lowest power and
normalize the sign at one. It must match the Alexander coefficients up
to the corresponding unit. The crossing-free case uses the unit
polynomial directly.

For the signature, C computes the characteristic polynomial of $V+V^T$.
All roots are real and none is zero. Descartes' sign variation count is
exact here. Applying the bound at $x$ and $-x$ gives upper bounds for
positive and negative root counts whose sum is at most the degree,
already attained by the real roots. Zero coefficients are omitted.

### Integer bounds for the C verifier

For each matrix pencil of size $m$ the verifier evaluates at $0,\ldots,m$
in each of four prime fields, interpolates by divided differences, then
uses centered Chinese remainders. The primes are
$1000000007,1000000009,998244353,1004535809$. Each exceeds $2^{29}$ and
is less than $2^{30}$. The modulus therefore exceeds $2^{116}$ and fits
below $2^{120}$. Products of differences of two signed residues by one
residue fit signed 64-bit arithmetic. The CRT accumulator and each update
fit signed 128-bit arithmetic.

Here $n\le20$, $d$ is even and $d\le18$, since a crossing connects
different disks. C checks $|V_{ij}|\le r=n+1-d$ before evaluation.
A simple circuit uses at most $r$ edges and visits at most $r$ disks,
so the pairing formulas also imply this bound. By the determinant
expansion, a bound for every coefficient of either surface pencil is

$$d!\,(2(21-d)+1)^d < 2^{104}
\qquad (d=0,2,\ldots,18).$$

Indeed the coefficient absolute sum of each entry is at most $2r+1$,
and the largest bound in this finite range is $18!\,7^{18}$. For
the Fox pencil each entry has coefficient absolute sum at most two,
even with repeated arcs. Its bound is $19!\,2^{19}<2^{76}$. Thus the
reconstruction has no modular ambiguity. The C check of the Conway
substitution uses integer binomial expansion of degree at most 18
directly.
