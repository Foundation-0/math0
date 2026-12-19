# Two flips, two edge cycles and one complete cusp

## Identifying the manifold

Use a once-punctured torus with all lattice points removed from its plane cover.
Write $a=(1,0), b=(0,1), c=a+b, d=c+b, e=c+d$. Start with edge
directions $a,b,c$. Flipping $a$ to $d$, then $b$ to $e$, gives
$c,d,e$. The bottom-to-top identification has columns $c,d$, so its
matrix is

$$
M = \begin{pmatrix}1&1\\1&2\end{pmatrix}
  = \begin{pmatrix}1&0\\1&1\end{pmatrix}
    \begin{pmatrix}1&1\\0&1\end{pmatrix}.
$$

This uses the classical identification of the figure-eight exterior with
the punctured-torus bundle of two opposite Dehn twists about curves
intersecting once. One description of its fiber is the plumbing of a
positive and a negative Hopf band. The twists act by the two displayed
shears. Reversing the bundle parameter changes the monodromy to its
inverse. This topological identification is an input. The checks below
start with that specific bundle and do not use a manifold census.

Layer a positively ordered tetrahedron over each flip. The four lifted
vertex labels in the plane are respectively $(0,a,c,-b)$ and
$(0,b,-c,d)$. Faces opposite vertices 0 and 1 lie above each flip.
Match the upper faces of the first tetrahedron to the lower faces of
the second by lattice translation. Match its lower faces to the upper
faces of the second using $M$ followed by translation. The table
records the image of each label, including the missing label.

| Face of first | Face of second | Permutation |
|---:|---:|:---|
| 0 | 3 | 3 0 1 2 |
| 1 | 2 | 1 2 3 0 |
| 2 | 0 | 1 3 0 2 |
| 3 | 1 | 2 0 3 1 |

All four permutations are odd. Python reconstructs the table from the
lifts. C fixes this gluing and takes equivalence classes of all 24
oriented edge ends. Python follows face transitions around each edge,
checking the return of both endpoints.

## Cross-ratios and the edge condition

Each shape is a primitive triple $(a,b,c)$ for
$z=(a+b\sqrt{-D})/c$ with $b,c>0$, $D\in\{3,7\}$, in the upper half-plane.
For opposite edges 01/23, 02/13 and 03/12 use respectively

$$
z,\qquad z'=1/(1-z),\qquad z''=(z-1)/z.
$$

The first edge class has 01, 02, 13 from the first tetrahedron and
02, 13, 23 from the second. The other class takes the remaining edges.
Thus the products are $z_0(z'_0)^2 z_1(z'_1)^2$ and
$z_0(z''_0)^2 z_1(z''_1)^2$. For the supplied shapes
$z_0=z_1=\omega=(1+\sqrt{-3})/2$, all parameters equal $\omega$.
Each product equals one. A product of one alone permits multiple turns.
Every parameter has argument in $(0,\pi)$, so counting transitions from
positive to nonpositive imaginary part of the running product counts
crossings of the negative real axis. Each edge winds exactly once.
No point of an edge is reversed or has a cone singularity.

## Developing the cusp

At tetrahedral vertex $v$ give corners $v\oplus1,v\oplus2,v\oplus3$
the coordinates $0,1,z$, where $\oplus$ is bitwise exclusive or.
These relabelings belong to the Klein four group and preserve the
ordered cross-ratio for arbitrary positive shapes. An edge of the dual
graph is a glued triangle side. Number these from 0 through 11 in order
of the first tetrahedron's face $f$, then incident vertex $v\ne f$.
An ordered pair of side endpoints $(x,y)$ in the old chart and
$(u,w)$ in the new determines the exact transition

$$
t \longmapsto x+\frac{y-x}{w-u}(t-u).
$$

The dual graph is connected on eight triangles. The link has 12 sides
after gluing and four corners, one for each oriented edge class.
Together with orientability and the edge check this gives a torus of Euler
characteristic zero. Root the development at vertex 0 of tetrahedron 0.
The seven sides numbered 1, 2, 3, 4, 5, 7 and 9 form a spanning tree.
Each chord is crossed from the first tetrahedron to the second, using
the tree to get there and back.

| Chord | Side sequence from root | Linear part | Translation |
|---:|:---|:---:|:---:|
| 0 | 3 1 4 7 0 5 2 9 | 1 | $4\omega$ |
| 6 | 6 3 | 1 | $-1$ |
| 8 | 9 2 8 9 | 1 | $-1$ |
| 10 | 3 1 4 7 10 5 2 9 | 1 | $-1+4\omega$ |
| 11 | 3 1 11 4 1 3 | 1 | $-1$ |

These five loops generate the dual graph's fundamental group.
Filling in the link corners can only add relations. Hence all peripheral
linear holonomies are trivial. The translations span
$\mathbb Z+2\sqrt{-3}\,\mathbb Z$, a lattice of index four in
$\mathbb Z[\omega]$. In particular the horospherical section is a
compact flat torus. The paired ideal faces, unbranched edge cycles and
complete cusp give the Poincaré gluing conditions for this triangulation.

Python develops the triangles along a breadth-first tree with fractions
and compares both endpoints on each chord. C multiplies homogeneous
affine maps along the displayed loops using integer pairs in
$\mathbb Z[\sqrt{-D}]$. Both take the gcd of the two-row determinants
of the periods in the basis $(1,\omega)$. The certificate gives the
two shape triples, four permutations and five period pairs, in table
order, followed by the radicand parameter $D$. The absolute value of
each field is bounded by eight.

### A control that passes the edges and fails completeness

Keep the permutations and set $s=\sqrt{-7}$,
$z_0=(3+s)/2$, $z_1=(3+s)/8$. These are positive tetrahedra.
Since $(1-z_0)(1-z_1)=-z_0/2$ and $z_1=z_0/4$,
the first edge product equals one. The second is its reciprocal.
Each edge angle is a positive multiple of $2\pi$ and the two
tetrahedra contribute $4\pi$ in total. Hence each edge makes one
turn.

The chord 6 loop goes out along side 6 and back along side 3. Its
linear holonomy is
$$
\frac{z_0}{(z_1-1)(1-z_0)}=2.
$$
The graph is unchanged, so the cusp check rejects these shapes before
comparing any claimed translations. This gives a genuine incomplete
solution over a second imaginary quadratic field.

## Dehn data

In the ordinary length-angle invariant, with angles taken modulo
$\pi\mathbb Q$, every dihedral angle here vanishes in the angle
factor. This also holds for rational-angle Coxeter simplices and is
independent of the horosphere choices used to truncate ideal edges.
For the ideal shapes the exterior-square boundary
$\sum_i z_i\wedge(1-z_i)$ vanishes directly because
$1-\omega=\omega^{-1}$. These are consequences of the exact solution.
They give neither a numerical volume nor a general scissors-congruence
classification.
