# Exact simplicial homology certificates

The loop $z=[3,4]-[3,5]+[4,5]$ on the six-vertex real projective plane
illustrates what a rank calculation can miss. Twice this loop bounds a
chain of ten triangles. The loop itself pairs to one with a cochain
that vanishes on every boundary modulo two. Its integral homology class
therefore has order exactly two.

The [certificates](data/complexes.jsonl) include that filling and cochain,
the oriented boundary matrices and both changes of basis for each Smith
normal form. The verifier reconstructs the simplices from their facets
and checks the evidence using integers and rational numbers. A separate
C11 engine compares scalar, AVX2 and AVX-512F computations on 4,120
labelled complexes.

Run the default `check` target in the [Makefile](Makefile) to reproduce
the results offline. The [reproduction guide](TESTING.md) describes the
build requirements, mutation tests and benchmarks.

## Surfaces and attaching maps

All groups here use ordinary, unreduced homology. Each row in this table
has $H_0=\mathbb Z$. The two Betti columns list degrees zero through two.

| Triangulation | Vertices, edges, faces | $\chi$ | Integral $H_1$ | Integral $H_2$ | Over $\mathbb Q$ | Over $\mathbb F_2$ |
|---|---|---:|---|---|---|---|
| Tetrahedron boundary | 4, 6, 4 | 2 | 0 | $\mathbb Z$ | 1, 0, 1 | 1, 0, 1 |
| Octahedron boundary | 6, 12, 8 | 2 | 0 | $\mathbb Z$ | 1, 0, 1 | 1, 0, 1 |
| Icosahedron boundary | 12, 30, 20 | 2 | 0 | $\mathbb Z$ | 1, 0, 1 | 1, 0, 1 |
| Torus | 7, 21, 14 | 0 | $\mathbb Z^2$ | 0 | 1, 2, 1 | 1, 2, 1 |
| Real projective plane | 6, 15, 10 | 1 | $\mathbb Z/2$ | 0 | 1, 0, 0 | 1, 1, 1 |
| Klein bottle | 9, 27, 18 | 0 | $\mathbb Z\oplus\mathbb Z/2$ | 0 | 1, 1, 0 | 1, 2, 1 |
| Möbius band | 5, 10, 5 | 0 | $\mathbb Z$ | 0 | 1, 1, 0 | 1, 1, 0 |
| Dunce hat | 13, 39, 27 | 1 | 0 | 0 | 1, 0, 0 | 1, 0, 0 |
| Disc attached with degree 2 | 10, 27, 18 | 1 | $\mathbb Z/2$ | 0 | 1, 0, 0 | 1, 1, 1 |
| Disc attached with degree 3 | 13, 39, 27 | 1 | $\mathbb Z/3$ | 0 | 1, 0, 0 | 1, 0, 0 |
| Disc attached with degree 6 | 22, 75, 54 | 1 | $\mathbb Z/6$ | 0 | 1, 0, 0 | 1, 1, 1 |

The catalogue also covers every hollow simplex $\partial\Delta^{d+1}$
for $0\le d\le5$. The tetrahedron supplies $d=2$ and the two points of
$S^0$ have $\beta_0=2$. For $d>0$ the only non-zero Betti numbers are
$\beta_0=\beta_d=1$. The three triangulations of $S^2$ all give $\chi=2$.

[Surface checks](verify_spaces.py) examine vertex links, boundary curves
and orientation constraints across shared edges. The torus uses two cyclic
orbits of seven triangles. Identifying antipodes on the icosahedron gives
the projective plane. Both triangulations attain the vertex lower bound
from $3(f_0-\chi)=f_1\le\binom{f_0}{2}$ for a closed triangulated surface.

For the dunce hat the verifier reads the attaching word $aa a^{-1}$
back from the collar of a triangulated disc. The map of the circle has
degree one, so it is homotopic to the identity and its mapping cone is
contractible. Every edge lies in two or three triangles. There is no free
face with which to start a collapse. Using only positive laps gives the
three degree examples in the table.

## What the algebra certifies

The verifier checks all 67 boundary maps of the 16 complexes, including
both zero end maps. It multiplies adjacent matrices over the integers and
checks every entry of $U\partial_k V=D_k$. Fraction-free elimination gives
$\det U,\det V\in\{-1,1\}$. The positive diagonal entries divide their
successors, and all remaining entries vanish.

Write $r_k$ for the rank over a field. The dimension formula and cancellation
of consecutive ranks give

$$
\beta_k=f_k-r_k-r_{k+1},\qquad
\sum_k(-1)^k f_k=\sum_k(-1)^k\beta_k .
$$

Independent row elimination checks all 51 degrees over $\mathbb Q$,
$\mathbb F_2$ and $\mathbb F_3$. The torsion of $H_k$ is the torsion of
$\operatorname{coker}\partial_{k+1}$ because the quotient by $H_k$ is
$\operatorname{im}\partial_k$, a free abelian group. Each Smith factor
$q>1$ gives a cycle $z$, a chain $w$ and a functional $h$ satisfying

$$
\partial z=0,\qquad \partial w=qz,\qquad h(z)=1,\qquad
h\partial_{k+1}\equiv0\pmod q .
$$

If $nz$ bounds, evaluation by $h$ forces $q$ to divide $n$.
The five witnesses therefore establish exact orders.

For each prime tested, let $t_k$ count factors in $H_k$ divisible by $p$.
The universal coefficient formula adds $t_k+t_{k-1}$ to the rational
Betti number in degree $k$. On the projective plane the rank of
$\partial_2$ falls from ten to nine modulo two. This accounts for the
extra class in each of degrees one and two. Rational ranks lose torsion.
For a surface already known to be closed and connected, rational top
homology still detects orientability.

## Signs and numerical rank

**Reversing a face preserves the chain identity.** It negates an entire
column of $\partial_2$. In higher dimensions the same basis change
negates the corresponding row of $\partial_3$. Changing just one
incidence sign leaves a residual of $+2$ and $-2$ at the edge endpoints.
Replacing both matrices by unsigned incidences gives $2$ at all three
vertices. These errors disappear modulo two. The [sign table](data/signs.jsonl)
covers 270 whole-face reversals, 810 individual sign errors and 270 unsigned
products.

The [binary32 certificates](data/spectral.jsonl) isolate a second source of
rank loss. Integral changes of basis on the three disc examples preserve
the Smith factors and alter the singular values. In each case the exact
smallest singular value exceeds the exact tolerance. Correct rounding to
binary32 makes them equal under the specified rule, and a strict comparison
drops one rank.

| Final Smith factor | Shape of $\partial_2$ | Exact rank | Rank over $\mathbb F_2$ | Threshold rank | Binary32 word shared by the minimum and threshold |
|---:|---:|---:|---:|---:|---|
| 2 | 27 × 18 | 18 | 17 | 17 | `0x3ddd5ee9` |
| 3 | 39 × 27 | 27 | 27 | 26 | `0x3d5b0598` |
| 6 | 75 × 54 | 54 | 53 | 53 | `0x3e80df0f` |

The [rounding proof](TESTING.md#the-rank-threshold) concerns these
specific bases and the stated rank rule. The matrices in the original
simplex bases have entries in $\{-1,0,1\}$.

## Native verification

The [native kernels](native/kernels.c) combine signed integer columns,
eliminate bit-packed binary columns and count subcomplex memberships.
For each cover $K=A\cup B$, they check Euler characteristic and the
Mayer–Vietoris dimension formula in every degree. The [independent
calculation](corpus.py) constructs connecting classes directly from
cycles. The 258 filtrations and 16 named examples give 13,515 degree
checks, with connecting ranks summing to 6,169.

[Apache-2.0 licence](LICENSE) · `WEIGHTS=0`
