# Why the dimension bounds differ

The diagram with three arms of lengths 1, 2 and 6 has ten vertices.
Every edge has order 3. Eliminate each arm towards the centre in the
unit Gram matrix and the last diagonal entry is

$$
\frac12\left(\frac12+\frac13+\frac17-1\right)=-\frac1{84}.
$$

Shorten the long arm by one and this entry vanishes. Lengthen it by
one and a *proper* subdiagram already has a negative direction. This
distinguishes three questions that can otherwise look like the same
spectral calculation.

## Why does a single negative direction matter?

Take any ordered basis of facet normals. A change of basis acts on its
Gram matrix by congruence. Sylvester inertia is invariant even though
the individual eigenvalues need not be. The negative direction supplies
the time axis of hyperbolic space. For unit normals forming a basis, the
opposite vertices are the negative dual basis. The norm of vertex ray
$i$ is a principal cofactor divided by the determinant. Deleting one
node can therefore tell us whether the vertex is inside the ball, on
its boundary, or beyond it.

The determinant alone loses the number of negative directions. Even
the right inertia of the whole matrix leaves the volume undecided.
For example, the four-node diagram with every label 4 has inertia
$(3,1,0)$, and every three-node deletion still has a negative
direction. The corresponding intersection reaches an open patch of the
ideal sphere.

## Why are the permitted deletions so restrictive?

Write $G=I-B$ with $B$ nonnegative. In a connected graph its largest
eigenvalue has a strictly positive eigenvector. At spectral radius one a
kernel vector of the form is therefore positive on the whole component.
Adjoining even a single neighbour makes the form negative on a small
perturbation of that vector. Any connected affine obstruction must
already occupy a whole vertex deletion if the volume is finite.
Compactness disallows even this last equality.

That is the mechanism behind the [finite searches and higher-rank
proof](SIMPLEX.md). Compact diagrams reach rank five. Allowing equality
in the link test admits three rank-ten diagrams, including the arm
example above. Eight local obstructions in [the controls](data/controls.txt)
and a graph argument reduce the entire tail from rank twelve onwards to
spherical and affine possibilities. Rank eleven is exhausted separately.
The sharp dimension limits **4** and **9** concern simplices.

## Why does an ideal vertex have finite volume?

Sending the ideal point to infinity turns its link into a bounded
Euclidean polytope. A horizontal slice at height $y$ contributes a
fixed Euclidean cross-section times $y^{-n}\,dy$. The integral converges
at infinity. In the [lattice examples](VINBERG.md), the last dual ray
has norm $n-9$ for $n\ge3$. At nine it becomes a second cusp.
At ten the same walls would leave an open patch at infinity, and the
root search would have to continue. This calculation says nothing about
the existence of a larger reflective chamber system there.

An interior timelike point survives removal of a wall. So does the
interior point of every complete chamber. The discriminating observation
is a **null** direction satisfying all remaining inequalities strictly.
It persists under small angular changes. The puncture experiments supply
both vectors and test the missing wall against both.

There is a related distinction for the [two tetrahedra](IDEAL.md).
An edge product detects local closure around an edge. A peripheral loop
can still dilate a horosphere. The incomplete example over
$\mathbb Q(\sqrt{-7})$ closes both edges and has multiplier 2 on a
two-step cusp loop. Completeness of the regular solution uses all five
fundamental loops of the dual graph of the cusp triangulation.

## Why can a general polytope evade the simplex bound?

Once there are more than $n+1$ facets, the Gram matrix of a spanning
set of normals has a kernel from linear dependencies. A single facet
deletion may leave the entire Lorentz space spanned. The simplex test
has lost its geometric interpretation. One can still exploit the
statistics of low-dimensional faces.

Here is one piece of the averaging argument. A compact acute-angled
Coxeter polytope is simple. Let $f_i$ count its faces, and let $h_j$
be the nonnegative symmetric h-vector of its simplicial dual. Counting
vertex and two-face incidences gives the mean polygon size

$$
 A=\binom n2\frac{f_0}{f_2}
  =\binom n2\frac{\sum_j h_j}{\sum_j\binom{n-j}{2}h_j}.
$$

Pair terms $j,n-j$ using Dehn–Sommerville symmetry. The paired mean
of the binomial coefficients is smallest at the centre. For $n\ge4$
the endpoint terms force strict inequality, giving

$$
 A < \begin{cases}
 4(n-1)/(n-2) & n\text{ even},\\
 4n/(n-1) & n\text{ odd}.
 \end{cases}
$$

Large dimensions force many small faces. For example, in a compact
right-angled polytope all polygon angles are right angles. Hyperbolic
area $(k-2)\pi-\sum\theta_i>0$ forces $k\ge5$, already impossible
for $n\ge5$ by the displayed estimate. Other Coxeter angles permit
triangles and quadrilaterals. A general proof needs restrictions on the
spherical links and incidences of those small faces. Ideal vertices can
also be nonsimple, so the compact calculation cannot simply be reused.

The classical broader bounds are **external results** here. Nikulin's
face estimates and Vinberg's analysis of the configurations of faces
give the compact obstruction in dimensions at least 30. Prokhorov's
finite-volume obstruction starts at dimension 996. Thus 29 and 995
are upper bounds, with no assertion of sharpness. The programs certify
neither of these general theorems. Relevant classical works include
E. B. Vinberg, *The absence of crystallographic groups of reflections
in Lobachevskii spaces of large dimension*, and M. N. Prokhorov,
*Absence of discrete groups of reflections with a noncompact fundamental
polyhedron of finite volume in a Lobachevskii space of high dimension*.

## Where the argument stops

Gauss–Bonnet in dimension two converts angular deficit into area. More
generally for a finite-volume hyperbolic manifold in even dimension
$2m$, with sectional curvature $-1$, the Euler characteristic is

$$
 \chi=(-1)^m\,2\,\mathrm{vol}(M)/\mathrm{vol}(S^{2m}).
$$

In odd dimension it vanishes, including for a compact core with flat
cusp boundary by doubling. For reflection groups the corresponding
statement uses the rational orbifold characteristic, or a torsion-free
finite cover divided by its degree. The sign is a consistency condition.
It does not force either numerical simplex bound. Those depend on
inertia, the positive extremal eigenvector, and the discrete permitted
angles. Changing the angle alphabet changes the combinatorial question.

**N0** covers the classical results, their exact rederivations and the
standard geometric inputs. **N1** describes the engineering contribution
of this package, a common witness format with independent elimination,
enumeration, cone and holonomy checks and executable counterexamples.
No priority claim is made for a theorem, diagram, manifold or algorithm.
