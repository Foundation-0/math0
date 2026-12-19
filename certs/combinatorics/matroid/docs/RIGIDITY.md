# Rigidity witnesses

For a bar $ij$ in dimension $d$, the rigidity row has block $p_i-p_j$
at vertex $i$, its negative at $j$ and zeros elsewhere. This is the
differential of half the squared bar length. Generic rank means rank over
the rational function field in the coordinates. A nonzero minor at one
integer placement gives a lower bound on generic rank. Upper bounds
require an argument valid for generic coordinates.

## Results

The counts inspect every induced vertex set of size at least two. An
arbitrary subgraph on that set can only have fewer bars. The planar bound
on $k$ vertices is $2k-3$. The spatial bound is $3k-6$ for $k\ge 3$ with
the simple-graph bound of one bar for a pair.

| Graph | Vertices | Bars | Full count bound | Vertex sets checked | Violations | Generic rank | Witness determinant |
|---|---:|---:|---:|---:|---:|---:|---:|
| Triangle | 3 | 3 | 3 | 4 | 0 | 3 | 1 |
| Complete graph $K_4$ | 4 | 6 | 5 | 11 | 1 | 5 | 4 |
| $K_{3,3}$ | 6 | 9 | 9 | 57 | 0 | 9 | −24 |
| Triangular prism | 6 | 9 | 9 | 57 | 0 | 9 | −4 |
| Desargues graph $G(10,3)$ | 20 | 30 | 37 | 1,048,555 | 0 | 30 | 492480 |
| Double banana in space | 8 | 18 | 18 | 247 | 0 | 17 | −2 |
| One bar moved | 8 | 18 | 18 | 247 | 0 | 18 | 2 |

## Plane

A Laman graph is sparse on all vertex sets and tight on the full set.
By Laman's theorem the generic planar bar matroid has precisely the sparse
edge sets as independent sets. The triangular prism consists of two
triangles joined by a matching. It is the six-vertex graph associated with
a Desargues configuration. The larger Desargues graph has an outer cycle
of length ten, ten spokes and inner edges of step three modulo ten.

Both verifiers compare exact rational ranks against sparsity ranks on all
1,096 edge masks of the four smaller graphs. Python maximizes the size of
a sparse subset by recursively deleting edges from dependent sets. C
greedily packs bars while checking every induced bound. For the 30 bars
of the larger graph, full row independence and sparsity each pass to
every subset, which proves all subset ranks at once.

These examples also admit direct generic upper bounds. The independent
sets already attain the number of rows at the witness placement. The
sole dependent planar edge set is all of $K_4$. Its two translations and
one rotation are independent at generic coordinates, giving rank at
most $8-3=5$. Removing any bar leaves a basis.

## Double banana

Take complete graphs on $\{0,1,2,3,4\}$ and $\{0,1,5,6,7\}$ and remove
bar $01$ from both. The first 17 rigidity rows have a nonzero minor at the
recorded points. The matching upper bound comes from seven polynomial
velocity fields. Use the three translations, rotations $e_a\times p_i$
about the three coordinate axes and one hinge motion. On vertices
$5,6,7$ the latter gives

$$
v_i=(p_1-p_0)\times(p_i-p_0).
$$

It is zero elsewhere. The same formula vanishes at vertices 0 and 1, so
each half moves rigidly. For each bar and each field the expression
$(p_i-p_j)\cdot(v_i-v_j)$ vanishes identically. The seven rows of
velocities have a minor of determinant −1 at the recorded placement.
They are therefore independent over the function field. Rank is at most
$24-7=17$ and the bar minor proves equality. This establishes a generic
counterexample to the sufficiency of Maxwell counts.

Python cancels coefficients in all 126 polynomial identities. C verifies
them by interpolation on all 2,925 nonnegative integer tuples of length
24 and total weight at most three. This is exact because each polynomial
has total degree at most three. In the basis
$\prod_i\binom{x_i}{a_i}$ indexed by those same tuples $a$, evaluation
ordered by increasing total weight is triangular with diagonal ones.

### A control with the same number of bars

Keep the coordinates and the first 17 rows. Replace bar 67 with bar 26.
The last bar now joins the two lobes. At the displayed placement, its
length differential on the hinge velocity is nonzero. All 247 vertex
bounds still pass, and the new 18-row determinant on column mask 393215
is 2. The number of rows bounds rank above by 18 at every placement.
This separates the effect of the joint from a mere shortage of bars.

## Reading the records

The prefix is `rig.<graph>.`. All indices start at zero. Arrays use
vertex order for coordinates and bar order for endpoint pairs.

| Suffix | Integer payload |
|---|---|
| `points`, `edges` | Flattened coordinate or endpoint arrays |
| `counts` | Number of vertex sets checked, violations, then tight-set counts by size from two to the vertex count |
| `minor` | Rank, row mask, column mask, signed determinant in increasing index order |
| `ranks` | Planar edge-mask rank table for graphs with at most nine bars |
| `motions` | Number of polynomial identities followed by the four minor fields for the velocity matrix |
| `result` | Dimension, vertices, bars, full count bound, indicator for sparsity plus equality, generic rank |

Python eliminates sparse rational rows. C uses fraction-free Bareiss
elimination with exact division checks. For every matrix in this section
C checks that the product of squared row norms, replacing zeros by ones,
is at most $2^{92}$. Hadamard's bound applies to every square minor.
Each Bareiss numerator is a difference of two products of minors and has
magnitude at most $2^{93}$, within the signed 128-bit range.
