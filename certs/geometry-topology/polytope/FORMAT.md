# Reading the certificate

[polytope.txt](certificates/polytope.txt) contains 869 ASCII records, one
per line. A key is followed by space-separated decimal integers and an LF.
Keys are unique. Indices start at zero, except dilation values, which start
at one. A bit mask denotes the set of indices of its one bits, with bit
zero worth one. All rationals use integer data and the denominators below.

Both engines regenerate the entire sequence independently, including order,
and require exact byte equality followed by EOF. Thus alternative spellings,
repetitions, omissions and extra fields fail. Neither engine converts
untrusted text into dimensions, allocation sizes or numeric operands. The
interface verifies the published constructions. It does not accept arbitrary
equivalent proofs.

## Geometry · 379 records

The prefix is `geo.NAME.`. Vertices are lexicographically ordered by
coordinates. Facets are lexicographically ordered by primitive oriented
$(a_1,\ldots,a_d,b)$ with $a\cdot x\le b$.

| Suffix | Fields |
|---|---|
| `f` | Counts in dimensions $0,\ldots,d-1$ |
| `h` | Simplicial flag, then $h_0,\ldots,h_d$ in descending powers |
| `v.I` | $d$ coordinates of vertex $I$, then its tight facet mask |
| `a.J` | $d$ normal coordinates, offset $b$, then the tight vertex mask |
| `faces.K` | Increasing list of all vertex masks of faces of dimension $K$ |
| `regular` | Squared circumradius and squared edge length as two pairs $(a,b)$ representing $a+b\varphi$ |

When the flag is zero, `h` records the formal transform only.
The five regular realizations retain the vertex indices of their respective
rational cases. For the tetrahedron, bits 0 and 1 of the index choose the
first two signs (zero means negative), and their product gives the third.
The [coordinate substitutions](README.md#geometry) determine the other
cases. The dual vertices are the supporting normals. The regular tetrahedron
uses the negatives of its own vertices. The offset is $1+\varphi$ for
the golden pair and one for the other three solids.

For example, `geo.triangle.v.0 0 0 3` puts the origin on facets 0 and 1.
The row `geo.triangle.a.0 -1 0 0 3` is $-x_1\le0$ with vertices 0 and 1
tight. The two occurrences of 3 refer to different index sets.

## Lattice · 96 records

For `lattice.pick.NAME.` the records give the counterclockwise vertex
coordinates flattened in pairs, doubled triangle areas from a fan at
vertex zero, lattice lengths of successive edges and the final counts.
The suffixes are `vertices`, `triangles`, `boundary` and `counts`
respectively. The last triple is $(2A,I,B)$.

For the remaining `lattice.NAME.` entries the terminal digit of the
name indicates dimension for `simplex`, `cube` and `cross`. It gives
the index $r$ for `reeve`.

| Suffix | Fields |
|---|---|
| `closed` | $L(1),\ldots,L(5)$ |
| `interior` | $I(1),\ldots,I(5)$ |
| `polynomial` | $d!$ followed by coefficients of $d!L(t)$ in **ascending** order |
| `hstar` | $h^*_0,\ldots,h^*_d$ including trailing zeros |
| `volume` | Numerator and positive denominator in lowest terms |
| `vertices` | Reeve vertices flattened in triples |
| `heights` | Reeve lift heights in order of residue $0,\ldots,r-1$ |

For example, `lattice.reeve7.polynomial 6 6 5 6 7` encodes
$L(t)=(6+5t+6t^2+7t^3)/6$.

## Linear programs · 394 records

The prefix is `lp.dN.` for dimension $N=d$. Put $S=8^{d-1}$ and
$D=4^{d-1}$. Variables are ordered as
$z=(l_1,\ldots,l_d,u_1,\ldots,u_d)$. The step index $k$ is the
number of completed Dantzig pivots.

| Suffix | Fields |
|---|---|
| `row.I` | Row of $A$ followed by its right side in $Az=b$ |
| `objective` | Cost vector $c$ followed by $S$, with $c^Tz=Sx_d$ |
| `vertex.k` | Mask of upper choices, $Sx$ and $z$ |
| `reduced.k` | All $2d$ reduced costs $c^T-c_B^TB^{-1}A$ |
| `pivot.k` | Entering index $j$, leaving index, step length, scaled gain, direction column $B^{-1}A_j$ |
| `jump` | Same layout for the alternate pivot from the origin |
| `standard_dual` | Row multipliers, scaled dual bound and gap |
| `dual` | Original lower then upper inequality multipliers times $D$, followed by $D$ |
| `summary` | Number of vertices, number of pivots, alternate length in pivots, numerator and denominator of $\epsilon$ |

For example, `lp.d3.pivot.0 0 3 1 4 1 4 8` exchanges $u_1$ for
$l_1$, gaining 4 scaled units on a step of length 1. The adjacent optimum
is visible in `lp.d3.jump 2 5 64 64 0 0 1`.

## Independent checks and integer range

| Computation | Python | C11 |
|---|---|---|
| Hull | Homogeneous maximal minors and translated polar | Affine differences, active bases and recession rays |
| Faces and $h$ | Incident subsets, elimination and binomial expansion | Intersection closure, minor ranks and Horner expansion |
| Gale test | All omitted pairs | Prefix parity over all bit masks |
| Pick | Fan and closed halfspaces | Shoelace, fan and winding number |
| Counts | Pointwise grid tests | Compositions, signed supports, products and vertical slices |
| Polynomial | Rational Lagrange interpolation | Triangular inversion and integer binomial expansion |
| LP | Updated dictionary with $B$ reconstruction | Fresh triangular solves for prices and directions |

The C implementation uses signed 128-bit arithmetic for the large
products. Its bounds concern the fixed constructions. Coordinates have
magnitude at most 4096. Vertex differences are at most 8192, so raw
support minors are bounded by $3!\,8192^3$ and raw offsets by
$4\cdot4096\cdot3!\,8192^3$. After normalization, each row entry is
checked against 10000. A four-row determinant is bounded by
$4!\,10000^4$, and a cleared feasibility test by
$5\cdot10000\cdot4!\,10000^4$. There are at most 24 bits of vertex
or facet data per mask.

For lattice enumeration $d\le4$, $r\le7$ and $t\le5$. Coordinates
have magnitude at most 35. In the LP systems entries of $A$ are at
most 64 and the largest right side is 32768. Substitution with a
unit triangular basis bounds a price multiplier or direction entry
by $64\cdot65^5$. Even multiplying the corresponding reduced-cost
bound $32+6\cdot64\cdot64\cdot65^5$ by 32768 stays below $2^{70}$.
The executable checks coordinate, mask and record capacities where used.
Changing the constructions requires revisiting these bounds.

## Mutation design

[The test driver](tests/mutations.py) instruments temporary C sources
and in-memory Python modules. It activates one computational change
per trial. A neutral run of each instrumented engine must still reproduce
the reference bytes. No production source contains a fault switch.

| Change | Distinct trials |
|---|---:|
| Decrease the first facet offset in each hull | 15 |
| Increase each noncentral simplicial $h$ coefficient individually | 36 |
| Increase one interior or boundary count of a polygon | 8 |
| Increase one closed or strict count at one dilation | 140 |
| Change one reduced cost at one visited basis, including terminal bases | 120 |
| **Total** | **319** |

Each trial must activate exactly once and fail a designated mathematical
check before any certificate comparison. The C builds must produce the
expected diagnostic and exit code. A crash, warning from the sanitizers,
missing activation, surviving fault or unrelated rejection fails the run.
Python invokes the affected case after the neutral run, while C runs
from the beginning of the suite.

The independent input suite uses 192 numerical changes across distinct
records plus 24 deletions, duplications, spelling and framing changes.
It deduplicates by payload digest. Python uses the production stream
checker with a freshly computed reference, and both C builds run via
standard input. These counts quantify the listed fault classes. They
give no guarantee of exhaustive program correctness.
