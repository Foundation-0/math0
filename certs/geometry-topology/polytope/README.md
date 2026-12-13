# polytope-certs

Two independent exact computations produce [the same certificate](certificates/polytope.txt)
for 15 convex polytopes, four lattice polygons, 14 Ehrhart polynomials and
four simplex walks. It contains the face sets, polynomial coefficients,
pivot directions and optimality multipliers. Each verifier rebuilds every
record from its own mathematical constructions.

The examples separate three kinds of information. Facet incidence determines
the face numbers. Lattice counts at scale one can miss arbitrarily large
volume. A linear objective can increase at every step along a 63-edge path
whose endpoints are adjacent.

## Run locally

Use Python 3.10 or newer and a C11 compiler supporting `__int128`.
The two verifiers use only their respective standard libraries.
Run these commands from the repository root.

```sh
python3 -I -B verify.py
mkdir -p build
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/polytope_cert.c -o build/polytope_cert
build/polytope_cert
python3 -I -O -B -W error verify.py --generate | build/polytope_cert -
```

Both programs print `OK 869 records 37456 bytes` for the supplied certificate.
Pass a file name or `-` for standard input. Use `--generate` to reproduce
the full certificate without reading any input. A byte mismatch, omitted
record or trailing byte yields exit status 1. Internal checks remain active
under optimization. The command line checks this fixed corpus. Python also
exposes rational hull and halfspace operations for other small inputs.

```python
from fractions import Fraction as Q
from polytope.geometry import facets, vertices_from_halfspaces

points = [(Q(1, 3), -2), (Q(7, 3), -2), (Q(1, 3), Q(-1, 2))]
rows = facets(points)  # ((-3, 0, -1), (0, -1, 2), (3, 4, -1))
vertices = vertices_from_halfspaces(rows, center=(1, Q(-3, 2)))
```

Here each row is $(a,b)$ for $a\cdot x\le b$. These functions take
full-dimensional bounded examples in dimensions 2–4. The reverse direction
requires a strictly interior point. Enumeration is exhaustive and intended
for small configurations.

## Geometry

The columns list nonempty proper faces in increasing dimension and, for
simplicial boundaries, coefficients of the ordinary $h$-polynomial.
Every case satisfies Euler–Poincaré. All ten simplicial cases satisfy
Dehn–Sommerville symmetry.

| Polytope | $f$ | Simplicial $h$ |
|---|---|---|
| Triangle | 3, 3 | 1, 1, 1 |
| Square | 4, 4 | 1, 2, 1 |
| Tetrahedron | 4, 6, 4 | 1, 1, 1, 1 |
| Cube | 8, 12, 6 | — |
| Octahedron | 6, 12, 8 | 1, 3, 3, 1 |
| Icosahedron | 12, 30, 20 | 1, 9, 9, 1 |
| Dodecahedron | 20, 30, 12 | — |
| Square pyramid | 5, 8, 5 | — |
| 5-cell | 5, 10, 10, 5 | 1, 1, 1, 1, 1 |
| 8-cell | 16, 32, 24, 8 | — |
| 16-cell | 8, 24, 32, 16 | 1, 4, 6, 4, 1 |
| 24-cell | 24, 96, 96, 24 | — |
| $C_4(6)$ | 6, 15, 18, 9 | 1, 2, 3, 2, 1 |
| $C_4(7)$ | 7, 21, 28, 14 | 1, 3, 6, 3, 1 |
| $C_4(8)$ | 8, 28, 40, 20 | 1, 4, 10, 4, 1 |

The square pyramid gives $(1,2,1,1)$ under the formal simplicial transform.
Its square base violates the simplicial hypothesis. The three cyclic examples
saturate both edge and facet counts in the Upper Bound Theorem. Gale evenness
recovers exactly the same facets as the supporting planes, and all 64 pairs
across the examples occur as edges.

The rational computations use unit simplices, sign cubes, signed coordinate
axes and the 24 permutations and sign choices of $(1,1,0,0)$. The pyramid
has base $(\pm1,\pm1,0)$ and apex $(0,0,1)$. The cyclic vertices are
$(s,s^2,s^3,s^4)$ for $1\le s\le n$. The rational icosahedron uses cyclic
rotations of $(0,\pm1,\pm2)$ and its dodecahedral dual is 12 times the polar.

All five Platonic types have a second metric check. In the two golden-ratio
cases it replaces coordinate magnitudes $2,6,3,4$ by
$\varphi,\varphi,\varphi-1,1$ respectively, with
$\varphi=(1+\sqrt5)/2$. The regular tetrahedron uses sign triples with
product $+1$. Exact comparisons verify the circumspheres, supporting face
masks and the equivalence between edges and shortest pairs.

## Lattice counts

For the unit triangle, box, skew triangle and hexagon, the triples
$(2A,I,B)$ are $(1,0,3)$, $(30,8,16)$, $(36,15,8)$ and $(57,26,7)$.
The lattice condition matters. Pick's formula need not hold for arbitrary
nonintegral rational vertices.

For each unit simplex, unit cube $[0,1]^d$ and cross-polytope in
$d=2,3,4$, and for all five Reeve examples, both engines check closed
and interior counts at $t=1,\ldots,5$. The [derivation](WHY_ANALYSIS.md)
explains the polynomial reconstruction, extrapolation and reciprocity checks.

| Reeve index $r$ | $L(1)$ | $I(1)$ | $L(2)$ | Volume | $h^*(z)$ |
|---|---|---|---|---|---|
| 1 | 4 | 0 | 10 | $1/6$ | $1$ |
| 2 | 4 | 0 | 11 | $1/3$ | $1+z^2$ |
| 3 | 4 | 0 | 12 | $1/2$ | $1+2z^2$ |
| 5 | 4 | 0 | 14 | $5/6$ | $1+4z^2$ |
| 7 | 4 | 0 | 16 | $7/6$ | $1+6z^2$ |

## Simplex walks

Maximize $x_d$ with $x_0=0$ and
$x_{i-1}/4\le x_i\le1-x_{i-1}/4$. Dantzig pricing uses the
[specified standard form](WHY_ANALYSIS.md#why-does-the-long-walk-win-each-local-comparison)
with each slack pair scaled by $8^{i-1}$. Pricing depends on these units.

| $d$ | Vertices visited | Dantzig pivots | Alternate pivots | Objective at optimum | Dual gap |
|---|---|---|---|---|---|
| 3 | 8 | 7 | 1 | 1 | 0 |
| 4 | 16 | 15 | 1 | 1 | 0 |
| 5 | 32 | 31 | 1 | 1 | 0 |
| 6 | 64 | 63 | 1 | 1 | 0 |

Both engines compute the entering variable and minimum ratio before checking
the resulting reflected Gray order. The certificate includes every reduced
cost, the alternate edge and dual solutions in both coordinate systems.

## Reproduce the checks

On Linux, `make check` also needs Make, address and undefined behavior
sanitizer runtimes, and `sha256sum`. The full run is serial and offline.

```sh
make quick
make check
sha256sum -c SHA256SUMS
```

* [Invariant tests](tests/invariants.py) cover rational transformations,
  rank loss, unboundedness, mislabeled cyclic vertices, lattice shears,
  price scaling and corrupted dictionaries.
* [Replay](tests/replay.py) runs in three fresh directories. Each runs
  isolated Python with and without optimization and warnings-as-errors in
  all four combinations, plus optimized and sanitized C. It compares all
  regenerated bytes and the success and rejection behavior, then reports
  median CLI times and child memory use.
* [Mutation tests](tests/mutations.py) require all three engines to kill
  319 distinct computational faults and reject 216 distinct input changes.
  See the [certificate format and test design](FORMAT.md) for scope.

[Mathematical analysis](WHY_ANALYSIS.md) · [Certificate](certificates/polytope.txt) · [MIT license](LICENSE)
