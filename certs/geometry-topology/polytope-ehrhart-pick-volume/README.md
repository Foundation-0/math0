# Pick's theorem and Ehrhart volume certificates

A simple lattice polygon has twice-area $2I+B-2$. In three dimensions, Reeve
tetrahedra have the same $I=0$ and $B=4$ at every positive integer height $r$,
yet their volumes are $r/6$. Their lattice counts at the **second** dilation
already distinguish them, since $L(2)=r+9$.

This repository checks both statements using integer geometry and rational
interpolation. An independent calculation from triangulations recovers the
counting polynomials for all positive dilations of the certified examples.

## Reproduce

Run on Linux with Python 3.10 or later, Make and a C11 compiler supporting
per-function instruction targets, AddressSanitizer and UndefinedBehaviorSanitizer.
Python uses only the standard library.

```sh
make check
```

This command sets `OMP_NUM_THREADS=1`, regenerates the expected data in memory,
checks the committed bytes and [SHA256SUMS](SHA256SUMS), and compares the output of
`python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. It runs the
native verifier under both sanitizers, then repeats verification and times the
optimised kernels. All build products go under `build/`.

| Command | Purpose |
| --- | --- |
| `make python` | Verify Python certificates in all three modes and export C fixtures |
| `make native` | Run each supported kernel against the fixtures |
| `make sanitize` | Check memory safety and undefined behaviour |
| `make bench` | Verify and report median timings relative to scalar |
| `make generate` | Replace the four JSONL files and their checksums |
| `make clean` | Remove build products |

## Certificate set

Each `counts` entry is a pair of closed and strict interior counts in increasing
order of positive dilation. Coefficients in `c6` are six times the power-basis
coefficients, constant first. Volume is a numerator and positive denominator.

| File | Coverage | Independent check |
| --- | --- | --- |
| [polygons.jsonl](data/polygons.jsonl) | 155 polygons, 1,240 dilations | 899 oriented unimodular triangles |
| [solids.jsonl](data/solids.jsonl) | 24 solids, 168 dilations | 53 tetrahedra with exact determinant volumes |
| [cones.jsonl](data/cones.jsonl) | 290 residue classes across the tetrahedra | Closed and open height histograms |
| [obstructions.jsonl](data/obstructions.jsonl) | A crossing, a period-two triangle, a sign test and two binary64 failures | Exact counts and arithmetic controls |

The [proofs](PROOFS.md) describe how the certificates establish each identity
and which claims extend beyond the finite enumeration. The only floating-point
calculations are the deliberate interpolation failures and elapsed times.

### Polygons

[planar.py](planar.py) exhausts simple cycles on $\{0,1,2\}^2$ with 3 through
9 distinct vertices, up to cyclic shift, reversal and the eight symmetries of
the square. Collinear subdivisions are allowed. Backtracking, crossings and
nonadjacent contacts are excluded. The 147 representatives are supplemented by
a triangle, rectangle, parallelogram, pentagon, hexagon, reflex pentagon, L and star.

At $t=1,\ldots,8$ an integer winding test counts interior points. Direct segment
enumeration checks the boundary against the edge gcd sum. The shoelace
determinants give $2A$. [cones.py](cones.py) independently constructs the
lattice points from sums of triangle vertices. With $B$ measured at $t=1$,

$$
L(t)=At^2+Bt/2+1,\qquad L^\circ(t)=At^2-Bt/2+1=L(-t).
$$

### Solids

[spatial.py](spatial.py) derives primitive supporting planes from triples of
vertices. It tests closed membership point by point and counts the strict
interior by intersecting integer intervals along vertical lines. The suite
includes the standard simplex and its dilates by 2, 3 and 4, a unit cube and
a translated shear, an octahedron, a square pyramid, a triangular prism, a
cuboctahedron and Reeve tetrahedra at heights 1 through 13 and 20.

Lagrange interpolation uses only $t=1,2,3,4$. The constant is fitted freely.
The verifier compares it to the Euler characteristic and the leading coefficient
to the determinant volume. It reserves $5,6,7$ for direct checks and tests
reciprocity at all seven dilations. The independent half-open cone count gives
Stanley's nonnegative numerator and the corresponding interior polynomial.

$$
L(t)=\sum_{k=0}^3 h_k^*\binom{t+3-k}{3},\qquad
L^\circ(t)=-L(-t),\qquad
h_0^*=1,\quad h_3^*=L^\circ(1),\quad \sum_k h_k^*=6\operatorname{Vol}(P).
$$

### Native checks and timings

The [C11 engine](native/engine.c) expands each scaled bounding box into
blocks of up to 512 points. The [kernels](native/kernels.c) compare $Ax$ with
$tb$ using signed 64-bit lanes. The vector paths widen signed 32-bit factors
into 64-bit products. Bounds checks limit input magnitudes to $2^{20}$,
dilations to 64 and each box to $2^{20}$ points. Thus a three-term dot product
has magnitude at most $3\cdot2^{40}$. All intermediate factors passed to the
widening multiplies fit in signed 32 bits, including the cubic falling factorials.

Runtime CPU detection selects scalar, AVX2 or AVX-512F. Both vector paths
also check for hardware population count. Every available path
must agree on both classification bits for all 247,296 candidates, the totals,
and every signed residual. Tests include tails, products exceeding 32 bits,
a count-preserving swap of labels, damaged planes and corrupt coefficients.
In a second pass each native row receives a fault. The Python tests also
change both counts together for each polygon and solid, preserving the
boundary count to check that the independent enumeration rejects the change.

For $L(t)=c_3t^3+c_2t^2+c_1t+1$, the identity kernels evaluate Pick's formula,
the binomial basis and both parts of reciprocity.

$$
6(L-L^\circ)=12(c_2t^2+1),\qquad
6(L+L^\circ)=12(c_3t^3+c_1t).
$$

On the unit cube at $t=2$, the two sides involving the difference equal 156.
Replacing the difference by a sum gives 168. Both verifiers check this failure.

Timings are medians of seven rounds with rotating kernel order and automatic
vectorisation disabled. Facet trials traverse all precomputed coordinate blocks.
The algebra trials reuse 512-row batches. Ratios compare scalar time with time
for the same work on each supported vector path. They exclude fixture generation,
compilation and sanitizers, and depend on the host and system load.

Licensed under [Apache-2.0](LICENSE).
