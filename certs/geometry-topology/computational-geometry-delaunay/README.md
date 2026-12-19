# Exact Delaunay certificates

Check a triangulation from its vertices and faces, replay the flips that produced it,
and verify every empty circumcircle. The Python verifier uses integers and rational
numbers throughout. A separate C11 library classifies batches of bounded integer
predicates. Both implementations return an exact zero on a tie.

## Run the checks

The certificate reader needs only Python 3.11 or later and its standard library.
The full suite targets Linux with Make, Git, `sha256sum`, and a C11 compiler with
address and undefined-behavior sanitizers. No downloads or package installation
are needed.

```sh
python3 -I -B verify.py                     # verify the included JSON Lines file
python3 -I -B verify.py data/certificates.jsonl
make check                                  # hashes, C checks, sanitizers, Python
make bench                                  # throughput on available backends
make clean && make measure                  # clean check with peak child RSS
```

`make check` runs every Python entry point under `-I -B`, `-I -O -B` and
`-I -B -W error`. It also regenerates the corpus in memory and compares its bytes.
The build is serial and sets `OMP_NUM_THREADS=1` and `WEIGHTS=0`.
`SHA256SUMS` covers every tracked file except itself. To update the corpus, run
`python3 -I -B tools/corpus.py --write`, stage any new files and run `make manifest`.

## What the certificates prove

[The corpus](data/certificates.jsonl) contains 292 records. Each of the four
predicates has 31 positive, 31 negative and 2 zero determinants. Tests independently
expand all 256 determinants by permutations.

| Predicate | Row of the determinant | Sign convention |
| --- | --- | --- |
| `orient2d` | x, y, 1 | Positive for counterclockwise order |
| `orient3d` | x, y, z, 1 | The origin followed by the three unit axes gives −1 |
| `incircle` | x, y, x²+y², 1 | Inside has the sign of the first three points' orientation |
| `insphere` | x, y, z, x²+y²+z², 1 | Inside has the sign of the first four points' orientation |

The [Python functions](src/delaunay_cert/predicates.py) return the full determinant
in the Shewchuk sign convention. They clear row denominators and use fraction-free
elimination with row swaps. The inside tests require a nondegenerate defining
simplex. Collinear and coplanar inputs still have exact determinant values.

| Other records | Count | Checks on the included examples |
| --- | ---: | --- |
| Convex hull | 12 | Strict CCW turns, distinct extreme vertices, every site on or left of every edge |
| Planar mesh | 12 | 120 positive triangles, 87 strict flips, 12 Euler checks with the exterior face |
| Lattice polygon | 8 | Shoelace area, boundary gcd sum and independent scanline counts |
| Floating-point obstruction | 4 | Triangle inversion and a two-diagonal cycle in each precision |

### Triangulations and flips

[The constructor](src/delaunay_cert/lawson.py) fans the extreme hull and inserts
the remaining sites, splitting both incident triangles on an interior edge.
It flips strictly illegal diagonals and leaves co-circular ties alone.
For example, the vertices `(0,0), (4,0), (4,3), (0,2)` give a score of **+24**
on diagonal 0–2. Replacing it with 1–3 gives **−24**. The verifier rejects the
initial mesh as a Delaunay certificate and accepts it as the start of this repair.

[The verifier](src/delaunay_cert/mesh.py) checks the embedding before testing
circles. It checks vertex coverage, edge incidence and direction, crossings,
vertices inside edges, connected faces, supporting boundary edges, total area
and `V − E + F = 2`. It replays each supplied flip from its old diagonal, checks
both scores and compares the resulting ordered faces with the submitted final mesh.

| Empty-circle check | Strictly negative | Exactly zero | Positive |
| --- | ---: | ---: | ---: |
| Interior edges, both directions checked | 121 | 20 | 0 |
| Triangle against every other site | 1,344 | 112 | 0 |

All 120 rational circumcenters give equal squared distances to the three corners.
Across all 141 shared edges, the dot product of the center difference with the
edge vector is zero. The 20 ties have coincident centers and a zero-length dual
edge, so the identity there carries no directional information.

The verifier targets small complete triangulations of distinct, noncollinear
planar sites. Edge intersection and global circle checks are quadratic in mesh
size. Constrained edges, polygon holes and 3D tetrahedralizations are outside its scope.

### Lattice polygons

[Pick verification](src/delaunay_cert/planar.py) accepts a simple integer ring
in either winding. Omit the repeated closing point. It scans along the shorter
span using rational intersections, counts interior and boundary lattice points,
and checks `2A = 2I + B − 2`. One concave example has `2A = 56`, `I = 12`
and `B = 34`. The work limit is `n × (n + 1 + min(width, height)) ≤ 1,000,000`.

### Floating-point obstructions

[The witnesses](src/delaunay_cert/drift.py) use exactly representable inputs.
Set M to 2²⁴ for binary32 or 2⁵³ for binary64. Each operation rounds separately,
with no fused products. The tests also simulate round-to-nearest, ties-to-even
using integers for all 60 orderings across the two precisions.

* With A = (−M,−M), B = (M−3,M−2), C = (M−4,M−3), the exact orientation
  is +1. The rounded evaluation based at A gives −4M. Swapping A and B gives
  −2, and cyclic order CAB gives a false zero. Rewinding on the first result
  would invert a valid triangle.
* With A = (−M,1−M), B = (M−1,−M), C = (M−1,M−1), D = (1−M,M),
  the exact incircle scores for ABCD and BCDA are −K and +K, where
  K = 2(2M−1)(2M²−2M+1). Rounded scores are +16M³ and +32M³.
  Always using these orders makes the flip rule repeat **AC → BD → AC**.
  Exact evaluation stops at AC. The program detects the repeated state.

These examples concern the evaluation orders in the witness code. Reassociation
or a different rounding policy can change the observed failures.

## Record format

Supply one UTF-8 JSON object per line. Use integers or reduced fractions such as
`"-3/7"`. The reader rejects floating literals, duplicate keys and unknown fields.
It limits records to 262,144 bytes and 64 sites, with at most 512 digits per
integer, numerator or denominator. The in-memory predicates accept `int` and
`fractions.Fraction` directly.

```json
{"kind":"orient2d","points":[[0,0],[1,0],[0,"1/3"]],"det":"1/3","sign":1}
```

A mesh record stores `points`, `initial`, `flips`, `final` and `proof`. Face
indices start at zero. The proof lists exact `[center_x, center_y, radius_squared]`
triples in final face order. [The reader](src/delaunay_cert/records.py)
recomputes every claimed value. A valid record certifies its supplied sites.
Use the manifest to check the identity of the distributed data.

## Native batches

[The C interface](csrc/predicates.h) takes flat columns of signed 32-bit
coordinates and writes signed 32-bit results in {−1, 0, +1}. The coordinate
limit is **±14,000 inclusive**. Discard the entire output after any error.
Runtime dispatch on supported x86 builds chooses AVX-512F, AVX2 or scalar.
Other builds use scalar. A forced unavailable path reports an error.

Translating by the last site bounds a difference by 28,000. Each cross product
and squared length fits in 1,568,000,000. The three lifted terms sum to at most
7,375,872,000,000,000,000 in absolute value, within signed 64-bit range. The SIMD
loops process 8 or 16 rows at a time, widen signed products for incircle and
finish partial blocks with scalar arithmetic.

One single-threaded x86-64 run gave the following **million signs per second**.
Each cell reports the median of seven CPU-time samples of over 4 million signs
each. Timing includes dispatch, range checks and output stores. It excludes
allocation and input generation. Rates depend on hardware and compiler.

| Predicate | Batch | Scalar | AVX2 | AVX-512F |
| --- | ---: | ---: | ---: | ---: |
| orient2d | 4,096 | 371.15 | 2,740.47 (7.38×) | 3,252.05 (8.76×) |
| orient2d | 65,537 | 332.44 | 1,910.87 (5.75×) | 1,935.56 (5.82×) |
| incircle | 4,096 | 200.28 | 934.85 (4.67×) | 1,162.35 (5.80×) |
| incircle | 65,537 | 190.66 | 735.85 (3.86×) | 964.44 (5.06×) |

## Verification results

Each Python mode passed 33 unit tests. Separate checks compared 25,767 orientation
and 31,873 incircle signs per path across 47 batches per predicate. Scalar,
AVX2, AVX-512F and automatic dispatch gave **zero differing bits** in 230,560
comparisons with the Python oracle. The C checks also exercised a scalar-only
build, rejected out-of-range inputs and passed both sanitizers.

[Mutation tests](tests/mutations.py) killed **122/122** single-operator changes
in five Python modules. Each changed an answer or rejected a valid case.
[Corruption tests](tests/corruptions.py) rejected **797/797** distinct altered
inputs, including 168 mesh forgeries. These counts describe the selected cases.

Licensed under [Apache-2.0](LICENSE).
