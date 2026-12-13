# Geometry of numbers certificates

Verify exact lattice reductions, complete short-vector shells, Minkowski bounds
and lattice-point counts. The 68 records include every minimal vector of six
root lattices, all 2,160 vectors of squared norm 4 in E8, and examples where
binary64 Gram–Schmidt loses information.

Python uses integers and rational arithmetic. A separate C11 implementation
enumerates integral ellipsoids, checks shells and parity classes, and screens
batches of rational targets by Babai's nearest-plane algorithm. Neither
implementation calls the other to compute its answers.

## Run

Use Python 3.10 or newer with the standard library. The native build needs a
C11 compiler with shared-library support, Make and a Unix-like system. The
integrity check uses `sha256sum`. No downloads or installation are required.

```sh
python3 -I -B src/certify.py       # verify the three JSON files
make verify                       # also regenerate in memory and compare bytes
make test                         # one pass through all tests and adversarial suites
make check                        # hashes, reproduction, three Python modes, scalar build
make bench                        # exact output checks and timings on this machine
```

`make check` runs every Python file with `-I -B`, `-I -O -B` and
`-I -B -W error`. The build sets `OMP_NUM_THREADS=1` and `WEIGHTS=0`.
To regenerate the files intentionally, run `make regenerate`. After staging
changes, `make manifest` hashes every tracked file except the manifest itself.
The manifest checks integrity. The mathematical checks run independently of it.

## Root lattices and duals

[The six root records](data/roots.json) give integer Gram matrices in simple
root coordinates. All have squared minimum 2. For a Gram matrix $G$, the
covolume is $\sqrt{\det G}$ and the Hermite invariant to the rank is
$H^n=\lambda_1^{2n}/\det G$. The table reports attainment of the
[known Hermite constants](https://www.di.ens.fr/~pnguyen/Nguyen_HermiteConstant.pdf#page=15).
Proving the global upper bounds over all lattices is outside the scope of the checks.

| Lattice | det G | Hⁿ | Minimal vectors | Dual minimum squared | Dual minimal vectors | C* |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A2 | 3 | 4/3 | 6 | 2/3 | 6 | 1/12 |
| A3 = D3 | 4 | 2 | 12 | 3/4 | 8 | 3/64 |
| D4 | 4 | 4 | 24 | 1 | 24 | 1/256 |
| E6 | 3 | 64/3 | 72 | 4/3 | 54 | 1/8748 |
| E7 | 2 | 64 | 126 | 3/2 | 56 | 243/5017600 |
| E8 | 1 | 256 | 240 | 2 | 240 | 1/147456 |

The dual packing fraction is $\Delta^*=\pi^{\lfloor n/2\rfloor}\sqrt{C^*}$.
For either lattice, the density is the volume of the unit ball times
$(\lambda_1/2)^n$ divided by the covolume. The records store the exponent of
$\pi$ and the square of the remaining factor for both densities. The dual uses
$G^{-1}$, with its own enumeration and a search radius given by the shortest
dual basis vector.

[The Python enumerator](src/roots.py) clears denominators in a sum of positive
weighted squares. It fixes coordinates from last to first and uses integer
square roots to include both endpoints of every feasible interval. The C
enumerator uses fraction-free elimination and an integer budget at each level.
Tests compare the complete vector lists, including the dual shells after scaling
by $\det G$.

For each nonzero parity class, a binary representative bounds the shortest
squared length from above. The [Voronoi criterion, Theorem 2.3](https://cseweb.ucsd.edu/~pvoulgar/files/voronoi_full.pdf#page=6)
requires exactly one opposite pair at the minimum. A2, D3 and D4 have **6, 12
and 24** relevant vectors. One D3 class has six shortest vectors and three D4
classes have eight each. Each record also exhibits a vector $3v$ and its
strictly shorter coset representative $v$.

## Unimodular reduction

[The 29 reduction records](data/reductions.json) use basis vectors as columns.
The checker verifies $B'=BU$, both products of $U$ and its integral inverse,
and the signed determinant. It orthogonalizes the result in the given metric,
checks every coefficient and squared length, and enforces size reduction and
the Lovász inequalities. With $D_i=\lVert b_i^*\rVert^2>0$, these checks are

$$
|\mu_{ij}|\le 1/2\quad (j<i), \qquad
\delta D_{i-1}\le D_i+\mu_{i,i-1}^2D_{i-1}.
$$

Rational strings are in lowest terms.

* Lagrange–Gauss also checks length order in rank two.
* LLL runs at both $\delta=3/4$ and $99/100$ on all nine inputs.
* HKZ enumerates the shortest nonzero vectors in every projected suffix.
  For E8 the multiplicities in order are 240, 56, 54, 10, 24, 8, 6 and 2.
  Tests repeat the searches using successive Schur complements.

The reduction API accepts rational bases. The recorded root examples start
with unimodular changes of the simple root bases. A separate test gives a
rank-three basis where even LLL at $99/100$ returns a first vector of squared
length 16 and HKZ finds the true minimum 14.

### Binary64 failures

Only the diagnostic replay uses floating point in the mathematical checks.
It projects the second column onto the first and records hexadecimal binary64
values. For $N=2^{27}$ the columns $(N,N-1)$ and $(N+1,N)$ have determinant 1.
The exact second orthogonal squared length is $1/36028796750528513$.
Binary64 produces zero. The modular and knapsack examples give a nonzero
inner product between the first column and the computed residual. Exact LLL
at both settings and HKZ recover squared minima **1, 3 and 3** respectively.
Enumeration certifies those three minima separately from the LLL conditions.

## Convex bodies and lattice points

[The 33 geometry records](data/geometry.json) contain 20 centrally symmetric
bodies, five simple lattice polygons and eight Reeve tetrahedra.

For a convex body $K$ symmetric about the origin with volume strictly above
$2^n\det\Lambda$, the volume of $K/2$ exceeds that of a fundamental cell.
Projecting $K/2$ into this cell identifies two distinct points. Their difference
is a nonzero lattice vector in $K$. In dimensions 1 through 8,
the open cube $(-1,1)^n$ shows why strictness matters. At equality it contains
only the origin of the integer lattice. Increasing the half-width to
$(n+2)/(n+1)$ gives $3^n-1$ nonzero points and an explicit witness.

Let $B$ be a lattice basis and $K$ the image of a unit box or cross-polytope
under an invertible matrix $A$. The gauge of $Bz$ is respectively the
infinity norm or one-norm of $A^{-1}Bz$. The search radius
includes every basis vector. Dual norms of rows of $B^{-1}A$ give finite
coordinate bounds. Sorting by gauge and tracking rank increases certifies the
successive minima, using infima for open sets. The checked
[second theorem](https://cs.nyu.edu/~mishra/PUBLICATIONS/LectureNotesLatticesBasesReduction.pdf#page=13)
ratio is $R=\mathrm{vol}(K)\prod_i\lambda_i/(2^n\det\Lambda)$.

| Body | Successive minima | R |
| --- | --- | ---: |
| Skew box | 1, 4/3 | 1 |
| Octahedron | 1/9, 1/3, 3/2 | 1/6 |
| Skew octahedron | 33/49, 5/7, 36/49 | 165/343 |

The first two rows attain the upper and lower bounds $1$ and $1/n!$.
For polygons, winding numbers count interior points and edge gcds check
boundary counts. All five satisfy Pick's formula $A=I+B/2-1$, including a
concave polygon of area 16 with seven interior and 20 boundary points.

Every tetrahedron with vertices $0,e_1,e_2,(1,1,r)$ for integer $r\ge1$
has $I=0$, $B=4$ and volume $r/6$. No function of just those two counts
recovers the volume. Its Ehrhart polynomial is

$$
L_r(t)=\binom{t+3}{3}+(r-1)\binom{t+1}{3}
=1+\frac{12-r}{6}t+t^2+\frac r6t^3.
$$

The [residue argument](src/geometry.py) splits barycentric weights by the
height modulo $r$. The zero residue contributes degree zero to the numerator
of the generating function. Each other residue contributes degree two.
Independent vertical fiber counts check $t=0,\ldots,6$ for heights up to
$10^{30}+7$. The formula applies to all positive heights.

## Native interface and measurements

[The C header](csrc/gram.h) defines the buffer layouts, status codes and
bounds. Batches are coordinate-major. Each signed 64-bit output is exact for
accepted inputs. The kernel first bounds each row dot product in signed 32
bits and the final sum in signed 64 bits. Conservative bounds can reject
inputs whose final result would fit. Enumeration supports positive forms
of rank 1 through 8, transformed entries of magnitude at most $2^{20}$ and
squared limits through 4096. Enumeration cost can grow exponentially.

Use `GRAM_AUTO` for runtime dispatch or select scalar, AVX2 or AVX-512F.
Unsupported requests return an error. `make portable` builds and tests
the scalar-only implementation. Babai screening gives a nearest-plane
candidate with ties rounded toward positive infinity. It makes no guarantee
of finding a closest lattice point. For a target $a/h$ the returned score is
$q(hz-a)$, so thresholds use the same scaling.

One single-threaded run on a 64-bit x86 host used the dense form
$G=I+uu^T$ with $u=(1,2,\ldots,8)$. All available paths agreed bit for bit.

| Workload | Vectors | Python ns/vector | Scalar ns/vector | AVX2 ns/vector | AVX-512F ns/vector |
| --- | ---: | ---: | ---: | ---: | ---: |
| Gram | 65,539 | 4769.55 | 36.11 | 13.29 | 9.30 |
| Babai and score | 4,099 | 132546.19 | 61.35 | 39.48 | 38.51 |

AVX-512F achieved 3.88× scalar throughput on Gram evaluation and 1.59× on
screening. Peak benchmark RSS was 54,956 KiB. The benchmark takes the median
of five samples, with one Python batch or eight native calls per sample.
Native timings include dispatch and range checks and exclude buffer packing.
Python uses arbitrary-precision integers and exact fractions for nearest
planes. Timings depend on the machine and workload.

## Adversarial checks

The suite runs 49 unit tests, including a determinant-two sublattice forgery,
a size-reduced basis that fails Lovász, and missing or duplicated shell vectors.
[Source mutations](tests/mutations.py) change one expression at a time in
the Python algorithms. Independent probes catch all 153 selected changes.
[Record corruptions](tests/corrupt.py) make 12 distinct alterations per record.
All 816 are rejected after JSON decoding. The decoder also rejects duplicate
keys, floating-point literals, excessive nesting and files larger than 1 MiB.

These are finite checks for the specified inputs. The data verifier pins the
named problems and their order. It does not accept arbitrary new lattices or
polygons as substitutions. The underlying routines can be used separately.

[MIT license](LICENSE)
