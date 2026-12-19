# Native verification

Run `make -C native check` from the repository root. It builds an optimized
executable and an AddressSanitizer + UndefinedBehaviorSanitizer executable.
Both run every supported backend. The scalar path also handles incomplete
vectors. On x86, runtime CPU feature checks select four-lane AVX2 and
eight-lane AVX-512F code compiled with function-level target attributes.
The baseline compilation requires neither extension.

## Univariate batch

Each degree from two through four has 128 integer coefficient rows. The
leading coefficient has magnitude 1, 2 or 3. Every coefficient has magnitude
at most 3. Rows include powers of x, repeated factors and both signs of
the constant in x^d ± 1.

For the Sylvester matrix of f and its derivative, the packed kernel stores
one minor per row subset. A subset of size k uses the first k columns.
Expanding along column k gives the determinant from smaller subsets. The
signed minors obtained by omitting one row and the last column give the
last row of the adjugate. In descending coefficient order, the first d−1
entries give u and the last d entries give v. Multiplication by the
Sylvester matrix proves u f + v f′ = det S. The kernel evaluates the four
polynomials by Horner's rule at each integer from −3 through 3.

The reference implementation expands along rows recursively and computes
the cofactors by replacing the constant column with unit vectors. It checks
the entire polynomial identity by convolution. Its expected grid value is
the determinant at every point.

The largest matrix is 7 by 7 with entries bounded by 12. Every partial
determinant sum is bounded by 7! · 12^7, and every cofactor by 6! · 12^6.
On the grid, |f| ≤ 363 and |f′| ≤ 426. The sum of absolute product terms
is bounded by (13 · 363 + 40 · 426) · 6! · 12^6 < 2^46.

Packed multiplication uses three unsigned 32 by 32 products, retaining
both cross terms in the low 64 bits. For exact division by 3 the packed
kernel multiplies by the inverse of 3 modulo 2^64. Division by 2 shifts
the magnitude. The reference verifies divisibility before scalar division.
These bounded results have unique signed 64-bit representations.

## Multivariate batch

A row holds two exponent triples and one grid point. The order is x > y > z.
Comparisons return −1, 0 or 1. Divisibility tests whether the first monomial
divides the second. The triples include ties, equal degrees, strict
divisibility and high bits. Each exponent is bounded by 2^48 + 16, so
degree sums fit below 2^50.

For each a,b in {−2,−1,1,2} the engine checks all 125 grid points in
{−2,−1,0,1,2}³. Put p = x − a y² and q = y² − b z². The lex S-polynomial
and its cofactor representation are computed separately and compared with
the expanded polynomial.

    y² p − x q = b z² p − a y² q = b x z² − a y⁴

A second system uses p and two different generators. Its unit certificate is

    p + a (y + b z²) (y − b z²) − (x − a b² z⁴ − 1) = 1.

All intermediate magnitudes in these grid expressions are below 512.
Each difference has degree at most four in each variable, so the full
five-point grid in each coordinate also determines the polynomial.

## Checks and timings

Each backend must match the reference byte for byte, including unused
fields and untouched suffixes of short batches. Fault injection corrupts
the derivative, determinant, discriminant, each cofactor polynomial and a
grid evaluation for every degree. Seven more faults target the three
orders, divisibility and each multivariate expression. All 25 per backend
must be detected.

`build/engine --dump` emits space-separated decimal integers from the
widest supported backend after verification. The Python checker consumes
these rows.

- A positive degree d precedes d+1 coefficients of f, determinant,
  discriminant, d−1 coefficients of u, d coefficients of v and seven grid
  values. Coefficients use ascending powers.
- Zero precedes two triples, lex, grlex and grevlex comparisons, the
  divisibility bit, a, b, x, y, z, the S-polynomial, its cofactor sum and
  the unit combination.

`make -C native bench` reports the median of five single-threaded samples
using a monotonic clock. One sample processes the full univariate batch
160 times or the full multivariate batch 1200 times. Timings cover kernels
and stores. They exclude data generation, reference checks and output.
Speedup is the scalar median divided by the corresponding backend median.
