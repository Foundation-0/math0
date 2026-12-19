# Exact Bézier and B-spline certificates

This repository checks polynomial identities over the rationals, spline identities
on every nonempty knot span, and explicit counterexamples to stronger claims.
The [proofs](PROOFS.md) give the general arguments. The 98 records in
[`data/`](data/) exercise the algorithms with exact coefficients and rational grids.

## Run

```sh
make check
```

Use Linux, Python 3.10 or later, Make, `sha256sum`, and a C11 compiler with
target attributes and the address and undefined-behavior sanitizers.
The Python code uses the standard library. The build sets `OMP_NUM_THREADS=1`
and compiles with `-std=c11 -Wall -Wextra -Werror -Wpedantic`.

`make check` checks [the digests](SHA256SUMS), regenerates the data in memory,
and compares every byte. It runs `verify.py --native` under `python3 -I -B`,
`python3 -I -O -B` and `python3 -I -B -W error`. It then runs the sanitized
engine and benchmarks the optimized build. Unsupported SIMD paths print a skip.
`make bench` repeats the native benchmark. `make regenerate` explicitly replaces
the fixtures and manifest. `make clean` removes build products.

## What is checked

| File | Records | Independent checks |
| --- | ---: | --- |
| [bezier.jsonl](data/bezier.jsonl) | 52 | 13 basis matrices and 39 curves, degrees 0–12, dimensions 1–3 |
| [splines.jsonl](data/splines.jsonl) | 30 | 24 nonuniform knot insertions, 3 corners, 3 rational conics |
| [witnesses.jsonl](data/witnesses.jsonl) | 16 | 3 elevation sequences, 4 circle obstructions, 5 cubic events, 4 binary32 traces |

The producer modules [`bezier.py`](bezier.py), [`splines.py`](splines.py) and
[`witnesses.py`](witnesses.py) share no implementation with their checkers.
Rational strings use reduced fractions. Polynomial coefficients appear in
ascending order. [`verify.py`](verify.py) enforces coverage and feeds 106
corrupted records directly to the checkers, bypassing the manifest.

* [`bezier_check.py`](bezier_check.py) propagates symbolic de Casteljau weights.
  It checks the full bivariate Marsden identity, partition, inverse, determinant,
  subdivision and elevation as matrix identities. It also checks endpoints,
  hodographs, convex combinations, 445 grid positions on each of the original,
  left and right curves, and 156 affine sign-change counts.
* [`spline_check.py`](spline_check.py) recovers basis and curve polynomials by
  interpolating de Boor evaluations. It checks support, partition, one-sided
  derivatives and agreement across the common refinement. Circle checks use
  homogeneous coefficients before division, including after knot insertion.
* [`witness_check.py`](witness_check.py) checks the actual polynomial degree,
  second differences, tangent and curvature determinants, and rounding of
  binary32 arithmetic with exact rational comparisons.

For another split, run this from the repository root.

```python
from fractions import Fraction
import bezier
import bezier_check

row = bezier.curve_record([(0, 0), (1, 2), (3, 1)], Fraction(5, 13))
bezier_check.check(row)
print(row["left"], row["right"])
```

## Limits and examples

* Elevation contracts a certified Hausdorff upper bound whenever a second
  difference is nonzero. For the quadratic with controls $(-1,0),(0,1),(1,0)$,
  the actual distance falls from $1/2$ to at most $1/4$. A line segment can
  already have distance zero.
* Boehm insertion preserves the curve. At multiplicity $p$, a change to one
  control ordinate produces a corner with squared derivative jump $25p^2/9$.
* The quadratic with controls $(1,0),(1,1),(0,1)$ and weights $(1,1,2)$
  gives $((1-t^2)/(1+t^2),2t/(1+t^2))$. The numerator of the circle
  residual vanishes identically. A nonconstant real polynomial pair has a
  strictly positive leading coefficient in $x^2+y^2-1$.
* Variation diminution permits a cusp and a transverse loop. The loop has
  three sign changes across $y=0$, equal to the control polygon's count.

The binary32 producer rounds each matrix entry, product and sum separately.
It converts Bernstein controls to power coefficients and then uses Horner's
rule. The checker reconstructs each coefficient and both evaluation results
with ties-to-even rounding. All nonzero values in these traces are normal.

| Polynomial | Parameter | Binary32 Horner | Binary32 de Casteljau |
| --- | --- | ---: | ---: |
| $(1-t)^{30}$ | $15/16$ | $-2.17120266$ | $2^{-120}$ exactly |
| $(1-2t)^{32}$ | $1-2^{-24}$ | $8654047$ | $0.9999961853$ correctly rounded |

These are specific traces. Floating-point de Casteljau can also incur rounding error.

## Native engine

[`native/engine.c`](native/engine.c) selects scalar, AVX2 and AVX-512F kernels
at runtime using CPU feature checks. [`native/kernels.inc`](native/kernels.inc)
implements a common arithmetic program on one, four or eight signed 64-bit
lanes. Each denominator $q=1,\ldots,96$ has its own signed control net and
all numerators $0\le j\le q$. Each of 4,752 rows contains 19 integers.

| Fields | Values and scale |
| --- | --- |
| 3 | Cubic Bernstein, cubic de Casteljau and elevated quartic, each times $4q^4$ |
| 5 | $X,Y,W$ scaled by $q^2$, followed by $X^2+Y^2$ and $W^2$ in those integer coordinates |
| 11 | Degrees 1–3 before and after eight Boehm insertions on $[0,6]$, each times $12(12q)^p$ |

The spline grid uses $6j/q$ and a simple knot at 2. Degrees 1–3 insert 3 or 4.
Degrees 2 and 3 also insert 2. Each nonzero knot width divides 12.
The largest Cox basis input to a multiply is bounded by
$(12\cdot96)^3=1{,}528{,}823{,}808$. Signed 32-by-32 products give full
64-bit results. The final magnitudes are at most $156(12\cdot96)^3<2^{38}$.
AVX-512F suffices.

An independent C oracle uses cubic Horner evaluation, closed-form circle
coordinates and the de Boor triangle. Each kernel must match all 90,288 words
bitwise and reject 42 faults in bits, parameters, coefficients, Cox factors
and Boehm blends. [`native_check.py`](native_check.py) compares the scalar
dump with unbounded rational evaluations using explicit Bézier pieces.
The benchmark reports median nanoseconds per complete row over seven trials
of 32 grid passes, with validation outside the timed region.

[Apache-2.0](LICENSE)
