# Exact certificates for classical orthogonal polynomials

Two independent constructions give identical rational coefficients for
Chebyshev $T_n,U_n$, Legendre $P_n$ and 16 integer-parameter Jacobi
families. The same coefficients certify orthogonality, kernel identities,
minimax alternation and sharp quadrature degrees. Interpolation and
rounding witnesses show where changing the nodes or basis changes the
numerical result.

## Reproduce

```sh
make check
make bench
```

Use a POSIX environment with Python 3.10 or later, make, sha256sum, cmp
and a C11 compiler with address and undefined-behaviour sanitizers.
Python uses only the standard library. The x86 build needs target
attributes, CPU feature builtins and SIMD intrinsics. Other architectures
use the scalar path.

`make check` sets `OMP_NUM_THREADS=1`, checks [SHA256SUMS](SHA256SUMS),
recomputes all 6,206 rows in memory and compares them byte for byte.
It runs `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`
and compares their output. Both the release and ASan/UBSan builds run
the native checks. The build directory is disposable.

## Exact scope

| Dataset | Rows | Checked statement |
|---|---:|---|
| [Polynomials](data/polynomials.jsonl) | 342 | All 3,249 coefficients agree through degree 17, including the extra degree for the kernel. |
| [Orthogonality](data/orthogonality.jsonl) | 3,211 | Every ordered pair through degree 12 gives the exact weighted Gram entry. |
| [Kernels](data/kernels.jsonl) | 1,938 | 323 Christoffel–Darboux polynomial identities through degree 16, each evaluated at six pairs including two diagonal limits. |
| [Chebyshev](data/chebyshev.jsonl) | 306 | 289 compositions with $m,n\le16$ and 17 Pell identities. |
| [Clenshaw](data/clenshaw.jsonl) | 170 | Every unit coefficient vector and one dense rational vector per degree through 16, as polynomials and at eight points. |
| [Minimax](data/minimax.jsonl) | 16 | 152 isolated extrema, 136 vanishing alternation moments and 30 strict perturbation witnesses. |
| [Quadrature](data/quadrature.jsonl) | 63 | 1,024 moments of Gauss, both Radau rules and Lobatto with up to 16 nodes, plus one sharp obstruction per rule and order. |
| [Runge](data/runge.jsonl) | 14 | Two rational grids, seven even degrees, 56 point evaluations and global Lebesgue bounds. |
| [Rounding](data/drift.jsonl) | 146 | Binary32 and binary64 Horner and Clenshaw results at 1 and its immediate predecessor, checked against exact arithmetic. |

[The recurrence](spectral/recurrence.py) and [closed sums](spectral/explicit.py)
share no project code. The Jacobi grid is $0\le\alpha,\beta\le3$,
including $(0,0)$ separately from Legendre. Both Chebyshev measures
are divided by $\pi$. See [normalisations and proofs](docs/certificates.md).

For every $n\ge1$ the monic polynomial $2^{1-n}T_n$ uniquely minimises
the uniform norm on $[-1,1]$. A vanishing weighted sum forces a strict
increase at some extremum for **every** nonzero lower-degree perturbation.
The [constructive proof](docs/minimax.md) includes a solver for rational
coefficients that handles ties at algebraic extrema.

With $n$ total nodes, [quadrature](docs/quadrature.md) is exact through
$2n-1$ for Gauss, $2n-2$ for Radau and $2n-3$ for Lobatto. Two-node
Gauss already needs irrational nodes $\pm\sqrt{3}/3$. Polynomial division
and Newton sums certify the moments without rounding any root. For Gauss
the first obstruction is $P_n^2$, whose integral is $2/(2n+1)$ while
the rule returns zero.

## Two numerical boundaries

**Runge interpolation.** At $x=\pm19/20$ the equispaced errors for
degrees 10, 12 and 14 are approximately 1.88119, 3.65671 and 6.89993.
Degree 14 reaches 7.19201 at $\pm24/25$. Degree 16 reaches 12.68677 at
$\pm19/20$. On the rational rounded Chebyshev grid the errors at all
four probes decrease strictly from degree 4 through 16 in even steps,
starting below $1/10$. This is a pointwise claim. The [interpolation
proof](docs/interpolation.md) bounds the clustered Lebesgue constants
below 3 for these degrees and proves logarithmic growth in general.
For the equispaced grid it proves exponential growth and an unbounded
Runge error subsequence.

**Power basis.** At $x=1$, ordinary Horner returns exactly 1 in both
formats throughout degrees 24–36. The largest coefficient magnitude in
that range is 6,620,826,304,512, below $2^{53}$. Even in binary32 all
those coefficients and endpoint partial sums are representable because
of their factors of two. The first endpoint failures each come from
rounding a single coefficient.

| Format | First failing $n$ at 1 | Rounded power | Horner at 1 | Clenshaw at 1 |
|---|---:|---:|---:|---:|
| binary32 | 38 | $x^{18}$ | 131,073 | 1 |
| binary64 | 81 | $x^{33}$ | 4,294,967,297 | 1 |

One step below 1, binary32 Horner gives $-367735.3125$ for $T_{36}$
and binary64 Horner gives about $-344.55515$ for $T_{51}$.
Both exact values lie in $[-1,1]$. [The rounding verifier](spectral/drift.py)
rounds coefficients and each separate multiply and add to nearest with
ties to even. It compares an exact dyadic simulation with floating-point
replay. The precision field counts significand bits, 24 or 53.

## Native verification and data

The [C11 engine](native/README.md) exhausts bounded integer-scaled grids
using scalar, AVX2 and AVX-512F paths selected at runtime. It checks
247 Chebyshev inputs and 1,458 Legendre or Jacobi kernel inputs against
independent closed forms. With all paths available, the 1,176 batches
must match bitwise and reject 990 injected faults. The benchmark reports
median nanoseconds per point and speedup over scalar for each workload.
The scalar build disables automatic vectorisation.

Each Python run must reject 3,438 mutations, including changes to every
coefficient position, altered witnesses and rewritten data with matching
replacement checksums. `make regenerate` deliberately rewrites the nine
JSONL files and their manifest. Each line is a sorted JSON object.
Integers are arbitrary-precision JSON numbers. Nonintegral rationals are
reduced `"numerator/denominator"` strings. Polynomial arrays start at
the constant term.

[Apache-2.0](LICENSE)
