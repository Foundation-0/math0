# Tropical min-plus certificates

Check exact shortest paths, cycle means, max-plus eigenpairs and piecewise-linear
functions with small, inspectable witnesses. The Python code uses integers and
`fractions.Fraction`. The C11 library computes dense tropical products and
closures with saturating signed integers.

## Run

The certificate checker needs Python 3.10 or newer and only its standard library.
The full suite targets Linux with Make, `sha256sum`, a C11 compiler, address and
undefined-behavior sanitizers, and binary32 `float`. No downloads or training
data are needed.

```sh
python3 -I -B src/certify.py
python3 -I -B src/certify.py --emit | cmp - data/certificates.jsonl
make check
make bench
```

`make check` verifies the manifest, builds native and portable implementations,
compares three Python runs and runs the instrumented C checks. `make test` runs
one mode. Builds are serial with `OMP_NUM_THREADS=1` and `WEIGHTS=0`.
Use `make clean` to remove generated files.

To check a new proof, call a constructor and pass its result to `verify`.
The following graph has an optimal three-edge circuit and a more expensive loop.

```python
from fractions import Fraction
from src import graphs

edges = [(0, 1, Fraction(-1, 2)), (1, 2, 1), (2, 0, 1), (2, 2, 2)]
proof = graphs.karp(3, edges)
graphs.verify(proof)
print(proof["mean"], proof["cycle"])  # 1/2 [0, 1, 2, 0]
```

For a file, run `python3 -I -B src/certify.py path/to/proofs.jsonl`.
Each UTF-8 line contains one object with a `kind` and its inputs and witnesses.
Rationals are reduced strings such as `"-7/3"` or `"0"`. Indices are zero-based
integers. A missing cost or predecessor is `null`. Duplicate keys, extra fields,
floating-point JSON numbers and lines over 1 MiB fail verification.
The checker validates each claim against the inputs in that record. Use the
manifest to detect replacement of a whole valid record.

## What the proofs establish

| Kind | Records | Check |
| --- | ---: | --- |
| `semiring` | 6 | Both operation tables and all 1,296 ordered triples across six domains |
| `star` | 4 | Johnson potentials, tight rooted paths and the Kleene equation |
| `negative` | 3 | A closed circuit of strictly negative total weight |
| `karp` | 6 | Exact-length costs, minimum mean, attaining circuit and shifted potential |
| `eigen` | 4 | Finite right eigenvector, critical circuit, least transient and period |
| `convex` | 3 | Supporting lines on every interval, including extrapolation |
| `simplicial` | 2 | Supporting planes on triangles and tetrahedra |
| `relu` | 5 | Complete max-affine expansions for positive and negative output coefficients |
| `binary32` | 6 | Two ties, two strict winner reversals and two stable controls |

### Paths and cycles

Tropical addition chooses the minimum or maximum. Tropical multiplication adds
finite costs. `None` denotes the respective additive identity, $+\infty$ or
$-\infty$, and absorbs multiplication. The multiplicative identity is zero.
Associativity follows from the total order and ordinary addition. Translation
preserves order, so it distributes over either extremum. The finite table
checks exercise these laws, including the infinite cases.

An edge $u\to v$ occupies row $u$, column $v$. Bellman–Ford starts with a
zero-cost virtual source. Its forest attains the potential $\pi$, with
$w+\pi(u)-\pi(v)\ge 0$ on every edge and equality on each forest edge.
For each real source, its distance labels give a separate feasible potential
on reachable vertices. Tight, acyclic parent chains attain those distances.
This matters because a zero loop can admit spurious fixed points.
The checker also evaluates $D=I\oplus(A\otimes D)$ entry by entry.

On one six-vertex graph the circuit $1\to2\to3\to1$ costs
$1/2-7/3+2/3=-7/6$. Potential differences telescope around it, ruling out
a feasible Johnson potential. The same graph has minimum mean $-7/18$.

Karp's recurrence uses $d_0(v)=0$ for every vertex and exactly $k$ edges
for $d_k(v)$. It checks

$$
\lambda=\min_v\max_{0\le k<n}\frac{d_n(v)-d_k(v)}{n-k}.
$$

Only finite costs enter the extrema. An acyclic graph has no mean certificate.
The attaining circuit gives the upper bound. Summing
$w-\lambda+\pi(u)-\pi(v)\ge0$ around any circuit gives the lower bound.

For max-plus, every row satisfies $\max_v(w_{uv}+x_v)=\lambda+x_u$.
Tight edges lead to the selected critical circuit. The verifier compares
normalized matrix powers from the identity, checks the first return and
excludes shorter periods and earlier starts. Once $A^{t+p}=p\lambda+A^t$,
multiplication propagates the equality. One example has $\lambda=3/2$,
$t=9$ and $p=2$. Another has critical circuits of lengths two and three
and period one.

Graph records allow up to 64 vertices, loops and disconnected components,
with one edge per ordered pair. Eigen certificates require every vertex to
reach the selected circuit by tight edges and a return by power 256.

### Convex pieces and signed ReLU sums

The geometry code uses generalized tropical polynomials with rational slopes.
For `geometry.convex`, one supporting line must touch both ends of every
interval. For `geometry.simplicial`, each simplex carries an inverse of its
affine coordinate matrix. A plane that wins on every vertex wins throughout
that simplex. The maximum of all supporting planes extends the function
outside the supplied cells. The checker makes no claim about mesh coverage.

`geometry.relu(affine, units)` takes rows `[a₁, …, a_d, b, c]` for
$c\max(0,a^\top x+b)$. Positive coefficients contribute to $P$ and negative
ones to $Q$ in $P(x)-Q(x)$. The affine base belongs to $P$. The verifier
enumerates all activation choices in each group to check both supports
globally. Two networks have a zero denominator function and three use
nonconstant denominators.

Exact Fourier–Motzkin elimination produces either a strict winning point
and gap or a convex combination of other rows with equal slope and at least
the same intercept. The latter excludes a strict region, allowing ties.
Repeating the test on distinct slopes with zero intercept identifies Newton
vertices. Across 15 polynomials, 50 of 56 rows win strictly and 42 of 54
projected slopes are vertices. Construction allows 16 input dimensions,
12 hidden units, 64 terms per support and 10,000 elimination pairs per witness.

A strict rounding reversal occurs for $\max(2^{-25},x+y-1)$ at
$(1,2^{-24})$. The second score is exactly $2^{-24}$. In binary32,
$1+2^{-24}$ rounds to one, so subtracting one leaves zero and the first
row wins. The comparison rounds inputs, products, left-to-right sums and
the final bias separately, using ties to even and the first maximizing row.
Overflow is excluded. A C program replays all six dyadic cases.

## Native arithmetic

[The C interface](csrc/tropical.h) provides rectangular GEMM and in-place
or out-of-place Floyd–Warshall closure in both orders and both integer widths.
Automatic dispatch selects AVX-512F, AVX2 or scalar at runtime on supported
x86 builds. Other targets use scalar. A forced unavailable path returns an
error. The library reserves the largest signed value for min-plus infinity
and the smallest for max-plus infinity. Each finite sum clips to the nearest
finite endpoint before reduction.

**Saturation can break associativity.** If $H$ is the largest finite value,
a path with costs $H,1,-1$ can give $H-1$ after early clipping. Its exact
cost is $H$. The native contract specifies increasing pivot order. Exact
shortest paths and improving-cycle detection require in-range intermediate
costs. Use `semiring.closure` for unbounded rational repeated squaring.

## Verification results

| Check | Result |
| --- | ---: |
| Corpus regenerated byte for byte | 39 records |
| Python tests per mode | 50 passed |
| Live arithmetic faults killed | 108 / 108 |
| Altered mathematical claims killed | 967 / 967 |
| Distinct corrupt records rejected | 3,841 / 3,841 |
| Native GEMM / closure outputs checked | 624 / 552 matrices |
| Differing bits across 229,696 output words | 0 |

`make parity` runs `python3 -I -B`, `python3 -I -O -B` and
`python3 -I -B -W error`. The graph tests enumerate simple paths and cycles
over all 512 directed three-vertex edge patterns with fixed rational weights.
Adversarial tests include an unattainable fixed point, a noncritical cycle,
a forged eigenvector and a wrong winner at a rounded tie.

The Python kernel oracle uses unbounded integers and checks in-range examples
against exact matrix arithmetic. The C self-test independently reduces each
product entry and relaxes bounded walks. A separate C proof checker verifies
all 17 graph records after a driver clears denominators with one positive
scale per graph. Its input bound is $10^{12}$ in magnitude after scaling.
The JSON parser and the full geometric proof checker run in Python.

## Single-thread measurements

One x86-64 run on square matrices of side 192, built with
`-std=c11 -O3 -Wall -Wextra -Werror`. Rates are nominal billions of candidate
updates per second, computed as $192^3$ divided by elapsed seconds and
$10^9$. Each entry uses the median of seven calls after warm-up, with
rotating execution order. Calls include dispatch and exclude allocation
and result comparison. Every timed result matched scalar.

| Operation | Bits | Scalar | AVX2 | AVX-512F | AVX2 speedup | AVX-512F speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Min GEMM | 32 | 0.966 | 6.482 | 8.611 | 6.71× | 8.92× |
| Min GEMM | 64 | 1.056 | 2.727 | 5.378 | 2.58× | 5.09× |
| Max GEMM | 32 | 1.037 | 6.663 | 9.558 | 6.42× | 9.22× |
| Max GEMM | 64 | 1.055 | 2.995 | 7.341 | 2.84× | 6.96× |
| Min closure | 32 | 1.094 | 8.074 | 10.741 | 7.38× | 9.82× |
| Min closure | 64 | 1.036 | 3.165 | 6.195 | 3.05× | 5.98× |
| Max closure | 32 | 1.067 | 7.964 | 10.744 | 7.47× | 10.07× |
| Max closure | 64 | 0.914 | 2.763 | 5.011 | 3.02× | 5.48× |

[Raw timings](data/benchmark.txt) include milliseconds per call. Rates depend
on the processor, compiler, matrix size and sparsity.

`SHA256SUMS` covers every tracked file except itself. After staging changes,
run `make manifest` and stage the refreshed checksums. Licensed under
[Apache-2.0](LICENSE).
