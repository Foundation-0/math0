# Orthogonal polynomial certificates

Verify 290 certificates with exact arithmetic, then check an integer Clenshaw
evaluator and a discrete Chebyshev transform against independent finite sums.
The certificates use probability measures throughout. This keeps the moments
and squared norms rational even for the Hermite and Chebyshev families.

## Run

Use Python 3.10 or later, make, a C11 compiler and `sha256sum`. The full build
targets Linux with address and undefined-behavior sanitizers. The Python
verifier uses only the standard library and works without a compiler.

```sh
python3 -I -B certify.py
make check
make -s bench
```

`make check` runs the native checks, all 37 Python tests, the mutation and
corruption suites, sanitizers and file checksums. It repeats the Python suite
with `-I -B`, `-I -O -B` and `-I -B -W error`. Builds are serial and set
`OMP_NUM_THREADS=1`. Use `make regenerate` to reproduce
[data/certificates.jsonl](data/certificates.jsonl) and `make checksums` to
check every tracked file except the checksum manifest itself.

| Record | Count | What the verifier checks |
|---|---:|---|
| Family | 9 | 126 recurrence steps, 1,764 Gram entries, 126 positive leading minors |
| Christoffel–Darboux | 117 | 7,371 bivariate coefficients and 117 confluent identities |
| Interlacing | 108 | 1,512 disjoint root intervals within their respective pairs |
| Signed measure | 1 | Negative square and indefinite Hankel matrix |
| Quadrature | 50 | 550 exact monomials and 50 failures at the next degree |
| Floating-point drift | 5 | Exact projection and evaluation at 189 grid points |

To check another complete corpus, run `python3 -I -B certify.py --file copy.jsonl`.
Each line is one compact, key-sorted ASCII JSON object with a final LF.
Rationals are reduced strings such as `"-3/5"` or `"0"`. Coefficients ascend
from the constant term. The reader enforces case order, field sets, dimensions
and a 32 KiB line limit before accepting a corpus.

## Recurrences and positivity

Start with $p_{-1}=0$, $p_0=1$ and write
$p_{n+1}=(A_n x+B_n)p_n-C_n p_{n-1}$. Each family stores $p_0$ through
$p_{13}$, and the final recurrence step predicts $p_{14}$. The verifier
checks the latter's normalization and its integrals against $1,x,\ldots,x^{13}$.
The table gives unnormalized densities on the indicated supports and two
results after normalization to unit mass.

| Family | Density | Support | $h_2$ | $\det H_2$ |
|---|---|---|---:|---:|
| Legendre | $1$ | $[-1,1]$ | 1/5 | 4/135 |
| Chebyshev $T$ | $(1-x^2)^{-1/2}$ | $[-1,1]$ | 1/2 | 1/16 |
| Chebyshev $U$ | $(1-x^2)^{1/2}$ | $[-1,1]$ | 1 | 1/64 |
| Hermite $H$ | $e^{-x^2}$ | $\mathbb R$ | 8 | 1/4 |
| Hermite $He$ | $e^{-x^2/2}$ | $\mathbb R$ | 2 | 2 |
| Laguerre | $e^{-x}$ | $[0,\infty)$ | 1 | 4 |
| Jacobi $(1/3,2/5)$ | $(1-x)^a(1+x)^b$ | $[-1,1]$ | 588/1763 | 273375000/14939522723 |
| Jacobi $(-3/4,-1/4)$ | same | $[-1,1]$ | 105/2048 | 35/1024 |
| Jacobi $(3/2,-2/3)$ | same | $[-1,1]$ | 2/17 | 119439360/50272012111 |

[The generator](src/families.py) takes moments from powers of a rational
tridiagonal matrix. The verifier integrates monomials from the measures
independently, contracts the full Gram matrix and factors
$H_n=(\mu_{i+j})_{i,j=0}^n$ by exact $LDL^\top$. The tests also compute
each determinant by fraction-free Bareiss elimination.

For leading coefficients $k_i$, the pivots are $d_i=h_i/k_i^2$. The monic
Jacobi matrix has diagonal $-B_i/A_i$, unit superdiagonal and subdiagonal
$d_i/d_{i-1}=C_i/(A_i A_{i-1})>0$. Diagonal similarity gives the symmetric
Golub–Welsch matrix with off-diagonals $\sqrt{d_i/d_{i-1}}$. Keeping the
monic form avoids rounding these square roots. Its spectral measure at
the first coordinate realizes the checked moments. These are finite
[Favard certificates](https://dlmf.nist.gov/18.2.viii) through $H_{13}$.
For the signed measure $2\delta_0-\delta_1$, both $\det H_1$ and
$\int (x+1)^2\,d\mu$ equal $-2$.

[The identity verifier](src/identities.py) compares coefficients after
multiplying by $x-y$ for every $0\le n\le12$.

$$
(x-y)\sum_{j=0}^n \frac{p_j(x)p_j(y)}{h_j}
=\frac{k_n}{k_{n+1}h_n}
\bigl(p_{n+1}(x)p_n(y)-p_n(x)p_{n+1}(y)\bigr).
$$

On the diagonal it checks the derivative formula against the same sum of
squares, which is at least one from the constant term. For adjacent degrees
$1\le n\le12$, bisection uses sign changes of principal determinants.
Separate Euclidean Sturm chains certify exactly one root in each open
interval and strict alternation between the two degrees. The conventions
follow the [classical recurrences](https://dlmf.nist.gov/18.9.i).

## Quadrature

For each order $n=1,\ldots,10$, the [rule](src/quadrature.py) stores a
monic node polynomial $D$ and a numerator $A$. The rational function
$A(z)/D(z)=\sum_i w_i/(z-x_i)$ encodes the nodes and weights exactly.
Signed polynomial remainders certify simple real poles and positive residues.
Laurent coefficients give the rule on every monomial through degree $2n$.
Eight rules also list all nodes and weights as explicit rationals.
For example, the three-node uniform discrete rule uses $1,6,11$ with
weights $7/25,11/25,7/25$. Even the two-node Legendre rule needs irrational
nodes, $\pm1/\sqrt{3}$.

| Rule | Probability measure | Nodes | Integral minus rule on $x^6$ at $n=3$ |
|---|---|---:|---:|
| Gauss–Legendre | Uniform on $[-1,1]$ | $n$ | 4/175 |
| Gauss–Chebyshev $U$ | Semicircle on $[-1,1]$ | $n$ | 1/64 |
| Gauss–Lobatto | Uniform on $[-1,1]$ | $n+1$ | −16/525 |
| Discrete Chebyshev | Uniform on $0,\ldots,12$ | $n$ | 1584 |
| Hahn | Mass proportional to $(j+1)\binom{14-j}{2}$ on the same grid | $n$ | 42636/49 |

All five rules integrate every polynomial through degree $2n-1$.
Lobatto fixes both endpoints, giving degree $2m-3$ for $m=n+1$ nodes.
At degree $2n$ the Gaussian witness is $D^2$. For Lobatto it is
$D^2/(1-x^2)$. Each vanishes on all nodes and has strictly positive integral.
`quadrature_sum(record, coefficients)` evaluates any rational polynomial
by reduction modulo $D$.

## Floating-point contrast

On $x=j/n$ the target is $T_n(2x-1)+T_{n-1}(2x-1)/2+1/4$.
[Exact projection](src/drift.py) uses shifted arcsine moments. Rational
Clenshaw agrees with monomial Horner at every point, including $7/4$ at
$x=1$. Partial-pivot Vandermonde solves lose at least 99% relative accuracy
in the leading coefficient. Direct rounded moment contraction makes three
squared norms negative. The true squared norm of the top mode is $1/2$.

| Arithmetic | Degree | Condition lower bound, rounded down | Fitted value at 1 | Rounded Gram diagonal, approx. |
|---|---:|---:|---:|---:|
| binary32 | 16 | $1.77\cdot10^{12}$ | 187/128 | −1.60e15 |
| binary32 | 24 | $2.95\cdot10^{18}$ | 5/2 | −3.85e26 |
| binary64 | 32 | $4.51\cdot10^{24}$ | 608398561/134217728 | 1.10e30 |
| binary64 | 48 | $9.73\cdot10^{36}$ | 261011839/33554432 | −4.84e53 |
| binary64 | 64 | $1.97\cdot10^{49}$ | 3349838355/16777216 | 1.76e79 |

For the monomial coefficient vector $c$, the bound is
$(n+1)\lVert c\rVert_\infty/\lVert Vc\rVert_\infty$.
The examples use explicit operation order and round each step to the
selected precision. They illustrate these particular fits.

## Native checks and performance

[The C API](csrc/kernels.h) takes signed 32-bit inputs and writes signed
64-bit results. For $q$ a power of two through 32768, mode $k$ is $q^k$
times $T_k(x/q)$, $k!P_k(x/q)$ or $H_k(x/q)$. A shared binary point on
the coefficients carries through unchanged. The discrete transform returns
unnormalized uniform Hahn projections for up to 64 grid points. Both
kernels reject a batch before writing if absolute intermediate bounds
exceed `INT64_MAX`. This can reject inputs that would fit after cancellation.

The build uses `-std=c11 -O3 -Wall -Wextra -Werror`. On x86, compiler
vector extensions and per-function targets allow runtime dispatch without
global ISA flags. Other targets use scalar code. The [Python oracle](src/oracle.py)
uses binomial sums. [Native checks](csrc/check.c) use forward recurrences
and finite differences. On the measured system scalar, AVX2, AVX-512F and
automatic dispatch had zero differing bits across 165,496 Python comparisons
and 109,728 native comparisons.

After Python clears common denominators, [a separate C verifier](csrc/gram.c)
checks every Gram entry. It bounds each integer residual below
$197\cdot10^{192}$ in magnitude. The product of its 27 distinct primes
exceeds $10^{216}$, so zero residues prove equality.

Throughput below is in millions of columns per second at batch size 8192
on one x86-64 thread. Each timing is the median of five process-clock trials
including dispatch and bounds checks. The [48 measurements](data/benchmark.csv)
also cover batches of 128. Speedups depend on input bounds and hardware.

| Kernel | Degree | Scalar | AVX2 | AVX-512F | AVX2 speedup | AVX-512F speedup |
|---|---:|---:|---:|---:|---:|---:|
| Chebyshev | 12 | 100.569 | 250.926 | 438.015 | 2.495× | 4.355× |
| Chebyshev | 20 | 61.113 | 59.830 | 85.699 | 0.979× | 1.402× |
| Legendre | 6 | 180.269 | 456.551 | 720.586 | 2.533× | 3.997× |
| Legendre | 10 | 113.567 | 113.591 | 152.668 | 1.000× | 1.344× |
| Hermite | 8 | 143.433 | 382.503 | 692.539 | 2.667× | 4.828× |
| Hermite | 12 | 100.375 | 102.896 | 136.927 | 1.025× | 1.364× |
| Discrete | 4 | 16.270 | 41.942 | 68.473 | 2.578× | 4.209× |
| Discrete | 8 | 10.325 | 19.086 | 25.319 | 1.848× | 2.452× |

[Source mutation tests](tests/mutations.py) detected 140 of 140 single
arithmetic edits using fixed probes with pinned reference results.
Compilation errors and exceptions fail the suite. [Record challenges](tests/corruptions.py)
rejected 1,085 of 1,085 distinct canonical forgeries, including incorrect
CD scales, false root intervals and invented degree-$2n$ exactness.

Licensed under [Apache-2.0](LICENSE).
