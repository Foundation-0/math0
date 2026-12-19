# Exact LP certificates and simplex traces

Check a proposed solution, an infeasibility proof or an improving ray for

$$\max\{c^\top x : Ax\le b,\ x\ge 0\}.$$

The Python verifier uses integers and reduced fractions. Independent C11 kernels
check fixed-point witnesses and fraction-free pivots. The repository includes
65 replayable records, from a two-variable optimum to a simplex run that
visits all 32 vertices of a five-dimensional cube.

## Run

Use Python 3.10 or later. The native build targets Linux with Make, a C11
compiler and its address and undefined-behavior sanitizers. No package
installation, network access or model weights are needed.

```sh
python3 -I -B src/verify.py             # verify the supplied records
python3 -I -B src/verify.py --generate | cmp - data/certificates.jsonl
make test                              # native checks and Python unit tests
make check                             # hashes, native, portable, sanitizers, parity
make bench                             # single-threaded throughput
```

To verify your own certificate, pass a JSON Lines file or use standard input.
This example attains the bound $2x\le1$ at $x=1/2$.

```sh
python3 -I -B src/verify.py - <<'JSON'
{"kind":"optimal","name":"unit","A":[["2"]],"b":["1"],"c":["1"],"x":["1/2"],"y":["1/2"],"value":"1/2"}
JSON
```

Every LP record needs `kind`, a unique `name`, row-major `A`, `b`, `c` and
the witness fields below. Names match `[a-z][a-z0-9-]{0,79}`. Use canonical
rational strings of at most 512 characters, such as `"0"`, `"-3"` and
`"5/7"`. Duplicate keys, extra fields, decimals and unreduced fractions fail.
The command stops at the first rejection with a line number and a nonzero
exit code. The caller supplies the LP as well as the witness. Compare the LP
with the intended problem before relying on a certificate.

## What the checker proves

For primal slack $p=b-Ax$ and dual slack $q=A^\top y-c$, the exact gap is

$$b^\top y-c^\top x = y^\top p+x^\top q.$$

| Kind | Count | Witness fields | Required conditions |
| --- | ---: | --- | --- |
| `optimal` | 17 | `x`, `y`, `value` | $x,y,p,q\ge0$, both objectives equal the value, every $y_i p_i$ and $x_j q_j$ is zero |
| `infeasible` | 14 | `y`, `contradiction` | $y\ge0$, $A^\top y\ge0$, $b^\top y$ equals the claimed negative number |
| `unbounded` | 14 | `x0`, `d`, `slope` | $x_0$ feasible, $d\ge0$, $Ad\le0$, $c^\top d$ equals the claimed positive slope |

A Farkas witness would force $0\le x^\top A^\top y\le b^\top y<0$ for
any feasible point. A recession witness gives feasible $x_0+t d$ for every
$t\ge0$. The objective grows linearly without bound. When both primal and
dual are feasible, the gap identity bounds the primal objective from above.

These alternatives exhaust rational LPs. Apply [Farkas' lemma](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=277)
first to primal feasibility. If the primal is feasible, apply it to
$-A^\top y\le -c,\ y\ge0$. Dual infeasibility gives exactly the improving
direction above. Otherwise strong duality gives an optimal pair. Rational
systems admit rational basic witnesses after adding slacks and normalizing
the strict inequalities. The checker verifies supplied evidence. It does
not search for witnesses to arbitrary LPs.

The remaining records cover four fixed matrices, seven pivot paths, five
forgeries and four rounding failures. Each specialized record is tied to its
named instance in [the corpus](data/certificates.jsonl).

## Total unimodularity

For an integral matrix, [Hoffman–Kruskal](https://www2.mathematik.tu-darmstadt.de/~paffenholz/daten/preprints/ln.pdf#page=98)
characterizes total unimodularity by integrality of the polyhedron for every
integral right-hand side. Here we enumerate every nonempty square minor of
each listed matrix. We also check every choice of independent tight rows of
the system augmented with the coordinate bounds, for the specified right-hand
side. Distinct feasible bases can represent the same vertex.

| Matrix | Shape | Minors | Feasible bases | Vertices | LP optimum | Integer optimum |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Directed incidence | 4 × 5 | 125 | 20 | 5 | 37 | 37 |
| Signed paths on a tree | 4 × 5 | 125 | 30 | 22 | 29 | 29 |
| Interval columns | 4 × 5 | 125 | 38 | 23 | 23 | 23 |
| Triangle | 3 × 3 | 19 | 14 | 5 | 1/2 | 1/3 |

All 375 minors in the first three cases are in $\{-1,0,1\}$ and all 50
vertices are integral. The triangle has determinant 2. Its three pairwise
bounds $x_i+x_j\le1$ give a unique optimum at $(1/2,1/2,1/2)$ for the
average of the coordinates. At most one integer coordinate can be positive.
The verifier checks all eight binary points. Construction uses cofactors and
Cramer's rule. Verification uses exact elimination. The exhaustive searches
are intended for small matrices.

## Simplex paths

The objective row uses $A_{aug}^\top y-c_{aug}$ with slacks appended.
Dantzig chooses the most negative entry, breaking ties by index.
[Bland's rule](https://doi.org/10.1287/moor.2.2.103) chooses the smallest
eligible index. Both break minimum-ratio ties by the smallest basic variable
index. Variables are numbered from one.

| Instance | Rule | Pivots | Result |
| --- | --- | ---: | --- |
| Beale, $c_1=10$ | Dantzig | 6 | Period 6 at 0 |
| Beale, $c_1=10$ | Bland | 7 | Optimum 1 |
| Beale, $c_1=3/4$ | Dantzig | 6 | Period 6 at 0 |
| Beale, $c_1=3/4$ | Bland | 6 | Optimum 5/4 |
| Klee–Minty, $d=3$ | Dantzig | 7 | 8 vertices, optimum 125 |
| Klee–Minty, $d=4$ | Dantzig | 15 | 16 vertices, optimum 625 |
| Klee–Minty, $d=5$ | Dantzig | 31 | 32 vertices, optimum 3125 |

The two tableaux illustrate [Beale's 1955 cycling construction](https://doi.org/10.1002/nav.3800020406)
using the [integer-objective](https://sites.math.rutgers.edu/~zeilberg/akherim/ELPA.pdf#page=140)
and [quarter-coefficient](https://www.uni-koblenz.de/de/mathematik-naturwissenschaften/mathe/personen/lehrbeauftragte/willems/lehre/linopt1on1-pdf/%40%40display-file/file#page=73)
forms. Both visit the same ordered bases under Dantzig's rule.

```text
(5,6,7) → (1,6,7) → (1,2,7) → (3,2,7) → (3,4,7) → (5,4,7) → (5,6,7)
```

Every step has length zero. The first six bases are distinct and the seventh
reconstructs the initial tableau with an improving column. Deterministic
pivoting therefore repeats forever. Bland reaches $(1,0,1,0)$ in both cases.

For the cubes, $b_i=5^i$, $c_j=2^{d-j}$ and the diagonal is one. Below it
$A_{ij}=2^{i-j+1}$, and above it entries are zero. The tests check distinct
vertices, strictly increasing objectives and reflected Gray order of the
positive coordinates. The generator pivots a tableau. The verifier solves
the basis and transposed basis equations afresh at every state and checks
the entering column, ratio test and terminal dual.

## How a false certificate can look valid

- In the forged optimal pair, $A=1$, $b=2$, $c=1$, $x=1$ and $y=2$. Both
  points are feasible. The two complementarity products are 2 and 1, giving
  a gap of 3. Four Farkas forgeries test positive and zero bounds, a negative
  multiplier and a negative column of $A^\top y$.
- Let $N=2^{24}$ for binary32 or $2^{53}$ for binary64. Maximize $x_1$
  with rows $(N,1)$ and $(N+1,1)$, both bounded by $N$. Rounding $N+1$
  to $N$ changes the determinant from $-1$ to zero. A solver taking the
  smaller axis intercept returns $(1,0)$ with zero rounded slack. The second
  constraint is violated by 1. The exact optimum is $N/(N+1)$.
- Even with exactly representable inputs, the sum $N+1$ rounds down to $N$.
  For $x_1+x_2\le N$ and $x_2\le1$, a rounded checker accepts $(N,1)$
  when maximizing $x_1+x_2$. The true objective at this infeasible point
  exceeds the feasible maximum by 1.

These are explicit round-to-nearest, ties-to-even calculations with a
specialized two-variable solver and checker. They make no prediction about
a particular external solver. Each obstruction record passes only when the
expected failure is reproduced.

## Native arithmetic

[The C API](csrc/lp.h) takes contiguous row-major arrays of signed 64-bit
integers. Encode every input as its value times the same positive integer
$S$. With these encoded arrays, `lp_residuals` computes $Sb-Ax$ and
$A^\top y-Sc$ at scale $S^2$. The two complementarity dots have scale $S^3$.
The optimal-pair checker requires nonnegative variables and residuals and
zero dots. Nonnegativity then forces every product to vanish. Separate
entry points check the two ray certificates.

For a nonpivot row $r$, pivot row $v$, column $k$ and previous pivot $D$,
`lp_pivot` computes $(v_k r_j-r_k v_j)/D$ for every entry.
`lp_verify_pivot` checks a proposed row including the eliminated entry.
Both reject zero pivots, zero divisors and inexact division.

- The native API requires positive dimensions. Products, partial sums,
  numerators and results must fit in signed 64 bits. Discard outputs on
  errors. Use the rational checker when the input or intermediates exceed
  this range.
- Automatic dispatch selects AVX-512F, AVX2 or scalar according to runtime
  support. Explicit unsupported selections return an error. SIMD uses
  widening signed 32-bit products with 64-bit accumulation after bounding
  the operands. Wide inputs take the checked scalar path. Division uses
  scalar arithmetic. `make portable` disables intrinsics.
- The Python oracle computes expected integers and fractions independently.
  Tests span a 9 × 22 grid of matrix shapes, 110 pivot cases and all 78
  pivots of the recorded paths. Each dispatch selection checked 311
  nonpivot row updates with zero differing bits and rejected 2,992
  single-bit changes to proposed rows.

### Sample throughput

One x86-64 run, in millions of entries per second. Each cell reports the
median of five single-threaded CPU-time samples of at least 8,388,608 entries.
Residual rates count a matrix coefficient once for the combined primal and
dual calculation. The timings include dispatch and bounds checks. They
depend on the machine, compiler and operand range.

| Operation | Scalar | AVX2 | AVX-512F |
| --- | ---: | ---: | ---: |
| Residuals, 64 × 64 | 977.69 | 2921.84 (2.99×) | 3358.13 (3.43×) |
| Residuals, 127 × 257 | 934.61 | 2787.44 (2.98×) | 3209.17 (3.43×) |
| Residuals, 256 × 512 | 922.03 | 2797.14 (3.03×) | 3396.20 (3.68×) |
| Residuals, 1024 × 1024 | 559.73 | 2420.95 (4.33×) | 2570.83 (4.59×) |
| Dot, 4096 | 1370.24 | 2167.60 (1.58×) | 2307.10 (1.68×) |
| Pivot, 4096, $D=1$ | 1238.90 | 2028.68 (1.64×) | 2198.27 (1.77×) |
| Verify, 4096, $D=1$ | 818.24 | 1213.81 (1.48×) | 1285.81 (1.57×) |
| Verify, 4097, $D=-3$ | 250.95 | 270.06 (1.08×) | 288.54 (1.15×) |

## Reproducibility

`make check` runs each Python file with `-I -B`, `-I -O -B` and
`-I -B -W error`, checks exit status and compares standard output. The
37 unit tests include two independent adversarial suites.

| Suite | Result | How a case passes |
| --- | ---: | --- |
| [Verifier mutations](tests/test_mutations.py) | 127/127 killed | Changing one expression in the exact checker changes a verdict on a labeled case. Unexpected exceptions fail the test. |
| [Corrupt records](tests/test_corrupt.py) | 715/715 rejected | The decoder rejects 325 altered claims, 130 syntax errors, 130 schema violations, 65 duplicate keys and 65 type errors. |

The native self-test ran 7,211 checks with automatic dispatch and all three
backends, including a separate sanitizer run. The portable build ran 3,609.
`SHA256SUMS` covers every tracked file except the manifest itself.

Licensed under [Apache-2.0](LICENSE).
