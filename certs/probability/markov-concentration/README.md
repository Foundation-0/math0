# Markov concentration certificates

Check 28 finite probability certificates with Python integers and reduced fractions.
A separate C11 implementation checks graph witnesses and computes fixed-point
transition steps, total variation distances and cut flows.

The corpus includes six reversible walks, four chain obstructions, fifteen
martingale, local lemma and concentration examples, and three binary64 failures.
The verifier checks these specific instances. The underlying solvers also accept
other small inputs.

## Run

Use Python 3.10 or later on Linux. The Makefile uses Make, a C11 compiler
and standard command-line utilities. SIMD dispatch needs x86 function target
attributes. The Python code uses only the standard library. No network access
is needed.

```sh
make verify                 # Python only
make check                  # checksums, native build, three isolated test runs
make parity                 # compare stdout for every Python file in all modes
make benchmark              # checked integer kernels
make clean
make CPPFLAGS=-DMC_SCALAR_ONLY test
make clean                  # rebuild before switching compiler flags
```

`make check` runs 60 tests per mode with `-I -B`, `-I -O -B` and `-I -B -W error`.
It requires every test to run. The tests kill 128 targeted source mutations and
reject 672 distinct corrupt records. They also rebuild the corpus byte for byte.
The mutation tests change individual expressions in memory and remove selected
guards. They use both valid certificates and deliberately false claims.

To replay a separate copy or regenerate the canonical bytes, run

```sh
python3 -I -B src/markovcert/suite.py --emit > copy.jsonl
python3 -I -B src/markovcert/suite.py copy.jsonl
cmp data/certificates.jsonl copy.jsonl
```

Each ASCII JSON line has sorted keys, no extra whitespace and a final newline.
Rationals are strings such as `"-1/2"` and `"3"`. The decoder rejects duplicate
keys, floating-point numbers, noncanonical rationals and lines above 256 KiB.
The full file must contain one record per expected identifier in sorted order.
After an intentional fixture change, use `make regenerate`. Stage any new files
before running `make manifest`. `SHA256SUMS` covers every tracked file except
itself.

## Reversible chains

For the simple random walk, $P_{ij}=A_{ij}/d_i$ and $\pi_i=d_i/(2m)$ with
$m$ undirected edges. The checks include nonnegativity, row mass, stationarity
and detailed balance. Each cut mask has bit $i$ set for vertex $i$. The least
mask wins ties among nonempty sets of stationary mass at most one half.

| Graph | Vertices | Edges | Mask | $\Phi$ | $1-\lambda_2$ | Pair | $R_{\rm eff}$ | Commute |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| Path | 5 | 4 | 3 | 1/3 | $(2-\sqrt{2})/2$ | 0, 4 | 4 | 32 |
| Cycle | 6 | 6 | 7 | 1/3 | 1/2 | 0, 3 | 3/2 | 18 |
| Two 4-cliques and a bridge | 8 | 13 | 15 | 1/13 | $(19-\sqrt{265})/24$ | 0, 7 | 2 | 52 |
| 3-cube | 8 | 12 | 15 | 1/3 | 2/3 | 0, 7 | 5/6 | 20 |
| Petersen | 10 | 15 | 31 | 1/3 | 2/3 | 0, 2 | 4/5 | 24 |
| Paley expander | 13 | 39 | 63 | 4/9 | $(13-\sqrt{13})/12$ | 0, 2 | 14/39 | 28 |

The generator minimizes $Q(S,S^c)/\pi(S)$ by summing directed stationary flow.
The checker independently enumerates undirected edge boundaries and compares
integer cross products. Both scans are exponential in the number of vertices.

The gap uses the second largest eigenvalue in algebraic order. With
$D=\operatorname{diag}(\pi)$, the checker pins the last coordinate to zero and
multiplies out the supplied $LDL^\top$ factorization of

$$D(I-P)-a(D-\pi\pi^\top).$$

Nonnegative pivots certify the lower endpoint $a$. A nonconstant test vector
gives the upper endpoint $b$ by its Rayleigh quotient. The verifier requires
$\Phi^2/2\le a\le b\le 2\Phi$. The endpoints coincide for three graphs. For
each irrational gap it checks a quadratic with exactly one root in the interval
of width at most $2^{-24}$. Applying the factored polynomial to every basis
vector proves it annihilates $I-P$. All other factors have roots outside the
interval. The radicals in the table therefore require no floating-point evaluation.

For each terminal pair the generator solves two absorbing hitting-time systems
and a grounded unit-current Laplacian system. The checker tests every residual,
including the current at ground, and checks $H(u,v)+H(v,u)=2mR_{\rm eff}(u,v)$.
The tests repeat the identity for all 204 unordered pairs. The independent
[C checker](csrc/graph.h) verifies walk, cut and electrical claims for simple
graphs with 2–16 vertices and a common denominator and numerators at most
$2^{50}$. Spectral verification runs in Python.

The obstruction records exhibit a row of mass 5/4, forward and reverse cycle
products 27/64 and 1/64, a bipartite eigenvector of eigenvalue −1, and a proper
closed class. A positive algebraic gap alone cannot certify convergence of a
periodic walk.

## Stopping, local dependence and tails

| Example | Exact check |
|---|---|
| Fair ruin, $N=10$ | Win probability $k/10$ and mean duration $k(10-k)$ at every state |
| Biased ruin, $N=8$, $p=3/5$, $k=4$ | Win probability 81/97 and mean duration 1300/97 |
| Symmetric local lemma | Bad mass 1/8, common $x=1/3$, smallest threshold 4/27 |
| Asymmetric local lemma | Bad mass 1/8, center threshold 64/375, leaf threshold 2/15 |
| Tight Cantelli | Masses 2/3 at 0 and 1/3 at 3, mean 1, variance 2, tail and bound both 1/3 at $t=2$ |
| Adaptive Azuma | Six steps, tail 1/16 at $t=4$, exponent 8/15 |
| Independent trials | Centered tail 53/576 at $t=2$, Hoeffding exponent 4/3, Bernstein exponent 144/131 |

The solvers are importable from `src`. For example, run the following from
the repository root.

```sh
python3 -I -B - <<'PYTHON'
import sys
from fractions import Fraction
sys.path.insert(0, "src")
from markovcert.probability import ruin
win, time = ruin(8, Fraction(3, 5))
print(win[4], time[4])
PYTHON
```

The biased ruin formulas use powers of $(1-p)/p$. Both vectors must solve the
boundary recurrences exactly. For stopped doubling the losing branch at time
$n$ has wealth $1-2^n$ and mass $2^{-n}$. The affine update preserves conditional
expectation for every wealth. The mean stays zero at each finite horizon, yet
the stopped wealth converges almost surely to one. The family lacks uniform
integrability, so passing the limit through expectation fails.

For signed clauses and hypergraph coloring, shared variables define the
dependency graph. The checker counts bad assignments and verifies each
$p_i\le x_i\prod_{j\in\Gamma(i)}(1-x_j)$ or identifies the failed inequalities.
Failure of a proposed witness alone does not imply infeasibility. Separate
exhaustive searches settle all six examples.

The finite-law checks compare exact event masses against Markov, Chebyshev,
Cantelli and Paley–Zygmund bounds. A forged variance of 1 would give the false
Cantelli bound 1/5. The adaptive tree checks every conditional mean and increment.
For $x\ge0$, the degree-eight polynomial gives the rational upper bound
$e^{-x}\le 1/\sum_{j=0}^8 x^j/j!$. The checker evaluates the denominator by
Horner's rule and compares with the enumerated tail.

## Binary64 contrasts

These examples replay a fixed order of operations. Hexadecimal strings preserve
the rounded values. Probability errors are measured by summing those values as
exact fractions.

* With a $10^{-10}$ bridge between two four-state blocks, 4,096 unnormalized
  power steps give a mass error of about $-1.8964\times10^{-14}$. An integer
  rollout retains exactly one unit of mass.
* With a $10^{-18}$ bridge between nine-state blocks, the computed Rayleigh
  upper bound on the gap is $-2^{-52}$. The true quotient is $2\times10^{-18}/9$.
* Two tridiagonal solves for $N=180$, $p=99/100$ lose mass at state 1. At state
  179 the loss probability rounds to zero despite its exact value
  $98/(99^{180}-1)$.

## Fixed-point kernels

[The C API](csrc/markov.h) accepts nonnegative Q30 numerators summing to
$S=2^{30}$. A step returns the exact Q60 product in signed 64-bit lanes.
Each component is at most $S^2$. The L1 numerator divided by $2S$ is total
variation distance. Scans return flow and mass for supplied masks, with
conductance equal to `flow / (mass * S)`. Steps and L1 support up to 4,096
states. Masks support up to 64. Only a complete scan certifies a global minimum.

Projection back to Q30 is explicit. Differencing floored cumulative sums
preserves mass and changes each component by less than one Q30 unit. Errors
can accumulate over projected steps. The tests cover nine-step dense rollouts
at 20 sizes from 1 to 129, plus 15 exactly representable lazy-cycle steps checked
against fractions. Scalar, AVX2 and AVX-512F produced identical integers.
Runtime dispatch exposes only supported paths.

One single-thread Linux x86-64 run gave the following median CPU microseconds
per call. The last two columns compare AVX-512F to the indicated baseline.

| Workload | Python | Scalar C | AVX2 | AVX-512F | vs Python | vs scalar |
|---|---:|---:|---:|---:|---:|---:|
| Step, 256 states | 12098.028 | 58.540 | 22.248 | 14.215 | 851.06× | 4.12× |
| L1, 512 states | 144.349 | 3.542 | 3.258 | 2.957 | 48.81× | 1.20× |
| 256 cuts, 32 states | 9899.328 | 331.669 | 57.653 | 46.907 | 211.04× | 7.07× |

The benchmark validates each result first and times seven batches per path.
Native calls include validation and the foreign function call, reuse packed
buffers and exclude packing and output conversion. The Python oracle constructs
its output on every call. Peak benchmark RSS was 24,604 KiB. Timings depend on
hardware, compiler and system load. On these short L1 calls, SIMD can also be
slower than scalar C. Timing and RSS reports go to standard error.
