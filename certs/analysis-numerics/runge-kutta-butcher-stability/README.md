# Runge–Kutta order and stability certificates

This repository checks 15 Runge–Kutta formulas using exact integers,
rational numbers and pairs of rationals for $\mathbb Q(\sqrt3)$.
It also proves the explicit five-stage order barrier by deriving
the constant polynomial $1$ from 14 rooted-tree residuals.

## Reproduce

Run on Linux with Python 3.10 or newer, Make, `sha256sum` and a C11
compiler supporting the address and undefined-behavior sanitizers.
The Python code uses only the standard library.

```sh
make check
make bench
```

`make check` sets `OMP_NUM_THREADS=1`, checks the four files against
[SHA256SUMS](SHA256SUMS), regenerates their bytes in memory, verifies the
proofs, injects faults and runs the native tests with and without sanitizers.
The three Python modes are `-I -B`, `-I -O -B` and `-I -B -W error`.
Use `make regenerate` to rewrite the data and manifest, and `make clean`
to remove binaries.

The [native engine](native/README.md) compares signed margins, scaled
oscillator coordinates, energies, matrix residuals and flags across
32,771 rows. Runtime feature checks select scalar, AVX2 and AVX-512F
paths where supported. Every available path must match the scalar
output bit for bit and reject 2,688 injected faults. A separate Python
test checks all 14 output fields on every row. `make bench` reports
median time per row and speedup over scalar on the current host.

## Order

The [tree catalogue](data/trees.jsonl) has 1, 1, 2, 4, 9 and 20 trees
at orders one through six. The first eight cover order four. The first
17 cover order five. Across the [tableaux](data/methods.jsonl), all 79
required elementary weights equal $1/\gamma(t)$. Of 87 comparisons at
the next order, 76 have nonzero residuals, with at least one per formula.

| Order | Explicit formulas (stages) | Implicit formulas (stages) |
|---|---|---|
| 1 | Forward Euler (1) | Backward Euler (1) |
| 2 | Midpoint (2), Heun (2) | Midpoint (1), trapezoidal / Crank–Nicolson (2) |
| 3 | Kutta (3), Heun (3) | Radau IIA (2) |
| 4 | Classical RK4 (4), 3/8 rule (4), embedded Dormand–Prince (7) | Lobatto IIIA (3), Gauss–Legendre (2) |
| 5 | Dormand–Prince (7) | |

The two [Dormand–Prince updates](https://ketch.github.io/numipedia/methods/DP5.html)
share the stage matrix. Both pass their stated Taylor order. Their
stability polynomials have degrees six and seven for the main and
embedded updates respectively. For the other 13 formulas the checker
also verifies the exact Padé coefficient formula.

## Stability and conservation

All six implicit formulas have poles strictly in the right half-plane and
$E(y)=|Q(iy)|^2-|P(iy)|^2\ge0$, hence are A-stable. The table lists
$R=P/Q$ with $Q(0)=1$. The final column tests
$M=BA+A^\top B-bb^\top$ with $B=\operatorname{diag}(b)$.

| Formula | $P$ | $Q$ | $E$ | $R(\infty)$ | L-stable | B-stable | $M=0$ |
|---|---|---|---|---|---|---|---|
| Backward Euler | $1$ | $1-z$ | $y^2$ | $0$ | yes | yes | no |
| Implicit midpoint | $1+z/2$ | $1-z/2$ | $0$ | $-1$ | no | yes | yes |
| Trapezoidal | $1+z/2$ | $1-z/2$ | $0$ | $-1$ | no | no | no |
| Radau IIA | $1+z/3$ | $1-2z/3+z^2/6$ | $y^4/36$ | $0$ | yes | yes | no |
| Lobatto IIIA | $1+z/2+z^2/12$ | $1-z/2+z^2/12$ | $0$ | $1$ | no | no | no |
| Gauss–Legendre | $1+z/2+z^2/12$ | $1-z/2+z^2/12$ | $0$ | $1$ | no | yes | yes |

Implicit midpoint and Gauss preserve $q^2+p^2$ exactly on the harmonic
oscillator. A polynomial identity covers every rational step size.
Trapezoidal and Lobatto IIIA each share a stability function with a
symplectic method, yet fail the same dissipative contractivity test.

For a consistent explicit method, $M_{ii}=-b_i^2$ rules out $M=0$,
and $R'(0)=1$ makes its polynomial unbounded on the negative real axis.
At $z=-3$, forward Euler gives $-2$ and RK4 gives $11/8$. The RK4
negative endpoint lies between $-2.785293563406$ and $-2.785293563405$.

### Stiff scalar experiment

For $y'=-1000y$, $y_0=1$, take $z=-1000h$.

| $h$ | Forward Euler | Trapezoidal and implicit midpoint | Radau IIA |
|---|---|---|---|
| $1$ | $-999$ | $-499/501$ | $-997/502003$ |
| $2$ | $-1999$ | $-999/1001$ | $-1997/2004003$ |

At $h=1$, forward Euler gives $(-999)^n$ in exact arithmetic and
overflows binary32 on step 13. Trapezoidal alternates with slow decay.
The undamped sequence $(-1)^n$ is its stiff limit at fixed $n$.
Radau's one-step magnitude is about $0.001986$ at $h=1$ and falls below
$0.001$ at $h=2$. The [bit patterns](data/stiff.jsonl) record one rounding
of the exact multiplier followed by 13 binary32 multiplications, each
rounded to nearest with ties to even. The checker uses integer division
to reproduce rounding, including subnormals and overflow.

## Proofs and independent checks

* [Order, stability and quadratic invariants](docs/certificates.md) gives
  the derivations. [generate.py](generate.py) uses multisets, stage vectors
  and Neumann series. [verify.py](verify.py) uses leaf insertion, sums
  over vertex labels and polynomial determinants. The implementations
  share no arithmetic or tableau code.
* [The five-stage proof](docs/barrier.md) forces $c_4=c_5=1$ and then
  $0=1/24-1/30$. [barrier.py](barrier.py) verifies 33 polynomial identities.
  [replay.py](replay.py) independently recomputes the [certificate](data/barrier.jsonl)
  from trees and multipliers, encoding monomials by prime factorization.
* [The Dahlquist barriers](docs/dahlquist.md) give the zero-stable
  multistep order bounds and the A-stable multistep bound $p\le2$.

### Check a rational tableau

```python
from fractions import Fraction as F
from generate import elementary_weights

A = [[0, 0], [F(2, 3), 0]]
b = [F(1, 4), F(3, 4)]
c = [0, F(2, 3)]
phi = elementary_weights(A, b, c, through=4)
print(phi["(())"])  # 1/2
```

A leaf is `()`. A parent wraps its sorted child strings in parentheses.
The input must have $c=A\mathbf1$. In JSONL, rationals use reduced strings,
$a+b\sqrt3$ with $b\ne0$ uses `[a,b]` as two strings, and polynomial
coefficients start at degree zero. The variable for `E` is $y^2$.

[Apache License 2.0](LICENSE)
