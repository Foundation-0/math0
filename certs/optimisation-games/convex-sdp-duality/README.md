# Exact SDP certificates

In a three-by-three semidefinite program, the primal optimum can be **1**
while the dual optimum is **0**. Both optima are attained. Restricting the
primal to its minimal face gives a new dual that attains **1**.

This repository contains [24 checkable certificates](data/certificates.jsonl)
for semidefinite programs, graph relaxations and polynomial positivity.
The Python checker uses integers, reduced fractions and three specified
real algebraic fields. A separate C11 checker verifies rational matrix pairs.
The batch kernels compare scalar and SIMD results against an integer oracle.
All proof decisions are exact.

## Run the checks

The certificate reader needs Python 3.10 or newer and the standard library.
Run these commands from the repository root.

```sh
python3 -I -B verify.py
python3 -I -B verify.py --generate | cmp data/certificates.jsonl -
python3 -I -B src/drift.py
```

For the full suite use a Linux environment with Make, a C11 compiler
supporting `__int128`, and `sha256sum`. No solver, training weights or
network connection is needed. The Makefile sets `OMP_NUM_THREADS=1` and
`WEIGHTS=0`.

```sh
make check
make parity
make bench
```

`make check` validates the file manifest, builds the native checkers,
runs 70 unit tests and the adversarial suites in each Python mode, then
exercises a separate scalar-only build and the rounding examples.
The modes are `-I -B`, `-I -O -B` and `-I -B -W error`.
Run `make scripts` to execute every Python file separately and compare
standard output in the three modes. Direct native tests build missing
libraries on demand.
Use `make clean` before rebuilding with a different compiler.

## What the witnesses establish

### Duality

The minimization convention uses $\mathcal A(X)=b$ and
$S=C-\mathcal A^*(y)$. The checker reconstructs $X$ and $S$ from their
$LDL^\top$ factors with nonnegative pivots. At a claimed zero gap it
compares both objectives and checks every entry of $XS$.

| Record | Primal value | Dual value | Evidence |
| --- | ---: | ---: | --- |
| fixed-diagonal | $-6$ | $-6$ | Rank-one optimum |
| trace-projector | $1/3$ | $1/3$ | Scaled orthogonal projector |
| rank-one | $2/5$ | $2/5$ | Singular factors with a zero first pivot |
| finite-gap | $1$ | $0$ | Zero rows force both objective values |
| reduced-face | $1$ | $1$ | Compression to the exposed face |
| unattained | $0$ infimum | $0$ | Feasible path with cost $1/k$, determinant $-1$ at cost zero |

For the gap example, minimize $X_{22}$ subject to $X_{11}=0$ and
$X_{22}+2X_{13}=1$. Positive semidefiniteness forces $X_{13}=0$.
In the dual, $S_{33}=0$ forces $S_{13}=-y_2=0$. Neither side is
strictly feasible. The unattained example has a strictly feasible
primal and lacks a strictly feasible dual.
[Derivations and reusable Python API](docs/duality.md)

### Max-Cut and Lovász theta

The Goemans–Williamson objective is $\langle L_G,X\rangle/4$ with
unit diagonal. The theta program maximizes $\langle J,X\rangle$ with
trace one and zeros on edges. Each optimum has matching primal and dual
evidence. For theta, the last column gives
$\alpha(G)\le\vartheta(G)\le\chi(\overline G)$.

| Graph | Maximum cut | Max-Cut SDP | Theta sandwich |
| --- | ---: | --- | --- |
| $C_3$ | 2 | $9/4$ | — |
| $C_5$ | 4 | $5(5+\sqrt5)/8$ | $2 < \sqrt5 < 3$ |
| $K_4$ | 4 | $4$ | — |
| $K_{3,3}$ | 9 | $9$ | — |
| Petersen | 12 | $25/2$ | $4=4<5$ |
| $C_7$ | 6 | $7(2-t_7)/4$ | $3 < -7t_7/(2-t_7) < 4$ |
| $C_9$ | 8 | $9(2-t_9)/4$ | $4 < -9t_9/(2-t_9) < 5$ |

Here $t_n$ is the least adjacency eigenvalue of $C_n$. In $(-2,-3/2)$
the defining polynomials are $t^3+t^2-2t-1$ for $C_7$ and $t^3-3t+1$
for $C_9$. The pentagon uses $\mathbb Q(\sqrt5)$. Rational interval
refinement resolves signs in all three fields. Exhaustive cut counts,
independent sets and complement colorings certify the integer bounds.
[Graph definitions, eigenvalue bounds and field arithmetic](docs/graphs.md)

### Sums of squares

Five Gram identities cover univariate quartics and sextics, a bivariate
quartic and two homogeneous ternary quartics. The verifier expands every
coefficient of $v^\top Qv$ and requires a zero residual.

Two further records separate nonnegativity from polynomial SOS for
$M=x^4y^2+x^2y^4-3x^2y^2+1$.

* Multiplication by $x^2+y^2$ gives three explicit squares. At the only
  zero of the multiplier, $M(0,0)=1$.
* The half Newton polytope leaves $1,xy,x^2y,xy^2$. The coefficient
  of $x^2y^2$ forces $Q_{xy,xy}=-3$. A second obstruction uses a
  positive definite moment matrix on all ten cubic monomials with
  $\ell(M)=-1$.

[Polynomial identities, support elimination and the separating functional](docs/sos.md)

### Rounding failures

A matrix with determinant $-10^{-14}$ yields a positive binary64
Cholesky pivot of $2^{-49}$ and a computed minimum eigenvalue of zero.
On a separate exact optimum, a binary64 matrix product gives
$XS=-2^{54}I_2$ instead of zero. These are reproducible examples of
specific formulas and evaluation orders. Floating-point calculations
are confined to the [demonstration](src/drift.py) and performance reporting.

## Verification boundaries

The JSON Lines reader binds each claim to a named problem. It accepts
alternative valid witnesses, rejects duplicate keys and requires canonical
rational strings. The collection must contain each claim exactly once.
After `make native`, check a single record or the entire collection with
the independent C arithmetic enabled.

```sh
head -n 1 data/certificates.jsonl > build/one.json
python3 -I -B verify.py --record build/one.json --native
python3 -I -B verify.py --collection data/certificates.jsonl --native
make adversarial
```

| Adversarial suite | Rejected | What changes |
| --- | ---: | --- |
| Mathematical mutations | 192 / 192 | Eight targeted changes per witness, including perturbations of $10^{-30}$ |
| C input mutations | 1,448 / 1,448 | Individual constraint values, matrix entries, pivots and objectives |
| Corrupt JSON records | 720 / 720 | Invalid numbers, keys, types, encodings, lengths and structure |

The [C pair checker](csrc/pair.c) verifies 16 optimal and two feasible
rational pairs. Python supplies the problem translation and checks the
symbolic gap, limit, face and polynomial arguments. Python also handles
the six algebraic graph records. The collection covers specific small
problems. It provides neither a general SDP optimizer nor a procedure
for finding arbitrary SOS obstructions.

## Native results

On a single x86-64 run, scalar, AVX2, AVX-512F and automatic dispatch each
matched **47,374 output words across 1,290 inputs with zero differing bits**.
The kernels compute $TXT^\top$, $XS$, the trace inner product, leading
principal minors and PSD decisions for both $X$ and $S$. A zero pivot
triggers a residual-column check because nonnegative leading minors
alone cannot establish PSD.

| Implementation | Median per 2,049 problems of order four | Speed vs Python | Speed vs scalar |
| --- | ---: | ---: | ---: |
| Python integer oracle | 298.304 ms | 1× | — |
| Scalar C11 | 0.767 ms | 388.80× | 1× |
| AVX2 | 0.433 ms | 688.90× | 1.772× |
| AVX-512F | 0.367 ms | 811.75× | 2.088× |

Peak benchmark RSS was **29.38 MiB**. The Python oracle checks principal
subsets by cofactor expansion. Native runs reuse packed buffers and use
fraction-free elimination. The ratios reflect these algorithm and storage
differences. Timings vary with the machine and compiler.

The batch API accepts orders 1 through 10 and integer numerators from
$-8192$ through $8192$. It rejects overflow, including intermediate
Bareiss quotients outside signed 64-bit range. The scalar implementation
runs on machines without the vector extensions.
[Layouts, fixed-point scales, limits and timing protocol](docs/native.md)

## Integrity and license

`SHA256SUMS` covers every tracked file except the manifest itself.
`make checksums` verifies the hashes and checks coverage in a Git checkout.
After staging intentional changes, `make manifest` regenerates the list.

[MIT license](LICENSE)
