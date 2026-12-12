# Exact stability certificates for stiff ODEs

This repository checks ten Runge–Kutta tableaux, four backward differentiation
formulas and two binary32 linear solves. Python derives the certificates with
integers and rational numbers. An independent C11 program reconstructs the
Runge–Kutta results. A separate C library advances batches of real decay modes
using scalar, AVX2 or AVX-512F arithmetic.

## Reproduce the results

Use Python 3.10 or later, a C11 compiler, Make and the usual Linux command-line
tools including `sha256sum`. The full test needs address and undefined-behavior
sanitizer support. There are no third-party Python dependencies or downloads.

```sh
python3 -I -B src/certify.py      # check the 25 published records
make verify                       # also run the two native checks
make test                         # parity, adversarial tests, sanitizers, checksums
make bench                        # single-thread throughput and speedups
```

The [certificate file](data/certificates.jsonl) contains ten tableaux, eight
step examples, four BDF records, one barrier calculation and two rounded solves.
The verifier recomputes each line and compares canonical bytes. It rejects
reordered records, alternate encodings and trailing data. To reproduce the file
separately, run `python3 -I -B src/certify.py --write build/copy.jsonl` after
`make verify`. Polynomial arrays start with the constant coefficient.
Rational strings use reduced fractions with positive denominators.

## Runge–Kutta results

For $y'=\lambda y$ set $z=h\lambda$ and $R=P/Q$, with $Q(0)=1$. The
Padé column gives numerator and denominator degrees. The last three columns
report A-, L- and B-stability. The B result assumes exact stage solves.

| Method | Order | Padé | $E(y)$ | A | L | B |
| --- | ---: | --- | --- | --- | --- | --- |
| Explicit Euler | 1 | 1/0 | $-y^2$ | no | no | no |
| Explicit midpoint | 2 | 2/0 | $-y^4/4$ | no | no | no |
| Heun | 2 | 2/0 | $-y^4/4$ | no | no | no |
| Classical RK4 | 4 | 4/0 | $y^6(8-y^2)/576$ | no | no | no |
| Backward Euler | 1 | 0/1 | $y^2$ | yes | yes | yes |
| Implicit midpoint (Gauss) | 2 | 1/1 | $0$ | yes | no | yes |
| Trapezoidal (Crank–Nicolson) | 2 | 1/1 | $0$ | yes | no | no |
| Radau IIA, two stages | 3 | 1/2 | $y^4/36$ | yes | yes | yes |
| Lobatto IIIC, two stages | 2 | 0/2 | $y^4/4$ | yes | yes | yes |
| Lobatto IIIC, three stages | 4 | 1/3 | $y^6/576$ | yes | yes | yes |

The [Runge–Kutta derivation](docs/runge-kutta.md) covers all eight Butcher
conditions through order four and the Taylor coefficients of $Qe^z-P$ through
degree eight. The sign of $E(y)=\lvert Q(iy)\rvert^2-\lvert P(iy)\rvert^2$
and the Hurwitz minors of $Q(-s)$ certify the entire left half-plane.
Rational $LDL^\top$ factors certify algebraic stability. C checks the
principal minors independently.

Implicit midpoint and trapezoidal share $R=(1+z/2)/(1-z/2)$. Their nonlinear
behavior differs. For $f(u)=-4\max(u,0)$ and $h=2$, trapezoidal advances
$1,2$ to $-3,-6$, tripling the distance. Implicit midpoint is contractive.

## Failure witnesses

Starting from one, four steps at $z=-100$ give the following exact values.

| Method | One step | Four steps |
| --- | ---: | ---: |
| Explicit Euler | −99 | 96,059,601 |
| Classical RK4 | 4,004,901 | 257,256,963,785,009,666,056,079,601 |
| Backward Euler | 1/101 | 1/104060401 |
| Radau IIA | −97/5203 | 88529281/732850356721681 |

Radau alternates with rapid decay here. At $z=-1000$, Crank–Nicolson
has factor $-499/501$, losing just $2/501$ of the magnitude per step.
Its limit is $-1$ as $z\to-\infty$. For fixed step count $n$, the limiting
response is $(-1)^n$.

BDF1 and BDF2 are zero-stable and A-stable. BDF3 is zero-stable but admits
a growing mode with $\lvert\zeta\rvert^2=18/17$ in the open left half-plane.
BDF7 already has a root with $\lvert\zeta\rvert>15927/15625$ at $z=0$.
The [multistep proof](docs/obstructions.md) isolates this root by a rational
disk and derives Dahlquist's order-two barrier for A-stable linear multistep
methods. It also gives the exact rounding sequence for a Newton matrix with
Jacobian stiffness ratio $10^8$. One step size loses the slow direction
entirely. Another gives a 25% slow-mode error.

## Native kernels and measured throughput

The [C interface](csrc/stiff.h) handles diagonal real systems with integer
$-z$ from 0 through 32767 and signed input amplitudes of magnitude below
$2^{40}$. Each step truncates toward zero at a caller-chosen fixed scale.
BDF2 needs a preceding value. The [arithmetic proof](docs/native.md) gives
the product bounds and explains how vector paths reproduce integer division.
The kernel does not solve coupled or nonlinear systems.

One run on 32,768 modes, 128 updates per mode, median of seven CPU timings.
Rates are millions of updates per second. Speedups use the scalar column.

| Kernel | Scalar | AVX2 | AVX-512F |
| --- | ---: | ---: | ---: |
| Backward Euler | 238.06 | 977.24 (4.11×) | 1822.03 (7.65×) |
| Crank–Nicolson | 230.34 | 957.39 (4.16×) | 1860.83 (8.08×) |
| Radau IIA | 231.67 | 734.68 (3.17×) | 1392.53 (6.01×) |
| BDF2 | 230.18 | 616.81 (2.68×) | 1184.50 (5.15×) |
| RK4 margin | 742.22 | 2250.16 (3.03×) | 2347.12 (3.16×) |

Many lanes reach fixed-point zero before 128 steps. Every step still runs.
For a single step the vector paths achieved only 0.53–0.57× scalar throughput
because they construct multipliers for each batch. Timings vary by system.
Automatic dispatch chooses the widest supported path. Use
`make clean && make CPPFLAGS=-DSTIFF_SCALAR_ONLY test` for a scalar-only build.

## Verification coverage

`make parity` runs every Python file with `-I -B`, `-I -O -B` and
`-I -B -W error`. Each mode runs 25 tests. With both vector paths available,
the independent oracle matches 840,520 state and history words plus 35,700
signed margins, with zero differing bits. This includes automatic dispatch,
every supported integer rate, unaligned vector starts and scalar tails.

The mutation suite detects 152/152 targeted source changes across tableau
entries, degree declarations and formulas. The corruption suite rejects
1,213/1,213 distinct altered streams, including 726 single-value edits.
These counts describe the included cases. The analytic arguments and the
arithmetic bounds are documented alongside the executable checks.

`make regenerate` refreshes the certificate file. After staging intended file
additions or deletions, `make manifest` hashes every tracked file except
`SHA256SUMS` itself. `make checksum` checks the hashes and tracked coverage.

Licensed under [Apache-2.0](LICENSE).
