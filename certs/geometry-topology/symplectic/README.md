# Symplectic certificates

A two-mode covariance can keep its entire Williamson spectrum and still become entangled. The example `global_shear` starts from two independent modes with symplectic eigenvalues $1/2$ and $3/2$. After a rational symplectic shear those eigenvalues stay fixed, yet partial transposition gives a negative direction with value $-6880/391$. The missing information was the choice of which coordinates belong to which subsystem.

This repository checks that calculation, linear symplectic geometry and exact orbits of quadratic Hamiltonians using two implementations. The Python package uses integer and fraction arithmetic. A standalone C11 reader uses checked `__int128` fractions. They exchange [45 certificates](certificates/examples.sc) and share no computational implementation. No floating-point threshold enters a decision.

## Run locally

Use a Unix-like system with Python 3.10 or later, a C11 compiler supporting `__int128` and checked arithmetic builtins, and `make`. The full test target also uses Linux memory accounting, address and undefined-behaviour sanitizers and `sha256sum`. No package installation is required.

```sh
python3 -I -B run.py
python3 -I -O -B run.py verify certificates/examples.sc
make build/verify
python3 -I -B -W error run.py emit > build/fresh.sc
cmp build/fresh.sc certificates/examples.sc
build/verify < build/fresh.sc
make check
```

To use only C, compile the translation unit with its three local headers.

```sh
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/symplectic_cert.c -o /tmp/symplectic-cert
printf 'SC1 1\nQ vacuum 2 1/2 0 0 1/2 0 0 1 0 -1/4 0 1\n' | /tmp/symplectic-cert
```

`OK Q vacuum` means every claim in the record was verified. An `OK` line for `single_below` certifies a **rejection of physicality**. Its declared physicality bit is zero. Both readers withhold all output on invalid evidence and exit with status 1. See the [wire format](FORMAT.md) for how to submit a new problem or a negative result.

## What is certified

Coordinates are $(q_1,\ldots,q_n,p_1,\ldots,p_n)$, $J=\left(\begin{smallmatrix}0&I\\-I&0\end{smallmatrix}\right)$ and $\hbar=1$.

| Certificate | Exact result |
|---|---|
| `S shears` | $S^\top J S=S J S^\top=J$, Bareiss determinant $+1$, two-form and bracket $-11/20$. Both conjugate projections of the transformed unit ball have area squared $11\pi^2$. |
| `W rational_pair` | $p_V(x)=x^4-\frac52 x^2+\frac9{16}$. A supplied rational basis gives diagonal $(1/2,3/2,1/2,3/2)$. |
| `W irrational_pair` | $p_V(x)=x^4-5x^2+6$. Sturm brackets for $\sqrt2,\sqrt3$ are $(5792,5793)/4096$ and $(7094,7095)/4096$. |
| `Q squeeze_2` | $\tanh r=1/2$. Both original modes equal $1/2$. The reflected modes are $1/6,3/2$. The witness $(1,-1,i,-i)$ gives $-4/3$. |
| `Q coherent` and `Q thermal` | The original and reflected uncertainty matrices are positive semidefinite. These two-mode Gaussian states are separable. |
| `Q single_below` | $4999999/10000000$ fails the one-mode uncertainty condition. The value $1/2$ passes exactly. |
| `Q ppt_below` | The original state is physical. Its reflected minimum is $1/2-10^{-7}$ and the witness gives $-1/2500000$. At equality the reflected matrix passes. |
| `F euler_single` | With $h=\omega=1$, the area factor is 2 and energy goes from $5/2$ to $41943040$ in 24 steps. |
| `F verlet_edge` and `F verlet_outside` | Traces $-2$ and $-2004001/1000000$ at $h\omega=2$ and $2001/1000$. Implicit midpoint remains elliptic at both steps. |

The positive-definiteness check uses rational $LDL^\top$. Python obtains $p_V$ from interpolated Bareiss determinants and uses Sturm sequences in $x$. C uses traces of powers of $-(JV)^2$ and a Sturm sequence in $x^2$. Each compares its spectral decision to a separate Hermitian $LDL^*$ computation over $\mathbb Q(i)$, including the residual column test at a zero pivot.

### Energy at every step

The Hamiltonian matrix is $\operatorname{diag}(K,I)$. The single oscillator has $K=[1]$ and the coupled system has $K=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$. Both readers check the matrix identities and independently advance each of the following orbits **100,000 times**.

| Method | System | $h$ | Initial and final invariant | Maximum absolute drift |
|---|---|---|---|---|
| Velocity Verlet | Single | 1 | $19/8$ | 0 |
| Velocity Verlet | Coupled | 1 | $55/8$ | 0 |
| Implicit midpoint | Single | 2 | $5/2$ | 0 |
| Implicit midpoint | Coupled | 2 | $8$ | 0 |

The long orbits have finite periods to keep every intermediate within the C range. The loops still visit every step. Separate fractional-step controls exercise growing denominators. Verlet preserves the quadratic form with stiffness $K-h^2 K^2/4$. Midpoint preserves the physical energy itself.

Standard fourth-order Yoshida composition requires $\sqrt[3]2$. The `Y` records retain all three rational coordinates of every field element, including for the coupled system. Method 3 in `F` is a separate nine-stage rational fourth-order composition. Exact interpolation tests both methods against the oscillator flow through order four and detects their fifth-order errors.

## Use the package

From the repository root in a regular Python interpreter, the two uncertainty decisions and witness are accessible separately.

```python
from symplectic import quantum, spectrum
from symplectic.examples import frame, gaussian
from symplectic.verify import verify

v = quantum.tmsv(2, 1)
pt = quantum.partial_transpose(v)
print(spectrum.physical(pt), quantum.physical(pt))  # False False
w = quantum.negative_witness(pt)
print(quantum.witness(pt, w))                       # strictly negative
print(verify(frame([gaussian("pair", v, 2, 1)])))  # b'OK Q pair\n'
```

The package works with integers and `fractions.Fraction`. The portable format supports one to four modes. The C verifier rejects intermediate overflow even if the final result would fit. Its overflow diagnostic conveys a range limitation. A rational Williamson basis is checked when supplied. Even a rational spectrum can lack such a basis.

[Why the same form appears](WHY_ANALYSIS.md) derives the identities and their limits. [Verification notes](VERIFICATION.md) describe the independent implementations, replay protocol, source mutations and adversarial controls. The code and data are available under the [MIT licence](LICENSE).
