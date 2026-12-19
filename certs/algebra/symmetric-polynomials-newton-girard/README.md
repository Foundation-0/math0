# Symmetric polynomials and Newton–Girard certificates

This repository checks exact identities in $\mathbb Z[x_1,\ldots,x_n]^{S_n}$,
certifies rational matrix characteristic polynomials and isolates the roots of
two perturbations of Wilkinson's polynomial. The Python verifier uses integers
and `fractions.Fraction`. Only the rounding experiment uses binary64 for algebra.

## Run

Use Python 3.10 or later with round-to-nearest binary64, Make, `sha256sum` and
a C11 compiler with target attributes and address and undefined-behavior
sanitizers. The native timer uses a POSIX monotonic clock.

```sh
make check
make bench
```

`make check` sets `OMP_NUM_THREADS=1`, builds optimized and sanitized executables,
compares their dumps and runs `verify.py` with `-I -B`, `-I -O -B` and
`-I -B -W error`. Each run regenerates the certificates in memory, compares
all 55 fields per native tuple, tests corruptions and checks canonical file
bytes. `sha256sum --check SHA256SUMS` independently verifies the files.

`python3 -I -B verify.py` runs the Python checks alone. `make generate` rewrites
the JSON Lines files and their manifest. Rational strings have the form `a/b`
or `a` in lowest terms. Integers can exceed 64 bits. `make clean` removes build
outputs.

## Coverage

| Certificate | Checked range | Comparison |
|---|---|---|
| Elementary $e$, complete $h$, power sums $p$ | $0\le n\le8$, $0\le k\le12$ | Subsets, multisets and powers against a polynomial product, reciprocal and logarithmic derivative |
| Newton–Girard and Wronski | 1,248 exponent orbits covering 203,490 monomials | Both Newton identities and $E(-t)H(t)=1$ coefficient by coefficient |
| Maclaurin and Newton | 49 tuples, 168 Newton gaps and 84 positive-input power gaps | Rational signs and equality cases |
| Vieta and Faddeev–LeVerrier | 48 matrices of orders 1 through 8 | Expansion of $\det(tI-A)$ against traces of powers, followed by matrix Horner evaluation |
| Basis changes | 72 pairs of variable count and degree | Integral determinants, rational inverse matrices and exact condition numbers |
| Schur and Kostka | 45 shapes of size at most 7, $0\le n\le5$ | Alternant division, both Jacobi–Trudi determinants, tableaux and hook-content |
| Tableau bijection | 10,339 disjoint path families, $1\le n\le5$ | Inverse maps and equality of weight multiplicities |
| Cauchy and dual Cauchy | All $1\le n,m\le5$ | Ordinary through bidegree $(6,6)$, dual through the full rectangle of size $nm$ |
| Discriminants | 30 root lists, 76 cubics and $W_{20}$ | Sylvester resultants, squared Vandermondes, multiplicities and sign tests |
| Perturbed $W_{20}$ | Both signs of $2^{-23}x^{19}$ | Ten real brackets and five conjugate pairs per sign, with exact disk bounds |

The [proofs and certificate conventions](PROOFS.md) explain the general
arguments and how to read the tables. All 5,416 records are in [data](data).
The Schur checks compare complete polynomials, including zero results for tall
shapes. The Cauchy tables compare 2,044 ordinary and 7,214 dual pairs of
monomial orbits, including zero coefficients.

## Obstructions and conditioning

* For $n\ge2$, $(0,0)$ and $(1,1)$ padded with zeros agree modulo two on
  every positive power sum and disagree on $e_2$. For $1\le k\le n$ the
  least common denominator of $e_k$ in the power sums is $k!$.
* Real roots of either sign obey Newton's normalized inequalities.
  The polynomial $t^3-t^2+t-1$ has both Newton gaps equal to $-2/9$ and
  discriminant $-16$. Its roots are $1,i,-i$.
* Direct binary64 conversion preserves both $e_{19}$ and $e_{20}$ of
  $W_{20}$. A left-to-right binary64 Newton recurrence gives signed errors
  $+23\,205\,600\,256$ and $-110\,426\,010\,624$, respectively. The exact
  perturbed-root certificates use Gaussian integers.

## Native verification

The C11 engine uses runtime CPU feature detection. It runs scalar and every
available AVX2 and AVX-512F kernel, then selects the widest supported kernel
for `--dump`. Each batch contains 4,099 eight-tuples with entries in $[-6,6]$.
For each tuple the 33 outputs are

* twelve elementary Newton residuals and twelve Wronski residuals modulo $2^{32}$,
* seven signed 64-bit gaps $k(8-k)e_k^2-(k+1)(9-k)e_{k-1}e_{k+1}$,
* two signed 64-bit squared Vandermondes for the first three and four entries.

The reference computes binomial cross-products and Hankel moment determinants.
The kernels form the scaled gaps and pairwise differences directly.
The [bounds](PROOFS.md#native-arithmetic) justify all signed widths.
The tests compare every bit on valid and damaged batches, check lengths 0
through 32 with untouched suffixes and flip one bit in each output field per
kernel. The Python suite rejects 170 injected faults including changes to
coefficients, tableaux, root disks, native fields, datasets and hashes.

`make bench` verifies the kernels first. It reports median nanoseconds per
tuple and speedup over scalar for seven rotating trials of 32 batches each.
The timed section excludes data preparation, output and comparison. Automatic
loop vectorization is disabled for the baseline. Explicit intrinsics remain
enabled.

Licensed under [Apache-2.0](LICENSE).
