# Exact orthogonal polynomials and quadrature

This repository checks Legendre, Hermite and Laguerre polynomials by two independent constructions. A separate C11 program computes integer-scaled recurrences, Christoffel–Darboux kernels, Turán determinants and Gram matrices. Python evaluates its exact coefficient arrays to cross-check every scalar result. Each available SIMD implementation must match the same reference bit for bit.

## Reproduce

```sh
make check
make bench
```

Use Linux, Python 3.10 or newer with binary64 floats, Make, `cmp`, `sha256sum` and a C11 compiler supporting the flags in the [Makefile](Makefile), ASan and UBSan. Python uses only the standard library. On x86 the compiler must support target attributes and SIMD intrinsics. The executable detects AVX2 and AVX-512F at runtime and always tests scalar code.

`make check` sets `OMP_NUM_THREADS=1`. It builds the native verifier with strict warnings, runs Python under `-I -B`, `-I -O -B` and `-I -B -W error`, compares the three reports, checks SHA-256 digests and tests both release and sanitized executables. The checks regenerate certificates in memory and require byte equality with the tracked data.

- `python3 -I -B verify.py` runs the Python checks without a compiler.
- `make regenerate` rewrites [data](data) and [SHA256SUMS](SHA256SUMS).
- `make bench` reports median microseconds per batch and speedup over scalar. It rotates the backend order across nine samples of 500 batches. Each batch includes the grid and all four Gram matrices. Reference generation, comparisons and fault injection are outside the timed loop.
- `make clean` removes the build directory.

## Exact checks

| Certificate | Range | Result |
|---|---|---|
| [Families](data/families.jsonl) | $P_0$ through $P_{25}$, $H_n,He_n,L_n$ through 18 | 921 coefficients agree, 83 differential equations hold |
| [Gram matrices](data/gram.jsonl) | $25\times25$ Legendre and three $19\times19$ matrices | All 1,708 entries agree with their analytic values |
| [Christoffel–Darboux](data/kernels.jsonl) | $0\le n\le24$ | 6,200 bivariate and 625 confluent coefficient checks, 11,025 grid pairs |
| [Turán](data/turan.jsonl) | $1\le n\le24$ | Positive sums of squares after extracting $1-x^2$, 504 rational probes |
| [Gauss rules](data/gauss_rules.jsonl) and [moments](data/gauss_moments.jsonl) | 1 through 5 nodes | 30 exact monomials, 5 first missed moments, 5 squared-polynomial witnesses |
| [Closed Newton–Cotes](data/newton_cotes.jsonl) | 1 through 12 panels | Exact weights, first missed moments, negative sums on nonnegative inputs and Runge interpolation errors |

The [proofs](PROOFS.md) give the normalizations, the Turán sign for every real argument, the quadrature bound for arbitrary nodes and the precise scope of the finite checks.

### Where positivity fails

Here $n$ panels mean $n+1$ equally spaced nodes indexed from zero. The first negative weights occur at $n=8$.

| Interval | $w_2=w_6$ | $w_4$ |
|---|---:|---:|
| $[0,1]$ | $-464/14175$ | $-454/2835$ |
| $[-1,1]$ | $-928/14175$ | $-908/2835$ |

All weights are positive for 1 through 7 panels and again for 9. At 10 panels, $w_2=w_8=-16175/99792$ and $w_4=w_6=-4825/5544$ on $[-1,1]$. Gauss–Legendre weights are positive at every order.

### A binary64 witness

For $P_{40}$ at `x = 0x1.ff19035a30736p-1` (about 0.9982377097696602), the exact value rounds to $2.0946764589523182\times10^{-8}$.

| Evaluation | Relative error against the exact rational value |
|---|---:|
| Horner on the integer numerator, then division by $2^{40}$ | $1.57933732022\times10^5$ |
| Three-term Bonnet recurrence | $6.25817678727\times10^{-14}$ |

This input was selected near a zero. Bonnet's relative errors at the two adjacent floats are about $1.18\times10^{-7}$ and $3.85\times10^{-7}$. [All three records](data/binary64.jsonl) store the exact ratios. The result depends on the evaluation order in [conditioning.py](src/conditioning.py).

## Native domain and fault tests

The [engine](native/verify.c) packs all 845 triples $-6\le a,b\le6$, $1\le d\le5$, with $x=a/d$ and $y=b/d$. Its [kernels](native/kernels.h) compute the four families through degree 6, kernels through degree 5 and determinants at degrees 1 through 5. They return 38,025 signed 64-bit grid values and 196 inner products per batch. The [cross-check](src/crosscheck.py) evaluates the stored polynomials directly at these inputs.

`verify.py` requires rejection of 2,065 arithmetic and structural faults plus 278 file mutations. These include a perturbation of every coefficient in each independent construction. Each C backend must detect 288 corruptions and preserve the two boundaries of every misaligned slice of length 0 through 15.

The eight JSONL files contain 269 rows. Rational numbers are reduced strings, coefficient vectors start at degree zero and a kernel entry at $[i][j]$ multiplies $x^iy^j$. Radical pairs are defined in the [quadrature proof](PROOFS.md#gausslegendre-quadrature).

## License

[Apache-2.0](LICENSE)
