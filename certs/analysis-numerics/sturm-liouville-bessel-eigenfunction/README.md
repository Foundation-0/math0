# Exact Sturm–Liouville and Bessel certificates

This repository checks weighted finite chains, Bessel series and spherical
Wronskians with integers and rational numbers. A separate binary64 experiment
measures the loss of accuracy in forward Bessel recurrence at $x=1$.

## Run

Use Linux, Python 3.11 or newer, Make and a C11 compiler with sanitizer
runtimes. The x86 build uses function-specific targets and runtime CPU checks.
No Python packages or network access are required.

```sh
make check
make bench
```

`make check` sets `OMP_NUM_THREADS=1`. It regenerates all four JSONL streams
in memory, checks their arithmetic, compares every byte with the committed
data and verifies [SHA256SUMS](SHA256SUMS). It runs Python under `-I -B`,
`-I -O -B` and `-I -B -W error`, then checks each available native path in
optimized and ASan + UBSan builds. The suite rejects 54 Python mutations
and 26 mutations per native path.

Use `python3 -I -B verify.py` for a compiler-free replay of the saved rows.
`make regenerate` replaces the data and hashes after verification.
`make clean` removes both executables.

## What the certificates establish

| Data | Rows | Checks |
| --- | ---: | --- |
| [Spectral](data/spectral.jsonl) | 110 | 48 Green identities, 60 weighted pencils, two obstructions |
| [Eigenvector polynomials](data/kernel.jsonl) | 60 | Krylov reconstruction and a bivariate Christoffel–Darboux identity |
| [Bessel](data/bessel.jsonl) | 141 | Series, addition, Lommel polynomials, Wronskians and rounding bounds |
| [Native](data/native.jsonl) | 4,608 | 3,072 Sturm and Green cases, 1,536 spherical cases |

For every size $1\le N\le12$, [Sturm variation](spectral.py) and
[block inertia](inertia.py) assemble and count the shifted pencil independently.
They agree in 1,982 comparisons, including 95 singular probes. Rational
brackets separate 390 full roots from 330 roots of the leading blocks.

The 156 explicit binomial and sine eigenvectors have exactly $k$ variations
at zero-based rank $k$. Delete zero components before counting opposite signs.
This matters for 42 vectors. Strict interlacing here concerns deletion of an
endpoint. Interior deletion can split even a positive chain.

[Bessel checks](bessel.py) cover $J_n,I_n$ for $0\le n\le30$ through
$x^{30}$, including a guard degree for differentiation. They also check
Neumann addition, Parseval, $J_n,Y_n$ Wronskians, 52 Lommel polynomials
and 13 pairs of half-integer closed forms. [Proofs and conventions](THEORY.md)
give the general arguments, truncation limits and exact normalization.

## Failure cases

- Cutting one edge produces two identical blocks with repeated eigenvalues 1 and 3.
- A centered drift stencil has skew pairing $-4$ and characteristic discriminant $-12$.
- Forward recurrence first gives the wrong sign at order 10. At order 25
  it gives $-3.9521\times10^{14}$ for a value near $1.9030\times10^{-33}$.
  Over orders 0 through 25, Miller's relative error stays below
  $4.303\times10^{-16}$ and the 16-term rational series stays below
  $6.945\times10^{-37}$. [Dyadic replay](roundoff.py) checks each rounded operation.

## Native engine

[The engine](native/engine.c) compares scalar, AVX2 and AVX-512F outputs
bit for bit against independent references. [Python](crosscheck.py)
reconstructs the input stream and rechecks every lane, including all 19,968
leading determinants. The fixed input ranges and [integer bounds](native/fixtures.h)
are part of the certificate.

`make bench` reports median nanoseconds per row and speedup over scalar.
It rotates backend order over seven trials after warmup. Each trial runs
512 passes over the spectral batch or 4,096 over the spherical batch.
Timing excludes fixture generation and comparison. The build disables
automatic loop vectorization and uses explicit intrinsics for SIMD.

Licensed under [Apache-2.0](LICENSE).
