# Chebyshev bounds, prime races and the Mertens function

For $n\ge3$, every prime in $(2n/3,n]$ has exponent zero in $\binom{2n}{n}$. The restriction on $n$ matters. At $n=p=2$ the first term of Legendre’s sum cancels, but the term for $p^2$ survives. Bounding the contribution of the other primes gives an elementary proof of Bertrand’s postulate and determines the first 32 Ramanujan primes.

The [certificates](data/certificates.json) record the finite calculations behind the proofs. Numerical comparisons use integers, reduced fractions and rational enclosures throughout.

## What the calculations establish

| Calculation | Result | Proof and verification |
| --- | --- | --- |
| Legendre and Kummer | 88,236 pairs of integers and primes, with 20,843 exponents of one above $n$ and 7,648 zero exponents in the middle interval | [Factorial and binomial reconstruction](docs/binomial.md#exponents) |
| Chebyshev bounds | $n/8<\pi(n)\ln n<6n$ for every integer $n\ge2$ | [Integer powers and primorial induction](docs/binomial.md#chebyshev-bounds) |
| Bertrand and Ramanujan | 4,095 direct Bertrand intervals and a proof for every larger argument. $R_1=2$ and $R_{32}=373$ | [Prime counts in a half-interval](docs/binomial.md#bertrands-postulate-and-ramanujan-primes) |
| Mangoldt and Möbius | 8,192 divisor products and inverse products, including 1,078 prime powers | [Multiplicative form of inversion](docs/primes.md#integer-form-of-the-von-mangoldt-function) |
| Reciprocal primes | 4,095 strict Euler product comparisons, equality at 1 and a rational proof of divergence | [Finite products and harmonic blocks](docs/primes.md#why-the-reciprocal-sums-cannot-stay-bounded) |
| Prime race and gaps | The first lead for $1\bmod 4$ occurs at 26,861 by 1,473 to 1,472. There are 48 changes of leader and 18 record gaps through one million | [Counting through ties](docs/primes.md#ties-in-the-race-modulo-four) |
| Pólya’s conjecture | The Liouville sum first becomes positive after 1 at 906,150,257, where it equals 1 | [Exhaustive sieve and independent evaluation](docs/summatory.md) |
| Binary32 accumulation | The first unchanged sum occurs at the prime 8,388,617. All 513,709 additions from there through 16,777,259 leave the same word, `0x40430bee` | [Nearest-even rounding and exact growth](docs/binary32.md) |

## Two bounds on the same sum

For $M(n)=\sum_{j\le n}\mu(j)$ the sieve finds $M(n)^2<n$ at every integer from 2 through 906,150,257. Further out, $M(7725038629)=43947$ gives $4M(n)^2-n=316607$. This [explicit counterexample](docs/summatory.md#where-the-inequalities-fail) refutes von Sterneck’s stronger bound.

For the classical Mertens conjecture the witness is a [smoothed sum over 341 positive zeta ordinates](docs/ingham.md). If $M(n)^2\le n$ held everywhere, the sum could never exceed one. The verifier encloses it between $1010284/10^6$ and $1010967/10^6$. It checks each proposed zero and accounts for the whole interval up to height 600. The argument proves that an integer with $M(n)^2>n$ exists without locating one.

## Reproducing the results

Run the **`check` target** in the [Makefile](Makefile) from a clean checkout. The full run needs Python 3.10 or later with its standard library, a C11 compiler with x86 intrinsics and address and undefined behaviour sanitisers, and an x86-64 processor with AVX2 and AVX-512F enabled. The build uses one thread and requires no downloads.

The target repeats the exhaustive sieve, regenerates the certificate in three isolated interpreter modes and compares both the certificate and [checksum manifest](SHA256SUMS) byte for byte. A further pass adds all 1,077,872 reciprocal primes as one reduced fraction and verifies the [two integer digests](data/prime-sum.txt). It rejects 53 deliberate changes to the data or arithmetic. The [standalone verifier](certificates.py) checks the stored evidence without a native build. Only the exhaustive scan establishes that no earlier Pólya counterexample was missed.

The [native checks](docs/kernels.md) compare 1,572,864 words per implementation over 65,536 integers against a separate integer calculation. They require zero differing bits, exercise partial vectors and reject 18 injected faults in each of the optimised and sanitised builds. Seven trials give the median process CPU time for each loop and for a complete sweep. Speed ratios refer to the machine running the checks.

The `regenerate` target rewrites the certificate and manifest after a deliberate change. The `clean` target removes the build products.

## Licence

[Apache License 2.0](LICENSE)
