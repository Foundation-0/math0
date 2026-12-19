# Analytic combinatorics certificates

This repository checks 2,561 records across 19 families of generating functions,
integer sequences and matrix identities. Every coefficient in each stated range
is checked. The ranges are inclusive. A finite check alone cannot establish a
theorem for all degrees.

The Python verifier uses integers and `fractions.Fraction`. The C11 partition and
convolution kernels have scalar, AVX2 and AVX-512F implementations. A standalone
C program verifies them by a separate recurrence.

## Reproduce the checks

Use Python 3.10 or later, a C11 compiler, Make and standard Linux command-line
tools. No third-party Python packages, network access or downloads are needed.
The reference run used Python 3.14, one thread, `OMP_NUM_THREADS=1` and `WEIGHTS=0`.

```sh
make check
make bench
```

`make check` checks file hashes, runs the standalone C verifier, tests a
scalar-only build and compares the standard output of every Python file under
`-I -B`, `-I -O -B` and `-I -B -W error`. It builds the native libraries in
`build/`. To run individual checks, use the following commands.

```sh
python3 -I -B src/certificates.py data/certificates.jsonl
make standalone
make verify
make test
make drift
```

The [certificate](data/certificates.jsonl) contains one object per line, keyed by
`family` and `index`, with integer witnesses in `value`. The verifier recomputes
the entire ordered sequence from the identities, then compares the canonical
bytes with bounded reads. This rejects extra fields, duplicate keys, alternative
number encodings, reordered lines and trailing data. Keep the numbers as
arbitrary-precision integers when reading the file.

`make regen` rebuilds the certificate atomically. After staging any intended file
additions, `make hashes` regenerates `SHA256SUMS` for every tracked file except the
manifest itself. `make clean` removes the build directory.

## Partition identities

[The integer oracle](src/partitions.py) expands the reciprocal product by adding
one allowed part size at a time. A second expansion multiplies the factors of
$E(q)=\prod_{j\ge1}(1-q^j)$ directly and compares them with the sparse sum
$\sum_{k\in\mathbb Z}(-1)^k q^{k(3k-1)/2}$. For $P(q)=\sum p(n)q^n$,
the product $P(q)E(q)$ has constant coefficient 1 and exactly 1,000 subsequent
zero coefficients. The final count is $p(1000)=24061467864032622473692149727991$.

| Progression | Range of n | Exact divisions | Last quotient |
| --- | --- | ---: | ---: |
| p(5n+4) / 5 | 0–199 | 200/200 | 4625568691830979892976088926450 |
| p(7n+5) / 7 | 0–142 | 143/143 | 3303977637022128494982920661750 |
| p(11n+6) / 11 | 0–90 | 91/91 | 1866943307586633790978872144911 |

The 33 obstruction records give a nonzero remainder in each other class modulo
5, 7 and 11, and in **every** class modulo 13. For example, $p(8)=22$ is
divisible by 11, but $p(19)=490$ has remainder 6. No offset $0\le r<13$ makes
$p(13n+r)$ divisible by 13 for every $n\ge0$.

| Identity | Checked degrees | Result |
| --- | --- | --- |
| Glaisher odd and distinct partitions | 0–250 | All 251 counts agree, ending at 8,519,280,128 |
| Jacobi triple product | 0–300 | Each coefficient agrees as a Laurent polynomial in z |
| Euler–Gauss triangular series | 0–300 | The coefficient of degree 300 in $E^3$ is 49 |

The triple product multiplies $(1-q^{2j})(1+zq^{2j-1})(1+z^{-1}q^{2j-1})$
for $j\ge1$ and compares with $\sum_{m\in\mathbb Z}z^m q^{m^2}$. Only the
$q$ degree is truncated. The cube check uses
$\sum_{m\ge0}(-1)^m(2m+1)q^{m(m+1)/2}$. The tests also enumerate all odd
partitions through 30 and round-trip the binary multiplicity bijection.

## Paths, inversions and tilings

[The sequence checks](src/sequences.py) use exact division throughout.

| Family | Coverage | Independent checks |
| --- | --- | --- |
| Catalan Hankel | k = 0–12, shifts 0 and 1 | Bareiss gives 1 for all 26 determinants of size k+1 |
| Catalan, Motzkin, Narayana, large Schröder | n = 0–40 | Convolutions, Touchard's sum, peak counts and weighted row sums |
| Lagrange inversion | n = 0–40, r = 1–8 | All 328 coefficients of $C(x)^r$ equal $\frac{r}{2n+r}\binom{2n+r}{n}$ |
| Stirling | n = 0–25 | Both products of the signed first-kind and second-kind triangles equal the 26 by 26 identity |
| Bell | n = 0–25 | Touchard polynomials, Dobiński coefficients and binomial recurrence give $B_{25}=4638590332229999353$ |
| Lah and derangements | n = 0–25 | $((-1)^n L(n,k))$ squares to the identity. Inclusion-exclusion agrees with the derangement recurrence |
| Domino tilings | n = 0–40 | Full occupancy profiles give both rational generating functions |

For Dobiński's identity, the verifier expands $m^n$ in falling factorials at
$n+1$ points, enough to determine a polynomial of degree at most $n$.
It also multiplies $e^{-x}\sum_{m\ge0}m^n x^m/m!$ through degree 27 using exact
rationals, including the zero tail of each Touchard polynomial.

For $2\times n$ and $3\times 2n$ boards the generating functions are
$1/(1-x-x^2)$ and $(1-x)/(1-4x+x^2)$. The latter starts with 1, 3, 11, 41
and satisfies $a_n=4a_{n-1}-a_{n-2}$. The degree-two relations hold for the
whole profile vector and propagate by linearity of the column transfer.

## Where binary64 fails

[The diagnostics](src/drift.py) keep floating point separate from verification.
For the unshifted Catalan Hankel matrix $H_{ij}=C_{i+j}$, both Bareiss and
integer cofactor expansion give 1. All entries in these examples are exactly
representable. Rounding during elimination and cancellation during cofactor
expansion have different effects.

| k | Infinity-norm condition number | Binary64 cofactor expansion | Binary64 partial pivoting |
| ---: | ---: | ---: | ---: |
| 10 | 351895890779094230 | −5.86158 × 10¹⁴ | 1.0004263730 |
| 11 | 33363088103409289677 | −1.94308 × 10²⁰ | 0.9992068806 |
| 12 | 3034358770634366148529 | −8.49091 × 10²⁶ | 0.8990487224 |

The condition numbers use the exact adjugate and a checked integer inverse.
The first partition count altered by a binary64 conversion is $p(301)$.
Unsigned 64-bit integers first overflow at $p(417)=18987964267331664557$.
Binary64 stays finite through degree 1,000, but its rounding changes residues.

| Modulus | First false rejection (n, partition index) | Rounding error | Reported remainder | False rejections at n ≥ 50 |
| ---: | --- | ---: | ---: | ---: |
| 5 | (60, 304) | −1 | 4 | 112/150 |
| 7 | (43, 306) | −1 | 6 | 79/93 |
| 11 | (28, 314) | −2 | 9 | 40/41 |

## Native arithmetic and timing

The [C API](csrc/kernels.h) accepts 1 to 65,536 coefficients, including degree
zero. Each coefficient occupies eight 30-bit prime residues. The kernels use
the pentagonal recurrence and truncated schoolbook multiplication. Runtime
feature checks select which paths can be tested. Unsupported requests return
an error. The scalar build omits all SIMD code.

The [standalone check](csrc/verify.c) uses checked four-word arithmetic and
$n p(n)=\sum_{j=1}^n \sigma(j)p(n-j)$, where $\sigma$ sums positive divisors.
It checks all three divisibility claims and compares every residue and
reconstructed limb for $P$ and $qP'$ through degree 1,000.

[The Python harness](src/native.py) checks $P$, $P^2$ and $PE$ on each available
path. With all three paths, **72,072 residues and 9,009 reconstructed integers
matched with zero differing bits**. The C mixed-radix reconstruction and Python
CRT sum are independent. The modulus $M$ has 240 bits. For these products
$2\cdot1001\,p(1000)^2<M$, so the centered lift is unique. Larger requests
return modular results. Recovering signed integers requires a separate bound
$2|a_n|<M$.

One single-threaded run on x86-64 gave these medians over seven batches of
1,001-coefficient problems. Python took 2.685 ms for the pentagonal recurrence
and 37.090 ms for the dense product. Timings vary by machine and load.

| Operation | Path | Kernel ms | vs Python | vs scalar | Full ms | Full vs Python |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| P | scalar | 0.121 | 22.19× | 1.00× | 0.732 | 3.67× |
| P | AVX2 | 0.039 | 69.38× | 3.13× | 0.612 | 4.39× |
| P | AVX-512F | 0.023 | 118.13× | 5.32× | 0.617 | 4.35× |
| P² | scalar | 2.452 | 15.13× | 1.00× | 4.561 | 8.13× |
| P² | AVX2 | 0.573 | 64.74× | 4.28× | 2.441 | 15.19× |
| P² | AVX-512F | 0.411 | 90.30× | 5.97× | 2.773 | 13.38× |

Kernel time includes output allocation and the foreign function call. Full
time adds input packing where needed, native CRT reconstruction and conversion
to Python integers. Ratios use unrounded times. Peak benchmark RSS was 18.44 MiB.

## Adversarial checks

The 37 tests include 120 arithmetic mutations at 40 expression sites.
Each site is negated, incremented and decremented in an isolated module copy
with smaller bounds. The identities caught all 120. The verifier rejected all
772 distinct corruptions, including adjusted quotients for a forged $p(999)$
and swapped Stirling matrices that still multiply to the identity. Separate
tests change a Hankel determinant from 1 to 2, corrupt a Stirling entry and
submit 41 for the coefficient of $x^4$ in $C(x)^2$, whose true value is 42.

[MIT license](LICENSE)
