# Number-theoretic sieve certificates

This repository checks exact divisor sums and cyclotomic factorizations through 10,000, verifies recursive primality proofs up to 128 bits, and compares independent Python and C11 implementations of a sieve and 64-bit Miller–Rabin. The [corpus](data/certificates.jsonl) contains **10,272 records**. Every record can be regenerated offline.

## Run

Use a 64-bit Linux system with Python 3.10 or later, Make, core utilities and a C11 compiler with `__uint128_t`, vector extensions and per-function target attributes. The sanitizer target needs the address and undefined-behavior runtimes. Python uses only the standard library. The build sets `OMP_NUM_THREADS=1` and `WEIGHTS=0`.

```sh
python3 -I -B src/corpus.py    # Reconstruct and check the records with Python alone
make verify                    # Build C and compare every output with Python
make check                     # Checksums, all three Python modes and sanitizers
make bench                     # Single-threaded throughput and speedups
```

The build uses `-std=c11 -O3 -Wall -Wextra -Werror`. On x86-64 the library detects AVX2 and AVX-512F at runtime. Automatic dispatch chooses the widest supported implementation. Explicit requests for unavailable implementations return an error. Other architectures use scalar code where the compiler supports the required builtins.

## Exact identities

For each $1 \le n \le 10{,}000$, the verifier uses the proposed values at $n$ and factors the proper divisors independently. Writing $1$ for the constant function and $\varepsilon$ for the convolution identity, it checks

$$
\mu * 1 = \varepsilon,\qquad \varphi * 1 = \mathrm{id},\qquad
\mu * \mathrm{id} = \varphi,\qquad
\sigma_0 * \mu = 1,\qquad \sigma_1 * \mu = \mathrm{id}.
$$

It checks multiplicativity of all four arithmetic functions on **63,869 ordered coprime pairs** with product at most 10,000. It also checks $\sum_{d\mid n}\mu(d)/d=\varphi(n)/n$ as reduced fractions. For the von Mangoldt identity, `rad_pp(d)` is $p$ when $d=p^k$ with $k\ge1$ and 1 otherwise. Multiplying these integers over all divisors gives $n$ exactly.

[The polynomial verifier](src/arithmetic.py) expands the Möbius product for $\Phi_n$ and checks $\prod_{d\mid n}\Phi_d(x)=x^n-1$ by grouping divisors by powers of the largest prime. It checks **30,407,486 coefficients**. The first coefficient outside $\{-1,0,1\}$ is $[x^7]\Phi_{105}=-2$. The largest absolute coefficient in the range is 9.

The first 105 coefficient lists are explicit. Another 99 records cover the remaining polynomials in blocks of up to 100. Each polynomial contributes a two-byte little-endian length and ascending coefficients biased by 128 to the block's SHA-256 digest. The verifier proves each polynomial identity before comparing the digest. [Verification details](docs/verification.md) explain how the integer product check excludes carries.

## Primes and counterexamples

| Proof | Bits | Integer | Witness or known factor |
|---|---:|---:|---:|
| Pratt | 64 | 18446744069414584321 | g = 7 |
| Pratt | 128 | 326990086886955992336011818055998898177 | g = 11 |
| Pocklington–Lehmer | 64 | 18446743347860078593 | F = 12884901888 |
| Pocklington–Lehmer | 128 | 340282366762482138434845932248975278079 | F = 18446744069414584321 |

Every prime factor used in a proof has a recursive Pratt certificate down to 2. The 128-bit Pratt tree contains the 64-bit tree. Squaring its 64-bit generator preserves the Fermat congruence but destroys full order. The verifier rejects that forgery even in a subtree.

Both partial proofs leave a cofactor $R>1$ and require $F^2>n$. For **247 = 13 × 19**, $F=6$, $R=41$ and $a=69$ pass Fermat and both gcd checks. Since $36\le247$, the size test blocks a false certificate.

The seven Carmichael numbers 561, 1105, 1729, 2465, 2821, 6601 and 8911 satisfy Korselt's criterion. The verifier enumerates all **18,744 coprime bases** in their reduced residue systems. Every Fermat test passes. The strong test at base 2 rejects each number.

| Composite | Prime factors | Strong bases passed | First rejecting prime base |
|---:|---|---|---:|
| 2,047 | 23 × 89 | 2 | 3 |
| 1,373,653 | 829 × 1,657 | 2, 3 | 5 |
| 25,326,001 | 2,251 × 11,251 | 2, 3, 5 | 7 |
| 3,215,031,751 | 151 × 751 × 28,351 | 2, 3, 5, 7 | 11 |

Both deterministic base sets reject all four composites. The tests reproduce the first four [strong pseudoprime thresholds discussed by Jaeschke](https://doi.org/10.1090/S0025-5718-1993-1192971-8). The 64-bit guarantee relies on the published bounds for [Sinclair's seven bases](https://miller-rabin.appspot.com/) and [the first twelve prime bases](https://arxiv.org/abs/1509.00864). The suite samples the 64-bit domain and does not repeat the exhaustive searches behind those bounds.

**Binary64 precision loss.** For the Pratt prime 94,906,373 and generator 94,906,371, the exact square is 9,007,219,256,389,641. Rounding the product to binary64 changes the residue from 4 to 3. Floating-point repeated squaring returns 94,906,372 instead of 1, falsely rejecting the generator. Two operands above $2^{26.5}$ can produce an odd integer above $2^{53}$, where binary64 cannot represent every integer. This loss of precision occurs well below exponent overflow. An integer ties-to-even calculation reproduces the error.

## Native results

The [C API](csrc/kernels.h) returns a packed prime bitset, signed Möbius values, unsigned totients and the three inclusive sums. At all 12 checkpoints, the Python linear sieve and the segmented C sieve agreed on every byte, including padding.

| N | π(N) | M(N) | Sum of φ through N |
|---:|---:|---:|---:|
| 10,000 | 1,229 | −23 | 30,397,486 |
| 100,000 | 9,592 | −48 | 3,039,650,754 |
| 1,000,000 | 78,498 | 212 | 303,963,552,392 |

Each Miller–Rabin batch has 74,279 inputs and 6,732 prime results. The batch includes every integer below 65,536, 39 fixed challenges, 8,192 reproducible 64-bit words and 512 large odd squares. For both base sets, scalar, AVX2, AVX-512F and automatic dispatch had **zero differing bits** against Python.

### Example throughput

These are medians of five timed calls on one x86-64 machine. Rates are millions of integers per second. The two rightmost columns compare native times with scalar C.

| Workload | Python | Scalar | AVX2 | AVX-512F | AVX2 speedup | AVX-512F speedup |
|---|---:|---:|---:|---:|---:|---:|
| Sieve through 1,000,000 | 4.072 | 124.717 | 187.879 | 186.969 | 1.51× | 1.50× |
| Seven bases | 0.393 | 12.327 | 21.068 | 27.968 | 1.71× | 2.27× |
| Twelve bases | 0.370 | 8.344 | 17.549 | 22.066 | 2.10× | 2.64× |

The benchmark validates outputs before timing and rotates execution order. C reuses caller buffers, including the packed inputs. Its sieve allocates scratch space on each call. Python allocates its result each time. The benchmark writes timing and peak RSS diagnostics to standard error. Results depend on the machine, compiler and input mix.

## Reproduce the checks

`make check` runs verification, 34 unit tests, adversarial suites and benchmarks under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. The native sanitizer test also compares against a third sieve built from divisor sums. A clean build and full check peaked at 164,024 KiB for the largest process on the test machine.

| Suite | Result |
|---|---:|
| [Single-edit Python source mutants](tests/mutations.py) | 138 of 138 killed |
| [Unique corrupt records](tests/corruptions.py) | 792 of 792 rejected |

`make regen` replaces the corpus after checking each regenerated row. `make manifest` hashes the files in the Git index using their working-tree contents. Stage new files before running it. `SHA256SUMS` excludes itself. `make checksums` checks both file contents and, in a checkout, coverage of tracked files.

[Apache License 2.0](LICENSE)
