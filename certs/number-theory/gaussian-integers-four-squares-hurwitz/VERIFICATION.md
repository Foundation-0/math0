# Verification notes

Run from the repository root. The arithmetic uses Python integers and the standard library. The native build needs a C11 compiler with x86 target attributes, intrinsics, address and undefined behaviour sanitisers, and an x86-64 machine with AVX2 and AVX-512F. The executable checks both features before calling the vector functions.

```sh
OMP_NUM_THREADS=1 make check
```

The full run includes the benchmark. To repeat just the native checks and timings, run `OMP_NUM_THREADS=1 make bench`. To check only the published tables and their manifest, run `python3 -I -B oracle.py`.

## Two independent calculations

The [oracle](oracle.py) uses a prime sieve and modular exponentiation. The [native checker](native/theorems.c) uses trial division and searches for the smallest positive root of $-1$. Both follow the Euclidean remainders from $p,t$ to the first $a$ with $a^2\le p$ and check $a^2+b^2=p$.

For the representation counts, the oracle extends a tuple of non-negative coordinates in sorted order. Inserting the $k$th coordinate $t$ gives $k$ possible positions and two signs when $t>0$. Dividing by the new multiplicity of $t$ accounts for coincident coordinates. The scalar checker instead appends each signed coordinate in turn. The [vector routines](native/counts.c) combine the two signs by adding twice the previous count at each positive square offset. After every step the entire count arrays must agree, including at zero. Even the enclosing box has only $129^4$ points, so unsigned 32-bit counts suffice. A divisor sieve and a separate factor-pair calculation check Jacobi's formula.

The oracle rounds the rational quotient and compares the squared errors of the two Hurwitz cosets. The [native checker](native/algebra.c) reconstructs the dividend, then checks whether $r\bar b/N(b)$ lies in the required nearest-point region. Coordinate ties round towards positive infinity. A tie between cosets favours the integral one. Each ring has 4,096 division records, including equality in $2N(r)\le N(b)$. There are 1,984 half-integral Hurwitz quotients.

The two implementations share data formats. Neither imports, calls or generates the other's arithmetic.

## Reading the tables

Each line of a text table in [certificates](certificates) contains decimal integers separated by single spaces, with a final line feed. The text tables have no headings.

| File | Fields in order |
| --- | --- |
| `primes.txt` | `p t a b`, one record per split prime in ascending order |
| `squares.txt` | `n u v p e x y z A B C D r4 a b r2 r3`, one record per integer in ascending order |
| `gaussian.txt` | `a b ab q r`, each a pair in real and imaginary order |
| `hurwitz.txt` | `a b ab ba q r`, each a doubled quadruple in the order $1,i,j,k$ |
| `collision.txt` | `x N(x) N(x+i) bits`, with the common binary64 bit pattern written as an unsigned integer |

In the squares table, `u v`, `x y z` and `A B C D` are non-increasing non-negative witnesses. An absent witness has every coordinate set to −1. The pair `p e` gives the least obstructing prime and its exact valuation, or two zeroes. The pair `a b` gives the three-square obstruction, or two instances of −1. The representation counts, `r4`, `r2` and `r3`, include signs and permutations.

Each doubled Hurwitz quadruple has all four entries even or all four odd. If $A,B$ encode $a,b$, the encoded product is the raw Hamilton product $AB$ divided by two. Its norm in the ring is the sum of the four squared encoded coordinates divided by four.

[SHA256SUMS](certificates/SHA256SUMS) covers the five text files and [summary.json](certificates/summary.json). The summary includes the hash of the generated batch. The `reproduce` target compares freshly written tables, manifest, batch and standard output byte for byte in three isolated modes, `-I -B`, `-I -O -B` and `-I -B -W error`.

## Batch arithmetic

The generated `build/batch.bin` contains 65,551 records of 24 little-endian signed 32-bit integers each. The first eight give $a,b$ in Hamilton order. The reader checks $[-64,64]$ before any arithmetic and transposes the records into columns. The remaining sixteen fields are the oracle results.

| Output indices | Value |
| --- | --- |
| 0–3 | $ab$ |
| 4–6 | Imaginary part of $ba$, which shares its real part with $ab$ |
| 7–9 | $N(ab)$, $N(a)N(b)$ and $N(ba)$ |
| 10–11 | Gaussian product of the first two coordinates of each input |
| 12–13 | Norm of that product and product of the two Gaussian norms |
| 14 | $N(ab-ba)$ |
| 15 | $N(a)$ after removing every factor of four, with zero mapped to zero |

The inputs include every split prime witness, every available representation witness and, for each division, the products $ab$, $qb$, $r\cdot1$ and $b\cdot1$. The kernels operate on raw coordinates, including the doubled coordinates in the Hurwitz rows. All $3^8$ combinations from $\{-64,0,64\}$ are present. A deterministic hash of a counter supplies further inputs. The [kernels](native/kernels.c) use $N(a),N(b)\le 2^{14}$, so $N(ab)\le 2^{28}$ and $N(ab-ba)\le 2^{30}$. The binary64 example uses separate unsigned 64-bit arithmetic.

Every kernel must reproduce every output bit. Guarded calls for lengths 0 through 65 exercise each possible remainder modulo 8 and 16, including non-aligned starts and empty calls. Native replay verifies the arithmetic supplied to it. Regeneration also checks the exact choice and ordering of records.

## Fault injection

[The tests](tests/mutations.py) change one source site or fixture at a time in temporary directories. They detected 16 of 16 Python source changes and 41 of 41 certificate changes. Altered data files receive freshly computed checksums. Both native builds rejected all 39 damaged text fixtures and 19 damaged batches. Only the oracle handles the JSON summary and manifest.

The optimised and sanitised builds each caught 27 of 27 native mutations. A faulty calculation must reject the genuine corpus. For a weakened predicate, the test checks that the mutated verifier accepts a specific invalid fixture which the unmodified build rejects. Compilation errors, crashes, timeouts and sanitiser reports fail the test. These results cover the listed mutations.

## Seven-trial benchmark

One single-threaded run gave the following process CPU times. Each trial comprised 96 passes over the full batch. The order rotated between trials. The timer covered the arithmetic kernels and output stores. Parsing, transposition, warm-up, comparisons and the separate representation counts took place outside it.

| Path | Trial times in microseconds | Median ns per row | Relative to scalar |
| --- | --- | ---: | ---: |
| Scalar C11 | 74911, 73997, 73842, 71553, 71070, 67800, 71850 | 11.418 | 1.000× |
| AVX2 | 18906, 17893, 19108, 18748, 18750, 17774, 17691 | 2.979 | 3.832× |
| AVX-512F | 18429, 18404, 17509, 18584, 18673, 17318, 17534 | 2.925 | 3.904× |

The optimised build uses `-O3` with automatic vectorisation disabled so that the scalar reference remains scalar. Both vector functions use explicit intrinsics. Timing varies with the processor, compiler and memory traffic. Correctness is tested independently of speed.
