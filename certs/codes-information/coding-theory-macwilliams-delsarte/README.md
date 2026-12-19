# Exact weight enumerators and Delsarte bounds

This repository certifies 11 linear codes over the prime fields of orders 2, 3 and 5.
Two more binary codes attain their LP bounds without being linear. Every bound
has a rational dual polynomial and a feasible distance distribution at the same
objective. The verifier uses integers and reduced fractions for every proof.

| Alphabet | Length | Distance | LP optimum | First excluded size | Attaining code in this repository |
|---|---:|---:|---:|---:|---|
| Binary | 7 | 3 | 16 | 17 | Hamming |
| Binary | 10 | 5 | 12 | 13 | Punctured translates of quadratic residues |
| Binary | 16 | 6 | 256 | 257 | Eight cosets of RM(1,4) |
| Binary | 24 | 8 | 4,096 | 4,097 | Extended binary Golay |
| Ternary | 11 | 6 | 243 | 244 | Shortened ternary Golay |
| Ternary | 12 | 6 | 729 | 730 | Extended ternary Golay |

**The ternary length-11 ceiling is 243.** Its weight enumerator is
$1+132z^6+110z^9$. The coefficient 132 counts only the words of weight six.
The code itself refutes an upper bound of 132. The dual polynomial
$K_0+K_1+\tfrac25 K_2+\tfrac1{10} K_3$ proves the matching upper bound of 243.

## Reproduce

Use a Linux environment with Python 3.10 or newer, GNU Make, `sha256sum` and
a GCC-compatible C11 compiler with AddressSanitizer and UndefinedBehaviorSanitizer.
The Python code uses only the standard library. Verification runs offline.

```sh
make check
make bench
```

`make check` sets `OMP_NUM_THREADS=1` and runs `verify.py` with `-I -B`,
`-I -O -B` and `-I -B -W error`. Each run regenerates the artifacts in memory,
compares every byte, checks the SHA-256 manifest and verifies the decoded
certificates independently. The native suite runs in optimized and sanitized
builds. Source mutation tests run in a disposable directory.

`make generate` replaces the six JSONL files, the C fixtures and `SHA256SUMS`
after verifying the new data. `make clean` removes build products.

## Certificates

| File | Rows | What each row records |
|---|---:|---|
| [codes.jsonl](data/codes.jsonl) | 11 | Generator and parity-check matrices, both spectra, distances, divisibility and both MacWilliams residual vectors |
| [nonlinear.jsonl](data/nonlinear.jsonl) | 2 | Binary words as bit masks, a failed XOR closure test and the common distance distribution about every word |
| [krawtchouk.jsonl](data/krawtchouk.jsonl) | 92 | All entries of $K[j][i]=K_j(i)$ for one length and alphabet |
| [delsarte.jsonl](data/delsarte.jsonl) | 26 | Optimal primal and dual vectors, rational objective, integer and linear exclusions, Singleton gap |
| [classical.jsonl](data/classical.jsonl) | 97 | Hamming, Plotkin, Elias–Bassalygo, MRRW-style and binary Singleton witnesses with exact differences from the LP optimum |
| [drift.jsonl](data/drift.jsonl) | 17 | Integer-scaled dual polynomial, false binary64 sign, off-diagonal involution error and entrywise drift |

The linear cases also cover extended binary Hamming, binary simplex,
RM(1,4), ternary Hamming and Reed–Solomon codes with parameters
$[4,2,3]_5$, $[5,2,4]_5$ and $[5,3,3]_5$. All three evaluation codes meet
Singleton with zero gap. The binary obstruction applies to every $n\ge4$ and
$2\le k\le n-2$. See [proofs and conventions](PROOFS.md).

Direct message products and independent coset expansion each visit 13,150 words
across the primal and dual spaces. All 228 MacWilliams coefficients have zero
residual. The verifier checks equality of word sets for the four self-dual codes.
The $[4,2,3]_5$ example has identical spectra but distinct spaces.

The binomial and recurrence tables agree at 72,216 entries. Weighted
orthogonality, symmetry and involution are checked at every index pair.
For each binary length from 48 through 64, binary64 evaluation gives both a
positive value where an exact LP polynomial vanishes and a nonzero off-diagonal
entry of $K^2$. An integer implementation of round-to-nearest, ties-to-even
replays both failures.

## Native checks and timing

The C11 engine constructs its own matrices by polynomial multiplication.
It checks 22 transforms, 123 scaled dual witnesses and 10 binary spans
containing 10,352 words. Runtime CPU feature checks enable AVX2 and AVX-512F
on supported x86 systems. Every enabled kernel must agree bit for bit with
the scalar results and the generated fixtures.

The fixed native limits are length 31 and 16 binary basis rows. Each dot product
passes an absolute-sum overflow check before execution. The SIMD kernels use
signed 32-by-32 multiplication into 64-bit lanes when the inputs fit, and split
wider operands into 32-bit halves. Binary enumeration uses 32-bit word masks,
lane-local packed counters and 64-bit histogram totals. The large cancellation
cases run in Python with unbounded integers.

`make bench` reports median process CPU nanoseconds per complete batch over
seven samples after calibration. It times the transform, dual evaluation with
sign checks, and binary enumeration with histogramming separately. Each speedup
uses the scalar time for the same workload. Timing excludes setup, range checks
and fixture comparisons. Automatic vectorization is disabled in the timed build.

Each Python run rejects 876 corruptions. The native verifier rejects 2,057
per enabled backend. The suite also detects eight Python source mutations,
six baseline C mutations and one extra mutation per enabled SIMD backend.

[Apache License 2.0](LICENSE)
