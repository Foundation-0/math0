# Quadratic reciprocity and Jacobi certificates

This repository checks exact quadratic characters, square roots and primality-test
witnesses. It includes 19,381 deterministic records, a Python verifier and a
C11 verifier for the 64-bit batches. The [proofs](PROOFS.md) derive the identities,
the liar counts and the Solovay–Strassen bound for every odd composite.

## Reproduce

Run `make check` from the repository root. It uses one thread and requires
Python 3.10 or later with binary64 floats, Make, `sha256sum` and an x86-64 Linux
C compiler with target attributes, CPU feature detection, `__uint128_t`,
AddressSanitizer and UndefinedBehaviorSanitizer. No packages or downloads are
needed. The scalar path always runs. Unsupported SIMD paths print `SKIP`.

| Command | Checks |
| --- | --- |
| `make python` | SHA-256, exact regeneration in memory, semantic checks and mutations under `-I -B`, `-I -O -B` and `-I -B -W error` |
| `make sanitize` | Native checks under ASan and UBSan with recovery disabled |
| `make mutations` | Corrupted JSONL and separately compiled arithmetic faults |
| `make bench` | Native verification and median CPU time per row |
| `make generate` | Replace all eight data files and `SHA256SUMS`, then verify |
| `make clean` | Remove build products |

The normal check leaves the committed data untouched. Each JSONL line uses
sorted keys, decimal integers, compact separators and one LF. A missing root
or factor is `null`. The verifier rejects reordered, missing, extra or altered
records even if someone recomputes the hashes.

## Certificates

| File in `data/` | Rows | Coverage |
| --- | ---: | --- |
| [primes](data/primes.jsonl) | 5,182 | Four Legendre computations, products, least positive roots and supplementary laws |
| [lattice](data/lattice.jsonl) | 1,225 | Both Eisenstein sums and both symbols for all pairs of the 50 primes |
| [jacobi](data/jacobi.jsonl) | 3,208 | Binary descent vs prime factors, both multiplicativity laws, reciprocity, zeros and prime powers |
| [obstructions](data/obstructions.jsonl) | 218 | All double nonresidues for seven semiprimes, with local and exhaustive root counts |
| [liars](data/liars.jsonl) | 164 | Closed counts vs enumeration of 36,848 units, including the trivial bases |
| [witnesses](data/witnesses.jsonl) | 13 | Squaring chains, Euler–Jacobi and strong verdicts, extracted factors |
| [drift](data/drift.jsonl) | 6 | Binary64 products that reverse the Euler sign |
| [native](data/native.jsonl) | 9,365 | Exact signed and unsigned test vectors, including every named witness and drift case |

[primes.py](primes.py) computes the four signs without calling one another or
sharing arithmetic helpers. They use modular powering, repeated addition,
a traversal of the full permutation including zero, and reciprocity descent.
Every unit occurs for odd primes through 199, with every ordered pair of units
through 19. Larger samples reach 65,537. The verifier checks 8,960 root entries
across the prime and lattice files by direct squaring. It uses the exponent
formula for primes congruent to 3 modulo 4 and Tonelli–Shanks otherwise.

[symbols.py](symbols.py) checks every residue for each odd composite below 128.
The largest Jacobi examples use the denominators $5^{97}7^{11}$ and
$3^{127}13^{19}$, and prime records include inputs with over 1,024 bits
in magnitude. Python integers are unbounded. Cycle traversal uses linear
space in the prime, and the reference factorization uses trial division.
These costs limit practical modulus sizes.

## Examples

* Modulo 15, 2 is a nonsquare modulo both 3 and 5. Its Jacobi symbol is +1,
  yet none of the 15 residues squares to 2.
* At 341, base 2 passes Fermat and fails Euler–Jacobi. Base 4 passes both
  Euler–Jacobi and Miller–Rabin. At 91, base 9 passes both as well.
* For 561 and base 2, the powers starting at exponent 35 are
  `263, 166, 67, 1, 1`. The Euler–Jacobi test passes. Miller–Rabin rejects,
  and `gcd(67 − 1, 561) = 33`. In contrast, `2047 = 23 × 89` passes
  Miller–Rabin to base 2 and fails to base 3.
* The Euler-liar fraction reaches exactly one half at `1729` and `2465`,
  with counts `648/1296` and `896/1792`.
* With `p = 94906297` and `a = 94906295`, the exact square is
  `9007204830627025`. Binary64 rounds down by one. The residue changes
  from 4 to 3, reversing the Euler verdict from +1 to −1. This is precision
  loss above the consecutive-integer range, well below floating-point infinity.

## Native engine

[engine.h](native/engine.h) accepts arrays with odd moduli from 3 through
`UINT64_MAX`. The signed `a` input yields the Jacobi symbol and the interchange
sign (`−1` when both low pairs of bits are `11`). The unsigned `base` input
yields the canonical Euler residue and a strong-test pass bit. A pass includes
the trivial bases ±1. Nonunits fail the strong test. The verifier also checks
`base × other mod n` with an unsigned 128-bit product and reverses all 1,500
eligible odd pairs.

The scalar kernels use Euclidean remainders and widened modular products.
The SIMD kernels use masked binary subtraction for Jacobi and four or eight
64-bit lanes for Montgomery powering. Per-lane setup computes the inverse,
converts the base and splits the exponent. The packed products require only
32-by-32 multiplies. Runtime dispatch checks CPU support before calling either
target. The benchmark includes setup, excludes file I/O and reports the median
of seven trials of four batches each. Speedup divides scalar time by the
corresponding vector time. Timings depend on the host and input mix.

Each Python run injects 149,448 record faults and eight arithmetic faults.
The record tests alter every derived field of every row and exercise malformed
schemas.
The native verifier flips one bit in each of five outputs per row and backend.
It checks unaligned batches and every tail length. The external tests inject
22 file faults, four scalar code faults and two code faults per supported SIMD
backend. These are variable-time reference routines for verification.

Licensed under [Apache-2.0](LICENSE).
