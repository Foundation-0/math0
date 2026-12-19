# Exact projective geometry certificates

This repository checks projective incidence theorems over the rationals
and records explicit obstructions over division rings and finite fields.
The generators and verifiers share no project code. A separate C11 engine
tests scalar, AVX2 and AVX-512F arithmetic against Python integers.

## Run

On Linux, use Python 3.10 or later, Make and a C11 compiler with target
attributes, CPU feature detection, AddressSanitizer and UndefinedBehaviorSanitizer.
The Python programs use only the standard library.

```sh
make check
```

The check sets `OMP_NUM_THREADS=1`, verifies [SHA256SUMS](SHA256SUMS),
regenerates all seven datasets in a temporary directory and compares
them byte for byte. It runs the Python suite with `-I -B`, `-I -O -B`
and `-I -B -W error`. It also tests deliberate corruptions, benchmarks
available native paths and runs the sanitizer build. Any failed check
returns a nonzero exit status.

## Certificates

The 7,241 JSONL records contain exact coordinates, incidence lists and
witnesses. Integer triples represent homogeneous coordinates up to scale.
A ratio uses a numerator and denominator. A quaternion uses coefficients
in the order $1,i,j,k$.

| Dataset | Rows | Verification |
| --- | ---: | --- |
| [Ranges](data/ranges.jsonl) | 512 | Projectivities, dual pencils and all 12,288 label permutations |
| [Harmonic](data/harmonic.jsonl) | 512 | Complete quadrilaterals with cross-ratio $-1$ |
| [Desargues](data/desargues.jsonl) | 2,048 | Given the center, reconstruct three collinear side meets |
| [Converse](data/converse.jsonl) | 2,048 | Given the axis, reconstruct three concurrent rays |
| [Pappus](data/pappus.jsonl) | 2,048 | Intersections of the alternating joins on two lines |
| [Conics](data/conics.jsonl) | 64 | All 60 cyclic orders up to reversal, 3,840 checks each for Pascal and Brianchon |
| [Obstructions](data/obstructions.jsonl) | 9 | Quaternion geometry, a rational frame, five finite planes and two excluded orders |

[Polynomial identities](identities.py) prove covariance and factor the
Desargues determinant in 18 independent coordinates. The same checker
identifies the six cross-ratio functions and their Klein four kernel.
Of the 512 ranges, 447 have six distinct values and 65 have the three
harmonic values. [Conic interpolation](conics.py) proves both hexagon
identities on a grid of $5^6$ tuples. The 60 orders yield 60 distinct
Pascal lines on 63 of the conics and 52 on the symmetric example.
See the [coordinate proofs](docs/geometry.md) for the degree bounds,
domain conditions and transport to arbitrary smooth rational conics.

The quaternion example satisfies Desargues and gives the nonzero Pappus
residual $1-j$. The finite verifier checks both incidence Gram matrices
and all 252,873 complete quadrangles in the planes of orders 2, 3, 4,
5 and 7. The diagonal points are collinear exactly in characteristic
two, including all seven Fano quadrangles. The [obstruction proofs](docs/obstructions.md)
derive the Bruck–Ryser contradiction at orders 6 and 14.

## Native verification

The engine builds its own deterministic corpus. It checks 8,192 instances
each of a determinant, Desargues, Pappus, Pascal, Brianchon and cross-ratio
invariance. It compares every intermediate join, meet, transformed point,
ratio product, residual and mask across available implementations.
[Python replay](tests/native_oracle.py) recomputes 1,147,584 output words
for the 49,152 valid cases and 384 negative controls.

The suite also rejects 397 certificate mutations, eight Python arithmetic
mutants, two C arithmetic mutants and three out-of-range inputs. It flips
one bit in each of 8,896 result words per available engine.
[Native arithmetic](docs/native.md) gives the signed 64-bit bounds and
benchmark protocol.

| Command | Effect |
| --- | --- |
| `make python-check` | Run all three Python modes, including native replay |
| `make bench` | Compare available kernels and report median throughput relative to scalar |
| `make sanitize` | Run the native checks under both sanitizers |
| `make regenerate` | Rewrite the datasets and their SHA-256 manifest |
| `make clean` | Remove the native executables |

Licensed under [Apache-2.0](LICENSE).
