# lie-algebra-certs

Two independent programs verify a fixed collection of exact Lie algebra calculations. Python constructs the witnesses from named diagrams and compares each serialized row. C checks the witnesses against its own diagrams, arithmetic and representation calculations. A successful run prints the SHA-256 of the accepted bytes. A failed run exits with an error and prints no digest.

The collection covers 28 finite Cartan matrices, three obstructions to finite type, nine complete root systems, 33 Weyl dimensions, 20 full weight tables and five tensor products. The [certificate format and derivations](CERTIFICATES.md) describe the conventions, algorithms and mathematical assumptions.

## Run locally

Use Python 3.10 or later and a C11 compiler with signed `__int128` and checked arithmetic builtins. The audit uses Linux, GNU Make, GCC with ASan and UBSan, and coreutils. The verifiers need no third-party packages. C includes its own SHA-256 implementation.

```sh
python3 -I -B python/verify.py corpus/lie.cert
make
.build/verify corpus/lie.cert
.build/verify-san corpus/lie.cert
```

Each command that verifies the corpus prints this line.

```text
2ee4e8432dc294de6cfc754b96c8fee18029c272296f0a4ef9b20b7ab4515a04
```

| Command | What it does |
| --- | --- |
| `make parity` | Regenerates the bytes in memory and compares four Python modes and both C builds with the file digest |
| `make mutate` | Runs the record, source and signed-integer boundary tests |
| `make check` | Runs parity and mutations, then checks every entry in `SHA256SUMS` |
| `make bench` | Times complete verifier processes and checks peak resident memory |
| `make regenerate` | Replaces the corpus with the Python generator's output |
| `make manifest` | Hashes tracked files other than the manifest itself |

## Results in the corpus

Finite types are A1–A8, B2–B6, C2–C6, D4–D8, G2, F4, E6, E7 and E8. The affine A2 and E8 matrices have positive primitive nullvectors. The affine E8 marks in file order are `1 2 3 4 5 6 4 3 2`. E10 has determinant −1 and final pivot −1/4. Its ten vertex deletions give one affine and nine positive definite matrices.

The nine root systems contain 578 roots in total. The programs check all 82,732 ordered pairs within their respective systems. The two lengths for G2 have squared ratio 3, and those for B3, C3 and F4 have squared ratio 2. The D4 diagram acts by all six permutations of its outer nodes.

| Type | Roots | Short / long | h | h dual | Length of w₀ | Exponents |
| --- | ---: | --- | ---: | ---: | ---: | --- |
| A4 | 20 | one length | 5 | 5 | 10 | 1, 2, 3, 4 |
| B3 | 18 | 6 / 12 | 6 | 5 | 9 | 1, 3, 5 |
| C3 | 18 | 12 / 6 | 6 | 4 | 9 | 1, 3, 5 |
| D4 | 24 | one length | 6 | 6 | 12 | 1, 3, 3, 5 |
| G2 | 12 | 6 / 6 | 6 | 4 | 6 | 1, 5 |
| F4 | 48 | 24 / 24 | 12 | 9 | 24 | 1, 5, 7, 11 |
| E6 | 72 | one length | 12 | 12 | 36 | 1, 4, 5, 7, 8, 11 |
| E7 | 126 | one length | 18 | 18 | 63 | 1, 5, 7, 9, 11, 13, 17 |
| E8 | 240 | one length | 30 | 30 | 120 | 1, 7, 11, 13, 17, 19, 23, 29 |

The E8 Gram matrix is even and unimodular. Its roots attain the kissing bound of 240 in dimension eight. The Coxeter characteristic polynomial is Φ₃₀. The longest element acts as −I except in A4 and E6, where its negative induces the nonidentity diagram involution.

### Representations

The dimensions below are in certificate order. A table entry `d (w)` means dimension `d` with `w` distinct weights. Every multiplicity is a positive integer. The 3,179 weight records sum to 4,727 when counted with multiplicity.

| Type | Weyl dimensions | Full Freudenthal tables |
| --- | --- | --- |
| A4 | 5, 24 | 5 (5), 24 (21) |
| B3 | 7, 21 | 7 (7), 21 (19) |
| C3 | 6, 21 | 6 (6), 21 (19) |
| D4 | 8, 28 | 8 (8), 28 (25) |
| G2 | 7, 14, 27, 64, 77 | 7 (7), 14 (13), 27 (19), 64 (31) |
| F4 | 26, 52, 273, 324, 1274 | 26 (25), 52 (49) |
| E6 | 27, conjugate 27, 78, 351, 650 | 27 (27), 78 (73) |
| E7 | 56, 133, 912, 1463, 1539 | 56 (56), 133 (127) |
| E8 | 248, 3875, 27000, 30380, 147250 | 248 (241), 3875 (2401) |

For E8 the smallest nontrivial representation is the adjoint. Each of its 240 roots occurs once and the zero weight occurs eight times. In the 3875 the highest orbit contributes 2,160 weights once each, the root orbit contributes 240 weights seven times each, and zero contributes 35.

| Type | Tensor product | Irreducible summands, each once |
| --- | --- | --- |
| G2 | 7 ⊗ 7 | 1 ⊕ 7 ⊕ 14 ⊕ 27 |
| F4 | 26 ⊗ 26 | 1 ⊕ 26 ⊕ 52 ⊕ 273 ⊕ 324 |
| E6 | 27 ⊗ conjugate 27 | 1 ⊕ 78 ⊕ 650 |
| E7 | 56 ⊗ 56 | 1 ⊕ 133 ⊕ 1463 ⊕ 1539 |
| E8 | 248 ⊗ 248 | 1 ⊕ 248 ⊕ 3875 ⊕ 27000 ⊕ 30380 |

Each decomposition uses a shifted Weyl character sum, dimension and Casimir trace. For E8 direct character convolution also agrees with the sum of the five characters at every dominant weight.

## Audit scope

The file has 4,063 records. We count 111 theorem groups by their opening tags. This counts instances of known results and includes the two dihedral controls. The schedule and format are fixed. Neither program is a general classifier for user-supplied Cartan matrices.

The Python modes combine `-I -B` with each choice of `-O` and `-W error`. Both C builds use `-std=c11 -O3 -Wall -Wextra -Werror`. The instrumented build adds address and undefined behavior sanitizers with frame pointers. The tests run 64 distinct input mutations through optimized Python with warnings as errors and through both C builds. They also test 18 Python and 18 C source edits. Crashes, compilation failures and sanitizer reports fail the audit. A passing run kills all 100 specified mutants. This is a finite test set.

The benchmark fixes `OMP_NUM_THREADS=1` and `CUDA_VISIBLE_DEVICES=""`. It discards one warmup per executable and reports the median of three wall times in nanoseconds, including process startup, file I/O, verification and hashing. A small C launcher measures elapsed time with the monotonic clock and obtains peak RSS from Linux `wait4`. This keeps the Python test runner's memory out of the C measurement. Every run must stay below 250 MiB. Speedup is the Python median divided by the optimized C median.

One local run with CPython 3.14 and GCC 16 gave the following results. Timings depend on the host and its load.

| Process | Three runs in ns | Median in ns | Peak KiB |
| --- | --- | ---: | ---: |
| Python | 903828159, 767882673, 815181063 | 815181063 | 19872 |
| C with `-O3` | 44882532, 38876609, 43410480 | 43410480 | 2312 |

## Law-4 novelty tag

N0 mathematics, N1 engineering candidate for independent cross-language exact certification.

`WEIGHTS=0` refers to learned model parameters. The corpus contains mathematical weights.

Released under the [MIT license](LICENSE).
