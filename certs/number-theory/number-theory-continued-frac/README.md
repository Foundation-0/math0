# Continued fractions and Pell certificates

Exact certificates cover every nonsquare integer D from 2 through 120.
The tables include the complete periods, both signs of Pell's equation,
the first eight positive unit powers, and the first points where rounded
square roots give incorrect partial quotients.

## Run the checks

Use Python 3.10 or later, Make, diff, and a C11 compiler with target attributes,
overflow builtins, and the address and undefined behavior sanitizers.
The tested build uses GCC on Linux. No Python packages or network access are needed.

```sh
make check
```

The target sets `OMP_NUM_THREADS=1`, verifies the committed data in all three
Python modes below, regenerates it in `build/replay` for a byte comparison,
runs release and sanitized C tests, and benchmarks each supported engine.

```sh
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

`make regenerate` rewrites the five JSONL tables and [SHA256SUMS](data/SHA256SUMS).
Run `(cd data && sha256sum -c SHA256SUMS)` to check the files separately.
`make clean` removes the build directory.

## Coverage

| Table | Records | Checks |
|---|---:|---|
| [Rationals](data/rationals.jsonl) | 1,964 | Both finite spellings, exact matrix columns, alternating determinant |
| [Square roots](data/roots.jsonl) | 110 | 526 period states, 1,162 convergents, 24 odd periods, 880 powers |
| [Farey sequences](data/farey.jsonl) | 64 | Orders 1 through 64, 27,833 neighbor pairs, insertion and totient counts |
| [Stern–Brocot tree](data/tree.jsonl) | 1,023 | Every node through depth 9, including intervals touching infinity |
| [IEEE 754 witnesses](data/ieee.jsonl) | 4 | Exact dyadic expansions and step-rounded reciprocal traces |

[Generation](generate.py) and [verification](verify.py) share no implementation.
The verifier uses integers and rational arithmetic throughout. It checks 64
deliberate corruptions, including a nonminimal period and a later positive
Pell solution substituted for the fundamental one.

The [proofs](PROOFS.md) explain how three determinant cases exhaust all
competitors with denominator below the next convergent. For the 820 bounds
at most 16,384 the verifier also scans each denominator directly, making
1,035,780 nearest-integer comparisons.

## Fundamental solutions

The negative and positive columns give the least solutions with both
coordinates positive. The index of the integer part is zero.

| D | Period length | Norm −1 | Norm +1 | Positive index |
|---:|---:|---|---|---:|
| 61 | 11 | (29718, 3805) | (1766319049, 226153980) | 21 |
| 109 | 15 | (8890182, 851525) | (158070671986249, 15140424455100) | 29 |

## First wrong partial quotient

The dyadic column expands the stored square root as an exact fraction.
The iterated column rounds each remainder and reciprocal in the selected format.
Both methods first disagree with the exact expansion at the index shown.

| D | Format | Index | Exact | Dyadic | Iterated |
|---:|---|---:|---:|---:|---:|
| 61 | binary32 | 9 | 4 | 3 | 3 |
| 61 | binary64 | 19 | 3 | 4 | 4 |
| 109 | binary32 | 8 | 6 | 67 | 58 |
| 109 | binary64 | 16 | 2 | 3 | 3 |

Binary32 loses the first period. Binary64 preserves it and the negative
solution in both examples, then diverges during the second period. No prefix
of either recorded method yields norm +1. Repeating an already identified
first period would be a different procedure.

## Native checks and timing

The [C verifier](native/verify.c) constructs its own inputs. It evaluates
finite prefixes backwards and checks 2,103 continuant steps and 5,030
Farey pairs per engine. Checked arithmetic rejects any row whose intermediate
products or sums would overflow signed 64 bits. The large Pell certificates
use arbitrary precision in Python.

[Scalar, AVX2 and AVX-512F kernels](native/kernels.c) return both coordinates,
the signed determinant and predicate bits. Runtime feature checks select
available paths. Packed multiplication uses 32-bit partial products and needs
no AVX-512DQ. Every path must match the reference bit for bit, including
short batches and scalar tails. Tests reject 12 unsafe inputs and check
165 input faults and 7,680 single-bit output corruptions per engine.

`make bench` reports median nanoseconds per row and the ratio of scalar time
to each kernel's time. Each of nine samples follows 32 warm-up calls and
times 2,048 calls on the same 2,048 rows. Engine order rotates between samples.
Timing excludes input construction, overflow checks and output comparison.
The scalar build disables automatic vectorization. Results depend on the host.

[Apache License 2.0](LICENSE)
