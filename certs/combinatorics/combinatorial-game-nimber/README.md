# Combinatorial game certificates

Exact certificates for finite impartial games, subtraction periods, Wythoff pairs, misère Nim and Red–Blue Hackenbush. The normal-play tables contain 7,613 positions, 36,838 legal transitions and 12,518 explicit mex witnesses.

## Run

```sh
make check
```

Use a Linux environment with Python 3.10+, Make, `sha256sum` and a C11 compiler with target attributes and address and undefined-behavior sanitizers. The rounding diagnostic requires binary32 and binary64 with round-to-nearest. The native engine always includes scalar code. On x86 it runs every vector implementation supported by the CPU and operating system.

The check sets `OMP_NUM_THREADS=1`, verifies `SHA256SUMS`, regenerates all ten files in memory and compares their bytes. It runs the independent verifier in isolated, optimized and warnings-as-errors modes, tests the native kernels in optimized and sanitized builds, replays the rounding failures and times each available kernel. It needs no network access.

| Command | Result |
| --- | --- |
| `python3 -I -B verify.py` | Verify the committed certificates and run corruption tests |
| `make regenerate` | Rewrite the JSONL files and manifest |
| `make bench` | Print median CPU time per position and speedup over scalar |
| `make clean` | Remove generated vectors and executables |

## What the checks cover

| Files in `data/` | Coverage |
| --- | --- |
| `graphs.jsonl` | 74 DAGs, including 4 product graphs with 4,049 vertices and 25,240 edges |
| `periods.jsonl` | 67 subtraction rules, including three with a nonzero preperiod |
| `wythoff.jsonl`, `board.jsonl` | 8,192 quadratic pairs, a complementary partition through 13,254 and recursive play on all 129 × 129 ordered positions |
| `fibonacci.jsonl`, `drift.jsonl` | Fibonacci indices 2 through 256 and the first two format-specific rounding errors |
| `misere.jsonl` | 2,025 positions, 21,708 legal moves and 468 moves whose winning status changes |
| `stalks.jsonl`, `sums.jsonl` | 1,023 stalks, 4,929 ordered sums, 1,023 inverse pairs and 123,039 strict order comparisons |
| `words.jsonl` | 1,105 unsigned 64-bit cases, including the empty sum, bit 63 and all mex values from 0 to 64 |

The generators and checkers share no game code. The generators use forward moves, XOR, greedy pairing, Nim criteria and signed stalk expansions. The checkers rebuild moves in reverse, compute direct product mex, test quadratic inequalities and solve game trees under both play conventions. [Proofs and data conventions](PROOFS.md) covers the arguments behind the finite checks and the induction steps.

### Two failures of naive evaluation

For `(2,1,1)`, normal play wins by moving to `(0,1,1)`. Under misère play that move loses. The unique winning move leaves `(1,1,1)`.

Rounding the golden ratio to the indicated format and multiplying in that same format first gives a wrong floor at the indices below. The proof uses integer floor sums over the entire preceding range. A separate native scan multiplies exact dyadic operands and checks every result against integer quadratic bounds.

| Format | First n | Exact floor | Floor after rounding |
| --- | ---: | ---: | ---: |
| binary32 | 2,584 | 4,180 | 4,181 |
| binary64 | 102,334,155 | 165,580,140 | 165,580,141 |

## Native verification

`make check` exports 2,242 Nim positions and 8,718 mex masks from the verified data. The executable accepts ASCII records with unsigned decimal fields separated by single spaces and terminated by LF. Include both kinds of records.

```text
N 3 2 1 1 2 0 0
M 7 3
```

An `N` row contains the heap count, heaps, XOR, first winning index and replacement. Indices start at zero. For XOR zero, the index equals the heap count and the replacement is zero. An `M` row contains the bitset and mex. The full word has mex 64.

```sh
build/nimbers --verify build/vectors.txt
build/nimbers --check build/vectors.txt
```

`--verify` dispatches to the widest available implementation. `--check` compares all implementations against the supplied results and an additional 266,689 cases per operation. Each Nim kernel reduces heap columns, selects the first legal reduction and recomputes the post-move XOR. Each backend must detect 320 output bit flips, 11 malformed inputs and seven false certificates. Python also injects semantic faults after decoding, so a checksum failure cannot mask a missing mathematical check.

The benchmark uses 4,096 positions, 16 heaps, 128 passes for Nim and 4,096 passes for mex. It rotates backend order over seven trials and reports the median CPU time. Input generation and correctness checks run outside the timed section. Results depend on the host.

Licensed under [Apache-2.0](LICENSE).
