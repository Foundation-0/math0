# Verification protocol

`make test` compares a fresh generation with the tracked bytes and
checks that the prime inventory is exactly the set used by the other
records. The Python driver in [parity.py](../scripts/parity.py) requires
zero exit status, empty standard error and exact agreement with an
independently computed SHA-256 plus LF for every run.

| Program | Options |
| --- | --- |
| Python | `-I -B` |
| Python | `-I -O -B` |
| Python | `-I -B -W error` |
| Python | `-I -O -B -W error` |
| C11 | `-std=c11 -Wall -Wextra -Werror -O3` |
| C11 | `-std=c11 -Wall -Wextra -Werror -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -fno-pie -no-pie` |

[Further checks](../scripts/crosscheck.py) construct 720 split cubics,
17 cyclotomics by exact division and 330 forms with known primitive
points. They also compare 980 local Hilbert signs with finite searches
for primitive zeros and check 19 large-precision examples.
The last group includes 257-digit Teichmüller lifts, 512 or 513 digits
of Newton precision and 400 digits in a linear system.

## Mutations

`make audit` runs the [mutation harness](../scripts/mutate.py). Every
original verifier tested in the audit must first accept the full corpus.
Each of the [72 mathematical and 22 encoding changes](../scripts/cases.py)
must then be rejected by optimised Python with warnings as errors, the
optimised C binary and the sanitised C binary. A mathematical challenge
gets a fresh, valid single-record header. Thus the group size and
ordering cannot mask a missing mathematical check.

The [source edits](../scripts/mutations.py) affect 24 Python and 24 C
predicates, one at a time, in temporary copies. Each edit must match
exactly once. The harness runs Python with optimisation enabled and
recompiles each C mutant with both sanitizers. A change must cause a
clean rejection of a valid corpus or acceptance of a specific forged
certificate. For example, replacing the exact Dixon residual by a
congruence accepts a right-hand side changed by the full modulus.
A change to the dyadic branch must fail on correct signs.

A compiler failure, process crash, timeout, unexpected diagnostic,
sanitizer report or stale edit fails the audit. Only a normal rejection
with no digest or a successful verification with the correct digest
counts. The score covers 142 distinct changes, counting each data change
once across all programs. It describes this fixed suite. Additional
[signed arithmetic tests](../scripts/limits.c) exercise both extrema and
five checked overflow rejections outside the mutation count.

## Benchmark

`make bench` runs the full file in new processes with `OMP_NUM_THREADS=1`
and `CUDA_VISIBLE_DEVICES=""`. The benchmark warms each command once,
alternates three Python and C runs, checks every digest, then divides
the median Python wall time by the median C wall time. Times include
startup, parsing, arithmetic and hashing. The script uses integer
nanoseconds. Linux `wait4` supplies each child's peak RSS in KiB. The
script rejects a peak of 250 MiB or more, including on warm-up.
Timings depend on the host and process startup costs.

One Linux run with Python 3.14.8 and GCC 16.2.1 on the 130,060-byte corpus
gave the following measurements.

| Command | Three wall times (ns) | Median (ns) | Peak RSS (KiB) |
| --- | --- | ---: | ---: |
| Python `-I -B` | 319733022, 332375655, 210284079 | 319733022 | 18484 |
| C11 `-O3` | 7467591, 5189244, 8493618 | 7467591 | 17216 |

The ratio of medians was 42.82. These are end-to-end measurements for
this corpus, including the cost of starting the interpreter.
