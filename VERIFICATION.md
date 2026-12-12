# Verification protocol

Run `make check` from the repository root. Only the standard libraries,
a C compiler with the required extensions, sanitizers, Make and a checksum
utility are needed. The Makefile requests one CPU thread, disables accelerator
visibility and sets `WEIGHTS=0`. The examples consist of small exact instances
constructed in [gallery.py](tests/gallery.py).

## Controls and independent computations

| Gate | Required observation |
| --- | --- |
| `make verify` | Every file listed in `SHA256SUMS` has the specified digest. The manifest excludes itself and local build products. |
| `make unit` | 26 tests, zero skips, identical regenerated example bytes in four isolated Python processes. |
| `make parity` | All four Python modes and two C builds accept 134 controls and reject 437 malformed, truncated or invalid records. Separate tests exercise framing, batch recovery and the producer CLI. |
| `make mutations` | All six configurations reject 397 distinct single-field corruptions. Each language also detects all 120 selected mutations of its own source. |
| `make replay` | Three isolated rebuilds yield identical bytes for the manifest, check transcript, regenerated examples, parity and data-mutation records and verdicts. |
| `make bench` | Each timed process accepts the same 192 proofs. Report the median wall time in nanoseconds over five complete batches per engine. |

All Python runs use `-I -B` with the four combinations of `-O` and `-W error`.
The C builds use `-std=c11 -Wall -Wextra -Werror` and either `-O3` or
`-O1 -fsanitize=address,undefined` with frame pointers. A sanitizer diagnostic,
unexpected status, missing verdict or failed compilation fails the run.
Neither checker consults the examples or a stored answer table.

* The graph oracle enumerates simple paths and cycles on small graphs,
  including every two-vertex graph with arc choices absent, $-1$, $0$ and
  $1$. It groups critical cycles by overlap. The verifier uses tight arcs
  and component periods. C computes reachability with bit sets. Python
  uses a strongly connected component decomposition.
* The assignment oracle enumerates permutations up to order six. This
  tests a Hungarian producer and verifiers based on primal and dual sums.
* The geometric oracles include 81 liftings of a square, a missing-cell
  counterexample and independent Fourier–Motzkin elimination for strict
  planar sign feasibility. The witnesses are produced by a strip sweep.
  Both verifiers count chambers from the distinct crossings of each line.
* Controls include an alternative optimal potential, a rotated critical
  cycle, a witness on a canceled hinge, a strip of width $10^{-24}$,
  a vertex numbered 63, and values at the wire integer limit.

## What a mutation kill means

[The data suite](tests/corpus.py) alters 130 instance fields and 267 proof
fields. It changes costs on certified assignments, heights of marked terms,
nonzero hinge parameters, dual bounds and other values fixed by the proof.
The mutations use canonical scalar encodings. A witness can move within
its chamber, so arbitrary coordinate perturbations would give an unsound
negative control. Every tested corruption has to be rejected by every engine.

[The paired suite](tests/mutations.py) weakens 18 corresponding predicates
in temporary Python and C sources. Each invalid proof must fail in production,
fail under the unmodified selector and pass with its specific check bypassed.
The tests also require acceptance of an intact control and rejection of
trailing data with each bypass active.

The remaining 102 mutations per language target implementation-specific
expressions. [Python faults](tests/faults_py.py) change the Karp recurrence,
proof construction or the checking logic. The test requires a wrong numerical
optimum, an invalid emitted proof, or an explicit proof-check rejection of a
valid control. [C faults](tests/faults_c.py) alter arithmetic, graph operations,
assignment checks, oriented minors or arrangement calculations. Both compiled
test builds must reject a specified valid witness under the selected change
and accept the original controls. Compiling a selector into temporary copies
allows each record to activate exactly one change. Production binaries have
no fault selector.

These are curated, distinguishable faults. The score measures this finite
catalog. It does not estimate the probability of catching arbitrary defects.

## Arithmetic, memory and reproducibility

The C implementation reduces rationals, cancels factors before multiplication,
checks signed addition and multiplication, and excludes the asymmetric signed
minimum so that negation is safe. Comparisons use continued fractions.
Exhausting the finite arithmetic range returns `REJECT`. For example, on a
self-loop of weight $2^{127}-1$, adding a constant 1 to the zero potential is
mathematically harmless but overflows the C edge bound. Keep intermediate
values within range when exchanging proofs.

[The replay program](tests/replay.py) copies the manifest and its declared
files to a new temporary directory per run, gives each run a fresh home and
temporary directory, and executes `make check`. It compares the byte strings
directly before reporting their SHA-256. Executable bytes, timing and memory
measurements are machine-dependent and excluded. The Linux resident memory
check uses the maximum per-process high-water mark over the driver and its
waited descendants, including the compiler. The run fails at 250 MiB.

The benchmark includes startup, parsing, proof verification and output.
Each batch repeats the 16 examples twelve times. Timings describe this
workload and depend on machine load. No performance threshold is assumed.
