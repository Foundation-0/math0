# Reproducing the verification

From the repository root, run

```sh
OMP_NUM_THREADS=1 make check
```

The full build uses an x86-64 Linux machine with AVX2 and AVX-512F,
Python 3.10 or later, GNU Make 4.4 or later, GCC with C11 intrinsics and
both sanitiser runtimes, and standard utilities including `sha256sum`.
There are no third-party Python dependencies. The driver checks CPU
support before calling either vector implementation and fails if a
required path is unavailable. The portable checks need no vector hardware.

| Target | Work performed |
| --- | --- |
| `make python` | Run the exact proofs in all three modes and export verified rows for the native tests |
| `make native` | Run the optimised C11 verifier including mutations |
| `make sanitize` | Check the same corpus under AddressSanitizer and UndefinedBehaviorSanitizer with leak detection |
| `make bench` | Verify the optimised kernels and measure CPU time |
| `make generate` | Intentionally replace the checked-in certificates and SHA256SUMS |
| `make clean` | Remove generated build products |

## Proofs and reproducibility

`verify.py` computes the certificates in memory, checks their mathematical
content, compares every byte with the stored files, reconstructs SHA256SUMS
and checks the parsed records. The ordinary check leaves the stored proofs
untouched. All transient files go under `build/`.

The three runs use `python3 -I -B`, `python3 -I -O -B` and
`python3 -I -B -W error`. Their standard output must match byte for byte.
The first run also emits a header for the native tests. The verifier
rejects duplicate keys, non-integral numbers and Boolean substitutes for
integers. Failed checks raise exceptions even with optimisation enabled.

[The mutation suite](mutations.py) changes 34 pieces of proof data one at
a time and substitutes six faulty calculations. Each case must fail at a
specified mathematical check, independently of the file comparison. The
[native build](native/rules.mk) also compiles three faulty kernels per
backend. They omit a product, accept degree two in place of one or ignore
the stored partner. Each altered routine must disagree with its reference
on a full batch of vector lanes. The percentages refer only to these
deliberately injected faults.

## Native verification

[The interface](native/kernels.h) takes rows packed by column. Each lane
represents one check. All builds disable automatic tree vectorisation.
The scalar code uses unsigned 32-bit operations. The explicit AVX2 and
AVX-512F intrinsics operate on eight and sixteen lanes respectively.
Remaining rows use the scalar code. Test lengths from zero through 33
cover all remainders, with a guard word after the output.

* **Boundary square.** Each row contains at most four products of
  incidences in $\{-1,0,1\}$. Adding their residues modulo $2^{32}$ is
  exact for the zero test since the integer sum lies in $[-4,4]$.
* **Matching.** Each selected cover contributes at both ends. Each row
  holds the incident multiplicities indexed by the vertex toggled.
  With at most 13 entries of size at most two the degree cannot wrap.
  Only zero and one pass.
* **Path step.** Vertex masks encode $x,b,y$. The kernel checks presence
  of $b$, the partner of $x$, distinct endpoints and both facet relations.
  In a downward-closed complex the two faces then exist. The full graph
  traversal and rational elimination belong to the exact verifier.

[The native corpus](native/engine.c) starts with the full two-skeleton
on seven vertices. For each integer $m$ from 0 to 4095 choose root
$m\bmod 7$. Order the 20 tetrahedra containing the root by increasing
vertex mask, keep the first eight and select the other twelve by the bits
of $m$. The common intersection recovers the root, which recovers the
ordering and hence $m$. Pair every non-empty face missing the root with
its union with the root when present. An up step adds the root and a
down step cannot remove it. These are 4,096 distinct acyclic matchings.

A dense signed boundary calculation, incident pair counts and direct
facet enumeration supply the reference results. Tests also change
incidence signs, add duplicate and overlapping pairs and try invalid
path steps. [The exporter](export.py) adds 2,626 rows derived from
the verified field certificates. Every 32-bit output is compared with
the expected word. A single differing bit fails the run.

| Check | Rows per backend |
| --- | ---: |
| Boundary square | 2,983,232 |
| Matching | 1,881,155 |
| Path step | 3,385,170 |

## Timing

The benchmark uses the first complete batch of 4,099 rows for each
kernel. One trial calls it 4,096 times. Each of seven trials rotates
the order of the three backends. The middle CPU time from `clock()` is
reported in ticks alongside ticks per second and the ratio of the
scalar median to each median. The timed region excludes generation,
reference checks and output consumption. These are single-thread
measurements of repeated kernel calls. They do not predict the elapsed
time of the entire proof or guarantee a speed-up on another machine.
