# Exact certificates for classical and quantum codes

Two independent verifiers check a fixed [catalog](certs/catalog.txt) of 34 records.
They establish the exact sizes and distances of 11 linear codes, solve their
Delsarte bounds with zero gap, and certify five stabilizer codes including the
23-qubit Golay code. All counts, signs and polynomial identities use integer
or rational arithmetic.

One case illustrates the value of keeping both sides of an LP certificate.
For binary length 15 and distance 5, the LP optimum is **256**. A linear code
of dimension 8 would also have 256 words. Its minimum-word residual would
have 128 words in length 10, where the LP gives **at most 256/3**. The residual
proves impossibility. The original LP has no room for a stronger dual witness.

## Run locally

The Python package uses only the standard library (3.10 or newer). The standalone
C11 program needs a compiler with signed `__int128`, bit-count, parity and
trailing-zero builtins. Run the commands from the repository root.

```sh
python3 -I -B verify.py
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/error_codes_cert.c -o /tmp/error_codes_cert
/tmp/error_codes_cert certs/catalog.txt
```

Both commands validate every record before emitting a report. A file argument
selects a replacement catalog. Status 0 means complete success, 1 means
rejection and 2 means incorrect usage. The separate `--batch` option reads
independent records on standard input and prints one `OK` or `REJECT` per line.
It returns 1 for empty input or any failure. Batch mode makes no completeness
claim. Generate the entire catalog from constructions and exact simplex pivots
with `python3 -I -B verify.py --generate`.

For the full checks use Linux, make, SHA-256 command-line tools and a compiler
with the address and undefined-behavior sanitizers.

```sh
sha256sum -c SHA256SUMS
make check
cat build/report.txt
cat build/metrics.txt
```

Each replay starts with only manifest files in a fresh directory. It rebuilds
the two C configurations and their mutation tests, regenerates the certificates,
compares the three verifier reports and runs the tests. The following Python
modes must give identical artifacts, including the four locally compiled
executables on the same toolchain.

```text
python3 -I -B
python3 -I -O -B
python3 -I -B -W error
```

The elapsed times in nanoseconds and maximum per-process RSS in KiB are local
measurements excluded from byte comparisons. The gate requires a peak below
250 MiB. For one local pass, `make test` runs generation, both builds and the
test suite. No external solver, hardware accelerator, package installation or
network service is needed.

## Classical results

The LP column bounds **all** codes of the specified alphabet, length and
minimum distance. Every displayed construction has exactly that many words.
Each dual is enumerated directly. The self-duality column checks equality of
spaces, a stronger condition than equality of weight counts.

| Construction | Parameters | Dual distance | Self-dual | LP optimum |
|---|---|---:|:---:|---:|
| Hamming | `[7,4,3]₂` | 4 | no | 16 |
| Extended Hamming | `[8,4,4]₂` | 4 | yes | 16 |
| Golay | `[11,6,5]₃` | 6 | no | 729 |
| Extended Golay | `[12,6,6]₃` | 6 | yes | 729 |
| Golay | `[23,12,7]₂` | 8 | no | 4096 |
| Extended Golay | `[24,12,8]₂` | 8 | yes | 4096 |
| Reed–Solomon | `[6,3,4]₇` | 4 | no | 343 |
| Reed–Solomon | `[6,2,5]₇` | 3 | no | 49 |
| Reed–Solomon | `[5,3,3]₅` | 4 | no | 125 |
| Simplex | `[7,3,4]₂` | 3 | no | 8 |
| Reed–Muller RM(1,4) | `[16,5,8]₂` | 4 | no | 32 |

The simplex code also attains Plotkin. For binary `[8,5,4]`, Griesmer requires
length at least 9, and the LP permits only 16 of the requested 32 words.

These binary examples exhibit strict improvement in cardinality. The Griesmer
column is the largest power of two allowed for a linear code. The other
columns are rational bounds before rounding. In the first three rows even
rounding all bounds down to powers of two preserves strict improvement.

| Length | Distance | LP optimum | Singleton | Hamming | Griesmer |
|---:|---:|---:|---:|---:|---:|
| 9 | 4 | 128/5 | 64 | 256/5 | 32 |
| 10 | 4 | 128/3 | 128 | 1024/11 | 64 |
| 16 | 7 | 2688/53 | 1024 | 65536/697 | 64 |
| 10 | 3 | 256/3 | 256 | 1024/11 | 128 |
| 24 | 8 | 4096 | 131072 | 16777216/2325 | 8192 |

## Quantum results

Here A counts stabilizers and B counts commuting Paulis, both modulo phase.
The low column counts nonidentity stabilizers below distance. The ball counts
Paulis of weight at most ⌊(d−1)/2⌋, including the identity.

| Code | CSS rows | Low | B at d minus A at d | Ball | Syndromes |
|---|:---:|---:|---:|---:|---:|
| Five-qubit `[[5,1,3]]` | no | 0 | 30 | 16 | 16 |
| Steane `[[7,1,3]]` | yes | 0 | 21 | 22 | 64 |
| Shor `[[9,1,3]]` | yes | 9 | 39 | 28 | 256 |
| Quantum Hamming `[[15,7,3]]` | yes | 0 | 105 | 46 | 256 |
| Quantum Golay `[[23,1,7]]` | yes | 0 | 759 | 50164 | 4194304 |

The five-qubit code saturates quantum Singleton and nondegenerate Hamming.
The nine low Shor elements are all two-site ZZ pairs within triples. Its ball
is descriptive only. The quantum Singleton test excludes `[[4,1,3]]` since
3 redundancy qubits cannot meet the required 4.

## Evidence and limits

- [Why the identities and bounds hold](WHY_ANALYSIS.md) derives the common
  character transform, the binary residual obstruction and the erasure argument.
- [Certificate format](FORMAT.md) specifies the data layout, bounds on inputs,
  verification algorithms and the mutation protocol.
- [Classical tests](tests/algebra.py) check known coefficients, MDS counts,
  full ambient syndrome kernels over all four prime fields and transform squares.
  [Pauli tests](tests/pauli.py) compare individual strings for 945 commuting
  three-qubit pairs and a four-qubit example.
- [Input tests](tests/inputs.py) check 448 distinct altered witnesses, 1,667
  distinct omissions, 20 malformed records and 36 positive controls.
  [Source mutation tests](tests/mutations.py) kill 168 of 168 specified
  first-order mutants in each implementation and build configuration.

This is finite, executable evidence for the listed parameters. It makes no
claim of classification up to equivalence or of new coding bounds. The
mathematics is N0. The reproducible implementation and test corpus are an N1
engineering contribution within this repository. See the [MIT license](LICENSE).
