# Checking the results

Start in an extracted copy of this directory. The checksum list describes the files before compilation. The tools required for the proofs are Lean 4.37.1 and its matching checker. The arithmetic checks use a C++17 compiler and the Python standard library.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=2
sha256sum -c SHA256SUMS
python3 -I -B -W error verify/replay.py
cd lean
lake build --wfail
lake env "$HOME/.local/bin/leanchecker" --fresh -v Covering
```

Use the complete checker invocation in the proof directory. The module name is required. The [build record](evidence/lean.txt) lists the dependencies of all public theorems.

## What the checks establish

The [C++ verifier](verify/oracle.cpp) and the [Python verifier](verify/oracle.py) share the input tables and no implementation code. Each reconstructs the complete list of mixed improvements and verifies all uniform certificates. The output is the literal concatenation of `mixed.tsv` and `uniform.tsv`, including both headers.

The first program enumerates coordinate supports and maximises the earlier comparison over every pivot. It traverses the uniform certificates from the root and checks the two endpoints of each interval of smaller degrees. The other program uses binomial coefficients, finds the pivot from the cumulative counts and checks every pair of degrees from the leaves upwards.

The [test driver](verify/replay.py) compiles with `g++ -std=c++17 -O3`. It compares stdout in the three modes `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. Each program must reject 15 altered inputs. These include a changed baseline, an overstated bound, altered costs, a duplicate path and truncated files.

The driver also reconstructs the formal instance declarations and all intermediate weight lists from the data files. The kernel proves the covering arguments. The arithmetic checks test the certificates and comparisons independently. The source records and historical comparisons lie outside the formal theorems.

## Checking the transcription

The first three entries of [the source register](evidence/sources.json) give the PDF addresses and byte digests. To audit the extraction, save those files in order under the names below. Run from the study root with `pdftotext` installed. This optional check requires the recorded editions.

```sh
python3 -I -B -W error verify/tables.py mixed_tables.pdf 6-21_tables.pdf v16i1r133.pdf
```

The [results](evidence/checks.txt) include this comparison. The two arithmetic programs work offline from the bundled data.
