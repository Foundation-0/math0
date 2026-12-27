# An exactly verified [[126, 42, 8]] quantum LDPC code with weight-8 checks

This directory holds a CSS quantum error-correcting code that stores 42 logical qubits in 126 physical qubits. Every check touches exactly 8 qubits, no qubit sits in more than 3 checks of either type, and the exact distance is 8 on both the bit-flip side and the phase-flip side. The whole code follows from 16 integer exponents modulo 21.

In `[[n, k, d]]` notation, `n` counts physical qubits, `k` counts logical qubits, and `d` is the distance: the smallest number of qubits an error can hit while changing the stored state without tripping any check.

A CSS code checks bit flips and phase flips with two separate binary matrices, H_X and H_Z, which must satisfy H_X H_Z^T = 0 over the field with two elements.

## What is here

- `data/` holds the 16 exponents, both 42 x 126 parity-check matrices as text, the two weight-8 logical operators, and the script that regenerates the matrices from the exponents.

- `lean/Hunt.lean` is the formal module from the discovery record, extracted verbatim. It imports only `Init`, contains no `sorry`, no `admit`, no `axiom` and no `native_decide`, and proves the algebra plus the concrete checks by kernel computation.

- `python/verify.py` is the certifier shipped with the discovery record, extracted verbatim. `python/independent_css_oracle.py` is a second verifier written from scratch for this local check; it shares no code with the first and rebuilds both matrices directly from the 16 exponents.

- `cpp/mitm_distance.cpp` is a third verifier, in C++. The discovery record contains no C++ source (its C++ run happened in memory), so this file is a local re-implementation written for this check, not an extraction.

- `results/` holds the captured output of every run listed below.

## Reproduce

Run from this directory. You need Python 3.10 or later, a C++17 compiler supporting 128-bit integers, and Lean 4.37.1 with lake. The Python programs use only the standard library.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 -I -B data/generate_matrices.py
python3 -I -B python/verify.py
python3 -I -B python/independent_css_oracle.py
python3 -I -O -B python/independent_css_oracle.py
python3 -I -B -W error python/independent_css_oracle.py
g++ -O2 -std=c++17 -o /tmp/mitm cpp/mitm_distance.cpp && /tmp/mitm
cd lean && lake build --wfail && lake env leanchecker --fresh
```

The extracted certifier `python/verify.py` uses assertions and refuses to run under `-O` by design, so run it in the plain mode shown. The independent oracle carries no assertions and no floating-point arithmetic, and all three of its modes produce byte-identical output. The last line builds the formal module with warnings as errors and replays it in a fresh kernel; it needs the `leanchecker` binary on the path.

## Qualification

The code improves the checked frontier entry [[126, 42, 7]] with weight-8 checks: same block length, same logical count, same check weight, distance 8 instead of 7. The figure of merit k*d^2/n rises from 49/3 (about 16.33) to 64/3 (about 21.33), a gain of about 30.6 percent. It also lowers the check weight of the previously listed [[126, 42, 8]] code from 9 to 8.

This is not an absolute record. The existing weight-8 code [[128, 20, 12]] scores 22.5 on the same figure of merit, which this code does not reach. Worldwide novelty is not established; the comparison covers the public challenge board snapshot and the literature indexes named in the discovery record, accessed on 27 December 2026.
