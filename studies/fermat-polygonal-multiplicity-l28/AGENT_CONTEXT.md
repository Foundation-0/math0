# Agent context: polygonal multiplicity L(28)

Definitions
- `P_s(r) = r((s-2)r - (s-4)) / 2`, with `s >= 3` and `r >= 2`.
- `A(N) = #{(s, r) : P_s(r) = N}`. Equivalent test: `r(r-1) | 2(N-r)` and `s >= 3`, with `s - 2 = 2(N-r) / (r(r-1))`.
- `L(k) = min{N : A(N) = k}`.

Claims and where each is checked
- `A(2^m) = tau(m) - 1`, `m >= 2`: `HexagonFermat.lean` (all `m`), `verify_hexagon_fermat.py` (`m <= 64`).
- `A(2^m + 1) = tau(odd(m))`, `m >= 1`: same two files.
- Density of `{A >= 3}` is at least `1/(8*168^2)`; the class is `N = 148 mod 168` (Lean).
- `L(28) = 14189300403201`: `A = 28` in Lean; minimality requires `sieve_l28.c` and an actual full-run receipt `sieve_l28_run.txt` (not present).

Commands (run from this directory)
- `python3 -I -B verify_hexagon_fermat.py` (also `-I -O -B` and `-I -B -W error`). Without the native receipt, the verifier reports minimality as not verified; the executed sections must pass.
- `lake build && lake env leanchecker --fresh HexagonFermat` with the toolchain in `lean-toolchain` (Lean 4.37.1, no Mathlib).
- `gcc -O3 -march=native -fopenmp -o sieve_l28 sieve_l28.c` builds the sieve; `./sieve_l28 14189300403201` runs it. The author reported 64 s wall on 16 threads; original receipt absent. No binary is committed.

Constraints
- Python: standard library only, zero floats, no bare `assert`.
- The verifier reads `oeis_A063778.txt`, `oeis_A177025.txt` and optionally an actual new `sieve_l28_run.txt` from its own directory.
- Not machine-checked: minimality of `L(28)` and the density bound.
