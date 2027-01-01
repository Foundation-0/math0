# Agent context: binary polyhedral torsion

Setup
- `G` in {`S_4`, `2T`, `2O`}, `b` in `G`, `S_b = P_b + P_b^(-1) - 2I` acting on `Z[G]` by left regular representation.
- `D_x = P_x - I`. `M_n = D_c S_b^n D_a`. Torsion = nonzero Smith invariants above 1 of `M_n`.
- "Prime emerges" means some `p` divides a torsion invariant of `M_n` for some `n >= 1`, over all pairs `(a, c)`.

Verified (13,786 exact checks)
- Orders: `|S_4| = |2T| = 24`, `|2O| = 48`, `2O` order census `{1:1, 2:1, 3:8, 4:18, 6:8, 8:12}`, 8 conjugacy classes.
- `S_4`, order 4: torsion `[2^n - 1]^3` and `[2^n + 1]^3`; minimal polynomial `S(S+2)(S+4)`.
- `2T`, orders 3 and 4: no prime above 3. Order 6, odd half: minimal polynomial `(S+1)(S+4)`; torsion `Phi_6(2^(2n+1))/3` and `2^(2n+1) + 1`; 7 never appears.
- `2O`, orders 3, 4, 6: same minimal polynomials as `2T`.
- `2O`, order 8: even half `S(S+2)(S+4)`; odd half `S^2 + 4S + 2`. Torsion `3 * 2^k * A(n)` (multiplicity 8) and `3 * 2^k * B(n)/2` (multiplicity 4), where `A(n) = P_n` for odd `n`, `H_n` for even `n`, and `B(n) = 3 H_(2n) - 1`. First values: `A = 1, 3, 5, 17, 29, 99, 169, 577, 985, 3363`; `B = 8, 50, 296, 1730, 10088, ...`.
- Primes `5..997`: all `p = 7 mod 8` never divide `A(n)`; 50 primes below 1000 are excluded on the odd half (43 are `7 mod 8`; the rest are 41, 313, 353, 409, 457, 761, 809). Every odd prime is hit by the even half.
- Verdict field in `receipt.json`: `fourth_obstruction: false`.

Commands (from this directory)
- `python3 -I -B verify_binary_polyhedral_torsion.py`; also `-I -O -B` and `-I -B -W error`. Expected: exit 0 and stdout SHA-256 `f1b677d9f0cfe908ba736619112d6768f109a76bf5f4ee6fea0ab225ad171898` in all three modes (about 1.3 s each).
- `lake build && lake env leanchecker --fresh BinaryPolyhedralTorsion` with Lean 4.37.1 (`lean-toolchain`). No Mathlib, no `sorry`, no custom axioms.

Not machine-checked
- Smith normal forms for all `n` (Python covers `n <= 10`).
- The 7 sparse extra excluded primes.
- A single Lean theorem for all `p = 7 mod 8`; Lean covers `p < 200`, the Pell identity covers the general argument on paper.
