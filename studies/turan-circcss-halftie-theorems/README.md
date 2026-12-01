# Turán Unitary Power-Sum Ceiling, Block-Circulant CSS (`BB144`), and Odd-$q$ Half-Tie Theorems

Self-contained, CPU-only study (`studies/turan-circcss-halftie-theorems/`) formalizing three exact spectral and discrete arithmetic theorems in constructive Lean `4.36.0` pure-`Init` (`[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) alongside exact integer / $\mathbb{F}_2$ Python verification.

## Epistemic Scope (`VERIFIED (exact Z/GF(2) + Lean 4.36.0 pure-Init)`)

- **Constructive Lean 4.36.0 formalization (`43` theorems total):**
  - [`TuranTrace.lean`](TuranTrace.lean) (`14` theorems): Brahmagupta–Fibonacci Gaussian-integer norm multiplicativity, double-angle norm preservation, power norm $N(\alpha^k) = N(\alpha)^k$, Chebyshev–Newton recurrence $S_{k+2} = 2x S_{k+1} - r^2 S_k$, exact degree-$k$ trace ceiling $|S_k| \le 2mr^k$, and Hasse/Ramanujan bounds $a_p^2 \le 4p$ for $y^2 = x^3 + x + 1$.
  - [`CircCSS.lean`](CircCSS.lean) (`18` theorems): general $\mathbb{F}_2$ block-CSS commutation $H_X H_Z^\top = AB + BA \equiv 0 \pmod 2$ for commuting $(A, B)$ plus constructive proof that all periodic circulant matrices commute via reflection and shift reindexing.
  - [`HalfTie.lean`](HalfTie.lean) (`11` theorems): exact characterization of the unique odd-$q$ rounding boundary $4x + 1 \in \{q, 3q\}$, proving $(2x + \lfloor q/2 \rfloor)/q = (4x + q)/(2q)$ identically for all odd $q$, while the $(q+1)/2$ offset rounds up at $x = 832$ for $q = 3329$.
- **Exact integer / $\mathbb{F}_2$ verification & independent oracle:**
  - [`turan_circcss_halftie_verify.py`](turan_circcss_halftie_verify.py) runs a primary exact verifier and an independent algorithmic oracle (Chebyshev–Newton recurrence, Euler-criterion Legendre sums, bitmask $\mathbb{F}_2$ Gaussian elimination, closed-form half-tie scan), certifying `BB144` (`n=144`, `rows=72`, `entries=5184`, `nonzero=0`, `rank_x=66`, `rank_z=66`, `k=12`) and `q=3329, x=832`. Odd moduli `q < 3` are refused with `BAD_MODULUS` (even moduli with `EVEN_MODULUS`).
  - **Paley `ramanujan` scope (exact integer eigenvalue certificate, no numerical eigensolver):** for each prime `p ≡ 1 (mod 4)`, the report certifies symmetry, `k`-regularity, the SRG identity, and the entrywise matrix identity `(2A+I)² = p·I + (p−1)·J`. Since `J` annihilates `1⊥`, every nontrivial eigenvalue is forced to `θ = (−1±√p)/2`, and the Ramanujan bound `|θ| ≤ 2√(k−1)` is certified by the exact integer test `gap ≥ 0 ∧ 4p ≤ gap²` with `gap = 16(k−1) − p − 1` (the squared form of `(1+√p)/2 ≤ 2√(k−1)`). The flag is `True` only when all of these checks pass.
  - [`test_turan_circcss_halftie.py`](test_turan_circcss_halftie.py) verifies all invariants, cross-oracle parity, refusal controls, and strict AST/CRLF/hygiene checks with zero stdout bytes on pass.

## Reproduction

```bash
cd studies/turan-circcss-halftie-theorems
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} turan_circcss_halftie_verify.py --check
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 ${flags} test_turan_circcss_halftie.py
done
# With Lean 4.36.0 (`lean` and `lake` on PATH):
PYTHONDONTWRITEBYTECODE=1 python3 -I -B turan_circcss_halftie_verify.py --check --live-lean
```
