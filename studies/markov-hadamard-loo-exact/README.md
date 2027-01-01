# Markov MVT Polynomial Balls, 16-Point Walsh-Hadamard, and Exact LOO Identities

Zero-import Lean 4.37.1 formalization (45 public theorems, 46 total with 1 private helper) and two deterministic Python verifiers covering Markov mean-value-theorem polynomial ball enclosures, 16-point Walsh-Hadamard butterflies, Cholesky/GPTQ error diffusion, and the Leave-One-Out (LOO) Sherman-Morrison residual identity.

The Lean module uses prelude only (`Int` and `Nat` arithmetic) to certify ball enclosure transfer, sharp Markov derivative bounds, Rump positive-definiteness and Lehmann-Temple lower bounds, exact 16-point WHT involution and Parseval conservation, 2D and 3D Cholesky error-diffusion loss reduction, and the dimension-free LOO Sherman-Morrison shortcut.

## Contents

- `MarkovHadamardLoo.lean`: 471 lines, 45 public theorems (46 total), zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Part I (Markov MVT balls and pencils): proves ball soundness (`inBall_mid`, `ball_add_sound`, `ball_sub_sound`, `ball_scale_nonneg_sound`, `markov_mvt_ball_sound`, `markov_mvt_lip_transfer`), Markov slope orderings (`markov_P1_le_T1`, `markov_T1_le_U1`, `markov_P2_le_brothers`), Rump SPD perturbation transfer (`rump_spd_perturbation`), and Lehmann-Temple lower bounds (`lehmann_temple_lower_bound`).

  - Part II (16-point Walsh-Hadamard butterfly): defines `Vec16` and the four butterfly stages (`whtStep1`, `whtStep2`, `whtStep4`, `whtStep8`), proving stage commutation, stage involutions, stage dot-product scaling, exact global involution (`wht16_involution`), inner-product preservation (`wht16_dot_preserve`), Parseval energy conservation (`wht16_parseval`), and injectivity (`wht16_injective`).

  - Part III (Cholesky/GPTQ and LOO Sherman-Morrison): proves 2D and 3D Cholesky error-diffusion cancellation (`cholesky_gptq_2d_exact`, `cholesky_gptq_2d_beats_naive`, `cholesky_gptq_3d_exact`) and the universal dimension-`n` LOO Sherman-Morrison residual identity (`loo_sherman_morrison_universal`).

- `check_axioms.lean`: 47 lines, standalone axiom audit printing axioms for all 45 public theorems without mutating the main Lean file.

- `markov_legendre_ball.py`: 1,287 lines, Python standard library (`int` and `fractions.Fraction` oracle), zero bare `assert` statements, zero hardcoded local paths (`BUCKMASTER_NSORBIT_DIR` optional env hook). Benchmarks naive 3-term interval recurrence against Markov MVT balls, sharp second-derivative bounds, Bernstein hulls, and Rump/Temple pencils through degree 100.

- `hadamard_cholesky_loo_r4.py`: 155 lines, Python standard library (`int` and `fractions.Fraction`, zero floats, zero bare `assert` statements). Verifies 16-point WHT involution and Parseval energy, 3x3 Cholesky/GPTQ loss reduction (`29/4x`), and exact `N = 6` LOO Ridge parity (`0` difference vs brute-force matrix inversions).

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and verified under Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o MarkovHadamardLoo.olean MarkovHadamardLoo.lean
LEAN_PATH=. leanchecker --fresh MarkovHadamardLoo
LEAN_PATH=. lean check_axioms.lean
```

All 45 public theorems passed `#print axioms`, depending only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

Python engines run across all three isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, byte-identical stdout, empty stderr):

- `hadamard_cholesky_loo_r4.py`: stdout SHA-256 `d1a04977bb60` (body SHA-256 `3c0b1fa8eb546783`, `HADAMARD_CHOLESKY_LOO_R4_PASS`).
- `markov_legendre_ball.py`: stdout SHA-256 `53aa2e5ff8eb` (`STATUS PASS`).
