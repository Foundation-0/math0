# Continuous-Kinetic Numerical Obstructions: Hurwitz Shells, Burgers ALE, and Phase Warps

Zero-import Lean 4.37.1 formalization (25 public theorems, 27 total with 2 private helpers) and a deterministic Python exact-rational verifier covering algebraic obstructions in kinetic integrators, moving-caustic coordinate charts, and endpoint-matched positional phase warps.

The Lean module uses prelude only (`Int` and `Nat` arithmetic) to separate verified one-step algebraic identities from dynamical failure modes: `SO(3)` Hurwitz `5^k` shell identity gaps, exponential denominator growth and RNS aliasing, Burgers characteristic condition numbers versus physical slope, area-preserving shear normal-CFL contraction, and phase-warp telescoping budget conservation.

## Contents

- `Q4KineticObstructions.lean`: 319 lines, 25 public theorems (27 total), zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Section 1 (Hurwitz `5^k` shells and RNS aliasing): proves Jacobi shell counts (`geomSum5_closed`, `r4Shell5_closed`, `r4Shell5_recurrence`), identity-gap separation (`even_shell_neighbor_sq`, `two_pow5_sub1_mod8_ne7`, `identity_gap_gt_min_sep`), and 5-adic non-square descent (`odd_pow5_not_square`).

  - Section 1 (cont.): proves Hurwitz prime-2 cancellation (`hurwitz_prime2_cancellation`), Cayley mod-5 pole (`cayley_pole_mod5`), exponential `5^T` denominator growth (`norm5_exp_growth`), and RNS aliasing thresholds (`rns_alias_62bit_witness`, `rns_alias_10e54_pool_witness`, `rns_alias_180bit_witness`).

  - Section 2 (Burgers ALE and `SDiff` shears): proves `cond(Phi') > max |u_x|` (`burgers_cond_gt_slope`, `burgers_t999_witness`), zero characteristic advection (`ale_zero_velocity_on_char`), shear normal contraction (`sdiff_shear_area_vs_normal_cfl`), `N^4` diffusive scaling (`quad_diffusive_penalty_n4`), and cubic-fold divisibility (`whitney_cubic_vs_quad_exponent`).

  - Section 3 (Endpoint-matched positional phase warps): proves discrete telescoping (`warp_telescoping`), exact near-boundary burst vs older-tail budget conservation (`warp_burst_tail_conservation`), and the pigeonhole tail-margin compression theorem (`warpSum_ge_mul`, `warp_tail_margin_compression`).

- `check_axioms.lean`: 27 lines, standalone axiom audit printing axioms for all 25 public theorems without modifying the main Lean file.

- `q4_kinetic_obstructions_r4.py`: 127 lines, Python standard library (`int` and `fractions.Fraction`, zero floats, zero bare `assert` statements) matching brute-force `r_4(5^k)` through `k = 4`, Hurwitz cancellation, RNS aliasing steps (`54`, `155`), Burgers `t = 999/1000`, and discrete warp conservation.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Scope limits

- Certifies algebraic obstruction bounds and one-step rational identities only; does not claim a zero-drift `SO(3)` shell-snap integrator or a YaRN long-context replacement, and does not modify existing repository files.

## Verification

Compiled and verified under Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o Q4KineticObstructions.olean Q4KineticObstructions.lean
LEAN_PATH=. leanchecker --fresh Q4KineticObstructions
LEAN_PATH=. lean check_axioms.lean
```

All 25 public theorems passed `#print axioms`: 5 depend on no axioms, and 20 depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Python engine run across all three isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, byte-identical stdout, empty stderr):

- `q4_kinetic_obstructions_r4.py`: stdout SHA-256 `3f404ff92bca` (body SHA-256 `cbf4daa89d1b4b14`, `Q4_KINETIC_OBSTRUCTIONS_R4_PASS`).
