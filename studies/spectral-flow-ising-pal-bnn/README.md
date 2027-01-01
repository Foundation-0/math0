# Spectral Flow Taylor Collapse, Order-2 Pooling Obstructions, Hull-Dobell Bilinear Rank, and 3D Ising Folded Lee-Yang Laws

This standalone study formalizes four groups of exact algebraic, combinatorial, and rational theorems in pure-`Init` Lean 4.37.1 alongside an exact zero-float Python verifier. Every result is checked with exact integers and `fractions.Fraction`, with zero floating-point arithmetic and zero Mathlib imports.

## Contents

- `SpectralFlowIsingPalBnnCore.lean`: 143 public `import Init` Lean 4.37.1 theorems (3,517 lines; zero Mathlib, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero `set_option` overrides).

- `check_axioms.lean`: `#print axioms` check across all 143 public theorems (47 zero-axiom, 10 `[propext]`, 7 `[propext, Classical.choice]`, 79 `[propext, Classical.choice, Quot.sound]`, zero custom or compiler axioms).

- `verify_spectral_flow_ising_pal_bnn.py`: self-contained standard-library Python verifier using exact integers and `fractions.Fraction` across 12 checks (982 lines; zero floats, zero bare `assert` statements).

- `SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with empty stderr, byte-identical stdout SHA-256 `9b235d8bc5dfcc733f06cd6766de2c2dd318ed55afecd3acde8c1b447c06add7`, and payload SHA-256 `a94df71bb3212fa3d8c4df0e2fd4c8a301ab90b32a6027c9bbfb62c894cccb63`:

```bash
python3 -I -B verify_spectral_flow_ising_pal_bnn.py > out_ib.json
python3 -I -O -B verify_spectral_flow_ising_pal_bnn.py > out_iob.json
python3 -I -B -W error verify_spectral_flow_ising_pal_bnn.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `SpectralFlowIsingPalBnnCore.lean` with warnings treated as errors, run the fresh kernel checker, verify all axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/SpectralFlowIsingPalBnnCore.olean" SpectralFlowIsingPalBnnCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh SpectralFlowIsingPalBnnCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 check_axioms.lean
rm -f "$TMPD/SpectralFlowIsingPalBnnCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Pillar | Exact theorems and witnesses proved |
|---|---|
| Pure-`Init` algebraic and arithmetic foundations (43 theorems) | Commutative ring laws (`CR`), exact rationals (`Q`) and Gaussian rationals (`QC`), canonical binomial coefficients and linear-time Pascal-row equivalence (`pascalRow_getD_eq_binom`), and exact integer summation algebra (`sumInt`). |
| Pillar 1: Spectral flow Taylor collapse, exterior-wake reflection, Todd-Bernoulli Nyquist cancellation, and PSCI bounds (57 theorems) | Proves exact `m = 0` cone `|d| < s` (`zeroPair_m0_pos_of_cone`), exact `m = 1` sum-of-squares cone `2 d^2 <= s^2` and blind-band witness `T_1(1/2; 2/5, 1/2) = -138750 / 474721 < 0`, universal all-`m` on-line telescoping `w * S_m = 2 s^(m+1) Im((s + i w)^(m+1))`, and universal on-line negativity for every `m >= 2` (`taylor_online_collapse_all_m_ge_2`, proving safe cone radius `c_m = 0` for all `m >= 2`), plus Eulerian B-spline `L^2` norms (`1, 2/3, 11/20`) and single-zero Rayleigh decay bounds. Proves universal exterior-wake reflection (`truncConv f N n = -smallWakeSum f N n`), `-2` on every semiprime `p * q > N` and `-1` on every prime square `p^2 > N`, exact rational-circle Todd-Bernoulli identity and Nyquist phase cancellation, Bernoulli `B_0^+..B_8^+`, PSCI rational bound `phi^2 / e < 82468071 / 85625000 < 1`, universal Method 2 weight-agnosticism (`method2_weight_agnostic_iff_prime`), and `gamma = 2` prime breakdown (`B_2 = -1/12, -1/18`). |
| Pillar 2: Order-2 additive pooling Bayes-error obstruction and Hull-Dobell `SPREAD` rank lift (24 theorems) | Constructs an 8x2 Thue-Morse aligned-vs-sheared grid pair with identical 2D spatial moments for all `a <= 2` and all `b >= 0` plus identical radial multisets, proving exact `1/2` Bayes error for any downstream classifier (`quotient_fiber_bayes_error_half`) while 2-hop vertical adjacency separates them (`0` vs `8` boundaries, `+8` vs `-8` correlation). Proves universal rank-1 outer-product and 25%-column collapse for `0xaaaa` `COLUMNS` masking (`columnsMask_outer_product`, `columnsMask_covers_exact_quarter`), universal 2-adic Hull-Dobell full period for all `2^k` (`hullDobell_full_period_pow2`) and 100% column coverage for `k >= 2` (`128 / 128` columns and `128 / 128` rows at `H = 128`), exact `d = 32` `SPREAD` rank `25` via `GF(2)` inverse plus 2-adic descent (`sub25_injective_over_int`) and a 7-dimensional integer nullspace (`spreadMask32_exact_nullspace_dim7`), and exact parameter and bit-budget accounting (`255,968,000` parameters, `99.52%` weight share). |
| Pillar 3: 3D Ising folded Lee-Yang (`Pal_n`) positive laws (11 theorems) | Certifies 1D/2D/3D/Bethe-`T_6` degree `(d - 1) * n`, universal constant term `C(2n - 1, n - 1)`, leading hard-core independent-set cumulants (`1D: [1, 3, 10, 35]`, `2D: [1, 5, 31, 209]`, `3D: [1, 7, 64, 651]`, `T_6: [1, 7, 64, 663]`), and `(1 - y)^n * Pal_n = C_n` (`n = 1..3`). Proves the universal girth-4 lock `Pal^{Z^3} == Pal^{T_6} (mod y^8)` (`bethe_T6_girth4_lock_all_n`), the universal plaquette defect `-12 * C(2n, n + 4) * y^8` at `k = 8` (`cubic_plaquette_defect_k8_all_n`, verified on `n = 4, 5, 6` and in Python across all 294 `k <= 8` entries of `n = 1..34`), exact closed forms for `k = 0..3`, ordinary positivity and log-concavity on `Pal_1..Pal_6`, non-real-rootedness of `Pal_1(y) = 1 + y + y^2`, and strict ultra-log-concavity (ULC) failure for every `n >= 1` at exact ratio `(2n - 1) / (2n + 2) < 1` (`ulc_fails_strictly_all_n`). |
| Pillar 4: 3D Ising exact counterexamples to arXiv:2612.31314v1 (8 theorems) | Proves universal `(7 / 2)^V` Kummer-trace blowup (`kummer_blowup_universal`) with concrete stabilizing-torus milestones (`L = 3, 5, 7` exceeding `10^14`, `10^68`, `10^186`), universal Same-Cube Paradox scaling gaps (`same_cube_paradox_universal`, `same_cube_paradox_M_fold_worse`), soundness of GCD-reduced rational summation (`thm82SumAux_sound`), exact rational falsification of boxed Theorem 8.2 (`y_hat_n^(n+2) > 1` on all 5 evaluable rows `n = 1..5`, `n^2 in {1, 4, 9, 16, 25}`), and glacial Theorem 8.1 bounds (`N = 1..4` in Lean, `N = 34` in Python). |

## Scope and Limits

The Lean theorems and Python verifier certify the universal algebraic identities, finite-order witnesses, rank bounds, and counterexamples listed above.

In `verify_spectral_flow_ising_pal_bnn.py`, rows `n = 1..4` match independent finite-shell box enumeration and all 294 entries with `k <= 8` match the Bethe-`T_6` girth-4 closed form; rows `n >= 5` at `k >= 9` use the published `b_nk_n1_to_34.csv` table.
