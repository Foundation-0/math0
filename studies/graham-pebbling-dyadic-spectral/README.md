# Graham Pebbling Dyadic Impossibility, Record-Compact Counterexamples, q-Pochhammer Contraction, Cyclotomic Blindness, and Comb-Scan Statistics

This study provides 277 standalone Lean 4.37.1 theorems (`Init` only) and an exact Python verifier. It formalizes sharp Graham pebbling counterexamples, q-Pochhammer branching bounds, cyclotomic moment blindness with a Newton majorant, and comb-scan order statistics.

## What is proved

| Pillar | Lean theorems (`GrahamPebblingDyadicSpectralCore.lean`) | Independent Python verifier (`verify_graham_pebbling_dyadic_spectral.py`) |
| --- | --- | --- |
| **1. Dyadic impossibility and Graham counterexamples** | `dyadic_partition_impossibility`, `arms_le_15_cannot_beat_4b` (`m <= 15` forces `|M| <= 4b`), `FactorSystem.refutes_graham`, `graham_disproof_D67_N69731` (2,096 masks, `D = 67`, `N = 69,731`), `graham_disproof_D53_N7412` (268 algebraic masks, `D = 53`, `N = 7,412`), `m16_mask_lower_bound_and_D53_optimality` (locks `D = 53` minimal for `m = 16, b = 8`) | Exhaustively checks all 65,535 active subsets against the 268 masks, verifies the 33-cell symmetric matrix `M16`, confirms `N = 7,412` is over `7.87 * 10^10` times smaller than the `D = 199, N = 583,573,301,090,804` construction, and verifies the 266-mask lower bound |
| **2. q-Pochhammer DAG contraction and automatic words** | `affine_lyapunov_wall` (no affine potential exists when `alpha <= 1 + rmax`), `affine_lyapunov_lower_bound`, `budnitz_optimal_affine_7_5` (`7/5 < 2` optimal at `alpha = 4, rmax = 1/2`), `qPoch_dag_bound`, `qPoch_chain_exact_attainment`, `alpha_one_chain_exponential_growth`, `thueMorse_superlinear_5_over_4` (`(n+1)^(5/4)`), `rudinShapiro_superlinear_8_over_5` (`(n+1)^(8/5)`) | Verifies affine optimality at `7/5`, checks exact q-Pochhammer chain attainment across four depths, tests a branching diamond graph at `alpha = 5/4`, and checks Thue-Morse (up to `32,768` ideals) and Rudin-Shapiro (`289` strata at `k = 2`) constructions |
| **3. Cyclotomic moment blindness and Newton majorant** | `cr_binomial_expansion`, `cyclotomic_star_blindness` (`Delta b_n = 0` for `n < N` over any commutative ring), `cyclotomic_star_first_nonzero` (`Delta b_N = N * eta^N`), `gaussian_int_N4_cyclotomic_witness` (unconditional `N = 4` witness in `Z[i]`), `newton_majorant_coeff_bound`, `newton_majorant_poly_bound`, `newton_majorant_beats_stone_M12` (`> 10,000x` tighter at `M = 12, B = 1, R = 2, eps = 1/1000`) | Verifies cyclotomic cancellation across 7 star orders, checks the `N = 4` Gaussian-integer witness (`109/225` Hilbert-Schmidt norm), and confirms the exact ratio against Stone's bound is at least `28,628` at `M = 12` |
| **4. Comb-scan order statistics, skew, and truncation** | `comb_3sol_same_wave_sum` (`2 * sameWaveSum3 N = N * (3N + 1)` for all `N`), `comb_3sol_shrink_and_N8_exact` (`25/32` shrinkage, `793/16` same-wave expectation, `1623271/65536` reversed pairs at `N = 8, T = 2048`), `sm_skew_partition_and_asymmetry` (exact partition and directional asymmetry over any commutative ring plus `81/65536`), `memorylessness_truncation_bias_identity`, `hanke_sec3_truncation_coefficient_894` | Recomputes the exact 3-solution wave sum (`100` at `N = 8`), verifies the `25/32`, `793/16`, `1623271/65536`, and `81/65536` fractions, and checks the `894` cutoff coefficient |

## Scope and boundaries

The diameter optimality theorem `m16_mask_lower_bound_and_D53_optimality` applies to `m = 16, b = 8` factor systems built from `M16`. It does not rule out smaller Graham counterexamples from unrelated graph families or other incidence matrices.

The `qPoch_dag_bound` theorem bounds finite-depth branching hazard graphs under explicit contraction hypotheses (`alpha > 0`, depth `K`). It does not claim a proof of the general Erdos-Ulam problem or unbounded infinite-depth convergence without contraction.

The Newton majorant theorems bound formal power-series coefficients and truncated polynomials using exact rational recursion. They do not formalize complex analytic root-finding perturbation bounds or floating-point rounding models.

The comb-scan and memorylessness theorems prove exact discrete sums and commutative-ring identities from the stated probability equations. No hardware execution or GPU timing measurement is included in this study.

## Files

| File | Purpose |
| --- | --- |
| `GrahamPebblingDyadicSpectralCore.lean` | 277 public theorems using Lean 4.37.1 `Init` only (zero `sorry`, zero custom axioms, zero `native_decide`) |
| `check_axioms.lean` | Prints `#print axioms` for all 277 public theorems (38 zero-axiom, 239 standard axioms `propext`, `Classical.choice`, `Quot.sound` only) |
| `verify_graham_pebbling_dyadic_spectral.py` | Independent standard-library Python verifier using exact `int` and `fractions.Fraction` (zero floats, zero bare `assert`s) |
| `SHA256SUMS.txt` | SHA-256 checksums for the four study files |

## Reproducing verification

```bash
# 1. Exact Python verifier in three strict isolated modes (byte-identical stdout, empty stderr)
python3 -I -B verify_graham_pebbling_dyadic_spectral.py > out1.txt
python3 -I -O -B verify_graham_pebbling_dyadic_spectral.py > out2.txt
python3 -I -B -W error verify_graham_pebbling_dyadic_spectral.py > out3.txt
diff -u out1.txt out2.txt && diff -u out1.txt out3.txt

# 2. Standalone Lean 4.37.1 compile, fresh kernel check, and full axiom audit
lean -M 2048 -j 1 -DwarningAsError=true -o GrahamPebblingDyadicSpectralCore.olean GrahamPebblingDyadicSpectralCore.lean
LEAN_PATH=. leanchecker --fresh GrahamPebblingDyadicSpectralCore
LEAN_PATH=. lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f GrahamPebblingDyadicSpectralCore.olean

# 3. File integrity check
sha256sum -c SHA256SUMS.txt
```
