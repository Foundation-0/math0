# Pareto-Cheeger Cuts, Sharp p-Adic Discrepancy, Constructive Wiesner Magmas, Prime Bases, and Comb Variance

This study provides standalone Lean 4.37.1 proofs (`Init` only, 125 theorems) and an exact Python verifier built only on integers and rational fractions. It proves closed-form bounds and constructive witnesses across five discrete mathematics problems without external proof libraries, floating-point arithmetic, or compiler trust escapes.

## What is proved

| Pillar | Lean theorems (`ParetoCheegerPadicWiesnerCore.lean`) | Python verifier (`verify_pareto_cheeger_padic_wiesner.py`) |
| --- | --- | --- |
| **Pareto-Cheeger cut polytopes** | Infinite family `paretoGraph20s s` (`20s` vertices, `110s^2 - 10s` edges) has Cheeger constant `4s` (`pareto20s_isCheeger`) and a Pareto-maximal vector over any ordered abelian group with permanent `9/10` ratio (`pareto20s_isPareto`, `pareto20s_ratio_nine_tenths`); exact cut-count certificates for two 14-vertex graphs (`40` edges, ratio `48/49`; `55` edges, ratio `24/25`) | Exhaustive check of all nonempty cuts up to half the vertices on both 14-vertex graphs (`8,191` cuts each) and on `s = 1, 2, 3` (`n = 20, 40, 60`) confirming exact edge counts, tight covers, and Cheeger bounds |
| **Sharp p-adic discrepancy** | Universal two-sided bound `|U_t(y; l, k) - k * W(t, p)| <= t - W(t, p)` for all `p >= 2`, rational `t >= 0`, `y, l : Int`, and `k >= 1` (`padic_discrepancy_two_sided_sharp`), with exact upper attainment at `k = 1, l = y` and lower attainment at `k = p^(K+1) - 1, l = y + 1` plus exact `2x` (`t = 1`) and `6x` (`t = 1/3`) gains at `p = 2` | Exhaustive residue and window verification across 12 parameter pairs `(p, t)` confirming exact sharp bounds, upper and lower attainment, and strict improvement over `ceil(t)` |
| **Constructive Wiesner magmas** | Fiberwise pigeonhole bound (`hasMatching_le_sumMinRowFreq`), 2-step nilpotent medial magma commutativity, mediality, and row-overlap reduction (`nilpMagma_sumMinRowFreq_le`), explicit 7-case projective incidence bijection `pg2Match` with inverse `pg2MatchInv` for all finite fields `q >= 3` (`pg2Match_incident`, `pg2Match_left_inv`, `pg2Match_right_inv`), rank stratification algebra for all `q >= 3`, and computable `F_3` magmas at `n = 847` and `n = 538` | Exact bijection check on `PG(2, F_p)` for `p = 3, 5, 7`, exhaustive `729 x 729` degree and pair-overlap check at `n = 847` (`max_deg = 57`, `r <= 346 < 423`), affine subset at `n = 538` (`267 < 268`), and greedy subset at `n = 458` (`227 < 228`) |
| **Prime bases and harmonic tails** | Universal `3|P| <= |G|` bound for every finite group, abelian or nonabelian (`primeBasis_three_mul_card_le`), dihedral impossibility for every `D_m` with `m >= 1` (`primeBasis_dihedral_impossible`), constant-layer collapse, and universal `2m - 1` factorial-harmonic tail stabilization `S_n == S_(2m-1) (mod m^2)` for all `m >= 1` and `n >= 2m - 1` (`factHarmSqSum_tail_stabilize`, `factHarmSqSum_exists_iff_window`, `factHarmModStep_sound`) | Nonexistence checks across 18 finite groups (abelian and nonabelian), tail stabilization checks for all `m = 1..40`, and full finite-window search across all 692 primes below `5200` confirming `(p, n) = (5113, 9307)` as the sole hit |
| **Returning-spectrum comb ceiling** | Exact geometric-comb sums and cleared variance identity (`comb_variance_exact_identity`), dynamic-range ceiling (`comb_dynamic_range_ceiling`), cyclic telescoping inversion (`comb_cyclic_inversion`), universal comb variance maximality `S_1^2 sum B_k^2 <= S_2 (sum B_k)^2` (`returning_spectrum_universal_variance_ceiling`), rational `log 2` RMS bracket `< 19.931%`, and discrete Sobolev Cauchy-Schwarz floor (`energy_enstrophy_sobolev_floor`) | Exact rational checks on geometric combs at `N = 8, 12, 16, 24`, pure-rational alternating `atanh(1/3)` enclosure `693147/1000000 < log 2 < 693148/1000000`, and exact Sobolev product check |

## Scope and boundaries

All 125 theorems in `ParetoCheegerPadicWiesnerCore.lean` compile under standalone Lean 4.37.1 (`Init` only) with zero `sorry`, zero `native_decide`, zero custom axioms, and zero `maxHeartbeats` overrides. The finite-field Wiesner constructions `pg2Match`, `pickRayAlg`, `wiesnerMagmaF3` (`n = 847`), and `wiesnerMagmaF3_538` (`n = 538`) are computable functions without `Classical.choose`.

Two finite-table bridges are verified in Python rather than re-enumerated in the Lean kernel. Lean proves the nilpotent overlap reduction `nilpMagma_sumMinRowFreq_le`, the rank-stratification algebra for all `q >= 3`, and the numeric thresholds for `n = 847`, `538`, and `458`, while Python runs the exhaustive `729 x 729` (and subset) row-frequency overlap tables for `F_3`.

For the returning-spectrum bracket, `returning_spectrum_log2_rms_bracket` takes `log 2 <= 693148 / 1000000` as a hypothesis. The Python verifier proves that rational enclosure from an alternating `2 * atanh(1/3)` series in exact `Fraction` arithmetic.

## Files

| File | Purpose |
| --- | --- |
| `ParetoCheegerPadicWiesnerCore.lean` | 125 theorems in standalone Lean 4.37.1 `Init` (30 zero-axiom, 19 `[propext]`, 76 standard axioms only) |
| `check_axioms.lean` | Runs `#print axioms` on all 125 theorems in `ParetoCheegerPadicWiesnerCore` |
| `verify_pareto_cheeger_padic_wiesner.py` | Pure standard-library Python verifier using exact `int` and `Fraction` arithmetic (zero floats, zero bare `assert`s) |
| `SHA256SUMS.txt` | SHA-256 checksums for all four study files |

## Reproducing verification

```bash
# 1. Exact Python verifier in three strict modes (byte-identical output)
python3 -I -B verify_pareto_cheeger_padic_wiesner.py > out1.json
python3 -I -O -B verify_pareto_cheeger_padic_wiesner.py > out2.json
python3 -I -B -W error verify_pareto_cheeger_padic_wiesner.py > out3.json
diff -u out1.json out2.json && diff -u out1.json out3.json

# 2. Standalone Lean 4.37.1 compile, fresh kernel check, and axiom audit
lean -M 2048 -j 1 -DwarningAsError=true -o ParetoCheegerPadicWiesnerCore.olean ParetoCheegerPadicWiesnerCore.lean
LEAN_PATH=. leanchecker --fresh ParetoCheegerPadicWiesnerCore
LEAN_PATH=. lean -M 2048 -j 1 check_axioms.lean

# 3. File integrity check
sha256sum -c SHA256SUMS.txt
```
