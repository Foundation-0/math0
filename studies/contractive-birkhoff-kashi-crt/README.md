# Contractive Birkhoff Polytope (`cmHC`), Krasnosel'skii-Mann `eta = 3/8`, Al-Kāshī `1/625` Contraction, & `OS2-Xe` Coprime INT8 CRT vs BF16 ABFT — Pure-`Init` Lean 4.36.0 & Pure-$\mathbb{Q}$ Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`) formalization and exact verification suite (`20/20` zero-axiom theorems, `24/24` adversarial negative controls).

## Summary of Exact Formalizations & Witnesses

1. **`cmHC` Sinkhorn-Free Birkhoff Polytope & `1^perp` Contraction (`5` zero-axiom Lean theorems):**
   - Certifies universal $\ell_\infty$ non-expansiveness (`birkhoff_linf_nonexpansive`) and $\ell_1$ mass conservation & non-expansiveness (`birkhoff_l1_conservation_and_nonexpansive`) for all doubly-stochastic matrices.
   - Proves exact doubly-stochastic preservation (`cmhc_barycenter_mixture_doubly_stochastic`), zero-mean subspace contraction `||P_gamma x_perp||_inf <= gamma ||x_perp||_inf` with constant invariance (`cmhc_zero_mean_subspace_exact_contraction`), and multi-step geometric decay (`cmhc_multi_step_geometric_decay`) on $P_\gamma = \gamma P + (1-\gamma)\frac{1}{n}J$ with $\gamma = 97/100$ (`97^4 < 100^4`), contrasted in Python against unnormalized `Amax = 3000` 4-step blowup (`81000000000000`).
2. **Krasnosel'skii-Mann `eta = 3/8`, Quantized-Loop Error Amplification, & Al-Kāshī `1/625` Contraction (`8` zero-axiom Lean theorems):**
   - Proves universal `KM` contractive step bounds (`km_contractive_step_bound`), exact `eta = 3/8` contraction spectrum (`km_eta_3_8_contraction_spectrum`: `[-1, 1]` non-expansive, `[-1, 0] <= 5/8`, `-1 -> 1/4`), and quantized-loop `K=1` (`3/640 < 1/100`) vs `K=2` breach (`237/20480 > 1/100` uncanonicalized `rho = 47/32`) vs canonicalized safety (`33/4096 < 1/100` at `rho = 23/32`, `km_quantized_loop_error_amplification`).
   - Proves Al-Kāshī's (`1427`, *Risāla al-Watar wa-l-Jayb*, `ISMI /text/130763`) cubic Banach contraction (`kashi_cubic_banach_contraction_pure`), exact `1/625` contraction on `[0, 1/50]` (`kashi_sin1_contraction_factor_625_pure`), `625^k` decay for any integer error sequence that meets the one-step `1/625` bound (`kashi_sin1_iterated_625_decay`, `625^4 = 152,587,890,625`, with a non-constant witness sequence that attains the bound at `k = 4`), combined `cmHC` / `KM_{3/8}` / `1/625` bounds stated as one conjunction (`kashi_cmhc_km_unified_isomorphism`: `791/800 < 1` for `KM_{3/8}` on `cmHC`, and `391/625 < 1` for `KM_{3/8}` on any map of slope at most `1/625` on a scaled integer grid, witnessed by `g = id` at scale `625`), and the rationalized chord cancellation bit-loss wall (`kashi_cancellation_chord_wall_pure`).
   - The Al-Kāshī iterates and the sexagesimal digits `[1, 2, 49, 43, 11, 14]` are computed in Python (`4` pure-`int_isqrt` interval iterations). Lean does not construct the real-valued iterates; it proves the per-step and `k`-step bounds above.
3. **`OS2-Xe` Coprime INT8 CRT, RRNS Fault Detection, & `GF(2^61 - 1)` Freivalds (`7` zero-axiom Lean theorems):**
   - Proves universal 2-modulus Bézout CRT ring isomorphism (`crt2_general_bijection_and_hom`) plus full bijection and `+`/`*` ring homomorphisms for `{251, 253, 255}` (`M3 = 16,193,265`, `os2_crt3_251_253_255_bijection_and_hom`), `{251, 253, 255, 256}` (`M4 = 4,145,475,840`, `os2_crt4_251_253_255_256_bijection_and_hom`), and `{127, 128, 255}` (`M_alt = 4,145,280`, `os2_alt_127_128_255_bijection_and_hom`).
   - Proves `64x64` INT8 GEMM exact dot-product representation vs `VPMADDUBSW` `int16` saturation (`-65280 < -32768`, `os2_crt_int8_dot_exact_and_no_vpmaddubsw_sat`), exact single-channel RRNS parity detection on both unsigned `[0, M3)` and centered-signed `[-8096632, 8096632]` (`os2_rrns_251_253_255_256_fault_detection`), and `GF(2^61 - 1)` Freivalds row-wise completeness + Bézout discrepancy uniqueness (`os2_freivalds_gf2p61_clean_complete`).
   - Independently certifies `32,768/32,768` exact INT8 GEMM entries (`0` mismatches) and compares pure-integer IEEE-754 BF16 ABFT (`0/16` clean false positives under calibrated `tau = 13/123`, `557/1200` random faults caught, `0/200` ULP-masked checksum collisions caught) against `OS2-Xe` RRNS `{251, 253, 255, 256}` + `GF(2^61 - 1)` Freivalds (`1200/1200` random + `200/200` ULP-masked caught).

## Reproducing All Checks

Requires Python 3.11+ (standard library only) and `leanprover/lean4:v4.36.0` (`lean` / `lake` / `leanchecker`) for live Lean kernel replay.

```bash
cd studies/contractive-birkhoff-kashi-crt

# 1. Static certificate + Lean package hygiene + negative control audit
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_contractive_birkhoff_crt.py --static-lean --check

# 2. Live Lean 4.36.0 lake build + leanchecker --fresh + VerifyAxioms across 3x -I modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_contractive_birkhoff_crt.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_contractive_birkhoff_crt.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_contractive_birkhoff_crt.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_contractive_birkhoff_crt.py --check --json

# 3. Full unit, AST hygiene, and negative-control suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_contractive_birkhoff_crt.py --test
```
