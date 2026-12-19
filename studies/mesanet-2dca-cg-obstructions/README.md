# `MesaNet` Exact SPD/CG (`fla-org` Bug Witnesses), `2-DCA` Eckart-Young Rank Obstructions, & Algebraic/Precision Bridges — Pure-`Init` Lean 4.36.0 & Pure-$\mathbb{Q}$ Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`) formalization and exact verification suite (`20/20` zero-axiom theorems, `24/24` adversarial negative controls).

## Summary of Exact Formalizations & Witnesses

1. **`MesaNet` Exact SPD, Conjugate Gradient, & `fla-org` Bug Witnesses (`10` zero-axiom Lean theorems):**
   - Certifies outer-product PSD preservation (`mesanet_outer_product_psd_universal`), regularized SPD recurrence preservation (`mesanet_recurrence_preserves_spd_universal`), unique energy-minimizing solution (`mesanet_spd_unique_solution_and_energy_min_universal`), and spectral condition floor bound (`mesanet_kappa_spectral_floor_bound_universal`).
   - Proves exact Conjugate Gradient energy descent and full inductive Krylov orthogonality / $A$-conjugacy (`mesanet_cg_step_energy_descent_and_orthogonality_universal`, `mesanet_cg_krylov_inductive_orthogonality_universal`, `orthogonal_nonzero_dim_termination_universal`), verified in Python across $n \in \{2, 3, 4, 6, 8, 12, 16\}$.
   - Constructively proves all three `fla-org` bug witnesses in Lean (structural/witness theorems) paired with exact concrete rational numbers verified in the Python pure-$\mathbb{Q}$ oracle: `fixed-30` truncation residual floor and fast-4 vs slow-31 bimodal convergence (`fla_bug1_fixed_truncation_residual_floor_witness`; Python oracle verifies `16`-head mean steps `30 -> 59/8`), `BF16-store` SPD break & stagnation caught by exact $L D L^\top$ iff guard (`fla_bug2_bf16_spd_drift_and_cholesky_guard_witness`; Python oracle verifies exact `det = 1795/65536 -> -1/4096` and `93433/4096` stagnation), and singular $\Lambda = 0$ / universal screaming $b_\gamma = 399/400$ cap $\kappa \le 1601$ vs uncapped blowup (`fla_bug3_nocap_singular_and_screaming_bgamma_bound`; Python oracle verifies uncapped `kappa = 8001` at `t = 2000`).
2. **`2-DCA` Eckart-Young Rank Obstructions, `GRN`, & `Lemma C.1` (`6` zero-axiom Lean theorems):**
   - Proves exact rational Frobenius orthogonal invariance & Bessel inequality (`dca_orthogonal_frobenius_invariance_and_bessel_universal`), universal diagonal Eckart-Young lower bound (`dca_eckart_young_diagonal_lower_bound_universal`), rank collapse vs exact `rank <= r` regime on $H_4, H_{16}, V_4$ (`dca_eckart_young_rank_collapse_and_exact_regime`), universal `GRN` triangle-squared & tail-floor excess risk (`dca_grn_excess_risk_compensation_universal`; Python oracle checks `GRN-v3` `64/25 < 4`), universal iso-parameter `Lemma C.1` rank deficit (`dca_lemma_c1_iso_parameter_rank_bounds_universal`; Python oracle checks the `3` concrete `(d, r*, T')` regimes), and universal `k-DCA` stack length bound & `Proposition 4.4` bias-variance iff (`dca_theorem_4_3_and_prop_4_4_tradeoff_universal`; Python oracle checks `6x` stack compression across `T=24`).
3. **Algebraic & Precision Bridges (`4` zero-axiom Lean theorems):**
   - Proves universal `CUES` whitened Gram quadratic optimality and convex/ridge `ActGram-EF` SPD (`bridge_cues_cochain_whitened_gram_equivalence_universal`; Python oracle checks `2973/128` and `-481/40 < -83/20`), universal `HoloSphere` `S_fast` vs `MesaNet` collinear strict separation and universal non-Abelian `CayleySU2` commutator positivity (`bridge_holosphere_sfast_vs_mesanet_exact_separation`; Python oracle checks concrete `21/80` vs `38/43` and `249856/117649`), universal ULP precision-floor monotonicity + `U8U8` overflow safety $n \le 33025$ + universal `GF(p)` Freivalds detection (`bridge_bf16_fp32_precision_floor_and_freivalds_u8u8`; Python oracle checks concrete `1601/128` vs `1601/8388608` and `GF(2^61-1)` witness), and universal `Weft` left/right quaternion rollback + universal Banach/Al-Kāshī contraction (`bridge_weft_rollback_and_al_kashi_contraction`; Python oracle checks `1/625` / `1/390625` vs `A_2` CG residual spike `2 -> 6272/81 -> 0`).

## Reproducing All Checks

Requires Python 3.11+ (standard library only) and `leanprover/lean4:v4.36.0` (`lean` / `lake` / `leanchecker`) for live Lean kernel replay.

```bash
cd studies/mesanet-2dca-cg-obstructions

# 1. Static certificate + Lean package hygiene + negative control audit
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_mesanet_2dca.py --static-lean --check --json

# 2. Live Lean 4.36.0 lake build + leanchecker --fresh + VerifyAxioms across 3x -I modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_mesanet_2dca.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_mesanet_2dca.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_mesanet_2dca.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_mesanet_2dca.py --check --json

# 3. Full unit, AST hygiene, and negative-control suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_mesanet_2dca.py --test
```
