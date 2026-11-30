# `MesaNet` Exact SPD/CG (`fla-org` Bug Witnesses), `2-DCA` Eckart-Young Rank Obstructions, & Algebraic/Precision Bridges — Pure-`Init` Lean 4.36.0 & Pure-$\mathbb{Q}$ Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`) formalization and exact verification suite (`20/20` zero-axiom theorems, `24/24` adversarial negative controls).

## Summary of Exact Formalizations & Witnesses

1. **`MesaNet` Exact SPD, Conjugate Gradient, & `fla-org` Bug Witnesses (`10` zero-axiom Lean theorems):**
   - Certifies outer-product PSD preservation (`mesanet_outer_product_psd_universal`), regularized SPD recurrence preservation (`mesanet_recurrence_preserves_spd_universal`), unique energy-minimizing solution (`mesanet_spd_unique_solution_and_energy_min_universal`), and spectral condition floor bound (`mesanet_kappa_spectral_floor_bound_universal`).
   - Proves exact Conjugate Gradient energy descent and full inductive Krylov orthogonality / $A$-conjugacy (`mesanet_cg_step_energy_descent_and_orthogonality_universal`, `mesanet_cg_krylov_inductive_orthogonality_universal`, `orthogonal_nonzero_dim_termination_universal`), verified in Python across $n \in \{2, 3, 4, 6, 8, 12, 16\}$.
   - Constructively proves all three `fla-org` bug witnesses: `fixed-30` truncation residual floor (`fla_bug1_fixed_truncation_residual_floor_witness`, plus `16`-head bimodal adaptive stopping reducing mean steps `30 -> 59/8`), `BF16-store` SPD break (`det = 1795/65536 -> -1/4096`) and stagnation caught by exact $L D L^\top$ guard (`fla_bug2_bf16_spd_drift_and_cholesky_guard_witness`), and singular $\Lambda = 0$ / screaming $b_\gamma = 399/400$ cap $\kappa \le 1601$ vs uncapped $\kappa = 8001$ (`fla_bug3_nocap_singular_and_screaming_bgamma_bound`).
2. **`2-DCA` Eckart-Young Rank Obstructions, `GRN`, & `Lemma C.1` (`6` zero-axiom Lean theorems):**
   - Proves exact rational Frobenius orthogonal invariance & Bessel inequality (`dca_orthogonal_frobenius_invariance_and_bessel_universal`), universal diagonal Eckart-Young lower bound (`dca_eckart_young_diagonal_lower_bound_universal`), rank collapse vs exact `rank <= r` regime on $H_4, H_{16}, V_4$ (`dca_eckart_young_rank_collapse_and_exact_regime`), `GRN` excess-risk compensation (`dca_grn_excess_risk_compensation_universal`), iso-parameter `Lemma C.1` rank bounds (`dca_lemma_c1_iso_parameter_rank_bounds_universal`), and `Theorem 4.3` / `Proposition 4.4` tradeoff with `2-DCA` `6x` stack compression (`dca_theorem_4_3_and_prop_4_4_tradeoff_universal`).
3. **Algebraic & Precision Bridges (`4` zero-axiom Lean theorems):**
   - Proves `CUES` whitened Gram / 1-cochain `ActGram-EF` SPD equivalence (`bridge_cues_cochain_whitened_gram_equivalence_universal`), `HoloSphere` `S_fast` vs `MesaNet` collinear separation (`21/80` vs `38/43`) and non-Abelian `CayleySU2` commutator witness (`bridge_holosphere_sfast_vs_mesanet_exact_separation`), `BF16` vs `FP32` precision floor separation + `U8U8` safe limit $n \le 33025$ + `GF(2^61-1)` Freivalds detection (`bridge_bf16_fp32_precision_floor_and_freivalds_u8u8`), and `Weft` zero-drift spinor rollback + `Al-Kāshī` $1/625$ contraction vs CG transient residual spike separation (`bridge_weft_rollback_and_al_kashi_contraction`).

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
