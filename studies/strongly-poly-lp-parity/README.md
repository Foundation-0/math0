# Strongly-Polynomial LP (`D_+ D_- = I` / Sparse Farkas) & Constructive Rational `ParityGamesInPtime` Oracle — Pure-`Init` Lean 4.36.0 & Pure-$\mathbb{Q}$ Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` Std, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`) formalization and exact verification suite (`20/20` zero-axiom theorems, `20/20` adversarial R5 negative controls).

## Summary of Exact Formalizations & Witnesses

1. **Pillar 1 — Strongly-Polynomial LP (`D_+ D_- = I`) & Constructive Sparse Farkas (`8` zero-axiom Lean theorems):**
   - Exact rational equivalence & ring laws (`q_eqv_and_ring_laws_universal`), reciprocal diagonal scaling `D_+ D_- = I` (`reciprocal_scaling_product_eq_identity_universal`, `reciprocal_scaling_dot_invariance_universal`), row-scaling feasibility preservation (`row_scaling_preserves_feasibility_universal`), and column-scaling primal/objective invariance (`col_scaling_preserves_lp_and_obj_universal`).
   - Exact Farkas weak-duality dichotomy (`farkas_weak_duality_dichotomy_universal`), Farkas scaling invariance (`farkas_scaling_invariance_universal`), and universal 1-step & iterated Carathéodory conic pivot support reduction `|supp(y')| <= r + 1` (`caratheodory_conic_pivot_reduction_universal`), backed in Python by ill-conditioned $d \in \{2, 4, 8, 12, 16\}$ `ratBits` compression and RREF `rank(A)` verification.
2. **Pillar 2 — Constructive Rational `ParityGamesInPtime` Oracle (`8` zero-axiom Lean theorems):**
   - Base stopping rate $t = \frac{1}{8N}$ and contraction $7/8 \le 1 - s_i < 1$ (`parity_discount_contraction_bounds_universal`), value-radius positivity & monotonicity $R = 4(8N)^d$ (`parity_bigR_pos_and_monotone_universal`), `[0, 1/4] U [3/4, 1]` dichotomy gap $\ge 1/2$ (`parity_dichotomy_gap_universal`), $\ell_\infty$ Bellman contraction (`parity_bellman_contraction_universal`), unit-interval `point` bounds (`parity_point_unit_interval_universal`), and constructive local Bellman sign oracle equivalence (`parity_bellman_sign_oracle_equivalence_universal`).
   - Certified coupled 6-vertex mixed-priority fixed point (`parity_coupled_game_fixed_point_dichotomy`: $W_{\text{Even}} = [0, 1, 2] \ge 3/4$, $W_{\text{Odd}} = [3, 4, 5] \le 1/4$) and explicit Even/Odd winning progress measures (`parity_even_and_odd_progress_measures_certified`), plus ladder verification up to $N = 16$ (`0` middle-band values).
3. **Pillar 3 — Quotient-LP 1-Cochain Bridges & Quantitative Barrier Quarantines (`4` zero-axiom Lean theorems):**
   - Universal 1-cochain gauge-shift telescoping (`quotient_lp_cochain_gauge_telescoping_universal`) and `8x5` 1-cochain Farkas dual pruning `|supp| = 6 -> 5 -> 2 <= 4` (`quotient_lp_farkas_pruned_witness_certified`), paired with exact Python verification of the 32-state coupled 2-resource peeling tower (`sum_H = 124`, `0` duality gap) and parity-to-cochain round-trip nonnegativity.
   - Explicit Frank–Tardos galactic degree quarantine $D(d) = (d+1)^6 \in [64, 729, 4096, 15625]$ (`frank_tardos_galactic_degree_quarantine`) and 64-bit word crossover `bigR(16, 8) = 2^58 < 2^64 < 2^72 = bigR(16, 10)` (`73` bits, `parity_bigR_vs_universal_tree_crossover`).

## Reproducing All Checks

Requires Python 3.11+ (standard library only) and `leanprover/lean4:v4.36.0` (`lean` / `lake` / `leanchecker`) for live Lean kernel replay.

```bash
cd studies/strongly-poly-lp-parity

# 1. Live Lean 4.36.0 lake build + leanchecker --fresh + VerifyAxioms + exact oracle parity across 3x -I modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_strongly_poly_lp_parity.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_strongly_poly_lp_parity.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_strongly_poly_lp_parity.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_strongly_poly_lp_parity.py --check --json

# 2. Full unit, AST hygiene, and 20/20 R5 negative-control suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_strongly_poly_lp_parity.py --test
```
