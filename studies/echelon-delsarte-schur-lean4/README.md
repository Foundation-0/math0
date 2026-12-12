# Echelon Pure-`Init`, Delsarte LP Positivity, & Schur Certificates — Pure-`Init` Lean 4.36.0 & Pure-$\mathbb{Q}$ Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`) formalization and exact verification suite (`24/24` zero-axiom theorems, `28/28` adversarial negative controls).

## Summary of Exact Formalizations & Witnesses

1. **Exact Rational & $\mathbb{Q}(\sqrt{3})$ Certificates (`hexagonmath` `2611.00174v1` / `2611.00175v1`, `12` zero-axiom Lean theorems):**
   - Eighth-turn orthogonal symmetry and universal order-8 periodicity (`eighth_turn_r4_neg_id_and_r8_id`, `eighth_turn_preserves_inner_product_and_norm`), $\mathbb{Z}[\sqrt{3}]$ norm multiplicativity and universal Hagedorn polynomial factorizations with unique roots $y = 2 \pm \sqrt{3}$ (`zsqrt3_ring_norm_multiplicative_and_hagedorn_unit`, `hawking_page_hagedorn_single_letter_exact`), and `PT-13` Schur-complement elimination & scheme invariance (`pt13_schur_elimination_and_scheme_invariance`).
   - Certified Appendix G Table 4 Row 8 enclosure $I(0) \ge 19484529637/5604318720 > 3476/1000$ and hexagonal $A_2$ shell norms (`app_g_table4_row8_and_hex_shell_bounds`), universal counterterm cancellation uniqueness ($k = -c$) with $-\frac{4}{3}$ U-4 witness vs $O(1)$ omission obstruction (`cutoff_counterterm_four_thirds_exact_cancellation`, `cutoff_discrete_uv_sum_telescoping_and_omission_obstruction`), Delsarte LP cross-polytope $N \le 2d$, $E_8 \le 240$, and $S^3$ $s=17/21 \implies N \le 132 < 720$ (`delsarte_zonal_p2_psd_and_cross_polytope_bound`, `delsarte_e8_and_s3_v120_rational_certificates`), and $p \in \{7, 11\}$ Gauss-sum/Paley orthogonality + universal Kronecker orthogonality (`gauss_sum_legendre_orthogonality_p7_and_p11`, `paley_conference_orthogonality_p7_p11_and_kronecker`; concrete `12 * 16 = 192` width is verified in the Python oracle).
2. **Echelon Pure-`Init` Reconstruction (`9` zero-axiom Lean theorems):**
   - Universal `FastMuon.HeadTail` invariants (`echelon_headtail_tail_perp_universal`, `echelon_headtail_gram_split_universal`, `echelon_headtail_frob_tail_and_align_universal`) and `FastMuon.Cost` $O(slr)$ vs `NS-5` speedup bounds (`echelon_cost_ht_le_and_ns5_speedup_universal`).
   - Exact fraction-free Bareiss & row-echelon elimination over $\mathbb{Z}$ (`echelon_row_swap_preserves_solutions_and_det`, `echelon_row_scale_preserves_solutions_and_det`, `echelon_row_elim_and_bareiss_condensation_exact`, `echelon_bareiss_op_count_mnr_bound`, `echelon_rank_deficiency_and_adjugate_singularity`).
3. **Historical-Corpus Interposition (Al-Samaw'al & Al-Kāshī, `3` zero-axiom Lean theorems):**
   - Al-Samaw'al polynomial table homomorphism & Ruffini synthetic division (`samawal_poly_table_algebra_and_ruffini_division`), Al-Kāshī Horner table & cubic polish contraction (`kashi_horner_table_and_cubic_polish_contraction`), and pyramidal sum-of-squares + upper-triangular back-substitution uniqueness (`samawal_pyramidal_sum_and_triangular_backsub_unique`).

## Reproducing All Checks

Requires Python 3.11+ (standard library only) and `leanprover/lean4:v4.36.0` (`lean` / `lake` / `leanchecker`) for live Lean kernel replay.

```bash
cd studies/echelon-delsarte-schur-lean4

# 1. Static certificate + Lean package hygiene + negative control audit
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_echelon_delsarte_schur.py --static-lean --check --json

# 2. Live Lean 4.36.0 lake build + leanchecker --fresh + VerifyAxioms across 3x -I modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_echelon_delsarte_schur.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_echelon_delsarte_schur.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_echelon_delsarte_schur.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_echelon_delsarte_schur.py --check --json

# 3. Full unit, AST hygiene, and negative-control suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_echelon_delsarte_schur.py --test
```
