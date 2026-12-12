# Coxeter $H_4$ 600-Cell (`V120` / `V720`), 64B Hardware Packing, Two-Sided Quaternion RoPE-Hopf, `ANNA` vs `EpiJEPA`, & Heritage Bridge — Pure-`Init` Lean 4.36.0 & Pure-$\mathbb{Q}$ Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction` / `math.isqrt`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` Std, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`) formalization and exact verification suite (`24/24` zero-axiom theorems, `30/30` adversarial R5 negative controls).

## Summary of Exact Formalizations & Witnesses

1. **Coxeter $H_4$ 600-Cell `V120` Covering vs Packing & `V720` Dual Refinement (`7` zero-axiom Lean theorems):**
   - Formalizes exact $\mathbb{Z}[\phi]$ ring arithmetic (`zphi_ring_laws_and_golden_identity`), constructs all `120` vertices of the 600-cell $V_{120}$ (`8 + 16 + 96` strata, `v120_cardinality_strata_and_unit_norm`), proves full `14,400`-pair binary icosahedral $2I$ group closure (`v120_binary_icosahedral_2I_closure_and_generators`), and certifies universal degree-`12` nearest-neighbor packing at $\cos 36^\circ = \phi/2$ (`18 deg` half-angle, `v120_nearest_neighbor_packing_cos36_and_half_angle_18`).
   - Explicitly constructs all `600` regular tetrahedral cells and `600` distinct dual centers $V_{600}$, proving the exact global covering equality $\cos^2(\theta_{\text{cov}}(V_{120})) = \frac{2+3\phi}{8} = \frac{\phi^4}{8}$ (`v120_tetrahedral_cell_and_circumcenter_covering_radius`) and the universal covering-vs-packing strict gap $\ge (2-\phi)\|u\|^2\|v\|^2 > 0$ over all $u \in V_{600}$, $v \in V_{120}$, nonzero integer scalings $k$, and rational thresholds $p/q \ge 8568/10000$ (`v120_covering_strictly_exceeds_packing_obstruction`; concrete $(\frac{8567}{10000}, \frac{8568}{10000})$ / `22.2388 deg` / $> 23\%$ chord ratio brackets are checked in the exact Python oracle).
   - Explicitly constructs the disjoint union $V_{720} = V_{120} \cup V_{600}$ (`720` points) and constructive Voronoi corner $q_* \in \mathbb{Z}[\phi,\sqrt{2}]^4$ tight on `1` $V_{120}$ + `5` $V_{600}$ points (`6` hits) with $\frac{9423}{10000} < \frac{1}{\|q_*\|^2} < \frac{9424}{10000}$ (`13.8923 deg`) while Machin+Taylor bounds prove $\cos^2(13.6^\circ) > \frac{9447}{10000}$ (`v720_dual_union_covering_refinement_and_1389_corner_witness`).
2. **Hardware 64B Cache-Line Alignment & `30x` LUT Register Bounds (`4` zero-axiom Lean theorems):**
   - Proves universal `C4` Table 1 `66 B` cache-line misalignment (`(∃ m, 66*k = 64*m) <-> (∃ t, k = 32*t)` and every starting `offset` crosses to a strictly later `64 B` cache line `q1 < q2` for any payload `> 64 B`, `c4_table1_66b_cacheline_misalignment_obstruction`) vs universal single-cache-line `V720` `64 B` alignment (`q2 = q ∧ r2 = 63`), universal codebook bit-packing capacity (`codebookSize <= 2^idxBits`), and exact `4x` KV-cache VRAM scaling over arbitrary `(layers, kvHeads, seqLen)` (`v720_uint16_64b_exact_cacheline_alignment_and_vram_4x`, `c4_v720_codebook_bit_packing_injective_and_bounds`; concrete `528`-bit/`512`-bit and 8B/3B 32k KV-cache figures are verified in the Python oracle).
   - Proves universal warp-tiling LUT register upper/lower bounds, spill-vs-fit separation across arbitrary `(axes, width, cap, k)`, and strict register-pressure reduction (`lut60_axis_major_spill_vs_token_transposed_30x_register_bound`; concrete `60 -> 2` / `30x` SKU numbers are verified in the Python oracle).
3. **Two-Sided Quaternion RoPE, Hopf `2*beta` Doubling, & `0-bpw` `k_bias` (`6` zero-axiom Lean theorems):**
   - Proves exact two-sided rotor composition `pL * q * pR`, $SO(4)$ isometry (`quaternion_rope_two_sided_exact_identity`, `quaternion_rope_basis_action_and_isometry`), Hopf fibration $S^3 \to S^2$ unit-sphere identity (`hopf_fibration_s3_to_s2_sphere_identity`), left $S^1$-fiber invariance and right `2*beta` azimuth doubling (`hopf_left_fiber_invariance_and_right_2beta_doubling`), linear `0-bpw` `k_bias` separation with universal quantizer residual invariance (`rope_linear_kbias_separation_and_zero_bpw_residual`), and Query-Key adjoint invariance (`rope_adjoint_query_key_inner_product_invariance`).
4. **`ANNA` Rank-1 Antipodal Collapse vs `EpiJEPA` Gram-Det & Heritage Bridge (`7` zero-axiom Lean theorems):**
   - Proves the spherical chordal Dirichlet identity (`anna_spherical_chordal_dirichlet_identity`) and constructs an explicit 4-row Rank-1 antipodal collapse witness (`L_ANNA = 0`, `offset_share = 0`, all `2x2` minors zero, `anna_rank1_antipodal_collapse_zero_dirichlet_witness`), contrasted against `EpiJEPA` exact Gram-determinant strict separation `1 + n*eta < (1 + eta)^n` (`epijepa_gram_det_rank1_vs_orthogonal_exact_inequality`, `epijepa_gram_det_4x4_antipodal_witness_separation`).
   - Proves exact heritage bridges: Girih decagonal strapwork ring $\frac{1}{2}\mathbb{Z}[\phi]$ Chebyshev closure & $V_{120}$ bridge (`heritage_girih_half_zphi_closure_and_v120_bridge`), Jamshid al-Kashi (`1427 CE`) rationalized chord doubling & cubic contraction `1/225` and `1/625` (`heritage_kashi_rational_chord_and_cubic_contraction`), and Nasir al-Din al-Tusi (`1261 CE`) couple rectilinear trajectory & isoclinic $SU(2)_L \times SU(2)_R$ bridge (`heritage_tusi_couple_sum_difference_and_isoclinic_bridge`).

## Reproducing All Checks

Requires Python 3.11+ (standard library only) and `leanprover/lean4:v4.36.0` (`lean` / `lake` / `leanchecker`) for live Lean kernel replay.

```bash
cd studies/coxeter-h4-600cell-rope-epijepa

# 1. Live Lean 4.36.0 lake build + leanchecker --fresh + VerifyAxioms + exact oracle parity across 3x -I modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_coxeter_600cell.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_coxeter_600cell.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_coxeter_600cell.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_coxeter_600cell.py --check --json

# 2. Full unit, AST hygiene, and 30/30 R5 negative-control suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_coxeter_600cell.py --test
PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_coxeter_600cell.py
```
