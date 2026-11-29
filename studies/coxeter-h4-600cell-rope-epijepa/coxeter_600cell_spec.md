# Specification: Pure-`Init` Zero-Axiom Lean `4.36.0` Exact Proofs — Coxeter $H_4$ 600-Cell / `V720` / 64B / RoPE-Hopf + `ANNA` vs `EpiJEPA` + Heritage Bridge

- **Study:** `studies/coxeter-h4-600cell-rope-epijepa/` (Coxeter $H_4$ 600-Cell / `V720` / 64B / Two-Sided Quaternion RoPE-Hopf + `ANNA` vs `EpiJEPA` + Girih / Al-Kashi / Al-Tusi Heritage Bridge)
- **Execution Mode:** Strictly CPU-only (`0` GPU/PyTorch loads, pure-`Init` Lean `4.36.0` with `packages = []`, zero-float `int`/`Fraction`/`math.isqrt` Python oracle, zero `unix_home_path` leaks)
- **Lean Library:** `Coxeter600CellHopfEpiJEPA` (`Coxeter600CellHopfEpiJEPA/Poly.lean` + `Coxeter600CellHopfEpiJEPA.lean` + `VerifyAxioms.lean`)
- **Theorem Target:** `24` pure-`Init` zero-axiom theorems (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`)

---

## 1. Exact Constants (Cross-Bound Between `Coxeter600CellHopfEpiJEPA.lean` & `verify_coxeter_600cell.py`)

| Constant | Exact Value | Family | Meaning |
|---|---:|---|---|
| `v120AxisCount` | `8` | F1 | Cross-polytope stratum of $V_{120}$ |
| `v120HypercubeCount` | `16` | F1 | $T_4$ hypercube stratum of $V_{120}$ |
| `v120GoldenCount` | `96` | F1 | Even-permutation golden $A_4$ stratum of $V_{120}$ |
| `v120TotalCount` | `120` | F1 | Total 600-cell / binary icosahedral $2I$ vertices |
| `v120AntipodalAxes` | `60` | F1 | Antipodal pairs of $V_{120}$ |
| `v120NearestNeighbors` | `12` | F1 | Icosahedral vertex figure degree at $\cos 36^\circ = \phi/2$ |
| `v120CellCount` | `600` | F1 | Regular tetrahedral cells of 600-cell (dual $V_{600}$) |
| `v720UnionCount` | `720` | F1 | $V_{720} = V_{120} \cup V_{600}$ combined spherical codebook |
| `c4Table1Bits` | `528` | F2 | `C4` Table 1 bit sum `16 + 32*4 + 32*12` |
| `c4Table1Bytes` | `66` | F2 | `528 / 8 = 66 B` (`66 % 64 = 2 != 0`, 2 cache lines) |
| `cacheLineBytes` | `64` | F2 | Hardware cache-line alignment unit |
| `v720PacketBits` | `512` | F2 | `32 * (10 + 6) = 512` bits (`4` bits/channel on $d=128$) |
| `v720PacketBytes` | `64` | F2 | Exact single cache-line packet (`64 % 64 = 0`) |
| `v720IndexBits` | `10` | F2 | Index width ($720 \le 2^{10} = 1024$) |
| `v720RadiusBits` | `6` | F2 | E3M3 radius field width ($64 = 2^6$) |
| `warpLanes` | `32` | F2 | GPU warp width |
| `silikernelsRegCap` | `48` | F2 | `silikernels` zero-spill register budget per lane |
| `lutAxisMajorRegs` | `60` | F2 | Axis-major LUT register demand (`60 > 48`, spills) |
| `lutTransposedRegs` | `2` | F2 | Token-transposed LUT register demand (`ceil(60/32) = 2 <= 48`) |
| `lutPressureFactor` | `30` | F2 | Exact register pressure reduction (`60 / 2 = 30x`) |
| `covV120Cos2LoNum` | `8567` | F1 | Lower bound `8567/10000 < (2+3*phi)/8` |
| `covV120Cos2HiNum` | `8568` | F1 | Upper bound `(2+3*phi)/8 < 8568/10000` ($\theta_{\text{cov}} \approx 22.2388^\circ$) |
| `pack18Cos2LoNum` | `9045` | F1 | Lower bound `9045/10000 < (2+phi)/4 = cos^2(18 deg)` |
| `pack18Cos2HiNum` | `9046` | F1 | Upper bound `(2+phi)/4 < 9046/10000` |
| `covV720Cos2LoNum` | `9423` | F1 | Lower bound `9423/10000 < cos^2(theta_cov(V720))` ($< 13.90^\circ$) |
| `covV720Cos2HiNum` | `9424` | F1 | Upper bound `cos^2(theta_cov(V720)) < 9424/10000` ($\approx 13.8923^\circ$) |
| `angle136Cos2LoNum` | `9447` | F1 | Exact reference `9447/10000 < cos^2(13.6 deg)` (exposing `+0.37 deg` Monte Carlo gap) |
| `cos2BracketDen` | `10000` | F1 | Common rational bracket denominator |
| `chordUnderestimateMinPct` | `123` | F1 | Exact certified `> 123%` (`> 23%`) chord underestimate of `18 deg` vs `22.24 deg` |
| `kashiSexagesimalR` | `60` | F4 | Al-Kashi sexagesimal base radius |
| `kashiBoundB` | `2` | F4 | Al-Kashi trisection bound (`|x|, |y| <= 2`) |
| `kashiContractionDen` | `225` | F4 | Exact sexagesimal contraction denominator (`1/225` at `R=60, B=2`; `1/625` at `R=50, B=1`) |

---

## 2. Exact Mathematical Disambiguation & Covering Obstruction Record

1. **`V120` Covering vs Packing Obstruction:**
   - Nearest-neighbor packing inner product is $\frac{\phi}{2} = \cos 36^\circ$ (half-angle $18^\circ$, $\cos^2(18^\circ) = \frac{2+\phi}{4} = \frac{5+\sqrt{5}}{8}$), verified universally across all `120` vertices of $V_{120}$ (`degree = 12`).
   - Lean Theorem 5 and Python explicitly construct all `600` regular tetrahedral cells and their `600` distinct dual centers $V_{600}$, verify cell validity and maximal-dot tightness (`4` hits in $V_{120}$) at all `600` dual centers, and prove the **exact global covering equality** $\cos^2(\theta_{\text{cov}}(V_{120})) = \frac{2+3\phi}{8} = \frac{4+6\phi}{16} = \frac{\phi^4}{8} \in (\frac{8567}{10000}, \frac{8568}{10000})$ over all $x \in \mathbb{Z}[\phi]^4$ (universal upper bound via exact dual-basis cone identity over all `120` vertices + tightness at all `600` dual centers), strictly below $\cos^2(18^\circ)$ by exact gap $\frac{2-\phi}{8} > 0$, proving $\theta_{\text{cov}}(V_{120}) \approx 22.238756^\circ > 18^\circ$ and a $> 23\%$ chord underestimate.
2. **`V720 = V120 U V600` Exact Refinement & `13.8923 deg` Voronoi Corner Obstruction:**
   - **Explicit `V600` & `V720` Disjoint Union:** Both Lean Theorem 7 and Python explicitly construct all `600` dual centers $V_{600}$ and $V_{720} = V_{120} \cup V_{600}$ (`|V720| = 720`), proving algebraic and geometric disjointness $V_{120} \cap V_{600} = \emptyset$.
   - **Edge-midpoint witness ($m_e = v_0 + v_1$):** distance to dual center $w_* \in V_{600}$ has exact squared cosine $\frac{3+4\phi}{10} = \frac{5+2\sqrt{5}}{10}$ ($\approx 13.282526^\circ < 13.6^\circ$).
   - **Constructive Voronoi corner $q_*$ of $V_{720}$:** explicitly constructed in $\mathbb{Z}[\phi,\sqrt{2}]^4$ as $q_* = (\phi^2 - \phi\sqrt{2})v_0 + (2\sqrt{2} - \phi^2)v_1$, verified across **all `720` points** of $V_{720}$ to satisfy $|\langle q_*, u \rangle| \le 1$ with exact equality on `1` $V_{120}$ vertex and `5` $V_{600}$ dual centers (`6` tight hits). Directly computing $\|q_*\|^2$ yields $\phi^2 \|q_*\|^2 = 4((6+5\phi)-(3+4\phi)\sqrt{2})$ and $\frac{9423}{10000} < \frac{1}{\|q_*\|^2} < \frac{9424}{10000}$ ($\approx 13.892278^\circ$), while exact Machin $\pi < 355/113$ + 6th-order alternating Taylor bounds certify $\frac{9447}{10000} < \cos^2(13.6^\circ)$, proving the `13.8923 deg > 13.6 deg` covering obstruction (exposing the `+0.37 deg` Monte Carlo underestimate).

---

## 3. Verification Gates (`G1 .. G4`)

- **`G1` (`family1_600cell_v720_exact`):** Exact $\mathbb{Z}[\phi]$ & $\mathbb{Z}[\phi,\sqrt{2}]$ verification of `120`-vertex $V_{120}$ (`8+16+96`), `14,400/14,400` $2I$ closure, universal `12` nearest neighbors at $\phi/2$, all `600` tetrahedral cells and `600` distinct $V_{600}$ dual centers, global covering equality $\frac{2+3\phi}{8} < \frac{2+\phi}{4}$, `> 23%` chord underestimate, disjoint `V720 = V120 U V600` (`720` points), constructive Voronoi corner $q_*$ checked across all `720` points (`1+5=6` hits) with $(\frac{9423}{10000}, \frac{9424}{10000})$ norm bracket, and Machin+Taylor certification $\cos^2(13.6^\circ) > \frac{9447}{10000}$.
- **`G2` (`family2_hardware_and_family3_rope_hopf_exact`):** Exact `66 B` misalignment vs `64 B` alignment, `4x` 32k KV VRAM identities, `60 -> 2` (`30x`) LUT register bound, `uint16_t` `(rad << 10) | idx` packing bijection, exact `pL * q * pR` RoPE vs `pR^-1` sign-swap bug, unit-rotor SO(4) isometry, Hopf left $S^1$ invariance & right $2\beta$ doubling, `0-bpw` `k_bias` linearity & `quantErr(RoPE(x+b)-RoPE(b)) = quantErr(RoPE(x))` with nonzero `b`, and Query-Key adjoint invariance.
- **`G3` (`family4_anna_epijepa_and_heritage_exact`):** Exact `ANNA` chordal Dirichlet identity, explicit 4-row Rank-1 antipodal collapse witness (`mean=0, var=1, ||z||^2=4`, formal `offset_share=0` vs shifted positive control, genuine `j != i` `L_ANNA=0`, all 2x2 minors=0), `EpiJEPA` exact $2\times 2, 3\times 3, 4\times 4$ Gram determinants (`1 + n*eta` vs `(1+eta)^n`) & rational Bernoulli strict inequality for `n >= 2, eta > 0`, and Heritage Girih $\frac{1}{2}\mathbb{Z}[\phi]$, Al-Kashi chord/cubic contraction (`1/225` & `1/625`), and Al-Tusi couple rectilinear/isoclinic bridge.
- **`G4` (`lean_zero_axiom_r5_and_hygiene`):** Live `lake build` (`rc=0`), `lake env leanchecker --fresh Coxeter600CellHopfEpiJEPA` (`rc=0`), live `#print axioms` (`24/24` theorems with `0` axioms matching pinned `axiom_audit.log`), full `coxeter_600cell_spec.md` table/gate/theorem cross-binding & SHA-256 lock, `tomllib`-whitelisted `lakefile.toml`, hardened Lean/Python AST & symlink/binary hygiene, and `30/30` regex-checked R5 must-fail controls.

---

## 4. 24-Theorem Inventory (`Coxeter600CellHopfEpiJEPA.lean`)

1. `zphi_ring_laws_and_golden_identity`
2. `v120_cardinality_strata_and_unit_norm`
3. `v120_binary_icosahedral_2I_closure_and_generators`
4. `v120_nearest_neighbor_packing_cos36_and_half_angle_18`
5. `v120_tetrahedral_cell_and_circumcenter_covering_radius`
6. `v120_covering_strictly_exceeds_packing_obstruction`
7. `v720_dual_union_covering_refinement_and_1389_corner_witness`
8. `c4_table1_66b_cacheline_misalignment_obstruction`
9. `v720_uint16_64b_exact_cacheline_alignment_and_vram_4x`
10. `lut60_axis_major_spill_vs_token_transposed_30x_register_bound`
11. `c4_v720_codebook_bit_packing_injective_and_bounds`
12. `quaternion_rope_two_sided_exact_identity`
13. `quaternion_rope_basis_action_and_isometry`
14. `hopf_fibration_s3_to_s2_sphere_identity`
15. `hopf_left_fiber_invariance_and_right_2beta_doubling`
16. `rope_linear_kbias_separation_and_zero_bpw_residual`
17. `rope_adjoint_query_key_inner_product_invariance`
18. `anna_spherical_chordal_dirichlet_identity`
19. `anna_rank1_antipodal_collapse_zero_dirichlet_witness`
20. `epijepa_gram_det_rank1_vs_orthogonal_exact_inequality`
21. `epijepa_gram_det_4x4_antipodal_witness_separation`
22. `heritage_girih_half_zphi_closure_and_v120_bridge`
23. `heritage_kashi_rational_chord_and_cubic_contraction`
24. `heritage_tusi_couple_sum_difference_and_isoclinic_bridge`
