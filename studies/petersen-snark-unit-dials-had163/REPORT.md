# Exact Verification Report: Petersen Snark ($4/3$ Gap), Unit-Dials CRT, Winding Mirrors, `Had.16.3 -3/7`, & Roller Coaster $n=17$

- **Certificate Schema:** `math0.petersen_snark_unit_dials_had163.v1`
- **Oracle Class:** `exact` (kernel-checked pure-`Init` Lean `4.36.0` proofs + zero-shared-code pure-$\mathbb{Z}/\mathbb{Q}$ Python `int` / `fractions.Fraction`)
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (`0` external Lake packages, `0` Mathlib, `0` Std, `0` `sorry`, `0` axioms across `35/35` theorems)

---

## 1. Executive Summary

1. **Petersen Snark ($P_{10} = KG(5,2)$) & Blanuša 1st Snark ($18v, 27e$):**
   - Exact chromatic polynomial $P(P_{10}, t) = t^{10} - 15 t^9 + 105 t^8 - 455 t^7 + 1353 t^6 - 2861 t^5 + 4275 t^4 - 4305 t^3 + 2606 t^2 - 704 t$ formally linked in Lean (`dcPolyOpt_sound`, `p10_colorings_exact`, `p10_chrom_poly_algebraic_match`) to brute-force vertex colorings `countColoringsList k (List.range 10) edgesFromAdj10` for all $t \in \mathbb{Z}$, and independently re-derived in Python via the $2^{15} = 32{,}768$ Whitney rank-nullity sum (with monic `p_whitney[-1] == 1`).
   - Unconditional divisibility $120 \mid P(P_{10}, t)$ for all $t \in \mathbb{Z}$ (`p10_chrom_div_120`), proving `p10_target_n_mod120_and_impossible`: $n = 7349018265530947712856 \equiv 96 \pmod{120}$ has **zero integer solutions** ($n = 2^3 \cdot 3 \cdot 83 \cdot 211 \cdot 55871 \cdot 312947216303$) and **zero rational solutions** by the monic Rational Root Theorem, with irrational real crossing bracketed within $2^{-40}$ at `[170621726235105/1099511627776, 85310863117553/549755813888]`.
   - Exact primal and dual fractional vs. integer chromatic index gap $\chi'_f(P_{10}) = 3 < 4 = \chi'(P_{10})$ (`p10_four_coloring_valid_and_gap`: `6` perfect matchings covering each edge `2` times, universal dual lower bound `3 * B <= sumListNat w` from `p10_matching_size_le_five`, exhaustive `p10_no_three_edge_coloring`, and `p10Witness4`), paired with `p10_cochain_peeling_cycle_invariant` and Python graph-verified `C_5` peeling + Edmonds odd-set blossom-cut separation (`5/2 > 2` vs `5/3 <= 2`) on both $P_{10}$ and Blanuša 1st snark (`18v`, `27e`, cubic symmetric girth `5`, $\chi'_f = 3 < 4 = \chi'$).
2. **Aquarius & Unit-Dials CRT:**
   - Full ring isomorphism $\mathbb{Z}/12\mathbb{Z} \cong \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$, Mordell identity weight sum `1/12`, carry unifier and reversible 3-trit lift, conductance `NAND`/`NOR` bilateral margin `1/6`, discrete coboundary telescope, and `unit_dials_sunzi_105_and_qin_20` covering $\mathbb{Z}/105\mathbb{Z} \cong \mathbb{Z}/3 \times \mathbb{Z}/5 \times \mathbb{Z}/7$, $\mathbb{Z}/20\mathbb{Z} \cong \mathbb{Z}/4 \times \mathbb{Z}/5$, and non-coprime `(4, 6)` CRT (`12` feasible classes iff `a % 2 = b % 2`).
3. **Winding Geometry (`W10`, `W8`, `W9`):**
   - `W10` degree-3 signed monopole parity spectrum `{-3: 1, -1: 3, 1: 3, 3: 1}` (`1:3:3:1`), odd-degree non-neutrality, global charge conservation `0`, `W8` $D_{12}$ symmetry (`24` distinct maps), and `W9` `p = 97` $\mathbb{Z}/2 \times \mathbb{Z}/2$ orbit partition (`w9_sign_mirror_p97_counts`: `2304 * 4 + 48 * 2 = 9312` across `2352` orbits).
4. **Sloane `Had.16.3 -3/7` Minimax, Sylvester Dual (`-1/3`), & Roller Coaster `n = 17`:**
   - Exact `16 x 16` orthogonality, primal and universal all-15-row dual simplex lower bounds for `Had.16.3` (`-3/7`, `{1: 1/7, 2: 1/7, 3: 1/7, 9: 2/7, 15: -2/7}`) and Sylvester $H_{16}$ (`-1/3`, `{5: 1/3, 10: 1/3, 15: -1/3}`) on $S_0 = \{0,1,2,4,8,15\}$.
   - Roller Coaster $n = 17$ witness `[8,14,3,15,6,10,2,17,7,12,1,16,5,11,4,13,9]`: Lean theorem `tFast_eq_sumAltRunsGe3` proving $O(n^3)$ `tFast` equals the $2^n$ subsequence alternating-run sum `sumAltRunsGe3`, and `kenwu_pr27_roller_coaster_n17_witness` certifying `798783`, mirror sums `26` at positions `4, 6`, oddness on all `6` remaining pairs, and midpoint `7`.

---

## 2. Pure-`Init` Lean `4.36.0` Theorem Inventory (`35/35` Zero-Axiom `[]`)

- **Axiom Audit Result:** **`35/35`** public theorems in `PetersenAndDials.lean` verified by `lake build`, `lake env leanchecker --fresh PetersenAndDials`, and `lake env lean VerifyAxioms.lean`: **`0`** `Classical.choice`, **`0`** `propext`, **`0`** `Quot.sound`, **`0`** `sorryAx`.
  1. **Petersen Snark, Deletion-Contraction Chromatic Link, & LP Duality (`13`):**
     `p10_kg52_edges_and_regular`, `p10_girth_five`, `dcPolyOpt_sound`, `p10_colorings_exact`, `p10_chrom_poly_algebraic_match`, `p10_chrom_eval_witnesses`, `p10_chrom_div_120`, `p10_target_n_mod120_and_impossible`, `p10_six_perfect_matchings_valid_and_cover_twice`, `p10_matching_size_le_five`, `p10_no_three_edge_coloring`, `p10_cochain_peeling_cycle_invariant`, `p10_four_coloring_valid_and_gap`.
  2. **Aquarius & Unit-Dials CRT (`7`):**
     `aquarius_crt_bijection_12`, `aquarius_crt_ring_hom_12`, `aquarius_psi12_ring_hom`, `aquarius_unify_and_reversible_lift`, `aquarius_junction_nand_nor`, `aquarius_coboundary_telescope`, `unit_dials_sunzi_105_and_qin_20`.
  3. **Winding Geometry (`6`):**
     `w10_charge_parity_identity`, `w10_odd_degree_never_neutral`, `w10_global_charge_conservation`, `w10_degree3_monopole_spectrum`, `w8_dihedral_d12_relations`, `w9_sign_mirror_p97_counts`.
  4. **Sloane `Had.16.3`, Sylvester Dual, & Roller Coaster `n = 17` (`9`):**
     `had16_3_and_sylvester_orthogonal`, `had16_3_s0_primal_minus_3_7`, `had16_3_s0_dual_certificate_exact`, `had16_3_s0_dual_simplex_lower_bound`, `sylvester_s0_dual_certificate_exact`, `sylvester_s0_dual_simplex_lower_bound`, `had16_3_beats_sylvester_t6`, `tFast_eq_sumAltRunsGe3`, `kenwu_pr27_roller_coaster_n17_witness`.

---

## 3. Verifier Hardening & Negative Controls (`35/35`)

- **Pure-$\mathbb{Z}/\mathbb{Q}$ AST Hygiene:** `float_nodes = 0`, `div_nodes = 0`, `pow_nodes = 0`, `assert_nodes = 0`; enforces 2-argument integer `Fraction(n, d)` construction, rejects aliased/dynamic `Fraction(...)`, `pow`, `importlib`, `globals`/`vars`/`locals`, dunder `__truediv__`, duplicate JSON keys (`JSON_DUP_KEY`), `bool`-as-`int`, and comment/string/Char-literal injection in static Lean parsing (`strip_lean_comments_and_strings` + exact match-arm label validation).
- **Negative Controls Killed (`35/35`):** Graph coloring/matching/dual bounds, `C_5` blossom cut violation & `K_4 - e + K_1` non-cycle rejection, broken cochain cycle, CRT bijection, prime factorization & non-prime factor checks, `Had.16.3` L1 & Sylvester column margin dual errors, `W10` zero charge & `PR #27` permutation perturbation, Lean `[propext]` / `[Classical.choice]` / `35x 'dummy'` / duplicate / short axiom logs, `6` AST bypasses, JSON duplicate key, `bool`-as-`int` traps, Lean-Python cross-binding mismatch, swapped match-arm labels, `Char` `'"'` strip bypass, and stale `REPORT.md` check.

---

## 4. Scope Boundaries

1. $P(P_{10}, t) = n$ impossibility holds over $\mathbb{Z}$ and $\mathbb{Q}$; by the Intermediate Value Theorem over $\mathbb{R}$, an irrational real root lies inside `[170621726235105/1099511627776, 85310863117553/549755813888]`.
2. $\chi'_f(G) = 3 < 4 = \chi'(G)$ is a $4/3$ gap realized on Type-2 cubic snarks ($P_{10}$ and Blanuša 1st snark) and obeys Vizing's upper bound $\Delta + 1 = 4$.
3. Non-coprime `(4, 6)` CRT yields `12` feasible residue classes ($a \equiv b \pmod 2$), not `24`.
4. `Had.16.3` `-3/7` vs. Sylvester `-1/3` minimax bounds apply specifically to the 6-column subset $S_0 = \{0,1,2,4,8,15\}$ of `16`-row Hadamard matrices.

---

## 5. Artifact Manifest & SHA-256 Receipts

- **Live-Sealed Certificate Payload SHA-256:** `4ca3105d601007d1756cbeea21aa8aedbb2f977c458e13cb5bfcf43b0791848c`
- **Core Deterministic Payload SHA-256:** `c5d191fd9af3f13a814d0540746a542582fc7811c334c3895768e1f4818af36f`

| File | SHA-256 |
|---|---|
| `petersen_dials_certificate.json` | `7f80548c2a2fee0a53dedcb76b525f38ffca725e9670a74d60c6baf84b76b35c` |
| `verify_petersen_dials_exact.py` | `2fa0336264fe94db0214525b7f42255d32f8832baffdd45edb647575a77255b1` |
| `PetersenAndDials.lean` | `88ca3fc56822e2e9f092638c20b24f795782353d05c79aa1c96ae1b5765df53c` |
| `VerifyAxioms.lean` | `492c7a333476a53e34707cf6244feea7d7f25de768085c1f1e8488ff2e7ab269` |
| `axiom_audit.log` | `8d97bae75fcb1cd9d3d6beed05a114064ee2f05a408ba5be4d7f5ae59b55a0b8` |
| `lakefile.toml` | `0de61f7988ffdebc63b2de46f26f4d08087fc89e571c750772ad3cdc16433da7` |
| `lake-manifest.json` | `024b3d2607d191e706a453fc889915b6aa9a8dee63f4b7a6fcbd966322973321` |
| `lean-toolchain` | `582a63f8f9c5128067b88778c1051cf1464c3ca9d57b9325025c051c29b774a` |
