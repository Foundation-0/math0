# Petersen Snark ($4/3$ Gap), Unit-Dials CRT, Winding Mirrors, `Had.16.3 -3/7`, & Roller Coaster $n=17$ — Pure-`Init` Lean 4.36.0 & Pure-$\mathbb{Q}$ Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`) formalization and exact verification suite (`35/35` zero-axiom theorems, `35/35` adversarial negative controls).

## Summary of Exact Formalizations & Witnesses

1. **Petersen Snark ($P_{10} = KG(5,2)$) & Blanuša 1st Snark ($18v, 27e$):**
   - **Deletion–Contraction Chromatic Polynomial & $\mathbb{Z}/\mathbb{Q}$ Impossibility (`13` zero-axiom Lean theorems):**
     Formally links brute-force $k$-coloring enumeration `countColoringsList k (List.range 10) edgesFromAdj10` over $P_{10}$'s adjacency (`dcPolyOpt_sound`, `p10_colorings_exact`, `p10_chrom_poly_algebraic_match`) to $P(P_{10}, t) = t^{10} - 15 t^9 + 105 t^8 - 455 t^7 + 1353 t^6 - 2861 t^5 + 4275 t^4 - 4305 t^3 + 2606 t^2 - 704 t$ for all $t \in \mathbb{Z}$, re-derived independently in Python via the $2^{15} = 32{,}768$ Whitney rank-nullity sum.
     Proves $120 \mid P(P_{10}, t)$ unconditionally across $\mathbb{Z}$ (`p10_chrom_div_120`), excluding $n = 7349018265530947712856 \equiv 96 \pmod{120}$ over $\mathbb{Z}$ and (by monic Rational Root Theorem) $\mathbb{Q}$, with an exact $2^{-40}$-width irrational root bracket `[170621726235105/1099511627776, 85310863117553/549755813888]`.
   - **Fractional vs. Integer Chromatic Index $\chi'_f = 3 < 4 = \chi'$ (`4/3` Odd-Cycle Gap):**
     Proves both the `6`-perfect-matching primal cover (`2` per edge, `p10_six_perfect_matchings_valid_and_cover_twice`) and universal dual lower bound `3 * B <= sumListNat w` (`p10_matching_size_le_five`, `p10_four_coloring_valid_and_gap`), exhaustive $3$-edge-coloring impossibility (`p10_no_three_edge_coloring`; `129` canonical nodes in Python), explicit $4$-coloring witness, Lean `p10_cochain_peeling_cycle_invariant`, and Python graph-verified `C_5` peeling + Edmonds odd-set blossom-cut separation (`5/2 > 2` vs `5/3 <= 2`) on both $P_{10}$ and Blanuša 1st snark (`18v`, `27e`, girth `5`, `896` canonical nodes).
2. **Aquarius & Unit-Dials CRT (`7` zero-axiom Lean theorems):**
   - Proves the ring isomorphism $\mathbb{Z}/12\mathbb{Z} \cong \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (`aquarius_crt_bijection_12`, `aquarius_crt_ring_hom_12`, `aquarius_psi12_ring_hom`), Mordell `1/12 = 1/3 - 1/4`, `tritUnify` + reversible 3-trit lift (`aquarius_unify_and_reversible_lift`), conductance `NAND`/`NOR` bilateral margin `1/6` (`aquarius_junction_nand_nor`), discrete coboundary telescope (`aquarius_coboundary_telescope`), and `unit_dials_sunzi_105_and_qin_20` covering $\mathbb{Z}/105\mathbb{Z} \cong \mathbb{Z}/3 \times \mathbb{Z}/5 \times \mathbb{Z}/7$, $\mathbb{Z}/20\mathbb{Z} \cong \mathbb{Z}/4 \times \mathbb{Z}/5$, and non-coprime `(4, 6)` CRT (`12` feasible classes iff `a % 2 = b % 2`).
3. **Winding Geometry (`6` zero-axiom Lean theorems):**
   - Proves `W10` signed monopole parity (`w10_charge_parity_identity`), odd-degree non-neutrality (`w10_odd_degree_never_neutral`), global charge conservation (`w10_global_charge_conservation`), `1:3:3:1` degree-`3` spectrum (`w10_degree3_monopole_spectrum`), `W8` $D_{12}$ (`24` distinct maps, `w8_dihedral_d12_relations`), and `W9` `p = 97` $\mathbb{Z}/2 \times \mathbb{Z}/2$ sign-mirror orbit partition (`w9_sign_mirror_p97_counts`: `2304 * 4 + 48 * 2 = 9312`).
4. **Sloane `Had.16.3 -3/7` Minimax, Sylvester Dual (`-1/3`), & Roller Coaster `n = 17` (`9` zero-axiom Lean theorems):**
   - Certifies `16 x 16` orthogonality, primal and universal all-15-row dual simplex lower bounds for `Had.16.3` (`-3/7`) and Sylvester $H_{16}$ (`-1/3`) on $S_0 = \{0,1,2,4,8,15\}$ (`-3/7 < -1/3`), plus `tFast_eq_sumAltRunsGe3` proving $O(n^3)$ `tFast` matches the $2^n$ alternating-run sum and `kenwu_pr27_roller_coaster_n17_witness` certifying `t = 798,783`, mirror sums `26` at positions `4, 6`, oddness on all `6` remaining pairs, and midpoint `7`.

## Reproducing All Checks

Requires Python 3.10+ (standard library only) and `leanprover/lean4:v4.36.0` (`lean` / `lake`) for live Lean kernel + `leanchecker` replay.

```bash
cd studies/petersen-snark-unit-dials-had163

# 1. Offline certificate + static Lean package + negative control audit
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_petersen_dials_exact.py --check

# 2. Live Lean 4.36.0 lake build + leanchecker --fresh + VerifyAxioms across 3x -I modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_petersen_dials_exact.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_petersen_dials_exact.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_petersen_dials_exact.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_petersen_dials_exact.py --check --json

# 3. Full unit, strict-JSON, Blanuša blossom, and negative-control suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_petersen_dials_exact.py --test
```
