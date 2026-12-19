import PetersenAndDials

-- Section 1: Petersen Graph P_10 = KG(5,2), Deletion-Contraction Chromatic Polynomial, Cochain Peeling, & 4/3 Snark Gap (13 theorems)
#print axioms PetersenAndDials.p10_kg52_edges_and_regular
#print axioms PetersenAndDials.p10_girth_five
#print axioms PetersenAndDials.dcPolyOpt_sound
#print axioms PetersenAndDials.p10_colorings_exact
#print axioms PetersenAndDials.p10_chrom_poly_algebraic_match
#print axioms PetersenAndDials.p10_chrom_eval_witnesses
#print axioms PetersenAndDials.p10_chrom_div_120
#print axioms PetersenAndDials.p10_target_n_mod120_and_impossible
#print axioms PetersenAndDials.p10_six_perfect_matchings_valid_and_cover_twice
#print axioms PetersenAndDials.p10_matching_size_le_five
#print axioms PetersenAndDials.p10_no_three_edge_coloring
#print axioms PetersenAndDials.p10_cochain_peeling_cycle_invariant
#print axioms PetersenAndDials.p10_four_coloring_valid_and_gap

-- Section 2: Aquarius Z/12Z ≅ Z/3Z × Z/4Z, Trit Unify, Coboundary, & Unit-Dials CRT (7 theorems)
#print axioms PetersenAndDials.aquarius_crt_bijection_12
#print axioms PetersenAndDials.aquarius_crt_ring_hom_12
#print axioms PetersenAndDials.aquarius_psi12_ring_hom
#print axioms PetersenAndDials.aquarius_unify_and_reversible_lift
#print axioms PetersenAndDials.aquarius_junction_nand_nor
#print axioms PetersenAndDials.aquarius_coboundary_telescope
#print axioms PetersenAndDials.unit_dials_sunzi_105_and_qin_20

-- Section 3: Winding W10 Monopole Parity, Global Zero, W8 D12, & W9 Sign Mirrors (6 theorems)
#print axioms PetersenAndDials.w10_charge_parity_identity
#print axioms PetersenAndDials.w10_odd_degree_never_neutral
#print axioms PetersenAndDials.w10_global_charge_conservation
#print axioms PetersenAndDials.w10_degree3_monopole_spectrum
#print axioms PetersenAndDials.w8_dihedral_d12_relations
#print axioms PetersenAndDials.w9_sign_mirror_p97_counts

-- Section 4: kenwu-lab Had.16.3 -3/7 Minimax vs Sylvester H_16 & PR #27 Roller Coaster n=17 (9 theorems)
#print axioms PetersenAndDials.had16_3_and_sylvester_orthogonal
#print axioms PetersenAndDials.had16_3_s0_primal_minus_3_7
#print axioms PetersenAndDials.had16_3_s0_dual_certificate_exact
#print axioms PetersenAndDials.had16_3_s0_dual_simplex_lower_bound
#print axioms PetersenAndDials.sylvester_s0_dual_certificate_exact
#print axioms PetersenAndDials.sylvester_s0_dual_simplex_lower_bound
#print axioms PetersenAndDials.had16_3_beats_sylvester_t6
#print axioms PetersenAndDials.tFast_eq_sumAltRunsGe3
#print axioms PetersenAndDials.kenwu_pr27_roller_coaster_n17_witness
