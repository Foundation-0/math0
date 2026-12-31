import TaletskiiFugacity.OrderedRing
import TaletskiiFugacity.PolyCert
import TaletskiiFugacity.Packed
import TaletskiiFugacity.LocalScalars
import TaletskiiFugacity.Certificates
import TaletskiiFugacity.Branches
import TaletskiiFugacity.Graph
import TaletskiiFugacity.Induction
import TaletskiiFugacity.Main
import TaletskiiFugacity.RationalModel

/-!
# The exact variable-demand fugacity phase boundary

Axiom receipt: one line for every explicitly declared theorem of the library, by module.
Definitions and instances are not listed.
-/

/-! ### OrderedRing -/

#print axioms Taletskii.sub_def
#print axioms Taletskii.pow_zero
#print axioms Taletskii.pow_succ
#print axioms Taletskii.zero_add
#print axioms Taletskii.one_mul
#print axioms Taletskii.add_mul
#print axioms Taletskii.add_left_comm
#print axioms Taletskii.mul_left_comm
#print axioms Taletskii.neg_add_self
#print axioms Taletskii.add_left_cancel
#print axioms Taletskii.mul_zero
#print axioms Taletskii.zero_mul
#print axioms Taletskii.eq_neg_of_add_eq_zero
#print axioms Taletskii.neg_zero
#print axioms Taletskii.neg_neg
#print axioms Taletskii.neg_add
#print axioms Taletskii.neg_mul
#print axioms Taletskii.mul_neg
#print axioms Taletskii.ofNat_zero
#print axioms Taletskii.ofNat_one
#print axioms Taletskii.ofNat_succ
#print axioms Taletskii.ofNat_add
#print axioms Taletskii.ofNat_mul
#print axioms Taletskii.ofInt_natCast
#print axioms Taletskii.ofInt_sub_nat
#print axioms Taletskii.int_split
#print axioms Taletskii.ofInt_add
#print axioms Taletskii.ofInt_neg
#print axioms Taletskii.ofInt_nat_mul
#print axioms Taletskii.ofInt_mul
#print axioms Taletskii.pow_add
#print axioms Taletskii.mul_pow
#print axioms Taletskii.one_pow
#print axioms Taletskii.monD_nil
#print axioms Taletskii.monD_mul
#print axioms Taletskii.monBeq_eq
#print axioms Taletskii.monD_atom
#print axioms Taletskii.addTerm_den
#print axioms Taletskii.mpAdd_den
#print axioms Taletskii.mpMulTerm_den
#print axioms Taletskii.mpMul_den
#print axioms Taletskii.ofInt_one
#print axioms Taletskii.mpPow_den
#print axioms Taletskii.ofInt_neg_one_mul
#print axioms Taletskii.norm_den
#print axioms Taletskii.sub_self
#print axioms Taletskii.eq_of_sub_eq_zero
#print axioms Taletskii.ring_sound
#print axioms Taletskii.div_def
#print axioms Taletskii.le_rfl
#print axioms Taletskii.le_of_eq
#print axioms Taletskii.le_tr
#print axioms Taletskii.le_of_lt
#print axioms Taletskii.not_le_of_lt
#print axioms Taletskii.lt_of_not_le
#print axioms Taletskii.ne_of_gt
#print axioms Taletskii.lt_of_lt_of_le
#print axioms Taletskii.lt_of_le_of_lt
#print axioms Taletskii.add_le_add
#print axioms Taletskii.le_cert
#print axioms Taletskii.sub_nonneg
#print axioms Taletskii.le_of_sub_nonneg
#print axioms Taletskii.mul_nn
#print axioms Taletskii.add_nn
#print axioms Taletskii.mul_le_left
#print axioms Taletskii.mul_le_right
#print axioms Taletskii.mul_le_mul
#print axioms Taletskii.sq_nonneg
#print axioms Taletskii.zero_le_one
#print axioms Taletskii.zero_lt_one
#print axioms Taletskii.ofNat_nonneg
#print axioms Taletskii.ofNat_le
#print axioms Taletskii.ofNat_pos
#print axioms Taletskii.ofNat_lt
#print axioms Taletskii.ofInt_nonneg
#print axioms Taletskii.mul_eq_zero_left
#print axioms Taletskii.mul_pos
#print axioms Taletskii.add_pos_of_pos_of_nonneg
#print axioms Taletskii.le_of_mul_le_mul_left
#print axioms Taletskii.nonneg_of_mul_nonneg
#print axioms Taletskii.inv_pos
#print axioms Taletskii.div_le_iff
#print axioms Taletskii.le_div_iff
#print axioms Taletskii.pow_nonneg
#print axioms Taletskii.pow_pos
#print axioms Taletskii.one_le_pow
#print axioms Taletskii.pow_mono
#print axioms Taletskii.pow_le_pow_left

/-! ### PolyCert -/

#print axioms Taletskii.forceZ_eq
#print axioms Taletskii.forceP_eq
#print axioms Taletskii.eval_nil
#print axioms Taletskii.eval_padd
#print axioms Taletskii.eval_pscale
#print axioms Taletskii.eval_psub
#print axioms Taletskii.eval_pmul
#print axioms Taletskii.eval_one
#print axioms Taletskii.eval_ppow
#print axioms Taletskii.eval_pX
#print axioms Taletskii.length_pscale
#print axioms Taletskii.length_padd
#print axioms Taletskii.hval_pscale
#print axioms Taletskii.hval_padd
#print axioms Taletskii.hval_snoc_zero
#print axioms Taletskii.length_mulLin
#print axioms Taletskii.hval_mulLin
#print axioms Taletskii.length_mobiusAux
#print axioms Taletskii.hval_mobiusAux
#print axioms Taletskii.hval_nonneg
#print axioms Taletskii.nonneg_of_hom
#print axioms Taletskii.evalPoly_nonneg_of_cleared
#print axioms Taletskii.evalPoly_nonneg_of_mobius

/-! ### Packed -/

#print axioms Taletskii.ofNat_int
#print axioms Taletskii.ofInt_int
#print axioms Taletskii.nrm_padd
#print axioms Taletskii.nrm_pscale
#print axioms Taletskii.nrm_snoc
#print axioms Taletskii.nrm_mulLin
#print axioms Taletskii.nrm_mobiusAux
#print axioms Taletskii.eval_snoc
#print axioms Taletskii.eval_mulLin
#print axioms Taletskii.eval_mobiusAux
#print axioms Taletskii.allNonneg_of_digits
#print axioms Taletskii.mobiusClear_of_fastCert

/-! ### LocalScalars -/

#print axioms Taletskii.esum_congr
#print axioms Taletskii.esum_step
#print axioms Taletskii.esum_zero
#print axioms Taletskii.rep_head
#print axioms Taletskii.rep_tab
#print axioms Taletskii.rep_pascal
#print axioms Taletskii.eval_esumT
#print axioms Taletskii.eval_esumP
#print axioms Taletskii.eval_indP
#print axioms Taletskii.eval_YP
#print axioms Taletskii.eval_const
#print axioms Taletskii.allBelow_spec
#print axioms Taletskii.bothB_spec
#print axioms Taletskii.cert_spec
#print axioms Taletskii.point_of_mem
#print axioms Taletskii.del_sound
#print axioms Taletskii.coarse_sound
#print axioms Taletskii.inv_pow_mul
#print axioms Taletskii.sum_eq
#print axioms Taletskii.eval_muP
#print axioms Taletskii.exists_sign
#print axioms Taletskii.mu_zero_of_lt
#print axioms Taletskii.refined_sound
#print axioms Taletskii.row_sound
#print axioms Taletskii.rows_sound
#print axioms Taletskii.clique_sound
#print axioms Taletskii.noexit_sound
#print axioms Taletskii.eval_slackP
#print axioms Taletskii.exit_sound
#print axioms Taletskii.localScalars_of_checkAll

/-! ### Certificates -/

#print axioms Taletskii.sqrt_checks_two
#print axioms Taletskii.sqrt_checks_three
#print axioms Taletskii.sqrt_checks_rest
#print axioms Taletskii.sqrt_checks
#print axioms Taletskii.cube_checks_low
#print axioms Taletskii.cube_checks_high
#print axioms Taletskii.cube_clique_four
#print axioms Taletskii.unit_checks
#print axioms Taletskii.allRows_length
#print axioms Taletskii.sqrt_refinedRows
#print axioms Taletskii.cube_refinedRows

/-! ### Branches -/

#print axioms Taletskii.sqrt_restore_check
#print axioms Taletskii.cube_restore_check
#print axioms Taletskii.esum_four_two
#print axioms Taletskii.esum_four_one
#print axioms Taletskii.one_le_of_pow
#print axioms Taletskii.one_lt_one_add
#print axioms Taletskii.sqrt_upper
#print axioms Taletskii.eval_sqrtQ
#print axioms Taletskii.eval_sqrtL
#print axioms Taletskii.eval_cubeL
#print axioms Taletskii.ofNat_one_mul
#print axioms Taletskii.sqrt_point
#print axioms Taletskii.sqrt_clique_four
#print axioms Taletskii.localScalars_sqrt
#print axioms Taletskii.restoreScalars_sqrt
#print axioms Taletskii.cube_upper
#print axioms Taletskii.cube_one_le
#print axioms Taletskii.eval_oneP_pos
#print axioms Taletskii.cube_rel
#print axioms Taletskii.localScalars_cube
#print axioms Taletskii.restoreScalars_cube
#print axioms Taletskii.branch_crossover
#print axioms Taletskii.unit_lower
#print axioms Taletskii.unit_upper
#print axioms Taletskii.localScalars_unit
#print axioms Taletskii.restoreScalars_unit

/-! ### Graph -/

#print axioms Taletskii.sumList_append
#print axioms Taletskii.sumList_sublists
#print axioms Taletskii.wsum_eq
#print axioms Taletskii.ssum_le
#print axioms Taletskii.ssum_congr
#print axioms Taletskii.ssum_lin
#print axioms Taletskii.ssum_zero
#print axioms Taletskii.ssum_mul
#print axioms Taletskii.ssum_nonneg
#print axioms Taletskii.ssum_nonpos
#print axioms Taletskii.ssum_append
#print axioms Taletskii.ssum_perm
#print axioms Taletskii.ssum_filter
#print axioms Taletskii.ssum_card
#print axioms Taletskii.ssum_sublist
#print axioms Taletskii.ssum_le_nil
#print axioms Taletskii.wt_nonneg
#print axioms Taletskii.wt_true
#print axioms Taletskii.wt_false
#print axioms Taletskii.exists_perm_cons
#print axioms Taletskii.indep_iff
#print axioms Taletskii.admiss_iff
#print axioms Taletskii.compat_iff
#print axioms Taletskii.compat_one
#print axioms Taletskii.mem_resid
#print axioms Taletskii.resid_sublist
#print axioms Taletskii.filter_eq_nil
#print axioms Taletskii.resid_nil
#print axioms Taletskii.resid_eq_self
#print axioms Taletskii.resid_append
#print axioms Taletskii.indep_perm
#print axioms Taletskii.degIn_perm
#print axioms Taletskii.admiss_perm
#print axioms Taletskii.degIn_append
#print axioms Taletskii.degIn_cons
#print axioms Taletskii.degIn_mono
#print axioms Taletskii.degIn_full
#print axioms Taletskii.degIn_none
#print axioms Taletskii.degIn_pos
#print axioms Taletskii.admiss_mono
#print axioms Taletskii.indep_append
#print axioms Taletskii.indep_nil
#print axioms Taletskii.indep_single
#print axioms Taletskii.capSum_perm
#print axioms Taletskii.capSum_append
#print axioms Taletskii.capSum_cons
#print axioms Taletskii.capSum_mono
#print axioms Taletskii.indepPoly_eq
#print axioms Taletskii.admissPoly_eq
#print axioms Taletskii.indepPoly_nonneg
#print axioms Taletskii.admissPoly_nonneg
#print axioms Taletskii.indepPoly_perm
#print axioms Taletskii.admissPoly_perm
#print axioms Taletskii.indepPoly_mono
#print axioms Taletskii.psi_nonneg
#print axioms Taletskii.indepPoly_append
#print axioms Taletskii.indepPoly_cons
#print axioms Taletskii.admissPoly_cons
#print axioms Taletskii.presentPart_le
#print axioms Taletskii.presentPart_append
#print axioms Taletskii.card_le_cap
#print axioms Taletskii.light_isolated
#print axioms Taletskii.phi_zero
#print axioms Taletskii.phi_le
#print axioms Taletskii.admissPoly_component
#print axioms Taletskii.indepPoly_component
#print axioms Taletskii.indepPoly_cons_le
#print axioms Taletskii.one_add_nonneg
#print axioms Taletskii.one_le_one_add
#print axioms Taletskii.indepPoly_append_le
#print axioms Taletskii.indepPoly_le_resid
#print axioms Taletskii.restoration
#print axioms Taletskii.exterior_ratio
#print axioms Taletskii.cap_zero_conditioning

/-! ### Induction -/

#print axioms Taletskii.bound_perm
#print axioms Taletskii.LocalScalars.lam_nonneg
#print axioms Taletskii.LocalScalars.t_pos
#print axioms Taletskii.LocalScalars.t_nonneg
#print axioms Taletskii.Yv_nonneg
#print axioms Taletskii.Pivot.indep_pivot
#print axioms Taletskii.Pivot.bound_del
#print axioms Taletskii.Pivot.bound_of_present
#print axioms Taletskii.Pivot.ihR
#print axioms Taletskii.Pivot.resid_bound
#print axioms Taletskii.Pivot.phi_bound
#print axioms Taletskii.Pivot.coarse_bound
#print axioms Taletskii.Pivot.bound_coarse
#print axioms Taletskii.Pivot.net_nonpos
#print axioms Taletskii.Pivot.present_eq_net
#print axioms Taletskii.Pivot.exists_adj_of_not_indep
#print axioms Taletskii.Pivot.net_le
#print axioms Taletskii.Pivot.bound_refined
#print axioms Taletskii.Pivot.esum_two
#print axioms Taletskii.Pivot.bound_clique
#print axioms Taletskii.Pivot.net_nil
#print axioms Taletskii.Pivot.net_single
#print axioms Taletskii.Pivot.net_two
#print axioms Taletskii.Pivot.net_sum
#print axioms Taletskii.Pivot.unit_capSum
#print axioms Taletskii.Pivot.bound_noexit
#print axioms Taletskii.Pivot.bound_exit
#print axioms Taletskii.exists_max
#print axioms Taletskii.exists_pivot
#print axioms Taletskii.Pivot.bound_row
#print axioms Taletskii.fixed_cap_step
#print axioms Taletskii.fixed_cap_bound

/-! ### Main -/

#print axioms Taletskii.demandOK_iff
#print axioms Taletskii.capSum_signed
#print axioms Taletskii.nonneg_cap_bound
#print axioms Taletskii.restore_one
#print axioms Taletskii.reduction_to_fixed_caps
#print axioms Taletskii.universal_potential_sqrt
#print axioms Taletskii.universal_potential_cube
#print axioms Taletskii.universal_potential
#print axioms Taletskii.ssum_countPoly
#print axioms Taletskii.demandPoly_of_count
#print axioms Taletskii.indepFull_of_count
#print axioms Taletskii.G8_caps
#print axioms Taletskii.G8_demand
#print axioms Taletskii.G8_indep
#print axioms Taletskii.necessity_obstruction_K4_2K2
#print axioms Taletskii.necessity_of_universal
#print axioms Taletskii.fugacity_phase_boundary_iff
#print axioms Taletskii.critical_fugacity_bracket
#print axioms Taletskii.bracket_meaning
#print axioms Taletskii.K1_caps
#print axioms Taletskii.two_branch_necessity_half
#print axioms Taletskii.K4_caps
#print axioms Taletskii.K2_caps
#print axioms Taletskii.unit_exchange_interval_iff

/-! ### RationalModel -/

#print axioms Taletskii.int_cancel
#print axioms Taletskii.Rational.fadd_congr
#print axioms Taletskii.Rational.fmul_congr
#print axioms Taletskii.Rational.fneg_congr
#print axioms Taletskii.Rational.num_pos_congr
#print axioms Taletskii.Rational.num_neg_congr
#print axioms Taletskii.Rational.finv_congr
#print axioms Taletskii.Rational.finv_mul
#print axioms Taletskii.Rational.fle_mono
#print axioms Taletskii.Rational.fle_congr
#print axioms Taletskii.Rational.mk_eq
#print axioms Taletskii.Rational.mk_le
#print axioms Taletskii.rational_unit_base
#print axioms Taletskii.rational_sqrt_instance
