import ContractingMemory

/-!
# Axiom audit

The dependencies of the stated theorems are printed. The final command checks every declaration of
the library and counts declarations and named theorems by module. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.
-/

open ContractingMemory

/-! ## TaskQuotient -/

#print axioms ContractingMemory.run_nil
#print axioms ContractingMemory.run_cons
#print axioms ContractingMemory.run_append
#print axioms ContractingMemory.run_concat
#print axioms ContractingMemory.Transducer.Minimal.exists_factor
#print axioms ContractingMemory.Transducer.Minimal.card_le
#print axioms ContractingMemory.suffixTransducer_run
#print axioms ContractingMemory.suffixTransducer_behaviour
#print axioms ContractingMemory.suffixTransducer_minimal
#print axioms ContractingMemory.E_zero_iff
#print axioms ContractingMemory.E_succ_iff
#print axioms ContractingMemory.E_iff_run
#print axioms ContractingMemory.E_le_succ
#print axioms ContractingMemory.E_mono
#print axioms ContractingMemory.E_stable
#print axioms ContractingMemory.E_succ_congr
#print axioms ContractingMemory.E_const_of_eq
#print axioms ContractingMemory.classes_zero
#print axioms ContractingMemory.classes_succ_lt
#print axioms ContractingMemory.E_stabilizes
#print axioms ContractingMemory.card_range_run_le
#print axioms ContractingMemory.classes_eq_one_iff
#print axioms ContractingMemory.classes_of_injective

/-! ## GridMemory -/

#print axioms ContractingMemory.Grid.d_zero
#print axioms ContractingMemory.Grid.d_succ
#print axioms ContractingMemory.Grid.d_succ_le_mul
#print axioms ContractingMemory.Grid.le_d_succ
#print axioms ContractingMemory.Grid.d_succ_lt
#print axioms ContractingMemory.Grid.d_antitone
#print axioms ContractingMemory.Grid.d_add_le
#print axioms ContractingMemory.Grid.exists_d_eq_zero
#print axioms ContractingMemory.Grid.d_pos
#print axioms ContractingMemory.Grid.H_eq_iff
#print axioms ContractingMemory.Grid.H_pos
#print axioms ContractingMemory.Grid.H_le
#print axioms ContractingMemory.Grid.d_H
#print axioms ContractingMemory.Grid.d_of_half
#print axioms ContractingMemory.gridA8_d
#print axioms ContractingMemory.gridA8_distances
#print axioms ContractingMemory.gridA8_H
#print axioms ContractingMemory.halfGrid_H
#print axioms ContractingMemory.dist_le_boxDist
#print axioms ContractingMemory.boxDist_le_iff
#print axioms ContractingMemory.boxDist_eq_dist
#print axioms ContractingMemory.boxDist_self
#print axioms ContractingMemory.boxDist_comm
#print axioms ContractingMemory.boxDist_eq_zero
#print axioms ContractingMemory.boxDist_le_span
#print axioms ContractingMemory.boxDist_comp
#print axioms ContractingMemory.card_le_of_boxDist_le
#print axioms ContractingMemory.full_box_const
#print axioms ContractingMemory.init_mem_reachSet
#print axioms ContractingMemory.step_mem_reachSet
#print axioms ContractingMemory.run_mem_reachSet
#print axioms ContractingMemory.Realization.π_run
#print axioms ContractingMemory.Realization.exists_rep
#print axioms ContractingMemory.Realization.dist_step_le
#print axioms ContractingMemory.Realization.dist_run_le'
#print axioms ContractingMemory.Realization.dist_run_le
#print axioms ContractingMemory.Realization.box_eq_of_sameCores
#print axioms ContractingMemory.Realization.Autonomous.core_run
#print axioms ContractingMemory.Realization.Autonomous.classes_le
#print axioms ContractingMemory.Realization.ofSystem_step
#print axioms ContractingMemory.Realization.ofSystem_reach
#print axioms ContractingMemory.Realization.ofSystem_autonomous
#print axioms ContractingMemory.Realization.relabel
#print axioms ContractingMemory.Realization.exists_of_behaviour
#print axioms ContractingMemory.exists_fibre_index
#print axioms ContractingMemory.exists_nested_index
#print axioms ContractingMemory.nestedBox_dist_le
#print axioms ContractingMemory.le_nestedBox_dist
#print axioms ContractingMemory.nestedBox_contraction
#print axioms ContractingMemory.nestedBox_injective
#print axioms ContractingMemory.AutFeasible.feasible
#print axioms ContractingMemory.Realization.feasible
#print axioms ContractingMemory.autonomous_attained
#print axioms ContractingMemory.autonomous_minimum
#print axioms ContractingMemory.full_box_collapse
#print axioms ContractingMemory.full_box_classes_le
#print axioms ContractingMemory.nonminimal_control

/-! ## FeedbackWindow -/

#print axioms ContractingMemory.trace_length
#print axioms ContractingMemory.trace_eq_iff
#print axioms ContractingMemory.sameCores_of_trace_eq
#print axioms ContractingMemory.Realization.card_range_run_le
#print axioms ContractingMemory.Feasible.card_range_run_le
#print axioms ContractingMemory.feasible_one_iff
#print axioms ContractingMemory.not_feasible_zero
#print axioms ContractingMemory.history_map_snd
#print axioms ContractingMemory.history_length
#print axioms ContractingMemory.window_cons
#print axioms ContractingMemory.exists_common_suffix
#print axioms ContractingMemory.windowLabeling_of_determined
#print axioms ContractingMemory.historyBox_injective
#print axioms ContractingMemory.historyBox_contraction
#print axioms ContractingMemory.exists_realization_of_windowLabeling
#print axioms ContractingMemory.exists_binary_code
#print axioms ContractingMemory.realization_of_windowLabeling_dim
#print axioms ContractingMemory.Realization.exists_windowLabeling
#print axioms ContractingMemory.feasible_iff_windowLabeling
#print axioms ContractingMemory.Feasible.exists_dim
#print axioms ContractingMemory.feasible_of_determined
#print axioms ContractingMemory.Feasible.mono

/-! ## DelayParity -/

#print axioms ContractingMemory.xor_right_cancel'
#print axioms ContractingMemory.xor_left_cancel'
#print axioms ContractingMemory.DelayState.ext_bit
#print axioms ContractingMemory.delayStep_bit_zero
#print axioms ContractingMemory.delayStep_bit_succ
#print axioms ContractingMemory.run_bit_add
#print axioms ContractingMemory.run_bit_common
#print axioms ContractingMemory.run_parity
#print axioms ContractingMemory.run_parity_eq_iff
#print axioms ContractingMemory.run_eq_iff
#print axioms ContractingMemory.delayHead_surjective
#print axioms ContractingMemory.delayHead_eq_iff
#print axioms ContractingMemory.card_delayState
#print axioms ContractingMemory.delay_card_range_run
#print axioms ContractingMemory.delay_classes
#print axioms ContractingMemory.delay_reachable
#print axioms ContractingMemory.delay_minimal
#print axioms ContractingMemory.delay_pow_le
#print axioms ContractingMemory.delayEmit_determined
#print axioms ContractingMemory.delay_feasible_iff
#print axioms ContractingMemory.kMin_le_iff
#print axioms ContractingMemory.delay_isLeast
#print axioms ContractingMemory.delay_isGreatest
#print axioms ContractingMemory.delay_not_feasible_succ_nMax
#print axioms ContractingMemory.gridA8_delay_isLeast
#print axioms ContractingMemory.gridA8_delay_twelve
#print axioms ContractingMemory.gridA8_delay_sixteen
#print axioms ContractingMemory.gridA8_delay_twentyFive
#print axioms ContractingMemory.gridA8_nMax
#print axioms ContractingMemory.delay_seventeen_count
#print axioms ContractingMemory.gridA8_delay_seventeen_not_two
#print axioms ContractingMemory.delay_twentySix_count
#print axioms ContractingMemory.gridA8_delay_twentySix_not_four
#print axioms ContractingMemory.gridA8_delay_twelve_autonomous
#print axioms ContractingMemory.ternaryMask_zero
#print axioms ContractingMemory.ternaryMask_succ
#print axioms ContractingMemory.ternaryMask_eight
#print axioms ContractingMemory.ternary_survives
#print axioms ContractingMemory.ternaryEmit_determined
#print axioms ContractingMemory.delay_seventeen_isLeast
#print axioms ContractingMemory.gridA8_delay_seventeen

/-! ## IdleCycles -/

#print axioms ContractingMemory.Word.vadd_apply
#print axioms ContractingMemory.card_fixedBy
#print axioms ContractingMemory.card_necklace
#print axioms ContractingMemory.stdAddChar_one_mul_neg_one
#print axioms ContractingMemory.weight_adj
#print axioms ContractingMemory.weight_vadd
#print axioms ContractingMemory.sum_range_shift
#print axioms ContractingMemory.ClosedWalk.sum_weight
#print axioms ContractingMemory.stdAddChar_eq_exp
#print axioms ContractingMemory.im_stdAddChar_one_pos
#print axioms ContractingMemory.InSector.ne_zero
#print axioms ContractingMemory.InSector.arg_mem
#print axioms ContractingMemory.InSector.rotation_unique
#print axioms ContractingMemory.cutSet_injOn
#print axioms ContractingMemory.ClosedWalk.exists_mem_cutSet
#print axioms ContractingMemory.exists_decycling
#print axioms ContractingMemory.card_le_necklaceNumber
#print axioms ContractingMemory.WindowLabeling.exists_label
#print axioms ContractingMemory.WindowLabeling.exists_disjoint_cycles
#print axioms ContractingMemory.idle_card_le
#print axioms ContractingMemory.resetStep_reachable
#print axioms ContractingMemory.resetWord_run
#print axioms ContractingMemory.idle_sharp
#print axioms ContractingMemory.necklaceNumber_two_nine
#print axioms ContractingMemory.cutWords_length
#print axioms ContractingMemory.wordRank_lt
#print axioms ContractingMemory.wordRank_rounds
#print axioms ContractingMemory.wordNumber_lt
#print axioms ContractingMemory.wordNumber_injective
#print axioms ContractingMemory.wordNumber_adj
#print axioms ContractingMemory.exists_mem_cutWords
#print axioms ContractingMemory.idle_binary_eight
#print axioms ContractingMemory.sixty_lt
#print axioms ContractingMemory.idle_binary_eight_sharp

/-! ## GroupCodes -/

#print axioms ContractingMemory.regular_reachable
#print axioms ContractingMemory.regular_one
#print axioms ContractingMemory.actBy_injective
#print axioms ContractingMemory.regular_minimal
#print axioms ContractingMemory.regular_autonomous
#print axioms ContractingMemory.actBy_card_le
#print axioms ContractingMemory.biUnion_map'
#print axioms ContractingMemory.feasible_iff_hall
#print axioms ContractingMemory.not_hallAssignment_three
#print axioms ContractingMemory.feasible_four_of_card_six
#print axioms ContractingMemory.sym3_triple_complement
#print axioms ContractingMemory.sym3_not_feasible_three
#print axioms ContractingMemory.sym3_horizon_one
#print axioms ContractingMemory.cyc6_hallAssignment
#print axioms ContractingMemory.cyc6_horizon_one
#print axioms ContractingMemory.sym3Letters_reachable
#print axioms ContractingMemory.sym3Letters_hallAssignment
#print axioms ContractingMemory.sym3Letters_horizon_one
#print axioms ContractingMemory.scheduleStep_run
#print axioms ContractingMemory.feasible_of_schedule
#print axioms ContractingMemory.digit_ne
#print axioms ContractingMemory.phase_of_markers
#print axioms ContractingMemory.two_le_of_feasible
#print axioms ContractingMemory.sym3Emit_isSchedule
#print axioms ContractingMemory.sym3_horizon_eight
#print axioms ContractingMemory.dihedral_separate
#print axioms ContractingMemory.dihedral4Emit_isSchedule
#print axioms ContractingMemory.dihedral4_horizon_eight
#print axioms ContractingMemory.cyc16Emit_isSchedule
#print axioms ContractingMemory.cyc16_horizon_eight
#print axioms ContractingMemory.dihedral32Emit_isSchedule
#print axioms ContractingMemory.dihedral32_not_feasible_two
#print axioms ContractingMemory.dihedral32_horizon_eight
#print axioms ContractingMemory.halfGrid_one_separation
#print axioms ContractingMemory.gridA8_groups

/-! ## RoundingFloor -/

#print axioms ContractingMemory.roundUp_eq_round
#print axioms ContractingMemory.roundAway_eq_iff
#print axioms ContractingMemory.roundEven_eq_iff
#print axioms ContractingMemory.tieRadius_pos
#print axioms ContractingMemory.radiusAway_nonneg
#print axioms ContractingMemory.le_tieRadius_iff
#print axioms ContractingMemory.lt_tieRadius_iff
#print axioms ContractingMemory.le_radiusAway_iff
#print axioms ContractingMemory.le_radiusUp_iff
#print axioms ContractingMemory.le_radiusFloor_iff
#print axioms ContractingMemory.le_radiusEven_iff
#print axioms ContractingMemory.fixed_roundAway
#print axioms ContractingMemory.fixed_roundEven
#print axioms ContractingMemory.fixed_roundUp
#print axioms ContractingMemory.fixed_truncZ
#print axioms ContractingMemory.fixed_floor
#print axioms ContractingMemory.ncard_fixed_roundAway
#print axioms ContractingMemory.tieRadius_four_fifths
#print axioms ContractingMemory.radii_four_fifths
#print axioms ContractingMemory.fixed_four_fifths
#print axioms ContractingMemory.roundUp_not_symmetric
#print axioms ContractingMemory.survival_zero
#print axioms ContractingMemory.survival_succ
#print axioms ContractingMemory.abs_mean
#print axioms ContractingMemory.survival_le
#print axioms ContractingMemory.survival_at_zero
#print axioms ContractingMemory.survival_unit
#print axioms ContractingMemory.survival_pos
#print axioms ContractingMemory.no_finite_deadline
#print axioms ContractingMemory.survival_tendsto

/-! ## PairHorizon -/

#print axioms ContractingMemory.survivors_symm
#print axioms ContractingMemory.unorderedSurvivors_eq_empty_iff
#print axioms ContractingMemory.sameCores_append
#print axioms ContractingMemory.mem_survivors_iff
#print axioms ContractingMemory.survivors_eq_empty_iff
#print axioms ContractingMemory.survivors_succ_subset
#print axioms ContractingMemory.survivors_antitone
#print axioms ContractingMemory.PairCycle.survivors_nonempty
#print axioms ContractingMemory.survivors_eq_empty_of_not_cycle
#print axioms ContractingMemory.exists_horizon_iff
#print axioms ContractingMemory.forgets_iff_not_cycle
#print axioms ContractingMemory.Realization.survivors_horizon
#print axioms ContractingMemory.drivenTrunc_fixed
#print axioms ContractingMemory.drivenTrunc_control
#print axioms ContractingMemory.resetPair_control

/-! ## OddGrid -/

#print axioms ContractingMemory.four_mul_gridError
#print axioms ContractingMemory.two_abs_sub_round_le
#print axioms ContractingMemory.gridError_le
#print axioms ContractingMemory.exists_odd_of_abs_sub_round
#print axioms ContractingMemory.abs_sub_round_of_odd
#print axioms ContractingMemory.attained_iff_odd_squares
#print axioms ContractingMemory.odd_sq_mod_eight
#print axioms ContractingMemory.one_le_odd_sq
#print axioms ContractingMemory.four_odd_squares
#print axioms ContractingMemory.attained_iff
#print axioms ContractingMemory.exists_near_odd
#print axioms ContractingMemory.gap_bound
#print axioms ContractingMemory.oddGrid_control

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`ContractingMemory.TaskQuotient,
    `ContractingMemory.GridMemory,
    `ContractingMemory.FeedbackWindow,
    `ContractingMemory.DelayParity,
    `ContractingMemory.IdleCycles,
    `ContractingMemory.GroupCodes,
    `ContractingMemory.RoundingFloor,
    `ContractingMemory.PairHorizon,
    `ContractingMemory.OddGrid,
    `ContractingMemory,
    env.mainModule]
  for moduleName in modules do
    unless moduleName == env.mainModule || env.header.moduleNames.contains moduleName do
      throwError "audit module not found: {moduleName}"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut observed : NameSet := {}
  let mut counts := modules.map fun _ => (0, 0)
  for (name, info) in env.constants do
    let moduleName := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    let some idx := modules.idxOf? moduleName | continue
    let (decls, thms) := counts[idx]!
    let namedTheorem := (info matches .thmInfo _) && !name.isInternalDetail
    counts := counts.set! idx (decls + 1, thms + (if namedTheorem then 1 else 0))
    if info matches .axiomInfo _ then throwError "unexpected axiom declaration: {name}"
    for ax in ← liftCoreM (collectAxioms name) do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
      observed := observed.insert ax
  for ax in allowed do
    unless observed.contains ax do throwError "expected axiom dependency absent: {ax}"
  for (moduleName, (decls, thms)) in modules.zip counts do
    logInfo m!"{moduleName}: {decls} declarations ({thms} named theorems)"
  let (decls, thms) := counts.foldl (fun (d, t) (d', t') => (d + d', t + t')) (0, 0)
  if decls = 0 then throwError "no declarations found"
  logInfo m!"audited {decls} declarations ({thms} named theorems): only propext, Classical.choice, Quot.sound"
