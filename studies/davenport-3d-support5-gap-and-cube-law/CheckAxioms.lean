import Init
import Box3DSecondOrderGap
import Box3DSupport5GapClosure
import Box3DCubeLaw

/-! Axiom audit: every theorem of the three new modules, plus the base headline theorems they build on.
    Each line must report a subset of `[propext, Classical.choice, Quot.sound]`. -/

#print axioms Box3DSecondOrderGap.tri_alpha_ne
#print axioms Box3DSecondOrderGap.tri_beta_ne
#print axioms Box3DSecondOrderGap.small_prod_zero
#print axioms Box3DSecondOrderGap.vol6_shifted_22_gap
#print axioms Box3DSecondOrderGap.vol6_shifted_x1_gap
#print axioms Box3DSecondOrderGap.vol6_shifted_gap
#print axioms Box3DSecondOrderGap.four_m2m3_gap
#print axioms Box3DSecondOrderGap.four_m3_gap
#print axioms Box3DSecondOrderGap.min2_3d_gap
#print axioms Box3DSecondOrderGap.min3_3d_gap
#print axioms Box3DSecondOrderGap.proj_yz_gap
#print axioms Box3DSecondOrderGap.rank_le2_3d_min4_gap
#print axioms Box3DSecondOrderGap.rank3_3d_min4_gap
#print axioms Box3DSecondOrderGap.sub_minimal_4_3d_gap
#print axioms Box3DSecondOrderGap.sub_minimal_5_3d_gap

#print axioms Box3DSupport5GapClosure.level_one_of_gap
#print axioms Box3DSupport5GapClosure.dio_coord_bounds
#print axioms Box3DSupport5GapClosure.dio3
#print axioms Box3DSupport5GapClosure.pigeon_int
#print axioms Box3DSupport5GapClosure.int_least
#print axioms Box3DSupport5GapClosure.zs_lin4
#print axioms Box3DSupport5GapClosure.zs_lin
#print axioms Box3DSupport5GapClosure.ker_prop
#print axioms Box3DSupport5GapClosure.gen_level_one
#print axioms Box3DSupport5GapClosure.argmin4
#print axioms Box3DSupport5GapClosure.core_level
#print axioms Box3DSupport5GapClosure.chiralD_pos
#print axioms Box3DSupport5GapClosure.plus_H5
#print axioms Box3DSupport5GapClosure.minus_H5
#print axioms Box3DSupport5GapClosure.chiral_H4
#print axioms Box3DSupport5GapClosure.sign3_cases
#print axioms Box3DSupport5GapClosure.normalized_gap
#print axioms Box3DSupport5GapClosure.rank3_min5_det012_decomp
#print axioms Box3DSupport5GapClosure.near_ceiling_chiral
#print axioms Box3DSupport5GapClosure.bundle_swap
#print axioms Box3DSupport5GapClosure.swap_ne4
#print axioms Box3DSupport5GapClosure.swap_fix4
#print axioms Box3DSupport5GapClosure.bundle_step
#print axioms Box3DSupport5GapClosure.reindex
#print axioms Box3DSupport5GapClosure.box3d_rank3_support5_le_ceiling_sub_two
#print axioms Box3DSupport5GapClosure.box3d_rank3_support5_exact

#print axioms Box3DCubeLaw.box3d_davenport4_second_order_gap
#print axioms Box3DCubeLaw.box3d_davenport4_nonattaining_le_sub_two
#print axioms Box3DCubeLaw.cube3d_davenport4_le_ceiling_sub_two
#print axioms Box3DCubeLaw.prop_to_eq
#print axioms Box3DCubeLaw.minimal4_of_cof
#print axioms Box3DCubeLaw.cube3d_family_all
#print axioms Box3DCubeLaw.cube3d_family_odd
#print axioms Box3DCubeLaw.cube3d_davenport4_sandwich
#print axioms Box3DCubeLaw.cube3d_family_closed_forms

#print axioms Box3DDavenportSpectrum.box3d_davenport4_le_ceiling
#print axioms Box3DDavenportSpectrum.box3d_davenport4_ceiling_iff
#print axioms Box3DDavenportSpectrum.cube3d_never_attains_ceiling
#print axioms Box3DSupport5Collapse.box3d_rank3_support5_lt_ceiling
#print axioms Box3DSupport5Collapse.box3d_rank3_support5_exists_ceiling_sub_two
