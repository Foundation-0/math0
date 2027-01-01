import UniformHyperelliptic
import Erdos782
import Erdos373
import Erdos939
import Erdos52
-- Prints the axioms of every public (non-private) theorem of the study.
-- Run: lake env lean CheckAxioms.lean | tee axioms_audit.txt
-- Expected for every theorem: [propext, Classical.choice, Quot.sound].

#print axioms PostAbcErdos.uniform_superelliptic_encard_le
#print axioms PostAbcErdos.uniform_hyperelliptic_five_encard_le
#print axioms Erdos782.card_five_shift_squares_le
#print axioms Erdos782.quasiProgression_squares_length_le
#print axioms Erdos782.not_erdos_782_parts_i
#print axioms Erdos782.exists_strictMono_subset_sums
#print axioms Erdos782.hilbertCube_squares_dim_le
#print axioms Erdos782.not_erdos_782_parts_ii
#print axioms Erdos782.containsQuasiProgression_squares_three
#print axioms Erdos782.containsQuasiProgression_squares_four
#print axioms Erdos782.hilbertCube_squares_dim_two
#print axioms Erdos782.hilbertCube_squares_dim_three
#print axioms Erdos373.exists_bound_fst_mem_S
#print axioms Erdos373.erdos_373
#print axioms Erdos373.classical_solutions_mem_S
#print axioms Erdos373.relaxed_threshold_infinite
#print axioms Erdos939.radical_pow_dvd_of_full
#print axioms Erdos939.Full.mul
#print axioms Erdos939.full_prod
#print axioms Erdos939.erdos_939_four_finite
#print axioms Erdos939.erdos_939_generic_finite
#print axioms Erdos939.erdos_939_five_generic_finite
#print axioms Erdos939.cambie_r5_witness
#print axioms Erdos939.nitaj_r3_witness
#print axioms Erdos939.sixFamilySet_mem
#print axioms Erdos939.erdos_939_six_infinite
#print axioms Erdos939.erdos_939_six_family_has_relation_size_7
#print axioms Erdos52.erdos_52
#print axioms Erdos52.erdos_52_iterated_int
#print axioms Erdos52.erdos_52_iterated_shifted_int
#print axioms Erdos52.erdos_52_polynomial_image_int
#print axioms Erdos52.ap_sumset_linear
#print axioms Erdos52.gp_pow_linear
#print axioms Erdos52.gp_shift_zero_obstruction
