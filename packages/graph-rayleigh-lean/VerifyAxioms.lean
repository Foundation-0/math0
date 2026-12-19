import GraphRayleigh

-- Ring
#print axioms GraphRayleigh.Reflection.certify

-- Basic
#print axioms GraphRayleigh.form_append
#print axioms GraphRayleigh.form_scale
#print axioms GraphRayleigh.form_comm
#print axioms GraphRayleigh.form_diff
#print axioms GraphRayleigh.form_mul

-- Dirichlet
#print axioms GraphRayleigh.form_diff_right
#print axioms GraphRayleigh.form_mul_right
#print axioms GraphRayleigh.add_nonneg
#print axioms GraphRayleigh.energy_nonneg
#print axioms GraphRayleigh.split_mem
#print axioms GraphRayleigh.energy_zero_iff
#print axioms GraphRayleigh.null_orthogonal
#print axioms GraphRayleigh.Agrees.symm
#print axioms GraphRayleigh.Agrees.free
#print axioms GraphRayleigh.pairing
#print axioms GraphRayleigh.dirichlet
#print axioms GraphRayleigh.minimum

-- Extension
#print axioms GraphRayleigh.harmonic_extension
#print axioms GraphRayleigh.Harmonic.mul_const
#print axioms GraphRayleigh.common_extension

-- Connectivity
#print axioms GraphRayleigh.Linked.equal_of_zero
#print axioms GraphRayleigh.linked_or_insulating
#print axioms GraphRayleigh.positive_iff_linked

-- Rayleigh
#print axioms GraphRayleigh.energy_mul
#print axioms GraphRayleigh.energy_sum
#print axioms GraphRayleigh.energy_scale
#print axioms GraphRayleigh.rayleigh_gap
#print axioms GraphRayleigh.rayleigh
#print axioms GraphRayleigh.transfer
#print axioms GraphRayleigh.rayleigh_eq_iff
#print axioms GraphRayleigh.resistance_order
#print axioms GraphRayleigh.resistance_strict_iff

-- Gram
#print axioms GraphRayleigh.square_expansion
#print axioms GraphRayleigh.diff_energy
#print axioms GraphRayleigh.gram_sum
#print axioms GraphRayleigh.gram

-- Bounds
#print axioms GraphRayleigh.mix_energy
#print axioms GraphRayleigh.observation_gram
#print axioms GraphRayleigh.lower_bound
#print axioms GraphRayleigh.defect_identity
#print axioms GraphRayleigh.upper_bound

-- Sharpness
#print axioms GraphRayleigh.width_identity
#print axioms GraphRayleigh.scaled_transfer
#print axioms GraphRayleigh.reciprocity
#print axioms GraphRayleigh.single_edge
#print axioms GraphRayleigh.flat_response

-- Extremal
#print axioms GraphRayleigh.extremal_pair
#print axioms GraphRayleigh.four_vertex_interpolation
#print axioms GraphRayleigh.flat_cell

-- Classification
#print axioms GraphRayleigh.feasible_of_network
#print axioms GraphRayleigh.classification
#print axioms GraphRayleigh.four_vertex_reduction

-- Threshold
#print axioms GraphRayleigh.one_interior_exact
#print axioms GraphRayleigh.four_vertex_threshold
