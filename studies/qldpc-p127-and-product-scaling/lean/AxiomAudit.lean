import QldpcKunneth
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Axioms

Each printed line should list no axioms, `propext`, or `propext` and `Quot.sound`. The sweep at the
end checks every constant of the library and fails the build if any other axiom occurs.
-/

open QldpcKunneth

/-! ## Polynomials and the cyclic ring -/

#print axioms Poly.quo_rem
#print axioms Poly.bezout
#print axioms Poly.dvd_gcd_iff
#print axioms Poly.gcd_eq_of
#print axioms Poly.deg_mul
#print axioms Poly.hasDim_multiples
#print axioms Cyc.ofPoly_mul
#print axioms Cyc.ofPoly_add
#print axioms Cyc.ofPoly_one
#print axioms Cyc.ofPoly_toPoly
#print axioms Cyc.ofPoly_eq_iff
#print axioms Cyc.star_X_mul_X
#print axioms circ_mul
#print axioms circ_add
#print axioms circ_eq_iff
#print axioms circ_transpose
#print axioms antipode_antipode
#print axioms constant_term_of_dvd

/-! ## Rank and dimension -/

#print axioms HasDim.unique
#print axioms rank_spec
#print axioms rank_nullity
#print axioms rank_transpose
#print axioms quotDim_of_dims
#print axioms css_dimension

/-! ## Two-block codes -/

#print axioms hasDim_ker_circ
#print axioms rank_circ
#print axioms bicycle_orthogonal
#print axioms image_bicycleX
#print axioms rank_bicycleX
#print axioms rank_bicycleZ
#print axioms deg_common_antipode
#print axioms bicycle_dimension
#print axioms bicycle_homology

/-! ## Lifted and hypergraph products -/

#print axioms lifted_product_orthogonal
#print axioms lifted_product_binary_orthogonal
#print axioms lifted_product_dimension
#print axioms lifted_product_dimension_cyclic
#print axioms lifted_product_ranks_cyclic
#print axioms layered_product_dimension
#print axioms two_K_law
#print axioms exists_diagonal
#print axioms kernel_dimension_diagonal
#print axioms lifted_product_dimension_diagonal
#print axioms lifted_product_dimension_exists
#print axioms hypergraph_product_orthogonal
#print axioms hypergraph_product_dimension
#print axioms hypergraph_product_square
#print axioms hypergraph_product_square_ranks

/-! ## Concrete codes -/

#print axioms bicycle_127
#print axioms bicycle_127_ranks
#print axioms bicycle_63
#print axioms bicycle_63_ranks
#print axioms bicycle_12_ranks
#print axioms bicycle_even
#print axioms equal_kernels_zero_logical
#print axioms diagonal_eight_logical
#print axioms factor_kernel
#print axioms product_qubits
#print axioms product_six
#print axioms product_eight
#print axioms product_ranks
#print axioms lifted_factor
#print axioms lifted_factor_ranks
#print axioms rank_rectX
#print axioms rank_rectZ
#print axioms rect_orthogonal
#print axioms rect_dimension

/-! ## Every constant of the library -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  let mut modules : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    if (`QldpcKunneth).isPrefixOf env.header.moduleNames[i] then
      modules := modules + 1
      for n in env.header.moduleData[i]!.constNames do
        constants := constants + 1
        if let some (.thmInfo _) := env.find? n then theorems := theorems + 1
        for a in ← collectAxioms n do
          unless a == ``propext || a == ``Quot.sound do
            throwError "{n} depends on {a}"
  logInfo m!"{modules} modules, {constants} constants, {theorems} theorems: \
    only propext and Quot.sound occur"
