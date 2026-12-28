import FmmRigidity
import Lean

/-!
Prints the axioms of the main theorems, then checks every declaration of the package.
The second part fails if any declaration uses an axiom other than `propext` and `Quot.sound`.
-/

#print axioms FmmRigidity.six_word_trace_gauge_invariant
#print axioms FmmRigidity.integral_pair_has_int_trace
#print axioms FmmRigidity.integral_factors_has_int_trace
#print axioms FmmRigidity.biregular_conflict_bound
#print axioms FmmRigidity.conflict_count_bound
#print axioms FmmRigidity.q444_satisfies_brent
#print axioms FmmRigidity.q444_conflict_edges_nonint
#print axioms FmmRigidity.q444_degree_A
#print axioms FmmRigidity.q444_degree_B
#print axioms FmmRigidity.q444_integrality_rigidity_32
#print axioms FmmRigidity.q444_integrality_rigidity_32_factors
#print axioms FmmRigidity.q444_bound_attained
#print axioms FmmRigidity.q444_basis_unimodular
#print axioms FmmRigidity.normalizer
#print axioms FmmRigidity.normalizer_units
#print axioms FmmRigidity.q444_equality_unimodular
#print axioms FmmRigidity.q444_rigidity_at_32
#print axioms FmmRigidity.q336_satisfies_brent
#print axioms FmmRigidity.q336_no_integral_term

open Lean Elab Command in
/-- Collects the axioms of every declaration under `FmmRigidity` and fails on any axiom other
than `propext` and `Quot.sound`. -/
elab "#audit_fmm" : command => do
  let env ← getEnv
  let names : Array Name := env.constants.fold (init := #[]) fun acc n _ =>
    if (`FmmRigidity).isPrefixOf n then acc.push n else acc
  let mut used : Array Name := #[]
  let mut bad : Array (Name × Name) := #[]
  for n in names do
    let axs ← collectAxioms n
    for a in axs do
      unless used.contains a do used := used.push a
      unless a == ``propext || a == ``Quot.sound do bad := bad.push (n, a)
  logInfo m!"declarations checked: {names.size}; axioms used: {used.qsort (·.toString < ·.toString)}"
  unless bad.isEmpty do
    throwError m!"forbidden axioms: {bad.toList.take 20}"

#audit_fmm
