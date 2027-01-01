import Erdos811CliquesConjecture

/-!
# Axiom Audit for Erdős Problem #811 Formalisation

Prints the exact axiom footprint of every headline theorem to verify that all proofs
depend exclusively on the standard Lean 4 axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

#print axioms Erdos811.erdos_811_variants_cliques_conjecture
#print axioms Erdos811.exists_balanced_power_family_avoiding_rainbow_clique
#print axioms Erdos811.erdos_811_variants_clemen_wagner
#print axioms Erdos811.erdos_811_variants_k4
#print axioms Erdos811.erdos_811_variants_cliques
#print axioms Erdos811.erdos_811_variants_axenovich_clemen
#print axioms Erdos811.axenovich_clemen_strengthened
#print axioms Erdos811.not_hasRainbowProperty_k5
#print axioms Erdos811.not_hasRainbowProperty_k8
#print axioms Erdos811.not_hasRainbowProperty_k9
#print axioms Erdos811.not_hasRainbowProperty_odd_m
#print axioms Erdos811.not_hasRainbowProperty_even_m_ge_12
#print axioms Erdos811CertCore.k4_cert_ok
#print axioms Erdos811CertCore.k5_cert_ok
#print axioms Erdos811CertCore.k8_cert_1_ok
#print axioms Erdos811CertCore.k9_cert_1_ok
