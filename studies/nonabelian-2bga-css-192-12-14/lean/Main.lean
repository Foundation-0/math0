prelude
import CssCerts

/-! # Axiom audit for the [[192,12,14]] CSS certificate

Print the dependencies of each public certificate theorem, including the
general algebra and the two complete witness specifications. -/

#print axioms CssCerts.parF_succ
#print axioms CssCerts.dot192_eq

#print axioms CssCerts.css_orthogonal
#print axioms CssCerts.row_weight_six
#print axioms CssCerts.col_weight_three

#print axioms CssCerts.echX_good
#print axioms CssCerts.echXPairs_spec
#print axioms CssCerts.echX_len
#print axioms CssCerts.echX_mem_rowspace
#print axioms CssCerts.echX_independent
#print axioms CssCerts.rankHX_ge_90
#print axioms CssCerts.kerHX_imp_kerEchX

#print axioms CssCerts.echZ_good
#print axioms CssCerts.echZPairs_spec
#print axioms CssCerts.echZ_len
#print axioms CssCerts.echZ_mem_rowspace
#print axioms CssCerts.echZ_independent
#print axioms CssCerts.rankHZ_ge_90
#print axioms CssCerts.kerHZ_imp_kerEchZ

#print axioms CssCerts.hxBackPairs_spec
#print axioms CssCerts.hxRow_mem_span_echX
#print axioms CssCerts.kerEchX_imp_kerHX

#print axioms CssCerts.hzBackPairs_spec
#print axioms CssCerts.hzRow_mem_span_echZ
#print axioms CssCerts.kerEchZ_imp_kerHZ

#print axioms CssCerts.dot_xor_right
#print axioms CssCerts.dot_xorMask_false_right
#print axioms CssCerts.dot_xorMask_right
#print axioms CssCerts.dot_xorMask_biorthogonal
#print axioms CssCerts.dot_lowBit

#print axioms CssCerts.logX12_in_kerHZ
#print axioms CssCerts.logZ12_in_kerHX
#print axioms CssCerts.dualZ12_in_kerHX
#print axioms CssCerts.dualX12_in_kerHZ
#print axioms CssCerts.logX12_biorthogonal
#print axioms CssCerts.logZ12_biorthogonal
#print axioms CssCerts.witX_spec
#print axioms CssCerts.witZ_spec
#print axioms CssCerts.logX12_independent
#print axioms CssCerts.logZ12_independent

#print axioms CssCerts.witX14_in_kerHZ
#print axioms CssCerts.witZ14_in_kerHX
#print axioms CssCerts.witX14z_in_kerHX
#print axioms CssCerts.witZ14z_in_kerHZ
#print axioms CssCerts.witX14_dot
#print axioms CssCerts.witZ14_dot
#print axioms CssCerts.witX14_weight
#print axioms CssCerts.witZ14_weight
#print axioms CssCerts.witX14_notIn_rowspaceHX
#print axioms CssCerts.witZ14_notIn_rowspaceHZ
