import Init
import HessenbergBasic
import HessenbergDet
import WindowBounds

-- Audit: print axioms used by key theorems from each module.
-- Expected: only propext, Classical.choice, Quot.sound (standard axioms).

#print axioms Hessenberg.entry_identity
#print axioms Hessenberg.below_cancel
#print axioms Hessenberg.det_reads_lt
#print axioms Hessenberg.det_cut_diag
#print axioms Hessenberg.M_column_entries
#print axioms Hessenberg.M_row0_small
#print axioms WindowBounds.normalizedRatio
#print axioms WindowBounds.sliceStep
#print axioms WindowBounds.coeffStep
#print axioms WindowBounds.cubicBox
#print axioms WindowBounds.windowLoss
#print axioms WindowBounds.pairBound
