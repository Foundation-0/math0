prelude
import CssData
import CssParity

/-! Explicit weight-14 logicals and witnesses of nonmembership in the check row spaces. -/

namespace CssCerts

theorem witX14_in_kerHZ : hzRows.all (fun r => dot 192 r witX14 == false) = true := by
  rw [dot192_eq]
  decide +kernel

theorem witZ14_in_kerHX : hxRows.all (fun r => dot 192 r witZ14 == false) = true := by
  rw [dot192_eq]
  decide +kernel

theorem witX14z_in_kerHX : hxRows.all (fun r => dot 192 r witX14z == false) = true := by
  rw [dot192_eq]
  decide +kernel

theorem witZ14z_in_kerHZ : hzRows.all (fun r => dot 192 r witZ14z == false) = true := by
  rw [dot192_eq]
  decide +kernel

theorem witX14_dot : dot 192 witX14 witX14z = true := by decide +kernel
theorem witZ14_dot : dot 192 witZ14 witZ14z = true := by decide +kernel

theorem witX14_weight : popc 192 witX14 = 14 := by decide +kernel
theorem witZ14_weight : popc 192 witZ14 = 14 := by decide +kernel

/-- the weight-14 X logical is outside the X check row space. -/
theorem witX14_notIn_rowspaceHX : ∀ m, xorMask hxRows m ≠ witX14 :=
  not_in_rowspace 192 witX14z witX14 hxRows
    (fun r hr => beq_iff_eq.mp (List.all_eq_true.mp witX14z_in_kerHX r hr)) witX14_dot

/-- the weight-14 Z logical is outside the Z check row space. -/
theorem witZ14_notIn_rowspaceHZ : ∀ m, xorMask hzRows m ≠ witZ14 :=
  not_in_rowspace 192 witZ14z witZ14 hzRows
    (fun r hr => beq_iff_eq.mp (List.all_eq_true.mp witZ14z_in_kerHZ r hr)) witZ14_dot

end CssCerts
