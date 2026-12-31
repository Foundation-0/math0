prelude
import CssData
import CssParity

/-! Orthogonality and (3,6)-regularity of the CSS check matrices. -/

namespace CssCerts

theorem css_orthogonal :
    (hxRows.all (fun x => hzRows.all (fun z => dot 192 x z == false))) = true := by
  rw [dot192_eq]
  decide +kernel

theorem row_weight_six :
    (hxRows.all (fun r => popc 192 r == 6)) && (hzRows.all (fun r => popc 192 r == 6)) = true := by
  decide +kernel

def colCount (rows : List Nat) (q : Nat) : Nat := (rows.filter (fun r => r.testBit q)).length

theorem col_weight_three :
    (List.range 192).all (fun q => (colCount hxRows q == 3) && (colCount hzRows q == 3)) = true := by
  decide +kernel

end CssCerts
