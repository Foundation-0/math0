import Dist.Basic
import Dist.Data61

namespace Dist.P61
open Dist

/-- Both check matrices are row-weight 8 (each row 8 distinct blocks). -/
theorem weights : rowWeight A 8 = true ∧ rowWeight B 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The pair is CSS: `A · conj(B)^T = 0` over `F2[t]/(t^61 - 1)`. -/
theorem css : cssPoly A B 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `v` (weight 19, distinct coordinates < 610) satisfies `H_X v = 0`. -/
theorem v_cycle : inKer A 61 v = true ∧ v.length = 19 ∧ incr v = true ∧
    v.all (· < 610) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `x` satisfies `H_Z x = 0`. -/
theorem x_cycle : inKer B 61 x = true ∧ incr x = true ∧ x.all (· < 610) = true := by
  decide +kernel

/-- `v` and `x` overlap in an odd number of coordinates, so (by `Dist.not_in_span`)
`v` is a nontrivial Z-logical of weight 19 and `d_Z ≤ 19 < 24`. -/
theorem odd_overlap : cnt v x % 2 = 1 := by decide +kernel

end Dist.P61
