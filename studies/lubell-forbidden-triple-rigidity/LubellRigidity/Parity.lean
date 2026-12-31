import LubellRigidity.Parity.Part0
import LubellRigidity.Parity.Part1
import LubellRigidity.Parity.Part2
import LubellRigidity.Parity.Part3
/-!
# Agreement with the independent Python program

The kernel evaluates the Lean definitions of `Legal` and `lubell` on every row of the table.
-/

namespace LubellRigidity

/-- Every row of the table agrees with the Lean definitions. -/
theorem parity : ∀ r, r ∈ rows0 ++ rows1 ++ rows2 ++ rows3 → rowOk r = true := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact List.all_eq_true.1 parity0 r hr
      · exact List.all_eq_true.1 parity1 r hr
    · exact List.all_eq_true.1 parity2 r hr
  · exact List.all_eq_true.1 parity3 r hr

end LubellRigidity
