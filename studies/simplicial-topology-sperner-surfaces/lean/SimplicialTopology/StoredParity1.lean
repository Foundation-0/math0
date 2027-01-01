import SimplicialTopology.StoredData

/-!
# The kernel's verdicts on stored certificates, part 1

Written by `src/generate.py`.
-/

namespace SimplicialTopology

theorem stored1_parity : stored1.all (fun r => verdict r.1 == r.2) = true := by
  decide +kernel

end SimplicialTopology
