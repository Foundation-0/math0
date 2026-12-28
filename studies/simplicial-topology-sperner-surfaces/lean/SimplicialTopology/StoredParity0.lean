import SimplicialTopology.StoredData

/-!
# The kernel's verdicts on stored certificates, part 0

Written by `src/generate.py`.
-/

namespace SimplicialTopology

theorem stored0_parity : stored0.all (fun r => verdict r.1 == r.2) = true := by
  decide +kernel

end SimplicialTopology
