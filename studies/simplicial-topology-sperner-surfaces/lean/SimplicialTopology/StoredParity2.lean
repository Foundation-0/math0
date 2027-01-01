import SimplicialTopology.StoredData

/-!
# The kernel's verdicts on stored certificates, part 2

Written by `src/generate.py`.
-/

namespace SimplicialTopology

theorem stored2_parity : stored2.all (fun r => verdict r.1 == r.2) = true := by
  decide +kernel

end SimplicialTopology
