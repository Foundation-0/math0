prelude
import CssData

/-! Expansion of each HZ check in echelon rows and the reverse kernel inclusion. -/

namespace CssCerts

theorem hzBackPairs_spec : hzBackPairs.all (fun p => xorMask echZ p.2 == p.1) = true := by
  decide +kernel

/-- every Z check row lies in the span of the echelon rows. -/
theorem hzRow_mem_span_echZ (r : Nat) (hr : r ∈ hzRows) : ∃ m, xorMask echZ m = r := by
  rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
  exact ⟨p.2, beq_iff_eq.mp (List.all_eq_true.mp hzBackPairs_spec p hp)⟩

theorem kerEchZ_imp_kerHZ (z : Nat) (h : ∀ e ∈ echZ, dot 192 e z = false) :
    ∀ r ∈ hzRows, dot 192 r z = false := by
  intro r hr
  rcases hzRow_mem_span_echZ r hr with ⟨m, hm⟩
  rw [← hm]
  exact dot_xorMask_false 192 z echZ h m

end CssCerts
