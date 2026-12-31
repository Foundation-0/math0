prelude
import CssData

/-! Expansion of each HX check in echelon rows and the reverse kernel inclusion. -/

namespace CssCerts

theorem hxBackPairs_spec : hxBackPairs.all (fun p => xorMask echX p.2 == p.1) = true := by
  decide +kernel

/-- every X check row lies in the span of the echelon rows. -/
theorem hxRow_mem_span_echX (r : Nat) (hr : r ∈ hxRows) : ∃ m, xorMask echX m = r := by
  rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
  exact ⟨p.2, beq_iff_eq.mp (List.all_eq_true.mp hxBackPairs_spec p hp)⟩

theorem kerEchX_imp_kerHX (z : Nat) (h : ∀ e ∈ echX, dot 192 e z = false) :
    ∀ r ∈ hxRows, dot 192 r z = false := by
  intro r hr
  rcases hxRow_mem_span_echX r hr with ⟨m, hm⟩
  rw [← hm]
  exact dot_xorMask_false 192 z echX h m

end CssCerts
